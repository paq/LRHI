// Windows to present images in: Win32, X11 and AppKit. The first two are opened at run time, so that
// programs without a window do not need them. On macOS this is compiled as Objective-C.
#include "lrhi.h"

#include <stdlib.h>

// What has happened since the last poll.
typedef struct window_events {
    lrhi_event* at;
    size_t count;
    size_t capacity;
} window_events;

static void window_push(window_events* events, uint32_t kind, uint32_t code, int32_t x, int32_t y) {
    if (kind == LRHI_EVENT_MOVE && events->count && events->at[events->count - 1].kind == LRHI_EVENT_MOVE) {
        --events->count; // Only the last place matters.
    }
    if (events->count == events->capacity) {
        events->capacity = events->capacity ? events->capacity * 2 : 64;
        events->at = realloc(events->at, events->capacity * sizeof *events->at);
        if (!events->at) {
            lean_internal_panic_out_of_memory();
        }
    }
    events->at[events->count++] = (lrhi_event) {kind, code, x, y};
}

#ifdef _WIN32

#undef _WIN32_WINNT
#define _WIN32_WINNT 0x0a00 // Windows 10, for the functions that end in `Dpi`.
#include <windows.h>

#define USER32_FUNCTIONS(X)                                                                                            \
    X(RegisterClassExW)                                                                                                \
    X(CreateWindowExW)                                                                                                 \
    X(DestroyWindow)                                                                                                   \
    X(DefWindowProcW)                                                                                                  \
    X(ShowWindow)                                                                                                      \
    X(PeekMessageW)                                                                                                    \
    X(DispatchMessageW)                                                                                                \
    X(GetClientRect)                                                                                                   \
    X(IsIconic)                                                                                                        \
    X(AdjustWindowRectExForDpi)                                                                                        \
    X(GetDpiForWindow)                                                                                                 \
    X(SetThreadDpiAwarenessContext)                                                                                    \
    X(SetWindowPos)                                                                                                    \
    X(SetWindowLongPtrW)                                                                                               \
    X(GetWindowLongPtrW)                                                                                               \
    X(MapVirtualKeyW)                                                                                                  \
    X(SetCapture)                                                                                                      \
    X(ReleaseCapture)                                                                                                  \
    X(LoadCursorW)

static struct {
#define X(name) __typeof__(&name) name;
    USER32_FUNCTIONS(X)
#undef X
} user32;

typedef struct window {
    HWND handle;
    HMODULE library;
    bool borrowed;
    window_events events;
} window;

// The scan code of a key message, with the "extended" bit above it.
static uint32_t window_scan_code(WPARAM w, LPARAM l) {
    const uint32_t code = (uint32_t)(l >> 16) & 0x1ff;
    switch (code) {
    case 0x136: return 0x36; // Right shift, with some input methods.
    case 0x146: return 0x45; // Pause, while control is down.
    default: break;
    }
    if (code & 0xff) {
        return code;
    }
    // Programs that send keys often leave it out. For some keys, the table of Windows names the key on the number pad.
    switch (w) {
    case VK_PAUSE: return 0x45;
    case VK_NUMLOCK: return 0x145;
    case VK_LEFT:
    case VK_RIGHT:
    case VK_UP:
    case VK_DOWN:
    case VK_INSERT:
    case VK_DELETE:
    case VK_HOME:
    case VK_END:
    case VK_PRIOR:
    case VK_NEXT: return 0x100 | (user32.MapVirtualKeyW((UINT)w, MAPVK_VK_TO_VSC) & 0xff);
    default: break;
    }
    const UINT found = user32.MapVirtualKeyW((UINT)w, 4 /* MAPVK_VK_TO_VSC_EX */);
    return (found & 0xff) | (found >> 8 || code ? 0x100 : 0);
}

// A button that goes down keeps the mouse, so that the window sees it come up outside.
static void window_button(window* self, bool down, uint32_t button, WPARAM w) {
    window_push(&self->events, down ? LRHI_EVENT_DOWN : LRHI_EVENT_UP, button, 0, 0);
    if (down) {
        user32.SetCapture(self->handle);
    } else if (!(w & (MK_LBUTTON | MK_RBUTTON | MK_MBUTTON | MK_XBUTTON1 | MK_XBUTTON2))) {
        user32.ReleaseCapture();
    }
}

static LRESULT CALLBACK window_message(HWND handle, UINT message, WPARAM w, LPARAM l) {
    window* self = (window*)user32.GetWindowLongPtrW(handle, GWLP_USERDATA);
    if (!self) {
        return user32.DefWindowProcW(handle, message, w, l);
    }
    window_events* events = &self->events;
    switch (message) {
    case WM_CLOSE:
        window_push(events, LRHI_EVENT_CLOSE, 0, 0, 0);
        return 0; // The program closes the window itself, after the swapchain is gone.
    case WM_KEYDOWN:
    case WM_SYSKEYDOWN:
        window_push(events, LRHI_EVENT_DOWN, window_scan_code(w, l), 0, 0);
        break; // The system closes the window on Alt+F4.
    case WM_KEYUP:
    case WM_SYSKEYUP:
        window_push(events, LRHI_EVENT_UP, window_scan_code(w, l), 0, 0);
        if (w == VK_SHIFT) { // While both are down, Windows does not tell that one comes up.
            window_push(events, LRHI_EVENT_UP, 0x2a, 0, 0);
            window_push(events, LRHI_EVENT_UP, 0x36, 0, 0);
        }
        break;
    case WM_SYSCOMMAND:
        if ((w & 0xfff0) == SC_KEYMENU) {
            return 0; // Alt and F10 would open the window's menu, and wait for a choice.
        }
        break;
    case WM_KILLFOCUS:
        window_push(events, LRHI_EVENT_BLUR, 0, 0, 0);
        break;
    case WM_MOUSEMOVE:
        window_push(events, LRHI_EVENT_MOVE, 0, (int16_t)LOWORD(l), (int16_t)HIWORD(l));
        return 0;
    case WM_LBUTTONDOWN:
    case WM_LBUTTONUP:
        window_button(self, message == WM_LBUTTONDOWN, LRHI_MOUSE_LEFT, w);
        return 0;
    case WM_RBUTTONDOWN:
    case WM_RBUTTONUP:
        window_button(self, message == WM_RBUTTONDOWN, LRHI_MOUSE_RIGHT, w);
        return 0;
    case WM_MBUTTONDOWN:
    case WM_MBUTTONUP:
        window_button(self, message == WM_MBUTTONDOWN, LRHI_MOUSE_MIDDLE, w);
        return 0;
    case WM_XBUTTONDOWN:
    case WM_XBUTTONUP:
        window_button(self, message == WM_XBUTTONDOWN,
                      HIWORD(w) == XBUTTON1 ? LRHI_MOUSE_BACK : LRHI_MOUSE_FORWARD, w);
        return TRUE;
    case WM_CAPTURECHANGED:
        if ((HWND)l == handle) {
            return 0; // A second button went down, so the window has asked for the mouse again.
        }
        // Another window took the mouse, and this one will not see the buttons come up.
        for (uint32_t button = LRHI_MOUSE_LEFT; button <= LRHI_MOUSE_FORWARD; ++button) {
            window_push(events, LRHI_EVENT_UP, button, 0, 0);
        }
        return 0;
    case WM_MOUSEWHEEL:
        window_push(events, LRHI_EVENT_SCROLL, 0, 0, (int16_t)HIWORD(w));
        return 0;
    case WM_MOUSEHWHEEL:
        window_push(events, LRHI_EVENT_SCROLL, 0, (int16_t)HIWORD(w), 0);
        return 0;
    default:
        break;
    }
    return user32.DefWindowProcW(handle, message, w, l);
}

static void window_destroy(window* w) {
    if (w->handle) {
        if (!w->borrowed) user32.DestroyWindow(w->handle);
        w->handle = NULL;
    }
    if (w->library) FreeLibrary(w->library);
    w->library = NULL;
}

static void window_resize(window* w, uint32_t width, uint32_t height) {
    if (w->borrowed) return;
    RECT area = {0, 0, (LONG)width, (LONG)height};
    user32.AdjustWindowRectExForDpi(&area, WS_OVERLAPPEDWINDOW, FALSE, 0, user32.GetDpiForWindow(w->handle));
    user32.SetWindowPos(w->handle, NULL, 0, 0, area.right - area.left, area.bottom - area.top,
                        SWP_NOMOVE | SWP_NOZORDER | SWP_NOACTIVATE);
}

// Returns an error, or NULL.
static lean_obj_res window_create(window* w, b_lean_obj_arg title, uint32_t width, uint32_t height) {
    static const wchar_t class_name[] = L"LRHI";
    const HMODULE library = w->library = LoadLibraryA("user32.dll");
    if (!library) {
        return lrhi_error("window: user32.dll is missing");
    }
#define X(name)                                                                                                        \
    user32.name = (__typeof__(&name))(void*)GetProcAddress(library, #name);                                            \
    if (!user32.name) {                                                                                                \
        return lrhi_error("window: user32.dll has no " #name);                                                         \
    }
    USER32_FUNCTIONS(X)
#undef X
    // Otherwise, Windows counts in larger pixels on a scaled display, and stretches the images. It stays set for this
    // thread, because the size of the window and the place of the mouse depend on it, too.
    user32.SetThreadDpiAwarenessContext(DPI_AWARENESS_CONTEXT_PER_MONITOR_AWARE_V2);
    const HINSTANCE instance = GetModuleHandleW(NULL);
    const WNDCLASSEXW class_info = {
        .cbSize = sizeof class_info,
        .lpfnWndProc = window_message,
        .hInstance = instance,
        .hCursor = user32.LoadCursorW(NULL, (LPCWSTR)IDC_ARROW),
        .lpszClassName = class_name,
    };
    if (!user32.RegisterClassExW(&class_info) && GetLastError() != ERROR_CLASS_ALREADY_EXISTS) {
        return lrhi_error("window: RegisterClassExW failed with error %lu", GetLastError());
    }
    const char* text = lean_string_cstr(title);
    const int units = MultiByteToWideChar(CP_UTF8, 0, text, -1, NULL, 0);
    if (!units) return lrhi_error("window: invalid title");
    wchar_t* wide_title = calloc((size_t)units, sizeof *wide_title);
    if (!wide_title) lean_internal_panic_out_of_memory();
    if (MultiByteToWideChar(CP_UTF8, 0, text, -1, wide_title, units) != units) {
        free(wide_title);
        return lrhi_error("window: title conversion failed");
    }
    w->handle = user32.CreateWindowExW(0, class_name, wide_title, WS_OVERLAPPEDWINDOW, CW_USEDEFAULT, CW_USEDEFAULT,
                                       (int)width, (int)height, NULL, NULL, instance, NULL);
    const DWORD error = w->handle ? 0 : GetLastError();
    free(wide_title);
    if (!w->handle) return lrhi_error("window: CreateWindowExW failed with error %lu", error);
    user32.SetWindowLongPtrW(w->handle, GWLP_USERDATA, (LONG_PTR)w);
    window_resize(w, width, height); // Only now is it known how wide the frame is on this display.
    user32.ShowWindow(w->handle, SW_SHOWNORMAL);
    return NULL;
}

static void window_poll(window* w) {
    if (w->borrowed) return;
    MSG message;
    while (user32.PeekMessageW(&message, w->handle, 0, 0, PM_REMOVE)) {
        // Without TranslateMessage, keys never become text, and no input method opens for them.
        user32.DispatchMessageW(&message);
    }
}

static uint64_t window_size(window* w) {
    RECT area = {0};
    if (w->borrowed) {
        HMODULE lib = GetModuleHandleW(L"user32.dll");
        BOOL (WINAPI *rect)(HWND, RECT*) = (void*)GetProcAddress(lib, "GetClientRect");
        BOOL (WINAPI *iconic)(HWND) = (void*)GetProcAddress(lib, "IsIconic");
        if (!rect || !iconic || iconic(w->handle) || !rect(w->handle, &area)) return 0;
        return lrhi_pack_size(area.right, area.bottom);
    }
    if (user32.IsIconic(w->handle)) return 0;
    return user32.GetClientRect(w->handle, &area) ? lrhi_pack_size((uint32_t)area.right, (uint32_t)area.bottom) : 0;
}

static lrhi_window window_get(const window* w) { return (lrhi_window) {.id = (uint64_t)(uintptr_t)w->handle}; }

#elif !defined(__APPLE__)

#include <dlfcn.h>

// The parts of libxcb's stable ABI that are used here, so that building does not need its headers.
typedef struct xcb_connection_t xcb_connection_t;
typedef struct xcb_setup_t xcb_setup_t;
typedef struct xcb_cookie {
    unsigned int sequence;
} xcb_cookie;
typedef struct xcb_screen {
    uint32_t root, default_colormap, white_pixel, black_pixel, current_input_masks;
    uint16_t width, height, width_in_millimeters, height_in_millimeters, min_installed_maps, max_installed_maps;
    uint32_t root_visual;
    uint8_t backing_stores, save_unders, root_depth, allowed_depths_len;
} xcb_screen;
typedef struct xcb_screen_iterator {
    xcb_screen* data;
    int rem, index;
} xcb_screen_iterator;
typedef struct xcb_event {
    uint8_t response_type, format;
    uint16_t sequence;
    uint32_t window, type, data[5]; // Of a client message.
    uint32_t pad[2];
} xcb_event;
typedef struct xcb_input_event { // Of a key, a button or the pointer.
    uint8_t response_type, detail;
    uint16_t sequence;
    uint32_t time, root, event, child;
    int16_t root_x, root_y, event_x, event_y;
    uint16_t state;
    uint8_t same_screen, pad;
} xcb_input_event;
typedef struct xcb_atom_reply {
    uint8_t response_type, pad;
    uint16_t sequence;
    uint32_t length, atom;
} xcb_atom_reply;
typedef struct xcb_geometry_reply {
    uint8_t response_type, depth;
    uint16_t sequence;
    uint32_t length, root;
    int16_t x, y;
    uint16_t width, height, border_width;
} xcb_geometry_reply;
typedef struct xcb_property_reply {
    uint8_t response_type, format;
    uint16_t sequence;
    uint32_t length, type, bytes_after, value_len, pad[3];
    uint32_t value[]; // If the format is 32 bits, and `value_len` is not zero.
} xcb_property_reply;

enum {
    XCB_KEY_PRESS = 2,
    XCB_KEY_RELEASE = 3,
    XCB_BUTTON_PRESS = 4,
    XCB_BUTTON_RELEASE = 5,
    XCB_MOTION_NOTIFY = 6,
    XCB_FOCUS_OUT = 10,
    XCB_CLIENT_MESSAGE = 33,
    XCB_CW_EVENT_MASK = 1 << 11,
    // Keys and buttons that go down and up, the pointer, and the focus.
    XCB_INPUT_MASK = 1 << 0 | 1 << 1 | 1 << 2 | 1 << 3 | 1 << 6 | 1 << 21,
    XCB_ATOM_ATOM = 4,
    XCB_ATOM_STRING = 31,
    XCB_ATOM_WM_NAME = 39,
    XCB_CONFIG_WIDTH_AND_HEIGHT = 4 | 8,
    WM_ICONIC_STATE = 3,
};

#define XCB_FUNCTIONS(X)                                                                                               \
    X(xcb_connection_t*, xcb_connect, (const char*, int*))                                                             \
    X(void, xcb_disconnect, (xcb_connection_t*))                                                                       \
    X(int, xcb_connection_has_error, (xcb_connection_t*))                                                              \
    X(const xcb_setup_t*, xcb_get_setup, (xcb_connection_t*))                                                          \
    X(xcb_screen_iterator, xcb_setup_roots_iterator, (const xcb_setup_t*))                                             \
    X(uint32_t, xcb_generate_id, (xcb_connection_t*))                                                                  \
    X(int, xcb_flush, (xcb_connection_t*))                                                                             \
    X(xcb_event*, xcb_poll_for_event, (xcb_connection_t*))                                                             \
    X(xcb_cookie, xcb_create_window,                                                                                   \
      (xcb_connection_t*, uint8_t, uint32_t, uint32_t, int16_t, int16_t, uint16_t, uint16_t, uint16_t, uint16_t,       \
       uint32_t, uint32_t, const void*))                                                                               \
    X(xcb_cookie, xcb_map_window, (xcb_connection_t*, uint32_t))                                                       \
    X(xcb_cookie, xcb_configure_window, (xcb_connection_t*, uint32_t, uint16_t, const void*))                          \
    X(xcb_cookie, xcb_change_property,                                                                                 \
      (xcb_connection_t*, uint8_t, uint32_t, uint32_t, uint32_t, uint8_t, uint32_t, const void*))                      \
    X(xcb_cookie, xcb_intern_atom, (xcb_connection_t*, uint8_t, uint16_t, const char*))                                \
    X(xcb_atom_reply*, xcb_intern_atom_reply, (xcb_connection_t*, xcb_cookie, void**))                                 \
    X(xcb_cookie, xcb_get_geometry, (xcb_connection_t*, uint32_t))                                                     \
    X(xcb_geometry_reply*, xcb_get_geometry_reply, (xcb_connection_t*, xcb_cookie, void**))                            \
    X(xcb_cookie, xcb_get_property,                                                                                    \
      (xcb_connection_t*, uint8_t, uint32_t, uint32_t, uint32_t, uint32_t, uint32_t))                                  \
    X(xcb_property_reply*, xcb_get_property_reply, (xcb_connection_t*, xcb_cookie, void**))

static struct {
#define X(result, name, arguments) result(*name) arguments;
    XCB_FUNCTIONS(X)
#undef X
} xcb;

// GLFW 3.4 owns the xdg-shell event loop. Keep it loaded while any window is alive.
typedef struct GLFWwindow GLFWwindow;
static struct {
    unsigned users;
    void* library;
    void (*InitHint)(int, int);
    int (*Init)(void);
    void (*Terminate)(void);
    void (*WindowHint)(int, int);
    GLFWwindow* (*CreateWindow)(int, int, const char*, void*, GLFWwindow*);
    void (*DestroyWindow)(GLFWwindow*);
    void (*PollEvents)(void);
    int (*WindowShouldClose)(GLFWwindow*);
    void (*SetWindowSize)(GLFWwindow*, int, int);
    void (*GetFramebufferSize)(GLFWwindow*, int*, int*);
    void* (*GetWaylandDisplay)(void);
    void* (*GetWaylandWindow)(GLFWwindow*);
} glfw;

static bool wayland_init(void) {
    if (glfw.users) return true;
    glfw.library = dlopen("libglfw.so.3", RTLD_NOW | RTLD_LOCAL);
    if (!glfw.library) return false;
#define LOAD(name) if (!(*(void**)&glfw.name = dlsym(glfw.library, "glfw" #name))) goto failed
    LOAD(InitHint);
    LOAD(Init);
    LOAD(Terminate);
    LOAD(WindowHint);
    LOAD(CreateWindow);
    LOAD(DestroyWindow);
    LOAD(PollEvents);
    LOAD(WindowShouldClose);
    LOAD(SetWindowSize);
    LOAD(GetFramebufferSize);
    LOAD(GetWaylandDisplay);
    LOAD(GetWaylandWindow);
    if (!dlsym(glfw.library, "glfwPlatformSupported")) goto failed;
#undef LOAD
    glfw.InitHint(0x00050003 /* GLFW_PLATFORM */, 0x00060003 /* GLFW_PLATFORM_WAYLAND */);
    if (glfw.Init()) return true;
failed:
    dlclose(glfw.library);
    return false;
}

static void wayland_size(void* handle, int* width, int* height) {
    glfw.GetFramebufferSize(handle, width, height);
}

typedef struct window {
    GLFWwindow* wayland;
    void* xcb_library;
    xcb_connection_t* connection;
    uint32_t id;
    uint32_t delete_atom;
    uint32_t state_atom;
    xcb_event* next; // Read ahead.
    window_events events;
} window;

static void window_destroy(window* w) {
    if (w->wayland) {
        glfw.DestroyWindow(w->wayland);
        w->wayland = NULL;
        if (!--glfw.users) {
            glfw.Terminate();
            dlclose(glfw.library);
        }
    }
    if (w->connection) {
        xcb.xcb_disconnect(w->connection); // Also destroys the window.
        w->connection = NULL;
    }
    if (w->xcb_library) dlclose(w->xcb_library);
    w->xcb_library = NULL;
    free(w->next);
    w->next = NULL;
    w->id = 0;
}

static uint32_t window_atom(window* w, const char* name) {
    const xcb_cookie cookie = xcb.xcb_intern_atom(w->connection, 0, (uint16_t)strlen(name), name);
    xcb_atom_reply* reply = xcb.xcb_intern_atom_reply(w->connection, cookie, NULL);
    const uint32_t atom = reply ? reply->atom : 0;
    free(reply);
    return atom;
}

// Returns an error, or NULL.
static lean_obj_res window_create(window* w, b_lean_obj_arg title, uint32_t width, uint32_t height) {
    const char* driver = getenv("LRHI_WINDOW");
    if (driver && strcmp(driver, "wayland") && strcmp(driver, "xcb"))
        return lrhi_error("window: LRHI_WINDOW must be wayland or xcb");
    if (driver ? !strcmp(driver, "wayland") : getenv("WAYLAND_DISPLAY") != NULL) {
        if (wayland_init()) {
            glfw.WindowHint(0x00022001 /* GLFW_CLIENT_API */, 0 /* GLFW_NO_API */);
            w->wayland = glfw.CreateWindow(width, height, lean_string_cstr(title), NULL, NULL);
            if (w->wayland) {
                ++glfw.users;
                return NULL;
            }
            if (!glfw.users) {
                glfw.Terminate();
                dlclose(glfw.library);
            }
        }
        if (driver || !getenv("DISPLAY"))
            return lrhi_error("window: Wayland requires GLFW 3.4 with Wayland support and a running compositor");
    }
    void* library = w->xcb_library = dlopen("libxcb.so.1", RTLD_NOW | RTLD_LOCAL);
    if (!library) {
        return lrhi_error("window: libxcb.so.1 is not installed");
    }
#define X(result, name, arguments)                                                                                     \
    *(void**)&xcb.name = dlsym(library, #name);                                                                        \
    if (!xcb.name) {                                                                                                   \
        return lrhi_error("window: libxcb has no " #name);                                                             \
    }
    XCB_FUNCTIONS(X)
#undef X
    w->connection = xcb.xcb_connect(NULL, NULL);
    if (xcb.xcb_connection_has_error(w->connection)) {
        return lrhi_error("window: cannot connect to an X server; is DISPLAY set?");
    }
    const xcb_screen_iterator screens = xcb.xcb_setup_roots_iterator(xcb.xcb_get_setup(w->connection));
    const xcb_screen* screen = screens.data;
    w->id = xcb.xcb_generate_id(w->connection);
    const uint32_t mask = XCB_INPUT_MASK;
    xcb.xcb_create_window(w->connection, 0 /* the parent's depth */, w->id, screen->root, 0, 0, (uint16_t)width,
                          (uint16_t)height, 0, 1 /* input and output */, screen->root_visual, XCB_CW_EVENT_MASK, &mask);
    const char* text = lean_string_cstr(title);
    // The first of these is for old window managers, and only for Latin letters.
    xcb.xcb_change_property(w->connection, 0, w->id, XCB_ATOM_WM_NAME, XCB_ATOM_STRING, 8, (uint32_t)strlen(text),
                            text);
    xcb.xcb_change_property(w->connection, 0, w->id, window_atom(w, "_NET_WM_NAME"), window_atom(w, "UTF8_STRING"), 8,
                            (uint32_t)strlen(text), text);
    w->state_atom = window_atom(w, "WM_STATE");
    // Ask for a message when the user closes the window. Otherwise the connection would break.
    w->delete_atom = window_atom(w, "WM_DELETE_WINDOW");
    xcb.xcb_change_property(w->connection, 0, w->id, window_atom(w, "WM_PROTOCOLS"), XCB_ATOM_ATOM, 32, 1,
                            &w->delete_atom);
    xcb.xcb_map_window(w->connection, w->id);
    xcb.xcb_flush(w->connection);
    return NULL;
}

static uint8_t window_event_type(const xcb_event* event) { return event->response_type & 0x7f; }

// X11 numbers the buttons of a mouse, and a step of the wheel is a button, too.
static void window_button(window* w, bool down, uint8_t button) {
    static const uint32_t codes[] = {0, LRHI_MOUSE_LEFT, LRHI_MOUSE_MIDDLE, LRHI_MOUSE_RIGHT, 0, 0, 0, 0,
                                     LRHI_MOUSE_BACK, LRHI_MOUSE_FORWARD};
    if (button < sizeof codes / sizeof *codes && codes[button]) {
        window_push(&w->events, down ? LRHI_EVENT_DOWN : LRHI_EVENT_UP, codes[button], 0, 0);
    } else if (down && button >= 4 && button <= 7) {
        window_push(&w->events, LRHI_EVENT_SCROLL, 0, button == 6 ? -120 : button == 7 ? 120 : 0,
                    button == 5 ? -120 : button == 4 ? 120 : 0);
    }
}

static void window_event(window* w, const xcb_event* event) {
    xcb_input_event input;
    memcpy(&input, event, sizeof input);
    switch (window_event_type(event)) {
    case XCB_KEY_PRESS:
        window_push(&w->events, LRHI_EVENT_DOWN, input.detail, 0, 0);
        break;
    case XCB_KEY_RELEASE: {
        // A key that is held repeats by coming up and going down again at the same time.
        w->next = xcb.xcb_poll_for_event(w->connection);
        xcb_input_event next = {0};
        if (w->next) {
            memcpy(&next, w->next, sizeof next);
        }
        if (w->next && window_event_type(w->next) == XCB_KEY_PRESS && next.detail == input.detail &&
            next.time == input.time) {
            free(w->next);
            w->next = NULL;
        } else {
            window_push(&w->events, LRHI_EVENT_UP, input.detail, 0, 0);
        }
        break;
    }
    case XCB_BUTTON_PRESS:
    case XCB_BUTTON_RELEASE:
        window_button(w, window_event_type(event) == XCB_BUTTON_PRESS, input.detail);
        break;
    case XCB_MOTION_NOTIFY:
        window_push(&w->events, LRHI_EVENT_MOVE, 0, input.event_x, input.event_y);
        break;
    case XCB_FOCUS_OUT:
        window_push(&w->events, LRHI_EVENT_BLUR, 0, 0, 0);
        break;
    case XCB_CLIENT_MESSAGE:
        if (event->data[0] == w->delete_atom) {
            window_push(&w->events, LRHI_EVENT_CLOSE, 0, 0, 0);
        }
        break;
    default:
        break;
    }
}

static void window_poll(window* w) {
    if (w->wayland) {
        glfw.PollEvents();
        if (glfw.WindowShouldClose(w->wayland)) window_push(&w->events, LRHI_EVENT_CLOSE, 0, 0, 0);
        return;
    }
    xcb_event* event;
    while ((event = w->next ? w->next : xcb.xcb_poll_for_event(w->connection))) {
        w->next = NULL;
        window_event(w, event);
        free(event);
    }
    if (xcb.xcb_connection_has_error(w->connection)) {
        window_push(&w->events, LRHI_EVENT_CLOSE, 0, 0, 0);
    }
}

// The window manager writes this down. Without one, no window is minimized.
static bool window_minimized(window* w) {
    const xcb_cookie cookie =
        xcb.xcb_get_property(w->connection, 0, w->id, w->state_atom, w->state_atom, 0, 1 /* word */);
    xcb_property_reply* reply = xcb.xcb_get_property_reply(w->connection, cookie, NULL);
    const bool minimized = reply && reply->format == 32 && reply->value_len && reply->value[0] == WM_ICONIC_STATE;
    free(reply);
    return minimized;
}

static uint64_t window_size(window* w) {
    if (w->wayland) {
        int width = 0, height = 0;
        wayland_size(w->wayland, &width, &height);
        return lrhi_pack_size(width, height);
    }
    if (window_minimized(w)) {
        return 0;
    }
    xcb_geometry_reply* reply =
        xcb.xcb_get_geometry_reply(w->connection, xcb.xcb_get_geometry(w->connection, w->id), NULL);
    const uint64_t size = reply ? lrhi_pack_size(reply->width, reply->height) : 0;
    free(reply);
    return size;
}

static void window_resize(window* w, uint32_t width, uint32_t height) {
    if (w->wayland) {
        glfw.SetWindowSize(w->wayland, width, height);
        return;
    }
    const uint32_t size[] = {width, height};
    xcb.xcb_configure_window(w->connection, w->id, XCB_CONFIG_WIDTH_AND_HEIGHT, size);
    xcb.xcb_flush(w->connection);
}

static lrhi_window window_get(const window* w) {
    if (w->wayland)
        return (lrhi_window) {glfw.GetWaylandDisplay(), (uintptr_t)glfw.GetWaylandWindow(w->wayland),
                              w->wayland, wayland_size};
    return (lrhi_window) {.connection = w->connection, .id = w->id};
}

#elif defined(LRHI_APPKIT)

extern uint64_t lrhi_mtl_window_size(uint64_t layer, void* view, bool presented);
#import <AppKit/AppKit.h>
#import <QuartzCore/CAMetalLayer.h>

// The view that fills a window. Metal draws to its layer.
@interface LRHIView : NSView
@end
@implementation LRHIView
- (CALayer*)makeBackingLayer {
    return [CAMetalLayer layer];
}
- (BOOL)acceptsFirstResponder {
    return YES;
}
- (void)keyDown:(NSEvent*)event {
    (void)event; // AppKit would beep.
}
- (void)viewDidChangeBackingProperties {
    [super viewDidChangeBackingProperties];
    self.layer.contentsScale = self.window.backingScaleFactor;
}
@end

@interface LRHIWindow : NSObject <NSWindowDelegate> {
  @public
    NSWindow* window;
    LRHIView* view;
    window_events* events;
}
@end
@implementation LRHIWindow
- (BOOL)windowShouldClose:(NSWindow*)sender {
    (void)sender;
    window_push(events, LRHI_EVENT_CLOSE, 0, 0, 0);
    return NO; // The program closes the window itself, after the swapchain is gone.
}
- (void)windowDidResignKey:(NSNotification*)notification {
    (void)notification;
    window_push(events, LRHI_EVENT_BLUR, 0, 0, 0);
}
@end

// The one of ours that a window belongs to, or nil.
static LRHIWindow* window_owner(NSWindow* window) {
    id owner = window.delegate;
    return [owner isKindOfClass:[LRHIWindow class]] ? owner : nil;
}

// To quit the program is to close its windows. AppKit would end the process at once.
@interface LRHIApplication : NSObject <NSApplicationDelegate>
@end
@implementation LRHIApplication
- (NSApplicationTerminateReply)applicationShouldTerminate:(NSApplication*)application {
    for (NSWindow* window in application.windows) {
        [window_owner(window) windowShouldClose:window];
    }
    return NSTerminateCancel;
}
@end

typedef struct window {
    uint64_t layer;
    void* view;
    bool presented;
    void* self; // A retained LRHIWindow.
    window_events events;
} window;

static LRHIWindow* window_self(const window* w) { return (__bridge LRHIWindow*)w->self; }

static void window_start_application(void) {
    static LRHIApplication* delegate;
    if (delegate) {
        return;
    }
    delegate = [LRHIApplication new];
    [NSApplication sharedApplication];
    NSApp.delegate = delegate;
    // A program without a bundle would get no keyboard otherwise.
    [NSApp setActivationPolicy:NSApplicationActivationPolicyRegular];
    NSMenu* bar = [NSMenu new];
    NSMenuItem* item = [bar addItemWithTitle:@"" action:nil keyEquivalent:@""];
    item.submenu = [NSMenu new];
    [item.submenu addItemWithTitle:@"Quit" action:@selector(terminate:) keyEquivalent:@"q"];
    NSApp.mainMenu = bar;
    [NSApp finishLaunching];
}

static void window_destroy(window* w) {
    w->layer = 0;
    if (!w->self) {
        return;
    }
    @autoreleasepool {
        LRHIWindow* self = (__bridge_transfer LRHIWindow*)w->self;
        w->self = NULL;
        self->window.delegate = nil;
        [self->window close];
    }
}

static void window_resize(window* w, uint32_t width, uint32_t height) {
    @autoreleasepool {
        LRHIWindow* self = window_self(w);
        const NSSize pixels = NSMakeSize(width, height);
        [self->window setContentSize:[self->view convertSizeFromBacking:pixels]];
    }
}

// Only the main thread may use AppKit, but Lean runs `main` on a new thread, for a larger stack. It reads
// this variable right before that. It stays set, since changing it later is not safe with several threads.
__attribute__((constructor)) static void window_keep_main_thread(void) { setenv("LEAN_MAIN_USE_THREAD", "0", 0); }

// Returns an error, or NULL.
static lean_obj_res window_create(window* w, b_lean_obj_arg title, uint32_t width, uint32_t height) {
    if (![NSThread isMainThread]) {
        return lrhi_error("window: macOS allows windows only on the main thread. `main` runs on it, unless "
                          "LEAN_MAIN_USE_THREAD is set to something else than 0");
    }
    @autoreleasepool {
        window_start_application();
        const NSWindowStyleMask style = NSWindowStyleMaskTitled | NSWindowStyleMaskClosable |
                                        NSWindowStyleMaskMiniaturizable | NSWindowStyleMaskResizable;
        LRHIWindow* self = [LRHIWindow new];
        self->events = &w->events;
        self->window = [[NSWindow alloc] initWithContentRect:NSMakeRect(0, 0, width, height)
                                                   styleMask:style
                                                     backing:NSBackingStoreBuffered
                                                       defer:NO];
        if (!self->window) {
            return lrhi_error("window: could not create an NSWindow");
        }
        w->self = (__bridge_retained void*)self;
        self->window.releasedWhenClosed = NO; // It is counted like any other object.
        self->window.title = @(lean_string_cstr(title));
        self->window.delegate = self;
        self->window.acceptsMouseMovedEvents = YES;
        self->view = [LRHIView new];
        self->view.wantsLayer = YES;
        self->window.contentView = self->view;
        window_resize(w, width, height); // Only now is it known how large a pixel is.
        [self->window center];
        [self->window makeFirstResponder:self->view];
        [self->window makeKeyAndOrderFront:nil];
        [NSApp activate];
        return NULL;
    }
}

// Which of the keys left and right is down is only in the bits for devices.
static bool window_modifier_down(uint16_t code, NSEventModifierFlags flags) {
    switch (code) {
    case 0x3b: return flags & 0x0001; // Left control.
    case 0x38: return flags & 0x0002; // Left shift.
    case 0x3c: return flags & 0x0004; // Right shift.
    case 0x37: return flags & 0x0008; // Left command.
    case 0x36: return flags & 0x0010; // Right command.
    case 0x3a: return flags & 0x0020; // Left option.
    case 0x3d: return flags & 0x0040; // Right option.
    case 0x3e: return flags & 0x2000; // Right control.
    default: return false;
    }
}

static void window_event(LRHIWindow* self, NSEvent* event) {
    static const uint32_t buttons[] = {LRHI_MOUSE_LEFT, LRHI_MOUSE_RIGHT, LRHI_MOUSE_MIDDLE, LRHI_MOUSE_BACK,
                                       LRHI_MOUSE_FORWARD};
    window_events* events = self->events;
    switch (event.type) {
    case NSEventTypeKeyDown:
        window_push(events, LRHI_EVENT_DOWN, event.keyCode, 0, 0);
        break;
    case NSEventTypeKeyUp:
        window_push(events, LRHI_EVENT_UP, event.keyCode, 0, 0);
        break;
    case NSEventTypeFlagsChanged:
        if (event.keyCode == 0x39) { // Caps lock only tells that it has changed.
            window_push(events, LRHI_EVENT_DOWN, event.keyCode, 0, 0);
            window_push(events, LRHI_EVENT_UP, event.keyCode, 0, 0);
        } else {
            window_push(events, window_modifier_down(event.keyCode, event.modifierFlags) ? LRHI_EVENT_DOWN
                                                                                         : LRHI_EVENT_UP,
                        event.keyCode, 0, 0);
        }
        break;
    case NSEventTypeLeftMouseDown:
    case NSEventTypeRightMouseDown:
    case NSEventTypeOtherMouseDown:
    case NSEventTypeLeftMouseUp:
    case NSEventTypeRightMouseUp:
    case NSEventTypeOtherMouseUp:
    case NSEventTypeMouseMoved:
    case NSEventTypeLeftMouseDragged:
    case NSEventTypeRightMouseDragged:
    case NSEventTypeOtherMouseDragged: {
        const NSPoint at = [self->view convertPoint:event.locationInWindow fromView:nil];
        const NSRect area = self->view.bounds;
        const bool inside = NSPointInRect(at, area);
        const NSEventMask downs =
            NSEventMaskLeftMouseDown | NSEventMaskRightMouseDown | NSEventMaskOtherMouseDown;
        const NSEventMask ups = NSEventMaskLeftMouseUp | NSEventMaskRightMouseUp | NSEventMaskOtherMouseUp;
        const NSEventMask mask = NSEventMaskFromType(event.type);
        const NSInteger button = mask & (NSEventMaskLeftMouseDown | NSEventMaskLeftMouseUp)     ? 0
                                 : mask & (NSEventMaskRightMouseDown | NSEventMaskRightMouseUp) ? 1
                                                                                                : event.buttonNumber;
        if (mask & (downs | ups)) {
            // The title bar and the edges belong to AppKit.
            if ((inside || mask & ups) && button < 5) {
                window_push(events, mask & downs ? LRHI_EVENT_DOWN : LRHI_EVENT_UP, buttons[button], 0, 0);
            }
        } else if (inside || event.type != NSEventTypeMouseMoved) {
            // AppKit counts points from the bottom.
            const CGFloat scale = self->window.backingScaleFactor;
            window_push(events, LRHI_EVENT_MOVE, 0, (int32_t)floor(at.x * scale),
                        (int32_t)floor((NSMaxY(area) - at.y) * scale));
        }
        break;
    }
    case NSEventTypeScrollWheel: {
        // A touchpad scrolls by points, and ten of them make a step.
        const CGFloat unit = event.hasPreciseScrollingDeltas ? 12.0 : 120.0;
        const int32_t x = (int32_t)lround(-event.scrollingDeltaX * unit);
        const int32_t y = (int32_t)lround(event.scrollingDeltaY * unit);
        if (x || y) {
            window_push(events, LRHI_EVENT_SCROLL, 0, x, y);
        }
        break;
    }
    default:
        break;
    }
}

static void window_poll(window* w) {
    if (!w->self) return; // The events of all windows come in one queue.
    @autoreleasepool {
        NSEvent* event;
        while ((event = [NSApp nextEventMatchingMask:NSEventMaskAny
                                           untilDate:nil
                                              inMode:NSDefaultRunLoopMode
                                             dequeue:YES])) {
            LRHIWindow* owner = window_owner(event.window);
            if (owner) {
                window_event(owner, event);
            }
            [NSApp sendEvent:event];
        }
    }
}

uint64_t lrhi_layer_size(void* layer) {
    @autoreleasepool {
        NSView* view = (NSView*)((__bridge CAMetalLayer*)layer).delegate;
        if (!view || view.window.miniaturized) {
            return 0;
        }
        const NSSize pixels = [view convertSizeToBacking:view.bounds.size];
        return lrhi_pack_size((uint32_t)pixels.width, (uint32_t)pixels.height);
    }
}

static lrhi_window window_get(window* w) {
    if (w->layer) return (lrhi_window) {.connection = w->view, .id = w->layer, .presented = &w->presented};
    if (!w->self) return (lrhi_window){0};
    LRHIWindow* owner = window_self(w);
    return (lrhi_window){.connection = (__bridge void*)owner->view, .id = (uint64_t)(uintptr_t)(__bridge void*)owner->view.layer, .presented = &w->presented};
}

static uint64_t window_size(window* w) { if (w->layer) return lrhi_mtl_window_size(w->layer, w->view, w->presented); return lrhi_layer_size((void*)(uintptr_t)window_get(w).id); }

#else
extern uint64_t lrhi_mtl_window_size(uint64_t layer, void* view, bool presented);
typedef struct window {
    uint64_t layer;
    void* view;
    bool presented;
    window_events events;
} window;

static void window_destroy(window* w) { w->layer = 0; w->view = NULL; }

static lean_obj_res window_create(window* w, b_lean_obj_arg title, uint32_t width, uint32_t height) {
    (void)w;
    (void)title;
    (void)width;
    (void)height;
    return lrhi_error("window: build with -KappKit=1 for owned windows");
}

static void window_poll(window* w) { (void)w; }

static uint64_t window_size(window* w) {
    return lrhi_mtl_window_size(w->layer, w->view, w->presented);
}

static void window_resize(window* w, uint32_t width, uint32_t height) {
    (void)w;
    (void)width;
    (void)height;
}

static lrhi_window window_get(window* w) {
    return (lrhi_window) {.connection = w->view, .id = w->layer, .presented = &w->presented};
}

#endif

static lean_external_class* window_class;

static window* window_of(b_lean_obj_arg w) { return (window*)lean_get_external_data(w); }

static void window_finalize(void* data) {
    window* w = (window*)data;
    window_destroy(w);
    free(w->events.at);
    free(w);
}

LRHI_API lrhi_window lrhi_window_get(b_lean_obj_arg w) { return window_get(window_of(w)); }

LRHI_API lean_obj_res lrhi_window_borrow(uint64_t handle, uint64_t view) {
    if (!handle) return lrhi_error("window: null borrowed handle");
#if defined(__APPLE__) || defined(_WIN32)
#ifdef __APPLE__
    if (!view) return lrhi_error("window: expected an NSView with the CAMetalLayer");
#else
    if (view) return lrhi_error("window: an HWND does not take a view");
    HMODULE lib = GetModuleHandleW(L"user32.dll");
    BOOL (WINAPI *valid)(HWND) = lib ? (void*)GetProcAddress(lib, "IsWindow") : NULL;
    if (!valid || !valid((HWND)(uintptr_t)handle)) return lrhi_error("window: invalid HWND");
#endif
    window* w = calloc(1, sizeof *w);
    if (!w) lean_internal_panic_out_of_memory();
#ifdef __APPLE__
    w->layer = handle;
    w->view = (void*)(uintptr_t)view;
#else
    w->handle = (HWND)(uintptr_t)handle;
    w->borrowed = true;
#endif
    if (!window_class) window_class = lean_register_external_class(window_finalize, lrhi_no_children);
    return lean_io_result_mk_ok(lean_alloc_external(window_class, w));
#else
    (void)view;
    return lrhi_error("window: borrowing requires an HWND or CAMetalLayer");
#endif
}

LRHI_API lean_obj_res lrhi_window_open(b_lean_obj_arg title, uint32_t width, uint32_t height) {
    if (width == 0 || height == 0 || width > INT16_MAX || height > INT16_MAX) {
        return lrhi_error("window: %ux%u is not a size that a window can have", width, height);
    }
    window* w = calloc(1, sizeof *w);
    if (!w) {
        lean_internal_panic_out_of_memory();
    }
    lean_obj_res error = window_create(w, title, width, height);
    if (error) {
        window_finalize(w);
        return error;
    }
    if (!window_class) {
        window_class = lean_register_external_class(window_finalize, lrhi_no_children);
    }
    return lean_io_result_mk_ok(lean_alloc_external(window_class, w));
}

LRHI_API lean_obj_res lrhi_window_close(b_lean_obj_arg w) {
    window_destroy(window_of(w));
    return lrhi_ok();
}

LRHI_API lean_obj_res lrhi_window_poll(b_lean_obj_arg w) {
    window* self = window_of(w);
    if (window_get(self).id) {
        window_poll(self);
    }
    const lrhi_event none = {0};
    lean_obj_res bytes = lrhi_ok_bytes(self->events.count ? self->events.at : &none,
                                       self->events.count * sizeof(lrhi_event));
    self->events.count = 0;
    return bytes;
}

LRHI_API lean_obj_res lrhi_window_size(b_lean_obj_arg w) {
    window* self = window_of(w);
    return lrhi_ok_u64(window_get(self).id ? window_size(self) : 0);
}

LRHI_API lean_obj_res lrhi_window_resize(b_lean_obj_arg w, uint32_t width, uint32_t height) {
    window* self = window_of(w);
    if (width == 0 || height == 0 || width > INT16_MAX || height > INT16_MAX) {
        return lrhi_error("window: %ux%u is not a size that a window can have", width, height);
    }
    #if defined(__APPLE__) && defined(LRHI_APPKIT)
    if (self->layer) return lrhi_ok();
    #endif
    if (window_get(self).id) {
        window_resize(self, width, height);
    }
    return lrhi_ok();
}
