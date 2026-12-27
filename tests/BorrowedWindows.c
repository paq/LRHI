#define _WIN32_WINNT 0x0A00
#include "../native/lrhi.h"
#include <windows.h>

static void pump(void) {
    MSG m;
    while (PeekMessageW(&m, NULL, 0, 0, PM_REMOVE)) {
        TranslateMessage(&m);
        DispatchMessageW(&m);
    }
}

LRHI_API lean_obj_res test_hwnd_create(uint8_t composition) {
    HWND w = CreateWindowExW(WS_EX_NOACTIVATE | WS_EX_TOOLWINDOW |
        (composition ? WS_EX_NOREDIRECTIONBITMAP : 0), L"STATIC", L"LRHI test",
        WS_POPUP, 0, 0, 16, 16, NULL, NULL, GetModuleHandleW(NULL), NULL);
    if (!w) return lrhi_error("CreateWindowExW failed");
    ShowWindow(w, SW_SHOWNOACTIVATE);
    pump();
    return lrhi_ok_u64((uintptr_t)w);
}

LRHI_API lean_obj_res test_hwnd_size(uint64_t handle, uint32_t size) {
    HWND w = (HWND)(uintptr_t)handle;
    if (!IsWindow(w)) return lrhi_error("host destroyed by borrower");
    ShowWindow(w, size ? SW_SHOWNOACTIVATE : SW_SHOWMINNOACTIVE);
    if (size && !SetWindowPos(w, NULL, 0, 0, size, size, SWP_NOZORDER | SWP_NOACTIVATE))
        return lrhi_error("SetWindowPos failed");
    pump();
    return lrhi_ok();
}

LRHI_API lean_obj_res test_hwnd_close(uint64_t handle) {
    return DestroyWindow((HWND)(uintptr_t)handle) ? lrhi_ok() : lrhi_error("DestroyWindow failed");
}

LRHI_API lean_obj_res test_hwnd_minimize(b_lean_obj_arg window, uint8_t minimized) {
    HWND w = (HWND)(uintptr_t)lrhi_window_get(window).id;
    ShowWindow(w, minimized ? SW_SHOWMINNOACTIVE : SW_RESTORE);
    pump();
    if (!!IsIconic(w) != !!minimized) return lrhi_error("unexpected window state");
    return lrhi_ok();
}
