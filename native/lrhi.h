// Shared by the native shims. The Lean declarations are in LRHI/Backend/*.lean.
//
// Every value that arrives here has been validated and lowered in Lean. The shims make the
// native calls and report native failures. They hold no policy.
#pragma once

#include <lean/lean.h>
#include <stdarg.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>

#ifdef __cplusplus
#define LRHI_API extern "C" LEAN_EXPORT
#else
#define LRHI_API LEAN_EXPORT
#endif

// Lean traverses external objects when sharing a closure with a worker.
// These native handles own no Lean objects.
static inline void lrhi_no_children(void* data, b_lean_obj_arg visitor) {
    (void)data;
    (void)visitor;
}

// Command buffers in flight before `begin` waits. `acquireSlots` in Lean is the same.
enum { LRHI_FRAMES = 3 };

// SamplerDesc.code packs filter, U, V and comparison in mixed radix.
enum { LRHI_SAMPLERS = 23 * 3 * 3 * 9 };
typedef struct lrhi_sampler {
    unsigned filter, anisotropy, u, v, compare;
} lrhi_sampler;

static inline lrhi_sampler lrhi_sampler_at(unsigned ref) {
    const unsigned mode = ref % 23;
    const lrhi_sampler s = {mode < 8 ? mode : 7, mode < 8 ? 1 : mode - 6,
                            ref / 23 % 3, ref / 69 % 3, ref / 207};
    return s;
}

// RasterState.code
enum { LRHI_WIREFRAME = 1, LRHI_CULL_FRONT = 2, LRHI_CULL_BACK = 4, LRHI_CLOCKWISE = 8 };

// BlendMode.code. Factor tables follow BlendFactor.code in each backend.
typedef struct lrhi_blend {
    uint8_t enabled, src_rgb, dst_rgb, src_alpha, dst_alpha;
} lrhi_blend;

static inline lrhi_blend lrhi_unpack_blend(uint16_t code) {
    const lrhi_blend result = {(uint8_t)(code >> 12), (uint8_t)(code & 7), (uint8_t)((code >> 3) & 7),
                               (uint8_t)((code >> 6) & 7), (uint8_t)((code >> 9) & 7)};
    return result;
}

// TextureInfo.viewMip packs a native pixel format alongside the mip of sampled views.
static inline uint32_t lrhi_view_mip(uint64_t word) { return (uint32_t)word & 0xffff; }
static inline uint32_t lrhi_view_format(uint64_t word) { return ((uint32_t)word >> 16); }
enum { LRHI_FORMAT_VIEWS = 64 };

// The low three bits represent PresentMode.bit.
enum { LRHI_FIFO = 1, LRHI_IMMEDIATE = 2, LRHI_MAILBOX = 4, LRHI_FEEDBACK = 8, LRHI_SURFACE_VIEWS = 16 };
enum { LRHI_UNKNOWN = 0, LRHI_UNSUPPORTED = 1, LRHI_DROPPED = 2, LRHI_HISTORY = 64 };
typedef struct lrhi_present_record {
    uint64_t point;
    uint64_t time;
    uint32_t id;
} lrhi_present_record;

// A device can submit offscreen work between any two presents. Use a per-surface
// cursor so those points cannot evict display feedback from the 64-present ring.
typedef struct lrhi_present_history {
    lrhi_present_record records[LRHI_HISTORY];
    unsigned next;
} lrhi_present_history;

static inline unsigned lrhi_reserve_present(lrhi_present_history* history, uint64_t point) {
    const unsigned slot = history->next;
    history->next = (slot + 1) % LRHI_HISTORY;
    const lrhi_present_record fresh = {point, LRHI_UNKNOWN, 0};
    history->records[slot] = fresh;
    return slot;
}

static inline void lrhi_finish_present(lrhi_present_history* history, unsigned slot, uint64_t point, uint64_t time) {
    // A late completion can outlive its slot.
    if (history->records[slot].point == point) history->records[slot].time = time;
}

static inline uint64_t lrhi_present_time(const lrhi_present_history* history, uint64_t point) {
    for (unsigned i = 0; i < LRHI_HISTORY; ++i)
        if (history->records[i].point == point) return history->records[i].time;
    return LRHI_UNKNOWN;
}

// What a swapchain needs to know about a window. On X11 the connection is an xcb_connection_t, and
// on Windows it is null and the id is the HWND.
// What happens to a window. `InputEvent.decode` in LRHI/Input.lean takes them apart.
enum {
    LRHI_EVENT_DOWN = 0, // The code is the system's own number of a key, or one of the buttons below.
    LRHI_EVENT_UP = 1,
    LRHI_EVENT_MOVE = 2,   // To (x, y), in pixels from the top left of the drawing area.
    LRHI_EVENT_SCROLL = 3, // By (x, y) to the right and up, in 1/120 of a step.
    LRHI_EVENT_BLUR = 4,   // The keyboard goes to another window.
    LRHI_EVENT_CLOSE = 5
};

enum {
    LRHI_MOUSE_LEFT = 0x1000,
    LRHI_MOUSE_RIGHT = 0x1001,
    LRHI_MOUSE_MIDDLE = 0x1002,
    LRHI_MOUSE_BACK = 0x1003,
    LRHI_MOUSE_FORWARD = 0x1004
};

typedef struct lrhi_event {
    uint32_t kind;
    uint32_t code;
    int32_t x;
    int32_t y;
} lrhi_event;

typedef struct lrhi_window {
    void* connection;
    uint64_t id; // Zero once the window is closed.
    // Wayland supplies a wl_display, wl_surface and a live framebuffer size.
    void* wayland_window;
    void (*framebuffer_size)(void*, int*, int*);
#ifdef __APPLE__
    bool* presented; // Owned by the enclosing borrowed window.
#endif
} lrhi_window;

LRHI_API lrhi_window lrhi_window_get(b_lean_obj_arg window);

// `unpackSize` in LRHI/Window.lean takes it apart.
static inline uint64_t lrhi_pack_size(uint32_t width, uint32_t height) { return (uint64_t)width << 32 | height; }

enum { LRHI_MEMORY_GPU = 0, LRHI_MEMORY_UPLOAD = 1, LRHI_MEMORY_READBACK = 2 };

// One element of the array that `encodeBarriers` packs.
typedef struct lrhi_barrier {
    uint64_t is_texture;
    uint64_t resource;
    uint64_t mip, mips;
    uint64_t layer, layers;
    uint64_t src_stages;
    uint64_t src_access;
    uint64_t dst_stages;
    uint64_t dst_access;
    uint64_t old_layout;
    uint64_t new_layout;
} lrhi_barrier;

static inline size_t lrhi_barrier_count(b_lean_obj_arg packed) {
    return lean_sarray_size(packed) / sizeof(lrhi_barrier);
}

static inline lrhi_barrier lrhi_barrier_at(b_lean_obj_arg packed, size_t i) {
    lrhi_barrier b;
    memcpy(&b, lean_sarray_cptr(packed) + i * sizeof b, sizeof b);
    return b;
}

enum { LRHI_MAX_BINDINGS = 31 };

enum { LRHI_BINDING_UNIFORM = 0, LRHI_BINDING_READ = 1, LRHI_BINDING_WRITE = 2,
       LRHI_BINDING_SAMPLED_IMAGE = 3, LRHI_BINDING_STORAGE_IMAGE = 4, LRHI_BINDING_PUSH = 5,
       LRHI_BINDING_SAMPLER = 6 };

// One element of the array that `encodeBindings` packs.
typedef struct lrhi_binding {
    uint64_t kind;
    uint64_t slot;
    uint64_t size;
    uint64_t array_index;
    uint64_t space;
} lrhi_binding;

// The buffer slots of a pipeline. Every native pipeline starts with one.
typedef struct lrhi_bindings {
    uint32_t count;
    lrhi_binding at[LRHI_MAX_BINDINGS];
} lrhi_bindings;

static inline lrhi_bindings lrhi_unpack_bindings(b_lean_obj_arg packed) {
    lrhi_bindings b;
    b.count = (uint32_t)(lean_sarray_size(packed) / sizeof(lrhi_binding));
    memcpy(b.at, lean_sarray_cptr(packed), lean_sarray_size(packed));
    return b;
}

// The seven words and the null-terminated semantic from encodeVertexElements.
enum { LRHI_MAX_STREAMS = 16, LRHI_MAX_ATTRIBUTES = 16 };
typedef struct lrhi_vertex_element {
    uint64_t stream, location, offset, format, stride, per_instance, semantic_index;
    char semantic[64];
} lrhi_vertex_element;

static inline uint32_t lrhi_unpack_elements(b_lean_obj_arg bytes, lrhi_vertex_element out[LRHI_MAX_ATTRIBUTES]) {
    size_t size = lean_sarray_size(bytes);
    if (size > LRHI_MAX_ATTRIBUTES * sizeof(*out) || size % sizeof(*out)) return 0;
    if (size) memcpy(out, lean_sarray_cptr(bytes), size);
    return (uint32_t)(size / sizeof(*out));
}

// The first ten words from DrawBuffers.encode. Zero handles select direct, non-indexed drawing.
typedef struct lrhi_draw_buffers {
    uint64_t indices, index_offset, index_bytes, arguments, argument_offset, stencil_ref;
    float bias, slope;
    uint64_t rate, rate_image;
    int32_t base_vertex; // Reinterpret as an unsigned start for non-indexed draws.
    uint32_t first_instance;
} lrhi_draw_buffers;

static inline lrhi_draw_buffers lrhi_unpack_draw(b_lean_obj_arg bytes) {
    lrhi_draw_buffers draw;
    if (lean_sarray_size(bytes) >= sizeof(draw)) memcpy(&draw, lean_sarray_cptr(bytes), sizeof(draw));
    else memset(&draw, 0, sizeof(draw));
    return draw;
}

// Four words per fixed-function stream follow the draw header.
typedef struct lrhi_vertex_buffer {
    uint64_t buffer, offset, size, stride;
} lrhi_vertex_buffer;

static inline uint32_t lrhi_unpack_streams(b_lean_obj_arg bytes, lrhi_vertex_buffer out[LRHI_MAX_STREAMS]) {
    size_t size = lean_sarray_size(bytes);
    if (size <= sizeof(lrhi_draw_buffers)) return 0;
    size -= sizeof(lrhi_draw_buffers);
    if (size > LRHI_MAX_STREAMS * sizeof(*out) || size % sizeof(*out)) return 0;
    memcpy(out, lean_sarray_cptr(bytes) + sizeof(lrhi_draw_buffers), size);
    return (uint32_t)(size / sizeof(*out));
}

typedef struct lrhi_image_copy {
    uint64_t src, dst, src_mip, src_layer, src_x, src_y, dst_mip, dst_layer, dst_x, dst_y, width, height;
} lrhi_image_copy;

static inline lrhi_image_copy lrhi_unpack_copy(b_lean_obj_arg bytes) {
    lrhi_image_copy c;
    memcpy(&c, lean_sarray_cptr(bytes), sizeof(c));
    return c;
}

typedef struct lrhi_viewport {
    uint64_t x, y, width, height;
    double min_depth, max_depth;
    uint64_t left, top, w, h;
} lrhi_viewport;

static inline uint32_t lrhi_unpack_viewports(b_lean_obj_arg bytes, lrhi_viewport out[16]) {
    size_t size = lean_sarray_size(bytes);
    if (!size || size > 16 * sizeof(*out) || size % sizeof(*out)) return 0;
    memcpy(out, lean_sarray_cptr(bytes), size);
    return (uint32_t)(size / sizeof(*out));
}

enum { LRHI_MAX_TARGETS = 8 };

enum { LRHI_LOAD_CLEAR = 0, LRHI_LOAD_KEEP = 1, LRHI_LOAD_DISCARD = 2 };

// One element of the array that `encodeTargets` packs.
typedef struct lrhi_target {
    uint64_t texture;
    uint64_t format;
    uint64_t mip;
    uint64_t layer;
    uint64_t load;
    uint64_t discard_after;
    uint64_t samples;
    double clear[4];
} lrhi_target;

typedef struct lrhi_targets {
    uint32_t count;
    lrhi_target at[LRHI_MAX_TARGETS + 1]; // Optional final depth attachment.
} lrhi_targets;

static inline lrhi_targets lrhi_unpack_targets(b_lean_obj_arg packed) {
    lrhi_targets t;
    t.count = (uint32_t)(lean_sarray_size(packed) / sizeof(lrhi_target));
    memcpy(t.at, lean_sarray_cptr(packed), lean_sarray_size(packed));
    return t;
}

static inline uint32_t lrhi_ref_count(b_lean_obj_arg packed) {
    return (uint32_t)(lean_sarray_size(packed) / sizeof(uint64_t));
}

// Element of the array that `encodeRefs` packs.
static inline uint64_t lrhi_ref_at(b_lean_obj_arg packed, size_t i) {
    uint64_t ref;
    memcpy(&ref, lean_sarray_cptr(packed) + i * sizeof ref, sizeof ref);
    return ref;
}

static inline bool lrhi_push_words(b_lean_obj_arg packed, uint32_t count, uint64_t size, uint32_t words[32]) {
    if (!size || size > 128 || size % 4 || lrhi_ref_count(packed) != 3 * count + size / 4) return false;
    for (uint32_t i = 0; i < size / 4; ++i) words[i] = (uint32_t)lrhi_ref_at(packed, 3 * count + i);
    return true;
}

static inline lean_obj_res lrhi_ok(void) { return lean_io_result_mk_ok(lean_box(0)); }
static inline lean_obj_res lrhi_ok_u32(uint32_t v) { return lean_io_result_mk_ok(lean_box_uint32(v)); }
static inline lean_obj_res lrhi_ok_u64(uint64_t v) { return lean_io_result_mk_ok(lean_box_uint64(v)); }

// ValidationReport.decode. The first field determines whether the counts are meaningful.
enum { LRHI_VALIDATION_OFF, LRHI_VALIDATION_UNSUPPORTED, LRHI_VALIDATION_INCOMPLETE, LRHI_VALIDATION_SUPPORTED };

static inline lean_obj_res lrhi_ok_validation(uint32_t status, const uint64_t* counts, uint64_t failures) {
    lean_object* data = lean_mk_empty_array();
    data = lean_array_push(data, lean_box_uint64(status));
    for (unsigned i = 0; i < 3; ++i) data = lean_array_push(data, lean_box_uint64(counts ? counts[i] : 0));
    data = lean_array_push(data, lean_box_uint64(failures));
    return lean_io_result_mk_ok(data);
}

static inline lean_obj_res lrhi_error(const char* format, ...) {
    char message[512];
    va_list args;
    va_start(args, format);
    vsnprintf(message, sizeof message, format, args);
    va_end(args);
    return lean_io_result_mk_error(lean_mk_io_user_error(lean_mk_string(message)));
}

static inline lean_obj_res lrhi_ok_bytes(const void* data, size_t size) {
    lean_object* bytes = lean_alloc_sarray(1, size, size);
    memcpy(lean_sarray_cptr(bytes), data, size);
    return lean_io_result_mk_ok(bytes);
}

static inline lean_obj_res lrhi_ok_needs(uint64_t size, uint64_t align, uint64_t pool, bool alone) {
    const uint64_t words[4] = {size, align, pool, alone};
    lean_object* bytes = lean_alloc_sarray(1, sizeof words, sizeof words);
    memcpy(lean_sarray_cptr(bytes), words, sizeof words);
    return lean_io_result_mk_ok(bytes);
}
