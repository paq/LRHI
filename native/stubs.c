// Lean links the functions of every backend. A backend that this platform does not have gets
// these definitions, which fail with a message.
#include "lrhi.h"

#define LRHI_STUB_BACKEND(prefix, name)                                                                                \
    static lean_obj_res prefix##_missing(void) { return lrhi_error(name " is not available on this platform"); }       \
    LRHI_API lean_obj_res prefix##_open(uint8_t a, uint8_t b, uint32_t i) { (void)i;(void)a; (void)b; return prefix##_missing(); }         \
    LRHI_API lean_obj_res prefix##_enumerate(void) { return prefix##_missing(); }                                     \
    LRHI_API lean_obj_res prefix##_capabilities(b_lean_obj_arg d) { (void)d; return prefix##_missing(); }              \
    LRHI_API lean_obj_res prefix##_format_properties(b_lean_obj_arg d, uint32_t f) {                                   \
        (void)d; (void)f; return prefix##_missing(); }                                                                 \
    LRHI_API lean_obj_res prefix##_adapter_name(b_lean_obj_arg d) { (void)d; return prefix##_missing(); }              \
    LRHI_API lean_obj_res prefix##_diagnostics(b_lean_obj_arg d, uint32_t s) {                                       \
        (void)d; (void)s; return prefix##_missing(); }                                                                 \
    LRHI_API lean_obj_res prefix##_debug_label(b_lean_obj_arg d, uint32_t k, b_lean_obj_arg n) {                      \
        (void)d; (void)k; (void)n; return prefix##_missing(); }                                                        \
    LRHI_API lean_obj_res prefix##_validation_report(b_lean_obj_arg d) { (void)d; return prefix##_missing(); }         \
    LRHI_API lean_obj_res prefix##_close(b_lean_obj_arg d) { (void)d; return prefix##_missing(); }                     \
    LRHI_API lean_obj_res prefix##_create_heap(b_lean_obj_arg d, uint64_t p, uint64_t n) { (void)d; (void)p; (void)n; return prefix##_missing(); } \
    LRHI_API lean_obj_res prefix##_destroy_heap(b_lean_obj_arg d, uint64_t n) { (void)d; (void)n; return prefix##_missing(); } \
    LRHI_API lean_obj_res prefix##_buffer_needs(b_lean_obj_arg d, uint64_t s, uint32_t m) {                           \
        (void)d; (void)s; (void)m; return prefix##_missing(); }                                                        \
    LRHI_API lean_obj_res prefix##_create_buffer(b_lean_obj_arg d, uint64_t s, uint32_t m, uint64_t heap, uint64_t offset) { (void)heap; (void)offset;                           \
        (void)d; (void)s; (void)m; return prefix##_missing(); }                                                        \
    LRHI_API lean_obj_res prefix##_destroy_buffer(b_lean_obj_arg d, uint64_t b) {                                      \
        (void)d; (void)b; return prefix##_missing(); }                                                                 \
    LRHI_API lean_obj_res prefix##_write_buffer(b_lean_obj_arg d, uint64_t b, uint64_t o, b_lean_obj_arg x) {          \
        (void)d; (void)b; (void)o; (void)x; return prefix##_missing(); }                                               \
    LRHI_API lean_obj_res prefix##_read_buffer(b_lean_obj_arg d, uint64_t b, uint64_t o, uint64_t s) {                 \
        (void)d; (void)b; (void)o; (void)s; return prefix##_missing(); }                                               \
    LRHI_API lean_obj_res prefix##_texture_needs(b_lean_obj_arg d, uint32_t f, uint32_t w, uint32_t h, uint32_t m,    \
                                                  uint32_t l, uint32_t z, uint8_t r, uint8_t storage, uint32_t samples, uint32_t vf) {                                             \
        (void)d; (void)f; (void)w; (void)h; (void)m; (void)l; (void)z; (void)r; (void)storage; (void)samples; (void)vf; return prefix##_missing(); }                    \
    LRHI_API lean_obj_res prefix##_create_texture(b_lean_obj_arg d, uint32_t f, uint32_t w, uint32_t h, uint32_t m,    \
                                                  uint32_t l, uint32_t z, uint8_t r, uint8_t storage, uint32_t samples, uint32_t vf, uint64_t heap, uint64_t offset) { (void)heap; (void)offset;                                             \
        (void)d; (void)f; (void)w; (void)h; (void)m; (void)l; (void)z; (void)r; (void)storage; (void)samples; (void)vf; return prefix##_missing(); }                    \
    LRHI_API lean_obj_res prefix##_destroy_texture(b_lean_obj_arg d, uint64_t t) {                                     \
        (void)d; (void)t; return prefix##_missing(); }                                                                 \
    LRHI_API lean_obj_res prefix##_create_compute_pipeline(b_lean_obj_arg d, b_lean_obj_arg c, b_lean_obj_arg e,       \
                                                           b_lean_obj_arg b) {                                         \
        (void)d; (void)c; (void)e; (void)b; return prefix##_missing(); }                                               \
    LRHI_API lean_obj_res prefix##_create_graphics_pipeline(b_lean_obj_arg d, b_lean_obj_arg v, b_lean_obj_arg ve,     \
                                                            b_lean_obj_arg f, b_lean_obj_arg fe,                       \
                                                            b_lean_obj_arg b, b_lean_obj_arg attrs, b_lean_obj_arg t,  \
                                                            uint32_t topology, uint8_t raster, uint32_t samples, uint16_t blend_code, uint64_t depth) {                         \
        (void)d; (void)v; (void)ve; (void)topology; (void)raster; (void)samples; (void)blend_code; (void)depth; (void)f; (void)fe; (void)b; (void)attrs; (void)t;                   \
        return prefix##_missing(); }                                                                                   \
    LRHI_API lean_obj_res prefix##_destroy_pipeline(b_lean_obj_arg d, uint64_t p) {                                    \
        (void)d; (void)p; return prefix##_missing(); }                                                                 \
    LRHI_API lean_obj_res prefix##_begin(b_lean_obj_arg d) { (void)d; return prefix##_missing(); }                     \
    LRHI_API lean_obj_res prefix##_barriers(b_lean_obj_arg d, b_lean_obj_arg p) {                                      \
        (void)d; (void)p; return prefix##_missing(); }                                                                 \
    LRHI_API lean_obj_res prefix##_copy_buffer(b_lean_obj_arg d, uint64_t s, uint64_t so, uint64_t t, uint64_t to,     \
                                               uint64_t n) {                                                           \
        (void)d; (void)s; (void)so; (void)t; (void)to; (void)n; return prefix##_missing(); }                           \
    LRHI_API lean_obj_res prefix##_resolve(b_lean_obj_arg d, uint64_t s, uint64_t t, uint32_t w, uint32_t h, uint32_t f) {\
        (void)d; (void)s; (void)t; (void)w; (void)h; (void)f; return prefix##_missing(); }                             \
    LRHI_API lean_obj_res prefix##_copy_image(b_lean_obj_arg d, b_lean_obj_arg region) {                               \
        (void)d; (void)region; return prefix##_missing(); }                                                            \
    LRHI_API lean_obj_res prefix##_copy_texture(b_lean_obj_arg d, uint8_t to, uint64_t b, uint64_t o, uint64_t t,      \
                                                uint32_t p, uint32_t x, uint32_t f, uint32_t m, uint32_t l,            \
                                                uint32_t w, uint32_t h, uint32_t ox, uint32_t oy) {                   \
        (void)ox; (void)oy;                                                                                          \
        (void)d; (void)to; (void)b; (void)o; (void)t; (void)p; (void)x; (void)f; (void)m; (void)l; (void)w; (void)h;   \
        return prefix##_missing(); }                                                                                   \
    LRHI_API lean_obj_res prefix##_dispatch(b_lean_obj_arg d, uint64_t p, b_lean_obj_arg b, uint32_t x, uint32_t y,    \
                                            uint32_t z, uint32_t tx, uint32_t ty, uint32_t tz, uint64_t args, uint64_t offset) {                       \
        (void)d; (void)p; (void)b; (void)x; (void)y; (void)z; (void)tx; (void)ty; (void)tz; (void)args; (void)offset;                            \
        return prefix##_missing(); }                                                                                   \
    LRHI_API lean_obj_res prefix##_begin_render(b_lean_obj_arg d, uint32_t w, uint32_t h, b_lean_obj_arg t) {          \
        (void)d; (void)w; (void)h; (void)t; return prefix##_missing(); }                                               \
    LRHI_API lean_obj_res prefix##_draw(b_lean_obj_arg d, uint64_t p, b_lean_obj_arg b, uint32_t v, uint32_t n, b_lean_obj_arg views, b_lean_obj_arg sources) {\
        (void)d; (void)p; (void)b; (void)v; (void)n; (void)views; (void)sources; return prefix##_missing(); }                         \
    LRHI_API lean_obj_res prefix##_end_render(b_lean_obj_arg d) { (void)d; return prefix##_missing(); }                \
    LRHI_API lean_obj_res prefix##_submit(b_lean_obj_arg d, uint64_t s, uint32_t q, uint64_t dep) { (void)q; (void)dep;                                              \
        (void)d; (void)s; return prefix##_missing(); }                                                                 \
    LRHI_API lean_obj_res prefix##_create_swapchain(b_lean_obj_arg d, b_lean_obj_arg w, uint32_t f, uint32_t m, uint32_t vf) {                  \
        (void)d; (void)w; (void)f; (void)m; (void)vf; return prefix##_missing(); }                                                        \
    LRHI_API lean_obj_res prefix##_destroy_swapchain(b_lean_obj_arg d, uint64_t s) {                                   \
        (void)d; (void)s; return prefix##_missing(); }                                                                 \
    LRHI_API lean_obj_res prefix##_configure_swapchain(b_lean_obj_arg d, uint64_t s) {                                 \
        (void)d; (void)s; return prefix##_missing(); }                                                                 \
    LRHI_API lean_obj_res prefix##_acquire_image(b_lean_obj_arg d, uint64_t s, uint32_t i) {                           \
        (void)d; (void)s; (void)i; return prefix##_missing(); }                                                        \
    LRHI_API lean_obj_res prefix##_present(b_lean_obj_arg d, uint64_t s, uint64_t p) { (void)p;                                             \
        (void)d; (void)s; return prefix##_missing(); }                                                                 \
    LRHI_API lean_obj_res prefix##_surface_modes(b_lean_obj_arg d, b_lean_obj_arg w, uint32_t f) {                   \
        (void)d; (void)w; (void)f; return prefix##_missing(); }                                                        \
    LRHI_API lean_obj_res prefix##_presented_time(b_lean_obj_arg d, uint64_t s, uint64_t p) {                          \
        (void)d; (void)s; (void)p; return prefix##_missing(); }                                                        \
    LRHI_API lean_obj_res prefix##_completed(b_lean_obj_arg d) { (void)d; return prefix##_missing(); }                 \
    LRHI_API lean_obj_res prefix##_wait(b_lean_obj_arg d, uint64_t p) { (void)d; (void)p; return prefix##_missing(); } \
    LRHI_API lean_obj_res prefix##_enable_timing(b_lean_obj_arg d) { (void)d; return prefix##_missing(); }             \
    LRHI_API lean_obj_res prefix##_gpu_time(b_lean_obj_arg d, uint64_t p) {                                            \
        (void)d; (void)p; return prefix##_missing(); }

#ifndef _WIN32
LRHI_STUB_BACKEND(lrhi_d3d12, "Direct3D 12")
LRHI_API lean_obj_res lrhi_d3d12_create_texture_clear(b_lean_obj_arg d, uint32_t f, b_lean_obj_arg clear,
    uint32_t w, uint32_t h, uint32_t m, uint32_t l, uint32_t z, uint8_t r, uint8_t s,
    uint32_t n, uint32_t v, uint64_t heap, uint64_t offset) {
    (void)d; (void)f; (void)clear; (void)w; (void)h; (void)m; (void)l; (void)z;
    (void)r; (void)s; (void)n; (void)v; (void)heap; (void)offset;
    return lrhi_d3d12_missing();
}
LRHI_API lean_obj_res lrhi_d3d12_pass_data(b_lean_obj_arg d, uint64_t p, uint32_t i) {
    (void)d; (void)p; (void)i; return lrhi_d3d12_missing();
}
LRHI_API lean_obj_res lrhi_d3d12_memory_info(b_lean_obj_arg d, uint64_t n, uint32_t f) {
    (void)d; (void)n; (void)f; return lrhi_d3d12_missing();
}
LRHI_API lean_obj_res lrhi_d3d12_set_resident(b_lean_obj_arg d, uint64_t n, uint8_t t, uint8_t r) {
    (void)d; (void)n; (void)t; (void)r; return lrhi_d3d12_missing();
}
#endif

#ifndef __APPLE__
LRHI_STUB_BACKEND(lrhi_mtl, "Metal")
LRHI_API lean_obj_res lrhi_mtl_timestamp_frequency(b_lean_obj_arg d) { (void)d; return lrhi_ok_u64(0); }
LRHI_API lean_obj_res lrhi_mtl_create_timestamps(b_lean_obj_arg d, uint32_t count) {
    (void)d; (void)count; return lrhi_mtl_missing();
}
LRHI_API lean_obj_res lrhi_mtl_sample_timestamp(b_lean_obj_arg d) { (void)d; return lrhi_mtl_missing(); }
LRHI_API lean_obj_res lrhi_mtl_resolve_timestamps(b_lean_obj_arg heap) { (void)heap; return lrhi_mtl_missing(); }
LRHI_API lean_obj_res lrhi_mtl_archive(b_lean_obj_arg d, b_lean_obj_arg path, uint8_t save) {
    (void)d; (void)path; (void)save; return lrhi_mtl_missing();
}
LRHI_API lean_obj_res lrhi_mtl_mesh_supported(b_lean_obj_arg d) { (void)d; return lrhi_ok_u64(0); }
LRHI_API lean_obj_res lrhi_mtl_mesh(b_lean_obj_arg d, b_lean_obj_arg s, uint32_t g, uint32_t m, uint32_t t, uint8_t i) {
    (void)d; (void)s; (void)g; (void)m; (void)t; (void)i;
    return lrhi_error("Metal mesh unavailable");
}
LRHI_API lean_obj_res lrhi_mtl_page_info(b_lean_obj_arg d) { (void)d; return lrhi_ok_u64(0); }
LRHI_API lean_obj_res lrhi_mtl_pages_create(b_lean_obj_arg d, uint32_t x, uint32_t y, uint32_t p) {
    (void)d; (void)x; (void)y; (void)p; return lrhi_mtl_missing();
}
LRHI_API lean_obj_res lrhi_mtl_pages_map(uint64_t h, uint8_t t, uint32_t i, uint32_t p, uint8_t m) {
    (void)h; (void)t; (void)i; (void)p; (void)m; return lrhi_mtl_missing();
}
LRHI_API lean_obj_res lrhi_mtl_pages_io(uint64_t h, uint8_t t, uint32_t i, b_lean_obj_arg b) {
    (void)h; (void)t; (void)i; (void)b; return lrhi_mtl_missing();
}
LRHI_API lean_obj_res lrhi_mtl_pages_close(uint64_t h) { (void)h; return lrhi_mtl_missing(); }
LRHI_API lean_obj_res lrhi_mtl_ray_supported(b_lean_obj_arg d) {
    (void)d; return lean_io_result_mk_ok(lean_box(0));
}
LRHI_API lean_obj_res lrhi_mtl_ray_create(b_lean_obj_arg d, b_lean_obj_arg t, b_lean_obj_arg i, b_lean_obj_arg c) {
    (void)d; (void)t; (void)i; (void)c; return lrhi_mtl_missing();
}
LRHI_API lean_obj_res lrhi_mtl_ray_update(uint64_t h, b_lean_obj_arg t, uint8_t c) {
    (void)h; (void)t; (void)c; return lrhi_mtl_missing();
}
LRHI_API lean_obj_res lrhi_mtl_ray_sizes(uint64_t h) { (void)h; return lrhi_mtl_missing(); }
LRHI_API lean_obj_res lrhi_mtl_ray_query(uint64_t h, b_lean_obj_arg r, b_lean_obj_arg p, b_lean_obj_arg t, uint8_t i) {
    (void)p; (void)t; (void)i;
    (void)h; (void)r; return lrhi_mtl_missing();
}
LRHI_API lean_obj_res lrhi_mtl_ray_destroy(uint64_t h) { (void)h; return lrhi_mtl_missing(); }
LRHI_API lean_obj_res lrhi_mtl_transfer(b_lean_obj_arg src, b_lean_obj_arg dst, uint64_t n, uint64_t p) {
    (void)src; (void)dst; (void)n; (void)p; return lrhi_mtl_missing();
}
LRHI_API lean_obj_res lrhi_mtl_memory_info(b_lean_obj_arg d, uint64_t n, uint32_t f) {
    (void)d; (void)n; (void)f; return lrhi_mtl_missing();
}
LRHI_API lean_obj_res lrhi_mtl_set_resident(b_lean_obj_arg d, uint64_t n, uint8_t r) {
    (void)d; (void)n; (void)r; return lrhi_mtl_missing();
}
#endif
