// Metal 4 shim. Compiled with automatic reference counting.
#include "lrhi.h"
#include <dlfcn.h>
#import <objc/runtime.h>

#import <Foundation/Foundation.h>
#import <Metal/Metal.h>
#import <QuartzCore/CAMetalLayer.h>
#import <AppKit/NSView.h>
#import <AppKit/NSWindow.h>

@interface LRHISurface : NSObject {
  @public
    CAMetalLayer* layer;
    NSView* view;
    id<CAMetalDrawable> drawable;
    id<MTLDevice> previousDevice;
    MTLPixelFormat previousFormat;
    BOOL previousFramebufferOnly, previousSync, previousTimeout;
    bool* presented;
    uint64_t size;
    lrhi_present_history history;
    uint64_t point;
}
@end
@implementation LRHISurface
@end

static LRHISurface* mtl_surface(uint64_t handle) {
    return (__bridge LRHISurface*)(void*)(uintptr_t)handle;
}

// A host may run Lean on a worker while its UI thread services the main queue.
static void mtl_on_main(dispatch_block_t body) {
    if ([objc_getClass("NSThread") isMainThread]) body();
    else dispatch_sync(dispatch_get_main_queue(), body);
}

uint64_t lrhi_mtl_window_size(uint64_t handle, void* host, bool presented) {
    if (![objc_getClass("NSThread") isMainThread]) {
        __block uint64_t size;
        mtl_on_main(^{ size = lrhi_mtl_window_size(handle, host, presented); });
        return size;
    }
    @autoreleasepool {
        CAMetalLayer* layer = (__bridge CAMetalLayer*)(void*)(uintptr_t)handle;
        NSView* view = (__bridge NSView*)host;
        if (!layer || !view || view.hiddenOrHasHiddenAncestor) return 0;
        // AppKit can report an ordered window as covered before its first present.
        NSWindow* window = view.window;
        if (window && (window.miniaturized || !window.visible ||
                       (presented && !(window.occlusionState & NSWindowOcclusionStateVisible)))) return 0;
        CGSize size = layer.drawableSize;
        if (!(size.width > 0 && size.height > 0 && size.width <= UINT32_MAX && size.height <= UINT32_MAX)) return 0;
        return lrhi_pack_size((uint32_t)size.width, (uint32_t)size.height);
    }
}

// The driver may deliver feedback after the queue event. Each commit owns
// its result so a late callback cannot overwrite a recycled frame.
@interface LRHITiming : NSObject {
  @public
    dispatch_group_t ready;
    BOOL valid;
    uint64_t nanoseconds;
}
@end
@implementation LRHITiming
@end

// One heap per in-flight frame. The history stores values from completed
// work, so a late reader never pins a scarce Metal heap or sees a newer draw.
@interface LRHIPassCapture : NSObject {
  @public
    id<MTL4CounterHeap> heap;
    NSUInteger count;
    NSData* values;
}
- (NSData*)snapshot;
@end

@implementation LRHIPassCapture
- (NSData*)snapshot {
    // Both callers have observed the queue event for this submission.
    @synchronized(self) {
        if (heap) {
            NSData* data = [heap resolveCounterRange:NSMakeRange(0, count)];
            if (data.length == count * sizeof(MTL4TimestampHeapEntry))
                values = data;
            heap = nil;
        }
        return values;
    }
}
@end

@interface LRHIFrame : NSObject {
  @public
    id<MTL4CommandAllocator> allocator;
    LRHITiming* timing;
    id<MTL4CounterHeap> timestamps;
    LRHIPassCapture* capture;
    NSUInteger nextTimestamp;
    NSMutableArray<id<MTLTexture>>* views;
    NSMutableArray<id<MTLBuffer>>* constants;
    id<MTL4CommandBuffer> commands;
    uint64_t point; // Event value of its last submission.
}
@end
@implementation LRHIFrame
@end

@interface LRHIDevice : NSObject {
  @public
    id<MTLDevice> device;
    id<MTLSamplerState> samplers[LRHI_SAMPLERS];
    id<MTLBinaryArchive> archive;
    id<MTL4CommandQueue> queue;
    id<MTL4CommandQueue> workers[2];
    id<MTLSharedEvent> timeline;
    // Metal 4 does not make resources resident by itself, so the queue holds all of them.
    id<MTLResidencySet> residency;
    NSArray<LRHIFrame*>* frames;
    NSUInteger frame; // The frame being recorded.
    id<MTL4ArgumentTable> arguments; // Metal copies it at each dispatch, so one is enough.
    id<MTL4RenderCommandEncoder> pass; // The render pass being recorded.
    MTLStages after; // A barrier that waits for the next encoder.
    MTLStages before;
    id<MTL4ComputeCommandEncoder> encoder; // It also encodes copies in Metal 4.
    BOOL recording;
    BOOL timingEnabled;
    BOOL validation;
    dispatch_group_t feedbackReady;
    NSMutableArray<NSString*>* failures;
    uint64_t completionFailures;
    uint64_t submitted;
}
@property (atomic, strong) NSError* loss;
@end
@implementation LRHIDevice
@end

@interface LRHIPipeline : NSObject {
  @public
    id<MTLComputePipelineState> compute; // Exactly one of the two is set.
    id<MTLRenderPipelineState> render;
    id<MTLDepthStencilState> depth;
    MTLPrimitiveType primitive;
    MTLTriangleFillMode fill;
    MTLCullMode cull;
    MTLWinding winding;
    lrhi_bindings bindings;
}
@end
@implementation LRHIPipeline
@end

static lean_external_class* mtl_class;

static LRHIDevice* mtl_get(b_lean_obj_arg d) { return (__bridge LRHIDevice*)lean_get_external_data(d); }
id<MTLDevice> lrhi_mtl_gpu(b_lean_obj_arg device) { return mtl_get(device)->device; }

static lean_obj_res mtl_error(const char* call, NSError* error) {
    return lrhi_error("Metal: %s failed: %s", call, error ? error.localizedDescription.UTF8String : "no reason given");
}

static bool mtl_wait(LRHIDevice* d, uint64_t point) {
    while (!d.loss) {
        if (!point || [d->timeline waitUntilSignaledValue:point timeoutMS:100]) return !d.loss;
    }
    return false;
}

static lean_obj_res mtl_lost(LRHIDevice* d) {
    return lrhi_error("LRHI device lost: Metal commit (%ld): %s", (long)d.loss.code,
                      d.loss.localizedDescription.UTF8String);
}

static void mtl_end_encoder(LRHIDevice* d) {
    [d->encoder endEncoding];
    d->encoder = nil;
    [d->pass endEncoding];
    d->pass = nil;
}

static void mtl_drop_recording(LRHIDevice* d) {
    mtl_end_encoder(d);
    // A deferred barrier belongs only to the recording that produced it.
    d->after = d->before = 0;
    if (d->recording) {
        [d->frames[d->frame]->commands endCommandBuffer];
        d->recording = NO;
    }
}

static void mtl_shutdown(LRHIDevice* d) {
    if (d->timeline) {
        mtl_wait(d, d->submitted);
        mtl_drop_recording(d);
    }
    d->frames = nil;
    d->arguments = nil;
    d->residency = nil;
    d->timeline = nil;
    d->workers[0] = d->workers[1] = nil;
    d->queue = nil;
    d->device = nil;
}

static void mtl_finalize(void* data) {
    @autoreleasepool {
        LRHIDevice* d = (__bridge_transfer LRHIDevice*)data;
        mtl_shutdown(d);
    }
}

// Keep the system framework loaded for the lifetime of any device or callback.
static __typeof__(&MTLCopyAllDevices) copyDevices;
static __typeof__(&MTLCreateSystemDefaultDevice) defaultDevice;

static bool mtl_load(void) {
    static dispatch_once_t once;
    dispatch_once(&once, ^{
        void* library = dlopen("/System/Library/Frameworks/Metal.framework/Metal", RTLD_NOW | RTLD_LOCAL);
        if (library) {
            copyDevices = dlsym(library, "MTLCopyAllDevices");
            defaultDevice = dlsym(library, "MTLCreateSystemDefaultDevice");
        }
    });
    return copyDevices && defaultDevice;
}

LRHI_API lean_obj_res lrhi_mtl_enumerate(void) {
    if (!mtl_load()) return lrhi_error("Metal: could not load system framework");
    @autoreleasepool {
        lean_object* names = lean_mk_empty_array();
        for (id<MTLDevice> device in copyDevices())
            names = lean_array_push(names, lean_mk_string(device.name.UTF8String));
        return lean_io_result_mk_ok(names);
    }
}

LRHI_API lean_obj_res lrhi_mtl_capabilities(b_lean_obj_arg device) {
    (void)device;
    return lrhi_ok_u32(16384 | (16u << 16) | (3u << 24));
}

LRHI_API lean_obj_res lrhi_mtl_format_properties(b_lean_obj_arg device, uint32_t fmt) {
    @autoreleasepool {
        id<MTLDevice> gpu = mtl_get(device)->device;
        if (fmt == MTLPixelFormatBC1_RGBA) return lrhi_ok_u32(gpu.supportsBCTextureCompression ? 16 : 0);
        uint32_t mask = 16 | (fmt == MTLPixelFormatR32Float ? 32 : 0);
        if (fmt == MTLPixelFormatRGBA8Unorm || fmt == MTLPixelFormatRGBA8Unorm_sRGB ||
            fmt == MTLPixelFormatBGRA8Unorm || fmt == MTLPixelFormatBGRA8Unorm_sRGB) mask |= LRHI_FORMAT_VIEWS;
        for (unsigned n = 1; n <= 8; n *= 2)
            if ([gpu supportsTextureSampleCount:n]) mask |= n;
        return lrhi_ok_u32(mask);
    }
}

LRHI_API lean_obj_res lrhi_mtl_open(uint8_t validation, uint8_t allow_software, uint32_t index) {
    if (!mtl_load()) return lrhi_error("Metal: could not load system framework");
    (void)allow_software; // macOS has no software adapter.
    @autoreleasepool {
        if (validation && (!getenv("MTL_DEBUG_LAYER") || strcmp(getenv("MTL_DEBUG_LAYER"), "1"))) {
            return lrhi_error("Metal: validation must be on before the process starts; set MTL_DEBUG_LAYER=1");
        }
        LRHIDevice* d = [LRHIDevice new];
        d->validation = validation;
        d->feedbackReady = dispatch_group_create();
        if (index) {
            NSArray<id<MTLDevice>>* devices = copyDevices();
            if (index > devices.count) return lrhi_error("Metal: requested adapter %u unavailable", index);
            d->device = devices[index - 1];
        } else d->device = defaultDevice();
        if (!d->device) {
            return lrhi_error("Metal: there is no Metal device");
        }
        if (![d->device supportsFamily:MTLGPUFamilyMetal4]) {
            return lrhi_error("Metal: %s does not support Metal 4", d->device.name.UTF8String);
        }
        d->queue = [d->device newMTL4CommandQueue];
        d->timeline = [d->device newSharedEvent];
        if (!d->queue || !d->timeline) {
            return lrhi_error("Metal: could not create the command queue");
        }
        NSError* error = nil;
        d->residency = [d->device newResidencySetWithDescriptor:[objc_getClass("MTLResidencySetDescriptor") new] error:&error];
        if (!d->residency) {
            return mtl_error("newResidencySetWithDescriptor", error);
        }
        [d->queue addResidencySet:d->residency];
        for (int i = 0; i < 2; ++i) {
            d->workers[i] = [d->device newMTL4CommandQueue];
            if (!d->workers[i]) return lrhi_error("Metal: could not create worker queue");
            [d->workers[i] addResidencySet:d->residency];
        }
        MTL4ArgumentTableDescriptor* arguments = [objc_getClass("MTL4ArgumentTableDescriptor") new];
        arguments.maxBufferBindCount = LRHI_MAX_BINDINGS;
        arguments.maxSamplerStateBindCount = 16;
        arguments.maxTextureBindCount = LRHI_MAX_BINDINGS;
        d->arguments = [d->device newArgumentTableWithDescriptor:arguments error:&error];
        if (!d->arguments) {
            return mtl_error("newArgumentTableWithDescriptor", error);
        }
        NSMutableArray<LRHIFrame*>* frames = [objc_getClass("NSMutableArray") new];
        for (int i = 0; i < LRHI_FRAMES; ++i) {
            LRHIFrame* f = [LRHIFrame new];
            f->allocator = [d->device newCommandAllocator];
            f->commands = [d->device newCommandBuffer];
            if (!f->allocator || !f->commands) {
                return lrhi_error("Metal: could not create a command buffer");
            }
            [frames addObject:f];
        }
        d->frames = frames;
        if (!mtl_class) {
            mtl_class = lean_register_external_class(mtl_finalize, lrhi_no_children);
        }
        return lean_io_result_mk_ok(lean_alloc_external(mtl_class, (__bridge_retained void*)d));
    }
}

LRHI_API lean_obj_res lrhi_mtl_adapter_name(b_lean_obj_arg device) {
    @autoreleasepool {
        return lean_io_result_mk_ok(lean_mk_string(mtl_get(device)->device.name.UTF8String));
    }
}

LRHI_API lean_obj_res lrhi_mtl_debug_label(b_lean_obj_arg device, uint32_t kind, b_lean_obj_arg label) {
    @autoreleasepool {
        LRHIDevice* d = mtl_get(device);
        LRHIFrame* frame = d->frames[d->frame];
        if (kind != 1) [frame->commands pushDebugGroup:[objc_getClass("NSString") stringWithUTF8String:lean_string_cstr(label)]];
        if (kind != 0) [frame->commands popDebugGroup];
        return lrhi_ok();
    }
}

LRHI_API lean_obj_res lrhi_mtl_diagnostics(b_lean_obj_arg device, uint32_t severity) {
    @autoreleasepool {
        LRHIDevice* d = mtl_get(device);
        lean_object* result = lean_mk_empty_array();
        if (severity == 2) {
            NSArray<NSString*>* messages;
            @synchronized(d) { messages = [d->failures copy]; }
            for (NSString* message in messages) result = lean_array_push(result, lean_mk_string(message.UTF8String));
        }
        return lean_io_result_mk_ok(result);
    }
}

// A timeline signal need not imply that Metal has delivered the commit feedback.
static void mtl_record_failure(LRHIDevice* d, uint64_t point, NSError* error) {
    @autoreleasepool {
        char detail[2048];
        snprintf(detail, sizeof detail, "Metal submission %llu failed (%ld): %s",
                 (unsigned long long)point, (long)error.code, error.localizedDescription.UTF8String);
        NSString* message = [objc_getClass("NSString") stringWithUTF8String:detail];
        @synchronized(d) {
            if (!d.loss) d.loss = error;
            ++d->completionFailures;
            if (!d->failures) d->failures = [objc_getClass("NSMutableArray") new];
            if (d->failures.count == 64) [d->failures removeObjectAtIndex:0];
            [d->failures addObject:message ?: error.localizedDescription];
        }
    }
}

static uint32_t mtl_validation_snapshot(LRHIDevice* d, uint64_t* failures) {
    dispatch_group_wait(d->feedbackReady, DISPATCH_TIME_FOREVER);
    @synchronized(d) { *failures = d->completionFailures; }
    // The API validation layer emits process diagnostics, including fatal assertions.
    return d->validation ? LRHI_VALIDATION_UNSUPPORTED : LRHI_VALIDATION_OFF;
}

LRHI_API lean_obj_res lrhi_mtl_validation_report(b_lean_obj_arg device) {
    uint64_t failures = 0;
    const uint32_t status = mtl_validation_snapshot(mtl_get(device), &failures);
    return lrhi_ok_validation(status, NULL, failures);
}

LRHI_API lean_obj_res lrhi_mtl_close(b_lean_obj_arg device) {
    @autoreleasepool {
        mtl_shutdown(mtl_get(device));
        return lrhi_ok();
    }
}

// The retained native reference changes owners, without an extra retain or a second release.
LRHI_API lean_obj_res lrhi_mtl_transfer(b_lean_obj_arg source, b_lean_obj_arg destination, uint64_t n, uint64_t point) {
    @autoreleasepool {
        LRHIDevice* src = mtl_get(source);
        LRHIDevice* dst = mtl_get(destination);
        id<MTLResource> resource = (__bridge id<MTLResource>)(void*)(uintptr_t)n;
        if (src == dst || resource.device != dst->device || resource.device != src->device)
            return lrhi_error("Metal: incompatible transfer devices");
        if (point) {
            MTLSharedEventHandle* handle = [src->timeline newSharedEventHandle];
            id<MTLSharedEvent> event = handle ? [dst->device newSharedEventWithHandle:handle] : nil;
            if (!event) return lrhi_error("Metal: shared timeline unavailable");
            while (!src.loss && ![event waitUntilSignaledValue:point timeoutMS:100]) {}
            if (src.loss) return mtl_lost(src);
        }
        [dst->residency addAllocation:resource];
        [dst->residency commit];
        [src->residency removeAllocation:resource];
        [src->residency commit];
        return lrhi_ok();
    }
}

LRHI_API lean_obj_res lrhi_mtl_memory_info(b_lean_obj_arg device, uint64_t n, uint32_t field) {
    LRHIDevice* d = mtl_get(device);
    if (field == 0) return lrhi_ok_u64(d->device.recommendedMaxWorkingSetSize);
    if (field == 1) return lrhi_ok_u64(d->device.currentAllocatedSize);
    id<MTLResource> resource = (__bridge id<MTLResource>)(void*)(uintptr_t)n;
    return lrhi_ok_u64(resource.allocatedSize);
}

LRHI_API lean_obj_res lrhi_mtl_set_resident(b_lean_obj_arg device, uint64_t n, uint8_t resident) {
    LRHIDevice* d = mtl_get(device);
    id<MTLResource> resource = (__bridge id<MTLResource>)(void*)(uintptr_t)n;
    if (resident) [d->residency addAllocation:resource];
    else [d->residency removeAllocation:resource];
    [d->residency commit];
    return lrhi_ok();
}

// Hands a resource to Lean, which returns it through `mtl_destroy`.
static lean_obj_res mtl_publish(LRHIDevice* d, id<MTLResource> resource) {
    if (!resource.heap) [d->residency addAllocation:resource];
    [d->residency commit];
    return lrhi_ok_u64((uint64_t)(uintptr_t)(__bridge_retained void*)resource);
}

static lean_obj_res mtl_destroy(LRHIDevice* d, uint64_t native) {
    @autoreleasepool {
        id<MTLResource> resource = (__bridge_transfer id<MTLResource>)(void*)(uintptr_t)native;
        if (!resource.heap) [d->residency removeAllocation:resource];
        [d->residency commit];
        return lrhi_ok();
    }
}

LRHI_API lean_obj_res lrhi_mtl_create_heap(b_lean_obj_arg device, uint64_t pool, uint64_t size) {
    @autoreleasepool {
        LRHIDevice* d = mtl_get(device);
        MTLHeapDescriptor* desc = [objc_getClass("MTLHeapDescriptor") new];
        desc.storageMode = (MTLStorageMode)pool;
        desc.type = MTLHeapTypePlacement;
        desc.size = size;
        id<MTLHeap> heap = [d->device newHeapWithDescriptor:desc];
        if (!heap) return lrhi_error("Metal: heap creation failed");
        [d->residency addAllocation:heap];
        [d->residency commit];
        return lrhi_ok_u64((uint64_t)(uintptr_t)(__bridge_retained void*)heap);
    }
}

LRHI_API lean_obj_res lrhi_mtl_destroy_heap(b_lean_obj_arg device, uint64_t heap) {
    @autoreleasepool {
        LRHIDevice* d = mtl_get(device);
        [d->residency removeAllocation:(__bridge_transfer id<MTLHeap>)(void*)(uintptr_t)heap];
        [d->residency commit];
        return lrhi_ok();
    }
}

static lean_obj_res mtl_allocate_buffer(b_lean_obj_arg device, uint64_t size, uint32_t kind, uint64_t placement, uint64_t offset, bool query) {
    @autoreleasepool {
        LRHIDevice* d = mtl_get(device);
        const MTLResourceOptions options =
            kind == LRHI_MEMORY_GPU ? MTLResourceStorageModePrivate : MTLResourceStorageModeShared;
        if (query) {
            MTLSizeAndAlign needs = [d->device heapBufferSizeAndAlignWithLength:size options:options];
            return lrhi_ok_needs(needs.size, needs.align, MTLStorageModePrivate, false);
        }
        id<MTLHeap> heap = (__bridge id<MTLHeap>)(void*)(uintptr_t)placement;
        id<MTLBuffer> buffer = heap ? [heap newBufferWithLength:size options:options offset:offset] : [d->device newBufferWithLength:size options:options];
        return buffer ? mtl_publish(d, buffer) : lrhi_error("Metal: could not allocate a buffer of %llu bytes", size);
    }
}

LRHI_API lean_obj_res lrhi_mtl_buffer_needs(b_lean_obj_arg device, uint64_t size, uint32_t kind) {
    return mtl_allocate_buffer(device, size, kind, 0, 0, true);
}

LRHI_API lean_obj_res lrhi_mtl_create_buffer(b_lean_obj_arg device, uint64_t size, uint32_t kind, uint64_t heap, uint64_t offset) {
    return mtl_allocate_buffer(device, size, kind, heap, offset, false);
}

LRHI_API lean_obj_res lrhi_mtl_destroy_buffer(b_lean_obj_arg device, uint64_t buffer) {
    return mtl_destroy(mtl_get(device), buffer);
}

static id<MTLBuffer> mtl_buffer(uint64_t native) { return (__bridge id<MTLBuffer>)(void*)(uintptr_t)native; }
static id<MTLTexture> mtl_texture(uint64_t native) { return (__bridge id<MTLTexture>)(void*)(uintptr_t)native; }

LRHI_API lean_obj_res lrhi_mtl_write_buffer(b_lean_obj_arg device, uint64_t buffer, uint64_t offset,
                                            b_lean_obj_arg data) {
    (void)device;
    memcpy((uint8_t*)mtl_buffer(buffer).contents + offset, lean_sarray_cptr(data), lean_sarray_size(data));
    return lrhi_ok();
}

LRHI_API lean_obj_res lrhi_mtl_read_buffer(b_lean_obj_arg device, uint64_t buffer, uint64_t offset, uint64_t size) {
    (void)device;
    return lrhi_ok_bytes((const uint8_t*)mtl_buffer(buffer).contents + offset, size);
}

static lean_obj_res mtl_allocate_texture(b_lean_obj_arg device, uint32_t format, uint32_t width, uint32_t height,
                                              uint32_t mips, uint32_t layers, uint32_t volume, uint8_t render_target, uint8_t storage, uint32_t samples, uint32_t view_format, uint64_t placement, uint64_t offset, bool query) {
    @autoreleasepool {
        LRHIDevice* d = mtl_get(device);
        MTLTextureDescriptor* desc = [objc_getClass("MTLTextureDescriptor") new];
        if (format == MTLPixelFormatBC1_RGBA && !d->device.supportsBCTextureCompression)
            return lrhi_error("BC1 unsupported");
        if (![d->device supportsTextureSampleCount:samples]) return lrhi_error("Metal: unsupported sample count");
        desc.sampleCount = samples;
        desc.depth = volume;
        desc.textureType = volume > 1 ? MTLTextureType3D : samples > 1 ? MTLTextureType2DMultisample : layers > 1 ? MTLTextureType2DArray : MTLTextureType2D;
        desc.pixelFormat = (MTLPixelFormat)format;
        desc.width = width;
        desc.height = height;
        desc.mipmapLevelCount = mips;
        desc.arrayLength = layers;
        desc.storageMode = MTLStorageModePrivate;
        desc.usage = MTLTextureUsageShaderRead | (storage ? MTLTextureUsageShaderWrite : 0) | (render_target ? MTLTextureUsageRenderTarget : 0);
        if (view_format) desc.usage |= MTLTextureUsagePixelFormatView;
        if (query) {
            MTLSizeAndAlign needs = [d->device heapTextureSizeAndAlignWithDescriptor:desc];
            return lrhi_ok_needs(needs.size, needs.align, MTLStorageModePrivate, false);
        }
        id<MTLHeap> heap = (__bridge id<MTLHeap>)(void*)(uintptr_t)placement;
        id<MTLTexture> texture = heap ? [heap newTextureWithDescriptor:desc offset:offset] : [d->device newTextureWithDescriptor:desc];
        return texture ? mtl_publish(d, texture) : lrhi_error("Metal: could not allocate a texture");
    }
}

LRHI_API lean_obj_res lrhi_mtl_texture_needs(b_lean_obj_arg device, uint32_t format, uint32_t width, uint32_t height,
                                              uint32_t mips, uint32_t layers, uint32_t volume, uint8_t render_target, uint8_t storage, uint32_t samples, uint32_t view_format) {
    return mtl_allocate_texture(device, format, width, height, mips, layers, volume, render_target, storage, samples, view_format, 0, 0, true);
}

LRHI_API lean_obj_res lrhi_mtl_create_texture(b_lean_obj_arg device, uint32_t format, uint32_t width, uint32_t height,
                                              uint32_t mips, uint32_t layers, uint32_t volume, uint8_t render_target, uint8_t storage, uint32_t samples, uint32_t view_format, uint64_t heap, uint64_t offset) {
    return mtl_allocate_texture(device, format, width, height, mips, layers, volume, render_target, storage, samples, view_format, heap, offset, false);
}

LRHI_API lean_obj_res lrhi_mtl_destroy_texture(b_lean_obj_arg device, uint64_t texture) {
    return mtl_destroy(mtl_get(device), texture);
}

// Loads an offline library or compiles Metal source and finds its entry point. Returns an error, or NULL.
static lean_obj_res mtl_function(LRHIDevice* d, b_lean_obj_arg code, b_lean_obj_arg entry,
                                 id<MTLFunction> __strong* function) {
    const uint8_t* bytes = lean_sarray_cptr(code);
    const size_t size = lean_sarray_size(code);
    NSError* error = nil;
    id<MTLLibrary> library;
    if (size >= 4 && memcmp(bytes, "MTLB", 4) == 0) {
        // DISPATCH_DATA_DESTRUCTOR_DEFAULT copies the borrowed Lean data.
        dispatch_data_t data = dispatch_data_create(bytes, size, NULL, DISPATCH_DATA_DESTRUCTOR_DEFAULT);
        library = [d->device newLibraryWithData:data error:&error];
        if (!library) return mtl_error("newLibraryWithData", error);
    } else {
        NSString* source = [[objc_getClass("NSString") alloc] initWithBytes:bytes length:size encoding:NSUTF8StringEncoding];
        if (!source || !size) return lrhi_error("Metal: expected UTF-8 source or an MTLB library");
        library = [d->device newLibraryWithSource:source options:nil error:&error];
        if (!library) return mtl_error("newLibraryWithSource", error);
    }
    *function = [library newFunctionWithName:[objc_getClass("NSString") stringWithUTF8String:lean_string_cstr(entry)]];
    return *function ? NULL : lrhi_error("Metal: the shader has no function %s", lean_string_cstr(entry));
}

LRHI_API lean_obj_res lrhi_mtl_archive(b_lean_obj_arg device, b_lean_obj_arg path, uint8_t save) {
    @autoreleasepool {
        LRHIDevice* d = mtl_get(device);
        NSString* name = [objc_getClass("NSString") stringWithUTF8String:lean_string_cstr(path)];
        NSURL* url = name.length ? [objc_getClass("NSURL") fileURLWithPath:name] : nil;
        NSError* error = nil;
        if (save) {
            if (!d->archive) return lrhi_error("Metal: enable the pipeline cache before compilation");
            if (![d->archive serializeToURL:url error:&error]) return mtl_error("serializeToURL", error);
        } else {
            MTLBinaryArchiveDescriptor* desc = [objc_getClass("MTLBinaryArchiveDescriptor") new];
            desc.url = url;
            id<MTLBinaryArchive> archive = [d->device newBinaryArchiveWithDescriptor:desc error:&error];
            if (!archive) return mtl_error("incompatible pipeline cache", error);
            d->archive = archive;
        }
        return lrhi_ok();
    }
}

LRHI_API lean_obj_res lrhi_mtl_create_compute_pipeline(b_lean_obj_arg device, b_lean_obj_arg code, b_lean_obj_arg entry,
                                                       b_lean_obj_arg packed) {
    @autoreleasepool {
        LRHIDevice* d = mtl_get(device);
        id<MTLFunction> function = nil;
        lean_obj_res failure = mtl_function(d, code, entry, &function);
        if (failure) {
            return failure;
        }
        LRHIPipeline* p = [LRHIPipeline new];
        p->bindings = lrhi_unpack_bindings(packed);
        NSError* error = nil;
        if (d->archive) {
            MTLComputePipelineDescriptor* desc = [objc_getClass("MTLComputePipelineDescriptor") new];
            desc.computeFunction = function;
            @synchronized (d->archive) {
                if (![d->archive addComputePipelineFunctionsWithDescriptor:desc error:&error])
                    return mtl_error("addComputePipelineFunctions", error);
            }
            desc.binaryArchives = [objc_getClass("NSArray") arrayWithObject:d->archive];
            p->compute = [d->device newComputePipelineStateWithDescriptor:desc options:0 reflection:nil error:&error];
        } else p->compute = [d->device newComputePipelineStateWithFunction:function error:&error];
        if (!p->compute) {
            return mtl_error("newComputePipelineStateWithFunction", error);
        }
        return lrhi_ok_u64((uint64_t)(uintptr_t)(__bridge_retained void*)p);
    }
}

static MTLStencilDescriptor* mtl_stencil(uint64_t depth, unsigned shift) {
    const uint32_t face = depth >> shift;
    MTLStencilDescriptor* s = [objc_getClass("MTLStencilDescriptor") new];
    s.stencilCompareFunction = (MTLCompareFunction)(face & 7);
    s.stencilFailureOperation = (MTLStencilOperation)((face >> 3) & 7);
    s.depthFailureOperation = (MTLStencilOperation)((face >> 6) & 7);
    s.depthStencilPassOperation = (MTLStencilOperation)((face >> 9) & 7);
    s.readMask = (depth >> 32) & 255;
    s.writeMask = (depth >> 40) & 255;
    return s;
}

LRHI_API lean_obj_res lrhi_mtl_create_graphics_pipeline(b_lean_obj_arg device, b_lean_obj_arg vertex,
                                                        b_lean_obj_arg vertex_entry, b_lean_obj_arg fragment,
                                                        b_lean_obj_arg fragment_entry, b_lean_obj_arg packed,
                                                        b_lean_obj_arg attributes, b_lean_obj_arg formats, uint32_t topology, uint8_t raster, uint32_t samples, uint16_t blend_code, uint64_t depth) {
    @autoreleasepool {
        LRHIDevice* d = mtl_get(device);
        id<MTLFunction> vertex_function = nil;
        id<MTLFunction> fragment_function = nil;
        lean_obj_res failure = mtl_function(d, vertex, vertex_entry, &vertex_function);
        if (!failure) {
            failure = mtl_function(d, fragment, fragment_entry, &fragment_function);
        }
        if (failure) {
            return failure;
        }
        MTLRenderPipelineDescriptor* desc = [objc_getClass("MTLRenderPipelineDescriptor") new];
        if (![d->device supportsTextureSampleCount:samples]) return lrhi_error("Metal: unsupported sample count");
        desc.rasterSampleCount = samples;
        desc.vertexFunction = vertex_function;
        lrhi_vertex_element elements[LRHI_MAX_ATTRIBUTES];
        uint32_t element_count = lrhi_unpack_elements(attributes, elements);
        if (element_count) {
            static const MTLVertexFormat types[] = {
                MTLVertexFormatFloat, MTLVertexFormatFloat2, MTLVertexFormatFloat3, MTLVertexFormatFloat4,
                MTLVertexFormatInt, MTLVertexFormatInt2, MTLVertexFormatInt3, MTLVertexFormatInt4,
                MTLVertexFormatUInt, MTLVertexFormatUInt2, MTLVertexFormatUInt3, MTLVertexFormatUInt4,
                MTLVertexFormatHalf2, MTLVertexFormatHalf4, MTLVertexFormatUChar4Normalized, MTLVertexFormatChar4Normalized,
            };
            MTLVertexDescriptor* inputs = [objc_getClass("MTLVertexDescriptor") new];
            for (uint32_t i = 0; i < element_count; ++i) {
                const lrhi_vertex_element* e = &elements[i];
                // Shader arguments grow up from slot 0. Streams grow down from slot 30.
                NSUInteger slot = LRHI_MAX_BINDINGS - 1 - e->stream;
                inputs.attributes[e->location].format = types[e->format];
                inputs.attributes[e->location].offset = e->offset;
                inputs.attributes[e->location].bufferIndex = slot;
                inputs.layouts[slot].stride = e->stride;
                inputs.layouts[slot].stepFunction = e->per_instance ? MTLVertexStepFunctionPerInstance
                                                                    : MTLVertexStepFunctionPerVertex;
                inputs.layouts[slot].stepRate = 1;
            }
            desc.vertexDescriptor = inputs;
        }
        desc.fragmentFunction = fragment_function;
        static const MTLPrimitiveType modes[] = {MTLPrimitiveTypePoint, MTLPrimitiveTypeLine,
            MTLPrimitiveTypeLineStrip, MTLPrimitiveTypeTriangle, MTLPrimitiveTypeTriangleStrip};
        if (topology >= 5) return lrhi_error("Metal: invalid topology");
        desc.inputPrimitiveTopology = topology == 0 ? MTLPrimitiveTopologyClassPoint :
            topology < 3 ? MTLPrimitiveTopologyClassLine : MTLPrimitiveTopologyClassTriangle;
        const lrhi_blend blend = lrhi_unpack_blend(blend_code);
        static const MTLBlendFactor factors[] = {MTLBlendFactorZero, MTLBlendFactorOne,
            MTLBlendFactorSourceAlpha, MTLBlendFactorOneMinusSourceAlpha,
            MTLBlendFactorDestinationAlpha, MTLBlendFactorOneMinusDestinationAlpha};
        for (uint32_t i = 0; i < lrhi_ref_count(formats); ++i) {
            MTLRenderPipelineColorAttachmentDescriptor* color = desc.colorAttachments[i];
            color.pixelFormat = (MTLPixelFormat)lrhi_ref_at(formats, i);
            color.blendingEnabled = blend.enabled;
            color.sourceRGBBlendFactor = factors[blend.src_rgb];
            color.destinationRGBBlendFactor = factors[blend.dst_rgb];
            color.sourceAlphaBlendFactor = factors[blend.src_alpha];
            color.destinationAlphaBlendFactor = factors[blend.dst_alpha];
            color.rgbBlendOperation = color.alphaBlendOperation = MTLBlendOperationAdd;
        }
        LRHIPipeline* p = [LRHIPipeline new];
        p->bindings = lrhi_unpack_bindings(packed);
        NSError* error = nil;
        p->primitive = modes[topology];
        if (depth) {
            desc.depthAttachmentPixelFormat = MTLPixelFormatDepth32Float;
            MTLDepthStencilDescriptor* state = [objc_getClass("MTLDepthStencilDescriptor") new];
            if (depth & 32) {
                desc.depthAttachmentPixelFormat = desc.stencilAttachmentPixelFormat = MTLPixelFormatDepth32Float_Stencil8;
                state.frontFaceStencil = mtl_stencil(depth, 8);
                state.backFaceStencil = mtl_stencil(depth, 20);
            }
            state.depthCompareFunction = (MTLCompareFunction)((depth & 15) - 1);
            state.depthWriteEnabled = (depth & 16) != 0;
            p->depth = [d->device newDepthStencilStateWithDescriptor:state];
            if (!p->depth) return lrhi_error("Metal: cannot create depth state");
        }
        p->fill = raster & LRHI_WIREFRAME ? MTLTriangleFillModeLines : MTLTriangleFillModeFill;
        p->cull = raster & LRHI_CULL_FRONT ? MTLCullModeFront :
                  raster & LRHI_CULL_BACK ? MTLCullModeBack : MTLCullModeNone;
        p->winding = raster & LRHI_CLOCKWISE ? MTLWindingClockwise : MTLWindingCounterClockwise;
        if (d->archive) {
            @synchronized (d->archive) {
                if (![d->archive addRenderPipelineFunctionsWithDescriptor:desc error:&error])
                    return mtl_error("addRenderPipelineFunctions", error);
            }
            desc.binaryArchives = [objc_getClass("NSArray") arrayWithObject:d->archive];
        }
        p->render = [d->device newRenderPipelineStateWithDescriptor:desc error:&error];
        if (!p->render) {
            return mtl_error("newRenderPipelineStateWithDescriptor", error);
        }
        return lrhi_ok_u64((uint64_t)(uintptr_t)(__bridge_retained void*)p);
    }
}

LRHI_API lean_obj_res lrhi_mtl_destroy_pipeline(b_lean_obj_arg device, uint64_t pipeline) {
    (void)device;
    @autoreleasepool {
        LRHIPipeline* p = (__bridge_transfer LRHIPipeline*)(void*)(uintptr_t)pipeline;
        (void)p;
        return lrhi_ok();
    }
}

// Puts the planned barrier at the start of an encoder. A barrier can be followed by a render pass
// or by other work, so only the next encoder can take it.
static void mtl_apply_barrier(LRHIDevice* d, id<MTL4CommandEncoder> encoder) {
    if (d->after != 0) {
        [encoder barrierAfterQueueStages:d->after
                            beforeStages:d->before
                       visibilityOptions:MTL4VisibilityOptionDevice];
        d->after = 0;
        d->before = 0;
    }
}

static id<MTL4ComputeCommandEncoder> mtl_encoder(LRHIDevice* d) {
    if (!d->encoder) {
        d->encoder = [d->frames[d->frame]->commands computeCommandEncoder];
        if (!d->encoder) return nil;
        mtl_apply_barrier(d, d->encoder);
    }
    return d->encoder;
}

LRHI_API lean_obj_res lrhi_mtl_begin(b_lean_obj_arg device) {
    @autoreleasepool {
        LRHIDevice* d = mtl_get(device);
        BOOL abandoned = d->recording;
        mtl_drop_recording(d);
        LRHIFrame* f = d->frames[d->frame];
        if (!mtl_wait(d, f->point)) {
            return mtl_lost(d);
        }
        if (f->constants.count) {
            for (id<MTLBuffer> buffer in f->constants) [d->residency removeAllocation:buffer];
            [d->residency commit];
        }
        if (!abandoned) [f->capture snapshot];
        f->capture = nil;
        f->nextTimestamp = 0;
        f->constants = [objc_getClass("NSMutableArray") new];
        f->views = [objc_getClass("NSMutableArray") new];
        [f->allocator reset];
        [f->commands beginCommandBufferWithAllocator:f->allocator];
        d->recording = YES;
        return lrhi_ok();
    }
}

LRHI_API lean_obj_res lrhi_mtl_barriers(b_lean_obj_arg device, b_lean_obj_arg packed) {
    @autoreleasepool {
        LRHIDevice* d = mtl_get(device);
        for (size_t i = 0; i < lrhi_barrier_count(packed); ++i) {
            const lrhi_barrier b = lrhi_barrier_at(packed, i);
            // A first use has nothing to wait for, and Metal has no layout to change.
            if (b.src_stages != 0) {
                d->after |= (MTLStages)b.src_stages;
                d->before |= (MTLStages)b.dst_stages;
            }
        }
        if (d->after != 0) {
            mtl_end_encoder(d); // A queue barrier covers earlier encoders only.
        }
        return lrhi_ok();
    }
}

LRHI_API lean_obj_res lrhi_mtl_copy_buffer(b_lean_obj_arg device, uint64_t src, uint64_t src_offset, uint64_t dst,
                                           uint64_t dst_offset, uint64_t size) {
    @autoreleasepool {
        id<MTL4ComputeCommandEncoder> encoder = mtl_encoder(mtl_get(device));
        if (!encoder) return lrhi_error("Metal: failed to start buffer copy");
        [encoder copyFromBuffer:mtl_buffer(src)
                                        sourceOffset:src_offset
                                            toBuffer:mtl_buffer(dst)
                                   destinationOffset:dst_offset
                                                size:size];
        return lrhi_ok();
    }
}

LRHI_API lean_obj_res lrhi_mtl_resolve(b_lean_obj_arg device, uint64_t src, uint64_t dst,
                                       uint32_t width, uint32_t height, uint32_t format) {
    (void)width; (void)height; (void)format;
    @autoreleasepool {
        LRHIDevice* d = mtl_get(device);
        mtl_end_encoder(d);
        MTL4RenderPassDescriptor* desc = [objc_getClass("MTL4RenderPassDescriptor") new];
        MTLRenderPassColorAttachmentDescriptor* color = desc.colorAttachments[0];
        color.texture = mtl_texture(src);
        color.loadAction = MTLLoadActionLoad;
        color.storeAction = MTLStoreActionStoreAndMultisampleResolve;
        color.resolveTexture = mtl_texture(dst);
        d->pass = [d->frames[d->frame]->commands renderCommandEncoderWithDescriptor:desc];
        if (!d->pass) return lrhi_error("Metal: failed to start resolve");
        mtl_apply_barrier(d, d->pass);
        mtl_end_encoder(d);
        return lrhi_ok();
    }
}

LRHI_API lean_obj_res lrhi_mtl_copy_image(b_lean_obj_arg device, b_lean_obj_arg packed) {
    @autoreleasepool {
        const lrhi_image_copy c = lrhi_unpack_copy(packed);
        id<MTL4ComputeCommandEncoder> encoder = mtl_encoder(mtl_get(device));
        if (!encoder) return lrhi_error("Metal: failed to start image copy");
        [encoder copyFromTexture:mtl_texture(c.src)
            sourceSlice:c.src_layer sourceLevel:c.src_mip sourceOrigin:MTLOriginMake(c.src_x, c.src_y, 0)
            sourceSize:MTLSizeMake(c.width, c.height, 1) toTexture:mtl_texture(c.dst)
            destinationSlice:c.dst_layer destinationLevel:c.dst_mip destinationOrigin:MTLOriginMake(c.dst_x, c.dst_y, 0)];
        return lrhi_ok();
    }
}

LRHI_API lean_obj_res lrhi_mtl_copy_texture(b_lean_obj_arg device, uint8_t to_texture, uint64_t buffer, uint64_t offset,
                                            uint64_t texture, uint32_t row_pitch, uint32_t bytes_per_block,
                                            uint32_t format, uint32_t mip, uint32_t layer, uint32_t width,
                                            uint32_t height, uint32_t x, uint32_t y) {
    (void)bytes_per_block;
    (void)format;
    @autoreleasepool {
        id<MTL4ComputeCommandEncoder> encoder = mtl_encoder(mtl_get(device));
        if (!encoder) return lrhi_error("Metal: failed to start texture transfer");
        const MTLSize size = MTLSizeMake(width, height, MAX(1, mtl_texture(texture).depth >> mip));
        const MTLOrigin origin = MTLOriginMake(x, y, 0);
        const NSUInteger rows = format == MTLPixelFormatBC1_RGBA ? (height + 3) / 4 : height;
        const NSUInteger image_bytes = (NSUInteger)row_pitch * rows;
        if (to_texture) {
            [encoder copyFromBuffer:mtl_buffer(buffer)
                       sourceOffset:offset
                  sourceBytesPerRow:row_pitch
                sourceBytesPerImage:image_bytes
                         sourceSize:size
                          toTexture:mtl_texture(texture)
                   destinationSlice:layer
                   destinationLevel:mip
                  destinationOrigin:origin];
        } else {
            [encoder copyFromTexture:mtl_texture(texture)
                         sourceSlice:layer
                         sourceLevel:mip
                        sourceOrigin:origin
                          sourceSize:size
                            toBuffer:mtl_buffer(buffer)
                   destinationOffset:offset
              destinationBytesPerRow:row_pitch
            destinationBytesPerImage:image_bytes];
        }
        return lrhi_ok();
    }
}

static bool mtl_set_arguments(LRHIDevice* d, LRHIPipeline* p, b_lean_obj_arg buffers) {
    for (uint32_t i = 0; i < p->bindings.count; ++i) {
        const lrhi_binding* b = &p->bindings.at[i];
        const uint64_t ref = lrhi_ref_at(buffers, 3 * i);
        if (b->kind == LRHI_BINDING_PUSH) {
            uint32_t words[32];
            if (!lrhi_push_words(buffers, p->bindings.count, b->size, words)) return false;
            id<MTLBuffer> data = [d->device newBufferWithBytes:words length:b->size options:MTLResourceStorageModeShared];
            if (!data) return false;
            [d->frames[d->frame]->constants addObject:data];
            [d->residency addAllocation:data];
            [d->residency commit];
            [d->arguments setAddress:data.gpuAddress atIndex:b->slot];
        } else if (b->kind == LRHI_BINDING_SAMPLER) {
            if (ref >= LRHI_SAMPLERS || b->slot >= 16) return false;
            if (!d->samplers[ref]) {
                MTLSamplerDescriptor* s = [objc_getClass("MTLSamplerDescriptor") new];
                s.supportArgumentBuffers = YES;
                const lrhi_sampler key = lrhi_sampler_at((unsigned)ref);
                const MTLSamplerAddressMode address[] = {MTLSamplerAddressModeClampToEdge,
                    MTLSamplerAddressModeRepeat, MTLSamplerAddressModeMirrorRepeat};
                s.minFilter = key.filter & 1 ? MTLSamplerMinMagFilterLinear : MTLSamplerMinMagFilterNearest;
                s.magFilter = key.filter & 2 ? MTLSamplerMinMagFilterLinear : MTLSamplerMinMagFilterNearest;
                s.mipFilter = key.filter & 4 ? MTLSamplerMipFilterLinear : MTLSamplerMipFilterNearest;
                s.sAddressMode = address[key.u];
                s.tAddressMode = address[key.v];
                s.maxAnisotropy = key.anisotropy;
                if (key.compare) s.compareFunction = (MTLCompareFunction)(key.compare - 1);
                d->samplers[ref] = [d->device newSamplerStateWithDescriptor:s];
                if (!d->samplers[ref]) return false;
            }
            [d->arguments setSamplerState:d->samplers[ref].gpuResourceID atIndex:b->slot];
        } else if (b->kind == LRHI_BINDING_SAMPLED_IMAGE || b->kind == LRHI_BINDING_STORAGE_IMAGE) {
            id<MTLTexture> t = mtl_texture(ref);
            const uint64_t layer = lrhi_ref_at(buffers, 3 * i + 2);
            const NSUInteger levels = layer >> 32;
            const uint64_t mip = lrhi_ref_at(buffers, 3 * i + 1);
            const uint32_t shape = mip >> 56, count = (mip >> 32) & 0xffffff;
            MTLTextureType type = shape == 1 ? MTLTextureType2DArray : shape == 2 ? MTLTextureTypeCube :
                                  shape == 3 ? MTLTextureType3D : MTLTextureType2D;
            const MTLPixelFormat format = lrhi_view_format(mip) ? (MTLPixelFormat)lrhi_view_format(mip) : t.pixelFormat;
            id<MTLTexture> view = [t newTextureViewWithPixelFormat:format textureType:type
                levels:NSMakeRange(lrhi_view_mip(mip), levels ? levels : 1)
                slices:NSMakeRange((uint32_t)layer, count ? count : 1)];
            if (!view) return false;
            [d->frames[d->frame]->views addObject:view];
            [d->arguments setTexture:view.gpuResourceID atIndex:b->slot + b->array_index];
        } else {
            const uint64_t offset = lrhi_ref_at(buffers, 3 * i + 1);
            [d->arguments setAddress:mtl_buffer(ref).gpuAddress + offset atIndex:b->slot];
        }
    }
    return true;
}

LRHI_API lean_obj_res lrhi_mtl_dispatch(b_lean_obj_arg device, uint64_t pipeline, b_lean_obj_arg buffers, uint32_t x,
                                        uint32_t y, uint32_t z, uint32_t threads_x, uint32_t threads_y,
                                        uint32_t threads_z, uint64_t arguments, uint64_t offset) {
    @autoreleasepool {
        LRHIDevice* d = mtl_get(device);
        LRHIPipeline* p = (__bridge LRHIPipeline*)(void*)(uintptr_t)pipeline;
        id<MTL4ComputeCommandEncoder> encoder = mtl_encoder(d);
        if (!encoder) return lrhi_error("Metal: failed to start compute dispatch");
        [encoder setComputePipelineState:p->compute];
        if (!mtl_set_arguments(d, p, buffers)) return lrhi_error("Metal: could not create texture view");
        [encoder setArgumentTable:d->arguments];
        const MTLSize threads = MTLSizeMake(threads_x, threads_y, threads_z);
        if (arguments) {
            [encoder dispatchThreadgroupsWithIndirectBuffer:mtl_buffer(arguments).gpuAddress + offset
                                     threadsPerThreadgroup:threads];
        } else {
            [encoder dispatchThreadgroups:MTLSizeMake(x, y, z) threadsPerThreadgroup:threads];
        }
        return lrhi_ok();
    }
}

LRHI_API lean_obj_res lrhi_mtl_begin_render(b_lean_obj_arg device, uint32_t width, uint32_t height,
                                            b_lean_obj_arg packed) {
    @autoreleasepool {
        LRHIDevice* d = mtl_get(device);
        const lrhi_targets targets = lrhi_unpack_targets(packed);
        MTL4RenderPassDescriptor* desc = [objc_getClass("MTL4RenderPassDescriptor") new];
        for (uint32_t i = 0; i < targets.count; ++i) {
            const lrhi_target* t = &targets.at[i];
            if (t->format == MTLPixelFormatDepth32Float || t->format == MTLPixelFormatDepth32Float_Stencil8) {
                if (t->format == MTLPixelFormatDepth32Float_Stencil8) {
                    desc.stencilAttachment.texture = mtl_texture(t->texture);
                    desc.stencilAttachment.loadAction = t->load == LRHI_LOAD_CLEAR ? MTLLoadActionClear : MTLLoadActionLoad;
                    desc.stencilAttachment.storeAction = t->discard_after ? MTLStoreActionDontCare : MTLStoreActionStore;
                    desc.stencilAttachment.clearStencil = (uint32_t)t->clear[1];
                }
                desc.depthAttachment.texture = mtl_texture(t->texture);
                desc.depthAttachment.loadAction = t->load == LRHI_LOAD_CLEAR ? MTLLoadActionClear : MTLLoadActionLoad;
                desc.depthAttachment.storeAction = t->discard_after ? MTLStoreActionDontCare : MTLStoreActionStore;
                desc.depthAttachment.clearDepth = t->clear[0];
                continue;
            }
            MTLRenderPassColorAttachmentDescriptor* color = desc.colorAttachments[i];
            id<MTLTexture> texture = mtl_texture(t->texture);
            if (texture.pixelFormat != (MTLPixelFormat)t->format) {
                texture = [texture newTextureViewWithPixelFormat:(MTLPixelFormat)t->format];
                if (!texture) return lrhi_error("Metal: failed to create attachment view");
                [d->frames[d->frame]->views addObject:texture];
            }
            color.texture = texture;
            color.level = t->mip;
            color.slice = t->layer;
            color.loadAction = t->load == LRHI_LOAD_CLEAR  ? MTLLoadActionClear
                               : t->load == LRHI_LOAD_KEEP ? MTLLoadActionLoad
                                                           : MTLLoadActionDontCare;
            color.storeAction = t->discard_after ? MTLStoreActionDontCare : MTLStoreActionStore;
            color.clearColor = MTLClearColorMake(t->clear[0], t->clear[1], t->clear[2], t->clear[3]);
        }
        mtl_end_encoder(d);
        d->pass = [d->frames[d->frame]->commands renderCommandEncoderWithDescriptor:desc];
        if (!d->pass) {
            return lrhi_error("Metal: could not start a render pass");
        }
        mtl_apply_barrier(d, d->pass);
        (void)width;
        (void)height;
        return lrhi_ok();
    }
}

LRHI_API lean_obj_res lrhi_mtl_draw(b_lean_obj_arg device, uint64_t pipeline, b_lean_obj_arg buffers, uint32_t vertices,
                                    uint32_t instances, b_lean_obj_arg packed_views, b_lean_obj_arg sources) {
    const lrhi_draw_buffers draw = lrhi_unpack_draw(sources);
    @autoreleasepool {
        LRHIDevice* d = mtl_get(device);
        lrhi_viewport data[16];
        const uint32_t count = lrhi_unpack_viewports(packed_views, data);
        if (!count) return lrhi_error("Invalid viewport count");
        MTLViewport views[16];
        MTLScissorRect scissors[16];
        for (uint32_t i = 0; i < count; ++i) {
            lrhi_viewport v = data[i];
            views[i] = (MTLViewport){v.x, v.y, v.width, v.height, v.min_depth, v.max_depth};
            scissors[i] = (MTLScissorRect){v.left, v.top, v.w, v.h};
        }
        [d->pass setViewports:views count:count];
        [d->pass setScissorRects:scissors count:count];
        LRHIPipeline* p = (__bridge LRHIPipeline*)(void*)(uintptr_t)pipeline;
        [d->pass setRenderPipelineState:p->render];
        if (p->depth) {
            [d->pass setDepthStencilState:p->depth];
            [d->pass setStencilReferenceValue:(uint32_t)draw.stencil_ref];
            [d->pass setDepthBias:draw.bias slopeScale:draw.slope clamp:0];
        }
        if (!mtl_set_arguments(d, p, buffers)) return lrhi_error("Metal: could not create texture view");
        lrhi_vertex_buffer streams[LRHI_MAX_STREAMS];
        uint32_t stream_count = lrhi_unpack_streams(sources, streams);
        for (uint32_t i = 0; i < stream_count; ++i) {
            MTLGPUAddress addr = mtl_buffer(streams[i].buffer).gpuAddress + streams[i].offset;
            [d->arguments setAddress:addr atIndex:LRHI_MAX_BINDINGS - 1 - i];
        }
        [d->pass setArgumentTable:d->arguments atStages:MTLRenderStageVertex | MTLRenderStageFragment];
        [d->pass setTriangleFillMode:p->fill];
        [d->pass setFrontFacingWinding:p->winding];
        [d->pass setCullMode:p->cull];
        MTLGPUAddress args = draw.arguments ? mtl_buffer(draw.arguments).gpuAddress + draw.argument_offset : 0;
        if (draw.indices) {
            id<MTLBuffer> indices = mtl_buffer(draw.indices);
            MTLGPUAddress addr = indices.gpuAddress + draw.index_offset;
            MTLIndexType type = draw.index_bytes == 2 ? MTLIndexTypeUInt16 : MTLIndexTypeUInt32;
            NSUInteger length = indices.length - draw.index_offset;
            if (draw.arguments) {
                [d->pass drawIndexedPrimitives:p->primitive indexType:type indexBuffer:addr
                            indexBufferLength:length indirectBuffer:args];
            } else {
                [d->pass drawIndexedPrimitives:p->primitive indexCount:vertices indexType:type
                                  indexBuffer:addr indexBufferLength:length instanceCount:instances
                                   baseVertex:draw.base_vertex baseInstance:draw.first_instance];
            }
        } else if (draw.arguments) {
            [d->pass drawPrimitives:p->primitive indirectBuffer:args];
        } else {
            [d->pass drawPrimitives:p->primitive vertexStart:(uint32_t)draw.base_vertex vertexCount:vertices
                         instanceCount:instances baseInstance:draw.first_instance];
        }
        return lrhi_ok();
    }
}

LRHI_API lean_obj_res lrhi_mtl_end_render(b_lean_obj_arg device) {
    @autoreleasepool {
        mtl_end_encoder(mtl_get(device));
        return lrhi_ok();
    }
}

LRHI_API lean_obj_res lrhi_mtl_submit(b_lean_obj_arg device, uint64_t swapchain,
                                      uint32_t lane, uint64_t dependency) {
    if (lane > 2 || (lane && swapchain)) return lrhi_error("Metal: invalid queue");
    LRHISurface* surface = mtl_surface(swapchain);
    @autoreleasepool {
        LRHIDevice* d = mtl_get(device);
        LRHIFrame* f = d->frames[d->frame];
        mtl_drop_recording(d); // Ends the encoder and the command buffer.
        const id<MTL4CommandBuffer> commands[] = {f->commands};
        MTL4CommitOptions* options = [objc_getClass("MTL4CommitOptions") new];
        LRHITiming* timing = d->timingEnabled ? [LRHITiming new] : nil;
        if (timing) {
            timing->ready = dispatch_group_create();
            dispatch_group_enter(timing->ready);
            f->timing = timing;
        }
        const uint64_t point = d->submitted + 1;
        dispatch_group_t ready = d->feedbackReady;
        dispatch_group_enter(ready);
        __weak LRHIDevice* weakDevice = d;
        [options addFeedbackHandler:^(id<MTL4CommitFeedback> feedback) {
            LRHIDevice* owner = weakDevice;
            NSError* error = feedback.error;
            // Failed work cannot establish the contents promised to later submissions.
            if (error && owner) mtl_record_failure(owner, point, error);
            if (timing) {
                const double start = feedback.GPUStartTime, end = feedback.GPUEndTime;
                timing->valid = !error && start > 0 && end >= start;
                if (timing->valid) timing->nanoseconds = (uint64_t)((end - start) * 1e9 + 0.5);
                dispatch_group_leave(timing->ready);
            }
            dispatch_group_leave(ready);
        }];
        if (surface) [d->queue waitForDrawable:surface->drawable];
        id<MTL4CommandQueue> queue = lane ? d->workers[lane - 1] : d->queue;
        if (dependency) [queue waitForEvent:d->timeline value:dependency];
        [queue commit:commands count:1 options:options];
        if (surface) [d->queue signalDrawable:surface->drawable];
        if (d->submitted) [queue waitForEvent:d->timeline value:d->submitted];
        [queue signalEvent:d->timeline value:point];
        d->submitted = point;
        f->point = point;
        if (surface) surface->point = point;
        d->frame = (d->frame + 1) % LRHI_FRAMES;
        return lrhi_ok_u64(point);
    }
}

static lean_external_class* mtl_capture_class;

static void mtl_free_capture(void* data) {
    @autoreleasepool {
        LRHIPassCapture* capture = (__bridge_transfer LRHIPassCapture*)data;
        (void)capture;
    }
}

LRHI_API lean_obj_res lrhi_mtl_timestamp_frequency(b_lean_obj_arg device) {
    @autoreleasepool {
        id<MTLDevice> gpu = mtl_get(device)->device;
        if (![gpu respondsToSelector:@selector(queryTimestampFrequency)] ||
            ![gpu respondsToSelector:@selector(newCounterHeapWithDescriptor:error:)] ||
            [gpu sizeOfCounterHeapEntry:MTL4CounterHeapTypeTimestamp] != sizeof(MTL4TimestampHeapEntry))
            return lrhi_ok_u64(0);
        return lrhi_ok_u64([gpu queryTimestampFrequency]);
    }
}

LRHI_API lean_obj_res lrhi_mtl_create_timestamps(b_lean_obj_arg device, uint32_t count) {
    @autoreleasepool {
        LRHIDevice* d = mtl_get(device);
        if (!d->recording || !count) return lrhi_error("Metal: expected a recording for timestamp samples");
        LRHIFrame* frame = d->frames[d->frame];
        if (frame->timestamps.count < count) {
            MTL4CounterHeapDescriptor* desc = [objc_getClass("MTL4CounterHeapDescriptor") new];
            desc.type = MTL4CounterHeapTypeTimestamp;
            desc.count = count;
            NSError* error = nil;
            frame->timestamps = [d->device newCounterHeapWithDescriptor:desc error:&error];
            if (!frame->timestamps) return mtl_error("newCounterHeapWithDescriptor", error);
        } else {
            [frame->timestamps invalidateCounterRange:NSMakeRange(0, count)];
        }
        static dispatch_once_t once;
        dispatch_once(&once, ^{ mtl_capture_class = lean_register_external_class(mtl_free_capture, lrhi_no_children); });
        LRHIPassCapture* capture = [LRHIPassCapture new];
        capture->heap = frame->timestamps;
        capture->count = count;
        frame->capture = capture;
        return lean_io_result_mk_ok(lean_alloc_external(mtl_capture_class, (__bridge_retained void*)capture));
    }
}

LRHI_API lean_obj_res lrhi_mtl_sample_timestamp(b_lean_obj_arg device) {
    @autoreleasepool {
        LRHIDevice* d = mtl_get(device);
        LRHIFrame* frame = d->frames[d->frame];
        if (!d->recording || !frame->capture || frame->nextTimestamp >= frame->capture->count)
            return lrhi_error("Metal: timestamp outside the recording range");
        mtl_end_encoder(d);
        [frame->commands writeTimestampIntoHeap:frame->timestamps atIndex:frame->nextTimestamp++];
        return lrhi_ok();
    }
}

LRHI_API lean_obj_res lrhi_mtl_resolve_timestamps(b_lean_obj_arg samples) {
    @autoreleasepool {
        LRHIPassCapture* capture = (__bridge LRHIPassCapture*)lean_get_external_data(samples);
        NSData* data = [capture snapshot];
        lean_object* ticks = lean_mk_empty_array();
        if (data) {
            const MTL4TimestampHeapEntry* entries = data.bytes;
            for (NSUInteger i = 0; i < capture->count; ++i)
                ticks = lean_array_push(ticks, lean_box_uint64(entries[i].timestamp));
        }
        return lean_io_result_mk_ok(ticks);
    }
}

LRHI_API lean_obj_res lrhi_mtl_enable_timing(b_lean_obj_arg device) {
    mtl_get(device)->timingEnabled = YES;
    return lrhi_ok();
}

LRHI_API lean_obj_res lrhi_mtl_gpu_time(b_lean_obj_arg device, uint64_t point) {
    @autoreleasepool {
        LRHIDevice* d = mtl_get(device);
        for (LRHIFrame* frame in d->frames) {
            if (frame->point != point || !frame->timing) continue;
            LRHITiming* timing = frame->timing;
            dispatch_group_wait(timing->ready, DISPATCH_TIME_FOREVER);
            if (!timing->valid) return lrhi_error("Metal: GPU timestamp unavailable");
            return lrhi_ok_u64(timing->nanoseconds);
        }
        return lrhi_error("Metal: the time of this submission is not known");
    }
}

LRHI_API lean_obj_res lrhi_mtl_completed(b_lean_obj_arg device) {
    LRHIDevice* d = mtl_get(device);
    return d.loss ? mtl_lost(d) : lrhi_ok_u64(d->timeline.signaledValue);
}

LRHI_API lean_obj_res lrhi_mtl_wait(b_lean_obj_arg device, uint64_t point) {
    @autoreleasepool {
        return mtl_wait(mtl_get(device), point) ? lrhi_ok() : mtl_lost(mtl_get(device));
    }
}

LRHI_API lean_obj_res lrhi_mtl_surface_modes(b_lean_obj_arg device, b_lean_obj_arg window, uint32_t format) {
    (void)device;
    const lrhi_window w = lrhi_window_get(window);
    if (!w.id || !w.connection) return lrhi_error("Metal: window closed");
    const bool supported = format == MTLPixelFormatBGRA8Unorm || format == MTLPixelFormatBGRA8Unorm_sRGB;
    return lrhi_ok_u32(supported ? LRHI_FIFO | LRHI_IMMEDIATE | LRHI_FEEDBACK | LRHI_SURFACE_VIEWS : 0);
}

LRHI_API lean_obj_res lrhi_mtl_create_swapchain(b_lean_obj_arg device, b_lean_obj_arg window, uint32_t format,
                                                uint32_t mode, uint32_t view_format) {
    (void)view_format; // Non-framebuffer-only CAMetalLayer images support the paired BGRA view.
    if (mode != LRHI_FIFO && mode != LRHI_IMMEDIATE) return lrhi_error("Metal: unsupported present mode");
    @autoreleasepool {
        const lrhi_window w = lrhi_window_get(window);
        if (!w.id || !w.connection)
            return lrhi_error("Metal: expected a borrowed CAMetalLayer and NSView");
        if (format != MTLPixelFormatBGRA8Unorm && format != MTLPixelFormatBGRA8Unorm_sRGB)
            return lrhi_error("Metal: presentation requires BGRA8 or BGRA8 sRGB");
        LRHIDevice* d = mtl_get(device);
        LRHISurface* s = [LRHISurface new];
        s->layer = (__bridge CAMetalLayer*)(void*)(uintptr_t)w.id;
        s->view = (__bridge NSView*)w.connection;
        if (![s->layer isKindOfClass:objc_getClass("CAMetalLayer")] ||
            ![s->view isKindOfClass:objc_getClass("NSView")])
            return lrhi_error("Metal: invalid layer or view");
        mtl_on_main(^{
            s->previousDevice = s->layer.device;
            s->previousFormat = s->layer.pixelFormat;
            s->previousFramebufferOnly = s->layer.framebufferOnly;
            s->previousSync = s->layer.displaySyncEnabled;
            s->previousTimeout = s->layer.allowsNextDrawableTimeout;
            s->layer.device = d->device;
            s->layer.pixelFormat = (MTLPixelFormat)format;
            s->layer.framebufferOnly = NO;
            s->layer.displaySyncEnabled = mode == LRHI_FIFO;
            s->layer.allowsNextDrawableTimeout = YES;
        });
        s->presented = w.presented;
        *s->presented = false;
        [d->queue addResidencySet:s->layer.residencySet];
        return lrhi_ok_u64((uintptr_t)(__bridge_retained void*)s);
    }
}

LRHI_API lean_obj_res lrhi_mtl_destroy_swapchain(b_lean_obj_arg device, uint64_t swapchain) {
    @autoreleasepool {
        LRHIDevice* d = mtl_get(device);
        LRHISurface* s = (__bridge_transfer LRHISurface*)(void*)(uintptr_t)swapchain;
        const bool ok = mtl_wait(d, s->point);
        s->drawable = nil;
        [d->queue removeResidencySet:s->layer.residencySet];
        mtl_on_main(^{
            s->layer.framebufferOnly = s->previousFramebufferOnly;
            s->layer.displaySyncEnabled = s->previousSync;
            s->layer.allowsNextDrawableTimeout = s->previousTimeout;
            s->layer.pixelFormat = s->previousFormat;
            s->layer.device = s->previousDevice;
        });
        return ok ? lrhi_ok() : mtl_lost(d);
    }
}

LRHI_API lean_obj_res lrhi_mtl_configure_swapchain(b_lean_obj_arg device, uint64_t swapchain) {
    (void)device;
    LRHISurface* s = mtl_surface(swapchain);
    s->drawable = nil;
    s->size = lrhi_mtl_window_size((uintptr_t)(__bridge void*)s->layer, (__bridge void*)s->view, *s->presented);
    return lrhi_ok_u64(s->size);
}

LRHI_API lean_obj_res lrhi_mtl_acquire_image(b_lean_obj_arg device, uint64_t swapchain, uint32_t slot) {
    (void)device;
    (void)slot;
    @autoreleasepool {
        LRHISurface* s = mtl_surface(swapchain);
        id<CAMetalDrawable> drawable = [s->layer nextDrawable];
        if (!drawable || lrhi_pack_size(drawable.texture.width, drawable.texture.height) != s->size)
            return lrhi_ok_u64(0);
        s->drawable = drawable;
        return lrhi_ok_u64((uintptr_t)(__bridge void*)drawable.texture);
    }
}

LRHI_API lean_obj_res lrhi_mtl_present(b_lean_obj_arg device, uint64_t swapchain, uint64_t point) {
    (void)device;
    @autoreleasepool {
        LRHISurface* s = mtl_surface(swapchain);
        unsigned slot;
        @synchronized(s) {
            slot = lrhi_reserve_present(&s->history, point);
        }
        __weak LRHISurface* weakSurface = s;
        [s->drawable addPresentedHandler:^(id<MTLDrawable> drawable) {
            LRHISurface* owner = weakSurface;
            if (!owner) return;
            const double seconds = drawable.presentedTime;
            @synchronized(owner) {
                lrhi_finish_present(&owner->history, slot, point,
                                    seconds > 0 ? (uint64_t)(seconds * 1e9) : LRHI_DROPPED);
            }
        }];
        [s->drawable present];
        *s->presented = true;
        s->drawable = nil;
        return lean_io_result_mk_ok(lean_box(0));
    }
}

LRHI_API lean_obj_res lrhi_mtl_presented_time(b_lean_obj_arg device, uint64_t swapchain, uint64_t point) {
    (void)device;
    LRHISurface* s = mtl_surface(swapchain);
    @synchronized(s) {
        return lrhi_ok_u64(lrhi_present_time(&s->history, point));
    }
}
