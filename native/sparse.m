#include "lrhi.h"
#import <Metal/Metal.h>
#import <objc/runtime.h>

extern id<MTLDevice> lrhi_mtl_gpu(b_lean_obj_arg device);

@interface LRHIPages : NSObject {
@public
    id<MTL4CommandQueue> queue;
    id<MTL4CommandBuffer> commands;
    id<MTL4CommandAllocator> allocator;
    id<MTLSharedEvent> event;
    id<MTLHeap> heap;
    id<MTLTexture> texture;
    id<MTLBuffer> buffer, staging;
    id<MTLResidencySet> residency;
    MTLSize tile;
    NSUInteger bytes, columns;
    uint64_t point;
    bool failed;
}
@end
@implementation LRHIPages
@end

static LRHIPages* pages(uint64_t h) { return (__bridge LRHIPages*)(void*)(uintptr_t)h; }

static bool syncPages(LRHIPages* p) {
    [p->queue signalEvent:p->event value:++p->point];
    if (![p->event waitUntilSignaledValue:p->point timeoutMS:5000]) p->failed = true;
    return !p->failed;
}

LRHI_API lean_obj_res lrhi_mtl_page_info(b_lean_obj_arg device) {
    id<MTLDevice> gpu = lrhi_mtl_gpu(device);
    if (@available(macOS 26.4, *)) {
        if (gpu.supportsPlacementSparse) {
            MTLSize tile = [gpu sparseTileSizeWithTextureType:MTLTextureType2D pixelFormat:MTLPixelFormatRGBA8Unorm
                                                 sampleCount:1 sparsePageSize:MTLSparsePageSize64];
            return lrhi_ok_u64(lrhi_pack_size(tile.width, tile.height));
        }
    }
    return lrhi_ok_u64(0);
}

LRHI_API lean_obj_res lrhi_mtl_pages_create(b_lean_obj_arg device, uint32_t columns, uint32_t rows, uint32_t physical) {
    @autoreleasepool {
        LRHIPages* p = [LRHIPages new];
        id<MTLDevice> gpu = lrhi_mtl_gpu(device);
        p->columns = columns;
        p->tile = [gpu sparseTileSizeWithTextureType:MTLTextureType2D pixelFormat:MTLPixelFormatRGBA8Unorm
                                         sampleCount:1 sparsePageSize:MTLSparsePageSize64];
        p->bytes = [gpu sparseTileSizeInBytesForSparsePageSize:MTLSparsePageSize64];
        if (!columns || !rows || !physical || columns*p->tile.width > 16384 || rows*p->tile.height > 16384 ||
            p->tile.width * p->tile.height * 4 != p->bytes || columns * rows * p->bytes > gpu.maxBufferLength)
            return lrhi_error("Metal: invalid sparse dimensions");
        MTLHeapDescriptor* heap = [objc_getClass("MTLHeapDescriptor") new];
        heap.type = MTLHeapTypePlacement;
        heap.maxCompatiblePlacementSparsePageSize = MTLSparsePageSize64;
        heap.storageMode = MTLStorageModePrivate;
        heap.size = physical * p->bytes;
        p->heap = [gpu newHeapWithDescriptor:heap];
        MTLTextureDescriptor* tex = [objc_getClass("MTLTextureDescriptor") new];
        tex.width = columns * p->tile.width;
        tex.height = rows * p->tile.height;
        tex.placementSparsePageSize = MTLSparsePageSize64;
        tex.pixelFormat = MTLPixelFormatRGBA8Unorm;
        tex.storageMode = MTLStorageModePrivate;
        tex.usage = MTLTextureUsageShaderRead;
        p->texture = [gpu newTextureWithDescriptor:tex];
        p->buffer = [gpu newBufferWithLength:columns*rows*p->bytes options:MTLResourceStorageModePrivate
                    placementSparsePageSize:MTLSparsePageSize64];
        p->staging = [gpu newBufferWithLength:p->bytes options:MTLResourceStorageModeShared];
        p->event = [gpu newSharedEvent];
        p->queue = [gpu newMTL4CommandQueue];
        p->commands = [gpu newCommandBuffer];
        p->allocator = [gpu newCommandAllocator];
        p->residency = [gpu newResidencySetWithDescriptor:[objc_getClass("MTLResidencySetDescriptor") new] error:nil];
        if (!p->heap || !p->texture || !p->buffer || !p->staging || !p->event || !p->queue ||
            !p->commands || !p->allocator || !p->residency) return lrhi_error("Metal: sparse allocation failed");
        [p->residency addAllocation:p->heap];
        [p->residency addAllocation:p->buffer];
        [p->residency addAllocation:p->texture];
        [p->residency addAllocation:p->staging];
        [p->residency commit];
        [p->queue addResidencySet:p->residency];
        return lrhi_ok_u64((uintptr_t)(__bridge_retained void*)p);
    }
}

LRHI_API lean_obj_res lrhi_mtl_pages_map(uint64_t h, uint8_t texture, uint32_t index, uint32_t physical, uint8_t map) {
    @autoreleasepool {
        LRHIPages* p = pages(h);
        if (p->failed) return lrhi_error("Metal: sparse queue unavailable");
        MTLSparseTextureMappingMode mode = map ? MTLSparseTextureMappingModeMap : MTLSparseTextureMappingModeUnmap;
        if (texture) {
            MTL4UpdateSparseTextureMappingOperation op = {.mode = mode, .heapOffset = physical,
                .textureRegion = MTLRegionMake2D(index%p->columns, index/p->columns, 1, 1)};
            [p->queue updateTextureMappings:p->texture heap:map ? p->heap : nil operations:&op count:1];
        } else {
            MTL4UpdateSparseBufferMappingOperation op = {.mode = mode, .bufferRange = NSMakeRange(index,1), .heapOffset = physical};
            [p->queue updateBufferMappings:p->buffer heap:map ? p->heap : nil operations:&op count:1];
        }
        return syncPages(p) ? lrhi_ok() : lrhi_error("Metal: mapping timeout");
    }
}

LRHI_API lean_obj_res lrhi_mtl_pages_io(uint64_t h, uint8_t texture, uint32_t index, b_lean_obj_arg data) {
    @autoreleasepool {
        LRHIPages* p = pages(h);
        const bool write = lean_sarray_size(data) != 0;
        if (p->failed || (write && lean_sarray_size(data) != p->bytes)) return lrhi_error("Metal: invalid sparse transfer");
        if (write) memcpy(p->staging.contents, lean_sarray_cptr(data), p->bytes);
        else memset(p->staging.contents, 0, p->bytes);
        [p->allocator reset];
        [p->commands beginCommandBufferWithAllocator:p->allocator];
        id<MTL4ComputeCommandEncoder> e = [p->commands computeCommandEncoder];
        if (!e) {
            [p->commands endCommandBuffer];
            return lrhi_error("Metal: failed to start sparse transfer");
        }
        [e barrierAfterQueueStages:MTLStageResourceState beforeStages:MTLStageBlit visibilityOptions:MTL4VisibilityOptionDevice];
        if (texture) {
            MTLOrigin pos = MTLOriginMake(index%p->columns*p->tile.width, index/p->columns*p->tile.height, 0);
            if (write) [e copyFromBuffer:p->staging sourceOffset:0 sourceBytesPerRow:p->tile.width*4
                    sourceBytesPerImage:p->bytes sourceSize:p->tile toTexture:p->texture destinationSlice:0
                    destinationLevel:0 destinationOrigin:pos];
            else [e copyFromTexture:p->texture sourceSlice:0 sourceLevel:0 sourceOrigin:pos sourceSize:p->tile
                    toBuffer:p->staging destinationOffset:0 destinationBytesPerRow:p->tile.width*4 destinationBytesPerImage:p->bytes];
        } else {
            [e copyFromBuffer:write ? p->staging : p->buffer sourceOffset:write ? 0 : index*p->bytes
                     toBuffer:write ? p->buffer : p->staging destinationOffset:write ? index*p->bytes : 0 size:p->bytes];
        }
        [e endEncoding];
        [p->commands endCommandBuffer];
        const id<MTL4CommandBuffer> list[] = {p->commands};
        MTL4CommitOptions* options = [objc_getClass("MTL4CommitOptions") new];
        dispatch_group_t done = dispatch_group_create();
        dispatch_group_enter(done);
        __block NSError* error = nil;
        [options addFeedbackHandler:^(id<MTL4CommitFeedback> feedback) {
            error = feedback.error;
            dispatch_group_leave(done);
        }];
        [p->queue commit:list count:1 options:options];
        if (!syncPages(p)) return lrhi_error("Metal: sparse transfer timeout");
        dispatch_group_wait(done, DISPATCH_TIME_FOREVER);
        if (error) return lrhi_error("Metal: sparse copy failed: %s", error.localizedDescription.UTF8String);
        return lrhi_ok_bytes(p->staging.contents, write ? 0 : p->bytes);
    }
}

LRHI_API lean_obj_res lrhi_mtl_pages_close(uint64_t h) {
    @autoreleasepool {
        LRHIPages* p = (__bridge_transfer LRHIPages*)(void*)(uintptr_t)h;
        [p->queue removeResidencySet:p->residency];
        return lrhi_ok();
    }
}
