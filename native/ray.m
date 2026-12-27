// Synchronous Metal ray queries. Each scene owns its queue, geometry and both AS levels.
#include "lrhi.h"
#import <Metal/Metal.h>
#import <objc/runtime.h>

extern id<MTLDevice> lrhi_mtl_gpu(b_lean_obj_arg device);

@interface LRHIRayScene : NSObject {
@public
    id<MTLDevice> gpu;
    id<MTLCommandQueue> queue;
    id<MTLComputePipelineState> query, dispatch, prepare;
    NSString* program;
    id<MTLAccelerationStructure> bottom, top;
    MTLPrimitiveAccelerationStructureDescriptor* geometry;
    MTLInstanceAccelerationStructureDescriptor* instances;
    id<MTLBuffer> vertices;
    NSUInteger scratchSize;
    bool compacted, failed;
}
@end
@implementation LRHIRayScene
@end

static LRHIRayScene* scene(uint64_t handle) { return (__bridge LRHIRayScene*)(void*)(uintptr_t)handle; }

static bool finish(id<MTLCommandBuffer> cmd) {
    [cmd commit];
    [cmd waitUntilCompleted];
    return cmd.status == MTLCommandBufferStatusCompleted;
}

static id<MTLAccelerationStructure> build(LRHIRayScene* s, MTLAccelerationStructureDescriptor* desc,
                                          id<MTLAccelerationStructure> old, bool compact) {
    MTLAccelerationStructureSizes sizes = [s->gpu accelerationStructureSizesWithDescriptor:desc];
    NSUInteger bytes = old ? sizes.refitScratchBufferSize : sizes.buildScratchBufferSize;
    s->scratchSize = MAX(s->scratchSize, bytes);
    id<MTLBuffer> scratch = [s->gpu newBufferWithLength:MAX(bytes, 256) options:MTLResourceStorageModePrivate];
    id<MTLAccelerationStructure> result = old ?: [s->gpu newAccelerationStructureWithSize:sizes.accelerationStructureSize];
    if (!scratch || !result) return nil;
    id<MTLCommandBuffer> cmd = [s->queue commandBuffer];
    id<MTLAccelerationStructureCommandEncoder> encoder = [cmd accelerationStructureCommandEncoder];
    if (!encoder) return nil;
    if (old) [encoder refitAccelerationStructure:old descriptor:desc destination:nil scratchBuffer:scratch scratchBufferOffset:0];
    else [encoder buildAccelerationStructure:result descriptor:desc scratchBuffer:scratch scratchBufferOffset:0];
    id<MTLBuffer> size = nil;
    if (compact) {
        size = [s->gpu newBufferWithLength:8 options:MTLResourceStorageModeShared];
        if (!size) { [encoder endEncoding]; return nil; }
        [encoder writeCompactedAccelerationStructureSize:result toBuffer:size offset:0 sizeDataType:MTLDataTypeULong];
    }
    [encoder endEncoding];
    if (!finish(cmd)) return nil;
    if (!compact) return result;
    NSUInteger length = *(uint64_t*)size.contents;
    if (!length || length > result.size) return nil;
    id<MTLAccelerationStructure> smaller = [s->gpu newAccelerationStructureWithSize:length];
    if (!smaller) return nil;
    cmd = [s->queue commandBuffer];
    encoder = [cmd accelerationStructureCommandEncoder];
    if (!encoder) return nil;
    [encoder copyAndCompactAccelerationStructure:result toAccelerationStructure:smaller];
    [encoder endEncoding];
    return finish(cmd) ? smaller : nil;
}

static bool rebuild(LRHIRayScene* s, bool refit, bool compact) {
    s->bottom = build(s, s->geometry, refit ? s->bottom : nil, compact);
    if (!s->bottom) return false;
    s->instances.instancedAccelerationStructures = [objc_getClass("NSArray") arrayWithObject:s->bottom];
    s->top = build(s, s->instances, refit ? s->top : nil, compact);
    return s->top != nil;
}

LRHI_API lean_obj_res lrhi_mtl_ray_supported(b_lean_obj_arg device) {
    return lean_io_result_mk_ok(lean_box(lrhi_mtl_gpu(device).supportsRaytracing));
}

LRHI_API lean_obj_res lrhi_mtl_ray_create(b_lean_obj_arg device, b_lean_obj_arg triangles,
                                          b_lean_obj_arg translations, b_lean_obj_arg code) {
    @autoreleasepool {
        LRHIRayScene* s = [LRHIRayScene new];
        s->gpu = lrhi_mtl_gpu(device);
        if (!s->gpu.supportsRaytracing) return lrhi_error("Metal: ray tracing unsupported");
        size_t bytes = lean_sarray_size(triangles);
        size_t count = lean_sarray_size(translations) / 12;
        if (!bytes || bytes % 36 || !count || lean_sarray_size(translations) % 12)
            return lrhi_error("Metal: invalid geometry or instances");
        s->queue = [s->gpu newCommandQueue];
        s->vertices = [s->gpu newBufferWithBytes:lean_sarray_cptr(triangles) length:bytes options:MTLResourceStorageModeShared];
        id<MTLBuffer> records = [s->gpu newBufferWithLength:count * sizeof(MTLAccelerationStructureInstanceDescriptor)
                                                 options:MTLResourceStorageModeShared];
        if (!s->vertices || !records || !s->queue) return lrhi_error("Metal: ray resource allocation failed");
        MTLAccelerationStructureInstanceDescriptor* instances = records.contents;
        memset(instances, 0, records.length);
        for (size_t i = 0; i < count; ++i) {
            instances[i].mask = 255;
            const float matrix[] = {1,0,0, 0,1,0, 0,0,1};
            memcpy(&instances[i].transformationMatrix, matrix, sizeof matrix);
            memcpy(&instances[i].transformationMatrix.columns[3], lean_sarray_cptr(translations) + i * 12, 12);
        }
        MTLAccelerationStructureTriangleGeometryDescriptor* g = (id)[objc_getClass("MTLAccelerationStructureTriangleGeometryDescriptor") descriptor];
        g.vertexBuffer = s->vertices;
        g.vertexStride = 12;
        g.triangleCount = bytes / 36;
        g.opaque = YES;
        s->geometry = (id)[objc_getClass("MTLPrimitiveAccelerationStructureDescriptor") descriptor];
        s->geometry.usage = MTLAccelerationStructureUsageRefit;
        s->geometry.geometryDescriptors = [objc_getClass("NSArray") arrayWithObject:g];
        s->instances = (id)[objc_getClass("MTLInstanceAccelerationStructureDescriptor") descriptor];
        s->instances.usage = MTLAccelerationStructureUsageRefit;
        s->instances.instanceCount = count;
        s->instances.instanceDescriptorBuffer = records;
        if (!rebuild(s, false, false)) return lrhi_error("Metal: acceleration structure build failed");
        NSError* error = nil;
        NSString* text = [objc_getClass("NSString") stringWithUTF8String:lean_string_cstr(code)];
        id<MTLLibrary> lib = [s->gpu newLibraryWithSource:text options:nil error:&error];
        id<MTLFunction> fn = [lib newFunctionWithName:[objc_getClass("NSString") stringWithUTF8String:"lrhiIntersect"]];
        if (fn) s->query = [s->gpu newComputePipelineStateWithFunction:fn error:&error];
        if (!s->query) return lrhi_error("Metal: ray pipeline failed: %s", error.localizedDescription.UTF8String);
        return lrhi_ok_u64((uintptr_t)(__bridge_retained void*)s);
    }
}

LRHI_API lean_obj_res lrhi_mtl_ray_update(uint64_t handle, b_lean_obj_arg bytes, uint8_t compact) {
    @autoreleasepool {
        LRHIRayScene* s = scene(handle);
        if (s->failed || s->compacted) return lrhi_error("Metal: scene no longer updatable");
        if (!compact) {
            if (lean_sarray_size(bytes) != s->vertices.length) return lrhi_error("Metal: refit requires identical triangle count");
            memcpy(s->vertices.contents, lean_sarray_cptr(bytes), s->vertices.length);
        }
        s->failed = !rebuild(s, !compact, compact);
        s->compacted = compact;
        return s->failed ? lrhi_error("Metal: acceleration structure update failed") : lrhi_ok();
    }
}

LRHI_API lean_obj_res lrhi_mtl_ray_sizes(uint64_t handle) {
    LRHIRayScene* s = scene(handle);
    const uint64_t sizes[] = {s->bottom.size, s->top.size, s->scratchSize};
    return lrhi_ok_bytes(sizes, sizeof sizes);
}

LRHI_API lean_obj_res lrhi_mtl_ray_query(uint64_t handle, b_lean_obj_arg rays, b_lean_obj_arg program,
                                         b_lean_obj_arg records, uint8_t indirect) {
    @autoreleasepool {
        LRHIRayScene* s = scene(handle);
        const size_t size = lean_sarray_size(rays);
        if (s->failed || !size || size % 32) return lrhi_error("Metal: invalid ray query");
        const bool dispatch = lean_sarray_size(records) != 0;
        if (dispatch) {
            if (lean_sarray_size(records) != 48 || size / 32 > UINT32_MAX - 31)
                return lrhi_error("Metal: invalid shader table or ray count");
            NSString* source = [objc_getClass("NSString") stringWithUTF8String:lean_string_cstr(program)];
            if (![s->program isEqualToString:source]) {
                NSError* error = nil;
                id<MTLLibrary> lib = [s->gpu newLibraryWithSource:source options:nil error:&error];
                id<MTLFunction> dispatchFn = [lib newFunctionWithName:[objc_getClass("NSString") stringWithUTF8String:"lrhiDispatch"]];
                id<MTLFunction> prepareFn = [lib newFunctionWithName:[objc_getClass("NSString") stringWithUTF8String:"lrhiPrepare"]];
                id<MTLComputePipelineState> dispatchState = dispatchFn ?
                    [s->gpu newComputePipelineStateWithFunction:dispatchFn error:&error] : nil;
                id<MTLComputePipelineState> prepareState = prepareFn ?
                    [s->gpu newComputePipelineStateWithFunction:prepareFn error:&error] : nil;
                if (!dispatchState || !prepareState)
                    return lrhi_error("Metal: ray groups failed: %s", error ? error.localizedDescription.UTF8String : "missing group");
                s->program = source;
                s->dispatch = dispatchState;
                s->prepare = prepareState;
            }
        }
        const uint32_t count = (uint32_t)(size / 32);
        id<MTLBuffer> args = nil;
        if (indirect) {
            args = [s->gpu newBufferWithLength:16 options:MTLResourceStorageModePrivate];
            if (!args) return lrhi_error("Metal: ray indirect allocation failed");
        }
        id<MTLBuffer> inputs = [s->gpu newBufferWithBytes:lean_sarray_cptr(rays) length:size options:MTLResourceStorageModeShared];
        id<MTLBuffer> results = [s->gpu newBufferWithLength:(dispatch ? size / 8 : size / 2) options:MTLResourceStorageModeShared];
        if (!inputs || !results) return lrhi_error("Metal: ray buffer allocation failed");
        id<MTLCommandBuffer> cmd = [s->queue commandBuffer];
        id<MTLComputeCommandEncoder> encoder = [cmd computeCommandEncoder];
        if (!encoder) return lrhi_error("Metal: no ray encoder");
        if (indirect) {
            [encoder setComputePipelineState:s->prepare];
            [encoder setBuffer:args offset:0 atIndex:0];
            [encoder setBytes:&count length:4 atIndex:1];
            [encoder dispatchThreads:MTLSizeMake(1,1,1) threadsPerThreadgroup:MTLSizeMake(1,1,1)];
            [encoder memoryBarrierWithScope:MTLBarrierScopeBuffers];
        }
        [encoder setComputePipelineState:dispatch ? s->dispatch : s->query];
        [encoder setAccelerationStructure:s->top atBufferIndex:0];
        [encoder useResource:s->bottom usage:MTLResourceUsageRead];
        [encoder setBuffer:inputs offset:0 atIndex:1];
        [encoder setBuffer:results offset:0 atIndex:2];
        if (dispatch) {
            [encoder setBytes:lean_sarray_cptr(records) length:48 atIndex:3];
            [encoder setBytes:&count length:4 atIndex:4];
        }
        if (indirect) [encoder dispatchThreadgroupsWithIndirectBuffer:args indirectBufferOffset:0
                                               threadsPerThreadgroup:MTLSizeMake(32,1,1)];
        else [encoder dispatchThreads:MTLSizeMake(count, 1, 1) threadsPerThreadgroup:MTLSizeMake(32,1,1)];
        [encoder endEncoding];
        if (!finish(cmd)) return lrhi_error("Metal: ray dispatch failed");
        return lrhi_ok_bytes(results.contents, results.length);
    }
}

LRHI_API lean_obj_res lrhi_mtl_ray_destroy(uint64_t handle) {
    @autoreleasepool {
        LRHIRayScene* s = (__bridge_transfer LRHIRayScene*)(void*)(uintptr_t)handle;
        (void)s;
        return lrhi_ok();
    }
}
