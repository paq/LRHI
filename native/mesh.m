#include "lrhi.h"
#import <Metal/Metal.h>
#import <objc/runtime.h>
extern id<MTLDevice> lrhi_mtl_gpu(b_lean_obj_arg device);
static NSString *str(const char *s) { return [objc_getClass("NSString") stringWithUTF8String:s]; }
LRHI_API lean_obj_res lrhi_mtl_mesh_supported(b_lean_obj_arg d) {
    id<MTLDevice> gpu = lrhi_mtl_gpu(d);
    return lrhi_ok_u64([gpu supportsFamily:MTLGPUFamilyApple7]);
}
LRHI_API lean_obj_res lrhi_mtl_mesh(b_lean_obj_arg d, b_lean_obj_arg source, uint32_t groups,
        uint32_t mesh, uint32_t task, uint8_t indirect) {
    @autoreleasepool {
        id<MTLDevice> gpu = lrhi_mtl_gpu(d);
        NSError *err = nil;
        id<MTLLibrary> lib = [gpu newLibraryWithSource:str(lean_string_cstr(source)) options:nil error:&err];
        if (!lib) return lrhi_error("mesh library: %s",err.localizedDescription.UTF8String);
        MTLMeshRenderPipelineDescriptor *desc = [objc_getClass("MTLMeshRenderPipelineDescriptor") new];
        desc.meshFunction = [lib newFunctionWithName:str("meshMain")];
        desc.fragmentFunction = [lib newFunctionWithName:str("pixelMain")];
        if (task) desc.objectFunction = [lib newFunctionWithName:str("taskMain")];
        if (!desc.meshFunction || !desc.fragmentFunction || (task && !desc.objectFunction))
            return lrhi_error("missing mesh pipeline stage");
        desc.colorAttachments[0].pixelFormat = MTLPixelFormatRGBA8Unorm;
        id<MTLRenderPipelineState> p = [gpu newRenderPipelineStateWithMeshDescriptor:desc options:0 reflection:nil error:&err];
        if (!p) return lrhi_error("mesh pipeline: %s",err.localizedDescription.UTF8String);
        if (mesh > p.maxTotalThreadsPerMeshThreadgroup || task > p.maxTotalThreadsPerObjectThreadgroup)
            return lrhi_error("mesh group exceeds pipeline limit");
        MTLTextureDescriptor *tex = [objc_getClass("MTLTextureDescriptor") texture2DDescriptorWithPixelFormat:MTLPixelFormatRGBA8Unorm width:32 height:32 mipmapped:NO];
        tex.usage = MTLTextureUsageRenderTarget;
        tex.storageMode = MTLStorageModeShared;
        id<MTLTexture> target = [gpu newTextureWithDescriptor:tex];
        id<MTLCommandQueue> queue = [gpu newCommandQueue];
        id<MTLCommandBuffer> cmd = [queue commandBuffer];
        if (!target || !cmd) return lrhi_error("mesh target allocation failed");
        MTLRenderPassDescriptor *pass = [objc_getClass("MTLRenderPassDescriptor") renderPassDescriptor];
        pass.colorAttachments[0].texture = target;
        pass.colorAttachments[0].loadAction = MTLLoadActionClear;
        pass.colorAttachments[0].storeAction = MTLStoreActionStore;
        uint32_t args[] = {groups,1,1};
        id<MTLBuffer> buf = indirect ? [gpu newBufferWithBytes:args length:sizeof(args) options:0] : nil;
        if (indirect && !buf) return lrhi_error("mesh arguments allocation failed");
        id<MTLRenderCommandEncoder> enc = [cmd renderCommandEncoderWithDescriptor:pass];
        if (!enc) return lrhi_error("mesh encoder unavailable");
        [enc setRenderPipelineState:p];
        MTLSize o = MTLSizeMake(task ?: 1,1,1), m = MTLSizeMake(mesh,1,1);
        if (indirect) [enc drawMeshThreadgroupsWithIndirectBuffer:buf indirectBufferOffset:0 threadsPerObjectThreadgroup:o threadsPerMeshThreadgroup:m];
        else [enc drawMeshThreadgroups:MTLSizeMake(groups,1,1) threadsPerObjectThreadgroup:o threadsPerMeshThreadgroup:m];
        [enc endEncoding];
        [cmd commit];
        [cmd waitUntilCompleted];
        if (cmd.error) return lrhi_error("mesh dispatch: %s",cmd.error.localizedDescription.UTF8String);
        uint32_t pixels[32*32];
        [target getBytes:pixels bytesPerRow:128 fromRegion:MTLRegionMake2D(0,0,32,32) mipmapLevel:0];
        return lrhi_ok_bytes(pixels,sizeof(pixels));
    }
}
