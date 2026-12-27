module

public import LRHI.Backend.Basic

/-! # Vulkan 1.4 backend -/

@[expose] public section

namespace LRHI.Vulkan

namespace Stage
def allCommands     : Const := ⟨"VK_PIPELINE_STAGE_2_ALL_COMMANDS_BIT", 0x10000⟩
def drawIndirect    : Const := ⟨"VK_PIPELINE_STAGE_2_DRAW_INDIRECT_BIT", 0x2⟩
def vertexShader    : Const := ⟨"VK_PIPELINE_STAGE_2_VERTEX_SHADER_BIT", 0x8⟩
def fragmentShader  : Const := ⟨"VK_PIPELINE_STAGE_2_FRAGMENT_SHADER_BIT", 0x80⟩
def earlyFragment   : Const := ⟨"VK_PIPELINE_STAGE_2_EARLY_FRAGMENT_TESTS_BIT", 0x100⟩
def lateFragment    : Const := ⟨"VK_PIPELINE_STAGE_2_LATE_FRAGMENT_TESTS_BIT", 0x200⟩
def colorOutput     : Const := ⟨"VK_PIPELINE_STAGE_2_COLOR_ATTACHMENT_OUTPUT_BIT", 0x400⟩
def computeShader   : Const := ⟨"VK_PIPELINE_STAGE_2_COMPUTE_SHADER_BIT", 0x800⟩
def host            : Const := ⟨"VK_PIPELINE_STAGE_2_HOST_BIT", 0x4000⟩
def copy            : Const := ⟨"VK_PIPELINE_STAGE_2_COPY_BIT", 0x100000000⟩
def indexInput      : Const := ⟨"VK_PIPELINE_STAGE_2_INDEX_INPUT_BIT", 0x1000000000⟩
def vertexAttribute : Const := ⟨"VK_PIPELINE_STAGE_2_VERTEX_ATTRIBUTE_INPUT_BIT", 0x2000000000⟩
end Stage

namespace Acc
def indirectRead  : Const := ⟨"VK_ACCESS_2_INDIRECT_COMMAND_READ_BIT", 0x1⟩
def indexRead     : Const := ⟨"VK_ACCESS_2_INDEX_READ_BIT", 0x2⟩
def vertexRead    : Const := ⟨"VK_ACCESS_2_VERTEX_ATTRIBUTE_READ_BIT", 0x4⟩
def uniformRead   : Const := ⟨"VK_ACCESS_2_UNIFORM_READ_BIT", 0x8⟩
def colorRead     : Const := ⟨"VK_ACCESS_2_COLOR_ATTACHMENT_READ_BIT", 0x80⟩
def colorWrite    : Const := ⟨"VK_ACCESS_2_COLOR_ATTACHMENT_WRITE_BIT", 0x100⟩
def depthRead     : Const := ⟨"VK_ACCESS_2_DEPTH_STENCIL_ATTACHMENT_READ_BIT", 0x200⟩
def depthWrite    : Const := ⟨"VK_ACCESS_2_DEPTH_STENCIL_ATTACHMENT_WRITE_BIT", 0x400⟩
def transferRead  : Const := ⟨"VK_ACCESS_2_TRANSFER_READ_BIT", 0x800⟩
def transferWrite : Const := ⟨"VK_ACCESS_2_TRANSFER_WRITE_BIT", 0x1000⟩
def hostRead      : Const := ⟨"VK_ACCESS_2_HOST_READ_BIT", 0x2000⟩
def sampledRead   : Const := ⟨"VK_ACCESS_2_SHADER_SAMPLED_READ_BIT", 0x100000000⟩
def storageRead   : Const := ⟨"VK_ACCESS_2_SHADER_STORAGE_READ_BIT", 0x200000000⟩
def storageWrite  : Const := ⟨"VK_ACCESS_2_SHADER_STORAGE_WRITE_BIT", 0x400000000⟩
def memoryRead    : Const := ⟨"VK_ACCESS_2_MEMORY_READ_BIT", 0x8000⟩
def memoryWrite   : Const := ⟨"VK_ACCESS_2_MEMORY_WRITE_BIT", 0x10000⟩
end Acc

def uses : List LoweredUse :=
  [⟨Use.indirect, [Stage.drawIndirect], [Acc.indirectRead]⟩,
   ⟨Use.vertexBuffer, [Stage.vertexAttribute], [Acc.vertexRead]⟩,
   ⟨Use.indexBuffer, [Stage.indexInput], [Acc.indexRead]⟩,
   ⟨Use.uniformVS, [Stage.vertexShader], [Acc.uniformRead]⟩,
   ⟨Use.uniformFS, [Stage.fragmentShader], [Acc.uniformRead]⟩,
   ⟨Use.uniformCS, [Stage.computeShader], [Acc.uniformRead]⟩,
   ⟨Use.sampledVS, [Stage.vertexShader], [Acc.sampledRead]⟩,
   ⟨Use.sampledFS, [Stage.fragmentShader], [Acc.sampledRead]⟩,
   ⟨Use.sampledCS, [Stage.computeShader], [Acc.sampledRead]⟩,
   ⟨Use.storageReadVS, [Stage.vertexShader], [Acc.storageRead]⟩,
   ⟨Use.storageReadFS, [Stage.fragmentShader], [Acc.storageRead]⟩,
   ⟨Use.storageReadCS, [Stage.computeShader], [Acc.storageRead]⟩,
   ⟨Use.depthRead, [Stage.earlyFragment, Stage.lateFragment], [Acc.depthRead]⟩,
   ⟨Use.copySrc, [Stage.copy], [Acc.transferRead]⟩,
   ⟨Use.hostRead, [Stage.host], [Acc.hostRead]⟩,
   -- The presentation engine synchronizes through a semaphore, so it has no access flag.
   ⟨Use.present, [Stage.allCommands], []⟩,
   ⟨Use.storageWriteFS, [Stage.fragmentShader], [Acc.storageRead, Acc.storageWrite]⟩,
   ⟨Use.storageWriteCS, [Stage.computeShader], [Acc.storageRead, Acc.storageWrite]⟩,
   ⟨Use.colorAttachment, [Stage.colorOutput], [Acc.colorRead, Acc.colorWrite]⟩,
   ⟨Use.depthWrite, [Stage.earlyFragment, Stage.lateFragment], [Acc.depthRead, Acc.depthWrite]⟩,
   ⟨Use.copyDst, [Stage.copy], [Acc.transferWrite]⟩,
   ⟨Use.handover, [Stage.allCommands], [Acc.memoryRead, Acc.memoryWrite]⟩]

theorem uses_complete : coversAllUses uses = true := by decide

def layout : Layout → Const
  | .undefined => ⟨"VK_IMAGE_LAYOUT_UNDEFINED", 0⟩
  | .linear => ⟨"VK_IMAGE_LAYOUT_UNDEFINED", 0⟩
  | .general => ⟨"VK_IMAGE_LAYOUT_GENERAL", 1⟩
  | .shaderReadOnly => ⟨"VK_IMAGE_LAYOUT_SHADER_READ_ONLY_OPTIMAL", 5⟩
  | .colorAttachment => ⟨"VK_IMAGE_LAYOUT_COLOR_ATTACHMENT_OPTIMAL", 2⟩
  | .depthAttachment => ⟨"VK_IMAGE_LAYOUT_DEPTH_STENCIL_ATTACHMENT_OPTIMAL", 3⟩
  | .depthReadOnly => ⟨"VK_IMAGE_LAYOUT_DEPTH_STENCIL_READ_ONLY_OPTIMAL", 4⟩
  | .copySrc => ⟨"VK_IMAGE_LAYOUT_TRANSFER_SRC_OPTIMAL", 6⟩
  | .copyDst => ⟨"VK_IMAGE_LAYOUT_TRANSFER_DST_OPTIMAL", 7⟩
  | .common => ⟨"VK_IMAGE_LAYOUT_GENERAL", 1⟩
  | .present => ⟨"VK_IMAGE_LAYOUT_PRESENT_SRC_KHR", 1000001002⟩

def format : Format → Const
  | .rgba8Unorm => ⟨"VK_FORMAT_R8G8B8A8_UNORM", 37⟩
  | .bgra8Unorm => ⟨"VK_FORMAT_B8G8R8A8_UNORM", 44⟩
  | .rgba16Float => ⟨"VK_FORMAT_R16G16B16A16_SFLOAT", 97⟩
  | .r32Uint => ⟨"VK_FORMAT_R32_UINT", 98⟩
  | .d32FloatS8 => ⟨"VK_FORMAT_D32_SFLOAT_S8_UINT", 130⟩
  | .d32Float => ⟨"VK_FORMAT_D32_SFLOAT", 126⟩
  | .r8Uint => ⟨"VK_FORMAT_R8_UINT", 13⟩
  | .r8Unorm => ⟨"VK_FORMAT_R8_UNORM", 9⟩
  | .bgra8Srgb => ⟨"VK_FORMAT_B8G8R8A8_SRGB", 50⟩
  | .rgba8Srgb => ⟨"VK_FORMAT_R8G8B8A8_SRGB", 43⟩
  | .bc1RgbaUnorm => ⟨"VK_FORMAT_BC1_RGBA_UNORM_BLOCK", 133⟩
  | .r32Float => ⟨"VK_FORMAT_R32_SFLOAT", 100⟩

/-- All stages count, but only writes have to be made available. -/
def srcScope (u : UseSet) : Scope :=
  ⟨(lowerUses uses u).stages, (lowerUses uses (u &&& UseSet.writeMask)).access⟩

def dstScope (u : UseSet) : Scope := lowerUses uses u

/-! ## Native calls -/

opaque DevicePointed : NonemptyType
/-- A native device. Its finalizer releases it if `close` was not called. -/
def Device : Type := DevicePointed.type
instance : Nonempty Device := DevicePointed.property

namespace Native
@[extern "lrhi_vk_memory_info"] opaque memoryInfo (d : @& Device) (resource : UInt64) (field : UInt32) : IO UInt64
@[extern "lrhi_vk_cache_data"] opaque cacheData (d : @& Device) : IO ByteArray
@[extern "lrhi_vk_restore_cache"] opaque restoreCache (d : @& Device) (data : @& ByteArray) : IO Unit
@[extern "lrhi_vk_enumerate"] opaque enumerate : IO (Array String)
@[extern "lrhi_vk_capabilities"] opaque capabilities (d : @& Device) : IO UInt32
@[extern "lrhi_vk_format_properties"] opaque formatProperties (d : @& Device) (fmt : UInt32) : IO UInt32
@[extern "lrhi_vk_open"] opaque openDevice (validation allowSoftware : Bool) (index : UInt32) : IO Device
@[extern "lrhi_vk_adapter_name"] opaque adapterName (d : @& Device) : IO String
@[extern "lrhi_vk_diagnostics"] opaque diagnostics (d : @& Device) (severity : UInt32) : IO (Array String)
@[extern "lrhi_vk_debug_label"] opaque debugLabel (d : @& Device) (kind : UInt32) (label : @& String) : IO Unit
@[extern "lrhi_vk_validation_report"] opaque validationReport (d : @& Device) : IO (Array UInt64)
@[extern "lrhi_vk_close"] opaque close (d : @& Device) : IO Unit
@[extern "lrhi_vk_create_heap"] opaque createHeap (d : @& Device) (pool size : UInt64) : IO UInt64
@[extern "lrhi_vk_destroy_heap"] opaque destroyHeap (d : @& Device) (heap : UInt64) : IO Unit
@[extern "lrhi_vk_buffer_needs"] opaque bufferNeeds (d : @& Device) (size : UInt64) (memory : UInt32) : IO ByteArray
@[extern "lrhi_vk_create_buffer"] opaque createBuffer (d : @& Device) (size : UInt64) (memory : UInt32) (heap offset : UInt64) : IO UInt64
@[extern "lrhi_vk_destroy_buffer"] opaque destroyBuffer (d : @& Device) (b : UInt64) : IO Unit
@[extern "lrhi_vk_write_buffer"] opaque writeBuffer (d : @& Device) (b offset : UInt64) (data : @& ByteArray) : IO Unit
@[extern "lrhi_vk_read_buffer"] opaque readBuffer (d : @& Device) (b offset size : UInt64) : IO ByteArray
@[extern "lrhi_vk_texture_needs"] opaque textureNeeds (d : @& Device) (format width height mips layers depth : UInt32)
  (renderTarget storage : Bool) (samples viewFormat : UInt32) : IO ByteArray
@[extern "lrhi_vk_create_texture"] opaque createTexture (d : @& Device) (format width height mips layers depth : UInt32)
  (renderTarget storage : Bool) (samples viewFormat : UInt32) (heap offset : UInt64) : IO UInt64
@[extern "lrhi_vk_destroy_texture"] opaque destroyTexture (d : @& Device) (t : UInt64) : IO Unit
@[extern "lrhi_vk_create_compute_pipeline"] opaque createComputePipeline (d : @& Device) (code : @& ByteArray)
  (entry : @& String) (bindings : @& ByteArray) : IO UInt64
@[extern "lrhi_vk_create_graphics_pipeline"] opaque createGraphicsPipeline (d : @& Device) (vertex : @& ByteArray)
  (vertexEntry : @& String) (fragment : @& ByteArray) (fragmentEntry : @& String) (bindings elements formats : @& ByteArray)
  (topology : UInt32) (raster : UInt8) (samples : UInt32) (blend : UInt16) (depth : UInt64)
  (geometry hull domain : @& ByteArray) (points : UInt32) : IO UInt64
@[extern "lrhi_vk_destroy_pipeline"] opaque destroyPipeline (d : @& Device) (p : UInt64) : IO Unit
@[extern "lrhi_vk_begin"] opaque begin (d : @& Device) : IO Unit
@[extern "lrhi_vk_barriers"] opaque barriers (d : @& Device) (packed : @& ByteArray) : IO Unit
@[extern "lrhi_vk_copy_buffer"] opaque copyBuffer (d : @& Device) (src srcOffset dst dstOffset size : UInt64) : IO Unit
@[extern "lrhi_vk_resolve"] opaque resolve (d : @& Device) (src dst : UInt64) (w h f : UInt32) : IO Unit
@[extern "lrhi_vk_copy_image"] opaque copyImage (d : @& Device) (region : @& ByteArray) : IO Unit
@[extern "lrhi_vk_copy_texture"] opaque copyTexture (d : @& Device) (toTexture : Bool) (buffer offset texture : UInt64)
  (rowPitch bytesPerBlock format mip layer width height x y : UInt32) : IO Unit
@[extern "lrhi_vk_dispatch"] opaque dispatch (d : @& Device) (pipeline : UInt64) (buffers : @& ByteArray)
  (x y z tx ty tz : UInt32) (arguments offset : UInt64) : IO Unit
@[extern "lrhi_vk_begin_render"] opaque beginRender (d : @& Device) (width height : UInt32)
  (targets : @& ByteArray) : IO Unit
@[extern "lrhi_vk_draw"] opaque draw (d : @& Device) (pipeline : UInt64) (buffers : @& ByteArray)
  (vertices instances : UInt32) (views sources : @& ByteArray) : IO Unit
@[extern "lrhi_vk_end_render"] opaque endRender (d : @& Device) : IO Unit
@[extern "lrhi_vk_submit"] opaque submit (d : @& Device) (swapchain : UInt64) (queue : UInt32) (dependency : UInt64) : IO UInt64
@[extern "lrhi_vk_create_swapchain"] opaque createSwapchain (d : @& Device) (window : @& NativeWindow)
  (format mode viewFormat : UInt32) : IO UInt64
@[extern "lrhi_vk_surface_modes"] opaque surfaceModes (d : @& Device) (w : @& NativeWindow) (format : UInt32) : IO UInt32
@[extern "lrhi_vk_presented_time"] opaque presentedTime (d : @& Device) (s point : UInt64) : IO UInt64
@[extern "lrhi_vk_destroy_swapchain"] opaque destroySwapchain (d : @& Device) (s : UInt64) : IO Unit
@[extern "lrhi_vk_configure_swapchain"] opaque configureSwapchain (d : @& Device) (s : UInt64) : IO UInt64
@[extern "lrhi_vk_acquire_image"] opaque acquireImage (d : @& Device) (s : UInt64) (slot : UInt32) : IO UInt64
@[extern "lrhi_vk_present"] opaque present (d : @& Device) (s point : UInt64) : IO Bool
@[extern "lrhi_vk_completed"] opaque completed (d : @& Device) : IO UInt64
@[extern "lrhi_vk_wait"] opaque wait (d : @& Device) (point : UInt64) : IO Unit
@[extern "lrhi_vk_enable_timing"] opaque enableTiming (d : @& Device) : IO Unit
@[extern "lrhi_vk_gpu_time"] opaque gpuTime (d : @& Device) (point : UInt64) : IO UInt64
end Native

instance : Backend Device where
  target := .spirv
  open' o := do
    if o.forceWarp then throw (IO.userError "WARP requires Direct3D 12")
    let d ← Native.openDevice o.validation o.allowSoftware o.adapterIndex
    if o.timing then Native.enableTiming d
    return d
  enumerate := Native.enumerate
  capabilities := Native.capabilities
  formatProperties d f := Native.formatProperties d (format f).value.toUInt32
  memoryInfo := Native.memoryInfo
  adapterName := Native.adapterName
  validationReport d := do IO.ofExcept (ValidationReport.decode (← Native.validationReport d))
  diagnostics := Native.diagnostics
  debugLabel := Native.debugLabel
  close := Native.close
  createHeap := Native.createHeap
  destroyHeap := Native.destroyHeap
  bufferNeeds d size memory := return decodeNeeds (← Native.bufferNeeds d size memory.code)
  textureNeeds d f w h m l z r s n v :=
    return decodeNeeds (← Native.textureNeeds d (format f).value.toUInt32 w h m l z r s n v)
  createBuffer d size memory := Native.createBuffer d size memory.code
  destroyBuffer := Native.destroyBuffer
  writeBuffer := Native.writeBuffer
  readBuffer := Native.readBuffer
  createTexture d f := Native.createTexture d (format f).value.toUInt32
  destroyTexture := Native.destroyTexture
  createComputePipeline d code entry bs := Native.createComputePipeline d code entry (encodeBindings bs)
  createGraphicsPipeline d vs vsEntry fs fsEntry bs elements formats topology raster samples blend depth stages := do
    Native.createGraphicsPipeline d vs vsEntry fs fsEntry (encodeBindings bs) (encodeVertexElements elements)
      (encodeRefs (formats.map fun f => (format f).value)) topology.code raster.code samples blend depth stages.geometry stages.hull stages.domain stages.points.toUInt32
  destroyPipeline := Native.destroyPipeline
  begin := Native.begin
  barriers d bs := Native.barriers d (encodeBarriers bs)
  copyBuffer := Native.copyBuffer
  resolve := Native.resolve
  copyImage d c := Native.copyImage d c.encode
  copyBufferToTexture d c := Native.copyTexture d true c.buffer c.bufferOffset c.texture
    c.rowPitch c.bytesPerBlock c.format c.mip c.layer c.width c.height c.x c.y
  copyTextureToBuffer d c := Native.copyTexture d false c.buffer c.bufferOffset c.texture
    c.rowPitch c.bytesPerBlock c.format c.mip c.layer c.width c.height c.x c.y
  dispatch d p buffers := Native.dispatch d p (encodeRefs buffers)
  beginRender d w h targets := Native.beginRender d w h (encodeTargets targets)
  draw d p buffers v n views sources :=
    Native.draw d p (encodeRefs buffers) v n (encodeViewports views) sources.encode
  endRender := Native.endRender
  submit := Native.submit
  surfaceModes d w f := Native.surfaceModes d w (format f).value.toUInt32
  presentedTime := Native.presentedTime
  createSwapchain d w f := Native.createSwapchain d w (format f).value.toUInt32
  destroySwapchain := Native.destroySwapchain
  configureSwapchain := Native.configureSwapchain
  acquireImage := Native.acquireImage
  present := Native.present
  -- An image has no layout before it is first presented. Its contents are not kept anyway.
  acquiredLayout := .undefined
  completed := Native.completed
  wait := Native.wait
  gpuTime := Native.gpuTime
  pipelineCacheData := Native.cacheData
  restorePipelineCache := Native.restoreCache
  format := format
  layout := layout
  srcScope := srcScope
  dstScope := dstScope

end LRHI.Vulkan
