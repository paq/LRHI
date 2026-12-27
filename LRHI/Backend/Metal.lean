module

public import LRHI.Backend.Basic

/-!
# Metal 4 backend

Metal has no texture layouts and no access masks. A barrier is a pair of stage masks.
-/

@[expose] public section

namespace LRHI.Metal

namespace Stage
def vertex   : Const := ⟨"MTLStageVertex", 0x1⟩
def fragment : Const := ⟨"MTLStageFragment", 0x2⟩
def dispatch : Const := ⟨"MTLStageDispatch", 0x8000000⟩
def blit     : Const := ⟨"MTLStageBlit", 0x10000000⟩
def all      : Const := ⟨"MTLStageAll", 0x7fffffffffffffff⟩
end Stage

def uses : List LoweredUse :=
  [⟨Use.indirect, [Stage.vertex, Stage.dispatch], []⟩,
   ⟨Use.vertexBuffer, [Stage.vertex], []⟩,
   ⟨Use.indexBuffer, [Stage.vertex], []⟩,
   ⟨Use.uniformVS, [Stage.vertex], []⟩,
   ⟨Use.uniformFS, [Stage.fragment], []⟩,
   ⟨Use.uniformCS, [Stage.dispatch], []⟩,
   ⟨Use.sampledVS, [Stage.vertex], []⟩,
   ⟨Use.sampledFS, [Stage.fragment], []⟩,
   ⟨Use.sampledCS, [Stage.dispatch], []⟩,
   ⟨Use.storageReadVS, [Stage.vertex], []⟩,
   ⟨Use.storageReadFS, [Stage.fragment], []⟩,
   ⟨Use.storageReadCS, [Stage.dispatch], []⟩,
   ⟨Use.depthRead, [Stage.fragment], []⟩,
   ⟨Use.copySrc, [Stage.blit], []⟩,
   -- No GPU stage runs for these two, so a later barrier could not chain on a narrower one.
   ⟨Use.hostRead, [Stage.all], []⟩,
   ⟨Use.present, [Stage.all], []⟩,
   ⟨Use.storageWriteFS, [Stage.fragment], []⟩,
   ⟨Use.storageWriteCS, [Stage.dispatch], []⟩,
   ⟨Use.colorAttachment, [Stage.fragment], []⟩,
   ⟨Use.depthWrite, [Stage.fragment], []⟩,
   ⟨Use.copyDst, [Stage.blit], []⟩,
   ⟨Use.handover, [Stage.all], []⟩]

theorem uses_complete : coversAllUses uses = true := by decide

def layout (_ : Layout) : Const := ⟨"0", 0⟩

def format : Format → Const
  | .rgba8Unorm => ⟨"MTLPixelFormatRGBA8Unorm", 70⟩
  | .bgra8Unorm => ⟨"MTLPixelFormatBGRA8Unorm", 80⟩
  | .rgba16Float => ⟨"MTLPixelFormatRGBA16Float", 115⟩
  | .r32Uint => ⟨"MTLPixelFormatR32Uint", 53⟩
  | .d32FloatS8 => ⟨"MTLPixelFormatDepth32Float_Stencil8", 260⟩
  | .d32Float => ⟨"MTLPixelFormatDepth32Float", 252⟩
  | .r8Uint => ⟨"MTLPixelFormatR8Uint", 13⟩
  | .r8Unorm => ⟨"MTLPixelFormatR8Unorm", 10⟩
  | .bgra8Srgb => ⟨"MTLPixelFormatBGRA8Unorm_sRGB", 81⟩
  | .rgba8Srgb => ⟨"MTLPixelFormatRGBA8Unorm_sRGB", 71⟩
  | .bc1RgbaUnorm => ⟨"MTLPixelFormatBC1_RGBA", 130⟩
  | .r32Float => ⟨"MTLPixelFormatR32Float", 55⟩

def srcScope (u : UseSet) : Scope := lowerUses uses u
def dstScope (u : UseSet) : Scope := lowerUses uses u

/-! ## Native calls -/

opaque DevicePointed : NonemptyType
/-- A native device. Its finalizer releases it if `close` was not called. -/
def Device : Type := DevicePointed.type
instance : Nonempty Device := DevicePointed.property

namespace Native
@[extern "lrhi_mtl_transfer"] opaque transfer (src dst : @& Device) (n point : UInt64) : IO Unit
@[extern "lrhi_mtl_memory_info"] opaque memoryInfo (d : @& Device) (resource : UInt64) (field : UInt32) : IO UInt64
@[extern "lrhi_mtl_set_resident"] opaque setResident (d : @& Device) (resource : UInt64) (resident : Bool) : IO Unit
@[extern "lrhi_mtl_enumerate"] opaque enumerate : IO (Array String)
@[extern "lrhi_mtl_capabilities"] opaque capabilities (d : @& Device) : IO UInt32
@[extern "lrhi_mtl_format_properties"] opaque formatProperties (d : @& Device) (fmt : UInt32) : IO UInt32
@[extern "lrhi_mtl_open"] opaque openDevice (validation allowSoftware : Bool) (index : UInt32) : IO Device
@[extern "lrhi_mtl_adapter_name"] opaque adapterName (d : @& Device) : IO String
@[extern "lrhi_mtl_diagnostics"] opaque diagnostics (d : @& Device) (severity : UInt32) : IO (Array String)
@[extern "lrhi_mtl_debug_label"] opaque debugLabel (d : @& Device) (kind : UInt32) (label : @& String) : IO Unit
@[extern "lrhi_mtl_validation_report"] opaque validationReport (d : @& Device) : IO (Array UInt64)
@[extern "lrhi_mtl_close"] opaque close (d : @& Device) : IO Unit
@[extern "lrhi_mtl_create_heap"] opaque createHeap (d : @& Device) (pool size : UInt64) : IO UInt64
@[extern "lrhi_mtl_destroy_heap"] opaque destroyHeap (d : @& Device) (heap : UInt64) : IO Unit
@[extern "lrhi_mtl_buffer_needs"] opaque bufferNeeds (d : @& Device) (size : UInt64) (memory : UInt32) : IO ByteArray
@[extern "lrhi_mtl_create_buffer"] opaque createBuffer (d : @& Device) (size : UInt64) (memory : UInt32) (heap offset : UInt64) : IO UInt64
@[extern "lrhi_mtl_destroy_buffer"] opaque destroyBuffer (d : @& Device) (b : UInt64) : IO Unit
@[extern "lrhi_mtl_write_buffer"] opaque writeBuffer (d : @& Device) (b offset : UInt64) (data : @& ByteArray) : IO Unit
@[extern "lrhi_mtl_read_buffer"] opaque readBuffer (d : @& Device) (b offset size : UInt64) : IO ByteArray
@[extern "lrhi_mtl_texture_needs"] opaque textureNeeds (d : @& Device) (format width height mips layers depth : UInt32)
  (renderTarget storage : Bool) (samples viewFormat : UInt32) : IO ByteArray
@[extern "lrhi_mtl_create_texture"] opaque createTexture (d : @& Device) (format width height mips layers depth : UInt32)
  (renderTarget storage : Bool) (samples viewFormat : UInt32) (heap offset : UInt64) : IO UInt64
@[extern "lrhi_mtl_destroy_texture"] opaque destroyTexture (d : @& Device) (t : UInt64) : IO Unit
@[extern "lrhi_mtl_create_compute_pipeline"] opaque createComputePipeline (d : @& Device) (code : @& ByteArray)
  (entry : @& String) (bindings : @& ByteArray) : IO UInt64
@[extern "lrhi_mtl_create_graphics_pipeline"] opaque createGraphicsPipeline (d : @& Device) (vertex : @& ByteArray)
  (vertexEntry : @& String) (fragment : @& ByteArray) (fragmentEntry : @& String) (bindings elements formats : @& ByteArray)
  (topology : UInt32) (raster : UInt8) (samples : UInt32) (blend : UInt16) (depth : UInt64) : IO UInt64
@[extern "lrhi_mtl_destroy_pipeline"] opaque destroyPipeline (d : @& Device) (p : UInt64) : IO Unit
@[extern "lrhi_mtl_begin"] opaque begin (d : @& Device) : IO Unit
@[extern "lrhi_mtl_barriers"] opaque barriers (d : @& Device) (packed : @& ByteArray) : IO Unit
@[extern "lrhi_mtl_copy_buffer"] opaque copyBuffer (d : @& Device) (src srcOffset dst dstOffset size : UInt64) : IO Unit
@[extern "lrhi_mtl_resolve"] opaque resolve (d : @& Device) (src dst : UInt64) (w h f : UInt32) : IO Unit
@[extern "lrhi_mtl_copy_image"] opaque copyImage (d : @& Device) (region : @& ByteArray) : IO Unit
@[extern "lrhi_mtl_copy_texture"] opaque copyTexture (d : @& Device) (toTexture : Bool) (buffer offset texture : UInt64)
  (rowPitch bytesPerBlock format mip layer width height x y : UInt32) : IO Unit
@[extern "lrhi_mtl_dispatch"] opaque dispatch (d : @& Device) (pipeline : UInt64) (buffers : @& ByteArray)
  (x y z tx ty tz : UInt32) (arguments offset : UInt64) : IO Unit
@[extern "lrhi_mtl_begin_render"] opaque beginRender (d : @& Device) (width height : UInt32)
  (targets : @& ByteArray) : IO Unit
@[extern "lrhi_mtl_draw"] opaque draw (d : @& Device) (pipeline : UInt64) (buffers : @& ByteArray)
  (vertices instances : UInt32) (views sources : @& ByteArray) : IO Unit
@[extern "lrhi_mtl_end_render"] opaque endRender (d : @& Device) : IO Unit
@[extern "lrhi_mtl_submit"] opaque submit (d : @& Device) (swapchain : UInt64) (queue : UInt32) (dependency : UInt64) : IO UInt64
@[extern "lrhi_mtl_create_swapchain"] opaque createSwapchain (d : @& Device) (window : @& NativeWindow)
  (format mode viewFormat : UInt32) : IO UInt64
@[extern "lrhi_mtl_surface_modes"] opaque surfaceModes (d : @& Device) (w : @& NativeWindow) (format : UInt32) : IO UInt32
@[extern "lrhi_mtl_presented_time"] opaque presentedTime (d : @& Device) (s point : UInt64) : IO UInt64
@[extern "lrhi_mtl_destroy_swapchain"] opaque destroySwapchain (d : @& Device) (s : UInt64) : IO Unit
@[extern "lrhi_mtl_configure_swapchain"] opaque configureSwapchain (d : @& Device) (s : UInt64) : IO UInt64
@[extern "lrhi_mtl_acquire_image"] opaque acquireImage (d : @& Device) (s : UInt64) (slot : UInt32) : IO UInt64
@[extern "lrhi_mtl_present"] opaque present (d : @& Device) (s point : UInt64) : IO Bool
@[extern "lrhi_mtl_completed"] opaque completed (d : @& Device) : IO UInt64
@[extern "lrhi_mtl_wait"] opaque wait (d : @& Device) (point : UInt64) : IO Unit
end Native

opaque TimestampHeapPointed : NonemptyType
def TimestampHeap : Type := TimestampHeapPointed.type
instance : Nonempty TimestampHeap := TimestampHeapPointed.property
@[extern "lrhi_mtl_timestamp_frequency"] opaque Native.timestampFrequency (d : @& Device) : IO UInt64
@[extern "lrhi_mtl_create_timestamps"] opaque Native.createTimestamps (d : @& Device) (count : UInt32) :
  IO TimestampHeap
@[extern "lrhi_mtl_sample_timestamp"] opaque Native.sampleTimestamp (d : @& Device) : IO Unit
@[extern "lrhi_mtl_resolve_timestamps"] opaque Native.resolveTimestamps (heap : @& TimestampHeap) :
  IO (Array UInt64)

@[extern "lrhi_mtl_enable_timing"] opaque Native.enableTiming (d : @& Device) : IO Unit
@[extern "lrhi_mtl_gpu_time"] opaque Native.gpuTime (d : @& Device) (point : UInt64) : IO UInt64

@[extern "lrhi_mtl_archive"] opaque Native.archive (d : @& Device) (path : @& String) (save : Bool) : IO Unit

instance : Backend Device where
  pipelineCacheData d := IO.FS.withTempDir fun dir => do
    let path := dir / "pipelines.metallib"
    Native.archive d path.toString true
    IO.FS.readBinFile path
  restorePipelineCache d bytes := do
    if bytes.isEmpty then return ← Native.archive d "" false
    if bytes.size < 32 then throw (IO.userError "incompatible pipeline cache")
    IO.FS.withTempDir fun dir => do
      let path := dir / "pipelines.metallib"
      IO.FS.writeBinFile path bytes
      Native.archive d path.toString false
  target := .metal
  open' o := do
    if o.forceWarp then throw (IO.userError "WARP requires Direct3D 12")
    let d ← Native.openDevice o.validation o.allowSoftware o.adapterIndex
    if o.timing then Native.enableTiming d
    return d
  enumerate := Native.enumerate
  capabilities := Native.capabilities
  formatProperties d f := Native.formatProperties d (format f).value.toUInt32
  adapterName := Native.adapterName
  transfer := Native.transfer
  memoryInfo := Native.memoryInfo
  setResident := fun d n _ => Native.setResident d n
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
    unless stages.isEmpty do throw (IO.userError "unsupported shader stages")
    Native.createGraphicsPipeline d vs vsEntry fs fsEntry (encodeBindings bs) (encodeVertexElements elements)
      (encodeRefs (formats.map fun f => (format f).value)) topology.code raster.code samples blend depth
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
  acquiredLayout := .undefined
  completed := Native.completed
  wait := Native.wait
  gpuTime := Native.gpuTime
  timestampFrequency := Native.timestampFrequency
  createTimestamps d count := do
    let heap ← Native.createTimestamps d count
    return ⟨Native.sampleTimestamp d, Native.resolveTimestamps heap⟩
  format := format
  layout := layout
  srcScope := srcScope
  dstScope := dstScope

end LRHI.Metal
