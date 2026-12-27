module

public import LRHI.Backend.Basic

/-! # Direct3D 12 backend, on enhanced barriers -/

@[expose] public section

namespace LRHI.D3D12

namespace Sync
def all             : Const := ⟨"D3D12_BARRIER_SYNC_ALL", 0x1⟩
def indexInput      : Const := ⟨"D3D12_BARRIER_SYNC_INDEX_INPUT", 0x4⟩
def vertexShading   : Const := ⟨"D3D12_BARRIER_SYNC_VERTEX_SHADING", 0x8⟩
def pixelShading    : Const := ⟨"D3D12_BARRIER_SYNC_PIXEL_SHADING", 0x10⟩
def depthStencil    : Const := ⟨"D3D12_BARRIER_SYNC_DEPTH_STENCIL", 0x20⟩
def renderTarget    : Const := ⟨"D3D12_BARRIER_SYNC_RENDER_TARGET", 0x40⟩
def computeShading  : Const := ⟨"D3D12_BARRIER_SYNC_COMPUTE_SHADING", 0x80⟩
def copy            : Const := ⟨"D3D12_BARRIER_SYNC_COPY", 0x200⟩
def executeIndirect : Const := ⟨"D3D12_BARRIER_SYNC_EXECUTE_INDIRECT", 0x800⟩
end Sync

namespace Acc
def vertexBuffer     : Const := ⟨"D3D12_BARRIER_ACCESS_VERTEX_BUFFER", 0x1⟩
def constantBuffer   : Const := ⟨"D3D12_BARRIER_ACCESS_CONSTANT_BUFFER", 0x2⟩
def indexBuffer      : Const := ⟨"D3D12_BARRIER_ACCESS_INDEX_BUFFER", 0x4⟩
def renderTarget     : Const := ⟨"D3D12_BARRIER_ACCESS_RENDER_TARGET", 0x8⟩
def unorderedAccess  : Const := ⟨"D3D12_BARRIER_ACCESS_UNORDERED_ACCESS", 0x10⟩
def depthWrite       : Const := ⟨"D3D12_BARRIER_ACCESS_DEPTH_STENCIL_WRITE", 0x20⟩
def depthRead        : Const := ⟨"D3D12_BARRIER_ACCESS_DEPTH_STENCIL_READ", 0x40⟩
def shaderResource   : Const := ⟨"D3D12_BARRIER_ACCESS_SHADER_RESOURCE", 0x80⟩
def indirectArgument : Const := ⟨"D3D12_BARRIER_ACCESS_INDIRECT_ARGUMENT", 0x200⟩
def copyDest         : Const := ⟨"D3D12_BARRIER_ACCESS_COPY_DEST", 0x400⟩
def copySource       : Const := ⟨"D3D12_BARRIER_ACCESS_COPY_SOURCE", 0x800⟩
def noAccess         : Const := ⟨"D3D12_BARRIER_ACCESS_NO_ACCESS", 0x80000000⟩
end Acc

/-- An empty access list lowers to `D3D12_BARRIER_ACCESS_COMMON`, which is zero. -/
def uses : List LoweredUse :=
  [⟨Use.indirect, [Sync.executeIndirect], [Acc.indirectArgument]⟩,
   ⟨Use.vertexBuffer, [Sync.vertexShading], [Acc.vertexBuffer]⟩,
   ⟨Use.indexBuffer, [Sync.indexInput], [Acc.indexBuffer]⟩,
   ⟨Use.uniformVS, [Sync.vertexShading], [Acc.constantBuffer]⟩,
   ⟨Use.uniformFS, [Sync.pixelShading], [Acc.constantBuffer]⟩,
   ⟨Use.uniformCS, [Sync.computeShading], [Acc.constantBuffer]⟩,
   ⟨Use.sampledVS, [Sync.vertexShading], [Acc.shaderResource]⟩,
   ⟨Use.sampledFS, [Sync.pixelShading], [Acc.shaderResource]⟩,
   ⟨Use.sampledCS, [Sync.computeShading], [Acc.shaderResource]⟩,
   -- Read-only storage is bound as an SRV.
   ⟨Use.storageReadVS, [Sync.vertexShading], [Acc.shaderResource]⟩,
   ⟨Use.storageReadFS, [Sync.pixelShading], [Acc.shaderResource]⟩,
   ⟨Use.storageReadCS, [Sync.computeShading], [Acc.shaderResource]⟩,
   ⟨Use.depthRead, [Sync.depthStencil], [Acc.depthRead]⟩,
   ⟨Use.copySrc, [Sync.copy], [Acc.copySource]⟩,
   ⟨Use.hostRead, [Sync.all], []⟩,
   ⟨Use.present, [Sync.all], []⟩,
   ⟨Use.storageWriteFS, [Sync.pixelShading], [Acc.unorderedAccess]⟩,
   ⟨Use.storageWriteCS, [Sync.computeShading], [Acc.unorderedAccess]⟩,
   ⟨Use.colorAttachment, [Sync.renderTarget], [Acc.renderTarget]⟩,
   ⟨Use.depthWrite, [Sync.depthStencil], [Acc.depthWrite]⟩,
   ⟨Use.copyDst, [Sync.copy], [Acc.copyDest]⟩,
   ⟨Use.handover, [Sync.all], []⟩]

theorem uses_complete : coversAllUses uses = true := by decide

def layout : Layout → Const
  | .undefined => ⟨"D3D12_BARRIER_LAYOUT_UNDEFINED", 0xffffffff⟩
  | .linear => ⟨"D3D12_BARRIER_LAYOUT_UNDEFINED", 0xffffffff⟩
  -- Only the queue-specific common layout permits SRV and UAV access at the same time.
  | .general => ⟨"D3D12_BARRIER_LAYOUT_DIRECT_QUEUE_COMMON", 18⟩
  | .shaderReadOnly => ⟨"D3D12_BARRIER_LAYOUT_SHADER_RESOURCE", 6⟩
  | .colorAttachment => ⟨"D3D12_BARRIER_LAYOUT_RENDER_TARGET", 2⟩
  | .depthAttachment => ⟨"D3D12_BARRIER_LAYOUT_DEPTH_STENCIL_WRITE", 4⟩
  | .depthReadOnly => ⟨"D3D12_BARRIER_LAYOUT_DIRECT_QUEUE_GENERIC_READ", 19⟩
  | .copySrc => ⟨"D3D12_BARRIER_LAYOUT_COPY_SOURCE", 7⟩
  | .copyDst => ⟨"D3D12_BARRIER_LAYOUT_COPY_DEST", 8⟩
  | .common => ⟨"D3D12_BARRIER_LAYOUT_COMMON", 0⟩
  | .present => ⟨"D3D12_BARRIER_LAYOUT_PRESENT", 0⟩

/-- The accesses that Direct3D 12 permits in the layout that `l` lowers to. -/
def permitted : Layout → List Const
  | .undefined | .linear | .present | .common => []
  | .general => [Acc.shaderResource, Acc.unorderedAccess, Acc.copySource, Acc.copyDest]
  | .shaderReadOnly => [Acc.shaderResource]
  | .colorAttachment => [Acc.renderTarget]
  | .depthAttachment => [Acc.depthRead, Acc.depthWrite]
  | .depthReadOnly => [Acc.shaderResource, Acc.depthRead, Acc.copySource]
  | .copySrc => [Acc.copySource]
  | .copyDst => [Acc.copyDest]

/-- Every use that LRHI allows in a texture layout is legal in the lowered layout. -/
theorem layouts_permit_uses :
    ∀ l ∈ [Layout.general, .shaderReadOnly, .colorAttachment, .depthAttachment,
        .depthReadOnly, .copySrc, .copyDst, .present, .common],
      (lowerUses uses l.allowed).access &&& ~~~(orAll (permitted l)) = 0 := by decide

def format : Format → Const
  | .rgba8Unorm => ⟨"DXGI_FORMAT_R8G8B8A8_UNORM", 28⟩
  | .bgra8Unorm => ⟨"DXGI_FORMAT_B8G8R8A8_UNORM", 87⟩
  | .rgba16Float => ⟨"DXGI_FORMAT_R16G16B16A16_FLOAT", 10⟩
  | .r32Uint => ⟨"DXGI_FORMAT_R32_UINT", 42⟩
  | .d32FloatS8 => ⟨"DXGI_FORMAT_D32_FLOAT_S8X24_UINT", 20⟩
  | .d32Float => ⟨"DXGI_FORMAT_D32_FLOAT", 40⟩
  | .r8Uint => ⟨"DXGI_FORMAT_R8_UINT", 62⟩
  | .r8Unorm => ⟨"DXGI_FORMAT_R8_UNORM", 61⟩
  | .bgra8Srgb => ⟨"DXGI_FORMAT_B8G8R8A8_UNORM_SRGB", 91⟩
  | .rgba8Srgb => ⟨"DXGI_FORMAT_R8G8B8A8_UNORM_SRGB", 29⟩
  | .bc1RgbaUnorm => ⟨"DXGI_FORMAT_BC1_UNORM", 71⟩
  | .r32Float => ⟨"DXGI_FORMAT_R32_FLOAT", 41⟩

/-- Nothing to wait for lowers to `SYNC_NONE` with `NO_ACCESS`. Reads need no flush, but they have to be
named next to a write: Direct3D 12 refuses a stage without an access that fits it. -/
def srcScope (u : UseSet) : Scope :=
  if u = 0#32 then ⟨0, Acc.noAccess.value⟩ else lowerUses uses u

def dstScope (u : UseSet) : Scope := lowerUses uses u

/-! ## Native calls -/

opaque DevicePointed : NonemptyType
/-- A native device. Its finalizer releases it if `close` was not called. -/
def Device : Type := DevicePointed.type
instance : Nonempty Device := DevicePointed.property

namespace Native
@[extern "lrhi_d3d12_memory_info"] opaque memoryInfo (d : @& Device) (resource : UInt64) (field : UInt32) : IO UInt64
@[extern "lrhi_d3d12_set_resident"] opaque setResident (d : @& Device) (n : UInt64) (texture resident : Bool) : IO Unit
@[extern "lrhi_d3d12_enumerate"] opaque enumerate : IO (Array String)
@[extern "lrhi_d3d12_capabilities"] opaque capabilities (d : @& Device) : IO UInt32
@[extern "lrhi_d3d12_format_properties"] opaque formatProperties (d : @& Device) (fmt : UInt32) : IO UInt32
@[extern "lrhi_d3d12_open"] opaque openDevice (validation : Bool) (softwareMode : UInt8) (index : UInt32) : IO Device
@[extern "lrhi_d3d12_adapter_name"] opaque adapterName (d : @& Device) : IO String
@[extern "lrhi_d3d12_diagnostics"] opaque diagnostics (d : @& Device) (severity : UInt32) : IO (Array String)
@[extern "lrhi_d3d12_debug_label"] opaque debugLabel (d : @& Device) (kind : UInt32) (label : @& String) : IO Unit
@[extern "lrhi_d3d12_validation_report"] opaque validationReport (d : @& Device) : IO (Array UInt64)
@[extern "lrhi_d3d12_close"] opaque close (d : @& Device) : IO Unit
@[extern "lrhi_d3d12_create_heap"] opaque createHeap (d : @& Device) (pool size : UInt64) : IO UInt64
@[extern "lrhi_d3d12_destroy_heap"] opaque destroyHeap (d : @& Device) (heap : UInt64) : IO Unit
@[extern "lrhi_d3d12_buffer_needs"] opaque bufferNeeds (d : @& Device) (size : UInt64) (memory : UInt32) : IO ByteArray
@[extern "lrhi_d3d12_create_buffer"] opaque createBuffer (d : @& Device) (size : UInt64) (memory : UInt32) (heap offset : UInt64) : IO UInt64
@[extern "lrhi_d3d12_destroy_buffer"] opaque destroyBuffer (d : @& Device) (b : UInt64) : IO Unit
@[extern "lrhi_d3d12_write_buffer"] opaque writeBuffer (d : @& Device) (b offset : UInt64) (data : @& ByteArray) : IO Unit
@[extern "lrhi_d3d12_read_buffer"] opaque readBuffer (d : @& Device) (b offset size : UInt64) : IO ByteArray
@[extern "lrhi_d3d12_texture_needs"] opaque textureNeeds (d : @& Device) (format width height mips layers depth : UInt32)
  (renderTarget storage : Bool) (samples viewFormat : UInt32) : IO ByteArray
@[extern "lrhi_d3d12_create_texture"] opaque createTexture (d : @& Device) (format width height mips layers depth : UInt32)
  (renderTarget storage : Bool) (samples viewFormat : UInt32) (heap offset : UInt64) : IO UInt64
@[extern "lrhi_d3d12_create_texture_clear"] opaque createTextureWithClear (d : @& Device) (format : UInt32)
  (clear : @& ByteArray) (width height mips layers depth : UInt32) (renderTarget storage : Bool)
  (samples viewFormat : UInt32) (heap offset : UInt64) : IO UInt64
@[extern "lrhi_d3d12_destroy_texture"] opaque destroyTexture (d : @& Device) (t : UInt64) : IO Unit
@[extern "lrhi_d3d12_create_compute_pipeline"] opaque createComputePipeline (d : @& Device) (code : @& ByteArray)
  (entry : @& String) (bindings : @& ByteArray) : IO UInt64
@[extern "lrhi_d3d12_create_graphics_pipeline"] opaque createGraphicsPipeline (d : @& Device) (vertex : @& ByteArray)
  (vertexEntry : @& String) (fragment : @& ByteArray) (fragmentEntry : @& String) (bindings elements formats : @& ByteArray)
  (topology : UInt32) (raster : UInt8) (samples : UInt32) (blend : UInt16) (depth : UInt64) : IO UInt64
@[extern "lrhi_d3d12_destroy_pipeline"] opaque destroyPipeline (d : @& Device) (p : UInt64) : IO Unit
@[extern "lrhi_d3d12_begin"] opaque begin (d : @& Device) : IO Unit
@[extern "lrhi_d3d12_barriers"] opaque barriers (d : @& Device) (packed : @& ByteArray) : IO Unit
@[extern "lrhi_d3d12_copy_buffer"] opaque copyBuffer (d : @& Device) (src srcOffset dst dstOffset size : UInt64) : IO Unit
@[extern "lrhi_d3d12_resolve"] opaque resolve (d : @& Device) (src dst : UInt64) (w h f : UInt32) : IO Unit
@[extern "lrhi_d3d12_copy_image"] opaque copyImage (d : @& Device) (region : @& ByteArray) : IO Unit
@[extern "lrhi_d3d12_copy_texture"] opaque copyTexture (d : @& Device) (toTexture : Bool) (buffer offset texture : UInt64)
  (rowPitch bytesPerBlock format mip layer width height x y : UInt32) : IO Unit
@[extern "lrhi_d3d12_dispatch"] opaque dispatch (d : @& Device) (pipeline : UInt64) (buffers : @& ByteArray)
  (x y z tx ty tz : UInt32) (arguments offset : UInt64) : IO Unit
@[extern "lrhi_d3d12_begin_render"] opaque beginRender (d : @& Device) (width height : UInt32)
  (targets : @& ByteArray) : IO Unit
@[extern "lrhi_d3d12_draw"] opaque draw (d : @& Device) (pipeline : UInt64) (buffers : @& ByteArray)
  (vertices instances : UInt32) (views sources : @& ByteArray) : IO Unit
@[extern "lrhi_d3d12_end_render"] opaque endRender (d : @& Device) : IO Unit
@[extern "lrhi_d3d12_submit"] opaque submit (d : @& Device) (swapchain : UInt64) (queue : UInt32) (dependency : UInt64) : IO UInt64
@[extern "lrhi_d3d12_create_swapchain"] opaque createSwapchain (d : @& Device) (window : @& NativeWindow)
  (format mode viewFormat : UInt32) : IO UInt64
@[extern "lrhi_d3d12_surface_modes"] opaque surfaceModes (d : @& Device) (w : @& NativeWindow) (format : UInt32) : IO UInt32
@[extern "lrhi_d3d12_presented_time"] opaque presentedTime (d : @& Device) (s point : UInt64) : IO UInt64
@[extern "lrhi_d3d12_destroy_swapchain"] opaque destroySwapchain (d : @& Device) (s : UInt64) : IO Unit
@[extern "lrhi_d3d12_configure_swapchain"] opaque configureSwapchain (d : @& Device) (s : UInt64) : IO UInt64
@[extern "lrhi_d3d12_acquire_image"] opaque acquireImage (d : @& Device) (s : UInt64) (slot : UInt32) : IO UInt64
@[extern "lrhi_d3d12_present"] opaque present (d : @& Device) (s point : UInt64) : IO Bool
@[extern "lrhi_d3d12_completed"] opaque completed (d : @& Device) : IO UInt64
@[extern "lrhi_d3d12_wait"] opaque wait (d : @& Device) (point : UInt64) : IO Unit
@[extern "lrhi_d3d12_enable_timing"] opaque enableTiming (d : @& Device) : IO Unit
@[extern "lrhi_d3d12_gpu_time"] opaque gpuTime (d : @& Device) (point : UInt64) : IO UInt64
end Native

instance : Backend Device where
  target := .dxil
  open' o := do
    if o.forceWarp && o.adapterIndex != 0 then
      throw (IO.userError "choose either WARP or an adapter index")
    let mode := if o.forceWarp then 2 else if o.allowSoftware then 1 else 0
    let d ← Native.openDevice o.validation mode.toUInt8 o.adapterIndex
    if o.timing then Native.enableTiming d
    return d
  enumerate := Native.enumerate
  capabilities := Native.capabilities
  formatProperties d f := Native.formatProperties d (format f).value.toUInt32
  memoryInfo := Native.memoryInfo
  setResident := Native.setResident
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
  createTextureWithClear d f clear :=
    -- Same four doubles and conversions as the attachment in encodeTargets.
    let values := match clear with
      | .color r g b a => [r, g, b, a]
      | .depth z ref => [z, Float.ofNat ref.toNat, 0, 0]
    Native.createTextureWithClear d (format f).value.toUInt32 (encodeRefs (values.map Float.toBits))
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
  acquiredLayout := .present
  completed := Native.completed
  wait := Native.wait
  gpuTime := Native.gpuTime
  format := format
  layout := layout
  srcScope := srcScope
  dstScope := dstScope

end LRHI.D3D12

namespace LRHI.D3D12

structure PassStatistics where
  startNs : Nat
  endNs : Nat
  visibleSamples : Nat
  vertices : Nat
  primitives : Nat
  vertexInvocations : Nat
  geometryPrimitives : Nat
  fragmentInvocations : Nat
  hullInvocations : Nat
  domainInvocations : Nat
  deriving Repr, BEq

@[extern "lrhi_d3d12_pass_data"] opaque passData (d : @& Device)
    (point : UInt64) (pass : UInt32) : IO ByteArray

def decodePass (b : ByteArray) : Except String (Option PassStatistics) := do
  if b.isEmpty then return none
  unless b.size == 88 do throw "invalid pass data"
  let word := fun (i : Nat) => (List.range 8).foldl (fun v j =>
    v + b[8*i+j]!.toNat * 256^j) 0
  let hz := word 0
  if hz == 0 then throw "invalid GPU clock"
  let ns := fun i => word i * 1000000000 / hz
  return some ⟨ns 1, ns 2, word 3, word 4, word 5, word 6, word 7, word 8, word 9, word 10⟩

#guard (decodePass ByteArray.empty).toOption == some none
#guard (decodePass ((ByteArray.mk (Array.replicate 88 0)).set! 0 4 |>.set! 16 3)).toOption.bind
  (fun p => p.map (fun s => (s.endNs, s.visibleSamples))) == some (750000000, 0)

/-- Zero-based render pass within a timed submission. Pending returns none. -/
def passStatistics (d : Device) (point pass : Nat) : IO (Option PassStatistics) := do
  unless 0 < point && point < 2^64 && pass < 64 do throw (IO.userError "invalid pass index or point")
  IO.ofExcept (decodePass (← passData d point.toUInt64 pass.toUInt32))

end LRHI.D3D12
