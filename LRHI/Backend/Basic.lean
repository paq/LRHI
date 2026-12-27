module

public import LRHI.Core.Hazard

/-!
# What a backend provides

Each backend has two halves. The *lowering* half is pure Lean: it turns uses, layouts and
formats into native enum values. The *native* half is a set of `@[extern]` calls, one per
native operation, that take values already checked and already lowered.
-/

@[expose] public section

namespace LRHI

inductive PrimitiveTopology where
  | pointList | lineList | lineStrip | triangleList | triangleStrip
  deriving BEq, Repr

/-- Codes shared with the native pipeline constructors. -/
def PrimitiveTopology.code : PrimitiveTopology → UInt32
  | .pointList => 0
  | .lineList => 1
  | .lineStrip => 2
  | .triangleList => 3
  | .triangleStrip => 4

inductive CullMode where
  | none | front | back
  deriving Repr, DecidableEq

/-- Winding as seen with positive Y up, before conversion to native viewport coordinates. -/
inductive FrontFace where
  | counterClockwise | clockwise
  deriving Repr, DecidableEq

structure RasterState where
  wireframe : Bool := false
  cull : CullMode := .none
  frontFace : FrontFace := .counterClockwise

/-- Flags shared with the three native pipeline constructors in lrhi.h. -/
def RasterState.code (s : RasterState) : UInt8 :=
  (if s.wireframe then 1 else 0) |||
  (match s.cull with | .none => 0 | .front => 2 | .back => 4) |||
  (if s.frontFace == .clockwise then 8 else 0)

/-- A native enum value with its C name. `lake -d tests exe abicheck` compares the two. -/
structure Const where
  name : String
  value : UInt64
  deriving Repr, Inhabited

/-- Native stages and accesses of one use. -/
structure LoweredUse where
  use : UseSet
  stages : List Const
  access : List Const

/-- A barrier scope in native bits. -/
structure Scope where
  stages : UInt64
  access : UInt64
  deriving Repr, DecidableEq

def orAll (cs : List Const) : UInt64 := cs.foldl (· ||| ·.value) 0

/-- Union of the table rows whose use is in `u`. -/
def lowerUses (table : List LoweredUse) (u : UseSet) : Scope :=
  table.foldl (init := ⟨0, 0⟩) fun s row =>
    if UseSet.subset row.use u then ⟨s.stages ||| orAll row.stages, s.access ||| orAll row.access⟩ else s

/-- The table has a row with at least one stage for every use. -/
def coversAllUses (table : List LoweredUse) : Bool :=
  Use.all.all fun (_, u) => (lowerUses table u).stages != 0

inductive Format where
  | rgba8Unorm
  | bgra8Unorm
  | rgba16Float
  | r32Float
  | r32Uint
  | rgba8Srgb
  | bgra8Srgb
  | r8Unorm
  | r8Uint
  | d32Float
  | d32FloatS8
  | bc1RgbaUnorm
  deriving Repr, DecidableEq, Inhabited

def Format.all : List Format := [.rgba8Unorm, .bgra8Unorm, .rgba16Float, .r32Float, .r32Uint, .rgba8Srgb, .bgra8Srgb, .r8Unorm, .r8Uint, .d32Float, .d32FloatS8, .bc1RgbaUnorm]

def Format.blockExtent : Format → Nat
  | .bc1RgbaUnorm => 4
  | _ => 1

def Format.bytesPerBlock : Format → Nat
  | .r8Unorm | .r8Uint => 1
  | .rgba16Float | .d32FloatS8 | .bc1RgbaUnorm => 8
  | _ => 4

def Format.blocks (f : Format) (extent : Nat) : Nat :=
  (extent + f.blockExtent - 1) / f.blockExtent

/-- The other interpretation of the same color bytes, if one exists. -/
def Format.colorPartner : Format → Option Format
  | .rgba8Unorm => some .rgba8Srgb | .rgba8Srgb => some .rgba8Unorm
  | .bgra8Unorm => some .bgra8Srgb | .bgra8Srgb => some .bgra8Unorm
  | _ => none

def Format.isDepth (f : Format) : Bool := f == .d32Float || f == .d32FloatS8

def Format.colorRenderable (f : Format) : Bool := f != .bc1RgbaUnorm && f != .r32Uint && f != .r8Uint && !f.isDepth

inductive MemoryKind where
  /-- GPU only. -/
  | gpu
  /-- Written by the CPU, read by the GPU. -/
  | upload
  /-- Written by the GPU, read by the CPU. -/
  | readback
  deriving Repr, DecidableEq, Inhabited

def MemoryKind.code : MemoryKind → UInt32
  | .gpu => 0
  | .upload => 1
  | .readback => 2

structure Adapter where
  /-- One-based position in this backend's current enumeration. -/
  index : UInt32
  name : String
  deriving Repr, DecidableEq

structure FormatProperties where
  sampled : Bool
  storage : Bool
  renderSamples : List Nat
  /-- Additional view format available at creation. -/
  viewFormat : Option Format := none
  deriving Repr, DecidableEq

inductive ShadingRate where
  | full | x1y2 | x2y1 | x2y2 | x2y4 | x4y2 | x4y4
  deriving Repr, DecidableEq

def ShadingRate.code : ShadingRate → UInt64
  | .full => 0 | .x1y2 => 1 | .x2y1 => 4 | .x2y2 => 5
  | .x2y4 => 6 | .x4y2 => 9 | .x4y4 => 10

structure RateSupport where
  tier : Nat := 0
  tile : Nat := 0
  additional : Bool := false
  deriving Repr, DecidableEq

def RateSupport.accepts (s : RateSupport) (rate : ShadingRate) : Bool :=
  rate == .full || (s.tier >= 1 && (rate.code <= 5 || s.additional))

def RateSupport.imageSize (s : RateSupport) (width height : Nat) : Option (Nat × Nat) :=
  if s.tier < 2 || s.tile == 0 then none
  else some ((width+s.tile-1)/s.tile, (height+s.tile-1)/s.tile)

structure Capabilities where
  maxTextureExtent : Nat
  maxViewports : Nat
  wireframe : Bool
  presentation : Bool
  rates : RateSupport := {}
  deriving Repr, DecidableEq

/-- Validation layer messages. An API error or corruption is counted as an error. -/
structure ValidationCounts where
  info : Nat
  warnings : Nat
  errors : Nat
  deriving Repr, DecidableEq

inductive ValidationCollection where
  /-- The application did not request validation when opening this device. -/
  | notRequested
  /-- Validation is required, but the platform only reports to its log. -/
  | unsupported
  /-- At least one message was lost or could not be read. -/
  | incomplete
  | supported (counts : ValidationCounts)
  deriving Repr, DecidableEq

structure ValidationReport where
  collection : ValidationCollection
  /-- GPU submissions that failed asynchronously, independent of the validation layer. -/
  completionFailures : Nat
  deriving Repr, DecidableEq

/-- The native snapshot contains a status, three severity counts and a failure count. -/
def ValidationReport.decode (data : Array UInt64) : Except String ValidationReport := do
  let #[status, info, warnings, errors, failures] := data | throw "invalid validation snapshot"
  let collection ← match status with
    | 0 => pure ValidationCollection.notRequested
    | 1 => pure .unsupported
    | 2 => pure .incomplete
    | 3 => pure (.supported ⟨info.toNat, warnings.toNat, errors.toNat⟩)
    | _ => throw "invalid validation status"
  return ⟨collection, failures.toNat⟩

/-- Only an actual count can certify a clean validation run. -/
def ValidationReport.errorCount? (report : ValidationReport) : Option Nat :=
  match report.collection with
  | .supported counts => some (counts.errors + report.completionFailures)
  | _ => none

def ValidationReport.summary (report : ValidationReport) : String :=
  let layer := match report.collection with
    | .notRequested => "validation was not requested"
    | .unsupported => "validation counts unavailable, inspect the platform log"
    | .incomplete => "validation messages incomplete"
    | .supported c => s!"{c.errors} validation errors, {c.warnings} warnings, {c.info} informational messages"
  if report.completionFailures == 0 then layer
  else s!"{layer}, {report.completionFailures} failed GPU submissions"

structure DeviceOptions where
  /-- Allocate GPU-only resources from shared heaps. -/
  suballocate : Bool := false
  /-- Limit the number of outstanding swapchain frames. -/
  frames : Nat := 3
  /-- Zero selects the preferred compatible device. Other indices never fall back. -/
  adapterIndex : UInt32 := 0
  requireWireframe : Bool := false
  requirePresentation : Bool := false
  requiredStorageFormats : List Format := []
  /-- Turn on the native validation layer. Opening fails if it is not installed. -/
  validation : Bool := false
  /-- Allow software adapters, such as WARP and lavapipe. -/
  allowSoftware : Bool := false
  /-- Select DXGI WARP explicitly, with no hardware fallback. D3D12 only. -/
  forceWarp : Bool := false
  /-- Measure how long the GPU takes for each submission; see `Device.gpuTime`. -/
  timing : Bool := false

/-- A native resource pointer. It is meaningful only to the backend that made it. -/
abbrev NativeRef := UInt64

/-- A lowered barrier, in the field order that the C side reads. -/
structure NativeNeeds where
  size : Nat
  align : Nat
  /-- Resources with the same number can lie in one heap. It is meaningful only to the backend. -/
  pool : UInt64
  /-- The driver wants this resource to have memory of its own. -/
  alone : Bool

/-- Read four little-endian `u64`; see `lrhi_ok_needs` in `native/lrhi.h`. -/
@[no_expose] def decodeNeeds (b : ByteArray) : NativeNeeds :=
  let word (i : Nat) : UInt64 :=
    (List.range 8).foldr (init := 0) fun j x => x <<< 8 ||| (b.get! (8 * i + j)).toUInt64
  { size := (word 0).toNat, align := (word 1).toNat, pool := word 2, alone := word 3 != 0 }

/-- A lowered barrier, in the field order that the C side reads. -/
structure NativeBarrier where
  isTexture : Bool
  resource : NativeRef
  mip : UInt64 := 0
  mips : UInt64 := 1
  layer : UInt64 := 0
  layers : UInt64 := 1
  src : Scope
  dst : Scope
  old : UInt64
  new : UInt64

private def pushU64 (b : ByteArray) (x : UInt64) : ByteArray :=
  (List.range 8).foldl (init := b) fun b i => b.push (x >>> (8 * i).toUInt64).toUInt8

/-- Serialize as twelve little-endian `u64` per barrier; see `lrhi_barrier` in `native/lrhi.h`. -/
@[no_expose] def encodeBarriers (bs : List NativeBarrier) : ByteArray :=
  bs.foldl (init := ByteArray.emptyWithCapacity (bs.length * 96)) fun b x =>
    [if x.isTexture then 1 else 0, x.resource, x.mip, x.mips, x.layer, x.layers, x.src.stages, x.src.access,
      x.dst.stages, x.dst.access, x.old, x.new].foldl pushU64 b

/-- A copy between a buffer and a region of one mip and layer. -/
structure NativeTextureCopy where
  buffer : NativeRef
  bufferOffset : UInt64
  /-- Bytes from one row to the next. -/
  rowPitch : UInt32
  bytesPerBlock : UInt32
  format : UInt32
  texture : NativeRef
  mip : UInt32
  layer : UInt32
  width : UInt32
  height : UInt32
  x : UInt32 := 0
  y : UInt32 := 0

/-- What a backend wants a shader compiled to. -/
inductive ShaderTarget where
  | spirv
  | dxil
  /-- Metal Shading Language source. The system compiles it when the pipeline is created. -/
  | metal
  deriving Repr, DecidableEq

/-- One buffer slot of a pipeline. -/
structure NativeBinding where
  /-- See `BindingKind.code`. -/
  kind : UInt64
  slot : UInt64
  /-- `Binding.minSize` -/
  size : UInt64
  arrayIndex : UInt64 := 0
  /-- Vulkan descriptor set or Direct3D register space. Metal uses a flat table. -/
  space : UInt64 := 0

/-- Serialize as five little-endian `u64` per binding; see `lrhi_binding`. -/
@[no_expose] def encodeBindings (bs : List NativeBinding) : ByteArray :=
  bs.foldl (init := .empty) fun b x => [x.kind, x.slot, x.size, x.arrayIndex, x.space].foldl pushU64 b

@[no_expose] def encodeRefs (rs : List NativeRef) : ByteArray := rs.foldl pushU64 .empty

/-- One location in a checked native vertex descriptor. -/
structure NativeVertexElement where
  stream : UInt64
  location : UInt64
  offset : UInt64
  format : UInt64
  stride : UInt64
  perInstance : UInt64
  semanticIndex : UInt64
  semantic : String

@[no_expose] def encodeVertexElements (elements : List NativeVertexElement) : ByteArray :=
  elements.foldl (init := .empty) fun b x =>
    let b := [x.stream, x.location, x.offset, x.format, x.stride, x.perInstance, x.semanticIndex].foldl pushU64 b
    let name := x.semantic.toUTF8
    (List.range 64).foldl (fun b i => b.push (name[i]?.getD 0)) b

structure NativeVertexBuffer where
  buffer : NativeRef
  offset : UInt64
  size : UInt64
  stride : UInt64

/-- Native streams and draw parameters. -/
structure DrawBuffers where
  indices : NativeRef := 0
  indexOffset : UInt64 := 0
  indexBytes : UInt64 := 0
  arguments : NativeRef := 0
  argumentOffset : UInt64 := 0
  stencilRef : UInt64 := 0
  bias : UInt64 := 0
  rate : ShadingRate := .full
  rateImage : NativeRef := 0
  rateSize : Option (Nat × Nat) := none
  /-- The same 32 bits encode an unsigned first vertex on non-indexed draws. -/
  baseVertex : Int32 := 0
  firstInstance : UInt32 := 0
  vertexBuffers : List NativeVertexBuffer := []

@[no_expose] def DrawBuffers.encode (b : DrawBuffers) : ByteArray :=
  let fixed := encodeRefs [b.indices, b.indexOffset, b.indexBytes, b.arguments, b.argumentOffset, b.stencilRef, b.bias,
    b.rate.code, b.rateImage, b.baseVertex.toUInt32.toUInt64 ||| (b.firstInstance.toUInt64 <<< 32)]
  b.vertexBuffers.foldl (init := fixed) fun bytes v =>
    [v.buffer, v.offset, v.size, v.stride].foldl pushU64 bytes

structure TextureOrigin where
  mip : Nat := 0
  layer : Nat := 0
  x : Nat := 0
  y : Nat := 0
  deriving Repr, DecidableEq

structure ImageCopy where
  src : NativeRef
  dst : NativeRef
  fromPos : TextureOrigin
  toPos : TextureOrigin
  width : Nat
  height : Nat

def ImageCopy.encode (c : ImageCopy) : ByteArray :=
  let a := c.fromPos
  let b := c.toPos
  encodeRefs [c.src, c.dst, a.mip.toUInt64, a.layer.toUInt64, a.x.toUInt64, a.y.toUInt64,
    b.mip.toUInt64, b.layer.toUInt64, b.x.toUInt64, b.y.toUInt64, c.width.toUInt64, c.height.toUInt64]

/-- Pixel coordinates measured from the upper left of an attachment. -/
structure PixelRect where
  x : Nat := 0
  y : Nat := 0
  width : Nat
  height : Nat

structure Viewport where
  rect : PixelRect
  minDepth : Float := 0
  maxDepth : Float := 1
  scissor : Option PixelRect := none

/-- Ten 64-bit fields matching lrhi_viewport. -/
@[no_expose] def encodeViewports (views : List Viewport) : ByteArray :=
  views.foldl (init := .empty) fun bytes v =>
    let r := v.rect
    let s := v.scissor.getD r
    [r.x.toUInt64, r.y.toUInt64, r.width.toUInt64, r.height.toUInt64,
      v.minDepth.toBits, v.maxDepth.toBits, s.x.toUInt64, s.y.toUInt64,
      s.width.toUInt64, s.height.toUInt64].foldl pushU64 bytes

/-- A color target of a render pass. -/
structure NativeTarget where
  texture : NativeRef
  format : UInt64
  mip : UInt64
  layer : UInt64
  /-- 0 clears, 1 loads, 2 discards. -/
  load : UInt64
  discardAfter : Bool
  samples : UInt64
  clear : Float × Float × Float × Float

/-- Serialize as eleven little-endian 64-bit words per target; see `lrhi_target`. -/
@[no_expose] def encodeTargets (ts : List NativeTarget) : ByteArray :=
  ts.foldl (init := .empty) fun b t =>
    let (red, green, blue, alpha) := t.clear
    [t.texture, t.format, t.mip, t.layer, t.load, if t.discardAfter then 1 else 0, t.samples,
      red.toBits, green.toBits, blue.toBits, alpha.toBits].foldl pushU64 b

opaque NativeWindowPointed : NonemptyType
/-- A window of the system; see `LRHI.Window`. -/
def NativeWindow : Type := NativeWindowPointed.type
instance : Nonempty NativeWindow := NativeWindowPointed.property

/-- Standalone SPIR-V modules using main and position-only links. -/
structure RasterStages where
  geometry : ByteArray := .empty
  hull : ByteArray := .empty
  domain : ByteArray := .empty
  points : Nat := 0

def RasterStages.isEmpty (s : RasterStages) : Bool :=
  s.geometry.isEmpty && s.hull.isEmpty && s.domain.isEmpty && s.points == 0

/-- Record sequential boundaries in the current command buffer. The resolver
retains the counter storage and is called only after the timeline completes. -/
structure NativeTimestamps where
  sample : IO Unit
  resolve : IO (Array UInt64)

/-- The value most often used to clear an attachment. This allocation hint
does not initialize any subresource or constrain subsequent render passes. -/
inductive OptimizedClear where
  | color (red green blue alpha : Float)
  | depth (value : Float) (stencil : UInt8 := 0)

abbrev TextureAllocator := (width height mips layers depth : UInt32) → (renderTarget storage : Bool) →
  (samples viewFormat : UInt32) → (heap offset : UInt64) → IO NativeRef

class Backend (δ : Type) where
  target : ShaderTarget
  enumerate : IO (Array String)
  capabilities : δ → IO UInt32
  formatProperties : δ → Format → IO UInt32
  open' : DeviceOptions → IO δ
  adapterName : δ → IO String
  pipelineCacheData : δ → IO ByteArray := fun _ => throw (IO.userError "pipeline cache unsupported")
  restorePipelineCache : δ → ByteArray → IO Unit := fun _ _ => throw (IO.userError "pipeline cache unsupported")
  transfer : δ → δ → NativeRef → UInt64 → IO Unit := fun _ _ _ _ =>
    throw (IO.userError "resource transfer unsupported")
  memoryInfo : δ → NativeRef → UInt32 → IO UInt64 := fun _ _ _ => pure 0
  setResident : δ → NativeRef → Bool → Bool → IO Unit := fun _ _ _ _ =>
    throw (IO.userError "explicit residency unsupported")
  validationReport : δ → IO ValidationReport
  diagnostics : δ → UInt32 → IO (Array String)
  debugLabel : δ → UInt32 → String → IO Unit
  /-- Release the native device. Every resource must be destroyed first. -/
  close : δ → IO Unit
  createHeap : δ → (pool size : UInt64) → IO NativeRef
  destroyHeap : δ → NativeRef → IO Unit
  bufferNeeds : δ → (size : UInt64) → MemoryKind → IO NativeNeeds
  createBuffer : δ → (size : UInt64) → MemoryKind → (heap offset : UInt64) → IO NativeRef
  destroyBuffer : δ → NativeRef → IO Unit
  writeBuffer : δ → NativeRef → (offset : UInt64) → ByteArray → IO Unit
  readBuffer : δ → NativeRef → (offset size : UInt64) → IO ByteArray
  textureNeeds : δ → Format → (width height mips layers depth : UInt32) → (renderTarget storage : Bool) → (samples viewFormat : UInt32) → IO NativeNeeds
  createTexture : δ → Format → TextureAllocator
  /-- Backends without fast-clear metadata use the ordinary allocation path. -/
  createTextureWithClear : δ → Format → OptimizedClear → TextureAllocator :=
    fun d f _ => createTexture d f
  destroyTexture : δ → NativeRef → IO Unit
  createComputePipeline : δ → (code : ByteArray) → (entry : String) → List NativeBinding → IO NativeRef
  createGraphicsPipeline : δ → (vertex : ByteArray) → (vertexEntry : String) →
    (fragment : ByteArray) → (fragmentEntry : String) → List NativeBinding → List NativeVertexElement → List Format →
    PrimitiveTopology → RasterState → UInt32 → UInt16 → UInt64 → RasterStages → IO NativeRef
  destroyPipeline : δ → NativeRef → IO Unit
  /-- Start recording. Drops a recording that was never submitted. -/
  begin : δ → IO Unit
  barriers : δ → List NativeBarrier → IO Unit
  copyBuffer : δ → (src : NativeRef) → (srcOffset : UInt64) → (dst : NativeRef) →
    (dstOffset size : UInt64) → IO Unit
  resolve : δ → NativeRef → NativeRef → (width height format : UInt32) → IO Unit
  copyImage : δ → ImageCopy → IO Unit
  copyBufferToTexture : δ → NativeTextureCopy → IO Unit
  copyTextureToBuffer : δ → NativeTextureCopy → IO Unit
  /-- The buffers are in the order of the bindings. The last three are threads in a group. -/
  dispatch : δ → (pipeline : NativeRef) → List NativeRef → (x y z tx ty tz : UInt32) →
    (arguments offset : UInt64) → IO Unit
  /-- Start a render pass. Each draw installs its own viewport and scissor state. -/
  beginRender : δ → (width height : UInt32) → List NativeTarget → IO Unit
  /-- The buffers are in the order of the bindings. -/
  draw : δ → (pipeline : NativeRef) → List NativeRef → (vertices instances : UInt32) → List Viewport → DrawBuffers → IO Unit
  endRender : δ → IO Unit
  /-- Submit the recording. Returns its point on the timeline. If the swapchain is not zero, the
  submission waits for its acquired image, and presenting will wait for the submission. -/
  submit : δ → (swapchain : NativeRef) → (queue : UInt32) → (dependency : UInt64) → IO UInt64
  completed : δ → IO UInt64
  wait : δ → UInt64 → IO Unit
  /-- Nanoseconds from the start of a finished submission to its end. Only the last few submissions
  are known, and only if the device was opened with `timing`. -/
  gpuTime : δ → UInt64 → IO UInt64
  /-- A zero frequency indicates that this backend cannot collect pass samples. -/
  timestampFrequency : δ → IO UInt64 := fun _ => pure 0
  createTimestamps : δ → UInt32 → IO NativeTimestamps := fun _ _ =>
    throw (IO.userError "pass timestamps unsupported")
  /-- Fails if the window cannot show the format. It has no images until it is configured. -/
  createSwapchain : δ → NativeWindow → Format → (mode viewFormat : UInt32) → IO NativeRef
  surfaceModes : δ → NativeWindow → Format → IO UInt32
  presentedTime : δ → NativeRef → UInt64 → IO UInt64
  /-- Waits for the GPU. No image may be in use by a recording. -/
  destroySwapchain : δ → NativeRef → IO Unit
  /-- Wait for the GPU, drop the acquired image, and make new images that fit the window. Returns
  their size as `unpackSize` takes it, or zero if there is nothing to draw to. -/
  configureSwapchain : δ → NativeRef → IO UInt64
  /-- Acquire an image, using the semaphore `slot`. Returns the texture, which the swapchain owns,
  or zero if the images no longer fit the window. -/
  acquireImage : δ → NativeRef → (slot : UInt32) → IO NativeRef
  /-- Present the acquired image. True if the images no longer fit the window. -/
  present : δ → NativeRef → UInt64 → IO Bool
  /-- The layout to assume for an image just acquired. -/
  acquiredLayout : Layout
  format : Format → Const
  layout : Layout → Const
  /-- The first scope of a barrier. -/
  srcScope : UseSet → Scope
  /-- The second scope of a barrier. -/
  dstScope : UseSet → Scope

end LRHI
