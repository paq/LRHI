module

public import LRHI.Resource

/-!
# Shaders and pipelines

A shader's interface is a value, and it is part of the type of its pipeline. The arguments
of a dispatch or a draw are a list whose type is computed from the interface: one resource for each
binding, under the right name, with the right usage, shape and size.

`LRHI.Slang` writes interfaces down from the reflection data of the Slang compiler.
-/

@[expose] public section

namespace LRHI

inductive BindingKind where
  /-- `ConstantBuffer<T>` -/
  | uniform
  | pushConstants
  /-- `StructuredBuffer<T>`, `ByteAddressBuffer` -/
  | readStorage
  /-- `RWStructuredBuffer<T>`, `RWByteAddressBuffer` -/
  | writeStorage
  | sampledImage
  | sampledColor
  | sampledArray | sampledCube | sampledVolume
  | sampler | comparisonSampler | sampledDepth
  | storageImage
  deriving Repr, DecidableEq

/-- The stages that see a binding. Vertex and fragment shaders share one set of bindings. -/
inductive BindingStage where
  | compute
  | graphics
  deriving Repr, DecidableEq

def BindingKind.use : BindingKind → BindingStage → UseSet
  | .pushConstants, _ | .sampler, _ | .comparisonSampler, _ => Use.none
  | .sampledArray, .compute | .sampledCube, .compute | .sampledVolume, .compute
  | .sampledDepth, .compute | .sampledImage, .compute | .sampledColor, .compute => Use.sampledCS
  | .sampledArray, .graphics | .sampledCube, .graphics | .sampledVolume, .graphics
  | .sampledDepth, .graphics | .sampledImage, .graphics | .sampledColor, .graphics => Use.sampledVS ||| Use.sampledFS
  | .storageImage, .compute => Use.storageWriteCS
  | .storageImage, .graphics => Use.storageWriteFS
  | .uniform, .compute => Use.uniformCS
  | .readStorage, .compute => Use.storageReadCS
  | .writeStorage, .compute => Use.storageWriteCS
  | .uniform, .graphics => Use.uniformGraphics
  | .readStorage, .graphics => Use.storageReadGraphics
  -- Not every backend can write from a vertex shader. `GraphicsInterface.Valid` forbids it.
  | .writeStorage, .graphics => Use.storageWriteFS

/-- The code that the shims know the kind by. -/
def BindingKind.code : BindingKind → UInt32
  | .uniform => 0
  | .readStorage => 1
  | .writeStorage => 2
  | .sampledDepth | .sampledImage | .sampledColor | .sampledArray | .sampledCube | .sampledVolume => 3
  | .sampler | .comparisonSampler => 6
  | .storageImage => 4
  | .pushConstants => 5

def BindingKind.isSampler (k : BindingKind) : Bool := k == .sampler || k == .comparisonSampler
def BindingKind.isImage (k : BindingKind) : Bool := k == .sampledDepth || k == .sampledArray || k == .sampledCube || k == .sampledVolume || k == .sampledImage || k == .sampledColor || k == .storageImage
def BindingKind.writable (k : BindingKind) : Bool := k == .writeStorage || k == .storageImage

/-- One reflected parameter of a shader. -/
structure Binding where
  name : String
  kind : BindingKind
  /-- The size of the constant data, or of one element. -/
  minSize : Nat
  stage : BindingStage := .compute
  /-- Fixed resource arrays expand to one typed argument per element. -/
  arrayIndex : Nat := 0
  deriving Repr, DecidableEq

def Binding.use (b : Binding) : UseSet := b.kind.use b.stage

/-- What every backend can bind. -/
def Binding.fits (b : Binding) : Bool :=
  -- Every device can bind 64 KiB of constant data. Many cannot bind more.
  0 < b.minSize && (b.kind != .uniform || b.minSize ≤ 65536) &&
    (b.kind != .pushConstants || (b.minSize ≤ 128 && b.minSize % 4 == 0))

structure ShaderInterface where
  bindings : List Binding
  /-- Threads in one group. -/
  threads : Nat × Nat × Nat
  deriving Repr, DecidableEq

/-- Metal has 31 buffer slots for each stage, which is the lowest limit of the three APIs. -/
def maxBindings : Nat := 31

/-- What every backend can run. The thread limits are those that Vulkan 1.4 guarantees. -/
structure ShaderInterface.Valid (i : ShaderInterface) : Prop where
  bindings_le : i.bindings.length ≤ maxBindings
  stages : i.bindings.all (·.stage == .compute) = true
  sizes : i.bindings.all Binding.fits = true
  threads_pos : 0 < i.threads.1 ∧ 0 < i.threads.2.1 ∧ 0 < i.threads.2.2
  threads_le : i.threads.1 ≤ 256 ∧ i.threads.2.1 ≤ 256 ∧ i.threads.2.2 ≤ 64
  group_le : i.threads.1 * i.threads.2.1 * i.threads.2.2 ≤ 256

instance (i : ShaderInterface) : Decidable i.Valid :=
  decidable_of_iff (i.bindings.length ≤ maxBindings ∧ i.bindings.all (·.stage == .compute) = true ∧
      i.bindings.all Binding.fits = true ∧
      (0 < i.threads.1 ∧ 0 < i.threads.2.1 ∧ 0 < i.threads.2.2) ∧
      (i.threads.1 ≤ 256 ∧ i.threads.2.1 ≤ 256 ∧ i.threads.2.2 ≤ 64) ∧
      i.threads.1 * i.threads.2.1 * i.threads.2.2 ≤ 256)
    ⟨fun ⟨a, x, b, c, d, e⟩ => ⟨a, x, b, c, d, e⟩, fun ⟨a, x, b, c, d, e⟩ => ⟨a, x, b, c, d, e⟩⟩

/-- Decode the hexadecimal text that `LRHI.Slang` embeds. -/
def unhex (s : String) : ByteArray :=
  let digit (c : Char) : UInt8 :=
    if c.isDigit then c.toUInt8 - '0'.toUInt8 else c.toUInt8 - 'a'.toUInt8 + 10
  (s.foldl (init := (ByteArray.emptyWithCapacity (s.utf8ByteSize / 2), (none : Option UInt8)))
    fun (bytes, high) c =>
      match high with
      | none => (bytes, some (digit c))
      | some h => (bytes.push (h * 16 + digit c), none)).1

/-- A shader compiled for one backend. -/
structure TargetCode where
  code : ByteArray
  /-- The native slot of each binding: a Vulkan binding, a Direct3D register or a Metal
  buffer index. -/
  slots : List UInt32

inductive ConstantFormat where
  | boolean | float32 | int32 | uint32
  deriving Repr, DecidableEq

/-- Bit representation preserves signed zero and NaN payloads for float constants. -/
structure SpecializationConstant where
  id : UInt32
  format : ConstantFormat
  bits : UInt32
  deriving Repr, DecidableEq

abbrev Specialization := List SpecializationConstant

def Specialization.validate (values : Specialization) : Except String Unit := do
  if values.length > 64 then throw "too many specialization constants"
  let mut seen := []
  for v in values do
    if seen.contains v.id then throw s!"duplicate specialization ID {v.id}"
    if v.format == .boolean && v.bits > 1 then throw "invalid specialization boolean"
    seen := v.id :: seen

/-- Select a compiled variant by ID, independently of declaration order. -/
def Specialization.select {α : Type} (key : α → Specialization) (variants : List α)
    (values : Specialization) : Except String α := do
  values.validate
  let first :: _ := variants | throw "no shader variants"
  let schema := key first
  schema.validate
  for row in values :: variants.map key do
    row.validate
    for c in row do
      let some spec := schema.find? (·.id == c.id) | throw s!"unknown specialization ID {c.id}"
      unless spec.format == c.format do throw s!"specialization type mismatch at ID {c.id}"
    unless row.length == schema.length do throw "missing specialization constant"
  let matchesKey := variants.filter fun v => values.all fun c => (key v).contains c
  match matchesKey with
  | [v] => return v
  | [] => throw "specialization variant was not compiled"
  | _ => throw "ambiguous specialization variant"

/-- Logical descriptor coordinates from SPIR-V and the register space reflected by DXIL.
An array has one entry per element with a common set and binding. -/
structure DescriptorLocation where
  set : UInt32
  binding : UInt32
  registerSpace : UInt32 := 0
  deriving Repr, DecidableEq, Inhabited

/-- A shader compiled for every backend, or the reason why that failed. -/
structure ComputeShader (i : ShaderInterface) where
  entry : String
  valid : i.Valid
  code : ShaderTarget → Except String TargetCode
  constants : Specialization := []
  /-- Parallel to the interface bindings. Hand-authored shaders default to set and space zero. -/
  descriptors : List DescriptorLocation := []

structure VertexAttribute where
  name : String
  scalar : String
  components : Nat
  offset : Nat
  deriving Repr, DecidableEq

structure VertexLayout where
  name : String
  perInstance : Bool
  stride : Nat
  attributes : List VertexAttribute
  deriving Repr, DecidableEq

/-- A location in the vertex entry point. System values such as SV_VertexID
are supplied by the draw and do not have an input location. -/
structure VertexInput where
  location : Nat
  semantic : String
  semanticIndex : Nat
  scalar : String
  components : Nat
  deriving Repr, DecidableEq

/-- Portable storage formats. Normalized and half formats feed float32 inputs. -/
inductive VertexFormat where
  | float | float2 | float3 | float4
  | int | int2 | int3 | int4
  | uint | uint2 | uint3 | uint4
  | half2 | half4 | unorm8x4 | snorm8x4
  deriving Repr, DecidableEq

/-- Index into each native vertex-format table. -/
def VertexFormat.code : VertexFormat → Nat
  | .float => 0 | .float2 => 1 | .float3 => 2 | .float4 => 3
  | .int => 4 | .int2 => 5 | .int3 => 6 | .int4 => 7
  | .uint => 8 | .uint2 => 9 | .uint3 => 10 | .uint4 => 11
  | .half2 => 12 | .half4 => 13 | .unorm8x4 => 14 | .snorm8x4 => 15

def VertexFormat.components : VertexFormat → Nat
  | .half2 => 2
  | .half4 | .unorm8x4 | .snorm8x4 => 4
  | f => f.code % 4 + 1

def VertexFormat.bytes : VertexFormat → Nat
  | .half2 | .unorm8x4 | .snorm8x4 => 4
  | .half4 => 8
  | f => 4 * f.components

def VertexFormat.scalar : VertexFormat → String
  | .int | .int2 | .int3 | .int4 => "int32"
  | .uint | .uint2 | .uint3 | .uint4 => "uint32"
  | _ => "float32"

structure VertexElement where
  location : Nat
  format : VertexFormat
  offset : Nat
  deriving Repr, DecidableEq

inductive VertexRate where
  | vertex | instance
  deriving Repr, DecidableEq

/-- The layout of one fixed-function stream, in bytes. The list position is the
stream index, independent of the locations of its attributes. -/
structure VertexBufferLayout where
  stride : Nat
  attributes : List VertexElement
  rate : VertexRate := .vertex
  deriving Repr, DecidableEq

/-- Include the last attribute, without requiring any trailing stride padding. -/
def VertexBufferLayout.extent (layout : VertexBufferLayout) : Nat :=
  layout.attributes.foldl (fun n a => max n (a.offset + a.format.bytes)) 0

/-- Join the application layout to Slang's locations and D3D input semantics. -/
def VertexBufferLayout.lower (layouts : List VertexBufferLayout) (inputs : List VertexInput) :
    Except String (List NativeVertexElement) := do
  if layouts.length > 16 || inputs.length > 16 then throw "at most 16 vertex streams and attributes"
  let mut seen := []
  let mut result := #[]
  for layout in layouts, stream in [:layouts.length] do
    unless !layout.attributes.isEmpty && 0 < layout.stride && layout.stride ≤ 2048 && layout.stride % 4 == 0 do
      throw s!"invalid vertex stride or empty stream {stream}"
    for a in layout.attributes do
      let some input := inputs.find? (·.location == a.location)
        | throw s!"shader has no vertex input at location {a.location}"
      if seen.contains a.location then throw s!"duplicate vertex location {a.location}"
      if a.location ≥ 16 || a.offset % 4 != 0 || a.offset + a.format.bytes > layout.stride then
        throw s!"invalid vertex location or byte offset for location {a.location} in stream {stream}"
      unless input.scalar == a.format.scalar && input.components == a.format.components do
        throw s!"vertex format mismatch at location {a.location}: expected {input.scalar}x{input.components}"
      unless input.semanticIndex < 2^32 && !input.semantic.isEmpty && input.semantic.utf8ByteSize < 64 &&
          input.semantic.toList.all (fun c => c.isAlphanum || c == '_') do
        throw s!"invalid vertex semantic at location {a.location}"
      seen := a.location :: seen
      result := result.push ({
        stream := stream.toUInt64, location := a.location.toUInt64, offset := a.offset.toUInt64,
        format := a.format.code.toUInt64, stride := layout.stride.toUInt64,
        perInstance := if layout.rate == .instance then 1 else 0,
        semantic := input.semantic, semanticIndex := input.semanticIndex.toUInt64 } : NativeVertexElement)
  if let some missing := inputs.find? (!seen.contains ·.location) then
    throw s!"missing vertex input at location {missing.location} ({missing.semantic}{missing.semanticIndex})"
  unless seen.length == inputs.length do throw "duplicate shader vertex locations"
  return result.toList

/-- What the commands have to know of a vertex and a fragment shader. -/
structure GraphicsInterface where
  bindings : List Binding
  /-- The number of colors that the fragment shader writes. -/
  colors : Nat
  streams : List VertexLayout := []
  deriving Repr, DecidableEq

/-- Eight is the limit of Direct3D 12 and Metal. -/
def maxColorTargets : Nat := 8

structure GraphicsInterface.Valid (i : GraphicsInterface) : Prop where
  bindings_le : i.bindings.length ≤ maxBindings
  stages : i.bindings.all (·.stage == .graphics) = true
  sizes : i.bindings.all Binding.fits = true
  reads : i.bindings.all (!·.kind.writable) = true
  colors_ok : i.colors ≤ maxColorTargets

instance (i : GraphicsInterface) : Decidable i.Valid :=
  decidable_of_iff (i.bindings.length ≤ maxBindings ∧ i.bindings.all (·.stage == .graphics) = true ∧ i.bindings.all Binding.fits = true ∧
      i.bindings.all (!·.kind.writable) = true ∧ i.colors ≤ maxColorTargets)
    ⟨fun ⟨a, x, b, c, d⟩ => ⟨a, x, b, c, d⟩, fun ⟨a, x, b, c, d⟩ => ⟨a, x, b, c, d⟩⟩

/-- A vertex and a fragment shader compiled for one backend. -/
structure GraphicsCode where
  vertex : ByteArray
  fragment : ByteArray
  /-- See `TargetCode.slots`. Both shaders use the same ones. -/
  slots : List UInt32

/-- A vertex and a fragment shader compiled for every backend, or the reason why that failed. -/
structure GraphicsShader (i : GraphicsInterface) where
  vertexEntry : String
  fragmentEntry : String
  valid : i.Valid
  code : ShaderTarget → Except String GraphicsCode
  constants : Specialization := []
  /-- Parallel to the interface bindings. Hand-authored shaders default to set and space zero. -/
  descriptors : List DescriptorLocation := []
  inputs : List VertexInput := []

/-- Buffer `d` can be bound to `b`. -/
structure Binding.Accepts (b : Binding) (d : BufferDesc) : Prop where
  isBuffer : b.kind.isImage = false ∧ b.kind ≠ .pushConstants ∧ b.kind.isSampler = false
  usage : d.Allows b.use
  size : b.minSize ≤ d.size

instance (b : Binding) (d : BufferDesc) : Decidable (b.Accepts d) :=
  decidable_of_iff ((b.kind.isImage = false ∧ b.kind ≠ .pushConstants ∧ b.kind.isSampler = false) ∧ d.Allows b.use ∧ b.minSize ≤ d.size)
    ⟨fun ⟨x, y, z⟩ => ⟨x, y, z⟩, fun ⟨x, y, z⟩ => ⟨x, y, z⟩⟩

inductive CompareOp where
  | never | less | equal | lessEqual | greater | notEqual | greaterEqual | always
  deriving Repr, DecidableEq

def CompareOp.code : CompareOp → UInt64
  | .never => 0 | .less => 1 | .equal => 2 | .lessEqual => 3
  | .greater => 4 | .notEqual => 5 | .greaterEqual => 6 | .always => 7

inductive Filter where
  | nearest | linear
  deriving Repr, DecidableEq

inductive AddressMode where
  | clamp | repeatMode | mirror
  deriving Repr, DecidableEq

structure SamplerDesc where
  minFilter : Filter := .nearest
  magFilter : Filter := .nearest
  mipFilter : Filter := .nearest
  addressU : AddressMode := .clamp
  addressV : AddressMode := .clamp
  anisotropy : Nat := 1
  compare : Option CompareOp := none
  deriving Repr, DecidableEq

def SamplerDesc.valid (s : SamplerDesc) : Bool :=
  s.anisotropy == 1 || (s.anisotropy > 1 && s.anisotropy ≤ 16 &&
    s.minFilter == .linear && s.magFilter == .linear && s.mipFilter == .linear)

/-- Compact index for the native sampler cache. See lrhi_sampler in lrhi.h. -/
def SamplerDesc.code (s : SamplerDesc) : UInt64 :=
  let addr : AddressMode → UInt64 := fun | .clamp => 0 | .repeatMode => 1 | .mirror => 2
  let mode := if s.anisotropy > 1 then s.anisotropy.toUInt64 + 6 else
    (if s.minFilter == .linear then 1 else 0) ||| (if s.magFilter == .linear then 2 else 0) |||
    (if s.mipFilter == .linear then 4 else 0)
  mode + 23 * (addr s.addressU + 3 * (addr s.addressV + 3 * (s.compare.map (·.code + 1)).getD 0))

/-- Scalar reads accept R32Float and single-sampled D32Float. Storage writes require R32Float. -/
def Binding.acceptsImage (b : Binding) (t : TextureDesc) (mip layer : Nat) : Bool :=
  (b.kind == .sampledDepth || b.kind == .sampledImage || b.kind == .sampledColor || b.kind == .storageImage) && t.depth == 1 && t.samples == 1 &&
    (if b.kind == .sampledColor then t.format != .r32Uint && t.format != .r8Uint && !t.format.isDepth
     else if b.kind == .sampledDepth then t.format == .d32Float
     else t.format == .r32Float || (b.kind == .sampledImage && t.format == .d32Float)) &&
    (b.kind != .storageImage || t.storage) &&
    mip < t.mips && layer < t.layers

inductive ViewShape where
  | plane | array | cube | volume
  deriving Repr, DecidableEq

structure TextureRange where
  shape : ViewShape := .plane
  mip : Nat := 0
  levels : Nat := 1
  layer : Nat := 0
  layers : Nat := 1
  format : Option Format := none
  deriving Repr, DecidableEq

def TextureRange.valid (v : TextureRange) (t : TextureDesc) (b : Binding)
    (alternate : Option Format := none) : Bool :=
  v.levels > 0 && v.mip + v.levels <= t.mips && v.layers > 0 && v.layer + v.layers <= t.layers &&
  (v.format.getD t.format == t.format || (v.format == alternate && alternate == t.format.colorPartner)) &&
  t.samples == 1 && (!t.format.isDepth || v.shape == .plane) && t.format != .r32Uint && t.format != .r8Uint &&
  match v.shape with
  | .plane => v.layers == 1 && b.kind != .storageImage && b.acceptsImage t v.mip v.layer
  | .array => b.kind == .sampledArray && t.depth == 1
  | .cube => b.kind == .sampledCube && t.depth == 1 && t.width == t.height && v.layer == 0 && v.layers == 6
  | .volume => b.kind == .sampledVolume && t.depth > 1

def TextureRange.packedMip (v : TextureRange) : UInt64 :=
  let shape : UInt64 := match v.shape with
    | .plane => 0 | .array => 1 | .cube => 2 | .volume => 3
  v.mip.toUInt64 ||| (v.layers.toUInt64 <<< 32) ||| (shape <<< 56)

/-- One resource per reflected binding, in order. -/
inductive Args (σ : Type) : List Binding → Type where
  | nil : Args σ []
  | push {b : Binding} {bs : List Binding} (words : List UInt32) (rest : Args σ bs)
      (kind : b.kind = .pushConstants := by lrhi_auto)
      (size : words.length * 4 = b.minSize := by lrhi_auto) : Args σ (b :: bs)
  | sampler {b : Binding} {bs : List Binding} (desc : SamplerDesc) (rest : Args σ bs)
      (kind : b.kind = (if desc.compare.isSome then .comparisonSampler else .sampler) := by lrhi_auto) : Args σ (b :: bs)
  | view {b : Binding} {bs : List Binding} {t : TextureDesc} (texture : Texture σ t)
      (range : TextureRange) (rest : Args σ bs) : Args σ (b :: bs)
  | allMips {b : Binding} {bs : List Binding} {t : TextureDesc} (texture : Texture σ t)
      (rest : Args σ bs) (layer : Nat := 0)
      (accepts : b.acceptsImage t 0 layer = true ∧ b.kind ≠ .storageImage := by lrhi_auto) : Args σ (b :: bs)
  | image {b : Binding} {bs : List Binding} {t : TextureDesc} (texture : Texture σ t)
      (rest : Args σ bs) (mip : Nat := 0) (layer : Nat := 0)
      (accepts : b.acceptsImage t mip layer = true := by lrhi_auto) : Args σ (b :: bs)
  /-- A read-only storage range in bytes. The stride comes from shader reflection. -/
  | range {b : Binding} {bs : List Binding} {d : BufferDesc} (buffer : Buffer σ d)
      (offset size : Nat) (rest : Args σ bs)
      (kind : b.kind = .readStorage := by lrhi_auto)
      (accepts : b.Accepts d := by lrhi_auto) : Args σ (b :: bs)
  | cons {b : Binding} {bs : List Binding} {d : BufferDesc} (buffer : Buffer σ d)
      (accepts : b.Accepts d) (rest : Args σ bs) : Args σ (b :: bs)

/-- Updating a set replaces the arguments used by future snapshots. Previously
recorded commands retain their immutable list and its original resource handles. -/
structure BindingSet (σ : Type) (bindings : List Binding) where
  private mk ::
  private current : IO.Ref (Args σ bindings)

namespace BindingSet
variable {σ : Type} {bs : List Binding}

@[no_expose] def create (args : Args σ bs) : IO (BindingSet σ bs) := return ⟨← IO.mkRef args⟩
@[no_expose] def snapshot (set : BindingSet σ bs) : IO (Args σ bs) := set.current.get
@[no_expose] def update (set : BindingSet σ bs) (args : Args σ bs) : IO Unit := set.current.set args

end BindingSet

/-- `Args.cons` with a check that the name is that of the binding. -/
def Args.named {σ : Type} (name : String) {b : Binding} {bs : List Binding} {d : BufferDesc}
    (buffer : Buffer σ d) (rest : Args σ bs) (_named : name = b.name := by lrhi_auto)
    (accepts : b.Accepts d := by lrhi_auto) : Args σ (b :: bs) :=
  .cons buffer accepts rest

/-- A pipeline of the device `σ`, for shaders with the interface `i`. -/
structure ComputePipeline (σ : Type) (i : ShaderInterface) where
  /-- Only a device creates pipelines. -/
  private mk ::
  private handle' : PipelineHandle

@[no_expose] def ComputePipeline.handle {σ : Type} {i : ShaderInterface} (p : ComputePipeline σ i) :
    PipelineHandle := p.handle'

inductive BlendFactor where
  | zero | one | srcAlpha | oneMinusSrcAlpha | dstAlpha | oneMinusDstAlpha
  deriving Repr, DecidableEq

def BlendFactor.code : BlendFactor → UInt16
  | .zero => 0 | .one => 1 | .srcAlpha => 2 | .oneMinusSrcAlpha => 3
  | .dstAlpha => 4 | .oneMinusDstAlpha => 5

def BlendFactor.readsDestination (f : BlendFactor) : Bool :=
  f == .dstAlpha || f == .oneMinusDstAlpha

/-- Both equations add the weighted source and destination in linear space. -/
inductive BlendMode where
  | disabled
  | premultipliedSourceOver
  | straightSourceOver
  /-- Add the full source RGB and leave destination alpha unchanged. -/
  | additive
  | factors (srcRGB dstRGB srcA dstA : BlendFactor)
  deriving Repr, DecidableEq

def BlendMode.readsDestination : BlendMode → Bool
  | .disabled => false
  | .factors sr dr sa da => dr != .zero || da != .zero || sr.readsDestination || sa.readsDestination
  | _ => true

/-- Three bits per factor, plus an enable bit to distinguish an all-zero blend. -/
def BlendMode.code (mode : BlendMode) : UInt16 :=
  let pack := fun (sr dr sa da : BlendFactor) =>
    (4096 : UInt16) ||| sr.code ||| (dr.code <<< 3) ||| (sa.code <<< 6) ||| (da.code <<< 9)
  match mode with
  | .disabled => 0
  | .premultipliedSourceOver => pack .one .oneMinusSrcAlpha .one .oneMinusSrcAlpha
  | .straightSourceOver => pack .srcAlpha .oneMinusSrcAlpha .one .oneMinusSrcAlpha
  | .additive => pack .one .one .zero .one
  | .factors sr dr sa da => pack sr dr sa da

inductive StencilOp where
  | keep | zero | replace | incrementClamp | decrementClamp | invert | incrementWrap | decrementWrap
  deriving Repr, DecidableEq

structure StencilFace where
  compare : CompareOp := .always
  fail : StencilOp := .keep
  depthFail : StencilOp := .keep
  pass : StencilOp := .keep
  deriving Repr, DecidableEq

structure StencilState where
  front : StencilFace := {}
  back : StencilFace := {}
  readMask : UInt8 := 255
  writeMask : UInt8 := 255
  deriving Repr, DecidableEq

structure DepthState where
  compare : CompareOp := .less
  write : Bool := true
  stencil : Option StencilState := none
  deriving Repr, DecidableEq

def StencilOp.code : StencilOp → UInt64
  | .keep => 0 | .zero => 1 | .replace => 2 | .incrementClamp => 3
  | .decrementClamp => 4 | .invert => 5 | .incrementWrap => 6 | .decrementWrap => 7

def StencilFace.code (s : StencilFace) : UInt64 :=
  s.compare.code ||| (s.fail.code <<< 3) ||| (s.depthFail.code <<< 6) ||| (s.pass.code <<< 9)

def DepthState.code (s : DepthState) : UInt64 :=
  let base : UInt64 := (s.compare.code + 1) ||| (if s.write then 16 else 0)
  match s.stencil with
  | none => base
  | some t => base ||| (32 : UInt64) ||| (t.front.code <<< 8) ||| (t.back.code <<< 20) |||
      (t.readMask.toUInt64 <<< 32) ||| (t.writeMask.toUInt64 <<< 40)

structure GraphicsPipeline (σ : Type) (i : GraphicsInterface) (formats : List Format) where
  /-- Only a device creates pipelines. -/
  private mk ::
  private handle' : PipelineHandle
  samples : Nat
  blend : BlendMode
  depth : Option DepthState
  vertexLayouts : List VertexBufferLayout

@[no_expose] def GraphicsPipeline.handle {σ : Type} {i : GraphicsInterface} {fs : List Format}
    (p : GraphicsPipeline σ i fs) : PipelineHandle := p.handle'

/-- What the type of a pipeline says. -/
inductive PipelineKind where
  | compute (i : ShaderInterface)
  | graphics (i : GraphicsInterface) (formats : List Format) (samples : Nat) (blend : BlendMode) (depth : Option DepthState)
      (vertexLayouts : List VertexBufferLayout)
  deriving Repr, DecidableEq

/-- The native object behind a live pipeline. -/
structure PipelineInfo where
  kind : PipelineKind
  native : NativeRef

abbrev PipelineTable := HandleTable PipelineTag PipelineInfo

private def lookupPipeline (t : PipelineTable) (h : PipelineHandle) (kind : PipelineKind)
    (what : String) : Except Error NativeRef :=
  match t.get? h with
  | some info => if info.kind = kind then .ok info.native else .error (.staleHandle what)
  | none => .error (.staleHandle what)

/-- Look up a pipeline. The table entry has the interface that the type promises. -/
@[no_expose] def ComputePipeline.lookup {σ : Type} {i : ShaderInterface} (p : ComputePipeline σ i)
    (t : PipelineTable) (what : String) : Except Error NativeRef :=
  lookupPipeline t p.handle (.compute i) what

/-- Look up a pipeline. The table entry has the interface and formats that the type promises. -/
@[no_expose] def GraphicsPipeline.lookup {σ : Type} {i : GraphicsInterface} {fs : List Format}
    (p : GraphicsPipeline σ i fs) (t : PipelineTable) (what : String) : Except Error NativeRef :=
  lookupPipeline t p.handle (.graphics i fs p.samples p.blend p.depth p.vertexLayouts) what

/-- Only for `LRHI.Device`. Calling it elsewhere forges a pipeline. -/
@[no_expose] def Internal.computePipeline {σ : Type} {i : ShaderInterface} (h : PipelineHandle) :
    ComputePipeline σ i := ⟨h⟩

/-- Only for `LRHI.Device`. Calling it elsewhere forges a pipeline. -/
@[no_expose] def Internal.graphicsPipeline {σ : Type} {i : GraphicsInterface} {fs : List Format}
    (h : PipelineHandle) (samples : Nat) (blend : BlendMode) (depth : Option DepthState)
    (vertexLayouts : List VertexBufferLayout := []) :
    GraphicsPipeline σ i fs := ⟨h, samples, blend, depth, vertexLayouts⟩

syntax "bind![" (ident " := " term),* "]" : term

macro_rules
  | `(bind![]) => `(Args.nil)
  | `(bind![$n:ident := $x]) => `(Args.named $(Lean.quote n.getId.toString) $x Args.nil)
  | `(bind![$n:ident := $x, $[$ns:ident := $xs],*]) =>
    `(Args.named $(Lean.quote n.getId.toString) $x bind![$[$ns:ident := $xs],*])

end LRHI
