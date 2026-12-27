module

public import LRHI.Core.Plan
public import LRHI.Core.HandleTable
public import LRHI.Backend.Basic

/-!
# Typed resources

A resource carries its description in its type. The bounds, the alignment and the declared
usage of a command are therefore propositions about values that the compiler knows, and a
command cannot be built without a proof of them. Literal values are proved by `lrhi_auto`,
which runs by default, so ordinary code never mentions a proof. Values known only at run
time are handled with `if h : ... then`, which puts the proof in scope.

A resource also carries the scope `σ` of its device. `withDevice` makes a new `σ` for each
device, so passing a resource to another device does not type-check.

One thing stays a run-time check: whether a resource has been destroyed. `Buffer.lookup` and
its siblings find that out from the generation.
-/

@[expose] public section

namespace LRHI

/-- Tag for buffer handles. -/
inductive BufferTag deriving Repr, DecidableEq, Hashable
/-- Tag for texture handles. -/
inductive TextureTag deriving Repr, DecidableEq, Hashable
/-- Tag for pipeline handles. -/
inductive PipelineTag deriving Repr, DecidableEq, Hashable

abbrev BufferHandle := Handle BufferTag
abbrev TextureHandle := Handle TextureTag
abbrev PipelineHandle := Handle PipelineTag

structure BufferDesc where
  size : Nat
  memory : MemoryKind := .gpu
  /-- Everything the buffer may be used for. -/
  usage : UseSet
  deriving Repr, DecidableEq

/-- What a description must satisfy before a buffer can be created from it. -/
structure BufferDesc.Valid (d : BufferDesc) : Prop where
  size_pos : 0 < d.size
  size_lt : d.size < 2 ^ 64
  usage_ok : UseSet.subset d.usage Layout.linear.allowed = true
  upload_reads : d.memory = .upload → d.usage.writes = false
  /-- Direct3D 12 lets the GPU only copy into readback memory. -/
  readback_copies : d.memory = .readback →
    UseSet.subset d.usage (Use.copyDst ||| Use.hostRead) = true

instance (d : BufferDesc) : Decidable d.Valid :=
  decidable_of_iff (0 < d.size ∧ d.size < 2 ^ 64 ∧
      UseSet.subset d.usage Layout.linear.allowed = true ∧
      (d.memory = .upload → d.usage.writes = false) ∧
      (d.memory = .readback → UseSet.subset d.usage (Use.copyDst ||| Use.hostRead) = true))
    ⟨fun ⟨a, b, c, e, f⟩ => ⟨a, b, c, e, f⟩, fun ⟨a, b, c, e, f⟩ => ⟨a, b, c, e, f⟩⟩

/-- A 2D texture, array, or 3D volume. It can always be copied from and to. -/
structure TextureDesc where
  format : Format := .rgba8Unorm
  width : Nat
  height : Nat
  mips : Nat := 1
  layers : Nat := 1
  depth : Nat := 1
  /-- A render pass may draw to it. -/
  renderTarget : Bool := false
  /-- Allow compute shader writes through storage image views. -/
  storage : Bool := false
  samples : Nat := 1
  deriving Repr, DecidableEq

/-- The largest texture extent that every backend must support. -/
def maxTextureExtent : Nat := 16384

def maxTextureLayers : Nat := 2048

/-- What a description must satisfy before a texture can be created from it. -/
structure TextureDesc.Valid (d : TextureDesc) : Prop where
  width_pos : 0 < d.width
  height_pos : 0 < d.height
  mips_pos : 0 < d.mips
  layers_pos : 0 < d.layers
  width_le : d.width ≤ maxTextureExtent
  height_le : d.height ≤ maxTextureExtent
  layers_le : d.layers ≤ maxTextureLayers
  samples_ok : d.samples = 1 ∨ ((d.samples = 2 ∨ d.samples = 4 ∨ d.samples = 8) ∧
    d.mips = 1 ∧ d.layers = 1 ∧ (d.renderTarget || d.format.isDepth) = true ∧ d.storage = false)
  color_ok : d.renderTarget = true → d.format.colorRenderable = true
  storage_ok : d.storage = true → d.format = .r32Float
  mips_le : d.mips ≤ (max d.depth (max d.width d.height)).log2 + 1

instance (d : TextureDesc) : Decidable d.Valid :=
  decidable_of_iff (0 < d.width ∧ 0 < d.height ∧ 0 < d.mips ∧ 0 < d.layers ∧
      d.width ≤ maxTextureExtent ∧ d.height ≤ maxTextureExtent ∧ d.layers ≤ maxTextureLayers ∧
      (d.samples = 1 ∨ ((d.samples = 2 ∨ d.samples = 4 ∨ d.samples = 8) ∧
        d.mips = 1 ∧ d.layers = 1 ∧ (d.renderTarget || d.format.isDepth) = true ∧ d.storage = false)) ∧
      (d.renderTarget = true → d.format.colorRenderable = true) ∧
      (d.storage = true → d.format = .r32Float) ∧
      d.mips ≤ (max d.depth (max d.width d.height)).log2 + 1)
    ⟨fun ⟨a, b, c, e, f, g, h, i, j, k, l⟩ => ⟨a, b, c, e, f, g, h, i, j, k, l⟩,
     fun ⟨a, b, c, e, f, g, h, i, j, k, l⟩ => ⟨a, b, c, e, f, g, h, i, j, k, l⟩⟩

/-- A buffer of the device `σ`, with the description `desc`. -/
structure Buffer (σ : Type) (desc : BufferDesc) where
  /-- Only a device creates buffers. -/
  private mk ::
  private handle' : BufferHandle

/-- A texture of the device `σ`, with the description `desc`. -/
structure Texture (σ : Type) (desc : TextureDesc) where
  /-- Only a device creates textures. -/
  private mk ::
  private handle' : TextureHandle

variable {σ : Type}

@[no_expose] def Buffer.handle {d : BufferDesc} (b : Buffer σ d) : BufferHandle := b.handle'
@[no_expose] def Texture.handle {d : TextureDesc} (t : Texture σ d) : TextureHandle := t.handle'

/-- Proves the side conditions of commands and descriptions. -/
macro "lrhi_auto" : tactic =>
  `(tactic| first
    | with_reducible assumption
    | decide
    | (simp_all; done)
    | (simp_all; omega)
    | fail "LRHI could not prove this requirement. Either it does not hold, or it depends on \
a run-time value: then test it with `if h : ... then`.")

inductive Error where
  | staleHandle (what : String)
  | conflict (what : String)
  | invalid (what : String)
  /-- A read of memory that nothing has written. -/
  | unwritten (what : String)
  deriving Repr, DecidableEq

instance : ToString Error where
  toString
    | .staleHandle s => s!"stale handle: {s}"
    | .conflict s => s!"conflicting access: {s}"
    | .invalid s => s!"invalid: {s}"
    | .unwritten s => s!"unwritten contents: {s}, but nothing has written it"

/-- Direct3D 12 has the strictest rules for texture data in buffers. They apply everywhere,
so that code which works on one backend works on all of them. -/
def rowPitchAlignment : Nat := 256
def textureOffsetAlignment : Nat := 512

def alignUp (n a : Nat) : Nat := (n + a - 1) / a * a

def TextureDesc.mipWidth (d : TextureDesc) (mip : Nat) : Nat := max 1 (d.width >>> mip)
def TextureDesc.mipHeight (d : TextureDesc) (mip : Nat) : Nat := max 1 (d.height >>> mip)

/-- Bytes from one row of a mip level to the next, in a buffer. -/
def TextureDesc.rowPitch (d : TextureDesc) (mip : Nat) : Nat :=
  alignUp (d.format.blocks (d.mipWidth mip) * d.format.bytesPerBlock) rowPitchAlignment

/-- Bytes that a mip level takes up in a buffer. -/
def TextureDesc.mipDepth (d : TextureDesc) (mip : Nat) : Nat := max 1 (d.depth >>> mip)

def TextureDesc.copySize (d : TextureDesc) (mip : Nat) : Nat := d.rowPitch mip * d.format.blocks (d.mipHeight mip) * d.mipDepth mip

/-- A buffer range. -/
structure BufferDesc.InBounds (d : BufferDesc) (offset size : Nat) : Prop where
  fits : offset + size ≤ d.size

instance (d : BufferDesc) (offset size : Nat) : Decidable (d.InBounds offset size) :=
  decidable_of_iff (offset + size ≤ d.size) ⟨.mk, (·.fits)⟩

/-- A mip level of one layer, placed in a buffer. -/
structure TexturePlacement (b : BufferDesc) (t : TextureDesc) (offset mip layer : Nat) : Prop where
  mip_lt : mip < t.mips
  layer_lt : layer < t.layers
  single : t.samples = 1
  aligned : offset % textureOffsetAlignment = 0
  fits : offset + t.copySize mip ≤ b.size

instance (b : BufferDesc) (t : TextureDesc) (offset mip layer : Nat) :
    Decidable (TexturePlacement b t offset mip layer) :=
  decidable_of_iff (mip < t.mips ∧ layer < t.layers ∧ t.samples = 1 ∧ offset % textureOffsetAlignment = 0 ∧
      offset + t.copySize mip ≤ b.size)
    ⟨fun ⟨a, b, c, d, e⟩ => ⟨a, b, c, d, e⟩, fun ⟨a, b, c, d, e⟩ => ⟨a, b, c, d, e⟩⟩

/-- The description allows a use. -/
abbrev BufferDesc.Allows (d : BufferDesc) (u : UseSet) : Prop := UseSet.subset u d.usage = true

/-- The native objects behind a live buffer. -/
structure BufferInfo where
  desc : BufferDesc
  valid : desc.Valid
  native : NativeRef
  /-- Initialized spans of an upload index buffer. Upload memory cannot be GPU-written.
  Keep the original immutable bytes to check the actual index values before a draw. -/
  indexUploads : List (Nat × ByteArray) := []

/-- Merge touching uploads. A partial rewrite replaces only the bytes it covers. -/
def BufferInfo.writeIndices (b : BufferInfo) (offset : Nat) (data : ByteArray) : BufferInfo := Id.run do
  if offset == 0 && data.size == b.desc.size then return { b with indexUploads := [(0, data)] }
  let stop := offset + data.size
  let mut start := offset
  let mut bytes := data
  let mut rest := []
  for (pos, old) in b.indexUploads do
    if pos > stop || pos + old.size < offset then
      rest := (pos, old) :: rest
    else
      if pos < offset then
        start := pos
        bytes := old.extract 0 (offset - pos) ++ bytes
      if stop < pos + old.size then
        bytes := bytes ++ old.extract (stop - pos) old.size
  return { b with indexUploads := (start, bytes) :: rest }

/-- A pair of native pixel formats declared for one texture allocation. -/
structure TextureViews where
  alternate : Format
  baseCode : UInt32
  alternateCode : UInt32

/-- The native objects behind a live texture. -/
structure TextureInfo where
  desc : TextureDesc
  valid : desc.Valid
  native : NativeRef
  views : Option TextureViews := none

/-- Sampler records store the native view format in bits 16–31. Zero uses the resource format. -/
def TextureInfo.viewMip (t : TextureInfo) (mip : UInt64) (format : Option Format := none) : UInt64 :=
  match t.views with
  | none => mip
  | some v =>
    let code := if format == some v.alternate then v.alternateCode else v.baseCode
    mip ||| (code.toUInt64 <<< 16)

abbrev BufferTable := HandleTable BufferTag BufferInfo
abbrev TextureTable := HandleTable TextureTag TextureInfo

/-- A range in bounds stays in bounds as `u64`, so no conversion on the way to a native
call can wrap around. -/
theorem BufferDesc.InBounds.toUInt64 {d : BufferDesc} {offset size : Nat}
    (h : d.InBounds offset size) (hv : d.Valid) :
    offset.toUInt64.toNat = offset ∧ size.toUInt64.toNat = size ∧
      offset.toUInt64.toNat + size.toUInt64.toNat ≤ d.size := by
  have h1 := h.fits
  have h2 : d.size < 18446744073709551616 := hv.size_lt
  simp only [Nat.toUInt64, UInt64.toNat_ofNat']
  omega

/-- Look up a buffer. The table entry has the description that the type promises. -/
def Buffer.lookup {d : BufferDesc} (b : Buffer σ d) (t : BufferTable) (what : String) :
    Except Error { i : BufferInfo // i.desc = d } :=
  match t.get? b.handle with
  | some i => if h : i.desc = d then .ok ⟨i, h⟩ else .error (.staleHandle what)
  | none => .error (.staleHandle what)

/-- Look up a texture. The table entry has the description that the type promises. -/
def Texture.lookup {d : TextureDesc} (x : Texture σ d) (t : TextureTable) (what : String) :
    Except Error { i : TextureInfo // i.desc = d } :=
  match t.get? x.handle with
  | some i => if h : i.desc = d then .ok ⟨i, h⟩ else .error (.staleHandle what)
  | none => .error (.staleHandle what)

namespace Internal

/-- Only for `LRHI.Device`. Calling it elsewhere forges a buffer. -/
@[no_expose] def buffer {d : BufferDesc} (h : BufferHandle) : Buffer σ d := ⟨h⟩

/-- Only for `LRHI.Device`. Calling it elsewhere forges a texture. -/
@[no_expose] def texture {d : TextureDesc} (h : TextureHandle) : Texture σ d := ⟨h⟩

end Internal

end LRHI
