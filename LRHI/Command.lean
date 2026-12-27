module

public import LRHI.Core.Contents
public import LRHI.Core.Plan
public import LRHI.Core.Queue
public import LRHI.Core.Merge
public import LRHI.Core.Exact
public import LRHI.Shader

/-!
# Commands

An application submits a list of `Command`s. Each carries the proofs that its types ask for.
`Command.check` looks the resources up and states what the command does to them, which is
what the barrier planner works from. `Step.contents` tells from that what the command reads, for the
check that nothing reads leftover memory.
-/

@[expose] public section

namespace LRHI

variable {σ : Type}

/-- A number of thread groups that every backend can dispatch at once. -/
structure DispatchSize (x y z : Nat) : Prop where
  pos : 0 < x ∧ 0 < y ∧ 0 < z
  le : x ≤ 65535 ∧ y ≤ 65535 ∧ z ≤ 65535

instance (x y z : Nat) : Decidable (DispatchSize x y z) :=
  decidable_of_iff ((0 < x ∧ 0 < y ∧ 0 < z) ∧ (x ≤ 65535 ∧ y ≤ 65535 ∧ z ≤ 65535))
    ⟨fun ⟨a, b⟩ => ⟨a, b⟩, fun ⟨a, b⟩ => ⟨a, b⟩⟩

/-- A number of vertices or instances to draw. -/
structure DrawSize (vertices instances : Nat) : Prop where
  pos : 0 < vertices ∧ 0 < instances
  lt : vertices < 2 ^ 32 ∧ instances < 2 ^ 32

instance (v n : Nat) : Decidable (DrawSize v n) :=
  decidable_of_iff ((0 < v ∧ 0 < n) ∧ (v < 2 ^ 32 ∧ n < 2 ^ 32))
    ⟨fun ⟨a, b⟩ => ⟨a, b⟩, fun ⟨a, b⟩ => ⟨a, b⟩⟩

/-- What a render pass starts with. -/
inductive LoadOp where
  | clear (red green blue alpha : Float)
  /-- Keep what is there. -/
  | load
  /-- The old contents do not matter, because the pass draws over all of them. LRHI believes that of
  any pass that draws something. -/
  | discard

/-- Whether the attachment contents survive the end of the pass. -/
inductive StoreOp where
  | preserve
  | discard
  deriving BEq, DecidableEq, Repr

/-- One mip level of one layer, which a pass over `width * height` pixels can draw to. -/
structure Renderable (t : TextureDesc) (mip layer width height : Nat) : Prop where
  declared : t.renderTarget = true
  mip_lt : mip < t.mips
  layer_lt : layer < t.layers
  width_eq : t.mipWidth mip = width
  height_eq : t.mipHeight mip = height

instance (t : TextureDesc) (m l w h : Nat) : Decidable (Renderable t m l w h) :=
  decidable_of_iff (t.renderTarget = true ∧ m < t.mips ∧ l < t.layers ∧ t.mipWidth m = w ∧
      t.mipHeight m = h)
    ⟨fun ⟨a, b, c, d, e⟩ => ⟨a, b, c, d, e⟩, fun ⟨a, b, c, d, e⟩ => ⟨a, b, c, d, e⟩⟩

/-- A color target of a pass over `width * height` pixels. -/
inductive ColorTarget (σ : Type) (width height : Nat) : Format → Type where
  | mk {t : TextureDesc} (texture : Texture σ t) (start : LoadOp) (mip : Nat := 0) (layer : Nat := 0)
      (renderable : Renderable t mip layer width height := by lrhi_auto) (store : StoreOp := .preserve) :
      ColorTarget σ width height t.format
  /-- Select the format declared at texture or swapchain creation. -/
  | view {t : TextureDesc} (texture : Texture σ t) (format : Format) (start : LoadOp)
      (mip : Nat := 0) (layer : Nat := 0)
      (renderable : Renderable t mip layer width height := by lrhi_auto) (store : StoreOp := .preserve) :
      ColorTarget σ width height format

/-- The color targets of a pass. The type lists their formats. -/
inductive ColorTargets (σ : Type) (width height : Nat) : List Format → Type where
  | nil : ColorTargets σ width height []
  | cons {f : Format} {fs : List Format} (target : ColorTarget σ width height f)
      (rest : ColorTargets σ width height fs) : ColorTargets σ width height (f :: fs)

syntax "colors![" term,* "]" : term

macro_rules
  | `(colors![]) => `(ColorTargets.nil)
  | `(colors![$x]) => `(ColorTargets.cons $x ColorTargets.nil)
  | `(colors![$x, $xs,*]) => `(ColorTargets.cons $x colors![$xs,*])

inductive IndexFormat where
  | uint16 | uint32
  deriving DecidableEq, Repr

def IndexFormat.bytes : IndexFormat → Nat
  | .uint16 => 2
  | .uint32 => 4

/-- A single GPU-generated record of the required byte length. -/
inductive IndirectArgs (σ : Type) (bytes : Nat) where
  | mk {b : BufferDesc} (buffer : Buffer σ b) (offset : Nat := 0)
      (usage : b.Allows Use.indirect := by lrhi_auto)
      (aligned : offset % 4 = 0 := by lrhi_auto)
      (bounds : b.InBounds offset bytes := by lrhi_auto)

inductive IndexBuffer (σ : Type) (count : Nat) where
  | mk {b : BufferDesc} (buffer : Buffer σ b) (format : IndexFormat) (offset : Nat := 0)
      (usage : b.Allows Use.indexBuffer := by lrhi_auto)
      (aligned : offset % format.bytes = 0 := by lrhi_auto)
      (bounds : b.InBounds offset (count * format.bytes) := by lrhi_auto)

/-- A byte range bound to a fixed-function vertex or instance stream. -/
inductive VertexBuffer (σ : Type) where
  | mk {b : BufferDesc} (buffer : Buffer σ b) (offset : Nat := 0) (size : Option Nat := none)
      (usage : b.Allows Use.vertexBuffer := by lrhi_auto)

/-- Inclusive raw index bounds before applying baseVertex. Required for GPU-produced
indices when a per-vertex stream is bound. Upload indices are checked directly. -/
structure IndexRange where
  min : Nat
  max : Nat
  deriving Repr, DecidableEq

/-- Exclusive upper bounds on the final vertex and instance indices in an
indirect command, including offsets. The GPU producer must respect these. -/
structure VertexBounds where
  vertices : Nat
  instances : Nat
  deriving Repr, DecidableEq

/-- What can happen inside a render pass with targets of these formats. It is a type apart from
`Command`, so a draw outside a pass or a copy inside one does not type-check. -/
inductive Draw (σ : Type) (formats : List Format) where
  /-- Draw with optional fixed-function streams in pipeline layout order. -/
  | draw {i : GraphicsInterface} (pipeline : GraphicsPipeline σ i formats) (args : Args σ i.bindings)
      (vertices : Nat) (instances : Nat := 1)
      (size : DrawSize vertices instances := by lrhi_auto) (views : List Viewport := [])
      (vertexBuffers : List (VertexBuffer σ) := [])
      (firstVertex : Nat := 0) (firstInstance : Nat := 0)

  | shadingRate (inner : Draw σ formats) (rate : ShadingRate)
  | rateImage {t : TextureDesc} (inner : Draw σ formats) (image : Texture σ t)
  | depthState (draw : Draw σ formats) (reference : UInt8 := 0)
      (bias slope : Float32 := 0)
  | drawIndexed {i : GraphicsInterface} (pipeline : GraphicsPipeline σ i formats) (args : Args σ i.bindings)
      (count : Nat) (indices : IndexBuffer σ count) (instances : Nat := 1)
      (size : DrawSize count instances := by lrhi_auto) (views : List Viewport := [])
      (baseVertex : Int := 0) (firstInstance : Nat := 0)
      (vertexBuffers : List (VertexBuffer σ) := []) (indexRange : Option IndexRange := none)
  | drawIndirect {i : GraphicsInterface} (pipeline : GraphicsPipeline σ i formats) (args : Args σ i.bindings)
      (record : IndirectArgs σ 16) (views : List Viewport := [])
      (vertexBuffers : List (VertexBuffer σ) := []) (bounds : Option VertexBounds := none)
  | drawIndexedIndirect {i : GraphicsInterface} (pipeline : GraphicsPipeline σ i formats)
      (args : Args σ i.bindings) (indices : IndexBuffer σ 1) (record : IndirectArgs σ 20)
      (views : List Viewport := [])
      (vertexBuffers : List (VertexBuffer σ) := []) (bounds : Option VertexBounds := none)

structure VertexStream (σ : Type) where
  layout : VertexLayout
  desc : BufferDesc
  buffer : Buffer σ desc
  offset : Nat := 0

private def streamArgs {σ : Type} (vertices instances : Nat) :
    (bindings : List Binding) → List (VertexStream σ) → Except String (Args σ bindings)
  | [], [] => pure .nil
  | b :: bs, s :: ss => do
    let count := if s.layout.perInstance then instances else vertices
    let bytes := count * b.minSize
    unless b.name == s.layout.name && b.minSize == s.layout.stride &&
        s.offset % 256 == 0 && s.offset + bytes <= s.desc.size do
      throw s!"invalid vertex stream range for {b.name}"
    if hk : b.kind = .readStorage then
      if ha : b.Accepts s.desc then
        return .range s.buffer s.offset bytes (← streamArgs vertices instances bs ss) hk ha
    throw s!"invalid vertex buffer usage for {b.name}"
  | _, _ => throw "vertex binding count mismatch"

/-- Structured streams for shaders that read only vertex and instance buffers. -/
@[no_expose] def Draw.streams {σ : Type} {fs : List Format} {i : GraphicsInterface}
    (pipeline : GraphicsPipeline σ i fs) (inputs : List (VertexStream σ)) (vertices instances : Nat)
    (views : List Viewport := []) : Except String (Draw σ fs) := do
  unless inputs.map (·.layout) == i.streams do throw "vertex layout mismatch"
  if h : DrawSize vertices instances then
    return .draw pipeline (← streamArgs vertices instances i.bindings inputs) vertices instances h views
  throw "invalid vertex or instance count"

/-- What hazards are tracked on: a whole buffer, or one subresource of a texture. -/
inductive CellKey where
  | buffer (h : BufferHandle)
  | texture (h : TextureHandle) (mip layer : Nat)
  deriving Repr, DecidableEq, Hashable

instance : Subresources CellKey TextureHandle where
  split
    | .buffer _ => none
    | .texture h mip layer => some (h, mip, layer)
  cell := .texture
  split_eq_some := by rintro (_ | _) _ _ _ <;> simp [eq_comm]

def TextureOrigin.fits (o : TextureOrigin) (t : TextureDesc) (w h : Nat) : Bool :=
  t.samples == 1 && o.mip < t.mips && o.layer < t.layers && 0 < w && 0 < h &&
    o.x + w ≤ t.mipWidth o.mip && o.y + h ≤ t.mipHeight o.mip &&
    o.x % t.format.blockExtent == 0 && o.y % t.format.blockExtent == 0 &&
    (w % t.format.blockExtent == 0 || o.x + w == t.mipWidth o.mip) &&
    (h % t.format.blockExtent == 0 || o.y + h == t.mipHeight o.mip)

/-- A 2D buffer upload. Offset and row pitch are in bytes, extent and origin in texels. -/
structure TextureUpload where
  origin : TextureOrigin := {}
  width : Nat
  height : Nat
  offset : Nat := 0
  rowPitch : Nat
  deriving Repr, DecidableEq

def TextureUpload.valid (u : TextureUpload) (b : BufferDesc) (t : TextureDesc) : Bool :=
  t.depth == 1 && !t.format.isDepth && u.origin.fits t u.width u.height &&
  u.offset % textureOffsetAlignment == 0 && u.rowPitch % rowPitchAlignment == 0 &&
  u.rowPitch < 2 ^ 31 && t.format.blocks u.width * t.format.bytesPerBlock ≤ u.rowPitch &&
  u.offset + u.rowPitch * t.format.blocks u.height ≤ b.size

def TextureUpload.whole (u : TextureUpload) (t : TextureDesc) : Bool :=
  u.width == t.mipWidth u.origin.mip && u.height == t.mipHeight u.origin.mip

inductive DepthLoad where
  | clear (value : Float)
  | clearStencil (value : Float) (stencil : UInt8)
  | load

inductive DepthTarget (σ : Type) (width height : Nat) where
  | mk {t : TextureDesc} (texture : Texture σ t) (start : DepthLoad)
      (store : StoreOp := .preserve)
      (valid : t.format.isDepth = true ∧ t.width = width ∧ t.height = height := by lrhi_auto)

/-- One command for the device `σ`. The proofs are erased when the program is compiled. -/
inductive Command (σ : Type) (queue : Queue := .graphics) where
  /-- Optional GPU intervals can nest, and must balance in one submission. -/
  | beginInterval (name : String)
  | endInterval
  | beginDebugGroup (name : String)
  | endDebugGroup
  | debugMarker (name : String)
  /-- Repeat a 32-bit word over a word-aligned buffer range. -/
  | fillBuffer {d : BufferDesc} (dst : Buffer σ d) (value : UInt32)
      (offset : Nat := 0) (size : Nat := d.size - offset)
      (bounds : d.InBounds offset size := by lrhi_auto)
      (aligned : 0 < size ∧ offset % 4 = 0 ∧ size % 4 = 0 := by lrhi_auto)
      (usage : d.Allows Use.copyDst := by lrhi_auto)
  /-- Average the samples of a color attachment into a single-sample image. -/
  | resolveTexture {s d : TextureDesc} (src : Texture σ s) (dst : Texture σ d)
      (samples : 1 < s.samples ∧ d.samples = 1 := by lrhi_auto)
      (compatible : s.format = d.format ∧ s.width = d.width ∧ s.height = d.height ∧
        d.renderTarget = true ∧ d.layers = 1 ∧ d.mips = 1 := by lrhi_auto)
  /-- Repeat the low bytes of a raw texel over one mip and layer. -/
  | clearTexture {t : TextureDesc} (dst : Texture σ t) (texel : UInt64)
      (mip : Nat := 0) (layer : Nat := 0)
      (bounds : t.samples = 1 ∧ mip < t.mips ∧ layer < t.layers := by lrhi_auto)
  | copyBuffer {s d : BufferDesc} (src : Buffer σ s) (dst : Buffer σ d)
      (size : Nat) (srcOffset : Nat := 0) (dstOffset : Nat := 0)
      (size_pos : 0 < size := by lrhi_auto)
      (src_bounds : s.InBounds srcOffset size := by lrhi_auto)
      (dst_bounds : d.InBounds dstOffset size := by lrhi_auto)
      (src_usage : s.Allows Use.copySrc := by lrhi_auto)
      (dst_usage : d.Allows Use.copyDst := by lrhi_auto)
  | copyTexture {s d : TextureDesc} (src : Texture σ s) (dst : Texture σ d)
      (width height : Nat) (fromPos : TextureOrigin := {}) (toPos : TextureOrigin := {})
      (same : s.format = d.format := by lrhi_auto)
      (source : fromPos.fits s width height = true := by lrhi_auto)
      (target : toPos.fits d width height = true := by lrhi_auto)
  | copyBufferToTexture {b : BufferDesc} {t : TextureDesc} (src : Buffer σ b) (dst : Texture σ t)
      (offset : Nat := 0) (mip : Nat := 0) (layer : Nat := 0)
      (placement : TexturePlacement b t offset mip layer := by lrhi_auto)
      (usage : b.Allows Use.copySrc := by lrhi_auto)
  | copyBufferToTextureRegion {b : BufferDesc} {t : TextureDesc} (src : Buffer σ b) (dst : Texture σ t)
      (upload : TextureUpload) (placement : upload.valid b t = true := by lrhi_auto)
      (usage : b.Allows Use.copySrc := by lrhi_auto)
  | copyTextureToBuffer {t : TextureDesc} {b : BufferDesc} (src : Texture σ t) (dst : Buffer σ b)
      (offset : Nat := 0) (mip : Nat := 0) (layer : Nat := 0)
      (placement : TexturePlacement b t offset mip layer := by lrhi_auto)
      (usage : b.Allows Use.copyDst := by lrhi_auto)
  /-- Run a compute shader on `x * y * z` groups of threads. -/
  | dispatch {i : ShaderInterface} (pipeline : ComputePipeline σ i) (args : Args σ i.bindings)
      (x : Nat) (y : Nat := 1) (z : Nat := 1)
      (groups : DispatchSize x y z := by lrhi_auto)
      (computes : queue ≠ .copy := by lrhi_auto)
  | dispatchIndirect {i : ShaderInterface} (pipeline : ComputePipeline σ i) (args : Args σ i.bindings)
      (record : IndirectArgs σ 12) (computes : queue ≠ .copy := by lrhi_auto)
  /-- A render pass over `width * height` pixels. Up is positive y on every backend. -/
  | render {formats : List Format} (width height : Nat)
      (targets : ColorTargets σ width height formats) (draws : List (Draw σ formats))
      (some_target : 0 < formats.length ∧ formats.length ≤ maxColorTargets := by lrhi_auto)
      (depth : Option (DepthTarget σ width height) := none)
      (renders : queue = .graphics := by lrhi_auto)
  /-- A pass with only a depth or depth/stencil attachment. -/
  | renderDepth (width height : Nat) (depth : DepthTarget σ width height) (draws : List (Draw σ []))
      (renders : queue = .graphics := by lrhi_auto)
  /-- Make GPU writes to a readback buffer visible to the CPU. -/
  | hostRead {d : BufferDesc} (b : Buffer σ d)
      (memory : d.memory = .readback := by lrhi_auto)
      (usage : d.Allows Use.hostRead := by lrhi_auto)

/-- A `ColorTarget` with its texture looked up. -/
structure CheckedTarget where
  key : CellKey
  texture : TextureInfo
  format : Format
  mip : Nat
  layer : Nat
  start : LoadOp
  store : StoreOp

/-- A `Draw` with its resources looked up. -/
structure CheckedDraw where
  pipeline : NativeRef
  buffers : List NativeRef
  vertices : Nat
  instances : Nat
  views : List Viewport
  sources : DrawBuffers
  samples : Nat
  blend : BlendMode
  hasDepth : Bool
  hasStencil : Bool

/-- A command with its resources looked up. The proofs come along. -/
inductive Checked where
  | passBoundary (name : Option String)
  | debugLabel (kind : UInt32) (name : String)
  | resolveTexture (key : CellKey) (src dst : TextureInfo)
  | copyTexture (region : ImageCopy) (whole : Bool)
  | fillBuffer (dst : BufferInfo) (value : UInt32) (offset size : Nat)
  | clearTexture (dst : TextureInfo) (texel : UInt64) (mip layer : Nat)
  | copyBuffer (src dst : BufferInfo) (size srcOffset dstOffset : Nat)
      (src_bounds : src.desc.InBounds srcOffset size)
      (dst_bounds : dst.desc.InBounds dstOffset size)
  | copyBufferToTexture (src : BufferInfo) (dst : TextureInfo) (offset mip layer : Nat)
      (placement : TexturePlacement src.desc dst.desc offset mip layer)
  | copyBufferToTextureRegion (src : BufferInfo) (dst : TextureInfo) (upload : TextureUpload)
      (placement : upload.valid src.desc dst.desc = true)
  | copyTextureToBuffer (src : TextureInfo) (dst : BufferInfo) (offset mip layer : Nat)
      (placement : TexturePlacement dst.desc src.desc offset mip layer)
  | render (width height : Nat) (targets : List CheckedTarget) (draws : List CheckedDraw)
  | dispatch (pipeline : NativeRef) (threads : Nat × Nat × Nat) (buffers : List NativeRef) (x y z : Nat)
      (groups : DispatchSize x y z)
  | dispatchIndirect (pipeline : NativeRef) (threads : Nat × Nat × Nat) (buffers : List NativeRef)
      (arguments : NativeRef) (offset : UInt64)
  /-- Nothing to record: only the barrier before it matters. -/
  | sync

/-- Add an access, and join it to an earlier one of the same cell if both only read in one layout. Fail
otherwise. -/
def addAccess (m : Std.HashMap CellKey Access) (k : CellKey) (a : Access) :
    Except Error (Std.HashMap CellKey Access) :=
  match m[k]? with
  | none => .ok (m.insert k a)
  | some b =>
    if b.layout = a.layout ∧ b.uses.writes = false ∧ a.uses.writes = false then
      .ok (m.insert k { a with uses := b.uses ||| a.uses })
    else .error (.conflict "a command writes a resource that it also uses in another way")

/-- Join the accesses of a step, or fail if it writes a cell that it also uses in another way. -/
def joinAccesses (m : Std.HashMap CellKey Access) :
    List (CellKey × Access) → Except Error (Std.HashMap CellKey Access)
  | [] => .ok m
  | (k, a) :: rest =>
    match addAccess m k a with
    | .ok m => joinAccesses m rest
    | .error e => .error e

/-- Build a step from everything that a command does. A texture can have thousands of subresources, so
they are looked up by hash. -/
def Step.make (payload : Checked) (accesses : List (CellKey × Access)) :
    Except Error (Step CellKey Checked) :=
  match joinAccesses {} accesses with
  | .ok m => .ok ⟨payload, m.toList, List.pairwise_map.2 <|
      m.distinct_keys_toList.imp fun h => by simpa using h⟩
  | .error e => .error e

/-- An access that does all of another one, and writes only if that one does. -/
def Access.Covers (b a : Access) : Prop :=
  b.layout = a.layout ∧ UseSet.subset a.uses b.uses = true ∧ b.uses.writes = a.uses.writes

theorem Access.Covers.refl (a : Access) : a.Covers a := ⟨rfl, UseSet.subset_refl _, rfl⟩

private theorem addAccess_covers {m m' : Std.HashMap CellKey Access} {k : CellKey} {a : Access}
    (h : addAccess m k a = .ok m') :
    (∃ b, m'[k]? = some b ∧ Access.Covers b a) ∧
      ∀ (j : CellKey) (c : Access), m[j]? = some c → ∃ b, m'[j]? = some b ∧ Access.Covers b c := by
  unfold addAccess at h
  split at h
  · rename_i hn
    cases h
    refine ⟨⟨a, Std.HashMap.getElem?_insert_self, .refl a⟩, fun j c hc => ?_⟩
    have : k ≠ j := by rintro rfl; rw [hn] at hc; cases hc
    exact ⟨c, by simp [Std.HashMap.getElem?_insert, this, hc], .refl c⟩
  · rename_i b hb
    split at h
    · rename_i hj
      cases h
      have hw : (b.uses ||| a.uses).writes = false := by simp [UseSet.writes_or, hj.2.1, hj.2.2]
      refine ⟨⟨_, Std.HashMap.getElem?_insert_self, rfl, UseSet.subset_or_right ..,
        by simp [hw, hj.2.2]⟩, fun j c hc => ?_⟩
      by_cases hk : k = j
      · subst hk
        obtain rfl : b = c := Option.some.inj (hb.symm.trans hc)
        exact ⟨_, Std.HashMap.getElem?_insert_self, hj.1.symm, UseSet.subset_or_left ..,
          by simp [hw, hj.2.1]⟩
      · exact ⟨c, by simp [Std.HashMap.getElem?_insert, hk, hc], .refl c⟩
    · cases h

private theorem Access.Covers.trans {a b c : Access} (h1 : c.Covers b) (h2 : b.Covers a) : c.Covers a :=
  ⟨h1.1.trans h2.1, UseSet.subset_trans h2.2.1 h1.2.1, h1.2.2.trans h2.2.2⟩

private theorem joinAccesses_covers {as : List (CellKey × Access)} {m m' : Std.HashMap CellKey Access}
    (h : joinAccesses m as = .ok m') :
    (∀ (k : CellKey) (a : Access), (k, a) ∈ as → ∃ b, m'[k]? = some b ∧ Access.Covers b a) ∧
      ∀ (k : CellKey) (a : Access), m[k]? = some a → ∃ b, m'[k]? = some b ∧ Access.Covers b a := by
  induction as generalizing m with
  | nil =>
    cases h
    exact ⟨by simp, fun k a h => ⟨a, h, .refl a⟩⟩
  | cons x rest ih =>
    obtain ⟨k, a⟩ := x
    simp only [joinAccesses] at h
    split at h
    · rename_i m1 h1
      have ⟨hnew, hold⟩ := addAccess_covers h1
      have ⟨hin, hkeep⟩ := ih h
      refine ⟨fun j c hj => ?_, fun j c hc => ?_⟩
      · rcases List.mem_cons.1 hj with hj | hj
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hj
          have ⟨b, hb, hc⟩ := hnew
          have ⟨b', hb', hc'⟩ := hkeep _ _ hb
          exact ⟨b', hb', hc'.trans hc⟩
        · exact hin _ _ hj
      · have ⟨b, hb, hc⟩ := hold _ _ hc
        have ⟨b', hb', hc'⟩ := hkeep _ _ hb
        exact ⟨b', hb', hc'.trans hc⟩
    · cases h

/-- **No access is lost.** Whatever a command does to a cell, its step does to that cell. -/
theorem Step.make_covers {p : Checked} {as : List (CellKey × Access)} {s : Step CellKey Checked}
    (h : Step.make p as = .ok s) {k : CellKey} {a : Access} (ha : (k, a) ∈ as) :
    ∃ b, (k, b) ∈ s.accesses ∧ Access.Covers b a := by
  unfold Step.make at h
  split at h
  · rename_i m hm
    cases h
    have ⟨b, hb, hc⟩ := (joinAccesses_covers hm).1 k a ha
    exact ⟨b, Std.HashMap.mem_toList_iff_getElem?_eq_some.2 hb, hc⟩
  · cases h

/-- Two accesses of one cell that one step can do: both only read, in the same layout. -/
def Access.Shares (a b : Access) : Prop :=
  a.uses.writes = false ∧ b.uses.writes = false ∧ a.layout = b.layout

private theorem addAccess_ok {m m' : Std.HashMap CellKey Access} {k : CellKey} {a : Access}
    (h : addAccess m k a = .ok m') : (m[k]? = none ∧ m' = m.insert k a) ∨
      ∃ b, m[k]? = some b ∧ b.Shares a ∧ m' = m.insert k { a with uses := b.uses ||| a.uses } := by
  unfold addAccess at h
  split at h
  · cases h; exact .inl ⟨by assumption, rfl⟩
  · rename_i b hb
    split at h
    · rename_i hj; cases h; exact .inr ⟨b, hb, ⟨hj.2.1, hj.2.2, hj.1⟩, rfl⟩
    · cases h

private theorem joinAccesses_ok {as : List (CellKey × Access)} {m : Std.HashMap CellKey Access} :
    (∃ m', joinAccesses m as = .ok m') ↔
      (∀ x ∈ as, ∀ b, m[x.1]? = some b → b.Shares x.2) ∧
        as.Pairwise fun x y => x.1 = y.1 → x.2.Shares y.2 := by
  induction as generalizing m with
  | nil => simp [joinAccesses]
  | cons x rest ih =>
    obtain ⟨k, a⟩ := x
    simp only [joinAccesses, List.forall_mem_cons, List.pairwise_cons]
    cases h : addAccess m k a with
    | error e =>
      refine ⟨fun ⟨_, h⟩ => (by cases h), fun ⟨⟨h1, _⟩, _⟩ => ?_⟩
      unfold addAccess at h
      split at h
      · cases h
      · rename_i b hb
        have ⟨w1, w2, w3⟩ := h1 b hb
        simp [w1, w2, w3] at h
    | ok m1 =>
      simp only [ih]
      rcases addAccess_ok h with ⟨hn, rfl⟩ | ⟨b, hb, ⟨w1, w2, w3⟩, rfl⟩
      all_goals simp only [Std.HashMap.getElem?_insert, beq_iff_eq]
      · refine ⟨fun ⟨h1, h2⟩ => ⟨⟨by simp [hn], fun y hy b hb => h1 y hy b ?_⟩,
          fun y hy he => h1 y hy a (by simp [he]), h2⟩, fun ⟨⟨_, h1⟩, h2, h3⟩ => ⟨fun y hy b hb => ?_, h3⟩⟩
        · split
          · rename_i he; rw [← he, hn] at hb; cases hb
          · exact hb
        · split at hb
          · rename_i he; cases hb; exact h2 y hy he
          · exact h1 y hy b hb
      · have hw : (b.uses ||| a.uses).writes = false := by simp [UseSet.writes_or, w1, w2]
        refine ⟨fun ⟨h1, h2⟩ => ⟨⟨fun c hc => ?_, fun y hy c hc => ?_⟩, fun y hy he => ?_, h2⟩,
          fun ⟨⟨_, h1⟩, h2, h3⟩ => ⟨fun y hy c hc => ?_, h3⟩⟩
        · obtain rfl : b = c := Option.some.inj (hb.symm.trans hc)
          exact ⟨w1, w2, w3⟩
        · by_cases he : k = y.1
          · obtain rfl : b = c := Option.some.inj (hb.symm.trans (he ▸ hc))
            have h := h1 y hy _ (ite_eq_left he)
            exact ⟨w1, h.2.1, w3.trans h.2.2⟩
          · exact h1 y hy c (by rw [ite_eq_right he]; exact hc)
        · have h := h1 y hy _ (ite_eq_left he)
          exact ⟨w2, h.2⟩
        · split at hc
          · rename_i he; cases hc; exact ⟨hw, (h2 y hy he).2⟩
          · exact h1 y hy c hc

/-- **A command does one thing to a cell.** If two of its accesses name the same cell, both only read, in the
same layout. -/
theorem Step.make_exclusive {p : Checked} {as : List (CellKey × Access)} {s : Step CellKey Checked}
    (h : Step.make p as = .ok s) : as.Pairwise fun x y => x.1 = y.1 → x.2.Shares y.2 := by
  unfold Step.make at h
  split at h
  · rename_i m hm; exact (joinAccesses_ok.1 ⟨m, hm⟩).2
  · cases h

/-- `Step.make` refuses nothing else. -/
theorem Step.make_accepts {as : List (CellKey × Access)} (p : Checked)
    (h : as.Pairwise fun x y => x.1 = y.1 → x.2.Shares y.2) : ∃ s, Step.make p as = .ok s := by
  obtain ⟨m, hm⟩ := (joinAccesses_ok (m := {})).2 ⟨by simp, h⟩
  unfold Step.make
  split
  · exact ⟨_, rfl⟩
  · rename_i he; rw [hm] at he; cases he

private theorem joinAccesses_writes {as : List (CellKey × Access)} {m m' : Std.HashMap CellKey Access}
    {k : CellKey} {a : Access} (h : joinAccesses m as = .ok m') (hw : a.uses.writes = true)
    (ha : (k, a) ∈ as ∨ m[k]? = some a) : m'[k]? = some a := by
  induction as generalizing m with
  | nil => cases h; simpa using ha
  | cons x rest ih =>
    obtain ⟨j, b⟩ := x
    simp only [joinAccesses] at h
    split at h
    · rename_i m1 h1
      refine ih h ?_
      rcases ha with ha | ha
      · rcases List.mem_cons.1 ha with ha | ha
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj ha
          rcases addAccess_ok h1 with ⟨_, rfl⟩ | ⟨c, _, hs, _⟩
          · exact .inr Std.HashMap.getElem?_insert_self
          · rw [hs.2.1] at hw; cases hw
        · exact .inl ha
      · have hj : j ≠ k := by
          rintro rfl
          rcases addAccess_ok h1 with ⟨hn, _⟩ | ⟨c, hc, hs, _⟩
          · rw [ha] at hn; cases hn
          · obtain rfl : a = c := Option.some.inj (ha.symm.trans hc)
            rw [hs.1] at hw; cases hw
        rcases addAccess_ok h1 with ⟨_, rfl⟩ | ⟨_, _, _, rfl⟩ <;>
          exact .inr (by simp [Std.HashMap.getElem?_insert, hj, ha])
    · cases h

/-- A write is never joined to anything, so the step has it as it was. -/
theorem Step.make_writes {p : Checked} {as : List (CellKey × Access)} {s : Step CellKey Checked}
    (h : Step.make p as = .ok s) {k : CellKey} {a : Access} (ha : (k, a) ∈ as)
    (hw : a.uses.writes = true) : (k, a) ∈ s.accesses := by
  unfold Step.make at h
  split at h
  · rename_i m hm
    cases h
    exact Std.HashMap.mem_toList_iff_getElem?_eq_some.2 (joinAccesses_writes hm hw (.inl ha))
  · cases h


private def bufferAccess {d : BufferDesc} (b : Buffer σ d) (uses : UseSet) : CellKey × Access :=
  (.buffer b.handle, ⟨uses, .linear⟩)

/-- Each native argument is three words (resource, mip, layer). Buffer ranges use
the last two words for byte offset and length. Zero length denotes the whole buffer. -/
@[no_expose] def Args.check (t : BufferTable) (ts : TextureTable) :
    {bs : List Binding} → Args σ bs → Except Error (List NativeRef × List (CellKey × Access))
  | _, .nil => .ok ([], [])
  | _ :: _, .push words rest _ _ => do
    let (infos, accesses) ← rest.check t ts
    -- A single inline block follows the fixed-size resource records.
    return (0 :: 0 :: 0 :: (infos ++ words.map UInt32.toUInt64), accesses)
  | _ :: _, .sampler desc rest _ => do
    unless desc.valid do throw (.invalid "anisotropy must be 1–16 and needs linear filters above 1")
    let (infos, accesses) ← rest.check t ts
    return (desc.code :: 0 :: 0 :: infos, accesses)
  | b :: _, .view texture region rest => do
    let ⟨info, _⟩ ← texture.lookup ts s!"texture view `{b.name}`"
    unless region.valid info.desc b (info.views.map (·.alternate)) do throw (.invalid "incompatible texture view or subresource range")
    let (infos, accesses) ← rest.check t ts
    let reads := (List.range region.layers).flatMap fun l =>
      (List.range region.levels).map fun m =>
        (CellKey.texture texture.handle (region.mip + m) (region.layer + l), Access.mk b.use .shaderReadOnly)
    return (info.native :: info.viewMip region.packedMip region.format :: (region.layer.toUInt64 ||| (region.levels.toUInt64 <<< 32)) :: infos,
      reads ++ accesses)
  | b :: _, .allMips texture rest layer _ => do
    let ⟨info, _⟩ ← texture.lookup ts s!"mip chain `{b.name}`"
    let (infos, accesses) ← rest.check t ts
    let reads := (List.range info.desc.mips).map fun mip =>
      (CellKey.texture texture.handle mip layer, Access.mk b.use .shaderReadOnly)
    return (info.native :: info.viewMip 0 :: (layer.toUInt64 ||| (info.desc.mips.toUInt64 <<< 32)) :: infos,
      reads ++ accesses)
  | b :: _, .image texture rest mip layer _ => do
    let ⟨info, _⟩ ← texture.lookup ts s!"texture argument `{b.name}`"
    let (infos, accesses) ← rest.check t ts
    let layout := if b.kind == .storageImage then Layout.general else .shaderReadOnly
    return (info.native :: info.viewMip mip.toUInt64 :: layer.toUInt64 :: infos,
      (.texture texture.handle mip layer, ⟨b.use, layout⟩) :: accesses)
  | b :: _, .range buffer offset size rest _ _ => do
    let ⟨info, _⟩ ← buffer.lookup t s!"storage range `{b.name}`"
    unless size > 0 && offset + size ≤ info.desc.size do
      throw (.invalid s!"storage range outside buffer for `{b.name}`")
    unless offset % 4 == 0 && size % b.minSize == 0 do
      throw (.invalid s!"storage range alignment or stride for `{b.name}`")
    let (infos, accesses) ← rest.check t ts
    return (info.native :: offset.toUInt64 :: size.toUInt64 :: infos, bufferAccess buffer b.use :: accesses)
  | b :: _, .cons buffer _ rest => do
    let ⟨info, _⟩ ← buffer.lookup t s!"argument `{b.name}` of a shader"
    let (infos, accesses) ← rest.check t ts
    return (info.native :: 0 :: 0 :: infos, bufferAccess buffer b.use :: accesses)

private def ColorTarget.checked {w h : Nat} (t : TextureTable) :
    {f : Format} → ColorTarget σ w h f → Except Error CheckedTarget
  | _, .mk texture start mip layer _ store => do
    let ⟨info, _⟩ ← texture.lookup t "color target of a render pass"
    return ⟨.texture texture.handle mip layer, info, info.desc.format, mip, layer, start, store⟩
  | _, .view texture format start mip layer _ store => do
    let ⟨info, _⟩ ← texture.lookup t "color view of a render pass"
    unless format == info.desc.format || info.views.any (·.alternate == format) do
      throw (.invalid "undeclared color attachment view format")
    return ⟨.texture texture.handle mip layer, info, format, mip, layer, start, store⟩

/-- Look up the textures of a pass. Drawing may read a target, too, for blending or `load`. -/
@[no_expose] def ColorTargets.check {w h : Nat} (t : TextureTable) : {fs : List Format} →
    ColorTargets σ w h fs → Except Error (List CheckedTarget × List (CellKey × Access))
  | _, .nil => .ok ([], [])
  | _, .cons target rest => do
    let item ← target.checked t
    let (targets, accesses) ← rest.check t
    return (item :: targets, (item.key, ⟨Use.colorAttachment, .colorAttachment⟩) :: accesses)

private def PixelRect.fits (r : PixelRect) (w h : Nat) : Bool :=
  r.width > 0 && r.height > 0 && r.x + r.width ≤ w && r.y + r.height ≤ h

private def IndirectArgs.resolve {bytes : Nat} (bs : BufferTable) :
    IndirectArgs σ bytes → Except Error (NativeRef × UInt64 × (CellKey × Access))
  | .mk b offset _ _ _ => do
    let ⟨info, _⟩ ← b.lookup bs "indirect arguments"
    return (info.native, offset.toUInt64, bufferAccess b Use.indirect)

/-- Inspect exactly the subrange consumed by the draw. Ignore unused prefix and
suffix indices, which can belong to completely different meshes. -/
private def uploadedRange (info : BufferInfo) (format : IndexFormat) (offset count : Nat) :
    Except Error IndexRange := do
  let stop := offset + count * format.bytes
  let some (pos, data) := info.indexUploads.find? (fun (pos, data) => pos ≤ offset && stop ≤ pos + data.size)
    | throw (.unwritten "index buffer range for vertex input")
  let mut lo := 2^32
  let mut hi := 0
  for i in [:count] do
    let start := offset - pos + i * format.bytes
    let mut index := data[start]!.toNat + data[start + 1]!.toNat * 256
    if format == .uint32 then
      index := index + data[start + 2]!.toNat * 65536 + data[start + 3]!.toNat * 16777216
    lo := min lo index
    hi := max hi index
  return ⟨lo, hi⟩

private def indexedVertexCount (info : BufferInfo) (format : IndexFormat) (offset count : Nat)
    (base : Int) (range : Option IndexRange) : Except Error Nat := do
  if let some r := range then
    unless r.min ≤ r.max && r.max < 2 ^ (format.bytes * 8) do
      throw (.invalid "index range does not fit the index format")
  let bounds ← if info.desc.memory == .upload then do
      let actual ← uploadedRange info format offset count
      if let some r := range then
        unless r.min ≤ actual.min && actual.max ≤ r.max do
          throw (.invalid "uploaded indices exceed the declared index range")
      pure actual
    else match range with
      | some r => pure r
      | none => throw (.invalid "GPU index buffer requires indexRange for vertex inputs")
  unless 0 ≤ base + bounds.min && base + bounds.max < 2 ^ 32 do
    throw (.invalid "base vertex moves an index outside the vertex range")
  return (base + bounds.max).toNat + 1

private def checkVertexBuffers (bs : BufferTable) (layouts : List VertexBufferLayout)
    (buffers : List (VertexBuffer σ)) (bounds : VertexBounds) :
    Except Error (List NativeVertexBuffer × List (CellKey × Access)) := do
  unless layouts.length == buffers.length do
    throw (.invalid s!"vertex buffer count mismatch: expected {layouts.length}, got {buffers.length}")
  let mut native := #[]
  let mut accesses := []
  for layout in layouts, src in buffers, i in [:layouts.length] do
    let .mk buffer offset size _ := src
    let ⟨info, _⟩ ← buffer.lookup bs s!"vertex buffer {i}"
    let bytes := size.getD (info.desc.size - offset)
    let count := if layout.rate == .instance then bounds.instances else bounds.vertices
    let needed := (count - 1) * layout.stride + layout.extent
    unless 0 < count && count ≤ 2^32 && offset % 4 == 0 && offset + bytes ≤ info.desc.size &&
        bytes < 2^32 && needed ≤ bytes do
      throw (.invalid s!"invalid vertex buffer range for stream {i}: need {needed} bytes at offset {offset}, have {bytes}")
    native := native.push (NativeVertexBuffer.mk info.native offset.toUInt64 bytes.toUInt64 layout.stride.toUInt64)
    accesses := bufferAccess buffer Use.vertexBuffer :: accesses
  return (native.toList, accesses)

private def checkDraw {fs : List Format} {i : GraphicsInterface} (w h : Nat)
    (bs : BufferTable) (ts : TextureTable) (ps : PipelineTable) (pipeline : GraphicsPipeline σ i fs)
    (args : Args σ i.bindings) (vertices instances : Nat) (views : List Viewport)
    (indices : Option (IndexBuffer σ vertices)) (record : Option (IndirectArgs σ (if indices.isSome then 20 else 16)))
    (vertexBuffers : List (VertexBuffer σ)) (base : Int := 0) (first : Nat := 0)
    (indexRange : Option IndexRange := none) (bounds : Option VertexBounds := none) :
    Except Error (CheckedDraw × List (CellKey × Access)) := do
    let views : List Viewport := if views.isEmpty then [{ rect := { width := w, height := h } }] else views
    if views.length > 16 then throw (.invalid "at most 16 viewports per draw")
    for v in views do
      unless v.rect.fits w h && (v.scissor.getD v.rect).fits w h do
        throw (.invalid "viewport or scissor outside the render area")
      unless 0 ≤ v.minDepth && v.minDepth ≤ v.maxDepth && v.maxDepth ≤ 1 do
        throw (.invalid "viewport depth range must lie in [0, 1]")
    let native ← pipeline.lookup ps "pipeline of a draw"
    let (buffers, accesses) ← args.check bs ts
    let mut sources : DrawBuffers := { baseVertex := base.toInt32, firstInstance := first.toUInt32 }
    let start := if indices.isNone then base.toNat else 0
    let mut limits : VertexBounds := ⟨start + vertices, first + instances⟩
    let mut uses := accesses
    if let some (.mk b format offset _ _ _) := indices then
      let ⟨info, _⟩ ← b.lookup bs "index buffer"
      if record.isNone && pipeline.vertexLayouts.any (·.rate == .vertex) then
        let count ← indexedVertexCount info format offset vertices base indexRange
        limits := { limits with vertices := count }
      sources := { sources with
        indices := info.native, indexOffset := offset.toUInt64,
        indexBytes := format.bytes.toUInt64 }
      uses := bufferAccess b Use.indexBuffer :: uses
    if let some r := record then
      if !pipeline.vertexLayouts.isEmpty then
        let some provided := bounds | throw (.invalid "indirect vertex inputs require explicit bounds")
        limits := provided
      let (ref, offset, access) ← r.resolve bs
      sources := { sources with arguments := ref, argumentOffset := offset }
      uses := access :: uses
    let (streams, reads) ← checkVertexBuffers bs pipeline.vertexLayouts vertexBuffers limits
    return (⟨native, buffers, vertices, instances, views, { sources with vertexBuffers := streams },
      pipeline.samples, pipeline.blend, pipeline.depth.isSome, pipeline.depth.any (·.stencil.isSome)⟩, reads ++ uses)

@[no_expose] def Draw.check {fs : List Format} (w h : Nat) (bs : BufferTable) (ts : TextureTable) (ps : PipelineTable) :
    Draw σ fs → Except Error (CheckedDraw × List (CellKey × Access))
  | .shadingRate inner rate => do
    let (checked, uses) ← Draw.check w h bs ts ps inner
    return ({ checked with sources := { checked.sources with rate } }, uses)
  | .rateImage inner image => do
    let (checked, uses) ← Draw.check w h bs ts ps inner
    let ⟨info, _⟩ ← image.lookup ts "shading rate image"
    let t := info.desc
    unless t.format == .r8Uint && t.mips == 1 && t.layers == 1 && t.depth == 1 &&
        t.samples == 1 && checked.sources.rateImage == 0 do throw (.invalid "invalid shading rate image")
    let sources := { checked.sources with rateImage := info.native, rateSize := some (t.width, t.height) }
    return ({ checked with sources }, (.texture image.handle 0 0, ⟨Use.sampledFS, .shaderReadOnly⟩) :: uses)
  | .depthState inner reference bias slope => do
    let (checked, uses) ← Draw.check w h bs ts ps inner
    unless checked.hasDepth && (reference == 0 || checked.hasStencil) && bias.isFinite && slope.isFinite do
      throw (.invalid "invalid dynamic depth or stencil state")
    let sources := { checked.sources with
      stencilRef := reference.toUInt64
      bias := bias.toBits.toUInt64 ||| (slope.toBits.toUInt64 <<< 32) }
    return ({ checked with sources }, uses)
  | .draw p a v n _ views buffers start first => do
    unless start + v ≤ 2 ^ 32 do throw (.invalid "vertex range exceeds unsigned 32 bits")
    unless first + n ≤ 2 ^ 32 do throw (.invalid "instance range exceeds unsigned 32 bits")
    checkDraw w h bs ts ps p a v n views none none buffers start first
  | .drawIndexed p a v idx n _ views base first buffers range => do
    unless -(2 ^ 31 : Int) ≤ base && base < 2 ^ 31 do
      throw (.invalid "base vertex must fit signed 32 bits")
    unless first + n ≤ 2 ^ 32 do
      throw (.invalid "instance range exceeds unsigned 32 bits")
    -- Index data may be produced by the GPU. Reject offsets for which no index could be valid.
    let .mk _ format _ _ _ _ := idx
    if format == .uint16 && base < -65535 then
      throw (.invalid "base vertex makes every 16-bit index negative")
    checkDraw w h bs ts ps p a v n views (some idx) none buffers base first range
  | .drawIndirect p a r views buffers limits =>
    checkDraw w h bs ts ps p a 1 1 views none (some r) buffers (bounds := limits)
  | .drawIndexedIndirect p a idx r views buffers limits =>
    checkDraw w h bs ts ps p a 1 1 views (some idx) (some r) buffers (bounds := limits)

/-- Look up the resources of a command, and state what it accesses. -/
def LoadOp.isDiscard : LoadOp → Bool
  | .discard => true
  | _ => false

private def checkRender {formats : List Format} (bs : BufferTable) (ts : TextureTable) (ps : PipelineTable)
    (width height : Nat) (targets : ColorTargets σ width height formats) (draws : List (Draw σ formats))
    (depth : Option (DepthTarget σ width height)) : Except Error (Step CellKey Checked) := do
  let (targets, written) ← targets.check ts
  let draws ← draws.mapM (·.check width height bs ts ps)
  if targets.any (·.start.isDiscard) && draws.any (·.1.blend.readsDestination) then
    throw (.invalid "blending requires a cleared or loaded target")
  if let some first := targets.head? then
    let count := first.texture.desc.samples
    if targets.any (·.texture.desc.samples != count) || draws.any (·.1.samples != count) then
      throw (.invalid "render pass sample counts differ")
  if draws.any (·.1.hasDepth != depth.isSome) then throw (.invalid "depth attachment and pipeline differ")
  let mut attachments := targets
  let mut accesses := written ++ draws.flatMap (·.2)
  if let some (.mk texture start store _) := depth then
    let ⟨info, _⟩ ← texture.lookup ts "depth attachment"
    if targets.any (·.texture.desc.samples != info.desc.samples) || draws.any (·.1.samples != info.desc.samples) then throw (.invalid "depth sample count differs")
    let stencil := info.desc.format == .d32FloatS8
    if draws.any (·.1.hasStencil != stencil) then throw (.invalid "stencil attachment and pipeline differ")
    let depthStart ← match start with
      | .clearStencil z ref => do
        unless stencil && 0 ≤ z && z ≤ 1 do throw (.invalid "invalid stencil clear")
        pure (.clear z (Float.ofNat ref.toNat) 0 0)
      | .load => pure LoadOp.load
      | .clear z => do
        unless 0 ≤ z && z ≤ 1 do throw (.invalid "depth clear must lie in [0, 1]")
        pure (.clear z 0 0 0)
    let key := CellKey.texture texture.handle 0 0
    attachments := attachments ++ [⟨key, info, info.desc.format, 0, 0, depthStart, store⟩]
    accesses := (key, ⟨Use.depthWrite, .depthAttachment⟩) :: accesses
  Step.make (.render width height attachments (draws.map (·.1))) accesses

@[no_expose] def Command.check {queue : Queue} (bs : BufferTable) (ts : TextureTable) (ps : PipelineTable) :
    Command σ queue → Except Error (Step CellKey Checked)
  | .beginInterval name => Step.make (.passBoundary (some name)) []
  | .endInterval => Step.make (.passBoundary none) []
  | .beginDebugGroup name => Step.make (.debugLabel 0 name) []
  | .endDebugGroup => Step.make (.debugLabel 1 "") []
  | .debugMarker name => Step.make (.debugLabel 2 name) []
  | .fillBuffer dst value offset size _ _ _ => do
    let ⟨d, _⟩ ← dst.lookup bs "destination of a fill"
    Step.make (.fillBuffer d value offset size) [bufferAccess dst Use.copyDst]
  | .resolveTexture src dst _ _ => do
    let ⟨s, _⟩ ← src.lookup ts "resolve source"
    let ⟨d, _⟩ ← dst.lookup ts "resolve destination"
    let key := CellKey.texture src.handle 0 0
    Step.make (.resolveTexture key s d)
      [(key, ⟨Use.colorAttachment, .colorAttachment⟩),
       (.texture dst.handle 0 0, ⟨Use.colorAttachment, .colorAttachment⟩)]
  | .clearTexture dst texel mip layer _ => do
    let ⟨d, _⟩ ← dst.lookup ts "destination of a clear"
    if d.desc.format.isDepth then throw (.invalid "use a depth attachment for depth formats")
    Step.make (.clearTexture d texel mip layer) [(.texture dst.handle mip layer, ⟨Use.copyDst, .copyDst⟩)]
  | .copyBuffer src dst size srcOffset dstOffset _ hs hd _ _ => do
    let ⟨s, es⟩ ← src.lookup bs "source of a buffer copy"
    let ⟨d, ed⟩ ← dst.lookup bs "destination of a buffer copy"
    Step.make (.copyBuffer s d size srcOffset dstOffset (es ▸ hs) (ed ▸ hd))
      [bufferAccess src Use.copySrc, bufferAccess dst Use.copyDst]
  | .copyTexture src dst width height a b _ _ _ => do
    let ⟨s, _⟩ ← src.lookup ts "source of an image copy"
    if s.desc.format.isDepth then throw (.invalid "use a depth attachment for depth formats")
    let ⟨d, _⟩ ← dst.lookup ts "destination of an image copy"
    if s.desc.depth > 1 || d.desc.depth > 1 then throw (.invalid "volume copies require a buffer")
    let whole := width == d.desc.mipWidth b.mip && height == d.desc.mipHeight b.mip
    Step.make (.copyTexture ⟨s.native, d.native, a, b, width, height⟩ whole)
      [(.texture src.handle a.mip a.layer, ⟨Use.copySrc, .copySrc⟩),
       (.texture dst.handle b.mip b.layer, ⟨Use.copyDst, .copyDst⟩)]
  | .copyBufferToTexture src dst offset mip layer hp _ => do
    let ⟨s, es⟩ ← src.lookup bs "source of a texture copy"
    let ⟨d, ed⟩ ← dst.lookup ts "destination of a texture copy"
    if d.desc.format.isDepth then throw (.invalid "use a depth attachment for depth formats")
    Step.make (.copyBufferToTexture s d offset mip layer (es ▸ ed ▸ hp))
      [bufferAccess src Use.copySrc, (.texture dst.handle mip layer, ⟨Use.copyDst, .copyDst⟩)]
  | .copyBufferToTextureRegion src dst u hp _ => do
    let ⟨s, es⟩ ← src.lookup bs "source of a texture upload"
    let ⟨d, ed⟩ ← dst.lookup ts "destination of a texture upload"
    Step.make (.copyBufferToTextureRegion s d u (es ▸ ed ▸ hp))
      [bufferAccess src Use.copySrc, (.texture dst.handle u.origin.mip u.origin.layer, ⟨Use.copyDst, .copyDst⟩)]
  | .copyTextureToBuffer src dst offset mip layer hp _ => do
    let ⟨s, es⟩ ← src.lookup ts "source of a texture copy"
    if s.desc.format.isDepth then throw (.invalid "use a depth attachment for depth formats")
    let ⟨d, ed⟩ ← dst.lookup bs "destination of a texture copy"
    Step.make (.copyTextureToBuffer s d offset mip layer (es ▸ ed ▸ hp))
      [(.texture src.handle mip layer, ⟨Use.copySrc, .copySrc⟩), bufferAccess dst Use.copyDst]
  | .render width height targets draws _ depth _ => checkRender bs ts ps width height targets draws depth
  | .renderDepth width height depth draws _ => checkRender bs ts ps width height .nil draws (some depth)
  | .dispatch (i := i) pipeline args x y z hg _ => do
    let native ← pipeline.lookup ps "pipeline of a dispatch"
    let (buffers, accesses) ← args.check bs ts
    Step.make (.dispatch native i.threads buffers x y z hg) accesses
  | .dispatchIndirect (i := i) pipeline args record _ => do
    let native ← pipeline.lookup ps "pipeline of an indirect dispatch"
    let (buffers, accesses) ← args.check bs ts
    let (ref, offset, access) ← record.resolve bs
    Step.make (.dispatchIndirect native i.threads buffers ref offset) (access :: accesses)
  | .hostRead b _ _ => do
    let _ ← b.lookup bs "host read"
    Step.make .sync [bufferAccess b Use.hostRead]

def LoadOp.isLoad : LoadOp → Bool
  | .load => true
  | _ => false

/-- Loading requires prior contents even if the pass discards them at the end. -/
def Checked.targets : Checked → List CellKey × List CellKey
  | .resolveTexture key .. => ([key], [])
  | .render _ _ targets draws =>
    ((targets.filter (·.start.isLoad)).map (·.key),
      (targets.filter fun t =>
        t.store == .discard || (t.start.isDiscard && draws.all (·.sources.arguments != 0))).map (·.key))
  | _ => ([], [])

/-- What a step reads and writes. A buffer that a shader can write counts as written and not as
read, because Slang does not tell whether the shader also reads it. -/
def Step.contents (s : Step CellKey Checked) : Contents CellKey :=
  let (loaded, blank) := s.payload.targets
  -- Partial writes preserve the previous initialization state of the whole cell.
  let maySkipWrite := match s.payload with
    | .copyTexture _ whole => !whole
    | .copyBufferToTextureRegion _ dst u _ => !u.whole dst.desc
    | .dispatchIndirect .. => true
    | .fillBuffer dst _ _ size => size != dst.desc.size
    | _ => false
  { needs := loaded ++ (s.accesses.filter (!·.2.uses.writes)).map (·.1)
    lost := blank
    fills := if maySkipWrite then [] else ((s.accesses.filter (·.2.uses.writes)).map (·.1)).filter (!blank.contains ·) }

/-- No read is left out: whatever a step only reads has to be written. -/
theorem Step.reads_needed {s : Step CellKey Checked} {k : CellKey} {a : Access}
    (h : (k, a) ∈ s.accesses) (hr : a.uses.writes = false) : k ∈ s.contents.needs := by
  simp only [Step.contents, List.mem_append, List.mem_map, List.mem_filter]
  exact .inr ⟨(k, a), ⟨h, by simp [hr]⟩, rfl⟩

/-- The same for the targets that a pass loads. -/
theorem Step.loads_needed {s : Step CellKey Checked} {width height : Nat}
    {targets : List CheckedTarget} {draws : List CheckedDraw} {t : CheckedTarget}
    (h : s.payload = .render width height targets draws) (ht : t ∈ targets)
    (hl : t.start.isLoad = true) : t.key ∈ s.contents.needs := by
  simp only [Step.contents, h, Checked.targets, List.mem_append, List.mem_map, List.mem_filter]
  exact .inl ⟨t, ⟨ht, hl⟩, rfl⟩

/-- The written cells after these steps, or an error if one of them reads a cell that nothing has
written. -/
def checkContents (written : Std.HashSet CellKey) (steps : List (Step CellKey Checked)) :
    Except Error (Std.HashSet CellKey) :=
  match Contents.follow written 1 (steps.map (·.contents)) with
  | .ok written => .ok written
  | .error (n, k) =>
    let what := match k with
      | .buffer _ => "a buffer"
      | .texture _ mip layer => s!"mip {mip} of layer {layer} of a texture"
    .error (.unwritten s!"command {n} of the submission reads {what}")

/-- **No accepted submission reads leftover memory.** Every cell that one of its commands reads was
written by an earlier command, or before the submission. -/
theorem checkContents_sound {written t : Std.HashSet CellKey} {pre post : List (Step CellKey Checked)}
    {s : Step CellKey Checked} {k : CellKey} (h : checkContents written (pre ++ s :: post) = .ok t)
    (hk : k ∈ s.contents.needs) : k ∈ written ∨ ∃ d ∈ pre, k ∈ d.contents.fills := by
  unfold checkContents at h
  split at h
  · rename_i hf
    rw [List.map_append, List.map_cons] at hf
    rcases Contents.follow_written hf hk with ⟨a, c, b, h1, h2, _⟩ | ⟨h1, _⟩
    · have : c ∈ pre.map (·.contents) := by simp [h1]
      obtain ⟨d, hd, rfl⟩ := List.mem_map.1 this
      exact .inr ⟨d, hd, h2⟩
    · exact .inl h1
  · cases h

def checkTextureBufferRows (rs : ByteRanges) (offset rowPitch rowBytes rows slices : Nat) : Bool :=
  (List.range slices).all fun z =>
    (List.range rows).all fun y =>
      let start := offset + (z * rows + y) * rowPitch
      rs.covers start (start + rowBytes)

/-- Refine `checkContents` for buffers to byte intervals: partial writes and partial copies cover
only the bytes they touch, and reads of unwritten byte ranges fail before submission. -/
def checkBufferRanges (bs : BufferTable) (ranges : Std.HashMap BufferHandle ByteRanges)
    (steps : List (Step CellKey Checked)) : Except Error (Std.HashMap BufferHandle ByteRanges) := do
  let requireRange (idx : Nat) (rs : Std.HashMap BufferHandle ByteRanges) (h : BufferHandle)
      (lo hi : Nat) : Except Error Unit := do
    unless (rs.getD h ByteRanges.empty).covers lo hi do
      throw (Error.unwritten s!"command {idx} of the submission reads an unwritten buffer range")
  let recordRange (rs : Std.HashMap BufferHandle ByteRanges) (h : BufferHandle)
      (lo hi : Nat) : Std.HashMap BufferHandle ByteRanges :=
    rs.insert h ((rs.getD h ByteRanges.empty).insert lo hi)
  let mut ranges := ranges
  let mut idx := 1
  for step in steps do
    match step.payload with
    | .copyBuffer _ _ size srcOffset dstOffset _ _ =>
      if let some (.buffer srcH, _) := step.accesses.find? fun (k, a) =>
          match k with | .buffer _ => !a.uses.writes | _ => false then
        requireRange idx ranges srcH srcOffset (srcOffset + size)
      if let some (.buffer dstH, _) := step.accesses.find? fun (k, a) =>
          match k with | .buffer _ => a.uses.writes | _ => false then
        ranges := recordRange ranges dstH dstOffset (dstOffset + size)
    | .fillBuffer _ _ offset size =>
      if let some (.buffer dstH, _) := step.accesses.find? fun (k, a) =>
          match k with | .buffer _ => a.uses.writes | _ => false then
        ranges := recordRange ranges dstH offset (offset + size)
    | .copyTextureToBuffer src _ offset mip _ _ =>
      if let some (.buffer dstH, _) := step.accesses.find? fun (k, a) =>
          match k with | .buffer _ => a.uses.writes | _ => false then
        ranges := recordRange ranges dstH offset (offset + src.desc.copySize mip)
    | .copyBufferToTexture _ dst offset mip _ _ =>
      if let some (.buffer srcH, _) := step.accesses.find? fun (k, a) =>
          match k with | .buffer _ => !a.uses.writes | _ => false then
        let rowBytes := dst.desc.format.blocks (dst.desc.mipWidth mip) * dst.desc.format.bytesPerBlock
        let rows := dst.desc.format.blocks (dst.desc.mipHeight mip)
        let slices := dst.desc.mipDepth mip
        unless checkTextureBufferRows (ranges.getD srcH ByteRanges.empty) offset (dst.desc.rowPitch mip) rowBytes rows slices do
          throw (Error.unwritten s!"command {idx} of the submission reads an unwritten buffer range")
    | .copyBufferToTextureRegion _ dst u _ =>
      if let some (.buffer srcH, _) := step.accesses.find? fun (k, a) =>
          match k with | .buffer _ => !a.uses.writes | _ => false then
        let rowBytes := dst.desc.format.blocks u.width * dst.desc.format.bytesPerBlock
        let rows := dst.desc.format.blocks u.height
        unless checkTextureBufferRows (ranges.getD srcH ByteRanges.empty) u.offset u.rowPitch rowBytes rows 1 do
          throw (Error.unwritten s!"command {idx} of the submission reads an unwritten buffer range")
    | .dispatch .. =>
      for (k, a) in step.accesses do
        if let .buffer h := k then
          if let some info := bs.get? h then
            if !a.uses.writes then
              requireRange idx ranges h 0 info.desc.size
      for (k, a) in step.accesses do
        if let .buffer h := k then
          if let some info := bs.get? h then
            if a.uses.writes then
              ranges := recordRange ranges h 0 info.desc.size
    | .dispatchIndirect .. | .render .. =>
      for (k, a) in step.accesses do
        if let .buffer h := k then
          if !a.uses.writes then
            if let some info := bs.get? h then
              requireRange idx ranges h 0 info.desc.size
    | _ => pure ()
    idx := idx + 1
  return ranges

private theorem Step.make_payload {p : Checked} {as : List (CellKey × Access)} {s : Step CellKey Checked}
    (h : Step.make p as = .ok s) : s.payload = p := by
  unfold Step.make at h
  split at h
  · cases h; rfl
  · cases h

private theorem Buffer.lookup_ok {d : BufferDesc} {x : Buffer σ d} {t : BufferTable} {what : String}
    {i : { i : BufferInfo // i.desc = d }} (h : x.lookup t what = .ok i) : t.get? x.handle = some i.1 := by
  unfold Buffer.lookup at h
  split at h
  · split at h
    · cases h; assumption
    · cases h
  · cases h

theorem Command.check_copyBuffer {queue : Queue} {bs : BufferTable} {ts : TextureTable} {ps : PipelineTable} {sd dd : BufferDesc} {src : Buffer σ sd} {dst : Buffer σ dd}
    {size srcOffset dstOffset : Nat} {size_pos : 0 < size} {src_bounds : sd.InBounds srcOffset size}
    {dst_bounds : dd.InBounds dstOffset size} {src_usage : sd.Allows Use.copySrc}
    {dst_usage : dd.Allows Use.copyDst} {s : Step CellKey Checked}
    (h : (Command.copyBuffer (queue := queue) src dst size srcOffset dstOffset size_pos src_bounds
      dst_bounds src_usage dst_usage).check bs ts ps = .ok s) :
    src.handle ≠ dst.handle ∧ ∃ i j hs hd, bs.get? src.handle = some i ∧
      bs.get? dst.handle = some j ∧ s.payload = .copyBuffer i j size srcOffset dstOffset hs hd := by
  simp only [Command.check, bind, Except.bind] at h
  split at h
  · cases h
  rename_i i hi
  split at h
  · cases h
  rename_i j hj
  refine ⟨fun he => ?_, i.1, j.1, _, _, Buffer.lookup_ok hi, Buffer.lookup_ok hj, Step.make_payload h⟩
  have : Use.copyDst.writes = false := ((List.pairwise_cons.1 (Step.make_exclusive h)).1 _
    (List.mem_singleton.2 rfl) (congrArg CellKey.buffer he)).2.1
  exact absurd this (by decide)

end LRHI
