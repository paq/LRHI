module


/-!
# Resource uses

A `UseSet` is a set of (pipeline stage, access) pairs, one bit per pair. Keeping the pairs
flat, instead of a stage mask next to an access mask, makes unions exact: the union of
"vertex shader reads as uniform" and "fragment shader samples" does not claim that the
vertex shader samples.
-/

@[expose] public section

namespace LRHI

/-- A set of (stage, access) pairs. The bits are listed under `Use`. -/
abbrev UseSet := BitVec 32

namespace Use

def none            : UseSet := 0#32
def indirect        : UseSet := 1#32 <<< 0
def vertexBuffer    : UseSet := 1#32 <<< 1
def indexBuffer     : UseSet := 1#32 <<< 2
def uniformVS       : UseSet := 1#32 <<< 3
def uniformFS       : UseSet := 1#32 <<< 4
def uniformCS       : UseSet := 1#32 <<< 5
def sampledVS       : UseSet := 1#32 <<< 6
def sampledFS       : UseSet := 1#32 <<< 7
def sampledCS       : UseSet := 1#32 <<< 8
def storageReadVS   : UseSet := 1#32 <<< 9
def storageReadFS   : UseSet := 1#32 <<< 10
def storageReadCS   : UseSet := 1#32 <<< 11
/-- A depth test that cannot write, together with shaders that read the same depth. -/
def depthRead       : UseSet := 1#32 <<< 12
def copySrc         : UseSet := 1#32 <<< 13
def hostRead        : UseSet := 1#32 <<< 14
def present         : UseSet := 1#32 <<< 15
def storageWriteFS  : UseSet := 1#32 <<< 16
def storageWriteCS  : UseSet := 1#32 <<< 17
def colorAttachment : UseSet := 1#32 <<< 18
/-- The depth target of a pass, which the test reads and writes. -/
def depthWrite      : UseSet := 1#32 <<< 19
def copyDst         : UseSet := 1#32 <<< 20
/-- Whatever another queue did, or will do. A queue that takes over a resource waits for this. -/
def handover        : UseSet := 1#32 <<< 21

/-- Constants in a graphics pipeline, whose bindings are visible to both of its stages. -/
def uniformGraphics : UseSet := uniformVS ||| uniformFS
/-- Read-only storage in a graphics pipeline. -/
def storageReadGraphics : UseSet := storageReadVS ||| storageReadFS

/-- Textures in a graphics pipeline. -/
def sampledGraphics : UseSet := sampledVS ||| sampledFS

/-- Every single-bit use with its name. Lowering tables are checked against this list. -/
def all : List (String × UseSet) :=
  [("indirect", indirect), ("vertexBuffer", vertexBuffer), ("indexBuffer", indexBuffer),
   ("uniformVS", uniformVS), ("uniformFS", uniformFS), ("uniformCS", uniformCS),
   ("sampledVS", sampledVS), ("sampledFS", sampledFS), ("sampledCS", sampledCS),
   ("storageReadVS", storageReadVS), ("storageReadFS", storageReadFS),
   ("storageReadCS", storageReadCS), ("depthRead", depthRead), ("copySrc", copySrc),
   ("hostRead", hostRead), ("present", present), ("storageWriteFS", storageWriteFS),
   ("storageWriteCS", storageWriteCS), ("colorAttachment", colorAttachment),
   ("depthWrite", depthWrite), ("copyDst", copyDst), ("handover", handover)]

end Use

namespace UseSet

/-- `a` is a subset of `b`. A complement would make the function slow, because Lean computes `2 ^ 32` for it
each time. -/
def subset (a b : UseSet) : Bool := a &&& b == a

/-- The uses that write. They occupy bits 16 and up. -/
def writeMask : UseSet := 0xFFFF0000#32

/-- The set contains at least one writing use. -/
def writes (a : UseSet) : Bool := a &&& writeMask != 0#32

theorem subset_iff {a b : UseSet} :
    subset a b = true ↔ ∀ i, a.getLsbD i = true → b.getLsbD i = true := by
  simp only [subset, beq_iff_eq]
  constructor
  · intro h i ha
    have := congrArg (·.getLsbD i) h
    simpa [ha] using this
  · intro h
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have := h i
    cases ha : a.getLsbD i <;> simp_all

theorem subset_refl (a : UseSet) : subset a a = true := subset_iff.2 fun _ h => h

theorem subset_trans {a b c : UseSet} (h1 : subset a b = true) (h2 : subset b c = true) :
    subset a c = true :=
  subset_iff.2 fun i h => subset_iff.1 h2 i (subset_iff.1 h1 i h)

theorem subset_or_left (a b : UseSet) : subset a (a ||| b) = true :=
  subset_iff.2 fun i h => by simp [h]

theorem subset_or_right (a b : UseSet) : subset b (a ||| b) = true :=
  subset_iff.2 fun i h => by simp [h]

theorem writes_or (a b : UseSet) : (a ||| b).writes = (a.writes || b.writes) := by
  have h : (a ||| b) &&& writeMask = (a &&& writeMask) ||| (b &&& writeMask) := by
    ext i; simp [Bool.and_or_distrib_right]
  simp only [writes, h, bne]
  rw [Bool.eq_iff_iff]
  simp [BitVec.or_eq_zero_iff, Classical.or_iff_not_imp_left]

end UseSet

/-- The uses that a semaphore makes a write visible to: all of the device, but not the CPU. In Vulkan the
second access scope of a semaphore has "all memory access performed by the device". -/
def Use.device : UseSet := ~~~Use.hostRead

/-- Texture layouts. Buffers always have the layout `linear`. -/
inductive Layout where
  /-- Contents are undefined. Every fresh texture starts here; no use may ask for it. -/
  | undefined
  | linear
  | general
  | shaderReadOnly
  | colorAttachment
  | depthAttachment
  | depthReadOnly
  | copySrc
  | copyDst
  | present
  /-- What a queue leaves a texture in for another queue. All queues know it. -/
  | common
  deriving Repr, DecidableEq, Inhabited

/-- The uses that a layout permits. -/
def Layout.allowed : Layout → UseSet
  | .undefined => Use.none
  | .linear =>
    Use.indirect ||| Use.vertexBuffer ||| Use.indexBuffer |||
    Use.uniformVS ||| Use.uniformFS ||| Use.uniformCS |||
    Use.storageReadVS ||| Use.storageReadFS ||| Use.storageReadCS |||
    Use.storageWriteFS ||| Use.storageWriteCS |||
    Use.copySrc ||| Use.copyDst ||| Use.hostRead
  | .general =>
    Use.sampledVS ||| Use.sampledFS ||| Use.sampledCS |||
    Use.storageReadVS ||| Use.storageReadFS ||| Use.storageReadCS |||
    Use.storageWriteFS ||| Use.storageWriteCS
  | .shaderReadOnly => Use.sampledVS ||| Use.sampledFS ||| Use.sampledCS
  | .colorAttachment => Use.colorAttachment
  | .depthAttachment => Use.depthWrite
  | .depthReadOnly => Use.depthRead ||| Use.sampledVS ||| Use.sampledFS ||| Use.sampledCS
  | .copySrc => Use.copySrc
  | .copyDst => Use.copyDst
  | .present => Use.present
  | .common => Use.handover

/-- What one step does to one resource cell. -/
structure Access where
  uses : UseSet
  layout : Layout
  deriving Repr, DecidableEq, Inhabited

/-- The access asks for something, and its layout permits all of it. -/
def Access.valid (a : Access) : Bool :=
  a.uses != 0#32 && UseSet.subset a.uses a.layout.allowed

end LRHI
