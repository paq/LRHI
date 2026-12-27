module

public import LRHI.Device
public meta import LRHI.Slang

public section

namespace LRHI

compute_shader predicateDraw from "Shaders/predicate.slang"

/-- One GPU-written record usable by either drawIndirect or drawIndexedIndirect. -/
abbrev predicateRecord : BufferDesc :=
  { size := 20, usage := Use.storageWriteCS ||| Use.indirect }

/-- Generate an indirect draw from a 32-bit GPU predicate without a host round trip.
Use a separate record per independent condition within the same render pass. -/
def prepareConditionalDraw {σ : Type} {b : BufferDesc}
    (pipeline : ComputePipeline σ predicateDraw.interface)
    (condition : Buffer σ b) (record : Buffer σ predicateRecord)
    (count : Nat) (instances : Nat := 1) (offset : Nat := 0) (invert : Bool := false)
    (usage : b.Allows Use.storageReadCS := by lrhi_auto)
    (bounds : b.InBounds offset 4 := by lrhi_auto)
    (_aligned : offset % 4 = 0 := by lrhi_auto)
    (_fits : offset < 2^32 := by lrhi_auto)
    (_draw : DrawSize count instances := by lrhi_auto) : Command σ :=
  .dispatch pipeline
    (.push [offset.toUInt32, count.toUInt32, instances.toUInt32, if invert then 1 else 0]
      (.cons condition ⟨by decide, usage, by have := bounds.fits; change 4 ≤ b.size; omega⟩
        bind![records := record])) 1

end LRHI
