module

public import LRHI.Core.Retire
public import LRHI.Core.Plan

/-!
# Images of a window

A window's images belong to the system. A frame acquires one, draws to it, and hands it back to
be presented. This file has the parts of that protocol that need care, as pure values:

- which semaphore the next acquisition signals, and what it must wait for first;
- what a device keeps for a window, and how each native call changes it;
- the cell that an acquired image starts with, which makes the first barrier wait for the
  acquisition;
- the step that ends a frame, and the proof that it leaves the image ready to present.

`LRHI.Device` runs these functions, and `LRHI.Spec.Swapchain` is about them.
-/

@[expose] public section

namespace LRHI

/-- Number of acquisition semaphore slots per window. Matches `LRHI_FRAMES` in `native/lrhi.h`. -/
def acquireSlots : Nat := 3

instance : NeZero acquireSlots := ⟨by decide⟩

/-- The semaphores that acquisitions signal, used in turn. A binary semaphore may be signaled
again only when the submission that waited for it has finished. -/
structure AcquireRing (slots : Nat := acquireSlots) [NeZero slots] where
  next : Fin slots := 0
  /-- The last submission that waited for each semaphore. -/
  waiter : Vector Nat slots := .replicate _ 0
  deriving Repr, DecidableEq

namespace AcquireRing

variable {slots : Nat} [NeZero slots]

/-- The GPU must reach this point before the next acquisition. -/
def blocker (r : AcquireRing slots) : Nat := r.waiter[r.next]

/-- The submission `point` waits for the current semaphore. Go on to the next one. -/
def submitted (r : AcquireRing slots) (point : Nat) : AcquireRing slots :=
  { next := ⟨(r.next + 1) % slots, Nat.mod_lt _ r.next.pos⟩
    waiter := r.waiter.set r.next point }

end AcquireRing

/-- What a device keeps for a window. `ι` is the type of its images. It starts without images. -/
structure SwapchainState (slots : Nat) [NeZero slots] (ι : Type) where
  width : Nat := 0
  height : Nat := 0
  /-- The size of the window when the images were made. -/
  windowSize : Nat × Nat := (0, 0)
  /-- The images must be made again. -/
  stale : Bool := true
  /-- An image that has been acquired and not submitted. A frame that fails leaves one, and the
  next frame draws to it. -/
  held : Option ι := none
  ring : AcquireRing slots := {}
  deriving Repr, DecidableEq

namespace SwapchainState

variable {slots : Nat} [NeZero slots] {ι : Type}

/-- What a frame has to do first. -/
inductive Need (slots : Nat) (ι : Type) where
  /-- Make images that fit the window. -/
  | configure
  | draw (image : ι)
  /-- Wait for the point `blocker`, and acquire an image with the semaphore `slot`. -/
  | acquire (slot : Fin slots) (blocker : Nat)
  deriving Repr, DecidableEq

/-- What a frame has to do first, in a window of this size. -/
def needs (s : SwapchainState slots ι) (windowSize : Nat × Nat) : Need slots ι :=
  if s.stale || s.windowSize != windowSize then .configure
  else match s.held with
    | some image => .draw image
    | none => .acquire s.ring.next s.ring.blocker

/-- There are new images of this size, and new semaphores. The old ones are gone, and with them an
image that was held. Without an area there are no images either, and the next frame tries again. -/
def configured (windowSize size : Nat × Nat) : SwapchainState slots ι :=
  { width := size.1, height := size.2, windowSize, stale := size.1 == 0 || size.2 == 0 }

/-- The system has given an image, or none because its images no longer fit the window. -/
def acquired (s : SwapchainState slots ι) (image : Option ι) : SwapchainState slots ι :=
  { s with held := image, stale := image.isNone }

/-- The submission `point` draws to the held image, and waits for its semaphore. From here on the
image can only be presented. Until `presented` says that it was, the images count as stale: if
presenting fails, the system never gets this one back, and only new images make up for it. -/
def submitted (s : SwapchainState slots ι) (point : Nat) : SwapchainState slots ι :=
  { s with held := none, stale := true, ring := s.ring.submitted point }

/-- The system has taken the image back. `outdated` if its images no longer fit the window. -/
def presented (s : SwapchainState slots ι) (outdated : Bool) : SwapchainState slots ι :=
  { s with stale := outdated }

theorem needs_draw {s : SwapchainState slots ι} {windowSize : Nat × Nat} {image : ι}
    (h : s.needs windowSize = .draw image) : s.stale = false ∧ s.held = some image := by
  unfold needs at h
  split at h
  · cases h
  · rename_i hs
    simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hs
    split at h <;> cases h
    exact ⟨hs.1, ‹_›⟩

theorem needs_acquire {s : SwapchainState slots ι} {windowSize : Nat × Nat} {slot : Fin slots}
    {blocker : Nat} (h : s.needs windowSize = .acquire slot blocker) :
    s.stale = false ∧ s.held = none ∧ slot = s.ring.next ∧ blocker = s.ring.blocker := by
  unfold needs at h
  split at h
  · cases h
  · rename_i hs
    simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hs
    split at h <;> cases h
    exact ⟨hs.1, ‹_›, rfl, rfl⟩

end SwapchainState

/-- An image just acquired. Its contents are undefined, and the system may still be reading it
until the acquisition's semaphore is signaled. The queue waits for that before the uses in
`present`, so the first barrier has to start from them. -/
def Cell.acquired (layout : Layout) : Cell :=
  { layout, writer := Use.present, readers := 0#32, visible := 0#32, ready := 0#32 }

/-- Whatever a frame does first to its image, a barrier makes it wait for the acquisition. -/
theorem Cell.acquired_waits (layout : Layout) (a : Access) (more : UseSet) (h : a.uses ≠ 0#32) :
    ∃ b, (Cell.acquired layout).plan a more = some b ∧ UseSet.subset Use.present b.src = true := by
  have hs : (Cell.acquired layout).safe a = false := by
    have : UseSet.subset a.uses 0#32 = false := by
      simpa only [UseSet.subset, BitVec.and_zero, beq_eq_false_iff_ne] using Ne.symm h
    simp [Cell.safe, Cell.acquired, h, this]
  refine ⟨_, by simp only [Cell.plan, hs, Bool.false_eq_true, ite_false]; rfl, ?_⟩
  simp [Cell.acquired, UseSet.subset_refl]

variable {κ α : Type} [BEq κ] [LawfulBEq κ] [Hashable κ] [LawfulHashable κ]

omit [LawfulBEq κ] [LawfulHashable κ] in
private theorem planAhead_append (p : List (Step κ α × Ahead κ)) (st : Step κ α) (more : Ahead κ)
    [LawfulBEq κ] [LawfulHashable κ] :
    ∀ s : Cells κ, (planAhead s (p ++ [(st, more)])).2 = (planStep (planAhead s p).2 st more).2 := by
  induction p with
  | nil => intro s; rfl
  | cons q p ih => intro s; simpa [planAhead] using ih _

/-- The last step of a frame: nothing but the wait and the layout that presenting needs. -/
def presentStep (nop : α) (k : κ) : Step κ α :=
  ⟨nop, [(k, ⟨Use.present, .present⟩)], by simp⟩

/-- **A frame ends presentable.** Whatever its commands did to the image, and whatever state it
was in before, the image is in the present layout at the end. -/
theorem plan_presentable (s : Cells κ) (p : List (Step κ α)) (nop : α) (k : κ) :
    ((plan s (p ++ [presentStep nop k])).2.get k).layout = .present := by
  obtain ⟨q, x, hq⟩ : ∃ q x, (lookahead (p ++ [presentStep nop k])).1 = q ++ [x] := by
    rcases List.eq_nil_or_concat (lookahead (p ++ [presentStep nop k])).1 with h | ⟨q, x, h⟩
    · have := lookahead_steps (p ++ [presentStep nop k])
      simp [h] at this
    · exact ⟨q, x, by simpa using h⟩
  have hx : x.1 = presentStep nop k := by
    have := lookahead_steps (p ++ [presentStep nop k])
    rw [hq, List.map_append] at this
    simpa using (List.append_inj' this rfl).2
  obtain ⟨st, more⟩ := x
  simp only at hx
  subst hx
  rw [plan, hq, planAhead_append]
  obtain ⟨s1, _, h2⟩ := planStep_spec (planAhead s q).2 (presentStep nop k) more
  generalize (planStep (planAhead s q).2 (presentStep nop k) more).2 = t at h2
  simp only [presentStep, Cells.execAccesses, Cell.access] at h2
  split at h2
  · rename_i hsafe
    have hl : (s1.get k).layout = .present := by
      simp only [Cell.safe, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hsafe
      rcases hsafe with h | h
      · exact absurd h (by decide)
      · exact h.1.1.symm
    rw [ite_eq_right (by decide)] at h2
    simp only [Option.bind_eq_bind, Option.bind_some, Option.some.injEq] at h2
    subst h2
    simp [Cells.get_insert, hl]
  · simp at h2

end LRHI
