module

public import LRHI.Core.Use

/-!
# Hazard rules for one cell

A cell is the unit of tracking: one buffer, or one subresource of a texture. This file
defines when an access or a barrier is legal. These rules are the *specification*: the
planner in `LRHI.Core.Plan` is proved against them, and they are trusted to describe the
native APIs conservatively. They are written for a single queue, where a barrier's first
scope covers everything earlier in submission order.
-/

@[expose] public section

namespace LRHI

/-- Make everything in `src` finish and become visible to `dst`, moving `old` to `new`. -/
structure Barrier where
  src : UseSet
  dst : UseSet
  old : Layout
  new : Layout
  deriving Repr, DecidableEq, Inhabited

structure Cell where
  layout : Layout
  /-- Scope of the last write. After a layout transition, the scope that waited for it. -/
  writer : UseSet
  /-- Reads since the last write. -/
  readers : UseSet
  /-- Scopes that the last write is visible to. -/
  visible : UseSet
  /-- Scopes ordered after every earlier access, reads included. -/
  ready : UseSet
  /-- Destination of the last barrier. The next one must wait for all of it. -/
  target : UseSet := 0#32
  deriving Repr, DecidableEq, Inhabited

namespace Cell

/-- A cell that nothing has touched, so there is nothing to wait for. -/
def fresh (layout : Layout) : Cell :=
  { layout, writer := 0#32, readers := 0#32, visible := BitVec.allOnes 32, ready := BitVec.allOnes 32 }

/-- What a queue knows of a cell after another queue wrote it. It will wait for a semaphore before it
uses the cell, so everything is visible to the device. The writer is not empty, so that the first scope
of a later barrier is not empty either. With an empty one, it would not wait for the semaphore. -/
def received (layout : Layout) : Cell :=
  { layout, writer := Use.handover, readers := 0#32, visible := Use.device, ready := Use.device }

/-- May `a` happen now, with no further barrier? An access without uses touches nothing. -/
def safe (c : Cell) (a : Access) : Bool :=
  a.uses == 0#32 ||
  (a.layout == c.layout &&
    UseSet.subset a.uses c.visible &&
    (!a.uses.writes || UseSet.subset a.uses c.ready))

/-- Perform `a`, or fail if it would race or find the wrong layout. -/
def access (c : Cell) (a : Access) : Option Cell :=
  if c.safe a then
    if a.uses.writes then
      some { c with writer := a.uses, readers := 0#32, visible := 0#32, ready := 0#32 }
    else
      some { c with readers := c.readers ||| a.uses, ready := 0#32 }
  else none

/--
Perform a barrier, or fail if it is wrong. The old layout must be the current one, and the
last write must be in the source scope. A layout transition writes the texture, so it must
also wait for every reader, and something must wait for it: with an empty destination, no later
barrier could be ordered after the transition.

The source must contain the destination of the previous barrier. Direct3D 12 asks for this
within one submission ("Sequential Barriers" in the Enhanced Barriers specification). A second
barrier for a second read would therefore make it wait for the first, which is why the planner
serves consecutive reads with one barrier.
-/
def barrier (c : Cell) (b : Barrier) : Option Cell :=
  if b.old == c.layout && UseSet.subset c.writer b.src && UseSet.subset c.target b.src then
    if b.old == b.new then
      some { c with
        target := b.dst
        visible := c.visible ||| b.dst
        ready := if UseSet.subset c.readers b.src then c.ready ||| b.dst else c.ready }
    else if UseSet.subset c.readers b.src && b.dst != 0#32 then
      some { layout := b.new, writer := b.dst, readers := 0#32, visible := b.dst, ready := b.dst,
             target := b.dst }
    else none
  else none

/-- The barrier that makes `a` safe on `c`, or `none` when `a` is safe already. It also serves
the uses in `more`, which are the reads that follow `a`. -/
def plan (c : Cell) (a : Access) (more : UseSet := 0#32) : Option Barrier :=
  if c.safe a then none
  else some {
    src := c.writer ||| c.readers ||| c.target
    dst := a.uses ||| more
    old := c.layout
    new := a.layout }

/-- Apply an optional barrier. -/
def barrier? (c : Cell) : Option Barrier → Option Cell
  | none => some c
  | some b => c.barrier b

/-- The planned barrier is legal, and the access is safe after it. -/
theorem plan_sound (c : Cell) (a : Access) (more : UseSet) :
    ∃ c', c.barrier? (c.plan a more) = some c' ∧ c'.safe a = true := by
  by_cases hs : c.safe a = true
  · exact ⟨c, by simp [plan, hs, barrier?], hs⟩
  · rw [plan, ite_eq_right hs]
    have hu : a.uses ||| more ≠ 0#32 := fun h =>
      hs (by simp [safe, (BitVec.or_eq_zero_iff.1 h).1])
    have hd := UseSet.subset_or_left a.uses more
    have hw : UseSet.subset c.writer (c.writer ||| c.readers ||| c.target) = true := by
      rw [BitVec.or_assoc]; exact UseSet.subset_or_left _ _
    have hr : UseSet.subset c.readers (c.writer ||| c.readers ||| c.target) = true := by
      rw [BitVec.or_comm c.writer, BitVec.or_assoc]; exact UseSet.subset_or_left _ _
    have ht := UseSet.subset_or_right (c.writer ||| c.readers) c.target
    by_cases hl : a.layout = c.layout
    · refine ⟨{ c with
        target := a.uses ||| more
        visible := c.visible ||| (a.uses ||| more)
        ready := c.ready ||| (a.uses ||| more) }, ?_, ?_⟩
      · simp [hl, barrier?, barrier, hw, hr, ht]
      · simp [hl, safe, UseSet.subset_trans hd (UseSet.subset_or_right _ _)]
    · have hl' : c.layout ≠ a.layout := fun h => hl h.symm
      refine ⟨⟨a.layout, a.uses ||| more, 0#32, a.uses ||| more, a.uses ||| more,
        a.uses ||| more⟩, ?_, ?_⟩
      · simp only [barrier?, barrier, beq_self_eq_true, hw, ht, hr, Bool.and_self, ite_true]
        simp [hl', hu]
      · simp [safe, hd]

/-- The planner emits a barrier only when the access would be unsafe without one. -/
theorem plan_eq_none_iff (c : Cell) (a : Access) (more : UseSet) : c.plan a more = none ↔ c.safe a = true := by
  unfold plan; split <;> simp_all

/-- One barrier is enough for reads in a row: after the barrier that `plan` emits for the read
`a`, every later read in `more` is safe as well. -/
theorem plan_covers {c c1 c2 : Cell} {a r : Access} {more : UseSet} {b : Barrier}
    (hb : c.plan a more = some b) (h1 : c.barrier b = some c1) (h2 : c1.access a = some c2)
    (ha : a.uses.writes = false) (hr : r.uses.writes = false) (hl : r.layout = a.layout)
    (hm : UseSet.subset r.uses more = true) : c2.safe r = true := by
  have hd : UseSet.subset r.uses (a.uses ||| more) = true :=
    UseSet.subset_trans hm (UseSet.subset_or_right _ _)
  unfold plan at hb
  split at hb
  · cases hb
  · cases hb
    unfold access at h2
    split at h2
    · simp only [ha, Bool.false_eq_true, ite_false, Option.some.injEq] at h2
      subst h2
      unfold barrier at h1
      split at h1
      · split at h1
        · rename_i _ hsame
          simp only [Option.some.injEq] at h1
          subst h1
          simp only [beq_iff_eq] at hsame
          simp [safe, hr, hl, hsame, UseSet.subset_trans hd (UseSet.subset_or_right _ _)]
        · split at h1
          · simp only [Option.some.injEq] at h1
            subst h1
            simp [safe, hr, hl, hd]
          · cases h1
      · cases h1
    · cases h2

theorem access_isSome (c : Cell) (a : Access) (h : c.safe a = true) :
    ∃ c', c.access a = some c' := by
  unfold access; simp only [h, ite_true]; split <;> exact ⟨_, rfl⟩

/-- Repeating a read needs no second barrier. -/
theorem safe_after_read (c c' : Cell) (a : Access) (hr : a.uses.writes = false)
    (h : c.access a = some c') : c'.safe a = true := by
  unfold access at h
  split at h
  · rename_i hs
    simp [hr] at h
    subst h
    simp [safe, hr] at hs ⊢
    exact hs
  · cases h

end Cell
end LRHI
