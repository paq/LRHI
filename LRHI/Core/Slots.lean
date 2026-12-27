module

public import LRHI.Core.Queue

/-!
# Command buffers

This model gives each queue a ring of command buffers. Waiting for `slotBlocker n` before recording
submission `n` makes reuse safe. The native backends use device-wide points and `LRHI_FRAMES` slots.
-/

@[expose] public section

namespace LRHI

/-- Ring size in this per-queue example. -/
def commandSlots : Nat := 8

/-- The command buffer for submission `n` of a queue. -/
def slotOf (n : Nat) : Nat := n % commandSlots

/-- The submission of the queue that must be finished before submission `n` records, or zero. -/
def slotBlocker (n : Nat) : Nat := n - commandSlots

/-- **No command buffer is recorded while the GPU reads it.** Every earlier submission in the same command
buffer is finished once `slotBlocker n` is. -/
theorem slot_free {m n : Nat} (h : m < n) (hs : slotOf m = slotOf n) : m ≤ slotBlocker n := by
  simp only [slotOf, slotBlocker, commandSlots] at *
  omega

/-- **The wait is not longer than it has to be.** The submission waited for was in the same command buffer. -/
theorem slotBlocker_same {n : Nat} (h : slotBlocker n ≠ 0) :
    slotBlocker n < n ∧ slotOf (slotBlocker n) = slotOf n := by
  simp only [slotOf, slotBlocker, commandSlots] at *
  omega

/-- **Without the wait, the GPU may still read the command buffer.** Until `slotBlocker n` is finished, the command
buffer for submission `n` belongs to an unfinished submission. -/
theorem slot_in_use {n completed : Nat} (h : completed < slotBlocker n) :
    ∃ m, completed < m ∧ m < n ∧ slotOf m = slotOf n :=
  ⟨slotBlocker n, h, slotBlocker_same (Nat.ne_zero_of_lt h)⟩

end LRHI
