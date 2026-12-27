module

public import LRHI.Core.Queue

/-!
# Deferred destruction

A destroyed resource waits here until every queue has passed the last submission that uses it.
Its `Clock` names that submission for each queue.
-/

@[expose] public section

namespace LRHI

/-- Global submission serial, shared by all queue timelines. -/
abbrev Point := Nat

/-- Native objects to release, each with the submissions that must finish first. -/
structure RetireQueue (β : Type) where
  pending : List (Clock × β) := []

namespace RetireQueue

variable {β : Type}

def retire (q : RetireQueue β) (last : Clock) (x : β) : RetireQueue β := ⟨(last, x) :: q.pending⟩

/-- Split off everything that is safe to release once the queues have reached `completed`. -/
def collect (q : RetireQueue β) (completed : Clock) : List (Clock × β) × RetireQueue β :=
  let (done, rest) := q.pending.partition fun e => e.1.le completed
  (done, ⟨rest⟩)

/-- Nothing is released while the GPU may still use it. -/
theorem collect_completed (q : RetireQueue β) (completed : Clock) :
    ∀ e ∈ (q.collect completed).1, e.1.le completed = true := by
  intro e he
  simp only [collect, List.partition_eq_filter_filter, List.mem_filter] at he
  exact he.2

/-- What stays is not finished, so nothing waits longer than it has to. -/
theorem collect_rest (q : RetireQueue β) (completed : Clock) :
    ∀ e ∈ (q.collect completed).2.pending, e.1.le completed = false := by
  intro e he
  simp only [collect, List.partition_eq_filter_filter, List.mem_filter] at he
  simpa using he.2

/-- Nothing is lost and nothing is doubled: what is released and what stays make up what was
pending. -/
theorem collect_perm (q : RetireQueue β) (completed : Clock) :
    ((q.collect completed).1 ++ (q.collect completed).2.pending).Perm q.pending := by
  simp only [collect, List.partition_eq_filter_filter]
  exact List.filter_append_perm _ _

/-- Each entry is either released or still pending. -/
theorem mem_collect (q : RetireQueue β) (completed : Clock) (e : Clock × β) :
    e ∈ q.pending ↔ e ∈ (q.collect completed).1 ∨ e ∈ (q.collect completed).2.pending := by
  rw [← (q.collect_perm completed).mem_iff, List.mem_append]

/-- If everything pending is finished, nothing stays. Closing a device relies on this. -/
theorem collect_all (q : RetireQueue β) (completed : Clock)
    (h : ∀ e ∈ q.pending, e.1.le completed = true) : (q.collect completed).2 = {} := by
  have : (q.collect completed).2.pending = [] := List.eq_nil_iff_forall_not_mem.2 fun e he => by
    have := h e ((q.mem_collect completed e).2 (.inr he))
    rw [q.collect_rest completed e he] at this
    cases this
  exact congrArg RetireQueue.mk this

/-- Entries do not affect each other. So a queue that holds several kinds of objects treats those
of one kind as a queue of its own would. -/
theorem collect_filter (q : RetireQueue β) (completed : Clock) (kind : Clock × β → Bool) :
    collect ⟨q.pending.filter kind⟩ completed =
      ((q.collect completed).1.filter kind, ⟨(q.collect completed).2.pending.filter kind⟩) := by
  simp only [collect, List.partition_eq_filter_filter, List.filter_filter, Bool.and_comm]

end RetireQueue
end LRHI
