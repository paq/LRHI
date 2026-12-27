module

public import Std.Data.HashMap
public import LRHI.Core.Queue

/-!
# The last use of each resource

In the per-queue model, `Uses` records the last submission that used a resource on each queue.
Once each queue has reached its number, the GPU has finished with the resource.
-/

@[expose] public section

namespace LRHI

variable {κ : Type} [BEq κ] [Hashable κ]

/-- The last submission on each queue that used each resource. One that was never used is absent. -/
abbrev Uses (κ : Type) [BEq κ] [Hashable κ] := Std.HashMap κ Clock

namespace Uses

/-- The last submission on each queue that used `k`. -/
def last (u : Uses κ) (k : κ) : Clock := u.getD k {}

/-- Submission `n` of the queue `q` uses these resources. A resource may be listed twice. -/
def record (u : Uses κ) (used : List κ) (q : Queue) (n : Nat) : Uses κ :=
  used.foldl (fun u k => u.alter k fun c => some ((c.getD {}).set q n)) u

/-- The GPU has finished every submission that used `k`. The CPU may read and write it then. -/
def idle (u : Uses κ) (completed : Clock) (k : κ) : Bool := (u.last k).le completed

/-- The resource is gone. -/
def forget (u : Uses κ) (k : κ) : Uses κ := u.erase k

omit [BEq κ] [Hashable κ] in
private theorem set_set (c : Clock) (q : Queue) (n : Nat) : (c.set q n).set q n = c.set q n := by
  cases q <;> rfl

@[simp] theorem last_empty [EquivBEq κ] [LawfulHashable κ] (k : κ) : last ({} : Uses κ) k = {} := by
  simp [last]

variable [LawfulBEq κ] [LawfulHashable κ]

/-- `record` sets the number of one queue, for the listed resources, and changes nothing else. -/
theorem last_record (u : Uses κ) (used : List κ) (q : Queue) (n : Nat) (k : κ) :
    (u.record used q n).last k = if k ∈ used then (u.last k).set q n else u.last k := by
  induction used generalizing u with
  | nil => simp [record]
  | cons j used ih =>
    have hj : last (u.alter j fun c => some ((c.getD {}).set q n)) k =
        if j == k then (u.last k).set q n else u.last k := by
      simp only [last, Std.HashMap.getD_alter]
      split
      · rename_i h
        cases eq_of_beq h
        simp [Std.HashMap.getD_eq_getD_getElem?]
      · rfl
    simp only [record, List.foldl_cons] at ih ⊢
    rw [ih, hj]
    by_cases h : j = k
    · subst h
      simp [set_set]
    · simp [h, Ne.symm h]

theorem last_record_of_mem (u : Uses κ) {used : List κ} (q : Queue) (n : Nat) {k : κ} (h : k ∈ used) :
    (u.record used q n).last k = (u.last k).set q n := by
  rw [last_record, ite_eq_left h]

theorem last_record_of_not_mem (u : Uses κ) {used : List κ} (q : Queue) (n : Nat) {k : κ}
    (h : k ∉ used) : (u.record used q n).last k = u.last k := by
  rw [last_record, ite_eq_right h]

/-- `forget` changes one resource, which then counts as never used. -/
theorem last_forget (u : Uses κ) (j k : κ) :
    (u.forget j).last k = if j == k then {} else u.last k := by
  simp only [last, forget, Std.HashMap.getD_erase]

theorem last_forget_self (u : Uses κ) (k : κ) : (u.forget k).last k = {} := by
  simp [last_forget]

theorem last_forget_of_ne (u : Uses κ) {j k : κ} (h : k ≠ j) : (u.forget j).last k = u.last k := by
  simp [last_forget, Ne.symm h]

/-- The map grows by the listed resources only, so it holds nothing that was forgotten. -/
theorem mem_record (u : Uses κ) (used : List κ) (q : Queue) (n : Nat) (k : κ) :
    k ∈ u.record used q n ↔ k ∈ used ∨ k ∈ u := by
  induction used generalizing u with
  | nil => simp [record]
  | cons j used ih =>
    simp only [record, List.foldl_cons] at ih ⊢
    rw [ih, Std.HashMap.mem_alter, List.mem_cons]
    by_cases h : j = k
    · simp [h]
    · simp [h, Ne.symm h]

omit [LawfulBEq κ] [LawfulHashable κ] in
theorem idle_iff (u : Uses κ) (completed : Clock) (k : κ) :
    u.idle completed k = true ↔ ∀ q, (u.last k).get q ≤ completed.get q := Clock.le_iff

end Uses
end LRHI
