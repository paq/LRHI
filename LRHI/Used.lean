module

public import LRHI.Command
public import LRHI.Core.Retire

/-!
# Last use on the shared completion timeline

Each access contributes its previous serial to the submission dependency. All three
native backends publish completions in serial order, so waiting for the maximum is
sufficient even when the accesses came from different queues.
-/

@[expose] public section

namespace LRHI

def Checked.pipelines : Checked → List NativeRef
  | .render _ _ _ draws => draws.map (·.pipeline)
  | .dispatch p .. | .dispatchIndirect p .. => [p]
  | _ => []

def submissionDependency (last : CellKey → Point) (steps : List (Step CellKey Checked)) : Point :=
  steps.foldl (fun dep s => s.accesses.foldl (fun n x => max n (last x.1)) dep) 0

private theorem fold_max_bound {α : Type} (f : α → Nat → Nat)
    (grows : ∀ a n, n ≤ f a n) (l : List α) (n : Nat) :
    n ≤ l.foldl (fun acc a => f a acc) n := by
  induction l generalizing n with
  | nil => exact Nat.le_refl _
  | cons a l ih => exact Nat.le_trans (grows a n) (ih _)

theorem submissionDependency_covers (last : CellKey → Point) {steps : List (Step CellKey Checked)}
    {s : Step CellKey Checked} {k : CellKey} {a : Access} (hs : s ∈ steps) (ha : (k, a) ∈ s.accesses) :
    last k ≤ submissionDependency last steps := by
  let access := fun (x : CellKey × Access) (n : Nat) => max n (last x.1)
  let step := fun (s : Step CellKey Checked) (n : Nat) => s.accesses.foldl (fun m x => access x m) n
  have grows : ∀ x n, n ≤ access x n := fun _ _ => Nat.le_max_left ..
  obtain ⟨pre, post, rfl⟩ := List.append_of_mem hs
  unfold submissionDependency
  rw [List.foldl_append, List.foldl_cons]
  refine Nat.le_trans ?_ (fold_max_bound step (fun s n => fold_max_bound access grows s.accesses n) post _)
  obtain ⟨before, after, h⟩ := List.append_of_mem ha
  rw [h, List.foldl_append, List.foldl_cons]
  exact Nat.le_trans (Nat.le_max_right ..) (fold_max_bound access grows after _)

end LRHI
