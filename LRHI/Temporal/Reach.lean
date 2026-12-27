module

public import LRHI.Temporal.Basic

/-!
# Runs given step by step

A counterexample is a short list of steps from the first state to a bad one. Here such a list
becomes a behaviour of the specification, which then stays in its last state.
-/

@[expose] public section

namespace LRHI.Temporal

variable {σ : Type}

/-- The states that a specification can get to. -/
inductive Reach (init : σ → Prop) (next : σ → σ → Prop) : σ → Prop where
  | start {s} (h : init s) : Reach init next s
  | step {s t} (r : Reach init next s) (h : next s t) : Reach init next t

theorem Reach.mono {init : σ → Prop} {next next' : σ → σ → Prop} (h : ∀ s t, next s t → next' s t)
    {s : σ} (r : Reach init next s) : Reach init next' s := by
  induction r with
  | start h0 => exact .start h0
  | step _ hn ih => exact .step ih (h _ _ hn)

/-- Some behaviour of the specification really gets there. -/
theorem Reach.behavior {init : σ → Prop} {next : σ → σ → Prop} {P : σ → Prop} {s : σ}
    (r : Reach init next s) (hp : P s) : ∃ b, Spec init next b ∧ (◇(now P)) b := by
  suffices ∃ b : Behavior σ, Spec init next b ∧ ∃ n, ∀ i, n ≤ i → b i = s by
    obtain ⟨b, hb, n, hn⟩ := this
    exact ⟨b, hb, n, by simpa [now, hn n (Nat.le_refl n)] using hp⟩
  clear hp
  induction r with
  | @start s h => exact ⟨fun _ => s, ⟨h, fun _ => .inr rfl⟩, 0, fun _ _ => rfl⟩
  | @step s t _ h ih =>
    obtain ⟨b, ⟨h0, hb⟩, n, hn⟩ := ih
    refine ⟨fun i => if i ≤ n then b i else t, ⟨h0, fun i => ?_⟩, n + 1, fun i hi => ?_⟩
    · show next (if i ≤ n then b i else t) (if i + 1 ≤ n then b (i + 1) else t) ∨
        (if i + 1 ≤ n then b (i + 1) else t) = if i ≤ n then b i else t
      by_cases h1 : i + 1 ≤ n
      · rw [ite_eq_left h1, ite_eq_left (Nat.le_of_succ_le h1)]
        exact hb i
      · rw [ite_eq_right h1]
        by_cases h2 : i ≤ n
        · rw [ite_eq_left h2, hn i (by omega)]
          exact .inl h
        · exact .inr (ite_eq_right h2).symm
    · exact ite_eq_right (by omega)

end LRHI.Temporal
