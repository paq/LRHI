module


/-!
# Linear temporal logic over infinite behaviours

This is a shallow embedding of the fragment of TLA that LRHI's specifications need. A
temporal formula is a predicate on behaviours, so Lean's own logic supplies the
connectives, and only `□`, `◇`, `⇝` and weak fairness are defined here.

TLC checks such formulas on small finite instances. Here they are proved, for any number
of resources and submissions, about the functions that the library runs.
-/

@[expose] public section

namespace LRHI.Temporal

/-- An infinite sequence of states. -/
def Behavior (σ : Type) := Nat → σ

/-- The behaviour from step `n` on. -/
def Behavior.drop {σ : Type} (b : Behavior σ) (n : Nat) : Behavior σ := fun i => b (n + i)

abbrev Formula (σ : Type) := Behavior σ → Prop

variable {σ : Type}

/-- `P` holds in the first state. -/
def now (P : σ → Prop) : Formula σ := fun b => P (b 0)

/-- The first step is an `A` step. -/
def step (A : σ → σ → Prop) : Formula σ := fun b => A (b 0) (b 1)

/-- `p` holds from every step on. -/
def always (p : Formula σ) : Formula σ := fun b => ∀ n, p (b.drop n)

/-- `p` holds from some step on. -/
def eventually (p : Formula σ) : Formula σ := fun b => ∃ n, p (b.drop n)

@[inherit_doc] scoped prefix:max "□" => always
@[inherit_doc] scoped prefix:max "◇" => eventually

/-- Whenever `p` holds, `q` holds then or later. -/
def leadsTo (p q : Formula σ) : Formula σ := □ fun b => p b → (◇q) b

@[inherit_doc] scoped infix:50 " ⇝ " => leadsTo

/-- Some `A` step is possible from this state. -/
def Enabled (A : σ → σ → Prop) (s : σ) : Prop := ∃ t, A s t

/-- Weak fairness: an action that stays enabled is taken in the end. -/
def WF (A : σ → σ → Prop) : Formula σ := □ fun b => (□(now (Enabled A))) b → (◇(step A)) b

/-- `Init ∧ □[Next]`. A step may also leave the state as it is. -/
def Spec (init : σ → Prop) (next : σ → σ → Prop) : Formula σ :=
  fun b => init (b 0) ∧ (□(step fun s t => next s t ∨ t = s)) b

theorem Behavior.drop_drop (b : Behavior σ) (m n : Nat) : (b.drop m).drop n = b.drop (m + n) := by
  funext i; simp [drop, Nat.add_assoc]

@[simp] theorem Behavior.drop_apply (b : Behavior σ) (n i : Nat) : b.drop n i = b (n + i) := rfl

/-- An inductive invariant holds forever (TLA's rule INV1). -/
theorem invariant {init : σ → Prop} {next : σ → σ → Prop} {I : σ → Prop}
    (h0 : ∀ s, init s → I s) (hs : ∀ s t, I s → next s t → I t) {b : Behavior σ}
    (h : Spec init next b) : (□(now I)) b := by
  intro n
  induction n with
  | zero => exact h0 _ h.1
  | succ n ih =>
    rcases h.2 n with hn | hn
    · exact hs _ _ ih hn
    · simp only [now, Behavior.drop_apply, Nat.add_zero] at ih hn ⊢
      rw [hn]; exact ih

theorem leadsTo_trans {p q r : Formula σ} {b : Behavior σ} (h1 : (p ⇝ q) b) (h2 : (q ⇝ r) b) :
    (p ⇝ r) b := by
  intro n hp
  obtain ⟨i, hi⟩ := h1 n hp
  rw [Behavior.drop_drop] at hi
  obtain ⟨j, hj⟩ := h2 _ hi
  exact ⟨i + j, by simpa [Behavior.drop_drop, Nat.add_assoc] using hj⟩

/--
Progress from weak fairness (TLA's rule WF1). While `P` holds, every step keeps `P` or
reaches `Q`, an `A` step reaches `Q`, and `A` is enabled. Then `P` leads to `Q`.
-/
theorem wf1 {next A : σ → σ → Prop} {P Q : σ → Prop} {b : Behavior σ}
    (hnext : (□(step fun s t => next s t ∨ t = s)) b) (hwf : WF A b)
    (hstay : ∀ s t, P s → next s t → P t ∨ Q t)
    (hgo : ∀ s t, P s → A s t → Q t)
    (hen : ∀ s, P s → Enabled A s) : (now P ⇝ now Q) b := by
  intro n hp
  apply Classical.byContradiction
  intro hnq
  have hQ : ∀ i, ¬ Q (b (n + i)) := fun i hq => hnq ⟨i, by simpa [now] using hq⟩
  have hP : ∀ i, P (b (n + i)) := by
    intro i
    induction i with
    | zero => exact hp
    | succ i ih =>
      rcases hnext (n + i) with h | h
      · rcases hstay _ _ (by simpa using ih) h with h | h
        · simpa [Nat.add_assoc] using h
        · exact absurd (by simpa [Nat.add_assoc] using h) (hQ (i + 1))
      · simp only [Behavior.drop_apply, Nat.add_zero] at h
        rw [← Nat.add_assoc, h]; exact ih
  obtain ⟨i, hi⟩ := hwf n fun i => by
    simpa [now, Behavior.drop_drop] using hen _ (hP i)
  have hi : A (b (n + i)) (b (n + (i + 1))) := by
    simpa [step, Behavior.drop_drop, Nat.add_assoc] using hi
  exact hQ (i + 1) (hgo _ _ (hP i) hi)

end LRHI.Temporal
