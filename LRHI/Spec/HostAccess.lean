module

public import LRHI.Spec.Lifetime

/-!
# CPU access to buffers

In the lifetime model a CPU access requires `Uses.idle` on every queue. `LRHI.Device` checks
completion against device-wide points. This models the exclusion rule for a buffer mapped
throughout its lifetime.

The state is that of `LRHI.Spec.Lifetime`, with a history of the accesses. Any step of a lifetime
may come between two accesses.
-/

@[expose] public section

namespace LRHI.Spec.HostAccess

open Temporal

variable {τ β : Type} [DecidableEq τ] [Hashable τ]

/-- One access of the CPU, and how far the queues were at that moment. -/
structure Access (β : Type) where
  resource : β
  submitted : Clock
  completed : Clock

structure State (τ β : Type) [DecidableEq τ] [Hashable τ] where
  life : Lifetime.State τ β := {}
  /-- History: every access so far. -/
  accesses : List (Access β) := []

/-- The CPU reads or writes `x`. -/
inductive Touch (x : β) : State τ β → State τ β → Prop where
  | mk (s) (h : Handle τ) (opened : s.life.closed = false) (live : s.life.table.get? h = some x)
      (idle : s.life.uses.idle s.life.completed h = true) : Touch x s { s with
      accesses := ⟨x, s.life.submitted, s.life.completed⟩ :: s.accesses }

/-- Anything that `LRHI.Spec.Lifetime` allows. -/
inductive Live : State τ β → State τ β → Prop where
  | mk (s) (life : Lifetime.State τ β) (h : Lifetime.Next s.life life) : Live s { s with life }

def Init (s : State τ β) : Prop := s = {}

def Next (s t : State τ β) : Prop := (∃ x, Touch x s t) ∨ Live s t

/-- Without the accesses, a run is one of `LRHI.Spec.Lifetime`. So all of its theorems hold here. -/
theorem lifetime {b : Behavior (State τ β)} (h : Spec Init Next b) :
    Spec Lifetime.Init Lifetime.Next fun n => (b n).life := by
  have (s t : State τ β) (hn : Next s t ∨ t = s) : Lifetime.Next s.life t.life ∨ t.life = s.life := by
    rcases hn with (⟨x, ⟨⟩⟩ | ⟨_, h⟩) | rfl
    · exact .inr rfl
    · exact .inl h
    · exact .inr rfl
  exact ⟨congrArg State.life h.1, fun n => this _ _ (h.2 n)⟩

/-- **No CPU access in flight.** Whenever the CPU touches a buffer, every submission that ever used
the buffer is finished, on every queue. -/
theorem never_host_access_in_flight {b : Behavior (State τ β)} (h : Spec Init Next b) (x : β) :
    (□(step fun s t => Touch x s t → s.life.Finished x s.life.completed)) b := by
  have (s t : State τ β) (ht : Touch x s t) : ∃ h, s.life.table.get? h = some x ∧
      s.life.uses.idle s.life.completed h = true := by
    cases ht with | mk h _ live idle => exact ⟨h, live, idle⟩
  intro n ht
  obtain ⟨g, live, idle⟩ := this _ _ ht
  exact (Lifetime.last_use_exact (lifetime h) n g x live _).1 idle

/-- **No access is refused without a reason.** The check passes as soon as the last submission that
used the buffer is finished, whatever else the queues are doing. -/
theorem idle_exact {b : Behavior (State τ β)} (h : Spec Init Next b) :
    (□(now fun s => ∀ h x, s.life.table.get? h = some x →
      (s.life.uses.idle s.life.completed h = true ↔ s.life.Finished x s.life.completed))) b :=
  fun n g x live => Lifetime.last_use_exact (lifetime h) n g x live _

private structure Inv (s : State τ β) : Prop where
  submitted_le : ∀ a ∈ s.accesses, a.submitted.le s.life.submitted = true
  ordered : ∀ a ∈ s.accesses, ∀ q n, (q, n, a.resource) ∈ s.life.log →
    n ≤ a.completed.get q ∨ a.submitted.get q < n

/-- Submissions only add to the log, with values that are new on their queue. -/
private theorem log_grows {s t : Lifetime.State τ β} (h : Lifetime.Next s t) :
    s.submitted.le t.submitted = true ∧
      ∀ u ∈ t.log, u ∈ s.log ∨ s.submitted.get u.1 < u.2.1 := by
  rcases h with h | h | ⟨q, h⟩ | h | h | h | h <;> cases h
  case inr.inl.mk q n used opened live later =>
    refine ⟨Clock.le_iff.2 fun r => ?_, fun u hu => ?_⟩
    · rw [Clock.get_set]
      split
      · rename_i he; exact he ▸ Nat.le_of_lt later
      · exact Nat.le_refl _
    · rcases List.mem_append.1 hu with hu | hu
      · obtain ⟨x, _, rfl⟩ := List.mem_map.1 hu
        exact .inr later
      · exact .inl hu
  all_goals exact ⟨Clock.le_refl _, fun _ => .inl⟩

/-- **CPU and GPU take turns.** At all times, every access so far and every use of the same buffer
were in order: the use had finished before the access, or was submitted after it. -/
theorem host_access_ordered {b : Behavior (State τ β)} (h : Spec Init Next b) :
    (□(now fun s => ∀ a ∈ s.accesses, ∀ q n, (q, n, a.resource) ∈ s.life.log →
      n ≤ a.completed.get q ∨ a.submitted.get q < n)) b := by
  suffices (□(now Inv)) b from fun n => (this n).ordered
  intro n
  induction n with
  | zero =>
    have h0 : b 0 = {} := h.1
    simp only [now, Behavior.drop_apply, h0]
    exact ⟨by simp, by simp⟩
  | succ n ih =>
    have hexact : ∀ g x, (b n).life.table.get? g = some x →
      ∀ c, ((b n).life.uses.last g).le c = true ↔ (b n).life.Finished x c :=
        Lifetime.last_use_exact (lifetime h) n
    have hn := h.2 n
    simp only [now, step, Behavior.drop_apply, Nat.add_zero] at ih hn ⊢
    generalize b n = s at ih hn hexact
    generalize b (n + 1) = t at hn ⊢
    rcases hn with (⟨x, ⟨g, _, live, idle⟩⟩ | ⟨life, hl⟩) | hn
    · refine ⟨fun a ha => ?_, fun a ha q m hu => ?_⟩ <;> rcases List.mem_cons.1 ha with rfl | ha
      · exact Clock.le_refl _
      · exact ih.submitted_le a ha
      · exact .inl ((hexact g x live _).1 idle q m hu)
      · exact ih.ordered a ha q m hu
    · obtain ⟨hs, hlog⟩ := log_grows hl
      refine ⟨fun a ha => Clock.le_trans (ih.submitted_le a ha) hs, fun a ha q m hu => ?_⟩
      rcases hlog _ hu with hu | hu
      · exact ih.ordered a ha q m hu
      · exact .inr (Nat.lt_of_le_of_lt (Clock.le_iff.1 (ih.submitted_le a ha) q) hu)
    · exact hn ▸ ih

/-- The CPU reads or writes `x` without a look at the queues. -/
inductive TouchUnchecked (x : β) : State τ β → State τ β → Prop where
  | mk (s) (h : Handle τ) (opened : s.life.closed = false) (live : s.life.table.get? h = some x) :
      TouchUnchecked x s { s with
        accesses := ⟨x, s.life.submitted, s.life.completed⟩ :: s.accesses }

/-- **The check is needed.** Without it the CPU can touch a buffer while a submission uses it,
whichever queue that is on, against `host_access_ordered`. -/
theorem unchecked_access_in_flight (q : Queue) (x : β) : ∃ b : Behavior (State τ β),
    Spec Init (fun s t => Next s t ∨ TouchUnchecked x s t) b ∧
      (◇(now fun s => ∃ a ∈ s.accesses, ∃ n, (q, n, a.resource) ∈ s.life.log ∧
        a.completed.get q < n ∧ n ≤ a.submitted.get q)) b := by
  obtain ⟨l, h, r, opened, live, n, hu, h1, h2⟩ := Lifetime.reach_in_use (τ := τ) q x
  have r : Reach Init Next ({ life := l } : State τ β) := by
    clear opened live hu h1 h2
    induction r with
    | start h0 => exact .start (congrArg (State.mk · []) h0)
    | step _ hn ih => exact .step ih (.inr (.mk _ _ hn))
  exact Reach.behavior (.step (r.mono fun _ _ => .inl) (.inr (.mk _ h opened live)))
    ⟨_, .head _, n, hu, h1, h2⟩

end LRHI.Spec.HostAccess
