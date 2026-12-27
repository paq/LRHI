module

public import LRHI.Core.Queue

/-!
# What is finished when a submission is

In the per-queue model a submission takes the next value of its queue's timeline and may wait for other
timelines. `Synced` says which work it can rely on. `Stamp.next` chooses the waits of a submission
and computes its clock, which has one number for each queue. Three things are proved of it:

- A submission waits only for earlier ones, so the queues can always go on (`Log.no_deadlock`).
- The clock is exact: it names all that is finished whenever the submission is, and nothing else
  (`Log.finished_iff`, `Log.synced_iff`).
- There is at most one wait for each other queue, and none can be left out (`Log.waits_distinct`,
  `Log.waits_needed`).

Trusted, not proved: that the queues of the native API behave as `Synced` says. For Vulkan this is
the chapter on semaphores. A signal with the stage `ALL_COMMANDS` covers every command that was
submitted to its queue before it, and a wait with that stage comes before every command of its own
submission and of all later ones on its queue. Both cover all memory accesses. On Direct3D 12 these
are `Signal` and `Wait` of a command queue, which act on the queue as a whole.
-/

@[expose] public section

namespace LRHI

/-- One value for each queue. -/
structure PerQueue (β : Type) where
  graphics : β
  compute : β
  copy : β
  deriving Repr, DecidableEq, Inhabited

namespace PerQueue

variable {β : Type}

def get (x : PerQueue β) : Queue → β
  | .graphics => x.graphics
  | .compute => x.compute
  | .copy => x.copy

def build (f : Queue → β) : PerQueue β := ⟨f .graphics, f .compute, f .copy⟩

/-- Change all three. If nothing else refers to `x`, `f` gets each value to itself and can change it in place. -/
@[inline] def map {γ : Type} (f : Queue → β → γ) : PerQueue β → PerQueue γ
  | ⟨g, c, p⟩ => ⟨f .graphics g, f .compute c, f .copy p⟩

def set (x : PerQueue β) (q : Queue) (v : β) : PerQueue β := build fun r => if r = q then v else x.get r

theorem get_build (f : Queue → β) (q : Queue) : (build f).get q = f q := by cases q <;> rfl

theorem get_map {γ : Type} (f : Queue → β → γ) (x : PerQueue β) (q : Queue) : (x.map f).get q = f q (x.get q) := by
  cases q <;> rfl

theorem get_set (x : PerQueue β) (q r : Queue) (v : β) :
    (x.set q v).get r = if r = q then v else x.get r := get_build _ r

end PerQueue

/-- The other two queues. -/
def Queue.others : Queue → Queue × Queue
  | .graphics => (.compute, .copy)
  | .compute => (.graphics, .copy)
  | .copy => (.graphics, .compute)

theorem Queue.others_spec (q : Queue) : q.others.1 ≠ q ∧ q.others.2 ≠ q ∧ q.others.1 ≠ q.others.2 ∧
    ∀ r, r = q ∨ r = q.others.1 ∨ r = q.others.2 := by
  cases q <;> refine ⟨by decide, by decide, by decide, fun r => ?_⟩ <;> cases r <;> decide

/-- A value on the timeline of a queue. The first submission of each queue signals 1. -/
abbrev QueuePoint := Queue × Nat

/-- What orders a submission among the others. On Vulkan it is one `vkQueueSubmit2`: for each
`(r, n)` in `waits` it waits until the timeline semaphore of queue `r` has reached `n`, and at the
end it signals `value` on that of its own queue. -/
structure Stamp where
  queue : Queue
  waits : List QueuePoint
  /-- For each queue, the last submission that is finished whenever this one is. -/
  clock : Clock
  deriving Repr, DecidableEq, Inhabited

namespace Stamp

/-- What the submission signals on the timeline of its queue. -/
def value (s : Stamp) : Nat := s.clock.get s.queue

def point (s : Stamp) : QueuePoint := (s.queue, s.value)

/-- Wait for the submission on `r` with the clock `need`, unless `clock` has it already. -/
def await (r : Queue) (need clock : Clock) (waits : List QueuePoint) : Clock × List QueuePoint :=
  if need.get r ≤ clock.get r then (clock, waits) else (clock.join need, (r, need.get r) :: waits)

/-- The next submission on `q`. `last` is the clock of the one before it on `q`, and `needs` has for
each other queue the clock of a submission that it must come after, or `{}`. -/
def next (last : Clock) (q : Queue) (needs : PerQueue Clock) : Stamp :=
  let (a, b) := q.others
  -- A submission that waits for the other one comes first, which may save the second wait.
  let (a, b) := if (needs.get a).get a ≤ (needs.get b).get a then (b, a) else (a, b)
  let (clock, waits) := await a (needs.get a) last []
  let (clock, waits) := await b (needs.get b) clock waits
  { queue := q, waits, clock := clock.set q (last.get q + 1) }

end Stamp

/-! ## The order of submissions -/

/--
Everything submitted up to the point `p` is finished, and all its writes are visible, before any
command at the point `q` or later on that queue starts.

There is one way to get this: a submission `s` waits for a semaphore. The wait covers its whole
queue up to the value `w.2`, and holds for `s` and for everything after `s` on the same queue.
Submission order on one queue is not enough by itself. There, barriers are needed.
-/
inductive Synced (log : List Stamp) : QueuePoint → QueuePoint → Prop where
  | wait {s w m n} (hs : s ∈ log) (hw : w ∈ s.waits) (hm : m ≤ w.2) (hn : s.value ≤ n) :
      Synced log (w.1, m) (s.queue, n)
  | trans {p q r} (h : Synced log p q) (k : Synced log q r) : Synced log p r

/-- Values that the timelines can have at one moment: a submission is finished only if everything
that it waits for is. -/
def Possible (log : List Stamp) (done : Clock) : Prop :=
  ∀ s ∈ log, s.value ≤ done.get s.queue → ∀ w ∈ s.waits, w.2 ≤ done.get w.1

instance (log : List Stamp) (done : Clock) : Decidable (Possible log done) :=
  inferInstanceAs <| Decidable <|
    ∀ s ∈ log, s.value ≤ done.get s.queue → ∀ w ∈ s.waits, w.2 ≤ done.get w.1

/-- The clock of the last submission on `q`. Logs have the newest submission first. -/
def newest : List Stamp → Queue → Clock
  | [], _ => {}
  | s :: log, q => if s.queue = q then s.clock else newest log q

/-- The submissions that a new one must come after are in the log. -/
def Known (log : List Stamp) (needs : PerQueue Clock) : Prop :=
  ∀ r, needs.get r = {} ∨ ∃ s ∈ log, s.queue = r ∧ s.clock = needs.get r

/-- A log that `Stamp.next` made. -/
inductive Log : List Stamp → Prop where
  | nil : Log []
  | next {log q needs} (h : Log log) (known : Known log needs) :
      Log (Stamp.next (newest log q) q needs :: log)

section Order

variable {log : List Stamp} {p q : QueuePoint}

theorem Synced.mono {log' : List Stamp} (h : Synced log p q) (sub : ∀ s ∈ log, s ∈ log') :
    Synced log' p q := by
  induction h with
  | wait hs hw hm hn => exact .wait (sub _ hs) hw hm hn
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

/-- Everything later on the queue comes after it as well. -/
theorem Synced.later (h : Synced log p q) : ∀ {n : Nat}, q.2 ≤ n → Synced log p (q.1, n) := by
  induction h with
  | wait hs hw hm hn => exact fun h => .wait hs hw hm (Nat.le_trans hn h)
  | trans h _ _ ih => exact fun hn => h.trans (ih hn)

/-- So does everything before it on the queue of the earlier point. -/
theorem Synced.earlier (h : Synced log p q) : ∀ {m : Nat}, m ≤ p.2 → Synced log (p.1, m) q := by
  induction h with
  | @wait _ w _ _ hs hw hm hn => exact fun h => .wait (w := w) hs hw (Nat.le_trans h hm) hn
  | trans _ k ih _ => exact fun hm => (ih hm).trans k

theorem Synced.finished {done : Clock} (h : Synced log p q) (hd : Possible log done) :
    q.2 ≤ done.get q.1 → p.2 ≤ done.get p.1 := by
  induction h with
  | wait hs hw hm hn => exact fun h => Nat.le_trans hm (hd _ hs (Nat.le_trans hn h) _ hw)
  | trans _ _ ih1 ih2 => exact fun h => ih1 (ih2 h)

end Order

/-! ## What `Stamp.next` returns -/

namespace Stamp


/-- The facts that the proofs use. `reached` is the clock without the new submission itself. -/
private structure Facts (last : Clock) (q : Queue) (needs : PerQueue Clock) (s : Stamp) : Prop where
  queue : s.queue = q
  value : s.value = last.get q + 1
  /-- Each wait is for what `needs` has, and the queue has not waited for it before. -/
  wait : ∀ w ∈ s.waits, w.1 ≠ q ∧ w.2 = (needs.get w.1).get w.1 ∧ last.get w.1 < w.2
  /-- The clock has nothing but what was waited for, and all of that. -/
  reached : ∀ r, r ≠ q → ∀ m, m ≤ s.clock.get r ↔
    m ≤ last.get r ∨ ∃ w ∈ s.waits, m ≤ (needs.get w.1).get r
  covers : ∀ r, r ≠ q → (needs.get r).get r ≤ s.clock.get r
  independent : s.waits.Pairwise fun v w =>
    v.1 ≠ w.1 ∧ ¬ v.2 ≤ (needs.get w.1).get v.1 ∧ ¬ w.2 ≤ (needs.get v.1).get w.1

private theorem facts_pair {last : Clock} {q a b : Queue} {needs : PerQueue Clock} (ha : a ≠ q)
    (hb : b ≠ q) (hab : a ≠ b) (all : ∀ r, r = q ∨ r = a ∨ r = b)
    (order : ¬ (needs.get a).get a ≤ (needs.get b).get a ∨
      (needs.get b).get b ≤ (needs.get a).get b) :
    Facts last q needs
      { queue := q
        waits := (await b (needs.get b) (await a (needs.get a) last []).1
          (await a (needs.get a) last []).2).2
        clock := (await b (needs.get b) (await a (needs.get a) last []).1
          (await a (needs.get a) last []).2).1.set q (last.get q + 1) } := by
  have hba : b ≠ a := fun h => hab h.symm
  have clock : ∀ (c : Clock) (n : Nat) r, r ≠ q → (c.set q n).get r = c.get r := fun c n r hr => by
    rw [Clock.get_set, ite_eq_right fun h => hr h.symm]
  constructor
  · rfl
  · simp [value, Clock.get_set]
  · intro w hw
    unfold await at hw
    split at hw <;> split at hw <;> simp at hw <;> rename_i h1 h2 <;> dsimp only at h2
    · subst hw; exact ⟨hb, rfl, by simp only; omega⟩
    · subst hw; exact ⟨ha, rfl, by simp only; omega⟩
    · rcases hw with rfl | rfl
      · refine ⟨hb, rfl, ?_⟩
        rw [Clock.get_join] at h2; simp only; omega
      · exact ⟨ha, rfl, by simp only; omega⟩
  · intro r hr m
    simp only [clock _ _ r hr]
    unfold await
    split <;> split <;> simp only [Clock.get_join, List.mem_cons, List.not_mem_nil, or_false,
      exists_eq_or_imp, exists_eq_left, false_and, exists_false] <;> omega
  · intro r hr
    simp only [clock _ _ r hr]
    rcases all r with rfl | rfl | rfl
    · exact absurd rfl hr
    · unfold await; split <;> split <;> simp only [Clock.get_join] <;> omega
    · unfold await; split <;> split <;> simp only [Clock.get_join] at * <;> omega
  · unfold await
    split <;> split <;> simp only [List.pairwise_cons, List.Pairwise.nil, List.not_mem_nil,
      false_implies, implies_true, and_self, List.mem_singleton, forall_eq]
    rename_i h1 h2
    rw [Clock.get_join] at h2
    refine ⟨⟨hba, ?_, ?_⟩, trivial⟩
    · omega
    · rcases order with h | h
      · exact h
      · omega

private theorem facts (last : Clock) (q : Queue) (needs : PerQueue Clock) :
    Facts last q needs (next last q needs) := by
  obtain ⟨h1, h2, h3, h4⟩ := q.others_spec
  unfold next
  generalize q.others = o at *
  obtain ⟨a, b⟩ := o
  dsimp only at *
  by_cases h : (needs.get a).get a ≤ (needs.get b).get a
  · simp only [h, ite_true]
    exact facts_pair h2 h1 (Ne.symm h3) (fun r => (h4 r).imp id Or.symm) (.inr h)
  · simp only [h, ite_false]
    exact facts_pair h1 h2 h3 h4 (.inl h)

theorem next_queue (last : Clock) (q : Queue) (needs : PerQueue Clock) : (next last q needs).queue = q :=
  (facts last q needs).queue

theorem next_value (last : Clock) (q : Queue) (needs : PerQueue Clock) :
    (next last q needs).value = last.get q + 1 := (facts last q needs).value

/-- The clock covers every submission that was asked for. -/
theorem next_covers (last : Clock) {q r : Queue} (needs : PerQueue Clock) (h : r ≠ q) :
    (needs.get r).get r ≤ (next last q needs).clock.get r := (facts last q needs).covers r h

end Stamp

/-! ## What holds for a whole log -/

namespace Log

variable {log : List Stamp} {s t : Stamp}

private theorem clock_empty (r : Queue) : ({} : Clock).get r = 0 := Clock.get_zero r

/-- What was true of the log when `log` was all of it stays true. -/
theorem older : ∀ {newer : List Stamp}, Log (newer ++ log) → Log log
  | [], h => h
  | _ :: _, .next h _ => older h

/-- **At most one wait for each other queue**, and none for the queue itself. -/
theorem waits_distinct (h : Log log) (hs : s ∈ log) :
    (s.waits.map (·.1)).Nodup ∧ ∀ w ∈ s.waits, w.1 ≠ s.queue := by
  induction h with
  | nil => cases hs
  | @next log q needs h known ih =>
    rcases List.mem_cons.1 hs with rfl | hs
    · have f := Stamp.facts (newest log q) q needs
      exact ⟨List.pairwise_map.2 (f.independent.imp fun h => h.1), fun w hw => by
        rw [f.queue]; exact (f.wait w hw).1⟩
    · exact ih hs

/-- The clock of the last submission is that of a submission, if there is one. -/
private theorem newest_mem (log : List Stamp) (q : Queue) :
    newest log q = {} ∨ ∃ s ∈ log, s.queue = q ∧ s.clock = newest log q := by
  induction log with
  | nil => exact .inl rfl
  | cons s log ih =>
    unfold newest
    split
    · exact .inr ⟨s, .head _, ‹_›, rfl⟩
    · exact ih.imp id fun ⟨s, hs, h⟩ => ⟨s, .tail _ hs, h⟩

/-- No clock is ahead of what has been submitted. -/
theorem le_newest (h : Log log) : ∀ s ∈ log, ∀ r, s.clock.get r ≤ (newest log r).get r := by
  induction h with
  | nil => simp
  | @next log q needs h known ih =>
    have f := Stamp.facts (newest log q) q needs
    have known_le : ∀ r r', (needs.get r).get r' ≤ (newest log r').get r' := by
      intro r r'
      rcases known r with h | ⟨s, hs, _, h⟩
      · rw [h, clock_empty]; exact Nat.zero_le _
      · rw [← h]; exact ih s hs r'
    have last_le : ∀ r, (newest log q).get r ≤ (newest log r).get r := by
      intro r
      rcases newest_mem log q with h | ⟨s, hs, _, h⟩
      · rw [h, clock_empty]; exact Nat.zero_le _
      · rw [← h]; exact ih s hs r
    intro s hs r
    simp only [newest, f.queue]
    rcases List.mem_cons.1 hs with rfl | hs
    · split
      · exact Nat.le_refl _
      · rename_i hr
        rcases (f.reached r (Ne.symm hr) _).1 (Nat.le_refl _) with h | ⟨w, _, h⟩
        · exact Nat.le_trans h (last_le r)
        · exact Nat.le_trans h (known_le _ r)
    · split
      · rename_i hr; subst hr
        have h1 := f.value
        rw [Stamp.value, f.queue] at h1
        have := ih s hs q
        omega
      · exact ih s hs r

/-- Every value up to the last one belongs to a submission. -/
theorem exists_stamp (h : Log log) : ∀ (r : Queue) (n : Nat), 1 ≤ n → n ≤ (newest log r).get r →
    ∃ s ∈ log, s.queue = r ∧ s.value = n := by
  induction h with
  | nil => intro r n h1 h2; rw [newest, clock_empty] at h2; omega
  | @next log q needs h known ih =>
    have f := Stamp.facts (newest log q) q needs
    intro r n h1 h2
    simp only [newest, f.queue] at h2
    split at h2
    · rename_i hr; subst hr
      have h3 := f.value
      by_cases hn : n = (newest log q).get q + 1
      · exact ⟨_, .head _, f.queue, by rw [h3, hn]⟩
      · rw [Stamp.value, f.queue] at h3
        obtain ⟨s, hs, h⟩ := ih q n h1 (by omega)
        exact ⟨s, .tail _ hs, h⟩
    · obtain ⟨s, hs, h⟩ := ih r n h1 h2
      exact ⟨s, .tail _ hs, h⟩

theorem value_pos (h : Log log) : ∀ s ∈ log, 1 ≤ s.value := by
  induction h with
  | nil => simp
  | @next log q needs h known ih =>
    intro s hs
    rcases List.mem_cons.1 hs with rfl | hs
    · rw [Stamp.next_value]; omega
    · exact ih s hs

theorem value_le (h : Log log) (hs : s ∈ log) : s.value ≤ (newest log s.queue).get s.queue :=
  h.le_newest s hs _

/-- Whoever waits for a submission also has all that it waited for. -/
theorem clock_le (h : Log log) : ∀ s ∈ log, ∀ t ∈ log, t.value ≤ s.clock.get t.queue →
    ∀ r, t.clock.get r ≤ s.clock.get r := by
  induction h with
  | nil => simp
  | @next log q needs h known ih =>
    have f := Stamp.facts (newest log q) q needs
    have hv := f.value
    rw [Stamp.value, f.queue] at hv
    intro s hs t ht hle r
    rcases List.mem_cons.1 hs with rfl | hs <;> rcases List.mem_cons.1 ht with rfl | ht
    · exact Nat.le_refl _
    · have hqueue := h.le_newest t ht
      -- What the new submission has of `t`'s queue comes from one of these.
      have below : ∀ c : Clock, (c = {} ∨ ∃ s ∈ log, s.clock = c) → t.value ≤ c.get t.queue →
          t.clock.get r ≤ c.get r := by
        rintro c (rfl | ⟨s, hs, rfl⟩) hc
        · rw [clock_empty] at hc
          have := h.value_pos t ht; omega
        · exact ih s hs t ht hc r
      have viaLast : t.value ≤ (newest log q).get t.queue → t.clock.get r ≤ (newest log q).get r :=
        below _ ((newest_mem log q).imp id fun ⟨s, hs, _, h⟩ => ⟨s, hs, h⟩)
      have viaNeeds : ∀ r', t.value ≤ (needs.get r').get t.queue →
          t.clock.get r ≤ (needs.get r').get r := fun r' =>
        below _ ((known r').imp id fun ⟨s, hs, _, h⟩ => ⟨s, hs, h⟩)
      by_cases hr : r = q
      · subst hr; have := hqueue r; omega
      · refine (f.reached r hr _).2 ?_
        by_cases htq : t.queue = q
        · exact .inl (viaLast (htq ▸ h.value_le ht))
        · rcases (f.reached _ htq _).1 hle with h | ⟨w, hw, h⟩
          · exact .inl (viaLast h)
          · exact .inr ⟨w, hw, viaNeeds _ h⟩
    · have := h.le_newest s hs q
      rw [f.value, f.queue] at hle; omega
    · exact ih s hs t ht hle r

/-- **Every wait names an earlier submission.** -/
theorem waits_submitted (h : Log log) : ∀ {newer older : List Stamp} {s : Stamp},
    log = newer ++ s :: older → ∀ w ∈ s.waits, ∃ t ∈ older, t.point = w := by
  induction h with
  | nil => intro newer older s h; simp at h
  | @next log q needs h known ih =>
    have f := Stamp.facts (newest log q) q needs
    intro newer older s heq w hw
    cases newer with
    | cons _ newer => exact ih (List.cons.inj heq).2 w hw
    | nil =>
      obtain ⟨rfl, rfl⟩ := List.cons.inj heq
      obtain ⟨_, h2, h3⟩ := f.wait w hw
      rcases known w.1 with h | ⟨t, ht, h4, h5⟩
      · rw [h, clock_empty] at h2; omega
      · exact ⟨t, ht, Prod.ext h4 (by rw [h2, ← h5, ← h4]; rfl)⟩

private theorem wait_mem (h : Log log) (hs : s ∈ log) {w : QueuePoint} (hw : w ∈ s.waits) :
    ∃ t ∈ log, t.point = w := by
  obtain ⟨newer, older, rfl⟩ := List.append_of_mem hs
  obtain ⟨t, ht, h⟩ := h.waits_submitted rfl w hw
  exact ⟨t, by simp [ht], h⟩

/-- **There is no deadlock.** Whenever a submission is not finished yet, some queue can go on: the
next submission on it waits only for what is finished. -/
theorem no_deadlock (h : Log log) (done : Clock) (unfinished : ∃ s ∈ log, done.get s.queue < s.value) :
    ∃ s ∈ log, s.value = done.get s.queue + 1 ∧ ∀ w ∈ s.waits, w.2 ≤ done.get w.1 := by
  induction h with
  | nil => simp at unfinished
  | @next log q needs h known ih =>
    by_cases old : ∃ s ∈ log, done.get s.queue < s.value
    · obtain ⟨s, hs, h⟩ := ih old
      exact ⟨s, .tail _ hs, h⟩
    · have old : ∀ s ∈ log, s.value ≤ done.get s.queue := fun s hs =>
        Nat.le_of_not_lt fun h => old ⟨s, hs, h⟩
      obtain ⟨s, hs, hlt⟩ := unfinished
      rcases List.mem_cons.1 hs with rfl | hs
      · refine ⟨_, .head _, ?_, fun w hw => ?_⟩
        · rw [Stamp.next_queue, Stamp.next_value] at *
          have : (newest log q).get q ≤ done.get q := by
            rcases newest_mem log q with h | ⟨s, hs, hq, h⟩
            · rw [h, clock_empty]; exact Nat.zero_le _
            · have := old s hs
              rw [Stamp.value, hq, h] at this; exact this
          omega
        · obtain ⟨t, ht, rfl⟩ := (Log.next h known).waits_submitted (newer := []) rfl w hw
          exact old t ht
      · exact absurd (old s hs) (Nat.not_le.2 hlt)

private theorem wait_le_clock (h : Log log) : ∀ s ∈ log, ∀ w ∈ s.waits, w.2 ≤ s.clock.get w.1 := by
  induction h with
  | nil => simp
  | @next log q needs h known ih =>
    have f := Stamp.facts (newest log q) q needs
    intro s hs w hw
    rcases List.mem_cons.1 hs with rfl | hs
    · obtain ⟨h1, h2, _⟩ := f.wait w hw
      rw [h2]; exact f.covers _ h1
    · exact ih s hs w hw

/-- What the clock names comes before the submission: earlier on its own queue, or through a wait. -/
private theorem synced_of_le (h : Log log) : ∀ s ∈ log, ∀ (r : Queue) (m : Nat), 1 ≤ m →
    m ≤ s.clock.get r → r = s.queue ∨ Synced log (r, m) s.point := by
  induction h with
  | nil => simp
  | @next log q needs h known ih =>
    have f := Stamp.facts (newest log q) q needs
    intro s hs r m hm hle
    rcases List.mem_cons.1 hs with rfl | hs
    · refine Classical.or_iff_not_imp_left.2 fun hr => ?_
      rw [f.queue] at hr
      rcases (f.reached r hr m).1 hle with h1 | ⟨w, hw, h1⟩
      · rcases newest_mem log q with h2 | ⟨t, ht, hq, h2⟩
        · rw [h2, clock_empty] at h1; omega
        · rcases ih t ht r m hm (h2 ▸ h1) with h3 | h3
          · exact absurd (h3.trans hq) hr
          · have hle : t.value ≤ (Stamp.next (newest log q) q needs).value := by
              rw [f.value, ← hq]; exact Nat.le_succ_of_le (h.value_le ht)
            have h4 : Synced (Stamp.next (newest log q) q needs :: log) (r, m) t.point :=
              h3.mono fun _ h => .tail _ h
            have h5 := h4.later hle
            rwa [show t.point.1 = (Stamp.next (newest log q) q needs).queue from hq.trans f.queue.symm]
              at h5
      · obtain ⟨_, h2, h3⟩ := f.wait w hw
        have wait : ∀ m', m' ≤ w.2 → Synced (Stamp.next (newest log q) q needs :: log) (w.1, m')
            (Stamp.next (newest log q) q needs).point := fun m' hm' =>
          .wait (.head _) hw hm' (Nat.le_refl _)
        rcases known w.1 with h4 | ⟨t, ht, hq, h4⟩
        · rw [h4, clock_empty] at h1; omega
        · rcases ih t ht r m hm (h4 ▸ h1) with h5 | h5
          · have : r = w.1 := h5.trans hq
            subst this
            exact wait m (h2 ▸ h1)
          · have hp : t.point = (w.1, w.2) := Prod.ext hq (by rw [h2, ← h4, ← hq]; rfl)
            exact (hp ▸ h5.mono fun _ h => .tail _ h).trans (wait _ (Nat.le_refl _))
    · exact (ih s hs r m hm hle).imp id fun h => h.mono fun _ h => .tail _ h

/-- The clock of a submission is itself a possible state. -/
private theorem clock_possible (h : Log log) (hs : s ∈ log) : Possible log s.clock :=
  fun t ht hle w hw => Nat.le_trans (h.wait_le_clock t ht w hw) (h.clock_le s hs t ht hle w.1)

/-- **The clock is exact.** The point `m` of queue `r` is finished whenever the submission `s` is,
exactly if `m` is at most the entry for `r` in the clock of `s`. -/
theorem finished_iff (h : Log log) (hs : s ∈ log) (r : Queue) (m : Nat) :
    m ≤ s.clock.get r ↔
      ∀ done, Possible log done → s.value ≤ done.get s.queue → m ≤ done.get r := by
  refine ⟨fun hle done hd hsd => ?_, fun h' => h' _ (h.clock_possible hs) (Nat.le_refl _)⟩
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact Nat.zero_le _
  rcases h.synced_of_le s hs r m hm hle with rfl | h'
  · exact Nat.le_trans hle hsd
  · exact h'.finished hd hsd

/-- **And it tells what a submission can rely on.** For another queue, being in the clock means the
same as being ordered through a wait. -/
theorem synced_iff (h : Log log) (hs : s ∈ log) {r : Queue} (hr : r ≠ s.queue) {m : Nat} (hm : 1 ≤ m) :
    Synced log (r, m) s.point ↔ m ≤ s.clock.get r :=
  ⟨fun h' => h'.finished (h.clock_possible hs) (Nat.le_refl _),
   fun hle => (h.synced_of_le s hs r m hm hle).resolve_left hr⟩

/-- **No wait can be left out.** What a submission waits for is not covered by the waits before it on
its queue, nor by another wait of its own. `Log.older` gives this for every submission of a log. -/
theorem waits_needed (h : Log (s :: log)) {w : QueuePoint} (hw : w ∈ s.waits) :
    ¬ Synced log w (s.queue, s.value - 1) ∧ ∀ v ∈ s.waits, v ≠ w → ¬ Synced log w v := by
  generalize hl : s :: log = l at h
  cases h with
  | nil => cases hl
  | @next log q needs h known =>
    cases hl
    have f := Stamp.facts (newest log q) q needs
    have hwait := f.wait w hw
    have unsynced : ∀ (c : Clock) (p : QueuePoint), (c = {} ∨ ∃ t ∈ log, t.clock = c) →
        p.2 ≤ c.get p.1 → ¬ w.2 ≤ c.get w.1 → ¬ Synced log w p := by
      rintro c p (rfl | ⟨t, ht, rfl⟩) hp hn hs
      · exact hn (hs.finished (done := {}) (fun s hs hle => by
          have := h.value_pos s hs
          rw [clock_empty] at hle; omega) hp)
      · exact hn (hs.finished (h.clock_possible ht) hp)
    constructor
    · refine unsynced (newest log q) _ ((newest_mem log q).imp id fun ⟨t, ht, _, h⟩ => ⟨t, ht, h⟩) ?_
        (Nat.not_le.2 hwait.2.2)
      rw [f.value, f.queue]; exact Nat.le_refl _
    · intro v hv hne
      refine unsynced (needs.get v.1) v ((known v.1).imp id fun ⟨t, ht, _, h⟩ => ⟨t, ht, h⟩)
        (Nat.le_of_eq (f.wait v hv).2.1) ?_
      have key : ∀ (l : List QueuePoint), l.Pairwise (fun v w => v.1 ≠ w.1 ∧
          ¬ v.2 ≤ (needs.get w.1).get v.1 ∧ ¬ w.2 ≤ (needs.get v.1).get w.1) → w ∈ l → v ∈ l →
          ¬ w.2 ≤ (needs.get v.1).get w.1 := by
        intro l hl hw hv
        induction hl with
        | nil => cases hw
        | cons head _ ih =>
          rcases List.mem_cons.1 hw with h1 | h1 <;> rcases List.mem_cons.1 hv with h2 | h2
          · exact absurd (h2.trans h1.symm) hne
          · exact h1 ▸ (head _ h2).2.1
          · exact h2 ▸ (head _ h1).2.2
          · exact ih h1 h2
      exact key _ f.independent hw hv

/-- Whatever another submission waits for, directly or not, was submitted before the last one. -/
private theorem synced_le {p q : QueuePoint} (h : Log (s :: log)) (hs : Synced (s :: log) p q) :
    p.2 ≤ (newest log p.1).get p.1 := by
  have hl : Log log := by cases h; assumption
  induction hs with
  | @wait t w m n ht hw hm _ =>
    refine Nat.le_trans hm ?_
    obtain ⟨u, hu, rfl⟩ : ∃ u ∈ log, u.point = w := by
      rcases List.mem_cons.1 ht with rfl | ht
      · exact h.waits_submitted (newer := []) rfl w hw
      · exact hl.wait_mem ht hw
    exact hl.value_le hu
  | trans _ _ ih _ => exact ih

/-- **No submission waits for itself**, not even through others. -/
theorem irrefl (h : Log log) (hs : s ∈ log) : ¬ Synced log s.point s.point := by
  induction h with
  | nil => cases hs
  | @next log q needs h known ih =>
    intro hsync
    have hle := synced_le (h.next known) hsync
    have old : ∀ {p q'}, Synced (Stamp.next (newest log q) q needs :: log) p q' →
        q'.2 ≤ (newest log q'.1).get q'.1 → Synced log p q' := by
      intro p q' hp
      induction hp with
      | @wait t w m n ht hw hm hn =>
        intro hq
        rcases List.mem_cons.1 ht with rfl | ht
        · rw [Stamp.next_value] at hn
          rw [Stamp.next_queue] at hq
          simp only at hq; omega
        · exact .wait ht hw hm hn
      | trans hp hq ih1 ih2 => exact fun hr => (ih1 (synced_le (h.next known) hq)).trans (ih2 hr)
    rcases List.mem_cons.1 hs with rfl | hs
    · simp only [Stamp.point, Stamp.next_value, Stamp.next_queue] at hle; omega
    · exact ih hs (old hsync hle)

end Log

end LRHI
