module

public import Std.Data.HashSet
public import Std.Data.HashSet.Lemmas
public import LRHI.Core.Race

/-!
# Fewer barrier batches

`plan` puts the barriers of a step right before it, so a program gets a batch (one native barrier
call) for almost every step that needs one. A barrier may go anywhere after the last step that
touched its cell. `gather` uses that room: it moves a batch back into the one before it, when no
step in between touches any of its cells.

It never adds or changes a barrier, and every cell sees the same accesses and barriers in the same
order (`gather_trace`). All that is proved of `plan` therefore holds for the result as well: it
breaks no hazard rule (`gather_sound`) and has no race (`planGrouped_raceFree`).

Moving a barrier back can also make a step wait that did not have to. Whether fewer batches take
less time is a question for a measurement, not for a proof.
-/

@[expose] public section

namespace LRHI

open Race

variable {κ α : Type} [BEq κ] [LawfulBEq κ] [Hashable κ] [LawfulHashable κ]

/-- The number of barrier batches: `vkCmdPipelineBarrier2` or `Barrier` calls. -/
def batches : List (Op κ α) → Nat
  | [] => 0
  | .barriers _ :: ops => batches ops + 1
  | .step _ :: ops => batches ops

namespace Gather

/-- A batch that may still grow, and the steps after it, both newest first. -/
def close (held : List (κ × Barrier)) (since : List (Step κ α)) (ops : List (Op κ α)) : List (Op κ α) :=
  let ops := since.foldl (fun ops st => .step st :: ops) ops
  if held.isEmpty then ops else .barriers held.reverse :: ops

/-- `touched` has the cells of the steps in `since`. -/
def go (held : List (κ × Barrier)) (since : List (Step κ α)) (touched : Std.HashSet κ) :
    List (Op κ α) → List (Op κ α)
  | [] => close held since []
  | .step st :: ops =>
    go held (st :: since) (st.accesses.foldl (fun t (k, _) => t.insert k) touched) ops
  | .barriers bs :: ops =>
    if !held.isEmpty && bs.all (fun (k, _) => !touched.contains k) then
      go (bs.reverse ++ held) since touched ops
    else close held since (go bs.reverse [] {} ops)

end Gather

/-- The same steps and barriers in fewer batches. Takes linear time. -/
def gather (ops : List (Op κ α)) : List (Op κ α) := Gather.go [] [] {} ops

omit [LawfulBEq κ] [LawfulHashable κ] [BEq κ] [Hashable κ] in
theorem batches_append (o1 o2 : List (Op κ α)) : batches (o1 ++ o2) = batches o1 + batches o2 := by
  induction o1 with
  | nil => simp [batches]
  | cons o o1 ih => cases o <;> simp [batches, ih, Nat.add_right_comm]

omit [LawfulBEq κ] [LawfulHashable κ] [BEq κ] [Hashable κ] in
theorem batches_steps (l : List (Step κ α)) : batches (l.map .step) = 0 := by
  induction l with
  | nil => rfl
  | cons st l ih => simpa [batches] using ih

namespace Gather

omit [LawfulBEq κ] [LawfulHashable κ] [BEq κ] [Hashable κ] in
theorem close_eq (held : List (κ × Barrier)) (since : List (Step κ α)) (ops : List (Op κ α)) :
    close held since ops =
      (if held.isEmpty then [] else [.barriers held.reverse]) ++ since.reverse.map .step ++ ops := by
  have : ∀ ops : List (Op κ α), since.foldl (fun ops st => .step st :: ops) ops =
      since.reverse.map .step ++ ops := by
    induction since with
    | nil => intro ops; rfl
    | cons st since ih => intro ops; rw [List.foldl_cons, ih]; simp
  unfold close
  split <;> simp [this]

omit [LawfulBEq κ] [Hashable κ] [LawfulHashable κ] in
theorem only_append (k : κ) (l m : List (κ × Event)) : only k (l ++ m) = only k l ++ only k m := by
  simp [only]

omit [Hashable κ] [LawfulHashable κ] in
theorem only_eq_nil {k : κ} {l : List (κ × Event)} (h : k ∉ l.map (·.1)) : only k l = [] := by
  simp only [only, List.filterMap_eq_nil_iff]
  rintro ⟨j, e⟩ hm
  have : j ≠ k := fun hj => h (hj ▸ List.mem_map_of_mem (f := (·.1)) hm)
  simp [this]

omit [LawfulBEq κ] [Hashable κ] [LawfulHashable κ] in
theorem trace_cons (k : κ) (op : Op κ α) (ops : List (Op κ α)) :
    trace k (op :: ops) = only k (flat op) ++ trace k ops := by
  simp [trace, only_append]

omit [LawfulBEq κ] [Hashable κ] [LawfulHashable κ] in
theorem trace_append (k : κ) (o1 o2 : List (Op κ α)) :
    trace k (o1 ++ o2) = trace k o1 ++ trace k o2 := by
  simp [trace, only_append]

omit [LawfulBEq κ] [Hashable κ] [LawfulHashable κ] in
theorem trace_close (k : κ) (held : List (κ × Barrier)) (since : List (Step κ α))
    (ops : List (Op κ α)) : trace k (close held since ops) =
      only k (flat (α := α) (.barriers held.reverse)) ++ trace k (since.reverse.map .step) ++
        trace k ops := by
  rw [close_eq, trace_append, trace_append]
  split
  · rename_i h
    simp [List.isEmpty_iff.1 h, trace, flat, only]
  · simp [trace]

theorem mem_touched (l : List (κ × Access)) (k : κ) : ∀ t : Std.HashSet κ,
    k ∈ l.foldl (fun t (k, _) => t.insert k) t ↔ k ∈ l.map (·.1) ∨ k ∈ t := by
  induction l with
  | nil => simp
  | cons p l ih =>
    intro t
    rw [List.foldl_cons, ih, Std.HashSet.mem_insert, List.map_cons, List.mem_cons, beq_iff_eq,
      @eq_comm _ p.1]
    exact or_left_comm.trans or_assoc.symm

/-- Every cell that a step in `since` touches is in `touched`. -/
def Covers (touched : Std.HashSet κ) (since : List (Step κ α)) : Prop :=
  ∀ st ∈ since, ∀ k ∈ st.accesses.map (·.1), k ∈ touched

omit [LawfulHashable κ] in
theorem trace_untouched {touched : Std.HashSet κ} {since : List (Step κ α)}
    (h : Covers touched since) {k : κ} (hk : k ∉ touched) :
    trace k (since.reverse.map .step) = [] := by
  refine only_eq_nil fun hm => hk ?_
  obtain ⟨⟨j, e⟩, hje, rfl⟩ := List.mem_map.1 hm
  obtain ⟨op, hop, hm⟩ := List.mem_flatMap.1 hje
  obtain ⟨st, hst, rfl⟩ := List.mem_map.1 hop
  simp only [flat, List.mem_map] at hm
  obtain ⟨p, hp, heq⟩ := hm
  exact h st (List.mem_reverse.1 hst) _ (List.mem_map.2 ⟨p, hp, congrArg (·.1) heq⟩)

theorem trace_go (k : κ) (ops : List (Op κ α)) : ∀ (held : List (κ × Barrier))
    (since : List (Step κ α)) (touched : Std.HashSet κ), Covers touched since →
    trace k (go held since touched ops) =
      only k (flat (α := α) (.barriers held.reverse)) ++ trace k (since.reverse.map .step) ++
        trace k ops := by
  induction ops with
  | nil => intro held since touched _; exact trace_close k held since []
  | cons op ops ih =>
    intro held since touched h
    cases op with
    | step st =>
      rw [go, ih _ _ _ ?_, trace_cons]
      · simp [trace, only_append]
      · intro s hs j hj
        rw [mem_touched]
        rcases List.mem_cons.1 hs with rfl | hs
        · exact .inl hj
        · exact .inr (h s hs j hj)
    | barriers bs =>
      rw [go]
      split
      · rename_i hc
        simp only [Bool.and_eq_true, List.all_eq_true] at hc
        rw [ih _ _ _ h, trace_cons]
        have hf : only k (flat (α := α) (.barriers (bs.reverse ++ held).reverse)) =
            only k (flat (α := α) (.barriers held.reverse)) ++ only k (flat (α := α) (.barriers bs)) := by
          simp [flat, only_append]
        rw [hf]
        -- Either no barrier in `bs` is on `k`, or no step since the open batch touches `k`.
        by_cases hk : k ∈ bs.map (·.1)
        · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hk
          have : p.1 ∉ touched := by simpa using hc.2 p hp
          rw [trace_untouched h this]
          simp
        · have : only k (flat (α := α) (.barriers bs)) = [] :=
            only_eq_nil (by simpa [flat, Function.comp_def] using hk)
          simp [this]
      · rw [trace_close, ih _ _ _ (by intro s hs; cases hs), trace_cons]
        simp [trace, only]

omit [LawfulBEq κ] [LawfulHashable κ] [BEq κ] [Hashable κ] in
theorem steps_close (held : List (κ × Barrier)) (since : List (Step κ α)) (ops : List (Op κ α)) :
    (close held since ops).filterMap Op.step? = since.reverse ++ ops.filterMap Op.step? := by
  have : ∀ l : List (Step κ α), (l.map Op.step).filterMap Op.step? = l := by
    intro l
    induction l with
    | nil => rfl
    | cons st l ih => simpa [Op.step?] using ih
  rw [close_eq, List.filterMap_append, List.filterMap_append, this]
  split <;> simp [Op.step?]

omit [LawfulBEq κ] [LawfulHashable κ] in
theorem steps_go (ops : List (Op κ α)) : ∀ (held : List (κ × Barrier)) (since : List (Step κ α))
    (touched : Std.HashSet κ),
    (go held since touched ops).filterMap Op.step? = since.reverse ++ ops.filterMap Op.step? := by
  induction ops with
  | nil => intro held since _; exact steps_close held since []
  | cons op ops ih =>
    intro held since touched
    cases op with
    | step st => simp [go, ih, Op.step?]
    | barriers bs =>
      rw [go]
      split <;> simp [ih, steps_close, List.filterMap_cons, Op.step?]

omit [LawfulBEq κ] [LawfulHashable κ] [BEq κ] [Hashable κ] in
theorem batches_close (held : List (κ × Barrier)) (since : List (Step κ α)) (ops : List (Op κ α)) :
    batches (close held since ops) = (if held.isEmpty then 0 else 1) + batches ops := by
  rw [close_eq, batches_append, batches_append, batches_steps]
  split <;> simp [batches]

omit [LawfulBEq κ] [LawfulHashable κ] in
theorem batches_go (ops : List (Op κ α)) : ∀ (held : List (κ × Barrier)) (since : List (Step κ α))
    (touched : Std.HashSet κ),
    batches (go held since touched ops) ≤ (if held.isEmpty then 0 else 1) + batches ops := by
  induction ops with
  | nil => intro held since _; exact Nat.le_of_eq (batches_close held since [])
  | cons op ops ih =>
    intro held since touched
    cases op with
    | step st => exact ih _ _ _
    | barriers bs =>
      rw [go, batches]
      split
      · rename_i hc
        have := ih (bs.reverse ++ held) since touched
        have hh : held.isEmpty = false := by
          rw [Bool.and_eq_true] at hc; exact Bool.not_eq_true' _ ▸ hc.1
        simp only [hh, Bool.false_eq_true, ite_false]
        split at this <;> omega
      · rw [batches_close]
        have := ih bs.reverse [] {}
        split at this <;> omega

end Gather

/-- **Every cell sees the same.** Its accesses and barriers stay as they were, in order. -/
theorem gather_trace (ops : List (Op κ α)) (k : κ) : trace k (gather ops) = trace k ops := by
  rw [gather, Gather.trace_go k ops [] [] {} (by intro s hs; cases hs)]
  simp [flat, trace, only]

omit [LawfulBEq κ] [LawfulHashable κ] in
/-- **Faithfulness.** The steps come through unchanged and in order. -/
theorem gather_steps (ops : List (Op κ α)) :
    (gather ops).filterMap Op.step? = ops.filterMap Op.step? := by
  simpa [gather] using Gather.steps_go ops [] [] {}

omit [LawfulBEq κ] [LawfulHashable κ] in
/-- There are never more batches than before. -/
theorem gather_batches (ops : List (Op κ α)) : batches (gather ops) ≤ batches ops := by
  simpa [gather] using Gather.batches_go ops [] [] {}

/-- A program runs if the trace of each cell does. -/
theorem Race.execFlat_of_traces (l : List (κ × Event)) : ∀ s : Cells κ,
    (∀ k, (runTrace (s.get k) (only k l)).isSome) → ∃ s', execFlat s l = some s' := by
  induction l with
  | nil => intro s _; exact ⟨s, rfl⟩
  | cons p l ih =>
    obtain ⟨j, e⟩ := p
    intro s h
    have hj := h j
    rw [only_cons, ite_eq_left (by simp), runTrace] at hj
    cases hc : e.apply (s.get j) with
    | none => simp [hc] at hj
    | some c =>
      simp only [execFlat, hc, Option.bind_some]
      refine ih _ fun k => ?_
      rw [Cells.get_insert]
      have hk := h k
      rw [only_cons] at hk
      by_cases hjk : (j == k) = true
      · have : j = k := by simpa using hjk
        subst this
        simpa [runTrace, hc] using hk
      · simpa [hjk] using hk

/-- **Soundness.** If the hazard rules accept a program, they accept it with its batches gathered,
and every cell ends in the same state. -/
theorem gather_sound {ops : List (Op κ α)} {s s' : Cells κ} (h : s.execAll ops = some s') :
    ∃ t, s.execAll (gather ops) = some t ∧ ∀ k, t.get k = s'.get k := by
  have hr := execAll_get h
  obtain ⟨t, ht⟩ := execFlat_of_traces ((gather ops).flatMap flat) s fun k => by
    show (runTrace (s.get k) (trace k (gather ops))).isSome
    rw [gather_trace, hr k]; rfl
  rw [← execAll_eq_flat] at ht
  refine ⟨t, ht, fun k => ?_⟩
  have := execAll_get ht k
  rw [gather_trace, hr k] at this
  exact (Option.some.inj this).symm

/-- How a device groups its barriers. -/
inductive Grouping where
  /-- Right before the step that needs them. -/
  | perStep
  /-- In fewer batches, some of them earlier. -/
  | gathered
  deriving Repr, DecidableEq, Inhabited

/-- `plan`, with the batches grouped. The cells after it do not depend on the grouping. -/
def planGrouped (g : Grouping) (s : Cells κ) (p : List (Step κ α)) : List (Op κ α) × Cells κ :=
  let (ops, s') := plan s p
  (match g with | .perStep => ops | .gathered => gather ops, s')

/-- The rules accept a planned program, and `planGrouped` reports the cells it ends with. -/
theorem planGrouped_sound (g : Grouping) (p : List (Step κ α)) (s : Cells κ) :
    ∃ t, s.execAll (planGrouped g s p).1 = some t ∧ ∀ k, t.get k = (planGrouped g s p).2.get k := by
  cases g with
  | perStep => exact ⟨_, plan_sound p s, fun _ => rfl⟩
  | gathered => exact gather_sound (plan_sound p s)

theorem planGrouped_steps (g : Grouping) (p : List (Step κ α)) (s : Cells κ) :
    (planGrouped g s p).1.filterMap Op.step? = p := by
  cases g with
  | perStep => exact plan_steps p s
  | gathered => exact (gather_steps _).trans (plan_steps p s)

/-- **A submitted frame ends presentable.** Whatever its commands did to the image, and however the
barriers are grouped, the rules accept the program, and it leaves the image in the present layout. -/
theorem planGrouped_presentable (g : Grouping) (s : Cells κ) (p : List (Step κ α)) (nop : α) (k : κ) :
    ∃ t, s.execAll (planGrouped g s (p ++ [presentStep nop k])).1 = some t ∧
      (t.get k).layout = .present := by
  obtain ⟨t, h, hk⟩ := planGrouped_sound g (p ++ [presentStep nop k]) s
  exact ⟨t, h, (congrArg Cell.layout (hk k)).trans (plan_presentable s p nop k)⟩

/-- **No race, however the batches are grouped.** The first part of the conclusion is the hypothesis
for the next submission. -/
theorem planGrouped_raceFree (g : Grouping) {past : κ → List Event} {s : Cells κ}
    (h : Explains past s) (p : List (Step κ α)) :
    Explains (fun k => (trace k (planGrouped g s p).1).reverse ++ past k) (planGrouped g s p).2 ∧
      ∀ k, RaceFree ((trace k (planGrouped g s p).1).reverse ++ past k) := by
  cases g with
  | perStep => exact plan_raceFree h p
  | gathered => simpa only [planGrouped, gather_trace] using plan_raceFree h p

/-! ## Planning needs no other cells -/

/-- The cells that these steps use. -/
def Cells.only (s : Cells κ) (p : List (Step κ α)) : Cells κ :=
  p.foldl (fun part st => st.accesses.foldl (fun part (k, _) => part.insert k (s.get k)) part) {}

/-- A step of the program uses the cell. -/
def UsedIn (p : List (Step κ α)) (k : κ) : Prop := ∃ st ∈ p, k ∈ st.accesses.map (·.1)

private theorem only_spec (s : Cells κ) (p : List (Step κ α)) (k : κ) :
    (k ∈ s.only p ↔ UsedIn p k) ∧ (UsedIn p k → (s.only p).get k = s.get k) := by
  have one : ∀ (l : List (κ × Access)) (part : Cells κ),
      (k ∈ l.foldl (fun part (k, _) => part.insert k (s.get k)) part ↔ k ∈ l.map (·.1) ∨ k ∈ part) ∧
      (part.get k = s.get k ∨ k ∈ l.map (·.1) →
        Cells.get (l.foldl (fun part (k, _) => part.insert k (s.get k)) part) k = s.get k) := by
    intro l
    induction l with
    | nil => intro part; simp
    | cons x l ih =>
      intro part
      obtain ⟨h1, h2⟩ := ih (part.insert x.1 (s.get x.1))
      rw [List.foldl_cons]
      refine ⟨h1.trans ?_, fun h => h2 ?_⟩
      · rw [Std.HashMap.mem_insert, List.map_cons, List.mem_cons, beq_iff_eq, @eq_comm _ x.1]
        exact or_left_comm.trans or_assoc.symm
      · rw [Cells.get_insert]
        by_cases hx : x.1 = k
        · simp [hx]
        · simpa [hx, Ne.symm hx] using h
  have all : ∀ (p : List (Step κ α)) (part : Cells κ),
      let res := p.foldl (fun part st => st.accesses.foldl (fun part (k, _) => part.insert k (s.get k)) part) part
      (k ∈ res ↔ UsedIn p k ∨ k ∈ part) ∧ (part.get k = s.get k ∨ UsedIn p k → res.get k = s.get k) := by
    intro p
    induction p with
    | nil => intro part; simp [UsedIn]
    | cons st p ih =>
      intro part
      obtain ⟨h1, h2⟩ := one st.accesses part
      obtain ⟨h3, h4⟩ := ih (st.accesses.foldl (fun part (k, _) => part.insert k (s.get k)) part)
      have hu : UsedIn (st :: p) k ↔ k ∈ st.accesses.map (·.1) ∨ UsedIn p k := by simp [UsedIn]
      simp only [List.foldl_cons]
      refine ⟨h3.trans ?_, fun h => h4 ?_⟩
      · rw [h1, hu]; exact or_left_comm.trans or_assoc.symm
      · rw [hu] at h
        rcases h with h | h | h
        · exact .inl (h2 (.inl h))
        · exact .inl (h2 (.inr h))
        · exact .inr h
  obtain ⟨h1, h2⟩ := all p {}
  exact ⟨h1.trans (by simp), fun h => h2 (.inr h)⟩

private theorem mem_execBarriers (l : List (κ × Barrier)) (k : κ) : ∀ {s t : Cells κ},
    s.execBarriers l = some t → (k ∈ t ↔ k ∈ l.map (·.1) ∨ k ∈ s) := by
  induction l with
  | nil => intro s t h; cases h; simp
  | cons x l ih =>
    intro s t h
    obtain ⟨c, _, h⟩ := Option.bind_eq_some_iff.1 h
    rw [ih h, Std.HashMap.mem_insert, List.map_cons, List.mem_cons, beq_iff_eq, @eq_comm _ x.1]
    exact or_left_comm.trans or_assoc.symm

private theorem mem_execAccesses (l : List (κ × Access)) (k : κ) : ∀ {s t : Cells κ},
    s.execAccesses l = some t → (k ∈ t ↔ k ∈ l.map (·.1) ∨ k ∈ s) := by
  induction l with
  | nil => intro s t h; cases h; simp
  | cons x l ih =>
    intro s t h
    obtain ⟨c, _, h⟩ := Option.bind_eq_some_iff.1 h
    rw [ih h, Std.HashMap.mem_insert, List.map_cons, List.mem_cons, beq_iff_eq, @eq_comm _ x.1]
    exact or_left_comm.trans or_assoc.symm

/-- Two states that agree on the cells of a step lead to the same barriers, and to states that agree wherever the
first two do. -/
private theorem planStep_agree {s t : Cells κ} (st : Step κ α) (more : Ahead κ)
    (h : ∀ k ∈ st.accesses.map (·.1), s.get k = t.get k) :
    (planStep s st more).1 = (planStep t st more).1 ∧
      ∀ k, s.get k = t.get k → (planStep s st more).2.get k = (planStep t st more).2.get k := by
  have hb : planBarriers s st.accesses more = planBarriers t st.accesses more :=
    planBarriers_congr fun p hp => h _ (List.mem_map_of_mem hp)
  refine ⟨hb, fun k hk => ?_⟩
  obtain ⟨s1, h1, h2⟩ := planStep_spec s st more
  obtain ⟨t1, h3, h4⟩ := planStep_spec t st more
  have hs : s.execAll [.barriers (planStep s st more).1, .step st] = some (planStep s st more).2 := by
    simp [Cells.execAll, Cells.exec, h1, h2]
  have ht : t.execAll [.barriers (planStep t st more).1, .step st] = some (planStep t st more).2 := by
    simp [Cells.execAll, Cells.exec, h3, h4]
  have e1 := execAll_get hs k
  have e2 := execAll_get ht k
  rw [show (planStep s st more).1 = (planStep t st more).1 from hb, hk, e2] at e1
  exact (Option.some.inj e1).symm

private theorem planAhead_agree (p : List (Step κ α × Ahead κ)) : ∀ {s t : Cells κ},
    (∀ k, UsedIn (p.map (·.1)) k → s.get k = t.get k) →
    (planAhead s p).1 = (planAhead t p).1 ∧
      ∀ k, s.get k = t.get k → (planAhead s p).2.get k = (planAhead t p).2.get k := by
  induction p with
  | nil => intro s t _; exact ⟨rfl, fun _ h => h⟩
  | cons x p ih =>
    obtain ⟨st, more⟩ := x
    intro s t h
    have hst : ∀ k ∈ st.accesses.map (·.1), s.get k = t.get k := fun k hk => h k ⟨st, .head _, hk⟩
    obtain ⟨h1, h2⟩ := planStep_agree st more hst
    obtain ⟨h3, h4⟩ := ih (s := (planStep s st more).2) (t := (planStep t st more).2) fun k ⟨x, hx, hk⟩ =>
      h2 k (h k ⟨x, .tail _ hx, hk⟩)
    simp only [planAhead]
    rw [h1, h3]
    exact ⟨rfl, fun k hk => h4 k (h2 k hk)⟩

private theorem mem_planAhead (p : List (Step κ α × Ahead κ)) (k : κ) : ∀ s : Cells κ,
    k ∈ (planAhead s p).2 ↔ UsedIn (p.map (·.1)) k ∨ k ∈ s := by
  induction p with
  | nil => intro s; simp [planAhead, UsedIn]
  | cons x p ih =>
    obtain ⟨st, more⟩ := x
    intro s
    obtain ⟨s1, h1, h2⟩ := planStep_spec s st more
    have hsub : k ∈ (planStep s st more).1.map (·.1) → k ∈ st.accesses.map (·.1) := by
      simp only [planStep, planBarriers, List.mem_map, List.mem_filterMap, Option.map_eq_some_iff]
      rintro ⟨_, ⟨p, hp, b, _, rfl⟩, rfl⟩; exact ⟨p, hp, rfl⟩
    have hu : UsedIn (st :: p.map (·.1)) k ↔ k ∈ st.accesses.map (·.1) ∨ UsedIn (p.map (·.1)) k := by simp [UsedIn]
    simp only [planAhead, List.map_cons]
    rw [ih, mem_execAccesses _ _ h2, mem_execBarriers _ _ h1, hu]
    constructor
    · rintro (h | h | h | h)
      · exact .inl (.inr h)
      · exact .inl (.inl h)
      · exact .inl (.inl (hsub h))
      · exact .inr h
    · rintro ((h | h) | h)
      · exact .inr (.inl h)
      · exact .inl h
      · exact .inr (.inr (.inr h))

private theorem planAhead_other (p : List (Step κ α × Ahead κ)) {k : κ} : ∀ {s : Cells κ},
    ¬ UsedIn (p.map (·.1)) k → trace k (planAhead s p).1 = [] ∧ (planAhead s p).2.get k = s.get k := by
  induction p with
  | nil => intro s _; exact ⟨rfl, rfl⟩
  | cons x p ih =>
    obtain ⟨st, more⟩ := x
    intro s h
    have hst : k ∉ st.accesses.map (·.1) := fun hk => h ⟨st, .head _, hk⟩
    obtain ⟨s1, h1, h2⟩ := planStep_spec s st more
    have hs : s.execAll [.barriers (planStep s st more).1, .step st] = some (planStep s st more).2 := by
      simp [Cells.execAll, Cells.exec, h1, h2]
    have ht : trace k [.barriers (planStep s st more).1, .step st] = [] := by
      refine Gather.only_eq_nil fun hm => hst ?_
      simp only [flat, planStep, planBarriers, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_append,
        List.map_map, List.mem_append, List.mem_map, List.mem_filterMap, Option.map_eq_some_iff] at hm ⊢
      rcases hm with ⟨_, ⟨p, hp, b, _, rfl⟩, rfl⟩ | ⟨p, hp, rfl⟩ <;> exact ⟨p, hp, rfl⟩
    have := execAll_get hs k
    rw [ht] at this
    obtain ⟨i1, i2⟩ := ih (s := (planStep s st more).2) fun ⟨x, hx, hk⟩ => h ⟨x, .tail _ hx, hk⟩
    refine ⟨?_, i2.trans (Option.some.inj this).symm⟩
    have hstep : trace k ([.step st] ++ (planAhead (planStep s st more).2 p).1) = [] := by
      rw [show [.barriers (planStep s st more).1, .step st] =
        [Op.barriers (planStep s st more).1] ++ [.step st] from rfl, Gather.trace_append] at ht
      rw [Gather.trace_append, (List.append_eq_nil_iff.1 ht).2, i1]; rfl
    simp only [planAhead]
    split
    · exact hstep
    · exact (Gather.trace_append k [.barriers (planStep s st more).1, .step st] _).trans (by rw [ht, i1]; rfl)

/-- Planning leaves the cells alone that the program does not name. -/
theorem planGrouped_unused (g : Grouping) (s : Cells κ) {p : List (Step κ α)} {k : κ} (h : ¬ UsedIn p k) :
    trace k (planGrouped g s p).1 = [] ∧ (planGrouped g s p).2.get k = s.get k := by
  have := planAhead_other (lookahead p).1 (s := s) (k := k) (by rwa [lookahead_steps])
  cases g with
  | perStep => exact this
  | gathered => simpa only [planGrouped, gather_trace, plan] using this

/-- **Planning needs only the cells that the program uses.** It adds the same barriers if it knows no others, and
putting the results back gives the same cell values as planning with the whole map. `Tracker.prepare`
uses this to plan with a smaller map. -/
theorem planGrouped_only (g : Grouping) (s : Cells κ) (p : List (Step κ α)) :
    (planGrouped g (s.only p) p).1 = (planGrouped g s p).1 ∧
      (∀ k, UsedIn p k → (planGrouped g (s.only p) p).2.get k = (planGrouped g s p).2.get k) ∧
      ∀ k, Cells.get (s ∪ (planGrouped g (s.only p) p).2) k = (planGrouped g s p).2.get k := by
  obtain ⟨h1, h2⟩ := planAhead_agree (lookahead p).1 (s := s.only p) (t := s)
    fun k hk => (only_spec s p k).2 (by rwa [lookahead_steps] at hk)
  have hops : (planGrouped g (s.only p) p).1 = (planGrouped g s p).1 := by
    simp only [planGrouped, plan]; rw [h1]
  have hused : ∀ k, UsedIn p k → (planGrouped g (s.only p) p).2.get k = (planGrouped g s p).2.get k :=
    fun k hk => h2 k ((only_spec s p k).2 hk)
  refine ⟨hops, hused, fun k => ?_⟩
  have hm : k ∈ (planGrouped g (s.only p) p).2 ↔ UsedIn p k := by
    refine (mem_planAhead (lookahead p).1 k (s.only p)).trans ?_
    rw [lookahead_steps, (only_spec s p k).1, or_self]
  by_cases hk : UsedIn p k
  · refine Eq.trans ?_ (hused k hk)
    obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 (Std.HashMap.mem_iff_isSome_getElem?.1 (hm.2 hk))
    have he : ∀ other, (planGrouped g (s.only p) p).2.getD k other = c := fun other => by
      rw [Std.HashMap.getD_eq_getD_getElem?, hc]; rfl
    rw [Cells.get, Std.HashMap.getD_union, he]
    exact (he _).symm
  · rw [Cells.get, Std.HashMap.getD_union_of_not_mem_right fun h => hk (hm.1 h)]
    exact (planGrouped_unused g s hk).2.symm

end LRHI
