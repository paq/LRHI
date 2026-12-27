module

public import LRHI.Core.Batch
public import LRHI.Core.RaceCheck

/-!
# No planned barrier too many

A planner that waits for everything before every step has no race either. Here it is proved that
`planGrouped` does better, and that what it emits fits the native rules:

- Leave out any of its barriers, and an access races or finds its texture in another layout
  (`planGrouped_minimal`). There is one exception, and `planGrouped_legal_iff` says which.
- No batch names a cell twice (`planGrouped_batch_nodup`), so it does not matter that the barriers of one
  native call have no order among themselves.
- A barrier names only uses that its layouts permit, and none goes to `.undefined`
  (`planGrouped_barriers_permitted`).

The first and the last need cells that the planner has kept from the start. `Race.Exact` and
`Cell.Scoped` say what that means. Each has a theorem for every way to make a cell, and planning keeps both.
`LRHI/Core/Needed.lean` proves these properties for the per-queue model under assumptions about
step validity, ownership and the initial layouts of window images.

All this is about what one queue knows. If work goes to another queue and back, its semaphores can order
more than the planner of either queue counts on.
-/

@[expose] public section

namespace LRHI

variable {κ α : Type}

/-- Every access asks for something, and its layout permits all of it. -/
def Step.valid (st : Step κ α) : Bool := st.accesses.all (·.2.valid)

theorem Step.valid_iff {st : Step κ α} : st.valid = true ↔ ∀ x ∈ st.accesses, x.2.valid = true := by
  simp [Step.valid]

/-- The barriers of a program, in order. -/
def issued (ops : List (Op κ α)) : List (κ × Barrier) :=
  ops.flatMap fun
    | .barriers bs => bs
    | .step _ => []

theorem mem_issued {ops : List (Op κ α)} {bs : List (κ × Barrier)} (h : .barriers bs ∈ ops)
    {x : κ × Barrier} (hx : x ∈ bs) : x ∈ issued ops :=
  List.mem_flatMap.2 ⟨_, h, hx⟩

/-- A program without the barriers that `drop` picks. It goes by their numbers in `issued`, which start
from `n`. -/
def without (drop : Nat → Bool) (ops : List (Op κ α)) (n : Nat := 0) : List (Op κ α) :=
  match ops with
  | [] => []
  | .step st :: ops => .step st :: without drop ops n
  | .barriers bs :: ops =>
    .barriers (((bs.zipIdx n).filter fun x => !drop x.2).map (·.1)) :: without drop ops (n + bs.length)

/-- Only barriers are left out. -/
theorem without_steps (drop : Nat → Bool) (ops : List (Op κ α)) : ∀ n,
    (without drop ops n).filterMap Op.step? = ops.filterMap Op.step? := by
  induction ops with
  | nil => intro n; rfl
  | cons op ops ih => intro n; cases op <;> simp [without, List.filterMap_cons, Op.step?, ih]

variable [BEq κ] [LawfulBEq κ] [Hashable κ] [LawfulHashable κ]

namespace Race

/-! ## What the planner makes of one cell -/

/-- `Planned c es c'`: the planner can leave the events `es` on a cell in the state `c`, oldest first, and
the cell is `c'` after them. An access comes right after its barrier, if it needs one. `more` holds the reads
that the planner saw ahead. -/
inductive Planned : Cell → List Event → Cell → Prop where
  | nil {c} : Planned c [] c
  | ready {c c1 c' a es} (valid : a.valid = true) (run : c.access a = some c1) (rest : Planned c1 es c') :
    Planned c (.access a :: es) c'
  | wait {c c1 c2 c' a more b es} (valid : a.valid = true)
    (ahead : UseSet.subset more a.layout.allowed = true) (plan : c.plan a more = some b)
    (barrier : c.barrier b = some c1) (run : c1.access a = some c2) (rest : Planned c2 es c') :
    Planned c (.barrier b :: .access a :: es) c'

theorem Planned.run {c c' : Cell} {es : List Event} (hp : Planned c es c') : runTrace c es = some c' := by
  induction hp with
  | nil => rfl
  | ready _ hr _ ih => simp [runTrace, Event.apply, hr, ih]
  | wait _ _ _ hw hr _ ih => simp [runTrace, Event.apply, hw, hr, ih]

omit [Hashable κ] [LawfulHashable κ] in
private theorem only_map {β : Type} (f : β → Event) (k : κ) (x : β) (l : List (κ × β))
    (hn : (l.map (·.1)).Nodup) (hx : (k, x) ∈ l) :
    only k (l.map fun (k, x) => (k, f x)) = [f x] := by
  induction l with
  | nil => cases hx
  | cons p l ih =>
    obtain ⟨j, y⟩ := p
    rw [List.map_cons, List.nodup_cons] at hn
    rw [List.map_cons, only_cons]
    rcases List.mem_cons.1 hx with h | h
    · cases h
      rw [ite_eq_left (by simp), Gather.only_eq_nil (by simpa [Function.comp_def] using hn.1)]
    · have : j ≠ k := fun hj => hn.1 (hj ▸ List.mem_map_of_mem (f := (·.1)) h)
      rw [ite_eq_right (by simpa using this), ih hn.2 h]

omit [LawfulBEq κ] [LawfulHashable κ] in
private theorem planBarriers_keys (s : Cells κ) (l : List (κ × Access)) (more : Ahead κ) :
    ((planBarriers s l more).map (·.1)).Sublist (l.map (·.1)) := by
  induction l with
  | nil => exact .slnil
  | cons p l ih =>
    obtain ⟨k, a⟩ := p
    simp only [planBarriers, List.filterMap_cons] at ih ⊢
    cases (s.get k).plan a (more.get k) with
    | none => exact ih.cons _
    | some b => exact ih.cons_cons _

omit [LawfulHashable κ] in
private theorem only_planBarriers (s : Cells κ) (more : Ahead κ) (k : κ) (a : Access)
    (l : List (κ × Access)) (hn : (l.map (·.1)).Nodup) (hx : (k, a) ∈ l) :
    only k (flat (α := α) (.barriers (planBarriers s l more))) =
      ((s.get k).plan a (more.get k)).toList.map .barrier := by
  induction l with
  | nil => cases hx
  | cons p l ih =>
    obtain ⟨j, y⟩ := p
    rw [List.map_cons, List.nodup_cons] at hn
    simp only [flat, planBarriers, List.filterMap_cons] at ih ⊢
    rcases List.mem_cons.1 hx with h | h
    · cases h
      have hk : k ∉ (planBarriers s l more).map (·.1) := fun h => hn.1 ((planBarriers_keys s l more).subset h)
      have hr : only k ((planBarriers s l more).map fun (k, b) => (k, .barrier b)) = [] :=
        Gather.only_eq_nil (by simpa [Function.comp_def] using hk)
      simp only [planBarriers] at hr
      cases (s.get k).plan a (more.get k) with
      | none => exact hr
      | some b => simp [only_cons, hr]
    · have : j ≠ k := fun hj => hn.1 (hj ▸ List.mem_map_of_mem (f := (·.1)) h)
      cases (s.get j).plan y (more.get j) with
      | none => exact ih hn.2 h
      | some b => simpa [only_cons, this] using ih hn.2 h

private theorem planAhead_planned (q : List (Step κ α × Ahead κ))
    (hq : ∀ x ∈ q, ∀ y ∈ x.1.accesses, y.2.valid = true ∧
      UseSet.subset (x.2.get y.1) y.2.layout.allowed = true) (k : κ) :
    ∀ s : Cells κ, Planned (s.get k) (trace k (planAhead s q).1) ((planAhead s q).2.get k) := by
  induction q with
  | nil => intro s; exact .nil
  | cons x q ih =>
    obtain ⟨st, more⟩ := x
    intro s
    have rest := ih (fun x hx => hq x (by simp [hx])) (planStep s st more).2
    obtain ⟨s1, h1, h2⟩ := planStep_spec s st more
    have h1 := execFlat_get _ _ _ ((exec_eq_flat (α := α) (.barriers _) s).symm.trans h1) k
    have h2 := execFlat_get _ _ _ ((exec_eq_flat (.step st) s1).symm.trans h2) k
    have ht : trace k (planAhead s ((st, more) :: q)).1 =
        only k (flat (α := α) (.barriers (planStep s st more).1)) ++ (only k (flat (.step st)) ++
          trace k (planAhead (planStep s st more).2 q).1) := by
      simp only [planAhead]
      split
      · rename_i he
        rw [Gather.trace_cons, List.isEmpty_iff.1 he]; rfl
      · rw [Gather.trace_cons, Gather.trace_cons]
    rw [ht]
    by_cases hk : k ∈ st.accesses.map (·.1)
    · obtain ⟨⟨k, a⟩, ha, rfl⟩ := List.mem_map.1 hk
      obtain ⟨hv, hm⟩ := hq _ (List.mem_cons_self ..) _ ha
      have hb : only k (flat (α := α) (.barriers (planStep s st more).1)) = _ :=
        only_planBarriers s more k a _ st.nodup ha
      have ha : only k (flat (.step st)) = [.access a] := only_map .access k a _ st.nodup ha
      rw [hb] at h1 ⊢
      rw [ha] at h2 ⊢
      have h2 : (s1.get k).access a = some ((planStep s st more).2.get k) := by
        simpa [runTrace, Event.apply] using h2
      cases hp : (s.get k).plan a (more.get k) with
      | none =>
        rw [hp] at h1
        exact .ready hv ((Option.some.inj h1).symm ▸ h2) rest
      | some b =>
        exact .wait hv hm hp (by simpa [hp, runTrace, Event.apply] using h1) h2 rest
    · have hb : only k (flat (α := α) (.barriers (planStep s st more).1)) = [] := by
        refine Gather.only_eq_nil fun h => hk ((planBarriers_keys s st.accesses more).subset ?_)
        simpa [flat, planStep, Function.comp_def] using h
      have ha : only k (flat (.step st)) = [] :=
        Gather.only_eq_nil (by simpa [flat, Function.comp_def] using hk)
      rw [hb] at h1 ⊢
      rw [ha] at h2 ⊢
      rw [Option.some.inj h1, Option.some.inj h2]
      exact rest

private theorem allowed_of_valid {a : Access} (h : a.valid = true) :
    a.uses ≠ 0#32 ∧ ∀ v, Mem v a.uses → Mem v a.layout.allowed := by
  simp only [Access.valid, Bool.and_eq_true, bne_iff_ne] at h
  exact ⟨h.1, UseSet.subset_iff.1 h.2⟩

/-- The planner looks ahead only within one layout, so what it finds fits there. -/
private theorem lookahead_allowed (p : List (Step κ α)) (hp : ∀ st ∈ p, st.valid = true) :
    (∀ x ∈ (lookahead p).1, ∀ y ∈ x.1.accesses, UseSet.subset (x.2.get y.1) y.2.layout.allowed = true) ∧
      ∀ (k : κ) (r : Access), (lookahead p).2[k]? = some r →
        UseSet.subset r.uses r.layout.allowed = true := by
  induction p with
  | nil => simp [lookahead]
  | cons st p ih =>
    obtain ⟨ih1, ih2⟩ := ih fun st h => hp st (by simp [h])
    have hz : ∀ l : Layout, UseSet.subset 0#32 l.allowed = true := fun l => UseSet.subset_iff.2 (by simp)
    -- What `lookahead` finds for one access.
    have hmore : ∀ (k : κ) (a : Access), UseSet.subset (match (lookahead p).2[k]? with
        | some r => if a.uses.writes || r.layout != a.layout then 0#32 else r.uses
        | none => 0#32) a.layout.allowed = true := by
      intro k a
      split
      · rename_i r hr
        split
        · exact hz _
        · rename_i h
          have : r.layout = a.layout := by simp at h; exact h.2
          exact this ▸ ih2 k r hr
      · exact hz _
    simp only [lookahead, List.foldl_map]
    constructor
    · intro x hx y hy
      rcases List.mem_cons.1 hx with rfl | hx
      · refine List.foldlRecOn (motive := fun m : Ahead κ => ∀ y ∈ st.accesses,
          UseSet.subset (m.get y.1) y.2.layout.allowed = true) _ _ ?_ ?_ y hy
        · intro y _; simpa [Ahead.get] using hz y.2.layout
        · intro m hm x hx y hy
          simp only [Ahead.get, Std.HashMap.getD_insert]
          split
          · rename_i he
            have : x = y := by
              obtain ⟨j, a⟩ := x
              obtain ⟨k, b⟩ := y
              obtain rfl : j = k := by simpa using he
              have := only_map Event.access j a _ st.nodup hx
              rw [only_map Event.access j b _ st.nodup hy] at this
              simpa using this.symm
            exact this ▸ hmore x.1 x.2
          · exact hm y hy
      · exact ih1 x hx y hy
    · refine List.foldlRecOn (motive := fun m : Std.HashMap κ Access => ∀ (k : κ) (r : Access),
        m[k]? = some r → UseSet.subset r.uses r.layout.allowed = true) _ _ ih2 ?_
      intro m hm x hx k r hr
      split at hr
      · rw [Std.HashMap.getElem?_erase] at hr
        split at hr
        · cases hr
        · exact hm k r hr
      · rw [Std.HashMap.getElem?_insert] at hr
        split at hr
        · cases hr
          have hv := (allowed_of_valid (Step.valid_iff.1 (hp st (by simp)) x hx)).2
          exact UseSet.subset_iff.2 fun v h => (mem_or.1 h).elim (hv v)
            (UseSet.subset_iff.1 (hmore x.1 x.2) v)
        · exact hm k r hr

/-- What a planned program does to a cell has the form of `Planned`, however its batches are grouped. -/
theorem planGrouped_planned (g : Grouping) (s : Cells κ) {p : List (Step κ α)}
    (hp : ∀ st ∈ p, st.valid = true) (k : κ) :
    Planned (s.get k) (trace k (planGrouped g s p).1) ((planGrouped g s p).2.get k) := by
  have h : Planned (s.get k) (trace k (plan s p).1) ((plan s p).2.get k) := by
    refine planAhead_planned _ (fun x hx y hy => ⟨?_, (lookahead_allowed p hp).1 x hx y hy⟩) k s
    have : x.1 ∈ p := lookahead_steps p ▸ List.mem_map_of_mem hx
    exact Step.valid_iff.1 (hp _ this) y hy
  cases g with
  | perStep => exact h
  | gathered => simpa only [planGrouped, gather_trace] using h

/-! ## Cells that say exactly what has to wait -/

/-- `Inv` says that whatever a cell lets through is ordered. This is the converse, for the uses that the
layout permits: whatever is ordered, the cell lets through. -/
structure Sharp (h : List Event) (c : Cell) : Prop where
  visible : ∀ v, Mem v c.layout.allowed → (∀ mid o rest, h = mid ++ o :: rest → o.isWrite = true →
    ∀ self start, Origin o self start → After self start mid v) → Mem v c.visible
  ready : ∀ v, Mem v c.layout.allowed → (∀ mid o rest, h = mid ++ o :: rest → o.touches = true →
    ∀ self start, Origin o self start → After self start mid v) → Mem v c.ready

private theorem Sharp.of_all (h : List Event) {c : Cell} (hv : ∀ v, Mem v c.layout.allowed → Mem v c.visible)
    (hr : ∀ v, Mem v c.layout.allowed → Mem v c.ready) : Sharp h c :=
  ⟨fun v hm _ => hv v hm, fun v hm _ => hr v hm⟩

private theorem Sharp.fresh (l : Layout) : Sharp [] (.fresh l) := by
  have : ∀ v, Mem v l.allowed → Mem v (BitVec.allOnes 32) := fun v hv =>
    (BitVec.getLsbD_allOnes ..).trans (decide_eq_true (BitVec.lt_of_getLsbD hv))
  exact .of_all _ this this

/-- Nothing is ordered after a write until a barrier follows it, so any cell is sharp there. -/
private theorem Sharp.written {a : Access} (hw : a.uses.writes = true) (h : List Event) (c : Cell) :
    Sharp (.access a :: h) c := by
  obtain ⟨w, hwm⟩ := exists_mem_of_writes hw
  exact ⟨fun v _ hall => (hall [] _ h rfl hw _ _ (.access hwm)).elim,
    fun v _ hall => (hall [] _ h rfl rfl _ _ (.access hwm)).elim⟩

private theorem Sharp.access {h : List Event} {c c' : Cell} (S : Sharp h c) {a : Access}
    (hv : a.valid = true) (hc : c.access a = some c') : Sharp (.access a :: h) c' := by
  unfold Cell.access at hc
  split at hc
  case isFalse => cases hc
  split at hc
  · rename_i hw
    exact .written hw _ _
  · injection hc with hc; subst hc
    obtain ⟨w, hwm⟩ := exists_mem (allowed_of_valid hv).1
    exact ⟨fun v hv hall => S.visible v hv fun mid o rest heq =>
        hall (.access a :: mid) o rest (by rw [heq]; rfl),
      fun v _ hall => (hall [] _ h rfl rfl _ _ (.access hwm)).elim⟩

/-- A barrier keeps a cell sharp if it waits for all the readers, which the planner's always do. After a layout
change it does not matter what the cell was before. -/
private theorem Sharp.barrier {h : List Event} {c c' : Cell} {b : Barrier}
    (S : b.old = b.new → Sharp h c) (hr : UseSet.subset c.readers b.src = true)
    (hc : c.barrier b = some c') : Sharp (.barrier b :: h) c' := by
  unfold Cell.barrier at hc
  split at hc
  case isFalse => cases hc
  split at hc
  · rename_i hl
    have S := S (by simpa using hl)
    injection hc with hc; subst hc
    constructor
    · refine fun v hv hall => mem_or.2 (Classical.or_iff_not_imp_right.2 fun hd => S.visible v hv ?_)
      exact fun mid o rest heq ho self start hor => (hall (.barrier b :: mid) o rest (by rw [heq]; rfl)
        ho self start hor).resolve_right fun h => hd h.1
    · refine fun v hv hall => mem_or.2 (Classical.or_iff_not_imp_right.2 fun hd => S.ready v hv ?_)
      exact fun mid o rest heq ho self start hor => (hall (.barrier b :: mid) o rest (by rw [heq]; rfl)
        ho self start hor).resolve_right fun h => hd h.1
  · rename_i hl
    have hl : b.old ≠ b.new := by simpa using hl
    split at hc
    case isFalse => cases hc
    injection hc with hc; subst hc
    exact ⟨fun v _ hall => hall [] _ h rfl (by simpa [Event.isWrite] using hl) _ _ (.transition hl),
      fun v _ hall => hall [] _ h rfl (by simpa [Event.touches] using hl) _ _ (.transition hl)⟩

/-- **An access that the rules refuse is a race**, unless its layout is the wrong one. -/
theorem Sharp.races {h : List Event} {c : Cell} (S : Sharp h c) {a : Access} (hv : a.valid = true)
    (hl : a.layout = c.layout) (hs : c.safe a = false) : ¬ RaceFree (.access a :: h) := by
  intro hf
  obtain ⟨_, hal⟩ := allowed_of_valid hv
  have hvis : UseSet.subset a.uses c.visible = true := UseSet.subset_iff.2 fun v hu =>
    S.visible v (hl ▸ hal v hu) fun mid o rest heq ho self start hor =>
      hf.2 mid o rest heq rfl (by simp [ho]) self start hor v hu
  have hrdy : a.uses.writes = true → UseSet.subset a.uses c.ready = true := fun hw =>
    UseSet.subset_iff.2 fun v hu =>
      S.ready v (hl ▸ hal v hu) fun mid o rest heq ho self start hor =>
        hf.2 mid o rest heq rfl (by simp [Event.isWrite, hw]) self start hor v hu
  cases hw : a.uses.writes <;> simp [Cell.safe, hl, hvis, hw] at hs hrdy <;> simp [hrdy] at hs

/-! ## Leaving barriers out -/

/-- Whether every access and barrier finds the cell in the layout that it names. The oldest event comes
first, and finds `l`. -/
def layoutsFit (l : Layout) : List Event → Bool
  | [] => true
  | .access a :: es => (a.uses == 0#32 || a.layout == l) && layoutsFit l es
  | .barrier b :: es => b.old == l && layoutsFit b.new es

/-- What the native APIs ask of the events on one cell, said without the state in `Hazard`: there is no
race, and every layout is the right one. `past` has the newest event first and has left the cell in the
layout `l`. `es` comes after it and has the oldest event first. -/
def Legal (past : List Event) (l : Layout) (es : List Event) : Prop :=
  RaceFree (es.reverse ++ past) ∧ layoutsFit l es = true

instance (past : List Event) (l : Layout) (es : List Event) : Decidable (Legal past l es) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- `Thinned es es' ds`: leaving the barriers `ds` out of `es` gives `es'`. -/
private inductive Thinned : List Event → List Event → List Barrier → Prop where
  | nil : Thinned [] [] []
  | keep (e) {es es' ds} : Thinned es es' ds → Thinned (e :: es) (e :: es') ds
  | drop (b) {es es' ds} : Thinned es es' ds → Thinned (.barrier b :: es) es' (b :: ds)

private theorem Thinned.refl (es : List Event) : Thinned es es [] := by
  induction es with
  | nil => exact .nil
  | cons e es ih => exact .keep e ih

private theorem Thinned.eq {es es' : List Event} (h : Thinned es es' []) : es = es' := by
  generalize hd : ([] : List Barrier) = ds at h
  induction h with
  | nil => rfl
  | keep e _ ih => rw [ih hd]
  | drop => cases hd

private theorem Thinned.append {es es' fs fs' : List Event} {ds gs : List Barrier}
    (h : Thinned es es' ds) (h' : Thinned fs fs' gs) : Thinned (es ++ fs) (es' ++ fs') (ds ++ gs) := by
  induction h with
  | nil => exact h'
  | keep e _ ih => exact .keep e ih
  | drop b _ ih => exact .drop b ih

private theorem Thinned.mem {es es' : List Event} {ds : List Barrier} (h : Thinned es es' ds) {b : Barrier}
    (hb : b ∈ ds) : .barrier b ∈ es := by
  induction h with
  | nil => cases hb
  | keep _ _ ih => exact List.mem_cons_of_mem _ (ih hb)
  | drop _ _ ih =>
    rcases List.mem_cons.1 hb with rfl | hb
    · exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (ih hb)

private theorem Thinned.layoutsFit {es es' : List Event} {ds : List Barrier} (h : Thinned es es' ds)
    (hd : ∀ b ∈ ds, b.old = b.new) : ∀ {l : Layout}, layoutsFit l es = true → layoutsFit l es' = true := by
  induction h with
  | nil => exact id
  | keep e _ ih =>
    intro l hl
    cases e <;> simp only [Race.layoutsFit, Bool.and_eq_true] at hl ⊢ <;> exact ⟨hl.1, ih hd hl.2⟩
  | drop b _ ih =>
    intro l hl
    simp only [Race.layoutsFit, Bool.and_eq_true, beq_iff_eq] at hl
    refine ih (fun b hb => hd b (by simp [hb])) ?_
    rw [← hl.1, hd b (by simp)]
    exact hl.2

private theorem barrier_layout {c c' : Cell} {b : Barrier} (h : c.barrier b = some c') :
    b.old = c.layout ∧ c'.layout = b.new := by
  unfold Cell.barrier at h
  split at h
  case isFalse => cases h
  rename_i hs
  simp only [Bool.and_eq_true, beq_iff_eq] at hs
  split at h
  · rename_i hl
    injection h with h; subst h
    exact ⟨hs.1.1, hs.1.1 ▸ by simpa using hl⟩
  · split at h
    case isFalse => cases h
    injection h with h; subst h
    exact ⟨hs.1.1, rfl⟩

private theorem access_layout {c c' : Cell} {a : Access} (h : c.access a = some c') :
    (a.uses = 0#32 ∨ a.layout = c.layout) ∧ c'.layout = c.layout := by
  unfold Cell.access at h
  split at h
  case isFalse => cases h
  rename_i hs
  have : a.uses = 0#32 ∨ a.layout = c.layout := by
    simp only [Cell.safe, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hs
    exact hs.imp id (·.1.1)
  split at h <;> (injection h with h; subst h; exact ⟨this, rfl⟩)

/-- An event that the rules accept finds the right layout. -/
private theorem layoutsFit_cons {c c' : Cell} {e : Event} (he : e.apply c = some c') (es : List Event) :
    layoutsFit c.layout (e :: es) = layoutsFit c'.layout es := by
  cases e with
  | access a =>
    obtain ⟨ha, hl⟩ := access_layout he
    simp [layoutsFit, hl, ha]
  | barrier b =>
    obtain ⟨ha, hl⟩ := barrier_layout he
    simp [layoutsFit, hl, ha]

private theorem layoutsFit_run (es : List Event) : ∀ {c c' : Cell}, runTrace c es = some c' →
    layoutsFit c.layout es = true := by
  induction es with
  | nil => intros; rfl
  | cons e es ih =>
    intro c c' h
    obtain ⟨c1, h1, h2⟩ := Option.bind_eq_some_iff.1 h
    exact (layoutsFit_cons h1 es).trans (ih h2)

/-- For the events after it, an event that the rules accept is part of the past. -/
private theorem legal_cons {c c' : Cell} {e : Event} (he : e.apply c = some c') (h es : List Event) :
    Legal h c.layout (e :: es) ↔ Legal (e :: h) c'.layout es := by
  simp [Legal, layoutsFit_cons he]

private theorem Planned.legal {c c' : Cell} {es h : List Event} (hp : Planned c es c') (I : Inv h c)
    (hf : RaceFree h) : Legal h c.layout es :=
  ⟨(runTrace_raceFree es I hf hp.run).2, layoutsFit_run es hp.run⟩

private theorem raceFree_of_append (l : List Event) {h : List Event} (hf : RaceFree (l ++ h)) :
    RaceFree h := by
  induction l with
  | nil => exact hf
  | cons e l ih => exact ih hf.1

private theorem plan_eq {c : Cell} {a : Access} {more : UseSet} {b : Barrier} (h : c.plan a more = some b) :
    c.safe a = false ∧ b = ⟨c.writer ||| c.readers ||| c.target, a.uses ||| more, c.layout, a.layout⟩ := by
  unfold Cell.plan at h
  split at h
  · cases h
  · rename_i hs; cases h; exact ⟨by simpa using hs, rfl⟩

private theorem plan_readers {c : Cell} {a : Access} {more : UseSet} {b : Barrier}
    (h : c.plan a more = some b) : UseSet.subset c.readers b.src = true := by
  rw [(plan_eq h).2]
  exact UseSet.subset_iff.2 fun v hv => mem_or.2 (.inl (mem_or.2 (.inr hv)))

/-- **On a sharp cell every planned barrier is needed.** Right after the first one that is missing comes an
access, and it races or finds the wrong layout. -/
private theorem Planned.keeps_all {c c' : Cell} {es : List Event} (hp : Planned c es c') :
    ∀ {h es' : List Event} {ds : List Barrier}, Sharp h c → Thinned es es' ds →
      Legal h c.layout es' → ds = [] := by
  induction hp with
  | nil => intro h es' ds _ ht _; cases ht; rfl
  | ready hv hr _ ih =>
    intro h es' ds S ht hl
    cases ht with
    | keep _ ht => exact ih (S.access hv hr) ht ((legal_cons (e := .access _) hr _ _).1 hl)
  | wait hv _ hb hw hr _ ih =>
    intro h es' ds S ht hl
    cases ht with
    | keep _ ht =>
      cases ht with
      | keep _ ht =>
        refine ih ((Sharp.barrier (fun _ => S) (plan_readers hb) hw).access hv hr) ht ?_
        exact (legal_cons (e := .access _) hr _ _).1 ((legal_cons (e := .barrier _) hw _ _).1 hl)
    | drop _ ht =>
      cases ht with
      | keep _ ht =>
        obtain ⟨hf, hl⟩ := hl
        simp only [layoutsFit, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hl
        rw [List.reverse_cons, List.append_assoc] at hf
        exact absurd (raceFree_of_append _ hf)
          (S.races hv (hl.1.resolve_left (allowed_of_valid hv).1) (plan_eq hb).1)

/-! ## The exception

Only Direct3D 12 gives out window images in the layout for presenting. If nobody draws to such an image, it
could be presented as it is. The planner still issues a barrier, because `Cell.acquired` lets nothing through. -/

/-- The barrier `b` leaves a window image in the layout for presenting, and nothing has happened to the image
since it was acquired in that layout. -/
def HandsBack (past : List Event) (b : Barrier) : Prop :=
  past = [acquisition .present] ∧ b.old = .present ∧ b.new = .present

instance (past : List Event) (b : Barrier) : Decidable (HandsBack past b) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- The cell is sharp, or it is such an image. -/
def Known (h : List Event) (c : Cell) : Prop :=
  Sharp h c ∨ (h = [acquisition .present] ∧ c = .acquired .present)

private theorem present_mem {v : Nat} (h : Mem v Layout.present.allowed) : v = 15 := by
  have : ∀ v < 32, Mem v Layout.present.allowed → v = 15 := by decide
  exact this v (BitVec.lt_of_getLsbD h) h

private theorem present_uses {a : Access} (hv : a.valid = true) (hl : a.layout = .present) :
    a.uses = Use.present := by
  obtain ⟨h0, h⟩ := allowed_of_valid hv
  rw [hl] at h
  obtain ⟨w, hw⟩ := exists_mem h0
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  rw [Bool.eq_iff_iff]
  exact ⟨h i, fun hi => (present_mem (v := i) hi).trans (present_mem (h w hw)).symm ▸ hw⟩

/-- An image acquired in the layout for presenting, after the barrier that leaves it there. -/
private abbrev untouched : Cell := ⟨.present, Use.present, 0#32, Use.present, Use.present, Use.present⟩

private theorem acquired_untouched {a : Access} {more : UseSet} {b : Barrier} {c : Cell} (hv : a.valid = true)
    (hm : UseSet.subset more a.layout.allowed = true) (hl : a.layout = .present)
    (hb : (Cell.acquired .present).plan a more = some b)
    (hw : (Cell.acquired .present).barrier b = some c) : c = untouched := by
  have hd : a.uses ||| more = Use.present := by
    rw [present_uses hv hl]
    apply BitVec.eq_of_getLsbD_eq
    intro i _
    rw [hl] at hm
    rw [Bool.eq_iff_iff]
    exact ⟨fun h => (mem_or.1 h).elim id (UseSet.subset_iff.1 hm i), fun h => mem_or.2 (.inl h)⟩
  rw [(plan_eq hb).2, hd, hl] at hw
  exact (Option.some.inj ((by decide : _ = some _).symm.trans hw)).symm

/-- That state also describes the image without the barrier. -/
private theorem untouched_inv : Inv [acquisition .present] untouched := by
  have hp : Mem 15 Use.present := by decide
  have key : ∀ mid o rest, [acquisition .present] = mid ++ o :: rest →
      ∀ self start, Origin o self start → ∀ v, Mem v Use.present → After self start mid v := by
    intro mid o rest heq self start ho v hv
    rcases split_cons heq with ⟨rfl, rfl⟩ | ⟨mid', _, h⟩
    · cases ho; exact hv
    · simp at h
  exact ⟨fun _ => ⟨15, hp⟩, fun mid o rest heq _ => key mid o rest heq,
    fun mid o rest heq _ => key mid o rest heq,
    fun mid o rest heq _ self start ho => ⟨15, hp, .inr (key mid o rest heq self start ho 15 hp)⟩,
    fun mid o rest heq _ self start ho => ⟨15, .inl hp, .inr (key mid o rest heq self start ho 15 hp)⟩⟩

private theorem untouched_sharp (h : List Event) : Sharp h untouched :=
  .of_all h (fun _ h => h) (fun _ h => h)

private theorem Known.barrier {h : List Event} {c c1 : Cell} {a : Access} {more : UseSet} {b : Barrier}
    (K : Known h c) (hv : a.valid = true) (hm : UseSet.subset more a.layout.allowed = true)
    (hb : c.plan a more = some b) (hw : c.barrier b = some c1) : Sharp (.barrier b :: h) c1 := by
  rcases K with S | ⟨_, rfl⟩
  · exact Sharp.barrier (fun _ => S) (plan_readers hb) hw
  · by_cases hl : a.layout = .present
    · exact acquired_untouched hv hm hl hb hw ▸ untouched_sharp _
    · refine Sharp.barrier (fun he => absurd ?_ hl) (plan_readers hb) hw
      rw [(plan_eq hb).2] at he
      exact he.symm

/-- The planner lets nothing happen to an image just acquired without a barrier. -/
private theorem acquired_access (l : Layout) {a : Access} (hv : a.valid = true) :
    (Cell.acquired l).access a = none := by
  obtain ⟨b, hb, _⟩ := Cell.acquired_waits l a 0#32 (allowed_of_valid hv).1
  simp [Cell.access, (plan_eq hb).1]

/-- Planning keeps what is known of a cell. -/
private theorem Planned.known {c c' : Cell} {es : List Event} (hp : Planned c es c') :
    ∀ {h : List Event}, Known h c → Known (es.reverse ++ h) c' := by
  induction hp with
  | nil => exact id
  | ready hv hr _ ih =>
    intro h K
    rcases K with S | ⟨_, rfl⟩
    · simpa using ih (.inl (S.access hv hr))
    · rw [acquired_access _ hv] at hr; cases hr
  | wait hv hm hb hw hr _ ih =>
    intro h K
    simpa using ih (.inl ((K.barrier hv hm hb hw).access hv hr))

/-- A cell that an access has just left in the layout for presenting can be presented. -/
private theorem access_present {c c' : Cell} {a : Access} (hv : a.valid = true)
    (hc : c.access a = some c') (hl : c'.layout = .present) : Mem 15 c'.visible := by
  obtain ⟨ha, hc'⟩ := access_layout hc
  have hu := present_uses hv (by rw [ha.resolve_left (allowed_of_valid hv).1, ← hc', hl])
  unfold Cell.access at hc
  split at hc
  case isFalse => cases hc
  rename_i hs
  rw [ite_eq_right (by rw [hu]; decide)] at hc
  injection hc with hc; subst hc
  exact (safe_scopes hs).1 15 (hu ▸ by decide)

/-- From then on, no barrier stays in that layout. -/
private theorem Planned.leaves {c c' : Cell} {es : List Event} (hp : Planned c es c') :
    (c.layout = .present → Mem 15 c.visible) →
      ∀ b, .barrier b ∈ es → ¬ (b.old = .present ∧ b.new = .present) := by
  induction hp with
  | nil => intro _ b hb; cases hb
  | ready hv hr _ ih =>
    intro _ b hb
    exact ih (access_present hv hr) b (by simpa using hb)
  | wait hv _ hp _ hr _ ih =>
    rintro J b hb ⟨ho, hn⟩
    rcases List.mem_cons.1 hb with hb | hb
    · cases hb
      obtain ⟨hs, he⟩ := plan_eq hp
      rw [he] at ho hn
      dsimp only at ho hn
      have hsub : UseSet.subset Use.present _ = true := UseSet.subset_iff.2 fun v hv =>
        present_mem (v := v) hv ▸ J ho
      simp [Cell.safe, present_uses hv hn, ho, hn, hsub, show Use.present.writes = false by decide] at hs
    · exact ih (access_present hv hr) b (by simpa using hb) ⟨ho, hn⟩

/-- Which barriers of a planned history can be left out. -/
private theorem Planned.legal_iff {h : List Event} {c c' : Cell} {es es' : List Event} {ds : List Barrier}
    (hp : Planned c es c') (I : Inv h c) (hf : RaceFree h) (K : Known h c) (ht : Thinned es es' ds) :
    Legal h c.layout es' ↔ ∀ b ∈ ds, HandsBack h b := by
  -- On a sharp cell nothing can be left out, and no barrier stays in the layout for presenting.
  have sharp : ∀ {c h g es es' ds}, Planned c es c' → Inv h c → RaceFree h → Sharp h c →
      (g = [acquisition .present] → c.layout = .present → Mem 15 c.visible) → Thinned es es' ds →
      (Legal h c.layout es' ↔ ∀ b ∈ ds, HandsBack g b) := by
    intro c h g es es' ds hp I hf S J ht
    refine ⟨fun hl => by simp [hp.keeps_all S ht hl], fun hd => ?_⟩
    suffices ds = [] by subst this; exact ht.eq ▸ hp.legal I hf
    exact List.eq_nil_iff_forall_not_mem.2 fun b hb => hp.leaves (J (hd b hb).1) b (ht.mem hb) (hd b hb).2
  rcases K with S | ⟨rfl, rfl⟩
  · refine sharp hp I hf S (fun hh hc => S.visible 15 (by rw [hc]; decide) ?_) ht
    subst hh
    intro mid o rest heq _ self start hor
    rcases split_cons heq with ⟨rfl, rfl⟩ | ⟨mid', _, h⟩
    · cases hor; exact (by decide : Mem 15 Use.present)
    · simp at h
  · cases hp with
    | nil => cases ht; exact ⟨fun _ => by simp, fun _ => Planned.nil.legal I hf⟩
    | ready hv hr => rw [acquired_access _ hv] at hr; cases hr
    | @wait _ c1 _ _ a more b es hv hm hb hw hr hp =>
      cases ht with
      | keep _ ht =>
        cases ht with
        | keep _ ht =>
          have I1 := I.barrier hw
          have f1 := raceFree_cons I hf (e := .barrier b) hw
          rw [legal_cons (e := .barrier b) hw, legal_cons (e := .access a) hr]
          exact sharp hp (I1.access hr) (raceFree_cons I1 f1 (e := .access a) hr)
            ((Known.barrier (.inr ⟨rfl, rfl⟩) hv hm hb hw).access hv hr) (fun _ => access_present hv hr) ht
      | drop _ ht =>
        cases ht with
        | keep _ ht =>
          rw [List.forall_mem_cons]
          by_cases hl : a.layout = .present
          · obtain rfl := acquired_untouched hv hm hl hb hw
            have hb : HandsBack [acquisition .present] b := by
              rw [(plan_eq hb).2]; exact ⟨rfl, rfl, hl⟩
            refine Iff.trans ?_ (and_iff_right hb).symm
            refine (legal_cons (c := untouched) (e := .access a) hr _ _).trans ?_
            exact sharp hp (untouched_inv.access hr) (raceFree_cons untouched_inv hf (e := .access a) hr)
              ((untouched_sharp _).access hv hr) (fun _ => access_present hv hr) ht
          · constructor
            · intro h
              have h := h.2
              simp [layoutsFit, Cell.acquired, (allowed_of_valid hv).1, hl] at h
            · intro h
              have := h.1.2.2
              rw [(plan_eq hb).2] at this
              exact absurd this hl

/-! ## Whole programs -/

/-- The history explains the cells, and the cells say exactly what has to wait. This is what
`planGrouped_minimal` needs, beyond what `planGrouped_raceFree` does. -/
structure Exact (past : κ → List Event) (s : Cells κ) : Prop where
  explains : Explains past s
  known : ∀ k, Known (past k) (s.get k)

omit [LawfulBEq κ] [LawfulHashable κ] in
theorem exact_empty : Exact (fun _ => []) ({} : Cells κ) :=
  ⟨explains_empty, fun k => .inl (by simpa [Cells.get] using Sharp.fresh .undefined)⟩

/-- Any other way to make a cell needs a history that explains it, and a proof that it is `Known`. -/
theorem Exact.set {past : κ → List Event} {s : Cells κ} (h : Exact past s) (k : κ) {c : Cell}
    {es : List Event} (hc : Inv es c ∧ RaceFree es) (K : Known es c) :
    Exact (fun j => if k == j then es else past j) (s.insert k c) := by
  refine ⟨h.explains.set k hc, fun j => ?_⟩
  rw [Cells.get_insert]
  by_cases hj : (k == j) = true
  · simpa [hj] using K
  · simpa [hj] using h.known j

/-- Creating a resource. -/
theorem Exact.create {past : κ → List Event} {s : Cells κ} (h : Exact past s) (k : κ) (l : Layout) :
    Exact (fun j => if k == j then [] else past j) (s.insert k (.fresh l)) :=
  h.set k ⟨.nil l, trivial⟩ (.inl (.fresh l))

/-- Destroying a resource. -/
theorem Exact.erase {past : κ → List Event} {s : Cells κ} (h : Exact past s) (k : κ) :
    Exact (fun j => if k == j then [] else past j) (s.erase k) := by
  refine ⟨h.explains.erase k, fun j => ?_⟩
  have := (h.create k .undefined).known j
  rwa [show Cells.get (s.erase k) j = Cells.get (s.insert k (.fresh .undefined)) j by
    simp [Cells.get, Std.HashMap.getD_erase, Std.HashMap.getD_insert]]

/-- Acquiring a window image. -/
theorem Exact.acquire {past : κ → List Event} {s : Cells κ} (h : Exact past s) (k : κ) (l : Layout) :
    Exact (fun j => if k == j then [acquisition l] else past j) (s.insert k (.acquired l)) := by
  have hc := h.explains.acquire k l k
  simp only [beq_self_eq_true, ite_true, Cells.get_insert] at hc
  refine h.set k hc ?_
  by_cases hl : l = .present
  · subst hl; exact .inr ⟨rfl, rfl⟩
  · -- The uses that follow the acquisition are not permitted in this layout.
    have key : ∀ v, Mem v l.allowed → (∀ self start, Origin (acquisition l) self start →
        After self start [] v) → False := by
      intro v hv hall
      have hu : Layout.undefined ≠ l := by rintro rfl; exact not_mem_zero v hv
      have := present_mem (v := v) (hall _ _ (.transition hu))
      subst this
      cases l <;> first | exact hl rfl | exact absurd hv (by decide)
    have hw : ∀ v, Mem v l.allowed → (acquisition l).isWrite = true := by
      intro v hv
      have : Layout.undefined ≠ l := by rintro rfl; exact not_mem_zero v hv
      simpa [acquisition, Event.isWrite] using this
    exact .inl ⟨fun v hv hall => (key v hv (hall [] _ [] rfl (hw v hv))).elim,
      fun v hv hall => (key v hv (hall [] _ [] rfl (touches_of_isWrite (hw v hv)))).elim⟩

/-- Another queue has written the cell. -/
theorem Exact.receive {past : κ → List Event} {s : Cells κ} (h : Exact past s) (k : κ) (l : Layout) :
    Exact (fun j => if k == j then [arrival l] else past j) (s.insert k (.received l)) := by
  have key : ∀ v, Mem v l.allowed → Event.isWrite (arrival l) = true ∧
      ∃ self, Origin (arrival l) self (Mem · Use.device) := fun v hv => by
    have hu : Layout.undefined ≠ l := by rintro rfl; exact not_mem_zero v hv
    exact ⟨by simpa [arrival, Event.isWrite] using hu, _, .transition hu⟩
  refine h.set k (inv_received l) (.inl ⟨fun v hv hall => ?_, fun v hv hall => ?_⟩)
  · obtain ⟨hw, _, ho⟩ := key v hv; exact hall [] _ [] rfl hw _ _ ho
  · obtain ⟨hw, _, ho⟩ := key v hv; exact hall [] _ [] rfl (touches_of_isWrite hw) _ _ ho

/-- The barriers on the cell `k` that `without` leaves out. -/
private def lost (k : κ) (drop : Nat → Bool) (n : Nat) (l : List (κ × Barrier)) : List Barrier :=
  (l.zipIdx n).filterMap fun x => if x.1.1 == k && drop x.2 then some x.1.2 else none

omit [Hashable κ] [LawfulHashable κ] in
private theorem mem_lost {k : κ} {drop : Nat → Bool} {l : List (κ × Barrier)} {b : Barrier} :
    b ∈ lost k drop 0 l ↔ ∃ n : Nat, l[n]? = some (k, b) ∧ drop n = true := by
  simp only [lost, List.mem_filterMap, Prod.exists, List.mk_mem_zipIdx_iff_getElem?, Option.ite_none_right_eq_some,
    Bool.and_eq_true, beq_iff_eq, Option.some.injEq]
  constructor
  · rintro ⟨j, c, n, h, ⟨rfl, hd⟩, rfl⟩; exact ⟨n, h, hd⟩
  · rintro ⟨n, h, hd⟩; exact ⟨k, b, n, h, ⟨rfl, hd⟩, rfl⟩

omit [LawfulBEq κ] [Hashable κ] [LawfulHashable κ] in
private theorem thinned_batch (k : κ) (drop : Nat → Bool) (bs : List (κ × Barrier)) : ∀ n,
    Thinned (only k (flat (α := α) (.barriers bs)))
      (only k (flat (α := α) (.barriers (((bs.zipIdx n).filter fun x => !drop x.2).map (·.1)))))
      (lost k drop n bs) := by
  induction bs with
  | nil => intro n; exact .nil
  | cons x bs ih =>
    obtain ⟨j, b⟩ := x
    intro n
    have ih := ih (n + 1)
    simp only [flat] at ih
    simp only [flat, lost, List.zipIdx_cons, List.map_cons, List.filterMap_cons, List.filter_cons]
    by_cases hj : (j == k) = true <;> cases hd : drop n <;>
      simp only [hj, only_cons, Bool.not_true, Bool.not_false, Bool.and_true, Bool.and_false, List.map_cons,
        Bool.false_eq_true, ite_true, ite_false]
    · exact .keep _ ih
    · exact .drop _ ih
    · exact ih
    · exact ih

omit [LawfulBEq κ] [Hashable κ] [LawfulHashable κ] in
private theorem thinned_without (k : κ) (drop : Nat → Bool) (ops : List (Op κ α)) : ∀ n,
    Thinned (trace k ops) (trace k (without drop ops n)) (lost k drop n (issued ops)) := by
  induction ops with
  | nil => intro n; exact .nil
  | cons op ops ih =>
    intro n
    cases op with
    | step st =>
      rw [without, Gather.trace_cons, Gather.trace_cons]
      exact (Thinned.refl _).append (ih n)
    | barriers bs =>
      rw [without, Gather.trace_cons, Gather.trace_cons]
      have : lost k drop n (issued (.barriers bs :: ops)) =
          lost k drop n bs ++ lost k drop (n + bs.length) (issued ops) := by
        simp [lost, issued, List.zipIdx_append]
      rw [this]
      exact (thinned_batch k drop bs n).append (ih _)

end Race

open Race

/-- **Planning keeps the cells exact.** The conclusion is the hypothesis for the next submission. -/
theorem planGrouped_exact (g : Grouping) {past : κ → List Event} {s : Cells κ} (h : Exact past s)
    {p : List (Step κ α)} (hp : ∀ st ∈ p, st.valid = true) :
    Exact (fun k => (trace k (planGrouped g s p).1).reverse ++ past k) (planGrouped g s p).2 :=
  ⟨(planGrouped_raceFree g h.explains p).1, fun k => (planGrouped_planned g s hp k).known (h.known k)⟩

/-- What the planner makes is legal. This is `planGrouped_raceFree` together with the layouts. -/
theorem planGrouped_legal (g : Grouping) {past : κ → List Event} {s : Cells κ} (h : Explains past s)
    (p : List (Step κ α)) (k : κ) : Legal (past k) (s.get k).layout (trace k (planGrouped g s p).1) := by
  obtain ⟨t, ht, _⟩ := planGrouped_sound g p s
  have hr := execAll_get ht k
  exact ⟨(runTrace_raceFree _ (h k).1 (h k).2 hr).2, layoutsFit_run _ hr⟩

/-- **The planned barriers are exactly the needed ones.** Leave out any set of them. What remains is legal on
a cell only if nothing was left out there, or nothing but the barrier that hands back an image untouched. -/
theorem planGrouped_legal_iff (g : Grouping) {past : κ → List Event} {s : Cells κ} (h : Exact past s)
    {p : List (Step κ α)} (hp : ∀ st ∈ p, st.valid = true) (drop : Nat → Bool) (k : κ) :
    Legal (past k) (s.get k).layout (trace k (without drop (planGrouped g s p).1)) ↔
      ∀ (n : Nat) (b : Barrier), (issued (planGrouped g s p).1)[n]? = some (k, b) → drop n = true →
        HandsBack (past k) b := by
  rw [(planGrouped_planned g s hp k).legal_iff (h.explains k).1 (h.explains k).2 (h.known k)
    (thinned_without k drop _ 0)]
  simp only [mem_lost]
  exact ⟨fun h n b hn hd => h b ⟨n, hn, hd⟩, fun h b ⟨n, hn, hd⟩ => h n b hn hd⟩

/-- **No planned barrier can be left out**, alone or with others, except one that hands back an image
untouched: an access to its cell races, or finds the wrong layout. -/
theorem planGrouped_minimal (g : Grouping) {past : κ → List Event} {s : Cells κ} (h : Exact past s)
    {p : List (Step κ α)} (hp : ∀ st ∈ p, st.valid = true) {drop : Nat → Bool} {n : Nat} {k : κ} {b : Barrier}
    (hn : (issued (planGrouped g s p).1)[n]? = some (k, b)) (hd : drop n = true)
    (hb : ¬ HandsBack (past k) b) :
    ¬ Legal (past k) (s.get k).layout (trace k (without drop (planGrouped g s p).1)) :=
  fun hl => hb ((planGrouped_legal_iff g h hp drop k).1 hl n b hn hd)

/-- **Without a layout change, it is always a race.** So for buffers every planned barrier prevents one. A
barrier that changes the layout may be there for the layout alone, such as the first one on a new texture. -/
theorem planGrouped_races (g : Grouping) {past : κ → List Event} {s : Cells κ} (h : Exact past s)
    {p : List (Step κ α)} (hp : ∀ st ∈ p, st.valid = true) {drop : Nat → Bool} {n : Nat} {k : κ} {b : Barrier}
    (hn : (issued (planGrouped g s p).1)[n]? = some (k, b)) (hd : drop n = true) (hb : ¬ HandsBack (past k) b)
    (hl : ∀ (n : Nat) (b : Barrier), (issued (planGrouped g s p).1)[n]? = some (k, b) → drop n = true →
      b.old = b.new) :
    ¬ RaceFree ((trace k (without drop (planGrouped g s p).1)).reverse ++ past k) := by
  refine fun hf => planGrouped_minimal g h hp hn hd hb ⟨hf, ?_⟩
  refine (thinned_without k drop _ 0).layoutsFit (fun b hb => ?_) (planGrouped_legal g h.explains p k).2
  obtain ⟨n, hn, hd⟩ := mem_lost.1 hb
  exact hl n b hn hd

/-! ## Batches -/

/-- Every batch names each cell at most once, and the step right after it touches all of its cells. -/
private inductive Served : List (Op κ α) → Prop where
  | nil : Served []
  | step (st : Step κ α) {ops} : Served ops → Served (.step st :: ops)
  | batch {bs : List (κ × Barrier)} {st : Step κ α} {ops} : (bs.map (·.1)).Nodup →
      (∀ k ∈ bs.map (·.1), k ∈ st.accesses.map (·.1)) → Served ops → Served (.barriers bs :: .step st :: ops)

private theorem planAhead_served (q : List (Step κ α × Ahead κ)) :
    ∀ s : Cells κ, Served (planAhead s q).1 := by
  induction q with
  | nil => intro s; exact .nil
  | cons x q ih =>
    obtain ⟨st, more⟩ := x
    intro s
    simp only [planAhead]
    have hs := planBarriers_keys s st.accesses more
    split
    · exact .step st (ih _)
    · exact .batch (st.nodup.sublist hs) (fun k hk => hs.subset hk) (ih _)

omit [LawfulBEq κ] [LawfulHashable κ] [BEq κ] [Hashable κ] in
private theorem mem_close {held bs : List (κ × Barrier)} {since : List (Step κ α)} {ops : List (Op κ α)}
    (h : .barriers bs ∈ Gather.close held since ops) : bs = held.reverse ∨ .barriers bs ∈ ops := by
  rw [Gather.close_eq, List.mem_append, List.mem_append] at h
  rcases h with (h | h) | h
  · split at h
    · cases h
    · exact .inl (by simpa using h)
  · simp at h
  · exact .inr h

/-- The cells of the open batch are always among the touched ones when the next batch arrives, because the
step between the two touches them. -/
private theorem nodup_go {ops : List (Op κ α)} (hs : Served ops) : ∀ {held : List (κ × Barrier)}
    {since : List (Step κ α)} {touched : Std.HashSet κ}, (held.map (·.1)).Nodup →
    (∀ k ∈ held.map (·.1), k ∈ touched) → ∀ bs, .barriers bs ∈ Gather.go held since touched ops →
    (bs.map (·.1)).Nodup := by
  have closed : ∀ {held bs : List (κ × Barrier)} {since : List (Step κ α)} {ops : List (Op κ α)},
      (held.map (·.1)).Nodup → (.barriers bs ∈ ops → (bs.map (·.1)).Nodup) →
      .barriers bs ∈ Gather.close held since ops → (bs.map (·.1)).Nodup := by
    intro held bs since ops hn ho h
    rcases mem_close h with rfl | h
    · rw [List.map_reverse]; exact (List.reverse_perm _).nodup_iff.2 hn
    · exact ho h
  induction hs with
  | nil => intro held since touched hn _ bs h; exact closed hn (fun h => by cases h) h
  | step st _ ih =>
    intro held since touched hn ht bs h
    exact ih hn (fun k hk => (Gather.mem_touched ..).2 (.inr (ht k hk))) bs h
  | @batch cs st ops hc hst _ ih =>
    intro held since touched hn ht bs h
    rw [Gather.go] at h
    split at h
    · rename_i hfree
      simp only [Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at hfree
      refine ih (since := st :: since) ?_ ?_ bs h
      · rw [List.map_append, List.map_reverse]
        refine List.nodup_append.2 ⟨(List.reverse_perm _).nodup_iff.2 hc, hn, ?_⟩
        rintro k hk _ hk' rfl
        obtain ⟨x, hx, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 hk)
        have := hfree.2 x hx
        simp [ht x.1 hk'] at this
      · intro k hk
        rw [List.map_append, List.map_reverse, List.mem_append, List.mem_reverse] at hk
        exact (Gather.mem_touched ..).2 (hk.imp (hst k) (ht k))
    · refine closed hn (fun h => ?_) h
      refine ih (since := [st]) (by rw [List.map_reverse]; exact (List.reverse_perm _).nodup_iff.2 hc) ?_ bs h
      intro k hk
      rw [List.map_reverse, List.mem_reverse] at hk
      exact (Gather.mem_touched ..).2 (.inl (hst k hk))

/-- **No batch names a cell twice.** The barriers of one native call have no order among themselves, while
the rules run them one after the other. This is why that is the same (`trace_perm`).

It is a property of planned programs. In others, `gather` can join two barriers on one cell if no step
comes between them. -/
theorem planGrouped_batch_nodup (g : Grouping) (s : Cells κ) (p : List (Step κ α)) {bs : List (κ × Barrier)}
    (h : .barriers bs ∈ (planGrouped g s p).1) : (bs.map (·.1)).Nodup := by
  have hs : Served (plan s p).1 := planAhead_served _ s
  cases g with
  | gathered => exact nodup_go hs (by simp) (by simp) bs h
  | perStep =>
    have h : .barriers bs ∈ (plan s p).1 := h
    generalize (plan s p).1 = ops at hs h
    induction hs with
    | nil => cases h
    | step st _ ih => exact ih (by simpa using h)
    | batch hn _ _ ih =>
      rcases List.mem_cons.1 h with h | h
      · cases h; exact hn
      · exact ih (by simpa using h)

omit [Hashable κ] [LawfulHashable κ] in
/-- The barriers of a batch may come in any order if no two are on one cell. -/
theorem trace_perm {bs cs : List (κ × Barrier)} (h : bs.Perm cs) (hn : (bs.map (·.1)).Nodup) (k : κ)
    (before after : List (Op κ α)) :
    trace k (before ++ .barriers bs :: after) = trace k (before ++ .barriers cs :: after) := by
  have : only k (flat (α := α) (.barriers bs)) = only k (flat (α := α) (.barriers cs)) := by
    by_cases hk : k ∈ bs.map (·.1)
    · obtain ⟨⟨k, b⟩, hb, rfl⟩ := List.mem_map.1 hk
      exact (only_map .barrier k b bs hn hb).trans
        (only_map .barrier k b cs ((h.map _).nodup_iff.1 hn) (h.mem_iff.1 hb)).symm
    · have hk' : k ∉ cs.map (·.1) := fun h' => hk ((h.map _).mem_iff.2 h')
      rw [Gather.only_eq_nil (by simpa [flat, Function.comp_def] using hk),
        Gather.only_eq_nil (by simpa [flat, Function.comp_def] using hk')]
  simp only [Gather.trace_append, Gather.trace_cons, this]

/-! ## Uses and layouts -/

/-- The uses that a barrier may wait for when it starts from a layout. These are the uses that the layout
permits, with two exceptions. Nothing is asked of `.undefined`, whose contents nobody wants. And a buffer
can come from another queue, which leaves a texture in `.common`, but has no layout to put a buffer in. -/
def Layout.awaitable : Layout → UseSet
  | .undefined => BitVec.allOnes 32
  | .linear => Layout.linear.allowed ||| Use.handover
  | l => l.allowed

/-- The barrier names only uses that its layouts permit, and keeps the contents. -/
def Barrier.Permitted (b : Barrier) : Prop :=
  UseSet.subset b.src b.old.awaitable = true ∧ UseSet.subset b.dst b.new.allowed = true ∧
    b.new ≠ .undefined

instance (b : Barrier) : Decidable b.Permitted := inferInstanceAs (Decidable (_ ∧ _))

/-- Whatever the next barrier has to wait for, it may name. -/
def Cell.Scoped (c : Cell) : Prop :=
  UseSet.subset (c.writer ||| c.readers ||| c.target) c.layout.awaitable = true

instance (c : Cell) : Decidable c.Scoped := inferInstanceAs (Decidable (_ = _))

theorem Cell.Scoped.fresh (l : Layout) : (Cell.fresh l).Scoped := by cases l <;> decide

/-- A window image has to come in one of the layouts that a backend uses for `acquiredLayout`. -/
theorem Cell.Scoped.acquired {l : Layout} (h : l = .undefined ∨ l = .present) : (Cell.acquired l).Scoped := by
  rcases h with rfl | rfl <;> decide

/-- What comes from another queue: a buffer, or a texture that it left in `.common`. -/
theorem Cell.Scoped.received {l : Layout} (h : l = .linear ∨ l = .common) : (Cell.received l).Scoped := by
  rcases h with rfl | rfl <;> decide

private theorem allowed_awaitable {l : Layout} {v : Nat} (h : Mem v l.allowed) : Mem v l.awaitable := by
  cases l <;> first
    | exact h
    | exact absurd h (not_mem_zero v)
    | exact mem_or.2 (.inl h)

private theorem scoped_iff {c : Cell} : c.Scoped ↔
    ∀ v, Mem v c.writer ∨ Mem v c.readers ∨ Mem v c.target → Mem v c.layout.awaitable := by
  simp only [Cell.Scoped, UseSet.subset_iff, ← mem_or, Mem, BitVec.or_assoc]

private theorem Cell.Scoped.access {c c' : Cell} {a : Access} (S : c.Scoped) (hv : a.valid = true)
    (h : c.access a = some c') : c'.Scoped := by
  obtain ⟨h0, hal⟩ := allowed_of_valid hv
  have hl := (access_layout h).1.resolve_left h0
  have ha : ∀ v, Mem v a.uses → Mem v c.layout.awaitable := fun v hu => allowed_awaitable (hl ▸ hal v hu)
  have S := scoped_iff.1 S
  unfold Cell.access at h
  split at h
  case isFalse => cases h
  split at h <;> (injection h with h; subst h; refine scoped_iff.2 fun v hu => ?_)
  · exact hu.elim (ha v) fun hu => hu.elim (fun hu => (not_mem_zero v hu).elim) fun hu => S v (.inr (.inr hu))
  · exact hu.elim (fun hu => S v (.inl hu)) fun hu => hu.elim
      (fun hu => (mem_or.1 hu).elim (fun hu => S v (.inr (.inl hu))) (ha v)) fun hu => S v (.inr (.inr hu))

private theorem Cell.Scoped.barrier {c c' : Cell} {b : Barrier} (S : c.Scoped) (hb : b.Permitted)
    (h : c.barrier b = some c') : c'.Scoped := by
  have hd : ∀ v, Mem v b.dst → Mem v b.new.awaitable := fun v hv =>
    allowed_awaitable (UseSet.subset_iff.1 hb.2.1 v hv)
  have hl := barrier_layout h
  have S := scoped_iff.1 S
  unfold Cell.barrier at h
  split at h
  case isFalse => cases h
  split at h
  · rename_i he
    injection h with h; subst h
    refine scoped_iff.2 fun v hu => ?_
    exact hu.elim (fun hu => S v (.inl hu)) fun hu => hu.elim (fun hu => S v (.inr (.inl hu)))
      fun hu => hl.2 ▸ hd v hu
  · split at h
    case isFalse => cases h
    injection h with h; subst h
    refine scoped_iff.2 fun v hu => ?_
    exact hu.elim (hd v) fun hu => hu.elim (fun hu => (not_mem_zero v hu).elim) (hd v)

private theorem plan_permitted {c : Cell} {a : Access} {more : UseSet} {b : Barrier} (S : c.Scoped)
    (hv : a.valid = true) (hm : UseSet.subset more a.layout.allowed = true) (hb : c.plan a more = some b) :
    b.Permitted := by
  obtain ⟨h0, hal⟩ := allowed_of_valid hv
  rw [(plan_eq hb).2]
  refine ⟨S, UseSet.subset_iff.2 fun v hu => (mem_or.1 hu).elim (hal v) (UseSet.subset_iff.1 hm v), ?_⟩
  intro hl
  obtain ⟨w, hw⟩ := exists_mem h0
  have := hal w hw
  rw [show a.layout = .undefined from hl] at this
  exact not_mem_zero w this

private theorem Race.Planned.scoped {c c' : Cell} {es : List Event} (hp : Planned c es c') :
    c.Scoped → (∀ b, .barrier b ∈ es → b.Permitted) ∧ c'.Scoped := by
  induction hp with
  | nil => exact fun S => ⟨fun b hb => (nomatch hb), S⟩
  | ready hv hr _ ih => exact fun S => ⟨by simpa using (ih (S.access hv hr)).1, (ih (S.access hv hr)).2⟩
  | wait hv hm hp hw hr _ ih =>
    intro S
    have hb := plan_permitted S hv hm hp
    have ih := ih ((S.barrier hb hw).access hv hr)
    exact ⟨by simpa [hb] using ih.1, ih.2⟩

omit [Hashable κ] [LawfulHashable κ] in
private theorem mem_trace {ops : List (Op κ α)} {k : κ} {b : Barrier} (h : (k, b) ∈ issued ops) :
    .barrier b ∈ trace k ops := by
  obtain ⟨op, hop, h⟩ := List.mem_flatMap.1 h
  refine List.mem_filterMap.2 ⟨(k, .barrier b), List.mem_flatMap.2 ⟨op, hop, ?_⟩, by simp⟩
  cases op with
  | step => cases h
  | barriers bs => exact List.mem_map.2 ⟨(k, b), h, rfl⟩

/-- **A barrier names only uses that its layouts permit**, and none throws away the contents by going to
`.undefined`. Direct3D 12 refuses anything else. Only the cells that the program names have to be `Scoped`. A
queue may keep others that are not: textures that belong to another queue. -/
theorem planGrouped_barriers_permitted (g : Grouping) {s : Cells κ} {p : List (Step κ α)}
    (h : ∀ k, UsedIn p k → (s.get k).Scoped) (hp : ∀ st ∈ p, st.valid = true) :
    ∀ x ∈ issued (planGrouped g s p).1, x.2.Permitted := by
  rintro ⟨k, b⟩ hx
  have hb := mem_trace hx
  refine ((planGrouped_planned g s hp k).scoped (h k ?_)).1 b hb
  exact Classical.byContradiction fun hk => by simp [(planGrouped_unused g s hk).1] at hb

/-- Planning keeps the cells scoped. -/
theorem planGrouped_scoped (g : Grouping) {s : Cells κ} {p : List (Step κ α)} (hp : ∀ st ∈ p, st.valid = true)
    {k : κ} (h : (s.get k).Scoped) : ((planGrouped g s p).2.get k).Scoped :=
  ((planGrouped_planned g s hp k).scoped h).2

end LRHI
