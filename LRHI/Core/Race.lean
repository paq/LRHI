module

public import LRHI.Core.Swapchain

/-!
# Planned programs have no race

`LRHI.Core.Hazard` decides, step by step, whether an access is legal. Here the same thing is
stated without a state machine: a history has no race when every two conflicting events are
linked by a chain of barriers. This is the Vulkan notion of a dependency chain for one queue
and one cell, with a use standing for a stage and an access together.

The hazard rules accept only histories without a race, and a program acts on each cell apart. So
no program that the planner makes has a race on any cell, counting everything submitted before it
(`plan_raceFree`).

This is about one queue, and it trusts that cells do not share memory.

`RaceFree` and `Inv` take histories with the newest event first. `trace` lists the oldest first.
-/

@[expose] public section

namespace LRHI.Race

/-! ## What a race is -/

inductive Event where
  | access (a : Access)
  | barrier (b : Barrier)
  deriving Repr, DecidableEq

abbrev Mem (i : Nat) (u : UseSet) : Prop := u.getLsbD i = true

/-- A barrier that changes the layout writes the texture. -/
def Event.isWrite : Event → Bool
  | .access a => a.uses.writes
  | .barrier b => b.old != b.new

/-- Events that touch the contents. Any other barrier only orders. -/
def Event.touches : Event → Bool
  | .access _ => true
  | .barrier b => b.old != b.new

/--
The uses ordered after an origin, once the events `mid` have followed it. `self` holds the
uses that a barrier has to name to wait for the origin directly. `start` holds the uses that
are ordered after it from the outset.
-/
def After (self start : Nat → Prop) : List Event → Nat → Prop
  | [], v => start v
  | .access _ :: mid, v => After self start mid v
  | .barrier b :: mid, v =>
    After self start mid v ∨ (Mem v b.dst ∧ ∃ w, Mem w b.src ∧ (self w ∨ After self start mid w))

/-- A place where an event can be waited for: one use of an access, or a whole transition. -/
inductive Origin : Event → (Nat → Prop) → (Nat → Prop) → Prop where
  | access {a u} (h : Mem u a.uses) : Origin (.access a) (· = u) (fun _ => False)
  | transition {b} (h : b.old ≠ b.new) : Origin (.barrier b) (fun _ => False) (Mem · b.dst)

/-- The later event `e` waits for the origin across `mid`. -/
def WaitsFor (self start : Nat → Prop) (mid : List Event) : Event → Prop
  | .access a => ∀ v, Mem v a.uses → After self start mid v
  | .barrier b => ∃ w, Mem w b.src ∧ (self w ∨ After self start mid w)

/-- Every two conflicting events are ordered by a dependency chain. -/
def RaceFree : List Event → Prop
  | [] => True
  | e :: h => RaceFree h ∧ ∀ mid o rest, h = mid ++ o :: rest →
      e.touches = true → (o.isWrite || e.isWrite) = true →
      ∀ self start, Origin o self start → WaitsFor self start mid e

/-- Run a history through the rules of `LRHI.Core.Hazard`. -/
def run (c : Cell) : List Event → Option Cell
  | [] => some c
  | .access a :: h => (run c h).bind (·.access a)
  | .barrier b :: h => (run c h).bind (·.barrier b)

/-! ## What the state of a cell says about its history -/

/-- The origin is ordered before, or is itself, the use `w`. -/
def Reach (self start : Nat → Prop) (mid : List Event) (w : Nat) : Prop :=
  self w ∨ After self start mid w

structure Inv (h : List Event) (c : Cell) : Prop where
  /-- Only a cell that nothing has written may have an empty writer. -/
  nonempty : (∃ o ∈ h, o.isWrite = true) → ∃ w, Mem w c.writer
  visible : ∀ mid o rest, h = mid ++ o :: rest → o.isWrite = true →
    ∀ self start, Origin o self start → ∀ v, Mem v c.visible → After self start mid v
  ready : ∀ mid o rest, h = mid ++ o :: rest → o.touches = true →
    ∀ self start, Origin o self start → ∀ v, Mem v c.ready → After self start mid v
  write : ∀ mid o rest, h = mid ++ o :: rest → o.isWrite = true →
    ∀ self start, Origin o self start → ∃ w, Mem w c.writer ∧ Reach self start mid w
  all : ∀ mid o rest, h = mid ++ o :: rest → o.touches = true →
    ∀ self start, Origin o self start →
      ∃ w, (Mem w c.writer ∨ Mem w c.readers) ∧ Reach self start mid w

theorem exists_mem {u : UseSet} (h : u ≠ 0#32) : ∃ w, Mem w u := by
  apply Classical.byContradiction
  intro hn
  apply h
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  have : ¬ Mem i u := fun hi => hn ⟨i, hi⟩
  simpa [Mem] using this

theorem exists_mem_of_writes {u : UseSet} (h : u.writes = true) : ∃ w, Mem w u := by
  apply exists_mem
  rintro rfl
  exact absurd h (by decide)

theorem Inv.nil (l : Layout) : Inv [] (.fresh l) := by
  constructor <;> simp

/-- Split a history at an event: it is the newest one, or an older one. -/
theorem split_cons {e o : Event} {h mid rest : List Event} (heq : e :: h = mid ++ o :: rest) :
    (mid = [] ∧ o = e) ∨ ∃ mid', mid = e :: mid' ∧ h = mid' ++ o :: rest := by
  cases mid with
  | nil => simp at heq; exact .inl ⟨rfl, heq.1.symm⟩
  | cons x mid => simp at heq; exact .inr ⟨mid, by rw [heq.1], heq.2⟩

theorem touches_of_isWrite {o : Event} (h : o.isWrite = true) : o.touches = true := by
  cases o <;> simp_all [Event.isWrite, Event.touches]

theorem not_mem_zero (v : Nat) : ¬ Mem v (0#32 : UseSet) := by simp [Mem]

theorem mem_or {v : Nat} {a b : UseSet} : Mem v (a ||| b) ↔ Mem v a ∨ Mem v b := by simp [Mem]

/-- What `safe` says about each use. -/
theorem safe_scopes {c : Cell} {a : Access} (hs : c.safe a = true) :
    (∀ v, Mem v a.uses → Mem v c.visible) ∧
    (a.uses.writes = true → ∀ v, Mem v a.uses → Mem v c.ready) := by
  simp only [Cell.safe, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at hs
  rcases hs with h0 | ⟨⟨_, hvis⟩, hrdy⟩
  · exact ⟨fun v hv => absurd (h0 ▸ hv) (not_mem_zero v), fun _ v hv => absurd (h0 ▸ hv) (not_mem_zero v)⟩
  · exact ⟨UseSet.subset_iff.1 hvis, fun hw => UseSet.subset_iff.1 (hrdy.resolve_left (by simp [hw]))⟩

/-- An accepted access keeps the invariant. -/
theorem Inv.access {h : List Event} {c c' : Cell} (I : Inv h c) {a : Access}
    (hc : c.access a = some c') : Inv (.access a :: h) c' := by
  unfold Cell.access at hc
  split at hc
  case isFalse => cases hc
  rename_i hs
  split at hc
  · rename_i hw
    injection hc with hc; subst hc
    have hrdy := (safe_scopes hs).2 hw
    obtain ⟨w, hwm⟩ := exists_mem_of_writes hw
    have key : ∀ mid o rest, Event.access a :: h = mid ++ o :: rest → o.touches = true →
        ∀ self start, Origin o self start → ∃ w, Mem w a.uses ∧ Reach self start mid w := by
      intro mid o rest heq ht self start ho
      rcases split_cons heq with ⟨rfl, rfl⟩ | ⟨mid', rfl, heq'⟩
      · cases ho with
        | access hu => exact ⟨_, hu, .inl rfl⟩
      · exact ⟨w, hwm, .inr (I.ready mid' o rest heq' ht self start ho w (hrdy w hwm))⟩
    refine ⟨fun _ => ⟨w, hwm⟩, ?_, ?_, ?_, ?_⟩
    · intro _ _ _ _ _ _ _ _ v hv; exact absurd hv (not_mem_zero v)
    · intro _ _ _ _ _ _ _ _ v hv; exact absurd hv (not_mem_zero v)
    · intro mid o rest heq ho; exact key mid o rest heq (touches_of_isWrite ho)
    · intro mid o rest heq ht self start ho
      obtain ⟨w, h1, h2⟩ := key mid o rest heq ht self start ho
      exact ⟨w, .inl h1, h2⟩
  · rename_i hw
    injection hc with hc; subst hc
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rintro ⟨o, ho, hoW⟩
      rcases List.mem_cons.1 ho with rfl | ho
      · exact absurd hoW hw
      · exact I.nonempty ⟨o, ho, hoW⟩
    · intro mid o rest heq hoW self start ho v hv
      rcases split_cons heq with ⟨rfl, rfl⟩ | ⟨mid', rfl, heq'⟩
      · exact absurd hoW hw
      · exact I.visible mid' o rest heq' hoW self start ho v hv
    · intro _ _ _ _ _ _ _ _ v hv; exact absurd hv (not_mem_zero v)
    · intro mid o rest heq hoW self start ho
      rcases split_cons heq with ⟨rfl, rfl⟩ | ⟨mid', rfl, heq'⟩
      · exact absurd hoW hw
      · exact I.write mid' o rest heq' hoW self start ho
    · intro mid o rest heq ht self start ho
      rcases split_cons heq with ⟨rfl, rfl⟩ | ⟨mid', rfl, heq'⟩
      · cases ho with
        | access hu => exact ⟨_, .inr (mem_or.2 (.inr hu)), .inl rfl⟩
      · obtain ⟨w, h1, h2⟩ := I.all mid' o rest heq' ht self start ho
        exact ⟨w, h1.imp id fun h => mem_or.2 (.inl h), h2⟩

/-- An accepted barrier keeps the invariant. -/
theorem Inv.barrier {h : List Event} {c c' : Cell} (I : Inv h c) {b : Barrier}
    (hc : c.barrier b = some c') : Inv (.barrier b :: h) c' := by
  unfold Cell.barrier at hc
  split at hc
  case isFalse => cases hc
  rename_i hs
  simp only [Bool.and_eq_true] at hs
  have hwr := UseSet.subset_iff.1 hs.1.2
  split at hc
  · rename_i hl
    have hl : b.old = b.new := by simpa using hl
    have hnt : (Event.barrier b).touches = false := by simp [Event.touches, hl]
    have hnw : (Event.barrier b).isWrite = false := by simp [Event.isWrite, hl]
    injection hc with hc; subst hc
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rintro ⟨o, ho, hoW⟩
      rcases List.mem_cons.1 ho with rfl | ho
      · simp [hnw] at hoW
      · exact I.nonempty ⟨o, ho, hoW⟩
    · intro mid o rest heq hoW self start ho v hv
      rcases split_cons heq with ⟨rfl, rfl⟩ | ⟨mid', rfl, heq'⟩
      · simp [hnw] at hoW
      · rcases mem_or.1 hv with hv | hv
        · exact .inl (I.visible mid' o rest heq' hoW self start ho v hv)
        · obtain ⟨w, h1, h2⟩ := I.write mid' o rest heq' hoW self start ho
          exact .inr ⟨hv, w, hwr w h1, h2⟩
    · intro mid o rest heq ht self start ho v hv
      rcases split_cons heq with ⟨rfl, rfl⟩ | ⟨mid', rfl, heq'⟩
      · simp [hnt] at ht
      · dsimp only at hv
        split at hv
        · rename_i hrd
          have hrd := UseSet.subset_iff.1 hrd
          rcases mem_or.1 hv with hv | hv
          · exact .inl (I.ready mid' o rest heq' ht self start ho v hv)
          · obtain ⟨w, h1, h2⟩ := I.all mid' o rest heq' ht self start ho
            exact .inr ⟨hv, w, h1.elim (hwr w) (hrd w), h2⟩
        · exact .inl (I.ready mid' o rest heq' ht self start ho v hv)
    · intro mid o rest heq hoW self start ho
      rcases split_cons heq with ⟨rfl, rfl⟩ | ⟨mid', rfl, heq'⟩
      · simp [hnw] at hoW
      · obtain ⟨w, h1, h2⟩ := I.write mid' o rest heq' hoW self start ho
        exact ⟨w, h1, h2.imp id .inl⟩
    · intro mid o rest heq ht self start ho
      rcases split_cons heq with ⟨rfl, rfl⟩ | ⟨mid', rfl, heq'⟩
      · simp [hnt] at ht
      · obtain ⟨w, h1, h2⟩ := I.all mid' o rest heq' ht self start ho
        exact ⟨w, h1, h2.imp id .inl⟩
  · rename_i hl
    have hl : b.old ≠ b.new := by simpa using hl
    split at hc
    case isFalse => cases hc
    rename_i hrd
    simp only [Bool.and_eq_true, bne_iff_ne] at hrd
    obtain ⟨d, hd⟩ := exists_mem hrd.2
    have hrd := UseSet.subset_iff.1 hrd.1
    injection hc with hc; subst hc
    have key : ∀ mid o rest, Event.barrier b :: h = mid ++ o :: rest → o.touches = true →
        ∀ self start, Origin o self start → ∀ v, Mem v b.dst → After self start mid v := by
      intro mid o rest heq ht self start ho v hv
      rcases split_cons heq with ⟨rfl, rfl⟩ | ⟨mid', rfl, heq'⟩
      · cases ho with
        | transition => exact hv
      · obtain ⟨w, h1, h2⟩ := I.all mid' o rest heq' ht self start ho
        exact .inr ⟨hv, w, h1.elim (hwr w) (hrd w), h2⟩
    refine ⟨fun _ => ⟨d, hd⟩, ?_, key, ?_, ?_⟩
    · intro mid o rest heq hoW; exact key mid o rest heq (touches_of_isWrite hoW)
    · intro mid o rest heq hoW self start ho
      exact ⟨d, hd, .inr (key mid o rest heq (touches_of_isWrite hoW) self start ho d hd)⟩
    · intro mid o rest heq ht self start ho
      exact ⟨d, .inl hd, .inr (key mid o rest heq ht self start ho d hd)⟩

/-! ## One cell -/

/-- One event on one cell. -/
def Event.apply (c : Cell) : Event → Option Cell
  | .access a => c.access a
  | .barrier b => c.barrier b

/-- Run events, oldest first. -/
def runTrace (c : Cell) : List Event → Option Cell
  | [] => some c
  | e :: es => (e.apply c).bind (runTrace · es)

theorem runTrace_append (es fs : List Event) : ∀ c : Cell,
    runTrace c (es ++ fs) = (runTrace c es).bind (runTrace · fs) := by
  induction es with
  | nil => intro c; rfl
  | cons e es ih =>
    intro c
    simp only [List.cons_append, runTrace]
    cases e.apply c <;> simp [ih]

/-! ## Whole programs -/

section Programs

variable {κ α : Type} [BEq κ] [LawfulBEq κ] [Hashable κ] [LawfulHashable κ]

/-- The events of an operation, each with its cell. -/
def flat : Op κ α → List (κ × Event)
  | .barriers bs => bs.map fun (k, b) => (k, .barrier b)
  | .step st => st.accesses.map fun (k, a) => (k, .access a)

/-- What a list of events does to the cell `k`. -/
def only (k : κ) (l : List (κ × Event)) : List Event :=
  l.filterMap fun (j, e) => if j == k then some e else none

/-- What a program does to the cell `k`: its projection to one factor. -/
def trace (k : κ) (p : List (Op κ α)) : List Event := only k (p.flatMap flat)

def execFlat (s : Cells κ) : List (κ × Event) → Option (Cells κ)
  | [] => some s
  | (k, e) :: l => (e.apply (s.get k)).bind fun c => execFlat (s.insert k c) l

omit [LawfulBEq κ] [LawfulHashable κ] in
theorem execFlat_append (l m : List (κ × Event)) : ∀ s : Cells κ,
    execFlat s (l ++ m) = (execFlat s l).bind (execFlat · m) := by
  induction l with
  | nil => intro s; rfl
  | cons p l ih =>
    intro s
    obtain ⟨k, e⟩ := p
    simp only [List.cons_append, execFlat]
    cases e.apply (s.get k) <;> simp [ih]

omit [LawfulBEq κ] [LawfulHashable κ] in
theorem exec_eq_flat (op : Op κ α) (s : Cells κ) : s.exec op = execFlat s (flat op) := by
  cases op with
  | barriers bs =>
    simp only [Cells.exec, flat]
    induction bs generalizing s with
    | nil => rfl
    | cons p bs ih =>
      simp only [Cells.execBarriers, List.map_cons, execFlat, Event.apply, Option.bind_eq_bind]
      cases (s.get p.1).barrier p.2 <;> simp [ih]
  | step st =>
    simp only [Cells.exec, flat]
    generalize st.accesses = l
    induction l generalizing s with
    | nil => rfl
    | cons p l ih =>
      simp only [Cells.execAccesses, List.map_cons, execFlat, Event.apply, Option.bind_eq_bind]
      cases (s.get p.1).access p.2 <;> simp [ih]

omit [LawfulBEq κ] [LawfulHashable κ] in
theorem execAll_eq_flat (p : List (Op κ α)) : ∀ s : Cells κ,
    s.execAll p = execFlat s (p.flatMap flat) := by
  induction p with
  | nil => intro s; rfl
  | cons op p ih =>
    intro s
    rw [List.flatMap_cons, execFlat_append, ← exec_eq_flat]
    simp only [Cells.execAll, Option.bind_eq_bind]
    cases s.exec op <;> simp [ih]

omit [LawfulBEq κ] [Hashable κ] [LawfulHashable κ] in
theorem only_cons (k j : κ) (e : Event) (l : List (κ × Event)) :
    only k ((j, e) :: l) = if j == k then e :: only k l else only k l := by
  unfold only
  rw [List.filterMap_cons]
  by_cases h : (j == k) = true <;> simp [h]

theorem execFlat_get (l : List (κ × Event)) : ∀ (s s' : Cells κ), execFlat s l = some s' →
    ∀ k, runTrace (s.get k) (only k l) = some (s'.get k) := by
  induction l with
  | nil => intro s s' h k; simp only [execFlat, Option.some.injEq] at h; subst h; rfl
  | cons p l ih =>
    obtain ⟨j, e⟩ := p
    intro s s' h k
    simp only [execFlat] at h
    obtain ⟨c, hc, h⟩ := Option.bind_eq_some_iff.1 h
    have := ih _ _ h k
    rw [Cells.get_insert] at this
    rw [only_cons]
    by_cases hj : (j == k) = true
    · have : j = k := by simpa using hj
      subst this
      simp_all [runTrace]
    · simp_all

/-- **Each cell sees only its own events.** -/
theorem execAll_get {p : List (Op κ α)} {s s' : Cells κ} (h : s.execAll p = some s') (k : κ) :
    runTrace (s.get k) (trace k p) = some (s'.get k) :=
  execFlat_get _ _ _ (execAll_eq_flat p s ▸ h) k

/-- One more event that the rules accept brings no race. -/
theorem raceFree_cons {h : List Event} {c c' : Cell} (I : Inv h c) (hf : RaceFree h) {e : Event}
    (hc : e.apply c = some c') : RaceFree (e :: h) := by
  refine ⟨hf, ?_⟩
  intro mid o rest heq ht hconf self start ho
  have hot : o.touches = true := by
    cases ho with
    | access => rfl
    | transition h => simpa [Event.touches] using h
  cases e with
  | access a =>
    intro v hv
    simp only [Event.apply, Cell.access] at hc
    split at hc
    case isFalse => cases hc
    rename_i hs
    have hs := safe_scopes hs
    by_cases hoW : o.isWrite = true
    · exact I.visible mid o rest heq hoW self start ho v (hs.1 v hv)
    · have haW : a.uses.writes = true := by
        rcases Bool.or_eq_true _ _ ▸ hconf with h | h
        · exact absurd h hoW
        · exact h
      exact I.ready mid o rest heq hot self start ho v (hs.2 haW v hv)
  | barrier b =>
    have hl : b.old ≠ b.new := by simpa [Event.touches] using ht
    obtain ⟨w, h2, h3⟩ := I.all mid o rest heq hot self start ho
    simp only [Event.apply, Cell.barrier] at hc
    split at hc
    case isFalse => cases hc
    rename_i hs
    simp only [Bool.and_eq_true] at hs
    split at hc
    · rename_i he; exact absurd (by simpa using he) hl
    · split at hc
      case isFalse => cases hc
      rename_i hrd
      simp only [Bool.and_eq_true] at hrd
      exact ⟨w, h2.elim (UseSet.subset_iff.1 hs.1.2 w) (UseSet.subset_iff.1 hrd.1 w), h3⟩

theorem runTrace_raceFree (es : List Event) : ∀ {h : List Event} {c c' : Cell}, Inv h c →
    RaceFree h → runTrace c es = some c' → Inv (es.reverse ++ h) c' ∧ RaceFree (es.reverse ++ h) := by
  induction es with
  | nil => intro h c c' I hf hc; simp only [runTrace, Option.some.injEq] at hc; subst hc; exact ⟨I, hf⟩
  | cons e es ih =>
    intro h c c' I hf hc
    obtain ⟨c1, h1, h2⟩ := Option.bind_eq_some_iff.1 hc
    have I1 : Inv (e :: h) c1 := by
      cases e with
      | access a => exact I.access h1
      | barrier b => exact I.barrier h1
    simpa using ih I1 (raceFree_cons I hf h1) h2

/-- `past k` is what has happened to the cell `k` since it was created, newest first. It has no
race, and the state of the cell describes it. -/
def Explains (past : κ → List Event) (s : Cells κ) : Prop :=
  ∀ k, Inv (past k) (s.get k) ∧ RaceFree (past k)

omit [LawfulBEq κ] [LawfulHashable κ] in
theorem explains_empty : Explains (fun _ => []) ({} : Cells κ) :=
  fun k => ⟨by simpa [Cells.get] using Inv.nil .undefined, trivial⟩

theorem Explains.set {past : κ → List Event} {s : Cells κ} (h : Explains past s) (k : κ)
    {c : Cell} {es : List Event} (hc : Inv es c ∧ RaceFree es) :
    Explains (fun j => if k == j then es else past j) (s.insert k c) := by
  intro j
  rw [Cells.get_insert]
  by_cases hj : (k == j) = true
  · simpa [hj] using hc
  · simpa [hj] using h j

/-- Creating a resource gives it a fresh cell. -/
theorem Explains.create {past : κ → List Event} {s : Cells κ} (h : Explains past s) (k : κ)
    (l : Layout) : Explains (fun j => if k == j then [] else past j) (s.insert k (.fresh l)) :=
  h.set k ⟨.nil l, trivial⟩

/-- Destroying a resource. Its handle never names another one, so the next access to `k` can only be
the first access to something new. -/
theorem Explains.erase {past : κ → List Event} {s : Cells κ} (h : Explains past s) (k : κ) :
    Explains (fun j => if k == j then [] else past j) (s.erase k) := by
  intro j
  by_cases hj : (k == j) = true
  · have : Cells.get (s.erase k) j = .fresh .undefined := by
      simp [Cells.get, Std.HashMap.getD_erase, hj]
    rw [this]
    simpa [hj] using And.intro (Inv.nil .undefined) (show RaceFree [] from trivial)
  · have : Cells.get (s.erase k) j = s.get j := by
      simp [Cells.get, Std.HashMap.getD_erase, hj]
    rw [this]
    simpa [hj] using h j

/-- The system hands over an image like a transition that the uses in `present` wait for. -/
def acquisition (l : Layout) : Event := .barrier ⟨0#32, Use.present, .undefined, l⟩

/-- Acquiring a swapchain image. -/
theorem Explains.acquire {past : κ → List Event} {s : Cells κ} (h : Explains past s) (k : κ)
    (l : Layout) :
    Explains (fun j => if k == j then [acquisition l] else past j) (s.insert k (.acquired l)) := by
  have hp : Mem 15 Use.present := by decide
  have key : ∀ mid o rest, [acquisition l] = mid ++ o :: rest → ∀ self start, Origin o self start →
      Reach self start mid 15 := by
    intro mid o rest heq self start ho
    rcases split_cons heq with ⟨rfl, rfl⟩ | ⟨mid', _, h⟩
    · cases ho; exact .inr hp
    · simp at h
  refine h.set k ⟨⟨fun _ => ⟨15, hp⟩, ?_, ?_, ?_, ?_⟩, trivial, ?_⟩
  · intro _ _ _ _ _ _ _ _ v hv; exact absurd hv (not_mem_zero v)
  · intro _ _ _ _ _ _ _ _ v hv; exact absurd hv (not_mem_zero v)
  · intro mid o rest heq _ self start ho; exact ⟨15, hp, key mid o rest heq self start ho⟩
  · intro mid o rest heq _ self start ho; exact ⟨15, .inl hp, key mid o rest heq self start ho⟩
  · intro mid o rest heq; simp at heq

/-- What a write on one queue is to the others: a transition that every use on the device waits for. -/
def arrival (l : Layout) : Event := .barrier ⟨0#32, Use.device, .undefined, l⟩

theorem inv_received (l : Layout) : Inv [arrival l] (.received l) ∧ RaceFree [arrival l] := by
  have hh : Mem 21 Use.handover := by decide
  have ha : Mem 21 Use.device := by decide
  have key : ∀ mid o rest, [arrival l] = mid ++ o :: rest → ∀ self start, Origin o self start →
      ∀ v, Mem v Use.device → After self start mid v := by
    intro mid o rest heq self start ho v hv
    rcases split_cons heq with ⟨rfl, rfl⟩ | ⟨mid', _, h⟩
    · cases ho; exact hv
    · simp at h
  refine ⟨⟨fun _ => ⟨21, hh⟩, ?_, ?_, ?_, ?_⟩, trivial, ?_⟩
  · exact fun mid o rest heq _ => key mid o rest heq
  · exact fun mid o rest heq _ => key mid o rest heq
  · exact fun mid o rest heq _ self start ho => ⟨21, hh, .inr (key mid o rest heq self start ho 21 ha)⟩
  · exact fun mid o rest heq _ self start ho =>
      ⟨21, .inl hh, .inr (key mid o rest heq self start ho 21 ha)⟩
  · intro mid o rest heq; simp at heq

/-- Running a program adds its traces to the past, and no race. -/
theorem Explains.exec {past : κ → List Event} {s s' : Cells κ} {p : List (Op κ α)}
    (h : Explains past s) (hp : s.execAll p = some s') :
    Explains (fun k => (trace k p).reverse ++ past k) s' :=
  fun k => runTrace_raceFree _ (h k).1 (h k).2 (execAll_get hp k)

/-- **A planned program has no race on any cell**, counting everything submitted before it. The
first part of the conclusion is the hypothesis for the next submission. -/
theorem plan_raceFree {past : κ → List Event} {s : Cells κ} (h : Explains past s)
    (p : List (Step κ α)) :
    Explains (fun k => (trace k (plan s p).1).reverse ++ past k) (plan s p).2 ∧
      ∀ k, RaceFree ((trace k (plan s p).1).reverse ++ past k) :=
  have h' := h.exec (plan_sound p s)
  ⟨h', fun k => (h' k).2⟩

end Programs

theorem runTrace_reverse (h : List Event) (c : Cell) : runTrace c h.reverse = run c h := by
  induction h with
  | nil => rfl
  | cons e h ih =>
    rw [List.reverse_cons, runTrace_append, ih]
    cases e <;> cases hr : run c h <;> simp [run, runTrace, Event.apply, hr]

/-- **Soundness of the hazard rules for one cell.** A history that the rules accept has no race. -/
theorem run_raceFree {l : Layout} {h : List Event} {c : Cell}
    (hc : run (.fresh l) h = some c) : RaceFree h := by
  have := runTrace_raceFree h.reverse (Inv.nil l) (h := []) trivial (c' := c)
    (by rw [runTrace_reverse]; exact hc)
  simpa using this.2

end LRHI.Race
