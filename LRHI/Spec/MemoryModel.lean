module

public import LRHI.Core.Race
public import LRHI.Backend.Vulkan
public import LRHI.Backend.Metal

/-!
# The hazard rules against Khronos's memory model

Khronos publishes the Vulkan memory model as a formal text, `alloy/spirv.als` in
https://github.com/KhronosGroup/Vulkan-MemoryModel. `Execution` is the part of it that API commands
use: plain reads and writes, availability and visibility operations on the device domain, program
order, and system-synchronizes-with (`ssw`). Shader atomics, fences and scopes are left out, because
no event here is one. All events are about one memory location.

`translate` turns a history of `LRHI.Core.Race` into such an execution, and the theorems compare
the two notions of a race:

- in this fragment, accepted histories have no race between distinct events (`accepted_no_data_race`);
- for accesses that only read or only write, the two notions agree (`raceFree_iff`).

`tests/litmus` runs the same comparison on Khronos's own file, with Alloy.
-/

@[expose] public section

namespace LRHI.Spec.MemoryModel

open LRHI.Race

open Relation (TransGen)

/-! ## The fragment of `spirv.als` -/

structure Execution (E : Type) where
  read : E → Prop
  write : E → Prop
  /-- `AVDEVICE` and `VISDEVICE`. -/
  avail : E → Prop
  vis : E → Prop
  sthd : E → E → Prop
  po : E → E → Prop
  ssw : E → E → Prop

namespace Execution

variable {E : Type} (X : Execution E)

/-- `hb`. Without fences and atomics, inter-thread-happens-before is `^ssw`. -/
def hb (a b : E) : Prop := TransGen X.ssw a b ∨ X.po a b

/-- `locord`, with the cases that this fragment can reach. -/
def locord (a b : E) : Prop :=
  (X.hb a b ∧ X.sthd a b) ∨
  (X.read a ∧ TransGen X.ssw a b) ∨
  (X.write a ∧ X.write b ∧ ∃ v, X.avail v ∧ X.hb a v ∧ X.hb v b) ∨
  (X.write a ∧ X.read b ∧ ∃ v w, X.avail v ∧ X.vis w ∧ X.hb a v ∧ X.hb v w ∧ X.hb w b)

/-- `dr`. -/
def race (a b : E) : Prop :=
  a ≠ b ∧ ((X.write a ∧ (X.write b ∨ X.read b)) ∨ (X.read a ∧ X.write b)) ∧
  ¬ X.locord a b ∧ ¬ X.locord b a

end Execution

/-! ## Histories as executions -/

/-- What an event of a history is made of. An access has one memory access for each use. A barrier
is a thread: make available, then for a layout transition write and make that available, then make
visible. -/
inductive Part where
  | use (u : Nat)
  | avail
  | transition
  | avail2
  | visible
  deriving DecidableEq

/-- The event at position `i`, counted from the oldest. -/
def At (h : List Event) (i : Nat) (e : Event) : Prop :=
  ∃ mid rest, h = mid ++ e :: rest ∧ rest.length = i

def Part.ofEvent : Event → Part → Prop
  | .access a, .use u => Mem u a.uses
  | .barrier _, .avail | .barrier _, .visible => True
  | .barrier b, .transition | .barrier b, .avail2 => b.old ≠ b.new
  | _, _ => False

def Part.rank : Part → Nat
  | .use _ => 0
  | .avail => 1
  | .transition => 2
  | .avail2 => 3
  | .visible => 4

abbrev Node := Nat × Part

/-- The bits of `UseSet.writeMask`. -/
def writesBit (u : Nat) : Prop := 16 ≤ u

/-- An execution dependency from one event straight to a later one: a scope that both name. -/
def Link : Event → Part → Event → Part → Prop
  | .access _, .use u, .barrier b, _ => Mem u b.src
  | .barrier b, _, .access _, .use v => Mem v b.dst
  | .barrier b, _, .barrier b', _ => ∃ w, Mem w b.dst ∧ Mem w b'.src
  | _, _, _, _ => False

def IsNode (h : List Event) (n : Node) : Prop := ∃ e, At h n.1 e ∧ n.2.ofEvent e

def translate (h : List Event) : Execution Node where
  read n := IsNode h n ∧ ∃ u, n.2 = .use u ∧ ¬ writesBit u
  write n := IsNode h n ∧ ((∃ u, n.2 = .use u ∧ writesBit u) ∨ n.2 = .transition)
  avail n := IsNode h n ∧ (n.2 = .avail ∨ n.2 = .avail2)
  vis n := IsNode h n ∧ n.2 = .visible
  sthd n m := n.1 = m.1
  po n m := n.1 = m.1 ∧ (∃ b, At h n.1 (.barrier b)) ∧ IsNode h n ∧ IsNode h m ∧ n.2.rank < m.2.rank
  ssw n m := n.1 < m.1 ∧ ∃ e f, At h n.1 e ∧ At h m.1 f ∧ n.2.ofEvent e ∧ m.2.ofEvent f ∧
    Link e n.2 f m.2

/-- No two events of a history race. What the uses of a single access do to each other is up to
the command, so they are left out. -/
def NoDataRace (h : List Event) : Prop := ∀ n m, (translate h).race n m → n.1 = m.1

/-! ## Positions -/

theorem At.unique {h : List Event} {i : Nat} {e f : Event} (h1 : At h i e) (h2 : At h i f) :
    e = f := by
  obtain ⟨m1, r1, h1, l1⟩ := h1
  obtain ⟨m2, r2, h2, l2⟩ := h2
  have := List.append_inj_right' (h1.symm.trans h2) (by simp [l1, l2])
  exact (List.cons.inj this).1

/-- The history around two positions. -/
theorem At.split {h : List Event} {i j : Nat} {e f : Event} (he : At h i e) (hf : At h j f)
    (hij : i < j) : ∃ l mid rest, h = l ++ f :: (mid ++ e :: rest) ∧ rest.length = i ∧
      (mid ++ e :: rest).length = j := by
  obtain ⟨m1, r1, h1, l1⟩ := he
  obtain ⟨m2, r2, h2, l2⟩ := hf
  have h12 := h1.symm.trans h2
  rcases List.append_eq_append_iff.1 h12 with ⟨t, ht1, ht2⟩ | ⟨t, ht1, ht2⟩
  · have := congrArg List.length ht2
    simp at this; omega
  · cases t with
    | nil => simp at ht2; have := congrArg List.length ht2.2; omega
    | cons x t =>
      simp only [List.cons_append, List.cons.injEq] at ht2
      refine ⟨m2, t, r1, by rw [h2, ht2.2], l1, by rw [← ht2.2]; exact l2⟩

theorem At.mid {l mid rest : List Event} {e f : Event} :
    At (l ++ f :: (mid ++ e :: rest)) rest.length e :=
  ⟨l ++ f :: mid, rest, by simp, rfl⟩

theorem ssw_barrier_left {h : List Event} {i : Nat} {p q : Part} {m : Node} {b : Barrier}
    (hb : At h i (.barrier b)) (hq : q.ofEvent (.barrier b)) (hs : (translate h).ssw (i, p) m) :
    (translate h).ssw (i, q) m := by
  obtain ⟨hlt, e, f, he, hf, _, hpf, hl⟩ := hs
  cases At.unique he hb
  refine ⟨hlt, _, f, hb, hf, hq, hpf, ?_⟩
  cases f <;> cases hm : m.2 <;> simp_all only [Link] <;> assumption

theorem ssw_barrier_right {h : List Event} {j : Nat} {p q : Part} {n : Node} {b : Barrier}
    (hb : At h j (.barrier b)) (hq : q.ofEvent (.barrier b)) (hs : (translate h).ssw n (j, p)) :
    (translate h).ssw n (j, q) := by
  obtain ⟨hlt, e, f, he, hf, hpe, _, hl⟩ := hs
  cases At.unique hf hb
  refine ⟨hlt, e, _, he, hb, hpe, hq, ?_⟩
  cases e <;> cases hn : n.2 <;> simp_all only [Link] <;> assumption

theorem path_lt {h : List Event} {n m : Node} (hp : TransGen (translate h).ssw n m) : n.1 < m.1 := by
  induction hp with
  | single h => exact h.1
  | tail _ h ih => exact Nat.lt_trans ih h.1

theorem path_left {h : List Event} {i : Nat} {p q : Part} {m : Node} {b : Barrier}
    (hb : At h i (.barrier b)) (hq : q.ofEvent (.barrier b))
    (hp : TransGen (translate h).ssw (i, p) m) : TransGen (translate h).ssw (i, q) m := by
  induction hp with
  | single h => exact .single (ssw_barrier_left hb hq h)
  | tail _ h ih => exact ih.tail h

theorem path_right {h : List Event} {j : Nat} {p q : Part} {n : Node} {b : Barrier}
    (hb : At h j (.barrier b)) (hq : q.ofEvent (.barrier b))
    (hp : TransGen (translate h).ssw n (j, p)) : TransGen (translate h).ssw n (j, q) := by
  cases hp with
  | single h => exact .single (ssw_barrier_right hb hq h)
  | tail hp h => exact hp.tail (ssw_barrier_right hb hq h)

theorem node_of {h : List Event} {n : Node} {b : Barrier} (hb : At h n.1 (.barrier b))
    (hn : IsNode h n) : n.2.ofEvent (.barrier b) := by
  obtain ⟨e, he, hp⟩ := hn
  cases At.unique he hb
  exact hp

/-- In this fragment, happens-before is transitive. In the full model it is not. -/
theorem hb_trans {h : List Event} {a b c : Node} (h1 : (translate h).hb a b)
    (h2 : (translate h).hb b c) : (translate h).hb a c := by
  obtain ⟨i, p⟩ := a
  obtain ⟨j, q⟩ := b
  obtain ⟨k, r⟩ := c
  rcases h1 with h1 | ⟨h1, ⟨x, hx⟩, h1n, h1m, hr1⟩ <;> rcases h2 with h2 | ⟨h2, ⟨y, hy⟩, h2n, h2m, hr2⟩
  · exact .inl (h1.trans h2)
  · simp only at h2; subst h2
    exact .inl (path_right hy (node_of (n := (j, r)) hy h2m) h1)
  · simp only at h1; subst h1
    exact .inl (path_left hx (node_of (n := (i, p)) hx h1n) h2)
  · simp only at h1 h2; subst h1 h2
    exact .inr ⟨rfl, ⟨x, hx⟩, h1n, h2m, Nat.lt_trans hr1 hr2⟩

theorem hb_path {h : List Event} {a b : Node} (hh : (translate h).hb a b) (hlt : a.1 < b.1) :
    TransGen (translate h).ssw a b := by
  rcases hh with hh | hh
  · exact hh
  · have := hh.1; omega

theorem locord_path {h : List Event} {a b : Node} (hl : (translate h).locord a b)
    (hlt : a.1 < b.1) : TransGen (translate h).ssw a b := by
  rcases hl with ⟨_, he⟩ | ⟨_, hp⟩ | ⟨_, _, v, _, h1, h2⟩ | ⟨_, _, v, w, _, _, h1, h2, h3⟩
  · simp only [translate] at he; omega
  · exact hp
  · exact hb_path (hb_trans h1 h2) hlt
  · exact hb_path (hb_trans (hb_trans h1 h2) h3) hlt

theorem hb_le {h : List Event} {a b : Node} (hh : (translate h).hb a b) : a.1 ≤ b.1 := by
  rcases hh with hh | hh
  · exact Nat.le_of_lt (path_lt hh)
  · exact Nat.le_of_eq hh.1

theorem locord_le {h : List Event} {a b : Node} (hl : (translate h).locord a b) : a.1 ≤ b.1 := by
  rcases hl with ⟨h, _⟩ | ⟨_, hp⟩ | ⟨_, _, v, _, h1, h2⟩ | ⟨_, _, v, w, _, _, h1, h2, h3⟩
  · exact hb_le h
  · exact Nat.le_of_lt (path_lt hp)
  · exact Nat.le_trans (hb_le h1) (hb_le h2)
  · exact Nat.le_trans (hb_le h1) (Nat.le_trans (hb_le h2) (hb_le h3))

/-! ## Dependency chains are paths -/

theorem After.mono {self start : Nat → Prop} {mid : List Event} {v : Nat} :
    ∀ l, After self start mid v → After self start (l ++ mid) v := by
  intro l h
  induction l with
  | nil => exact h
  | cons e l ih =>
    cases e with
    | access _ => exact ih
    | barrier _ => exact .inl ih

/-- The node of an origin. -/
def Starts (o : Event) (self start : Nat → Prop) (p : Part) : Prop :=
  (∃ a u, o = .access a ∧ p = .use u ∧ Mem u a.uses ∧ self = (· = u) ∧ start = fun _ => False) ∨
  (∃ b, o = .barrier b ∧ b.old ≠ b.new ∧ p.ofEvent (.barrier b) ∧
    self = (fun _ => False) ∧ start = (Mem · b.dst))

/-- What it means for a part of the later event to wait. -/
def Waits (self start : Nat → Prop) (mid : List Event) : Event → Part → Prop
  | .access _, .use v => After self start mid v
  | .barrier b, _ => ∃ w, Mem w b.src ∧ (self w ∨ After self start mid w)
  | _, _ => False

/-- From a chain to a path: the chain ends in a barrier that names `v`, and the origin reaches that
barrier or is that barrier. -/
theorem chain_path {h rest : List Event} {o : Event} {self start : Nat → Prop} {p : Part}
    (hs : Starts o self start p) : ∀ (mid l : List Event) (v : Nat), h = l ++ (mid ++ o :: rest) →
    After self start mid v → ∃ j b, At h j (.barrier b) ∧ Mem v b.dst ∧
      j < (mid ++ o :: rest).length ∧
      ((j = rest.length ∧ o = .barrier b) ∨
        ∀ q, q.ofEvent (.barrier b) → TransGen (translate h).ssw (rest.length, p) (j, q)) := by
  intro mid
  induction mid with
  | nil =>
    intro l v heq ha
    rcases hs with ⟨_, _, _, _, _, _, rfl⟩ | ⟨b, rfl, _, _, _, rfl⟩
    · exact ha.elim
    · exact ⟨rest.length, b, ⟨l, rest, heq, rfl⟩, ha, by simp, .inl ⟨rfl, rfl⟩⟩
  | cons e mid ih =>
    intro l v heq ha
    have hstep := ih (l ++ [e])
    have heq' : h = (l ++ [e]) ++ (mid ++ o :: rest) := by simp [heq]
    have hold : After self start mid v → ∃ j b, At h j (.barrier b) ∧ Mem v b.dst ∧
        j < (e :: mid ++ o :: rest).length ∧ ((j = rest.length ∧ o = .barrier b) ∨
        ∀ q, q.ofEvent (.barrier b) → TransGen (translate h).ssw (rest.length, p) (j, q)) := by
      intro ha
      obtain ⟨j, b, h1, h2, h3, h4⟩ := hstep v heq' ha
      exact ⟨j, b, h1, h2, by simp at h3 ⊢; omega, h4⟩
    cases e with
    | access a => exact hold ha
    | barrier b =>
      rcases ha with ha | ⟨hv, w, hw, hsw⟩
      · exact hold ha
      · have hat : At h (mid ++ o :: rest).length (.barrier b) := ⟨l, _, by simpa using heq, rfl⟩
        have hato : At h rest.length o := ⟨l ++ .barrier b :: mid, rest, by simp [heq], rfl⟩
        refine ⟨_, b, hat, hv, by simp, .inr fun q hq => ?_⟩
        rcases hsw with hsw | hsw
        · rcases hs with ⟨a, u, rfl, rfl, hu, rfl, _⟩ | ⟨_, _, _, _, rfl, _⟩
          · subst hsw
            exact .single ⟨by simp; omega, _, _, hato, hat, hu, hq, hw⟩
          · exact hsw.elim
        · obtain ⟨j, b', h1, h2, h3, h4⟩ := hstep w heq' hsw
          have hlink : ∀ r, r.ofEvent (.barrier b') →
              (translate h).ssw (j, r) ((mid ++ o :: rest).length, q) := fun r hr =>
            ⟨h3, _, _, h1, hat, hr, hq, by cases r <;> exact ⟨w, h2, hw⟩⟩
          rcases h4 with ⟨rfl, rfl⟩ | h4
          · rcases hs with ⟨_, _, h, _⟩ | ⟨b2, h, _, hp, _⟩
            · cases h
            · cases h; exact .single (hlink p hp)
          · exact (h4 .avail trivial).tail (hlink .avail trivial)

/-- From a path to a chain. -/
theorem path_waits {h rest : List Event} {o : Event} {self start : Nat → Prop} {p : Part}
    (hs : Starts o self start p) (ho : At h rest.length o) {m : Node}
    (hp : TransGen (translate h).ssw (rest.length, p) m) :
    ∀ (l mid : List Event) (f : Event), h = l ++ f :: (mid ++ o :: rest) →
      (mid ++ o :: rest).length = m.1 → Waits self start mid f m.2 := by
  induction hp with
  | @single m hs1 =>
    intro l mid f heq hlen
    obtain ⟨_, e, f', he, hf, _, hpf, hl⟩ := hs1
    cases At.unique he ho
    cases At.unique hf ⟨l, _, heq, hlen⟩
    rcases hs with ⟨a, u, rfl, rfl, hu, rfl, rfl⟩ | ⟨b, rfl, _, _, rfl, rfl⟩
    · cases f with
      | access _ => cases hm : m.2 <;> simp_all [Link]
      | barrier b' => exact ⟨u, hl, .inl rfl⟩
    · have hst : ∀ v, Mem v b.dst → After (fun _ => False) (Mem · b.dst) mid v := fun v hv => by
        have := After.mono (self := fun _ => False) (start := (Mem · b.dst)) (mid := []) (v := v) mid hv
        simpa using this
      cases f with
      | access _ =>
        cases hm : m.2 <;> simp only [hm, Link] at hl
        exact hst _ hl
      | barrier b' =>
        obtain ⟨w, h1, h2⟩ := hl
        exact ⟨w, h2, .inr (hst w h1)⟩
  | @tail k m hp hs1 ih =>
    intro l mid f heq hlen
    obtain ⟨hlt, e, f', he, hf, hpe, hpf, hl⟩ := hs1
    cases At.unique hf ⟨l, _, heq, hlen⟩
    have hk := path_lt hp
    simp only at hk
    obtain ⟨l1, mid1, rest1, h1, h2, h3⟩ := At.split ho he hk
    have hr : rest1 = rest ∧ mid = (List.drop (l.length + 1) l1) ++ e :: mid1 := by
      have hh := heq.symm.trans h1
      have hlen1 : (mid1 ++ o :: rest1).length < (mid ++ o :: rest).length := by omega
      have e1 : l ++ f :: (mid ++ o :: rest) = (l ++ f :: mid) ++ o :: rest := by simp
      have e2 : l1 ++ e :: (mid1 ++ o :: rest1) = (l1 ++ e :: mid1) ++ o :: rest1 := by simp
      rw [e1, e2] at hh
      have hh' := List.append_inj' hh (by simp [h2])
      refine ⟨(List.cons.inj hh'.2).2.symm, ?_⟩
      have h4 := hh'.1
      simp only [List.length_append, List.length_cons] at hlen1
      have h5 := congrArg (List.drop (l.length + 1)) h4
      have h6 := congrArg List.length h4
      simp only [List.length_append, List.length_cons] at h6
      have hle : l.length + 1 ≤ l1.length := by
        omega
      rw [List.drop_append_of_le_length hle] at h5
      rw [← h5, show l ++ f :: mid = (l ++ [f]) ++ mid by simp, List.drop_left' (by simp)]
    obtain ⟨rfl, hmid⟩ := hr
    have hw := ih l1 mid1 e h1 h3
    cases e with
    | access a =>
      cases hq : k.2 <;> simp only [hq, Waits] at hw
      rename_i u
      cases f with
      | access _ => simp [hq, Link] at hl
      | barrier b' =>
        simp only [hq, Link] at hl
        refine ⟨u, hl, .inr ?_⟩
        rw [hmid]
        have := After.mono (List.drop (l.length + 1) l1 ++ [.access a]) hw
        simpa using this
    | barrier b =>
      have hb : ∀ v, Mem v b.dst → After self start mid v := by
        intro v hv
        rw [hmid]
        exact After.mono _ (.inr ⟨hv, hw⟩)
      cases f with
      | access _ =>
        cases hm : m.2 <;> simp only [hm, Link] at hl
        exact hb _ hl
      | barrier b' =>
        obtain ⟨w, h4, h5⟩ := hl
        exact ⟨w, h5, .inr (hb w h4)⟩

/-! ## Comparing the two notions of a race -/

theorem writes_iff {u : UseSet} : u.writes = true ↔ ∃ i, Mem i u ∧ writesBit i := by
  have hmask : ∀ i, UseSet.writeMask.getLsbD i = decide (16 ≤ i ∧ i < 32) := by
    intro i
    by_cases h : i < 32
    · have : ∀ j : Fin 32, UseSet.writeMask.getLsbD j = decide (16 ≤ j.1 ∧ j.1 < 32) := by decide
      exact this ⟨i, h⟩
    · rw [BitVec.getLsbD_of_ge _ _ (by omega)]
      simp [h]
  simp only [UseSet.writes, bne_iff_ne]
  constructor
  · intro h
    obtain ⟨i, hi⟩ := exists_mem h
    simp only [Mem, BitVec.getLsbD_and, Bool.and_eq_true, hmask, decide_eq_true_eq] at hi
    exact ⟨i, hi.1, hi.2.1⟩
  · rintro ⟨i, h1, h2⟩ h0
    have h3 : (u &&& UseSet.writeMask).getLsbD i = true := by
      rw [BitVec.getLsbD_and, h1, hmask]
      simpa using ⟨h2, BitVec.lt_of_getLsbD h1⟩
    rw [h0] at h3
    simp at h3

theorem _root_.LRHI.Race.RaceFree.at {h : List Event} : RaceFree h → ∀ l mid rest o f,
    h = l ++ f :: (mid ++ o :: rest) → f.touches = true → (o.isWrite || f.isWrite) = true →
    ∀ self start, Origin o self start → WaitsFor self start mid f := by
  intro hr l
  induction l generalizing h with
  | nil => intro mid rest o f heq; subst heq; exact hr.2 mid o rest rfl
  | cons e l ih => intro mid rest o f heq; subst heq; exact ih hr.1 mid rest o f rfl

/-- An access or a transition, as a node. -/
def Touch (h : List Event) (n : Node) : Prop := (translate h).read n ∨ (translate h).write n

/-- The origin that belongs to a node. -/
theorem origin_of {h : List Event} {n : Node} {e : Event} (hn : Touch h n) (he : At h n.1 e) :
    ∃ self start, Origin e self start ∧ Starts e self start n.2 := by
  have : IsNode h n ∧ ((∃ u, n.2 = .use u) ∨ n.2 = .transition) := by
    rcases hn with ⟨h1, u, h2, _⟩ | ⟨h1, ⟨u, h2, _⟩ | h2⟩
    · exact ⟨h1, .inl ⟨u, h2⟩⟩
    · exact ⟨h1, .inl ⟨u, h2⟩⟩
    · exact ⟨h1, .inr h2⟩
  obtain ⟨⟨e', he', hp⟩, hk⟩ := this
  cases At.unique he he'
  rcases hk with ⟨u, hu⟩ | hu <;> rw [hu] at hp ⊢ <;> cases e <;> simp only [Part.ofEvent] at hp
  · exact ⟨_, _, .access hp, .inl ⟨_, _, rfl, rfl, hp, rfl, rfl⟩⟩
  · exact ⟨_, _, .transition hp, .inr ⟨_, rfl, hp, hp, rfl, rfl⟩⟩

theorem touches_of {h : List Event} {n : Node} {e : Event} (hn : Touch h n) (he : At h n.1 e) :
    e.touches = true := by
  obtain ⟨_, _, ho, _⟩ := origin_of hn he
  cases ho with
  | access => rfl
  | transition h => simpa [Event.touches] using h

theorem isWrite_of {h : List Event} {n : Node} {e : Event} (hn : (translate h).write n)
    (he : At h n.1 e) : e.isWrite = true := by
  obtain ⟨⟨e', he', hp⟩, hk⟩ := hn
  cases At.unique he he'
  rcases hk with ⟨u, hu, hw⟩ | hu <;> rw [hu] at hp <;> cases e <;> simp only [Part.ofEvent] at hp
  · exact writes_iff.2 ⟨u, hp, hw⟩
  · simpa [Event.isWrite] using hp

/-- A chain orders the two nodes in Khronos's sense: with the availability and the visibility
operation on the way, not only an execution dependency. -/
theorem locord_of_waits {h l mid rest : List Event} {o f : Event} {n m : Node}
    {self start : Nat → Prop} (heq : h = l ++ f :: (mid ++ o :: rest)) (hn1 : rest.length = n.1)
    (hm1 : (mid ++ o :: rest).length = m.1) (hn : Touch h n) (hm : Touch h m)
    (hs : Starts o self start n.2) (hw : WaitsFor self start mid f) :
    (translate h).locord n m := by
  obtain ⟨i, p⟩ := n
  obtain ⟨k, q⟩ := m
  simp only at hn1 hm1 hs
  subst hn1 hm1
  have hato : At h rest.length o := by rw [heq]; exact At.mid
  have hatf : At h (mid ++ o :: rest).length f := ⟨l, _, heq, rfl⟩
  have heq2 : h = (l ++ [f]) ++ (mid ++ o :: rest) := by simp [heq]
  have hqf : q.ofEvent f := by
    rcases hm with ⟨⟨e, he, hp⟩, _⟩ | ⟨⟨e, he, hp⟩, _⟩ <;> (cases At.unique he hatf; exact hp)
  have hpo : p.ofEvent o := by
    rcases hn with ⟨⟨e, he, hp⟩, _⟩ | ⟨⟨e, he, hp⟩, _⟩ <;> (cases At.unique he hato; exact hp)
  -- A barrier `j` that the origin reaches (or is), and that the later event waits for.
  cases f with
  | access a =>
    cases q <;> simp only [Part.ofEvent] at hqf
    rename_i v
    obtain ⟨j, b, hj, hv, hjlt, hor⟩ := chain_path hs mid (l ++ [.access a]) v heq2 (hw v hqf)
    have hlast : ∀ r, r.ofEvent (.barrier b) →
        (translate h).ssw (j, r) ((mid ++ o :: rest).length, .use v) := fun r hr =>
      ⟨hjlt, _, _, hj, hatf, hr, hqf, by cases r <;> exact hv⟩
    have hvn : IsNode h (j, .visible) := ⟨_, hj, trivial⟩
    have ⟨av, hav, h1, h2⟩ : ∃ av, (translate h).avail (j, av) ∧ (translate h).hb (rest.length, p) (j, av) ∧
        (translate h).hb (j, av) (j, .visible) := by
      rcases hor with ⟨rfl, rfl⟩ | hor
      · have hp : p = .transition := by
          rcases hn with ⟨_, u, h, _⟩ | ⟨_, ⟨u, h, _⟩ | h⟩ <;> simp only at h <;> subst h <;>
            simp_all [Part.ofEvent]
        subst hp
        have h2n : IsNode h (rest.length, .avail2) := ⟨_, hj, hpo⟩
        exact ⟨.avail2, ⟨h2n, .inr rfl⟩, .inr ⟨rfl, ⟨_, hj⟩, ⟨_, hj, hpo⟩, h2n, by simp [Part.rank]⟩,
          .inr ⟨rfl, ⟨_, hj⟩, h2n, hvn, by simp [Part.rank]⟩⟩
      · have h2n : IsNode h (j, .avail) := ⟨_, hj, trivial⟩
        exact ⟨.avail, ⟨h2n, .inl rfl⟩, .inl (hor _ trivial),
          .inr ⟨rfl, ⟨_, hj⟩, h2n, hvn, by simp [Part.rank]⟩⟩
    have h3 : (translate h).hb (j, .visible) ((mid ++ o :: rest).length, .use v) :=
      .inl (.single (hlast _ trivial))
    have hall := hb_trans (hb_trans h1 h2) h3
    rcases hn with hn | hn
    · exact .inr (.inl ⟨hn, hb_path hall (by simp; omega)⟩)
    · rcases hm with hm | hm
      · exact .inr (.inr (.inr ⟨hn, hm, _, _, hav, ⟨hvn, rfl⟩, h1, h2, h3⟩))
      · exact .inr (.inr (.inl ⟨hn, hm, _, hav, h1, hb_trans h2 h3⟩))
  | barrier b' =>
    have hq : q = .transition := by
      rcases hm with ⟨_, u, h, _⟩ | ⟨_, ⟨u, h, _⟩ | h⟩ <;> simp only at h <;> subst h <;>
        simp_all [Part.ofEvent]
    subst hq
    obtain ⟨w, hw1, hw2⟩ := hw
    have havn : IsNode h ((mid ++ o :: rest).length, .avail) := ⟨_, hatf, trivial⟩
    have hpath : TransGen (translate h).ssw (rest.length, p) ((mid ++ o :: rest).length, .avail) := by
      rcases hw2 with hw2 | hw2
      · rcases hs with ⟨a, u, rfl, rfl, hu, rfl, _⟩ | ⟨_, _, _, _, rfl, _⟩
        · subst hw2
          exact .single ⟨by simp; omega, _, _, hato, hatf, hu, trivial, hw1⟩
        · exact hw2.elim
      · obtain ⟨j, b, hj, hv, hjlt, hor⟩ := chain_path hs mid (l ++ [.barrier b']) w heq2 hw2
        have hlink : ∀ r, r.ofEvent (.barrier b) →
            (translate h).ssw (j, r) ((mid ++ o :: rest).length, .avail) := fun r hr =>
          ⟨hjlt, _, _, hj, hatf, hr, trivial, by cases r <;> exact ⟨w, hv, hw1⟩⟩
        rcases hor with ⟨rfl, rfl⟩ | hor
        · exact .single (hlink p hpo)
        · exact (hor .avail trivial).tail (hlink .avail trivial)
    have hpo2 : (translate h).hb ((mid ++ o :: rest).length, .avail)
        ((mid ++ o :: rest).length, .transition) :=
      .inr ⟨rfl, ⟨_, hatf⟩, havn, ⟨_, hatf, hqf⟩, by simp [Part.rank]⟩
    rcases hn with hn | hn
    · exact .inr (.inl ⟨hn, path_right hatf hqf hpath⟩)
    · rcases hm with ⟨_, u, h, _⟩ | hm
      · cases h
      · exact .inr (.inr (.inl ⟨hn, hm, _, ⟨havn, .inl rfl⟩, .inl hpath, hpo2⟩))

theorem noDataRace_of_raceFree {h : List Event} (hr : RaceFree h) : NoDataRace h := by
  have key : ∀ n m, n.1 < m.1 → Touch h n → Touch h m →
      ((translate h).write n ∨ (translate h).write m) → (translate h).locord n m := by
    intro n m hlt hn hm hw
    have ⟨e, he⟩ : ∃ e, At h n.1 e := by
      rcases hn with ⟨⟨e, he, _⟩, _⟩ | ⟨⟨e, he, _⟩, _⟩ <;> exact ⟨e, he⟩
    have ⟨f, hf⟩ : ∃ f, At h m.1 f := by
      rcases hm with ⟨⟨e, he, _⟩, _⟩ | ⟨⟨e, he, _⟩, _⟩ <;> exact ⟨e, he⟩
    obtain ⟨l, mid, rest, h1, h2, h3⟩ := At.split he hf hlt
    obtain ⟨self, start, ho, hs⟩ := origin_of hn he
    refine locord_of_waits h1 h2 h3 hn hm hs ?_
    refine hr.at l mid rest e f h1 (touches_of hm hf) ?_ self start ho
    rcases hw with hw | hw
    · simp [isWrite_of hw he]
    · simp [isWrite_of hw hf]
  rintro n m ⟨_, hc, h1, h2⟩
  have hn : Touch h n := hc.elim (.inr ·.1) (.inl ·.1)
  have hm : Touch h m := hc.elim (·.2.symm) (.inr ·.2)
  have hw : (translate h).write n ∨ (translate h).write m := hc.elim (.inl ·.1) (.inr ·.2)
  rcases Nat.lt_trichotomy n.1 m.1 with hlt | he | hlt
  · exact absurd (key n m hlt hn hm hw) h1
  · exact he
  · exact absurd (key m n hlt hm hn hw.symm) h2

/-- Accepted histories have no race between distinct events in the modeled fragment.
Synchronization within one command remains the command's responsibility. -/
theorem accepted_no_data_race {l : Layout} {h : List Event} {c : Cell}
    (hc : run (.fresh l) h = some c) : NoDataRace h := noDataRace_of_raceFree (run_raceFree hc)

/-- An access that only reads or only writes. -/
def Pure (h : List Event) : Prop := ∀ a, .access a ∈ h → a.uses.writes = true →
  ∀ u, Mem u a.uses → writesBit u

theorem raceFree_of_noDataRace {h : List Event} (hpure : Pure h) (hr : NoDataRace h) :
    RaceFree h := by
  suffices H : ∀ l g, h = l ++ g → RaceFree g from H [] h rfl
  intro l g
  induction g generalizing l with
  | nil => intro _; trivial
  | cons f g ih =>
    intro heq
    refine ⟨ih (l ++ [f]) (by simp [heq]), ?_⟩
    intro mid o rest hg ht hw self start ho
    subst hg
    have hato : At h rest.length o := by rw [heq]; exact At.mid
    have hatf : At h (mid ++ o :: rest).length f := ⟨l, _, heq, rfl⟩
    have hmo : o ∈ h := by rw [heq]; simp
    have hmf : f ∈ h := by rw [heq]; simp
    -- The node of the origin.
    have ⟨p, hs, hn, hnw⟩ : ∃ p, Starts o self start p ∧ Touch h (rest.length, p) ∧
        (o.isWrite = true → (translate h).write (rest.length, p)) := by
      cases ho with
      | @access a u hu =>
        have hnode : IsNode h (rest.length, .use u) := ⟨_, hato, hu⟩
        refine ⟨.use u, .inl ⟨_, _, rfl, rfl, hu, rfl, rfl⟩, ?_, fun hw => ?_⟩
        · by_cases hb : writesBit u
          · exact .inr ⟨hnode, .inl ⟨u, rfl, hb⟩⟩
          · exact .inl ⟨hnode, u, rfl, hb⟩
        · exact ⟨hnode, .inl ⟨u, rfl, hpure a hmo hw u hu⟩⟩
      | @transition b hb =>
        have hnode : (translate h).write (rest.length, .transition) := ⟨⟨_, hato, hb⟩, .inr rfl⟩
        exact ⟨.transition, .inr ⟨_, rfl, hb, hb, rfl, rfl⟩, .inr hnode, fun _ => hnode⟩
    -- Every node of the later event waits for it.
    have key : ∀ q, Touch h ((mid ++ o :: rest).length, q) →
        (f.isWrite = true → (translate h).write ((mid ++ o :: rest).length, q)) →
        Waits self start mid f q := by
      intro q hm hmw
      have hlt : rest.length < (mid ++ o :: rest).length := by simp; omega
      have hloc : (translate h).locord (rest.length, p) ((mid ++ o :: rest).length, q) := by
        apply Classical.byContradiction
        intro hno
        have := hr (rest.length, p) ((mid ++ o :: rest).length, q) ⟨?_, ?_, hno, ?_⟩
        · simp only at this; omega
        · intro he; have := congrArg Prod.fst he; simp only at this; omega
        · rcases Bool.or_eq_true _ _ ▸ hw with hw | hw
          · exact .inl ⟨hnw hw, hm.symm⟩
          · rcases hn with hn | hn
            · exact .inr ⟨hn, hmw hw⟩
            · exact .inl ⟨hn, hm.symm⟩
        · intro hl; have := locord_le hl; simp only at this; omega
      exact path_waits hs hato (locord_path hloc hlt) l mid f heq rfl
    cases f with
    | access a =>
      intro v hv
      have hnode : IsNode h ((mid ++ o :: rest).length, .use v) := ⟨_, hatf, hv⟩
      refine key (.use v) ?_ fun hw => ⟨hnode, .inl ⟨v, rfl, hpure a hmf hw v hv⟩⟩
      by_cases hb : writesBit v
      · exact .inr ⟨hnode, .inl ⟨v, rfl, hb⟩⟩
      · exact .inl ⟨hnode, v, rfl, hb⟩
    | barrier b =>
      have hb : b.old ≠ b.new := by simpa [Event.touches] using ht
      have hnode : (translate h).write ((mid ++ o :: rest).length, .transition) :=
        ⟨⟨_, hatf, hb⟩, .inr rfl⟩
      exact key .transition (.inr hnode) fun _ => hnode

/-- **The two notions of a race agree** on accesses that only read or only write. For an access
that does both, LRHI is stricter: it treats all of its uses as writes. -/
theorem raceFree_iff {h : List Event} (hpure : Pure h) : RaceFree h ↔ NoDataRace h :=
  ⟨noDataRace_of_raceFree, raceFree_of_noDataRace hpure⟩

/-! ## Refinement: a backend may order more, never less -/

/-- The same event with wider scopes. -/
def Widens : Event → Event → Prop
  | .access a, .access a' => a = a'
  | .barrier b, .barrier b' => b.old = b'.old ∧ b.new = b'.new ∧
      (∀ v, Mem v b.src → Mem v b'.src) ∧ ∀ v, Mem v b.dst → Mem v b'.dst
  | _, _ => False

/-- The same history with wider scopes. -/
inductive Wider : List Event → List Event → Prop where
  | nil : Wider [] []
  | cons {e e' h h'} : Widens e e' → Wider h h' → Wider (e :: h) (e' :: h')

theorem After.wider {self start start' : Nat → Prop} {mid mid' : List Event} (hw : Wider mid mid')
    (hs : ∀ v, start v → start' v) : ∀ v, After self start mid v → After self start' mid' v := by
  induction hw with
  | nil => exact hs
  | @cons e e' _ _ h _ ih =>
    intro v ha
    cases e <;> cases e' <;> simp only [Widens] at h
    · exact ih v ha
    · rcases ha with ha | ⟨hv, w, hw, hsw⟩
      · exact .inl (ih v ha)
      · exact .inr ⟨h.2.2.2 v hv, w, h.2.2.1 w hw, hsw.imp id (ih w)⟩

theorem Wider.split {h h' mid' rest' : List Event} {o' : Event} (hw : Wider h h')
    (he : h' = mid' ++ o' :: rest') : ∃ mid o rest, h = mid ++ o :: rest ∧ Wider mid mid' ∧
      Widens o o' := by
  induction hw generalizing mid' with
  | nil => simp at he
  | @cons e e' h h' h1 h2 ih =>
    cases mid' with
    | nil => simp at he; obtain ⟨rfl, rfl⟩ := he; exact ⟨[], e, h, rfl, .nil, h1⟩
    | cons x mid' =>
      simp at he
      obtain ⟨rfl, he⟩ := he
      obtain ⟨mid, o, rest, h3, h4, h5⟩ := ih he
      exact ⟨e :: mid, o, rest, by simp [h3], .cons h1 h4, h5⟩

/-- **Widening is a refinement.** Making the scopes of barriers larger never adds a race. -/
theorem raceFree_wider {h h' : List Event} (hw : Wider h h') (hr : RaceFree h) : RaceFree h' := by
  induction hw with
  | nil => trivial
  | @cons f f' h h' h1 h2 ih =>
    refine ⟨ih hr.1, ?_⟩
    intro mid' o' rest' he ht hc self' start' ho'
    obtain ⟨mid, o, rest, h3, h4, h5⟩ := h2.split he
    have hsame : o.isWrite = o'.isWrite ∧ f.isWrite = f'.isWrite ∧ f.touches = f'.touches := by
      cases o <;> cases o' <;> cases f <;> cases f' <;>
        simp_all [Widens, Event.isWrite, Event.touches]
    rw [← hsame.1, ← hsame.2.1] at hc
    rw [← hsame.2.2] at ht
    have ⟨start, ho, hst⟩ : ∃ start, Origin o self' start ∧ ∀ v, start v → start' v := by
      cases ho' with
      | access hu =>
        cases o <;> simp only [Widens] at h5
        subst h5
        exact ⟨_, .access hu, fun _ h => h⟩
      | transition hb =>
        cases o <;> simp only [Widens] at h5
        exact ⟨_, .transition (by rw [h5.1, h5.2.1]; exact hb), h5.2.2.2⟩
    have hwait := hr.2 mid o rest h3 ht hc self' start ho
    cases f <;> cases f' <;> simp only [Widens] at h1
    · subst h1
      exact fun v hv => After.wider h4 hst v (hwait v hv)
    · obtain ⟨w, hw, hs⟩ := hwait
      exact ⟨w, h1.2.2.1 w hw, hs.imp id (After.wider h4 hst w)⟩

/-- What a set of uses has become once it is written in a backend's masks: every use whose stages
and accesses are in the masks. -/
def nativeUses (table : List LoweredUse) (u : UseSet) : UseSet :=
  (List.range 32).foldr (fun i s =>
    if lowerUses table (BitVec.twoPow 32 i ||| u) = lowerUses table u then
      BitVec.twoPow 32 i ||| s else s) 0#32

theorem mem_foldr_bits (p : Nat → Prop) [DecidablePred p] {v : Nat} (hv : v < 32) (hp : p v)
    (l : List Nat) (hl : v ∈ l) :
    Mem v (l.foldr (fun i s => if p i then BitVec.twoPow 32 i ||| s else s) 0#32) := by
  induction l with
  | nil => cases hl
  | cons i l ih =>
    simp only [List.foldr_cons]
    rcases List.mem_cons.1 hl with rfl | hl
    · rw [ite_eq_left hp]
      exact mem_or.2 (.inl (by simp [Mem, hv]))
    · split
      · exact mem_or.2 (.inr (ih hl))
      · exact ih hl

theorem native_extensive (table : List LoweredUse) {u : UseSet} {v : Nat} (h : Mem v u) :
    Mem v (nativeUses table u) := by
  have hv : v < 32 := BitVec.lt_of_getLsbD h
  have : BitVec.twoPow 32 v ||| u = u := by
    apply BitVec.eq_of_getLsbD_eq
    intro i _
    rw [BitVec.getLsbD_or, BitVec.getLsbD_twoPow]
    by_cases hi : v = i
    · subst hi; simp [Mem] at h; simp [h]
    · simp [hi]
  exact mem_foldr_bits _ hv (by rw [this]) _ (List.mem_range.2 hv)

/-- A history as a backend sees it. -/
def native (table : List LoweredUse) : Event → Event
  | .access a => .access a
  | .barrier b => .barrier { b with src := nativeUses table b.src, dst := nativeUses table b.dst }

/-- Closing scopes under `nativeUses` preserves race freedom in the abstract model.
This property alone cannot validate a backend table. Even an empty table makes every
use indistinguishable under lowering, so its closure contains every bit. -/
theorem native_raceFree (table : List LoweredUse) {h : List Event} (hr : RaceFree h) :
    RaceFree (h.map (native table)) := by
  refine raceFree_wider ?_ hr
  clear hr
  induction h with
  | nil => exact .nil
  | cons e h ih =>
    refine .cons ?_ ih
    cases e with
    | access => rfl
    | barrier b => exact ⟨rfl, rfl, fun _ => native_extensive table, fun _ => native_extensive table⟩

/-- Metal names stages only, so a barrier for a copy's writes also covers its reads. -/
theorem metal_rounds_up : nativeUses Metal.uses Use.copyDst ≠ nativeUses Vulkan.uses Use.copyDst := by
  decide

/-- Wider scopes keep a history free of races, but not legal for Direct3D 12's rule about
sequential barriers: the next barrier has to name what the wider one added. So the backends have to
widen after planning, with the same rounding for each barrier, and never one barrier alone. -/
theorem wider_not_accepted :
    let narrow : Barrier := ⟨Use.copyDst, Use.sampledCS, .general, .general⟩
    let wide : Barrier := { narrow with dst := Use.sampledCS ||| Use.sampledFS }
    let next : Barrier := ⟨Use.copyDst ||| Use.sampledCS, Use.sampledVS, .general, .general⟩
    (((Cell.fresh .general).barrier narrow).bind (·.barrier next)).isSome = true ∧
    (((Cell.fresh .general).barrier wide).bind (·.barrier next)).isSome = false := by
  decide

end LRHI.Spec.MemoryModel
