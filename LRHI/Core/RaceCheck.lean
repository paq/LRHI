module

public import LRHI.Core.Race

/-!
# Deciding `RaceFree`

`RaceFree` speaks about all uses and all splits of a history. `raceCheck` computes it with bit masks,
so that a test can ask whether a history has a race. It takes the newest event first, as `RaceFree` does.
-/

@[expose] public section

namespace LRHI.Race

/-- `After`, as the set of all uses that are after the origin. -/
def afterBits (self start : UseSet) : List Event → UseSet
  | [] => start
  | .access _ :: mid => afterBits self start mid
  | .barrier b :: mid =>
    let r := afterBits self start mid
    if b.src &&& (self ||| r) = 0#32 then r else r ||| b.dst

/-- `WaitsFor`, with the origin given as sets. -/
def waitsBits (self start : UseSet) (mid : List Event) : Event → Bool
  | .access a => UseSet.subset a.uses (afterBits self start mid)
  | .barrier b => b.src &&& (self ||| afterBits self start mid) != 0#32

/-- Check one origin against one later event. -/
def pairCheck (o : Event) (mid : List Event) (e : Event) : Bool :=
  !e.touches || !(o.isWrite || e.isWrite) ||
  match o with
  | .access a => (List.range 32).all fun u =>
      !a.uses.getLsbD u || waitsBits (BitVec.twoPow 32 u) 0#32 mid e
  | .barrier b => b.old == b.new || waitsBits 0#32 b.dst mid e

/-- Check every origin in `h`, newest first. `mid` holds the events since. -/
def allPairs (e : Event) (mid : List Event) : List Event → Bool
  | [] => true
  | o :: h => pairCheck o mid e && allPairs e (mid ++ [o]) h

/-- Whether a history has no race. -/
def raceCheck : List Event → Bool
  | [] => true
  | e :: h => raceCheck h && allPairs e [] h

private theorem and_ne_zero {a b : UseSet} : a &&& b ≠ 0#32 ↔ ∃ w, Mem w a ∧ Mem w b := by
  constructor
  · intro h
    obtain ⟨w, hw⟩ := exists_mem h
    exact ⟨w, by simpa [Mem] using hw⟩
  · rintro ⟨w, h1, h2⟩ h
    have : (a &&& b).getLsbD w = true := by rw [BitVec.getLsbD_and, h1, h2]; rfl
    rw [h] at this
    simp at this

private theorem mem_afterBits {self start : UseSet} {s t : Nat → Prop} (hs : ∀ v, s v ↔ Mem v self)
    (ht : ∀ v, t v ↔ Mem v start) (mid : List Event) (v : Nat) :
    Mem v (afterBits self start mid) ↔ After s t mid v := by
  induction mid generalizing v with
  | nil => exact (ht v).symm
  | cons e mid ih =>
    cases e with
    | access => exact ih v
    | barrier b =>
      simp only [afterBits, After]
      have key : b.src &&& (self ||| afterBits self start mid) ≠ 0#32 ↔
          ∃ w, Mem w b.src ∧ (s w ∨ After s t mid w) := by
        rw [and_ne_zero]
        simp only [mem_or, ih, hs]
      split
      · rename_i h
        rw [ih]
        exact ⟨.inl, fun h' => h'.elim id fun h' => absurd h (key.2 h'.2)⟩
      · rename_i h
        rw [mem_or, ih]
        exact ⟨fun h' => h'.imp id fun hv => ⟨hv, key.1 h⟩, fun h' => h'.imp id (·.1)⟩

private theorem waitsBits_iff {self start : UseSet} {s t : Nat → Prop} (hs : ∀ v, s v ↔ Mem v self)
    (ht : ∀ v, t v ↔ Mem v start) (mid : List Event) (e : Event) :
    waitsBits self start mid e = true ↔ WaitsFor s t mid e := by
  cases e with
  | access a =>
    simp only [waitsBits, WaitsFor, UseSet.subset_iff]
    exact forall_congr' fun v => imp_congr_right fun _ => mem_afterBits hs ht mid v
  | barrier b =>
    simp only [waitsBits, WaitsFor, bne_iff_ne, and_ne_zero, mem_or, mem_afterBits hs ht, hs]

private theorem pairCheck_iff (o : Event) (mid : List Event) (e : Event) : pairCheck o mid e = true ↔
    (e.touches = true → (o.isWrite || e.isWrite) = true →
      ∀ self start, Origin o self start → WaitsFor self start mid e) := by
  have hz : ∀ v, False ↔ Mem v 0#32 := fun v => by simp [Mem]
  simp only [pairCheck, Bool.or_eq_true (_ || _), Bool.or_eq_true (!_), Bool.not_eq_true']
  constructor
  · intro h ht hw self start ho
    have h := h.resolve_left (by rw [ht, hw]; simp)
    cases ho with
    | @access a u hu =>
      have := List.all_eq_true.1 h u (List.mem_range.2 (BitVec.lt_of_getLsbD hu))
      simp only [Bool.or_eq_true, Bool.not_eq_true'] at this
      have hlt := BitVec.lt_of_getLsbD hu
      exact (waitsBits_iff (fun v => by simp [Mem]; omega) hz mid e).1
        (this.resolve_left (by simp [show a.uses.getLsbD u = true from hu]))
    | transition hb =>
      simp only [Bool.or_eq_true, beq_iff_eq] at h
      exact (waitsBits_iff hz (fun _ => Iff.rfl) mid e).1 (h.resolve_left hb)
  · intro h
    by_cases ht : e.touches = true
    case neg => exact .inl (.inl (by simpa using ht))
    by_cases hw : (o.isWrite || e.isWrite) = true
    case neg => exact .inl (.inr (by simpa using hw))
    refine .inr ?_
    cases o with
    | access a =>
      refine List.all_eq_true.2 fun u _ => ?_
      simp only [Bool.or_eq_true, Bool.not_eq_true']
      by_cases hu : a.uses.getLsbD u = true
      · have hlt := BitVec.lt_of_getLsbD hu
        exact .inr ((waitsBits_iff (fun v => by simp [Mem]; omega) hz mid e).2 (h ht hw _ _ (.access hu)))
      · exact .inl (by simpa using hu)
    | barrier b =>
      simp only [Bool.or_eq_true, beq_iff_eq]
      by_cases hb : b.old = b.new
      · exact .inl hb
      · exact .inr ((waitsBits_iff hz (fun _ => Iff.rfl) mid e).2 (h ht hw _ _ (.transition hb)))

private theorem allPairs_iff (e : Event) (h : List Event) : ∀ mid, allPairs e mid h = true ↔
    ∀ m o rest, h = m ++ o :: rest → pairCheck o (mid ++ m) e = true := by
  induction h with
  | nil => intro mid; simp [allPairs]
  | cons x h ih =>
    intro mid
    simp only [allPairs, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨h1, h2⟩ m o rest heq
      rcases split_cons heq with ⟨rfl, rfl⟩ | ⟨m', rfl, heq'⟩
      · simpa using h1
      · simpa using h2 m' o rest heq'
    · intro hall
      exact ⟨by simpa using hall [] x h rfl, fun m o rest heq => by
        simpa using hall (x :: m) o rest (by simp [heq])⟩

/-- **The check is right.** It accepts a history exactly when it has no race. -/
theorem raceCheck_iff (h : List Event) : raceCheck h = true ↔ RaceFree h := by
  induction h with
  | nil => simp [raceCheck, RaceFree]
  | cons e h ih =>
    simp only [raceCheck, RaceFree, Bool.and_eq_true, ih, allPairs_iff, List.nil_append]
    simp only [pairCheck_iff]

instance (h : List Event) : Decidable (RaceFree h) := decidable_of_iff _ (raceCheck_iff h)

end LRHI.Race
