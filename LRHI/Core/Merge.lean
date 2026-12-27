module

public import LRHI.Core.Batch

/-!
# Fewer barriers in a batch

The planner tracks every mip level of every layer apart, so a batch has a barrier for each of them.
A native barrier can take a range of mips and layers instead: `VkImageSubresourceRange` in Vulkan,
`D3D12_BARRIER_SUBRESOURCE_RANGE` in Direct3D 12. `mergeBarriers` turns the barriers of one batch
into such ranges. It joins only equal barriers, so no subresource waits for more than before.

It makes two passes. Both are the same function, `runs`, which sorts and then joins neighbours:

1. The mips of each layer become runs of mips with one barrier.
2. Equal runs of neighbouring layers become one range.

If a barrier is on the same mips of every layer that has it, both orders of the passes give the same
ranges. For other shapes either order can give fewer, and neither always finds the smallest number.
Mips come first because that sorts faster when there is more than one: the layer, which differs most,
is compared before the barrier.

Written out again, the ranges are the barriers of the batch, each as often as before
(`mergeBarriers_perm`). They do not depend on the order of the batch (`mergeBarriers_congr`), and no
two of them could be one (`mergeBarriers_tight`). A planned program stays free of races
(`planGrouped_merged_raceFree`). It is trusted that a native range means the same as a barrier on each
of its subresources.
-/

@[expose] public section

namespace LRHI

open Std

/-! ## Runs on a line -/

/-- `count` neighbouring positions on the same line, from `first` on. -/
structure Stretch (α : Type) where
  line : α
  first : Nat
  count : Nat
  deriving Repr, DecidableEq

namespace Stretch

variable {α : Type}

def points (r : Stretch α) : List (α × Nat) := (List.range' r.first r.count).map (r.line, ·)

/-- There is a gap between the two runs, unless they are on different lines. So they do not overlap,
and they are not neighbours. -/
def Apart (r s : Stretch α) : Prop :=
  r.line = s.line → r.first + r.count < s.first ∨ s.first + s.count < r.first

/-- Put a point in front of a list of runs. It becomes part of the first one if it is right before
it. -/
@[specialize] def push [Ord α] (p : α × Nat) : List (Stretch α) → List (Stretch α)
  | [] => [⟨p.1, p.2, 1⟩]
  | r :: rs =>
    if p.2 + 1 = r.first ∧ compare p.1 r.line = .eq then ⟨p.1, p.2, r.count + 1⟩ :: rs
    else ⟨p.1, p.2, 1⟩ :: r :: rs

end Stretch

attribute [local instance] lexOrd

/-- The points as runs that are as long as possible. Sorting brings neighbours together, which takes
`n log n` time. -/
@[specialize] def runs {α : Type} [Ord α] (l : List (α × Nat)) : List (Stretch α) :=
  (l.mergeSort fun a b => (compare a b).isLE).foldr Stretch.push []

namespace Stretch

variable {α : Type}

private theorem Apart.symm {r s : Stretch α} (h : Apart r s) : Apart s r := fun he => (h he.symm).symm

private theorem mem_points {r : Stretch α} {p : α × Nat} :
    p ∈ r.points ↔ p.1 = r.line ∧ r.first ≤ p.2 ∧ p.2 < r.first + r.count := by
  obtain ⟨a, i⟩ := p
  simp only [points, List.mem_map, List.mem_range'_1, Prod.mk.injEq]
  constructor
  · rintro ⟨j, hj, rfl, rfl⟩; exact ⟨rfl, hj⟩
  · rintro ⟨rfl, hj⟩; exact ⟨i, hj, rfl, rfl⟩

private theorem points_succ (a : α) (i n : Nat) :
    points ⟨a, i, n + 1⟩ = (a, i) :: points ⟨a, i + 1, n⟩ := by
  simp [points, List.range'_succ]

variable [Ord α]

private theorem push_pos {p : α × Nat} {rs : List (Stretch α)} (h : ∀ r ∈ rs, 0 < r.count) :
    ∀ r ∈ push p rs, 0 < r.count := by
  cases rs with
  | nil => simp [push]
  | cons s rs =>
    intro r hr
    simp only [push] at hr
    split at hr <;> rcases List.mem_cons.1 hr with rfl | hr
    · exact Nat.succ_pos _
    · exact h r (List.mem_cons_of_mem _ hr)
    · exact Nat.one_pos
    · exact h r hr

private theorem scan_pos (l : List (α × Nat)) : ∀ r ∈ l.foldr push [], 0 < r.count := by
  induction l with
  | nil => simp
  | cons p l ih => exact push_pos ih

variable [LawfulEqOrd α]

private theorem push_points (p : α × Nat) (rs : List (Stretch α)) :
    (push p rs).flatMap points = p :: rs.flatMap points := by
  cases rs with
  | nil => simp [push, points]
  | cons r rs =>
    obtain ⟨a, i⟩ := p
    obtain ⟨b, j, n⟩ := r
    simp only [push]
    split
    · rename_i h
      obtain ⟨rfl, h⟩ := h
      cases compare_eq_iff_eq.1 h
      simp [points_succ]
    · simp [points]

private theorem scan_points (l : List (α × Nat)) : (l.foldr push []).flatMap points = l := by
  induction l with
  | nil => rfl
  | cons p l ih => rw [List.foldr_cons, push_points, ih]

omit [LawfulEqOrd α] in
/-- The first points of runs that make up a sorted list are in order. -/
private theorem sorted_first {rs : List (Stretch α)} (hpos : ∀ r ∈ rs, 0 < r.count)
    (hs : (rs.flatMap points).Pairwise fun a b => (compare a b).isLE = true) :
    rs.Pairwise fun r s => (compare (r.line, r.first) (s.line, s.first)).isLE = true := by
  refine (List.pairwise_flatMap.1 hs).2.imp_of_mem fun {r s} hr hs h => h _ ?_ _ ?_
  · exact mem_points.2 ⟨rfl, Nat.le_refl _, Nat.lt_add_of_pos_right (hpos r hr)⟩
  · exact mem_points.2 ⟨rfl, Nat.le_refl _, Nat.lt_add_of_pos_right (hpos s hs)⟩

private theorem isLE_iff {a b : α} {i j : Nat} :
    (compare (a, i) (b, j)).isLE = true ↔ compare a b = .lt ∨ (a = b ∧ i ≤ j) := by
  show ((compare a b).then (compare i j)).isLE = true ↔ _
  cases h : compare a b with
  | lt => simp
  | eq => simp [compare_eq_iff_eq.1 h, Nat.isLE_compare]
  | gt =>
    simp only [Ordering.then, Ordering.isLE, Bool.false_eq_true, reduceCtorEq, false_or, false_iff]
    rintro ⟨rfl, _⟩
    rw [compare_self] at h
    cases h

variable [TransOrd α]

omit [LawfulEqOrd α] in
private theorem sorted_sort (l : List (α × Nat)) :
    (l.mergeSort fun a b => (compare a b).isLE).Pairwise fun a b => (compare a b).isLE = true :=
  List.pairwise_mergeSort (fun _ _ _ => TransCmp.isLE_trans)
    (fun a b => by
      rw [Bool.or_eq_true, OrientedCmp.eq_swap (cmp := compare) (a := b)]
      cases compare a b <;> simp) l

/-- Two sorted lists with the same points are equal. -/
private theorem sorted_unique {l m : List (α × Nat)}
    (hl : l.Pairwise fun a b => (compare a b).isLE = true)
    (hm : m.Pairwise fun a b => (compare a b).isLE = true) (h : l.Perm m) : l = m :=
  h.eq_of_pairwise (fun _ _ _ _ h1 h2 => compare_eq_iff_eq.1 (OrientedCmp.isLE_antisymm h1 h2)) hl hm

/-- The runs of a sorted list without duplicates are in order, with gaps between them. -/
private theorem scan_gaps : ∀ {l : List (α × Nat)},
    (l.Pairwise fun a b => (compare a b).isLE = true) → l.Nodup →
      (l.foldr push []).Pairwise fun r s => r.line = s.line → r.first + r.count < s.first
  | [], _, _ => .nil
  | (a, i) :: l, hs, hn => by
    obtain ⟨hp, hs⟩ := List.pairwise_cons.1 hs
    obtain ⟨hi, hn⟩ := List.nodup_cons.1 hn
    have ih := scan_gaps hs hn
    have hpos := scan_pos l
    have hl := scan_points l
    rw [List.foldr_cons]
    generalize l.foldr push [] = rs at ih hpos hl
    subst hl
    have hord := sorted_first hpos hs
    -- The point `(a, i)` is before the first point of every run.
    have hle : ∀ r ∈ rs, (compare (a, i) (r.line, r.first)).isLE = true ∧ (a, i) ≠ (r.line, r.first) := by
      intro r hr
      have hm : (r.line, r.first) ∈ rs.flatMap points := List.mem_flatMap.2
        ⟨r, hr, mem_points.2 ⟨rfl, Nat.le_refl _, Nat.lt_add_of_pos_right (hpos r hr)⟩⟩
      exact ⟨hp _ hm, fun h => hi (h ▸ hm)⟩
    cases rs with
    | nil => simp [push]
    | cons r rs =>
      obtain ⟨h1, h2⟩ := List.pairwise_cons.1 ih
      obtain ⟨h3, h4⟩ := hle r (by simp)
      simp only [push]
      split
      · rename_i h
        have he := compare_eq_iff_eq.1 h.2
        refine List.pairwise_cons.2 ⟨fun s hs hl => ?_, h2⟩
        have := h1 s hs (he.symm.trans hl)
        have := h.1
        simp only; omega
      · rename_i h
        have hr : a = r.line → i + 1 < r.first := by
          rintro rfl
          have : i ≤ r.first := by
            rcases isLE_iff.1 h3 with h | h
            · rw [ReflOrd.compare_self] at h; cases h
            · exact h.2
          have : i ≠ r.first := fun h => h4 (by rw [h])
          have : i + 1 ≠ r.first := fun h' => h ⟨h', ReflOrd.compare_self⟩
          omega
        refine List.pairwise_cons.2 ⟨fun s hs hl => ?_, ih⟩
        rcases List.mem_cons.1 hs with rfl | hs
        · exact hr hl
        · -- `s` is on the line of `a`, and `r` is between the two, so it is on that line as well.
          have ha : a = r.line := by
            rcases isLE_iff.1 h3 with h5 | h5
            · rcases isLE_iff.1 ((List.pairwise_cons.1 hord).1 s hs) with h6 | h6
              · have := TransCmp.lt_trans h5 h6
                simp only at hl
                rw [hl, ReflOrd.compare_self] at this
                cases this
              · exact hl.trans h6.1.symm
            · exact h5.1
          have := h1 s hs (ha.symm.trans hl)
          have := hr ha
          simp only; omega

omit [TransOrd α] in
/-- A run comes out whole if the run after it is not its neighbour. -/
private theorem scan_run (a : α) (rs : List (Stretch α)) : ∀ (n i : Nat),
    (∀ s, rs.head? = some s → a = s.line → i + (n + 1) < s.first) →
      (points ⟨a, i, n + 1⟩).foldr push rs = ⟨a, i, n + 1⟩ :: rs
  | 0, i, h => by
    cases rs with
    | nil => simp [points, push]
    | cons s rs =>
      show push (a, i) (s :: rs) = _
      rw [push, ite_eq_right]
      rintro ⟨h1, h2⟩
      have := h s rfl (compare_eq_iff_eq.1 h2)
      omega
  | n + 1, i, h => by
    rw [points_succ, List.foldr_cons, scan_run a rs n (i + 1) fun s hs he => by have := h s hs he; omega]
    simp [push]

omit [TransOrd α] in
private theorem scan_gapped : ∀ {rs : List (Stretch α)}, (∀ r ∈ rs, 0 < r.count) →
    (rs.Pairwise fun r s => r.line = s.line → r.first + r.count < s.first) →
      (rs.flatMap points).foldr push [] = rs
  | [], _, _ => rfl
  | ⟨a, i, 0⟩ :: _, hpos, _ => absurd (hpos _ List.mem_cons_self) (Nat.lt_irrefl 0)
  | ⟨a, i, n + 1⟩ :: rs, hpos, hg => by
    obtain ⟨h1, h2⟩ := List.pairwise_cons.1 hg
    rw [List.flatMap_cons, List.foldr_append,
      scan_gapped (fun r hr => hpos r (List.mem_cons_of_mem _ hr)) h2, scan_run]
    exact fun s hs => h1 s (List.mem_of_mem_head? hs)

omit [TransOrd α] in
/-- Nothing is lost and nothing is added, duplicates included. -/
private theorem runs_points (l : List (α × Nat)) : ((runs l).flatMap points).Perm l := by
  rw [runs, scan_points]; exact List.mergeSort_perm _ _

omit [LawfulEqOrd α] [TransOrd α] in
private theorem runs_pos (l : List (α × Nat)) : ∀ r ∈ runs l, 0 < r.count := scan_pos _

private theorem runs_congr {l m : List (α × Nat)} (h : l.Perm m) : runs l = runs m := by
  rw [runs, runs, sorted_unique (sorted_sort l) (sorted_sort m)
    ((List.mergeSort_perm _ _).trans (h.trans (List.mergeSort_perm _ _).symm))]

private theorem runs_apart {l : List (α × Nat)} (h : l.Nodup) : (runs l).Pairwise Apart :=
  (scan_gaps (sorted_sort l) (h.perm (List.mergeSort_perm _ _).symm)).imp fun h he => .inl (h he)

/-- Runs with gaps between them are the only way to cut a list into such runs. -/
private theorem runs_unique {l : List (α × Nat)} {rs : List (Stretch α)} (hpos : ∀ r ∈ rs, 0 < r.count)
    (ha : rs.Pairwise Apart) (h : l.Perm (rs.flatMap points)) : (runs l).Perm rs := by
  let le (r s : Stretch α) : Bool := (compare (r.line, r.first) (s.line, s.first)).isLE
  have hperm := List.mergeSort_perm rs le
  have hsort : (rs.mergeSort le).Pairwise fun r s => le r s = true :=
    List.pairwise_mergeSort (fun _ _ _ => TransCmp.isLE_trans)
      (fun r s => by
        simp only [le]
        rw [Bool.or_eq_true, OrientedCmp.eq_swap (cmp := compare) (a := (s.line, s.first))]
        cases compare (r.line, r.first) (s.line, s.first) <;> simp) rs
  have hpos' : ∀ r ∈ rs.mergeSort le, 0 < r.count := fun r hr => hpos r (hperm.subset hr)
  have hgaps : (rs.mergeSort le).Pairwise fun r s => r.line = s.line → r.first + r.count < s.first := by
    refine (hsort.and (ha.perm hperm.symm Apart.symm)).imp fun {r s} ⟨h1, h2⟩ he => ?_
    rcases h2 he with h2 | h2
    · exact h2
    · rcases isLE_iff.1 h1 with h1 | h1
      · rw [he, ReflOrd.compare_self] at h1; cases h1
      · have := h1.2; omega
  have hlist : ((rs.mergeSort le).flatMap points).Pairwise fun a b => (compare a b).isLE = true := by
    refine List.pairwise_flatMap.2 ⟨fun r _ => ?_, ?_⟩
    · refine List.pairwise_map.2 ((List.pairwise_lt_range').imp fun h => ?_)
      exact isLE_iff.2 (.inr ⟨rfl, Nat.le_of_lt h⟩)
    · refine (hsort.and hgaps).imp fun {r s} ⟨h1, h2⟩ => ?_
      rintro ⟨a, i⟩ hx ⟨b, j⟩ hy
      obtain ⟨rfl, hx⟩ := mem_points.1 hx
      obtain ⟨rfl, hy⟩ := mem_points.1 hy
      rcases isLE_iff.1 h1 with h1 | ⟨h1, _⟩
      · exact isLE_iff.2 (.inl h1)
      · have := h2 h1
        exact isLE_iff.2 (.inr ⟨h1, by simp only at hx hy; omega⟩)
  have : runs l = rs.mergeSort le := by
    rw [runs, sorted_unique (sorted_sort l) hlist ((List.mergeSort_perm _ _).trans
      (h.trans (hperm.flatMap_right _).symm)), scan_gapped hpos' hgaps]
  rw [this]; exact hperm

end Stretch

/-! ## Ranges -/

/-- An arbitrary order, which brings equal barriers together. -/
instance : Ord Layout := ⟨compareOn Layout.ctorIdx⟩

instance : TransOrd Layout := inferInstanceAs (TransCmp (compareOn Layout.ctorIdx))

instance : LawfulEqOrd Layout where
  eq_of_compare {a b} h := by
    have h : a.ctorIdx = b.ctorIdx := compare_eq_iff_eq.1 h
    revert h
    cases a <;> cases b <;> decide

/-- By source, then destination, then layouts. -/
@[inline] def Barrier.order : Barrier → Barrier → Ordering :=
  compareLex (compareOn (·.src)) (compareLex (compareOn (·.dst))
    (compareLex (compareOn (·.old)) (compareOn (·.new))))

/-- An arbitrary order, which brings equal barriers together. -/
instance : Ord Barrier := ⟨Barrier.order⟩

instance : TransOrd Barrier := inferInstanceAs (TransCmp (compareLex _ (compareLex _ (compareLex _ _))))

instance : LawfulEqOrd Barrier where
  eq_of_compare {a b} h := by
    have h : Barrier.order a b = .eq := h
    simp only [Barrier.order, compareLex_eq_eq, compareOn, compare_eq_iff_eq] at h
    cases a; cases b; simp_all

/-- One barrier for `mips` levels, from `mip` on, of each of `layers` layers, from `layer` on. -/
structure BarrierRange (τ : Type) where
  texture : τ
  mip : Nat
  mips : Nat
  layer : Nat
  layers : Nat
  barrier : Barrier
  deriving Repr, DecidableEq

/-- Says which of the cells `κ` are subresources of textures. -/
class Subresources (κ : Type) (τ : outParam Type) where
  /-- The texture, the mip level and the layer of a subresource. `none` for any other cell. -/
  split : κ → Option (τ × Nat × Nat)
  cell : (texture : τ) → (mip layer : Nat) → κ
  split_eq_some : ∀ {k : κ} {t : τ} {mip layer : Nat}, split k = some (t, mip, layer) ↔ cell t mip layer = k

/-- The barriers of one batch after merging. -/
structure Merged (κ τ : Type) where
  /-- Barriers on cells that are not textures, as they were. -/
  others : List (κ × Barrier)
  ranges : List (BarrierRange τ)
  deriving Repr, DecidableEq

variable {κ τ : Type}

/-- Join the barriers of subresources, each given by its texture, mip level and layer. -/
@[specialize] def mergeTextures [Ord τ] (l : List ((τ × Nat × Nat) × Barrier)) : List (BarrierRange τ) :=
  let rows := runs (l.map fun ((t, mip, layer), b) => ((t, layer, b), mip))
  let boxes := runs (rows.map fun ⟨(t, layer, b), mip, mips⟩ => ((t, mip, mips, b), layer))
  boxes.map fun ⟨(t, mip, mips, b), layer, layers⟩ => ⟨t, mip, mips, layer, layers, b⟩

/-- The same barriers with as few native ones as the two passes find. The batch may be in any order. -/
@[specialize] def mergeBarriers [Ord τ] [Subresources κ τ] (bs : List (κ × Barrier)) : Merged κ τ :=
  { others := bs.filter fun (k, _) => (Subresources.split k).isNone
    ranges := mergeTextures (bs.filterMap fun (k, b) => (Subresources.split k).map (·, b)) }

namespace BarrierRange

/-- The range has this subresource in it. -/
def Covers (r : BarrierRange τ) (t : τ) (mip layer : Nat) : Prop :=
  r.texture = t ∧ (r.mip ≤ mip ∧ mip < r.mip + r.mips) ∧ r.layer ≤ layer ∧ layer < r.layer + r.layers

/-- What the range stands for: its barrier on every subresource in it. -/
def expand [Subresources κ τ] (r : BarrierRange τ) : List (κ × Barrier) :=
  (List.range' r.layer r.layers).flatMap fun layer =>
    (List.range' r.mip r.mips).map fun mip => (Subresources.cell r.texture mip layer, r.barrier)

/-- What the passes leave between two ranges with the same texture and barrier. If they have a layer
in common, there is a gap between their mips. If they have the same mips, there is a gap between their
layers. -/
def Apart (r s : BarrierRange τ) : Prop :=
  r.texture = s.texture → r.barrier = s.barrier →
    (∀ l, (r.layer ≤ l ∧ l < r.layer + r.layers) → (s.layer ≤ l ∧ l < s.layer + s.layers) →
      r.mip + r.mips < s.mip ∨ s.mip + s.mips < r.mip) ∧
    (r.mip = s.mip → r.mips = s.mips →
      r.layer + r.layers < s.layer ∨ s.layer + s.layers < r.layer)

end BarrierRange

/-- The barriers that the result stands for. -/
def Merged.expand [Subresources κ τ] (m : Merged κ τ) : List (κ × Barrier) :=
  m.others ++ m.ranges.flatMap (·.expand)

namespace BarrierRange

/-! ### The passes -/

private abbrev Spot (τ : Type) := (τ × Nat × Nat) × Barrier

/-- `expand`, before the cells are put together. -/
private def spots (r : BarrierRange τ) : List (Spot τ) :=
  (List.range' r.layer r.layers).flatMap fun layer =>
    (List.range' r.mip r.mips).map fun mip => ((r.texture, mip, layer), r.barrier)

/-- The runs of mips that the first pass finds in a range. -/
private def rows (r : BarrierRange τ) : List (Stretch (τ × Nat × Barrier)) :=
  (List.range' r.layer r.layers).map fun layer => ⟨(r.texture, layer, r.barrier), r.mip, r.mips⟩

/-- A range as a run of layers, which the second pass finds. -/
private def box (r : BarrierRange τ) : Stretch (τ × Nat × Nat × Barrier) :=
  ⟨(r.texture, r.mip, r.mips, r.barrier), r.layer, r.layers⟩

private def ofBox (r : Stretch (τ × Nat × Nat × Barrier)) : BarrierRange τ :=
  ⟨r.line.1, r.line.2.1, r.line.2.2.1, r.first, r.count, r.line.2.2.2⟩

private def toRow (p : Spot τ) : (τ × Nat × Barrier) × Nat := ((p.1.1, p.1.2.2, p.2), p.1.2.1)
private def ofRow (p : (τ × Nat × Barrier) × Nat) : Spot τ := ((p.1.1, p.2, p.1.2.1), p.1.2.2)

private def toLayer (r : Stretch (τ × Nat × Barrier)) : (τ × Nat × Nat × Barrier) × Nat :=
  ((r.line.1, r.first, r.count, r.line.2.2), r.line.2.1)
private def ofLayer (p : (τ × Nat × Nat × Barrier) × Nat) : Stretch (τ × Nat × Barrier) :=
  ⟨(p.1.1, p.2, p.1.2.2.2), p.1.2.1, p.1.2.2.1⟩

private theorem map_id' {α β : Type} {f : α → β} {g : β → α} (h : ∀ a, g (f a) = a) (l : List α) :
    (l.map f).map g = l := by
  rw [List.map_map]; exact (List.map_congr_left fun a _ => h a).trans (List.map_id l)

private theorem rows_points (r : BarrierRange τ) : r.rows.flatMap Stretch.points = r.spots.map toRow := by
  simp [rows, spots, List.flatMap_map, List.map_flatMap, Stretch.points, toRow, Function.comp_def]

private theorem box_points (r : BarrierRange τ) : r.box.points = r.rows.map toLayer := by
  simp [rows, box, Stretch.points, toLayer, Function.comp_def]

section
variable [Ord τ]

private theorem merge_eq (l : List (Spot τ)) :
    mergeTextures l = (runs ((runs (l.map toRow)).map toLayer)).map ofBox := rfl

private theorem box_merge (l : List (Spot τ)) :
    (mergeTextures l).map box = runs ((runs (l.map toRow)).map toLayer) := by
  rw [merge_eq]; exact map_id' (fun _ => rfl) _

variable [LawfulEqOrd τ]

/-- The rows of the result are what the first pass has found. -/
private theorem merge_rows (l : List (Spot τ)) :
    ((mergeTextures l).flatMap rows).Perm (runs (l.map toRow)) := by
  have h := (Stretch.runs_points ((runs (l.map toRow)).map toLayer)).map ofLayer
  rw [← box_merge, List.flatMap_map, map_id' (g := ofLayer) (fun _ => rfl), List.map_flatMap] at h
  simpa only [box_points, map_id' (f := toLayer) (g := ofLayer) (fun _ => rfl)] using h

private theorem merge_spots (l : List (Spot τ)) : ((mergeTextures l).flatMap spots).Perm l := by
  have h1 := (merge_rows l).flatMap_right Stretch.points
  have h := (h1.trans (Stretch.runs_points _)).map ofRow
  rw [map_id' (g := ofRow) (fun _ => rfl), List.flatMap_assoc, List.map_flatMap] at h
  simpa only [rows_points, map_id' (f := toRow) (g := ofRow) (fun _ => rfl)] using h

private theorem merge_pos (l : List (Spot τ)) :
    ∀ r ∈ mergeTextures l, 0 < r.mips ∧ 0 < r.layers := by
  intro r hr
  have h2 : 0 < r.layers := by
    have : r.box ∈ (mergeTextures l).map box := List.mem_map_of_mem hr
    rw [box_merge] at this
    exact Stretch.runs_pos _ _ this
  refine ⟨Stretch.runs_pos _ ⟨(r.texture, r.layer, r.barrier), r.mip, r.mips⟩
    ((merge_rows l).subset (List.mem_flatMap.2 ⟨r, hr, List.mem_map.2 ⟨r.layer, ?_, rfl⟩⟩)), h2⟩
  simp [h2]

variable [TransOrd τ]

private theorem merge_congr {l m : List (Spot τ)} (h : l.Perm m) : mergeTextures l = mergeTextures m := by
  rw [merge_eq, merge_eq, Stretch.runs_congr (h.map toRow)]

private theorem nodup_map {α β : Type} {f : α → β} {g : β → α} (h : ∀ a, g (f a) = a) {l : List α}
    (hl : l.Nodup) : (l.map f).Nodup :=
  List.pairwise_map.2 (hl.imp fun hab he => hab (by simpa only [h] using congrArg g he))

private theorem nodup_of_apart {α : Type} {rs : List (Stretch α)} (hpos : ∀ r ∈ rs, 0 < r.count)
    (h : rs.Pairwise Stretch.Apart) : rs.Nodup :=
  h.imp_of_mem fun {r s} hr _ h he => by
    subst he
    have := hpos r hr
    have := h rfl
    omega

private theorem merge_apart {l : List (Spot τ)} (h : l.Nodup) : (mergeTextures l).Pairwise Apart := by
  have h1 : (runs (l.map toRow)).Pairwise Stretch.Apart :=
    Stretch.runs_apart (nodup_map (g := ofRow) (fun _ => rfl) h)
  have h2 : ((mergeTextures l).map box).Pairwise Stretch.Apart := by
    rw [box_merge]
    exact Stretch.runs_apart (nodup_map (g := ofLayer) (fun _ => rfl) (nodup_of_apart (Stretch.runs_pos _) h1))
  have h3 := (List.pairwise_flatMap.1 (h1.perm (merge_rows l).symm Stretch.Apart.symm)).2
  refine (h3.and (List.pairwise_map.1 h2)).imp fun {r s} ⟨h3, h4⟩ ht hb => ⟨fun k hr hs => ?_, ?_⟩
  · exact h3 _ (List.mem_map.2 ⟨k, List.mem_range'_1.2 hr, rfl⟩)
      _ (List.mem_map.2 ⟨k, List.mem_range'_1.2 hs, rfl⟩) (by simp only [ht, hb])
  · exact fun hm hn => h4 (by simp only [box, ht, hb, hm, hn])

/-- Ranges with such gaps between them are the only way to cut the batch into such ranges. -/
private theorem merge_unique {l : List (Spot τ)} {rs : List (BarrierRange τ)}
    (hpos : ∀ r ∈ rs, 0 < r.mips ∧ 0 < r.layers) (ha : rs.Pairwise Apart)
    (h : l.Perm (rs.flatMap spots)) : (mergeTextures l).Perm rs := by
  have h1 : (runs (l.map toRow)).Perm (rs.flatMap rows) := by
    refine Stretch.runs_unique ?_ ?_ ?_
    · intro x hx
      obtain ⟨r, hr, hx⟩ := List.mem_flatMap.1 hx
      obtain ⟨k, _, rfl⟩ := List.mem_map.1 hx
      exact (hpos r hr).1
    · refine List.pairwise_flatMap.2 ⟨fun r _ => ?_, ha.imp fun {r s} h x hx y hy he => ?_⟩
      · refine List.pairwise_map.2 ((List.pairwise_lt_range').imp fun h he => ?_)
        simp only [Prod.mk.injEq] at he
        omega
      · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hx
        obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hy
        simp only [Prod.mk.injEq] at he
        obtain ⟨ht, rfl, hb⟩ := he
        exact (h ht hb).1 j (List.mem_range'_1.1 hj) (List.mem_range'_1.1 hk)
    · rw [List.flatMap_assoc]
      simpa only [rows_points, List.map_flatMap] using h.map toRow
  have h2 : (runs ((runs (l.map toRow)).map toLayer)).Perm (rs.map box) := by
    refine Stretch.runs_unique ?_ (List.pairwise_map.2 (ha.imp fun {r s} h he => ?_)) ?_
    · intro x hx
      obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hx
      exact (hpos r hr).2
    · simp only [box, Prod.mk.injEq] at he
      obtain ⟨ht, hm, hn, hb⟩ := he
      exact (h ht hb).2 hm hn
    · rw [List.flatMap_map]
      simpa only [box_points, List.map_flatMap] using h1.map toLayer
  have h3 := h2.map ofBox
  rwa [map_id' (f := box) (g := ofBox) (fun _ => rfl)] at h3

end

/-! ### Cells -/

section
variable [Subresources κ τ]

/-- The subresources of a batch, taken apart. -/
private def subresources (bs : List (κ × Barrier)) : List (Spot τ) :=
  bs.filterMap fun (k, b) => (Subresources.split k).map (·, b)

private def ofSpot (p : Spot τ) : κ × Barrier := (Subresources.cell p.1.1 p.1.2.1 p.1.2.2, p.2)

private theorem split_cell (t : τ) (mip layer : Nat) :
    Subresources.split (Subresources.cell t mip layer : κ) = some (t, mip, layer) :=
  Subresources.split_eq_some.2 rfl

private theorem expand_eq (r : BarrierRange τ) : r.expand (κ := κ) = r.spots.map ofSpot := by
  simp [expand, spots, List.map_flatMap, ofSpot, Function.comp_def]

private theorem subresources_ofSpot (l : List (Spot τ)) :
    subresources (l.map (ofSpot (κ := κ))) = l := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    simp only [subresources] at ih
    simp [subresources, ofSpot, split_cell, ih]

private theorem ofSpot_subresources (bs : List (κ × Barrier)) :
    (subresources bs).map ofSpot = bs.filter fun p => !(Subresources.split p.1).isNone := by
  induction bs with
  | nil => rfl
  | cons p bs ih =>
    obtain ⟨k, b⟩ := p
    simp only [subresources] at ih
    cases h : Subresources.split k with
    | none => simp [subresources, h, ih]
    | some s =>
      obtain ⟨t, mip, layer⟩ := s
      simp [subresources, h, ih, ofSpot, Subresources.split_eq_some.1 h]

private theorem flatMap_expand (rs : List (BarrierRange τ)) :
    rs.flatMap (·.expand (κ := κ)) = (rs.flatMap spots).map ofSpot := by
  simp only [expand_eq, List.map_flatMap]

private theorem mem_expand {r : BarrierRange τ} {t : τ} {mip layer : Nat} {b : Barrier} :
    (Subresources.cell t mip layer, b) ∈ r.expand (κ := κ) ↔ r.barrier = b ∧ r.Covers t mip layer := by
  simp only [expand, List.mem_flatMap, List.mem_map, List.mem_range'_1, Prod.mk.injEq]
  constructor
  · rintro ⟨l, hl, m, hm, he, hb⟩
    have h := split_cell (κ := κ) r.texture m l
    rw [he, split_cell] at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨hb, rfl, hm, hl⟩
  · rintro ⟨hb, rfl, hm, hl⟩
    exact ⟨layer, hl, mip, hm, rfl, hb⟩

private theorem expand_length (r : BarrierRange τ) : (r.expand (κ := κ)).length = r.layers * r.mips := by
  simp [expand, List.length_flatMap, List.map_const']

end

/-- Two ranges that are one range together have the same mips and neighbouring layers, or the same
layers and neighbouring mips. `h` has the corner of `q` in `r`. -/
private theorem not_apart_corner {q r s : BarrierRange τ} (hr : 0 < r.mips ∧ 0 < r.layers)
    (hs : 0 < s.mips ∧ 0 < s.layers) (ht : r.texture = s.texture) (hb : r.barrier = s.barrier)
    (hq : ∀ mip layer, q.Covers r.texture mip layer ↔
      r.Covers r.texture mip layer ∨ s.Covers r.texture mip layer)
    (h : r.Covers r.texture q.mip q.layer) : ¬ Apart r s := by
  intro ha
  obtain ⟨h1, h2⟩ := ha ht hb
  have hqt := ((hq r.mip r.layer).2 (.inl ⟨rfl, by omega, by omega⟩)).1
  simp only [Covers, true_and, hqt, ← ht] at hq h
  have hr1 := (hq r.mip r.layer).2 (.inl (by omega))
  have hr2 := (hq (r.mip + r.mips - 1) (r.layer + r.layers - 1)).2 (.inl (by omega))
  have hs1 := (hq s.mip s.layer).2 (.inr (by omega))
  have hs2 := (hq (s.mip + s.mips - 1) (s.layer + s.layers - 1)).2 (.inr (by omega))
  have h3 := (hq (r.mip + r.mips) r.layer).1
  have h4 := (hq q.mip (r.layer + r.layers)).1
  have h5 := (hq (q.mip + q.mips - 1) (r.layer + r.layers)).1
  have h6 := h1 r.layer (by omega)
  have h7 := h1 s.layer
  omega

private theorem not_apart {q r s : BarrierRange τ} (hr : 0 < r.mips ∧ 0 < r.layers)
    (hs : 0 < s.mips ∧ 0 < s.layers) (hb : r.barrier = s.barrier)
    (hq : ∀ t mip layer, q.Covers t mip layer ↔ r.Covers t mip layer ∨ s.Covers t mip layer) :
    ¬ Apart r s := by
  have hr1 := (hq r.texture r.mip r.layer).2 (.inl ⟨rfl, by omega, by omega⟩)
  have hs1 := (hq s.texture s.mip s.layer).2 (.inr ⟨rfl, by omega, by omega⟩)
  have ht : r.texture = s.texture := hr1.1.symm.trans hs1.1
  have hc : q.Covers r.texture q.mip q.layer := by
    obtain ⟨h1, h2, h3⟩ := hr1
    exact ⟨h1, by omega, by omega⟩
  rcases (hq _ _ _).1 hc with h | h
  · exact not_apart_corner hr hs ht hb (hq r.texture) h
  · intro ha
    refine not_apart_corner hs hr ht.symm hb.symm (fun mip layer => ?_) (ht ▸ h) fun ht hb => ?_
    · exact (hq _ _ _).trans or_comm
    · obtain ⟨h1, h2⟩ := ha ht.symm hb.symm
      exact ⟨fun l hs hr => (h1 l hr hs).symm, fun hm hn => (h2 hm.symm hn.symm).symm⟩

end BarrierRange

/-! ## What merging guarantees -/

section
variable [Ord τ] [LawfulEqOrd τ] [Subresources κ τ]

open BarrierRange

/-- **Nothing is lost, added or doubled.** The result stands for exactly the barriers of the batch. -/
theorem mergeBarriers_perm (bs : List (κ × Barrier)) : (mergeBarriers bs).expand.Perm bs := by
  rw [Merged.expand, flatMap_expand]
  refine (List.Perm.append_left _ ((merge_spots (subresources bs)).map ofSpot)).trans ?_
  rw [ofSpot_subresources]
  exact List.filter_append_perm _ bs

/-- **A range covers what the batch had, with the same barrier.** So it never joins two different
barriers. -/
theorem mergeBarriers_covers (bs : List (κ × Barrier)) (t : τ) (mip layer : Nat) (b : Barrier) :
    (Subresources.cell t mip layer, b) ∈ bs ↔
      ∃ r ∈ (mergeBarriers bs).ranges, r.barrier = b ∧ r.Covers t mip layer := by
  rw [← (mergeBarriers_perm bs).mem_iff, Merged.expand, List.mem_append, List.mem_flatMap]
  constructor
  · rintro (h | ⟨r, hr, h⟩)
    · have := (List.mem_filter.1 h).2
      simp [split_cell] at this
    · exact ⟨r, hr, mem_expand.1 h⟩
  · rintro ⟨r, hr, h⟩; exact .inr ⟨r, hr, mem_expand.2 h⟩

/-- **No range is empty.** Direct3D 12 would take a range of zero mips for a single subresource. -/
theorem mergeBarriers_nonempty (bs : List (κ × Barrier)) :
    ∀ r ∈ (mergeBarriers bs).ranges, 0 < r.mips ∧ 0 < r.layers := merge_pos _

omit [Ord τ] [LawfulEqOrd τ] in
private theorem length_le_expand {rs : List (BarrierRange τ)}
    (h : ∀ r ∈ rs, 0 < r.mips ∧ 0 < r.layers) :
    rs.length ≤ (rs.flatMap (·.expand (κ := κ))).length := by
  induction rs with
  | nil => exact Nat.le_refl _
  | cons r rs ih =>
    have h1 := ih fun s hs => h s (List.mem_cons_of_mem _ hs)
    have h2 : 0 < r.layers * r.mips := Nat.mul_pos (h r (by simp)).2 (h r (by simp)).1
    rw [List.flatMap_cons, List.length_append, expand_length, List.length_cons]
    omega

/-- There are never more barriers than before. -/
theorem mergeBarriers_length (bs : List (κ × Barrier)) :
    (mergeBarriers bs).others.length + (mergeBarriers bs).ranges.length ≤ bs.length := by
  rw [← (mergeBarriers_perm bs).length_eq, Merged.expand, List.length_append]
  exact Nat.add_le_add_left (length_le_expand (mergeBarriers_nonempty bs)) _

/-- **Ranges do not overlap.** The hypothesis says that the batch has one barrier for each cell at
most, which `planGrouped_nodup` shows for the batches of planned programs. -/
theorem mergeBarriers_disjoint {bs : List (κ × Barrier)} (h : (bs.map (·.1)).Nodup) :
    (mergeBarriers bs).ranges.Pairwise fun r s =>
      ∀ t mip layer, ¬ (r.Covers t mip layer ∧ s.Covers t mip layer) := by
  have h1 := h.perm ((mergeBarriers_perm bs).map (·.1)).symm
  rw [Merged.expand, List.map_append] at h1
  have h2 := List.pairwise_map.1 (List.nodup_append.1 h1).2.1
  refine (List.pairwise_flatMap.1 h2).2.imp fun h t mip layer ⟨hr, hs⟩ => ?_
  exact h _ (mem_expand.2 ⟨rfl, hr⟩) _ (mem_expand.2 ⟨rfl, hs⟩) rfl

variable [TransOrd τ]

/-- **The order of the batch does not matter.** -/
theorem mergeBarriers_congr {bs cs : List (κ × Barrier)} (h : bs.Perm cs) :
    (mergeBarriers bs).ranges = (mergeBarriers cs).ranges ∧
      (mergeBarriers bs).others.Perm (mergeBarriers cs).others :=
  ⟨merge_congr (h.filterMap _), h.filter _⟩

omit [Ord τ] [LawfulEqOrd τ] [TransOrd τ] in
private theorem nodup_subresources {bs : List (κ × Barrier)} (h : (bs.map (·.1)).Nodup) :
    (subresources bs).Nodup := by
  have h1 : bs.Nodup := (List.pairwise_map.1 h).imp fun h he => h (by rw [he])
  have h2 := h1.filter fun p => !(Subresources.split p.1).isNone
  rw [← ofSpot_subresources] at h2
  exact (List.pairwise_map.1 h2).imp fun h he => h (by rw [he])

/-- The gaps between the ranges, which `mergeBarriers_unique` asks for. -/
theorem mergeBarriers_apart {bs : List (κ × Barrier)} (h : (bs.map (·.1)).Nodup) :
    (mergeBarriers bs).ranges.Pairwise Apart := merge_apart (nodup_subresources h)

/-- **Nothing is left to join.** No two ranges of the result could be one range, whichever way they
are joined. Without the hypothesis this is false: a batch that has the same barrier twice for each of
two neighbouring mips gets one range for both mips, and one more for each. -/
theorem mergeBarriers_tight {bs : List (κ × Barrier)} (h : (bs.map (·.1)).Nodup) :
    (mergeBarriers bs).ranges.Pairwise fun r s =>
      ∀ q : BarrierRange τ, ¬ (q.expand (κ := κ)).Perm (r.expand ++ s.expand) := by
  refine (mergeBarriers_apart h).imp_of_mem fun {r s} hr hs ha q hq => ?_
  have hr := mergeBarriers_nonempty bs r hr
  have hs := mergeBarriers_nonempty bs s hs
  have key : ∀ t mip layer b, q.barrier = b ∧ q.Covers t mip layer ↔
      (r.barrier = b ∧ r.Covers t mip layer) ∨ (s.barrier = b ∧ s.Covers t mip layer) := by
    intro t mip layer b
    rw [← mem_expand (κ := κ), hq.mem_iff, List.mem_append, mem_expand, mem_expand]
  have h1 := (key r.texture r.mip r.layer r.barrier).2 (.inl ⟨rfl, rfl, by omega, by omega⟩)
  have h2 := (key s.texture s.mip s.layer s.barrier).2 (.inr ⟨rfl, rfl, by omega, by omega⟩)
  have hb : r.barrier = s.barrier := h1.1.symm.trans h2.1
  refine not_apart (q := q) hr hs hb (fun t mip layer => ?_) ha
  have := key t mip layer r.barrier
  simpa only [h1.1, ← hb, true_and] using this

/-- **The result is the only one of its kind.** Any other way to cut the batch into ranges with such
gaps between them has the same ranges. -/
theorem mergeBarriers_unique {bs : List (κ × Barrier)} {m : Merged κ τ}
    (hothers : ∀ p ∈ m.others, Subresources.split p.1 = none)
    (hpos : ∀ r ∈ m.ranges, 0 < r.mips ∧ 0 < r.layers) (ha : m.ranges.Pairwise Apart)
    (h : bs.Perm m.expand) :
    (mergeBarriers bs).ranges.Perm m.ranges ∧ (mergeBarriers bs).others.Perm m.others := by
  constructor
  · refine merge_unique hpos ha ?_
    have h1 : (subresources bs).Perm (subresources m.expand) := h.filterMap _
    have h2 : subresources m.others = [] :=
      List.filterMap_eq_nil_iff.2 fun p hp => by simp [hothers p hp]
    have h3 : subresources m.expand = m.ranges.flatMap spots := by
      rw [Merged.expand, flatMap_expand, subresources, List.filterMap_append]
      show subresources m.others ++ subresources _ = _
      rw [h2, subresources_ofSpot, List.nil_append]
    rwa [h3] at h1
  · have h1 := h.filter fun (p : κ × Barrier) => (Subresources.split p.1).isNone
    have h2 : m.others.filter (fun p => (Subresources.split p.1).isNone) = m.others :=
      List.filter_eq_self.2 fun p hp => by simp [hothers p hp]
    have h3 : (m.ranges.flatMap (·.expand (κ := κ))).filter
        (fun p => (Subresources.split p.1).isNone) = [] := by
      rw [flatMap_expand, List.filter_eq_nil_iff]
      intro p hp
      obtain ⟨x, _, rfl⟩ := List.mem_map.1 hp
      simp [ofSpot, split_cell]
    rwa [Merged.expand, List.filter_append, h2, h3, List.append_nil] at h1

/-- **A full box becomes one range**, in whatever order the batch has it. The box can be a whole
texture, one mip of all layers, or all mips of one layer. -/
theorem mergeBarriers_box {bs : List (κ × Barrier)} (r : BarrierRange τ)
    (hr : 0 < r.mips ∧ 0 < r.layers) (h : bs.Perm r.expand) : mergeBarriers bs = ⟨[], [r]⟩ := by
  obtain ⟨h1, h2⟩ := mergeBarriers_unique (bs := bs) (m := ⟨[], [r]⟩) (by simp) (by simpa using hr)
    (List.pairwise_singleton _ _) (by simpa [Merged.expand] using h)
  have h1 := List.perm_singleton.1 h1
  have h2 := List.perm_nil.1 h2
  generalize mergeBarriers bs = m at h1 h2
  cases m; simp_all

omit [Ord τ] [LawfulEqOrd τ] [TransOrd τ] in
private theorem flatMap_append_perm {α β : Type} (f g : α → List β) (l : List α) :
    (l.flatMap fun a => f a ++ g a).Perm (l.flatMap f ++ l.flatMap g) := by
  induction l with
  | nil => exact .nil
  | cons a l ih =>
    simp only [List.flatMap_cons, List.append_assoc]
    refine .append_left _ ((ih.append_left _).trans ?_)
    simp only [← List.append_assoc]
    exact List.perm_append_comm.append_right _

private theorem range_without {k n : Nat} (h : k < n) :
    (List.range' 0 n).filter (· != k) = List.range' 0 k ++ List.range' (k + 1) (n - (k + 1)) := by
  have h1 : List.range' 0 n = List.range' 0 k ++ (k :: List.range' (k + 1) (n - (k + 1))) := by
    rw [← List.range'_succ, show n - (k + 1) + 1 = n - k by omega]
    have := List.range'_append_1 (s := 0) (m := k) (n := n - k)
    rw [Nat.zero_add, Nat.add_sub_cancel' (Nat.le_of_lt h)] at this
    exact this.symm
  rw [h1, List.filter_append, List.filter_cons, ite_eq_right (by simp)]
  congr 1 <;> refine List.filter_eq_self.2 fun a ha => ?_ <;>
    have := List.mem_range'_1.1 ha <;> simp only [bne_iff_ne, ne_eq] <;> omega

/-- **All mips but one become two ranges**, one below it and one above it. -/
theorem mergeBarriers_box_without_mip {bs : List (κ × Barrier)} (t : τ) (b : Barrier)
    {mip mips layers : Nat} (h0 : 0 < mip) (h1 : mip + 1 < mips) (h2 : 0 < layers)
    (h : bs.Perm ((BarrierRange.expand ⟨t, 0, mips, 0, layers, b⟩).filter fun (k, _) =>
      (Subresources.split k).all fun (_, m, _) => m != mip)) :
    (mergeBarriers bs).others = [] ∧ (mergeBarriers bs).ranges.Perm
      [⟨t, 0, mip, 0, layers, b⟩, ⟨t, mip + 1, mips - (mip + 1), 0, layers, b⟩] := by
  have hf : (BarrierRange.expand (κ := κ) ⟨t, 0, mips, 0, layers, b⟩).filter (fun (k, _) =>
      (Subresources.split k).all fun (_, m, _) => m != mip) =
      (List.range' 0 layers).flatMap fun layer =>
        ((List.range' 0 mips).filter (· != mip)).map fun m => (Subresources.cell t m layer, b) := by
    simp only [expand, List.filter_flatMap, List.filter_map, Function.comp_def, split_cell, Option.all_some]
  rw [hf, range_without (by omega)] at h
  simp only [List.map_append] at h
  obtain ⟨h3, h4⟩ := mergeBarriers_unique (bs := bs)
    (m := ⟨[], [⟨t, 0, mip, 0, layers, b⟩, ⟨t, mip + 1, mips - (mip + 1), 0, layers, b⟩]⟩)
    (by simp) (by simp; omega) (by simp [Apart])
    (h.trans ((flatMap_append_perm _ _ _).trans (by simp [Merged.expand, expand])))
  exact ⟨List.perm_nil.1 h4, h3⟩

end

/-! ## Planned programs -/

section
open Race

variable {α : Type} [BEq κ] [LawfulBEq κ] [Hashable κ] [LawfulHashable κ]

namespace Gather

private def Distinct (bs : List (κ × Barrier)) : Prop := (bs.map (·.1)).Nodup

omit [BEq κ] [LawfulBEq κ] [Hashable κ] [LawfulHashable κ] in
private theorem mem_close {bs held : List (κ × Barrier)} {since : List (Step κ α)} {ops : List (Op κ α)}
    (hh : Distinct held) (h : .barriers bs ∈ close held since ops) : Distinct bs ∨ .barriers bs ∈ ops := by
  rw [close_eq] at h
  simp only [List.mem_append, List.mem_map, reduceCtorEq, and_false, exists_false, or_false] at h
  rcases h with h | h
  · split at h
    · cases h
    · cases List.mem_singleton.1 h
      left
      rw [Distinct, List.map_reverse]
      exact hh.perm (List.reverse_perm _).symm
  · exact .inr h

omit [LawfulBEq κ] [LawfulHashable κ] in
private theorem planBarriers_distinct (s : Cells κ) (st : Step κ α) (more : Ahead κ) :
    Distinct (planBarriers s st.accesses more) := by
  refine List.pairwise_map.2 (List.pairwise_filterMap.2 ((List.pairwise_map.1 st.nodup).imp ?_))
  intro p q hpq x hx y hy
  obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 hx
  obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 hy
  exact hpq

private theorem planAhead_distinct (p : List (Step κ α × Ahead κ)) : ∀ (s : Cells κ) bs,
    .barriers bs ∈ (planAhead s p).1 → Distinct bs := by
  induction p with
  | nil => intro s bs h; cases h
  | cons q p ih =>
    obtain ⟨st, more⟩ := q
    intro s bs h
    simp only [planAhead] at h
    split at h
    · rcases List.mem_cons.1 h with h | h
      · cases h
      · exact ih _ bs h
    · rcases List.mem_cons.1 h with h | h
      · cases h; exact planBarriers_distinct s st more
      · rcases List.mem_cons.1 h with h | h
        · cases h
        · exact ih _ bs h

/-- Every barrier in `held` is for a step in `since`, so a batch that joins it has other cells. -/
private theorem go_distinct (p : List (Step κ α × Ahead κ)) : ∀ (s : Cells κ)
    (held : List (κ × Barrier)) (since : List (Step κ α)) (touched : Std.HashSet κ), Distinct held →
    (∀ k ∈ held.map (·.1), k ∈ touched) →
    ∀ bs, .barriers bs ∈ go held since touched (planAhead s p).1 → Distinct bs := by
  induction p with
  | nil =>
    intro s held since touched hd _ bs h
    exact (mem_close hd h).elim id fun h => by cases h
  | cons q p ih =>
    obtain ⟨st, more⟩ := q
    intro s held since touched hd ht bs h
    simp only [planAhead] at h
    split at h
    · exact ih _ held _ _ hd (fun k hk => (mem_touched _ _ _).2 (.inr (ht k hk))) bs h
    · have hb := planBarriers_distinct s st more
      have hst : ∀ k ∈ (planBarriers s st.accesses more).map (·.1), k ∈ st.accesses.map (·.1) := by
        intro k hk
        obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hk
        obtain ⟨a, ha, _⟩ := planBarriers_needed s st.accesses more x hx
        exact List.mem_map.2 ⟨_, ha, rfl⟩
      have hr : Distinct (planBarriers s st.accesses more).reverse := by
        rw [Distinct, List.map_reverse]; exact hb.perm (List.reverse_perm _).symm
      rw [show (planStep s st more).1 = planBarriers s st.accesses more from rfl] at h
      generalize (planStep s st more).2 = s' at h
      simp only [go] at h
      split at h
      · rename_i hc
        simp only [Bool.and_eq_true, List.all_eq_true] at hc
        refine ih _ _ _ _ ?_ (fun k hk => (mem_touched _ _ _).2 ?_) bs h
        · rw [Distinct, List.map_append, List.nodup_append]
          refine ⟨hr, hd, fun a ha b hb he => ?_⟩
          subst he
          rw [List.map_reverse, List.mem_reverse] at ha
          obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ha
          have : x.1 ∉ touched := by simpa using hc.2 x hx
          exact this (ht _ hb)
        · rw [List.map_append, List.mem_append, List.map_reverse, List.mem_reverse] at hk
          exact hk.imp (hst k) (ht k)
      · refine (mem_close hd h).elim id fun h => ih _ _ _ _ hr (fun k hk => ?_) bs h
        rw [List.map_reverse, List.mem_reverse] at hk
        exact (mem_touched _ _ _).2 (.inl (hst k hk))

end Gather

/-- **A planned batch has one barrier for each cell at most**, however the batches are grouped. -/
theorem planGrouped_nodup (g : Grouping) (s : Cells κ) (p : List (Step κ α)) {bs : List (κ × Barrier)}
    (h : .barriers bs ∈ (planGrouped g s p).1) : (bs.map (·.1)).Nodup := by
  cases g with
  | perStep => exact Gather.planAhead_distinct _ s bs h
  | gathered => exact Gather.go_distinct _ s [] [] {} List.nodup_nil (by simp) bs h

omit [Hashable κ] [LawfulHashable κ] in
/-- Events on different cells can change places: no cell sees the difference. -/
private theorem only_perm {l m : List (κ × Event)} (h : l.Perm m)
    (hn : (l.map (·.1)).Nodup) (k : κ) : only k l = only k m := by
  have key : ∀ {l : List (κ × Event)}, (l.map (·.1)).Nodup → (only k l).Pairwise fun _ _ => False := by
    intro l hn
    refine List.pairwise_filterMap.2 ((List.pairwise_map.1 hn).imp fun {x y} hxy a ha b hb => hxy ?_)
    simp only [Option.ite_none_right_eq_some, beq_iff_eq] at ha hb
    exact ha.1.trans hb.1.symm
  exact (h.filterMap _).eq_of_pairwise (fun _ _ _ _ h => h.elim) (key hn) (key (hn.perm (h.map _)))

variable [Ord τ] [LawfulEqOrd τ] [Subresources κ τ]

/-- What an operation means when its barriers are merged: the ranges, written out again. The device
does not call this. It lowers the ranges as they are. -/
def Op.merged : Op κ α → Op κ α
  | .barriers bs => .barriers (mergeBarriers bs).expand
  | .step st => .step st

omit [Hashable κ] [LawfulHashable κ] in
/-- **Every cell sees the same** accesses and barriers, in the same order. -/
theorem merged_trace {ops : List (Op κ α)}
    (h : ∀ bs, .barriers bs ∈ ops → (bs.map (·.1)).Nodup) (k : κ) :
    trace k (ops.map Op.merged) = trace k ops := by
  induction ops with
  | nil => rfl
  | cons op ops ih =>
    rw [List.map_cons, Gather.trace_cons, Gather.trace_cons, ih fun bs hb => h bs (by simp [hb])]
    congr 1
    cases op with
    | step st => rfl
    | barriers bs =>
      refine only_perm ((mergeBarriers_perm bs).map _) ?_ k
      have hn := (h bs (by simp)).perm ((mergeBarriers_perm bs).map (·.1)).symm
      simpa [flat, Function.comp_def] using hn

/-- **Soundness.** The rules accept a planned program with its barriers merged, and `planGrouped`
reports the cells it ends with. -/
theorem planGrouped_merged_sound (g : Grouping) (p : List (Step κ α)) (s : Cells κ) :
    ∃ t, s.execAll ((planGrouped g s p).1.map Op.merged) = some t ∧
      ∀ k, t.get k = (planGrouped g s p).2.get k := by
  obtain ⟨s', h, hs'⟩ := planGrouped_sound g p s
  have ht := merged_trace fun bs => planGrouped_nodup g s p (bs := bs)
  have hr := execAll_get h
  obtain ⟨t, he⟩ := execFlat_of_traces (((planGrouped g s p).1.map Op.merged).flatMap flat) s fun k => by
    show (runTrace (s.get k) (trace k _)).isSome
    rw [ht, hr k]; rfl
  rw [← execAll_eq_flat] at he
  refine ⟨t, he, fun k => ?_⟩
  have := execAll_get he k
  rw [ht, hr k] at this
  exact (Option.some.inj this).symm.trans (hs' k)

/-- **No race, with the barriers merged.** The first part of the conclusion is the hypothesis for the
next submission. -/
theorem planGrouped_merged_raceFree (g : Grouping) {past : κ → List Event} {s : Cells κ}
    (h : Explains past s) (p : List (Step κ α)) :
    Explains (fun k => (trace k ((planGrouped g s p).1.map Op.merged)).reverse ++ past k)
        (planGrouped g s p).2 ∧
      ∀ k, RaceFree ((trace k ((planGrouped g s p).1.map Op.merged)).reverse ++ past k) := by
  simpa only [merged_trace fun bs => planGrouped_nodup g s p (bs := bs)] using planGrouped_raceFree g h p

end

end LRHI
