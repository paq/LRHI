module

/-!
# Placement of resources in native heaps

Native memory is made in large heaps, and resources are placed in them. A `Heap` keeps the free
blocks of one of them. An `Arena` keeps all heaps, and finds one of the right kind for a request.

Neither stores what is live at run time, because nothing would read it. `Heap.Holds` and
`Arena.Holds` say it instead: given the list of everything that was handed out and not given back,
the free blocks are exactly the rest.
-/

@[expose] public section

namespace LRHI

/-- The bytes from `offset` to `offset + size`. -/
structure Block where
  offset : Nat
  size : Nat
  deriving Repr, DecidableEq, Inhabited

namespace Block

/-- The first offset behind the block. -/
def stop (b : Block) : Nat := b.offset + b.size

def Has (b : Block) (p : Nat) : Prop := b.offset ≤ p ∧ p < b.stop

def Disjoint (a b : Block) : Prop := a.stop ≤ b.offset ∨ b.stop ≤ a.offset

theorem Disjoint.symm {a b : Block} (h : a.Disjoint b) : b.Disjoint a := Or.symm h

/-- Disjoint blocks have no byte in common. -/
theorem disjoint_iff {a b : Block} (ha : 0 < a.size) (hb : 0 < b.size) :
    a.Disjoint b ↔ ∀ p, a.Has p → ¬ b.Has p := by
  unfold Disjoint Has stop
  constructor
  · intro h p; omega
  · intro h
    have h1 := h a.offset
    have h2 := h b.offset
    omega

/-- What lies between two offsets: one block, or nothing. -/
def between (lo hi : Nat) : List Block := if lo < hi then [⟨lo, hi - lo⟩] else []

/-- The first multiple of `align` that is not in front of the block. -/
def alignedOffset (b : Block) (align : Nat) : Nat := (b.offset + align - 1) / align * align

/-- Cut a part of `size` bytes out of a free block. The padding in front of it and the rest behind
it stay free. Refuses an empty part and an alignment of zero, which no resource has. -/
def carve (b : Block) (size align : Nat) : Option (Block × List Block) :=
  let offset := b.alignedOffset align
  if 0 < size ∧ 0 < align ∧ offset + size ≤ b.stop then
    some (⟨offset, size⟩, between b.offset offset ++ between (offset + size) b.stop)
  else none

/-- How free blocks follow each other: in the order of their offsets, and with a gap between them. -/
def Apart (a b : Block) : Prop := a.stop < b.offset

/-- Take a part out of the first free block with room for it. -/
def takeFirst (size align : Nat) : List Block → Option (Block × List Block)
  | [] => none
  | f :: fs =>
    match f.carve size align with
    | some (b, rest) => some (b, rest ++ fs)
    | none => (takeFirst size align fs).map fun (b, rest) => (b, f :: rest)

/-- Put a block back in its place, and join it with the neighbours that it touches. -/
def putBack (b : Block) : List Block → List Block
  | [] => [b]
  | f :: fs =>
    if b.stop < f.offset then b :: f :: fs
    else if b.stop = f.offset then ⟨b.offset, b.size + f.size⟩ :: fs
    else if f.stop = b.offset then putBack ⟨f.offset, f.size + b.size⟩ fs
    else f :: putBack b fs

theorem mem_between {lo hi : Nat} {b : Block} :
    b ∈ between lo hi ↔ lo < hi ∧ b = ⟨lo, hi - lo⟩ := by
  unfold between; split <;> simp [*]

private theorem alignedOffset_spec (b : Block) {align : Nat} (ha : 0 < align) :
    align ∣ b.alignedOffset align ∧ b.offset ≤ b.alignedOffset align ∧
      ∀ m, align ∣ m → b.offset ≤ m → b.alignedOffset align ≤ m := by
  unfold alignedOffset
  refine ⟨⟨_, Nat.mul_comm _ _⟩, ?_, ?_⟩
  · have h1 := Nat.div_add_mod (b.offset + align - 1) align
    have h2 := Nat.mod_lt (b.offset + align - 1) ha
    rw [Nat.mul_comm] at h1
    omega
  · rintro _ ⟨k, rfl⟩ h
    have : (b.offset + align - 1) / align < k + 1 := by
      rw [Nat.div_lt_iff_lt_mul ha, Nat.add_mul, Nat.mul_comm k align]; omega
    rw [Nat.mul_comm align k]
    exact Nat.mul_le_mul_right align (by omega)

private theorem carve_spec {f b : Block} {size align : Nat} {rest : List Block}
    (h : f.carve size align = some (b, rest)) :
    0 < size ∧ b.size = size ∧ align ∣ b.offset ∧ f.offset ≤ b.offset ∧ b.stop ≤ f.stop ∧
      rest = between f.offset b.offset ++ between b.stop f.stop := by
  dsimp only [carve] at h
  split at h
  · rename_i hc
    obtain ⟨h1, h2, h3⟩ := hc
    cases h
    have := f.alignedOffset_spec h2
    exact ⟨h1, rfl, this.1, this.2.1, h3, rfl⟩
  · cases h

private theorem mem_putBack {b : Block} : ∀ {fs : List Block} {n : Nat},
    n < b.offset → (∀ f ∈ fs, n < f.offset) → ∀ g ∈ b.putBack fs, n < g.offset
  | [], n, hb, _, g, hg => by
    rw [putBack, List.mem_singleton] at hg
    rwa [hg]
  | f :: fs, n, hb, hf, g, hg => by
    have h1 := hf f (by simp)
    have h2 := fun x hx => hf x (List.mem_cons_of_mem f hx)
    unfold putBack at hg
    split at hg
    · rcases List.mem_cons.1 hg with rfl | hg
      · exact hb
      · exact hf g hg
    · split at hg
      · rcases List.mem_cons.1 hg with rfl | hg
        · exact hb
        · exact h2 g hg
      · split at hg
        · exact mem_putBack (b := ⟨f.offset, f.size + b.size⟩) h1 h2 g hg
        · rcases List.mem_cons.1 hg with rfl | hg
          · exact h1
          · exact mem_putBack hb h2 g hg

private theorem putBack_spec {b : Block} : ∀ {fs : List Block}, fs.Pairwise Apart →
    0 < b.size → (∀ f ∈ fs, 0 < f.size ∧ f.Disjoint b) →
    (b.putBack fs).Pairwise Apart ∧ (∀ g ∈ b.putBack fs, 0 < g.size) ∧
      ∀ p, (∃ g ∈ b.putBack fs, g.Has p) ↔ b.Has p ∨ ∃ f ∈ fs, f.Has p
  | [], _, hb, _ => by simp [putBack, hb]
  | f :: fs, ha, hb, hf => by
    obtain ⟨ha1, ha2⟩ := List.pairwise_cons.1 ha
    obtain ⟨hf1, hf2⟩ := hf f (by simp)
    have hfs := fun x hx => hf x (List.mem_cons_of_mem f hx)
    unfold putBack
    split
    · rename_i h1
      refine ⟨List.pairwise_cons.2 ⟨fun g hg => ?_, ha⟩, ?_, ?_⟩
      · rcases List.mem_cons.1 hg with rfl | hg
        · exact h1
        · have := ha1 g hg
          unfold Apart stop at *; omega
      · intro g hg
        rcases List.mem_cons.1 hg with rfl | hg
        · exact hb
        · exact (hf g hg).1
      · simp
    · split
      · rename_i h1 h2
        refine ⟨List.pairwise_cons.2 ⟨fun g hg => ?_, ha2⟩, ?_, fun p => ?_⟩
        · have := ha1 g hg
          unfold Apart stop at *; simp only; omega
        · intro g hg
          rcases List.mem_cons.1 hg with rfl | hg
          · exact Nat.add_pos_left hb _
          · exact (hfs g hg).1
        · have : Has ⟨b.offset, b.size + f.size⟩ p ↔ b.Has p ∨ f.Has p := by
            unfold Has stop at *; simp only; omega
          simp only [List.mem_cons, exists_eq_or_imp, this, or_assoc]
      · split
        · rename_i h1 h2 h3
          obtain ⟨ih1, ih2, ih3⟩ := putBack_spec (b := ⟨f.offset, f.size + b.size⟩) ha2
            (Nat.add_pos_left hf1 _) fun g hg => ⟨(hfs g hg).1, by
              have h4 := (hfs g hg).2
              have h5 := ha1 g hg
              unfold Apart Disjoint stop at *; simp only; omega⟩
          refine ⟨ih1, ih2, fun p => ?_⟩
          have : Has ⟨f.offset, f.size + b.size⟩ p ↔ b.Has p ∨ f.Has p := by
            unfold Has stop at *; simp only; omega
          rw [ih3 p, this]
          simp only [List.mem_cons, exists_eq_or_imp, or_assoc]
        · rename_i h1 h2 h3
          obtain ⟨ih1, ih2, ih3⟩ := putBack_spec ha2 hb hfs
          have h4 : f.stop < b.offset := by
            unfold Disjoint at hf2; omega
          refine ⟨List.pairwise_cons.2 ⟨mem_putBack h4 ha1, ih1⟩, ?_, fun p => ?_⟩
          · intro g hg
            rcases List.mem_cons.1 hg with rfl | hg
            · exact hf1
            · exact ih2 g hg
          · simp only [List.mem_cons, exists_eq_or_imp, ih3 p]
            exact or_left_comm

/-- What `takeFirst` takes lies in one of the free blocks, and so does each block that is left. -/
private theorem takeFirst_within {size align : Nat} : ∀ {fs rest : List Block} {b : Block},
    takeFirst size align fs = some (b, rest) →
    ∀ g ∈ b :: rest, ∃ f ∈ fs, f.offset ≤ g.offset ∧ g.stop ≤ f.stop
  | [], _, _, h => by cases h
  | f :: fs, rest, b, h => by
    unfold takeFirst at h
    split at h
    · rename_i c cs hc
      cases h
      obtain ⟨-, -, -, h1, h2, rfl⟩ := carve_spec hc
      intro g hg
      simp only [List.mem_cons, List.mem_append, mem_between] at hg
      rcases hg with rfl | (⟨h3, rfl⟩ | ⟨h3, rfl⟩) | hg
      · exact ⟨f, by simp, h1, h2⟩
      · exact ⟨f, by simp, Nat.le_refl _, by unfold stop at *; simp only; omega⟩
      · exact ⟨f, by simp, by unfold stop at *; simp only; omega,
          by unfold stop at *; simp only; omega⟩
      · exact ⟨g, by simp [hg], Nat.le_refl _, Nat.le_refl _⟩
    · simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
      obtain ⟨⟨c, cs⟩, h1, rfl, rfl⟩ := h
      intro g hg
      by_cases hgf : g = f
      · exact ⟨f, by simp, by simp [hgf], by simp [hgf]⟩
      · obtain ⟨x, hx, h2⟩ := takeFirst_within h1 g (by simpa [hgf] using hg)
        exact ⟨x, by simp [hx], h2⟩

private theorem takeFirst_spec {size align : Nat} : ∀ {fs rest : List Block} {b : Block},
    takeFirst size align fs = some (b, rest) →
    fs.Pairwise Apart → (∀ f ∈ fs, 0 < f.size) →
    0 < size ∧ b.size = size ∧ align ∣ b.offset ∧
      rest.Pairwise Apart ∧ (∀ g ∈ rest, 0 < g.size ∧ g.Disjoint b) ∧
      ∀ p, (∃ f ∈ fs, f.Has p) ↔ b.Has p ∨ ∃ g ∈ rest, g.Has p
  | [], _, _, h, _, _ => by cases h
  | f :: fs, rest, b, h, ha, hpos => by
    obtain ⟨ha1, ha2⟩ := List.pairwise_cons.1 ha
    unfold takeFirst at h
    split at h
    · rename_i c cs hc
      cases h
      obtain ⟨h1, h2, h3, h4, h5, rfl⟩ := carve_spec hc
      refine ⟨h1, h2, h3, ?_, ?_, fun p => ?_⟩
      · rw [List.append_assoc, List.pairwise_append, List.pairwise_append]
        refine ⟨?_, ⟨?_, ha2, ?_⟩, ?_⟩
        · unfold between; split <;> simp
        · unfold between; split <;> simp
        · intro x hx y hy
          obtain ⟨h6, rfl⟩ := mem_between.1 hx
          have := ha1 y hy
          unfold Apart stop at *; simp only; omega
        · intro x hx y hy
          obtain ⟨h6, rfl⟩ := mem_between.1 hx
          rcases List.mem_append.1 hy with hy | hy
          · obtain ⟨h7, rfl⟩ := mem_between.1 hy
            unfold Apart stop at *; simp only; omega
          · have := ha1 y hy
            unfold Apart stop at *; simp only; omega
      · intro g hg
        simp only [List.mem_append, mem_between] at hg
        rcases hg with (⟨h6, rfl⟩ | ⟨h6, rfl⟩) | hg
        · refine ⟨?_, .inl ?_⟩ <;> (unfold stop at *; simp only; omega)
        · refine ⟨?_, .inr ?_⟩ <;> (unfold stop at *; simp only; omega)
        · refine ⟨hpos g (by simp [hg]), .inr ?_⟩
          have := ha1 g hg
          unfold Apart stop at *; omega
      · simp only [List.mem_cons, List.mem_append, or_and_right, exists_or, exists_eq_left, ← or_assoc,
          mem_between, and_assoc, exists_and_left]
        refine or_congr ?_ Iff.rfl
        unfold Has stop at *; simp only; omega
    · simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
      obtain ⟨⟨c, cs⟩, h1, rfl, rfl⟩ := h
      have hin := takeFirst_within h1
      obtain ⟨h2, h3, h4, h5, h6, h7⟩ := takeFirst_spec h1 ha2 fun g hg => hpos g (by simp [hg])
      have hf : ∀ g ∈ c :: cs, f.Apart g := fun g hg => by
        obtain ⟨x, hx, h8, _⟩ := hin g hg
        exact Nat.lt_of_lt_of_le (ha1 x hx) h8
      refine ⟨h2, h3, h4, List.pairwise_cons.2 ⟨fun g hg => hf g (by simp [hg]), h5⟩, ?_, fun p => ?_⟩
      · intro g hg
        rcases List.mem_cons.1 hg with rfl | hg
        · exact ⟨hpos _ (by simp), .inl (Nat.le_of_lt (hf c (by simp)))⟩
        · exact h6 g hg
      · simp only [List.mem_cons, exists_eq_or_imp, h7 p]
        exact or_left_comm

end Block

/-- Two elements of a list are related one way or the other. -/
private theorem pairwise_total {α : Type} {R : α → α → Prop} {l : List α} (h : l.Pairwise R) :
    ∀ a ∈ l, ∀ b ∈ l, a = b ∨ R a b ∨ R b a :=
  List.Pairwise.forall_of_forall_of_flip (fun _ _ => .inl rfl) (h.imp fun h => .inr (.inl h))
    (h.imp fun h => .inr (.inr h))

/-- One heap: its size, and what is free in it, in the order of the offsets. -/
structure Heap where
  capacity : Nat
  free : List Block
  deriving Repr, DecidableEq

namespace Heap

/-- A heap with nothing in it. -/
def empty (capacity : Nat) : Heap := ⟨capacity, Block.between 0 capacity⟩

/-- Whether nothing lives in the heap. -/
def isEmpty (h : Heap) : Bool := h.free = Block.between 0 h.capacity

/--
Take `size` bytes at a multiple of `align`, or `none` if there is no room.

This is first fit. It stops at the first free block that will do, and it keeps the low offsets full,
so the high ones tend to stay in one piece. Best fit would have to look at every free block. For real
programs both waste about the same (Johnstone and Wilson, "The Memory Fragmentation Problem: Solved?").
-/
def alloc (h : Heap) (size align : Nat) : Option (Block × Heap) :=
  (Block.takeFirst size align h.free).map fun (b, free) => (b, { h with free })

/-- Give a block back. It must have come from `alloc` on this heap. -/
def release (h : Heap) (b : Block) : Heap := { h with free := b.putBack h.free }

/-- The free blocks and the `live` ones tile the heap: together they have every byte below
`capacity` once, and nothing else. No two free blocks touch, so all free memory in one place is
one block. The order of `live` does not matter. -/
structure Holds (h : Heap) (live : List Block) : Prop where
  apart : h.free.Pairwise Block.Apart
  positive : ∀ b ∈ h.free ++ live, 0 < b.size
  disjoint : (h.free ++ live).Pairwise Block.Disjoint
  covers : ∀ p, (∃ b ∈ h.free ++ live, b.Has p) ↔ p < h.capacity

theorem Holds.perm {h : Heap} {live live' : List Block} (hh : h.Holds live) (hp : live.Perm live') :
    h.Holds live' where
  apart := hh.apart
  positive b hb := hh.positive b ((hp.append_left h.free).mem_iff.2 hb)
  disjoint := (hp.append_left h.free).pairwise hh.disjoint Block.Disjoint.symm
  covers p := by
    rw [← hh.covers p]
    exact exists_congr fun b => and_congr_left' (hp.append_left h.free).mem_iff.symm

/-- Live blocks are inside the heap. -/
theorem Holds.stop_le {h : Heap} {live : List Block} (hh : h.Holds live) {b : Block} (hb : b ∈ live) :
    b.stop ≤ h.capacity := by
  have h1 := hh.positive b (by simp [hb])
  have h2 := (hh.covers (b.stop - 1)).1 ⟨b, by simp [hb], by unfold Block.Has Block.stop; omega⟩
  omega

/-- Live blocks do not overlap. -/
theorem Holds.live_disjoint {h : Heap} {live : List Block} (hh : h.Holds live) :
    live.Pairwise Block.Disjoint := (List.pairwise_append.1 hh.disjoint).2.1

theorem holds_empty (capacity : Nat) : (empty capacity).Holds [] := by
  unfold empty Block.between
  constructor
  · split <;> simp
  · split <;> simp [*]
  · split <;> simp
  · intro p
    split <;> simp [Block.Has, Block.stop]
    omega

theorem alloc_capacity {h h' : Heap} {size align : Nat} {b : Block}
    (ha : h.alloc size align = some (b, h')) : h'.capacity = h.capacity := by
  simp only [Heap.alloc, Option.map_eq_some_iff, Prod.mk.injEq] at ha
  obtain ⟨_, _, _, rfl⟩ := ha
  rfl

/-- **A fresh block.** What `alloc` hands out has the size and the alignment that were asked for, and
the heap then holds it next to everything it held before. -/
theorem Holds.alloc {h h' : Heap} {live : List Block} {size align : Nat} {b : Block} (hh : h.Holds live)
    (ha : h.alloc size align = some (b, h')) :
    b.size = size ∧ align ∣ b.offset ∧ h'.Holds (b :: live) := by
  simp only [Heap.alloc, Option.map_eq_some_iff, Prod.mk.injEq] at ha
  obtain ⟨⟨c, rest⟩, h1, rfl, rfl⟩ := ha
  obtain ⟨h2, h3, h4, h5, h6, h7⟩ :=
    Block.takeFirst_spec h1 hh.apart fun f hf => hh.positive f (by simp [hf])
  have hpos : ∀ x ∈ live, 0 < x.size := fun x hx => hh.positive x (by simp [hx])
  have hcross := (List.pairwise_append.1 hh.disjoint).2.2
  -- Whatever has a byte of the free blocks has none of a live one.
  have key : ∀ g ∈ c :: rest, 0 < g.size → ∀ x ∈ live, g.Disjoint x := fun g hg hgpos x hx =>
    (Block.disjoint_iff hgpos (hpos x hx)).2 fun p hp => by
      have : ∃ f ∈ h.free, f.Has p := (h7 p).2 <| by
        rcases List.mem_cons.1 hg with rfl | hg
        · exact .inl hp
        · exact .inr ⟨g, hg, hp⟩
      obtain ⟨f, hf, hfp⟩ := this
      exact (Block.disjoint_iff (hh.positive f (by simp [hf])) (hpos x hx)).1 (hcross f hf x hx) p hfp
  refine ⟨h3, h4, ⟨h5, ?_, ?_, fun p => ?_⟩⟩
  · intro x hx
    simp only [List.mem_append, List.mem_cons] at hx
    rcases hx with hx | rfl | hx
    · exact (h6 x hx).1
    · exact h3 ▸ h2
    · exact hpos x hx
  · rw [List.pairwise_append, List.pairwise_cons]
    refine ⟨h5.imp fun hab => .inl (Nat.le_of_lt hab), ⟨key c (by simp) (h3 ▸ h2), hh.live_disjoint⟩, ?_⟩
    intro x hx y hy
    rcases List.mem_cons.1 hy with rfl | hy
    · exact (h6 x hx).2
    · exact key x (by simp [hx]) (h6 x hx).1 y hy
  · rw [← hh.covers p]
    simp only [List.mem_append, List.mem_cons, or_and_right, exists_or, exists_eq_left, h7 p]
    rw [← or_assoc, or_comm (a := ∃ x, x ∈ rest ∧ x.Has p)]

/-- The block that `alloc` hands out is inside the heap and overlaps no live one. -/
theorem Holds.alloc_fresh {h h' : Heap} {live : List Block} {size align : Nat} {b : Block}
    (hh : h.Holds live) (ha : h.alloc size align = some (b, h')) :
    b.stop ≤ h.capacity ∧ ∀ x ∈ live, b.Disjoint x := by
  have h1 := (hh.alloc ha).2.2
  exact ⟨alloc_capacity ha ▸ h1.stop_le (by simp), (List.pairwise_cons.1 h1.live_disjoint).1⟩

theorem Holds.release_cons {h : Heap} {b : Block} {live : List Block} (hh : h.Holds (b :: live)) :
    (h.release b).Holds live := by
  obtain ⟨h1, h2, h3⟩ := List.pairwise_append.1 hh.disjoint
  obtain ⟨h4, h5⟩ := List.pairwise_cons.1 h2
  have hb : 0 < b.size := hh.positive b (by simp)
  have hpos : ∀ x ∈ live, 0 < x.size := fun x hx => hh.positive x (by simp [hx])
  obtain ⟨h6, h7, h8⟩ := Block.putBack_spec (b := b) hh.apart hb fun f hf =>
    ⟨hh.positive f (by simp [hf]), h3 f hf b (by simp)⟩
  refine ⟨h6, fun x hx => ?_, ?_, fun p => ?_⟩
  · rcases List.mem_append.1 hx with hx | hx
    · exact h7 x hx
    · exact hpos x hx
  · refine List.pairwise_append.2 ⟨h6.imp fun hab => .inl (Nat.le_of_lt hab), h5, fun g hg x hx => ?_⟩
    refine (Block.disjoint_iff (h7 g hg) (hpos x hx)).2 fun p hp => ?_
    rcases (h8 p).1 ⟨g, hg, hp⟩ with hp | ⟨f, hf, hp⟩
    · exact (Block.disjoint_iff hb (hpos x hx)).1 (h4 x hx) p hp
    · have h9 := h3 f hf x (by simp [hx])
      exact (Block.disjoint_iff (hh.positive f (by simp [hf])) (hpos x hx)).1 h9 p hp
  · show _ ↔ p < h.capacity
    rw [← hh.covers p]
    simp only [release, List.mem_append, List.mem_cons, or_and_right, exists_or, exists_eq_left, h8 p]
    rw [← or_assoc, or_comm (a := b.Has p)]

/-- **A block returned.** After `release` the heap holds everything but that block. -/
theorem Holds.release {h : Heap} {live : List Block} {b : Block} (hh : h.Holds live) (hb : b ∈ live) :
    (h.release b).Holds (live.erase b) := (hh.perm (List.perm_cons_erase hb)).release_cons

/-- A free block that has a byte of a free stretch has all of it. -/
private theorem Holds.stretch {h : Heap} {live : List Block} (hh : h.Holds live) {lo hi : Nat}
    (hlt : lo < hi) (hcap : hi ≤ h.capacity) (hlive : ∀ p, lo ≤ p → p < hi → ∀ x ∈ live, ¬ x.Has p) :
    ∃ f ∈ h.free, f.offset ≤ lo ∧ hi ≤ f.stop := by
  have hfree : ∀ p, lo ≤ p → p < hi → ∃ f ∈ h.free, f.Has p := fun p h1 h2 => by
    obtain ⟨x, hx, hp⟩ := (hh.covers p).2 (by omega)
    rcases List.mem_append.1 hx with hx | hx
    · exact ⟨x, hx, hp⟩
    · exact absurd hp (hlive p h1 h2 x hx)
  obtain ⟨f, hf, h1, h2⟩ := hfree lo (Nat.le_refl _) hlt
  refine ⟨f, hf, h1, Nat.le_of_not_lt fun h3 => ?_⟩
  -- The next byte would be in another free block, which would touch this one.
  obtain ⟨g, hg, h4, h5⟩ := hfree f.stop (Nat.le_of_lt h2) h3
  have := pairwise_total hh.apart f hf g hg
  unfold Block.Apart at this
  rcases this with rfl | h | h
  · omega
  · omega
  · unfold Block.stop at *; omega

/-- `alloc` refuses exactly when no free block has room for the size at a multiple of `align`. -/
theorem alloc_eq_none_iff {h : Heap} {size align : Nat} (hs : 0 < size) (ha : 0 < align) :
    h.alloc size align = none ↔
      ∀ f ∈ h.free, ∀ offset, align ∣ offset → f.offset ≤ offset → f.stop < offset + size := by
  have hcarve : ∀ f : Block, f.carve size align = none ↔
      ∀ offset, align ∣ offset → f.offset ≤ offset → f.stop < offset + size := fun f => by
    obtain ⟨h1, h2, h3⟩ := f.alignedOffset_spec ha
    simp only [Block.carve, hs, ha, true_and, ite_eq_right_iff, reduceCtorEq, imp_false, Nat.not_le]
    exact ⟨fun h m h4 h5 => Nat.lt_of_lt_of_le h (Nat.add_le_add_right (h3 m h4 h5) _),
      fun h => h _ h1 h2⟩
  have : ∀ fs, Block.takeFirst size align fs = none ↔ ∀ f ∈ fs, f.carve size align = none := by
    intro fs
    induction fs with
    | nil => simp [Block.takeFirst]
    | cons f fs ih =>
      unfold Block.takeFirst
      split
      · rename_i h; simp [h]
      · rename_i h; simp [h, ih]
  rw [Heap.alloc, Option.map_eq_none_iff, this]
  exact forall_congr' fun f => imp_congr_right fun _ => hcarve f

/-- **No refusal without need.** If `alloc` refuses, then every aligned place of that size in the heap
overlaps something live. -/
theorem Holds.alloc_complete {h : Heap} {live : List Block} {size align : Nat} (hh : h.Holds live)
    (hs : 0 < size) (ha : 0 < align) (hn : h.alloc size align = none) {offset : Nat}
    (hd : align ∣ offset) (hcap : offset + size ≤ h.capacity) :
    ∃ x ∈ live, ¬ Block.Disjoint ⟨offset, size⟩ x := by
  apply Classical.byContradiction
  intro hc
  have hc : ∀ x ∈ live, Block.Disjoint ⟨offset, size⟩ x := fun x hx =>
    Classical.byContradiction fun h => hc ⟨x, hx, h⟩
  obtain ⟨f, hf, h1, h2⟩ := hh.stretch (lo := offset) (hi := offset + size) (by omega) hcap
    fun p h1 h2 x hx =>
      (Block.disjoint_iff (a := ⟨offset, size⟩) hs (hh.positive x (by simp [hx]))).1 (hc x hx) p ⟨h1, h2⟩
  have := (alloc_eq_none_iff hs ha).1 hn f hf offset hd h1
  omega

/-- **Nothing is lost for good.** Once nothing is live, the heap is one free block again, whatever
was placed in it before and in whatever order it was given back. -/
theorem Holds.eq_empty {h : Heap} (hh : h.Holds []) : h = empty h.capacity := by
  obtain ⟨capacity, free⟩ := h
  have hin : ∀ f ∈ free, 0 < f.size ∧ f.stop ≤ capacity := fun f hf => by
    have h1 := hh.positive f (by simpa using hf)
    have h2 := (hh.covers (f.stop - 1)).1 ⟨f, by simpa using hf, by unfold Block.Has Block.stop; omega⟩
    exact ⟨h1, by simp only at h2; omega⟩
  simp only [empty, Heap.mk.injEq, true_and]
  unfold Block.between
  split
  · rename_i hpos
    obtain ⟨f, hf, h1, h2⟩ := hh.stretch hpos (Nat.le_refl _) (by simp)
    have h3 := hin f hf
    have hf' : f = ⟨0, capacity - 0⟩ := by
      obtain ⟨o, n⟩ := f
      simp only [Block.stop, Block.mk.injEq] at *
      omega
    subst hf'
    match free, hf, hh.apart with
    | [g], hf, _ => simp only [List.mem_singleton] at hf; rw [hf]
    | g :: g' :: fs, hf, ha =>
      -- A second free block would have no room next to one that has everything.
      have h4 := (List.pairwise_cons.1 ha).1 g' (by simp)
      have hwhole : ∀ x ∈ g :: g' :: fs, x = ⟨0, capacity - 0⟩ := fun x hx => by
        have h5 := hin x hx
        have h6 := pairwise_total ha _ hf x hx
        unfold Block.Apart Block.stop at h6; simp only at h6
        unfold Block.stop at h5
        rcases h6 with rfl | h6 | h6
        · rfl
        · omega
        · omega
      rw [hwhole g (by simp), hwhole g' (by simp)] at h4
      exact absurd h4 (Nat.not_lt_zero _)
  · rename_i hpos
    cases free with
    | nil => rfl
    | cons f fs =>
      have := hin f (by simp)
      unfold Block.stop at this; omega

theorem Holds.isEmpty_iff {h : Heap} {live : List Block} (hh : h.Holds live) :
    h.isEmpty = true ↔ live = [] := by
  constructor
  · intro he
    simp only [isEmpty, decide_eq_true_eq] at he
    cases live with
    | nil => rfl
    | cons b live =>
      exfalso
      have h1 := hh.positive b (by simp)
      have h2 := hh.stop_le (b := b) (by simp)
      have h3 := (List.pairwise_append.1 hh.disjoint).2.2 ⟨0, h.capacity - 0⟩
        (by rw [he, Block.mem_between]; unfold Block.stop at h2; exact ⟨by omega, rfl⟩) b (by simp)
      unfold Block.Disjoint Block.stop at *; simp only at h3; omega
  · rintro rfl
    have := hh.eq_empty
    simpa [isEmpty, empty] using congrArg Heap.free this

/-- An empty heap has room for whatever is not larger than it. -/
theorem alloc_empty {capacity size align : Nat} (hs : 0 < size) (ha : 0 < align) (hcap : size ≤ capacity) :
    ((empty capacity).alloc size align).isSome := by
  rw [Option.isSome_iff_ne_none]
  intro hn
  obtain ⟨_, h, _⟩ := (holds_empty capacity).alloc_complete hs ha hn (Nat.dvd_zero align)
    (by simpa [empty] using hcap)
  cases h

end Heap

/-! ## Many heaps -/

/-- Where a resource lives. -/
structure Placement where
  /-- The id of the heap. No other heap of the arena ever gets it. -/
  heap : Nat
  block : Block
  deriving Repr, DecidableEq, Inhabited

/-- The two have no memory in common. -/
def Placement.Disjoint (p q : Placement) : Prop := p.heap = q.heap → p.block.Disjoint q.block

theorem Placement.Disjoint.symm {p q : Placement} (h : p.Disjoint q) : q.Disjoint p :=
  fun he => (h he.symm).symm

/-- A native heap, and what is free in it. -/
structure NativeHeap (κ ρ : Type) where
  id : Nat
  /-- The kind of memory, and the class of resources that may be placed in it. Buffers and textures
  need keys of their own: in one heap, Vulkan wants them some distance apart. -/
  key : κ
  native : ρ
  space : Heap

/-- All native heaps, the oldest first. `ρ` is the type of the native objects. -/
structure Arena (κ ρ : Type) where
  heaps : List (NativeHeap κ ρ) := []
  nextId : Nat := 0

variable {κ ρ : Type}

/-- Take a block from the first heap that has the key and room. -/
def NativeHeap.allocFirst [DecidableEq κ] (key : κ) (size align : Nat) :
    List (NativeHeap κ ρ) → Option (ρ × Placement × List (NativeHeap κ ρ))
  | [] => none
  | e :: es =>
    match if e.key = key then e.space.alloc size align else none with
    | some (block, space) => some (e.native, ⟨e.id, block⟩, { e with space } :: es)
    | none => (allocFirst key size align es).map fun (native, p, es) => (native, p, e :: es)

/-- Give the block of `p` back, if `p` is in this heap. -/
def NativeHeap.release (p : Placement) (e : NativeHeap κ ρ) : NativeHeap κ ρ :=
  if e.id = p.heap then { e with space := e.space.release p.block } else e

/-- The two are the same native heap, though what is free in it may differ. -/
def NativeHeap.Same (e o : NativeHeap κ ρ) : Prop :=
  o.id = e.id ∧ o.key = e.key ∧ o.native = e.native ∧ o.space.capacity = e.space.capacity

theorem NativeHeap.Same.refl (e : NativeHeap κ ρ) : e.Same e := ⟨rfl, rfl, rfl, rfl⟩

theorem NativeHeap.Same.trans {e o x : NativeHeap κ ρ} (h : e.Same o) (g : o.Same x) : e.Same x :=
  ⟨g.1.trans h.1, g.2.1.trans h.2.1, g.2.2.1.trans h.2.2.1, g.2.2.2.trans h.2.2.2⟩

namespace Arena

/-- Find a place in the heaps with this key. The result has the native heap, too. `none` means that a
new heap is needed. The oldest heap with room is taken, so that the younger ones can become empty. -/
def alloc [DecidableEq κ] (a : Arena κ ρ) (key : κ) (size align : Nat) :
    Option (ρ × Placement × Arena κ ρ) :=
  (NativeHeap.allocFirst key size align a.heaps).map fun (native, p, heaps) =>
    (native, p, { a with heaps })

/-- Add a new native heap. Only offsets in it are aligned, so it has to start at an address with the
largest alignment that will be asked for. -/
def grow (a : Arena κ ρ) (key : κ) (native : ρ) (capacity : Nat) : Arena κ ρ :=
  { heaps := a.heaps ++ [⟨a.nextId, key, native, .empty capacity⟩], nextId := a.nextId + 1 }

/-- Free the block of `p`, and keep all heaps. -/
def put (a : Arena κ ρ) (p : Placement) : Arena κ ρ :=
  { a with heaps := a.heaps.map (NativeHeap.release p) }

/-- If the heap `id` is empty and another one with its key is empty as well, the smaller of the two. -/
def surplus [DecidableEq κ] (a : Arena κ ρ) (id : Nat) : Option (NativeHeap κ ρ) := do
  let e ← a.heaps.find? (·.id = id)
  guard e.space.isEmpty
  let other ← a.heaps.find? fun o => o.id ≠ id ∧ o.key = e.key ∧ o.space.isEmpty
  return if e.space.capacity ≤ other.space.capacity then e else other

/--
Give a place back. If the result has a native heap, it is no longer in the arena, and the caller has to
destroy it.

That happens when the heap of `p` has become empty and another one with its key is empty as well. One
spare stays, so a program that creates and destroys one resource again and again does not make a heap
each time. The larger of the two stays, because whatever fits in the other one fits in it.
-/
def release [DecidableEq κ] (a : Arena κ ρ) (p : Placement) : Option ρ × Arena κ ρ :=
  let a := a.put p
  match a.surplus p.heap with
  | some e => (some e.native, { a with heaps := a.heaps.filter (·.id ≠ e.id) })
  | none => (none, a)

/-- Give several places back. The result has all native heaps to destroy. -/
def releaseAll [DecidableEq κ] (a : Arena κ ρ) : List Placement → List ρ × Arena κ ρ
  | [] => ([], a)
  | p :: ps =>
    let (native, a) := a.release p
    let (natives, a) := a.releaseAll ps
    (native.toList ++ natives, a)

/-- All native heaps, to destroy them when the device closes. -/
def natives (a : Arena κ ρ) : List ρ := a.heaps.map (·.native)

/-- The blocks of the placements in one heap. -/
def blocksIn (id : Nat) (live : List (κ × Placement)) : List Block :=
  live.filterMap fun l => if l.2.heap = id then some l.2.block else none

/-- `live` has every place that was handed out and not given back, with the key it was asked for with.
Each heap holds exactly the ones that are placed in it. The order of `live` does not matter. -/
structure Holds (a : Arena κ ρ) (live : List (κ × Placement)) : Prop where
  ids : (a.heaps.map (·.id)).Nodup
  old : ∀ e ∈ a.heaps, e.id < a.nextId
  space : ∀ e ∈ a.heaps, e.space.Holds (blocksIn e.id live)
  placed : ∀ l ∈ live, ∃ e ∈ a.heaps, e.id = l.2.heap ∧ e.key = l.1

theorem mem_blocksIn {id : Nat} {live : List (κ × Placement)} {b : Block} :
    b ∈ blocksIn id live ↔ ∃ l ∈ live, l.2 = ⟨id, b⟩ := by
  simp only [blocksIn, List.mem_filterMap, Option.ite_none_right_eq_some, Option.some.injEq]
  refine exists_congr fun l => and_congr_right' ?_
  obtain ⟨_, _, _⟩ := l
  simp

private theorem blocksIn_cons_self (key : κ) (p : Placement) (live : List (κ × Placement)) :
    blocksIn p.heap ((key, p) :: live) = p.block :: blocksIn p.heap live := by
  simp [blocksIn]

private theorem blocksIn_cons_ne {id : Nat} (key : κ) {p : Placement} (h : p.heap ≠ id)
    (live : List (κ × Placement)) : blocksIn id ((key, p) :: live) = blocksIn id live := by
  simp [blocksIn, h]

theorem Holds.perm {a : Arena κ ρ} {live live' : List (κ × Placement)} (hh : a.Holds live)
    (hp : live.Perm live') : a.Holds live' where
  ids := hh.ids
  old := hh.old
  space e he := (hh.space e he).perm (hp.filterMap _)
  placed l hl := hh.placed l (hp.mem_iff.2 hl)

/-- An id belongs to one heap. -/
private theorem Holds.unique {a : Arena κ ρ} {live : List (κ × Placement)} (hh : a.Holds live)
    {e o : NativeHeap κ ρ} (he : e ∈ a.heaps) (ho : o ∈ a.heaps) (h : e.id = o.id) : e = o := by
  rcases pairwise_total (List.pairwise_map.1 hh.ids) e he o ho with h1 | h1 | h1
  · exact h1
  · exact absurd h h1
  · exact absurd h.symm h1

/-- **Live resources share no memory.** -/
theorem Holds.disjoint {a : Arena κ ρ} {live : List (κ × Placement)} (hh : a.Holds live) :
    live.Pairwise fun l m => l.2.Disjoint m.2 := by
  rw [List.pairwise_iff_forall_sublist]
  intro l m hs hid
  obtain ⟨e, he, h1, _⟩ := hh.placed l (hs.subset (by simp))
  have h2 := (hh.space e he).live_disjoint
  have h3 := hs.filterMap fun l => if l.2.heap = e.id then some l.2.block else none
  have h4 := h2.sublist h3
  simpa [h1, ← hid] using h4

/-- **Everything live is where it belongs:** inside a heap that is still there and has the right key. -/
theorem Holds.inside {a : Arena κ ρ} {live : List (κ × Placement)} (hh : a.Holds live)
    {l : κ × Placement} (hl : l ∈ live) :
    ∃ e ∈ a.heaps, e.id = l.2.heap ∧ e.key = l.1 ∧ 0 < l.2.block.size ∧
      l.2.block.stop ≤ e.space.capacity := by
  obtain ⟨e, he, h1, h2⟩ := hh.placed l hl
  have : l.2.block ∈ blocksIn e.id live := mem_blocksIn.2 ⟨l, hl, by rw [h1]⟩
  exact ⟨e, he, h1, h2, (hh.space e he).positive _ (by simp [this]), (hh.space e he).stop_le this⟩

theorem holds_empty : ({} : Arena κ ρ).Holds [] := ⟨by simp, by simp, by simp, by simp⟩

theorem Holds.grow {a : Arena κ ρ} {live : List (κ × Placement)} (hh : a.Holds live) (key : κ)
    (native : ρ) (capacity : Nat) : (a.grow key native capacity).Holds live where
  ids := by
    simp only [Arena.grow, List.map_append, List.map_cons, List.map_nil, List.nodup_append, hh.ids]
    simp only [List.mem_map, List.mem_singleton]
    refine ⟨trivial, by simp, ?_⟩
    rintro _ ⟨e, he, rfl⟩ _ rfl
    exact Nat.ne_of_lt (hh.old e he)
  old e he := by
    rcases List.mem_append.1 he with he | he
    · exact Nat.lt_succ_of_lt (hh.old e he)
    · rw [List.mem_singleton.1 he]; exact Nat.lt_succ_self _
  space e he := by
    rcases List.mem_append.1 he with he | he
    · exact hh.space e he
    · -- Nothing live has an id that was not given out yet.
      rw [List.mem_singleton.1 he]
      have : blocksIn a.nextId live = [] := List.eq_nil_iff_forall_not_mem.2 fun b hb => by
        obtain ⟨l, hl, h1⟩ := mem_blocksIn.1 hb
        obtain ⟨o, ho, h2, _⟩ := hh.placed l hl
        have := hh.old o ho
        rw [h2, h1] at this
        exact Nat.lt_irrefl _ this
      simp only [this]
      exact Heap.holds_empty capacity
  placed l hl := by
    obtain ⟨e, he, h⟩ := hh.placed l hl
    exact ⟨e, List.mem_append_left _ he, h⟩

private theorem allocFirst_spec [DecidableEq κ] {key : κ} {size align : Nat} {native : ρ} {p : Placement} :
    ∀ {es es' : List (NativeHeap κ ρ)},
      NativeHeap.allocFirst key size align es = some (native, p, es') →
      ∃ l e r space, es = l ++ e :: r ∧ es' = l ++ { e with space } :: r ∧ e.key = key ∧
        e.space.alloc size align = some (p.block, space) ∧ e.id = p.heap ∧ e.native = native
  | [], _, h => by cases h
  | e :: es, es', h => by
    unfold NativeHeap.allocFirst at h
    split at h
    · rename_i block space hs
      cases h
      split at hs
      · rename_i hk; exact ⟨[], e, es, space, rfl, rfl, hk, hs, rfl, rfl⟩
      · cases hs
    · simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
      obtain ⟨⟨_, _, es''⟩, h1, rfl, rfl, rfl⟩ := h
      obtain ⟨l, o, r, space, rfl, rfl, h2⟩ := allocFirst_spec h1
      exact ⟨e :: l, o, r, space, rfl, rfl, h2⟩

theorem alloc_nextId [DecidableEq κ] {a a' : Arena κ ρ} {key : κ} {size align : Nat} {native : ρ}
    {p : Placement} (h : a.alloc key size align = some (native, p, a')) : a'.nextId = a.nextId := by
  simp only [alloc, Option.map_eq_some_iff, Prod.mk.injEq] at h
  obtain ⟨_, _, _, _, rfl⟩ := h
  rfl

private theorem alloc_isSome [DecidableEq κ] {a : Arena κ ρ} {key : κ} {size align : Nat}
    {e : NativeHeap κ ρ} (he : e ∈ a.heaps) (hk : e.key = key)
    (hs : (e.space.alloc size align).isSome) : (a.alloc key size align).isSome := by
  have : ∀ es : List (NativeHeap κ ρ), e ∈ es → (NativeHeap.allocFirst key size align es).isSome := by
    intro es
    induction es with
    | nil => simp
    | cons o es ih =>
      intro he
      unfold NativeHeap.allocFirst
      split
      · rfl
      · rename_i hn
        rcases List.mem_cons.1 he with rfl | he
        · rw [ite_eq_left hk] at hn
          simp [hn] at hs
        · simpa using ih he
  simpa [Arena.alloc] using this _ he

/-- **The place that was asked for.** `alloc` finds a block of the right size and alignment, in a heap
with the right key, and tells its native object. Everything live before stays where it is. -/
theorem Holds.alloc [DecidableEq κ] {a a' : Arena κ ρ} {live : List (κ × Placement)} {key : κ}
    {size align : Nat} {native : ρ} {p : Placement} (hh : a.Holds live)
    (ha : a.alloc key size align = some (native, p, a')) :
    p.block.size = size ∧ align ∣ p.block.offset ∧
      (∃ e ∈ a.heaps, e.id = p.heap ∧ e.key = key ∧ e.native = native) ∧
      a'.Holds ((key, p) :: live) := by
  simp only [Arena.alloc, Option.map_eq_some_iff, Prod.mk.injEq] at ha
  obtain ⟨⟨_, _, es'⟩, h1, rfl, rfl, rfl⟩ := ha
  obtain ⟨l, e, r, space, h2, rfl, h3, h4, h5, h6⟩ := allocFirst_spec h1
  have he : e ∈ a.heaps := by simp [h2]
  obtain ⟨h7, h8, h9⟩ := (hh.space e he).alloc h4
  refine ⟨h7, h8, ⟨e, he, h5, h3, h6⟩, ⟨?_, ?_, ?_, ?_⟩⟩
  · have := hh.ids
    rw [h2] at this
    simpa using this
  · intro o ho
    simp only [List.mem_append, List.mem_cons] at ho
    rcases ho with ho | rfl | ho
    · exact hh.old o (by simp [h2, ho])
    · exact hh.old e he
    · exact hh.old o (by simp [h2, ho])
  · have hids := hh.ids
    simp only [h2, List.map_append, List.map_cons, List.nodup_append, List.nodup_cons, List.mem_map,
      List.mem_cons] at hids
    have hother : ∀ o, o ∈ l ∨ o ∈ r → o.space.Holds (blocksIn o.id ((key, _) :: live)) := fun o ho => by
      rw [blocksIn_cons_ne key]
      · exact hh.space o (by simp only [h2, List.mem_append, List.mem_cons]; exact ho.imp id .inr)
      · rw [← h5]
        rcases ho with ho | ho
        · exact fun h => hids.2.2 o.id ⟨o, ho, rfl⟩ e.id (.inl rfl) h.symm
        · exact fun h => hids.2.1.1 ⟨o, ho, h.symm⟩
    intro o ho
    simp only [List.mem_append, List.mem_cons] at ho
    rcases ho with ho | rfl | ho
    · exact hother o (.inl ho)
    · simp only [h5, blocksIn_cons_self] at h9 ⊢
      exact h9
    · exact hother o (.inr ho)
  · intro m hm
    rcases List.mem_cons.1 hm with rfl | hm
    · exact ⟨{ e with space }, by simp, h5, h3⟩
    · obtain ⟨o, ho, h10⟩ := hh.placed m hm
      simp only [h2, List.mem_append, List.mem_cons] at ho
      rcases ho with ho | rfl | ho
      · exact ⟨o, by simp [ho], h10⟩
      · exact ⟨{ o with space }, by simp, h10⟩
      · exact ⟨o, by simp [ho], h10⟩

/-- A new place shares no memory with anything live. -/
theorem Holds.alloc_fresh [DecidableEq κ] {a a' : Arena κ ρ} {live : List (κ × Placement)} {key : κ}
    {size align : Nat} {native : ρ} {p : Placement} (hh : a.Holds live)
    (ha : a.alloc key size align = some (native, p, a')) : ∀ l ∈ live, p.Disjoint l.2 :=
  (List.pairwise_cons.1 (hh.alloc ha).2.2.2.disjoint).1

/-- **No heap without need.** If `alloc` refuses, then in every heap with that key, every aligned place
of that size overlaps something live. -/
theorem Holds.alloc_complete [DecidableEq κ] {a : Arena κ ρ} {live : List (κ × Placement)} {key : κ}
    {size align : Nat} (hh : a.Holds live) (hs : 0 < size) (ha : 0 < align)
    (hn : a.alloc key size align = none) {e : NativeHeap κ ρ} (he : e ∈ a.heaps) (hk : e.key = key)
    {offset : Nat} (hd : align ∣ offset) (hcap : offset + size ≤ e.space.capacity) :
    ∃ l ∈ live, ¬ Placement.Disjoint ⟨e.id, ⟨offset, size⟩⟩ l.2 := by
  have h1 : e.space.alloc size align = none := by
    cases h : e.space.alloc size align with
    | none => rfl
    | some r => simpa [hn] using alloc_isSome (size := size) (align := align) he hk (by simp [h])
  obtain ⟨b, h2, h3⟩ := (hh.space e he).alloc_complete hs ha h1 hd hcap
  obtain ⟨l, h4, h5⟩ := mem_blocksIn.1 h2
  exact ⟨l, h4, fun h => h3 (by rw [h5] at h; exact h rfl)⟩

/-- A big enough new heap has room for what did not fit before. -/
theorem alloc_grow [DecidableEq κ] (a : Arena κ ρ) (key : κ) (native : ρ) {size align capacity : Nat}
    (hs : 0 < size) (ha : 0 < align) (hcap : size ≤ capacity) :
    ((a.grow key native capacity).alloc key size align).isSome := by
  refine alloc_isSome (e := ⟨a.nextId, key, native, .empty capacity⟩) (by simp [Arena.grow]) rfl ?_
  exact Heap.alloc_empty hs ha hcap

private theorem release_id (p : Placement) (e : NativeHeap κ ρ) : (e.release p).id = e.id := by
  unfold NativeHeap.release; split <;> rfl

private theorem release_key (p : Placement) (e : NativeHeap κ ρ) : (e.release p).key = e.key := by
  unfold NativeHeap.release; split <;> rfl

private theorem release_native (p : Placement) (e : NativeHeap κ ρ) :
    (e.release p).native = e.native := by
  unfold NativeHeap.release; split <;> rfl

private theorem release_capacity (p : Placement) (e : NativeHeap κ ρ) :
    (e.release p).space.capacity = e.space.capacity := by
  unfold NativeHeap.release; split <;> rfl

private theorem Holds.put {a : Arena κ ρ} {live : List (κ × Placement)} {key : κ} {p : Placement}
    (hh : a.Holds ((key, p) :: live)) : (a.put p).Holds live where
  ids := by simpa [Arena.put, Function.comp_def, release_id] using hh.ids
  old e he := by
    obtain ⟨o, ho, rfl⟩ := List.mem_map.1 he
    rw [release_id]; exact hh.old o ho
  space e he := by
    obtain ⟨o, ho, rfl⟩ := List.mem_map.1 he
    have := hh.space o ho
    unfold NativeHeap.release
    split
    · rename_i h
      rw [h, blocksIn_cons_self] at this
      simp only [h]
      exact this.release_cons
    · rename_i h
      rwa [blocksIn_cons_ne key fun h1 => h h1.symm] at this
  placed l hl := by
    obtain ⟨e, he, h1, h2⟩ := hh.placed l (by simp [hl])
    exact ⟨e.release p, List.mem_map_of_mem he, by rw [release_id, h1], by rw [release_key, h2]⟩

/-- Take an empty heap away. -/
private theorem Holds.drop {a : Arena κ ρ} {live : List (κ × Placement)} (hh : a.Holds live)
    {e : NativeHeap κ ρ} (hlive : ∀ l ∈ live, l.2.heap ≠ e.id) :
    Holds { a with heaps := a.heaps.filter (·.id ≠ e.id) } live where
  ids := hh.ids.sublist (List.filter_sublist.map _)
  old o ho := hh.old o (List.mem_filter.1 ho).1
  space o ho := hh.space o (List.mem_filter.1 ho).1
  placed l hl := by
    obtain ⟨o, ho, h1, h2⟩ := hh.placed l hl
    exact ⟨o, List.mem_filter.2 ⟨ho, by simpa [h1] using hlive l hl⟩, h1, h2⟩

/-- Whether a heap is empty is known from its free blocks. -/
private theorem Holds.isEmpty_iff {a : Arena κ ρ} {live : List (κ × Placement)} (hh : a.Holds live)
    {e : NativeHeap κ ρ} (he : e ∈ a.heaps) :
    e.space.isEmpty = true ↔ ∀ l ∈ live, l.2.heap ≠ e.id := by
  rw [(hh.space e he).isEmpty_iff, List.eq_nil_iff_forall_not_mem]
  constructor
  · intro h l hl h1
    exact h l.2.block (mem_blocksIn.2 ⟨l, hl, by rw [← h1]⟩)
  · intro h b hb
    obtain ⟨l, hl, h1⟩ := mem_blocksIn.1 hb
    exact h l hl (by rw [h1])

private theorem surplus_spec [DecidableEq κ] {a : Arena κ ρ} {id : Nat} {e : NativeHeap κ ρ}
    (h : a.surplus id = some e) :
    e ∈ a.heaps ∧ e.space.isEmpty = true ∧ ∃ o ∈ a.heaps, o.id ≠ e.id ∧ o.key = e.key ∧
      o.space.isEmpty = true ∧ e.space.capacity ≤ o.space.capacity ∧ (e.id = id ∨ o.id = id) := by
  simp only [surplus, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at h
  obtain ⟨x, h1, _, h2, o, h3, h4⟩ := h
  have h2 : x.space.isEmpty = true := by
    unfold guard at h2; split at h2
    · assumption
    · cases h2
  have h5 := List.mem_of_find?_eq_some h1
  have h6 := List.mem_of_find?_eq_some h3
  have h7 := List.find?_some h1
  have h8 := List.find?_some h3
  simp only [decide_eq_true_eq] at h7 h8
  obtain ⟨h8, h9, h10⟩ := h8
  split at h4 <;> subst h4
  · rename_i hc
    exact ⟨h5, h2, o, h6, by rwa [h7], h9, h10, hc, .inl h7⟩
  · rename_i hc
    exact ⟨h6, h10, x, h5, by rw [h7]; exact h8.symm, h9.symm, h2, by omega, .inr h7⟩

theorem Holds.release_cons [DecidableEq κ] {a : Arena κ ρ} {live : List (κ × Placement)} {key : κ}
    {p : Placement} (hh : a.Holds ((key, p) :: live)) : (a.release p).2.Holds live := by
  unfold Arena.release
  dsimp only
  split
  · rename_i e he
    obtain ⟨h1, h2, _⟩ := surplus_spec he
    exact hh.put.drop ((hh.put.isEmpty_iff h1).1 h2)
  · exact hh.put

/-- **A place returned.** After `release` the arena holds everything but that place. -/
theorem Holds.release [DecidableEq κ] {a : Arena κ ρ} {live : List (κ × Placement)} {key : κ}
    {p : Placement} (hh : a.Holds live) (hl : (key, p) ∈ live) :
    (a.release p).2.Holds (live.erase (key, p)) := (hh.perm (List.perm_cons_erase hl)).release_cons

/-- **Only unused heaps are destroyed.** If `release` gives back a native heap, nothing lives in it
any more, and another empty heap with its key stays. -/
theorem Holds.release_unused [DecidableEq κ] {a : Arena κ ρ} {live : List (κ × Placement)} {key : κ}
    {p : Placement} {native : ρ} (hh : a.Holds live) (hl : (key, p) ∈ live)
    (hr : (a.release p).1 = some native) :
    ∃ e ∈ a.heaps, e.native = native ∧ (∀ l ∈ live.erase (key, p), l.2.heap ≠ e.id) ∧
      (∀ o ∈ (a.release p).2.heaps, o.id ≠ e.id) ∧
      ∃ o ∈ (a.release p).2.heaps, o.key = e.key ∧ o.space.isEmpty = true := by
  have hp := (hh.perm (List.perm_cons_erase hl)).put
  unfold Arena.release at hr ⊢
  dsimp only at hr ⊢
  split at hr
  · rename_i e he
    cases hr
    obtain ⟨h1, h2, o, h3, h4, h5, h6, _⟩ := surplus_spec he
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 h1
    refine ⟨x, hx, (release_native p x).symm, ?_, ?_, o, List.mem_filter.2 ⟨h3, by simpa using h4⟩, ?_, h6⟩
    · have := (hp.isEmpty_iff h1).1 h2
      rwa [release_id] at this
    · intro y hy
      have := (List.mem_filter.1 hy).2
      rwa [release_id, decide_eq_true_eq] at this
    · rw [h5, release_key]
  · cases hr

/-- **One spare is enough.** Right after a resource is given back, there is room for one like it
without a new native heap. -/
theorem Holds.alloc_release [DecidableEq κ] {a : Arena κ ρ} {live : List (κ × Placement)} {key : κ}
    {p : Placement} (hh : a.Holds live) (hl : (key, p) ∈ live) {align : Nat} (ha : 0 < align)
    (hd : align ∣ p.block.offset) :
    ((a.release p).2.alloc key p.block.size align).isSome := by
  have hc := hh.perm (List.perm_cons_erase hl)
  have hp := hc.put
  obtain ⟨e, he, h1, h2, h3, h4⟩ := hh.inside hl
  have he' : e.release p ∈ (a.put p).heaps := List.mem_map_of_mem he
  rw [← release_id p] at h1
  rw [← release_key p] at h2
  rw [← release_capacity p] at h4
  generalize e.release p = e at he' h1 h2 h4
  have hsize : p.block.size ≤ e.space.capacity := Nat.le_trans (Nat.le_add_left _ _) h4
  unfold Arena.release
  dsimp only
  split
  · -- The heap that stays is empty, and not smaller than the one of `p`.
    rename_i x hx
    obtain ⟨h5, h6, o, h7, h8, h9, h10, h11, h12⟩ := surplus_spec hx
    have h13 : o.key = key ∧ p.block.size ≤ o.space.capacity := by
      rcases h12 with h12 | h12
      · obtain rfl := hp.unique h5 he' (h12.trans h1.symm)
        exact ⟨h9.trans h2, Nat.le_trans hsize h11⟩
      · obtain rfl := hp.unique h7 he' (h12.trans h1.symm)
        exact ⟨h2, hsize⟩
    refine alloc_isSome (e := o) (List.mem_filter.2 ⟨h7, by simpa using h8⟩) h13.1 ?_
    have h14 := hp.space o h7
    rw [h14.isEmpty_iff.1 h10] at h14
    rw [h14.eq_empty]
    exact Heap.alloc_empty h3 ha h13.2
  · -- The block itself is free now.
    refine alloc_isSome he' h2 ?_
    rw [Option.isSome_iff_ne_none]
    intro hn
    obtain ⟨b, h5, h6⟩ := (hp.space e he').alloc_complete h3 ha hn hd h4
    obtain ⟨l, h7, h8⟩ := mem_blocksIn.1 h5
    refine h6 ?_
    have := (List.pairwise_cons.1 hc.disjoint).1 l h7
    rw [h8] at this
    exact this h1.symm

theorem natives_alloc [DecidableEq κ] {a a' : Arena κ ρ} {key : κ} {size align : Nat} {native : ρ}
    {p : Placement} (h : a.alloc key size align = some (native, p, a')) : a'.natives = a.natives := by
  simp only [alloc, Option.map_eq_some_iff, Prod.mk.injEq] at h
  obtain ⟨⟨_, _, es'⟩, h1, _, _, rfl⟩ := h
  obtain ⟨l, e, r, space, h2, rfl, _⟩ := allocFirst_spec h1
  simp [natives, h2]

theorem natives_grow (a : Arena κ ρ) (key : κ) (native : ρ) (capacity : Nat) :
    (a.grow key native capacity).natives = a.natives ++ [native] := by simp [natives, grow]

private theorem remove_perm {e : NativeHeap κ ρ} : ∀ {es : List (NativeHeap κ ρ)},
    (es.map (·.id)).Nodup → e ∈ es → (e :: es.filter (·.id ≠ e.id)).Perm es
  | x :: es, hn, he => by
    obtain ⟨h1, h2⟩ := List.nodup_cons.1 hn
    have h3 : ∀ o ∈ es, o.id ≠ x.id := fun o ho h => h1 (List.mem_map.2 ⟨o, ho, h⟩)
    rcases List.mem_cons.1 he with rfl | he
    · have : es.filter (·.id ≠ e.id) = es := List.filter_eq_self.2 fun o ho => by simpa using h3 o ho
      rw [List.filter_cons_of_neg (by simp), this]
    · rw [List.filter_cons_of_pos (by simpa using (h3 e he).symm)]
      exact (List.Perm.swap ..).trans ((remove_perm h2 he).cons x)

/-- **No native heap gets lost.** Each is given back once, or still there. -/
theorem Holds.natives_release [DecidableEq κ] {a : Arena κ ρ} {live : List (κ × Placement)}
    (hh : a.Holds live) (p : Placement) :
    ((a.release p).1.toList ++ (a.release p).2.natives).Perm a.natives := by
  have hput : (a.put p).natives = a.natives := by
    simp [natives, Arena.put, Function.comp_def, release_native]
  have hids : ((a.put p).heaps.map (·.id)).Nodup := by
    simpa [Arena.put, Function.comp_def, release_id] using hh.ids
  unfold Arena.release
  dsimp only
  split
  · rename_i e he
    rw [← hput]
    exact (remove_perm hids (surplus_spec he).1).map (·.native)
  · simp [hput]

/-- After `releaseAll` the arena holds everything but those places. -/
theorem Holds.releaseAll [DecidableEq κ] {live : List (κ × Placement)} : ∀ {done : List (κ × Placement)}
    {a : Arena κ ρ}, a.Holds (done ++ live) → (a.releaseAll (done.map (·.2))).2.Holds live
  | [], _, hh => hh
  | (_, _) :: done, _, hh => Holds.releaseAll (done := done) (Holds.release_cons hh)

/-- With several places, too, each native heap is given back once, or still there. -/
theorem Holds.natives_releaseAll [DecidableEq κ] {live : List (κ × Placement)} :
    ∀ {done : List (κ × Placement)} {a : Arena κ ρ}, a.Holds (done ++ live) →
      ((a.releaseAll (done.map (·.2))).1 ++ (a.releaseAll (done.map (·.2))).2.natives).Perm a.natives
  | [], _, _ => .refl _
  | (_, p) :: done, a, hh => by
    have h1 := hh.natives_release p
    have h2 := Holds.natives_releaseAll (live := live) (done := done) hh.release_cons
    simp only [Arena.releaseAll, List.map_cons, List.append_assoc]
    exact (h2.append_left _).trans h1

/-! ### Ids are never used again -/

theorem nextId_release [DecidableEq κ] (a : Arena κ ρ) (p : Placement) :
    (a.release p).2.nextId = a.nextId := by
  unfold Arena.release; dsimp only; split <;> rfl

private theorem same_release [DecidableEq κ] {a : Arena κ ρ} {p : Placement} {e : NativeHeap κ ρ}
    (he : e ∈ (a.release p).2.heaps) : ∃ o ∈ a.heaps, o.Same e := by
  have : e ∈ (a.put p).heaps := by
    unfold Arena.release at he
    dsimp only at he
    split at he
    · exact (List.mem_filter.1 he).1
    · exact he
  obtain ⟨o, ho, rfl⟩ := List.mem_map.1 this
  exact ⟨o, ho, release_id p o, release_key p o, release_native p o, release_capacity p o⟩

private theorem same_alloc [DecidableEq κ] {a a' : Arena κ ρ} {key : κ} {size align : Nat} {native : ρ}
    {p : Placement} (h : a.alloc key size align = some (native, p, a')) {e : NativeHeap κ ρ}
    (he : e ∈ a'.heaps) : ∃ o ∈ a.heaps, o.Same e := by
  simp only [alloc, Option.map_eq_some_iff, Prod.mk.injEq] at h
  obtain ⟨⟨_, _, es'⟩, h1, _, _, rfl⟩ := h
  obtain ⟨l, x, r, space, h2, rfl, _, h3, _⟩ := allocFirst_spec h1
  simp only [List.mem_append, List.mem_cons] at he
  rcases he with he | rfl | he
  · exact ⟨e, by simp [h2, he], .refl e⟩
  · exact ⟨x, by simp [h2], rfl, rfl, rfl, Heap.alloc_capacity h3⟩
  · exact ⟨e, by simp [h2, he], .refl e⟩

inductive Op (κ ρ : Type) where
  | alloc (key : κ) (size align : Nat)
  | grow (key : κ) (native : ρ) (capacity : Nat)
  | release (p : Placement)

def run [DecidableEq κ] (a : Arena κ ρ) : List (Op κ ρ) → Arena κ ρ
  | [] => a
  | .alloc key size align :: ops =>
    match a.alloc key size align with
    | some (_, _, a) => a.run ops
    | none => a.run ops
  | .grow key native capacity :: ops => (a.grow key native capacity).run ops
  | .release p :: ops => (a.release p).2.run ops

/-- **An id names one heap for good.** Whatever the arena goes through, a heap whose id was already
given out before is a heap that was there before, with the same native object, key and capacity. -/
theorem run_same [DecidableEq κ] : ∀ (ops : List (Op κ ρ)) {a : Arena κ ρ} {e : NativeHeap κ ρ},
    e ∈ (a.run ops).heaps → e.id < a.nextId → ∃ o ∈ a.heaps, o.Same e
  | [], _, e, he, _ => ⟨e, he, .refl e⟩
  | .alloc key size align :: ops, a, e, he, hid => by
    unfold run at he
    split at he
    · rename_i a' ha
      obtain ⟨o, ho, h1⟩ := run_same ops he (by rwa [alloc_nextId ha])
      obtain ⟨x, hx, h2⟩ := same_alloc ha ho
      exact ⟨x, hx, h2.trans h1⟩
    · exact run_same ops he hid
  | .grow key native capacity :: ops, a, e, he, hid => by
    obtain ⟨o, ho, h1⟩ := run_same ops he (Nat.lt_succ_of_lt hid)
    rcases List.mem_append.1 ho with ho | ho
    · exact ⟨o, ho, h1⟩
    · rw [List.mem_singleton.1 ho] at h1
      exact absurd h1.1 (Nat.ne_of_lt hid)
  | .release p :: ops, a, e, he, hid => by
    obtain ⟨o, ho, h1⟩ := run_same ops he (by rwa [nextId_release])
    obtain ⟨x, hx, h2⟩ := same_release ho
    exact ⟨x, hx, h2.trans h1⟩

/-- **An id is never used again.** Once a heap is gone, no other gets its id, whatever the arena goes
through afterwards. So an old placement can never be taken for one in a newer heap. -/
theorem run_ids [DecidableEq κ] {a : Arena κ ρ} {id : Nat} (hid : id < a.nextId)
    (gone : ∀ e ∈ a.heaps, e.id ≠ id) (ops : List (Op κ ρ)) : ∀ e ∈ (a.run ops).heaps, e.id ≠ id := by
  rintro e he rfl
  obtain ⟨o, ho, h⟩ := run_same ops he hid
  exact gone o ho h.1.symm

/-! ## The size of a heap -/

/-- A resource with more bytes than this gets memory of its own. -/
def largest : Nat := 32 * 1024 * 1024

/-- How large to make the next heap with this key, if it must have room for `size` bytes. The first one is
small, because many programs need little, and the next ones are larger, up to 64 MiB. -/
def nextCapacity [DecidableEq κ] (a : Arena κ ρ) (key : κ) (size : Nat) : Nat :=
  max size (4 * 1024 * 1024 * 2 ^ min 4 (a.heaps.countP (·.key = key)))

theorem le_nextCapacity [DecidableEq κ] (a : Arena κ ρ) (key : κ) (size : Nat) :
    size ≤ a.nextCapacity key size := Nat.le_max_left ..

/-- `alloc`, after adding `native` with room for `size` bytes. This always finds a place. -/
def allocIn [DecidableEq κ] (a : Arena κ ρ) (native : ρ) (key : κ) (size align : Nat) (hs : 0 < size)
    (ha : 0 < align) : ρ × Placement × Arena κ ρ :=
  ((a.grow key native (a.nextCapacity key size)).alloc key size align).get
    (a.alloc_grow key native hs ha (a.le_nextCapacity key size))

end Arena
end LRHI
