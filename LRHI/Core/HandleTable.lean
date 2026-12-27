module


/-!
# Generational handles

A handle is a slot index and a generation. Freeing a slot raises its generation, so old
handles stop resolving. Generations are `Nat`, so they never wrap around.
-/

@[expose] public section

namespace LRHI

/-- `τ` is a phantom tag that keeps buffer handles apart from texture handles. -/
structure Handle (τ : Type) where
  index : Nat
  gen : Nat
  deriving Repr, DecidableEq, Hashable

/-- By index, then by generation. -/
instance {τ : Type} : Ord (Handle τ) := ⟨compareLex (compareOn (·.index)) (compareOn (·.gen))⟩

instance {τ : Type} : Std.TransOrd (Handle τ) := inferInstanceAs (Std.TransCmp (compareLex _ _))

instance {τ : Type} : Std.LawfulEqOrd (Handle τ) where
  eq_of_compare {a b} h := by
    have h : compareLex (compareOn (·.index)) (compareOn (·.gen)) a b = .eq := h
    simp only [compareLex_eq_eq, compareOn, Std.compare_eq_iff_eq] at h
    cases a; cases b; simp_all

structure Slot (β : Type) where
  gen : Nat
  value : Option β

structure HandleTable (τ β : Type) where
  slots : Array (Slot β) := #[]
  free : List Nat := []

namespace HandleTable

variable {τ β : Type}

def get? (t : HandleTable τ β) (h : Handle τ) : Option β :=
  match t.slots[h.index]? with
  | some s => if s.gen = h.gen then s.value else none
  | none => none

private def push (t : HandleTable τ β) (v : β) : HandleTable τ β × Handle τ :=
  ({ t with slots := t.slots.push ⟨0, some v⟩ }, ⟨t.slots.size, 0⟩)

/-- Store a value, reusing a free slot when there is one. -/
@[no_expose] def insert (t : HandleTable τ β) (v : β) : HandleTable τ β × Handle τ :=
  match t.free with
  | [] => t.push v
  | i :: rest =>
    match t.slots[i]? with
    | some ⟨gen, none⟩ =>
      ({ t with slots := t.slots.setIfInBounds i ⟨gen, some v⟩, free := rest }, ⟨i, gen⟩)
    | _ => t.push v

/-- Change the contents of a live slot while keeping its identity. -/
def modify (t : HandleTable τ β) (h : Handle τ) (f : β → β) : HandleTable τ β :=
  match t.get? h with
  | some value => { t with slots := t.slots.setIfInBounds h.index ⟨h.gen, some (f value)⟩ }
  | none => t

/-- Remove the value of a live handle. Does nothing to a stale one. -/
def erase (t : HandleTable τ β) (h : Handle τ) : HandleTable τ β :=
  match t.get? h with
  | some _ =>
    { t with
      slots := t.slots.setIfInBounds h.index ⟨h.gen + 1, none⟩
      free := h.index :: t.free }
  | none => t

/-- A new handle resolves to the value just stored. -/
theorem get?_insert_self (t : HandleTable τ β) (v : β) :
    (t.insert v).1.get? (t.insert v).2 = some v := by
  unfold insert
  split
  · simp [push, get?]
  · split
    · rename_i i _ _ _ _ hs
      have hi : i < t.slots.size := (Array.getElem?_eq_some_iff.1 hs).1
      simp [get?, hi]
    · simp [push, get?]

/-- Storing a value disturbs no live handle. -/
theorem get?_insert_of_live (t : HandleTable τ β) (v : β) (h : Handle τ) (w : β)
    (hw : t.get? h = some w) : (t.insert v).1.get? h = some w := by
  have hpush : (t.push v).1.get? h = some w := by
    unfold get? at hw ⊢
    split at hw
    · rename_i s hs
      have hi : h.index < t.slots.size := (Array.getElem?_eq_some_iff.1 hs).1
      have : (t.slots.push ⟨0, some v⟩)[h.index]? = some s := by
        rw [Array.getElem?_push_lt hi]; simpa [hi] using hs
      simp only [push, this]; exact hw
    · cases hw
  unfold insert
  split
  · exact hpush
  · split
    · rename_i i _ _ _ gen hs
      unfold get? at hw ⊢
      by_cases hi : i = h.index
      · subst hi
        rw [hs] at hw
        simp at hw
      · simpa [Array.getElem?_setIfInBounds, hi] using hw
    · exact hpush

/-- The slot has moved past this handle's generation. -/
def Retired (t : HandleTable τ β) (h : Handle τ) : Prop :=
  ∃ s, t.slots[h.index]? = some s ∧ h.gen < s.gen

theorem Retired.get?_eq_none {t : HandleTable τ β} {h : Handle τ} (hr : t.Retired h) :
    t.get? h = none := by
  obtain ⟨s, hs, hg⟩ := hr
  unfold get?
  rw [hs]; exact ite_eq_right (Nat.ne_of_gt hg)

theorem retired_erase {t : HandleTable τ β} {h : Handle τ} {v : β} (hv : t.get? h = some v) :
    (t.erase h).Retired h := by
  have hi : h.index < t.slots.size := by
    unfold get? at hv
    split at hv
    · rename_i hs; exact (Array.getElem?_eq_some_iff.1 hs).1
    · cases hv
  exact ⟨⟨h.gen + 1, none⟩, by simp [erase, hv, hi], Nat.lt_succ_self _⟩

theorem Retired.insert {t : HandleTable τ β} {h : Handle τ} (hr : t.Retired h) (v : β) :
    (t.insert v).1.Retired h := by
  obtain ⟨s, hs, hg⟩ := hr
  have hi : h.index < t.slots.size := (Array.getElem?_eq_some_iff.1 hs).1
  have hpush : (t.push v).1.Retired h :=
    ⟨s, by simp only [push]; rw [Array.getElem?_push_lt hi]; simpa [hi] using hs, hg⟩
  unfold HandleTable.insert
  split
  · exact hpush
  · split
    · rename_i i _ _ _ gen hs'
      by_cases he : i = h.index
      · subst he
        rw [hs] at hs'
        cases hs'
        exact ⟨⟨gen, some v⟩, by simp [hi], hg⟩
      · exact ⟨s, by simpa [Array.getElem?_setIfInBounds, he] using hs, hg⟩
    · exact hpush

theorem Retired.erase {t : HandleTable τ β} {h : Handle τ} (hr : t.Retired h) (g : Handle τ) :
    (t.erase g).Retired h := by
  unfold HandleTable.erase
  split
  · rename_i hg
    by_cases he : g.index = h.index
    · obtain ⟨s, hs, hlt⟩ := hr
      have hi : h.index < t.slots.size := (Array.getElem?_eq_some_iff.1 hs).1
      have hgen : s.gen = g.gen := by
        unfold get? at hg
        rw [he, hs] at hg
        dsimp only at hg
        split at hg
        · assumption
        · cases hg
      exact ⟨⟨g.gen + 1, none⟩, by simp [he, hi], by simp only; omega⟩
    · obtain ⟨s, hs, hlt⟩ := hr
      exact ⟨s, by simpa [Array.getElem?_setIfInBounds, he] using hs, hlt⟩
  · exact hr

/-! ## What each operation changes -/

/-- A handle is live when its slot holds a value of its generation. -/
theorem get?_eq_some_iff {t : HandleTable τ β} {h : Handle τ} {v : β} :
    t.get? h = some v ↔ t.slots[h.index]? = some ⟨h.gen, some v⟩ := by
  unfold get?
  split
  · rename_i s hs
    obtain ⟨gen, value⟩ := s
    rw [hs]
    by_cases hg : gen = h.gen <;> simp [hg]
  · rename_i hs
    simp [hs]

/-- **A new handle is new.** Before the insertion it did not resolve. -/
theorem get?_insert_fresh (t : HandleTable τ β) (v : β) : t.get? (t.insert v).2 = none := by
  unfold insert
  split
  · simp [push, get?]
  · split
    · rename_i hs
      simp [get?, hs]
    · simp [push, get?]

/-- Only the new handle resolves differently after an insertion. -/
theorem get?_insert_of_ne (t : HandleTable τ β) (v : β) {h : Handle τ} (hne : h ≠ (t.insert v).2) :
    (t.insert v).1.get? h = t.get? h := by
  have hpush : h ≠ (t.push v).2 → (t.push v).1.get? h = t.get? h := by
    intro hne
    unfold get? push
    simp only [Array.getElem?_push]
    by_cases hi : h.index = t.slots.size
    · have hg : ¬ 0 = h.gen := fun hg => hne (by cases h; simp_all [push])
      simp [hi, hg]
    · simp [hi]
  unfold insert at hne ⊢
  split at hne
  · exact hpush hne
  · split at hne
    · rename_i i _ _ _ gen hs
      unfold get?
      by_cases hi : i = h.index
      · subst hi
        have hg : ¬ gen = h.gen := fun hg => hne (by cases h; simp_all)
        have hlt : h.index < t.slots.size := (Array.getElem?_eq_some_iff.1 hs).1
        rw [hs]
        simp [hlt, hg]
      · simp [hi]
    · exact hpush hne

theorem get?_erase_self (t : HandleTable τ β) (h : Handle τ) : (t.erase h).get? h = none := by
  cases hv : t.get? h with
  | none => simp [erase, hv]
  | some v => exact (retired_erase hv).get?_eq_none

/-- Only the erased handle resolves differently afterwards. -/
theorem get?_erase_of_ne (t : HandleTable τ β) {h g : Handle τ} (hne : g ≠ h) :
    (t.erase h).get? g = t.get? g := by
  unfold erase
  split
  · rename_i v hv
    have hs := get?_eq_some_iff.1 hv
    have hlt : h.index < t.slots.size := (Array.getElem?_eq_some_iff.1 hs).1
    unfold get?
    by_cases hi : h.index = g.index
    · have hg : ¬ h.gen = g.gen := fun hg => hne (by cases h; cases g; simp_all)
      rw [← hi, hs]
      simp [hlt, hg]
    · simp [hi]
  · rfl

/-! ## Everything in the table -/

/-- What the table holds. Closing a device releases these. -/
def values (t : HandleTable τ β) : List β := t.slots.toList.filterMap (·.value)

@[simp] theorem values_empty : ({} : HandleTable τ β).values = [] := rfl

/-- The table holds what its live handles resolve to. -/
theorem mem_values {t : HandleTable τ β} {v : β} : v ∈ t.values ↔ ∃ h, t.get? h = some v := by
  simp only [values, List.mem_filterMap, get?_eq_some_iff]
  constructor
  · rintro ⟨s, hs, hv⟩
    obtain ⟨i, hi⟩ := List.getElem?_of_mem hs
    exact ⟨⟨i, s.gen⟩, by rw [← hv, ← Array.getElem?_toList]; exact hi⟩
  · rintro ⟨h, hs⟩
    exact ⟨_, Array.mem_toList_iff.2 (Array.mem_of_getElem? hs), rfl⟩

private theorem values_set (t : HandleTable τ β) {i : Nat} {s : Slot β} (hs : t.slots[i]? = some s)
    (s' : Slot β) (free : List Nat) :
    ∃ l r : List β, t.values = l ++ s.value.toList ++ r ∧
      values (τ := τ) ⟨t.slots.setIfInBounds i s', free⟩ = l ++ s'.value.toList ++ r := by
  obtain ⟨hi, he⟩ := Array.getElem?_eq_some_iff.1 hs
  obtain ⟨l, r, h1, _, h2⟩ := List.exists_of_set (a' := s') (l := t.slots.toList) (by simpa using hi)
  refine ⟨l.filterMap (·.value), r.filterMap (·.value), ?_, ?_⟩
  · rw [Array.getElem_toList, he] at h1
    rw [values, h1]
    cases h : s.value <;> simp [h]
  · rw [values, Array.toList_setIfInBounds, h2]
    cases h : s'.value <;> simp [h]

/-- An insertion adds the new value and keeps the others. -/
theorem values_insert (t : HandleTable τ β) (v : β) : (t.insert v).1.values.Perm (v :: t.values) := by
  have hpush : (t.push v).1.values.Perm (v :: t.values) := by
    simp [values, push]
  unfold insert
  split
  · exact hpush
  · split
    · rename_i i rest _ _ gen hs
      obtain ⟨l, r, h1, h2⟩ := t.values_set hs ⟨gen, some v⟩ rest
      rw [h2, h1]
      simp [List.perm_middle]
    · exact hpush

/-- Erasing a live handle removes its value and keeps the others. -/
theorem values_erase {t : HandleTable τ β} {h : Handle τ} {v : β} (hv : t.get? h = some v) :
    t.values.Perm (v :: (t.erase h).values) := by
  obtain ⟨l, r, h1, h2⟩ := t.values_set (get?_eq_some_iff.1 hv) ⟨h.gen + 1, none⟩ (h.index :: t.free)
  simp only [erase, hv, h2, h1]
  simp [List.perm_middle]

theorem erase_of_stale {t : HandleTable τ β} {h : Handle τ} (hv : t.get? h = none) : t.erase h = t := by
  simp [erase, hv]

/-- If the values differ from each other, only one live handle resolves to each. -/
theorem eq_of_get? {t : HandleTable τ β} (hn : t.values.Nodup) {h g : Handle τ} {v : β}
    (hh : t.get? h = some v) (hg : t.get? g = some v) : h = g := by
  refine Classical.byContradiction fun hne => ?_
  have hn := (values_erase hh).nodup_iff.1 hn
  refine (List.nodup_cons.1 hn).1 (mem_values.2 ⟨g, ?_⟩)
  rw [t.get?_erase_of_ne (Ne.symm hne), hg]

/-! ## Stale handles stay stale -/

inductive TableOp (τ β : Type) where
  | insert (v : β)
  | erase (h : Handle τ)

def run (t : HandleTable τ β) : List (TableOp τ β) → HandleTable τ β
  | [] => t
  | .insert v :: rest => (t.insert v).1.run rest
  | .erase h :: rest => (t.erase h).run rest

/-- **No use after free.** Once erased, a handle never resolves again, whatever the table
goes through afterwards. -/
theorem get?_run_erase {t : HandleTable τ β} {h : Handle τ} {v : β} (hv : t.get? h = some v)
    (ops : List (TableOp τ β)) : ((t.erase h).run ops).get? h = none := by
  suffices ∀ (ops : List (TableOp τ β)) (t : HandleTable τ β), t.Retired h → (t.run ops).Retired h from
    (this ops _ (retired_erase hv)).get?_eq_none
  intro ops
  induction ops with
  | nil => intro t hr; exact hr
  | cons op ops ih =>
    intro t hr
    cases op with
    | insert v => exact ih _ (hr.insert v)
    | erase g => exact ih _ (hr.erase g)

end HandleTable
end LRHI
