module

public import Std.Data.HashMap
public import LRHI.Core.Hazard

/-!
# Barrier planning for whole programs

A program is a list of steps. A step is anything that cannot contain a barrier: one copy
batch, one dispatch, or one whole render pass. It names every cell it touches, once.

`plan` inserts barriers between steps. The theorems at the end say that the result always
runs without a hazard, that the steps come through unchanged and in order, and that no
barrier precedes an access that was already safe.

Reads that follow each other share one barrier. For that, `lookahead` first walks the program
backwards and collects them. The theorems do not depend on it: a wrong guess could only cost a
barrier, never safety.
-/

@[expose] public section

namespace LRHI

variable {κ α : Type} [BEq κ] [LawfulBEq κ] [Hashable κ] [LawfulHashable κ]

/-- The tracked cells. A cell that is not in the map is a texture nothing has touched. -/
abbrev Cells (κ : Type) [BEq κ] [Hashable κ] := Std.HashMap κ Cell

def Cells.get (s : Cells κ) (k : κ) : Cell := s.getD k (.fresh .undefined)

theorem Cells.get_insert (s : Cells κ) (k j : κ) (c : Cell) :
    Cells.get (s.insert k c) j = if k == j then c else Cells.get s j := by
  simp [Cells.get, Std.HashMap.getD_insert]

structure Step (κ α : Type) where
  payload : α
  accesses : List (κ × Access)
  /-- No cell appears twice, so accesses within a step cannot conflict. -/
  nodup : (accesses.map (·.1)).Nodup

/-- A program with its barriers. -/
inductive Op (κ α : Type) where
  | barriers (bs : List (κ × Barrier))
  | step (s : Step κ α)

namespace Cells

def execBarriers (s : Cells κ) : List (κ × Barrier) → Option (Cells κ)
  | [] => some s
  | (k, b) :: rest => do
    let c ← (s.get k).barrier b
    execBarriers (s.insert k c) rest

def execAccesses (s : Cells κ) : List (κ × Access) → Option (Cells κ)
  | [] => some s
  | (k, a) :: rest => do
    let c ← (s.get k).access a
    execAccesses (s.insert k c) rest

/-- Run one operation under the hazard rules. `none` means that it broke one. -/
def exec (s : Cells κ) : Op κ α → Option (Cells κ)
  | .barriers bs => s.execBarriers bs
  | .step st => s.execAccesses st.accesses

def execAll (s : Cells κ) : List (Op κ α) → Option (Cells κ)
  | [] => some s
  | op :: rest => do execAll (← s.exec op) rest

end Cells

/-- For each cell, the reads that follow a step before the next write or layout change. -/
abbrev Ahead (κ : Type) [BEq κ] [Hashable κ] := Std.HashMap κ UseSet

def Ahead.get (more : Ahead κ) (k : κ) : UseSet := more.getD k 0#32

/-- The barriers that a step needs, all issued together before it. The soundness theorems hold
for any `more`. -/
def planBarriers (s : Cells κ) (accesses : List (κ × Access)) (more : Ahead κ) :
    List (κ × Barrier) :=
  accesses.filterMap fun (k, a) => ((s.get k).plan a (more.get k)).map (k, ·)

omit [LawfulBEq κ] [LawfulHashable κ] in
theorem planBarriers_congr {s t : Cells κ} {more : Ahead κ} {l : List (κ × Access)}
    (h : ∀ p ∈ l, s.get p.1 = t.get p.1) : planBarriers s l more = planBarriers t l more := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    have hp := h p (by simp)
    have hl := ih fun q hq => h q (by simp [hq])
    simp only [planBarriers, List.filterMap_cons] at hl ⊢
    rw [hp, hl]

private theorem execBarriers_plan (more : Ahead κ) (l : List (κ × Access)) :
    ∀ s : Cells κ, (l.map (·.1)).Nodup → ∃ s', s.execBarriers (planBarriers s l more) = some s' ∧
      (∀ k, k ∉ l.map (·.1) → s'.get k = s.get k) ∧
      ∀ p ∈ l, (s'.get p.1).safe p.2 = true := by
  induction l with
  | nil => intro s _; exact ⟨s, rfl, fun _ _ => rfl, by simp⟩
  | cons p l ih =>
    obtain ⟨k, a⟩ := p
    intro s hnd
    rw [List.map_cons, List.nodup_cons] at hnd
    obtain ⟨hk, hnd⟩ := hnd
    obtain ⟨c, hc, hsafe⟩ := (s.get k).plan_sound a (more.get k)
    cases hplan : (s.get k).plan a (more.get k) with
    | none =>
      simp only [hplan, Cell.barrier?, Option.some.injEq] at hc
      subst hc
      obtain ⟨s', h1, h2, h3⟩ := ih s hnd
      refine ⟨s', by simpa [planBarriers, hplan] using h1, ?_, ?_⟩
      · intro j hj
        exact h2 j fun h => hj (by simp only [List.map_cons, List.mem_cons]; exact .inr h)
      · intro q hq
        rcases List.mem_cons.1 hq with rfl | hq
        · rw [h2 k hk]; exact hsafe
        · exact h3 q hq
    | some b =>
      simp only [hplan, Cell.barrier?] at hc
      have hget : ∀ j, j ≠ k → Cells.get (s.insert k c) j = s.get j := by
        intro j hj
        rw [Cells.get_insert, ite_eq_right (by simpa using fun h => hj h.symm)]
      obtain ⟨s', h1, h2, h3⟩ := ih (s.insert k c) hnd
      have hcongr : planBarriers (s.insert k c) l more = planBarriers s l more :=
        planBarriers_congr fun q hq =>
          hget q.1 fun h => hk (h ▸ List.mem_map_of_mem (f := (·.1)) hq)
      refine ⟨s', ?_, ?_, ?_⟩
      · rw [hcongr] at h1
        have : planBarriers s ((k, a) :: l) more = (k, b) :: planBarriers s l more := by
          simp [planBarriers, hplan]
        rw [this]
        simp [Cells.execBarriers, hc, h1]
      · intro j hj
        simp only [List.map_cons, List.mem_cons, not_or] at hj
        rw [h2 j hj.2, hget j hj.1]
      · intro q hq
        rcases List.mem_cons.1 hq with rfl | hq
        · rw [h2 k hk, Cells.get_insert]; simpa using hsafe
        · exact h3 q hq

private theorem execAccesses_safe (l : List (κ × Access)) :
    ∀ s : Cells κ, (l.map (·.1)).Nodup → (∀ p ∈ l, (s.get p.1).safe p.2 = true) →
      ∃ s', s.execAccesses l = some s' := by
  induction l with
  | nil => intro s _ _; exact ⟨s, rfl⟩
  | cons p l ih =>
    obtain ⟨k, a⟩ := p
    intro s hnd hsafe
    rw [List.map_cons, List.nodup_cons] at hnd
    obtain ⟨c, hc⟩ := (s.get k).access_isSome a (hsafe (k, a) (by simp))
    obtain ⟨s', hs'⟩ := ih (s.insert k c) hnd.2 (by
      intro q hq
      rw [Cells.get_insert, ite_eq_right]
      · exact hsafe q (by simp [hq])
      · simp only [beq_iff_eq]
        intro h
        exact hnd.1 (h ▸ List.mem_map_of_mem (f := (·.1)) hq))
    exact ⟨s', by simp [Cells.execAccesses, hc, hs']⟩

/-- The barriers for one step are legal, and the step is safe after them. -/
theorem planBarriers_sound (s : Cells κ) (st : Step κ α) (more : Ahead κ) :
    (s.execBarriers (planBarriers s st.accesses more) >>= (·.execAccesses st.accesses)).isSome := by
  obtain ⟨s1, h1, _, h3⟩ := execBarriers_plan more st.accesses s st.nodup
  obtain ⟨s2, h2⟩ := execAccesses_safe st.accesses s1 st.nodup h3
  simp [h1, h2]

/-- The barriers for one step, and the cells after the step. -/
def planStep (s : Cells κ) (st : Step κ α) (more : Ahead κ) : List (κ × Barrier) × Cells κ :=
  let bs := planBarriers s st.accesses more
  (bs, (s.execBarriers bs >>= (·.execAccesses st.accesses)).get (planBarriers_sound s st more))

/-- Pair each step with the reads that follow it, and return those that come before the whole
program's first write to each cell. -/
def lookahead : List (Step κ α) → List (Step κ α × Ahead κ) × Std.HashMap κ Access
  | [] => ([], {})
  | st :: rest =>
    let (rest, next) := lookahead rest
    let more (k : κ) (a : Access) : UseSet :=
      match next[k]? with
      | some r => if a.uses.writes || r.layout != a.layout then 0#32 else r.uses
      | none => 0#32
    let here := st.accesses.map fun (k, a) => (k, a, more k a)
    ((st, here.foldl (fun m (k, _, u) => m.insert k u) {}) :: rest,
      here.foldl (fun m (k, a, u) =>
        if a.uses.writes then m.erase k else m.insert k { a with uses := a.uses ||| u }) next)

omit [LawfulBEq κ] [LawfulHashable κ] in
theorem lookahead_steps (p : List (Step κ α)) : (lookahead p).1.map (·.1) = p := by
  induction p with
  | nil => rfl
  | cons st p ih => simp [lookahead, ih]

/-- Insert barriers into a program whose steps are paired with the reads that follow them. -/
def planAhead (s : Cells κ) : List (Step κ α × Ahead κ) → List (Op κ α) × Cells κ
  | [] => ([], s)
  | (st, more) :: rest =>
    let (bs, s') := planStep s st more
    let (ops, s'') := planAhead s' rest
    (if bs.isEmpty then .step st :: ops else .barriers bs :: .step st :: ops, s'')

/-- Insert barriers into a program. Also returns the cells after it. -/
def plan (s : Cells κ) (p : List (Step κ α)) : List (Op κ α) × Cells κ :=
  planAhead s (lookahead p).1

theorem planStep_spec (s : Cells κ) (st : Step κ α) (more : Ahead κ) :
    ∃ s1, s.execBarriers (planStep s st more).1 = some s1 ∧
      s1.execAccesses st.accesses = some (planStep s st more).2 := by
  have h : (s.execBarriers (planBarriers s st.accesses more) >>= (·.execAccesses st.accesses))
      = some (planStep s st more).2 := (Option.some_get _).symm
  cases h1 : s.execBarriers (planBarriers s st.accesses more) with
  | none => simp [h1] at h
  | some s1 => exact ⟨s1, h1, by simpa [h1] using h⟩

private theorem planAhead_sound (p : List (Step κ α × Ahead κ)) :
    ∀ s : Cells κ, s.execAll (planAhead s p).1 = some (planAhead s p).2 := by
  induction p with
  | nil => intro s; rfl
  | cons q p ih =>
    obtain ⟨st, more⟩ := q
    intro s
    obtain ⟨s1, h1, h2⟩ := planStep_spec s st more
    have := ih (planStep s st more).2
    simp only [planAhead]
    split
    · rename_i he
      rw [List.isEmpty_iff.1 he] at h1
      simp only [Cells.execBarriers, Option.some.injEq] at h1
      subst h1
      simp only [Cells.execAll, Cells.exec, h2]
      exact this
    · simp only [Cells.execAll, Cells.exec, h1, Option.bind_eq_bind, Option.bind_some, h2]
      exact this

/-- **Soundness.** A planned program never breaks a hazard rule, and `plan` reports the
cells it really ends with. -/
theorem plan_sound (p : List (Step κ α)) (s : Cells κ) :
    s.execAll (plan s p).1 = some (plan s p).2 := planAhead_sound _ s

def Op.step? : Op κ α → Option (Step κ α)
  | .step s => some s
  | .barriers _ => none

private theorem planAhead_steps (p : List (Step κ α × Ahead κ)) :
    ∀ s : Cells κ, (planAhead s p).1.filterMap Op.step? = p.map (·.1) := by
  induction p with
  | nil => intro s; rfl
  | cons q p ih =>
    intro s
    simp only [planAhead]
    split <;> simpa [List.filterMap_cons, Op.step?] using ih _

/-- **Faithfulness.** Planning adds barriers and changes nothing else. -/
theorem plan_steps (p : List (Step κ α)) (s : Cells κ) :
    (plan s p).1.filterMap Op.step? = p := by
  rw [plan, planAhead_steps, lookahead_steps]

omit [LawfulBEq κ] [LawfulHashable κ] in
/-- **No needless barriers.** A cell gets a barrier only if its access was unsafe. -/
theorem planBarriers_needed (s : Cells κ) (l : List (κ × Access)) (more : Ahead κ) :
    ∀ kb ∈ planBarriers s l more, ∃ a, (kb.1, a) ∈ l ∧ (s.get kb.1).safe a = false := by
  rintro ⟨k, b⟩ h
  simp only [planBarriers, List.mem_filterMap, Option.map_eq_some_iff] at h
  obtain ⟨⟨k', a⟩, hmem, b', hb, heq⟩ := h
  simp only [Prod.mk.injEq] at heq
  obtain ⟨rfl, rfl⟩ := heq
  refine ⟨a, hmem, Bool.eq_false_iff.2 fun hs => ?_⟩
  rw [(Cell.plan_eq_none_iff _ _ _).2 hs] at hb
  cases hb

end LRHI
