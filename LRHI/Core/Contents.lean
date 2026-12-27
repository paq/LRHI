module

public import Std.Data.HashMap
public import Std.Data.HashSet
public import Std.Data.HashSet.Lemmas

/-!
# No reads of leftover memory

A new resource holds whatever its memory held before, which can be data of another program. The
hazard rules do not mind a read of that, because no write races with it. So this is a check of its
own: a program may read a cell only after something has written it.

`Contents` tracks initialization at cell granularity (buffers and texture subresources).
`ByteRanges` refines buffers to half-open byte intervals `[lo, hi)`, merging touching writes
so partial writes never promote unwritten bytes.
-/

@[expose] public section

namespace LRHI

/-- What one step does to the contents of the cells. -/
structure Contents (κ : Type) where
  /-- The step reads what is there. -/
  needs : List κ := []
  /-- The step leaves nothing meaningful there. -/
  lost : List κ := []
  /-- The step writes these. -/
  fills : List κ := []

namespace Contents

variable {κ : Type} [BEq κ] [LawfulBEq κ] [Hashable κ] [LawfulHashable κ]

/-- The written cells after a step. -/
def after (written : Std.HashSet κ) (c : Contents κ) : Std.HashSet κ :=
  c.fills.foldl (·.insert ·) (c.lost.foldl (·.erase ·) written)

/-- The written cells after a program, or the first read of an unwritten cell, with the number of
its step. `n` is the number of the first step. -/
def follow (written : Std.HashSet κ) (n : Nat) : List (Contents κ) → Except (Nat × κ) (Std.HashSet κ)
  | [] => .ok written
  | c :: rest =>
    match c.needs.find? (!written.contains ·) with
    | some k => .error (n, k)
    | none => follow (c.after written) (n + 1) rest

private theorem mem_foldl_insert (l : List κ) (k : κ) :
    ∀ s : Std.HashSet κ, k ∈ l.foldl (·.insert ·) s ↔ k ∈ l ∨ k ∈ s := by
  induction l with
  | nil => simp
  | cons j l ih =>
    intro s
    rw [List.foldl_cons, ih, Std.HashSet.mem_insert, List.mem_cons, beq_iff_eq, @eq_comm _ j]
    exact or_left_comm.trans or_assoc.symm

private theorem mem_foldl_erase (l : List κ) (k : κ) :
    ∀ s : Std.HashSet κ, k ∈ l.foldl (·.erase ·) s ↔ k ∉ l ∧ k ∈ s := by
  induction l with
  | nil => simp
  | cons j l ih =>
    intro s
    rw [List.foldl_cons, ih, Std.HashSet.mem_erase]
    simp only [List.mem_cons, not_or, beq_eq_false_iff_ne, ne_eq]
    constructor
    · rintro ⟨h1, h2, h3⟩; exact ⟨⟨fun h => h2 h.symm, h1⟩, h3⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h2, fun h => h1 h.symm, h3⟩

theorem mem_after {written : Std.HashSet κ} {c : Contents κ} {k : κ} :
    k ∈ c.after written ↔ k ∈ c.fills ∨ (k ∉ c.lost ∧ k ∈ written) := by
  rw [after, mem_foldl_insert, mem_foldl_erase]

omit [LawfulBEq κ] [LawfulHashable κ] in
private theorem follow_cons {written t : Std.HashSet κ} {n : Nat} {c : Contents κ}
    {p : List (Contents κ)} (h : follow written n (c :: p) = .ok t) :
    (∀ k ∈ c.needs, k ∈ written) ∧ follow (c.after written) (n + 1) p = .ok t := by
  unfold follow at h
  split at h
  · cases h
  · rename_i hf
    refine ⟨fun k hk => ?_, h⟩
    simpa using List.find?_eq_none.1 hf k hk

omit [LawfulBEq κ] [LawfulHashable κ] in
/-- A program is accepted up to every one of its steps, and there the step finds what it needs. -/
private theorem follow_split {c : Contents κ} {post : List (Contents κ)} :
    ∀ {pre : List (Contents κ)} {written t : Std.HashSet κ} {n : Nat},
      follow written n (pre ++ c :: post) = .ok t →
      ∃ s, follow written n pre = .ok s ∧ ∀ k ∈ c.needs, k ∈ s
  | [], written, _, _, h => ⟨written, rfl, (follow_cons h).1⟩
  | d :: pre, written, t, n, h => by
    have ⟨h1, h2⟩ := follow_cons (p := pre ++ c :: post) h
    obtain ⟨s, h3, h4⟩ := follow_split h2
    refine ⟨s, ?_, h4⟩
    have : d.needs.find? (!written.contains ·) = none :=
      List.find?_eq_none.2 fun k hk => by simpa using h1 k hk
    simp only [follow, this, h3]

/-- Something has written `k` before the end of `p`, and nothing has made it meaningless since. -/
def WrittenIn (k : κ) (p : List (Contents κ)) : Prop :=
  ∃ a d b, p = a ++ d :: b ∧ k ∈ d.fills ∧ ∀ e ∈ b, k ∉ e.lost ∨ k ∈ e.fills

private theorem written_cause {k : κ} : ∀ {p : List (Contents κ)} {written t : Std.HashSet κ} {n : Nat},
    follow written n p = .ok t → k ∈ t →
      WrittenIn k p ∨ (k ∈ written ∧ ∀ e ∈ p, k ∉ e.lost ∨ k ∈ e.fills)
  | [], _, _, _, h, hk => by cases h; exact .inr ⟨hk, by simp⟩
  | c :: p, written, t, n, h, hk => by
    rcases written_cause (follow_cons h).2 hk with ⟨a, d, b, rfl, h1, h2⟩ | ⟨h1, h2⟩
    · exact .inl ⟨c :: a, d, b, rfl, h1, h2⟩
    · rcases mem_after.1 h1 with h3 | ⟨h3, h4⟩
      · exact .inl ⟨[], c, p, rfl, h3, h2⟩
      · refine .inr ⟨h4, fun e he => ?_⟩
        rcases List.mem_cons.1 he with rfl | he
        · exact .inl h3
        · exact h2 e he

/-- **Written before read.** In an accepted program, whatever a step needs was written by an
earlier step, or before the program, and is still there. -/
theorem follow_written {written t : Std.HashSet κ} {n : Nat} {pre post : List (Contents κ)}
    {c : Contents κ} {k : κ} (h : follow written n (pre ++ c :: post) = .ok t) (hk : k ∈ c.needs) :
    WrittenIn k pre ∨ (k ∈ written ∧ ∀ e ∈ pre, k ∉ e.lost ∨ k ∈ e.fills) := by
  obtain ⟨s, h1, h2⟩ := follow_split h
  exact written_cause h1 (h2 k hk)

omit [LawfulBEq κ] [LawfulHashable κ] in
/-- **One check after the other.** Checking two programs in a row is checking them as one, if the second check
starts with the cells that the first one ends with. So this set is all that has to be kept from one submission to
the next. A write by the CPU in between is like a step that only fills a cell, and the end of a resource is like
one that only loses it. -/
theorem follow_append (p q : List (Contents κ)) (written : Std.HashSet κ) (n : Nat) :
    follow written n (p ++ q) = (follow written n p).bind (follow · (n + p.length) q) := by
  induction p generalizing written n with
  | nil => rfl
  | cons c p ih =>
    simp only [List.cons_append, follow]
    split
    · rfl
    · rw [ih, List.length_cons, Nat.add_assoc, Nat.add_comm 1]

omit [LawfulBEq κ] [LawfulHashable κ] in
/-- The number of the first step matters only for the message of an error. -/
theorem follow_number {p : List (Contents κ)} {written t : Std.HashSet κ} {n : Nat} (m : Nat)
    (h : follow written n p = .ok t) : follow written m p = .ok t := by
  induction p generalizing written n m with
  | nil => exact h
  | cons c p ih =>
    unfold follow at h ⊢
    split at h
    · cases h
    · exact ih _ h

/-! ## The check without a new set

`follow` needs the set of all written cells after each step. A device has one set for all its cells, and must not
change it before the native API has accepted the submission. A copy would take time for each cell of the device. So
`firstUnwritten` leaves the set alone and keeps apart what the program changes. -/

/-- Whether a cell is written. `now` has the cells for which `written` is out of date. -/
def isWritten (written : Std.HashSet κ) (now : Std.HashMap κ Bool) (k : κ) : Bool :=
  now.getD k (written.contains k)

/-- Note what a step changes. -/
def note (now : Std.HashMap κ Bool) (c : Contents κ) : Std.HashMap κ Bool :=
  c.fills.foldl (·.insert · true) (c.lost.foldl (·.insert · false) now)

/-- The first read of an unwritten cell, with the number of its step. -/
def firstUnwritten (written : Std.HashSet κ) (now : Std.HashMap κ Bool) (n : Nat) :
    List (Contents κ) → Option (Nat × κ)
  | [] => none
  | c :: rest =>
    match c.needs.find? (!isWritten written now ·) with
    | some k => some (n, k)
    | none => firstUnwritten written (note now c) (n + 1) rest

private theorem isWritten_foldl (written : Std.HashSet κ) (b : Bool) (k : κ) (l : List κ) :
    ∀ now : Std.HashMap κ Bool, isWritten written (l.foldl (·.insert · b) now) k =
      if k ∈ l then b else isWritten written now k := by
  induction l with
  | nil => intro now; simp
  | cons j l ih =>
    intro now
    rw [List.foldl_cons, ih, isWritten, Std.HashMap.getD_insert]
    by_cases hj : j = k
    · subst hj; simp
    · simp [hj, Ne.symm hj, isWritten]

private theorem isWritten_note {written w : Std.HashSet κ} {now : Std.HashMap κ Bool} (c : Contents κ)
    (h : ∀ k, isWritten written now k = w.contains k) (k : κ) :
    isWritten written (note now c) k = (c.after w).contains k := by
  rw [note, isWritten_foldl, isWritten_foldl, h, Bool.eq_iff_iff, Std.HashSet.contains_iff_mem, mem_after,
    ← Std.HashSet.contains_iff_mem]
  by_cases h1 : k ∈ c.fills <;> by_cases h2 : k ∈ c.lost <;> simp [h1, h2]

private theorem follow_eq' (written : Std.HashSet κ) (p : List (Contents κ)) :
    ∀ (now : Std.HashMap κ Bool) (w : Std.HashSet κ) (n : Nat),
      (∀ k, isWritten written now k = w.contains k) →
      follow w n p = match firstUnwritten written now n p with
        | some e => .error e
        | none => .ok (p.foldl after w) := by
  induction p with
  | nil => intro now w n _; rfl
  | cons c p ih =>
    intro now w n h
    unfold follow firstUnwritten
    rw [show (fun k => !isWritten written now k) = fun k => !w.contains k from funext fun k => by rw [h]]
    split
    · rfl
    · exact ih _ _ _ (isWritten_note c h)

/-- **Both checks say the same.** If the program is accepted, `after` for each of its steps gives the written cells
at the end. -/
theorem follow_eq (written : Std.HashSet κ) (n : Nat) (p : List (Contents κ)) :
    follow written n p = match firstUnwritten written {} n p with
      | some e => .error e
      | none => .ok (p.foldl after written) :=
  follow_eq' written p {} written n fun k => by simp [isWritten]

/-! ## Leftovers do not show

For steps that write the whole of what they fill, more holds: whatever was left in memory, the
program reads the same values. -/

section Leftovers

variable {L V : Type}

/-- `f` is what a step does to memory. It may put anything where it leaves nothing meaningful, which
is what `L` stands for. -/
structure Describes (c : Contents κ) (f : L → (κ → V) → κ → V) : Prop where
  /-- What the step writes depends only on what it needs. -/
  fills : ∀ l l' m m', (∀ k ∈ c.needs, m k = m' k) → ∀ k ∈ c.fills, f l m k = f l' m' k
  /-- It touches nothing else. -/
  keeps : ∀ l m k, k ∉ c.fills → k ∉ c.lost → f l m k = m k

/-- Memory after a program. -/
def runMemory (l : L) (m : κ → V) (fs : List (L → (κ → V) → κ → V)) : κ → V :=
  fs.foldl (fun m f => f l m) m

private theorem follow_agree {l l' : L} :
    ∀ {p : List (Contents κ × (L → (κ → V) → κ → V))} {written t : Std.HashSet κ} {n : Nat}
      {m m' : κ → V}, (∀ x ∈ p, Describes x.1 x.2) → follow written n (p.map (·.1)) = .ok t →
      (∀ k ∈ written, m k = m' k) →
      ∀ k ∈ t, runMemory l m (p.map (·.2)) k = runMemory l' m' (p.map (·.2)) k
  | [], _, _, _, _, _, _, h, hm => by cases h; exact hm
  | (c, f) :: p, written, t, n, m, m', hp, h, hm => by
    have ⟨h1, h2⟩ := follow_cons (p := p.map (·.1)) h
    have hf : Describes c f := hp (c, f) (by simp)
    refine follow_agree (p := p) (fun x hx => hp x (by simp [hx])) h2 fun k hk => ?_
    by_cases hfill : k ∈ c.fills
    · exact hf.fills l l' m m' (fun j hj => hm j (h1 j hj)) k hfill
    · obtain ⟨h3, h4⟩ := (mem_after.1 hk).resolve_left hfill
      show f l m k = f l' m' k
      rw [hf.keeps l m k hfill h3, hf.keeps l' m' k hfill h3, hm k h4]

/-- **Noninterference.** Two runs that start with the same written cells find the same values in
everything that a step needs, whatever the other cells and the leftovers are. -/
theorem follow_independent {pre : List (Contents κ × (L → (κ → V) → κ → V))} {c : Contents κ}
    {post : List (Contents κ)} {written t : Std.HashSet κ} {n : Nat} {m m' : κ → V} (l l' : L)
    (hp : ∀ x ∈ pre, Describes x.1 x.2)
    (h : follow written n (pre.map (·.1) ++ c :: post) = .ok t)
    (hm : ∀ k ∈ written, m k = m' k) :
    ∀ k ∈ c.needs, runMemory l m (pre.map (·.2)) k = runMemory l' m' (pre.map (·.2)) k := by
  obtain ⟨s, h1, h2⟩ := follow_split h
  exact fun k hk => follow_agree hp h1 hm k (h2 k hk)

omit [BEq κ] [LawfulBEq κ] [Hashable κ] [LawfulHashable κ] in
/-- **Leftovers have to be admitted.** If two leftovers make a difference to a cell after a step, only contents
that call the cell lost describe the step. -/
theorem Describes.lost_of_leftover {c : Contents κ} {f : L → (κ → V) → κ → V} (h : Describes c f)
    {l l' : L} {m : κ → V} {k : κ} (hk : f l m k ≠ f l' m k) : k ∈ c.lost ∧ k ∉ c.fills := by
  have hf : k ∉ c.fills := fun hf => hk (h.fills l l' m m (fun _ _ => rfl) k hf)
  refine ⟨Classical.byContradiction fun hl => hk ?_, hf⟩
  rw [h.keeps l m k hf hl, h.keeps l' m k hf hl]

/-- **Discarding is not writing.** The first step here is a render pass that discards cell 0 and draws
nothing, so the cell holds whatever the memory held before. If the pass counted as writing the cell, the check
would let the next step load that. With `lost`, the check refuses it. -/
theorem discard_as_write_leaks (m : Nat → Bool) :
    let discard : Bool → (Nat → Bool) → Nat → Bool := fun leftover m k => if k = 0 then leftover else m k
    Describes { lost := [0] } discard ∧ (∃ t, follow {} 1 [{ fills := [0] }, { needs := [0] }] = .ok t) ∧
      runMemory true m [discard] 0 ≠ runMemory false m [discard] 0 ∧
      follow {} 1 [{ lost := [0] }, { needs := [0] }] = .error (2, 0) := by
  refine ⟨⟨by simp, fun _ _ k _ hk => by simp_all⟩, ?_⟩
  simp [follow, after, runMemory]

end Leftovers

end Contents

/-- Sorted, disjoint, non-adjacent half-open byte intervals `[lo, hi)` with `lo < hi`. -/
structure ByteRanges where
  intervals : List (Nat × Nat) := []
  deriving DecidableEq, Repr

namespace ByteRanges

def empty : ByteRanges := ⟨[]⟩

instance : EmptyCollection ByteRanges := ⟨empty⟩

/-- Whether byte `x` lies inside one of the recorded intervals. -/
def Contains (rs : ByteRanges) (x : Nat) : Prop :=
  ∃ p ∈ rs.intervals, p.1 ≤ x ∧ x < p.2

/-- Every interval `(a, b)` satisfies `bound ≤ a < b`, and the next starts at or after `b + 1`
so overlapping or touching intervals are always merged. -/
inductive WFFrom : Nat → List (Nat × Nat) → Prop where
  | nil {k} : WFFrom k []
  | cons {k a b rest} : k ≤ a → a < b → WFFrom (b + 1) rest → WFFrom k ((a, b) :: rest)

/-- Well-formed sorted, disjoint, non-adjacent byte intervals. -/
abbrev WF (rs : ByteRanges) : Prop := WFFrom 0 rs.intervals

theorem WFFrom.mono {j k : Nat} {rs : List (Nat × Nat)} (hjk : j ≤ k) (h : WFFrom k rs) :
    WFFrom j rs := by
  cases h with
  | nil => exact .nil
  | cons ha hab hrest => exact .cons (Nat.le_trans hjk ha) hab hrest

theorem WF.empty : WF ByteRanges.empty := .nil

def insertGo : List (Nat × Nat) → Nat → Nat → List (Nat × Nat)
  | [], lo, hi => [(lo, hi)]
  | (a, b) :: rest, lo, hi =>
    if hi < a then (lo, hi) :: (a, b) :: rest
    else if b < lo then (a, b) :: insertGo rest lo hi
    else insertGo rest (min lo a) (max hi b)

/-- Insert `[lo, hi)`, merging any overlapping or touching intervals. -/
def insert (rs : ByteRanges) (lo hi : Nat) : ByteRanges :=
  ⟨if lo < hi then insertGo rs.intervals lo hi else rs.intervals⟩

/-- Whether `[lo, hi)` is completely covered by `rs`. -/
def covers (rs : ByteRanges) (lo hi : Nat) : Bool :=
  hi ≤ lo || rs.intervals.any fun (a, b) => a ≤ lo && hi ≤ b

private theorem WFFrom.insert_go : ∀ {rs : List (Nat × Nat)} {k lo hi : Nat},
    WFFrom k rs → k ≤ lo → lo < hi → WFFrom k (insertGo rs lo hi)
  | [], _, _, _, _, hk, hlt => .cons hk hlt .nil
  | (a, b) :: rest, k, lo, hi, .cons ha hab hrest, hk, hlt => by
    simp only [insertGo]
    split
    · rename_i h1
      exact .cons hk hlt (.cons (by omega) hab hrest)
    · split
      · rename_i _ h2
        exact .cons ha hab (WFFrom.insert_go hrest (by omega) hlt)
      · exact WFFrom.insert_go (hrest.mono (by omega)) (by omega) (by omega)

theorem WF.insert {rs : ByteRanges} {lo hi : Nat} (h : WF rs) : WF (rs.insert lo hi) := by
  unfold WF ByteRanges.insert
  dsimp only
  split
  · rename_i hlt; exact WFFrom.insert_go h (Nat.zero_le _) hlt
  · exact h

private theorem contains_insert_go : ∀ (rs : List (Nat × Nat)) (lo hi x : Nat),
    (∃ p ∈ insertGo rs lo hi, p.1 ≤ x ∧ x < p.2) ↔
      (lo ≤ x ∧ x < hi) ∨ ∃ p ∈ rs, p.1 ≤ x ∧ x < p.2
  | [], lo, hi, x => by
    simp [insertGo]
  | (a, b) :: rest, lo, hi, x => by
    simp only [insertGo]
    split
    · simp only [List.mem_cons]
      constructor
      · rintro ⟨p, rfl | rfl | hp, h1, h2⟩
        · exact .inl ⟨h1, h2⟩
        · exact .inr ⟨(a, b), .inl rfl, h1, h2⟩
        · exact .inr ⟨p, .inr hp, h1, h2⟩
      · rintro (⟨h1, h2⟩ | ⟨p, rfl | hp, h1, h2⟩)
        · exact ⟨(lo, hi), .inl rfl, h1, h2⟩
        · exact ⟨(a, b), .inr (.inl rfl), h1, h2⟩
        · exact ⟨p, .inr (.inr hp), h1, h2⟩
    · split
      · have hcons : (∃ p ∈ (a, b) :: insertGo rest lo hi, p.1 ≤ x ∧ x < p.2) ↔
            (a ≤ x ∧ x < b) ∨ ∃ p ∈ insertGo rest lo hi, p.1 ≤ x ∧ x < p.2 := by
          simp
        rw [hcons, contains_insert_go rest lo hi x]
        simp only [List.mem_cons]
        constructor
        · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨p, hp, h1, h2⟩)
          · exact .inr ⟨(a, b), .inl rfl, h1, h2⟩
          · exact .inl ⟨h1, h2⟩
          · exact .inr ⟨p, .inr hp, h1, h2⟩
        · rintro (⟨h1, h2⟩ | ⟨p, rfl | hp, h1, h2⟩)
          · exact .inr (.inl ⟨h1, h2⟩)
          · exact .inl ⟨h1, h2⟩
          · exact .inr (.inr ⟨p, hp, h1, h2⟩)
      · rename_i h1 h2
        rw [contains_insert_go rest (min lo a) (max hi b) x]
        simp only [List.mem_cons]
        constructor
        · rintro (⟨h3, h4⟩ | ⟨p, hp, h3, h4⟩)
          · by_cases hxa : a ≤ x ∧ x < b
            · exact .inr ⟨(a, b), .inl rfl, hxa⟩
            · exact .inl (by omega)
          · exact .inr ⟨p, .inr hp, h3, h4⟩
        · rintro (⟨h3, h4⟩ | ⟨p, rfl | hp, h3, h4⟩)
          · exact .inl (by omega)
          · exact .inl (by omega)
          · exact .inr ⟨p, hp, h3, h4⟩

theorem contains_insert {rs : ByteRanges} {lo hi x : Nat} :
    Contains (rs.insert lo hi) x ↔ (lo ≤ x ∧ x < hi) ∨ Contains rs x := by
  unfold Contains ByteRanges.insert
  dsimp only
  split
  · exact contains_insert_go rs.intervals lo hi x
  · rename_i h
    constructor
    · exact .inr
    · rintro (⟨h1, h2⟩ | hx)
      · omega
      · exact hx

private theorem WFFrom.not_contains_lt {k : Nat} {rs : List (Nat × Nat)} {x : Nat}
    (h : WFFrom k rs) (hx : x < k) : ¬ ∃ p ∈ rs, p.1 ≤ x ∧ x < p.2 := by
  induction h with
  | nil => rintro ⟨_, hm, _⟩; cases hm
  | cons ha hab hrest ih =>
    rintro ⟨p, hp, h1, h2⟩
    rcases List.mem_cons.1 hp with rfl | hp
    · omega
    · exact ih (by omega) ⟨p, hp, h1, h2⟩

private theorem WFFrom.exists_mem_covering {k : Nat} {rs : List (Nat × Nat)} {lo hi : Nat}
    (h : WFFrom k rs) (hlt : lo < hi)
    (hc : ∀ x, lo ≤ x → x < hi → ∃ p ∈ rs, p.1 ≤ x ∧ x < p.2) :
    ∃ p ∈ rs, p.1 ≤ lo ∧ hi ≤ p.2 := by
  induction h with
  | nil =>
    obtain ⟨_, hm, _⟩ := hc lo (Nat.le_refl _) hlt
    cases hm
  | @cons k a b rest ha hab hrest ih =>
    by_cases hlob : lo < b
    · obtain ⟨p, hp, hp1, hp2⟩ := hc lo (Nat.le_refl _) hlt
      rcases List.mem_cons.1 hp with rfl | hp
      · refine ⟨(a, b), List.mem_cons_self, hp1, ?_⟩
        apply Classical.byContradiction
        intro hbh
        obtain ⟨q, hq, hq1, hq2⟩ := hc b (by omega) (by omega)
        rcases List.mem_cons.1 hq with rfl | hq
        · omega
        · exact hrest.not_contains_lt (by omega) ⟨q, hq, hq1, hq2⟩
      · exact absurd ⟨p, hp, hp1, hp2⟩ (hrest.not_contains_lt (by omega))
    · have hrest_c : ∀ x, lo ≤ x → x < hi → ∃ p ∈ rest, p.1 ≤ x ∧ x < p.2 := by
        intro x hx1 hx2
        obtain ⟨p, hp, hp1, hp2⟩ := hc x hx1 hx2
        rcases List.mem_cons.1 hp with rfl | hp
        · omega
        · exact ⟨p, hp, hp1, hp2⟩
      obtain ⟨p, hp, h1, h2⟩ := ih hrest_c
      exact ⟨p, List.mem_cons_of_mem _ hp, h1, h2⟩

/-- **Exact range coverage.** A well-formed range set reports `covers lo hi = true` if and only if
every byte in `[lo, hi)` has been written. -/
theorem covers_iff {rs : ByteRanges} {lo hi : Nat} (h : WF rs) :
    rs.covers lo hi = true ↔ ∀ x, lo ≤ x → x < hi → Contains rs x := by
  simp only [covers, Contains, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true, Bool.and_eq_true]
  constructor
  · rintro (hle | ⟨p, hp, h1, h2⟩) x hx1 hx2
    · omega
    · exact ⟨p, hp, by omega, by omega⟩
  · intro hc
    by_cases hle : hi ≤ lo
    · exact .inl hle
    · exact .inr (h.exists_mem_covering (by omega) hc)

theorem empty_not_covers {lo hi : Nat} (h : lo < hi) : ByteRanges.empty.covers lo hi = false := by
  simp [covers, empty, show ¬ hi ≤ lo by omega]

theorem covers_insert_self {rs : ByteRanges} {lo hi : Nat} (h : WF rs) :
    (rs.insert lo hi).covers lo hi = true :=
  (covers_iff h.insert).2 fun _ h1 h2 => contains_insert.2 (.inl ⟨h1, h2⟩)

theorem covers_sub {rs : ByteRanges} {lo hi a b : Nat}
    (hc : rs.covers lo hi = true) (h1 : lo ≤ a) (h2 : b ≤ hi) : rs.covers a b = true := by
  simp only [covers, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true, Bool.and_eq_true] at hc ⊢
  rcases hc with hle | ⟨p, hp, hp1, hp2⟩
  · exact .inl (by omega)
  · exact .inr ⟨p, hp, by omega, by omega⟩

end ByteRanges

end LRHI
