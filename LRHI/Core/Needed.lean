module

public import LRHI.Core.Exact
public import LRHI.Core.Queues
import all LRHI.Core.Exact
import all LRHI.Core.Queues

/-!
# Barrier minimality in the per-queue model

`LRHI/Core/Exact.lean` proves barrier minimality for valid steps and `Race.Exact` cells, with an
exception for handing back an untouched window image. `Cell.Scoped` ensures the barrier scopes fit
the layouts. Here we establish these properties for `Run` in `LRHI/Core/Queues.lean`.

- The cells of every queue say exactly what has to wait (`Run.exact`).
- The cells that a queue may use are scoped (`Run.scoped`).
- `Run.minimal` and `Run.barriers_permitted` apply these results to the next submission.
  `Run.release_minimal` and `Run.release_barriers_permitted` cover texture transfers.

The proofs use two additional assumptions about the history.

- `Queues.StepsValid`: every step does something to each of its cells, and only what the layout permits.
  `releaseStep_valid` and `presentStep_valid` cover the steps that the model adds. The caller must
  supply valid command steps.
- `Queues.WindowsFit` requires acquired images to start in `.undefined` or `.present`. Only `Run.scoped`
  and the two theorems about permitted barriers need this.

A barrier is needed as far as the queue that runs it can tell, as in `LRHI/Core/Exact.lean`. The semaphores between
the queues can order more than that.
-/

@[expose] public section

namespace LRHI

open Race

variable {κ α : Type} [BEq κ] [LawfulBEq κ] [Hashable κ] [LawfulHashable κ]

/-! ## Steps that the library makes -/

/-- **Giving cells away is a valid step.** -/
theorem releaseStep_valid (payload : α) (keys : List κ) : (releaseStep payload keys).valid = true :=
  Step.valid_iff.2 fun (_, _) hx =>
    (Queues.mem_releaseStep.1 hx).2 ▸ (by decide : Access.valid ⟨Use.handover, .common⟩ = true)

omit [BEq κ] [LawfulBEq κ] [Hashable κ] [LawfulHashable κ] in
/-- **Ending a frame is a valid step.** -/
theorem presentStep_valid (nop : α) (k : κ) : (presentStep nop k).valid = true := by
  rw [Step.valid_iff]
  simp only [presentStep, List.mem_singleton, forall_eq]
  decide

namespace Queues

/-! ## What is asked of a history -/

/-- Every step that was submitted is valid. -/
def StepsValid (h : List (Act κ α)) : Prop :=
  ∀ s, .submit s ∈ h → ∀ st, .step st ∈ s.ops → st.valid = true

/-- The system has given out images of windows only in the layouts that `Cell.Scoped.acquired` allows. -/
def WindowsFit (h : List (Act κ α)) : Prop :=
  ∀ k layout, .acquire k layout ∈ h → layout = .undefined ∨ layout = .present

variable {exclusive : κ → Bool} {t : Tracker κ} {h : List (Act κ α)}

omit [BEq κ] [LawfulBEq κ] [Hashable κ] [LawfulHashable κ] in
private theorem StepsValid.tail {a : Act κ α} (H : StepsValid (a :: h)) : StepsValid h :=
  fun s hs => H s (.tail _ hs)

omit [BEq κ] [LawfulBEq κ] [Hashable κ] [LawfulHashable κ] in
private theorem WindowsFit.tail {a : Act κ α} (H : WindowsFit (a :: h)) : WindowsFit h :=
  fun k layout hk => H k layout (.tail _ hk)

omit [BEq κ] [LawfulBEq κ] [Hashable κ] [LawfulHashable κ] in
private theorem stepsValid_cons {s : Submission κ α} : StepsValid (.submit s :: h) ↔
    (∀ st, .step st ∈ s.ops → st.valid = true) ∧ StepsValid h := by
  simp [StepsValid]

/-- **A submission keeps the history valid** if its steps are valid, and only then. -/
theorem stepsValid_submit {ex : κ → Bool} {g : Grouping} {q : Queue} {steps : List (Step κ α)} :
    StepsValid (.submit (t.submit ex g q steps).1 :: h) ↔
      (∀ st ∈ steps, st.valid = true) ∧ StepsValid h := by
  rw [stepsValid_cons]
  refine and_congr (forall_congr' fun st => imp_congr ?_ Iff.rfl) Iff.rfl
  refine Iff.trans ?_ (t.submit_steps ex g q steps ▸ List.mem_filterMap).symm
  refine ⟨fun h => ⟨_, h, rfl⟩, fun ⟨op, h, he⟩ => ?_⟩
  cases op <;> cases he
  exact h

/-- **A release always keeps the history valid.** -/
theorem stepsValid_release {g : Grouping} {payload : α} {source target : Queue} {keys : List κ} :
    StepsValid (.submit (t.release g payload source target keys).1 :: h) ↔ StepsValid h := by
  have := stepsValid_submit (t := t) (ex := fun _ => true) (g := g) (q := source)
    (steps := [releaseStep payload keys]) (h := h)
  rw [stepsValid_cons] at this ⊢
  exact this.trans (by simp [releaseStep_valid])

/-! ## Proofs -/

omit [LawfulBEq κ] [Hashable κ] [LawfulHashable κ] in
private theorem known_renew (q : Queue) (j k : κ) :
    known q k (.renew j :: h) = if j == k then [] else known q k h := by
  simp only [known, past, start]; split <;> rfl

omit [LawfulBEq κ] [Hashable κ] [LawfulHashable κ] in
private theorem known_acquire (q : Queue) (j k : κ) (layout : Layout) : known q k (.acquire j layout :: h) =
    if j == k then [if q = .graphics then acquisition layout else arrival layout] else known q k h := by
  simp only [known, past, start]; split <;> rfl

/-- What a submission on `q` adds to the history of a cell on each queue. -/
private theorem known_submit (t : Tracker κ) (ex : κ → Bool) (g : Grouping) (q : Queue) (steps : List (Step κ α))
    (p : Queue) (k : κ) :
    let s := (t.submit ex g q steps).1
    known p k (.submit s :: h) = if p = q then (trace k s.ops).reverse ++ known q k h
      else if (trace k s.ops).any Event.isWrite then
        [arrival ((planGrouped g (t.cells.get q) steps).2.get k).layout]
      else known p k h := by
  intro s
  obtain ⟨hops, hstamp, _⟩ := submit_parts t ex g q steps
  have hq : s.queue = q := by rw [hstamp]; exact Stamp.next_queue ..
  have hk : known p k (.submit s :: h) = (entries q s.value (trace k s.ops)).foldr (see p) (known p k h) := by
    rw [known, past, List.foldr_append, hq]; rfl
  rw [hk]
  split
  · rename_i hp; subst hp; exact see_own ..
  · rename_i hp; exact see_other (Ne.symm hp) _ _ (hops ▸ run_planned g _ steps k)

/-- A submission leaves each queue as exact as it was. -/
private theorem submit_known (E : ∀ p, Exact (fun k => known p k h) (t.cells.get p)) (ex : κ → Bool) (g : Grouping)
    (q : Queue) {steps : List (Step κ α)} (valid : ∀ st ∈ steps, st.valid = true) (p : Queue) (k : κ) :
    Race.Known (known p k (.submit (t.submit ex g q steps).1 :: h))
      (((t.submit ex g q steps).2.cells.get p).get k) := by
  obtain ⟨hops, _, _, hcells, _⟩ := submit_parts t ex g q steps
  rw [known_submit, hcells]
  split
  · rw [hops]; exact (planGrouped_exact g (E q) valid).known k
  · split
    · simpa [Cells.get_insert] using (exact_empty.receive k _).known k
    · exact (E p).known k

/-- What was written to a shared cell is in the layout of buffers, so another queue may wait for it. -/
private theorem shared_scoped (g : Grouping) (s : Cells κ) {steps : List (Step κ α)} (fits : Fits exclusive steps)
    {k : κ} (shared : exclusive k = false) (hw : (trace k (planGrouped g s steps).1).any Event.isWrite = true) :
    (Cell.received ((planGrouped g s steps).2.get k).layout).Scoped := by
  refine .received (.inl (layout_eq (fun e he _ => ?_) (run_planned g s steps k) (.inr hw)))
  obtain ⟨st, hst, a, ha, h⟩ := of_mem_trace he
  have hl := fits st hst _ ha
  simp only [shared, Bool.false_eq_true, ite_false] at hl
  rcases h with rfl | ⟨b, rfl, hb⟩
  · exact hl
  · exact hb.trans hl

private theorem release_ops (t : Tracker κ) (g : Grouping) (payload : α) (source target : Queue) (keys : List κ) :
    (t.release g payload source target keys).1.ops =
      (planGrouped g (t.cells.get source) [releaseStep payload keys]).1 :=
  (submit_parts t (fun _ => true) g source [releaseStep payload keys]).1

end Queues

/-! ## Results -/

section Results

open Queues

variable {exclusive : κ → Bool} {t : Tracker κ} {h : List (Act κ α)}

/-- **Every queue knows exactly what has to wait.** In every state that a device can reach with valid steps, the
cells of each queue are `Race.Exact` for the history that the queue has of them. So the theorems of
`LRHI/Core/Exact.lean` hold for whatever it plans next. -/
theorem Run.exact (r : Run exclusive t h) (valid : StepsValid h) (q : Queue) :
    Exact (fun k => known q k h) (t.cells.get q) := by
  induction r generalizing q with
  | empty =>
    rw [show ({} : Tracker κ).cells.get q = {} from PerQueue.get_build _ q]
    exact exact_empty
  | @create t h j layout _ _ ih =>
    rw [show (t.create j layout).cells.get q = _ from PerQueue.get_map ..]
    simpa only [known_renew] using (ih valid.tail q).create j layout
  | @erase t h j _ ih =>
    rw [show (t.erase j).cells.get q = _ from PerQueue.get_map ..]
    simpa only [known_renew] using (ih valid.tail q).erase j
  | @acquire t h j layout _ _ ih =>
    rw [show (t.acquire j layout).cells.get q = _ from PerQueue.get_map ..]
    simp only [known_acquire]
    split
    · exact (ih valid.tail q).acquire j layout
    · exact (ih valid.tail q).receive j layout
  | submit g r fits owned ih =>
    obtain ⟨h1, h2⟩ := stepsValid_submit.1 valid
    exact ⟨(r.submit g fits owned).raceFree.1 q, submit_known (ih h2) _ g _ h1 q⟩
  | @release t h source _ keys g payload r ne held ih =>
    refine ⟨(r.release g payload ne held).raceFree.1 q, fun k => ?_⟩
    have := submit_known (ih valid.tail) (fun _ => true) g source (steps := [releaseStep payload keys])
      (by simp [releaseStep_valid]) q k
    unfold known at this ⊢
    exact this

/-- **The cells that a queue may use are scoped**: whatever the next barrier has to wait for, it may name. A queue
may use what is shared, what it owns or is about to acquire, and exclusive cells that nobody owns. This is
`Tracker.Owned` for one cell.

Nothing more is asked of a cell that nobody owns. The first queue that uses it becomes the owner, so nothing has
happened to it yet. A queue also has cells for the textures of others, and these need not be scoped: no barrier from
the layout of a color target may wait for another queue. -/
theorem Run.scoped (r : Run exclusive t h) (valid : StepsValid h) (windows : WindowsFit h) {q : Queue} {k : κ}
    (may : exclusive k = true → ∀ p, (t.track k).owner.holder = some p → p = q) :
    ((t.cells.get q).get k).Scoped := by
  induction r generalizing q with
  | empty =>
    rw [show ({} : Tracker κ).cells.get q = {} from PerQueue.get_build _ q]
    simpa [Cells.get] using Cell.Scoped.fresh .undefined
  | @create t h j layout _ _ ih =>
    rw [show (t.create j layout).track k = _ from tracks_get_erase ..] at may
    rw [show (t.create j layout).cells.get q = _ from PerQueue.get_map .., Cells.get_insert]
    split
    · exact .fresh layout
    · rename_i hj; rw [ite_eq_right hj] at may; exact ih valid.tail windows.tail may
  | @erase t h j _ ih =>
    rw [show (t.erase j).track k = _ from tracks_get_erase ..] at may
    rw [show (t.erase j).cells.get q = _ from PerQueue.get_map .., cells_get_erase]
    split
    · exact .fresh .undefined
    · rename_i hj; rw [ite_eq_right hj] at may; exact ih valid.tail windows.tail may
  | @acquire t h j layout _ ex ih =>
    rw [show (t.acquire j layout).track k = _ from tracks_get_insert ..] at may
    rw [show (t.acquire j layout).cells.get q = _ from PerQueue.get_map .., Cells.get_insert]
    split
    · rename_i hj
      rw [ite_eq_left hj] at may
      rw [ite_eq_left (may (beq_iff_eq.1 hj ▸ ex) _ rfl).symm]
      exact .acquired (windows j layout (.head _))
    · rename_i hj; rw [ite_eq_right hj] at may; exact ih valid.tail windows.tail may
  | @submit t h p steps g _ fits owned ih =>
    obtain ⟨hops, _, _, hcells, _⟩ := submit_parts t exclusive g p steps
    have may := fun hk => submit_owner exclusive g p steps hk ▸ may hk
    by_cases he : trace k (t.submit exclusive g p steps).1.ops = []
    · rw [submit_untouched he]
      exact ih valid.tail windows.tail fun hk => by simpa only [he, ite_true] using may hk
    · simp only [he, ite_false] at may
      rw [hcells]
      split
      · exact planGrouped_scoped g (stepsValid_submit.1 valid).1
          (ih valid.tail windows.tail fun hk => owned_trace owned g hk (hops ▸ he))
      · rename_i hp
        have shared : exclusive k = false := Bool.eq_false_iff.2 fun hk => hp (may hk p rfl).symm
        split
        · rename_i hw; exact shared_scoped g _ fits shared (hops ▸ hw)
        · exact ih valid.tail windows.tail (by simp [shared])
  | @release t h source target keys g payload r ne held ih =>
    rw [release_owner] at may
    by_cases hm : k ∈ keys
    · rw [ite_eq_left hm] at may
      obtain rfl := may (held k hm).1 _ rfl
      rw [(r.release g payload ne held).moving_received (held k hm).1 (by rw [release_owner, ite_eq_left hm])]
      exact .received (.inr rfl)
    · obtain ⟨_, _, _, h1, _, _, _, h2⟩ := release_parts t g payload source target keys
      rw [ite_eq_right hm] at may
      rw [h1, submit_untouched (Classical.not_not.1 fun h => hm ((h2 k).1 h))]
      exact ih valid.tail windows.tail may

/-- **No barrier of a submission can be left out**, whatever the device did before and on whatever queue. Leave out
any of them, alone or with others: an access to its cell races, or finds the wrong layout, as far as the queue can
tell. The one exception is an image of a window that is handed back untouched (`Race.HandsBack`).

The submission need not obey `Fits` or `Tracker.Owned`. It has to if the state after it should be one of a `Run`. -/
theorem Run.minimal (r : Run exclusive t h) (valid : StepsValid h) (g : Grouping) {q : Queue}
    {steps : List (Step κ α)} (hp : ∀ st ∈ steps, st.valid = true) {drop : Nat → Bool} {n : Nat} {k : κ}
    {b : Barrier} (hn : (issued (t.submit exclusive g q steps).1.ops)[n]? = some (k, b)) (hd : drop n = true)
    (hb : ¬ HandsBack (known q k h) b) :
    ¬ Legal (known q k h) ((t.cells.get q).get k).layout
      (trace k (without drop (t.submit exclusive g q steps).1.ops)) := by
  rw [(submit_parts t exclusive g q steps).1] at hn ⊢
  exact planGrouped_minimal g (r.exact valid q) hp hn hd hb

/-- **No barrier of a release can be left out**, without an exception: a release leaves nothing in the layout for
presenting. -/
theorem Run.release_minimal (r : Run exclusive t h) (valid : StepsValid h) (g : Grouping) {payload : α}
    {source target : Queue} {keys : List κ} {drop : Nat → Bool} {n : Nat} {k : κ} {b : Barrier}
    (hn : (issued (t.release g payload source target keys).1.ops)[n]? = some (k, b)) (hd : drop n = true) :
    ¬ Legal (known source k h) ((t.cells.get source).get k).layout
      (trace k (without drop (t.release g payload source target keys).1.ops)) := by
  rw [release_ops] at hn ⊢
  refine planGrouped_minimal g (r.exact valid source) (by simp [releaseStep_valid]) hn hd fun hb => ?_
  obtain ⟨st, hst, a, ha, h⟩ := of_mem_trace (LRHI.mem_trace (List.mem_of_getElem? hn))
  rw [List.mem_singleton.1 hst] at ha
  obtain ⟨_, rfl⟩ := mem_releaseStep.1 ha
  rcases h with h | ⟨_, h, hl⟩ <;> cases h
  rw [hb.2.2] at hl
  cases hl

/-- **A device asks only for barriers that the native rules permit.** Every barrier of a submission names only uses
that its layouts permit, and keeps the contents. For this the queue has to own the exclusive cells that it uses, as
in a `Run`. -/
theorem Run.barriers_permitted (r : Run exclusive t h) (valid : StepsValid h) (windows : WindowsFit h) (g : Grouping)
    {q : Queue} {steps : List (Step κ α)} (hp : ∀ st ∈ steps, st.valid = true) (owned : t.Owned exclusive q steps) :
    ∀ x ∈ issued (t.submit exclusive g q steps).1.ops, x.2.Permitted := by
  rw [(submit_parts t exclusive g q steps).1]
  refine planGrouped_barriers_permitted g (fun k hk => r.scoped valid windows fun hx => ?_) hp
  obtain ⟨st, hst, hk⟩ := hk
  obtain ⟨x, hm, rfl⟩ := List.mem_map.1 hk
  exact owned st hst x hm hx

/-- **The same holds for a release** of cells that the queue owns. -/
theorem Run.release_barriers_permitted (r : Run exclusive t h) (valid : StepsValid h) (windows : WindowsFit h)
    (g : Grouping) {payload : α} {source target : Queue} {keys : List κ}
    (held : ∀ k ∈ keys, exclusive k = true ∧ (t.track k).owner.holder = some source) :
    ∀ x ∈ issued (t.release g payload source target keys).1.ops, x.2.Permitted := by
  rw [release_ops, ← (submit_parts t exclusive g source [releaseStep payload keys]).1]
  exact r.barriers_permitted valid windows g (by simp [releaseStep_valid]) fun st hst p hp _ =>
    release_owned held st hst p hp rfl

end Results

end LRHI
