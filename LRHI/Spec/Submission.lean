module

public import LRHI.Core.Queues
public import LRHI.Temporal.Reach
import all LRHI.Core.Queues

/-!
# What the tracker says, and what the GPU has

Does what the device keeps about its resources stay true when it submits again and again, and when
a native call fails? The planner starts from there, so a wrong layout in it means a wrong barrier.

The state pairs the per-queue `Tracker` with the history of accepted submissions. `Tracker.schedule`
may first submit texture handovers on other queues. `Refused` models a failure after any accepted
prefix. These proofs concern the tracker model. `LRHI.Device` uses a shared cell map and publishes
completion in device-wide point order.

We trust that a native submission that throws has left nothing on its queue. A shim for which that is not certain
has to give up the device, and then every later submission throws as well.

`realLayout` replays the history alone. It never looks at the tracker, so `layouts_real` says something:
the two agree. At the end are some ways to do this wrong, and what each of them leads to.
-/

@[expose] public section

namespace LRHI

open Race

variable {κ α : Type} [BEq κ] [LawfulBEq κ] [Hashable κ] [LawfulHashable κ]

namespace Queues

/-! ## The layout that a texture really has -/

/-- The layout after an event. `none` means that the event is about another layout than the texture has.
A barrier from `undefined` would be legal at any time, but it gives up the contents, so it has to fit too. -/
def layoutStep (layout : Layout) : Event → Option Layout
  | .access a => if a.uses = 0#32 ∨ a.layout = layout then some layout else none
  | .barrier b => if b.old = layout then some b.new else none

/-- The layout after a list of events, the oldest first. -/
def layoutTrace (layout : Layout) : List Event → Option Layout
  | [] => some layout
  | e :: es => (layoutStep layout e).bind (layoutTrace · es)

/-- The layout that the GPU has given to a texture, from what the queues have accepted and nothing else. -/
def realLayout (k : κ) : List (Act κ α) → Option Layout
  | [] => some .undefined
  | .submit s :: h => (realLayout k h).bind (layoutTrace · (trace k s.ops))
  | .renew j :: h => if j == k then some .undefined else realLayout k h
  | .acquire j layout :: h => if j == k then some layout else realLayout k h

/-- What the hazard rules accept fits the layout, and they know the layout after it. -/
private theorem layoutTrace_run {es : List Event} : ∀ {c c' : Cell}, runTrace c es = some c' →
    layoutTrace c.layout es = some c'.layout := by
  induction es with
  | nil => intro c c' h; cases h; rfl
  | cons e es ih =>
    intro c c' h
    obtain ⟨c1, h1, h2⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨hl, _, _, ha, hb⟩ := apply_spec h1
    have : layoutStep c.layout e = some c1.layout := by
      cases e with
      | access a =>
        have h0 : a.uses = 0#32 ∨ a.layout = c.layout :=
          (Classical.em (a.uses = 0#32)).imp id (ha a rfl)
        rw [layoutStep, ite_eq_left h0, hl]
        split
        · rename_i hw
          refine congrArg some (h0.resolve_left fun hu => ?_).symm
          simp [Event.isWrite, UseSet.writes, hu] at hw
        · rfl
      | barrier b =>
        rw [layoutStep, ite_eq_left (hb b rfl).1, hl]
        split
        · rfl
        · rename_i hw
          have : b.old = b.new := by simpa [Event.isWrite] using hw
          rw [← this, (hb b rfl).1]
    rw [layoutTrace, this]
    exact ih h2

/-- Whether the queue may use the cell now: it has it, or it is about to get it, or nobody has it. -/
def MayUse (t : Tracker κ) (q : Queue) (k : κ) : Prop :=
  (t.track k).owner = .nobody ∨ (t.track k).owner.holder = some q

/-- The replay of the history finds no wrong layout, and every queue that may use a texture knows where it
ends. -/
def LayoutsReal (exclusive : κ → Bool) (t : Tracker κ) (h : List (Act κ α)) : Prop :=
  ∀ k, exclusive k = true → ∃ layout, realLayout k h = some layout ∧
    ∀ q, MayUse t q k → ((t.cells.get q).get k).layout = layout

end Queues

section Layouts

open Queues

variable {exclusive : κ → Bool} {t : Tracker κ} {h : List (Act κ α)}

/-- One submission of a queue that may use the cells that it uses. -/
private theorem submit_layout {ex : κ → Bool} {q : Queue} {steps : List (Step κ α)} {k : κ}
    {layout : Layout} (g : Grouping) (hk : ex k = true) (owned : t.Owned ex q steps)
    (hr : realLayout k h = some layout) (ht : ∀ q, MayUse t q k → ((t.cells.get q).get k).layout = layout) :
    let s := (t.submit ex g q steps).1
    let t' := (t.submit ex g q steps).2
    ∃ layout', realLayout k (.submit s :: h) = some layout' ∧
      (trace k s.ops = [] → layout' = layout) ∧
      (trace k s.ops ≠ [] → ((t'.cells.get q).get k).layout = layout') ∧
      ∀ p, MayUse t' p k → ((t'.cells.get p).get k).layout = layout' := by
  obtain ⟨hops, _, _, hcells, _⟩ := submit_parts t ex g q steps
  by_cases he : trace k (t.submit ex g q steps).1.ops = []
  · refine ⟨layout, by simp [realLayout, hr, he, layoutTrace], fun _ => rfl, fun h => absurd he h, ?_⟩
    intro p hp
    rw [submit_untouched he]
    refine ht p ?_
    rwa [MayUse, submit_owner _ _ _ _ hk, ite_eq_left he] at hp
  · have hq : ((t.cells.get q).get k).layout = layout := by
      refine ht q ?_
      cases ho : (t.track k).owner.holder with
      | none =>
        refine .inl ?_
        cases hw : (t.track k).owner <;> rw [hw] at ho <;> first | rfl | cases ho
      | some r => rw [owned_trace owned g hk (hops ▸ he) r ho] at ho; exact .inr ho
    have hrun := layoutTrace_run (run_planned g (t.cells.get q) steps k)
    rw [← hops, hq] at hrun
    refine ⟨_, by rw [realLayout, hr]; exact hrun, fun h => absurd h he, fun _ => ?_, fun p hp => ?_⟩
    · rw [hcells, ite_eq_left rfl]
    · rw [MayUse, submit_owner _ _ _ _ hk, ite_eq_right he] at hp
      rcases hp with hp | hp
      · cases hp
      · cases hp; rw [hcells, ite_eq_left rfl]

/-- **The layouts that the tracker knows are real.** In every state that a device can reach, the barriers
and accesses of all submissions so far fit the layout that the texture had at that time. The queue that may
use it next knows the layout that it has now, so this holds for the next submission as well. -/
theorem Run.layoutsReal (r : Run exclusive t h) : LayoutsReal exclusive t h := by
  intro k hk
  induction r with
  | empty => exact ⟨_, rfl, fun q _ => by simp [Cells.get, PerQueue.get_build]; rfl⟩
  | @create t h j layout _ shared ih =>
    obtain ⟨l, h1, h2⟩ := ih
    have hj : (j == k) = false := by
      rw [Bool.eq_false_iff]; intro h; rw [beq_iff_eq.1 h, hk] at shared; cases shared
    refine ⟨l, by rw [realLayout, hj]; exact h1, fun q hq => ?_⟩
    rw [MayUse, show (t.create j layout).track k = _ from tracks_get_erase .., hj] at hq
    rw [show (t.create j layout).cells.get q = (t.cells.get q).insert j (.fresh layout) from
      PerQueue.get_map .., Cells.get_insert, hj]
    exact h2 q hq
  | @erase t h j _ ih =>
    obtain ⟨l, h1, h2⟩ := ih
    by_cases hj : (j == k) = true
    · refine ⟨_, by rw [realLayout, ite_eq_left hj], fun q _ => ?_⟩
      rw [show (t.erase j).cells.get q = (t.cells.get q).erase j from PerQueue.get_map ..,
        cells_get_erase, ite_eq_left hj]
      rfl
    · refine ⟨l, by rw [realLayout, ite_eq_right hj, h1], fun q hq => ?_⟩
      rw [MayUse, show (t.erase j).track k = _ from tracks_get_erase .., ite_eq_right hj] at hq
      rw [show (t.erase j).cells.get q = (t.cells.get q).erase j from PerQueue.get_map ..,
        cells_get_erase, ite_eq_right hj]
      exact h2 q hq
  | @acquire t h j layout _ _ ih =>
    obtain ⟨l, h1, h2⟩ := ih
    have hcell (q : Queue) : (t.acquire j layout).cells.get q = (t.cells.get q).insert j
        (if q = .graphics then .acquired layout else .received layout) := PerQueue.get_map ..
    by_cases hj : (j == k) = true
    · refine ⟨_, by rw [realLayout, ite_eq_left hj], fun q _ => ?_⟩
      rw [hcell, Cells.get_insert, ite_eq_left hj]
      split <;> rfl
    · refine ⟨l, by rw [realLayout, ite_eq_right hj, h1], fun q hq => ?_⟩
      rw [MayUse, show (t.acquire j layout).track k = _ from tracks_get_insert .., ite_eq_right hj] at hq
      rw [hcell, Cells.get_insert, ite_eq_right hj]
      exact h2 q hq
  | @submit t h q steps g r fits owned ih =>
    obtain ⟨l, h1, h2⟩ := ih
    obtain ⟨l', h3, _, _, h4⟩ := submit_layout g hk owned h1 h2
    exact ⟨l', h3, h4⟩
  | @release t h source target keys g payload r ne held ih =>
    obtain ⟨l, h1, h2⟩ := ih
    obtain ⟨l', h3, h4, h5, h6⟩ := submit_layout (ex := fun _ => true) g rfl (release_owned held) h1 h2
    obtain ⟨_, hops, _, hcells, _, _, _, hused⟩ := release_parts t g payload source target keys
    refine ⟨l', by rw [realLayout, hops]; exact h3, fun q hq => ?_⟩
    rw [hcells]
    rw [MayUse, release_owner] at hq
    split at hq
    · rename_i hm
      -- The queue that gets the cell knows the layout in which it was left.
      rcases hq with hq | hq <;> cases hq
      have hne := (hused k).2 hm
      obtain ⟨sops, _, _, scells, _⟩ := submit_parts t (fun _ => true) g source [releaseStep payload keys]
      have hw : (trace k (t.submit (fun _ => true) g source [releaseStep payload keys]).1.ops).any
          Event.isWrite = true := by
        refine List.any_eq_true.2 ⟨.access ⟨Use.handover, .common⟩, ?_, by decide⟩
        rw [sops]
        exact mem_trace g _ (List.mem_singleton.2 rfl) (mem_releaseStep.2 ⟨hm, rfl⟩)
      have h5 := h5 hne
      rw [scells, ite_eq_left rfl] at h5
      rw [scells, ite_eq_right (Ne.symm ne), ite_eq_left hw]
      exact h5
    · rename_i hm
      refine h6 q ?_
      rw [MayUse, submit_owner _ _ _ _ rfl, ite_eq_left (Classical.not_not.1 fun h => hm ((hused k).1 h))]
      exact hq

/-- Any part of the handovers, from the first one on, belongs to a run. The device stops there if a queue
refuses the next one. -/
theorem Run.handOver_take (r : Run exclusive t h) (g : Grouping) (nop : α) (q : Queue)
    (steps : List (Step κ α)) (n : Nat) :
    let (first, t') := t.handOver g nop q ((t.handovers exclusive q steps).take n)
    Run exclusive t' (first.reverse.map .submit ++ h) := by
  obtain ⟨h1, h2, _⟩ := handovers_spec t exclusive q steps
  exact (handOver_spec g nop q _ r (h1.sublist (List.take_sublist _ _))
    fun p hp => h2 p (List.mem_of_mem_take hp)).1

end Layouts

namespace Spec.Submission

open Temporal Queues

/-! ## The protocol -/

structure State (κ α : Type) [BEq κ] [Hashable κ] where
  /-- What the device keeps. -/
  tracker : Tracker κ := {}
  /-- What the queues have accepted, and which resources came and went. The newest comes first. -/
  history : List (Act κ α) := []

/-- The state once the queues have accepted these submissions. The device stores the tracker after each of them, and
`Refused` has the states in between. -/
def State.after (s : State κ α) (submissions : List (Submission κ α) × Tracker κ) : State κ α :=
  ⟨submissions.2, submissions.1.reverse.map .submit ++ s.history⟩

inductive Create (exclusive : κ → Bool) : State κ α → State κ α → Prop where
  | buffer (s) (k : κ) (layout : Layout) (shared : exclusive k = false) :
      Create exclusive s ⟨s.tracker.create k layout, .renew k :: s.history⟩
  /-- An image of a window. A texture needs nothing. -/
  | image (s) (k : κ) (layout : Layout) (ex : exclusive k = true) :
      Create exclusive s ⟨s.tracker.acquire k layout, .acquire k layout :: s.history⟩

inductive Destroy : State κ α → State κ α → Prop where
  | mk (s) (k : κ) : Destroy s ⟨s.tracker.erase k, .renew k :: s.history⟩

/-- A successful `Tracker.schedule`, including any handovers before the requested steps. -/
inductive Submit (exclusive : κ → Bool) : State κ α → State κ α → Prop where
  | mk (s) (g : Grouping) (nop : α) (q : Queue) (steps : List (Step κ α)) (fits : Fits exclusive steps) :
      Submit exclusive s (s.after (s.tracker.schedule exclusive g nop q steps))

/-- A native call fails after `n` handovers. If it is the first one, nothing changes. -/
inductive Refused (exclusive : κ → Bool) : State κ α → State κ α → Prop where
  | mk (s) (g : Grouping) (nop : α) (q : Queue) (steps : List (Step κ α)) (n : Nat) :
      Refused exclusive s
        (s.after (s.tracker.handOver g nop q ((s.tracker.handovers exclusive q steps).take n)))

def Init (s : State κ α) : Prop := s = {}

def Next (exclusive : κ → Bool) (s t : State κ α) : Prop :=
  Create exclusive s t ∨ Destroy s t ∨ Submit exclusive s t ∨ Refused exclusive s t

variable {exclusive : κ → Bool}

theorem run_next {s t : State κ α} (r : Run exclusive s.tracker s.history) (h : Next exclusive s t) :
    Run exclusive t.tracker t.history := by
  rcases h with h | h | h | h
  · cases h with
    | buffer k layout shared => exact r.create layout shared
    | image k layout ex => exact r.acquire layout ex
  · obtain ⟨k⟩ := h; exact r.erase k
  · obtain ⟨g, nop, q, steps, fits⟩ := h; exact r.schedule g nop q fits
  · obtain ⟨g, nop, q, steps, n⟩ := h; exact r.handOver_take g nop q steps n

/-! ## Safety -/

section Safety

variable {b : Behavior (State κ α)}

/-- **Whatever fails, the tracker belongs to what the queues have accepted.** So all theorems about a `Run`
hold at all times: no races, the rules of ownership, exact clocks. -/
theorem always_run (h : Spec Init (Next exclusive) b) :
    (□(now fun s => Run exclusive s.tracker s.history)) b :=
  invariant (fun _ h => by rw [h]; exact .empty) (fun _ _ r h => run_next r h) h

/-- **The tracked layouts are the real ones,** and no submission so far has named a wrong one. -/
theorem layouts_real (h : Spec Init (Next exclusive) b) :
    (□(now fun s => LayoutsReal exclusive s.tracker s.history)) b :=
  fun n => (always_run h n).layoutsReal

/-- **Nothing is refused for a wrong layout.** Whatever comes next, on whatever queue, fits as well. -/
theorem next_fits (h : Spec Init (Next exclusive) b) :
    (□(now fun s => ∀ (g : Grouping) (nop : α) (q : Queue) (steps : List (Step κ α)), Fits exclusive steps →
      ∀ k, exclusive k = true →
        (realLayout k (s.after (s.tracker.schedule exclusive g nop q steps)).history).isSome)) b := by
  intro n g nop q steps fits k hk
  obtain ⟨_, h, _⟩ := ((always_run h n).schedule g nop q fits).layoutsReal k hk
  exact Option.isSome_iff_exists.2 ⟨_, h⟩

end Safety

/-! ## What must not be stored

Each of these takes a rule away, and then the tracker is wrong about a texture. -/

/-- With `wrong` as a further action, some behaviour gets to a state where the tracker is wrong. -/
def Misleads (exclusive : κ → Bool) (wrong : State κ α → State κ α → Prop) : Prop :=
  ∃ b, Spec Init (fun s t => Next exclusive s t ∨ wrong s t) b ∧
    (◇(now fun s => ¬ LayoutsReal exclusive s.tracker s.history)) b

/-- A copy into a texture. -/
def fill (payload : α) (k : κ) : Step κ α := ⟨payload, [(k, ⟨Use.copyDst, .copyDst⟩)], by simp⟩

omit [BEq κ] [Hashable κ] [LawfulHashable κ] [LawfulBEq κ] in
private theorem fits_fill (payload : α) (k : κ) : Fits (fun _ : κ => true) [fill payload k] := by
  intro st hst p hp
  rw [List.mem_singleton.1 hst] at hp
  rw [List.mem_singleton.1 hp]
  simp

/-- After a copy into it, a texture has the layout `copyDst`, and the queue has it. -/
private theorem filled (t : Tracker κ) (g : Grouping) (q : Queue) (payload : α) (k : κ) :
    let t' := (t.submit (fun _ => true) g q [fill payload k]).2
    ((t'.cells.get q).get k).layout = .copyDst ∧ (t'.track k).owner = .held q := by
  obtain ⟨hops, _, _, hcells, _⟩ := submit_parts t (fun _ => true) g q [fill payload k]
  have hmem : Event.access ⟨Use.copyDst, .copyDst⟩ ∈
      trace k (t.submit (fun _ => true) g q [fill payload k]).1.ops := by
    rw [hops]; exact mem_trace g _ (List.mem_singleton.2 rfl) (List.mem_singleton.2 rfl)
  constructor
  · rw [hcells, ite_eq_left rfl]
    have hrun := run_planned g (t.cells.get q) [fill payload k] k
    rw [← hops] at hrun
    refine layout_eq (layout := .copyDst) (fun e he _ => ?_) hrun
      (.inr (List.any_eq_true.2 ⟨_, hmem, by decide⟩))
    rw [hops] at he
    obtain ⟨st, hst, a, ha, h⟩ := of_mem_trace he
    rw [List.mem_singleton.1 hst] at ha
    cases List.mem_singleton.1 ha
    rcases h with rfl | ⟨b, rfl, hb⟩
    · rfl
    · exact hb
  · rw [submit_owner _ _ _ _ rfl, ite_eq_right (List.ne_nil_of_mem hmem)]

omit [LawfulBEq κ] [LawfulHashable κ] in
private theorem owned_new (q : Queue) (steps : List (Step κ α)) :
    ({} : Tracker κ).Owned (fun _ => true) q steps := by
  intro st _ p _ _ r hr
  simp [Tracker.track, Tracks.get, Owner.holder] at hr

/-- The tracker is stored although the queue has refused the submission. -/
inductive StoreRefused (exclusive : κ → Bool) : State κ α → State κ α → Prop where
  | mk (s) (g : Grouping) (q : Queue) (steps : List (Step κ α)) :
      StoreRefused exclusive s ⟨(s.tracker.submit exclusive g q steps).2, s.history⟩

/-- **Store nothing before the queue has accepted.** Otherwise the next barrier starts from a layout that the
texture never got. -/
theorem store_refused_misleads (k : κ) (payload : α) :
    Misleads (fun _ : κ => true) (StoreRefused (α := α) fun _ => true) := by
  have r : Reach Init (fun s t => Next (fun _ => true) s t ∨ StoreRefused (α := α) (fun _ => true) s t) _ :=
    .step (.start rfl) (.inr (.mk {} .perStep .graphics [fill payload k]))
  refine r.behavior fun h => ?_
  obtain ⟨h1, h2⟩ := filled {} .perStep .graphics payload k
  obtain ⟨l, h3, h4⟩ := h k rfl
  cases h3
  have := h4 .graphics (.inr (by rw [h2]; rfl))
  rw [h1] at this; cases this

/-- Two submissions are planned from the same state, and the second one stores its tracker over that of the first.
A frame would do this if it did not read the state again after the caller's part, which may submit. -/
inductive StoreStale (exclusive : κ → Bool) : State κ α → State κ α → Prop where
  | mk (s) (g : Grouping) (q : Queue) (steps₁ steps₂ : List (Step κ α)) :
      StoreStale exclusive s ⟨(s.tracker.submit exclusive g q steps₂).2,
        .submit (s.tracker.submit exclusive g q steps₂).1 ::
          .submit (s.tracker.submit exclusive g q steps₁).1 :: s.history⟩

/-- **Plan from the state after the last submission,** also if that was about other textures. -/
theorem store_stale_misleads (k j : κ) (ne : j ≠ k) (payload : α) :
    Misleads (fun _ : κ => true) (StoreStale (α := α) fun _ => true) := by
  have r : Reach Init (fun s t => Next (fun _ => true) s t ∨ StoreStale (α := α) (fun _ => true) s t) _ :=
    .step (.start rfl) (.inr (.mk {} .perStep .graphics [fill payload k] [fill payload j]))
  refine r.behavior fun h => ?_
  -- The second one does not touch `k`.
  have he : trace k (({} : Tracker κ).submit (fun _ => true) .perStep .graphics [fill payload j]).1.ops = [] := by
    refine Classical.byContradiction fun hne => ?_
    obtain ⟨e, he⟩ := List.exists_mem_of_ne_nil _ hne
    rw [(submit_parts _ _ _ _ _).1] at he
    obtain ⟨st, hst, a, ha, _⟩ := of_mem_trace (g := .perStep) (s := ({} : Tracker κ).cells.get .graphics)
      (steps := [fill payload j]) he
    rw [List.mem_singleton.1 hst] at ha
    exact ne (congrArg Prod.fst (List.mem_singleton.1 ha)).symm
  obtain ⟨l, h1, h2⟩ := h k rfl
  have hq := h2 .graphics (.inl (by
    show (Tracker.track _ k).owner = _
    rw [submit_owner _ _ _ _ rfl, ite_eq_left he]; simp [Tracker.track, Tracks.get]))
  rw [submit_untouched he] at hq
  obtain ⟨l', h3, h4⟩ := (Run.empty.submit .perStep (fits_fill payload k)
    (owned_new .graphics [fill payload k])).layoutsReal k rfl
  obtain ⟨h5, h6⟩ := filled {} .perStep .graphics payload k
  have h4 := h4 .graphics (.inr (by rw [h6]; rfl))
  rw [show State.history _ = _ from rfl, realLayout, h3, he] at h1
  cases h1
  rw [← h4, h5] at hq
  exact absurd hq (by simp [Cells.get, PerQueue.get_build, Cell.fresh])

/-- Events that fit a layout do not fit another one, unless they fit all layouts and change none. -/
private theorem layoutTrace_start {es : List Event} : ∀ {a b x y : Layout}, layoutTrace a es = some x →
    layoutTrace b es = some y → a = b ∨ x = a := by
  induction es with
  | nil => intro a b x y h _; cases h; exact .inr rfl
  | cons e es ih =>
    intro a b x y hx hy
    obtain ⟨a', ha, hx⟩ := Option.bind_eq_some_iff.1 hx
    obtain ⟨b', hb, hy⟩ := Option.bind_eq_some_iff.1 hy
    cases e with
    | access u =>
      simp only [layoutStep] at ha hb
      split at ha <;> cases ha
      split at hb <;> cases hb
      rename_i h1 h2
      rcases h1 with h | h
      · exact ih hx hy
      · rcases h2 with h' | h'
        · exact ih hx hy
        · exact .inl (h.symm.trans h')
    | barrier u =>
      simp only [layoutStep] at ha hb
      split at ha <;> cases ha
      split at hb <;> cases hb
      rename_i h1 h2
      exact .inl (h1.symm.trans h2)

/-- If both are about the same texture, it is even worse: the second one has a barrier from a layout that the
texture does not have any more. -/
theorem plan_stale_misleads (k : κ) (payload : α) :
    Misleads (fun _ : κ => true) (StoreStale (α := α) fun _ => true) := by
  have r : Reach Init (fun s t => Next (fun _ => true) s t ∨ StoreStale (α := α) (fun _ => true) s t) _ :=
    .step (.start rfl) (.inr (.mk {} .perStep .graphics [fill payload k] [fill payload k]))
  refine r.behavior fun h => ?_
  obtain ⟨l, h1, h2⟩ := (Run.empty.submit .perStep (fits_fill payload k)
    (owned_new .graphics [fill payload k])).layoutsReal k rfl
  obtain ⟨h3, h4⟩ := filled {} .perStep .graphics payload k
  have h2 := h2 .graphics (.inr (by rw [h4]; rfl))
  rw [h3] at h2
  subst h2
  obtain ⟨l', h5, _⟩ := h k rfl
  rw [show State.history _ = _ from rfl, realLayout, h1] at h5
  rcases layoutTrace_start h1 h5 with h | h <;> cases h

/-- A queue gives its textures away, then the submission itself fails, and the device keeps the tracker from
before both. -/
inductive ForgetHandover (exclusive : κ → Bool) : State κ α → State κ α → Prop where
  | mk (s) (g : Grouping) (nop : α) (q : Queue) (steps : List (Step κ α)) :
      ForgetHandover exclusive s ⟨s.tracker, (s.after
        (s.tracker.handOver g nop q (s.tracker.handovers exclusive q steps))).history⟩

omit [LawfulBEq κ] [LawfulHashable κ] in
private theorem handovers_fill (t : Tracker κ) (payload : α) (k : κ) (q : Queue) :
    t.handovers (fun _ => true) q [fill payload k] = [q.others.1, q.others.2].filterMap fun r =>
      if (t.track k).owner.holder = some r then some (r, [k]) else none := by
  cases h : (t.track k).owner.holder with
  | none => simp [Tracker.handovers, fill, distinct, distinctFrom, h]
  | some r =>
    cases q <;> cases r <;> simp [Tracker.handovers, Queue.others, fill, distinct, distinctFrom, h]

/-- **Store the tracker after each native submission,** not once at the end. Otherwise a failure in the middle
leaves a texture in the layout `common`, and the device does not know it. -/
theorem forget_handover_misleads (k : κ) (payload : α) :
    Misleads (fun _ : κ => true) (ForgetHandover (α := α) fun _ => true) := by
  let steps := [fill payload k]
  -- The graphics queue fills the texture, and nobody has to give it up for that.
  have none : ({} : Tracker κ).handovers (fun _ => true) .graphics steps = [] := by
    simp [steps, handovers_fill, Tracker.track, Tracks.get, Owner.holder]
  let first := ({} : Tracker κ).submit (fun _ => true) .perStep .graphics steps
  have filling : Submit (fun _ => true) {} ⟨first.2, [.submit first.1]⟩ := by
    have := Submit.mk (exclusive := fun _ => true) ({} : State κ α) .perStep payload .graphics steps (fits_fill payload k)
    simpa [Tracker.schedule, none, Tracker.handOver, State.after] using this
  obtain ⟨h1, h2⟩ := filled {} .perStep .graphics payload k
  -- The compute queue wants it.
  have one : first.2.handovers (fun _ => true) .compute steps = [(.graphics, [k])] := by
    simp [steps, first, handovers_fill, h2, Queue.others, Owner.holder]
  have r : Reach Init (fun s t => Next (fun _ => true) s t ∨ ForgetHandover (α := α) (fun _ => true) s t) _ :=
    .step (.step (.start rfl) (.inl (.inr (.inr (.inl filling))))) (.inr (.mk _ .perStep payload .compute steps))
  refine r.behavior fun h => ?_
  have good := (Run.empty.submit .perStep (fits_fill payload k) (owned_new .graphics steps)).release .perStep payload
    (source := .graphics) (target := .compute) (keys := [k]) (by decide) (by simp [h2, Owner.holder])
  have ho : ((first.2.release .perStep payload .graphics .compute [k]).2.track k).owner = .moving .graphics .compute := by
    rw [release_owner, ite_eq_left (.head _)]
  obtain ⟨l, h3, h4⟩ := good.layoutsReal k rfl
  have h4 := h4 .compute (.inr (by rw [ho]; rfl))
  rw [good.moving_received rfl ho] at h4
  obtain ⟨l', h5, h6⟩ := h k rfl
  have h6 := h6 .graphics (.inr (by show (first.2.track k).owner.holder = _; rw [h2]; rfl))
  rw [show State.history _ = [.submit (first.2.release .perStep payload .graphics .compute [k]).1, .submit first.1] by
    simp [State.after, one, Tracker.handOver], h3] at h5
  cases h5
  rw [← h4] at h6
  exact absurd (h1.symm.trans h6) (by decide)

/-- A barrier reaches a queue as the program has written it, and nobody compares its old layout with the tracker.
LRHI has no command for that: only the planner makes barriers. -/
inductive TrustBefore : State κ α → State κ α → Prop where
  | mk (s) (stamp : Stamp) (k : κ) (b : Barrier) : TrustBefore s ⟨s.tracker,
      .submit { toStamp := stamp, acquires := [], ops := [.barriers [(k, b)]] } :: s.history⟩

/-- **Do not trust an old layout that somebody claims.** The texture need not have it. -/
theorem trust_before_misleads (k : κ) :
    Misleads (fun _ : κ => true) (TrustBefore (α := α)) := by
  have r : Reach Init (fun s t => Next (fun _ => true) s t ∨ TrustBefore (α := α) s t) _ :=
    .step (.start rfl) (.inr (.mk {} default k ⟨0#32, Use.copySrc, .copyDst, .copySrc⟩))
  refine r.behavior fun h => ?_
  obtain ⟨_, h, _⟩ := h k rfl
  simp [realLayout, trace, only, flat, layoutTrace, layoutStep] at h

omit [BEq κ] [LawfulBEq κ] [Hashable κ] [LawfulHashable κ] in
/-- The hazard rules, which every planned barrier satisfies, refuse it. -/
theorem claimed_layout_refused {c : Cell} {b : Barrier} (h : b.old ≠ c.layout) : c.barrier b = none := by
  simp [Cell.barrier, h]

end Spec.Submission

end LRHI
