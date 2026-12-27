module

public import LRHI.Core.HandleTable
public import LRHI.Core.Retire
public import LRHI.Core.Uses
public import LRHI.Temporal.Reach

/-!
# Resource lifetimes against the timelines of the queues

The model uses `HandleTable`, `Uses` and `RetireQueue` with a last use per queue, covering
resource retirement, queue drain on device close or device loss, and timeline waits. `LRHI.Device`
tracks the latest device-wide point instead and stores it in the graphics component of each
retirement clock. The other components stay at zero.

`created`, `released` and `log` are histories that the program does not keep. A resource is its
creation: when the system reuses the address of a released object, that is a new resource here.

The device has a table for each kind of resource, and one `RetireQueue` for all of them. By
`RetireQueue.collect_filter` each kind behaves as it would with a queue of its own, which is what
this file is about.

During a frame the image of a window is in the table of textures too. The system owns it, so it is never retired or
released here. `LRHI/Spec/Swapchain.lean` is about these images.

The system can take the device away, for example when a shader never ends. We trust that nothing runs on
a lost device any more, although nothing counts as finished either. So closing it destroys what is left without
waiting, and nothing else in the program has to know. A wait can also fail for other reasons, and to destroy
anything then would be wrong (`close_early_releases_in_use`). `Device.close` retries `Backend.wait`
once after an ordinary failure. If both attempts fail and the device is still operational, it leaves
the resources intact. In the model there is no `Close` step in that case.
-/

@[expose] public section

namespace LRHI.Spec.Lifetime

open Temporal

variable {τ β : Type} [DecidableEq τ] [Hashable τ]

structure State (τ β : Type) [DecidableEq τ] [Hashable τ] where
  table : HandleTable τ β := {}
  uses : Uses (Handle τ) := {}
  retired : RetireQueue β := {}
  /-- The last submission of each queue. -/
  submitted : Clock := {}
  /-- What the device has read of each queue's progress. It reads one queue after the other, and the
  GPU may be further on by then. That only makes everything here safer. -/
  completed : Clock := {}
  /-- The system has taken the device away, for good. -/
  lost : Bool := false
  closed : Bool := false
  created : List β := []
  released : List β := []
  /-- Every use so far: the queue, the submission and the resource. -/
  log : List (Queue × Nat × β) := []

/-- Every submission that used `x` is finished once the queues have reached `c`. -/
def State.Finished (s : State τ β) (x : β) (c : Clock) : Prop :=
  ∀ q n, (q, n, x) ∈ s.log → n ≤ c.get q

inductive Create : State τ β → State τ β → Prop where
  | mk (s) (x : β) (opened : s.closed = false) (new : x ∉ s.created) : Create s { s with
      table := (s.table.insert x).1
      created := x :: s.created }

/-- Submit work that uses these resources. The values of a queue grow. A queue may accept work for a while
after the device is lost. -/
inductive Submit : State τ β → State τ β → Prop where
  | mk (s) (q : Queue) (n : Nat) (used : List (Handle τ)) (opened : s.closed = false)
      (live : ∀ h ∈ used, (s.table.get? h).isSome) (later : s.submitted.get q < n) : Submit s { s with
      uses := s.uses.record used q n
      submitted := s.submitted.set q n
      log := (used.filterMap s.table.get?).map (q, n, ·) ++ s.log }

/-- One queue gets further. Queues that wait for each other are not modeled: that each of them
gets on in the end is an assumption of the liveness theorems. -/
inductive Complete (q : Queue) : State τ β → State τ β → Prop where
  | mk (s) (n : Nat) (working : s.lost = false) (further : s.completed.get q < n) (le : n ≤ s.submitted.get q) :
      Complete q s { s with completed := s.completed.set q n }

/-- The device can be lost at any time. -/
inductive Lose : State τ β → State τ β → Prop where
  | mk (s) : Lose s { s with lost := true }

/-- Invalidate the handle now, and release the resource after its last use. -/
inductive Destroy : State τ β → State τ β → Prop where
  | mk (s) (h : Handle τ) (x : β) (opened : s.closed = false) (live : s.table.get? h = some x) :
      Destroy s { s with
        table := s.table.erase h
        uses := s.uses.forget h
        retired := s.retired.retire (s.uses.last h) x }

inductive Collect : State τ β → State τ β → Prop where
  | mk (s) (opened : s.closed = false) : Collect s { s with
      retired := (s.retired.collect s.completed).2
      released := (s.retired.collect s.completed).1.map (·.2) ++ s.released }

/-- With every queue drained, or nothing left to wait for, release what is pending and what was never destroyed. -/
inductive Close : State τ β → State τ β → Prop where
  | mk (s) (opened : s.closed = false) (idle : s.completed = s.submitted ∨ s.lost = true) : Close s { s with
      table := {}
      uses := {}
      retired := {}
      closed := true
      released := s.table.values ++ (s.retired.pending.map (·.2) ++ s.released) }

def Init (s : State τ β) : Prop := s = {}

def Next (s t : State τ β) : Prop :=
  Create s t ∨ Submit s t ∨ (∃ q, Complete q s t) ∨ Destroy s t ∨ Collect s t ∨ Close s t ∨ Lose s t

/-! ## Safety -/

structure Inv (s : State τ β) : Prop where
  completed_le : s.completed.le s.submitted = true
  log_le : ∀ x, s.Finished x s.submitted
  log_created : ∀ q n x, (q, n, x) ∈ s.log → x ∈ s.created
  stale_unused : ∀ h, s.table.get? h = none → s.uses.last h = {}
  /-- What `uses` knows of a resource is exactly when its uses are finished. -/
  live_exact : ∀ h x, s.table.get? h = some x → ∀ c, (s.uses.last h).le c = true ↔ s.Finished x c
  pending_exact : ∀ e ∈ s.retired.pending, ∀ c, e.1.le c = true ↔ s.Finished e.2 c
  released_finished : ∀ x ∈ s.released, s.Finished x s.completed ∨ s.closed = true ∧ s.lost = true
  conserved : s.created.Perm (s.table.values ++ s.retired.pending.map (·.2) ++ s.released)
  nodup : s.created.Nodup
  drained : s.closed = true →
    (s.completed = s.submitted ∨ s.lost = true) ∧ s.retired.pending = [] ∧ s.table.values = []

private theorem zero_le (c : Clock) : ({} : Clock).le c = true :=
  Clock.le_iff.2 fun q => by simp [Clock.get_zero]

private theorem State.Finished.mono {s : State τ β} {x : β} {c d : Clock} (h : s.Finished x c)
    (hcd : c.le d = true) : s.Finished x d :=
  fun q n hu => Nat.le_trans (h q n hu) (Clock.le_iff.1 hcd q)

private theorem le_set {c : Clock} {q : Queue} {n : Nat} (h : c.get q ≤ n) : c.le (c.set q n) = true :=
  Clock.le_iff.2 fun r => by
    rw [Clock.get_set]
    split
    · rename_i he; exact he ▸ h
    · exact Nat.le_refl _

private theorem inv_init : Inv ({} : State τ β) where
  completed_le := Clock.le_refl _
  log_le _ _ _ hu := by cases hu
  log_created _ _ _ hu := by cases hu
  stale_unused h _ := Uses.last_empty h
  live_exact h x hx := by simp [HandleTable.get?] at hx
  pending_exact _ he := by cases he
  released_finished _ hx := by cases hx
  conserved := .refl _
  nodup := .nil
  drained h := by cases h

private theorem Inv.create {s t : State τ β} (i : Inv s) (h : Create s t) : Inv t := by
  cases h with
  | mk x opened new =>
  have hold : ∀ y ∈ s.created, ∀ c, s.Finished y c ↔ State.Finished
      { s with table := (s.table.insert x).1, created := x :: s.created } y c := fun _ _ _ => Iff.rfl
  refine { i with log_created := ?_, stale_unused := ?_, live_exact := ?_, conserved := ?_, nodup := ?_
                  drained := ?_ }
  · exact fun q n y hu => .tail _ (i.log_created q n y hu)
  · intro h hh
    by_cases he : h = (s.table.insert x).2
    · subst he; rw [HandleTable.get?_insert_self] at hh; cases hh
    · exact i.stale_unused h (by rwa [HandleTable.get?_insert_of_ne _ _ he] at hh)
  · intro h y hy c
    by_cases he : h = (s.table.insert x).2
    · subst he
      rw [HandleTable.get?_insert_self] at hy
      cases hy
      rw [i.stale_unused _ (HandleTable.get?_insert_fresh _ _)]
      exact iff_of_true (zero_le c) fun q n hu => absurd (i.log_created q n x hu) new
    · exact i.live_exact h y (by rwa [HandleTable.get?_insert_of_ne _ _ he] at hy) c
  · exact (i.conserved.cons x).trans
      (((s.table.values_insert x).symm.append_right _).append_right _)
  · exact List.nodup_cons.2 ⟨new, i.nodup⟩
  · intro hc; rw [opened] at hc; cases hc

/-- A resource that is not in the table any more cannot get new uses. -/
private theorem Inv.not_live {s : State τ β} (i : Inv s) {x : β}
    (hx : x ∈ s.retired.pending.map (·.2) ++ s.released) (h : Handle τ) : s.table.get? h ≠ some x := by
  intro hh
  have hn := i.conserved.nodup_iff.1 i.nodup
  rw [List.append_assoc, List.nodup_append] at hn
  exact hn.2.2 x (HandleTable.mem_values.2 ⟨h, hh⟩) x hx rfl

private theorem Inv.submit {s t : State τ β} (i : Inv s) (h : Submit s t) : Inv t := by
  cases h with
  | mk q n used opened live later =>
  -- A use is a new one, of a listed resource, or an old one.
  have hlog : ∀ r m x, (r, m, x) ∈ (used.filterMap s.table.get?).map (q, n, ·) ++ s.log ↔
      (r = q ∧ m = n ∧ ∃ h ∈ used, s.table.get? h = some x) ∨ (r, m, x) ∈ s.log := by
    intro r m x
    simp only [List.mem_append, List.mem_map, List.mem_filterMap, Prod.mk.injEq]
    refine or_congr ⟨?_, ?_⟩ Iff.rfl
    · rintro ⟨y, hy, rfl, rfl, rfl⟩; exact ⟨rfl, rfl, hy⟩
    · rintro ⟨rfl, rfl, hy⟩; exact ⟨x, hy, rfl, rfl, rfl⟩
  have hgrow : s.submitted.le (s.submitted.set q n) = true := le_set (Nat.le_of_lt later)
  have hother : ∀ x, (∀ h ∈ used, s.table.get? h ≠ some x) → ∀ c,
      (∀ r m, (r, m, x) ∈ (used.filterMap s.table.get?).map (q, n, ·) ++ s.log → m ≤ c.get r) ↔
        s.Finished x c := by
    intro x hx c
    refine forall_congr' fun r => forall_congr' fun m => ?_
    rw [hlog]
    refine ⟨fun h hu => h (.inr hu), fun h hu => ?_⟩
    rcases hu with ⟨_, _, g, hg, hgx⟩ | hu
    · exact absurd hgx (hx g hg)
    · exact h hu
  refine { i with completed_le := ?_, log_le := ?_, log_created := ?_, stale_unused := ?_
                  live_exact := ?_, pending_exact := ?_, released_finished := ?_, drained := ?_ }
  · exact Clock.le_trans i.completed_le hgrow
  · intro x r m hu
    rcases (hlog r m x).1 hu with ⟨rfl, rfl, _⟩ | hu
    · simp [Clock.get_set]
    · exact (i.log_le x).mono hgrow r m hu
  · intro r m x hu
    rcases (hlog r m x).1 hu with ⟨_, _, g, _, hg⟩ | hu
    · refine i.conserved.mem_iff.2 (List.mem_append_left _ (List.mem_append_left _ ?_))
      exact HandleTable.mem_values.2 ⟨g, hg⟩
    · exact i.log_created r m x hu
  · intro h hh
    refine (Uses.last_record_of_not_mem _ _ _ fun hm => ?_).trans (i.stale_unused h hh)
    have := live h hm
    simp only at hh
    rw [hh] at this
    cases this
  · intro h x hx c
    by_cases hm : h ∈ used
    · rw [Uses.last_record_of_mem _ _ _ hm]
      have hlast : (s.uses.last h).get q ≤ s.submitted.get q :=
        Clock.le_iff.1 ((i.live_exact h x hx _).2 (i.log_le x)) q
      have hold := i.live_exact h x hx c
      rw [Clock.le_iff] at hold ⊢
      constructor
      · intro hc r m hu
        rcases (hlog r m x).1 hu with ⟨rfl, rfl, _⟩ | hu
        · simpa [Clock.get_set] using hc r
        · refine hold.1 (fun r => ?_) r m hu
          have hr := hc r
          rw [Clock.get_set] at hr
          split at hr
          · rename_i he; subst he; omega
          · exact hr
      · intro hc r
        rw [Clock.get_set]
        split
        · rename_i he
          subst he
          exact hc q n ((hlog q n x).2 (.inl ⟨rfl, rfl, h, hm, hx⟩))
        · exact hold.2 (fun r m hu => hc r m ((hlog r m x).2 (.inr hu))) r
    · rw [Uses.last_record_of_not_mem _ _ _ hm, i.live_exact h x hx c]
      refine (hother x (fun g hg hgx => hm ?_) c).symm
      have hn := i.conserved.nodup_iff.1 i.nodup
      rw [List.append_assoc, List.nodup_append] at hn
      exact HandleTable.eq_of_get? hn.1 hgx hx ▸ hg
  · intro e he c
    refine (i.pending_exact e he c).trans (hother e.2 (fun g _ => ?_) c).symm
    exact i.not_live (List.mem_append_left _ (List.mem_map_of_mem he)) g
  · intro x hx
    exact (i.released_finished x hx).imp_left
      (hother x (fun g _ => i.not_live (List.mem_append_right _ hx) g) _).2
  · intro hc; rw [opened] at hc; cases hc

private theorem Inv.complete {s t : State τ β} (i : Inv s) {q : Queue} (h : Complete q s t) : Inv t := by
  cases h with
  | mk n working further le =>
  refine { i with completed_le := ?_, released_finished := ?_, drained := ?_ }
  · refine Clock.le_iff.2 fun r => ?_
    rw [Clock.get_set]
    split
    · rename_i he; exact he ▸ le
    · exact Clock.le_iff.1 i.completed_le r
  · exact fun x hx => (i.released_finished x hx).imp_left (·.mono (le_set (Nat.le_of_lt further)))
  · intro hc
    rcases (i.drained hc).1 with this | this
    · rw [this] at further; omega
    · rw [working] at this; cases this

private theorem Inv.destroy {s t : State τ β} (i : Inv s) (h : Destroy s t) : Inv t := by
  cases h with
  | mk h x opened live =>
  refine { i with stale_unused := ?_, live_exact := ?_, pending_exact := ?_, conserved := ?_
                  drained := ?_ }
  · intro g hg
    by_cases he : g = h
    · subst he; exact Uses.last_forget_self _ _
    · rw [Uses.last_forget_of_ne _ he]
      exact i.stale_unused g (by rwa [HandleTable.get?_erase_of_ne _ he] at hg)
  · intro g y hy c
    by_cases he : g = h
    · subst he; rw [HandleTable.get?_erase_self] at hy; cases hy
    · rw [Uses.last_forget_of_ne _ he]
      exact i.live_exact g y (by rwa [HandleTable.get?_erase_of_ne _ he] at hy) c
  · intro e he c
    rcases List.mem_cons.1 he with rfl | he
    · exact i.live_exact h x live c
    · exact i.pending_exact e he c
  · refine i.conserved.trans (.append_right _ ?_)
    exact ((HandleTable.values_erase live).append_right _).trans List.perm_middle.symm
  · intro hc; rw [opened] at hc; cases hc

private theorem Inv.collected {s : State τ β} (i : Inv s) :
    ∀ x ∈ (s.retired.collect s.completed).1.map (·.2) ++ s.released,
      s.Finished x s.completed ∨ s.closed = true ∧ s.lost = true := by
  intro x hx
  rcases List.mem_append.1 hx with hx | hx
  · obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx
    exact .inl ((i.pending_exact e ((RetireQueue.mem_collect _ _ e).2 (.inl he)) _).1
      (RetireQueue.collect_completed _ _ e he))
  · exact i.released_finished x hx

/-- Collecting moves resources from `pending` to `released`. -/
private theorem collect_moves (s : State τ β) :
    (s.retired.pending.map (·.2) ++ s.released).Perm
      ((s.retired.collect s.completed).2.pending.map (·.2) ++
        ((s.retired.collect s.completed).1.map (·.2) ++ s.released)) := by
  refine (((s.retired.collect_perm s.completed).map (·.2)).symm.append_right _).trans ?_
  rw [List.map_append, ← List.append_assoc]
  exact List.perm_append_comm.append_right _

private theorem Inv.collect {s t : State τ β} (i : Inv s) (h : Collect s t) : Inv t := by
  cases h with
  | mk opened =>
  refine { i with pending_exact := ?_, released_finished := i.collected, conserved := ?_, drained := ?_ }
  · exact fun e he => i.pending_exact e ((RetireQueue.mem_collect _ _ e).2 (.inr he))
  · have := i.conserved
    rw [List.append_assoc] at this ⊢
    exact this.trans ((collect_moves s).append_left _)
  · intro hc; rw [opened] at hc; cases hc

private theorem Inv.close {s t : State τ β} (i : Inv s) (h : Close s t) : Inv t := by
  cases h with
  | mk opened idle =>
  refine { i with stale_unused := ?_, live_exact := ?_, pending_exact := ?_, released_finished := ?_
                  conserved := ?_, drained := ?_ }
  · exact fun h _ => Uses.last_empty h
  · intro h x hx; simp [HandleTable.get?] at hx
  · exact fun _ he => nomatch he
  · exact fun x _ => idle.imp (fun h => (congrArg (State.Finished s x) h).mpr (i.log_le x)) (⟨rfl, ·⟩)
  · have := i.conserved
    rw [List.append_assoc] at this
    simpa using this
  · exact fun _ => ⟨idle, rfl, rfl⟩

private theorem Inv.lose {s t : State τ β} (i : Inv s) (h : Lose s t) : Inv t := by
  cases h
  exact { i with
    released_finished := fun x hx => (i.released_finished x hx).imp_right fun h => ⟨h.1, rfl⟩
    drained := fun hc => ⟨.inr rfl, (i.drained hc).2⟩ }

theorem inv_next (s t : State τ β) (i : Inv s) (h : Next s t) : Inv t := by
  rcases h with h | h | ⟨q, h⟩ | h | h | h | h
  · exact i.create h
  · exact i.submit h
  · exact i.complete h
  · exact i.destroy h
  · exact i.collect h
  · exact i.close h
  · exact i.lose h

theorem inv_always {b : Behavior (State τ β)} (h : Spec Init Next b) : (□(now Inv)) b :=
  invariant (by rintro _ rfl; exact inv_init) inv_next h

/-- **Never released while in use.** Whatever has been released, every submission that ever used it
is finished, on every queue. The one exception is closing a lost device, on which nothing runs. -/
theorem never_released_while_used {b : Behavior (State τ β)} (h : Spec Init Next b) :
    (□(now fun s => ∀ x ∈ s.released, s.Finished x s.completed ∨ s.closed = true ∧ s.lost = true)) b :=
  fun n => (inv_always h n).released_finished

/-- **No leak and no double release.** Every resource that was ever created is in exactly one place,
once: in the table, waiting for the GPU, or released. -/
theorem released_exactly_once {b : Behavior (State τ β)} (h : Spec Init Next b) :
    (□(now fun s => s.created.Nodup ∧
      s.created.Perm (s.table.values ++ s.retired.pending.map (·.2) ++ s.released))) b :=
  fun n => ⟨(inv_always h n).nodup, (inv_always h n).conserved⟩

/-- **A closed device has nothing left.** No queue has work to do, or the device is lost. Nothing is pending, and
everything that was ever created has been released. -/
theorem closed_drained {b : Behavior (State τ β)} (h : Spec Init Next b) :
    (□(now fun s => s.closed = true →
      (s.completed = s.submitted ∨ s.lost = true) ∧ s.retired.pending = [] ∧ s.created.Perm s.released)) b := by
  intro n hc
  have ⟨h1, h2, h3⟩ := (inv_always h n).drained hc
  have hp := (inv_always h n).conserved
  rw [h2, h3] at hp
  exact ⟨h1, h2, hp⟩

/-- **The last use is exact.** The queues have reached it when they have finished every submission
that used the resource, and not later. -/
theorem last_use_exact {b : Behavior (State τ β)} (h : Spec Init Next b) :
    (□(now fun s => ∀ h x, s.table.get? h = some x →
      ∀ c, (s.uses.last h).le c = true ↔ s.Finished x c)) b :=
  fun n => (inv_always h n).live_exact

/-- **Nothing waits longer than it has to.** A destroyed resource waits for a clock that is reached
exactly when its uses are finished, so no smaller clock would be safe. -/
theorem retired_exact {b : Behavior (State τ β)} (h : Spec Init Next b) :
    (□(now fun s => ∀ e ∈ s.retired.pending, ∀ c, e.1.le c = true ↔ s.Finished e.2 c)) b :=
  fun n => (inv_always h n).pending_exact

/-- **What stays is in use.** A resource that `collect` leaves behind has an unfinished use, so it is
released as early as possible. -/
theorem collect_leaves_used {b : Behavior (State τ β)} (h : Spec Init Next b) :
    (□(step fun s t => Collect s t → ∀ e ∈ t.retired.pending,
      ∃ q n, (q, n, e.2) ∈ t.log ∧ t.completed.get q < n)) b := by
  have (s t : State τ β) (i : Inv s) (ht : Collect s t) : ∀ e ∈ t.retired.pending,
      ∃ q n, (q, n, e.2) ∈ t.log ∧ t.completed.get q < n := by
    cases ht with
    | mk opened =>
    intro e he
    apply Classical.byContradiction
    intro hno
    have hdone := (i.pending_exact e ((RetireQueue.mem_collect _ _ e).2 (.inr he)) s.completed).2
      fun q n hu => Nat.le_of_not_lt fun hlt => hno ⟨q, n, hu, hlt⟩
    rw [RetireQueue.collect_rest _ _ e he] at hdone
    cases hdone
  exact fun n => this _ _ (inv_always h n)

/-! ## Liveness -/

private theorem progress {s t : State τ β} (h : Next s t) :
    s.submitted.le t.submitted = true ∧ s.completed.le t.completed = true := by
  rcases h with h | h | ⟨q, h⟩ | h | h | h | h <;> cases h
  case inr.inl.mk later => exact ⟨le_set (Nat.le_of_lt later), Clock.le_refl _⟩
  case inr.inr.inl.mk _ further _ => exact ⟨Clock.le_refl _, le_set (Nat.le_of_lt further)⟩
  all_goals exact ⟨Clock.le_refl _, Clock.le_refl _⟩

/-- A lost device stays lost. -/
private theorem lost_mono {b : Behavior (State τ β)} (h : Spec Init Next b) {n : Nat} (hl : (b n).lost = true) :
    ∀ i, (b (n + i)).lost = true := by
  have (s t : State τ β) (hn : Next s t) (hl : s.lost = true) : t.lost = true := by
    rcases hn with h | h | ⟨q, h⟩ | h | h | h | h <;> cases h <;> first | exact hl | rfl
  intro i
  induction i with
  | zero => exact hl
  | succ i ih =>
    rcases h.2 (n + i) with hn | hn
    · exact this _ _ hn ih
    · simp only [Behavior.drop_apply, Nat.add_zero] at hn
      rw [← Nat.add_assoc, hn]; exact ih

private theorem completed_mono {b : Behavior (State τ β)} (h : Spec Init Next b) (n i : Nat) :
    (b n).completed.le (b (n + i)).completed = true := by
  induction i with
  | zero => exact Clock.le_refl _
  | succ i ih =>
    rcases h.2 (n + i) with hn | hn
    · exact Clock.le_trans ih (progress hn).2
    · simp only [Behavior.drop_apply, Nat.add_zero] at hn
      rw [← Nat.add_assoc, hn]; exact ih

/-- **Waiting ends.** A submitted value is reached if its queue keeps making progress, unless the
    device is lost. -/
theorem submitted_leads_to_completed {b : Behavior (State τ β)} (h : Spec Init Next b) {q : Queue}
    (hg : WF (Complete q) b) (n : Nat) :
    (now (fun s => n ≤ s.submitted.get q) ⇝ now (fun s => n ≤ s.completed.get q ∨ s.lost = true)) b := by
  -- By induction on how far away the queue is.
  suffices ∀ d, (now (fun s => n ≤ s.submitted.get q ∧ n ≤ s.completed.get q + d ∨ s.lost = true) ⇝
      now (fun s => n ≤ s.completed.get q ∨ s.lost = true)) b from
    fun i hi => this n i (.inl ⟨hi, Nat.le_add_left _ _⟩)
  intro d
  induction d with
  | zero => exact fun i hi => ⟨0, hi.imp_left (·.2)⟩
  | succ d ih =>
    have hstep : (now (fun s => n ≤ s.submitted.get q ∧ n ≤ s.completed.get q + (d + 1) ∨ s.lost = true) ⇝
        now (fun s => n ≤ s.submitted.get q ∧ n ≤ s.completed.get q + d ∨ s.lost = true)) b := by
      intro i hi
      rcases hi with hi | hl
      case inr => exact ⟨0, .inr hl⟩
      by_cases hd : n ≤ (b i).completed.get q + d ∨ (b i).lost = true
      · exact ⟨0, hd.imp_left (⟨hi.1, ·⟩)⟩
      · rw [not_or, Bool.not_eq_true] at hd
        refine wf1 (P := fun s => n ≤ s.submitted.get q ∧ n = s.completed.get q + (d + 1) ∧ s.lost = false)
          h.2 hg ?_ ?_ ?_ i ⟨hi.1, ?_, hd.2⟩
        · rintro s t ⟨h1, h2, _⟩ hn
          have hs := Clock.le_iff.1 (progress hn).1 q
          have hc := Clock.le_iff.1 (progress hn).2 q
          cases hl : t.lost
          case true => exact .inr (.inr rfl)
          by_cases hd : n ≤ t.completed.get q + d
          · exact .inr (.inl ⟨Nat.le_trans h1 hs, hd⟩)
          · exact .inl ⟨Nat.le_trans h1 hs, by omega, rfl⟩
        · rintro s _ ⟨h1, h2, _⟩ ⟨_, _, further, _⟩
          refine .inl ⟨h1, ?_⟩
          simp only [Clock.get_set, ite_true]
          omega
        · rintro s ⟨h1, h2, hl⟩
          exact ⟨_, .mk s n hl (by omega) h1⟩
        · have := hi.2
          have := hd.1
          simp only [Behavior.drop_apply, Nat.add_zero] at *
          omega
    exact leadsTo_trans hstep ih

/-- The same for several queues at once. With `c := submitted` this is the wait before closing. -/
theorem submitted_leads_to_completed_all {b : Behavior (State τ β)} (h : Spec Init Next b)
    (hg : ∀ q, WF (Complete q) b) (c : Clock) :
    (now (fun s => c.le s.submitted = true) ⇝ now (fun s => c.le s.completed = true ∨ s.lost = true)) b := by
  intro n hn
  have one (q : Queue) : ∃ i, ∀ j, i ≤ j →
      c.get q ≤ (b (n + j)).completed.get q ∨ (b (n + j)).lost = true := by
    obtain ⟨i, hi⟩ := submitted_leads_to_completed h (hg q) (c.get q) n (Clock.le_iff.1 hn q)
    refine ⟨i, fun j hj => ?_⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hj
    rw [← Nat.add_assoc]
    exact Or.imp (Nat.le_trans · (Clock.le_iff.1 (completed_mono h (n + i) k) q)) (lost_mono h · k)
      (by simpa [now] using hi)
  obtain ⟨i, hi⟩ := one .graphics
  obtain ⟨j, hj⟩ := one .compute
  obtain ⟨k, hk⟩ := one .copy
  refine ⟨max i (max j k), Classical.or_iff_not_imp_right.2 fun hl => Clock.le_iff.2 fun q => ?_⟩
  simp only [Behavior.drop_apply, Nat.add_zero] at hl ⊢
  cases q
  · exact (hi _ (by omega)).resolve_right hl
  · exact (hj _ (by omega)).resolve_right hl
  · exact (hk _ (by omega)).resolve_right hl

/-- **Only a device may make a `Point`.** Even if every queue keeps making progress, a value that
was never submitted may never be reached. -/
theorem unsubmitted_may_never_complete (q : Queue) {n : Nat} (hn : 0 < n) :
    ∃ b : Behavior (State τ β), Spec Init Next b ∧ (∀ r, WF (Complete r) b) ∧ WF Collect b ∧
      ¬ (◇(now fun s => n ≤ s.completed.get q)) b := by
  refine ⟨fun _ => {}, ⟨rfl, fun _ => .inr rfl⟩, fun r i he => ?_, fun _ _ => ⟨0, .mk {} rfl⟩, ?_⟩
  · obtain ⟨_, ⟨m, _, further, le⟩⟩ := he 0
    exact absurd (Nat.lt_of_lt_of_le further le) (Nat.lt_irrefl _)
  · rintro ⟨i, hi⟩
    have hi : n ≤ ({} : Clock).get q := hi
    rw [Clock.get_zero] at hi
    omega

/-- A destroyed resource is pending until it is released, and released from then on. -/
private theorem pending_or_released {s t : State τ β} {e : Clock × β} (hn : Next s t)
    (h : e ∈ s.retired.pending ∨ e.2 ∈ s.released) : e ∈ t.retired.pending ∨ e.2 ∈ t.released := by
  have hcollect : e ∈ (s.retired.collect s.completed).2.pending ∨
      e.2 ∈ (s.retired.collect s.completed).1.map (·.2) ++ s.released := by
    rcases h with h | h
    · rcases (RetireQueue.mem_collect _ s.completed e).1 h with h | h
      · exact .inr (List.mem_append_left _ (List.mem_map_of_mem h))
      · exact .inl h
    · exact .inr (List.mem_append_right _ h)
  rcases hn with hn | hn | ⟨q, hn⟩ | hn | hn | hn | hn <;> cases hn
  case inr.inr.inr.inl.mk => exact h.imp (List.mem_cons_of_mem _) id
  case inr.inr.inr.inr.inl.mk => exact hcollect
  case inr.inr.inr.inr.inr.inl.mk =>
    exact .inr (List.mem_append_right _ (List.mem_append.2 (h.imp_left (List.mem_map_of_mem ·))))
  all_goals exact h

/-- **Everything destroyed is released.** If every queue keeps making progress and the device keeps
collecting, no destroyed resource waits forever. On a lost device it waits until the device is closed, which is
always possible: see `lost_can_close`. -/
theorem destroyed_leads_to_released {b : Behavior (State τ β)} (h : Spec Init Next b)
    (hg : ∀ q, WF (Complete q) b) (hc : WF Collect b) (e : Clock × β) :
    (now (fun s => e ∈ s.retired.pending) ⇝ now (fun s => e.2 ∈ s.released ∨ s.lost = true)) b := by
  intro n hp
  have i := inv_always h n
  obtain ⟨k, hk⟩ := submitted_leads_to_completed_all h hg e.1 n
    ((i.pending_exact e hp _).2 (i.log_le e.2))
  have hstill : ∀ k, e ∈ (b (n + k)).retired.pending ∨ e.2 ∈ (b (n + k)).released := by
    intro k
    induction k with
    | zero => exact .inl hp
    | succ k ih =>
      rcases h.2 (n + k) with hn | hn
      · exact pending_or_released hn ih
      · simp only [Behavior.drop_apply, Nat.add_zero] at hn
        rw [← Nat.add_assoc, hn]; exact ih
  -- From here on, collecting is all that is missing.
  have hlast : (now (fun s => Inv s ∧ e ∈ s.retired.pending ∧ e.1.le s.completed = true) ⇝
      now (fun s => e.2 ∈ s.released)) b := by
    refine wf1 h.2 hc ?_ ?_ ?_
    · rintro s t ⟨i, hp, hle⟩ hn
      rcases pending_or_released hn (.inl hp) with hp | hr
      · exact .inl ⟨inv_next s t i hn, hp, Clock.le_trans hle (progress hn).2⟩
      · exact .inr hr
    · rintro s _ ⟨_, hp, hle⟩ ⟨⟩
      refine List.mem_append_left _ (List.mem_map_of_mem ?_)
      refine ((RetireQueue.mem_collect _ s.completed e).1 hp).resolve_right fun hr => ?_
      rw [RetireQueue.collect_rest _ _ e hr] at hle
      cases hle
    · rintro s ⟨i, hp, _⟩
      refine ⟨_, .mk s ?_⟩
      cases hs : s.closed with
      | false => rfl
      | true => rw [(i.drained hs).2.1] at hp; cases hp
  rcases hk with hk | hl
  case inr => exact ⟨k, .inr hl⟩
  rcases hstill k with hp | hr
  · obtain ⟨j, hj⟩ := hlast (n + k) ⟨inv_always h (n + k), hp, by simpa [now] using hk⟩
    exact ⟨k + j, .inl (by simpa [now, Behavior.drop_drop, Nat.add_assoc] using hj)⟩
  · exact ⟨k, .inl hr⟩

/-- **Closing a lost device waits for nothing.** By `closed_drained` it releases everything. -/
theorem lost_can_close (s : State τ β) (opened : s.closed = false) (lost : s.lost = true) : Enabled Close s :=
  ⟨_, .mk s opened (.inr lost)⟩

/-! ## Without the rules

Each action here leaves out one rule, and then some run breaks a theorem from above. So the rules
are needed. -/

/-- Collect, but leave what was released in the queue. -/
inductive CollectInPlace : State τ β → State τ β → Prop where
  | mk (s) (opened : s.closed = false) : CollectInPlace s { s with
      released := (s.retired.collect s.completed).1.map (·.2) ++ s.released }

/-- Close without waiting for the queues, for example because some native call has failed. -/
inductive CloseEarly : State τ β → State τ β → Prop where
  | mk (s) (opened : s.closed = false) : CloseEarly s { s with
      table := {}
      uses := {}
      retired := {}
      closed := true
      released := s.table.values ++ (s.retired.pending.map (·.2) ++ s.released) }

/-- Destroy, but forget that the queue `q` used the resource too. -/
inductive DestroyIgnoring (q : Queue) : State τ β → State τ β → Prop where
  | mk (s) (h : Handle τ) (x : β) (opened : s.closed = false) (live : s.table.get? h = some x) :
      DestroyIgnoring q s { s with
        table := s.table.erase h
        uses := s.uses.forget h
        retired := s.retired.retire ((s.uses.last h).set q 0) x }

/-- Note what a submission uses, although its queue has refused it. -/
inductive RecordRefused : State τ β → State τ β → Prop where
  | mk (s) (q : Queue) (n : Nat) (used : List (Handle τ)) (opened : s.closed = false)
      (live : ∀ h ∈ used, (s.table.get? h).isSome) (later : s.submitted.get q < n) :
      RecordRefused s { s with uses := s.uses.record used q n }

/-- Create `x`. -/
private def created (x : β) : State τ β :=
  { table := (({} : HandleTable τ β).insert x).1, created := [x] }

/-- Create `x`, and use it on the queue `q`. -/
private def used (q : Queue) (x : β) : State τ β :=
  let (table, handle) := ({} : HandleTable τ β).insert x
  { table, uses := Uses.record {} [handle] q 1, submitted := Clock.set {} q 1
    created := [x], log := [(q, 1, x)] }

private theorem reach_created (x : β) : Reach Init Next (created x : State τ β) :=
  .step (.start rfl) (.inl (.mk {} x rfl (by simp)))

private theorem reach_used (q : Queue) (x : β) : Reach Init Next (used q x : State τ β) := by
  refine .step (reach_created x) (.inr (.inl ?_))
  have h := Submit.mk (created x : State τ β) q 1 [(({} : HandleTable τ β).insert x).2] rfl
    (by simp [created, HandleTable.get?_insert_self]) (by simp [created, Clock.get_zero])
  simpa [created, used, HandleTable.get?_insert_self] using h

/-- Any resource can be in use on any queue while its handle is live. -/
theorem reach_in_use (q : Queue) (x : β) : ∃ (s : State τ β) (h : Handle τ), Reach Init Next s ∧
    s.closed = false ∧ s.table.get? h = some x ∧
      ∃ n, (q, n, x) ∈ s.log ∧ s.completed.get q < n ∧ n ≤ s.submitted.get q :=
  ⟨used q x, _, reach_used q x, rfl, HandleTable.get?_insert_self _ _, 1, List.mem_singleton.2 rfl,
    by simp [used, Clock.get_zero], by simp [used, Clock.get_set]⟩

/-- **Collecting has to empty the queue.** Otherwise a resource is released twice, against
`released_exactly_once`. -/
theorem collect_in_place_releases_twice (x : β) :
    ∃ b : Behavior (State τ β), Spec Init (fun s t => Next s t ∨ CollectInPlace s t) b ∧
      (◇(now fun s => s.created = [x] ∧ s.released = [x, x])) b := by
  have destroy := Destroy.mk (created x : State τ β) _ x rfl (HandleTable.get?_insert_self _ _)
  refine Reach.behavior (.step (.step (.step ((reach_created x).mono fun _ _ => .inl)
    (.inl (.inr (.inr (.inr (.inl destroy)))))) (.inr (.mk _ rfl))) (.inr (.mk _ rfl))) ?_
  simp [created, RetireQueue.retire, RetireQueue.collect, zero_le]

/-- **Closing has to wait** unless the device is lost. An error alone does not say that it is. Otherwise a resource
is released while a queue still uses it, against `never_released_while_used` and `closed_drained`. -/
theorem close_early_releases_in_use (q : Queue) (x : β) :
    ∃ b : Behavior (State τ β), Spec Init (fun s t => Next s t ∨ CloseEarly s t) b ∧
      (◇(now fun s => s.closed = true ∧ s.lost = false ∧ x ∈ s.released ∧ ¬ s.Finished x s.completed)) b := by
  refine Reach.behavior (.step ((reach_used q x).mono fun _ _ => .inl) (.inr (.mk _ rfl)))
    ⟨rfl, rfl, ?_, fun h => ?_⟩
  · exact List.mem_append_left _ (HandleTable.mem_values.2 ⟨_, HandleTable.get?_insert_self _ _⟩)
  · have := h q 1 (List.mem_singleton.2 rfl)
    simp [used, Clock.get_zero] at this

/-- **Note the uses once the queue has accepted.** Otherwise a resource that nothing uses waits for a submission that
does not exist, against `last_use_exact`. -/
theorem record_refused_waits (q : Queue) (x : β) :
    ∃ b : Behavior (State τ β), Spec Init (fun s t => Next s t ∨ RecordRefused s t) b ∧
      (◇(now fun s => ∃ h, s.table.get? h = some x ∧ s.Finished x s.completed ∧
        (s.uses.last h).le s.submitted = false)) b := by
  have record := RecordRefused.mk (created x : State τ β) q 1 [(({} : HandleTable τ β).insert x).2] rfl
    (by simp [created, HandleTable.get?_insert_self]) (by simp [created, Clock.get_zero])
  refine Reach.behavior (.step ((reach_created x).mono fun _ _ => .inl) (.inr record))
    ⟨_, HandleTable.get?_insert_self _ _, fun _ _ h => by simp [created] at h, ?_⟩
  rw [Uses.last_record_of_mem _ _ _ (List.mem_singleton.2 rfl)]
  cases q <;> simp [created, Uses.last_empty] <;> rfl

/-- **Every queue counts.** Whichever queue the stamp of a destroyed resource leaves out, a resource
is released while that queue still uses it, against `never_released_while_used`. -/
theorem destroy_ignoring_releases_in_use (q : Queue) (x : β) :
    ∃ b : Behavior (State τ β), Spec Init (fun s t => Next s t ∨ DestroyIgnoring q s t) b ∧
      (◇(now fun s => s.lost = false ∧ x ∈ s.released ∧ ¬ s.Finished x s.completed)) b := by
  have destroy := DestroyIgnoring.mk (q := q) (used q x : State τ β) _ x rfl
    (HandleTable.get?_insert_self _ _)
  refine Reach.behavior (.step (.step ((reach_used q x).mono fun _ _ => .inl) (.inr destroy))
    (.inl (.inr (.inr (.inr (.inr (.inl (.mk _ rfl)))))))) ⟨rfl, ?_, fun h => ?_⟩
  · have hz : ((Clock.set {} q 1).set q 0).le {} = true := by cases q <;> rfl
    simp [used, RetireQueue.retire, RetireQueue.collect, Uses.last_record, hz]
  · have := h q 1 (List.mem_singleton.2 rfl)
    simp [used, Clock.get_zero] at this

end LRHI.Spec.Lifetime
