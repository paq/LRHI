module

public import LRHI.Core.Swapchain
public import LRHI.Temporal.Basic

/-!
# The life of window images

The state holds the `SwapchainState` that `LRHI.Device` keeps for a window, and the actions call the
functions that `Device.acquire` and `Device.frame` call. The rest of the state is about the system,
and the program does not know it: which images are out, and how the semaphores were used.

The images and semaphores that one configuration makes form a generation. The next configuration
destroys them. There are two kinds of semaphores. Lean chooses those that acquisitions signal and submissions wait
for. The other kind goes from drawing to presenting, and each image has one of its own.

An acquisition may lend an image again while the GPU still draws an earlier frame to it. That is safe, because the
next submission to the graphics queue comes later, and it waits for the acquisition too (`Cell.acquired_waits`).

The device can be lost at any time, and its work then stops. Only the images can still be destroyed for certain. What
else such a device may do is not restricted here, so the theorems do not rely on it.

These actions are trusted to describe `native/`. The window may change its size at any time, so every
action takes the size that the program saw.
-/

@[expose] public section

namespace LRHI.Spec.Swapchain

open Temporal

structure Image where
  /-- The number of the configuration that made it. -/
  generation : Nat
  index : Nat
  deriving Repr, DecidableEq

structure State (slots : Nat) [NeZero slots] where
  /-- What the device keeps for the window. The other fields say what really happened. -/
  chain : SwapchainState slots Image := {}
  /-- The last submission to the graphics queue, which draws the windows. -/
  submitted : Nat := 0
  /-- What the graphics queue has finished. -/
  completed : Nat := 0
  /-- The system has taken the device away. Nothing runs on it any more, although nothing counts as finished either. -/
  lost : Bool := false
  /-- Images of any other generation are destroyed. -/
  generation : Nat := 0
  /-- The images that the system has lent and not got back, each with the semaphore that its
  acquisition signals. -/
  lent : List (Image × Fin slots) := []
  /-- The image of a submission that was accepted, until presenting it returns or throws. -/
  drawn : Option Image := none
  /-- The semaphores that acquisitions have signaled since these semaphores were made. -/
  signals : List (Fin slots) := []
  /-- The submissions that have waited for them, each with its semaphore. -/
  waits : List (Fin slots × Nat) := []
  /-- The images whose drawing has signaled the semaphore for presenting, since these semaphores were made. -/
  rendered : List Image := []
  /-- The images whose presenting has waited for it. -/
  shown : List Image := []
  /-- All frames ever submitted. -/
  frames : List (Image × Nat) := []

variable {slots : Nat} [NeZero slots]

/-- How many submissions have waited for the semaphore `i`. -/
def waited (waits : List (Fin slots × Nat)) (i : Fin slots) : Nat := waits.countP (·.1 = i)

/-! ## What happens -/

/-- Make new images and semaphores. -/
inductive Configure : State slots → State slots → Prop where
  /-- The native call waits for the GPU, and then destroys the old ones. The size is zero if it makes no
  new ones: because the window has no area, or because it throws halfway. Destroying the swapchain is
  the same. On a lost device there is nothing to wait for, and there are no new images. -/
  | done (s) (window size : Nat × Nat) (due : s.chain.needs window = .configure)
      (idle : s.submitted ≤ s.completed ∨ s.lost = true ∧ size = (0, 0)) :
      Configure s { s with
        chain := .configured window size
        generation := s.generation + 1
        lent := [], drawn := none, signals := [], waits := [], rendered := [], shown := [] }
  /-- It throws, or finds that the window has no area, before it has destroyed anything. -/
  | nothing (s) (window : Nat × Nat) (due : s.chain.needs window = .configure) :
      Configure s { s with chain := .configured window (0, 0), drawn := none }

/-- Ask the system for an image, once the GPU has reached `blocker`. -/
inductive Acquire : State slots → State slots → Prop where
  | image (s) (window : Nat × Nat) (slot : Fin slots) (blocker : Nat) (index : Nat)
      (due : s.chain.needs window = .acquire slot blocker) (reached : blocker ≤ s.completed) :
      Acquire s { s with
        chain := s.chain.acquired (some ⟨s.generation, index⟩)
        lent := (⟨s.generation, index⟩, slot) :: s.lent
        signals := slot :: s.signals }
  /-- The images no longer fit the window. The semaphore is not signaled. If the call throws instead,
  nothing changes at all. -/
  | outdated (s) (window : Nat × Nat) (slot : Fin slots) (blocker : Nat)
      (due : s.chain.needs window = .acquire slot blocker) (reached : blocker ≤ s.completed) :
      Acquire s { s with chain := s.chain.acquired none }

/-- A submission that draws to the image is accepted. It waits for the semaphore of the image's
acquisition. `draws_lent` says that there always is one. It signals the semaphore of the image for presenting. A new
point is larger than all before it. -/
inductive Frame : State slots → State slots → Prop where
  | mk (s) (window : Nat × Nat) (image : Image) (slot : Fin slots) (point : Nat)
      (due : s.chain.needs window = .draw image) (borrowed : (image, slot) ∈ s.lent)
      (new : s.submitted < point ∧ s.completed < point) :
      Frame s { s with
        chain := s.chain.submitted point
        submitted := point
        drawn := some image
        waits := (slot, point) :: s.waits
        rendered := image :: s.rendered
        frames := (image, point) :: s.frames }

/-- The program's function throws, its commands are refused, or the submission is. Nothing changes,
so the next frame draws to the same image. -/
inductive FrameThrows : State slots → State slots → Prop where
  | mk (s) (window : Nat × Nat) (image : Image) (due : s.chain.needs window = .draw image) :
      FrameThrows s s

/-- Present the image that was drawn. -/
inductive Present : State slots → State slots → Prop where
  | returns (s) (image : Image) (outdated : Bool) (due : s.drawn = some image) :
      Present s { s with
        chain := s.chain.presented outdated
        drawn := none
        lent := s.lent.filter (·.1 != image)
        shown := image :: s.shown }
  /-- It is not known whether the system has the image back, or has waited for its semaphore. -/
  | throws (s) (image : Image) (due : s.drawn = some image) : Present s { s with drawn := none }

/-- Submit work that has nothing to do with the window. -/
inductive Submit : State slots → State slots → Prop where
  | mk (s) (point : Nat) (new : s.submitted < point ∧ s.completed < point) :
      Submit s { s with submitted := point }

/-- The GPU gets further. -/
inductive Complete : State slots → State slots → Prop where
  | mk (s) (point : Nat) (h : s.completed < point) : Complete s { s with completed := point }

/-- The device is lost. -/
inductive Lose : State slots → State slots → Prop where
  | mk (s) : Lose s { s with lost := true }

def Init (s : State slots) : Prop := s = {}

def Next (s t : State slots) : Prop :=
  Configure s t ∨ Acquire s t ∨ Frame s t ∨ FrameThrows s t ∨ Present s t ∨ Submit s t ∨ Complete s t ∨
    Lose s t

/-! ## What must always hold -/

/-- While a signal of a semaphore has not been waited for, every submission that waited for an earlier
one has finished. -/
def NeverSignaledInUse (s : State slots) : Prop :=
  ∀ i, waited s.waits i < s.signals.count i → ∀ w ∈ s.waits, w.1 = i → w.2 ≤ s.completed

/-- No submission waits for a semaphore without a signal of its own, and no semaphore is signaled again
before a submission has waited for it. -/
def OneWaitPerSignal (s : State slots) : Prop :=
  ∀ i, waited s.waits i ≤ s.signals.count i ∧ s.signals.count i ≤ waited s.waits i + 1

/-- Presenting never waits for a semaphore without a signal of its own, and no semaphore for presenting is signaled
again before presenting has waited for it. -/
def OneWaitPerFrame (s : State slots) : Prop :=
  ∀ image, s.shown.count image ≤ s.rendered.count image ∧ s.rendered.count image ≤ s.shown.count image + 1

/-- Unless the images must be made again, the device holds exactly the image that the system has lent
and not got back. The next submission waits for the semaphore of its acquisition. -/
def HoldsLent (s : State slots) : Prop :=
  s.chain.stale = false → s.lent = s.chain.held.toList.map (·, s.chain.ring.next)

/-- The held image has not been destroyed. -/
def HeldIsCurrent (s : State slots) : Prop :=
  ∀ image, s.chain.held = some image → image.generation = s.generation

/-- The GPU has at most `slots` frames left to do. -/
def InFlight (s : State slots) : Prop :=
  s.frames.countP (s.completed < ·.2) ≤ slots

/-- Every submission that draws to a destroyed image has finished, or has stopped with the device. -/
def NeverDestroyedInUse (s : State slots) : Prop :=
  ∀ f ∈ s.frames, f.1.generation ≠ s.generation → f.2 ≤ s.completed ∨ s.lost = true

/-! ## Why it holds -/

/-- What the device knows about the system, unless it only knows that it must start again. -/
structure Known (s : State slots) : Prop where
  /-- The semaphore of the held image is the only one with a signal that nothing has waited for. -/
  signals : ∀ i, s.signals.count i =
    waited s.waits i + if s.chain.held.isSome ∧ i = s.chain.ring.next then 1 else 0
  waits : ∀ w ∈ s.waits, w.2 ≤ s.chain.ring.waiter[w.1]
  frames : ∀ f ∈ s.frames, s.completed < f.2 → ∃ i : Fin slots, s.chain.ring.waiter[i] = f.2
  /-- Only the image that was just drawn has a signal that presenting has not waited for. -/
  shown : ∀ image, s.rendered.count image = s.shown.count image + if s.drawn = some image then 1 else 0

structure Inv (s : State slots) : Prop where
  waiter_le : ∀ i : Fin slots, s.chain.ring.waiter[i] ≤ s.submitted
  frames_le : ∀ f ∈ s.frames, f.2 ≤ s.submitted
  distinct : (s.frames.map (·.2)).Nodup
  stale_held : s.chain.stale = true → s.chain.held = none
  drawn_stale : ∀ image, s.drawn = some image → s.chain.stale = true ∧ ∃ slot, s.lent = [(image, slot)]
  held_free : s.chain.held.isSome → s.chain.ring.blocker ≤ s.completed
  known : s.chain.stale = false ∨ s.drawn.isSome → Known s
  signaled : NeverSignaledInUse s
  one_wait : OneWaitPerSignal s
  one_show : OneWaitPerFrame s
  holds : HoldsLent s
  current : HeldIsCurrent s
  in_flight : InFlight s
  destroyed : NeverDestroyedInUse s

/-- The ring remembers every unfinished frame, and it has room for `slots` of them. -/
private theorem inFlight_of_known {s : State slots} (hd : (s.frames.map (·.2)).Nodup) (hk : Known s) :
    InFlight s := by
  have hs := List.Nodup.length_le_of_subset
    (((List.filter_sublist (l := s.frames) (p := fun f => s.completed < f.2)).map (·.2)).nodup hd)
    (l₂ := s.chain.ring.waiter.toList) fun p hp => by
      obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hp
      obtain ⟨hf, hc⟩ := List.mem_filter.1 hf
      obtain ⟨i, hi⟩ := hk.frames f hf (by simpa using hc)
      rw [← hi]
      simp
  simpa [InFlight, List.countP_eq_length_filter] using hs

/-- Nothing but time has passed. -/
private theorem Inv.later {s : State slots} (h : Inv s) {submitted completed : Nat}
    (h1 : s.submitted ≤ submitted) (h2 : s.completed ≤ completed) :
    Inv { s with submitted, completed } where
  waiter_le i := Nat.le_trans (h.waiter_le i) h1
  frames_le f hf := Nat.le_trans (h.frames_le f hf) h1
  distinct := h.distinct
  stale_held := h.stale_held
  drawn_stale := h.drawn_stale
  held_free hh := Nat.le_trans (h.held_free hh) h2
  known hk :=
    let k := h.known hk
    ⟨k.signals, k.waits, fun f hf hc => k.frames f hf (Nat.lt_of_le_of_lt h2 hc), k.shown⟩
  signaled i hi w hw hwi := Nat.le_trans (h.signaled i hi w hw hwi) h2
  one_wait := h.one_wait
  one_show := h.one_show
  holds := h.holds
  current := h.current
  in_flight := by
    refine Nat.le_trans (List.countP_mono_left fun f _ hf => ?_) h.in_flight
    simp only [decide_eq_true_eq] at hf ⊢
    exact Nat.lt_of_le_of_lt h2 hf
  destroyed f hf hg := (h.destroyed f hf hg).imp_left (Nat.le_trans · h2)

theorem inv_init (s : State slots) (h : Init s) : Inv s := by
  cases h
  constructor <;> simp [NeverSignaledInUse, OneWaitPerSignal, OneWaitPerFrame, HoldsLent, HeldIsCurrent, InFlight,
    NeverDestroyedInUse, waited]

private theorem inv_configure {s t : State slots} (h : Inv s) (hn : Configure s t) : Inv t := by
  cases hn with
  | done window size due idle =>
    have hf : ∀ f ∈ s.frames, f.2 ≤ s.completed ∨ s.lost = true ∧ size = (0, 0) := fun f hf =>
      idle.imp_left (Nat.le_trans (h.frames_le f hf))
    exact {
      waiter_le := by simp [SwapchainState.configured]
      frames_le := h.frames_le
      distinct := h.distinct
      stale_held := fun _ => rfl
      drawn_stale := by simp
      held_free := by simp [SwapchainState.configured]
      known := fun hk => ⟨by simp [waited, SwapchainState.configured], by simp,
        fun f hm hc => (hf f hm).elim (absurd · (Nat.not_le.2 hc)) fun ⟨_, hs⟩ => by
          simp [SwapchainState.configured, hs] at hk, by simp⟩
      signaled := by simp [NeverSignaledInUse]
      one_wait := by simp [OneWaitPerSignal, waited]
      one_show := by simp [OneWaitPerFrame]
      holds := fun _ => rfl
      current := by simp [HeldIsCurrent, SwapchainState.configured]
      in_flight := h.in_flight
      destroyed := fun f hm _ => (hf f hm).imp_right (·.1) }
  | nothing window due =>
    exact {
      waiter_le := by simp [SwapchainState.configured]
      frames_le := h.frames_le
      distinct := h.distinct
      stale_held := fun _ => rfl
      drawn_stale := by simp
      held_free := by simp [SwapchainState.configured]
      known := by simp [SwapchainState.configured]
      signaled := h.signaled
      one_wait := h.one_wait
      one_show := h.one_show
      holds := by simp [HoldsLent, SwapchainState.configured]
      current := by simp [HeldIsCurrent, SwapchainState.configured]
      in_flight := h.in_flight
      destroyed := h.destroyed }

private theorem inv_acquire {s t : State slots} (h : Inv s) (hn : Acquire s t) : Inv t := by
  cases hn with
  | image window slot blocker index due reached =>
    obtain ⟨hs, hh, rfl, rfl⟩ := SwapchainState.needs_acquire due
    have hk := h.known (.inl hs)
    have hl : s.lent = [] := by simpa [hh] using h.holds hs
    have hd : s.drawn = none := by
      cases hd : s.drawn with
      | none => rfl
      | some image => simp [(h.drawn_stale image hd).1] at hs
    have hc : ∀ i, s.signals.count i = waited s.waits i := by simpa [hh] using hk.signals
    have hc' : ∀ i, (s.chain.ring.next :: s.signals).count i =
        waited s.waits i + if i = s.chain.ring.next then 1 else 0 := by
      intro i
      simp [List.count_cons, hc i, @eq_comm _ i]
    exact {
      waiter_le := h.waiter_le
      frames_le := h.frames_le
      distinct := h.distinct
      stale_held := by simp [SwapchainState.acquired]
      drawn_stale := by simp [hd]
      held_free := fun _ => reached
      known := fun _ => ⟨by simpa [SwapchainState.acquired] using hc', hk.waits, hk.frames, hk.shown⟩
      signaled := by
        rintro i hi ⟨j, p⟩ hw rfl
        have hj : j = s.chain.ring.next := Classical.byContradiction fun hne => by
          simp [hc' j, hne] at hi
        subst hj
        exact Nat.le_trans (hk.waits _ hw) reached
      one_wait := by
        intro i
        simp only [hc' i]
        split <;> omega
      one_show := h.one_show
      holds := fun _ => by simp [SwapchainState.acquired, hl]
      current := by simp [HeldIsCurrent, SwapchainState.acquired]
      in_flight := h.in_flight
      destroyed := h.destroyed }
  | outdated window slot blocker due reached =>
    obtain ⟨hs, hh, rfl, rfl⟩ := SwapchainState.needs_acquire due
    have hd : s.drawn = none := by
      cases hd : s.drawn with
      | none => rfl
      | some image => simp [(h.drawn_stale image hd).1] at hs
    exact {
      waiter_le := h.waiter_le
      frames_le := h.frames_le
      distinct := h.distinct
      stale_held := fun _ => rfl
      drawn_stale := by simp [hd]
      held_free := by simp [SwapchainState.acquired]
      known := by simp [SwapchainState.acquired, hd]
      signaled := h.signaled
      one_wait := h.one_wait
      one_show := h.one_show
      holds := by simp [HoldsLent, SwapchainState.acquired]
      current := by simp [HeldIsCurrent, SwapchainState.acquired]
      in_flight := h.in_flight
      destroyed := h.destroyed }

private theorem inv_frame {s t : State slots} (h : Inv s) (hn : Frame s t) : Inv t := by
  cases hn with
  | mk window image slot point due borrowed new =>
    obtain ⟨hs, hh⟩ := SwapchainState.needs_draw due
    have hk := h.known (.inl hs)
    have hl : s.lent = [(image, s.chain.ring.next)] := by simpa [hh] using h.holds hs
    obtain rfl : slot = s.chain.ring.next := by simpa [hl] using borrowed
    have hdrawn : s.drawn = none := by
      cases hd : s.drawn with
      | none => rfl
      | some image => simp [(h.drawn_stale image hd).1] at hs
    have hfree : s.chain.ring.blocker ≤ s.completed := h.held_free (by simp [hh])
    have hw : ∀ i : Fin slots, (s.chain.submitted point).ring.waiter[i] =
        if s.chain.ring.next = i then point else s.chain.ring.waiter[i] := by
      intro i
      simp [SwapchainState.submitted, AcquireRing.submitted, Vector.getElem_set, Fin.ext_iff]
    have hd : (((image, point) :: s.frames).map (·.2)).Nodup := by
      refine List.nodup_cons.2 ⟨fun hm => ?_, h.distinct⟩
      obtain ⟨f, hf, he⟩ := List.mem_map.1 hm
      have hp : f.2 = point := he
      exact Nat.not_lt.2 (hp ▸ h.frames_le f hf) new.1
    have hk' : Known { s with
        chain := s.chain.submitted point
        submitted := point
        drawn := some image
        waits := (s.chain.ring.next, point) :: s.waits
        rendered := image :: s.rendered
        frames := (image, point) :: s.frames } := by
      refine ⟨fun i => ?_, fun w hm => ?_, fun f hf hc => ?_, fun i => ?_⟩
      · simp [hk.signals i, hh, waited, SwapchainState.submitted, List.countP_cons, @eq_comm _ i]
      · rw [hw]
        split
        · rcases List.mem_cons.1 hm with rfl | hm
          · exact Nat.le_refl _
          · exact Nat.le_trans (Nat.le_trans (hk.waits w hm) (h.waiter_le _)) (Nat.le_of_lt new.1)
        · rcases List.mem_cons.1 hm with rfl | hm
          · exact absurd rfl ‹_›
          · exact hk.waits w hm
      · rcases List.mem_cons.1 hf with rfl | hf
        · exact ⟨s.chain.ring.next, by simp [hw]⟩
        · obtain ⟨i, hi⟩ := hk.frames f hf hc
          refine ⟨i, ?_⟩
          rw [hw, ite_eq_right, hi]
          rintro rfl
          exact Nat.not_lt.2 hfree (Nat.lt_of_lt_of_eq hc hi.symm)
      · simp [List.count_cons, hk.shown i, hdrawn]
    exact {
      waiter_le := by
        intro i
        rw [hw]
        split
        · exact Nat.le_refl _
        · exact Nat.le_trans (h.waiter_le i) (Nat.le_of_lt new.1)
      frames_le := by
        intro f hf
        rcases List.mem_cons.1 hf with rfl | hf
        · exact Nat.le_refl _
        · exact Nat.le_trans (h.frames_le f hf) (Nat.le_of_lt new.1)
      distinct := hd
      stale_held := fun _ => rfl
      drawn_stale := by
        rintro _ ⟨⟩
        exact ⟨rfl, _, hl⟩
      held_free := by simp [SwapchainState.submitted]
      known := fun _ => hk'
      signaled := by
        intro i hi
        simp [hk'.signals i, SwapchainState.submitted] at hi
      one_wait := by
        intro i
        simp [hk'.signals i, SwapchainState.submitted]
      one_show := by
        intro i
        rw [hk'.shown i]
        split <;> omega
      holds := by simp [HoldsLent, SwapchainState.submitted]
      current := by simp [HeldIsCurrent, SwapchainState.submitted]
      in_flight := inFlight_of_known hd hk'
      destroyed := by
        intro f hf hg
        rcases List.mem_cons.1 hf with rfl | hf
        · exact absurd (h.current image hh) hg
        · exact h.destroyed f hf hg }

private theorem inv_present {s t : State slots} (h : Inv s) (hn : Present s t) : Inv t := by
  cases hn with
  | returns image outdated due =>
    obtain ⟨hs, slot, hl⟩ := h.drawn_stale image due
    have hh := h.stale_held hs
    have hk := h.known (.inr (by simp [due]))
    have hc : ∀ i, s.rendered.count i = (image :: s.shown).count i := by
      intro i
      simp [hk.shown i, due, List.count_cons]
    exact {
      waiter_le := h.waiter_le
      frames_le := h.frames_le
      distinct := h.distinct
      stale_held := fun _ => hh
      drawn_stale := by simp
      held_free := by simp [SwapchainState.presented, hh]
      known := fun _ => ⟨hk.signals, hk.waits, hk.frames, by simpa using hc⟩
      signaled := h.signaled
      one_wait := h.one_wait
      one_show := fun i => by simp only [hc i]; omega
      holds := fun _ => by simp [SwapchainState.presented, hh, hl]
      current := h.current
      in_flight := h.in_flight
      destroyed := h.destroyed }
  | throws image due =>
    obtain ⟨hs, slot, hl⟩ := h.drawn_stale image due
    exact { h with
      drawn_stale := by simp
      known := by simp [hs]
      signaled := h.signaled
      one_wait := h.one_wait
      one_show := h.one_show
      holds := h.holds
      current := h.current
      in_flight := h.in_flight
      destroyed := h.destroyed }

theorem inv_next (s t : State slots) (h : Inv s) (hn : Next s t) : Inv t := by
  rcases hn with hn | hn | hn | hn | hn | hn | hn | hn
  · exact inv_configure h hn
  · exact inv_acquire h hn
  · exact inv_frame h hn
  · cases hn; exact h
  · exact inv_present h hn
  · obtain ⟨point, new⟩ := hn
    exact h.later (Nat.le_of_lt new.1) (Nat.le_refl _)
  · obtain ⟨point, hp⟩ := hn
    exact h.later (Nat.le_refl _) (Nat.le_of_lt hp)
  · cases hn
    exact { h with
      known := fun hk => let k := h.known hk; ⟨k.signals, k.waits, k.frames, k.shown⟩
      signaled := h.signaled
      one_wait := h.one_wait
      one_show := h.one_show
      holds := h.holds
      current := h.current
      in_flight := h.in_flight
      destroyed := fun _ _ _ => .inr rfl }

theorem inv_always {b : Behavior (State slots)} (h : Spec Init Next b) : (□(now Inv)) b :=
  invariant inv_init inv_next h

/-! ## The theorems -/

variable {b : Behavior (State slots)}

/-- **No semaphore is signaled in use.** While an acquisition may signal a semaphore, every submission
that ever waited for that semaphore has finished. -/
theorem never_signaled_in_use (h : Spec Init Next b) : (□(now NeverSignaledInUse)) b :=
  fun n => (inv_always h n).signaled

/-- **One wait for each signal.** -/
theorem one_wait_per_signal (h : Spec Init Next b) : (□(now OneWaitPerSignal)) b :=
  fun n => (inv_always h n).one_wait

/-- **One wait for each frame.** Presenting waits once for the semaphore that drawing has signaled. -/
theorem one_wait_per_frame (h : Spec Init Next b) : (□(now OneWaitPerFrame)) b :=
  fun n => (inv_always h n).one_show

/-- **No image is lost.** The device holds what the system has lent, or it makes new images. -/
theorem holds_lent (h : Spec Init Next b) : (□(now HoldsLent)) b :=
  fun n => (inv_always h n).holds

/-- **A held image is of the current generation.** -/
theorem held_is_current (h : Spec Init Next b) : (□(now HeldIsCurrent)) b :=
  fun n => (inv_always h n).current

/-- **At most `slots` frames of the window are in flight.** Another window has a `State` of its own. -/
theorem frames_in_flight (h : Spec Init Next b) : (□(now InFlight)) b :=
  fun n => (inv_always h n).in_flight

/-- **No image is destroyed in use.** The GPU has finished every frame of a destroyed image, or the device is lost, and
nothing runs. -/
theorem never_destroyed_in_use (h : Spec Init Next b) : (□(now NeverDestroyedInUse)) b :=
  fun n => (inv_always h n).destroyed

/-- On a lost device, the images can always be destroyed, without a wait. -/
theorem lost_can_destroy (s : State slots) (lost : s.lost = true) :
    ∃ t, Configure s t ∧ t.lent = [] ∧ t.generation = s.generation + 1 :=
  ⟨_, .done s (s.chain.windowSize.1 + 1, 0) (0, 0) (by
    have : (s.chain.windowSize != (s.chain.windowSize.1 + 1, 0)) = true := by
      simp [bne_iff_ne, Prod.ext_iff]
    simp [SwapchainState.needs, this]) (.inr ⟨lost, rfl⟩), rfl, rfl⟩

/-- The image that a frame gets is one that the system has lent, together with the semaphore that the
submission will wait for. So a `Frame` step is possible whenever `needs` asks for one. -/
theorem draws_lent (h : Spec Init Next b) : (□(now fun s => ∀ window image,
    s.chain.needs window = .draw image → (image, s.chain.ring.next) ∈ s.lent)) b := by
  intro n window image due
  obtain ⟨hs, hh⟩ := SwapchainState.needs_draw due
  rw [(inv_always h n).holds hs, hh]
  simp

/-- The image that is presented is one that the system has lent and not got back. -/
theorem presents_lent (h : Spec Init Next b) :
    (□(now fun s => ∀ image, s.drawn = some image → ∃ slot, (image, slot) ∈ s.lent)) b := by
  intro n image due
  obtain ⟨_, slot, hl⟩ := (inv_always h n).drawn_stale image due
  exact ⟨slot, by rw [hl]; simp⟩

/-- An acquisition waits only for what was submitted, so its wait ends when the GPU gets there. -/
theorem blocker_submitted (h : Spec Init Next b) :
    (□(now fun s => s.chain.ring.blocker ≤ s.submitted)) b :=
  fun n => (inv_always h n).waiter_le _

/-! ## Each rule is needed

A program that may also do one thing wrong breaks one of the theorems. Each proof is a run that does. -/

/-- Some run from the initial state gets here. -/
private inductive Reaches (next : State slots → State slots → Prop) : State slots → Prop where
  | init : Reaches next {}
  | step {s t} (before : Reaches next s) (h : next s t) : Reaches next t

private theorem Reaches.behavior {next : State slots → State slots → Prop} {s : State slots}
    (h : Reaches next s) : ∃ b, Spec Init next b ∧ ∃ n, ∀ m, n ≤ m → b m = s := by
  induction h with
  | init => exact ⟨fun _ => {}, ⟨rfl, fun _ => .inr rfl⟩, 0, fun _ _ => rfl⟩
  | @step s t _ hst ih =>
    obtain ⟨b, ⟨h0, hb⟩, n, hn⟩ := ih
    refine ⟨fun m => if m ≤ n then b m else t, ⟨by simpa using h0, fun m => ?_⟩, n + 1,
      fun m hm => ite_eq_right (by omega)⟩
    show next (if m ≤ n then b m else t) (if m + 1 ≤ n then b (m + 1) else t) ∨
      (if m + 1 ≤ n then b (m + 1) else t) = if m ≤ n then b m else t
    by_cases h1 : m + 1 ≤ n
    · rw [ite_eq_left h1, ite_eq_left (Nat.le_of_succ_le h1)]
      exact hb m
    · rw [ite_eq_right h1]
      split
      · rw [hn m (by omega)]
        exact .inl hst
      · exact .inr rfl

/-- With the action `wrong` as well, `P` does not always hold. -/
def Breaks (wrong : State slots → State slots → Prop) (P : State slots → Prop) : Prop :=
  ∃ b, Spec Init (fun s t => Next s t ∨ wrong s t) b ∧ ¬ (□(now P)) b

private theorem breaks {wrong : State slots → State slots → Prop} {P : State slots → Prop}
    {s : State slots} (h : Reaches (fun s t => Next s t ∨ wrong s t) s) (hs : ¬ P s) : Breaks wrong P := by
  obtain ⟨b, hb, n, hn⟩ := h.behavior
  exact ⟨b, hb, fun hp => hs (hn n (Nat.le_refl _) ▸ hp n)⟩

/-- The images are made, and the first one is acquired. -/
private theorem reaches_held (wrong : State slots → State slots → Prop) :
    Reaches (fun s t => Next s t ∨ wrong s t)
      { chain := { width := 1, height := 1, windowSize := (1, 1), stale := false, held := some ⟨1, 0⟩ }
        generation := 1, lent := [(⟨1, 0⟩, 0)], signals := [0] } :=
  .step (.step .init (.inl (.inl (.done _ (1, 1) (1, 1) rfl (.inl (Nat.le_refl _))))))
    (.inl (.inr (.inl (.image _ (1, 1) 0 0 0
      (by simp [SwapchainState.needs, SwapchainState.configured, AcquireRing.blocker]) (Nat.le_refl _)))))

/-- The first frame is submitted as well. -/
private theorem reaches_drawn (wrong : State slots → State slots → Prop) :
    Reaches (fun s t => Next s t ∨ wrong s t)
      { chain := { width := 1, height := 1, windowSize := (1, 1), ring := ({} : AcquireRing slots).submitted 1 }
        submitted := 1, generation := 1, lent := [(⟨1, 0⟩, 0)], drawn := some ⟨1, 0⟩, signals := [0]
        waits := [(0, 1)], rendered := [⟨1, 0⟩], frames := [(⟨1, 0⟩, 1)] } :=
  .step (reaches_held wrong)
    (.inl (.inr (.inr (.inl (.mk _ (1, 1) ⟨1, 0⟩ 0 1 rfl (by simp) (by simp))))))

/-- The function of a frame throws, and the image is forgotten. -/
inductive Forget : State slots → State slots → Prop where
  | mk (s) (window : Nat × Nat) (image : Image) (due : s.chain.needs window = .draw image) :
      Forget s { s with chain := { s.chain with held := none } }

/-- The image is never drawn to and never presented, so the system never gets it back. After a few
such frames it has none left, and the next acquisition waits forever. -/
theorem forget_loses_image : Breaks (slots := slots) Forget HoldsLent :=
  breaks (.step (reaches_held _) (.inr (.mk _ (1, 1) _ rfl))) (by simp [HoldsLent])

/-- Presenting throws, and the images do not count as stale. -/
inductive PresentThrowsUnnoticed : State slots → State slots → Prop where
  | mk (s) (image : Image) (due : s.drawn = some image) :
      PresentThrowsUnnoticed s { s with chain := s.chain.presented false, drawn := none }

/-- The image is lost in the same way. So `submitted` makes the images stale before presenting, and
only `presented` takes that back. -/
theorem present_throws_unnoticed_loses_image :
    Breaks (slots := slots) PresentThrowsUnnoticed HoldsLent :=
  breaks (.step (reaches_drawn _) (.inr (.mk _ _ rfl))) (by simp [HoldsLent, SwapchainState.presented])

/-- The system says that the images no longer fit the window, and the device takes that for a failure of presenting,
which it may try again. -/
inductive PresentUnnoted : State slots → State slots → Prop where
  | mk (s) (image : Image) (due : s.drawn = some image) : PresentUnnoted s { s with shown := image :: s.shown }

/-- But presenting has waited for the semaphore even then. The second one waits for a signal that is gone. -/
theorem present_unnoted_waits_twice : Breaks (slots := slots) PresentUnnoted OneWaitPerFrame :=
  breaks (.step (.step (reaches_drawn _) (.inr (.mk _ _ rfl)))
      (.inl (.inr (.inr (.inr (.inr (.inl (.returns _ ⟨1, 0⟩ true rfl))))))))
    fun h => by simpa using (h ⟨1, 0⟩).1

/-- A submission is accepted, but the device fails before it has noted that. -/
inductive FrameUnnoted : State slots → State slots → Prop where
  | mk (s) (window : Nat × Nat) (image : Image) (slot : Fin slots) (point : Nat)
      (due : s.chain.needs window = .draw image) (borrowed : (image, slot) ∈ s.lent)
      (new : s.submitted < point ∧ s.completed < point) :
      FrameUnnoted s { s with
        submitted := point
        waits := (slot, point) :: s.waits
        rendered := image :: s.rendered
        frames := (image, point) :: s.frames }

/-- The next frame draws to the same image, and waits for a signal that is gone. Its submission never
starts. -/
theorem frame_unnoted_waits_twice : Breaks (slots := slots) FrameUnnoted OneWaitPerSignal :=
  breaks (.step (.step (reaches_held _) (.inr (.mk _ (1, 1) ⟨1, 0⟩ 0 1 rfl (by simp) (by simp))))
      (.inl (.inr (.inr (.inl (.mk _ (1, 1) ⟨1, 0⟩ 0 2 rfl (by simp) (by simp)))))))
    fun h => by simpa [waited] using (h 0).1

/-- A submission is accepted, but the ring does not go on to the next semaphore. -/
inductive FrameKeepsSemaphore : State slots → State slots → Prop where
  | mk (s) (window : Nat × Nat) (image : Image) (slot : Fin slots) (point : Nat)
      (due : s.chain.needs window = .draw image) (borrowed : (image, slot) ∈ s.lent)
      (new : s.submitted < point ∧ s.completed < point) :
      FrameKeepsSemaphore s { s with
        chain := { s.chain.submitted point with ring := s.chain.ring }
        submitted := point
        drawn := some image
        waits := (slot, point) :: s.waits
        rendered := image :: s.rendered
        frames := (image, point) :: s.frames }

/-- The next acquisition signals a semaphore that this submission may still wait for. -/
theorem frame_keeps_semaphore_signals_in_use :
    Breaks (slots := slots) FrameKeepsSemaphore NeverSignaledInUse :=
  breaks (.step (.step (.step (reaches_held _)
      (.inr (.mk _ (1, 1) ⟨1, 0⟩ 0 1 rfl (by simp) (by simp))))
      (.inl (.inr (.inr (.inr (.inr (.inl (.returns _ ⟨1, 0⟩ false rfl))))))))
      (.inl (.inr (.inl (.image _ (1, 1) 0 0 0
        (by simp [SwapchainState.needs, SwapchainState.submitted, SwapchainState.presented,
          AcquireRing.blocker]) (Nat.le_refl _))))))
    fun h => by simpa using h 0 (by simp [waited]) (0, 1) (by simp) rfl

/-- The old images are destroyed without waiting for the GPU, although the device is not lost. -/
inductive ConfigureEarly : State slots → State slots → Prop where
  | mk (s) (window size : Nat × Nat) (due : s.chain.needs window = .configure) (working : s.lost = false) :
      ConfigureEarly s { s with
        chain := .configured window size
        generation := s.generation + 1
        lent := [], drawn := none, signals := [], waits := [], rendered := [], shown := [] }

/-- A frame that the GPU has not finished still draws to one of them. -/
theorem configure_early_destroys_in_use :
    Breaks (slots := slots) ConfigureEarly NeverDestroyedInUse :=
  breaks (.step (.step (reaches_drawn _)
      (.inl (.inr (.inr (.inr (.inr (.inl (.returns _ ⟨1, 0⟩ true rfl))))))))
      (.inr (.mk _ (1, 1) (1, 1) rfl rfl)))
    fun h => by simpa using h (⟨1, 0⟩, 1) (by simp) (by simp)

/-- The images are made again, and the held one is kept. -/
inductive ConfigureKeepsHeld : State slots → State slots → Prop where
  | mk (s) (window size : Nat × Nat) (due : s.chain.needs window = .configure)
      (idle : s.submitted ≤ s.completed) :
      ConfigureKeepsHeld s { s with
        chain := { (.configured window size : SwapchainState slots Image) with held := s.chain.held }
        generation := s.generation + 1
        lent := [], drawn := none, signals := [], waits := [], rendered := [], shown := [] }

/-- The next frame would draw to an image that is gone. -/
theorem configure_keeps_held_is_outdated :
    Breaks (slots := slots) ConfigureKeepsHeld HeldIsCurrent :=
  breaks (.step (reaches_held _) (.inr (.mk _ (2, 2) (2, 2) rfl (Nat.le_refl _))))
    fun h => by simpa using h ⟨1, 0⟩ rfl

end LRHI.Spec.Swapchain
