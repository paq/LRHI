module

public import LRHI.Core.HandleTable
public import LRHI.Core.Heap
public import LRHI.Core.Retire
public import LRHI.Temporal.Basic

/-!
# The memory of resources over time

A destroyed resource keeps its memory until the GPU reaches its retirement clock. This protects all
uses provided that the clock covers them. The model shares `Arena.alloc`, `HandleTable` and
`RetireQueue.collect` with `LRHI.Device`. `Arena.releaseAll` models the device's loop over collected
placements, calling `Arena.release` for each. Resources that share memory on purpose are left out.

The last section drops the queue and frees memory at once. Then two resources that the GPU still
uses can get the same memory.
-/

@[expose] public section

namespace LRHI.Spec.Memory

open Temporal

/-- What the device knows of the memory of a resource: the key and the place. -/
abbrev Resource (κ : Type) := κ × Placement

structure State (κ ρ τ : Type) where
  arena : Arena κ ρ := {}
  table : HandleTable τ (Resource κ) := {}
  queue : RetireQueue (Resource κ) := {}
  submitted : Clock := {}
  completed : Clock := {}
  /-- Everything ever destroyed, with the clock it was retired with. The program does not keep this. -/
  destroyed : List (Clock × Resource κ) := []

variable {κ ρ τ : Type}

/-- Everything that has memory: the resources in the table, and those that wait in the queue. -/
def State.owners (s : State κ ρ τ) : List (Resource κ) :=
  s.table.values ++ s.queue.pending.map (·.2)

/-- Everything whose memory the GPU may still use: the resources in the table, and those that were
destroyed with a clock that it has not passed. -/
def State.inUse (s : State κ ρ τ) : List (Resource κ) :=
  s.table.values ++ (s.destroyed.filter fun e => !e.1.le s.completed).map (·.2)

/-- Place a resource, in a new heap if no other has room, and store it in the table. -/
inductive Create [DecidableEq κ] : State κ ρ τ → State κ ρ τ → Prop where
  | fits (s) {key : κ} {size align : Nat} {native : ρ} {p : Placement} {arena : Arena κ ρ}
      (place : s.arena.alloc key size align = some (native, p, arena)) :
      Create s { s with arena, table := (s.table.insert (key, p)).1 }
  | grows (s) {key : κ} {size align capacity : Nat} {made native : ρ} {p : Placement} {arena : Arena κ ρ}
      (full : s.arena.alloc key size align = none)
      (place : (s.arena.grow key made capacity).alloc key size align = some (native, p, arena)) :
      Create s { s with arena, table := (s.table.insert (key, p)).1 }

/-- Make a heap and place nothing in it. This happens when creating a resource fails halfway. -/
inductive Grow : State κ ρ τ → State κ ρ τ → Prop where
  | mk (s) (key : κ) (made : ρ) (capacity : Nat) :
      Grow s { s with arena := s.arena.grow key made capacity }

/-- Invalidate the handle, and let the memory wait for the clock `last`. The theorems here hold for every
clock. `LRHI.Spec.Lifetime` proves coverage of all uses for the per-queue model. -/
inductive Destroy : State κ ρ τ → State κ ρ τ → Prop where
  | mk (s) {h : Handle τ} {r : Resource κ} (last : Clock) (found : s.table.get? h = some r) :
      Destroy s { s with
        table := s.table.erase h
        queue := s.queue.retire last r
        destroyed := (last, r) :: s.destroyed }

/-- Free the memory covered by the observed clock. Progress may have advanced since it was read. -/
inductive Collect [DecidableEq κ] : State κ ρ τ → State κ ρ τ → Prop where
  | mk (s) (seen : Clock) (behind : seen.le s.completed = true) : Collect s { s with
      queue := (s.queue.collect seen).2
      arena := (s.arena.releaseAll ((s.queue.collect seen).1.map (·.2.2))).2 }

inductive Submit : State κ ρ τ → State κ ρ τ → Prop where
  | mk (s) (q : Queue) (n : Nat) (later : s.submitted.get q < n) :
      Submit s { s with submitted := s.submitted.set q n }

/-- One queue gets further, by one submission or by several. -/
inductive Complete : State κ ρ τ → State κ ρ τ → Prop where
  | mk (s) (q : Queue) (n : Nat) (further : s.completed.get q < n) (le : n ≤ s.submitted.get q) :
      Complete s { s with completed := s.completed.set q n }

def Init (s : State κ ρ τ) : Prop := s = {}

def Next [DecidableEq κ] (s t : State κ ρ τ) : Prop :=
  Create s t ∨ Grow s t ∨ Destroy s t ∨ Collect s t ∨ Submit s t ∨ Complete s t

structure Inv (s : State κ ρ τ) : Prop where
  completed_le : s.completed.le s.submitted = true
  holds : s.arena.Holds s.owners
  /-- What the GPU has not passed is still in the queue. -/
  waiting : (s.destroyed.filter fun e => !e.1.le s.completed) =
    s.queue.pending.filter fun e => !e.1.le s.completed

private theorem le_set {c : Clock} {q : Queue} {n : Nat} (h : c.get q < n) : c.le (c.set q n) = true :=
  Clock.le_iff.2 fun r => by
    rw [Clock.get_set]
    split
    · rename_i he; exact he ▸ Nat.le_of_lt h
    · exact Nat.le_refl _

/-- What is unfinished later was unfinished before. -/
private theorem filter_unfinished {β : Type} {c d : Clock} (h : c.le d = true) (l : List (Clock × β)) :
    (l.filter fun e => !e.1.le c).filter (fun e => !e.1.le d) = l.filter fun e => !e.1.le d := by
  rw [List.filter_filter]
  refine List.filter_congr fun e _ => ?_
  cases h1 : e.1.le c
  · simp
  · simp [Clock.le_trans h1 h]

private theorem create_holds [DecidableEq κ] {s : State κ ρ τ} {a arena : Arena κ ρ} {key : κ}
    {size align : Nat} {native : ρ} {p : Placement} (hh : a.Holds s.owners)
    (place : a.alloc key size align = some (native, p, arena)) :
    arena.Holds (State.owners { s with arena, table := (s.table.insert (key, p)).1 }) :=
  (hh.alloc place).2.2.2.perm ((s.table.values_insert (key, p)).symm.append_right _)

theorem inv_next [DecidableEq κ] (s t : State κ ρ τ) (h : Inv s) (hn : Next s t) : Inv t := by
  obtain ⟨h1, h2, h3⟩ := h
  rcases hn with hn | hn | hn | hn | hn | hn
  · cases hn with
    | fits place => exact ⟨h1, create_holds h2 place, h3⟩
    | grows full place => exact ⟨h1, create_holds (h2.grow ..) place, h3⟩
  · cases hn
    exact ⟨h1, h2.grow .., h3⟩
  · obtain ⟨last, found⟩ := hn
    refine ⟨h1, h2.perm ?_, ?_⟩
    · refine ((HandleTable.values_erase found).append_right _).trans ?_
      simpa [State.owners, RetireQueue.retire] using List.perm_middle.symm
    · simp only [RetireQueue.retire, List.filter_cons, h3]
  · obtain ⟨seen, behind⟩ := hn
    refine ⟨h1, ?_, ?_⟩
    · have : ((s.queue.collect seen).1.map (·.2.2)) = ((s.queue.collect seen).1.map (·.2)).map (·.2) := by
        simp
      simp only [this]
      refine Arena.Holds.releaseAll (h2.perm ?_)
      simp only [State.owners, RetireQueue.collect, List.partition_eq_filter_filter]
      refine List.Perm.trans ?_ (List.perm_append_comm_assoc _ _ _)
      rw [← List.map_append]
      exact ((List.filter_append_perm _ _).symm.map _).append_left _
    · simp only [RetireQueue.collect, List.partition_eq_filter_filter]
      rw [h3]
      exact (filter_unfinished behind _).symm
  · obtain ⟨q, n, later⟩ := hn
    exact ⟨Clock.le_trans h1 (le_set later), h2, h3⟩
  · obtain ⟨q, n, further, le⟩ := hn
    refine ⟨Clock.le_iff.2 fun r => ?_, h2, ?_⟩
    · have := Clock.le_iff.1 h1 r
      rw [Clock.get_set]
      split
      · rename_i he; exact he ▸ le
      · exact this
    · have := congrArg (List.filter fun e => !e.1.le (s.completed.set q n)) h3
      simpa only [filter_unfinished (le_set further)] using this

theorem inv_always [DecidableEq κ] {b : Behavior (State κ ρ τ)} (h : Spec Init Next b) :
    (□(now Inv)) b :=
  invariant (by rintro _ rfl; exact ⟨Clock.le_refl _, Arena.holds_empty, rfl⟩) inv_next h

/-- The GPU never gets ahead of what was submitted, on any queue. -/
theorem completed_le_submitted [DecidableEq κ] {b : Behavior (State κ ρ τ)} (h : Spec Init Next b) :
    (□(now fun s => s.completed.le s.submitted = true)) b :=
  fun n => (inv_always h n).completed_le

/-- **The books are right.** At all times, the arena holds exactly the resources that are in the table or
wait in the queue. So these are pairwise disjoint, and all other memory is free. -/
theorem holds_owners [DecidableEq κ] {b : Behavior (State κ ρ τ)} (h : Spec Init Next b) :
    (□(now fun s => s.arena.Holds s.owners)) b :=
  fun n => (inv_always h n).holds

private theorem Inv.inUse_sublist {s : State κ ρ τ} (h : Inv s) : s.inUse.Sublist s.owners := by
  unfold State.inUse State.owners
  rw [h.waiting]
  exact ((List.filter_sublist).map _).append_left _

/-- **Safety.** At all times, no two resources that the GPU may still use share memory. -/
theorem never_shared [DecidableEq κ] {b : Behavior (State κ ρ τ)} (h : Spec Init Next b) :
    (□(now fun s => s.inUse.Pairwise fun r q => r.2.Disjoint q.2)) b :=
  fun n => (inv_always h n).holds.disjoint.sublist (inv_always h n).inUse_sublist

/-- Two handles that resolve have separate memory. -/
theorem handles_disjoint [DecidableEq κ] {b : Behavior (State κ ρ τ)} (h : Spec Init Next b) :
    (□(now fun s => ∀ g k r q, g ≠ k → s.table.get? g = some r → s.table.get? k = some q →
      r.2.Disjoint q.2)) b := by
  intro n g k r q hne hg hk
  have h1 := (List.pairwise_append.1 (never_shared h n)).1
  have h2 := (HandleTable.values_erase hg).pairwise h1 Placement.Disjoint.symm
  refine (List.pairwise_cons.1 h2).1 q (HandleTable.mem_values.2 ⟨k, ?_⟩)
  rw [HandleTable.get?_erase_of_ne _ hne.symm, hk]

/-- **No block is handed out too early.** As long as the GPU has not passed the clock that a destroyed
resource was retired with, nothing in the table has any of its memory. -/
theorem never_reused_early [DecidableEq κ] {b : Behavior (State κ ρ τ)} (h : Spec Init Next b) :
    (□(now fun s => ∀ e ∈ s.destroyed, e.1.le s.completed = false →
      ∀ k r, s.table.get? k = some r → r.2.Disjoint e.2.2)) b := by
  intro n e he hlt k r hk
  have h1 := (List.pairwise_append.1 (never_shared h n)).2.2
  exact h1 r (HandleTable.mem_values.2 ⟨k, hk⟩) e.2
    (List.mem_map_of_mem (List.mem_filter.2 ⟨he, by simpa using hlt⟩))

/-- **Heaps outlive their resources.** Whatever the GPU may still use lies inside a heap that has the
right key and has not been destroyed. -/
theorem heap_stays [DecidableEq κ] {b : Behavior (State κ ρ τ)} (h : Spec Init Next b) :
    (□(now fun s => ∀ r ∈ s.inUse, ∃ e ∈ s.arena.heaps, e.id = r.2.heap ∧ e.key = r.1 ∧
      r.2.block.stop ≤ e.space.capacity)) b := by
  intro n r hr
  obtain ⟨e, he, h1, h2, _, h3⟩ :=
    (inv_always h n).holds.inside ((inv_always h n).inUse_sublist.subset hr)
  exact ⟨e, he, h1, h2, h3⟩

/-- **Nothing leaks.** When the table and the queue are empty, every heap is one free block again. -/
theorem all_free [DecidableEq κ] {b : Behavior (State κ ρ τ)} (h : Spec Init Next b) :
    (□(now fun s => s.owners = [] → ∀ e ∈ s.arena.heaps, e.space = .empty e.space.capacity)) b := by
  intro n h1 e he
  have h2 := (inv_always h n).holds
  rw [h1] at h2
  exact (h2.space e he).eq_empty

/-- **Other garbage does not matter.** The device has one queue for everything it destroys, and a sampler,
say, has no place in the arena. `f` picks out what has one. Whether it is applied before collecting, as
in this file, or after it, as in the device, the result is the same. -/
theorem collect_filterMap {β γ : Type} (q : RetireQueue β) (f : β → Option γ) (seen : Clock) :
    let pick : List (Clock × β) → List (Clock × γ) := List.filterMap fun e => (f e.2).map (e.1, ·)
    RetireQueue.collect ⟨pick q.pending⟩ seen =
      (pick (q.collect seen).1, ⟨pick (q.collect seen).2.pending⟩) := by
  simp only [RetireQueue.collect, List.partition_eq_filter_filter, List.filter_filterMap,
    List.filterMap_filter, Prod.mk.injEq, RetireQueue.mk.injEq]
  constructor <;>
  · refine congrArg (List.filterMap · q.pending) (funext fun e => ?_)
    cases f e.2 <;> cases h : e.1.le seen <;> simp [h]

/-! ## Without the queue -/

/-- Invalidate the handle, and free the memory at once. -/
inductive EagerDestroy [DecidableEq κ] : State κ ρ τ → State κ ρ τ → Prop where
  | mk (s) {h : Handle τ} {r : Resource κ} (found : s.table.get? h = some r) :
      EagerDestroy s { s with
        table := s.table.erase h
        arena := (s.arena.release r.2).2
        destroyed := (s.submitted, r) :: s.destroyed }

def EagerNext [DecidableEq κ] (s t : State κ ρ τ) : Prop :=
  Create s t ∨ Grow s t ∨ EagerDestroy s t ∨ Collect s t ∨ Submit s t ∨ Complete s t

/-- **The queue is needed.** If destroying a resource frees its memory at once, there is a run in which a
new resource gets memory that the GPU may still use for a destroyed one. -/
theorem eager_shares : ∃ b : Behavior (State Unit Unit Unit), Spec Init EagerNext b ∧
    (◇(now fun s => ∃ e ∈ s.destroyed, e.1.le s.completed = false ∧
      ∃ k r, s.table.get? k = some r ∧ ¬ r.2.Disjoint e.2.2)) b := by
  let heap (free : List Block) : Arena Unit Unit := ⟨[⟨0, (), (), 1, free⟩], 1⟩
  let r : Resource Unit := ((), ⟨0, 0, 1⟩)
  let t1 := ({} : HandleTable Unit (Resource Unit)).insert r
  let t2 := t1.1.erase t1.2
  -- Create a resource, use it, destroy it, and create another one.
  let s1 : State Unit Unit Unit := { arena := heap [], table := t1.1 }
  let s2 : State Unit Unit Unit := { s1 with submitted := ⟨1, 0, 0⟩ }
  let s3 : State Unit Unit Unit := { s2 with
    arena := heap [⟨0, 1⟩], table := t2, destroyed := [(⟨1, 0, 0⟩, r)] }
  let s4 : State Unit Unit Unit := { s3 with arena := heap [], table := (t2.insert r).1 }
  have h1 : Create {} s1 :=
    .grows (size := 1) (align := 1) (capacity := 1) (made := ()) (native := ()) (p := r.2) {} rfl rfl
  have h2 : Submit s1 s2 := .mk s1 .graphics 1 (by decide)
  have h3 : EagerDestroy s2 s3 := .mk s2 (h := t1.2) (r := r) (HandleTable.get?_insert_self ..)
  have h4 : Create s3 s4 := .fits (size := 1) (align := 1) (native := ()) (p := r.2) s3 rfl
  refine ⟨fun | 0 => {} | 1 => s1 | 2 => s2 | 3 => s3 | _ => s4, ⟨rfl, ?_⟩, 4, ?_⟩
  · intro n
    match n with
    | 0 => exact .inl (.inl h1)
    | 1 => exact .inl (.inr (.inr (.inr (.inr (.inl h2)))))
    | 2 => exact .inl (.inr (.inr (.inl h3)))
    | 3 => exact .inl (.inl h4)
    | _ + 4 => exact .inr rfl
  · refine ⟨(⟨1, 0, 0⟩, r), List.mem_singleton.2 rfl, rfl, _, r, HandleTable.get?_insert_self .., ?_⟩
    intro h
    have := h rfl
    simp [Block.Disjoint, Block.stop, r] at this

end LRHI.Spec.Memory
