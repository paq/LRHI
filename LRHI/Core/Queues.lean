module

public import LRHI.Core.Batch
public import LRHI.Core.Timeline

/-!
# Planning over several queues

`Tracker.schedule` models a device with independent queue timelines. It plans barriers, waits and
texture transfers. The model can also advance one submission at a time with `prepare`,
`prepareRelease` and `commit`. `LRHI.Device` uses `planGrouped` with a shared cell map and waits
for the latest device-wide point of the resources it uses. The minimal wait results below apply to
`Tracker.schedule`.

There are two kinds of cells:

- *Shared* cells are buffers. Every queue may use them at any time.
- *Exclusive* cells are the subresources of textures. One queue owns each of them. To move one, its
  owner leaves it in `Layout.common` and releases it, and the other queue waits for that and acquires
  it. Vulkan asks for this, and Direct3D 12 has layouts that only the graphics queue knows.

Each queue has its own `Cells` and plans its barriers with `planGrouped`, as if it were alone. What
another queue wrote reaches it as one finished transition (`Cell.received`), because the submission
waits for a semaphore first. Between two uses on one queue there is no semaphore, and the barriers of
`LRHI/Core/Hazard.lean` order them. A semaphore reaches all of the device, but not the CPU. So a host
read takes a barrier even then.

The main theorems are at the end of the file. They are about a `Run`, which is any sequence of these
operations from the start of a device:

- `Run.raceFree`: no race, on any queue or across them. `Queues.RaceFree` says what that means.
- `Run.hostRead` and `Run.hostVisible`: a barrier has made all writes visible to the CPU before it reads.
- `Run.log`: waits name earlier submissions, clocks are exact, and nothing deadlocks.
- `Run.owner` and `Run.acquire_released`: exclusive cells change hands by the rules.
- `Run.schedule`: all of this holds for whatever `Tracker.schedule` returns.

Trusted, not proved:

- the hazard rules for one queue, and that cells do not share memory;
- that semaphores order the queues as `Synced` in `LRHI/Core/Timeline.lean` says;
- that the native code carries out a `Submission` in this order: waits, acquires, operations, releases,
  signal, and that submissions reach the native queues in the order in which they were planned;
- that `Use.handover` stands for all commands, so that a barrier which starts from it comes after the
  waits and the acquires, and a release comes after the step before it;
- that the first submission that uses an image of a window waits for the semaphore of its acquisition.
-/

@[expose] public section

namespace LRHI

open Race

variable {κ α : Type} [BEq κ] [LawfulBEq κ] [Hashable κ] [LawfulHashable κ]

/-! ## What a device keeps -/

/-- The queue that may use an exclusive cell. -/
inductive Owner where
  /-- The first queue that uses the cell will own it. -/
  | nobody
  | held (q : Queue)
  /-- `source` has released it, and `target` has not acquired it yet. -/
  | moving (source target : Queue)
  deriving Repr, DecidableEq, Inhabited

/-- The queue that owns the cell or is about to. -/
def Owner.holder : Owner → Option Queue
  | .nobody => none
  | .held q => some q
  | .moving _ target => some target

/-- Who has used a cell. A submission is kept as its clock, or `{}` if there is none. The clock says
more than the number of the submission: a queue that waits for it also has all that is in the clock. -/
structure Track where
  /-- The last submission of each queue that used the cell. -/
  used : PerQueue Clock := .build fun _ => {}
  /-- The last submission that wrote it, and its queue. -/
  written : Option (Queue × Clock) := none
  owner : Owner := .nobody
  deriving Repr, DecidableEq, Inhabited

/-- What the next use must come after: every last use if it writes, or else the last write. -/
def Track.needs (tr : Track) (write : Bool) : PerQueue Clock :=
  if write then tr.used
  else .build fun r => match tr.written with
    | some (q, clock) => if q = r then clock else {}
    | none => {}

abbrev Tracks (κ : Type) [BEq κ] [Hashable κ] := Std.HashMap κ Track

def Tracks.get (tracks : Tracks κ) (k : κ) : Track := tracks.getD k {}

/-- What a device keeps about its cells and queues. -/
structure Tracker (κ : Type) [BEq κ] [Hashable κ] where
  /-- What each queue knows of the cells. -/
  cells : PerQueue (Cells κ) := .build fun _ => {}
  tracks : Tracks κ := {}
  /-- The clock of the last submission of each queue. -/
  last : PerQueue Clock := .build fun _ => {}

/-- One native submission: wait, acquire, run the operations, release, signal. -/
structure Submission (κ α : Type) extends Stamp where
  /-- The cells to acquire at the start, each with the queue that released it. -/
  acquires : List (κ × Queue)
  ops : List (Op κ α)
  /-- The cells to release at the end, each with the queue that will acquire it. -/
  releases : List (κ × Queue) := []

/-! ### Lists without repetitions -/

/-- The elements that are not in `seen`, each once. -/
def distinctFrom (seen : Std.HashSet κ) : List κ → List κ
  | [] => []
  | k :: l => if seen.contains k then distinctFrom seen l else k :: distinctFrom (seen.insert k) l

/-- The list without repetitions, in the same order. Takes linear time. -/
def distinct (l : List κ) : List κ := distinctFrom {} l

private theorem distinctFrom_spec (l : List κ) : ∀ seen : Std.HashSet κ,
    (∀ k, k ∈ distinctFrom seen l ↔ k ∈ l ∧ k ∉ seen) ∧ (distinctFrom seen l).Nodup := by
  induction l with
  | nil => intro seen; simp [distinctFrom]
  | cons j l ih =>
    intro seen
    unfold distinctFrom
    split
    · rename_i h
      have h : j ∈ seen := by simpa using h
      refine ⟨fun k => ?_, (ih seen).2⟩
      rw [(ih seen).1, List.mem_cons]
      constructor
      · exact fun ⟨h1, h2⟩ => ⟨.inr h1, h2⟩
      · rintro ⟨rfl | h1, h2⟩
        · exact absurd h h2
        · exact ⟨h1, h2⟩
    · rename_i h
      have h : j ∉ seen := by simpa using h
      constructor
      · intro k
        rw [List.mem_cons, (ih _).1, List.mem_cons, Std.HashSet.mem_insert, beq_iff_eq]
        by_cases hk : k = j
        · subst hk; simp [h]
        · simp [hk, Ne.symm hk]
      · refine List.nodup_cons.2 ⟨fun h1 => ?_, (ih _).2⟩
        exact ((ih _).1 j).1 h1 |>.2 (by simp)

theorem mem_distinct {l : List κ} {k : κ} : k ∈ distinct l ↔ k ∈ l := by
  rw [distinct, (distinctFrom_spec l {}).1]; simp

theorem distinct_nodup (l : List κ) : (distinct l).Nodup := (distinctFrom_spec l {}).2

namespace Tracker

def track (t : Tracker κ) (k : κ) : Track := t.tracks.get k

/-- The last submission of each queue that used the cell, or zero. Once all of them are finished, the
host may use or release the memory. -/
def lastUse (t : Tracker κ) (k : κ) : Clock :=
  let used := (t.track k).used
  ⟨used.graphics.graphics, used.compute.compute, used.copy.copy⟩

/-- A new buffer. Textures need nothing: a cell that is not known is untouched. -/
def create (t : Tracker κ) (k : κ) (layout : Layout) : Tracker κ :=
  { t with cells := t.cells.map fun _ s => s.insert k (.fresh layout), tracks := t.tracks.erase k }

/-- Forget a cell. -/
def erase (t : Tracker κ) (k : κ) : Tracker κ :=
  { t with cells := t.cells.map fun _ s => s.erase k, tracks := t.tracks.erase k }

/-- An image of a window, just acquired from the system. The graphics queue owns it. The first
submission that uses it has to wait for the semaphore of the acquisition. -/
def acquire (t : Tracker κ) (k : κ) (layout : Layout) : Tracker κ :=
  { t with
    cells := t.cells.map fun r s => s.insert k (if r = .graphics then .acquired layout else .received layout)
    tracks := t.tracks.insert k { owner := .held .graphics } }

/-! ### Submitting -/

/-- For each queue, the later of two submissions. -/
def latest (a b : PerQueue Clock) : PerQueue Clock :=
  .build fun r => if (a.get r).get r ≤ (b.get r).get r then b.get r else a.get r

/-- For each queue, the last submission that one of the events must come after. -/
def needs (tracks : Tracks κ) (events : List (κ × Event)) : PerQueue Clock :=
  events.foldl (fun all (k, e) => latest all ((tracks.get k).needs e.isWrite)) (.build fun _ => {})

/-- The cells that a submission with these events has to acquire, each with the queue that released it. -/
def acquires (exclusive : κ → Bool) (tracks : Tracks κ) (events : List (κ × Event)) : List (κ × Queue) :=
  distinct (events.filterMap fun (k, _) =>
    if exclusive k then
      match (tracks.get k).owner with
      | .moving source _ => some (k, source)
      | _ => none
    else none)

/-- Enter a submission on `q` into the tracks of the cells that it uses. -/
def record (exclusive : κ → Bool) (q : Queue) (clock : Clock) (events : List (κ × Event))
    (tracks : Tracks κ) : Tracks κ :=
  events.foldl (fun tracks (k, e) =>
    let tr := tracks.get k
    tracks.insert k {
      used := tr.used.set q clock
      written := if e.isWrite then some (q, clock) else tr.written
      owner := if exclusive k then .held q else tr.owner }) tracks

/-- Note who will acquire the cells that `source` has released. -/
def handTo (source : Queue) (releases : List (κ × Queue)) (tracks : Tracks κ) : Tracks κ :=
  releases.foldl (fun tracks (k, target) =>
    tracks.insert k { tracks.get k with owner := .moving source target }) tracks

/-- Tell another queue what was written. `cells` is what the writing queue knows at the end. -/
def share (cells : Cells κ) (events : List (κ × Event)) (other : Cells κ) : Cells κ :=
  events.foldl (fun other (k, e) =>
    if e.isWrite then other.insert k (.received (cells.get k).layout) else other) other

/-- Plan a submission on `q`: its barriers, its waits, and the cells to acquire. Also returns what `q` knows
afterwards of the cells that `steps` use. The queue must own the exclusive ones among them (`Owned`), and
`handOver` sees to that. The tracker stays as it is until `commit`. -/
def prepare (t : Tracker κ) (exclusive : κ → Bool) (g : Grouping) (q : Queue)
    (steps : List (Step κ α)) : Submission κ α × Cells κ :=
  let (ops, cells) := planGrouped g ((t.cells.get q).only steps) steps
  let events := ops.flatMap flat
  let stamp := Stamp.next (t.last.get q) q (needs t.tracks events)
  ({ stamp with acquires := acquires exclusive t.tracks events, ops }, cells)

/-- The tracker after a submission that was prepared from it. If nothing else refers to `t`, this changes the
cells of the submission in place, and the time for it does not depend on how many others there are. -/
def commit (t : Tracker κ) (exclusive : κ → Bool) (s : Submission κ α) (cells : Cells κ) : Tracker κ :=
  let events := s.ops.flatMap flat
  { cells := t.cells.map fun r known => if r = s.queue then known ∪ cells else share cells events known
    tracks := handTo s.queue s.releases (record exclusive s.queue s.clock events t.tracks)
    last := t.last.set s.queue s.clock }

/-- `prepare` and `commit` in one. -/
def submit (t : Tracker κ) (exclusive : κ → Bool) (g : Grouping) (q : Queue)
    (steps : List (Step κ α)) : Submission κ α × Tracker κ :=
  let (s, cells) := t.prepare exclusive g q steps
  (s, t.commit exclusive s cells)

end Tracker

/-! ### Giving cells to another queue -/

/-- The step with which a queue gives cells away. It leaves them in the layout that all queues know. -/
def releaseStep (payload : α) (keys : List κ) : Step κ α :=
  ⟨payload, (distinct keys).map (·, ⟨Use.handover, .common⟩), by
    simpa [Function.comp_def] using distinct_nodup keys⟩

namespace Tracker

/-- Plan the submission on `source` that gives exclusive cells to `target`. -/
def prepareRelease (t : Tracker κ) (g : Grouping) (payload : α) (source target : Queue) (keys : List κ) :
    Submission κ α × Cells κ :=
  let (s, cells) := t.prepare (fun _ => true) g source [releaseStep payload keys]
  ({ s with releases := (distinct keys).map (·, target) }, cells)

/-- `prepareRelease` and `commit` in one. -/
def release (t : Tracker κ) (g : Grouping) (payload : α) (source target : Queue) (keys : List κ) :
    Submission κ α × Tracker κ :=
  let (s, cells) := t.prepareRelease g payload source target keys
  (s, t.commit (fun _ => true) s cells)

/-- The exclusive cells that `steps` use and that another queue has, for each such queue. -/
def handovers (t : Tracker κ) (exclusive : κ → Bool) (q : Queue) (steps : List (Step κ α)) :
    List (Queue × List κ) :=
  let (a, b) := q.others
  let keys (r : Queue) := distinct (steps.flatMap fun st => st.accesses.filterMap fun (k, _) =>
    if exclusive k && (t.track k).owner.holder == some r then some k else none)
  [(a, keys a), (b, keys b)].filter fun (_, keys) => !keys.isEmpty

/-- Release what `handovers` has found, with one submission for each queue. -/
def handOver (t : Tracker κ) (g : Grouping) (payload : α) (q : Queue) :
    List (Queue × List κ) → List (Submission κ α) × Tracker κ
  | [] => ([], t)
  | (source, keys) :: rest =>
    let (s, t) := t.release g payload source q keys
    let (ss, t) := t.handOver g payload q rest
    (s :: ss, t)

/-- All that has to be submitted to run `steps` on `q`, in order: first the submissions with which
other queues give their cells away, then the one with the steps. `nop` is the payload of a step that
does nothing. -/
def schedule (t : Tracker κ) (exclusive : κ → Bool) (g : Grouping) (nop : α) (q : Queue)
    (steps : List (Step κ α)) : List (Submission κ α) × Tracker κ :=
  let (first, t) := t.handOver g nop q (t.handovers exclusive q steps)
  let (s, t) := t.submit exclusive g q steps
  (first ++ [s], t)

end Tracker

/-! ## What happened on a device -/

namespace Queues

/-- Something that happens on a device. -/
inductive Act (κ α : Type) where
  | submit (s : Submission κ α)
  /-- From here on, `k` names something new. -/
  | renew (k : κ)
  /-- The system hands an image of a window to the graphics queue. -/
  | acquire (k : κ) (layout : Layout)

/-- An event on a cell, and the submission that it belongs to. -/
structure Entry where
  queue : Queue
  value : Nat
  event : Event
  deriving Repr, DecidableEq

def Entry.point (x : Entry) : QueuePoint := (x.queue, x.value)

/-- The submissions of a history. The newest comes first, here and below. -/
def stamps : List (Act κ α) → List Stamp
  | [] => []
  | .submit s :: h => s.toStamp :: stamps h
  | .renew _ :: h | .acquire _ _ :: h => stamps h

/-- All that the queues did to the cell `k` since it was created. -/
def past (k : κ) : List (Act κ α) → List Entry
  | [] => []
  | .submit s :: h => (trace k s.ops).reverse.map (⟨s.queue, s.value, ·⟩) ++ past k h
  | .renew j :: h | .acquire j _ :: h => if j == k then [] else past k h

/-- The history of a cell on the queue `q` before its first submission. -/
def start (q : Queue) (k : κ) : List (Act κ α) → List Event
  | [] => []
  | .submit _ :: h => start q k h
  | .renew j :: h => if j == k then [] else start q k h
  | .acquire j layout :: h =>
    if j == k then [if q = .graphics then acquisition layout else arrival layout] else start q k h

/-- The layout that a write leaves. -/
def layoutAfter : Event → Layout
  | .access a => a.layout
  | .barrier b => b.new

/-- How the queue `q` sees an event: it knows its own, and a write of another queue replaces them. -/
def see (q : Queue) (x : Entry) (known : List Event) : List Event :=
  if x.queue = q then x.event :: known
  else if x.event.isWrite then [arrival (layoutAfter x.event)] else known

/-- The history of the cell `k` on the queue `q`: what it did since the last write of another queue. -/
def known (q : Queue) (k : κ) (h : List (Act κ α)) : List Event := (past k h).foldr (see q) (start q k h)

/-! ## What a race is -/

/-- A barrier with an empty first scope waits for nothing, not even for a semaphore that its submission
waits for. Commands always wait for that. -/
def HasScope : Event → Prop
  | .access _ => True
  | .barrier b => b.src ≠ 0#32

/--
Every two conflicting events are ordered. This is `RaceFree` of `LRHI/Core/Race.lean` for several
queues, with a second way to be ordered. The later event `e` waits for each origin in the earlier
event `o` in one of these ways:

- `e` belongs to a submission that comes after the one of `o` through a semaphore. If it is a
  transition, it has a first scope, so that it waits for the semaphore as well.
- Both are on one queue, and the barriers of this queue between them form a chain from `o` to `e`.

A host read needs more than the first way gives. `Run.hostRead` is about that.
-/
def RaceFree (log : List Stamp) : List Entry → Prop
  | [] => True
  | e :: h => RaceFree log h ∧ ∀ mid o rest, h = mid ++ o :: rest →
      e.event.touches = true → (o.event.isWrite || e.event.isWrite) = true →
      ∀ self begin, Origin o.event self begin →
        (Synced log o.point e.point ∧ HasScope e.event) ∨
        (o.queue = e.queue ∧
          WaitsFor self begin ((mid.filter (·.queue = e.queue)).map (·.event)) e.event)

/-! ## The rules of ownership

On Vulkan, a queue family that does not own an image must not use it. A release and an acquire move
it, and they have to name the same two queues. -/

/-- Only the owner may use a cell. The first user becomes the owner. -/
def useOn (q : Queue) (o : Owner) : Option Owner :=
  if o = .nobody ∨ o = .held q then some (.held q) else none

/-- A cell can be acquired only after it was released to the same queue. -/
def acquireOn (q source : Queue) (o : Owner) : Option Owner :=
  if o = .moving source q then some (.held q) else none

/-- Only the owner may release a cell. -/
def releaseOn (q target : Queue) (o : Owner) : Option Owner :=
  if o = .held q then some (.moving q target) else none

/-- The owner of the cell `k` after a submission, which acquires, uses and releases, in this order.
`none` means that it breaks a rule. -/
def ownerAfter (k : κ) (s : Submission κ α) (o : Owner) : Option Owner := do
  let o ← match s.acquires.lookup k with
    | some source => acquireOn s.queue source o
    | none => some o
  let o ← if (trace k s.ops).isEmpty then some o else useOn s.queue o
  match s.releases.lookup k with
    | some target => releaseOn s.queue target o
    | none => some o

/-- The owner of the cell `k`, by the rules alone. -/
def owner (k : κ) : List (Act κ α) → Option Owner
  | [] => some .nobody
  | .submit s :: h => (owner k h).bind (ownerAfter k s)
  | .renew j :: h => if j == k then some .nobody else owner k h
  | .acquire j _ :: h => if j == k then some (.held .graphics) else owner k h

/-- This does nothing to the cell `k`. -/
def Leaves (k : κ) : Act κ α → Prop
  | .submit s => trace k s.ops = []
  | .renew j | .acquire j _ => j ≠ k

end Queues

/-! ## Runs -/

/-- What the types in `LRHI/Command.lean` see to: buffers are linear, and nobody asks for the layout
`undefined`. -/
def Fits (exclusive : κ → Bool) (steps : List (Step κ α)) : Prop :=
  ∀ st ∈ steps, ∀ p ∈ st.accesses,
    if exclusive p.1 then p.2.layout ≠ .undefined else p.2.layout = .linear

/-- The queue owns the exclusive cells that `steps` use, or can acquire them, or nobody owns them. -/
def Tracker.Owned (t : Tracker κ) (exclusive : κ → Bool) (q : Queue) (steps : List (Step κ α)) :
    Prop :=
  ∀ st ∈ steps, ∀ p ∈ st.accesses, exclusive p.1 = true →
    ∀ r, (t.track p.1).owner.holder = some r → r = q

open Queues in
/-- The states that a device can reach, each with its history. -/
inductive Run (exclusive : κ → Bool) : Tracker κ → List (Act κ α) → Prop where
  | empty : Run exclusive {} []
  | create {t h k} (layout : Layout) (r : Run exclusive t h) (shared : exclusive k = false) :
      Run exclusive (t.create k layout) (.renew k :: h)
  | erase {t h} (k : κ) (r : Run exclusive t h) : Run exclusive (t.erase k) (.renew k :: h)
  | acquire {t h k} (layout : Layout) (r : Run exclusive t h) (ex : exclusive k = true) :
      Run exclusive (t.acquire k layout) (.acquire k layout :: h)
  | submit {t h q steps} (g : Grouping) (r : Run exclusive t h) (fits : Fits exclusive steps)
      (owned : t.Owned exclusive q steps) :
      Run exclusive (t.submit exclusive g q steps).2 (.submit (t.submit exclusive g q steps).1 :: h)
  | release {t h source target keys} (g : Grouping) (payload : α) (r : Run exclusive t h)
      (ne : source ≠ target)
      (held : ∀ k ∈ keys, exclusive k = true ∧ (t.track k).owner.holder = some source) :
      Run exclusive (t.release g payload source target keys).2
        (.submit (t.release g payload source target keys).1 :: h)

/-! ## Proofs: the parts of a submission -/

namespace Queues

omit [Hashable κ] [LawfulHashable κ] in
private theorem mem_only {k : κ} {e : Event} {l : List (κ × Event)} : e ∈ only k l ↔ (k, e) ∈ l := by
  simp only [only, List.mem_filterMap]
  constructor
  · rintro ⟨⟨j, e'⟩, h, h'⟩
    by_cases hj : (j == k) = true
    · simp only [hj, ite_true, Option.some.injEq] at h'
      rw [beq_iff_eq] at hj; subst hj; subst h'; exact h
    · simp [hj] at h'
  · exact fun h => ⟨_, h, by simp⟩

private theorem tracks_get_insert (m : Tracks κ) (k j : κ) (tr : Track) :
    Tracks.get (m.insert k tr) j = if k == j then tr else m.get j := by
  simp [Tracks.get, Std.HashMap.getD_insert]

private theorem latest_get (a b : PerQueue Clock) (r : Queue) :
    (Tracker.latest a b).get r = if (a.get r).get r ≤ (b.get r).get r then b.get r else a.get r :=
  PerQueue.get_build _ r

omit [LawfulBEq κ] [LawfulHashable κ] in
/-- The submissions in `needs` are those of the tracks, and cover all of them. -/
private theorem needs_spec (tracks : Tracks κ) (events : List (κ × Event)) :
    (∀ r, (Tracker.needs tracks events).get r = {} ∨
      ∃ p ∈ events, (Tracker.needs tracks events).get r = ((tracks.get p.1).needs p.2.isWrite).get r) ∧
    ∀ p ∈ events, ∀ r, (((tracks.get p.1).needs p.2.isWrite).get r).get r ≤
      ((Tracker.needs tracks events).get r).get r := by
  have key : ∀ (l : List (κ × Event)) (all : PerQueue Clock),
      let res := l.foldl (fun all (k, e) => Tracker.latest all ((tracks.get k).needs e.isWrite)) all
      (∀ r, res.get r = all.get r ∨ ∃ p ∈ l, res.get r = ((tracks.get p.1).needs p.2.isWrite).get r) ∧
      (∀ r, (all.get r).get r ≤ (res.get r).get r) ∧
      ∀ p ∈ l, ∀ r, (((tracks.get p.1).needs p.2.isWrite).get r).get r ≤ (res.get r).get r := by
    intro l
    induction l with
    | nil => intro all; exact ⟨fun _ => .inl rfl, fun _ => Nat.le_refl _, by simp⟩
    | cons p l ih =>
      intro all
      obtain ⟨h1, h2, h3⟩ := ih (Tracker.latest all ((tracks.get p.1).needs p.2.isWrite))
      simp only [List.foldl_cons]
      refine ⟨fun r => ?_, fun r => ?_, fun p' hp' r => ?_⟩
      · rcases h1 r with h | ⟨p', hp', h⟩
        · rw [h, latest_get]
          split
          · exact .inr ⟨p, .head _, rfl⟩
          · exact .inl rfl
        · exact .inr ⟨p', .tail _ hp', h⟩
      · refine Nat.le_trans ?_ (h2 r)
        rw [latest_get]; split <;> omega
      · rcases List.mem_cons.1 hp' with rfl | hp'
        · refine Nat.le_trans ?_ (h2 r)
          rw [latest_get]; split <;> omega
        · exact h3 p' hp' r
  obtain ⟨h1, _, h3⟩ := key events (.build fun _ => {})
  exact ⟨fun r => (h1 r).imp (fun h => h.trans (PerQueue.get_build _ r)) id, h3⟩

private theorem set_set {β : Type} (x : PerQueue β) (q : Queue) (v w : β) :
    (x.set q v).set q w = x.set q w := by
  cases q <;> rfl

/-- The track of a cell after a submission that did `es` to it. -/
private def trackAfter (exclusive : Bool) (q : Queue) (clock : Clock) (es : List Event) (tr : Track) :
    Track :=
  if es = [] then tr else
    { used := tr.used.set q clock
      written := if es.any Event.isWrite then some (q, clock) else tr.written
      owner := if exclusive then .held q else tr.owner }

private theorem record_track (exclusive : κ → Bool) (q : Queue) (clock : Clock) (k : κ)
    (events : List (κ × Event)) : ∀ tracks : Tracks κ,
    Tracks.get (Tracker.record exclusive q clock events tracks) k =
      trackAfter (exclusive k) q clock (only k events) (tracks.get k) := by
  induction events with
  | nil => intro tracks; rfl
  | cons p events ih =>
    obtain ⟨j, e⟩ := p
    intro tracks
    have h1 : Tracker.record exclusive q clock ((j, e) :: events) tracks =
        Tracker.record exclusive q clock events (tracks.insert j {
          used := (tracks.get j).used.set q clock
          written := if e.isWrite then some (q, clock) else (tracks.get j).written
          owner := if exclusive j then .held q else (tracks.get j).owner }) := rfl
    rw [h1, ih, tracks_get_insert, only_cons]
    by_cases hj : (j == k) = true
    · have : j = k := by simpa using hj
      subst this
      simp only [beq_self_eq_true, ite_true, trackAfter, reduceCtorEq, ite_false, set_set,
        List.any_cons]
      by_cases h : only j events = []
      · simp [h]
      · simp only [h, ite_false]
        cases e.isWrite <;> cases exclusive j <;> simp
    · simp [hj]

omit [LawfulHashable κ] in
private theorem mem_acquires {exclusive : κ → Bool} {tracks : Tracks κ} {events : List (κ × Event)} {k : κ}
    {source : Queue} : (k, source) ∈ Tracker.acquires exclusive tracks events ↔
      exclusive k = true ∧ only k events ≠ [] ∧ ∃ target, (tracks.get k).owner = .moving source target := by
  simp only [Tracker.acquires, mem_distinct, List.mem_filterMap]
  constructor
  · rintro ⟨⟨j, e⟩, hm, h⟩
    split at h
    · rename_i hx
      split at h
      · rename_i ho
        cases h
        exact ⟨hx, List.ne_nil_of_mem (mem_only.2 hm), _, ho⟩
      · cases h
    · cases h
  · rintro ⟨hx, hu, target, ho⟩
    obtain ⟨e, he⟩ := List.exists_mem_of_ne_nil _ hu
    exact ⟨(k, e), mem_only.1 he, by simp only [hx, ite_true, ho]⟩

omit [LawfulHashable κ] in
private theorem lookup_acquires (exclusive : κ → Bool) (tracks : Tracks κ) (events : List (κ × Event)) (k : κ) :
    (Tracker.acquires exclusive tracks events).lookup k =
      if exclusive k = true ∧ only k events ≠ [] then
        match (tracks.get k).owner with
        | .moving source _ => some source
        | _ => none
      else none := by
  have none_of : (∀ source, (k, source) ∉ Tracker.acquires exclusive tracks events) →
      (Tracker.acquires exclusive tracks events).lookup k = none := fun h =>
    List.lookup_eq_none_iff.2 fun p hp => by
      simp only [bne_iff_ne, ne_eq]
      rintro rfl; exact h _ hp
  split
  · rename_i hk
    split
    · rename_i source target ho
      cases hl : (Tracker.acquires exclusive tracks events).lookup k with
      | none =>
        have := List.lookup_eq_none_iff.1 hl _ (mem_acquires.2 ⟨hk.1, hk.2, target, ho⟩)
        simp at this
      | some source' =>
        obtain ⟨l1, l2, h1, _⟩ := List.lookup_eq_some_iff.1 hl
        obtain ⟨_, _, _, h2⟩ := mem_acquires.1 (h1 ▸ List.mem_append_right l1 (.head l2))
        rw [ho] at h2; cases h2; rfl
    · rename_i hn
      exact none_of fun source h => let ⟨_, _, _, h⟩ := mem_acquires.1 h; hn _ _ h
  · rename_i hk
    exact none_of fun source h => let ⟨h1, h2, _⟩ := mem_acquires.1 h; hk ⟨h1, h2⟩

private theorem share_get (cells : Cells κ) (k : κ) (events : List (κ × Event)) : ∀ other : Cells κ,
    (Tracker.share cells events other).get k =
      if (only k events).any Event.isWrite then .received (cells.get k).layout else other.get k := by
  induction events with
  | nil => intro other; rfl
  | cons p events ih =>
    obtain ⟨j, e⟩ := p
    intro other
    have h1 : Tracker.share cells ((j, e) :: events) other = Tracker.share cells events
        (if e.isWrite then other.insert j (.received (cells.get j).layout) else other) := rfl
    rw [h1, ih, only_cons]
    by_cases hj : (j == k) = true
    · have : j = k := by simpa using hj
      subst this
      cases hw : e.isWrite <;> simp [hw, Cells.get_insert]
    · cases hw : e.isWrite <;> simp [hj, Cells.get_insert]

/-- Every planned event on a cell comes from a step that uses the cell. A barrier ends in the layout
that the step asks for. -/
private theorem of_mem_trace {g : Grouping} {s : Cells κ} {steps : List (Step κ α)} {k : κ} {e : Event}
    (h : e ∈ trace k (planGrouped g s steps).1) :
    ∃ st ∈ steps, ∃ a, (k, a) ∈ st.accesses ∧
      (e = .access a ∨ ∃ b, e = .barrier b ∧ b.new = a.layout) := by
  have key : ∀ (l : List (Step κ α × Ahead κ)) (s : Cells κ), e ∈ trace k (planAhead s l).1 →
      ∃ st ∈ l.map (·.1), ∃ a, (k, a) ∈ st.accesses ∧
        (e = .access a ∨ ∃ b, e = .barrier b ∧ b.new = a.layout) := by
    intro l
    induction l with
    | nil => intro s h; simp [planAhead, trace, only] at h
    | cons p l ih =>
      obtain ⟨st, more⟩ := p
      intro s h
      have ofStep : e ∈ only k (flat (.step st)) → ∃ a, (k, a) ∈ st.accesses ∧ e = .access a := by
        intro h
        rw [mem_only] at h
        simp only [flat, List.mem_map, Prod.mk.injEq] at h
        obtain ⟨⟨j, a⟩, hm, rfl, rfl⟩ := h
        exact ⟨a, hm, rfl⟩
      have ofBarriers : e ∈ only k (flat (α := α) (.barriers (planStep s st more).1)) →
          ∃ a, (k, a) ∈ st.accesses ∧ ∃ b, e = .barrier b ∧ b.new = a.layout := by
        intro h
        rw [mem_only] at h
        simp only [flat, planStep, planBarriers, List.mem_map, List.mem_filterMap,
          Option.map_eq_some_iff, Prod.mk.injEq] at h
        obtain ⟨⟨j, b⟩, ⟨⟨j', a⟩, hm, b', hb, rfl, rfl⟩, rfl, rfl⟩ := h
        refine ⟨a, hm, _, rfl, ?_⟩
        unfold Cell.plan at hb
        split at hb
        · cases hb
        · cases hb; rfl
      simp only [planAhead] at h
      have rest : e ∈ trace k (planAhead (planStep s st more).2 l).1 → _ := ih _
      simp only [List.map_cons, List.mem_cons, exists_eq_or_imp]
      split at h
      · rw [Gather.trace_cons, List.mem_append] at h
        rcases h with h | h
        · obtain ⟨a, h1, h2⟩ := ofStep h
          exact .inl ⟨a, h1, .inl h2⟩
        · exact .inr (rest h)
      · rw [Gather.trace_cons, Gather.trace_cons, List.mem_append, List.mem_append] at h
        rcases h with h | h | h
        · obtain ⟨a, h1, h2⟩ := ofBarriers h
          exact .inl ⟨a, h1, .inr h2⟩
        · obtain ⟨a, h1, h2⟩ := ofStep h
          exact .inl ⟨a, h1, .inl h2⟩
        · exact .inr (rest h)
  have hp : e ∈ trace k (plan s steps).1 := by
    cases g with
    | perStep => exact h
    | gathered => simpa only [planGrouped, gather_trace] using h
  have := key _ s hp
  rwa [lookahead_steps] at this

/-- Every access of a step is among the planned events. -/
private theorem mem_trace (g : Grouping) (s : Cells κ) {steps : List (Step κ α)} {st : Step κ α} {k : κ}
    {a : Access} (hs : st ∈ steps) (ha : (k, a) ∈ st.accesses) :
    .access a ∈ trace k (planGrouped g s steps).1 := by
  rw [← planGrouped_steps g steps s, List.mem_filterMap] at hs
  obtain ⟨op, hop, h⟩ := hs
  cases op with
  | barriers => cases h
  | step st' =>
    cases h
    exact mem_only.2 (List.mem_flatMap.2 ⟨_, hop, List.mem_map.2 ⟨_, ha, rfl⟩⟩)

/-- What the hazard rules say about one event that they accept. -/
private theorem apply_spec {c c' : Cell} {e : Event} (h : e.apply c = some c') :
    c'.layout = (if e.isWrite then layoutAfter e else c.layout) ∧
    (e.isWrite = false → c'.writer = c.writer) ∧ (e.isWrite = true → c'.writer ≠ 0#32) ∧
    (∀ a, e = .access a → a.uses ≠ 0#32 → a.layout = c.layout) ∧
    (∀ b, e = .barrier b → b.old = c.layout ∧ (b.src = 0#32 → c.writer = 0#32)) := by
  cases e with
  | access a =>
    simp only [Event.apply, Cell.access] at h
    split at h
    case isFalse => cases h
    rename_i hs
    have hl : a.uses ≠ 0#32 → a.layout = c.layout := by
      intro hu
      simp only [Cell.safe, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hs
      exact (hs.resolve_left hu).1.1
    split at h <;> cases h <;> rename_i hw
    · have hu : a.uses ≠ 0#32 := by
        intro hu; rw [hu] at hw; exact absurd hw (by decide)
      refine ⟨?_, ?_, fun _ => hu, ?_, ?_⟩
      · simp [Event.isWrite, hw, layoutAfter, hl hu]
      · simp [Event.isWrite, hw]
      · rintro _ ⟨⟩; exact hl
      · rintro _ ⟨⟩
    · refine ⟨?_, fun _ => rfl, ?_, ?_, ?_⟩
      · simp [Event.isWrite, hw]
      · simp [Event.isWrite, hw]
      · rintro _ ⟨⟩; exact hl
      · rintro _ ⟨⟩
  | barrier b =>
    simp only [Event.apply, Cell.barrier] at h
    split at h
    case isFalse => cases h
    rename_i hs
    simp only [Bool.and_eq_true, beq_iff_eq] at hs
    have hsrc : b.src = 0#32 → c.writer = 0#32 := by
      intro hb
      have hsub := hs.1.2
      rw [hb] at hsub
      refine Classical.byContradiction fun hn => ?_
      obtain ⟨w, hw⟩ := exists_mem hn
      exact not_mem_zero w (UseSet.subset_iff.1 hsub w hw)
    split at h
    · rename_i hl
      have hl : b.old = b.new := by simpa using hl
      cases h
      refine ⟨by simp [Event.isWrite, hl], fun _ => rfl, by simp [Event.isWrite, hl], by rintro _ ⟨⟩, ?_⟩
      rintro _ ⟨⟩; exact ⟨hs.1.1, hsrc⟩
    · rename_i hl
      have hl : b.old ≠ b.new := by simpa using hl
      split at h
      case isFalse => cases h
      rename_i hd
      simp only [Bool.and_eq_true, bne_iff_ne] at hd
      cases h
      refine ⟨by simp [Event.isWrite, hl, layoutAfter], by simp [Event.isWrite, hl], fun _ => hd.2,
        by rintro _ ⟨⟩, ?_⟩
      rintro _ ⟨⟩; exact ⟨hs.1.1, hsrc⟩

/-- Events that write nothing leave the writer and the layout, and use only this layout. -/
private theorem quiet_spec {es : List Event} : ∀ {c c' : Cell}, runTrace c es = some c' →
    es.any Event.isWrite = false → c'.writer = c.writer ∧ c'.layout = c.layout ∧
      ∀ a, .access a ∈ es → a.uses ≠ 0#32 → a.layout = c.layout := by
  induction es with
  | nil => intro c c' h _; cases h; simp
  | cons e es ih =>
    intro c c' h hq
    obtain ⟨c1, h1, h2⟩ := Option.bind_eq_some_iff.1 h
    simp only [List.any_cons, Bool.or_eq_false_iff] at hq
    obtain ⟨hl, hw, _, ha, _⟩ := apply_spec h1
    obtain ⟨i1, i2, i3⟩ := ih h2 hq.2
    rw [hq.1] at hl
    simp only [Bool.false_eq_true, ite_false] at hl
    refine ⟨i1.trans (hw hq.1), i2.trans hl, fun a hm hu => ?_⟩
    rcases List.mem_cons.1 hm with h | h
    · exact ha a h.symm hu
    · exact (i3 a h hu).trans hl

/-- Once something was written, the writer is not empty. -/
private theorem writer_ne {es : List Event} : ∀ {c c' : Cell}, runTrace c es = some c' →
    c.writer ≠ 0#32 ∨ es.any Event.isWrite = true → c'.writer ≠ 0#32 := by
  induction es with
  | nil => intro c c' h hw; cases h; simpa using hw
  | cons e es ih =>
    intro c c' h hw
    obtain ⟨c1, h1, h2⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨_, h3, h4, _⟩ := apply_spec h1
    refine ih h2 ?_
    cases he : e.isWrite with
    | true => exact .inl (h4 he)
    | false => simpa [h3 he, he] using hw

/-- The events of a submission with their owner, newest first. -/
private def entries (q : Queue) (n : Nat) (es : List Event) : List Entry := es.reverse.map (⟨q, n, ·⟩)

/-- What a queue sees of its own submission is all of it. -/
private theorem see_own (q : Queue) (n : Nat) (es : List Event) (base : List Event) :
    (es.map (⟨q, n, ·⟩ : Event → Entry)).foldr (see q) base = es ++ base := by
  induction es with
  | nil => rfl
  | cons e es ih => simp [see, ih]

/-- What another queue sees of it is one transition, if anything was written. -/
private theorem see_other {p q : Queue} (hpq : q ≠ p) (n : Nat) {es : List Event} :
    ∀ {c c' : Cell} (base : List Event), runTrace c es = some c' →
      (entries q n es).foldr (see p) base =
        if es.any Event.isWrite then [arrival c'.layout] else base := by
  unfold entries
  simp only [List.map_reverse, List.foldr_reverse]
  induction es with
  | nil => intro c c' base _; rfl
  | cons e es ih =>
    intro c c' base h
    obtain ⟨c1, h1, h2⟩ := Option.bind_eq_some_iff.1 h
    simp only [List.map_cons, List.foldl_cons]
    rw [ih _ h2]
    simp only [see, hpq, ite_false, List.any_cons]
    by_cases hes : es.any Event.isWrite = true
    · simp [hes]
    · have hes : es.any Event.isWrite = false := by simpa using hes
      have hl := (quiet_spec h2 hes).2.1
      have hl' := (apply_spec h1).1
      by_cases he : e.isWrite = true
      · rw [ite_eq_left he] at hl'; simp [hes, he, hl, hl']
      · simp [hes, he]

/-- An event that no other queue has written over is still in the local history, with the local
events after it. -/
private theorem see_split {q : Queue} {o : Entry} {rest : List Entry} {base : List Event}
    (ho : o.queue = q) : ∀ mid : List Entry, (∀ y ∈ mid, y.queue ≠ q → y.event.isWrite = false) →
    (mid ++ o :: rest).foldr (see q) base =
      (mid.filter (·.queue = q)).map (·.event) ++ o.event :: rest.foldr (see q) base := by
  intro mid
  induction mid with
  | nil => intro _; simp [see, ho]
  | cons y mid ih =>
    intro h
    have ih := ih fun y hy => h y (.tail _ hy)
    rw [List.cons_append, List.foldr_cons, ih]
    by_cases hy : y.queue = q
    · simp [see, hy]
    · simp [see, hy, h y (.head _) hy]

private theorem RaceFree.mono {log log' : List Stamp} (sub : ∀ s ∈ log, s ∈ log') {l : List Entry}
    (h : RaceFree log l) : RaceFree log' l := by
  induction l with
  | nil => trivial
  | cons e l ih =>
    refine ⟨ih h.1, fun mid o rest heq ht hc self begin ho => ?_⟩
    exact (h.2 mid o rest heq ht hc self begin ho).imp (fun h => ⟨h.1.mono sub, h.2⟩) id

private theorem RaceFree.pair {log : List Stamp} {e o : Entry} {mid rest : List Entry} :
    ∀ {newer : List Entry}, RaceFree log (newer ++ e :: (mid ++ o :: rest)) →
      e.event.touches = true → (o.event.isWrite || e.event.isWrite) = true →
      ∀ self begin, Origin o.event self begin →
        (Synced log o.point e.point ∧ HasScope e.event) ∨
        (o.queue = e.queue ∧
          WaitsFor self begin ((mid.filter (·.queue = e.queue)).map (·.event)) e.event)
  | [], h => h.2 mid o rest rfl
  | _ :: _, h => RaceFree.pair h.1

/-- Adding the events `es` of a new submission `(q, n)` brings no race. `done` has those that were
added before, and `c` is the cell after them. -/
private theorem race_step {log : List Stamp} {q : Queue} {n : Nat} {old : List Entry}
    {base : List Event} {c0 : Cell} (hold : RaceFree log old) {es : List Event} :
    ∀ {done : List Event} {c c1 : Cell}, Inv (done ++ old.foldr (see q) base) c →
      Race.RaceFree (done ++ old.foldr (see q) base) →
      RaceFree log (done.map (⟨q, n, ·⟩) ++ old) →
      (c.writer = 0#32 → c0.writer = 0#32 ∧ c.layout = c0.layout) → runTrace c es = some c1 →
      -- The submission waits for the conflicting events of other queues.
      (∀ e ∈ es, ∀ x ∈ old, x.queue ≠ q → (x.event.isWrite || e.isWrite) = true →
        Synced log x.point (q, n)) →
      -- If nothing was ever written and something was read, there are no transitions.
      (c0.writer = 0#32 → (∃ x ∈ old, ∃ self begin, Origin x.event self begin) →
        ∀ b, .barrier b ∈ es → b.new = c0.layout) →
      RaceFree log (entries q n es ++ done.map (⟨q, n, ·⟩) ++ old) := by
  induction es with
  | nil => intro done c c1 _ _ h _ _ _ _; exact h
  | cons e es ih =>
    intro done c c1 I hf h hblank hrun hsync hscope
    obtain ⟨c2, h1, h2⟩ := Option.bind_eq_some_iff.1 hrun
    have hf' := raceFree_cons I hf h1
    have I' : Inv (e :: done ++ old.foldr (see q) base) c2 := by
      cases e with
      | access a => exact I.access h1
      | barrier b => exact I.barrier h1
    obtain ⟨hl, hw, hw', _, hb⟩ := apply_spec h1
    have hblank' : c2.writer = 0#32 → c0.writer = 0#32 ∧ c2.layout = c0.layout := by
      intro h0
      cases he : e.isWrite with
      | true => exact absurd h0 (hw' he)
      | false =>
        rw [he] at hl
        obtain ⟨h3, h4⟩ := hblank ((hw he).symm.trans h0)
        exact ⟨h3, hl.trans h4⟩
    suffices hnew : RaceFree log ((e :: done).map (⟨q, n, ·⟩) ++ old) by
      have := ih I' hf' hnew hblank' h2 (fun e he => hsync e (.tail _ he))
        (fun h0 hx b hb => hscope h0 hx b (.tail _ hb))
      simpa [entries] using this
    refine ⟨h, fun mid o rest heq ht hc self begin ho => ?_⟩
    have heq : done.map (⟨q, n, ·⟩) ++ old = mid ++ o :: rest := heq
    simp only at ht hc ⊢
    by_cases hchain : o.queue = q ∧ ∀ y ∈ mid, y.queue ≠ q → y.event.isWrite = false
    · refine .inr ⟨hchain.1, ?_⟩
      have hsplit := see_split (rest := rest) (base := base) hchain.1 mid hchain.2
      rw [← heq, List.foldr_append, see_own] at hsplit
      exact hf'.2 _ _ _ hsplit ht hc self begin ho
    · -- Another queue comes in between, so `o` belongs to an older submission.
      have hmid : ∃ m, mid = done.map (⟨q, n, ·⟩) ++ m ∧ old = m ++ o :: rest := by
        rcases List.append_eq_append_iff.1 heq with ⟨m, h1, h2⟩ | ⟨m, h1, h2⟩
        · exact ⟨m, h1, h2⟩
        · cases m with
          | nil => exact ⟨[], by simpa using h1.symm, by simpa using h2.symm⟩
          | cons x m =>
            obtain ⟨rfl, _⟩ := List.cons.inj h2
            have own : ∀ y ∈ mid ++ o :: m, y.queue = q := by
              intro y hy; rw [← h1] at hy
              obtain ⟨_, _, rfl⟩ := List.mem_map.1 hy; rfl
            exact absurd ⟨own o (by simp), fun y hy hne => absurd (own y (by simp [hy])) hne⟩ hchain
      obtain ⟨m, rfl, rfl⟩ := hmid
      refine .inl ⟨?_, ?_⟩
      · by_cases hoq : o.queue = q
        · have : ∃ y ∈ m, y.queue ≠ q ∧ y.event.isWrite = true := by
            refine Classical.byContradiction fun hn => hchain ⟨hoq, fun y hy hne => ?_⟩
            rcases List.mem_append.1 hy with hy | hy
            · obtain ⟨_, _, rfl⟩ := List.mem_map.1 hy; exact absurd rfl hne
            · exact Bool.eq_false_iff.2 fun hw => hn ⟨y, hy, hne, hw⟩
          obtain ⟨y, hy, hyq, hyw⟩ := this
          obtain ⟨m1, m2, rfl⟩ := List.append_of_mem hy
          have hpair := RaceFree.pair (newer := m1) (e := y) (o := o) (mid := m2) (rest := rest)
            (by simpa using hold) (touches_of_isWrite hyw) (by simp [hyw]) self begin ho
          rcases hpair with h3 | h3
          · exact h3.1.trans (hsync e (.head _) y (by simp) hyq (by simp [hyw]))
          · exact absurd (h3.1.symm.trans hoq) hyq
        · exact hsync e (.head _) o (by simp) hoq hc
      · cases e with
        | access => trivial
        | barrier b =>
          intro h0
          obtain ⟨h3, h4⟩ := hb b rfl
          obtain ⟨h5, h6⟩ := hblank (h4 h0)
          have := hscope h5 ⟨o, by simp, self, begin, ho⟩ b (.head _)
          have hne : b.old ≠ b.new := by simpa [Event.touches] using ht
          exact hne (by rw [h3, h6, this])

/-! ## Proofs: what holds in every state -/

/-- A cell that nothing has written, whatever queue looks at it. -/
private structure Blank (exclusive : κ → Bool) (t : Tracker κ) (h : List (Act κ α)) (k : κ)
    (layout : Layout) : Prop where
  cell : ∀ q, ((t.cells.get q).get k).writer = 0#32 ∧ ((t.cells.get q).get k).layout = layout
  quiet : ∀ x ∈ past k h, x.event.isWrite = false
  linear : (∃ x ∈ past k h, ∃ self begin, Origin x.event self begin) →
    exclusive k = false ∧ layout = .linear
  undefined : exclusive k = true → layout = .undefined

/-- What holds of one cell. -/
private structure Holds (exclusive : κ → Bool) (t : Tracker κ) (h : List (Act κ α)) (k : κ) :
    Prop where
  explains : ∀ q, Inv (known q k h) ((t.cells.get q).get k) ∧ Race.RaceFree (known q k h)
  race : RaceFree (stamps h) (past k h)
  used : ∀ r, (t.track k).used.get r = {} ∨
    ∃ s ∈ stamps h, s.queue = r ∧ s.clock = (t.track k).used.get r
  written : ∀ r c, (t.track k).written = some (r, c) → ∃ s ∈ stamps h, s.queue = r ∧ s.clock = c
  covers : ∀ x ∈ past k h, 1 ≤ x.value ∧ x.value ≤ ((t.track k).used.get x.queue).get x.queue
  /-- The last write comes after all others. -/
  writes : ∀ x ∈ past k h, x.event.isWrite = true → ∃ r c, (t.track k).written = some (r, c) ∧
    ((x.queue = r ∧ x.value ≤ c.get r) ∨ Synced (stamps h) x.point (r, c.get r))
  blank : (∀ q, ((t.cells.get q).get k).writer ≠ 0#32) ∨ ∃ layout, Blank exclusive t h k layout

private structure Sound (exclusive : κ → Bool) (t : Tracker κ) (h : List (Act κ α)) : Prop where
  log : Log (stamps h)
  last : ∀ q, t.last.get q = newest (stamps h) q
  cell : ∀ k, Holds exclusive t h k

omit [LawfulBEq κ] [LawfulHashable κ] in
/-- A cell that has just begun its life. -/
private theorem holds_new {exclusive : κ → Bool} {t : Tracker κ} {h : List (Act κ α)} {k : κ}
    (hpast : past k h = []) (used : ∀ r, (t.track k).used.get r = {})
    (written : (t.track k).written = none)
    (explains : ∀ q, Inv (known q k h) ((t.cells.get q).get k) ∧ Race.RaceFree (known q k h))
    (blank : (∀ q, ((t.cells.get q).get k).writer ≠ 0#32) ∨
      ∃ layout, (∀ q, ((t.cells.get q).get k).writer = 0#32 ∧ ((t.cells.get q).get k).layout = layout) ∧
        (exclusive k = true → layout = .undefined)) : Holds exclusive t h k where
  explains := explains
  race := by rw [hpast]; trivial
  used r := .inl (used r)
  written r c h := by rw [written] at h; cases h
  covers x hx := by rw [hpast] at hx; cases hx
  writes x hx := by rw [hpast] at hx; cases hx
  blank := blank.imp id fun ⟨layout, h1, h2⟩ =>
    ⟨layout, h1, by simp [hpast], by simp [hpast], h2⟩

omit [LawfulBEq κ] [LawfulHashable κ] in
/-- Nothing else happens to a cell when another one is created or forgotten. -/
private theorem Holds.other {exclusive : κ → Bool} {t t' : Tracker κ} {h h' : List (Act κ α)} {k : κ}
    (H : Holds exclusive t h k) (hstamps : stamps h' = stamps h) (hpast : past k h' = past k h)
    (hstart : ∀ q, start q k h' = start q k h)
    (hcell : ∀ q, (t'.cells.get q).get k = (t.cells.get q).get k)
    (hused : (t'.track k).used = (t.track k).used) (hwritten : (t'.track k).written = (t.track k).written) :
    Holds exclusive t' h' k := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := H
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [known, hpast, hstart, hcell] using h1
  · rwa [hstamps, hpast]
  · rwa [hstamps, hused]
  · rwa [hstamps, hwritten]
  · rwa [hpast, hused]
  · rwa [hstamps, hpast, hwritten]
  · refine h7.imp (by simpa only [hcell] using id) fun ⟨layout, B⟩ => ⟨layout, ?_, ?_, ?_, ?_⟩
    · simpa only [hcell] using B.cell
    · rw [hpast]; exact B.quiet
    · rw [hpast]; exact B.linear
    · exact B.undefined

private theorem origin_isWrite {x : Event} {self begin : Nat → Prop} (h : Origin x self begin)
    (hw : x.isWrite = false) : ∃ a, x = .access a ∧ a.uses ≠ 0#32 := by
  cases h with
  | access hu => exact ⟨_, rfl, fun h => not_mem_zero _ (h ▸ hu)⟩
  | transition hb => simp [Event.isWrite, hb] at hw

section Submit

variable {exclusive : κ → Bool} {t : Tracker κ} {h : List (Act κ α)}

/-- The parts of what `submit` returns. -/
private theorem submit_parts (t : Tracker κ) (ex : κ → Bool) (g : Grouping) (q : Queue)
    (steps : List (Step κ α)) :
    let s := (t.submit ex g q steps).1
    let t' := (t.submit ex g q steps).2
    s.ops = (planGrouped g (t.cells.get q) steps).1 ∧
    s.toStamp = Stamp.next (t.last.get q) q (Tracker.needs t.tracks (s.ops.flatMap flat)) ∧
    (∀ k, t'.track k = trackAfter (ex k) q s.clock (trace k s.ops) (t.track k)) ∧
    (∀ p k, (t'.cells.get p).get k =
      if p = q then (planGrouped g (t.cells.get q) steps).2.get k
      else if (trace k s.ops).any Event.isWrite then
        .received ((planGrouped g (t.cells.get q) steps).2.get k).layout
      else (t.cells.get p).get k) ∧
    (∀ p, t'.last.get p = if p = q then s.clock else t.last.get p) ∧
    s.releases = [] ∧
    ∀ k, s.acquires.lookup k = if ex k = true ∧ trace k s.ops ≠ [] then
        match (t.track k).owner with
        | .moving source _ => some source
        | _ => none
      else none := by
  obtain ⟨h1, h4, h2⟩ := planGrouped_only g (t.cells.get q) steps
  have hq : (t.submit ex g q steps).1.queue = q := Stamp.next_queue ..
  refine ⟨h1, rfl, fun k => ?_, fun p k => ?_, fun p => ?_, rfl, fun k => lookup_acquires ..⟩
  · rw [← hq]; exact record_track ..
  · have h3 : (t.submit ex g q steps).2.cells.get p = if p = (t.submit ex g q steps).1.queue then
        t.cells.get p ∪ (planGrouped g ((t.cells.get q).only steps) steps).2 else
        Tracker.share (planGrouped g ((t.cells.get q).only steps) steps).2
          ((t.submit ex g q steps).1.ops.flatMap flat) (t.cells.get p) := PerQueue.get_map ..
    rw [h3, hq]
    split
    · rename_i hp; rw [hp]; exact h2 k
    · rw [share_get]
      split
      · rename_i hany
        obtain ⟨e, he, _⟩ := List.any_eq_true.1 hany
        obtain ⟨st, hst, a, ha, _⟩ := of_mem_trace he
        rw [h4 k ⟨st, hst, List.mem_map_of_mem ha⟩]
        exact (ite_eq_left hany).symm
      · rename_i hany; exact (ite_eq_right hany).symm
  · have h3 : (t.submit ex g q steps).2.last = t.last.set (t.submit ex g q steps).1.queue
      (t.submit ex g q steps).1.clock := rfl
    rw [h3, hq]; exact PerQueue.get_set ..

private theorem run_planned (g : Grouping) (s : Cells κ) (steps : List (Step κ α)) (k : κ) :
    runTrace (s.get k) (trace k (planGrouped g s steps).1) = some ((planGrouped g s steps).2.get k) := by
  obtain ⟨c, h1, h2⟩ := planGrouped_sound g steps s
  rw [execAll_get h1 k, h2]

omit [LawfulBEq κ] [LawfulHashable κ] in
private theorem Sound.needs_known (S : Sound exclusive t h) (events : List (κ × Event)) :
    Known (stamps h) (Tracker.needs t.tracks events) := by
  intro r
  rcases (needs_spec t.tracks events).1 r with h1 | ⟨⟨k, e⟩, _, h1⟩
  · exact .inl h1
  · rw [h1]
    have H := S.cell k
    unfold Track.needs
    split
    · exact H.used r
    · rw [PerQueue.get_build]
      split
      · rename_i q c hw
        split
        · rename_i hr; subst hr; exact .inr (H.written _ _ hw)
        · exact .inl rfl
      · exact .inl rfl

omit [LawfulBEq κ] [LawfulHashable κ] in
/-- The next submission waits for the events of other queues that conflict with its own. -/
private theorem Sound.synced (S : Sound exclusive t h) {q : Queue} {events : List (κ × Event)}
    {k : κ} {e : Event} (he : (k, e) ∈ events) {x : Entry} (hx : x ∈ past k h) (hq : x.queue ≠ q)
    (hc : (x.event.isWrite || e.isWrite) = true) :
    let s := Stamp.next (t.last.get q) q (Tracker.needs t.tracks events)
    Synced (s :: stamps h) x.point (q, s.value) := by
  intro s
  have H := S.cell k
  have hlog : Log (s :: stamps h) := by
    have := S.log.next (q := q) (S.needs_known events); rwa [← S.last] at this
  have hs : s.queue = q := Stamp.next_queue ..
  have sub : ∀ x ∈ stamps h, x ∈ s :: stamps h := fun _ h => .tail _ h
  have reach : ∀ {r : Queue} {m : Nat}, r ≠ q → 1 ≤ m → m ≤ s.clock.get r →
      Synced (s :: stamps h) (r, m) (q, s.value) := by
    intro r m hr hm hle
    have := (hlog.synced_iff (.head _) (hs ▸ hr) hm).2 hle
    rwa [Stamp.point, hs] at this
  have covered : ∀ r, r ≠ q → (((t.tracks.get k).needs e.isWrite).get r).get r ≤ s.clock.get r :=
    fun r hr => Nat.le_trans ((needs_spec t.tracks events).2 (k, e) he r) (Stamp.next_covers _ _ hr)
  obtain ⟨hpos, hle⟩ := H.covers x hx
  cases hw : e.isWrite with
  | true =>
    have := covered _ hq
    rw [hw] at this
    exact reach hq hpos (Nat.le_trans hle this)
  | false =>
    rw [hw, Bool.or_false] at hc
    obtain ⟨r, c, h1, h2⟩ := H.writes x hx hc
    obtain ⟨s', hs', h3, h4⟩ := H.written r c h1
    have hval : s'.value = c.get r := by rw [Stamp.value, h3, h4]
    by_cases hr : r = q
    · subst hr
      have h2 := h2.resolve_left fun h => hq h.1
      refine (h2.mono sub).later ?_
      have := S.log.value_le hs'
      rw [hval, h3, ← S.last] at this
      rw [Stamp.next_value]; exact Nat.le_succ_of_le this
    · have h5 := covered r hr
      have h1 : (t.tracks.get k).written = some (r, c) := h1
      simp only [hw, Track.needs, Bool.false_eq_true, ite_false, PerQueue.get_build, h1, ite_true] at h5
      rcases h2 with ⟨rfl, h2⟩ | h2
      · exact reach hr hpos (Nat.le_trans h2 h5)
      · exact (h2.mono sub).trans (reach hr (hval ▸ S.log.value_pos s' hs') h5)

private theorem Sound.submit (S : Sound exclusive t h) (ex : κ → Bool) (g : Grouping) (q : Queue)
    {steps : List (Step κ α)} (fits : Fits exclusive steps) :
    Sound exclusive (t.submit ex g q steps).2 (.submit (t.submit ex g q steps).1 :: h) := by
  obtain ⟨hops, hstamp, htrack, hcells, hlast, _, _⟩ := submit_parts t ex g q steps
  generalize (t.submit ex g q steps).1 = s at *
  generalize (t.submit ex g q steps).2 = t' at *
  have hq : s.queue = q := by rw [hstamp]; exact Stamp.next_queue ..
  have hlog : Log (s.toStamp :: stamps h) := by
    have := S.log.next (q := q) (S.needs_known (s.ops.flatMap flat)); rwa [← S.last, ← hstamp] at this
  have hvalue : s.value = (t.last.get q).get q + 1 := by rw [hstamp]; exact Stamp.next_value ..
  have hsync : ∀ {k e x}, e ∈ trace k s.ops → x ∈ past k h → x.queue ≠ q →
      (x.event.isWrite || e.isWrite) = true → Synced (s.toStamp :: stamps h) x.point (q, s.value) := by
    intro k e x he hx hxq hc
    have := S.synced (events := s.ops.flatMap flat) (mem_only.1 he) hx hxq hc
    rwa [← hstamp] at this
  refine ⟨hlog, fun p => ?_, fun k => ?_⟩
  · rw [hlast, stamps, newest, hq, S.last]
    by_cases hp : p = q
    · simp [hp]
    · simp [hp, Ne.symm hp]
  have H := S.cell k
  have hrun := run_planned g (t.cells.get q) steps k
  rw [← hops] at hrun
  generalize hcell : (planGrouped g (t.cells.get q) steps).2.get k = c' at hrun hcells
  generalize hes : trace k s.ops = es at *
  have hcells : ∀ p, (t'.cells.get p).get k = if p = q then c' else
      if es.any Event.isWrite then .received c'.layout else (t.cells.get p).get k := by
    intro p; rw [hcells, hcell, hes]
  have htrack := htrack k
  rw [hes] at htrack
  have hpast : past k (.submit s :: h) = entries q s.value es ++ past k h := by
    rw [past, hes, hq]; rfl
  have hpaste : ∀ x ∈ past k (.submit s :: h), (x.queue = q ∧ x.value = s.value ∧ x.event ∈ es) ∨
      x ∈ past k h := by
    intro x hx
    rw [hpast, List.mem_append] at hx
    refine hx.imp (fun hx => ?_) id
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx
    exact ⟨rfl, rfl, List.mem_reverse.1 he⟩
  have hknown : ∀ p, known p k (.submit s :: h) = (entries q s.value es ++ past k h).foldr (see p)
      (start p k h) := fun p => by rw [known, hpast]; rfl
  have hself : known q k (.submit s :: h) = es.reverse ++ known q k h := by
    rw [hknown, List.foldr_append]; exact see_own ..
  have fitsAt : ∀ a, ((∃ b, .barrier b ∈ es ∧ b.new = a) ∨ ∃ x, .access x ∈ es ∧ x.layout = a) →
      if exclusive k then a ≠ .undefined else a = .linear := by
    rintro a (⟨b, hb, rfl⟩ | ⟨x, hx, rfl⟩)
    · rw [← hes, hops] at hb
      obtain ⟨st, hst, x, hx, h | ⟨_, h1, h2⟩⟩ := of_mem_trace hb
      · cases h
      · cases h1; rw [h2]; exact fits st hst _ hx
    · rw [← hes, hops] at hx
      obtain ⟨st, hst, y, hy, h | ⟨_, h1, _⟩⟩ := of_mem_trace hx
      · cases h; exact fits st hst _ hy
      · cases h1
  constructor
  · intro p
    rw [hcells]
    by_cases hp : p = q
    · subst hp
      rw [hself, ite_eq_left rfl]
      exact runTrace_raceFree _ (H.explains p).1 (H.explains p).2 hrun
    · rw [hknown, List.foldr_append, see_other (Ne.symm hp) _ _ hrun, ite_eq_right hp]
      split
      · exact inv_received _
      · exact H.explains p
  · show RaceFree (s.toStamp :: stamps h) _
    rw [hpast]
    have := race_step (log := s.toStamp :: stamps h) (q := q) (n := s.value) (base := start q k h)
      (H.race.mono fun _ h => .tail _ h) (done := []) (H.explains q).1 (H.explains q).2
      (H.race.mono fun _ h => .tail _ h) (c0 := (t.cells.get q).get k) (fun h => ⟨h, rfl⟩) hrun
      (fun e he x hx => hsync (hes ▸ he) hx) (fun h0 hx b hb => ?_)
    · simpa using this
    · rcases H.blank with hw | ⟨layout, B⟩
      · exact absurd h0 (hw q)
      · obtain ⟨h1, rfl⟩ := B.linear hx
        have := fitsAt b.new (.inl ⟨b, hb, rfl⟩)
        rw [h1] at this
        exact (by simpa using this : b.new = .linear).trans (B.cell q).2.symm
  · intro r
    rw [htrack]
    unfold trackAfter
    have old : (t.track k).used.get r = {} ∨ ∃ s' ∈ stamps (.submit s :: h), s'.queue = r ∧
        s'.clock = (t.track k).used.get r := (H.used r).imp id fun ⟨s', h1, h2⟩ => ⟨s', .tail _ h1, h2⟩
    split
    · exact old
    · simp only [PerQueue.get_set]
      split
      · rename_i hr; exact .inr ⟨s.toStamp, .head _, hq.trans hr.symm, rfl⟩
      · exact old
  · intro r c hw
    rw [htrack] at hw
    unfold trackAfter at hw
    have old : (t.track k).written = some (r, c) → ∃ s' ∈ stamps (.submit s :: h), s'.queue = r ∧
        s'.clock = c := fun hw =>
      let ⟨s', h1, h2⟩ := H.written r c hw; ⟨s', .tail _ h1, h2⟩
    split at hw
    · exact old hw
    · dsimp only at hw
      split at hw
      · cases hw; exact ⟨s.toStamp, .head _, hq, rfl⟩
      · exact old hw
  · intro x hx
    rw [htrack]
    have hv : s.clock.get q = s.value := by rw [Stamp.value, hq]
    rcases hpaste x hx with ⟨h1, h2, h3⟩ | hx
    · have : es ≠ [] := fun h => by rw [h] at h3; cases h3
      simp only [trackAfter, this, ite_false, PerQueue.get_set, h1, ite_true, h2, hv]
      exact ⟨by omega, Nat.le_refl _⟩
    · obtain ⟨h1, h2⟩ := H.covers x hx
      refine ⟨h1, ?_⟩
      unfold trackAfter
      split
      · exact h2
      · simp only [PerQueue.get_set]
        split
        · rename_i hxq
          rw [hxq] at h2 ⊢
          rw [hv, hvalue]
          refine Nat.le_succ_of_le (Nat.le_trans h2 ?_)
          rw [S.last]
          rcases H.used q with h3 | ⟨s', h3, h4, h5⟩
          · rw [h3, Clock.get_zero]; exact Nat.zero_le _
          · rw [← h5]; exact S.log.le_newest s' h3 q
        · exact h2
  · intro x hx hw
    rw [htrack]
    have hv : s.clock.get q = s.value := by rw [Stamp.value, hq]
    have old : x ∈ past k h → ∃ r c, (t.track k).written = some (r, c) ∧
        ((x.queue = r ∧ x.value ≤ c.get r) ∨
          Synced (stamps (.submit s :: h)) x.point (r, c.get r)) := fun hx =>
      let ⟨r, c, h1, h2⟩ := H.writes x hx hw
      ⟨r, c, h1, h2.imp id fun h => h.mono fun _ h => .tail _ h⟩
    unfold trackAfter
    by_cases hany : es.any Event.isWrite = true
    · have hne : es ≠ [] := fun h => by simp [h] at hany
      simp only [hne, ite_false, hany, ite_true]
      refine ⟨q, s.clock, rfl, ?_⟩
      rw [hv]
      by_cases hxq : x.queue = q
      · refine .inl ⟨hxq, ?_⟩
        rcases hpaste x hx with ⟨_, h2, _⟩ | hx
        · exact Nat.le_of_eq h2
        · obtain ⟨_, h2⟩ := H.covers x hx
          rw [hxq] at h2
          rw [hvalue, S.last]
          refine Nat.le_succ_of_le (Nat.le_trans h2 ?_)
          rcases H.used q with h3 | ⟨s', h3, h4, h5⟩
          · rw [h3, Clock.get_zero]; exact Nat.zero_le _
          · rw [← h5]; exact S.log.le_newest s' h3 q
      · rcases hpaste x hx with ⟨h1, _⟩ | hx
        · exact absurd h1 hxq
        · obtain ⟨e, he, hew⟩ := List.any_eq_true.1 hany
          exact .inr (hsync (hes ▸ he) hx hxq (by simp [hew]))
    · rcases hpaste x hx with ⟨_, _, h3⟩ | hx
      · exact absurd (List.any_eq_true.2 ⟨_, h3, hw⟩) hany
      · split
        · exact old hx
        · exact old hx
  · by_cases hany : es.any Event.isWrite = true
    · left
      intro p
      rw [hcells]
      split
      · exact writer_ne hrun (.inr hany)
      · exact (by decide : Use.handover ≠ 0#32)
    · have hany : es.any Event.isWrite = false := by simpa using hany
      rcases H.blank with hw | ⟨layout, B⟩
      · left
        intro p
        rw [hcells]
        split
        · exact writer_ne hrun (.inl (hw q))
        · exact hw p
      · right
        obtain ⟨h1, h2, h3⟩ := quiet_spec hrun hany
        refine ⟨layout, fun p => ?_, fun x hx => ?_, ?_, B.undefined⟩
        · rw [hcells]
          split
          · exact ⟨h1.trans (B.cell q).1, h2.trans (B.cell q).2⟩
          · exact B.cell p
        · rcases hpaste x hx with ⟨_, _, h4⟩ | hx
          · simpa using List.any_eq_false.1 hany _ h4
          · exact B.quiet x hx
        · rintro ⟨x, hx, self, begin, ho⟩
          rcases hpaste x hx with ⟨_, _, h4⟩ | hx
          · obtain ⟨a, h5, h6⟩ := origin_isWrite ho (by simpa using List.any_eq_false.1 hany _ h4)
            rw [h5] at h4
            have h7 := (h3 a h4 h6).trans (B.cell q).2
            have h8 := fitsAt a.layout (.inr ⟨a, h4, rfl⟩)
            cases hx : exclusive k with
            | true => rw [hx, h7] at h8; exact absurd (B.undefined hx) (by simpa using h8)
            | false => rw [hx, h7] at h8; exact ⟨rfl, by simpa using h8⟩
          · exact B.linear ⟨x, hx, self, begin, ho⟩

end Submit

/-! ## Proofs: the other things that happen -/

private theorem tracks_get_erase (m : Tracks κ) (k j : κ) :
    Tracks.get (m.erase k) j = if k == j then {} else m.get j := by
  simp [Tracks.get, Std.HashMap.getD_erase]

private theorem cells_get_erase (s : Cells κ) (k j : κ) :
    Cells.get (s.erase k) j = if k == j then .fresh .undefined else s.get j := by
  simp [Cells.get, Std.HashMap.getD_erase]

section Runs

variable {exclusive : κ → Bool} {t : Tracker κ} {h : List (Act κ α)}

omit [LawfulBEq κ] [LawfulHashable κ] in
private theorem Sound.empty : Sound exclusive ({} : Tracker κ) ([] : List (Act κ α)) where
  log := .nil
  last q := PerQueue.get_build _ q
  cell k := by
    have hc : ∀ q, (({} : Tracker κ).cells.get q).get k = .fresh .undefined := fun q => by
      rw [show ({} : Tracker κ).cells.get q = {} from PerQueue.get_build _ q]; simp [Cells.get]
    have ht : ({} : Tracker κ).track k = {} := by simp [Tracker.track, Tracks.get]
    refine holds_new rfl (fun r => ?_) (by rw [ht]) (fun q => ?_)
      (.inr ⟨.undefined, fun q => ?_, fun _ => rfl⟩)
    · rw [ht]; exact PerQueue.get_build _ r
    · rw [hc]; exact ⟨.nil _, trivial⟩
    · rw [hc]; exact ⟨rfl, rfl⟩

omit [LawfulHashable κ] in
private theorem Sound.renew (S : Sound exclusive t h) (k : κ) {t' : Tracker κ} {layout : Layout}
    (hlayout : exclusive k = true → layout = .undefined) (hlast : t'.last = t.last)
    (hcells : ∀ q j, (t'.cells.get q).get j = if k == j then .fresh layout else (t.cells.get q).get j)
    (htrack : ∀ j, t'.track j = if k == j then {} else t.track j) :
    Sound exclusive t' (.renew k :: h) where
  log := S.log
  last q := by rw [hlast]; exact S.last q
  cell j := by
    by_cases hj : (k == j) = true
    · have he : k = j := by simpa using hj
      subst he
      have hcells := fun q => hcells q k
      have htrack := htrack k
      simp only [hj, ite_true] at hcells htrack
      refine holds_new (by simp [past]) (fun r => ?_) (by rw [htrack]) (fun q => ?_)
        (.inr ⟨layout, fun q => ?_, hlayout⟩)
      · rw [htrack]; exact PerQueue.get_build _ r
      · rw [hcells, show known q k (.renew k :: h) = [] by simp [known, past, start]]
        exact ⟨.nil layout, trivial⟩
      · rw [hcells]; exact ⟨rfl, rfl⟩
    · refine (S.cell j).other rfl (by simp [past, hj]) (by simp [start, hj]) (fun q => ?_) ?_ ?_
      · rw [hcells, ite_eq_right hj]
      · rw [htrack, ite_eq_right hj]
      · rw [htrack, ite_eq_right hj]

private theorem Sound.create (S : Sound exclusive t h) {k : κ} (layout : Layout)
    (shared : exclusive k = false) : Sound exclusive (t.create k layout) (.renew k :: h) :=
  S.renew k (layout := layout) (fun h => by rw [shared] at h; cases h) rfl
    (fun q j => by
      rw [show (t.create k layout).cells.get q = (t.cells.get q).insert k (.fresh layout) from
        PerQueue.get_map .., Cells.get_insert])
    (fun j => tracks_get_erase ..)

private theorem Sound.erase (S : Sound exclusive t h) (k : κ) :
    Sound exclusive (t.erase k) (.renew k :: h) :=
  S.renew k (fun _ => rfl) rfl
    (fun q j => by
      rw [show (t.erase k).cells.get q = (t.cells.get q).erase k from PerQueue.get_map ..,
        cells_get_erase])
    (fun j => tracks_get_erase ..)

private theorem Sound.acquire (S : Sound exclusive t h) (k : κ) (layout : Layout) :
    Sound exclusive (t.acquire k layout) (.acquire k layout :: h) where
  log := S.log
  last := S.last
  cell j := by
    have hcells : ∀ q, ((t.acquire k layout).cells.get q).get j = if k == j then
        (if q = .graphics then .acquired layout else .received layout) else (t.cells.get q).get j :=
      fun q => by
        rw [show (t.acquire k layout).cells.get q = (t.cells.get q).insert k
          (if q = .graphics then .acquired layout else .received layout) from PerQueue.get_map ..,
          Cells.get_insert]
    have htrack : (t.acquire k layout).track j = if k == j then { owner := .held .graphics }
        else t.track j := tracks_get_insert ..
    by_cases hj : (k == j) = true
    · have he : k = j := by simpa using hj
      subst he
      simp only [hj, ite_true] at hcells htrack
      refine holds_new (by simp [past]) (fun r => ?_) (by rw [htrack]) (fun q => ?_) (.inl fun q => ?_)
      · rw [htrack]; exact PerQueue.get_build _ r
      · rw [hcells]
        simp only [known, past, start, hj, ite_true, List.foldr_nil]
        split
        · have := (explains_empty (κ := κ)).acquire k layout k
          simpa [Cells.get_insert] using this
        · exact inv_received layout
      · rw [hcells]
        split
        · exact (by decide : Use.present ≠ 0#32)
        · exact (by decide : Use.handover ≠ 0#32)
    · refine (S.cell j).other rfl (by simp [past, hj]) (by simp [start, hj]) (fun q => ?_) ?_ ?_
      · rw [hcells, ite_eq_right hj]
      · rw [htrack, ite_eq_right hj]
      · rw [htrack, ite_eq_right hj]

/-- The accesses of the step with which a queue gives cells away. -/
private theorem mem_releaseStep {payload : α} {keys : List κ} {k : κ} {a : Access} :
    (k, a) ∈ (releaseStep payload keys).accesses ↔ k ∈ keys ∧ a = ⟨Use.handover, .common⟩ := by
  simp only [releaseStep, List.mem_map, Prod.mk.injEq, mem_distinct]
  constructor
  · rintro ⟨_, h, rfl, rfl⟩; exact ⟨h, rfl⟩
  · rintro ⟨h, rfl⟩; exact ⟨k, h, rfl, rfl⟩

/-- `release` is `submit` and a change of the owner. -/
private theorem release_parts (t : Tracker κ) (g : Grouping) (payload : α) (source target : Queue)
    (keys : List κ) :
    let r := t.release g payload source target keys
    let b := t.submit (fun _ => true) g source [releaseStep payload keys]
    r.1.toStamp = b.1.toStamp ∧ r.1.ops = b.1.ops ∧ r.1.acquires = b.1.acquires ∧
    r.2.cells = b.2.cells ∧ r.2.last = b.2.last ∧
    (∀ k, r.2.track k = if k ∈ keys then { b.2.track k with owner := .moving source target }
      else b.2.track k) ∧
    (∀ k, r.1.releases.lookup k = if k ∈ keys then some target else none) ∧
    ∀ k, trace k b.1.ops ≠ [] ↔ k ∈ keys := by
  have hops := (submit_parts t (fun _ => true) g source [releaseStep payload keys]).1
  refine ⟨rfl, rfl, rfl, rfl, rfl, fun k => ?_, fun k => ?_, fun k => ⟨fun h => ?_, fun h he => ?_⟩⟩
  · have key : ∀ (l : List κ) (m : Tracks κ), Tracks.get (Tracker.handTo source (l.map (·, target)) m) k =
        if k ∈ l then { m.get k with owner := .moving source target } else m.get k := by
      intro l
      induction l with
      | nil => intro m; simp [Tracker.handTo]
      | cons j l ih =>
        intro m
        rw [show Tracker.handTo source ((j :: l).map (·, target)) m = Tracker.handTo source (l.map (·, target))
          (m.insert j { m.get j with owner := .moving source target }) from rfl, ih, tracks_get_insert]
        by_cases hj : j = k
        · subst hj; simp
        · simp [hj, Ne.symm hj]
    have := key (distinct keys) (t.submit (fun _ => true) g source [releaseStep payload keys]).2.tracks
    simp only [mem_distinct] at this
    have hq : (t.submit (fun _ => true) g source [releaseStep payload keys]).1.queue = source := Stamp.next_queue ..
    rw [show (t.release g payload source target keys).2.track k = Tracks.get (Tracker.handTo
      (t.submit (fun _ => true) g source [releaseStep payload keys]).1.queue ((distinct keys).map (·, target))
      (t.submit (fun _ => true) g source [releaseStep payload keys]).2.tracks) k from rfl, hq]
    exact this
  · have key : ∀ l : List κ, (l.map (·, target)).lookup k = if k ∈ l then some target else none := by
      intro l
      induction l with
      | nil => rfl
      | cons j l ih =>
        rw [List.map_cons, List.lookup_cons]
        by_cases hj : k = j
        · subst hj; simp
        · have : (k == j) = false := by simpa using hj
          simp [this, hj, ih]
    have := key (distinct keys)
    simp only [mem_distinct] at this
    exact this
  · rw [hops] at h
    obtain ⟨e, he⟩ := List.exists_mem_of_ne_nil _ h
    obtain ⟨st, hst, a, ha, _⟩ := of_mem_trace he
    rw [List.mem_singleton.1 hst] at ha
    exact (mem_releaseStep.1 ha).1
  · have := mem_trace g (t.cells.get source) (steps := [releaseStep payload keys]) (.head _)
      (mem_releaseStep.2 ⟨h, rfl⟩)
    rw [← hops, he] at this
    cases this

private theorem Sound.release (S : Sound exclusive t h) (g : Grouping) (payload : α)
    (source target : Queue) {keys : List κ} (hkeys : ∀ k ∈ keys, exclusive k = true) :
    Sound exclusive (t.release g payload source target keys).2
      (.submit (t.release g payload source target keys).1 :: h) := by
  obtain ⟨h1, h2, _, h3, h4, h5, _⟩ := release_parts t g payload source target keys
  have S' := S.submit (fun _ => true) g source (steps := [releaseStep payload keys]) (by
    intro st hst p hp
    rw [List.mem_singleton.1 hst] at hp
    obtain ⟨k, a⟩ := p
    obtain ⟨hk, rfl⟩ := mem_releaseStep.1 hp
    simp [hkeys k hk])
  refine ⟨S'.log, fun q => ?_, fun k => ?_⟩
  · rw [h4]; exact S'.last q
  · refine (S'.cell k).other rfl rfl (fun _ => rfl) (fun q => by rw [h3]) ?_ ?_
    · rw [h5]; split <;> rfl
    · rw [h5]; split <;> rfl

private theorem sound (r : Run exclusive t h) : Sound exclusive t h := by
  induction r with
  | empty => exact .empty
  | create layout _ shared ih => exact ih.create layout shared
  | erase k _ ih => exact ih.erase k
  | acquire layout _ _ ih => exact ih.acquire _ layout
  | submit g _ fits _ ih => exact ih.submit _ g _ fits
  | release g payload _ _ held ih => exact ih.release g payload _ _ fun k hk => (held k hk).1

end Runs

/-! ## Proofs: ownership -/

section Ownership

variable {exclusive : κ → Bool} {t : Tracker κ} {h : List (Act κ α)}

omit [LawfulHashable κ] in
private theorem acquires_nodup (ex : κ → Bool) (tracks : Tracks κ) (events : List (κ × Event)) :
    ((Tracker.acquires ex tracks events).map (·.1)).Nodup := by
  refine List.pairwise_map.2 ((distinct_nodup _).imp_of_mem fun {a b} ha hb hne he => hne ?_)
  obtain ⟨_, _, _, h1⟩ := mem_acquires.1 (show (a.1, a.2) ∈ Tracker.acquires ex tracks events from ha)
  obtain ⟨_, _, _, h2⟩ := mem_acquires.1 (show (b.1, b.2) ∈ Tracker.acquires ex tracks events from hb)
  rw [he, h2] at h1
  exact Prod.ext he (Owner.moving.inj h1).1.symm

omit [LawfulBEq κ] [Hashable κ] [LawfulHashable κ] in
/-- What the rules say of a submission whose acquires are those that the owner asks for. -/
private theorem ownerAfter_eq {s : Submission κ α} {k : κ} {o : Owner}
    (acquires : s.acquires.lookup k = if trace k s.ops ≠ [] then
      match o with | .moving source _ => some source | _ => none else none)
    (owned : trace k s.ops ≠ [] → ∀ r, o.holder = some r → r = s.queue) :
    ownerAfter k s o =
      match s.releases.lookup k with
      | some target => releaseOn s.queue target (if trace k s.ops = [] then o else .held s.queue)
      | none => some (if trace k s.ops = [] then o else .held s.queue) := by
  unfold ownerAfter
  rw [acquires]
  by_cases he : trace k s.ops = []
  · simp [he]
  · have owned := owned he
    cases o with
    | nobody => simp [he, useOn]
    | held r => have := owned r rfl; subst this; simp [he, useOn]
    | moving source target =>
      have := owned target rfl; subst this; simp [he, useOn, acquireOn]

private theorem owned_trace {ex : κ → Bool} {q : Queue} {steps : List (Step κ α)}
    (owned : t.Owned ex q steps) (g : Grouping) {k : κ} (hk : ex k = true)
    (hu : trace k (planGrouped g (t.cells.get q) steps).1 ≠ []) :
    ∀ r, (t.track k).owner.holder = some r → r = q := by
  obtain ⟨e, he⟩ := List.exists_mem_of_ne_nil _ hu
  obtain ⟨st, hst, a, ha, _⟩ := of_mem_trace he
  exact owned st hst _ ha hk

private theorem release_owned {source : Queue} {keys : List κ} {payload : α}
    (held : ∀ k ∈ keys, exclusive k = true ∧ (t.track k).owner.holder = some source) :
    t.Owned (fun _ => true) source [releaseStep payload keys] := by
  intro st hst p hp _ r hr
  rw [List.mem_singleton.1 hst] at hp
  obtain ⟨k, a⟩ := p
  rw [(held k (mem_releaseStep.1 hp).1).2] at hr
  exact (Option.some.inj hr).symm

private theorem mem_release (t : Tracker κ) (g : Grouping) (payload : α) (source target : Queue)
    {keys : List κ} {k : κ} (hk : k ∈ keys) :
    (k, target) ∈ (t.release g payload source target keys).1.releases := by
  rw [show (t.release g payload source target keys).1.releases = (distinct keys).map (·, target)
    from rfl]
  exact List.mem_map.2 ⟨k, mem_distinct.2 hk, rfl⟩

/-- What the tracker says of an owner after a submission. -/
private theorem submit_owner (ex : κ → Bool) (g : Grouping) (q : Queue) (steps : List (Step κ α))
    {k : κ} (hk : ex k = true) : ((t.submit ex g q steps).2.track k).owner =
      if trace k (t.submit ex g q steps).1.ops = [] then (t.track k).owner else .held q := by
  obtain ⟨_, _, h, _⟩ := submit_parts t ex g q steps
  rw [h, trackAfter, hk]; split <;> rfl

private theorem release_owner (t : Tracker κ) (g : Grouping) (payload : α) (source target : Queue)
    (keys : List κ) (k : κ) : ((t.release g payload source target keys).2.track k).owner =
      if k ∈ keys then .moving source target else (t.track k).owner := by
  obtain ⟨_, _, _, _, _, h1, _, h2⟩ := release_parts t g payload source target keys
  rw [h1]
  split
  · rfl
  · rename_i hk
    rw [submit_owner _ _ _ _ rfl, ite_eq_left (Classical.not_not.1 fun h => hk ((h2 k).1 h))]

private theorem owner_eq (r : Run exclusive t h) {k : κ} (hk : exclusive k = true) :
    owner k h = some (t.track k).owner := by
  induction r with
  | empty => simp [owner, Tracker.track, Tracks.get]
  | @create t h j layout _ shared ih =>
    have hj : (j == k) = false := by
      rw [Bool.eq_false_iff]; intro h; rw [beq_iff_eq.1 h, hk] at shared; cases shared
    rw [owner, show (t.create j layout).track k = _ from tracks_get_erase ..]
    simp only [hj, Bool.false_eq_true, ite_false]
    exact ih
  | @erase t h j _ ih =>
    rw [owner, show (t.erase j).track k = _ from tracks_get_erase ..]
    split
    · rfl
    · exact ih
  | @acquire t h j layout _ _ ih =>
    rw [owner, show (t.acquire j layout).track k = _ from tracks_get_insert ..]
    split
    · rfl
    · exact ih
  | @submit t h q steps g r fits owned ih =>
    obtain ⟨hops, hstamp, _, _, _, hrel, hacq⟩ := submit_parts t exclusive g q steps
    have hq : (t.submit exclusive g q steps).1.queue = q := by rw [hstamp]; exact Stamp.next_queue ..
    rw [owner, ih, Option.bind_some, ownerAfter_eq (by rw [hacq]; simp [hk]) ?_, hrel,
      submit_owner _ _ _ _ hk, hq]
    · rfl
    · rw [hq, hops]; exact owned_trace owned g hk
  | @release t h source target keys g payload r ne held ih =>
    obtain ⟨h1, h2, h3, _, _, _, h4, h5⟩ := release_parts t g payload source target keys
    obtain ⟨hops, hstamp, _, _, _, _, hacq⟩ :=
      submit_parts t (fun _ => true) g source [releaseStep payload keys]
    have hq : (t.release g payload source target keys).1.queue = source := by
      rw [h1, hstamp]; exact Stamp.next_queue ..
    rw [owner, ih, Option.bind_some, ownerAfter_eq (by rw [h2, h3, hacq]; simp) ?_, h4, h2,
      release_owner, hq]
    · by_cases hm : k ∈ keys
      · simp [hm, (h5 k).2 hm, releaseOn]
      · simp [hm, Classical.not_not.1 fun h => hm ((h5 k).1 h)]
    · rw [hq, h2, hops]; exact owned_trace (release_owned held) g rfl

/-- If every write leaves the same layout, the cell ends in it. -/
private theorem layout_eq {es : List Event} {layout : Layout}
    (hw : ∀ e ∈ es, e.isWrite = true → layoutAfter e = layout) : ∀ {c c' : Cell},
    runTrace c es = some c' → c.layout = layout ∨ es.any Event.isWrite = true → c'.layout = layout := by
  induction es with
  | nil => intro c c' h hc; cases h; simpa using hc
  | cons e es ih =>
    intro c c' h hc
    obtain ⟨c1, h1, h2⟩ := Option.bind_eq_some_iff.1 h
    refine ih (fun e he => hw e (.tail _ he)) h2 ?_
    have hl := (apply_spec h1).1
    by_cases he : e.isWrite = true
    · rw [ite_eq_left he] at hl; exact .inl (hl.trans (hw e (.head _) he))
    · rw [ite_eq_right he] at hl
      simpa [hl, he] using hc

/-- A released cell. The last submission that touched it is the one that released it. -/
private structure Moving (t : Tracker κ) (h : List (Act κ α)) (k : κ) (source target : Queue) :
    Prop where
  ne : source ≠ target
  received : (t.cells.get target).get k = .received .common
  released : ∃ newer s older, h = newer ++ .submit s :: older ∧ s.queue = source ∧
    (k, target) ∈ s.releases ∧ (∀ a ∈ newer, Leaves k a) ∧
    ∃ x ∈ past k h, x.point = s.point ∧ x.event.isWrite = true

omit [LawfulHashable κ] in
private theorem Moving.other {t' : Tracker κ} {k : κ} {source target : Queue}
    (M : Moving t h k source target) {a : Act κ α} (ha : Leaves k a)
    (hcell : ∀ q, (t'.cells.get q).get k = (t.cells.get q).get k) :
    Moving t' (a :: h) k source target := by
  obtain ⟨h1, h2, newer, s, older, rfl, h3, h4, h5, x, hx, h6⟩ := M
  refine ⟨h1, by rw [hcell, h2], a :: newer, s, older, rfl, h3, h4, ?_, x, ?_, h6⟩
  · intro b hb
    rcases List.mem_cons.1 hb with rfl | hb
    · exact ha
    · exact h5 b hb
  · cases a with
    | submit s' => rw [past, show trace k s'.ops = [] from ha]; exact hx
    | renew j => simpa [past, show ¬ j = k from ha] using hx
    | acquire j _ => simpa [past, show ¬ j = k from ha] using hx

/-- A submission that does not touch a cell leaves what every queue knows of it. -/
private theorem submit_untouched {ex : κ → Bool} {g : Grouping} {q : Queue}
    {steps : List (Step κ α)} {k : κ} (he : trace k (t.submit ex g q steps).1.ops = []) (p : Queue) :
    ((t.submit ex g q steps).2.cells.get p).get k = (t.cells.get p).get k := by
  obtain ⟨hops, _, _, hcells, _⟩ := submit_parts t ex g q steps
  have hrun := run_planned g (t.cells.get q) steps k
  rw [← hops, he] at hrun
  rw [hcells, he]
  split
  · rename_i hp; subst hp; exact (Option.some.inj hrun).symm
  · rfl

private theorem moving (r : Run exclusive t h) {k : κ} (hk : exclusive k = true)
    {source target : Queue} (ho : (t.track k).owner = .moving source target) :
    Moving t h k source target := by
  induction r with
  | empty => simp [Tracker.track, Tracks.get] at ho
  | @create t h j layout _ shared ih =>
    have hj : (j == k) = false := by
      rw [Bool.eq_false_iff]; intro h; rw [beq_iff_eq.1 h, hk] at shared; cases shared
    rw [show (t.create j layout).track k = _ from tracks_get_erase .., hj] at ho
    refine (ih ho).other (show j ≠ k by simpa using hj) fun q => ?_
    rw [show (t.create j layout).cells.get q = (t.cells.get q).insert j (.fresh layout) from
      PerQueue.get_map .., Cells.get_insert, hj]; rfl
  | @erase t h j _ ih =>
    rw [show (t.erase j).track k = _ from tracks_get_erase ..] at ho
    by_cases hj : (j == k) = true
    · simp [hj] at ho
    · rw [ite_eq_right hj] at ho
      refine (ih ho).other (show j ≠ k by simpa using hj) fun q => ?_
      rw [show (t.erase j).cells.get q = (t.cells.get q).erase j from PerQueue.get_map ..,
        cells_get_erase, ite_eq_right hj]
  | @acquire t h j layout _ _ ih =>
    rw [show (t.acquire j layout).track k = _ from tracks_get_insert ..] at ho
    by_cases hj : (j == k) = true
    · simp [hj] at ho
    · rw [ite_eq_right hj] at ho
      refine (ih ho).other (show j ≠ k by simpa using hj) fun q => ?_
      rw [show (t.acquire j layout).cells.get q = (t.cells.get q).insert j
        (if q = .graphics then .acquired layout else .received layout) from PerQueue.get_map ..,
        Cells.get_insert, ite_eq_right hj]
  | @submit t h q steps g r fits owned ih =>
    rw [submit_owner _ _ _ _ hk] at ho
    split at ho
    · rename_i he; exact (ih ho).other he (submit_untouched he)
    · cases ho
  | @release t h source' target' keys g payload r ne held ih =>
    obtain ⟨h1, h2, h3, h4, _, _, h6, h7⟩ := release_parts t g payload source' target' keys
    obtain ⟨hops, hstamp, _, hcells, _⟩ :=
      submit_parts t (fun _ => true) g source' [releaseStep payload keys]
    rw [release_owner] at ho
    split at ho
    · rename_i hm
      cases ho
      have hq : (t.release g payload source target keys).1.queue = source := by
        rw [h1, hstamp]; exact Stamp.next_queue ..
      have hrun := run_planned g (t.cells.get source) [releaseStep payload keys] k
      rw [← hops] at hrun
      have hmem : Event.access ⟨Use.handover, .common⟩ ∈
          trace k (t.submit (fun _ => true) g source [releaseStep payload keys]).1.ops := by
        rw [hops]
        exact mem_trace g _ (List.mem_singleton.2 rfl) (mem_releaseStep.2 ⟨hm, rfl⟩)
      have hany := List.any_eq_true.2 ⟨_, hmem, (by decide : Event.isWrite _ = true)⟩
      have hlayout := layout_eq (layout := .common) (fun e he _ => by
        rw [hops] at he
        obtain ⟨st, hst, a, ha, h⟩ := of_mem_trace he
        rw [List.mem_singleton.1 hst] at ha
        obtain ⟨_, rfl⟩ := mem_releaseStep.1 ha
        rcases h with rfl | ⟨b, rfl, hb⟩
        · rfl
        · exact hb) hrun (.inr hany)
      refine ⟨ne, ?_, [], _, h, rfl, hq, mem_release t g payload source target hm, by simp,
        ⟨source, (t.release g payload source target keys).1.value, .access ⟨Use.handover, .common⟩⟩, ?_,
        ?_, (by decide : Event.isWrite (.access ⟨Use.handover, .common⟩) = true)⟩
      · rw [h4, hcells, ite_eq_right (Ne.symm ne), ite_eq_left hany, hlayout]
      · rw [past, h2, hq]
        exact List.mem_append_left _ (List.mem_map.2 ⟨_, List.mem_reverse.2 hmem, rfl⟩)
      · rw [Entry.point, Stamp.point, hq]
    · rename_i hm
      have he := Classical.not_not.1 fun h => hm ((h7 k).1 h)
      exact (ih ho).other (by rw [Leaves, h2]; exact he) fun p => by rw [h4]; exact submit_untouched he p

/-- The acquires of a new submission come after the releases. -/
private theorem acquire_released (r : Run exclusive t h) (ex : κ → Bool) (g : Grouping) {q : Queue}
    {steps : List (Step κ α)} (owned : t.Owned ex q steps) {k : κ} (hk : exclusive k = true)
    {source : Queue} (hm : (k, source) ∈ (t.submit ex g q steps).1.acquires) :
    ∃ between s older, h = between ++ .submit s :: older ∧ s.queue = source ∧
      (k, q) ∈ s.releases ∧ (∀ a ∈ between, Leaves k a) ∧
      Synced ((t.submit ex g q steps).1.toStamp :: stamps h) s.point
        (t.submit ex g q steps).1.point := by
  obtain ⟨hops, hstamp, _⟩ := submit_parts t ex g q steps
  obtain ⟨h1, h2, target, ho⟩ := mem_acquires.1 hm
  have htarget : target = q := owned_trace owned g h1 (hops ▸ h2 : trace k _ ≠ []) target (by
    rw [show (t.track k).owner = .moving source target from ho]; rfl)
  subst htarget
  obtain ⟨ne, _, between, s, older, h3, h4, h5, h6, x, hx, hp, hw⟩ := moving r hk ho
  refine ⟨between, s, older, h3, h4, h5, h6, ?_⟩
  obtain ⟨e, he⟩ := List.exists_mem_of_ne_nil _ h2
  have hxq : x.queue ≠ target := by
    rw [show x.queue = s.queue from congrArg (·.1) hp, h4]; exact ne
  have := (sound r).synced (mem_only.1 he) hx hxq (by simp [hw])
  rw [← hp, Stamp.point, show (t.submit ex g target steps).1.queue = target by
    rw [hstamp]; exact Stamp.next_queue .., hstamp]
  exact this

end Ownership

end Queues

/-! ## Results -/

section Results

open Queues

variable {exclusive : κ → Bool} {t : Tracker κ} {h : List (Act κ α)}

/-- **The hazard rules accept a submission** from what its queue knows, and the tracker reports what
the queue knows after it. -/
theorem Tracker.submit_sound (t : Tracker κ) (exclusive : κ → Bool) (g : Grouping) (q : Queue)
    (steps : List (Step κ α)) :
    ∃ c, (t.cells.get q).execAll (t.submit exclusive g q steps).1.ops = some c ∧
      ∀ k, c.get k = ((t.submit exclusive g q steps).2.cells.get q).get k := by
  obtain ⟨hops, _, _, hcells, _⟩ := submit_parts t exclusive g q steps
  obtain ⟨c, h1, h2⟩ := planGrouped_sound g steps (t.cells.get q)
  exact ⟨c, by rw [hops, h1], fun k => by rw [h2, hcells, ite_eq_left rfl]⟩

/-- **Faithfulness.** The steps come through unchanged and in order. -/
theorem Tracker.submit_steps (t : Tracker κ) (exclusive : κ → Bool) (g : Grouping) (q : Queue)
    (steps : List (Step κ α)) :
    (t.submit exclusive g q steps).1.ops.filterMap Op.step? = steps :=
  planGrouped_steps g steps _

/-- No cell is acquired twice in a submission. -/
theorem Tracker.submit_acquires_nodup (t : Tracker κ) (exclusive : κ → Bool) (g : Grouping)
    (q : Queue) (steps : List (Step κ α)) :
    ((t.submit exclusive g q steps).1.acquires.map (·.1)).Nodup := acquires_nodup ..

/-- **The submissions of a run obey `LRHI/Core/Timeline.lean`.** So they wait only for earlier ones
(`Log.waits_submitted`), cannot block each other (`Log.no_deadlock`), have exact clocks
(`Log.finished_iff`, `Log.synced_iff`), and no wait too many (`Log.waits_distinct`,
`Log.waits_needed`). -/
theorem Run.log (r : Run exclusive t h) : Log (stamps h) ∧ ∀ q, t.last.get q = newest (stamps h) q :=
  ⟨(sound r).log, (sound r).last⟩

/--
**No race, on any queue or across them.** In every state that a device can reach:

- What each queue knows of the cells is right: the state of each cell describes the history that the
  queue has of it, and this history has no race. This is the hypothesis of the theorems for one queue.
- Every two conflicting events on a cell, whatever queues they ran on, are ordered by barriers or by
  a semaphore, as `Queues.RaceFree` says.
-/
theorem Run.raceFree (r : Run exclusive t h) :
    (∀ q, Explains (fun k => known q k h) (t.cells.get q)) ∧
      ∀ k, Queues.RaceFree (stamps h) (past k h) :=
  ⟨fun q k => ((sound r).cell k).explains q, fun k => ((sound r).cell k).race⟩

private theorem barrier_for {d : UseSet} {v : Nat} (hv : ¬ Mem v d) {mid : List Event} :
    After (fun _ => False) (Mem · d) mid v →
      ∃ b, .barrier b ∈ mid ∧ Mem v b.dst ∧ b.src ≠ 0#32 := by
  induction mid with
  | nil => exact fun h => absurd h hv
  | cons e mid ih =>
    intro h
    have older : After (fun _ => False) (Mem · d) mid v →
        ∃ b, .barrier b ∈ e :: mid ∧ Mem v b.dst ∧ b.src ≠ 0#32 := fun h =>
      let ⟨b, hb, h⟩ := ih h; ⟨b, .tail _ hb, h⟩
    cases e with
    | access => exact older h
    | barrier b =>
      rcases h with h | ⟨h1, w, h2, _⟩
      · exact older h
      · exact ⟨b, .head _, h1, fun h0 => not_mem_zero w (h0 ▸ h2)⟩

/-- **A semaphore does not reach the CPU, so a barrier does.** If a queue makes a cell ready for the CPU
(`Use.hostRead` is bit 14) that another queue wrote, then it has a barrier for that after the semaphore.
In the layout `undefined` there would be nothing to read. -/
theorem Run.hostRead (r : Run exclusive t h) {q : Queue} {k : κ} {newer mid older : List Event}
    {a : Access} {layout : Layout} (hk : known q k h = newer ++ .access a :: (mid ++ arrival layout :: older))
    (hl : layout ≠ .undefined) (ha : Mem 14 a.uses) :
    ∃ b, .barrier b ∈ mid ∧ Mem 14 b.dst ∧ b.src ≠ 0#32 := by
  have key : ∀ newer, Race.RaceFree (newer ++ .access a :: (mid ++ arrival layout :: older)) →
      WaitsFor (fun _ => False) (Mem · Use.device) mid (.access a) := by
    intro newer
    induction newer with
    | nil =>
      exact fun hf => hf.2 mid _ older rfl rfl (by simp [arrival, Event.isWrite, Ne.symm hl]) _ _
        (.transition (Ne.symm hl))
    | cons e newer ih => exact fun hf => ih hf.1
  exact barrier_for (by decide) (key newer (hk ▸ (((sound r).cell k).explains q).2) 14 ha)

/-- **What the CPU may read.** If the cell of any queue says that the CPU can read now, then barriers have
made each write that this queue knows of visible to the CPU. Writes of other queues are among them, as an
`arrival`, which by itself is visible to the device only. -/
theorem Run.hostVisible (r : Run exclusive t h) {q : Queue} {k : κ}
    (hs : ((t.cells.get q).get k).safe ⟨Use.hostRead, .linear⟩ = true)
    {mid rest : List Event} {o : Event} (hk : known q k h = mid ++ o :: rest) (ho : o.isWrite = true)
    {self begin : Nat → Prop} (origin : Origin o self begin) : After self begin mid 14 :=
  (((sound r).cell k).explains q).1.visible mid o rest hk ho self begin origin 14
    ((safe_scopes hs).1 14 (by decide))

/-- **`lastUse` misses nothing.** Once its submissions are finished, all uses of the cell are. -/
theorem Run.lastUse (r : Run exclusive t h) {k : κ} {x : Entry} (hx : x ∈ past k h) :
    x.value ≤ (t.lastUse k).get x.queue := by
  have := (((sound r).cell k).covers x hx).2
  unfold Tracker.lastUse
  cases hq : x.queue <;> rw [hq] at this <;> exact this

/-- **Ownership.** The submissions of a run obey the rules of ownership for every exclusive cell, and
the tracker knows the owner. -/
theorem Run.owner (r : Run exclusive t h) {k : κ} (hk : exclusive k = true) :
    Queues.owner k h = some (t.track k).owner := owner_eq r hk

/-- What `Run.acquire_released` says of the submission `s`, with `h` submitted before it. -/
private def Released (exclusive : κ → Bool) (s : Submission κ α) (log : List Stamp)
    (h : List (Act κ α)) : Prop :=
  ∀ k source, exclusive k = true → (k, source) ∈ s.acquires →
    ∃ between s' before, h = between ++ .submit s' :: before ∧ s'.queue = source ∧
      (k, s.queue) ∈ s'.releases ∧ (∀ a ∈ between, Leaves k a) ∧ Synced log s'.point s.point

omit [LawfulBEq κ] [Hashable κ] [LawfulHashable κ] in
private theorem released_cons {a : Act κ α} (new : ∀ s, a = .submit s →
      Released exclusive s (s.toStamp :: stamps h) h)
    (old : ∀ newer s older, h = newer ++ .submit s :: older → Released exclusive s (stamps h) older) :
    ∀ newer s older, a :: h = newer ++ .submit s :: older →
      Released exclusive s (stamps (a :: h)) older := by
  intro newer s older heq
  cases newer with
  | nil => cases heq; exact new s rfl
  | cons b newer =>
    intro k source hk hm
    obtain ⟨between, s', before, h1, h2, h3, h4, h5⟩ :=
      old newer s older (List.cons.inj heq).2 k source hk hm
    refine ⟨between, s', before, h1, h2, h3, h4, h5.mono fun x hx => ?_⟩
    cases a with
    | submit => exact .tail _ hx
    | renew => exact hx
    | acquire => exact hx

/-- **An acquire comes after its release, through a semaphore.** Nothing touches the cell in between,
so a release is followed by at most one acquire. -/
theorem Run.acquire_released (r : Run exclusive t h) {newer older : List (Act κ α)}
    {s : Submission κ α} (hs : h = newer ++ .submit s :: older) {k : κ} {source : Queue}
    (hk : exclusive k = true) (ha : (k, source) ∈ s.acquires) :
    ∃ between s' before, older = between ++ .submit s' :: before ∧ s'.queue = source ∧
      (k, s.queue) ∈ s'.releases ∧ (∀ a ∈ between, Leaves k a) ∧
      Synced (stamps h) s'.point s.point := by
  suffices key : ∀ newer s older, h = newer ++ .submit s :: older →
      Released exclusive s (stamps h) older from key newer s older hs k source hk ha
  clear hs ha
  induction r with
  | empty => intro newer s older h; simp at h
  | create _ _ _ ih => exact released_cons (fun _ h => by cases h) ih
  | erase _ _ ih => exact released_cons (fun _ h => by cases h) ih
  | acquire _ _ _ ih => exact released_cons (fun _ h => by cases h) ih
  | @submit t h q steps g r fits owned ih =>
    refine released_cons (fun s hs k source hk hm => ?_) ih
    cases hs
    rw [show (t.submit exclusive g q steps).1.queue = q from Stamp.next_queue ..]
    exact Queues.acquire_released r exclusive g owned hk hm
  | @release t h from' target keys g payload r ne held ih =>
    refine released_cons (fun s hs k source hk hm => ?_) ih
    cases hs
    rw [show (t.release g payload from' target keys).1.queue = from' from Stamp.next_queue ..]
    exact Queues.acquire_released r (fun _ => true) g (release_owned held) hk hm

/-- The queue that is about to acquire a cell knows it in the layout that the release left, and its
first barrier waits for the handover. -/
theorem Run.moving_received (r : Run exclusive t h) {k : κ} (hk : exclusive k = true)
    {source target : Queue} (ho : (t.track k).owner = .moving source target) :
    (t.cells.get target).get k = .received .common := (moving r hk ho).received

/-! ### Handing over -/

private theorem handovers_spec (t : Tracker κ) (exclusive : κ → Bool) (q : Queue)
    (steps : List (Step κ α)) :
    (t.handovers exclusive q steps).Pairwise (·.1 ≠ ·.1) ∧
    (∀ p ∈ t.handovers exclusive q steps, p.1 ≠ q ∧
      ∀ k ∈ p.2, exclusive k = true ∧ (t.track k).owner.holder = some p.1) ∧
    ∀ st ∈ steps, ∀ p ∈ st.accesses, exclusive p.1 = true → ∀ r, r ≠ q →
      (t.track p.1).owner.holder = some r →
      ∃ keys, (r, keys) ∈ t.handovers exclusive q steps ∧ p.1 ∈ keys := by
  obtain ⟨ha, hb, hab, all⟩ := q.others_spec
  unfold Tracker.handovers
  generalize q.others = o at *
  obtain ⟨a, b⟩ := o
  have mem : ∀ {r : Queue} {k : κ}, k ∈ distinct (steps.flatMap fun st =>
      st.accesses.filterMap fun (k, _) =>
        if exclusive k && (t.track k).owner.holder == some r then some k else none) ↔
      ∃ st ∈ steps, ∃ p ∈ st.accesses, p.1 = k ∧ exclusive k = true ∧
        (t.track k).owner.holder = some r := by
    intro r k
    simp only [mem_distinct, List.mem_flatMap, List.mem_filterMap, Option.ite_none_right_eq_some,
      Bool.and_eq_true, beq_iff_eq, Option.some.injEq]
    constructor
    · rintro ⟨st, hst, p, hp, ⟨h1, h2⟩, rfl⟩; exact ⟨st, hst, p, hp, rfl, h1, h2⟩
    · rintro ⟨st, hst, p, hp, rfl, h1, h2⟩; exact ⟨st, hst, p, hp, ⟨h1, h2⟩, rfl⟩
  dsimp only at *
  refine ⟨.filter _ (by simpa using hab), fun p hp => ?_, fun st hst p hp hx r hr hh => ?_⟩
  · have hp := (List.mem_filter.1 hp).1
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact ⟨ha, fun k hk => let ⟨_, _, _, _, _, h⟩ := mem.1 hk; h⟩
    · exact ⟨hb, fun k hk => let ⟨_, _, _, _, _, h⟩ := mem.1 hk; h⟩
  · have hk := mem.2 ⟨st, hst, p, hp, rfl, hx, hh⟩
    refine ⟨_, List.mem_filter.2 ⟨?_, ?_⟩, hk⟩
    · rcases (all r).resolve_left hr with rfl | rfl <;> simp
    · simpa using List.ne_nil_of_mem hk

/-- The state after the handovers, which are part of a run themselves. -/
private theorem handOver_spec (g : Grouping) (nop : α) (q : Queue) (groups : List (Queue × List κ)) :
    ∀ {t : Tracker κ} {h : List (Act κ α)}, Run exclusive t h → groups.Pairwise (·.1 ≠ ·.1) →
    (∀ p ∈ groups, p.1 ≠ q ∧ ∀ k ∈ p.2, exclusive k = true ∧ (t.track k).owner.holder = some p.1) →
    Run exclusive (t.handOver g nop q groups).2
      ((t.handOver g nop q groups).1.reverse.map .submit ++ h) ∧
    ∀ k, ((∃ p ∈ groups, k ∈ p.2) → ((t.handOver g nop q groups).2.track k).owner.holder = some q) ∧
      ((∀ p ∈ groups, k ∉ p.2) →
        ((t.handOver g nop q groups).2.track k).owner = (t.track k).owner) := by
  induction groups with
  | nil => intro t h r _ _; exact ⟨r, fun k => ⟨by simp, fun _ => rfl⟩⟩
  | cons p groups ih =>
    obtain ⟨source, keys⟩ := p
    intro t h r hne hheld
    obtain ⟨h1, h2⟩ := List.pairwise_cons.1 hne
    obtain ⟨h3, h4⟩ := hheld _ (.head _)
    have r' := r.release g nop h3 h4
    have howner := release_owner t g nop source q keys
    obtain ⟨i1, i2⟩ := ih r' h2 fun p hp => by
      obtain ⟨h5, h6⟩ := hheld p (.tail _ hp)
      refine ⟨h5, fun k hk => ⟨(h6 k hk).1, ?_⟩⟩
      have : k ∉ keys := fun hk' => h1 p hp (by
        have := (h6 k hk).2; rw [(h4 k hk').2] at this; exact Option.some.inj this)
      rw [howner, ite_eq_right this]; exact (h6 k hk).2
    refine ⟨by simpa [Tracker.handOver] using i1, fun k => ⟨fun hk => ?_, fun hk => ?_⟩⟩
    · by_cases hg : ∃ p ∈ groups, k ∈ p.2
      · exact (i2 k).1 hg
      · obtain ⟨p, hp, hk⟩ := hk
        rcases List.mem_cons.1 hp with rfl | hp
        · have := (i2 k).2 fun p hp hk => hg ⟨p, hp, hk⟩
          rw [howner, ite_eq_left hk] at this
          exact (congrArg Owner.holder this : _)
        · exact absurd ⟨p, hp, hk⟩ hg
    · have := (i2 k).2 fun p hp => hk p (.tail _ hp)
      rw [howner, ite_eq_right (hk _ (.head _))] at this
      exact this

/-- **After the handovers, the queue owns what it uses.** They are submissions of a run themselves. -/
theorem Run.handOver (r : Run exclusive t h) (g : Grouping) (nop : α) (q : Queue)
    (steps : List (Step κ α)) :
    let (first, t') := t.handOver g nop q (t.handovers exclusive q steps)
    Run exclusive t' (first.reverse.map .submit ++ h) ∧ t'.Owned exclusive q steps := by
  obtain ⟨h1, h2, h3⟩ := handovers_spec t exclusive q steps
  obtain ⟨i1, i2⟩ := handOver_spec g nop q _ r h1 h2
  refine ⟨i1, fun st hst p hp hx holder hh => ?_⟩
  by_cases hg : ∃ p' ∈ t.handovers exclusive q steps, p.1 ∈ p'.2
  · rw [(i2 p.1).1 hg] at hh; exact (Option.some.inj hh).symm
  · rw [(i2 p.1).2 fun p' hp' hk => hg ⟨p', hp', hk⟩] at hh
    refine Classical.byContradiction fun hne => ?_
    obtain ⟨keys, h4, h5⟩ := h3 st hst p hp hx holder hne hh
    exact hg ⟨_, h4, h5⟩

/-- **`schedule` needs no precondition on ownership.** Whatever it is asked to run on whatever queue,
the submissions that it returns belong to a run, so all of the above holds for them. -/
theorem Run.schedule (r : Run exclusive t h) (g : Grouping) (nop : α) (q : Queue)
    {steps : List (Step κ α)} (fits : Fits exclusive steps) :
    let (submissions, t') := t.schedule exclusive g nop q steps
    Run exclusive t' (submissions.reverse.map .submit ++ h) := by
  obtain ⟨r', owned⟩ := r.handOver g nop q steps
  have := r'.submit g fits owned
  simpa [Tracker.schedule] using this

end Results

/-! ## Two things that must not be left out -/

namespace Queues

/-- **A write waits for the readers on other queues, not only for the last write.** The copy queue
writes a buffer, the compute queue reads it, and the graphics queue writes it again. If graphics waits
for the copy alone, it races with the compute queue. -/
theorem readers_needed :
    ¬ RaceFree [⟨.graphics, [(.copy, 1)], ⟨1, 0, 1⟩⟩, ⟨.compute, [(.copy, 1)], ⟨0, 1, 1⟩⟩,
        ⟨.copy, [], ⟨0, 0, 1⟩⟩]
      [⟨.graphics, 1, .access ⟨Use.storageWriteFS, .linear⟩⟩,
        ⟨.compute, 1, .access ⟨Use.uniformCS, .linear⟩⟩,
        ⟨.copy, 1, .access ⟨Use.copyDst, .linear⟩⟩] := by
  intro h
  -- The timelines can be at (1, 0, 1): graphics has finished before compute has.
  rcases h.2 [] _ _ rfl rfl rfl (· = 5) (fun _ => False) (.access (by decide)) with ⟨h, _⟩ | ⟨h, _⟩
  · exact absurd (h.finished (done := ⟨1, 0, 1⟩) (by decide) (by decide)) (by decide)
  · cases h

/-- **A received cell is not a fresh one.** The first transition after a handover would have an empty
first scope, and would not wait for the semaphore. -/
theorem fresh_has_no_scope :
    let use : Access := ⟨Use.sampledFS, .shaderReadOnly⟩
    ((Cell.fresh .common).plan use).map (·.src) = some 0#32 ∧
      ((Cell.received .common).plan use).map (·.src) = some Use.handover := by
  decide

end Queues

end LRHI
