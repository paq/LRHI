module


/-!
# Queues and their timelines

The model gives each of the three queues its own submission count, starting at one. A `Clock`
holds all three counts. `LRHI.Device` publishes one device-wide point across the queues.
-/

@[expose] public section

namespace LRHI

inductive Queue where
  /-- Does everything. -/
  | graphics
  /-- Dispatches and copies. -/
  | compute
  | copy
  deriving Repr, DecidableEq, Inhabited, Hashable

def Queue.all : List Queue := [.graphics, .compute, .copy]

theorem Queue.mem_all (q : Queue) : q ∈ Queue.all := by cases q <;> decide

/-- A submission for each queue, or zero for none. -/
@[ext] structure Clock where
  graphics : Nat := 0
  compute : Nat := 0
  copy : Nat := 0
  deriving Repr, DecidableEq, Inhabited

namespace Clock

def get (c : Clock) : Queue → Nat
  | .graphics => c.graphics
  | .compute => c.compute
  | .copy => c.copy

def set (c : Clock) (q : Queue) (n : Nat) : Clock :=
  match q with
  | .graphics => { c with graphics := n }
  | .compute => { c with compute := n }
  | .copy => { c with copy := n }

/-- The later submission of each queue. -/
def join (a b : Clock) : Clock :=
  ⟨max a.graphics b.graphics, max a.compute b.compute, max a.copy b.copy⟩

/-- Whether every submission in `a` is finished once those in `b` are. -/
def le (a b : Clock) : Bool :=
  a.graphics ≤ b.graphics && a.compute ≤ b.compute && a.copy ≤ b.copy

theorem get_zero (q : Queue) : ({} : Clock).get q = 0 := by cases q <;> rfl

theorem ext_get {a b : Clock} (h : ∀ q, a.get q = b.get q) : a = b :=
  Clock.ext (h .graphics) (h .compute) (h .copy)

theorem get_set (c : Clock) (q r : Queue) (n : Nat) : (c.set q n).get r = if q = r then n else c.get r := by
  cases q <;> cases r <;> simp [get, set]

theorem get_join (a b : Clock) (q : Queue) : (a.join b).get q = max (a.get q) (b.get q) := by
  cases q <;> rfl

theorem le_iff {a b : Clock} : a.le b = true ↔ ∀ q, a.get q ≤ b.get q := by
  simp only [le, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ q => by cases q <;> assumption, fun h => ⟨⟨h .graphics, h .compute⟩, h .copy⟩⟩

theorem le_refl (a : Clock) : a.le a = true := le_iff.2 fun _ => Nat.le_refl _

theorem le_trans {a b c : Clock} (h1 : a.le b = true) (h2 : b.le c = true) : a.le c = true :=
  le_iff.2 fun q => Nat.le_trans (le_iff.1 h1 q) (le_iff.1 h2 q)

end Clock
end LRHI
