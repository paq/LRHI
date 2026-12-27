import LRHI.Core.RaceCheck

/-!
Writes histories of one cell as litmus tests for Khronos's Vulkan-MemoryModel, with the answer that
`raceCheck` gives. See README.md.

    lake env lean --run tests/litmus/Gen.lean OUT COUNT SEED
-/

open LRHI LRHI.Race

/-- The uses in play. Three reads and two writes are enough for every way that scopes can meet. -/
def reads : Array UseSet := #[Use.sampledVS, Use.sampledFS, Use.sampledCS]
def writes : Array UseSet := #[Use.storageWriteFS, Use.storageWriteCS]

def pick (xs : Array UseSet) : StateM StdGen UseSet := do
  return xs[(← modifyGet (randNat · 0 (xs.size - 1)))]!

def subset (xs : Array UseSet) : StateM StdGen UseSet := do
  let mut u := 0#32
  for x in xs do
    if (← modifyGet (randNat · 0 1)) == 1 then u := u ||| x
  return u

def randomEvent : StateM StdGen Event := do
  match ← modifyGet (randNat · 0 5) with
  | 0 => return .access ⟨← pick writes, .general⟩
  | 1 => return .access ⟨← pick reads, .general⟩
  -- A step may read in several stages. It is not empty.
  | 2 => return .access ⟨(← pick reads) ||| (← pick reads), .general⟩
  | n =>
    let new := if n == 5 then Layout.shaderReadOnly else .general
    return .barrier ⟨← subset (reads ++ writes), ← subset (reads ++ writes), .general, new⟩

/-- The threads of one event, each with its uses and its instructions. -/
def threads (value : Nat) : Event → List (Option UseSet × List String)
  | .access a => (reads ++ writes).toList.filterMap fun u =>
      if a.uses &&& u = 0#32 then none
      else some (some u, [if u.writes then s!"st.sc0 x = {value}" else "ld.sc0 x"])
  | .barrier b => [(none, if b.old == b.new then ["avdevice", "visdevice"]
      else ["avdevice", s!"st.sc0 x = {value}", "avdevice", "visdevice"])]

/-- The scope that a thread leaves through, and the one that it is entered through. -/
def outScope (e : Event) (u : Option UseSet) : UseSet :=
  match e with | .access _ => u.getD 0#32 | .barrier b => b.dst
def inScope (e : Event) (u : Option UseSet) : UseSet :=
  match e with | .access _ => u.getD 0#32 | .barrier b => b.src

/-- `h` has the oldest event first. -/
def litmus (h : List Event) : String := Id.run do
  let mut out := ""
  let mut all : Array (Nat × Event × Option UseSet) := #[]
  let mut ssw := ""
  for (e, i) in h.zipIdx do
    for (u, code) in threads (i + 1) e do
      let t := all.size
      out := out ++ s!"NEWWG\nNEWSG\nNEWTHREAD {t}\n" ++ "\n".intercalate code ++ "\n"
      for ((j, f, v), s) in all.zipIdx do
        -- Two accesses never synchronize directly.
        let barrier := match e, f with | .access _, .access _ => false | _, _ => true
        if j < i && barrier && outScope f v &&& inScope e u != 0#32 then
          ssw := ssw ++ s!"SSW {s} {t}\n"
      all := all.push (i, e, u)
  let free := raceCheck h.reverse
  let answer (b : Bool) := if b then "SATISFIABLE" else "NOSOLUTION"
  return s!"// {repr h}\n".replace "\n" " " ++ "\n" ++ out ++ ssw ++
    s!"{answer free} consistent[X] && #dr=0\n{answer !free} consistent[X] && #dr>0\n"

def size (h : List Event) : Nat := (h.flatMap (threads 1)).foldl (· + ·.2.length) 0

def main (args : List String) : IO Unit := do
  let [out, count, seed] := args | throw <| .userError "usage: Gen.lean OUT COUNT SEED"
  let mut gen := mkStdGen seed.toNat!
  let mut seen : Std.HashSet String := {}
  let mut free := 0
  let mut accepted := 0
  IO.FS.createDirAll out
  while seen.size < count.toNat! do
    let (n, gen') := randNat gen 2 5
    let (h, gen'') := ((List.range n).mapM fun _ => randomEvent).run gen'
    gen := gen''
    let conflict := (h.filter (·.touches)).length ≥ 2 && h.any (·.isWrite)
    if !conflict || size h > 9 then continue
    let test := litmus h
    -- Half of the tests have no race, so that a model that always answers the same fails.
    let isFree := raceCheck h.reverse
    if seen.contains test || (isFree && 2 * free ≥ count.toNat!) ||
      (!isFree && 2 * (seen.size - free) ≥ count.toNat!) then continue
    IO.FS.writeFile s!"{out}/h{seen.size}.test" test
    seen := seen.insert test
    if isFree then free := free + 1
    if (run (.fresh .general) h.reverse).isSome then
      accepted := accepted + 1
  IO.println s!"{seen.size} tests, {free} without a race, {accepted} accepted by the hazard rules"
