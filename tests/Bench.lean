module

public import LRHI
public meta import LRHI.Slang

/-!
# Do fewer barrier calls save GPU time?

`lake -d tests exe barrierbench <vulkan|d3d12|metal> [--software] [--validation] [--quick]`

Runs the same commands with both values of `Grouping`, in turns, and compares the time between two
GPU timestamps around each submission. The turns alternate in order, so that a change of the GPU's
clock hits both alike. Also checks that both give the same bytes.

`--quick` is only to see that everything runs. Its times mean nothing.
-/

public section

open LRHI

compute_shader work from "shaders/work.slang"
graphics_shader pair from "shaders/pair.slang" (pairVertex, pairFragment)

/-- One million numbers. -/
abbrev dataDesc : BufferDesc :=
  { size := 4194304, usage := Use.storageReadCS ||| Use.storageWriteCS ||| Use.copySrc ||| Use.copyDst }

abbrev tailDesc : BufferDesc :=
  { size := 65536, memory := .readback, usage := Use.copyDst ||| Use.hostRead }

abbrev paramsDesc : BufferDesc := { size := 4, memory := .upload, usage := Use.uniformCS }

abbrev targetDesc (format : Format) : TextureDesc :=
  { format, width := 1024, height := 1024, renderTarget := true }

variable {σ δ : Type} [Backend δ]

/-- Everything that the workloads share. -/
structure Kit (σ : Type) where
  pipeline : ComputePipeline σ work.interface
  /-- Shaders that are cheap, and shaders that take long. -/
  light : Buffer σ paramsDesc
  heavy : Buffer σ paramsDesc
  draw : GraphicsPipeline σ pair.interface [.rgba8Unorm, .bgra8Unorm]
  first : Texture σ (targetDesc .rgba8Unorm)
  second : Texture σ (targetDesc .bgra8Unorm)
  /-- Read by all, written by none of the workloads. -/
  seed : Buffer σ dataDesc
  data : Array (Buffer σ dataDesc)
  /-- One for each result, so that the copies at the end can run side by side. -/
  tails : Array (Buffer σ tailDesc)
  tail : Buffer σ tailDesc

def Kit.at (k : Kit σ) (i : Nat) : Buffer σ dataDesc := k.data.getD i k.seed

/-- Thread groups of one dispatch. A group has 64 threads. -/
abbrev Groups := { n : Nat // DispatchSize n 1 1 }

def Kit.run (k : Kit σ) (n : Groups) (src dst : Buffer σ dataDesc) (heavy : Bool := false) : Command σ :=
  .dispatch k.pipeline
    bind![params := if heavy then k.heavy else k.light, input := src, output := dst] n.1 (groups := n.2)

/-- Copy a little of each result, so that the last timestamp waits for all of them. -/
def Kit.finish (k : Kit σ) (results : List (Buffer σ dataDesc)) : List (Command σ) :=
  let copies := results.zip k.tails.toList
  copies.map (fun (b, tail) => .copyBuffer b tail 256) ++ copies.map (fun (_, tail) => .hostRead tail)

structure Workload (σ : Type) where
  name : String
  commands : List (Command σ)
  results : List (Buffer σ dataDesc)

/-- Eight chains of dispatches that do not depend on each other, recorded one round at a time. -/
def chains (k : Kit σ) (n : Groups) : Workload σ :=
  let chain := List.range 8
  let results := chain.map (k.at <| 2 * · + 1)
  { name := s!"8 chains side by side, {n.1} groups", results
    commands := (List.range 8).flatMap (fun round => chain.map fun c =>
        k.run n (if round = 0 then k.seed else k.at (2 * c + (round + 1) % 2)) (k.at (2 * c + round % 2)))
      ++ k.finish results }

/-- The same dispatches, one chain after the other. -/
def chainsInTurn (k : Kit σ) (n : Groups) : Workload σ :=
  let results := (List.range 8).map (k.at <| 2 * · + 1)
  { name := s!"8 chains in turn, {n.1} groups", results
    commands := (List.range 8).flatMap (fun c => (List.range 8).map fun round =>
        k.run n (if round = 0 then k.seed else k.at (2 * c + (round + 1) % 2)) (k.at (2 * c + round % 2)))
      ++ k.finish results }

/-- One chain of 64. Every dispatch needs the one before it, so there is nothing to gather. -/
def oneChain (k : Kit σ) (n : Groups) : Workload σ :=
  { name := s!"1 chain, {n.1} groups (control)", results := [k.at 1]
    commands := (List.range 64).map (fun round =>
        k.run n (if round = 0 then k.seed else k.at ((round + 1) % 2)) (k.at (round % 2)))
      ++ k.finish [k.at 1] }

/-- Something like a frame: simulation, a pass with two targets, and post-processing. Shaders cannot
read textures yet, so the targets are copied to buffers. -/
def frameLike (k : Kit σ) (n : Groups) : Workload σ :=
  let b := k.at
  let results := [b 3, b 5, b 12, b 13]
  { name := s!"frame of 16 steps, {n.1} groups", results
    commands :=
      [.copyBuffer k.seed (b 0) 65536, .copyBuffer k.seed (b 1) 65536,
       k.run n k.seed (b 2), k.run n (b 2) (b 3),
       k.run n k.seed (b 4), k.run n (b 4) (b 5),
       .render 1024 1024 colors![.mk k.first .discard, .mk k.second .discard]
         [.draw k.draw bind![] 3],
       .copyTextureToBuffer k.first (b 6), .copyTextureToBuffer k.second (b 7),
       k.run n (b 6) (b 8), k.run n (b 7) (b 9),
       k.run n (b 8) (b 10), k.run n (b 9) (b 11),
       k.run n (b 10) (b 12), k.run n (b 11) (b 13),
       .copyBuffer (b 12) (b 0) 65536 (dstOffset := 65536)]
      ++ k.finish results }

/-- The case against gathering. A long dispatch runs next to copies that do not need it. Gathered,
the barrier after the dispatch moves up to the one between the copies, and the second copy waits. -/
def beside (k : Kit σ) (n : Groups) : Workload σ :=
  { name := s!"long dispatch beside copies, {n.1} groups", results := [k.at 1, k.at 3]
    commands :=
      [k.run n k.seed (k.at 0) (heavy := true),
       .copyBuffer k.seed (k.at 2) 4194304,
       .copyBuffer (k.at 2) (k.at 3) 4194304,
       k.run n (k.at 0) (k.at 1)]
      ++ k.finish [k.at 1, k.at 3] }

/-! ## Measuring -/

/-- The value below which a part `num / 100` of the sorted array lies. -/
def percentile (sorted : Array Float) (num : Nat) : Float :=
  sorted.getD (min (sorted.size - 1) (sorted.size * num / 100)) 0

structure Sample where
  gpu : Float
  /-- Checking, planning and recording on the CPU. -/
  cpu : Float

def sample (d : Device σ δ) (g : Grouping) (commands : List (Command σ)) : IO Sample := do
  d.setGrouping g
  let start ← IO.monoNanosNow
  let point ← d.submit commands
  let cpu := (← IO.monoNanosNow) - start
  return { gpu := (← d.gpuTime point).toFloat / 1000, cpu := cpu.toFloat / 1000 }

/-- The start of every result, after a run with this grouping. -/
def outcome (d : Device σ δ) (k : Kit σ) (g : Grouping) (w : Workload σ) : IO (List ByteArray) := do
  d.setGrouping g
  -- Leave nothing of the run before in the results.
  discard <| d.submit (w.results.map (.copyBuffer k.seed · 4194304))
  discard <| d.submit w.commands
  w.results.mapM fun b => do
    d.wait (← d.submit [.copyBuffer b k.tail 65536, .hostRead k.tail])
    d.readBuffer k.tail

def fixed (x : Float) : String :=
  let n := (x * 100).round.toUInt64.toNat
  let cents := n % 100
  s!"{n / 100}.{if cents < 10 then "0" else ""}{cents}"

/-- Prints one row. `budget` is in milliseconds. -/
def compare (d : Device σ δ) (k : Kit σ) (budget : Nat) (w : Workload σ) : IO Unit := do
  if (← outcome d k .perStep w) != (← outcome d k .gathered w) then
    throw (IO.userError s!"FAILED: `{w.name}` gives other results when gathered")
  discard <| d.submit w.commands
  let (gatheredCalls, barriers) ← d.lastBarriers
  d.setGrouping .perStep
  discard <| d.submit w.commands
  let (calls, _) ← d.lastBarriers
  -- Let the clock of the GPU rise.
  let start ← IO.monoMsNow
  while (← IO.monoMsNow) - start < budget / 5 do discard <| sample d .perStep w.commands
  let start ← IO.monoMsNow
  let mut a : Array Sample := #[]
  let mut b : Array Sample := #[]
  while (← IO.monoMsNow) - start < budget || a.size < 10 do
    if a.size % 2 == 0 then
      a := a.push (← sample d .perStep w.commands)
      b := b.push (← sample d .gathered w.commands)
    else
      b := b.push (← sample d .gathered w.commands)
      a := a.push (← sample d .perStep w.commands)
  let sorted (xs : Array Float) := xs.qsort (· < ·)
  let gpuA := sorted (a.map (·.gpu))
  let gpuB := sorted (b.map (·.gpu))
  let ratio := sorted ((a.zip b).map fun (x, y) => y.gpu / x.gpu)
  let median (xs : Array Sample) (f : Sample → Float) := fixed (percentile (sorted (xs.map f)) 50)
  IO.println <| "\t".intercalate [w.name, toString barriers, toString calls, toString gatheredCalls,
    toString a.size, fixed (percentile gpuA 50), fixed (percentile gpuB 50),
    fixed (percentile ratio 50), fixed (percentile ratio 25), fixed (percentile ratio 75),
    median a (·.cpu), median b (·.cpu)]
  (← IO.getStdout).flush

def bench (δ : Type) [Backend δ] (options : DeviceOptions) (quick : Bool) : IO Unit :=
  withDevice δ { options with timing := true } fun d => do
    IO.println s!"adapter: {← d.adapterName}"
    let params (rounds : UInt8) : IO (Buffer _ paramsDesc) := do
      let b ← d.createBuffer paramsDesc
      d.writeBuffer b ⟨#[rounds, 0, 0, 0]⟩ (_bounds := ⟨by simp [ByteArray.size]⟩)
      return b
    let seed ← d.createBuffer dataDesc
    let upload ← d.createBuffer { size := 4194304, memory := .upload, usage := Use.copySrc }
    let bytes : ByteArray := ⟨(Array.range 4194304).map fun i => (i * 167 + i / 251).toUInt8⟩
    if h : BufferDesc.InBounds _ 0 bytes.size then d.writeBuffer upload bytes (_bounds := h)
    d.wait (← d.submit [.copyBuffer upload seed 4194304])
    let k : Kit _ :=
      { pipeline := ← d.createComputePipeline work, light := ← params 16, heavy := ← params 255
        draw := ← d.createGraphicsPipeline pair [.rgba8Unorm, .bgra8Unorm]
        first := ← d.createTexture (targetDesc .rgba8Unorm)
        second := ← d.createTexture (targetDesc .bgra8Unorm)
        seed, data := ← (Array.range 16).mapM fun _ => d.createBuffer dataDesc
        tails := ← (Array.range 8).mapM fun _ => d.createBuffer tailDesc
        tail := ← d.createBuffer tailDesc }
    IO.println <| "\t".intercalate ["workload", "barriers", "calls", "calls gathered", "pairs", "GPU us",
      "GPU us gathered", "ratio", "ratio p25", "ratio p75", "CPU us", "CPU us gathered"]
    let sizes : List Groups := if quick then [⟨16, by decide⟩] else
      [⟨16, by decide⟩, ⟨256, by decide⟩, ⟨2048, by decide⟩, ⟨16384, by decide⟩]
    for workload in [chains, chainsInTurn, oneChain, frameLike, beside] do
      for n in sizes do
        compare d k (if quick then 50 else 2000) (workload k n)
    if options.validation then
      IO.println (← d.validationReport).summary

def main (args : List String) : IO UInt32 := do
  let options : DeviceOptions :=
    { validation := args.contains "--validation", allowSoftware := args.contains "--software" }
  let quick := args.contains "--quick"
  match args.head? with
  | some "vulkan" => bench Vulkan.Device options quick; return 0
  | some "metal" => bench Metal.Device options quick; return 0
  | some "d3d12" => bench D3D12.Device options quick; return 0
  | _ =>
    IO.eprintln "usage: barrierbench <vulkan|d3d12|metal> [--software] [--validation] [--quick]"
    return 2
