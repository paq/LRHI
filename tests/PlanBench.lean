module

public import LRHI
public meta import LRHI.Slang

/-!
# What do submissions and buffers cost on the CPU?

`lake -d tests exe planbench <vulkan|d3d12|metal> [--software]`

Each row is about a device that has a number of buffers, all of them written by the GPU before, and about
submissions with a number of dispatches. It has the time for a whole `submit`, and the part of it that is
measured separately for command checks, dependencies and barrier planning. The difference also includes Lean bookkeeping. The last number is
for creating one more buffer and destroying it.
-/

public section

open LRHI

compute_shader accumulate from "shaders/accumulate.slang"

abbrev smallDesc : BufferDesc :=
  { size := 256, usage := Use.storageReadCS ||| Use.storageWriteCS ||| Use.copySrc ||| Use.copyDst }

variable {σ δ : Type} [Backend δ]

def median (l : List Nat) : Nat := (l.toArray.qsort (· < ·)).getD (l.length / 2) 0

/-- Microseconds with one decimal. -/
def micros (nanos : Nat) : String := s!"{nanos / 1000}.{nanos % 1000 / 100}"

def pad (width : Nat) (s : String) : String := "".pushn ' ' (width - s.length) ++ s

/-- The validation and planning subset of `submit`. -/
def planning (d : Device σ δ) (commands : List (Command σ)) : IO Nat := do
  let st ← d.state.get
  let steps ← match commands.mapM (·.check st.buffers st.textures st.pipelines) with
    | .ok steps => pure steps
    | .error e => throw (IO.userError s!"{e}")
  match checkContents st.written steps with
  | .ok _ => pure ()
  | .error e => throw (IO.userError s!"{e}")
  let (ops, cells) := planGrouped st.grouping st.cells steps
  let dependency := submissionDependency (fun
    | .buffer h => st.lastUse.getD h 0
    | .texture h .. => st.textureUse.getD h 0) steps
  return ops.length + cells.size + dependency

def row {σ : Type} (d : Device σ δ) (buffers dispatches : Nat) : IO Unit := do
  let pipeline ← d.createComputePipeline accumulate
  let zeros ← d.createBuffer { size := 256, memory := .upload, usage := Use.copySrc }
  if h : BufferDesc.InBounds _ 0 (ByteArray.mk (Array.replicate 256 0)).size then
    d.writeBuffer zeros ⟨Array.replicate 256 0⟩ (_bounds := h)
  let all ← (List.range buffers).mapM fun _ => d.createBuffer smallDesc
  d.wait (← d.submit (all.map fun b => .copyBuffer zeros b 256))
  let commands : List (Command σ) := (all.take dispatches).map fun b => .dispatch pipeline bind![values := b] 1
  let time (act : IO Unit) : IO Nat := do
    let start ← IO.monoNanosNow
    act
    return (← IO.monoNanosNow) - start
  let mut whole := []
  let mut planned := []
  let mut made := []
  for _ in [0:200] do
    d.wait (← d.submit [])
    planned := (← time (discard <| planning d commands)) :: planned
    whole := (← time (discard <| d.submit commands)) :: whole
    let b ← IO.mkRef none
    let created ← time (do b.set (some (← d.createBuffer smallDesc)))
    if let some b ← b.get then
      -- Only a buffer that was used is in all of the maps from which it has to go.
      d.wait (← d.submit [.copyBuffer zeros b 256])
      made := (created + (← time (d.destroyBuffer b))) :: made
  IO.println s!"{pad 8 (toString buffers)} {pad 11 (toString dispatches)} {pad 10 (micros (median whole))} \
    {pad 12 (micros (median planned))} {pad 10 (micros (median made))}"

def main (args : List String) : IO UInt32 := do
  let options : DeviceOptions := { allowSoftware := args.contains "--software" }
  let all (δ : Type) [Backend δ] : IO Unit := do
    IO.println " buffers  dispatches  submit µs  planning µs  buffer µs"
    for dispatches in [1, 100, 1000] do
      for buffers in [100, 1000, 10000] do
        if dispatches > buffers then continue
        withDevice δ options (row · buffers dispatches)
  match args.head? with
  | some "vulkan" => all Vulkan.Device; return 0
  | some "d3d12" => all D3D12.Device; return 0
  | some "metal" => all Metal.Device; return 0
  | _ =>
    IO.eprintln "usage: planbench <vulkan|d3d12|metal> [--software]"
    return 2
