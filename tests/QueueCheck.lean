module

public import Faults
public meta import LRHI.Slang

public section

open LRHI

compute_shader readDepth from "shaders/compareDepth.slang"

graphics_shader compareFragment from "shaders/compareFragment.slang" (shadowVertex, shadowFragment)

#guard compareFragment.interface.bindings.map (·.kind) == [.sampledDepth, .comparisonSampler]
#guard readDepth.interface.bindings.map (·.kind) ==
  [.sampledDepth, .comparisonSampler, .sampler, .writeStorage]
#guard !(SamplerDesc.mk .nearest .linear .linear .clamp .clamp 4 none).valid

/-- Compare on compute, then copy and reclaim while other queues are active. -/
def checkQueues (δ : Type) [Backend δ] : IO Unit := do
  let faults ← withDevice (Faulty δ) { validation := true, suballocate := true } fun d => do
    let faults := d.native.faults
    let depth ← d.createTexture { width := 64, height := 64, format := .d32Float }
    let target ← d.createTexture { width := 1, height := 1, renderTarget := true }
    let pixel ← d.createBuffer { size := 256, memory := .readback, usage := Use.copyDst ||| Use.hostRead }
    let reader ← d.createGraphicsPipeline compareFragment [.rgba8Unorm]
    let out ← d.createBuffer { size := 48, usage := Use.storageWriteCS ||| Use.copySrc }
    let dst ← d.createBuffer { size := 48, usage := Use.copyDst ||| Use.hostRead, memory := .readback }
    let pipeline ← d.createComputePipeline readDepth
    let compute := Command.dispatch (queue := .compute) pipeline
      (.image depth (.sampler { compare := some .less }
        (.sampler { addressU := .mirror } bind![output := out]))) 1
    let first ← d.submit [.renderDepth 64 64 (.mk depth (.clear 0.5)) []]
    -- A refused command buffer must leave the previous submission visible.
    for call in [Call.completed, .begin, .dispatch, .submit] do
      faults.modify fun f => { f with failNext := some call }
      try
        discard <| d.submitOn .compute [compute]
        throw (IO.userError "injected failure was ignored")
      catch e =>
        unless e.toString.contains Faulty.injected do throw e
      unless (← d.state.get).submitted == first && (← faults.get).submitted == first.toUInt64 &&
          (← d.lastBufferUse out) == 0 do
        throw (IO.userError "failed recording published a resource use")
    discard <| d.submitOn .compute [compute]
    d.destroyComputePipeline pipeline
    let last ← d.submitOn .copy [.copyBuffer out dst 48, .hostRead dst]
    d.destroyTexture depth
    d.destroyBuffer out
    d.wait last
    let pixels ← d.readBuffer dst
    let expected : ByteArray := ⟨#[0, 0, 0, 63, 0, 0, 0, 63, 0, 0, 0, 63, 0, 0, 0, 63,
      0, 0, 128, 63, 0, 0, 128, 63, 0, 0, 128, 63, 0, 0, 128, 63,
      0, 0, 128, 63, 0, 0, 0, 63, 0, 0, 0, 0, 0, 0, 0, 0]⟩
    unless pixels == expected do throw (IO.userError s!"unexpected depth results {pixels.data}")
    let z ← d.createTexture { width := 1, height := 1, format := .d32Float }
    d.wait (← d.submit [.renderDepth 1 1 (.mk z (.clear 0.5)) [],
      .render 1 1 colors![.mk target (.clear 0 0 0 1)]
        [.draw reader (.image z (.sampler { compare := some .less } .nil)) 3],
      .copyTextureToBuffer target pixel, .hostRead pixel])
    unless (← d.readBuffer pixel 0 4).data == #[255,0,0,255] do
      throw (IO.userError "fragment comparison failed")
    for e in ← d.diagnostics .error do IO.eprintln e
    let report ← d.validationReport
    unless report.completionFailures == 0 do throw (IO.userError report.summary)
    if Backend.target δ == .metal then
      unless report.collection == .unsupported do throw (IO.userError report.summary)
      IO.println "Metal API validation requires inspecting the process log"
    else
      unless report.errorCount? == some 0 do throw (IO.userError report.summary)
    return faults
  let f ← faults.get
  unless f.clean && f.failed == [.submit, .dispatch, .begin, .completed] do
    throw (IO.userError s!"unexpected calls {repr f.failed}, leaks {repr f.live}, errors {f.errors}")
  let escaped ← withDevice δ { timing := true } fun d => do
    if Backend.target δ != .metal then
      try
        discard <| d.gpuTime 0
        throw (IO.userError "point zero had timing data")
      catch e =>
        unless e.toString.contains "not known" do throw e
    return d.completedValue
  try
    discard escaped
    throw (IO.userError "escaped action used a closed device")
  catch e =>
    unless e.toString.contains "device closed" do throw e
  -- Failed placement must use the same one-spare-per-pool policy as destruction.
  let placement ← withDevice (Faulty δ) { suballocate := true } fun d => do
    for size in [4194304, 8388608, 16777216] do
      let desc : BufferDesc := { size, usage := Use.copyDst }
      if h : desc.Valid then
        d.native.faults.modify fun f => { f with failNext := some .createBuffer }
        try
          discard <| d.createBuffer desc h
          throw (IO.userError "placement failure was ignored")
        catch e =>
          unless e.toString.contains Faulty.injected do throw e
        let heaps := (← d.state.get).arena.heaps
        unless (heaps.map (·.key)).Nodup do throw (IO.userError "duplicate spare heaps")
      else throw (IO.userError "invalid placement fixture")
    return d.native.faults
  unless (← placement.get).clean do throw (IO.userError "failed placement leaked resources")
  let closing ← IO.mkRef (none : Option (IO.Ref Faults))
  try
    withDevice (Faulty δ) {} fun d => do
      discard <| d.createBuffer { size := 64, usage := Use.copyDst }
      discard <| d.submit []
      closing.set (some d.native.faults)
      d.native.faults.modify fun f => { f with failAt := some f.calls }
    throw (IO.userError "close swallowed a failed wait")
  catch e =>
    unless e.toString.contains Faulty.injected do throw e
  let some ref ← closing.get | throw (IO.userError "missing close trace")
  let trace ← ref.get
  unless trace.clean && trace.failed == [.wait] do throw (IO.userError "failed wait leaked resources")
  IO.println "ok: graphics → compute → copy, failed recording, depth comparison and retirement"

def checkPresent (δ : Type) [Backend δ] : IO Unit := do
  withDevice (Faulty δ) { validation := true, requirePresentation := true } fun d => do
    withWindow "LRHI present recovery" 320 240 fun w =>
      d.withSwapchain w .bgra8Unorm fun s => do
        let draw := fun f : Frame _ .bgra8Unorm =>
          (pure [.render f.width f.height colors![f.target (.clear 0 0 0 1)] []] : IO (List (Command _)))
        let faults := d.native.faults
        faults.modify fun f => { f with failNext := some .present }
        try
          discard <| d.frame s draw
          throw (IO.userError "present did not fail")
        catch e =>
          unless e.toString.contains Faulty.injected do throw e
        let some point ← d.frame s draw | throw (IO.userError "missing recovery frame")
        d.wait point
        unless ((← faults.get).log.count .configureSwapchain) == 2 do
          throw (IO.userError "failed presentation reused old images")
    unless (← d.validationErrors) == 0 do throw (IO.userError "present recovery validation errors")
    IO.println "ok: reconfigured after present failed"

def main (args : List String) : IO Unit :=
  match args with
  | ["vulkan", "--window"] => checkPresent Vulkan.Device
  | ["d3d12", "--window"] => checkPresent D3D12.Device
  | ["vulkan"] => checkQueues Vulkan.Device
  | ["d3d12"] => checkQueues D3D12.Device
  | ["metal"] => checkQueues Metal.Device
  | _ => throw (IO.userError "usage: queuecheck <vulkan|d3d12|metal> or queuecheck <vulkan|d3d12> --window")
