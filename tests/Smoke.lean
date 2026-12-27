module

public import LRHI
public import LRHI.StreamOutput
public import LRHI.Feedback
public import LRHI.Mipmaps
public import LRHI.Predication
public meta import LRHI.Slang

/-!
# Smoke test

`lake -d tests exe smoke <vulkan|d3d12|metal> [--software] [--warp] [--validation] [--window] [--per-step] [--stages]`

Copies data, runs compute shaders and draws triangles on a real device, checks the results, and checks that
misuse is refused. With `--window`, also draws to a window and resizes it. With
`--per-step`, the device issues its barriers right before each step.
-/

public section

open LRHI

graphics_shader meshShader from "shaders/vertexInputs.slang" (meshVertex, meshFragment)
graphics_shader meshPull from "shaders/vertexPull.slang" (meshVertex, meshFragment)
graphics_shader multiSet from "shaders/sets.slang" (setVertex, setFragment)
graphics_shader hlslSet from "shaders/setsRegisters.slang" (setVertex, setFragment)
graphics_shader flatSet from "shaders/setsReference.slang" (setVertex, setFragment)
compute_shader setsCompute from "shaders/setsCompute.slang"
graphics_shader offsetShader from "shaders/offsets.slang" (offsetVertex, offsetFragment)
graphics_shader streamShader from "shaders/streams.slang" (streamVertex, streamFragment)
compute_shader captureStream from "shaders/streamCapture.slang"
graphics_shader replayShader from "shaders/streamReplay.slang" (replay, pixel)
compute_shader sampleFeedback from "shaders/feedback.slang"
compute_shader viewRanges from "shaders/viewRanges.slang"
compute_shader scale from "shaders/scale.slang"
compute_shader writeImage from "shaders/writeImage.slang"
graphics_shader viewPair from "shaders/colorViews.slang" (viewVertex, viewFragment)
graphics_shader filtered from "shaders/filtered.slang" (filterVertex, filterFragment)
graphics_shader packedTables from "shaders/packed.slang" (packedVertex, packedFragment)
graphics_shader imageArray from "shaders/imageArray.slang" (arrayVertex, arrayFragment)
graphics_shader faceShader from "shaders/faces.slang" (faceVertex, faceFragment)
graphics_shader depthOnly from "shaders/depthOnly.slang" (depthVertex, depthFragment)
graphics_shader shadowRead from "shaders/shadow.slang" (shadowVertex, shadowFragment)
graphics_shader readImage from "shaders/readImage.slang" (imageVertex, imageFragment)
graphics_shader specColor from "shaders/specializedColor.slang" (specVertex, specFragment)
  with_constants [3 : float32 := 0x3f800000, 4 : boolean := 0, 5 : int32 := 0xffffffff]
compute_shader spec17 from "shaders/specialized.slang" (specialized) with_constants [7 : uint32 := 17]
compute_shader spec31 from "shaders/specialized.slang" (specialized) with_constants [7 : uint32 := 31]
compute_shader pushCompute from "shaders/pushCompute.slang"
graphics_shader rateShader from "shaders/rate.slang" (rateVertex, rateFragment)
graphics_shader quad from "shaders/pushGraphics.slang" (quadVertex, pushFragment)
graphics_shader pushGraphics from "shaders/pushGraphics.slang" (pushVertex, pushFragment)
compute_shader makeArgs from "shaders/makeArgs.slang"
compute_shader accumulate from "shaders/accumulate.slang"
graphics_shader triangle from "../examples/shaders/triangle.slang" (triangleVertex, triangleFragment)
graphics_shader points from "shaders/primitives.slang" (pointVertex, primitiveFragment)
graphics_shader primitives from "shaders/primitives.slang" (primitiveVertex, primitiveFragment)
graphics_shader pair from "shaders/pair.slang" (pairVertex, pairFragment)

def check (what : String) (ok : Bool) : IO Unit := do
  if !ok then throw (IO.userError s!"FAILED: {what}")
  IO.println s!"ok: {what}"

/-- `act` must fail with a message that contains `text`. -/
def refuses (what text : String) (act : IO Unit) : IO Unit := do
  let message ← try act; pure "it was accepted" catch e => pure e.toString
  check s!"{what} ({message})" (message.contains text)

def pattern (size seed : Nat) : ByteArray :=
  ⟨(Array.range size).map fun i => (i * 31 + seed * 17 + i / 256).toUInt8⟩

def upload (size : Nat) : BufferDesc := { size, memory := .upload, usage := Use.copySrc }
def readback (size : Nat) : BufferDesc :=
  { size, memory := .readback, usage := Use.copyDst ||| Use.hostRead }

variable {σ δ : Type} [Backend δ]

def mappedRanges (d : Device σ δ) : IO Unit := do
  let src ← d.createBuffer (upload 256)
  let dst ← d.createBuffer (readback 256)
  let data := pattern 256 8
  let expired ← d.withMappedRange src 0 256 fun r => do
    r.write data
    refuses "mapped write bounds" "outside mapped range" do r.write data 1
    pure (r.write data)
  refuses "escaped mapped write" "mapping has expired" expired
  d.withMappedRange src 3 9 fun r => r.write (pattern 5 7) 2
  d.wait (← d.submit [.copyBuffer src dst 256, .hostRead dst])
  d.withMappedRange dst 3 9 fun r => do
    check "mapped range offset" ((← r.read 2 5) == pattern 5 7)
    check "mapped neighbors" ((← r.read 7) == data.extract 10 12)
    refuses "mapped read bounds" "outside mapped range" do discard <| r.read 8 2

def bufferRoundTrip (d : Device σ δ) : IO Unit := do
  let src ← d.createBuffer (upload 1024)
  let mid ← d.createBuffer { size := 1024, usage := Use.copySrc ||| Use.copyDst }
  let dst ← d.createBuffer (readback 1024)
  let data := pattern 1024 1
  -- The length of `data` is known only at run time, so its bound is tested here.
  if h : (upload 1024).InBounds 0 data.size then d.writeBuffer src data (_bounds := h)
  check "host writes leave the buffer's GPU point at zero" ((← d.lastBufferUse src) == 0)
  let point ← d.submit
    [.copyBuffer src mid 1024,
     -- Swap the two halves, so that two copies write one buffer.
     .copyBuffer mid dst 512 (srcOffset := 512),
     .copyBuffer mid dst 512 (dstOffset := 512),
     .hostRead dst]
  check "buffer endpoints track their GPU point" ((← d.lastBufferUse src) == point &&
    (← d.lastBufferUse mid) == point && (← d.lastBufferUse dst) == point)
  check "future point" ((← d.queryTimelinePoint (point + 1)) == .notSubmitted)
  -- Fast devices may already have completed the copy before the first poll.
  check "submitted point" ((← d.queryTimelinePoint point) != .notSubmitted)
  d.wait point
  check "completed point" ((← d.queryTimelinePoint point) == .complete)
  check "timeline after wait" ((← d.completedValue) == point)
  let got ← d.readBuffer dst
  check "buffer round trip" (got == data.extract 512 1024 ++ data.extract 0 512)
  let next ← d.submit [.fillBuffer mid 42]
  check "an unrelated submission leaves the upload reusable"
    ((← d.lastBufferUse src) == point && (← d.lastBufferUse mid) == next)
  d.wait (← d.lastBufferUse mid)
  d.destroyBuffer mid
  refuses "last use of a destroyed buffer" "stale handle" do discard <| d.lastBufferUse mid

def textureRoundTrip (d : Device σ δ) : IO Unit := do
  let desc : TextureDesc := { width := 64, height := 32, mips := 2, layers := 2 }
  let texture ← d.createTexture desc
  -- 64 texels make a row of 256 bytes. The 32 texels of mip 1 are padded to 256.
  let src ← d.createBuffer (upload 16384)
  let dst ← d.createBuffer (readback 16384)
  let data := pattern 16384 2
  if h : (upload 16384).InBounds 0 data.size then d.writeBuffer src data (_bounds := h)
  discard <| d.submitOn .copy
    [.copyBufferToTexture src texture,
     .copyBufferToTexture src texture (offset := 8192) (mip := 1) (layer := 1)]
  let point ← d.submitOn .compute
    [.copyTextureToBuffer texture dst,
     .copyTextureToBuffer texture dst (offset := 8192) (mip := 1) (layer := 1),
     .hostRead dst]
  d.wait point
  let got ← d.readBuffer dst 0 12288
  check "texture round trip, mip 0" (got.extract 0 8192 == data.extract 0 8192)
  let row (b : ByteArray) (y : Nat) := b.extract (8192 + 256 * y) (8192 + 256 * y + 128)
  check "texture round trip, mip 1 of layer 1"
    ((List.range 16).all fun y => row got y == row data y)

/-- More submissions than there are command buffers, each with buffers that die at once. -/
def destroyInFlight (d : Device σ δ) : IO Unit := do
  let dst ← d.createBuffer (readback 256)
  for i in [0:16] do
    let src ← d.createBuffer (upload 256)
    let data := pattern 256 i
    if h : (upload 256).InBounds 0 data.size then d.writeBuffer src data (_bounds := h)
    let point ← d.submit [.copyBuffer src dst 256, .hostRead dst]
    d.destroyBuffer src
    if i == 15 then
      d.wait point
      check "buffers destroyed in flight" ((← d.readBuffer dst) == data)
      check "nothing left to release" ((← d.state.get).retired.pending.isEmpty)

/-- Little-endian, as every GPU has it. -/
def words (ws : List UInt32) : ByteArray :=
  ⟨(ws.flatMap fun w => (List.range 4).map fun i => (w >>> (8 * i).toUInt32).toUInt8).toArray⟩

def fills (d : Device σ δ) : IO Unit := do
  let dst ← d.createBuffer (readback 256)
  refuses "partial fill cannot initialize a buffer" "unwritten" do
    discard <| d.submit [.fillBuffer dst 0 (offset := 4), .hostRead dst]
  d.wait (← d.submit [.fillBuffer dst 0x11223344,
    .fillBuffer dst 0x55667788 (offset := 4) (size := 8), .hostRead dst])
  check "fill preserves neighbors" ((← d.readBuffer dst 0 16) ==
    words [0x11223344, 0x55667788, 0x55667788, 0x11223344])
  let t ← d.createTexture { width := 8, height := 2, mips := 2, layers := 2 }
  d.wait (← d.submit [.clearTexture t 0xabcdef01 1 1,
    .copyTextureToBuffer t dst (mip := 1) (layer := 1), .hostRead dst])
  check "clear selected subresource" ((← d.readBuffer dst 0 16) == words (List.replicate 4 0xabcdef01))
  refuses "clear leaves other layers unwritten" "unwritten" do
    discard <| d.submit [.copyTextureToBuffer t dst (mip := 1)]

def storage (size : Nat) : BufferDesc :=
  { size, usage := Use.storageReadCS ||| Use.storageWriteCS ||| Use.copySrc ||| Use.copyDst }

/-- Two dispatches in a chain: `(i * 3 + 7) * 3 + 7`. The second reads what the first wrote. -/
def compute (d : Device σ δ) : IO Unit := do
  let pipeline ← d.createComputePipeline scale
  let params ← d.createBuffer { size := 8, memory := .upload, usage := Use.uniformCS }
  let src ← d.createBuffer { size := 1024, memory := .upload, usage := Use.storageReadCS }
  let mid ← d.createBuffer (storage 1024)
  let out ← d.createBuffer (storage 1024)
  let dst ← d.createBuffer (readback 1024)
  let numbers := (List.range 256).map (·.toUInt32)
  let factor := words [3, 7]
  if h : BufferDesc.InBounds _ 0 factor.size then d.writeBuffer params factor (_bounds := h)
  let input := words numbers
  if h : BufferDesc.InBounds _ 0 input.size then d.writeBuffer src input (_bounds := h)
  let point ← d.submit
    [.dispatch pipeline bind![params := params, input := src, output := mid] 4,
     .dispatch pipeline bind![params := params, input := mid, output := out] 4,
     .copyBuffer out dst 1024,
     .hostRead dst]
  d.wait point
  check "chained dispatches on graphics" ((← d.readBuffer dst) == words (numbers.map fun i => (i * 3 + 7) * 3 + 7))
  let other := words [5, 11]
  if h : BufferDesc.InBounds _ 0 other.size then d.writeBuffer params other (_bounds := h)
  let first ← d.submitOn .compute [.dispatch pipeline bind![params := params, input := src, output := mid] 4]
  let second ← d.submit [.dispatch pipeline bind![params := params, input := mid, output := out] 4]
  let point ← d.submitOn .copy [.copyBuffer out dst 1024, .hostRead dst]
  check "queue serials and last use" (first < second && second < point && (← d.lastBufferUse out) == point)
  -- The pipeline must outlive the submission.
  d.destroyComputePipeline pipeline
  d.wait point
  check "chained dispatches"
    ((← d.readBuffer dst) == words (numbers.map fun i => (i * 5 + 11) * 5 + 11))
  refuses "use of a destroyed pipeline" "stale handle" do
    discard <| d.submit
      [.dispatch pipeline bind![params := params, input := src, output := mid] 4]

/-- Dispatches that read and write one buffer must run one after the other. -/
def accumulation (d : Device σ δ) : IO Unit := do
  let pipeline ← d.createComputePipeline accumulate
  let zeros ← d.createBuffer (upload 256)
  let zero := words (List.replicate 64 0)
  if h : (upload 256).InBounds 0 zero.size then d.writeBuffer zeros zero (_bounds := h)
  let values ← d.createBuffer (storage 256)
  let dst ← d.createBuffer (readback 256)
  d.wait (← d.submit ([.copyBuffer zeros values 256] ++
    List.replicate 100 (.dispatch pipeline bind![values := values] 1) ++
    [.copyBuffer values dst 256, .hostRead dst]))
  check "100 dispatches on one buffer"
    ((← d.readBuffer dst) == words (List.replicate 64 100))

/-- A shader writes a buffer, a copy reads it, and another copy writes over it. The last barrier waits
for a write and a read in different stages. -/
def overwriteAfterRead (d : Device σ δ) : IO Unit := do
  let pipeline ← d.createComputePipeline accumulate
  let src ← d.createBuffer (upload 256)
  let numbers := words ((List.range 64).map (·.toUInt32))
  if h : (upload 256).InBounds 0 numbers.size then d.writeBuffer src numbers (_bounds := h)
  let values ← d.createBuffer (storage 256)
  let first ← d.createBuffer (readback 256)
  let second ← d.createBuffer (readback 256)
  d.wait (← d.submit
    [.copyBuffer src values 256,
     .dispatch pipeline bind![values := values] 1,
     .copyBuffer values first 256,
     .copyBuffer src values 256,
     .copyBuffer values second 256,
     .hostRead first, .hostRead second])
  check "a buffer written by a shader, read, and written by a copy"
    ((← d.readBuffer first) == words ((List.range 64).map (·.toUInt32 + 1)) &&
      (← d.readBuffer second) == numbers)

def floats (fs : List Float32) : ByteArray := words (fs.map (·.toBits))

/-- One texel of a tightly packed 64x64 image with four bytes for each texel. -/
def texel (image : ByteArray) (x y : Nat) : List UInt8 :=
  (image.extract (256 * y + 4 * x) (256 * y + 4 * x + 4)).toList

def triangleTarget : TextureDesc := { width := 64, height := 64, renderTarget := true }

/-- A triangle over the lower left half. Blue is at the bottom left, green at the bottom right
and red at the top left, so that a flip in x or y shows. -/
def drawTriangle (d : Device σ δ) : IO Unit := do
  let pipeline ← d.createGraphicsPipeline triangle [.rgba8Unorm]
  let vertices ← d.createBuffer { size := 96, memory := .upload, usage := Use.storageReadGraphics }
  let params ← d.createBuffer { size := 16, memory := .upload, usage := Use.uniformGraphics }
  let data := floats
    [-1, -1, 0, 1,   0, 0, 1, 1,
      1, -1, 0, 1,   0, 1, 0, 1,
     -1,  1, 0, 1,   1, 0, 0, 1]
  if h : BufferDesc.InBounds _ 0 data.size then d.writeBuffer vertices data (_bounds := h)
  let tint := floats [1, 1, 0.5, 1]
  if h : BufferDesc.InBounds _ 0 tint.size then d.writeBuffer params tint (_bounds := h)
  let target ← d.createTexture triangleTarget
  let dst ← d.createBuffer (readback 16384)
  d.wait (← d.submit
    [.render 64 64 colors![.mk target (.clear 1 1 1 1)]
      [.draw pipeline bind![vertices := vertices, params := params] 3],
     .copyTextureToBuffer target dst,
     .hostRead dst])
  let image ← d.readBuffer dst
  let near (x y : Nat) (color : List Nat) :=
    ((texel image x y).zip color).all fun (a, b) => a.toNat ≤ b + 12 && b ≤ a.toNat + 12
  check "triangle, bottom left" (near 0 63 [0, 0, 128, 255])
  check "triangle, bottom right" (near 62 63 [0, 255, 0, 255])
  check "triangle, top left" (near 0 1 [255, 0, 0, 255])
  check "triangle, middle" (near 31 33 [128, 128, 0, 255])
  check "triangle, outside" (texel image 40 20 == [255, 255, 255, 255])
  let left : Viewport := {
    rect := { width := 32, height := 64 },
    scissor := some { width := 16, height := 64 } }
  let right : Viewport := { rect := { x := 32, width := 32, height := 64 } }
  refuses "scissor bounds" "outside the render area" do
    discard <| d.submit [.render 64 64 colors![.mk target .load]
      [.draw pipeline bind![vertices := vertices, params := params] 3
        (views := [{ left with scissor := some { width := 65, height := 64 } }])]]
  refuses "viewport depth bounds" "depth range" do
    discard <| d.submit [.render 64 64 colors![.mk target .load]
      [.draw pipeline bind![vertices := vertices, params := params] 3
        (views := [{ left with maxDepth := 2 }])]]
  d.wait (← d.submit [
    .render 64 64 colors![.mk target (.clear 1 1 1 1)]
      [.draw pipeline bind![vertices := vertices, params := params] 3 (views := [left]),
       .draw pipeline bind![vertices := vertices, params := params] 3 (views := [right])],
    .copyTextureToBuffer target dst, .hostRead dst])
  let image ← d.readBuffer dst
  check "left viewport" ((texel image 0 3)[0]! > 220 && (texel image 0 3)[1]! < 20)
  check "scissor preserves clear" (texel image 20 60 == [255, 255, 255, 255])
  check "right viewport" ((texel image 60 63)[1]! > 200 && (texel image 60 63)[0]! < 20)
  -- A second pass keeps the first one's image, and loads it after the copy.
  d.destroyGraphicsPipeline pipeline
  d.wait (← d.submit
    [.render 64 64 colors![.mk target .load] [],
     .copyTextureToBuffer target dst,
     .hostRead dst])
  check "a pass that loads its target" ((← d.readBuffer dst) == image)
  refuses "use of a destroyed graphics pipeline" "stale handle" do
    discard <| d.submit
      [.render 64 64 colors![.mk target .load]
        [.draw pipeline bind![vertices := vertices, params := params] 3]]

def multisampling (d : Device σ δ) : IO Unit := do
  let target ← d.createTexture { triangleTarget with samples := 4 }
  let resolved ← d.createTexture triangleTarget
  let pipeline ← d.createGraphicsPipeline primitives [.rgba8Unorm] (samples := 4)
  let dst ← d.createBuffer (readback 16384)
  refuses "unwritten resolve" "unwritten" do
    discard <| d.submit [.resolveTexture target resolved]
  refuses "sample count mismatch" "sample counts differ" do
    discard <| d.submit [.render 64 64 colors![.mk resolved (.clear 0 0 0 1)] [.draw pipeline bind![] 3]]
  d.wait (← d.submit [
    .render 64 64 colors![.mk target (.clear 0 0 0 1)] [.draw pipeline bind![] 3],
    .resolveTexture target resolved, .copyTextureToBuffer resolved dst, .hostRead dst])
  let pixels ← d.readBuffer dst
  check "MSAA interior and background" (texel pixels 24 40 == [255, 0, 0, 255] &&
    texel pixels 0 0 == [0, 0, 0, 255])
  check "MSAA diagonal coverage" ((List.range 32).any fun x =>
    let r := (texel pixels (16 + x) (16 + x))[0]!
    0 < r && r < 255)

  check "D32Float 4x supported" ((← d.formatProperties .d32Float).renderSamples.contains 4)
  let z ← d.createTexture { width := 64, height := 64, format := .d32Float, samples := 4 }
  let single ← d.createTexture { width := 64, height := 64, format := .d32Float }
  let front ← d.createGraphicsPipeline primitives [.rgba8Unorm] (samples := 4) (depth := some {})
  let back ← d.createGraphicsPipeline pushGraphics [.rgba8Unorm] (samples := 4) (depth := some {})
  -- Draw the full green triangle last. Only uncovered samples may pass its depth test.
  let pass := fun (depth : DepthTarget σ 64 64) =>
    Command.render 64 64 colors![.mk target (.clear 0 0 0 1)]
      [.draw front bind![] 3,
       .draw back (.push [0, 0x3f800000, 0, 0x3f800000] .nil) 3
         (views := [{ rect := { width := 64, height := 64 }, minDepth := 0.5 }])]
      (depth := some depth)
  refuses "single-sample depth with 4x color" "depth sample count differs" do
    discard <| d.submit [pass (.mk single (.clear 1))]
  d.wait (← d.submit [pass (.mk z (.clear 1)), .resolveTexture target resolved,
    .copyTextureToBuffer resolved dst, .hostRead dst])
  let image ← d.readBuffer dst
  check "4x depth keeps the nearer triangle" (texel image 24 40 == [255, 0, 0, 255] &&
    texel image 0 0 == [0, 255, 0, 255])
  check "4x depth blends only edge samples" ((List.range 32).any fun x =>
    let color := texel image (16 + x) (16 + x)
    let sum := color[0]!.toNat + color[1]!.toNat
    color[0]! > 0 && color[1]! > 0 && 254 ≤ sum && sum ≤ 256)

def specializationValues (d : Device σ δ) : IO Unit := do
  let variants := [spec17, spec31]
  let out ← d.createBuffer (storage 256)
  let dst ← d.createBuffer (readback 256)
  for n in [17, 31] do
    let writer ← d.createSpecializedComputePipeline variants [⟨7, .uint32, n⟩]
    d.wait (← d.submit [.dispatch writer bind![output := out] 1,
      .copyBuffer out dst 4, .hostRead dst])
    check s!"specialization value {n}" ((← d.readBuffer dst 0 4) == words [n])
    d.destroyComputePipeline writer
  let color ← d.createSpecializedGraphicsPipeline [specColor]
    [⟨5, .int32, 0xffffffff⟩, ⟨4, .boolean, 0⟩, ⟨3, .float32, 0x3f800000⟩] [.rgba8Unorm]
  let target ← d.createTexture { width := 1, height := 1, renderTarget := true }
  d.wait (← d.submit [.render 1 1 colors![.mk target (.clear 0 0 0 1)] [.draw color .nil 3],
    .copyTextureToBuffer target dst, .hostRead dst])
  check "graphics specialization by ID" ((← d.readBuffer dst 0 4) == words [0xffff00ff])
  refuses "duplicate specialization" "duplicate specialization ID" do
    discard <| d.createSpecializedComputePipeline variants [⟨7, .uint32, 17⟩, ⟨7, .uint32, 31⟩]
  refuses "wrong specialization type" "type mismatch" do
    discard <| d.createSpecializedComputePipeline variants [⟨7, .float32, 17⟩]
  refuses "uncompiled specialization" "not compiled" do
    discard <| d.createSpecializedComputePipeline variants [⟨7, .uint32, 99⟩]

def offlineGraphics (bytes : ByteArray) (entry := "offlineFragment") :
    GraphicsShader ⟨[], 1, []⟩ where
  vertexEntry := "offlineVertex"
  fragmentEntry := entry
  valid := by decide
  code
    | .metal => .ok ⟨bytes, bytes, []⟩
    | _ => .error "Metal library"

/-- Check each device before its own diagnostic queue is destroyed. -/
private def checkValidation (d : Device σ δ) (options : DeviceOptions) : IO Unit := do
  let report ← d.validationReport
  check "all GPU submissions completed without reported failures" (report.completionFailures == 0)
  if !options.validation then
    check "validation not requested" (report.collection == .notRequested && report.errorCount?.isNone)
  else if Backend.target δ == .metal then
    check "Metal validation requires process log inspection"
      (report.collection == .unsupported && report.errorCount?.isNone)
    refuses "unavailable layer count" "validation counts unavailable" do discard <| d.validationErrors
  else
    let .supported counts := report.collection | throw (IO.userError report.summary)
    if counts.errors != 0 then
      for message in ← d.diagnostics .error do IO.eprintln message
    check "no validation errors" (counts.errors == 0 && (← d.validationErrors) == 0)

/-- Force a pending timeline and an unavailable device even on fast, supported hardware. -/
def timestampStates (δ : Type) [real : Backend δ] (options : DeviceOptions) : IO Unit := do
  let supported ← IO.mkRef false
  let hold ← IO.mkRef false
  let reads ← IO.mkRef 0
  let samples ← IO.mkRef 0
  let simulated : Backend δ := { real with
    timestampFrequency := fun _ => do return if ← supported.get then 24000000 else 0
    completed := fun dev => do if ← hold.get then return 0 else real.completed dev
    createTimestamps := fun _ n => do
      check "exactly two timestamps requested" (n == 2 && (← supported.get))
      return ⟨samples.modify (· + 1), do
        reads.modify (· + 1)
        return #[0xffffffff00000000, 0xffffffff00005dc0]⟩ }
  letI : Backend δ := simulated
  withDevice δ options fun d => do
    let src ← d.createBuffer (storage 4)
    let dst ← d.createBuffer (readback 4)
    let workload : List (Command _) := [.beginInterval "copy", .fillBuffer src 42,
      .copyBuffer src dst 4, .endInterval, .hostRead dst]
    let noCounters ← d.submit workload
    d.wait noCounters
    check "unsupported counters preserve work" ((← d.readBuffer dst) == words [42] &&
      (← d.queryPassTimings noCounters) == .unsupported && (← d.queryPassTimestamps noCounters) == .unsupported &&
      (← samples.get) == 0)
    supported.set true
    hold.set true
    let point ← d.submit workload
    check "pending samples never resolve" ((← d.queryPassTimings point) == .pending &&
      (← d.queryPassTimestamps point) == .pending && (← reads.get) == 0 && (← samples.get) == 2)
    hold.set false
    d.wait point
    check "24 MHz ticks converted to nanoseconds without overflow"
      ((← d.queryPassTimings point) == .ready #[⟨"copy", 0, 1000000⟩] && (← reads.get) == 1)
    checkValidation d options

def passTimestamps (d : Device σ Metal.Device) : IO Unit := do
  refuses "unmatched GPU interval" "unmatched endInterval" do discard <| d.submit [.endInterval]
  refuses "unclosed GPU interval" "unclosed GPU interval" do discard <| d.submit [.beginInterval "x"]
  refuses "empty GPU interval label" "invalid GPU interval label" do
    discard <| d.submit [.beginInterval "", .endInterval]
  refuses "too many GPU intervals" "at most 256" do
    discard <| d.submit ((List.replicate 257 [.beginInterval "x", .endInterval]).flatten)
  let small ← d.createTexture { width := 16, height := 16, renderTarget := true }
  let large ← d.createTexture { width := 1024, height := 512, renderTarget := true }
  let shader ← d.createGraphicsPipeline specColor [.rgba8Unorm]
  let draw : Draw σ [.rgba8Unorm] := .draw shader .nil 3
  let firstPass := Command.render 16 16 colors![.mk small (.clear 0 0 0 1)] [draw]
  let secondPass := Command.render 1024 512 colors![.mk large (.clear 0 0 0 1)] (List.replicate 8 draw)
  let dst ← d.createBuffer (readback 4096)
  let before := (← d.state.get).submitted
  let point ← d.submit [.beginInterval "frame", .beginInterval "thumbnail", firstPass, .endInterval,
    .beginInterval "scene", secondPass, .endInterval, .endInterval, .copyTextureToBuffer small dst, .hostRead dst]
  check "two timed passes in one submission" (point == before + 1)
  check "unsubmitted timestamp point" ((← d.queryPassTimings (point + 1)) == .notSubmitted)
  let initial ← d.queryPassTimings point
  d.wait point
  check "timestamped pass pixels" ((← d.readBuffer dst 0 4) == words [0xffff00ff])
  let some hz ← d.passTimestampFrequency | do
    check "pass timestamps unsupported" (initial == .unsupported)
    return
  let result ← d.queryPassTimings point
  check "nonblocking GPU timestamp poll" (initial == .pending || initial == result)
  let .ready #[frame, thumbnail, scene] := result
    | throw (IO.userError s!"failed to resolve Metal timestamps: {repr result}")
  let whole ← d.gpuTime point
  IO.println s!"Metal timestamps at {hz} Hz, thumbnail {thumbnail.durationNs} ns, scene {scene.durationNs} ns, submission {whole} ns"
  check "ordered GPU intervals in nanoseconds"
    (frame.name == "frame" && thumbnail.name == "thumbnail" && scene.name == "scene" &&
     frame.startNs == 0 && thumbnail.startNs ≤ thumbnail.endNs && thumbnail.endNs ≤ scene.startNs &&
     scene.startNs < scene.endNs && scene.endNs ≤ frame.endNs && frame.endNs ≤ whole * 2 + 1000000)
  let .ready #[raw, a, b] ← d.queryPassTimestamps point | throw (IO.userError "missing raw timestamps")
  check "absolute timestamps retain the common GPU clock"
    (raw.startTick > 0 && raw.startTick ≤ a.startTick && a.endTick ≤ b.startTick &&
     b.endTick ≤ raw.endTick && (raw.endTick - raw.startTick).toNat > 0 &&
     frame.durationNs == ((raw.endTick - raw.startTick).toNat * 1000000000 + hz / 2) / hz)
  -- Reuse every allocator with new samples before polling the older point again.
  for i in [:5] do
    let p ← d.submit [.beginInterval s!"later-{i}", firstPass, .endInterval]
    d.wait p
    let .ready #[later] ← d.queryPassTimings p | throw (IO.userError "missing later timestamp")
    let .ready #[absolute] ← d.queryPassTimestamps p | throw (IO.userError "missing absolute timestamp")
    check "independent GPU timestamp storage" (later.name == s!"later-{i}" && raw.endTick ≤ absolute.startTick)
  check "timestamp results survive frame reuse" ((← d.queryPassTimings point) == result)
  let work ← d.createBuffer (storage 4)
  let copy ← d.submit [.beginInterval "upload", .fillBuffer work 37, .endInterval,
    .beginInterval "readback", .copyBuffer work dst 4, .endInterval, .hostRead dst]
  d.wait copy
  let .ready #[upload, readback] ← d.queryPassTimings copy
    | throw (IO.userError "failed to resolve copy timestamps")
  check "timestamp markers preserve copy barriers" (upload.endNs ≤ readback.startNs &&
    (← d.readBuffer dst 0 4) == words [37])
  let bare ← d.submit [firstPass]
  check "untimed submission has no intervals" ((← d.queryPassTimings bare) == .unmeasured)
  for _ in [7:passTimingHistory - 1] do discard <| d.submit [firstPass]
  check "oldest retained timestamp" ((← d.queryPassTimings point) == result)
  discard <| d.submit [firstPass]
  check "expired GPU timing is explicit" ((← d.queryPassTimings point) == .expired &&
    (← d.queryPassTimestamps point) == .expired)

  -- The allocator ring is much shorter than the public history. Leave the
  -- samples unread until their heaps have been reused by many submissions.
  let mut oldest := 0
  let mut latest := 0
  for i in [:2 * passTimingHistory + 1] do
    let passes := if i % 2 == 0 then [firstPass] else [firstPass, firstPass, firstPass]
    latest ← d.submit (passes.flatMap fun pass => [.beginInterval s!"frame-{i}", pass, .endInterval])
    if i == passTimingHistory + 1 then oldest := latest
  d.wait latest
  let .ready #[early, _, _] ← d.queryPassTimestamps oldest | throw (IO.userError "lost old timestamps")
  let .ready #[late] ← d.queryPassTimestamps latest | throw (IO.userError "lost new timestamps")
  check "continuous profiling preserves delayed GPU samples"
    (early.name == s!"frame-{passTimingHistory + 1}" && late.name == s!"frame-{2 * passTimingHistory}" &&
     early.endTick ≤ late.startTick && (← d.queryPassTimestamps (oldest - 1)) == .expired)

def metalLibraries (d : Device σ Metal.Device) : IO Unit := do
  let source ← d.createBuffer (storage 256)
  let image ← d.createTexture { width := 2, height := 2, mips := 2 }
  discard <| d.submit [.fillBuffer source 123, .clearTexture image 0xff00ff00 (mip := 1)]
  refuses "same-device transfer" "incompatible transfer devices" do discard <| d.transferBuffer d source
  let returned ← withDevice Metal.Device {} fun other => do
    let disabled ← other.validationReport
    check "unrequested validation has no count" (disabled.collection == .notRequested && disabled.errorCount?.isNone)
    refuses "unrequested validation count" "not requested" do discard <| other.validationErrors
    let moved ← d.transferBuffer other source
    let tex ← d.transferTexture other image
    refuses "transferred source" "stale handle" do d.destroyBuffer source
    refuses "transferred image" "stale handle" do d.destroyTexture image
    let dst ← other.createBuffer (readback 512)
    refuses "transfer preserves unwritten mip" "unwritten" do
      discard <| other.submit [.copyTextureToBuffer tex dst]
    other.wait (← other.submit [.copyBuffer moved dst 4, .hostRead dst])
    check "shared buffer" ((← other.readBuffer dst 0 4) == words [123])
    other.wait (← other.submit [.copyTextureToBuffer tex dst (mip := 1), .hostRead dst])
    check "shared mip" ((← other.readBuffer dst 0 4) == words [0xff00ff00])
    discard <| other.submit [.fillBuffer moved 456]
    other.transferBuffer d moved
  let verify ← d.createBuffer (readback 256)
  d.wait (← d.submit [.copyBuffer returned verify 4, .hostRead verify])
  check "shared buffer after source shutdown" ((← d.readBuffer verify 0 4) == words [456])
  let some before ← d.memorySnapshot | throw (IO.userError "no Metal budget")
  let tmp ← d.createBuffer (storage 4096)
  let tex ← d.createTexture { width := 16, height := 16 }
  d.setBufferResident tmp false
  d.setTextureResident tex false
  let some during ← d.memorySnapshot | throw (IO.userError "missing snapshot")
  check "Metal residency totals" (during.budget > 0 && during.buffers > before.buffers &&
    during.textures > before.textures && during.evicted > before.evicted)
  check "Metal eviction" (!(← d.bufferResident tmp) && !(← d.textureResident tex))
  refuses "evicted buffer" "evicted allocation" do discard <| d.submit [.fillBuffer tmp 123]
  refuses "evicted texture" "evicted allocation" do discard <| d.submit [.clearTexture tex 0]
  d.setBufferResident tmp true
  d.setTextureResident tex true
  d.wait (← d.submit [.fillBuffer tmp 123, .clearTexture tex 0])
  d.destroyBuffer tmp
  d.destroyTexture tex
  let some after ← d.memorySnapshot | throw (IO.userError "missing snapshot")
  check "Metal released allocations" (before.buffers == after.buffers && before.textures == after.textures)
  let scratch ← d.createBuffer (storage 4096)
  let first ← d.submit [.fillBuffer scratch 123]
  let duration ← d.gpuTime first
  check "Metal GPU duration stable" (duration == (← d.gpuTime first))
  let mut measured := duration
  for i in [:4] do
    let point ← d.submit [.fillBuffer scratch i.toUInt32]
    measured := measured + (← d.gpuTime point)
  check "Metal GPU clock measured work" (measured > 0)
  refuses "expired Metal timing" "not known" do discard <| d.gpuTime first
  refuses "malformed Metal library" "newLibraryWithData" do
    discard <| d.createGraphicsPipeline (offlineGraphics "MTLBbad".toUTF8) [.rgba8Unorm]
  refuses "malformed Metal source" "expected UTF-8" do
    discard <| d.createGraphicsPipeline (offlineGraphics ⟨#[255]⟩) [.rgba8Unorm]
  if let some path ← IO.getEnv "LRHI_TEST_METALLIB" then
    let bytes ← IO.FS.readBinFile path
    refuses "missing Metal function" "no function missing" do
      discard <| d.createGraphicsPipeline (offlineGraphics bytes "missing") [.rgba8Unorm]
    let pipeline ← d.createGraphicsPipeline (offlineGraphics bytes) [.rgba8Unorm]
    let target ← d.createTexture { width := 1, height := 1, renderTarget := true }
    let dst ← d.createBuffer (readback 256)
    d.wait (← d.submit [.render 1 1 colors![.mk target .discard] [.draw pipeline .nil 3],
      .copyTextureToBuffer target dst, .hostRead dst])
    check "offline Metal library" ((← d.readBuffer dst 0 4) == words [0xffffff00])

def drawStreams (d : Device σ δ) : IO Unit := do
  let p ← d.createGraphicsPipeline streamShader [.rgba8Unorm]
  let v ← d.createBuffer { size := 24, memory := .upload, usage := Use.storageReadGraphics }
  let i ← d.createBuffer { size := 64, memory := .upload, usage := Use.storageReadGraphics }
  let vData := floats [-0.5, -1, 0.5, -1, 0, 1]
  if h : BufferDesc.InBounds _ 0 vData.size then d.writeBuffer v vData (_bounds := h)
  else throw (IO.userError "unexpected stream byte count")
  let iData := floats [-0.5, 0, 0, 0, 1, 0, 0, 1, 0.5, 0, 0, 0, 0, 1, 0, 1]
  if h : BufferDesc.InBounds _ 0 iData.size then d.writeBuffer i iData (_bounds := h)
  else throw (IO.userError "unexpected stream byte count")
  let a : VertexLayout := ⟨"vertex_positions", false, 8, [⟨"position", "float32", 2, 0⟩]⟩
  let b : VertexLayout := ⟨"instance_data", true, 32,
    [⟨"offset", "float32", 4, 0⟩, ⟨"color", "float32", 4, 16⟩]⟩
  let inputs : List (VertexStream σ) := [⟨a, _, v, 0⟩, ⟨b, _, i, 0⟩]
  let draw ← IO.ofExcept (Draw.streams p inputs 3 2)
  check "instance stream too short" (!(Draw.streams p inputs 3 3).isOk)
  for bad in [{ a with perInstance := true }, { a with stride := 16 },
      { a with attributes := [⟨"position", "uint32", 2, 0⟩] },
      { a with attributes := [⟨"position", "float32", 2, 4⟩] }] do
    check "vertex layout mismatch" (!(Draw.streams p [⟨bad, _, v, 0⟩, ⟨b, _, i, 0⟩] 3 2).isOk)
  let target ← d.createTexture { width := 2, height := 1, renderTarget := true }
  let dst ← d.createBuffer (readback 256)
  d.wait (← d.submit [.render 2 1 colors![.mk target (.clear 0 0 0 1)] [draw],
    .copyTextureToBuffer target dst, .hostRead dst])
  check "vertex and instance streams" ((← d.readBuffer dst 0 8) == words [0xff0000ff, 0xff00ff00])

abbrev tileMap : FeedbackMap := ⟨2, 2, 3, 4⟩

def captureTest (d : Device σ δ) : IO Unit := do
  let transform ← d.createComputePipeline captureStream
  let replay ← d.createGraphicsPipeline replayShader [.rgba8Unorm]
  let captured ← d.createBuffer (StreamOutput.output 32 4)
  let stats ← d.createBuffer StreamOutput.statistics
  let dst ← d.createBuffer (readback 512)
  let target ← d.createTexture { width := 1, height := 1, renderTarget := true }
  for (requested, first, color) in [(2, 0, (0xff0000ff : UInt32)), (1, 3, 0xff00ff00)] do
    let plan ← IO.ofExcept (StreamOutput.plan captureStream.interface (StreamOutput.output 32 4) requested 3 first)
    let [a,b,c,e] := plan.constants | throw (IO.userError "invalid stream constants")
    if h : DispatchSize plan.groups 1 1 then
      d.wait (← d.submit [
        .dispatch transform (.push [a,b,c,e] bind![captured := captured, statistics := stats]) plan.groups 1 1 h,
        .render 1 1 colors![.mk target (.clear 0 0 0 0)]
          [.drawIndirect replay bind![captured := captured] (.mk stats)],
        .copyBuffer stats dst 24 0 256, .copyTextureToBuffer target dst, .hostRead dst])
      let result ← IO.ofExcept (StreamOutput.decode (← d.readBuffer dst 256 24))
      check "stream written and needed" (result.written == 1 && result.needed == requested)
      check "replayed stream" ((← d.readBuffer dst 0 4) == words [color])
    else throw (IO.userError "invalid stream dispatch")

def feedbackTest (d : Device σ δ) : IO Unit := do
  let p ← d.createComputePipeline sampleFeedback
  let image ← d.createTexture { width := 8, height := 8, mips := 3 }
  check "feedback map size" ((← IO.ofExcept (FeedbackMap.forTexture { width := 8, height := 8, mips := 3 } 4)) == tileMap)
  let usage ← d.createBuffer tileMap.bufferDesc
  let pixels ← d.createBuffer (storage 48)
  let dst ← d.createBuffer (readback 64)
  let collect := Command.copyBuffer usage dst 16
  d.wait (← d.submit [.clearTexture image 0xff0000ff, .clearTexture image 0 1,
    .clearTexture image 0xffff0000 2, tileMap.reset usage,
    .dispatch p (.allMips image (.sampler {} bind![feedback := usage, output := pixels])) 1,
    collect, .copyBuffer pixels dst 48 0 16, .hostRead dst])
  let used ← IO.ofExcept (tileMap.decode (← d.readBuffer dst 0 16))
  check "feedback sampled values" ((← d.readBuffer dst 16 48) == floats [0,0,1,1, 1,0,0,1, 0,0,1,1])
  check "feedback min mip and regions" (used.map (·.minMip) == #[some 0, none, none, some 2] &&
    used[0]?.map (·.used) == some [0, 2])
  d.wait (← d.submit [tileMap.reset usage, collect, .hostRead dst])
  let empty ← IO.ofExcept (tileMap.decode (← d.readBuffer dst 0 16))
  check "feedback reset" (empty.all (·.used.isEmpty))

def colorViews (d : Device σ δ) : IO Unit := do
  refuses "incompatible RGBA and BGRA view formats" "unsupported texture view format" do
    discard <| d.createTexture { width := 2, height := 1 } (viewFormat := some .bgra8Srgb)
  let restricted ← d.createTexture { width := 2, height := 1, renderTarget := true }
  refuses "undeclared attachment view" "undeclared color attachment" do
    discard <| d.submit [.render 2 1 colors![.view restricted .rgba8Srgb (.clear 0 0 0 1)] []]
  let probe ← d.createGraphicsPipeline viewPair [.rgba8Unorm]
  let output ← d.createTexture { width := 2, height := 1, renderTarget := true }
  refuses "undeclared sampler view" "incompatible texture view" do
    discard <| d.submit [.render 2 1 colors![.mk output .discard] [
      .draw probe (.image restricted (.view restricted { format := some .rgba8Srgb } .nil)) 3]]
  let dst ← d.createBuffer (readback 2048)
  for (unorm, srgb) in [(Format.rgba8Unorm, Format.rgba8Srgb), (.bgra8Unorm, .bgra8Srgb)] do
    let bgra := unorm == .bgra8Unorm
    let base := if bgra then unorm else srgb
    let alternate := if bgra then srgb else unorm
    let props ← d.formatProperties base
    check "view pair advertised" (props.viewFormat == some alternate &&
      (← d.formatProperties alternate).viewFormat == some base)
    let desc : TextureDesc := { width := 2, height := 1, format := base, renderTarget := true }
    if hv : desc.Valid then
      let tex ← d.createTexture desc hv (viewFormat := some alternate)
      let scene ← d.createGraphicsPipeline pushGraphics [srgb]
      let ui ← d.createGraphicsPipeline pushGraphics [unorm] (blend := .straightSourceOver)
      let self ← d.createGraphicsPipeline viewPair [unorm]
      let sample : Args σ viewPair.interface.bindings :=
        .view tex { format := if bgra then none else some unorm }
          (.view tex { format := if bgra then some srgb else none } .nil)
      have fits : Renderable desc 0 0 2 1 := ⟨rfl, Nat.zero_lt_succ _, Nat.zero_lt_succ _, rfl, rfl⟩
      have single (f : Format) : 0 < [f].length ∧ [f].length ≤ maxColorTargets := by
        change 0 < 1 ∧ 1 ≤ maxColorTargets
        decide
      let linear := fun initial => ColorTarget.view tex unorm initial 0 0 fits
      refuses "alternate attachment conflicts with sampled base" "conflicting access" do
        discard <| d.submit [.render 2 1 colors![linear (.clear 0 0 0 1)] [.draw self sample 3] (single unorm)]
      let capture := fun (offset : Nat) => do
        if hp : TexturePlacement (readback 2048) desc offset 0 0 then
          pure (Command.copyTextureToBuffer tex dst offset (placement := hp))
        else throw (IO.userError "invalid color view capture")
      d.wait (← d.submit [
        .render 2 1 colors![.view tex srgb .discard (renderable := fits)]
          [.draw scene (.push [0x3f000000, 0x3e800000, 0, 0x3f800000] .nil) 3] (single srgb),
        ← capture 0, .render 2 1 colors![.mk output .discard] [.draw probe sample 3],
        .copyTextureToBuffer output dst 512, ← capture 1024,
        .render 2 1 colors![linear .load] [.draw ui (.push [0, 0x3f800000, 0, 0x3f000000] .nil) 3
          (views := [{ rect := { x := 1, width := 1, height := 1 } }])] (single unorm),
        ← capture 1536, .hostRead dst])
      let before ← d.readBuffer dst 0 8
      let r := if bgra then 2 else 0
      let b := if bgra then 0 else 2
      check s!"{repr base} view preserves stored bytes" (before == (← d.readBuffer dst 1024 8) &&
        before[r]! ≥ 187 && before[r]! ≤ 189 && before[b]! == 0)
      let read ← d.readBuffer dst 512 4
      check s!"{repr base} sampled as UNORM and sRGB" (read[0]! == before[r]! &&
        read[1]! ≥ 126 && read[1]! ≤ 130 && read[2]! == 0 && read[3]! == 255)
      let after ← d.readBuffer dst 1536 8
      check s!"{repr base} gamma-space UI over linear scene" (after.extract 0 4 == before.extract 0 4 &&
        after[4+r]! ≥ 93 && after[4+r]! ≤ 95 && after[5]! ≥ 195 && after[5]! ≤ 197 && after[7]! == 255)
      continue
    throw (IO.userError "unexpected color view or readback dimensions")

def viewTests (d : Device σ δ) : IO Unit := do
  let mip ← d.createComputePipeline downsample
  let tex ← d.createTexture { width := 8, height := 8, mips := 3, format := .r32Float, storage := true }
  refuses "overlapping view write" "conflicting access" do
    discard <| d.submit [.dispatch mip (.view tex { levels := 2 } (.image tex .nil 1)) 1]
  d.wait (← d.submit [.clearTexture tex 0, .clearTexture tex 0 1,
    .dispatch mip (.view tex { levels := 2 } (.image tex .nil 2)) 1])
  let p ← d.createComputePipeline viewRanges
  let faces ← d.createTexture { width := 2, height := 2, layers := 6, mips := 2 }
  let volume ← d.createTexture { width := 1, height := 1, depth := 2 }
  let out ← d.createBuffer (storage 256)
  let dst ← d.createBuffer (readback 512)
  let arrayView : TextureRange := { shape := .array, mip := 1, layer := 1, layers := 2 }
  let command := fun v => Command.dispatch p
    (.view faces v (.view volume { shape := .volume }
      (.view faces { shape := .cube, layers := 6 } (.sampler {} bind![output := out])))) 1
  for invalid in [{ arrayView with levels := 2 }, { arrayView with layer := 5 },
                  { arrayView with format := some .r32Float }, { arrayView with shape := .cube }] do
    refuses "invalid view" "incompatible texture view" do discard <| d.submit [command invalid]
  let upload ← d.createBuffer { size := 512, memory := .upload, usage := Use.copySrc }
  d.writeBuffer upload (words [0])
  d.writeBuffer upload (words [0xff00ff00]) 256
  let init : List (Command σ) := [.copyBufferToTexture upload volume,
    .clearTexture faces 0xff0000ff 0 0, .clearTexture faces 0 0 1,
    .clearTexture faces 0 0 2, .clearTexture faces 0 0 3, .clearTexture faces 0 0 4,
    .clearTexture faces 0 0 5, .clearTexture faces 0 1 1]
  refuses "unwritten array slice" "unwritten" do discard <| d.submit (init ++ [command arrayView])
  d.wait (← d.submit (init ++ [.clearTexture faces 0xffff0000 1 2, command arrayView,
    .copyBuffer out dst 48, .hostRead dst]))
  check "array, volume and cube" ((← d.readBuffer dst 0 48) ==
    floats [0,0,1,1, 0,1,0,1, 1,0,0,1])
  d.destroyTexture faces
  refuses "stale view" "stale handle" do discard <| d.submit [command arrayView]

def scalarScale (d : Device σ δ) : IO Unit := do
  check "unsupported upscale" ((upscaleSizes false 4 4).isOk == false)
  check "odd upscale recommendation" ((← d.upscaleSizes 5 3).recommended == (3, 2))
  let pipeline ← d.createComputePipeline upscaleScalar
  let src ← d.createTexture (upscaleImage 2 1)
  let dst ← d.createTexture (upscaleImage 4 2)
  let prev ← d.createTexture (upscaleImage 4 2)
  let resized ← d.createTexture (upscaleImage 5 3)
  let out ← d.createBuffer (readback 1024)
  let first ← IO.ofExcept (upscale pipeline src prev)
  let next ← IO.ofExcept (upscale pipeline src dst (some prev))
  let reset ← IO.ofExcept (upscale pipeline src dst)
  let resize ← IO.ofExcept (upscale pipeline src resized)
  check "reject downscale" (!(upscale pipeline dst src).isOk)
  d.wait (← d.submit [.clearTexture src 0x3f800000, first, .clearTexture src 0, next,
    .copyTextureToBuffer dst out, .hostRead out])
  check "history blend" ((← d.readBuffer out 0 4) == words [0x3f000000])
  d.wait (← d.submit [reset, .copyTextureToBuffer dst out, .hostRead out])
  check "history reset" ((← d.readBuffer out 0 4) == words [0])
  d.wait (← d.submit [.clearTexture src 0x3f800000, resize, .copyTextureToBuffer resized out, .hostRead out])
  check "resized last texel" ((← d.readBuffer out 528 4) == words [0x3f800000])

def aliasLifetimes (d : Device σ δ) : IO Unit := do
  let old ← d.createBuffer { size := 256, usage := Use.copyDst }
  let dst ← d.createBuffer (readback 256)
  let point ← d.submit [.fillBuffer old 123]
  let next ← d.aliasBuffer old (storage 256)
  check "buffer alias waits for last use" ((← d.completedValue) >= point)
  refuses "previous buffer lifetime" "stale handle" do discard <| d.submit [.fillBuffer old 42]
  refuses "new alias starts unwritten" "unwritten" do discard <| d.submit [.copyBuffer next dst 4]
  d.wait (← d.submit [.fillBuffer next 456])
  check "alias retains write hazard" ((← d.lastBarriers).2 > 0)
  d.wait (← d.submit [.copyBuffer next dst 4, .hostRead dst])
  check "alias after initialization" ((← d.readBuffer dst 0 4) == words [456])
  let first ← d.createTexture { width := 2, height := 2, mips := 2, renderTarget := true }
  discard <| d.submit [.render 1 1 colors![.mk first (.clear 1 0 0 1) (mip := 1)] []]
  let second ← d.aliasTexture first
  refuses "old texture lifetime" "stale handle" do discard <| d.submit [.clearTexture first 0]
  refuses "aliased mip starts unwritten" "unwritten" do
    discard <| d.submit [.render 1 1 colors![.mk second .load (mip := 1)] []]
  d.wait (← d.submit [.clearTexture second 0x12345678 (mip := 1),
    .copyTextureToBuffer second dst (mip := 1), .hostRead dst])
  check "alias transitions previous mip layout" ((← d.readBuffer dst 0 4) == words [0x12345678])

/-- Allocation hints must match the typed views used by the pass. Exercise
both shared heaps and dedicated resources on the same checks. -/
def optimizedClears (d : Device σ δ) : IO Unit := do
  let before ← d.validationReport
  refuses "clear on a sampled-only texture" "optimized color" do
    discard <| d.createTexture { width := 2, height := 1 } (optimizedClear := some (.color 0 0 0 0))
  refuses "clear color overflows a GPU float" "optimized color" do
    discard <| d.createTexture { width := 2, height := 1, renderTarget := true }
      (optimizedClear := some (.color 1.0e50 0 0 1))
  refuses "depth hint on a color target" "optimized depth" do
    discard <| d.createTexture { width := 2, height := 1, renderTarget := true } (optimizedClear := some (.depth 1))
  refuses "out of range optimized depth" "optimized depth" do
    discard <| d.createTexture { width := 2, height := 1, format := .d32Float } (optimizedClear := some (.depth 2))
  refuses "stencil hint without stencil" "optimized depth" do
    discard <| d.createTexture { width := 2, height := 1, format := .d32Float } (optimizedClear := some (.depth 1 3))
  let color ← d.createTexture { width := 2, height := 1, renderTarget := true }
    (optimizedClear := some (.color 0.2 0.6 1 1))
  let z ← d.createTexture { width := 2, height := 1, format := .d32Float }
    (optimizedClear := some (.depth 0.25))
  let stencil ← d.createTexture { width := 2, height := 1, format := .d32FloatS8 }
    (optimizedClear := some (.depth 1 160))
  let dst ← d.createBuffer (readback 256)
  refuses "color hint does not initialize" "unwritten" do
    discard <| d.submit [.copyTextureToBuffer color dst]
  refuses "depth hint does not initialize" "unwritten" do
    discard <| d.submit [.render 2 1 colors![.mk color (.clear 0.2 0.6 1 1)] [] (depth := some (.mk z .load))]
  d.wait (← d.submit [
    .render 2 1 colors![.mk color (.clear 0.2 0.6 1 1)] [] (depth := some (.mk z (.clear 0.25))),
    .render 2 1 colors![.mk color .load] [] (depth := some (.mk stencil (.clearStencil 1 160))),
    .copyTextureToBuffer color dst, .hostRead dst])
  check "optimized clear readback" ((← d.readBuffer dst 0 8) == words [0xffff9933, 0xffff9933])
  let after ← d.validationReport
  if Backend.target δ == .dxil then
    if let .supported a := before.collection then
      let .supported b := after.collection | throw (IO.userError after.summary)
      if b.warnings != a.warnings then
        for message in ← d.diagnostics .warning do IO.eprintln message
      check "optimized clears introduce no D3D12 warnings" (b.warnings == a.warnings)
  d.destroyTexture color
  d.destroyTexture z
  d.destroyTexture stencil
  d.destroyBuffer dst

def stencilPasses (d : Device σ δ) : IO Unit := do
  let replace : StencilFace := { pass := .replace }
  let equal : StencilFace := { compare := .equal }
  let writer ← d.createGraphicsPipeline pushGraphics [.rgba8Unorm] (depth := some {
    compare := .always, write := false, stencil := some { front := replace, back := replace, writeMask := 15 } })
  let reader ← d.createGraphicsPipeline pushGraphics [.rgba8Unorm] (depth := some {
    compare := .always, write := false, stencil := some { front := equal, back := equal, readMask := 255 } })
  let z ← d.createTexture { width := 2, height := 1, format := .d32FloatS8 }
  let color ← d.createTexture { width := 2, height := 1, renderTarget := true }
  let dst ← d.createBuffer (readback 256)
  let one : UInt32 := 0x3f800000
  let mask := Draw.draw writer (.push [0, 0, 0, one] .nil) 3
    (views := [{ rect := { width := 2, height := 1 }, scissor := some { width := 1, height := 1 } }])
  let red := Draw.draw reader (.push [one, 0, 0, one] .nil) 3
  let green := Draw.draw reader (.push [0, one, 0, one] .nil) 3
  d.wait (← d.submit [
    .render 2 1 colors![.mk color (.clear 0 0 0 1)] [.depthState mask 5]
      (depth := some (.mk z (.clearStencil 1 160))),
    .render 2 1 colors![.mk color .load] [.depthState red 165, .depthState green 160, red]
      (depth := some (.mk z .load)),
    .copyTextureToBuffer color dst, .hostRead dst])
  check "stencil mask and reference" ((← d.readBuffer dst 0 8) == words [0xff0000ff, 0xff00ff00])
  if let .metal := Backend.target δ then
    d.wait (← d.submit [.render 2 1 colors![.mk color .load]
      [.depthState green 165 1 0, .depthState red 160] (depth := some (.mk z .load)),
      .copyTextureToBuffer color dst, .hostRead dst])
    check "dynamic depth state" ((← d.readBuffer dst 0 8) == words [0xff00ff00, 0xff0000ff])

def rateTest (d : Device σ δ) : IO Unit := do
  let caps := (← d.capabilities).rates
  let p ← d.createGraphicsPipeline rateShader [.rgba8Unorm]
  let color ← d.createTexture { width := 4, height := 4, renderTarget := true }
  let draw := Draw.draw p bind![] 3
  let pass := fun item => Command.render 4 4 colors![.mk color (.clear 0 0 0 1)] [item]
  let dst ← d.createBuffer (readback 1024)
  let capture := fun item => [pass item, Command.copyTextureToBuffer color dst, Command.hostRead dst]
  d.wait (← d.submit (capture draw))
  let reference ← d.readBuffer dst
  let red := fun (data : ByteArray) => (List.range 16).map fun i => data[(i / 4) * 256 + (i % 4) * 4]!
  check "full-rate checkerboard" (red reference == (List.range 16).map fun i =>
    if (i / 4 + i % 4) % 2 == 0 then 0 else 255)
  let verify := fun item => do
    d.wait (← d.submit (capture item))
    check "coarse shading changes checkerboard" (red (← d.readBuffer dst) != red reference)
    -- Keep both draws on the same command list to expose leaked dynamic state.
    d.wait (← d.submit (pass item :: capture draw))
    check "shading rate reset" (red (← d.readBuffer dst) == red reference)
  let bad ← d.createTexture { width := 2, height := 2, format := .r8Uint }
  refuses "rate image size" "shading rate image" do
    discard <| d.submit [.clearTexture bad 5, pass (.rateImage draw bad)]
  refuses "rate image format" "invalid shading rate image" do
    discard <| d.submit [pass (.rateImage draw color)]
  if caps.tier == 0 then
    refuses "unsupported rate" "unsupported shading rate" do discard <| d.submit [pass (.shadingRate draw .x2y2)]
  else
    verify (.shadingRate draw .x2y2)
  if caps.tier == 2 then
    let image ← d.createTexture { width := 1, height := 1, format := .r8Uint }
    d.wait (← d.submit [.clearTexture image 5])
    verify (.rateImage draw image)
    d.wait (← d.submit [.clearTexture image 0])
  d.wait (← d.submit [pass (.shadingRate draw .full)])

def depthPasses (d : Device σ δ) : IO Unit := do
  let p ← d.createGraphicsPipeline pushGraphics [.rgba8Unorm] (depth := some { compare := .less, write := false })
  let z ← d.createTexture { width := 8, height := 8, format := .d32Float }
  let color ← d.createTexture { width := 8, height := 8, renderTarget := true }
  let dst ← d.createBuffer (readback 2048)
  let draw := Draw.draw p (.push [0x3f800000, 0, 0, 0x3f800000] .nil) 3
  let render := fun (initial : LoadOp) (test : DepthLoad) =>
    Command.render 8 8 colors![.mk color initial] [draw] (depth := some (.mk z test))
  refuses "missing depth attachment" "depth attachment" do
    discard <| d.submit [.render 8 8 colors![.mk color .discard] [draw]]
  refuses "load unwritten depth" "unwritten" do
    discard <| d.submit [render (.clear 0 1 0 1) .load]
  refuses "invalid depth clear" "depth clear" do
    discard <| d.submit [render (.clear 0 1 0 1) (.clear 2)]
  d.wait (← d.submit [render (.clear 0 1 0 1) (.clear 0), .copyTextureToBuffer color dst, .hostRead dst])
  check "LESS rejects equal depth" ((← d.readBuffer dst 0 4) == words [0xff00ff00])
  d.wait (← d.submit [render .load (.clear 1), .copyTextureToBuffer color dst, .hostRead dst])
  check "LESS accepts nearer depth" ((← d.readBuffer dst 0 4) == words [0xff0000ff])
  d.wait (← d.submit [render (.clear 0 1 0 1) .load, .copyTextureToBuffer color dst, .hostRead dst])
  check "depth write disabled preserves clear" ((← d.readBuffer dst 0 4) == words [0xff0000ff])

def shadowPasses (d : Device σ δ) : IO Unit := do
  check "D32Float scalar sampling" (← d.formatProperties .d32Float).sampled
  let shadow ← d.createTexture { width := 3, height := 1, format := .d32Float }
  let result ← d.createTexture { width := 3, height := 1, format := .r32Float, renderTarget := true }
  let dst ← d.createBuffer (readback 1024)
  refuses "pipeline without attachments" "color or depth attachment" do
    discard <| d.createGraphicsPipeline depthOnly []
  refuses "blend without color" "blending requires a color" do
    discard <| d.createGraphicsPipeline depthOnly [] (depth := some {}) (blend := .straightSourceOver)
  let writer ← d.createGraphicsPipeline depthOnly [] (depth := some { compare := .greater })
  let reader ← d.createGraphicsPipeline shadowRead [.r32Float]
  let conflict ← d.createGraphicsPipeline shadowRead [.r32Float] (depth := some {})
  let cast := fun (z : Float) (w : Nat) =>
    Draw.draw writer .nil 3
      (views := [{ rect := { width := w, height := 1 }, minDepth := z }])
  let write := fun initial draws =>
    Command.renderDepth 3 1 (.mk shadow initial) draws
  let read := fun args =>
    Command.render 3 1 colors![.mk result .discard] [.draw reader args 3]
  let args : Args σ shadowRead.interface.bindings := .image shadow (.sampler {} .nil)
  refuses "sample unwritten shadow" "unwritten" do
    discard <| d.submit [read args]
  refuses "load unwritten depth-only attachment" "unwritten" do
    discard <| d.submit [write .load []]
  let ms ← d.createTexture { width := 3, height := 1, format := .d32Float, samples := 4 }
  refuses "single-sample draw on depth-only MSAA" "depth sample count differs" do
    discard <| d.submit [.renderDepth 3 1 (.mk ms (.clear 0)) [cast 0.5 1]]
  d.wait (← d.submit [write (.clear 0.5) [], read args, .copyTextureToBuffer result dst, .hostRead dst])
  check "depth-only clear" ((← d.readBuffer dst 0 12) == words (List.replicate 3 0x3f000000))
  d.wait (← d.submit [.renderDepth 3 1 (.mk shadow .load .discard) []])
  refuses "sample discarded depth-only attachment" "unwritten" do
    discard <| d.submit [read args]
  refuses "sample shadow while writing it" "writes a resource" do
    discard <| d.submit [.render 3 1 colors![.mk result .discard] [.draw conflict args 3]
      (depth := some (.mk shadow (.clear 0)))]
  d.wait (← d.submit [
    write (.clear 0) [cast 0.75 1, cast 0.25 2], read args, .copyTextureToBuffer result dst,
    write .load [cast 0.875 1], read (.view shadow {} (.sampler {} .nil)),
    .copyTextureToBuffer result dst 512, .hostRead dst])
  check "reverse-Z nearest, far and clear shadow samples"
    ((← d.readBuffer dst 0 12) == words [0x3f400000, 0x3e800000, 0])
  check "shadow sample to depth load/write to sample"
    ((← d.readBuffer dst 512 12) == words [0x3f600000, 0x3e800000, 0])

def faceCulling (d : Device σ δ) : IO Unit := do
  let z ← d.createTexture { width := 4, height := 1, format := .d32Float }
  let target ← d.createTexture { width := 4, height := 1, renderTarget := true }
  let result ← d.createTexture { width := 4, height := 1, format := .r32Float, renderTarget := true }
  let reader ← d.createGraphicsPipeline shadowRead [.r32Float]
  let dst ← d.createBuffer (readback 1024)
  refuses "non-triangle culling" "face culling requires" do
    discard <| d.createGraphicsPipeline faceShader [.rgba8Unorm] (topology := .lineList) (cull := .front)
  for frontFace in [FrontFace.counterClockwise, .clockwise] do
    for cull in [CullMode.none, .front, .back] do
      let p ← d.createGraphicsPipeline faceShader [.rgba8Unorm] (cull := cull) (frontFace := frontFace)
        (depth := some { compare := .greater })
      d.wait (← d.submit [
        .render 4 1 colors![.mk target (.clear 0 0 0 1)] [.draw p bind![] 6 2]
          (depth := some (.mk z (.clear 0))),
        .copyTextureToBuffer target dst,
        .render 4 1 colors![.mk result .discard] [.draw reader (.image z (.sampler {} .nil)) 3],
        .copyTextureToBuffer result dst 512, .hostRead dst])
      -- The second instance mirrors both triangles around their respective centers.
      let visible := [true, false, false, true].map fun ccw =>
        let front := ccw == (frontFace == .counterClockwise)
        cull == .none || front == (cull == .back)
      let label := s!"{repr cull} {repr frontFace}"
      check s!"face culling color {label}" ((← d.readBuffer dst 0 16) ==
        words (visible.map fun v => if v then 0xff0000ff else 0xff000000))
      check s!"face culling shadow {label}" ((← d.readBuffer dst 512 16) ==
        words (visible.map fun v => if v then 0x3f000000 else 0))
      d.destroyGraphicsPipeline p

def blending (d : Device σ δ) : IO Unit := do
  let blend ← d.createGraphicsPipeline pushGraphics [.rgba8Unorm] (blend := .premultipliedSourceOver)
  let replace ← d.createGraphicsPipeline pushGraphics [.rgba8Unorm]
  let target ← d.createTexture { width := 1, height := 1, renderTarget := true }
  let dst ← d.createBuffer (readback 256)
  let half : UInt32 := 0x3f000000
  let red : Args σ pushGraphics.interface.bindings := .push [half, 0, 0, half] .nil
  let green : Args σ pushGraphics.interface.bindings := .push [0, half, 0, half] .nil
  refuses "blend on discarded target" "blending requires" do
    discard <| d.submit [.render 1 1 colors![.mk target .discard] [.draw blend red 3]]
  refuses "blend on unwritten target" "unwritten" do
    discard <| d.submit [.render 1 1 colors![.mk target .load] [.draw blend red 3]]
  d.wait (← d.submit [
    .render 1 1 colors![.mk target (.clear 0 0 0 0)] [.draw blend red 3],
    .render 1 1 colors![.mk target .load] [.draw blend green 3],
    .copyTextureToBuffer target dst, .hostRead dst])
  let pixel ← d.readBuffer dst 0 4
  -- Half intensity lies exactly between two UNORM8 values.
  check "premultiplied source over" (pixel[0]! == 64 && pixel[1]! >= 127 && pixel[1]! <= 128 &&
    pixel[2]! == 0 && pixel[3]! >= 191 && pixel[3]! <= 192)
  let quarterRed : Args σ pushGraphics.interface.bindings := .push [0x3e800000, 0, 0, 0x3e800000] .nil
  d.wait (← d.submit [.render 1 1 colors![.mk target .load] [.draw replace quarterRed 3],
    .copyTextureToBuffer target dst, .hostRead dst])
  check "blend disabled by default" ((← d.readBuffer dst 0 4) == words [0x40000040])
  let srgb ← d.createTexture { width := 1, height := 1, renderTarget := true, format := .rgba8Srgb }
  let linear ← d.createGraphicsPipeline pushGraphics [.rgba8Srgb] (blend := .premultipliedSourceOver)
  d.wait (← d.submit [.render 1 1 colors![.mk srgb (.clear 0.5 0 0 1)] [.draw linear green 3],
    .copyTextureToBuffer srgb dst, .hostRead dst])
  let s ← d.readBuffer dst 0 4
  check "sRGB blends in linear space" (s[0]! >= 136 && s[0]! <= 138 && s[1]! >= 187 && s[1]! <= 189)

  let hdr ← d.createTexture { width := 2, height := 1, renderTarget := true, format := .rgba16Float }
  let sprites ← d.createGraphicsPipeline quad [.rgba16Float] (topology := .triangleStrip)
    (blend := .straightSourceOver)
  let glow ← d.createGraphicsPipeline quad [.rgba16Float] (topology := .triangleStrip) (blend := .additive)
  let weighted ← d.createGraphicsPipeline quad [.rgba16Float] (topology := .triangleStrip)
    (blend := .factors .srcAlpha .one .zero .one)
  let one : UInt32 := 0x3f800000
  let sprite := Draw.draw sprites (.push [one, 0, 0, half] .nil) 4
  let light := Draw.draw glow (.push [0, 0, 0x3fc00000, half] .nil) 4
  refuses "straight alpha on discarded HDR" "blending requires" do
    discard <| d.submit [.render 2 1 colors![.mk hdr .discard] [sprite]]
  refuses "additive on unwritten HDR" "unwritten" do
    discard <| d.submit [.render 2 1 colors![.mk hdr .load] [light]]
  let capture ← d.createBuffer (readback 1280)
  d.wait (← d.submit [
    .render 2 1 colors![.mk hdr (.clear 0 0 0 0)] [sprite,
      .draw sprites (.push [0, one, 0, half] .nil) 4 (views := [{ rect := { width := 1, height := 1 } }])],
    .copyTextureToBuffer hdr capture,
    .render 2 1 colors![.mk hdr .load] [light], .copyTextureToBuffer hdr capture 512,
    .render 2 1 colors![.mk hdr .load] [.draw weighted (.push [one, 0, 0, half] .nil) 4],
    .copyTextureToBuffer hdr capture 1024, .hostRead capture])
  -- Exact binary16 pairs (RG, BA). The second pixel only receives the first sprite.
  check "straight alpha quads in HDR" ((← d.readBuffer capture 0 16) ==
    words [0x38003400, 0x3a000000, 0x00003800, 0x38000000])
  check "additive HDR preserves both destination alphas" ((← d.readBuffer capture 512 16) ==
    words [0x38003400, 0x3a003e00, 0x00003800, 0x38003e00])
  check "separate weighted RGB and alpha factors" ((← d.readBuffer capture 1024 16) ==
    words [0x38003a00, 0x3a003e00, 0x00003c00, 0x38003e00])
  let ui ← d.createGraphicsPipeline quad [.rgba8Srgb] (topology := .triangleStrip)
    (blend := .straightSourceOver)
  d.wait (← d.submit [.render 1 1 colors![.mk srgb (.clear 0 0 0 0)]
    [.draw ui (.push [one, 0, 0, half] .nil) 4], .copyTextureToBuffer srgb dst, .hostRead dst])
  let pixel ← d.readBuffer dst 0 4
  check "straight alpha sRGB encodes only RGB" (pixel[0]! ≥ 187 && pixel[0]! ≤ 189 && pixel[3]! >= 127 && pixel[3]! <= 128)

def pushValues (d : Device σ δ) : IO Unit := do
  if let .metal := Backend.target δ then d.restorePipelineCache .empty
  let abandoned ← d.withComputeCompilation pushCompute fun job => pure job
  check "abandoned compilation" ((← abandoned.status) == .closed)
  refuses "closed compilation" "already closed" do discard <| abandoned.take
  let writer ← d.withComputeCompilation pushCompute fun job => do
    let status ← job.status
    check "async compute status" (status == .compiling || status == .ready)
    refuses "cache while compiling" "compilation in progress" do discard <| d.pipelineCacheData
    let p ← job.take
    refuses "taking twice" "already closed" do discard <| job.take
    pure p
  if (match Backend.target δ with | .dxil => false | _ => true) then
    let cache ← d.pipelineCacheData
    -- Mesa 26.2.4 lavapipe writes a 32-byte header but reports only five UInt32s.
    if Backend.target δ == .spirv && cache.size == 20 && (← d.adapterName).startsWith "llvmpipe" then
      check "lavapipe cache header" (cache.extract 0 8 == words [32, 1])
      refuses "truncated lavapipe cache" "incompatible pipeline cache" do d.restorePipelineCache cache
    else
      check "pipeline cache header" (cache.size >= 32)
      refuses "truncated cache" "incompatible pipeline cache" do d.restorePipelineCache (cache.extract 0 8)
      d.restorePipelineCache cache
    d.destroyComputePipeline (← d.createComputePipeline pushCompute)
  d.withGraphicsCompilation pushGraphics [.rgba8Unorm] (samples := 3) fun job => do
    refuses "async compile error" "unsupported sample count" do discard <| job.take
    let .failed _ ← job.status | throw (IO.userError "missing compilation failure")
  let out ← d.createBuffer (storage 256)
  let dst ← d.createBuffer (readback 256)
  d.wait (← d.submit [
    .dispatch writer (.push [0, 123] bind![output := out]) 1,
    .dispatch writer (.push [1, 456] bind![output := out]) 1,
    .copyBuffer out dst 8, .hostRead dst])
  check "compute push constants" ((← d.readBuffer dst 0 8) == words [123, 456])
  let graphics ← d.withGraphicsCompilation pushGraphics [.rgba8Unorm] fun job => job.take
  let target ← d.createTexture { width := 2, height := 1, renderTarget := true }
  let one : UInt32 := 0x3f800000
  d.wait (← d.submit [
    .render 2 1 colors![.mk target (.clear 0 0 0 1)]
      [.draw graphics (.push [one, 0, 0, one] .nil) 3,
       .draw graphics (.push [0, one, 0, one] .nil) 3
         (views := [{ rect := { x := 1, width := 1, height := 1 } }])],
    .copyTextureToBuffer target dst, .hostRead dst])
  check "graphics push constants" ((← d.readBuffer dst 0 8) == words [0xff0000ff, 0xff00ff00])

def formatTransfers (d : Device σ δ) : IO Unit := do
  let out ← d.createBuffer (readback 512)
  let integer ← d.createTexture { width := 1, height := 1, format := .r32Uint }
  let srgb ← d.createTexture { width := 1, height := 1, format := .rgba8Srgb, renderTarget := true }
  d.wait (← d.submit [.clearTexture integer 0xdeadbeef, .copyTextureToBuffer integer out, .hostRead out])
  check "R32Uint exact bits" ((← d.readBuffer out 0 4) == words [0xdeadbeef])
  d.wait (← d.submit [.render 1 1 colors![.mk srgb (.clear 0.5 0 0 1)] [],
    .copyTextureToBuffer srgb out, .hostRead out])
  let pixel ← d.readBuffer out 0 4
  check "sRGB encodes linear gray" (pixel[0]! == 188 && pixel[3]! == 255)
  let bc ← try
    d.createTexture { width := 12, height := 12, mips := 4, format := .bc1RgbaUnorm }
  catch e =>
    if e.toString.contains "BC1 unsupported" then return else throw e
  d.wait (← d.submit [.clearTexture bc 0x0123456789abcdef 1, .copyTextureToBuffer bc out (mip := 1),
    .hostRead out])
  let blocks ← d.readBuffer out
  let row := words [0x89abcdef, 0x01234567, 0x89abcdef, 0x01234567]
  check "BC1 six by six" (blocks.extract 0 16 == row && blocks.extract 256 272 == row)
  d.wait (← d.submit [.clearTexture bc 0x1122334455667788 3, .copyTextureToBuffer bc out (mip := 3),
    .hostRead out])
  check "BC1 one by one" ((← d.readBuffer out 0 8) == words [0x55667788, 0x11223344])

def atlasUploads (d : Device σ δ) : IO Unit := do
  let atlas ← d.createTexture { width := 16, height := 12, format := .r8Unorm, mips := 2, layers := 2 }
  let src ← d.createBuffer (upload 2048)
  let dst ← d.createBuffer (readback 1536)
  let data := pattern 2048 15
  if h : (upload 2048).InBounds 0 data.size then d.writeBuffer src data (_bounds := h)
  let left := Command.copyBufferToTextureRegion src atlas {
    origin := { x := 1, y := 1, mip := 1, layer := 1 }, width := 3, height := 2, offset := 512, rowPitch := 512 }
  let right := Command.copyBufferToTextureRegion src atlas {
    origin := { x := 5, y := 3, mip := 1, layer := 1 }, width := 2, height := 2, offset := 1536, rowPitch := 256 }
  let read := Command.copyTextureToBuffer atlas dst 0 1 1
  refuses "partial upload cannot initialize a mip" "unwritten" do
    discard <| d.submit [left, read]
  d.wait (← d.submit [.clearTexture atlas 124 1 1, left, right, read, .hostRead dst])
  let image ← d.readBuffer dst
  check "R8 atlas patches and every border texel" ((List.range 6).all fun y =>
    (List.range 8).all fun x =>
      let expected := if 1 ≤ x && x < 4 && 1 ≤ y && y < 3 then data[512 + (y-1)*512 + (x-1)]!
        else if 5 ≤ x && x < 7 && 3 ≤ y && y < 5 then data[1536 + (y-3)*256 + (x-5)]!
        else 124
      image[y*256+x]! == expected)
  refuses "atlas uploads leave other layers untouched" "unwritten" do
    discard <| d.submit [.copyTextureToBuffer atlas dst 0 1 0]
  let rgba ← d.createTexture { width := 4, height := 2 }
  d.wait (← d.submit [
    .copyBufferToTextureRegion src rgba { width := 4, height := 2, rowPitch := 256 },
    .copyBufferToTextureRegion src rgba {
      origin := { x := 2 }, width := 2, height := 2, offset := 512, rowPitch := 512 }, .copyTextureToBuffer rgba dst, .hostRead dst])
  let pixels ← d.readBuffer dst
  check "RGBA upload preserves neighboring bytes" ((List.range 2).all fun y =>
    pixels.extract (y*256) (y*256+16) ==
      data.extract (y*256) (y*256+8) ++ data.extract (512+y*512) (520+y*512))

def textureRegions (d : Device σ δ) : IO Unit := do
  let src ← d.createTexture { width := 8, height := 8, format := .r32Float, storage := true }
  let dst ← d.createTexture { width := 4, height := 4, format := .r32Float, storage := true, mips := 3 }
  let out ← d.createBuffer (readback 2048)
  let writer ← d.createComputePipeline writeImage
  let mip ← d.createComputePipeline downsample
  let cmds ← match mipCommands mip dst with
    | .ok cmds => pure cmds
    | .error e => throw (IO.userError s!"{e}")
  refuses "overlapping image copy" "conflicting access" do
    discard <| d.submit [.copyTexture src src 4 4]
  refuses "partial copy leaves destination unwritten" "unwritten" do
    discard <| d.submit [.clearTexture src 0, .copyTexture src dst 2 2, .copyTextureToBuffer dst out]
  d.wait (← d.submit ([
    .dispatch writer (.image src .nil) 1,
    .clearTexture dst 0,
    .copyTexture src dst 2 2 { x := 2, y := 2 } { x := 1, y := 1 }] ++ cmds ++ [
    .copyTextureToBuffer dst out,
    .copyTextureToBuffer dst out (offset := 1024) (mip := 1),
    .copyTextureToBuffer dst out (offset := 1536) (mip := 2), .hostRead out]))
  let pixels ← d.readBuffer out 0 1792
  check "copy inside rectangle" (pixels.extract 260 268 == floats [18, 19])
  check "copy outside rectangle" (pixels.extract 512 528 == floats [0, 26, 27, 0])
  check "mip 1 top" (pixels.extract 1024 1032 == floats [4.5, 4.75])
  check "mip 1 bottom" (pixels.extract 1280 1288 == floats [6.5, 6.75])
  check "mip 2" (pixels.extract 1536 1540 == floats [5.625])

def filteredImages (d : Device σ δ) : IO Unit := do
  let p ← d.createGraphicsPipeline filtered [.rgba8Unorm]
  let atlas ← d.createTexture { width := 2, height := 2, format := .r8Unorm, mips := 2, renderTarget := true }
  let src ← d.createBuffer (upload 512)
  let dst ← d.createBuffer (readback 512)
  let target ← d.createTexture { width := 1, height := 1, renderTarget := true }
  let data : ByteArray := ⟨(Array.range 512).map fun i => if i % 256 == 1 then 255 else 0⟩
  if h : (upload 512).InBounds 0 data.size then d.writeBuffer src data (_bounds := h)
  d.wait (← d.submit [.copyBufferToTexture src atlas, .copyTextureToBuffer atlas dst, .hostRead dst])
  let bytes ← d.readBuffer dst
  check "R8 padded rows" (bytes[0]! == 0 && bytes[1]! == 255 && bytes[256]! == 0 && bytes[257]! == 255)
  let linear : SamplerDesc := { minFilter := .linear, magFilter := .linear, mipFilter := .linear }
  let draw := fun (args : Args σ filtered.interface.bindings) =>
    Command.render 1 1 colors![.mk target .discard] [.draw p args 3]
  let all := draw (.allMips atlas (.sampler linear .nil))
  refuses "sampling an unwritten mip" "unwritten" do discard <| d.submit [all]
  d.wait (← d.submit [draw (.image atlas (.sampler linear .nil)),
    .copyTextureToBuffer target dst, .hostRead dst])
  let single ← d.readBuffer dst 0 4
  check "linear R8 coverage" (single[0]! >= 127 && single[0]! <= 128 && single[2]! == 0)
  d.wait (← d.submit [.render 1 1 colors![.mk atlas (.clear 1 0 0 1) (mip := 1)] [], all,
    .copyTextureToBuffer target dst, .hostRead dst])
  let pixel ← d.readBuffer dst 0 4
  check "fractional mip interpolation" (pixel[0]! >= 190 && pixel[0]! <= 192)
  let srgb ← d.createTexture { width := 1, height := 1, format := .bgra8Srgb }
  d.wait (← d.submit [.clearTexture srgb 0xff800000,
    draw (.image srgb (.sampler { addressU := .repeatMode, addressV := .repeatMode } .nil)),
    .copyTextureToBuffer target dst, .hostRead dst])
  let decoded ← d.readBuffer dst 0 4
  check "BGRA sRGB sampled and loaded" (decoded[0]! >= 54 && decoded[0]! <= 56 &&
    decoded[2]! >= 54 && decoded[2]! <= 56)

def packedBuffers (d : Device σ δ) : IO Unit := do
  let p ← d.createGraphicsPipeline packedTables [.rgba8Unorm]
  let table ← d.createBuffer { size := 512, memory := .upload, usage := Use.storageReadGraphics }
  let data := words ([0x3f800000] ++ List.replicate 64 0 ++ [0x3f800000] ++ List.replicate 62 0)
  if h : BufferDesc.InBounds _ 0 data.size then d.writeBuffer table data (_bounds := h)
  let target ← d.createTexture { width := 1, height := 1, renderTarget := true }
  let dst ← d.createBuffer (readback 256)
  let render := fun offset size => Command.render 1 1 colors![.mk target .discard]
    [.draw p (.range table 0 16 (.range table offset size .nil)) 3]
  refuses "storage range bounds" "outside buffer" do discard <| d.submit [render 512 16]
  refuses "storage range stride" "stride" do discard <| d.submit [render 256 12]
  refuses "storage range alignment" "alignment" do discard <| d.submit [render 1 16]
  d.wait (← d.submit [render 256 16, .copyTextureToBuffer target dst, .hostRead dst])
  check "two storage ranges in one draw" ((← d.readBuffer dst 0 4) == words [0xff00ffff])

def arrayBindings (d : Device σ δ) : IO Unit := do
  let p ← d.createGraphicsPipeline imageArray [.rgba8Unorm]
  let first ← d.createTexture { width := 1, height := 1, format := .r32Float }
  let second ← d.createTexture { width := 1, height := 1, format := .r32Float }
  let third ← d.createTexture { width := 1, height := 1, format := .r32Float }
  let target ← d.createTexture { width := 1, height := 1, renderTarget := true }
  let before ← d.createBuffer (readback 256)
  let after ← d.createBuffer (readback 256)
  let set : BindingSet σ imageArray.interface.bindings ←
    BindingSet.create (.image first (.image second .nil))
  let original ← set.snapshot
  discard <| d.submit [.clearTexture first 0x3f800000, .clearTexture second 0, .clearTexture third 0x3f800000,
    .render 1 1 colors![.mk target .discard] [.draw p original 3, .draw p original 3],
    .copyTextureToBuffer target before, .hostRead before]
  set.update (.image second (.image third .nil))
  d.destroyTexture first
  d.wait (← d.submit [.render 1 1 colors![.mk target .discard] [.draw p (← set.snapshot) 3],
    .copyTextureToBuffer target after, .hostRead after])
  check "array retains submitted bindings" ((← d.readBuffer before 0 4) == words [0xff0000ff])
  check "array uses updated bindings" ((← d.readBuffer after 0 4) == words [0xff00ff00])

def imageBindings (d : Device σ δ) : IO Unit := do
  let writer ← d.createComputePipeline writeImage
  let reader ← d.createGraphicsPipeline readImage [.rgba8Unorm]
  let image ← d.createTexture { width := 16, height := 16, format := .r32Float, storage := true, mips := 2 }
  let color ← d.createTexture { width := 8, height := 8, renderTarget := true }
  let dst ← d.createBuffer (readback 2048)
  d.wait (← d.submit [
    .dispatch writer (.image image .nil (mip := 1)) 1,
    .render 8 8 colors![.mk color (.clear 0 0 0 1)]
      [.draw reader (.image image .nil (mip := 1)) 3],
    .copyTextureToBuffer color dst, .hostRead dst])
  let pixels ← d.readBuffer dst
  check "storage image to fragment shader" ((List.range 64).all fun i =>
    texel pixels (i % 8) (i / 8) == [i.toUInt8, 0, 0, 255])
  refuses "neighboring mip still unwritten" "unwritten" do
    discard <| d.submit [.render 8 8 colors![.mk color .load] [.draw reader (.image image .nil) 3]]

def indirect (d : Device σ δ) : IO Unit := do
  let generate ← d.createComputePipeline makeArgs
  let records ← d.createBuffer { size := 96, usage := Use.storageWriteCS ||| Use.indirect }
  let indices ← d.createBuffer { size := 12, memory := .upload, usage := Use.indexBuffer }
  let short ← d.createBuffer { size := 8, memory := .upload, usage := Use.indexBuffer }
  let packed := words [0, 0x00020001]
  if h : BufferDesc.InBounds _ 0 packed.size then d.writeBuffer short packed (_bounds := h)
  let data := words [0, 1, 2]
  if h : BufferDesc.InBounds _ 0 data.size then d.writeBuffer indices data (_bounds := h)
  let computePipeline ← d.createComputePipeline accumulate
  let values ← d.createBuffer (storage 256)
  let result ← d.createBuffer (readback 256)
  let pipeline ← d.createGraphicsPipeline primitives [.rgba8Unorm]
  let target ← d.createTexture triangleTarget
  let dst ← d.createBuffer (readback 16384)
  let render := fun (draw : Draw σ [.rgba8Unorm]) =>
    Command.render 64 64 colors![.mk target (.clear 0 0 0 1)] [draw]
  let predicate ← d.createComputePipeline predicateDraw
  let record ← d.createBuffer predicateRecord
  let condition ← d.createBuffer (storage 8)
  let prepare := prepareConditionalDraw predicate condition record 3 (offset := 4)
  let conditional := Draw.drawIndirect pipeline bind![] (.mk record)
  refuses "unwritten predicate" "unwritten" do
    discard <| d.submit [prepare]
  for n in [0, 42] do
    let opposite : UInt32 := if n == 0 then 42 else 0
    d.wait (← d.submit [.fillBuffer condition opposite, .fillBuffer condition n 4 4, prepare, render conditional,
      .copyTextureToBuffer target dst, .hostRead dst])
    check s!"conditional draw {n}" (texel (← d.readBuffer dst) 24 40 ==
      [if n == 0 then 0 else 255, 0, 0, 255])
  refuses "conditional draw cannot initialize a discarded target" "unwritten" do
    discard <| d.submit [prepare, .render 64 64 colors![.mk target .discard] [conditional],
      .copyTextureToBuffer target dst]
  refuses "unwritten indirect record" "unwritten" do
    discard <| d.submit [render (.drawIndirect pipeline bind![] (.mk records))]
  d.wait (← d.submit [
    .dispatch generate bind![records := records] 1,
    .fillBuffer values 0,
    .dispatchIndirect computePipeline bind![values := values] (.mk records 48),
    .dispatchIndirect computePipeline bind![values := values] (.mk records 80),
    .copyBuffer values result 256, .hostRead result,
    render (.drawIndirect pipeline bind![] (.mk records)),
    .copyTextureToBuffer target dst, .hostRead dst])
  check "indirect dispatch and zero groups" ((← d.readBuffer result) == words (List.replicate 64 1))
  let unwritten ← d.createBuffer (storage 256)
  refuses "zero groups cannot initialize a buffer" "unwritten" do
    discard <| d.submit [
      .dispatchIndirect computePipeline bind![values := unwritten] (.mk records 80),
      .copyBuffer unwritten result 256]
  let image ← d.readBuffer dst
  check "GPU-generated triangle" (texel image 24 40 == [255, 0, 0, 255])
  for draw in [Draw.draw pipeline bind![] 3,
      .drawIndexed pipeline bind![] 3 (.mk indices .uint32),
      .drawIndexed pipeline bind![] 3 (.mk short .uint16 2),
      .drawIndexedIndirect pipeline bind![] (.mk indices .uint32) (.mk records 16)] do
    d.wait (← d.submit [render draw, .copyTextureToBuffer target dst, .hostRead dst])
    check "direct and indirect draw agree" ((← d.readBuffer dst) == image)
  d.wait (← d.submit [render (.drawIndirect pipeline bind![] (.mk records 64)),
    .copyTextureToBuffer target dst, .hostRead dst])
  check "zero vertices" (texel (← d.readBuffer dst) 24 40 == [0, 0, 0, 255])

def vertexInputs (d : Device σ δ) : IO Unit := do
  let mesh : VertexBufferLayout := { stride := 20, attributes := [⟨0, .float3, 0⟩, ⟨5, .float2, 12⟩] }
  let transforms : VertexBufferLayout := {
    stride := 20, rate := .instance, attributes := [⟨2, .float4, 0⟩, ⟨3, .unorm8x4, 16⟩] }
  let layouts := [mesh, transforms]
  check "stage-input semantics and locations" (meshShader.inputs.map
    (fun x => (x.location, x.semantic, x.semanticIndex)) ==
    [(0, "POSITION", 0), (5, "TEXCOORD", 0), (2, "TEXCOORD", 1), (3, "COLOR", 0)])
  let pipeline := fun (ls : List VertexBufferLayout) =>
    d.createGraphicsPipeline meshShader [.rgba8Unorm] (vertexLayouts := ls)
  refuses "missing vertex input" "missing vertex input at location 2" do discard <| pipeline [mesh]
  refuses "wrong vertex scalar" "format mismatch at location 0" do
    discard <| pipeline [{mesh with attributes := [⟨0, .uint3, 0⟩, ⟨5, .float2, 12⟩]}, transforms]
  refuses "attribute outside stride" "byte offset" do discard <| pipeline [{mesh with stride := 16}, transforms]
  refuses "duplicate vertex location" "duplicate vertex location 5" do
    discard <| pipeline [mesh, {transforms with attributes := [⟨5, .float2, 0⟩]}]
  let p ← pipeline layouts
  let strip ← d.createGraphicsPipeline meshShader [.rgba8Unorm] (topology := .triangleStrip) (vertexLayouts := layouts)
  let reference ← d.createGraphicsPipeline meshPull [.rgba8Unorm] (topology := .triangleStrip)
  let v ← d.createBuffer { size := 84, memory := .upload, usage := Use.vertexBuffer ||| Use.storageReadGraphics }
  let t ← d.createBuffer { size := 60, memory := .upload, usage := Use.vertexBuffer ||| Use.storageReadGraphics }
  let idx ← d.createBuffer { size := 32, memory := .upload, usage := Use.indexBuffer ||| Use.copySrc }
  let gpuIdx ← d.createBuffer { size := 24, usage := Use.indexBuffer ||| Use.copyDst }
  let shortIdx ← d.createBuffer { size := 12, memory := .upload, usage := Use.indexBuffer }
  d.writeBuffer shortIdx (words [0x00030001]) 8
  d.writeBuffer shortIdx (words [0x00010000])
  let record ← d.createBuffer { size := 16, memory := .upload, usage := Use.indirect }
  let positions := floats [99, -1,-1,0, 0,0, 1,-1,0, 1,0, -1,1,0, 0,1, 1,1,0, 1,1]
  let instances := words [0,0,0,0,0] ++ floats [0.5,1,-0.5,0] ++ words [0xffffffff] ++
    floats [0.5,1,0.5,0] ++ words [0xff0000ff]
  if h : BufferDesc.InBounds _ 0 positions.size then d.writeBuffer v positions (_bounds := h)
  if h : BufferDesc.InBounds _ 0 instances.size then d.writeBuffer t instances (_bounds := h)
  d.writeBuffer record (words [4,2,0,0])
  d.writeBuffer idx (words [999,1,2,3,3,2,4,999])
  let albedo ← d.createTexture { width := 2, height := 1 }
  let src ← d.createBuffer (upload 256)
  d.writeBuffer src (words [0xff0000ff, 0xff00ff00])
  let target ← d.createTexture { width := 4, height := 1, renderTarget := true }
  let dst ← d.createBuffer (readback 3072)
  let args : Args σ meshShader.interface.bindings := .image albedo (.sampler {} .nil)
  let pull : Args σ meshPull.interface.bindings :=
    .image albedo (.sampler {} (.named "packedMesh" v (.named "packedInstances" t .nil)))
  let buffers : List (VertexBuffer σ) := [.mk v 4, .mk t]
  let shifted : List (VertexBuffer σ) := [.mk v 4, .mk t 20]
  let render := fun (draw : Draw σ [.rgba8Unorm]) =>
    Command.render 4 1 colors![.mk target (.clear 0 0 1 1)] [draw]
  let indexed := fun (streams : List (VertexBuffer σ)) (base : Int) =>
    render (.drawIndexed p args 6 (.mk idx .uint32 4) 2 (baseVertex := base)
      (firstInstance := 1) (vertexBuffers := streams))
  refuses "missing vertex buffer" "buffer count mismatch" do
    discard <| d.submit [render (.draw strip args 4 2)]
  refuses "short packed vertex range" "stream 0" do
    discard <| d.submit [indexed [.mk v 4 (some 79), .mk t] (-1)]
  refuses "first instance exceeds range" "stream 1" do
    discard <| d.submit [indexed [.mk v 4, .mk t 20] (-1)]
  refuses "direct vertex start exceeds stream" "stream 0" do
    discard <| d.submit [render (.draw strip args 4 2 (vertexBuffers := buffers) (firstVertex := 1))]
  refuses "direct instance start exceeds stream" "stream 1" do
    discard <| d.submit [render (.draw strip args 4 2 (vertexBuffers := buffers) (firstInstance := 2))]
  refuses "negative final vertex" "base vertex moves an index" do
    discard <| d.submit [indexed buffers (-2)]
  refuses "GPU indices require bounds" "requires indexRange" do
    discard <| d.submit [render (.drawIndexed p args 6 (.mk gpuIdx .uint32) 2 (vertexBuffers := shifted))]
  refuses "indirect streams require bounds" "explicit bounds" do
    discard <| d.submit [render (.drawIndirect strip args (.mk record) (vertexBuffers := shifted))]
  let shortDraw := render (.drawIndexed p args 6 (.mk shortIdx .uint16) 2 (vertexBuffers := shifted))
  refuses "gap in a partial 16-bit index upload" "unwritten" do discard <| d.submit [shortDraw]
  d.writeBuffer shortIdx (words [0x00020002]) 4
  d.writeBuffer idx (words [5]) 24
  refuses "partial rewrite exceeds vertex range" "stream 0" do discard <| d.submit [indexed buffers (-1)]
  d.writeBuffer idx (words [4]) 24
  d.wait (← d.submit [
    .copyBufferToTexture src albedo,
    .copyBuffer idx gpuIdx 24 (srcOffset := 4),
    render (.draw reference pull 4 2), .copyTextureToBuffer target dst,
    indexed buffers (-1), .copyTextureToBuffer target dst 512,
    render (.draw strip args 4 2 (vertexBuffers := buffers) (firstInstance := 1)), .copyTextureToBuffer target dst 1024,
    render (.drawIndexed p args 6 (.mk gpuIdx .uint32) 2 (baseVertex := -1)
      (vertexBuffers := shifted) (indexRange := some ⟨1,4⟩)), .copyTextureToBuffer target dst 1536,
    render (.drawIndirect strip args (.mk record) (vertexBuffers := shifted) (bounds := some ⟨4,2⟩)),
    .copyTextureToBuffer target dst 2048, shortDraw, .copyTextureToBuffer target dst 2560, .hostRead dst])
  let expected ← d.readBuffer dst 0 16
  check "vertex pulling reference pixels" (expected == words [0xff0000ff, 0xff00ff00, 0xff0000ff, 0xff000000])
  for name in ["indexed", "direct", "GPU index", "indirect", "16-bit indexed"], i in [1:6] do
    if h : (readback 3072).InBounds (512 * i) 16 then
      check s!"{name} vertex inputs match vertex pulling" ((← d.readBuffer dst (512 * i) 16 (_bounds := h)) == expected)
    else throw (IO.userError "unexpected readback offset")

def descriptorSets (d : Device σ δ) : IO Unit := do
  check "logical set and binding coordinates"
    (multiSet.descriptors.map (fun x => (x.set, x.binding)) == [(0,0), (1,0), (1,1), (2,0)])
  if let .ok code := multiSet.code .metal then
    check "distinct Metal uniform slots" (code.slots[0]? != code.slots[1]?)
  if let .ok code := multiSet.code .dxil then
    check "DXIL slots and register spaces"
      (code.slots == [0, 0, 1, 0] && multiSet.descriptors.map (·.registerSpace) == [0, 1, 1, 2])
    let byRegister ← IO.ofExcept (hlslSet.code .dxil)
    check "register-only DXIL slots" (byRegister.slots == code.slots)
  check "register-only descriptor coordinates" (hlslSet.descriptors == multiSet.descriptors)
  let p ← d.createGraphicsPipeline multiSet [.rgba8Unorm]
  let registers ← d.createGraphicsPipeline hlslSet [.rgba8Unorm]
  let reference ← d.createGraphicsPipeline flatSet [.rgba8Unorm]
  let frameData ← d.createBuffer { size := 16, memory := .upload, usage := Use.uniformGraphics }
  let material ← d.createBuffer { size := 16, memory := .upload, usage := Use.uniformGraphics }
  d.writeBuffer frameData (words [0x3f000000, 0, 0, 0x3f800000])
  d.writeBuffer material (words [0, 0x3e800000, 0, 0])
  let albedo ← d.createTexture { width := 1, height := 1 }
  let target ← d.createTexture { width := 2, height := 1, renderTarget := true }
  let dst ← d.createBuffer (readback 1536)
  let args : Args σ multiSet.interface.bindings :=
    .named "frame" frameData (.named "material" material (.image albedo (.sampler {} .nil)))
  d.wait (← d.submit [
    .clearTexture albedo 0xff4080c0,
    .render 2 1 colors![.mk target (.clear 0 0 0 1)] [.draw reference args 3],
    .copyTextureToBuffer target dst,
    .render 2 1 colors![.mk target (.clear 0 0 0 1)] [.draw p args 3],
    .copyTextureToBuffer target dst 512,
    .render 2 1 colors![.mk target (.clear 0 0 0 1)] [.draw registers args 3],
    .copyTextureToBuffer target dst 1024, .hostRead dst])
  let image ← d.readBuffer dst 512 8
  check "register-only sets match explicit Vulkan bindings" (image == (← d.readBuffer dst 1024 8))
  check "three sets match one set and share the frame buffer across stages"
    (image == (← d.readBuffer dst 0 8) && image == words [0xff000000, 0xff202060])
  let compute ← d.createComputePipeline setsCompute
  let input ← d.createBuffer (storage 4)
  let output ← d.createBuffer (storage 4)
  -- Reuse frame slots with an empty descriptor set between the two live sets.
  for i in [:5] do
    d.wait (← d.submit [.fillBuffer input i.toUInt32,
      .dispatch compute bind![input := input, output := output] 1,
      .copyBuffer output dst 4, .hostRead dst])
    check "sparse compute descriptor sets" ((← d.readBuffer dst 0 4) == words [i.toUInt32 + 1])

def indexedOffsets (d : Device σ δ) : IO Unit := do
  let p ← d.createGraphicsPipeline offsetShader [.rgba8Unorm]
  let verts ← d.createBuffer { size := 48, memory := .upload, usage := Use.storageReadGraphics }
  let inst ← d.createBuffer { size := 96, memory := .upload, usage := Use.storageReadGraphics }
  let idx ← d.createBuffer { size := 24, memory := .upload, usage := Use.indexBuffer }
  let positions := floats [-1, -1, 0, -1, -0.5, 1, 0, -1, 1, -1, 0.5, 1]
  let instances := floats [0, 3, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 1]
  let indices := words [0, 1, 2, 3, 4, 5]
  if h : BufferDesc.InBounds _ 0 positions.size then d.writeBuffer verts positions (_bounds := h)
  if h : BufferDesc.InBounds _ 0 instances.size then d.writeBuffer inst instances (_bounds := h)
  if h : BufferDesc.InBounds _ 0 indices.size then d.writeBuffer idx indices (_bounds := h)
  let target ← d.createTexture { width := 2, height := 1, renderTarget := true }
  let dst ← d.createBuffer (readback 256)
  let args : Args σ offsetShader.interface.bindings := bind![vertex_positions := verts, instance_data := inst]
  let draw := fun (base : Int) (first : Nat) =>
    Draw.drawIndexed p args 3 (.mk idx .uint32) (baseVertex := base) (firstInstance := first)
  let pass := fun draws => Command.render 2 1 colors![.mk target (.clear 0 0 0 1)] draws
  for invalid in [draw (2 ^ 31) 1, draw (-(2 ^ 31) - 1) 1] do
    refuses "base vertex overflow" "signed 32" do discard <| d.submit [pass [invalid]]
  refuses "impossible uint16 base" "16-bit index negative" do
    discard <| d.submit [pass [.drawIndexed p args 3 (.mk idx .uint16) (baseVertex := -65536)]]
  refuses "first instance overflow" "instance range" do
    discard <| d.submit [pass [draw 0 (2 ^ 32)]]
  refuses "last instance overflow" "instance range" do
    discard <| d.submit [pass [.drawIndexed p args 3 (.mk idx .uint32) 2 (firstInstance := 2 ^ 32 - 1)]]
  refuses "direct vertex start overflow" "vertex range" do
    discard <| d.submit [pass [.draw p args 3 (firstVertex := 2 ^ 32 - 2)]]
  refuses "direct instance start overflow" "instance range" do
    discard <| d.submit [pass [.draw p args 3 2 (firstInstance := 2 ^ 32 - 1)]]
  d.wait (← d.submit [pass [
    .draw p args 3 (firstInstance := 1), .draw p args 3 (firstVertex := 3) (firstInstance := 2)],
    .copyTextureToBuffer target dst, .hostRead dst])
  check "direct draws use absolute vertex and instance starts"
    ((← d.readBuffer dst 0 8) == words [0xff0000ff, 0xff00ff00])
  d.wait (← d.submit [pass [draw 0 1, draw 3 2], .copyTextureToBuffer target dst, .hostRead dst])
  check "shared local indices and absolute instance starts"
    ((← d.readBuffer dst 0 8) == words [0xff0000ff, 0xff00ff00])
  d.wait (← d.submit [pass [.drawIndexed p args 3 (.mk idx .uint32 12) (baseVertex := -3)
    (firstInstance := 2), draw 3 1], .copyTextureToBuffer target dst, .hostRead dst])
  check "negative base vertex and swapped instance colors"
    ((← d.readBuffer dst 0 8) == words [0xff00ff00, 0xff0000ff])

def drawPrimitives (d : Device σ δ) : IO Unit := do
  let target ← d.createTexture triangleTarget
  let dst ← d.createBuffer (readback 16384)
  refuses "wireframe with lines" "wireframe requires" do
    discard <| d.createGraphicsPipeline primitives [.rgba8Unorm] (topology := .lineList) (wireframe := true)
  for topology in [PrimitiveTopology.pointList, .lineList, .lineStrip, .triangleStrip, .triangleList] do
    let wire := topology == .triangleList
    let pipeline? ← try
      let shader := if topology == .pointList then points else primitives
      pure (some (← d.createGraphicsPipeline shader [.rgba8Unorm] (topology := topology) (wireframe := wire)))
    catch e =>
      if wire && e.toString.contains "requires fillModeNonSolid" then pure none else throw e
    let some pipeline := pipeline? | continue
    d.wait (← d.submit [
      .render 64 64 colors![.mk target (.clear 0 0 0 1)] [.draw pipeline bind![] 3],
      .copyTextureToBuffer target dst, .hostRead dst])
    let image ← d.readBuffer dst
    let red (x y : Nat) := texel image x y == [255, 0, 0, 255]
    check s!"{repr topology} outside" (!red 0 0)
    check s!"{repr topology} interior" (red 24 40 == (topology == .triangleStrip))
    if topology == .pointList then
      check "point centers" (red 16 48 && red 48 48 && red 16 16 && !red 24 48)
    else
      check s!"{repr topology} horizontal edge" (red 24 48 || red 24 47)
    d.destroyGraphicsPipeline pipeline

/-- Two targets, one of them mip 1 of layer 1, filled by one draw. -/
def drawPair (d : Device σ δ) : IO Unit := do
  let pipeline ← d.createGraphicsPipeline pair [.rgba8Unorm, .bgra8Unorm]
  let first ← d.createTexture triangleTarget
  let second ← d.createTexture
    { format := .bgra8Unorm, width := 128, height := 128, mips := 2, layers := 2, renderTarget := true }
  let dst ← d.createBuffer (readback 32768)
  d.wait (← d.submit
    [.render 64 64 colors![.mk first .discard, .mk second .discard (mip := 1) (layer := 1)]
      [.draw pipeline bind![] 3],
     .copyTextureToBuffer first dst,
     .copyTextureToBuffer second dst (offset := 16384) (mip := 1) (layer := 1),
     .hostRead dst])
  let image ← d.readBuffer dst
  let filled (offset : Nat) (color : List UInt8) :=
    image.extract offset (offset + 16384) == ⟨((List.replicate 4096 color).flatten).toArray⟩
  check "two color targets" (filled 0 [255, 0, 0, 255] && filled 16384 [0, 255, 0, 255])
  refuses "one texture as two targets" "conflicting access" do
    let twice ← d.createGraphicsPipeline pair [.rgba8Unorm, .rgba8Unorm]
    discard <| d.submit
      [.render 64 64 colors![.mk first .discard, .mk first .discard] [.draw twice bind![] 3]]

def misuse (d : Device σ δ) : IO Unit := do
  let src ← d.createBuffer (upload 256)
  let dst ← d.createBuffer (readback 256)
  let both ← d.createBuffer { size := 256, usage := Use.copySrc ||| Use.copyDst }
  refuses "copy within one buffer" "conflicting access" do
    discard <| d.submit [.copyBuffer both both 128 (dstOffset := 128)]
  let pipeline ← d.createComputePipeline scale
  let shared ← d.createBuffer { size := 256, usage := Use.uniformCS ||| (storage 256).usage }
  refuses "one buffer as input and output" "conflicting access" do
    discard <| d.submit
      [.dispatch pipeline bind![params := shared, input := shared, output := shared] 1]
  let data := pattern 256 4
  if h : (upload 256).InBounds 0 data.size then d.writeBuffer src data (_bounds := h)
  d.wait (← d.submit [.copyBuffer src dst 256])
  refuses "read without a hostRead command" "hostRead" do discard <| d.readBuffer dst
  d.wait (← d.submit [.hostRead dst])
  discard <| d.readBuffer dst
  d.destroyBuffer src
  refuses "use of a destroyed buffer" "stale handle" do
    discard <| d.submit [.copyBuffer src dst 256]
  refuses "second destruction" "stale handle" do d.destroyBuffer src
  -- The new buffer reuses the slot. The old handle must still not resolve.
  let _reused ← d.createBuffer (upload 256)
  refuses "use of a destroyed buffer whose slot is in use again" "stale handle" do
    discard <| d.submit [.copyBuffer src dst 256]

/-- Nothing may read what nothing has written. Each refusal leaves the device as it was. -/
def leftovers (d : Device σ δ) : IO Unit := do
  let src ← d.createBuffer (upload 16384)
  let mid ← d.createBuffer (storage 16384)
  let dst ← d.createBuffer (readback 16384)
  let target ← d.createTexture { triangleTarget with mips := 2 }
  let layerReadback ← d.createBuffer (readback 16384)
  let layered ← d.createTexture { triangleTarget with layers := 2 }
  d.wait (← d.submit [
    .render 64 64 colors![.mk layered (.clear 1 0 0 1) (layer := 1)] [],
    .render 64 64 colors![.mk layered (.clear 0 1 0 1) (store := .discard)] []])
  refuses "load after store discard" "unwritten" do
    discard <| d.submit [.render 64 64 colors![.mk layered .load] []]
  refuses "load still needs contents before discard" "unwritten" do
    discard <| d.submit [.render 64 64 colors![.mk layered .load (store := .discard)] []]
  d.wait (← d.submit [.render 64 64 colors![.mk layered .load (layer := 1)] [],
    .copyTextureToBuffer layered layerReadback (layer := 1), .hostRead layerReadback])
  check "store discard preserves adjacent layer" ((← d.readBuffer layerReadback) == words (List.replicate 4096 0xff0000ff))
  refuses "a copy from a new buffer" "command 1 of the submission reads a buffer" do
    discard <| d.submit [.copyBuffer src dst 256]
  refuses "a CPU read of a new buffer" "unwritten" do discard <| d.readBuffer dst
  let partialSrc ← d.createBuffer (upload 256)
  let partialDst ← d.createBuffer (readback 256)
  d.writeBuffer partialSrc ⟨#[1, 2, 3, 4]⟩ (_bounds := ⟨by decide⟩)
  refuses "a copy past a partial CPU write" "unwritten" do
    discard <| d.submit [.copyBuffer partialSrc partialDst 256]
  d.wait (← d.submit [.copyBuffer partialSrc partialDst 4, .hostRead partialDst])
  refuses "a full CPU read after a partial copy" "unwritten" do
    discard <| d.readBuffer partialDst
  check "a partial CPU read matches the copied range"
    ((← d.readBuffer partialDst 0 4) == ⟨#[1, 2, 3, 4]⟩)
  let partialUniform ← d.createBuffer { size := 8, memory := .upload, usage := Use.uniformCS }
  d.writeBuffer partialUniform (words [3]) (_bounds := ⟨by decide⟩)
  refuses "a copy from a new texture" "reads mip 0 of layer 0 of a texture" do
    discard <| d.submit [.copyTextureToBuffer target dst]
  refuses "a pass that loads a new target" "unwritten" do
    discard <| d.submit [.render 64 64 colors![.mk target .load] []]
  refuses "a pass that discards its target and draws nothing" "command 2" do
    discard <| d.submit
      [.render 64 64 colors![.mk target .discard] [], .copyTextureToBuffer target dst]
  let pipeline ← d.createComputePipeline scale
  let params ← d.createBuffer { size := 8, memory := .upload, usage := Use.uniformCS }
  let factor := words [3, 7]
  if h : BufferDesc.InBounds _ 0 factor.size then d.writeBuffer params factor (_bounds := h)
  let other ← d.createBuffer (storage 256)
  refuses "a shader that reads a new buffer" "command 1 of the submission reads a buffer" do
    discard <| d.submit
      [.dispatch pipeline bind![params := params, input := mid, output := other] 1]
  refuses "a shader that reads a partially written uniform buffer" "unwritten" do
    discard <| d.submit
      [.fillBuffer other 0,
       .dispatch pipeline bind![params := partialUniform, input := other, output := mid] 1]
  let data := pattern 16384 3
  if h : (upload 16384).InBounds 0 data.size then d.writeBuffer src data (_bounds := h)
  d.wait (← d.submit [.copyBufferToTexture src target, .copyTextureToBuffer target dst, .hostRead dst])
  check "the same reads after a write" ((← d.readBuffer dst) == data)
  refuses "a copy from another mip level" "reads mip 1 of layer 0 of a texture" do
    discard <| d.submit [.copyTextureToBuffer target dst (mip := 1)]

/-- Draw frames until one goes through. A window that has just changed may take a few tries. -/
def frameNow {τ ω : Type} {format : Format} (d : Device σ δ) (window : Window ω) (s : Swapchain σ τ format)
    (act : Frame σ format → IO (List (Command σ))) : IO Point := do
  for _ in [0:200] do
    discard window.poll
    if let some point ← d.frame s act then return point
    IO.sleep 5
  throw (IO.userError "FAILED: no frame went through")

/-- Fill the window and read the image back. Returns its size, and whether every texel is right. -/
def filledFrame {τ ω : Type} (d : Device σ δ) (window : Window ω) (s : Swapchain σ τ .bgra8Unorm)
    (red green blue : Bool) : IO ((Nat × Nat) × Bool) := do
  let level (on : Bool) : Float := if on then 1 else 0
  let byte (on : Bool) : UInt8 := if on then 255 else 0
  let result ← IO.mkRef ((0, 0), pure false)
  let point ← frameNow d window s fun f => do
    let desc := frameDesc .bgra8Unorm f.width f.height
    let size := desc.copySize 0
    -- The size of the window is known only here, so the bounds are tested here.
    if hv : (readback size).Valid then
      let dst ← d.createBuffer (readback size) hv
      if hp : TexturePlacement (readback size) desc 0 0 0 then
        result.set ((f.width, f.height), do
          let image ← d.readBuffer dst 0 size ⟨by simp [readback]⟩ rfl
          let row := ByteArray.mk
            ((List.replicate f.width [byte blue, byte green, byte red, 255]).flatten).toArray
          return (List.range f.height).all fun y =>
            image.extract (y * desc.rowPitch 0) (y * desc.rowPitch 0 + 4 * f.width) == row)
        return [
          .render f.width f.height colors![f.target (.clear (level red) (level green) (level blue) 1)] [],
          .copyTextureToBuffer f.image dst (placement := hp) (usage := by simp [BufferDesc.Allows, readback]; decide),
          .hostRead dst (memory := rfl) (usage := by simp [BufferDesc.Allows, readback]; decide)]
    return []
  d.wait point
  let (size, read) ← result.get
  return (size, ← read)

def inWindow (d : Device σ δ) : IO Unit :=
  withWindow "LRHI smoke test" 320 200 fun window => do
    d.withSwapchain window .bgra8Unorm fun s => do
      let (size, ok) ← filledFrame d window s true false false
      check s!"a frame of {size.1}x{size.2}" (ok && size == (← window.size))
      -- More frames than there are images and command buffers.
      let mut all := true
      for i in [0:12] do
        all := all && (← filledFrame d window s (i % 2 == 0) (i % 3 == 0) true).2
      check "12 more frames" all
      for _ in [0:60] do
        discard <| frameNow d window s fun f => return [
          .render f.width f.height colors![f.target (.clear 0 0 0 1)] []]
      check "60 frames without waiting" (← filledFrame d window s true true true).2
      for (width, height) in [(200, 300), (640, 360)] do
        window.resize width height
        let mut size := (0, 0)
        let mut ok := false
        for _ in [0:200] do
          (size, ok) ← filledFrame d window s false true false
          if size == (width, height) then break
          IO.sleep 5
        check s!"a frame after resizing to {width}x{height}" (ok && size == (width, height))
      refuses "a frame that throws" "on purpose" do
        discard <| frameNow d window s fun _ => throw (IO.userError "on purpose")
      check "the frame after it" (← filledFrame d window s true true false).2
      let point ← frameNow d window s fun _ => return []
      d.wait point
      check "a frame without commands" true
      let kept ← IO.mkRef none
      discard <| frameNow d window s fun f => do
        kept.set (some f)
        return [.render f.width f.height colors![f.target .discard] []]
      let some old ← kept.get | throw (IO.userError "FAILED: no frame was kept")
      let draw := .render old.width old.height colors![old.target .discard] []
      refuses "an image after its frame" "stale handle" do discard <| d.submit [draw]
      refuses "an image of an earlier frame" "stale handle" do
        discard <| frameNow d window s fun _ => return [draw]
      refuses "an image outside of its commands" "only by the commands of that frame" do
        discard <| frameNow d window s fun f => do
          discard <| d.submit [.render f.width f.height colors![f.target .discard] []]
          return []
      refuses "a frame that loads its image" "unwritten" do
        discard <| frameNow d window s fun f => return [
          .render f.width f.height colors![f.target .load] []]
      refuses "destroying an image of a window" "destroying the image" do
        discard <| frameNow d window s fun f => do d.destroyTexture f.image; return []
      refuses "a frame inside a frame" "inside another frame" do
        discard <| frameNow d window s fun _ => do discard <| d.frame s fun _ => return []; return []
      check "a frame after all that" (← filledFrame d window s false true true).2
    let support := (← d.surfaceCapabilities window).find? (·.format == .bgra8Unorm)
    let viewFormat := support.bind (·.viewFormat)
    d.withSwapchain window .bgra8Unorm (viewFormat := viewFormat) fun s => do
      d.wait (← frameNow d window s fun f => do
        if viewFormat == some .bgra8Srgb then
          return [.render f.width f.height colors![f.view .bgra8Srgb (.clear 0.5 0 0 1)] [],
                  .render f.width f.height colors![f.target .load] []]
        return [.render f.width f.height colors![f.target (.clear 1 1 1 1)] []])
      check "a second swapchain for the same window" true

/-- Inject a terminal wait error on an idle device so teardown can be checked safely. -/
def deviceLoss (δ : Type) [real : Backend δ] (options : DeviceOptions) : IO Unit := do
  let destroyed ← IO.mkRef 0
  let calls ← IO.mkRef 0
  let closed ← IO.mkRef false
  let reason := "LRHI device lost: injected wait failure"
  let injected : Backend δ := { real with
    wait := fun _ _ => do calls.modify (· + 1); throw (IO.userError reason)
    destroyBuffer := fun dev b => do
      destroyed.modify (· + 1)
      real.destroyBuffer dev b
    close := fun dev => do real.close dev; closed.set true }
  letI : Backend δ := injected
  withDevice δ options fun d => do
    let b ← d.createBuffer (upload 256)
    refuses "injected loss" reason (d.wait 0)
    refuses "wait after loss" reason (d.wait 0)
    refuses "create after loss" reason do discard <| d.createBuffer (upload 256)
    refuses "submit after loss" reason do discard <| d.submit []
    refuses "destroy after loss" reason (d.destroyBuffer b)
    check "first fault retained" ((← d.faultReport) == some ⟨reason, 0⟩)
    check "no partial destruction" ((← destroyed.get) == 0)
  check "lost device cleaned up once" ((← calls.get) == 1 && (← destroyed.get) == 1 && (← closed.get))
  closed.set false
  refuses "loss first observed during close" reason do
    @withDevice Unit δ injected options fun _ => pure ()
  check "cleanup after final wait failure" (← closed.get)

def run (δ : Type) [Backend δ] (options : DeviceOptions) (window perStep : Bool) : IO Unit := do
  let adapters ← enumerateAdapters δ
  check "enumerated adapters" (!adapters.isEmpty)
  let fake : Backend δ := { (inferInstance : Backend δ) with enumerate := pure #["GPU", "GPU"] }
  let candidates ← @enumerateAdapters δ fake
  check "duplicate adapter names retain distinct indices" (candidates.map (·.index) == #[1, 2])
  refuses "conflicting WARP selector" "either WARP" do
    withDevice D3D12.Device { forceWarp := true, adapterIndex := 1 } fun _ => pure ()
  refuses "WARP on Metal" "WARP requires" do
    withDevice Metal.Device { forceWarp := true } fun _ => pure ()
  refuses "unknown adapter" "requested adapter" do
    withDevice δ { options with adapterIndex := 0xffffffff, forceWarp := false } fun _ => pure ()
  refuses "unsupported storage format" "required storage format" do
    withDevice δ { options with requiredStorageFormats := [.bc1RgbaUnorm] } fun _ => pure ()
  deviceLoss δ options
  timestampStates δ options
  withDevice δ { options with suballocate := true, frames := 2 } fun d => do
    optimizedClears d
    bufferRoundTrip d
    textureRoundTrip d
    compute d
    check "resources placed in shared heaps" (!(← d.state.get).placements.isEmpty)
    d.wait (← d.submit [])
    checkValidation d options
  withDevice δ options fun d => do
    optimizedClears d
    if perStep then d.setGrouping .perStep
    let name ← d.adapterName
    IO.println s!"adapter: {name}"
    let caps ← d.capabilities
    check "adapter limits" (caps.maxTextureExtent >= 64 && caps.maxViewports > 0)
    check "render sample counts" ((← d.formatProperties .rgba8Unorm).renderSamples.contains 4)
    check "storage format query" (← d.formatProperties .r32Float).storage
    check "compressed textures cannot render" (← d.formatProperties .bc1RgbaUnorm).renderSamples.isEmpty
    if let some adapter := adapters.find? (fun a => a.name == name && !options.forceWarp) then
      withDevice δ { options with adapterIndex := adapter.index } fun selected => do
        check "explicit adapter selection" ((← selected.adapterName) == name)
    refuses "unmatched debug group" "unmatched endDebugGroup" do
      discard <| d.submit [.endDebugGroup]
    refuses "unclosed debug group" "unclosed debug group" do
      discard <| d.submit [.beginDebugGroup "frame", .beginDebugGroup "nested", .endDebugGroup]
    refuses "empty debug marker" "invalid debug label" do
      discard <| d.submit [.debugMarker ""]
    let marked ← d.createBuffer (storage 4)
    d.wait (← d.submit [.beginDebugGroup "frame", .debugMarker "prepare", .beginDebugGroup "upload",
      .fillBuffer marked 1, .endDebugGroup, .endDebugGroup])
    discard <| d.diagnostics .info
    discard <| d.diagnostics .warning
    check "nested GPU debug groups" (← d.diagnostics .error).isEmpty
    fills d
    mappedRanges d
    bufferRoundTrip d
    textureRoundTrip d
    destroyInFlight d
    compute d
    accumulation d
    overwriteAfterRead d
    drawTriangle d
    drawPrimitives d
    multisampling d
    specializationValues d
    drawStreams d
    captureTest d
    feedbackTest d
    viewTests d
    colorViews d
    scalarScale d
    aliasLifetimes d
    stencilPasses d
    rateTest d
    depthPasses d
    shadowPasses d
    faceCulling d
    blending d
    pushValues d
    formatTransfers d
    textureRegions d
    atlasUploads d
    filteredImages d
    packedBuffers d
    arrayBindings d
    imageBindings d
    indirect d
    indexedOffsets d
    vertexInputs d
    descriptorSets d
    drawPair d
    misuse d
    leftovers d
    if window then inWindow d
    checkValidation d options

def rasterStages (d : Device σ Vulkan.Device) : IO Unit := IO.FS.withTempDir fun dir => do
  let compiler := (← IO.getEnv "SLANGC").getD "slangc"
  let source := dir / "stages.slang"
  IO.FS.writeFile source (include_str "shaders/stages.slang")
  let compile := fun (name : String) => do
    let path := dir / (name ++ ".spv")
    discard <| IO.Process.run { cmd := compiler, args := #[source.toString,
      "-target", "spirv", "-entry", name ++ "Main", "-o", path.toString] }
    IO.FS.readBinFile path
  let vs ← compile "vertex"
  let ps ← compile "pixel"
  let gs ← compile "geometry"
  let hs ← compile "hull"
  let ds ← compile "domain"
  let shader : GraphicsShader { bindings := [], colors := 1 } :=
    { vertexEntry := "main", fragmentEntry := "main", valid := by decide
      code := fun _ => .ok ⟨vs, ps, []⟩ }
  let build := fun stages => d.createGraphicsPipeline shader [.rgba8Unorm] (stages := stages)
  refuses "missing domain" "missing tessellation" do discard <| build { hull := hs, points := 3 }
  refuses "missing hull" "missing tessellation" do discard <| build { domain := ds, points := 3 }
  refuses "swapped tessellation" "incompatible position" do
    discard <| build { hull := ds, domain := hs, points := 3 }
  refuses "bad patch size" "incompatible position" do discard <| build { hull := hs, domain := ds, points := 4 }
  refuses "bad geometry" "incompatible position" do discard <| build { geometry := hs }
  let target ← d.createTexture triangleTarget
  let dst ← d.createBuffer (readback 16384)
  for geometry in [true,false] do
    let p ← build (if geometry then { geometry := gs } else { hull := hs, domain := ds, points := 3 })
    d.wait (← d.submit [.render 64 64 colors![.mk target (.clear 0 0 0 1)] [.draw p bind![] 3],
      .copyTextureToBuffer target dst, .hostRead dst])
    let data ← d.readBuffer dst
    check "amplified or curved coverage" ((texel data 32 32)[0]! == (if geometry then 0 else 255) &&
      (!geometry || ((texel data 16 32)[0]! == 255 && (texel data 48 32)[0]! == 255)))
    unless geometry do
      -- The subdivided bottom edge rises eight pixels at its midpoint.
      -- A plain triangle or an unsubdivided patch would fill both samples.
      check "curved tessellated edge" ((texel data 32 60)[0]! == 0 &&
        (texel data 32 54)[0]! == 255 && (texel data 6 60)[0]! == 255)

def passQueries (d : Device σ D3D12.Device) : IO Unit := do
  let p ← d.createGraphicsPipeline pushGraphics [.rgba8Unorm]
  let color ← d.createTexture { width := 4, height := 4, renderTarget := true }
  let draw := Draw.draw p (.push [0x3f800000, 0, 0, 0x3f800000] .nil) 3
  let pass := fun items => Command.render 4 4 colors![.mk color (.clear 0 0 0 1)] items
  for i in [:10] do
    let point ← d.submit [pass (if i % 2 == 0 then [draw] else []), pass []]
    let early ← D3D12.passStatistics d.native point 0
    d.wait point
    let some a ← D3D12.passStatistics d.native point 0 | throw (IO.userError "pending after wait")
    let some b ← D3D12.passStatistics d.native point 1 | throw (IO.userError "missing second pass")
    check "pass queries" (early.all (· == a) && a.startNs ≤ a.endNs && b.startNs ≤ b.endNs &&
      b.visibleSamples == 0 && b.vertices == 0 && a.vertices == (if i % 2 == 0 then 3 else 0) &&
      (a.visibleSamples > 0) == (i % 2 == 0))

set_option maxHeartbeats 600000 in
def main (args : List String) : IO UInt32 := do
  let options : DeviceOptions :=
    { validation := args.contains "--validation", allowSoftware := args.contains "--software", forceWarp := args.contains "--warp" }
  let window := args.contains "--window"
  let perStep := args.contains "--per-step"
  match args.head? with
  | some "vulkan" =>
    if args.contains "--stages" then withDevice Vulkan.Device options fun d => do
      rasterStages d
      checkValidation d options
    run Vulkan.Device options window perStep
    return 0
  | some "d3d12" =>
    withDevice D3D12.Device { options with timing := true } fun d => do
      passQueries d
      checkValidation d options
    run D3D12.Device options window perStep
    return 0
  | some "metal" =>
    withDevice Metal.Device { options with timing := true } fun d => do
      if perStep then d.setGrouping .perStep
      metalLibraries d
      passTimestamps d
      checkValidation d options
    run Metal.Device options window perStep
    return 0
  | _ =>
    IO.eprintln "usage: smoke <vulkan|d3d12|metal> [--software] [--warp] [--validation] [--window] [--per-step] [--stages]"
    return 2
