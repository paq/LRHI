module

public meta import LRHI.Core.Heap
public meta import LRHI.Core.Merge
public meta import LRHI.Command
public meta import LRHI.Core.Exact
public meta import LRHI.Core.Needed
public meta import LRHI.Core.Queues
public meta import LRHI.Core.Slots
public meta import LRHI.Input
public import Coverage
public meta import Coverage
public meta import Lean
public import LRHI
public import LRHI.Predication
public meta import LRHI.Device
public meta import LRHI.Core.Contents
public meta import LRHI.Core.Batch
public meta import LRHI.Backend.D3D12
public meta import LRHI.Slang
public meta import LRHI.MetalLayout

/-! # Compile-time tests -/

public section

open LRHI

example : Format.rgba8Srgb.presentable = true := by decide

-- A runtime-loaded stage can omit the first buffer and retain its own input attributes.
#guard (Slang.metalLayout [⟨"a", .readStorage, 4, .graphics, 0⟩, ⟨"b", .readStorage, 4, .graphics, 0⟩]
  [⟨0, 0, 0⟩, ⟨2, 0, 2⟩] "float2 position [[attribute(0)]]; uint *b_1 [[buffer(0)]]".toUTF8).toOption ==
  some ("float2 position [[attribute(0)]]; uint *b_1 [[buffer(1)]]".toUTF8, [0, 1])
#guard (Slang.metalLayout [] [⟨1, 0, 1⟩] ByteArray.empty).toOption.isNone
#guard (Slang.metalLayout [] [] "original".toUTF8).toOption == some ("original".toUTF8, [])

#guard (ValidationReport.mk .unsupported 0).errorCount? == none
#guard (ValidationReport.mk .notRequested 0).errorCount? == none
#guard (ValidationReport.mk .incomplete 0).errorCount? == none
#guard (ValidationReport.mk (.supported ⟨4, 3, 0⟩) 0).errorCount? == some 0
#guard (ValidationReport.mk (.supported ⟨4, 3, 2⟩) 1).errorCount? == some 3
#guard (ValidationReport.decode #[3, 4, 3, 2, 1]).toOption == some ⟨.supported ⟨4, 3, 2⟩, 1⟩
#guard (ValidationReport.decode #[1, 0, 0, 0, 2]).toOption == some ⟨.unsupported, 2⟩
#guard (ValidationReport.decode #[5, 0, 0, 0, 0]).toOption.isNone
#guard (ValidationReport.decode #[]).toOption.isNone

#guard PassTimestamp.fromTicks #[⟨"phase", 0, 1⟩] 3 #[100, 102] == .ready #[⟨"phase", 100, 102⟩]
#guard PassTimestamp.fromTicks #[⟨"phase", 0, 1⟩] 3 #[100, 90] == .unavailable
#guard PassTiming.fromTicks #[⟨"phase", 0, 1⟩] 3 #[100, 102] == .ready #[⟨"phase", 0, 666666667⟩]
#guard PassTiming.fromTicks #[⟨"phase", 0, 1⟩] 0 #[1, 2] == .unavailable
#guard PassTiming.fromTicks #[⟨"phase", 0, 1⟩] 1 #[0, 2] == .unavailable
#guard PassTiming.fromTicks #[⟨"phase", 0, 1⟩] 1 #[2, 1] == .unavailable
#guard PassTiming.fromTicks #[⟨"phase", 0, 1⟩] 1 #[1] == .unavailable
#guard PassTiming.fromTicks #[⟨"phase", 0, 2⟩] 1 #[1, 2] == .unavailable
#guard Device.submissionStatus 0 0 0 == .complete
#guard Device.submissionStatus 3 2 2 == .complete
#guard Device.submissionStatus 3 2 3 == .pending
#guard Device.submissionStatus 3 2 4 == .notSubmitted

#guard BlendMode.straightSourceOver.code == (BlendMode.factors .srcAlpha .oneMinusSrcAlpha .one .oneMinusSrcAlpha).code
#guard BlendMode.additive.code == (BlendMode.factors .one .one .zero .one).code
#guard (BlendMode.factors .zero .zero .zero .zero).code != BlendMode.disabled.code
#guard (BlendMode.factors .dstAlpha .zero .one .zero).readsDestination
#guard !(BlendMode.factors .srcAlpha .zero .one .zero).readsDestination

section Typing

variable {σ τ : Type}
  (small : Buffer σ { size := 256, usage := Use.copySrc })
  (large : Buffer σ { size := 1024, memory := .readback, usage := Use.copyDst ||| Use.hostRead })
  (foreign : Buffer τ { size := 1024, usage := Use.copyDst })
  (texture : Texture σ { width := 64, height := 64 })

variable (depthImage : Texture σ { width := 8, height := 8, format := .d32Float })
example : DepthTarget σ 8 8 := .mk depthImage (.clear 1)
#check_failure (DepthTarget.mk (width := 4) (height := 8) depthImage .load)
#check_failure (DepthTarget.mk (width := 64) (height := 64) texture .load)

variable (records : Buffer σ { size := 20, usage := Use.indirect })
  (indices : Buffer σ { size := 6, usage := Use.indexBuffer })
section
variable (predicate : ComputePipeline σ predicateDraw.interface)
  (condition : Buffer σ { size := 8, usage := Use.storageReadCS })
  (record : Buffer σ predicateRecord)
example : Command σ := prepareConditionalDraw predicate condition record 3 (offset := 4)
#check_failure (prepareConditionalDraw predicate small record 3)
#check_failure (prepareConditionalDraw predicate condition record 3 (offset := 2))
#check_failure (prepareConditionalDraw predicate condition record 3 (offset := 8))
end

example : IndirectArgs σ 16 := .mk records 4
example : IndexBuffer σ 3 := .mk indices .uint16
variable (positions : Buffer σ { size := 80, usage := Use.vertexBuffer })
example : VertexBuffer σ := .mk positions
#check_failure (VertexBuffer.mk indices)
#check_failure (VertexBuffer.mk small)
#check_failure (VertexBuffer.mk positions : VertexBuffer τ)
#check_failure (IndirectArgs.mk (bytes := 16) records 1)
#check_failure (IndirectArgs.mk (bytes := 20) records 4)
#check_failure (IndirectArgs.mk (bytes := 12) small)
#check_failure (IndexBuffer.mk (count := 3) indices .uint32)
#check_failure (IndexBuffer.mk (count := 1) indices .uint16 1)

private def inlineParam : Binding := ⟨"params", .pushConstants, 8, .compute, 0⟩
example : Args σ [inlineParam] := .push [1, 2] .nil
#check_failure (Args.push (b := inlineParam) [1] .nil)
example : ({ inlineParam with minSize := 132 }).fits = false := by decide

private def storageParam : Binding := ⟨"target", .storageImage, 1, .compute, 0⟩
variable (image : Texture σ { width := 8, height := 8, format := .r32Float, storage := true })
  (readOnlyImage : Texture σ { width := 8, height := 8, format := .r32Float })
  (wrongFormat : Texture σ { width := 8, height := 8, storage := true })
example : Args σ [storageParam] := .image image .nil
#check_failure (Args.image (b := storageParam) image .nil (mip := 1))
#check_failure (Args.image (b := storageParam) wrongFormat .nil)
#check_failure (Args.image (b := storageParam) readOnlyImage .nil)

private def patch : TextureUpload := { width := 3, height := 1, rowPitch := 256 }
example : Command σ := .copyBufferToTextureRegion small texture patch
#check_failure (Command.copyBufferToTextureRegion small texture { patch with origin := { x := 62 } })
#check_failure (Command.copyBufferToTextureRegion small texture { patch with origin := { y := 64 } })
#check_failure (Command.copyBufferToTextureRegion small texture { patch with origin := { mip := 1 } })
#check_failure (Command.copyBufferToTextureRegion small texture { patch with origin := { layer := 1 } })
#check_failure (Command.copyBufferToTextureRegion small texture { patch with offset := 4 })
#check_failure (Command.copyBufferToTextureRegion small texture { patch with rowPitch := 12 })
#check_failure (Command.copyBufferToTextureRegion small texture { patch with height := 2 })
#check_failure (Command.copyBufferToTextureRegion small depthImage patch)
#check_failure (Command.copyBufferToTextureRegion large texture patch)
#guard !({ patch with width := 65 } : TextureUpload).valid
  { size := 512, usage := Use.copySrc } { width := 128, height := 1 }

#check_failure (Command.copyTexture texture texture 65 1)
#check_failure (Command.copyTexture texture texture 32 32 {} { x := 33 })
#check_failure (Command.copyTexture texture image 1 1)

private def ms : TextureDesc := { width := 64, height := 64, renderTarget := true, samples := 4 }
example : ms.Valid := by decide
private def msDepth : TextureDesc := { ms with format := .d32Float, renderTarget := false }
example : msDepth.Valid := by decide
example : ¬ TextureDesc.Valid { msDepth with mips := 2 } := by decide
example : ¬ TextureDesc.Valid { msDepth with layers := 2 } := by decide
example : ¬ TextureDesc.Valid { msDepth with samples := 3 } := by decide
example : ¬ TextureDesc.Valid { msDepth with storage := true } := by decide
example : ¬ TextureDesc.Valid { msDepth with renderTarget := true } := by decide
example : ¬ TextureDesc.Valid { ms with renderTarget := false } := by decide
example : ¬ TextureDesc.Valid { ms with mips := 2 } := by decide
example : ¬ TextureDesc.Valid { ms with samples := 3 } := by decide
private def scalarInput : Binding := ⟨"shadow", .sampledImage, 1, .graphics, 0⟩
example : ¬ (ShaderInterface.mk [scalarInput] (1,1,1)).Valid := by decide
example : ¬ (GraphicsInterface.mk [{ scalarInput with stage := .compute }] 1 []).Valid := by decide
example : Args σ [scalarInput] := .image depthImage .nil
example : TextureRange.valid {} { width := 8, height := 8, format := .d32Float } scalarInput := by decide
example : scalarInput.acceptsImage msDepth 0 0 = false := by decide
example : scalarInput.acceptsImage { msDepth with samples := 1, format := .d32FloatS8 } 0 0 = false := by decide
#check_failure (Args.image (b := storageParam) depthImage .nil)
variable (multi : Texture σ ms)
#check_failure (Command.resolveTexture multi multi)
#check_failure (Command.copyTextureToBuffer multi large)

private def bc : TextureDesc := { width := 14, height := 9, format := .bc1RgbaUnorm, mips := 4 }
example : bc.copySize 0 = 768 := by decide
example : bc.copySize 3 = 256 := by decide
example : TextureOrigin.fits { x := 4 } bc 10 9 = true := by decide
example : TextureOrigin.fits { x := 1 } bc 4 4 = false := by decide
example : ¬ TextureDesc.Valid { bc with renderTarget := true } := by decide

-- In bounds, with every proof found automatically.
example : Command σ := .copyBuffer small large 256 (dstOffset := 768)

-- A size known only at run time: the test supplies the proof.
example (n : Nat) : Option (Command σ) :=
  if h : 0 < n ∧ n ≤ 256 then
    some (.copyBuffer small large n (size_pos := h.1)
      (src_bounds := ⟨by simpa using h.2⟩) (dst_bounds := ⟨by simp; omega⟩))
  else none

-- `#check_failure` is an error if the term type-checks.

-- Out of bounds.
#guard_msgs (drop info) in #check_failure (.copyBuffer small large 257 : Command σ)
#guard_msgs (drop info) in #check_failure (.copyBuffer small large 256 (dstOffset := 769) : Command σ)
-- The usage was not declared.
#guard_msgs (drop info) in #check_failure (.copyBuffer large small 16 : Command σ)
-- The destination belongs to another device.
#guard_msgs (drop info) in #check_failure (.copyBuffer small foreign 16 : Command σ)
-- A 64x64 texture takes 16 KiB.
#guard_msgs (drop info) in #check_failure (.copyTextureToBuffer texture large : Command σ)
-- Only readback memory can be read by the CPU.
#guard_msgs (drop info) in #check_failure (.hostRead small : Command σ)

compute_shader scale from "shaders/scale.slang"

section Shaders

variable (pipeline : ComputePipeline σ scale.interface)
  (params : Buffer σ { size := 8, memory := .upload, usage := Use.uniformCS })
  (input : Buffer σ { size := 1024, usage := Use.storageReadCS ||| Use.uniformCS })
  (output : Buffer σ { size := 1024, usage := Use.storageWriteCS })
  (tiny : Buffer σ { size := 4, usage := Use.uniformCS })

example : Command σ :=
  .dispatch pipeline bind![params := params, input := input, output := output] 4

-- One buffer may be read through two bindings.
example : Command σ :=
  .dispatch pipeline bind![params := input, input := input, output := output] 4

-- A misspelled name.
#guard_msgs (drop info) in #check_failure (.dispatch pipeline
  bind![parms := params, input := input, output := output] 4 : Command σ)
-- The wrong order.
#guard_msgs (drop info) in #check_failure (.dispatch pipeline
  bind![input := input, params := params, output := output] 4 : Command σ)
-- A missing argument.
#guard_msgs (drop info) in #check_failure (.dispatch pipeline
  bind![params := params, input := input] 4 : Command σ)
-- The usage was not declared.
#guard_msgs (drop info) in #check_failure (.dispatch pipeline
  bind![params := params, input := input, output := input] 4 : Command σ)
-- The constants take 8 bytes.
#guard_msgs (drop info) in #check_failure (.dispatch pipeline
  bind![params := tiny, input := input, output := output] 4 : Command σ)
-- No groups, and too many.
#guard_msgs (drop info) in #check_failure (.dispatch pipeline
  bind![params := params, input := input, output := output] 0 : Command σ)
#guard_msgs (drop info) in #check_failure (.dispatch pipeline
  bind![params := params, input := input, output := output] 65536 : Command σ)

/-- error: the offset of `params.scale` is 12 bytes on Vulkan, but 16 bytes on Metal. Pad the data so that every backend agrees -/
#guard_msgs in compute_shader unportable from "shaders/rejected/unportable.slang"

/-- error: descriptor set 1 binding 3 collides: `input` and `output` -/
#guard_msgs in compute_shader setsCollision from "shaders/setsCollision.slang"

#guard_msgs (drop info) in #check_failure (.dispatch pipeline
  bind![params := params, input := input, output := output] 1 : Command σ .copy)

end Shaders

graphics_shader triangle from "../examples/shaders/triangle.slang" (triangleVertex, triangleFragment)

section Drawing

variable (pipeline : GraphicsPipeline σ triangle.interface [.rgba8Unorm])
  (vertices : Buffer σ { size := 96, usage := Use.storageReadGraphics })
  (params : Buffer σ { size := 16, usage := Use.uniformGraphics })
  (target : Texture σ { width := 64, height := 64, renderTarget := true })
  (half : Texture σ { width := 128, height := 128, mips := 2, renderTarget := true })
  (float : Texture σ { format := .rgba16Float, width := 64, height := 64, renderTarget := true })

private abbrev theDraw : Draw σ [.rgba8Unorm] :=
  .draw pipeline bind![vertices := vertices, params := params] 3

example : Command σ := .render 64 64 colors![.mk target (.clear 0 0 0 1)] [theDraw pipeline vertices params]
example : Command σ := .render 64 64 colors![.mk half .load (mip := 1)] [theDraw pipeline vertices params]

-- The format differs from the pipeline's.
#guard_msgs (drop info) in #check_failure (.render 64 64 colors![.mk float .load]
  [theDraw pipeline vertices params] : Command σ)
-- The number of targets differs.
#guard_msgs (drop info) in #check_failure (.render 64 64 colors![.mk target .load, .mk half .load (mip := 1)]
  [theDraw pipeline vertices params] : Command σ)
-- The size differs.
#guard_msgs (drop info) in #check_failure (.render 64 64 colors![.mk half .load] [] : Command σ)
-- The texture was not created as a render target.
#guard_msgs (drop info) in #check_failure (.render 64 64 colors![.mk texture .load] [] : Command σ)
-- No target at all.
#guard_msgs (drop info) in #check_failure (.render 64 64 colors![] [] : Command σ)
-- A draw outside a pass, and a copy inside one.
#guard_msgs (drop info) in #check_failure (theDraw pipeline vertices params : Command σ)
#guard_msgs (drop info) in #check_failure (.render 64 64 colors![.mk target .load]
  [.copyBuffer small large 16] : Command σ)

/-- error: the fragment shader reads `COLOR0` (float32x4, location 0), which the vertex shader does not write in that place and type. Use one struct for both -/
#guard_msgs in
graphics_shader unlinked from "shaders/rejected/unlinked.slang" (unlinkedVertex, unlinkedFragment)

end Drawing

section Windows

variable {ω δ : Type} [Backend δ] (d : Device σ δ) (window : Window ω) (frame : Frame σ .bgra8Unorm)
  (pipeline : GraphicsPipeline σ triangle.interface [.bgra8Unorm])
  (other : GraphicsPipeline σ triangle.interface [.rgba8Unorm])
  (vertices : Buffer σ { size := 96, usage := Use.storageReadGraphics })
  (params : Buffer σ { size := 16, usage := Use.uniformGraphics })

example : Command σ := .render frame.width frame.height colors![frame.target .discard]
  [.draw pipeline bind![vertices := vertices, params := params] 3]

-- The pipeline draws to another format.
#guard_msgs (drop info) in #check_failure (.render frame.width frame.height colors![frame.target .discard]
  [.draw other bind![vertices := vertices, params := params] 3] : Command σ)
-- The size of a window is not a constant.
#guard_msgs (drop info) in #check_failure (.render 640 480 colors![frame.target .discard] [] : Command σ)
-- A window cannot show this format everywhere.
#guard_msgs (drop info) in #check_failure (d.withSwapchain window .rgba16Float fun _ => pure ())
-- Neither a window nor a swapchain gets out of its scope.
#guard_msgs (drop info) in #check_failure (withWindow "" 640 480 fun w => pure w)
#guard_msgs (drop info) in #check_failure (d.withSwapchain window .bgra8Unorm fun s => pure s)

end Windows

-- Descriptions that no backend could accept.
example : ¬ BufferDesc.Valid { size := 0, usage := Use.copySrc } := by decide
example : ¬ BufferDesc.Valid { size := 16, memory := .upload, usage := Use.copyDst } := by decide
example : ¬ TextureDesc.Valid { width := 64, height := 64, mips := 8 } := by decide
example : ¬ BufferDesc.Valid
    { size := 16, memory := .readback, usage := Use.storageWriteCS } := by decide
example : TextureDesc.Valid { width := 64, height := 64, mips := 7 } := by decide

-- Regression for `lrhi_auto` with Nat equalities in scope (matches the README buffer example).
private def readmeRoundTrip (data : ByteArray) (h : data.size = 256) : IO ByteArray :=
  withDevice Vulkan.Device {} fun d => do
    let src ← d.createBuffer { size := 256, memory := .upload, usage := Use.copySrc }
    let dst ← d.createBuffer
      { size := 256, memory := .readback, usage := Use.copyDst ||| Use.hostRead }
    d.writeBuffer src data (_bounds := ⟨by simp [h]⟩)
    d.wait (← d.submit [.copyBuffer src dst 256, .hostRead dst])
    d.readBuffer dst

private def lrhiAutoWithEq (n m : Nat) (_h1 : n = 256) (_h2 : n = m) :
    Command σ := .copyBuffer small large 256

#guard (ByteRanges.empty.insert 0 512 |>.insert 512 1024).covers 0 1024 = true
#guard (ByteRanges.empty.insert 0 4).covers 0 256 = false
#guard (ByteRanges.empty.insert 0 4).covers 0 4 = true

end Typing

section Planning

private def step (n : Nat) (uses : UseSet) (layout : Layout) : Step Nat Unit :=
  ⟨(), [(n, ⟨uses, layout⟩)], by simp⟩

private def barriersOf (p : List (Step Nat Unit)) : List (List Barrier) :=
  (plan {} p).1.map fun
    | .barriers bs => bs.map (·.2)
    | .step _ => []

-- Upload, then sample in two stages. One barrier serves all the reads.
#guard barriersOf
    [step 0 Use.copyDst .copyDst,
     step 0 Use.sampledFS .shaderReadOnly,
     step 0 Use.sampledCS .shaderReadOnly,
     step 0 Use.sampledFS .shaderReadOnly] =
    [[⟨0, Use.copyDst, .undefined, .copyDst⟩], [],
     [⟨Use.copyDst, Use.sampledFS ||| Use.sampledCS, .copyDst, .shaderReadOnly⟩], [], [], []]

-- The reads end at the next write, which waits for all of them.
#guard barriersOf
    [step 0 Use.copyDst .linear, step 0 Use.uniformVS .linear, step 1 Use.copySrc .linear,
     step 0 Use.uniformFS .linear, step 0 Use.copyDst .linear, step 0 Use.uniformCS .linear] =
    [[⟨0, Use.copyDst, .undefined, .linear⟩], [],
     [⟨Use.copyDst, Use.uniformVS ||| Use.uniformFS, .linear, .linear⟩], [],
     [⟨0, Use.copySrc, .undefined, .linear⟩], [], [],
     [⟨Use.copyDst ||| Use.uniformVS ||| Use.uniformFS, Use.copyDst, .linear, .linear⟩], [],
     [⟨Use.copyDst, Use.uniformCS, .linear, .linear⟩], []]

-- They also end at a layout change.
#guard barriersOf
    [step 0 Use.copyDst .copyDst, step 0 Use.copySrc .copySrc, step 0 Use.sampledFS .shaderReadOnly] =
    [[⟨0, Use.copyDst, .undefined, .copyDst⟩], [],
     [⟨Use.copyDst, Use.copySrc, .copyDst, .copySrc⟩], [],
     [⟨Use.copySrc, Use.sampledFS, .copySrc, .shaderReadOnly⟩], []]

-- The rules reject a barrier that skips the one before it.
#guard (do
  let c ← (Cell.fresh .linear).access ⟨Use.copyDst, .linear⟩
  let c ← c.barrier ⟨Use.copyDst, Use.hostRead, .linear, .linear⟩
  let c ← c.access ⟨Use.hostRead, .linear⟩
  c.barrier ⟨Use.copyDst, Use.copySrc, .linear, .linear⟩).isNone

-- They reject a layout transition that nothing waits for.
#guard ((Cell.fresh .copyDst).barrier ⟨0, 0, .copyDst, .copySrc⟩).isNone

/-- A program with its batches gathered: the cells of each batch, or the number of a step. -/
private def gathered (p : List (Step Nat Nat)) : List (List Nat ⊕ Nat) :=
  (planGrouped .gathered {} p).1.map fun
    | .barriers bs => .inl (bs.map (·.1))
    | .step s => .inr s.payload

private def touch (n : Nat) (as : List (Nat × UseSet)) (h : (as.map (·.1)).Nodup := by decide) :
    Step Nat Nat :=
  ⟨n, as.map fun (k, u) => (k, ⟨u, .linear⟩), by simpa [Function.comp_def] using h⟩

-- Three buffers are written and then read one by one. One batch for all the reads is enough.
#guard gathered
    [touch 1 [(0, Use.copyDst), (1, Use.copyDst), (2, Use.copyDst)],
     touch 2 [(0, Use.uniformCS)], touch 3 [(1, Use.uniformCS)], touch 4 [(2, Use.uniformCS)]] =
    [.inl [0, 1, 2], .inr 1, .inl [0, 1, 2], .inr 2, .inr 3, .inr 4]

-- A barrier does not move over a step that touches its cell.
#guard gathered
    [touch 1 [(0, Use.copyDst)], touch 2 [(0, Use.uniformCS)], touch 3 [(0, Use.copyDst)]] =
    [.inl [0], .inr 1, .inl [0], .inr 2, .inl [0], .inr 3]

-- If a new batch is needed anyway, everything that was planned with it stays there.
#guard gathered
    [touch 1 [(0, Use.copyDst), (1, Use.copyDst)], touch 2 [(0, Use.uniformCS)],
     touch 3 [(0, Use.copyDst), (1, Use.uniformCS)]] =
    [.inl [0, 1], .inr 1, .inl [0], .inr 2, .inl [0, 1], .inr 3]

-- A barrier after a shader's write and a copy's read names an access for each of the two stages.
#guard D3D12.srcScope (Use.storageWriteCS ||| Use.copySrc) =
  ⟨D3D12.Sync.computeShading.value ||| D3D12.Sync.copy.value,
   D3D12.Acc.unorderedAccess.value ||| D3D12.Acc.copySource.value⟩

/-- The planned barriers that can be left out one at a time, by their numbers. All cells are below 4. -/
private def needless (g : Grouping) (past : Nat → List Race.Event) (s : Cells Nat) (p : List (Step Nat Unit)) :
    List Nat :=
  let ops := (planGrouped g s p).1
  (List.range (issued ops).length).filter fun n => (List.range 4).all fun k =>
    Race.Legal (past k) (s.get k).layout (Race.trace k (without (· == n) ops))

private def everyKind : List (Step Nat Unit) :=
  [step 0 Use.copyDst .linear, step 1 Use.copyDst .copyDst, step 0 Use.uniformCS .linear,
   step 1 Use.sampledFS .shaderReadOnly, step 0 Use.storageReadCS .linear, step 0 Use.storageWriteCS .linear,
   step 1 Use.copySrc .copySrc, step 0 Use.storageWriteCS .linear, step 1 Use.colorAttachment .colorAttachment,
   step 1 Use.colorAttachment .colorAttachment, step 1 Use.handover .common]

private def linear : Cells Nat := .ofList [(0, .fresh .linear)]

-- Of nine barriers, none can be left out.
#guard (issued (planGrouped .gathered linear everyKind).1).length = 9
#guard needless .gathered (fun _ => []) linear everyKind = []
#guard needless .perStep (fun _ => []) linear everyKind = []

-- The only needless barrier: Direct3D 12 has the image in this layout already.
#guard needless .gathered (fun _ => [Race.acquisition .present]) (.ofList [(0, .acquired .present)])
  [presentStep () 0] = [0]
#guard needless .gathered (fun _ => [Race.acquisition .undefined]) (.ofList [(0, .acquired .undefined)])
  [presentStep () 0] = []

-- An access without uses is not valid. The rules would let it hide what came before it.
#guard !(step 0 0 .linear).valid
#guard needless .gathered (fun _ => []) linear [step 0 0 .linear, step 0 Use.copyDst .linear] = [0]

-- On its own, `gather` can put two barriers on one cell into a batch.
#guard (gather (α := Unit) [.barriers [(0, default)], .barriers [(0, default)]]).map
  (fun | .barriers bs => bs.map (·.1) | .step _ => []) = [[0, 0]]

#guard (issued (planGrouped .gathered linear everyKind).1).all (·.2.Permitted)

end Planning

section Queues

/-! Plans over several queues. -/

/-- Buffers are the numbers below 100, textures the ones from there on. -/
private def isTexture (k : Nat) : Bool := k ≥ 100

/-- One operation: a batch of barriers, or the name of a step. -/
private inductive Line where
  | barriers (bs : List (Nat × Barrier))
  | step (name : String)
  deriving Repr, DecidableEq

/-- One submission, in the order in which it is carried out. -/
private structure Plan where
  queue : Queue
  waits : List (Queue × Nat) := []
  acquires : List (Nat × Queue) := []
  lines : List Line
  releases : List (Nat × Queue) := []
  signals : Nat
  deriving Repr, DecidableEq

private def planOf (s : Submission Nat String) : Plan where
  queue := s.queue
  waits := s.waits
  acquires := s.acquires
  lines := s.ops.map fun
    | .barriers bs => .barriers bs
    | .step st => .step st.payload
  releases := s.releases
  signals := s.value

/-- Plan steps on several queues, each with the one cell that it uses. -/
private def plansFrom (t : Tracker Nat) : List (Queue × String × Nat × Access) → List Plan
  | [] => []
  | (q, name, k, a) :: rest =>
    let (ss, t) := t.schedule isTexture .gathered "release" q [⟨name, [(k, a)], by simp⟩]
    ss.map planOf ++ plansFrom t rest

-- Upload on the copy queue, then draw from the buffer. Graphics waits for the copy. The wait makes the data visible, so there is no barrier.

#guard plansFrom (({} : Tracker Nat).create 0 .linear) [
    (.copy, "upload", 0, ⟨Use.copyDst, .linear⟩),
    (.graphics, "draw", 0, ⟨Use.vertexBuffer, .linear⟩),
    (.graphics, "draw again", 0, ⟨Use.vertexBuffer, .linear⟩)] = [
  { queue := .copy, lines := [.step "upload"], signals := 1 },
  { queue := .graphics, waits := [(.copy, 1)], lines := [.step "draw"], signals := 1 },
  -- The second draw does not wait again.
  { queue := .graphics, lines := [.step "draw again"], signals := 2 }]

-- Render a texture, process it on the compute queue, and show it. Each change of the queue takes a submission that releases the texture. It is `common` on both sides
-- of the handover, and the first barrier after it starts from `handover`.

#guard plansFrom {} [
    (.graphics, "render", 100, ⟨Use.colorAttachment, .colorAttachment⟩),
    (.compute, "blur", 100, ⟨Use.storageWriteCS, .general⟩),
    (.graphics, "show", 100, ⟨Use.sampledFS, .shaderReadOnly⟩)] = [
  { queue := .graphics
    lines := [.barriers [(100, ⟨Use.none, Use.colorAttachment, .undefined, .colorAttachment⟩)],
      .step "render"]
    signals := 1 },
  { queue := .graphics
    lines := [.barriers [(100, ⟨Use.colorAttachment, Use.handover, .colorAttachment, .common⟩)],
      .step "release"]
    releases := [(100, .compute)]
    signals := 2 },
  { queue := .compute
    waits := [(.graphics, 2)]
    acquires := [(100, .graphics)]
    lines := [.barriers [(100, ⟨Use.handover, Use.storageWriteCS, .common, .general⟩)], .step "blur"]
    signals := 1 },
  { queue := .compute
    lines := [.barriers [(100, ⟨Use.storageWriteCS, Use.handover, .general, .common⟩)], .step "release"]
    releases := [(100, .graphics)]
    signals := 2 },
  { queue := .graphics
    waits := [(.compute, 2)]
    acquires := [(100, .compute)]
    lines := [.barriers [(100, ⟨Use.handover, Use.sampledFS, .common, .shaderReadOnly⟩)], .step "show"]
    signals := 3 }]

-- Read a buffer on two queues at once, then write it. Neither reader waits for the other. The writer waits for the reader on the other queue. The copy is
-- covered by its earlier wait, and its own read by a barrier.

#guard plansFrom (({} : Tracker Nat).create 0 .linear) [
    (.copy, "upload", 0, ⟨Use.copyDst, .linear⟩),
    (.graphics, "draw", 0, ⟨Use.vertexBuffer, .linear⟩),
    (.compute, "dispatch", 0, ⟨Use.uniformCS, .linear⟩),
    (.graphics, "write", 0, ⟨Use.copyDst, .linear⟩)] = [
  { queue := .copy, lines := [.step "upload"], signals := 1 },
  { queue := .graphics, waits := [(.copy, 1)], lines := [.step "draw"], signals := 1 },
  { queue := .compute, waits := [(.copy, 1)], lines := [.step "dispatch"], signals := 1 },
  { queue := .graphics
    waits := [(.compute, 1)]
    lines := [.barriers [(0, ⟨Use.handover ||| Use.vertexBuffer, Use.copyDst, .linear, .linear⟩)],
      .step "write"]
    signals := 2 }]

-- One wait is enough for two submissions. Copy writes after compute did, so a wait for the copy covers both.

#guard plansFrom (({} : Tracker Nat).create 0 .linear) [
    (.compute, "fill", 0, ⟨Use.storageWriteCS, .linear⟩),
    (.copy, "patch", 0, ⟨Use.copyDst, .linear⟩),
    (.graphics, "write", 0, ⟨Use.storageWriteFS, .linear⟩)] = [
  { queue := .compute, lines := [.step "fill"], signals := 1 },
  { queue := .copy, waits := [(.compute, 1)], lines := [.step "patch"], signals := 1 },
  { queue := .graphics, waits := [(.copy, 1)], lines := [.step "write"], signals := 1 }]

-- A texture on its way to one queue is wanted by another. Compute never used the texture that was released to it. It acquires it only to pass it on.

#guard
  let render : Step Nat String := ⟨"render", [(100, ⟨Use.colorAttachment, .colorAttachment⟩)], by simp⟩
  let read : Step Nat String := ⟨"read back", [(100, ⟨Use.copySrc, .copySrc⟩)], by simp⟩
  let (_, t) := ({} : Tracker Nat).schedule isTexture .gathered "release" .graphics [render]
  let (_, t) := t.release .gathered "release" .graphics .compute [100]
  (t.schedule isTexture .gathered "release" .copy [read]).1.map planOf = [
    { queue := .compute
      waits := [(.graphics, 2)]
      acquires := [(100, .graphics)]
      lines := [.step "release"]
      releases := [(100, .copy)]
      signals := 1 },
    { queue := .copy
      waits := [(.compute, 1)]
      acquires := [(100, .compute)]
      lines := [.barriers [(100, ⟨Use.handover, Use.copySrc, .common, .copySrc⟩)], .step "read back"]
      signals := 1 }]

-- An image of a window. Graphics owns it, and the first barrier starts from `present`, where the queue waits for the semaphore
-- of the acquisition.

#guard plansFrom (({} : Tracker Nat).acquire 200 .undefined) [
    (.graphics, "draw", 200, ⟨Use.colorAttachment, .colorAttachment⟩),
    (.graphics, "present", 200, ⟨Use.present, .present⟩)] = [
  { queue := .graphics
    lines := [.barriers [(200, ⟨Use.present, Use.colorAttachment, .undefined, .colorAttachment⟩)],
      .step "draw"]
    signals := 1 },
  { queue := .graphics
    lines := [.barriers [(200, ⟨Use.colorAttachment, Use.present, .colorAttachment, .present⟩)],
      .step "present"]
    signals := 2 }]

-- When the host may free a buffer. Once the first submission of graphics and the first of compute are finished.

#guard
  let use (name : String) (u : UseSet) : Step Nat String := ⟨name, [(0, ⟨u, .linear⟩)], by simp⟩
  let t := ({} : Tracker Nat).create 0 .linear
  let (_, t) := t.schedule isTexture .gathered "" .graphics [use "write" Use.storageWriteFS]
  let (_, t) := t.schedule isTexture .gathered "" .compute [use "read" Use.uniformCS]
  t.lastUse 0 = ⟨1, 1, 0⟩

-- A semaphore does not reach the CPU. So the graphics queue makes visible to it what the copy queue wrote.
#guard plansFrom (({} : Tracker Nat).create 0 .linear) [
    (.copy, "write", 0, ⟨Use.copyDst, .linear⟩),
    (.graphics, "hostRead", 0, ⟨Use.hostRead, .linear⟩)] = [
  { queue := .copy, lines := [.step "write"], signals := 1 },
  { queue := .graphics
    waits := [(.copy, 1)]
    lines := [.barriers [(0, ⟨Use.handover, Use.hostRead, .linear, .linear⟩)], .step "hostRead"]
    signals := 1 }]

-- A queue has eight command buffers, so submission 9 waits for the first one.
#guard (List.range 11).map slotBlocker = [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2]
#guard slotOf 9 = slotOf 1

end Queues


section Leftovers

private def after (written : List Nat) (p : List (Contents Nat)) : Except (Nat × Nat) (List Nat) :=
  (Contents.follow (.ofList written) 1 p).map (·.toList.mergeSort)

-- A write makes a cell readable, for all that follows.
#guard after [0] [{ needs := [0], fills := [1] }, { needs := [1] }] matches .ok [0, 1]
-- The first read of an unwritten cell is named, with its step.
#guard after [0] [{ needs := [0] }, { needs := [0, 2] }, { needs := [3] }] matches .error (2, 2)
-- A step cannot read what it only then writes.
#guard after [] [{ needs := [1], fills := [1] }] matches .error (1, 1)
-- Discarded contents are gone until the next write.
#guard after [0] [{ lost := [0] }, { needs := [0] }] matches .error (2, 0)
#guard after [0] [{ lost := [0] }, { fills := [0] }, { needs := [0] }] matches .ok [0]

end Leftovers

section Keyboard

open InputEvent

-- A tap between two looks is seen, and a key that repeats is pressed once.
#guard (({} : Input).run [.down .w, .down .w, .up .w]).pressedKeys = [.w]
#guard (({} : Input).run [.down .w, .down .w]).seen.apply (.down .w) = { heldKeys := [.w] }
-- Losing the keyboard lets all keys go.
#guard (({ heldKeys := [.w, .mouseLeft] } : Input).run [.blur, .up .w]).releasedKeys = [.mouseLeft, .w]
#guard (({} : Input).run [.move 5 5, .move 8 1, .move 7 2]).moved = (2, -3)
#guard (({} : Input).run [.scroll 0 120, .scroll 0 (-30)]).scrolled = (0, 90)

/-- What the shim packs for one event. -/
meta def packed (words : List UInt32) : ByteArray :=
  ⟨(words.flatMap fun w => (List.range 4).map fun i => (w >>> (8 * i).toUInt32).toUInt8).toArray⟩

#guard decode .win32 (packed [0, 0x11, 0, 0, 1, 0x14b, 0, 0]) = [.down .w, .up .left]
#guard decode .x11 (packed [0, 25, 0, 0, 1, 113, 0, 0]) = [.down .w, .up .left]
#guard decode .appkit (packed [0, 0x0d, 0, 0, 1, 0x7b, 0, 0]) = [.down .w, .up .left]
#guard decode .x11 (packed [2, 0, 7, 0xffffffff, 3, 0, 0, 0xffffff88, 4, 0, 0, 0, 5, 0, 0, 0]) =
  [.move 7 (-1), .scroll 0 (-120), .blur, .close]
-- A key without a name here is left out.
#guard decode .win32 (packed [0, 0xff, 0, 0, 0, 0x1001, 0, 0]) = [.down .mouseRight]

end Keyboard

section Merging

/-! Barriers of neighbouring mips and layers become one. -/

def tex : TextureHandle := ⟨0, 0⟩
def uploaded : Barrier := ⟨Use.copyDst, Use.sampledFS, .copyDst, .shaderReadOnly⟩
def forCompute : Barrier := { uploaded with dst := Use.sampledCS }

/-- One barrier for each of these mips of these layers, layer by layer. -/
def cells (mips layers : List Nat) (b : Barrier) : List (CellKey × Barrier) :=
  layers.flatMap fun layer => mips.map fun mip => (.texture tex mip layer, b)

/-- Another order. -/
def mix (bs : List (CellKey × Barrier)) : List (CellKey × Barrier) :=
  let (a, b) := bs.zipIdx.partition (·.2 % 2 = 0)
  (b.reverse ++ a).map (·.1)

-- A whole texture, in any order, next to a buffer.
#guard mergeBarriers ((.buffer ⟨0, 0⟩, uploaded) :: mix (cells (.range 10) (.range 6) uploaded)) =
  ⟨[(.buffer ⟨0, 0⟩, uploaded)], [⟨tex, 0, 10, 0, 6, uploaded⟩]⟩
-- One mip is left out, and has a barrier of its own.
#guard (mergeBarriers (cells [0, 1, 2, 4, 5] (.range 6) uploaded ++ cells [3] (.range 6) forCompute)).ranges =
  [⟨tex, 0, 3, 0, 6, uploaded⟩, ⟨tex, 3, 1, 0, 6, forCompute⟩, ⟨tex, 4, 2, 0, 6, uploaded⟩]
-- The first mip of all layers, and all mips of the even ones: other ranges would be fewer.
#guard (mergeBarriers ((cells (.range 8) (.range 6) uploaded).filter fun (p : CellKey × Barrier) =>
  match p.1 with
  | .texture _ mip layer => mip = 0 ∨ layer % 2 = 0
  | _ => true)).ranges.length = 6

end Merging

section Heaps

/-! Places in native heaps. -/

/-- Ask for places of these sizes and alignments, one after the other. A new heap has 100 bytes. -/
def places (a : Arena Nat Nat) : List (Nat × Nat) → List Placement × Arena Nat Nat
  | [] => ([], a)
  | (size, align) :: rest =>
    match a.alloc 0 size align <|> (a.grow 0 0 100).alloc 0 size align with
    | some (_, p, a) => let (ps, a) := places a rest; (p :: ps, a)
    | none => ([], a)

-- The third does not fit behind the others, and the fourth goes into the gap that the second one left.
#guard (places {} [(10, 1), (32, 32), (50, 1), (16, 4)]).1 =
  [⟨0, 0, 10⟩, ⟨0, 32, 32⟩, ⟨1, 0, 50⟩, ⟨0, 12, 16⟩]
-- All of a heap is free again once everything is given back, in any order. One of the two heaps is kept.
#guard
  let (ps, a) := places {} [(10, 1), (32, 32), (50, 1), (16, 4)]
  let (gone, a) := a.releaseAll [ps[1]!, ps[3]!, ps[2]!, ps[0]!]
  gone.length = 1 ∧ a.heaps.map (·.space) = [.empty 100]
-- Heaps grow from 4 to 64 MiB, and always have room for what they are made for.
#guard
  let sizes := (List.range 7).map fun n =>
    ((List.range n).foldl (fun a _ => a.grow 0 0 1) ({} : Arena Nat Nat)).nextCapacity 0 5 / 1048576
  sizes = [4, 8, 16, 32, 64, 64, 64]
#guard ({} : Arena Nat Nat).nextCapacity 0 Arena.largest = Arena.largest

end Heaps

section Axioms

/-- Fail unless the theorem rests on Lean's three standard axioms at most. In particular,
this rejects `sorry` and proofs by compiled evaluation. The theorems of `Coverage` count too. -/
elab "#standard_axioms " names:ident* : command => do
  let named ← names.mapM fun name => Lean.Elab.Command.liftCoreM (Lean.realizeGlobalConstNoOverload name)
  for n in named.toList ++ Coverage.theorems do
    for a in ← Lean.collectAxioms n do
      if a ∉ [``propext, ``Classical.choice, ``Quot.sound] then
        Lean.throwError "{n} depends on the axiom {a}"

#standard_axioms
  Cell.plan_sound Cell.plan_covers plan_sound plan_steps planBarriers_needed
  Race.runTrace_raceFree Race.run_raceFree Race.plan_raceFree Race.Explains.erase
  gather_trace gather_steps gather_batches gather_sound planGrouped_sound planGrouped_steps
  planGrouped_raceFree planGrouped_exact planGrouped_legal planGrouped_legal_iff planGrouped_minimal
  planGrouped_races planGrouped_batch_nodup trace_perm planGrouped_barriers_permitted planGrouped_scoped
  planGrouped_only planGrouped_unused Race.Exact.receive Cell.Scoped.received
  Race.raceCheck_iff
  mergeBarriers_perm mergeBarriers_covers mergeBarriers_nonempty mergeBarriers_length mergeBarriers_disjoint
  mergeBarriers_congr mergeBarriers_tight mergeBarriers_unique mergeBarriers_box mergeBarriers_box_without_mip
  planGrouped_merged_raceFree
  Contents.follow_written Contents.follow_independent Contents.follow_append Contents.follow_number
  Contents.follow_eq Contents.Describes.lost_of_leftover Contents.discard_as_write_leaks
  ByteRanges.WF.empty ByteRanges.WF.insert ByteRanges.contains_insert ByteRanges.covers_iff
  ByteRanges.empty_not_covers ByteRanges.covers_insert_self ByteRanges.covers_sub
  Step.make_covers Step.make_exclusive Step.make_accepts Step.make_writes
  Command.check_copyBuffer Step.reads_needed Step.loads_needed checkContents_sound submissionDependency_covers
  HandleTable.get?_insert_self HandleTable.get?_insert_of_live HandleTable.get?_run_erase
  RetireQueue.collect_completed RetireQueue.collect_rest RetireQueue.mem_collect RetireQueue.collect_all
  Uses.last_record Uses.last_forget Uses.idle_iff
  slot_free slotBlocker_same slot_in_use
  Stamp.next_queue Stamp.next_value Stamp.next_covers
  Log.waits_distinct Log.waits_submitted Log.waits_needed Log.no_deadlock Log.finished_iff Log.synced_iff Log.le_newest
  Tracker.submit_sound Tracker.submit_steps Tracker.submit_acquires_nodup
  Run.log Run.raceFree Run.hostRead Run.hostVisible Run.lastUse Run.owner Run.acquire_released Run.moving_received
  Run.handOver Run.schedule Run.exact Run.scoped Run.minimal Run.release_minimal Run.barriers_permitted
  Run.release_barriers_permitted releaseStep_valid presentStep_valid Queues.stepsValid_submit Queues.stepsValid_release
  Queues.readers_needed Queues.fresh_has_no_scope
  Temporal.invariant Temporal.wf1
  Heap.Holds.alloc_fresh Heap.Holds.alloc_complete Heap.Holds.eq_empty
  Arena.Holds.disjoint Arena.Holds.inside Arena.Holds.alloc Arena.Holds.alloc_fresh Arena.Holds.alloc_complete
  Arena.Holds.release Arena.Holds.release_unused Arena.Holds.alloc_release Arena.Holds.natives_releaseAll
  Arena.run_same Arena.run_ids Arena.alloc_grow
  Spec.Memory.never_shared Spec.Memory.handles_disjoint Spec.Memory.never_reused_early
  Spec.Memory.heap_stays Spec.Memory.all_free Spec.Memory.collect_filterMap Spec.Memory.eager_shares
  Spec.MemoryModel.noDataRace_of_raceFree Spec.MemoryModel.accepted_no_data_race
  Spec.MemoryModel.raceFree_iff Spec.MemoryModel.raceFree_wider Spec.MemoryModel.native_raceFree
  Spec.MemoryModel.metal_rounds_up Spec.MemoryModel.wider_not_accepted
  Spec.Lifetime.never_released_while_used Spec.Lifetime.destroyed_leads_to_released
  Spec.Lifetime.released_exactly_once Spec.Lifetime.last_use_exact Spec.Lifetime.retired_exact
  Spec.Lifetime.collect_leaves_used Spec.Lifetime.closed_drained Spec.Lifetime.submitted_leads_to_completed_all
  Spec.Lifetime.unsubmitted_may_never_complete Spec.Lifetime.lost_can_close
  Spec.Lifetime.collect_in_place_releases_twice Spec.Lifetime.close_early_releases_in_use
  Spec.Lifetime.destroy_ignoring_releases_in_use Spec.Lifetime.record_refused_waits
  Spec.Lifetime.submitted_leads_to_completed
  Spec.HostAccess.never_host_access_in_flight Spec.HostAccess.idle_exact Spec.HostAccess.host_access_ordered Spec.HostAccess.unchecked_access_in_flight
  Spec.Submission.always_run Spec.Submission.layouts_real Spec.Submission.next_fits
  Spec.Submission.store_refused_misleads Spec.Submission.store_stale_misleads Spec.Submission.plan_stale_misleads
  Spec.Submission.forget_handover_misleads Spec.Submission.trust_before_misleads Spec.Submission.claimed_layout_refused
  Run.layoutsReal Run.handOver_take
  Coverage.rows_complete Coverage.proved_has_theorems Coverage.rows_count Coverage.overlap_depends_on_order
  Cell.acquired_waits plan_presentable planGrouped_presentable
  Spec.Swapchain.never_signaled_in_use Spec.Swapchain.one_wait_per_signal Spec.Swapchain.one_wait_per_frame
  Spec.Swapchain.holds_lent Spec.Swapchain.present_unnoted_waits_twice
  Spec.Swapchain.held_is_current Spec.Swapchain.frames_in_flight Spec.Swapchain.never_destroyed_in_use
  Spec.Swapchain.draws_lent Spec.Swapchain.presents_lent Spec.Swapchain.blocker_submitted
  Spec.Swapchain.forget_loses_image Spec.Swapchain.present_throws_unnoticed_loses_image
  Spec.Swapchain.frame_unnoted_waits_twice Spec.Swapchain.frame_keeps_semaphore_signals_in_use
  Spec.Swapchain.configure_early_destroys_in_use Spec.Swapchain.configure_keeps_held_is_outdated
  Input.pressed_of_down Input.pressed_of_held Input.released_of_not_held Input.held_blur Input.mouse_run
  Key.ofCode_code Key.code_injective
  BufferDesc.InBounds.toUInt64
  Vulkan.uses_complete D3D12.uses_complete D3D12.layouts_permit_uses Metal.uses_complete

end Axioms
