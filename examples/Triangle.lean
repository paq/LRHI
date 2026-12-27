module

public import LRHI
public meta import LRHI.Slang

/-!
# A triangle in a window

`lake -d tests exe triangle <vulkan|d3d12> [--software] [--validation]`

Runs until the window is closed. The window can be resized and minimized.
-/

public section

open LRHI

graphics_shader triangle from "shaders/triangle.slang" (triangleVertex, triangleFragment)

/-- Little-endian, as every GPU has it. -/
def floats (fs : List Float32) : ByteArray :=
  ⟨(fs.flatMap fun f => (List.range 4).map fun i => (f.toBits >>> (8 * i).toUInt32).toUInt8).toArray⟩

def run (δ : Type) [Backend δ] (options : DeviceOptions) : IO Unit :=
  withDevice δ options fun d => withWindow "LRHI" 800 600 fun window => do
    IO.println s!"adapter: {← d.adapterName}"
    let pipeline ← d.createGraphicsPipeline triangle [.bgra8Unorm]
    let vertices ← d.createBuffer { size := 96, memory := .upload, usage := Use.storageReadGraphics }
    let params ← d.createBuffer { size := 16, memory := .upload, usage := Use.uniformGraphics }
    -- A position and a color for each vertex.
    let data := floats
      [ 0,    0.7, 0, 1,   1, 0, 0, 1,
        0.7, -0.6, 0, 1,   0, 1, 0, 1,
       -0.7, -0.6, 0, 1,   0, 0, 1, 1]
    if h : BufferDesc.InBounds _ 0 data.size then d.writeBuffer vertices data (_bounds := h)
    let tint := floats [1, 1, 1, 1]
    if h : BufferDesc.InBounds _ 0 tint.size then d.writeBuffer params tint (_bounds := h)
    d.withSwapchain window .bgra8Unorm fun swapchain => do
      while ← window.poll do
        let point ← d.frame swapchain fun f => return [
          .render f.width f.height colors![f.target (.clear 0.05 0.05 0.08 1)]
            [.draw pipeline bind![vertices := vertices, params := params] 3]]
        -- There is nothing to draw to while the window is minimized.
        if point.isNone then IO.sleep 10
    if options.validation then
      IO.println (← d.validationReport).summary

def main (args : List String) : IO UInt32 := do
  let options : DeviceOptions :=
    { validation := args.contains "--validation", allowSoftware := args.contains "--software" }
  match args.head? with
  | some "vulkan" => run Vulkan.Device options; return 0
  | some "d3d12" => run D3D12.Device options; return 0
  | _ =>
    IO.eprintln "usage: triangle <vulkan|d3d12> [--software] [--validation]"
    return 2
