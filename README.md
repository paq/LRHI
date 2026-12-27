# LRHI

LRHI is a typed GPU abstraction written in Lean 4 targeting Direct3D 12, Vulkan 1.4, and Metal 4, with barrier planning, unwritten-memory checks, handle safety, and deferred destruction specified and proved in Lean.

It is a library for Lean programs with no C API: Lean types carry the interface, and the code in `native/` is internal. The Lean API may change between minor releases before `1.0.0`.

## Backend support

| Backend | Verified on | Notes |
| --- | --- | --- |
| Direct3D 12 | Windows 11 (`x64`) | DXIL via `slangc` + `dxcompiler`; optional WARP software adapter |
| Vulkan 1.4 | Windows 11 (`x64`); Linux (`x64`, prior revision) | SPIR-V via `slangc`; X11 and native Wayland (GLFW 3.4+) |
| Metal 4 | macOS 26+ (Apple silicon, prior revision) | MSL or precompiled `MTLB`; host-owned `CAMetalLayer` or `-KappKit=1` |

See [Platforms](docs/platforms.md) for optional feature coverage, adapter selection, validation, and backend-specific features.

## Key guarantees

| Guarantee | Behavior |
| --- | --- |
| Types carry the rules | Buffer descriptions, usages, render-pass boundaries, shader interfaces, and device ownership live in Lean types: out-of-bounds copies, missing usages, mismatched formats, cross-device mixing, and invalid shader bindings fail to compile. |
| Automatic barrier planning | Barriers are planned, grouped, and merged automatically by verified Lean functions (`plan_sound`, `planGrouped_raceFree`); cross-queue submissions wait conservatively on prior uses of touched resources (`submissionDependency_covers`). |
| Unwritten-memory checks | `submit` and `readBuffer` reject reads of unwritten byte ranges in buffers (`ByteRanges.covers_iff`) and unwritten texture subresources (`checkContents_sound`). |
| Safe handles & lifetimes | Generational handles (`HandleTable`) never resolve after destruction, and submitted resources are retained until GPU completion in the lifetime specification (`never_released_while_used`, `destroyed_leads_to_released`). |
| Explicit device faults | Terminal GPU errors (and failed Metal commits) latch on the device via `faultReport`; subsequent operations fail cleanly until the device scope exits. |
| Compile-time Slang shaders | `compute_shader` and `graphics_shader` compile Slang during Lean elaboration and reflect typed binding interfaces, rejecting cross-backend buffer layout mismatches. |

## Verification scope and limits

- Verified directly on runtime code: single-queue barrier planning, grouping, and merging (`planGrouped`, `mergeBarriers`), buffer/subresource initialization checks (`checkContents`, `ByteRanges`), generational handles (`HandleTable`), and retirement queues (`RetireQueue`).
- Modeled separately from `Device.lean`: multi-queue scheduling (`LRHI/Core/Queues.lean`, `LRHI/Spec/Submission.lean`) and per-queue lifetimes (`LRHI/Spec/Lifetime.lean`, whose liveness assumes fair queue progress and includes device loss). The runtime uses a shared cell map and conservative device-wide waits.
- Initialization limits: a direct compute dispatch marks its writable buffers as initialized (Slang reflection does not report partial writes or prior reads), a discarded render target with a direct draw is assumed covered, and presenting an unwritten swapchain image is allowed.
- Trusted computing base (not proved): the hazard rules in `LRHI/Core/Hazard.lean` matching native APIs, backend lowering tables (checked against headers by `abicheck`), Slang reflection, the `IO` orchestration in `LRHI/Device.lean`, the native shims in `native/`, GPU drivers, and single-threaded use of a `Device`.

## Minimal examples

### Windowed rendering

```lean
graphics_shader triangle from "shaders/triangle.slang" (triangleVertex, triangleFragment)

let pipeline ← d.createGraphicsPipeline triangle [.bgra8Unorm]
withWindow "LRHI" 800 600 fun window =>
  d.withSwapchain window .bgra8Unorm fun swapchain => do
    while ← window.poll do
      discard <| d.frame swapchain fun f => return [
        .render f.width f.height colors![f.target (.clear 0.05 0.05 0.08 1)]
          [.draw pipeline bind![vertices := vertices, params := params] 3]]
```

Render passes carry their own command type and attachment formats, and `d.frame` handles acquisition, presentation barriers, and resize. See [examples/Triangle.lean](examples/Triangle.lean) for a complete runnable program.

### Compute dispatch

```lean
compute_shader scale from "shaders/scale.slang"

let pipeline ← d.createComputePipeline scale
d.wait (← d.submit
  [.dispatch pipeline bind![params := params, input := src, output := dst] 4,
   .copyBuffer dst readback 1024,
   .hostRead readback])
```

`compute_shader` compiles Slang at elaboration time and reflects a typed binding interface: misspelled names, missing buffer usages, or undersized constant buffers fail to compile.

### Buffer transfer

```lean
def roundTrip (data : ByteArray) (h : data.size = 256) : IO ByteArray :=
  withDevice Vulkan.Device {} fun d => do
    let src ← d.createBuffer { size := 256, memory := .upload, usage := Use.copySrc }
    let dst ← d.createBuffer
      { size := 256, memory := .readback, usage := Use.copyDst ||| Use.hostRead }
    d.writeBuffer src data (_bounds := ⟨by simp [h]⟩)
    d.wait (← d.submit [.copyBuffer src dst 256, .hostRead dst])
    d.readBuffer dst
```

No barriers are written manually. Changing `256` in the copy to `257` is a compile error, and omitting `writeBuffer` causes `submit` to reject reading unwritten memory.

## Requirements

- [elan](https://github.com/leanprover/elan) (Lean `4.37.1`)
- A C/C++ compiler (MinGW-w64 on Windows, Xcode 26 on macOS, or system `cc` on Linux)
- [Slang](https://github.com/shader-slang/slang/releases) `2026.14.1+` (`slangc`), only when compiling shaders with `LRHI.Slang` (Direct3D 12 also needs `dxcompiler` from the Vulkan SDK on Windows)

## Quick start

1. Create a Lean executable project:

   ```sh
   lake +leanprover/lean4:v4.37.1 new my_app exe
   cd my_app
   ```

2. Add `lrhi` to `lakefile.toml`:

   ```toml
   [[require]]
   name = "lrhi"
   git = "https://github.com/paq/LRHI"
   rev = "main"
   ```

3. Import `LRHI` in `Main.lean` and run `lake exe my_app`.

- Shaders: `import LRHI` builds without `slangc` or `dxcompiler`. To use `compute_shader` and `graphics_shader`, add `module` at the top of the file and write `meta import LRHI.Slang` (a plain `import LRHI.Slang` works without `module`, but links Lean's compiler into the executable).
- Further setup: See [Building](docs/building.md) for `slangc` lookup, optional modules, Lake options, and running LRHI's tests from a local checkout.

## License

Licensed under the Apache License 2.0. See [LICENSE](LICENSE) and [third_party/README.md](third_party/README.md).

## Trademarks

Vulkan is a registered trademark of the Khronos Group Inc. Direct3D is a trademark of the Microsoft group of companies. Metal is a trademark of Apple Inc., registered in the U.S. and other countries and regions. LRHI is not affiliated with or endorsed by any of them. All other trademarks are the property of their respective owners.
