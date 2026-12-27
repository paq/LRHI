# Building

## Build environment

- Windows: MinGW-w64 (`gcc` / `g++`), matching the ABI of Lean's runtime. Direct3D 12 shaders also require the `dxcompiler` library shipped in the Vulkan SDK for Windows.
- macOS: Xcode 26+ (macOS 26 SDK).
- Linux: Standard system `cc`. Native Wayland windows require `libglfw.so.3` from a Wayland build of GLFW 3.4+; offscreen runs need neither Wayland nor X11.
- `slangc` (`2026.14.1+`) compiles shaders used by `LRHI.Mipmaps`, `LRHI.Predication`, the GPU tests, and the triangle example. The root `lake build` needs neither `slangc` nor `dxcompiler`.

`LRHI.Slang` looks for `slangc` in this order:

1. The `SLANGC` environment variable
2. The Vulkan SDK
3. `PATH`

If the `slangc` bundled with your Vulkan SDK is older than `2026.14.1`, set `SLANGC` to a newer executable.

## Building and running tests

Run these commands from the repository root. The separate `lrhiTests` package in `tests/` depends on the local `lrhi` package. Applications that depend on `lrhi` do not inherit these executables.

```sh
# Build the library (LRHI and LRHI.Slang)
lake build

# Build LRHITest, smoke, triangle, and abicheck
lake -d tests build

# Cross-queue depth sampling and failure recovery (add --window on vulkan/d3d12 for present recovery)
lake -d tests exe queuecheck vulkan    # or d3d12, metal

# Full GPU smoke suite (also available as lake -d tests test -- vulkan --validation)
lake -d tests exe smoke vulkan --validation  # or d3d12, metal
                                             # --software allows WARP / lavapipe
                                             # --warp forces D3D12 WARP without hardware fallback
                                             # --window exercises presentation, resize and recreation
                                             # --per-step issues barriers immediately before each step
                                             # --stages tests Vulkan geometry and tessellation stages

# Windowed triangle example (runs until closed)
lake -d tests exe triangle vulkan      # or d3d12
```

### Additional test and benchmark executables

| Command | Purpose |
| --- | --- |
| `lake -d tests exe barrierbench <vulkan\|d3d12\|metal>` | Compares GPU time of grouped vs. per-step barriers |
| `lake -d tests exe planbench <vulkan\|d3d12\|metal> [--software]` | Measures CPU overhead of submission planning |
| `lake -d tests exe inputlog [seconds]` | Logs keyboard and mouse events from a window |
| `lake -d tests exe abicheck <vulkan\|d3d12\|metal>` | Generates C (Vulkan), C++ (D3D12), or Objective-C (Metal) static assertions checking Lean constants against headers |
| `lake -d tests exe borrowedWindows` | Windows desktop test for borrowed `HWND` and DirectComposition paths |
| `LEAN_MAIN_USE_THREAD=0 MTL_DEBUG_LAYER=1 lake -d tests exe borrowedMetal` | macOS test for borrowed `CAMetalLayer` / `NSView` (`LRHI_VISIBLE_TEST=1`, `LRHI_COVERED_TEST=1`) |
| `sh tests/HeadlessMetal.sh` | macOS check for headless framework loading and Metal validation fixtures |
| `MTL_DEBUG_LAYER=1 lake -d tests exe raySmoke` | Metal ray queries and ray dispatch smoke test |
| `MTL_DEBUG_LAYER=1 lake -d tests exe sparseSmoke` | macOS 26.4+ Metal placement sparse resources smoke test |
| `MTL_DEBUG_LAYER=1 SLANGC=/path/to/slangc lake -d tests exe meshSmoke` | Apple7+ Metal mesh/task shader smoke test |
| `LRHI_WINDOW=wayland lake -d tests exe smoke vulkan --validation --window` | Linux native Wayland presentation and resize test |

To test offline precompiled Metal shaders (`MTLB`) on macOS:

```sh
xcrun -sdk macosx metal -fmetal-math-mode=safe -ffp-contract=off tests/shaders/precompiled.metal -o tests/.lake/precompiled.metallib
LRHI_TEST_METALLIB="$PWD/tests/.lake/precompiled.metallib" MTL_DEBUG_LAYER=1 lake -d tests exe smoke metal --validation
```

## Releases

Push a tag matching the package version in `lakefile.lean` (for example, `v0.1.0`). The release workflow runs the same Linux, Windows, and macOS checks as pull requests, then publishes a GitHub Release with generated notes. Tags with a suffix such as `-rc.1` are marked as prereleases.

## Lake options

Pass package options with `-R -K<key>=<value>`. The test package forwards both options to LRHI. Clear them with `lake -R build` or `lake -d tests -R build` in the respective workspace.

| Option | Effect |
| --- | --- |
| `-KappKit=1` | On macOS, builds owned AppKit window support and links `AppKit`, `QuartzCore`, and `Metal` (e.g. `lake -d tests -R -KappKit=1 build smoke`). Enabled whenever `appKit` is set; off by default so headless clients stay framework-free. |
| `-KlrhiBuildDir=<dir>` | Overrides LRHI's build directory so a local checkout can be shared with another Lean toolchain (e.g. `lake -d tests -R '-KlrhiBuildDir=.lake/test-build' build`). |

## Modules

- `LRHI` — core typed API, backends, barrier planner, and formal proofs (no `slangc` required).
- `LRHI.Slang` — `compute_shader` and `graphics_shader` call `slangc` during elaboration. In a file starting with `module`, use `meta import LRHI.Slang` (or `public meta import LRHI.Slang`) so Lean's compiler stays out of the finished executable.
- Optional modules built on demand: `LRHI.Mipmaps` (mipmap generation and scalar upscaling; requires `slangc`), `LRHI.Predication` (conditional indirect drawing; requires `slangc`), `LRHI.Feedback`, `LRHI.StreamOutput`, `LRHI.MetalRay`, `LRHI.MetalSparse`, `LRHI.MetalMesh`.

For macOS framework linking in headless Lake clients, see [Headless macOS clients](platforms.md#headless-macos-clients).

## Repository layout

| Path | Contents |
| --- | --- |
| `LRHI/Core` | Uses, hazard rules, barrier planner, grouping, merging, handles, heaps, deferred destruction, window images, races, unwritten memory |
| `LRHI/Temporal`, `LRHI/Spec` | Temporal logic and safety/liveness specifications written in it |
| `LRHI/Resource.lean`, `LRHI/Shader.lean`, `LRHI/Command.lean`, `LRHI/Window.lean`, `LRHI/Input.lean`, `LRHI/Device.lean` | The typed Lean API |
| `LRHI/Slang.lean` | `compute_shader` and `graphics_shader` compile-time Slang integration |
| `LRHI/Shaders` | Slang and Metal shaders used by LRHI |
| `LRHI/Backend` | Lowering tables and native FFI declarations for Vulkan, Direct3D 12, and Metal |
| `LRHI/Mipmaps.lean`, `LRHI/Predication.lean`, `LRHI/Feedback.lean`, `LRHI/StreamOutput.lean`, `LRHI/MetalRay.lean`, `LRHI/MetalSparse.lean`, `LRHI/MetalMesh.lean` | Optional higher-level and backend-specific modules |
| `native` | Internal C, C++, and Objective-C shims |
| `examples/Triangle.lean`, `examples/shaders/triangle.slang` | Windowed triangle example |
| `tests/litmus` | Compares LRHI's hazard rules with Khronos's memory model |
| `tests` | Compile-time tests, axiom audit, smoke suite, ABI check, benchmarks |
