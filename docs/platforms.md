# Platforms

## Feature support by backend

Core buffers, 2D/3D/cube/array textures, copies, compute shaders, rendering to textures and windows, graphics/compute/copy queues, and submission GPU timing (`DeviceOptions.timing` / `d.gpuTime`) are available on all three backends (subject to hardware and surface support). Optional and backend-specific features vary:

| Feature / API | Direct3D 12 | Vulkan 1.4 | Metal 4 |
| --- | --- | --- | --- |
| Software adapter (`allowSoftware` / `forceWarp`) | WARP (`allowSoftware` / `forceWarp`) | Software Vulkan (e.g. lavapipe) | No |
| Pipeline cache persistence (`pipelineCacheData` / `restorePipelineCache`) | Unsupported | Driver pipeline cache | Binary archive |
| Memory snapshot (`memorySnapshot`) | Local DXGI budget & usage | `VK_EXT_memory_budget` (else `none`) | Recommended working set, allocated, buffer/texture, and evicted bytes |
| Residency control (`setBufferResident` / `setTextureResident`) | Yes | No | Yes |
| Per-pass GPU timing (`.beginInterval` / `queryPassTimings`) | Unsupported (work runs) | Unsupported (work runs) | Yes (counter heap) |
| Per-pass render statistics (`D3D12.passStatistics`) | Yes | No | No |
| Variable-rate shading (`Draw.shadingRate`, `Draw.rateImage`) | Yes (device-dependent) | No | No |
| Geometry & tessellation (`RasterStages`) | No | Yes (device-dependent) | No |
| Ray queries & dispatch (`LRHI.MetalRay`) | No | No | Yes |
| Placement sparse resources (`LRHI.MetalSparse`) | No | No | macOS 26.4+ |
| Mesh & task shaders (`LRHI.MetalMesh`) | No | No | Apple7+ |
| Offline precompiled binaries (MTLB) | No | No | Yes |
| Cross-device resource transfer (`transferBuffer` / `transferTexture`) | No | No | Yes (same process & GPU) |
| Native validation message counts (`validationReport`) | Info queue | Khronos validation | Process log (`MTL_DEBUG_LAYER=1`, `.unsupported` count) |
| Display timing (`d.presentation`) | DXGI (exact refresh match) | `VK_GOOGLE_display_timing` | Yes |

Backend-specific behavior notes for portable code:

- Queues: Vulkan shares queues when the selected family exposes fewer than three. Direct3D 12 uses direct queues and serializes submissions when they share timing readback storage.
- Image descriptors: Direct3D 12 allocates up to 4096 image descriptors per frame.
- Push constants: Up to 32 words, subject to the Direct3D 12 root signature budget. Vulkan uses push constants, Direct3D 12 uses root constants, and Metal retains a small buffer per command until the frame completes.
- Point size: Point shaders should write `SV_PointSize` on Vulkan and Metal; guard this output and its assignment with `#ifndef LRHI_DXIL` for Direct3D 12.
- Indirect first instance: On Vulkan devices without `drawIndirectFirstInstance`, indirect records must set `firstInstance` to zero. Use zero for portability.
- Dynamic depth bias: Direct3D 12 requires dynamic depth bias support for nonzero bias in `.depthState`.
- Storage buffer alignment: Vulkan checks `minStorageBufferOffsetAlignment`; a 256-byte offset is portable.

## Choosing a GPU

`enumerateAdapters Metal.Device` returns adapter names and one-based indices without creating a logical device. Use `Vulkan.Device` or `D3D12.Device` for the corresponding backend. Indices belong to the current enumeration and may change after hot-plug.

- Set `DeviceOptions.adapterIndex` to select a candidate, or leave it at `0` for automatic selection. An explicit index never falls back to another GPU.
- Use `allowSoftware := true` to permit software fallback.
- On Direct3D 12, `forceWarp := true` calls `EnumWarpAdapter` directly and never falls back to hardware. It cannot be combined with a nonzero `adapterIndex`.

Inspect `d.capabilities` and `d.formatProperties .r32Float` for limits, usage flags, and render sample counts. Use `requirePresentation`, `requireWireframe`, and `requiredStorageFormats` in `DeviceOptions` to fail before the device callback if a requirement is unmet. Presentation support still depends on the particular surface and display server.

## Validation and diagnostics

Request `validation := true` at device creation to require native validation.

- Query `d.validationReport` for the collection status and `completionFailures`.
- A `.supported counts` result includes information, warning, and error totals.
- `.notRequested`, `.unsupported`, and `.incomplete` have no verified count. In these cases `report.errorCount?` is `none` and the compatibility query `d.validationErrors` raises an error.
- `d.diagnostics .info`, `.warning`, and `.error` expose retained messages.

Per-backend behavior:

- Vulkan: Counts every message and retains the last 64.
- Direct3D 12: Uses the debug info queue and reports dropped or unreadable messages as `.incomplete`.
- Metal: Set `MTL_DEBUG_LAYER=1` before starting the process. Metal exposes API diagnostics in the process log, so collection is `.unsupported` even with validation enabled. Check both the exit code and the log, including the validation startup banner. The report waits for outstanding Metal commit feedback and counts failed submissions separately; the latest 64 failures, including submission numbers, are available through `d.diagnostics .error`.

## Headless macOS clients

Metal loads dynamically on adapter enumeration or device creation. The static native shim needs only the system Objective-C runtime (`-lobjc`) and no separate dylib.

Clients using Lake should keep the macOS SDK library search path and omit `Metal`, `Foundation`, `QuartzCore`, and `AppKit` link flags on headless paths (other dependencies can still load these frameworks transitively).

## Backend-specific features

### Direct3D 12

#### Variable-rate shading

Direct3D 12 variable-rate shading uses `Draw.shadingRate` for a supported per-draw rate and `Draw.rateImage` for tier 2 tile overrides. Query `d.capabilities.rates` before encoding.

The rate image must be a single-sample `.r8Uint` map covering the target in hardware-sized tiles, with entries using Direct3D 12 shading-rate codes. Each draw restores `1×1` and detaches the image.

#### Render pass statistics

With `DeviceOptions.timing := true`, `D3D12.passStatistics d.native point index` polls the first 64 render passes per submission. Times are in nanoseconds from submission start.

- Pending submissions return `none`.
- A completed empty pass reports zero samples and vertices.
- Expired or out-of-range requests raise an error.

### Vulkan 1.4

#### Geometry and tessellation stages

Vulkan accepts `RasterStages` through `createGraphicsPipeline (stages := ...)` for unbound triangle pipelines using single-entry SPIR-V modules named `main`. Inter-stage links carry only built-in position.

Supply geometry, a paired hull and domain with matching input and output patch counts (`1`–`32`), or both. The backend checks device features, patch limits, and stage models.

### Metal 4

#### Per-pass GPU timing

On Metal 4, bracket work with `.beginInterval` and `.endInterval` inside a single submission or window frame. Markers can nest and must balance. They are independent of `DeviceOptions.timing`. Up to 256 intervals can be recorded per submission.

```lean
let point ← d.submit [
  .beginInterval "shadow", shadowPass, .endInterval,
  .beginInterval "scene", scenePass, .endInterval]
-- Poll this point from a later frame without waiting.
match ← d.queryPassTimings point with
| .ready timings =>
  for t in timings do IO.println s!"{t.name} took {t.durationNs} ns"
| .pending => pure ()
| other => IO.println (repr other)
```

- `startNs` and `endNs` are relative to the first boundary in the submission; LRHI converts GPU ticks using `d.passTimestampFrequency` (ticks per second).
- For a timeline spanning multiple submissions on the same device, poll `d.queryPassTimestamps point` for raw `startTick` and `endTick` values. Both queries share the same markers, readiness checks, and retention window.
- Samples measure boundaries at which prior commands have completed; the GPU can overlap later work. A marker can end a compute encoder and adds profiling cost.
- Metal recycles each in-flight frame's counter heap after its queue event and retains completed samples in opening order for the latest 64 submissions. Older points return `.expired`, submissions without markers return `.unmeasured`, unknown points return `.notSubmitted`, and invalid counter data returns `.unavailable`.
- On backends without pass counters, `passTimestampFrequency` returns `none`, timing queries return `.unsupported`, and the work still runs.

#### Offline shaders

On Metal, `GraphicsCode.vertex`, `GraphicsCode.fragment`, and `TargetCode.code` accept raw `MTLB` bytes or UTF-8 source. Supply the actual exported entry names and reflected slots. A library containing both stages can be passed in both fields. The binary path performs no source recompilation.

#### Sharing between device scopes

On Metal, `src.transferBuffer dst buffer` and `src.transferTexture dst texture` move an allocation between separate LRHI devices on the same physical GPU.

- The receiving device imports a shared event handle and waits for the producer's last use.
- Only the returned handle remains valid; initialization follows each mip and layer.
- Both devices must belong to the same process. Other backends reject transfers before ownership changes.

#### Ray queries and ray dispatch

Import `LRHI.MetalRay` and check `LRHI.Metal.Ray.supported d`.

- Use `withScene` with a triangle array and instance translations. The scene owns one BLAS, a TLAS, and a dedicated command queue; operations wait for completion.
- `sizes` reports allocation sizes and peak scratch bytes. `refit` keeps the triangle count fixed. `compact` completes the build and prevents further updates.
- `query` returns an optional hit per input with distance, primitive index, and instance index.
- `Scene.dispatch` compiles Metal compute functions for ray generation, miss, and closest hit. Each takes a pixel index and three local words. The shader table has one 16-byte record per group at offsets `0`, `16`, and `32` in that order, returning one packed `UInt32` per ray. Set `indirect := true` for a GPU-prepared indirect launch. The last compiled program is cached on the scene.

#### Placement sparse resources

Import `LRHI.MetalSparse`. On macOS 26.4 or later, `LRHI.Metal.Sparse.tileSize d` returns the supported `RGBA8` tile dimensions or `none`.

- `withPool d columns rows physical` allocates a placement heap with 64 KiB pages, a virtual buffer, and a tiled texture.
- Use `pool.withPage (.buffer index) physicalIndex` or `pool.withPage (.texture x y) physicalIndex`. Each lease allows synchronous whole-page transfers and unmaps on exit. Slots cannot overlap live leases.

#### Mesh and task shaders

Import `LRHI.MetalMesh`. `LRHI.Metal.Mesh` accepts Slang Metal output and reflection for resource-free `meshMain`, `pixelMain`, and optional `taskMain` stages.

- The synchronous `render` helper returns a 32×32 `RGBA8` image. It accepts 1D groups of up to 256 threads and grids of up to 65535 groups.
- Requires Slang `2026.21` or later, which emits `threadGroupSize` for mesh and amplification stages.
