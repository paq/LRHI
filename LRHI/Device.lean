module

public import LRHI.Command
public import LRHI.Used
public import LRHI.Core.Heap
public import LRHI.Core.Batch
public import LRHI.Core.Swapchain
public import LRHI.Window

/-!
# Device

Submissions publish resource uses after the backend accepts the work. A failed
presentation leaves that submission visible and forces swapchain reconfiguration.

A device must be used from one thread at a time.
-/

public section

namespace LRHI

/-- A native object to destroy later. -/
inductive Garbage where
  | buffer (native : NativeRef)
  | texture (native : NativeRef)
  | pipeline (native : NativeRef)

structure DeviceFault where
  reason : String
  submitted : Point
  deriving Repr, BEq

/-- A named interval relative to the first GPU boundary in its submission. -/
structure PassTiming where
  name : String
  startNs : Nat
  endNs : Nat
  deriving Repr, DecidableEq

def PassTiming.durationNs (t : PassTiming) : Nat := t.endNs - t.startNs

/-- Unscaled device counters. Compare ticks only on the same device. -/
structure PassTimestamp where
  name : String
  startTick : UInt64
  endTick : UInt64
  deriving Repr, DecidableEq

inductive PassTimingResult (α : Type := PassTiming) where
  | unsupported
  | notSubmitted
  | unmeasured
  | pending
  | expired
  /-- The GPU completed, but one or more counter samples were invalid. -/
  | unavailable
  | ready (intervals : Array α)
  deriving Repr, DecidableEq

/-- Keep counter results independent of the transient command allocator ring. -/
def passTimingHistory : Nat := 64

structure PassRange where
  name : String
  first : Nat
  last : Nat
  deriving Repr, DecidableEq

structure PassCapture where
  ranges : Array PassRange
  frequency : Nat
  resolve : IO (Array UInt64)

private def decodePassTicks (ranges : Array PassRange) (frequency : Nat) (ticks : Array UInt64)
    (interval : UInt64 → String → UInt64 → UInt64 → α) : PassTimingResult α := Id.run do
  let some origin := ticks[0]? | return .unavailable
  if frequency == 0 || origin == 0 || ticks.size != 2 * ranges.size then return .unavailable
  let mut previous := origin
  for t in ticks do
    if t < previous then return .unavailable
    previous := t
  let mut results := #[]
  for r in ranges do
    let some start := ticks[r.first]? | return .unavailable
    let some stop := ticks[r.last]? | return .unavailable
    if r.first ≥ r.last then return .unavailable
    results := results.push (interval origin r.name start stop)
  return .ready results

/-- Convert absolute ticks after subtracting the common origin. Natural-number
arithmetic avoids overflow and loss of precision with large clock values. -/
def PassTiming.fromTicks (ranges : Array PassRange) (frequency : Nat) (ticks : Array UInt64) :
    PassTimingResult PassTiming :=
  decodePassTicks ranges frequency ticks fun origin name start stop =>
    let ns := fun t : UInt64 => ((t.toNat - origin.toNat) * 1000000000 + frequency / 2) / frequency
    ⟨name, ns start, ns stop⟩

def PassTimestamp.fromTicks (ranges : Array PassRange) (frequency : Nat) (ticks : Array UInt64) :
    PassTimingResult PassTimestamp :=
  decodePassTicks ranges frequency ticks fun _ => PassTimestamp.mk

structure DeviceState where
  closed : Bool := false
  suballocate : Bool := false
  frames : Nat := 3
  arena : Arena UInt64 NativeRef := {}
  placements : Std.HashMap NativeRef Placement := {}
  passCaptures : Std.HashMap Point PassCapture := {}
  compiling : Nat := 0
  fault : Option DeviceFault := none
  buffers : BufferTable := {}
  textures : TextureTable := {}
  pipelines : PipelineTable := {}
  cells : Cells CellKey := {}
  /-- What has been written since it was created. -/
  written : Std.HashSet CellKey := {}
  /-- Initialized byte intervals of each live buffer. -/
  writtenRanges : Std.HashMap BufferHandle ByteRanges := {}
  /-- Last submission that uses each buffer. A buffer never submitted is absent. -/
  lastUse : Std.HashMap BufferHandle Point := {}
  evicted : Std.HashSet NativeRef := {}
  pipelineUse : Std.HashMap NativeRef Point := {}
  textureUse : Std.HashMap TextureHandle Point := {}
  retired : RetireQueue Garbage := {}
  submitted : Point := 0
  /-- The window image of the frame being built, if there is one. -/
  frame : Option TextureHandle := none
  /-- How the next submissions group their barriers. -/
  grouping : Grouping := .gathered
  merging : Bool := true
  lastBarriers : Nat × Nat := (0, 0)

/-- A device on the backend `δ`. The scope `σ` ties its resources to it. -/
structure Device (σ : Type) (δ : Type) [Backend δ] where
  /-- Only `withDevice` opens devices. -/
  private mk ::
  native : δ
  state : IO.Ref DeviceState

namespace Device

variable {σ δ : Type} [Backend δ]

private def orThrow {α : Type} : Except Error α → IO α
  | .ok a => pure a
  | .error e => throw (IO.userError s!"LRHI: {e}")

/-- The first terminal backend error and the last submission accepted before it. -/
def faultReport (d : Device σ δ) : IO (Option DeviceFault) := return (← d.state.get).fault

private def requireOpen (d : Device σ δ) : IO Unit := do
  if (← d.state.get).closed then throw (IO.userError "LRHI: device closed")

def requireOperational (d : Device σ δ) : IO Unit := do
  d.requireOpen
  if let some fault ← d.faultReport then throw (IO.userError fault.reason)

private def checkedIO {α : Type} (d : Device σ δ) (operation : IO α) : IO α := do
  d.requireOperational
  try operation
  catch e =>
    let reason := e.toString
    if reason.startsWith "LRHI device lost:" then
      d.state.modify fun st => { st with
        fault := st.fault.orElse fun _ => some ⟨reason, st.submitted⟩ }
    throw e

def adapterName (d : Device σ δ) : IO String := do
  d.requireOpen
  Backend.adapterName d.native

def capabilities (d : Device σ δ) : IO Capabilities := do
  let mask ← d.checkedIO <| Backend.capabilities d.native
  return { maxTextureExtent := min maxTextureExtent (mask &&& 0xffff).toNat
           maxViewports := min 16 ((mask >>> 16) &&& 255).toNat
           wireframe := mask &&& 0x1000000 != 0
           presentation := mask &&& 0x2000000 != 0
           rates := { tier := ((mask >>> 26) &&& 3).toNat
                      tile := ((mask >>> 28) &&& 7).toNat * 8
                      additional := mask &&& 0x80000000 != 0 } }

def formatProperties (d : Device σ δ) (format : Format) : IO FormatProperties := do
  let mask ← d.checkedIO <| Backend.formatProperties d.native format
  return { sampled := format != .d32FloatS8 && mask &&& 16 != 0
           storage := format == .r32Float && mask &&& 32 != 0
           viewFormat := if mask &&& 64 != 0 then format.colorPartner else none
           renderSamples := if format.colorRenderable || format.isDepth then
             [1, 2, 4, 8].filter (fun n => mask.toNat &&& n != 0) else [] }

inductive Severity where
  | info | warning | error
  deriving Repr, DecidableEq

/-- Snapshot of retained driver messages. Vulkan keeps the last 64 messages.
Metal exposes submission failures here. Its API validation layer uses the process log. -/
def diagnostics (d : Device σ δ) (severity : Severity) : IO (Array String) := do
  d.requireOpen
  Backend.diagnostics d.native (match severity with | .info => 0 | .warning => 1 | .error => 2)

/-- Validation availability and independent submission failures. On Metal this waits
for outstanding commit feedback, which can arrive after the timeline signal.
This query remains usable after device loss. -/
def validationReport (d : Device σ δ) : IO ValidationReport := do
  d.requireOpen
  Backend.validationReport d.native

/-- Compatibility query for callers requiring a count. Fails explicitly when the
platform cannot supply one. Use `validationReport` to handle that case directly. -/
def validationErrors (d : Device σ δ) : IO Nat := do
  let report ← d.validationReport
  let some n := report.errorCount? | throw (IO.userError s!"LRHI: {report.summary}")
  return n

private def destroyNative (d : Device σ δ) : Garbage → IO Unit
  | .buffer n => Backend.destroyBuffer d.native n
  | .texture n => Backend.destroyTexture d.native n
  | .pipeline n => Backend.destroyPipeline d.native n

/-- Latest completed timeline point, sampled without waiting for GPU work. -/
def completedValue (d : Device σ δ) : IO Point := do
  return (← d.checkedIO <| Backend.completed d.native).toNat

inductive SubmissionStatus where
  | notSubmitted
  | pending
  | complete
  deriving BEq, DecidableEq, Repr

/-- Point zero is the initial, already completed timeline value. -/
def submissionStatus (submitted completed point : Point) : SubmissionStatus :=
  if point > submitted then .notSubmitted
  else if point > completed then .pending
  else .complete

/-- Poll a point on this device without waiting or collecting retired resources. -/
def queryTimelinePoint (d : Device σ δ) (point : Point) : IO SubmissionStatus := do
  let submitted := (← d.state.get).submitted
  return submissionStatus submitted (← d.completedValue) point

/-- Latest submission that used this buffer. Zero means it has not been
submitted. This neither waits nor advances the device's completion state. -/
def lastBufferUse {desc : BufferDesc} (d : Device σ δ) (b : Buffer σ desc) : IO Point := do
  d.requireOperational
  let st ← d.state.get
  discard <| orThrow (b.lookup st.buffers "buffer for last use")
  return st.lastUse.getD b.handle 0

/-- Release the destroyed resources that the GPU has finished with. -/
def collect (d : Device σ δ) : IO Unit := do
  let completed ← d.completedValue
  let st ← d.state.get
  let (done, retired) := st.retired.collect { graphics := completed }
  d.state.set { st with retired }
  for (_, g) in done do
    d.destroyNative g
    let native := match g with | .buffer n | .texture n | .pipeline n => n
    let current ← d.state.get
    if let some p := current.placements[native]? then
      let (heap, arena) := current.arena.release p
      d.state.set { current with arena, placements := current.placements.erase native }
      if let some h := heap then Backend.destroyHeap d.native h

/-- Wait for the GPU to reach a submission. -/
def wait (d : Device σ δ) (point : Point) : IO Unit := do
  d.requireOperational
  if (← d.state.get).submitted < point then
    orThrow (.error (.invalid "waiting for a point that was never submitted"))
  d.checkedIO <| Backend.wait d.native point.toUInt64
  d.collect

/-- How many nanoseconds the GPU took for a submission. Waits for it. The device must have been opened
with `timing`, and only the last few submissions are known. -/
def gpuTime (d : Device σ δ) (point : Point) : IO Nat := do
  d.wait point
  return (← d.checkedIO <| Backend.gpuTime d.native point.toUInt64).toNat

/-- GPU timestamp ticks per second, or none when pass counters are unavailable.
Pass intervals are enabled by markers, independently of whole-submission timing. -/
def passTimestampFrequency (d : Device σ δ) : IO (Option Nat) := do
  let frequency ← d.checkedIO <| Backend.timestampFrequency d.native
  return if frequency == 0 then none else some frequency.toNat

private def queryPassCounters (d : Device σ δ) (point : Point)
    (decode : Array PassRange → Nat → Array UInt64 → PassTimingResult α) : IO (PassTimingResult α) := do
  let st ← d.state.get
  if point == 0 || point > st.submitted then return .notSubmitted
  if (← d.passTimestampFrequency).isNone then return .unsupported
  if point + passTimingHistory ≤ st.submitted then return .expired
  let some capture := st.passCaptures[point]? | return .unmeasured
  if (← d.completedValue) < point then return .pending
  let samples ← d.checkedIO capture.resolve
  return decode capture.ranges capture.frequency samples

/-- Poll without waiting. Results are in opening-marker order and are valid for
the most recent `passTimingHistory` submissions, including window frames. -/
def queryPassTimings (d : Device σ δ) (point : Point) : IO (PassTimingResult PassTiming) :=
  d.queryPassCounters point PassTiming.fromTicks

/-- Poll the same intervals in raw GPU ticks, retaining their device clock
origin across submissions. Use `passTimestampFrequency` for ticks per second. -/
def queryPassTimestamps (d : Device σ δ) (point : Point) : IO (PassTimingResult PassTimestamp) :=
  d.queryPassCounters point PassTimestamp.fromTicks

/-- Choose how later submissions group their barriers. The results are the same either way. -/
def setGrouping (d : Device σ δ) (grouping : Grouping) : IO Unit := do
  d.requireOperational
  d.state.modify ({ · with grouping })

/-- Coalesce adjacent texture barriers with identical scopes and layouts. -/
def setMerging (d : Device σ δ) (enabled : Bool) : IO Unit := do
  d.requireOperational
  d.state.modify fun st => { st with merging := enabled }

/-- Barrier calls in the last submission, and the barriers in them. -/
def lastBarriers (d : Device σ δ) : IO (Nat × Nat) := return (← d.state.get).lastBarriers

structure MemorySnapshot where
  budget : Nat
  allocated : Nat
  buffers : Nat
  textures : Nat
  evicted : Nat
  deriving Repr

/-- Live resources exclude swapchain images and deferred releases. -/
def memorySnapshot (d : Device σ δ) : IO (Option MemorySnapshot) := do
  d.requireOperational
  let budget ← Backend.memoryInfo d.native 0 0
  if budget == 0 then return none
  let st ← d.state.get
  let mut buffers := 0
  let mut textures := 0
  let mut evicted := 0
  for slot in st.buffers.slots do
    if let some b := slot.value then
      let size := (← Backend.memoryInfo d.native b.native 2).toNat
      buffers := buffers + size
      if st.evicted.contains b.native then evicted := evicted + size
  for slot in st.textures.slots do
    if let some t := slot.value then
      if let some h := st.frame then
        if (st.textures.get? h).any (·.native == t.native) then continue
      let size := (← Backend.memoryInfo d.native t.native 3).toNat
      textures := textures + size
      if st.evicted.contains t.native then evicted := evicted + size
  return some ⟨budget.toNat, (← Backend.memoryInfo d.native 0 1).toNat, buffers, textures, evicted⟩

private def canEvict (last completed : Point) : Bool := last ≤ completed

#guard !canEvict 9 8
#guard canEvict 9 9
#guard canEvict 0 10

private def changeResidency (d : Device σ δ) (n : NativeRef) (last : Point) (texture resident : Bool) : IO Unit := do
  d.requireOperational
  if !resident && (← d.state.get).placements.contains n then
    throw (IO.userError "cannot evict an individual resource from a shared heap")
  if !resident && !canEvict last (← d.completedValue) then orThrow (.error (.invalid "allocation in use"))
  if (← d.state.get).evicted.contains n != resident then return
  d.checkedIO <| Backend.setResident d.native n texture resident
  d.state.modify fun st => { st with evicted :=
    if resident then st.evicted.erase n else st.evicted.insert n }

def bufferResident {desc : BufferDesc} (d : Device σ δ) (b : Buffer σ desc) : IO Bool := do
  let st ← d.state.get
  let info ← orThrow (b.lookup st.buffers "buffer residency")
  return !st.evicted.contains info.val.native

def textureResident {desc : TextureDesc} (d : Device σ δ) (t : Texture σ desc) : IO Bool := do
  let st ← d.state.get
  let info ← orThrow (t.lookup st.textures "texture residency")
  return !st.evicted.contains info.val.native

def setBufferResident {desc : BufferDesc} (d : Device σ δ) (b : Buffer σ desc) (resident : Bool) : IO Unit := do
  let st ← d.state.get
  let info ← orThrow (b.lookup st.buffers "buffer residency")
  d.changeResidency info.val.native (st.lastUse.getD b.handle 0) false resident

def setTextureResident {desc : TextureDesc} (d : Device σ δ) (t : Texture σ desc) (resident : Bool) : IO Unit := do
  let st ← d.state.get
  let info ← orThrow (t.lookup st.textures "texture residency")
  if st.frame == some t.handle then orThrow (.error (.invalid "frame image residency"))
  d.changeResidency info.val.native (st.textureUse.getD t.handle 0) true resident

private def placed (d : Device σ δ) (needs : NativeNeeds) (make : (heap : NativeRef) → (offset : UInt64) → IO NativeRef) :
    IO (NativeRef × Option Placement) := do
  if h : 0 < needs.size ∧ 0 < needs.align ∧ needs.size ≤ Arena.largest ∧ needs.alone = false then
    let st ← d.state.get
    let (heap, p, arena) ← match st.arena.alloc needs.pool needs.size needs.align with
      | some found => pure found
      | none => do
        let heap ← Backend.createHeap d.native needs.pool (st.arena.nextCapacity needs.pool needs.size).toUInt64
        pure (st.arena.allocIn heap needs.pool needs.size needs.align h.1 h.2.1)
    try
      let native ← make heap p.block.offset.toUInt64
      d.state.modify fun current => { current with arena, placements := current.placements.insert native p }
      return (native, some p)
    catch e =>
      let (extra, arena) := arena.release p
      d.state.modify ({ · with arena })
      if let some h := extra then Backend.destroyHeap d.native h
      throw e
  return (← make 0 0, none)

def createBuffer (d : Device σ δ) (desc : BufferDesc)
    (valid : desc.Valid := by lrhi_auto) : IO (Buffer σ desc) := do
  let make := Backend.createBuffer d.native desc.size.toUInt64 desc.memory
  let native ← d.checkedIO do
    if (← d.state.get).suballocate && desc.memory == .gpu then
      return (← d.placed (← Backend.bufferNeeds d.native desc.size.toUInt64 desc.memory) make).1
    make 0 0
  d.state.modifyGet fun st =>
    let (buffers, handle) := st.buffers.insert ⟨desc, valid, native, []⟩
    (Internal.buffer handle,
      { st with buffers, cells := st.cells.insert (.buffer handle) (.fresh .linear) })

private def checkedViews (δ : Type) [Backend δ] (base : Format) (requested supported : Option Format) :
    IO (Option TextureViews) := do
  let some alternate := requested | return none
  if alternate == base then return none
  unless requested == base.colorPartner && requested == supported do
    orThrow (.error (.invalid "incompatible or unsupported texture view format"))
  return some ⟨alternate, (Backend.format δ base).value.toUInt32, (Backend.format δ alternate).value.toUInt32⟩

/-- Supply the most frequent color or depth/stencil clear for a target in
its base view format. The first use still has to write the texture. -/
def createTexture (d : Device σ δ) (desc : TextureDesc)
    (valid : desc.Valid := by lrhi_auto) (viewFormat : Option Format := none)
    (optimizedClear : Option OptimizedClear := none) : IO (Texture σ desc) := do
  if desc.depth == 0 || (desc.depth > 1 && (desc.layers != 1 || desc.samples != 1 ||
      desc.width > 2048 || desc.height > 2048 || desc.depth > 2048 || desc.renderTarget || desc.storage ||
      desc.format.isDepth || desc.format == .bc1RgbaUnorm)) then
    orThrow (.error (.invalid "invalid 3D texture dimensions or usage"))
  if desc.format.isDepth && (desc.layers != 1 || desc.mips != 1) then
    orThrow (.error (.invalid "depth requires one layer and mip"))
  if desc.samples > 1 then
    unless (← d.formatProperties desc.format).renderSamples.contains desc.samples do
      orThrow (.error (.invalid "unsupported texture sample count"))
  let views ← if viewFormat.isSome then do
      let props ← d.formatProperties desc.format
      checkedViews δ desc.format viewFormat props.viewFormat
    else pure none
  let allocator ← match optimizedClear with
    | none => pure (Backend.createTexture d.native desc.format)
    | some clear => do
      match clear with
      | .color r g b a =>
        unless desc.renderTarget && r.toFloat32.isFinite && g.toFloat32.isFinite &&
            b.toFloat32.isFinite && a.toFloat32.isFinite do
          orThrow (.error (.invalid "invalid optimized color clear"))
      | .depth z ref =>
        unless desc.format.isDepth && 0 ≤ z && z ≤ 1 && (ref == 0 || desc.format == .d32FloatS8) do
          orThrow (.error (.invalid "invalid optimized depth/stencil clear"))
      pure (Backend.createTextureWithClear d.native desc.format clear)
  let make := allocator desc.width.toUInt32
    desc.height.toUInt32 desc.mips.toUInt32 desc.layers.toUInt32 desc.depth.toUInt32 (desc.renderTarget || desc.format.isDepth) desc.storage desc.samples.toUInt32
    ((views.map (·.alternateCode)).getD 0)
  let native ← d.checkedIO do
    if (← d.state.get).suballocate && desc.samples == 1 then
      let needs ← Backend.textureNeeds d.native desc.format desc.width.toUInt32
        desc.height.toUInt32 desc.mips.toUInt32 desc.layers.toUInt32 desc.depth.toUInt32 (desc.renderTarget || desc.format.isDepth) desc.storage desc.samples.toUInt32
        ((views.map (·.alternateCode)).getD 0)
      return (← d.placed needs make).1
    make 0 0
  -- Its cells are left out of the map: an absent cell is an untouched texture.
  d.state.modifyGet fun st =>
    let (textures, handle) := st.textures.insert ⟨desc, valid, native, views⟩
    (Internal.texture handle, { st with textures })

/-- Move exclusive ownership after the producer's shared event signals. -/
def transferBuffer {τ : Type} {desc : BufferDesc} (src : Device σ δ) (dst : Device τ δ)
    (b : Buffer σ desc) : IO (Buffer τ desc) := do
  src.requireOperational
  dst.requireOperational
  let st ← src.state.get
  let info ← orThrow (b.lookup st.buffers "transfer buffer")
  if st.evicted.contains info.val.native then throw (IO.userError "evicted allocation")
  if st.placements.contains info.val.native then throw (IO.userError "cannot transfer a shared heap allocation")
  src.checkedIO <| Backend.transfer src.native dst.native info.val.native (st.lastUse.getD b.handle 0).toUInt64
  let key := CellKey.buffer b.handle
  src.state.set { st with
    buffers := st.buffers.erase b.handle, lastUse := st.lastUse.erase b.handle
    cells := st.cells.erase key, written := st.written.erase key
    writtenRanges := st.writtenRanges.erase b.handle }
  dst.state.modifyGet fun current =>
    let (buffers, handle) := current.buffers.insert info.val
    let written := if st.written.contains key then current.written.insert (.buffer handle) else current.written
    let writtenRanges := match st.writtenRanges[b.handle]? with
      | some rs => current.writtenRanges.insert handle rs
      | none => current.writtenRanges
    (Internal.buffer handle, { current with
      buffers, written, writtenRanges
      cells := current.cells.insert (.buffer handle) (.fresh .linear) })

def transferTexture {τ : Type} {desc : TextureDesc} (src : Device σ δ) (dst : Device τ δ)
    (t : Texture σ desc) : IO (Texture τ desc) := do
  src.requireOperational
  dst.requireOperational
  let st ← src.state.get
  let info ← orThrow (t.lookup st.textures "transfer texture")
  if st.frame == some t.handle then throw (IO.userError "cannot transfer a frame image")
  if st.evicted.contains info.val.native then throw (IO.userError "evicted allocation")
  if st.placements.contains info.val.native then throw (IO.userError "cannot transfer a shared heap allocation")
  src.checkedIO <| Backend.transfer src.native dst.native info.val.native (st.textureUse.getD t.handle 0).toUInt64
  let keys := (List.range desc.mips).flatMap fun mip =>
    (List.range desc.layers).map fun layer => CellKey.texture t.handle mip layer
  src.state.set { st with
    textures := st.textures.erase t.handle, textureUse := st.textureUse.erase t.handle
    cells := keys.foldl (·.erase ·) st.cells, written := keys.foldl (·.erase ·) st.written }
  dst.state.modifyGet fun current =>
    let (textures, handle) := current.textures.insert info.val
    let written := keys.foldl (init := current.written) fun w key =>
      match key with
      | .texture _ m l => if st.written.contains key then w.insert (.texture handle m l) else w
      | _ => w
    (Internal.texture handle, { current with textures, written })

/-- Begin a new logical lifetime on the same allocation. Equal byte length and
memory class let every backend keep the native buffer. Usage may change. The
previous handle expires, while the barrier planner retains the last access. -/
def aliasBuffer {old : BufferDesc} (d : Device σ δ) (b : Buffer σ old) (desc : BufferDesc)
    (valid : desc.Valid := by lrhi_auto)
    (_compatible : desc.size = old.size ∧ desc.memory = old.memory := by lrhi_auto) :
    IO (Buffer σ desc) := do
  d.requireOperational
  let st ← d.state.get
  let info ← orThrow (b.lookup st.buffers "buffer alias")
  d.wait (st.lastUse.getD b.handle 0)
  d.state.modifyGet fun current =>
    let (buffers, handle) := (current.buffers.erase b.handle).insert ⟨desc, valid, info.val.native, []⟩
    let key := CellKey.buffer b.handle
    let cells := (current.cells.erase key).insert (.buffer handle) (current.cells.get key)
    (Internal.buffer handle, { current with
      buffers, cells, written := current.written.erase key
      writtenRanges := current.writtenRanges.erase b.handle
      lastUse := current.lastUse.erase b.handle })

/-- Reuse the exact texture allocation, retaining each mip's physical layout
but none of the previous logical contents. Swapchain images belong to the host. -/
def aliasTexture {desc : TextureDesc} (d : Device σ δ) (t : Texture σ desc) : IO (Texture σ desc) := do
  d.requireOperational
  let st ← d.state.get
  let info ← orThrow (t.lookup st.textures "texture alias")
  if st.frame == some t.handle then orThrow (.error (.invalid "cannot alias a frame image"))
  d.wait st.submitted
  d.state.modifyGet fun current =>
    let (textures, handle) := (current.textures.erase t.handle).insert info.val
    let (cells, written) := Id.run do
      let mut cells := current.cells
      let mut written := current.written
      for mip in [:desc.mips] do
        for layer in [:desc.layers] do
          let key := CellKey.texture t.handle mip layer
          if let some cell := cells[key]? then
            cells := (cells.erase key).insert (.texture handle mip layer) cell
          written := written.erase key
      return (cells, written)
    (Internal.texture handle, { current with textureUse := current.textureUse.erase t.handle, textures, cells, written })

/-- Invalidate the buffer now, and free its memory once the GPU has finished with it. -/
def destroyBuffer {desc : BufferDesc} (d : Device σ δ) (b : Buffer σ desc) : IO Unit := do
  d.requireOperational
  let st ← d.state.get
  let info ← orThrow (b.lookup st.buffers "destroyed buffer")
  d.state.set { st with
    evicted := st.evicted.erase info.val.native
    buffers := st.buffers.erase b.handle
    cells := st.cells.erase (.buffer b.handle)
    written := st.written.erase (.buffer b.handle)
    writtenRanges := st.writtenRanges.erase b.handle
    lastUse := st.lastUse.erase b.handle
    retired := st.retired.retire { graphics := st.lastUse.getD b.handle 0 } (.buffer info.1.native) }
  d.collect

/-- Invalidate the texture now, and free its memory once the GPU has finished with it. -/
def destroyTexture {desc : TextureDesc} (d : Device σ δ) (t : Texture σ desc) : IO Unit := do
  d.requireOperational
  let st ← d.state.get
  let info ← orThrow (t.lookup st.textures "destroyed texture")
  if st.frame == some t.handle then
    orThrow (.error (.invalid "destroying the image of a frame"))
  let keys := (List.range desc.mips).flatMap fun mip =>
    (List.range desc.layers).map fun layer => CellKey.texture t.handle mip layer
  d.state.set { st with
    evicted := st.evicted.erase info.val.native
    textureUse := st.textureUse.erase t.handle
    textures := st.textures.erase t.handle
    cells := keys.foldl (·.erase ·) st.cells
    written := keys.foldl (·.erase ·) st.written
    retired := st.retired.retire { graphics := st.textureUse.getD t.handle 0 } (.texture info.1.native) }
  d.collect

/-- Remove a pipeline from the table, and free it once the GPU has finished with it. -/
private def retirePipeline (d : Device σ δ) (h : PipelineHandle) (native : NativeRef) : IO Unit := do
  d.requireOperational
  d.state.modify fun st => { st with
    pipelines := st.pipelines.erase h
    pipelineUse := st.pipelineUse.erase native
    retired := st.retired.retire { graphics := st.pipelineUse.getD native 0 } (.pipeline native) }
  d.collect

/-- The code for this backend. -/
private def codeFor {α : Type} (δ : Type) [Backend δ] (name : String)
    (code : ShaderTarget → Except String α) : IO α :=
  match code (Backend.target δ) with
  | .ok code => pure code
  | .error e => orThrow (.error (.invalid s!"shader `{name}` was not compiled for this backend: {e}"))

private def nativeBindings (target : ShaderTarget) (bindings : List Binding) (slots : List UInt32)
    (descriptors : List DescriptorLocation) : IO (List NativeBinding) := do
  if slots.length != bindings.length then
    orThrow (.error (.invalid "a shader whose slots do not match its bindings"))
  unless descriptors.isEmpty || descriptors.length == bindings.length do
    orThrow (.error (.invalid "descriptor coordinates do not match shader bindings"))
  let mut previous : Option (Binding × UInt32 × UInt32) := none
  let mut occupied : List (UInt32 × UInt32 × String) := []
  let mut result := #[]
  for b in bindings, slot in slots, i in [:bindings.length] do
    let loc := descriptors[i]?.getD ⟨0, slot, 0⟩
    let space := match target with | .spirv => loc.set | .dxil => loc.registerSpace | .metal => 0
    if let .metal := target then
      let limit := if b.kind.isSampler then 16 else maxBindings
      unless slot.toNat + b.arrayIndex < limit do
        orThrow (.error (.invalid s!"Metal slot for `{b.name}` exceeds the argument table"))
    if let .spirv := target then
      unless loc.binding == slot do orThrow (.error (.invalid s!"Vulkan binding mismatch for `{b.name}`"))
    if !descriptors.isEmpty && b.kind != .pushConstants && b.arrayIndex == 0 then
      if let some (_, _, name) := occupied.find? (fun (s, n, _) => s == loc.set && n == loc.binding) then
        orThrow (.error (.invalid s!"descriptor set {loc.set} binding {loc.binding} collides: {name} and {b.name}"))
      occupied := (loc.set, loc.binding, b.name) :: occupied
    if b.arrayIndex != 0 then
      let some (prev, base, prevSpace) := previous | orThrow (.error (.invalid "missing first array element"))
      unless b.kind.isImage && b.kind == prev.kind && b.name == prev.name &&
          b.arrayIndex == prev.arrayIndex + 1 && slot == base && space == prevSpace do
        orThrow (.error (.invalid "invalid resource array binding"))
    previous := some (b, slot, space)
    result := result.push ({
      kind := b.kind.code.toUInt64, slot := slot.toUInt64,
      size := b.minSize.toUInt64, arrayIndex := b.arrayIndex.toUInt64, space := space.toUInt64 } : NativeBinding)
  let pushes := bindings.filter (·.kind == .pushConstants)
  if pushes.length > 1 then orThrow (.error (.invalid "multiple push constant blocks"))
  if let some push := pushes.head? then
    if push.minSize / 4 + (bindings.length - 1) * 2 > 64 then
      orThrow (.error (.invalid "push constants exceed the portable root signature budget"))
  return result.toList

inductive CompilationStatus where
  | compiling
  | ready
  | failed (reason : String)
  | closed
  deriving Repr, BEq

/-- The worker produces a native pipeline. Only the owner thread publishes its handle. -/
structure Compilation (α : Type) where
  private mk ::
  private task : Task (Except IO.Error NativeRef)
  private consumed : IO.Ref Bool
  private publish : NativeRef → IO α

def Compilation.status {α : Type} (job : Compilation α) : IO CompilationStatus := do
  if ← job.consumed.get then return .closed
  unless ← IO.hasFinished job.task do return .compiling
  return match ← IO.wait job.task with
    | .ok _ => .ready
    | .error e => .failed e.toString

def Compilation.take {α : Type} (job : Compilation α) : IO α := do
  if ← job.consumed.get then throw (IO.userError "compilation already closed")
  match ← IO.wait job.task with
  | .error e => throw e
  | .ok native =>
    let result ← job.publish native
    job.consumed.set true
    return result

private def compileScoped {α β : Type} (d : Device σ δ) (compile : IO NativeRef)
    (publish : NativeRef → IO α) (act : Compilation α → IO β) : IO β := do
  d.requireOperational
  let consumed ← IO.mkRef false
  let task ← IO.asTask compile (prio := .dedicated)
  d.state.modify fun st => { st with compiling := st.compiling + 1 }
  try act ⟨task, consumed, publish⟩
  finally
    let result ← IO.wait task
    d.state.modify fun st => { st with compiling := st.compiling - 1 }
    if let .error e := result then
      if e.toString.startsWith "LRHI device lost:" then
        d.state.modify fun st => { st with fault := st.fault.orElse fun _ => some ⟨e.toString, st.submitted⟩ }
    unless ← consumed.swap true do
      if let .ok native := result then Backend.destroyPipeline d.native native

def pipelineCacheData (d : Device σ δ) : IO ByteArray := do
  if (← d.state.get).compiling != 0 then throw (IO.userError "compilation in progress")
  d.checkedIO (Backend.pipelineCacheData d.native)

def restorePipelineCache (d : Device σ δ) (data : ByteArray) : IO Unit := do
  if (← d.state.get).compiling != 0 then throw (IO.userError "compilation in progress")
  d.checkedIO (Backend.restorePipelineCache d.native data)

private def compileCompute {i : ShaderInterface} (d : Device σ δ) (shader : ComputeShader i) : IO NativeRef := do
  let code ← codeFor δ shader.entry shader.code
  let bindings ← nativeBindings (Backend.target δ) i.bindings code.slots shader.descriptors
  Backend.createComputePipeline d.native code.code shader.entry bindings

def createComputePipeline {i : ShaderInterface} (d : Device σ δ) (shader : ComputeShader i) :
    IO (ComputePipeline σ i) := do
  let native ← d.checkedIO <| d.compileCompute shader
  d.state.modifyGet fun st =>
      let (pipelines, handle) := st.pipelines.insert ⟨.compute i, native⟩
      (Internal.computePipeline handle, { st with pipelines })

def withComputeCompilation {β : Type} {i : ShaderInterface} (d : Device σ δ) (shader : ComputeShader i)
    (act : Compilation (ComputePipeline σ i) → IO β) : IO β :=
  d.compileScoped (d.compileCompute shader) (fun native =>
    d.state.modifyGet fun st =>
      let (pipelines, handle) := st.pipelines.insert ⟨.compute i, native⟩
      (Internal.computePipeline handle, { st with pipelines })) act

/-- Invalidate the pipeline now, and free it once the GPU has finished with it. -/
def destroyComputePipeline {i : ShaderInterface} (d : Device σ δ) (p : ComputePipeline σ i) : IO Unit := do
  let st ← d.state.get
  d.retirePipeline p.handle (← orThrow (p.lookup st.pipelines "destroyed pipeline"))

/-- Create a graphics pipeline. Wireframe applies to triangle lists and strips. -/
private def compileGraphics {i : GraphicsInterface} (d : Device σ δ) (shader : GraphicsShader i)
    (formats : List Format) (_colors : formats.length = i.colors := by lrhi_auto)
    (topology : PrimitiveTopology := .triangleList) (wireframe : Bool := false) (samples : Nat := 1)
    (blend : BlendMode := .disabled) (depth : Option DepthState := none)
    (stages : RasterStages := {})
    (cull : CullMode := .none) (frontFace : FrontFace := .counterClockwise)
    (vertexLayouts : List VertexBufferLayout := []) : IO NativeRef := do
  unless stages.points ≤ 32 && stages.hull.isEmpty == stages.domain.isEmpty &&
      stages.hull.isEmpty == (stages.points == 0) do
    orThrow (.error (.invalid "invalid patch or missing tessellation stage"))
  unless [1, 2, 4, 8].contains samples do orThrow (.error (.invalid "unsupported sample count"))
  if formats.isEmpty then
    if depth.isNone then orThrow (.error (.invalid "graphics pipeline requires a color or depth attachment"))
    if blend != .disabled then orThrow (.error (.invalid "blending requires a color attachment"))
  unless formats.all Format.colorRenderable do
    orThrow (.error (.invalid "unsupported color attachment format"))
  if samples > 1 then
    let attachments := formats ++ depth.toList.map (fun s => if s.stencil.isSome then .d32FloatS8 else .d32Float)
    for fmt in attachments do
      unless (← d.formatProperties fmt).renderSamples.contains samples do
        orThrow (.error (.invalid "unsupported attachment sample count"))
  if wireframe && topology != .triangleList && topology != .triangleStrip then
    orThrow (.error (.invalid "wireframe requires a triangle topology"))
  if cull != .none && topology != .triangleList && topology != .triangleStrip then
    orThrow (.error (.invalid "face culling requires a triangle topology"))
  let code ← codeFor δ shader.vertexEntry shader.code
  let bindings ← nativeBindings (Backend.target δ) i.bindings code.slots shader.descriptors
  let elements ← orThrow <| (VertexBufferLayout.lower vertexLayouts shader.inputs).mapError Error.invalid
  if Backend.target δ == .metal then
    for b in i.bindings, slot in code.slots do
      if !b.kind.isImage && !b.kind.isSampler && slot.toNat + vertexLayouts.length ≥ maxBindings then
        orThrow (.error (.invalid s!"vertex streams overlap Metal buffer slot for `{b.name}`"))
  Backend.createGraphicsPipeline d.native code.vertex shader.vertexEntry
    code.fragment shader.fragmentEntry bindings elements formats topology { wireframe, cull, frontFace } samples.toUInt32
    blend.code ((depth.map DepthState.code).getD 0) stages

def createGraphicsPipeline {i : GraphicsInterface} (d : Device σ δ) (shader : GraphicsShader i)
    (formats : List Format) (_colors : formats.length = i.colors := by lrhi_auto)
    (topology : PrimitiveTopology := .triangleList) (wireframe : Bool := false) (samples : Nat := 1)
    (blend : BlendMode := .disabled) (depth : Option DepthState := none)
    (stages : RasterStages := {})
    (cull : CullMode := .none) (frontFace : FrontFace := .counterClockwise)
    (vertexLayouts : List VertexBufferLayout := []) :
    IO (GraphicsPipeline σ i formats) := do
  let native ← d.checkedIO <| d.compileGraphics shader formats _colors topology wireframe samples blend depth stages cull frontFace vertexLayouts
  d.state.modifyGet fun st =>
      let (pipelines, handle) := st.pipelines.insert ⟨.graphics i formats samples blend depth vertexLayouts, native⟩
      (Internal.graphicsPipeline handle samples blend depth vertexLayouts, { st with pipelines })

def withGraphicsCompilation {β : Type} {i : GraphicsInterface} (d : Device σ δ) (shader : GraphicsShader i)
    (formats : List Format) (act : Compilation (GraphicsPipeline σ i formats) → IO β)
    (_colors : formats.length = i.colors := by lrhi_auto)
    (topology : PrimitiveTopology := .triangleList) (wireframe : Bool := false) (samples : Nat := 1)
    (blend : BlendMode := .disabled) (depth : Option DepthState := none)
    (cull : CullMode := .none) (frontFace : FrontFace := .counterClockwise)
    (vertexLayouts : List VertexBufferLayout := []) : IO β :=
  d.compileScoped (d.compileGraphics shader formats _colors topology wireframe samples blend depth {} cull frontFace vertexLayouts) (fun native =>
    d.state.modifyGet fun st =>
      let (pipelines, handle) := st.pipelines.insert ⟨.graphics i formats samples blend depth vertexLayouts, native⟩
      (Internal.graphicsPipeline handle samples blend depth vertexLayouts, { st with pipelines })) act

def createSpecializedComputePipeline {i : ShaderInterface} (d : Device σ δ)
    (variants : List (ComputeShader i)) (values : Specialization) : IO (ComputePipeline σ i) := do
  d.createComputePipeline (← IO.ofExcept (Specialization.select (·.constants) variants values))

def createSpecializedGraphicsPipeline {i : GraphicsInterface} (d : Device σ δ)
    (variants : List (GraphicsShader i)) (values : Specialization) (formats : List Format)
    (_colors : formats.length = i.colors := by lrhi_auto)
    (topology : PrimitiveTopology := .triangleList) (wireframe : Bool := false) (samples : Nat := 1)
    (blend : BlendMode := .disabled) (depth : Option DepthState := none)
    (cull : CullMode := .none) (frontFace : FrontFace := .counterClockwise)
    (vertexLayouts : List VertexBufferLayout := []) :
    IO (GraphicsPipeline σ i formats) := do
  d.createGraphicsPipeline (← IO.ofExcept (Specialization.select (·.constants) variants values))
    formats _colors topology wireframe samples blend depth {} cull frontFace vertexLayouts

/-- Invalidate the pipeline now, and free it once the GPU has finished with it. -/
def destroyGraphicsPipeline {i : GraphicsInterface} {formats : List Format} (d : Device σ δ)
    (p : GraphicsPipeline σ i formats) : IO Unit := do
  let st ← d.state.get
  d.retirePipeline p.handle (← orThrow (p.lookup st.pipelines "destroyed pipeline"))

/-- Look up a buffer for CPU access. Fails while the GPU is still using it. -/
private def hostBuffer {desc : BufferDesc} (d : Device σ δ) (b : Buffer σ desc) : IO BufferInfo := do
  let st ← d.state.get
  let info ← orThrow (b.lookup st.buffers "buffer for CPU access")
  let completed ← d.completedValue
  if completed < st.lastUse.getD b.handle 0 then
    orThrow (.error (.conflict "CPU access to a buffer that the GPU is still using"))
  return info.1

def writeBuffer {desc : BufferDesc} (d : Device σ δ) (b : Buffer σ desc) (data : ByteArray)
    (offset : Nat := 0) (_bounds : desc.InBounds offset data.size := by lrhi_auto)
    (_memory : desc.memory = .upload := by lrhi_auto) : IO Unit := do
  let info ← d.hostBuffer b
  d.checkedIO <| Backend.writeBuffer d.native info.native offset.toUInt64 data
  if !data.isEmpty then
    d.state.modify fun st =>
      let buffers := if desc.Allows Use.indexBuffer then
          st.buffers.modify b.handle (·.writeIndices offset data)
        else st.buffers
      let writtenRanges := st.writtenRanges.insert b.handle
        ((st.writtenRanges.getD b.handle ByteRanges.empty).insert offset (offset + data.size))
      { st with buffers, written := st.written.insert (.buffer b.handle), writtenRanges }

def readBuffer {desc : BufferDesc} (d : Device σ δ) (b : Buffer σ desc)
    (offset : Nat := 0) (size : Nat := desc.size)
    (_bounds : desc.InBounds offset size := by lrhi_auto)
    (_memory : desc.memory = .readback := by lrhi_auto) : IO ByteArray := do
  let info ← d.hostBuffer b
  let st ← d.state.get
  if !st.written.contains (.buffer b.handle) then
    orThrow (.error (.unwritten "the CPU reads a buffer"))
  if !(st.writtenRanges.getD b.handle ByteRanges.empty).covers offset (offset + size) then
    orThrow (.error (.unwritten "the CPU reads an unwritten buffer range"))
  let cell := st.cells.get (.buffer b.handle)
  if !cell.safe ⟨Use.hostRead, .linear⟩ then
    orThrow (.error (.conflict "reading a buffer without a `hostRead` command after its last write"))
  d.checkedIO <| Backend.readBuffer d.native info.native offset.toUInt64 size.toUInt64

/-- A scoped view of a persistently mapped buffer. Every access rechecks the handle
and GPU completion, even if the callback submits more work. -/
structure MappedRange (σ δ : Type) [Backend δ] (desc : BufferDesc) where
  private mk ::
  private device : Device σ δ
  private buffer : Buffer σ desc
  private active : IO.Ref Bool
  private base : Nat
  private size : Nat

def MappedRange.length {desc : BufferDesc} (r : MappedRange σ δ desc) : Nat := r.size

private def MappedRange.position {desc : BufferDesc} (r : MappedRange σ δ desc)
    (offset size : Nat) : IO Nat := do
  unless ← r.active.get do
    throw (IO.userError "LRHI: mapping has expired")
  if offset + size > r.size then
    throw (IO.userError "LRHI: access outside mapped range")
  return r.base + offset

def MappedRange.write {desc : BufferDesc} (r : MappedRange σ δ desc) (data : ByteArray)
    (offset : Nat := 0) (_upload : desc.memory = .upload := by lrhi_auto) : IO Unit := do
  let pos ← r.position offset data.size
  if h : desc.InBounds pos data.size then
    r.device.writeBuffer r.buffer data pos h _upload
  else throw (IO.userError "LRHI: mapped write outside buffer")

def MappedRange.read {desc : BufferDesc} (r : MappedRange σ δ desc)
    (offset : Nat := 0) (size : Nat := r.length - offset)
    (_readback : desc.memory = .readback := by lrhi_auto) : IO ByteArray := do
  let pos ← r.position offset size
  if h : desc.InBounds pos size then
    r.device.readBuffer r.buffer pos size h _readback
  else throw (IO.userError "LRHI: mapped read outside buffer")

/-- Map a host-visible range for the callback. Escaped operations fail after it returns. -/
def withMappedRange {desc : BufferDesc} {α : Type} (d : Device σ δ) (b : Buffer σ desc)
    (offset size : Nat) (act : MappedRange σ δ desc → IO α)
    (_bounds : desc.InBounds offset size := by lrhi_auto)
    (_visible : desc.memory ≠ .gpu := by lrhi_auto) : IO α := do
  discard <| d.hostBuffer b
  let active ← IO.mkRef true
  try act ⟨d, b, active, offset, size⟩
  finally active.set false

private def lowerBarrier (δ : Type) [Backend δ] (st : DeviceState) :
    CellKey × Barrier → Option NativeBarrier
  | (key, b) =>
    let lower (isTexture : Bool) (resource : NativeRef) (mip layer : Nat) : NativeBarrier :=
      { isTexture, resource, mip := mip.toUInt64, layer := layer.toUInt64,
        src := Backend.srcScope δ b.src, dst := Backend.dstScope δ b.dst,
        old := (Backend.layout δ b.old).value, new := (Backend.layout δ b.new).value }
    match key with
    | .buffer h => (st.buffers.get? h).map fun i => lower false i.native 0 0
    | .texture h mip layer => (st.textures.get? h).map fun i => lower true i.native mip layer

private def lowerBatch (δ : Type) [Backend δ] (st : DeviceState)
    (bs : List (CellKey × Barrier)) : Option (List NativeBarrier) := do
  if !st.merging then return ← bs.mapM (lowerBarrier δ st)
  let merged := mergeBarriers bs
  let others ← merged.others.mapM (lowerBarrier δ st)
  let ranges ← merged.ranges.mapM fun r => do
    let b ← lowerBarrier δ st (.texture r.texture r.mip r.layer, r.barrier)
    return { b with mips := r.mips.toUInt64, layers := r.layers.toUInt64 }
  return others ++ ranges

private def nativeTextureCopy (δ : Type) [Backend δ] (buffer : NativeRef) (t : TextureInfo)
    (offset mip layer : Nat) : NativeTextureCopy :=
  { buffer, bufferOffset := offset.toUInt64
    rowPitch := (t.desc.rowPitch mip).toUInt32
    bytesPerBlock := t.desc.format.bytesPerBlock.toUInt32
    format := (Backend.format δ t.desc.format).value.toUInt32
    texture := t.native, mip := mip.toUInt32, layer := layer.toUInt32
    width := (t.desc.mipWidth mip).toUInt32, height := (t.desc.mipHeight mip).toUInt32 }

private def nativeTarget (δ : Type) [Backend δ] (t : CheckedTarget) : NativeTarget :=
  let (load, clear) : UInt64 × Float × Float × Float × Float := match t.start with
    | .clear r g b a => (0, r, g, b, a)
    | .load => (1, 0, 0, 0, 0)
    | .discard => (2, 0, 0, 0, 0)
  { texture := t.texture.native, format := (Backend.format δ t.format).value
    mip := t.mip.toUInt64, layer := t.layer.toUInt64, load, clear, discardAfter := t.store == .discard
    samples := t.texture.desc.samples.toUInt64 }

/-- Private upload memory lives through the submission. Write in bounded chunks, with
a period that divides the padded row pitch of every supported texture format. -/
private def stagePattern (d : Device σ δ) (temps : IO.Ref (List NativeRef))
    (value : UInt64) (period size : Nat) : IO NativeRef := do
  let b ← d.checkedIO <| Backend.createBuffer d.native size.toUInt64 .upload 0 0
  temps.modify (b :: ·)
  let mut chunk := ByteArray.emptyWithCapacity period
  for i in [:period] do chunk := chunk.push (value >>> (8 * i).toUInt64).toUInt8
  let limit := min size 65536
  while chunk.size < limit do chunk := chunk ++ chunk
  for i in [:size:65536] do
    let n := min (size - i) 65536
    Backend.writeBuffer d.native b i.toUInt64 (if n == chunk.size then chunk else chunk.extract 0 n)
  return b

private def encode (d : Device σ δ) (st : DeviceState) (temps : IO.Ref (List NativeRef))
    (counts : IO.Ref (Nat × Nat)) (sample : IO Unit) : Op CellKey Checked → IO Unit
  | .barriers bs => do
    let some lowered := lowerBatch δ st bs | orThrow (.error (.staleHandle "barrier"))
    Backend.barriers d.native lowered
    counts.modify fun (calls, barriers) => (calls + 1, barriers + lowered.length)
  | .step s =>
    match s.payload with
    | .fillBuffer dst value offset size => do
      let b ← d.stagePattern temps value.toUInt64 4 size
      Backend.copyBuffer d.native b 0 dst.native offset.toUInt64 size.toUInt64
    | .clearTexture dst texel mip layer => do
      let b ← d.stagePattern temps texel dst.desc.format.bytesPerBlock (dst.desc.copySize mip)
      Backend.copyBufferToTexture d.native (nativeTextureCopy δ b dst 0 mip layer)
    | .copyBuffer src dst size srcOffset dstOffset _ _ =>
      Backend.copyBuffer d.native src.native srcOffset.toUInt64 dst.native dstOffset.toUInt64
        size.toUInt64
    | .resolveTexture _ src dst =>
      Backend.resolve d.native src.native dst.native src.desc.width.toUInt32 src.desc.height.toUInt32
        (Backend.format δ src.desc.format).value.toUInt32
    | .copyTexture region _ => Backend.copyImage d.native region
    | .copyBufferToTexture src dst offset mip layer _ =>
      Backend.copyBufferToTexture d.native (nativeTextureCopy δ src.native dst offset mip layer)
    | .copyBufferToTextureRegion src dst u _ =>
      let copy := nativeTextureCopy δ src.native dst u.offset u.origin.mip u.origin.layer
      Backend.copyBufferToTexture d.native { copy with
        x := u.origin.x.toUInt32, y := u.origin.y.toUInt32,
        width := u.width.toUInt32, height := u.height.toUInt32, rowPitch := u.rowPitch.toUInt32 }
    | .copyTextureToBuffer src dst offset mip layer _ =>
      Backend.copyTextureToBuffer d.native (nativeTextureCopy δ dst.native src offset mip layer)
    | .render width height targets draws => do
      Backend.beginRender d.native width.toUInt32 height.toUInt32 (targets.map (nativeTarget δ))
      for draw in draws do
        Backend.draw d.native draw.pipeline draw.buffers draw.vertices.toUInt32
          draw.instances.toUInt32 draw.views draw.sources
      Backend.endRender d.native
    | .dispatch pipeline (tx, ty, tz) buffers x y z _ =>
      Backend.dispatch d.native pipeline buffers x.toUInt32 y.toUInt32
        z.toUInt32 tx.toUInt32 ty.toUInt32 tz.toUInt32 0 0
    | .dispatchIndirect pipeline (tx, ty, tz) buffers arguments offset =>
      Backend.dispatch d.native pipeline buffers 0 0 0
        tx.toUInt32 ty.toUInt32 tz.toUInt32 arguments offset
    | .passBoundary _ => sample
    | .debugLabel kind name => Backend.debugLabel d.native kind name
    | .sync => pure ()

/-- Pair nested interval boundaries before opening a command buffer. The planner
preserves the order of all steps, including resource-free markers. -/
private def passRanges (steps : List (Step CellKey Checked)) : Except Error (Array PassRange) := do
  let mut ranges := #[]
  let mut stack := []
  let mut index := 0
  for step in steps do
    if let .passBoundary label := step.payload then
      if let some name := label then
        if name.isEmpty || name.contains (Char.ofNat 0) then throw (.invalid "invalid GPU interval label")
        if ranges.size ≥ 256 then throw (.invalid "at most 256 GPU intervals per submission")
        stack := ranges.size :: stack
        ranges := ranges.push (PassRange.mk name index 0)
      else
        let i :: rest := stack | throw (.invalid "unmatched endInterval")
        ranges := ranges.modify i fun r => { r with last := index }
        stack := rest
      index := index + 1
  unless stack.isEmpty do throw (.invalid "unclosed GPU interval")
  return ranges

private def submitSteps (d : Device σ δ) (st : DeviceState) (steps : List (Step CellKey Checked))
    (written : Std.HashSet CellKey) (writtenRanges : Std.HashMap BufferHandle ByteRanges)
    (swapchain : NativeRef := 0) (queue : Queue := .graphics) : IO Point := do
  let dependency := submissionDependency (fun
    | .buffer h => st.lastUse.getD h 0
    | .texture h .. => st.textureUse.getD h 0) steps
  let mut textureHandles := #[]
  for step in steps do
    if let .render w h _ draws := step.payload then
      for item in draws do
        let src := item.sources
        if src.rate != .full || src.rateImage != 0 then
          let rates := (← d.capabilities).rates
          unless rates.accepts src.rate && item.samples == 1 do
            orThrow (.error (.invalid "unsupported shading rate or sample count"))
          if src.rateImage != 0 && rates.imageSize w h != src.rateSize then
            orThrow (.error (.invalid "unsupported shading rate image or tile dimensions"))
    for (key, access) in step.accesses do
      if let .texture h .. := key then
        if st.frame == some h && access.layout == .shaderReadOnly && Backend.target δ != .metal &&
            ((st.textures.get? h).bind (·.views)).isNone then
          orThrow (.error (.invalid "sampling a frame image requires a swapchain view format"))
      let resource := match key with
        | .buffer h => (st.buffers.get? h).map (·.native)
        | .texture h .. => (st.textures.get? h).map (·.native)
      if let some n := resource then
        if st.evicted.contains n then orThrow (.error (.invalid "evicted allocation"))
      if let .texture h .. := key then
        if st.frame != some h then textureHandles := textureHandles.push h
  let mut depth := 0
  for step in steps do
    if let .debugLabel kind name := step.payload then
      if kind == 1 then
        if depth == 0 then orThrow (.error (.invalid "unmatched endDebugGroup"))
        depth := depth - 1
      else
        if name.isEmpty || name.contains (Char.ofNat 0) then
          orThrow (.error (.invalid "invalid debug label"))
        if kind == 0 then depth := depth + 1
  if depth != 0 then orThrow (.error (.invalid "unclosed debug group"))
  let ranges ← orThrow (passRanges steps)
  let frequency ← if ranges.isEmpty then pure none else d.passTimestampFrequency
  -- Poll before recording. A failed poll must never hide an accepted submission
  -- or leave its swapchain image marked as acquired. Refresh the retirement state.
  d.collect
  let st ← d.state.get
  let (ops, cells) := planGrouped st.grouping st.cells steps
  d.checkedIO <| Backend.begin d.native
  let samples ← match frequency with
    | some _ => some <$> d.checkedIO (Backend.createTimestamps d.native (2 * ranges.size).toUInt32)
    | none => pure none
  let sample := (samples.map (·.sample)).getD (pure ())
  let temps ← IO.mkRef []
  let counts ← IO.mkRef (0, 0)
  let point ← try
    d.checkedIO do
      for op in ops do d.encode st temps counts sample op
      pure (← Backend.submit d.native swapchain (match queue with | .graphics => 0 | .compute => 1 | .copy => 2) dependency.toUInt64).toNat
  catch e =>
    for b in ← temps.get do Backend.destroyBuffer d.native b
    throw e
  let retired := (← temps.get).foldl (fun q b => q.retire { graphics := point } (.buffer b)) st.retired
  let used := steps.flatMap fun s => s.accesses.filterMap fun
    | (.buffer h, _) => some h
    | _ => none
  let retained := st.passCaptures.erase (point - passTimingHistory)
  let passCaptures := match samples, frequency with
    | some batch, some hz => retained.insert point ⟨ranges, hz, batch.resolve⟩
    | _, _ => retained
  d.state.set { st with
    cells, written, writtenRanges, retired, passCaptures, submitted := point
    lastBarriers := ← counts.get
    pipelineUse := steps.foldl (fun uses step => step.payload.pipelines.foldl (·.insert · point) uses) st.pipelineUse
    textureUse := textureHandles.foldl (·.insert · point) st.textureUse
    lastUse := used.foldl (·.insert · point) st.lastUse }
  return point

/-- Validate, plan and submit commands. Returns the point that `wait` takes. Refuses commands that
read what nothing has written. -/
def submitOn (d : Device σ δ) (queue : Queue) (commands : List (Command σ queue)) : IO Point := do
  d.requireOperational
  let st ← d.state.get
  let steps ← orThrow (commands.mapM (·.check st.buffers st.textures st.pipelines))
  let usesFrame := steps.any fun s => s.accesses.any fun
    | (.texture h _ _, _) => st.frame == some h
    | _ => false
  -- Only the submission of the frame itself waits until the system has let go of the image.
  if usesFrame then
    orThrow (.error (.invalid "the image of a frame can be used only by the commands of that frame"))
  let written ← orThrow (checkContents st.written steps)
  let writtenRanges ← orThrow (checkBufferRanges st.buffers st.writtenRanges steps)
  d.submitSteps st steps written writtenRanges (queue := queue)

/-- Submit to the graphics queue. -/
def submit (d : Device σ δ) (commands : List (Command σ)) : IO Point :=
  d.submitOn .graphics commands

/-- Wait for the GPU, destroy everything that is left, and close the native device. -/
private def close (d : Device σ δ) : IO Unit := do
  let mut closeError : Option IO.Error := none
  let wasOperational := (← d.faultReport).isNone
  if wasOperational then
    -- All pending resources are released below. A second completion query
    -- after a successful wait could fail and prevent teardown.
    let point := (← d.state.get).submitted
    try d.checkedIO (Backend.wait d.native point.toUInt64)
    catch e =>
      if (← d.faultReport).isNone then
        -- A transient failure may leave work in flight. Retry before releasing it.
        try d.checkedIO (Backend.wait d.native point.toUInt64)
        catch retry =>
          if (← d.faultReport).isNone then throw retry
        closeError := some e
  let st ← d.state.get
  for (_, g) in st.retired.pending do d.destroyNative g
  for slot in st.buffers.slots do
    if let some info := slot.value then Backend.destroyBuffer d.native info.native
  for slot in st.textures.slots do
    if let some info := slot.value then Backend.destroyTexture d.native info.native
  for slot in st.pipelines.slots do
    if let some info := slot.value then Backend.destroyPipeline d.native info.native
  for heap in st.arena.natives do Backend.destroyHeap d.native heap
  d.state.set { closed := true, submitted := st.submitted, fault := st.fault }
  Backend.close d.native
  if let some e := closeError then throw e
  if wasOperational then
    if let some fault := st.fault then throw (IO.userError fault.reason)

end Device

/-! ## Windows -/

/-- An image of a window: an ordinary render target. -/
abbrev frameDesc (format : Format) (width height : Nat) : TextureDesc :=
  { format, width, height, renderTarget := true }

/-- The formats that a window can have. Linux usually offers only `bgra8Unorm`, and `withSwapchain`
fails if the system does not have the format. -/
@[expose] def Format.presentable : Format → Bool
  | .rgba8Unorm | .bgra8Unorm | .rgba8Srgb | .bgra8Srgb => true
  | _ => false

/-- The image that a frame draws to. Its size is known only at run time, so the proof that a pass
of that size fits comes with it. The image stops resolving when the frame ends. -/
structure Frame (σ : Type) (format : Format) where
  width : Nat
  height : Nat
  image : Texture σ (frameDesc format width height)
  renderable : Renderable (frameDesc format width height) 0 0 width height

/-- The image as the color target of a pass over the whole window. -/
def Frame.target {σ : Type} {format : Format} (f : Frame σ format) (start : LoadOp) :
    ColorTarget σ f.width f.height format :=
  .mk f.image start 0 0 f.renderable

def Frame.view {σ : Type} {format : Format} (f : Frame σ format) (viewFormat : Format) (start : LoadOp) :
    ColorTarget σ f.width f.height viewFormat :=
  .view f.image viewFormat start 0 0 f.renderable

private theorem frameDesc_renderable {format : Format} {width height : Nat}
    (h : (frameDesc format width height).Valid) :
    Renderable (frameDesc format width height) 0 0 width height := by
  have h1 : 0 < width := h.width_pos
  have h2 : 0 < height := h.height_pos
  exact ⟨rfl, by simp, by simp,
    by simp [TextureDesc.mipWidth]; omega, by simp [TextureDesc.mipHeight]; omega⟩

inductive PresentMode where
  | fifo | immediate | mailbox
  deriving Repr, DecidableEq

def PresentMode.bit : PresentMode → UInt32
  | .fifo => 1
  | .immediate => 2
  | .mailbox => 4

structure SurfaceSupport where
  format : Format
  modes : List PresentMode
  displayTiming : Bool
  viewFormat : Option Format := none
  deriving Repr, DecidableEq

inductive Presentation where
  | unsupported
  | unknown
  | dropped
  | displayed (nanoseconds : Nat)
  deriving Repr, DecidableEq

abbrev SurfaceState := SwapchainState acquireSlots NativeRef

/-- The images of a window, for the device `σ`. The scope `τ` keeps it inside its
`withSwapchain`, and so inside the lifetime of its window. -/
structure Swapchain (σ τ : Type) (format : Format) where
  /-- Only `withSwapchain` makes swapchains. -/
  private mk ::
  native : NativeRef
  window : NativeWindow
  views : Option TextureViews
  /-- `none` after `withSwapchain` has returned. -/
  state : IO.Ref (Option SurfaceState)

namespace Device

variable {σ τ δ : Type} [Backend δ] {format : Format}

/-- Query the window before attaching a swapchain. -/
def surfaceCapabilities {ω : Type} (d : Device σ δ) (window : Window ω) :
    IO (List SurfaceSupport) := do
  let mut result := #[]
  for f in Format.all.filter Format.presentable do
    let bits ← d.checkedIO <| Backend.surfaceModes d.native (Internal.window window) f
    let modes := [PresentMode.fifo, .immediate, .mailbox].filter (fun m => bits &&& m.bit != 0)
    if !modes.isEmpty then result := result.push ⟨f, modes, bits &&& 8 != 0,
      if bits &&& 16 != 0 then f.colorPartner else none⟩
  return result.toList

/-- Poll actual display feedback. Unknown includes pending and expired records.
The timestamp is in the presentation API's monotonic clock domain. -/
def presentation (d : Device σ δ) (s : Swapchain σ τ format) (point : Point) : IO Presentation := do
  if (← s.state.get).isNone then orThrow (.error (.staleHandle "closed swapchain"))
  if point == 0 || point > (← d.state.get).submitted then return .unknown
  let time ← d.checkedIO <| Backend.presentedTime d.native s.native point.toUInt64
  return if time == 0 then .unknown else if time == 1 then .unsupported else if time == 2 then .dropped
         else .displayed time.toNat

/-- Get an image to draw to, and make the images again if they no longer fit the window. -/
private def acquire (d : Device σ δ) (s : Swapchain σ τ format) :
    IO (Option (SurfaceState × NativeRef)) := do
  let some st ← s.state.get
    | orThrow (.error (.staleHandle "swapchain used after `withSwapchain`"))
  let windowSize := unpackSize (← s.window.size)
  let mut st := st
  if st.stale || st.windowSize != windowSize then
    -- Were this to fail, the next frame would try again.
    s.state.set (some { stale := true })
    let (width, height) := unpackSize (← d.checkedIO <| Backend.configureSwapchain d.native s.native)
    st := SwapchainState.configured windowSize (width, height)
    s.state.set (some st)
    if st.stale then return none
  if let some image := st.held then return some (st, image)
  if (← d.state.get).frames == 2 then
    d.wait (st.ring.submitted 0).blocker
  d.wait st.ring.blocker
  let image ← d.checkedIO <| Backend.acquireImage d.native s.native st.ring.next.val.toUInt32
  st := st.acquired (if image == 0 then none else some image)
  s.state.set (some st)
  return if image == 0 then none else some (st, image)

/--
Draw one frame. `act` gets the image and returns the commands that fill it. Submits them, presents
the image, and returns the point that `wait` takes.

Returns `none` without calling `act` when there is nothing to draw to, because the window is
minimized or has just changed its size. Try again after the next `poll`.

If `act` throws, nothing is submitted, and the next frame gets the same image.
-/
def frame (d : Device σ δ) (s : Swapchain σ τ format)
    (act : Frame σ format → IO (List (Command σ)))
    (afterSubmit : Point → IO Unit := fun _ => pure ()) : IO (Option Point) := do
  d.requireOperational
  if (← d.state.get).frame.isSome then
    orThrow (.error (.invalid "a frame inside another frame"))
  let some (current, native) ← d.acquire s | return none
  let desc := frameDesc format current.width current.height
  if valid : desc.Valid then
    let handle ← d.state.modifyGet fun st =>
      let (textures, handle) := st.textures.insert ⟨desc, valid, native, s.views⟩
      (handle, { st with
        textures, frame := some handle
        cells := st.cells.insert (.texture handle 0 0) (.acquired (Backend.acquiredLayout δ)) })
    try
      let commands ← act
        { width := current.width, height := current.height, image := Internal.texture handle
          renderable := frameDesc_renderable valid }
      let st ← d.state.get
      let steps ← orThrow (commands.mapM (·.check st.buffers st.textures st.pipelines))
      -- Presenting an image that no command has written is allowed: the APIs permit it.
      let written ← orThrow (checkContents st.written steps)
      let writtenRanges ← orThrow (checkBufferRanges st.buffers st.writtenRanges steps)
      let point ← d.submitSteps st (steps ++ [presentStep .sync (.texture handle 0 0)]) written writtenRanges s.native
      s.state.set (some (current.submitted point))
      try afterSubmit point
      finally
        let outdated ← d.checkedIO <| Backend.present d.native s.native point.toUInt64
        s.state.modify (·.map (·.presented outdated))
      return some point
    finally
      d.state.modify fun st => { st with
        textures := st.textures.erase handle, frame := none
        cells := st.cells.erase (.texture handle 0 0)
        written := st.written.erase (.texture handle 0 0) }
  else orThrow (.error (.invalid
    s!"a window of {current.width}x{current.height}, which is larger than a texture can be"))

/-- Show images in a window while `act` runs. The result cannot mention `τ`, so the swapchain
does not outlive the call. A window can have only one swapchain at a time. -/
def withSwapchain {α ω : Type} (d : Device σ δ) (window : Window ω) (format : Format)
    (act : {τ : Type} → Swapchain σ τ format → IO α)
    (_presentable : format.presentable = true := by lrhi_auto) (mode : PresentMode := .fifo)
    (viewFormat : Option Format := none) : IO α := do
  d.requireOperational
  let views ← if viewFormat.isSome then do
      let bits ← d.checkedIO <| Backend.surfaceModes d.native (Internal.window window) format
      checkedViews δ format viewFormat (if bits &&& 16 != 0 then format.colorPartner else none)
    else pure none
  let native ← d.checkedIO <| Backend.createSwapchain d.native (Internal.window window) format mode.bit
    ((views.map (·.alternateCode)).getD 0)
  let s : Swapchain σ Unit format := ⟨native, (Internal.window window), views, ← IO.mkRef (some {})⟩
  try act s
  finally
    s.state.set none
    Backend.destroySwapchain d.native native

end Device

/-- Enumerate candidates without creating a logical device. A candidate may still
lack the API version or requested features. -/
def enumerateAdapters (δ : Type) [Backend δ] : IO (Array Adapter) := do
  let names ← Backend.enumerate (δ := δ)
  return names.mapIdx fun i name => ⟨(i + 1).toUInt32, name⟩

/--
Open a device, run `act`, and close the device even if `act` throws.

`act` works for every scope `σ`, and the result type cannot mention `σ`. Escaped IO actions
are checked at runtime because their result types can hide the device.
-/
def withDevice {α : Type} (δ : Type) [Backend δ] (options : DeviceOptions)
    (act : {σ : Type} → Device σ δ → IO α) : IO α := do
  unless options.frames == 2 || options.frames == 3 do throw (IO.userError "frames must be 2 or 3")
  let native ← Backend.open' options
  let d : Device Unit δ := ⟨native, ← IO.mkRef { suballocate := options.suballocate, frames := options.frames }⟩
  try
    let caps ← d.capabilities
    if options.requireWireframe && !caps.wireframe then
      throw (IO.userError "adapter lacks required wireframe support")
    if options.requirePresentation && !caps.presentation then
      throw (IO.userError "adapter lacks required window presentation")
    for format in options.requiredStorageFormats do
      unless (← d.formatProperties format).storage do
        throw (IO.userError s!"adapter lacks required storage format {repr format}")
    act d
  finally d.close

end LRHI
