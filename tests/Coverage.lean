module

public import LRHI

/-!
# Specification coverage inventory

Records each specification topic alongside the Lean theorems that prove it, the types that rule it
out, or why it is left to native code or unmapped. Lean checks the names of the theorems, and
`LRHITest` checks their axioms.

`without` lists negative theorems showing that dropping a rule lets a run go wrong. `cannot` lists
failure modes that LRHI cannot construct, and why. Unmapped entries have no corresponding proof
recorded in this inventory.
-/

@[expose] public section

namespace LRHI.Coverage

inductive Fate where
  /-- The listed theorems cover a Lean model or runtime helper. -/
  | proved
  /-- What it forbids is a type error, or there is no way to write it down. -/
  | typed
  /-- Only the C code knows about it. The validation layers look at that in the smoke test, also at what is left when
  a device is closed. Nothing tests what the C code does after an error of the system. -/
  | native
  /-- It needs several threads. A device is used from one at a time. -/
  | threads
  /-- This table makes no claim about implementation or verification. -/
  | unmapped
  deriving DecidableEq

structure Row where
  module : String
  fate : Fate
  note : String
  theorems : List Lean.Name := []
  without : List (String × Lean.Name) := []
  cannot : List (String × String) := []

/-- Copy `size` numbers within one array, one after the other in this order. -/
def copyWithin (order : List Nat) (src dst : Nat) (a : List Nat) : List Nat :=
  order.foldl (fun a i => a.set (dst + i) (a.getD (src + i) 0)) a

/-- **A copy within one buffer must not overlap.** Otherwise the result depends on the order in which the GPU copies.
LRHI refuses all copies within one buffer. -/
theorem overlap_depends_on_order : copyWithin [0, 1] 0 1 [1, 2, 3] ≠ copyWithin [1, 0] 0 1 [1, 2, 3] := by decide

open Fate

def rows : List Row :=
  [-- What LRHI proves.
   { module := "AttachmentContentValidity", fate := proved
     note := "whether a target has contents, from one pass to the next"
     theorems := [``Step.reads_needed, ``Step.loads_needed, ``checkContents_sound]
     without := [("storediscard", ``Contents.discard_as_write_leaks)] },
   { module := "BufferCopyBatch", fate := proved, note := "bounds and usages are proofs that a copy takes"
     theorems := [``Command.check_copyBuffer, ``Step.make_exclusive]
     without := [("sameoverlap", ``overlap_depends_on_order)] },
   { module := "CommandDependencyPublication", fate := proved
     note := "the device notes what a submission uses, once the queue has accepted it"
     theorems := [``submissionDependency_covers, ``Spec.Lifetime.last_use_exact]
     without := [("norollback", ``Spec.Lifetime.record_refused_waits)] },
   { module := "CommandPoolReset", fate := proved, note := "one command buffer for each slot, and nothing else to reset"
     theorems := [``slot_free]
     without := [("inflightreset", ``slot_in_use)] },
   { module := "D3D12TextureLayouts", fate := proved, note := "every barrier starts from the real layout"
     theorems := [``Spec.Submission.layouts_real, ``Spec.Submission.next_fits, ``D3D12.layouts_permit_uses]
     without := [("batchagainsttracker", ``Spec.Submission.plan_stale_misleads),
       ("trustbefore", ``Spec.Submission.trust_before_misleads)]
     cannot := [("checkshared", "there are no textures of other processes")] },
   { module := "HandleLifecycle", fate := proved, note := "a stale handle never resolves"
     theorems := [``HandleTable.get?_run_erase, ``HandleTable.get?_insert_self, ``HandleTable.get?_insert_of_live] },
   { module := "MetalDeviceLoss", fate := proved, note := "closing waits, unless the device is lost"
     theorems := [``Spec.Lifetime.released_exactly_once, ``Spec.Lifetime.closed_drained,
       ``Spec.Lifetime.lost_can_close]
     without := [("doubleretire", ``Spec.Lifetime.collect_in_place_releases_twice),
       ("syntheticdrain", ``Spec.Lifetime.close_early_releases_in_use)] },
   { module := "MetalDrawableLifecycle", fate := proved, note := "the images of a window"
     theorems := [``Spec.Swapchain.holds_lent, ``Spec.Swapchain.presents_lent, ``Spec.Swapchain.frames_in_flight,
       ``Spec.Swapchain.never_destroyed_in_use]
     without := [("cancelleak", ``Spec.Swapchain.forget_loses_image),
       ("doublepresent", ``Spec.Swapchain.present_unnoted_waits_twice),
       ("earlydestroy", ``Spec.Swapchain.configure_early_destroys_in_use)] },
   { module := "MetalHazardPublication", fate := proved, note := "the tracker holds what the queues have accepted"
     theorems := [``Spec.Submission.always_run, ``Spec.Submission.layouts_real, ``Run.raceFree]
     without := [("overwriteuntouched", ``Spec.Submission.store_stale_misleads),
       ("publishrecording", ``Spec.Submission.store_refused_misleads),
       ("trustbefore", ``Spec.Submission.trust_before_misleads)] },
   { module := "PersistentMapping", fate := proved, note := "the CPU touches a buffer only while no queue uses it"
     theorems := [``Spec.HostAccess.never_host_access_in_flight, ``Spec.HostAccess.host_access_ordered,
       ``Spec.HostAccess.idle_exact, ``Run.hostVisible]
     without := [("(none; our own)", ``Spec.HostAccess.unchecked_access_in_flight)] },
   { module := "PlacedBufferHeap", fate := proved, note := "the suballocator chooses the places"
     theorems := [``Arena.Holds.inside, ``Arena.Holds.disjoint, ``Spec.Memory.never_shared,
       ``Spec.Memory.never_reused_early, ``Spec.Memory.heap_stays]
     without := [("(none; our own)", ``Spec.Memory.eager_shares)] },
   { module := "PlacedTextureHeap", fate := proved, note := "the same, with one kind of heap for each kind of memory"
     theorems := [``Arena.Holds.inside, ``Spec.Memory.handles_disjoint, ``Spec.Memory.all_free] },
   { module := "PresentEndpoint", fate := proved, note := "a frame ends in the layout for presenting"
     theorems := [``planGrouped_presentable, ``Cell.acquired_waits] },
   { module := "QueueTimeline", fate := proved, note := "the numbers of the submissions, and the waits between queues"
     theorems := [``Log.waits_submitted, ``Log.no_deadlock, ``Log.finished_iff, ``Log.waits_needed, ``slot_free] },
   { module := "ResourceBarrierBatch", fate := proved, note := "the barriers of one call"
     theorems := [``planGrouped_sound, ``planGrouped_batch_nodup, ``Run.barriers_permitted, ``Run.minimal] },
   { module := "ResourceLifetime", fate := proved, note := "released after the last use, once, and in the end"
     theorems := [``Spec.Lifetime.never_released_while_used, ``Spec.Lifetime.released_exactly_once,
       ``Spec.Lifetime.destroyed_leads_to_released]
     without := [("(none; our own)", ``Spec.Lifetime.destroy_ignoring_releases_in_use)] },
   { module := "SwapchainLifecycle", fate := proved
     note := "an image is current, and lent by the system; Windows fits the images after a change of the display mode"
     theorems := [``Spec.Swapchain.held_is_current, ``Spec.Swapchain.draws_lent, ``Spec.Swapchain.never_destroyed_in_use,
       ``Spec.Swapchain.lost_can_destroy]
     without := [("(none; our own)", ``Spec.Swapchain.configure_keeps_held_is_outdated)] },
   { module := "TimelineObservation", fate := proved, note := "only a device makes points, so waiting for one ends"
     theorems := [``Spec.Lifetime.submitted_leads_to_completed, ``Spec.Lifetime.submitted_leads_to_completed_all]
     without := [("(none; our own)", ``Spec.Lifetime.unsubmitted_may_never_complete)] },
   { module := "VulkanDeviceLoss", fate := proved, note := "closing waits, unless the device is lost; no loss is pretended"
     theorems := [``Spec.Lifetime.never_released_while_used, ``Spec.Lifetime.closed_drained,
       ``Spec.Lifetime.lost_can_close]
     without := [("syntheticdrain", ``Spec.Lifetime.close_early_releases_in_use)]
     cannot := [("queryhealthy", "there are no fault reports")] },
   { module := "VulkanLayoutPublication", fate := proved, note := "the tracker holds what the queues have accepted"
     theorems := [``Spec.Submission.always_run, ``Spec.Submission.layouts_real, ``Spec.Submission.next_fits]
     without := [("overwriteuntouched", ``Spec.Submission.store_stale_misleads),
       ("publishrecording", ``Spec.Submission.store_refused_misleads),
       ("trustbefore", ``Spec.Submission.trust_before_misleads)]
     cannot := [("checkshared", "there are no textures of other processes")] },
   { module := "VulkanWsiLifecycle", fate := proved, note := "images and semaphores, also when presenting fails"
     theorems := [``Spec.Swapchain.holds_lent, ``Spec.Swapchain.one_wait_per_frame,
       ``Spec.Swapchain.one_wait_per_signal, ``Spec.Swapchain.never_signaled_in_use]
     without := [("doublewait", ``Spec.Swapchain.present_unnoted_waits_twice),
       ("dropcancelled", ``Spec.Swapchain.forget_loses_image)] },
   -- What the types rule out.
   { module := "BindingSetBatch", fate := typed, note := "a draw or dispatch carries all of its arguments, and nothing stays bound"
     cannot := [("norollback", "checking commands gives a list, and nothing has to be taken back if it fails")] },
   { module := "BindingSetCompleteness", fate := typed, note := "`Args` has exactly one argument for each binding"
     cannot := [("dupwrite", "two arguments for one binding do not have the type of the pipeline's arguments")] },
   { module := "ComputeCommandState", fate := typed, note := "a dispatch carries its pipeline, and arguments of the same type"
     cannot := [("stalebindings", "a dispatch has no arguments but its own")] },
   { module := "DeviceTokenLifecycle", fate := typed, note := "the scope `σ` stands for the device"
     cannot := [("reusetoken", "each call of `withDevice` has a `σ` of its own, and nothing from an earlier one fits")] },
   { module := "GraphicsCommandState", fate := typed, note := "a draw is part of a pass, whose formats are in its type" },
   { module := "ResourceCommandPublication", fate := typed, note := "commands are values, and checking them changes nothing" },
   { module := "TextureCopyBatch", fate := typed, note := "a copy carries a proof that it fits, and copies one whole mip level" },
   -- What only the C code knows.
   { module := "CommandPoolLifecycle", fate := native, note := "each queue has a fixed number of command buffers"
     cannot := [("mixedqueue", "commands are recorded when they are submitted, in a command buffer of that queue")] },
   { module := "DescriptorLease", fate := native, note := "Direct3D 12 keeps a descriptor as long as its texture; the others push them"
     cannot := [("earlyreclaim", "a descriptor goes with its texture, by `Spec.Lifetime.never_released_while_used`")] },
   { module := "MetalCommandRetention", fate := native, note := "one encoder and one command buffer at a time"
     cannot := [("callbacksink", "Metal's reports go to an object that they keep alive, and not to the device"),
       ("openencoder", "submitting ends the encoder first"),
       ("rejectretainers", "`Spec.Lifetime` keeps the resources, and commands are not recorded before they are submitted")] },
   { module := "PipelineLayoutLifetime", fate := native, note := "each pipeline has a layout of its own" },
   { module := "QueryPoolReset", fate := native, note := "each command buffer has its own timestamps, by `slot_free`" },
   { module := "SurfaceCapabilityNegotiation", fate := native, note := "the shim asks the window; the types only leave out formats that no window has" },
   { module := "TimestampQuery", fate := native, note := "`Device.gpuTime` is all there is" },
   { module := "ViewLifetime", fate := native, note := "a view is made when a slice is first used, and destroyed with its texture" },
   -- What needs threads. The queues themselves cannot block each other, by `Log.no_deadlock`.
   { module := "QueueLockOrdering", fate := threads, note := "no queue has a lock; the only one is for Metal's reports"
     cannot := [("deadlock", "nothing holds that lock and waits for another"),
       ("partialhold", "nothing holds that lock and waits for another")] }] ++
  -- Modules awaiting proof mapping, including optional backend features.
  [("ray tracing", ["AccelerationStructureCommandPublication", "AccelerationStructureCompaction",
      "AccelerationStructureDeserialization", "AccelerationStructureInPlaceUpdate", "AccelerationStructureLifecycle",
      "AccelerationStructureSerialization", "AccelerationStructureUpdate", "RayTracingDispatch",
      "RayTracingIndirectDispatch", "RayTracingIndirectPublication", "RayTracingPipelineLibrary"]),
   ("binding sets, which a program could change", ["BindingDescriptorPublication", "BindingPoolLifecycle",
      "BindingSetUpdate", "DynamicBindingOffset", "PartiallyBoundBindingArray", "VariableDescriptorCount"]),
   ("vertex buffers", ["VertexBufferBatch"]),
   ("indirect commands", ["IndirectDispatch", "IndirectDispatchBatch", "IndirectDraw", "IndirectExecutionPublication",
      "ConditionalExecution"]),
   ("queries besides `Device.gpuTime`", ["GpuProfileScope", "OcclusionQuery", "PipelineStatisticsQuery",
      "MeshPipelineStatisticsQuery", "RenderPassTimestamp"]),
   ("other shader stages", ["GeometryShaderPipeline", "MeshShaderPipeline", "StreamOutput", "TessellationShaderPipeline",
      "VariableRateShadingTier2"]),
   ("sampler feedback", ["MinMipSamplerFeedback", "MipRegionUsedSamplerFeedback", "SamplerFeedbackTranscode"]),
   ("sparse resources", ["SparseBufferMapping", "SparseTextureAccessStatus", "SparseTextureMapping",
      "SparseTextureShaderAccess"]),
   ("multisampling and generated mip levels", ["MipmapGeneration", "MipmapPublication", "MultisampleResolve",
      "TextureResolvePublication", "VulkanUtilityLifetime"]),
   ("control over residency and aliasing", ["CommandPoolRetention", "ManualResidency", "ManualResidencyPublicationFailure",
      "ResourceAliasing", "ResourceHeapResidency", "ResourceMemoryIdentity", "ResourceMemorySnapshot"]),
   ("resources of other processes", ["SharedBufferInterop", "SharedTextureInterop"]),
   ("shader libraries, pipeline caches and compilation in the background", ["PipelineCacheLifecycle",
      "PipelineCompilationLifecycle", "ShaderLibraryLifetime"]),
   ("debug markers and fault reports", ["DebugMarkerStack", "DeviceFaultDiagnostics"]),
   ("a C interface", ["TimelineHandlePublication"])].flatMap fun (note, modules) =>
    modules.map fun module => { module, fate := unmapped, note }

/-- The table has each module once. -/
theorem rows_complete : rows.length = 97 ∧ (rows.map (·.module)).Nodup := by decide +kernel

/-- Whatever counts as proved has a theorem. -/
theorem proved_has_theorems : ∀ r ∈ rows, r.fate = proved → r.theorems ≠ [] := by decide +kernel

/-- 21 proved, 7 ruled out by types, 8 native, 1 about threads, and 60 awaiting mapping. -/
theorem rows_count : [proved, typed, native, threads, unmapped].map (fun f => rows.countP (·.fate = f)) =
    [21, 7, 8, 1, 60] := by decide +kernel

/-- All theorems of the table. -/
def theorems : List Lean.Name := rows.flatMap fun r => r.theorems ++ r.without.map (·.2)

end LRHI.Coverage
