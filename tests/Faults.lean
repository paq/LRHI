module

public import LRHI

/-!
# A backend whose calls fail on request

`Faulty δ` passes every call on to the backend `δ`. It counts the calls that are allowed to fail, and can make
one of them fail, or that one and all after it, as they do when the device is lost. It also keeps a list of the
native objects that exist, so it notices when one is destroyed twice or never.

A call that has to fail never reaches `δ`. So this tests what Lean does about an error, and not what the C code does.
-/

@[expose] public section

namespace LRHI

/-- The calls that can fail. -/
inductive Call where
  | createHeap | bufferNeeds | createBuffer | writeBuffer | readBuffer | textureNeeds | createTexture
  | createComputePipeline | createGraphicsPipeline
  | begin | barriers | copyBuffer | copyBufferToTexture | copyTextureToBuffer | dispatch
  | beginRender | draw | endRender | submit | completed | wait | gpuTime
  | createSwapchain | configureSwapchain | acquireImage | present
  deriving Repr, DecidableEq

def Call.all : List Call :=
  [.createHeap, .bufferNeeds, .createBuffer, .writeBuffer, .readBuffer, .textureNeeds, .createTexture,
   .createComputePipeline, .createGraphicsPipeline,
   .begin, .barriers, .copyBuffer, .copyBufferToTexture, .copyTextureToBuffer, .dispatch,
   .beginRender, .draw, .endRender, .submit, .completed, .wait, .gpuTime,
   .createSwapchain, .configureSwapchain, .acquireImage, .present]

theorem Call.all_complete (c : Call) : c ∈ Call.all := by cases c <;> decide

/-- The calls that need a window. -/
def Call.ofWindow : Call → Bool
  | .createSwapchain | .configureSwapchain | .acquireImage | .present => true
  | _ => false

inductive Kind where
  | heap | buffer | texture | pipeline | swapchain
  deriving Repr, BEq

structure Faults where
  /-- How many calls that can fail there have been. -/
  calls : Nat := 0
  /-- Which of them fails, counted from zero. -/
  failAt : Option Nat := none
  /-- Fail the next occurrence of a particular backend operation. -/
  failNext : Option Call := none
  /-- Whether all after it fail as well. -/
  lost : Bool := false
  /-- All calls that can fail, the last one first, and the calls that have failed. -/
  log : List Call := []
  failed : List Call := []
  /-- The native objects that exist. -/
  live : List (Kind × NativeRef) := []
  submitted : UInt64 := 0
  /-- What went wrong, because of a mistake in the device. -/
  mistakes : List String := []
  /-- What the validation layer had to say, also about objects that were left when the device was closed. -/
  errors : Nat := 0
  closed : Bool := false

/-- The device was closed in good order, whatever has failed before. -/
def Faults.clean (f : Faults) : Bool := f.closed && f.live.isEmpty && f.mistakes.isEmpty && f.errors == 0

/-- The backend `δ` with faults. -/
structure Faulty (δ : Type) where
  inner : δ
  faults : IO.Ref Faults

namespace Faulty

variable {δ : Type}

/-- All errors of this file contain it. -/
def injected : String := "injected failure"

/-- The error of the call with this number. -/
def message (n : Nat) (call : Call) : String := s!"{injected} of call {n}, {reprStr call}"

/-- Count a call, and perform it unless it has to fail. A call that fails does nothing. -/
def attempt {α : Type} (d : Faulty δ) (call : Call) (act : δ → IO α) : IO α := do
  let f ← d.faults.get
  if f.closed then d.faults.modify fun f => { f with mistakes := s!"{reprStr call} after closing" :: f.mistakes }
  let fails := f.failAt.any fun n => if f.lost then n ≤ f.calls else n == f.calls
  d.faults.modify fun f => { f with calls := f.calls + 1, log := call :: f.log }
  if fails || f.failNext == some call then
    d.faults.modify fun f => { f with failed := call :: f.failed, failNext := none }
    throw (IO.userError (message f.calls call))
  act d.inner

/-- A call that makes a native object. -/
def make (d : Faulty δ) (call : Call) (kind : Kind) (act : δ → IO NativeRef) : IO NativeRef := do
  let native ← d.attempt call act
  d.faults.modify fun f => { f with live := (kind, native) :: f.live }
  return native

/-- Track exactly one destruction for every successful creation. -/
def drop (d : Faulty δ) (kind : Kind) (native : NativeRef) (act : δ → NativeRef → IO Unit) : IO Unit := do
  let f ← d.faults.get
  if !f.live.contains (kind, native) then
    d.faults.modify fun f => { f with mistakes := s!"{reprStr kind} destroyed twice" :: f.mistakes }
    return
  d.faults.modify fun f => { f with live := f.live.erase (kind, native) }
  act d.inner native

/-- Destroy what the device has left, once the GPU has really stopped. -/
def tidy [Backend δ] (d : Faulty δ) : IO Unit := do
  Backend.wait d.inner (← d.faults.get).submitted
  for (kind, native) in (← d.faults.get).live do
    match kind with
    | .heap => Backend.destroyHeap d.inner native
    | .buffer => Backend.destroyBuffer d.inner native
    | .texture => Backend.destroyTexture d.inner native
    | .pipeline => Backend.destroyPipeline d.inner native
    | .swapchain => Backend.destroySwapchain d.inner native
  Backend.close d.inner

end Faulty

open Faulty in
instance {δ : Type} [Backend δ] : Backend (Faulty δ) where
  target := Backend.target δ
  open' options := return ⟨← Backend.open' options, ← IO.mkRef {}⟩
  adapterName d := Backend.adapterName d.inner
  enumerate := Backend.enumerate (δ := δ)
  capabilities d := Backend.capabilities d.inner
  formatProperties d := Backend.formatProperties d.inner
  validationReport d := Backend.validationReport d.inner
  diagnostics d := Backend.diagnostics d.inner
  debugLabel d := Backend.debugLabel d.inner
  close d := do
    let report ← Backend.validationReport d.inner
    Backend.close d.inner
    d.faults.modify fun f => { f with closed := true, errors := report.errorCount?.getD 0 }
  createHeap d pool size := d.make .createHeap .heap (Backend.createHeap · pool size)
  destroyHeap d n := d.drop .heap n Backend.destroyHeap
  bufferNeeds d size memory := d.attempt .bufferNeeds (Backend.bufferNeeds · size memory)
  createBuffer d size memory heap offset := d.make .createBuffer .buffer (Backend.createBuffer · size memory heap offset)
  destroyBuffer d n := d.drop .buffer n Backend.destroyBuffer
  writeBuffer d n offset data := d.attempt .writeBuffer (Backend.writeBuffer · n offset data)
  readBuffer d n offset size := d.attempt .readBuffer (Backend.readBuffer · n offset size)
  textureNeeds d f w h m l z r s n v := d.attempt .textureNeeds (Backend.textureNeeds · f w h m l z r s n v)
  createTexture d f w h m l z r s n v heap offset :=
    d.make .createTexture .texture (Backend.createTexture · f w h m l z r s n v heap offset)
  destroyTexture d n := d.drop .texture n Backend.destroyTexture
  createComputePipeline d code entry bs :=
    d.make .createComputePipeline .pipeline (Backend.createComputePipeline · code entry bs)
  createGraphicsPipeline d vs vsEntry fs fsEntry bs attrs colors topology raster samples blend depth stages :=
    d.make .createGraphicsPipeline .pipeline (Backend.createGraphicsPipeline · vs vsEntry fs fsEntry bs attrs colors topology raster samples blend depth stages)
  destroyPipeline d n := d.drop .pipeline n Backend.destroyPipeline
  begin d := d.attempt .begin Backend.begin
  resolve d := Backend.resolve d.inner
  copyImage d := Backend.copyImage d.inner
  barriers d bs := d.attempt .barriers (Backend.barriers · bs)
  copyBuffer d src srcOffset dst dstOffset size :=
    d.attempt .copyBuffer (Backend.copyBuffer · src srcOffset dst dstOffset size)
  copyBufferToTexture d c := d.attempt .copyBufferToTexture (Backend.copyBufferToTexture · c)
  copyTextureToBuffer d c := d.attempt .copyTextureToBuffer (Backend.copyTextureToBuffer · c)
  dispatch d p args x y z tx ty tz argsRef offset := d.attempt .dispatch (Backend.dispatch · p args x y z tx ty tz argsRef offset)
  beginRender d w h colors := d.attempt .beginRender (Backend.beginRender · w h colors)
  draw d p args vertices instances views buffers := d.attempt .draw (Backend.draw · p args vertices instances views buffers)
  endRender d := d.attempt .endRender Backend.endRender
  submit d swapchain lane dependency := do
    let n ← d.attempt .submit (Backend.submit · swapchain lane dependency)
    d.faults.modify fun f => { f with submitted := n }
    return n
  completed d := d.attempt .completed Backend.completed
  wait d point := d.attempt .wait (Backend.wait · point)
  gpuTime d point := d.attempt .gpuTime (Backend.gpuTime · point)
  surfaceModes d := Backend.surfaceModes d.inner
  presentedTime d := Backend.presentedTime d.inner
  createSwapchain d w f mode view := d.make .createSwapchain .swapchain (Backend.createSwapchain · w f mode view)
  destroySwapchain d n := d.drop .swapchain n Backend.destroySwapchain
  configureSwapchain d n := d.attempt .configureSwapchain (Backend.configureSwapchain · n)
  acquireImage d n slot := d.attempt .acquireImage (Backend.acquireImage · n slot)
  present d n point := d.attempt .present (Backend.present · n point)
  acquiredLayout := Backend.acquiredLayout δ
  format := Backend.format δ
  layout := Backend.layout δ
  srcScope := Backend.srcScope δ
  dstScope := Backend.dstScope δ

end LRHI
