module
public import LRHI
public meta import LRHI.Slang
public section
open LRHI

graphics_shader ui from "shaders/pushGraphics.slang" (pushVertex, pushFragment)

@[extern "test_host_create"] opaque createHost : IO UInt64
@[extern "test_host_view"] opaque getView : IO UInt64
@[extern "test_host_resize"] opaque resizeHost (size : UInt32) : IO Unit
@[extern "test_host_pump"] opaque pumpHost : IO Unit
@[extern "test_host_destroy"] opaque destroyHost : IO Bool

unsafe def main : IO Unit := do
  let layer ← createHost
  let view ← getView
  withDevice Metal.Device { validation := true, requirePresentation := true } fun d => do
    withBorrowedWindow layer (view := view) fun window => do
      let supports ← d.surfaceCapabilities window
      unless supports.any (fun c => c.format == .bgra8Srgb && c.modes.contains .immediate &&
          c.modes.contains .fifo && c.displayTiming && c.viewFormat == some .bgra8Unorm) do throw (IO.userError "missing surface capabilities")
      if supports.any (·.format == .rgba8Srgb) then throw (IO.userError "Metal advertised RGBA presentation")
      let rejected ← try
        d.withSwapchain window .bgra8Srgb (mode := .mailbox) fun _ => pure false
      catch e => pure (e.toString.contains "unsupported present mode")
      unless rejected do throw (IO.userError "unsupported present mode was accepted")
      d.withSwapchain window .bgra8Srgb (mode := .immediate) fun s => do
        unless (← d.presentation s 0) == .unknown do throw (IO.userError "unexpected display time")
      let overlay ← d.createGraphicsPipeline ui [.bgra8Unorm]
      d.withSwapchain window .bgra8Srgb (viewFormat := some .bgra8Unorm) fun s => do
        let dst ← d.createBuffer { size := 8192, memory := .readback, usage := Use.copyDst ||| Use.hostRead }
        resizeHost 0
        unless (← d.frame s fun _ => throw (IO.userError "hidden first frame")).isNone do
          throw (IO.userError "hidden window acquired")
        resizeHost 16
        let failed ← try
          discard <| d.frame s fun _ => throw (IO.userError "retry")
          pure false
        catch e => pure (e.toString == "retry")
        unless failed do throw (IO.userError "frame callback did not run")
        let mut previous := 0
        let mut first : Option (Nat × Presentation) := none
        for size in [16, 0, 32] do
          resizeHost size.toUInt32
          if size != 0 then pumpHost
          let submitted ← IO.mkRef none
          let point ← d.frame s (afterSubmit := fun p => submitted.set (some p)) fun f => do
            unless f.width == size && f.height == size do throw (IO.userError "wrong drawable size")
            if hp : TexturePlacement { size := 8192, memory := .readback, usage := Use.copyDst ||| Use.hostRead }
                (frameDesc .bgra8Srgb f.width f.height) 0 0 0 then
              return [.beginInterval "scene", .render f.width f.height colors![f.target (.clear 1 0 0 1)] [],
                .endInterval, .beginInterval "overlay",
                .render f.width f.height colors![f.view .bgra8Unorm .load] [
                  .draw overlay (.push [0, 0x3f000000, 0, 0x3f800000] .nil) 3
                    (views := [{ rect := { width := 1, height := 1 } }])],
                .endInterval, .copyTextureToBuffer f.image dst (placement := hp), .hostRead dst]
            throw (IO.userError "unexpected capture size")
          unless (← submitted.get) == point do throw (IO.userError "incorrect submit callback")
          if size == 0 || (size == 32 && (← IO.getEnv "LRHI_COVERED_TEST").isSome) then
            unless point.isNone do throw (IO.userError "hidden view rendered")
          else
            let some done := point | throw (IO.userError "missing drawable")
            d.wait done
            match ← d.queryPassTimings done with
            | .ready #[scene, overlay] =>
              unless scene.name == "scene" && overlay.name == "overlay" && scene.endNs ≤ overlay.startNs do
                throw (IO.userError "incorrect swapchain interval ordering")
              IO.println s!"timed scene and overlay at point {done}"
            | .unsupported => IO.println "pass timestamps unsupported"
            | other => throw (IO.userError s!"missing swapchain pass timing: {repr other}")
            let mut status ← d.presentation s done
            if (← IO.getEnv "LRHI_VISIBLE_TEST").isSome then
              for _ in [:100] do
                pumpHost
                status ← d.presentation s done
                if let .displayed _ := status then break
              let .displayed ns := status | throw (IO.userError s!"missing displayed frame: {repr status}")
              unless previous < ns do throw (IO.userError "display timestamp did not advance")
              previous := ns
            if status == .unsupported then throw (IO.userError "no Metal display feedback")
            IO.println s!"point {done} after GPU completion: {repr status}"
            if let some (p, outcome) := first then
              unless done == p + 64 do throw (IO.userError "expected 63 interleaved submissions")
              if outcome != .unknown then
                unless (← d.presentation s p) == outcome do throw (IO.userError "lost earlier presentation")
                IO.println s!"ok: retained presentation {p} through {done}"
            else
              first := some (done, status)
              let work ← d.createBuffer { size := 4, usage := Use.copyDst }
              for _ in [:63] do d.wait (← d.submit [.fillBuffer work 0])
              d.destroyBuffer work
            unless (← d.readBuffer dst 0 8) == ⟨#[0, 128, 0, 255, 0, 0, 255, 255]⟩ do throw (IO.userError "incorrect capture")
  resizeHost 24
  unless ← destroyHost do throw (IO.userError "host was not restored")
  IO.println "ok: borrowed layer, callback retry, hidden view, resize, sRGB/UNORM BGRA capture, detach"
