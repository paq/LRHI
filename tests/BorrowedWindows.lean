module
public import LRHI
public section
open LRHI

@[extern "test_hwnd_create"] opaque createHost (composition : Bool) : IO UInt64
@[extern "test_hwnd_size"] opaque resizeHost (handle : UInt64) (size : UInt32) : IO Unit
@[extern "test_hwnd_close"] opaque closeHost (handle : UInt64) : IO Unit

@[extern "test_hwnd_minimize"] opaque minimize (window : @& NativeWindow) (minimized : Bool) : IO Unit

unsafe def main (args : List String) : IO Unit := do
  withWindow "LRHI minimize" 320 240 fun window => do
    let original ← window.size
    minimize (Internal.window window) true
    unless (← window.size) == (0, 0) do throw (IO.userError "minimized window has a drawable size")
    minimize (Internal.window window) false
    unless (← window.size) == original do throw (IO.userError "restore changed the window size")
  withDevice D3D12.Device { validation := true, requirePresentation := true, forceWarp := args.contains "--warp" } fun d => do
    for composition in [false,true] do
      let expected ← IO.mkRef (← d.submit [])
      let host ← createHost composition
      try
        withBorrowedWindow host fun window => do
          let support := (← d.surfaceCapabilities window).find? (·.format == .bgra8Srgb)
          unless support.bind (·.viewFormat) == some .bgra8Unorm do
            throw (IO.userError "missing UNORM swapchain view")
          d.withSwapchain window .bgra8Srgb (viewFormat := some .bgra8Unorm) fun s => do
            let dst ← d.createBuffer { size := 8192, memory := .readback, usage := Use.copyDst ||| Use.hostRead }
            let failed ← try
              discard <| d.frame s fun _ => throw (IO.userError "retry")
              pure false
            catch e => pure (e.toString == "retry")
            unless failed do throw (IO.userError "frame callback did not run")
            for size in [16,0,32] do
              resizeHost host size.toUInt32
              let point ← d.frame s fun f => do
                unless f.width == size && f.height == size do throw (IO.userError "wrong client size")
                if hp : TexturePlacement { size := 8192, memory := .readback, usage := Use.copyDst ||| Use.hostRead }
                    (frameDesc .bgra8Srgb f.width f.height) 0 0 0 then
                  return [.render f.width f.height colors![f.target (.clear 1 0 0 1)] [],
                    .render f.width f.height colors![f.view .bgra8Unorm .load] [],
                    .copyTextureToBuffer f.image dst (placement := hp), .hostRead dst]
                throw (IO.userError "unexpected capture size")
              if size == 0 then
                unless point.isNone do throw (IO.userError "minimized host rendered")
              else
                let some done := point | throw (IO.userError "missing drawable")
                expected.modify (· + 1)
                unless done == (← expected.get) do throw (IO.userError "resize consumed a submission point")
                d.wait done
                unless (← d.readBuffer dst 0 4) == ⟨#[0,0,255,255]⟩ do throw (IO.userError "bad BGRA capture")
            d.destroyBuffer dst
        unless (← d.completedValue) == (← expected.get) do
          throw (IO.userError "swapchain destruction advanced the submission timeline")
        resizeHost host 24
        IO.println s!"borrowed HWND passed, composition={composition}"
      finally closeHost host
