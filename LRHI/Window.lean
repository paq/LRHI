module

public import LRHI.Input

/-!
# Windows

Presentation on Win32, Wayland, X11 and opt-in AppKit. Owned Win32, X11 and AppKit windows also report keyboard and mouse events.

A window must be used from the thread that opened it. On macOS this has to be the thread on which `main` runs.
-/

public section

namespace LRHI

namespace NativeWindow
@[extern "lrhi_window_borrow"] unsafe opaque borrow (handle view : UInt64) : IO NativeWindow
@[extern "lrhi_window_open"] opaque open' (title : @& String) (width height : UInt32) : IO NativeWindow
@[extern "lrhi_window_close"] opaque close (w : @& NativeWindow) : IO Unit
/-- Handle the pending events. The result is for `InputEvent.decode`. -/
@[extern "lrhi_window_poll"] opaque poll (w : @& NativeWindow) : IO ByteArray
/-- The width in the high half, the height in the low half. -/
@[extern "lrhi_window_size"] opaque size (w : @& NativeWindow) : IO UInt64
@[extern "lrhi_window_resize"] opaque resize (w : @& NativeWindow) (width height : UInt32) : IO Unit
end NativeWindow

/-- An open window. The scope `ω` keeps it inside its `withWindow`. -/
structure Window (ω : Type) where
  /-- Only `withWindow` opens windows. -/
  private mk ::
  private native : NativeWindow
  private state : IO.Ref Input

/-- Only for `LRHI/Device.lean`. Nothing keeps the native window inside its `withWindow`. -/
def Internal.window {ω : Type} (w : Window ω) : NativeWindow := w.native

/-- Split what the native calls pack into one word. -/
def unpackSize (packed : UInt64) : Nat × Nat := ((packed >>> 32).toNat, (packed &&& 0xffffffff).toNat)

namespace Window

variable {ω : Type}

/-- Handle the pending events. False once the user has asked to close the window. -/
def poll (w : Window ω) : IO Bool := do
  let events := InputEvent.decode .current (← w.native.poll)
  w.state.modifyGet fun i => let i := i.run events; (!i.closing, i)

/-- Handle the pending events, and look at the keyboard and the mouse. The result also has what has
changed since the last look, and nothing is missed: see `Input.pressed_of_down`.

Call it inside `Device.frame`, which has waited for the GPU by then. Before it, the input would be
older by that wait when the image is shown. -/
def input (w : Window ω) : IO Input := do
  discard w.poll
  w.state.modifyGet fun i => (i, i.seen)

/-- From now on, `poll` is false, as if the user had asked to close the window. -/
def close (w : Window ω) : IO Unit := w.state.modify (·.apply .close)

/-- The size of the area to draw to, in pixels. It is zero while the window is minimized. -/
def size (w : Window ω) : IO (Nat × Nat) := return unpackSize (← w.native.size)

/-- Ask the system for another size. It may choose a different one, or take a while. -/
def resize (w : Window ω) (width height : Nat) : IO Unit :=
  w.native.resize (.ofNatClamp width) (.ofNatClamp height)

end Window

/-- Borrow a live HWND or a CAMetalLayer plus its NSView, on the host UI thread
or a worker while the main queue is serviced.
The host must keep the handles alive throughout the callback and drive its event loop.
On macOS update drawableSize in pixels when the view changes size. -/
unsafe def withBorrowedWindow {α : Type} (handle : UInt64)
    (act : {ω : Type} → Window ω → IO α) (view : UInt64 := 0) : IO α := do
  let native ← NativeWindow.borrow handle view
  try act (⟨native, ← IO.mkRef {}⟩ : Window Unit) finally native.close

/-- Open a window whose drawing area is `width * height`, run `act`, and close the window even if
`act` throws. The result cannot mention `ω`, so the window does not outlive the call. -/
def withWindow {α : Type} (title : String) (width height : Nat)
    (act : {ω : Type} → Window ω → IO α) : IO α := do
  let native ← NativeWindow.open' title (.ofNatClamp width) (.ofNatClamp height)
  let window : Window Unit := ⟨native, ← IO.mkRef {}⟩
  try act window
  finally
    window.close
    native.close

end LRHI
