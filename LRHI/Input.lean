module

public import LRHI.Backend.Basic

/-!
# Keyboard and mouse

The native side only collects events. What they mean is decided here: which keys are held, which
have been pressed since the last look, and what happens to them when the window loses the keyboard.

`Input.pressed_of_down` is the reason to keep more than the state of each key. A key that is tapped
between two looks is up both times, but the program still learns that it was pressed.
-/

@[expose] public section

-- The letters are keys here.
set_option linter.constructorNameAsVariable false

namespace LRHI

/-- A key by its place on the keyboard, or a button of the mouse. The names are those of the US
layout, so `w` is the key to the right of `tab` and `q`, whatever is printed on it. -/
inductive Key where
  | a | b | c | d | e | f | g | h | i | j | k | l | m
  | n | o | p | q | r | s | t | u | v | w | x | y | z
  | digit0 | digit1 | digit2 | digit3 | digit4 | digit5 | digit6 | digit7 | digit8 | digit9
  | f1 | f2 | f3 | f4 | f5 | f6 | f7 | f8 | f9 | f10 | f11 | f12
  | escape | tab | capsLock | space | enter | backspace
  | grave | minus | equal | leftBracket | rightBracket | backslash
  | semicolon | quote | comma | period | slash
  /-- Between the left shift and `z`, on ISO keyboards. -/
  | intlBackslash
  /-- To the left of the right shift, on Japanese keyboards. -/
  | intlRo
  /-- To the left of `backspace`, on Japanese keyboards. -/
  | intlYen
  | left | right | up | down
  | insert | delete | home | endKey | pageUp | pageDown
  | leftShift | rightShift | leftControl | rightControl | leftAlt | rightAlt
  /-- The Windows key, or Command. -/
  | leftSuper
  | rightSuper
  | menu | scrollLock | pause | numLock
  | pad0 | pad1 | pad2 | pad3 | pad4 | pad5 | pad6 | pad7 | pad8 | pad9
  | padDecimal | padDivide | padMultiply | padSubtract | padAdd | padEnter
  | mouseLeft | mouseRight | mouseMiddle
  /-- The buttons on the side of a mouse. -/
  | mouseBack
  | mouseForward
  deriving Repr, DecidableEq, Inhabited, Hashable

/-- Where windows come from. Each numbers the keys in its own way. -/
inductive WindowSystem where
  | win32 | x11 | appkit
  deriving Repr, DecidableEq

/-- The one of the system that the program runs on. -/
def WindowSystem.current : WindowSystem :=
  if System.Platform.isWindows then .win32 else if System.Platform.isOSX then .appkit else .x11

namespace Key

def all : List Key :=
  [a, b, c, d, e, f, g, h, i, j, k, l, m, n, o, p, q, r, s, t, u, v, w, x, y, z,
   digit0, digit1, digit2, digit3, digit4, digit5, digit6, digit7, digit8, digit9,
   f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12,
   escape, tab, capsLock, space, enter, backspace,
   grave, minus, equal, leftBracket, rightBracket, backslash,
   semicolon, quote, comma, period, slash, intlBackslash, intlRo, intlYen,
   left, right, up, down, insert, delete, home, endKey, pageUp, pageDown,
   leftShift, rightShift, leftControl, rightControl, leftAlt, rightAlt, leftSuper, rightSuper,
   menu, scrollLock, pause, numLock,
   pad0, pad1, pad2, pad3, pad4, pad5, pad6, pad7, pad8, pad9,
   padDecimal, padDivide, padMultiply, padSubtract, padAdd, padEnter,
   mouseLeft, mouseRight, mouseMiddle, mouseBack, mouseForward]

theorem mem_all (x : Key) : x ∈ all := by cases x <;> decide

/-- The number that Linux gives a key, or zero for a button of the mouse. -/
def linux : Key → Const
  | a => ⟨"KEY_A", 30⟩ | b => ⟨"KEY_B", 48⟩ | c => ⟨"KEY_C", 46⟩ | d => ⟨"KEY_D", 32⟩
  | e => ⟨"KEY_E", 18⟩ | f => ⟨"KEY_F", 33⟩ | g => ⟨"KEY_G", 34⟩ | h => ⟨"KEY_H", 35⟩
  | i => ⟨"KEY_I", 23⟩ | j => ⟨"KEY_J", 36⟩ | k => ⟨"KEY_K", 37⟩ | l => ⟨"KEY_L", 38⟩
  | m => ⟨"KEY_M", 50⟩ | n => ⟨"KEY_N", 49⟩ | o => ⟨"KEY_O", 24⟩ | p => ⟨"KEY_P", 25⟩
  | q => ⟨"KEY_Q", 16⟩ | r => ⟨"KEY_R", 19⟩ | s => ⟨"KEY_S", 31⟩ | t => ⟨"KEY_T", 20⟩
  | u => ⟨"KEY_U", 22⟩ | v => ⟨"KEY_V", 47⟩ | w => ⟨"KEY_W", 17⟩ | x => ⟨"KEY_X", 45⟩
  | y => ⟨"KEY_Y", 21⟩ | z => ⟨"KEY_Z", 44⟩
  | digit0 => ⟨"KEY_0", 11⟩ | digit1 => ⟨"KEY_1", 2⟩ | digit2 => ⟨"KEY_2", 3⟩
  | digit3 => ⟨"KEY_3", 4⟩ | digit4 => ⟨"KEY_4", 5⟩ | digit5 => ⟨"KEY_5", 6⟩
  | digit6 => ⟨"KEY_6", 7⟩ | digit7 => ⟨"KEY_7", 8⟩ | digit8 => ⟨"KEY_8", 9⟩
  | digit9 => ⟨"KEY_9", 10⟩
  | f1 => ⟨"KEY_F1", 59⟩ | f2 => ⟨"KEY_F2", 60⟩ | f3 => ⟨"KEY_F3", 61⟩ | f4 => ⟨"KEY_F4", 62⟩
  | f5 => ⟨"KEY_F5", 63⟩ | f6 => ⟨"KEY_F6", 64⟩ | f7 => ⟨"KEY_F7", 65⟩ | f8 => ⟨"KEY_F8", 66⟩
  | f9 => ⟨"KEY_F9", 67⟩ | f10 => ⟨"KEY_F10", 68⟩ | f11 => ⟨"KEY_F11", 87⟩
  | f12 => ⟨"KEY_F12", 88⟩
  | escape => ⟨"KEY_ESC", 1⟩ | tab => ⟨"KEY_TAB", 15⟩ | capsLock => ⟨"KEY_CAPSLOCK", 58⟩
  | space => ⟨"KEY_SPACE", 57⟩ | enter => ⟨"KEY_ENTER", 28⟩ | backspace => ⟨"KEY_BACKSPACE", 14⟩
  | grave => ⟨"KEY_GRAVE", 41⟩ | minus => ⟨"KEY_MINUS", 12⟩ | equal => ⟨"KEY_EQUAL", 13⟩
  | leftBracket => ⟨"KEY_LEFTBRACE", 26⟩ | rightBracket => ⟨"KEY_RIGHTBRACE", 27⟩
  | backslash => ⟨"KEY_BACKSLASH", 43⟩ | semicolon => ⟨"KEY_SEMICOLON", 39⟩
  | quote => ⟨"KEY_APOSTROPHE", 40⟩ | comma => ⟨"KEY_COMMA", 51⟩ | period => ⟨"KEY_DOT", 52⟩
  | slash => ⟨"KEY_SLASH", 53⟩
  | intlBackslash => ⟨"KEY_102ND", 86⟩ | intlRo => ⟨"KEY_RO", 89⟩ | intlYen => ⟨"KEY_YEN", 124⟩
  | left => ⟨"KEY_LEFT", 105⟩ | right => ⟨"KEY_RIGHT", 106⟩ | up => ⟨"KEY_UP", 103⟩
  | down => ⟨"KEY_DOWN", 108⟩
  | insert => ⟨"KEY_INSERT", 110⟩ | delete => ⟨"KEY_DELETE", 111⟩ | home => ⟨"KEY_HOME", 102⟩
  | endKey => ⟨"KEY_END", 107⟩ | pageUp => ⟨"KEY_PAGEUP", 104⟩
  | pageDown => ⟨"KEY_PAGEDOWN", 109⟩
  | leftShift => ⟨"KEY_LEFTSHIFT", 42⟩ | rightShift => ⟨"KEY_RIGHTSHIFT", 54⟩
  | leftControl => ⟨"KEY_LEFTCTRL", 29⟩ | rightControl => ⟨"KEY_RIGHTCTRL", 97⟩
  | leftAlt => ⟨"KEY_LEFTALT", 56⟩ | rightAlt => ⟨"KEY_RIGHTALT", 100⟩
  | leftSuper => ⟨"KEY_LEFTMETA", 125⟩ | rightSuper => ⟨"KEY_RIGHTMETA", 126⟩
  | menu => ⟨"KEY_COMPOSE", 127⟩ | scrollLock => ⟨"KEY_SCROLLLOCK", 70⟩
  | pause => ⟨"KEY_PAUSE", 119⟩ | numLock => ⟨"KEY_NUMLOCK", 69⟩
  | pad0 => ⟨"KEY_KP0", 82⟩ | pad1 => ⟨"KEY_KP1", 79⟩ | pad2 => ⟨"KEY_KP2", 80⟩
  | pad3 => ⟨"KEY_KP3", 81⟩ | pad4 => ⟨"KEY_KP4", 75⟩ | pad5 => ⟨"KEY_KP5", 76⟩
  | pad6 => ⟨"KEY_KP6", 77⟩ | pad7 => ⟨"KEY_KP7", 71⟩ | pad8 => ⟨"KEY_KP8", 72⟩
  | pad9 => ⟨"KEY_KP9", 73⟩ | padDecimal => ⟨"KEY_KPDOT", 83⟩ | padDivide => ⟨"KEY_KPSLASH", 98⟩
  | padMultiply => ⟨"KEY_KPASTERISK", 55⟩ | padSubtract => ⟨"KEY_KPMINUS", 74⟩
  | padAdd => ⟨"KEY_KPPLUS", 78⟩ | padEnter => ⟨"KEY_KPENTER", 96⟩
  | mouseLeft | mouseRight | mouseMiddle | mouseBack | mouseForward => ⟨"KEY_RESERVED", 0⟩

/-- The scan code of a key on Windows, with the "extended" bit above its eight bits. Up to 88 they
are the numbers of Linux, which took them from the same keyboard. No header has them. -/
def windows : Key → UInt64
  | pause => 0x45 | numLock => 0x145
  | intlRo => 0x73 | intlYen => 0x7d
  | left => 0x14b | right => 0x14d | up => 0x148 | down => 0x150
  | insert => 0x152 | delete => 0x153 | home => 0x147 | endKey => 0x14f
  | pageUp => 0x149 | pageDown => 0x151
  | rightControl => 0x11d | rightAlt => 0x138 | leftSuper => 0x15b | rightSuper => 0x15c
  | menu => 0x15d | padDivide => 0x135 | padEnter => 0x11c
  | other => other.linux.value

/-- The virtual key code of macOS. Keyboards for it have F14 and F15 where others have `scrollLock`
and `pause`, `help` for `insert`, and `clear` for `numLock`. -/
def macos : Key → Const
  | a => ⟨"kVK_ANSI_A", 0x00⟩ | b => ⟨"kVK_ANSI_B", 0x0b⟩ | c => ⟨"kVK_ANSI_C", 0x08⟩
  | d => ⟨"kVK_ANSI_D", 0x02⟩ | e => ⟨"kVK_ANSI_E", 0x0e⟩ | f => ⟨"kVK_ANSI_F", 0x03⟩
  | g => ⟨"kVK_ANSI_G", 0x05⟩ | h => ⟨"kVK_ANSI_H", 0x04⟩ | i => ⟨"kVK_ANSI_I", 0x22⟩
  | j => ⟨"kVK_ANSI_J", 0x26⟩ | k => ⟨"kVK_ANSI_K", 0x28⟩ | l => ⟨"kVK_ANSI_L", 0x25⟩
  | m => ⟨"kVK_ANSI_M", 0x2e⟩ | n => ⟨"kVK_ANSI_N", 0x2d⟩ | o => ⟨"kVK_ANSI_O", 0x1f⟩
  | p => ⟨"kVK_ANSI_P", 0x23⟩ | q => ⟨"kVK_ANSI_Q", 0x0c⟩ | r => ⟨"kVK_ANSI_R", 0x0f⟩
  | s => ⟨"kVK_ANSI_S", 0x01⟩ | t => ⟨"kVK_ANSI_T", 0x11⟩ | u => ⟨"kVK_ANSI_U", 0x20⟩
  | v => ⟨"kVK_ANSI_V", 0x09⟩ | w => ⟨"kVK_ANSI_W", 0x0d⟩ | x => ⟨"kVK_ANSI_X", 0x07⟩
  | y => ⟨"kVK_ANSI_Y", 0x10⟩ | z => ⟨"kVK_ANSI_Z", 0x06⟩
  | digit0 => ⟨"kVK_ANSI_0", 0x1d⟩ | digit1 => ⟨"kVK_ANSI_1", 0x12⟩
  | digit2 => ⟨"kVK_ANSI_2", 0x13⟩ | digit3 => ⟨"kVK_ANSI_3", 0x14⟩
  | digit4 => ⟨"kVK_ANSI_4", 0x15⟩ | digit5 => ⟨"kVK_ANSI_5", 0x17⟩
  | digit6 => ⟨"kVK_ANSI_6", 0x16⟩ | digit7 => ⟨"kVK_ANSI_7", 0x1a⟩
  | digit8 => ⟨"kVK_ANSI_8", 0x1c⟩ | digit9 => ⟨"kVK_ANSI_9", 0x19⟩
  | f1 => ⟨"kVK_F1", 0x7a⟩ | f2 => ⟨"kVK_F2", 0x78⟩ | f3 => ⟨"kVK_F3", 0x63⟩
  | f4 => ⟨"kVK_F4", 0x76⟩ | f5 => ⟨"kVK_F5", 0x60⟩ | f6 => ⟨"kVK_F6", 0x61⟩
  | f7 => ⟨"kVK_F7", 0x62⟩ | f8 => ⟨"kVK_F8", 0x64⟩ | f9 => ⟨"kVK_F9", 0x65⟩
  | f10 => ⟨"kVK_F10", 0x6d⟩ | f11 => ⟨"kVK_F11", 0x67⟩ | f12 => ⟨"kVK_F12", 0x6f⟩
  | escape => ⟨"kVK_Escape", 0x35⟩ | tab => ⟨"kVK_Tab", 0x30⟩
  | capsLock => ⟨"kVK_CapsLock", 0x39⟩ | space => ⟨"kVK_Space", 0x31⟩
  | enter => ⟨"kVK_Return", 0x24⟩ | backspace => ⟨"kVK_Delete", 0x33⟩
  | grave => ⟨"kVK_ANSI_Grave", 0x32⟩ | minus => ⟨"kVK_ANSI_Minus", 0x1b⟩
  | equal => ⟨"kVK_ANSI_Equal", 0x18⟩ | leftBracket => ⟨"kVK_ANSI_LeftBracket", 0x21⟩
  | rightBracket => ⟨"kVK_ANSI_RightBracket", 0x1e⟩ | backslash => ⟨"kVK_ANSI_Backslash", 0x2a⟩
  | semicolon => ⟨"kVK_ANSI_Semicolon", 0x29⟩ | quote => ⟨"kVK_ANSI_Quote", 0x27⟩
  | comma => ⟨"kVK_ANSI_Comma", 0x2b⟩ | period => ⟨"kVK_ANSI_Period", 0x2f⟩
  | slash => ⟨"kVK_ANSI_Slash", 0x2c⟩
  | intlBackslash => ⟨"kVK_ISO_Section", 0x0a⟩ | intlRo => ⟨"kVK_JIS_Underscore", 0x5e⟩
  | intlYen => ⟨"kVK_JIS_Yen", 0x5d⟩
  | left => ⟨"kVK_LeftArrow", 0x7b⟩ | right => ⟨"kVK_RightArrow", 0x7c⟩
  | up => ⟨"kVK_UpArrow", 0x7e⟩ | down => ⟨"kVK_DownArrow", 0x7d⟩
  | insert => ⟨"kVK_Help", 0x72⟩ | delete => ⟨"kVK_ForwardDelete", 0x75⟩
  | home => ⟨"kVK_Home", 0x73⟩ | endKey => ⟨"kVK_End", 0x77⟩
  | pageUp => ⟨"kVK_PageUp", 0x74⟩ | pageDown => ⟨"kVK_PageDown", 0x79⟩
  | leftShift => ⟨"kVK_Shift", 0x38⟩ | rightShift => ⟨"kVK_RightShift", 0x3c⟩
  | leftControl => ⟨"kVK_Control", 0x3b⟩ | rightControl => ⟨"kVK_RightControl", 0x3e⟩
  | leftAlt => ⟨"kVK_Option", 0x3a⟩ | rightAlt => ⟨"kVK_RightOption", 0x3d⟩
  | leftSuper => ⟨"kVK_Command", 0x37⟩ | rightSuper => ⟨"kVK_RightCommand", 0x36⟩
  | menu => ⟨"kVK_ContextualMenu", 0x6e⟩ | scrollLock => ⟨"kVK_F14", 0x6b⟩
  | pause => ⟨"kVK_F15", 0x71⟩ | numLock => ⟨"kVK_ANSI_KeypadClear", 0x47⟩
  | pad0 => ⟨"kVK_ANSI_Keypad0", 0x52⟩ | pad1 => ⟨"kVK_ANSI_Keypad1", 0x53⟩
  | pad2 => ⟨"kVK_ANSI_Keypad2", 0x54⟩ | pad3 => ⟨"kVK_ANSI_Keypad3", 0x55⟩
  | pad4 => ⟨"kVK_ANSI_Keypad4", 0x56⟩ | pad5 => ⟨"kVK_ANSI_Keypad5", 0x57⟩
  | pad6 => ⟨"kVK_ANSI_Keypad6", 0x58⟩ | pad7 => ⟨"kVK_ANSI_Keypad7", 0x59⟩
  | pad8 => ⟨"kVK_ANSI_Keypad8", 0x5b⟩ | pad9 => ⟨"kVK_ANSI_Keypad9", 0x5c⟩
  | padDecimal => ⟨"kVK_ANSI_KeypadDecimal", 0x41⟩ | padDivide => ⟨"kVK_ANSI_KeypadDivide", 0x4b⟩
  | padMultiply => ⟨"kVK_ANSI_KeypadMultiply", 0x43⟩
  | padSubtract => ⟨"kVK_ANSI_KeypadMinus", 0x4e⟩ | padAdd => ⟨"kVK_ANSI_KeypadPlus", 0x45⟩
  | padEnter => ⟨"kVK_ANSI_KeypadEnter", 0x4c⟩
  | mouseLeft | mouseRight | mouseMiddle | mouseBack | mouseForward => ⟨"kVK_ANSI_A", 0⟩

/-- The number of a button in an event of the shim, which starts them at `0x1000`, above the keys. -/
def button : Key → Option UInt64
  | mouseLeft => some 0x1000
  | mouseRight => some 0x1001
  | mouseMiddle => some 0x1002
  | mouseBack => some 0x1003
  | mouseForward => some 0x1004
  | _ => none

/-- The number of a key in an event of the shim. -/
def code (system : WindowSystem) (x : Key) : UInt64 :=
  x.button.getD <| match system with
    | .win32 => x.windows
    -- X11 leaves the numbers below eight out, for historical reasons.
    | .x11 => x.linux.value + 8
    | .appkit => x.macos.value

/-- The key with this number. A keyboard can have others, which have no name here. -/
def ofCode (system : WindowSystem) (n : UInt64) : Option Key := all.find? (·.code system == n)

/-- Every key is found by its own number. So no two keys share one. -/
theorem ofCode_code (system : WindowSystem) (x : Key) : ofCode system (x.code system) = some x := by
  cases system <;> cases x <;> decide +kernel

theorem code_injective (system : WindowSystem) {x y : Key} (h : x.code system = y.code system) : x = y := by
  have := ofCode_code system x
  rw [h, ofCode_code] at this
  exact (Option.some.inj this).symm

end Key

/-- What the user does. -/
inductive InputEvent where
  /-- Repeats while the key is held, on some systems. -/
  | down (k : Key)
  | up (k : Key)
  /-- The mouse is at this place in the area to draw to, in pixels from the top left. -/
  | move (x y : Int)
  /-- To the right and up, in 1/120 of a step of the wheel. -/
  | scroll (x y : Int)
  /-- The window loses the keyboard, and does not see when keys come up from here on. -/
  | blur
  /-- The user asks to close the window. -/
  | close
  deriving Repr, DecidableEq

/-- Take the packed events of the shim apart. The layout is that of `lrhi_event`. -/
def InputEvent.decode (system : WindowSystem) (packed : ByteArray) : List InputEvent :=
  let word (i : Nat) : UInt32 :=
    (List.range 4).foldl (fun n j => n ||| packed[4 * i + j]!.toUInt32 <<< (8 * j).toUInt32) 0
  (List.range (packed.size / 16)).filterMap fun i =>
    let key := Key.ofCode system (word (4 * i + 1)).toUInt64
    let x := (word (4 * i + 2)).toInt32.toInt
    let y := (word (4 * i + 3)).toInt32.toInt
    match word (4 * i) with
    | 0 => key.map .down
    | 1 => key.map .up
    | 2 => some (.move x y)
    | 3 => some (.scroll x y)
    | 4 => some .blur
    | 5 => some .close
    | _ => none

/-- The keyboard and the mouse at one time, and what has changed since the last look. -/
structure Input where
  heldKeys : List Key := []
  pressedKeys : List Key := []
  releasedKeys : List Key := []
  /-- Where the mouse is in the area to draw to, in pixels from the top left. While a button is held
  it can be outside. `none` until it has moved over the window. -/
  mouse : Option (Int × Int) := none
  /-- How far the mouse has moved to the right and down. -/
  moved : Int × Int := (0, 0)
  /-- How far the wheel has turned to the right and up, in 1/120 of a step. -/
  scrolled : Int × Int := (0, 0)
  /-- The user has asked to close the window. -/
  closing : Bool := false
  deriving Repr, DecidableEq, Inhabited

namespace Input

/-- The key is down. -/
def held (i : Input) (k : Key) : Bool := k ∈ i.heldKeys

/-- The key has gone down since the last look, even if it is up again. -/
def pressed (i : Input) (k : Key) : Bool := k ∈ i.pressedKeys

/-- The key has come up since the last look, even if it is down again. -/
def released (i : Input) (k : Key) : Bool := k ∈ i.releasedKeys

def apply (i : Input) : InputEvent → Input
  | .down k =>
    if k ∈ i.heldKeys then i
    else { i with heldKeys := k :: i.heldKeys, pressedKeys := i.pressedKeys.insert k }
  | .up k =>
    if k ∈ i.heldKeys then
      { i with heldKeys := i.heldKeys.filter (· != k), releasedKeys := i.releasedKeys.insert k }
    else i
  | .move x y =>
    let (x', y') := i.mouse.getD (x, y)
    { i with mouse := some (x, y), moved := (i.moved.1 + (x - x'), i.moved.2 + (y - y')) }
  | .scroll x y => { i with scrolled := (i.scrolled.1 + x, i.scrolled.2 + y) }
  -- Nothing would tell that a key has come up, so all of them do now.
  | .blur =>
    { i with heldKeys := [], releasedKeys := i.heldKeys.foldl (·.insert ·) i.releasedKeys }
  | .close => { i with closing := true }

def run (i : Input) (events : List InputEvent) : Input := events.foldl apply i

/-- The state right after a look at it: the changes have been seen. -/
def seen (i : Input) : Input :=
  { i with pressedKeys := [], releasedKeys := [], moved := (0, 0), scrolled := (0, 0) }

theorem run_append (i : Input) (first second : List InputEvent) :
    i.run (first ++ second) = (i.run first).run second := List.foldl_append

@[simp] theorem held_seen (i : Input) (k : Key) : i.seen.held k = i.held k := rfl

theorem held_down (i : Input) (k : Key) : (i.apply (.down k)).held k = true := by
  by_cases h : k ∈ i.heldKeys <;> simp [apply, held, h]

theorem held_up (i : Input) (k : Key) : (i.apply (.up k)).held k = false := by
  by_cases h : k ∈ i.heldKeys <;> simp [apply, held, h]

/-- No key stays down in a window that has lost the keyboard. -/
theorem held_blur (i : Input) (k : Key) : (i.apply .blur).held k = false := by simp [apply, held]

private theorem mem_foldl_insert {k : Key} (keys start : List Key) :
    k ∈ keys.foldl (·.insert ·) start ↔ k ∈ keys ∨ k ∈ start := by
  induction keys generalizing start with
  | nil => simp
  | cons x rest ih => simp [ih, or_assoc, or_left_comm]

private theorem pressed_apply {i : Input} {k : Key} (h : i.pressed k = true) (e : InputEvent) :
    (i.apply e).pressed k = true := by
  cases e <;> simp only [apply, pressed] at * <;> (try split) <;> simp_all

private theorem released_apply {i : Input} {k : Key} (h : i.released k = true) (e : InputEvent) :
    (i.apply e).released k = true := by
  cases e <;> simp only [apply, released] at * <;> (try split) <;> simp_all [mem_foldl_insert]

theorem pressed_run {i : Input} {k : Key} (h : i.pressed k = true) (events : List InputEvent) :
    (i.run events).pressed k = true := by
  induction events generalizing i with
  | nil => exact h
  | cons e rest ih => exact ih (pressed_apply h e)

theorem released_run {i : Input} {k : Key} (h : i.released k = true) (events : List InputEvent) :
    (i.run events).released k = true := by
  induction events generalizing i with
  | nil => exact h
  | cons e rest ih => exact ih (released_apply h e)

/-- A key becomes held only when it is pressed. -/
theorem pressed_of_held {i : Input} {k : Key} (events : List InputEvent) (before : i.held k = false)
    (after : (i.run events).held k = true) : (i.run events).pressed k = true := by
  induction events generalizing i with
  | nil => simp_all [run]
  | cons e rest ih =>
    by_cases h : (i.apply e).held k = true
    · refine pressed_run (i := i.apply e) ?_ rest
      cases e <;> simp only [apply, held, pressed] at * <;> (try split at h) <;> (try split) <;>
        simp_all
    · exact ih (by simpa using h) after

/-- A key that was held and is not any more has been released, and the program is told. -/
theorem released_of_not_held {i : Input} {k : Key} (events : List InputEvent)
    (before : i.held k = true) (after : (i.run events).held k = false) :
    (i.run events).released k = true := by
  induction events generalizing i with
  | nil => simp_all [run]
  | cons e rest ih =>
    by_cases h : (i.apply e).held k = true
    · exact ih h after
    · refine released_run (i := i.apply e) ?_ rest
      cases e <;> simp only [apply, held, released] at * <;> (try split at h) <;> (try split) <;>
        simp_all [mem_foldl_insert]

/-- No press is missed, however short it is: a key that was up and goes down is `pressed` at the next
look, whether or not it is up again by then. -/
theorem pressed_of_down {i : Input} {k : Key} {events : List InputEvent} (before : i.held k = false)
    (h : .down k ∈ events) : (i.run events).pressed k = true := by
  obtain ⟨first, rest, rfl⟩ := List.append_of_mem h
  rw [run_append]
  refine pressed_run (i := (i.run first).apply (.down k)) ?_ rest
  by_cases mid : (i.run first).held k = true
  · exact pressed_apply (pressed_of_held first before mid) _
  · simp_all [apply, held, pressed]

/-- The mouse has moved by the difference of its two places. -/
theorem mouse_run {i : Input} {x y : Int} (events : List InputEvent) (h : i.mouse = some (x, y)) :
    (i.run events).mouse = some
      (x + ((i.run events).moved.1 - i.moved.1), y + ((i.run events).moved.2 - i.moved.2)) := by
  induction events generalizing i x y with
  | nil => simp [run, h]
  | cons e rest ih =>
    cases e with
    | move x' y' =>
      rw [show i.run (.move x' y' :: rest) = (i.apply (.move x' y')).run rest from rfl,
        ih (i := i.apply (.move x' y')) (x := x') (y := y') rfl]
      simp only [apply, h, Option.getD_some, Option.some.injEq, Prod.mk.injEq]
      omega
    | down k =>
      have hm : (i.apply (.down k)).mouse = some (x, y) ∧ (i.apply (.down k)).moved = i.moved := by
        simp only [apply]; split <;> simp [h]
      have := ih (i := i.apply (.down k)) hm.1
      rwa [hm.2] at this
    | up k =>
      have hm : (i.apply (.up k)).mouse = some (x, y) ∧ (i.apply (.up k)).moved = i.moved := by
        simp only [apply]; split <;> simp [h]
      have := ih (i := i.apply (.up k)) hm.1
      rwa [hm.2] at this
    | scroll _ _ => exact ih (i := i.apply _) h
    | blur => exact ih (i := i.apply _) h
    | close => exact ih (i := i.apply _) h

end Input

end LRHI
