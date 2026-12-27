module

public import LRHI

/-!
# What a window sees

`lake -d tests exe inputlog [seconds]` opens a window and prints what the keyboard and the mouse do to it,
until it is closed or the time is over. It is for checking the input of a system by hand, or with a
program that sends keys. It uses no GPU.
-/

public section

open LRHI

def main (args : List String) : IO UInt32 := do
  let seconds := (args.head?.bind String.toNat?).getD 60
  withWindow "LRHI input" 320 200 fun window => do
    let start ← IO.monoMsNow
    IO.println "ready"
    while (← window.poll) && (← IO.monoMsNow) - start < 1000 * seconds do
      let input ← window.input
      for key in Key.all do
        if input.pressed key then IO.println s!"pressed {repr key}"
        if input.released key then IO.println s!"released {repr key}"
      if input.moved != (0, 0) then IO.println s!"moved {input.moved} to {input.mouse.getD (0, 0)}"
      if input.scrolled != (0, 0) then IO.println s!"scrolled {input.scrolled}"
      (← IO.getStdout).flush
      IO.sleep 10
    IO.println "closed"
  return 0
