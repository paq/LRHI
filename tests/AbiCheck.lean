module

public import LRHI

/-!
# Native constants

`lake -d tests exe abicheck <vulkan|d3d12|metal>` prints a source file with one static assertion for
each native constant that Lean uses. Compiling it checks them against the real headers.
-/

public section

open LRHI

def layouts : List Layout :=
  [.undefined, .linear, .general, .shaderReadOnly, .colorAttachment, .depthAttachment,
   .depthReadOnly, .copySrc, .copyDst, .present, .common]

def constants (uses : List LoweredUse) (layout : Layout → Const) (format : Format → Const) :
    List Const :=
  uses.flatMap (fun u => u.stages ++ u.access) ++ layouts.map layout ++ Format.all.map format

def source (includes : List String) (cs : List Const) : String :=
  let asserts := cs.map fun c =>
    s!"static_assert((unsigned long long)({c.name}) == {c.value}ull, \"{c.name}\");"
  "\n".intercalate (includes ++ asserts.eraseDups) ++ "\n"

def main (args : List String) : IO UInt32 := do
  match args with
  | ["vulkan"] =>
    IO.print (source ["#include <vulkan/vulkan_core.h>"]
      (constants Vulkan.uses Vulkan.layout Vulkan.format))
  | ["d3d12"] =>
    -- The layout is an unsigned 32-bit enum, but a compiler may give it a signed type.
    IO.print (source ["#include <windows.h>", "#include <directx/d3d12.h>"]
      (D3D12.Acc.noAccess :: constants D3D12.uses D3D12.layout D3D12.format))
  | ["metal"] =>
    IO.print (source ["#include <assert.h>", "#import <Metal/Metal.h>"]
      (constants Metal.uses Metal.layout Metal.format))
  | _ =>
    IO.eprintln "usage: abicheck <vulkan|d3d12|metal>"
    return 2
  return 0
