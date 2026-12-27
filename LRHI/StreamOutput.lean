module
public import LRHI.Device

public section
namespace LRHI.StreamOutput

/-- The first 16 bytes are draw arguments. Two primitive counters follow. -/
abbrev statistics : BufferDesc :=
  { size := 24, usage := Use.storageWriteCS ||| Use.copySrc ||| Use.indirect }

abbrev output (stride capacity : Nat) : BufferDesc :=
  { size := stride * capacity, usage := Use.storageWriteCS ||| Use.storageReadGraphics ||| Use.copySrc }

structure Plan where
  groups : Nat
  constants : List UInt32

/-- Generate the launch for stream.slang using the reflected output stride. -/
def plan (shader : ShaderInterface) (desc : BufferDesc) (primitives arity : Nat)
    (first : Nat := 0) : Except String Plan := do
  let some binding := shader.bindings.find? (·.name == "captured")
    | throw "missing captured vertex stream"
  unless binding.kind == .writeStorage && binding.minSize > 0 && shader.threads == (64, 1, 1) &&
      desc.size % binding.minSize == 0 && desc.Allows Use.storageWriteCS &&
      arity > 0 && arity <= 3 && first + primitives * arity < 2^32 && primitives < 2^32 do
    throw "incompatible stream output layout"
  let capacity := min primitives (desc.size / binding.minSize / arity)
  let groups := max 1 ((capacity * arity + 63) / 64)
  unless groups <= 65535 do throw "stream dispatch exceeds group limits"
  return ⟨groups, [primitives.toUInt32, capacity.toUInt32, arity.toUInt32, first.toUInt32]⟩

structure Counts where
  written : Nat
  needed : Nat
  deriving Repr, DecidableEq

def decode (bytes : ByteArray) : Except String Counts := do
  unless bytes.size == 24 do throw "invalid stream output statistics size"
  let word := fun (i : Nat) => (List.range 4).foldl (init := 0) fun n j =>
    n ||| (bytes[i+j]!.toNat <<< (8*j))
  let written := word 16
  let needed := word 20
  unless written <= needed do throw "invalid stream primitive count"
  return ⟨written, needed⟩

end LRHI.StreamOutput
