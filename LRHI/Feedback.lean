module

public import LRHI.Device

public section

namespace LRHI

/-- Per-tile feedback for the explicit nearest-clamp sampler in feedback.slang. -/
structure FeedbackMap where
  columns : Nat
  rows : Nat
  mips : Nat
  tileSize : Nat
  deriving Repr, DecidableEq

namespace FeedbackMap

def forTexture (t : TextureDesc) (tileSize : Nat) : Except String FeedbackMap := do
  unless tileSize > 0 && tileSize <= maxTextureExtent && t.Valid && t.depth == 1 &&
      t.samples == 1 && !t.format.isDepth && t.format != .r32Uint && t.format != .r8Uint do
    throw "incompatible feedback texture or tile size"
  return ⟨(t.width + tileSize - 1) / tileSize, (t.height + tileSize - 1) / tileSize, t.mips, tileSize⟩

abbrev bufferDesc (f : FeedbackMap) : BufferDesc :=
  { size := f.columns * f.rows * 4, usage := Use.storageWriteCS ||| Use.copySrc ||| Use.copyDst }

def reset {σ : Type} (f : FeedbackMap) (b : Buffer σ f.bufferDesc)
    (positive : 0 < f.columns * f.rows := by lrhi_auto) : Command σ :=
  .fillBuffer b 0 (bounds := by constructor; simp)
    (aligned := by simp [bufferDesc]; omega) (usage := by simp [BufferDesc.Allows]; decide)

structure Region where
  x : Nat
  y : Nat
  used : List Nat
  deriving Repr, DecidableEq

def Region.minMip (r : Region) : Option Nat := r.used.head?

def decode (f : FeedbackMap) (bytes : ByteArray) : Except String (Array Region) := do
  unless bytes.size == f.bufferDesc.size && f.mips <= 32 do throw "invalid feedback extent"
  let mut result := #[]
  for i in [:f.columns * f.rows] do
    let mut bits := 0
    for j in [:4] do
      bits := bits ||| (bytes[4*i+j]!.toNat <<< (8*j))
    unless bits < 2 ^ f.mips do throw "invalid mip in feedback"
    let used := (List.range f.mips).filter (fun m => bits.testBit m)
    result := result.push ⟨i % f.columns, i / f.columns, used⟩
  return result

end FeedbackMap
end LRHI
