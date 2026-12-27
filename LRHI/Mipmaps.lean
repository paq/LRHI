module

public import LRHI.Device
public meta import LRHI.Slang

public section

namespace LRHI

compute_shader downsample from "Shaders/downsample.slang"

/-- Build the remaining levels of one R32Float layer on the GPU. The caller can
reuse the pipeline across images and append these commands to any submission. -/
def mipCommands {σ : Type} {t : TextureDesc}
    (pipeline : ComputePipeline σ downsample.interface) (texture : Texture σ t)
    (layer : Nat := 0) (first : Nat := 0)
    (format : t.format = .r32Float := by lrhi_auto)
    (plane : t.depth = 1 := by lrhi_auto)
    (single : t.samples = 1 := by lrhi_auto)
    (storage : t.storage = true := by lrhi_auto)
    (valid : layer < t.layers ∧ first < t.mips := by lrhi_auto) :
    Except Error (List (Command σ)) := do
  let mut commands := #[]
  for mip in [first + 1:t.mips] do
    let x := (t.mipWidth mip + 7) / 8
    let y := (t.mipHeight mip + 7) / 8
    if hg : DispatchSize x y 1 then
      if h : mip < t.mips then
        have hl := valid.1
        have hp : mip - 1 < t.mips := by omega
        commands := commands.push (.dispatch pipeline
          (.image texture (.image texture .nil mip layer (by
            simp [Binding.acceptsImage, format, plane, storage, single, h, hl]))
            (mip - 1) layer (by simp [Binding.acceptsImage, format, plane, single, hp, hl]))
          x y 1 hg)
    else throw (.invalid "mipmap dispatch exceeds device limits")
  return commands.toList

compute_shader upscaleScalar from "Shaders/upscale.slang"

structure UpscaleSizes where
  minimum : Nat × Nat
  recommended : Nat × Nat
  maximum : Nat × Nat
  deriving Repr, BEq

def upscaleSizes (supported : Bool) (width height : Nat) : Except String UpscaleSizes := do
  unless supported do throw "R32Float upscaling unsupported"
  unless width > 0 && height > 0 && width <= maxTextureExtent && height <= maxTextureExtent do
    throw "invalid upscale extent"
  return ⟨(1, 1), ((width + 1) / 2, (height + 1) / 2), (width, height)⟩

def Device.upscaleSizes {σ δ : Type} [Backend δ] (d : Device σ δ) (width height : Nat) :
    IO UpscaleSizes := do
  let f ← d.formatProperties .r32Float
  IO.ofExcept (LRHI.upscaleSizes (f.sampled && f.storage) width height)

abbrev upscaleImage (w h : Nat) : TextureDesc :=
  { width := w, height := h, format := .r32Float, storage := true }

/-- Omit the previous output on the first frame, a camera cut, or resize. -/
def upscale {σ : Type} {iw ih ow oh : Nat} (pipeline : ComputePipeline σ upscaleScalar.interface)
    (input : Texture σ (upscaleImage iw ih)) (output : Texture σ (upscaleImage ow oh))
    (previous : Option (Texture σ (upscaleImage ow oh)) := none) : Except String (Command σ) := do
  unless iw <= ow && ih <= oh do throw "upscale input exceeds output"
  let x := (ow + 7) / 8
  let y := (oh + 7) / 8
  if hg : DispatchSize x y 1 then
    match previous with
    | none => return .dispatch pipeline (.push [1] (.image input (.image input (.image output .nil 0 0 rfl) 0 0 rfl) 0 0 rfl)) x y 1 hg
    | some prev => return .dispatch pipeline (.push [0] (.image input (.image prev (.image output .nil 0 0 rfl) 0 0 rfl) 0 0 rfl)) x y 1 hg
  else throw "invalid upscale dispatch"

end LRHI
