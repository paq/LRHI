module
public import LRHI.Device
public import LRHI.Backend.Metal
import Lean.Data.Json

public section
namespace LRHI.Metal.Mesh

@[extern "lrhi_mtl_mesh_supported"] private opaque support (d : @& Metal.Device) : IO UInt64
@[extern "lrhi_mtl_mesh"] private opaque draw (d : @& Metal.Device) (source : @& String)
    (groups mesh task : UInt32) (indirect : Bool) : IO ByteArray

structure Program where
  private mk ::
  private source : String
  private mesh : UInt32
  private task : UInt32

private def threads (entries : Array Lean.Json) (name stage : String) : Except String UInt32 := do
  let some e := entries.find? (fun e => (e.getObjValAs? String "name").toOption == some name)
    | throw s!"missing {name}"
  unless (← e.getObjValAs? String "stage") == stage do throw s!"wrong stage for {name}"
  if stage == "fragment" then return 0
  let .ok size := e.getObjValAs? (List Nat) "threadGroupSize"
    | throw s!"missing or invalid threadGroupSize for {name}. Use a Slang build with mesh reflection, such as 2026.21"
  let [x,1,1] := size | throw "expected 1D group"
  unless x > 0 && x ≤ 256 do throw "invalid group size"
  return x.toUInt32

def program (source reflection : String) (task : Bool) : Except String Program := do
  let entries ← (← Lean.Json.parse reflection).getObjValAs? (Array Lean.Json) "entryPoints"
  discard <| threads entries "pixelMain" "fragment"
  let m ← threads entries "meshMain" "mesh"
  let t ← if task then threads entries "taskMain" "amplification" else pure 0
  return ⟨source,m,t⟩

def validate (supported : Bool) (groups : Nat) : Except String Unit := do
  unless supported do throw "mesh shaders unsupported"
  unless groups > 0 && groups ≤ 65535 do throw "invalid mesh grid"

def render {σ : Type} (d : LRHI.Device σ Metal.Device) (p : Program) (groups : Nat)
    (indirect : Bool) : IO ByteArray := do
  d.requireOperational
  IO.ofExcept <| validate ((← support d.native) != 0) groups
  draw d.native p.source groups.toUInt32 p.mesh p.task indirect
