module
public import LRHI.Device
public import LRHI.Backend.Metal

public section
namespace LRHI.Metal.Ray

structure Vec3 where
  x : Float32
  y : Float32
  z : Float32
  deriving Repr

structure Triangle where
  a : Vec3
  b : Vec3
  c : Vec3

structure Input where
  origin : Vec3
  direction : Vec3
  near : Float32 := 0
  far : Float32 := 1e30

structure Hit where
  distance : Float32
  primitive : Nat
  instanceId : Nat
  deriving Repr

structure Sizes where
  bottom : Nat
  top : Nat
  scratch : Nat
  deriving Repr

structure Scene (σ : Type) where
  private mk ::
  private handle : IO.Ref (Option UInt64)

@[extern "lrhi_mtl_ray_supported"] private opaque supportedNative (d : @& Metal.Device) : IO Bool
@[extern "lrhi_mtl_ray_create"] private opaque create (d : @& Metal.Device) (triangles translations : @& ByteArray)
  (code : @& String) : IO UInt64
@[extern "lrhi_mtl_ray_update"] private opaque update (scene : UInt64) (triangles : @& ByteArray) (compact : Bool) : IO Unit
@[extern "lrhi_mtl_ray_sizes"] private opaque sizesNative (scene : UInt64) : IO ByteArray
@[extern "lrhi_mtl_ray_query"] private opaque queryNative (scene : UInt64) (rays : @& ByteArray)
  (program : @& String) (records : @& ByteArray) (indirect : Bool) : IO ByteArray
@[extern "lrhi_mtl_ray_destroy"] private opaque destroy (scene : UInt64) : IO Unit

variable {σ : Type}

def supported (d : LRHI.Device σ Metal.Device) : IO Bool := do
  d.requireOperational
  supportedNative d.native

private def append (bytes : ByteArray) (v : Float32) : ByteArray :=
  let x := v.toBits
  (((bytes.push x.toUInt8).push (x >>> 8).toUInt8).push (x >>> 16).toUInt8).push (x >>> 24).toUInt8

private def vec (b : ByteArray) (v : Vec3) : IO ByteArray := do
  unless v.x.isFinite && v.y.isFinite && v.z.isFinite do throw (IO.userError "nonfinite ray data")
  return append (append (append b v.x) v.y) v.z

private def geometry (ts : Array Triangle) : IO ByteArray := do
  let mut b := ByteArray.empty
  for t in ts do b ← vec (← vec (← vec b t.a) t.b) t.c
  return b

private def word (b : ByteArray) (offset : Nat) (size := 4) : Nat :=
  (List.range size).foldl (init := 0) fun n j => n ||| (b[offset+j]!.toNat <<< (8*j))

private def get (s : Scene σ) : IO UInt64 := do
  let some n ← s.handle.get | throw (IO.userError "closed ray scene")
  return n

def withScene {α : Type} (d : LRHI.Device σ Metal.Device) (triangles : Array Triangle)
    (translations : Array Vec3) (act : Scene σ → IO α) : IO α := do
  d.requireOperational
  let data ← geometry triangles
  let offsets ← translations.foldlM vec ByteArray.empty
  let handle ← create d.native data offsets (include_str "Shaders/inline.metal")
  let s : Scene σ := ⟨← IO.mkRef (some handle)⟩
  try act s
  finally
    s.handle.set none
    destroy handle

def Scene.sizes (s : Scene σ) : IO Sizes := do
  let b ← sizesNative (← get s)
  return ⟨word b 0 8, word b 8 8, word b 16 8⟩

def Scene.refit (s : Scene σ) (triangles : Array Triangle) : IO Unit := do
  update (← get s) (← geometry triangles) false

def Scene.compact (s : Scene σ) : IO Unit := do update (← get s) .empty true

private def packRays (rays : Array Input) : IO ByteArray := do
  let mut b := ByteArray.empty
  for r in rays do
    unless r.near.isFinite && r.far.isFinite && r.near >= 0 && r.far > r.near &&
        (r.direction.x != 0 || r.direction.y != 0 || r.direction.z != 0) do
      throw (IO.userError "invalid ray interval or direction")
    b := append (← vec (append (← vec b r.origin) r.near) r.direction) r.far
  return b

def Scene.query (s : Scene σ) (rays : Array Input) : IO (Array (Option Hit)) := do
  let handle ← get s
  if rays.isEmpty then return #[]
  let result ← queryNative handle (← packRays rays) "" .empty false
  return (Array.range rays.size).map fun i =>
    let o := i * 16
    if word result o == 0 then none else
      some ⟨Float32.ofBits (word result (o+4)).toUInt32, word result (o+8), word result (o+12)⟩

inductive Group where
  | generate | miss | closestHit
  deriving Repr, DecidableEq

structure Record where
  group : Group
  offset : Nat
  data : UInt32 × UInt32 × UInt32

/-- Each packed record has a group identifier followed by 12 bytes of local data. -/
def shaderTable (records : Array Record) : Except String ByteArray := do
  let groups := #[Group.generate, .miss, .closestHit]
  unless records.size == groups.size do throw "expected three ray groups"
  let mut bytes := ByteArray.empty
  for r in records, g in groups, i in [:3] do
    unless r.group == g && r.offset == i * 16 do throw "invalid ray group or record offset"
    for x in [i.toUInt32, r.data.1, r.data.2.1, r.data.2.2] do
      for j in [:4] do bytes := bytes.push (x >>> (8*j).toUInt32).toUInt8
  return bytes

/-- Metal function bodies. Each receives a uint3 named localData and a uint id. -/
structure Pipeline where
  generate : String := "return input;"
  miss : String := "return localData.x;"
  closestHit : String := "return localData.x;"

private def Pipeline.code (p : Pipeline) : String :=
  (include_str "Shaders/inline.metal") ++
  "\nRayInput generateRay(uint id, RayInput input, uint3 localData) { " ++ p.generate ++ " }" ++
  "\nuint shadeMiss(uint id, uint3 localData) { " ++ p.miss ++ " }" ++
  "\nuint shadeHit(uint id, float distance, uint primitive, uint instanceID, uint3 localData) { " ++
  p.closestHit ++ " }\n" ++ (include_str "Shaders/rayDispatch.metal")

def Scene.dispatch (s : Scene σ) (pipeline : Pipeline) (records : Array Record)
    (rays : Array Input) (indirect := false) : IO ByteArray := do
  let handle ← get s
  let table ← IO.ofExcept (shaderTable records)
  if rays.isEmpty then return .empty
  queryNative handle (← packRays rays) pipeline.code table indirect

end LRHI.Metal.Ray
