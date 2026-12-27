module
public import LRHI.MetalRay
public section
open LRHI LRHI.Metal.Ray

def triangleAt (z : Float32) : Triangle := ⟨⟨-1,-1,z⟩, ⟨1,-1,z⟩, ⟨0,1,z⟩⟩
def testRay (x : Float32) : LRHI.Metal.Ray.Input := { origin := ⟨x,0,0⟩, direction := ⟨0,0,1⟩ }

def main : IO Unit := withDevice Metal.Device { validation := true } fun d => do
  unless ← supported d do throw (IO.userError "ray tracing unsupported")
  let closed ← withScene d #[triangleAt 2] #[⟨0,0,0⟩, ⟨4,0,0⟩] fun s => do
    let verify := fun (z : Float32) => do
      let hits ← s.query #[testRay 0, testRay 2, testRay 4]
      let #[some a, none, some b] := hits | throw (IO.userError s!"unexpected intersections {repr hits}")
      unless a.distance == z && b.distance == z && a.primitive == 0 && b.instanceId == 1 do
        throw (IO.userError s!"incorrect intersections {repr hits}")
    IO.println s!"initial {repr (← s.sizes)}"
    verify 2
    let changed ← try
      s.refit #[]
      pure true
    catch e => pure (!e.toString.contains "identical triangle count")
    if changed then throw (IO.userError "invalid refit was accepted")
    s.refit #[triangleAt 3]
    verify 3
    let before ← s.sizes
    s.compact
    let after ← s.sizes
    unless after.bottom > 0 && after.top > 0 && after.bottom <= before.bottom && after.top <= before.top do
      throw (IO.userError "invalid compacted sizes")
    IO.println s!"compacted {repr (← s.sizes)}"
    verify 3
    let records : Array Record := #[⟨.generate, 0, 0, 0, 0⟩, ⟨.miss, 16, 0xff00ff00, 0, 0⟩,
      ⟨.closestHit, 32, 0xff0000ff, 0, 0⟩]
    if (shaderTable (records.set! 1 ⟨.miss, 12, 0, 0, 0⟩)).isOk then throw (IO.userError "unaligned record")
    if (shaderTable (records.set! 2 ⟨.miss, 32, 0, 0, 0⟩)).isOk then throw (IO.userError "wrong group")
    let rays := (Array.range 65).map fun i => testRay (if i % 2 == 0 then 0 else 2)
    let direct ← s.dispatch {} records rays
    let indirect ← s.dispatch {} records rays true
    unless direct == indirect && direct.size == 260 do throw (IO.userError "indirect launch mismatch")
    for i in [:65] do
      let expected : ByteArray := if i % 2 == 0 then ⟨#[255,0,0,255]⟩ else ⟨#[0,255,0,255]⟩
      unless direct.extract (4*i) (4*i+4) == expected do throw (IO.userError "wrong pixel")
    IO.println "ok: ray shader table, 65 direct and indirect pixels"
    return s
  let rejected ← try
    discard <| closed.query #[testRay 0]
    pure false
  catch e => pure (e.toString.contains "closed ray scene")
  unless rejected do throw (IO.userError "scene escaped lifetime")
  IO.println "ok: build, instancing, hit, miss, refit, compaction, lifetime"
