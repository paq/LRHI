module
public import LRHI.MetalMesh
public section
open LRHI LRHI.Metal.Mesh

def main : IO Unit := withDevice Metal.Device { validation := true } fun d => do
  unless (validate false 1).toOption.isNone && (validate true 65536).toOption.isNone do throw (IO.userError "mesh limits")
  for task in [false,true] do
    let compiler := (← IO.getEnv "SLANGC").getD "slangc"
    IO.FS.withTempDir fun dir => do
      let source := dir / "mesh.slang"
      IO.FS.writeFile source (include_str "shaders/mesh.slang")
      let metal := (dir / "mesh.metal").toString
      let json := (dir / "mesh.json").toString
      let args := #[source.toString,"-target","metal","-entry","meshMain","-entry","pixelMain",
        "-o",metal,"-reflection-json",json] ++ if task then #["-entry","taskMain"] else #[]
      discard <| IO.Process.run {cmd := compiler, args}
      let src ← IO.FS.readFile metal
      let refl ← IO.FS.readFile json
      if (program src (refl.replace "\"mesh\"" "\"vertex\"") task).toOption.isSome then
        throw (IO.userError "wrong stage accepted")
      let p ← IO.ofExcept (program src refl task)
      let .error diagnostic := program src (refl.replace "\"threadGroupSize\"" "\"omitted\"") task
        | throw (IO.userError "missing thread group size accepted")
      unless diagnostic.contains "threadGroupSize" && diagnostic.contains "meshMain" do
        throw (IO.userError diagnostic)
      let a ← render d p 1 false
      let b ← render d p 1 true
      unless a == b && a[2112]! == 255 && a[0]! == 0 do throw (IO.userError "mesh coverage")
      IO.println s!"mesh direct and indirect match, task={task}"
