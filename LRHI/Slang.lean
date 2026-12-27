module

public meta import Lean
public import LRHI.Shader
public meta import LRHI.Shader
public meta import LRHI.MetalLayout

/-!
# Slang shaders

```
compute_shader scale from "shaders/scale.slang"
graphics_shader triangle from "shaders/triangle.slang" (triangleVertex, triangleFragment)
```

compile the entry points while Lean elaborates the file. The first defines
`scale.interface : ShaderInterface` and `scale : ComputeShader scale.interface`, and the second
does the same with `GraphicsInterface` and `GraphicsShader`. The path is relative to the Lean
file. The interface comes from the compiler's reflection data, so when
the shader's parameters change, the dispatches that no longer match stop compiling.

The CPU writes buffers once for all backends, so a shader whose data is laid out differently
on one of them is rejected. Vulkan is told to use Direct3D's rules, and Metal is compared with
them. The usual culprit is a `float3` in a constant buffer: pad it to a `float4`.

This needs `slangc` 2026.14.1 or later. It is looked up in the `SLANGC` environment variable, the
Vulkan SDK and `PATH`, in this order. DXIL also
needs the `dxcompiler` library. Without it, the shader has no Direct3D 12 code, and creating
its pipeline on Direct3D 12 fails with the compiler's message.

This module imports Lean's compiler, so `LRHI` leaves it out. In a file that starts with
`module`, write `meta import LRHI.Slang`: the compiler then stays out of the finished program,
which is otherwise more than 100 MB larger.
-/

public meta section

namespace LRHI.Slang

open Lean Elab Command

private def hex (b : ByteArray) : String :=
  let digit (x : UInt8) : Char :=
    Char.ofNat (if x < 10 then '0'.toNat + x.toNat else 'a'.toNat + x.toNat - 10)
  b.foldl (init := "") fun s x => (s.push (digit (x / 16))).push (digit (x % 16))

private def compiler : IO String := do
  if let some path ← IO.getEnv "SLANGC" then return path
  if let some sdk ← IO.getEnv "VULKAN_SDK" then
    for dir in ["bin", "Bin"] do
      let path := System.FilePath.mk sdk / dir / (if System.Platform.isWindows then "slangc.exe" else "slangc")
      if ← path.pathExists then return path.toString
  return "slangc"

/-- Compile for one target. Returns the output and the reflection data. -/
private def compile (source : System.FilePath) (stage entry target : String) (options : Array String) :
    IO (Except String (ByteArray × Json)) :=
  IO.FS.withTempDir fun dir => do
    let output := dir / "output"
    let reflection := dir / "reflection.json"
    let slangc ← compiler
    let result ← try
        IO.Process.output {
          cmd := slangc
          args := #[source.toString, "-target", target, "-entry", entry, "-stage", stage,
            -- The directives would put this machine's paths into the program.
            "-line-directive-mode", "none", "-matrix-layout-column-major",
            "-o", output.toString, "-reflection-json", reflection.toString] ++ options }
      catch e =>
        throw (IO.userError s!"cannot run `{slangc}`: {e}. Install Slang, or set SLANGC to its path.")
    if result.exitCode != 0 then return .error result.stderr
    let json ← IO.ofExcept (Json.parse (← IO.FS.readFile reflection))
    return .ok (← IO.FS.readBinFile output, json)

/-- The first release whose reflection data has the size of every type. -/
private def oldestSlang : String := "2026.14.1"

private def uniformSize (type : Json) : Except String Nat := do
  let .ok sizes := type.getObjVal? "sizes"
    | throw s!"this `slangc` is too old: its reflection data has no sizes. LRHI needs Slang \
        {oldestSlang} or later. Install it, and set SLANGC to the path of its `slangc`"
  for size in ← sizes.getArr? do
    if (size.getObjValAs? String "kind").toOption == some "uniform" then
      return ← size.getObjValAs? Nat "value"
  throw "the reflection data has no size"

/-- The parameters of the program or of an entry point. -/
private def parameters (json : Json) : Except String (Array Json) := do
  (← json.getObjVal? "parameters").getArr?


/-- Explicitly named streams are pulled using SV_VertexID or SV_InstanceID. -/
private def vertexLayouts (json : Json) : Except String (List VertexLayout) := do
  let mut layouts := #[]
  for p in ← parameters json do
    let name ← p.getObjValAs? String "name"
    unless name.startsWith "vertex_" || name.startsWith "instance_" do continue
    let ty ← p.getObjVal? "type"
    unless (← ty.getObjValAs? String "baseShape") == "structuredBuffer" do
      throw s!"expected StructuredBuffer for {name}"
    let element ← ty.getObjVal? "resultType"
    let mut attrs := #[]
    for field in ← (← element.getObjVal? "fields").getArr? do
      let t ← field.getObjVal? "type"
      let vector := (← t.getObjValAs? String "kind") == "vector"
      let scalar ← if vector then t.getObjVal? "elementType" else pure t
      let fmt ← scalar.getObjValAs? String "scalarType"
      unless ["float32", "int32", "uint32"].contains fmt do throw s!"unsupported vertex format {fmt}"
      let count ← if vector then t.getObjValAs? Nat "elementCount" else pure 1
      let offset ← (← field.getObjVal? "binding").getObjValAs? Nat "offset"
      attrs := attrs.push (VertexAttribute.mk (← field.getObjValAs? String "name") fmt count offset)
    layouts := layouts.push (VertexLayout.mk name (name.startsWith "instance_") (← uniformSize element) attrs.toList)
  return layouts.toList

private def quoteLayout (v : VertexLayout) : CommandElabM Term := do
  let fields ← v.attributes.toArray.mapM fun a =>
    `(VertexAttribute.mk $(quote a.name) $(quote a.scalar) $(quote a.components) $(quote a.offset))
  `(VertexLayout.mk $(quote v.name) $(quote v.perInstance) $(quote v.stride) [$fields,*])

/-- Explicit HLSL registers can yield both a register and a descriptor-table record. -/
private def register (p : Json) : Except String Json := do
  if let .ok point := p.getObjVal? "binding" then return point
  let entries ← (← p.getObjVal? "bindings").getArr?
  let some point := entries.find? (fun x => (x.getObjValAs? String "kind").toOption != some "descriptorTableSlot")
    | throw "missing native register"
  return point

private def binding (stage : BindingStage) (p : Json) : Except String Binding := do
  let name ← p.getObjValAs? String "name"
  let type ← p.getObjVal? "type"
  let kind ← type.getObjValAs? String "kind"
  let writes := (type.getObjValAs? String "access").toOption == some "readWrite"
  let storage : BindingKind := if writes then .writeStorage else .readStorage
  match kind, (type.getObjValAs? String "baseShape").toOption with
  | "constantBuffer", _ =>
    let push := (← register p).getObjValAs? String "kind"
    let size ← uniformSize (← type.getObjVal? "elementType")
    if push.toOption == some "pushConstantBuffer" then
      unless size > 0 && size ≤ 128 && size % 4 == 0 do
        throw s!"push constants `{name}` need 1 to 32 whole words"
      return ⟨name, .pushConstants, size, stage, 0⟩
    return ⟨name, .uniform, size, stage, 0⟩
  | "samplerState", _ => return ⟨name, .sampler, 1, stage, 0⟩
  | "resource", some "texture2D" | "resource", some "texture3D" | "resource", some "textureCube" =>
    let shape ← type.getObjValAs? String "baseShape"
    let array := (type.getObjValAs? Bool "array").toOption.getD false
    let result ← type.getObjVal? "resultType"
    if !writes && (result.getObjValAs? String "kind").toOption == some "vector" &&
        (result.getObjValAs? Nat "elementCount").toOption == some 4 &&
        ((result.getObjVal? "elementType").bind (·.getObjValAs? String "scalarType")).toOption == some "float32" &&
        !(shape != "texture2D" && array) then
      let k := if shape == "textureCube" then BindingKind.sampledCube else if shape == "texture3D" then
        .sampledVolume else if array then .sampledArray else .sampledColor
      return ⟨name, k, 1, stage, 0⟩
    unless shape == "texture2D" do throw "expected float4 volume or cube"
    unless (result.getObjValAs? String "scalarType").toOption == some "float32" &&
        (result.getObjValAs? String "kind").toOption == some "scalar" &&
        !(type.getObjValAs? Bool "array").toOption.getD false do
      throw s!"texture `{name}` requires a scalar float Texture2D"
    if writes && (p.getObjValAs? String "format").toOption != some "r32f" then
      throw s!"storage texture `{name}` needs an explicit r32f image format"
    return ⟨name, if writes then .storageImage else .sampledImage, 1, stage, 0⟩
  | "resource", some "structuredBuffer" =>
    return ⟨name, storage, ← uniformSize (← type.getObjVal? "resultType"), stage, 0⟩
  | "resource", some "byteAddressBuffer" => return ⟨name, storage, 4, stage, 0⟩
  | _, shape =>
    throw s!"parameter `{name}` is a {shape.getD kind}. LRHI supports scalar float Texture2D resources, constant buffers, \
      structured buffers and byte address buffers so far"

private def expandBinding (stage : BindingStage) (p : Json) : Except String (List Binding) := do
  let type ← p.getObjVal? "type"
  if (← type.getObjValAs? String "kind") != "array" then return [← binding stage p]
  let count ← type.getObjValAs? Nat "elementCount"
  unless 0 < count && count ≤ maxBindings do throw "invalid resource array length"
  let elem ← type.getObjVal? "elementType"
  let b ← binding stage (p.setObjVal! "type" elem)
  unless b.kind.isImage do throw "only fixed Texture2D arrays are supported"
  return (List.range count).map fun i => { b with arrayIndex := i }

/-- Keep a coordinate for every argument, including every element of a fixed array. -/
private def coordinates (json : Json) (bindings : List Binding) : Except String (List (Nat × Nat)) := do
  let ps ← parameters json
  bindings.mapM fun b => do
    let some p := ps.find? fun p => (p.getObjValAs? String "name").toOption == some b.name
      | throw s!"parameter `{b.name}` is missing for one target"
    let point ← register p
    let space := (point.getObjValAs? Nat "space").toOption.getD 0
    let index ← point.getObjValAs? Nat "index"
    unless space < 2 ^ 32 && index < 2 ^ 32 do throw s!"register for `{b.name}` exceeds 32 bits"
    return (space, index)

/-- What the CPU has to know of a type to write it: the byte offsets, the array strides and the
sizes of the scalars. Trailing padding is left out, since it holds no data. -/
private partial def layout (path : String) (type : Json) : Except String (List (String × Nat)) := do
  match ← type.getObjValAs? String "kind" with
  | "struct" =>
    let fields ← (← type.getObjVal? "fields").getArr?
    fields.toList.flatMapM fun field => do
      let path := s!"{path}.{← field.getObjValAs? String "name"}"
      let offset ← (← field.getObjVal? "binding").getObjValAs? Nat "offset"
      return (s!"offset of `{path}`", offset) :: (← layout path (← field.getObjVal? "type"))
  | "array" =>
    let rest ← layout s!"{path}[]" (← type.getObjVal? "elementType")
    return (s!"stride of `{path}`", ← type.getObjValAs? Nat "uniformStride") :: rest
  | "matrix" =>
    -- The last row or column may or may not count as padded to 16 bytes.
    return [(s!"size of the matrix `{path}`", ((← uniformSize type) + 15) / 16 * 16)]
  | "vector" => layout path (← type.getObjVal? "elementType")
  | "scalar" =>
    -- Slang gives an element of a vector no size, but only `bool` depends on the target.
    return [(s!"size of `{path}`", (uniformSize type).toOption.getD 0)]
  | kind => throw s!"`{path}` has the type {kind}, which cannot be in a buffer"

private def layouts (json : Json) : Except String (List (String × Nat)) := do
  (← parameters json).toList.flatMapM fun p => do
    let name ← p.getObjValAs? String "name"
    let type ← p.getObjVal? "type"
    if (type.getObjValAs? String "kind").toOption == some "array" then return []
    if (type.getObjValAs? String "baseShape").toOption.any (·.startsWith "texture") then return []
    match type.getObjVal? "elementType", type.getObjVal? "resultType" with
    | .ok element, _ => layout name element
    | _, .ok element =>
      return (s!"stride of `{name}`", ← uniformSize element) :: (← layout name element)
    | _, _ => return []

/-- Fail if the CPU would have to write the data differently for the two targets. -/
private def sameLayout (reference other : Json) (target : String) : Except String Unit := do
  let expected ← layouts reference
  let actual ← layouts other
  unless expected.length == actual.length do throw s!"different buffer fields on Vulkan and {target}"
  for (what, a) in expected, (field, b) in actual do
    unless what == field do throw s!"layout mismatch on {target}: expected {what}, found {field}"
    if a != b then
      throw s!"the {what} is {a} bytes on Vulkan, but {b} bytes on {target}. \
        Pad the data so that every backend agrees"

/-- The reflection data of one entry point. Its parameters must all have semantics. -/
private def entryPoint (json : Json) (entry : String) : Except String Json := do
  let entries ← (← json.getObjVal? "entryPoints").getArr?
  let some e := entries.find? fun e => (e.getObjValAs? String "name").toOption == some entry
    | throw s!"there is no entry point `{entry}`"
  -- An entry point without parameters leaves the field out.
  for p in (parameters e).toOption.getD #[] do
    let type ← p.getObjVal? "type"
    let isStruct := (type.getObjValAs? String "kind").toOption == some "struct"
    -- Slang omits the stage on structs consisting entirely of system values.
    let fields := (type.getObjValAs? (Array Json) "fields").toOption.getD #[]
    let systemValues := !fields.isEmpty && fields.all fun field =>
      (field.getObjValAs? String "semanticName").toOption.any (·.startsWith "SV_")
    if (p.getObjVal? "semanticName").toOption.isNone && !(isStruct && ((p.getObjVal? "stage").isOk || systemValues)) then
      throw "an entry point parameter without a semantic. Use a constant buffer instead"
  return e

private def threads (json : Json) (entry : String) : Except String (Nat × Nat × Nat) := do
  match ← (← (← entryPoint json entry).getObjVal? "threadGroupSize").getArr? with
  | #[x, y, z] => return (← x.getNat?, ← y.getNat?, ← z.getNat?)
  | _ => throw "the reflection data has no thread group size"

/-- The values with a location in a parameter or a result. System values have none, except for
the colors that a fragment shader writes. -/
private partial def varyings (json : Json) (base : Nat := 0) : Except String (List VertexInput) := do
  let type ← json.getObjVal? "type"
  let index := ((json.getObjVal? "binding").bind (·.getObjValAs? Nat "index")).toOption
  match type.getObjVal? "fields" with
  | .ok fields =>
    (← fields.getArr?).toList.flatMapM (varyings · (base + index.getD 0))
  | .error _ =>
    let some index := index | return []
    let semantic ← json.getObjValAs? String "semanticName"
    let number := (json.getObjValAs? Nat "semanticIndex").toOption.getD 0
    let scalar ← match type.getObjVal? "elementType" with
      | .ok element => element.getObjValAs? String "scalarType"
      | .error _ => type.getObjValAs? String "scalarType"
    let count := (type.getObjValAs? Nat "elementCount").toOption.getD 1
    return [⟨base + index, semantic, number, scalar, count⟩]

private def vertexInputs (entry : Json) : Except String (List VertexInput) := do
  ((parameters entry).toOption.getD #[]).toList.flatMapM (varyings ·)

private def quoteInput (v : VertexInput) : CommandElabM Term :=
  `(VertexInput.mk $(quote v.location) $(quote v.semantic) $(quote v.semanticIndex)
    $(quote v.scalar) $(quote v.components))

/-- Fail unless the vertex shader writes everything that the fragment shader reads. -/
private def checkLink (vertex fragment : Json) : Except String Unit := do
  let written ← varyings (← vertex.getObjVal? "result")
  for p in (parameters fragment).toOption.getD #[] do
    for input in ← varyings p do
      unless written.contains input do
        throw s!"the fragment shader reads `{input.semantic}{input.semanticIndex}` ({input.scalar}x{input.components}, location \
          {input.location}), which the vertex shader does not write in that place and type. Use \
          one struct for both"

/-- The number of colors that a fragment shader writes. -/
private def colors (fragment : Json) : Except String Nat := do
  -- Slang omits the result of a void fragment entry point.
  let .ok result := fragment.getObjVal? "result" | return 0
  let written ← varyings result
  for output in written, i in [0:written.length] do
    unless output.semantic == "SV_TARGET" && output.semanticIndex == i && output.location == i &&
        output.scalar == "float32" && output.components == 4 do
      throw s!"the fragment shader writes `{output.semantic}{output.semanticIndex}` ({output.scalar}x{output.components}). It must write \
        `float4` values to SV_Target0, SV_Target1 and so on, in this order"
  return written.length

private def quoteBinding (b : Binding) : CommandElabM Term := do
  let kind ← match b.kind with
    | .pushConstants => `(BindingKind.pushConstants)
    | .storageImage => `(BindingKind.storageImage)
    | .comparisonSampler => `(BindingKind.comparisonSampler)
    | .sampledDepth => `(BindingKind.sampledDepth)
    | .sampler => `(BindingKind.sampler)
    | .sampledArray => `(BindingKind.sampledArray)
    | .sampledCube => `(BindingKind.sampledCube)
    | .sampledVolume => `(BindingKind.sampledVolume)
    | .sampledColor => `(BindingKind.sampledColor)
    | .sampledImage => `(BindingKind.sampledImage)
    | .uniform => `(BindingKind.uniform)
    | .readStorage => `(BindingKind.readStorage)
    | .writeStorage => `(BindingKind.writeStorage)
  let stage ← match b.stage with
    | .compute => `(BindingStage.compute)
    | .graphics => `(BindingStage.graphics)
  `(Binding.mk $(quote b.name) $kind $(quote b.minSize) $stage $(quote b.arrayIndex))

private def orThrowAt {α : Type} (ref : Syntax) : Except String α → CommandElabM α
  | .ok a => pure a
  | .error e => throwErrorAt ref "{e}"

/-- One entry point, compiled for every backend. -/
private structure Compiled where
  spirv : ByteArray × Json
  dxil : Except String (ByteArray × Json)
  metal : Except String (ByteArray × Json)

/-- The opcode and the operands of each instruction in a SPIR-V module. The specification describes the
format in the section "Physical Layout of a SPIR-V Module and Instruction". -/
private def instructions (spirv : ByteArray) : Except String (Array (Nat × Array Nat)) := do
  let word (i : Nat) : Nat := (List.range 4).foldl (fun w k => w + (spirv.get! (4 * i + k)).toNat <<< (8 * k)) 0
  let count := spirv.size / 4
  if spirv.size % 4 != 0 || count < 5 || word 0 != 0x07230203 then throw "the output of `slangc` is not SPIR-V"
  let mut out := #[]
  let mut at' := 5
  while at' < count do
    let length := word at' >>> 16
    if length == 0 || count < at' + length then throw "the SPIR-V code ends inside an instruction"
    out := out.push (word at' &&& 0xffff, (Array.range (length - 1)).map (word <| at' + 1 + ·))
    at' := at' + length
  return out

/-- The SPIR-V capabilities that `lrhi_vk_open` enables or that every device has: Matrix, Shader, ImageQuery,
DerivativeControl, DrawParameters and DemoteToHelperInvocation. -/
private def capabilities : List Nat := [0, 1, 50, 51, 4427, 5379]

/-- Some that a shader is likely to ask for, and why. -/
private def capabilityName : Nat → String
  | 2 => "Geometry, for `SV_PrimitiveID`"
  | 9 => "Float16, for `half`. Use `float`"
  | 10 => "Float64, for `double`. Use `float`"
  | 11 => "Int64, for 64-bit integers. Use `uint2`"
  | 22 => "Int16, for 16-bit integers. Use `int` or `uint`"
  | 25 => "ImageGatherExtended, for an offset in `Gather` that is not a constant"
  | 32 => "ClipDistance, for `SV_ClipDistance`"
  | 33 => "CullDistance, for `SV_CullDistance`"
  | 35 => "SampleRateShading, for `SV_SampleIndex` or the interpolation mode `sample`"
  | 39 => "Int8, for 8-bit integers. Use `int` or `uint`"
  | 4433 | 4434 => "16-bit data in buffers. Use `float`, `int` or `uint`"
  | 4448 | 4449 => "8-bit data in buffers. Use `int` or `uint`"
  | n => if 61 ≤ n && n ≤ 68 then s!"number {n}, for operations on waves" else s!"number {n}"

/-- Fail if the shader needs more than every device has. -/
private def checkCapabilities (spirv : ByteArray) : Except String Unit := do
  for (opcode, operands) in ← instructions spirv do
    -- OpCapability
    if let (17, #[capability]) := (opcode, operands) then
      unless capabilities.contains capability do
        throw s!"the shader needs a capability that LRHI does not ask of a GPU: {capabilityName capability}"

private def reserved : List String :=
  ["main", "vertex", "fragment", "kernel", "device", "constant", "constexpr", "thread", "threadgroup",
    "threadgroup_imageblock", "ray_data", "object_data", "visible", "metal", "alignas", "alignof", "and", "asm", "auto",
    "catch", "char", "compl", "decltype", "delete", "explicit", "friend", "goto", "long", "mutable", "new", "noexcept",
    "not", "nullptr", "operator", "or", "protected", "register", "short", "signed", "template", "thread_local", "try",
    "typeid", "typename", "union", "unsigned", "virtual", "volatile", "wchar_t", "xor"]

private def compileAll (path : TSyntax `str) (stage : String) (entry : TSyntax `ident) (flags : Array String) :
    CommandElabM Compiled := do
  let name := entry.getId.toString
  if reserved.contains name then
    throwErrorAt entry "Metal reserves the name `{name}`. Give the entry point another name."
  let some dir := (System.FilePath.mk (← getFileName)).parent
    | throwError "cannot find the directory of this file"
  let source := dir / path.getString
  unless ← source.pathExists do throwErrorAt path "there is no file `{source}`"
  let spirv ← orThrowAt path (← compile source stage name "spirv"
    (flags ++ #["-profile", "spirv_1_6", "-fvk-use-entrypoint-name", "-fvk-use-dx-layout"]))
  orThrowAt path (checkCapabilities spirv.1)
  -- Only shaders opting in to absolute draw IDs need the extended D3D draw parameters.
  let usesDrawIDs := stage == "vertex" && ((entryPoint spirv.2 name).bind parameters).toOption.any fun ps =>
    ps.any fun p => ((p.getObjVal? "type").bind (·.getObjValAs? String "name")).toOption == some "LRHIDrawID"
  let profile := if usesDrawIDs then "sm_6_8" else "sm_6_0"
  let dxil ← compile source stage name "dxil" (flags ++ #["-profile", profile, "-DLRHI_DXIL=1"])
  if System.Platform.isWindows then
    if let .error e := dxil then logWarningAt path m!"no Direct3D 12 code: {e}"
  return { spirv, dxil, metal := ← compile source stage name "metal" flags }

/-- The bindings of the program. They are the same for all of its entry points. -/
private structure Sampling where
  /-- The samplers in use. -/
  used : List String := []
  /-- Those that compare. -/
  comparing : List String := []
  /-- The textures that are read through a sampler that compares. -/
  compared : List String := []

/-- Follow each texture and each sampler from the instruction that reads through them back to the
parameter. Slang loads them from there directly. -/
private def sampling (spirv : ByteArray) (json : Json) : Except String Sampling := do
  let mut names : Std.HashMap (Nat × Nat) String := {}
  for p in ← parameters json do
    if let .ok point := register p then
      let space := (point.getObjValAs? Nat "space").toOption.getD 0
      let .ok index := point.getObjValAs? Nat "index" | continue
      names := names.insert (space, index) (← p.getObjValAs? String "name")
  let mut variables : Std.HashMap Nat String := {}
  let mut loaded : Std.HashMap Nat String := {}
  let mut pairs : Std.HashMap Nat (String × String) := {}
  let mut result : Sampling := {}
  let ops ← instructions spirv
  let mut spaces : Std.HashMap Nat Nat := {}
  for (opcode, operands) in ops do
    if let (71, #[target, 34, space]) := (opcode, operands) then spaces := spaces.insert target space
  for (opcode, operands) in ops do
    match opcode, operands.toList with
    -- OpDecorate with Binding
    | 71, [target, 33, index] =>
      if let some name := names[(spaces.getD target 0, index)]? then variables := variables.insert target name
    -- OpLoad
    | 61, _ :: id :: pointer :: _ =>
      if let some name := variables[pointer]? then loaded := loaded.insert id name
    -- OpSampledImage
    | 86, [_, id, image, sampler] =>
      let (some image, some sampler) := (loaded[image]?, loaded[sampler]?)
        | continue
      pairs := pairs.insert id (image, sampler)
      result := { result with used := sampler :: result.used }
    | _, _ :: _ :: pair :: _ =>
      -- OpImageSampleDrefImplicitLod, OpImageSampleDrefExplicitLod, the same two with Proj, and
      -- OpImageDrefGather
      if [89, 90, 93, 94, 97].contains opcode then
        if let some (image, sampler) := pairs[pair]? then
          result := { result with
            comparing := sampler :: result.comparing, compared := image :: result.compared }
        else throw "comparison sampling requires direct texture and sampler parameters"
    | _, _ => continue
  return result

private def Compiled.bindings (c : Compiled) (stage : BindingStage) (fragment : Option Compiled := none) : Except String (List Binding) := do
  let bindings ← (← parameters c.spirv.2).toList.flatMapM (expandBinding stage)
  let usage ← sampling c.spirv.1 c.spirv.2
  let other ← match fragment with
    | none => pure ({} : Sampling)
    | some f => sampling f.spirv.1 f.spirv.2
  let bindings := bindings.map fun b =>
    if usage.comparing.contains b.name || other.comparing.contains b.name then { b with kind := .comparisonSampler }
    else if usage.compared.contains b.name || other.compared.contains b.name then { b with kind := .sampledDepth }
    else b
  if (bindings.filter (·.kind == .pushConstants)).length > 1 then
    throw "only one push constant block is supported"
  if let .ok (_, dx) := c.dxil then sameLayout c.spirv.2 dx "Direct3D 12"
  let .ok (_, json) := c.metal | return bindings
  sameLayout c.spirv.2 json "Metal"
  -- A constant buffer must cover the padding at its end, too.
  let metalBindings ← (← parameters json).toList.flatMapM (expandBinding stage)
  bindings.mapM fun b => do
    let some m := metalBindings.find? (fun m => m.name == b.name && m.arrayIndex == b.arrayIndex)
      | throw s!"missing Metal binding for `{b.name}`"
    return { b with minSize := max b.minSize m.minSize }

private def quoteCode (code : ByteArray) : CommandElabM Term := `(unhex $(quote (hex code)))

private def descriptorTerms (path : Syntax) (compiled : Compiled) (bindings : List Binding) :
    CommandElabM Term := do
  let coords ← orThrowAt path (coordinates compiled.spirv.2 bindings)
  let dx ← match compiled.dxil with
    | .ok (_, json) => orThrowAt path (coordinates json bindings)
    | .error _ => pure coords
  let mut terms := #[]
  let mut used : List ((Nat × Nat) × String) := []
  for b in bindings, point in coords, reg in dx do
    if b.kind != .pushConstants && b.arrayIndex == 0 then
      if let some name := used.lookup point then
        throwErrorAt path "descriptor set {point.1} binding {point.2} collides: `{name}` and `{b.name}`"
      used := (point, b.name) :: used
    terms := terms.push (← `(DescriptorLocation.mk $(quote point.1) $(quote point.2) $(quote reg.1)))
  `([$terms,*])

private def targetLayout (metal : Bool) (bindings : List Binding) (code : ByteArray) (json : Json) :
    Except String (ByteArray × List Nat) := do
  let coords ← coordinates json bindings
  if metal then
    return ← metalLayout bindings (coords.map fun (s, i) => ⟨s.toUInt32, i.toUInt32, 0⟩) code
  return (code, coords.map (·.2))

private def quoteSlots (list : List Nat) : CommandElabM Term := do
  let slots : Array Term := list.toArray.map quote
  `([$slots,*])

private def specialize (ids : Array (TSyntax `num)) (types : Array (TSyntax `ident))
    (bits : Array (TSyntax `num)) : CommandElabM (Array String × Term) := do
  if ids.size > 64 then throwError "too many specialization constants"
  let mut flags := #[]
  let mut keys := #[]
  let mut seen : List Nat := []
  for id in ids, ty in types, value in bits do
    let n := id.getNat
    let v := value.getNat
    if seen.contains n then throwErrorAt id "duplicate specialization ID"
    seen := n :: seen
    if n >= 2^32 || v >= 2^32 then throwErrorAt id "expected a 32-bit ID and bit pattern"
    let (expr, fmt) ← match ty.getId.toString with
      | "uint32" => pure (s!"{v}u", ← `(ConstantFormat.uint32))
      | "int32" => pure (s!"asint({v}u)", ← `(ConstantFormat.int32))
      | "float32" => pure (s!"asfloat({v}u)", ← `(ConstantFormat.float32))
      | "boolean" =>
        if v > 1 then throwErrorAt value "boolean must be 0 or 1"
        pure (if v == 1 then "true" else "false", ← `(ConstantFormat.boolean))
      | _ => throwErrorAt ty "expected uint32, int32, float32 or boolean"
    flags := flags.push s!"-DLRHI_SPEC_{n}={expr}"
    keys := keys.push (← `(SpecializationConstant.mk $id $fmt $value))
  return (flags, ← `([$keys,*]))

/-- Compile a Slang compute shader and define it. The entry point has the same name. -/
syntax (name := computeShader) (docComment)? "compute_shader " ident " from " str (" (" ident ")")?
  (" with_constants " "[" (num ":" ident ":=" num),+ "]")? : command

@[command_elab computeShader]
def elabComputeShader : CommandElab
  | `($[$doc]? compute_shader $name from $path $[($entry)]? $[with_constants [$[$ids:num : $tys:ident := $bits:num],*]]?) => do
    let entry := entry.getD name
    let (flags, constants) ← specialize (ids.getD #[]) (tys.getD #[]) (bits.getD #[])
    let compiled ← compileAll path "compute" entry flags
    let (x, y, z) ← orThrowAt path (threads compiled.spirv.2 entry.getId.toString)
    let bindings ← orThrowAt path (compiled.bindings .compute)
    unless decide (ShaderInterface.mk bindings (x, y, z)).Valid do
      throwErrorAt path "The interface exceeds what every backend supports: at most \
        {maxBindings} buffers, 64 KiB of data in a constant buffer, and a thread group of at \
        most 256 x 256 x 64 with at most 256 threads."
    let descriptors ← descriptorTerms path compiled bindings
    let embed (isMetal : Bool) : Except String (ByteArray × Json) → CommandElabM Term
      | .ok (code, json) => do
        let (code, slots) ← orThrowAt path (targetLayout isMetal bindings code json)
        `(Except.ok (TargetCode.mk $(← quoteCode code) $(← quoteSlots slots)))
      | .error e => `(Except.error $(quote e))
    let spirv ← embed false (.ok compiled.spirv)
    let dxil ← embed false compiled.dxil
    let metal ← embed true compiled.metal
    let quoted ← bindings.toArray.mapM quoteBinding
    let interfaceName := mkIdentFrom name (name.getId ++ `interface)
    elabCommand (← `(
      /-- The interface of the shader, from Slang's reflection data. -/
      abbrev $interfaceName : ShaderInterface :=
        ⟨[$quoted,*], $(quote x), $(quote y), $(quote z)⟩))
    elabCommand (← `(
      $[$doc]? def $name : ComputeShader $interfaceName where
        entry := $(quote entry.getId.toString)
        constants := $constants
        descriptors := $descriptors
        valid := by decide
        code
          | .spirv => $spirv
          | .dxil => $dxil
          | .metal => $metal))
  | _ => throwUnsupportedSyntax

/-- Compile a Slang vertex shader and fragment shader, in this order, and define the pair. -/
syntax (name := graphicsShader)
  (docComment)? "graphics_shader " ident " from " str " (" ident ", " ident ")"
  (" with_constants " "[" (num ":" ident ":=" num),+ "]")? : command

@[command_elab graphicsShader]
def elabGraphicsShader : CommandElab
  | `($[$doc]? graphics_shader $name from $path ($vertexName, $fragmentName)
      $[with_constants [$[$ids:num : $tys:ident := $bits:num],*]]?) => do
    let (flags, constants) ← specialize (ids.getD #[]) (tys.getD #[]) (bits.getD #[])
    let vertex ← compileAll path "vertex" vertexName flags
    let fragment ← compileAll path "fragment" fragmentName flags
    let fragmentEntry ← orThrowAt path (entryPoint fragment.spirv.2 fragmentName.getId.toString)
    let vertexEntry ← orThrowAt path (entryPoint vertex.spirv.2 vertexName.getId.toString)
    orThrowAt path <| checkLink vertexEntry fragmentEntry
    let inputs ← orThrowAt path (vertexInputs vertexEntry)
    let inputTerms ← inputs.toArray.mapM quoteInput
    let colors ← orThrowAt path (colors fragmentEntry)
    let bindings ← orThrowAt path (vertex.bindings .graphics (some fragment))
    if let some b := bindings.find? (·.kind.writable) then
      throwErrorAt path "`{b.name}` is writable. LRHI lets only compute shaders write resources so far."
    let layouts ← orThrowAt path (vertexLayouts vertex.spirv.2)
    if let .ok (_, json) := vertex.metal then
      unless layouts == (← orThrowAt path (vertexLayouts json)) do
        throwErrorAt path "incompatible Metal vertex layout"
    let streams ← layouts.toArray.mapM quoteLayout
    unless decide (GraphicsInterface.mk bindings colors layouts).Valid do
      throwErrorAt path "The interface exceeds what every backend supports: at most \
        {maxBindings} buffers, 64 KiB of data in a constant buffer, and \
        {maxColorTargets} color outputs."
    let descriptors ← descriptorTerms path vertex bindings
    let embed (isMetal : Bool) : Except String (ByteArray × Json) → Except String (ByteArray × Json) → CommandElabM Term
      | .ok (vs, vj), .ok (fs, fj) => do
        let (vs, vsSlots) ← orThrowAt path (targetLayout isMetal bindings vs vj)
        let (fs, fsSlots) ← orThrowAt path (targetLayout isMetal bindings fs fj)
        unless vsSlots == fsSlots && (← orThrowAt path (coordinates vj bindings)) ==
            (← orThrowAt path (coordinates fj bindings)) do
          throwErrorAt path "vertex and fragment descriptor assignments disagree"
        `(Except.ok (GraphicsCode.mk $(← quoteCode vs) $(← quoteCode fs) $(← quoteSlots vsSlots)))
      | .error e, _ | _, .error e => `(Except.error $(quote e))
    let spirv ← embed false (.ok vertex.spirv) (.ok fragment.spirv)
    let dxil ← embed false vertex.dxil fragment.dxil
    let metal ← embed true vertex.metal fragment.metal
    let quoted ← bindings.toArray.mapM quoteBinding
    let interfaceName := mkIdentFrom name (name.getId ++ `interface)
    elabCommand (← `(
      /-- The interface of the shaders, from Slang's reflection data. -/
      abbrev $interfaceName : GraphicsInterface := ⟨[$quoted,*], $(quote colors), [$streams,*]⟩))
    elabCommand (← `(
      $[$doc]? def $name : GraphicsShader $interfaceName where
        constants := $constants
        descriptors := $descriptors
        inputs := [$inputTerms,*]
        vertexEntry := $(quote vertexName.getId.toString)
        fragmentEntry := $(quote fragmentName.getId.toString)
        valid := by decide
        code
          | .spirv => $spirv
          | .dxil => $dxil
          | .metal => $metal))
  | _ => throwUnsupportedSyntax

end LRHI.Slang
