import Lake
open Lake DSL System

/-- The macOS SDK, which has the frameworks that Lean's own toolchain leaves out. -/
def macSdk : IO String := do
  if Platform.isOSX then
    return (← IO.Process.run { cmd := "xcrun", args := #["--sdk", "macosx", "--show-sdk-path"] }).trimAscii.toString
  else return ""

def appKit := (get_config? appKit).isSome

def nativeLinkArgs : Array String := run_io do
  if Platform.isOSX then
    let sdk ← macSdk
    return #[s!"-F{sdk}/System/Library/Frameworks", s!"-L{sdk}/usr/lib",
      "-lobjc"] ++ (if appKit then #["-framework", "AppKit", "-framework", "QuartzCore", "-framework", "Metal"] else #[])
  else return #[]

package lrhi where
  buildDir := ((get_config? lrhiBuildDir).map System.FilePath.mk).getD defaultBuildDir
  version := v!"0.1.0"
  moreLinkArgs := nativeLinkArgs

@[default_target]
lean_lib LRHI

input_file vulkanSource where
  path := "native" / "vulkan.c"
  text := true

input_file d3d12Source where
  path := "native" / "d3d12.cpp"
  text := true

input_file meshSource where
  path := "native" / "mesh.m"
  text := true

input_file sparseSource where
  path := "native" / "sparse.m"
  text := true

input_file raySource where
  path := "native" / "ray.m"
  text := true

input_file metalSource where
  path := "native" / "metal.m"
  text := true

input_file windowSource where
  path := "native" / "window.c"
  text := true

/-- For macOS: `window.c` as Objective-C, which AppKit needs. -/
input_file windowAppKitSource where
  path := "native" / "window.m"
  text := true

input_file stubsSource where
  path := "native" / "stubs.c"
  text := true

input_file shimHeader where
  path := "native" / "lrhi.h"
  text := true

/-- Compile one file of `native`, which includes the files of `headers`. -/
def buildShim (pkg : Package) (name : String) (source : Job FilePath) (headers : Job (Array FilePath))
    (compiler : String) (args : Array String) : SpawnM (Job FilePath) := do
  let includes := #["-I", (pkg.dir / "third_party" / "vulkan").toString,
    "-I", (pkg.dir / "third_party" / "directx").toString,
    "-I", (← getLeanIncludeDir).toString]
  let pic := if Platform.isWindows then #[] else #["-fPIC"]
  source.bindM fun source => headers.bindM fun _ =>
    buildO (pkg.buildDir / "native" / s!"{name}.o") (.pure source) includes
      (#["-O2", "-Wall", "-Wextra"] ++ pic ++ args) compiler

/-- On Windows the shims need a MinGW compiler, to match the ABI of Lean's own runtime. -/
def cc : String := if Platform.isWindows then "gcc" else "cc"
def cxx : String := if Platform.isWindows then "g++" else "c++"

def objcArgs : Array String := #["-fobjc-arc", "-mmacosx-version-min=26.0"]

extern_lib lrhi_native pkg := do
  let header := Job.collectArray #[← shimHeader.fetch]
  let mut objects := #[
    ← buildShim pkg "vulkan" (← vulkanSource.fetch) header cc #["-std=c11"],
    ← buildShim pkg "stubs" (← stubsSource.fetch) header cc #["-std=c11"]]
  if Platform.isWindows then
    objects := objects.push <| ← buildShim pkg "d3d12" (← d3d12Source.fetch) header cxx
      #["-std=c++17", "-fno-exceptions", "-fno-rtti", "-fno-threadsafe-statics"]
  if Platform.isOSX then
    objects := objects.push <| ← buildShim pkg "mesh" (← meshSource.fetch) header cc
      #["-fobjc-arc", "-mmacosx-version-min=26.0"]
    objects := objects.push <| ← buildShim pkg "sparse" (← sparseSource.fetch) header cc
      #["-fobjc-arc", "-mmacosx-version-min=26.0"]
    objects := objects.push <| ← buildShim pkg "ray" (← raySource.fetch) header cc
      #["-fobjc-arc", "-mmacosx-version-min=26.0"]
    let window := Job.collectArray #[← shimHeader.fetch, ← windowSource.fetch]
    objects := objects ++ #[
      ← buildShim pkg "metal" (← metalSource.fetch) header cc objcArgs,
      ← buildShim pkg "window" (← windowAppKitSource.fetch) window cc (objcArgs ++ #["-std=gnu11"] ++ (if appKit then #["-DLRHI_APPKIT"] else #[]))]
  else
    objects := objects.push <| ← buildShim pkg "window" (← windowSource.fetch) header cc #["-std=gnu11"]
  buildStaticLib (pkg.staticLibDir / nameToStaticLib "lrhi_native") objects

/-- `compute_shader`. Apart from `LRHI`, because it needs Lean's compiler. -/
@[default_target]
lean_lib «LRHI.Slang» where
  roots := #[`LRHI.Slang]

input_file predicateShader where
  path := "LRHI" / "Shaders" / "predicate.slang"
  text := true

lean_lib «LRHI.Predication» where
  roots := #[`LRHI.Predication]
  needs := #[predicateShader]

input_file mipShader where
  path := "LRHI" / "Shaders" / "downsample.slang"
  text := true

input_file upscaleShader where
  path := "LRHI" / "Shaders" / "upscale.slang"
  text := true

lean_lib «LRHI.Mipmaps» where
  roots := #[`LRHI.Mipmaps]
  needs := #[mipShader, upscaleShader]

input_dir rayShaders where
  path := "LRHI" / "Shaders"
  filter := .extension "metal"
  text := true

lean_lib «LRHI.MetalRay» where
  roots := #[`LRHI.MetalRay]
  needs := #[rayShaders]
