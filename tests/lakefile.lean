import Lake
open Lake DSL System

/-- Lake options apply to the root package. Pass the native build options to LRHI too. -/
def lrhiOptions : Lean.NameMap String := Id.run do
  let mut opts : Lean.NameMap String := {}
  if let some value := get_config? appKit then opts := opts.insert `appKit value
  if let some dir := get_config? lrhiBuildDir then opts := opts.insert `lrhiBuildDir dir
  return opts

/-- Executables need their own SDK search paths and Objective-C runtime on macOS. -/
def nativeLinkArgs : Array String := run_io do
  unless Platform.isOSX do return #[]
  let sdk := (← IO.Process.run { cmd := "xcrun", args := #["--sdk", "macosx", "--show-sdk-path"] }).trimAscii.toString
  let args := #[s!"-F{sdk}/System/Library/Frameworks", s!"-L{sdk}/usr/lib", "-lobjc"]
  if (get_config? appKit).isSome then
    return args ++ #["-framework", "AppKit", "-framework", "QuartzCore", "-framework", "Metal"]
  return args

package lrhiTests where
  moreLinkArgs := nativeLinkArgs

require lrhi from ".." with lrhiOptions

/-- An edited shader rebuilds the programs that embed it. -/
input_file drawShaderSource where
  path := ".." / "LRHI" / "Shaders" / "draw.slang"
  text := true

input_file streamShaderSource where
  path := ".." / "LRHI" / "Shaders" / "stream.slang"
  text := true

input_file feedbackShader where
  path := ".." / "LRHI" / "Shaders" / "feedback.slang"
  text := true

input_file triangleShader where
  path := ".." / "examples" / "shaders" / "triangle.slang"
  text := true

input_dir testShaders where
  path := "shaders"
  filter := .extension "slang"
  text := true

/-- Compile-time tests: programs that must and must not type-check, the theorem inventory, and the
axiom audit. -/
@[default_target]
lean_lib LRHITest where
  roots := #[`LRHITest, `Coverage]
  needs := #[testShaders, triangleShader]

/-- For `smoke`: a backend whose calls fail on request. -/
lean_lib Faults

lean_exe queuecheck where
  root := `QueueCheck
  needs := #[testShaders]

/-- Copies data and runs shaders on a real device, and checks the results. -/
@[default_target, test_driver]
lean_exe smoke where
  root := `Smoke
  needs := #[testShaders, triangleShader, feedbackShader, streamShaderSource, drawShaderSource]

/-- Draws a triangle in a window until it is closed. -/
@[default_target]
lean_exe triangle where
  srcDir := ".." / "examples"
  root := `Triangle
  needs := #[triangleShader]

/-- Measures whether fewer barrier calls save GPU time. Not built by default. -/
lean_exe barrierbench where
  root := `Bench
  needs := #[testShaders]

/-- Measures what a submission costs on the CPU. Not built by default. -/
lean_exe planbench where
  root := `PlanBench
  needs := #[testShaders]

/-- Prints the keys and mouse events of a window. Not built by default. -/
lean_exe inputlog where
  root := `InputLog

/-- Generate static assertions for the native constants. -/
@[default_target]
lean_exe abicheck where
  root := `AbiCheck

input_file shimHeader where
  path := ".." / "native" / "lrhi.h"
  text := true

/-- Compile the host-side window fixtures against LRHI's native header. -/
def buildHost (pkg : Package) (name : String) (source : Job FilePath) (args : Array String) :
    FetchM (Job FilePath) := do
  let header ← shimHeader.fetch
  let includes := #["-I", (← getLeanIncludeDir).toString]
  let cc := if Platform.isWindows then "gcc" else "cc"
  source.bindM fun source => header.bindM fun _ =>
    buildO (pkg.buildDir / "native" / s!"{name}.o") (.pure source) includes
      (#["-O2", "-Wall", "-Wextra"] ++ args) cc

input_file borrowedMetalSource where
  path := "BorrowedMetal.m"
  text := true

target borrowedMetalHost pkg : FilePath := do
  buildHost pkg "borrowedMetalHost" (← borrowedMetalSource.fetch)
    #["-fPIC", "-fobjc-arc", "-mmacosx-version-min=26.0"]

/-- macOS only. Run with LEAN_MAIN_USE_THREAD=0 and MTL_DEBUG_LAYER=1. -/
lean_exe borrowedMetal where
  root := `BorrowedMetal
  needs := #[testShaders]
  moreLinkObjs := #[borrowedMetalHost]
  moreLinkArgs := #["-framework", "AppKit", "-framework", "QuartzCore"]

lean_exe raySmoke where
  root := `RaySmoke

lean_exe meshSmoke where
  root := `MeshSmoke
  needs := #[testShaders]

lean_exe sparseSmoke where
  root := `SparseSmoke

input_file borrowedWindowsSource where
  path := "BorrowedWindows.c"
  text := true

target borrowedWindowsHost pkg : FilePath := do
  buildHost pkg "borrowedWindowsHost" (← borrowedWindowsSource.fetch) #["-std=gnu11"]

lean_exe borrowedWindows where
  root := `BorrowedWindows
  moreLinkObjs := #[borrowedWindowsHost]
  moreLinkArgs := #["-luser32"]
