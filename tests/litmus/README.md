# Hazard rules against Khronos's memory model

`LRHI/Spec/MemoryModel.lean` proves that LRHI's notion of a race agrees with a fragment of the
Vulkan memory model that was copied into Lean by hand. These files check the copy: they give random
histories of one cell to Khronos's own model, and compare its answers with Lean's.

Needed: a clone of https://github.com/KhronosGroup/Vulkan-MemoryModel in `$VMM`, a JDK, g++, and
`alloy.jar`, which is `org.alloytools:org.alloytools.alloy.dist:6.2.0` from Maven Central.

```sh
lake build LRHI.Core.RaceCheck
lake env lean --run tests/litmus/Gen.lean out 400 7
g++ -std=c++11 "$VMM/alloy/litmus.cpp" -o out/litmus
cp "$VMM/alloy/spirv.als" out/
for i in $(seq 0 399); do out/litmus "h$i.test" out out; done
javac -cp alloy.jar -d out tests/litmus/Run.java
java -cp alloy.jar:out Run out/*.gen
```

A layout transition has no counterpart in Khronos's model. It is written here as a thread that
makes earlier writes available, writes, and makes its own write available and visible.
