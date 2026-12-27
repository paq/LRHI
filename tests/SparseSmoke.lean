module
public import LRHI.MetalSparse
public section
open LRHI LRHI.Metal.Sparse

def reject {α : Type} (msg : String) (op : IO α) : IO Unit := do
  try discard <| op
  catch e =>
    if e.toString.contains msg then return
    throw e
  throw (IO.userError "invalid sparse operation succeeded")

def main : IO Unit := withDevice Metal.Device { validation := true } fun d => do
  let some size ← tileSize d | throw (IO.userError "unsupported sparse hardware")
  IO.println s!"tiles {size.1} x {size.2}"
  let data : ByteArray := ⟨Array.replicate (size.1 * size.2 * 4) 87⟩
  withPool d 4 4 2 fun pool => do
    reject "out of bounds" (pool.withPage (.buffer 16) 0 fun _ => pure ())
    reject "outside grid" (pool.withPage (.texture 4 0) 0 fun _ => pure ())
    let old ← pool.withPage (.buffer 11) 1 fun b => do
      reject "already in use" (pool.withPage (.texture 1 1) 1 fun _ => pure ())
      b.write data
      unless (← b.read) == data do throw (IO.userError "buffer readback mismatch")
      return b
    reject "unmapped" old.read
    pool.withPage (.texture 3 2) 1 fun t => do
      reject "unwritten" t.read
      t.write data
      unless (← t.read) == data do throw (IO.userError "texture readback mismatch")
    IO.println "ok: sparse buffer, texture, bounds, mapping lifetime and page reuse"
