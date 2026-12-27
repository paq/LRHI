module
public import LRHI.Device
public import LRHI.Backend.Metal

public section
namespace LRHI.Metal.Sparse

@[extern "lrhi_mtl_page_info"] private opaque info (device : @& Metal.Device) : IO UInt64
@[extern "lrhi_mtl_pages_create"] private opaque create (d : @& Metal.Device) (x y count : UInt32) : IO UInt64
@[extern "lrhi_mtl_pages_map"] private opaque mapping (pool : UInt64) (texture : Bool)
    (index page : UInt32) (enable : Bool) : IO Unit
@[extern "lrhi_mtl_pages_io"] private opaque transfer (pool : UInt64) (texture : Bool)
    (index : UInt32) (data : @& ByteArray) : IO ByteArray
@[extern "lrhi_mtl_pages_close"] private opaque close (pool : UInt64) : IO Unit

inductive Location where
  | buffer (page : Nat)
  | texture (x y : Nat)
  deriving Repr, DecidableEq

structure Pool (σ : Type) where
  private mk ::
  private handle : IO.Ref (Option UInt64)
  private active : IO.Ref (List (Location × Nat))
  columns : Nat
  rows : Nat
  physical : Nat
  tile : Nat × Nat

structure Page (σ : Type) where
  private mk ::
  private pool : Pool σ
  private index : UInt32
  private texture : Bool
  private live : IO.Ref Bool
  private initialized : IO.Ref Bool

variable {σ α : Type}

def tileSize (d : LRHI.Device σ Metal.Device) : IO (Option (Nat × Nat)) := do
  d.requireOperational
  let size ← info d.native
  return if size == 0 then none else some (unpackSize size)

def withPool (d : LRHI.Device σ Metal.Device) (columns rows physical : Nat) (act : Pool σ → IO α) : IO α := do
  let some tile ← tileSize d | throw (IO.userError "placement sparse resources unsupported")
  unless columns > 0 && rows > 0 && columns * tile.1 <= 16384 && rows * tile.2 <= 16384 &&
      physical > 0 && physical <= 2 * columns * rows do throw (IO.userError "invalid page grid")
  let n ← create d.native columns.toUInt32 rows.toUInt32 physical.toUInt32
  let p : Pool σ := ⟨← IO.mkRef (some n), ← IO.mkRef [], columns, rows, physical, tile⟩
  try act p
  finally
    p.handle.set none
    close n

def Pool.withPage (p : Pool σ) (loc : Location) (physical : Nat) (act : Page σ → IO α) : IO α := do
  let some h ← p.handle.get | throw (IO.userError "closed sparse pool")
  let (texture,index) ← match loc with
    | .buffer i => pure (false, i)
    | .texture x y => do
      if x >= p.columns then throw (IO.userError "tile outside grid")
      pure (true, y * p.columns + x)
  unless physical < p.physical && index < p.columns * p.rows do throw (IO.userError "page out of bounds")
  let prior ← p.active.get
  if prior.any (fun (l,i) => l == loc || i == physical) then throw (IO.userError "page already in use")
  let page : Page σ := ⟨p,index.toUInt32,texture,← IO.mkRef true,← IO.mkRef false⟩
  mapping h texture index.toUInt32 physical.toUInt32 true
  p.active.set ((loc,physical) :: prior)
  try act page
  finally
    page.live.set false
    mapping h texture index.toUInt32 physical.toUInt32 false
    p.active.set prior

private def Page.check (page : Page σ) : IO UInt64 := do
  let some h ← page.pool.handle.get | throw (IO.userError "closed sparse pool")
  unless ← page.live.get do throw (IO.userError "page unmapped")
  return h

def Page.write (page : Page σ) (b : ByteArray) : IO Unit := do
  let h ← page.check
  unless b.size == page.pool.tile.1 * page.pool.tile.2 * 4 do throw (IO.userError "wrong page size")
  discard <| transfer h page.texture page.index b
  page.initialized.set true

def Page.read (page : Page σ) : IO ByteArray := do
  let h ← page.check
  unless ← page.initialized.get do throw (IO.userError "unwritten page")
  transfer h page.texture page.index .empty

end LRHI.Metal.Sparse
