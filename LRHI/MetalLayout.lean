module

public import LRHI.Shader

/-! Metal argument tables for both precompiled and dynamically loaded Slang programs. -/

public section

namespace LRHI.Slang

private def metalTable (b : Binding) : String :=
  if b.kind.isImage then "texture" else if b.kind.isSampler then "sampler" else "buffer"

/-- Argument tables have no register spaces. Allocate slots by resource name once per
program, then change only the attributes on Slang's generated entry-point arguments.
A stage may omit an unused parameter, so the order in the MSL signature is immaterial.
Pass the complete pipeline interface to each stage, including bindings used by other stages. -/
def metalLayout (bindings : List Binding) (coords : List DescriptorLocation) (code : ByteArray) :
    Except String (ByteArray × List Nat) := do
  unless coords.length == bindings.length do throw "missing Metal descriptor coordinates"
  unless coords.any (·.set != 0) do return (code, coords.map (·.binding.toNat))
  let mut plan : List (String × String × Nat) := []
  let mut slots := #[]
  for b in bindings do
    let table := metalTable b
    let slot := (plan.filter (·.2.1 == table)).length - b.arrayIndex
    slots := slots.push slot
    plan := (b.name, table, slot) :: plan
  let some source := String.fromUTF8? code | throw "expected Metal shader source"
  let first :: parts := source.splitOn "[[" | throw "missing Metal source"
  let mut result := first
  for part in parts do
    let some table := ["buffer", "texture", "sampler"].find? (fun name => part.startsWith (name ++ "("))
      | result := result ++ "[[" ++ part
        continue
    let symbol := String.ofList ((result.trimAsciiEnd.toString.toList.reverse.takeWhile
      (fun c => c.isAlphanum || c == '_')).reverse)
    -- Slang adds a numeric suffix when emitting the MSL resource identifier.
    let segments := symbol.splitOn "_"
    let name := if segments.getLast?.any (·.toNat?.isSome) then String.intercalate "_" segments.dropLast else symbol
    let some (_, _, slot) := plan.find? (fun (n, t, _) => t == table && n == name)
      | throw s!"could not map Metal {table} argument `{symbol}` to a reflected parameter"
    let rest := (part.drop (table.length + 1)).toString
    let digits := (rest.takeWhile Char.isDigit).toString
    unless !digits.isEmpty && (rest.drop digits.length).startsWith ")]]" do
      throw s!"unexpected Metal binding for `{symbol}`"
    result := result ++ "[[" ++ table ++ "(" ++ toString slot ++ (rest.drop digits.length).toString
  return (result.toUTF8, slots.toList)

end LRHI.Slang
