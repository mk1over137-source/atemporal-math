import Lean
open Lean

def kindOf : ConstantInfo → String
  | .thmInfo _ => "theorem"
  | .defnInfo _ => "definition"
  | .opaqueInfo _ => "opaque"
  | .axiomInfo _ => "axiom"
  | .inductInfo _ => "inductive"
  | .ctorInfo _ => "constructor"
  | .recInfo _ => "recursor"
  | .quotInfo _ => "quotient"

def refs (names : Array Name) := (names.map (·.toString)).qsort (· < ·)

def main (args : List String) : IO Unit := do
  let paths := (← IO.FS.lines args[0]!)
  let output ← IO.FS.Handle.mk args[1]! .write
  for file in paths do
    if file.isEmpty then continue
    let path := file ++ ".olean"
    let mut inputs : Array System.FilePath := #[path]
    if ← System.FilePath.pathExists (path ++ ".private") then
      inputs := inputs.push (path ++ ".server") |>.push (path ++ ".private")
    let data ← readModuleDataParts inputs
    let mut seen : NameSet := {}
    -- Private data exposes proof terms hidden in the exported view.
    for (part, _) in data.reverse do
      for ci in part.constants do
        if seen.contains ci.name then continue
        seen := seen.insert ci.name
        let deps := (ci.value? (allowOpaque := true)).map (·.getUsedConstants) |>.getD #[]
        output.putStrLn (Json.arr #[toJson file, toJson ci.name.toString, toJson (kindOf ci),
          toJson (refs ci.type.getUsedConstants), toJson (refs deps)]).compress
  output.flush
