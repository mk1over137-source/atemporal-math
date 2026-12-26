/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof for the Hamiltonian knots manuscript.
-/
import Lean.Replay

/-!
Recheck the full project together in Lean's kernel. Only Mathlib and its
dependencies are imported in the initial environment. All project constants
are replayed from fresh regular (non-module-system) oleans in one batch.
-/

open Lean

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{module := `Mathlib}] {}
  let mut decls : Std.HashMap Name ConstantInfo := {}
  for arg in args do
    let mod := arg.toName
    let f ← findOLean mod
    if (← (OLeanLevel.server.adjustFileName f).pathExists) then
      throw <| IO.userError "Expected a single olean part"
    let parts ← readModuleDataParts #[f]
    let some (data, _) := parts[0]? | throw <| IO.userError "Missing olean"
    if data.constants.isEmpty then throw <| IO.userError "Empty olean"
    for ci in data.constants do
      if env.contains ci.name then throw <| IO.userError s!"Already imported {ci.name}"
      if let some prev := decls[ci.name]? then
        unless prev == ci do
          throw <| IO.userError s!"Different declarations named {ci.name}"
        IO.println s!"Confirmed identical {ci.name} in {mod}"
      decls := decls.insert ci.name ci
    IO.println s!"queued {mod}"
  let checked ← env.toKernelEnv.replay decls
  let mut count := 0
  for (name, ci) in decls do
    if ci.isUnsafe || ci.isPartial then
      unless name.getString! == "_unsafe_rec" do
        throw <| IO.userError s!"Unexpected auxiliary {name}"
      IO.println s!"Compiler auxiliary {name} outside kernel replay"
      continue
    count := count + 1
    unless checked.find? name |>.isSome do
      throw <| IO.userError s!"Missing kernel constant {name}"
  IO.println s!"Replayed {count} constants from {args.length} modules."

