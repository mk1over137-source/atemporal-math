import Mathlib
open Lean

-- Unfold only the proposition, never an external proof of it.
run_cmd do
  let some (.defnInfo d) := (← getEnv).find? `RiemannHypothesis
    | throwError "missing target definition"
  let names := (d.value.getUsedConstants.map (·.toString)).qsort (· < ·)
  logInfo m!"{d.value}"
  IO.FS.writeFile "frontier/experiment/query.json" ((toJson names).compress ++ "\n")
