import Lean
open Lean

def rowKind : ConstantInfo → String
  | .thmInfo _ => "theorem"
  | .defnInfo _ => "definition"
  | .inductInfo _ => "inductive"
  | .opaqueInfo _ => "opaque"
  | _ => ""

def refs (names : Array Name) := (names.map (·.toString)).qsort (· < ·)

def extract (out : IO.FS.Handle) (query : String) : CoreM Unit := do
  let env ← getEnv
  -- Inspect the unfolded statement only, in the earlier environment.
  let some (.defnInfo d) := env.find? `RiemannHypothesis
    | throwError "Target definition missing."
  IO.FS.writeFile query ((toJson (refs d.value.getUsedConstants)).compress ++ "\n")
  for (n, ci) in env.constants do
    if n.isInternalDetail || (rowKind ci).isEmpty || n == `RiemannHypothesis then continue
    let some idx := env.getModuleIdxFor? n | continue
    let mod := env.header.moduleNames[idx.toNat]!
    if mod.getRoot != `Mathlib then continue
    let some r := declRangeExt.find? (level := .exported) env n <|>
      declRangeExt.find? (level := .server) env n | continue
    let values := match ci with
      | .thmInfo t => t.value.getUsedConstants
      | _ => #[]
    let ax ← collectAxioms n
    let fields : Array Json := #[toJson n.toString, toJson mod.toString, toJson (rowKind ci),
      toJson r.selectionRange.pos.line, toJson (refs ci.type.getUsedConstants),
      toJson (refs values), toJson (refs ax)]
    out.putStrLn (Json.arr fields).compress

unsafe def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let env ← importModules #[{module := `Mathlib}] {} (leakEnv := true) (loadExts := true)
  let out ← IO.FS.Handle.mk args[0]! .write
  let _ ← (extract out args[1]!).toIO {fileName := "", fileMap := default, maxHeartbeats := 0} {env}
  out.flush
