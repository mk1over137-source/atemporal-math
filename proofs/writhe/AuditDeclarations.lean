import Lean.DeclarationRange
import Lean.Environment
import Lean.Util.FoldConsts

/-!
Verification driver, never a proof input. `verify_lean.py` runs it with
`lean --run AuditDeclarations.lean Module...` on freshly compiled modules.

It reads the declarations from the compiled modules, not from the source text, so private,
protected and generated ones count too. The modules are loaded as data and none of their code
runs. Any axiom outside the three standard ones is an error that names what uses it.
-/
open Lean

def standard : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- Everything reachable from `start` along `next`, including `start`. -/
def reach (start : Array Name) (next : Name → IO (Array Name)) : IO NameHashSet := do
  let mut todo := start
  let mut seen : NameHashSet := {}
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    unless seen.contains n do
      seen := seen.insert n
      todo := todo ++ (← next n)
  return seen

/-- Control characters and line separators, which could forge a line in the log. -/
def breaksLine (c : Char) : Bool :=
  c.toNat < 32 || (127 <= c.toNat && c.toNat < 160) || c.toNat == 0x2028 || c.toNat == 0x2029

/-- The theorems module `i` declares at a place in its source, not the generated ones. -/
def sourceTheorems (env : Environment) (i : ModuleIdx) : Array ConstantInfo :=
  let placed : NameHashSet := (declRangeExt.getModuleEntries (level := .server) env i).foldl
    (fun s e => s.insert e.1) {}
  env.header.moduleData[i.toNat]!.constants.filter fun ci =>
    ci matches .thmInfo _ && placed.contains ci.name

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let modules := args.toArray.map String.toName
  let env ← importModules (modules.map fun m => {module := m}) {}
  let mut own : Array ConstantInfo := #[]
  let mut theorems : Array ConstantInfo := #[]
  for m in modules do
    let some i := env.getModuleIdx? m | throw <| IO.userError s!"Missing module {m}"
    own := own ++ env.header.moduleData[i.toNat]!.constants
    theorems := theorems ++ sourceTheorems env i
  for ci in own do
    if (toString ci.name).toList.any breaksLine then
      throw <| IO.userError s!"Line break in the name {(toString ci.name).quote}"
  -- Lean keeps one copy when several modules declare the same theorem, so read them all here.
  let mine : NameHashSet := own.foldl (fun s ci => s.insert ci.name) {}
  let mut copies : Std.HashMap Name (Array ConstantInfo) := {}
  for data in env.header.moduleData do
    for ci in data.constants do
      if mine.contains ci.name then
        copies := copies.alter ci.name fun old => some ((old.getD #[]).push ci)
  let bodies := fun n => copies.getD n (env.toKernelEnv.find? n).toArray
  -- Record who uses each constant. A search back from an axiom then finds all that rest on it.
  let users ← IO.mkRef ({} : Std.HashMap Name (Array Name))
  let all ← reach (own.map (·.name)) fun n => do
    if (bodies n).isEmpty then throw <| IO.userError s!"Missing declaration {n}"
    let used := (bodies n).flatMap (·.getUsedConstantsAsSet.toArray)
    for u in used do
      users.modify fun m => m.alter u fun old => some ((old.getD #[]).push n)
    return used
  let axioms := all.toArray.filter fun n => (bodies n).any (· matches .axiomInfo _)
  let axioms := axioms.qsort Name.lt
  let index ← users.get
  let resting ← axioms.mapM fun a => return (a, ← reach #[a] fun n => return index.getD n #[])
  let mut unexpected := #[]
  for (a, rest) in resting do
    unless standard.contains a do
      let names := own.map (·.name) |>.filter rest.contains |>.map privateToUserName
      unexpected := unexpected.push s!"Unexpected axiom {privateToUserName a}, used by {names.toList}"
  unless unexpected.isEmpty do
    throw <| IO.userError ("\n".intercalate unexpected.toList)
  -- Report the theorems that have a place in the source. Generated ones are only checked.
  let rows := theorems.map fun ci => (privateToUserName ci.name, ci.name)
  for (shown, n) in rows.qsort (fun a b => a.1.toString < b.1.toString) do
    let uses := resting.toList.filterMap fun (a, rest) => if rest.contains n then some a else none
    IO.println <| if uses.isEmpty then s!"'{shown}' does not depend on any axioms"
      else s!"'{shown}' depends on axioms: {uses}"
  IO.println s!"Axiom audit passed for {own.size} declarations, {theorems.size} of them theorems in the source."
