import Lean
import Lean.Replay

/-! Replay the reachable proof in an environment without project modules.
The project files are read as data only. No proof or axiom from them is
part of the initial environment. See Lean 4.33.0, LeanChecker.lean and
Lean/Replay.lean for the underlying kernel replay operation. -/
open Lean
namespace Independent
def project (n : Name) : Bool :=
  (`PAK).isPrefixOf n || n.toString.startsWith "Lax"

def targets : List Name :=
  [`PAK.Completeness.promise, `PAK.Print.one_function, `PAK.Reduction.exact_board]

def report (message : String) : IO Unit := do
  IO.println message
  (← IO.getStdout).flush

-- These are ordinary Lean files. Reject unexpected module-system parts.
def check : IO Unit := do
  let mut imps : NameSet := {}
  let mut localMods : NameSet := {}
  let mut index : Std.HashMap Name (Name × ConstantInfo) := {}
  let mut pending := [`PAK]
  while !pending.isEmpty do
    let m := pending.head!
    pending := pending.tail!
    if localMods.contains m then continue
    localMods := localMods.insert m
    let path ← findOLean m
    if ← (OLeanLevel.private.adjustFileName path).pathExists then
      throw (IO.userError s!"Unexpected multipart module {m}")
    let parts ← readModuleDataParts #[path]
    let some (md, _) := parts[0]? | throw (IO.userError s!"Cannot read {m}")
    for i in md.imports do
      if project i.module then pending := i.module :: pending
      else imps := imps.insert i.module
    for ci in md.constants do index := index.insert ci.name (m, ci)
  report s!"Read {(localMods.toList).length} project and upstream modules as data."
  let roots := imps.toList.toArray.map fun m => ({module := m} : Import)
  let base ← importModules roots {} 0
  if base.header.moduleNames.any project then
    throw (IO.userError "Unexpected project module in base environment")
  report "The starting environment contains no PAK or Lax modules."
  let mut todo := targets
  let mut selected : Std.HashMap Name ConstantInfo := {}
  let mut modules : NameSet := {}
  let mut thms := 0
  while !todo.isEmpty do
    let n := todo.head!
    todo := todo.tail!
    if selected.contains n then continue
    let some (m, ci) := index[n]? | do
      unless base.contains n do throw (IO.userError s!"Missing dependency {n}")
      continue
    if base.contains n then throw (IO.userError s!"Name collision {n}")
    if ci.isUnsafe || ci.isPartial then throw (IO.userError s!"Unsupported declaration {n}")
    match ci with
    | .axiomInfo _ => throw (IO.userError s!"Project axiom reached {n}")
    | .inductInfo i => todo := i.all ++ i.ctors ++ todo
    | .thmInfo _ => thms := thms + 1
    | _ => pure ()
    selected := selected.insert n ci
    modules := modules.insert m
    todo := ci.getUsedConstantsAsSet.toList ++ todo
  report s!"Replaying {selected.size} declarations from {modules.toList.length} modules, including {thms} theorems."
  report "Selected project axioms, unsafe declarations and partial declarations are all zero."
  let checked ← base.replay selected
  for t in targets do
    let some expected := selected[t]? | throw (IO.userError s!"Target skipped {t}")
    let some (.thmInfo actual) := checked.toKernelEnv.find? t | throw (IO.userError s!"No theorem {t}")
    unless actual.type == expected.type do throw (IO.userError s!"Type changed {t}")
    report s!"Kernel replay passed with identical theorem type for {t}"
end Independent

def main : IO Unit := do
  initSearchPath (← findSysroot)
  Independent.check
