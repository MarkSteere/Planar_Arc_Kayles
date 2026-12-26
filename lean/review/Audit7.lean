import PAK

/-!
Run after building the project with `lake env lean review/Audit7.lean`.
Lean checks the two theorem signatures below. The audit uses the declaring
module to find project theorems, including ones in other namespaces. Its
acceptance criterion is Lean's own transitive axiom list for each theorem.
The separate module counts describe the final theorem's dependency graph.
-/

namespace Checkpoint7Audit
open Lean Elab Command
open Lax434930.PolynomialTime
open Lax783278.Encoding (Graph graphWord)

-- Check the actual propositions. Merely finding declarations with the right
-- names would not catch a newly added hypothesis or a weakened conclusion.
example : PAK.Target.promiseStatement := PAK.Completeness.promise

example :
    ∃ f : Word → Word, Nonempty (Turing.TM2ComputableInPolyTime id id f) ∧
      ∀ D : Lax366914.Geography.Input, Lax366914.Geography.Valid D →
        ∃ H : Graph, graphWord H = f (Lax366914.Geography.word D) ∧ PAK.Target.Exact H ∧
          Lax783278.Grundy.value H.graph Finset.univ = Lax366914.Geography.value D ∧
          (Lax366914.Geography.Winning D ↔ Lax783278.ArcKayles.Winning H.graph Finset.univ) :=
  PAK.Print.one_function

#check @PAK.Completeness.promise
#check @PAK.Print.one_function
#print axioms PAK.Completeness.promise
#print axioms PAK.Print.one_function

private def owner (env : Environment) (n : Name) : Name :=
  match env.getModuleIdxFor? n with
  | some i => env.header.moduleNames[i.toNat]!
  | none => .anonymous

private def isUpstream (m : Name) : Bool :=
  m.getRoot.toString.startsWith "Lax"

private def isUpstreamProof (m : Name) : Bool :=
  isUpstream m && m.getRoot.toString.endsWith "Proofs"

private def checkStandard (n : Name) : CommandElabM Unit := do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let actual ← Lean.collectAxioms n
  let extras := actual.filter fun a => !allowed.contains a
  unless extras.isEmpty do
    throwError "Nonstandard axiom dependencies of {n}: {extras}"

/-- Follow declarations referenced in types and proof terms, including private
helpers. This traversal is for reporting only. -/
private partial def visit (env : Environment) (n : Name) : StateM NameSet Unit := do
  if (← get).contains n then return
  modify fun seen => seen.insert n
  if let some ci := env.find? n then
    for dep in ci.getUsedConstantsAsSet do
      visit env dep

elab "#audit_pak" : command => do
  let env ← getEnv
  let modules := env.header.moduleNames
  let pakModules := modules.filter fun m => (`PAK).isPrefixOf m
  let laxModules := modules.filter isUpstream
  let selected := modules.map fun m => (`PAK).isPrefixOf m || isUpstream m
  let names : Array Name := env.constants.fold (fun ts n _ =>
    match env.getModuleIdxFor? n with
    | some i => if selected[i.toNat]! then ts.push n else ts
    | none => ts) #[]
  let mut publicThms := #[]
  let mut localAxioms := #[]
  let mut externalAxioms := #[]
  for n in names do
    if let some ci := env.find? n then
      match ci with
      | .thmInfo _ =>
        if (`PAK).isPrefixOf (owner env n) && !n.isInternal && !isPrivateName n then
          publicThms := publicThms.push n
      | .axiomInfo _ =>
        let m := owner env n
        if (`PAK).isPrefixOf m then localAxioms := localAxioms.push n
        if isUpstream m then externalAxioms := externalAxioms.push n
      | _ => pure ()
  unless localAxioms.isEmpty do
    throwError "Axiom declarations in PAK modules: {localAxioms}"
  for key in [``PAK.Completeness.promise, ``PAK.Print.one_function] do
    unless publicThms.contains key do
      throwError "Expected a public theorem from a PAK module: {key}"
    checkStandard key
  for n in publicThms.qsort Name.lt do
    checkStandard n
  let (_, used) := (visit env ``PAK.Completeness.promise).run {}
  let mut reached : NameSet := {}
  for n in used do
    reached := reached.insert (owner env n)
  let fromPAK := pakModules.filter reached.contains
  let fromLax := laxModules.filter reached.contains
  let externalProofs := fromLax.filter isUpstreamProof
  let importedConceptAxioms := externalAxioms.filter fun n => !isUpstreamProof (owner env n)
  let usedExternal := externalAxioms.filter used.contains
  IO.println s!"PAK modules imported: {pakModules.size}. Local axiom declarations: {localAxioms.size}."
  IO.println s!"Public PAK theorems checked by Lean.collectAxioms: {publicThms.size}."
  IO.println "No theorem checked uses axioms beyond propext, Classical.choice and Quot.sound."
  IO.println s!"Imported Lax axiom declarations: {externalAxioms.size} ({importedConceptAxioms.size} in concept modules)."
  IO.println s!"Lax axiom declarations reached by the final theorem: {usedExternal.size}."
  IO.println s!"Modules reached by the final theorem: {fromPAK.size} PAK and {fromLax.size} Lax, including {externalProofs.size} Lax proof modules."

end Checkpoint7Audit

#audit_pak
