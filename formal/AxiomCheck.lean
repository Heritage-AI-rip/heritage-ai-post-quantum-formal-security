import HeritageFormalSecurity
import Lean

/-!
Project-wide axiom gate.

Every constant defined in a module under `HeritageFormalSecurity` must have a
transitive axiom closure contained in `allowedAxioms`. The gate fails on
`sorryAx` and on any project-declared or third-party axiom not listed here.
Extending the allowlist requires a reviewed change to this file.
-/

open Lean Elab Command

/-- Lean's standard axioms. Any addition needs explicit review. -/
def allowedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- Module prefix covered by the gate. -/
def gatedRoot : Name := `HeritageFormalSecurity

run_cmd do
  let env ← getEnv
  let mods := env.header.moduleNames
  let mut checked : Nat := 0
  let mut failures : Array String := #[]
  for (n, _) in env.constants.toList do
    let some idx := env.getModuleIdxFor? n | continue
    let some mod := mods[idx.toNat]? | continue
    unless gatedRoot.isPrefixOf mod do continue
    if n.isInternal then continue
    checked := checked + 1
    let axs ← liftCoreM (collectAxioms n)
    let bad := axs.filter (fun a => !allowedAxioms.contains a)
    unless bad.isEmpty do
      failures := failures.push s!"{n} ({mod}) depends on {bad.toList}"
  -- Every source module must be imported, or it would escape the gate.
  let files ← liftM (m := IO) <| System.FilePath.walkDir "HeritageFormalSecurity"
  for f in files do
    unless f.extension == some "lean" do continue
    let modName := (f.withExtension "").components.foldl Name.str Name.anonymous
    unless mods.contains modName do
      failures := failures.push s!"{f} is not imported by {gatedRoot}.lean"
  if checked == 0 then
    throwError "axiom gate: no constants found under {gatedRoot}; the gate would be vacuous"
  unless failures.isEmpty do
    throwError "axiom gate failed:\n{String.intercalate "\n" failures.toList}"
  logInfo m!"axiom gate passed: {checked} constants under {gatedRoot}, allowlist {allowedAxioms}"
