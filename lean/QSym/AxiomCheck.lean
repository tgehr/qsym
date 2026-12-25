import Lean.Elab.Print
import QSym.Progress

open Lean Elab Command
namespace QSym

-- These are audit commands, not proof generators. What was checked is kept in
-- the immutable environment, so that dependencies common to many certificates
-- are walked once. Backtracking also restores this.

/-- Names whose dependencies have only the usual axioms. Every module saves its
own ones, sorted, and those that import it stop there. -/
private structure Checked where
  imported : Array (Array Name) := #[]
  visited : NameSet := {}
deriving Inhabited

private initialize checked : PersistentEnvExtension Name Name Checked ← registerPersistentEnvExtension {
  mkInitial := pure {}
  -- The large ones first, as they have most names.
  addImportedFn := fun modules => pure { imported := (modules.filter (!·.isEmpty)).qsort (·.size > ·.size) }
  addEntryFn := fun state _ => state
  exportEntriesFn := fun state => (state.visited.fold Array.push #[]).qsort Name.quickLt }

/-- `CollectAxioms.collect`, but not beyond these names. -/
private partial def collectAxioms (imported : Array (Array Name)) (name : Name) : CollectAxioms.M Unit := do
  if (← get).visited.contains name || imported.any (·.binSearchContains name Name.quickLt) then return
  modify fun s => { s with visited := s.visited.insert name }
  let some info := (← read).checked.get.find? name | return
  let ofExpr (e : Expr) : CollectAxioms.M Unit := e.getUsedConstants.forM (collectAxioms imported)
  ofExpr info.type
  match info with
  | .axiomInfo _ => modify fun s => { s with axioms := s.axioms.push name }
  | .inductInfo v => v.ctors.forM (collectAxioms imported)
  | _ => (info.value? (allowOpaque := true)).forM ofExpr

/-- Add these names to the checked ones. -/
private def checkAxioms (imported : Array (Array Name)) (names : Array Name) : CommandElabM Unit := do
  let env ← getEnv
  let (_, state) := (names.forM (collectAxioms imported) |>.run env).run { visited := (checked.getState env).visited }
  let unexpected := state.axioms.filter fun name =>
    name != ``propext && name != ``Classical.choice && name != ``Quot.sound
  unless unexpected.isEmpty do
    throwError "unexpected axioms: {unexpected}"
  modifyEnv fun env => checked.modifyState env ({ · with visited := state.visited })

syntax "#qsym_check_axioms " ident : command
elab_rules : command
  | `(#qsym_check_axioms $id:ident) => do
    let names ← liftCoreM <| realizeGlobalConstWithInfos id
    let env ← getEnv
    for name in names do
      unless (env.checked.get.find? name).isSome do
        throwError "declaration has not been kernel-checked: {name}"
    checkAxioms (checked.getState env).imported names.toArray
    for name in names do liftCoreM <| Progress.report "checked" name
    logInfo m!"checked axioms for {names}"

/-- Check all theorems of the imported library again, without what was saved.
The names that are saved here are the ones where a certificate stops. -/
syntax "#qsym_check_library" : command
elab_rules : command
  | `(#qsym_check_library) => do
    let header := (← getEnv).header
    let mut names := #[]
    for (module, data) in header.moduleNames.zip header.moduleData do
      if (`QSym).isPrefixOf module then
        for (name, info) in data.constNames.zip data.constants do
          if info matches .thmInfo _ then names := names.push name
    checkAxioms #[] names
    logInfo m!"checked axioms for the library"

end QSym
