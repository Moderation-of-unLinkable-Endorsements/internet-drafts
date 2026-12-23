import Lean
import MoleSpec

/-!
# Axiom audit

Checks that every declaration of the `MoleSpec` library depends on no axiom other than
`propext`, `Classical.choice` and `Quot.sound`, the three axioms of Lean's standard logic. In
particular no declaration may depend on `sorryAx`, which an unfinished proof introduces, on the
axioms `native_decide` introduces, or on an axiom declared by this library.

Run it from the `lean/` directory, after building the library:

```
lake build MoleSpec
lake env lean scripts/CheckAxioms.lean
```

The command prints a one-line summary and exits with status 0 when the audit passes. Otherwise
it lists each offending declaration with the axioms it depends on and exits with status 1.

The audit covers every declaration stored in a `MoleSpec` module, including instances and
generated declarations, except the modules of the book under `MoleSpec.Book`, which hold prose
and examples. It also checks that the headline results listed below still exist and are
theorems, so that renaming or deleting one cannot pass unnoticed. The audit reads compiled
modules and trusts them: it is not a second kernel.
-/

open Lean Elab Command

namespace MoleSpec.CheckAxioms

/-- The axioms a declaration may depend on. -/
def allowedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- The results a reader is pointed to. Each must exist, be a theorem, and pass the audit. -/
def headlineTheorems : List Name := [
  -- MoleSpec.Architecture
  `MoleSpec.Message.client_is_endpoint,
  `MoleSpec.Corruption.le_corrupt,
  `MoleSpec.Balance.update_eq_some_iff,
  `MoleSpec.Balance.val_add_of_update_eq_some,
  `MoleSpec.Standing.map_toBalance_update,
  -- MoleSpec.Games
  `MoleSpec.advantage_triangle,
  `MoleSpec.OracleGame.eval_run_eq_of_represent,
  `MoleSpec.OracleGame.advantage_le_of_identicalUntilBad,
  `MoleSpec.OracleGame.toOuterMeasure_bad_le_of_queryBounded,
  `MoleSpec.OracleGame.advantage_le_mul_of_identicalUntilBad,
  `MoleSpec.OracleGame.eval_run_comap
]

/-- Whether a module is audited: every module of the library except those of the book. -/
def isAudited (module : Name) : Bool :=
  (`MoleSpec).isPrefixOf module && !(`MoleSpec.Book).isPrefixOf module

/-- The declarations stored in audited modules, in a fixed order. -/
def auditedDeclarations (env : Environment) : Array Name :=
  let names := env.constants.fold (init := #[]) fun acc name _ =>
    match env.getModuleIdxFor? name with
    | some idx => if isAudited env.header.moduleNames[idx.toNat]! then acc.push name else acc
    | none => acc
  names.qsort Name.lt

/-- The audited modules that are loaded. -/
def auditedModules (env : Environment) : Array Name :=
  env.header.moduleNames.filter isAudited

/-- Run the audit, failing with a report if it does not pass. -/
def audit : CommandElabM Unit := do
  let env ← getEnv
  let modules := auditedModules env
  let declarations := auditedDeclarations env
  if modules.isEmpty || declarations.isEmpty then
    throwError "axiom audit: found no declarations of `MoleSpec`; build the library first"
  -- Headline results must exist and be theorems.
  let mut missing : Array MessageData := #[]
  for name in headlineTheorems do
    match env.find? name with
    | some (.thmInfo _) => pure ()
    | some _ => missing := missing.push m!"{name} is not a theorem"
    | none => missing := missing.push m!"{name} does not exist"
  -- Every declaration may depend on the allowed axioms only.
  let mut offending : Array MessageData := #[]
  let mut used : NameSet := {}
  for name in declarations do
    let axioms ← liftCoreM <| collectAxioms name
    used := axioms.foldl (init := used) fun acc ax => acc.insert ax
    let disallowed := axioms.filter fun ax => !allowedAxioms.contains ax
    unless disallowed.isEmpty do
      offending := offending.push m!"{name} depends on {disallowed.qsort Name.lt |>.toList}"
  unless missing.isEmpty && offending.isEmpty do
    let report := (missing ++ offending).foldl (init := m!"") fun acc line => acc ++ m!"\n  {line}"
    throwError "axiom audit failed ({missing.size} headline results missing, \
      {offending.size} declarations with disallowed axioms):{report}"
  logInfo m!"axiom audit passed: {declarations.size} declarations in {modules.size} modules, \
    {headlineTheorems.length} headline theorems; axioms used: \
    {used.toArray.qsort Name.lt |>.toList}"

end MoleSpec.CheckAxioms

run_cmd MoleSpec.CheckAxioms.audit
