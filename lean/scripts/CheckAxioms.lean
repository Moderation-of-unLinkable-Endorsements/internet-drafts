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
  `MoleSpec.OracleGame.eval_run_comap,
  -- MoleSpec.Endorsement: security and privacy
  `MoleSpec.Endorsement.S1,
  `MoleSpec.Endorsement.S2,
  `MoleSpec.Endorsement.ihatOneMoreAdv_le,
  `MoleSpec.Endorsement.S3a,
  `MoleSpec.Endorsement.S3b,
  `MoleSpec.Endorsement.malleability_discharge,
  `MoleSpec.Endorsement.P_GRANT,
  `MoleSpec.Endorsement.P_CROSS,
  `MoleSpec.Endorsement.P_MULTI,
  `MoleSpec.Endorsement.ihatSimAdv_le,
  `MoleSpec.Endorsement.H1,
  `MoleSpec.Endorsement.H1_discharge,
  -- MoleSpec.Endorsement: necessity of the bound inputs
  `MoleSpec.Endorsement.crossModLink_prob_one,
  `MoleSpec.Endorsement.fixedCtxRed_breaks_P_CROSS,
  `MoleSpec.Endorsement.fixedCtxRed_advantage_eq_one,
  `MoleSpec.Endorsement.separatedCtxRed_P_CROSS,
  `MoleSpec.Endorsement.unboundDigest_S3a_prob_one,
  `MoleSpec.Endorsement.fixedCtxRed_S3b_prob_one,
  `MoleSpec.Endorsement.unboundChallengeDigest_breaks_S3,
  `MoleSpec.Endorsement.bindingGame_le_sharp,
  `MoleSpec.Endorsement.ctxFreeTag_grant_transfer,
  `MoleSpec.Endorsement.unsaltedTag_collision_ablation,
  -- MoleSpec.Endorsement: consistency of the hypotheses
  `MoleSpec.Endorsement.Witness.fixed_advantage_eq_one,
  `MoleSpec.Endorsement.Witness.request_replay_eq_one,
  `MoleSpec.Endorsement.Witness.origin_replay_eq_one,
  `MoleSpec.Endorsement.Witness.separated_bound,
  -- MoleSpec.Credential: abstract layer (S4, H2, S5, S6, binary, P_CRED, selective failure)
  `MoleSpec.Credential.eval_run_binGame,
  `MoleSpec.Credential.Reduction.run_game,
  `MoleSpec.Credential.Reduction.isQueryBounded_adv,
  `MoleSpec.OracleGame.eval_run_eq_of_kernel,
  `MoleSpec.Credential.eval_run_multiGame_le,
  `MoleSpec.Credential.isQueryBounded_multiReduction,
  `MoleSpec.Credential.s5_single_use,
  `MoleSpec.Credential.s5_single_use_prob,
  `MoleSpec.Credential.nodup_seen_honestGame,
  `MoleSpec.Credential.actHonestZeroForgeAdv_le,
  `MoleSpec.Credential.s4_credit_conservation,
  `MoleSpec.Credential.h2_unforgeability,
  `MoleSpec.Credential.s6_revocation_sticks,
  `MoleSpec.Credential.s6_honest_credentials_cover,
  `MoleSpec.Credential.pr_binExperiment,
  `MoleSpec.Credential.s4_binary,
  `MoleSpec.Credential.okIssued_blocked,
  `MoleSpec.Credential.eval_privIdealExperiment_lrAdv,
  `MoleSpec.Credential.pCredAdv_le,
  `MoleSpec.Credential.pCredAdv_le_two_mul,
  `MoleSpec.Credential.selective_failure_links,
  `MoleSpec.Credential.isQueryBounded_selectiveFailureAdv,
  -- MoleSpec.Credential: VOLE-ACT primitives, correctness, and discharges
  `MoleSpec.Credential.pr_run_sigGame,
  `MoleSpec.Credential.hashCommitment_toScheme_correct,
  `MoleSpec.Credential.spendRel_of_spendOk,
  `MoleSpec.Credential.voleAct_correct,
  `MoleSpec.Credential.advantage_real_hybrid_le,
  `MoleSpec.Credential.eval_hybrid_blind,
  `MoleSpec.Credential.advantage_hybrid_blind_dummy_le,
  `MoleSpec.Credential.eval_hybrid_dummy_eq_ideal,
  `MoleSpec.Credential.isQueryBounded_zkReduction,
  `MoleSpec.Credential.isQueryBounded_hideReduction,
  `MoleSpec.Credential.actSimAdv_voleAct_le,
  `MoleSpec.Credential.pCredAdv_voleAct_le,
  `MoleSpec.Credential.pCredAdv_voleAct_u16_le,
  `MoleSpec.Credential.sum_spent_le_of_wits,
  `MoleSpec.Credential.actConservationAdv_voleAct_le,
  `MoleSpec.Credential.actConservationAdv_voleAct_le_eufCma,
  `MoleSpec.Credential.isQueryBounded_consSigReduction,
  `MoleSpec.Credential.zero_balance_no_witness,
  `MoleSpec.Credential.actHonestForgeAdv_voleAct_le,
  `MoleSpec.Credential.actHonestZeroForgeAdv_voleAct_le,
  `MoleSpec.Credential.actHonestZeroForgeAdv_voleAct_le_eufCma,
  `MoleSpec.Credential.isQueryBounded_revSigReduction,
  `MoleSpec.Credential.s4_voleAct,
  `MoleSpec.Credential.s4_voleAct_u16,
  `MoleSpec.Credential.h2_voleAct,
  `MoleSpec.Credential.s4_binary_voleAct,
  `MoleSpec.Credential.s5_voleAct_prob,
  `MoleSpec.Credential.s6_voleAct,
  `MoleSpec.Credential.s6_voleAct_u16,
  `MoleSpec.Credential.s6_cover_voleAct,
  `MoleSpec.Credential.isQueryBounded_s4_sigReduction,
  `MoleSpec.Credential.isQueryBounded_s6_sigReduction,
  -- MoleSpec.Credential: ablation counterexamples and 16-bit consistency witnesses
  `MoleSpec.Credential.noInit_breaks_conservation,
  `MoleSpec.Credential.noCtx_breaks_conservation,
  `MoleSpec.Credential.noCtx_double_spend,
  `MoleSpec.Credential.noRange_breaks_revocation,
  `MoleSpec.Credential.noRange_breaks_conservation,
  `MoleSpec.Credential.noInit_breaks_s4,
  `MoleSpec.Credential.noCtx_breaks_s4,
  `MoleSpec.Credential.noRange_breaks_s6,
  `MoleSpec.Credential.selective_failure_links_voleAct,
  `MoleSpec.Credential.Witness.sound_voleAct_correct,
  `MoleSpec.Credential.Witness.sound_conservation_le_sigUfAdv,
  `MoleSpec.Credential.Witness.sound_revocation_le_sigUfAdv,
  `MoleSpec.Credential.Witness.noInit_eq_one,
  `MoleSpec.Credential.Witness.noCtx_eq_one,
  `MoleSpec.Credential.Witness.noCtx_double_spend_eq_one,
  `MoleSpec.Credential.Witness.noRange_eq_one,
  `MoleSpec.Credential.Witness.noRange_cons_eq_one,
  `MoleSpec.Credential.Witness.priv_actSimAdv_eq_zero,
  `MoleSpec.Credential.Witness.priv_pCredAdv_eq_zero,
  `MoleSpec.Credential.Witness.priv_selective_failure_eq_one,
  -- MoleSpec.Auth
  `MoleSpec.Auth.law_invariant,
  `MoleSpec.Auth.State.of_forged_verified_eq_false,
  `MoleSpec.AuthScheme.ufAdv_le_ufRoleAdv_add_roleSepAdv,
  `MoleSpec.AuthScheme.ufRoleAdv_le_ufAdv,
  `MoleSpec.AuthScheme.roleSepAdv_le_ufAdv,
  `MoleSpec.AuthScheme.bindAdv_le_ufAdv,
  -- MoleSpec.Deploy: encodings and pullback
  `MoleSpec.Auth.Adversary.isQueryBounded_comap,
  `MoleSpec.AuthScheme.ufAdv_comap,
  `MoleSpec.AuthScheme.roleSepAdv_comap_eq_one,
  `MoleSpec.AuthScheme.bindAdv_comap_eq_one,
  `MoleSpec.Deploy.draftEnc_collision,
  `MoleSpec.Deploy.draftEnc_injective_of_role,
  `MoleSpec.Deploy.taggedEnc_injective,
  `MoleSpec.Deploy.roleSepAdv_comap_draftEnc,
  -- MoleSpec.Deploy: MAC, signature and lookup deployments
  `MoleSpec.Deploy.Mac.complete_ofDet,
  `MoleSpec.Deploy.Mac.perRole_sufAdv,
  `MoleSpec.Deploy.Mac.isQueryBounded_uncurryAdversary,
  `MoleSpec.Deploy.macTagged_ufAdv,
  `MoleSpec.Deploy.macDraft_roleSepAdv,
  `MoleSpec.Deploy.macDraft_ufAdv,
  `MoleSpec.Deploy.macPerRole_ufAdv,
  `MoleSpec.Deploy.macPerRole_ufAdv_eq_sufAdv,
  `MoleSpec.Deploy.sig_suf_ufAdv,
  `MoleSpec.Deploy.Sig.pad_eufAdv,
  `MoleSpec.Deploy.Sig.isQueryBounded_unpadAdversary,
  `MoleSpec.Deploy.sig_malleable_ufAdv,
  `MoleSpec.Deploy.sigTagged_malleable_ufAdv,
  `MoleSpec.Deploy.lookup_ufAdv,
  `MoleSpec.Deploy.lookupBytes_roleSepAdv,
  `MoleSpec.Deploy.lookupBytes_ufRoleAdv,
  `MoleSpec.Deploy.lookupBytes_bindAdv,
  -- MoleSpec.Moderation: reduction, invariant and security
  `MoleSpec.Moderation.Deployment.isQueryBounded_reduction,
  `MoleSpec.Moderation.Step.mono,
  `MoleSpec.Moderation.inv_of_mem_support,
  `MoleSpec.Moderation.corrupted_eq_map_of_mem_support,
  `MoleSpec.Moderation.Deployment.CapOk.exists_update_le,
  `MoleSpec.Moderation.S5_game_eq_zero,
  `MoleSpec.Moderation.spend_context_game_le,
  `MoleSpec.Moderation.S7_game_le,
  `MoleSpec.Moderation.S8_game_eq_zero,
  `MoleSpec.Moderation.S9_game_le,
  `MoleSpec.Moderation.S9_game_eq_zero,
  `MoleSpec.Moderation.S10_game_le,
  `MoleSpec.Moderation.S10_game_nonce_le,
  `MoleSpec.Moderation.S10b_game_le,
  `MoleSpec.Moderation.refund_cap_game_eq_zero,
  `MoleSpec.Moderation.credited_cap_game_eq_zero,
  `MoleSpec.Moderation.credited_cap_nonce_game_le,
  `MoleSpec.Moderation.refund_conservation_game_eq_zero,
  -- MoleSpec.Moderation: necessity and sharpness
  `MoleSpec.Moderation.replay_game_eq_one,
  `MoleSpec.Moderation.crossRP_game_eq_one,
  `MoleSpec.Moderation.finalize_game_eq_one,
  `MoleSpec.Moderation.double_refund_game_eq_one,
  `MoleSpec.Moderation.double_refund_credited_cap_eq_one,
  `MoleSpec.Moderation.double_refund_conservation_eq_one,
  `MoleSpec.Moderation.crossRP_double_refund_game_eq_one,
  `MoleSpec.Moderation.role_confusion_game_eq_one,
  `MoleSpec.Moderation.role_confusion_S10_eq_one,
  `MoleSpec.Moderation.malleable_sig_game_eq_one,
  -- MoleSpec.Moderation: consistency witnesses
  `MoleSpec.Moderation.Witness.all_fixes_S7_eq_zero,
  `MoleSpec.Moderation.Witness.all_fixes_S10_eq_zero,
  `MoleSpec.Moderation.Witness.replay_eq_one,
  `MoleSpec.Moderation.Witness.crossRP_eq_one,
  `MoleSpec.Moderation.Witness.finalize_eq_one,
  `MoleSpec.Moderation.Witness.double_refund_eq_one,
  `MoleSpec.Moderation.Witness.double_refund_credited_cap_eq_one,
  `MoleSpec.Moderation.Witness.crossRP_double_refund_eq_one,
  `MoleSpec.Moderation.Witness.confusingLookup_ufRoleAdv_and_bindAdv,
  `MoleSpec.Moderation.Witness.role_confusion_eq_one,
  `MoleSpec.Moderation.Witness.role_confusion_S10_eq_one,
  `MoleSpec.Moderation.Witness.malleable_sig_eq_one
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
