module

public import MoleSpec.Credential.Attacks
public import MoleSpec.Credential.Defs
public import MoleSpec.Credential.Discharge
public import MoleSpec.Credential.Invariant
public import MoleSpec.Credential.MultiModerator
public import MoleSpec.Credential.Prims
public import MoleSpec.Credential.Privacy
public import MoleSpec.Credential.Reduction
public import MoleSpec.Credential.Security
public import MoleSpec.Credential.VoleAct

/-!
# Credentials

The Credential layer: what a Moderator issues to a Client, how the Client spends from it and
the Moderator updates it, and the security and privacy of the VOLE-ACT scheme. Balances are
natural numbers below `2 ^ w` for a width `w`, in particular the 16-bit balances of
`MoleSpec.U16`; the Credential that is only `ok` or `blocked` is the special case with balances
`1` and `0`.

The layer is in three parts.

**The abstract scheme and its games.**

* `MoleSpec.Credential.Defs`: the syntax of a Credential scheme (`ActScheme`, `ActPrivScheme`),
  the Moderator's books, the conservation game, the game for revocation, and the two-valued
  specialization with the proof that it is an exact specialization (`eval_run_binGame`).
* `MoleSpec.Credential.Reduction`, `MoleSpec.Credential.MultiModerator`: reductions that keep
  state, and the lift from one Moderator to many Moderators with corruption.
* `MoleSpec.Credential.Invariant`: `S5`, each Moderator accepts a nullifier at most once, with
  no error.
* `MoleSpec.Credential.Security`: `S4` and `H2`, credit conservation at every Moderator that is
  not corrupted, and `S6`, a Credential of balance zero stays unspendable, each reduced to an
  advantage of the scheme at one Moderator.
* `MoleSpec.Credential.Privacy`: `P_CRED`, the unlinkability of update chains under the joint
  rule, reduced to the simulation advantage of the scheme; and the selective failure attack,
  which links with certainty without that rule.

**VOLE-ACT.**

* `MoleSpec.Credential.Prims`: the signature scheme, the commitment and the proof system, with
  their games.
* `MoleSpec.Credential.VoleAct`: the scheme.
* `MoleSpec.Credential.Discharge`: the three advantages of the abstract layer, bounded for
  VOLE-ACT by the advantages of explicit reductions against the primitives.

**Why each binding is there.**

* `MoleSpec.Credential.Attacks`: VOLE-ACT without the `is_init` flag, without the credential
  context, or without the range check is broken with probability one (at one Moderator and lifted
  to `n + 1` Moderators, plus cross-context double-spending and selective failure), together with
  concrete 16-bit consistency witnesses (`Witness.soundPrims` and `Witness.privPrims`).

## Headline theorems (for `scripts/CheckAxioms.lean`)

```lean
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
```
-/
