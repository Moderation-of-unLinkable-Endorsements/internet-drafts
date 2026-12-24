module

public import MoleSpec.Moderation.Defs
public import MoleSpec.Moderation.Step
public import MoleSpec.Moderation.Frame
public import MoleSpec.Moderation.Invariant
public import MoleSpec.Moderation.Security
public import MoleSpec.Moderation.Necessity
public import MoleSpec.Moderation.Bridge

/-!
# The moderation protocol

Spend challenges, presentations, receipts and updates between Client, Moderator and Relying
Party, parameterized by a multi-Moderator, multi-Relying-Party `Deployment` (with possibly shared
platform keys `keyOf`), adaptive Relying Party corruption, 16-bit amounts, 32-octet nonces
(`Nonce = Fin (2 ^ 256)`), and the four protocol rules in `Fixes` (`spendNonce`, `origin`,
`zeroDefault`, `oneUpdate`).

* `MoleSpec.Moderation.Defs`: `Fixes`, `Deployment`, `Nonce`, `SpendParams`, `Spent`, `Receipt`,
  `Msg`, `State`, and the honest parties' checks (`CapOk` as `amount ≤ spend + maxTopUp`,
  `State.Issued` checking both `params` and `ctx`) and update bookkeeping.
* `MoleSpec.Moderation.Step`: `Query`, `handler`, the stateful reduction `Deployment.reduction`
  (with its `2 * n` query bound), `exp`, `Step`, `law_invariant`, `pr_exp_le_ufAdv`, and
  `pr_exp_le_eufAdv`.
* `MoleSpec.Moderation.Frame`: exact step characterizations (`step_challenge` through
  `step_forge`), monotonicity (`Step.mono`), and per-field frame lemmas.
* `MoleSpec.Moderation.Invariant`: the joint-state invariant `Inv` and exact corruption tracking
  (`corrupted_eq_map_of_mem_support`).
* `MoleSpec.Moderation.Security`: `S5`, spend-context authenticity, `S7` (tag-exact and
  payload-level), `S8` (payload and nullifier), `S9`, `S10` (shared-key and exact-origin), strict
  revocation (`State.credited` and `State.maxCredited`), `S10b`, `multiple_updates_game`, and
  global and per-Moderator 16-bit refund cap and conservation bounds.
* `MoleSpec.Moderation.Necessity`: probability-one sharpness counterexamples (including
  `oneUpdate`-only corrupt-RP and honest multiple-update attacks, and `State.maxCredited`
  revocation upgrade), plus concrete `Witness` instantiations.
* `MoleSpec.Moderation.Bridge`: injective `WireCodec.toWire : Msg → Deploy.WireMsg` bridge
  instantiating `Moderation` over `macTagged`, `macPerRole`, `sigTagged`, and `sigAsym` (including
  single-key `cslib-frontier` bounds, `crossRP_macTagged_eq_one`, and `exampleCodec`).

## Headline results

The names below are the results a reader is pointed to. They are listed in the form used by
`headlineTheorems` in `scripts/CheckAxioms.lean`, so that the audit can check that each still
exists, is a theorem, and depends on the standard axioms only.

```
-- MoleSpec.Moderation: reduction, invariant and security
`MoleSpec.Moderation.Deployment.isQueryBounded_reduction,
`MoleSpec.Moderation.Step.mono,
`MoleSpec.Moderation.inv_of_mem_support,
`MoleSpec.Moderation.corrupted_eq_map_of_mem_support,
`MoleSpec.Moderation.Deployment.CapOk.exists_update_le,
`MoleSpec.Moderation.Deployment.CapOk.exists_update_le_of_noTopUp,
`MoleSpec.Moderation.State.maxCredited_le_credited,
`MoleSpec.Moderation.Inv.maxCredited_eq_credited_of_oneUpdate,
`MoleSpec.Moderation.Inv.maxCredited_le_cap,
`MoleSpec.Moderation.Inv.credited_lt_of_oneUpdate,
`MoleSpec.Moderation.Inv.credited_le_all_grants,
`MoleSpec.Moderation.Inv.maxCredited_le_all_grants,
`MoleSpec.Moderation.Inv.mod_refund_le_mod_spend_add_topUp,
`MoleSpec.Moderation.Inv.mod_refund_le_mod_spend_of_noTopUp,
`MoleSpec.Moderation.S5_game_eq_zero,
`MoleSpec.Moderation.spend_context_game_le,
`MoleSpec.Moderation.spend_context_exact_game_le,
`MoleSpec.Moderation.S7_game_le,
`MoleSpec.Moderation.S7_exact_game_le,
`MoleSpec.Moderation.S7_payload_game_le,
`MoleSpec.Moderation.S8_game_eq_zero,
`MoleSpec.Moderation.S8_nullifier_game_le,
`MoleSpec.Moderation.S9_game_le,
`MoleSpec.Moderation.S9_game_eq_zero,
`MoleSpec.Moderation.S10_game_le,
`MoleSpec.Moderation.S10_game_nonce_le,
`MoleSpec.Moderation.S10_exact_game_le,
`MoleSpec.Moderation.strict_revocation_game_le,
`MoleSpec.Moderation.max_revocation_game_le,
`MoleSpec.Moderation.S10b_game_le,
`MoleSpec.Moderation.S10b_exact_game_le,
`MoleSpec.Moderation.multiple_updates_game_eq_zero,
`MoleSpec.Moderation.refund_cap_game_eq_zero,
`MoleSpec.Moderation.credited_cap_game_eq_zero,
`MoleSpec.Moderation.credited_cap_nonce_game_le,
`MoleSpec.Moderation.refund_conservation_game_eq_zero,
`MoleSpec.Moderation.refund_conservation_noTopUp_game_eq_zero,
`MoleSpec.Moderation.mod_refund_conservation_game_eq_zero,
`MoleSpec.Moderation.mod_refund_conservation_noTopUp_game_eq_zero,
-- MoleSpec.Moderation: necessity and sharpness
`MoleSpec.Moderation.replay_game_eq_one,
`MoleSpec.Moderation.crossRP_game_eq_one,
`MoleSpec.Moderation.finalize_game_eq_one,
`MoleSpec.Moderation.double_refund_game_eq_one,
`MoleSpec.Moderation.double_refund_credited_cap_eq_one,
`MoleSpec.Moderation.double_refund_conservation_eq_one,
`MoleSpec.Moderation.double_refund_multiple_updates_eq_one,
`MoleSpec.Moderation.upgrade_revocation_game_eq_one,
`MoleSpec.Moderation.multiple_updates_necessity_game_eq_one,
`MoleSpec.Moderation.corruptRP_double_refund_eq_one,
`MoleSpec.Moderation.corruptRP_double_refund_conservation_eq_one,
`MoleSpec.Moderation.corruptRP_double_refund_multiple_updates_eq_one,
`MoleSpec.Moderation.crossRP_double_refund_game_eq_one,
`MoleSpec.Moderation.role_confusion_game_eq_one,
`MoleSpec.Moderation.role_confusion_S10_eq_one,
`MoleSpec.Moderation.malleable_sig_game_eq_one,
-- MoleSpec.Moderation: consistency witnesses
`MoleSpec.Moderation.Witness.sharedDetLookup_ufAdv,
`MoleSpec.Moderation.Witness.all_fixes_S7_eq_zero,
`MoleSpec.Moderation.Witness.all_fixes_S10_eq_zero,
`MoleSpec.Moderation.Witness.replay_eq_one,
`MoleSpec.Moderation.Witness.crossRP_eq_one,
`MoleSpec.Moderation.Witness.crossRP_no_nonce_eq_one,
`MoleSpec.Moderation.Witness.finalize_eq_one,
`MoleSpec.Moderation.Witness.double_refund_eq_one,
`MoleSpec.Moderation.Witness.double_refund_credited_cap_eq_one,
`MoleSpec.Moderation.Witness.double_refund_conservation_eq_one,
`MoleSpec.Moderation.Witness.double_refund_multiple_updates_eq_one,
`MoleSpec.Moderation.Witness.upgrade_revocation_eq_one,
`MoleSpec.Moderation.Witness.multiple_updates_eq_one,
`MoleSpec.Moderation.Witness.corruptRP_double_refund_eq_one,
`MoleSpec.Moderation.Witness.corruptRP_double_refund_conservation_eq_one,
`MoleSpec.Moderation.Witness.corruptRP_double_refund_multiple_updates_eq_one,
`MoleSpec.Moderation.Witness.crossRP_double_refund_eq_one,
`MoleSpec.Moderation.Witness.confusingLookup_ufRoleAdv_and_bindAdv,
`MoleSpec.Moderation.Witness.role_confusion_eq_one,
`MoleSpec.Moderation.Witness.role_confusion_S10_eq_one,
`MoleSpec.Moderation.Witness.malleable_sig_eq_one,
-- MoleSpec.Moderation: wire-message bridge
`MoleSpec.Moderation.encodeOptNonce_injective,
`MoleSpec.Moderation.WireCodec.toWire_injective,
`MoleSpec.Moderation.WireCodec.toWire_isU16Nonempty,
`MoleSpec.Moderation.WireCodec.draftEnc_comp_toWire_injective,
`MoleSpec.Moderation.WireCodec.macTaggedAuth_ufAdv,
`MoleSpec.Moderation.WireCodec.macPerRoleAuth_ufAdv,
`MoleSpec.Moderation.WireCodec.sigTaggedAuth_ufAdv,
`MoleSpec.Moderation.WireCodec.sigTaggedAuth_eufAdv,
`MoleSpec.Moderation.WireCodec.sigAsymAuth_ufAdv,
`MoleSpec.Moderation.WireCodec.S7_macTagged_le,
`MoleSpec.Moderation.WireCodec.S9_macTagged_le,
`MoleSpec.Moderation.WireCodec.S10_macTagged_le,
`MoleSpec.Moderation.WireCodec.S10b_macTagged_le,
`MoleSpec.Moderation.WireCodec.S7_macPerRole_le,
`MoleSpec.Moderation.WireCodec.S9_macPerRole_le,
`MoleSpec.Moderation.WireCodec.S10_macPerRole_le,
`MoleSpec.Moderation.WireCodec.S10b_macPerRole_le,
`MoleSpec.Moderation.WireCodec.S7_sigTagged_le,
`MoleSpec.Moderation.WireCodec.S7_payload_sigTagged_le,
`MoleSpec.Moderation.WireCodec.S9_sigTagged_le,
`MoleSpec.Moderation.WireCodec.S10_sigTagged_le,
`MoleSpec.Moderation.WireCodec.S10b_sigTagged_le,
`MoleSpec.Moderation.WireCodec.S7_sigAsym_le,
`MoleSpec.Moderation.WireCodec.S9_sigAsym_le,
`MoleSpec.Moderation.WireCodec.S10_sigAsym_le,
`MoleSpec.Moderation.WireCodec.S10b_sigAsym_le,
`MoleSpec.Moderation.WireCodec.crossRP_macTagged_eq_one,
`MoleSpec.Moderation.WireCodec.ufAdv_macTaggedAuth_le_vqForge,
`MoleSpec.Moderation.WireCodec.ufAdv_macPerRoleAuth_le_vqForge,
`MoleSpec.Moderation.WireCodec.ufAdv_sigTaggedAuth_le_sufCma,
`MoleSpec.Moderation.WireCodec.ufAdv_sigAsymAuth_le_sufCma,
`MoleSpec.Moderation.WireCodec.isQueryBounded_macTaggedVqForger,
`MoleSpec.Moderation.WireCodec.isQueryBounded_macPerRoleVqForger,
`MoleSpec.Moderation.WireCodec.isQueryBounded_sigTaggedSufForger,
`MoleSpec.Moderation.WireCodec.isQueryBounded_sigAsymSufForger,
`MoleSpec.Moderation.WireCodec.S10_macTagged_le_vqForge,
`MoleSpec.Moderation.WireCodec.S10_sigAsym_le_sufCma
```
-/
