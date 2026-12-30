module

public import MoleSpec.Moderation.Defs
public import MoleSpec.Moderation.Step
public import MoleSpec.Moderation.Frame
public import MoleSpec.Moderation.Invariant
public import MoleSpec.Moderation.Security
public import MoleSpec.Moderation.Trace
public import MoleSpec.Moderation.Necessity
public import MoleSpec.Moderation.Bridge
public import MoleSpec.Moderation.PresentationBinding
public import MoleSpec.Moderation.WideBalance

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
  global and per-Moderator 16-bit refund cap and conservation bounds, plus global and
  `(ctx, nf)`-keyed `S8` (`≤ collAdv`), cross-RP strict revocation, and three-way `*_split` bounds.
* `MoleSpec.Moderation.Trace`: additive newest-first event-log wrapper (`AllPrec`, `TraceState`,
  `tracedHandler`, exact projection `eval_tracedExp_auth_eq`) proving strict temporal precedence
  and earlier-only per-key `KeyLeaked` escapes with zero extra authenticator queries.
* `MoleSpec.Moderation.Necessity`: probability-one sharpness counterexamples (including
  `oneUpdate`-only corrupt-RP and honest multiple-update attacks, and `State.maxCredited`
  revocation upgrade), plus concrete `Witness` instantiations.
* `MoleSpec.Moderation.Bridge`: injective `WireCodec.toWire : Msg → Deploy.WireMsg` bridge
  instantiating `Moderation` over `macTagged`, `macPerRole`, `sigTagged`, and `sigAsym` (including
  single-key `cslib-frontier` bounds, `crossRP_macTagged_eq_one`, and `exampleCodec`), plus
  `macAsciiTaggedAuth`, `sigAsciiTaggedAuth`, `sigPerRoleAuth`, `lookupGenAuth` (with query-bounded
  `lookupGenAuth_collAdv` and the `freshOctets32Gen` non-vacuity witness on `exampleCodec`), generic
  `*_deployed` bounds for any injective `enc : Msg → W`, and the opaque-receipt bridge
  `WireCodec.toOpaqueWire` / `WireCodec.opaque_ufAdv_le` (omitting plaintext `SpendParams`, for
  protocol reductions `D.reduction A`, with undischarged known-key `collAdv`).
* `MoleSpec.Moderation.PresentationBinding`: additive multi-RP extension for the proposed 32-octet
  `presentation_binding` (leaving `Msg`, `Deploy.WireMsg`, and `MoleSpec.Composed` unchanged),
  providing `PresMsg`, `WireCodec.toPresWire`, `macPresAsciiTagged` / `macPresAsciiTaggedAuth`
  (`S7`, `S7_payload`, `S9`, `S10`, and `vqForgeExperiment`), the raw-nullifier-deduplicating
  wrapper `presHandler` / `presToModAdv` / `presExp` (`≤ 2 * n` auth queries), missing/bad-length/
  mismatch rejection, `pres_nf_single_use_eq_zero`, `pres_deliver_bound_*`, honest acceptance, and
  unchecked/unauthenticated `pb` transplant counterexamples.
* `MoleSpec.Moderation.WideBalance`: additive parameterized balance-width extension
  (`ValidBalanceWidth w`, `1 <= w <= 64`) with 4-octet `Deploy.U32` wire amounts (leaving `Msg`,
  `Deploy.WireMsg`, and existing 16-bit interfaces untouched), proving explicit `t' + r < 2 ^ w`
  refund/finalize overflow handling (`finalizeBalanceW_eq_some_iff`,
  `finalizeBalanceW_eq_none_of_overflow`), wide `S5`, spend context, `S7`, `S8`, `S9`, `S10`,
  `S10b`, refund caps/conservation, injective wire encoding `toWireW`, and exact `w = 16`
  specialization (`CapOk_iff_CapOkW_16`, `toWireW_toWide_eq_toWire`).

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
`MoleSpec.Moderation.WireCodec.S10_sigAsym_le_sufCma,
-- MoleSpec.Moderation: global/(ctx, nf) S8, cross-RP strict revocation, 3-way splits, traces
`MoleSpec.Moderation.challengeLogged_of_mem_support,
`MoleSpec.Moderation.S8_global_game_eq_zero,
`MoleSpec.Moderation.S8_ctx_game_le,
`MoleSpec.Moderation.S8_global_ctx_game_le,
`MoleSpec.Moderation.strict_revocation_any_rp_game_le,
`MoleSpec.Moderation.spend_context_game_split,
`MoleSpec.Moderation.spend_context_exact_game_split,
`MoleSpec.Moderation.S7_game_split,
`MoleSpec.Moderation.S7_exact_game_split,
`MoleSpec.Moderation.S9_game_split,
`MoleSpec.Moderation.S10_game_split,
`MoleSpec.Moderation.S10_game_nonce_split,
`MoleSpec.Moderation.S10_exact_game_split,
`MoleSpec.Moderation.strict_revocation_game_split,
`MoleSpec.Moderation.strict_revocation_any_rp_game_split,
`MoleSpec.Moderation.max_revocation_game_split,
`MoleSpec.Moderation.S10b_game_split,
`MoleSpec.Moderation.S10b_exact_game_split,
`MoleSpec.Moderation.Deployment.isQueryBounded_tracedReduction,
`MoleSpec.Moderation.eval_tracedExp_auth_eq,
`MoleSpec.Moderation.traceInv_of_mem_support,
`MoleSpec.Moderation.spend_context_trace_le,
`MoleSpec.Moderation.spend_context_exact_trace_le,
`MoleSpec.Moderation.S7_trace_le,
`MoleSpec.Moderation.S7_exact_trace_le,
`MoleSpec.Moderation.S7_payload_trace_le,
`MoleSpec.Moderation.S9_trace_le,
`MoleSpec.Moderation.S10b_trace_le,
`MoleSpec.Moderation.S10b_exact_trace_le,
`MoleSpec.Moderation.S10_trace_le,
`MoleSpec.Moderation.strict_revocation_trace_le,
-- MoleSpec.Moderation: additional necessity, executability, and bridge results
`MoleSpec.Moderation.isQueryBounded_crossRPOriginAdversary,
`MoleSpec.Moderation.crossRP_exact_game_eq_one,
`MoleSpec.Moderation.crossRP_spend_context_exact_game_eq_one,
`MoleSpec.Moderation.isQueryBounded_finalizeAfterRevokeAdversary,
`MoleSpec.Moderation.finalize_after_revoke_strict_eq_one,
`MoleSpec.Moderation.finalize_after_revoke_max_eq_one,
`MoleSpec.Moderation.finalize_after_revoke_S10_eq_one,
`MoleSpec.Moderation.finalize_after_revoke_draft_eq_one,
`MoleSpec.Moderation.isQueryBounded_honestAcceptAdversary,
`MoleSpec.Moderation.exec_receipt_accepted_eq_one,
`MoleSpec.Moderation.Witness.crossRP_exact_eq_one,
`MoleSpec.Moderation.Witness.crossRP_spend_context_exact_eq_one,
`MoleSpec.Moderation.Witness.finalize_after_revoke_eq_one,
`MoleSpec.Moderation.Witness.finalize_after_revoke_draft_eq_one,
`MoleSpec.Moderation.Witness.exec_receipt_accepted_all_eq_one,
`MoleSpec.Moderation.Witness.exec_receipt_accepted_draft_eq_one,
`MoleSpec.Moderation.Witness.exec_receipt_accepted_none_eq_one,
`MoleSpec.Moderation.spend_context_deployed,
`MoleSpec.Moderation.S7_deployed,
`MoleSpec.Moderation.S7_exact_deployed,
`MoleSpec.Moderation.S7_payload_deployed,
`MoleSpec.Moderation.S8_deployed,
`MoleSpec.Moderation.S8_ctx_deployed,
`MoleSpec.Moderation.S8_global_ctx_deployed,
`MoleSpec.Moderation.S8_nullifier_deployed,
`MoleSpec.Moderation.S9_deployed,
`MoleSpec.Moderation.S10_deployed,
`MoleSpec.Moderation.S10_nonce_deployed,
`MoleSpec.Moderation.strict_revocation_deployed,
`MoleSpec.Moderation.S10b_deployed,
`MoleSpec.Moderation.WireCodec.macAsciiTaggedAuth_ufAdv,
`MoleSpec.Moderation.WireCodec.sigAsciiTaggedAuth_ufAdv,
`MoleSpec.Moderation.WireCodec.sigPerRoleAuth_ufAdv,
`MoleSpec.Moderation.WireCodec.S7_sigPerRole_le,
`MoleSpec.Moderation.WireCodec.S9_sigPerRole_le,
`MoleSpec.Moderation.WireCodec.S10_sigPerRole_le,
`MoleSpec.Moderation.WireCodec.S10b_sigPerRole_le,
`MoleSpec.Moderation.WireCodec.lookupGenAuth_ufAdv,
`MoleSpec.Moderation.WireCodec.lookupGenAuth_collAdv,
`MoleSpec.Moderation.WireCodec.S7_lookupGen_eq_zero,
`MoleSpec.Moderation.WireCodec.S10_lookupGen_eq_zero,
`MoleSpec.Moderation.WireCodec.S8_global_ctx_lookupGen_eq_zero,
`MoleSpec.Moderation.WireCodec.ufAdv_macAsciiTaggedAuth_le_vqForge,
`MoleSpec.Moderation.WireCodec.ufAdv_sigAsciiTaggedAuth_le_sufCma,
`MoleSpec.Moderation.WireCodec.ufAdv_sigPerRoleAuth_le_sufCma,
`MoleSpec.Moderation.WireCodec.isQueryBounded_asciiTaggedReduction,
`MoleSpec.Moderation.WireCodec.isQueryBounded_macAsciiTaggedVqForger,
`MoleSpec.Moderation.WireCodec.isQueryBounded_sigAsciiTaggedSufForger,
`MoleSpec.Moderation.WireCodec.isQueryBounded_sigPerRoleSufForger,
`MoleSpec.Moderation.WireCodec.isQueryBounded_opaqueReduction,
`MoleSpec.Moderation.WireCodec.isQueryBounded_opaqueAsciiTaggedReduction,
`MoleSpec.Moderation.WireCodec.opaque_ufAdv_le,
`MoleSpec.Moderation.WireCodec.S7_opaque_le,
`MoleSpec.Moderation.WireCodec.S7_exact_opaque_le,
`MoleSpec.Moderation.WireCodec.S9_opaque_le,
`MoleSpec.Moderation.WireCodec.S10_opaque_le,
`MoleSpec.Moderation.WireCodec.S10_nonce_opaque_le,
`MoleSpec.Moderation.WireCodec.S10b_opaque_le,
`MoleSpec.Moderation.WireCodec.strict_revocation_opaque_le,
`MoleSpec.Moderation.WireCodec.S10_opaque_macAsciiTagged_le,
`MoleSpec.Moderation.freshOctets32Gen_fresh,
`MoleSpec.Moderation.exampleCodec_lookupGen_collAdv,
`MoleSpec.Moderation.exampleCodec_S8_global_ctx_lookupGen_eq_zero,
-- MoleSpec.Moderation: additive presentation-binding bridge and wrapper
`MoleSpec.Moderation.macPresAsciiTagged_ufAdv,
`MoleSpec.Moderation.macPresAsciiTagged_eufAdv,
`MoleSpec.Moderation.WireCodec.encPresReceipt_injective,
`MoleSpec.Moderation.WireCodec.toPresWire_injective,
`MoleSpec.Moderation.WireCodec.toPresWire_isU16Nonempty,
`MoleSpec.Moderation.WireCodec.presAsciiTaggedEnc_comp_toPresWire_injective,
`MoleSpec.Moderation.WireCodec.presTaggedEnc_comp_toPresWire_injective,
`MoleSpec.Moderation.WireCodec.presDraftEnc_comp_toPresWire_injective,
`MoleSpec.Moderation.WireCodec.macPresAsciiTaggedAuth_ufAdv,
`MoleSpec.Moderation.WireCodec.macPresAsciiTaggedAuth_eufAdv,
`MoleSpec.Moderation.WireCodec.S7_macPresAsciiTagged_le,
`MoleSpec.Moderation.WireCodec.S7_payload_macPresAsciiTagged_le,
`MoleSpec.Moderation.WireCodec.S9_macPresAsciiTagged_le,
`MoleSpec.Moderation.WireCodec.S10_macPresAsciiTagged_le,
`MoleSpec.Moderation.WireCodec.ufAdv_macPresAsciiTaggedAuth_le_vqForge,
`MoleSpec.Moderation.pres_rejects_missing_pb,
`MoleSpec.Moderation.pres_rejects_bad_pb_len,
`MoleSpec.Moderation.pres_rejects_pb_mismatch,
`MoleSpec.Moderation.isQueryBounded_presToModAdv,
`MoleSpec.Moderation.isQueryBounded_presReduction,
`MoleSpec.Moderation.presInv_of_mem_support,
`MoleSpec.Moderation.pres_nf_single_use_eq_zero,
`MoleSpec.Moderation.pres_deliver_bound_le,
`MoleSpec.Moderation.pres_deliver_bound_exact_le,
`MoleSpec.Moderation.pres_deliver_bound_macPresAsciiTagged_le,
`MoleSpec.Moderation.pres_deliver_bound_macPresAsciiTagged_vqForge_le,
`MoleSpec.Moderation.isQueryBounded_presTraceAdv,
`MoleSpec.Moderation.pres_honest_accept_eq_one,
`MoleSpec.Moderation.pres_unchecked_pb_transplant_eq_one,
`MoleSpec.Moderation.pres_unauth_pb_transplant_eq_one,
-- MoleSpec.Moderation: additive parameterized balance width (1..64 bits, U32 wire amounts)
`MoleSpec.Moderation.finalizeBalanceW_eq_some_iff,
`MoleSpec.Moderation.finalizeBalanceW_eq_none_of_overflow,
`MoleSpec.Moderation.finalizeBalanceW_eq_none_of_insufficient,
`MoleSpec.Moderation.Deployment.capOkW_defaultRefundW,
`MoleSpec.Moderation.Deployment.CapOkW.exists_finalizeBalanceW_of_overflowOk,
`MoleSpec.Moderation.Deployment.CapOkW.exists_finalizeBalanceW_of_headroom,
`MoleSpec.Moderation.Deployment.CapOkW.exists_finalizeBalanceW_of_noTopUp,
`MoleSpec.Moderation.Deployment.isQueryBounded_reductionW,
`MoleSpec.Moderation.invW_of_mem_support,
`MoleSpec.Moderation.S5_wide_eq_zero,
`MoleSpec.Moderation.spend_context_wide_le,
`MoleSpec.Moderation.S7_wide_le,
`MoleSpec.Moderation.S7_payload_wide_le,
`MoleSpec.Moderation.S8_wide_eq_zero,
`MoleSpec.Moderation.S9_wide_eq_zero,
`MoleSpec.Moderation.S9_wide_le,
`MoleSpec.Moderation.S10_wide_le,
`MoleSpec.Moderation.S10b_wide_le,
`MoleSpec.Moderation.refund_cap_wide_eq_zero,
`MoleSpec.Moderation.refund_conservation_wide_eq_zero,
`MoleSpec.Moderation.refund_conservation_noTopUp_wide_eq_zero,
`MoleSpec.Moderation.WireCodec.encSpendCtxW_inj,
`MoleSpec.Moderation.WireCodec.encReceiptW_injective,
`MoleSpec.Moderation.WireCodec.toWireW_injective,
`MoleSpec.Moderation.WireCodec.taggedEnc_comp_toWireW_injective,
`MoleSpec.Moderation.Msg.toWide_injective,
`MoleSpec.Moderation.CapOk_iff_CapOkW_16,
`MoleSpec.Moderation.WireCodec.toWireW_toWide_eq_toWire
```
-/
