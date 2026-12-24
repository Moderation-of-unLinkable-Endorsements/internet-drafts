module

public import MoleSpec.RequestBinding.Sender.Encoding
public import MoleSpec.RequestBinding.Sender.Defs
public import MoleSpec.RequestBinding.Sender.Binding
public import MoleSpec.RequestBinding.Sender.Vouching
public import MoleSpec.RequestBinding.Sender.Hiding
public import MoleSpec.RequestBinding.Sender.Instances
public import MoleSpec.RequestBinding.Sender.Necessity
public import MoleSpec.RequestBinding.Sender.Witness

/-!
# Binding a MOLE spend to the sender of a request

Formalization of sender (requester) binding for the case where a Relying Party receives both a
MOLE Receipt and separate evidence of who sends an HTTP request (HTTP Message Signatures / Web Bot
Auth, DPoP, client TLS certificates, TLS exporter values, cookies, or bearer tokens) and takes
both to come from the same party.

* `MoleSpec.RequestBinding.Sender.Encoding`: byte-level encodings `senderSaltInput`,
  `senderSaltInputFixed`, `senderCommitInput`, `boundSpendContextInput`, `boundSpendContext`, and
  `labeledSenderId`; injectivity, prefix-freeness, domain separation against `Deploy.taggedEnc`
  and `DeriveRedemptionContext`, and ablations for omitting `I2OSP(len(sender_id), 2)`,
  variable-length salts, length overflow, and variable-length nonces under `Deploy.draftEnc`.
* `MoleSpec.RequestBinding.Sender.Defs`: `Principal`, `TaggedId`, `MethodSeparated`, `Mode`
  (`keep`, `commit`, `unbound`), `SaltSource` (`ofFn`, `prf`, `fixed`, `const`, `fresh`, and
  `Consistent`), `SenderAuth`, `RpConfig`, the concrete `OracleGame`, and the security properties
  `Bound`, `BoundId`, `RejectsUnauth`, `RejectsUnauthBoundCtx`, `OnceEach`, `ReceiptBacked`,
  `Vouched`, and `VouchedBody`.
* `MoleSpec.RequestBinding.Sender.Binding`: Property 1 (a receipt is accepted only for the
  challenged sender) for `Mode.keep` (probability `0` under `sa.DistinctIds`, and unconditionally
  at the identifier level via `binding_keep_id`) and `Mode.commit` (bounded by `AuthScheme.ufAdv` /
  `eufAdv` plus `Commitment.Scheme.bindingExperiment` or `sameSaltBindAdv`, under `sa.DistinctIds`
  and uncorrupted `rp.msch`), unauthenticated-request rejection rules, `onceEach_game`,
  `receipt_backed_le`, log-length bounds, and the `2 * q`-query reduction `authAdv`.
* `MoleSpec.RequestBinding.Sender.Vouching`: Property 2 (an honest sender vouches for the
  receipt), coverage predicates (`CoversBody`, `CoversRequest`, `CoversBodyDigest`,
  `CoversRequestDigest`), computable collision-finding reductions (`findCover`, `findBodyCover`,
  `coverRed`, `bodyCoverRed`, `digestRed`), the `q`-query reduction `senderAdv`, `vouched_keep`,
  `vouched_std`, `vouched_and_bound_std`, and body-level vouching.
* `MoleSpec.RequestBinding.Sender.Hiding`: Property 3 (the spend context hides the sender from a
  malicious Moderator holding the shared RP–Moderator key `k`), covering `hiding_keep` and
  `hiding_keep_computeCom` (`0`), `hiding_fresh` (`q` × `Commitment.Scheme.hidingExperiment`),
  `hiding_prf` (two `q`-query `PRF.prfAdvantage` terms, for worlds `false` and `true`, plus `q` ×
  hiding, for uniform `H.openGen`), `hiding_prf_finite` (two `PRF.advantage` terms + `q` × hiding),
  `hiding_prf_draft`, and `hiding_prf_draft_fixed`, plus `sharedKeyHidingGame`.
* `MoleSpec.RequestBinding.Sender.Instances`: `AuthMethod` labels, `draftHashCommitment` binding
  reduction, `Fin N` i.i.d. `sig_eufAdv_le_eufCma` / `ofScheme_eufAdv_le_eufCma`, and concrete
  instantiations `signatureAuth` (RFC 9421 + RFC 9530, discharged to
  `Signature.Scheme.eufCmaExperiment`), `connectionAuth`, `headersOnlyAuth`, and `bearerAuth`.
* `MoleSpec.RequestBinding.Sender.Necessity`: ten primary probability-`1` / advantage-`1` sharpness
  counterexamples (`unbound_resign`, `const_commit_resign`, `unbound_strip_unauth`,
  `same_ident_resign`, `cross_method_resign`, `headers_only_swap`, `bearer_swap`,
  `unsalted_breaks_hiding`, `shared_key_breaks_hiding`, `repeated_salt_breaks_hiding`, where the
  three hiding `= 1` theorems assume support-wide non-collision `hne`), plus companion variants
  including `colliding_commit_resign` and the `1 - sameSaltBindAdv` / `1 - Pr[bindingExperiment]`
  bounds `shared_key_breaks_hiding_{eq,ge}` and `repeated_salt_breaks_hiding_{eq,ge}` (assuming
  only `id₀ ≠ id₁`, plus `n₀ ≠ n₁` for repeated salt), all with explicit `IsQueryBounded` proofs
  on the attackers.
* `MoleSpec.RequestBinding.Sender.Witness`: honest stateful, stateless, and unauthenticated spend
  traces (`Pr = 1`), and concrete non-vacuous witnesses for the core bounds (`binding_keep`,
  `binding_std`, `binding_std_sameSalt` with `J = E = Unit`, `vouched_connection_uf`,
  `bound_and_vouched_connection_std`, `vouched_signature`, `binding_signature_std`, `hiding_fresh`,
  `hiding_prf_finite`, `hiding_prf_draft_fixed`) and all ten primary necessity counterexamples
  listed above.

## Headline results

The names below are the results a reader is pointed to. They are listed in the form used by
`headlineTheorems` in `scripts/CheckAxioms.lean`, so that the audit can check that each still
exists, is a theorem, and depends on the standard axioms only.

```
-- MoleSpec.RequestBinding.Sender: byte-level encodings and domain separation
`MoleSpec.RequestBinding.Sender.senderSaltInput_injective,
`MoleSpec.RequestBinding.Sender.senderSaltInputFixed_injective,
`MoleSpec.RequestBinding.Sender.senderCommitInput_inj_of_salt_length_eq,
`MoleSpec.RequestBinding.Sender.senderCommitInput_inj,
`MoleSpec.RequestBinding.Sender.senderCommitInput_fixed_injective,
`MoleSpec.RequestBinding.Sender.senderCommitInput_append_inj,
`MoleSpec.RequestBinding.Sender.senderCommitInput_collision_varSalt,
`MoleSpec.RequestBinding.Sender.senderCommitInput_not_prefixFree_overflow,
`MoleSpec.RequestBinding.Sender.senderCommitInputNoLen_inj_of_salt_len,
`MoleSpec.RequestBinding.Sender.senderCommitInputNoLen_collision_varSalt,
`MoleSpec.RequestBinding.Sender.senderCommitInputNoLen_not_prefixFree,
`MoleSpec.RequestBinding.Sender.boundSpendContextInput_inj_of_commitment_len,
`MoleSpec.RequestBinding.Sender.boundSpendContextInput_collision_varLen,
`MoleSpec.RequestBinding.Sender.boundSpendContext_inj,
`MoleSpec.RequestBinding.Sender.boundSpendContext_ne_unbound,
`MoleSpec.RequestBinding.Sender.taggedEnc_append_inj,
`MoleSpec.RequestBinding.Sender.boundSpendContextInput_taggedEnc_inj,
`MoleSpec.RequestBinding.Sender.boundSpendContextInput_taggedEnc_ne_taggedEnc,
`MoleSpec.RequestBinding.Sender.boundSpendContextInput_draftEnc_ne_unbound,
`MoleSpec.RequestBinding.Sender.boundSpendContextInput_draftEnc_collision_varNonce,
`MoleSpec.RequestBinding.Sender.boundSpendContextInput_draftEnc_refund_collision,
`MoleSpec.RequestBinding.Sender.senderSaltInput_ne_senderCommitInput,
`MoleSpec.RequestBinding.Sender.senderSaltInput_ne_taggedEnc,
`MoleSpec.RequestBinding.Sender.senderCommitInput_ne_taggedEnc,
`MoleSpec.RequestBinding.Sender.senderSaltInput_ne_boundTaggedEnc,
`MoleSpec.RequestBinding.Sender.senderCommitInput_ne_boundTaggedEnc,
`MoleSpec.RequestBinding.Sender.senderSaltInput_ne_redemptionContext,
`MoleSpec.RequestBinding.Sender.senderCommitInput_ne_redemptionContext,
`MoleSpec.RequestBinding.Sender.labeledSenderId_inj,
`MoleSpec.RequestBinding.Sender.unlabeledSenderId_collision,
-- MoleSpec.RequestBinding.Sender: definitions, salt consistency, and statelessness
`MoleSpec.RequestBinding.Sender.MethodSeparated.injective_taggedId,
`MoleSpec.RequestBinding.Sender.SaltSource.consistent_ofFn,
`MoleSpec.RequestBinding.Sender.SaltSource.consistent_prf,
`MoleSpec.RequestBinding.Sender.SaltSource.consistent_const,
`MoleSpec.RequestBinding.Sender.SaltSource.consistent_fixed,
`MoleSpec.RequestBinding.Sender.SaltSource.consistent_fresh,
`MoleSpec.RequestBinding.Sender.computeCom_keep,
`MoleSpec.RequestBinding.Sender.challengeOracle_keep_indep_sender,
`MoleSpec.RequestBinding.Sender.postOracle_commit_indep_ghost,
`MoleSpec.RequestBinding.Sender.postOracle_commit_verdict_indep_ghost,
-- MoleSpec.RequestBinding.Sender: Property 1 (binding and unauthenticated rejection)
`MoleSpec.RequestBinding.Sender.inv_of_mem_support,
`MoleSpec.RequestBinding.Sender.coll_sameSalt_of_consistent,
`MoleSpec.RequestBinding.Sender.onceEach_game,
`MoleSpec.RequestBinding.Sender.binding_keep_id,
`MoleSpec.RequestBinding.Sender.binding_keep,
`MoleSpec.RequestBinding.Sender.unauth_rejected_keep,
`MoleSpec.RequestBinding.Sender.unauth_rejected_of_not_allowUnauth,
`MoleSpec.RequestBinding.Sender.no_unauth_accepted_of_not_allowUnauth,
`MoleSpec.RequestBinding.Sender.unauth_rejected_bound_context,
`MoleSpec.RequestBinding.Sender.unauth_rejected_commit_euf,
`MoleSpec.RequestBinding.Sender.unauth_rejected_commit,
`MoleSpec.RequestBinding.Sender.length_log_le,
`MoleSpec.RequestBinding.Sender.length_sent_le,
`MoleSpec.RequestBinding.Sender.length_coll_le,
`MoleSpec.RequestBinding.Sender.isQueryBounded_authAdv,
`MoleSpec.RequestBinding.Sender.pr_authEufForged_eq,
`MoleSpec.RequestBinding.Sender.receipt_backed_le,
`MoleSpec.RequestBinding.Sender.sameSaltBindAdv_le_bindingExperiment,
`MoleSpec.RequestBinding.Sender.binding_std_id,
`MoleSpec.RequestBinding.Sender.binding_std_sameSalt,
`MoleSpec.RequestBinding.Sender.binding_std_euf,
`MoleSpec.RequestBinding.Sender.binding_std,
-- MoleSpec.RequestBinding.Sender: Property 2 (vouching)
`MoleSpec.RequestBinding.Sender.coverAdv_eq_zero_of_coversRequest,
`MoleSpec.RequestBinding.Sender.bodyCoverAdv_eq_zero_of_coversBody,
`MoleSpec.RequestBinding.Sender.coverAdv_le_digestAdv,
`MoleSpec.RequestBinding.Sender.bodyCoverAdv_le_digestAdv,
`MoleSpec.RequestBinding.Sender.isQueryBounded_senderAdv,
`MoleSpec.RequestBinding.Sender.pr_senderEufForged_eq,
`MoleSpec.RequestBinding.Sender.vouched_std,
`MoleSpec.RequestBinding.Sender.vouched_std_uf,
`MoleSpec.RequestBinding.Sender.vouched_keep,
`MoleSpec.RequestBinding.Sender.vouched_and_bound_std_euf,
`MoleSpec.RequestBinding.Sender.vouched_and_bound_std,
`MoleSpec.RequestBinding.Sender.vouched_of_coversRequest,
`MoleSpec.RequestBinding.Sender.vouched_of_coversRequestDigest,
`MoleSpec.RequestBinding.Sender.vouchedBody_std,
`MoleSpec.RequestBinding.Sender.vouchedBody_of_coversBody,
`MoleSpec.RequestBinding.Sender.vouchedBody_of_coversBodyDigest,
-- MoleSpec.RequestBinding.Sender: Property 3 (Moderator hiding)
`MoleSpec.RequestBinding.Sender.hiding_keep,
`MoleSpec.RequestBinding.Sender.hiding_keep_computeCom,
`MoleSpec.RequestBinding.Sender.isQueryBounded_hideAdvRed,
`MoleSpec.RequestBinding.Sender.hiding_fresh_eq,
`MoleSpec.RequestBinding.Sender.hiding_fresh,
`MoleSpec.RequestBinding.Sender.isQueryBounded_prfDist,
`MoleSpec.RequestBinding.Sender.hiding_prf,
`MoleSpec.RequestBinding.Sender.prfAdvantage_uniform_eq_advantage,
`MoleSpec.RequestBinding.Sender.hiding_prf_finite,
`MoleSpec.RequestBinding.Sender.hiding_prf_draft,
`MoleSpec.RequestBinding.Sender.hiding_prf_draft_fixed,
-- MoleSpec.RequestBinding.Sender: concrete sender-authenticator instances
`MoleSpec.RequestBinding.Sender.AuthMethod.zero_not_mem_label,
`MoleSpec.RequestBinding.Sender.AuthMethod.label_injective,
`MoleSpec.RequestBinding.Sender.encodeMethodId_injective,
`MoleSpec.RequestBinding.Sender.MethodSeparated.injective_encodeMethodId,
`MoleSpec.RequestBinding.Sender.draftHashCommitment_binding_le_hashColl,
`MoleSpec.RequestBinding.Sender.isQueryBounded_toEufForger,
`MoleSpec.RequestBinding.Sender.sig_eufAdv_le_eufCma,
`MoleSpec.RequestBinding.Sender.ofScheme_eufAdv_le_eufCma,
`MoleSpec.RequestBinding.Sender.signatureAuth_complete,
`MoleSpec.RequestBinding.Sender.isQueryBounded_signatureForger,
`MoleSpec.RequestBinding.Sender.vouched_signature_auth,
`MoleSpec.RequestBinding.Sender.vouched_signature,
`MoleSpec.RequestBinding.Sender.vouched_signature_one,
`MoleSpec.RequestBinding.Sender.binding_signature_keep,
`MoleSpec.RequestBinding.Sender.binding_signature_std,
`MoleSpec.RequestBinding.Sender.bound_and_vouched_signature_keep,
`MoleSpec.RequestBinding.Sender.bound_and_vouched_signature_euf,
`MoleSpec.RequestBinding.Sender.bound_and_vouched_signature,
`MoleSpec.RequestBinding.Sender.vouched_connection,
`MoleSpec.RequestBinding.Sender.vouched_connection_uf,
`MoleSpec.RequestBinding.Sender.binding_connection_keep,
`MoleSpec.RequestBinding.Sender.binding_connection_std,
`MoleSpec.RequestBinding.Sender.bound_and_vouched_connection_keep,
`MoleSpec.RequestBinding.Sender.bound_and_vouched_connection_std,
`MoleSpec.RequestBinding.Sender.binding_headersOnly_keep,
`MoleSpec.RequestBinding.Sender.binding_headersOnly_std,
`MoleSpec.RequestBinding.Sender.bearerScheme_complete,
`MoleSpec.RequestBinding.Sender.binding_bearer_keep,
`MoleSpec.RequestBinding.Sender.binding_bearer_std,
-- MoleSpec.RequestBinding.Sender: necessity and sharpness counterexamples
`MoleSpec.RequestBinding.Sender.isQueryBounded_postAsAttacker,
`MoleSpec.RequestBinding.Sender.isQueryBounded_resignAttacker,
`MoleSpec.RequestBinding.Sender.isQueryBounded_stripAttacker,
`MoleSpec.RequestBinding.Sender.unbound_resign,
`MoleSpec.RequestBinding.Sender.const_commit_resign,
`MoleSpec.RequestBinding.Sender.colliding_commit_resign,
`MoleSpec.RequestBinding.Sender.unbound_strip_unauth,
`MoleSpec.RequestBinding.Sender.same_ident_resign,
`MoleSpec.RequestBinding.Sender.cross_method_resign,
`MoleSpec.RequestBinding.Sender.isQueryBounded_swapAttacker,
`MoleSpec.RequestBinding.Sender.swap_breaks_vouchedBody,
`MoleSpec.RequestBinding.Sender.headers_only_swap_body,
`MoleSpec.RequestBinding.Sender.headers_only_swap,
`MoleSpec.RequestBinding.Sender.bearerScheme_swap_body,
`MoleSpec.RequestBinding.Sender.bearer_swap_body,
`MoleSpec.RequestBinding.Sender.bearer_swap,
`MoleSpec.RequestBinding.Sender.isQueryBounded_unsaltedAttacker,
`MoleSpec.RequestBinding.Sender.unsalted_breaks_hiding,
`MoleSpec.RequestBinding.Sender.unsalted_breaks_hiding_guess,
`MoleSpec.RequestBinding.Sender.isQueryBounded_sharedKeyAttacker,
`MoleSpec.RequestBinding.Sender.shared_key_breaks_hiding,
`MoleSpec.RequestBinding.Sender.shared_key_breaks_hiding_guess,
`MoleSpec.RequestBinding.Sender.shared_key_breaks_hiding_eq,
`MoleSpec.RequestBinding.Sender.shared_key_breaks_hiding_ge,
`MoleSpec.RequestBinding.Sender.isQueryBounded_repeatedSaltAttacker,
`MoleSpec.RequestBinding.Sender.repeated_salt_breaks_hiding,
`MoleSpec.RequestBinding.Sender.repeated_salt_breaks_hiding_eq,
`MoleSpec.RequestBinding.Sender.repeated_salt_breaks_hiding_ge,
-- MoleSpec.RequestBinding.Sender: honest traces and non-vacuous witnesses
`MoleSpec.RequestBinding.Sender.isQueryBounded_honestSpendAdv,
`MoleSpec.RequestBinding.Sender.isQueryBounded_honestUnauthAdv,
`MoleSpec.RequestBinding.Sender.honest_spend_keep,
`MoleSpec.RequestBinding.Sender.honest_spend_commit,
`MoleSpec.RequestBinding.Sender.honest_unauth_succeeds,
`MoleSpec.RequestBinding.Sender.Witness.pairCommit_binding_eq_zero,
`MoleSpec.RequestBinding.Sender.Witness.honest_spend_keep_eq_one,
`MoleSpec.RequestBinding.Sender.Witness.honest_spend_commit_eq_one,
`MoleSpec.RequestBinding.Sender.Witness.honest_unauth_succeeds_eq_one,
`MoleSpec.RequestBinding.Sender.Witness.binding_keep_eq_zero,
`MoleSpec.RequestBinding.Sender.Witness.binding_std_eq_zero,
`MoleSpec.RequestBinding.Sender.Witness.vouched_connection_eq_zero,
`MoleSpec.RequestBinding.Sender.Witness.bound_and_vouched_connection_eq_zero,
`MoleSpec.RequestBinding.Sender.Witness.echoSig_correct,
`MoleSpec.RequestBinding.Sender.Witness.digestAdv_id_eq_zero,
`MoleSpec.RequestBinding.Sender.Witness.vouched_signature_of_scheme,
`MoleSpec.RequestBinding.Sender.Witness.vouched_signature_le,
`MoleSpec.RequestBinding.Sender.Witness.vouched_signature_zero_query_eq_zero,
`MoleSpec.RequestBinding.Sender.Witness.honest_spend_signature_eq_one,
`MoleSpec.RequestBinding.Sender.Witness.binding_signature_eq_zero,
`MoleSpec.RequestBinding.Sender.Witness.xorCommit_perfectlyHiding,
`MoleSpec.RequestBinding.Sender.Witness.xorCommit_hiding_eq_zero,
`MoleSpec.RequestBinding.Sender.Witness.xorCommit_sameSaltBindAdv_eq_zero,
`MoleSpec.RequestBinding.Sender.Witness.xor_bindingExperiment_eq_one,
`MoleSpec.RequestBinding.Sender.Witness.tablePrf_advantage_eq_zero,
`MoleSpec.RequestBinding.Sender.Witness.hiding_fresh_eq_zero,
`MoleSpec.RequestBinding.Sender.Witness.hiding_prf_eq_zero,
`MoleSpec.RequestBinding.Sender.Witness.hiding_prf_draft_fixed_eq_zero_of_len,
`MoleSpec.RequestBinding.Sender.Witness.hiding_prf_draft_fixed_eq_zero,
`MoleSpec.RequestBinding.Sender.Witness.xor_binding_std_sameSalt_eq_zero,
`MoleSpec.RequestBinding.Sender.Witness.unbound_resign_eq_one,
`MoleSpec.RequestBinding.Sender.Witness.const_commit_resign_eq_one,
`MoleSpec.RequestBinding.Sender.Witness.unbound_strip_unauth_eq_one,
`MoleSpec.RequestBinding.Sender.Witness.same_ident_resign_eq_one,
`MoleSpec.RequestBinding.Sender.Witness.crossMethod_separated,
`MoleSpec.RequestBinding.Sender.Witness.cross_method_resign_eq_one,
`MoleSpec.RequestBinding.Sender.Witness.headers_only_swap_eq_one,
`MoleSpec.RequestBinding.Sender.Witness.bearer_swap_eq_one,
`MoleSpec.RequestBinding.Sender.Witness.unsalted_breaks_hiding_eq_one,
`MoleSpec.RequestBinding.Sender.Witness.shared_key_breaks_hiding_eq_one,
`MoleSpec.RequestBinding.Sender.Witness.repeated_salt_breaks_hiding_eq_one
```
-/
