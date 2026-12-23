module

public import MoleSpec.Deploy.Comap
public import MoleSpec.Deploy.Encoding
public import MoleSpec.Deploy.Instances
public import MoleSpec.Deploy.MultiKey

/-!
# Deployments

Concrete ways to authenticate spend contexts, receipts and refund contexts, with their
encodings as octet strings and single-key reductions.

* `MoleSpec.Deploy.Comap`: pulling an `AuthScheme` back along an encoding (`AuthScheme.comap`),
  exact preservation of `ufAdv`, `eufAdv`, determinism, and query budgets under injective
  encodings (`ufAdv_comap`, `eufAdv_comap`, `Adversary.isQueryBounded_comap`), and probability-one
  role-separation and binding failures under collisions (`roleSepAdv_comap_eq_one`,
  `bindAdv_comap_eq_one`, `isQueryBounded_transplant`).
* `MoleSpec.Deploy.Encoding`: the Moderator Protocol's untagged octet-string encoding with
  two-octet (`draftEnc`) and four-octet (`draftEnc4`) length prefixes, minimal and realistic
  `U32` collisions (`draftEnc_collision`, `draftEnc_realistic_collision`), the empty-context and
  four-octet-length `U16` collisions (`draftEnc_empty_ctx_collision`, `draftEnc4_u16_collision`),
  within-role and `U16` non-empty-context injectivity (`draftEnc_injective_of_role`,
  `draftEnc_injective_of_u16`), and the domain-separated encoding `taggedEnc`
  (`taggedEnc_injective`).
* `MoleSpec.Deploy.Instances`: MAC (including deterministic MACs such as HMAC via `Mac.ofDet` with
  `ofDet_eufAdv_eq_sufAdv`, tagged, draft, and per-role-keyed deployments), digital signature
  (shared-key-per-index `sigTagged`, distinct-RP/Moderator-key `sigAsym`, EUF-CMA-preserving
  padding `Sig.pad_eufAdv`, and malleability `sig_malleable_ufAdv`, `sigTagged_malleable_ufAdv`),
  and out-of-band lookup (per-role table `lookup_ufAdv = 0`, and shared `draftEnc` table
  `lookupBytes_roleSepAdv = 1` with `lookupBytes_ufRoleAdv = 0` and `lookupBytes_bindAdv = 0`).
* `MoleSpec.Deploy.MultiKey`: `Fin N` i.i.d. slot-guessing reductions (with adaptive corruption)
  to the Turing-machine-free single-key `cslib-frontier` experiments `vqForgeExperiment` (loss `N`
  for `macTagged`, `3 * N` for `macPerRole`, `N * Q_v` to `forgeExperiment`) and
  `Signature.Scheme.sufCmaExperiment` (loss `N` for `sigTagged`, `2 * N` for `sigAsym`).

## Headline results

The names below are the results a reader is pointed to. They are listed in the form used by
`headlineTheorems` in `scripts/CheckAxioms.lean`, so that the audit can check that each still
exists, is a theorem, and depends on the standard axioms only.

```
-- MoleSpec.Deploy: encodings and pullback
`MoleSpec.Auth.Adversary.isQueryBounded_comap,
`MoleSpec.Auth.isQueryBounded_transplant,
`MoleSpec.AuthScheme.ufAdv_comap,
`MoleSpec.AuthScheme.eufAdv_comap,
`MoleSpec.AuthScheme.roleSepAdv_comap_eq_one,
`MoleSpec.AuthScheme.bindAdv_comap_eq_one,
`MoleSpec.Deploy.draftEnc_collision,
`MoleSpec.Deploy.draftEnc_not_injective,
`MoleSpec.Deploy.draftEnc_spend_refund_collision,
`MoleSpec.Deploy.draftEnc_realistic_collision,
`MoleSpec.Deploy.draftEnc_empty_ctx_collision,
`MoleSpec.Deploy.draftEnc4_u16_collision,
`MoleSpec.Deploy.draftEnc_injective_of_role,
`MoleSpec.Deploy.draftEnc_injective_of_u16,
`MoleSpec.Deploy.taggedEnc_injective,
`MoleSpec.Deploy.roleSepAdv_comap_draftEnc,
`MoleSpec.Deploy.roleSepAdv_comap_draftEnc_realistic,
-- MoleSpec.Deploy: MAC, signature and lookup deployments
`MoleSpec.Deploy.Mac.complete_ofDet,
`MoleSpec.Deploy.Mac.deterministic_ofDet,
`MoleSpec.Deploy.Mac.ofDet_eufAdv_eq_sufAdv,
`MoleSpec.Deploy.Mac.perRole_sufAdv,
`MoleSpec.Deploy.Mac.isQueryBounded_uncurryAdversary,
`MoleSpec.Deploy.macTagged_ufAdv,
`MoleSpec.Deploy.macDraft_roleSepAdv,
`MoleSpec.Deploy.macDraft_roleSepAdv_realistic,
`MoleSpec.Deploy.macDraft_ufAdv,
`MoleSpec.Deploy.macPerRole_ufAdv,
`MoleSpec.Deploy.macPerRole_ufAdv_eq_sufAdv,
`MoleSpec.Deploy.sig_suf_ufAdv,
`MoleSpec.Deploy.sig_euf_eufAdv,
`MoleSpec.Deploy.Sig.eufAdv_le_sufAdv,
`MoleSpec.Deploy.Sig.pad_eufAdv,
`MoleSpec.Deploy.Sig.isQueryBounded_unpadAdversary,
`MoleSpec.Deploy.isQueryBounded_maul,
`MoleSpec.Deploy.sig_malleable_ufAdv,
`MoleSpec.Deploy.sigTagged_malleable_ufAdv,
`MoleSpec.Deploy.Sig.isQueryBounded_uncurryIssuerAdversary,
`MoleSpec.Deploy.Sig.perIssuerAuth_ufAdv,
`MoleSpec.Deploy.sigAsym_complete,
`MoleSpec.Deploy.sigAsym_ufAdv_eq_sufAdv,
`MoleSpec.Deploy.lookup_ufAdv,
`MoleSpec.Deploy.lookupBytes_roleSepAdv,
`MoleSpec.Deploy.lookupBytes_ufRoleAdv,
`MoleSpec.Deploy.lookupBytes_bindAdv,
-- MoleSpec.Deploy: multi-key to single-key reductions
`MoleSpec.Deploy.Mac.isQueryBounded_reindexAdversary,
`MoleSpec.Deploy.Mac.sufAdv_reindex,
`MoleSpec.Deploy.Mac.isQueryBounded_toVqForger,
`MoleSpec.Deploy.Mac.sufAdv_le_vqForge,
`MoleSpec.Deploy.Mac.sufAdv_le_forge,
`MoleSpec.Deploy.Mac.ofDet_vqForge_eq_freshMessage,
`MoleSpec.Deploy.Sig.isQueryBounded_reindexAdversary,
`MoleSpec.Deploy.Sig.sufAdv_reindex,
`MoleSpec.Deploy.Sig.isQueryBounded_toSufForger,
`MoleSpec.Deploy.Sig.sufAdv_le_sufCma,
`MoleSpec.Deploy.Sig.ofScheme_sufAdv_le_sufCma,
`MoleSpec.Deploy.macTagged_ufAdv_le_vqForge,
`MoleSpec.Deploy.isQueryBounded_macPerRoleVqForger,
`MoleSpec.Deploy.macPerRole_ufAdv_le_vqForge,
`MoleSpec.Deploy.sigTagged_ufAdv_le_sufCma,
`MoleSpec.Deploy.isQueryBounded_sigAsymSufForger,
`MoleSpec.Deploy.sigAsym_ufAdv_le_sufCma
```
-/
