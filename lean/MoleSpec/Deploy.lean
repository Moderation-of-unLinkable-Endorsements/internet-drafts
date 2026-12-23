module

public import MoleSpec.Deploy.Comap
public import MoleSpec.Deploy.Encoding
public import MoleSpec.Deploy.Instances

/-!
# Deployments

Concrete ways to authenticate spend contexts, receipts and refund contexts, with their
encodings as octet strings.

* `MoleSpec.Deploy.Comap`: pulling an `AuthScheme` back along an encoding (`AuthScheme.comap`),
  exact preservation of `ufAdv` and query budgets under injective encodings (`ufAdv_comap`,
  `Adversary.isQueryBounded_comap`), and probability-one role-separation and binding failures
  under collisions (`roleSepAdv_comap_eq_one`, `bindAdv_comap_eq_one`).
* `MoleSpec.Deploy.Encoding`: the Moderator Protocol's untagged octet-string encoding
  (`draftEnc`, with two-octet length prefixes), its spend-vs-refund collision
  (`draftEnc_collision`), within-role injectivity (`draftEnc_injective_of_role`), and the
  domain-separated encoding `taggedEnc` (`taggedEnc_injective`).
* `MoleSpec.Deploy.Instances`: MAC (including deterministic MACs such as HMAC via `Mac.ofDet`,
  tagged, draft, and per-role-keyed deployments), digital signature (SUF-CMA deployment
  `sigTagged`, EUF-CMA-preserving padding `Sig.pad_eufAdv`, and malleability
  `sig_malleable_ufAdv`, `sigTagged_malleable_ufAdv`), and out-of-band lookup (per-role table
  `lookup_ufAdv = 0`, and shared `draftEnc` table `lookupBytes_roleSepAdv = 1` with
  `lookupBytes_ufRoleAdv = 0` and `lookupBytes_bindAdv = 0`).

## Headline results

The names below are the results a reader is pointed to. They are listed in the form used by
`headlineTheorems` in `scripts/CheckAxioms.lean`, so that the audit can check that each still
exists, is a theorem, and depends on the standard axioms only.

```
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
`MoleSpec.Deploy.lookupBytes_bindAdv
```
-/
