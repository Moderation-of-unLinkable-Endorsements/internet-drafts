module

public import MoleSpec.Auth.Defs
public import MoleSpec.Auth.Adv

/-!
# Authenticated values

The values a Relying Party and a Moderator authenticate to each other through the Client:
spend contexts, receipts and refund contexts, and what is required of the scheme that
authenticates them.

* `MoleSpec.Auth.Defs`: `AuthRole`, `Issued`, `AuthScheme` (randomized `issue` and `verify` that
  may inspect the log of issued records, covering MACs, signatures and out-of-band lookups),
  `AuthScheme.Complete`, and `AuthScheme.Deterministic`.
* `MoleSpec.Auth.Adv`: the multi-key, adaptive-corruption unforgeability game (`Auth.game`,
  `Auth.exp`, `Auth.law`), invariant and support lemmas, strong (`ufAdv`) and existential
  (`eufAdv`) unforgeability, and the split of `AuthScheme.ufAdv` into non-cross-role-replay
  unforgeability (`ufRoleAdv`, still granting `issue`/`verify` access to all roles under the same
  key), role separation (`roleSepAdv`), and binding (`bindAdv`), plus undischarged known-key
  tag-collision advantage (`collAdv`) and the three-way cross-key-aware (`ufAdv_le_split`) and
  same-key (`ufAdv_le_split_sameKey`) forgery splits.

## Headline results

The names below are the results a reader is pointed to. They are listed in the form used by
`headlineTheorems` in `scripts/CheckAxioms.lean`, so that the audit can check that each still
exists, is a theorem, and depends on the standard axioms only.

```
-- MoleSpec.Auth
`MoleSpec.Auth.law_invariant,
`MoleSpec.Auth.State.of_forged_verified_eq_false,
`MoleSpec.Auth.State.of_eufForged_verified_eq_false,
`MoleSpec.AuthScheme.ufAdv_le_ufRoleAdv_add_roleSepAdv,
`MoleSpec.AuthScheme.ufRoleAdv_le_ufAdv,
`MoleSpec.AuthScheme.roleSepAdv_le_ufAdv,
`MoleSpec.AuthScheme.bindAdv_le_ufAdv,
`MoleSpec.AuthScheme.eufAdv_le_ufAdv,
`MoleSpec.Auth.State.eq_of_collided_eq_false,
`MoleSpec.Auth.State.collided_issued_eq_false,
`MoleSpec.Auth.Forgery.split_cases,
`MoleSpec.Auth.Forgery.split_cases_sameKey,
`MoleSpec.Auth.Forgery.exists_ne_of_rebindsAny,
`MoleSpec.AuthScheme.collAdv_nonneg,
`MoleSpec.AuthScheme.ufAdv_le_split,
`MoleSpec.AuthScheme.ufAdv_le_split_sameKey,
`MoleSpec.AuthScheme.freshAdv_le_ufAdv,
`MoleSpec.AuthScheme.freshKeyAdv_le_ufAdv,
`MoleSpec.AuthScheme.crossRoleAdv_le_ufAdv,
`MoleSpec.AuthScheme.rebindAdv_le_ufAdv,
`MoleSpec.AuthScheme.freshAdv_le_freshKeyAdv,
`MoleSpec.AuthScheme.roleSepAdv_le_crossRoleAdv,
`MoleSpec.AuthScheme.bindAdv_le_rebindAdv
```
-/
