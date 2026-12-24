import VersoManual
import MoleSpec.Auth
import MoleSpec.Deploy
import MoleSpec.Moderation.Defs
import MoleSpec.Book.Style

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean
open MoleSpec.Book.Style

open Cslib Cslib.Crypto Cslib.Probability
open MoleSpec
open MoleSpec.Deploy

#doc (Manual) "Authenticators and Deployments" =>
%%%
tag := "auth-deploy"
shortTitle := "Authenticators"
%%%

By {name}`Message.client_is_endpoint`, a Relying Party and a Moderator never exchange a protocol
message directly. Everything one tells the other is carried by the Client in one of three values:
a *spend context*, a *receipt*, or a *refund context*. The Moderator Protocol leaves their
construction to the deployment and names three options: a MAC under a shared key, a digital
signature, or an identifier looked up out of band.

This chapter presents {module}`MoleSpec.Auth` and {module}`MoleSpec.Deploy`. First it captures
all three options in one abstract interface, {name}`AuthScheme`, defining both strong and
existential unforgeability, splitting strong unforgeability into non-cross-role-replay
unforgeability and role separation, and defining tag binding as a separate advantage. Next it
checks the Moderator Protocol's byte-level encodings,
exhibits cross-role collisions in the untagged format (minimal, realistic, empty-context, and
four-octet-length `U16`) alongside its fragile `U16` injectivity zone and domain-separated repair.
Finally it instantiates MACs (including deterministic MACs such as HMAC), shared-key and
asymmetric digital signatures, and out-of-band lookups, and reduces i.i.d. multi-key MACs and
signatures to single-key `cslib-frontier` forgery experiments.

::::scroll
:::table +header (align := left)
*
  * Role
  * Issuer → Verifier
  * Draft section
  * Wire input in `WireMsg`
*
  * `spendContext`
  * Relying Party → Moderator
  * Moderator `{#spend-context}`
  * `spend`, `maxTopUp`, `moderatorUrl`, `origin`, `nonce`
*
  * `receipt`
  * Moderator → Relying Party
  * Moderator `{#receipts}`
  * `spendContext`, `nullifier`
*
  * `refundContext`
  * Relying Party → Moderator
  * Moderator `{#refund-context}`
  * `amount`, `receipt`
:::
::::

# The abstract authenticator
%%%
tag := "auth-scheme"
%%%

The three roles, their draft anchors, and their issuers are recorded in {name}`AuthRole`.

{docstring MoleSpec.AuthRole}

{docstring MoleSpec.AuthRole.ref}

{docstring MoleSpec.AuthRole.issuer}

```lean
example : AuthRole.spendContext.issuer = .relyingParty :=
  rfl

example : AuthRole.receipt.issuer = .moderator := rfl

example : AuthRole.refundContext.ref.anchor =
    "refund-context" := rfl
```

An {name}`AuthScheme` is parameterized by key indices `I`, keys `K`, public parameters `P`,
authenticated values `V`, and tags `T`. A key index identifies one pairing of a Moderator with
one or more Relying Parties: injective assignment gives per-Relying-Party keys, while sharing an
index models Relying Parties on a shared platform. Both `issue` and `verify` may flip coins and
may inspect the oldest-first log of every {name}`Issued` record so far—ignored by MACs and
signatures, and the entire mechanism of an out-of-band lookup.

{docstring MoleSpec.Issued}

{docstring MoleSpec.AuthScheme}

{docstring MoleSpec.AuthScheme.Complete}

{docstring MoleSpec.AuthScheme.Deterministic}

# One game, five security advantages
%%%
tag := "auth-security"
%%%

Security of an {name}`AuthScheme` is defined by a single multi-key, adaptive-corruption
{name}`OracleGame`. The adversary receives the public parameters `P` (`Unit` for a MAC or lookup;
all verification keys for a signature scheme) and may adaptively issue tags, verify `(value, tag)`
pairs, and corrupt key indices to learn their keys.

{docstring MoleSpec.Auth.Query}

{docstring MoleSpec.Auth.Forgery}

{docstring MoleSpec.Auth.Forgery.newValue}

{docstring MoleSpec.Auth.State}

{docstring MoleSpec.Auth.State.eufForged}

{docstring MoleSpec.Auth.State.Fresh}

Two design choices shape the game for protocol composition:

* *Forgeries are counted when verified, not in a final output.* A protocol verifies many values
  during a run, and the first accepted forgery can already break a session or refund invariant.
  Each {name}`Auth.Forgery` snapshots the log `before` it was accepted.
* *Strong and existential unforgeability live on the same run.* For {name}`AuthScheme.ufAdv`, tags
  are part of the record: accepting a _new_ tag for an _already-issued_ value under an uncorrupted
  key is a forgery (strong unforgeability, SUF-CMA), and {ref "auth-sig"}[Digital signatures]
  proves that tag-exact `ufAdv` cannot be weakened to existential unforgeability (EUF-CMA). For
  protocol goals that care only about the authenticated payload (such as payload-level S7 and
  nullifier-level S8 in {ref "moderation"}[The Moderation Protocol]), {name}`AuthScheme.eufAdv`
  counts only forgeries satisfying {name}`Auth.Forgery.newValue`, where the value itself was never
  previously issued under that key.

{docstring MoleSpec.Auth.State.of_forged_verified_eq_false}

{docstring MoleSpec.Auth.State.of_eufForged_verified_eq_false}

{docstring MoleSpec.Auth.game}

{docstring MoleSpec.Auth.law_invariant}

{docstring MoleSpec.AuthScheme.ufAdv}

{docstring MoleSpec.AuthScheme.eufAdv}

{docstring MoleSpec.AuthScheme.eufAdv_le_ufAdv}

## Splitting unforgeability by role and binding
%%%
tag := "auth-split"
%%%

When a deployment fails, knowing _which_ kind of forgery occurred pinpoints the fix. Three
advantages are evaluated on the exact same run of {name}`Auth.game` by inspecting
`a.forgeries`:

::::scroll
:::table +header (align := left)
*
  * Advantage
  * Predicate on a forgery `f`
  * Meaning
  * Typical failure
*
  * {name}`AuthScheme.ufRoleAdv`
  * `!crossesRoles role f`
  * Tag was not previously issued under the same key for a different role.
  * Weak MAC, or malleable signature ({name}`Sig.pad`).
*
  * {name}`AuthScheme.roleSepAdv`
  * `crossesRoles role f`
  * Tag was previously issued under the same key for a _different_ role.
  * Shared key or table with untagged {name}`draftEnc`.
*
  * {name}`AuthScheme.bindAdv`
  * `rebinds role f`
  * Tag was previously issued under the same key for _another_ value of the _same_ role.
  * Non-injective encoding within one role (e.g., missing length prefix).
:::
::::

{docstring MoleSpec.Auth.Forgery.crossesRoles}

{docstring MoleSpec.Auth.Forgery.rebinds}

{docstring MoleSpec.AuthScheme.roleSepAdv}

{docstring MoleSpec.AuthScheme.ufRoleAdv}

{docstring MoleSpec.AuthScheme.bindAdv}

Because every forgery either crosses roles or does not, {name}`AuthScheme.ufAdv` splits by a
union bound on the same adversary with no reduction and no extra queries. Each of the three is
likewise bounded above by `ufAdv`.

{docstring MoleSpec.AuthScheme.ufAdv_le_ufRoleAdv_add_roleSepAdv}

{docstring MoleSpec.AuthScheme.ufRoleAdv_le_ufAdv}

{docstring MoleSpec.AuthScheme.roleSepAdv_le_ufAdv}

{docstring MoleSpec.AuthScheme.bindAdv_le_ufAdv}

:::callout (kind := "note") (title := "Exact relationship among the three advantages")
{name}`AuthScheme.ufRoleAdv` and {name}`AuthScheme.roleSepAdv` partition individual forgeries by
whether the *forged tag itself* was earlier issued for another role. Because the adversary still
has both `issue` and `verify` access to all roles under the same key during the game, `ufRoleAdv`
excludes only exact-tag cross-role replays and is stronger than single-role-oracle unforgeability.
{name}`AuthScheme.bindAdv` is a separate diagnostic lens rather than a third disjoint summand: a
same-role rebinding whose tag was never issued for another role is also counted in `ufRoleAdv`,
and a tag issued for both another role and another value of the same role is counted in both
`roleSepAdv` and `bindAdv`.
:::

# Pulling back along an encoding
%%%
tag := "auth-comap"
%%%

Cryptographic primitives authenticate raw octet strings, while the protocol authenticates
structured messages. {name}`AuthScheme.comap` pulls an authenticator `S` for `W` back along an
encoding `enc : V → W`, mapping the recorded log through `Issued.map enc` as well.

{docstring MoleSpec.AuthScheme.comap}

{docstring MoleSpec.Auth.Adversary.comap}

{docstring MoleSpec.Auth.Adversary.isQueryBounded_comap}

When `enc` is injective, a record was issued if and only if its encoding was
({name}`Auth.State.map_verified`). A two-step perfect hop—representing the challenger's state by
`State.map enc` via {name}`OracleGame.eval_run_eq_of_represent`, then shifting `enc` into the
adversary via {name}`OracleGame.eval_run_comap`—preserves both `ufAdv` and `eufAdv` *with
equality* and preserves the query budget `n` unchanged.

{docstring MoleSpec.AuthScheme.ufAdv_comap}

{docstring MoleSpec.AuthScheme.eufAdv_comap}

When `enc` is _not_ injective, the two-query adversary {name}`Auth.transplant` asks for a tag on
`x` and immediately verifies `y` against it. Against *any* complete underlying authenticator—even
an information-theoretically unforgeable one—it wins with probability `1`.

{docstring MoleSpec.Auth.transplant}

{docstring MoleSpec.Auth.isQueryBounded_transplant}

{docstring MoleSpec.AuthScheme.roleSepAdv_comap_eq_one}

{docstring MoleSpec.AuthScheme.bindAdv_comap_eq_one}

# Byte-level encodings and the 12-octet collision
%%%
tag := "auth-encoding"
%%%

The Moderator Protocol's co-located HMAC examples (`{#spend-context}`, `{#receipts}`,
`{#refund-context}`) authenticate three octet-string layouts using 4-octet big-endian amounts
(`I2OSP`) and length-prefixed fields, without a role label. {module}`MoleSpec.Deploy.Encoding`
transcribes them with 2-octet big-endian lengths as {name}`draftEnc` (and with 4-octet lengths as
{name}`draftEnc4`), alongside the domain-separated repair {name}`taggedEnc`.

::::scroll
:::table +header (align := left)
*
  * Role
  * {name}`draftEnc` (untagged)
  * {name}`taggedEnc` (domain-separated)
*
  * `spend`
  * `I2OSP(s,4) ‖ I2OSP(t,4) ‖ lp(url) ‖ lp(o) ‖ n`
  * `0x01 ‖ 0x00 ‖ I2OSP(s,4) ‖ I2OSP(t,4) ‖ lp(url) ‖ lp(o) ‖ lp(n)`
*
  * `receipt`
  * `lp(c) ‖ lp(nf)`
  * `0x02 ‖ 0x00 ‖ lp(c) ‖ lp(nf)`
*
  * `refund`
  * `I2OSP(a,4) ‖ lp(r)`
  * `0x03 ‖ 0x00 ‖ I2OSP(a,4) ‖ lp(r)`
:::
::::

{docstring MoleSpec.Deploy.U32}

{docstring MoleSpec.Deploy.Field}

{docstring MoleSpec.Deploy.i2osp}

{docstring MoleSpec.Deploy.lp}

{docstring MoleSpec.Deploy.lp4}

{docstring MoleSpec.Deploy.WireMsg}

{docstring MoleSpec.Deploy.WireMsg.IsU16Nonempty}

{docstring MoleSpec.Deploy.draftEnc}

{docstring MoleSpec.Deploy.draftEnc4}

Within any single role, {name}`draftEnc` parses unambiguously: amounts have fixed 4-octet width,
every variable-length field except the trailing nonce carries a 2-octet length prefix, and the
nonce is whatever remains. Across roles, however, nothing identifies which constructor produced
the bytes.

{draftEncFigure}

{docstring MoleSpec.Deploy.collidingSpend}

{docstring MoleSpec.Deploy.collidingRefund}

{docstring MoleSpec.Deploy.draftEnc_collision}

{docstring MoleSpec.Deploy.draftEnc_not_injective}

The 12-octet example is not an artifact of empty fields or zero amounts. Setting
`maxTopUp = L * 65536` for `L = 6 + |url| + |origin| + |nonce| < 65536` collides for _every_
amount, URL, origin, and nonce ({name}`draftEnc_spend_refund_collision`). Instantiating it with
`spend = refund = 2`, the draft's 54-octet `https://` Moderator URL, 22-octet `https://` origin,
and a 32-octet nonce gives `maxTopUp = 114 * 65536 = 7471104`
({name}`draftEnc_realistic_collision`). Even with 16-bit amounts, an empty `spendContext` collides
`.receipt [] [0, 0]` with `.refund 2 []` ({name}`draftEnc_empty_ctx_collision`), and choosing
4-octet `len(...)` prefixes produces a realistic `U16` collision with `spend = refund = 2` and
`maxTopUp = 116` ({name}`draftEnc4_u16_collision`). In each spend-versus-refund collision, the
receipt field is crafted bytes rather than a live `input || HMAC(k, input)` receipt.

Conversely, when `len(...)` is 2 octets, every amount fits in `U16`, and every receipt has a
non-empty `spendContext` ({name}`WireMsg.IsU16Nonempty`), {name}`draftEnc` _is_ injective across
all three roles ({name}`draftEnc_injective_of_u16`) because `I2OSP(·, 4)` pads every `U16` amount
with two leading zero octets.

{docstring MoleSpec.Deploy.draftEnc_spend_refund_collision}

{docstring MoleSpec.Deploy.realisticCollidingSpend}

{docstring MoleSpec.Deploy.realisticCollidingRefund}

{docstring MoleSpec.Deploy.draftEnc_realistic_collision}

{docstring MoleSpec.Deploy.draftEnc_empty_ctx_collision}

{docstring MoleSpec.Deploy.collidingSpend4}

{docstring MoleSpec.Deploy.collidingRefund4}

{docstring MoleSpec.Deploy.draftEnc4_u16_collision}

{docstring MoleSpec.Deploy.draftEnc_injective_of_role}

{docstring MoleSpec.Deploy.draftEnc_injective_of_u16}

{docstring MoleSpec.Deploy.role_draftEnc_injective}

{docstring MoleSpec.Deploy.roleSepAdv_comap_draftEnc}

{docstring MoleSpec.Deploy.roleSepAdv_comap_draftEnc_realistic}

## Repairing the encoding with domain separation
%%%
tag := "auth-tagged-enc"
%%%

Following the pattern of `DeriveRedemptionContext` in the Moderator Protocol's `Issuance`
section, {name}`taggedEnc` prepends a distinct 1-octet {name}`roleOctet` (`1`, `2`, or `3`) and a
`0x00` separator (rather than `DeriveRedemptionContext`'s ASCII label), and also length-prefixes
the trailing nonce in {name}`taggedBody`. Reading octet `0` recovers the role; splitting off
fixed-width amounts and length-prefixed fields recovers every argument.

{docstring MoleSpec.Deploy.roleOctet}

{docstring MoleSpec.Deploy.taggedEnc}

{docstring MoleSpec.Deploy.taggedEnc_injective}

Lean checks the exact 12 colliding octets and the `taggedEnc` separation directly by computation:

```lean
example : draftEnc collidingSpend =
    [0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0] := by
  decide

example : draftEnc collidingSpend =
    draftEnc collidingRefund :=
  draftEnc_collision.2.2

example : (taggedEnc collidingSpend).take 2 = [1, 0] ∧
    (taggedEnc collidingSpend).length = 16 := by
  decide

example : (taggedEnc collidingRefund).take 2 = [3, 0] ∧
    (taggedEnc collidingRefund).length = 14 := by
  decide

example : taggedEnc collidingSpend ≠
    taggedEnc collidingRefund := by
  decide
```

:::callout (kind := "scope") (title := "Width of len, amounts, and domain labels")
* *Unspecified length width:* the draft's HMAC examples write `len(...)` without fixing its octet
  width. {name}`draftEnc` uses 2-octet {name}`lp` (matching `DeriveRedemptionContext`), while
  {name}`draftEnc4` uses 4-octet {name}`lp4` and collides even on `U16` amounts with
  `maxTopUp = 116` ({name}`draftEnc4_u16_collision`).
* *Fragile `U16` injectivity:* under 2-octet `lp`, {name}`draftEnc_injective_of_u16` rules out
  cross-role collisions only when all amounts are `< 2 ^ 16` and `spendContext` is non-empty.
  Spend-versus-refund collisions start at `maxTopUp ≥ 6 * 2 ^ 16` (and receipt collisions exist for
  `spend` or `amount ≥ 2 ^ 16 + 1`), while an empty `spendContext` triggers
  {name}`draftEnc_empty_ctx_collision`. Because {name}`Moderation.SpendParams` uses 16-bit
  amounts—and because `ConfusesSpendWithRefund` must also match the live, key-dependent receipt tag
  across all keys—the protocol-level role-confusion attack in
  {ref "moderation-necessity-auth"}[Moderation] is an abstract `AuthScheme` separation rather than
  a `draftEnc` instantiation over a key-dependent MAC (even with `U32` amounts).
* *Amount width vs. `balance_width`:* {name}`CredentialKey.WellFormed` allows `balance_width` in
  `1..64`
  bits, whereas the draft's HMAC examples encode amounts with 4-octet `I2OSP(·, 4)` (`U32`).
* *Label format:* {name}`taggedEnc` uses a single-octet {name}`roleOctet` plus `0x00`; an ASCII
  label (as in `DeriveRedemptionContext`) works by the same prefix-free argument once finalized.
:::

# Concrete deployments
%%%
tag := "auth-deployments"
%%%

{module}`MoleSpec.Deploy.Instances` builds all three deployment families mentioned by the
Moderator Protocol. It defines concrete, multi-key, adaptive-corruption {name}`Mac` and
{name}`Sig` structures over arbitrary message types and an arbitrary key generator `keyGen` (which
must sample independent keys across indices for `sufAdv` to be small; otherwise corrupting one
index breaks another). When keys are drawn independently over `Fin N`,
{ref "auth-multikey"}[Single-key reductions] discharges both to `cslib-frontier`'s single-key
forgery experiments without Turing-machine wrappers in the exported interface.

::::scroll
:::table +header (align := left)
*
  * Deployment
  * Keys / table
  * Encoding
  * Security result
  * Query budget
*
  * {name}`macDraft`
  * 1 MAC key / index
  * {name}`draftEnc`
  * {badge "attack"}[roleSepAdv = 1] {name}`macDraft_roleSepAdv`
  * 2 (attack)
*
  * {name}`macTagged`
  * 1 MAC key / index
  * {name}`taggedEnc`
  * {badge "proved"}[= sufAdv] {name}`macTagged_ufAdv`
  * `n`
*
  * {name}`macPerRole`
  * 3 MAC keys / index
  * {name}`draftEnc`
  * {badge "proved"}[= sufAdv] {name}`macPerRole_ufAdv_eq_sufAdv`
  * `3 * n`
*
  * {name}`sigTagged`
  * 1 `(SK, VK)` / index
  * {name}`taggedEnc`
  * {badge "proved"}[= sufAdv] {name}`sig_suf_ufAdv`;
    {badge "proved"}[= eufAdv] {name}`sig_euf_eufAdv`
  * `n`
*
  * {name}`sigAsym`
  * 2 `(SK, VK)` / index (RP, Mod)
  * {name}`taggedEnc`
  * {badge "proved"}[= sufAdv] {name}`sigAsym_ufAdv_eq_sufAdv`
  * `2 * n`
*
  * `sigTagged sig.pad`
  * 1 `(SK, VK)` / index
  * {name}`taggedEnc`
  * {badge "attack"}[ufAdv = 1] {name}`sigTagged_malleable_ufAdv`
  * 2 (attack)
*
  * {name}`lookup`
  * Per-role table / index (no key)
  * typed `V`
  * {badge "zero"}[ufAdv = 0] {name}`lookup_ufAdv`
  * any
*
  * {name}`lookupBytes`
  * 1 shared byte table / index
  * {name}`draftEnc`
  * {badge "attack"}[roleSepAdv = 1] (`ufRole = bind = 0`)
  * 2 (attack)
:::
::::

## MACs (such as HMAC)
%%%
tag := "auth-mac"
%%%

A {name}`Mac` allows randomized tagging and deterministic verification. Deterministic MACs such
as HMAC—where verification recomputes the tag and compares for equality—are built with
{name}`Mac.ofDet`. They are automatically complete and deterministic, and their existential and
strong unforgeability coincide ({name}`Mac.ofDet_eufAdv_eq_sufAdv`) because each message has a
unique valid tag.

{docstring MoleSpec.Deploy.Mac}

{docstring MoleSpec.Deploy.Mac.ofDet}

{docstring MoleSpec.Deploy.Mac.complete_ofDet}

{docstring MoleSpec.Deploy.Mac.deterministic_ofDet}

{docstring MoleSpec.Deploy.Mac.sufAdv}

{docstring MoleSpec.Deploy.Mac.eufAdv}

{docstring MoleSpec.Deploy.Mac.ofDet_eufAdv_eq_sufAdv}

There are two sound ways to deploy a MAC and one broken way:

* *Shared key, untagged ({name}`macDraft`):* fails role separation—and therefore `ufAdv`—with
  probability `1` for _every_ complete MAC (given any key index `i : I`, on full `U32` `WireMsg`),
  without breaking the MAC at all.
* *Shared key, tagged ({name}`macTagged`):* exact equality with `mac.sufAdv`, at `1×` query cost.
* *Per-role keys, untagged ({name}`macPerRole`):* also safe when `keyGen` samples independent keys
  per `(i, role)`. Because `draftEnc` is injective
  within each role ({name}`role_draftEnc_injective`), giving each role its own key separates the
  roles. {name}`Mac.uncurryAdversary` reduces `mac.perRole` over `I` to `mac` over
  `I × AuthRole`, turning each `issue` or `verify` into `1` query and each `corrupt` into `3`
  queries (one per role key), for a `3 * n` total budget.

{docstring MoleSpec.Deploy.macTagged}

{docstring MoleSpec.Deploy.macTagged_ufAdv}

{docstring MoleSpec.Deploy.macDraft}

{docstring MoleSpec.Deploy.macDraft_roleSepAdv}

{docstring MoleSpec.Deploy.macDraft_roleSepAdv_realistic}

{docstring MoleSpec.Deploy.macDraft_ufAdv}

{docstring MoleSpec.Deploy.Mac.perRole}

{docstring MoleSpec.Deploy.Mac.isQueryBounded_uncurryAdversary}

{docstring MoleSpec.Deploy.Mac.perRole_sufAdv}

{docstring MoleSpec.Deploy.macPerRole}

{docstring MoleSpec.Deploy.macPerRole_ufAdv}

{docstring MoleSpec.Deploy.macPerRole_ufAdv_eq_sufAdv}

For any deterministic HMAC-style function `hmac`, switching from {name}`macDraft` to
{name}`macTagged` turns a guaranteed role-confusion forgery into an exact reduction to
`sufAdv`:

```lean
example {I K T : Type} [DecidableEq I] [DecidableEq T]
    (hmac : K → OctetString → T)
    (keyGen : ProbComp (I → K)) (i : I) :
    (macDraft (Mac.ofDet hmac) keyGen).roleSepAdv
      WireMsg.role
      (Auth.transplant i collidingSpend collidingRefund) =
      1 :=
  macDraft_roleSepAdv (Mac.complete_ofDet hmac) keyGen i

example {I K T β : Type} [DecidableEq I] [DecidableEq T]
    (hmac : K → OctetString → T)
    (keyGen : ProbComp (I → K))
    (A : Auth.Adversary I K Unit WireMsg T β) :
    (macTagged (Mac.ofDet hmac) keyGen).ufAdv A =
      (Mac.ofDet hmac).sufAdv keyGen
        (A.comap taggedEnc) :=
  macTagged_ufAdv (Mac.ofDet hmac) keyGen A
```

## Digital signatures: SUF-CMA, EUF-CMA, and asymmetric keys
%%%
tag := "auth-sig"
%%%

A {name}`Sig` exposes all verification keys `I → VK` as public parameters and verifies tags
deterministically. Under {name}`taggedEnc`, {name}`sigTagged` preserves both strong
unforgeability ({name}`sig_suf_ufAdv`) and existential unforgeability ({name}`sig_euf_eufAdv`)
with exact equality.

{docstring MoleSpec.Deploy.Sig}

{docstring MoleSpec.Deploy.Sig.sufAdv}

{docstring MoleSpec.Deploy.Sig.eufAdv}

{docstring MoleSpec.Deploy.Sig.eufAdv_le_sufAdv}

{docstring MoleSpec.Deploy.sigTagged}

{docstring MoleSpec.Deploy.sig_suf_ufAdv}

{docstring MoleSpec.Deploy.sig_euf_eufAdv}

To see why *existential* unforgeability ({name}`Sig.eufAdv`, EUF-CMA) is not enough for tag-exact
`ufAdv`, {name}`Sig.pad` appends one trailing `false` bit to every signature and ignores it on
verification. Stripping that bit via {name}`Sig.unpadAdversary` leaves `eufAdv` and the query
budget _completely unchanged_ ({name}`Sig.pad_eufAdv`). Yet for any complete `sig` and key index
`i`, the two-query adversary {name}`maul` signs any message, flips the trailing bit, and wins
`ufAdv` with probability `1`—even when
wrapped in {name}`taggedEnc`. (For instance, in practice, non-canonical ECDSA signatures allow
`(r, s) ↦ (r, -s mod n)` unless low-`s` normalization is enforced.) Payload-only properties that
reduce to `eufAdv` remain unaffected by `Sig.pad`.

{docstring MoleSpec.Deploy.Sig.pad}

{docstring MoleSpec.Deploy.Sig.isQueryBounded_unpadAdversary}

{docstring MoleSpec.Deploy.Sig.pad_eufAdv}

{docstring MoleSpec.Deploy.maul}

{docstring MoleSpec.Deploy.isQueryBounded_maul}

{docstring MoleSpec.Deploy.sig_malleable_ufAdv}

{docstring MoleSpec.Deploy.sigTagged_malleable_ufAdv}

In an asymmetric deployment, the Relying Party and Moderator hold separate signing key pairs.
{name}`AuthIssuer` indexes those two issuers, {name}`Sig.perIssuerAuth` gives each index `i : I`
one key pair per issuer, and {name}`sigAsym` routes each {name}`WireMsg` to
`AuthIssuer.ofRole x.role` while still applying {name}`taggedEnc`—needed because the Relying Party
signs _both_ `spendContext` and `refundContext`. Uncurrying turns each `corrupt` into `2` queries
(one per issuer key pair), giving a `2 * n` query budget.

{docstring MoleSpec.Deploy.AuthIssuer}

{docstring MoleSpec.Deploy.AuthIssuer.ofRole}

{docstring MoleSpec.Deploy.Sig.perIssuerAuth}

{docstring MoleSpec.Deploy.Sig.isQueryBounded_uncurryIssuerAdversary}

{docstring MoleSpec.Deploy.Sig.perIssuerAuth_ufAdv}

{docstring MoleSpec.Deploy.sigAsym}

{docstring MoleSpec.Deploy.sigAsym_complete}

{docstring MoleSpec.Deploy.sigAsym_ufAdv_eq_sufAdv}

:::callout (kind := "note") (title := "Key-sharing and corruption scope in sigTagged and sigAsym")
In {name}`sigTagged` (via {name}`Sig.auth`), each key index `i : I` holds one `(SK, VK)` pair
shared across all three roles. {name}`sigAsym` splits the Relying Party and Moderator signing keys
at each index `i`, but two limits remain: `corrupt i` in {name}`Auth.game` still reveals *both*
key pairs for `i` (so a corrupted Relying Party is conservatively modeled as learning its index's
Moderator signing key too), and `sigAsym` assigns a separate Moderator key pair per index `i`
rather than a single Moderator signing key shared across distinct Relying Party indices `i₁ ≠ i₂`.
In addition, `sigAsym` does not yet have a dedicated `eufAdv` equality lemma (only `ufAdv`).
:::

## Out-of-band lookups
%%%
tag := "auth-lookup"
%%%

When a Relying Party and Moderator coordinate through an out-of-band table, {name}`lookup`
issues the current log length as an identifier and verifies by checking membership of
`⟨i, v, t⟩` in the log. There are no secret keys (`K = Unit`). Because the stored value `v`
retains its role, this represents a separate table per role, and `ufAdv` is identically `0`
against every adversary, regardless of query count or corruptions. (Note that `log.length` is a
global sequential counter across all indices and roles, suitable for modeling unforgeability only;
a real deployment must choose opaque, unpredictable identifiers so callers cannot observe global
issuance volume or link events across sessions.)

{docstring MoleSpec.Deploy.lookup}

{docstring MoleSpec.Deploy.lookup_ufAdv}

If instead the deployment stores untagged {name}`draftEnc` octet strings in *one shared table*
({name}`lookupBytes`), the same 12-octet collision breaks role separation with probability `1`.
Remarkably, because {name}`draftEnc` is injective within each role and issued identifiers are
strictly increasing, `lookupBytes` still achieves `ufRoleAdv = 0` and `bindAdv = 0`—a clean,
unconditional separation showing that role separation is not implied by non-cross-role-replay
unforgeability and binding.

{docstring MoleSpec.Deploy.lookupBytes}

{docstring MoleSpec.Deploy.lookupBytes_roleSepAdv}

{docstring MoleSpec.Deploy.lookup_comap_ufRoleAdv}

{docstring MoleSpec.Deploy.lookup_comap_bindAdv}

{docstring MoleSpec.Deploy.lookupBytes_ufRoleAdv}

{docstring MoleSpec.Deploy.lookupBytes_bindAdv}

## Single-key reductions to `cslib-frontier`
%%%
tag := "auth-multikey"
%%%

{module}`MoleSpec.Deploy.MultiKey` discharges multi-key, adaptive-corruption {name}`Mac.sufAdv`
and {name}`Sig.sufAdv` over `Fin N` whenever keys are sampled independently and identically via
`OracleComp.replicateFin`. Both reductions are computable and keep the exported interface free of
Turing-machine modules (all `Computability` dependencies are private transitive imports inside
`cslib-frontier`: Turing-machine modules via `VerificationQueries`'s `GameHop`, and
`Computability.Interactive` via `Forgery`).

Each reduction guesses a target slot `slot : Fin N` uniformly (returning immediately when `N = 0`),
samples a full local tuple `localKeys : Fin N → K` for all other slots—reusing `localKeys slot` as
the abort fallback so no `Inhabited K` assumption is needed (only `[Inhabited T]`, plus
`[Inhabited W]` where a fallback message is returned)—and forwards only `slot` to the single-key
challenger. On `corrupt slot`, it stops forwarding and returns local defaults, because
{name}`Auth.State.verified` never records a forgery on `slot` after `slot` is corrupted. For
signatures, the
reduction verifies `slot` locally using the public key `vk` (no verification-query loss) and also
stops forwarding at the first fresh valid pair `(w, t)` so no later signing query can invalidate
its freshness.

::::scroll
:::table +header (align := left)
*
  * Source
  * Theorem
  * Single-key target
  * Loss
  * Queries (from `q`)
*
  * `Mac.sufAdv`
  * {name}`Mac.sufAdv_le_vqForge`
  * `vqForgeExperiment`
  * `N`
  * `≤ q`
*
  * `Mac.sufAdv`
  * {name}`Mac.sufAdv_le_forge`
  * `forgeExperiment` (`freshPair`)
  * `N * Q_v`
  * see note
*
  * `Sig.sufAdv`
  * {name}`Sig.sufAdv_le_sufCma`
  * `sufCmaExperiment`
  * `N`
  * `≤ q`
*
  * {name}`macTagged`
  * {name}`macTagged_ufAdv_le_vqForge`
  * `vqForgeExperiment`
  * `N`
  * `≤ q` (via `comap`)
*
  * {name}`macPerRole`
  * {name}`macPerRole_ufAdv_le_vqForge`
  * `vqForgeExperiment`
  * `3 * N`
  * `≤ 3 * q`
*
  * {name}`sigTagged`
  * {name}`sigTagged_ufAdv_le_sufCma`
  * `sufCmaExperiment`
  * `N`
  * `≤ q` (via `comap`)
*
  * {name}`sigAsym`
  * {name}`sigAsym_ufAdv_le_sufCma`
  * `sufCmaExperiment`
  * `2 * N`
  * `≤ 2 * q`
:::
::::

Reindexing lemmas transport `Fin N × AuthRole` and `Fin N × AuthIssuer` to `Fin (3 * N)` and
`Fin (2 * N)` along equivalences with no loss in advantage or query budget. For `macTagged` and
`sigTagged`, the `≤ q` bound composes `Auth.Adversary.isQueryBounded_comap` with
`isQueryBounded_toVqForger` or `isQueryBounded_toSufForger`.

{docstring MoleSpec.Deploy.Mac.isQueryBounded_reindexAdversary}

{docstring MoleSpec.Deploy.Mac.sufAdv_reindex}

{docstring MoleSpec.Deploy.Sig.isQueryBounded_reindexAdversary}

{docstring MoleSpec.Deploy.Sig.sufAdv_reindex}

For MACs, {name}`Mac.sufAdv_le_vqForge` targets `vqForgeExperiment` (signing plus verification
queries), {name}`Mac.sufAdv_le_forge` removes verification queries for any complete MAC, and
{name}`Mac.ofDet_vqForge_eq_freshMessage` matches strong `freshPair` to existential
`freshMessage` for deterministic MACs such as HMAC.

{docstring MoleSpec.Deploy.Mac.toVqForger}

{docstring MoleSpec.Deploy.Mac.isQueryBounded_toVqForger}

{docstring MoleSpec.Deploy.Mac.sufAdv_le_vqForge}

{docstring MoleSpec.Deploy.Mac.sufAdv_le_forge}

{docstring MoleSpec.Deploy.Mac.ofDet_vqForge_eq_freshMessage}

For signatures, {name}`Sig.toScheme` and {name}`Sig.ofScheme` convert between {name}`Sig` and
`Cslib.Crypto.Signature.Scheme`, and {name}`Sig.toSufForger` gives a factor-`N` reduction to
`sufCmaExperiment`.

{docstring MoleSpec.Deploy.Sig.toScheme}

{docstring MoleSpec.Deploy.Sig.ofScheme}

{docstring MoleSpec.Deploy.Sig.toSufForger}

{docstring MoleSpec.Deploy.Sig.isQueryBounded_toSufForger}

{docstring MoleSpec.Deploy.Sig.sufAdv_le_sufCma}

{docstring MoleSpec.Deploy.Sig.ofScheme_sufAdv_le_sufCma}

Combining reindexing with the four concrete deployments yields the end-to-end single-key bounds
over `WireMsg`, using {name}`iidPerRoleKeyGen` (`3 * N` draws) and {name}`iidPerIssuerKeyGen`
(`2 * N` draws).

{docstring MoleSpec.Deploy.iidPerRoleKeyGen}

{docstring MoleSpec.Deploy.iidPerIssuerKeyGen}

{docstring MoleSpec.Deploy.macTagged_ufAdv_le_vqForge}

{docstring MoleSpec.Deploy.isQueryBounded_macPerRoleVqForger}

{docstring MoleSpec.Deploy.macPerRole_ufAdv_le_vqForge}

{docstring MoleSpec.Deploy.sigTagged_ufAdv_le_sufCma}

{docstring MoleSpec.Deploy.isQueryBounded_sigAsymSufForger}

{docstring MoleSpec.Deploy.sigAsym_ufAdv_le_sufCma}

:::callout (kind := "note") (title := "Tightness and scope of the single-key bounds")
* *Total-query `Q_v` in `Mac.sufAdv_le_forge`:* `Q_v` is a bound on `A`'s _total_ queries (`issue`,
  `verify`, and `corrupt`), not verification queries alone, and `MultiKey` does not wrap a
  composed `IsQueryBounded` lemma for the resulting `vqToForger` adversary (in `cslib-frontier`,
  `isQueryBounded_vqToForgerOn` bounds it by the signing-query count).
* *Loose `3 * q` and `2 * q` bounds:* `isQueryBounded_macPerRoleVqForger` and
  `isQueryBounded_sigAsymSufForger` are sound, though loose by factors of `3` and `2` because
  uncurrying counts each `corrupt` as `3` or `2` queries even though `corrupt` makes zero external
  queries to the single-key challenger.
* *No single-key `eufCmaExperiment` bridge yet:* `MultiKey` reduces `Sig.sufAdv`, not
  {name}`Sig.eufAdv`, so payload-level bounds such as `sig_euf_eufAdv` and
  `WireCodec.S7_payload_sigTagged_le` currently stop at multi-key `Sig.eufAdv`.
:::
