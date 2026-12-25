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
all three options in one abstract interface, {name}`AuthScheme`, defining strong and existential
unforgeability, two-way and three-way forgery splits (same-key and cross-key), and known-key
issued-tag collision resistance ({name}`AuthScheme.collAdv`). Next it checks the Moderator
Protocol's byte-level encodings, exhibits cross-role collisions in the untagged format (minimal,
realistic, empty-context, and four-octet-length `U16`) alongside its fragile `U16` injectivity zone
and domain-separated repairs (single-octet {name}`taggedEnc` and proposed, non-normative ASCII
{name}`asciiTaggedEnc`), plus the additive byte-level encodings for the proposed 32-octet
`presentation_binding` (`credPresentationInput`, `endorsePresentationInput`, `receiptFields`,
`receiptMacInput`, and {name}`PresWireMsg`). Finally it instantiates MACs (including deterministic MACs such as HMAC),
shared-key, asymmetric, and per-role digital signatures (plus general signature mauling), and
counter-based and generator-based out-of-band lookups, and reduces i.i.d. multi-key MACs and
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

# One game, shared security advantages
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

## Known-key tag collisions (`collAdv`)
%%%
tag := "auth-coll"
%%%

Besides forgery at verification time, {name}`Auth.State.collided` checks whether any two entries in
the issuance log `a.log` share a tag while differing in key index or authenticated value. The
resulting advantage {name}`AuthScheme.collAdv` underpins `(ctx, nf)`-keyed replay bounds
(`S8_ctx_game_le`, `S8_global_ctx_game_le`) and the opaque-receipt bridge
(`WireCodec.opaque_ufAdv_le`) in {ref "moderation"}[The Moderation Protocol].

{docstring MoleSpec.Auth.State.collided}

{docstring MoleSpec.Auth.State.eq_of_collided_eq_false}

{docstring MoleSpec.Auth.State.collided_issued_eq_false}

{docstring MoleSpec.AuthScheme.collAdv}

{docstring MoleSpec.AuthScheme.collAdv_nonneg}

:::callout (kind := "caution") (title := "collAdv is a known-key collision assumption")
{name}`Auth.State.collided` scans _all_ of `a.log`, including records appended by `issue` (and
`Moderation.Query.forge`) under a _corrupted_ key after `corrupt` reveals `K`. Thus
{name}`AuthScheme.collAdv` is an undischarged *known-key* collision-resistance assumption, not
implied by PRF security or SUF-CMA. Once even a single key is corrupted, it is trivially broken
(`collAdv = 1`) for any _deterministic_ MAC lacking known-key collision resistance—such as CBC-MAC,
CMAC, polynomial MACs, or fixed-nonce GMAC (randomized MACs draw fresh randomness per `issue`, so
they do not fall to a deterministic collision alone). Even for HMAC-SHA-256, `collAdv` relies on
collision resistance of the full-width tag rather than PRF security, and truncating tags sharply
weakens it.
:::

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

To separate genuinely _fresh_ tags from replayed tags cleanly, {module}`MoleSpec.Auth` also defines
two three-way splits of {name}`AuthScheme.ufAdv` on the same run (with zero extra queries): a
same-key split over {name}`AuthRole` ({name}`AuthScheme.ufAdv_le_split_sameKey`, using
{name}`AuthScheme.freshKeyAdv`, `roleSepAdv`, and `bindAdv`) and a cross-key split over an
arbitrary decidable role type `ρ` ({name}`AuthScheme.ufAdv_le_split`, using
{name}`AuthScheme.freshAdv`, {name}`AuthScheme.crossRoleAdv`, and {name}`AuthScheme.rebindAdv`).
In the cross-key split, `rebindsAny` checks `role y.value = role f.record.value` across all prior
log entries; because a forgery satisfies `f.record ∉ f.before`,
{name}`Auth.Forgery.exists_ne_of_rebindsAny` guarantees
`y.key ≠ f.record.key ∨ y.value ≠ f.record.value`.

{docstring MoleSpec.Auth.Forgery.isFresh}

{docstring MoleSpec.Auth.Forgery.isFreshForKey}

{docstring MoleSpec.Auth.Forgery.crossesRolesAny}

{docstring MoleSpec.Auth.Forgery.rebindsAny}

{docstring MoleSpec.Auth.Forgery.split_cases}

{docstring MoleSpec.Auth.Forgery.split_cases_sameKey}

{docstring MoleSpec.Auth.Forgery.exists_ne_of_rebindsAny}

{docstring MoleSpec.AuthScheme.freshAdv}

{docstring MoleSpec.AuthScheme.freshKeyAdv}

{docstring MoleSpec.AuthScheme.crossRoleAdv}

{docstring MoleSpec.AuthScheme.rebindAdv}

{docstring MoleSpec.AuthScheme.ufAdv_le_split}

{docstring MoleSpec.AuthScheme.ufAdv_le_split_sameKey}

{docstring MoleSpec.AuthScheme.freshAdv_le_ufAdv}

{docstring MoleSpec.AuthScheme.freshKeyAdv_le_ufAdv}

{docstring MoleSpec.AuthScheme.crossRoleAdv_le_ufAdv}

{docstring MoleSpec.AuthScheme.rebindAdv_le_ufAdv}

{docstring MoleSpec.AuthScheme.freshAdv_le_freshKeyAdv}

{docstring MoleSpec.AuthScheme.roleSepAdv_le_crossRoleAdv}

{docstring MoleSpec.AuthScheme.bindAdv_le_rebindAdv}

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
adversary via {name}`OracleGame.eval_run_comap`—preserves `ufAdv`, `eufAdv`, `collAdv`, and
`freshAdv` *with equality* and preserves the query budget `n` unchanged.

{docstring MoleSpec.AuthScheme.ufAdv_comap}

{docstring MoleSpec.AuthScheme.eufAdv_comap}

{docstring MoleSpec.AuthScheme.collAdv_comap}

{docstring MoleSpec.AuthScheme.freshAdv_comap}

Even when `enc` is _not_ injective, two exact pullback equalities still relate the encoded run to
the underlying `S`: {name}`AuthScheme.pr_forgedUnder_comap` measures forgeries whose _encoded_
value was never paired with that tag ({name}`Auth.State.forgedUnder`), and
{name}`AuthScheme.pr_collided_map_comap` measures collisions in `a.map enc`. Both are used by the
opaque-receipt bridge in {ref "moderation-bridge-opaque"}[Moderation], where receipts omit
plaintext `SpendParams`.

{docstring MoleSpec.Auth.State.forgedUnder}

{docstring MoleSpec.AuthScheme.pr_forgedUnder_comap}

{docstring MoleSpec.AuthScheme.pr_collided_map_comap}

When `enc` is _not_ injective, the two-query adversary {name}`Auth.transplant` asks for a tag on
`x` and immediately verifies `y` against it. Against *any* complete underlying authenticator—even
an information-theoretically unforgeable one—it wins with probability `1` for both the same-key
(`roleSepAdv`, `bindAdv`) and cross-key (`crossRoleAdv`, `rebindAdv`) advantages.

{docstring MoleSpec.Auth.transplant}

{docstring MoleSpec.Auth.isQueryBounded_transplant}

{docstring MoleSpec.AuthScheme.roleSepAdv_comap_eq_one}

{docstring MoleSpec.AuthScheme.bindAdv_comap_eq_one}

{docstring MoleSpec.AuthScheme.crossRoleAdv_comap_eq_one}

{docstring MoleSpec.AuthScheme.rebindAdv_comap_eq_one}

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

{docstring MoleSpec.Deploy.crossRoleAdv_comap_draftEnc}

{docstring MoleSpec.Deploy.crossRoleAdv_comap_draftEnc_realistic}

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

More generally, {name}`labeledEnc` prepends any injective, NUL-free role label followed by `0x00`
to any per-role-injective body encoding ({name}`labeledEnc_injective`). Instantiating it with the
*proposed, non-normative* ASCII labels {name}`asciiRoleLabel` (`"MOLE-Spend-Context-v1"`,
`"MOLE-Receipt-v1"`, `"MOLE-Refund-Context-v1"`) and {name}`draftEnc` yields
{name}`asciiTaggedEnc`, leaving the draft's per-role body layout intact (without length-prefixing
the trailing nonce, unlike `taggedEnc`).

{docstring MoleSpec.Deploy.labeledEnc}

{docstring MoleSpec.Deploy.labeledEnc_injective}

{docstring MoleSpec.Deploy.asciiRoleLabel}

{docstring MoleSpec.Deploy.asciiRoleLabel_injective}

{docstring MoleSpec.Deploy.asciiTaggedEnc}

{docstring MoleSpec.Deploy.asciiTaggedEnc_injective}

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
* *Label format (proposed, non-normative):* {name}`taggedEnc` uses a single-octet {name}`roleOctet`
  plus `0x00`, while {name}`asciiTaggedEnc` uses the proposed, non-normative {name}`asciiRoleLabel`
  strings plus `0x00` (matching `DeriveRedemptionContext`'s convention). Any other injective,
  NUL-free label assignment is covered by {name}`labeledEnc_injective` once finalized by the draft.
:::

## Presentation-binding digests and receipt encodings (proposed)
%%%
tag := "auth-pres-enc"
%%%

To model the proposed `presentation-binding` and `endorsement-binding` extensions without altering
{name}`WireMsg` (or `MoleSpec.Composed`), {module}`MoleSpec.Deploy.Encoding` adds the
32-octet `presentation_binding` parsers, the `challenge_digest` hash inputs for Credential spends
and non-issuance Endorsement presentations, the updated receipt encoding, and the additive
{name}`PresWireMsg` type:

```
cred_input    = "MOLE-Credential-Presentation-v1" || 0x00
                  || I2OSP(len(spend_context), 2) || spend_context
                  || presentation_binding
endorse_input = "MOLE-Endorsement-Presentation-v1" || 0x00
                  || redemption_context || presentation_binding
fields        = I2OSP(len(spend_context), 2) || spend_context
                  || I2OSP(len(nullifier), 2) || nullifier
                  || presentation_binding
receipt_mac   = "MOLE-Receipt-v1" || 0x00 || fields
receipt_wire  = fields || tag
```

Because `presentation_binding` is fixed at 32 octets ({name}`PresentationBinding`),
{name}`credPresentationInput` and {name}`receiptFields` are both injective and prefix-free
(`_append_inj`), and {name}`endorsePresentationInput` is injective even for arbitrary-length
`redemption_context` (and prefix-free for 16-octet `RedemptionContext` in
{name}`endorsePresentationInput16_append_inj`). Allowing a variable-length `presentation_binding`
breaks both ({name}`endorsePresentationInput_collision_varLen` and
{name}`receiptWire_collision_varPb`). Fallible {name}`credPresentationInput?` and
{name}`parsePresentationBinding` reject `spend_context` longer than 65,535 octets as well as
missing or non-32-octet `presentation_binding` values. Under {name}`presAsciiTaggedEnc`, `.receipt`
equals {name}`receiptMacInput` ({name}`presAsciiTaggedEnc_receipt`), and every `receiptMacInput` is
disjoint from every legacy {name}`asciiTaggedEnc` message ({name}`receiptMacInput_ne_asciiTaggedEnc`).
Both presentation-digest inputs are pairwise disjoint from each other, from
`"MOLE-Redemption-Issuance-v1"`, from `"MOLE-Endorsement-Redemption-Context-v1"`, and from all
`asciiRoleLabel`, `presAsciiTaggedEnc`, `taggedEnc`, and `presTaggedEnc` encodings.

{docstring MoleSpec.Deploy.labeled_ne_of_label_ne}

{docstring MoleSpec.Deploy.parseField}

{docstring MoleSpec.Deploy.parseField_eq_some_iff}

{docstring MoleSpec.Deploy.parseField_eq_none_iff}

{docstring MoleSpec.Deploy.parsePresentationBinding}

{docstring MoleSpec.Deploy.parsePresentationBinding_eq_some_iff}

{docstring MoleSpec.Deploy.parsePresentationBinding_eq_none_iff}

{docstring MoleSpec.Deploy.parsePresentationBinding_toList}

{docstring MoleSpec.Deploy.credPresentationInput}

{docstring MoleSpec.Deploy.credPresentationInput?}

{docstring MoleSpec.Deploy.credPresentationInput?_isSome_iff}

{docstring MoleSpec.Deploy.credPresentationInput?_rejects_oversized}

{docstring MoleSpec.Deploy.credPresentationInput?_rejects_missing_pb}

{docstring MoleSpec.Deploy.credPresentationInput?_rejects_bad_pb_len}

{docstring MoleSpec.Deploy.credPresentationInput_append_inj}

{docstring MoleSpec.Deploy.credPresentationInput_inj}

{docstring MoleSpec.Deploy.credPresentationInput_injective}

{docstring MoleSpec.Deploy.derivePresentationDigest}

{docstring MoleSpec.Deploy.endorsePresentationInput}

{docstring MoleSpec.Deploy.endorsePresentationInput16}

{docstring MoleSpec.Deploy.deriveEndorsementPresentationDigest}

{docstring MoleSpec.Deploy.endorsePresentationInput_inj}

{docstring MoleSpec.Deploy.endorsePresentationInput_injective}

{docstring MoleSpec.Deploy.endorsePresentationInput16_append_inj}

{docstring MoleSpec.Deploy.endorsePresentationInput16_injective}

{docstring MoleSpec.Deploy.endorsePresentationInput_collision_varLen}

{docstring MoleSpec.Deploy.redemptionIssuanceInput}

{docstring MoleSpec.Deploy.redemptionIssuanceInput_inj}

{docstring MoleSpec.Deploy.receiptFields}

{docstring MoleSpec.Deploy.receiptMacInput}

{docstring MoleSpec.Deploy.receiptWire}

{docstring MoleSpec.Deploy.receiptFields_append_inj}

{docstring MoleSpec.Deploy.receiptFields_inj}

{docstring MoleSpec.Deploy.receiptFields_injective}

{docstring MoleSpec.Deploy.receiptWire_inj}

{docstring MoleSpec.Deploy.receiptMacInput_append_inj}

{docstring MoleSpec.Deploy.receiptMacInput_injective}

{docstring MoleSpec.Deploy.receiptFields_ne_legacy}

{docstring MoleSpec.Deploy.receiptWire_collision_varPb}

{docstring MoleSpec.Deploy.PresWireMsg}

{docstring MoleSpec.Deploy.presDraftEnc}

{docstring MoleSpec.Deploy.presTaggedEnc}

{docstring MoleSpec.Deploy.presAsciiTaggedEnc}

{docstring MoleSpec.Deploy.presAsciiTaggedEnc_receipt}

{docstring MoleSpec.Deploy.presDraftEnc_injective_of_role}

{docstring MoleSpec.Deploy.presDraftEnc_injective_of_u16}

{docstring MoleSpec.Deploy.presDraftEnc_empty_ctx_collision}

{docstring MoleSpec.Deploy.presTaggedEnc_append_inj}

{docstring MoleSpec.Deploy.presTaggedEnc_injective}

{docstring MoleSpec.Deploy.presAsciiTaggedEnc_injective}

{docstring MoleSpec.Deploy.receiptMacInput_ne_asciiTaggedEnc}

{docstring MoleSpec.Deploy.credPresentationInput_ne_endorsePresentationInput}

{docstring MoleSpec.Deploy.credPresentationInput_ne_redemptionIssuanceInput}

{docstring MoleSpec.Deploy.endorsePresentationInput_ne_redemptionIssuanceInput}

{docstring MoleSpec.Deploy.credPresentationInput_ne_redemptionContext}

{docstring MoleSpec.Deploy.endorsePresentationInput_ne_redemptionContext}

{docstring MoleSpec.Deploy.credPresentationInput_ne_asciiRole}

{docstring MoleSpec.Deploy.endorsePresentationInput_ne_asciiRole}

{docstring MoleSpec.Deploy.credPresentationInput_ne_presAsciiTaggedEnc}

{docstring MoleSpec.Deploy.endorsePresentationInput_ne_presAsciiTaggedEnc}

{docstring MoleSpec.Deploy.credPresentationInput_ne_taggedEnc}

{docstring MoleSpec.Deploy.endorsePresentationInput_ne_taggedEnc}

{docstring MoleSpec.Deploy.credPresentationInput_ne_presTaggedEnc}

{docstring MoleSpec.Deploy.endorsePresentationInput_ne_presTaggedEnc}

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
  * {badge "proved"}[= sufAdv] {name}`macTagged_ufAdv` (also `collAdv`)
  * `n`
*
  * {name}`macAsciiTagged`
  * 1 MAC key / index
  * {name}`asciiTaggedEnc`
  * {badge "proved"}[= sufAdv] {name}`macAsciiTagged_ufAdv` (also `collAdv`)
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
  * {name}`sigAsciiTagged`
  * 1 `(SK, VK)` / index
  * {name}`asciiTaggedEnc`
  * {badge "proved"}[= sufAdv] {name}`sigAsciiTagged_ufAdv`;
    {badge "proved"}[= eufAdv] {name}`sigAsciiTagged_eufAdv`
  * `n`
*
  * {name}`sigAsym`
  * 2 `(SK, VK)` / index (RP, Mod)
  * {name}`taggedEnc`
  * {badge "proved"}[= sufAdv] {name}`sigAsym_ufAdv_eq_sufAdv`
  * `2 * n`
*
  * {name}`sigPerRole`
  * 3 `(SK, VK)` / index
  * {name}`draftEnc`
  * {badge "proved"}[= sufAdv] {name}`sigPerRole_ufAdv_eq_sufAdv`
  * `3 * n`
*
  * `sigTagged sig.pad` / {name}`maulWith`
  * 1 `(SK, VK)` / index
  * `taggedEnc` / `asciiTaggedEnc`
  * {badge "attack"}[ufAdv = 1] {name}`sigTagged_malleable_ufAdv`, {name}`sig_maul_ufAdv`
  * 2 (attack)
*
  * {name}`lookup`
  * Per-role table / index (no key)
  * typed `V` (`T = ℕ`)
  * {badge "zero"}[ufAdv = collAdv = 0] {name}`lookup_ufAdv`, {name}`lookup_collAdv`
  * any
*
  * {name}`lookupGen`
  * Per-role table / index (no key)
  * typed `V` (any `T`)
  * {badge "zero"}[ufAdv = 0] {name}`lookupGen_ufAdv`; `collAdv = 0` (`< q` fresh)
  * any / `≤ q`
*
  * {name}`lookupBytes`, {name}`lookupGenBytes`
  * 1 shared byte table / index
  * {name}`draftEnc`
  * {badge "attack"}[roleSepAdv = 1] (`ufRole = bind = 0` for `lookupBytes`)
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
* *Shared key, tagged ({name}`macTagged`, {name}`macAsciiTagged`):* exact equality with
  `mac.sufAdv` (and `collAdv` via {name}`AuthScheme.collAdv_comap`), at `1×` query cost. Note that
  {name}`macAsciiTagged` uses the proposed, non-normative {name}`asciiTaggedEnc` labels.
* *Per-role keys, untagged ({name}`macPerRole`):* also safe when `keyGen` samples independent keys
  per `(i, role)`. Because `draftEnc` is injective
  within each role ({name}`role_draftEnc_injective`), giving each role its own key separates the
  roles. {name}`Mac.uncurryAdversary` reduces `mac.perRole` over `I` to `mac` over
  `I × AuthRole`, turning each `issue` or `verify` into `1` query and each `corrupt` into `3`
  queries (one per role key), for a `3 * n` total budget.

{docstring MoleSpec.Deploy.macTagged}

{docstring MoleSpec.Deploy.macTagged_ufAdv}

{docstring MoleSpec.Deploy.macTagged_collAdv}

{docstring MoleSpec.Deploy.macAsciiTagged}

{docstring MoleSpec.Deploy.macAsciiTagged_ufAdv}

{docstring MoleSpec.Deploy.macAsciiTagged_collAdv}

{docstring MoleSpec.Deploy.macDraft}

{docstring MoleSpec.Deploy.macDraft_roleSepAdv}

{docstring MoleSpec.Deploy.macDraft_roleSepAdv_realistic}

{docstring MoleSpec.Deploy.macDraft_crossRoleAdv}

{docstring MoleSpec.Deploy.macDraft_crossRoleAdv_realistic}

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

{docstring MoleSpec.Deploy.sigTagged_collAdv}

{docstring MoleSpec.Deploy.sigAsciiTagged}

{docstring MoleSpec.Deploy.sigAsciiTagged_ufAdv}

{docstring MoleSpec.Deploy.sigAsciiTagged_eufAdv}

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

More generally, {name}`maulWith` (still `2` queries) applies _any_ tag transformation `f : T → T`
that preserves validity and satisfies `f t ≠ t` on every signature in the support of `sig.sign`
(modeling, for example, ECDSA `(r, s) ↦ (r, -s mod n)` directly without `Sig.pad`). It wins both
`ufAdv` and {name}`AuthScheme.freshAdv` with probability `1`, and breaks both {name}`sigTagged` and
{name}`sigAsciiTagged`.

{docstring MoleSpec.Deploy.maulWith}

{docstring MoleSpec.Deploy.isQueryBounded_maulWith}

{docstring MoleSpec.Deploy.sig_maul_ufAdv}

{docstring MoleSpec.Deploy.sig_maul_freshAdv}

{docstring MoleSpec.Deploy.sigTagged_maul_ufAdv}

{docstring MoleSpec.Deploy.sigAsciiTagged_maul_ufAdv}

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

Mirroring {name}`macPerRole`, {name}`Sig.perRoleAuth` and {name}`sigPerRole` assign three separate
signing key pairs per index `i : I` (one per {name}`AuthRole`), keeping untagged {name}`draftEnc`
safe at a `3 * n` uncurried query budget (each `corrupt` opens all three role key pairs).

{docstring MoleSpec.Deploy.Sig.perRoleAuth}

{docstring MoleSpec.Deploy.Sig.isQueryBounded_uncurryRoleAdversary}

{docstring MoleSpec.Deploy.Sig.perRoleAuth_ufAdv}

{docstring MoleSpec.Deploy.sigPerRole}

{docstring MoleSpec.Deploy.sigPerRole_complete}

{docstring MoleSpec.Deploy.sigPerRole_ufAdv}

{docstring MoleSpec.Deploy.sigPerRole_ufAdv_eq_sufAdv}

:::callout (kind := "note") (title := "Key-sharing and corruption scope in signature deployments")
In {name}`sigTagged` and {name}`sigAsciiTagged` (via {name}`Sig.auth`), each key index `i : I`
holds one `(SK, VK)` pair shared across all three roles. {name}`sigAsym` splits the Relying Party
and Moderator signing keys at each index `i`, and {name}`sigPerRole` splits all three roles, but
two limits remain: `corrupt i` in {name}`Auth.game` still reveals *all* key pairs for `i` (both
issuer pairs in `sigAsym`, all three role pairs in `sigPerRole`, so a corrupted Relying Party is
conservatively modeled as learning its index's Moderator signing key too), and both assign a
separate Moderator key pair per index `i` rather than a single Moderator signing key shared across
distinct Relying Party indices `i₁ ≠ i₂`. In addition, neither `sigAsym` nor `sigPerRole` has a
dedicated `eufAdv` equality lemma (only `ufAdv`), and `sigAsciiTagged` uses the proposed,
non-normative {name}`asciiTaggedEnc` labels.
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

{docstring MoleSpec.Deploy.lookup_collAdv}

If instead the deployment stores untagged {name}`draftEnc` octet strings in *one shared table*
({name}`lookupBytes`), the same 12-octet collision breaks role separation with probability `1`.
Remarkably, because {name}`draftEnc` is injective within each role and issued identifiers are
strictly increasing, `lookupBytes` still achieves `ufRoleAdv = 0` and `bindAdv = 0`—a clean,
unconditional separation showing that role separation is not implied by non-cross-role-replay
unforgeability and binding.

{docstring MoleSpec.Deploy.lookupBytes}

{docstring MoleSpec.Deploy.lookupBytes_roleSepAdv}

{docstring MoleSpec.Deploy.lookupBytes_roleSepAdv_realistic}

{docstring MoleSpec.Deploy.lookupBytes_crossRoleAdv}

{docstring MoleSpec.Deploy.lookup_comap_ufRoleAdv}

{docstring MoleSpec.Deploy.lookup_comap_bindAdv}

{docstring MoleSpec.Deploy.lookupBytes_ufRoleAdv}

{docstring MoleSpec.Deploy.lookupBytes_bindAdv}

To model opaque or finite-width lookup identifiers (such as 32-octet tokens in
{ref "moderation-bridge-inst"}[Moderation]), {name}`lookupGen` replaces the sequential `ℕ` counter
with an arbitrary randomized generator `gen : List T → ProbComp T` given the list of previously
issued tags. Completeness and `ufAdv = 0` hold unconditionally for every `gen` and every adversary.
By contrast, {name}`lookupGen_collAdv` is *query-bounded*: it requires `gen used` to stay outside
`used` whenever `used.length < q` and `A` to be `q`-query-bounded (so a finite tag type `T` can
satisfy freshness up to `q ≤ |T|`, whereas {name}`lookup_collAdv` is unbounded on infinite
`T = ℕ`). Storing untagged {name}`draftEnc` bytes in one shared table ({name}`lookupGenBytes`)
still gives `roleSepAdv = 1` and `crossRoleAdv = 1` on both the minimal and realistic collisions.

{docstring MoleSpec.Deploy.lookupGen}

{docstring MoleSpec.Deploy.lookupGen_complete}

{docstring MoleSpec.Deploy.lookupGen_ufAdv}

{docstring MoleSpec.Deploy.lookupGen_collAdv}

{docstring MoleSpec.Deploy.lookupGenBytes}

{docstring MoleSpec.Deploy.lookupGenBytes_roleSepAdv}

{docstring MoleSpec.Deploy.lookupGenBytes_roleSepAdv_realistic}

{docstring MoleSpec.Deploy.lookupGenBytes_crossRoleAdv}

{docstring MoleSpec.Deploy.lookupGenBytes_crossRoleAdv_realistic}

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
  * {name}`macAsciiTagged`
  * {name}`macAsciiTagged_ufAdv_le_vqForge`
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
  * {name}`sigAsciiTagged`
  * {name}`sigAsciiTagged_ufAdv_le_sufCma`
  * `sufCmaExperiment`
  * `N`
  * `≤ q` (via `comap`)
*
  * {name}`sigAsym`
  * {name}`sigAsym_ufAdv_le_sufCma`
  * `sufCmaExperiment`
  * `2 * N`
  * `≤ 2 * q`
*
  * {name}`sigPerRole`
  * {name}`sigPerRole_ufAdv_le_sufCma`
  * `sufCmaExperiment`
  * `3 * N`
  * `≤ 3 * q`
:::
::::

Reindexing lemmas transport `Fin N × AuthRole` and `Fin N × AuthIssuer` to `Fin (3 * N)` and
`Fin (2 * N)` along equivalences with no loss in advantage or query budget. For `macTagged`,
`macAsciiTagged`, `sigTagged`, and `sigAsciiTagged`, the `≤ q` bound composes
`Auth.Adversary.isQueryBounded_comap` with `isQueryBounded_toVqForger` or
`isQueryBounded_toSufForger`.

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

Combining reindexing with the seven concrete keyed deployments yields the end-to-end single-key
bounds over `WireMsg`, using {name}`iidPerRoleKeyGen` (`3 * N` draws) and
{name}`iidPerIssuerKeyGen` (`2 * N` draws). Note that {name}`macAsciiTagged_ufAdv_le_vqForge`
reduces to `vqForgeExperiment` (not `sufCmaExperiment`), while {name}`sigAsciiTagged` and
{name}`sigPerRole` reduce to `sufCmaExperiment`.

{docstring MoleSpec.Deploy.iidPerRoleKeyGen}

{docstring MoleSpec.Deploy.iidPerIssuerKeyGen}

{docstring MoleSpec.Deploy.macTagged_ufAdv_le_vqForge}

{docstring MoleSpec.Deploy.macAsciiTagged_ufAdv_le_vqForge}

{docstring MoleSpec.Deploy.isQueryBounded_macPerRoleVqForger}

{docstring MoleSpec.Deploy.macPerRole_ufAdv_le_vqForge}

{docstring MoleSpec.Deploy.sigTagged_ufAdv_le_sufCma}

{docstring MoleSpec.Deploy.sigAsciiTagged_ufAdv_le_sufCma}

{docstring MoleSpec.Deploy.isQueryBounded_sigAsymSufForger}

{docstring MoleSpec.Deploy.sigAsym_ufAdv_le_sufCma}

{docstring MoleSpec.Deploy.isQueryBounded_sigPerRoleSufForger}

{docstring MoleSpec.Deploy.sigPerRole_ufAdv_le_sufCma}

:::callout (kind := "note") (title := "Tightness and scope of the single-key bounds")
* *Total-query `Q_v` in `Mac.sufAdv_le_forge`:* `Q_v` is a bound on `A`'s _total_ queries (`issue`,
  `verify`, and `corrupt`), not verification queries alone, and `MultiKey` does not wrap a
  composed `IsQueryBounded` lemma for the resulting `vqToForger` adversary (in `cslib-frontier`,
  `isQueryBounded_vqToForgerOn` bounds it by the signing-query count).
* *Loose `3 * q` and `2 * q` bounds:* `isQueryBounded_macPerRoleVqForger`,
  `isQueryBounded_sigPerRoleSufForger`, and `isQueryBounded_sigAsymSufForger` are sound, though
  loose by factors of `3` and `2` because uncurrying counts each `corrupt` as `3` or `2` queries
  even though `corrupt` makes zero external queries to the single-key challenger.
* *Single-key `eufCmaExperiment` bridge:* `Deploy.MultiKey` itself reduces only `Sig.sufAdv`, not
  {name}`Sig.eufAdv`, so `sig_euf_eufAdv` and `sigAsciiTagged_eufAdv` (and
  `WireCodec.S7_payload_sigTagged_le`) are stated in terms of multi-key `Sig.eufAdv`. For i.i.d.
  `Fin N` keys, `RequestBinding.Sender.sig_eufAdv_le_eufCma` and `ofScheme_eufAdv_le_eufCma` in
  {ref "reqbind-instances"}[Request Binding] supply the matching factor-`N`, `q`-query reduction to
  single-key `eufCmaExperiment` (with adaptive corruption, no verification-query loss, and
  `[Inhabited W] [Inhabited T]`).
:::
