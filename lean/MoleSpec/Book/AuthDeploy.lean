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
all three options in one abstract interface, {name}`AuthScheme`, and splits its security into
within-role unforgeability, role separation, and binding. Next it checks the Moderator Protocol's
byte-level encodings and exhibits a 12-octet cross-role collision in the untagged format, along
with its domain-separated repair. Finally it instantiates MACs (including HMAC), digital
signatures, and out-of-band lookups.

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

# One game, three security properties
%%%
tag := "auth-security"
%%%

Security of an {name}`AuthScheme` is defined by a single multi-key, adaptive-corruption
{name}`OracleGame`. The adversary receives the public parameters `P` (empty for a MAC or lookup;
all verification keys for a signature scheme) and may adaptively issue tags, verify `(value, tag)`
pairs, and corrupt key indices to learn their keys.

{docstring MoleSpec.Auth.Query}

{docstring MoleSpec.Auth.Forgery}

{docstring MoleSpec.Auth.State}

{docstring MoleSpec.Auth.State.Fresh}

Two design choices shape the game for protocol composition:

* *Forgeries are counted when verified, not in a final output.* A protocol verifies many values
  during a run, and the first accepted forgery can already break a session or refund invariant.
  Each {name}`Auth.Forgery` snapshots the log `before` it was accepted.
* *Tags are part of the record.* Accepting a _new_ tag for an _already-issued_ value under an
  uncorrupted key is a forgery. This is *strong* unforgeability (SUF-CMA), and
  {ref "auth-sig"}[Digital signatures] proves it cannot be weakened to existential
  unforgeability.

{docstring MoleSpec.Auth.State.of_forged_verified_eq_false}

{docstring MoleSpec.Auth.game}

{docstring MoleSpec.Auth.law_invariant}

{docstring MoleSpec.AuthScheme.ufAdv}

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
whether the *forged tag itself* was earlier issued for another role; the adversary still has
`issue` access to all roles during the game. {name}`AuthScheme.bindAdv` is a separate diagnostic
lens rather than a third disjoint summand: a same-role rebinding whose tag was never issued for
another role is also counted in `ufRoleAdv`, and a tag issued for both another role and another
value of the same role is counted in both `roleSepAdv` and `bindAdv`.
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
adversary via {name}`OracleGame.eval_run_comap`—preserves `ufAdv` *with equality* and preserves
the query budget `n` unchanged.

{docstring MoleSpec.AuthScheme.ufAdv_comap}

When `enc` is _not_ injective, the two-query adversary {name}`Auth.transplant` asks for a tag on
`x` and immediately verifies `y` against it. Against *any* complete underlying authenticator—even
an information-theoretically unforgeable one—it wins with probability `1`.

{docstring MoleSpec.Auth.transplant}

{docstring MoleSpec.AuthScheme.roleSepAdv_comap_eq_one}

{docstring MoleSpec.AuthScheme.bindAdv_comap_eq_one}

# Byte-level encodings and the 12-octet collision
%%%
tag := "auth-encoding"
%%%

The Moderator Protocol's co-located HMAC examples (`{#spend-context}`, `{#receipts}`,
`{#refund-context}`) authenticate three octet-string layouts using 4-octet big-endian amounts
(`I2OSP`) and length-prefixed fields, without a role label. {module}`MoleSpec.Deploy.Encoding`
transcribes them with 2-octet big-endian lengths as {name}`draftEnc`, alongside the
domain-separated repair {name}`taggedEnc`.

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

{docstring MoleSpec.Deploy.WireMsg}

{docstring MoleSpec.Deploy.draftEnc}

Within any single role, {name}`draftEnc` parses unambiguously: amounts have fixed 4-octet width,
every variable-length field except the trailing nonce carries a 2-octet length prefix, and the
nonce is whatever remains. Across roles, however, nothing identifies which constructor produced
the bytes.

{draftEncFigure}

{docstring MoleSpec.Deploy.collidingSpend}

{docstring MoleSpec.Deploy.collidingRefund}

{docstring MoleSpec.Deploy.draftEnc_collision}

{docstring MoleSpec.Deploy.draftEnc_not_injective}

{docstring MoleSpec.Deploy.draftEnc_injective_of_role}

{docstring MoleSpec.Deploy.role_draftEnc_injective}

{docstring MoleSpec.Deploy.roleSepAdv_comap_draftEnc}

## Repairing the encoding with domain separation
%%%
tag := "auth-tagged-enc"
%%%

Following the pattern of `DeriveRedemptionContext` in the Moderator Protocol's `Issuance`
section, {name}`taggedEnc` prepends a distinct {name}`roleOctet` (`1`, `2`, or `3`) and a `0x00`
separator, and also length-prefixes the trailing nonce in {name}`taggedBody`. Reading octet `0`
recovers the role; splitting off fixed-width amounts and length-prefixed fields recovers every
argument.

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

:::callout (kind := "scope") (title := "Width of len and max_top_up")
Two details separate {name}`draftEnc` from the rest of the repository. First, the draft's HMAC
examples write `len(...)` without fixing its octet width; {name}`lp` fixes 2-octet big-endian
lengths, matching `DeriveRedemptionContext`. Second, {name}`collidingSpend` uses a 32-bit
`maxTopUp` of `393216 = 6 * 2^16` (with empty URL, origin, and nonce; the same shift works for
non-empty fields with `maxTopUp = (6 + |url| + |origin| + |nonce|) * 2^16` whenever that sum fits
in two octets). In {ref "moderation"}[The Moderation Protocol],
{name}`Moderation.SpendParams` restricts `maxTopUp`
to 16 bits, so its 4-octet encoding always begins with `00 00` and cannot collide with a
`refund` in this way; the protocol-level role-confusion attack there is therefore parameterized
by an arbitrary colliding encoding.
:::

# Concrete deployments
%%%
tag := "auth-deployments"
%%%

{module}`MoleSpec.Deploy.Instances` builds all three deployment families mentioned by the
Moderator Protocol. It defines concrete, multi-key, adaptive-corruption {name}`Mac` and
{name}`Sig` structures over arbitrary message types, avoiding the Turing-machine and single-key
fixed-length wrappers in `cslib-frontier`.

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
  * {badge "proved"}[= sufAdv] {name}`sig_suf_ufAdv`
  * `n`
*
  * `sigTagged sig.pad`
  * 1 `(SK, VK)` / index
  * {name}`taggedEnc`
  * {badge "attack"}[ufAdv = 1] {name}`sigTagged_malleable_ufAdv`
  * 2 (attack)
*
  * {name}`lookup`
  * Per-role table (no key)
  * typed `V`
  * {badge "zero"}[ufAdv = 0] {name}`lookup_ufAdv`
  * any
*
  * {name}`lookupBytes`
  * 1 shared byte table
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
{name}`Mac.ofDet` and are automatically complete.

{docstring MoleSpec.Deploy.Mac}

{docstring MoleSpec.Deploy.Mac.ofDet}

{docstring MoleSpec.Deploy.Mac.complete_ofDet}

{docstring MoleSpec.Deploy.Mac.sufAdv}

There are two sound ways to deploy a MAC and one broken way:

* *Shared key, untagged ({name}`macDraft`):* fails role separation—and therefore `ufAdv`—with
  probability `1` for *every* complete MAC, without breaking the MAC at all.
* *Shared key, tagged ({name}`macTagged`):* exact equality with `mac.sufAdv`, at `1×` query cost.
* *Per-role keys, untagged ({name}`macPerRole`):* also safe. Because `draftEnc` is injective
  within each role ({name}`role_draftEnc_injective`), giving each role its own key separates the
  roles. {name}`Mac.uncurryAdversary` reduces `mac.perRole` over `I` to `mac` over
  `I × AuthRole`, turning each `issue` or `verify` into `1` query and each `corrupt` into `3`
  queries (one per role key), for a `3 * n` total budget.

{docstring MoleSpec.Deploy.macTagged}

{docstring MoleSpec.Deploy.macTagged_ufAdv}

{docstring MoleSpec.Deploy.macDraft}

{docstring MoleSpec.Deploy.macDraft_roleSepAdv}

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
```

## Digital signatures and why SUF-CMA is required
%%%
tag := "auth-sig"
%%%

A {name}`Sig` exposes all verification keys `I → VK` as public parameters and verifies tags
deterministically. Under {name}`taggedEnc`, {name}`sigTagged` is exactly as unforgeable as `sig`
is *strongly* unforgeable ({name}`Sig.sufAdv`).

{docstring MoleSpec.Deploy.Sig}

{docstring MoleSpec.Deploy.Sig.sufAdv}

{docstring MoleSpec.Deploy.Sig.eufAdv}

{docstring MoleSpec.Deploy.Sig.eufAdv_le_sufAdv}

{docstring MoleSpec.Deploy.sigTagged}

{docstring MoleSpec.Deploy.sig_suf_ufAdv}

To see why *existential* unforgeability ({name}`Sig.eufAdv`, EUF-CMA) is not enough,
{name}`Sig.pad` appends one trailing `false` bit to every signature and ignores it on
verification. Stripping that bit via {name}`Sig.unpadAdversary` leaves `eufAdv` and the query
budget *completely unchanged* ({name}`Sig.pad_eufAdv`). Yet the two-query adversary {name}`maul`
signs any message, flips the trailing bit, and wins `ufAdv` with probability `1`—even when
wrapped in {name}`taggedEnc`. (For instance, in practice, non-canonical ECDSA signatures allow
`(r, s) ↦ (r, -s mod n)` unless low-`s` normalization is enforced.)

{docstring MoleSpec.Deploy.Sig.pad}

{docstring MoleSpec.Deploy.Sig.isQueryBounded_unpadAdversary}

{docstring MoleSpec.Deploy.Sig.pad_eufAdv}

{docstring MoleSpec.Deploy.maul}

{docstring MoleSpec.Deploy.sig_malleable_ufAdv}

{docstring MoleSpec.Deploy.sigTagged_malleable_ufAdv}

:::callout (kind := "note") (title := "One key pair per index in Sig.auth")
In {name}`Sig.auth`, each key index `i : I` carries a single `(SK, VK)` pair shared across all
three roles under `i`, so corrupting `i` reveals `SK` for all three roles. A deployment where the
Relying Party and Moderator hold separate signing keys (so a compromised Relying Party cannot
forge Moderator receipts) corresponds to pairing separate role keys, analogous to
{name}`Mac.perRole`; {name}`sigTagged` models the single-key-pair-per-index case.
:::

## Out-of-band lookups
%%%
tag := "auth-lookup"
%%%

When a Relying Party and Moderator coordinate through an out-of-band table, {name}`lookup`
issues the current log length as an identifier and verifies by checking membership of
`⟨i, v, t⟩` in the log. There are no secret keys (`K = Unit`). Because the stored value `v`
retains its role, this represents a separate table per role, and `ufAdv` is identically `0`
against every adversary, regardless of query count or corruptions.

{docstring MoleSpec.Deploy.lookup}

{docstring MoleSpec.Deploy.lookup_ufAdv}

If instead the deployment stores untagged {name}`draftEnc` octet strings in *one shared table*
({name}`lookupBytes`), the same 12-octet collision breaks role separation with probability `1`.
Remarkably, because {name}`draftEnc` is injective within each role and issued identifiers are
strictly increasing, `lookupBytes` still achieves `ufRoleAdv = 0` and `bindAdv = 0`—a clean,
unconditional separation showing that role separation is independent of both within-role
unforgeability and binding.

{docstring MoleSpec.Deploy.lookupBytes}

{docstring MoleSpec.Deploy.lookupBytes_roleSepAdv}

{docstring MoleSpec.Deploy.lookup_comap_ufRoleAdv}

{docstring MoleSpec.Deploy.lookup_comap_bindAdv}

{docstring MoleSpec.Deploy.lookupBytes_ufRoleAdv}

{docstring MoleSpec.Deploy.lookupBytes_bindAdv}
