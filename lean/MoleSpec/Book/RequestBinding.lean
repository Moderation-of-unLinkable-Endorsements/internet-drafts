import VersoManual
import MoleSpec.RequestBinding
import MoleSpec.Book.Style

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean
open MoleSpec.Book.Style

open Cslib Cslib.Crypto Cslib.Probability
open scoped NNReal
open MoleSpec
open MoleSpec.RequestBinding.Sender

#doc (Manual) "Request Binding" =>
%%%
tag := "request-binding"
shortTitle := "Request binding"
%%%

A Relying Party receiving a MOLE spend over HTTP can bind that spend to a request in two distinct
modes. In *Mode 1 (MOLE-only)*, the MOLE proof itself authenticates the request and proves quota,
with no separate sender credential; there is only one proof, so it sits outside the sender-binding
model below and will join {module}`MoleSpec.RequestBinding` as a sibling submodule next. In
*Mode 2 (MOLE plus external sender authentication)*, the Relying Party receives _both_ a MOLE
Receipt and separate evidence of who sent the HTTP request—such as an RFC 9421 HTTP Message
Signature (as in Web Bot Auth), a DPoP proof (RFC 9449), a client TLS certificate, a TLS exporter
value, a cookie, or a bearer token—and attributes the spend to that sender. Without binding the two
together, anyone who obtains a Receipt can deliver it to `response_url` under their own
credentials.

This chapter presents {module}`MoleSpec.RequestBinding.Sender`, covering Mode 2 across eight
submodules (plus the `RequestBinding` and `RequestBinding.Sender` barrels). It transcribes the
proposed `sender-binding` section ("Binding a Spend to the Sender of a Request"), extending
`{#spend-context}` of `draft-authors-mole-moderator-protocol`, and proves three core properties:
sender binding (Property 1), sender vouching (Property 2), and Moderator hiding (Property 3),
alongside byte-level encodings, four concrete sender-authenticator families, ten primary necessity
counterexamples, and non-vacuous consistency witnesses.

{requestBindingFlowFigure}

::::scroll
:::table +header (align := left)
*
  * Submodule
  * Topic / property
  * Main Lean results
  * Result
*
  * `Sender.Encoding`
  * Byte-level formulas & domain separation
  * {name}`senderSaltInput_injective`, {name}`senderCommitInput_append_inj`,
    {name}`boundSpendContextInput_taggedEnc_inj`, {name}`labeledSenderId_inj`
  * {badge "proved"}[inj / sep]
*
  * `Sender.Defs`
  * Game, `Mode`, `SaltSource`, ghost independence
  * {name}`challengeOracle_keep_indep_sender`, {name}`postOracle_commit_indep_ghost`,
    {name}`SaltSource.consistent_prf`
  * {badge "proved"}[exact]
*
  * `Sender.Binding`
  * Property 1: binding & unauth rejection
  * {name}`binding_keep`, {name}`binding_std_sameSalt`, {name}`binding_std_euf`,
    {name}`unauth_rejected_keep`, {name}`unauth_rejected_commit_euf`
  * {badge "zero"}[0] / {badge "proved"}[≤ euf + bind]
*
  * `Sender.Vouching`
  * Property 2: honest-sender vouching
  * {name}`vouched_std`, {name}`vouched_keep`, {name}`vouched_and_bound_std_euf`,
    {name}`vouchedBody_std`
  * {badge "proved"}[≤ euf + cover]
*
  * `Sender.Hiding`
  * Property 3: hiding from Moderator (holds `k`)
  * {name}`hiding_keep`, {name}`hiding_keep_computeCom`, {name}`hiding_fresh_eq`,
    {name}`hiding_prf`, {name}`hiding_prf_draft_fixed`
  * {badge "zero"}[0] / {badge "proved"}[≤ 2 PRF + q·hide]
*
  * `Sender.Instances`
  * `AuthMethod`, `draftHashCommitment`, `Sig.eufAdv`, 4 mechanisms
  * {name}`sig_eufAdv_le_eufCma`, {name}`vouched_signature`, {name}`vouched_connection`,
    {name}`binding_headersOnly_std`, {name}`binding_bearer_std`
  * {badge "proved"}[Discharged]
*
  * `Sender.Necessity`
  * 10 primary counterexamples + companions
  * {name}`unbound_resign`, {name}`headers_only_swap`, {name}`bearer_swap`,
    {name}`shared_key_breaks_hiding_eq`, {name}`repeated_salt_breaks_hiding_eq`
  * {badge "attack"}[1 / 1 − bind]
*
  * `Sender.Witness`
  * Honest traces & concrete witnesses
  * {name}`honest_spend_keep`, {name}`honest_spend_commit`, {name}`Witness.binding_std_eq_zero`,
    {name}`Witness.hiding_prf_draft_fixed_eq_zero`
  * {badge "proved"}[Pr = 1 / 0]
:::
::::

# Byte-level encodings and domain separation
%%%
tag := "reqbind-encoding"
%%%

{module}`MoleSpec.RequestBinding.Sender.Encoding` transcribes the three octet-string formulas of
the proposed `sender-binding` extension to `{#spend-context}`:

```
salt          = HMAC(k_rp, "MOLE-Sender-Salt-v1"
                  || 0x00 || nonce)
commitment    = SHA-256("MOLE-Sender-Commitment-v1"
                  || 0x00 || salt
                  || I2OSP(len(sender_id), 2) || sender_id)
spend_context = nonce || commitment
                  || HMAC(k, input || commitment)
```

Here {name}`senderSaltInput` has length `20 + nonce.length` (19-octet label plus `0x00`) and is
unconditionally injective on both arbitrary-length `OctetString` and fixed-length `FixedBytes n`
nonces. {name}`senderCommitInput` has length `28 + salt.length + senderId.length` (25-octet label,
`0x00`, and 2-octet length prefix).

{docstring MoleSpec.RequestBinding.Sender.senderSaltInput}

{docstring MoleSpec.RequestBinding.Sender.senderSaltInput_injective}

{docstring MoleSpec.RequestBinding.Sender.senderSaltInputFixed_injective}

{docstring MoleSpec.RequestBinding.Sender.senderCommitInput}

{docstring MoleSpec.RequestBinding.Sender.senderCommitInput_inj_of_salt_length_eq}

{docstring MoleSpec.RequestBinding.Sender.senderCommitInput_inj}

{docstring MoleSpec.RequestBinding.Sender.senderCommitInput_fixed_injective}

{docstring MoleSpec.RequestBinding.Sender.senderCommitInput_append_inj}

Comparing {name}`senderCommitInput` against {name}`senderCommitInputNoLen` (which drops
`I2OSP(len(sender_id), 2)`) pinpoints what the 2-octet length prefix actually does:

* *Not needed for standalone injectivity with fixed-length salt:* because `sender_id` is the
  trailing field, {name}`senderCommitInputNoLen_inj_of_salt_len` still holds (and the `_h₁, _h₂`
  hypotheses of {name}`senderCommitInput_inj` record the RFC 8017 domain rather than being needed
  for standalone injectivity).
* *Needed for prefix-freeness:* dropping the prefix breaks prefix-freeness even for a fixed-length
  salt ({name}`senderCommitInputNoLen_not_prefixFree`), whereas keeping it gives
  {name}`senderCommitInput_append_inj` for `sender_id.length < 2 ^ 16`.
* *Does not rescue variable-length salt:* because `salt` has no length prefix of its own,
  `([], [0, 0])` and `([0, 2], [])` collide even _with_ the length prefix
  ({name}`senderCommitInput_collision_varSalt`). Fixing the salt length (such as 32-octet
  HMAC-SHA-256 output) is therefore essential.
* *Wrapping at `2 ^ 16`:* {name}`senderCommitInput_not_prefixFree_overflow` models the total Lean
  function `Deploy.i2osp 2` wrapping modulo `256 ^ 2` to `00 00` at length `65536`. RFC 8017 §4.1
  `I2OSP` and the Moderator Protocol instead reject lengths `≥ 2 ^ 16`; the theorem captures a
  truncating implementation and motivates bounding `sender_id` by {name}`Deploy.Field`.

```lean
example :
    senderCommitInput [] [0, 0] =
      senderCommitInput [0, 2] [] ∧
    senderSaltInput [] ≠ senderCommitInput [] [] :=
  ⟨by decide,
   senderSaltInput_ne_senderCommitInput [] [] []⟩
```

{docstring MoleSpec.RequestBinding.Sender.senderCommitInput_collision_varSalt}

{docstring MoleSpec.RequestBinding.Sender.senderCommitInput_not_prefixFree_overflow}

{docstring MoleSpec.RequestBinding.Sender.senderCommitInputNoLen}

{docstring MoleSpec.RequestBinding.Sender.senderCommitInputNoLen_inj_of_salt_len}

{docstring MoleSpec.RequestBinding.Sender.senderCommitInputNoLen_collision_varSalt}

{docstring MoleSpec.RequestBinding.Sender.senderCommitInputNoLen_not_prefixFree}

For the bound spend context, {name}`boundSpendContextInput` concatenates `input ++ commitment`, and
{name}`boundSpendContext` concatenates `nonce ++ commitment ++ tag`. Separating a bound
`spend_context` from an unbound `nonce ++ tag` ({name}`boundSpendContext_ne_unbound`) requires
equal-length `nonce` and `tag` and `c ≠ []`. Appending `c` to {name}`Deploy.taggedEnc` is
unconditionally injective (because `taggedEnc` is prefix-free, {name}`taggedEnc_append_inj`) and
disjoint from every unbound `taggedEnc` message whenever `c ≠ []`. Appending `c` to untagged
{name}`Deploy.draftEnc` avoids colliding with an unbound `.spend` of the _same_ nonce length when
`c ≠ []`, but collides if nonces vary in length
({name}`boundSpendContextInput_draftEnc_collision_varNonce`) and inherits `draftEnc`'s `U32`
spend-versus-refund collision ({name}`boundSpendContextInput_draftEnc_refund_collision`, which does
not even require `c ≠ []`).

{docstring MoleSpec.RequestBinding.Sender.boundSpendContextInput}

{docstring MoleSpec.RequestBinding.Sender.boundSpendContext}

{docstring MoleSpec.RequestBinding.Sender.boundSpendContextInput_inj_of_commitment_len}

{docstring MoleSpec.RequestBinding.Sender.boundSpendContextInput_collision_varLen}

{docstring MoleSpec.RequestBinding.Sender.boundSpendContext_inj}

{docstring MoleSpec.RequestBinding.Sender.boundSpendContext_ne_unbound}

{docstring MoleSpec.RequestBinding.Sender.taggedEnc_append_inj}

{docstring MoleSpec.RequestBinding.Sender.boundSpendContextInput_taggedEnc_inj}

{docstring MoleSpec.RequestBinding.Sender.boundSpendContextInput_taggedEnc_ne_taggedEnc}

{docstring MoleSpec.RequestBinding.Sender.boundSpendContextInput_draftEnc_ne_unbound}

{docstring MoleSpec.RequestBinding.Sender.boundSpendContextInput_draftEnc_collision_varNonce}

{docstring MoleSpec.RequestBinding.Sender.boundSpendContextInput_draftEnc_refund_collision}

Domain-separation lemmas prove that {name}`senderSaltInput` and {name}`senderCommitInput` are
disjoint from each other, from every {name}`Deploy.taggedEnc` message, from
`boundSpendContextInput (taggedEnc _) _`, and from the
`"MOLE-Endorsement-Redemption-Context-v1" || 0x00` prefix. (Disjointness from
`MOLE-Redemption-Issuance-v1`, `MOLE-EC-IHAT-ctx_red-v1`, or `draftEnc (.receipt ...)` is not
proved here; and domain separation alone never permits reusing `k_rp = k`, as
{name}`shared_key_breaks_hiding_eq` proves below.) Finally, {name}`labeledSenderId` separates a
NUL-free mechanism label from a raw identifier with `0x00`, whereas undelimited concatenation
collides.

{docstring MoleSpec.RequestBinding.Sender.senderSaltInput_ne_senderCommitInput}

{docstring MoleSpec.RequestBinding.Sender.senderSaltInput_ne_taggedEnc}

{docstring MoleSpec.RequestBinding.Sender.senderCommitInput_ne_taggedEnc}

{docstring MoleSpec.RequestBinding.Sender.senderSaltInput_ne_boundTaggedEnc}

{docstring MoleSpec.RequestBinding.Sender.senderCommitInput_ne_boundTaggedEnc}

{docstring MoleSpec.RequestBinding.Sender.senderSaltInput_ne_redemptionContext}

{docstring MoleSpec.RequestBinding.Sender.senderCommitInput_ne_redemptionContext}

{docstring MoleSpec.RequestBinding.Sender.labeledSenderId}

{docstring MoleSpec.RequestBinding.Sender.labeledSenderId_inj}

{docstring MoleSpec.RequestBinding.Sender.unlabeledSenderId_collision}

# Game model, modes, and salt sources
%%%
tag := "reqbind-defs"
%%%

{module}`MoleSpec.RequestBinding.Sender.Defs` sets up a concrete {name}`OracleGame` over
{name}`AuthScheme` and {name}`Credential.HashCommitment`. Senders are {name}`Principal` values:
`.honest j` (credentials held by the challenger in `SenderAuth.scheme`) or `.corrupt e` (whose
authentication the adversary controls), with `none : Option (Principal J E)` for unauthenticated
requests. {name}`MethodSeparated` captures per-mechanism injectivity and yields an injective
{name}`TaggedId` map.

{name RequestBinding.Sender.Mode}`Mode` selects one of three Relying Party behaviors, while
`RpConfig.allowUnauth` (default `false`) controls whether `response_url` accepts `none` deliveries
at all:

* `Mode.keep` (stateful): stores the challenged `Option (Principal J E)` in `RpState.chal` and puts
  `none` in the spend context. On `post`, `keepGuard` requires the nonce to have been issued and
  the derived `Option SenderId` to match.
* `Mode.commit` (stateless with respect to the sender): fetches a per-nonce salt from
  {name}`SaltSource`, commits to `ident p` via `HashCommitment.com`, and puts `some c` in the spend
  context (`none` for unauthenticated requests). On `post`, the Relying Party recomputes the
  expected `Option Com` and checks only the spent-nonce list `used`—never `chal`, `chalSalt`, or
  `coll`.
* `Mode.unbound` (baseline): puts `none` in the spend context and never compares senders.

{docstring MoleSpec.RequestBinding.Sender.Principal}

{docstring MoleSpec.RequestBinding.Sender.TaggedId}

{docstring MoleSpec.RequestBinding.Sender.MethodSeparated}

{docstring MoleSpec.RequestBinding.Sender.MethodSeparated.injective_taggedId}

{docstring MoleSpec.RequestBinding.Sender.Mode}

{docstring MoleSpec.RequestBinding.Sender.Msg}

{docstring MoleSpec.RequestBinding.Sender.Body}

{docstring MoleSpec.RequestBinding.Sender.Request}

{name}`SaltSource` unifies deterministic functions (`ofFn`), PRF-derived salts (`prf`), a single
reused secret salt (`fixed`), a public constant salt (`const`), and lazily memoized fresh salts
(`fresh`). All five satisfy {name}`SaltSource.Consistent` (repeated calls on the same nonce return
the same salt).

{docstring MoleSpec.RequestBinding.Sender.SaltSource}

{docstring MoleSpec.RequestBinding.Sender.SaltSource.Consistent}

{docstring MoleSpec.RequestBinding.Sender.SaltSource.consistent_ofFn}

{docstring MoleSpec.RequestBinding.Sender.SaltSource.consistent_prf}

{docstring MoleSpec.RequestBinding.Sender.SaltSource.consistent_const}

{docstring MoleSpec.RequestBinding.Sender.SaltSource.consistent_fixed}

{docstring MoleSpec.RequestBinding.Sender.SaltSource.consistent_fresh}

The adversary receives `(ck, authPub, senderPub)` and calls four oracles in {name}`Query`:
`challenge who` (fresh counter nonce `n : ℕ`, allowed even for honest `who` to model replayed
challenge-triggering requests), `moderate n com sc` (verifies `Msg.spend n com` and issues a
receipt on `Msg.receipt n com sc` for any caller), `authn j req` (returns honest sender `j`'s
evidence over `sa.covers req`), and `post who req ev`. Once `postOracle` passes the `used`,
`allowUnauth`, `keepGuard`, and `b.com = expectedCom` checks, it verifies _both_ `Msg.spend` and
`Msg.receipt` and calls `verifySender` _even when_ `ok1` or `ok2` is `false` (no short-circuiting),
updating `auth` (including `auth.forgeries`, which reads `auth.log`) and `senderAuth` on both
accept and reject.

Two syntactic independence theorems verify the mode implementations directly:
{name}`challengeOracle_keep_indep_sender` projects the reply plus five state fields
(`saltSt`, `rp.next`, `rp.used`, `auth`, `senderAuth`) and shows they do not depend on `who` in
`Mode.keep`; {name}`postOracle_commit_indep_ghost` projects the reply plus all nine non-ghost
fields (`ck`, `saltSt`, `rp.next`, `rp.used`, `rp.log`, `rp.sent`, `rp.moderated`, `auth`,
`senderAuth`) and shows `chal`, `chalSalt`, and `coll` are pure ghost state in `Mode.commit`.

{docstring MoleSpec.RequestBinding.Sender.RpTypes}

{docstring MoleSpec.RequestBinding.Sender.RpConfig}

{docstring MoleSpec.RequestBinding.Sender.SenderAuth}

{docstring MoleSpec.RequestBinding.Sender.SenderAuth.DistinctIds}

{docstring MoleSpec.RequestBinding.Sender.RpState}

{docstring MoleSpec.RequestBinding.Sender.Query}

{docstring MoleSpec.RequestBinding.Sender.computeCom}

{docstring MoleSpec.RequestBinding.Sender.computeCom_keep}

{docstring MoleSpec.RequestBinding.Sender.challengeOracle_keep_indep_sender}

{docstring MoleSpec.RequestBinding.Sender.postOracle_commit_indep_ghost}

{docstring MoleSpec.RequestBinding.Sender.postOracle_commit_verdict_indep_ghost}

The eight security predicates evaluated on `RpState` define the experiments for Properties 1 and 2:

{docstring MoleSpec.RequestBinding.Sender.Bound}

{docstring MoleSpec.RequestBinding.Sender.BoundId}

{docstring MoleSpec.RequestBinding.Sender.RejectsUnauth}

{docstring MoleSpec.RequestBinding.Sender.RejectsUnauthBoundCtx}

{docstring MoleSpec.RequestBinding.Sender.OnceEach}

{docstring MoleSpec.RequestBinding.Sender.ReceiptBacked}

{docstring MoleSpec.RequestBinding.Sender.Vouched}

{docstring MoleSpec.RequestBinding.Sender.VouchedBody}

:::callout (kind := "scope") (title := "Scope boundaries of the sender-binding game")
1. *Who paid is not proved:* `Query.moderate` lets any party obtain a Receipt for any valid spend
   context, modeling delegation of payment to an arbitrary Credential holder.
2. *Static sender partition:* corrupt or stolen-credential senders live in `E`; there is no
   adaptive sender-corruption query.
3. *Static, key-independent `SenderAuth.ident`:* `ident` does not depend on keys or tokens sampled
   by `sa.scheme.keyGen`, and `Query.post` supplies `who` explicitly instead of resolving `who`
   from `ev`. There is no `keyGen`, key-thumbprint, certificate-hash, or cookie-hash collision
   term; deployments must justify {name}`SenderAuth.DistinctIds` separately.
4. *Honest Moderator / uncorrupted `rp.msch` in `Mode.commit`:* `game` uses a single `Unit`-indexed
   key for `Msg.spend` and `Msg.receipt` with no corruption oracle. In a shared-key HMAC deployment
   where the Moderator holds `k`, a malicious Moderator can forge `Msg.spend n none` and
   `Msg.receipt n none sc'` when `allowUnauth = true` to strip a commitment without knowing `k_rp`.
   By contrast, `Mode.keep` holds even against a malicious Moderator (zero assumptions on
   `rp.msch`).
5. *Single RP, abstract `Msg`, no `comap` bridge:* cross-RP and origin binding live in
   {ref "moderation"}[The Moderation Protocol]. {name}`Msg` omits `SpendParams` and `nullifier`,
   and no `AuthScheme.comap` bridge to `Encoding.lean` is proved here; bridging to
   `Deploy.taggedEnc` and `boundSpendContextInput` would additionally require `c ≠ []`,
   `Deploy.Field`-bounded nonces and tags (`< 2 ^ 16`), combined `nonce || c || tag` of length
   `< 2 ^ 16`, and fixed-length `nonce`, `c`, and `tag`.
6. *Observed sender evidence:* `Query.authn` returns `Ev` directly to the adversary (modeling an
   on-path proxy or leaked token, not an off-path attacker outside TLS).
7. *Whole-POST forwarding and final-state `Vouched`:* {name}`Vouched` and {name}`VouchedBody` do
   not stop an on-path attacker from forwarding an honest sender's _entire_ already-authenticated
   POST, and both inspect the final `s.sent` (so querying `authn j req` after a forgery masks that
   run's win; dropping the trailing query preserves the supremum over adversaries).
8. *Unbounded counter nonces:* `challenge` uses `0, 1, 2, ... : ℕ`, isolating sender binding from
   32-octet nonce wrap-around or birthday collisions.
9. *No session continuation or TLS internals:* the game ends when `post` accepts a receipt; later
   requests in the session and TLS internals are outside the model.
10. *Unkeyed hashes (`CK = Unit`):* for a fixed compressing hash such as SHA-256, concrete binding
    is meaningful against the explicit reduction (or a keyed family `CK`), since an unbounded
    adversary can hardcode a collision.
:::

# Property 1: sender binding
%%%
tag := "reqbind-binding"
%%%

{module}`MoleSpec.RequestBinding.Sender.Binding` proves that a receipt is *accepted only for
(attributed to)* the challenged sender—note the phrasing: Property 1 bounds _attribution_
(`s.chal nonce = some e.sender`), not whether an honest sender actually authenticated the POST
(that is Property 2). Consequently, every theorem in this section makes *zero* cryptographic
assumptions on `sa.scheme`, holding identically for message signatures, DPoP, TLS, cookies, and
bearer tokens.

The invariant {name RequestBinding.Sender.Inv}`Inv` combines unconditional bookkeeping
({name}`BaseInv`), authenticity of `rp.msch` when `auth.eufForged = false` ({name}`GoodAuth`), and
sender-evidence correspondence when
`senderAuth.eufForged = false` ({name}`GoodSender`). Whenever `rp.salts.Consistent`, every
collision recorded in the ghost list `coll` shares the _same_ salt
({name}`coll_sameSalt_of_consistent`).

{docstring MoleSpec.RequestBinding.Sender.BaseInv}

{docstring MoleSpec.RequestBinding.Sender.GoodAuth}

{docstring MoleSpec.RequestBinding.Sender.GoodSender}

{docstring MoleSpec.RequestBinding.Sender.Inv}

{docstring MoleSpec.RequestBinding.Sender.inv_of_mem_support}

{docstring MoleSpec.RequestBinding.Sender.coll_sameSalt_of_consistent}

In `Mode.keep`, binding and unauthenticated-request rejection hold with probability `0`
unconditionally (even when `allowUnauth = true` and even against a malicious Moderator). In _any_
mode, `onceEach_game` and `unauth_rejected_bound_context` hold with probability `0`, and setting
`allowUnauth = false` rejects every unauthenticated POST (`log.any (·.sender.isNone)`). Three
length bounds cap `log`, `sent`, and `coll` by `q` for any `q`-query adversary.

{docstring MoleSpec.RequestBinding.Sender.onceEach_game}

{docstring MoleSpec.RequestBinding.Sender.binding_keep_id}

{docstring MoleSpec.RequestBinding.Sender.binding_keep}

{docstring MoleSpec.RequestBinding.Sender.unauth_rejected_keep}

{docstring MoleSpec.RequestBinding.Sender.unauth_rejected_of_not_allowUnauth}

{docstring MoleSpec.RequestBinding.Sender.no_unauth_accepted_of_not_allowUnauth}

{docstring MoleSpec.RequestBinding.Sender.unauth_rejected_bound_context}

{docstring MoleSpec.RequestBinding.Sender.length_log_le}

{docstring MoleSpec.RequestBinding.Sender.length_sent_le}

{docstring MoleSpec.RequestBinding.Sender.length_coll_le}

In `Mode.commit`, {name}`authAdv` simulates the game against `Auth.game rp.msch` using at most
`2 * q` queries (since `moderate` and `post` each make up to two `rp.msch` calls). That yields
payload-level receipt backing {name}`receipt_backed_le` (matching `(nonce, com, sc)`, not
tag-exact `rc`) and, on a mixed endpoint with `allowUnauth = true`,
{name}`unauth_rejected_commit_euf` / {name}`unauth_rejected_commit` (needing neither commitment
binding nor `DistinctIds`).

For binding, because the Relying Party recomputes the salt itself, a consistent salt source needs
only *same-salt* binding ({name}`sameSaltBindAdv`, strictly weaker than
`Commitment.Scheme.bindingExperiment`, as {name}`sameSaltBindAdv_le_bindingExperiment` and
{name}`Witness.xorCommit` show). For an _arbitrary_ salt source, {name}`binding_std_euf` and
{name}`binding_std` (and identifier-level {name}`binding_std_id`, without `DistinctIds`, using
`ufAdv`) reduce directly to `bindingExperiment`, given a nontriviality witness `hId` and fallback
`defaultId`. Both oracle-free reductions `bindRed` and `sameSaltRed` return the most recently
recorded collision (`coll.head?`, since `coll` is newest-first).

{docstring MoleSpec.RequestBinding.Sender.authAdv}

{docstring MoleSpec.RequestBinding.Sender.isQueryBounded_authAdv}

{docstring MoleSpec.RequestBinding.Sender.pr_authEufForged_eq}

{docstring MoleSpec.RequestBinding.Sender.receipt_backed_le}

{docstring MoleSpec.RequestBinding.Sender.unauth_rejected_commit_euf}

{docstring MoleSpec.RequestBinding.Sender.unauth_rejected_commit}

{docstring MoleSpec.RequestBinding.Sender.sameSaltBindAdv}

{docstring MoleSpec.RequestBinding.Sender.sameSaltBindAdv_le_bindingExperiment}

{docstring MoleSpec.RequestBinding.Sender.binding_std_id}

{docstring MoleSpec.RequestBinding.Sender.binding_std_sameSalt}

{docstring MoleSpec.RequestBinding.Sender.binding_std_euf}

{docstring MoleSpec.RequestBinding.Sender.binding_std}

# Property 2: sender vouching
%%%
tag := "reqbind-vouching"
%%%

{module}`MoleSpec.RequestBinding.Sender.Vouching` asks whether every POST accepted for an honest
sender `j` was actually *authenticated by* `j` (either the full request, {name}`Vouched`, or its
receipt body, {name}`VouchedBody`). Existential unforgeability (`sa.scheme.eufAdv`) suffices:
mauling a signature on an already-authenticated request does not break vouching. The reduction
{name}`senderAdv` makes at most `q` queries, and the computable, oracle-free reductions `coverRed`,
`bodyCoverRed`, and `digestRed` scan `log` and `sent` (each of length `≤ q`).

Four coverage predicates characterize `sa.covers`: exact full-request or body coverage drives
{name}`coverAdv` or {name}`bodyCoverAdv` to `0`, while digest coverage (such as RFC 9530
`Content-Digest`) reduces them to {name}`digestAdv`.

{docstring MoleSpec.RequestBinding.Sender.CoversBody}

{docstring MoleSpec.RequestBinding.Sender.CoversRequest}

{docstring MoleSpec.RequestBinding.Sender.CoversBodyDigest}

{docstring MoleSpec.RequestBinding.Sender.CoversRequestDigest}

{docstring MoleSpec.RequestBinding.Sender.coverAdv}

{docstring MoleSpec.RequestBinding.Sender.bodyCoverAdv}

{docstring MoleSpec.RequestBinding.Sender.digestAdv}

{docstring MoleSpec.RequestBinding.Sender.coverAdv_eq_zero_of_coversRequest}

{docstring MoleSpec.RequestBinding.Sender.bodyCoverAdv_eq_zero_of_coversBody}

{docstring MoleSpec.RequestBinding.Sender.coverAdv_le_digestAdv}

{docstring MoleSpec.RequestBinding.Sender.bodyCoverAdv_le_digestAdv}

{docstring MoleSpec.RequestBinding.Sender.senderAdv}

{docstring MoleSpec.RequestBinding.Sender.isQueryBounded_senderAdv}

{docstring MoleSpec.RequestBinding.Sender.pr_senderEufForged_eq}

{name}`vouched_std` (and `vouched_std_uf`) holds in _every_ mode. Note that {name}`vouched_keep`
bounds the *joint* experiment `boundAndVouchedExp` in `Mode.keep` (under `sa.DistinctIds`) with
zero `rp.msch` or commitment cost, matching {name}`vouched_and_bound_std_euf` and
{name}`vouched_and_bound_std` in `Mode.commit`.

{docstring MoleSpec.RequestBinding.Sender.vouched_std}

{docstring MoleSpec.RequestBinding.Sender.vouched_std_uf}

{docstring MoleSpec.RequestBinding.Sender.vouched_keep}

{docstring MoleSpec.RequestBinding.Sender.vouched_and_bound_std_euf}

{docstring MoleSpec.RequestBinding.Sender.vouched_and_bound_std}

{docstring MoleSpec.RequestBinding.Sender.vouched_of_coversRequest}

{docstring MoleSpec.RequestBinding.Sender.vouched_of_coversRequestDigest}

{docstring MoleSpec.RequestBinding.Sender.vouchedBody_std}

{docstring MoleSpec.RequestBinding.Sender.vouchedBody_of_coversBody}

{docstring MoleSpec.RequestBinding.Sender.vouchedBody_of_coversBodyDigest}

# Property 3: hiding the sender from the Moderator
%%%
tag := "reqbind-hiding"
%%%

In {module}`MoleSpec.RequestBinding.Sender.Hiding`, the malicious Moderator receives
`(ck, authPub, k)`—including the *full* shared RP–Moderator key `k` (exact for shared-key HMAC,
conservative for asymmetric signatures)—but _not_ the Relying Party's private salt-source state
(such as `k_rp`). On each adaptive {name}`HideQuery` `⟨nonce, left, right⟩` with a fresh `nonce`,
the challenger commits to `if b then right else left`, tags `mkSpend nonce c` under `k`, and
returns `some (c, sc)`; repeated nonces return `none`.

In `Mode.keep`, the Moderator's advantage is `0` unconditionally—both in the standalone
arbitrary-`Nonce` {name}`hiding_keep` and in {name}`hiding_keep_computeCom`, which is wired
through {name}`computeCom` over `Option (Principal J E)` and therefore also hides `some _` versus
`none`. With `SaltSource.fresh H.openGen`, {name}`hiding_fresh_eq` gives an exact equality with
`q` times single-message `Commitment.Scheme.hidingExperiment` (via `hideAdvRed`, `≤ q` queries).
With `SaltSource.prf keyGenRp F enc` (requiring `k_rp` independent of `k`, injective `enc`, and
uniform `H.openGen`), {name}`hiding_prf` chains three hops, paying *two* `q`-query PRF terms
(worlds `false` and `true`) plus `q` times `hidingExperiment`:

::::hops
:::hop (step := "Hop 1: PRF → fresh (b = false)") (cost := "≤ prfAdvantage (≤ q queries)")
Replace `F k_rp (enc nonce)` with a random function via `prfDist ... false A`
({name}`isQueryBounded_prfDist`). Because `enc` is injective, nonces are distinct, and `H.openGen`
is uniform, the ideal world matches `Credential.hideGame H false`.
:::
:::hop (step := "Hop 2: flip b = false → true") (cost := "= q × hidingExperiment")
Reduce multi-query commitment hiding on `hideAdvRed` ({name}`isQueryBounded_hideAdvRed`) to `q`
times single-message `Commitment.Scheme.hidingExperiment` via
{name}`Credential.hideAdv_eq_mul_hidingExperiment`.
:::
:::hop (step := "Hop 3: fresh → PRF (b = true)") (cost := "≤ prfAdvantage (≤ q queries)")
Replace the random function back with `F k_rp (enc nonce)` in world `b = true` via
`prfDist ... true A` (a second `q`-query PRF term, not collapsed into `false`).
:::
::::

$$`\begin{aligned}
\mathsf{senderHidingAdv}(A)
  &\le \mathsf{prfAdv}(\mathsf{prfDist}_{\mathrm{false}}\; A)
     + q \cdot \mathsf{Adv}_{\mathrm{hide}}(\mathsf{senderHideOneRed}\; A) \\
  &\quad + \mathsf{prfAdv}(\mathsf{prfDist}_{\mathrm{true}}\; A).
\end{aligned}`

When `Krp` and `In` are finite and `keyGenRp = ProbComp.uniform Krp`,
{name}`prfAdvantage_uniform_eq_advantage` switches to `Cslib.Crypto.PRF.advantage`
({name}`hiding_prf_finite`). {name}`hiding_prf_draft` and {name}`hiding_prf_draft_fixed`
specialize `enc` to {name}`senderSaltInput` and `senderSaltInputFixed n` (such as `n = 32`).

{docstring MoleSpec.RequestBinding.Sender.HideQuery}

{docstring MoleSpec.RequestBinding.Sender.senderHidingGame}

{docstring MoleSpec.RequestBinding.Sender.senderHidingAdv}

{docstring MoleSpec.RequestBinding.Sender.sharedKeyHidingGame}

{docstring MoleSpec.RequestBinding.Sender.sharedKeyHidingAdv}

{docstring MoleSpec.RequestBinding.Sender.hiding_keep}

{docstring MoleSpec.RequestBinding.Sender.senderHidingComputeComGame}

{docstring MoleSpec.RequestBinding.Sender.hiding_keep_computeCom}

{docstring MoleSpec.RequestBinding.Sender.isQueryBounded_hideAdvRed}

{docstring MoleSpec.RequestBinding.Sender.hiding_fresh_eq}

{docstring MoleSpec.RequestBinding.Sender.hiding_fresh}

{docstring MoleSpec.RequestBinding.Sender.isQueryBounded_prfDist}

{docstring MoleSpec.RequestBinding.Sender.hiding_prf}

{docstring MoleSpec.RequestBinding.Sender.prfAdvantage_uniform_eq_advantage}

{docstring MoleSpec.RequestBinding.Sender.hiding_prf_finite}

{docstring MoleSpec.RequestBinding.Sender.hiding_prf_draft}

{docstring MoleSpec.RequestBinding.Sender.hiding_prf_draft_fixed}

:::callout (kind := "caution") (title := "Scope boundaries of Moderator hiding")
1. *Nonce uniqueness (birthday term not mechanized):* {name}`senderHidingGame` returns `none` on
   repeated nonces. A stateless RP sampling uniform random 32-octet nonces incurs an additional
   birthday-collision term of at most `q * (q - 1) / 2 ^ 257` (not mechanized here), because a
   repeated nonce repeats the PRF-derived salt.
2. *1-bit leakage on mixed `Mode.commit` endpoints:* {name}`HideQuery` compares two authenticated
   `SenderId` values, not `Option SenderId`. When `allowUnauth = true`, `Mode.commit` emits
   `some c` versus `none`, leaking whether the challenged request was authenticated (unlike
   `Mode.keep`, covered by {name}`hiding_keep_computeCom`).
3. *Honest Relying Party:* the spend context is opaque to the Client, so a malicious RP can leak
   `sender_id` to the Moderator undetected.
4. *No `post` oracle, sender collusion, or side channels:* a malicious Moderator holding `k` that
   colludes with candidate sender `id₀` can mint a receipt for `(n, c, sc)` and POST it as `id₀` to
   test whether `n` was challenged to `id₀` (in _both_ `Mode.keep` and `Mode.commit`). Ambient
   credentials sent to the Moderator and network/timing metadata are likewise outside the game.
5. *No ROM hiding proof for SHA-256:* `hiding_prf*` assumes `Commitment.Scheme.hidingExperiment`
   directly; random-oracle-model hiding for {name}`draftHashCommitment` with SHA-256 is not
   mechanized here (only its binding reduction to {name}`hashCollExp` in
   {ref "reqbind-instances"}[Concrete instantiations]).
:::

# Concrete instantiations and the `Sig.eufAdv` bridge
%%%
tag := "reqbind-instances"
%%%

{module}`MoleSpec.RequestBinding.Sender.Instances` supplies three building blocks—mechanism-labeled
sender IDs, the proposed hash commitment, and a multi-key-to-single-key `Sig.eufAdv` reduction—and
instantiates {name}`SenderAuth` for four mechanism families. Every `binding_*` and
`bound_and_vouched_*` theorem below requires `Function.Injective ident`.

::::scroll
:::table +header (align := left)
*
  * Mechanism family
  * Constructor & `covers`
  * Prop. 1 (binding)
  * Prop. 2 (vouching)
*
  * RFC 9421 + `Content-Digest` (RFC 9530)
  * {name}`signatureAuth`, `(hdr, dg body)`
  * {badge "proved"}[Yes] `0` / `uf + bind`
  * {badge "proved"}[Yes] `N · eufCma + digestAdv`
*
  * Client TLS cert / TLS exporter
  * {name}`connectionAuth`, full `Request`
  * {badge "proved"}[Yes] `0` / `uf + bind`
  * {badge "proved"}[Yes] `conn.eufAdv` (or `ufAdv`)
*
  * RFC 9421 w/o `Content-Digest`; DPoP
  * {name}`headersOnlyAuth`, `hdr` only
  * {badge "proved"}[Yes] `0` / `uf + bind`
  * {badge "attack"}[No] {name}`headers_only_swap` (`Pr = 1`)
*
  * Cookie or bearer token
  * {name}`bearerAuth`, `()`
  * {badge "proved"}[Yes] `0` / `uf + bind`
  * {badge "attack"}[No] {name}`bearer_swap` (`Pr = 1`)
:::
::::

## Method labels, `draftHashCommitment`, and single-key `Sig.eufAdv`
%%%
tag := "reqbind-instances-building"
%%%

{name}`AuthMethod` provides six *illustrative, non-standardized* NUL-free ASCII labels
(`"http-msg-sig"`, `"dpop"`, `"tls-client-cert"`, `"tls-exporter"`, `"cookie"`, `"bearer"`) that
feed {name}`labeledSenderId` via {name}`encodeMethodId` and {name}`encodeMethodIdField`.
{name}`draftHashCommitment` wraps {name}`senderCommitInput` over fixed-length `FixedBytes saltLen`
salts and `Deploy.Field` sender IDs (choose `openGen = ProbComp.uniform (FixedBytes 32)` to pair
with {name}`hiding_prf_draft` and {name}`hiding_prf_draft_fixed`), reducing `bindingExperiment` to
{name}`hashCollExp` (binding only; `CK = Unit` carries the unkeyed-hash caveat, and no ROM hiding
proof is included).

{docstring MoleSpec.RequestBinding.Sender.AuthMethod}

{docstring MoleSpec.RequestBinding.Sender.AuthMethod.zero_not_mem_label}

{docstring MoleSpec.RequestBinding.Sender.AuthMethod.label_injective}

{docstring MoleSpec.RequestBinding.Sender.encodeMethodId}

{docstring MoleSpec.RequestBinding.Sender.encodeMethodIdField}

{docstring MoleSpec.RequestBinding.Sender.encodeMethodId_injective}

{docstring MoleSpec.RequestBinding.Sender.MethodSeparated.injective_encodeMethodId}

{docstring MoleSpec.RequestBinding.Sender.draftHashCommitment}

{docstring MoleSpec.RequestBinding.Sender.hashCollExp}

{docstring MoleSpec.RequestBinding.Sender.draftHashCommitment_binding_le_hashColl}

As the existential-unforgeability counterpart of {name}`Deploy.Sig.sufAdv_le_sufCma` (which
`Deploy.MultiKey` does not itself provide), {name}`toEufForger` reduces i.i.d. `Fin N`
{name}`Deploy.Sig.eufAdv`—with adaptive corruption, no verification-query loss, and
`[Inhabited W] [Inhabited T]`—directly to `cslib-frontier`'s single-key
`Signature.Scheme.eufCmaExperiment` with factor `N` and query budget `q`.

{docstring MoleSpec.RequestBinding.Sender.toEufForger}

{docstring MoleSpec.RequestBinding.Sender.isQueryBounded_toEufForger}

{docstring MoleSpec.RequestBinding.Sender.sig_eufAdv_le_eufCma}

{docstring MoleSpec.RequestBinding.Sender.ofScheme_eufAdv_le_eufCma}

## Four sender-authenticator families
%%%
tag := "reqbind-instances-families"
%%%

For {name}`signatureAuth`, modeling the signed input as {name}`signatureCover`
(`dg req = (req.hdr, dg req.body)`) carries three implicit deployment assumptions: (1) the Relying
Party verifies that the `Content-Digest` header actually equals `dg req.body`, (2) the RFC 9421
signature-base serialization of `(hdr, digest)` is injective, and (3) `Hdr` contains only covered
request components.

{docstring MoleSpec.RequestBinding.Sender.signatureCover}

{docstring MoleSpec.RequestBinding.Sender.signatureAuth}

{docstring MoleSpec.RequestBinding.Sender.signatureAuth_complete}

{docstring MoleSpec.RequestBinding.Sender.isQueryBounded_signatureForger}

{docstring MoleSpec.RequestBinding.Sender.vouched_signature_auth}

{docstring MoleSpec.RequestBinding.Sender.vouched_signature}

{docstring MoleSpec.RequestBinding.Sender.vouched_signature_one}

{docstring MoleSpec.RequestBinding.Sender.binding_signature_keep}

{docstring MoleSpec.RequestBinding.Sender.binding_signature_std}

{docstring MoleSpec.RequestBinding.Sender.bound_and_vouched_signature_keep}

{docstring MoleSpec.RequestBinding.Sender.bound_and_vouched_signature_euf}

{docstring MoleSpec.RequestBinding.Sender.bound_and_vouched_signature}

{docstring MoleSpec.RequestBinding.Sender.connectionAuth}

{docstring MoleSpec.RequestBinding.Sender.vouched_connection}

{docstring MoleSpec.RequestBinding.Sender.vouched_connection_uf}

{docstring MoleSpec.RequestBinding.Sender.binding_connection_keep}

{docstring MoleSpec.RequestBinding.Sender.binding_connection_std}

{docstring MoleSpec.RequestBinding.Sender.bound_and_vouched_connection_keep}

{docstring MoleSpec.RequestBinding.Sender.bound_and_vouched_connection_std}

{docstring MoleSpec.RequestBinding.Sender.headersOnlyAuth}

{docstring MoleSpec.RequestBinding.Sender.binding_headersOnly_keep}

{docstring MoleSpec.RequestBinding.Sender.binding_headersOnly_std}

{docstring MoleSpec.RequestBinding.Sender.bearerScheme}

{docstring MoleSpec.RequestBinding.Sender.bearerScheme_complete}

{docstring MoleSpec.RequestBinding.Sender.bearerAuth}

{docstring MoleSpec.RequestBinding.Sender.binding_bearer_keep}

{docstring MoleSpec.RequestBinding.Sender.binding_bearer_std}

# Necessity and sharpness
%%%
tag := "reqbind-necessity"
%%%

{module}`MoleSpec.RequestBinding.Sender.Necessity` gives ten primary counterexamples (plus
companions) showing that each core requirement is necessary for _any_ complete `rp.msch` (MACs,
randomized signatures, or lookups—not only deterministic MACs). Four other drops—`rp.msch`
unforgeability in `Mode.commit`, `enc` injectivity in `hiding_prf`, a public constant salt
`SaltSource.const`, and the `used` replay check—are not separately modeled here.

::::scroll
:::table +header (align := left)
*
  * Dropped requirement
  * Primary theorem (+ companions)
  * Breaks
  * Queries
  * Result
*
  * `Mode.unbound`
  * {name}`unbound_resign`
  * Prop. 1 (`Bound`)
  * `≤ 3`
  * {badge "attack"}[Pr = 1]
*
  * Constant / colliding `com`
  * {name}`const_commit_resign`, {name}`colliding_commit_resign`
  * Prop. 1 (`Mode.commit`)
  * `≤ 3`
  * {badge "attack"}[Pr = 1]
*
  * `Mode.unbound`, `allowUnauth`
  * {name}`unbound_strip_unauth`
  * `RejectsUnauth`
  * `≤ 3`
  * {badge "attack"}[Pr = 1]
*
  * Colliding `ident`
  * {name}`same_ident_resign`
  * Prop. 1 (any mode)
  * `≤ 3`
  * {badge "attack"}[Pr = 1]
*
  * Missing method label
  * {name}`cross_method_resign`
  * Prop. 1 (any mode)
  * `≤ 3`
  * {badge "attack"}[Pr = 1]
*
  * Headers-only (`covers = hdr`)
  * {name}`headers_only_swap`, {name}`headers_only_swap_body`
  * Prop. 2 (any mode)
  * `≤ 6`
  * {badge "attack"}[Pr = 1]
*
  * Bearer / cookie token
  * {name}`bearer_swap`, {name}`bearer_swap_body`, {name}`bearerScheme_swap_body`
  * Prop. 2 (any mode)
  * `≤ 6`
  * {badge "attack"}[Pr = 1]
*
  * Unsalted commitment
  * {name}`unsalted_breaks_hiding` (+ `_guess`)
  * Prop. 3 (hiding)
  * `≤ 1`
  * {badge "attack"}[Adv = 1]
*
  * Shared key `k_rp = k`
  * {name}`shared_key_breaks_hiding` (+ `_guess`, `_eq`, `_ge`)
  * Prop. 3 (hiding)
  * `≤ 1`
  * {badge "sharp"}[1 / 1 − bind]
*
  * Reused salt (`SaltSource.fixed`)
  * {name}`repeated_salt_breaks_hiding` (+ `_eq`, `_ge`)
  * Prop. 3 (hiding)
  * `≤ 2`
  * {badge "sharp"}[1 / 1 − bind]
:::
::::

:::callout (kind := "note") (title := "Hypotheses and compressing-hash companions")
* *Completeness and consistency:* the binding and swap attacks assume `rp.msch.Complete`;
  `colliding_commit_resign`, `same_ident_resign`, `cross_method_resign`, and all swap attacks also
  assume `rp.salts.Consistent`, and `headers_only_swap*` assumes `scheme.Complete`.
  {name}`cross_method_resign` applies to any `methodOf`/`rawOf` (even {name}`MethodSeparated`;
  `_hdiff` is a distinct-method guard).
* *Single-use `σ` in `swapAttacker`:* `swapAttacker` intercepts `j`'s proof `σ` and submits it to
  the RP only _once_, so `jti` replay tracking does not block first-use interception (only reuse
  after `j`'s own POST arrives).
* *Support-wide `hne` vs. `1 - sameSaltBindAdv`:* the `= 1` hiding theorems assume a support-wide
  non-collision premise `hne` (stronger than computational binding, and not guaranteed for
  compressing SHA-256 over `2 ^ 256` keys or salts). The `_eq` and `_ge` companions assume only
  `id₀ ≠ id₁` (and `n₀ ≠ n₁` for repeated salt) and give exact `1 - sameSaltBindAdv` and
  `≥ 1 - Pr[bindingExperiment]` in `ℝ` (not truncated `ℝ≥0`), composing directly with
  {name}`draftHashCommitment_binding_le_hashColl` via `field_nontrivial`.
:::

```lean
example {CK C K PA V T : Type} [DecidableEq C]
    (keyGen : ProbComp CK) (hash : CK → OctetString → C)
    (openGen : ProbComp (FixedBytes 32))
    (msch : AuthScheme Unit K PA V T)
    (mkSpend : OctetString → C → V)
    (F : K → OctetString → FixedBytes 32)
    (nonce : OctetString) {id₀ id₁ : Deploy.Field}
    (hid : id₀ ≠ id₁) :
    let H := draftHashCommitment 32 keyGen hash openGen
    let B := toBindingAdv H id₀
      (sharedKeyCollRed msch F senderSaltInput
        nonce id₀ id₁)
    1 - Pr[hashCollExp keyGen hash fun ck =>
        (fun w =>
          (senderCommitInput w.opening₀.toList w.msg₀.val,
           senderCommitInput w.opening₁.toList w.msg₁.val))
          <$> B ck] ≤
      (sharedKeyHidingAdv H msch mkSpend F senderSaltInput
        (sharedKeyAttacker H F senderSaltInput
          nonce id₀ id₁) : ℝ) := by
  intro H B
  have h1 := shared_key_breaks_hiding_ge H field_nontrivial
    msch mkSpend F senderSaltInput nonce hid
  have h2 := draftHashCommitment_binding_le_hashColl 32
    keyGen hash openGen B
  exact (sub_le_sub_left h2 1).trans h1
```

{docstring MoleSpec.RequestBinding.Sender.isQueryBounded_postAsAttacker}

{docstring MoleSpec.RequestBinding.Sender.isQueryBounded_resignAttacker}

{docstring MoleSpec.RequestBinding.Sender.isQueryBounded_stripAttacker}

{docstring MoleSpec.RequestBinding.Sender.unbound_resign}

{docstring MoleSpec.RequestBinding.Sender.const_commit_resign}

{docstring MoleSpec.RequestBinding.Sender.colliding_commit_resign}

{docstring MoleSpec.RequestBinding.Sender.unbound_strip_unauth}

{docstring MoleSpec.RequestBinding.Sender.same_ident_resign}

{docstring MoleSpec.RequestBinding.Sender.cross_method_resign}

{docstring MoleSpec.RequestBinding.Sender.isQueryBounded_swapAttacker}

{docstring MoleSpec.RequestBinding.Sender.swap_breaks_vouchedBody}

{docstring MoleSpec.RequestBinding.Sender.headers_only_swap_body}

{docstring MoleSpec.RequestBinding.Sender.headers_only_swap}

{docstring MoleSpec.RequestBinding.Sender.bearerScheme_swap_body}

{docstring MoleSpec.RequestBinding.Sender.bearer_swap_body}

{docstring MoleSpec.RequestBinding.Sender.bearer_swap}

{docstring MoleSpec.RequestBinding.Sender.isQueryBounded_unsaltedAttacker}

{docstring MoleSpec.RequestBinding.Sender.unsalted_breaks_hiding}

{docstring MoleSpec.RequestBinding.Sender.unsalted_breaks_hiding_guess}

{docstring MoleSpec.RequestBinding.Sender.isQueryBounded_sharedKeyAttacker}

{docstring MoleSpec.RequestBinding.Sender.shared_key_breaks_hiding}

{docstring MoleSpec.RequestBinding.Sender.shared_key_breaks_hiding_guess}

{docstring MoleSpec.RequestBinding.Sender.sharedKeyCollRed}

{docstring MoleSpec.RequestBinding.Sender.shared_key_breaks_hiding_eq}

{docstring MoleSpec.RequestBinding.Sender.shared_key_breaks_hiding_ge}

{docstring MoleSpec.RequestBinding.Sender.isQueryBounded_repeatedSaltAttacker}

{docstring MoleSpec.RequestBinding.Sender.repeated_salt_breaks_hiding}

{docstring MoleSpec.RequestBinding.Sender.repeatedSaltCollRed}

{docstring MoleSpec.RequestBinding.Sender.repeated_salt_breaks_hiding_eq}

{docstring MoleSpec.RequestBinding.Sender.repeated_salt_breaks_hiding_ge}

# Honest traces and consistency witnesses
%%%
tag := "reqbind-witness"
%%%

{module}`MoleSpec.RequestBinding.Sender.Witness` checks non-degeneracy with honest-spend traces
(`honestSpendAdv`, `≤ 4` queries; `honestUnauthAdv`, `≤ 3` queries; note `_hmode` is unused in
{name}`honest_spend_commit` because consistency suffices in any mode) and instantiates the core
positive bounds and all ten primary necessity counterexamples on concrete finite types (companion
variants `colliding_commit_resign`, `*_body`, `*_guess`, and `*_eq`/`*_ge` are not separately
instantiated).

:::callout (kind := "caution") (title := "What the concrete Sender witnesses prove")
* *Soundness (`soundTypes`: `J = E = Fin 2`, `SenderId = Fin 4`):* {name}`Witness.pairCommit`
  outputs `(id, salt)` (perfectly binding) alongside {name}`Deploy.lookup` (`ufAdv = 0`), giving
  `Pr = 0` for every adversary; {name}`Witness.vouched_connection_eq_zero` invokes
  {name}`vouched_connection_uf`.
* *Signatures ({name}`Witness.echoSig`):* `echoSig` is a hypothesis-inhabitation witness only,
  _not_ EUF-CMA-secure (a 0-query forger outputting `(m, some m)` wins with probability `1`).
  {name}`Witness.vouched_signature_of_scheme` is parametric in any `Signature.Scheme` (`N = 2`,
  `dg = id`); {name}`Witness.vouched_signature_zero_query_eq_zero` holds only for the trivial
  adversary `fun _ => pure ()`; and {name}`Witness.binding_signature_eq_zero` uses `VK = Unit`.
* *Hiding and same-salt binding ({name}`Witness.xorCommit`, {name}`Witness.tablePrf`,
  {name}`Witness.tableMac`):* `xorCommit` computes `x + r` in `Fin 2` with uniform `r`, achieving
  _both_ perfect hiding and `sameSaltBindAdv = 0` (on `xorTypes`, `J = E = Unit`,
  `SenderId = Fin 2`), while failing distinct-opening `bindingExperiment` with probability `1`
  ({name}`Witness.xor_bindingExperiment_eq_one`). {name}`Witness.tableMac` produces a 1-bit tag
  and is _not_ unforgeable; it is used solely in hiding witnesses where the Moderator already holds
  `k`. {name}`Witness.hiding_fresh_eq_zero` invokes {name}`hiding_fresh_eq`, and
  {name}`Witness.hiding_prf_draft_fixed_eq_zero` covers 32-octet `FixedBytes 32` nonces.
:::

```lean
example :
    Pr[bindingExp (Witness.soundRp .unbound)
        Witness.soundConn (resignAttacker 0 0 false)] = 1 ∧
    Pr[bindingExp (Witness.soundRp .commit)
        Witness.soundConn (resignAttacker 0 0 false)] = 0 ∧
    Pr[bindingExp (Witness.soundRp .keep)
        Witness.soundConn (resignAttacker 0 0 false)] = 0 :=
  ⟨Witness.unbound_resign_eq_one,
   Witness.binding_std_eq_zero _,
   Witness.binding_keep_eq_zero _⟩

example (B : Unit →
    ProbComp (Option (Fin 2 × Fin 2 × Fin 2))) :
    sameSaltBindAdv Witness.xorCommit B = 0 ∧
    Pr[(Witness.xorCommit.toScheme
        Witness.fin2_nontrivial).bindingExperiment
      (fun _ => pure ⟨0, 0, 0, 1, 1⟩)] = 1 :=
  ⟨Witness.xorCommit_sameSaltBindAdv_eq_zero B,
   Witness.xor_bindingExperiment_eq_one⟩

example :
    let F := Witness.tablePrf (Fin 4) (Fin 2)
    let A : HideAdversary Unit Unit (Fin 4 → Fin 2)
        (Fin 4) (Fin 2) (Fin 2) (Fin 2) :=
      sharedKeyAttacker Witness.xorCommit F id 0 0 1
    sharedKeyHidingAdv Witness.xorCommit
        (Witness.tableMac (Fin 4)) Prod.mk F id A = 1 ∧
    senderHidingAdv Witness.xorCommit
        (Witness.tableMac (Fin 4)) Prod.mk
        (SaltSource.prf (ProbComp.uniform (Fin 4 → Fin 2))
          F id) A = 0 :=
  ⟨Witness.shared_key_breaks_hiding_eq_one,
   Witness.hiding_prf_eq_zero _
     (isQueryBounded_sharedKeyAttacker
       Witness.xorCommit _ id 0 0 1)⟩
```

{docstring MoleSpec.RequestBinding.Sender.isQueryBounded_honestSpendAdv}

{docstring MoleSpec.RequestBinding.Sender.isQueryBounded_honestUnauthAdv}

{docstring MoleSpec.RequestBinding.Sender.honest_spend_keep}

{docstring MoleSpec.RequestBinding.Sender.honest_spend_commit}

{docstring MoleSpec.RequestBinding.Sender.honest_unauth_succeeds}

{docstring MoleSpec.RequestBinding.Sender.Witness.pairCommit}

{docstring MoleSpec.RequestBinding.Sender.Witness.pairCommit_binding_eq_zero}

{docstring MoleSpec.RequestBinding.Sender.Witness.honest_spend_keep_eq_one}

{docstring MoleSpec.RequestBinding.Sender.Witness.honest_spend_commit_eq_one}

{docstring MoleSpec.RequestBinding.Sender.Witness.honest_unauth_succeeds_eq_one}

{docstring MoleSpec.RequestBinding.Sender.Witness.binding_keep_eq_zero}

{docstring MoleSpec.RequestBinding.Sender.Witness.binding_std_eq_zero}

{docstring MoleSpec.RequestBinding.Sender.Witness.vouched_connection_eq_zero}

{docstring MoleSpec.RequestBinding.Sender.Witness.bound_and_vouched_connection_eq_zero}

{docstring MoleSpec.RequestBinding.Sender.Witness.echoSig}

{docstring MoleSpec.RequestBinding.Sender.Witness.echoSig_correct}

{docstring MoleSpec.RequestBinding.Sender.Witness.digestAdv_id_eq_zero}

{docstring MoleSpec.RequestBinding.Sender.Witness.vouched_signature_of_scheme}

{docstring MoleSpec.RequestBinding.Sender.Witness.vouched_signature_le}

{docstring MoleSpec.RequestBinding.Sender.Witness.vouched_signature_zero_query_eq_zero}

{docstring MoleSpec.RequestBinding.Sender.Witness.honest_spend_signature_eq_one}

{docstring MoleSpec.RequestBinding.Sender.Witness.binding_signature_eq_zero}

{docstring MoleSpec.RequestBinding.Sender.Witness.xorCommit}

{docstring MoleSpec.RequestBinding.Sender.Witness.xorCommit_perfectlyHiding}

{docstring MoleSpec.RequestBinding.Sender.Witness.xorCommit_hiding_eq_zero}

{docstring MoleSpec.RequestBinding.Sender.Witness.xorCommit_sameSaltBindAdv_eq_zero}

{docstring MoleSpec.RequestBinding.Sender.Witness.xor_bindingExperiment_eq_one}

{docstring MoleSpec.RequestBinding.Sender.Witness.tablePrf}

{docstring MoleSpec.RequestBinding.Sender.Witness.tablePrf_advantage_eq_zero}

{docstring MoleSpec.RequestBinding.Sender.Witness.tableMac}

{docstring MoleSpec.RequestBinding.Sender.Witness.hiding_fresh_eq_zero}

{docstring MoleSpec.RequestBinding.Sender.Witness.hiding_prf_eq_zero}

{docstring MoleSpec.RequestBinding.Sender.Witness.hiding_prf_draft_fixed_eq_zero_of_len}

{docstring MoleSpec.RequestBinding.Sender.Witness.hiding_prf_draft_fixed_eq_zero}

{docstring MoleSpec.RequestBinding.Sender.Witness.xor_binding_std_sameSalt_eq_zero}

{docstring MoleSpec.RequestBinding.Sender.Witness.unbound_resign_eq_one}

{docstring MoleSpec.RequestBinding.Sender.Witness.const_commit_resign_eq_one}

{docstring MoleSpec.RequestBinding.Sender.Witness.unbound_strip_unauth_eq_one}

{docstring MoleSpec.RequestBinding.Sender.Witness.same_ident_resign_eq_one}

{docstring MoleSpec.RequestBinding.Sender.Witness.crossMethod_separated}

{docstring MoleSpec.RequestBinding.Sender.Witness.cross_method_resign_eq_one}

{docstring MoleSpec.RequestBinding.Sender.Witness.headers_only_swap_eq_one}

{docstring MoleSpec.RequestBinding.Sender.Witness.bearer_swap_eq_one}

{docstring MoleSpec.RequestBinding.Sender.Witness.unsalted_breaks_hiding_eq_one}

{docstring MoleSpec.RequestBinding.Sender.Witness.shared_key_breaks_hiding_eq_one}

{docstring MoleSpec.RequestBinding.Sender.Witness.repeated_salt_breaks_hiding_eq_one}
