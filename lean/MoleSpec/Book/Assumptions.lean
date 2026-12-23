import VersoManual
import MoleSpec
import MoleSpec.Book.Style

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean
open MoleSpec.Book.Style

open Cslib Cslib.Crypto
open MoleSpec

#doc (Manual) "Assumptions and Axiom Ledger" =>
%%%
tag := "assumptions"
shortTitle := "Assumptions"
%%%

This chapter is a reference for specification authors and reviewers. It collects every security
and privacy goal in one place, links each to its Lean theorem (hover any name for its exact
signature, or click to jump to its documentation box), separates what is *discharged* from what
remains *assumed*, tabulates concrete query overhead, and states the axiom-audit contract.

# Security and privacy goal catalog
%%%
tag := "goal-catalog"
%%%

## Endorsement layer (`VOLE-IHAT`)
%%%
tag := "catalog-endorsement"
%%%

All Endorsement theorems live in `MoleSpec.Endorsement` (see {ref "endorsement"}[Endorsements]).
Here `N` is the number of honest Anchors, `q` is the issuance-query budget, `u` is the number of
scheduled issuances, and `v` is the number of scheduled presentations.

::::scroll
:::table +header (align := left)
*
  * Goal
  * Lean theorem
  * Key hypotheses
  * Bound & status
  * Queries / loss
*
  * `H1` (key secrecy)
  * {name Endorsement.H1}`H1`, {name Endorsement.H1_discharge}`H1_discharge`
  * {name Endorsement.IhatPrivScheme}`IhatPrivScheme`; valid batch
    {name Endorsement.Schedule}`Schedule`; `|NfKey| ≤ |Nullifier|`
  * {badge "proved"}[Discharged] `1/|NfKey| + primitiveCost`
  * `v` ZK, `u` Com, `u` × `≤ v + 1` PRF
*
  * `S1` (traceability)
  * {name Endorsement.S1}`S1`
  * Fixed `m`, `policy`; `WellFormed`; all-honest Anchor Set; `g = 0`
  * {badge "proved"}[Discharged] `≤ ihatOneMoreAdv`
  * `q` issue; `N ×` sig loss on discharge
*
  * `S2` (multishow)
  * {name Endorsement.S2}`S2`
  * Fixed `m`, `policy`; `WellFormed`; all-honest Anchor Set; `L * g < a`
  * {badge "proved"}[Discharged] `≤ ihatOneMoreAdv`
  * `q` issue; `N ×` sig loss on discharge
*
  * `S3a` (request bind)
  * {name Endorsement.S3a}`S3a` ({name Endorsement.S3a_ideal}`S3a_ideal`)
  * Fixed {name Endorsement.Target}`Target`; same nullifier; `IhatPrivScheme` for discharge
  * {badge "proved"}[Discharged] `≤ ihatMalleateAdv + crAdv`
  * 1 ZK, 1 sim-ext, 1 Com, 1 PRF, 1 CR
*
  * `S3b` (origin bind)
  * {name Endorsement.S3b}`S3b` ({name Endorsement.S3b_ideal}`S3b_ideal`)
  * Fixed {name Endorsement.Target}`Target`; same nullifier; `IhatPrivScheme` for discharge
  * {badge "proved"}[Discharged] `≤ ihatMalleateAdv + crAdv`
  * 1 ZK, 1 sim-ext, 1 Com, 1 PRF, 1 CR
*
  * `P_GRANT` (grant & Anchor hiding)
  * {name Endorsement.P_GRANT}`P_GRANT`
  * `IhatPrivScheme`; batch `Schedule` (`v = 1`), shared public metadata
  * {badge "proved"}[Discharged] `≤ 2 * ihatSimAdv`
  * `2 ×` max of (1 ZK, `u` Com, `u` × `≤ 1` PRF)
*
  * `P_CROSS` (cross-Moderator)
  * {name Endorsement.P_CROSS}`P_CROSS`
  * `IhatPrivScheme`; {name Endorsement.CrossChallenge}`CrossChallenge` (`v = 2`, `fresh`)
  * {badge "proved"}[Discharged] `≤ 2 * ihatSimAdv`
  * `2 ×` max of (2 ZK, `u` Com, `u` × `≤ 2` PRF)
*
  * `P_MULTI` (multishow privacy)
  * {name Endorsement.P_MULTI}`P_MULTI`
  * `IhatPrivScheme`; {name Endorsement.MultiChallenge}`MultiChallenge` (`v ≥ 2`, `fresh`)
  * {badge "proved"}[Discharged] `≤ 2 * ihatSimAdv`
  * `2 ×` max of (`v` ZK, `u` Com, `u` × `≤ v` PRF)
:::
::::

## Moderation and authenticator layers
%%%
tag := "catalog-moderation"
%%%

All Moderation theorems live in `MoleSpec.Moderation` (see
{ref "moderation"}[The Moderation Protocol]). Here `n` is the number of protocol requests made by
the adversary `A`, and `ufAdv` abbreviates `auth.ufAdv (D.reduction A)`.

::::scroll
:::table +header (align := left)
*
  * Goal
  * Lean theorem
  * Required `Fixes` / hypotheses
  * Bound & status
  * Auth queries
*
  * `S5` (single-use nf)
  * {name Moderation.S5_game_eq_zero}`S5_game_eq_zero`
  * None (honest Moderators; any RP corruptions)
  * {badge "zero"}[Pr = 0]
  * Unconditional
*
  * Spend-ctx auth
  * {name Moderation.spend_context_game_le}`spend_context_game_le`
  * Uncorrupted `D.keyOf pr.origin`
  * {badge "proved"}[≤ ufAdv]
  * `≤ 2 * n`
*
  * `S7` (receipt auth)
  * {name Moderation.S7_game_le}`S7_game_le`
  * Uncorrupted `D.keyOf q.rp` (full receipt incl. tag)
  * {badge "proved"}[≤ ufAdv]
  * `≤ 2 * n`
*
  * `S8` (no RP replay)
  * {name Moderation.S8_game_eq_zero}`S8_game_eq_zero`
  * `spendNonce = true`
  * {badge "zero"}[Pr = 0]
  * Unconditional
*
  * `S9` (origin, strict)
  * {name Moderation.S9_game_eq_zero}`S9_game_eq_zero`
  * `origin = true`
  * {badge "zero"}[Pr = 0]
  * Unconditional
*
  * `S9` (origin, general)
  * {name Moderation.S9_game_le}`S9_game_le`
  * `origin = true ∨ Injective D.keyOf`; uncorrupted keys
  * {badge "proved"}[≤ ufAdv]
  * `≤ 2 * n`
*
  * `S10` (one-update)
  * {name Moderation.S10_game_le}`S10_game_le`
  * `zeroDefault = true`, `oneUpdate = true`; uncorrupted key
  * {badge "proved"}[≤ ufAdv]
  * `≤ 2 * n`
*
  * `S10` (nonce path)
  * {name Moderation.S10_game_nonce_le}`S10_game_nonce_le`
  * `zeroDefault`, `spendNonce`, (`origin ∨ Injective keyOf`); uncorrupted key
  * {badge "proved"}[≤ ufAdv]
  * `≤ 2 * n`
*
  * `S10b` (refund auth)
  * {name Moderation.S10b_game_le}`S10b_game_le`
  * Uncorrupted `D.keyOf u.presentation.origin`
  * {badge "proved"}[≤ ufAdv]
  * `≤ 2 * n`
*
  * `u16` update cap
  * {name Moderation.refund_cap_game_eq_zero}`refund_cap_game_eq_zero`
  * None (any RP corruptions; plus
    {name Moderation.Deployment.CapOk.exists_update_le}`exists_update_le`)
  * {badge "zero"}[Pr = 0]
  * Unconditional
*
  * `u16` credited cap
  * {name Moderation.credited_cap_game_eq_zero}`credited_cap_game_eq_zero`
  * `oneUpdate = true` (any RP corruptions)
  * {badge "zero"}[Pr = 0]
  * Unconditional
*
  * `u16` cap (nonce)
  * {name Moderation.credited_cap_nonce_game_le}`credited_cap_nonce_game_le`
  * `zeroDefault`, `spendNonce`, (`origin ∨ Injective keyOf`); uncorrupted key
  * {badge "proved"}[≤ ufAdv]
  * `≤ 2 * n`
*
  * Refund conservation
  * {name Moderation.refund_conservation_game_eq_zero}`refund_conservation_game_eq_zero`
  * `oneUpdate = true` (any RP corruptions)
  * {badge "zero"}[Pr = 0]
  * Unconditional
:::
::::

# Discharged versus assumed
%%%
tag := "primitive-ledger"
%%%

No theorem in this book assumes a cryptographic primitive is "secure" as a Lean axiom. Instead,
every concrete bound reduces a protocol goal to named primitive experiments. The first table lists
*intermediate* advantages that are already discharged inside `MoleSpec`; the second lists the
*leaf* assumptions where the formal reductions stop.

## Discharged intermediate notions
%%%
tag := "discharged-notions"
%%%

::::scroll
:::table +header (align := left)
*
  * Intermediate notion
  * Discharged by
  * Reduced to
*
  * {name Endorsement.ihatOneMoreAdv}`ihatOneMoreAdv`
  * {name Endorsement.ihatOneMoreAdv_le}`ihatOneMoreAdv_le`
  * `N ×` sig EUF-CMA + tag collision + com binding + redeem extraction
*
  * {name Endorsement.ihatMalleateAdv}`ihatMalleateAdv`
  * {name Endorsement.malleability_discharge}`malleability_discharge`
  * sim-extract + `uniformTarget` + com hiding + 1-query PRF + 1-query ZK
*
  * {name Endorsement.crAdv}`crAdv`
  * {name Endorsement.crAdv_le}`crAdv_le`
  * Collision of `H.red` (16 B) + collision of `H.digest` (32 B)
*
  * {name Endorsement.simGap}`simGap`, {name Endorsement.ihatSimAdv}`ihatSimAdv`
  * {name Endorsement.simGap_le}`simGap_le`, {name Endorsement.ihatSimAdv_le}`ihatSimAdv_le`
  * ZK (`proof_hop`) + `u ×` com hiding (`commitment_hop`) + `u` single-key PRFs (`rf_hop`)
*
  * {name AuthScheme.ufAdv}`ufAdv` (role split)
  * {name AuthScheme.ufAdv_le_ufRoleAdv_add_roleSepAdv}`ufAdv_le_ufRoleAdv_add_roleSepAdv`
  * `ufRoleAdv + roleSepAdv` (same adversary, same run)
*
  * `ufAdv` of {name Deploy.macTagged}`macTagged`
  * {name Deploy.macTagged_ufAdv}`macTagged_ufAdv`
  * {name Deploy.Mac.sufAdv}`Mac.sufAdv` over `I` (exact equality)
*
  * `ufAdv` of {name Deploy.macPerRole}`macPerRole`
  * {name Deploy.macPerRole_ufAdv_eq_sufAdv}`macPerRole_ufAdv_eq_sufAdv`
  * {name Deploy.Mac.sufAdv}`Mac.sufAdv` over `I × AuthRole` (exact equality)
*
  * `ufAdv` of {name Deploy.sigTagged}`sigTagged`
  * {name Deploy.sig_suf_ufAdv}`sig_suf_ufAdv`
  * {name Deploy.Sig.sufAdv}`Sig.sufAdv` over `I` (exact equality)
*
  * `ufAdv` of {name Deploy.lookup}`lookup`
  * {name Deploy.lookup_ufAdv}`lookup_ufAdv`
  * `0` (no cryptographic assumption)
:::
::::

## Leaf cryptographic assumptions
%%%
tag := "leaf-assumptions"
%%%

::::scroll
:::table +header (align := left)
*
  * Primitive
  * Experiment / advantage
  * Used by
  * Status
*
  * Salted Anchor signature
  * Single-key `eufCmaExperiment` on `tag(c, ctx_iss)`
  * `S1`, `S2`
  * {badge "assumed"}[Assumed]
*
  * Issuance tag function
  * `ihatTagCollisionExperiment` on `(c, ctx_iss)`
  * `S1`, `S2`
  * {badge "assumed"}[Assumed]
*
  * Blind commitment (binding)
  * `bindingExperiment` on `(nfKey, ctx_iss)`
  * `S1`, `S2`
  * {badge "assumed"}[Assumed]
*
  * Blind commitment (hiding)
  * Single-message `hidingExperiment`
  * `S3a`, `S3b`, `H1`, `P_*`
  * {badge "assumed"}[Assumed]
*
  * Redemption proof (extraction)
  * `multiExtractFailExperiment` (straight-line `ext`)
  * `S1`, `S2`
  * {badge "assumed"}[Assumed]
*
  * Redemption proof (sim-ext)
  * `simExtractFailExperiment` (1 simulated proof)
  * `S3a`, `S3b`
  * {badge "assumed"}[Assumed]
*
  * Redemption proof (ZK)
  * {name Endorsement.zkAdv}`zkAdv` (multi-theorem)
  * `S3a`, `S3b`, `H1`, `P_*`
  * {badge "assumed"}[Assumed]
*
  * Nullifier PRF (`deriveNf`)
  * Single-key finite `PRF.advantage`
  * `S3a`, `S3b`, `H1`, `P_*`
  * {badge "assumed"}[Assumed]
*
  * Nullifier preimage resistance
  * {name Endorsement.uniformTarget}`uniformTarget` (chosen key allowed)
  * `S3a`, `S3b`
  * {badge "assumed"}[Assumed]
*
  * Origin & request hashes
  * `H.red` (16 B) and `H.digest` (32 B) collisions
  * `S3a`, `S3b`
  * {badge "assumed"}[Assumed]
*
  * Deployment MAC (e.g. HMAC)
  * {name Deploy.Mac.sufAdv}`Mac.sufAdv` (multi-key, adaptive corrupt)
  * `S7`, `S9`, `S10`, `S10b`, spend-ctx
  * {badge "assumed"}[Assumed]
*
  * Deployment signature
  * {name Deploy.Sig.sufAdv}`Sig.sufAdv` (SUF-CMA, multi-key, corrupt)
  * `S7`, `S9`, `S10`, `S10b`, spend-ctx
  * {badge "assumed"}[Assumed]
:::
::::

## Modeling boundaries (outside the proofs)
%%%
tag := "modeling-boundaries"
%%%

* *No UOV random-oracle bridge:* `cfg.mint.sig` is treated as a salted hash-and-sign scheme;
  reducing it to raw UOV plus `Keccak-p[800,12]` in the random-oracle model is outside this repo.
* *No running-time model:* bounds are concrete and count oracle queries, without Turing-machine
  or polynomial-time wrappers. Every reduction is an explicit program, so its runtime overhead is
  inspected by reading its definition.
* *Draft-version alignment:* `Endorsement` models the salted, proof-free, late-binding variant,
  not the older fixed-context `IssueRelation` in `draft-authors-mole-vole-ihat`.
* *Static batch schedules & single targets:* `P_GRANT`, `P_CROSS`, `P_MULTI`, and `H1` fix the
  schedule before issuance (no adaptive rescheduling) and assume all-or-nothing batch
  finalization. `S1`/`S2` are per fixed Moderator and policy; `S3a`/`S3b` are per fixed target
  presentation and nullifier.
* *Transport, timing, and configuration consistency:* HTTPS, network-level anonymity, timing
  correlation between issuance and redemption, holdbacks, and globally consistent retrieval of
  {name}`ModeratorConfig` are assumed outside the games.
* *Moderation-layer simplifications:* `Moderation` assumes honest Moderators, restricts amounts to
  `U16` with `amount ≤ spend` (no net-positive top-ups), uses per-RP counter nonces, and in
  {name Deploy.Sig.auth}`Sig.auth` stores one `(SK, VK)` pair per key index.

# Concrete query-overhead index
%%%
tag := "query-overhead"
%%%

Every oracle-querying reduction in `MoleSpec` ships with a machine-checked `IsQueryBounded`
theorem:

::::scroll
:::table +header (align := left)
*
  * Reduction theorem
  * Input budget
  * Output budget
  * Target oracle
*
  * {name Endorsement.oneMoreReduction_queries}`oneMoreReduction_queries`
  * `q`
  * `q`
  * `IHAT-OMUF` issuance (`N` Anchors)
*
  * {name Endorsement.signing_queries}`signing_queries`
  * `q`
  * `q`
  * Single-key signature (`N ×` adv loss)
*
  * {name Endorsement.bindingZK_queries}`bindingZK_queries`
  * —
  * `1`
  * Proof / simulator oracle
*
  * {name Endorsement.extractReduction_queries}`extractReduction_queries`
  * —
  * `1`
  * Simulation-extraction oracle
*
  * {name Endorsement.targetPRF_queries}`targetPRF_queries`
  * —
  * `1`
  * Single-point PRF oracle
*
  * {name Endorsement.privacyZK_queries}`privacyZK_queries`
  * `v` shows
  * `v`
  * Proof / simulator oracle
*
  * {name Endorsement.hideReduction_queries}`hideReduction_queries`
  * `u` grants
  * `u`
  * Left-or-right commitment (`u ×` loss)
*
  * {name Endorsement.rfCost_queries}`rfCost_queries`
  * `w` coords
  * `w` (`v` or `v + 1`)
  * Each of `u` single-key PRF hybrids
*
  * {name Auth.Adversary.isQueryBounded_comap}`Adversary.isQueryBounded_comap`
  * `n`
  * `n`
  * Encoded `Auth.game`
*
  * {name Deploy.Mac.isQueryBounded_uncurryAdversary}`Mac.isQueryBounded_uncurryAdversary`
  * `n`
  * `3 * n`
  * `Mac` over `I × AuthRole`
*
  * {name Deploy.Sig.isQueryBounded_unpadAdversary}`Sig.isQueryBounded_unpadAdversary`
  * `n`
  * `n`
  * Unpadded `Sig`
*
  * {name Moderation.Deployment.isQueryBounded_reduction}`Deployment.isQueryBounded_reduction`
  * `n`
  * `2 * n`
  * `Auth.game` on `Moderation.Msg`
:::
::::

Query bounds compose cleanly. For example, running an `n`-request moderation adversary over an
encoded per-role MAC makes at most `3 * (2 * n)` queries to the underlying multi-key MAC:

```lean
example {I K M R Nf T W β : Type}
    [DecidableEq M] [DecidableEq R]
    [DecidableEq Nf] [DecidableEq T]
    (D : Moderation.Deployment I M R)
    (enc : Moderation.Msg M R Nf T → AuthRole × W)
    (A : Moderation.Adversary
      (AuthRole → K) Unit M R Nf T β)
    {n : ℕ} (hA : ∀ pub, (A pub).IsQueryBounded n) :
    (Deploy.Mac.uncurryAdversary
      ((D.reduction A).comap enc) ()).IsQueryBounded
      (3 * (2 * n)) :=
  Deploy.Mac.isQueryBounded_uncurryAdversary
    (Auth.Adversary.isQueryBounded_comap enc
      (D.isQueryBounded_reduction hA)) ()
```

# Pending: Credential and three-layer composition
%%%
tag := "pending-layers"
%%%

:::callout (kind := "pending") (title := "Not yet included in this revision")
The entry-point modules {module}`MoleSpec.Credential` and {module}`MoleSpec.Composed` are
currently empty placeholders in `lean/MoleSpec/`. Their theorems and matching chapters will be
added next; none of the rows below is claimed as proved yet.
:::

::::scroll
:::table +header (align := left)
*
  * Layer
  * Planned goal
  * Intended statement
  * Status
*
  * Credential (`VOLE-ACT`)
  * `H2`, `S4`
  * Full 16-bit credit conservation at each uncorrupted Moderator (with `CorruptModerator`),
    specializing to binary {name}`Standing` (`ok` / `blocked`).
  * {badge "pending"}[Pending]
*
  * Credential (`VOLE-ACT`)
  * `S5` (credential)
  * Per-Moderator single-use Credential nullifier (probability `0`).
  * {badge "pending"}[Pending]
*
  * Credential (`VOLE-ACT`)
  * `S6`
  * Zero-balance / revocation sticks (`0 - s` underflow impossibility for `s ≥ 1`).
  * {badge "pending"}[Pending]
*
  * Credential (`VOLE-ACT`)
  * `P_CRED`
  * Update-chain unlinkability under the selective-failure rule, plus a probability-1
    selective-failure linking counterexample and 3-hop simulation discharge.
  * {badge "pending"}[Pending]
*
  * Composed (3-layer)
  * End-to-end spend cap
  * Total RP spends bounded by `init_bal * L * (#Anchor grants) + authorized refunds`, via
    explicit single-primitive reductions.
  * {badge "pending"}[Pending]
*
  * Composed (3-layer)
  * End-to-end binding, revocation, privacy
  * Unified `S3a`/`S3b`/`S7`/`S9`, `S6`/`S10`/`S10b`, and `P_GRANT`/`P_CROSS`/`P_MULTI`/`P_CRED`
    across Endorsement, Credential, and Moderation.
  * {badge "pending"}[Pending]
:::
::::

# The axiom-audit contract
%%%
tag := "axiom-audit"
%%%

Continuous integration and local verification enforce three checks from `lean/`:

```
lake build --wfail
lake env lean scripts/CheckAxioms.lean
lake exe mole-spec-book
```

`scripts/CheckAxioms.lean` inspects *every* declaration stored in every compiled `MoleSpec.*`
module—including instances, generated declarations, and private helper lemmas—excluding only the
prose and examples under `MoleSpec.Book.*`. It enforces two invariants:

1. *Standard axioms only:* every declaration's transitive axiom set is a subset of
   {lean}`propext`, {lean}`Classical.choice`, and {lean}`Quot.sound`. Any unfinished proof
   (`sorryAx`), any `native_decide` compiler-trust axiom, and any custom `axiom` declaration
   causes the script to list the offending declaration and exit with status `1`.
2. *Headline registry:* every one of the 108 registered headline names exists and is a theorem
   (`Architecture`: 5, `Games`: 6, `Endorsement`: 26, `Auth`: 6, `Deploy`: 25, `Moderation`: 40),
   so deleting or renaming a cited theorem fails the build.

:::callout (kind := "note") (title := "What the audit does not check")
`CheckAxioms.lean` reads compiled `.olean` modules rather than running a second independent
kernel, and it cannot verify that a Lean definition matches the English text of an Internet-Draft
or that a theorem's hypotheses are satisfiable. Draft alignment is checked by reading each
definition beside its cited section; satisfiability is checked by the concrete `Witness`
namespaces in {ref "endorsement-witness"}[Endorsements] and
{ref "moderation-witness"}[The Moderation Protocol].
:::
