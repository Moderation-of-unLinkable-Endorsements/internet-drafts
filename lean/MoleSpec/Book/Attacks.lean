import VersoManual
import MoleSpec
import MoleSpec.Book.Style

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean
open MoleSpec.Book.Style

open Cslib Cslib.Crypto Cslib.Probability
open MoleSpec

#doc (Manual) "Counterexamples and Sharpness" =>
%%%
tag := "attacks"
shortTitle := "Counterexamples"
%%%

A positive theorem tells a specification author that a set of rules is _sufficient_. It does not
say whether a rule can be simplified away, or whether a subtle hypothesis is doing real work.
Every layer in `MoleSpec` therefore pairs its security theorems with explicit counterexamples:
drop one bound input, one encoding label, one `Fixes` flag, or strong unforgeability, and an
explicit adversary breaks the corresponding game with probability `1` (or exact advantage
`1 - Pr[collision]`).

# Before-and-after catalog
%%%
tag := "attacks-catalog"
%%%

## Endorsement layer
%%%
tag := "attacks-endorsement"
%%%

::::scroll
:::table +header (align := left)
*
  * Gap / dropped input
  * Goal
  * Before (counterexample)
  * After (repair & bound)
*
  * `challenge_digest` omits request bytes
  * `S3a`
  * {badge "attack"}[Pr = 1]
    {name Endorsement.unboundDigest_S3a_prob_one}`unboundDigest_S3a_prob_one`
  * Hash exact `IssuanceRequest` bytes → {name Endorsement.S3a}`S3a`
*
  * Proof verifier ignores `challenge_digest`
  * `S3a`
  * {badge "attack"}[Pr = 1]
    {name Endorsement.unboundChallengeDigest_breaks_S3}`unboundChallengeDigest_breaks_S3`
  * Bind `chal` in proof statement →
    {name Endorsement.malleability_discharge}`malleability_discharge`
*
  * Fixed `ctx_red` across origins (replay)
  * `S3b`
  * {badge "attack"}[Pr = 1] {name Endorsement.fixedCtxRed_S3b_prob_one}`fixedCtxRed_S3b_prob_one`
  * Derive `ctx_red` from origin → {name Endorsement.S3b}`S3b`
*
  * Fixed `ctx_red` (or `deriveNf` ignores it)
  * `P_CROSS`
  * {badge "sharp"}[1 − Pr(col)]
    {name Endorsement.fixedCtxRed_breaks_P_CROSS}`fixedCtxRed_breaks_P_CROSS`
    ({badge "attack"}[Pr = 1] {name Endorsement.crossModLink_prob_one}`crossModLink_prob_one`)
  * Distinct `ctx_red` per origin →
    {name Endorsement.separatedCtxRed_P_CROSS}`separatedCtxRed_P_CROSS`
*
  * `tag` omits `ctx_iss`
  * Tag CR / `rel`
  * {badge "attack"}[Pr = 1]
    {name Endorsement.ctxFreeTag_collision_prob_one}`ctxFreeTag_collision_prob_one`;
    {name Endorsement.ctxFreeTag_grant_transfer}`ctxFreeTag_grant_transfer`
  * Include `ctx_iss` in `tag(c, ctx_iss)` → {name Endorsement.ihatOneMoreAdv_le}`ihatOneMoreAdv_le`
*
  * Signature verifier ignores `salt`
  * Sig integrity
  * {badge "sharp"}[∃ sig' ≠ sig]
    {name Endorsement.unboundSalt_response_malleable}`unboundSalt_response_malleable`
  * Verify `salt` inside `verifyBody` (see
    {name Endorsement.unsaltedTag_collision_ablation}`unsaltedTag_collision_ablation`)
:::
::::

## Credential layer
%%%
tag := "attacks-credential"
%%%

::::scroll
:::table +header (align := left)
*
  * Gap / dropped rule
  * Goal
  * Before (counterexample)
  * After (repair & bound)
*
  * `PairRule.individual` (selective failure)
  * `P_CRED`
  * {badge "attack"}[Adv = 1]
    {name Credential.selective_failure_links}`selective_failure_links`,
    {name Credential.selective_failure_links_voleAct}`selective_failure_links_voleAct`
    (7 queries)
  * `.joint` (with `sameRefund`) or `.retire` →
    {name Credential.pCredAdv_voleAct_le}`pCredAdv_voleAct_le`
*
  * Tag omits `is_init` (`noInit`)
  * `S4`
  * {badge "attack"}[Pr = 1]
    {name Credential.noInit_breaks_conservation}`noInit_breaks_conservation`,
    {name Credential.noInit_breaks_s4}`noInit_breaks_s4` (2 queries)
  * Bind `is_init` in `TagMsg` → {name Credential.s4_voleAct}`s4_voleAct`
*
  * No `ctx_cred` in `Com` or `Tag` (`noCtx`)
  * `S4`
  * {badge "attack"}[Pr = 1]
    {name Credential.noCtx_breaks_conservation}`noCtx_breaks_conservation`,
    {name Credential.noCtx_breaks_s4}`noCtx_breaks_s4` (2 queries)
  * Bind `ctx_cred` (`Binding.full`) → {name Credential.s4_voleAct}`s4_voleAct`
*
  * Cross-context replay (`noCtx`)
  * Total `S4`
  * {badge "attack"}[Pr = 1]
    {name Credential.noCtx_double_spend}`noCtx_double_spend` (3 queries, `2 > 1`)
  * Bind `ctx_cred` (`Binding.full`) →
    {name Credential.actConservationAdv_voleAct_le}`actConservationAdv_voleAct_le`
*
  * Modular balance check (`noRange`)
  * `S6`
  * {badge "attack"}[Pr = 1]
    {name Credential.noRange_breaks_revocation}`noRange_breaks_revocation`,
    {name Credential.noRange_breaks_s6}`noRange_breaks_s6` (3 queries)
  * Integer `t + x = t' + s ∧ t' < 2^w` → {name Credential.s6_voleAct}`s6_voleAct`
*
  * Modular balance check (`noRange`)
  * `S4`
  * {badge "attack"}[Pr = 1]
    {name Credential.noRange_breaks_conservation}`noRange_breaks_conservation` (2 queries)
  * Integer `t + x = t' + s ∧ t' < 2^w` → {name Credential.s4_voleAct}`s4_voleAct`
:::
::::

## Encodings and authenticator deployments
%%%
tag := "attacks-deploy"
%%%

::::scroll
:::table +header (align := left)
*
  * Gap / dropped requirement
  * Property
  * Before (counterexample)
  * After (repair & bound)
*
  * Cross-role encoding collision
  * `roleSepAdv`
  * {badge "attack"}[Adv = 1] {name AuthScheme.roleSepAdv_comap_eq_one}`roleSepAdv_comap_eq_one`
  * Injective encoding → {name AuthScheme.ufAdv_comap}`ufAdv_comap`
*
  * Same-role encoding collision
  * `bindAdv`
  * {badge "attack"}[Adv = 1] {name AuthScheme.bindAdv_comap_eq_one}`bindAdv_comap_eq_one`
  * Length-prefix fields → {name Deploy.draftEnc_injective_of_role}`draftEnc_injective_of_role`
*
  * Untagged `draftEnc` (12-octet clash)
  * Injectivity
  * {badge "attack"}[Collision] {name Deploy.draftEnc_collision}`draftEnc_collision`,
    {name Deploy.roleSepAdv_comap_draftEnc}`roleSepAdv_comap_draftEnc`
  * Prepend `roleOctet ‖ 0x00` → {name Deploy.taggedEnc_injective}`taggedEnc_injective`
*
  * Shared-key MAC over `draftEnc`
  * `roleSepAdv`, `ufAdv`
  * {badge "attack"}[Adv = 1] {name Deploy.macDraft_roleSepAdv}`macDraft_roleSepAdv`,
    {name Deploy.macDraft_ufAdv}`macDraft_ufAdv`
  * {name Deploy.macTagged_ufAdv}`macTagged_ufAdv` or
    {name Deploy.macPerRole_ufAdv_eq_sufAdv}`macPerRole_ufAdv_eq_sufAdv`
*
  * EUF-CMA-only signature (`Sig.pad`)
  * `ufAdv`
  * {badge "attack"}[Adv = 1] {name Deploy.sig_malleable_ufAdv}`sig_malleable_ufAdv`,
    {name Deploy.sigTagged_malleable_ufAdv}`sigTagged_malleable_ufAdv`
  * Require SUF-CMA → {name Deploy.sig_suf_ufAdv}`sig_suf_ufAdv`
*
  * Shared untagged lookup table
  * `roleSepAdv`
  * {badge "attack"}[Adv = 1] {name Deploy.lookupBytes_roleSepAdv}`lookupBytes_roleSepAdv`
  * Per-role table → {name Deploy.lookup_ufAdv}`lookup_ufAdv` (`= 0`)
:::
::::

## Moderation protocol
%%%
tag := "attacks-moderation"
%%%

::::scroll
:::table +header (align := left)
*
  * Gap / dropped rule
  * Goal
  * Before (counterexample)
  * After (repair & bound)
*
  * `spendNonce = false`
  * `S8`
  * {badge "attack"}[Pr = 1] {name Moderation.replay_game_eq_one}`replay_game_eq_one`
  * `FIX_SPEND_NONCE` → {name Moderation.S8_game_eq_zero}`S8_game_eq_zero` (`= 0`)
*
  * `origin = false` + shared `keyOf`
  * `S9`
  * {badge "attack"}[Pr = 1] {name Moderation.crossRP_game_eq_one}`crossRP_game_eq_one`
  * `FIX_ORIGIN` ({name Moderation.S9_game_eq_zero}`S9_game_eq_zero`) or inj `keyOf`
    ({name Moderation.S9_game_le}`S9_game_le`)
*
  * `zeroDefault = false`
  * `S10`
  * {badge "attack"}[Pr = 1] {name Moderation.finalize_game_eq_one}`finalize_game_eq_one`
  * `FIX_ZERO_DEFAULT` + `oneUpdate` → {name Moderation.S10_game_le}`S10_game_le`
*
  * `spendNonce = false`, `oneUpdate = false`
  * `S10`, caps, sum
  * {badge "attack"}[Pr = 1] {name Moderation.double_refund_game_eq_one}`double_refund_game_eq_one`,
    {name Moderation.double_refund_credited_cap_eq_one}`double_refund_credited_cap_eq_one`,
    {name Moderation.double_refund_conservation_eq_one}`double_refund_conservation_eq_one`
  * `FIX_ONE_UPDATE` → {name Moderation.credited_cap_game_eq_zero}`credited_cap_game_eq_zero`,
    {name Moderation.refund_conservation_game_eq_zero}`refund_conservation_game_eq_zero`
*
  * `origin = false`, `oneUpdate = false`, shared `keyOf`
  * `S10`
  * {badge "attack"}[Pr = 1]
    {name Moderation.crossRP_double_refund_game_eq_one}`crossRP_double_refund_game_eq_one`
  * Add `FIX_ORIGIN`, inj `keyOf` ({name Moderation.S10_game_nonce_le}`S10_game_nonce_le`), or
    `FIX_ONE_UPDATE`
*
  * Spend/refund role confusion
  * `S10b`, `S10`
  * {badge "attack"}[Pr = 1]
    {name Moderation.role_confusion_game_eq_one}`role_confusion_game_eq_one`,
    {name Moderation.role_confusion_S10_eq_one}`role_confusion_S10_eq_one`
  * Role-separated `AuthScheme` → {name Moderation.S10b_game_le}`S10b_game_le`
*
  * Malleable receipt signature
  * `S7`
  * {badge "attack"}[Pr = 1] {name Moderation.malleable_sig_game_eq_one}`malleable_sig_game_eq_one`
  * SUF-CMA signature → {name Moderation.S7_game_le}`S7_game_le`
:::
::::

# Exact sharpness and the `S10` boundary
%%%
tag := "attacks-sharpness"
%%%

Four results go beyond exhibiting a broken variant: they show that individual terms in the
positive inequalities are attained, and that the `PairRule` and `Fixes` boundaries have no slack.

* *Both terms of `S3a`/`S3b` are needed:*
  {name Endorsement.bindingGame_le_sharp}`bindingGame_le_sharp`
  evaluates {name Endorsement.bindingGame_le}`bindingGame_le` to `1 = 0 + 1` on a colliding replay
  (so `crAdv` cannot be dropped), while
  {name Endorsement.challengeFree_malleate_eq_one}`challengeFree_malleate_eq_one` drives
  `ihatMalleateAdv` to `1` when verification ignores the challenge.
* *The simulation term of `P_CROSS` is needed:*
  {name Endorsement.P_CROSS_simAdv_ge}`P_CROSS_simAdv_ge` proves
  `1 - Pr[collision] ≤ 2 * ihatSimAdv` for any genuine `CrossChallenge` whose reuse side reveals
  one nullifier twice (for instance, when `deriveNf` ignores `ctx_red`).
* *Exact `PairRule` boundary for `P_CRED`:* on the single 16-bit instance
  {name Credential.Witness.privPrims}`Credential.Witness.privPrims`,
  {name Credential.Witness.priv_pCredAdv_eq_zero}`priv_pCredAdv_eq_zero` gives `pCredAdv = 0` for
  both `.joint` and `.retire` against every adversary, while
  {name Credential.Witness.priv_selective_failure_eq_one}`priv_selective_failure_eq_one` gives
  `pCredAdv = 1` for `.individual` in 7 queries—even though `actSimAdv = 0` under all three rules.
* *Exact `S10` truth table:* every assignment to `(zeroDefault, oneUpdate, spendNonce,
  originBound)`—where `originBound` means `origin = true ∨ Function.Injective keyOf`—is completely
  classified as either `≤ ufAdv` or `Pr = 1`.

::::scroll
:::table +header (align := left)
*
  * `zeroDefault`
  * `oneUpdate`
  * `spendNonce`
  * `origin` ∨ inj `keyOf`
  * Verdict for `S10`
*
  * `false`
  * any
  * any
  * any
  * {badge "attack"}[Pr = 1] {name Moderation.finalize_game_eq_one}`finalize_game_eq_one`
*
  * `true`
  * `true`
  * any
  * any
  * {badge "proved"}[≤ ufAdv] {name Moderation.S10_game_le}`S10_game_le`
*
  * `true`
  * `false`
  * `false`
  * any
  * {badge "attack"}[Pr = 1] {name Moderation.double_refund_game_eq_one}`double_refund_game_eq_one`
*
  * `true`
  * `false`
  * `true`
  * `false`
  * {badge "attack"}[Pr = 1]
    {name Moderation.crossRP_double_refund_game_eq_one}`crossRP_double_refund_game_eq_one`
*
  * `true`
  * `false`
  * `true`
  * `true`
  * {badge "proved"}[≤ ufAdv] {name Moderation.S10_game_nonce_le}`S10_game_nonce_le`
:::
::::

# Live zero-hypothesis witnesses
%%%
tag := "attacks-witnesses"
%%%

The snippets below are checked directly by Lean with *no* open cryptographic or structural
hypotheses. They pair the concrete broken configurations (`= 1`) with their repaired counterparts
(`= 0`) on the exact same finite carrier types.

```lean
open Moderation in
example :
    Pr[replay_game
      (Witness.single
        { Fixes.all with spendNonce := false })
      Witness.singleLookup () 1 1 ()] = 1 ∧
    Pr[S8_game (Witness.single Fixes.all)
      Witness.singleLookup
      (replayAdversary () 1 1 ())] = 0 :=
  ⟨Witness.replay_eq_one,
   S8_game_eq_zero _ _ _ rfl⟩
```

```lean
open Moderation in
example :
    Pr[finalize_game
      (Witness.single
        { Fixes.all with zeroDefault := false })
      Witness.singleLookup () 1 1 ()] = 1 ∧
    Pr[S10_game (Witness.single Fixes.all)
      Witness.singleLookup
      (finalizeAdversary () 1 1 ())] = 0 :=
  ⟨Witness.finalize_eq_one,
   Witness.all_fixes_S10_eq_zero _⟩
```

```lean
open Deploy in
example :
    (lookupBytes Unit).roleSepAdv WireMsg.role
      (Auth.transplant () collidingSpend collidingRefund) =
      1 ∧
    (lookupBytes Unit).ufRoleAdv WireMsg.role
      (Auth.transplant () collidingSpend collidingRefund) =
      0 ∧
    (lookupBytes Unit).bindAdv WireMsg.role
      (Auth.transplant () collidingSpend collidingRefund) =
      0 :=
  ⟨lookupBytes_roleSepAdv (),
   lookupBytes_ufRoleAdv _,
   lookupBytes_bindAdv _⟩
```

```lean
open Endorsement in
example :
    Experiment.succProbability
      (bindingGame Witness.scheme Witness.fixed
        Witness.target
        (Witness.binder.replay
          (Witness.target.intent.1, true)) Prod.snd) = 1 ∧
    Experiment.succProbability
      (bindingGame Witness.scheme Witness.fixed
        Witness.target
        (Witness.binder.replay
          (true, Witness.target.intent.2)) Prod.fst) = 1 :=
  ⟨Witness.request_replay_eq_one,
   Witness.origin_replay_eq_one⟩
```

```lean
open Credential in
example (c : U16) :
    let S := voleAct 16 .full Witness.privPrims
    let A := selectiveFailureAdv S.toActScheme false () c 0
    pCredAdv S .individual 2 A = 1 ∧
    pCredAdv S .joint 2 A = 0 ∧
    pCredAdv S .retire 2 A = 0 :=
  ⟨Witness.priv_selective_failure_eq_one c 0,
   Witness.priv_pCredAdv_eq_zero .joint (by decide) 2 _,
   Witness.priv_pCredAdv_eq_zero .retire (by decide) 2 _⟩
```

```lean
open Credential in
example :
    actConservationAdv
      (voleAct 16 noInit
        (Witness.soundPrims 16 noInit)).toActScheme
      (noInitAttack 16
        (Witness.soundPrims 16 noInit) false ()) = 1 ∧
    actHonestZeroForgeAdv
      (voleAct 16 noRange
        (Witness.soundPrims 16 noRange)).toActScheme
      (noRangeAttack 16
        (Witness.soundPrims 16 noRange) false ()) = 1 :=
  ⟨Witness.noInit_eq_one, Witness.noRange_eq_one⟩
```

# How to read these counterexamples carefully
%%%
tag := "attacks-caveats"
%%%

Each negative result should be cited for exactly what it proves, and no more:

1. *Cross-Moderator advantage is `1 - Pr[collision]`, not unconditionally `1`.*
   {name Endorsement.fixedCtxRed_breaks_P_CROSS}`fixedCtxRed_breaks_P_CROSS` subtracts the
   probability that two independent grants happen to emit equal nullifiers (at least
   `1 / |NfKey|` when both use the same `ctx_red` and `show_index`).
   {name Endorsement.Witness.fixed_advantage_eq_one}`Witness.fixed_advantage_eq_one` attains `1`
   by assigning show indices `0` and `1` on the two-grant side of a toy scheme.
2. *Tag and salt ablations stop below `rateGame`.*
   {name Endorsement.ctxFreeTag_grant_transfer}`ctxFreeTag_grant_transfer` proves transfer at the
   redemption-relation level (alongside `ihatTagCollisionExperiment = 1`), rather than wrapping
   it in a `GrantAdversary` with `rateGame = 1`.
   {name Endorsement.unboundSalt_response_malleable}`unboundSalt_response_malleable` shows
   signature malleability alone, not a break of `S1` or `S2`.
3. *`U32` versus `U16` in role confusion.*
   {name Deploy.draftEnc_collision}`draftEnc_collision` uses `maxTopUp = 393216` (`U32`) to align
   `00 06` with `len(receipt)`. Because `Moderation.SpendParams.maxTopUp` is `U16`,
   {name Moderation.Witness.role_confusion_eq_one}`Witness.role_confusion_eq_one` uses a separate
   within-role-injective encoding {name Moderation.Witness.confusingEnc}`confusingEnc` over
   `Deploy.lookup` rather than `draftEnc` directly.
4. *Per-RP counter nonces in cross-RP attacks.*
   {name Moderation.crossRP_game_eq_one}`crossRP_game_eq_one` and
   {name Moderation.crossRP_double_refund_game_eq_one}`crossRP_double_refund_game_eq_one` trigger
   even with `spendNonce = true` because each Relying Party's counter starts at `0` and
   `State.Issued` compares `params` rather than `ctx`. Globally unpredictable random nonces block
   that coincidence except on a nonce collision.
5. *Distinct amounts in double-refund attacks.*
   {name Moderation.double_refund_game_eq_one}`double_refund_game_eq_one` needs `amt₁ ≠ amt₂`
   (such as `1` and `2` against `spend = 2`) because `Deployment.applyUpdate` deduplicates
   repeated updates for the same `(presentation, amount)`.
6. *Receipt tag versus body in signature malleability.*
   {name Moderation.malleable_sig_game_eq_one}`malleable_sig_game_eq_one` alters the receipt's
   `tag`, not its `spent` body. And {name Moderation.Witness.trivialSig}`Witness.trivialSig` only
   witnesses completeness; the separation from EUF-CMA is
   {name Deploy.Sig.pad_eufAdv}`Sig.pad_eufAdv` applied to an arbitrary signature scheme.
7. *`Credential.Witness.soundPrims` is not an unforgeable signature.*
   Its commitment is perfectly binding and its proof system is perfectly knowledge-sound
   (`crsAdvantage = ksAdv = bindAdv = 0`), so it eliminates three of the four terms in
   {name Credential.Witness.sound_conservation_le_sigUfAdv}`sound_conservation_le_sigUfAdv` and
   {name Credential.Witness.sound_revocation_le_sigUfAdv}`sound_revocation_le_sigUfAdv`, while its
   always-accepting signature only witnesses correctness and inhabitation. The general ablation
   theorems ({name Credential.noInit_breaks_conservation}`noInit_breaks_conservation`,
   {name Credential.noCtx_breaks_conservation}`noCtx_breaks_conservation`,
   {name Credential.noRange_breaks_revocation}`noRange_breaks_revocation`) hold for _every_ correct
   signature scheme and complete proof system, including EUF-CMA-secure ones.
8. *Exact scope of `noRange`, `noCtx`, and zero-balance issuance.*
   {name Credential.noRange}`noRange` replaces integer `t + x = t' + s ∧ t' < 2 ^ w` with equality
   modulo `2 ^ w`; at `w = 16`, the attack sets `t' = 65535` (which is itself `< 2 ^ 16`) and
   exploits modular wraparound `0 ≡ 65535 + 1 (mod 2 ^ 16)`. {name Credential.noCtx}`noCtx` removes
   `ctx_cred` from _both_ `comMsg` and `tagMsg` at once rather than from one alone. The `noInit`
   and `noRange` adversaries start from an initial issuance of balance `0`, which `voleAct` permits.
9. *Selective failure uses a zero-credit probe.*
   {name Credential.selectiveFailureAdv}`selectiveFailureAdv` calls `presentPair` and `present`
   with `s = 0` and `r = 0` (so it applies to every `c : Balance w`, in at most 7 queries). A
   deployment that rejects zero-credit spends would still face the same tagging mechanism with
   `s = 1` once `c ≥ 1`, though that variant is not separately formalized.
