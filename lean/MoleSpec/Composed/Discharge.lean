module

public import MoleSpec.Composed.Security
public import MoleSpec.Credential.Discharge

/-!
# The composed protocol: `VOLE-IHAT` and `VOLE-ACT` primitive discharge

This module bridges the layer-level theorems of `MoleSpec.Composed.Security` to the concrete
`Credential.voleAct` construction and the primitive-level bounds of `MoleSpec.Endorsement.Discharge`
and `MoleSpec.Credential.Discharge`, without importing attack or toy-witness modules
(`MoleSpec.Credential.Attacks`, `MoleSpec.Deploy.Instances`, or `MoleSpec.Moderation.Bridge`, which
re-exports `MoleSpec.Moderation.Necessity`).

## Main declarations

* `MoleSpec.Composed.voleAct_publicNullifier`: every `Credential.voleAct` instance exposes its
  nullifier publicly (`Prod.fst`), discharging the `PublicNullifier` parameter of `Config.revGame`
  and `e2e_S6`.
* `MoleSpec.Composed.length_le_redeemExtract_ihatAdv`: for a `q`-query composed adversary `A`, every
  proof batch produced by `ihatOmufRedeemExtractAdv` on `cfg.ihatAdv m A` has length at most `q`.
* `MoleSpec.Composed.isQueryBounded_ihatSingleKeyForger_ihatAdv`,
  `MoleSpec.Composed.isQueryBounded_consSigReduction_actAdv`,
  `MoleSpec.Composed.isQueryBounded_revSigReduction_revActAdv`: explicit signing-query upper bounds
  (`q`, `2 * q`, and `q`, respectively) for the primitive-level signature reductions.
* `MoleSpec.Composed.voleCarriers`: carrier bundle fixing `cred := Credential.voleActTypes V`.
* `MoleSpec.Composed.e2e_rate_limit_u16_vole`: chains `e2e_rate_limit_u16` with
  `Endorsement.ihatOneMoreAdv_le` and `Credential.actConservationAdv_voleAct_le_ksOne` (at `2 * q`
  queries).
* `MoleSpec.Composed.e2e_S6_voleAct`: chains `e2e_S6` with `Credential.voleAct_correct` and
  `Credential.actHonestZeroForgeAdv_voleAct_le_ksOne` (at `q` queries).

## Scope and modeling caveats

* **No running-time bounds on extractors:** This query-counting model places no running-time bound
  on the Endorsement extractor `ext`, the Credential extractor `E`, or the extraction-CRS sampler
  `extSetup`. The resulting signature, tag-collision, and commitment-binding reductions invoke
  those extractors, so the bounds are computationally meaningful only when `ext`, `E`, and
  `extSetup` are efficient.
* **Plain-model / CRS extraction vs. Fiat-Shamir VOLEitH:** `Endorsement.ihatOneMoreAdv_le` uses a
  plain-model stateless straight-line extractor `ext` and salted hash-and-sign EUF-CMA (not raw UOV
  preimage derivation), and `Credential.actConservationAdv_voleAct_le_ksOne` /
  `actHonestZeroForgeAdv_voleAct_le_ksOne` use CRS-trapdoor straight-line extraction (`extSetup`,
  `E`). Identifying either with Fiat-Shamir VOLEitH in the random-oracle model requires a separate
  random-oracle-observing (or rewinding) bridge, which is not formalized here.
* **Authenticator discharge:** Both theorems leave `cfg.auth.ufAdv` at the `AuthScheme` layer (with
  query-count upper bound `max 2 cfg.maxRps * q` from `Config.isQueryBounded_authAdv` and
  `Config.isQueryBounded_revAuthAdv`). For concrete MAC- or signature-backed deployments built via
  `Moderation.WireCodec`, chain `cfg.auth.ufAdv` directly with
  `Moderation.WireCodec.ufAdv_macTaggedAuth_le_vqForge`,
  `Moderation.WireCodec.ufAdv_macPerRoleAuth_le_vqForge`,
  `Moderation.WireCodec.ufAdv_sigTaggedAuth_le_sufCma`, or
  `Moderation.WireCodec.ufAdv_sigAsymAuth_le_sufCma` in `MoleSpec.Moderation.Bridge`.
-/

@[expose] public section

namespace MoleSpec.Composed

open Cslib Cslib.Crypto Cslib.Probability AnonymousToken MintPresent
open scoped NNReal

/-! ### `PublicNullifier` for every `VOLE-ACT` instance -/

/-- Every `Credential.voleAct` instance has a public nullifier: `SpendRequest` (`VPres`) carries
its nullifier as its first component, and `verify` returns that exact component on acceptance. -/
def voleAct_publicNullifier {V : Credential.VoleActTypes} [Inhabited V.Ctx] [DecidableEq V.Com]
    [Fintype V.Nf] [Inhabited V.Nf] [Fintype V.Salt] [Nonempty V.Salt]
    (w : ℕ) (b : Credential.Binding) (P : Credential.VoleActPrims w V) :
    PublicNullifier (Credential.voleAct w b P).toActScheme where
  nfOf pres := pres.1
  nfOf_eq _ _ _ _ _ _ _ h := by
    simp only [Credential.voleAct] at h
    split_ifs at h
    exact (Prod.mk.inj (Option.some.inj h)).1

/-! ### Endorsement primitive-reduction bounds -/

section EndorsementBounds

variable {K : Carriers} {N M : ℕ} {β : Type} [DecidableEq K.endorse.PK]
  [DecidableEq K.endorse.Nullifier] [DecidableEq K.cred.Ctx] [DecidableEq K.cred.Nf]
  [DecidableEq K.KeyIdx] [DecidableEq K.RP] [DecidableEq K.Tag]

/-- Every redemption-proof batch passed by `ihatOmufRedeemExtractAdv` to
`multiExtractFailExperiment` on `cfg.ihatAdv m A` contains at most `q` pairs whenever `A` makes at
most `q` queries to `jointOracle`. -/
theorem length_le_redeemExtract_ihatAdv (cfg : Config K N M) (m : Fin M)
    {A : Adversary K N M β} {q : ℕ} (hA : ∀ pub, (A pub).IsQueryBounded q)
    {pairs : List (Endorsement.Statement K.endorse × K.endorse.RedeemProof)}
    (hp : pairs ∈ (ihatOmufRedeemExtractAdv cfg.ihat.cfg N (cfg.ihatAdv m A)).eval.support) :
    pairs.length ≤ q :=
  Endorsement.redeemExtract_length_le cfg.ihat (cfg.ihatAdv m A)
    (cfg.length_le_of_mem_support_ihatAdv m hA) hp

/-- The single-Anchor EUF-CMA forger `ihatOmufSingleKeyForger` applied to `cfg.ihatAdv m A` makes at
most `q` signing queries whenever `A` makes at most `q` queries to `jointOracle`. -/
theorem isQueryBounded_ihatSingleKeyForger_ihatAdv [DecidableEq K.endorse.Target]
    [Inhabited K.endorse.Target] [Inhabited K.endorse.Sig] (cfg : Config K N M)
    (ext : Endorsement.Extractor K.endorse) (m : Fin M) {A : Adversary K N M β} {q : ℕ}
    (hA : ∀ pub, (A pub).IsQueryBounded q) (pk : K.endorse.PK) :
    (ihatOmufSingleKeyForger cfg.ihat.cfg N ext (cfg.ihatAdv m A) pk).IsQueryBounded q :=
  Endorsement.signing_queries cfg.ihat ext cfg.bind m (cfg.policy m) (cfg.ihatGrantAdv m A)
    (cfg.isQueryBounded_ihatGrantAdv m hA) pk

end EndorsementBounds

/-! ### Polymorphic `VOLE-IHAT` + `VOLE-ACT` discharge -/

/-- Composed carrier bundle whose Credential layer is instantiated with
`Credential.voleActTypes V`. -/
abbrev voleCarriers (EC : IhatCarriers) (V : Credential.VoleActTypes)
    (KeyIdx AuthKey AuthPub RP Tag : Type) : Carriers where
  endorse := EC
  cred := Credential.voleActTypes V
  KeyIdx := KeyIdx
  AuthKey := AuthKey
  AuthPub := AuthPub
  RP := RP
  Tag := Tag

section VoleDischarge

variable {EC : IhatCarriers} {V : Credential.VoleActTypes}
  {KeyIdx AuthKey AuthPub RP Tag ExtTrap β : Type} {N M : ℕ}
  [DecidableEq EC.PK] [Inhabited V.Ctx] [DecidableEq V.Com] [Inhabited V.Nf]
  [Fintype V.Salt] [Nonempty V.Salt] [DecidableEq V.Ctx] [DecidableEq V.Nf]
  [DecidableEq KeyIdx] [DecidableEq RP] [DecidableEq Tag] [DecidableEq V.Salt]
  [Inhabited V.Opn] [Inhabited V.Sg]

/-- `Credential.consSigReduction` applied to `cfg.actAdv m A` makes at most `2 * q` signing queries
whenever `A` makes at most `q` queries to `jointOracle`. -/
theorem isQueryBounded_consSigReduction_actAdv [DecidableEq EC.Nullifier]
    (cfg : Config (voleCarriers EC V KeyIdx AuthKey AuthPub RP Tag) N M)
    (P : Credential.VoleActPrims 16 V) (extSetup : ProbComp (V.CRS × ExtTrap))
    (E : Credential.Extractor V.CRS ExtTrap (Credential.SpendStmt V) (Credential.SpendWit V) V.Pi)
    (m : Fin M) {A : Adversary (voleCarriers EC V KeyIdx AuthKey AuthPub RP Tag) N M β} {q : ℕ}
    (hA : ∀ pub, (A pub).IsQueryBounded q) (pk : V.SPK) :
    (Credential.consSigReduction 16 P extSetup E (cfg.actAdv m A) pk).IsQueryBounded (2 * q) :=
  Credential.isQueryBounded_consSigReduction 16 P extSetup E (cfg.isQueryBounded_actAdv m hA) pk

variable [Fintype V.Nf]

/-- `Credential.revSigReduction` applied to `cfg.revActAdv pnf m A` makes at most `q` signing
queries whenever `A` makes at most `q` queries to `revOracle`. -/
theorem isQueryBounded_revSigReduction_revActAdv
    (cfg : Config (voleCarriers EC V KeyIdx AuthKey AuthPub RP Tag) N M)
    (P : Credential.VoleActPrims 16 V) (pnf : PublicNullifier cfg.act)
    (extSetup : ProbComp (V.CRS × ExtTrap))
    (E : Credential.Extractor V.CRS ExtTrap (Credential.SpendStmt V) (Credential.SpendWit V) V.Pi)
    (m : Fin M) {A : RevAdversary (voleCarriers EC V KeyIdx AuthKey AuthPub RP Tag) N M β} {q : ℕ}
    (hA : ∀ pub, (A pub).IsQueryBounded q) (pk : V.SPK) :
    (Credential.revSigReduction 16 P extSetup E (cfg.revActAdv pnf m A) pk).IsQueryBounded q :=
  Credential.isQueryBounded_revSigReduction 16 P extSetup E
    (cfg.isQueryBounded_revActAdv pnf m hA) pk

/-- **End-to-end 16-bit rate limit discharged to `VOLE-IHAT` and `VOLE-ACT` primitives.** Chains
`e2e_rate_limit_u16` (so `rateLimitGame` includes `+ corruptPresentedTopUp` from
`Moderation.Deployment.CapOk`'s `amount.val ≤ spend.val + maxTopUp.val`) with
`Endorsement.ihatOneMoreAdv_le` and `Credential.actConservationAdv_voleAct_le_ksOne` for a
`q`-query-bounded adversary `A`.

Query and batch-size upper bounds: `ihatOmufSingleKeyForger` makes at most `q` signing queries
(`isQueryBounded_ihatSingleKeyForger_ihatAdv`), `ihatOmufRedeemExtractAdv` outputs at most `q`
proofs (`length_le_redeemExtract_ihatAdv`), `consSigReduction` makes at most `2 * q` signing queries
(`isQueryBounded_consSigReduction_actAdv`), and `authAdv` makes at most `max 2 cfg.maxRps * q`
authenticator queries (`Config.isQueryBounded_authAdv`). No running-time bound is placed on `ext`,
`E`, or `extSetup` (so computational meaning requires them to be efficient), and identifying the
plain-model/CRS extractors with Fiat-Shamir VOLEitH requires a separate random-oracle bridge. For
concrete MAC or signature authenticators, chain `cfg.auth.ufAdv` via `Moderation.WireCodec` in
`MoleSpec.Moderation.Bridge`. -/
theorem e2e_rate_limit_u16_vole [DecidableEq EC.Nullifier] [DecidableEq EC.Context]
    [DecidableEq EC.Target] [DecidableEq EC.NfKey] [DecidableEq EC.Com]
    [Inhabited EC.Target] [Inhabited EC.Sig] [Nontrivial (IhatComMsg EC.NfKey EC.Context)]
    (cfg : Config (voleCarriers EC V KeyIdx AuthKey AuthPub RP Tag) N M)
    (P : Credential.VoleActPrims 16 V)
    (hact : cfg.act = (Credential.voleAct 16 .full P).toActScheme)
    (hz : cfg.deploy.fixes.zeroDefault = true) (hone : cfg.deploy.fixes.oneUpdate = true)
    (hn : cfg.deploy.fixes.spendNonce = true) (horig : cfg.OriginBound)
    (ext : Endorsement.Extractor EC) (extSetup : ProbComp (V.CRS × ExtTrap))
    (E : Credential.Extractor V.CRS ExtTrap (Credential.SpendStmt V) (Credential.SpendWit V) V.Pi)
    (m : Fin M) {A : Adversary (voleCarriers EC V KeyIdx AuthKey AuthPub RP Tag) N M β} {q : ℕ}
    (hA : ∀ pub, (A pub).IsQueryBounded q) :
    let Ai := cfg.ihatAdv m A
    let Ac := cfg.actAdv m A
    Pr[rateLimitGame cfg m A] ≤
      ((N : ℝ) * Pr[cfg.ihat.cfg.mint.sig.eufCmaExperiment
            (ihatOmufSingleKeyForger cfg.ihat.cfg N ext Ai)] +
          Pr[ihatTagCollisionExperiment cfg.ihat.cfg
            (ihatOmufTagCollider cfg.ihat.cfg N ext Ai)] +
          Pr[cfg.ihat.cfg.mint.com.toCommitmentScheme.bindingExperiment
            (ihatOmufComBinder cfg.ihat.cfg N (fun _ _ => none) ext Ai)] +
          Pr[multiExtractFailExperiment cfg.ihat.cfg.redeemSys ext
            (ihatOmufRedeemExtractAdv cfg.ihat.cfg N Ai)]) +
        ((distAdvantage P.nizk.setup (Prod.fst <$> extSetup)
            (Credential.consCrsDist 16 P Ac) : ℝ) +
          ((2 * q : ℕ) : ℝ) * Credential.ksOneAdv P.nizk extSetup E
            (Credential.spendRel 16 .full P)
            (Credential.guessProof (2 * q) (Credential.consKsReduction 16 P Ac)) +
          Credential.sigUfAdv P.sig (Credential.consSigReduction 16 P extSetup E Ac) +
          Credential.bindAdv P.com (Credential.comMsg_nontrivial 16 (by decide) V)
            (Credential.consBindReduction 16 P extSetup E Ac)) +
        cfg.auth.ufAdv (cfg.authAdv A) := by
  intro Ai Ac
  have hbase := e2e_rate_limit_u16 cfg hz hone hn horig m A
  have hihat : (Endorsement.ihatOneMoreAdv cfg.ihat Ai : ℝ) ≤
      (N : ℝ) * Pr[cfg.ihat.cfg.mint.sig.eufCmaExperiment
          (ihatOmufSingleKeyForger cfg.ihat.cfg N ext Ai)] +
        Pr[ihatTagCollisionExperiment cfg.ihat.cfg
          (ihatOmufTagCollider cfg.ihat.cfg N ext Ai)] +
        Pr[cfg.ihat.cfg.mint.com.toCommitmentScheme.bindingExperiment
          (ihatOmufComBinder cfg.ihat.cfg N (fun _ _ => none) ext Ai)] +
        Pr[multiExtractFailExperiment cfg.ihat.cfg.redeemSys ext
          (ihatOmufRedeemExtractAdv cfg.ihat.cfg N Ai)] := by
    have h := NNReal.coe_le_coe.mpr (Endorsement.ihatOneMoreAdv_le cfg.ihat ext Ai)
    simpa only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_natCast,
      Experiment.coe_succProbability] using h
  have hcred : Credential.actConservationAdv cfg.act Ac ≤
      (distAdvantage P.nizk.setup (Prod.fst <$> extSetup)
          (Credential.consCrsDist 16 P Ac) : ℝ) +
        ((2 * q : ℕ) : ℝ) * Credential.ksOneAdv P.nizk extSetup E
          (Credential.spendRel 16 .full P)
          (Credential.guessProof (2 * q) (Credential.consKsReduction 16 P Ac)) +
        Credential.sigUfAdv P.sig (Credential.consSigReduction 16 P extSetup E Ac) +
        Credential.bindAdv P.com (Credential.comMsg_nontrivial 16 (by decide) V)
          (Credential.consBindReduction 16 P extSetup E Ac) := by
    rw [hact]
    exact Credential.actConservationAdv_voleAct_le_ksOne 16 (by decide) P extSetup E
      (cfg.isQueryBounded_actAdv m hA)
  exact hbase.trans (add_le_add_left (add_le_add hihat hcred) _)

/-- **End-to-end `S6` discharged to `VOLE-ACT` primitives (in `revGame`).** Chains `e2e_S6` with
`Credential.voleAct_correct` and `Credential.actHonestZeroForgeAdv_voleAct_le_ksOne` for a
`q`-query-bounded `RevAdversary` `A` (supply `voleAct_publicNullifier 16 .full P` for `pnf` when
`cfg.act` is definitionally `(Credential.voleAct 16 .full P).toActScheme`).

Inherits all scope caveats of `e2e_S6` (`revGame` is separate from `jointGame`, requires no
`Moderation.Fixes` because `honestSpend` takes `refund` directly from `A`, `RevQuery.finalize` does
not invoke `act.update`, `endorse` is decoupled, `SpendsRevoked` is checked against `m`'s final
`notes` in `credCtx m` excluding nullifier collisions with positive-balance honest notes, and
`HonestQuery` excludes raw malicious issuance and updates on `submitSpend`). `revSigReduction`
makes at most `q` signing queries (`isQueryBounded_revSigReduction_revActAdv`) and `revAuthAdv`
makes at most `max 2 cfg.maxRps * q` queries (`Config.isQueryBounded_revAuthAdv`). No running-time
bound is placed on `E` or `extSetup`, and relating CRS extraction to Fiat-Shamir VOLEitH requires a
separate random-oracle bridge. For concrete MAC or signature authenticators, chain `cfg.auth.ufAdv`
via `Moderation.WireCodec` in `MoleSpec.Moderation.Bridge`. -/
theorem e2e_S6_voleAct
    (cfg : Config (voleCarriers EC V KeyIdx AuthKey AuthPub RP Tag) N M)
    (P : Credential.VoleActPrims 16 V)
    (hact : cfg.act = (Credential.voleAct 16 .full P).toActScheme)
    (pnf : PublicNullifier cfg.act) (hsig : P.sig.Correct)
    (hzk : P.nizk.Complete (Credential.spendRel 16 .full P))
    (extSetup : ProbComp (V.CRS × ExtTrap))
    (E : Credential.Extractor V.CRS ExtTrap (Credential.SpendStmt V) (Credential.SpendWit V) V.Pi)
    (m : Fin M) {A : RevAdversary (voleCarriers EC V KeyIdx AuthKey AuthPub RP Tag) N M β} {q : ℕ}
    (hA : ∀ pub, (A pub).IsQueryBounded q) :
    let Ar := cfg.revActAdv pnf m A
    Pr[S6_game cfg pnf m A] ≤
      ((distAdvantage P.nizk.setup (Prod.fst <$> extSetup)
          (Credential.revCrsDist 16 P Ar) : ℝ) +
        (q : ℝ) * Credential.ksOneAdv P.nizk extSetup E
          (Credential.spendRel 16 .full P)
          (Credential.guessProof q (Credential.revKsReduction 16 P Ar)) +
        Credential.sigUfAdv P.sig (Credential.revSigReduction 16 P extSetup E Ar) +
        Credential.bindAdv P.com (Credential.comMsg_nontrivial 16 (by decide) V)
          (Credential.revBindReduction 16 P extSetup E Ar)) +
        cfg.auth.ufAdv (cfg.revAuthAdv pnf A) := by
  intro Ar
  have hcorr : cfg.act.Correct (Credential.VoleActValid 16 .full P) := by
    rw [hact]
    exact Credential.voleAct_correct 16 .full hsig hzk
  have hbase := e2e_S6 cfg hcorr pnf m A
  have hcred : Credential.actHonestZeroForgeAdv cfg.act Ar ≤
      (distAdvantage P.nizk.setup (Prod.fst <$> extSetup)
          (Credential.revCrsDist 16 P Ar) : ℝ) +
        (q : ℝ) * Credential.ksOneAdv P.nizk extSetup E
          (Credential.spendRel 16 .full P)
          (Credential.guessProof q (Credential.revKsReduction 16 P Ar)) +
        Credential.sigUfAdv P.sig (Credential.revSigReduction 16 P extSetup E Ar) +
        Credential.bindAdv P.com (Credential.comMsg_nontrivial 16 (by decide) V)
          (Credential.revBindReduction 16 P extSetup E Ar) := by
    rw [hact]
    exact Credential.actHonestZeroForgeAdv_voleAct_le_ksOne 16 (by decide) P hsig extSetup E
      (cfg.isQueryBounded_revActAdv pnf m hA)
  exact hbase.trans (add_le_add_left hcred _)

end VoleDischarge

end MoleSpec.Composed
