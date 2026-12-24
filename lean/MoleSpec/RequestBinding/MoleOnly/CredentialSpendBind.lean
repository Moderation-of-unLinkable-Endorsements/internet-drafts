module

public import MoleSpec.RequestBinding.MoleOnly.CredentialSpendBind.Game
public import MoleSpec.RequestBinding.MoleOnly.CredentialSpendBind.Discharge

/-!
# MOLE-only Credential spend signing and quota

Public entry point for MOLE-only HTTP request signing with a single Credential spend proof
(VOLE-ACT, `{#spending}`), re-exporting `CredentialSpendBind.Game` and
`CredentialSpendBind.Discharge` and combining them into the end-to-end VOLE-ACT request-binding
theorems `moleOnly_act_reqBind_voleAct` and `moleOnly_act_reqBind_voleAct_u16`.

Together, these modules prove all five properties for the **same** single spend proof carrying
`challenge_digest = spendDigest sctx (sigBase req)`:

1. **Quota conservation & unissued-context unforgeability:** `moleOnly_act_S4`,
   `moleOnly_act_S4_u16`, `moleOnly_act_S4_multi`, `moleOnly_act_S4_binary`, `moleOnly_act_H2`,
   `moleOnly_act_H2_multi`, and their `_voleAct` discharges (all `SpendSignMode`s).
2. **One-time presentation / replay prevention:** `moleOnly_act_S5`, `moleOnly_act_S5_multi`
   (probability `0`, all `SpendSignMode`s).
3. **Revocation & honest-Credential coverage:** `moleOnly_act_S6`, `moleOnly_act_S6_cover`,
   `moleOnly_act_S6_all`, `moleOnly_act_S6_multi`, `revoked_client_cannot_spendSign`, and their
   `_voleAct` discharges (`SpendSignMode.honest`).
4. **Request binding / non-transplantability:** `moleOnly_act_reqBind` (plus `_sigBase`,
   `_spendCtx`, `_origin`, `_covered`, `moleOnly_act_carrier_bind`, `_amount`, `_body`, `_multi`,
   `_keyed`, `_wire`), `actBindAdv_voleAct_le`, `actBindAdv_voleAct_le_hiding`,
   `moleOnly_act_reqBind_voleAct`, and `moleOnly_act_reqBind_voleAct_u16` (`SpendSignMode.honest`
   for the VOLE-ACT discharge; see `Necessity.rawIssue_shadows_spend_nf_eq_one` for sharpness).
5. **Spend-signed request unlinkability:** `moleOnly_act_unlink` (`PairRule.joint` and
   `PairRule.retire`, shared request per pair), `moleOnly_act_unlink_distinct` (distinct requests
   per pair, `PairRule.retire`), and their `_voleAct` / `_voleAct_hiding` / `_voleAct_u16`
   discharges.
-/

@[expose] public section

namespace MoleSpec.RequestBinding.MoleOnly

open Cslib Cslib.Crypto Cslib.Probability Cslib.Crypto.Protocols
open MoleSpec.Credential
open scoped NNReal

section EndToEnd

variable {V : VoleActTypes} {Param SCtx Origin D ExtTrap : Type}
  [Inhabited V.Ctx] [DecidableEq V.Com] [Fintype V.Nf] [Inhabited V.Nf]
  [Fintype V.Salt] [Nonempty V.Salt] [Inhabited V.Opn] [Inhabited V.Sg]
  [DecidableEq V.CK] [DecidableEq V.SPK] [DecidableEq V.Ctx] [DecidableEq V.Nf]
  [DecidableEq V.Chal] [DecidableEq V.Salt]
  [DecidableEq SCtx] [Inhabited SCtx] [DecidableEq Origin] [DecidableEq D]

/-- **End-to-end VOLE-ACT request binding for MOLE-only Credential spends (`mode = .honest`).**
Chains `moleOnly_act_reqBind`, `actBindAdv_voleAct_le_hiding`, and
`HashCR.digestCollAdv_eq_collisionExperiment` directly to `cslib-frontier` primitive experiments:
`zkAdv`, `crsSimExtractAdv` (bridged to `MintPresent.simExtractFailExperiment`),
`Signature.Scheme.eufCmaExperiment`, `Commitment.Scheme.bindingExperiment`, single-commitment
`Commitment.Scheme.hidingExperiment` (factor `q`), and `Cslib.Crypto.collisionExperiment` (for both
`spendDigest` and `bodyHash`). -/
theorem moleOnly_act_reqBind_voleAct {Out : Type} (w : ℕ) (hw : 1 < 2 ^ w) (P : VoleActPrims w V)
    (hsig : P.sig.Correct) (seSetup : ProbComp ((V.CRS × V.Trap) × ExtTrap))
    (hse : ProbComp.eval (Prod.fst <$> seSetup) = ProbComp.eval P.nizk.simSetup)
    (E : Extractor V.CRS ExtTrap (SpendStmt V) (SpendWit V) V.Pi)
    (hChal : HashCR Param (SCtx × SignatureBase Origin D) V.Chal)
    (hBody : HashCR Param OctetString D) (n : ℕ) (d : Param)
    (pol : VerifyPolicy Origin) (hfc : pol.requireFullCoverage = true)
    {A : SpendSignAdversary w (voleActTypes V) SCtx Origin D Out} {q : ℕ}
    (hA : ∀ pp pk, (A pp pk).IsQueryBounded q) :
    let B := SpendReqBinding.ofHashCR hChal hBody d
    let S := (voleAct w .full P).toActScheme
    let hM := comMsg_nontrivial w hw V
    let R := hideOneReduction P.com hM (dummyMsg w V) 1
      (bindHideReduction w hw P seSetup E B pol q A)
    Pr[spendSignExperiment S B pol .honest (fun _ st =>
        decide (FieldTransplanted st fun e a =>
          decide (e.req ≠ a.req ∨ e.sctx ≠ a.sctx ∨ e.sb ≠ a.sb))) A] ≤
      ((zkAdv P.nizk (spendRel w .full P) (bindZkReduction w P B pol A) : ℝ) +
        crsSimExtractAdv P.nizk seSetup E (spendRel w .full P) (bindSeReduction w P B pol A) +
        Pr[P.sig.eufCmaExperiment (bindSigReduction w P seSetup E B pol A)] +
        Pr[(P.com.toScheme hM).bindingExperiment (bindCollReduction w P seSetup E B pol A)] +
        (q : ℝ) *
          ((Adv[(P.com.toScheme hM).hidingExperiment R false,
              (P.com.toScheme hM).hidingExperiment R true] : ℝ) +
            Pr[(P.com.toScheme hM).bindingExperiment
              (bindOpenCollReduction w hw P seSetup E B pol q A)])) +
      (Experiment.succProbability (collisionExperiment (Digest := fun _ => V.Chal)
        hChal.evalBits (fun _ _ _ => true)
        (hChal.toConstFinder (spendDigestCollFinder S B pol .honest A)) n d) : ℝ) +
      (Experiment.succProbability (collisionExperiment (Digest := fun _ => D)
        hBody.evalBits (fun _ _ _ => true)
        (hBody.toConstFinder (spendBodyCollFinder S B pol .honest A)) n d) : ℝ) := by
  dsimp only
  have hbase := moleOnly_act_reqBind (voleAct w .full P).toActScheme
    (SpendReqBinding.ofHashCR hChal hBody d) pol hfc .honest A
  have hact := actBindAdv_voleAct_le_hiding w hw P hsig seSetup hse E
    (SpendReqBinding.ofHashCR hChal hBody d) pol hA
  rw [SpendReqBinding.pairDigest_ofHashCR,
    show (SpendReqBinding.ofHashCR hChal hBody d).bodyHash = hBody.eval d from rfl,
    hChal.digestCollAdv_eq_collisionExperiment _ n d,
    hBody.digestCollAdv_eq_collisionExperiment _ n d] at hbase
  linarith

/-- **16-bit (`U16`) specialization of `moleOnly_act_reqBind_voleAct`.** -/
theorem moleOnly_act_reqBind_voleAct_u16 {Out : Type} (P : VoleActPrims 16 V)
    (hsig : P.sig.Correct) (seSetup : ProbComp ((V.CRS × V.Trap) × ExtTrap))
    (hse : ProbComp.eval (Prod.fst <$> seSetup) = ProbComp.eval P.nizk.simSetup)
    (E : Extractor V.CRS ExtTrap (SpendStmt V) (SpendWit V) V.Pi)
    (hChal : HashCR Param (SCtx × SignatureBase Origin D) V.Chal)
    (hBody : HashCR Param OctetString D) (n : ℕ) (d : Param)
    (pol : VerifyPolicy Origin) (hfc : pol.requireFullCoverage = true)
    {A : SpendSignAdversary 16 (voleActTypes V) SCtx Origin D Out} {q : ℕ}
    (hA : ∀ pp pk, (A pp pk).IsQueryBounded q) :
    let B := SpendReqBinding.ofHashCR hChal hBody d
    let S := (voleAct 16 .full P).toActScheme
    let hM := comMsg_nontrivial 16 (by decide) V
    let R := hideOneReduction P.com hM (dummyMsg 16 V) 1
      (bindHideReduction 16 (by decide) P seSetup E B pol q A)
    Pr[spendSignExperiment S B pol .honest (fun _ st =>
        decide (FieldTransplanted st fun e a =>
          decide (e.req ≠ a.req ∨ e.sctx ≠ a.sctx ∨ e.sb ≠ a.sb))) A] ≤
      ((zkAdv P.nizk (spendRel 16 .full P) (bindZkReduction 16 P B pol A) : ℝ) +
        crsSimExtractAdv P.nizk seSetup E (spendRel 16 .full P) (bindSeReduction 16 P B pol A) +
        Pr[P.sig.eufCmaExperiment (bindSigReduction 16 P seSetup E B pol A)] +
        Pr[(P.com.toScheme hM).bindingExperiment (bindCollReduction 16 P seSetup E B pol A)] +
        (q : ℝ) *
          ((Adv[(P.com.toScheme hM).hidingExperiment R false,
              (P.com.toScheme hM).hidingExperiment R true] : ℝ) +
            Pr[(P.com.toScheme hM).bindingExperiment
              (bindOpenCollReduction 16 (by decide) P seSetup E B pol q A)])) +
      (Experiment.succProbability (collisionExperiment (Digest := fun _ => V.Chal)
        hChal.evalBits (fun _ _ _ => true)
        (hChal.toConstFinder (spendDigestCollFinder S B pol .honest A)) n d) : ℝ) +
      (Experiment.succProbability (collisionExperiment (Digest := fun _ => D)
        hBody.evalBits (fun _ _ _ => true)
        (hBody.toConstFinder (spendBodyCollFinder S B pol .honest A)) n d) : ℝ) :=
  moleOnly_act_reqBind_voleAct 16 (by decide) P hsig seSetup hse E hChal hBody n d pol hfc hA

/-- **End-to-end VOLE-ACT body-tampering resistance** (requiring only
`pol.requireContentDigest = true`, permitting uncovered headers). -/
theorem moleOnly_act_reqBind_body_voleAct {Out : Type} (w : ℕ) (hw : 1 < 2 ^ w)
    (P : VoleActPrims w V) (hsig : P.sig.Correct)
    (seSetup : ProbComp ((V.CRS × V.Trap) × ExtTrap))
    (hse : ProbComp.eval (Prod.fst <$> seSetup) = ProbComp.eval P.nizk.simSetup)
    (E : Extractor V.CRS ExtTrap (SpendStmt V) (SpendWit V) V.Pi)
    (hChal : HashCR Param (SCtx × SignatureBase Origin D) V.Chal)
    (hBody : HashCR Param OctetString D) (n : ℕ) (d : Param)
    (pol : VerifyPolicy Origin) (hcd : pol.requireContentDigest = true)
    {A : SpendSignAdversary w (voleActTypes V) SCtx Origin D Out} {q : ℕ}
    (hA : ∀ pp pk, (A pp pk).IsQueryBounded q) :
    let B := SpendReqBinding.ofHashCR hChal hBody d
    let S := (voleAct w .full P).toActScheme
    let hM := comMsg_nontrivial w hw V
    let R := hideOneReduction P.com hM (dummyMsg w V) 1
      (bindHideReduction w hw P seSetup E B pol q A)
    Pr[spendSignExperiment S B pol .honest (fun _ st =>
        decide (FieldTransplanted st fun e a => decide (e.req.body ≠ a.req.body))) A] ≤
      ((zkAdv P.nizk (spendRel w .full P) (bindZkReduction w P B pol A) : ℝ) +
        crsSimExtractAdv P.nizk seSetup E (spendRel w .full P) (bindSeReduction w P B pol A) +
        Pr[P.sig.eufCmaExperiment (bindSigReduction w P seSetup E B pol A)] +
        Pr[(P.com.toScheme hM).bindingExperiment (bindCollReduction w P seSetup E B pol A)] +
        (q : ℝ) *
          ((Adv[(P.com.toScheme hM).hidingExperiment R false,
              (P.com.toScheme hM).hidingExperiment R true] : ℝ) +
            Pr[(P.com.toScheme hM).bindingExperiment
              (bindOpenCollReduction w hw P seSetup E B pol q A)])) +
      (Experiment.succProbability (collisionExperiment (Digest := fun _ => V.Chal)
        hChal.evalBits (fun _ _ _ => true)
        (hChal.toConstFinder (spendDigestCollFinder S B pol .honest A)) n d) : ℝ) +
      (Experiment.succProbability (collisionExperiment (Digest := fun _ => D)
        hBody.evalBits (fun _ _ _ => true)
        (hBody.toConstFinder (spendBodyCollFinder S B pol .honest A)) n d) : ℝ) := by
  dsimp only
  have hbase := moleOnly_act_reqBind_body (voleAct w .full P).toActScheme
    (SpendReqBinding.ofHashCR hChal hBody d) pol hcd .honest A
  have hact := actBindAdv_voleAct_le_hiding w hw P hsig seSetup hse E
    (SpendReqBinding.ofHashCR hChal hBody d) pol hA
  rw [SpendReqBinding.pairDigest_ofHashCR,
    show (SpendReqBinding.ofHashCR hChal hBody d).bodyHash = hBody.eval d from rfl,
    hChal.digestCollAdv_eq_collisionExperiment _ n d,
    hBody.digestCollAdv_eq_collisionExperiment _ n d] at hbase
  linarith

end EndToEnd

end MoleSpec.RequestBinding.MoleOnly
