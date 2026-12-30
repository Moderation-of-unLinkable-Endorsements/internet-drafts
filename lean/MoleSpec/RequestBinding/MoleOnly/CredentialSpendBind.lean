module

public import MoleSpec.RequestBinding.MoleOnly.CredentialSpendBind.Game
public import MoleSpec.RequestBinding.MoleOnly.CredentialSpendBind.Discharge
public import MoleSpec.RequestBinding.MoleOnly.CredentialSpendBind.Interleaved

/-!
# MOLE-only Credential spend signing and quota

Public entry point for MOLE-only HTTP request signing with a single Credential spend proof
(VOLE-ACT, `{#spending}`), re-exporting `CredentialSpendBind.Game`,
`CredentialSpendBind.Discharge`, and `CredentialSpendBind.Interleaved` and combining them into the
end-to-end VOLE-ACT request-binding theorems `moleOnly_act_reqBind_voleAct`,
`moleOnly_act_reqBind_voleAct_u16`, `moleOnly_act_reqBind_body_voleAct`,
`moleOnly_act_reqBind_amount_voleAct`, the additive weak-SE `com'` theorems
`moleOnly_act_reqBind_com_voleAct` / `_u16` / `_comOnly_voleAct`, and the additive strong-SE
full-presentation theorems `moleOnly_act_reqBind_pres_voleAct` / `_u16` / `_presOnly_voleAct`.

Together, these modules prove five **separate** theorems (not a single joint bound) for the
**same** single spend proof carrying `challenge_digest = spendDigest sctx (sigBase req)`
(`S4`/`H2`/`S6` VOLE-ACT discharges take `extSetup`, `reqBind_*voleAct*` take joint-CRS `seSetup`,
and `unlink*` live in a separate malicious-Moderator game):

1. **Quota conservation & unissued-context unforgeability (all `SpendSignMode`s):**
   `moleOnly_act_S4`, `moleOnly_act_S4_u16`, `moleOnly_act_S4_multi`, `moleOnly_act_S4_binary`,
   `moleOnly_act_H2`, `moleOnly_act_H2_multi`, and VOLE-ACT discharges `moleOnly_act_S4_voleAct`,
   `moleOnly_act_S4_voleAct_ksOne`, `moleOnly_act_S4_voleAct_u16`,
   `moleOnly_act_S4_binary_voleAct`, and `moleOnly_act_H2_voleAct`. (`S4` is aggregate per-context;
   there is no `.full`-mode per-client quota-theft bound.)
2. **One-time presentation / replay prevention (all `SpendSignMode`s):** `moleOnly_act_S5`,
   `moleOnly_act_S5_multi` (probability `0`).
3. **Revocation & honest-Credential coverage:** `moleOnly_act_S6`, `moleOnly_act_S6_cover`,
   `moleOnly_act_S6_all`, `moleOnly_act_S6_multi`, and VOLE-ACT discharges
   `moleOnly_act_S6_voleAct`, `moleOnly_act_S6_voleAct_ksOne`, `moleOnly_act_S6_voleAct_u16`, and
   `moleOnly_act_S6_all_voleAct` (`SpendSignMode.honest`), plus `revoked_client_cannot_spendSign`
   (all `SpendSignMode`s, for `1 ≤ s`).
4. **Request binding / non-transplantability:** `moleOnly_act_reqBind` (covering `req`, `sctx`,
   `sb`, and `s`; plus `_sigBase`, `_spendCtx`, `_origin`, `_covered`, `moleOnly_act_carrier_bind`,
   `_amount`, `_body`, `_body_strict`, `_of_bodyHash_inj`, `_multi`, `_wire`, and `sigBase`-only
   `_keyed` with unkeyed `bodyHash`), `actBindAdv_voleAct_le`, `actBindAdv_voleAct_le_hiding`,
   `moleOnly_act_reqBind_voleAct`, `moleOnly_act_reqBind_voleAct_u16`,
   `moleOnly_act_reqBind_body_voleAct`, and `moleOnly_act_reqBind_amount_voleAct`. The VOLE-ACT
   discharges require `SpendSignMode.honest` (where `spendSign` is terminal per slot;
   `rawIssue_shadows_spend_nf_eq_one` shows disabling `rawIssue` is necessary, while
   `CredentialSpendBind.Interleaved` adds an interleaved `.honest` game lifting the
   terminal-per-slot restriction on `spendSign`, `submit`, `refund`, and `finalize`). Alongside the
   original theorem (which leaves `com'` and `π` unbound), additive theorems bind `com'` under weak
   fresh-statement `crsSimExtractAdv` (`moleOnly_act_reqBind_com_voleAct`,
   `moleOnly_act_interleaved_reqBind_com_voleAct`) and bind the full presentation `pres` including
   `π` under explicit `strongCrsSimExtractAdv` (`moleOnly_act_reqBind_pres_voleAct`,
   `moleOnly_act_interleaved_reqBind_pres_voleAct`). `sctx` remains unauthenticated.
5. **Spend-signed request unlinkability:** `moleOnly_act_unlink` (`PairRule.joint` and
   `PairRule.retire`, shared request per pair) with `moleOnly_act_unlink_voleAct`,
   `moleOnly_act_unlink_voleAct_hiding`, and `moleOnly_act_unlink_voleAct_u16`; plus
   `moleOnly_act_unlink_distinct` (distinct requests per pair, `PairRule.retire`) with
   `moleOnly_act_unlink_distinct_voleAct` (no continuing-chain distinct-request variant).

See `MoleSpec.Credential.VoleAct` and `MoleSpec.Credential.Prims` for inherited divergences from
`draft-authors-mole-vole-act.md` (salted proof-free `is_init`, unmodeled `Tag` hash / inert
`V.Salt`, `T_init = 0` permitted, `finalizeUpdate` overflow-check timing, `spendRel` ignoring
`st.chal`, `PKDigest(P)`, and CRS-vs-ROM). `SpendReqBinding` fixes no concrete length-prefixed
framing or domain-separation tag, so cross-protocol replay with non-HTTP VOLE-ACT spends is outside
the model.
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
Assuming `1 < 2 ^ w`, `P.sig.Correct`, joint-CRS `seSetup` matching `P.nizk.simSetup` (`hse`),
`pol.requireFullCoverage = true` (`hfc`), and `q`-query-bounded `A` (`hA`), chains
`moleOnly_act_reqBind`, `actBindAdv_voleAct_le_hiding`, and
`HashCR.digestCollAdv_eq_collisionExperiment` to bound `req`, `sctx`, `sb`, or `s` transplant under
an unrevealed honest `(ctx, nf)` by: `MoleSpec.Credential.Prims`'s multi-theorem adaptive `zkAdv`
(strictly stronger than `cslib-frontier`'s single-theorem `CRSNIZK.zkAdvantage`),
`CredentialSpendBind.Discharge`'s fresh-statement `crsSimExtractAdv` (bridged to
`MintPresent.simExtractFailExperiment`), `cslib-frontier`'s `Signature.Scheme.eufCmaExperiment`,
`Commitment.Scheme.bindingExperiment` (`bindCollReduction`), `q * (hidingExperiment +
bindingExperiment)` (where `q` multiplies **both** single-commitment `hidingExperiment` and
`bindingExperiment` on `bindOpenCollReduction`, for `1 + q` binding terms total), and **two**
`Cslib.Crypto.collisionExperiment` terms (for `hChal` and `hBody`) at a fixed shared `d : Param`
with `valid = true` and non-dependent `Digest`.

Scope: `HashCR.encode` must be globally injective (so `formatRfc9421` cannot be wrapped directly;
see `digestCollAdv_le_collisionExperiment_on`), and fixed finite `Digest` gives a concrete
single-`n` bound only. `bindSigReduction`, `bindCollReduction`, `bindHideReduction`, and
`bindOpenCollReduction` invoke `seSetup`, `simProve`, and `E` internally (no running-time bound);
bridging joint-CRS SE to ROM/Fiat–Shamir VOLEitH is external; `spendSign` is terminal per slot in
`.honest`; and `com'`/`π` are not bound. -/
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
          decide (e.req ≠ a.req ∨ e.sctx ≠ a.sctx ∨ e.sb ≠ a.sb ∨ e.s ≠ a.s))) A] ≤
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
  rw [SpendReqBinding.pairDigest_ofHashCR, SpendReqBinding.bodyHash_ofHashCR,
    hChal.digestCollAdv_eq_collisionExperiment _ n d,
    hBody.digestCollAdv_eq_collisionExperiment _ n d] at hbase
  linarith

/-- **16-bit (`U16`) specialization of `moleOnly_act_reqBind_voleAct` (`mode = .honest`).**
Requires `P.sig.Correct`, joint-CRS `hse`, `pol.requireFullCoverage = true`, and `q`-query-bounded
`A` (`hA`). Carries the same RHS and scope as `moleOnly_act_reqBind_voleAct`: `MoleSpec.Credential`
`zkAdv`, `crsSimExtractAdv`, `eufCmaExperiment`, `bindingExperiment` (`bindCollReduction`),
`q * (hidingExperiment + bindingExperiment (bindOpenCollReduction))`, and two `collisionExperiment`
terms (`hChal`, `hBody`) at a fixed shared `d : Param` (`valid = true`, globally injective
`HashCR.encode`, non-dependent `Digest`), with internal `seSetup`/`simProve`/`E` calls in the last
four `actBindAdv` reductions and an external ROM/Fiat–Shamir gap. -/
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
          decide (e.req ≠ a.req ∨ e.sctx ≠ a.sctx ∨ e.sb ≠ a.sb ∨ e.s ≠ a.s))) A] ≤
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

/-- **End-to-end VOLE-ACT body-tampering resistance (`mode = .honest`).** Requires `1 < 2 ^ w`,
`P.sig.Correct`, joint-CRS `hse`, `pol.requireContentDigest = true` (permitting uncovered headers,
though rejecting bodyless `;body` requests; see `moleOnly_act_reqBind_body_strict`), and
`q`-query-bounded `A` (`hA`). Carries the same 7-term RHS and scope as
`moleOnly_act_reqBind_voleAct` (`MoleSpec.Credential` `zkAdv`, `crsSimExtractAdv`,
`eufCmaExperiment`, `bindingExperiment (bindCollReduction)`,
`q * (hidingExperiment + bindingExperiment (bindOpenCollReduction))`, and two `collisionExperiment`
terms at fixed shared `d : Param` with `valid = true`, globally injective `HashCR.encode`, and
non-dependent `Digest`; internal `seSetup`/`simProve`/`E` calls; external ROM/Fiat–Shamir gap). -/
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
  rw [SpendReqBinding.pairDigest_ofHashCR, SpendReqBinding.bodyHash_ofHashCR,
    hChal.digestCollAdv_eq_collisionExperiment _ n d,
    hBody.digestCollAdv_eq_collisionExperiment _ n d] at hbase
  linarith

omit [DecidableEq SCtx] [Inhabited SCtx] in
/-- **End-to-end VOLE-ACT spend-amount binding (`mode = .honest`, no hash-collision terms).**
Assuming `1 < 2 ^ w`, `P.sig.Correct`, joint-CRS `hse`, and `q`-query-bounded `A` (`hA`), chains
`moleOnly_act_reqBind_amount` and `actBindAdv_voleAct_le_hiding` to bound `e.s ≠ a.s` under an
unrevealed honest `(ctx, nf)` by `MoleSpec.Credential` `zkAdv`, `crsSimExtractAdv`,
`eufCmaExperiment`, `bindingExperiment (bindCollReduction)`, and
`q * (hidingExperiment + bindingExperiment (bindOpenCollReduction))` (same scope and internal
`seSetup`/`simProve`/`E` and ROM/Fiat–Shamir caveats as `actBindAdv_voleAct_le_hiding`). -/
theorem moleOnly_act_reqBind_amount_voleAct {Out : Type} (w : ℕ) (hw : 1 < 2 ^ w)
    (P : VoleActPrims w V) (hsig : P.sig.Correct)
    (seSetup : ProbComp ((V.CRS × V.Trap) × ExtTrap))
    (hse : ProbComp.eval (Prod.fst <$> seSetup) = ProbComp.eval P.nizk.simSetup)
    (E : Extractor V.CRS ExtTrap (SpendStmt V) (SpendWit V) V.Pi)
    (B : SpendReqBinding SCtx Origin D V.Chal) (pol : VerifyPolicy Origin)
    {A : SpendSignAdversary w (voleActTypes V) SCtx Origin D Out} {q : ℕ}
    (hA : ∀ pp pk, (A pp pk).IsQueryBounded q) :
    let S := (voleAct w .full P).toActScheme
    let hM := comMsg_nontrivial w hw V
    let R := hideOneReduction P.com hM (dummyMsg w V) 1
      (bindHideReduction w hw P seSetup E B pol q A)
    Pr[spendSignExperiment S B pol .honest (fun _ st =>
        decide (FieldTransplanted st fun e a => decide (e.s ≠ a.s))) A] ≤
      (zkAdv P.nizk (spendRel w .full P) (bindZkReduction w P B pol A) : ℝ) +
        crsSimExtractAdv P.nizk seSetup E (spendRel w .full P) (bindSeReduction w P B pol A) +
        Pr[P.sig.eufCmaExperiment (bindSigReduction w P seSetup E B pol A)] +
        Pr[(P.com.toScheme hM).bindingExperiment (bindCollReduction w P seSetup E B pol A)] +
        (q : ℝ) *
          ((Adv[(P.com.toScheme hM).hidingExperiment R false,
              (P.com.toScheme hM).hidingExperiment R true] : ℝ) +
            Pr[(P.com.toScheme hM).bindingExperiment
              (bindOpenCollReduction w hw P seSetup E B pol q A)]) :=
  (moleOnly_act_reqBind_amount (voleAct w .full P).toActScheme B pol .honest A).trans
    (actBindAdv_voleAct_le_hiding w hw P hsig seSetup hse E B pol hA)

/-- **End-to-end VOLE-ACT request + `com'` binding (`mode = .honest`, weak SE).** Chains
`moleOnly_act_reqBind_com` and `actBindComAdv_voleAct_le_hiding` to protect `req`, `sctx`, `sb`,
`s`, and the change commitment `com'` (`voleActPresCom`) under the **existing fresh-statement
(weak) `crsSimExtractAdv`** assumption. Protecting Client change and refund therefore does not
require strong simulation-extractability. -/
theorem moleOnly_act_reqBind_com_voleAct {Out : Type} (w : ℕ) (hw : 1 < 2 ^ w)
    (P : VoleActPrims w V) (hsig : P.sig.Correct)
    (seSetup : ProbComp ((V.CRS × V.Trap) × ExtTrap))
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
      (bindComHideReduction w hw P seSetup E B pol q A)
    Pr[spendSignExperiment S B pol .honest (fun _ st =>
        decide (FieldTransplanted st fun e a =>
          decide (e.req ≠ a.req ∨ e.sctx ≠ a.sctx ∨ e.sb ≠ a.sb ∨ e.s ≠ a.s ∨
            voleActPresCom e.pres ≠ voleActPresCom a.pres))) A] ≤
      ((zkAdv P.nizk (spendRel w .full P) (bindComZkReduction w P B pol A) : ℝ) +
        crsSimExtractAdv P.nizk seSetup E (spendRel w .full P) (bindComSeReduction w P B pol A) +
        Pr[P.sig.eufCmaExperiment (bindComSigReduction w P seSetup E B pol A)] +
        Pr[(P.com.toScheme hM).bindingExperiment (bindComCollReduction w P seSetup E B pol A)] +
        (q : ℝ) *
          ((Adv[(P.com.toScheme hM).hidingExperiment R false,
              (P.com.toScheme hM).hidingExperiment R true] : ℝ) +
            Pr[(P.com.toScheme hM).bindingExperiment
              (bindComOpenCollReduction w hw P seSetup E B pol q A)])) +
      (Experiment.succProbability (collisionExperiment (Digest := fun _ => V.Chal)
        hChal.evalBits (fun _ _ _ => true)
        (hChal.toConstFinder (spendDigestCollFinder S B pol .honest A)) n d) : ℝ) +
      (Experiment.succProbability (collisionExperiment (Digest := fun _ => D)
        hBody.evalBits (fun _ _ _ => true)
        (hBody.toConstFinder (spendBodyCollFinder S B pol .honest A)) n d) : ℝ) := by
  dsimp only
  have hbase := moleOnly_act_reqBind_com (voleAct w .full P).toActScheme voleActPresCom
    (SpendReqBinding.ofHashCR hChal hBody d) pol hfc .honest A
  have hact := actBindComAdv_voleAct_le_hiding w hw P hsig seSetup hse E
    (SpendReqBinding.ofHashCR hChal hBody d) pol hA
  rw [SpendReqBinding.pairDigest_ofHashCR, SpendReqBinding.bodyHash_ofHashCR,
    hChal.digestCollAdv_eq_collisionExperiment _ n d,
    hBody.digestCollAdv_eq_collisionExperiment _ n d] at hbase
  linarith

/-- **16-bit (`U16`) specialization of `moleOnly_act_reqBind_com_voleAct` (weak SE).** -/
theorem moleOnly_act_reqBind_com_voleAct_u16 {Out : Type} (P : VoleActPrims 16 V)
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
      (bindComHideReduction 16 (by decide) P seSetup E B pol q A)
    Pr[spendSignExperiment S B pol .honest (fun _ st =>
        decide (FieldTransplanted st fun e a =>
          decide (e.req ≠ a.req ∨ e.sctx ≠ a.sctx ∨ e.sb ≠ a.sb ∨ e.s ≠ a.s ∨
            voleActPresCom e.pres ≠ voleActPresCom a.pres))) A] ≤
      ((zkAdv P.nizk (spendRel 16 .full P) (bindComZkReduction 16 P B pol A) : ℝ) +
        crsSimExtractAdv P.nizk seSetup E (spendRel 16 .full P) (bindComSeReduction 16 P B pol A) +
        Pr[P.sig.eufCmaExperiment (bindComSigReduction 16 P seSetup E B pol A)] +
        Pr[(P.com.toScheme hM).bindingExperiment (bindComCollReduction 16 P seSetup E B pol A)] +
        (q : ℝ) *
          ((Adv[(P.com.toScheme hM).hidingExperiment R false,
              (P.com.toScheme hM).hidingExperiment R true] : ℝ) +
            Pr[(P.com.toScheme hM).bindingExperiment
              (bindComOpenCollReduction 16 (by decide) P seSetup E B pol q A)])) +
      (Experiment.succProbability (collisionExperiment (Digest := fun _ => V.Chal)
        hChal.evalBits (fun _ _ _ => true)
        (hChal.toConstFinder (spendDigestCollFinder S B pol .honest A)) n d) : ℝ) +
      (Experiment.succProbability (collisionExperiment (Digest := fun _ => D)
        hBody.evalBits (fun _ _ _ => true)
        (hBody.toConstFinder (spendBodyCollFinder S B pol .honest A)) n d) : ℝ) :=
  moleOnly_act_reqBind_com_voleAct 16 (by decide) P hsig seSetup hse E hChal hBody n d pol hfc hA

omit [DecidableEq SCtx] [Inhabited SCtx] in
/-- **End-to-end VOLE-ACT change-commitment (`com'`) binding (`mode = .honest`, weak SE, no
hash-collision terms).** -/
theorem moleOnly_act_reqBind_comOnly_voleAct {Out : Type} (w : ℕ) (hw : 1 < 2 ^ w)
    (P : VoleActPrims w V) (hsig : P.sig.Correct)
    (seSetup : ProbComp ((V.CRS × V.Trap) × ExtTrap))
    (hse : ProbComp.eval (Prod.fst <$> seSetup) = ProbComp.eval P.nizk.simSetup)
    (E : Extractor V.CRS ExtTrap (SpendStmt V) (SpendWit V) V.Pi)
    (B : SpendReqBinding SCtx Origin D V.Chal) (pol : VerifyPolicy Origin)
    {A : SpendSignAdversary w (voleActTypes V) SCtx Origin D Out} {q : ℕ}
    (hA : ∀ pp pk, (A pp pk).IsQueryBounded q) :
    let S := (voleAct w .full P).toActScheme
    let hM := comMsg_nontrivial w hw V
    let R := hideOneReduction P.com hM (dummyMsg w V) 1
      (bindComHideReduction w hw P seSetup E B pol q A)
    Pr[spendSignExperiment S B pol .honest (fun _ st =>
        decide (FieldTransplanted st fun e a =>
          decide (voleActPresCom e.pres ≠ voleActPresCom a.pres))) A] ≤
      (zkAdv P.nizk (spendRel w .full P) (bindComZkReduction w P B pol A) : ℝ) +
        crsSimExtractAdv P.nizk seSetup E (spendRel w .full P) (bindComSeReduction w P B pol A) +
        Pr[P.sig.eufCmaExperiment (bindComSigReduction w P seSetup E B pol A)] +
        Pr[(P.com.toScheme hM).bindingExperiment (bindComCollReduction w P seSetup E B pol A)] +
        (q : ℝ) *
          ((Adv[(P.com.toScheme hM).hidingExperiment R false,
              (P.com.toScheme hM).hidingExperiment R true] : ℝ) +
            Pr[(P.com.toScheme hM).bindingExperiment
              (bindComOpenCollReduction w hw P seSetup E B pol q A)]) :=
  (moleOnly_act_reqBind_comOnly (voleAct w .full P).toActScheme voleActPresCom B pol .honest
    A).trans (actBindComAdv_voleAct_le_hiding w hw P hsig seSetup hse E B pol hA)

/-- **End-to-end VOLE-ACT full-presentation binding (`mode = .honest`, strong SE).** Chains
`moleOnly_act_reqBind_pres` and `actBindPresAdv_voleAct_le_hiding` to protect `req`, `sctx`, `sb`,
`s`, and every field of `pres` (including `com'` and proof `π`) under explicit strong
simulation-extractability (`strongCrsSimExtractAdv`). Strong SE for Fiat-Shamir VOLEitH remains an
external primitive-bridge obligation. -/
theorem moleOnly_act_reqBind_pres_voleAct [DecidableEq V.Pi] {Out : Type} (w : ℕ) (hw : 1 < 2 ^ w)
    (P : VoleActPrims w V) (hsig : P.sig.Correct)
    (seSetup : ProbComp ((V.CRS × V.Trap) × ExtTrap))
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
      (bindPresHideReduction w hw P seSetup E B pol q A)
    Pr[spendSignExperiment S B pol .honest (fun _ st =>
        decide (FieldTransplanted st fun e a =>
          decide (e.req ≠ a.req ∨ e.sctx ≠ a.sctx ∨ e.sb ≠ a.sb ∨ e.s ≠ a.s ∨
            e.pres ≠ a.pres))) A] ≤
      ((zkAdv P.nizk (spendRel w .full P) (bindPresZkReduction w P B pol A) : ℝ) +
        strongCrsSimExtractAdv P.nizk seSetup E (spendRel w .full P)
          (bindPresStrongSeReduction w P B pol A) +
        Pr[P.sig.eufCmaExperiment (bindPresSigReduction w P seSetup E B pol A)] +
        Pr[(P.com.toScheme hM).bindingExperiment (bindPresCollReduction w P seSetup E B pol A)] +
        (q : ℝ) *
          ((Adv[(P.com.toScheme hM).hidingExperiment R false,
              (P.com.toScheme hM).hidingExperiment R true] : ℝ) +
            Pr[(P.com.toScheme hM).bindingExperiment
              (bindPresOpenCollReduction w hw P seSetup E B pol q A)])) +
      (Experiment.succProbability (collisionExperiment (Digest := fun _ => V.Chal)
        hChal.evalBits (fun _ _ _ => true)
        (hChal.toConstFinder (spendDigestCollFinder S B pol .honest A)) n d) : ℝ) +
      (Experiment.succProbability (collisionExperiment (Digest := fun _ => D)
        hBody.evalBits (fun _ _ _ => true)
        (hBody.toConstFinder (spendBodyCollFinder S B pol .honest A)) n d) : ℝ) := by
  dsimp only
  have hbase := moleOnly_act_reqBind_pres (voleAct w .full P).toActScheme
    (SpendReqBinding.ofHashCR hChal hBody d) pol hfc .honest A
  have hact := actBindPresAdv_voleAct_le_hiding w hw P hsig seSetup hse E
    (SpendReqBinding.ofHashCR hChal hBody d) pol hA
  rw [SpendReqBinding.pairDigest_ofHashCR, SpendReqBinding.bodyHash_ofHashCR,
    hChal.digestCollAdv_eq_collisionExperiment _ n d,
    hBody.digestCollAdv_eq_collisionExperiment _ n d] at hbase
  linarith

/-- **16-bit (`U16`) specialization of `moleOnly_act_reqBind_pres_voleAct` (strong SE).** -/
theorem moleOnly_act_reqBind_pres_voleAct_u16 [DecidableEq V.Pi] {Out : Type}
    (P : VoleActPrims 16 V) (hsig : P.sig.Correct)
    (seSetup : ProbComp ((V.CRS × V.Trap) × ExtTrap))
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
      (bindPresHideReduction 16 (by decide) P seSetup E B pol q A)
    Pr[spendSignExperiment S B pol .honest (fun _ st =>
        decide (FieldTransplanted st fun e a =>
          decide (e.req ≠ a.req ∨ e.sctx ≠ a.sctx ∨ e.sb ≠ a.sb ∨ e.s ≠ a.s ∨
            e.pres ≠ a.pres))) A] ≤
      ((zkAdv P.nizk (spendRel 16 .full P) (bindPresZkReduction 16 P B pol A) : ℝ) +
        strongCrsSimExtractAdv P.nizk seSetup E (spendRel 16 .full P)
          (bindPresStrongSeReduction 16 P B pol A) +
        Pr[P.sig.eufCmaExperiment (bindPresSigReduction 16 P seSetup E B pol A)] +
        Pr[(P.com.toScheme hM).bindingExperiment (bindPresCollReduction 16 P seSetup E B pol A)] +
        (q : ℝ) *
          ((Adv[(P.com.toScheme hM).hidingExperiment R false,
              (P.com.toScheme hM).hidingExperiment R true] : ℝ) +
            Pr[(P.com.toScheme hM).bindingExperiment
              (bindPresOpenCollReduction 16 (by decide) P seSetup E B pol q A)])) +
      (Experiment.succProbability (collisionExperiment (Digest := fun _ => V.Chal)
        hChal.evalBits (fun _ _ _ => true)
        (hChal.toConstFinder (spendDigestCollFinder S B pol .honest A)) n d) : ℝ) +
      (Experiment.succProbability (collisionExperiment (Digest := fun _ => D)
        hBody.evalBits (fun _ _ _ => true)
        (hBody.toConstFinder (spendBodyCollFinder S B pol .honest A)) n d) : ℝ) :=
  moleOnly_act_reqBind_pres_voleAct 16 (by decide) P hsig seSetup hse E hChal hBody n d pol hfc hA

omit [DecidableEq SCtx] [Inhabited SCtx] in
/-- **End-to-end VOLE-ACT full-presentation non-malleability (`mode = .honest`, strong SE, no
hash-collision terms).** -/
theorem moleOnly_act_reqBind_presOnly_voleAct [DecidableEq V.Pi] {Out : Type} (w : ℕ)
    (hw : 1 < 2 ^ w) (P : VoleActPrims w V) (hsig : P.sig.Correct)
    (seSetup : ProbComp ((V.CRS × V.Trap) × ExtTrap))
    (hse : ProbComp.eval (Prod.fst <$> seSetup) = ProbComp.eval P.nizk.simSetup)
    (E : Extractor V.CRS ExtTrap (SpendStmt V) (SpendWit V) V.Pi)
    (B : SpendReqBinding SCtx Origin D V.Chal) (pol : VerifyPolicy Origin)
    {A : SpendSignAdversary w (voleActTypes V) SCtx Origin D Out} {q : ℕ}
    (hA : ∀ pp pk, (A pp pk).IsQueryBounded q) :
    let S := (voleAct w .full P).toActScheme
    let hM := comMsg_nontrivial w hw V
    let R := hideOneReduction P.com hM (dummyMsg w V) 1
      (bindPresHideReduction w hw P seSetup E B pol q A)
    Pr[spendSignExperiment S B pol .honest (fun _ st =>
        decide (FieldTransplanted st fun e a => decide (e.pres ≠ a.pres))) A] ≤
      (zkAdv P.nizk (spendRel w .full P) (bindPresZkReduction w P B pol A) : ℝ) +
        strongCrsSimExtractAdv P.nizk seSetup E (spendRel w .full P)
          (bindPresStrongSeReduction w P B pol A) +
        Pr[P.sig.eufCmaExperiment (bindPresSigReduction w P seSetup E B pol A)] +
        Pr[(P.com.toScheme hM).bindingExperiment (bindPresCollReduction w P seSetup E B pol A)] +
        (q : ℝ) *
          ((Adv[(P.com.toScheme hM).hidingExperiment R false,
              (P.com.toScheme hM).hidingExperiment R true] : ℝ) +
            Pr[(P.com.toScheme hM).bindingExperiment
              (bindPresOpenCollReduction w hw P seSetup E B pol q A)]) :=
  (moleOnly_act_reqBind_presOnly (voleAct w .full P).toActScheme B pol .honest A).trans
    (actBindPresAdv_voleAct_le_hiding w hw P hsig seSetup hse E B pol hA)

end EndToEnd

end MoleSpec.RequestBinding.MoleOnly
