module

public import MoleSpec.Credential.Discharge
public import CslibFrontier.Crypto.Protocols.AnonymousToken.MintPresent.Common
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Tactic.SuppCases

/-!
# Credentials: challenge binding and non-malleability (S3-style)

In `MoleSpec.Credential.VoleAct`, `spendRel` faithfully matches the VOLE-ACT circuit: it checks
bounds, signature verification, commitment openings, `is_init`, and the integer balance equation,
and places **no** internal constraint on `SpendStmt.chal` (`spendRel_indep_chal`). Even so,
`chal` is part of the NIZK public statement `SpendStmt V`, so fresh-statement (weak)
simulation-extractability binds a VOLE-ACT spend proof to its `challenge_digest`.

This module defines an S3-style single-target Credential challenge-binding game
(`ChalBindAdversary`, `chalBindExperiment`, `chalBindAdv`) and discharges it for
`voleAct w .full P` under fresh-statement (weak) simulation-extractability (`weakSimExtractAdv`,
bridged to `cslib-frontier`'s `MintPresent.simExtractFailExperiment`), with tight `1`-query
reductions (no query-count multiplier):

1. `chalBindZkReduction` (`≤ 1` proving query, no `E`/`td`/`etd`): replaces the single honest
   spend proof for `chal₀` with `P.nizk.simProve`, paying `zkAdv`.
2. `chalBindSeReduction` (`≤ 1` `simProve` query, no `E`/`td`/`etd`): because the forged spend
   carries `chal₁ ≠ chal₀`, its statement `stmt₁` differs from `stmt₀` even though `spendRel`
   ignores `chal`; fresh-statement `weakSimExtractAdv` therefore extracts a valid witness `wt`.
3. `chalBindSigReduction` (`≤ 1` signing query): if the extracted tag differs from the single
   issued tag `τ₀`, it forges under `P.sig` (`eufCmaExperiment`).
4. `chalBindCollReduction`: if the extracted tag equals `τ₀` with a different committed message,
   it breaks commitment binding directly (`bindingExperiment`).
5. `chalBindHideReduction` (`≤ 1` `hideGame` query) and `chalBindOpenCollReduction`: if the
   extracted witness opens the issued commitment `c₀` to the honest message `m₀ = (nf₀, ctx, 0)`,
   a single commitment-hiding hop flips `c₀` to `chalFlipMsg hw m₀`, turning the extracted opening
   into a commitment-binding collision (`hidingExperiment + bindingExperiment`).

## Scope boundaries

* **Single-target game:** the adversary receives one honest Credential issuance and one honest
  spend presentation for its chosen `(ctx, c, chal₀, s₀)` and wins by producing any accepted
  presentation `(ctx₁, chal₁, pres₁)` with `chal₁ ≠ chal₀` (whether or not `nf₁ = nf₀`, `ctx₁ =
  ctx`, or `s₁ = s₀`). Multi-query adaptive spend-binding in HTTP request binding is treated
  separately in `MoleSpec.RequestBinding.MoleOnly.CredentialSpendBind`.
* **Joint CRS weak SE and ROM gap:** `seSetup` simulates and extracts under the same CRS
  (`Prod.fst <$> seSetup` matches `P.nizk.simSetup`), with a deterministic stateless `Extractor`
  `E`. Concrete VOLE-ACT uses Fiat-Shamir VOLEitH in the random-oracle model; bridging CRS SE to
  ROM/Fiat-Shamir is external.
* **Extractor efficiency:** `chalBindSigReduction`, `chalBindCollReduction`,
  `chalBindHideReduction`, and `chalBindOpenCollReduction` invoke `seSetup`, `P.nizk.simProve`,
  and `E` internally (no formal running-time bound). `chalBindZkReduction` and
  `chalBindSeReduction` do not invoke `E`, `td`, or `etd`.
-/

@[expose] public section

namespace MoleSpec.Credential

open Cslib Cslib.Crypto Cslib.Probability Cslib.Crypto.Protocols
open Cslib.Crypto.AnonymousToken.MintPresent
open scoped NNReal ENNReal

/-! ### `spendRel` independence of `chal` and weak CRS simulation-extractability -/

/-- `spendRel` places no internal constraint on `SpendStmt.chal`, matching the VOLE-ACT circuit
where `challenge_digest` enters only as a public statement input to the NIZK. -/
theorem spendRel_indep_chal {V : VoleActTypes} [Inhabited V.Ctx] {w : ℕ} {b : Binding}
    {P : VoleActPrims w V} {wt : SpendWit V} {st : SpendStmt V} (chal' : V.Chal) :
    spendRel w b P wt st ↔ spendRel w b P wt { st with chal := chal' } :=
  Iff.rfl

/-- Decidable equality on `SpendStmt V` from decidable equality on its field types. -/
def decEqSpendStmtCred {V : VoleActTypes} [DecidableEq V.CK] [DecidableEq V.SPK]
    [DecidableEq V.Ctx] [DecidableEq V.Chal] [DecidableEq V.Nf] [DecidableEq V.Com] :
    DecidableEq (SpendStmt V)
  | ⟨ck₁, pk₁, c₁, ch₁, nf₁, s₁, cm₁⟩, ⟨ck₂, pk₂, c₂, ch₂, nf₂, s₂, cm₂⟩ =>
    decidable_of_iff
      (ck₁ = ck₂ ∧ pk₁ = pk₂ ∧ c₁ = c₂ ∧ ch₁ = ch₂ ∧ nf₁ = nf₂ ∧ s₁ = s₂ ∧ cm₁ = cm₂)
      ⟨by rintro ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩; rfl,
       by intro h; cases h; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

/-- Scoped `DecidableEq (SpendStmt V)` instance for `MoleSpec.Credential`. -/
scoped instance instDecidableEqSpendStmtCred {V : VoleActTypes} [DecidableEq V.CK]
    [DecidableEq V.SPK] [DecidableEq V.Ctx] [DecidableEq V.Chal] [DecidableEq V.Nf]
    [DecidableEq V.Com] : DecidableEq (SpendStmt V) :=
  decEqSpendStmtCred

section WeakSimExtract

variable {CRS Trap ExtTrap X W Pi : Type}

/-- View a `CRSNIZK` at fixed `(crs, td)` as a `MintPresent.PresentationSystem`. -/
def nizkToPresentationSystem (N : CRSNIZK CRS Trap X W Pi) (Rel : W → X → Prop)
    (crs : CRS) (td : Trap) : PresentationSystem X W Pi where
  rel x w := Rel w x
  prove := N.prove crs
  verify := N.verify crs
  simProve := N.simProve crs td

/-- Fresh-statement (weak) CRS simulation-extractability `OracleGame` for a fixed `(crs, td, etd)`
and deterministic, stateless `Extractor` `E`. The adversary may query `N.simProve crs td` on
arbitrary statements and wins on a fresh statement `x ∉ log` whose proof escapes `E`. -/
def weakSimExtractGame [DecidableEq X] (N : CRSNIZK CRS Trap X W Pi)
    (E : Extractor CRS ExtTrap X W Pi) (Rel : W → X → Prop) [∀ w x, Decidable (Rel w x)]
    (crs : CRS) (td : Trap) (etd : ExtTrap) :
    OracleGame (fun _ : X => Pi) (List X) CRS (Option (X × Pi)) where
  init := pure (crs, [])
  oracle x := fun log => N.simProve crs td x >>= fun π => pure (π, x :: log)
  finish out log :=
    match out with
    | none => false
    | some xπ => decide (xπ.1 ∉ log) && Escapes N E Rel crs etd xπ.1 xπ.2

/-- Fresh-statement (weak) CRS simulation-extractability experiment under joint
`seSetup : ProbComp ((CRS × Trap) × ExtTrap)`. -/
def weakSimExtractExperiment [DecidableEq X] (N : CRSNIZK CRS Trap X W Pi)
    (seSetup : ProbComp ((CRS × Trap) × ExtTrap)) (E : Extractor CRS ExtTrap X W Pi)
    (Rel : W → X → Prop) [∀ w x, Decidable (Rel w x)]
    (B : CRS → ProbOracleComp (fun _ : X => Pi) (Option (X × Pi))) : Experiment :=
  seSetup >>= fun s => (weakSimExtractGame N E Rel s.1.1 s.1.2 s.2).run B

/-- Fresh-statement (weak) CRS simulation-extractability advantage. -/
noncomputable def weakSimExtractAdv [DecidableEq X] (N : CRSNIZK CRS Trap X W Pi)
    (seSetup : ProbComp ((CRS × Trap) × ExtTrap)) (E : Extractor CRS ExtTrap X W Pi)
    (Rel : W → X → Prop) [∀ w x, Decidable (Rel w x)]
    (B : CRS → ProbOracleComp (fun _ : X => Pi) (Option (X × Pi))) : ℝ :=
  Pr[weakSimExtractExperiment N seSetup E Rel B]

/-- **Exact bridge to `MintPresent.simExtractFailExperiment`.** `weakSimExtractExperiment` has the
same outcome distribution as sampling `((crs, td), etd) ← seSetup` and running
`cslib-frontier`'s `simExtractFailExperiment` on `nizkToPresentationSystem N Rel crs td`. -/
theorem eval_weakSimExtractExperiment_eq_simExtractFail [DecidableEq X]
    (N : CRSNIZK CRS Trap X W Pi) (seSetup : ProbComp ((CRS × Trap) × ExtTrap))
    (E : Extractor CRS ExtTrap X W Pi) (Rel : W → X → Prop) [∀ w x, Decidable (Rel w x)]
    (B : CRS → ProbOracleComp (fun _ : X => Pi) (Option (X × Pi))) :
    ProbComp.eval (weakSimExtractExperiment N seSetup E Rel B) =
      ProbComp.eval (seSetup >>= fun s =>
        simExtractFailExperiment (nizkToPresentationSystem N Rel s.1.1 s.1.2)
          (E s.1.1 s.2) (B s.1.1)) := by
  refine eval_bind_congr_of_support seSetup fun ⟨⟨crs, td⟩, etd⟩ _ => ?_
  let G₀ : OracleGame (fun _ : X => Pi) (List (X × Pi)) CRS (Option (X × Pi)) :=
    { init := pure (crs, [])
      oracle := fun q log => (fun r => (r, log ++ [(q, r)])) <$> N.simProve crs td q
      finish := fun out log =>
        match out with
        | none => false
        | some sp =>
          decide (sp.1 ∉ log.map Prod.fst) && N.verify crs sp.1 sp.2 &&
            match E crs etd sp.1 sp.2 with
            | none => true
            | some w => !decide (Rel w sp.1) }
  have hrep := OracleGame.eval_run_eq_of_represent G₀ (weakSimExtractGame N E Rel crs td etd)
    (fun log => (log.map Prod.fst).reverse)
    (by simp [G₀, weakSimExtractGame, PMF.pure_map])
    (fun x log => by
      simp only [OracleGame.oracleLaw, G₀, weakSimExtractGame,
        ProbComp.eval_map, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_comp]
      refine congrArg (fun f => PMF.map f _) (funext fun π => ?_)
      simp)
    (fun out log => by
      cases out with
      | none => rfl
      | some sp =>
        rw [Bool.eq_iff_iff]
        cases hE : E crs etd sp.1 sp.2 <;>
          simp [G₀, weakSimExtractGame, Escapes, hE, and_assoc])
    B
  rw [← hrep]
  simp only [OracleGame.run, G₀, simExtractFailExperiment, nizkToPresentationSystem, pure_bind,
    ProbOracleComp.runLog, ProbComp.eval_bind]
  refine congrArg _ (funext fun ⟨out, log⟩ => ?_)
  cases out with
  | none => rfl
  | some sp =>
    simp only [ProbComp.eval_pure]
    congr 1
    rw [Bool.eq_iff_iff]
    cases E crs etd sp.1 sp.2 with
    | none => simp
    | some w => by_cases hr : Rel w sp.1 <;> simp [hr]

/-- If `E` extracts a valid witness for every verifying `(x, π)` on every supported `(crs, etd)`,
then `weakSimExtractAdv` is `0`. -/
theorem weakSimExtractAdv_eq_zero_of_sound [DecidableEq X] (N : CRSNIZK CRS Trap X W Pi)
    (seSetup : ProbComp ((CRS × Trap) × ExtTrap)) (E : Extractor CRS ExtTrap X W Pi)
    (Rel : W → X → Prop) [∀ w x, Decidable (Rel w x)]
    (hsound : ∀ s ∈ (ProbComp.eval seSetup).support, ∀ x π,
      N.verify s.1.1 x π = true → ∃ w, E s.1.1 s.2 x π = some w ∧ Rel w x)
    (B : CRS → ProbOracleComp (fun _ : X => Pi) (Option (X × Pi))) :
    weakSimExtractAdv N seSetup E Rel B = 0 := by
  refine pr_eq_zero_of_forall_mem_support fun b hb => ?_
  rw [weakSimExtractExperiment, ProbComp.eval_bind, PMF.mem_support_bind_iff] at hb
  obtain ⟨s, hs, hb⟩ := hb
  rw [OracleGame.eval_run, PMF.mem_support_map_iff] at hb
  obtain ⟨⟨out, log⟩, -, rfl⟩ := hb
  cases out with
  | none => rfl
  | some xπ =>
    simp only [weakSimExtractGame, Escapes]
    cases hv : N.verify s.1.1 xπ.1 xπ.2 with
    | false => simp
    | true =>
      obtain ⟨w, hw, hrel⟩ := hsound s hs xπ.1 xπ.2 hv
      simp [hw, hrel]

end WeakSimExtract

/-! ### Abstract S3-style Credential challenge-binding game -/

/-- A two-stage adversary for single-target Credential challenge binding (S3-style):
* `choose`: given public parameters `pp` and Moderator public key `pk`, chooses a target
  `(ctx, c, chal₀, s₀)` and retained state `σ`.
* `forge`: receives the honest issuance transcript `(ireq, iresp)` and the honest spend
  presentation `pres₀` for `(ctx, chal₀, s₀)`, and outputs a candidate `(ctx₁, chal₁, pres₁)`. -/
structure ChalBindAdversary (w : ℕ) (T : ActTypes) (σ : Type) where
  /-- Choose target context, initial balance, challenge, spend amount, and private state. -/
  choose : T.PP → T.PK → ProbComp ((T.Ctx × Balance w × T.Chal × ℕ) × σ)
  /-- Given the honest issuance transcript and spend presentation for `chal₀`, forge a presentation
  for a distinct challenge `chal₁ ≠ chal₀`. -/
  forge : σ → T.IssueReq → T.IssueResp → T.Pres → ProbComp (T.Ctx × T.Chal × T.Pres)

/-- **S3-style single-target Credential challenge-binding experiment.** Samples honest `(pp, pk,
sk)`, lets `A.choose` pick `(ctx, c, chal₀, s₀)`, runs honest issuance and a single honest spend
presentation for `chal₀`, hands `(ireq, iresp, pres₀)` to `A.forge`, and succeeds iff `A.forge`
produces an accepted spend presentation `(ctx₁, chal₁, pres₁)` with `chal₁ ≠ chal₀`. -/
def chalBindExperiment {w : ℕ} {T : ActTypes} [DecidableEq T.Chal] {σ : Type}
    (S : ActScheme w T) (A : ChalBindAdversary w T σ) : Experiment :=
  S.setup >>= fun pp =>
  S.keyGen pp >>= fun ks =>
  A.choose pp ks.1 >>= fun ch =>
  let ctx := ch.1.1
  let c := ch.1.2.1
  let chal₀ := ch.1.2.2.1
  let s₀ := ch.1.2.2.2
  let st := ch.2
  if s₀ ≤ c.val then
    S.issueReq pp ks.1 ctx c >>= fun ir =>
    S.issue pp ks.2 ctx c ir.2 >>= fun oresp =>
    match oresp with
    | none => pure false
    | some iresp =>
      match S.finalizeIssue pp ks.1 ctx c ir.1 iresp with
      | none => pure false
      | some cred =>
        S.present pp ks.1 ctx chal₀ cred s₀ >>= fun op =>
        match op with
        | none => pure false
        | some psp =>
          A.forge st ir.2 iresp psp.2 >>= fun cand =>
          pure (decide (cand.2.1 ≠ chal₀) && (S.verify pp ks.2 cand.1 cand.2.1 cand.2.2).isSome)
  else pure false

/-- Single-target Credential challenge-binding advantage. -/
noncomputable def chalBindAdv {w : ℕ} {T : ActTypes} [DecidableEq T.Chal] {σ : Type}
    (S : ActScheme w T) (A : ChalBindAdversary w T σ) : ℝ :=
  Pr[chalBindExperiment S A]

/-! ### VOLE-ACT discharge under fresh-statement (weak) simulation-extractability -/

/-- Flip the committed credit in `ComMsg w V` (`0 ↦ 1`, `≥ 1 ↦ 0`), producing a distinct message
whenever `1 < 2 ^ w`. -/
def chalFlipMsg {V : VoleActTypes} {w : ℕ} (hw : 1 < 2 ^ w) (m : ComMsg w V) : ComMsg w V :=
  (m.1, m.2.1, if m.2.2.val = 0 then ⟨1, hw⟩ else ⟨0, Nat.two_pow_pos w⟩)

/-- `chalFlipMsg hw m` is always distinct from `m`. -/
theorem chalFlipMsg_ne {V : VoleActTypes} {w : ℕ} (hw : 1 < 2 ^ w) (m : ComMsg w V) :
    m ≠ chalFlipMsg hw m := by
  intro h
  have hv := congrArg (fun x : ComMsg w V => x.2.2.val) h
  dsimp only [chalFlipMsg] at hv
  by_cases hz : m.2.2.val = 0 <;> simp [hz] at hv

/-- Statement reconstructed from a candidate `(ctx₁, chal₁, pres₁)`. -/
def chalCandStmt {V : VoleActTypes} (ck : V.CK) (pk : V.SPK) (ctx₁ : V.Ctx) (chal₁ : V.Chal)
    (pres₁ : VPres V) : SpendStmt V :=
  ⟨ck, pk, ctx₁, chal₁, pres₁.1, pres₁.2.1, pres₁.2.2.1⟩

/-- Transcript of a simulated single-target challenge-binding run after the ZK hop. -/
structure ChalBindTrace (w : ℕ) (V : VoleActTypes) where
  /-- Commitment key. -/
  ck : V.CK
  /-- Proof reference string. -/
  crs : V.CRS
  /-- Moderator public key. -/
  pk : V.SPK
  /-- Target credential context. -/
  ctx : V.Ctx
  /-- Target initial balance. -/
  c : Balance w
  /-- Honest spend challenge. -/
  chal₀ : V.Chal
  /-- Honest issued nullifier. -/
  nf₀ : V.Nf
  /-- Honest issued commitment opening. -/
  o₀ : V.Opn
  /-- Honest issued commitment. -/
  c₀ : V.Com
  /-- Honest issuance salt. -/
  salt₀ : V.Salt
  /-- Honest spend proof statement. -/
  stmt₀ : SpendStmt V
  /-- Candidate forged context. -/
  ctx₁ : V.Ctx
  /-- Candidate forged challenge. -/
  chal₁ : V.Chal
  /-- Candidate forged presentation. -/
  pres₁ : VPres V

/-- Public statement corresponding to the candidate output `(ctx₁, chal₁, pres₁)`. -/
def ChalBindTrace.stmt₁ {V : VoleActTypes} {w : ℕ} (tr : ChalBindTrace w V) : SpendStmt V :=
  chalCandStmt tr.ck tr.pk tr.ctx₁ tr.chal₁ tr.pres₁

/-- Honest issued commitment message `(nf₀, ctx, 0)`. -/
def ChalBindTrace.initMsg {V : VoleActTypes} {w : ℕ} (tr : ChalBindTrace w V) : ComMsg w V :=
  (tr.nf₀, tr.ctx, ⟨0, Nat.two_pow_pos w⟩)

/-- Honest issued 5-tuple tag `(c₀, salt₀, true, ctx, c)`. -/
def ChalBindTrace.initTag {V : VoleActTypes} {w : ℕ} (tr : ChalBindTrace w V) : TagMsg w V :=
  (tr.c₀, tr.salt₀, true, tr.ctx, tr.c)

/-- Winning condition on a `ChalBindTrace`: distinct challenge and accepted verification. -/
def ChalBindTrace.wins {V : VoleActTypes} [DecidableEq V.Chal] {w : ℕ} (P : VoleActPrims w V)
    (tr : ChalBindTrace w V) : Bool :=
  decide (tr.chal₁ ≠ tr.chal₀) &&
    decide (tr.pres₁.2.1 < 2 ^ w ∧ P.nizk.verify tr.crs tr.stmt₁ tr.pres₁.2.2.2 = true)

/-- Extracted witness for a winning candidate `(ctx₁, chal₁, pres₁)`. -/
def ChalBindTrace.extract {V : VoleActTypes} {ExtTrap : Type} [Inhabited V.Ctx] [DecidableEq V.Com]
    [DecidableEq V.Chal] {w : ℕ} (P : VoleActPrims w V)
    (E : Extractor V.CRS ExtTrap (SpendStmt V) (SpendWit V) V.Pi) (etd : ExtTrap)
    (tr : ChalBindTrace w V) : Option (TrueStatement (spendRel w .full P)) :=
  if tr.wins P then
    (E tr.crs etd tr.stmt₁ tr.pres₁.2.2.2).bind fun wt =>
      if h : spendRel w .full P wt tr.stmt₁ then some ⟨(tr.stmt₁, wt), h⟩ else none
  else none

/-- Event that extraction opens `tr.c₀` to `tr.initMsg` (independent of `tr.o₀`). -/
def ChalBindTrace.opensInit {V : VoleActTypes} {ExtTrap : Type} [Inhabited V.Ctx]
    [DecidableEq V.Com] [DecidableEq V.Chal] {w : ℕ} (P : VoleActPrims w V)
    (E : Extractor V.CRS ExtTrap (SpendStmt V) (SpendWit V) V.Pi) (etd : ExtTrap)
    (tr : ChalBindTrace w V) : Bool :=
  match tr.extract P E etd with
  | none => false
  | some p => decide (P.com.com tr.ck tr.initMsg p.val.2.opn = tr.c₀)

/-- Simulated trace sampler (`flip = false` commits to `m₀`, `flip = true` commits to
`chalFlipMsg hw m₀`). -/
noncomputable def chalBindSimTrace {V : VoleActTypes} {σ : Type} [Fintype V.Nf] [Inhabited V.Nf]
    [Fintype V.Salt] [Nonempty V.Salt] (w : ℕ) (hw : 1 < 2 ^ w) (P : VoleActPrims w V)
    (flip : Bool) (ck : V.CK) (crs : V.CRS) (td : V.Trap) (ks : V.SPK × V.SSK)
    (A : ChalBindAdversary w (voleActTypes V) σ) : ProbComp (Option (ChalBindTrace w V)) :=
  A.choose (ck, crs) ks.1 >>= fun ch =>
  let ctx := ch.1.1
  let c := ch.1.2.1
  let chal₀ := ch.1.2.2.1
  let s₀ := ch.1.2.2.2
  let st := ch.2
  if hs : s₀ ≤ c.val then
    ProbComp.uniform V.Nf >>= fun nf₀ =>
    P.com.openGen >>= fun o₀ =>
    let m₀ : ComMsg w V := (nf₀, ctx, ⟨0, Nat.two_pow_pos w⟩)
    let c₀ := P.com.com ck (if flip then chalFlipMsg hw m₀ else m₀) o₀
    ProbComp.uniform V.Salt >>= fun salt₀ =>
    P.sig.sign ks.2 (c₀, salt₀, true, ctx, c) >>= fun σ₀ =>
    ProbComp.uniform V.Nf >>= fun nf' =>
    P.com.openGen >>= fun o' =>
    let c' := P.com.com ck (nf', ctx, ⟨c.val - s₀, by omega⟩) o'
    let stmt₀ : SpendStmt V := ⟨ck, ks.1, ctx, chal₀, nf₀, s₀, c'⟩
    P.nizk.simProve crs td stmt₀ >>= fun π₀ =>
    A.forge st c₀ (salt₀, σ₀) (nf₀, s₀, c', π₀) >>= fun cand =>
    pure (some ⟨ck, crs, ks.1, ctx, c, chal₀, nf₀, o₀, c₀, salt₀, stmt₀,
      cand.1, cand.2.1, cand.2.2⟩)
  else pure none

section VoleActChalBind

variable {V : VoleActTypes} {σ ExtTrap : Type}
  [Inhabited V.Ctx] [DecidableEq V.Com] [Fintype V.Nf] [Inhabited V.Nf]
  [Fintype V.Salt] [Nonempty V.Salt] [Inhabited V.Opn] [Inhabited V.Sg]
  [DecidableEq V.CK] [DecidableEq V.SPK] [DecidableEq V.Ctx] [DecidableEq V.Nf]
  [DecidableEq V.Chal] [DecidableEq V.Salt]

/-- **Zero-knowledge reduction for `chalBindAdv_voleAct_le`.** Does not invoke `E`, `td`, or `etd`;
makes at most `1` proving query. -/
noncomputable def chalBindZkReduction (w : ℕ) (P : VoleActPrims w V)
    (A : ChalBindAdversary w (voleActTypes V) σ) :
    V.CRS → ProbOracleComp (fun _ : TrueStatement (spendRel w .full P) => V.Pi) Bool :=
  fun crs =>
    ProbOracleComp.sample P.com.keyGen >>= fun ck =>
    ProbOracleComp.sample P.sig.keyGen >>= fun ks =>
    ProbOracleComp.sample (A.choose (ck, crs) ks.1) >>= fun ch =>
    let ctx := ch.1.1
    let c := ch.1.2.1
    let chal₀ := ch.1.2.2.1
    let s₀ := ch.1.2.2.2
    let st := ch.2
    if s₀ ≤ c.val then
      ProbOracleComp.sample (ProbComp.uniform V.Nf) >>= fun nf₀ =>
      ProbOracleComp.sample P.com.openGen >>= fun o₀ =>
      let c₀ := P.com.com ck (nf₀, ctx, ⟨0, Nat.two_pow_pos w⟩) o₀
      ProbOracleComp.sample (ProbComp.uniform V.Salt) >>= fun salt₀ =>
      ProbOracleComp.sample (P.sig.sign ks.2 (c₀, salt₀, true, ctx, c)) >>= fun σ₀ =>
      if P.sig.verify ks.1 (c₀, salt₀, true, ctx, c) σ₀ = true then
        let cred : VCred V := ⟨nf₀, 0, o₀, c₀, salt₀, true, c.val, σ₀⟩
        if h : spendOk w .full P ck ks.1 ctx cred s₀ then
          ProbOracleComp.sample (ProbComp.uniform V.Nf) >>= fun nf' =>
          ProbOracleComp.sample P.com.openGen >>= fun o' =>
          let c' := P.com.com ck (nf', ctx, ⟨cred.t + cred.x - s₀, h.2.change_lt⟩) o'
          ProbOracleComp.query
            (spec := fun _ : TrueStatement (spendRel w .full P) => V.Pi)
            ⟨(spendStmt ck ks.1 ctx chal₀ cred s₀ c', spendWit cred s₀ nf' o'),
              spendRel_of_spendOk h chal₀ nf' o'⟩ >>= fun π₀ =>
          ProbOracleComp.sample (A.forge st c₀ (salt₀, σ₀) (nf₀, s₀, c', π₀)) >>= fun cand =>
          pure (decide (cand.2.1 ≠ chal₀) &&
            decide (cand.2.2.2.1 < 2 ^ w ∧
              P.nizk.verify crs (chalCandStmt ck ks.1 cand.1 cand.2.1 cand.2.2)
                cand.2.2.2.2.2 = true))
        else pure false
      else pure false
    else pure false

omit [Inhabited V.Opn] [Inhabited V.Sg] [DecidableEq V.CK] [DecidableEq V.SPK]
    [DecidableEq V.Ctx] [DecidableEq V.Nf] [DecidableEq V.Salt] in
/-- `chalBindZkReduction` makes at most `1` proving query. -/
theorem isQueryBounded_chalBindZkReduction (w : ℕ) (P : VoleActPrims w V)
    (A : ChalBindAdversary w (voleActTypes V) σ) (crs : V.CRS) :
    (chalBindZkReduction w P A crs).IsQueryBounded 1 := by
  unfold chalBindZkReduction
  refine ProbOracleComp.isCostBounded_sample_bind fun _ =>
    ProbOracleComp.isCostBounded_sample_bind fun _ =>
      ProbOracleComp.isCostBounded_sample_bind fun _ => ?_
  dsimp only
  split_ifs
  · refine ProbOracleComp.isCostBounded_sample_bind fun _ =>
      ProbOracleComp.isCostBounded_sample_bind fun _ =>
        ProbOracleComp.isCostBounded_sample_bind fun _ =>
          ProbOracleComp.isCostBounded_sample_bind fun _ => ?_
    split_ifs
    · refine ProbOracleComp.isCostBounded_sample_bind fun _ =>
        ProbOracleComp.isCostBounded_sample_bind fun _ =>
          ProbOracleComp.isCostBounded_query_bind (n := 0) fun _ =>
            ProbOracleComp.isCostBounded_sample_bind fun _ => .pure _ 0
    · exact .pure false 1
    · exact .pure false 1
  · exact .pure false 1

/-- **Weak simulation-extractability reduction for `chalBindAdv_voleAct_le`.** Does not invoke `E`,
`td`, or `etd`; makes at most `1` `simProve` query. -/
noncomputable def chalBindSeReduction (w : ℕ) (P : VoleActPrims w V)
    (A : ChalBindAdversary w (voleActTypes V) σ) :
    V.CRS → ProbOracleComp (fun _ : SpendStmt V => V.Pi) (Option (SpendStmt V × V.Pi)) :=
  fun crs =>
    ProbOracleComp.sample P.com.keyGen >>= fun ck =>
    ProbOracleComp.sample P.sig.keyGen >>= fun ks =>
    ProbOracleComp.sample (A.choose (ck, crs) ks.1) >>= fun ch =>
    let ctx := ch.1.1
    let c := ch.1.2.1
    let chal₀ := ch.1.2.2.1
    let s₀ := ch.1.2.2.2
    let st := ch.2
    if hs : s₀ ≤ c.val then
      ProbOracleComp.sample (ProbComp.uniform V.Nf) >>= fun nf₀ =>
      ProbOracleComp.sample P.com.openGen >>= fun o₀ =>
      let c₀ := P.com.com ck (nf₀, ctx, ⟨0, Nat.two_pow_pos w⟩) o₀
      ProbOracleComp.sample (ProbComp.uniform V.Salt) >>= fun salt₀ =>
      ProbOracleComp.sample (P.sig.sign ks.2 (c₀, salt₀, true, ctx, c)) >>= fun σ₀ =>
      ProbOracleComp.sample (ProbComp.uniform V.Nf) >>= fun nf' =>
      ProbOracleComp.sample P.com.openGen >>= fun o' =>
      let c' := P.com.com ck (nf', ctx, ⟨c.val - s₀, by omega⟩) o'
      let stmt₀ : SpendStmt V := ⟨ck, ks.1, ctx, chal₀, nf₀, s₀, c'⟩
      ProbOracleComp.query (spec := fun _ : SpendStmt V => V.Pi) stmt₀ >>= fun π₀ =>
      ProbOracleComp.sample (A.forge st c₀ (salt₀, σ₀) (nf₀, s₀, c', π₀)) >>= fun cand =>
      let stmt₁ := chalCandStmt ck ks.1 cand.1 cand.2.1 cand.2.2
      if decide (cand.2.1 ≠ chal₀) &&
          decide (cand.2.2.2.1 < 2 ^ w ∧
            P.nizk.verify crs stmt₁ cand.2.2.2.2.2 = true) then
        pure (some (stmt₁, cand.2.2.2.2.2))
      else pure none
    else pure none

omit [Inhabited V.Ctx] [DecidableEq V.Com] [Inhabited V.Opn] [Inhabited V.Sg] [DecidableEq V.CK]
    [DecidableEq V.SPK] [DecidableEq V.Ctx] [DecidableEq V.Nf] [DecidableEq V.Salt] in
/-- `chalBindSeReduction` makes at most `1` `simProve` query. -/
theorem isQueryBounded_chalBindSeReduction (w : ℕ) (P : VoleActPrims w V)
    (A : ChalBindAdversary w (voleActTypes V) σ) (crs : V.CRS) :
    (chalBindSeReduction w P A crs).IsQueryBounded 1 := by
  unfold chalBindSeReduction
  refine ProbOracleComp.isCostBounded_sample_bind fun _ =>
    ProbOracleComp.isCostBounded_sample_bind fun _ =>
      ProbOracleComp.isCostBounded_sample_bind fun _ => ?_
  dsimp only
  split_ifs
  · refine ProbOracleComp.isCostBounded_sample_bind fun _ =>
      ProbOracleComp.isCostBounded_sample_bind fun _ =>
        ProbOracleComp.isCostBounded_sample_bind fun _ =>
          ProbOracleComp.isCostBounded_sample_bind fun _ =>
            ProbOracleComp.isCostBounded_sample_bind fun _ =>
              ProbOracleComp.isCostBounded_sample_bind fun _ =>
                ProbOracleComp.isCostBounded_query_bind (n := 0) fun _ =>
                  ProbOracleComp.isCostBounded_sample_bind fun _ => ?_
    split_ifs <;> exact .pure _ 0
  · exact .pure none 1

/-- **EUF-CMA signature reduction for `chalBindAdv_voleAct_le`.** Invokes `seSetup`,
`P.nizk.simProve`, and `E` internally; makes at most `1` signing query. -/
noncomputable def chalBindSigReduction (w : ℕ) (P : VoleActPrims w V)
    (seSetup : ProbComp ((V.CRS × V.Trap) × ExtTrap))
    (E : Extractor V.CRS ExtTrap (SpendStmt V) (SpendWit V) V.Pi)
    (A : ChalBindAdversary w (voleActTypes V) σ) : Signature.Forger V.SPK (TagMsg w V) V.Sg :=
  fun pk =>
    ProbOracleComp.sample P.com.keyGen >>= fun ck =>
    ProbOracleComp.sample seSetup >>= fun s =>
    ProbOracleComp.sample (ProbComp.uniform V.Salt) >>= fun saltFb =>
    ProbOracleComp.sample (A.choose (ck, s.1.1) pk) >>= fun ch =>
    let ctx := ch.1.1
    let c := ch.1.2.1
    let chal₀ := ch.1.2.2.1
    let s₀ := ch.1.2.2.2
    let st := ch.2
    if hs : s₀ ≤ c.val then
      ProbOracleComp.sample (ProbComp.uniform V.Nf) >>= fun nf₀ =>
      ProbOracleComp.sample P.com.openGen >>= fun o₀ =>
      let c₀ := P.com.com ck (nf₀, ctx, ⟨0, Nat.two_pow_pos w⟩) o₀
      ProbOracleComp.sample (ProbComp.uniform V.Salt) >>= fun salt₀ =>
      ProbOracleComp.query (spec := fun _ : TagMsg w V => V.Sg) (c₀, salt₀, true, ctx, c) >>=
        fun σ₀ =>
      ProbOracleComp.sample (ProbComp.uniform V.Nf) >>= fun nf' =>
      ProbOracleComp.sample P.com.openGen >>= fun o' =>
      let c' := P.com.com ck (nf', ctx, ⟨c.val - s₀, by omega⟩) o'
      let stmt₀ : SpendStmt V := ⟨ck, pk, ctx, chal₀, nf₀, s₀, c'⟩
      ProbOracleComp.sample (P.nizk.simProve s.1.1 s.1.2 stmt₀) >>= fun π₀ =>
      ProbOracleComp.sample (A.forge st c₀ (salt₀, σ₀) (nf₀, s₀, c', π₀)) >>= fun cand =>
      let tr : ChalBindTrace w V :=
        ⟨ck, s.1.1, pk, ctx, c, chal₀, nf₀, o₀, c₀, salt₀, stmt₀, cand.1, cand.2.1, cand.2.2⟩
      pure <| match tr.extract P E s.2 with
        | none => dummyForgery P ck saltFb
        | some p => (inTag P p, p.val.2.sig)
    else pure (dummyForgery P ck saltFb)

omit [DecidableEq V.CK] [DecidableEq V.SPK] [DecidableEq V.Ctx] [DecidableEq V.Nf]
    [DecidableEq V.Salt] in
/-- `chalBindSigReduction` makes at most `1` signing query. -/
theorem isQueryBounded_chalBindSigReduction (w : ℕ) (P : VoleActPrims w V)
    (seSetup : ProbComp ((V.CRS × V.Trap) × ExtTrap))
    (E : Extractor V.CRS ExtTrap (SpendStmt V) (SpendWit V) V.Pi)
    (A : ChalBindAdversary w (voleActTypes V) σ) (pk : V.SPK) :
    (chalBindSigReduction w P seSetup E A pk).IsQueryBounded 1 := by
  unfold chalBindSigReduction
  refine ProbOracleComp.isCostBounded_sample_bind fun _ =>
    ProbOracleComp.isCostBounded_sample_bind fun _ =>
      ProbOracleComp.isCostBounded_sample_bind fun _ =>
        ProbOracleComp.isCostBounded_sample_bind fun _ => ?_
  dsimp only
  split_ifs
  · refine ProbOracleComp.isCostBounded_sample_bind fun _ =>
      ProbOracleComp.isCostBounded_sample_bind fun _ =>
        ProbOracleComp.isCostBounded_sample_bind fun _ =>
          ProbOracleComp.isCostBounded_query_bind (n := 0) fun _ =>
            ProbOracleComp.isCostBounded_sample_bind fun _ =>
              ProbOracleComp.isCostBounded_sample_bind fun _ =>
                ProbOracleComp.isCostBounded_sample_bind fun _ =>
                  ProbOracleComp.isCostBounded_sample_bind fun _ => .pure _ 0
  · exact .pure _ 1

/-- **Direct commitment-binding reduction for `chalBindAdv_voleAct_le`.** Invokes `seSetup`,
`P.nizk.simProve`, and `E` internally. -/
noncomputable def chalBindCollReduction (w : ℕ) (hw : 1 < 2 ^ w) (P : VoleActPrims w V)
    (seSetup : ProbComp ((V.CRS × V.Trap) × ExtTrap))
    (E : Extractor V.CRS ExtTrap (SpendStmt V) (SpendWit V) V.Pi)
    (A : ChalBindAdversary w (voleActTypes V) σ) :
    V.CK → ProbComp (Commitment.BindingCollision (ComMsg w V) V.Com V.Opn) :=
  fun ck =>
    seSetup >>= fun s => P.sig.keyGen >>= fun ks =>
    chalBindSimTrace w hw P false ck s.1.1 s.1.2 ks A >>= fun otr =>
    match otr with
    | none => pure (dummyCollision P ck)
    | some tr =>
      match tr.extract P E s.2 with
      | none => pure (dummyCollision P ck)
      | some p =>
        pure ⟨tr.c₀, (p.val.1.nf, p.val.1.ctx, ⟨p.val.2.t, p.property.t_lt⟩), p.val.2.opn,
          tr.initMsg, tr.o₀⟩

/-- **Single-query commitment-hiding reduction for `chalBindAdv_voleAct_le`.** Plants the single
challenge `(m₀, chalFlipMsg hw m₀)` for the honest issued commitment `c₀`; makes at most `1`
`hideGame` query. Invokes `seSetup`, `P.nizk.simProve`, and `E` internally. -/
noncomputable def chalBindHideReduction (w : ℕ) (hw : 1 < 2 ^ w) (P : VoleActPrims w V)
    (seSetup : ProbComp ((V.CRS × V.Trap) × ExtTrap))
    (E : Extractor V.CRS ExtTrap (SpendStmt V) (SpendWit V) V.Pi)
    (A : ChalBindAdversary w (voleActTypes V) σ) :
    V.CK → ProbOracleComp (fun _ : ComMsg w V × ComMsg w V => V.Com) Bool :=
  fun ck =>
    ProbOracleComp.sample seSetup >>= fun s =>
    ProbOracleComp.sample P.sig.keyGen >>= fun ks =>
    ProbOracleComp.sample (A.choose (ck, s.1.1) ks.1) >>= fun ch =>
    let ctx := ch.1.1
    let c := ch.1.2.1
    let chal₀ := ch.1.2.2.1
    let s₀ := ch.1.2.2.2
    let st := ch.2
    if hs : s₀ ≤ c.val then
      ProbOracleComp.sample (ProbComp.uniform V.Nf) >>= fun nf₀ =>
      let m₀ : ComMsg w V := (nf₀, ctx, ⟨0, Nat.two_pow_pos w⟩)
      ProbOracleComp.query (spec := fun _ : ComMsg w V × ComMsg w V => V.Com)
        (m₀, chalFlipMsg hw m₀) >>= fun c₀ =>
      ProbOracleComp.sample (ProbComp.uniform V.Salt) >>= fun salt₀ =>
      ProbOracleComp.sample (P.sig.sign ks.2 (c₀, salt₀, true, ctx, c)) >>= fun σ₀ =>
      ProbOracleComp.sample (ProbComp.uniform V.Nf) >>= fun nf' =>
      ProbOracleComp.sample P.com.openGen >>= fun o' =>
      let c' := P.com.com ck (nf', ctx, ⟨c.val - s₀, by omega⟩) o'
      let stmt₀ : SpendStmt V := ⟨ck, ks.1, ctx, chal₀, nf₀, s₀, c'⟩
      ProbOracleComp.sample (P.nizk.simProve s.1.1 s.1.2 stmt₀) >>= fun π₀ =>
      ProbOracleComp.sample (A.forge st c₀ (salt₀, σ₀) (nf₀, s₀, c', π₀)) >>= fun cand =>
      let tr : ChalBindTrace w V :=
        ⟨ck, s.1.1, ks.1, ctx, c, chal₀, nf₀, default, c₀, salt₀, stmt₀,
          cand.1, cand.2.1, cand.2.2⟩
      pure (tr.opensInit P E s.2)
    else pure false

omit [Inhabited V.Sg] [DecidableEq V.CK] [DecidableEq V.SPK] [DecidableEq V.Ctx]
    [DecidableEq V.Nf] [DecidableEq V.Salt] in
/-- `chalBindHideReduction` makes at most `1` `hideGame` query. -/
theorem isQueryBounded_chalBindHideReduction (w : ℕ) (hw : 1 < 2 ^ w) (P : VoleActPrims w V)
    (seSetup : ProbComp ((V.CRS × V.Trap) × ExtTrap))
    (E : Extractor V.CRS ExtTrap (SpendStmt V) (SpendWit V) V.Pi)
    (A : ChalBindAdversary w (voleActTypes V) σ) (ck : V.CK) :
    (chalBindHideReduction w hw P seSetup E A ck).IsQueryBounded 1 := by
  unfold chalBindHideReduction
  refine ProbOracleComp.isCostBounded_sample_bind fun _ =>
    ProbOracleComp.isCostBounded_sample_bind fun _ =>
      ProbOracleComp.isCostBounded_sample_bind fun _ => ?_
  dsimp only
  split_ifs
  · refine ProbOracleComp.isCostBounded_sample_bind fun _ =>
      ProbOracleComp.isCostBounded_query_bind (n := 0) fun _ =>
        ProbOracleComp.isCostBounded_sample_bind fun _ =>
          ProbOracleComp.isCostBounded_sample_bind fun _ =>
            ProbOracleComp.isCostBounded_sample_bind fun _ =>
              ProbOracleComp.isCostBounded_sample_bind fun _ =>
                ProbOracleComp.isCostBounded_sample_bind fun _ =>
                  ProbOracleComp.isCostBounded_sample_bind fun _ => .pure _ 0
  · exact .pure false 1

/-- **Planted-commitment binding reduction for `chalBindAdv_voleAct_le`.** Runs the flipped world
(committing to `chalFlipMsg hw m₀`) and pairs the extracted opening to `m₀` with the planted
opening to `chalFlipMsg hw m₀`. Invokes `seSetup`, `P.nizk.simProve`, and `E` internally. -/
noncomputable def chalBindOpenCollReduction (w : ℕ) (hw : 1 < 2 ^ w) (P : VoleActPrims w V)
    (seSetup : ProbComp ((V.CRS × V.Trap) × ExtTrap))
    (E : Extractor V.CRS ExtTrap (SpendStmt V) (SpendWit V) V.Pi)
    (A : ChalBindAdversary w (voleActTypes V) σ) :
    V.CK → ProbComp (Commitment.BindingCollision (ComMsg w V) V.Com V.Opn) :=
  fun ck =>
    seSetup >>= fun s => P.sig.keyGen >>= fun ks =>
    chalBindSimTrace w hw P true ck s.1.1 s.1.2 ks A >>= fun otr =>
    match otr with
    | none => pure (dummyCollision P ck)
    | some tr =>
      match tr.extract P E s.2 with
      | none => pure (dummyCollision P ck)
      | some p =>
        pure ⟨tr.c₀, tr.initMsg, p.val.2.opn, chalFlipMsg hw tr.initMsg, tr.o₀⟩

private theorem pr_le_adv_add_cb (e₀ e₁ : Experiment) :
    Pr[e₀] ≤ (Adv[e₀, e₁] : ℝ) + Pr[e₁] := by
  rw [Experiment.coe_advantage]
  linarith [le_abs_self (Pr[e₀] - Pr[e₁])]

omit [Inhabited V.Opn] [Inhabited V.Sg] [DecidableEq V.CK] [DecidableEq V.SPK]
    [DecidableEq V.Ctx] [DecidableEq V.Nf] [DecidableEq V.Salt] in
private theorem eval_chalBind_eq_zkReal (w : ℕ) (P : VoleActPrims w V)
    (A : ChalBindAdversary w (voleActTypes V) σ) :
    ProbComp.eval (chalBindExperiment (voleAct w .full P).toActScheme A) =
      ProbComp.eval ((zkRealGame P.nizk (spendRel w .full P)).run (chalBindZkReduction w P A)) := by
  rw [OracleGame.run_of_readOnly (zkRealGame P.nizk (spendRel w .full P))
    (fun crs q => P.nizk.prove crs q.val.1 q.val.2) (fun _ _ => bind_pure_comp _ _)]
  simp only [chalBindExperiment, voleAct, zkRealGame, chalBindZkReduction, bind_assoc, pure_bind,
    bind_pure, ProbOracleComp.run_bind, ProbOracleComp.run_sample,
    comMsg_full, tagMsg_full, ProbComp.eval_bind]
  rw [PMF.bind_comm]
  refine congrArg _ (funext fun crs => congrArg _ (funext fun ck =>
    congrArg _ (funext fun ks => congrArg _ (funext fun ch => ?_))))
  by_cases hs : ch.1.2.2.2 ≤ ch.1.2.1.val
  · simp only [hs, ↓reduceIte, ProbOracleComp.run_bind, ProbOracleComp.run_sample,
      ProbComp.eval_bind]
    refine congrArg _ (funext fun nf₀ => congrArg _ (funext fun o₀ =>
      congrArg _ (funext fun salt₀ => congrArg _ (funext fun σ₀ => ?_))))
    have h0 : (⟨0, Nat.two_pow_pos w⟩ : Balance w) = 0 := rfl
    by_cases hv : P.sig.verify ks.1
        (P.com.com ck (nf₀, ch.1.1, 0) o₀, salt₀, true, ch.1.1, ch.1.2.1) σ₀ = true
    · simp only [h0, hv, ↓reduceIte]
      by_cases hok : spendOk w .full P ck ks.1 ch.1.1
          ⟨nf₀, 0, o₀, P.com.com ck (nf₀, ch.1.1, 0) o₀,
            salt₀, true, ch.1.2.1.val, σ₀⟩ ch.1.2.2.2
      · simp only [hok, ↓reduceDIte, bind_assoc, pure_bind, ProbOracleComp.run_bind,
          ProbOracleComp.run_sample, ProbOracleComp.run_query, ProbOracleComp.run_pure,
          ProbComp.eval_bind]
        refine congrArg _ (funext fun nf' => congrArg _ (funext fun o' =>
          congrArg _ (funext fun π₀ => congrArg _ (funext fun cand => ?_))))
        dsimp only [chalCandStmt]
        by_cases hvb : cand.2.2.2.1 < 2 ^ w ∧
            P.nizk.verify crs
              ⟨ck, ks.1, cand.1, cand.2.1, cand.2.2.1, cand.2.2.2.1, cand.2.2.2.2.1⟩
              cand.2.2.2.2.2 = true <;>
          simp [hvb]
      · simp [hok, ProbOracleComp.run_pure]
    · simp [h0, hv, ProbOracleComp.run_pure]
  · simp [hs, ProbOracleComp.run_pure]

omit [Inhabited V.Opn] [Inhabited V.Sg] [DecidableEq V.CK] [DecidableEq V.SPK]
    [DecidableEq V.Ctx] [DecidableEq V.Nf] [DecidableEq V.Salt] in
private theorem eval_zkSim_eq_simTrace (w : ℕ) (hw : 1 < 2 ^ w) {P : VoleActPrims w V}
    (hsig : P.sig.Correct) (seSetup : ProbComp ((V.CRS × V.Trap) × ExtTrap))
    (hse : ProbComp.eval (Prod.fst <$> seSetup) = ProbComp.eval P.nizk.simSetup)
    (A : ChalBindAdversary w (voleActTypes V) σ) :
    ProbComp.eval ((zkSimGame P.nizk (spendRel w .full P)).run (chalBindZkReduction w P A)) =
      ProbComp.eval (P.com.keyGen >>= fun ck => seSetup >>= fun s => P.sig.keyGen >>= fun ks =>
        chalBindSimTrace w hw P false ck s.1.1 s.1.2 ks A >>= fun otr =>
          pure (match otr with | none => false | some tr => tr.wins P)) := by
  rw [OracleGame.run_of_readOnly (zkSimGame P.nizk (spendRel w .full P))
    (fun ct q => P.nizk.simProve ct.1 ct.2 q.val.1) (fun _ _ => bind_pure_comp _ _)]
  simp only [zkSimGame, chalBindZkReduction, chalBindSimTrace, bind_assoc, pure_bind, bind_pure,
    ProbOracleComp.run_bind, ProbOracleComp.run_sample,
    ProbComp.eval_bind, ← hse, ProbComp.eval_map, PMF.bind_map, Function.comp_def]
  rw [PMF.bind_comm]
  refine congrArg _ (funext fun ck => congrArg _ (funext fun s =>
    Probability.PMF.bind_congr_on_support _ _ _ fun ks hks =>
      congrArg _ (funext fun ch => ?_)))
  by_cases hs : ch.1.2.2.2 ≤ ch.1.2.1.val
  · simp only [hs, ↓reduceIte, ↓reduceDIte, Bool.false_eq_true, ProbOracleComp.run_bind,
      ProbOracleComp.run_sample, ProbComp.eval_bind, PMF.bind_bind]
    refine congrArg _ (funext fun nf₀ => congrArg _ (funext fun o₀ =>
      congrArg _ (funext fun salt₀ =>
        Probability.PMF.bind_congr_on_support _ _ _ fun σ₀ hσ₀ => ?_)))
    have hv : P.sig.verify ks.1
        (P.com.com ck (nf₀, ch.1.1, ⟨0, Nat.two_pow_pos w⟩) o₀, salt₀, true, ch.1.1, ch.1.2.1)
        σ₀ = true :=
      hsig ks hks _ σ₀ hσ₀
    have hok : spendOk w .full P ck ks.1 ch.1.1
        ⟨nf₀, 0, o₀, P.com.com ck (nf₀, ch.1.1, ⟨0, Nat.two_pow_pos w⟩) o₀,
          salt₀, true, ch.1.2.1.val, σ₀⟩ ch.1.2.2.2 := by
      refine ⟨⟨Nat.two_pow_pos w, rfl⟩,
        ⟨Nat.two_pow_pos w, ch.1.2.1.isLt, lt_of_le_of_lt hs ch.1.2.1.isLt, hv, fun _ => rfl,
          by dsimp only; omega, by dsimp only; omega⟩⟩
    simp only [hv, hok, ↓reduceIte, ↓reduceDIte, ProbOracleComp.run_bind, ProbOracleComp.run_sample,
      ProbOracleComp.run_query, ProbOracleComp.run_pure, ProbComp.eval_bind,
      PMF.pure_bind, ProbComp.eval_pure, spendStmt, Nat.zero_add]
    refine congrArg _ (funext fun nf' => congrArg _ (funext fun o' =>
      congrArg _ (funext fun π₀ => congrArg _ (funext fun cand => by
        simp only [ChalBindTrace.wins, ChalBindTrace.stmt₁]
        congr 1))))
  · simp [hs, ProbOracleComp.run_pure, ProbComp.eval_pure]

omit [Fintype V.Nf] [Fintype V.Salt] [Nonempty V.Salt] [Inhabited V.Opn] [Inhabited V.Sg] in
private theorem trace_decompose {w : ℕ} (hw : 1 < 2 ^ w) {P : VoleActPrims w V}
    (E : Extractor V.CRS ExtTrap (SpendStmt V) (SpendWit V) V.Pi) (etd : ExtTrap)
    (tr : ChalBindTrace w V) (hcom : tr.c₀ = P.com.com tr.ck tr.initMsg tr.o₀)
    (hstmt0 : tr.stmt₀.chal = tr.chal₀) (hwin : tr.wins P = true) :
    (decide (tr.stmt₁ ∉ [tr.stmt₀]) &&
      Escapes P.nizk E (spendRel w .full P) tr.crs etd tr.stmt₁ tr.pres₁.2.2.2) = true ∨
    (match tr.extract P E etd with
      | none => false
      | some p => P.sig.verify tr.pk (inTag P p) p.val.2.sig &&
          decide (inTag P p ∉ [tr.initTag])) = true ∨
    (match tr.extract P E etd with
      | none => false
      | some p => (P.com.toScheme (comMsg_nontrivial w hw V)).isBindingCollision tr.ck
          ⟨tr.c₀, (p.val.1.nf, p.val.1.ctx, ⟨p.val.2.t, p.property.t_lt⟩), p.val.2.opn,
            tr.initMsg, tr.o₀⟩) = true ∨
    tr.opensInit P E etd = true := by
  simp only [ChalBindTrace.wins, Bool.and_eq_true, decide_eq_true_eq] at hwin
  obtain ⟨hchal, hslt, hver⟩ := hwin
  have hne : tr.stmt₁ ≠ tr.stmt₀ := fun heq => hchal (by
    have := congrArg SpendStmt.chal heq
    simpa [ChalBindTrace.stmt₁, chalCandStmt, hstmt0] using this)
  cases hE : E tr.crs etd tr.stmt₁ tr.pres₁.2.2.2 with
  | none =>
    exact .inl (by simp [hne, Escapes, hver, hE])
  | some wt =>
    by_cases hrel : spendRel w .full P wt tr.stmt₁
    · let p : TrueStatement (spendRel w .full P) := ⟨(tr.stmt₁, wt), hrel⟩
      have hext : tr.extract P E etd = some p := by
        simp [ChalBindTrace.extract, ChalBindTrace.wins, hchal, hslt, hver, hE, hrel, p]
      by_cases htag : inTag P p = tr.initTag
      · let mExt : ComMsg w V := (tr.stmt₁.nf, tr.stmt₁.ctx, ⟨wt.t, hrel.t_lt⟩)
        have hopen : P.com.com tr.ck mExt wt.opn = tr.c₀ := by
          have := congrArg Prod.fst htag
          simpa [inTag, ChalBindTrace.initTag, mExt, p, ChalBindTrace.stmt₁, chalCandStmt,
            comMsg_full, tagMsg_full] using this
        by_cases hmeq : mExt = tr.initMsg
        · refine .inr (.inr (.inr ?_))
          simp only [ChalBindTrace.opensInit, hext, decide_eq_true_eq]
          exact hmeq ▸ hopen
        · refine .inr (.inr (.inl ?_))
          rw [hext]
          change (P.com.toScheme (comMsg_nontrivial w hw V)).isBindingCollision tr.ck
            ⟨tr.c₀, mExt, wt.opn, tr.initMsg, tr.o₀⟩ = true
          simp [Commitment.Scheme.isBindingCollision, HashCommitment.toScheme, hmeq, hopen, hcom]
      · refine .inr (.inl ?_)
        have hvs : P.sig.verify tr.pk (inTag P p) wt.sig = true := by
          have hs := hrel.sig_ok
          simpa [inTag, p, ChalBindTrace.stmt₁, chalCandStmt, comMsg_full, tagMsg_full] using hs
        simp [hext, p, hvs, htag]
    · exact .inl (by simp [hne, Escapes, hver, hE, hrel])

omit [Inhabited V.Opn] [Inhabited V.Sg] [DecidableEq V.Salt] in
private theorem eval_se_eq_simTrace (w : ℕ) (hw : 1 < 2 ^ w) (P : VoleActPrims w V)
    (seSetup : ProbComp ((V.CRS × V.Trap) × ExtTrap))
    (E : Extractor V.CRS ExtTrap (SpendStmt V) (SpendWit V) V.Pi)
    (A : ChalBindAdversary w (voleActTypes V) σ) :
    ProbComp.eval (weakSimExtractExperiment P.nizk seSetup E (spendRel w .full P)
        (chalBindSeReduction w P A)) =
      ProbComp.eval (P.com.keyGen >>= fun ck => seSetup >>= fun s => P.sig.keyGen >>= fun ks =>
        chalBindSimTrace w hw P false ck s.1.1 s.1.2 ks A >>= fun otr =>
          pure (match otr with
            | none => false
            | some tr => decide (tr.wins P = true) && decide (tr.stmt₁ ∉ [tr.stmt₀]) &&
                Escapes P.nizk E (spendRel w .full P) s.1.1 s.2 tr.stmt₁ tr.pres₁.2.2.2)) := by
  have hseInit : ∀ s : (V.CRS × V.Trap) × ExtTrap,
      (weakSimExtractGame P.nizk E (spendRel w .full P) s.1.1 s.1.2 s.2).init =
        pure (s.1.1, []) := fun _ => rfl
  have hseFin : ∀ (s : (V.CRS × V.Trap) × ExtTrap) (o : Option (SpendStmt V × V.Pi))
      (log : List (SpendStmt V)),
      (weakSimExtractGame P.nizk E (spendRel w .full P) s.1.1 s.1.2 s.2).finish o log =
        match o with
        | none => false
        | some xπ => decide (xπ.1 ∉ log) &&
            Escapes P.nizk E (spendRel w .full P) s.1.1 s.2 xπ.1 xπ.2 := fun _ o _ => by
    cases o <;> simp [weakSimExtractGame]
  have hseO : ∀ (s : (V.CRS × V.Trap) × ExtTrap) (x : SpendStmt V) (log : List (SpendStmt V)),
      ((weakSimExtractGame P.nizk E (spendRel w .full P) s.1.1 s.1.2 s.2).oracle x).run log =
        (P.nizk.simProve s.1.1 s.1.2 x >>= fun π => pure (π, x :: log)) := fun _ _ _ => rfl
  simp only [weakSimExtractExperiment, chalBindSeReduction, chalBindSimTrace,
    OracleGame.run, hseInit, hseFin, bind_assoc, pure_bind, ProbOracleComp.runState_bind,
    ProbOracleComp.runState_sample, StateT.run_bind, StateT.run_lift, ProbComp.eval_bind]
  rw [PMF.bind_comm]
  refine congrArg _ (funext fun ck => congrArg _ (funext fun s =>
    congrArg _ (funext fun ks => congrArg _ (funext fun ch => ?_))))
  by_cases hs : ch.1.2.2.2 ≤ ch.1.2.1.val
  · simp only [hs, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte, ProbOracleComp.runState_bind,
      ProbOracleComp.runState_sample, ProbOracleComp.runState_query,
      StateT.run_bind, StateT.run_lift, hseO, bind_assoc, pure_bind, ProbComp.eval_bind,
      PMF.bind_bind, PMF.pure_bind, ProbComp.eval_pure]
    refine congrArg _ (funext fun nf₀ => congrArg _ (funext fun o₀ =>
      congrArg _ (funext fun salt₀ => congrArg _ (funext fun σ₀ =>
        congrArg _ (funext fun nf' => congrArg _ (funext fun o' =>
          congrArg _ (funext fun π₀ => congrArg _ (funext fun cand => ?_))))))))
    dsimp only [ChalBindTrace.wins, ChalBindTrace.stmt₁]
    by_cases hw' : cand.2.1 ≠ ch.1.2.2.1 ∧ cand.2.2.2.1 < 2 ^ w ∧
        P.nizk.verify s.1.1 (chalCandStmt ck ks.1 cand.1 cand.2.1 cand.2.2)
          cand.2.2.2.2.2 = true
    · obtain ⟨h1, h2, h3⟩ := hw'
      simp [h1, h2, h3, ProbOracleComp.runState_pure, StateT.run_pure, ProbComp.eval_pure]
    · by_cases h1 : cand.2.1 = ch.1.2.2.1
      · simp [h1, ProbOracleComp.runState_pure, StateT.run_pure, ProbComp.eval_pure]
      · have h2 : ¬ (cand.2.2.2.1 < 2 ^ w ∧
            P.nizk.verify s.1.1 (chalCandStmt ck ks.1 cand.1 cand.2.1 cand.2.2)
              cand.2.2.2.2.2 = true) := fun h => hw' ⟨h1, h.1, h.2⟩
        simp [h1, h2, ProbOracleComp.runState_pure, StateT.run_pure, ProbComp.eval_pure]
  · simp [hs, ProbOracleComp.runState_pure, StateT.run_pure, ProbComp.eval_pure]

omit [DecidableEq V.CK] [DecidableEq V.SPK] [DecidableEq V.Nf] in
private theorem eval_sig_le_of_simTrace (w : ℕ) (hw : 1 < 2 ^ w) (P : VoleActPrims w V)
    (seSetup : ProbComp ((V.CRS × V.Trap) × ExtTrap))
    (E : Extractor V.CRS ExtTrap (SpendStmt V) (SpendWit V) V.Pi)
    (A : ChalBindAdversary w (voleActTypes V) σ) :
    ProbComp.eval (P.com.keyGen >>= fun ck => seSetup >>= fun s => P.sig.keyGen >>= fun ks =>
        chalBindSimTrace w hw P false ck s.1.1 s.1.2 ks A >>= fun otr =>
          pure (match otr with
            | none => false
            | some tr =>
              match tr.extract P E s.2 with
              | none => false
              | some p => P.sig.verify ks.1 (inTag P p) p.val.2.sig &&
                  decide (inTag P p ∉ [tr.initTag]))) true ≤
      ProbComp.eval ((sigGame P.sig).run (chalBindSigReduction w P seSetup E A)) true := by
  have hble : ∀ {α : Type} (p : PMF α) (f g : α → PMF Bool),
      (∀ a, f a true ≤ g a true) → (p.bind f) true ≤ (p.bind g) true := fun p f g h => by
    simp only [PMF.bind_apply]
    exact tsum_le_tsum fun a => mul_le_mul_of_nonneg_left (h a) zero_le
  have hdrop : ProbComp.eval (P.com.keyGen >>= fun ck => seSetup >>= fun s =>
        P.sig.keyGen >>= fun ks =>
        chalBindSimTrace w hw P false ck s.1.1 s.1.2 ks A >>= fun otr =>
          pure (match otr with
            | none => false
            | some tr =>
              match tr.extract P E s.2 with
              | none => false
              | some p => P.sig.verify ks.1 (inTag P p) p.val.2.sig &&
                  decide (inTag P p ∉ [tr.initTag]))) =
      ProbComp.eval (P.sig.keyGen >>= fun ks => P.com.keyGen >>= fun ck => seSetup >>= fun s =>
        ProbComp.uniform V.Salt >>= fun _ =>
        chalBindSimTrace w hw P false ck s.1.1 s.1.2 ks A >>= fun otr =>
          pure (match otr with
            | none => false
            | some tr =>
              match tr.extract P E s.2 with
              | none => false
              | some p => P.sig.verify ks.1 (inTag P p) p.val.2.sig &&
                  decide (inTag P p ∉ [tr.initTag]))) := by
    simp only [ProbComp.eval_bind, PMF.bind_const]
    trans ((ProbComp.eval P.com.keyGen).bind fun ck => (ProbComp.eval P.sig.keyGen).bind fun ks =>
      (ProbComp.eval seSetup).bind fun s =>
        (ProbComp.eval (chalBindSimTrace w hw P false ck s.1.1 s.1.2 ks A)).bind fun otr =>
          ProbComp.eval (pure (match otr with
            | none => false
            | some tr =>
              match tr.extract P E s.2 with
              | none => false
              | some p => P.sig.verify ks.1 (inTag P p) p.val.2.sig &&
                  decide (inTag P p ∉ [tr.initTag]))))
    · refine congrArg _ (funext fun ck =>
        PMF.bind_comm (ProbComp.eval seSetup) (ProbComp.eval P.sig.keyGen) _)
    · exact PMF.bind_comm (ProbComp.eval P.com.keyGen) (ProbComp.eval P.sig.keyGen) _
  have hsigInit : (sigGame P.sig).init =
      (P.sig.keyGen >>= fun ks => pure (ks.1, (ks, []))) := rfl
  have hsigFin : ∀ (fg : TagMsg w V × V.Sg) (st : (V.SPK × V.SSK) × List (TagMsg w V)),
      (sigGame P.sig).finish fg st =
        (P.sig.verify st.1.1 fg.1 fg.2 && decide (fg.1 ∉ st.2)) := fun _ _ => rfl
  have hsigO : ∀ (τ : TagMsg w V) (st : (V.SPK × V.SSK) × List (TagMsg w V)),
      ((sigGame P.sig).oracle τ).run st =
        (P.sig.sign st.1.2 τ >>= fun σ => pure (σ, (st.1, τ :: st.2))) := fun _ _ => rfl
  rw [congrArg (fun p : PMF Bool => p true) hdrop]
  simp only [OracleGame.run, hsigInit, hsigFin, chalBindSigReduction, chalBindSimTrace,
    bind_assoc, pure_bind, ProbOracleComp.runState_bind, ProbOracleComp.runState_sample,
    StateT.run_bind, StateT.run_lift, ProbComp.eval_bind]
  refine hble _ _ _ fun ks => hble _ _ _ fun ck => hble _ _ _ fun s =>
    hble _ _ _ fun saltFb => hble _ _ _ fun ch => ?_
  by_cases hs : ch.1.2.2.2 ≤ ch.1.2.1.val
  · simp only [hs, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte, ProbOracleComp.runState_bind,
      ProbOracleComp.runState_sample, ProbOracleComp.runState_query, ProbOracleComp.runState_pure,
      StateT.run_bind, StateT.run_lift, StateT.run_pure, hsigO, bind_assoc, pure_bind,
      ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
    refine hble _ _ _ fun nf₀ => hble _ _ _ fun o₀ => hble _ _ _ fun salt₀ =>
      hble _ _ _ fun σ₀ => hble _ _ _ fun nf' => hble _ _ _ fun o' =>
        hble _ _ _ fun π₀ => hble _ _ _ fun cand => ?_
    cases (ChalBindTrace.mk ck s.1.1 ks.1 ch.1.1 ch.1.2.1 ch.1.2.2.1 nf₀ o₀
        (P.com.com ck (nf₀, ch.1.1, ⟨0, Nat.two_pow_pos w⟩) o₀) salt₀
        ⟨ck, ks.1, ch.1.1, ch.1.2.2.1, nf₀, ch.1.2.2.2,
          P.com.com ck (nf', ch.1.1, ⟨ch.1.2.1.val - ch.1.2.2.2, by omega⟩) o'⟩
        cand.1 cand.2.1 cand.2.2).extract P E s.2 with
    | none => simp [PMF.pure_apply]
    | some p => exact le_rfl
  · simp [hs, ProbOracleComp.runState_pure, StateT.run_pure, ProbComp.eval_pure]

omit [Inhabited V.Sg] [DecidableEq V.CK] [DecidableEq V.SPK] [DecidableEq V.Ctx]
    [DecidableEq V.Nf] [DecidableEq V.Salt] in
private theorem eval_hideGame_chalBind (w : ℕ) (hw : 1 < 2 ^ w) (P : VoleActPrims w V)
    (seSetup : ProbComp ((V.CRS × V.Trap) × ExtTrap))
    (E : Extractor V.CRS ExtTrap (SpendStmt V) (SpendWit V) V.Pi) (b : Bool)
    (A : ChalBindAdversary w (voleActTypes V) σ) :
    ProbComp.eval ((hideGame P.com b).run (chalBindHideReduction w hw P seSetup E A)) =
      ProbComp.eval (P.com.keyGen >>= fun ck => seSetup >>= fun s => P.sig.keyGen >>= fun ks =>
        chalBindSimTrace w hw P b ck s.1.1 s.1.2 ks A >>= fun otr =>
          pure (match otr with | none => false | some tr => tr.opensInit P E s.2)) := by
  rw [OracleGame.run_of_readOnly (hideGame P.com b)
    (fun ck mm => P.com.openGen >>= fun o => pure (P.com.com ck (if b then mm.2 else mm.1) o))
    (fun _ _ => by simp only [hideGame, StateT.run, map_bind, map_pure])]
  simp only [hideGame, chalBindHideReduction, chalBindSimTrace, bind_assoc, pure_bind, bind_pure,
    ProbOracleComp.run_bind, ProbOracleComp.run_sample, ProbComp.eval_bind]
  refine congrArg _ (funext fun ck => congrArg _ (funext fun s =>
    congrArg _ (funext fun ks => congrArg _ (funext fun ch => ?_))))
  by_cases hs : ch.1.2.2.2 ≤ ch.1.2.1.val
  · simp only [hs, ↓reduceDIte, ProbOracleComp.run_bind, ProbOracleComp.run_sample,
      ProbOracleComp.run_query, ProbOracleComp.run_pure, bind_assoc, pure_bind, ProbComp.eval_bind,
      PMF.bind_bind, PMF.pure_bind, ProbComp.eval_pure]
    refine congrArg _ (funext fun nf₀ => congrArg _ (funext fun o₀ =>
      congrArg _ (funext fun salt₀ => congrArg _ (funext fun σ₀ =>
        congrArg _ (funext fun nf' => congrArg _ (funext fun o' =>
          congrArg _ (funext fun π₀ => congrArg _ (funext fun cand => rfl))))))))
  · simp [hs, ProbOracleComp.run_pure, ProbComp.eval_pure]

omit [Inhabited V.Sg] [DecidableEq V.CK] [DecidableEq V.SPK] [DecidableEq V.Salt] in
private theorem pr_chalBindSimTrace_coll_le (w : ℕ) (hw : 1 < 2 ^ w) (P : VoleActPrims w V)
    (seSetup : ProbComp ((V.CRS × V.Trap) × ExtTrap))
    (E : Extractor V.CRS ExtTrap (SpendStmt V) (SpendWit V) V.Pi)
    (A : ChalBindAdversary w (voleActTypes V) σ) :
    let hM := comMsg_nontrivial w hw V
    Pr[P.com.keyGen >>= fun ck => seSetup >>= fun s => P.sig.keyGen >>= fun ks =>
        chalBindSimTrace w hw P false ck s.1.1 s.1.2 ks A >>= fun otr =>
          pure (match otr with
            | none => false
            | some tr =>
              match tr.extract P E s.2 with
              | none => false
              | some p => (P.com.toScheme hM).isBindingCollision tr.ck
                  ⟨tr.c₀, (p.val.1.nf, p.val.1.ctx, ⟨p.val.2.t, p.property.t_lt⟩), p.val.2.opn,
                    tr.initMsg, tr.o₀⟩)] ≤
      bindAdv P.com hM (chalBindCollReduction w hw P seSetup E A) := by
  dsimp only
  unfold bindAdv
  refine pr_le_of_eval_le ?_
  simp only [Commitment.Scheme.bindingExperiment, HashCommitment.toScheme,
    chalBindCollReduction, bind_assoc, ProbComp.eval_bind, PMF.bind_apply]
  refine tsum_le_tsum fun ck => mul_le_mul_of_nonneg_left
    (tsum_le_tsum fun s => mul_le_mul_of_nonneg_left
      (tsum_le_tsum fun ks => mul_le_mul_of_nonneg_left
        (tsum_le_tsum fun otr => ?_) zero_le) zero_le) zero_le
  by_cases hotr : otr ∈ (ProbComp.eval
      (chalBindSimTrace w hw P false ck s.1.1 s.1.2 ks A)).support
  · refine mul_le_mul_of_nonneg_left ?_ zero_le
    cases otr with
    | none => simp [ProbComp.eval_pure]
    | some tr =>
      have hck : tr.ck = ck := by
        simp only [chalBindSimTrace] at hotr
        supp_cases hotr with ⟨_, -, hotr⟩
        split at hotr
        · supp_cases hotr with ⟨_, _, -, _, _, -, _, _, -, _, -, _, -, hEq⟩
          cases hEq; rfl
        · supp_cases hotr
      dsimp only
      cases tr.extract P E s.2 with
      | none => simp [ProbComp.eval_pure]
      | some p =>
        rw [hck]
        let c0 : Commitment.BindingCollision (ComMsg w V) V.Com V.Opn :=
          ⟨tr.c₀, (p.val.1.nf, p.val.1.ctx, ⟨p.val.2.t, p.property.t_lt⟩), p.val.2.opn,
            tr.initMsg, tr.o₀⟩
        rw [tsum_eq_single c0 (fun a ha => by
          have hne : a ≠ ⟨tr.c₀, (p.val.1.nf, p.val.1.ctx, ⟨p.val.2.t, p.property.t_lt⟩),
              p.val.2.opn, tr.initMsg, tr.o₀⟩ := ha
          simp [ProbComp.eval_pure, PMF.pure_apply, hne])]
        simp [ProbComp.eval_pure, c0]
  · rw [(PMF.apply_eq_zero_iff _ otr).mpr hotr, zero_mul, zero_mul]

omit [Inhabited V.Sg] [DecidableEq V.CK] [DecidableEq V.SPK] [DecidableEq V.Salt] in
private theorem pr_chalBindSimTrace_open_le (w : ℕ) (hw : 1 < 2 ^ w) (P : VoleActPrims w V)
    (seSetup : ProbComp ((V.CRS × V.Trap) × ExtTrap))
    (E : Extractor V.CRS ExtTrap (SpendStmt V) (SpendWit V) V.Pi)
    (A : ChalBindAdversary w (voleActTypes V) σ) :
    let hM := comMsg_nontrivial w hw V
    Pr[P.com.keyGen >>= fun ck => seSetup >>= fun s => P.sig.keyGen >>= fun ks =>
        chalBindSimTrace w hw P false ck s.1.1 s.1.2 ks A >>= fun otr =>
          pure (match otr with | none => false | some tr => tr.opensInit P E s.2)] ≤
      (hideAdv P.com (chalBindHideReduction w hw P seSetup E A) : ℝ) +
        bindAdv P.com hM (chalBindOpenCollReduction w hw P seSetup E A) := by
  dsimp only
  let hM := comMsg_nontrivial w hw V
  let traceOpen (flip : Bool) : Experiment :=
    P.com.keyGen >>= fun ck => seSetup >>= fun s => P.sig.keyGen >>= fun ks =>
      chalBindSimTrace w hw P flip ck s.1.1 s.1.2 ks A >>= fun otr =>
        pure (match otr with | none => false | some tr => tr.opensInit P E s.2)
  have hadv := pr_le_adv_add_cb
    ((hideGame P.com false).run (chalBindHideReduction w hw P seSetup E A))
    ((hideGame P.com true).run (chalBindHideReduction w hw P seSetup E A))
  have hf := eval_hideGame_chalBind w hw P seSetup E false A
  have ht := eval_hideGame_chalBind w hw P seSetup E true A
  have hflip : Pr[traceOpen true] ≤
      bindAdv P.com hM (chalBindOpenCollReduction w hw P seSetup E A) := by
    unfold bindAdv
    refine pr_le_of_eval_le ?_
    simp only [traceOpen, Commitment.Scheme.bindingExperiment, HashCommitment.toScheme,
      chalBindOpenCollReduction, bind_assoc, ProbComp.eval_bind, PMF.bind_apply]
    refine tsum_le_tsum fun ck => mul_le_mul_of_nonneg_left
      (tsum_le_tsum fun s => mul_le_mul_of_nonneg_left
        (tsum_le_tsum fun ks => mul_le_mul_of_nonneg_left
          (tsum_le_tsum fun otr => ?_) zero_le) zero_le) zero_le
    by_cases hotr : otr ∈ (ProbComp.eval
        (chalBindSimTrace w hw P true ck s.1.1 s.1.2 ks A)).support
    · refine mul_le_mul_of_nonneg_left ?_ zero_le
      cases otr with
      | none => simp [ProbComp.eval_pure]
      | some tr =>
        have ⟨hck, hfl⟩ : tr.ck = ck ∧
            tr.c₀ = P.com.com ck (chalFlipMsg hw tr.initMsg) tr.o₀ := by
          simp only [chalBindSimTrace] at hotr
          supp_cases hotr with ⟨_, -, hotr⟩
          split at hotr
          · supp_cases hotr with ⟨_, _, -, _, _, -, _, _, -, _, -, _, -, hEq⟩
            cases hEq; exact ⟨rfl, rfl⟩
          · supp_cases hotr
        dsimp only [ChalBindTrace.opensInit]
        cases hext : tr.extract P E s.2 with
        | none => simp [ProbComp.eval_pure]
        | some p =>
          by_cases hop : P.com.com tr.ck tr.initMsg p.val.2.opn = tr.c₀
          · rw [hck] at hop ⊢
            let c0 : Commitment.BindingCollision (ComMsg w V) V.Com V.Opn :=
              ⟨tr.c₀, tr.initMsg, p.val.2.opn, chalFlipMsg hw tr.initMsg, tr.o₀⟩
            rw [tsum_eq_single c0 (fun a ha => by
              have hne : a ≠ ⟨tr.c₀, tr.initMsg, p.val.2.opn,
                  chalFlipMsg hw tr.initMsg, tr.o₀⟩ := ha
              simp [ProbComp.eval_pure, PMF.pure_apply, hne])]
            simp [ProbComp.eval_pure, Commitment.Scheme.isBindingCollision, c0,
              chalFlipMsg_ne hw tr.initMsg, hop, hfl]
          · simp [ProbComp.eval_pure, hop]
    · rw [(PMF.apply_eq_zero_iff _ otr).mpr hotr, zero_mul, zero_mul]
  have hpf : Pr[traceOpen false] =
      Pr[(hideGame P.com false).run (chalBindHideReduction w hw P seSetup E A)] := by
    change ((ProbComp.eval _ true).toNNReal : ℝ) = ((ProbComp.eval _ true).toNNReal : ℝ)
    rw [hf]
  have hpt : Pr[(hideGame P.com true).run (chalBindHideReduction w hw P seSetup E A)] =
      Pr[traceOpen true] := by
    change ((ProbComp.eval _ true).toNNReal : ℝ) = ((ProbComp.eval _ true).toNNReal : ℝ)
    rw [ht]
  unfold hideAdv
  linarith

/-- **S3-style Credential challenge binding for VOLE-ACT (weak SE, `1`-query reductions).**
Although `spendRel` leaves `SpendStmt.chal` unconstrained (`spendRel_indep_chal`), fresh-statement
(weak) simulation-extractability `weakSimExtractAdv` on `SpendStmt V` (which carries `chal`)
enforces challenge binding with zero `q`-factor loss: `1`-query `zkAdv`, `1`-query
`weakSimExtractAdv`, `1`-query `sigUfAdv`, `bindAdv`, `1`-query `hideAdv`, and `bindAdv`. -/
theorem chalBindAdv_voleAct_le (w : ℕ) (hw : 1 < 2 ^ w) (P : VoleActPrims w V)
    (hsig : P.sig.Correct) (seSetup : ProbComp ((V.CRS × V.Trap) × ExtTrap))
    (hse : ProbComp.eval (Prod.fst <$> seSetup) = ProbComp.eval P.nizk.simSetup)
    (E : Extractor V.CRS ExtTrap (SpendStmt V) (SpendWit V) V.Pi)
    (A : ChalBindAdversary w (voleActTypes V) σ) :
    let hM := comMsg_nontrivial w hw V
    chalBindAdv (voleAct w .full P).toActScheme A ≤
      (zkAdv P.nizk (spendRel w .full P) (chalBindZkReduction w P A) : ℝ) +
        weakSimExtractAdv P.nizk seSetup E (spendRel w .full P) (chalBindSeReduction w P A) +
        sigUfAdv P.sig (chalBindSigReduction w P seSetup E A) +
        bindAdv P.com hM (chalBindCollReduction w hw P seSetup E A) +
        ((hideAdv P.com (chalBindHideReduction w hw P seSetup E A) : ℝ) +
          bindAdv P.com hM (chalBindOpenCollReduction w hw P seSetup E A)) := by
  dsimp only
  let hM := comMsg_nontrivial w hw V
  have hzk : chalBindAdv (voleAct w .full P).toActScheme A ≤
      (zkAdv P.nizk (spendRel w .full P) (chalBindZkReduction w P A) : ℝ) +
        Pr[(zkSimGame P.nizk (spendRel w .full P)).run (chalBindZkReduction w P A)] := by
    unfold chalBindAdv zkAdv
    rw [eval_chalBind_eq_zkReal w P A]
    exact pr_le_adv_add_cb _ _
  let traceExp (flip : Bool)
      (f : (V.CRS × V.Trap) × ExtTrap → ChalBindTrace w V → Bool) : Experiment :=
    P.com.keyGen >>= fun ck => seSetup >>= fun s => P.sig.keyGen >>= fun ks =>
      chalBindSimTrace w hw P flip ck s.1.1 s.1.2 ks A >>= fun otr =>
        pure (match otr with | none => false | some tr => f s tr)
  have hsim : Pr[(zkSimGame P.nizk (spendRel w .full P)).run (chalBindZkReduction w P A)] =
      Pr[traceExp false fun _ tr => tr.wins P] := by
    change ((ProbComp.eval _ true).toNNReal : ℝ) = ((ProbComp.eval _ true).toNNReal : ℝ)
    rw [eval_zkSim_eq_simTrace w hw hsig seSetup hse A]
  let f₀ : (V.CRS × V.Trap) × ExtTrap → ChalBindTrace w V → Bool := fun s tr =>
    decide (tr.wins P = true) && decide (tr.stmt₁ ∉ [tr.stmt₀]) &&
      Escapes P.nizk E (spendRel w .full P) s.1.1 s.2 tr.stmt₁ tr.pres₁.2.2.2
  let f₁ : (V.CRS × V.Trap) × ExtTrap → ChalBindTrace w V → Bool := fun s tr =>
    match tr.extract P E s.2 with
    | none => false
    | some p => P.sig.verify tr.pk (inTag P p) p.val.2.sig && decide (inTag P p ∉ [tr.initTag])
  let f₂ : (V.CRS × V.Trap) × ExtTrap → ChalBindTrace w V → Bool := fun s tr =>
    match tr.extract P E s.2 with
    | none => false
    | some p => (P.com.toScheme hM).isBindingCollision tr.ck
        ⟨tr.c₀, (p.val.1.nf, p.val.1.ctx, ⟨p.val.2.t, p.property.t_lt⟩), p.val.2.opn,
          tr.initMsg, tr.o₀⟩
  let f₃ : (V.CRS × V.Trap) × ExtTrap → ChalBindTrace w V → Bool := fun s tr =>
    tr.opensInit P E s.2
  have hsplit : Pr[traceExp false fun _ tr => tr.wins P] ≤
      Pr[traceExp false f₀] + Pr[traceExp false f₁] +
        Pr[traceExp false f₂] + Pr[traceExp false f₃] := by
    let Y : Fin 4 → V.CK → Experiment := fun i ck =>
      seSetup >>= fun s => P.sig.keyGen >>= fun ks =>
        chalBindSimTrace w hw P false ck s.1.1 s.1.2 ks A >>= fun otr =>
          pure (match otr with
            | none => false
            | some tr => match i with | 0 => f₀ s tr | 1 => f₁ s tr | 2 => f₂ s tr | 3 => f₃ s tr)
    have hmass : ProbComp.eval (traceExp false fun _ tr => tr.wins P) true ≤
        ∑ i : Fin 4, ProbComp.eval (P.com.keyGen >>= Y i) true := by
      have hta : ∀ {α : Type} (f g : α → ENNReal), (∑' x, f x) + (∑' x, g x) = ∑' x, (f x + g x) :=
        fun f g => (Summable.tsum_add CompleteLattice.summable CompleteLattice.summable).symm
      simp only [Fin.sum_univ_four, traceExp, Y, ProbComp.eval_bind, PMF.bind_apply, hta, ← mul_add]
      refine tsum_le_tsum fun ck => mul_le_mul_of_nonneg_left
        (tsum_le_tsum fun s => mul_le_mul_of_nonneg_left
          (tsum_le_tsum fun ks => mul_le_mul_of_nonneg_left
            (tsum_le_tsum fun otr => ?_) zero_le) zero_le) zero_le
      by_cases hotr : otr ∈ (ProbComp.eval
          (chalBindSimTrace w hw P false ck s.1.1 s.1.2 ks A)).support
      · refine mul_le_mul_of_nonneg_left ?_ zero_le
        cases otr with
        | none => simp [ProbComp.eval_pure]
        | some tr =>
          have ⟨hcom, hst0, hcrs⟩ : tr.c₀ = P.com.com tr.ck tr.initMsg tr.o₀ ∧
              tr.stmt₀.chal = tr.chal₀ ∧ tr.crs = s.1.1 := by
            simp only [chalBindSimTrace] at hotr
            supp_cases hotr with ⟨ch, -, hotr⟩
            split at hotr
            · supp_cases hotr with ⟨nf₀, o₀, -, salt₀, σ₀, -, nf', o', -, π₀, -, cand, -, hEq⟩
              cases hEq
              exact ⟨rfl, rfl, rfl⟩
            · supp_cases hotr
          dsimp only
          cases hwin : tr.wins P with
          | false => simp [ProbComp.eval_pure]
          | true =>
            rcases trace_decompose hw E s.2 tr hcom hst0 hwin with h0 | h1 | h2 | h3
            · have hf0 : f₀ s tr = true := by simpa only [f₀, hwin, ← hcrs, decide_true,
                Bool.true_and] using h0
              simp only [ProbComp.eval_pure, PMF.pure_apply, hf0, ↓reduceIte]
              exact le_add_right (le_add_right (le_add_right le_rfl))
            · have hf1 : f₁ s tr = true := by simpa only [f₁] using h1
              simp only [ProbComp.eval_pure, PMF.pure_apply, hf1, ↓reduceIte]
              exact le_add_right (le_add_right (le_add_left le_rfl))
            · have hf2 : f₂ s tr = true := by simp [f₂, h2]
              simp only [ProbComp.eval_pure, PMF.pure_apply, hf2, ↓reduceIte]
              exact le_add_right (le_add_left le_rfl)
            · have hf3 : f₃ s tr = true := by simp [f₃, h3]
              simp only [ProbComp.eval_pure, PMF.pure_apply, hf3, ↓reduceIte]
              exact le_add_left le_rfl
      · rw [(PMF.apply_eq_zero_iff _ otr).mpr hotr, zero_mul, zero_mul]
    have hpr := pr_le_sum_of_eval_le (Finset.univ : Finset (Fin 4)) hmass
    simpa only [Fin.sum_univ_four, Y, traceExp] using hpr
  have hY₀ : Pr[traceExp false f₀] =
      weakSimExtractAdv P.nizk seSetup E (spendRel w .full P) (chalBindSeReduction w P A) := by
    unfold weakSimExtractAdv
    change ((ProbComp.eval _ true).toNNReal : ℝ) = ((ProbComp.eval _ true).toNNReal : ℝ)
    rw [eval_se_eq_simTrace w hw P seSetup E A]
  have hY₁ : Pr[traceExp false f₁] ≤ sigUfAdv P.sig (chalBindSigReduction w P seSetup E A) := by
    unfold sigUfAdv
    refine pr_le_of_eval_le ?_
    have hle := eval_sig_le_of_simTrace w hw P seSetup E A
    have heq : ProbComp.eval (traceExp false f₁) =
        ProbComp.eval (P.com.keyGen >>= fun ck => seSetup >>= fun s => P.sig.keyGen >>= fun ks =>
          chalBindSimTrace w hw P false ck s.1.1 s.1.2 ks A >>= fun otr =>
            pure (match otr with
              | none => false
              | some tr =>
                match tr.extract P E s.2 with
                | none => false
                | some p => P.sig.verify ks.1 (inTag P p) p.val.2.sig &&
                    decide (inTag P p ∉ [tr.initTag]))) := by
      simp only [traceExp, f₁, ProbComp.eval_bind]
      refine congrArg _ (funext fun ck => congrArg _ (funext fun s =>
        congrArg _ (funext fun ks =>
          Probability.PMF.bind_congr_on_support _ _ _ fun otr hotr => ?_)))
      cases otr with
      | none => rfl
      | some tr =>
        have hpk : tr.pk = ks.1 := by
          simp only [chalBindSimTrace] at hotr
          supp_cases hotr with ⟨_, -, hotr⟩
          split at hotr
          · supp_cases hotr with ⟨_, _, -, _, _, -, _, _, -, _, -, _, -, hEq⟩
            cases hEq; rfl
          · supp_cases hotr
        dsimp only
        rw [hpk]
    rw [heq]; exact hle
  have hY₂ := pr_chalBindSimTrace_coll_le w hw P seSetup E A
  have hY₃ := pr_chalBindSimTrace_open_le w hw P seSetup E A
  linarith

/-- **S3-style Credential challenge binding for VOLE-ACT against single-instance primitives
(weak SE).** Expands `sigUfAdv` into `Signature.Scheme.eufCmaExperiment`, `hideAdv` into
`Commitment.Scheme.hidingExperiment` (factor `1`, since `chalBindHideReduction` makes at most `1`
query), and `bindAdv` into `Commitment.Scheme.bindingExperiment`. -/
theorem chalBindAdv_voleAct_le_hiding (w : ℕ) (hw : 1 < 2 ^ w) (P : VoleActPrims w V)
    (hsig : P.sig.Correct) (seSetup : ProbComp ((V.CRS × V.Trap) × ExtTrap))
    (hse : ProbComp.eval (Prod.fst <$> seSetup) = ProbComp.eval P.nizk.simSetup)
    (E : Extractor V.CRS ExtTrap (SpendStmt V) (SpendWit V) V.Pi)
    (A : ChalBindAdversary w (voleActTypes V) σ) :
    let hM := comMsg_nontrivial w hw V
    let R := hideOneReduction P.com hM (dummyMsg w V) 1
      (chalBindHideReduction w hw P seSetup E A)
    chalBindAdv (voleAct w .full P).toActScheme A ≤
      (zkAdv P.nizk (spendRel w .full P) (chalBindZkReduction w P A) : ℝ) +
        weakSimExtractAdv P.nizk seSetup E (spendRel w .full P) (chalBindSeReduction w P A) +
        Pr[P.sig.eufCmaExperiment (chalBindSigReduction w P seSetup E A)] +
        Pr[(P.com.toScheme hM).bindingExperiment (chalBindCollReduction w hw P seSetup E A)] +
        ((Adv[(P.com.toScheme hM).hidingExperiment R false,
            (P.com.toScheme hM).hidingExperiment R true] : ℝ) +
          Pr[(P.com.toScheme hM).bindingExperiment
            (chalBindOpenCollReduction w hw P seSetup E A)]) := by
  dsimp only
  have h := chalBindAdv_voleAct_le w hw P hsig seSetup hse E A
  have hhide := hideAdv_eq_mul_hidingExperiment P.com (comMsg_nontrivial w hw V) (dummyMsg w V)
    (chalBindHideReduction w hw P seSetup E A)
    (fun ck _ => isQueryBounded_chalBindHideReduction w hw P seSetup E A ck)
  rw [Nat.cast_one, one_mul] at hhide
  dsimp only at h
  unfold sigUfAdv bindAdv at h
  rwa [pr_run_sigGame, hhide] at h

/-- **16-bit (`U16`) specialization of `chalBindAdv_voleAct_le_hiding`.** -/
theorem chalBindAdv_voleAct_u16_le (P : VoleActPrims 16 V)
    (hsig : P.sig.Correct) (seSetup : ProbComp ((V.CRS × V.Trap) × ExtTrap))
    (hse : ProbComp.eval (Prod.fst <$> seSetup) = ProbComp.eval P.nizk.simSetup)
    (E : Extractor V.CRS ExtTrap (SpendStmt V) (SpendWit V) V.Pi)
    (A : ChalBindAdversary 16 (voleActTypes V) σ) :
    let hM := comMsg_nontrivial 16 (by decide) V
    let R := hideOneReduction P.com hM (dummyMsg 16 V) 1
      (chalBindHideReduction 16 (by decide) P seSetup E A)
    chalBindAdv (voleAct 16 .full P).toActScheme A ≤
      (zkAdv P.nizk (spendRel 16 .full P) (chalBindZkReduction 16 P A) : ℝ) +
        weakSimExtractAdv P.nizk seSetup E (spendRel 16 .full P) (chalBindSeReduction 16 P A) +
        Pr[P.sig.eufCmaExperiment (chalBindSigReduction 16 P seSetup E A)] +
        Pr[(P.com.toScheme hM).bindingExperiment
          (chalBindCollReduction 16 (by decide) P seSetup E A)] +
        ((Adv[(P.com.toScheme hM).hidingExperiment R false,
            (P.com.toScheme hM).hidingExperiment R true] : ℝ) +
          Pr[(P.com.toScheme hM).bindingExperiment
            (chalBindOpenCollReduction 16 (by decide) P seSetup E A)]) :=
  chalBindAdv_voleAct_le_hiding 16 (by decide) P hsig seSetup hse E A

end VoleActChalBind

end MoleSpec.Credential
