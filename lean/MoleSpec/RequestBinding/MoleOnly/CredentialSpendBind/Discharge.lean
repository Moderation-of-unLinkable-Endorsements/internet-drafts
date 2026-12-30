module

public import MoleSpec.RequestBinding.MoleOnly.CredentialSpendBind.Game
public import CslibFrontier.Crypto.Protocols.AnonymousToken.MintPresent.Common
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Tactic.SuppCases

/-!
# VOLE-ACT primitive discharge of `actBindAdv`

This module discharges `actBindAdv` for `Credential.voleAct w .full P` in `SpendSignMode.honest`
(for every width `w` with `1 < 2 ^ w` and every `P.sig.Correct`) to `MoleSpec.Credential.Prims`'s
multi-theorem adaptive `zkAdv`, this module's `crsSimExtractAdv` (bridged to `cslib-frontier`'s
`MintPresent.simExtractFailExperiment`), and `cslib-frontier`'s `Signature.Scheme.eufCmaExperiment`,
`Commitment.Scheme.bindingExperiment`, and `Commitment.Scheme.hidingExperiment`:

1. **Zero-knowledge hop (`bindZkReduction`, `≤ q` queries):** replace honest `P.nizk.prove` with
   `P.nizk.simProve` under `P.nizk.simSetup`, paying `Credential.zkAdv` (defined in
   `MoleSpec.Credential.Prims`; multi-theorem adaptive ZK, strictly stronger than
   `cslib-frontier`'s single-theorem `CRSNIZK.zkAdvantage`).
2. **Joint simulation/extraction setup:** switch from `P.nizk.simSetup` to a joint
   `seSetup : ProbComp ((V.CRS × V.Trap) × ExtTrap)` with matching `(CRS, Trap)` marginal
   (`simExtOfSimSetup` handles single-trapdoor schemes).
3. **Four-way case split on the most recently accepted `SpendChangedAt` spend** (first in
   `ρ.accepted`, which is prepended; no `q` factor on simulation-extractability, signing, or
   tag-opening binding):
   * `bindSeReduction` (`≤ q` `simProve` queries, independent of `E`, `td`, `etd`): bounded by
     `crsSimExtractAdv`, bridged to `MintPresent.simExtractFailExperiment`.
   * `bindSigReduction` (`≤ q` signing queries): bounded by `sigUfAdv` (`eufCmaExperiment`).
   * `bindCollReduction`: extracted opening disagrees with the honest certified commitment's
     message, bounded by `bindAdv` (`bindingExperiment`).
   * **Opening an unrevealed honest commitment:** guess the creation index `j* ∈ Fin q` (factor
     `q`; `0` when `q = 0`), drop `credOpens`, mask `corruptClient` on `j*` (exact by
     `IdenticalUntilBad` since `j* ∉ revealed`), erase `j*`'s opening, and plant a **single**
     `hideGame` challenge `(m*, flipMsg hw m*)` at `id = j*` (`bindHideReduction`, strictly `≤ 1`
     query!). In the flipped world, extracting an opening of `c*` to `m*` collides with the
     planted opening to `flipMsg hw m*` (`bindOpenCollReduction`). Because `bindHideReduction`
     makes at most `1` query, `hideAdv_eq_mul_hidingExperiment` yields an overall factor of `q`
     (not `q²`) multiplying **both** single-commitment `Commitment.Scheme.hidingExperiment` and
     `Commitment.Scheme.bindingExperiment` on `bindOpenCollReduction` (`1 + q` binding terms
     total, counting `bindCollReduction`).

No `uniformTarget` assumption is needed. There is no `q² / |Nf|` birthday term because
`bindUnrevealed` and `bindChangedAt` (matching `UnrevealedHonestNf` and `SpendChangedAt` in
`CredentialSpendBind.Game`) exclude any `(ctx, nf)` shared with a revealed or honestly matching
note, so even `V.Nf = Unit` satisfies the theorem (corrupting one colliding note suppresses the
other's win). Adaptive `corruptClient` is supported on all other currently `.live` honest
Credential slots (never on `.pending` slots after `spendSign`).

## Scope boundaries

* **`SpendSignMode.honest` and `rawIssue` shadowing:** in `voleAct` (and
  `draft-authors-mole-vole-act.md` `{#issuance}`), `nf` is chosen directly by the Client inside
  `Com`, so `rawIssue` lets an adversary shadow an observed honest `nf` using a fresh grant (even
  with `c = 0, s = 0` in `voleAct`; see `rawIssue_shadows_spend_nf_eq_one`). That proves disabling
  `rawIssue` is necessary for `UnrevealedHonestNf`-based binding; `corruptClient` + `submit` +
  `refund` is a second (unmechanized) shadowing vector via an attacker-chosen `nf' := nf` in
  `com'`, whereas disabling `refund` and `finalize` on unmodified honest `spendSign` outputs is a
  modeling restriction (not separately shown necessary). In `.honest`, `spendSign` is terminal per
  slot (leaving the slot in `.pending` and stranding change `bal - s`).
* **Unbound `com'` and `π`:** `SpendChangedAt` checks only `B.spendDigest` and `s`, not the change
  commitment `com'` or proof `π`; swapping `com'` is not flagged here even though `SpendStmt`
  contains `com'`. See `CredentialSpendBind.Game` for the full list of game-level scope limits.
* **Joint CRS simulation-extractability, weak SE, and ROM gap:** unlike plain `ksAdv` (which takes
  a separate `extSetup` and allows dual-mode NIZKs; see `MoleSpec.Credential.Prims`), `seSetup`
  must simulate and extract under the *same* CRS (`Prod.fst <$> seSetup` matches `P.nizk.simSetup`),
  excluding dual-mode and statistically-ZK NIZKs. `crsSimExtractGame` is *fresh-statement* (weak)
  simulation-extractability with a deterministic, stateless `Extractor` `E`, and allows `simProve`
  queries on false statements. Concrete VOLE-ACT uses VOLEitH via Fiat–Shamir in the random-oracle
  model; bridging straight-line CRS simulation-extractability to ROM/Fiat–Shamir is outside this
  module.
* **Unkeyed commitment and draft divergences:** see `MoleSpec.Credential.Prims` for the unkeyed
  `CK = Unit` (`KP800`) binding caveat and `PKDigest(P)` / CRS-vs-ROM notes, and
  `MoleSpec.Credential.VoleAct` for the five divergences between `voleAct` and
  `draft-authors-mole-vole-act.md` (salted proof-free `is_init` vs. `IssueRelation`, unmodeled
  `Tag` hash and inert `V.Salt`, `T_init = 0` permitted vs. rejected in `{#issuance}`,
  `finalizeUpdate` overflow-check timing, and `spendRel` ignoring `st.chal`, which is bound here
  only via fresh-statement `crsSimExtractAdv`).
* **Extractor efficiency:** `bindSigReduction`, `bindCollReduction`, `bindHideReduction`, and
  `bindOpenCollReduction` invoke `seSetup`, `P.nizk.simProve`, and `E` internally, so those terms
  are computationally meaningful when `seSetup`, `simProve`, and `E` are efficient (no
  running-time bound is formalized). `bindZkReduction` and `bindSeReduction` do not invoke `E`,
  `td`, or `etd`.
-/

@[expose] public section

namespace MoleSpec.RequestBinding.MoleOnly

open Cslib Cslib.Crypto Cslib.Probability Cslib.Crypto.Protocols
open Cslib.Crypto.AnonymousToken.MintPresent
open MoleSpec.Credential
open scoped NNReal ENNReal

/-! ### Decidable equality on `SpendStmt` and CRS simulation-extractability -/

/-- Decidable equality on `SpendStmt V` from decidable equality on its field types. -/
def decEqSpendStmt {V : VoleActTypes} [DecidableEq V.CK] [DecidableEq V.SPK]
    [DecidableEq V.Ctx] [DecidableEq V.Chal] [DecidableEq V.Nf] [DecidableEq V.Com] :
    DecidableEq (SpendStmt V)
  | ⟨ck₁, pk₁, c₁, ch₁, nf₁, s₁, cm₁⟩, ⟨ck₂, pk₂, c₂, ch₂, nf₂, s₂, cm₂⟩ =>
    decidable_of_iff
      (ck₁ = ck₂ ∧ pk₁ = pk₂ ∧ c₁ = c₂ ∧ ch₁ = ch₂ ∧ nf₁ = nf₂ ∧ s₁ = s₂ ∧ cm₁ = cm₂)
      ⟨by rintro ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩; rfl,
       by intro h; cases h; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

/-- Scoped `DecidableEq (SpendStmt V)` instance (kept scoped to avoid a global orphan instance). -/
scoped instance instDecidableEqSpendStmt {V : VoleActTypes} [DecidableEq V.CK] [DecidableEq V.SPK]
    [DecidableEq V.Ctx] [DecidableEq V.Chal] [DecidableEq V.Nf] [DecidableEq V.Com] :
    DecidableEq (SpendStmt V) :=
  decEqSpendStmt

section SimExtract

variable {CRS Trap ExtTrap X W Pi : Type}

/-- Single-trapdoor joint simulation/extraction setup duplicating `N.simSetup`'s trapdoor. -/
def simExtOfSimSetup (N : CRSNIZK CRS Trap X W Pi) : ProbComp ((CRS × Trap) × Trap) :=
  (fun ct => (ct, ct.2)) <$> N.simSetup

/-- `simExtOfSimSetup` has exact `N.simSetup` marginal on `(CRS × Trap)`. -/
theorem eval_fst_simExtOfSimSetup (N : CRSNIZK CRS Trap X W Pi) :
    ProbComp.eval (Prod.fst <$> simExtOfSimSetup N) = ProbComp.eval N.simSetup := by
  simp [simExtOfSimSetup, Functor.map_map]

/-- View a `CRSNIZK` at a fixed `(crs, td)` as a `MintPresent.PresentationSystem`. -/
def crsToPresentationSystem (N : CRSNIZK CRS Trap X W Pi) (Rel : W → X → Prop)
    (crs : CRS) (td : Trap) : PresentationSystem X W Pi where
  rel x w := Rel w x
  prove := N.prove crs
  verify := N.verify crs
  simProve := N.simProve crs td

/-- Fresh-statement (weak) CRS simulation-extractability `OracleGame` for a fixed `(crs, td, etd)`
and a deterministic, stateless `Extractor` `E`. The adversary may query `N.simProve crs td` on
arbitrary (including false) statements `x : X`, and wins only on a statement `x ∉ log` (not a fresh
proof for a previously queried statement). -/
def crsSimExtractGame [DecidableEq X] (N : CRSNIZK CRS Trap X W Pi)
    (E : Extractor CRS ExtTrap X W Pi) (Rel : W → X → Prop) [∀ w x, Decidable (Rel w x)]
    (crs : CRS) (td : Trap) (etd : ExtTrap) :
    OracleGame (fun _ : X => Pi) (List X) CRS (Option (X × Pi)) where
  init := pure (crs, [])
  oracle x := fun log => N.simProve crs td x >>= fun π => pure (π, x :: log)
  finish out log :=
    match out with
    | none => false
    | some xπ => decide (xπ.1 ∉ log) && Escapes N E Rel crs etd xπ.1 xπ.2

/-- **Fresh-statement (weak) CRS simulation-extractability experiment** under a joint
`seSetup : ProbComp ((CRS × Trap) × ExtTrap)` and deterministic, stateless `Extractor` `E`. The
adversary sees `crs` (neither `td` nor `etd`), queries `N.simProve crs td` adaptively on arbitrary
(including false) statements, and wins by returning `some (x, π)` with `x` never queried to
`simProve` and `Escapes N E Rel crs etd x π = true`. -/
def crsSimExtractExperiment [DecidableEq X] (N : CRSNIZK CRS Trap X W Pi)
    (seSetup : ProbComp ((CRS × Trap) × ExtTrap)) (E : Extractor CRS ExtTrap X W Pi)
    (Rel : W → X → Prop) [∀ w x, Decidable (Rel w x)]
    (B : CRS → ProbOracleComp (fun _ : X => Pi) (Option (X × Pi))) : Experiment :=
  seSetup >>= fun s => (crsSimExtractGame N E Rel s.1.1 s.1.2 s.2).run B

/-- Fresh-statement CRS simulation-extractability advantage. -/
noncomputable def crsSimExtractAdv [DecidableEq X] (N : CRSNIZK CRS Trap X W Pi)
    (seSetup : ProbComp ((CRS × Trap) × ExtTrap)) (E : Extractor CRS ExtTrap X W Pi)
    (Rel : W → X → Prop) [∀ w x, Decidable (Rel w x)]
    (B : CRS → ProbOracleComp (fun _ : X => Pi) (Option (X × Pi))) : ℝ :=
  Pr[crsSimExtractExperiment N seSetup E Rel B]

/-- **Exact bridge to `MintPresent.simExtractFailExperiment`.** `crsSimExtractExperiment` has the
same outcome distribution as sampling `((crs, td), etd) ← seSetup` and running
`cslib-frontier`'s `simExtractFailExperiment` on `crsToPresentationSystem N Rel crs td`. -/
theorem eval_crsSimExtractExperiment_eq_simExtractFail [DecidableEq X]
    (N : CRSNIZK CRS Trap X W Pi) (seSetup : ProbComp ((CRS × Trap) × ExtTrap))
    (E : Extractor CRS ExtTrap X W Pi) (Rel : W → X → Prop) [∀ w x, Decidable (Rel w x)]
    (B : CRS → ProbOracleComp (fun _ : X => Pi) (Option (X × Pi))) :
    ProbComp.eval (crsSimExtractExperiment N seSetup E Rel B) =
      ProbComp.eval (seSetup >>= fun s =>
        simExtractFailExperiment (crsToPresentationSystem N Rel s.1.1 s.1.2)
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
  have hrep := OracleGame.eval_run_eq_of_represent G₀ (crsSimExtractGame N E Rel crs td etd)
    (fun log => (log.map Prod.fst).reverse)
    (by simp [G₀, crsSimExtractGame, PMF.pure_map])
    (fun x log => by
      simp only [OracleGame.oracleLaw, G₀, crsSimExtractGame,
        ProbComp.eval_map, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_comp]
      refine congrArg (fun f => PMF.map f _) (funext fun π => ?_)
      simp)
    (fun out log => by
      cases out with
      | none => rfl
      | some sp =>
        rw [Bool.eq_iff_iff]
        cases hE : E crs etd sp.1 sp.2 <;>
          simp [G₀, crsSimExtractGame, Escapes, hE, and_assoc])
    B
  rw [← hrep]
  simp only [OracleGame.run, G₀, simExtractFailExperiment, crsToPresentationSystem, pure_bind,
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
then `crsSimExtractAdv` is `0`. -/
theorem crsSimExtractAdv_eq_zero_of_sound [DecidableEq X] (N : CRSNIZK CRS Trap X W Pi)
    (seSetup : ProbComp ((CRS × Trap) × ExtTrap)) (E : Extractor CRS ExtTrap X W Pi)
    (Rel : W → X → Prop) [∀ w x, Decidable (Rel w x)]
    (hsound : ∀ s ∈ (ProbComp.eval seSetup).support, ∀ x π,
      N.verify s.1.1 x π = true → ∃ w, E s.1.1 s.2 x π = some w ∧ Rel w x)
    (B : CRS → ProbOracleComp (fun _ : X => Pi) (Option (X × Pi))) :
    crsSimExtractAdv N seSetup E Rel B = 0 := by
  refine pr_eq_zero_of_forall_mem_support fun b hb => ?_
  rw [crsSimExtractExperiment, ProbComp.eval_bind, PMF.mem_support_bind_iff] at hb
  obtain ⟨s, hs, hb⟩ := hb
  rw [OracleGame.eval_run, PMF.mem_support_map_iff] at hb
  obtain ⟨⟨out, log⟩, -, rfl⟩ := hb
  cases out with
  | none => rfl
  | some xπ =>
    simp only [crsSimExtractGame, Escapes]
    cases hv : N.verify s.1.1 xπ.1 xπ.2 with
    | false => simp
    | true =>
      obtain ⟨w, hw, hrel⟩ := hsound s hs xπ.1 xπ.2 hv
      simp [hw, hrel]

/-- Strong CRS simulation-extractability `OracleGame` for a fixed `(crs, td, etd)` and a
deterministic, stateless `Extractor` `E`. Unlike `crsSimExtractGame` (fresh statement `x ∉ log`),
the adversary wins on any fresh statement-proof pair `(x, π) ∉ log`, including a newly forged proof
for a previously simulated statement `x`. -/
def strongCrsSimExtractGame [DecidableEq X] [DecidableEq Pi] (N : CRSNIZK CRS Trap X W Pi)
    (E : Extractor CRS ExtTrap X W Pi) (Rel : W → X → Prop) [∀ w x, Decidable (Rel w x)]
    (crs : CRS) (td : Trap) (etd : ExtTrap) :
    OracleGame (fun _ : X => Pi) (List (X × Pi)) CRS (Option (X × Pi)) where
  init := pure (crs, [])
  oracle x := fun log => N.simProve crs td x >>= fun π => pure (π, (x, π) :: log)
  finish out log :=
    match out with
    | none => false
    | some xπ => decide (xπ ∉ log) && Escapes N E Rel crs etd xπ.1 xπ.2

/-- **Strong CRS simulation-extractability experiment** under a joint
`seSetup : ProbComp ((CRS × Trap) × ExtTrap)` and deterministic, stateless `Extractor` `E`. The
adversary sees `crs` (neither `td` nor `etd`), queries `N.simProve crs td` adaptively on arbitrary
(including false) statements, and wins by returning `some (x, π)` with `(x, π)` never produced by
`simProve` and `Escapes N E Rel crs etd x π = true`. -/
def strongCrsSimExtractExperiment [DecidableEq X] [DecidableEq Pi] (N : CRSNIZK CRS Trap X W Pi)
    (seSetup : ProbComp ((CRS × Trap) × ExtTrap)) (E : Extractor CRS ExtTrap X W Pi)
    (Rel : W → X → Prop) [∀ w x, Decidable (Rel w x)]
    (B : CRS → ProbOracleComp (fun _ : X => Pi) (Option (X × Pi))) : Experiment :=
  seSetup >>= fun s => (strongCrsSimExtractGame N E Rel s.1.1 s.1.2 s.2).run B

/-- Strong CRS simulation-extractability advantage (fresh `(x, π)` pair). -/
noncomputable def strongCrsSimExtractAdv [DecidableEq X] [DecidableEq Pi]
    (N : CRSNIZK CRS Trap X W Pi) (seSetup : ProbComp ((CRS × Trap) × ExtTrap))
    (E : Extractor CRS ExtTrap X W Pi) (Rel : W → X → Prop) [∀ w x, Decidable (Rel w x)]
    (B : CRS → ProbOracleComp (fun _ : X => Pi) (Option (X × Pi))) : ℝ :=
  Pr[strongCrsSimExtractExperiment N seSetup E Rel B]

/-- Fresh-statement (weak) SE advantage is at most strong SE advantage: any fresh statement `x`
not in `log.map Prod.fst` yields a fresh pair `(x, π) ∉ log`. -/
theorem crsSimExtractAdv_le_strongCrsSimExtractAdv [DecidableEq X] [DecidableEq Pi]
    (N : CRSNIZK CRS Trap X W Pi) (seSetup : ProbComp ((CRS × Trap) × ExtTrap))
    (E : Extractor CRS ExtTrap X W Pi) (Rel : W → X → Prop) [∀ w x, Decidable (Rel w x)]
    (B : CRS → ProbOracleComp (fun _ : X => Pi) (Option (X × Pi))) :
    crsSimExtractAdv N seSetup E Rel B ≤ strongCrsSimExtractAdv N seSetup E Rel B := by
  refine pr_le_of_eval_le ?_
  have hsum := eval_bind_true_le_sum (Finset.univ : Finset Unit) seSetup
    (X := fun s => (crsSimExtractGame N E Rel s.1.1 s.1.2 s.2).run B)
    (Y := fun _ s => (strongCrsSimExtractGame N E Rel s.1.1 s.1.2 s.2).run B)
    fun s _ => by
      simp only [Finset.univ_unique, Finset.sum_singleton]
      let G0 : OracleGame (fun _ : X => Pi) (List (X × Pi)) CRS (Option (X × Pi)) :=
        { init := pure (s.1.1, [])
          oracle := fun x log => N.simProve s.1.1 s.1.2 x >>= fun π => pure (π, (x, π) :: log)
          finish := fun out log =>
            match out with
            | none => false
            | some xπ => decide (xπ.1 ∉ log.map Prod.fst) &&
                Escapes N E Rel s.1.1 s.2 xπ.1 xπ.2 }
      have hrep := OracleGame.eval_run_eq_of_represent G0
        (crsSimExtractGame N E Rel s.1.1 s.1.2 s.2) (List.map Prod.fst)
        (by simp [G0, crsSimExtractGame, PMF.pure_map])
        (fun x log => by
          simp only [OracleGame.oracleLaw, G0, crsSimExtractGame,
            ProbComp.eval_bind, PMF.map_bind]
          exact congrArg _ (funext fun _ => by simp [PMF.pure_map]))
        (fun out log => by cases out <;> rfl) B
      rw [← congrArg (fun p : PMF Bool => p true) hrep]
      exact OracleGame.eval_run_true_le_of_imp G0 _ _ B fun z _ hw => by
        rcases z with ⟨out, log⟩
        cases out with
        | none => exact hw
        | some xπ =>
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hw ⊢
          refine ⟨fun hmem => hw.1 (List.mem_map_of_mem hmem), hw.2⟩
  simpa only [Finset.univ_unique, Finset.sum_singleton, crsSimExtractExperiment,
    strongCrsSimExtractExperiment] using hsum

/-- If `E` extracts a valid witness for every verifying `(x, π)` on every supported `(crs, etd)`,
then `strongCrsSimExtractAdv` is `0`. -/
theorem strongCrsSimExtractAdv_eq_zero_of_sound [DecidableEq X] [DecidableEq Pi]
    (N : CRSNIZK CRS Trap X W Pi) (seSetup : ProbComp ((CRS × Trap) × ExtTrap))
    (E : Extractor CRS ExtTrap X W Pi) (Rel : W → X → Prop) [∀ w x, Decidable (Rel w x)]
    (hsound : ∀ s ∈ (ProbComp.eval seSetup).support, ∀ x π,
      N.verify s.1.1 x π = true → ∃ w, E s.1.1 s.2 x π = some w ∧ Rel w x)
    (B : CRS → ProbOracleComp (fun _ : X => Pi) (Option (X × Pi))) :
    strongCrsSimExtractAdv N seSetup E Rel B = 0 := by
  refine pr_eq_zero_of_forall_mem_support fun b hb => ?_
  rw [strongCrsSimExtractExperiment, ProbComp.eval_bind, PMF.mem_support_bind_iff] at hb
  obtain ⟨s, hs, hb⟩ := hb
  rw [OracleGame.eval_run, PMF.mem_support_map_iff] at hb
  obtain ⟨⟨out, log⟩, -, rfl⟩ := hb
  cases out with
  | none => rfl
  | some xπ =>
    simp only [strongCrsSimExtractGame, Escapes]
    cases hv : N.verify s.1.1 xπ.1 xπ.2 with
    | false => simp
    | true =>
      obtain ⟨w, hw, hrel⟩ := hsound s hs xπ.1 xπ.2 hv
      simp [hw, hrel]

end SimExtract

/-! ### Commitment message flipper and single-query `simulateState` helper -/

/-- Change the committed credit of a `ComMsg w V` by mapping `0 ↦ 1` and any credit `≥ 1 ↦ 0`
(using `1 < 2 ^ w`), producing a guaranteed distinct commitment message. -/
def flipMsg {w : ℕ} (hw : 1 < 2 ^ w) {V : VoleActTypes} (m : ComMsg w V) : ComMsg w V :=
  (m.1, m.2.1, if m.2.2.val = 0 then ⟨1, hw⟩ else ⟨0, Nat.two_pow_pos w⟩)

/-- `flipMsg hw m` is always distinct from `m`. -/
theorem flipMsg_ne {w : ℕ} (hw : 1 < 2 ^ w) {V : VoleActTypes} (m : ComMsg w V) :
    m ≠ flipMsg hw m := by
  intro h
  have hv := congrArg (fun x : ComMsg w V => x.2.2.val) h
  dsimp only [flipMsg] at hv
  by_cases hz : m.2.2.val = 0 <;> simp [hz] at hv

/-- A stateful handler that fires its underlying oracle at most once before entering a sticky `done`
region (and never fires while `done`) simulates any `ProbOracleComp` in at most `1` query total. -/
private theorem simulateState_isQueryBounded_once {Q Q' ρ α : Type}
    {spec : Q → Type} {spec' : Q' → Type}
    (h : (q : Q) → StateT ρ (ProbOracleComp spec') (spec q))
    (done : ρ → Prop) [DecidablePred done]
    (hstep : ∀ (q : Q) (r : ρ) {β : Type} (k : spec q × ρ → ProbOracleComp spec' β),
      (∀ x, (k x).IsQueryBounded (if done x.2 then 0 else 1)) →
      (h q r >>= k).IsQueryBounded (if done r then 0 else 1))
    (p : ProbOracleComp spec α) (r : ρ) :
    ((ProbOracleComp.simulateState h p).run r).IsQueryBounded (if done r then 0 else 1) := by
  induction p using ProbOracleComp.induction generalizing r with
  | pure a =>
    simp only [ProbOracleComp.simulateState_pure, StateT.run_pure]
    exact .pure _ _
  | sample_bind n cont ih =>
    simp only [ProbOracleComp.simulateState_bind, ProbOracleComp.simulateState_sample,
      StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind]
    exact ProbOracleComp.isCostBounded_sample_bind fun i => ih i r
  | query_bind q cont ih =>
    simp only [ProbOracleComp.simulateState_bind, ProbOracleComp.simulateState_query,
      StateT.run_bind]
    exact hstep q r _ fun x => ih x.1 x.2

/-- Four-way union bound over `Finalize` predicates of one game, averaged over a setup. -/
private theorem pr_bind_le_four {α : Type} (setup : ProbComp α)
    {X Y₀ Y₁ Y₂ Y₃ : α → Experiment}
    (h : ∀ a, ProbComp.eval (X a) true ≤
      ProbComp.eval (Y₀ a) true + ProbComp.eval (Y₁ a) true +
        ProbComp.eval (Y₂ a) true + ProbComp.eval (Y₃ a) true) :
    Pr[setup >>= X] ≤
      Pr[setup >>= Y₀] + Pr[setup >>= Y₁] + Pr[setup >>= Y₂] + Pr[setup >>= Y₃] := by
  let Y : Fin 4 → α → Experiment := fun | 0 => Y₀ | 1 => Y₁ | 2 => Y₂ | 3 => Y₃
  have hsum := pr_le_sum_of_eval_le (Finset.univ : Finset (Fin 4))
    (eval_bind_true_le_sum Finset.univ setup (X := X) (Y := Y) fun a _ => by
      simpa only [Fin.sum_univ_four, Y] using h a)
  simpa only [Fin.sum_univ_four, Y] using hsum

/-- Helper: `Pr[e₀] ≤ (Adv[e₀, e₁] : ℝ) + Pr[e₁]`. -/
private theorem pr_le_adv_add (e₀ e₁ : Experiment) :
    Pr[e₀] ≤ (Adv[e₀, e₁] : ℝ) + Pr[e₁] := by
  rw [Experiment.coe_advantage]
  linarith [le_abs_self (Pr[e₀] - Pr[e₁])]

/-! ### Step 1: Zero-knowledge hop (`bindZkReduction`) -/

/-- VOLE-ACT balance of a `VCred V` (does not depend on `cred.opn`). -/
def vcredBal {V : VoleActTypes} (w : ℕ) (cred : VCred V) : Balance w :=
  if h : cred.t + cred.x < 2 ^ w then ⟨cred.t + cred.x, h⟩ else ⟨0, Nat.two_pow_pos w⟩

/-- Statement of an accepted VOLE-ACT spend-signed request. -/
def acceptedStmt {V : VoleActTypes} {SCtx Origin D : Type} (ck : V.CK) (pk : V.SPK)
    (B : SpendReqBinding SCtx Origin D V.Chal)
    (a : AcceptedSpend (voleActTypes V) SCtx Origin D) : SpendStmt V :=
  ⟨ck, pk, a.ctx, B.spendDigest a.sctx a.sb, a.nf, a.s, a.pres.2.2.1⟩

/-- Secret-key-free form of `UnrevealedHonestNf`. -/
def bindUnrevealed {T : ActTypes} (notes : List (TrackedNote T)) (revealed : Finset ℕ)
    (ctx : T.Ctx) (nf : T.Nf) : Prop :=
  (∃ n ∈ notes, n.ctx = ctx ∧ n.nf = nf) ∧
    ∀ n ∈ notes, n.ctx = ctx → n.nf = nf → n.id ∉ revealed

/-- Decidability of `bindUnrevealed`. -/
instance instDecidableBindUnrevealed {T : ActTypes} [DecidableEq T.Ctx] [DecidableEq T.Nf]
    (notes : List (TrackedNote T)) (revealed : Finset ℕ) (ctx : T.Ctx) (nf : T.Nf) :
    Decidable (bindUnrevealed notes revealed ctx nf) :=
  inferInstanceAs (Decidable ((∃ n ∈ notes, _) ∧ ∀ n ∈ notes, _))

/-- Secret-key-free form of `SpendChangedAt`. -/
def bindChangedAt {T : ActTypes} {SCtx Origin D : Type}
    (B : SpendReqBinding SCtx Origin D T.Chal)
    (notes : List (TrackedNote T)) (revealed : Finset ℕ)
    (signed : List (SignedSpend T SCtx Origin D)) (a : AcceptedSpend T SCtx Origin D) : Prop :=
  bindUnrevealed notes revealed a.ctx a.nf ∧
    ∀ e ∈ signed, e.ctx = a.ctx → e.nf = a.nf →
      B.spendDigest e.sctx e.sb ≠ B.spendDigest a.sctx a.sb ∨ e.s ≠ a.s

/-- Decidability of `bindChangedAt`. -/
instance instDecidableBindChangedAt {T : ActTypes} {SCtx Origin D : Type}
    [DecidableEq T.Ctx] [DecidableEq T.Nf] [DecidableEq T.Chal]
    (B : SpendReqBinding SCtx Origin D T.Chal)
    (notes : List (TrackedNote T)) (revealed : Finset ℕ)
    (signed : List (SignedSpend T SCtx Origin D)) (a : AcceptedSpend T SCtx Origin D) :
    Decidable (bindChangedAt B notes revealed signed a) :=
  inferInstanceAs (Decidable (_ ∧ ∀ e ∈ signed, _))

/-- Statement of an honestly emitted VOLE-ACT spend-signed request in `signed`. -/
def signedStmt {V : VoleActTypes} {SCtx Origin D : Type} (ck : V.CK) (pk : V.SPK)
    (B : SpendReqBinding SCtx Origin D V.Chal)
    (e : SignedSpend (voleActTypes V) SCtx Origin D) : SpendStmt V :=
  ⟨ck, pk, e.ctx, B.spendDigest e.sctx e.sb, e.nf, e.s, e.pres.2.2.1⟩

/-- Statement-proof log `(stmt, π)` reconstructed directly from `signed` (matches the exact
`simProve` query-response log of `bindOracleM`, newest first). -/
def signedProofLog {V : VoleActTypes} {SCtx Origin D : Type} (ck : V.CK) (pk : V.SPK)
    (B : SpendReqBinding SCtx Origin D V.Chal)
    (signed : List (SignedSpend (voleActTypes V) SCtx Origin D)) : List (SpendStmt V × V.Pi) :=
  signed.map fun e => (signedStmt ck pk B e, e.pres.2.2.2)

/-- Secret-key-free form of `SpendChangedComAt`. -/
def bindChangedComAt {T : ActTypes} {Com SCtx Origin D : Type} (presCom : T.Pres → Com)
    (B : SpendReqBinding SCtx Origin D T.Chal)
    (notes : List (TrackedNote T)) (revealed : Finset ℕ)
    (signed : List (SignedSpend T SCtx Origin D)) (a : AcceptedSpend T SCtx Origin D) : Prop :=
  bindUnrevealed notes revealed a.ctx a.nf ∧
    ∀ e ∈ signed, e.ctx = a.ctx → e.nf = a.nf →
      B.spendDigest e.sctx e.sb ≠ B.spendDigest a.sctx a.sb ∨
        e.s ≠ a.s ∨ presCom e.pres ≠ presCom a.pres

/-- Decidability of `bindChangedComAt`. -/
instance instDecidableBindChangedComAt {T : ActTypes} {Com SCtx Origin D : Type}
    [DecidableEq Com] [DecidableEq T.Ctx] [DecidableEq T.Nf] [DecidableEq T.Chal]
    (presCom : T.Pres → Com) (B : SpendReqBinding SCtx Origin D T.Chal)
    (notes : List (TrackedNote T)) (revealed : Finset ℕ)
    (signed : List (SignedSpend T SCtx Origin D)) (a : AcceptedSpend T SCtx Origin D) :
    Decidable (bindChangedComAt presCom B notes revealed signed a) :=
  inferInstanceAs (Decidable (_ ∧ ∀ e ∈ signed, _))

/-- Secret-key-free form of `SpendChangedPresAt`. -/
def bindChangedPresAt {T : ActTypes} {SCtx Origin D : Type}
    (B : SpendReqBinding SCtx Origin D T.Chal)
    (notes : List (TrackedNote T)) (revealed : Finset ℕ)
    (signed : List (SignedSpend T SCtx Origin D)) (a : AcceptedSpend T SCtx Origin D) : Prop :=
  bindUnrevealed notes revealed a.ctx a.nf ∧
    ∀ e ∈ signed, e.ctx = a.ctx → e.nf = a.nf →
      B.spendDigest e.sctx e.sb ≠ B.spendDigest a.sctx a.sb ∨ e.s ≠ a.s ∨ e.pres ≠ a.pres

/-- Decidability of `bindChangedPresAt`. -/
instance instDecidableBindChangedPresAt {T : ActTypes} {SCtx Origin D : Type}
    [DecidableEq T.Ctx] [DecidableEq T.Nf] [DecidableEq T.Chal] [DecidableEq T.Pres]
    (B : SpendReqBinding SCtx Origin D T.Chal)
    (notes : List (TrackedNote T)) (revealed : Finset ℕ)
    (signed : List (SignedSpend T SCtx Origin D)) (a : AcceptedSpend T SCtx Origin D) :
    Decidable (bindChangedPresAt B notes revealed signed a) :=
  inferInstanceAs (Decidable (_ ∧ ∀ e ∈ signed, _))

section ZkHop

variable {V : VoleActTypes} {SCtx Origin D : Type}
  [Inhabited V.Ctx] [DecidableEq V.Com] [Fintype V.Nf] [Inhabited V.Nf]
  [Fintype V.Salt] [Nonempty V.Salt] [DecidableEq V.Ctx] [DecidableEq V.Nf]
  [DecidableEq V.Chal] [DecidableEq Origin] [DecidableEq D]

/-- `voleAct` with `present` using `P.nizk.simProve` instead of `P.nizk.prove`. -/
private noncomputable def voleActSim (w : ℕ) (P : VoleActPrims w V) (td : V.Trap) :
    ActScheme w (voleActTypes V) :=
  { (voleAct w .full P).toActScheme with
    present := fun pp pk ctx chal cred s =>
      if h : spendOk w .full P pp.1 pk ctx cred s then
        ProbComp.uniform V.Nf >>= fun nf' => P.com.openGen >>= fun o' =>
          let c' := P.com.com pp.1 (comMsg .full nf' ctx ⟨cred.t + cred.x - s, h.2.change_lt⟩) o'
          P.nizk.simProve pp.2 td (spendStmt pp.1 pk ctx chal cred s c') >>= fun π =>
            pure (some (⟨nf', cred.t + cred.x - s, o', c', (cred.nf, s, c', π)⟩,
              (cred.nf, s, c', π)))
      else pure none }

/-- Honest `voleAct.present` parameterized by a proving oracle over `TrueStatement`. -/
noncomputable def zkPresent (w : ℕ) (P : VoleActPrims w V) (ck : V.CK) (pk : V.SPK)
    (ctx : V.Ctx) (chal : V.Chal) (cred : VCred V) (s : ℕ) :
    ProbOracleComp (fun _ : TrueStatement (spendRel w .full P) => V.Pi)
      (Option (VPresState V × VPres V)) :=
  if h : spendOk w .full P ck pk ctx cred s then do
    let nf' ← ProbOracleComp.sample (ProbComp.uniform V.Nf)
    let o' ← ProbOracleComp.sample P.com.openGen
    let c' := P.com.com ck (comMsg .full nf' ctx ⟨cred.t + cred.x - s, h.2.change_lt⟩) o'
    let π ← ProbOracleComp.query
      (spec := fun _ : TrueStatement (spendRel w .full P) => V.Pi)
      ⟨(spendStmt ck pk ctx chal cred s c', spendWit cred s nf' o'),
        spendRel_of_spendOk h chal nf' o'⟩
    pure (some (⟨nf', cred.t + cred.x - s, o', c', (cred.nf, s, c', π)⟩, (cred.nf, s, c', π)))
  else pure none

/-- Stateful handler for `bindZkReduction`, forwarding `spendSign` and `present` proofs to the
`TrueStatement` proving oracle. -/
noncomputable def bindZkHandler (w : ℕ) (P : VoleActPrims w V)
    (B : SpendReqBinding SCtx Origin D V.Chal) (pol : VerifyPolicy Origin)
    (ck : V.CK) (crs : V.CRS) :
    (q : SpendSignQuery w (voleActTypes V) SCtx Origin D) →
      StateT (SpendSignState (voleActTypes V) SCtx Origin D)
        (ProbOracleComp (fun _ : TrueStatement (spendRel w .full P) => V.Pi)) q.Reply
  | .spendSign i sctx req params s => fun st =>
    let S := (voleAct w .full P).toActScheme
    match pol.checkReq B.bodyHash req params with
    | none => pure (none, st)
    | some sb =>
      match st.clients[i]? with
      | some (.live id ctx cred) =>
        if s ≤ (S.balance cred).val then do
          match ← zkPresent w P ck st.pk ctx (B.spendDigest sctx sb) cred s with
          | none => pure (none, { st with clients := st.clients.set i .empty })
          | some (ps, pres) =>
            pure (some pres, { st with
              clients := st.clients.set i (.pending ctx ps)
              signed := ⟨id, ctx, S.nullifier cred, s, sctx, req, params, sb, pres⟩ :: st.signed })
        else pure (none, st)
      | _ => pure (none, st)
  | .present i sctx req params s r => fun st =>
    let S := (voleAct w .full P).toActScheme
    let pp := (ck, crs)
    match pol.checkReq B.bodyHash req params with
    | none => pure (none, st)
    | some sb =>
      match st.clients[i]? with
      | some (.live id ctx cred) =>
        if ((S.balance cred).update s r).isSome then do
          let id' := st.nextId
          let st := { st with clients := st.clients.set i .empty, nextId := id' + 1 }
          let chal := B.spendDigest sctx sb
          match ← zkPresent w P ck st.pk ctx chal cred s with
          | none => pure (none, st)
          | some (ps, pres) =>
            let st := { st with
              signed := ⟨id, ctx, S.nullifier cred, s, sctx, req, params, sb, pres⟩ :: st.signed }
            match S.verify pp st.sk ctx chal pres with
            | none => pure (some (pres, none), st)
            | some (nf, s') =>
              if s' = s ∧ (ctx, nf) ∉ st.ledger.seen then do
                let h := st.ledger.pending.length
                let st := { st with
                  ledger := st.ledger.accept ctx nf s pres
                  accepted := ⟨ctx, nf, s, sctx, req, params, sb, pres, false⟩ :: st.accepted }
                match ← ProbOracleComp.sample (S.update pp st.sk ctx pres r) with
                | none => pure (some (pres, none), st)
                | some u =>
                  let st := { st with ledger := st.ledger.refund h ctx r }
                  match S.finalizeUpdate pp st.pk ctx ps u with
                  | none => pure (some (pres, some u), st)
                  | some cred' =>
                    pure (some (pres, some u), { st with
                      clients := st.clients.set i (.live id' ctx cred')
                      notes := ⟨id', ctx, S.nullifier cred', (S.balance cred').val⟩ :: st.notes })
              else pure (some (pres, none), st)
        else pure (none, st)
      | _ => pure (none, st)
  | q => fun st =>
    ProbOracleComp.sample
      (spendSignOracle (voleAct w .full P).toActScheme B pol .honest (ck, crs) q st)

/-- Boolean indicator for `SpendChanged`. -/
def spendChangedBool (B : SpendReqBinding SCtx Origin D V.Chal)
    (st : SpendSignState (voleActTypes V) SCtx Origin D) : Bool :=
  decide (SpendChanged B st)

/-- Boolean indicator for `SpendChangedCom voleActPresCom`. -/
def spendChangedComBool (B : SpendReqBinding SCtx Origin D V.Chal)
    (st : SpendSignState (voleActTypes V) SCtx Origin D) : Bool :=
  decide (SpendChangedCom voleActPresCom B st)

/-- Boolean indicator for `SpendChangedPres`. -/
def spendChangedPresBool [DecidableEq V.Pi] (B : SpendReqBinding SCtx Origin D V.Chal)
    (st : SpendSignState (voleActTypes V) SCtx Origin D) : Bool :=
  decide (SpendChangedPres B st)

/-- Generic zero-knowledge reduction for honest-mode `spendSignGame` parameterized by finish
predicate `fin`. -/
noncomputable def bindZkReductionWith {Out : Type} (w : ℕ) (P : VoleActPrims w V)
    (B : SpendReqBinding SCtx Origin D V.Chal) (pol : VerifyPolicy Origin)
    (fin : SpendSignState (voleActTypes V) SCtx Origin D → Bool)
    (A : SpendSignAdversary w (voleActTypes V) SCtx Origin D Out) :
    V.CRS → ProbOracleComp (fun _ : TrueStatement (spendRel w .full P) => V.Pi) Bool :=
  fun crs => do
    let ck ← ProbOracleComp.sample P.com.keyGen
    let ks ← ProbOracleComp.sample ((voleAct w .full P).keyGen (ck, crs))
    let z ← (ProbOracleComp.simulateState (bindZkHandler w P B pol ck crs)
      (A (ck, crs) ks.1)).run (SpendSignState.empty ks.1 ks.2)
    pure (fin z.2)

/-- **Zero-knowledge reduction for `actBindAdv_voleAct_le`.** Does not invoke `E`, `td`, or `etd`;
makes at most `q` proving queries. -/
noncomputable def bindZkReduction {Out : Type} (w : ℕ) (P : VoleActPrims w V)
    (B : SpendReqBinding SCtx Origin D V.Chal) (pol : VerifyPolicy Origin)
    (A : SpendSignAdversary w (voleActTypes V) SCtx Origin D Out) :
    V.CRS → ProbOracleComp (fun _ : TrueStatement (spendRel w .full P) => V.Pi) Bool :=
  bindZkReductionWith w P B pol (spendChangedBool B) A

/-- **Zero-knowledge reduction for `actBindComAdv_voleAct_le`.** Does not invoke `E`, `td`, or
`etd`; makes at most `q` proving queries. -/
noncomputable def bindComZkReduction {Out : Type} (w : ℕ) (P : VoleActPrims w V)
    (B : SpendReqBinding SCtx Origin D V.Chal) (pol : VerifyPolicy Origin)
    (A : SpendSignAdversary w (voleActTypes V) SCtx Origin D Out) :
    V.CRS → ProbOracleComp (fun _ : TrueStatement (spendRel w .full P) => V.Pi) Bool :=
  bindZkReductionWith w P B pol (spendChangedComBool B) A

/-- **Zero-knowledge reduction for `actBindPresAdv_voleAct_le`.** Does not invoke `E`, `td`, or
`etd`; makes at most `q` proving queries. -/
noncomputable def bindPresZkReduction [DecidableEq V.Pi] {Out : Type} (w : ℕ)
    (P : VoleActPrims w V) (B : SpendReqBinding SCtx Origin D V.Chal) (pol : VerifyPolicy Origin)
    (A : SpendSignAdversary w (voleActTypes V) SCtx Origin D Out) :
    V.CRS → ProbOracleComp (fun _ : TrueStatement (spendRel w .full P) => V.Pi) Bool :=
  bindZkReductionWith w P B pol (spendChangedPresBool B) A

omit [Fintype V.Salt] [Nonempty V.Salt] [DecidableEq V.Ctx] [DecidableEq V.Nf]
    [DecidableEq V.Chal] in
private theorem isQueryBounded_zkPresent (w : ℕ) (P : VoleActPrims w V) (ck : V.CK) (pk : V.SPK)
    (ctx : V.Ctx) (chal : V.Chal) (cred : VCred V) (s : ℕ) :
    (zkPresent w P ck pk ctx chal cred s).IsQueryBounded 1 := by
  unfold zkPresent
  split_ifs
  · exact ProbOracleComp.isCostBounded_sample_bind fun _ =>
      ProbOracleComp.isCostBounded_sample_bind fun _ =>
        ProbOracleComp.isCostBounded_query_bind (n := 0) fun _ => .pure _ 0
  · exact .pure _ 1

omit [DecidableEq V.Chal] in
private theorem isQueryBounded_bindZkReduction_with {Out : Type} (w : ℕ) (P : VoleActPrims w V)
    (B : SpendReqBinding SCtx Origin D V.Chal) (pol : VerifyPolicy Origin)
    (fin : SpendSignState (voleActTypes V) SCtx Origin D → Bool)
    {A : SpendSignAdversary w (voleActTypes V) SCtx Origin D Out} {q : ℕ}
    (hA : ∀ pp pk, (A pp pk).IsQueryBounded q) (crs : V.CRS) :
    (bindZkReductionWith w P B pol fin A crs).IsQueryBounded q := by
  unfold bindZkReductionWith
  refine ProbOracleComp.isCostBounded_sample_bind fun ck =>
    ProbOracleComp.isCostBounded_sample_bind fun ks => ?_
  have hh : ∀ qry st, (bindZkHandler w P B pol ck crs qry st).IsQueryBounded 1 := by
    intro qry st
    cases qry with
    | spendSign =>
      simp only [bindZkHandler]
      split
      · exact .pure _ 1
      · split
        · split
          · refine OracleComp.IsCostBounded.mono ?_ (le_of_eq (Nat.add_zero 1))
            exact (isQueryBounded_zkPresent w P ck _ _ _ _ _).bind fun op => by
              cases op <;> exact .pure _ 0
          · exact .pure _ 1
        · exact .pure _ 1
    | present =>
      simp only [bindZkHandler]
      split
      · exact .pure _ 1
      · split
        · split
          · refine OracleComp.IsCostBounded.mono ?_ (le_of_eq (Nat.add_zero 1))
            refine (isQueryBounded_zkPresent w P ck _ _ _ _ _).bind fun op => ?_
            cases op with
            | none => exact .pure _ 0
            | some _ =>
              dsimp only; split
              · exact .pure _ 0
              · split
                · refine ProbOracleComp.isCostBounded_sample_bind fun ou => ?_
                  cases ou with
                  | none => exact .pure _ 0
                  | some _ => dsimp only; split <;> exact .pure _ 0
                · exact .pure _ 0
          · exact .pure _ 1
        · exact .pure _ 1
    | _ => exact (ProbOracleComp.IsQueryBounded.sample _).mono (Nat.zero_le 1)
  have hs := ProbOracleComp.simulateState_isQueryBounded (bindZkHandler w P B pol ck crs) hh
    (hA (ck, crs) ks.1) (SpendSignState.empty ks.1 ks.2)
  rw [Nat.one_mul] at hs
  have hb := hs.bind fun z => OracleComp.IsCostBounded.pure (fin z.2) 0
  rwa [Nat.add_zero] at hb

/-- `bindZkReduction` makes at most `q` proving queries when `A` makes at most `q` queries. -/
theorem isQueryBounded_bindZkReduction {Out : Type} (w : ℕ) (P : VoleActPrims w V)
    (B : SpendReqBinding SCtx Origin D V.Chal) (pol : VerifyPolicy Origin)
    {A : SpendSignAdversary w (voleActTypes V) SCtx Origin D Out} {q : ℕ}
    (hA : ∀ pp pk, (A pp pk).IsQueryBounded q) (crs : V.CRS) :
    (bindZkReduction w P B pol A crs).IsQueryBounded q :=
  isQueryBounded_bindZkReduction_with w P B pol (spendChangedBool B) hA crs

/-- `bindComZkReduction` makes at most `q` proving queries when `A` makes at most `q` queries. -/
theorem isQueryBounded_bindComZkReduction {Out : Type} (w : ℕ) (P : VoleActPrims w V)
    (B : SpendReqBinding SCtx Origin D V.Chal) (pol : VerifyPolicy Origin)
    {A : SpendSignAdversary w (voleActTypes V) SCtx Origin D Out} {q : ℕ}
    (hA : ∀ pp pk, (A pp pk).IsQueryBounded q) (crs : V.CRS) :
    (bindComZkReduction w P B pol A crs).IsQueryBounded q :=
  isQueryBounded_bindZkReduction_with w P B pol (spendChangedComBool B) hA crs

/-- `bindPresZkReduction` makes at most `q` proving queries when `A` makes at most `q` queries. -/
theorem isQueryBounded_bindPresZkReduction [DecidableEq V.Pi] {Out : Type} (w : ℕ)
    (P : VoleActPrims w V) (B : SpendReqBinding SCtx Origin D V.Chal) (pol : VerifyPolicy Origin)
    {A : SpendSignAdversary w (voleActTypes V) SCtx Origin D Out} {q : ℕ}
    (hA : ∀ pp pk, (A pp pk).IsQueryBounded q) (crs : V.CRS) :
    (bindPresZkReduction w P B pol A crs).IsQueryBounded q :=
  isQueryBounded_bindZkReduction_with w P B pol (spendChangedPresBool B) hA crs

private theorem run_simulateState_eq {Q Q' ρ α : Type} {spec : Q → Type} {spec' : Q' → Type}
    (h : (q : Q) → StateT ρ (ProbOracleComp spec') (spec q))
    (impl : (q : Q') → ProbComp (spec' q))
    (O : (q : Q) → StateT ρ ProbComp (spec q))
    (hO : ∀ q r, (h q r).run impl = O q r)
    (p : ProbOracleComp spec α) (r : ρ) :
    ((ProbOracleComp.simulateState h p).run r).run impl = (p.runState O).run r := by
  rw [ProbOracleComp.run_simulateState]
  congr 2
  funext q s
  exact hO q s

omit [DecidableEq V.Chal] in
private theorem run_bindZkHandler (w : ℕ) (P : VoleActPrims w V)
    (B : SpendReqBinding SCtx Origin D V.Chal) (pol : VerifyPolicy Origin)
    (ck : V.CK) (crs : V.CRS) (S' : ActScheme w (voleActTypes V))
    (impl : TrueStatement (spendRel w .full P) → ProbComp V.Pi)
    (hpres : ∀ pk ctx chal cred s,
      (zkPresent w P ck pk ctx chal cred s).run impl = S'.present (ck, crs) pk ctx chal cred s)
    (hother : S'.issueReq = (voleAct w .full P).issueReq ∧
      S'.issue = (voleAct w .full P).issue ∧
      S'.finalizeIssue = (voleAct w .full P).finalizeIssue ∧
      S'.verify = (voleAct w .full P).verify ∧
      S'.update = (voleAct w .full P).update ∧
      S'.finalizeUpdate = (voleAct w .full P).finalizeUpdate ∧
      S'.nullifier = (voleAct w .full P).nullifier ∧
      S'.balance = (voleAct w .full P).balance)
    (q : SpendSignQuery w (voleActTypes V) SCtx Origin D)
    (st : SpendSignState (voleActTypes V) SCtx Origin D) :
    (bindZkHandler w P B pol ck crs q st).run impl =
      spendSignOracle S' B pol .honest (ck, crs) q st := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hother
  cases q with
  | spendSign i sctx req params s =>
    simp only [bindZkHandler, spendSignOracle, h7, h8]
    cases pol.checkReq B.bodyHash req params with
    | none => rfl
    | some sb =>
      dsimp only
      rcases st.clients[i]? with _ | _ | ⟨id, ctx, cred⟩ | _ <;> try rfl
      dsimp only
      split_ifs
      · simp only [ProbOracleComp.run_bind, hpres]
        refine bind_congr fun op => ?_
        cases op <;> rfl
      · rfl
  | present i sctx req params s r =>
    simp only [bindZkHandler, spendSignOracle, h4, h5, h6, h7, h8]
    cases pol.checkReq B.bodyHash req params with
    | none => rfl
    | some sb =>
      dsimp only
      rcases st.clients[i]? with _ | _ | ⟨id, ctx, cred⟩ | _ <;> try rfl
      dsimp only
      split_ifs
      · simp only [ProbOracleComp.run_bind, hpres]
        refine bind_congr fun op => ?_
        cases op with
        | none => rfl
        | some psp =>
          dsimp only
          cases (voleAct w .full P).verify (ck, crs) st.sk ctx (B.spendDigest sctx sb) psp.2 with
          | none => rfl
          | some ns =>
            dsimp only
            split_ifs
            · simp only [ProbOracleComp.run_bind, ProbOracleComp.run_sample]
              refine bind_congr fun ou => ?_
              cases ou with
              | none => rfl
              | some u =>
                dsimp only
                cases (voleAct w .full P).finalizeUpdate (ck, crs) st.pk ctx psp.1 u <;> rfl
            · rfl
      · rfl
  | issue | rawIssue | submit | refund | finalize | corruptClient =>
    simp only [bindZkHandler, ProbOracleComp.run_sample, spendSignOracle, h1, h2, h3, h4, h7, h8]

omit [DecidableEq V.Chal] in
private theorem spendSign_le_zk_add_sim {Out : Type} (w : ℕ) (P : VoleActPrims w V)
    (B : SpendReqBinding SCtx Origin D V.Chal) (pol : VerifyPolicy Origin)
    (fin : SpendSignState (voleActTypes V) SCtx Origin D → Bool)
    (A : SpendSignAdversary w (voleActTypes V) SCtx Origin D Out) :
    Pr[spendSignExperiment (voleAct w .full P).toActScheme B pol .honest (fun _ st => fin st) A] ≤
      (zkAdv P.nizk (spendRel w .full P) (bindZkReductionWith w P B pol fin A) : ℝ) +
        Pr[P.com.keyGen >>= fun ck => P.nizk.simSetup >>= fun ct =>
          (spendSignGame (voleActSim w P ct.2) B pol .honest (ck, ct.1)
            (fun _ st => fin st)).run (A (ck, ct.1))] := by
  let R := bindZkReductionWith w P B pol fin A
  have hreal : ProbComp.eval (spendSignExperiment (voleAct w .full P).toActScheme B pol .honest
        (fun _ st => fin st) A) =
      ProbComp.eval ((zkRealGame P.nizk (spendRel w .full P)).run R) := by
    rw [OracleGame.run_of_readOnly (zkRealGame P.nizk (spendRel w .full P))
      (fun crs q => P.nizk.prove crs q.val.1 q.val.2) (fun _ _ => bind_pure_comp _ _)]
    simp only [spendSignExperiment, voleAct, zkRealGame, R, bindZkReductionWith, OracleGame.run,
      spendSignGame, bind_assoc, pure_bind, bind_pure, ProbOracleComp.run_bind,
      ProbOracleComp.run_sample, ProbOracleComp.run_pure, ProbComp.eval_bind]
    rw [PMF.bind_comm]
    refine congrArg _ (funext fun crs => congrArg _ (funext fun ck =>
      congrArg _ (funext fun ks => ?_)))
    have hr := run_simulateState_eq (bindZkHandler w P B pol ck crs)
      (fun q => P.nizk.prove crs q.val.1 q.val.2)
      (spendSignOracle (voleAct w .full P).toActScheme B pol .honest (ck, crs))
      (run_bindZkHandler w P B pol ck crs _ _
        (fun pk ctx chal cred s => by
          simp only [zkPresent, voleAct]
          split_ifs
          · simp [ProbOracleComp.run_bind, ProbOracleComp.run_sample, ProbOracleComp.run_query]
          · rfl)
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
      (A (ck, crs) ks.1) (SpendSignState.empty ks.1 (ks.1, ks.2))
    rw [hr]
    simp only [voleAct]
  have hsim : ProbComp.eval (P.com.keyGen >>= fun ck => P.nizk.simSetup >>= fun ct =>
        (spendSignGame (voleActSim w P ct.2) B pol .honest (ck, ct.1)
          (fun _ st => fin st)).run (A (ck, ct.1))) =
      ProbComp.eval ((zkSimGame P.nizk (spendRel w .full P)).run R) := by
    rw [OracleGame.run_of_readOnly (zkSimGame P.nizk (spendRel w .full P))
      (fun ct q => P.nizk.simProve ct.1 ct.2 q.val.1) (fun _ _ => bind_pure_comp _ _)]
    simp only [zkSimGame, R, bindZkReductionWith, OracleGame.run, spendSignGame, voleActSim,
      voleAct, bind_assoc, pure_bind, bind_pure, ProbOracleComp.run_bind, ProbOracleComp.run_sample,
      ProbOracleComp.run_pure, ProbComp.eval_bind]
    rw [PMF.bind_comm]
    refine congrArg _ (funext fun ct => congrArg _ (funext fun ck =>
      congrArg _ (funext fun ks => ?_)))
    have hr := run_simulateState_eq (bindZkHandler w P B pol ck ct.1)
      (fun q => P.nizk.simProve ct.1 ct.2 q.val.1)
      (spendSignOracle (voleActSim w P ct.2) B pol .honest (ck, ct.1))
      (run_bindZkHandler w P B pol ck ct.1 _ _
        (fun pk ctx chal cred s => by
          simp only [zkPresent, voleActSim]
          split_ifs
          · simp [ProbOracleComp.run_bind, ProbOracleComp.run_sample, ProbOracleComp.run_query]
          · rfl)
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
      (A (ck, ct.1) ks.1) (SpendSignState.empty ks.1 (ks.1, ks.2))
    rw [hr]
    simp only [voleActSim, voleAct]
  unfold zkAdv
  change Pr[spendSignExperiment (voleAct w .full P).toActScheme B pol .honest
      (fun _ st => fin st) A] ≤
    (Adv[(zkRealGame P.nizk (spendRel w .full P)).run R,
      (zkSimGame P.nizk (spendRel w .full P)).run R] : ℝ) + _
  rw [hreal, hsim]
  exact pr_le_adv_add _ _

private theorem actBindAdv_le_zk_add_sim {Out : Type} (w : ℕ) (P : VoleActPrims w V)
    (B : SpendReqBinding SCtx Origin D V.Chal) (pol : VerifyPolicy Origin)
    (A : SpendSignAdversary w (voleActTypes V) SCtx Origin D Out) :
    actBindAdv (voleAct w .full P).toActScheme B pol .honest A ≤
      (zkAdv P.nizk (spendRel w .full P) (bindZkReduction w P B pol A) : ℝ) +
        Pr[P.com.keyGen >>= fun ck => P.nizk.simSetup >>= fun ct =>
          (spendSignGame (voleActSim w P ct.2) B pol .honest (ck, ct.1)
            (fun _ st => spendChangedBool B st)).run (A (ck, ct.1))] :=
  spendSign_le_zk_add_sim w P B pol (spendChangedBool B) A

end ZkHop

/-! ### Step 2: Unified simulated honest-mode oracle (`bindOracleM`) -/

/-- A tag signed by the Moderator during the simulated honest-mode run, with its creation `id`,
committed message, and stored opening. -/
structure BindCert (w : ℕ) (V : VoleActTypes) where
  /-- Creation identifier of the committed Credential. -/
  id : ℕ
  /-- Signed 5-tuple tag. -/
  tag : TagMsg w V
  /-- Committed message `(nf, ctx, t)`. -/
  msg : ComMsg w V
  /-- Stored opening (erased to `default` at the planted index in the hiding hop). -/
  opn : V.Opn

/-- Transcript state of the simulated honest-mode `spendSignGame` (contains no `SSK`, `Trap`, or
`ExtTrap`, so every primitive reduction can keep it directly). -/
structure BindState (w : ℕ) (V : VoleActTypes) (SCtx Origin D : Type) where
  /-- Moderator's public signature key. -/
  pk : V.SPK
  /-- Accepted `(ctx, nf)` pairs. -/
  seen : List (V.Ctx × V.Nf)
  /-- Count of accepted `submit` queries. -/
  subCount : ℕ
  /-- Live honest Client slots (`none` for empty or consumed slots). -/
  clients : List (Option (ℕ × V.Ctx × VCred V))
  /-- All honest Credentials ever held, with creation identifiers. -/
  notes : List (TrackedNote (voleActTypes V))
  /-- Monotonic creation-identifier counter. -/
  nextId : ℕ
  /-- Identifiers of Credentials revealed via `corruptClient`. -/
  revealed : Finset ℕ
  /-- All honest spend-signed requests emitted. -/
  signed : List (SignedSpend (voleActTypes V) SCtx Origin D)
  /-- All accepted spend-signed requests. -/
  accepted : List (AcceptedSpend (voleActTypes V) SCtx Origin D)
  /-- All tags signed by the Moderator, newest first. -/
  certs : List (BindCert w V)
  /-- All statements passed to `simProve`, newest first. -/
  simLog : List (SpendStmt V)
  /-- Recorded `(msg, com)` at the planted creation index, if reached. -/
  planted : Option (ComMsg w V × V.Com)
  /-- Saved opening of the planted commitment (used only by `bindOpenCollReduction`). -/
  plantedOpn : V.Opn

/-- Initial `BindState` for public key `pk`. -/
def BindState.empty {w : ℕ} {V : VoleActTypes} {SCtx Origin D : Type} [Inhabited V.Opn]
    (pk : V.SPK) : BindState w V SCtx Origin D :=
  ⟨pk, [], 0, [], [], 0, ∅, [], [], [], [], none, default⟩

/-- Update `planted` and `plantedOpn` when `plantId = some id`. -/
def BindState.recordPlant {w : ℕ} {V : VoleActTypes} {SCtx Origin D : Type}
    (ρ : BindState w V SCtx Origin D) (plantId : Option ℕ) (id : ℕ)
    (msg : ComMsg w V) (com : V.Com) (oSave : V.Opn) : BindState w V SCtx Origin D :=
  if plantId = some id then { ρ with planted := some (msg, com), plantedOpn := oSave } else ρ

private theorem recordPlant_nextId {w : ℕ} {V : VoleActTypes} {SCtx Origin D : Type}
    (ρ : BindState w V SCtx Origin D) (pid : Option ℕ) (id : ℕ)
    (m : ComMsg w V) (c : V.Com) (o : V.Opn) :
    (ρ.recordPlant pid id m c o).nextId = ρ.nextId := by
  unfold BindState.recordPlant; split_ifs <;> rfl

private theorem recordPlant_certs {w : ℕ} {V : VoleActTypes} {SCtx Origin D : Type}
    (ρ : BindState w V SCtx Origin D) (pid : Option ℕ) (id : ℕ)
    (m : ComMsg w V) (c : V.Com) (o : V.Opn) :
    (ρ.recordPlant pid id m c o).certs = ρ.certs := by
  unfold BindState.recordPlant; split_ifs <;> rfl

private theorem recordPlant_revealed {w : ℕ} {V : VoleActTypes} {SCtx Origin D : Type}
    (ρ : BindState w V SCtx Origin D) (pid : Option ℕ) (id : ℕ)
    (m : ComMsg w V) (c : V.Com) (o : V.Opn) :
    (ρ.recordPlant pid id m c o).revealed = ρ.revealed := by
  unfold BindState.recordPlant; split_ifs <;> rfl

private theorem vcredBal_fold {V : VoleActTypes} (w : ℕ) (cred : VCred V) :
    (if h : cred.t + cred.x < 2 ^ w then (⟨cred.t + cred.x, h⟩ : Balance w)
      else ⟨0, Nat.two_pow_pos w⟩) = vcredBal w cred := rfl

private theorem vcredBal_with_opn {V : VoleActTypes} (w : ℕ) (cred : VCred V) (o : V.Opn) :
    vcredBal w { cred with opn := o } = vcredBal w cred := rfl

private theorem credOk_with_opn {V : VoleActTypes} [Inhabited V.Ctx] (w : ℕ)
    (P : VoleActPrims w V) (pk : V.SPK) (ctx : V.Ctx) (cred : VCred V) (o : V.Opn) (s : ℕ) :
    credOk w .full P pk ctx { cred with opn := o } s ↔ credOk w .full P pk ctx cred s := Iff.rfl

private theorem spendStmt_with_opn {V : VoleActTypes} (ck : V.CK) (pk : V.SPK) (ctx : V.Ctx)
    (chal : V.Chal) (cred : VCred V) (o : V.Opn) (s : ℕ) (c' : V.Com) :
    spendStmt ck pk ctx chal { cred with opn := o } s c' =
      spendStmt ck pk ctx chal cred s c' := rfl

/-- Knobs controlling the hybrid steps over `bindOracleM`. -/
structure BindKnobs where
  /-- Whether honest Clients also check `credOpens` (in addition to `credOk`). -/
  checkOpens : Bool
  /-- Creation identifier whose opening is masked to `default` on `corruptClient`. -/
  maskId : Option ℕ
  /-- Creation identifier recorded in `planted`. -/
  plantId : Option ℕ

/-- Effect hooks of `bindOracleM` in a monad `m`. -/
structure BindOps (w : ℕ) (V : VoleActTypes) (m : Type → Type) where
  /-- Lift a private `ProbComp` sample into `m`. -/
  lift : ∀ {α : Type}, ProbComp α → m α
  /-- Produce `(com, storedOpn, savedPlantOpn)` for creation identifier `id` and message `msg`. -/
  commitAt : ℕ → ComMsg w V → m (V.Com × V.Opn × V.Opn)
  /-- Produce a simulated proof for `stmt`. -/
  simProve : SpendStmt V → m V.Pi
  /-- Sign a 5-tuple tag. -/
  sign : TagMsg w V → m V.Sg

section BindOracle

variable {V : VoleActTypes} {SCtx Origin D : Type}
  [Inhabited V.Ctx] [DecidableEq V.Com] [Fintype V.Nf] [Inhabited V.Nf]
  [Fintype V.Salt] [Nonempty V.Salt] [Inhabited V.Opn]
  [DecidableEq V.Ctx] [DecidableEq V.Nf] [DecidableEq Origin] [DecidableEq D]

/-- Unified monadic simulated honest-mode oracle for `voleAct w .full P`. Instantiating `ops`
yields the simulated game and all five post-ZK reductions (`SE`, `Sig`, `Coll`, `Hide`,
`OpenColl`). -/
noncomputable def bindOracleM {m : Type → Type} [Monad m] (w : ℕ) (P : VoleActPrims w V)
    (B : SpendReqBinding SCtx Origin D V.Chal) (pol : VerifyPolicy Origin)
    (ck : V.CK) (crs : V.CRS) (kn : BindKnobs) (ops : BindOps w V m) :
    (q : SpendSignQuery w (voleActTypes V) SCtx Origin D) →
      StateT (BindState w V SCtx Origin D) m q.Reply
  | .issue ctx c => fun ρ => do
    let id := ρ.nextId
    let ρ := { ρ with nextId := id + 1 }
    let nf ← ops.lift (ProbComp.uniform V.Nf)
    let msg : ComMsg w V := (nf, ctx, ⟨0, Nat.two_pow_pos w⟩)
    let (com, o, oSave) ← ops.commitAt id msg
    let ρ := ρ.recordPlant kn.plantId id msg com oSave
    let salt ← ops.lift (ProbComp.uniform V.Salt)
    let τ : TagMsg w V := (com, salt, true, ctx, c)
    let σ ← ops.sign τ
    let ρ := { ρ with certs := ⟨id, τ, msg, o⟩ :: ρ.certs }
    if P.sig.verify ρ.pk τ σ then
      let cred : VCred V := ⟨nf, 0, o, com, salt, true, c.val, σ⟩
      pure (some (com, (salt, σ)), { ρ with
        clients := ρ.clients ++ [some (id, ctx, cred)]
        notes := ⟨id, ctx, nf, (vcredBal w cred).val⟩ :: ρ.notes })
    else
      pure (some (com, (salt, σ)), { ρ with clients := ρ.clients ++ [none] })
  | .spendSign i sctx req params s => fun ρ =>
    match pol.checkReq B.bodyHash req params with
    | none => pure (none, ρ)
    | some sb =>
      match ρ.clients[i]? with
      | some (some (id, ctx, cred)) =>
        if s ≤ (vcredBal w cred).val then
          if hok : (kn.checkOpens = true → credOpens w .full P ck ctx cred) ∧
              credOk w .full P ρ.pk ctx cred s then do
            let nf' ← ops.lift (ProbComp.uniform V.Nf)
            let o' ← ops.lift P.com.openGen
            let c' := P.com.com ck (nf', ctx, ⟨cred.t + cred.x - s, hok.2.change_lt⟩) o'
            let stmt := spendStmt ck ρ.pk ctx (B.spendDigest sctx sb) cred s c'
            let π ← ops.simProve stmt
            let pres : VPres V := (cred.nf, s, c', π)
            pure (some pres, { ρ with
              clients := ρ.clients.set i none
              simLog := stmt :: ρ.simLog
              signed := ⟨id, ctx, cred.nf, s, sctx, req, params, sb, pres⟩ :: ρ.signed })
          else pure (none, { ρ with clients := ρ.clients.set i none })
        else pure (none, ρ)
      | _ => pure (none, ρ)
  | .present i sctx req params s r => fun ρ =>
    match pol.checkReq B.bodyHash req params with
    | none => pure (none, ρ)
    | some sb =>
      match ρ.clients[i]? with
      | some (some (id, ctx, cred)) =>
        if ((vcredBal w cred).update s r).isSome then
          let id' := ρ.nextId
          let ρ := { ρ with clients := ρ.clients.set i none, nextId := id' + 1 }
          if hok : (kn.checkOpens = true → credOpens w .full P ck ctx cred) ∧
              credOk w .full P ρ.pk ctx cred s then do
            let nf' ← ops.lift (ProbComp.uniform V.Nf)
            let msg' : ComMsg w V := (nf', ctx, ⟨cred.t + cred.x - s, hok.2.change_lt⟩)
            let (c', o', oSave) ← ops.commitAt id' msg'
            let ρ := ρ.recordPlant kn.plantId id' msg' c' oSave
            let stmt := spendStmt ck ρ.pk ctx (B.spendDigest sctx sb) cred s c'
            let π ← ops.simProve stmt
            let pres : VPres V := (cred.nf, s, c', π)
            let ρ := { ρ with
              simLog := stmt :: ρ.simLog
              signed := ⟨id, ctx, cred.nf, s, sctx, req, params, sb, pres⟩ :: ρ.signed }
            if s < 2 ^ w ∧ P.nizk.verify crs stmt π = true then
              if (ctx, cred.nf) ∉ ρ.seen then
                let ρ := { ρ with
                  seen := (ctx, cred.nf) :: ρ.seen
                  accepted := ⟨ctx, cred.nf, s, sctx, req, params, sb, pres, false⟩ :: ρ.accepted }
                if hr : r < 2 ^ w then do
                  let salt ← ops.lift (ProbComp.uniform V.Salt)
                  let τ : TagMsg w V := (c', salt, false, ctx, ⟨r, hr⟩)
                  let σ ← ops.sign τ
                  let ρ := { ρ with certs := ⟨id', τ, msg', o'⟩ :: ρ.certs }
                  if cred.t + cred.x - s + r < 2 ^ w then
                    if P.sig.verify ρ.pk τ σ = true then
                      let cred' : VCred V :=
                        ⟨nf', cred.t + cred.x - s, o', c', salt, false, r, σ⟩
                      pure (some (pres, some (r, salt, σ)), { ρ with
                        clients := ρ.clients.set i (some (id', ctx, cred'))
                        notes := ⟨id', ctx, nf', (vcredBal w cred').val⟩ :: ρ.notes })
                    else pure (some (pres, some (r, salt, σ)), ρ)
                  else pure (some (pres, some (r, salt, σ)), ρ)
                else pure (some (pres, none), ρ)
              else pure (some (pres, none), ρ)
            else pure (some (pres, none), ρ)
          else pure (none, ρ)
        else pure (none, ρ)
      | _ => pure (none, ρ)
  | .submit ctx sctx req params s pres => fun ρ =>
    match pol.checkReq B.bodyHash req params with
    | none => pure (none, ρ)
    | some sb =>
      if pres.2.1 < 2 ^ w ∧
          P.nizk.verify crs
            ⟨ck, ρ.pk, ctx, B.spendDigest sctx sb, pres.1, pres.2.1, pres.2.2.1⟩
            pres.2.2.2 = true then
        if pres.2.1 = s ∧ (ctx, pres.1) ∉ ρ.seen then
          pure (some (pres.1, ρ.subCount), { ρ with
            seen := (ctx, pres.1) :: ρ.seen
            subCount := ρ.subCount + 1
            accepted := ⟨ctx, pres.1, s, sctx, req, params, sb, pres, true⟩ :: ρ.accepted })
        else pure (none, ρ)
      else pure (none, ρ)
  | .corruptClient i => fun ρ =>
    match ρ.clients[i]? with
    | some (some (id, _, cred)) =>
      let out := if kn.maskId = some id then { cred with opn := default } else cred
      pure (some out, { ρ with revealed := insert id ρ.revealed })
    | _ => pure (none, ρ)
  | .rawIssue .. => fun ρ => pure (none, ρ)
  | .refund .. => fun ρ => pure (none, ρ)
  | .finalize .. => fun ρ => pure (false, ρ)

/-- Concrete `ProbComp` commitment hook parameterized by `plantId`, `forgetPlant`, and an optional
message replacement function `altMsg` at `plantId`. -/
def simCommitAt {w : ℕ} (P : VoleActPrims w V) (ck : V.CK) (plantId : Option ℕ)
    (forgetPlant : Bool) (altMsg : Option (ComMsg w V → ComMsg w V))
    (id : ℕ) (msg : ComMsg w V) : ProbComp (V.Com × V.Opn × V.Opn) :=
  P.com.openGen >>= fun o =>
    if plantId = some id then
      let mUse := match altMsg with | none => msg | some f => f msg
      pure (P.com.com ck mUse o, if forgetPlant then default else o, o)
    else pure (P.com.com ck msg o, o, default)

/-- Concrete `ProbComp` hooks for `bindOracleM`. -/
def simOps {w : ℕ} (P : VoleActPrims w V) (ck : V.CK) (crs : V.CRS) (td : V.Trap) (ssk : V.SSK)
    (plantId : Option ℕ) (forgetPlant : Bool)
    (altMsg : Option (ComMsg w V → ComMsg w V)) : BindOps w V ProbComp where
  lift := id
  commitAt := simCommitAt P ck plantId forgetPlant altMsg
  simProve := P.nizk.simProve crs td
  sign := P.sig.sign ssk

/-- Simulated honest-mode `OracleGame` for fixed `(ck, crs, td, keys)` and hybrid knobs. -/
noncomputable def simBindGame {Out : Type} (w : ℕ) (P : VoleActPrims w V)
    (B : SpendReqBinding SCtx Origin D V.Chal) (pol : VerifyPolicy Origin)
    (ck : V.CK) (crs : V.CRS) (td : V.Trap) (keys : V.SPK × V.SSK)
    (kn : BindKnobs) (forgetPlant : Bool) (altMsg : Option (ComMsg w V → ComMsg w V))
    (finish : Out → BindState w V SCtx Origin D → Bool) :
    OracleGame
      (SpendSignQuery.Reply (w := w) (T := voleActTypes V) (SCtx := SCtx) (Origin := Origin)
        (D := D))
      (BindState w V SCtx Origin D) V.SPK Out where
  init := pure (keys.1, BindState.empty keys.1)
  oracle :=
    bindOracleM w P B pol ck crs kn (simOps P ck crs td keys.2 kn.plantId forgetPlant altMsg)
  finish := finish

/-- Quotient view shared by `SpendSignState` and `BindState` (in `.honest`). -/
private structure SimView (V : VoleActTypes) (SCtx Origin D : Type) where
  pk : V.SPK
  seen : List (V.Ctx × V.Nf)
  subCount : ℕ
  clients : List (Option (ℕ × V.Ctx × VCred V))
  notes : List (TrackedNote (voleActTypes V))
  nextId : ℕ
  revealed : Finset ℕ
  signed : List (SignedSpend (voleActTypes V) SCtx Origin D)
  accepted : List (AcceptedSpend (voleActTypes V) SCtx Origin D)

private def slotToLive : SpendClientSlot (voleActTypes V) → Option (ℕ × V.Ctx × VCred V)
  | .live id ctx cred => some (id, ctx, cred)
  | _ => none

private def simViewOfSign (st : SpendSignState (voleActTypes V) SCtx Origin D) :
    SimView V SCtx Origin D :=
  ⟨st.pk, st.ledger.seen, st.subHandles.length, st.clients.map slotToLive, st.notes, st.nextId,
    st.revealed, st.signed, st.accepted⟩

private def simViewOfBind {w : ℕ} (ρ : BindState w V SCtx Origin D) : SimView V SCtx Origin D :=
  ⟨ρ.pk, ρ.seen, ρ.subCount, ρ.clients, ρ.notes, ρ.nextId, ρ.revealed, ρ.signed, ρ.accepted⟩

private def simViewToBind {w : ℕ} (v : SimView V SCtx Origin D) : BindState w V SCtx Origin D :=
  ⟨v.pk, v.seen, v.subCount, v.clients, v.notes, v.nextId, v.revealed, v.signed, v.accepted,
    [], [], none, default⟩

private noncomputable def simViewGame {Out : Type} (w : ℕ) (P : VoleActPrims w V)
    (B : SpendReqBinding SCtx Origin D V.Chal) (pol : VerifyPolicy Origin)
    (ck : V.CK) (crs : V.CRS) (td : V.Trap) (keys : V.SPK × V.SSK) :
    OracleGame
      (SpendSignQuery.Reply (w := w) (T := voleActTypes V) (SCtx := SCtx) (Origin := Origin)
        (D := D))
      (SimView V SCtx Origin D) V.SPK Out where
  init := pure (keys.1, ⟨keys.1, [], 0, [], [], 0, ∅, [], []⟩)
  oracle q := fun v =>
    Prod.map id simViewOfBind <$>
      bindOracleM w P B pol ck crs ⟨true, none, none⟩
        (simOps P ck crs td keys.2 none false none) q (simViewToBind v)
  finish _ _ := false

private theorem map_simViewOfBind_oracle (w : ℕ) (P : VoleActPrims w V)
    (B : SpendReqBinding SCtx Origin D V.Chal) (pol : VerifyPolicy Origin)
    (ck : V.CK) (crs : V.CRS) (td : V.Trap) (ssk : V.SSK)
    (q : SpendSignQuery w (voleActTypes V) SCtx Origin D) (ρ : BindState w V SCtx Origin D) :
    (ProbComp.eval (bindOracleM w P B pol ck crs ⟨true, none, none⟩
        (simOps P ck crs td ssk none false none) q ρ)).map (Prod.map id simViewOfBind) =
      ProbComp.eval (Prod.map id simViewOfBind <$>
        bindOracleM w P B pol ck crs ⟨true, none, none⟩
          (simOps P ck crs td ssk none false none) q (simViewToBind (simViewOfBind ρ))) := by
  rw [ProbComp.eval_map]
  cases q with
  | issue ctx c =>
    simp only [bindOracleM, simOps, simCommitAt, id_eq, BindState.recordPlant, simViewToBind,
      simViewOfBind, reduceCtorEq, ↓reduceIte, bind_assoc, pure_bind, ProbComp.eval_bind,
      PMF.map_bind]
    refine congrArg _ (funext fun _ => congrArg _ (funext fun _ =>
      congrArg _ (funext fun _ => congrArg _ (funext fun _ => ?_))))
    split_ifs <;> simp [PMF.pure_map, simViewOfBind]
  | spendSign i sctx req params s =>
    rw [show simViewToBind (simViewOfBind ρ) =
      ⟨ρ.pk, ρ.seen, ρ.subCount, ρ.clients, ρ.notes, ρ.nextId, ρ.revealed, ρ.signed, ρ.accepted,
        [], [], none, default⟩ from rfl]
    simp only [bindOracleM, simOps, id_eq, true_implies]
    cases pol.checkReq B.bodyHash req params with
    | none => simp [PMF.pure_map, simViewOfBind]
    | some sb =>
      dsimp only
      rcases ρ.clients[i]? with _ | _ | ⟨id, ctx, cred⟩
      · simp [PMF.pure_map, simViewOfBind]
      · simp [PMF.pure_map, simViewOfBind]
      dsimp only
      by_cases hs : s ≤ (vcredBal w cred).val
      · simp only [hs, ↓reduceIte]
        by_cases hok : credOpens w .full P ck ctx cred ∧ credOk w .full P ρ.pk ctx cred s
        · simp only [hok.1, hok.2, and_self, ↓reduceDIte, ProbComp.eval_bind, PMF.map_bind]
          refine congrArg _ (funext fun _ => congrArg _ (funext fun _ =>
            congrArg _ (funext fun _ => by simp [PMF.pure_map, simViewOfBind])))
        · simp only [hok, ↓reduceDIte]; simp [PMF.pure_map, simViewOfBind]
      · simp only [hs, ↓reduceIte]; simp [PMF.pure_map, simViewOfBind]
  | present i sctx req params s r =>
    simp only [bindOracleM, simOps, simCommitAt, id_eq, BindState.recordPlant, simViewToBind,
      simViewOfBind, true_implies, reduceCtorEq, ↓reduceIte]
    cases pol.checkReq B.bodyHash req params with
    | none => simp [PMF.pure_map, simViewOfBind]
    | some sb =>
      dsimp only
      rcases ρ.clients[i]? with _ | _ | ⟨id, ctx, cred⟩
      · simp [PMF.pure_map, simViewOfBind]
      · simp [PMF.pure_map, simViewOfBind]
      dsimp only
      by_cases hupd : ((vcredBal w cred).update s r).isSome = true
      · simp only [hupd, ↓reduceIte]
        by_cases hok : credOpens w .full P ck ctx cred ∧ credOk w .full P ρ.pk ctx cred s
        · simp only [hok.1, hok.2, and_self, ↓reduceDIte, bind_assoc, pure_bind,
            ProbComp.eval_bind, PMF.map_bind]
          refine congrArg _ (funext fun nf' => congrArg _ (funext fun o' =>
            congrArg _ (funext fun π => ?_)))
          by_cases hv : s < 2 ^ w ∧ P.nizk.verify crs
              (spendStmt ck ρ.pk ctx (B.spendDigest sctx sb) cred s
                (P.com.com ck (nf', ctx, ⟨cred.t + cred.x - s, hok.2.change_lt⟩) o')) π = true
          · simp only [hv.1, hv.2, and_self, ↓reduceIte]
            by_cases hfr : (ctx, cred.nf) ∈ ρ.seen
            · simp only [hfr, not_true_eq_false, ↓reduceIte]; simp [PMF.pure_map, simViewOfBind]
            · simp only [hfr, not_false_eq_true, ↓reduceIte]
              by_cases hr : r < 2 ^ w
              · simp only [hr, ↓reduceDIte, ProbComp.eval_bind, PMF.map_bind]
                refine congrArg _ (funext fun salt => congrArg _ (funext fun σ => ?_))
                by_cases hlt : cred.t + cred.x - s + r < 2 ^ w
                · by_cases hvs : P.sig.verify ρ.pk
                      (P.com.com ck (nf', ctx, ⟨cred.t + cred.x - s, hok.2.change_lt⟩) o',
                        salt, false, ctx, ⟨r, hr⟩) σ = true <;>
                    (simp only [hlt, hvs, ↓reduceIte]; simp [PMF.pure_map, simViewOfBind])
                · simp only [hlt, ↓reduceIte]; simp [PMF.pure_map, simViewOfBind]
              · simp only [hr, ↓reduceDIte]; simp [PMF.pure_map, simViewOfBind]
          · simp only [hv, ↓reduceIte]; simp [PMF.pure_map, simViewOfBind]
        · simp only [hok, ↓reduceDIte]; simp [PMF.pure_map, simViewOfBind]
      · simp only [hupd]; simp [PMF.pure_map, simViewOfBind]
  | submit ctx sctx req params s pres =>
    simp only [bindOracleM, simViewToBind, simViewOfBind]
    cases pol.checkReq B.bodyHash req params with
    | none => simp [PMF.pure_map, simViewOfBind]
    | some sb =>
      dsimp only
      by_cases hv : pres.2.1 < 2 ^ w ∧
          P.nizk.verify crs
            ⟨ck, ρ.pk, ctx, B.spendDigest sctx sb, pres.1, pres.2.1, pres.2.2.1⟩
            pres.2.2.2 = true
      · simp only [hv.1, hv.2, and_self, ↓reduceIte]
        by_cases hc : pres.2.1 = s ∧ (ctx, pres.1) ∉ ρ.seen
        · simp only [hc.1, hc.2, not_false_eq_true, and_self, ↓reduceIte]
          simp [PMF.pure_map, simViewOfBind]
        · simp only [hc, ↓reduceIte]; simp [PMF.pure_map, simViewOfBind]
      · simp only [hv, ↓reduceIte]; simp [PMF.pure_map, simViewOfBind]
  | corruptClient i =>
    simp only [bindOracleM, simViewToBind, simViewOfBind]
    rcases ρ.clients[i]? with _ | _ | _ <;> simp [PMF.pure_map, simViewOfBind]
  | rawIssue | refund | finalize =>
    simp [bindOracleM, simViewToBind, simViewOfBind, PMF.pure_map]

private theorem map_simViewOfSign_oracle (w : ℕ) (P : VoleActPrims w V)
    (B : SpendReqBinding SCtx Origin D V.Chal) (pol : VerifyPolicy Origin)
    (ck : V.CK) (crs : V.CRS) (td : V.Trap) (keys : V.SPK × V.SSK)
    (q : SpendSignQuery w (voleActTypes V) SCtx Origin D)
    (st : SpendSignState (voleActTypes V) SCtx Origin D)
    (hsk : st.pk = keys.1 ∧ st.sk = keys) :
    (ProbComp.eval (spendSignOracle (voleActSim w P td) B pol .honest (ck, crs) q st)).map
        (Prod.map id simViewOfSign) =
      ProbComp.eval (Prod.map id simViewOfBind <$>
        bindOracleM w P B pol ck crs ⟨true, none, none⟩
          (simOps P ck crs td keys.2 none false none) q (simViewToBind (simViewOfSign st))) := by
  rw [ProbComp.eval_map]
  obtain ⟨hpk, hsk⟩ := hsk
  cases q with
  | issue ctx c =>
    simp only [spendSignOracle, voleActSim, voleAct, bindOracleM, simOps, simCommitAt, id_eq,
      BindState.recordPlant, simViewToBind, simViewOfSign, hpk, hsk,
      comMsg_full, tagMsg_full, reduceCtorEq, ↓reduceIte, bind_assoc, pure_bind,
      ProbComp.eval_bind, PMF.map_bind]
    refine congrArg _ (funext fun nf => congrArg _ (funext fun o =>
      congrArg _ (funext fun salt => congrArg _ (funext fun σ => ?_))))
    by_cases hv : P.sig.verify keys.1
        (P.com.com ck (nf, ctx, ⟨0, Nat.two_pow_pos w⟩) o, salt, true, ctx, c) σ = true
    · simp only [hv, ↓reduceIte]
      simp [PMF.pure_map, simViewOfSign, simViewOfBind, Ledger.grant, slotToLive, vcredBal]
    · simp only [hv]
      simp [PMF.pure_map, simViewOfSign, simViewOfBind, Ledger.grant, slotToLive]
  | spendSign i sctx req params s =>
    simp only [spendSignOracle, voleActSim, voleAct, bindOracleM, simOps, id_eq, simViewToBind,
      simViewOfSign, hpk, List.getElem?_map, vcredBal_fold, spendOk, true_implies]
    cases pol.checkReq B.bodyHash req params with
    | none => simp [PMF.pure_map, simViewOfSign, simViewOfBind, hpk]
    | some sb =>
      dsimp only
      rcases st.clients[i]? with _ | _ | ⟨id, ctx, cred⟩ | _
      · simp [PMF.pure_map, simViewOfSign, simViewOfBind, hpk]
      · simp [PMF.pure_map, simViewOfSign, simViewOfBind, hpk, slotToLive]
      swap
      · simp [PMF.pure_map, simViewOfSign, simViewOfBind, hpk, slotToLive]
      simp only [Option.map_some, slotToLive]
      by_cases hs : s ≤ (vcredBal w cred).val
      · rw [ite_eq_left hs, ite_eq_left hs]
        by_cases hok : credOpens w .full P ck ctx cred ∧ credOk w .full P keys.1 ctx cred s
        · rw [dite_eq_left hok, dite_eq_left hok]
          simp only [comMsg_full, bind_assoc, pure_bind, ProbComp.eval_bind, PMF.map_bind]
          refine congrArg _ (funext fun _ => congrArg _ (funext fun _ =>
            congrArg _ (funext fun _ => by
              simp [PMF.pure_map, simViewOfSign, simViewOfBind, List.map_set, slotToLive])))
        · rw [dite_eq_right hok, dite_eq_right hok]
          simp [PMF.pure_map, simViewOfSign, simViewOfBind, List.map_set, slotToLive]
      · rw [ite_eq_right hs, ite_eq_right hs]
        simp [PMF.pure_map, simViewOfSign, simViewOfBind, hpk]
  | present i sctx req params s r =>
    simp only [spendSignOracle, voleActSim, voleAct, bindOracleM, simOps, simCommitAt, id_eq,
      BindState.recordPlant, simViewToBind, simViewOfSign, hpk, hsk,
      List.getElem?_map, vcredBal_fold, spendOk, true_implies, reduceCtorEq, ↓reduceIte]
    cases pol.checkReq B.bodyHash req params with
    | none => simp [PMF.pure_map, simViewOfSign, simViewOfBind, hpk]
    | some sb =>
      dsimp only
      rcases st.clients[i]? with _ | _ | ⟨id, ctx, cred⟩ | _
      · simp [PMF.pure_map, simViewOfSign, simViewOfBind, hpk]
      · simp [PMF.pure_map, simViewOfSign, simViewOfBind, hpk, slotToLive]
      swap
      · simp [PMF.pure_map, simViewOfSign, simViewOfBind, hpk, slotToLive]
      simp only [Option.map_some, slotToLive]
      by_cases hupd : ((vcredBal w cred).update s r).isSome = true
      · rw [ite_eq_left hupd, ite_eq_left hupd]
        by_cases hok : credOpens w .full P ck ctx cred ∧ credOk w .full P keys.1 ctx cred s
        · rw [dite_eq_left hok, dite_eq_left hok]
          simp only [comMsg_full, tagMsg_full, spendStmt, bind_assoc, pure_bind, ProbComp.eval_bind,
            PMF.map_bind]
          refine congrArg _ (funext fun nf' => congrArg _ (funext fun o' =>
            congrArg _ (funext fun π => ?_)))
          by_cases hv : s < 2 ^ w ∧ P.nizk.verify crs
              ⟨ck, keys.1, ctx, B.spendDigest sctx sb, cred.nf, s,
                P.com.com ck (nf', ctx, ⟨cred.t + cred.x - s, hok.2.change_lt⟩) o'⟩ π = true
          · rw [ite_eq_left hv, ite_eq_left hv]
            dsimp only
            by_cases hfr : (ctx, cred.nf) ∉ st.ledger.seen
            · rw [ite_eq_left ⟨rfl, hfr⟩, ite_eq_left hfr]
              by_cases hr : r < 2 ^ w
              · rw [dite_eq_left hr, dite_eq_left hr]
                simp only [bind_assoc, pure_bind, ProbComp.eval_bind, PMF.map_bind]
                refine congrArg _ (funext fun salt => congrArg _ (funext fun σ => ?_))
                by_cases hlt : cred.t + cred.x - s + r < 2 ^ w
                · by_cases hvs : P.sig.verify keys.1
                      (P.com.com ck (nf', ctx, ⟨cred.t + cred.x - s, hok.2.change_lt⟩) o',
                        salt, false, ctx, ⟨r, hr⟩) σ = true
                  · simp only [hlt, hvs, ↓reduceDIte, ↓reduceIte]
                    simp [PMF.pure_map, simViewOfSign, simViewOfBind, List.map_set,
                      slotToLive, Ledger.accept, Ledger.refund, vcredBal]
                  · simp only [hlt, hvs, ↓reduceDIte, ↓reduceIte]
                    simp [PMF.pure_map, simViewOfSign, simViewOfBind, List.map_set,
                      slotToLive, Ledger.accept, Ledger.refund]
                · simp only [hlt, ↓reduceDIte, ↓reduceIte]
                  simp [PMF.pure_map, simViewOfSign, simViewOfBind, List.map_set,
                    slotToLive, Ledger.accept, Ledger.refund]
              · rw [dite_eq_right hr, dite_eq_right hr]
                simp [PMF.pure_map, simViewOfSign, simViewOfBind, List.map_set, slotToLive,
                  Ledger.accept]
            · rw [ite_eq_right (fun h => hfr h.2), ite_eq_right hfr]
              simp [PMF.pure_map, simViewOfSign, simViewOfBind, List.map_set, slotToLive]
          · rw [ite_eq_right hv, ite_eq_right hv]
            simp [PMF.pure_map, simViewOfSign, simViewOfBind, List.map_set, slotToLive]
        · rw [dite_eq_right hok, dite_eq_right hok]
          simp [PMF.pure_map, simViewOfSign, simViewOfBind, List.map_set, slotToLive]
      · rw [ite_eq_right hupd, ite_eq_right hupd]
        simp [PMF.pure_map, simViewOfSign, simViewOfBind, hpk]
  | submit ctx sctx req params s pres =>
    simp only [spendSignOracle, voleActSim, voleAct, bindOracleM, simViewToBind, simViewOfSign,
      hpk, hsk]
    cases pol.checkReq B.bodyHash req params with
    | none => simp [PMF.pure_map, simViewOfSign, simViewOfBind, hpk]
    | some sb =>
      dsimp only
      by_cases hv : pres.2.1 < 2 ^ w ∧
          P.nizk.verify crs
            ⟨ck, keys.1, ctx, B.spendDigest sctx sb, pres.1, pres.2.1, pres.2.2.1⟩
            pres.2.2.2 = true
      · rw [ite_eq_left hv, ite_eq_left hv]
        dsimp only
        split_ifs <;> simp [PMF.pure_map, simViewOfSign, simViewOfBind, hpk, Ledger.accept]
      · rw [ite_eq_right hv, ite_eq_right hv]
        simp [PMF.pure_map, simViewOfSign, simViewOfBind, hpk]
  | corruptClient i =>
    simp only [spendSignOracle, bindOracleM, simViewToBind, simViewOfSign, hpk,
      List.getElem?_map, reduceCtorEq, ↓reduceIte]
    rcases st.clients[i]? with _ | _ | _ | _ <;>
      simp [PMF.pure_map, simViewOfSign, simViewOfBind, hpk, slotToLive]
  | rawIssue | refund | finalize =>
    simp [spendSignOracle, bindOracleM, simViewToBind, simViewOfSign, simViewOfBind, hpk,
      PMF.pure_map]

omit [Inhabited V.Ctx] [DecidableEq V.Com] [Fintype V.Nf] [Inhabited V.Nf] [Fintype V.Salt]
    [Nonempty V.Salt] [Inhabited V.Opn] in
private theorem spendSignOracle_preserves_keys {w : ℕ} (S : ActScheme w (voleActTypes V))
    (B : SpendReqBinding SCtx Origin D V.Chal) (pol : VerifyPolicy Origin)
    (pp : V.CK × V.CRS) (keys : V.SPK × V.SSK)
    (q : SpendSignQuery w (voleActTypes V) SCtx Origin D)
    {st : SpendSignState (voleActTypes V) SCtx Origin D}
    (h : st.pk = keys.1 ∧ st.sk = keys) :
    ∀ z ∈ (ProbComp.eval (spendSignOracle S B pol .honest pp q st)).support,
      z.2.pk = keys.1 ∧ z.2.sk = keys := by
  intro z hz
  cases q with
  | issue =>
    simp only [spendSignOracle] at hz
    supp_cases hz with ⟨_, -, o, -, hz⟩
    cases o with
    | none => supp_cases hz; exact h
    | some _ => dsimp only at hz; split at hz <;> supp_cases hz <;> exact h
  | spendSign =>
    simp only [spendSignOracle] at hz
    split at hz
    · supp_cases hz; exact h
    · split at hz
      · split_ifs at hz
        · supp_cases hz with ⟨op, -, hz⟩; cases op <;> supp_cases hz <;> exact h
        · supp_cases hz; exact h
      · supp_cases hz; exact h
  | present =>
    simp only [spendSignOracle] at hz
    split at hz
    · supp_cases hz; exact h
    · split at hz
      · split_ifs at hz
        · supp_cases hz with ⟨op, -, hz⟩
          cases op with
          | none => supp_cases hz; exact h
          | some _ =>
            dsimp only at hz; split at hz
            · supp_cases hz; exact h
            · split_ifs at hz
              · supp_cases hz with ⟨ou, -, hz⟩
                cases ou with
                | none => supp_cases hz; exact h
                | some _ => dsimp only at hz; split at hz <;> supp_cases hz <;> exact h
              · supp_cases hz; exact h
        · supp_cases hz; exact h
      · supp_cases hz; exact h
  | submit =>
    simp only [spendSignOracle] at hz
    repeat' split at hz
    all_goals (supp_cases hz; exact h)
  | corruptClient _ =>
    simp only [spendSignOracle] at hz
    split at hz <;> supp_cases hz <;> exact h
  | rawIssue | refund | finalize =>
    simp only [spendSignOracle] at hz; supp_cases hz; exact h

/-- `spendSignGame (voleActSim w P td)` equals `simBindGame` (averaged over `P.sig.keyGen`) on
any predicate factoring through `SimView`. -/
private theorem eval_voleActSim_eq_simBindGame_with {Out : Type} (w : ℕ)
    (P : VoleActPrims w V) (B : SpendReqBinding SCtx Origin D V.Chal) (pol : VerifyPolicy Origin)
    (ck : V.CK) (crs : V.CRS) (td : V.Trap)
    (finV : SimView V SCtx Origin D → Bool)
    (A : V.SPK → ProbOracleComp
      (SpendSignQuery.Reply (w := w) (T := voleActTypes V) (SCtx := SCtx) (Origin := Origin)
        (D := D)) Out) :
    ProbComp.eval ((spendSignGame (voleActSim w P td) B pol .honest (ck, crs)
        (fun _ st => finV (simViewOfSign st))).run A) =
      ProbComp.eval (P.sig.keyGen >>= fun keys =>
        (simBindGame w P B pol ck crs td keys ⟨true, none, none⟩ false none
          (fun _ ρ => finV (simViewOfBind ρ))).run A) := by
  simp only [OracleGame.run, spendSignGame, simBindGame, voleActSim, voleAct, bind_assoc,
    pure_bind, ProbComp.eval_bind]
  refine congrArg _ (funext fun keys => ?_)
  let G₀ : OracleGame _ (SpendSignState (voleActTypes V) SCtx Origin D) V.SPK Out :=
    { init := pure (keys.1, SpendSignState.empty keys.1 (keys.1, keys.2))
      oracle := spendSignOracle (voleActSim w P td) B pol .honest (ck, crs)
      finish := fun _ st => finV (simViewOfSign st) }
  let G₁ := simBindGame (Out := Out) w P B pol ck crs td keys ⟨true, none, none⟩ false none
    (fun _ ρ => finV (simViewOfBind ρ))
  have hl₀ := OracleGame.law_map_of_represent_of_invariant G₀
    (simViewGame w P B pol ck crs td keys) simViewOfSign
    (fun st => st.pk = keys.1 ∧ st.sk = keys)
    (by simp [G₀, simViewGame, SpendSignState.empty, Ledger.empty, simViewOfSign, PMF.pure_map])
    (fun ps hps => by
      simp only [G₀, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hps
      subst hps; exact ⟨rfl, rfl⟩)
    (fun q st hs => ⟨map_simViewOfSign_oracle w P B pol ck crs td keys q st hs,
      spendSignOracle_preserves_keys _ B pol (ck, crs) keys q hs⟩) A
  have hl₁ := OracleGame.law_map_of_represent G₁
    (simViewGame w P B pol ck crs td keys) simViewOfBind
    (by simp [G₁, simBindGame, simViewGame, BindState.empty, simViewOfBind, PMF.pure_map])
    (fun q ρ => map_simViewOfBind_oracle w P B pol ck crs td keys.2 q ρ) A
  have hfin : (G₀.law A).map (fun z => G₀.finish z.1 z.2) =
      (G₁.law A).map (fun z => G₁.finish z.1 z.2) := by
    let fv : Out × SimView V SCtx Origin D → Bool := fun z => finV z.2
    calc (G₀.law A).map (fun z => G₀.finish z.1 z.2)
        = ((G₀.law A).map (Prod.map id simViewOfSign)).map fv := by
          rw [PMF.map_comp]; rfl
      _ = ((G₁.law A).map (Prod.map id simViewOfBind)).map fv := by rw [hl₀, hl₁]
      _ = (G₁.law A).map (fun z => G₁.finish z.1 z.2) := by
          rw [PMF.map_comp]; rfl
  have he₀ := OracleGame.eval_run G₀ A
  have he₁ := OracleGame.eval_run G₁ A
  simp only [OracleGame.run, G₀, pure_bind, ProbComp.eval_bind] at he₀
  simp only [OracleGame.run, G₁, simBindGame, pure_bind, ProbComp.eval_bind] at he₁
  exact he₀.trans (hfin.trans he₁.symm)

/-- `spendSignGame (voleActSim w P td)` equals `simBindGame` (averaged over `P.sig.keyGen`) on
`SpendChanged`. -/
private theorem eval_voleActSim_eq_simBindGame [DecidableEq V.Chal] {Out : Type} (w : ℕ)
    (P : VoleActPrims w V) (B : SpendReqBinding SCtx Origin D V.Chal) (pol : VerifyPolicy Origin)
    (ck : V.CK) (crs : V.CRS) (td : V.Trap)
    (A : V.SPK → ProbOracleComp
      (SpendSignQuery.Reply (w := w) (T := voleActTypes V) (SCtx := SCtx) (Origin := Origin)
        (D := D)) Out) :
    ProbComp.eval ((spendSignGame (voleActSim w P td) B pol .honest (ck, crs)
        (fun _ st => decide (SpendChanged B st))).run A) =
      ProbComp.eval (P.sig.keyGen >>= fun keys =>
        (simBindGame w P B pol ck crs td keys ⟨true, none, none⟩ false none
          (fun _ ρ => decide (∃ a ∈ ρ.accepted,
            bindChangedAt B ρ.notes ρ.revealed ρ.signed a))).run A) := by
  have heq : (fun (_ : Out) (st : SpendSignState (voleActTypes V) SCtx Origin D) =>
      spendChangedBool B st) =
    (fun (_ : Out) (st : SpendSignState (voleActTypes V) SCtx Origin D) =>
      decide (∃ a ∈ (simViewOfSign st).accepted,
        bindChangedAt B (simViewOfSign st).notes (simViewOfSign st).revealed
          (simViewOfSign st).signed a)) := by
    funext _ st
    exact decide_eq_decide.mpr (by
      simp only [SpendChanged, SpendChangedAt, UnrevealedHonestNf, bindChangedAt, bindUnrevealed,
        simViewOfSign])
  change ProbComp.eval ((spendSignGame (voleActSim w P td) B pol .honest (ck, crs)
      (fun _ st => spendChangedBool B st)).run A) = _
  rw [heq]
  exact eval_voleActSim_eq_simBindGame_with w P B pol ck crs td
    (fun v => decide (∃ a ∈ v.accepted, bindChangedAt B v.notes v.revealed v.signed a)) A

/-! ### Step 3: Invariants and four-way event decomposition on `BindState` -/

/-- Invariant of `simBindGame` at `⟨true, none, none⟩`, `forgetPlant = false`, `altMsg = none`. -/
private structure BindInv (w : ℕ) (P : VoleActPrims w V)
    (B : SpendReqBinding SCtx Origin D V.Chal) (ck : V.CK) (crs : V.CRS) (pk : V.SPK)
    (ρ : BindState w V SCtx Origin D) : Prop where
  pk_eq : ρ.pk = pk
  live_ok : ∀ id ctx cred, some (id, ctx, cred) ∈ ρ.clients →
    cred.t + cred.x < 2 ^ w ∧ credOpens w .full P ck ctx cred
  certs_ok : ∀ c ∈ ρ.certs,
    c.id < ρ.nextId ∧ P.com.com ck c.msg c.opn = c.tag.1 ∧
      ∃ n ∈ ρ.notes, n.id = c.id ∧ n.ctx = c.msg.2.1 ∧ n.nf = c.msg.1
  simLog_ok : ∀ x ∈ ρ.simLog,
    ∃ e ∈ ρ.signed, x.ctx = e.ctx ∧ x.nf = e.nf ∧
      x.chal = B.spendDigest e.sctx e.sb ∧ x.s = e.s ∧ x.com' = e.pres.2.2.1
  acc_ok : ∀ a ∈ ρ.accepted,
    P.nizk.verify crs (acceptedStmt ck pk B a) a.pres.2.2.2 = true
  signed_pres_ok : ∀ e ∈ ρ.signed, e.pres.1 = e.nf ∧ e.pres.2.1 = e.s
  acc_pres_ok : ∀ a ∈ ρ.accepted, a.pres.1 = a.nf ∧ a.pres.2.1 = a.s

private theorem bindInv_step_present {w : ℕ} {P : VoleActPrims w V} (hsig : P.sig.Correct)
    (B : SpendReqBinding SCtx Origin D V.Chal) (pol : VerifyPolicy Origin)
    (ck : V.CK) (crs : V.CRS) (td : V.Trap) {keys : V.SPK × V.SSK}
    (hkeys : keys ∈ (ProbComp.eval P.sig.keyGen).support)
    (i : ℕ) (sctx : SCtx) (req : HttpRequest Origin D) (params : SignatureParams) (s r : ℕ)
    {ρ : BindState w V SCtx Origin D} (h : BindInv w P B ck crs keys.1 ρ) :
    ∀ z ∈ (ProbComp.eval (bindOracleM w P B pol ck crs ⟨true, none, none⟩
      (simOps P ck crs td keys.2 none false none) (.present i sctx req params s r) ρ)).support,
      BindInv w P B ck crs keys.1 z.2 := by
  intro z hz
  simp only [bindOracleM, simOps, simCommitAt, id_eq, BindState.recordPlant, reduceCtorEq,
    ↓reduceIte] at hz
  cases hchk : pol.checkReq B.bodyHash req params with
  | none => simp only [hchk] at hz; supp_cases hz; exact h
  | some sb =>
    simp only [hchk] at hz
    rcases hci : ρ.clients[i]? with _ | _ | ⟨id, ctx, cred⟩
    · simp only [hci] at hz; supp_cases hz; exact h
    · simp only [hci] at hz; supp_cases hz; exact h
    · simp only [hci] at hz
      have ⟨hbal, _⟩ := h.live_ok id ctx cred (List.mem_of_getElem? hci)
      have hlive0 : ∀ id' c' cr', some (id', c', cr') ∈ ρ.clients.set i none →
          cr'.t + cr'.x < 2 ^ w ∧ credOpens w .full P ck c' cr' := by
        intro id' c' cr' hm
        rcases List.mem_or_eq_of_mem_set hm with hm | he
        · exact h.live_ok id' c' cr' hm
        · cases he
      have hcerts0 : ∀ c ∈ ρ.certs, c.id < ρ.nextId + 1 ∧ P.com.com ck c.msg c.opn = c.tag.1 ∧
          ∃ n ∈ ρ.notes, n.id = c.id ∧ n.ctx = c.msg.2.1 ∧ n.nf = c.msg.1 := fun c hc =>
        let ⟨h1, h2, h3⟩ := h.certs_ok c hc
        ⟨Nat.lt_succ_of_lt h1, h2, h3⟩
      split at hz
      · rename_i hupd
        split at hz
        · rename_i hok
          simp only [bind_assoc, pure_bind] at hz
          supp_cases hz with ⟨nf', o', -, π, -, hz⟩
          let c' := P.com.com ck (nf', ctx, ⟨cred.t + cred.x - s, hok.2.change_lt⟩) o'
          let stmt := spendStmt ck ρ.pk ctx (B.spendDigest sctx sb) cred s c'
          let pres : VPres V := (cred.nf, s, c', π)
          let e : SignedSpend (voleActTypes V) SCtx Origin D :=
            ⟨id, ctx, cred.nf, s, sctx, req, params, sb, pres⟩
          have hsim' : ∀ x ∈ stmt :: ρ.simLog, ∃ e' ∈ e :: ρ.signed,
              x.ctx = e'.ctx ∧ x.nf = e'.nf ∧
                x.chal = B.spendDigest e'.sctx e'.sb ∧ x.s = e'.s ∧ x.com' = e'.pres.2.2.1 := by
            intro x hx
            rcases List.mem_cons.mp hx with rfl | hx
            · exact ⟨e, List.mem_cons_self, rfl, rfl, rfl, rfl, rfl⟩
            · obtain ⟨e', he', hx'⟩ := h.simLog_ok x hx
              exact ⟨e', List.mem_cons_of_mem _ he', hx'⟩
          have hsp' : ∀ e' ∈ e :: ρ.signed, e'.pres.1 = e'.nf ∧ e'.pres.2.1 = e'.s := by
            intro e' he'
            rcases List.mem_cons.mp he' with rfl | he'
            · exact ⟨rfl, rfl⟩
            · exact h.signed_pres_ok e' he'
          split at hz
          · rename_i hv
            split at hz
            · split at hz
              · rename_i hr
                let a : AcceptedSpend (voleActTypes V) SCtx Origin D :=
                  ⟨ctx, cred.nf, s, sctx, req, params, sb, pres, false⟩
                have hacc' : ∀ x ∈ a :: ρ.accepted,
                    P.nizk.verify crs (acceptedStmt ck keys.1 B x) x.pres.2.2.2 = true := by
                  intro x hx
                  rcases List.mem_cons.mp hx with rfl | hx
                  · simpa only [acceptedStmt, a, pres, stmt, spendStmt, h.pk_eq] using hv.2
                  · exact h.acc_ok x hx
                have hap' : ∀ x ∈ a :: ρ.accepted, x.pres.1 = x.nf ∧ x.pres.2.1 = x.s := by
                  intro x hx
                  rcases List.mem_cons.mp hx with rfl | hx
                  · exact ⟨rfl, rfl⟩
                  · exact h.acc_pres_ok x hx
                supp_cases hz with ⟨salt, σ, hσ, hz⟩
                obtain ⟨b', hb'⟩ := Option.isSome_iff_exists.mp hupd
                have hlt' : cred.t + cred.x - s + r < 2 ^ w := by
                  have := (Balance.update_eq_some_iff.mp hb').2.1
                  simpa only [vcredBal, dite_eq_left hbal] using this
                have hchg : cred.t + cred.x - s < 2 ^ w := hok.2.change_lt
                have hvsig : P.sig.verify ρ.pk
                    (P.com.com ck (nf', ctx, ⟨cred.t + cred.x - s, hchg⟩) o',
                      salt, false, ctx, ⟨r, hr⟩) σ = true := by
                  rw [h.pk_eq]; exact hsig keys hkeys _ σ hσ
                simp only [hlt', hvsig, ↓reduceIte] at hz
                supp_cases hz
                refine ⟨h.pk_eq, fun id' c'' cr' hm => ?_, fun c hc => ?_, hsim', hacc', hsp',
                  hap'⟩
                · rcases List.mem_or_eq_of_mem_set hm with hm | he
                  · exact hlive0 id' c'' cr' hm
                  · cases he
                    exact ⟨hlt', hok.2.change_lt, rfl⟩
                · rcases List.mem_cons.mp hc with rfl | hc
                  · exact ⟨Nat.lt_succ_self _, rfl, _, List.mem_cons_self, rfl, rfl, rfl⟩
                  · obtain ⟨h1, h2, n, hn, hn'⟩ := hcerts0 c hc
                    exact ⟨h1, h2, n, List.mem_cons_of_mem _ hn, hn'⟩
              · supp_cases hz
                refine ⟨h.pk_eq, hlive0, hcerts0, hsim', fun x hx => ?_, hsp', fun x hx => ?_⟩
                · rcases List.mem_cons.mp hx with rfl | hx
                  · simpa only [acceptedStmt, stmt, spendStmt, h.pk_eq] using hv.2
                  · exact h.acc_ok x hx
                · rcases List.mem_cons.mp hx with rfl | hx
                  · exact ⟨rfl, rfl⟩
                  · exact h.acc_pres_ok x hx
            · supp_cases hz
              exact ⟨h.pk_eq, hlive0, hcerts0, hsim', h.acc_ok, hsp', h.acc_pres_ok⟩
          · supp_cases hz
            exact ⟨h.pk_eq, hlive0, hcerts0, hsim', h.acc_ok, hsp', h.acc_pres_ok⟩
        · supp_cases hz
          exact ⟨h.pk_eq, hlive0, hcerts0, h.simLog_ok, h.acc_ok, h.signed_pres_ok, h.acc_pres_ok⟩
      · supp_cases hz; exact h

private theorem bindInv_step {w : ℕ} {P : VoleActPrims w V} (hsig : P.sig.Correct)
    (B : SpendReqBinding SCtx Origin D V.Chal) (pol : VerifyPolicy Origin)
    (ck : V.CK) (crs : V.CRS) (td : V.Trap) {keys : V.SPK × V.SSK}
    (hkeys : keys ∈ (ProbComp.eval P.sig.keyGen).support)
    (q : SpendSignQuery w (voleActTypes V) SCtx Origin D)
    {ρ : BindState w V SCtx Origin D} (h : BindInv w P B ck crs keys.1 ρ) :
    ∀ z ∈ (ProbComp.eval (bindOracleM w P B pol ck crs ⟨true, none, none⟩
      (simOps P ck crs td keys.2 none false none) q ρ)).support,
      BindInv w P B ck crs keys.1 z.2 := by
  cases q with
  | issue ctx c =>
    intro z hz
    simp only [bindOracleM, simOps, simCommitAt, id_eq, BindState.recordPlant, reduceCtorEq,
      ↓reduceIte, bind_assoc, pure_bind] at hz
    supp_cases hz with ⟨nf, o, -, salt, σ, hσ, hz⟩
    have hvsig : P.sig.verify ρ.pk
        (P.com.com ck (nf, ctx, ⟨0, Nat.two_pow_pos w⟩) o, salt, true, ctx, c) σ = true := by
      rw [h.pk_eq]; exact hsig keys hkeys _ σ hσ
    simp only [hvsig, ↓reduceIte] at hz
    supp_cases hz
    refine ⟨h.pk_eq, fun id' c' cr' hm => ?_, fun ct hct => ?_, h.simLog_ok, h.acc_ok,
      h.signed_pres_ok, h.acc_pres_ok⟩
    · rcases List.mem_append.mp hm with hm | hm
      · exact h.live_ok id' c' cr' hm
      · simp only [List.mem_singleton, Option.some.injEq, Prod.mk.injEq] at hm
        obtain ⟨rfl, rfl, rfl⟩ := hm
        exact ⟨by simp, Nat.two_pow_pos w, rfl⟩
    · rcases List.mem_cons.mp hct with rfl | hct
      · exact ⟨Nat.lt_succ_self _, rfl, _, List.mem_cons_self, rfl, rfl, rfl⟩
      · obtain ⟨h1, h2, n, hn, hn'⟩ := h.certs_ok ct hct
        exact ⟨Nat.lt_succ_of_lt h1, h2, n, List.mem_cons_of_mem _ hn, hn'⟩
  | spendSign i sctx req params s =>
    intro z hz
    simp only [bindOracleM, simOps, id_eq] at hz
    cases hchk : pol.checkReq B.bodyHash req params with
    | none => simp only [hchk] at hz; supp_cases hz; exact h
    | some sb =>
      simp only [hchk] at hz
      rcases hci : ρ.clients[i]? with _ | _ | ⟨id, ctx, cred⟩
      · simp only [hci] at hz; supp_cases hz; exact h
      · simp only [hci] at hz; supp_cases hz; exact h
      · simp only [hci] at hz
        have hlive0 : ∀ id' c' cr', some (id', c', cr') ∈ ρ.clients.set i none →
            cr'.t + cr'.x < 2 ^ w ∧ credOpens w .full P ck c' cr' := by
          intro id' c' cr' hm
          rcases List.mem_or_eq_of_mem_set hm with hm | he
          · exact h.live_ok id' c' cr' hm
          · cases he
        split_ifs at hz with hs hok
        · supp_cases hz with ⟨nf', o', -, π, -, rfl⟩
          refine ⟨h.pk_eq, hlive0, h.certs_ok, fun x hx => ?_, h.acc_ok, fun e' he' => ?_,
            h.acc_pres_ok⟩
          · rcases List.mem_cons.mp hx with rfl | hx
            · exact ⟨_, List.mem_cons_self, rfl, rfl, rfl, rfl, rfl⟩
            · obtain ⟨e', he', hx'⟩ := h.simLog_ok x hx
              exact ⟨e', List.mem_cons_of_mem _ he', hx'⟩
          · rcases List.mem_cons.mp he' with rfl | he'
            · exact ⟨rfl, rfl⟩
            · exact h.signed_pres_ok e' he'
        · supp_cases hz
          exact ⟨h.pk_eq, hlive0, h.certs_ok, h.simLog_ok, h.acc_ok, h.signed_pres_ok,
            h.acc_pres_ok⟩
        · supp_cases hz; exact h
  | present i sctx req params s r =>
    exact bindInv_step_present hsig B pol ck crs td hkeys i sctx req params s r h
  | submit ctx sctx req params s pres =>
    intro z hz
    simp only [bindOracleM] at hz
    cases hchk : pol.checkReq B.bodyHash req params with
    | none => simp only [hchk] at hz; supp_cases hz; exact h
    | some sb =>
      simp only [hchk] at hz
      split_ifs at hz with hv hc
      · supp_cases hz
        refine ⟨h.pk_eq, h.live_ok, h.certs_ok, h.simLog_ok, fun x hx => ?_, h.signed_pres_ok,
          fun x hx => ?_⟩
        · rcases List.mem_cons.mp hx with rfl | hx
          · simpa only [acceptedStmt, ← hc.1, h.pk_eq] using hv.2
          · exact h.acc_ok x hx
        · rcases List.mem_cons.mp hx with rfl | hx
          · exact ⟨rfl, hc.1⟩
          · exact h.acc_pres_ok x hx
      · supp_cases hz; exact h
      · supp_cases hz; exact h
  | corruptClient i =>
    intro z hz
    simp only [bindOracleM] at hz
    split at hz <;> supp_cases hz
    · exact ⟨h.pk_eq, h.live_ok, h.certs_ok, h.simLog_ok, h.acc_ok, h.signed_pres_ok,
        h.acc_pres_ok⟩
    · exact h
  | rawIssue | refund | finalize =>
    intro z hz; simp only [bindOracleM] at hz; supp_cases hz; exact h

private theorem bindOracle_nextId_le_cost (w : ℕ) (P : VoleActPrims w V)
    (B : SpendReqBinding SCtx Origin D V.Chal) (pol : VerifyPolicy Origin)
    (ck : V.CK) (crs : V.CRS) (td : V.Trap) (ssk : V.SSK)
    (kn : BindKnobs) (fp : Bool) (alt : Option (ComMsg w V → ComMsg w V))
    (q : SpendSignQuery w (voleActTypes V) SCtx Origin D) (ρ : BindState w V SCtx Origin D) :
    ∀ z ∈ (ProbComp.eval (bindOracleM w P B pol ck crs kn
      (simOps P ck crs td ssk kn.plantId fp alt) q ρ)).support,
      z.2.nextId ≤ ρ.nextId + spendNoteCreateCost q := by
  intro z hz
  cases q with
  | issue =>
    simp only [bindOracleM, simOps, id_eq, spendNoteCreateCost] at hz ⊢
    supp_cases hz with ⟨_, _, -, _, _, -, hz⟩
    split at hz <;> supp_cases hz <;> simp [recordPlant_nextId]
  | spendSign =>
    simp only [bindOracleM, simOps, id_eq, spendNoteCreateCost, Nat.add_zero] at hz ⊢
    split at hz
    · supp_cases hz; exact le_rfl
    · split at hz
      · split_ifs at hz
        · supp_cases hz with ⟨_, _, -, _, -, rfl⟩; exact le_rfl
        · supp_cases hz; exact le_rfl
        · supp_cases hz; exact le_rfl
      · supp_cases hz; exact le_rfl
  | present =>
    simp only [bindOracleM, simOps, id_eq, spendNoteCreateCost] at hz ⊢
    split at hz
    · supp_cases hz; exact Nat.le_succ _
    · split at hz
      · split at hz
        · split at hz
          · supp_cases hz with ⟨_, _, -, _, -, hz⟩
            split at hz
            · split at hz
              · split at hz
                · supp_cases hz with ⟨_, _, -, hz⟩
                  split at hz
                  · split at hz <;> supp_cases hz <;> simp [recordPlant_nextId]
                  · supp_cases hz; simp [recordPlant_nextId]
                · supp_cases hz; simp [recordPlant_nextId]
              · supp_cases hz; simp [recordPlant_nextId]
            · supp_cases hz; simp [recordPlant_nextId]
          · supp_cases hz; exact le_rfl
        · supp_cases hz; exact Nat.le_succ _
      · supp_cases hz; exact Nat.le_succ _
  | submit =>
    simp only [bindOracleM, spendNoteCreateCost, Nat.add_zero] at hz ⊢
    repeat' split at hz
    all_goals (supp_cases hz; exact le_rfl)
  | corruptClient _ =>
    simp only [bindOracleM, spendNoteCreateCost, Nat.add_zero] at hz ⊢
    split at hz <;> supp_cases hz <;> exact le_rfl
  | rawIssue | refund | finalize =>
    simp only [bindOracleM] at hz; supp_cases hz; exact Nat.le_add_right _ _

private theorem bindOracle_nextId_le (w : ℕ) (P : VoleActPrims w V)
    (B : SpendReqBinding SCtx Origin D V.Chal) (pol : VerifyPolicy Origin)
    (ck : V.CK) (crs : V.CRS) (td : V.Trap) (ssk : V.SSK)
    (kn : BindKnobs) (fp : Bool) (alt : Option (ComMsg w V → ComMsg w V))
    (q : SpendSignQuery w (voleActTypes V) SCtx Origin D) (ρ : BindState w V SCtx Origin D) :
    ∀ z ∈ (ProbComp.eval (bindOracleM w P B pol ck crs kn
      (simOps P ck crs td ssk kn.plantId fp alt) q ρ)).support,
      z.2.nextId ≤ ρ.nextId + 1 := by
  intro z hz
  cases q with
  | issue =>
    simp only [bindOracleM, simOps, id_eq] at hz
    supp_cases hz with ⟨_, _, -, _, _, -, hz⟩
    split at hz <;> supp_cases hz <;> simp [recordPlant_nextId]
  | spendSign =>
    simp only [bindOracleM, simOps, id_eq] at hz
    split at hz
    · supp_cases hz; exact Nat.le_succ _
    · split at hz
      · split_ifs at hz
        · supp_cases hz with ⟨_, _, -, _, -, rfl⟩; exact Nat.le_succ _
        · supp_cases hz; exact Nat.le_succ _
        · supp_cases hz; exact Nat.le_succ _
      · supp_cases hz; exact Nat.le_succ _
  | present =>
    simp only [bindOracleM, simOps, id_eq] at hz
    split at hz
    · supp_cases hz; exact Nat.le_succ _
    · split at hz
      · split at hz
        · split at hz
          · supp_cases hz with ⟨_, _, -, _, -, hz⟩
            split at hz
            · split at hz
              · split at hz
                · supp_cases hz with ⟨_, _, -, hz⟩
                  split at hz
                  · split at hz <;> supp_cases hz <;> simp [recordPlant_nextId]
                  · supp_cases hz; simp [recordPlant_nextId]
                · supp_cases hz; simp [recordPlant_nextId]
              · supp_cases hz; simp [recordPlant_nextId]
            · supp_cases hz; simp [recordPlant_nextId]
          · supp_cases hz; exact le_rfl
        · supp_cases hz; exact Nat.le_succ _
      · supp_cases hz; exact Nat.le_succ _
  | submit =>
    simp only [bindOracleM] at hz
    repeat' split at hz
    all_goals (supp_cases hz; exact Nat.le_succ _)
  | corruptClient _ =>
    simp only [bindOracleM] at hz
    split at hz <;> supp_cases hz <;> exact Nat.le_succ _
  | rawIssue | refund | finalize =>
    simp only [bindOracleM] at hz; supp_cases hz; exact Nat.le_succ _

section Events

variable [DecidableEq V.Chal] {ExtTrap : Type}

/-- Boolean predicate for `bindChangedAt`. -/
def bindChangedPred (B : SpendReqBinding SCtx Origin D V.Chal)
    (notes : List (TrackedNote (voleActTypes V))) (rev : Finset ℕ)
    (signed : List (SignedSpend (voleActTypes V) SCtx Origin D))
    (a : AcceptedSpend (voleActTypes V) SCtx Origin D) : Bool :=
  decide (bindChangedAt B notes rev signed a)

/-- Boolean predicate for `bindChangedComAt voleActPresCom`. -/
def bindChangedComPred (B : SpendReqBinding SCtx Origin D V.Chal)
    (notes : List (TrackedNote (voleActTypes V))) (rev : Finset ℕ)
    (signed : List (SignedSpend (voleActTypes V) SCtx Origin D))
    (a : AcceptedSpend (voleActTypes V) SCtx Origin D) : Bool :=
  decide (bindChangedComAt voleActPresCom B notes rev signed a)

/-- Boolean predicate for `bindChangedPresAt`. -/
def bindChangedPresPred [DecidableEq V.Pi] (B : SpendReqBinding SCtx Origin D V.Chal)
    (notes : List (TrackedNote (voleActTypes V))) (rev : Finset ℕ)
    (signed : List (SignedSpend (voleActTypes V) SCtx Origin D))
    (a : AcceptedSpend (voleActTypes V) SCtx Origin D) : Bool :=
  decide (bindChangedPresAt B notes rev signed a)

/-- Generic first accepted spend satisfying a transcript-level predicate `pred`. -/
def BindState.firstChangedWith {w : ℕ}
    (pred : List (TrackedNote (voleActTypes V)) → Finset ℕ →
      List (SignedSpend (voleActTypes V) SCtx Origin D) →
      AcceptedSpend (voleActTypes V) SCtx Origin D → Bool)
    (ρ : BindState w V SCtx Origin D) :
    Option (AcceptedSpend (voleActTypes V) SCtx Origin D) :=
  ρ.accepted.find? fun a => pred ρ.notes ρ.revealed ρ.signed a

/-- Generic candidate `(stmt, π)` for `firstChangedWith pred`. -/
def BindState.seCandidateWith {w : ℕ} (ck : V.CK) (B : SpendReqBinding SCtx Origin D V.Chal)
    (pred : List (TrackedNote (voleActTypes V)) → Finset ℕ →
      List (SignedSpend (voleActTypes V) SCtx Origin D) →
      AcceptedSpend (voleActTypes V) SCtx Origin D → Bool)
    (ρ : BindState w V SCtx Origin D) : Option (SpendStmt V × V.Pi) :=
  (ρ.firstChangedWith pred).map fun a => (acceptedStmt ck ρ.pk B a, a.pres.2.2.2)

/-- Generic witness extraction for `firstChangedWith pred`. -/
def BindState.extractFirstWith (w : ℕ) (P : VoleActPrims w V)
    (E : Extractor V.CRS ExtTrap (SpendStmt V) (SpendWit V) V.Pi)
    (ck : V.CK) (crs : V.CRS) (etd : ExtTrap) (B : SpendReqBinding SCtx Origin D V.Chal)
    (pred : List (TrackedNote (voleActTypes V)) → Finset ℕ →
      List (SignedSpend (voleActTypes V) SCtx Origin D) →
      AcceptedSpend (voleActTypes V) SCtx Origin D → Bool)
    (ρ : BindState w V SCtx Origin D) : Option (TrueStatement (spendRel w .full P)) :=
  (ρ.seCandidateWith ck B pred).bind fun xπ =>
    (E crs etd xπ.1 xπ.2).bind fun wt =>
      if h : spendRel w .full P wt xπ.1 then some ⟨(xπ.1, wt), h⟩ else none

/-- Generic signature-forgery candidate for `firstChangedWith pred`. -/
def BindState.sigCandidateWith (w : ℕ) (P : VoleActPrims w V)
    (E : Extractor V.CRS ExtTrap (SpendStmt V) (SpendWit V) V.Pi)
    (ck : V.CK) (crs : V.CRS) (etd : ExtTrap) (B : SpendReqBinding SCtx Origin D V.Chal)
    (pred : List (TrackedNote (voleActTypes V)) → Finset ℕ →
      List (SignedSpend (voleActTypes V) SCtx Origin D) →
      AcceptedSpend (voleActTypes V) SCtx Origin D → Bool)
    (ρ : BindState w V SCtx Origin D) : Option (TagMsg w V × V.Sg) :=
  (ρ.extractFirstWith w P E ck crs etd B pred).map fun p => (inTag P p, p.val.2.sig)

/-- Generic commitment-binding collision candidate for `firstChangedWith pred`. -/
def BindState.collCandidateWith [DecidableEq V.Salt] (w : ℕ) (P : VoleActPrims w V)
    (E : Extractor V.CRS ExtTrap (SpendStmt V) (SpendWit V) V.Pi)
    (ck : V.CK) (crs : V.CRS) (etd : ExtTrap) (B : SpendReqBinding SCtx Origin D V.Chal)
    (pred : List (TrackedNote (voleActTypes V)) → Finset ℕ →
      List (SignedSpend (voleActTypes V) SCtx Origin D) →
      AcceptedSpend (voleActTypes V) SCtx Origin D → Bool)
    (ρ : BindState w V SCtx Origin D) :
    Option (Commitment.BindingCollision (ComMsg w V) V.Com V.Opn) :=
  (ρ.extractFirstWith w P E ck crs etd B pred).bind fun p =>
    (ρ.certs.find? fun c => decide (c.tag = inTag P p)).map fun c =>
      ⟨c.tag.1, (p.val.1.nf, p.val.1.ctx, ⟨p.val.2.t, p.property.t_lt⟩), p.val.2.opn, c.msg, c.opn⟩

/-- Generic `openAtCert` event for `firstChangedWith pred`. -/
def BindState.openAtCertWith (w : ℕ) (P : VoleActPrims w V)
    (E : Extractor V.CRS ExtTrap (SpendStmt V) (SpendWit V) V.Pi)
    (ck : V.CK) (crs : V.CRS) (etd : ExtTrap) (B : SpendReqBinding SCtx Origin D V.Chal)
    (pred : List (TrackedNote (voleActTypes V)) → Finset ℕ →
      List (SignedSpend (voleActTypes V) SCtx Origin D) →
      AcceptedSpend (voleActTypes V) SCtx Origin D → Bool)
    (j : ℕ) (ρ : BindState w V SCtx Origin D) : Bool :=
  decide (j ∉ ρ.revealed) &&
    match ρ.extractFirstWith w P E ck crs etd B pred with
    | none => false
    | some p =>
      ρ.certs.any fun c =>
        decide (c.id = j ∧ P.com.com ck c.msg p.val.2.opn = c.tag.1)

/-- Generic `openAtPlanted` event for `firstChangedWith pred`. -/
def BindState.openAtPlantedWith (w : ℕ) (P : VoleActPrims w V)
    (E : Extractor V.CRS ExtTrap (SpendStmt V) (SpendWit V) V.Pi)
    (ck : V.CK) (crs : V.CRS) (etd : ExtTrap) (B : SpendReqBinding SCtx Origin D V.Chal)
    (pred : List (TrackedNote (voleActTypes V)) → Finset ℕ →
      List (SignedSpend (voleActTypes V) SCtx Origin D) →
      AcceptedSpend (voleActTypes V) SCtx Origin D → Bool)
    (j : ℕ) (ρ : BindState w V SCtx Origin D) : Bool :=
  decide (j ∉ ρ.revealed) &&
    match ρ.planted, ρ.extractFirstWith w P E ck crs etd B pred with
    | some (m, c), some p => decide (P.com.com ck m p.val.2.opn = c)
    | _, _ => false

/-- Most recently accepted spend in `ρ.accepted` (first in list order, since entries are prepended)
satisfying `bindChangedAt`. -/
def BindState.firstChanged {w : ℕ} (B : SpendReqBinding SCtx Origin D V.Chal)
    (ρ : BindState w V SCtx Origin D) :
    Option (AcceptedSpend (voleActTypes V) SCtx Origin D) :=
  ρ.firstChangedWith (bindChangedPred B)

/-- Candidate `(stmt, π)` returned by `bindSeReduction` (does not use `E`, `td`, or `etd`). -/
def BindState.seCandidate {w : ℕ} (ck : V.CK) (B : SpendReqBinding SCtx Origin D V.Chal)
    (ρ : BindState w V SCtx Origin D) : Option (SpendStmt V × V.Pi) :=
  ρ.seCandidateWith ck B (bindChangedPred B)

/-- Extract a verified witness for `ρ.firstChanged B`, if present and valid. -/
def BindState.extractFirst (w : ℕ) (P : VoleActPrims w V)
    (E : Extractor V.CRS ExtTrap (SpendStmt V) (SpendWit V) V.Pi)
    (ck : V.CK) (crs : V.CRS) (etd : ExtTrap) (B : SpendReqBinding SCtx Origin D V.Chal)
    (ρ : BindState w V SCtx Origin D) : Option (TrueStatement (spendRel w .full P)) :=
  ρ.extractFirstWith w P E ck crs etd B (bindChangedPred B)

/-- Candidate signature forgery extracted from `ρ.firstChanged B`. -/
def BindState.sigCandidate (w : ℕ) (P : VoleActPrims w V)
    (E : Extractor V.CRS ExtTrap (SpendStmt V) (SpendWit V) V.Pi)
    (ck : V.CK) (crs : V.CRS) (etd : ExtTrap) (B : SpendReqBinding SCtx Origin D V.Chal)
    (ρ : BindState w V SCtx Origin D) : Option (TagMsg w V × V.Sg) :=
  ρ.sigCandidateWith w P E ck crs etd B (bindChangedPred B)

/-- Candidate commitment-binding collision against an honest certified tag in `ρ.certs`. -/
def BindState.collCandidate [DecidableEq V.Salt] (w : ℕ) (P : VoleActPrims w V)
    (E : Extractor V.CRS ExtTrap (SpendStmt V) (SpendWit V) V.Pi)
    (ck : V.CK) (crs : V.CRS) (etd : ExtTrap) (B : SpendReqBinding SCtx Origin D V.Chal)
    (ρ : BindState w V SCtx Origin D) :
    Option (Commitment.BindingCollision (ComMsg w V) V.Com V.Opn) :=
  ρ.collCandidateWith w P E ck crs etd B (bindChangedPred B)

/-- Event that `extractFirst` opens the honest certified commitment with creation index `j` to its
own message while `j ∉ ρ.revealed`. -/
def BindState.openAtCert (w : ℕ) (P : VoleActPrims w V)
    (E : Extractor V.CRS ExtTrap (SpendStmt V) (SpendWit V) V.Pi)
    (ck : V.CK) (crs : V.CRS) (etd : ExtTrap) (B : SpendReqBinding SCtx Origin D V.Chal)
    (j : ℕ) (ρ : BindState w V SCtx Origin D) : Bool :=
  ρ.openAtCertWith w P E ck crs etd B (bindChangedPred B) j

/-- Event that `extractFirst` opens `ρ.planted = some (m*, c*)` to `m*` while `j ∉ ρ.revealed`
(independent of `clients`, `certs`, and `plantedOpn`). -/
def BindState.openAtPlanted (w : ℕ) (P : VoleActPrims w V)
    (E : Extractor V.CRS ExtTrap (SpendStmt V) (SpendWit V) V.Pi)
    (ck : V.CK) (crs : V.CRS) (etd : ExtTrap) (B : SpendReqBinding SCtx Origin D V.Chal)
    (j : ℕ) (ρ : BindState w V SCtx Origin D) : Bool :=
  ρ.openAtPlantedWith w P E ck crs etd B (bindChangedPred B) j

omit [Fintype V.Nf] [Fintype V.Salt] [Nonempty V.Salt] [DecidableEq V.Chal]
    [DecidableEq Origin] [DecidableEq D] in
/-- Generic four-way decomposition on any `BindState` satisfying `BindInv`, parameterized by the
accepted-spend predicate `pred` and SE freshness test `isFresh`. -/
private theorem bindInv_decompose_with [DecidableEq V.Salt]
    [Inhabited V.Sg] {w : ℕ} {P : VoleActPrims w V} (hM : ∃ m₀ m₁ : ComMsg w V, m₀ ≠ m₁)
    (E : Extractor V.CRS ExtTrap (SpendStmt V) (SpendWit V) V.Pi)
    (B : SpendReqBinding SCtx Origin D V.Chal) {ck : V.CK} {crs : V.CRS} (etd : ExtTrap)
    {pk : V.SPK} (salt : V.Salt)
    (pred : List (TrackedNote (voleActTypes V)) → Finset ℕ →
      List (SignedSpend (voleActTypes V) SCtx Origin D) →
      AcceptedSpend (voleActTypes V) SCtx Origin D → Bool)
    (isFresh : BindState w V SCtx Origin D → SpendStmt V × V.Pi → Bool)
    {ρ : BindState w V SCtx Origin D} (h : BindInv w P B ck crs pk ρ)
    (hUnrev : ∀ a ∈ ρ.accepted, pred ρ.notes ρ.revealed ρ.signed a = true →
      bindUnrevealed ρ.notes ρ.revealed a.ctx a.nf)
    (hFresh : ∀ a ∈ ρ.accepted, pred ρ.notes ρ.revealed ρ.signed a = true →
      isFresh ρ (acceptedStmt ck ρ.pk B a, a.pres.2.2.2) = true)
    (hwin : ∃ a ∈ ρ.accepted, pred ρ.notes ρ.revealed ρ.signed a = true) :
    (match ρ.seCandidateWith ck B pred with
      | none => false
      | some xπ => isFresh ρ xπ &&
          Escapes P.nizk E (spendRel w .full P) crs etd xπ.1 xπ.2) = true ∨
    (let fg := (ρ.sigCandidateWith w P E ck crs etd B pred).getD (dummyForgery P ck salt);
     P.sig.verify pk fg.1 fg.2 && decide (fg.1 ∉ ρ.certs.map BindCert.tag)) = true ∨
    (P.com.toScheme hM).isBindingCollision ck
      ((ρ.collCandidateWith w P E ck crs etd B pred).getD (dummyCollision P ck)) = true ∨
    decide (∃ j < ρ.nextId, ρ.openAtCertWith w P E ck crs etd B pred j = true) = true := by
  obtain ⟨a₀, ha₀, hch₀⟩ := hwin
  cases hfc : ρ.firstChangedWith pred with
  | none =>
    have := List.find?_eq_none.mp hfc a₀ ha₀
    simp [hch₀] at this
  | some a =>
    have ha : a ∈ ρ.accepted := List.mem_of_find?_eq_some hfc
    have hch : pred ρ.notes ρ.revealed ρ.signed a = true := List.find?_some hfc
    have hse : ρ.seCandidateWith ck B pred = some (acceptedStmt ck ρ.pk B a, a.pres.2.2.2) := by
      simp [BindState.seCandidateWith, hfc]
    have hfr := hFresh a ha hch
    have hunr := hUnrev a ha hch
    have hver : P.nizk.verify crs (acceptedStmt ck ρ.pk B a) a.pres.2.2.2 = true := by
      rw [h.pk_eq]; exact h.acc_ok a ha
    cases hE : E crs etd (acceptedStmt ck ρ.pk B a) a.pres.2.2.2 with
    | none =>
      exact .inl (by simp [hse, hfr, Escapes, hver, hE])
    | some wt =>
      by_cases hrel : spendRel w .full P wt (acceptedStmt ck ρ.pk B a)
      · let p : TrueStatement (spendRel w .full P) := ⟨(acceptedStmt ck ρ.pk B a, wt), hrel⟩
        have hext : ρ.extractFirstWith w P E ck crs etd B pred = some p := by
          simp [BindState.extractFirstWith, hse, hE, hrel, p]
        cases hcf : ρ.certs.find? fun c => decide (c.tag = inTag P p) with
        | none =>
          refine .inr (.inl ?_)
          have hnot : inTag P p ∉ ρ.certs.map BindCert.tag := by
            intro hm
            obtain ⟨c, hc, hct⟩ := List.mem_map.mp hm
            have := List.find?_eq_none.mp hcf c hc
            simp [hct] at this
          have hvs : P.sig.verify pk (inTag P p) wt.sig = true := by
            have hs := hrel.sig_ok
            simpa only [acceptedStmt, h.pk_eq, comMsg_full, tagMsg_full, inTag, p] using hs
          simp [BindState.sigCandidateWith, hext, p, hvs, hnot]
        | some cert =>
          have hcm : cert ∈ ρ.certs := List.mem_of_find?_eq_some hcf
          have hct : cert.tag = inTag P p := by
            have hf := List.find?_some hcf
            exact of_decide_eq_true hf
          obtain ⟨hid, hcopn, n, hn, hnid, hnctx, hnnf⟩ := h.certs_ok cert hcm
          let mExt : ComMsg w V := (a.nf, a.ctx, ⟨wt.t, hrel.t_lt⟩)
          have hopen : P.com.com ck mExt wt.opn = cert.tag.1 :=
            (congrArg Prod.fst hct).symm
          by_cases hmeq : mExt = cert.msg
          · refine .inr (.inr (.inr (decide_eq_true ⟨cert.id, hid, ?_⟩)))
            have hnr : cert.id ∉ ρ.revealed := by
              rw [← hnid]
              refine hunr.2 n hn ?_ ?_
              · rw [hnctx, ← hmeq]
              · rw [hnnf, ← hmeq]
            simp only [BindState.openAtCertWith, hnr, not_false_eq_true, decide_true, Bool.true_and,
              hext, List.any_eq_true, decide_eq_true_eq]
            exact ⟨cert, hcm, rfl, hmeq ▸ hopen⟩
          · refine .inr (.inr (.inl ?_))
            have hcc : ρ.collCandidateWith w P E ck crs etd B pred =
                some ⟨cert.tag.1, (p.val.1.nf, p.val.1.ctx, ⟨p.val.2.t, p.property.t_lt⟩),
                  p.val.2.opn, cert.msg, cert.opn⟩ := by
              simp [BindState.collCandidateWith, hext, hcf]
            rw [hcc, Option.getD_some]
            change (P.com.toScheme hM).isBindingCollision ck
              ⟨cert.tag.1, mExt, wt.opn, cert.msg, cert.opn⟩ = true
            simp [Commitment.Scheme.isBindingCollision, HashCommitment.toScheme,
              hmeq, hopen, hcopn]
      · exact .inl (by simp [hse, hfr, Escapes, hver, hE, hrel])

omit [Fintype V.Nf] [Fintype V.Salt] [Nonempty V.Salt] [DecidableEq Origin] [DecidableEq D] in
/-- Four-way decomposition of `SpendChanged` on any `BindState` satisfying `BindInv`. -/
private theorem bindInv_decompose [DecidableEq V.CK] [DecidableEq V.SPK] [DecidableEq V.Salt]
    [Inhabited V.Sg] {w : ℕ} {P : VoleActPrims w V} (hM : ∃ m₀ m₁ : ComMsg w V, m₀ ≠ m₁)
    (E : Extractor V.CRS ExtTrap (SpendStmt V) (SpendWit V) V.Pi)
    (B : SpendReqBinding SCtx Origin D V.Chal) {ck : V.CK} {crs : V.CRS} (etd : ExtTrap)
    {pk : V.SPK} (salt : V.Salt) {ρ : BindState w V SCtx Origin D}
    (h : BindInv w P B ck crs pk ρ)
    (hwin : ∃ a ∈ ρ.accepted, bindChangedAt B ρ.notes ρ.revealed ρ.signed a) :
    (match ρ.seCandidate ck B with
      | none => false
      | some xπ => decide (xπ.1 ∉ ρ.simLog) &&
          Escapes P.nizk E (spendRel w .full P) crs etd xπ.1 xπ.2) = true ∨
    (let fg := (ρ.sigCandidate w P E ck crs etd B).getD (dummyForgery P ck salt);
     P.sig.verify pk fg.1 fg.2 && decide (fg.1 ∉ ρ.certs.map BindCert.tag)) = true ∨
    (P.com.toScheme hM).isBindingCollision ck
      ((ρ.collCandidate w P E ck crs etd B).getD (dummyCollision P ck)) = true ∨
    decide (∃ j < ρ.nextId, ρ.openAtCert w P E ck crs etd B j = true) = true :=
  bindInv_decompose_with hM E B etd salt (bindChangedPred B)
    (fun ρ xπ => decide (xπ.1 ∉ ρ.simLog)) h
    (fun _ _ hch => by
      simp only [bindChangedPred, decide_eq_true_eq] at hch
      exact hch.1)
    (fun a _ hch => decide_eq_true fun hmem => by
      simp only [bindChangedPred, decide_eq_true_eq] at hch
      obtain ⟨e, he, hc, hn, hchal, hs, _⟩ := h.simLog_ok _ hmem
      rcases hch.2 e he hc.symm hn.symm with hne | hne
      · exact hne hchal.symm
      · exact hne hs.symm)
    (let ⟨a, ha, hc⟩ := hwin; ⟨a, ha, by simp [bindChangedPred, hc]⟩)

end Events

/-! ### Step 4: The SE, signature, and direct-binding reductions -/

section SeSigColl

variable [DecidableEq V.Chal] {ExtTrap : Type}

/-- `BindOps` forwarding `simProve` to `crsSimExtractGame`'s oracle. -/
def seOps {w : ℕ} (P : VoleActPrims w V) (ck : V.CK) (ssk : V.SSK) :
    BindOps w V (ProbOracleComp (fun _ : SpendStmt V => V.Pi)) where
  lift := ProbOracleComp.sample
  commitAt id msg := ProbOracleComp.sample (simCommitAt P ck none false none id msg)
  simProve := ProbOracleComp.query
  sign τ := ProbOracleComp.sample (P.sig.sign ssk τ)

/-- `BindOps` forwarding `sign` to `sigGame P.sig`'s oracle. -/
def sigOps {w : ℕ} (P : VoleActPrims w V) (ck : V.CK) (crs : V.CRS) (td : V.Trap) :
    BindOps w V (ProbOracleComp (fun _ : TagMsg w V => V.Sg)) where
  lift := ProbOracleComp.sample
  commitAt id msg := ProbOracleComp.sample (simCommitAt P ck none false none id msg)
  simProve stmt := ProbOracleComp.sample (P.nizk.simProve crs td stmt)
  sign := ProbOracleComp.query

/-- Generic stateful reduction from `simBindGame` to `crsSimExtractGame` or
`strongCrsSimExtractGame` (fixed `ck`, `keys`, and candidate selector `cand`). -/
noncomputable def bindSeRedWith {Out : Type} (w : ℕ) (P : VoleActPrims w V)
    (B : SpendReqBinding SCtx Origin D V.Chal) (pol : VerifyPolicy Origin)
    (ck : V.CK) (crs : V.CRS) (keys : V.SPK × V.SSK)
    (cand : BindState w V SCtx Origin D → Option (SpendStmt V × V.Pi)) :
    Reduction
      (SpendSignQuery.Reply (w := w) (T := voleActTypes V) (SCtx := SCtx) (Origin := Origin)
        (D := D))
      (fun _ : SpendStmt V => V.Pi)
      (BindState w V SCtx Origin D) V.SPK V.CRS Out (Option (SpendStmt V × V.Pi)) where
  init _ := pure (keys.1, BindState.empty keys.1)
  handler := bindOracleM w P B pol ck crs ⟨true, none, none⟩ (seOps P ck keys.2)
  out _ ρ := cand ρ

/-- Stateful reduction from `simBindGame` to `crsSimExtractGame` (fixed `ck`, `keys`). -/
noncomputable def bindSeRed {Out : Type} (w : ℕ) (P : VoleActPrims w V)
    (B : SpendReqBinding SCtx Origin D V.Chal) (pol : VerifyPolicy Origin)
    (ck : V.CK) (crs : V.CRS) (keys : V.SPK × V.SSK) :
    Reduction
      (SpendSignQuery.Reply (w := w) (T := voleActTypes V) (SCtx := SCtx) (Origin := Origin)
        (D := D))
      (fun _ : SpendStmt V => V.Pi)
      (BindState w V SCtx Origin D) V.SPK V.CRS Out (Option (SpendStmt V × V.Pi)) :=
  bindSeRedWith w P B pol ck crs keys fun ρ => ρ.seCandidate ck B

/-- **Simulation-extractability reduction for `actBindAdv_voleAct_le`.** Does not invoke `E`, `td`,
or `etd`; makes at most `q` `simProve` queries. -/
noncomputable def bindSeReduction {Out : Type} (w : ℕ) (P : VoleActPrims w V)
    (B : SpendReqBinding SCtx Origin D V.Chal) (pol : VerifyPolicy Origin)
    (A : SpendSignAdversary w (voleActTypes V) SCtx Origin D Out) :
    V.CRS → ProbOracleComp (fun _ : SpendStmt V => V.Pi) (Option (SpendStmt V × V.Pi)) :=
  fun crs =>
    ProbOracleComp.sample (P.com.keyGen >>= fun ck => P.sig.keyGen >>= fun ks => pure (ck, ks)) >>=
      fun ckks => (bindSeRed w P B pol ckks.1 crs ckks.2).adv (A (ckks.1, crs)) crs

/-- **Weak simulation-extractability reduction for `actBindComAdv_voleAct_le`.** Does not invoke
`E`, `td`, or `etd`; makes at most `q` `simProve` queries. -/
noncomputable def bindComSeReduction {Out : Type} (w : ℕ) (P : VoleActPrims w V)
    (B : SpendReqBinding SCtx Origin D V.Chal) (pol : VerifyPolicy Origin)
    (A : SpendSignAdversary w (voleActTypes V) SCtx Origin D Out) :
    V.CRS → ProbOracleComp (fun _ : SpendStmt V => V.Pi) (Option (SpendStmt V × V.Pi)) :=
  fun crs =>
    ProbOracleComp.sample (P.com.keyGen >>= fun ck => P.sig.keyGen >>= fun ks => pure (ck, ks)) >>=
      fun ckks =>
        (bindSeRedWith w P B pol ckks.1 crs ckks.2 fun ρ =>
          ρ.seCandidateWith ckks.1 B (bindChangedComPred B)).adv (A (ckks.1, crs)) crs

/-- **Strong simulation-extractability reduction for `actBindPresAdv_voleAct_le`.** Does not invoke
`E`, `td`, or `etd`; makes at most `q` `simProve` queries. -/
noncomputable def bindPresStrongSeReduction [DecidableEq V.Pi] {Out : Type} (w : ℕ)
    (P : VoleActPrims w V) (B : SpendReqBinding SCtx Origin D V.Chal) (pol : VerifyPolicy Origin)
    (A : SpendSignAdversary w (voleActTypes V) SCtx Origin D Out) :
    V.CRS → ProbOracleComp (fun _ : SpendStmt V => V.Pi) (Option (SpendStmt V × V.Pi)) :=
  fun crs =>
    ProbOracleComp.sample (P.com.keyGen >>= fun ck => P.sig.keyGen >>= fun ks => pure (ck, ks)) >>=
      fun ckks =>
        (bindSeRedWith w P B pol ckks.1 crs ckks.2 fun ρ =>
          ρ.seCandidateWith ckks.1 B (bindChangedPresPred B)).adv (A (ckks.1, crs)) crs

omit [DecidableEq V.Chal] in
private theorem isQueryBounded_bindSeRedWith {Out : Type} (w : ℕ) (P : VoleActPrims w V)
    (B : SpendReqBinding SCtx Origin D V.Chal) (pol : VerifyPolicy Origin)
    (cand : V.CK → BindState w V SCtx Origin D → Option (SpendStmt V × V.Pi))
    {A : SpendSignAdversary w (voleActTypes V) SCtx Origin D Out} {q : ℕ}
    (hA : ∀ pp pk, (A pp pk).IsQueryBounded q) (crs : V.CRS) :
    (ProbOracleComp.sample (P.com.keyGen >>= fun ck => P.sig.keyGen >>= fun ks => pure (ck, ks)) >>=
      fun ckks => (bindSeRedWith w P B pol ckks.1 crs ckks.2 (cand ckks.1)).adv
        (A (ckks.1, crs)) crs).IsQueryBounded q := by
  refine ProbOracleComp.isCostBounded_sample_bind fun ⟨ck, ks⟩ => ?_
  have h := (bindSeRedWith (Out := Out) w P B pol ck crs ks (cand ck)).isQueryBounded_adv (k := 1)
    (fun qry ρ => by
      cases qry with
      | issue =>
        refine ProbOracleComp.isCostBounded_sample_bind fun _ =>
          ProbOracleComp.isCostBounded_sample_bind fun _ =>
            ProbOracleComp.isCostBounded_sample_bind fun _ =>
              ProbOracleComp.isCostBounded_sample_bind fun _ => ?_
        dsimp only; split_ifs <;> exact .pure _ 1
      | spendSign =>
        simp only [bindSeRedWith, bindOracleM, seOps]
        split
        · exact .pure _ 1
        · split
          · split_ifs
            · exact ProbOracleComp.isCostBounded_sample_bind fun _ =>
                ProbOracleComp.isCostBounded_sample_bind fun _ =>
                  ProbOracleComp.isCostBounded_query_bind (n := 0) fun _ => .pure _ 0
            · exact .pure _ 1
            · exact .pure _ 1
          · exact .pure _ 1
      | present =>
        simp only [bindSeRedWith, bindOracleM, seOps]
        split
        · exact .pure _ 1
        · split
          · split
            · split
              · refine ProbOracleComp.isCostBounded_sample_bind fun _ =>
                  ProbOracleComp.isCostBounded_sample_bind fun _ =>
                    ProbOracleComp.isCostBounded_query_bind (n := 0) fun _ => ?_
                split
                · split
                  · split
                    · refine ProbOracleComp.isCostBounded_sample_bind fun _ =>
                        ProbOracleComp.isCostBounded_sample_bind fun _ => ?_
                      split_ifs <;> exact .pure _ 0
                    · exact .pure _ 0
                  · exact .pure _ 0
                · exact .pure _ 0
              · exact .pure _ 1
            · exact .pure _ 1
          · exact .pure _ 1
      | submit =>
        simp only [bindSeRedWith, bindOracleM]
        repeat' split
        all_goals exact .pure _ 1
      | corruptClient _ =>
        simp only [bindSeRedWith, bindOracleM]
        split <;> exact .pure _ 1
      | rawIssue | refund | finalize => exact .pure _ 1)
    (hA (ck, crs)) crs
  rwa [Nat.one_mul] at h

/-- `bindSeReduction` makes at most `q` `simProve` queries when `A` makes at most `q` queries. -/
theorem isQueryBounded_bindSeReduction {Out : Type} (w : ℕ) (P : VoleActPrims w V)
    (B : SpendReqBinding SCtx Origin D V.Chal) (pol : VerifyPolicy Origin)
    {A : SpendSignAdversary w (voleActTypes V) SCtx Origin D Out} {q : ℕ}
    (hA : ∀ pp pk, (A pp pk).IsQueryBounded q) (crs : V.CRS) :
    (bindSeReduction w P B pol A crs).IsQueryBounded q := by
  unfold bindSeReduction bindSeRed
  exact isQueryBounded_bindSeRedWith w P B pol (fun ck ρ => ρ.seCandidate ck B) hA crs

/-- `bindComSeReduction` makes at most `q` `simProve` queries when `A` makes at most `q` queries. -/
theorem isQueryBounded_bindComSeReduction {Out : Type} (w : ℕ) (P : VoleActPrims w V)
    (B : SpendReqBinding SCtx Origin D V.Chal) (pol : VerifyPolicy Origin)
    {A : SpendSignAdversary w (voleActTypes V) SCtx Origin D Out} {q : ℕ}
    (hA : ∀ pp pk, (A pp pk).IsQueryBounded q) (crs : V.CRS) :
    (bindComSeReduction w P B pol A crs).IsQueryBounded q :=
  isQueryBounded_bindSeRedWith w P B pol
    (fun ck ρ => ρ.seCandidateWith ck B (bindChangedComPred B)) hA crs

/-- `bindPresStrongSeReduction` makes at most `q` `simProve` queries when `A` makes at most `q`
queries. -/
theorem isQueryBounded_bindPresStrongSeReduction [DecidableEq V.Pi] {Out : Type} (w : ℕ)
    (P : VoleActPrims w V) (B : SpendReqBinding SCtx Origin D V.Chal) (pol : VerifyPolicy Origin)
    {A : SpendSignAdversary w (voleActTypes V) SCtx Origin D Out} {q : ℕ}
    (hA : ∀ pp pk, (A pp pk).IsQueryBounded q) (crs : V.CRS) :
    (bindPresStrongSeReduction w P B pol A crs).IsQueryBounded q :=
  isQueryBounded_bindSeRedWith w P B pol
    (fun ck ρ => ρ.seCandidateWith ck B (bindChangedPresPred B)) hA crs

/-- Generic stateful reduction from `simBindGame` to `sigGame P.sig`. -/
noncomputable def bindSigRedWith [Inhabited V.Sg] {Out : Type} (w : ℕ)
    (P : VoleActPrims w V) (B : SpendReqBinding SCtx Origin D V.Chal) (pol : VerifyPolicy Origin)
    (ck : V.CK) (crs : V.CRS) (td : V.Trap) (salt : V.Salt)
    (cand : BindState w V SCtx Origin D → Option (TagMsg w V × V.Sg)) :
    Reduction
      (SpendSignQuery.Reply (w := w) (T := voleActTypes V) (SCtx := SCtx) (Origin := Origin)
        (D := D))
      (fun _ : TagMsg w V => V.Sg)
      (BindState w V SCtx Origin D) V.SPK V.SPK Out (TagMsg w V × V.Sg) where
  init pk := pure (pk, BindState.empty pk)
  handler := bindOracleM w P B pol ck crs ⟨true, none, none⟩ (sigOps P ck crs td)
  out _ ρ := (cand ρ).getD (dummyForgery P ck salt)

/-- Stateful reduction from `simBindGame` to `sigGame P.sig` (fixed `ck, crs, td, etd, salt`). -/
noncomputable def bindSigRed [Inhabited V.Sg] {Out : Type} (w : ℕ)
    (P : VoleActPrims w V) (E : Extractor V.CRS ExtTrap (SpendStmt V) (SpendWit V) V.Pi)
    (B : SpendReqBinding SCtx Origin D V.Chal) (pol : VerifyPolicy Origin)
    (ck : V.CK) (crs : V.CRS) (td : V.Trap) (etd : ExtTrap) (salt : V.Salt) :
    Reduction
      (SpendSignQuery.Reply (w := w) (T := voleActTypes V) (SCtx := SCtx) (Origin := Origin)
        (D := D))
      (fun _ : TagMsg w V => V.Sg)
      (BindState w V SCtx Origin D) V.SPK V.SPK Out (TagMsg w V × V.Sg) :=
  bindSigRedWith w P B pol ck crs td salt fun ρ => ρ.sigCandidate w P E ck crs etd B

/-- Joint setup for `bindSigReduction`: `ck`, `((crs, td), etd) ← seSetup`, and a fallback salt. -/
noncomputable def bindSeSetup {w : ℕ} (P : VoleActPrims w V)
    (seSetup : ProbComp ((V.CRS × V.Trap) × ExtTrap)) :
    ProbComp (V.CK × ((V.CRS × V.Trap) × ExtTrap) × V.Salt) :=
  P.com.keyGen >>= fun ck => seSetup >>= fun s =>
    ProbComp.uniform V.Salt >>= fun salt => pure (ck, s, salt)

/-- **EUF-CMA signature reduction for `actBindAdv_voleAct_le`.** Invokes `seSetup`,
`P.nizk.simProve`, and `E` internally (no running-time bound); makes at most `q` signing queries. -/
noncomputable def bindSigReduction [Inhabited V.Sg] {Out : Type} (w : ℕ)
    (P : VoleActPrims w V) (seSetup : ProbComp ((V.CRS × V.Trap) × ExtTrap))
    (E : Extractor V.CRS ExtTrap (SpendStmt V) (SpendWit V) V.Pi)
    (B : SpendReqBinding SCtx Origin D V.Chal) (pol : VerifyPolicy Origin)
    (A : SpendSignAdversary w (voleActTypes V) SCtx Origin D Out) :
    Signature.Forger V.SPK (TagMsg w V) V.Sg :=
  fun pk =>
    ProbOracleComp.sample (bindSeSetup P seSetup) >>= fun s =>
      (bindSigRed w P E B pol s.1 s.2.1.1.1 s.2.1.1.2 s.2.1.2 s.2.2).adv
        (A (s.1, s.2.1.1.1)) pk

/-- **EUF-CMA signature reduction for `actBindComAdv_voleAct_le`.** Invokes `seSetup`,
`P.nizk.simProve`, and `E` internally (no running-time bound); makes at most `q` signing queries. -/
noncomputable def bindComSigReduction [Inhabited V.Sg] {Out : Type} (w : ℕ)
    (P : VoleActPrims w V) (seSetup : ProbComp ((V.CRS × V.Trap) × ExtTrap))
    (E : Extractor V.CRS ExtTrap (SpendStmt V) (SpendWit V) V.Pi)
    (B : SpendReqBinding SCtx Origin D V.Chal) (pol : VerifyPolicy Origin)
    (A : SpendSignAdversary w (voleActTypes V) SCtx Origin D Out) :
    Signature.Forger V.SPK (TagMsg w V) V.Sg :=
  fun pk =>
    ProbOracleComp.sample (bindSeSetup P seSetup) >>= fun s =>
      (bindSigRedWith w P B pol s.1 s.2.1.1.1 s.2.1.1.2 s.2.2 fun ρ =>
        ρ.sigCandidateWith w P E s.1 s.2.1.1.1 s.2.1.2 B (bindChangedComPred B)).adv
        (A (s.1, s.2.1.1.1)) pk

/-- **EUF-CMA signature reduction for `actBindPresAdv_voleAct_le`.** Invokes `seSetup`,
`P.nizk.simProve`, and `E` internally (no running-time bound); makes at most `q` signing queries. -/
noncomputable def bindPresSigReduction [DecidableEq V.Pi] [Inhabited V.Sg] {Out : Type} (w : ℕ)
    (P : VoleActPrims w V) (seSetup : ProbComp ((V.CRS × V.Trap) × ExtTrap))
    (E : Extractor V.CRS ExtTrap (SpendStmt V) (SpendWit V) V.Pi)
    (B : SpendReqBinding SCtx Origin D V.Chal) (pol : VerifyPolicy Origin)
    (A : SpendSignAdversary w (voleActTypes V) SCtx Origin D Out) :
    Signature.Forger V.SPK (TagMsg w V) V.Sg :=
  fun pk =>
    ProbOracleComp.sample (bindSeSetup P seSetup) >>= fun s =>
      (bindSigRedWith w P B pol s.1 s.2.1.1.1 s.2.1.1.2 s.2.2 fun ρ =>
        ρ.sigCandidateWith w P E s.1 s.2.1.1.1 s.2.1.2 B (bindChangedPresPred B)).adv
        (A (s.1, s.2.1.1.1)) pk

omit [DecidableEq V.Chal] in
private theorem isQueryBounded_bindSigRedWith [Inhabited V.Sg] {Out : Type} (w : ℕ)
    (P : VoleActPrims w V) (seSetup : ProbComp ((V.CRS × V.Trap) × ExtTrap))
    (B : SpendReqBinding SCtx Origin D V.Chal) (pol : VerifyPolicy Origin)
    (cand : V.CK → V.CRS → ExtTrap → BindState w V SCtx Origin D → Option (TagMsg w V × V.Sg))
    {A : SpendSignAdversary w (voleActTypes V) SCtx Origin D Out} {q : ℕ}
    (hA : ∀ pp pk, (A pp pk).IsQueryBounded q) (pk : V.SPK) :
    (ProbOracleComp.sample (bindSeSetup P seSetup) >>= fun s =>
      (bindSigRedWith w P B pol s.1 s.2.1.1.1 s.2.1.1.2 s.2.2
        (cand s.1 s.2.1.1.1 s.2.1.2)).adv (A (s.1, s.2.1.1.1)) pk).IsQueryBounded q := by
  refine ProbOracleComp.isCostBounded_sample_bind fun s => ?_
  have h := (bindSigRedWith (Out := Out) w P B pol s.1 s.2.1.1.1 s.2.1.1.2 s.2.2
    (cand s.1 s.2.1.1.1 s.2.1.2)).isQueryBounded_adv (k := 1) (fun qry ρ => by
      cases qry with
      | issue =>
        refine ProbOracleComp.isCostBounded_sample_bind fun _ =>
          ProbOracleComp.isCostBounded_sample_bind fun _ =>
            ProbOracleComp.isCostBounded_sample_bind fun _ =>
              ProbOracleComp.isCostBounded_query_bind (n := 0) fun _ => ?_
        dsimp only; split_ifs <;> exact .pure _ 0
      | spendSign =>
        simp only [bindSigRedWith, bindOracleM, sigOps]
        split
        · exact .pure _ 1
        · split
          · split_ifs
            · exact ProbOracleComp.isCostBounded_sample_bind fun _ =>
                ProbOracleComp.isCostBounded_sample_bind fun _ =>
                  ProbOracleComp.isCostBounded_sample_bind fun _ => .pure _ 1
            · exact .pure _ 1
            · exact .pure _ 1
          · exact .pure _ 1
      | present =>
        simp only [bindSigRedWith, bindOracleM, sigOps]
        split
        · exact .pure _ 1
        · split
          · split
            · split
              · refine ProbOracleComp.isCostBounded_sample_bind fun _ =>
                  ProbOracleComp.isCostBounded_sample_bind fun _ =>
                    ProbOracleComp.isCostBounded_sample_bind fun _ => ?_
                split
                · split
                  · split
                    · refine ProbOracleComp.isCostBounded_sample_bind fun _ =>
                        ProbOracleComp.isCostBounded_query_bind (n := 0) fun _ => ?_
                      split_ifs <;> exact .pure _ 0
                    · exact .pure _ 1
                  · exact .pure _ 1
                · exact .pure _ 1
              · exact .pure _ 1
            · exact .pure _ 1
          · exact .pure _ 1
      | submit =>
        simp only [bindSigRedWith, bindOracleM]
        repeat' split
        all_goals exact .pure _ 1
      | corruptClient _ =>
        simp only [bindSigRedWith, bindOracleM]
        split <;> exact .pure _ 1
      | rawIssue | refund | finalize => exact .pure _ 1)
    (hA (s.1, s.2.1.1.1)) pk
  rwa [Nat.one_mul] at h

/-- `bindSigReduction` makes at most `q` signing queries when `A` makes at most `q` queries. -/
theorem isQueryBounded_bindSigReduction [Inhabited V.Sg] {Out : Type} (w : ℕ)
    (P : VoleActPrims w V) (seSetup : ProbComp ((V.CRS × V.Trap) × ExtTrap))
    (E : Extractor V.CRS ExtTrap (SpendStmt V) (SpendWit V) V.Pi)
    (B : SpendReqBinding SCtx Origin D V.Chal) (pol : VerifyPolicy Origin)
    {A : SpendSignAdversary w (voleActTypes V) SCtx Origin D Out} {q : ℕ}
    (hA : ∀ pp pk, (A pp pk).IsQueryBounded q) (pk : V.SPK) :
    (bindSigReduction w P seSetup E B pol A pk).IsQueryBounded q := by
  unfold bindSigReduction bindSigRed
  exact isQueryBounded_bindSigRedWith w P seSetup B pol
    (fun ck crs etd ρ => ρ.sigCandidate w P E ck crs etd B) hA pk

/-- `bindComSigReduction` makes at most `q` signing queries when `A` makes at most `q` queries. -/
theorem isQueryBounded_bindComSigReduction [Inhabited V.Sg] {Out : Type} (w : ℕ)
    (P : VoleActPrims w V) (seSetup : ProbComp ((V.CRS × V.Trap) × ExtTrap))
    (E : Extractor V.CRS ExtTrap (SpendStmt V) (SpendWit V) V.Pi)
    (B : SpendReqBinding SCtx Origin D V.Chal) (pol : VerifyPolicy Origin)
    {A : SpendSignAdversary w (voleActTypes V) SCtx Origin D Out} {q : ℕ}
    (hA : ∀ pp pk, (A pp pk).IsQueryBounded q) (pk : V.SPK) :
    (bindComSigReduction w P seSetup E B pol A pk).IsQueryBounded q :=
  isQueryBounded_bindSigRedWith w P seSetup B pol
    (fun ck crs etd ρ => ρ.sigCandidateWith w P E ck crs etd B (bindChangedComPred B)) hA pk

/-- `bindPresSigReduction` makes at most `q` signing queries when `A` makes at most `q` queries. -/
theorem isQueryBounded_bindPresSigReduction [DecidableEq V.Pi] [Inhabited V.Sg] {Out : Type}
    (w : ℕ) (P : VoleActPrims w V) (seSetup : ProbComp ((V.CRS × V.Trap) × ExtTrap))
    (E : Extractor V.CRS ExtTrap (SpendStmt V) (SpendWit V) V.Pi)
    (B : SpendReqBinding SCtx Origin D V.Chal) (pol : VerifyPolicy Origin)
    {A : SpendSignAdversary w (voleActTypes V) SCtx Origin D Out} {q : ℕ}
    (hA : ∀ pp pk, (A pp pk).IsQueryBounded q) (pk : V.SPK) :
    (bindPresSigReduction w P seSetup E B pol A pk).IsQueryBounded q :=
  isQueryBounded_bindSigRedWith w P seSetup B pol
    (fun ck crs etd ρ => ρ.sigCandidateWith w P E ck crs etd B (bindChangedPresPred B)) hA pk

/-- **Direct commitment-binding reduction for `actBindAdv_voleAct_le`** (extracted opening vs.
honest certified tag opening). Invokes `seSetup`, `P.nizk.simProve`, and `E` internally. -/
noncomputable def bindCollReduction [DecidableEq V.Salt] {Out : Type} (w : ℕ)
    (P : VoleActPrims w V) (seSetup : ProbComp ((V.CRS × V.Trap) × ExtTrap))
    (E : Extractor V.CRS ExtTrap (SpendStmt V) (SpendWit V) V.Pi)
    (B : SpendReqBinding SCtx Origin D V.Chal) (pol : VerifyPolicy Origin)
    (A : SpendSignAdversary w (voleActTypes V) SCtx Origin D Out) :
    V.CK → ProbComp (Commitment.BindingCollision (ComMsg w V) V.Com V.Opn) :=
  fun ck =>
    seSetup >>= fun s => P.sig.keyGen >>= fun ks =>
      (simBindGame w P B pol ck s.1.1 s.1.2 ks ⟨true, none, none⟩ false none
        (fun _ _ => false)).exec (A (ck, s.1.1)) >>= fun z =>
        pure ((z.2.collCandidate w P E ck s.1.1 s.2 B).getD (dummyCollision P ck))

/-- **Direct commitment-binding reduction for `actBindComAdv_voleAct_le`.** Invokes `seSetup`,
`P.nizk.simProve`, and `E` internally. -/
noncomputable def bindComCollReduction [DecidableEq V.Salt] {Out : Type} (w : ℕ)
    (P : VoleActPrims w V) (seSetup : ProbComp ((V.CRS × V.Trap) × ExtTrap))
    (E : Extractor V.CRS ExtTrap (SpendStmt V) (SpendWit V) V.Pi)
    (B : SpendReqBinding SCtx Origin D V.Chal) (pol : VerifyPolicy Origin)
    (A : SpendSignAdversary w (voleActTypes V) SCtx Origin D Out) :
    V.CK → ProbComp (Commitment.BindingCollision (ComMsg w V) V.Com V.Opn) :=
  fun ck =>
    seSetup >>= fun s => P.sig.keyGen >>= fun ks =>
      (simBindGame w P B pol ck s.1.1 s.1.2 ks ⟨true, none, none⟩ false none
        (fun _ _ => false)).exec (A (ck, s.1.1)) >>= fun z =>
        pure ((z.2.collCandidateWith w P E ck s.1.1 s.2 B (bindChangedComPred B)).getD
          (dummyCollision P ck))

/-- **Direct commitment-binding reduction for `actBindPresAdv_voleAct_le`.** Invokes `seSetup`,
`P.nizk.simProve`, and `E` internally. -/
noncomputable def bindPresCollReduction [DecidableEq V.Salt] [DecidableEq V.Pi] {Out : Type}
    (w : ℕ) (P : VoleActPrims w V) (seSetup : ProbComp ((V.CRS × V.Trap) × ExtTrap))
    (E : Extractor V.CRS ExtTrap (SpendStmt V) (SpendWit V) V.Pi)
    (B : SpendReqBinding SCtx Origin D V.Chal) (pol : VerifyPolicy Origin)
    (A : SpendSignAdversary w (voleActTypes V) SCtx Origin D Out) :
    V.CK → ProbComp (Commitment.BindingCollision (ComMsg w V) V.Com V.Opn) :=
  fun ck =>
    seSetup >>= fun s => P.sig.keyGen >>= fun ks =>
      (simBindGame w P B pol ck s.1.1 s.1.2 ks ⟨true, none, none⟩ false none
        (fun _ _ => false)).exec (A (ck, s.1.1)) >>= fun z =>
        pure ((z.2.collCandidateWith w P E ck s.1.1 s.2 B (bindChangedPresPred B)).getD
          (dummyCollision P ck))

private theorem eval_simBind_eq_seRed_with [DecidableEq V.CK] [DecidableEq V.SPK] {Out : Type}
    (w : ℕ) (P : VoleActPrims w V) (E : Extractor V.CRS ExtTrap (SpendStmt V) (SpendWit V) V.Pi)
    (B : SpendReqBinding SCtx Origin D V.Chal) (pol : VerifyPolicy Origin)
    (ck : V.CK) (crs : V.CRS) (td : V.Trap) (etd : ExtTrap) (keys : V.SPK × V.SSK)
    (cand : BindState w V SCtx Origin D → Option (SpendStmt V × V.Pi))
    (A : V.SPK → ProbOracleComp
      (SpendSignQuery.Reply (w := w) (T := voleActTypes V) (SCtx := SCtx) (Origin := Origin)
        (D := D)) Out) :
    ProbComp.eval ((simBindGame w P B pol ck crs td keys ⟨true, none, none⟩ false none
        (fun _ ρ => match cand ρ with
          | none => false
          | some xπ => decide (xπ.1 ∉ ρ.simLog) &&
              Escapes P.nizk E (spendRel w .full P) crs etd xπ.1 xπ.2)).run A) =
      ProbComp.eval (((bindSeRedWith w P B pol ck crs keys cand).game
        (crsSimExtractGame P.nizk E (spendRel w .full P) crs td etd)).run A) := by
  have hred : ∀ q (st : BindState w V SCtx Origin D × List (SpendStmt V)),
      ((bindSeRedWith (Out := Out) w P B pol ck crs keys cand).game
        (crsSimExtractGame P.nizk E (spendRel w .full P) crs td etd)).oracle q st =
      (fun x => (x.1.1, x.1.2, x.2)) <$>
        (((bindSeRedWith (Out := Out) w P B pol ck crs keys cand).handler q st.1).runState
          (crsSimExtractGame P.nizk E (spendRel w .full P) crs td etd).oracle).run st.2 :=
    fun _ _ => rfl
  have hse : ∀ (x : SpendStmt V) (log : List (SpendStmt V)),
      ((crsSimExtractGame P.nizk E (spendRel w .full P) crs td etd).oracle x).run log =
        (P.nizk.simProve crs td x >>= fun π => pure (π, x :: log)) := fun _ _ => rfl
  refine OracleGame.eval_run_eq_of_represent _ _ (fun ρ => (ρ, ρ.simLog)) ?_ ?_
    (fun _ ρ => by
      dsimp only [simBindGame, Reduction.game, bindSeRedWith, crsSimExtractGame]
      cases cand ρ <;> rfl) A
  · simp [simBindGame, Reduction.game, bindSeRedWith, crsSimExtractGame, BindState.empty,
      PMF.pure_map]
  · intro q ρ
    simp only [OracleGame.oracleLaw, simBindGame, hred]
    cases q with
    | issue =>
      simp only [bindSeRedWith, bindOracleM, simOps, seOps, id_eq, ProbOracleComp.runState_bind,
        ProbOracleComp.runState_sample, StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind,
        map_bind, ProbComp.eval_bind, PMF.map_bind]
      refine congrArg _ (funext fun _ => congrArg _ (funext fun ⟨_, _, _⟩ =>
        congrArg _ (funext fun _ => congrArg _ (funext fun _ => ?_))))
      split_ifs <;> simp [PMF.pure_map, BindState.recordPlant]
    | spendSign i sctx req params s =>
      simp only [bindSeRedWith, bindOracleM, simOps, seOps, id_eq]
      cases pol.checkReq B.bodyHash req params with
      | none => simp [PMF.pure_map]
      | some sb =>
        dsimp only
        rcases ρ.clients[i]? with _ | _ | _
        · simp [PMF.pure_map]
        · simp [PMF.pure_map]
        dsimp only
        split_ifs
        · simp only [ProbOracleComp.runState_bind, ProbOracleComp.runState_sample,
            ProbOracleComp.runState_query, ProbOracleComp.runState_pure, StateT.run_bind,
            StateT.run_lift, StateT.run_pure, hse, bind_assoc, pure_bind, map_bind, map_pure,
            ProbComp.eval_bind, PMF.map_bind]
          refine congrArg _ (funext fun _ => congrArg _ (funext fun _ =>
            congrArg _ (funext fun _ => by simp [PMF.pure_map])))
        · simp [PMF.pure_map]
        · simp [PMF.pure_map]
    | present i sctx req params s r =>
      simp only [bindSeRedWith, bindOracleM, simOps, seOps, id_eq]
      cases pol.checkReq B.bodyHash req params with
      | none => simp [PMF.pure_map]
      | some sb =>
        dsimp only
        rcases ρ.clients[i]? with _ | _ | _
        · simp [PMF.pure_map]
        · simp [PMF.pure_map]
        dsimp only
        split
        · split
          · simp only [ProbOracleComp.runState_bind, ProbOracleComp.runState_sample,
              ProbOracleComp.runState_query, StateT.run_bind, StateT.run_lift, hse, bind_assoc,
              pure_bind, map_bind, ProbComp.eval_bind, PMF.map_bind]
            refine congrArg _ (funext fun _ => congrArg _ (funext fun ⟨_, _, _⟩ =>
              congrArg _ (funext fun _ => ?_)))
            split
            · split
              · split
                · simp only [ProbOracleComp.runState_bind, ProbOracleComp.runState_sample,
                    StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind, map_bind,
                    ProbComp.eval_bind, PMF.map_bind]
                  refine congrArg _ (funext fun _ => congrArg _ (funext fun _ => ?_))
                  split_ifs <;> simp [PMF.pure_map, BindState.recordPlant]
                · simp [PMF.pure_map, BindState.recordPlant]
              · simp [PMF.pure_map, BindState.recordPlant]
            · simp [PMF.pure_map, BindState.recordPlant]
          · simp [PMF.pure_map]
        · simp [PMF.pure_map]
    | submit =>
      simp only [bindSeRedWith, bindOracleM]
      split
      · simp [PMF.pure_map]
      · split_ifs <;> simp [PMF.pure_map]
    | corruptClient i =>
      simp only [bindSeRedWith, bindOracleM]
      rcases ρ.clients[i]? with _ | _ | _ <;> simp [PMF.pure_map]
    | rawIssue | refund | finalize =>
      simp [bindSeRedWith, bindOracleM, PMF.pure_map]

private theorem eval_simBind_eq_strongSeRed_with [DecidableEq V.CK] [DecidableEq V.SPK]
    [DecidableEq V.Pi] {Out : Type} (w : ℕ) (P : VoleActPrims w V)
    (E : Extractor V.CRS ExtTrap (SpendStmt V) (SpendWit V) V.Pi)
    (B : SpendReqBinding SCtx Origin D V.Chal) (pol : VerifyPolicy Origin)
    (ck : V.CK) (crs : V.CRS) (td : V.Trap) (etd : ExtTrap) (keys : V.SPK × V.SSK)
    (cand : BindState w V SCtx Origin D → Option (SpendStmt V × V.Pi))
    (A : V.SPK → ProbOracleComp
      (SpendSignQuery.Reply (w := w) (T := voleActTypes V) (SCtx := SCtx) (Origin := Origin)
        (D := D)) Out) :
    ProbComp.eval ((simBindGame w P B pol ck crs td keys ⟨true, none, none⟩ false none
        (fun _ ρ => match cand ρ with
          | none => false
          | some xπ => decide (xπ ∉ signedProofLog ck ρ.pk B ρ.signed) &&
              Escapes P.nizk E (spendRel w .full P) crs etd xπ.1 xπ.2)).run A) =
      ProbComp.eval (((bindSeRedWith w P B pol ck crs keys cand).game
        (strongCrsSimExtractGame P.nizk E (spendRel w .full P) crs td etd)).run A) := by
  have hred : ∀ q (st : BindState w V SCtx Origin D × List (SpendStmt V × V.Pi)),
      ((bindSeRedWith (Out := Out) w P B pol ck crs keys cand).game
        (strongCrsSimExtractGame P.nizk E (spendRel w .full P) crs td etd)).oracle q st =
      (fun x => (x.1.1, x.1.2, x.2)) <$>
        (((bindSeRedWith (Out := Out) w P B pol ck crs keys cand).handler q st.1).runState
          (strongCrsSimExtractGame P.nizk E (spendRel w .full P) crs td etd).oracle).run st.2 :=
    fun _ _ => rfl
  have hse : ∀ (x : SpendStmt V) (log : List (SpendStmt V × V.Pi)),
      ((strongCrsSimExtractGame P.nizk E (spendRel w .full P) crs td etd).oracle x).run log =
        (P.nizk.simProve crs td x >>= fun π => pure (π, (x, π) :: log)) := fun _ _ => rfl
  refine OracleGame.eval_run_eq_of_represent _ _
    (fun ρ => (ρ, signedProofLog ck ρ.pk B ρ.signed)) ?_ ?_
    (fun _ ρ => by
      dsimp only [simBindGame, Reduction.game, bindSeRedWith, strongCrsSimExtractGame]
      cases cand ρ <;> rfl) A
  · simp [simBindGame, Reduction.game, bindSeRedWith, strongCrsSimExtractGame, BindState.empty,
      signedProofLog, PMF.pure_map]
  · intro q ρ
    simp only [OracleGame.oracleLaw, simBindGame, hred]
    cases q with
    | issue =>
      simp only [bindSeRedWith, bindOracleM, simOps, seOps, id_eq, ProbOracleComp.runState_bind,
        ProbOracleComp.runState_sample, StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind,
        map_bind, ProbComp.eval_bind, PMF.map_bind]
      refine congrArg _ (funext fun _ => congrArg _ (funext fun ⟨_, _, _⟩ =>
        congrArg _ (funext fun _ => congrArg _ (funext fun _ => ?_))))
      split_ifs <;> simp [PMF.pure_map, BindState.recordPlant]
    | spendSign i sctx req params s =>
      simp only [bindSeRedWith, bindOracleM, simOps, seOps, id_eq]
      cases pol.checkReq B.bodyHash req params with
      | none => simp [PMF.pure_map]
      | some sb =>
        dsimp only
        rcases ρ.clients[i]? with _ | _ | _
        · simp [PMF.pure_map]
        · simp [PMF.pure_map]
        dsimp only
        split_ifs
        · simp only [ProbOracleComp.runState_bind, ProbOracleComp.runState_sample,
            ProbOracleComp.runState_query, ProbOracleComp.runState_pure, StateT.run_bind,
            StateT.run_lift, StateT.run_pure, hse, bind_assoc, pure_bind, map_bind, map_pure,
            ProbComp.eval_bind, PMF.map_bind]
          refine congrArg _ (funext fun _ => congrArg _ (funext fun _ =>
            congrArg _ (funext fun _ => by
              simp [PMF.pure_map, signedProofLog, signedStmt, spendStmt])))
        · simp [PMF.pure_map]
        · simp [PMF.pure_map]
    | present i sctx req params s r =>
      simp only [bindSeRedWith, bindOracleM, simOps, seOps, id_eq]
      cases pol.checkReq B.bodyHash req params with
      | none => simp [PMF.pure_map]
      | some sb =>
        dsimp only
        rcases ρ.clients[i]? with _ | _ | _
        · simp [PMF.pure_map]
        · simp [PMF.pure_map]
        dsimp only
        split
        · split
          · simp only [ProbOracleComp.runState_bind, ProbOracleComp.runState_sample,
              ProbOracleComp.runState_query, StateT.run_bind, StateT.run_lift, hse, bind_assoc,
              pure_bind, map_bind, ProbComp.eval_bind, PMF.map_bind]
            refine congrArg _ (funext fun _ => congrArg _ (funext fun ⟨_, _, _⟩ =>
              congrArg _ (funext fun _ => ?_)))
            split
            · split
              · split
                · simp only [ProbOracleComp.runState_bind, ProbOracleComp.runState_sample,
                    StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind, map_bind,
                    ProbComp.eval_bind, PMF.map_bind]
                  refine congrArg _ (funext fun _ => congrArg _ (funext fun _ => ?_))
                  split_ifs <;>
                    simp [PMF.pure_map, BindState.recordPlant, signedProofLog, signedStmt,
                      spendStmt]
                · simp [PMF.pure_map, BindState.recordPlant, signedProofLog, signedStmt, spendStmt]
              · simp [PMF.pure_map, BindState.recordPlant, signedProofLog, signedStmt, spendStmt]
            · simp [PMF.pure_map, BindState.recordPlant, signedProofLog, signedStmt, spendStmt]
          · simp [PMF.pure_map]
        · simp [PMF.pure_map]
    | submit =>
      simp only [bindSeRedWith, bindOracleM]
      split
      · simp [PMF.pure_map]
      · split_ifs <;> simp [PMF.pure_map]
    | corruptClient i =>
      simp only [bindSeRedWith, bindOracleM]
      rcases ρ.clients[i]? with _ | _ | _ <;> simp [PMF.pure_map]
    | rawIssue | refund | finalize =>
      simp [bindSeRedWith, bindOracleM, PMF.pure_map]

private theorem eval_simBind_eq_seRed [DecidableEq V.CK] [DecidableEq V.SPK] {Out : Type} (w : ℕ)
    (P : VoleActPrims w V) (E : Extractor V.CRS ExtTrap (SpendStmt V) (SpendWit V) V.Pi)
    (B : SpendReqBinding SCtx Origin D V.Chal) (pol : VerifyPolicy Origin)
    (ck : V.CK) (crs : V.CRS) (td : V.Trap) (etd : ExtTrap) (keys : V.SPK × V.SSK)
    (A : V.SPK → ProbOracleComp
      (SpendSignQuery.Reply (w := w) (T := voleActTypes V) (SCtx := SCtx) (Origin := Origin)
        (D := D)) Out) :
    ProbComp.eval ((simBindGame w P B pol ck crs td keys ⟨true, none, none⟩ false none
        (fun _ ρ => match ρ.seCandidate ck B with
          | none => false
          | some xπ => decide (xπ.1 ∉ ρ.simLog) &&
              Escapes P.nizk E (spendRel w .full P) crs etd xπ.1 xπ.2)).run A) =
      ProbComp.eval (((bindSeRed w P B pol ck crs keys).game
        (crsSimExtractGame P.nizk E (spendRel w .full P) crs td etd)).run A) :=
  eval_simBind_eq_seRed_with w P E B pol ck crs td etd keys (fun ρ => ρ.seCandidate ck B) A

omit [DecidableEq V.Chal] in
private theorem map_sigRed_present [DecidableEq V.Salt] (w : ℕ) (P : VoleActPrims w V)
    (B : SpendReqBinding SCtx Origin D V.Chal) (pol : VerifyPolicy Origin)
    (ck : V.CK) (crs : V.CRS) (td : V.Trap) (keys : V.SPK × V.SSK)
    (ρ : BindState w V SCtx Origin D) (i : ℕ) (sctx : SCtx) (req : HttpRequest Origin D)
    (params : SignatureParams) (s r : ℕ) :
    (ProbComp.eval ((fun z => (z.1, (keys, z.2))) <$>
        bindOracleM w P B pol ck crs ⟨true, none, none⟩
          (simOps P ck crs td keys.2 none false none) (.present i sctx req params s r) ρ)).map
        (Prod.map id fun st : (V.SPK × V.SSK) × BindState w V SCtx Origin D =>
          (st.2, (st.1, st.2.certs.map BindCert.tag))) =
      ProbComp.eval ((fun x => (x.1.1, x.1.2, x.2)) <$>
        ((bindOracleM w P B pol ck crs ⟨true, none, none⟩ (sigOps P ck crs td)
          (.present i sctx req params s r) ρ).runState
            (sigGame P.sig).oracle).run (keys, ρ.certs.map BindCert.tag)) := by
  have hsigO : ∀ m st, ((sigGame P.sig).oracle m).run st =
      (sigGame P.sig).oracle m st := fun _ _ => rfl
  simp only [bindOracleM, simOps, sigOps, id_eq, BindState.recordPlant, reduceCtorEq, ↓reduceIte]
  cases pol.checkReq B.bodyHash req params with
  | none => simp [PMF.pure_map]
  | some sb =>
    dsimp only
    rcases ρ.clients[i]? with _ | _ | _
    · simp [PMF.pure_map]
    · simp [PMF.pure_map]
    dsimp only
    split
    · split
      · simp only [ProbOracleComp.runState_bind, ProbOracleComp.runState_sample,
          StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind, map_bind,
          ProbComp.eval_bind, PMF.map_bind]
        refine congrArg _ (funext fun _ => congrArg _ (funext fun ⟨_, _, _⟩ =>
          congrArg _ (funext fun _ => ?_)))
        split
        · split
          · split
            · simp only [ProbOracleComp.runState_bind, ProbOracleComp.runState_sample,
                ProbOracleComp.runState_query, StateT.run_bind, StateT.run_lift, hsigO]
              simp only [sigGame, bind_assoc, pure_bind, map_bind, ProbComp.eval_bind,
                PMF.map_bind]
              refine congrArg _ (funext fun _ => congrArg _ (funext fun _ => ?_))
              split_ifs <;> simp [PMF.pure_map]
            · simp [PMF.pure_map]
          · simp [PMF.pure_map]
        · simp [PMF.pure_map]
      · simp [PMF.pure_map]
    · simp [PMF.pure_map]

omit [DecidableEq V.Chal] in
private theorem eval_simBind_eq_sigRed_with [DecidableEq V.Salt] [Inhabited V.Sg] {Out : Type}
    (w : ℕ) (P : VoleActPrims w V)
    (B : SpendReqBinding SCtx Origin D V.Chal) (pol : VerifyPolicy Origin)
    (ck : V.CK) (crs : V.CRS) (td : V.Trap) (salt : V.Salt)
    (cand : BindState w V SCtx Origin D → Option (TagMsg w V × V.Sg))
    (A : V.SPK → ProbOracleComp
      (SpendSignQuery.Reply (w := w) (T := voleActTypes V) (SCtx := SCtx) (Origin := Origin)
        (D := D)) Out) :
    ProbComp.eval (P.sig.keyGen >>= fun keys =>
        (simBindGame w P B pol ck crs td keys ⟨true, none, none⟩ false none
          (fun _ ρ =>
            let fg := (cand ρ).getD (dummyForgery P ck salt)
            P.sig.verify keys.1 fg.1 fg.2 && decide (fg.1 ∉ ρ.certs.map BindCert.tag))).run A) =
      ProbComp.eval
        (((bindSigRedWith w P B pol ck crs td salt cand).game (sigGame P.sig)).run A) := by
  let G₀ : OracleGame _ ((V.SPK × V.SSK) × BindState w V SCtx Origin D) V.SPK Out :=
    { init := P.sig.keyGen >>= fun keys => pure (keys.1, (keys, BindState.empty keys.1))
      oracle := fun q st =>
        (fun z => (z.1, (st.1, z.2))) <$>
          bindOracleM w P B pol ck crs ⟨true, none, none⟩
            (simOps P ck crs td st.1.2 none false none) q st.2
      finish := fun _ st =>
        let fg := (cand st.2).getD (dummyForgery P ck salt)
        P.sig.verify st.1.1 fg.1 fg.2 && decide (fg.1 ∉ st.2.certs.map BindCert.tag) }
  have hlhs : ProbComp.eval (P.sig.keyGen >>= fun keys =>
        (simBindGame w P B pol ck crs td keys ⟨true, none, none⟩ false none
          (fun _ ρ =>
            let fg := (cand ρ).getD (dummyForgery P ck salt)
            P.sig.verify keys.1 fg.1 fg.2 && decide (fg.1 ∉ ρ.certs.map BindCert.tag))).run A) =
      ProbComp.eval (G₀.run A) := by
    simp only [OracleGame.run, G₀, simBindGame, bind_assoc, pure_bind, ProbComp.eval_bind]
    refine congrArg _ (funext fun keys => ?_)
    let Gk : OracleGame _ ((V.SPK × V.SSK) × BindState w V SCtx Origin D) V.SPK Out :=
      { init := pure (keys.1, (keys, BindState.empty keys.1))
        oracle := G₀.oracle
        finish := G₀.finish }
    have hr := OracleGame.eval_run_eq_of_represent
      (simBindGame w P B pol ck crs td keys ⟨true, none, none⟩ false none
        (fun o ρ => G₀.finish o (keys, ρ)))
      Gk (fun ρ => (keys, ρ))
      (by simp [simBindGame, Gk, PMF.pure_map])
      (fun q ρ => by simp [OracleGame.oracleLaw, simBindGame, Gk, G₀, ProbComp.eval_map]; rfl)
      (fun _ _ => rfl) A
    simpa only [OracleGame.run, simBindGame, Gk, G₀, pure_bind, ProbComp.eval_bind] using hr
  rw [hlhs]
  have hred : ∀ q st,
      ((bindSigRedWith (Out := Out) w P B pol ck crs td salt cand).game
        (sigGame P.sig)).oracle q st =
      (fun x => (x.1.1, x.1.2, x.2)) <$>
        (((bindSigRedWith (Out := Out) w P B pol ck crs td salt cand).handler q st.1).runState
          (sigGame P.sig).oracle).run st.2 := fun _ _ => rfl
  have hsigO : ∀ m s, ((sigGame P.sig).oracle m).run s =
      (sigGame P.sig).oracle m s := fun _ _ => rfl
  refine OracleGame.eval_run_eq_of_represent G₀
    ((bindSigRedWith (Out := Out) w P B pol ck crs td salt cand).game (sigGame P.sig))
    (fun st => (st.2, (st.1, st.2.certs.map BindCert.tag))) ?_ ?_ (fun _ _ => rfl) A
  · simp only [G₀, Reduction.game, bindSigRedWith, sigGame, bind_assoc, pure_bind,
      ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind, PMF.pure_map]
    rfl
  · intro q ⟨keys, ρ⟩
    simp only [OracleGame.oracleLaw, G₀, hred]
    cases q with
    | issue =>
      simp only [bindSigRedWith, bindOracleM, simOps, sigOps, id_eq, BindState.recordPlant,
        reduceCtorEq, ↓reduceIte, ProbOracleComp.runState_bind,
        ProbOracleComp.runState_sample, ProbOracleComp.runState_query, StateT.run_bind,
        StateT.run_lift, hsigO]
      simp only [sigGame, bind_assoc, pure_bind, map_bind, ProbComp.eval_bind, PMF.map_bind]
      refine congrArg _ (funext fun _ => congrArg _ (funext fun ⟨_, _, _⟩ =>
        congrArg _ (funext fun _ => congrArg _ (funext fun _ => ?_))))
      split_ifs <;> simp [PMF.pure_map]
    | spendSign i sctx req params s =>
      simp only [bindSigRedWith, bindOracleM, simOps, sigOps, id_eq]
      cases pol.checkReq B.bodyHash req params with
      | none => simp [PMF.pure_map]
      | some sb =>
        dsimp only
        rcases ρ.clients[i]? with _ | _ | _
        · simp [PMF.pure_map]
        · simp [PMF.pure_map]
        dsimp only
        split_ifs
        · simp only [ProbOracleComp.runState_bind, ProbOracleComp.runState_sample,
            ProbOracleComp.runState_pure, StateT.run_bind, StateT.run_lift, StateT.run_pure,
            bind_assoc, pure_bind, map_bind, map_pure, ProbComp.eval_bind, PMF.map_bind]
          refine congrArg _ (funext fun _ => congrArg _ (funext fun _ =>
            congrArg _ (funext fun _ => by simp [PMF.pure_map])))
        · simp [PMF.pure_map]
        · simp [PMF.pure_map]
    | present i sctx req params s r =>
      exact map_sigRed_present w P B pol ck crs td keys ρ i sctx req params s r
    | submit =>
      simp only [bindSigRedWith, bindOracleM]
      split
      · simp [PMF.pure_map]
      · split_ifs <;> simp [PMF.pure_map]
    | corruptClient i =>
      simp only [bindSigRedWith, bindOracleM]
      rcases ρ.clients[i]? with _ | _ | _ <;> simp [PMF.pure_map]
    | rawIssue | refund | finalize =>
      simp [bindSigRedWith, bindOracleM, PMF.pure_map]

private theorem eval_simBind_eq_sigRed [DecidableEq V.Salt] [Inhabited V.Sg] {Out : Type} (w : ℕ)
    (P : VoleActPrims w V) (E : Extractor V.CRS ExtTrap (SpendStmt V) (SpendWit V) V.Pi)
    (B : SpendReqBinding SCtx Origin D V.Chal) (pol : VerifyPolicy Origin)
    (ck : V.CK) (crs : V.CRS) (td : V.Trap) (etd : ExtTrap) (salt : V.Salt)
    (A : V.SPK → ProbOracleComp
      (SpendSignQuery.Reply (w := w) (T := voleActTypes V) (SCtx := SCtx) (Origin := Origin)
        (D := D)) Out) :
    ProbComp.eval (P.sig.keyGen >>= fun keys =>
        (simBindGame w P B pol ck crs td keys ⟨true, none, none⟩ false none
          (fun _ ρ =>
            let fg := (ρ.sigCandidate w P E ck crs etd B).getD (dummyForgery P ck salt)
            P.sig.verify keys.1 fg.1 fg.2 && decide (fg.1 ∉ ρ.certs.map BindCert.tag))).run A) =
      ProbComp.eval (((bindSigRed w P E B pol ck crs td etd salt).game (sigGame P.sig)).run A) :=
  eval_simBind_eq_sigRed_with w P B pol ck crs td salt
    (fun ρ => ρ.sigCandidate w P E ck crs etd B) A

end SeSigColl

/-! ### Step 5: Single-query hiding + binding reduction for opening an unrevealed commitment -/

section OpenHop

variable [DecidableEq V.Chal] {ExtTrap : Type}

/-- `BindOps` planting a single `hideGame` challenge `(msg, flipMsg hw msg)` at `id = j`. -/
def hideOps {w : ℕ} (hw : 1 < 2 ^ w) (P : VoleActPrims w V) (ck : V.CK) (crs : V.CRS)
    (td : V.Trap) (ssk : V.SSK) (j : ℕ) :
    BindOps w V (ProbOracleComp (fun _ : ComMsg w V × ComMsg w V => V.Com)) where
  lift := ProbOracleComp.sample
  commitAt id msg :=
    if id = j then do
      let c ← ProbOracleComp.query (msg, flipMsg hw msg)
      pure (c, default, default)
    else do
      let o ← ProbOracleComp.sample P.com.openGen
      pure (P.com.com ck msg o, o, default)
  simProve stmt := ProbOracleComp.sample (P.nizk.simProve crs td stmt)
  sign τ := ProbOracleComp.sample (P.sig.sign ssk τ)

/-- Generic single-query commitment-hiding reduction parameterized by accepted-spend predicate
`pred`. Guesses `j* ∈ Fin q` (returning `false` when `q = 0`) and plants `(m*, flipMsg hw m*)`
solely at creation index `j*`. -/
noncomputable def bindHideReductionWith {Out : Type} (w : ℕ) (hw : 1 < 2 ^ w)
    (P : VoleActPrims w V) (seSetup : ProbComp ((V.CRS × V.Trap) × ExtTrap))
    (E : Extractor V.CRS ExtTrap (SpendStmt V) (SpendWit V) V.Pi)
    (B : SpendReqBinding SCtx Origin D V.Chal) (pol : VerifyPolicy Origin)
    (pred : List (TrackedNote (voleActTypes V)) → Finset ℕ →
      List (SignedSpend (voleActTypes V) SCtx Origin D) →
      AcceptedSpend (voleActTypes V) SCtx Origin D → Bool)
    (q : ℕ) (A : SpendSignAdversary w (voleActTypes V) SCtx Origin D Out) :
    V.CK → ProbOracleComp (fun _ : ComMsg w V × ComMsg w V => V.Com) Bool :=
  fun ck =>
    match q with
    | 0 => pure false
    | k + 1 => do
      let s ← ProbOracleComp.sample seSetup
      let ks ← ProbOracleComp.sample P.sig.keyGen
      let j ← ProbOracleComp.sample (ProbComp.unifFin k)
      let z ← (ProbOracleComp.simulateState
        (bindOracleM w P B pol ck s.1.1 ⟨false, some j.val, some j.val⟩
          (hideOps hw P ck s.1.1 s.1.2 ks.2 j.val))
        (A (ck, s.1.1) ks.1)).run (BindState.empty ks.1)
      pure (z.2.openAtPlantedWith w P E ck s.1.1 s.2 B pred j.val)

/-- **Single-query commitment-hiding reduction for `actBindAdv_voleAct_le`.** Guesses `j* ∈ Fin q`
(returning `false` when `q = 0`) and plants `(m*, flipMsg hw m*)` solely at creation index `j*`.
Invokes `seSetup`, `P.nizk.simProve`, and `E` internally; makes **at most `1`** `hideGame` query. -/
noncomputable def bindHideReduction {Out : Type} (w : ℕ) (hw : 1 < 2 ^ w) (P : VoleActPrims w V)
    (seSetup : ProbComp ((V.CRS × V.Trap) × ExtTrap))
    (E : Extractor V.CRS ExtTrap (SpendStmt V) (SpendWit V) V.Pi)
    (B : SpendReqBinding SCtx Origin D V.Chal) (pol : VerifyPolicy Origin) (q : ℕ)
    (A : SpendSignAdversary w (voleActTypes V) SCtx Origin D Out) :
    V.CK → ProbOracleComp (fun _ : ComMsg w V × ComMsg w V => V.Com) Bool :=
  bindHideReductionWith w hw P seSetup E B pol (bindChangedPred B) q A

/-- **Single-query commitment-hiding reduction for `actBindComAdv_voleAct_le`.** Makes at most `1`
`hideGame` query; invokes `seSetup`, `P.nizk.simProve`, and `E` internally. -/
noncomputable def bindComHideReduction {Out : Type} (w : ℕ) (hw : 1 < 2 ^ w)
    (P : VoleActPrims w V) (seSetup : ProbComp ((V.CRS × V.Trap) × ExtTrap))
    (E : Extractor V.CRS ExtTrap (SpendStmt V) (SpendWit V) V.Pi)
    (B : SpendReqBinding SCtx Origin D V.Chal) (pol : VerifyPolicy Origin) (q : ℕ)
    (A : SpendSignAdversary w (voleActTypes V) SCtx Origin D Out) :
    V.CK → ProbOracleComp (fun _ : ComMsg w V × ComMsg w V => V.Com) Bool :=
  bindHideReductionWith w hw P seSetup E B pol (bindChangedComPred B) q A

/-- **Single-query commitment-hiding reduction for `actBindPresAdv_voleAct_le`.** Makes at most `1`
`hideGame` query; invokes `seSetup`, `P.nizk.simProve`, and `E` internally. -/
noncomputable def bindPresHideReduction [DecidableEq V.Pi] {Out : Type} (w : ℕ) (hw : 1 < 2 ^ w)
    (P : VoleActPrims w V) (seSetup : ProbComp ((V.CRS × V.Trap) × ExtTrap))
    (E : Extractor V.CRS ExtTrap (SpendStmt V) (SpendWit V) V.Pi)
    (B : SpendReqBinding SCtx Origin D V.Chal) (pol : VerifyPolicy Origin) (q : ℕ)
    (A : SpendSignAdversary w (voleActTypes V) SCtx Origin D Out) :
    V.CK → ProbOracleComp (fun _ : ComMsg w V × ComMsg w V => V.Com) Bool :=
  bindHideReductionWith w hw P seSetup E B pol (bindChangedPresPred B) q A

/-- Generic planted-commitment binding reduction parameterized by accepted-spend predicate
`pred`. -/
noncomputable def bindOpenCollReductionWith {Out : Type} (w : ℕ) (hw : 1 < 2 ^ w)
    (P : VoleActPrims w V) (seSetup : ProbComp ((V.CRS × V.Trap) × ExtTrap))
    (E : Extractor V.CRS ExtTrap (SpendStmt V) (SpendWit V) V.Pi)
    (B : SpendReqBinding SCtx Origin D V.Chal) (pol : VerifyPolicy Origin)
    (pred : List (TrackedNote (voleActTypes V)) → Finset ℕ →
      List (SignedSpend (voleActTypes V) SCtx Origin D) →
      AcceptedSpend (voleActTypes V) SCtx Origin D → Bool)
    (q : ℕ) (A : SpendSignAdversary w (voleActTypes V) SCtx Origin D Out) :
    V.CK → ProbComp (Commitment.BindingCollision (ComMsg w V) V.Com V.Opn) :=
  fun ck =>
    match q with
    | 0 => pure (dummyCollision P ck)
    | k + 1 =>
      seSetup >>= fun s => P.sig.keyGen >>= fun ks => ProbComp.unifFin k >>= fun j =>
        (simBindGame w P B pol ck s.1.1 s.1.2 ks ⟨false, some j.val, some j.val⟩ true
          (some (flipMsg hw)) (fun _ _ => false)).exec (A (ck, s.1.1)) >>= fun z =>
          pure <| match z.2.planted, z.2.extractFirstWith w P E ck s.1.1 s.2 B pred with
            | some (m, c), some p => ⟨c, m, p.val.2.opn, flipMsg hw m, z.2.plantedOpn⟩
            | _, _ => dummyCollision P ck

/-- **Planted-commitment binding reduction for `actBindAdv_voleAct_le`.** Runs the flipped world
(committing to `flipMsg hw m*` at `j*`) and pairs the extracted opening to `m*` with the planted
opening to `flipMsg hw m*`. Invokes `seSetup`, `P.nizk.simProve`, and `E` internally. -/
noncomputable def bindOpenCollReduction {Out : Type} (w : ℕ) (hw : 1 < 2 ^ w)
    (P : VoleActPrims w V) (seSetup : ProbComp ((V.CRS × V.Trap) × ExtTrap))
    (E : Extractor V.CRS ExtTrap (SpendStmt V) (SpendWit V) V.Pi)
    (B : SpendReqBinding SCtx Origin D V.Chal) (pol : VerifyPolicy Origin) (q : ℕ)
    (A : SpendSignAdversary w (voleActTypes V) SCtx Origin D Out) :
    V.CK → ProbComp (Commitment.BindingCollision (ComMsg w V) V.Com V.Opn) :=
  bindOpenCollReductionWith w hw P seSetup E B pol (bindChangedPred B) q A

/-- **Planted-commitment binding reduction for `actBindComAdv_voleAct_le`.** Invokes `seSetup`,
`P.nizk.simProve`, and `E` internally. -/
noncomputable def bindComOpenCollReduction {Out : Type} (w : ℕ) (hw : 1 < 2 ^ w)
    (P : VoleActPrims w V) (seSetup : ProbComp ((V.CRS × V.Trap) × ExtTrap))
    (E : Extractor V.CRS ExtTrap (SpendStmt V) (SpendWit V) V.Pi)
    (B : SpendReqBinding SCtx Origin D V.Chal) (pol : VerifyPolicy Origin) (q : ℕ)
    (A : SpendSignAdversary w (voleActTypes V) SCtx Origin D Out) :
    V.CK → ProbComp (Commitment.BindingCollision (ComMsg w V) V.Com V.Opn) :=
  bindOpenCollReductionWith w hw P seSetup E B pol (bindChangedComPred B) q A

/-- **Planted-commitment binding reduction for `actBindPresAdv_voleAct_le`.** Invokes `seSetup`,
`P.nizk.simProve`, and `E` internally. -/
noncomputable def bindPresOpenCollReduction [DecidableEq V.Pi] {Out : Type} (w : ℕ) (hw : 1 < 2 ^ w)
    (P : VoleActPrims w V) (seSetup : ProbComp ((V.CRS × V.Trap) × ExtTrap))
    (E : Extractor V.CRS ExtTrap (SpendStmt V) (SpendWit V) V.Pi)
    (B : SpendReqBinding SCtx Origin D V.Chal) (pol : VerifyPolicy Origin) (q : ℕ)
    (A : SpendSignAdversary w (voleActTypes V) SCtx Origin D Out) :
    V.CK → ProbComp (Commitment.BindingCollision (ComMsg w V) V.Com V.Opn) :=
  bindOpenCollReductionWith w hw P seSetup E B pol (bindChangedPresPred B) q A

private def hideBudget (j n : ℕ) : ℕ := if j < n then 0 else 1

private theorem budget_mono_nextId {j n₀ n₁ : ℕ} (h : n₀ ≤ n₁) :
    hideBudget j n₁ ≤ hideBudget j n₀ := by
  unfold hideBudget; split_ifs <;> omega

omit [DecidableEq V.Chal] in
private theorem isQueryBounded_bindHideReductionWith {Out : Type} (w : ℕ) (hw : 1 < 2 ^ w)
    (P : VoleActPrims w V) (seSetup : ProbComp ((V.CRS × V.Trap) × ExtTrap))
    (E : Extractor V.CRS ExtTrap (SpendStmt V) (SpendWit V) V.Pi)
    (B : SpendReqBinding SCtx Origin D V.Chal) (pol : VerifyPolicy Origin)
    (pred : List (TrackedNote (voleActTypes V)) → Finset ℕ →
      List (SignedSpend (voleActTypes V) SCtx Origin D) →
      AcceptedSpend (voleActTypes V) SCtx Origin D → Bool)
    (q : ℕ) (A : SpendSignAdversary w (voleActTypes V) SCtx Origin D Out) (ck : V.CK) :
    (bindHideReductionWith w hw P seSetup E B pol pred q A ck).IsQueryBounded 1 := by
  cases q with
  | zero => exact .pure false 1
  | succ k =>
    simp only [bindHideReductionWith]
    refine ProbOracleComp.isCostBounded_sample_bind fun s =>
      ProbOracleComp.isCostBounded_sample_bind fun ks =>
        ProbOracleComp.isCostBounded_sample_bind fun j => ?_
    have hcommit : ∀ {β : Type} (id : ℕ) (msg : ComMsg w V)
        (cont : V.Com × V.Opn × V.Opn →
          ProbOracleComp (fun _ : ComMsg w V × ComMsg w V => V.Com) β),
        (∀ x, (cont x).IsQueryBounded (hideBudget j.val (id + 1))) →
        ((hideOps hw P ck s.1.1 s.1.2 ks.2 j.val).commitAt id msg >>= cont).IsQueryBounded
          (hideBudget j.val id) := by
      intro β id msg cont hc
      simp only [hideOps]
      by_cases hid : id = j.val
      · subst hid
        have h0 : ¬(j.val < j.val) := Nat.lt_irrefl j.val
        have h1 : j.val < j.val + 1 := Nat.lt_succ_self j.val
        simp only [hideBudget, ↓reduceIte, h0, bind_assoc, pure_bind]
        refine ProbOracleComp.isCostBounded_query_bind (n := 0) fun c => ?_
        simpa only [hideBudget, h1, ↓reduceIte] using hc (c, default, default)
      · simp only [hid, ↓reduceIte, bind_assoc, pure_bind]
        exact ProbOracleComp.isCostBounded_sample_bind fun o =>
          (hc _).mono (budget_mono_nextId (Nat.le_succ id))
    have hsim := simulateState_isQueryBounded_once
      (bindOracleM w P B pol ck s.1.1 ⟨false, some j.val, some j.val⟩
        (hideOps hw P ck s.1.1 s.1.2 ks.2 j.val))
      (fun ρ => j.val < ρ.nextId)
      (fun qry ρ {β} cont hk => by
        have hk' : ∀ x, (cont x).IsQueryBounded (hideBudget j.val x.2.nextId) := hk
        have hkp : ∀ x, x.2.nextId = ρ.nextId + 1 →
            (cont x).IsQueryBounded (hideBudget j.val (ρ.nextId + 1)) := fun x hx => hx ▸ hk' x
        change (_ >>= cont).IsQueryBounded (hideBudget j.val ρ.nextId)
        cases qry with
        | issue =>
          simp only [bindOracleM, bind_assoc]
          refine ProbOracleComp.isCostBounded_sample_bind fun _ =>
            hcommit ρ.nextId _ _ fun ⟨_, _, _⟩ =>
              ProbOracleComp.isCostBounded_sample_bind fun _ =>
                ProbOracleComp.isCostBounded_sample_bind fun _ => ?_
          split <;> (rw [pure_bind]; exact hkp _ (by simp [recordPlant_nextId]))
        | spendSign =>
          simp only [bindOracleM, hideOps]
          split
          · rw [pure_bind]; exact hk' _
          · split
            · split
              · split
                · simp only [bind_assoc, pure_bind]
                  exact ProbOracleComp.isCostBounded_sample_bind fun _ =>
                    ProbOracleComp.isCostBounded_sample_bind fun _ =>
                      ProbOracleComp.isCostBounded_sample_bind fun _ => hk' _
                · rw [pure_bind]; exact hk' _
              · rw [pure_bind]; exact hk' _
            · rw [pure_bind]; exact hk' _
        | present =>
          simp only [bindOracleM]
          split
          · rw [pure_bind]; exact hk' _
          · split
            · split
              · split
                · simp only [bind_assoc]
                  refine ProbOracleComp.isCostBounded_sample_bind fun _ =>
                    hcommit ρ.nextId _ _ fun ⟨_, _, _⟩ =>
                      ProbOracleComp.isCostBounded_sample_bind fun _ => ?_
                  split
                  · split
                    · split
                      · simp only [bind_assoc]
                        refine ProbOracleComp.isCostBounded_sample_bind fun _ =>
                          ProbOracleComp.isCostBounded_sample_bind fun _ => ?_
                        split
                        · split <;> (rw [pure_bind]; exact hkp _ (by simp [recordPlant_nextId]))
                        · rw [pure_bind]; exact hkp _ (by simp [recordPlant_nextId])
                      · rw [pure_bind]; exact hkp _ (by simp [recordPlant_nextId])
                    · rw [pure_bind]; exact hkp _ (by simp [recordPlant_nextId])
                  · rw [pure_bind]; exact hkp _ (by simp [recordPlant_nextId])
                · rw [pure_bind]; exact (hk' _).mono (budget_mono_nextId (Nat.le_succ _))
              · rw [pure_bind]; exact hk' _
            · rw [pure_bind]; exact hk' _
        | submit =>
          simp only [bindOracleM]
          repeat' split
          all_goals (rw [pure_bind]; exact hk' _)
        | corruptClient _ =>
          simp only [bindOracleM]
          split <;> (rw [pure_bind]; exact hk' _)
        | rawIssue | refund | finalize =>
          simp only [bindOracleM, pure_bind]; exact hk' _)
      (A (ck, s.1.1) ks.1) (BindState.empty ks.1)
    have h0 : (if j.val < (BindState.empty (w := w) (V := V) (SCtx := SCtx) (Origin := Origin)
        (D := D) ks.1).nextId then 0 else 1) = 1 := by simp [BindState.empty]
    rw [h0] at hsim
    have hb := hsim.bind fun z =>
      OracleComp.IsCostBounded.pure (z.2.openAtPlantedWith w P E ck s.1.1 s.2 B pred j.val) 0
    exact hb.mono (le_of_eq (Nat.add_zero 1))

/-- **`bindHideReduction` makes at most `1` `hideGame` query** (regardless of `q` or `A`). -/
theorem isQueryBounded_bindHideReduction {Out : Type} (w : ℕ) (hw : 1 < 2 ^ w)
    (P : VoleActPrims w V) (seSetup : ProbComp ((V.CRS × V.Trap) × ExtTrap))
    (E : Extractor V.CRS ExtTrap (SpendStmt V) (SpendWit V) V.Pi)
    (B : SpendReqBinding SCtx Origin D V.Chal) (pol : VerifyPolicy Origin) (q : ℕ)
    (A : SpendSignAdversary w (voleActTypes V) SCtx Origin D Out) (ck : V.CK) :
    (bindHideReduction w hw P seSetup E B pol q A ck).IsQueryBounded 1 :=
  isQueryBounded_bindHideReductionWith w hw P seSetup E B pol _ q A ck

/-- **`bindComHideReduction` makes at most `1` `hideGame` query** (regardless of `q` or `A`). -/
theorem isQueryBounded_bindComHideReduction {Out : Type} (w : ℕ) (hw : 1 < 2 ^ w)
    (P : VoleActPrims w V) (seSetup : ProbComp ((V.CRS × V.Trap) × ExtTrap))
    (E : Extractor V.CRS ExtTrap (SpendStmt V) (SpendWit V) V.Pi)
    (B : SpendReqBinding SCtx Origin D V.Chal) (pol : VerifyPolicy Origin) (q : ℕ)
    (A : SpendSignAdversary w (voleActTypes V) SCtx Origin D Out) (ck : V.CK) :
    (bindComHideReduction w hw P seSetup E B pol q A ck).IsQueryBounded 1 :=
  isQueryBounded_bindHideReductionWith w hw P seSetup E B pol _ q A ck

/-- **`bindPresHideReduction` makes at most `1` `hideGame` query** (regardless of `q` or `A`). -/
theorem isQueryBounded_bindPresHideReduction [DecidableEq V.Pi] {Out : Type} (w : ℕ)
    (hw : 1 < 2 ^ w)
    (P : VoleActPrims w V) (seSetup : ProbComp ((V.CRS × V.Trap) × ExtTrap))
    (E : Extractor V.CRS ExtTrap (SpendStmt V) (SpendWit V) V.Pi)
    (B : SpendReqBinding SCtx Origin D V.Chal) (pol : VerifyPolicy Origin) (q : ℕ)
    (A : SpendSignAdversary w (voleActTypes V) SCtx Origin D Out) (ck : V.CK) :
    (bindPresHideReduction w hw P seSetup E B pol q A ck).IsQueryBounded 1 :=
  isQueryBounded_bindHideReductionWith w hw P seSetup E B pol _ q A ck

/-- Erase the stored opening of `id = j` in a single client slot (`eraseOpn` applies this to
`clients` and `eraseCertOpn` to `certs` only). -/
private def eraseSlotOpn (j : ℕ) :
    Option (ℕ × V.Ctx × VCred V) → Option (ℕ × V.Ctx × VCred V)
  | none => none
  | some (id, ctx, cred) =>
    some (id, ctx, if id = j then { cred with opn := default } else cred)

private def eraseCertOpn {w : ℕ} (j : ℕ) (c : BindCert w V) : BindCert w V :=
  if c.id = j then { c with opn := default } else c

private def eraseOpn {w : ℕ} (j : ℕ) (ρ : BindState w V SCtx Origin D) :
    BindState w V SCtx Origin D :=
  { ρ with
    clients := ρ.clients.map (eraseSlotOpn j)
    certs := ρ.certs.map (eraseCertOpn j) }

omit [DecidableEq V.Chal] in
/-- Hop 5a: drop `credOpens` (exact under `BindInv`). -/
private theorem eval_drop_checkOpens {Out : Type} {w : ℕ} {P : VoleActPrims w V}
    (hsig : P.sig.Correct) (B : SpendReqBinding SCtx Origin D V.Chal) (pol : VerifyPolicy Origin)
    (ck : V.CK) (crs : V.CRS) (td : V.Trap) {keys : V.SPK × V.SSK}
    (hkeys : keys ∈ (ProbComp.eval P.sig.keyGen).support)
    (fin : Out → BindState w V SCtx Origin D → Bool)
    (A : V.SPK → ProbOracleComp
      (SpendSignQuery.Reply (w := w) (T := voleActTypes V) (SCtx := SCtx) (Origin := Origin)
        (D := D)) Out) :
    ProbComp.eval ((simBindGame w P B pol ck crs td keys ⟨true, none, none⟩ false none fin).run A) =
      ProbComp.eval ((simBindGame w P B pol ck crs td keys ⟨false, none, none⟩ false none fin).run
        A) := by
  have hlaw := OracleGame.law_map_of_represent_of_invariant
    (simBindGame w P B pol ck crs td keys ⟨true, none, none⟩ false none fin)
    (simBindGame w P B pol ck crs td keys ⟨false, none, none⟩ false none fin)
    id (BindInv w P B ck crs keys.1)
    (by simp [simBindGame, Prod.map_id])
    (fun ps hps => by
      simp only [simBindGame, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hps
      subst hps; exact ⟨rfl, by simp [BindState.empty], by simp [BindState.empty],
        by simp [BindState.empty], by simp [BindState.empty], by simp [BindState.empty],
        by simp [BindState.empty]⟩)
    (fun q ρ hρ => ⟨?_, bindInv_step hsig B pol ck crs td hkeys q hρ⟩) A
  · rw [OracleGame.eval_run, OracleGame.eval_run, ← hlaw, PMF.map_comp]; rfl
  · simp only [Prod.map_id, PMF.map_id, id_eq, OracleGame.oracleLaw, simBindGame]
    cases q with
    | spendSign i sctx req params s =>
      simp only [bindOracleM, Bool.false_eq_true, false_implies, true_implies, true_and]
      cases pol.checkReq B.bodyHash req params with
      | none => rfl
      | some sb =>
        dsimp only
        rcases hci : ρ.clients[i]? with _ | _ | ⟨id, ctx, cred⟩ <;> try rfl
        have hop := (hρ.live_ok id ctx cred (List.mem_of_getElem? hci)).2
        dsimp only
        by_cases hs : s ≤ (vcredBal w cred).val
        · rw [ite_eq_left hs, ite_eq_left hs]
          by_cases hok : credOk w .full P ρ.pk ctx cred s
          · rw [dite_eq_left ⟨hop, hok⟩, dite_eq_left hok]
          · rw [dite_eq_right (fun h => hok h.2), dite_eq_right hok]
        · rw [ite_eq_right hs, ite_eq_right hs]
    | present i sctx req params s r =>
      simp only [bindOracleM, Bool.false_eq_true, false_implies, true_implies, true_and]
      cases pol.checkReq B.bodyHash req params with
      | none => rfl
      | some sb =>
        dsimp only
        rcases hci : ρ.clients[i]? with _ | _ | ⟨id, ctx, cred⟩ <;> try rfl
        have hop := (hρ.live_ok id ctx cred (List.mem_of_getElem? hci)).2
        dsimp only
        by_cases hu : ((vcredBal w cred).update s r).isSome = true
        · rw [ite_eq_left hu, ite_eq_left hu]
          by_cases hok : credOk w .full P ρ.pk ctx cred s
          · rw [dite_eq_left ⟨hop, hok⟩, dite_eq_left hok]
          · rw [dite_eq_right (fun h => hok h.2), dite_eq_right hok]
        · rw [ite_eq_right hu, ite_eq_right hu]
    | _ => rfl

omit [DecidableEq V.Chal] in
/-- Hop 5b: mask `corruptClient` on `j` (exact on `openAtCertWith j` via `IdenticalUntilBad`). -/
private theorem eval_mask_corrupt_with {Out : Type} (w : ℕ) (P : VoleActPrims w V)
    (E : Extractor V.CRS ExtTrap (SpendStmt V) (SpendWit V) V.Pi)
    (B : SpendReqBinding SCtx Origin D V.Chal) (pol : VerifyPolicy Origin)
    (ck : V.CK) (crs : V.CRS) (td : V.Trap) (etd : ExtTrap) (keys : V.SPK × V.SSK)
    (pred : List (TrackedNote (voleActTypes V)) → Finset ℕ →
      List (SignedSpend (voleActTypes V) SCtx Origin D) →
      AcceptedSpend (voleActTypes V) SCtx Origin D → Bool)
    (j : ℕ)
    (A : V.SPK → ProbOracleComp
      (SpendSignQuery.Reply (w := w) (T := voleActTypes V) (SCtx := SCtx) (Origin := Origin)
        (D := D)) Out) :
    let fin : Out → BindState w V SCtx Origin D → Bool :=
      fun _ ρ => ρ.openAtCertWith w P E ck crs etd B pred j
    ProbComp.eval ((simBindGame w P B pol ck crs td keys ⟨false, none, none⟩ false none fin).run
        A) true =
      ProbComp.eval ((simBindGame w P B pol ck crs td keys ⟨false, some j, none⟩ false none fin).run
        A) true := by
  dsimp only
  let G (mid : Option ℕ) :=
    simBindGame (Out := Out) w P B pol ck crs td keys ⟨false, mid, none⟩ false none
      (fun _ ρ => ρ.openAtCertWith w P E ck crs etd B pred j)
  rw [OracleGame.eval_run_true, OracleGame.eval_run_true]
  refine OracleGame.toOuterMeasure_law_eq_of_identicalUntilBad (G none) (G (some j))
    (fun ρ => j ∈ ρ.revealed) rfl ?_ A _ fun z hz => ?_
  · have hmono (mid : Option ℕ) (q : SpendSignQuery w (voleActTypes V) SCtx Origin D)
        (ρ : BindState w V SCtx Origin D) (hj : j ∈ ρ.revealed) :
        ∀ x ∈ ((G mid).oracleLaw q ρ).support, j ∈ x.2.revealed := by
      intro x hx
      cases q with
      | issue =>
        simp only [G, OracleGame.oracleLaw, simBindGame, bindOracleM, simOps, id_eq] at hx
        supp_cases hx with ⟨_, _, -, _, _, -, hx⟩
        split at hx <;> supp_cases hx <;> simpa [recordPlant_revealed] using hj
      | spendSign =>
        simp only [G, OracleGame.oracleLaw, simBindGame, bindOracleM, simOps, id_eq] at hx
        split at hx
        · supp_cases hx; exact hj
        · split at hx
          · split_ifs at hx
            · supp_cases hx with ⟨_, _, -, _, -, rfl⟩; exact hj
            · supp_cases hx; exact hj
            · supp_cases hx; exact hj
          · supp_cases hx; exact hj
      | present =>
        simp only [G, OracleGame.oracleLaw, simBindGame, bindOracleM, simOps, id_eq] at hx
        split at hx
        · supp_cases hx; exact hj
        · split at hx
          · split at hx
            · split at hx
              · supp_cases hx with ⟨_, _, -, _, -, hx⟩
                split at hx
                · split at hx
                  · split at hx
                    · supp_cases hx with ⟨_, _, -, hx⟩
                      split at hx
                      · split at hx <;> supp_cases hx <;> simpa [recordPlant_revealed] using hj
                      · supp_cases hx; simpa [recordPlant_revealed] using hj
                    · supp_cases hx; simpa [recordPlant_revealed] using hj
                  · supp_cases hx; simpa [recordPlant_revealed] using hj
                · supp_cases hx; simpa [recordPlant_revealed] using hj
              · supp_cases hx; exact hj
            · supp_cases hx; exact hj
          · supp_cases hx; exact hj
      | submit =>
        simp only [G, OracleGame.oracleLaw, simBindGame, bindOracleM] at hx
        repeat' split at hx
        all_goals (supp_cases hx; exact hj)
      | corruptClient i =>
        simp only [G, OracleGame.oracleLaw, simBindGame, bindOracleM] at hx
        split at hx <;> supp_cases hx
        · exact Finset.mem_insert_of_mem hj
        · exact hj
      | rawIssue | refund | finalize =>
        simp only [G, OracleGame.oracleLaw, simBindGame, bindOracleM] at hx
        supp_cases hx; exact hj
    refine ProbOracleComp.identicalUntilBad_iff.mpr ⟨?_, hmono none, hmono (some j)⟩
    intro q ρ _ a ρ' hnot
    cases q with
    | corruptClient i =>
      simp only [G, OracleGame.oracleLaw, simBindGame, bindOracleM]
      rcases ρ.clients[i]? with _ | _ | ⟨id, ctx, cred⟩ <;> try rfl
      by_cases hid : j = id
      · subst hid
        have hz (mid : Option ℕ) :
            ProbComp.eval (pure (some (if mid = some j then { cred with opn := default } else cred),
              { ρ with revealed := insert j ρ.revealed })) (a, ρ') = 0 := by
          refine (PMF.apply_eq_zero_iff _ _).mpr fun hm => hnot ?_
          rw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hm
          obtain ⟨-, rfl⟩ := Prod.mk.inj hm
          exact Finset.mem_insert_self j ρ.revealed
        exact (hz none).trans (hz (some j)).symm
      · simp [hid]
    | _ => rfl
  · simp only [Set.mem_ofPred_eq, simBindGame, BindState.openAtCertWith, Bool.and_eq_true,
      decide_eq_true_eq] at hz
    exact hz.1

omit [DecidableEq V.Chal] in
/-- Hop 5c (part 1): recording `planted` at `j` does not alter `openAtCertWith j`. -/
private theorem eval_track_planted_eq_with {Out : Type} (w : ℕ) (P : VoleActPrims w V)
    (E : Extractor V.CRS ExtTrap (SpendStmt V) (SpendWit V) V.Pi)
    (B : SpendReqBinding SCtx Origin D V.Chal) (pol : VerifyPolicy Origin)
    (ck : V.CK) (crs : V.CRS) (td : V.Trap) (etd : ExtTrap) (keys : V.SPK × V.SSK)
    (pred : List (TrackedNote (voleActTypes V)) → Finset ℕ →
      List (SignedSpend (voleActTypes V) SCtx Origin D) →
      AcceptedSpend (voleActTypes V) SCtx Origin D → Bool)
    (j : ℕ)
    (A : V.SPK → ProbOracleComp
      (SpendSignQuery.Reply (w := w) (T := voleActTypes V) (SCtx := SCtx) (Origin := Origin)
        (D := D)) Out) :
    ProbComp.eval ((simBindGame w P B pol ck crs td keys ⟨false, some j, some j⟩ false none
        (fun _ ρ => ρ.openAtCertWith w P E ck crs etd B pred j)).run A) =
      ProbComp.eval ((simBindGame w P B pol ck crs td keys ⟨false, some j, none⟩ false none
        (fun _ ρ => ρ.openAtCertWith w P E ck crs etd B pred j)).run A) := by
  let dropP (ρ : BindState w V SCtx Origin D) : BindState w V SCtx Origin D :=
    { ρ with planted := none, plantedOpn := default }
  let G (pid : Option ℕ) :=
    simBindGame (Out := Out) w P B pol ck crs td keys ⟨false, some j, pid⟩ false none
      (fun _ ρ => ρ.openAtCertWith w P E ck crs etd B pred j)
  refine OracleGame.eval_run_eq_of_represent (G (some j)) (G none) dropP ?_ ?_ (fun _ _ => rfl) A
  · simp [G, simBindGame, BindState.empty, dropP, PMF.pure_map]
  · intro q ρ
    cases q with
    | issue =>
      by_cases hj : j = ρ.nextId <;>
        (simp only [G, OracleGame.oracleLaw, simBindGame, bindOracleM, simOps, simCommitAt, id_eq,
          BindState.recordPlant, dropP, Option.some.injEq, hj, Bool.false_eq_true, reduceCtorEq,
          ↓reduceIte, bind_assoc, pure_bind, ProbComp.eval_bind, PMF.map_bind];
         refine congrArg _ (funext fun _ => congrArg _ (funext fun _ =>
           congrArg _ (funext fun _ => congrArg _ (funext fun _ => ?_))));
         split_ifs <;> simp [PMF.pure_map])
    | spendSign i sctx req params s =>
      simp only [G, OracleGame.oracleLaw, simBindGame, bindOracleM, simOps, id_eq, dropP,
        Bool.false_eq_true, false_implies, true_and]
      cases pol.checkReq B.bodyHash req params with
      | none => simp [PMF.pure_map]
      | some sb =>
        dsimp only
        rcases ρ.clients[i]? with _ | _ | _
        · simp [PMF.pure_map]
        · simp [PMF.pure_map]
        dsimp only
        split_ifs
        · simp only [ProbComp.eval_bind, PMF.map_bind]
          refine congrArg _ (funext fun _ => congrArg _ (funext fun _ =>
            congrArg _ (funext fun _ => by simp [PMF.pure_map])))
        · simp [PMF.pure_map]
        · simp [PMF.pure_map]
    | present i sctx req params s r =>
      simp only [G, OracleGame.oracleLaw, simBindGame, bindOracleM, simOps, id_eq, dropP,
        Bool.false_eq_true, false_implies, true_and]
      cases pol.checkReq B.bodyHash req params with
      | none => simp [PMF.pure_map]
      | some sb =>
        dsimp only
        rcases ρ.clients[i]? with _ | _ | ⟨id, ctx, cred⟩
        · simp [PMF.pure_map]
        · simp [PMF.pure_map]
        dsimp only
        by_cases hupd : ((vcredBal w cred).update s r).isSome = true
        · rw [ite_eq_left hupd, ite_eq_left hupd]
          by_cases hok : credOk w .full P ρ.pk ctx cred s
          · rw [dite_eq_left hok, dite_eq_left hok]
            by_cases hj : j = ρ.nextId <;>
              (simp only [simCommitAt, BindState.recordPlant, Option.some.injEq, hj,
                Bool.false_eq_true, reduceCtorEq, ↓reduceIte, bind_assoc, pure_bind,
                ProbComp.eval_bind, PMF.map_bind];
               refine congrArg _ (funext fun _ => congrArg _ (funext fun _ =>
                 congrArg _ (funext fun _ => ?_)));
               split
               · split
                 · split
                   · simp only [ProbComp.eval_bind, PMF.map_bind]
                     refine congrArg _ (funext fun _ => congrArg _ (funext fun _ => ?_))
                     split_ifs <;> simp [PMF.pure_map]
                   · simp [PMF.pure_map]
                 · simp [PMF.pure_map]
               · simp [PMF.pure_map])
          · rw [dite_eq_right hok, dite_eq_right hok]; simp [PMF.pure_map]
        · rw [ite_eq_right hupd, ite_eq_right hupd]; simp [PMF.pure_map]
    | submit =>
      simp only [G, OracleGame.oracleLaw, simBindGame, bindOracleM, dropP]
      split
      · simp [PMF.pure_map]
      · split_ifs <;> simp [PMF.pure_map]
    | corruptClient i =>
      simp only [G, OracleGame.oracleLaw, simBindGame, bindOracleM, dropP]
      rcases ρ.clients[i]? with _ | _ | _ <;> simp [PMF.pure_map]
    | rawIssue | refund | finalize =>
      simp [G, OracleGame.oracleLaw, simBindGame, bindOracleM, dropP, PMF.pure_map]

omit [DecidableEq V.Chal] in
/-- Hop 5c: track `planted` at `j`, and weaken `openAtCertWith j` to `openAtPlantedWith j`. -/
private theorem eval_track_planted_le_with {Out : Type} (w : ℕ) (P : VoleActPrims w V)
    (E : Extractor V.CRS ExtTrap (SpendStmt V) (SpendWit V) V.Pi)
    (B : SpendReqBinding SCtx Origin D V.Chal) (pol : VerifyPolicy Origin)
    (ck : V.CK) (crs : V.CRS) (td : V.Trap) (etd : ExtTrap) (keys : V.SPK × V.SSK)
    (pred : List (TrackedNote (voleActTypes V)) → Finset ℕ →
      List (SignedSpend (voleActTypes V) SCtx Origin D) →
      AcceptedSpend (voleActTypes V) SCtx Origin D → Bool)
    (j : ℕ)
    (A : V.SPK → ProbOracleComp
      (SpendSignQuery.Reply (w := w) (T := voleActTypes V) (SCtx := SCtx) (Origin := Origin)
        (D := D)) Out) :
    ProbComp.eval ((simBindGame w P B pol ck crs td keys ⟨false, some j, none⟩ false none
        (fun _ ρ => ρ.openAtCertWith w P E ck crs etd B pred j)).run A) true ≤
      ProbComp.eval ((simBindGame w P B pol ck crs td keys ⟨false, some j, some j⟩ false none
        (fun _ ρ => ρ.openAtPlantedWith w P E ck crs etd B pred j)).run A) true := by
  rw [← eval_track_planted_eq_with w P E B pol ck crs td etd keys pred j A]
  let PInv (ρ : BindState w V SCtx Origin D) : Prop :=
    ∀ c ∈ ρ.certs, c.id < ρ.nextId ∧ (c.id = j → ρ.planted = some (c.msg, c.tag.1))
  have hkeep : ∀ {ρ ρ₁ : BindState w V SCtx Origin D}, PInv ρ →
      ρ₁.planted = ρ.planted →
      ∀ (m : ComMsg w V) (cm : V.Com) (oS : V.Opn),
        let pl := (ρ₁.recordPlant (some j) ρ.nextId m cm oS).planted
        (∀ c ∈ ρ.certs, c.id < ρ.nextId + 1 ∧ (c.id = j → pl = some (c.msg, c.tag.1))) ∧
        (ρ.nextId = j → pl = some (m, cm)) := by
    intro ρ ρ₁ hρ hpl m cm oS
    dsimp only [BindState.recordPlant]
    by_cases hj : j = ρ.nextId
    · simp only [Option.some.injEq, hj, ↓reduceIte]
      exact ⟨fun c hc => ⟨Nat.lt_succ_of_lt (hρ c hc).1, fun he =>
        absurd he (Nat.ne_of_lt (hρ c hc).1)⟩, fun _ => trivial⟩
    · simp only [Option.some.injEq, hj, ↓reduceIte, hpl]
      exact ⟨fun c hc => ⟨Nat.lt_succ_of_lt (hρ c hc).1, (hρ c hc).2⟩,
        fun he => absurd he.symm hj⟩
  have hinv := OracleGame.forall_mem_support_law
    (simBindGame w P B pol ck crs td keys ⟨false, some j, some j⟩ false none
      (fun (_ : Out) _ => false)) PInv
    (fun ps hps => by
      simp only [simBindGame, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hps
      subst hps; simp [PInv, BindState.empty])
    (fun q ρ hρ z hz => by
      cases q with
      | issue ctx c =>
        simp only [OracleGame.oracleLaw, simBindGame, bindOracleM, simOps, id_eq] at hz
        supp_cases hz with ⟨nf, co, -, _, _, -, hz⟩
        have hk := hkeep (ρ₁ := { ρ with nextId := ρ.nextId + 1 }) hρ rfl
          (nf, ctx, ⟨0, Nat.two_pow_pos w⟩) co.1 co.2.2
        split at hz <;> supp_cases hz <;>
          (intro ct hct; simp only [recordPlant_certs, recordPlant_nextId] at hct ⊢
           rcases List.mem_cons.mp hct with rfl | hct
           · exact ⟨Nat.lt_succ_self _, hk.2⟩
           · exact hk.1 ct hct)
      | spendSign =>
        simp only [OracleGame.oracleLaw, simBindGame, bindOracleM, simOps, id_eq] at hz
        split at hz
        · supp_cases hz; exact hρ
        · split at hz
          · split_ifs at hz
            · supp_cases hz with ⟨_, _, -, _, -, rfl⟩; exact hρ
            · supp_cases hz; exact hρ
            · supp_cases hz; exact hρ
          · supp_cases hz; exact hρ
      | present i sctx req params s r =>
        simp only [OracleGame.oracleLaw, simBindGame, bindOracleM, simOps, id_eq] at hz
        split at hz
        · supp_cases hz; exact hρ
        · split at hz
          · rename_i id ctx cred _
            split at hz
            · split at hz
              · rename_i hok
                supp_cases hz with ⟨nf', co, -, _, -, hz⟩
                have hk := hkeep
                  (ρ₁ := { ρ with clients := ρ.clients.set i none, nextId := ρ.nextId + 1 })
                  hρ rfl (nf', ctx, ⟨cred.t + cred.x - s, hok.2.change_lt⟩) co.1 co.2.2
                split at hz
                · split at hz
                  · split at hz
                    · supp_cases hz with ⟨_, _, -, hz⟩
                      split at hz
                      · split at hz <;> supp_cases hz <;>
                          (intro ct hct; simp only [recordPlant_certs, recordPlant_nextId] at hct ⊢
                           rcases List.mem_cons.mp hct with rfl | hct
                           · exact ⟨Nat.lt_succ_self _, hk.2⟩
                           · exact hk.1 ct hct)
                      · supp_cases hz; intro ct hct
                        simp only [recordPlant_certs, recordPlant_nextId] at hct ⊢
                        rcases List.mem_cons.mp hct with rfl | hct
                        · exact ⟨Nat.lt_succ_self _, hk.2⟩
                        · exact hk.1 ct hct
                    · supp_cases hz; intro ct hct
                      simp only [recordPlant_certs, recordPlant_nextId] at hct ⊢; exact hk.1 ct hct
                  · supp_cases hz; intro ct hct
                    simp only [recordPlant_certs, recordPlant_nextId] at hct ⊢; exact hk.1 ct hct
                · supp_cases hz; intro ct hct
                  simp only [recordPlant_certs, recordPlant_nextId] at hct ⊢; exact hk.1 ct hct
              · supp_cases hz
                exact fun c hc => ⟨Nat.lt_succ_of_lt (hρ c hc).1, (hρ c hc).2⟩
            · supp_cases hz; exact hρ
          · supp_cases hz; exact hρ
      | submit =>
        simp only [OracleGame.oracleLaw, simBindGame, bindOracleM] at hz
        repeat' split at hz
        all_goals (supp_cases hz; exact hρ)
      | corruptClient _ =>
        simp only [OracleGame.oracleLaw, simBindGame, bindOracleM] at hz
        split at hz <;> supp_cases hz <;> exact hρ
      | rawIssue | refund | finalize =>
        simp only [OracleGame.oracleLaw, simBindGame, bindOracleM] at hz
        supp_cases hz; exact hρ) A
  exact OracleGame.eval_run_true_le_of_imp
    (simBindGame w P B pol ck crs td keys ⟨false, some j, some j⟩ false none (fun _ _ => false))
    _ _ A fun z hz hw => by
      simp only [BindState.openAtCertWith, Bool.and_eq_true, decide_eq_true_eq] at hw
      obtain ⟨hnr, hrest⟩ := hw
      cases hext : z.2.extractFirstWith w P E ck crs etd B pred with
      | none => simp [hext] at hrest
      | some p =>
        simp only [hext, List.any_eq_true, decide_eq_true_eq] at hrest
        obtain ⟨c, hc, hcid, hcop⟩ := hrest
        have hpl := (hinv z hz c hc).2 hcid
        simp [BindState.openAtPlantedWith, hnr, hpl, hext, hcop]

omit [DecidableEq V.Chal] in
/-- Hop 5d: erase the opening stored at `id = j` (`forgetPlant : false → true`). -/
private theorem eval_erase_planted_opn_with {Out : Type} (w : ℕ) (P : VoleActPrims w V)
    (E : Extractor V.CRS ExtTrap (SpendStmt V) (SpendWit V) V.Pi)
    (B : SpendReqBinding SCtx Origin D V.Chal) (pol : VerifyPolicy Origin)
    (ck : V.CK) (crs : V.CRS) (td : V.Trap) (etd : ExtTrap) (keys : V.SPK × V.SSK)
    (pred : List (TrackedNote (voleActTypes V)) → Finset ℕ →
      List (SignedSpend (voleActTypes V) SCtx Origin D) →
      AcceptedSpend (voleActTypes V) SCtx Origin D → Bool)
    (j : ℕ)
    (A : V.SPK → ProbOracleComp
      (SpendSignQuery.Reply (w := w) (T := voleActTypes V) (SCtx := SCtx) (Origin := Origin)
        (D := D)) Out) :
    let fin : Out → BindState w V SCtx Origin D → Bool :=
      fun _ ρ => ρ.openAtPlantedWith w P E ck crs etd B pred j
    ProbComp.eval ((simBindGame w P B pol ck crs td keys ⟨false, some j, some j⟩ false none fin).run
        A) =
      ProbComp.eval ((simBindGame w P B pol ck crs td keys ⟨false, some j, some j⟩ true none
        fin).run A) := by
  dsimp only
  let G (fp : Bool) :=
    simBindGame (Out := Out) w P B pol ck crs td keys ⟨false, some j, some j⟩ fp none
      (fun _ ρ => ρ.openAtPlantedWith w P E ck crs etd B pred j)
  refine OracleGame.eval_run_eq_of_represent (G false) (G true) (eraseOpn j) ?_ ?_
    (fun _ _ => rfl) A
  · simp [G, simBindGame, BindState.empty, eraseOpn, PMF.pure_map]
  · intro q ρ
    cases q with
    | issue =>
      by_cases hj : j = ρ.nextId
      · simp only [G, OracleGame.oracleLaw, simBindGame, bindOracleM, simOps, simCommitAt, id_eq,
          BindState.recordPlant, eraseOpn, hj, Bool.false_eq_true, ↓reduceIte,
          bind_assoc, pure_bind, ProbComp.eval_bind, PMF.map_bind]
        refine congrArg _ (funext fun _ => congrArg _ (funext fun _ =>
          congrArg _ (funext fun _ => congrArg _ (funext fun _ => ?_))))
        split_ifs <;> simp [PMF.pure_map, eraseOpn, eraseSlotOpn, eraseCertOpn, vcredBal]
      · simp only [G, OracleGame.oracleLaw, simBindGame, bindOracleM, simOps, simCommitAt, id_eq,
          BindState.recordPlant, eraseOpn, Option.some.injEq, hj, ↓reduceIte,
          bind_assoc, pure_bind, ProbComp.eval_bind, PMF.map_bind]
        refine congrArg _ (funext fun _ => congrArg _ (funext fun _ =>
          congrArg _ (funext fun _ => congrArg _ (funext fun _ => ?_))))
        split_ifs <;> simp [PMF.pure_map, eraseOpn, eraseSlotOpn, eraseCertOpn, Ne.symm hj]
    | spendSign i sctx req params s =>
      simp only [G, OracleGame.oracleLaw, simBindGame, bindOracleM, simOps, id_eq, eraseOpn,
        List.getElem?_map, Bool.false_eq_true, false_implies, true_and]
      cases pol.checkReq B.bodyHash req params with
      | none => simp [PMF.pure_map, eraseOpn]
      | some sb =>
        dsimp only
        rcases ρ.clients[i]? with _ | _ | ⟨id, ctx, cred⟩
        · simp [PMF.pure_map, eraseOpn]
        · simp [PMF.pure_map, eraseOpn, eraseSlotOpn]
        simp only [Option.map_some, eraseSlotOpn]
        by_cases hid : id = j <;>
          simp only [hid, ↓reduceIte, vcredBal_with_opn, credOk_with_opn, spendStmt_with_opn] <;>
          (split_ifs
           · simp only [ProbComp.eval_bind, PMF.map_bind]
             refine congrArg _ (funext fun _ => congrArg _ (funext fun _ =>
               congrArg _ (funext fun _ => by
                 simp [PMF.pure_map, eraseOpn, List.map_set, eraseSlotOpn])))
           · simp [PMF.pure_map, eraseOpn, List.map_set, eraseSlotOpn]
           · simp [PMF.pure_map, eraseOpn])
    | present i sctx req params s r =>
      simp only [G, OracleGame.oracleLaw, simBindGame, bindOracleM, simOps, id_eq,
        eraseOpn, List.getElem?_map, Bool.false_eq_true, false_implies, true_and]
      cases pol.checkReq B.bodyHash req params with
      | none => simp [PMF.pure_map, eraseOpn]
      | some sb =>
        dsimp only
        rcases ρ.clients[i]? with _ | _ | ⟨id, ctx, cred⟩
        · simp [PMF.pure_map, eraseOpn]
        · simp [PMF.pure_map, eraseOpn, eraseSlotOpn]
        simp only [Option.map_some, eraseSlotOpn]
        by_cases hid : id = j <;>
          simp only [hid, ↓reduceIte, vcredBal_with_opn, credOk_with_opn, spendStmt_with_opn] <;>
          (by_cases hupd : ((vcredBal w cred).update s r).isSome = true
           · simp only [hupd, ↓reduceIte]
             by_cases hok : credOk w .full P ρ.pk ctx cred s
             · simp only [hok, ↓reduceDIte]
               by_cases hj : j = ρ.nextId
               · simp only [simCommitAt, BindState.recordPlant, hj, Bool.false_eq_true,
                   ↓reduceIte, bind_assoc, pure_bind, ProbComp.eval_bind, PMF.map_bind]
                 refine congrArg _ (funext fun nf' => congrArg _ (funext fun o' =>
                   congrArg _ (funext fun π => ?_)))
                 by_cases hv : s < 2 ^ w ∧ P.nizk.verify crs
                     (spendStmt ck ρ.pk ctx (B.spendDigest sctx sb) cred s
                       (P.com.com ck (nf', ctx, ⟨cred.t + cred.x - s, hok.change_lt⟩) o')) π = true
                 · simp only [hv.1, hv.2, and_self, ↓reduceIte]
                   by_cases hfr : (ctx, cred.nf) ∈ ρ.seen
                   · simp only [hfr, not_true_eq_false, ↓reduceIte]
                     simp [PMF.pure_map, eraseOpn, List.map_set, eraseSlotOpn]
                   · simp only [hfr, not_false_eq_true, ↓reduceIte]
                     by_cases hr : r < 2 ^ w
                     · simp only [hr, ↓reduceDIte, ProbComp.eval_bind, PMF.map_bind]
                       refine congrArg _ (funext fun salt => congrArg _ (funext fun σ => ?_))
                       by_cases hlt : cred.t + cred.x - s + r < 2 ^ w
                       · by_cases hvs : P.sig.verify ρ.pk
                             (P.com.com ck (nf', ctx, ⟨cred.t + cred.x - s, hok.change_lt⟩) o',
                               salt, false, ctx, ⟨r, hr⟩) σ = true <;>
                           (simp only [hlt, hvs, ↓reduceIte]
                            simp [PMF.pure_map, eraseOpn, List.map_set, eraseSlotOpn, eraseCertOpn,
                              vcredBal])
                       · simp only [hlt, ↓reduceIte]
                         simp [PMF.pure_map, eraseOpn, List.map_set, eraseSlotOpn, eraseCertOpn]
                     · simp only [hr, ↓reduceDIte]
                       simp [PMF.pure_map, eraseOpn, List.map_set, eraseSlotOpn]
                 · simp only [hv, ↓reduceIte]
                   simp [PMF.pure_map, eraseOpn, List.map_set, eraseSlotOpn]
               · simp only [simCommitAt, BindState.recordPlant, Option.some.injEq, hj, ↓reduceIte,
                   bind_assoc, pure_bind, ProbComp.eval_bind, PMF.map_bind]
                 refine congrArg _ (funext fun nf' => congrArg _ (funext fun o' =>
                   congrArg _ (funext fun π => ?_)))
                 by_cases hv : s < 2 ^ w ∧ P.nizk.verify crs
                     (spendStmt ck ρ.pk ctx (B.spendDigest sctx sb) cred s
                       (P.com.com ck (nf', ctx, ⟨cred.t + cred.x - s, hok.change_lt⟩) o')) π = true
                 · simp only [hv.1, hv.2, and_self, ↓reduceIte]
                   by_cases hfr : (ctx, cred.nf) ∈ ρ.seen
                   · simp only [hfr, not_true_eq_false, ↓reduceIte]
                     simp [PMF.pure_map, eraseOpn, List.map_set, eraseSlotOpn]
                   · simp only [hfr, not_false_eq_true, ↓reduceIte]
                     by_cases hr : r < 2 ^ w
                     · simp only [hr, ↓reduceDIte, ProbComp.eval_bind, PMF.map_bind]
                       refine congrArg _ (funext fun salt => congrArg _ (funext fun σ => ?_))
                       by_cases hlt : cred.t + cred.x - s + r < 2 ^ w
                       · by_cases hvs : P.sig.verify ρ.pk
                             (P.com.com ck (nf', ctx, ⟨cred.t + cred.x - s, hok.change_lt⟩) o',
                               salt, false, ctx, ⟨r, hr⟩) σ = true <;>
                           (simp only [hlt, hvs, ↓reduceIte]
                            simp [PMF.pure_map, eraseOpn, List.map_set, eraseSlotOpn, eraseCertOpn,
                              Ne.symm hj])
                       · simp only [hlt, ↓reduceIte]
                         simp [PMF.pure_map, eraseOpn, List.map_set, eraseSlotOpn, eraseCertOpn,
                           Ne.symm hj]
                     · simp only [hr, ↓reduceDIte]
                       simp [PMF.pure_map, eraseOpn, List.map_set, eraseSlotOpn]
                 · simp only [hv, ↓reduceIte]
                   simp [PMF.pure_map, eraseOpn, List.map_set, eraseSlotOpn]
             · simp only [hok, ↓reduceDIte]
               simp [PMF.pure_map, eraseOpn, List.map_set, eraseSlotOpn]
           · simp only [hupd]; simp [PMF.pure_map, eraseOpn])
    | submit =>
      simp only [G, OracleGame.oracleLaw, simBindGame, bindOracleM, eraseOpn]
      split
      · simp [PMF.pure_map, eraseOpn]
      · split_ifs <;> simp [PMF.pure_map, eraseOpn]
    | corruptClient i =>
      simp only [G, OracleGame.oracleLaw, simBindGame, bindOracleM, eraseOpn, List.getElem?_map]
      rcases ρ.clients[i]? with _ | _ | ⟨id, ctx, cred⟩
      · simp [PMF.pure_map, eraseOpn]
      · simp [PMF.pure_map, eraseOpn, eraseSlotOpn]
      by_cases hid : id = j
      · subst hid; simp [PMF.pure_map, eraseOpn, eraseSlotOpn]
      · simp [PMF.pure_map, eraseOpn, eraseSlotOpn, hid, Ne.symm hid]
    | rawIssue | refund | finalize =>
      simp [G, OracleGame.oracleLaw, simBindGame, bindOracleM, eraseOpn, PMF.pure_map]

omit [DecidableEq V.Chal] in
private theorem map_hideOps_present (w : ℕ) (hw : 1 < 2 ^ w) (P : VoleActPrims w V)
    (B : SpendReqBinding SCtx Origin D V.Chal) (pol : VerifyPolicy Origin)
    (ck : V.CK) (crs : V.CRS) (td : V.Trap) (ssk : V.SSK) (j : ℕ) (b : Bool)
    (ρ : BindState w V SCtx Origin D) (i : ℕ) (sctx : SCtx) (req : HttpRequest Origin D)
    (params : SignatureParams) (amt r : ℕ) :
    let impl : ComMsg w V × ComMsg w V → ProbComp V.Com :=
      fun mm => P.com.openGen >>= fun o => pure (P.com.com ck (if b then mm.2 else mm.1) o)
    (ProbComp.eval (bindOracleM w P B pol ck crs ⟨false, some j, some j⟩
        (simOps P ck crs td ssk (some j) true (if b then some (flipMsg hw) else none))
        (.present i sctx req params amt r) ρ)).map
        (Prod.map id fun st => { st with plantedOpn := default }) =
      ProbComp.eval ((bindOracleM w P B pol ck crs ⟨false, some j, some j⟩
        (hideOps hw P ck crs td ssk j) (.present i sctx req params amt r)
        { ρ with plantedOpn := default }).run impl) := by
  dsimp only
  simp only [bindOracleM, simOps, id_eq, Bool.false_eq_true, false_implies, true_and]
  cases pol.checkReq B.bodyHash req params with
  | none => simp [PMF.pure_map]
  | some sb =>
    dsimp only
    rcases ρ.clients[i]? with _ | _ | ⟨id, ctx, cred⟩
    · simp [PMF.pure_map]
    · simp [PMF.pure_map]
    dsimp only
    by_cases hupd : ((vcredBal w cred).update amt r).isSome = true
    · rw [ite_eq_left hupd, ite_eq_left hupd]
      by_cases hok : credOk w .full P ρ.pk ctx cred amt
      · rw [dite_eq_left hok, dite_eq_left hok]
        by_cases hj : ρ.nextId = j
        · cases b <;>
            (simp only [simCommitAt, hideOps, BindState.recordPlant, hj,
              Bool.false_eq_true, ↓reduceIte, ProbOracleComp.run_bind,
              ProbOracleComp.run_sample, ProbOracleComp.run_query,
              bind_assoc, pure_bind, ProbComp.eval_bind, PMF.map_bind];
             refine congrArg _ (funext fun _ => congrArg _ (funext fun _ =>
               congrArg _ (funext fun _ => ?_)));
             split
             · split
               · split
                 · simp only [ProbOracleComp.run_bind, ProbOracleComp.run_sample,
                     ProbComp.eval_bind, PMF.map_bind]
                   refine congrArg _ (funext fun _ => congrArg _ (funext fun _ => ?_))
                   split_ifs <;> simp [PMF.pure_map]
                 · simp [PMF.pure_map]
               · simp [PMF.pure_map]
             · simp [PMF.pure_map])
        · simp only [simCommitAt, hideOps, BindState.recordPlant, Option.some.injEq, hj,
            Ne.symm hj, ↓reduceIte, ProbOracleComp.run_bind, ProbOracleComp.run_sample,
            bind_assoc, pure_bind, ProbComp.eval_bind, PMF.map_bind]
          refine congrArg _ (funext fun _ => congrArg _ (funext fun _ =>
            congrArg _ (funext fun _ => ?_)))
          split
          · split
            · split
              · simp only [ProbOracleComp.run_bind, ProbOracleComp.run_sample,
                  ProbComp.eval_bind, PMF.map_bind]
                refine congrArg _ (funext fun _ => congrArg _ (funext fun _ => ?_))
                split_ifs <;> simp [PMF.pure_map]
              · simp [PMF.pure_map]
            · simp [PMF.pure_map]
          · simp [PMF.pure_map]
      · rw [dite_eq_right hok, dite_eq_right hok]; simp [PMF.pure_map]
    · rw [ite_eq_right hupd, ite_eq_right hupd]; simp [PMF.pure_map]

omit [DecidableEq V.Chal] in
/-- Hop 5e: relate `hideGame P.com b` on `bindHideReductionWith` to `simBindGame` (dropping
`plantedOpn`). -/
private theorem eval_hideGame_bindHideReductionWith {Out : Type} (w : ℕ) (hw : 1 < 2 ^ w)
    (P : VoleActPrims w V) (seSetup : ProbComp ((V.CRS × V.Trap) × ExtTrap))
    (E : Extractor V.CRS ExtTrap (SpendStmt V) (SpendWit V) V.Pi)
    (B : SpendReqBinding SCtx Origin D V.Chal) (pol : VerifyPolicy Origin)
    (pred : List (TrackedNote (voleActTypes V)) → Finset ℕ →
      List (SignedSpend (voleActTypes V) SCtx Origin D) →
      AcceptedSpend (voleActTypes V) SCtx Origin D → Bool)
    (k : ℕ) (b : Bool) (A : SpendSignAdversary w (voleActTypes V) SCtx Origin D Out) :
    ProbComp.eval ((hideGame P.com b).run
        (bindHideReductionWith w hw P seSetup E B pol pred (k + 1) A)) =
      ProbComp.eval (P.com.keyGen >>= fun ck => seSetup >>= fun s => P.sig.keyGen >>= fun ks =>
        ProbComp.unifFin k >>= fun j =>
          (simBindGame w P B pol ck s.1.1 s.1.2 ks ⟨false, some j.val, some j.val⟩ true
            (if b then some (flipMsg hw) else none)
            (fun _ ρ => ρ.openAtPlantedWith w P E ck s.1.1 s.2 B pred j.val)).run
              (A (ck, s.1.1))) := by
  rw [OracleGame.run_of_readOnly (hideGame P.com b)
    (fun ck mm => P.com.openGen >>= fun o => pure (P.com.com ck (if b then mm.2 else mm.1) o))
    (fun _ _ => by simp only [hideGame, StateT.run, map_bind, map_pure])]
  simp only [hideGame, bindHideReductionWith, bind_assoc, pure_bind, bind_pure,
    ProbOracleComp.run_bind, ProbOracleComp.run_sample, ProbOracleComp.run_pure, ProbComp.eval_bind]
  refine congrArg _ (funext fun ck => congrArg _ (funext fun s =>
    congrArg _ (funext fun ks => congrArg _ (funext fun j => ?_))))
  let impl : ComMsg w V × ComMsg w V → ProbComp V.Com :=
    fun mm => P.com.openGen >>= fun o => pure (P.com.com ck (if b then mm.2 else mm.1) o)
  let dropO (ρ : BindState w V SCtx Origin D) : BindState w V SCtx Origin D :=
    { ρ with plantedOpn := default }
  let O₀ : (q : SpendSignQuery w (voleActTypes V) SCtx Origin D) →
      StateT (BindState w V SCtx Origin D) ProbComp q.Reply :=
    fun q ρ => (bindOracleM w P B pol ck s.1.1 ⟨false, some j.val, some j.val⟩
      (hideOps hw P ck s.1.1 s.1.2 ks.2 j.val) q ρ).run impl
  rw [run_simulateState_eq _ impl O₀ (fun _ _ => rfl)]
  let G₀ : OracleGame _ (BindState w V SCtx Origin D) V.SPK Out :=
    { init := pure (ks.1, BindState.empty ks.1)
      oracle := O₀
      finish := fun _ ρ => ρ.openAtPlantedWith w P E ck s.1.1 s.2 B pred j.val }
  have hrep := OracleGame.eval_run_eq_of_represent
    (simBindGame w P B pol ck s.1.1 s.1.2 ks ⟨false, some j.val, some j.val⟩ true
      (if b then some (flipMsg hw) else none)
      (fun _ ρ => ρ.openAtPlantedWith w P E ck s.1.1 s.2 B pred j.val))
    G₀ dropO
    (by simp [simBindGame, G₀, BindState.empty, dropO, PMF.pure_map])
    (fun q ρ => by
      cases q with
      | issue =>
        by_cases hj : ρ.nextId = j.val
        · cases b <;>
            (simp only [OracleGame.oracleLaw, simBindGame, G₀, O₀, bindOracleM, simOps, simCommitAt,
              hideOps, impl, id_eq, BindState.recordPlant, dropO, hj, Bool.false_eq_true,
              ↓reduceIte, ProbOracleComp.run_bind, ProbOracleComp.run_sample,
              ProbOracleComp.run_query, bind_assoc, pure_bind,
              ProbComp.eval_bind, PMF.map_bind];
             refine congrArg _ (funext fun _ => congrArg _ (funext fun _ =>
               congrArg _ (funext fun _ => congrArg _ (funext fun _ => ?_))));
             split_ifs <;> simp [PMF.pure_map])
        · simp only [OracleGame.oracleLaw, simBindGame, G₀, O₀, bindOracleM, simOps, simCommitAt,
            hideOps, id_eq, BindState.recordPlant, dropO, Option.some.injEq, hj, Ne.symm hj,
            ↓reduceIte, ProbOracleComp.run_bind, ProbOracleComp.run_sample,
            bind_assoc, pure_bind, ProbComp.eval_bind, PMF.map_bind]
          refine congrArg _ (funext fun _ => congrArg _ (funext fun _ =>
            congrArg _ (funext fun _ => congrArg _ (funext fun _ => ?_))))
          split_ifs <;> simp [PMF.pure_map]
      | spendSign i sctx req params amt =>
        simp only [OracleGame.oracleLaw, simBindGame, G₀, O₀, bindOracleM, simOps, hideOps, id_eq,
          dropO, Bool.false_eq_true, false_implies, true_and]
        cases pol.checkReq B.bodyHash req params with
        | none => simp [PMF.pure_map]
        | some sb =>
          dsimp only
          rcases ρ.clients[i]? with _ | _ | _
          · simp [PMF.pure_map]
          · simp [PMF.pure_map]
          dsimp only
          split_ifs
          · simp only [ProbOracleComp.run_bind, ProbOracleComp.run_sample, ProbOracleComp.run_pure,
              ProbComp.eval_bind, PMF.map_bind]
            refine congrArg _ (funext fun _ => congrArg _ (funext fun _ =>
              congrArg _ (funext fun _ => by simp [PMF.pure_map])))
          · simp [PMF.pure_map]
          · simp [PMF.pure_map]
      | present i sctx req params amt r =>
        exact map_hideOps_present w hw P B pol ck s.1.1 s.1.2 ks.2 j.val b ρ i sctx req params
          amt r
      | submit =>
        simp only [OracleGame.oracleLaw, simBindGame, G₀, O₀, bindOracleM, dropO]
        split
        · simp [PMF.pure_map]
        · split_ifs <;> simp [PMF.pure_map]
      | corruptClient i =>
        simp only [OracleGame.oracleLaw, simBindGame, G₀, O₀, bindOracleM, dropO]
        rcases ρ.clients[i]? with _ | _ | _ <;> simp [PMF.pure_map]
      | rawIssue | refund | finalize =>
        simp [OracleGame.oracleLaw, simBindGame, G₀, O₀, bindOracleM, dropO, PMF.pure_map])
    (fun _ _ => rfl) (A (ck, s.1.1))
  simpa only [OracleGame.run, G₀, pure_bind, ProbComp.eval_bind] using hrep.symm

omit [DecidableEq V.Chal] in
/-- Hop 5f: in the flipped world, `openAtPlantedWith j` produces a valid `BindingCollision`. -/
private theorem pr_flipped_le_bindOpenCollWith {Out : Type} (w : ℕ) (hw : 1 < 2 ^ w)
    (P : VoleActPrims w V) (seSetup : ProbComp ((V.CRS × V.Trap) × ExtTrap))
    (E : Extractor V.CRS ExtTrap (SpendStmt V) (SpendWit V) V.Pi)
    (B : SpendReqBinding SCtx Origin D V.Chal) (pol : VerifyPolicy Origin)
    (pred : List (TrackedNote (voleActTypes V)) → Finset ℕ →
      List (SignedSpend (voleActTypes V) SCtx Origin D) →
      AcceptedSpend (voleActTypes V) SCtx Origin D → Bool)
    (k : ℕ) (A : SpendSignAdversary w (voleActTypes V) SCtx Origin D Out) :
    Pr[P.com.keyGen >>= fun ck => seSetup >>= fun s => P.sig.keyGen >>= fun ks =>
        ProbComp.unifFin k >>= fun j =>
          (simBindGame w P B pol ck s.1.1 s.1.2 ks ⟨false, some j.val, some j.val⟩ true
            (some (flipMsg hw))
            (fun _ ρ => ρ.openAtPlantedWith w P E ck s.1.1 s.2 B pred j.val)).run
              (A (ck, s.1.1))] ≤
      bindAdv P.com (comMsg_nontrivial w hw V)
        (bindOpenCollReductionWith w hw P seSetup E B pol pred (k + 1) A) := by
  let hM := comMsg_nontrivial w hw V
  refine pr_le_of_eval_le ?_
  simp only [Commitment.Scheme.bindingExperiment, HashCommitment.toScheme,
    bindOpenCollReductionWith, bind_assoc, pure_bind, ProbComp.eval_bind, PMF.bind_apply]
  refine tsum_le_tsum fun ck => mul_le_mul_of_nonneg_left
    (tsum_le_tsum fun s => mul_le_mul_of_nonneg_left
      (tsum_le_tsum fun ks => mul_le_mul_of_nonneg_left
        (tsum_le_tsum fun j => mul_le_mul_of_nonneg_left ?_ zero_le) zero_le) zero_le) zero_le
  let G := simBindGame (Out := Out) w P B pol ck s.1.1 s.1.2 ks ⟨false, some j.val, some j.val⟩
    true (some (flipMsg hw)) (fun _ _ => false)
  let FInv (ρ : BindState w V SCtx Origin D) : Prop :=
    ∀ m c, ρ.planted = some (m, c) → P.com.com ck (flipMsg hw m) ρ.plantedOpn = c
  have hrec : ∀ {ρ₁ : BindState w V SCtx Origin D}, FInv ρ₁ →
      ∀ (id : ℕ) (msg : ComMsg w V) (co : V.Com × V.Opn × V.Opn),
        co ∈ (ProbComp.eval
          (simCommitAt P ck (some j.val) true (some (flipMsg hw)) id msg)).support →
        FInv (ρ₁.recordPlant (some j.val) id msg co.1 co.2.2) := by
    intro ρ₁ hρ₁ id msg co hco
    simp only [simCommitAt] at hco
    supp_cases hco with ⟨o, -, hco⟩
    unfold BindState.recordPlant
    by_cases hj : some j.val = some id
    · simp only [hj, ↓reduceIte] at hco ⊢
      supp_cases hco
      intro m c hm; cases hm; rfl
    · simp only [hj, ↓reduceIte]; exact hρ₁
  have hinv : ∀ z ∈ (G.law (A (ck, s.1.1))).support, FInv z.2 :=
    OracleGame.forall_mem_support_law G FInv
      (fun ps hps => by
        simp only [G, simBindGame, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hps
        subst hps; simp [FInv, BindState.empty])
      (fun q ρ hρ z hz => by
        cases q with
        | issue =>
          simp only [OracleGame.oracleLaw, G, simBindGame, bindOracleM, simOps, id_eq] at hz
          supp_cases hz with ⟨_, co, hco, _, _, -, hz⟩
          have hr := hrec (ρ₁ := { ρ with nextId := ρ.nextId + 1 }) hρ _ _ co hco
          split at hz <;> supp_cases hz <;> exact hr
        | spendSign =>
          simp only [OracleGame.oracleLaw, G, simBindGame, bindOracleM, simOps, id_eq] at hz
          split at hz
          · supp_cases hz; exact hρ
          · split at hz
            · split_ifs at hz
              · supp_cases hz with ⟨_, _, -, _, -, rfl⟩; exact hρ
              · supp_cases hz; exact hρ
              · supp_cases hz; exact hρ
            · supp_cases hz; exact hρ
        | present i sctx req params amt r =>
          simp only [OracleGame.oracleLaw, G, simBindGame, bindOracleM, simOps, id_eq] at hz
          split at hz
          · supp_cases hz; exact hρ
          · split at hz
            · split at hz
              · split at hz
                · supp_cases hz with ⟨_, co, hco, _, -, hz⟩
                  have hr := hrec
                    (ρ₁ := { ρ with clients := ρ.clients.set i none, nextId := ρ.nextId + 1 })
                    hρ _ _ co hco
                  split at hz
                  · split at hz
                    · split at hz
                      · supp_cases hz with ⟨_, _, -, hz⟩
                        split at hz
                        · split at hz <;> supp_cases hz <;> exact hr
                        · supp_cases hz; exact hr
                      · supp_cases hz; exact hr
                    · supp_cases hz; exact hr
                  · supp_cases hz; exact hr
                · supp_cases hz; exact hρ
              · supp_cases hz; exact hρ
            · supp_cases hz; exact hρ
        | submit =>
          simp only [OracleGame.oracleLaw, G, simBindGame, bindOracleM] at hz
          repeat' split at hz
          all_goals (supp_cases hz; exact hρ)
        | corruptClient _ =>
          simp only [OracleGame.oracleLaw, G, simBindGame, bindOracleM] at hz
          split at hz <;> supp_cases hz <;> exact hρ
        | rawIssue | refund | finalize =>
          simp only [OracleGame.oracleLaw, G, simBindGame, bindOracleM] at hz
          supp_cases hz; exact hρ)
      (A (ck, s.1.1))
  let g : Out → BindState w V SCtx Origin D → Bool := fun _ ρ =>
    (P.com.toScheme hM).isBindingCollision ck
      (match ρ.planted, ρ.extractFirstWith w P E ck s.1.1 s.2 B pred with
        | some (m, c), some p => ⟨c, m, p.val.2.opn, flipMsg hw m, ρ.plantedOpn⟩
        | _, _ => dummyCollision P ck)
  have himp := OracleGame.eval_run_true_le_of_imp G
    (fun _ ρ => ρ.openAtPlantedWith w P E ck s.1.1 s.2 B pred j.val) g (A (ck, s.1.1))
    fun z hz hw' => by
      simp only [BindState.openAtPlantedWith, Bool.and_eq_true, decide_eq_true_eq] at hw'
      cases hpl : z.2.planted with
      | none => simp [hpl] at hw'
      | some mc =>
        cases hext : z.2.extractFirstWith w P E ck s.1.1 s.2 B pred with
        | none => simp [hpl, hext] at hw'
        | some p =>
          simp only [hpl, hext, decide_eq_true_eq] at hw'
          have hfl := hinv z hz mc.1 mc.2 hpl
          simp [g, hpl, hext, Commitment.Scheme.isBindingCollision, HashCommitment.toScheme,
            flipMsg_ne hw mc.1, hw'.2, hfl]
  rw [OracleGame.run_eq_exec (G.withFinish g), ProbComp.eval_bind, PMF.bind_apply] at himp
  exact himp

omit [DecidableEq V.Chal] in
/-- Combine uniform index guessing and Hops 5a through 5f for any accepted-spend predicate `pred`
and note-creating-query budget `qNote` to bound the opening event by `qNote * (hideAdv + bindAdv)`.
-/
private theorem pr_openAny_le_with {Out : Type} (w : ℕ) (hw : 1 < 2 ^ w) {P : VoleActPrims w V}
    (hsig : P.sig.Correct) (seSetup : ProbComp ((V.CRS × V.Trap) × ExtTrap))
    (E : Extractor V.CRS ExtTrap (SpendStmt V) (SpendWit V) V.Pi)
    (B : SpendReqBinding SCtx Origin D V.Chal) (pol : VerifyPolicy Origin)
    (pred : List (TrackedNote (voleActTypes V)) → Finset ℕ →
      List (SignedSpend (voleActTypes V) SCtx Origin D) →
      AcceptedSpend (voleActTypes V) SCtx Origin D → Bool)
    {A : SpendSignAdversary w (voleActTypes V) SCtx Origin D Out} {qNote : ℕ}
    (hNote : ∀ pp pk,
      OracleComp.IsCostBounded (Sum.elim (fun _ => 0) spendNoteCreateCost) (A pp pk) qNote) :
    Pr[P.com.keyGen >>= fun ck => seSetup >>= fun s => P.sig.keyGen >>= fun ks =>
        (simBindGame w P B pol ck s.1.1 s.1.2 ks ⟨true, none, none⟩ false none
          (fun _ ρ => decide (∃ j < ρ.nextId,
            ρ.openAtCertWith w P E ck s.1.1 s.2 B pred j = true))).run (A (ck, s.1.1))] ≤
      (qNote : ℝ) *
        ((hideAdv P.com (bindHideReductionWith w hw P seSetup E B pol pred qNote A) : ℝ) +
          bindAdv P.com (comMsg_nontrivial w hw V)
            (bindOpenCollReductionWith w hw P seSetup E B pol pred qNote A)) := by
  have hnext (ck : V.CK) (s : (V.CRS × V.Trap) × ExtTrap) (ks : V.SPK × V.SSK) :
      ∀ z ∈ ((simBindGame w P B pol ck s.1.1 s.1.2 ks ⟨true, none, none⟩ false none
        (fun (_ : Out) _ => false)).law (A (ck, s.1.1))).support, z.2.nextId ≤ qNote := by
    intro z hz
    rw [OracleGame.law, PMF.mem_support_bind_iff] at hz
    obtain ⟨ps, hps, hzs⟩ := hz
    simp only [simBindGame, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hps
    subst hps
    have hm := ProbOracleComp.measure_runState_le (hNote (ck, s.1.1) ks.1)
      (bindOracleM w P B pol ck s.1.1 ⟨true, none, none⟩
        (simOps P ck s.1.1 s.1.2 ks.2 none false none))
      BindState.nextId
      (fun qry ρ => bindOracle_nextId_le_cost w P B pol ck s.1.1 s.1.2 ks.2 _ _ _ qry ρ)
      (BindState.empty ks.1) z (by rw [ProbOracleComp.eval_runState]; exact hzs)
    simpa only [BindState.empty, Nat.zero_add] using hm
  cases qNote with
  | zero =>
    have hz : Pr[P.com.keyGen >>= fun ck => seSetup >>= fun s => P.sig.keyGen >>= fun ks =>
        (simBindGame w P B pol ck s.1.1 s.1.2 ks ⟨true, none, none⟩ false none
          (fun _ ρ => decide (∃ j < ρ.nextId,
            ρ.openAtCertWith w P E ck s.1.1 s.2 B pred j = true))).run (A (ck, s.1.1))] = 0 := by
      refine pr_eq_zero_of_forall_mem_support fun b hb => ?_
      simp only [ProbComp.eval_bind, PMF.mem_support_bind_iff] at hb
      obtain ⟨ck, -, s, -, ks, -, hb⟩ := hb
      rw [OracleGame.eval_run, PMF.mem_support_map_iff] at hb
      obtain ⟨z, hz, rfl⟩ := hb
      have h0 := hnext ck s ks z hz
      simp only [simBindGame, decide_eq_false_iff_not, not_exists, not_and]
      intro j hj; omega
    rw [hz, Nat.cast_zero, zero_mul]
  | succ k =>
    let eGuess : Experiment :=
      P.com.keyGen >>= fun ck => seSetup >>= fun s => P.sig.keyGen >>= fun ks =>
        ProbComp.unifFin k >>= fun j =>
          (simBindGame w P B pol ck s.1.1 s.1.2 ks ⟨false, some j.val, some j.val⟩ true none
            (fun _ ρ => ρ.openAtPlantedWith w P E ck s.1.1 s.2 B pred j.val)).run
              (A (ck, s.1.1))
    have hmass : ProbComp.eval (P.com.keyGen >>= fun ck => seSetup >>= fun s =>
          P.sig.keyGen >>= fun ks =>
            (simBindGame w P B pol ck s.1.1 s.1.2 ks ⟨true, none, none⟩ false none
              (fun _ ρ => decide (∃ j < ρ.nextId,
                ρ.openAtCertWith w P E ck s.1.1 s.2 B pred j = true))).run (A (ck, s.1.1))) true ≤
        ((k + 1 : ℕ) : ℝ≥0∞) * ProbComp.eval eGuess true := by
      simp only [eGuess, ProbComp.eval_bind, ProbComp.eval_unifFin, PMF.bind_apply]
      conv_rhs => rw [← ENNReal.tsum_mul_left]
      refine tsum_le_tsum fun ck => ?_
      conv_rhs => rw [mul_left_comm]
      refine mul_le_mul_of_nonneg_left ?_ (zero_le : (0 : ℝ≥0∞) ≤ _)
      conv_rhs => rw [← ENNReal.tsum_mul_left]
      refine tsum_le_tsum fun s => ?_
      conv_rhs => rw [mul_left_comm]
      refine mul_le_mul_of_nonneg_left ?_ (zero_le : (0 : ℝ≥0∞) ≤ _)
      conv_rhs => rw [← ENNReal.tsum_mul_left]
      refine tsum_le_tsum fun ks => ?_
      by_cases hks : ks ∈ (ProbComp.eval P.sig.keyGen).support
      · conv_rhs => rw [mul_left_comm]
        refine mul_le_mul_of_nonneg_left ?_ (zero_le : (0 : ℝ≥0∞) ≤ _)
        let G0 := simBindGame (Out := Out) w P B pol ck s.1.1 s.1.2 ks ⟨true, none, none⟩ false
          none (fun _ _ => false)
        have hsum := OracleGame.eval_run_true_le_sum (Finset.univ : Finset (Fin (k + 1))) G0
          (fun _ ρ => decide (∃ j < ρ.nextId,
            ρ.openAtCertWith w P E ck s.1.1 s.2 B pred j = true))
          (fun j _ ρ => ρ.openAtCertWith w P E ck s.1.1 s.2 B pred j.val)
          (A (ck, s.1.1)) fun z hz hw => by
            obtain ⟨j, hj, ho⟩ := of_decide_eq_true hw
            exact ⟨⟨j, lt_of_lt_of_le hj (hnext ck s ks z hz)⟩, Finset.mem_univ _, ho⟩
        refine hsum.trans ?_
        rw [tsum_fintype, Finset.mul_sum]
        refine Finset.sum_le_sum fun j _ => ?_
        rw [PMF.uniformOfFintype_apply, Fintype.card_fin, ← mul_assoc,
          ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k))
            (ENNReal.natCast_ne_top _), one_mul]
        have h5a := congrArg (fun p : PMF Bool => p true)
          (eval_drop_checkOpens hsig B pol ck s.1.1 s.1.2 hks
            (fun (_ : Out) ρ => ρ.openAtCertWith w P E ck s.1.1 s.2 B pred j.val) (A (ck, s.1.1)))
        have h5b := eval_mask_corrupt_with w P E B pol ck s.1.1 s.1.2 s.2 ks pred j.val
          (A (ck, s.1.1))
        have h5c := eval_track_planted_le_with w P E B pol ck s.1.1 s.1.2 s.2 ks pred j.val
          (A (ck, s.1.1))
        have h5d := congrArg (fun p : PMF Bool => p true)
          (eval_erase_planted_opn_with w P E B pol ck s.1.1 s.1.2 s.2 ks pred j.val
            (A (ck, s.1.1)))
        exact (le_of_eq (h5a.trans h5b)).trans (h5c.trans (le_of_eq h5d))
      · rw [(PMF.apply_eq_zero_iff _ ks).mpr hks, zero_mul, zero_mul, mul_zero]
    have hreal := ENNReal.toReal_mono
      (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (PMF.apply_ne_top _ _)) hmass
    rw [ENNReal.toReal_mul, ENNReal.toReal_natCast] at hreal
    have hf := eval_hideGame_bindHideReductionWith w hw P seSetup E B pol pred k false A
    have ht := eval_hideGame_bindHideReductionWith w hw P seSetup E B pol pred k true A
    simp only [Bool.false_eq_true, ↓reduceIte] at hf ht
    have hguess : Pr[eGuess] ≤
        (hideAdv P.com (bindHideReductionWith w hw P seSetup E B pol pred (k + 1) A) : ℝ) +
          bindAdv P.com (comMsg_nontrivial w hw V)
            (bindOpenCollReductionWith w hw P seSetup E B pol pred (k + 1) A) := by
      have hadv := pr_le_adv_add
        ((hideGame P.com false).run (bindHideReductionWith w hw P seSetup E B pol pred (k + 1) A))
        ((hideGame P.com true).run (bindHideReductionWith w hw P seSetup E B pol pred (k + 1) A))
      have hflip := pr_flipped_le_bindOpenCollWith w hw P seSetup E B pol pred k A
      have hpf : Pr[eGuess] =
          Pr[(hideGame P.com false).run
            (bindHideReductionWith w hw P seSetup E B pol pred (k + 1) A)] := by
        rw [hf]
      have hpt : Pr[(hideGame P.com true).run
            (bindHideReductionWith w hw P seSetup E B pol pred (k + 1) A)] =
          Pr[P.com.keyGen >>= fun ck => seSetup >>= fun s => P.sig.keyGen >>= fun ks =>
            ProbComp.unifFin k >>= fun j =>
              (simBindGame w P B pol ck s.1.1 s.1.2 ks ⟨false, some j.val, some j.val⟩ true
                (some (flipMsg hw))
                (fun _ ρ => ρ.openAtPlantedWith w P E ck s.1.1 s.2 B pred j.val)).run
                  (A (ck, s.1.1))] := by
        rw [ht]
      unfold hideAdv
      linarith
    exact hreal.trans (mul_le_mul_of_nonneg_left hguess (Nat.cast_nonneg _))

private theorem pr_openAny_le {Out : Type} (w : ℕ) (hw : 1 < 2 ^ w) {P : VoleActPrims w V}
    (hsig : P.sig.Correct) (seSetup : ProbComp ((V.CRS × V.Trap) × ExtTrap))
    (E : Extractor V.CRS ExtTrap (SpendStmt V) (SpendWit V) V.Pi)
    (B : SpendReqBinding SCtx Origin D V.Chal) (pol : VerifyPolicy Origin)
    {A : SpendSignAdversary w (voleActTypes V) SCtx Origin D Out} {q : ℕ}
    (hA : ∀ pp pk, (A pp pk).IsQueryBounded q) :
    Pr[P.com.keyGen >>= fun ck => seSetup >>= fun s => P.sig.keyGen >>= fun ks =>
        (simBindGame w P B pol ck s.1.1 s.1.2 ks ⟨true, none, none⟩ false none
          (fun _ ρ => decide (∃ j < ρ.nextId,
            ρ.openAtCert w P E ck s.1.1 s.2 B j = true))).run (A (ck, s.1.1))] ≤
      (q : ℝ) *
        ((hideAdv P.com (bindHideReduction w hw P seSetup E B pol q A) : ℝ) +
          bindAdv P.com (comMsg_nontrivial w hw V)
            (bindOpenCollReduction w hw P seSetup E B pol q A)) := by
  exact pr_openAny_le_with w hw hsig seSetup E B pol (bindChangedPred B)
    fun pp pk => isCostBounded_spendNoteCreateCost_of_queryBounded (hA pp pk)

end OpenHop

/-! ### Step 6: Main VOLE-ACT discharge theorems for `actBindAdv` -/

section Main

variable [DecidableEq V.CK] [DecidableEq V.SPK] [DecidableEq V.Chal] [DecidableEq V.Salt]
  [Inhabited V.Sg] {ExtTrap : Type}

/-- **VOLE-ACT primitive discharge of `actBindAdv` (`mode = .honest`).** For `1 < 2 ^ w`,
`P.sig.Correct`, a joint simulation/extraction setup `seSetup` whose `(CRS, Trap)` marginal matches
`P.nizk.simSetup`, and any `q`-query-bounded adversary `A`, `actBindAdv` is bounded by:
* `MoleSpec.Credential.Prims`'s multi-theorem adaptive `zkAdv` (`≤ q` queries, `bindZkReduction`;
  strictly stronger than `cslib-frontier`'s single-theorem `CRSNIZK.zkAdvantage`),
* `crsSimExtractAdv` (`≤ q` queries, `bindSeReduction`, no `E`/`td`/`etd`; fresh-statement SE,
  bridged to `MintPresent.simExtractFailExperiment`),
* `sigUfAdv` (`≤ q` queries, `bindSigReduction`),
* `bindAdv` (`bindCollReduction`), and
* `q * (hideAdv + bindAdv)` (`bindHideReduction` makes `≤ 1` query; `bindOpenCollReduction` also
  carries factor `q`).

See the module docstring for scope notes: in `mode = .honest`, `spendSign` is terminal per slot,
`rawIssue_shadows_spend_nf_eq_one` shows disabling `rawIssue` is necessary (while disabling
`refund`/`finalize` on honest `spendSign` outputs is a modeling restriction), joint-CRS `seSetup`
excludes dual-mode/statistically-ZK NIZKs and leaves a ROM/Fiat–Shamir gap, `com'` and `π` are not
bound, and the last four reductions invoke `seSetup`, `simProve`, and `E` internally. -/
theorem actBindAdv_voleAct_le {Out : Type} (w : ℕ) (hw : 1 < 2 ^ w) (P : VoleActPrims w V)
    (hsig : P.sig.Correct) (seSetup : ProbComp ((V.CRS × V.Trap) × ExtTrap))
    (hse : ProbComp.eval (Prod.fst <$> seSetup) = ProbComp.eval P.nizk.simSetup)
    (E : Extractor V.CRS ExtTrap (SpendStmt V) (SpendWit V) V.Pi)
    (B : SpendReqBinding SCtx Origin D V.Chal) (pol : VerifyPolicy Origin)
    {A : SpendSignAdversary w (voleActTypes V) SCtx Origin D Out} {q : ℕ}
    (hA : ∀ pp pk, (A pp pk).IsQueryBounded q) :
    let hM := comMsg_nontrivial w hw V
    actBindAdv (voleAct w .full P).toActScheme B pol .honest A ≤
      (zkAdv P.nizk (spendRel w .full P) (bindZkReduction w P B pol A) : ℝ) +
        crsSimExtractAdv P.nizk seSetup E (spendRel w .full P) (bindSeReduction w P B pol A) +
        sigUfAdv P.sig (bindSigReduction w P seSetup E B pol A) +
        bindAdv P.com hM (bindCollReduction w P seSetup E B pol A) +
        (q : ℝ) *
          ((hideAdv P.com (bindHideReduction w hw P seSetup E B pol q A) : ℝ) +
            bindAdv P.com hM (bindOpenCollReduction w hw P seSetup E B pol q A)) := by
  dsimp only
  let hM := comMsg_nontrivial w hw V
  have hzk := actBindAdv_le_zk_add_sim w P B pol A
  let setup := bindSeSetup P seSetup
  let X (s : V.CK × ((V.CRS × V.Trap) × ExtTrap) × V.Salt) : Experiment :=
    P.sig.keyGen >>= fun ks =>
      (simBindGame w P B pol s.1 s.2.1.1.1 s.2.1.1.2 ks ⟨true, none, none⟩ false none
        (fun _ ρ => decide (∃ a ∈ ρ.accepted,
          bindChangedAt B ρ.notes ρ.revealed ρ.signed a))).run (A (s.1, s.2.1.1.1))
  let Y₀ (s : V.CK × ((V.CRS × V.Trap) × ExtTrap) × V.Salt) : Experiment :=
    P.sig.keyGen >>= fun ks =>
      (simBindGame w P B pol s.1 s.2.1.1.1 s.2.1.1.2 ks ⟨true, none, none⟩ false none
        (fun _ ρ => match ρ.seCandidate s.1 B with
          | none => false
          | some xπ => decide (xπ.1 ∉ ρ.simLog) &&
              Escapes P.nizk E (spendRel w .full P) s.2.1.1.1 s.2.1.2 xπ.1 xπ.2)).run
        (A (s.1, s.2.1.1.1))
  let Y₁ (s : V.CK × ((V.CRS × V.Trap) × ExtTrap) × V.Salt) : Experiment :=
    P.sig.keyGen >>= fun ks =>
      (simBindGame w P B pol s.1 s.2.1.1.1 s.2.1.1.2 ks ⟨true, none, none⟩ false none
        (fun _ ρ =>
          let fg := (ρ.sigCandidate w P E s.1 s.2.1.1.1 s.2.1.2 B).getD (dummyForgery P s.1 s.2.2)
          P.sig.verify ks.1 fg.1 fg.2 && decide (fg.1 ∉ ρ.certs.map BindCert.tag))).run
        (A (s.1, s.2.1.1.1))
  let Y₂ (s : V.CK × ((V.CRS × V.Trap) × ExtTrap) × V.Salt) : Experiment :=
    P.sig.keyGen >>= fun ks =>
      (simBindGame w P B pol s.1 s.2.1.1.1 s.2.1.1.2 ks ⟨true, none, none⟩ false none
        (fun _ ρ => (P.com.toScheme hM).isBindingCollision s.1
          ((ρ.collCandidate w P E s.1 s.2.1.1.1 s.2.1.2 B).getD (dummyCollision P s.1)))).run
        (A (s.1, s.2.1.1.1))
  let Y₃ (s : V.CK × ((V.CRS × V.Trap) × ExtTrap) × V.Salt) : Experiment :=
    P.sig.keyGen >>= fun ks =>
      (simBindGame w P B pol s.1 s.2.1.1.1 s.2.1.1.2 ks ⟨true, none, none⟩ false none
        (fun _ ρ => decide (∃ j < ρ.nextId,
          ρ.openAtCert w P E s.1 s.2.1.1.1 s.2.1.2 B j = true))).run (A (s.1, s.2.1.1.1))
  have hdrop (f : V.CK → (V.CRS × V.Trap) × ExtTrap → Experiment) :
      ProbComp.eval (setup >>= fun s => f s.1 s.2.1) =
        ProbComp.eval (P.com.keyGen >>= fun ck => seSetup >>= fun ct => f ck ct) := by
    simp only [setup, bindSeSetup, bind_assoc, pure_bind, ProbComp.eval_bind, PMF.bind_const]
  have hsim_eq : ProbComp.eval (P.com.keyGen >>= fun ck => P.nizk.simSetup >>= fun ct =>
        (spendSignGame (voleActSim w P ct.2) B pol .honest (ck, ct.1)
          (fun _ st => spendChangedBool B st)).run (A (ck, ct.1))) =
      ProbComp.eval (setup >>= X) := by
    rw [hdrop fun ck ct => P.sig.keyGen >>= fun ks =>
      (simBindGame w P B pol ck ct.1.1 ct.1.2 ks ⟨true, none, none⟩ false none
        (fun _ ρ => decide (∃ a ∈ ρ.accepted,
          bindChangedAt B ρ.notes ρ.revealed ρ.signed a))).run (A (ck, ct.1.1))]
    simp only [ProbComp.eval_bind, ← hse, ProbComp.eval_map, PMF.bind_map, Function.comp_def]
    refine congrArg _ (funext fun ck => congrArg _ (funext fun ct => ?_))
    have := eval_voleActSim_eq_simBindGame w P B pol ck ct.1.1 ct.1.2 (A (ck, ct.1.1))
    simpa only [ProbComp.eval_bind, spendChangedBool] using this
  have hfour : Pr[setup >>= X] ≤
      Pr[setup >>= Y₀] + Pr[setup >>= Y₁] + Pr[setup >>= Y₂] + Pr[setup >>= Y₃] := by
    refine pr_bind_le_four setup fun s => ?_
    let g : Fin 4 → V.SPK × V.SSK → Out → BindState w V SCtx Origin D → Bool :=
      fun i ks _ ρ => match i with
        | 0 => match ρ.seCandidate s.1 B with
            | none => false
            | some xπ => decide (xπ.1 ∉ ρ.simLog) &&
                Escapes P.nizk E (spendRel w .full P) s.2.1.1.1 s.2.1.2 xπ.1 xπ.2
        | 1 =>
            let fg := (ρ.sigCandidate w P E s.1 s.2.1.1.1 s.2.1.2 B).getD (dummyForgery P s.1 s.2.2)
            P.sig.verify ks.1 fg.1 fg.2 && decide (fg.1 ∉ ρ.certs.map BindCert.tag)
        | 2 => (P.com.toScheme hM).isBindingCollision s.1
            ((ρ.collCandidate w P E s.1 s.2.1.1.1 s.2.1.2 B).getD (dummyCollision P s.1))
        | 3 => decide (∃ j < ρ.nextId, ρ.openAtCert w P E s.1 s.2.1.1.1 s.2.1.2 B j = true)
    have hs := eval_bind_true_le_sum (Finset.univ : Finset (Fin 4)) P.sig.keyGen
      (X := fun ks =>
        (simBindGame w P B pol s.1 s.2.1.1.1 s.2.1.1.2 ks ⟨true, none, none⟩ false none
          (fun _ ρ => decide (∃ a ∈ ρ.accepted,
            bindChangedAt B ρ.notes ρ.revealed ρ.signed a))).run (A (s.1, s.2.1.1.1)))
      (Y := fun i ks =>
        (simBindGame w P B pol s.1 s.2.1.1.1 s.2.1.1.2 ks ⟨true, none, none⟩ false none
          (g i ks)).run (A (s.1, s.2.1.1.1)))
      fun ks hks => by
        let G := simBindGame (Out := Out) w P B pol s.1 s.2.1.1.1 s.2.1.1.2 ks
          ⟨true, none, none⟩ false none (fun _ _ => false)
        have hinv := OracleGame.forall_mem_support_law G
          (BindInv w P B s.1 s.2.1.1.1 ks.1)
          (fun ps hps => by
            simp only [G, simBindGame, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hps
            subst hps; exact ⟨rfl, by simp [BindState.empty], by simp [BindState.empty],
              by simp [BindState.empty], by simp [BindState.empty], by simp [BindState.empty],
              by simp [BindState.empty]⟩)
          (fun qry _ hρ => bindInv_step hsig B pol s.1 s.2.1.1.1 s.2.1.1.2 hks qry hρ)
          (A (s.1, s.2.1.1.1))
        refine OracleGame.eval_run_true_le_sum Finset.univ G _ (fun i => g i ks)
          (A (s.1, s.2.1.1.1)) fun z hz hw' => ?_
        simp only [decide_eq_true_eq] at hw'
        rcases bindInv_decompose hM E B s.2.1.2 s.2.2 (hinv z hz) hw' with
          h0 | h1 | h2 | h3
        · exact ⟨0, Finset.mem_univ _, h0⟩
        · exact ⟨1, Finset.mem_univ _, h1⟩
        · exact ⟨2, Finset.mem_univ _, h2⟩
        · exact ⟨3, Finset.mem_univ _, h3⟩
    simpa only [Fin.sum_univ_four, X, Y₀, Y₁, Y₂, Y₃, g] using hs
  have hY₀ : ProbComp.eval (setup >>= Y₀) =
      ProbComp.eval (crsSimExtractExperiment P.nizk seSetup E (spendRel w .full P)
        (bindSeReduction w P B pol A)) := by
    rw [hdrop fun ck ct => P.sig.keyGen >>= fun ks =>
      (simBindGame w P B pol ck ct.1.1 ct.1.2 ks ⟨true, none, none⟩ false none
        (fun _ ρ => match ρ.seCandidate ck B with
          | none => false
          | some xπ => decide (xπ.1 ∉ ρ.simLog) &&
              Escapes P.nizk E (spendRel w .full P) ct.1.1 ct.2 xπ.1 xπ.2)).run (A (ck, ct.1.1))]
    simp only [crsSimExtractExperiment, ProbComp.eval_bind]
    rw [PMF.bind_comm]
    refine congrArg _ (funext fun ct => ?_)
    unfold bindSeReduction
    rw [eval_run_sample_bind]
    simp only [bind_assoc, pure_bind, ProbComp.eval_bind]
    refine congrArg _ (funext fun ck => congrArg _ (funext fun ks => ?_))
    rw [eval_simBind_eq_seRed, Reduction.run_game]
    rfl
  have hY₁ : ProbComp.eval (setup >>= Y₁) =
      ProbComp.eval ((sigGame P.sig).run (bindSigReduction w P seSetup E B pol A)) := by
    unfold bindSigReduction
    rw [eval_run_sample_bind]
    refine eval_bind_congr_of_support setup fun s _ => ?_
    rw [← Reduction.run_game]
    exact eval_simBind_eq_sigRed w P E B pol s.1 s.2.1.1.1 s.2.1.1.2 s.2.1.2 s.2.2 _
  have hY₂ : ProbComp.eval (setup >>= Y₂) =
      ProbComp.eval ((P.com.toScheme hM).bindingExperiment
        (bindCollReduction w P seSetup E B pol A)) := by
    rw [hdrop fun ck ct => P.sig.keyGen >>= fun ks =>
      (simBindGame w P B pol ck ct.1.1 ct.1.2 ks ⟨true, none, none⟩ false none
        (fun _ ρ => (P.com.toScheme hM).isBindingCollision ck
          ((ρ.collCandidate w P E ck ct.1.1 ct.2 B).getD (dummyCollision P ck)))).run
        (A (ck, ct.1.1))]
    simp only [Commitment.Scheme.bindingExperiment, HashCommitment.toScheme, bindCollReduction,
      bind_assoc, pure_bind]
    refine congrArg ProbComp.eval (bind_congr fun ck => bind_congr fun ct =>
      bind_congr fun ks => OracleGame.run_eq_exec _ _)
  have hY₃ : ProbComp.eval (setup >>= Y₃) =
      ProbComp.eval (P.com.keyGen >>= fun ck => seSetup >>= fun ct => P.sig.keyGen >>= fun ks =>
        (simBindGame w P B pol ck ct.1.1 ct.1.2 ks ⟨true, none, none⟩ false none
          (fun _ ρ => decide (∃ j < ρ.nextId,
            ρ.openAtCert w P E ck ct.1.1 ct.2 B j = true))).run (A (ck, ct.1.1))) :=
    hdrop fun ck ct => P.sig.keyGen >>= fun ks =>
      (simBindGame w P B pol ck ct.1.1 ct.1.2 ks ⟨true, none, none⟩ false none
        (fun _ ρ => decide (∃ j < ρ.nextId,
          ρ.openAtCert w P E ck ct.1.1 ct.2 B j = true))).run (A (ck, ct.1.1))
  have hopen := pr_openAny_le w hw hsig seSetup E B pol hA
  rw [← hsim_eq, hY₀, hY₁, hY₂, hY₃] at hfour
  unfold bindAdv at hopen
  unfold crsSimExtractAdv sigUfAdv bindAdv
  dsimp only [hM] at hfour
  linarith

/-- **VOLE-ACT `actBindAdv` against single-instance primitive experiments (`mode = .honest`).**
Assuming `1 < 2 ^ w`, `P.sig.Correct`, a joint-CRS `seSetup` whose `(CRS, Trap)` marginal matches
`P.nizk.simSetup` (`hse`), and a `q`-query-bounded adversary `A` (`hA`), bounds `actBindAdv` by:
`MoleSpec.Credential.Prims`'s multi-theorem adaptive `zkAdv` (strictly stronger than
`cslib-frontier`'s single-theorem `CRSNIZK.zkAdvantage`), this module's fresh-statement
`crsSimExtractAdv` (bridged to `MintPresent.simExtractFailExperiment` by
`eval_crsSimExtractExperiment_eq_simExtractFail`), `cslib-frontier`'s
`Signature.Scheme.eufCmaExperiment`, `Commitment.Scheme.bindingExperiment` on `bindCollReduction`,
and `q * (hidingExperiment + bindingExperiment)` where the linear factor `q` (not `q²`, because
`bindHideReduction` makes at most `1` query) multiplies **both** single-commitment
`Commitment.Scheme.hidingExperiment` and `Commitment.Scheme.bindingExperiment` on
`bindOpenCollReduction` (`1 + q` binding terms total).

Scope: `bindSigReduction`, `bindCollReduction`, `bindHideReduction`, and `bindOpenCollReduction`
invoke `seSetup`, `simProve`, and `E` internally (no running-time bound); joint-CRS `seSetup`
excludes dual-mode/statistically-ZK NIZKs and bridging to ROM/Fiat–Shamir VOLEitH is external;
`spendSign` is terminal per slot in `.honest`; and `com'`/`π` are not bound. -/
theorem actBindAdv_voleAct_le_hiding {Out : Type} (w : ℕ) (hw : 1 < 2 ^ w) (P : VoleActPrims w V)
    (hsig : P.sig.Correct) (seSetup : ProbComp ((V.CRS × V.Trap) × ExtTrap))
    (hse : ProbComp.eval (Prod.fst <$> seSetup) = ProbComp.eval P.nizk.simSetup)
    (E : Extractor V.CRS ExtTrap (SpendStmt V) (SpendWit V) V.Pi)
    (B : SpendReqBinding SCtx Origin D V.Chal) (pol : VerifyPolicy Origin)
    {A : SpendSignAdversary w (voleActTypes V) SCtx Origin D Out} {q : ℕ}
    (hA : ∀ pp pk, (A pp pk).IsQueryBounded q) :
    let hM := comMsg_nontrivial w hw V
    let R := hideOneReduction P.com hM (dummyMsg w V) 1
      (bindHideReduction w hw P seSetup E B pol q A)
    actBindAdv (voleAct w .full P).toActScheme B pol .honest A ≤
      (zkAdv P.nizk (spendRel w .full P) (bindZkReduction w P B pol A) : ℝ) +
        crsSimExtractAdv P.nizk seSetup E (spendRel w .full P) (bindSeReduction w P B pol A) +
        Pr[P.sig.eufCmaExperiment (bindSigReduction w P seSetup E B pol A)] +
        Pr[(P.com.toScheme hM).bindingExperiment (bindCollReduction w P seSetup E B pol A)] +
        (q : ℝ) *
          ((Adv[(P.com.toScheme hM).hidingExperiment R false,
              (P.com.toScheme hM).hidingExperiment R true] : ℝ) +
            Pr[(P.com.toScheme hM).bindingExperiment
              (bindOpenCollReduction w hw P seSetup E B pol q A)]) := by
  dsimp only
  have h := actBindAdv_voleAct_le w hw P hsig seSetup hse E B pol hA
  have hhide := hideAdv_eq_mul_hidingExperiment P.com (comMsg_nontrivial w hw V) (dummyMsg w V)
    (bindHideReduction w hw P seSetup E B pol q A)
    (fun ck _ => isQueryBounded_bindHideReduction w hw P seSetup E B pol q A ck)
  rw [Nat.cast_one, one_mul] at hhide
  dsimp only at h
  unfold sigUfAdv bindAdv at h
  rwa [pr_run_sigGame, hhide] at h

omit [DecidableEq V.CK] [DecidableEq V.SPK] [DecidableEq V.Chal] in
private theorem simBind_four_way_with {Out : Type} (w : ℕ) (hw : 1 < 2 ^ w)
    {P : VoleActPrims w V} (hsig : P.sig.Correct)
    (seSetup : ProbComp ((V.CRS × V.Trap) × ExtTrap))
    (E : Extractor V.CRS ExtTrap (SpendStmt V) (SpendWit V) V.Pi)
    (B : SpendReqBinding SCtx Origin D V.Chal) (pol : VerifyPolicy Origin)
    (pred : List (TrackedNote (voleActTypes V)) → Finset ℕ →
      List (SignedSpend (voleActTypes V) SCtx Origin D) →
      AcceptedSpend (voleActTypes V) SCtx Origin D → Bool)
    (isFresh : V.CK → BindState w V SCtx Origin D → SpendStmt V × V.Pi → Bool)
    (hunr : ∀ ck crs pk ρ a, BindInv w P B ck crs pk ρ →
      pred ρ.notes ρ.revealed ρ.signed a = true →
      bindUnrevealed ρ.notes ρ.revealed a.ctx a.nf)
    (hfresh : ∀ ck crs pk ρ a, BindInv w P B ck crs pk ρ →
      a ∈ ρ.accepted → pred ρ.notes ρ.revealed ρ.signed a = true →
      isFresh ck ρ (acceptedStmt ck ρ.pk B a, a.pres.2.2.2) = true)
    (A : SpendSignAdversary w (voleActTypes V) SCtx Origin D Out) :
    let hM := comMsg_nontrivial w hw V
    let setup := bindSeSetup P seSetup
    Pr[setup >>= fun s => P.sig.keyGen >>= fun ks =>
      (simBindGame w P B pol s.1 s.2.1.1.1 s.2.1.1.2 ks ⟨true, none, none⟩ false none
        (fun _ ρ => decide (∃ a ∈ ρ.accepted, pred ρ.notes ρ.revealed ρ.signed a = true))).run
          (A (s.1, s.2.1.1.1))] ≤
      Pr[setup >>= fun s => P.sig.keyGen >>= fun ks =>
        (simBindGame w P B pol s.1 s.2.1.1.1 s.2.1.1.2 ks ⟨true, none, none⟩ false none
          (fun _ ρ => match ρ.seCandidateWith s.1 B pred with
            | none => false
            | some xπ => isFresh s.1 ρ xπ &&
                Escapes P.nizk E (spendRel w .full P) s.2.1.1.1 s.2.1.2 xπ.1 xπ.2)).run
          (A (s.1, s.2.1.1.1))] +
      Pr[setup >>= fun s => P.sig.keyGen >>= fun ks =>
        (simBindGame w P B pol s.1 s.2.1.1.1 s.2.1.1.2 ks ⟨true, none, none⟩ false none
          (fun _ ρ =>
            let fg := (ρ.sigCandidateWith w P E s.1 s.2.1.1.1 s.2.1.2 B pred).getD
              (dummyForgery P s.1 s.2.2)
            P.sig.verify ks.1 fg.1 fg.2 && decide (fg.1 ∉ ρ.certs.map BindCert.tag))).run
          (A (s.1, s.2.1.1.1))] +
      Pr[setup >>= fun s => P.sig.keyGen >>= fun ks =>
        (simBindGame w P B pol s.1 s.2.1.1.1 s.2.1.1.2 ks ⟨true, none, none⟩ false none
          (fun _ ρ => (P.com.toScheme hM).isBindingCollision s.1
            ((ρ.collCandidateWith w P E s.1 s.2.1.1.1 s.2.1.2 B pred).getD
              (dummyCollision P s.1)))).run (A (s.1, s.2.1.1.1))] +
      Pr[setup >>= fun s => P.sig.keyGen >>= fun ks =>
        (simBindGame w P B pol s.1 s.2.1.1.1 s.2.1.1.2 ks ⟨true, none, none⟩ false none
          (fun _ ρ => decide (∃ j < ρ.nextId,
            ρ.openAtCertWith w P E s.1 s.2.1.1.1 s.2.1.2 B pred j = true))).run
          (A (s.1, s.2.1.1.1))] := by
  dsimp only
  let hM := comMsg_nontrivial w hw V
  refine pr_bind_le_four (bindSeSetup P seSetup) fun s => ?_
  let g : Fin 4 → V.SPK × V.SSK → Out → BindState w V SCtx Origin D → Bool :=
    fun i ks _ ρ => match i with
      | 0 => match ρ.seCandidateWith s.1 B pred with
          | none => false
          | some xπ => isFresh s.1 ρ xπ &&
              Escapes P.nizk E (spendRel w .full P) s.2.1.1.1 s.2.1.2 xπ.1 xπ.2
      | 1 =>
          let fg := (ρ.sigCandidateWith w P E s.1 s.2.1.1.1 s.2.1.2 B pred).getD
            (dummyForgery P s.1 s.2.2)
          P.sig.verify ks.1 fg.1 fg.2 && decide (fg.1 ∉ ρ.certs.map BindCert.tag)
      | 2 => (P.com.toScheme hM).isBindingCollision s.1
          ((ρ.collCandidateWith w P E s.1 s.2.1.1.1 s.2.1.2 B pred).getD (dummyCollision P s.1))
      | 3 => decide (∃ j < ρ.nextId, ρ.openAtCertWith w P E s.1 s.2.1.1.1 s.2.1.2 B pred j = true)
  have hs := eval_bind_true_le_sum (Finset.univ : Finset (Fin 4)) P.sig.keyGen
    (X := fun ks =>
      (simBindGame w P B pol s.1 s.2.1.1.1 s.2.1.1.2 ks ⟨true, none, none⟩ false none
        (fun _ ρ => decide (∃ a ∈ ρ.accepted, pred ρ.notes ρ.revealed ρ.signed a = true))).run
          (A (s.1, s.2.1.1.1)))
    (Y := fun i ks =>
      (simBindGame w P B pol s.1 s.2.1.1.1 s.2.1.1.2 ks ⟨true, none, none⟩ false none
        (g i ks)).run (A (s.1, s.2.1.1.1)))
    fun ks hks => by
      let G := simBindGame (Out := Out) w P B pol s.1 s.2.1.1.1 s.2.1.1.2 ks
        ⟨true, none, none⟩ false none (fun _ _ => false)
      have hinv := OracleGame.forall_mem_support_law G (BindInv w P B s.1 s.2.1.1.1 ks.1)
        (fun ps hps => by
          simp only [G, simBindGame, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hps
          subst hps; exact ⟨rfl, by simp [BindState.empty], by simp [BindState.empty],
            by simp [BindState.empty], by simp [BindState.empty], by simp [BindState.empty],
            by simp [BindState.empty]⟩)
        (fun qry _ hρ => bindInv_step hsig B pol s.1 s.2.1.1.1 s.2.1.1.2 hks qry hρ)
        (A (s.1, s.2.1.1.1))
      refine OracleGame.eval_run_true_le_sum Finset.univ G _ (fun i => g i ks)
        (A (s.1, s.2.1.1.1)) fun z hz hw' => ?_
      simp only [decide_eq_true_eq] at hw'
      have hbi := hinv z hz
      rcases bindInv_decompose_with hM E B s.2.1.2 s.2.2 pred (isFresh s.1) hbi
          (fun a _ hch => hunr s.1 s.2.1.1.1 ks.1 z.2 a hbi hch)
          (fun a ha hch => hfresh s.1 s.2.1.1.1 ks.1 z.2 a hbi ha hch)
          hw' with h0 | h1 | h2 | h3
      · exact ⟨0, Finset.mem_univ _, h0⟩
      · exact ⟨1, Finset.mem_univ _, h1⟩
      · exact ⟨2, Finset.mem_univ _, h2⟩
      · exact ⟨3, Finset.mem_univ _, h3⟩
  simpa only [Fin.sum_univ_four, g] using hs

/-! ### Part 1(a): Weak-SE commitment-aware (`com'`) spend-binding discharges -/

/-- **VOLE-ACT primitive discharge of `actBindComAdv` with note-creating-query guessing factor
(`mode = .honest`, weak SE).** Any accepted spend carrying an unrevealed honest `(ctx, nf)` that
alters `challenge_digest`, `s`, or `com'` (`voleActPresCom`) is bounded under the **existing
fresh-statement (weak) `crsSimExtractAdv`** assumption, with the hiding/open-collision factor
tightened to the note-creating-query budget `qNote` (`.issue`, `.present`, `.finalize`). -/
theorem actBindComAdv_voleAct_le_noteQueries {Out : Type} (w : ℕ) (hw : 1 < 2 ^ w)
    (P : VoleActPrims w V) (hsig : P.sig.Correct)
    (seSetup : ProbComp ((V.CRS × V.Trap) × ExtTrap))
    (hse : ProbComp.eval (Prod.fst <$> seSetup) = ProbComp.eval P.nizk.simSetup)
    (E : Extractor V.CRS ExtTrap (SpendStmt V) (SpendWit V) V.Pi)
    (B : SpendReqBinding SCtx Origin D V.Chal) (pol : VerifyPolicy Origin)
    {A : SpendSignAdversary w (voleActTypes V) SCtx Origin D Out} {qNote : ℕ}
    (hNote : ∀ pp pk,
      OracleComp.IsCostBounded (Sum.elim (fun _ => 0) spendNoteCreateCost) (A pp pk) qNote) :
    let hM := comMsg_nontrivial w hw V
    actBindComAdv (voleAct w .full P).toActScheme voleActPresCom B pol .honest A ≤
      (zkAdv P.nizk (spendRel w .full P) (bindComZkReduction w P B pol A) : ℝ) +
        crsSimExtractAdv P.nizk seSetup E (spendRel w .full P) (bindComSeReduction w P B pol A) +
        sigUfAdv P.sig (bindComSigReduction w P seSetup E B pol A) +
        bindAdv P.com hM (bindComCollReduction w P seSetup E B pol A) +
        (qNote : ℝ) *
          ((hideAdv P.com (bindComHideReduction w hw P seSetup E B pol qNote A) : ℝ) +
            bindAdv P.com hM (bindComOpenCollReduction w hw P seSetup E B pol qNote A)) := by
  dsimp only
  let hM := comMsg_nontrivial w hw V
  let pred := bindChangedComPred B
  have hzk : actBindComAdv (voleAct w .full P).toActScheme voleActPresCom B pol .honest A ≤
      (zkAdv P.nizk (spendRel w .full P) (bindComZkReduction w P B pol A) : ℝ) +
        Pr[P.com.keyGen >>= fun ck => P.nizk.simSetup >>= fun ct =>
          (spendSignGame (voleActSim w P ct.2) B pol .honest (ck, ct.1)
            (fun _ st => spendChangedComBool B st)).run (A (ck, ct.1))] :=
    spendSign_le_zk_add_sim w P B pol (spendChangedComBool B) A
  let setup := bindSeSetup P seSetup
  let X (s : V.CK × ((V.CRS × V.Trap) × ExtTrap) × V.Salt) : Experiment :=
    P.sig.keyGen >>= fun ks =>
      (simBindGame w P B pol s.1 s.2.1.1.1 s.2.1.1.2 ks ⟨true, none, none⟩ false none
        (fun _ ρ => decide (∃ a ∈ ρ.accepted, pred ρ.notes ρ.revealed ρ.signed a = true))).run
          (A (s.1, s.2.1.1.1))
  let Y₀ (s : V.CK × ((V.CRS × V.Trap) × ExtTrap) × V.Salt) : Experiment :=
    P.sig.keyGen >>= fun ks =>
      (simBindGame w P B pol s.1 s.2.1.1.1 s.2.1.1.2 ks ⟨true, none, none⟩ false none
        (fun _ ρ => match ρ.seCandidateWith s.1 B pred with
          | none => false
          | some xπ => decide (xπ.1 ∉ ρ.simLog) &&
              Escapes P.nizk E (spendRel w .full P) s.2.1.1.1 s.2.1.2 xπ.1 xπ.2)).run
        (A (s.1, s.2.1.1.1))
  let Y₁ (s : V.CK × ((V.CRS × V.Trap) × ExtTrap) × V.Salt) : Experiment :=
    P.sig.keyGen >>= fun ks =>
      (simBindGame w P B pol s.1 s.2.1.1.1 s.2.1.1.2 ks ⟨true, none, none⟩ false none
        (fun _ ρ =>
          let fg := (ρ.sigCandidateWith w P E s.1 s.2.1.1.1 s.2.1.2 B pred).getD
            (dummyForgery P s.1 s.2.2)
          P.sig.verify ks.1 fg.1 fg.2 && decide (fg.1 ∉ ρ.certs.map BindCert.tag))).run
        (A (s.1, s.2.1.1.1))
  let Y₂ (s : V.CK × ((V.CRS × V.Trap) × ExtTrap) × V.Salt) : Experiment :=
    P.sig.keyGen >>= fun ks =>
      (simBindGame w P B pol s.1 s.2.1.1.1 s.2.1.1.2 ks ⟨true, none, none⟩ false none
        (fun _ ρ => (P.com.toScheme hM).isBindingCollision s.1
          ((ρ.collCandidateWith w P E s.1 s.2.1.1.1 s.2.1.2 B pred).getD
            (dummyCollision P s.1)))).run (A (s.1, s.2.1.1.1))
  let Y₃ (s : V.CK × ((V.CRS × V.Trap) × ExtTrap) × V.Salt) : Experiment :=
    P.sig.keyGen >>= fun ks =>
      (simBindGame w P B pol s.1 s.2.1.1.1 s.2.1.1.2 ks ⟨true, none, none⟩ false none
        (fun _ ρ => decide (∃ j < ρ.nextId,
          ρ.openAtCertWith w P E s.1 s.2.1.1.1 s.2.1.2 B pred j = true))).run (A (s.1, s.2.1.1.1))
  have hdrop (f : V.CK → (V.CRS × V.Trap) × ExtTrap → Experiment) :
      ProbComp.eval (setup >>= fun s => f s.1 s.2.1) =
        ProbComp.eval (P.com.keyGen >>= fun ck => seSetup >>= fun ct => f ck ct) := by
    simp only [setup, bindSeSetup, bind_assoc, pure_bind, ProbComp.eval_bind, PMF.bind_const]
  have hsim_eq : ProbComp.eval (P.com.keyGen >>= fun ck => P.nizk.simSetup >>= fun ct =>
        (spendSignGame (voleActSim w P ct.2) B pol .honest (ck, ct.1)
          (fun _ st => spendChangedComBool B st)).run (A (ck, ct.1))) =
      ProbComp.eval (setup >>= X) := by
    rw [hdrop fun ck ct => P.sig.keyGen >>= fun ks =>
      (simBindGame w P B pol ck ct.1.1 ct.1.2 ks ⟨true, none, none⟩ false none
        (fun _ ρ => decide (∃ a ∈ ρ.accepted, pred ρ.notes ρ.revealed ρ.signed a = true))).run
          (A (ck, ct.1.1))]
    simp only [ProbComp.eval_bind, ← hse, ProbComp.eval_map, PMF.bind_map, Function.comp_def]
    refine congrArg _ (funext fun ck => congrArg _ (funext fun ct => ?_))
    have h := eval_voleActSim_eq_simBindGame_with w P B pol ck ct.1.1 ct.1.2
      (fun v => decide (∃ a ∈ v.accepted, pred v.notes v.revealed v.signed a = true))
      (A (ck, ct.1.1))
    have heq : (fun (_ : Out) (st : SpendSignState (voleActTypes V) SCtx Origin D) =>
        spendChangedComBool B st) =
      (fun (_ : Out) (st : SpendSignState (voleActTypes V) SCtx Origin D) =>
        decide (∃ a ∈ (simViewOfSign st).accepted,
          pred (simViewOfSign st).notes (simViewOfSign st).revealed (simViewOfSign st).signed a =
            true)) := by
      funext _ st
      refine decide_eq_decide.mpr (exists_congr fun a => and_congr_right fun _ => ?_)
      simp only [pred, bindChangedComPred, SpendChangedComAt,
        UnrevealedHonestNf, bindChangedComAt, bindUnrevealed, simViewOfSign]
      exact decide_eq_true_iff.symm
    have hfin_eq : (fun (_ : Out) (ρ : BindState w V SCtx Origin D) =>
        decide (∃ a ∈ (simViewOfBind ρ).accepted,
          pred (simViewOfBind ρ).notes (simViewOfBind ρ).revealed (simViewOfBind ρ).signed a =
            true)) =
      (fun (_ : Out) (ρ : BindState w V SCtx Origin D) =>
        decide (∃ a ∈ ρ.accepted, pred ρ.notes ρ.revealed ρ.signed a = true)) :=
      funext fun _ => funext fun ρ => decide_eq_decide.mpr (by simp only [simViewOfBind])
    rw [heq]
    rw [hfin_eq] at h
    simpa only [ProbComp.eval_bind] using h
  have hfour : Pr[setup >>= X] ≤
      Pr[setup >>= Y₀] + Pr[setup >>= Y₁] + Pr[setup >>= Y₂] + Pr[setup >>= Y₃] :=
    simBind_four_way_with w hw hsig seSetup E B pol pred
      (fun _ ρ xπ => decide (xπ.1 ∉ ρ.simLog))
      (fun _ _ _ _ _ _ hch => by
        simp only [pred, bindChangedComPred, decide_eq_true_eq] at hch; exact hch.1)
      (fun _ _ _ ρ a hbi _ hch => decide_eq_true fun hmem => by
        simp only [pred, bindChangedComPred, decide_eq_true_eq] at hch
        obtain ⟨e, he, hc, hn, hchal, hs, hcom⟩ := hbi.simLog_ok _ hmem
        rcases hch.2 e he hc.symm hn.symm with hne | hne | hne
        · exact hne hchal.symm
        · exact hne hs.symm
        · exact hne hcom.symm)
      A
  have hY₀ : ProbComp.eval (setup >>= Y₀) =
      ProbComp.eval (crsSimExtractExperiment P.nizk seSetup E (spendRel w .full P)
        (bindComSeReduction w P B pol A)) := by
    rw [hdrop fun ck ct => P.sig.keyGen >>= fun ks =>
      (simBindGame w P B pol ck ct.1.1 ct.1.2 ks ⟨true, none, none⟩ false none
        (fun _ ρ => match ρ.seCandidateWith ck B pred with
          | none => false
          | some xπ => decide (xπ.1 ∉ ρ.simLog) &&
              Escapes P.nizk E (spendRel w .full P) ct.1.1 ct.2 xπ.1 xπ.2)).run (A (ck, ct.1.1))]
    simp only [crsSimExtractExperiment, ProbComp.eval_bind]
    rw [PMF.bind_comm]
    refine congrArg _ (funext fun ct => ?_)
    unfold bindComSeReduction
    rw [eval_run_sample_bind]
    simp only [bind_assoc, pure_bind, ProbComp.eval_bind]
    refine congrArg _ (funext fun ck => congrArg _ (funext fun ks => ?_))
    rw [eval_simBind_eq_seRed_with, Reduction.run_game]
    rfl
  have hY₁ : ProbComp.eval (setup >>= Y₁) =
      ProbComp.eval ((sigGame P.sig).run (bindComSigReduction w P seSetup E B pol A)) := by
    unfold bindComSigReduction
    rw [eval_run_sample_bind]
    refine eval_bind_congr_of_support setup fun s _ => ?_
    rw [← Reduction.run_game]
    exact eval_simBind_eq_sigRed_with w P B pol s.1 s.2.1.1.1 s.2.1.1.2 s.2.2 _ _
  have hY₂ : ProbComp.eval (setup >>= Y₂) =
      ProbComp.eval ((P.com.toScheme hM).bindingExperiment
        (bindComCollReduction w P seSetup E B pol A)) := by
    rw [hdrop fun ck ct => P.sig.keyGen >>= fun ks =>
      (simBindGame w P B pol ck ct.1.1 ct.1.2 ks ⟨true, none, none⟩ false none
        (fun _ ρ => (P.com.toScheme hM).isBindingCollision ck
          ((ρ.collCandidateWith w P E ck ct.1.1 ct.2 B pred).getD (dummyCollision P ck)))).run
        (A (ck, ct.1.1))]
    simp only [Commitment.Scheme.bindingExperiment, HashCommitment.toScheme, bindComCollReduction,
      bind_assoc, pure_bind]
    refine congrArg ProbComp.eval (bind_congr fun ck => bind_congr fun ct =>
      bind_congr fun ks => OracleGame.run_eq_exec _ _)
  have hY₃ : ProbComp.eval (setup >>= Y₃) =
      ProbComp.eval (P.com.keyGen >>= fun ck => seSetup >>= fun ct => P.sig.keyGen >>= fun ks =>
        (simBindGame w P B pol ck ct.1.1 ct.1.2 ks ⟨true, none, none⟩ false none
          (fun _ ρ => decide (∃ j < ρ.nextId,
            ρ.openAtCertWith w P E ck ct.1.1 ct.2 B pred j = true))).run (A (ck, ct.1.1))) :=
    hdrop fun ck ct => P.sig.keyGen >>= fun ks =>
      (simBindGame w P B pol ck ct.1.1 ct.1.2 ks ⟨true, none, none⟩ false none
        (fun _ ρ => decide (∃ j < ρ.nextId,
          ρ.openAtCertWith w P E ck ct.1.1 ct.2 B pred j = true))).run (A (ck, ct.1.1))
  have hopen := pr_openAny_le_with w hw hsig seSetup E B pol pred hNote
  rw [← hsim_eq, hY₀, hY₁, hY₂, hY₃] at hfour
  unfold bindComHideReduction bindComOpenCollReduction
  unfold bindAdv at hopen
  unfold crsSimExtractAdv sigUfAdv bindAdv
  dsimp only [hM] at hfour
  linarith

/-- **VOLE-ACT primitive discharge of `actBindComAdv` (`mode = .honest`, weak SE).** Protects
`(chal, s)` AND the change commitment `com'` (`voleActPresCom`) under the **existing fresh-statement
(weak) `crsSimExtractAdv`** assumption. -/
theorem actBindComAdv_voleAct_le {Out : Type} (w : ℕ) (hw : 1 < 2 ^ w) (P : VoleActPrims w V)
    (hsig : P.sig.Correct) (seSetup : ProbComp ((V.CRS × V.Trap) × ExtTrap))
    (hse : ProbComp.eval (Prod.fst <$> seSetup) = ProbComp.eval P.nizk.simSetup)
    (E : Extractor V.CRS ExtTrap (SpendStmt V) (SpendWit V) V.Pi)
    (B : SpendReqBinding SCtx Origin D V.Chal) (pol : VerifyPolicy Origin)
    {A : SpendSignAdversary w (voleActTypes V) SCtx Origin D Out} {q : ℕ}
    (hA : ∀ pp pk, (A pp pk).IsQueryBounded q) :
    let hM := comMsg_nontrivial w hw V
    actBindComAdv (voleAct w .full P).toActScheme voleActPresCom B pol .honest A ≤
      (zkAdv P.nizk (spendRel w .full P) (bindComZkReduction w P B pol A) : ℝ) +
        crsSimExtractAdv P.nizk seSetup E (spendRel w .full P) (bindComSeReduction w P B pol A) +
        sigUfAdv P.sig (bindComSigReduction w P seSetup E B pol A) +
        bindAdv P.com hM (bindComCollReduction w P seSetup E B pol A) +
        (q : ℝ) *
          ((hideAdv P.com (bindComHideReduction w hw P seSetup E B pol q A) : ℝ) +
            bindAdv P.com hM (bindComOpenCollReduction w hw P seSetup E B pol q A)) :=
  actBindComAdv_voleAct_le_noteQueries w hw P hsig seSetup hse E B pol
    fun pp pk => isCostBounded_spendNoteCreateCost_of_queryBounded (hA pp pk)

/-- **VOLE-ACT `actBindComAdv` against single-instance primitive experiments (`mode = .honest`,
weak SE, note-creating-query budget `qNote`).** Protects Client change and refund (`com'`) under
fresh-statement (weak) `crsSimExtractAdv` without requiring strong SE. -/
theorem actBindComAdv_voleAct_le_hiding_noteQueries {Out : Type} (w : ℕ) (hw : 1 < 2 ^ w)
    (P : VoleActPrims w V) (hsig : P.sig.Correct)
    (seSetup : ProbComp ((V.CRS × V.Trap) × ExtTrap))
    (hse : ProbComp.eval (Prod.fst <$> seSetup) = ProbComp.eval P.nizk.simSetup)
    (E : Extractor V.CRS ExtTrap (SpendStmt V) (SpendWit V) V.Pi)
    (B : SpendReqBinding SCtx Origin D V.Chal) (pol : VerifyPolicy Origin)
    {A : SpendSignAdversary w (voleActTypes V) SCtx Origin D Out} {qNote : ℕ}
    (hNote : ∀ pp pk,
      OracleComp.IsCostBounded (Sum.elim (fun _ => 0) spendNoteCreateCost) (A pp pk) qNote) :
    let hM := comMsg_nontrivial w hw V
    let R := hideOneReduction P.com hM (dummyMsg w V) 1
      (bindComHideReduction w hw P seSetup E B pol qNote A)
    actBindComAdv (voleAct w .full P).toActScheme voleActPresCom B pol .honest A ≤
      (zkAdv P.nizk (spendRel w .full P) (bindComZkReduction w P B pol A) : ℝ) +
        crsSimExtractAdv P.nizk seSetup E (spendRel w .full P) (bindComSeReduction w P B pol A) +
        Pr[P.sig.eufCmaExperiment (bindComSigReduction w P seSetup E B pol A)] +
        Pr[(P.com.toScheme hM).bindingExperiment (bindComCollReduction w P seSetup E B pol A)] +
        (qNote : ℝ) *
          ((Adv[(P.com.toScheme hM).hidingExperiment R false,
              (P.com.toScheme hM).hidingExperiment R true] : ℝ) +
            Pr[(P.com.toScheme hM).bindingExperiment
              (bindComOpenCollReduction w hw P seSetup E B pol qNote A)]) := by
  dsimp only
  have h := actBindComAdv_voleAct_le_noteQueries w hw P hsig seSetup hse E B pol hNote
  have hhide := hideAdv_eq_mul_hidingExperiment P.com (comMsg_nontrivial w hw V) (dummyMsg w V)
    (bindComHideReduction w hw P seSetup E B pol qNote A)
    (fun ck _ => isQueryBounded_bindComHideReduction w hw P seSetup E B pol qNote A ck)
  rw [Nat.cast_one, one_mul] at hhide
  dsimp only at h
  unfold sigUfAdv bindAdv at h
  rwa [pr_run_sigGame, hhide] at h

/-- **VOLE-ACT `actBindComAdv` against single-instance primitive experiments (`mode = .honest`,
weak SE).** Protects `(chal, s)` and `com'` (`voleActPresCom`) under fresh-statement (weak)
`crsSimExtractAdv`. -/
theorem actBindComAdv_voleAct_le_hiding {Out : Type} (w : ℕ) (hw : 1 < 2 ^ w)
    (P : VoleActPrims w V) (hsig : P.sig.Correct)
    (seSetup : ProbComp ((V.CRS × V.Trap) × ExtTrap))
    (hse : ProbComp.eval (Prod.fst <$> seSetup) = ProbComp.eval P.nizk.simSetup)
    (E : Extractor V.CRS ExtTrap (SpendStmt V) (SpendWit V) V.Pi)
    (B : SpendReqBinding SCtx Origin D V.Chal) (pol : VerifyPolicy Origin)
    {A : SpendSignAdversary w (voleActTypes V) SCtx Origin D Out} {q : ℕ}
    (hA : ∀ pp pk, (A pp pk).IsQueryBounded q) :
    let hM := comMsg_nontrivial w hw V
    let R := hideOneReduction P.com hM (dummyMsg w V) 1
      (bindComHideReduction w hw P seSetup E B pol q A)
    actBindComAdv (voleAct w .full P).toActScheme voleActPresCom B pol .honest A ≤
      (zkAdv P.nizk (spendRel w .full P) (bindComZkReduction w P B pol A) : ℝ) +
        crsSimExtractAdv P.nizk seSetup E (spendRel w .full P) (bindComSeReduction w P B pol A) +
        Pr[P.sig.eufCmaExperiment (bindComSigReduction w P seSetup E B pol A)] +
        Pr[(P.com.toScheme hM).bindingExperiment (bindComCollReduction w P seSetup E B pol A)] +
        (q : ℝ) *
          ((Adv[(P.com.toScheme hM).hidingExperiment R false,
              (P.com.toScheme hM).hidingExperiment R true] : ℝ) +
            Pr[(P.com.toScheme hM).bindingExperiment
              (bindComOpenCollReduction w hw P seSetup E B pol q A)]) :=
  actBindComAdv_voleAct_le_hiding_noteQueries w hw P hsig seSetup hse E B pol
    fun pp pk => isCostBounded_spendNoteCreateCost_of_queryBounded (hA pp pk)

/-! ### Part 1(b): Strong-SE full-presentation spend-binding discharges -/

/-- **VOLE-ACT primitive discharge of `actBindPresAdv` with note-creating-query guessing factor
(`mode = .honest`, strong SE).** Changing ANY part of the accepted presentation (including `com'`
and proof `π`) counts as a win; discharged under explicit strong simulation-extractability
`strongCrsSimExtractAdv` (fresh `(x, π)` pair). Strong SE for Fiat-Shamir VOLEitH remains an
external primitive-bridge obligation. -/
theorem actBindPresAdv_voleAct_le_noteQueries [DecidableEq V.Pi] {Out : Type} (w : ℕ)
    (hw : 1 < 2 ^ w) (P : VoleActPrims w V) (hsig : P.sig.Correct)
    (seSetup : ProbComp ((V.CRS × V.Trap) × ExtTrap))
    (hse : ProbComp.eval (Prod.fst <$> seSetup) = ProbComp.eval P.nizk.simSetup)
    (E : Extractor V.CRS ExtTrap (SpendStmt V) (SpendWit V) V.Pi)
    (B : SpendReqBinding SCtx Origin D V.Chal) (pol : VerifyPolicy Origin)
    {A : SpendSignAdversary w (voleActTypes V) SCtx Origin D Out} {qNote : ℕ}
    (hNote : ∀ pp pk,
      OracleComp.IsCostBounded (Sum.elim (fun _ => 0) spendNoteCreateCost) (A pp pk) qNote) :
    let hM := comMsg_nontrivial w hw V
    actBindPresAdv (voleAct w .full P).toActScheme B pol .honest A ≤
      (zkAdv P.nizk (spendRel w .full P) (bindPresZkReduction w P B pol A) : ℝ) +
        strongCrsSimExtractAdv P.nizk seSetup E (spendRel w .full P)
          (bindPresStrongSeReduction w P B pol A) +
        sigUfAdv P.sig (bindPresSigReduction w P seSetup E B pol A) +
        bindAdv P.com hM (bindPresCollReduction w P seSetup E B pol A) +
        (qNote : ℝ) *
          ((hideAdv P.com (bindPresHideReduction w hw P seSetup E B pol qNote A) : ℝ) +
            bindAdv P.com hM (bindPresOpenCollReduction w hw P seSetup E B pol qNote A)) := by
  dsimp only
  let hM := comMsg_nontrivial w hw V
  let pred := bindChangedPresPred B
  have hzk : actBindPresAdv (voleAct w .full P).toActScheme B pol .honest A ≤
      (zkAdv P.nizk (spendRel w .full P) (bindPresZkReduction w P B pol A) : ℝ) +
        Pr[P.com.keyGen >>= fun ck => P.nizk.simSetup >>= fun ct =>
          (spendSignGame (voleActSim w P ct.2) B pol .honest (ck, ct.1)
            (fun _ st => spendChangedPresBool B st)).run (A (ck, ct.1))] :=
    spendSign_le_zk_add_sim w P B pol (spendChangedPresBool B) A
  let setup := bindSeSetup P seSetup
  let X (s : V.CK × ((V.CRS × V.Trap) × ExtTrap) × V.Salt) : Experiment :=
    P.sig.keyGen >>= fun ks =>
      (simBindGame w P B pol s.1 s.2.1.1.1 s.2.1.1.2 ks ⟨true, none, none⟩ false none
        (fun _ ρ => decide (∃ a ∈ ρ.accepted, pred ρ.notes ρ.revealed ρ.signed a = true))).run
          (A (s.1, s.2.1.1.1))
  let Y₀ (s : V.CK × ((V.CRS × V.Trap) × ExtTrap) × V.Salt) : Experiment :=
    P.sig.keyGen >>= fun ks =>
      (simBindGame w P B pol s.1 s.2.1.1.1 s.2.1.1.2 ks ⟨true, none, none⟩ false none
        (fun _ ρ => match ρ.seCandidateWith s.1 B pred with
          | none => false
          | some xπ => decide (xπ ∉ signedProofLog s.1 ρ.pk B ρ.signed) &&
              Escapes P.nizk E (spendRel w .full P) s.2.1.1.1 s.2.1.2 xπ.1 xπ.2)).run
        (A (s.1, s.2.1.1.1))
  let Y₁ (s : V.CK × ((V.CRS × V.Trap) × ExtTrap) × V.Salt) : Experiment :=
    P.sig.keyGen >>= fun ks =>
      (simBindGame w P B pol s.1 s.2.1.1.1 s.2.1.1.2 ks ⟨true, none, none⟩ false none
        (fun _ ρ =>
          let fg := (ρ.sigCandidateWith w P E s.1 s.2.1.1.1 s.2.1.2 B pred).getD
            (dummyForgery P s.1 s.2.2)
          P.sig.verify ks.1 fg.1 fg.2 && decide (fg.1 ∉ ρ.certs.map BindCert.tag))).run
        (A (s.1, s.2.1.1.1))
  let Y₂ (s : V.CK × ((V.CRS × V.Trap) × ExtTrap) × V.Salt) : Experiment :=
    P.sig.keyGen >>= fun ks =>
      (simBindGame w P B pol s.1 s.2.1.1.1 s.2.1.1.2 ks ⟨true, none, none⟩ false none
        (fun _ ρ => (P.com.toScheme hM).isBindingCollision s.1
          ((ρ.collCandidateWith w P E s.1 s.2.1.1.1 s.2.1.2 B pred).getD
            (dummyCollision P s.1)))).run (A (s.1, s.2.1.1.1))
  let Y₃ (s : V.CK × ((V.CRS × V.Trap) × ExtTrap) × V.Salt) : Experiment :=
    P.sig.keyGen >>= fun ks =>
      (simBindGame w P B pol s.1 s.2.1.1.1 s.2.1.1.2 ks ⟨true, none, none⟩ false none
        (fun _ ρ => decide (∃ j < ρ.nextId,
          ρ.openAtCertWith w P E s.1 s.2.1.1.1 s.2.1.2 B pred j = true))).run (A (s.1, s.2.1.1.1))
  have hdrop (f : V.CK → (V.CRS × V.Trap) × ExtTrap → Experiment) :
      ProbComp.eval (setup >>= fun s => f s.1 s.2.1) =
        ProbComp.eval (P.com.keyGen >>= fun ck => seSetup >>= fun ct => f ck ct) := by
    simp only [setup, bindSeSetup, bind_assoc, pure_bind, ProbComp.eval_bind, PMF.bind_const]
  have hsim_eq : ProbComp.eval (P.com.keyGen >>= fun ck => P.nizk.simSetup >>= fun ct =>
        (spendSignGame (voleActSim w P ct.2) B pol .honest (ck, ct.1)
          (fun _ st => spendChangedPresBool B st)).run (A (ck, ct.1))) =
      ProbComp.eval (setup >>= X) := by
    rw [hdrop fun ck ct => P.sig.keyGen >>= fun ks =>
      (simBindGame w P B pol ck ct.1.1 ct.1.2 ks ⟨true, none, none⟩ false none
        (fun _ ρ => decide (∃ a ∈ ρ.accepted, pred ρ.notes ρ.revealed ρ.signed a = true))).run
          (A (ck, ct.1.1))]
    simp only [ProbComp.eval_bind, ← hse, ProbComp.eval_map, PMF.bind_map, Function.comp_def]
    refine congrArg _ (funext fun ck => congrArg _ (funext fun ct => ?_))
    have h := eval_voleActSim_eq_simBindGame_with w P B pol ck ct.1.1 ct.1.2
      (fun v => decide (∃ a ∈ v.accepted, pred v.notes v.revealed v.signed a = true))
      (A (ck, ct.1.1))
    have heq : (fun (_ : Out) (st : SpendSignState (voleActTypes V) SCtx Origin D) =>
        spendChangedPresBool B st) =
      (fun (_ : Out) (st : SpendSignState (voleActTypes V) SCtx Origin D) =>
        decide (∃ a ∈ (simViewOfSign st).accepted,
          pred (simViewOfSign st).notes (simViewOfSign st).revealed (simViewOfSign st).signed a =
            true)) := by
      funext _ st
      refine decide_eq_decide.mpr (exists_congr fun a => and_congr_right fun _ => ?_)
      simp only [pred, bindChangedPresPred, SpendChangedPresAt,
        UnrevealedHonestNf, bindChangedPresAt, bindUnrevealed, simViewOfSign]
      exact (@decide_eq_true_iff _
        (instDecidableBindChangedPresAt B st.notes st.revealed st.signed a)).symm
    have hfin_eq : (fun (_ : Out) (ρ : BindState w V SCtx Origin D) =>
        decide (∃ a ∈ (simViewOfBind ρ).accepted,
          pred (simViewOfBind ρ).notes (simViewOfBind ρ).revealed (simViewOfBind ρ).signed a =
            true)) =
      (fun (_ : Out) (ρ : BindState w V SCtx Origin D) =>
        decide (∃ a ∈ ρ.accepted, pred ρ.notes ρ.revealed ρ.signed a = true)) :=
      funext fun _ => funext fun ρ => decide_eq_decide.mpr (by simp only [simViewOfBind])
    rw [heq]
    rw [hfin_eq] at h
    simpa only [ProbComp.eval_bind] using h
  have hfour : Pr[setup >>= X] ≤
      Pr[setup >>= Y₀] + Pr[setup >>= Y₁] + Pr[setup >>= Y₂] + Pr[setup >>= Y₃] :=
    simBind_four_way_with w hw hsig seSetup E B pol pred
      (fun ck ρ xπ => decide (xπ ∉ signedProofLog ck ρ.pk B ρ.signed))
      (fun _ _ _ _ _ _ hch => by
        simp only [pred, bindChangedPresPred, decide_eq_true_eq] at hch; exact hch.1)
      (fun _ _ _ ρ a hbi ha hch => decide_eq_true fun hmem => by
        simp only [pred, bindChangedPresPred, decide_eq_true_eq] at hch
        simp only [signedProofLog, List.mem_map, Prod.mk.injEq] at hmem
        obtain ⟨e, he, hstmt, hpi⟩ := hmem
        have hctx : e.ctx = a.ctx := congrArg SpendStmt.ctx hstmt
        have hchal : B.spendDigest e.sctx e.sb = B.spendDigest a.sctx a.sb :=
          congrArg SpendStmt.chal hstmt
        have hnf : e.nf = a.nf := congrArg SpendStmt.nf hstmt
        have hseq : e.s = a.s := congrArg SpendStmt.s hstmt
        have hcom : e.pres.2.2.1 = a.pres.2.2.1 := congrArg SpendStmt.com' hstmt
        have ⟨hep1, hep2⟩ := hbi.signed_pres_ok e he
        have ⟨hap1, hap2⟩ := hbi.acc_pres_ok a ha
        have hpres : e.pres = a.pres :=
          Prod.ext (by rw [hep1, hap1, hnf])
            (Prod.ext (by rw [hep2, hap2, hseq]) (Prod.ext hcom hpi))
        rcases hch.2 e he hctx hnf with hne | hne | hne
        · exact hne hchal
        · exact hne hseq
        · exact hne hpres)
      A
  have hY₀ : ProbComp.eval (setup >>= Y₀) =
      ProbComp.eval (strongCrsSimExtractExperiment P.nizk seSetup E (spendRel w .full P)
        (bindPresStrongSeReduction w P B pol A)) := by
    rw [hdrop fun ck ct => P.sig.keyGen >>= fun ks =>
      (simBindGame w P B pol ck ct.1.1 ct.1.2 ks ⟨true, none, none⟩ false none
        (fun _ ρ => match ρ.seCandidateWith ck B pred with
          | none => false
          | some xπ => decide (xπ ∉ signedProofLog ck ρ.pk B ρ.signed) &&
              Escapes P.nizk E (spendRel w .full P) ct.1.1 ct.2 xπ.1 xπ.2)).run (A (ck, ct.1.1))]
    simp only [strongCrsSimExtractExperiment, ProbComp.eval_bind]
    rw [PMF.bind_comm]
    refine congrArg _ (funext fun ct => ?_)
    unfold bindPresStrongSeReduction
    rw [eval_run_sample_bind]
    simp only [bind_assoc, pure_bind, ProbComp.eval_bind]
    refine congrArg _ (funext fun ck => congrArg _ (funext fun ks => ?_))
    rw [eval_simBind_eq_strongSeRed_with, Reduction.run_game]
    rfl
  have hY₁ : ProbComp.eval (setup >>= Y₁) =
      ProbComp.eval ((sigGame P.sig).run (bindPresSigReduction w P seSetup E B pol A)) := by
    unfold bindPresSigReduction
    rw [eval_run_sample_bind]
    refine eval_bind_congr_of_support setup fun s _ => ?_
    rw [← Reduction.run_game]
    exact eval_simBind_eq_sigRed_with w P B pol s.1 s.2.1.1.1 s.2.1.1.2 s.2.2 _ _
  have hY₂ : ProbComp.eval (setup >>= Y₂) =
      ProbComp.eval ((P.com.toScheme hM).bindingExperiment
        (bindPresCollReduction w P seSetup E B pol A)) := by
    rw [hdrop fun ck ct => P.sig.keyGen >>= fun ks =>
      (simBindGame w P B pol ck ct.1.1 ct.1.2 ks ⟨true, none, none⟩ false none
        (fun _ ρ => (P.com.toScheme hM).isBindingCollision ck
          ((ρ.collCandidateWith w P E ck ct.1.1 ct.2 B pred).getD (dummyCollision P ck)))).run
        (A (ck, ct.1.1))]
    simp only [Commitment.Scheme.bindingExperiment, HashCommitment.toScheme, bindPresCollReduction,
      bind_assoc, pure_bind]
    refine congrArg ProbComp.eval (bind_congr fun ck => bind_congr fun ct =>
      bind_congr fun ks => OracleGame.run_eq_exec _ _)
  have hY₃ : ProbComp.eval (setup >>= Y₃) =
      ProbComp.eval (P.com.keyGen >>= fun ck => seSetup >>= fun ct => P.sig.keyGen >>= fun ks =>
        (simBindGame w P B pol ck ct.1.1 ct.1.2 ks ⟨true, none, none⟩ false none
          (fun _ ρ => decide (∃ j < ρ.nextId,
            ρ.openAtCertWith w P E ck ct.1.1 ct.2 B pred j = true))).run (A (ck, ct.1.1))) :=
    hdrop fun ck ct => P.sig.keyGen >>= fun ks =>
      (simBindGame w P B pol ck ct.1.1 ct.1.2 ks ⟨true, none, none⟩ false none
        (fun _ ρ => decide (∃ j < ρ.nextId,
          ρ.openAtCertWith w P E ck ct.1.1 ct.2 B pred j = true))).run (A (ck, ct.1.1))
  have hopen := pr_openAny_le_with w hw hsig seSetup E B pol pred hNote
  rw [← hsim_eq, hY₀, hY₁, hY₂, hY₃] at hfour
  unfold bindPresHideReduction bindPresOpenCollReduction
  unfold bindAdv at hopen
  unfold strongCrsSimExtractAdv sigUfAdv bindAdv
  dsimp only [hM] at hfour
  linarith

/-- **VOLE-ACT primitive discharge of `actBindPresAdv` (`mode = .honest`, strong SE).** Changing any
part of `pres` (including `com'` and proof `π`) counts as a win; discharged under explicit strong
simulation-extractability `strongCrsSimExtractAdv`. -/
theorem actBindPresAdv_voleAct_le [DecidableEq V.Pi] {Out : Type} (w : ℕ) (hw : 1 < 2 ^ w)
    (P : VoleActPrims w V) (hsig : P.sig.Correct)
    (seSetup : ProbComp ((V.CRS × V.Trap) × ExtTrap))
    (hse : ProbComp.eval (Prod.fst <$> seSetup) = ProbComp.eval P.nizk.simSetup)
    (E : Extractor V.CRS ExtTrap (SpendStmt V) (SpendWit V) V.Pi)
    (B : SpendReqBinding SCtx Origin D V.Chal) (pol : VerifyPolicy Origin)
    {A : SpendSignAdversary w (voleActTypes V) SCtx Origin D Out} {q : ℕ}
    (hA : ∀ pp pk, (A pp pk).IsQueryBounded q) :
    let hM := comMsg_nontrivial w hw V
    actBindPresAdv (voleAct w .full P).toActScheme B pol .honest A ≤
      (zkAdv P.nizk (spendRel w .full P) (bindPresZkReduction w P B pol A) : ℝ) +
        strongCrsSimExtractAdv P.nizk seSetup E (spendRel w .full P)
          (bindPresStrongSeReduction w P B pol A) +
        sigUfAdv P.sig (bindPresSigReduction w P seSetup E B pol A) +
        bindAdv P.com hM (bindPresCollReduction w P seSetup E B pol A) +
        (q : ℝ) *
          ((hideAdv P.com (bindPresHideReduction w hw P seSetup E B pol q A) : ℝ) +
            bindAdv P.com hM (bindPresOpenCollReduction w hw P seSetup E B pol q A)) :=
  actBindPresAdv_voleAct_le_noteQueries w hw P hsig seSetup hse E B pol
    fun pp pk => isCostBounded_spendNoteCreateCost_of_queryBounded (hA pp pk)

/-- **VOLE-ACT `actBindPresAdv` against single-instance primitive experiments (`mode = .honest`,
strong SE).** Changing any part of `pres` (including `com'` and proof `π`) counts as a win;
reduced to explicit strong simulation-extractability `strongCrsSimExtractAdv` plus single-instance
signature, binding, and hiding terms. -/
theorem actBindPresAdv_voleAct_le_hiding [DecidableEq V.Pi] {Out : Type} (w : ℕ) (hw : 1 < 2 ^ w)
    (P : VoleActPrims w V) (hsig : P.sig.Correct)
    (seSetup : ProbComp ((V.CRS × V.Trap) × ExtTrap))
    (hse : ProbComp.eval (Prod.fst <$> seSetup) = ProbComp.eval P.nizk.simSetup)
    (E : Extractor V.CRS ExtTrap (SpendStmt V) (SpendWit V) V.Pi)
    (B : SpendReqBinding SCtx Origin D V.Chal) (pol : VerifyPolicy Origin)
    {A : SpendSignAdversary w (voleActTypes V) SCtx Origin D Out} {q : ℕ}
    (hA : ∀ pp pk, (A pp pk).IsQueryBounded q) :
    let hM := comMsg_nontrivial w hw V
    let R := hideOneReduction P.com hM (dummyMsg w V) 1
      (bindPresHideReduction w hw P seSetup E B pol q A)
    actBindPresAdv (voleAct w .full P).toActScheme B pol .honest A ≤
      (zkAdv P.nizk (spendRel w .full P) (bindPresZkReduction w P B pol A) : ℝ) +
        strongCrsSimExtractAdv P.nizk seSetup E (spendRel w .full P)
          (bindPresStrongSeReduction w P B pol A) +
        Pr[P.sig.eufCmaExperiment (bindPresSigReduction w P seSetup E B pol A)] +
        Pr[(P.com.toScheme hM).bindingExperiment (bindPresCollReduction w P seSetup E B pol A)] +
        (q : ℝ) *
          ((Adv[(P.com.toScheme hM).hidingExperiment R false,
              (P.com.toScheme hM).hidingExperiment R true] : ℝ) +
            Pr[(P.com.toScheme hM).bindingExperiment
              (bindPresOpenCollReduction w hw P seSetup E B pol q A)]) := by
  dsimp only
  have h := actBindPresAdv_voleAct_le w hw P hsig seSetup hse E B pol hA
  have hhide := hideAdv_eq_mul_hidingExperiment P.com (comMsg_nontrivial w hw V) (dummyMsg w V)
    (bindPresHideReduction w hw P seSetup E B pol q A)
    (fun ck _ => isQueryBounded_bindPresHideReduction w hw P seSetup E B pol q A ck)
  rw [Nat.cast_one, one_mul] at hhide
  dsimp only at h
  unfold sigUfAdv bindAdv at h
  rwa [pr_run_sigGame, hhide] at h

end Main

end BindOracle

end MoleSpec.RequestBinding.MoleOnly
