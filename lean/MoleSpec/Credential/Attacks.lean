module

public import MoleSpec.Credential.Discharge
import CslibFrontier.Tactic.SuppCases

/-!
# Why salted, proof-free VOLE-ACT needs each of its bindings

The salted, proof-free VOLE-ACT scheme (`MoleSpec.Credential.voleAct`; see
`MoleSpec.Credential.VoleAct` for its relationship to `draft-authors-mole-vole-act.md`) enforces
three bindings that `MoleSpec.Credential.Binding` can switch off one at a time: the tag the
Moderator signs binds the flag `is_init`; both the commitment and the tag bind the credential
context; and the amounts of a presentation add up over the integers (while all four `< 2 ^ w` width
bounds stay enforced). For every width `w` with `1 < 2 ^ w`, this module gives an explicit
adversary against each weakened scheme and proves it wins the corresponding game with probability
exactly one, assuming only `P.sig.Correct` and `P.nizk.Complete`.

* Without the `is_init` binding (`noInit`, specific to proof-free VOLE-ACT; the draft's
  proof-bearing `IssueRelation` does not use `is_init`), a tag signed at initial issuance is also
  the tag of an update. The adversary asks for an initial Credential of balance `c = 0` on a
  commitment to credit `1`, and presents it as a replacement Credential carrying refund `0`. One
  credit is spent where none was granted or refunded, breaking `S4`.
* Without the context binding (`noCtx`, which disables **both** the commitment and tag copies of
  `ctx` together, so it does not test whether either copy is independently necessary), the
  adversary obtains a Credential of balance `1` in `ctx₁` and presents it in `ctx₂ ≠ ctx₁` (or in
  both, via `noCtxReplayAttack`), breaking `S4`.
* Without the range binding (`noRange`, which replaces `t + x = t' + s` with equality modulo
  `2 ^ w` while keeping all four `< 2 ^ w` bounds on `t`, `x`, `s`, `t'` to isolate modular
  wraparound), `noRangeAttack` obtains an honest Client's initial `c = 0` Credential (note that
  `voleAct` permits `c = 0` issuance, unlike `draft-authors-mole-vole-act.md`'s `T_init ≥ 1`) and
  presents it for `1` credit with change `2 ^ w - 1`, breaking `S6`; `noRangeConsAttack` breaks
  `S4` in the same way.

## Main definitions

* `MoleSpec.Credential.noInit`, `MoleSpec.Credential.noCtx`, `MoleSpec.Credential.noRange`: the
  three weakened sets of bindings.
* `MoleSpec.Credential.noInitAttack`, `MoleSpec.Credential.noCtxAttack`,
  `MoleSpec.Credential.noCtxReplayAttack`, `MoleSpec.Credential.noRangeAttack`,
  `MoleSpec.Credential.noRangeConsAttack`: the explicit single-Moderator adversaries.
* `MoleSpec.Credential.crossCtxDoubleSpendExperiment`: total-spend check across two contexts.
* `MoleSpec.Credential.liftToMulti`: lifts a single-Moderator adversary to Moderator `0` of
  `n + 1` Moderators without corruptions.

## Main results

* `MoleSpec.Credential.noInit_breaks_conservation`: without the `is_init` binding, `noInitAttack`
  breaks credit conservation with probability one.
* `MoleSpec.Credential.noCtx_breaks_conservation`: without the context binding, `noCtxAttack`
  breaks credit conservation with probability one.
* `MoleSpec.Credential.noCtx_double_spend`: without the context binding, `noCtxReplayAttack`
  spends one 1-credit Credential in two distinct contexts (total spent `2 > 1`) with probability
  one.
* `MoleSpec.Credential.noRange_breaks_revocation`,
  `MoleSpec.Credential.noRange_breaks_conservation`: without the range binding, `noRangeAttack`
  spends a revoked Credential with probability one, and `noRangeConsAttack` breaks credit
  conservation with probability one.
* `MoleSpec.Credential.noInit_breaks_s4`, `MoleSpec.Credential.noCtx_breaks_s4`,
  `MoleSpec.Credential.noRange_breaks_s6`: the three attacks lifted to `n + 1` Moderators with
  zero corruptions.
* `MoleSpec.Credential.selective_failure_links_voleAct`: `selective_failure_links` specialized to
  `voleAct` under `PairRule.individual`.
* `MoleSpec.Credential.isQueryBounded_noInitAttack`,
  `MoleSpec.Credential.isQueryBounded_noCtxAttack`,
  `MoleSpec.Credential.isQueryBounded_noCtxReplayAttack`,
  `MoleSpec.Credential.isQueryBounded_noRangeAttack`,
  `MoleSpec.Credential.isQueryBounded_noRangeConsAttack`,
  `MoleSpec.Credential.isQueryBounded_liftToMulti`: the attacks make at most two, two, three,
  three and two queries, and `liftToMulti` preserves any query bound.
* `MoleSpec.Credential.Witness`: consistency and separation witnesses. `Witness.soundPrimsOf` is
  parameterized by an arbitrary `Signature.Scheme` (checking `sig.verify` and all four `< 2 ^ w`
  bounds, rejecting every `st.s ≥ 2 ^ w` via `sound_verify_rejects_ge`) with zero CRS, KS, and
  binding advantages, so `sound_conservation_le_sigUfAdv` and `sound_revocation_le_sigUfAdv`
  collapse to `sigUfAdv sig` for any signature scheme (hypothesis inhabitation and vanishing of
  those three terms, not a tightness proof). `Witness.soundPrims` instantiates `sig` with the
  message-binding (explicitly **not** EUF-CMA-secure) `echoSig` (`Sg := Option (SoundTag w)`,
  `default = none`), which rejects `dummyForgery` (so the 0-query reductions have `sigUfAdv = 0`)
  and separates `Binding.full` (probability `0` for `noInitAttack`, `noCtxAttack` for all
  `ctx₁ ≠ ctx₂`, and `noRangeAttack`, plus `full_ne_noInit`) from each ablation (probability `1`).
  `Witness.privPrims` uses a 1-bit signature (`Sg := Bool`, exercising invalid-signature rejection
  via `priv_rejects_invalid_sig`) and is perfectly hiding and perfectly zero-knowledge
  (`pCredAdv = 0` under `.joint` and `.retire`, `pCredAdv = 1` under `.individual`).
-/

@[expose] public section

namespace MoleSpec.Credential

open Cslib Cslib.Crypto Cslib.Probability Cslib.Crypto.Protocols

section Ablations

variable {V : VoleActTypes} [Inhabited V.Ctx] [DecidableEq V.Com] [Fintype V.Nf] [Inhabited V.Nf]
  [Fintype V.Salt] [Nonempty V.Salt] [DecidableEq V.Ctx] [DecidableEq V.Nf] [Inhabited V.Opn]

/-! ### The Moderator of VOLE-ACT, one operation at a time -/

omit [Inhabited V.Opn] in
/-- An initial issuance of VOLE-ACT answers with a salt and a signature on the tag of the
request, with `is_init` set and the granted balance, and records the grant. -/
private theorem modOracle_issue_voleAct (w : ℕ) (b : Binding) (P : VoleActPrims w V)
    (pp : V.CK × V.CRS) {st st' : ModState (voleActTypes V)} {ctx : V.Ctx} {c : Balance w}
    {req : V.Com} {r : Option (V.Salt × V.Sg)}
    (h : (r, st') ∈ (ProbComp.eval
      ((modOracle (voleAct w b P).toActScheme pp (.issue ctx c req)).run st)).support) :
    ∃ salt σ, σ ∈ (ProbComp.eval
        (P.sig.sign st.sk.2 (tagMsg b req salt true ctx c))).support ∧
      r = some (salt, σ) ∧ st' = { st with ledger := st.ledger.grant ctx c.val } := by
  simp only [modOracle, voleAct, StateT.run] at h
  supp_cases h with ⟨o, ⟨salt, σ, hσ, rfl⟩, h⟩
  supp_cases h with ⟨rfl, rfl⟩
  exact ⟨salt, σ, hσ, rfl, rfl⟩

omit [Inhabited V.Opn] in
/-- The Moderator of VOLE-ACT accepts a presentation whose amount is below `2 ^ w` and matches the
challenge, whose proof verifies, and whose nullifier is fresh, and records it. -/
private theorem modOracle_spend_voleAct (w : ℕ) (b : Binding) (P : VoleActPrims w V)
    (pp : V.CK × V.CRS) {st st' : ModState (voleActTypes V)} {ctx : V.Ctx} {chal : V.Chal}
    {s : ℕ} {nf : V.Nf} {c' : V.Com} {π : V.Pi} {r : Option (V.Nf × ℕ)} (hs : s < 2 ^ w)
    (hverify : P.nizk.verify pp.2 ⟨pp.1, st.sk.1, ctx, chal, nf, s, c'⟩ π = true)
    (hfresh : (ctx, nf) ∉ st.ledger.seen)
    (h : (r, st') ∈ (ProbComp.eval
      ((modOracle (voleAct w b P).toActScheme pp (.spend ctx chal s (nf, s, c', π))).run
        st)).support) :
    st' = { st with ledger := st.ledger.accept ctx nf s (nf, s, c', π) } := by
  simp only [modOracle, voleAct, StateT.run, hs, hverify, and_self, ite_true, hfresh,
    not_false_eq_true] at h
  supp_cases h with ⟨-, rfl⟩
  rfl

omit [Inhabited V.Opn] in
/-- The Moderator of VOLE-ACT leaves its state unchanged when a presentation's proof fails. -/
private theorem modOracle_spend_reject_voleAct (w : ℕ) (b : Binding) (P : VoleActPrims w V)
    (pp : V.CK × V.CRS) {st st' : ModState (voleActTypes V)} {ctx : V.Ctx} {chal : V.Chal}
    {s : ℕ} {nf : V.Nf} {c' : V.Com} {π : V.Pi} {r : Option (V.Nf × ℕ)}
    (h : (r, st') ∈ (ProbComp.eval
      ((modOracle (voleAct w b P).toActScheme pp (.spend ctx chal s (nf, s, c', π))).run
        st)).support)
    (hrej : P.nizk.verify pp.2 ⟨pp.1, st.sk.1, ctx, chal, nf, s, c'⟩ π = false) :
    st' = st := by
  simp only [modOracle, voleAct, StateT.run, hrej, Bool.false_eq_true, and_false, ite_false] at h
  supp_cases h with ⟨-, rfl⟩
  rfl

/-! ### Without the `is_init` binding -/

/-- Proof-free VOLE-ACT without the `is_init` binding: the tag does not say whether it was signed
at an initial issuance or at an update. -/
def noInit : Binding := ⟨false, true, true⟩

/-- **The attack on proof-free VOLE-ACT without the `is_init` binding.** For `1 < 2 ^ w`, the
adversary commits to credit `1` instead of `0` and asks for an initial Credential of balance
`c = 0`. It then presents the result for `1` credit as a non-initial Credential carrying refund
`0`, and names `ctx`. -/
def noInitAttack (w : ℕ) (P : VoleActPrims w V) (hw : 1 < 2 ^ w) (ctx : V.Ctx) (chal : V.Chal) :
    ConsAdversary w (voleActTypes V) := fun pp pk => do
  let req := P.com.com pp.1 (comMsg noInit default ctx ⟨1, hw⟩) default
  let resp ← ProbOracleComp.query
    (ModQuery.issue (w := w) (T := voleActTypes V) ctx ⟨0, Nat.two_pow_pos w⟩ req)
  match resp with
  | none => pure ctx
  | some (salt, σ) => do
    let stmt : SpendStmt V :=
      ⟨pp.1, pk, ctx, chal, default, 1,
        P.com.com pp.1 (comMsg noInit default ctx ⟨0, Nat.two_pow_pos w⟩) default⟩
    let π ← ProbOracleComp.sample
      (P.nizk.prove pp.2 stmt ⟨1, default, salt, false, 0, σ, default, 0, default⟩)
    let _ ← ProbOracleComp.query
      (ModQuery.spend (w := w) (T := voleActTypes V) ctx chal 1 (default, 1, stmt.com', π))
    pure ctx

omit [DecidableEq V.Com] [Fintype V.Nf] [Fintype V.Salt] [Nonempty V.Salt] [DecidableEq V.Ctx]
  [DecidableEq V.Nf] in
/-- `noInitAttack` makes at most two queries. -/
theorem isQueryBounded_noInitAttack (w : ℕ) (P : VoleActPrims w V) (hw : 1 < 2 ^ w) (ctx : V.Ctx)
    (chal : V.Chal) (pp : V.CK × V.CRS) (pk : V.SPK) :
    (noInitAttack w P hw ctx chal pp pk).IsQueryBounded 2 := by
  unfold noInitAttack
  refine ProbOracleComp.isCostBounded_query_bind (n := 1) fun r => ?_
  rcases r with _ | ⟨_, _⟩
  · exact .pure ctx 1
  refine ProbOracleComp.isCostBounded_sample_bind fun _ => ?_
  refine ProbOracleComp.isCostBounded_query_bind (n := 0) fun _ => ?_
  exact .pure ctx 0

omit [DecidableEq V.Com] [Fintype V.Nf] [Fintype V.Salt] [Nonempty V.Salt] [DecidableEq V.Ctx]
  [DecidableEq V.Nf] in
private theorem spendRel_noInit (w : ℕ) (P : VoleActPrims w V) (hw : 1 < 2 ^ w) {ck : V.CK}
    {pk : V.SPK} {ctx : V.Ctx} (chal : V.Chal) {salt : V.Salt} {σ : V.Sg}
    (hσ : P.sig.verify pk
      (tagMsg noInit (P.com.com ck (comMsg noInit default ctx ⟨1, hw⟩) default)
        salt true ctx ⟨0, Nat.two_pow_pos w⟩) σ = true) :
    spendRel w noInit P ⟨1, default, salt, false, 0, σ, default, 0, default⟩
      ⟨ck, pk, ctx, chal, default, 1,
        P.com.com ck (comMsg noInit default ctx ⟨0, Nat.two_pow_pos w⟩) default⟩ :=
  ⟨hw, Nat.two_pow_pos w, Nat.two_pow_pos w, hw, hσ, rfl, fun h => Bool.noConfusion h, rfl⟩

private theorem noInitAttack_outcome {w : ℕ} {P : VoleActPrims w V} (hsig : P.sig.Correct)
    (hzk : P.nizk.Complete (spendRel w noInit P)) (hw : 1 < 2 ^ w) (ctx : V.Ctx) (chal : V.Chal)
    (ck : V.CK) {crs : V.CRS} (hcrs : crs ∈ (ProbComp.eval P.nizk.setup).support)
    {keys : V.SPK × V.SSK} (hkeys : keys ∈ (ProbComp.eval P.sig.keyGen).support) :
    ∀ z ∈ (ProbComp.eval (((noInitAttack w P hw ctx chal (ck, crs) keys.1).runState
        (modOracle (voleAct w noInit P).toActScheme (ck, crs))).run
          ⟨(keys.1, keys.2), Ledger.empty⟩)).support, ¬z.2.ledger.Conserved z.1 := by
  unfold noInitAttack
  refine forall_mem_support_runState_bind fun r s h => ?_
  rw [ProbOracleComp.runState_query] at h
  obtain ⟨salt, σ, hσ, rfl, rfl⟩ := modOracle_issue_voleAct w noInit P (ck, crs) h
  have hverify := hsig keys hkeys _ σ hσ
  dsimp only
  refine forall_mem_support_runState_bind fun π s h => ?_
  obtain ⟨hπ, rfl⟩ := mem_support_runState_sample h
  have haccept := hzk crs hcrs _ _ (spendRel_noInit w P hw chal hverify) π hπ
  refine forall_mem_support_runState_bind fun r s h => ?_
  rw [ProbOracleComp.runState_query] at h
  have hs := modOracle_spend_voleAct w noInit P (ck, crs) hw haccept List.not_mem_nil h
  subst hs
  intro z hz
  rw [mem_support_runState_pure hz]
  simp only [Ledger.Conserved, Ledger.accept, Ledger.grant, Ledger.empty, add_zero,
    Function.update_eq_self, zero_add, Function.update_self, nonpos_iff_eq_zero, one_ne_zero,
    not_false_eq_true]

/-- **Proof-free VOLE-ACT needs the `is_init` binding.** (The proof-bearing `IssueRelation` in
`draft-authors-mole-vole-act.md` does not use `is_init`; see `MoleSpec.Credential.VoleAct`.) For
`1 < 2 ^ w`, if the tag does not bind `is_init`, `noInitAttack` (using a `c = 0` issuance) breaks
credit conservation with probability one. -/
theorem noInit_breaks_conservation {w : ℕ} {P : VoleActPrims w V} (hsig : P.sig.Correct)
    (hzk : P.nizk.Complete (spendRel w noInit P)) (hw : 1 < 2 ^ w) (ctx : V.Ctx) (chal : V.Chal) :
    actConservationAdv (voleAct w noInit P).toActScheme (noInitAttack w P hw ctx chal) = 1 := by
  refine pr_eq_one_of_forall_mem_support fun o ho => ?_
  unfold consExperiment OracleGame.run at ho
  supp_cases ho with ⟨pp, hpp, ps, hps, z, hz, rfl⟩
  simp only [voleAct] at hpp
  supp_cases hpp with ⟨ck, -, crs, hcrs, rfl⟩
  simp only [consGame, voleAct] at hps
  supp_cases hps with ⟨_, ⟨keys, hkeys, rfl⟩, rfl⟩
  have hout := noInitAttack_outcome hsig hzk hw ctx chal ck hcrs hkeys z hz
  simpa only [consGame, Bool.not_eq_true', decide_eq_false_iff_not] using hout

/-! ### Without the context binding -/

/-- VOLE-ACT without the context binding: disables **both** the commitment and tag copies of
`ctx_cred` together (it does not ablate either copy independently; note
`draft-authors-mole-vole-act.md` binds the context only in `Com`). -/
def noCtx : Binding := ⟨true, false, true⟩

/-- **The attack on VOLE-ACT without the context binding.** The adversary asks for a Credential
of balance one in the context `ctx₁`, as an honest Client would. It then presents it for one
credit in the context `ctx₂`, and names `ctx₂`. -/
def noCtxAttack (w : ℕ) (P : VoleActPrims w V) (hw : 1 < 2 ^ w) (ctx₁ ctx₂ : V.Ctx)
    (chal : V.Chal) : ConsAdversary w (voleActTypes V) := fun pp pk => do
  let req := P.com.com pp.1 (comMsg noCtx default ctx₁ ⟨0, Nat.two_pow_pos w⟩) default
  let resp ← ProbOracleComp.query
    (ModQuery.issue (w := w) (T := voleActTypes V) ctx₁ ⟨1, hw⟩ req)
  match resp with
  | none => pure ctx₂
  | some (salt, σ) => do
    let stmt : SpendStmt V :=
      ⟨pp.1, pk, ctx₂, chal, default, 1,
        P.com.com pp.1 (comMsg noCtx default ctx₂ ⟨0, Nat.two_pow_pos w⟩) default⟩
    let π ← ProbOracleComp.sample
      (P.nizk.prove pp.2 stmt ⟨0, default, salt, true, 1, σ, default, 0, default⟩)
    let _ ← ProbOracleComp.query
      (ModQuery.spend (w := w) (T := voleActTypes V) ctx₂ chal 1 (default, 1, stmt.com', π))
    pure ctx₂

omit [DecidableEq V.Com] [Fintype V.Nf] [Fintype V.Salt] [Nonempty V.Salt] [DecidableEq V.Ctx]
  [DecidableEq V.Nf] in
/-- `noCtxAttack` makes at most two queries. -/
theorem isQueryBounded_noCtxAttack (w : ℕ) (P : VoleActPrims w V) (hw : 1 < 2 ^ w)
    (ctx₁ ctx₂ : V.Ctx) (chal : V.Chal) (pp : V.CK × V.CRS) (pk : V.SPK) :
    (noCtxAttack w P hw ctx₁ ctx₂ chal pp pk).IsQueryBounded 2 := by
  unfold noCtxAttack
  refine ProbOracleComp.isCostBounded_query_bind (n := 1) fun r => ?_
  rcases r with _ | ⟨_, _⟩
  · exact .pure ctx₂ 1
  refine ProbOracleComp.isCostBounded_sample_bind fun _ => ?_
  refine ProbOracleComp.isCostBounded_query_bind (n := 0) fun _ => ?_
  exact .pure ctx₂ 0

omit [DecidableEq V.Com] [Fintype V.Nf] [Fintype V.Salt] [Nonempty V.Salt] [DecidableEq V.Ctx]
  [DecidableEq V.Nf] in
private theorem spendRel_noCtx (w : ℕ) (P : VoleActPrims w V) (hw : 1 < 2 ^ w) {ck : V.CK}
    {pk : V.SPK} {ctx₁ : V.Ctx} (ctx₂ : V.Ctx) (chal : V.Chal) {salt : V.Salt} {σ : V.Sg}
    (hσ : P.sig.verify pk
      (tagMsg noCtx (P.com.com ck (comMsg noCtx default ctx₁ ⟨0, Nat.two_pow_pos w⟩) default)
        salt true ctx₁ ⟨1, hw⟩) σ = true) :
    spendRel w noCtx P ⟨0, default, salt, true, 1, σ, default, 0, default⟩
      ⟨ck, pk, ctx₂, chal, default, 1,
        P.com.com ck (comMsg noCtx default ctx₂ ⟨0, Nat.two_pow_pos w⟩) default⟩ :=
  ⟨Nat.two_pow_pos w, hw, Nat.two_pow_pos w, hw, hσ, rfl, fun _ => rfl, rfl⟩

private theorem noCtxAttack_outcome {w : ℕ} {P : VoleActPrims w V} (hsig : P.sig.Correct)
    (hzk : P.nizk.Complete (spendRel w noCtx P)) (hw : 1 < 2 ^ w) {ctx₁ ctx₂ : V.Ctx}
    (hne : ctx₁ ≠ ctx₂) (chal : V.Chal) (ck : V.CK) {crs : V.CRS}
    (hcrs : crs ∈ (ProbComp.eval P.nizk.setup).support) {keys : V.SPK × V.SSK}
    (hkeys : keys ∈ (ProbComp.eval P.sig.keyGen).support) :
    ∀ z ∈ (ProbComp.eval (((noCtxAttack w P hw ctx₁ ctx₂ chal (ck, crs) keys.1).runState
        (modOracle (voleAct w noCtx P).toActScheme (ck, crs))).run
          ⟨(keys.1, keys.2), Ledger.empty⟩)).support, ¬z.2.ledger.Conserved z.1 := by
  unfold noCtxAttack
  refine forall_mem_support_runState_bind fun r s h => ?_
  rw [ProbOracleComp.runState_query] at h
  obtain ⟨salt, σ, hσ, rfl, rfl⟩ := modOracle_issue_voleAct w noCtx P (ck, crs) h
  have hverify := hsig keys hkeys _ σ hσ
  dsimp only
  refine forall_mem_support_runState_bind fun π s h => ?_
  obtain ⟨hπ, rfl⟩ := mem_support_runState_sample h
  have haccept := hzk crs hcrs _ _ (spendRel_noCtx w P hw ctx₂ chal hverify) π hπ
  refine forall_mem_support_runState_bind fun r s h => ?_
  rw [ProbOracleComp.runState_query] at h
  have hs := modOracle_spend_voleAct w noCtx P (ck, crs) hw haccept List.not_mem_nil h
  subst hs
  intro z hz
  rw [mem_support_runState_pure hz]
  simp only [Ledger.Conserved, Ledger.accept, Ledger.grant, Ledger.empty, zero_add,
    Function.update_self, Function.update_of_ne hne.symm, add_zero, nonpos_iff_eq_zero,
    one_ne_zero, not_false_eq_true]

/-- **VOLE-ACT needs the context binding.** When both the commitment and tag copies of `ctx_cred`
are disabled (`noCtx`), `noCtxAttack` breaks credit conservation with probability one for
`1 < 2 ^ w` and `ctx₁ ≠ ctx₂`. -/
theorem noCtx_breaks_conservation {w : ℕ} {P : VoleActPrims w V} (hsig : P.sig.Correct)
    (hzk : P.nizk.Complete (spendRel w noCtx P)) (hw : 1 < 2 ^ w) {ctx₁ ctx₂ : V.Ctx}
    (hne : ctx₁ ≠ ctx₂) (chal : V.Chal) :
    actConservationAdv (voleAct w noCtx P).toActScheme (noCtxAttack w P hw ctx₁ ctx₂ chal) =
      1 := by
  refine pr_eq_one_of_forall_mem_support fun o ho => ?_
  unfold consExperiment OracleGame.run at ho
  supp_cases ho with ⟨pp, hpp, ps, hps, z, hz, rfl⟩
  simp only [voleAct] at hpp
  supp_cases hpp with ⟨ck, -, crs, hcrs, rfl⟩
  simp only [consGame, voleAct] at hps
  supp_cases hps with ⟨_, ⟨keys, hkeys, rfl⟩, rfl⟩
  have hout := noCtxAttack_outcome hsig hzk hw hne chal ck hcrs hkeys z hz
  simpa only [consGame, Bool.not_eq_true', decide_eq_false_iff_not] using hout

/-! ### Without the range binding -/

omit [Inhabited V.Opn] in
private theorem honestOracle_issue_voleAct (w : ℕ) (b : Binding) {P : VoleActPrims w V}
    (hsig : P.sig.Correct) (pp : V.CK × V.CRS) {st st' : HonestState (voleActTypes V)}
    {ctx : V.Ctx} {c : Balance w} {r : Option (V.Com × V.Salt × V.Sg)}
    (hkeys : (st.pk, st.sk.2) ∈ (ProbComp.eval P.sig.keyGen).support)
    (h : (r, st') ∈ (ProbComp.eval
      ((honestOracle (voleAct w b P).toActScheme pp (.issue ctx c)).run st)).support) :
    ∃ nf o salt σ,
      P.sig.verify st.pk
        (tagMsg b (P.com.com pp.1 (comMsg b nf ctx ⟨0, Nat.two_pow_pos w⟩) o)
          salt true ctx c) σ = true ∧
      st' = { st with
        clients := st.clients ++
          [some (ctx, ⟨nf, 0, o, P.com.com pp.1 (comMsg b nf ctx ⟨0, Nat.two_pow_pos w⟩) o,
            salt, true, c.val, σ⟩)]
        notes := ⟨ctx, nf, c.val⟩ :: st.notes } := by
  simp only [honestOracle, HonestState.addNote, voleAct, StateT.run] at h
  supp_cases h with ⟨_, ⟨nf, o, -, rfl⟩, _, ⟨salt, σ, hσ, rfl⟩, h⟩
  have hverify := hsig (st.pk, st.sk.2) hkeys _ σ hσ
  simp only [hverify, ite_true, Nat.zero_add, Fin.is_lt, dite_true] at h
  supp_cases h with ⟨rfl, rfl⟩
  exact ⟨nf, o, salt, σ, hverify, rfl⟩

omit [Inhabited V.Ctx] [DecidableEq V.Com] [Fintype V.Nf] [Inhabited V.Nf] [Fintype V.Salt]
  [Nonempty V.Salt] [Inhabited V.Opn] in
private theorem honestOracle_reveal {w : ℕ} (S : ActScheme w (voleActTypes V))
    (pp : V.CK × V.CRS) {st st' : HonestState (voleActTypes V)} {i : ℕ} {ctx : V.Ctx}
    {cred : VCred V} {r : Option (VCred V)} (hi : st.clients[i]? = some (some (ctx, cred)))
    (h : (r, st') ∈ (ProbComp.eval ((honestOracle S pp (.reveal i)).run st)).support) :
    r = some cred ∧ st' = st := by
  simp only [honestOracle, StateT.run, hi] at h
  supp_cases h with ⟨rfl, rfl⟩
  exact ⟨rfl, rfl⟩

omit [Inhabited V.Opn] in
private theorem honestOracle_submit_voleAct (w : ℕ) (b : Binding) (P : VoleActPrims w V)
    (pp : V.CK × V.CRS) {st st' : HonestState (voleActTypes V)} {ctx : V.Ctx} {chal : V.Chal}
    {s : ℕ} {nf : V.Nf} {c' : V.Com} {π : V.Pi} {r : Bool} (hs : s < 2 ^ w)
    (hverify : P.nizk.verify pp.2 ⟨pp.1, st.sk.1, ctx, chal, nf, s, c'⟩ π = true)
    (hfresh : (ctx, nf) ∉ st.seen)
    (h : (r, st') ∈ (ProbComp.eval
      ((honestOracle (voleAct w b P).toActScheme pp (.submit ctx chal s (nf, s, c', π))).run
        st)).support) :
    st' = { st with seen := (ctx, nf) :: st.seen, accepted := (ctx, nf, s) :: st.accepted } := by
  simp only [honestOracle, voleAct, StateT.run, hs, hverify, and_self, ite_true, hfresh,
    not_false_eq_true] at h
  supp_cases h with ⟨-, rfl⟩
  rfl

omit [Inhabited V.Opn] in
private theorem honestOracle_submit_reject_voleAct (w : ℕ) (b : Binding) (P : VoleActPrims w V)
    (pp : V.CK × V.CRS) {st st' : HonestState (voleActTypes V)} {ctx : V.Ctx} {chal : V.Chal}
    {s : ℕ} {nf : V.Nf} {c' : V.Com} {π : V.Pi} {r : Bool}
    (h : (r, st') ∈ (ProbComp.eval
      ((honestOracle (voleAct w b P).toActScheme pp (.submit ctx chal s (nf, s, c', π))).run
        st)).support)
    (hrej : P.nizk.verify pp.2 ⟨pp.1, st.sk.1, ctx, chal, nf, s, c'⟩ π = false) :
    st' = st := by
  simp only [honestOracle, voleAct, StateT.run, hrej, Bool.false_eq_true, and_false, ite_false] at h
  supp_cases h with ⟨-, rfl⟩
  rfl

/-- VOLE-ACT without the integer-addition range binding: amounts are compared only modulo `2 ^ w`,
while all four `< 2 ^ w` width bounds on `t`, `x`, `s`, and `t'` remain enforced (isolating modular
wraparound). -/
def noRange : Binding := ⟨true, true, false⟩

/-- **The attack on VOLE-ACT without the range binding.** For `1 < 2 ^ w`, an honest Client
receives an initial Credential of balance `c = 0` (note: initial zero-balance issuance rather than
a revoked replacement), and the adversary reveals it and submits a presentation for `1` credit
with change `2 ^ w - 1`, wrapping around modulo `2 ^ w`. -/
def noRangeAttack (w : ℕ) (P : VoleActPrims w V) (hw : 1 < 2 ^ w) (ctx : V.Ctx) (chal : V.Chal) :
    HonestAdversary w (voleActTypes V) := fun pp pk => do
  let _ ← ProbOracleComp.query
    (HonestQuery.issue (w := w) (T := voleActTypes V) ctx ⟨0, Nat.two_pow_pos w⟩)
  let some cred ← ProbOracleComp.query (HonestQuery.reveal (w := w) (T := voleActTypes V) 0)
    | pure ()
  let stmt : SpendStmt V :=
    ⟨pp.1, pk, ctx, chal, cred.nf, 1,
      P.com.com pp.1
        (comMsg noRange default ctx
          ⟨2 ^ w - 1, Nat.sub_lt (Nat.zero_lt_one.trans hw) Nat.one_pos⟩) default⟩
  let π ← ProbOracleComp.sample
    (P.nizk.prove pp.2 stmt
      ⟨cred.t, cred.opn, cred.salt, cred.isInit, cred.x, cred.sig, default, 2 ^ w - 1, default⟩)
  let _ ← ProbOracleComp.query
    (HonestQuery.submit (w := w) (T := voleActTypes V) ctx chal 1 (cred.nf, 1, stmt.com', π))
  pure ()

omit [DecidableEq V.Com] [Fintype V.Nf] [Fintype V.Salt] [Nonempty V.Salt] [DecidableEq V.Ctx]
  [DecidableEq V.Nf] in
/-- `noRangeAttack` makes at most three queries. -/
theorem isQueryBounded_noRangeAttack (w : ℕ) (P : VoleActPrims w V) (hw : 1 < 2 ^ w) (ctx : V.Ctx)
    (chal : V.Chal) (pp : V.CK × V.CRS) (pk : V.SPK) :
    (noRangeAttack w P hw ctx chal pp pk).IsQueryBounded 3 := by
  unfold noRangeAttack
  refine ProbOracleComp.isCostBounded_query_bind (n := 2) fun _ => ?_
  refine ProbOracleComp.isCostBounded_query_bind (n := 1) fun r => ?_
  rcases r with _ | _
  · exact .pure () 1
  refine ProbOracleComp.isCostBounded_sample_bind fun _ => ?_
  refine ProbOracleComp.isCostBounded_query_bind (n := 0) fun _ => ?_
  exact .pure () 0

omit [DecidableEq V.Com] [Fintype V.Nf] [Fintype V.Salt] [Nonempty V.Salt] [DecidableEq V.Ctx]
  [DecidableEq V.Nf] in
private theorem spendRel_noRange (w : ℕ) (P : VoleActPrims w V) (hw : 1 < 2 ^ w) {ck : V.CK}
    {pk : V.SPK} {ctx : V.Ctx} (chal : V.Chal) {nf : V.Nf} {o : V.Opn} {salt : V.Salt} {σ : V.Sg}
    (hσ : P.sig.verify pk
      (tagMsg noRange (P.com.com ck (comMsg noRange nf ctx ⟨0, Nat.two_pow_pos w⟩) o)
        salt true ctx ⟨0, Nat.two_pow_pos w⟩) σ = true) :
    spendRel w noRange P ⟨0, o, salt, true, 0, σ, default, 2 ^ w - 1, default⟩
      ⟨ck, pk, ctx, chal, nf, 1,
        P.com.com ck
          (comMsg noRange default ctx
            ⟨2 ^ w - 1, Nat.sub_lt (Nat.zero_lt_one.trans hw) Nat.one_pos⟩) default⟩ := by
  refine ⟨Nat.two_pow_pos w, Nat.two_pow_pos w,
    Nat.sub_lt (Nat.zero_lt_one.trans hw) Nat.one_pos, hw, hσ, rfl, fun _ => rfl, ?_⟩
  change (0 + 0) % 2 ^ w = (2 ^ w - 1 + 1) % 2 ^ w
  rw [Nat.sub_add_cancel Nat.one_le_two_pow, Nat.mod_self, Nat.zero_mod]

private theorem noRangeAttack_outcome {w : ℕ} {P : VoleActPrims w V} (hsig : P.sig.Correct)
    (hzk : P.nizk.Complete (spendRel w noRange P)) (hw : 1 < 2 ^ w) (ctx : V.Ctx) (chal : V.Chal)
    (ck : V.CK) {crs : V.CRS} (hcrs : crs ∈ (ProbComp.eval P.nizk.setup).support)
    {keys : V.SPK × V.SSK} (hkeys : keys ∈ (ProbComp.eval P.sig.keyGen).support) :
    ∀ z ∈ (ProbComp.eval (((noRangeAttack w P hw ctx chal (ck, crs) keys.1).runState
        (honestOracle (voleAct w noRange P).toActScheme (ck, crs))).run
          ⟨keys.1, (keys.1, keys.2), [], [], [], []⟩)).support,
      ∃ a ∈ z.2.accepted, SpendsRevoked z.2.notes a.1 a.2.1 a.2.2 := by
  unfold noRangeAttack
  refine forall_mem_support_runState_bind fun r s h => ?_
  rw [ProbOracleComp.runState_query] at h
  obtain ⟨nf, o, salt, σ, hσ, rfl⟩ := honestOracle_issue_voleAct w noRange hsig (ck, crs) hkeys h
  refine forall_mem_support_runState_bind fun r s h => ?_
  rw [ProbOracleComp.runState_query] at h
  obtain ⟨rfl, rfl⟩ := honestOracle_reveal _ (ck, crs) rfl h
  dsimp only
  refine forall_mem_support_runState_bind fun π s h => ?_
  obtain ⟨hπ, rfl⟩ := mem_support_runState_sample h
  have haccept := hzk crs hcrs _ _ (spendRel_noRange w P hw chal hσ) π hπ
  refine forall_mem_support_runState_bind fun r s h => ?_
  rw [ProbOracleComp.runState_query] at h
  have hs := honestOracle_submit_voleAct w noRange P (ck, crs) hw haccept List.not_mem_nil h
  subst hs
  intro z hz
  rw [mem_support_runState_pure hz]
  simp only [List.mem_cons, List.not_mem_nil, or_false, SpendsRevoked, exists_eq_left, forall_eq,
    implies_true, and_true, le_refl, and_self]

/-- **VOLE-ACT needs exact integer addition (not modulo `2 ^ w`).** For `1 < 2 ^ w`, under
`noRange` (which retains all four `< 2 ^ w` width bounds and relaxes only `t + x = t' + s` to
equality modulo `2 ^ w`), `noRangeAttack` (using an initial `c = 0` issuance) breaks `S6` with
probability one. -/
theorem noRange_breaks_revocation {w : ℕ} {P : VoleActPrims w V} (hsig : P.sig.Correct)
    (hzk : P.nizk.Complete (spendRel w noRange P)) (hw : 1 < 2 ^ w) (ctx : V.Ctx) (chal : V.Chal) :
    actHonestZeroForgeAdv (voleAct w noRange P).toActScheme (noRangeAttack w P hw ctx chal) =
      1 := by
  refine pr_eq_one_of_forall_mem_support fun o ho => ?_
  unfold honestExperiment OracleGame.run at ho
  supp_cases ho with ⟨pp, hpp, ps, hps, z, hz, rfl⟩
  simp only [voleAct] at hpp
  supp_cases hpp with ⟨ck, -, crs, hcrs, rfl⟩
  simp only [honestGame, voleAct] at hps
  supp_cases hps with ⟨_, ⟨keys, hkeys, rfl⟩, rfl⟩
  have hout := noRangeAttack_outcome hsig hzk hw ctx chal ck hcrs hkeys z hz
  simpa only [honestGame, ite_true, decide_eq_true_eq] using hout

/-! ### Cross-context replay and range-check conservation break -/

/-- **Cross-context double-spend without the context binding.** The adversary obtains one
Credential of balance one in `ctx₁` and presents that same Credential for one credit in `ctx₁` and
again for one credit in `ctx₂`, spending two credits in total from a single granted credit. -/
def noCtxReplayAttack (w : ℕ) (P : VoleActPrims w V) (hw : 1 < 2 ^ w) (ctx₁ ctx₂ : V.Ctx)
    (chal : V.Chal) : ConsAdversary w (voleActTypes V) := fun pp pk => do
  let req := P.com.com pp.1 (comMsg noCtx default ctx₁ ⟨0, Nat.two_pow_pos w⟩) default
  let resp ← ProbOracleComp.query
    (ModQuery.issue (w := w) (T := voleActTypes V) ctx₁ ⟨1, hw⟩ req)
  match resp with
  | none => pure ctx₂
  | some (salt, σ) => do
    let c' := P.com.com pp.1 (comMsg noCtx default ctx₁ ⟨0, Nat.two_pow_pos w⟩) default
    let π₁ ← ProbOracleComp.sample
      (P.nizk.prove pp.2 ⟨pp.1, pk, ctx₁, chal, default, 1, c'⟩
        ⟨0, default, salt, true, 1, σ, default, 0, default⟩)
    let _ ← ProbOracleComp.query
      (ModQuery.spend (w := w) (T := voleActTypes V) ctx₁ chal 1 (default, 1, c', π₁))
    let π₂ ← ProbOracleComp.sample
      (P.nizk.prove pp.2 ⟨pp.1, pk, ctx₂, chal, default, 1, c'⟩
        ⟨0, default, salt, true, 1, σ, default, 0, default⟩)
    let _ ← ProbOracleComp.query
      (ModQuery.spend (w := w) (T := voleActTypes V) ctx₂ chal 1 (default, 1, c', π₂))
    pure ctx₂

omit [DecidableEq V.Com] [Fintype V.Nf] [Fintype V.Salt] [Nonempty V.Salt] [DecidableEq V.Ctx]
  [DecidableEq V.Nf] in
/-- `noCtxReplayAttack` makes at most three queries. -/
theorem isQueryBounded_noCtxReplayAttack (w : ℕ) (P : VoleActPrims w V) (hw : 1 < 2 ^ w)
    (ctx₁ ctx₂ : V.Ctx) (chal : V.Chal) (pp : V.CK × V.CRS) (pk : V.SPK) :
    (noCtxReplayAttack w P hw ctx₁ ctx₂ chal pp pk).IsQueryBounded 3 := by
  unfold noCtxReplayAttack
  refine ProbOracleComp.isCostBounded_query_bind (n := 2) fun r => ?_
  rcases r with _ | ⟨_, _⟩
  · exact .pure ctx₂ 2
  refine ProbOracleComp.isCostBounded_sample_bind fun _ => ?_
  refine ProbOracleComp.isCostBounded_query_bind (n := 1) fun _ => ?_
  refine ProbOracleComp.isCostBounded_sample_bind fun _ => ?_
  refine ProbOracleComp.isCostBounded_query_bind (n := 0) fun _ => ?_
  exact .pure ctx₂ 0

/-- The experiment checking whether an adversary spends strictly more credits across `ctx₁` and
`ctx₂` combined than were granted and refunded across both contexts combined. -/
def crossCtxDoubleSpendExperiment {w : ℕ} {T : ActTypes} [DecidableEq T.Ctx] [DecidableEq T.Nf]
    (S : ActScheme w T) (ctx₁ ctx₂ : T.Ctx) (A : ConsAdversary w T) : Experiment :=
  S.setup >>= fun pp =>
    ((consGame S pp).withFinish fun _ st =>
      decide (st.ledger.granted ctx₁ + st.ledger.granted ctx₂ +
        st.ledger.refunded ctx₁ + st.ledger.refunded ctx₂ <
        st.ledger.spent ctx₁ + st.ledger.spent ctx₂)).run (A pp)

/-- **Cross-context replay breaks total conservation.** Under `noCtx` (both `ctx_cred` copies
disabled), one 1-credit Credential issued in `ctx₁` is accepted in both `ctx₁` and `ctx₂` (for
`ctx₁ ≠ ctx₂`), spending two credits where only one was granted across both contexts, with
probability one. -/
theorem noCtx_double_spend {w : ℕ} {P : VoleActPrims w V} (hsig : P.sig.Correct)
    (hzk : P.nizk.Complete (spendRel w noCtx P)) (hw : 1 < 2 ^ w) {ctx₁ ctx₂ : V.Ctx}
    (hne : ctx₁ ≠ ctx₂) (chal : V.Chal) :
    Pr[crossCtxDoubleSpendExperiment (voleAct w noCtx P).toActScheme ctx₁ ctx₂
      (noCtxReplayAttack w P hw ctx₁ ctx₂ chal)] = 1 := by
  refine pr_eq_one_of_forall_mem_support fun o ho => ?_
  unfold crossCtxDoubleSpendExperiment OracleGame.run OracleGame.withFinish at ho
  supp_cases ho with ⟨pp, hpp, ps, hps, z, hz, rfl⟩
  simp only [voleAct] at hpp
  supp_cases hpp with ⟨ck, -, crs, hcrs, rfl⟩
  simp only [consGame, voleAct] at hps
  supp_cases hps with ⟨_, ⟨keys, hkeys, rfl⟩, rfl⟩
  suffices h : ∀ z ∈ (ProbComp.eval (((noCtxReplayAttack w P hw ctx₁ ctx₂ chal (ck, crs)
      keys.1).runState (modOracle (voleAct w noCtx P).toActScheme (ck, crs))).run
        ⟨(keys.1, keys.2), Ledger.empty⟩)).support,
      z.2.ledger.granted ctx₁ + z.2.ledger.granted ctx₂ +
        z.2.ledger.refunded ctx₁ + z.2.ledger.refunded ctx₂ <
        z.2.ledger.spent ctx₁ + z.2.ledger.spent ctx₂ by
    exact decide_eq_true (h z hz)
  unfold noCtxReplayAttack
  refine forall_mem_support_runState_bind fun r s h => ?_
  rw [ProbOracleComp.runState_query] at h
  obtain ⟨salt, σ, hσ, rfl, rfl⟩ := modOracle_issue_voleAct w noCtx P (ck, crs) h
  have hverify := hsig keys hkeys _ σ hσ
  dsimp only
  refine forall_mem_support_runState_bind fun π₁ s h => ?_
  obtain ⟨hπ₁, rfl⟩ := mem_support_runState_sample h
  have hacc₁ := hzk crs hcrs _ _ (spendRel_noCtx w P hw ctx₁ chal hverify) π₁ hπ₁
  refine forall_mem_support_runState_bind fun r s h => ?_
  rw [ProbOracleComp.runState_query] at h
  have hs₁ := modOracle_spend_voleAct w noCtx P (ck, crs) hw hacc₁ List.not_mem_nil h
  subst hs₁
  refine forall_mem_support_runState_bind fun π₂ s h => ?_
  obtain ⟨hπ₂, rfl⟩ := mem_support_runState_sample h
  have hacc₂ := hzk crs hcrs _ _ (spendRel_noCtx w P hw ctx₂ chal hverify) π₂ hπ₂
  have hfresh₂ : (ctx₂, (default : V.Nf)) ∉
      ((Ledger.empty : Ledger (voleActTypes V)).grant ctx₁ 1 |>.accept ctx₁ default 1
        (default, 1,
          P.com.com ck (comMsg noCtx default ctx₁ ⟨0, Nat.two_pow_pos w⟩) default, π₁)).seen := by
    simp [Ledger.accept, Ledger.grant, Ledger.empty, hne.symm]
  refine forall_mem_support_runState_bind fun r s h => ?_
  rw [ProbOracleComp.runState_query] at h
  have hs₂ := modOracle_spend_voleAct w noCtx P (ck, crs) hw hacc₂ hfresh₂ h
  subst hs₂
  intro z' hz'
  rw [mem_support_runState_pure hz']
  simp only [Ledger.accept, Ledger.grant, Ledger.empty, Function.update_self,
    Function.update_of_ne hne, Function.update_of_ne hne.symm]
  omega

/-- **Conservation attack on VOLE-ACT without the range binding.** For `1 < 2 ^ w`, the adversary
requests an initial Credential of balance `c = 0` and presents it for `1` credit with change
`2 ^ w - 1`. -/
def noRangeConsAttack (w : ℕ) (P : VoleActPrims w V) (hw : 1 < 2 ^ w) (ctx : V.Ctx)
    (chal : V.Chal) : ConsAdversary w (voleActTypes V) := fun pp pk => do
  let req := P.com.com pp.1 (comMsg noRange default ctx ⟨0, Nat.two_pow_pos w⟩) default
  let resp ← ProbOracleComp.query
    (ModQuery.issue (w := w) (T := voleActTypes V) ctx ⟨0, Nat.two_pow_pos w⟩ req)
  match resp with
  | none => pure ctx
  | some (salt, σ) => do
    let stmt : SpendStmt V :=
      ⟨pp.1, pk, ctx, chal, default, 1,
        P.com.com pp.1
          (comMsg noRange default ctx
            ⟨2 ^ w - 1, Nat.sub_lt (Nat.zero_lt_one.trans hw) Nat.one_pos⟩) default⟩
    let π ← ProbOracleComp.sample
      (P.nizk.prove pp.2 stmt ⟨0, default, salt, true, 0, σ, default, 2 ^ w - 1, default⟩)
    let _ ← ProbOracleComp.query
      (ModQuery.spend (w := w) (T := voleActTypes V) ctx chal 1 (default, 1, stmt.com', π))
    pure ctx

omit [DecidableEq V.Com] [Fintype V.Nf] [Fintype V.Salt] [Nonempty V.Salt] [DecidableEq V.Ctx]
  [DecidableEq V.Nf] in
/-- `noRangeConsAttack` makes at most two queries. -/
theorem isQueryBounded_noRangeConsAttack (w : ℕ) (P : VoleActPrims w V) (hw : 1 < 2 ^ w)
    (ctx : V.Ctx) (chal : V.Chal) (pp : V.CK × V.CRS) (pk : V.SPK) :
    (noRangeConsAttack w P hw ctx chal pp pk).IsQueryBounded 2 := by
  unfold noRangeConsAttack
  refine ProbOracleComp.isCostBounded_query_bind (n := 1) fun r => ?_
  rcases r with _ | ⟨_, _⟩
  · exact .pure ctx 1
  refine ProbOracleComp.isCostBounded_sample_bind fun _ => ?_
  refine ProbOracleComp.isCostBounded_query_bind (n := 0) fun _ => ?_
  exact .pure ctx 0

/-- **Without the range binding, credit conservation also fails with probability one** (for
`1 < 2 ^ w`, using an initial `c = 0` issuance). -/
theorem noRange_breaks_conservation {w : ℕ} {P : VoleActPrims w V} (hsig : P.sig.Correct)
    (hzk : P.nizk.Complete (spendRel w noRange P)) (hw : 1 < 2 ^ w) (ctx : V.Ctx) (chal : V.Chal) :
    actConservationAdv (voleAct w noRange P).toActScheme
      (noRangeConsAttack w P hw ctx chal) = 1 := by
  refine pr_eq_one_of_forall_mem_support fun o ho => ?_
  unfold consExperiment OracleGame.run at ho
  supp_cases ho with ⟨pp, hpp, ps, hps, z, hz, rfl⟩
  simp only [voleAct] at hpp
  supp_cases hpp with ⟨ck, -, crs, hcrs, rfl⟩
  simp only [consGame, voleAct] at hps
  supp_cases hps with ⟨_, ⟨keys, hkeys, rfl⟩, rfl⟩
  suffices h : ∀ z ∈ (ProbComp.eval (((noRangeConsAttack w P hw ctx chal (ck, crs)
      keys.1).runState (modOracle (voleAct w noRange P).toActScheme (ck, crs))).run
        ⟨(keys.1, keys.2), Ledger.empty⟩)).support, ¬z.2.ledger.Conserved z.1 by
    simpa only [consGame, Bool.not_eq_true', decide_eq_false_iff_not] using h z hz
  unfold noRangeConsAttack
  refine forall_mem_support_runState_bind fun r s h => ?_
  rw [ProbOracleComp.runState_query] at h
  obtain ⟨salt, σ, hσ, rfl, rfl⟩ := modOracle_issue_voleAct w noRange P (ck, crs) h
  have hverify := hsig keys hkeys _ σ hσ
  dsimp only
  refine forall_mem_support_runState_bind fun π s h => ?_
  obtain ⟨hπ, rfl⟩ := mem_support_runState_sample h
  have haccept := hzk crs hcrs _ _ (spendRel_noRange w P hw chal hverify) π hπ
  refine forall_mem_support_runState_bind fun r s h => ?_
  rw [ProbOracleComp.runState_query] at h
  have hs := modOracle_spend_voleAct w noRange P (ck, crs) hw haccept List.not_mem_nil h
  subst hs
  intro z' hz'
  rw [mem_support_runState_pure hz']
  simp only [Ledger.Conserved, Ledger.accept, Ledger.grant, Ledger.empty, add_zero,
    Function.update_eq_self, zero_add, Function.update_self, nonpos_iff_eq_zero, one_ne_zero,
    not_false_eq_true]

/-! ### Selective failure for VOLE-ACT -/

omit [DecidableEq V.Nf] [Inhabited V.Opn] in
/-- **Selective failure links VOLE-ACT with certainty.** Under `PairRule.individual`, for every
binding configuration and every correct pair of signature scheme and proof system,
`selectiveFailureAdv` achieves `P_CRED` advantage one (its 7-query bound is proved separately in
`isQueryBounded_selectiveFailureAdv`). -/
theorem selective_failure_links_voleAct [DecidableEq V.SPK] {w : ℕ} (b : Binding)
    {P : VoleActPrims w V} (hsig : P.sig.Correct) (hzk : P.nizk.Complete (spendRel w b P))
    (ctx : V.Ctx) (chal : V.Chal) (c : Balance w) (k : ℕ) :
    pCredAdv (voleAct w b P) .individual (k + 2)
      (selectiveFailureAdv (voleAct w b P).toActScheme ctx chal c k) = 1 :=
  selective_failure_links (voleAct w b P) (voleAct_correct w b hsig hzk) ctx chal c k

omit [DecidableEq V.Nf] [Inhabited V.Opn] in
/-- **Selective failure via a malformed update on VOLE-ACT.** Specializes
`selective_failure_links_invalid` to `voleAct w b P` for any spend `s ≤ c.val` and any malformed
update sampler `bad` whose outputs fail `finalizeUpdate`. -/
theorem selective_failure_links_invalid_voleAct [DecidableEq V.SPK] {w : ℕ} (b : Binding)
    {P : VoleActPrims w V} (hsig : P.sig.Correct) (hzk : P.nizk.Complete (spendRel w b P))
    (ctx : V.Ctx) (chal : V.Chal) (c : Balance w) (s : ℕ) (hs : s ≤ c.val)
    (bad : (V.CK × V.CRS) → V.SPK → (V.SPK × V.SSK) → VPres V → ProbComp (ℕ × V.Salt × V.Sg))
    (hbad : ∀ pp ∈ (ProbComp.eval (voleAct w b P).setup).support, ∀ pk sk,
      (pk, sk) ∈ (ProbComp.eval ((voleAct w b P).keyGen pp)).support →
      ∀ cred, VoleActValid w b P pp pk sk ctx cred → ∀ ps pres,
      some (ps, pres) ∈ (ProbComp.eval ((voleAct w b P).present pp pk ctx chal cred s)).support →
      ∀ u ∈ (ProbComp.eval (bad pp pk sk pres)).support,
      (voleAct w b P).finalizeUpdate pp pk ctx ps u = none) (k : ℕ) :
    pCredAdv (voleAct w b P) .individual (k + 2)
      (selectiveFailureInvalidAdv (voleAct w b P).toActScheme ctx chal c s bad k) = 1 :=
  selective_failure_links_invalid (voleAct w b P) (voleAct_correct w b hsig hzk)
    ctx chal c s hs bad hbad k

/-- **Ablation of `credOk` dropping the issuer-key signature check** (`P.sig.verify pk ...`). -/
def credOkNoKey (w : ℕ) (cred : VCred V) (s : ℕ) : Prop :=
  cred.t < 2 ^ w ∧ cred.x < 2 ^ w ∧ s < 2 ^ w ∧
    (cred.isInit = true → cred.t = 0) ∧ s ≤ cred.t + cred.x ∧ cred.t + cred.x - s < 2 ^ w

/-- Decidability of `credOkNoKey`. -/
instance (w : ℕ) (cred : VCred V) (s : ℕ) : Decidable (credOkNoKey w cred s) := by
  unfold credOkNoKey
  infer_instance

/-- **Ablation of `voleAct` omitting the Client's `P.sig.verify pk` check** in both `finalizeIssue`
and `present` (and in `validIssue`). Used to show that verifying the Moderator's issuance signature
against the claimed `pk` is necessary for `P_CRED` even under `PairRule.retire` and
`PairRule.joint` (`Witness.twoKey_noKeyCheck_pCredAdv_eq_one` vs.
`Witness.twoKey_pCredAdv_eq_zero`). Note that `finalizeUpdate` retains `P.sig.verify pk`, dropping
the check in `finalizeIssue` alone would be caught by `credOk` in `present`, and the resulting
attack models unverified-signature tagging under one claimed `pk` (not `pk₀ ≠ pk₁`, which
`presentPair` forbids). -/
noncomputable def voleActNoKeyCheck (w : ℕ) (b : Binding) (P : VoleActPrims w V) :
    ActPrivScheme w (voleActTypes V) :=
  { voleAct w b P with
    finalizeIssue := fun _ _ _ c ist resp =>
      some ⟨ist.nf, 0, ist.opn, ist.com, resp.1, true, c.val, resp.2⟩
    present := fun pp pk ctx chal cred s =>
      if h : credOpens w b P pp.1 ctx cred ∧ credOkNoKey w cred s then
        ProbComp.uniform V.Nf >>= fun nf' => P.com.openGen >>= fun o' =>
          let c' := P.com.com pp.1 (comMsg b nf' ctx ⟨cred.t + cred.x - s, h.2.2.2.2.2.2⟩) o'
          P.nizk.prove pp.2 (spendStmt pp.1 pk ctx chal cred s c') (spendWit cred s nf' o') >>=
            fun π =>
              pure (some (⟨nf', cred.t + cred.x - s, o', c', (cred.nf, s, c', π)⟩,
                (cred.nf, s, c', π)))
      else pure none
    validIssue := fun _ _ _ _ _ _ => true }

end Ablations

/-! ### Lifting a single-Moderator attack to `n + 1` Moderators -/

section MultiLift

/-- Run a single-Moderator adversary against Moderator `0` of `n + 1` Moderators, making no
corruption queries, and name Moderator `0` at the end. -/
def liftToMulti {Query Pub Out K : Type} {spec : Query → Type} (n : ℕ)
    (A : Pub → ProbOracleComp spec Out) :
    (Fin (n + 1) → Pub) →
      ProbOracleComp (MultiQuery.Reply (n := n + 1) spec K) (Fin (n + 1) × Out) :=
  fun pks =>
    ProbOracleComp.simulate (fun q => ProbOracleComp.query (MultiQuery.inst 0 q)) (A (pks 0)) >>=
      fun o => pure (0, o)

/-- `liftToMulti` makes at most as many queries as the single-Moderator adversary `A`. -/
theorem isQueryBounded_liftToMulti {Query Pub Out K : Type} {spec : Query → Type} (n : ℕ)
    {A : Pub → ProbOracleComp spec Out} {q : ℕ} (hA : ∀ pk, (A pk).IsQueryBounded q)
    (pks : Fin (n + 1) → Pub) :
    (liftToMulti (K := K) n A pks).IsQueryBounded q :=
  (ProbOracleComp.IsQueryBounded.simulate
    (fun qry => ProbOracleComp.IsQueryBounded.query (MultiQuery.inst (0 : Fin (n + 1)) qry))
    (hA (pks 0))).bind_pure

private theorem mem_support_simulate_inst {Query σ Pub Out K α : Type} {spec : Query → Type}
    {n : ℕ} (G : OracleGame spec σ Pub Out) (key : σ → K) (m : Fin n)
    (p : ProbOracleComp spec α) :
    ∀ {mst mst' : MultiState n σ} {a : α},
      (a, mst') ∈ (ProbComp.eval
        (((ProbOracleComp.simulate (fun q => ProbOracleComp.query (MultiQuery.inst m q))
          p).runState (multiGame n G key).oracle).run mst)).support →
      (a, mst'.inst m) ∈ (ProbComp.eval ((p.runState G.oracle).run (mst.inst m))).support ∧
        mst'.corrupted = mst.corrupted := by
  induction p using ProbOracleComp.induction with
  | pure x =>
    intro mst mst' a h
    simp only [ProbOracleComp.simulate_pure, ProbOracleComp.runState_pure, StateT.run_pure,
      ProbComp.eval_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at h ⊢
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨⟨rfl, rfl⟩, rfl⟩
  | sample_bind c cont ih =>
    intro mst mst' a h
    simp only [ProbOracleComp.simulate_bind, ProbOracleComp.simulate_sample,
      ProbOracleComp.runState_bind, ProbOracleComp.runState_sample, StateT.run_bind,
      StateT.run_lift, bind_assoc, pure_bind, ProbComp.eval_bind, PMF.mem_support_bind_iff] at h ⊢
    obtain ⟨v, hv, h⟩ := h
    obtain ⟨hrun, hcor⟩ := ih v h
    exact ⟨⟨v, hv, hrun⟩, hcor⟩
  | query_bind q cont ih =>
    intro mst mst' a h
    simp only [ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query,
      ProbOracleComp.runState_bind, ProbOracleComp.runState_query, StateT.run_bind,
      ProbComp.eval_bind, PMF.mem_support_bind_iff] at h ⊢
    obtain ⟨⟨r, mst₁⟩, hq, h⟩ := h
    simp only [multiGame, StateT.run, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.mem_support_bind_iff, PMF.mem_support_pure_iff, Prod.mk.injEq] at hq
    obtain ⟨⟨r', s'⟩, hs', hr, hmst⟩ := hq
    subst hr hmst
    obtain ⟨hrun, hcor⟩ := ih r h
    simp only [Function.update_self] at hrun
    exact ⟨⟨(r, s'), hs', hrun⟩, hcor⟩

/-- Any single-Moderator adversary that wins with probability one also wins the `(n + 1)`-Moderator
game with probability one when directed at Moderator `0`, without corrupting any Moderator. -/
theorem pr_multiGame_lift_eq_one {PP Query σ Pub Out K : Type} {spec : Query → Type}
    (setup : ProbComp PP) (G : PP → OracleGame spec σ Pub Out) (key : σ → K) (n : ℕ)
    (A : PP → Pub → ProbOracleComp spec Out)
    (hone : Pr[setup >>= fun pp => (G pp).run (A pp)] = 1) :
    Pr[setup >>= fun pp => (multiGame (n + 1) (G pp) key).run (liftToMulti n (A pp))] = 1 := by
  have hmass : ProbComp.eval (setup >>= fun pp => (G pp).run (A pp)) true = 1 :=
    (ENNReal.toReal_eq_one_iff _).mp hone
  have hsupp := (PMF.apply_eq_one_iff _ _).mp hmass
  refine pr_eq_one_of_forall_mem_support fun o ho => ?_
  simp only [OracleGame.run, multiGame, liftToMulti, ProbOracleComp.runState_bind,
    ProbOracleComp.runState_pure, StateT.run_bind, StateT.run_pure, bind_assoc, pure_bind,
    ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
    PMF.mem_support_pure_iff] at ho
  obtain ⟨pp, hpp, f, hf, ⟨out, mst⟩, hrun, rfl⟩ := ho
  have hf0 := (ProbComp.mem_support_pi_iff _ f).mp hf 0
  obtain ⟨hrun0, hcor⟩ := mem_support_simulate_inst (G pp) key 0 (A pp (f 0).1) hrun
  have hmem : (G pp).finish out (mst.inst 0) ∈
      (ProbComp.eval (setup >>= fun pp => (G pp).run (A pp))).support := by
    simp only [OracleGame.run, ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
      PMF.mem_support_pure_iff]
    exact ⟨pp, hpp, f 0, hf0, (out, mst.inst 0), hrun0, rfl⟩
  have hfin : (G pp).finish out (mst.inst 0) = true := by
    rw [hsupp] at hmem
    exact hmem
  simp only [hcor, Finset.notMem_empty, not_false_eq_true, decide_true, hfin, Bool.and_self]

variable {V : VoleActTypes} [Inhabited V.Ctx] [DecidableEq V.Com] [Fintype V.Nf] [Inhabited V.Nf]
  [Fintype V.Salt] [Nonempty V.Salt] [DecidableEq V.Ctx] [DecidableEq V.Nf] [Inhabited V.Opn]

/-- Without the `is_init` binding (in proof-free VOLE-ACT), `S4` (`multiConsExperiment`) fails with
probability one for every `1 < 2 ^ w` and every `n + 1` Moderators, with no corruptions. -/
theorem noInit_breaks_s4 {w : ℕ} {P : VoleActPrims w V} (hsig : P.sig.Correct)
    (hzk : P.nizk.Complete (spendRel w noInit P)) (hw : 1 < 2 ^ w) (ctx : V.Ctx) (chal : V.Chal)
    (n : ℕ) :
    Pr[multiConsExperiment (voleAct w noInit P).toActScheme (n + 1)
      (fun pp => liftToMulti n (noInitAttack w P hw ctx chal pp))] = 1 :=
  pr_multiGame_lift_eq_one (voleAct w noInit P).setup
    (consGame (voleAct w noInit P).toActScheme) ModState.sk n (noInitAttack w P hw ctx chal)
    (noInit_breaks_conservation hsig hzk hw ctx chal)

/-- Without the context binding (`noCtx`, both copies disabled), `S4` (`multiConsExperiment`) fails
with probability one for every `1 < 2 ^ w` and every `n + 1` Moderators, with no corruptions. -/
theorem noCtx_breaks_s4 {w : ℕ} {P : VoleActPrims w V} (hsig : P.sig.Correct)
    (hzk : P.nizk.Complete (spendRel w noCtx P)) (hw : 1 < 2 ^ w) {ctx₁ ctx₂ : V.Ctx}
    (hne : ctx₁ ≠ ctx₂) (chal : V.Chal) (n : ℕ) :
    Pr[multiConsExperiment (voleAct w noCtx P).toActScheme (n + 1)
      (fun pp => liftToMulti n (noCtxAttack w P hw ctx₁ ctx₂ chal pp))] = 1 :=
  pr_multiGame_lift_eq_one (voleAct w noCtx P).setup
    (consGame (voleAct w noCtx P).toActScheme) ModState.sk n (noCtxAttack w P hw ctx₁ ctx₂ chal)
    (noCtx_breaks_conservation hsig hzk hw hne chal)

/-- Without the range binding (`noRange`), `S6` (`multiHonestExperiment`) fails with probability
one for every `1 < 2 ^ w` and every `n + 1` Moderators, with no corruptions. -/
theorem noRange_breaks_s6 {w : ℕ} {P : VoleActPrims w V} (hsig : P.sig.Correct)
    (hzk : P.nizk.Complete (spendRel w noRange P)) (hw : 1 < 2 ^ w) (ctx : V.Ctx) (chal : V.Chal)
    (n : ℕ) :
    Pr[multiHonestExperiment (voleAct w noRange P).toActScheme (n + 1) true
      (fun pp => liftToMulti n (noRangeAttack w P hw ctx chal pp))] = 1 :=
  pr_multiGame_lift_eq_one (voleAct w noRange P).setup
    (fun pp => honestGame (voleAct w noRange P).toActScheme pp true) HonestState.sk n
    (noRangeAttack w P hw ctx chal) (noRange_breaks_revocation hsig hzk hw ctx chal)

end MultiLift

/-! ### Concrete 16-bit (`U16`) consistency and separation witnesses -/

namespace Witness

/-- Commitment type for the identity-commitment witness at width `w`. -/
abbrev SoundCom (w : ℕ) : Type := Bool × Bool × Balance w

/-- Tag type for the identity-commitment witness at width `w`. -/
abbrev SoundTag (w : ℕ) : Type := SoundCom w × Unit × Bool × Bool × Balance w

/-- Carrier types for the perfectly binding, perfectly knowledge-sound witness parameterized by an
arbitrary signature scheme's key and signature types. -/
abbrev soundTypesOf (w : ℕ) (SPK SSK Sg : Type) : VoleActTypes where
  CK := Unit
  Com := SoundCom w
  Opn := Unit
  SPK := SPK
  SSK := SSK
  Sg := Sg
  CRS := Unit
  Trap := Unit
  Pi := ℕ × Bool × ℕ × Sg × Bool × ℕ
  Ctx := Bool
  Chal := Unit
  Nf := Bool
  Salt := Unit

/-- Encode a witness of `soundTypesOf` as a proof in the clear. -/
def encodeWit {w : ℕ} {SPK SSK Sg : Type} (wt : SpendWit (soundTypesOf w SPK SSK Sg)) :
    (soundTypesOf w SPK SSK Sg).Pi :=
  (wt.t, wt.isInit, wt.x, wt.sig, wt.nf', wt.t')

/-- Decode a proof of `soundTypesOf` back into a witness. -/
def decodeWit {w : ℕ} {SPK SSK Sg : Type} (π : (soundTypesOf w SPK SSK Sg).Pi) :
    SpendWit (soundTypesOf w SPK SSK Sg) :=
  ⟨π.1, (), (), π.2.1, π.2.2.1, π.2.2.2.1, π.2.2.2.2.1, π.2.2.2.2.2, ()⟩

/-- The presentation relation for `soundTypesOf` with the identity commitment and signature scheme
`sig`, enforcing all four `< 2 ^ w` width bounds and `sig.verify`. -/
def soundRelOf {SPK SSK Sg : Type} (w : ℕ) (b : Binding)
    (sig : Signature.Scheme SPK SSK (SoundTag w) Sg)
    (wt : SpendWit (soundTypesOf w SPK SSK Sg))
    (st : SpendStmt (soundTypesOf w SPK SSK Sg)) : Prop :=
  ∃ (ht : wt.t < 2 ^ w) (hx : wt.x < 2 ^ w) (ht' : wt.t' < 2 ^ w),
    st.s < 2 ^ w ∧
    sig.verify st.pk
        (tagMsg (V := soundTypesOf w SPK SSK Sg) b
          (comMsg (V := soundTypesOf w SPK SSK Sg) b st.nf st.ctx ⟨wt.t, ht⟩)
          wt.salt wt.isInit st.ctx ⟨wt.x, hx⟩) wt.sig = true ∧
    st.com' = comMsg (V := soundTypesOf w SPK SSK Sg) b wt.nf' st.ctx ⟨wt.t', ht'⟩ ∧
    (wt.isInit = true → wt.t = 0) ∧
    if b.range then wt.t + wt.x = wt.t' + st.s
    else (wt.t + wt.x) % 2 ^ w = (wt.t' + st.s) % 2 ^ w

instance {SPK SSK Sg : Type} (w : ℕ) (b : Binding)
    (sig : Signature.Scheme SPK SSK (SoundTag w) Sg)
    (wt : SpendWit (soundTypesOf w SPK SSK Sg))
    (st : SpendStmt (soundTypesOf w SPK SSK Sg)) :
    Decidable (soundRelOf w b sig wt st) :=
  if ht : wt.t < 2 ^ w then
    if hx : wt.x < 2 ^ w then
      if ht' : wt.t' < 2 ^ w then
        decidable_of_iff
          (st.s < 2 ^ w ∧
            sig.verify st.pk
                (tagMsg (V := soundTypesOf w SPK SSK Sg) b
                  (comMsg (V := soundTypesOf w SPK SSK Sg) b st.nf st.ctx ⟨wt.t, ht⟩)
                  wt.salt wt.isInit st.ctx ⟨wt.x, hx⟩) wt.sig = true ∧
            st.com' = comMsg (V := soundTypesOf w SPK SSK Sg) b wt.nf' st.ctx ⟨wt.t', ht'⟩ ∧
            (wt.isInit = true → wt.t = 0) ∧
            if b.range then wt.t + wt.x = wt.t' + st.s
            else (wt.t + wt.x) % 2 ^ w = (wt.t' + st.s) % 2 ^ w)
          ⟨fun h => ⟨ht, hx, ht', h⟩, fun ⟨_, _, _, h⟩ => h⟩
      else isFalse fun ⟨_, _, h, _⟩ => ht' h
    else isFalse fun ⟨_, h, _⟩ => hx h
  else isFalse fun ⟨h, _⟩ => ht h

/-- Primitives over `soundTypesOf` parameterized by an arbitrary signature scheme `sig`: identity
commitment (perfectly binding), `sig`, and a bounded-width proof system that transmits and checks
the witness in the clear (rejecting `st.s ≥ 2 ^ w`, perfectly complete and perfectly
knowledge-sound). -/
def soundPrimsOf {SPK SSK Sg : Type} [Inhabited Sg] (w : ℕ) (b : Binding)
    (sig : Signature.Scheme SPK SSK (SoundTag w) Sg) :
    VoleActPrims w (soundTypesOf w SPK SSK Sg) where
  com := { keyGen := pure (), com := fun _ m _ => m, openGen := pure () }
  sig := sig
  nizk :=
    { setup := pure ()
      prove := fun _ _ wt => pure (encodeWit wt)
      verify := fun _ st π => decide (soundRelOf w b sig (decodeWit π) st)
      simSetup := pure ((), ())
      simProve := fun _ _ _ => pure (0, false, 0, default, false, 0) }

/-- The straight-line extractor for `soundPrimsOf`: read the witness directly out of the proof. -/
def soundExtractor {w : ℕ} {SPK SSK Sg : Type} :
    Extractor Unit Unit (SpendStmt (soundTypesOf w SPK SSK Sg))
      (SpendWit (soundTypesOf w SPK SSK Sg)) (soundTypesOf w SPK SSK Sg).Pi :=
  fun _ _ _ π => some (decodeWit π)

/-- `soundPrimsOf`'s proof system is perfectly complete for
`spendRel w b (soundPrimsOf w b sig)`. -/
theorem sound_nizk_complete {SPK SSK Sg : Type} [Inhabited Sg] (w : ℕ) (b : Binding)
    (sig : Signature.Scheme SPK SSK (SoundTag w) Sg) :
    (soundPrimsOf w b sig).nizk.Complete (spendRel w b (soundPrimsOf w b sig)) := by
  intro _ _ st wt hrel π hπ
  simp only [soundPrimsOf, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hπ
  subst hπ
  exact decide_eq_true hrel

/-- `soundPrimsOf`'s verifier is genuinely bounded-width: it rejects every statement with
`2 ^ w ≤ st.s` (confirming `P.nizk.Complete` is compatible with fixed-width verifiers). -/
theorem sound_verify_rejects_ge {SPK SSK Sg : Type} [Inhabited Sg] (w : ℕ) (b : Binding)
    (sig : Signature.Scheme SPK SSK (SoundTag w) Sg) (crs : Unit)
    (st : SpendStmt (soundTypesOf w SPK SSK Sg)) (π : (soundTypesOf w SPK SSK Sg).Pi)
    (hs : 2 ^ w ≤ st.s) :
    (soundPrimsOf w b sig).nizk.verify crs st π = false :=
  decide_eq_false fun h => Nat.not_lt.mpr hs h.2.2.2.1

/-- `voleAct` instantiated with `soundPrimsOf w b sig` is correct whenever `sig` is correct. -/
theorem sound_voleAct_correct {SPK SSK Sg : Type} [Inhabited Sg] (w : ℕ) (b : Binding)
    {sig : Signature.Scheme SPK SSK (SoundTag w) Sg} (hsig : sig.Correct) :
    (voleAct w b (soundPrimsOf w b sig)).toActScheme.Correct
      (VoleActValid w b (soundPrimsOf w b sig)) :=
  voleAct_correct w b hsig (sound_nizk_complete w b sig)

/-- `soundPrimsOf` has zero extraction-CRS distinguishing advantage for `pure ((), ())`. -/
theorem sound_extCrsAdv_eq_zero {SPK SSK Sg : Type} [Inhabited Sg] (w : ℕ) (b : Binding)
    (sig : Signature.Scheme SPK SSK (SoundTag w) Sg) (D : Unit → Experiment) :
    distAdvantage (soundPrimsOf w b sig).nizk.setup
      (Prod.fst <$> (pure ((), ()) : ProbComp (Unit × Unit))) D = 0 :=
  distAdvantage_eq_zero_of_eval_eq (by simp [soundPrimsOf]) D

/-- `soundPrimsOf` has zero knowledge-soundness error against `soundExtractor`. -/
theorem sound_ksAdv_eq_zero {SPK SSK Sg : Type} [Inhabited Sg] (w : ℕ) (b : Binding)
    (sig : Signature.Scheme SPK SSK (SoundTag w) Sg)
    (B : Unit → ProbComp (List (SpendStmt (soundTypesOf w SPK SSK Sg) ×
      (soundTypesOf w SPK SSK Sg).Pi))) :
    ksAdv (soundPrimsOf w b sig).nizk (pure ((), ())) soundExtractor
      (spendRel w b (soundPrimsOf w b sig)) B = 0 := by
  refine pr_eq_zero_of_forall_mem_support fun o ho => ?_
  simp only [ksExperiment, pure_bind, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at ho
  obtain ⟨proofs, -, rfl⟩ := ho
  rw [List.any_eq_false]
  intro xπ _ hesc
  simp only [Escapes, soundExtractor, Option.any_some, Bool.and_eq_true, Bool.not_eq_true'] at hesc
  exact of_decide_eq_false hesc.2 (of_decide_eq_true hesc.1)

/-- `soundPrimsOf` has zero commitment-binding advantage (perfect binding). -/
theorem sound_bindAdv_eq_zero {SPK SSK Sg : Type} [Inhabited Sg] (w : ℕ) (hw : 1 < 2 ^ w)
    (b : Binding) (sig : Signature.Scheme SPK SSK (SoundTag w) Sg)
    (B : Unit → ProbComp (Commitment.BindingCollision
      (ComMsg w (soundTypesOf w SPK SSK Sg)) (SoundCom w) Unit)) :
    bindAdv (soundPrimsOf w b sig).com
      (comMsg_nontrivial w hw (soundTypesOf w SPK SSK Sg)) B = 0 := by
  refine pr_eq_zero_of_forall_mem_support fun o ho => ?_
  simp only [Commitment.Scheme.bindingExperiment, HashCommitment.toScheme, soundPrimsOf, pure_bind,
    ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
    PMF.mem_support_pure_iff] at ho
  obtain ⟨c, -, rfl⟩ := ho
  simp only [Commitment.Scheme.isBindingCollision, Bool.and_eq_false_iff]
  by_cases h : c.msg₀ = c.msg₁
  · exact Or.inl (Or.inl (decide_eq_false (not_not.mpr h)))
  · by_cases h0 : c.msg₀ = c.commitment
    · exact Or.inr (decide_eq_false fun h1 => h (h0.trans h1.symm))
    · exact Or.inl (Or.inr (decide_eq_false h0))

/-- Hypothesis-inhabitation and term-vanishing check for `actConservationAdv_voleAct_le` at
`w = 16`: for *any* signature scheme `sig`, the CRS, knowledge-soundness, and binding terms of
`soundPrimsOf 16 .full sig` vanish, leaving `sigUfAdv sig` (not a tightness claim; the bound is
small whenever `sig` is EUF-CMA-secure against `consSigReduction`). -/
theorem sound_conservation_le_sigUfAdv {SPK SSK Sg : Type} [Inhabited Sg]
    (sig : Signature.Scheme SPK SSK (SoundTag 16) Sg)
    (A : ConsAdversary 16 (voleActTypes (soundTypesOf 16 SPK SSK Sg))) :
    actConservationAdv (voleAct 16 .full (soundPrimsOf 16 .full sig)).toActScheme A ≤
      sigUfAdv sig
        (consSigReduction 16 (soundPrimsOf 16 .full sig) (pure ((), ())) soundExtractor A) := by
  have h := actConservationAdv_voleAct_le 16 (by decide) (soundPrimsOf 16 .full sig)
    (pure ((), ())) soundExtractor A
  rw [sound_extCrsAdv_eq_zero, NNReal.coe_zero, sound_ksAdv_eq_zero,
    sound_bindAdv_eq_zero (hw := by decide), zero_add, zero_add, add_zero] at h
  exact h

/-- Hypothesis-inhabitation and term-vanishing check for `actHonestZeroForgeAdv_voleAct_le` at
`w = 16`: for *any* correct signature scheme `sig`, the CRS, knowledge-soundness, and binding
terms of `soundPrimsOf 16 .full sig` vanish, leaving `sigUfAdv sig` (not a tightness claim). -/
theorem sound_revocation_le_sigUfAdv {SPK SSK Sg : Type} [Inhabited Sg]
    {sig : Signature.Scheme SPK SSK (SoundTag 16) Sg} (hsig : sig.Correct)
    (A : HonestAdversary 16 (voleActTypes (soundTypesOf 16 SPK SSK Sg))) :
    actHonestZeroForgeAdv (voleAct 16 .full (soundPrimsOf 16 .full sig)).toActScheme A ≤
      sigUfAdv sig
        (revSigReduction 16 (soundPrimsOf 16 .full sig) (pure ((), ())) soundExtractor A) := by
  have h := actHonestZeroForgeAdv_voleAct_le 16 (by decide) (soundPrimsOf 16 .full sig) hsig
    (pure ((), ())) soundExtractor A
  rw [sound_extCrsAdv_eq_zero, NNReal.coe_zero, sound_ksAdv_eq_zero,
    sound_bindAdv_eq_zero (hw := by decide), zero_add, zero_add, add_zero] at h
  exact h

/-- Concrete message-binding signature scheme over `SoundTag w`: `sign` echoes `some m`, `verify`
checks `σ = some m`, and `default = none` is rejected (so `dummyForgery` fails verification). This
is **not** EUF-CMA-secure: a 0-query forger `fun _ => pure (m, some m)` wins with probability one.
It serves strictly as an unconditional message-binding witness separating `Binding.full` from the
ablations. -/
def echoSig (w : ℕ) : Signature.Scheme Unit Unit (SoundTag w) (Option (SoundTag w)) where
  keyGen := pure ((), ())
  sign _ m := pure (some m)
  verify _ m σ := decide (σ = some m)

/-- Concrete carrier types for the `echoSig`-instantiated witness at width `w`. -/
abbrev soundTypes (w : ℕ) : VoleActTypes :=
  soundTypesOf w Unit Unit (Option (SoundTag w))

/-- Concrete unconditional witness at width `w` combining `soundPrimsOf` with `echoSig w`. -/
def soundPrims (w : ℕ) (b : Binding) : VoleActPrims w (soundTypes w) :=
  soundPrimsOf w b (echoSig w)

/-- `echoSig w` is correct. -/
theorem echoSig_correct (w : ℕ) : (echoSig w).Correct := by
  intro _ _ m σ hσ
  simp only [echoSig, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hσ
  subst hσ
  exact decide_eq_true rfl

/-- `voleAct` instantiated with the concrete `soundPrims w b` is correct. -/
theorem echo_voleAct_correct (w : ℕ) (b : Binding) :
    (voleAct w b (soundPrims w b)).toActScheme.Correct (VoleActValid w b (soundPrims w b)) :=
  sound_voleAct_correct w b (echoSig_correct w)

/-- On `echoSig 16`, `consSigReduction` applied to the 0-query adversary `fun _ _ => pure false`
has `sigUfAdv = 0` because `dummyForgery` carries `default = none` (note `echoSig` itself is not
EUF-CMA-secure against arbitrary forgers). -/
theorem echo_zero_query_cons_sigUfAdv_eq_zero :
    sigUfAdv (echoSig 16)
      (consSigReduction 16 (soundPrims 16 .full) (pure ((), ())) soundExtractor
        (fun _ _ => pure false)) = 0 := by
  refine pr_eq_zero_of_forall_mem_support fun o ho => ?_
  simp only [OracleGame.run, sigGame, consSigReduction, Reduction.adv, consLogRed, extractSetup,
    soundPrims, soundPrimsOf, echoSig, ProbOracleComp.simulateState_pure, StateT.run_pure,
    ProbOracleComp.runState_bind, ProbOracleComp.runState_sample, ProbOracleComp.runState_pure,
    StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind, ProbComp.eval_bind,
    ProbComp.eval_pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at ho
  obtain ⟨_, -, rfl⟩ := ho
  rfl

/-- On `echoSig 16`, `revSigReduction` applied to the 0-query adversary `fun _ _ => pure ()` has
`sigUfAdv = 0` because `dummyForgery` carries `default = none` (note `echoSig` itself is not
EUF-CMA-secure against arbitrary forgers). -/
theorem echo_zero_query_rev_sigUfAdv_eq_zero :
    sigUfAdv (echoSig 16)
      (revSigReduction 16 (soundPrims 16 .full) (pure ((), ())) soundExtractor
        (fun _ _ => pure ())) = 0 := by
  refine pr_eq_zero_of_forall_mem_support fun o ho => ?_
  simp only [OracleGame.run, sigGame, revSigReduction, Reduction.adv, revLogRed, extractSetup,
    soundPrims, soundPrimsOf, echoSig, ProbOracleComp.simulateState_pure, StateT.run_pure,
    ProbOracleComp.runState_bind, ProbOracleComp.runState_sample, ProbOracleComp.runState_pure,
    StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind, ProbComp.eval_bind,
    ProbComp.eval_pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at ho
  obtain ⟨_, -, rfl⟩ := ho
  rfl

/-- Unconditional 16-bit witness: dropping `is_init` breaks conservation with probability one. -/
theorem noInit_eq_one :
    actConservationAdv (voleAct 16 noInit (soundPrims 16 noInit)).toActScheme
      (noInitAttack 16 (soundPrims 16 noInit) (by decide) false ()) = 1 :=
  noInit_breaks_conservation (echoSig_correct 16)
    (sound_nizk_complete 16 noInit (echoSig 16)) (by decide) false ()

/-- Separation on `soundPrims 16 .full`: `noInitAttack` wins with probability zero when `is_init`
is bound. -/
theorem noInit_full_eq_zero :
    actConservationAdv (voleAct 16 .full (soundPrims 16 .full)).toActScheme
      (noInitAttack 16 (soundPrims 16 .full) (by decide) false ()) = 0 := by
  refine pr_eq_zero_of_forall_mem_support fun o ho => ?_
  unfold consExperiment OracleGame.run at ho
  supp_cases ho with ⟨pp, -, ps, hps, z, hz, rfl⟩
  rcases pp with ⟨ck, crs⟩
  simp only [consGame, voleAct, bind_assoc, pure_bind, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hps
  obtain ⟨keys, -, rfl⟩ := hps
  suffices h : ∀ z ∈ (ProbComp.eval (((noInitAttack 16 (soundPrims 16 .full) (by decide) false ()
      (ck, crs) keys.1).runState
        (modOracle (voleAct 16 .full (soundPrims 16 .full)).toActScheme (ck, crs))).run
          ⟨(keys.1, keys.2), Ledger.empty⟩)).support, z.2.ledger.Conserved z.1 by
    simpa only [consGame, Bool.not_eq_false', decide_eq_true_eq] using h z hz
  unfold noInitAttack
  refine forall_mem_support_runState_bind fun r s h => ?_
  rw [ProbOracleComp.runState_query] at h
  obtain ⟨salt, σ, hσ, rfl, rfl⟩ :=
    modOracle_issue_voleAct 16 .full (soundPrims 16 .full) (ck, crs) h
  simp only [soundPrims, soundPrimsOf, echoSig, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hσ
  subst hσ
  dsimp only
  refine forall_mem_support_runState_bind fun π s h => ?_
  obtain ⟨hπ, rfl⟩ := mem_support_runState_sample h
  simp only [soundPrims, soundPrimsOf, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hπ
  subst hπ
  refine forall_mem_support_runState_bind fun r s h => ?_
  rw [ProbOracleComp.runState_query] at h
  have hs := modOracle_spend_reject_voleAct 16 .full (soundPrims 16 .full) (ck, crs) h <| by
    refine decide_eq_false fun hrel => ?_
    have hsig := of_decide_eq_true hrel.2.2.2.2.1
    have hflag := congrArg (fun τ : SoundTag 16 => τ.2.2.1) (Option.some.inj hsig)
    exact Bool.noConfusion hflag
  subst hs
  intro z' hz'
  rw [mem_support_runState_pure hz']
  exact Nat.zero_le _

/-- `voleAct 16 .full (soundPrims 16 .full)` and `voleAct 16 noInit (soundPrims 16 noInit)` are
distinct schemes (no definitional collapse). -/
theorem full_ne_noInit :
    voleAct 16 .full (soundPrims 16 .full) ≠ voleAct 16 noInit (soundPrims 16 noInit) := by
  intro h
  have h0 : (0 : ℝ) = 1 := by
    have h1 := noInit_eq_one
    have h2 := noInit_full_eq_zero
    have heq : noInitAttack 16 (soundPrims 16 .full) (by decide) false () =
        noInitAttack 16 (soundPrims 16 noInit) (by decide) false () := rfl
    rw [h, heq, h1] at h2
    exact h2.symm
  exact zero_ne_one h0

/-- Unconditional 16-bit witness: dropping `ctx_cred` breaks conservation with probability one. -/
theorem noCtx_eq_one :
    actConservationAdv (voleAct 16 noCtx (soundPrims 16 noCtx)).toActScheme
      (noCtxAttack 16 (soundPrims 16 noCtx) (by decide) false true ()) = 1 :=
  noCtx_breaks_conservation (echoSig_correct 16)
    (sound_nizk_complete 16 noCtx (echoSig 16)) (by decide) Bool.false_ne_true ()

/-- Separation on `soundPrims 16 .full`: `noCtxAttack` wins with probability zero for *every* pair
of distinct contexts `ctx₁ ≠ ctx₂` (both `(false, true)` and `(true, false)`). -/
theorem noCtx_full_eq_zero (ctx₁ ctx₂ : Bool) (hne : ctx₁ ≠ ctx₂) :
    actConservationAdv (voleAct 16 .full (soundPrims 16 .full)).toActScheme
      (noCtxAttack 16 (soundPrims 16 .full) (by decide) ctx₁ ctx₂ ()) = 0 := by
  refine pr_eq_zero_of_forall_mem_support fun o ho => ?_
  unfold consExperiment OracleGame.run at ho
  supp_cases ho with ⟨pp, -, ps, hps, z, hz, rfl⟩
  rcases pp with ⟨ck, crs⟩
  simp only [consGame, voleAct, bind_assoc, pure_bind, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hps
  obtain ⟨keys, -, rfl⟩ := hps
  suffices h : ∀ z ∈ (ProbComp.eval (((noCtxAttack 16 (soundPrims 16 .full) (by decide) ctx₁ ctx₂
      () (ck, crs) keys.1).runState
        (modOracle (voleAct 16 .full (soundPrims 16 .full)).toActScheme (ck, crs))).run
          ⟨(keys.1, keys.2), Ledger.empty⟩)).support, z.2.ledger.Conserved z.1 by
    simpa only [consGame, Bool.not_eq_false', decide_eq_true_eq] using h z hz
  unfold noCtxAttack
  refine forall_mem_support_runState_bind fun r s h => ?_
  rw [ProbOracleComp.runState_query] at h
  obtain ⟨salt, σ, hσ, rfl, rfl⟩ :=
    modOracle_issue_voleAct 16 .full (soundPrims 16 .full) (ck, crs) h
  simp only [soundPrims, soundPrimsOf, echoSig, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hσ
  subst hσ
  dsimp only
  refine forall_mem_support_runState_bind fun π s h => ?_
  obtain ⟨hπ, rfl⟩ := mem_support_runState_sample h
  simp only [soundPrims, soundPrimsOf, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hπ
  subst hπ
  refine forall_mem_support_runState_bind fun r s h => ?_
  rw [ProbOracleComp.runState_query] at h
  have hs := modOracle_spend_reject_voleAct 16 .full (soundPrims 16 .full) (ck, crs) h <| by
    refine decide_eq_false fun hrel => ?_
    have hsig := of_decide_eq_true hrel.2.2.2.2.1
    have hctx := congrArg (fun τ : SoundTag 16 => τ.2.2.2.1) (Option.some.inj hsig)
    exact hne hctx
  subst hs
  intro z' hz'
  rw [mem_support_runState_pure hz']
  exact Nat.zero_le _

/-- Unconditional 16-bit witness: dropping `ctx_cred` allows cross-context double-spending with
probability one. -/
theorem noCtx_double_spend_eq_one :
    Pr[crossCtxDoubleSpendExperiment (voleAct 16 noCtx (soundPrims 16 noCtx)).toActScheme
      false true (noCtxReplayAttack 16 (soundPrims 16 noCtx) (by decide) false true ())] = 1 :=
  noCtx_double_spend (echoSig_correct 16)
    (sound_nizk_complete 16 noCtx (echoSig 16)) (by decide) Bool.false_ne_true ()

/-- Unconditional 16-bit witness: dropping the `u16` integer-addition range binding breaks
revocation (`S6`) with probability one (`0 - 1 ≡ 65535 (mod 2^16)`). -/
theorem noRange_eq_one :
    actHonestZeroForgeAdv (voleAct 16 noRange (soundPrims 16 noRange)).toActScheme
      (noRangeAttack 16 (soundPrims 16 noRange) (by decide) false ()) = 1 :=
  noRange_breaks_revocation (echoSig_correct 16)
    (sound_nizk_complete 16 noRange (echoSig 16)) (by decide) false ()

/-- Separation on `soundPrims 16 .full`: `noRangeAttack` wins with probability zero under full
bindings. -/
theorem noRange_full_eq_zero :
    actHonestZeroForgeAdv (voleAct 16 .full (soundPrims 16 .full)).toActScheme
      (noRangeAttack 16 (soundPrims 16 .full) (by decide) false ()) = 0 := by
  refine pr_eq_zero_of_forall_mem_support fun o ho => ?_
  unfold honestExperiment OracleGame.run at ho
  supp_cases ho with ⟨pp, -, ps, hps, z, hz, rfl⟩
  rcases pp with ⟨ck, crs⟩
  simp only [honestGame, voleAct, bind_assoc, pure_bind, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hps
  obtain ⟨keys, hkeys, rfl⟩ := hps
  suffices h : ∀ z ∈ (ProbComp.eval (((noRangeAttack 16 (soundPrims 16 .full) (by decide) false ()
      (ck, crs) keys.1).runState
        (honestOracle (voleAct 16 .full (soundPrims 16 .full)).toActScheme (ck, crs))).run
          ⟨keys.1, (keys.1, keys.2), [], [], [], []⟩)).support, z.2.accepted = [] by
    simp [honestGame, h z hz]
  unfold noRangeAttack
  refine forall_mem_support_runState_bind fun r s h => ?_
  rw [ProbOracleComp.runState_query] at h
  obtain ⟨nf, o, salt, σ, -, rfl⟩ :=
    honestOracle_issue_voleAct 16 .full (P := soundPrims 16 .full) (echoSig_correct 16)
      (ck, crs) hkeys h
  refine forall_mem_support_runState_bind fun r s h => ?_
  rw [ProbOracleComp.runState_query] at h
  obtain ⟨rfl, rfl⟩ :=
    honestOracle_reveal (voleAct 16 .full (soundPrims 16 .full)).toActScheme (ck, crs) rfl h
  dsimp only
  refine forall_mem_support_runState_bind fun π s h => ?_
  obtain ⟨hπ, rfl⟩ := mem_support_runState_sample h
  simp only [soundPrims, soundPrimsOf, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hπ
  subst hπ
  refine forall_mem_support_runState_bind fun r s h => ?_
  rw [ProbOracleComp.runState_query] at h
  have hs := honestOracle_submit_reject_voleAct 16 .full (soundPrims 16 .full) (ck, crs) h <| by
    refine decide_eq_false fun hrel => ?_
    obtain ⟨_, _, _, _, _, _, _, hsum⟩ := hrel
    simp [Binding.full, decodeWit, encodeWit] at hsum
  subst hs
  intro z' hz'
  rw [mem_support_runState_pure hz']

/-- Unconditional 16-bit witness: dropping the `u16` integer-addition range binding breaks
conservation (`S4`) with probability one. -/
theorem noRange_cons_eq_one :
    actConservationAdv (voleAct 16 noRange (soundPrims 16 noRange)).toActScheme
      (noRangeConsAttack 16 (soundPrims 16 noRange) (by decide) false ()) = 1 :=
  noRange_breaks_conservation (echoSig_correct 16)
    (sound_nizk_complete 16 noRange (echoSig 16)) (by decide) false ()

/-- Carrier types for the perfectly hiding, perfectly zero-knowledge witness, with a 1-bit
signature (`Sg := Bool`) so invalid-signature rejection branches are also exercised. -/
abbrev privTypes : VoleActTypes where
  CK := Unit
  Com := Unit
  Opn := Unit
  SPK := Unit
  SSK := Unit
  Sg := Bool
  CRS := Unit
  Trap := Unit
  Pi := Unit
  Ctx := Bool
  Chal := Unit
  Nf := Bool
  Salt := Unit

/-- Concrete primitives over `privTypes` at width `w`: constant commitment (perfectly hiding),
constant proof (perfectly zero-knowledge and complete), and a 1-bit signature (`sign` returns
`true`, `verify` returns `σ`) that is correct while still rejecting `σ = false`. -/
def privPrims (w : ℕ) : VoleActPrims w privTypes where
  com := { keyGen := pure (), com := fun _ _ _ => (), openGen := pure () }
  sig := { keyGen := pure ((), ()), sign := fun _ _ => pure true, verify := fun _ _ σ => σ }
  nizk :=
    { setup := pure ()
      prove := fun _ _ _ => pure ()
      verify := fun _ _ _ => true
      simSetup := pure ((), ())
      simProve := fun _ _ _ => pure () }

/-- On `privPrims 16`, both `validIssue` and `validUpdate` reject the invalid signature
`σ = false`, confirming that malformed-signature rejection branches are reachable. -/
theorem priv_rejects_invalid_sig (ctx : Bool) (c : U16) (pres : VPres privTypes) (r : ℕ) :
    (voleAct 16 .full (privPrims 16)).validIssue ((), ()) () ctx c () ((), false) = false ∧
      (voleAct 16 .full (privPrims 16)).validUpdate ((), ()) () ctx pres (r, (), false) =
        false := by
  simp [voleAct, privPrims]

/-- `privPrims w` has zero multi-proof zero-knowledge advantage. -/
theorem priv_zkAdv_eq_zero (w : ℕ) (Rel : SpendWit privTypes → SpendStmt privTypes → Prop)
    (B : Unit → ProbOracleComp (fun _ : TrueStatement Rel => Unit) Bool) :
    zkAdv (privPrims w).nizk Rel B = 0 := by
  unfold zkAdv
  refine OracleGame.advantage_eq_zero_of_represent (zkRealGame (privPrims w).nizk Rel)
    (zkSimGame (privPrims w).nizk Rel) (fun _ => ((), ())) ?_ ?_ (fun _ _ => rfl) B
  · simp [zkRealGame, zkSimGame, privPrims, PMF.pure_map]
  · intro q s
    simp [OracleGame.oracleLaw, zkRealGame, zkSimGame, privPrims, PMF.pure_map]

/-- `privPrims w` has zero multi-challenge commitment-hiding advantage. -/
theorem priv_hideAdv_eq_zero (w : ℕ)
    (B : Unit → ProbOracleComp (fun _ : ComMsg w privTypes × ComMsg w privTypes => Unit) Bool) :
    hideAdv (privPrims w).com B = 0 := by
  unfold hideAdv
  refine OracleGame.advantage_eq_zero_of_represent (hideGame (privPrims w).com false)
    (hideGame (privPrims w).com true) id ?_ ?_ (fun _ _ => rfl) B
  · simp [hideGame, privPrims, PMF.pure_map]
  · intro q s
    simp [OracleGame.oracleLaw, hideGame, privPrims, PMF.pure_map]

/-- On `privPrims 16`, 16-bit VOLE-ACT has simulation advantage zero against every adversary. -/
theorem priv_actSimAdv_eq_zero (rule : PairRule) (k : ℕ)
    (A : PrivAdversary 16 (voleActTypes privTypes) k) :
    actSimAdv (voleAct 16 .full (privPrims 16)) rule k A = 0 := by
  refine le_antisymm ?_ zero_le
  have h := actSimAdv_voleAct_le 16 .full (privPrims 16) rule k A
  rw [priv_zkAdv_eq_zero, priv_hideAdv_eq_zero, add_zero] at h
  exact h

/-- On `privPrims 16`, 16-bit VOLE-ACT achieves `P_CRED` advantage zero under `PairRule.joint` and
`PairRule.retire`, against every adversary. -/
theorem priv_pCredAdv_eq_zero (rule : PairRule) (hrule : rule ≠ .individual) (k : ℕ)
    (A : PrivAdversary 16 (voleActTypes privTypes) k) :
    pCredAdv (voleAct 16 .full (privPrims 16)) rule k A = 0 := by
  refine le_antisymm ?_ zero_le
  have h := pCredAdv_voleAct_u16_le (privPrims 16) rule hrule k A
  rw [priv_zkAdv_eq_zero, priv_hideAdv_eq_zero, priv_zkAdv_eq_zero, priv_hideAdv_eq_zero,
    add_zero, add_zero] at h
  exact h

/-- Sharpness of the `PairRule` hypothesis: on the very same 16-bit `privPrims 16` instance whose
`P_CRED` advantage is zero under `.joint` and `.retire`, dropping to `.individual` lets
`selectiveFailureAdv` link with advantage exactly one. -/
theorem priv_selective_failure_eq_one (c : U16) (k : ℕ) :
    pCredAdv (voleAct 16 .full (privPrims 16)) .individual (k + 2)
      (selectiveFailureAdv (voleAct 16 .full (privPrims 16)).toActScheme false () c k) = 1 :=
  selective_failure_links_voleAct (V := privTypes) (w := 16) (P := privPrims 16) .full
    (fun _ _ _ _ hσ => by
      simp only [privPrims, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hσ
      exact hσ)
    (fun _ _ _ _ _ _ _ => rfl) false () c k

/-- Concrete 16-bit witness for `selective_failure_links_invalid_voleAct` on `privPrims 16`:
delivering an explicit malformed update `(s, (), false)` (rejected signature `σ = false`) instead of
`none` links with `P_CRED` advantage `1` under `PairRule.individual` for every `s ≤ c.val`. -/
theorem priv_selective_failure_invalid_eq_one (c : U16) (s : ℕ) (hs : s ≤ c.val) (k : ℕ) :
    pCredAdv (voleAct 16 .full (privPrims 16)) .individual (k + 2)
      (selectiveFailureInvalidAdv (voleAct 16 .full (privPrims 16)).toActScheme
        false () c s (fun _ _ _ _ => pure (s, (), false)) k) = 1 :=
  selective_failure_links_invalid_voleAct (V := privTypes) (w := 16) (P := privPrims 16) .full
    (fun _ _ _ _ hσ => by
      simp only [privPrims, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hσ
      exact hσ)
    (fun _ _ _ _ _ _ _ => rfl) false () c s hs (fun _ _ _ _ => pure (s, (), false))
    (fun _ _ _ _ _ _ _ _ _ _ u hu => by
      simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hu
      subst hu
      simp [voleAct, privPrims]) k

/-- Carrier types for the two-key `P_CRED` issuer-key-check separation witness: `SPK`, `SSK`, `Sg`,
and `Pi` are `Bool`, so a malicious Moderator can tag a Client with a signature `false` under an
alternate key instead of the published key `true`. -/
abbrev twoKeyPrivTypes : VoleActTypes where
  CK := Unit
  Com := Unit
  Opn := Unit
  SPK := Bool
  SSK := Bool
  Sg := Bool
  CRS := Unit
  Trap := Unit
  Pi := Bool
  Ctx := Bool
  Chal := Unit
  Nf := Bool
  Salt := Unit

/-- Concrete primitives over `twoKeyPrivTypes`: constant (perfectly hiding) commitment, a two-key
signature (`keyGen` outputs `(true, true)`, `sign sk _ = sk`, `verify pk _ σ = decide (σ = pk)`),
and a proof system whose `prove` echoes `wt.sig`, `verify` checks `π = st.pk`, and `simProve`
outputs `st.pk`. On every *true* statement of `spendRel`, `wt.sig = st.pk`, so `zkAdv = 0` and
`hideAdv = 0`; on an unverified alternate-key witness (`wt.sig = false ≠ true = st.pk`), `prove`
leaks the alternate key and fails `verify` under `pk = true`. This is a **privacy-separation witness
only** (not unforgeable, binding, or sound; `keyGen` is constant `(true, true)`, so `false` is
outside `keyGen`'s support). -/
def twoKeyPrivPrims (w : ℕ) : VoleActPrims w twoKeyPrivTypes where
  com := { keyGen := pure (), com := fun _ _ _ => (), openGen := pure () }
  sig :=
    { keyGen := pure (true, true)
      sign := fun sk _ => pure sk
      verify := fun pk _ σ => decide (σ = pk) }
  nizk :=
    { setup := pure ()
      prove := fun _ _ wt => pure wt.sig
      verify := fun _ st π => decide (π = st.pk)
      simSetup := pure ((), ())
      simProve := fun _ _ st => pure st.pk }

/-- `twoKeyPrivPrims w` has a correct signature scheme. -/
theorem twoKey_sig_correct (w : ℕ) : (twoKeyPrivPrims w).sig.Correct := by
  rintro ⟨pk, sk⟩ hks _ σ hσ
  simp only [twoKeyPrivPrims, ProbComp.eval_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hks hσ
  simp [twoKeyPrivPrims, hks.1, hks.2, hσ]

/-- `twoKeyPrivPrims w` has a complete proof system on `spendRel w b (twoKeyPrivPrims w)`. -/
theorem twoKey_nizk_complete (w : ℕ) (b : Binding) :
    (twoKeyPrivPrims w).nizk.Complete (spendRel w b (twoKeyPrivPrims w)) := by
  intro _ _ st wt hrel π hπ
  have hsig : wt.sig = st.pk := of_decide_eq_true hrel.2.2.2.2.1
  simp only [twoKeyPrivPrims, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hπ
  simp [twoKeyPrivPrims, hπ, hsig]

/-- `twoKeyPrivPrims w` has zero multi-proof zero-knowledge advantage on `spendRel`. -/
theorem twoKey_zkAdv_eq_zero (w : ℕ) (b : Binding)
    (B : Unit → ProbOracleComp
      (fun _ : TrueStatement (spendRel w b (twoKeyPrivPrims w)) => Bool) Bool) :
    zkAdv (twoKeyPrivPrims w).nizk (spendRel w b (twoKeyPrivPrims w)) B = 0 := by
  unfold zkAdv
  refine OracleGame.advantage_eq_zero_of_represent
    (zkRealGame (twoKeyPrivPrims w).nizk (spendRel w b (twoKeyPrivPrims w)))
    (zkSimGame (twoKeyPrivPrims w).nizk (spendRel w b (twoKeyPrivPrims w)))
    (fun _ => ((), ())) ?_ ?_ (fun _ _ => rfl) B
  · simp [zkRealGame, zkSimGame, twoKeyPrivPrims, PMF.pure_map]
  · intro q _
    have hsig : q.val.2.sig = q.val.1.pk := of_decide_eq_true q.property.2.2.2.2.1
    simp [OracleGame.oracleLaw, zkRealGame, zkSimGame, twoKeyPrivPrims, PMF.pure_map, hsig]

/-- `twoKeyPrivPrims w` has zero multi-challenge commitment-hiding advantage. -/
theorem twoKey_hideAdv_eq_zero (w : ℕ)
    (B : Unit → ProbOracleComp
      (fun _ : ComMsg w twoKeyPrivTypes × ComMsg w twoKeyPrivTypes => Unit) Bool) :
    hideAdv (twoKeyPrivPrims w).com B = 0 := by
  unfold hideAdv
  refine OracleGame.advantage_eq_zero_of_represent (hideGame (twoKeyPrivPrims w).com false)
    (hideGame (twoKeyPrivPrims w).com true) id ?_ ?_ (fun _ _ => rfl) B
  · simp [hideGame, twoKeyPrivPrims, PMF.pure_map]
  · intro _ _
    simp [OracleGame.oracleLaw, hideGame, twoKeyPrivPrims, PMF.pure_map]

/-- **Positive side of the issuer-key-check separation:** with `voleAct`'s signature check in place,
`twoKeyPrivPrims 16` achieves `P_CRED` advantage `0` for every `rule ≠ .individual` and every
adversary. -/
theorem twoKey_pCredAdv_eq_zero (rule : PairRule) (hrule : rule ≠ .individual) (k : ℕ)
    (A : PrivAdversary 16 (voleActTypes twoKeyPrivTypes) k) :
    pCredAdv (voleAct 16 .full (twoKeyPrivPrims 16)) rule k A = 0 := by
  refine le_antisymm ?_ zero_le
  have h := pCredAdv_voleAct_u16_le (twoKeyPrivPrims 16) rule hrule k A
  rw [twoKey_zkAdv_eq_zero, twoKey_hideAdv_eq_zero, twoKey_zkAdv_eq_zero, twoKey_hideAdv_eq_zero,
    add_zero, add_zero] at h
  exact h

private theorem twoKey_noKeyCheck_aux (w : ℕ) (rule : PairRule) (c : Balance w) (s : ℕ)
    (hs : s ≤ c.val) (k : ℕ) :
    pCredAdv (voleActNoKeyCheck w .full (twoKeyPrivPrims w)) rule (k + 2)
      (noKeyCheckAdv (voleActNoKeyCheck w .full (twoKeyPrivPrims w)).toActScheme
        false () c s (fun _ _ _ _ => pure ((), false))
        (fun pp _ sk pres =>
          ((voleAct w .full (twoKeyPrivPrims w)).verify pp sk false () pres).isSome) k) = 1 := by
  have hslt : s < 2 ^ w := lt_of_le_of_lt hs c.isLt
  have hbal : 0 + c.val < 2 ^ w := by simpa only [Nat.zero_add] using c.isLt
  have hclt : 0 + c.val - s < 2 ^ w := by have := c.isLt; omega
  have hpres : ∀ (pp : Unit × Unit) (ist : VIssueState twoKeyPrivTypes) (salt : Unit) (tag : Bool)
      (op : Option (VPresState twoKeyPrivTypes × VPres twoKeyPrivTypes)),
      op ∈ (ProbComp.eval ((voleActNoKeyCheck w .full (twoKeyPrivPrims w)).present pp true false ()
        ⟨ist.nf, 0, ist.opn, ist.com, salt, true, c.val, tag⟩ s)).support →
      ∃ ps pres, op = some (ps, pres) ∧
        ((voleAct w .full (twoKeyPrivPrims w)).verify pp (true, true) false () pres).isSome =
          tag := by
    intro pp ist salt tag op hop
    have hok : credOpens w .full (twoKeyPrivPrims w) pp.1 false
          ⟨ist.nf, 0, ist.opn, ist.com, salt, true, c.val, tag⟩ ∧
        credOkNoKey w ⟨ist.nf, 0, ist.opn, ist.com, salt, true, c.val, tag⟩ s :=
      ⟨⟨Nat.two_pow_pos w, rfl⟩, Nat.two_pow_pos w, c.isLt, hslt, fun _ => rfl,
        by dsimp only; omega, hclt⟩
    simp only [voleActNoKeyCheck, dite_eq_left hok] at hop
    simp only [twoKeyPrivPrims, spendWit, pure_bind, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hop
    obtain ⟨nf', -, rfl⟩ := hop
    refine ⟨_, _, rfl, ?_⟩
    cases tag with
    | true => simp [voleAct, twoKeyPrivPrims, hslt]
    | false => simp [voleAct, twoKeyPrivPrims]
  refine noKeyCheck_links (voleActNoKeyCheck w .full (twoKeyPrivPrims w)) rule false () c s hs
    (fun _ _ _ _ => pure ((), false))
    (fun pp _ sk pres =>
      ((voleAct w .full (twoKeyPrivPrims w)).verify pp sk false () pres).isSome) ?_ ?_ k
  · intro pp _ pk sk hks ist req _ o ho
    simp only [voleActNoKeyCheck, voleAct, twoKeyPrivPrims, pure_bind,
      ProbComp.eval_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hks
    obtain ⟨rfl, rfl⟩ := hks
    simp only [voleActNoKeyCheck, voleAct, twoKeyPrivPrims, pure_bind, ProbComp.eval_bind,
      ProbComp.eval_pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at ho
    obtain ⟨salt, -, rfl⟩ := ho
    refine ⟨(salt, true), ⟨ist.nf, 0, ist.opn, ist.com, salt, true, c.val, true⟩, rfl, rfl, ?_,
      hpres pp ist salt true⟩
    simp only [voleActNoKeyCheck, voleAct, dite_eq_left hbal]
    exact Fin.ext (Nat.zero_add c.val)
  · intro pp _ pk sk hks ist req _ resp hresp
    simp only [voleActNoKeyCheck, voleAct, twoKeyPrivPrims, pure_bind,
      ProbComp.eval_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hks
    obtain ⟨rfl, rfl⟩ := hks
    simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hresp
    subst hresp
    refine ⟨⟨ist.nf, 0, ist.opn, ist.com, (), true, c.val, false⟩, rfl, ?_,
      hpres pp ist () false⟩
    simp only [voleActNoKeyCheck, voleAct, dite_eq_left hbal]
    exact Fin.ext (Nat.zero_add c.val)

/-- **Negative side of the issuer-key-check separation (`P_CRED` without key check):** on the very
same `twoKeyPrivPrims 16`, dropping `P.sig.verify pk` (`voleActNoKeyCheck`) lets the 5-query
`noKeyCheckAdv` (signing Client `1`'s response under the alternate key `false` and testing with
`voleAct.verify` under `pk = true`) win with `P_CRED` advantage `1` for **every** `PairRule`,
including `.retire` and `.joint`. Paired with `twoKey_pCredAdv_eq_zero`, this gives a `0`-vs-`1`
separation for every `rule ≠ .individual` (while advantage `1` here holds for every `PairRule`).
Note that `voleActNoKeyCheck` retains `P.sig.verify pk` in `finalizeUpdate`, dropping the check in
`finalizeIssue` alone would be caught by `credOk` in `present`, and the attack tags under one
claimed `pk` (`true`), not `pk₀ ≠ pk₁` (which `presentPair` forbids). -/
theorem twoKey_noKeyCheck_pCredAdv_eq_one (rule : PairRule) (c : U16) (s : ℕ) (hs : s ≤ c.val)
    (k : ℕ) :
    pCredAdv (voleActNoKeyCheck 16 .full (twoKeyPrivPrims 16)) rule (k + 2)
      (noKeyCheckAdv (voleActNoKeyCheck 16 .full (twoKeyPrivPrims 16)).toActScheme
        false () c s (fun _ _ _ _ => pure ((), false))
        (fun pp _ sk pres =>
          ((voleAct 16 .full (twoKeyPrivPrims 16)).verify pp sk false () pres).isSome) k) = 1 :=
  twoKey_noKeyCheck_aux 16 rule c s hs k

end Witness

end MoleSpec.Credential
