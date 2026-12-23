module

public import MoleSpec.Credential.Discharge
import CslibFrontier.Tactic.SuppCases

/-!
# Why VOLE-ACT needs each of its bindings

VOLE-ACT as a Credential scheme (`MoleSpec.Credential.voleAct`) enforces three bindings that
`MoleSpec.Credential.Binding` can switch off one at a time: the tag the Moderator signs binds the
flag `is_init`; the commitment and the tag bind the credential context; and the amounts of a
presentation add up over the integers, with the change in range. This module shows that each of
the three is needed. For each binding it gives an explicit adversary against the scheme without
it, and proves that the adversary wins the corresponding game with probability exactly one. The
only assumptions are that the primitives are correct: honest signatures verify, and honest proofs
of true statements verify.

* Without the `is_init` binding (`noInit`), a tag signed at initial issuance is also the tag of
  an update. The adversary asks for an initial Credential of balance zero on a commitment to the
  credit one, and presents it as a replacement Credential that carries a refund of zero. One
  credit is spent in a context in which none was granted or refunded, so credit conservation
  fails.
* Without the context binding (`noCtx`), neither the commitment nor the tag names the credential
  context. The adversary obtains a Credential of balance one in one context and presents it in
  another, in which nothing was granted, so credit conservation fails there.
* Without the range binding (`noRange`), the amounts of a presentation are compared only modulo
  `2 ^ w`. The adversary takes the Credential of an honest Client, whose balance is zero, and
  presents it for one credit with the change `2 ^ w - 1`. The Moderator accepts a positive spend
  under the nullifier of a revoked Credential, so revocation does not stick.

## Main definitions

* `MoleSpec.Credential.noInit`, `MoleSpec.Credential.noCtx`, `MoleSpec.Credential.noRange`: the
  three weakened sets of bindings.
* `MoleSpec.Credential.noInitAttack`, `MoleSpec.Credential.noCtxAttack`,
  `MoleSpec.Credential.noRangeAttack`: the three adversaries.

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
  `MoleSpec.Credential.isQueryBounded_noRangeConsAttack`: the attacks make two, two, three, three
  and two queries.
* `MoleSpec.Credential.Witness`: concrete 16-bit (`U16`) consistency witnesses discharging every
  typeclass and correctness hypothesis of the positive bounds and the probability-one attacks.
  `Witness.soundPrims` is perfectly binding and perfectly knowledge-sound (`crsAdvantage = 0`,
  `ksAdv = 0`, `bindAdv = 0`), with a trivial correct signature (an inhabitation witness, not
  EUF-CMA-secure, since a deterministic public-key verifier cannot be information-theoretically
  unforgeable against unbounded forgers). `Witness.privPrims` is perfectly hiding and perfectly
  zero-knowledge (`pCredAdv = 0` under `.joint` and `.retire`, while `pCredAdv = 1` under
  `.individual`).
-/

@[expose] public section

namespace MoleSpec.Credential

open Cslib Cslib.Crypto Cslib.Probability Cslib.Crypto.Protocols

/-! ### Running a program step by step -/

section Steps

variable {Query σ α β : Type} {spec : Query → Type}

/-- A property holds for every outcome of a sequenced program if, from every state the first
part can reach, it holds for every outcome of the continuation. -/
private theorem forall_mem_support_runState_bind {A : ProbOracleComp spec α}
    {next : α → ProbOracleComp spec β} {O : (q : Query) → StateT σ ProbComp (spec q)} {s : σ}
    {Q : β × σ → Prop}
    (h : ∀ a s', (a, s') ∈ (ProbComp.eval ((A.runState O).run s)).support →
      ∀ z ∈ (ProbComp.eval (((next a).runState O).run s')).support, Q z) :
    ∀ z ∈ (ProbComp.eval (((A >>= next).runState O).run s)).support, Q z := by
  intro z hz
  rw [ProbOracleComp.runState_bind, StateT.run_bind, ProbComp.eval_bind,
    PMF.mem_support_bind_iff] at hz
  obtain ⟨⟨a, s'⟩, ha, hz⟩ := hz
  exact h a s' ha z hz

/-- A private sample returns a possible value and keeps the state. -/
private theorem mem_support_runState_sample {p : ProbComp α}
    {O : (q : Query) → StateT σ ProbComp (spec q)} {s s' : σ} {a : α}
    (h : (a, s') ∈ (ProbComp.eval (((ProbOracleComp.sample (spec := spec) p).runState O).run
      s)).support) : a ∈ (ProbComp.eval p).support ∧ s' = s := by
  rw [ProbOracleComp.runState_sample, StateT.run_lift] at h
  supp_cases h with ⟨a', ha, rfl, rfl⟩
  exact ⟨ha, rfl⟩

/-- Returning a value keeps the state. -/
private theorem mem_support_runState_pure {a : α} {O : (q : Query) → StateT σ ProbComp (spec q)}
    {s : σ} {z : α × σ}
    (h : z ∈ (ProbComp.eval (((pure a : ProbOracleComp spec α).runState O).run s)).support) :
    z = (a, s) := by
  rwa [ProbOracleComp.runState_pure, StateT.run_pure, ProbComp.eval_pure,
    PMF.mem_support_pure_iff] at h

/-- A private sample before a program keeps its query budget. -/
private theorem isQueryBounded_sample_bind {p : ProbComp α} {next : α → ProbOracleComp spec β}
    {n : ℕ} (h : ∀ a, (next a).IsQueryBounded n) :
    (ProbOracleComp.sample p >>= next).IsQueryBounded n := by
  simpa only [Nat.zero_add] using (ProbOracleComp.IsQueryBounded.sample p).bind h

/-- A query before a program adds one to its query budget. -/
private theorem isQueryBounded_query_bind {q : Query} {next : spec q → ProbOracleComp spec β}
    {n : ℕ} (h : ∀ r, (next r).IsQueryBounded n) :
    (ProbOracleComp.query q >>= next).IsQueryBounded (n + 1) := by
  rw [Nat.add_comm]
  exact (ProbOracleComp.IsQueryBounded.query q).bind h

end Steps

section Ablations

variable {V : VoleActTypes} [Inhabited V.Ctx] [DecidableEq V.Com] [Fintype V.Nf] [Inhabited V.Nf]
  [Fintype V.Salt] [Nonempty V.Salt] [DecidableEq V.Ctx] [DecidableEq V.Nf] [Inhabited V.Opn]

/-! ### The Moderator of VOLE-ACT, one operation at a time -/

omit [Inhabited V.Opn] in
/-- An initial issuance of VOLE-ACT answers with a salt and a signature on the tag of the
request, with `is_init` set and the granted balance, and records the grant. -/
private theorem modOracle_issue_voleAct (w : ℕ) (b : Binding) (P : VoleActPrims V)
    (pp : V.CK × V.CRS) {st st' : ModState (voleActTypes V)} {ctx : V.Ctx} {c : Balance w}
    {req : V.Com} {r : Option (V.Salt × V.Sg)}
    (h : (r, st') ∈ (ProbComp.eval
      ((modOracle (voleAct w b P).toActScheme pp (.issue ctx c req)).run st)).support) :
    ∃ salt σ, σ ∈ (ProbComp.eval
        (P.sig.sign st.sk.2 (tagMsg b req salt true ctx c.val))).support ∧
      r = some (salt, σ) ∧ st' = { st with ledger := st.ledger.grant ctx c.val } := by
  simp only [modOracle, voleAct, StateT.run] at h
  supp_cases h with ⟨o, ⟨salt, σ, hσ, rfl⟩, h⟩
  supp_cases h with ⟨rfl, rfl⟩
  exact ⟨salt, σ, hσ, rfl, rfl⟩

omit [Inhabited V.Opn] in
/-- The Moderator of VOLE-ACT accepts a presentation whose proof verifies, whose amount is the
one the challenge asks for, and whose nullifier is fresh, and records it. -/
private theorem modOracle_spend_voleAct (w : ℕ) (b : Binding) (P : VoleActPrims V)
    (pp : V.CK × V.CRS) {st st' : ModState (voleActTypes V)} {ctx : V.Ctx} {chal : V.Chal}
    {s : ℕ} {nf : V.Nf} {c' : V.Com} {π : V.Pi} {r : Option (V.Nf × ℕ)}
    (hverify : P.nizk.verify pp.2 ⟨pp.1, st.sk.1, ctx, chal, nf, s, c'⟩ π = true)
    (hfresh : (ctx, nf) ∉ st.ledger.seen)
    (h : (r, st') ∈ (ProbComp.eval
      ((modOracle (voleAct w b P).toActScheme pp (.spend ctx chal s (nf, s, c', π))).run
        st)).support) :
    st' = { st with ledger := st.ledger.accept ctx nf s (nf, s, c', π) } := by
  simp only [modOracle, voleAct, StateT.run, hverify, ite_true, hfresh, not_false_eq_true,
    and_self] at h
  supp_cases h with ⟨-, rfl⟩
  rfl

/-! ### Without the `is_init` binding -/

/-- VOLE-ACT without the `is_init` binding: the tag does not say whether it was signed at an
initial issuance or at an update. -/
def noInit : Binding := ⟨false, true, true⟩

/-- **The attack on VOLE-ACT without the `is_init` binding.** The adversary commits to the credit
one instead of zero and asks for an initial Credential of balance zero. It then presents the
result for one credit, as a Credential that is not an initial one and carries a refund of zero,
and names the context. -/
def noInitAttack (w : ℕ) (P : VoleActPrims V) (ctx : V.Ctx) (chal : V.Chal) :
    ConsAdversary w (voleActTypes V) := fun pp pk => do
  let req := P.com.com pp.1 (comMsg noInit default ctx 1) default
  let resp ← ProbOracleComp.query
    (ModQuery.issue (w := w) (T := voleActTypes V) ctx ⟨0, Nat.two_pow_pos w⟩ req)
  match resp with
  | none => pure ctx
  | some (salt, σ) => do
    let stmt : SpendStmt V :=
      ⟨pp.1, pk, ctx, chal, default, 1, P.com.com pp.1 (comMsg noInit default ctx 0) default⟩
    let π ← ProbOracleComp.sample
      (P.nizk.prove pp.2 stmt ⟨1, default, salt, false, 0, σ, default, 0, default⟩)
    let _ ← ProbOracleComp.query
      (ModQuery.spend (w := w) (T := voleActTypes V) ctx chal 1 (default, 1, stmt.com', π))
    pure ctx

omit [DecidableEq V.Com] [Fintype V.Nf] [Fintype V.Salt] [Nonempty V.Salt] [DecidableEq V.Ctx]
  [DecidableEq V.Nf] in
/-- The attack on VOLE-ACT without the `is_init` binding makes two queries. -/
theorem isQueryBounded_noInitAttack (w : ℕ) (P : VoleActPrims V) (ctx : V.Ctx) (chal : V.Chal)
    (pp : V.CK × V.CRS) (pk : V.SPK) : (noInitAttack w P ctx chal pp pk).IsQueryBounded 2 := by
  unfold noInitAttack
  refine isQueryBounded_query_bind (n := 1) fun r => ?_
  rcases r with _ | ⟨salt, σ⟩
  · exact .pure ctx 1
  refine isQueryBounded_sample_bind fun π => ?_
  refine isQueryBounded_query_bind (n := 0) fun _ => ?_
  exact .pure ctx 0

omit [DecidableEq V.Com] [Fintype V.Nf] [Fintype V.Salt] [Nonempty V.Salt] [DecidableEq V.Ctx]
  [DecidableEq V.Nf] in
/-- Without the `is_init` binding, a signature on the tag of an initial issuance of balance zero
on a commitment to the credit one is a witness for a presentation of one credit: the relation
holds with `is_init` unset, credit one and refund zero. -/
private theorem spendRel_noInit (w : ℕ) (P : VoleActPrims V) {ck : V.CK} {pk : V.SPK}
    {ctx : V.Ctx} (chal : V.Chal) {salt : V.Salt} {σ : V.Sg}
    (hσ : P.sig.verify pk
      (tagMsg noInit (P.com.com ck (comMsg noInit default ctx 1) default) salt true ctx 0) σ =
        true) :
    spendRel w noInit P ⟨1, default, salt, false, 0, σ, default, 0, default⟩
      ⟨ck, pk, ctx, chal, default, 1, P.com.com ck (comMsg noInit default ctx 0) default⟩ :=
  ⟨hσ, rfl, fun h => Bool.noConfusion h, rfl, Nat.two_pow_pos w⟩

/-- Every run of the attack against the Moderator of VOLE-ACT without the `is_init` binding ends
with books in which credit is not conserved in the context the attack names. -/
private theorem noInitAttack_outcome {w : ℕ} {P : VoleActPrims V} (hsig : P.sig.Correct)
    (hzk : P.nizk.Complete (spendRel w noInit P)) (ctx : V.Ctx) (chal : V.Chal) (ck : V.CK)
    {crs : V.CRS} (hcrs : crs ∈ (ProbComp.eval P.nizk.setup).support) {keys : V.SPK × V.SSK}
    (hkeys : keys ∈ (ProbComp.eval P.sig.keyGen).support) :
    ∀ z ∈ (ProbComp.eval (((noInitAttack w P ctx chal (ck, crs) keys.1).runState
        (modOracle (voleAct w noInit P).toActScheme (ck, crs))).run
          ⟨(keys.1, keys.2), Ledger.empty⟩)).support, ¬z.2.ledger.Conserved z.1 := by
  unfold noInitAttack
  -- The Moderator signs the tag of an initial issuance of balance zero and grants nothing.
  refine forall_mem_support_runState_bind fun r s h => ?_
  rw [ProbOracleComp.runState_query] at h
  obtain ⟨salt, σ, hσ, rfl, rfl⟩ := modOracle_issue_voleAct w noInit P (ck, crs) h
  have hverify := hsig keys hkeys _ σ hσ
  dsimp only
  -- The proof of the presentation is an honest proof of a true statement, so it verifies.
  refine forall_mem_support_runState_bind fun π s h => ?_
  obtain ⟨hπ, rfl⟩ := mem_support_runState_sample h
  have haccept := hzk crs hcrs _ _ (spendRel_noInit w P chal hverify) π hπ
  -- The Moderator accepts the presentation and records one credit spent.
  refine forall_mem_support_runState_bind fun r s h => ?_
  rw [ProbOracleComp.runState_query] at h
  have hs := modOracle_spend_voleAct w noInit P (ck, crs) haccept List.not_mem_nil h
  subst hs
  -- One credit is spent in the context, none was granted and none refunded.
  intro z hz
  rw [mem_support_runState_pure hz]
  simp only [Ledger.Conserved, Ledger.accept, Ledger.grant, Ledger.empty, add_zero,
    Function.update_eq_self, zero_add, Function.update_self, nonpos_iff_eq_zero, one_ne_zero,
    not_false_eq_true]

/-- **VOLE-ACT needs the `is_init` binding.** If the tag does not bind the flag `is_init`, the
adversary `noInitAttack` breaks credit conservation with probability one: it has a presentation
of one credit accepted in a context in which the Moderator granted and refunded nothing. -/
theorem noInit_breaks_conservation {w : ℕ} {P : VoleActPrims V} (hsig : P.sig.Correct)
    (hzk : P.nizk.Complete (spendRel w noInit P)) (ctx : V.Ctx) (chal : V.Chal) :
    actConservationAdv (voleAct w noInit P).toActScheme (noInitAttack w P ctx chal) = 1 := by
  refine pr_eq_one_of_forall_mem_support fun o ho => ?_
  unfold consExperiment OracleGame.run at ho
  supp_cases ho with ⟨pp, hpp, ps, hps, z, hz, rfl⟩
  -- The public parameters are a commitment key and an honest reference string, and the
  -- Moderator's key pair is an honest one.
  simp only [voleAct] at hpp
  supp_cases hpp with ⟨ck, -, crs, hcrs, rfl⟩
  simp only [consGame, voleAct] at hps
  supp_cases hps with ⟨_, ⟨keys, hkeys, rfl⟩, rfl⟩
  have hout := noInitAttack_outcome hsig hzk ctx chal ck hcrs hkeys z hz
  simpa only [consGame, Bool.not_eq_true', decide_eq_false_iff_not] using hout

/-! ### Without the context binding -/

/-- VOLE-ACT without the context binding: neither the commitment nor the tag names the
credential context. -/
def noCtx : Binding := ⟨true, false, true⟩

/-- **The attack on VOLE-ACT without the context binding.** The adversary asks for a Credential
of balance one in the context `ctx₁`, as an honest Client would. It then presents it for one
credit in the context `ctx₂`, and names `ctx₂`. -/
def noCtxAttack (w : ℕ) (P : VoleActPrims V) (hw : 1 < 2 ^ w) (ctx₁ ctx₂ : V.Ctx)
    (chal : V.Chal) : ConsAdversary w (voleActTypes V) := fun pp pk => do
  let req := P.com.com pp.1 (comMsg noCtx default ctx₁ 0) default
  let resp ← ProbOracleComp.query
    (ModQuery.issue (w := w) (T := voleActTypes V) ctx₁ ⟨1, hw⟩ req)
  match resp with
  | none => pure ctx₂
  | some (salt, σ) => do
    let stmt : SpendStmt V :=
      ⟨pp.1, pk, ctx₂, chal, default, 1, P.com.com pp.1 (comMsg noCtx default ctx₂ 0) default⟩
    let π ← ProbOracleComp.sample
      (P.nizk.prove pp.2 stmt ⟨0, default, salt, true, 1, σ, default, 0, default⟩)
    let _ ← ProbOracleComp.query
      (ModQuery.spend (w := w) (T := voleActTypes V) ctx₂ chal 1 (default, 1, stmt.com', π))
    pure ctx₂

omit [DecidableEq V.Com] [Fintype V.Nf] [Fintype V.Salt] [Nonempty V.Salt] [DecidableEq V.Ctx]
  [DecidableEq V.Nf] in
/-- The attack on VOLE-ACT without the context binding makes two queries. -/
theorem isQueryBounded_noCtxAttack (w : ℕ) (P : VoleActPrims V) (hw : 1 < 2 ^ w)
    (ctx₁ ctx₂ : V.Ctx) (chal : V.Chal) (pp : V.CK × V.CRS) (pk : V.SPK) :
    (noCtxAttack w P hw ctx₁ ctx₂ chal pp pk).IsQueryBounded 2 := by
  unfold noCtxAttack
  refine isQueryBounded_query_bind (n := 1) fun r => ?_
  rcases r with _ | ⟨salt, σ⟩
  · exact .pure ctx₂ 1
  refine isQueryBounded_sample_bind fun π => ?_
  refine isQueryBounded_query_bind (n := 0) fun _ => ?_
  exact .pure ctx₂ 0

omit [DecidableEq V.Com] [Fintype V.Nf] [Fintype V.Salt] [Nonempty V.Salt] [DecidableEq V.Ctx]
  [DecidableEq V.Nf] in
/-- Without the context binding, a signature on the tag of an initial issuance of balance one in
the context `ctx₁` is a witness for a presentation of one credit in any context `ctx₂`: the
commitment and the tag are the same in both. -/
private theorem spendRel_noCtx (w : ℕ) (P : VoleActPrims V) {ck : V.CK} {pk : V.SPK}
    {ctx₁ : V.Ctx} (ctx₂ : V.Ctx) (chal : V.Chal) {salt : V.Salt} {σ : V.Sg}
    (hσ : P.sig.verify pk
      (tagMsg noCtx (P.com.com ck (comMsg noCtx default ctx₁ 0) default) salt true ctx₁ 1) σ =
        true) :
    spendRel w noCtx P ⟨0, default, salt, true, 1, σ, default, 0, default⟩
      ⟨ck, pk, ctx₂, chal, default, 1, P.com.com ck (comMsg noCtx default ctx₂ 0) default⟩ :=
  ⟨hσ, rfl, fun _ => rfl, rfl, Nat.two_pow_pos w⟩

/-- Every run of the attack against the Moderator of VOLE-ACT without the context binding ends
with books in which credit is not conserved in the second context. -/
private theorem noCtxAttack_outcome {w : ℕ} {P : VoleActPrims V} (hsig : P.sig.Correct)
    (hzk : P.nizk.Complete (spendRel w noCtx P)) (hw : 1 < 2 ^ w) {ctx₁ ctx₂ : V.Ctx}
    (hne : ctx₁ ≠ ctx₂) (chal : V.Chal) (ck : V.CK) {crs : V.CRS}
    (hcrs : crs ∈ (ProbComp.eval P.nizk.setup).support) {keys : V.SPK × V.SSK}
    (hkeys : keys ∈ (ProbComp.eval P.sig.keyGen).support) :
    ∀ z ∈ (ProbComp.eval (((noCtxAttack w P hw ctx₁ ctx₂ chal (ck, crs) keys.1).runState
        (modOracle (voleAct w noCtx P).toActScheme (ck, crs))).run
          ⟨(keys.1, keys.2), Ledger.empty⟩)).support, ¬z.2.ledger.Conserved z.1 := by
  unfold noCtxAttack
  -- The Moderator signs the tag of an initial issuance of balance one, and grants one credit in
  -- the first context.
  refine forall_mem_support_runState_bind fun r s h => ?_
  rw [ProbOracleComp.runState_query] at h
  obtain ⟨salt, σ, hσ, rfl, rfl⟩ := modOracle_issue_voleAct w noCtx P (ck, crs) h
  have hverify := hsig keys hkeys _ σ hσ
  dsimp only
  -- The proof of the presentation in the second context is an honest proof of a true statement,
  -- so it verifies.
  refine forall_mem_support_runState_bind fun π s h => ?_
  obtain ⟨hπ, rfl⟩ := mem_support_runState_sample h
  have haccept := hzk crs hcrs _ _ (spendRel_noCtx w P ctx₂ chal hverify) π hπ
  -- The Moderator accepts the presentation and records one credit spent in the second context.
  refine forall_mem_support_runState_bind fun r s h => ?_
  rw [ProbOracleComp.runState_query] at h
  have hs := modOracle_spend_voleAct w noCtx P (ck, crs) haccept List.not_mem_nil h
  subst hs
  -- One credit is spent in the second context, where none was granted and none refunded.
  intro z hz
  rw [mem_support_runState_pure hz]
  simp only [Ledger.Conserved, Ledger.accept, Ledger.grant, Ledger.empty, zero_add,
    Function.update_self, Function.update_of_ne hne.symm, add_zero, nonpos_iff_eq_zero,
    one_ne_zero, not_false_eq_true]

/-- **VOLE-ACT needs the context binding.** If neither the commitment nor the tag binds the
credential context, the adversary `noCtxAttack` breaks credit conservation with probability one:
a Credential of balance one issued in the context `ctx₁` is accepted for one credit in a
different context `ctx₂`, in which the Moderator granted and refunded nothing. -/
theorem noCtx_breaks_conservation {w : ℕ} {P : VoleActPrims V} (hsig : P.sig.Correct)
    (hzk : P.nizk.Complete (spendRel w noCtx P)) (hw : 1 < 2 ^ w) {ctx₁ ctx₂ : V.Ctx}
    (hne : ctx₁ ≠ ctx₂) (chal : V.Chal) :
    actConservationAdv (voleAct w noCtx P).toActScheme (noCtxAttack w P hw ctx₁ ctx₂ chal) =
      1 := by
  refine pr_eq_one_of_forall_mem_support fun o ho => ?_
  unfold consExperiment OracleGame.run at ho
  supp_cases ho with ⟨pp, hpp, ps, hps, z, hz, rfl⟩
  -- The public parameters are a commitment key and an honest reference string, and the
  -- Moderator's key pair is an honest one.
  simp only [voleAct] at hpp
  supp_cases hpp with ⟨ck, -, crs, hcrs, rfl⟩
  simp only [consGame, voleAct] at hps
  supp_cases hps with ⟨_, ⟨keys, hkeys, rfl⟩, rfl⟩
  have hout := noCtxAttack_outcome hsig hzk hw hne chal ck hcrs hkeys z hz
  simpa only [consGame, Bool.not_eq_true', decide_eq_false_iff_not] using hout

/-! ### Without the range binding -/

omit [Inhabited V.Opn] in
/-- An honest issuance of VOLE-ACT under an honest key pair: the Client holds an initial
Credential with a fresh nullifier and credit zero, whose tag carries the granted balance and a
signature that verifies, and the game records it with that balance. -/
private theorem honestOracle_issue_voleAct (w : ℕ) (b : Binding) {P : VoleActPrims V}
    (hsig : P.sig.Correct) (pp : V.CK × V.CRS) {st st' : HonestState (voleActTypes V)}
    {ctx : V.Ctx} {c : Balance w} {r : Option (V.Com × V.Salt × V.Sg)}
    (hkeys : (st.pk, st.sk.2) ∈ (ProbComp.eval P.sig.keyGen).support)
    (h : (r, st') ∈ (ProbComp.eval
      ((honestOracle (voleAct w b P).toActScheme pp (.issue ctx c)).run st)).support) :
    ∃ nf o salt σ,
      P.sig.verify st.pk
        (tagMsg b (P.com.com pp.1 (comMsg b nf ctx 0) o) salt true ctx c.val) σ = true ∧
      st' = { st with
        clients := st.clients ++
          [some (ctx, ⟨nf, 0, o, P.com.com pp.1 (comMsg b nf ctx 0) o, salt, true, c.val, σ⟩)]
        notes := ⟨ctx, nf, c.val⟩ :: st.notes } := by
  simp only [honestOracle, HonestState.addNote, voleAct, StateT.run] at h
  supp_cases h with ⟨_, ⟨nf, o, -, rfl⟩, _, ⟨salt, σ, hσ, rfl⟩, h⟩
  have hverify := hsig (st.pk, st.sk.2) hkeys _ σ hσ
  simp only [hverify, ite_true, Nat.zero_add, Fin.is_lt, dite_true] at h
  supp_cases h with ⟨rfl, rfl⟩
  exact ⟨nf, o, salt, σ, hverify, rfl⟩

omit [Inhabited V.Ctx] [DecidableEq V.Com] [Fintype V.Nf] [Inhabited V.Nf] [Fintype V.Salt]
  [Nonempty V.Salt] [Inhabited V.Opn] in
/-- Taking the Credential of an honest Client that holds one returns it and changes nothing. -/
private theorem honestOracle_reveal {w : ℕ} (S : ActScheme w (voleActTypes V))
    (pp : V.CK × V.CRS) {st st' : HonestState (voleActTypes V)} {i : ℕ} {ctx : V.Ctx}
    {cred : VCred V} {r : Option (VCred V)} (hi : st.clients[i]? = some (some (ctx, cred)))
    (h : (r, st') ∈ (ProbComp.eval ((honestOracle S pp (.reveal i)).run st)).support) :
    r = some cred ∧ st' = st := by
  simp only [honestOracle, StateT.run, hi] at h
  supp_cases h with ⟨rfl, rfl⟩
  exact ⟨rfl, rfl⟩

omit [Inhabited V.Opn] in
/-- The Moderator of VOLE-ACT accepts a submitted presentation whose proof verifies, whose
amount is the one the challenge asks for, and whose nullifier is fresh, and records it. -/
private theorem honestOracle_submit_voleAct (w : ℕ) (b : Binding) (P : VoleActPrims V)
    (pp : V.CK × V.CRS) {st st' : HonestState (voleActTypes V)} {ctx : V.Ctx} {chal : V.Chal}
    {s : ℕ} {nf : V.Nf} {c' : V.Com} {π : V.Pi} {r : Bool}
    (hverify : P.nizk.verify pp.2 ⟨pp.1, st.sk.1, ctx, chal, nf, s, c'⟩ π = true)
    (hfresh : (ctx, nf) ∉ st.seen)
    (h : (r, st') ∈ (ProbComp.eval
      ((honestOracle (voleAct w b P).toActScheme pp (.submit ctx chal s (nf, s, c', π))).run
        st)).support) :
    st' = { st with seen := (ctx, nf) :: st.seen, accepted := (ctx, nf, s) :: st.accepted } := by
  simp only [honestOracle, voleAct, StateT.run, hverify, ite_true, hfresh, not_false_eq_true,
    and_self] at h
  supp_cases h with ⟨-, rfl⟩
  rfl

/-- VOLE-ACT without the range binding: the amounts of a presentation are compared only modulo
`2 ^ w`, and the change is not checked to be in range. -/
def noRange : Binding := ⟨true, true, false⟩

/-- **The attack on VOLE-ACT without the range binding.** An honest Client receives a Credential
of balance zero, and the adversary takes it. The adversary then presents it for one credit,
committing to the change `2 ^ w - 1`, so that the amounts add up modulo `2 ^ w`. -/
def noRangeAttack (w : ℕ) (P : VoleActPrims V) (ctx : V.Ctx) (chal : V.Chal) :
    HonestAdversary w (voleActTypes V) := fun pp pk => do
  let _ ← ProbOracleComp.query
    (HonestQuery.issue (w := w) (T := voleActTypes V) ctx ⟨0, Nat.two_pow_pos w⟩)
  let some cred ← ProbOracleComp.query (HonestQuery.reveal (w := w) (T := voleActTypes V) 0)
    | pure ()
  let stmt : SpendStmt V :=
    ⟨pp.1, pk, ctx, chal, cred.nf, 1,
      P.com.com pp.1 (comMsg noRange default ctx (2 ^ w - 1)) default⟩
  let π ← ProbOracleComp.sample
    (P.nizk.prove pp.2 stmt
      ⟨cred.t, cred.opn, cred.salt, cred.isInit, cred.x, cred.sig, default, 2 ^ w - 1, default⟩)
  let _ ← ProbOracleComp.query
    (HonestQuery.submit (w := w) (T := voleActTypes V) ctx chal 1 (cred.nf, 1, stmt.com', π))
  pure ()

omit [DecidableEq V.Com] [Fintype V.Nf] [Fintype V.Salt] [Nonempty V.Salt] [DecidableEq V.Ctx]
  [DecidableEq V.Nf] in
/-- The attack on VOLE-ACT without the range binding makes three queries. -/
theorem isQueryBounded_noRangeAttack (w : ℕ) (P : VoleActPrims V) (ctx : V.Ctx) (chal : V.Chal)
    (pp : V.CK × V.CRS) (pk : V.SPK) : (noRangeAttack w P ctx chal pp pk).IsQueryBounded 3 := by
  unfold noRangeAttack
  refine isQueryBounded_query_bind (n := 2) fun _ => ?_
  refine isQueryBounded_query_bind (n := 1) fun r => ?_
  rcases r with _ | cred
  · exact .pure () 1
  refine isQueryBounded_sample_bind fun π => ?_
  refine isQueryBounded_query_bind (n := 0) fun _ => ?_
  exact .pure () 0

omit [DecidableEq V.Com] [Fintype V.Nf] [Fintype V.Salt] [Nonempty V.Salt] [DecidableEq V.Ctx]
  [DecidableEq V.Nf] in
/-- Without the range binding, an initial Credential of balance zero is a witness for a
presentation of one credit with the change `2 ^ w - 1`: the amounts `0 + 0` and `2 ^ w - 1 + 1`
agree modulo `2 ^ w`. -/
private theorem spendRel_noRange (w : ℕ) (P : VoleActPrims V) {ck : V.CK} {pk : V.SPK}
    {ctx : V.Ctx} (chal : V.Chal) {nf : V.Nf} {o : V.Opn} {salt : V.Salt} {σ : V.Sg}
    (hσ : P.sig.verify pk
      (tagMsg noRange (P.com.com ck (comMsg noRange nf ctx 0) o) salt true ctx 0) σ = true) :
    spendRel w noRange P ⟨0, o, salt, true, 0, σ, default, 2 ^ w - 1, default⟩
      ⟨ck, pk, ctx, chal, nf, 1,
        P.com.com ck (comMsg noRange default ctx (2 ^ w - 1)) default⟩ := by
  refine ⟨hσ, rfl, fun _ => rfl, ?_⟩
  change (0 + 0) % 2 ^ w = (2 ^ w - 1 + 1) % 2 ^ w
  rw [Nat.sub_add_cancel Nat.one_le_two_pow, Nat.mod_self, Nat.zero_mod]

/-- Every run of the attack against the Moderator of VOLE-ACT without the range binding ends
with an accepted presentation that spends from revoked Credentials. -/
private theorem noRangeAttack_outcome {w : ℕ} {P : VoleActPrims V} (hsig : P.sig.Correct)
    (hzk : P.nizk.Complete (spendRel w noRange P)) (ctx : V.Ctx) (chal : V.Chal) (ck : V.CK)
    {crs : V.CRS} (hcrs : crs ∈ (ProbComp.eval P.nizk.setup).support) {keys : V.SPK × V.SSK}
    (hkeys : keys ∈ (ProbComp.eval P.sig.keyGen).support) :
    ∀ z ∈ (ProbComp.eval (((noRangeAttack w P ctx chal (ck, crs) keys.1).runState
        (honestOracle (voleAct w noRange P).toActScheme (ck, crs))).run
          ⟨keys.1, (keys.1, keys.2), [], [], [], []⟩)).support,
      ∃ a ∈ z.2.accepted, SpendsRevoked z.2.notes a.1 a.2.1 a.2.2 := by
  unfold noRangeAttack
  -- An honest Client receives an initial Credential of balance zero: its credit is zero, and
  -- the Moderator's signature on its tag verifies.
  refine forall_mem_support_runState_bind fun r s h => ?_
  rw [ProbOracleComp.runState_query] at h
  obtain ⟨nf, o, salt, σ, hσ, rfl⟩ := honestOracle_issue_voleAct w noRange hsig (ck, crs) hkeys h
  -- The adversary takes that Credential.
  refine forall_mem_support_runState_bind fun r s h => ?_
  rw [ProbOracleComp.runState_query] at h
  obtain ⟨rfl, rfl⟩ := honestOracle_reveal _ (ck, crs) rfl h
  dsimp only
  -- The proof of the presentation of one credit is an honest proof of a true statement, so it
  -- verifies.
  refine forall_mem_support_runState_bind fun π s h => ?_
  obtain ⟨hπ, rfl⟩ := mem_support_runState_sample h
  have haccept := hzk crs hcrs _ _ (spendRel_noRange w P chal hσ) π hπ
  -- The Moderator accepts the presentation under the nullifier of the honest Credential.
  refine forall_mem_support_runState_bind fun r s h => ?_
  rw [ProbOracleComp.runState_query] at h
  have hs := honestOracle_submit_voleAct w noRange P (ck, crs) haccept List.not_mem_nil h
  subst hs
  -- The only honest Credential has that nullifier and balance zero, and one credit is spent.
  intro z hz
  rw [mem_support_runState_pure hz]
  simp only [List.mem_cons, List.not_mem_nil, or_false, SpendsRevoked, exists_eq_left, forall_eq,
    implies_true, and_true, le_refl, and_self]

/-- **VOLE-ACT needs the range binding.** If the amounts of a presentation are compared only
modulo `2 ^ w`, the adversary `noRangeAttack` spends a revoked Credential with probability one:
the Moderator accepts a presentation of one credit under the nullifier of the only honest
Credential, whose balance is zero. -/
theorem noRange_breaks_revocation {w : ℕ} {P : VoleActPrims V} (hsig : P.sig.Correct)
    (hzk : P.nizk.Complete (spendRel w noRange P)) (ctx : V.Ctx) (chal : V.Chal) :
    actHonestZeroForgeAdv (voleAct w noRange P).toActScheme (noRangeAttack w P ctx chal) = 1 := by
  refine pr_eq_one_of_forall_mem_support fun o ho => ?_
  unfold honestExperiment OracleGame.run at ho
  supp_cases ho with ⟨pp, hpp, ps, hps, z, hz, rfl⟩
  -- The public parameters are a commitment key and an honest reference string, and the
  -- Moderator's key pair is an honest one.
  simp only [voleAct] at hpp
  supp_cases hpp with ⟨ck, -, crs, hcrs, rfl⟩
  simp only [honestGame, voleAct] at hps
  supp_cases hps with ⟨_, ⟨keys, hkeys, rfl⟩, rfl⟩
  have hout := noRangeAttack_outcome hsig hzk ctx chal ck hcrs hkeys z hz
  simpa only [honestGame, ite_true, decide_eq_true_eq] using hout

/-! ### Cross-context replay and range-check conservation break -/

/-- **Cross-context double-spend without the context binding.** The adversary obtains one
Credential of balance one in `ctx₁` and presents that same Credential for one credit in `ctx₁` and
again for one credit in `ctx₂`, spending two credits in total from a single granted credit. -/
def noCtxReplayAttack (w : ℕ) (P : VoleActPrims V) (hw : 1 < 2 ^ w) (ctx₁ ctx₂ : V.Ctx)
    (chal : V.Chal) : ConsAdversary w (voleActTypes V) := fun pp pk => do
  let req := P.com.com pp.1 (comMsg noCtx default ctx₁ 0) default
  let resp ← ProbOracleComp.query
    (ModQuery.issue (w := w) (T := voleActTypes V) ctx₁ ⟨1, hw⟩ req)
  match resp with
  | none => pure ctx₂
  | some (salt, σ) => do
    let c' := P.com.com pp.1 (comMsg noCtx default ctx₁ 0) default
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
/-- The cross-context replay attack makes three queries. -/
theorem isQueryBounded_noCtxReplayAttack (w : ℕ) (P : VoleActPrims V) (hw : 1 < 2 ^ w)
    (ctx₁ ctx₂ : V.Ctx) (chal : V.Chal) (pp : V.CK × V.CRS) (pk : V.SPK) :
    (noCtxReplayAttack w P hw ctx₁ ctx₂ chal pp pk).IsQueryBounded 3 := by
  unfold noCtxReplayAttack
  refine isQueryBounded_query_bind (n := 2) fun r => ?_
  rcases r with _ | ⟨salt, σ⟩
  · exact .pure ctx₂ 2
  refine isQueryBounded_sample_bind fun _ => ?_
  refine isQueryBounded_query_bind (n := 1) fun _ => ?_
  refine isQueryBounded_sample_bind fun _ => ?_
  refine isQueryBounded_query_bind (n := 0) fun _ => ?_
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

/-- **Cross-context replay breaks total conservation.** Without the context binding, one 1-credit
Credential issued in `ctx₁` is accepted in both `ctx₁` and `ctx₂` (for `ctx₁ ≠ ctx₂`), spending
two credits where only one was granted across both contexts, with probability one. -/
theorem noCtx_double_spend {w : ℕ} {P : VoleActPrims V} (hsig : P.sig.Correct)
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
  have hacc₁ := hzk crs hcrs _ _ (spendRel_noCtx w P ctx₁ chal hverify) π₁ hπ₁
  refine forall_mem_support_runState_bind fun r s h => ?_
  rw [ProbOracleComp.runState_query] at h
  have hs₁ := modOracle_spend_voleAct w noCtx P (ck, crs) hacc₁ List.not_mem_nil h
  subst hs₁
  refine forall_mem_support_runState_bind fun π₂ s h => ?_
  obtain ⟨hπ₂, rfl⟩ := mem_support_runState_sample h
  have hacc₂ := hzk crs hcrs _ _ (spendRel_noCtx w P ctx₂ chal hverify) π₂ hπ₂
  have hfresh₂ : (ctx₂, (default : V.Nf)) ∉
      ((Ledger.empty : Ledger (voleActTypes V)).grant ctx₁ 1 |>.accept ctx₁ default 1
        (default, 1, P.com.com ck (comMsg noCtx default ctx₁ 0) default, π₁)).seen := by
    simp [Ledger.accept, Ledger.grant, Ledger.empty, hne.symm]
  refine forall_mem_support_runState_bind fun r s h => ?_
  rw [ProbOracleComp.runState_query] at h
  have hs₂ := modOracle_spend_voleAct w noCtx P (ck, crs) hacc₂ hfresh₂ h
  subst hs₂
  intro z' hz'
  rw [mem_support_runState_pure hz']
  simp only [Ledger.accept, Ledger.grant, Ledger.empty, Function.update_self,
    Function.update_of_ne hne, Function.update_of_ne hne.symm]
  omega

/-- **Conservation attack on VOLE-ACT without the range binding.** The adversary requests an
initial Credential of balance zero and presents it for one credit with change `2 ^ w - 1`. -/
def noRangeConsAttack (w : ℕ) (P : VoleActPrims V) (ctx : V.Ctx) (chal : V.Chal) :
    ConsAdversary w (voleActTypes V) := fun pp pk => do
  let req := P.com.com pp.1 (comMsg noRange default ctx 0) default
  let resp ← ProbOracleComp.query
    (ModQuery.issue (w := w) (T := voleActTypes V) ctx ⟨0, Nat.two_pow_pos w⟩ req)
  match resp with
  | none => pure ctx
  | some (salt, σ) => do
    let stmt : SpendStmt V :=
      ⟨pp.1, pk, ctx, chal, default, 1,
        P.com.com pp.1 (comMsg noRange default ctx (2 ^ w - 1)) default⟩
    let π ← ProbOracleComp.sample
      (P.nizk.prove pp.2 stmt ⟨0, default, salt, true, 0, σ, default, 2 ^ w - 1, default⟩)
    let _ ← ProbOracleComp.query
      (ModQuery.spend (w := w) (T := voleActTypes V) ctx chal 1 (default, 1, stmt.com', π))
    pure ctx

omit [DecidableEq V.Com] [Fintype V.Nf] [Fintype V.Salt] [Nonempty V.Salt] [DecidableEq V.Ctx]
  [DecidableEq V.Nf] in
/-- The conservation attack on VOLE-ACT without the range binding makes two queries. -/
theorem isQueryBounded_noRangeConsAttack (w : ℕ) (P : VoleActPrims V) (ctx : V.Ctx)
    (chal : V.Chal) (pp : V.CK × V.CRS) (pk : V.SPK) :
    (noRangeConsAttack w P ctx chal pp pk).IsQueryBounded 2 := by
  unfold noRangeConsAttack
  refine isQueryBounded_query_bind (n := 1) fun r => ?_
  rcases r with _ | ⟨salt, σ⟩
  · exact .pure ctx 1
  refine isQueryBounded_sample_bind fun _ => ?_
  refine isQueryBounded_query_bind (n := 0) fun _ => ?_
  exact .pure ctx 0

/-- **Without the range binding, credit conservation also fails with probability one.** -/
theorem noRange_breaks_conservation {w : ℕ} {P : VoleActPrims V} (hsig : P.sig.Correct)
    (hzk : P.nizk.Complete (spendRel w noRange P)) (ctx : V.Ctx) (chal : V.Chal) :
    actConservationAdv (voleAct w noRange P).toActScheme (noRangeConsAttack w P ctx chal) = 1 := by
  refine pr_eq_one_of_forall_mem_support fun o ho => ?_
  unfold consExperiment OracleGame.run at ho
  supp_cases ho with ⟨pp, hpp, ps, hps, z, hz, rfl⟩
  simp only [voleAct] at hpp
  supp_cases hpp with ⟨ck, -, crs, hcrs, rfl⟩
  simp only [consGame, voleAct] at hps
  supp_cases hps with ⟨_, ⟨keys, hkeys, rfl⟩, rfl⟩
  suffices h : ∀ z ∈ (ProbComp.eval (((noRangeConsAttack w P ctx chal (ck, crs) keys.1).runState
      (modOracle (voleAct w noRange P).toActScheme (ck, crs))).run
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
  have haccept := hzk crs hcrs _ _ (spendRel_noRange w P chal hverify) π hπ
  refine forall_mem_support_runState_bind fun r s h => ?_
  rw [ProbOracleComp.runState_query] at h
  have hs := modOracle_spend_voleAct w noRange P (ck, crs) haccept List.not_mem_nil h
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
`selectiveFailureAdv` achieves `P_CRED` advantage one in seven queries. -/
theorem selective_failure_links_voleAct [DecidableEq V.SPK] {w : ℕ} (b : Binding)
    {P : VoleActPrims V} (hsig : P.sig.Correct) (hzk : P.nizk.Complete (spendRel w b P))
    (ctx : V.Ctx) (chal : V.Chal) (c : Balance w) (k : ℕ) :
    pCredAdv (voleAct w b P) .individual (k + 2)
      (selectiveFailureAdv (voleAct w b P).toActScheme ctx chal c k) = 1 :=
  selective_failure_links (voleAct w b P) (voleAct_correct w b hsig hzk) ctx chal c k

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

/-- Without the `is_init` binding, `S4` (`multiConsExperiment`) fails with probability one for
every `n + 1` Moderators, with no corruptions. -/
theorem noInit_breaks_s4 {w : ℕ} {P : VoleActPrims V} (hsig : P.sig.Correct)
    (hzk : P.nizk.Complete (spendRel w noInit P)) (ctx : V.Ctx) (chal : V.Chal) (n : ℕ) :
    Pr[multiConsExperiment (voleAct w noInit P).toActScheme (n + 1)
      (fun pp => liftToMulti n (noInitAttack w P ctx chal pp))] = 1 :=
  pr_multiGame_lift_eq_one (voleAct w noInit P).setup
    (consGame (voleAct w noInit P).toActScheme) ModState.sk n (noInitAttack w P ctx chal)
    (noInit_breaks_conservation hsig hzk ctx chal)

/-- Without the context binding, `S4` (`multiConsExperiment`) fails with probability one for every
`n + 1` Moderators, with no corruptions. -/
theorem noCtx_breaks_s4 {w : ℕ} {P : VoleActPrims V} (hsig : P.sig.Correct)
    (hzk : P.nizk.Complete (spendRel w noCtx P)) (hw : 1 < 2 ^ w) {ctx₁ ctx₂ : V.Ctx}
    (hne : ctx₁ ≠ ctx₂) (chal : V.Chal) (n : ℕ) :
    Pr[multiConsExperiment (voleAct w noCtx P).toActScheme (n + 1)
      (fun pp => liftToMulti n (noCtxAttack w P hw ctx₁ ctx₂ chal pp))] = 1 :=
  pr_multiGame_lift_eq_one (voleAct w noCtx P).setup
    (consGame (voleAct w noCtx P).toActScheme) ModState.sk n (noCtxAttack w P hw ctx₁ ctx₂ chal)
    (noCtx_breaks_conservation hsig hzk hw hne chal)

/-- Without the range binding, `S6` (`multiHonestExperiment`) fails with probability one for every
`n + 1` Moderators, with no corruptions. -/
theorem noRange_breaks_s6 {w : ℕ} {P : VoleActPrims V} (hsig : P.sig.Correct)
    (hzk : P.nizk.Complete (spendRel w noRange P)) (ctx : V.Ctx) (chal : V.Chal) (n : ℕ) :
    Pr[multiHonestExperiment (voleAct w noRange P).toActScheme (n + 1) true
      (fun pp => liftToMulti n (noRangeAttack w P ctx chal pp))] = 1 :=
  pr_multiGame_lift_eq_one (voleAct w noRange P).setup
    (fun pp => honestGame (voleAct w noRange P).toActScheme pp true) HonestState.sk n
    (noRangeAttack w P ctx chal) (noRange_breaks_revocation hsig hzk ctx chal)

end MultiLift

/-! ### Concrete 16-bit (`U16`) consistency witnesses -/

namespace Witness

/-- Carrier types for the perfectly binding, perfectly knowledge-sound witness: commitments are
messages in the clear, contexts and nullifiers are booleans, and proofs carry the witness data. -/
abbrev soundTypes : VoleActTypes where
  CK := Unit
  Com := Bool × Bool × ℕ
  Opn := Unit
  SPK := Unit
  SSK := Unit
  Sg := Unit
  CRS := Unit
  Trap := Unit
  Pi := ℕ × Bool × ℕ × Bool × ℕ
  Ctx := Bool
  Chal := Unit
  Nf := Bool
  Salt := Unit

/-- Encode a witness of `soundTypes` as a proof. -/
def encodeWit (wt : SpendWit soundTypes) : soundTypes.Pi :=
  (wt.t, wt.isInit, wt.x, wt.nf', wt.t')

/-- Decode a proof of `soundTypes` back into a witness. -/
def decodeWit (π : soundTypes.Pi) : SpendWit soundTypes :=
  ⟨π.1, (), (), π.2.1, π.2.2.1, (), π.2.2.2.1, π.2.2.2.2, ()⟩

/-- The presentation relation for `soundTypes` with the identity commitment and trivial
signature. -/
def soundRel (w : ℕ) (b : Binding) (wt : SpendWit soundTypes) (st : SpendStmt soundTypes) : Prop :=
  st.com' = comMsg (V := soundTypes) b wt.nf' st.ctx wt.t' ∧
    (wt.isInit = true → wt.t = 0) ∧
    if b.range then wt.t + wt.x = wt.t' + st.s ∧ wt.t' < 2 ^ w
    else (wt.t + wt.x) % 2 ^ w = (wt.t' + st.s) % 2 ^ w

instance (w : ℕ) (b : Binding) (wt : SpendWit soundTypes) (st : SpendStmt soundTypes) :
    Decidable (soundRel w b wt st) := by
  unfold soundRel
  infer_instance

/-- Concrete primitives over `soundTypes`: identity commitment (perfectly binding), trivial
always-accepting signature (correctness/inhabitation witness only, not EUF-CMA-secure), and a
proof system that transmits and checks the witness in the clear (perfectly complete and perfectly
knowledge-sound, with identical honest and simulated reference strings). -/
def soundPrims (w : ℕ) (b : Binding) : VoleActPrims soundTypes where
  com := { keyGen := pure (), com := fun _ m _ => m, openGen := pure () }
  sig := { keyGen := pure ((), ()), sign := fun _ _ => pure (), verify := fun _ _ _ => true }
  nizk :=
    { setup := pure ()
      prove := fun _ _ wt => pure (encodeWit wt)
      verify := fun _ st π => decide (soundRel w b (decodeWit π) st)
      simSetup := pure ((), ())
      simProve := fun _ _ _ => pure (0, false, 0, false, 0) }

/-- The trivial extractor for `soundPrims`: read the witness directly out of the proof. -/
def soundExtractor :
    Extractor Unit Unit (SpendStmt soundTypes) (SpendWit soundTypes) soundTypes.Pi :=
  fun _ _ _ π => some (decodeWit π)

private theorem spendRel_soundPrims_iff (w : ℕ) (b : Binding) (wt : SpendWit soundTypes)
    (st : SpendStmt soundTypes) :
    spendRel w b (soundPrims w b) wt st ↔ soundRel w b wt st := by
  simp only [spendRel, soundRel, soundPrims, true_and]

/-- The signature scheme of `soundPrims` is correct. -/
theorem sound_sig_correct (w : ℕ) (b : Binding) : (soundPrims w b).sig.Correct :=
  fun _ _ _ _ _ => rfl

/-- The proof system of `soundPrims` is perfectly complete for `spendRel w b (soundPrims w b)`. -/
theorem sound_nizk_complete (w : ℕ) (b : Binding) :
    (soundPrims w b).nizk.Complete (spendRel w b (soundPrims w b)) := by
  intro crs _ st wt hrel π hπ
  simp only [soundPrims, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hπ
  subst hπ
  exact decide_eq_true ((spendRel_soundPrims_iff w b wt st).mp hrel)

/-- `voleAct` instantiated with `soundPrims` is a correct Credential scheme. -/
theorem sound_voleAct_correct (w : ℕ) (b : Binding) :
    (voleAct w b (soundPrims w b)).toActScheme.Correct (VoleActValid w b (soundPrims w b)) :=
  voleAct_correct w b (sound_sig_correct w b) (sound_nizk_complete w b)

/-- `soundPrims` has zero reference-string distinguishing advantage. -/
theorem sound_crsAdvantage_eq_zero (w : ℕ) (b : Binding) (D : Unit → Experiment) :
    (soundPrims w b).nizk.crsAdvantage D = 0 :=
  distAdvantage_eq_zero_of_eval_eq (by simp [soundPrims]) D

/-- `soundPrims` has zero knowledge-soundness error against `soundExtractor`. -/
theorem sound_ksAdv_eq_zero (w : ℕ) (b : Binding)
    (B : Unit → ProbComp (List (SpendStmt soundTypes × soundTypes.Pi))) :
    ksAdv (soundPrims w b).nizk soundExtractor (spendRel w b (soundPrims w b)) B = 0 := by
  refine pr_eq_zero_of_forall_mem_support fun o ho => ?_
  have hsim : (soundPrims w b).nizk.simSetup = pure ((), ()) := rfl
  simp only [ksExperiment, hsim, pure_bind, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at ho
  obtain ⟨proofs, -, rfl⟩ := ho
  rw [List.any_eq_false]
  intro xπ _ hesc
  simp only [Escapes, soundExtractor, Option.any_some, Bool.and_eq_true, Bool.not_eq_true'] at hesc
  have hrel : soundRel w b (decodeWit xπ.2) xπ.1 := of_decide_eq_true hesc.1
  exact of_decide_eq_false hesc.2 ((spendRel_soundPrims_iff w b _ _).mpr hrel)

/-- `soundPrims` has zero commitment-binding advantage (perfect binding). -/
theorem sound_bindAdv_eq_zero (w : ℕ) (b : Binding)
    (B : Unit → ProbComp (Commitment.BindingCollision (ComMsg soundTypes) soundTypes.Com Unit)) :
    bindAdv (soundPrims w b).com (comMsg_nontrivial soundTypes) B = 0 := by
  refine pr_eq_zero_of_forall_mem_support fun o ho => ?_
  simp only [Commitment.Scheme.bindingExperiment, HashCommitment.toScheme, soundPrims, pure_bind,
    ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
    PMF.mem_support_pure_iff] at ho
  obtain ⟨c, -, rfl⟩ := ho
  simp only [Commitment.Scheme.isBindingCollision, Bool.and_eq_false_iff]
  by_cases h : c.msg₀ = c.msg₁
  · exact Or.inl (Or.inl (decide_eq_false (not_not.mpr h)))
  · by_cases h0 : c.msg₀ = c.commitment
    · exact Or.inr (decide_eq_false fun h1 => h (h0.trans h1.symm))
    · exact Or.inl (Or.inr (decide_eq_false h0))

/-- Non-vacuity of `actConservationAdv_voleAct_le` at `w = 16`: on `soundPrims`, the CRS,
knowledge-soundness, and binding terms all vanish, leaving only `sigUfAdv`. -/
theorem sound_conservation_le_sigUfAdv (A : ConsAdversary 16 (voleActTypes soundTypes)) :
    actConservationAdv (voleAct 16 .full (soundPrims 16 .full)).toActScheme A ≤
      sigUfAdv (soundPrims 16 .full).sig
        (consSigReduction 16 (soundPrims 16 .full) soundExtractor A) := by
  have h := actConservationAdv_voleAct_le 16 (soundPrims 16 .full) soundExtractor A
  rw [sound_crsAdvantage_eq_zero, NNReal.coe_zero, sound_ksAdv_eq_zero, sound_bindAdv_eq_zero,
    zero_add, zero_add, add_zero] at h
  exact h

/-- Non-vacuity of `actHonestZeroForgeAdv_voleAct_le` at `w = 16`: on `soundPrims`, the CRS,
knowledge-soundness, and binding terms all vanish, leaving only `sigUfAdv`. -/
theorem sound_revocation_le_sigUfAdv (A : HonestAdversary 16 (voleActTypes soundTypes)) :
    actHonestZeroForgeAdv (voleAct 16 .full (soundPrims 16 .full)).toActScheme A ≤
      sigUfAdv (soundPrims 16 .full).sig
        (revSigReduction 16 (soundPrims 16 .full) soundExtractor A) := by
  have h := actHonestZeroForgeAdv_voleAct_le 16 (soundPrims 16 .full)
    (sound_sig_correct 16 .full) soundExtractor A
  rw [sound_crsAdvantage_eq_zero, NNReal.coe_zero, sound_ksAdv_eq_zero, sound_bindAdv_eq_zero,
    zero_add, zero_add, add_zero] at h
  exact h

/-- Unconditional 16-bit witness: dropping `is_init` breaks conservation with probability one. -/
theorem noInit_eq_one :
    actConservationAdv (voleAct 16 noInit (soundPrims 16 noInit)).toActScheme
      (noInitAttack 16 (soundPrims 16 noInit) false ()) = 1 :=
  noInit_breaks_conservation (sound_sig_correct 16 noInit) (sound_nizk_complete 16 noInit) false ()

/-- Unconditional 16-bit witness: dropping `ctx_cred` breaks conservation with probability one. -/
theorem noCtx_eq_one :
    actConservationAdv (voleAct 16 noCtx (soundPrims 16 noCtx)).toActScheme
      (noCtxAttack 16 (soundPrims 16 noCtx) (by decide) false true ()) = 1 :=
  noCtx_breaks_conservation (sound_sig_correct 16 noCtx) (sound_nizk_complete 16 noCtx)
    (by decide) Bool.false_ne_true ()

/-- Unconditional 16-bit witness: dropping `ctx_cred` allows cross-context double-spending with
probability one. -/
theorem noCtx_double_spend_eq_one :
    Pr[crossCtxDoubleSpendExperiment (voleAct 16 noCtx (soundPrims 16 noCtx)).toActScheme
      false true (noCtxReplayAttack 16 (soundPrims 16 noCtx) (by decide) false true ())] = 1 :=
  noCtx_double_spend (sound_sig_correct 16 noCtx) (sound_nizk_complete 16 noCtx)
    (by decide) Bool.false_ne_true ()

/-- Unconditional 16-bit witness: dropping the `u16` range check breaks revocation (`S6`) with
probability one (`0 - 1 ≡ 65535 (mod 2^16)`). -/
theorem noRange_eq_one :
    actHonestZeroForgeAdv (voleAct 16 noRange (soundPrims 16 noRange)).toActScheme
      (noRangeAttack 16 (soundPrims 16 noRange) false ()) = 1 :=
  noRange_breaks_revocation (sound_sig_correct 16 noRange) (sound_nizk_complete 16 noRange)
    false ()

/-- Unconditional 16-bit witness: dropping the `u16` range check breaks conservation (`S4`) with
probability one. -/
theorem noRange_cons_eq_one :
    actConservationAdv (voleAct 16 noRange (soundPrims 16 noRange)).toActScheme
      (noRangeConsAttack 16 (soundPrims 16 noRange) false ()) = 1 :=
  noRange_breaks_conservation (sound_sig_correct 16 noRange) (sound_nizk_complete 16 noRange)
    false ()

/-- Carrier types for the perfectly hiding, perfectly zero-knowledge witness. -/
abbrev privTypes : VoleActTypes where
  CK := Unit
  Com := Unit
  Opn := Unit
  SPK := Unit
  SSK := Unit
  Sg := Unit
  CRS := Unit
  Trap := Unit
  Pi := Unit
  Ctx := Bool
  Chal := Unit
  Nf := Bool
  Salt := Unit

/-- Concrete primitives over `privTypes`: constant commitment (perfectly hiding) and constant
proof (perfectly zero-knowledge and complete), with a trivial correct signature. -/
def privPrims : VoleActPrims privTypes where
  com := { keyGen := pure (), com := fun _ _ _ => (), openGen := pure () }
  sig := { keyGen := pure ((), ()), sign := fun _ _ => pure (), verify := fun _ _ _ => true }
  nizk :=
    { setup := pure ()
      prove := fun _ _ _ => pure ()
      verify := fun _ _ _ => true
      simSetup := pure ((), ())
      simProve := fun _ _ _ => pure () }

/-- `privPrims` has zero multi-proof zero-knowledge advantage. -/
theorem priv_zkAdv_eq_zero (Rel : SpendWit privTypes → SpendStmt privTypes → Prop)
    (B : Unit → ProbOracleComp (fun _ : TrueStatement Rel => Unit) Bool) :
    zkAdv privPrims.nizk Rel B = 0 := by
  unfold zkAdv
  refine OracleGame.advantage_eq_zero_of_represent (zkRealGame privPrims.nizk Rel)
    (zkSimGame privPrims.nizk Rel) (fun _ => ((), ())) ?_ ?_ (fun _ _ => rfl) B
  · simp [zkRealGame, zkSimGame, privPrims, PMF.pure_map]
  · intro q s
    simp [OracleGame.oracleLaw, zkRealGame, zkSimGame, privPrims, PMF.pure_map]

/-- `privPrims` has zero multi-challenge commitment-hiding advantage. -/
theorem priv_hideAdv_eq_zero
    (B : Unit → ProbOracleComp (fun _ : ComMsg privTypes × ComMsg privTypes => Unit) Bool) :
    hideAdv privPrims.com B = 0 := by
  unfold hideAdv
  refine OracleGame.advantage_eq_zero_of_represent (hideGame privPrims.com false)
    (hideGame privPrims.com true) id ?_ ?_ (fun _ _ => rfl) B
  · simp [hideGame, privPrims, PMF.pure_map]
  · intro q s
    simp [OracleGame.oracleLaw, hideGame, privPrims, PMF.pure_map]

/-- On `privPrims`, 16-bit VOLE-ACT has simulation advantage zero against every adversary. -/
theorem priv_actSimAdv_eq_zero (rule : PairRule) (k : ℕ)
    (A : PrivAdversary 16 (voleActTypes privTypes) k) :
    actSimAdv (voleAct 16 .full privPrims) rule k A = 0 := by
  refine le_antisymm ?_ zero_le
  have h := actSimAdv_voleAct_le 16 .full privPrims rule k A
  rw [priv_zkAdv_eq_zero, priv_hideAdv_eq_zero, add_zero] at h
  exact h

/-- On `privPrims`, 16-bit VOLE-ACT achieves `P_CRED` advantage zero under `PairRule.joint` and
`PairRule.retire`, against every adversary. -/
theorem priv_pCredAdv_eq_zero (rule : PairRule) (hrule : rule ≠ .individual) (k : ℕ)
    (A : PrivAdversary 16 (voleActTypes privTypes) k) :
    pCredAdv (voleAct 16 .full privPrims) rule k A = 0 := by
  refine le_antisymm ?_ zero_le
  have h := pCredAdv_voleAct_u16_le privPrims rule hrule k A
  rw [priv_zkAdv_eq_zero, priv_hideAdv_eq_zero, priv_zkAdv_eq_zero, priv_hideAdv_eq_zero,
    add_zero, add_zero] at h
  exact h

/-- Sharpness of the `PairRule` hypothesis: on the very same 16-bit `privPrims` instance whose
`P_CRED` advantage is zero under `.joint` and `.retire`, dropping to `.individual` lets
`selectiveFailureAdv` link with advantage exactly one. -/
theorem priv_selective_failure_eq_one (c : U16) (k : ℕ) :
    pCredAdv (voleAct 16 .full privPrims) .individual (k + 2)
      (selectiveFailureAdv (voleAct 16 .full privPrims).toActScheme false () c k) = 1 :=
  selective_failure_links_voleAct (V := privTypes) (w := 16) (P := privPrims) .full
    (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ _ _ => rfl) false () c k

end Witness

end MoleSpec.Credential
