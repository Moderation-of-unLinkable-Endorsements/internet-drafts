module

public import MoleSpec.Credential.Discharge.Blind
public import MoleSpec.Credential.Discharge.Conservation
public import MoleSpec.Credential.Discharge.Ideal
public import MoleSpec.Credential.Discharge.Revocation
public import MoleSpec.Credential.Discharge.ZkHide
import CslibFrontier.Tactic.SuppCases

/-!
# VOLE-ACT meets the assumptions of the Credential layer

`MoleSpec.Credential.Security` and `MoleSpec.Credential.Privacy` reduce the goals of the
Credential layer to four single-Moderator/simulation advantages of an abstract scheme. This module
bounds them for the salted, proof-free VOLE-ACT scheme (`MoleSpec.Credential.voleAct`) by the
advantages of explicit adversaries against its primitives, and combines the bounds with the
reductions of the abstract layer.

* **Conservation** (`actConservationAdv`, for `1 < 2 ^ w`).
  `MoleSpec.Credential.Discharge.Conservation` runs the Moderator around a signing oracle and keeps
  a transcript. Using an extraction trapdoor it extracts a witness from every accepted
  presentation. If credit is not conserved in the named context, then a proof escaped the
  extractor, a presented tag was never signed, or one commitment was opened in two ways.
* **Unissued-context unforgeability** (`actForgeAdv`, `H2`, for every `w`). Also in
  `Discharge.Conservation`, `forgeHandler` extracts on each accepted `spend` against the tags
  signed so far and stops once a forgery is recorded, catching `s = 0` forgeries and
  `s = 0 → refund` bootstrapping in a three-term bound (`distAdvantage + ksAdv + sigUfAdv`, no
  `bindAdv`).
* **Revocation** (`actHonestZeroForgeAdv` and `actHonestForgeAdv`, for `1 < 2 ^ w` and
  `P.sig.Correct`). `MoleSpec.Credential.Discharge.Revocation` runs `honestGame` around the
  signing oracle; an accepted submission not covered by any honest Credential in the final
  `st.notes` (same context and nullifier) yields an escape, forgery, or binding collision.
  `actHonestZeroForgeAdv` (`SpendsRevoked`, excluding nullifier collisions with positive-balance
  honest notes) follows via `actHonestZeroForgeAdv_le`.
* **Simulation** (`actSimAdv`). Four hops lead from the real Clients to the simulator
  (`MoleSpec.Credential.Discharge.Hybrids`): simulate the proofs (multi-theorem adaptive zero
  knowledge `zkAdv`, `Discharge.ZkHide`), forget the openings (free, `Discharge.Blind`), commit to
  a fixed message (hiding, `Discharge.ZkHide`, also reduced to single-commitment
  `Commitment.Scheme.hidingExperiment` with explicit `2 * q` factor), and draw each nullifier when
  it is revealed (free, `Discharge.Ideal`).

**Scope and CRS abstraction.** In the conservation, `H2`, and revocation bounds (not in
`actSimAdv_voleAct_le`, where `zkAdv` itself absorbs `setup` vs. `simSetup`), the honest reference
string is first replaced by the marginal of an arbitrary extraction setup
`extSetup : ProbComp (V.CRS × ExtTrap)` (distinct from `P.nizk.simSetup`, admitting dual-mode and
statistically-ZK NIZKs; single-CRS schemes take `extSetup := P.nizk.simSetup` and recover
`P.nizk.crsAdvantage` via `distAdvantage_simSetup_eq_crsAdvantage`). Straight-line deterministic
CRS extraction is an abstraction: bridging to VOLEitH's random-oracle / Fiat–Shamir extraction is
outside this module (see `MoleSpec.Credential.Prims`). Likewise, the signature term models salted
hash-and-sign on the 5-tuple tag (absorbing `Tag` collision resistance and the UOV random-oracle
bridge; no identification with raw UOV is made here), and divergences from
`draft-authors-mole-vole-act.md` are listed in `MoleSpec.Credential.VoleAct`. In the privacy
bounds, `zkAdv` is multi-theorem adaptive and strictly stronger than single-theorem
`CRSNIZK.zkAdvantage`.

## Main results

* `MoleSpec.Credential.voleAct_correct`: VOLE-ACT satisfies `ActScheme.Correct` whenever its
  signature scheme is correct and its proof system is complete.
* `MoleSpec.Credential.hashCommitment_toScheme_correct`: every `HashCommitment` yields a correct
  `Cslib.Crypto.Commitment.Scheme`.
* `MoleSpec.Credential.actSimAdv_voleAct_le`, `MoleSpec.Credential.actSimAdv_voleAct_le_hiding`:
  the simulation advantage of VOLE-ACT, against `hideAdv` and against single-commitment
  `Commitment.Scheme.hidingExperiment` (explicit `2 * q` factor).
* `MoleSpec.Credential.pCredAdv_voleAct_le`, `MoleSpec.Credential.pCredAdv_voleAct_u16_le`,
  `MoleSpec.Credential.pCredAdv_voleAct_le_hiding`: `P_CRED` for VOLE-ACT (arbitrary width,
  16-bit `U16`, and single-commitment hiding with `2 * q` per `lrAdv` branch, `4 * q` total).
* `MoleSpec.Credential.actConservationAdv_voleAct_le_eufCma`,
  `MoleSpec.Credential.actForgeAdv_voleAct_le_eufCma`,
  `MoleSpec.Credential.actHonestZeroForgeAdv_voleAct_le_eufCma`: single-Moderator bounds stated
  directly against `Signature.Scheme.eufCmaExperiment` (and `bindingExperiment`).
* `MoleSpec.Credential.actConservationAdv_voleAct_le_ksOne`,
  `MoleSpec.Credential.actForgeAdv_voleAct_le_ksOne`,
  `MoleSpec.Credential.actHonestZeroForgeAdv_voleAct_le_ksOne`: single-Moderator bounds with an
  explicit `q * ksOneAdv` single-proof knowledge-soundness term.
* `MoleSpec.Credential.s4_voleAct`, `MoleSpec.Credential.s4_voleAct_u16`,
  `MoleSpec.Credential.h2_voleAct`, `MoleSpec.Credential.s4_binary_voleAct`: `S4`, `H2`, and the
  binary `ok`/`blocked` specialization for VOLE-ACT with `n` Moderators and adaptive corruption.
* `MoleSpec.Credential.s5_voleAct_prob`: `S5` (per-Moderator, per-context single-use nullifiers on
  the oracle-enforced `consGame` ledger, fixed `pp`, `ENNReal` measure zero) for VOLE-ACT.
* `MoleSpec.Credential.s6_voleAct`, `MoleSpec.Credential.s6_voleAct_u16`,
  `MoleSpec.Credential.s6_cover_voleAct`: `S6` (zero-balance revocation and full honest-Credential
  coverage) for VOLE-ACT with `n` Moderators and adaptive corruption.
-/

@[expose] public section

namespace MoleSpec.Credential

open Cslib Cslib.Crypto Cslib.Probability Cslib.Crypto.Protocols
open scoped NNReal

/-! ### Correctness -/

/-- Every `HashCommitment` yields a correct commitment scheme in `cslib-frontier`. -/
theorem hashCommitment_toScheme_correct {K M C O : Type} [DecidableEq C]
    (H : HashCommitment K M C O) (hM : ∃ m₀ m₁ : M, m₀ ≠ m₁) : (H.toScheme hM).Correct := by
  intro k _ m c o hco
  simp only [HashCommitment.toScheme] at hco ⊢
  supp_cases hco with ⟨o', -, rfl, rfl⟩
  simp only [decide_true]

section Correctness

variable {V : VoleActTypes} [Inhabited V.Ctx]

/-- A VOLE-ACT Credential in good order under honest public parameters and an honest Moderator key
pair: its commitment opens to its stored nullifier, context, and credit, its tag carries a valid
signature, an initial Credential commits to credit zero, and its balance fits in `w` bits. -/
structure VoleActValid (w : ℕ) (b : Binding) (P : VoleActPrims w V) (pp : V.CK × V.CRS)
    (pk : V.SPK) (sk : V.SPK × V.SSK) (ctx : V.Ctx) (cred : VCred V) : Prop where
  /-- The reference string lies in the support of honest setup. -/
  crs_mem : pp.2 ∈ (ProbComp.eval P.nizk.setup).support
  /-- The Moderator's secret key stores its public key. -/
  sk_fst : sk.1 = pk
  /-- The Moderator's key pair lies in the support of honest key generation. -/
  keys_mem : (pk, sk.2) ∈ (ProbComp.eval P.sig.keyGen).support
  /-- The balance `t + x` is strictly below `2 ^ w`. -/
  bal_lt : cred.t + cred.x < 2 ^ w
  /-- The stored commitment opens to the nullifier, context, and `w`-bit credit. -/
  com_eq : cred.com = P.com.com pp.1
    (comMsg b cred.nf ctx ⟨cred.t, Nat.lt_of_le_of_lt (Nat.le_add_right _ _) bal_lt⟩) cred.opn
  /-- The Moderator's signature on the `w`-bit tag verifies. -/
  sig_ok : P.sig.verify pk (tagMsg b cred.com cred.salt cred.isInit ctx
    ⟨cred.x, Nat.lt_of_le_of_lt (Nat.le_add_left _ _) bal_lt⟩) cred.sig = true
  /-- A Credential signed with `is_init` set commits to credit zero. -/
  init_zero : cred.isInit = true → cred.t = 0

variable [DecidableEq V.Com] [Fintype V.Nf] [Inhabited V.Nf] [Fintype V.Salt] [Nonempty V.Salt]

/-- **Correctness of VOLE-ACT.** Whenever the signature scheme is correct and the proof system is
complete for `spendRel w b P`, honest issuance (including `c = 0`), presentation, and update of
`voleAct w b P` always succeed and track the exact `Balance w`. -/
theorem voleAct_correct (w : ℕ) (b : Binding) {P : VoleActPrims w V} (hsig : P.sig.Correct)
    (hzk : P.nizk.Complete (spendRel w b P)) :
    (voleAct w b P).toActScheme.Correct (VoleActValid w b P) where
  issue {pp pk sk ctx c ist req o} hpp hkeys hreq hiss := by
    simp only [voleAct] at hpp hkeys hreq hiss ⊢
    supp_cases hpp with ⟨ck, -, crs, hcrs, rfl⟩
    supp_cases hkeys with ⟨keys, hk, rfl, rfl⟩
    supp_cases hreq with ⟨nf, opn, -, rfl, rfl⟩
    supp_cases hiss with ⟨salt, σ, hσ, rfl⟩
    have hv := hsig keys hk _ σ hσ
    have hlt : 0 + c.val < 2 ^ w := by simpa only [Nat.zero_add] using c.isLt
    refine ⟨(salt, σ), _, rfl, ite_eq_left hv,
      ⟨hcrs, rfl, hk, hlt, rfl, hv, fun _ => rfl⟩, ?_⟩
    rw [dite_eq_left hlt]
    exact Fin.ext (Nat.zero_add _)
  present {pp pk sk ctx chal cred s o} hv hs ho := by
    have hbal : ((voleAct w b P).balance cred).val = cred.t + cred.x := by
      simp only [voleAct, dite_eq_left hv.bal_lt]
    rw [hbal] at hs
    have hlt := hv.bal_lt
    have hok : spendOk w b P pp.1 pk ctx cred s :=
      ⟨⟨by omega, hv.com_eq⟩, ⟨by omega, by omega, by omega, hv.sig_ok, hv.init_zero, hs,
        by omega⟩⟩
    simp only [voleAct, dite_eq_left hok] at ho
    supp_cases ho with ⟨nf', o', -, π, hπ, rfl⟩
    have hrel := spendRel_of_spendOk hok chal nf' o'
    have hacc := hzk pp.2 hv.crs_mem _ _ hrel π hπ
    have hslt : s < 2 ^ w := by omega
    refine ⟨_, _, rfl, ?_⟩
    simp only [voleAct, hv.sk_fst]
    exact ite_eq_left ⟨hslt, hacc⟩
  update {pp pk sk ctx chal cred s r c' ps p o} hv hpres hupd ho := by
    have hbal : ((voleAct w b P).balance cred).val = cred.t + cred.x := by
      simp only [voleAct, dite_eq_left hv.bal_lt]
    obtain ⟨hs, hlt', hc'⟩ := Balance.update_eq_some_iff.mp hupd
    rw [hbal] at hs hlt' hc'
    have hlt := hv.bal_lt
    have hok : spendOk w b P pp.1 pk ctx cred s :=
      ⟨⟨by omega, hv.com_eq⟩, ⟨by omega, by omega, by omega, hv.sig_ok, hv.init_zero, hs,
        by omega⟩⟩
    simp only [voleAct, dite_eq_left hok] at hpres
    supp_cases hpres with ⟨nf', o', -, π, -, rfl, rfl⟩
    have hr : r < 2 ^ w := Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hlt'
    simp only [voleAct, dite_eq_left hr] at ho
    simp only [voleAct]
    supp_cases ho with ⟨salt, σ, hσ, rfl⟩
    have hsig' := hsig (pk, sk.2) hv.keys_mem _ σ hσ
    refine ⟨(r, salt, σ), _, rfl, rfl, (dite_eq_left hlt').trans (ite_eq_left hsig'),
      ⟨hv.crs_mem, hv.sk_fst, hv.keys_mem, hlt', rfl, hsig', fun h => Bool.noConfusion h⟩, ?_⟩
    rw [dite_eq_left hlt']
    exact Fin.ext hc'.symm

end Correctness

/-! ### Privacy -/

section Privacy

variable {V : VoleActTypes} [Inhabited V.Ctx] [DecidableEq V.Com] [Fintype V.Nf] [Inhabited V.Nf]
  [Fintype V.Salt] [Nonempty V.Salt] [Inhabited V.Opn] [DecidableEq V.SPK] [DecidableEq V.Ctx]

/-- **The simulation advantage of VOLE-ACT.** Against `k` Clients and under any rule for pair
queries (with honest `pp`), an adversary tells the real Clients from the simulator with advantage
at most the multi-theorem adaptive zero-knowledge advantage `zkAdv` of `zkReduction` (which absorbs
`setup` vs. `simSetup` and is strictly stronger than single-theorem `CRSNIZK.zkAdvantage`) plus the
multi-challenge hiding advantage `hideAdv` of `hideReduction`. The nullifiers cost nothing, and the
bound holds for every `Binding`. -/
theorem actSimAdv_voleAct_le (w : ℕ) (b : Binding) (P : VoleActPrims w V) (rule : PairRule)
    (k : ℕ) (A : PrivAdversary w (voleActTypes V) k) :
    actSimAdv (voleAct w b P) rule k A ≤
      zkAdv P.nizk (spendRel w b P) (zkReduction w b P rule k A) +
        hideAdv P.com (hideReduction w b P rule k A) := by
  have h₁ := advantage_real_hybrid_le w b P rule k A
  have h₂ := advantage_hybrid_blind_dummy_le w b P rule k A
  have hblind := eval_hybrid_blind w b P rule k A
  have hideal := eval_hybrid_dummy_eq_ideal w b P rule k A
  unfold actSimAdv
  rw [← hideal]
  refine (advantage_triangle _ (hybridExperiment w b P rule k false false A) _).trans ?_
  exact add_le_add h₁ (by rwa [hblind])

/-- **Simulation advantage of VOLE-ACT against single-commitment hiding.** For `1 < 2 ^ w` and a
`q`-query-bounded adversary `A`, expands `hideAdv` via `hideAdv_eq_mul_hidingExperiment` into an
explicit `2 * q` factor times `Commitment.Scheme.hidingExperiment`. -/
theorem actSimAdv_voleAct_le_hiding (w : ℕ) (hw : 1 < 2 ^ w) (b : Binding) (P : VoleActPrims w V)
    (rule : PairRule) (k : ℕ) {A : PrivAdversary w (voleActTypes V) k} {q : ℕ}
    (hA : ∀ pp, (A pp).IsQueryBounded q) :
    let hM := comMsg_nontrivial w hw V
    let R := hideOneReduction P.com hM (dummyMsg w V) (2 * q) (hideReduction w b P rule k A)
    actSimAdv (voleAct w b P) rule k A ≤
      zkAdv P.nizk (spendRel w b P) (zkReduction w b P rule k A) +
        ((2 * q : ℕ) : ℝ≥0) *
          Adv[(P.com.toScheme hM).hidingExperiment R false,
            (P.com.toScheme hM).hidingExperiment R true] := by
  dsimp only
  rw [← hideAdv_eq_mul_hidingExperiment P.com (comMsg_nontrivial w hw V) (dummyMsg w V)
    (hideReduction w b P rule k A) (fun ck _ => isQueryBounded_hideReduction w b P rule k A hA ck)]
  exact actSimAdv_voleAct_le w b P rule k A

/-- **`P_CRED` for VOLE-ACT.** Under `PairRule.joint` (a game-level admissibility restriction; see
`PairRule`) or `PairRule.retire`, with honest `pp`, sequential single-pending pairs, same
`pk`/`ctx`/`s`/`chal` per pair, and no `reveal` query, `pCredAdv` is at most the sum over the two
`lrAdv` branches of `zkAdv` (multi-theorem adaptive) and `hideAdv`. -/
theorem pCredAdv_voleAct_le (w : ℕ) (b : Binding) (P : VoleActPrims w V) (rule : PairRule)
    (hrule : rule ≠ .individual) (k : ℕ) (A : PrivAdversary w (voleActTypes V) k) :
    pCredAdv (voleAct w b P) rule k A ≤
      (zkAdv P.nizk (spendRel w b P) (zkReduction w b P rule k (lrAdv false A)) +
          hideAdv P.com (hideReduction w b P rule k (lrAdv false A))) +
        (zkAdv P.nizk (spendRel w b P) (zkReduction w b P rule k (lrAdv true A)) +
          hideAdv P.com (hideReduction w b P rule k (lrAdv true A))) :=
  (pCredAdv_le (voleAct w b P) rule hrule k A).trans
    (add_le_add (actSimAdv_voleAct_le w b P rule k _) (actSimAdv_voleAct_le w b P rule k _))

/-- **`P_CRED` for VOLE-ACT against single-commitment hiding.** For `1 < 2 ^ w` and a
`q`-query-bounded adversary `A`, expands each `lrAdv` branch's `hideAdv` into an explicit `2 * q`
factor (`4 * q` total across the two branches) times `Commitment.Scheme.hidingExperiment`. -/
theorem pCredAdv_voleAct_le_hiding (w : ℕ) (hw : 1 < 2 ^ w) (b : Binding) (P : VoleActPrims w V)
    (rule : PairRule) (hrule : rule ≠ .individual) (k : ℕ)
    {A : PrivAdversary w (voleActTypes V) k} {q : ℕ} (hA : ∀ pp, (A pp).IsQueryBounded q) :
    let hM := comMsg_nontrivial w hw V
    let R₀ := hideOneReduction P.com hM (dummyMsg w V) (2 * q)
      (hideReduction w b P rule k (lrAdv false A))
    let R₁ := hideOneReduction P.com hM (dummyMsg w V) (2 * q)
      (hideReduction w b P rule k (lrAdv true A))
    pCredAdv (voleAct w b P) rule k A ≤
      (zkAdv P.nizk (spendRel w b P) (zkReduction w b P rule k (lrAdv false A)) +
          ((2 * q : ℕ) : ℝ≥0) *
            Adv[(P.com.toScheme hM).hidingExperiment R₀ false,
              (P.com.toScheme hM).hidingExperiment R₀ true]) +
        (zkAdv P.nizk (spendRel w b P) (zkReduction w b P rule k (lrAdv true A)) +
          ((2 * q : ℕ) : ℝ≥0) *
            Adv[(P.com.toScheme hM).hidingExperiment R₁ false,
              (P.com.toScheme hM).hidingExperiment R₁ true]) :=
  (pCredAdv_le (voleAct w b P) rule hrule k A).trans
    (add_le_add
      (actSimAdv_voleAct_le_hiding w hw b P rule k (isQueryBounded_lrAdv false hA))
      (actSimAdv_voleAct_le_hiding w hw b P rule k (isQueryBounded_lrAdv true hA)))

/-- **`P_CRED` for 16-bit VOLE-ACT (`U16`) with full bindings.** -/
theorem pCredAdv_voleAct_u16_le (P : VoleActPrims 16 V) (rule : PairRule)
    (hrule : rule ≠ .individual) (k : ℕ) (A : PrivAdversary 16 (voleActTypes V) k) :
    pCredAdv (voleAct 16 .full P) rule k A ≤
      (zkAdv P.nizk (spendRel 16 .full P) (zkReduction 16 .full P rule k (lrAdv false A)) +
          hideAdv P.com (hideReduction 16 .full P rule k (lrAdv false A))) +
        (zkAdv P.nizk (spendRel 16 .full P) (zkReduction 16 .full P rule k (lrAdv true A)) +
          hideAdv P.com (hideReduction 16 .full P rule k (lrAdv true A))) :=
  pCredAdv_voleAct_le 16 .full P rule hrule k A

omit [Inhabited V.Opn] in
/-- Each zero-knowledge reduction of `pCredAdv_voleAct_le` makes at most `2 * q` proving queries
when `A` makes at most `q` queries. -/
theorem isQueryBounded_zkReduction_lrAdv (w : ℕ) (b : Binding) (P : VoleActPrims w V)
    (rule : PairRule) (k : ℕ) (bit : Bool) {A : PrivAdversary w (voleActTypes V) k} {q : ℕ}
    (hA : ∀ pp, (A pp).IsQueryBounded q) (crs : V.CRS) :
    (zkReduction w b P rule k (lrAdv bit A) crs).IsQueryBounded (2 * q) :=
  isQueryBounded_zkReduction w b P rule k (lrAdv bit A) (isQueryBounded_lrAdv bit hA) crs

/-- Each hiding reduction of `pCredAdv_voleAct_le` makes at most `2 * q` commitment queries when
`A` makes at most `q` queries. -/
theorem isQueryBounded_hideReduction_lrAdv (w : ℕ) (b : Binding) (P : VoleActPrims w V)
    (rule : PairRule) (k : ℕ) (bit : Bool) {A : PrivAdversary w (voleActTypes V) k} {q : ℕ}
    (hA : ∀ pp, (A pp).IsQueryBounded q) (ck : V.CK) :
    (hideReduction w b P rule k (lrAdv bit A) ck).IsQueryBounded (2 * q) :=
  isQueryBounded_hideReduction w b P rule k (lrAdv bit A) (isQueryBounded_lrAdv bit hA) ck

end Privacy

/-! ### Conservation, unforgeability, single-use, and revocation -/

section Security

variable {V : VoleActTypes} [Inhabited V.Ctx] [DecidableEq V.Com] [Fintype V.Nf] [Inhabited V.Nf]
  [Fintype V.Salt] [Nonempty V.Salt] [DecidableEq V.Ctx] [DecidableEq V.Nf]

/-- **`S5` for VOLE-ACT.** For every fixed `pp`, in the `n`-Moderator `consGame` with corruption,
the `ENNReal` `PMF.toOuterMeasure` probability that any Moderator's oracle-enforced `modOracle`
ledger accepts a nullifier twice in one context is zero (including after `corrupt` leaks `sk`; a
real-world malicious Moderator need not enforce its own nullifier store). -/
theorem s5_voleAct_prob (w : ℕ) (P : VoleActPrims w V) (pp : V.CK × V.CRS) (n : ℕ)
    (A : (Fin n → V.SPK) → ProbOracleComp
      (MultiQuery.Reply (n := n) (ModQuery.Reply (w := w) (T := voleActTypes V)) (V.SPK × V.SSK))
      (Fin n × V.Ctx)) :
    ((multiGame n (consGame (voleAct w .full P).toActScheme pp) (·.sk)).law A).toOuterMeasure
      {z | ∃ m ctx nf, 1 < (z.2.inst m).ledger.accepted ctx nf} = 0 :=
  s5_single_use_prob (voleAct w .full P).toActScheme pp n A

/-- Each knowledge-soundness reduction of `s4_voleAct` and `h2_voleAct` outputs at most `q` proofs
when `A` makes at most `q` queries. -/
theorem length_le_of_mem_support_s4_ksReduction (w : ℕ) (P : VoleActPrims w V) (n : ℕ) (m : Fin n)
    {A : MultiConsAdversary w (voleActTypes V) n} {q : ℕ}
    (hA : ∀ pp pks, (A pp pks).IsQueryBounded q) (crs : V.CRS) :
    ∀ proofs ∈ (ProbComp.eval (consKsReduction w P
      (multiConsReduction (voleAct w .full P).toActScheme n m A) crs)).support,
      proofs.length ≤ q :=
  length_le_of_mem_support_consKsReduction w P
    (isQueryBounded_multiConsReduction (voleAct w .full P).toActScheme n m hA) crs

/-- Each knowledge-soundness reduction of `s4_binary_voleAct` outputs at most `q` proofs when `A`
makes at most `q` queries. -/
theorem length_le_of_mem_support_s4_binary_ksReduction (P : VoleActPrims 16 V) (n : ℕ) (m : Fin n)
    {A : MultiBinAdversary (voleActTypes V) n} {q : ℕ}
    (hA : ∀ pp pks, (A pp pks).IsQueryBounded q) (crs : V.CRS) :
    ∀ proofs ∈ (ProbComp.eval (consKsReduction 16 P
      (multiBinReduction (voleAct 16 .full P).toActScheme n m A).toCons crs)).support,
      proofs.length ≤ q :=
  length_le_of_mem_support_consKsReduction 16 P
    (isQueryBounded_toCons
      (isQueryBounded_multiBinReduction (voleAct 16 .full P).toActScheme n m hA)) crs

/-- Each knowledge-soundness reduction of `s6_voleAct` and `s6_cover_voleAct` outputs at most `q`
proofs when `A` makes at most `q` queries. -/
theorem length_le_of_mem_support_s6_ksReduction (w : ℕ) (P : VoleActPrims w V) (n : ℕ)
    (zero : Bool) (m : Fin n) {A : MultiHonestAdversary w (voleActTypes V) n} {q : ℕ}
    (hA : ∀ pp pks, (A pp pks).IsQueryBounded q) (crs : V.CRS) :
    ∀ proofs ∈ (ProbComp.eval (revKsReduction w P
      (multiHonestReduction (voleAct w .full P).toActScheme n zero m A) crs)).support,
      proofs.length ≤ q :=
  length_le_of_mem_support_revKsReduction w P
    (isQueryBounded_multiHonestReduction (voleAct w .full P).toActScheme n zero m hA) crs

variable {ExtTrap : Type} [DecidableEq V.Salt] [Inhabited V.Opn] [Inhabited V.Sg]

/-- Single-Moderator credit conservation for VOLE-ACT, with the signature term written directly as
`cslib-frontier`'s `Signature.Scheme.eufCmaExperiment` and the binding term as
`Commitment.Scheme.bindingExperiment`. -/
theorem actConservationAdv_voleAct_le_eufCma (w : ℕ) (hw : 1 < 2 ^ w) (P : VoleActPrims w V)
    (extSetup : ProbComp (V.CRS × ExtTrap))
    (E : Extractor V.CRS ExtTrap (SpendStmt V) (SpendWit V) V.Pi)
    (A : ConsAdversary w (voleActTypes V)) :
    actConservationAdv (voleAct w .full P).toActScheme A ≤
      (distAdvantage P.nizk.setup (Prod.fst <$> extSetup) (consCrsDist w P A) : ℝ) +
        ksAdv P.nizk extSetup E (spendRel w .full P) (consKsReduction w P A) +
        Pr[P.sig.eufCmaExperiment (consSigReduction w P extSetup E A)] +
        Pr[(P.com.toScheme (comMsg_nontrivial w hw V)).bindingExperiment
          (consBindReduction w P extSetup E A)] := by
  have h := actConservationAdv_voleAct_le w hw P extSetup E A
  rwa [sigUfAdv, pr_run_sigGame, bindAdv] at h

/-- Single-Moderator credit conservation for VOLE-ACT with an explicit `q` factor in front of
single-proof knowledge soundness `ksOneAdv` for a `q`-query-bounded adversary `A`. -/
theorem actConservationAdv_voleAct_le_ksOne (w : ℕ) (hw : 1 < 2 ^ w) (P : VoleActPrims w V)
    (extSetup : ProbComp (V.CRS × ExtTrap))
    (E : Extractor V.CRS ExtTrap (SpendStmt V) (SpendWit V) V.Pi)
    {A : ConsAdversary w (voleActTypes V)} {q : ℕ}
    (hA : ∀ pp pk, (A pp pk).IsQueryBounded q) :
    actConservationAdv (voleAct w .full P).toActScheme A ≤
      (distAdvantage P.nizk.setup (Prod.fst <$> extSetup) (consCrsDist w P A) : ℝ) +
        (q : ℝ) * ksOneAdv P.nizk extSetup E (spendRel w .full P)
          (guessProof q (consKsReduction w P A)) +
        sigUfAdv P.sig (consSigReduction w P extSetup E A) +
        bindAdv P.com (comMsg_nontrivial w hw V) (consBindReduction w P extSetup E A) := by
  have h := actConservationAdv_voleAct_le w hw P extSetup E A
  have hks := ksAdv_le_mul_ksOneAdv P.nizk extSetup E (spendRel w .full P)
    (consKsReduction w P A) (fun ct _ => length_le_of_mem_support_consKsReduction w P hA ct.1)
  linarith

/-- Single-Moderator unissued-context unforgeability (`H2`) for VOLE-ACT, with the signature term
written directly as `Signature.Scheme.eufCmaExperiment`. -/
theorem actForgeAdv_voleAct_le_eufCma (w : ℕ) (P : VoleActPrims w V)
    (extSetup : ProbComp (V.CRS × ExtTrap))
    (E : Extractor V.CRS ExtTrap (SpendStmt V) (SpendWit V) V.Pi)
    (A : ConsAdversary w (voleActTypes V)) :
    actForgeAdv (voleAct w .full P).toActScheme A ≤
      (distAdvantage P.nizk.setup (Prod.fst <$> extSetup) (forgeCrsDist w P A) : ℝ) +
        ksAdv P.nizk extSetup E (spendRel w .full P) (consKsReduction w P A) +
        Pr[P.sig.eufCmaExperiment (forgeSigReduction w P extSetup E A)] := by
  have h := actForgeAdv_voleAct_le w P extSetup E A
  rwa [sigUfAdv, pr_run_sigGame] at h

/-- Single-Moderator unissued-context unforgeability (`H2`) for VOLE-ACT with an explicit `q`
factor in front of single-proof knowledge soundness `ksOneAdv` for a `q`-query-bounded `A`. -/
theorem actForgeAdv_voleAct_le_ksOne (w : ℕ) (P : VoleActPrims w V)
    (extSetup : ProbComp (V.CRS × ExtTrap))
    (E : Extractor V.CRS ExtTrap (SpendStmt V) (SpendWit V) V.Pi)
    {A : ConsAdversary w (voleActTypes V)} {q : ℕ}
    (hA : ∀ pp pk, (A pp pk).IsQueryBounded q) :
    actForgeAdv (voleAct w .full P).toActScheme A ≤
      (distAdvantage P.nizk.setup (Prod.fst <$> extSetup) (forgeCrsDist w P A) : ℝ) +
        (q : ℝ) * ksOneAdv P.nizk extSetup E (spendRel w .full P)
          (guessProof q (consKsReduction w P A)) +
        sigUfAdv P.sig (forgeSigReduction w P extSetup E A) := by
  have h := actForgeAdv_voleAct_le w P extSetup E A
  have hks := ksAdv_le_mul_ksOneAdv P.nizk extSetup E (spendRel w .full P)
    (consKsReduction w P A) (fun ct _ => length_le_of_mem_support_consKsReduction w P hA ct.1)
  linarith

/-- Single-Moderator zero-balance revocation soundness for VOLE-ACT, with the signature term written
directly as `Signature.Scheme.eufCmaExperiment` and the binding term as
`Commitment.Scheme.bindingExperiment`. -/
theorem actHonestZeroForgeAdv_voleAct_le_eufCma (w : ℕ) (hw : 1 < 2 ^ w) (P : VoleActPrims w V)
    (hsig : P.sig.Correct) (extSetup : ProbComp (V.CRS × ExtTrap))
    (E : Extractor V.CRS ExtTrap (SpendStmt V) (SpendWit V) V.Pi)
    (A : HonestAdversary w (voleActTypes V)) :
    actHonestZeroForgeAdv (voleAct w .full P).toActScheme A ≤
      (distAdvantage P.nizk.setup (Prod.fst <$> extSetup) (revCrsDist w P A) : ℝ) +
        ksAdv P.nizk extSetup E (spendRel w .full P) (revKsReduction w P A) +
        Pr[P.sig.eufCmaExperiment (revSigReduction w P extSetup E A)] +
        Pr[(P.com.toScheme (comMsg_nontrivial w hw V)).bindingExperiment
          (revBindReduction w P extSetup E A)] := by
  have h := actHonestZeroForgeAdv_voleAct_le w hw P hsig extSetup E A
  rwa [sigUfAdv, pr_run_sigGame, bindAdv] at h

/-- Single-Moderator zero-balance revocation soundness for VOLE-ACT with an explicit `q` factor in
front of single-proof knowledge soundness `ksOneAdv` for a `q`-query-bounded adversary `A`. -/
theorem actHonestZeroForgeAdv_voleAct_le_ksOne (w : ℕ) (hw : 1 < 2 ^ w) (P : VoleActPrims w V)
    (hsig : P.sig.Correct) (extSetup : ProbComp (V.CRS × ExtTrap))
    (E : Extractor V.CRS ExtTrap (SpendStmt V) (SpendWit V) V.Pi)
    {A : HonestAdversary w (voleActTypes V)} {q : ℕ}
    (hA : ∀ pp pk, (A pp pk).IsQueryBounded q) :
    actHonestZeroForgeAdv (voleAct w .full P).toActScheme A ≤
      (distAdvantage P.nizk.setup (Prod.fst <$> extSetup) (revCrsDist w P A) : ℝ) +
        (q : ℝ) * ksOneAdv P.nizk extSetup E (spendRel w .full P)
          (guessProof q (revKsReduction w P A)) +
        sigUfAdv P.sig (revSigReduction w P extSetup E A) +
        bindAdv P.com (comMsg_nontrivial w hw V) (revBindReduction w P extSetup E A) := by
  have h := actHonestZeroForgeAdv_voleAct_le w hw P hsig extSetup E A
  have hks := ksAdv_le_mul_ksOneAdv P.nizk extSetup E (spendRel w .full P)
    (revKsReduction w P A) (fun ct _ => length_le_of_mem_support_revKsReduction w P hA ct.1)
  linarith

/-- **`S4` for VOLE-ACT.** For `1 < 2 ^ w`, in the `n`-Moderator `consGame` with adaptive
Moderator corruption, the probability that the adversary-named `(m, ctx)` at the end of the run
has `m` uncorrupted and `spent ctx > granted ctx + refunded ctx` is at most the sum over
`m : Fin n` of the four primitive advantages under `extSetup`. -/
theorem s4_voleAct (w : ℕ) (hw : 1 < 2 ^ w) (P : VoleActPrims w V)
    (extSetup : ProbComp (V.CRS × ExtTrap))
    (E : Extractor V.CRS ExtTrap (SpendStmt V) (SpendWit V) V.Pi) (n : ℕ)
    (A : MultiConsAdversary w (voleActTypes V) n) :
    Pr[multiConsExperiment (voleAct w .full P).toActScheme n A] ≤
      ∑ m : Fin n,
        ((distAdvantage P.nizk.setup (Prod.fst <$> extSetup)
            (consCrsDist w P (multiConsReduction (voleAct w .full P).toActScheme n m A)) : ℝ) +
          ksAdv P.nizk extSetup E (spendRel w .full P)
            (consKsReduction w P (multiConsReduction (voleAct w .full P).toActScheme n m A)) +
          sigUfAdv P.sig
            (consSigReduction w P extSetup E
              (multiConsReduction (voleAct w .full P).toActScheme n m A)) +
          bindAdv P.com (comMsg_nontrivial w hw V)
            (consBindReduction w P extSetup E
              (multiConsReduction (voleAct w .full P).toActScheme n m A))) :=
  (s4_credit_conservation (voleAct w .full P).toActScheme n A).trans
    (Finset.sum_le_sum fun _ _ => actConservationAdv_voleAct_le w hw P extSetup E _)

/-- **`S4` for 16-bit VOLE-ACT (`U16`).** -/
theorem s4_voleAct_u16 (P : VoleActPrims 16 V) (extSetup : ProbComp (V.CRS × ExtTrap))
    (E : Extractor V.CRS ExtTrap (SpendStmt V) (SpendWit V) V.Pi) (n : ℕ)
    (A : MultiConsAdversary 16 (voleActTypes V) n) :
    Pr[multiConsExperiment (voleAct 16 .full P).toActScheme n A] ≤
      ∑ m : Fin n,
        ((distAdvantage P.nizk.setup (Prod.fst <$> extSetup)
            (consCrsDist 16 P (multiConsReduction (voleAct 16 .full P).toActScheme n m A)) : ℝ) +
          ksAdv P.nizk extSetup E (spendRel 16 .full P)
            (consKsReduction 16 P (multiConsReduction (voleAct 16 .full P).toActScheme n m A)) +
          sigUfAdv P.sig
            (consSigReduction 16 P extSetup E
              (multiConsReduction (voleAct 16 .full P).toActScheme n m A)) +
          bindAdv P.com (comMsg_nontrivial 16 (by decide) V)
            (consBindReduction 16 P extSetup E
              (multiConsReduction (voleAct 16 .full P).toActScheme n m A))) :=
  s4_voleAct 16 (by decide) P extSetup E n A

/-- **`H2` for VOLE-ACT.** For the `(m, ctx)` named by `A` at the end of the `n`-Moderator
`forgeGame`, the probability that `m` is uncorrupted, has `issuedCount ctx = 0`, and accepted at
least one presentation in `ctx` (including `s = 0` and `s = 0 → refund` bootstrapping) is at most
the sum over `m : Fin n` of three primitive advantages (`distAdvantage`, `ksAdv`, `sigUfAdv`; no
`bindAdv` or `1 < 2 ^ w` needed). Contexts with `issuedCount ctx > 0` are not covered. -/
theorem h2_voleAct (w : ℕ) (P : VoleActPrims w V) (extSetup : ProbComp (V.CRS × ExtTrap))
    (E : Extractor V.CRS ExtTrap (SpendStmt V) (SpendWit V) V.Pi) (n : ℕ)
    (A : MultiConsAdversary w (voleActTypes V) n) :
    Pr[multiForgeExperiment (voleAct w .full P).toActScheme n A] ≤
      ∑ m : Fin n,
        ((distAdvantage P.nizk.setup (Prod.fst <$> extSetup)
            (forgeCrsDist w P (multiConsReduction (voleAct w .full P).toActScheme n m A)) : ℝ) +
          ksAdv P.nizk extSetup E (spendRel w .full P)
            (consKsReduction w P (multiConsReduction (voleAct w .full P).toActScheme n m A)) +
          sigUfAdv P.sig
            (forgeSigReduction w P extSetup E
              (multiConsReduction (voleAct w .full P).toActScheme n m A))) :=
  (h2_unforgeability (voleAct w .full P).toActScheme n A).trans
    (Finset.sum_le_sum fun _ _ => actForgeAdv_voleAct_le w P extSetup E _)

/-- **Binary `S4` for VOLE-ACT.** In the two-valued `ok`/`blocked` specialization of 16-bit
VOLE-ACT, for the `(m, ctx)` named by `A` at the end of the run, the probability that `m` is
uncorrupted and accepted more presentations in the named context `ctx` than it issued Credentials
as `ok` there (at initial issuance or as a replacement) is at most the sum over `m : Fin n` of the
four primitive advantages under `extSetup`. -/
theorem s4_binary_voleAct (P : VoleActPrims 16 V) (extSetup : ProbComp (V.CRS × ExtTrap))
    (E : Extractor V.CRS ExtTrap (SpendStmt V) (SpendWit V) V.Pi) (n : ℕ)
    (A : MultiBinAdversary (voleActTypes V) n) :
    Pr[multiBinExperiment (voleAct 16 .full P).toActScheme n A] ≤
      ∑ m : Fin n,
        ((distAdvantage P.nizk.setup (Prod.fst <$> extSetup)
            (consCrsDist 16 P
              (multiBinReduction (voleAct 16 .full P).toActScheme n m A).toCons) : ℝ) +
          ksAdv P.nizk extSetup E (spendRel 16 .full P)
            (consKsReduction 16 P
              (multiBinReduction (voleAct 16 .full P).toActScheme n m A).toCons) +
          sigUfAdv P.sig
            (consSigReduction 16 P extSetup E
              (multiBinReduction (voleAct 16 .full P).toActScheme n m A).toCons) +
          bindAdv P.com (comMsg_nontrivial 16 (by decide) V)
            (consBindReduction 16 P extSetup E
              (multiBinReduction (voleAct 16 .full P).toActScheme n m A).toCons)) :=
  (s4_binary (voleAct 16 .full P).toActScheme n A).trans
    (Finset.sum_le_sum fun _ _ => actConservationAdv_voleAct_le 16 (by decide) P extSetup E _)

/-- Each signature-forgery reduction of `s4_voleAct` makes at most as many signing queries as `A`
makes queries. -/
theorem isQueryBounded_s4_sigReduction (w : ℕ) (P : VoleActPrims w V)
    (extSetup : ProbComp (V.CRS × ExtTrap))
    (E : Extractor V.CRS ExtTrap (SpendStmt V) (SpendWit V) V.Pi) (n : ℕ) (m : Fin n)
    {A : MultiConsAdversary w (voleActTypes V) n} {q : ℕ}
    (hA : ∀ pp pks, (A pp pks).IsQueryBounded q) (pk : V.SPK) :
    (consSigReduction w P extSetup E
      (multiConsReduction (voleAct w .full P).toActScheme n m A) pk).IsQueryBounded q :=
  isQueryBounded_consSigReduction w P extSetup E
    (isQueryBounded_multiConsReduction (voleAct w .full P).toActScheme n m hA) pk

/-- Each signature-forgery reduction of `h2_voleAct` makes at most as many signing queries as `A`
makes queries. -/
theorem isQueryBounded_h2_sigReduction (w : ℕ) (P : VoleActPrims w V)
    (extSetup : ProbComp (V.CRS × ExtTrap))
    (E : Extractor V.CRS ExtTrap (SpendStmt V) (SpendWit V) V.Pi) (n : ℕ) (m : Fin n)
    {A : MultiConsAdversary w (voleActTypes V) n} {q : ℕ}
    (hA : ∀ pp pks, (A pp pks).IsQueryBounded q) (pk : V.SPK) :
    (forgeSigReduction w P extSetup E
      (multiConsReduction (voleAct w .full P).toActScheme n m A) pk).IsQueryBounded q :=
  isQueryBounded_forgeSigReduction w P extSetup E
    (isQueryBounded_multiConsReduction (voleAct w .full P).toActScheme n m hA) pk

/-- Each signature-forgery reduction of `s4_binary_voleAct` makes at most as many signing queries
as `A` makes queries. -/
theorem isQueryBounded_s4_binary_sigReduction (P : VoleActPrims 16 V)
    (extSetup : ProbComp (V.CRS × ExtTrap))
    (E : Extractor V.CRS ExtTrap (SpendStmt V) (SpendWit V) V.Pi) (n : ℕ) (m : Fin n)
    {A : MultiBinAdversary (voleActTypes V) n} {q : ℕ}
    (hA : ∀ pp pks, (A pp pks).IsQueryBounded q) (pk : V.SPK) :
    (consSigReduction 16 P extSetup E
      (multiBinReduction (voleAct 16 .full P).toActScheme n m A).toCons pk).IsQueryBounded q :=
  isQueryBounded_consSigReduction 16 P extSetup E
    (isQueryBounded_toCons
      (isQueryBounded_multiBinReduction (voleAct 16 .full P).toActScheme n m hA)) pk

/-- **`S6` for VOLE-ACT (`zero = true`).** For `1 < 2 ^ w` and `P.sig.Correct`, in the
`n`-Moderator `honestGame` (no raw `issue` even for `c = 0`, no `update` on `submit` even for
`r = 0`, `present` gated on `Balance.update`) with adaptive corruption, the probability that the
adversary-named `m` is uncorrupted and accepted a positive-amount submission satisfying
`SpendsRevoked` on `m`'s *final* `st.notes` (all matching honest notes in the same context have
balance zero, excluding nullifier collisions with positive-balance honest notes, even issued later)
is at most the sum over `m : Fin n` of the four primitive advantages under `extSetup`. -/
theorem s6_voleAct (w : ℕ) (hw : 1 < 2 ^ w) (P : VoleActPrims w V) (hsig : P.sig.Correct)
    (extSetup : ProbComp (V.CRS × ExtTrap))
    (E : Extractor V.CRS ExtTrap (SpendStmt V) (SpendWit V) V.Pi) (n : ℕ)
    (A : MultiHonestAdversary w (voleActTypes V) n) :
    Pr[multiHonestExperiment (voleAct w .full P).toActScheme n true A] ≤
      ∑ m : Fin n,
        ((distAdvantage P.nizk.setup (Prod.fst <$> extSetup)
            (revCrsDist w P
              (multiHonestReduction (voleAct w .full P).toActScheme n true m A)) : ℝ) +
          ksAdv P.nizk extSetup E (spendRel w .full P)
            (revKsReduction w P
              (multiHonestReduction (voleAct w .full P).toActScheme n true m A)) +
          sigUfAdv P.sig
            (revSigReduction w P extSetup E
              (multiHonestReduction (voleAct w .full P).toActScheme n true m A)) +
          bindAdv P.com (comMsg_nontrivial w hw V)
            (revBindReduction w P extSetup E
              (multiHonestReduction (voleAct w .full P).toActScheme n true m A))) :=
  (s6_revocation_sticks (voleAct w .full P).toActScheme n A).trans
    (Finset.sum_le_sum fun _ _ => actHonestZeroForgeAdv_voleAct_le w hw P hsig extSetup E _)

/-- **`S6` for 16-bit VOLE-ACT (`U16`).** -/
theorem s6_voleAct_u16 (P : VoleActPrims 16 V) (hsig : P.sig.Correct)
    (extSetup : ProbComp (V.CRS × ExtTrap))
    (E : Extractor V.CRS ExtTrap (SpendStmt V) (SpendWit V) V.Pi) (n : ℕ)
    (A : MultiHonestAdversary 16 (voleActTypes V) n) :
    Pr[multiHonestExperiment (voleAct 16 .full P).toActScheme n true A] ≤
      ∑ m : Fin n,
        ((distAdvantage P.nizk.setup (Prod.fst <$> extSetup)
            (revCrsDist 16 P
              (multiHonestReduction (voleAct 16 .full P).toActScheme n true m A)) : ℝ) +
          ksAdv P.nizk extSetup E (spendRel 16 .full P)
            (revKsReduction 16 P
              (multiHonestReduction (voleAct 16 .full P).toActScheme n true m A)) +
          sigUfAdv P.sig
            (revSigReduction 16 P extSetup E
              (multiHonestReduction (voleAct 16 .full P).toActScheme n true m A)) +
          bindAdv P.com (comMsg_nontrivial 16 (by decide) V)
            (revBindReduction 16 P extSetup E
              (multiHonestReduction (voleAct 16 .full P).toActScheme n true m A))) :=
  s6_voleAct 16 (by decide) P hsig extSetup E n A

/-- **Stronger `S6` (honest-Credential coverage, `zero = false`) for VOLE-ACT.** For `1 < 2 ^ w`
and `P.sig.Correct`, at the adversary-named Moderator `m` in the `n`-Moderator `honestGame` (under
`HonestQuery`'s oracle restrictions), the probability that `m` is uncorrupted and accepted a
submission not covered by any honest Credential in `m`'s *final* `st.notes` with the same context,
nullifier, and sufficient balance is at most the sum over `m : Fin n` of the four primitive
advantages under `extSetup`. -/
theorem s6_cover_voleAct (w : ℕ) (hw : 1 < 2 ^ w) (P : VoleActPrims w V) (hsig : P.sig.Correct)
    (extSetup : ProbComp (V.CRS × ExtTrap))
    (E : Extractor V.CRS ExtTrap (SpendStmt V) (SpendWit V) V.Pi) (n : ℕ)
    (A : MultiHonestAdversary w (voleActTypes V) n) :
    Pr[multiHonestExperiment (voleAct w .full P).toActScheme n false A] ≤
      ∑ m : Fin n,
        ((distAdvantage P.nizk.setup (Prod.fst <$> extSetup)
            (revCrsDist w P
              (multiHonestReduction (voleAct w .full P).toActScheme n false m A)) : ℝ) +
          ksAdv P.nizk extSetup E (spendRel w .full P)
            (revKsReduction w P
              (multiHonestReduction (voleAct w .full P).toActScheme n false m A)) +
          sigUfAdv P.sig
            (revSigReduction w P extSetup E
              (multiHonestReduction (voleAct w .full P).toActScheme n false m A)) +
          bindAdv P.com (comMsg_nontrivial w hw V)
            (revBindReduction w P extSetup E
              (multiHonestReduction (voleAct w .full P).toActScheme n false m A))) :=
  (s6_honest_credentials_cover (voleAct w .full P).toActScheme n A).trans
    (Finset.sum_le_sum fun _ _ => actHonestForgeAdv_voleAct_le w hw P hsig extSetup E _)

/-- Each signature-forgery reduction of `s6_voleAct` and `s6_cover_voleAct` makes at most as many
signing queries as `A` makes queries. -/
theorem isQueryBounded_s6_sigReduction (w : ℕ) (P : VoleActPrims w V)
    (extSetup : ProbComp (V.CRS × ExtTrap))
    (E : Extractor V.CRS ExtTrap (SpendStmt V) (SpendWit V) V.Pi) (n : ℕ) (zero : Bool)
    (m : Fin n) {A : MultiHonestAdversary w (voleActTypes V) n} {q : ℕ}
    (hA : ∀ pp pks, (A pp pks).IsQueryBounded q) (pk : V.SPK) :
    (revSigReduction w P extSetup E
      (multiHonestReduction (voleAct w .full P).toActScheme n zero m A) pk).IsQueryBounded q :=
  isQueryBounded_revSigReduction w P extSetup E
    (isQueryBounded_multiHonestReduction (voleAct w .full P).toActScheme n zero m hA) pk

end Security

/-! ### Stored-Credential authenticity (`H2` at `finalizeIssue`) -/

section StoredCred

variable {V : VoleActTypes} [Inhabited V.Ctx] [DecidableEq V.Com] [DecidableEq V.Ctx]
  [DecidableEq V.Nf] [DecidableEq V.Salt] [Fintype V.Nf] [Inhabited V.Nf] [Fintype V.Salt]
  [Nonempty V.Salt]

/-- Output of a stored-Credential authenticity adversary: a candidate `(ctx, c, ist, resp)` passed
to `voleAct.finalizeIssue`. -/
abbrev StoredCredOut (w : ℕ) (V : VoleActTypes) : Type :=
  V.Ctx × Balance w × VIssueState V × (V.Salt × V.Sg)

/-- Adversary interacting with a VOLE-ACT Moderator's `ModQuery` oracle (`issue`, `spend`, `refund`)
and attempting to cause `finalizeIssue` to accept a Credential tag never issued by `issue`. -/
abbrev StoredCredAdversary (w : ℕ) (V : VoleActTypes) : Type :=
  (V.CK × V.CRS) → V.SPK →
    ProbOracleComp (ModQuery.Reply (w := w) (T := voleActTypes V)) (StoredCredOut w V)

/-- State of `storedCredGame`: the public parameters, Moderator signing key pair, `Ledger`, all
signed 5-tuple tags (newest first), and the `(com, salt, ctx, c)` tuples signed specifically during
initial `issue` queries. -/
structure StoredCredState (w : ℕ) (V : VoleActTypes) where
  /-- Public parameters `(ck, crs)`. -/
  pp : V.CK × V.CRS
  /-- Moderator signature key pair `(pk, ssk)`. -/
  keys : V.SPK × V.SSK
  /-- Moderator ledger (matching `modOracle`). -/
  ledger : Ledger (voleActTypes V)
  /-- Every `TagMsg` signed by `issue` or `refund`, newest first. -/
  signed : List (TagMsg w V)
  /-- Every `(com, salt, ctx, c)` signed by an initial `issue` query, newest first. -/
  issued : List (V.Com × V.Salt × V.Ctx × Balance w)

/-- The `storedCredGame` oracle: behaves identically to `modOracle (voleAct w .full P).toActScheme`
(see `storedCredOracle_map_modOracle`) while logging signed tags and initial issuances. -/
noncomputable def storedCredOracle (w : ℕ) (P : VoleActPrims w V) :
    (q : ModQuery w (voleActTypes V)) → StateT (StoredCredState w V) ProbComp q.Reply
  | .issue ctx c req => fun st => do
    let salt ← ProbComp.uniform V.Salt
    let τ := tagMsg .full req salt true ctx c
    let σ ← P.sig.sign st.keys.2 τ
    pure (some (salt, σ),
      { st with
        ledger := st.ledger.grant ctx c.val
        signed := τ :: st.signed
        issued := (req, salt, ctx, c) :: st.issued })
  | .spend ctx chal s pres => fun st =>
    match (voleAct w .full P).verify st.pp st.keys ctx chal pres with
    | none => pure (none, st)
    | some (nf, s') =>
      if s' = s ∧ (ctx, nf) ∉ st.ledger.seen then
        pure (some (nf, st.ledger.pending.length),
          { st with ledger := st.ledger.accept ctx nf s pres })
      else pure (none, st)
  | .refund h r => fun st =>
    match st.ledger.pending[h]? with
    | some (some (ctx, pres)) =>
      if hr : r < 2 ^ w then do
        let salt ← ProbComp.uniform V.Salt
        let τ := tagMsg .full pres.2.2.1 salt false ctx ⟨r, hr⟩
        let σ ← P.sig.sign st.keys.2 τ
        pure (some (r, salt, σ),
          { st with
            ledger := st.ledger.refund h ctx r
            signed := τ :: st.signed })
      else pure (none, st)
    | _ => pure (none, st)

omit [DecidableEq V.Salt] in
/-- Projecting out the tag logs from `storedCredOracle` gives `modOracle` of `voleAct w .full P`
with the exact same distribution. -/
theorem storedCredOracle_map_modOracle (w : ℕ) (P : VoleActPrims w V)
    (q : ModQuery w (voleActTypes V)) (st : StoredCredState w V) :
    (ProbComp.eval (storedCredOracle w P q st)).map
        (Prod.map id fun s => (⟨s.keys, s.ledger⟩ : ModState (voleActTypes V))) =
      ProbComp.eval (modOracle (voleAct w .full P).toActScheme st.pp q ⟨st.keys, st.ledger⟩) := by
  cases q with
  | issue ctx c req =>
    simp only [storedCredOracle, modOracle, voleAct, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.map_bind, PMF.pure_map, PMF.bind_bind, PMF.pure_bind]
    rfl
  | spend ctx chal s pres =>
    simp only [storedCredOracle, modOracle]
    cases (voleAct w .full P).verify st.pp st.keys ctx chal pres with
    | none => simp [PMF.pure_map]
    | some ns =>
      rcases ns with ⟨nf, s'⟩
      dsimp only
      split_ifs <;> simp [PMF.pure_map]
  | refund h r =>
    simp only [storedCredOracle, modOracle, voleAct]
    rcases st.ledger.pending[h]? with _ | _ | ⟨ctx, pres⟩
    · simp [PMF.pure_map]
    · simp [PMF.pure_map]
    · dsimp only
      split_ifs
      · simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind, PMF.pure_map,
          PMF.bind_bind, PMF.pure_bind]
        rfl
      · simp [PMF.pure_map]

/-- **Stored-Credential authenticity game (`H2` at `finalizeIssue`).** The adversary wins if
`voleAct.finalizeIssue` accepts its output `(ctx, c, ist, resp)` even though the Moderator never
signed `(ist.com, resp.1, ctx, c)` in an initial `issue` query (even after arbitrary `issue`,
`spend`, and `refund` queries in the same or other contexts). -/
noncomputable def storedCredGame (w : ℕ) (P : VoleActPrims w V) :
    OracleGame (ModQuery.Reply (w := w) (T := voleActTypes V)) (StoredCredState w V)
      ((V.CK × V.CRS) × V.SPK) (StoredCredOut w V) where
  init := do
    let pp ← (voleAct w .full P).setup
    let keys ← P.sig.keyGen
    pure ((pp, keys.1), ⟨pp, keys, Ledger.empty, [], []⟩)
  oracle := storedCredOracle w P
  finish out st :=
    ((voleAct w .full P).finalizeIssue st.pp st.keys.1 out.1 out.2.1 out.2.2.1 out.2.2.2).isSome &&
      decide ((out.2.2.1.com, out.2.2.2.1, out.1, out.2.1) ∉ st.issued)

/-- Reduction from `storedCredGame` to `sigGame P.sig` (uses `pk` directly for `voleAct`'s public
`verify`, and queries the signing oracle once per `issue` or in-range `refund`). -/
noncomputable def storedCredRed (w : ℕ) (P : VoleActPrims w V) :
    Reduction (ModQuery.Reply (w := w) (T := voleActTypes V)) (fun _ : TagMsg w V => V.Sg)
      ((V.CK × V.CRS) × V.SPK × Ledger (voleActTypes V))
      ((V.CK × V.CRS) × V.SPK) V.SPK (StoredCredOut w V) (TagMsg w V × V.Sg) where
  init pk := do
    let pp ← (voleAct w .full P).setup
    pure ((pp, pk), (pp, pk, Ledger.empty))
  handler
    | .issue ctx c req => fun (pp, pk, l) => do
      let salt ← ProbOracleComp.sample (ProbComp.uniform V.Salt)
      let σ ← ProbOracleComp.query (spec := fun _ : TagMsg w V => V.Sg)
        (tagMsg .full req salt true ctx c)
      pure (some (salt, σ), (pp, pk, l.grant ctx c.val))
    | .spend ctx chal s pres => fun (pp, pk, l) =>
      if pres.2.1 < 2 ^ w ∧
          P.nizk.verify pp.2 ⟨pp.1, pk, ctx, chal, pres.1, pres.2.1, pres.2.2.1⟩
            pres.2.2.2 = true then
        if pres.2.1 = s ∧ (ctx, pres.1) ∉ l.seen then
          pure (some (pres.1, l.pending.length), (pp, pk, l.accept ctx pres.1 s pres))
        else pure (none, (pp, pk, l))
      else pure (none, (pp, pk, l))
    | .refund h r => fun (pp, pk, l) =>
      match l.pending[h]? with
      | some (some (ctx, pres)) =>
        if hr : r < 2 ^ w then do
          let salt ← ProbOracleComp.sample (ProbComp.uniform V.Salt)
          let σ ← ProbOracleComp.query (spec := fun _ : TagMsg w V => V.Sg)
            (tagMsg .full pres.2.2.1 salt false ctx ⟨r, hr⟩)
          pure (some (r, salt, σ), (pp, pk, l.refund h ctx r))
        else pure (none, (pp, pk, l))
      | _ => pure (none, (pp, pk, l))
  out o _ := (tagMsg .full o.2.2.1.com o.2.2.2.1 true o.1 o.2.1, o.2.2.2.2)

/-- Explicit EUF-CMA forger produced from a `StoredCredAdversary`. -/
noncomputable def storedCredSigReduction (w : ℕ) (P : VoleActPrims w V)
    (A : StoredCredAdversary w V) : Signature.Forger V.SPK (TagMsg w V) V.Sg :=
  (storedCredRed w P).adv fun pub => A pub.1 pub.2

omit [DecidableEq V.Salt] in
/-- `storedCredSigReduction` makes at most as many signing queries as `A` makes `ModQuery`
queries. -/
theorem isQueryBounded_storedCredSigReduction (w : ℕ) (P : VoleActPrims w V)
    {A : StoredCredAdversary w V} {q : ℕ} (hA : ∀ pp pk, (A pp pk).IsQueryBounded q)
    (pk : V.SPK) : (storedCredSigReduction w P A pk).IsQueryBounded q := by
  have h := (storedCredRed w P).isQueryBounded_adv (k := 1) (fun qr ⟨pp, pk', l⟩ => ?_)
    (fun pub => hA pub.1 pub.2) pk
  · rwa [Nat.one_mul] at h
  · cases qr with
    | issue _ _ _ =>
      exact ProbOracleComp.isCostBounded_sample_bind fun _ =>
        (ProbOracleComp.IsQueryBounded.query _).bind fun _ => .pure _ 0
    | spend _ _ _ _ =>
      dsimp only [storedCredRed]
      split_ifs <;> exact .pure _ 1
    | refund idx r =>
      dsimp only [storedCredRed]
      rcases l.pending[idx]? with _ | _ | ⟨_, _⟩
      · exact .pure _ 1
      · exact .pure _ 1
      · dsimp only
        split_ifs
        · exact ProbOracleComp.isCostBounded_sample_bind fun _ =>
            (ProbOracleComp.IsQueryBounded.query _).bind fun _ => .pure _ 0
        · exact .pure _ 1

/-- **Stored-Credential authenticity (`H2`) for VOLE-ACT.** In the single-Moderator
`storedCredGame`, an adversary querying `issue`, `spend`, and `refund` oracles cannot make
`voleAct.finalizeIssue` accept a Credential whose `(com, salt, ctx, c)` was never signed by an
initial `issue` query, except with probability at most
`sigUfAdv P.sig (storedCredSigReduction w P A)`. (In particular, `refund` signatures carry
`is_init = false` and cannot be passed off as initial issuances.) Scope: single Moderator and
`finalizeIssue` only (not `finalizeUpdate`); `(com, salt, ctx, c)` does not directly cover the
opening `(nf, opn)` or signature `σ`; and `P.sig` absorbs `Tag` collision resistance. -/
theorem voleAct_stored_cred_issued (w : ℕ) (P : VoleActPrims w V) (A : StoredCredAdversary w V) :
    Pr[(storedCredGame w P).run fun pub => A pub.1 pub.2] ≤
      sigUfAdv P.sig (storedCredSigReduction w P A) := by
  let A' : (V.CK × V.CRS) × V.SPK →
      ProbOracleComp (ModQuery.Reply (w := w) (T := voleActTypes V)) (StoredCredOut w V) :=
    fun pub => A pub.1 pub.2
  let rep : StoredCredState w V →
      ((V.CK × V.CRS) × V.SPK × Ledger (voleActTypes V)) × ((V.SPK × V.SSK) × List (TagMsg w V)) :=
    fun st => ((st.pp, st.keys.1, st.ledger), (st.keys, st.signed))
  have hlaw : ((storedCredGame w P).law A').map (Prod.map id rep) =
      ((storedCredRed w P).game (sigGame P.sig)).law A' := by
    refine OracleGame.law_map_of_represent _ _ rep ?_ ?_ A'
    · simp only [storedCredGame, Reduction.game, storedCredRed, sigGame, ProbComp.eval_bind,
        ProbComp.eval_pure, PMF.map_bind, PMF.pure_map, PMF.bind_bind, PMF.pure_bind]
      exact PMF.bind_comm _ _ _
    · intro q st
      have hsign : ∀ {α ρ : Type} (msg : V.Salt → TagMsg w V) (f : V.Salt → V.Sg → α) (r : ρ)
          (s : (V.SPK × V.SSK) × List (TagMsg w V)),
          ProbComp.eval ((fun y : (α × ρ) × _ => (y.1.1, y.1.2, y.2)) <$>
            ((ProbOracleComp.sample (ProbComp.uniform V.Salt) >>= fun salt =>
                ProbOracleComp.query (spec := fun _ : TagMsg w V => V.Sg) (msg salt) >>= fun σ =>
                  pure (f salt σ, r)).runState (sigGame P.sig).oracle).run s) =
          (ProbComp.eval (ProbComp.uniform V.Salt)).bind fun salt =>
            (ProbComp.eval (P.sig.sign s.1.2 (msg salt))).bind fun σ =>
              PMF.pure (f salt σ, r, (s.1, msg salt :: s.2)) := by
        intro α ρ msg f r s
        simp only [ProbOracleComp.runState_bind, ProbOracleComp.runState_sample,
          ProbOracleComp.runState_query, ProbOracleComp.runState_pure, StateT.run_bind,
          StateT.run_lift, StateT.run_pure, bind_assoc, pure_bind, map_bind, map_pure,
          ProbComp.eval_bind, ProbComp.eval_pure]
        simp only [StateT.run, sigGame, ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind,
          PMF.pure_bind]
      cases q with
      | issue ctx c req =>
        refine Eq.trans ?_ (hsign (fun salt => tagMsg .full req salt true ctx c)
          (fun salt σ => some (salt, σ)) (st.pp, st.keys.1, st.ledger.grant ctx c.val)
          (st.keys, st.signed)).symm
        simp only [OracleGame.oracleLaw, storedCredGame, storedCredOracle, ProbComp.eval_bind,
          ProbComp.eval_pure, PMF.map_bind, PMF.pure_map]
        rfl
      | spend ctx chal s pres =>
        change PMF.map (Prod.map id rep)
            (ProbComp.eval (storedCredOracle w P (.spend ctx chal s pres) st)) =
          ProbComp.eval ((fun y => (y.1.1, y.1.2, y.2)) <$>
            (((storedCredRed w P).handler (.spend ctx chal s pres)
              (st.pp, st.keys.1, st.ledger)).runState (sigGame P.sig).oracle).run
              (st.keys, st.signed))
        simp only [storedCredOracle, storedCredRed, voleAct]
        by_cases hv : pres.2.1 < 2 ^ w ∧
            P.nizk.verify st.pp.2 ⟨st.pp.1, st.keys.1, ctx, chal, pres.1, pres.2.1, pres.2.2.1⟩
              pres.2.2.2 = true
        · simp only [ite_eq_left hv]
          by_cases hs : pres.2.1 = s ∧ (ctx, pres.1) ∉ st.ledger.seen
          · simp only [ite_eq_left hs, ProbOracleComp.runState_pure, StateT.run_pure, map_pure,
              ProbComp.eval_pure, PMF.pure_map]
            rfl
          · simp only [ite_eq_right hs, ProbOracleComp.runState_pure, StateT.run_pure, map_pure,
              ProbComp.eval_pure, PMF.pure_map]
            rfl
        · simp only [hv, ↓reduceIte, ProbOracleComp.runState_pure, StateT.run_pure, map_pure,
            ProbComp.eval_pure, PMF.pure_map]
          rfl
      | refund h r =>
        change PMF.map (Prod.map id rep)
            (ProbComp.eval (storedCredOracle w P (.refund h r) st)) =
          ProbComp.eval ((fun y => (y.1.1, y.1.2, y.2)) <$>
            (((storedCredRed w P).handler (.refund h r)
              (st.pp, st.keys.1, st.ledger)).runState (sigGame P.sig).oracle).run
              (st.keys, st.signed))
        simp only [storedCredOracle, storedCredRed]
        rcases st.ledger.pending[h]? with _ | _ | ⟨ctx, pres⟩
        · simp only [ProbOracleComp.runState_pure, StateT.run_pure, map_pure, ProbComp.eval_pure,
            PMF.pure_map]; rfl
        · simp only [ProbOracleComp.runState_pure, StateT.run_pure, map_pure, ProbComp.eval_pure,
            PMF.pure_map]; rfl
        · dsimp only
          split_ifs with hr
          · refine Eq.trans ?_ (hsign (fun salt => tagMsg .full pres.2.2.1 salt false ctx ⟨r, hr⟩)
              (fun salt σ => some (r, salt, σ)) (st.pp, st.keys.1, st.ledger.refund h ctx r)
              (st.keys, st.signed)).symm
            simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind, PMF.pure_map]
            rfl
          · simp only [ProbOracleComp.runState_pure, StateT.run_pure, map_pure, ProbComp.eval_pure,
              PMF.pure_map]; rfl
  have hinv : ∀ z ∈ ((storedCredGame w P).law A').support,
      ∀ τ ∈ z.2.signed, τ.2.2.1 = true → (τ.1, τ.2.1, τ.2.2.2.1, τ.2.2.2.2) ∈ z.2.issued := by
    refine OracleGame.forall_mem_support_law (storedCredGame w P)
      (fun st => ∀ τ ∈ st.signed, τ.2.2.1 = true →
        (τ.1, τ.2.1, τ.2.2.2.1, τ.2.2.2.2) ∈ st.issued) ?_ ?_ A'
    · intro ps hps
      simp only [storedCredGame] at hps
      supp_cases hps with ⟨_, -, _, -, rfl⟩
      simp
    · intro q st hst z hz
      cases q with
      | issue ctx c req =>
        simp only [OracleGame.oracleLaw, storedCredGame, storedCredOracle] at hz
        supp_cases hz with ⟨salt, -, σ, -, rfl⟩
        intro τ hτ hi
        rcases List.mem_cons.mp hτ with rfl | hτ
        · simp [tagMsg, Binding.full]
        · exact List.mem_cons_of_mem _ (hst τ hτ hi)
      | spend ctx chal s pres =>
        simp only [OracleGame.oracleLaw, storedCredGame, storedCredOracle] at hz
        cases hv : (voleAct w .full P).verify st.pp st.keys ctx chal pres with
        | none => rw [hv] at hz; supp_cases hz; exact hst
        | some ns =>
          rcases ns with ⟨nf, s'⟩
          rw [hv] at hz
          dsimp only at hz
          split_ifs at hz <;> supp_cases hz <;> exact hst
      | refund h r =>
        simp only [OracleGame.oracleLaw, storedCredGame, storedCredOracle] at hz
        cases hp : st.ledger.pending[h]? with
        | none => rw [hp] at hz; supp_cases hz; exact hst
        | some o =>
          cases o with
          | none => rw [hp] at hz; supp_cases hz; exact hst
          | some cp =>
            rcases cp with ⟨ctx, pres⟩
            rw [hp] at hz
            dsimp only at hz
            split_ifs at hz
            · supp_cases hz with ⟨salt, -, σ, -, rfl⟩
              intro τ hτ hi
              rcases List.mem_cons.mp hτ with rfl | hτ
              · simp [tagMsg, Binding.full] at hi
              · exact hst τ hτ hi
            · supp_cases hz; exact hst
  refine pr_le_of_eval_le ?_
  change ProbComp.eval ((storedCredGame w P).run A') true ≤
    ProbComp.eval ((sigGame P.sig).run ((storedCredRed w P).adv A')) true
  rw [← Reduction.run_game, OracleGame.eval_run_true, OracleGame.eval_run_true, ← hlaw,
    PMF.toOuterMeasure_map_apply]
  refine PMF.toOuterMeasure_mono _ fun z hz => ?_
  obtain ⟨⟨ctx, c, ist, salt, σ⟩, st⟩ := z
  have hw := hz.1
  simp only [Set.mem_ofPred_eq, storedCredGame, voleAct, Bool.and_eq_true,
    decide_eq_true_eq] at hw
  obtain ⟨hfin, hnot⟩ := hw
  have hver : P.sig.verify st.keys.1 (tagMsg .full ist.com salt true ctx c) σ = true := by
    by_contra hne
    simp [hne] at hfin
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, Prod.map_apply, id_eq, Reduction.game,
    storedCredRed, sigGame, rep, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨hver, fun hmem => hnot ?_⟩
  simpa [tagMsg, Binding.full] using hinv _ hz.2 _ hmem (by simp [tagMsg, Binding.full])

end StoredCred

end MoleSpec.Credential
