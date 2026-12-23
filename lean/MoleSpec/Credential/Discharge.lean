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
Credential layer to three advantages of an abstract scheme. This module bounds the three for
VOLE-ACT (`MoleSpec.Credential.voleAct`) by the advantages of explicit adversaries against its
primitives, and combines the bounds with the reductions of the abstract layer.

* **Conservation** (`actConservationAdv`). `MoleSpec.Credential.Discharge.Conservation` runs the
  Moderator around a signing oracle and keeps a transcript. With the trapdoor of the proof
  system it extracts a witness from every accepted presentation. If credit is not conserved,
  then a proof escaped the extractor, or a presented Credential was never signed, or one
  commitment was opened in two ways.
* **Revocation** (`actHonestZeroForgeAdv`). `MoleSpec.Credential.Discharge.Revocation` does the
  same with honest Clients. An accepted presentation under the nullifier of an honest Credential
  is, by binding, a presentation of that Credential's committed credit, and the relation makes
  the amount spent at most its balance: from a balance of zero, `0 - s` is not a natural number
  for `s ≥ 1`, so no witness exists.
* **Simulation** (`actSimAdv`). Four hops lead from the real Clients to the simulator
  (`MoleSpec.Credential.Discharge.Hybrids`): simulate the proofs (zero knowledge,
  `Discharge.ZkHide`), forget the openings (free, `Discharge.Blind`), commit to a fixed message
  (hiding, `Discharge.ZkHide`), and draw each nullifier when it is revealed (free,
  `Discharge.Ideal`).

In each bound, the reference string is first replaced by a simulated one, which the proof
system's `crsAdvantage` pays for, and the extractor is any function of the trapdoor; the bound
is useful for an extractor against which `ksAdv` is small.

## Main results

* `MoleSpec.Credential.voleAct_correct`: VOLE-ACT satisfies `ActScheme.Correct` whenever its
  signature scheme is correct and its proof system is complete.
* `MoleSpec.Credential.hashCommitment_toScheme_correct`: every `HashCommitment` yields a correct
  `Cslib.Crypto.Commitment.Scheme`.
* `MoleSpec.Credential.actSimAdv_voleAct_le`: the simulation advantage of VOLE-ACT is at most a
  zero-knowledge advantage plus a hiding advantage.
* `MoleSpec.Credential.pCredAdv_voleAct_le`, `MoleSpec.Credential.pCredAdv_voleAct_u16_le`:
  `P_CRED` for VOLE-ACT (arbitrary width and 16-bit `U16`).
* `MoleSpec.Credential.actConservationAdv_voleAct_le_eufCma`,
  `MoleSpec.Credential.actHonestZeroForgeAdv_voleAct_le_eufCma`: single-Moderator conservation and
  revocation bounds stated directly against `Signature.Scheme.eufCmaExperiment`.
* `MoleSpec.Credential.s4_voleAct`, `MoleSpec.Credential.s4_voleAct_u16`,
  `MoleSpec.Credential.h2_voleAct`, `MoleSpec.Credential.s4_binary_voleAct`: `S4`, `H2`, and the
  binary `ok`/`blocked` specialization for VOLE-ACT with `n` Moderators and corruption.
* `MoleSpec.Credential.s5_voleAct_prob`: `S5` (per-Moderator single-use nullifiers, probability
  zero) for VOLE-ACT.
* `MoleSpec.Credential.s6_voleAct`, `MoleSpec.Credential.s6_voleAct_u16`,
  `MoleSpec.Credential.s6_cover_voleAct`: `S6` (zero-balance revocation and full honest-Credential
  coverage) for VOLE-ACT with `n` Moderators and corruption.
-/

@[expose] public section

namespace MoleSpec.Credential

open Cslib Cslib.Crypto Cslib.Probability Cslib.Crypto.Protocols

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
structure VoleActValid (w : ℕ) (b : Binding) (P : VoleActPrims V) (pp : V.CK × V.CRS)
    (pk : V.SPK) (sk : V.SPK × V.SSK) (ctx : V.Ctx) (cred : VCred V) : Prop where
  /-- The reference string lies in the support of honest setup. -/
  crs_mem : pp.2 ∈ (ProbComp.eval P.nizk.setup).support
  /-- The Moderator's secret key stores its public key. -/
  sk_fst : sk.1 = pk
  /-- The Moderator's key pair lies in the support of honest key generation. -/
  keys_mem : (pk, sk.2) ∈ (ProbComp.eval P.sig.keyGen).support
  /-- The stored commitment opens to the nullifier, context, and credit. -/
  com_eq : cred.com = P.com.com pp.1 (comMsg b cred.nf ctx cred.t) cred.opn
  /-- The Moderator's signature on the tag verifies. -/
  sig_ok : P.sig.verify pk (tagMsg b cred.com cred.salt cred.isInit ctx cred.x) cred.sig = true
  /-- A Credential signed with `is_init` set commits to credit zero. -/
  init_zero : cred.isInit = true → cred.t = 0
  /-- The balance `t + x` is strictly below `2 ^ w`. -/
  bal_lt : cred.t + cred.x < 2 ^ w

variable [DecidableEq V.Com] [Fintype V.Nf] [Inhabited V.Nf] [Fintype V.Salt] [Nonempty V.Salt]

/-- **Correctness of VOLE-ACT.** Whenever the signature scheme is correct and the proof system is
complete for `spendRel w b P`, honest issuance, presentation, and update of `voleAct w b P` always
succeed and track the exact `Balance w`. -/
theorem voleAct_correct (w : ℕ) (b : Binding) {P : VoleActPrims V} (hsig : P.sig.Correct)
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
      ⟨hcrs, rfl, hk, rfl, hv, fun _ => rfl, hlt⟩, ?_⟩
    rw [dite_eq_left hlt]
    exact Fin.ext (Nat.zero_add _)
  present {pp pk sk ctx chal cred s o} hv hs ho := by
    have hbal : ((voleAct w b P).balance cred).val = cred.t + cred.x := by
      simp only [voleAct, dite_eq_left hv.bal_lt]
    rw [hbal] at hs
    have hok : spendOk w b P pp.1 pk ctx cred s :=
      ⟨hv.com_eq, hv.sig_ok, hv.init_zero, hs, by have := hv.bal_lt; omega⟩
    simp only [voleAct, ite_eq_left hok] at ho
    supp_cases ho with ⟨nf', o', -, π, hπ, rfl⟩
    have hrel := spendRel_of_spendOk hok chal nf' o'
    have hacc := hzk pp.2 hv.crs_mem _ _ hrel π hπ
    refine ⟨_, _, rfl, ?_⟩
    simp only [voleAct, hv.sk_fst]
    change (if P.nizk.verify pp.2 (spendStmt pp.1 pk ctx chal cred s _) π then _ else _) = _
    simp only [hacc, ite_true]
  update {pp pk sk ctx chal cred s r c' ps p o} hv hpres hupd ho := by
    have hbal : ((voleAct w b P).balance cred).val = cred.t + cred.x := by
      simp only [voleAct, dite_eq_left hv.bal_lt]
    obtain ⟨hs, hlt', hc'⟩ := Balance.update_eq_some_iff.mp hupd
    rw [hbal] at hs hlt' hc'
    have hok : spendOk w b P pp.1 pk ctx cred s :=
      ⟨hv.com_eq, hv.sig_ok, hv.init_zero, hs, by have := hv.bal_lt; omega⟩
    simp only [voleAct, ite_eq_left hok] at hpres
    supp_cases hpres with ⟨nf', o', -, π, -, rfl, rfl⟩
    simp only [voleAct] at ho ⊢
    supp_cases ho with ⟨salt, σ, hσ, rfl⟩
    have hsig' := hsig (pk, sk.2) hv.keys_mem _ σ hσ
    refine ⟨(r, salt, σ), _, rfl, rfl, ite_eq_left ⟨hsig', hlt'⟩,
      ⟨hv.crs_mem, hv.sk_fst, hv.keys_mem, rfl, hsig', fun h => Bool.noConfusion h, hlt'⟩, ?_⟩
    rw [dite_eq_left hlt']
    exact Fin.ext hc'.symm

end Correctness

/-! ### Privacy -/

section Privacy

variable {V : VoleActTypes} [Inhabited V.Ctx] [DecidableEq V.Com] [Fintype V.Nf] [Inhabited V.Nf]
  [Fintype V.Salt] [Nonempty V.Salt] [Inhabited V.Opn] [DecidableEq V.SPK] [DecidableEq V.Ctx]

/-- **The simulation advantage of VOLE-ACT.** Against `k` Clients and under any rule for pair
queries, an adversary tells the real Clients from the simulator with advantage at most the
zero-knowledge advantage of `zkReduction` plus the hiding advantage of `hideReduction`. The
nullifiers cost nothing: a nullifier is uniform and nothing depends on it before it is
revealed. The bound holds whichever bindings are enforced. -/
theorem actSimAdv_voleAct_le (w : ℕ) (b : Binding) (P : VoleActPrims V) (rule : PairRule) (k : ℕ)
    (A : PrivAdversary w (voleActTypes V) k) :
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

/-- **`P_CRED` for VOLE-ACT.** Under the joint rule, or when pair presentations retire their
Credentials, a Moderator links the Clients of pair queries to their presentations with
advantage at most the sum, over the two values of the hidden bit, of a zero-knowledge advantage
and a hiding advantage. -/
theorem pCredAdv_voleAct_le (w : ℕ) (b : Binding) (P : VoleActPrims V) (rule : PairRule)
    (hrule : rule ≠ .individual) (k : ℕ) (A : PrivAdversary w (voleActTypes V) k) :
    pCredAdv (voleAct w b P) rule k A ≤
      (zkAdv P.nizk (spendRel w b P) (zkReduction w b P rule k (lrAdv false A)) +
          hideAdv P.com (hideReduction w b P rule k (lrAdv false A))) +
        (zkAdv P.nizk (spendRel w b P) (zkReduction w b P rule k (lrAdv true A)) +
          hideAdv P.com (hideReduction w b P rule k (lrAdv true A))) :=
  (pCredAdv_le (voleAct w b P) rule hrule k A).trans
    (add_le_add (actSimAdv_voleAct_le w b P rule k _) (actSimAdv_voleAct_le w b P rule k _))

/-- **`P_CRED` for 16-bit VOLE-ACT (`U16`) with full bindings.** -/
theorem pCredAdv_voleAct_u16_le (P : VoleActPrims V) (rule : PairRule) (hrule : rule ≠ .individual)
    (k : ℕ) (A : PrivAdversary 16 (voleActTypes V) k) :
    pCredAdv (voleAct 16 .full P) rule k A ≤
      (zkAdv P.nizk (spendRel 16 .full P) (zkReduction 16 .full P rule k (lrAdv false A)) +
          hideAdv P.com (hideReduction 16 .full P rule k (lrAdv false A))) +
        (zkAdv P.nizk (spendRel 16 .full P) (zkReduction 16 .full P rule k (lrAdv true A)) +
          hideAdv P.com (hideReduction 16 .full P rule k (lrAdv true A))) :=
  pCredAdv_voleAct_le 16 .full P rule hrule k A

omit [Inhabited V.Opn] in
/-- Each zero-knowledge reduction of `pCredAdv_voleAct_le` makes at most `2 * q` proving queries
when `A` makes at most `q` queries. -/
theorem isQueryBounded_zkReduction_lrAdv (w : ℕ) (b : Binding) (P : VoleActPrims V)
    (rule : PairRule) (k : ℕ) (bit : Bool) {A : PrivAdversary w (voleActTypes V) k} {q : ℕ}
    (hA : ∀ pp, (A pp).IsQueryBounded q) (crs : V.CRS) :
    (zkReduction w b P rule k (lrAdv bit A) crs).IsQueryBounded (2 * q) :=
  isQueryBounded_zkReduction w b P rule k (lrAdv bit A) (isQueryBounded_lrAdv bit hA) crs

/-- Each hiding reduction of `pCredAdv_voleAct_le` makes at most `2 * q` commitment queries when
`A` makes at most `q` queries. -/
theorem isQueryBounded_hideReduction_lrAdv (w : ℕ) (b : Binding) (P : VoleActPrims V)
    (rule : PairRule) (k : ℕ) (bit : Bool) {A : PrivAdversary w (voleActTypes V) k} {q : ℕ}
    (hA : ∀ pp, (A pp).IsQueryBounded q) (ck : V.CK) :
    (hideReduction w b P rule k (lrAdv bit A) ck).IsQueryBounded (2 * q) :=
  isQueryBounded_hideReduction w b P rule k (lrAdv bit A) (isQueryBounded_lrAdv bit hA) ck

end Privacy

/-! ### Conservation, single-use, and revocation -/

section Security

variable {V : VoleActTypes} [Inhabited V.Ctx] [DecidableEq V.Com] [Fintype V.Nf] [Inhabited V.Nf]
  [Fintype V.Salt] [Nonempty V.Salt] [DecidableEq V.Ctx] [DecidableEq V.Nf]

/-- **`S5` for VOLE-ACT.** In a deployment with `n` Moderators and arbitrary corruption, the
probability that any Moderator accepts a nullifier twice in one context is zero. -/
theorem s5_voleAct_prob (w : ℕ) (P : VoleActPrims V) (pp : V.CK × V.CRS) (n : ℕ)
    (A : (Fin n → V.SPK) → ProbOracleComp
      (MultiQuery.Reply (n := n) (ModQuery.Reply (w := w) (T := voleActTypes V)) (V.SPK × V.SSK))
      (Fin n × V.Ctx)) :
    ((multiGame n (consGame (voleAct w .full P).toActScheme pp) (·.sk)).law A).toOuterMeasure
      {z | ∃ m ctx nf, 1 < (z.2.inst m).ledger.accepted ctx nf} = 0 :=
  s5_single_use_prob (voleAct w .full P).toActScheme pp n A

variable [DecidableEq V.Salt] [Inhabited V.Opn] [Inhabited V.Sg]

/-- Single-Moderator credit conservation for VOLE-ACT, with the signature term written directly as
`cslib-frontier`'s `Signature.Scheme.eufCmaExperiment` and the binding term as
`Commitment.Scheme.bindingExperiment`. -/
theorem actConservationAdv_voleAct_le_eufCma (w : ℕ) (P : VoleActPrims V)
    (E : Extractor V.CRS V.Trap (SpendStmt V) (SpendWit V) V.Pi)
    (A : ConsAdversary w (voleActTypes V)) :
    actConservationAdv (voleAct w .full P).toActScheme A ≤
      (P.nizk.crsAdvantage (consCrsDist w P A) : ℝ) +
        ksAdv P.nizk E (spendRel w .full P) (consKsReduction w P A) +
        Pr[P.sig.eufCmaExperiment (consSigReduction w P E A)] +
        Pr[(P.com.toScheme (comMsg_nontrivial V)).bindingExperiment
          (consBindReduction w P E A)] := by
  have h := actConservationAdv_voleAct_le w P E A
  rwa [sigUfAdv, pr_run_sigGame, bindAdv] at h

/-- Single-Moderator zero-balance revocation soundness for VOLE-ACT, with the signature term written
directly as `Signature.Scheme.eufCmaExperiment` and the binding term as
`Commitment.Scheme.bindingExperiment`. -/
theorem actHonestZeroForgeAdv_voleAct_le_eufCma (w : ℕ) (P : VoleActPrims V)
    (hsig : P.sig.Correct) (E : Extractor V.CRS V.Trap (SpendStmt V) (SpendWit V) V.Pi)
    (A : HonestAdversary w (voleActTypes V)) :
    actHonestZeroForgeAdv (voleAct w .full P).toActScheme A ≤
      (P.nizk.crsAdvantage (revCrsDist w P A) : ℝ) +
        ksAdv P.nizk E (spendRel w .full P) (revKsReduction w P A) +
        Pr[P.sig.eufCmaExperiment (revSigReduction w P E A)] +
        Pr[(P.com.toScheme (comMsg_nontrivial V)).bindingExperiment
          (revBindReduction w P E A)] := by
  have h := actHonestZeroForgeAdv_voleAct_le w P hsig E A
  rwa [sigUfAdv, pr_run_sigGame, bindAdv] at h

/-- **`S4` for VOLE-ACT.** In a deployment with `n` Moderators and adaptive Moderator corruption,
an adversary breaks credit conservation at an uncorrupted Moderator with probability at most the
sum over `m : Fin n` of the four primitive advantages of the reductions for `m`. -/
theorem s4_voleAct (w : ℕ) (P : VoleActPrims V)
    (E : Extractor V.CRS V.Trap (SpendStmt V) (SpendWit V) V.Pi) (n : ℕ)
    (A : MultiConsAdversary w (voleActTypes V) n) :
    Pr[multiConsExperiment (voleAct w .full P).toActScheme n A] ≤
      ∑ m : Fin n,
        ((P.nizk.crsAdvantage
            (consCrsDist w P (multiConsReduction (voleAct w .full P).toActScheme n m A)) : ℝ) +
          ksAdv P.nizk E (spendRel w .full P)
            (consKsReduction w P (multiConsReduction (voleAct w .full P).toActScheme n m A)) +
          sigUfAdv P.sig
            (consSigReduction w P E (multiConsReduction (voleAct w .full P).toActScheme n m A)) +
          bindAdv P.com (comMsg_nontrivial V)
            (consBindReduction w P E
              (multiConsReduction (voleAct w .full P).toActScheme n m A))) :=
  (s4_credit_conservation (voleAct w .full P).toActScheme n A).trans
    (Finset.sum_le_sum fun _ _ => actConservationAdv_voleAct_le w P E _)

/-- **`S4` for 16-bit VOLE-ACT (`U16`).** -/
theorem s4_voleAct_u16 (P : VoleActPrims V)
    (E : Extractor V.CRS V.Trap (SpendStmt V) (SpendWit V) V.Pi) (n : ℕ)
    (A : MultiConsAdversary 16 (voleActTypes V) n) :
    Pr[multiConsExperiment (voleAct 16 .full P).toActScheme n A] ≤
      ∑ m : Fin n,
        ((P.nizk.crsAdvantage
            (consCrsDist 16 P (multiConsReduction (voleAct 16 .full P).toActScheme n m A)) : ℝ) +
          ksAdv P.nizk E (spendRel 16 .full P)
            (consKsReduction 16 P (multiConsReduction (voleAct 16 .full P).toActScheme n m A)) +
          sigUfAdv P.sig
            (consSigReduction 16 P E (multiConsReduction (voleAct 16 .full P).toActScheme n m A)) +
          bindAdv P.com (comMsg_nontrivial V)
            (consBindReduction 16 P E
              (multiConsReduction (voleAct 16 .full P).toActScheme n m A))) :=
  s4_voleAct 16 P E n A

/-- **`H2` for VOLE-ACT.** No uncorrupted Moderator accepts a positive spend in a context where it
granted and refunded nothing, except with probability at most the `S4` primitive bound. -/
theorem h2_voleAct (w : ℕ) (P : VoleActPrims V)
    (E : Extractor V.CRS V.Trap (SpendStmt V) (SpendWit V) V.Pi) (n : ℕ)
    (A : MultiConsAdversary w (voleActTypes V) n) :
    Pr[multiForgeExperiment (voleAct w .full P).toActScheme n A] ≤
      ∑ m : Fin n,
        ((P.nizk.crsAdvantage
            (consCrsDist w P (multiConsReduction (voleAct w .full P).toActScheme n m A)) : ℝ) +
          ksAdv P.nizk E (spendRel w .full P)
            (consKsReduction w P (multiConsReduction (voleAct w .full P).toActScheme n m A)) +
          sigUfAdv P.sig
            (consSigReduction w P E (multiConsReduction (voleAct w .full P).toActScheme n m A)) +
          bindAdv P.com (comMsg_nontrivial V)
            (consBindReduction w P E
              (multiConsReduction (voleAct w .full P).toActScheme n m A))) :=
  (h2_unforgeability (voleAct w .full P).toActScheme n A).trans
    (Finset.sum_le_sum fun _ _ => actConservationAdv_voleAct_le w P E _)

/-- **Binary `S4` for VOLE-ACT.** In the two-valued `ok`/`blocked` specialization of 16-bit
VOLE-ACT, every uncorrupted Moderator accepts at most as many presentations as `ok` issuances,
except with probability at most the sum of the four primitive advantages per Moderator. -/
theorem s4_binary_voleAct (P : VoleActPrims V)
    (E : Extractor V.CRS V.Trap (SpendStmt V) (SpendWit V) V.Pi) (n : ℕ)
    (A : MultiBinAdversary (voleActTypes V) n) :
    Pr[multiBinExperiment (voleAct 16 .full P).toActScheme n A] ≤
      ∑ m : Fin n,
        ((P.nizk.crsAdvantage
            (consCrsDist 16 P
              (multiBinReduction (voleAct 16 .full P).toActScheme n m A).toCons) : ℝ) +
          ksAdv P.nizk E (spendRel 16 .full P)
            (consKsReduction 16 P
              (multiBinReduction (voleAct 16 .full P).toActScheme n m A).toCons) +
          sigUfAdv P.sig
            (consSigReduction 16 P E
              (multiBinReduction (voleAct 16 .full P).toActScheme n m A).toCons) +
          bindAdv P.com (comMsg_nontrivial V)
            (consBindReduction 16 P E
              (multiBinReduction (voleAct 16 .full P).toActScheme n m A).toCons)) :=
  (s4_binary (voleAct 16 .full P).toActScheme n A).trans
    (Finset.sum_le_sum fun _ _ => actConservationAdv_voleAct_le 16 P E _)

/-- Each signature-forgery reduction of `s4_voleAct` and `h2_voleAct` makes at most as many signing
queries as `A` makes queries. -/
theorem isQueryBounded_s4_sigReduction (w : ℕ) (P : VoleActPrims V)
    (E : Extractor V.CRS V.Trap (SpendStmt V) (SpendWit V) V.Pi) (n : ℕ) (m : Fin n)
    {A : MultiConsAdversary w (voleActTypes V) n} {q : ℕ}
    (hA : ∀ pp pks, (A pp pks).IsQueryBounded q) (pk : V.SPK) :
    (consSigReduction w P E
      (multiConsReduction (voleAct w .full P).toActScheme n m A) pk).IsQueryBounded q :=
  isQueryBounded_consSigReduction w P E
    (isQueryBounded_multiConsReduction (voleAct w .full P).toActScheme n m hA) pk

/-- **`S6` for VOLE-ACT.** When the signature scheme is correct, in a deployment with `n`
Moderators and adaptive Moderator corruption, spending a positive amount under the nullifier of
revoked (zero-balance) honest Credentials at an uncorrupted Moderator succeeds with probability at
most the sum over `m : Fin n` of the four primitive advantages of the reductions for `m`. -/
theorem s6_voleAct (w : ℕ) (P : VoleActPrims V) (hsig : P.sig.Correct)
    (E : Extractor V.CRS V.Trap (SpendStmt V) (SpendWit V) V.Pi) (n : ℕ)
    (A : MultiHonestAdversary w (voleActTypes V) n) :
    Pr[multiHonestExperiment (voleAct w .full P).toActScheme n true A] ≤
      ∑ m : Fin n,
        ((P.nizk.crsAdvantage
            (revCrsDist w P
              (multiHonestReduction (voleAct w .full P).toActScheme n true m A)) : ℝ) +
          ksAdv P.nizk E (spendRel w .full P)
            (revKsReduction w P
              (multiHonestReduction (voleAct w .full P).toActScheme n true m A)) +
          sigUfAdv P.sig
            (revSigReduction w P E
              (multiHonestReduction (voleAct w .full P).toActScheme n true m A)) +
          bindAdv P.com (comMsg_nontrivial V)
            (revBindReduction w P E
              (multiHonestReduction (voleAct w .full P).toActScheme n true m A))) :=
  (s6_revocation_sticks (voleAct w .full P).toActScheme n A).trans
    (Finset.sum_le_sum fun _ _ => actHonestZeroForgeAdv_voleAct_le w P hsig E _)

/-- **`S6` for 16-bit VOLE-ACT (`U16`).** -/
theorem s6_voleAct_u16 (P : VoleActPrims V) (hsig : P.sig.Correct)
    (E : Extractor V.CRS V.Trap (SpendStmt V) (SpendWit V) V.Pi) (n : ℕ)
    (A : MultiHonestAdversary 16 (voleActTypes V) n) :
    Pr[multiHonestExperiment (voleAct 16 .full P).toActScheme n true A] ≤
      ∑ m : Fin n,
        ((P.nizk.crsAdvantage
            (revCrsDist 16 P
              (multiHonestReduction (voleAct 16 .full P).toActScheme n true m A)) : ℝ) +
          ksAdv P.nizk E (spendRel 16 .full P)
            (revKsReduction 16 P
              (multiHonestReduction (voleAct 16 .full P).toActScheme n true m A)) +
          sigUfAdv P.sig
            (revSigReduction 16 P E
              (multiHonestReduction (voleAct 16 .full P).toActScheme n true m A)) +
          bindAdv P.com (comMsg_nontrivial V)
            (revBindReduction 16 P E
              (multiHonestReduction (voleAct 16 .full P).toActScheme n true m A))) :=
  s6_voleAct 16 P hsig E n A

/-- **Stronger `S6` (honest-Credential coverage) for VOLE-ACT.** At every uncorrupted Moderator,
every accepted submitted presentation is covered by an honest Credential of matching context,
nullifier, and sufficient balance, except with probability at most the sum of the four primitive
advantages per Moderator. -/
theorem s6_cover_voleAct (w : ℕ) (P : VoleActPrims V) (hsig : P.sig.Correct)
    (E : Extractor V.CRS V.Trap (SpendStmt V) (SpendWit V) V.Pi) (n : ℕ)
    (A : MultiHonestAdversary w (voleActTypes V) n) :
    Pr[multiHonestExperiment (voleAct w .full P).toActScheme n false A] ≤
      ∑ m : Fin n,
        ((P.nizk.crsAdvantage
            (revCrsDist w P
              (multiHonestReduction (voleAct w .full P).toActScheme n false m A)) : ℝ) +
          ksAdv P.nizk E (spendRel w .full P)
            (revKsReduction w P
              (multiHonestReduction (voleAct w .full P).toActScheme n false m A)) +
          sigUfAdv P.sig
            (revSigReduction w P E
              (multiHonestReduction (voleAct w .full P).toActScheme n false m A)) +
          bindAdv P.com (comMsg_nontrivial V)
            (revBindReduction w P E
              (multiHonestReduction (voleAct w .full P).toActScheme n false m A))) :=
  (s6_honest_credentials_cover (voleAct w .full P).toActScheme n A).trans
    (Finset.sum_le_sum fun _ _ => actHonestForgeAdv_voleAct_le w P hsig E _)

/-- Each signature-forgery reduction of `s6_voleAct` and `s6_cover_voleAct` makes at most as many
signing queries as `A` makes queries. -/
theorem isQueryBounded_s6_sigReduction (w : ℕ) (P : VoleActPrims V)
    (E : Extractor V.CRS V.Trap (SpendStmt V) (SpendWit V) V.Pi) (n : ℕ) (zero : Bool)
    (m : Fin n) {A : MultiHonestAdversary w (voleActTypes V) n} {q : ℕ}
    (hA : ∀ pp pks, (A pp pks).IsQueryBounded q) (pk : V.SPK) :
    (revSigReduction w P E
      (multiHonestReduction (voleAct w .full P).toActScheme n zero m A) pk).IsQueryBounded q :=
  isQueryBounded_revSigReduction w P E
    (isQueryBounded_multiHonestReduction (voleAct w .full P).toActScheme n zero m hA) pk

end Security

end MoleSpec.Credential
