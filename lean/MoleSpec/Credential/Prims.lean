module

public import MoleSpec.Credential.Reduction
public import CslibFrontier.Crypto.Computational.Commitment.MultiHiding
public import CslibFrontier.Crypto.Computational.Commitment.Scheme
public import CslibFrontier.Crypto.Computational.Signature.Scheme
public import CslibFrontier.Crypto.Protocols.NIZK.CRS
import CslibFrontier.Probability.PMF.Bind

/-!
# The primitives of VOLE-ACT and their games

VOLE-ACT is built from three primitives (VOLE-ACT, `{#overview}`): a signature scheme, a
commitment, and a non-interactive zero-knowledge proof. This module takes them from
`cslib-frontier` and states the security of each as a game in the vocabulary of
`MoleSpec.Games`, with the oracles that the reductions of `MoleSpec.Credential.Discharge` call.

* The signature scheme is a `Cslib.Crypto.Signature.Scheme`. Its game is existential
  unforgeability under chosen-message attack, `sigGame`; it is the experiment
  `Cslib.Crypto.Signature.Scheme.eufCmaExperiment` written with the state in the open
  (`pr_run_sigGame`). In `MoleSpec.Credential.VoleAct`, it models salted hash-and-sign on the
  5-tuple tag, absorbing `Tag` collision resistance and the UOV random-oracle bridge (leaving
  `Salt` inert at this interface; see `VoleAct.lean`).
* The commitment is a function of a key, a message and an opening, as `Com` of VOLE-ACT is
  (`{#commitment}`), packaged as `HashCommitment`. Opening it is recomputing it, which makes it
  a `Cslib.Crypto.Commitment.Scheme` (`HashCommitment.toScheme`). Binding is that scheme's
  `bindingExperiment`. Hiding is the multi-challenge game `hideGame`, which
  `hideAdv_eq_mul_hidingExperiment` reduces with exact factor `q` to `cslib-frontier`'s
  single-commitment `Commitment.Scheme.hidingExperiment` via
  `Commitment.adaptiveMultiCommit_hiding_eq`.
* The proof system is a `Cslib.Crypto.Protocols.CRSNIZK`. Zero knowledge is the pair of
  multi-theorem adaptive games `zkRealGame` and `zkSimGame`, whose queries are restricted to
  `TrueStatement Rel`. For a single-query `Rel`-respecting `TwoStage` distinguisher
  (`CRSNIZK.ValidZKAdversary`), `zkAdv_twoStageToZkAdv` shows `zkAdv` equals `CRSNIZK.zkAdvantage`
  (note that `CRSNIZK.zkRealExperiment` and `zkSimExperiment` take an unguarded `TwoStage` in
  their types). For multiple queries, `zkAdv` is **strictly stronger** than single-theorem
  `CRSNIZK.zkAdvantage`: a black-box hybrid cannot simulate the remaining queries without the
  trapdoor `td`.
* Knowledge soundness is `ksExperiment` (list of proofs) and `ksOneExperiment` (single optional
  proof, matching `CRSNIZK.soundnessExperiment`), parameterized by an **extraction setup**
  `extSetup : ProbComp (CRS × ExtTrap)` separate from `N.simSetup`. Separating `extSetup` and
  `ExtTrap` from `N.simSetup` and `Trap` admits dual-mode and statistically-ZK CRS-NIZKs (such as
  Groth–Sahai); single-CRS schemes instantiate `extSetup := N.simSetup`, where
  `distAdvantage_simSetup_eq_crsAdvantage` recovers `N.crsAdvantage`. The `Extractor` is
  deterministic and stateless (extractor randomness can be absorbed into `ExtTrap`, with no
  rewinding or random-oracle transcript). **Scope note:** straight-line CRS extraction is an
  abstraction; concrete VOLE-ACT uses VOLEitH in the random-oracle model (Fiat–Shamir), and
  bridging this CRS interface to ROM/Fiat–Shamir extraction is outside this module.

## Main definitions

* `MoleSpec.Credential.sigGame`, `MoleSpec.Credential.sigUfAdv`.
* `MoleSpec.Credential.HashCommitment`, `MoleSpec.Credential.HashCommitment.toScheme`,
  `MoleSpec.Credential.hideGame`, `MoleSpec.Credential.hideAdv`,
  `MoleSpec.Credential.toMessagePairAdv`, `MoleSpec.Credential.hideOneReduction`,
  `MoleSpec.Credential.bindAdv`.
* `MoleSpec.Credential.zkRealGame`, `MoleSpec.Credential.zkSimGame`,
  `MoleSpec.Credential.zkAdv`, `MoleSpec.Credential.twoStageToZkAdv`.
* `MoleSpec.Credential.Extractor`, `MoleSpec.Credential.ksExperiment`,
  `MoleSpec.Credential.ksAdv`, `MoleSpec.Credential.ksOneExperiment`,
  `MoleSpec.Credential.ksOneAdv`, `MoleSpec.Credential.guessProof`.

## Main results

* `MoleSpec.Credential.pr_run_sigGame`: `sigGame` is the experiment `eufCmaExperiment` of
  `cslib-frontier`.
* `MoleSpec.Credential.hideAdv_eq_mul_hidingExperiment`: exact `q`-factor reduction from `hideAdv`
  to `Commitment.Scheme.hidingExperiment`.
* `MoleSpec.Credential.zkAdv_twoStageToZkAdv`: exact one-query equivalence with
  `CRSNIZK.zkAdvantage` for `CRSNIZK.ValidZKAdversary`.
* `MoleSpec.Credential.distAdvantage_simSetup_eq_crsAdvantage`: instantiating `extSetup` with
  `N.simSetup` recovers `N.crsAdvantage`.
* `MoleSpec.Credential.ksAdv_le_mul_ksOneAdv`: uniform-index guessing reduction from `q`-proof
  `ksAdv` to `q * ksOneAdv`.
-/

@[expose] public section

namespace MoleSpec.Credential

open Cslib Cslib.Crypto Cslib.Probability
open scoped NNReal

/-! ### Signatures -/

section Signature

variable {PK SK M Sg : Type} [DecidableEq M]

/-- **Existential unforgeability under chosen-message attack**, as a game. The forger receives
the public key, asks for signatures on messages of its choice, and wins when it outputs a valid
signature on a message it never asked about. The state is the key pair and the messages asked
about. -/
def sigGame (S : Signature.Scheme PK SK M Sg) :
    OracleGame (fun _ : M => Sg) ((PK × SK) × List M) PK (M × Sg) where
  init := S.keyGen >>= fun keys => pure (keys.1, (keys, []))
  oracle m := fun st => S.sign st.1.2 m >>= fun σ => pure (σ, (st.1, m :: st.2))
  finish out st := S.verify st.1.1 out.1 out.2 && decide (out.1 ∉ st.2)

/-- The forgery advantage of `B` against the signature scheme `S`. -/
noncomputable def sigUfAdv (S : Signature.Scheme PK SK M Sg) (B : Signature.Forger PK M Sg) : ℝ :=
  Pr[(sigGame S).run B]

/-- `sigGame` is the experiment `eufCmaExperiment` of `cslib-frontier`: the two succeed with the
same probability against every forger. -/
theorem pr_run_sigGame [Inhabited Sg] (S : Signature.Scheme PK SK M Sg)
    (B : Signature.Forger PK M Sg) :
    Pr[(sigGame S).run B] = Pr[S.eufCmaExperiment B] := by
  suffices h : ProbComp.eval ((sigGame S).run B) = ProbComp.eval (S.eufCmaExperiment B) by
    change ((ProbComp.eval _ true).toNNReal : ℝ) = ((ProbComp.eval _ true).toNNReal : ℝ)
    rw [h]
  simp only [OracleGame.run, sigGame, Signature.Scheme.eufCmaExperiment, forgeExperiment,
    bind_assoc, pure_bind, ProbComp.eval_bind]
  refine congrArg _ (funext fun keys => ?_)
  -- For a fixed key pair, both sides run the forger against a signing oracle with a log. The
  -- experiment of `cslib-frontier` logs pairs of a message and its signature, oldest first; the
  -- game logs the messages, newest first.
  let G₀ : OracleGame (fun _ : M => Sg) (List (M × Sg)) PK (M × Sg) :=
    { init := pure (keys.1, [])
      oracle := ProbOracleComp.logOracle (Signer.ofSign S.sign keys.2)
      finish := fun out log => S.verify keys.1 out.1 out.2 && freshMessage out.1 out.2 log }
  let G₁ : OracleGame (fun _ : M => Sg) ((PK × SK) × List M) PK (M × Sg) :=
    { init := pure (keys.1, (keys, []))
      oracle := (sigGame S).oracle
      finish := (sigGame S).finish }
  have h := OracleGame.eval_run_eq_of_represent G₀ G₁
    (fun log => (keys, (log.map Prod.fst).reverse)) ?_ ?_ ?_ B
  · simpa only [OracleGame.run, G₀, G₁, pure_bind, ProbComp.eval_bind, sigGame,
      ProbOracleComp.runLogWith] using h.symm
  · simp [G₀, G₁, PMF.pure_map]
  · intro m log
    simp only [OracleGame.oracleLaw, G₀, G₁, sigGame, ProbOracleComp.logOracle,
      Signer.ofSign_apply, ProbComp.eval_map, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.map_comp]
    refine congrArg (fun f => PMF.map f _) (funext fun σ => ?_)
    simp
  · intro out log
    have hmem : decide (out.1 ∈ (List.map Prod.fst log).reverse) =
        decide (out.1 ∈ List.map Prod.fst log) := decide_eq_decide.mpr List.mem_reverse
    simp [G₀, G₁, sigGame, freshMessage, hmem]

end Signature

/-! ### Commitments -/

/-- A commitment that is a function of a key, a message and an opening, with a way to sample
keys and openings. `Com` of VOLE-ACT (`{#commitment}`) has this shape: the message is the
nullifier, the context and the credit, the opening is `r`, and the function is one evaluation of
a permutation. A commitment is opened by revealing the message and the opening. -/
structure HashCommitment (K M C O : Type) where
  /-- Sample a key. A fixed public function has `K = Unit`, though for a compressing unkeyed
  function `bindAdv` is trivialized by a hardcoded collision; concrete `KP800` binding uses an
  ideal-permutation key space such as `Equiv.Perm (FixedBytes 100)` (or uniform / human-ignorance
  assumptions). -/
  keyGen : ProbComp K
  /-- The commitment to a message with an opening. -/
  com : K → M → O → C
  /-- Sample an opening. -/
  openGen : ProbComp O

section Commitment

variable {K M C O : Type}

/-- A `HashCommitment` as a commitment scheme of `cslib-frontier`: committing samples an
opening, and an opening is verified by recomputing the commitment. -/
def HashCommitment.toScheme [DecidableEq C] (H : HashCommitment K M C O)
    (hM : ∃ m₀ m₁ : M, m₀ ≠ m₁) : Commitment.Scheme K M C O where
  keyGen := H.keyGen
  commit k m := H.openGen >>= fun o => pure (H.com k m o, o)
  verify k m c o := decide (H.com k m o = c)
  nontrivial_msg := hM

/-- The binding advantage of `B`: the probability that it opens one commitment to two different
messages, in the binding experiment of `cslib-frontier`. -/
noncomputable def bindAdv [DecidableEq C] [DecidableEq M] (H : HashCommitment K M C O)
    (hM : ∃ m₀ m₁ : M, m₀ ≠ m₁) (B : K → ProbComp (Commitment.BindingCollision M C O)) : ℝ :=
  Pr[(H.toScheme hM).bindingExperiment B]

/-- **Hiding with many challenges**, as a game. The adversary receives the key and asks for
commitments to pairs of messages; with `b` unset it receives commitments to the left messages,
with `b` set to the right ones. It never sees an opening. -/
def hideGame (H : HashCommitment K M C O) (b : Bool) :
    OracleGame (fun _ : M × M => C) K K Bool where
  init := H.keyGen >>= fun k => pure (k, k)
  oracle mm := fun k => H.openGen >>= fun o => pure (H.com k (if b then mm.2 else mm.1) o, k)
  finish b' _ := b'

/-- The hiding advantage of `B`: its advantage in telling commitments to the left messages from
commitments to the right messages. -/
noncomputable def hideAdv (H : HashCommitment K M C O)
    (B : K → ProbOracleComp (fun _ : M × M => C) Bool) : ℝ≥0 :=
  Adv[(hideGame H false).run B, (hideGame H true).run B]

/-- Translate a `hideGame` adversary (querying `M × M`) into a `Commitment.multiCommitExperiment`
adversary (querying `MessagePair M`). -/
def toMessagePairAdv (B : K → ProbOracleComp (fun _ : M × M => C) Bool) :
    K → ProbOracleComp (fun _ : MessagePair M => C) Bool :=
  fun k => ProbOracleComp.simulate
    (fun mm : M × M => ProbOracleComp.query (⟨mm.1, mm.2⟩ : MessagePair M)) (B k)

/-- Single-commitment hiding reduction wrapping `Commitment.slotHidingReduction` around
`toMessagePairAdv B`. -/
def hideOneReduction [DecidableEq C] (H : HashCommitment K M C O)
    (hM : ∃ m₀ m₁ : M, m₀ ≠ m₁) (defaultMsg : M) (q : ℕ)
    (B : K → ProbOracleComp (fun _ : M × M => C) Bool) :
    TwoStage K (MessagePair M) C Bool (Commitment.MultiCommitCont C) :=
  Commitment.slotHidingReduction (H.toScheme hM) defaultMsg q (toMessagePairAdv B)

/-- Running a program whose `M × M` queries are repackaged as `MessagePair M` runs the original
program against the repackaged oracle. -/
private theorem run_simulate_toMessagePair {α : Type}
    (p : ProbOracleComp (fun _ : M × M => C) α) (impl : MessagePair M → ProbComp C) :
    (ProbOracleComp.simulate
      (fun mm : M × M => ProbOracleComp.query (⟨mm.1, mm.2⟩ : MessagePair M)) p).run impl =
      p.run (fun mm => impl ⟨mm.1, mm.2⟩) := by
  induction p using ProbOracleComp.induction with
  | pure _ => rfl
  | sample_bind _ _ ih =>
    simp only [ProbOracleComp.simulate_bind, ProbOracleComp.simulate_sample,
      ProbOracleComp.run_bind, ProbOracleComp.run_sample, ih]
  | query_bind _ _ ih =>
    simp only [ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query,
      ProbOracleComp.run_bind, ProbOracleComp.run_query, ih]

/-- `hideGame` has the same outcome distribution as `cslib-frontier`'s
`Commitment.multiCommitExperiment` against `toMessagePairAdv B`. -/
theorem eval_hideGame_eq_multiCommitExperiment [DecidableEq C] (H : HashCommitment K M C O)
    (hM : ∃ m₀ m₁ : M, m₀ ≠ m₁) (B : K → ProbOracleComp (fun _ : M × M => C) Bool) (b : Bool) :
    ProbComp.eval ((hideGame H b).run B) =
      ProbComp.eval (Commitment.multiCommitExperiment (H.toScheme hM) (toMessagePairAdv B) b) := by
  rw [OracleGame.run_of_readOnly (hideGame H b)
    (fun k mm => H.openGen >>= fun o => pure (H.com k (if b then mm.2 else mm.1) o))
    (fun mm k => by simp only [hideGame, StateT.run, map_bind, map_pure])]
  simp only [hideGame, Commitment.multiCommitExperiment, toMessagePairAdv,
    run_simulate_toMessagePair, bind_assoc, pure_bind, bind_pure, HashCommitment.toScheme,
    Commitment.Scheme.commitment, map_bind, map_pure]
  cases b <;> rfl

/-- **Exact `q`-factor bridge to single-commitment hiding.** For a `q`-query-bounded adversary `B`,
`hideAdv H B` equals `q` times the single-commitment hiding advantage of `hideOneReduction`
against `H.toScheme hM`. -/
theorem hideAdv_eq_mul_hidingExperiment [DecidableEq C] (H : HashCommitment K M C O)
    (hM : ∃ m₀ m₁ : M, m₀ ≠ m₁) (defaultMsg : M) {q : ℕ}
    (B : K → ProbOracleComp (fun _ : M × M => C) Bool)
    (hB : ∀ k ∈ (ProbComp.eval H.keyGen).support, (B k).IsQueryBounded q) :
    hideAdv H B = (q : ℝ≥0) * Adv[
      (H.toScheme hM).hidingExperiment (hideOneReduction H hM defaultMsg q B) false,
      (H.toScheme hM).hidingExperiment (hideOneReduction H hM defaultMsg q B) true] := by
  unfold hideAdv
  rw [eval_hideGame_eq_multiCommitExperiment H hM B false,
    eval_hideGame_eq_multiCommitExperiment H hM B true]
  exact Commitment.adaptiveMultiCommit_hiding_eq (H.toScheme hM) defaultMsg
    (toMessagePairAdv B) fun k hk =>
      ProbOracleComp.IsQueryBounded.simulate
        (fun mm => ProbOracleComp.IsQueryBounded.query (⟨mm.1, mm.2⟩ : MessagePair M)) (hB k hk)

end Commitment

/-! ### Non-interactive zero-knowledge proofs -/

section NIZK

open Cslib.Crypto.Protocols
open scoped ENNReal

variable {CRS Trap ExtTrap X W Pi : Type}

/-- A statement together with a witness for it. The proving oracles of the zero-knowledge games
answer only such pairs, so an adversary cannot ask for a proof of a false statement. -/
abbrev TrueStatement (Rel : W → X → Prop) : Type := { xw : X × W // Rel xw.2 xw.1 }

/-- **Zero knowledge with many proofs, real side.** The adversary receives an honest reference
string and asks for honest proofs of true statements. -/
def zkRealGame (N : CRSNIZK CRS Trap X W Pi) (Rel : W → X → Prop) :
    OracleGame (fun _ : TrueStatement Rel => Pi) CRS CRS Bool where
  init := N.setup >>= fun crs => pure (crs, crs)
  oracle q := fun crs => N.prove crs q.val.1 q.val.2 >>= fun π => pure (π, crs)
  finish b _ := b

/-- **Zero knowledge with many proofs, simulated side.** The adversary receives a simulated
reference string and asks for proofs of true statements, which the simulator produces from the
trapdoor without the witnesses. -/
def zkSimGame (N : CRSNIZK CRS Trap X W Pi) (Rel : W → X → Prop) :
    OracleGame (fun _ : TrueStatement Rel => Pi) (CRS × Trap) CRS Bool where
  init := N.simSetup >>= fun ct => pure (ct.1, ct)
  oracle q := fun ct => N.simProve ct.1 ct.2 q.val.1 >>= fun π => pure (π, ct)
  finish b _ := b

/-- The multi-theorem adaptive zero-knowledge advantage of `B`: its advantage in telling honest
proofs under an honest reference string from simulated proofs under a simulated one, over
`TrueStatement Rel` queries. This is strictly stronger than single-theorem `CRSNIZK.zkAdvantage`
(a black-box hybrid cannot simulate the remaining queries without the trapdoor); see
`zkAdv_twoStageToZkAdv` for the exact one-query specialization. -/
noncomputable def zkAdv (N : CRSNIZK CRS Trap X W Pi) (Rel : W → X → Prop)
    (B : CRS → ProbOracleComp (fun _ : TrueStatement Rel => Pi) Bool) : ℝ≥0 :=
  Adv[(zkRealGame N Rel).run B, (zkSimGame N Rel).run B]

/-- Embed a `TwoStage` single-theorem distinguisher into a one-query adversary against
`zkRealGame` and `zkSimGame`, guarding the query with `Rel` (returning `false` if the chosen pair
fails `Rel`). -/
def twoStageToZkAdv {σ : Type} (Rel : W → X → Prop) [∀ w x, Decidable (Rel w x)]
    (D : TwoStage CRS (X × W) Pi Bool σ) :
    CRS → ProbOracleComp (fun _ : TrueStatement Rel => Pi) Bool := fun crs =>
  ProbOracleComp.sample (D.choose crs) >>= fun cs =>
    if h : Rel cs.1.2 cs.1.1 then
      ProbOracleComp.query (spec := fun _ : TrueStatement Rel => Pi) ⟨cs.1, h⟩ >>= fun π =>
        ProbOracleComp.sample (D.guess cs.2 π)
    else pure false

/-- `twoStageToZkAdv` makes at most one proving-oracle query. -/
theorem isQueryBounded_twoStageToZkAdv {σ : Type} (Rel : W → X → Prop)
    [∀ w x, Decidable (Rel w x)] (D : TwoStage CRS (X × W) Pi Bool σ) (crs : CRS) :
    (twoStageToZkAdv Rel D crs).IsQueryBounded 1 := by
  refine ProbOracleComp.isCostBounded_sample_bind fun _ => ?_
  split
  · exact ProbOracleComp.isCostBounded_query_bind (n := 0) fun _ =>
      ProbOracleComp.IsQueryBounded.sample _
  · exact OracleComp.IsCostBounded.pure false 1

/-- **One-query bridge to `CRSNIZK.zkAdvantage`.** For any `Rel`-respecting `TwoStage`
distinguisher (`CRSNIZK.ValidZKAdversary`, guarding the otherwise unguarded `TwoStage` accepted by
`CRSNIZK.zkRealExperiment` and `CRSNIZK.zkSimExperiment`), `zkAdv` of `twoStageToZkAdv Rel D`
equals `N.zkAdvantage D`. Multi-theorem adaptive `zkAdv` remains strictly stronger than
single-theorem `CRSNIZK.zkAdvantage` (not black-box hybrid reducible without `td`). -/
theorem zkAdv_twoStageToZkAdv {σ : Type} (N : CRSNIZK CRS Trap X W Pi) (Rel : W → X → Prop)
    [∀ w x, Decidable (Rel w x)] (D : TwoStage CRS (X × W) Pi Bool σ)
    (hD : CRSNIZK.ValidZKAdversary Rel D) :
    zkAdv N Rel (twoStageToZkAdv Rel D) = N.zkAdvantage D := by
  have hreal : ProbComp.eval ((zkRealGame N Rel).run (twoStageToZkAdv Rel D)) =
      ProbComp.eval (N.zkRealExperiment D) := by
    rw [OracleGame.run_of_readOnly (zkRealGame N Rel)
      (fun crs q => N.prove crs q.val.1 q.val.2) (fun _ _ => bind_pure_comp _ _)]
    simp only [zkRealGame, CRSNIZK.zkRealExperiment, twoStageToZkAdv, bind_assoc, pure_bind,
      bind_pure, ProbOracleComp.run_bind, ProbOracleComp.run_sample, ProbComp.eval_bind]
    refine congrArg _ (funext fun crs => Probability.PMF.bind_congr_on_support _ _ _ ?_)
    rintro ⟨⟨x, w⟩, st⟩ hcs
    simp only [dite_eq_left (hD crs x w st hcs), ProbOracleComp.run_bind, ProbOracleComp.run_query,
      ProbOracleComp.run_sample, ProbComp.eval_bind]
  have hsim : ProbComp.eval ((zkSimGame N Rel).run (twoStageToZkAdv Rel D)) =
      ProbComp.eval (N.zkSimExperiment D) := by
    rw [OracleGame.run_of_readOnly (zkSimGame N Rel)
      (fun ct q => N.simProve ct.1 ct.2 q.val.1) (fun _ _ => bind_pure_comp _ _)]
    simp only [zkSimGame, CRSNIZK.zkSimExperiment, twoStageToZkAdv, bind_assoc, pure_bind,
      bind_pure, ProbOracleComp.run_bind, ProbOracleComp.run_sample, ProbComp.eval_bind]
    refine congrArg _ (funext fun ct => Probability.PMF.bind_congr_on_support _ _ _ ?_)
    rintro ⟨⟨x, w⟩, st⟩ hcs
    simp only [dite_eq_left (hD ct.1 x w st hcs), ProbOracleComp.run_bind, ProbOracleComp.run_query,
      ProbOracleComp.run_sample, ProbComp.eval_bind]
  unfold zkAdv CRSNIZK.zkAdvantage Experiment.advantage
  rw [hreal, hsim]

/-- When a single-CRS scheme instantiates the extraction setup with `N.simSetup`, the CRS
distinguishing term `distAdvantage N.setup (Prod.fst <$> N.simSetup) D` is `N.crsAdvantage D`. -/
theorem distAdvantage_simSetup_eq_crsAdvantage (N : CRSNIZK CRS Trap X W Pi)
    (D : CRS → Experiment) :
    distAdvantage N.setup (Prod.fst <$> N.simSetup) D = N.crsAdvantage D := rfl

/-- A deterministic, stateless straight-line knowledge extractor: from an extraction reference
string, its extraction trapdoor `ExtTrap` (distinct from the ZK simulation trapdoor `Trap`, so
dual-mode NIZKs are admitted; extractor randomness may be absorbed into `ExtTrap`), a statement
and a proof, it computes a candidate witness. It does not rewind or inspect a random-oracle
transcript; bridging to VOLEitH's ROM/Fiat–Shamir extraction is outside this module. -/
abbrev Extractor (CRS ExtTrap X W Pi : Type) : Type := CRS → ExtTrap → X → Pi → Option W

/-- A proof escapes the extractor when it is accepted but the extractor does not find a witness
of its statement in it. -/
def Escapes (N : CRSNIZK CRS Trap X W Pi) (E : Extractor CRS ExtTrap X W Pi) (Rel : W → X → Prop)
    [∀ w x, Decidable (Rel w x)] (crs : CRS) (td : ExtTrap) (x : X) (π : Pi) : Bool :=
  N.verify crs x π && !((E crs td x π).any fun w => decide (Rel w x))

/-- **Knowledge soundness (list form)** under an extraction setup `extSetup` (separate from
`N.simSetup`, admitting dual-mode and statistically-ZK NIZKs). The adversary receives `crs`
without `td : ExtTrap` and outputs a list of statement-proof pairs; it wins when at least one pair
escapes `E`. -/
def ksExperiment (N : CRSNIZK CRS Trap X W Pi) (extSetup : ProbComp (CRS × ExtTrap))
    (E : Extractor CRS ExtTrap X W Pi) (Rel : W → X → Prop) [∀ w x, Decidable (Rel w x)]
    (B : CRS → ProbComp (List (X × Pi))) : Experiment :=
  extSetup >>= fun ct => B ct.1 >>= fun proofs =>
    pure (proofs.any fun xπ => Escapes N E Rel ct.1 ct.2 xπ.1 xπ.2)

/-- The list-form knowledge-soundness advantage of `B` against `E` under `extSetup`. -/
noncomputable def ksAdv (N : CRSNIZK CRS Trap X W Pi) (extSetup : ProbComp (CRS × ExtTrap))
    (E : Extractor CRS ExtTrap X W Pi) (Rel : W → X → Prop) [∀ w x, Decidable (Rel w x)]
    (B : CRS → ProbComp (List (X × Pi))) : ℝ :=
  Pr[ksExperiment N extSetup E Rel B]

/-- **Single-proof knowledge soundness** under `extSetup`, matching the `Option (X × Pi)` shape of
`CRSNIZK.soundnessExperiment`. The adversary outputs at most one statement-proof pair and wins
when it escapes `E`. -/
def ksOneExperiment (N : CRSNIZK CRS Trap X W Pi) (extSetup : ProbComp (CRS × ExtTrap))
    (E : Extractor CRS ExtTrap X W Pi) (Rel : W → X → Prop) [∀ w x, Decidable (Rel w x)]
    (B : CRS → ProbComp (Option (X × Pi))) : Experiment :=
  extSetup >>= fun ct => B ct.1 >>= fun out =>
    pure <| match out with
      | none => false
      | some xπ => Escapes N E Rel ct.1 ct.2 xπ.1 xπ.2

/-- The single-proof knowledge-soundness advantage of `B` against `E` under `extSetup`. -/
noncomputable def ksOneAdv (N : CRSNIZK CRS Trap X W Pi) (extSetup : ProbComp (CRS × ExtTrap))
    (E : Extractor CRS ExtTrap X W Pi) (Rel : W → X → Prop) [∀ w x, Decidable (Rel w x)]
    (B : CRS → ProbComp (Option (X × Pi))) : ℝ :=
  Pr[ksOneExperiment N extSetup E Rel B]

/-- Reduce a list-outputting knowledge-soundness adversary (emitting at most `q` proofs) to a
single-proof adversary by sampling a uniform index in `Fin q` and outputting `proofs[i]?`. -/
def guessProof (q : ℕ) (B : CRS → ProbComp (List (X × Pi))) :
    CRS → ProbComp (Option (X × Pi)) := fun crs =>
  match q with
  | 0 => pure none
  | k + 1 => B crs >>= fun proofs => ProbComp.unifFin k >>= fun i => pure proofs[i.val]?

/-- **From `q`-proof to single-proof knowledge soundness.** If `B` always outputs at most `q`
proofs on every extraction reference string, then `ksAdv` is at most `q` times `ksOneAdv` of
`guessProof q B`. -/
theorem ksAdv_le_mul_ksOneAdv (N : CRSNIZK CRS Trap X W Pi) (extSetup : ProbComp (CRS × ExtTrap))
    (E : Extractor CRS ExtTrap X W Pi) (Rel : W → X → Prop) [∀ w x, Decidable (Rel w x)]
    {q : ℕ} (B : CRS → ProbComp (List (X × Pi)))
    (hq : ∀ ct ∈ (ProbComp.eval extSetup).support,
      ∀ proofs ∈ (ProbComp.eval (B ct.1)).support, proofs.length ≤ q) :
    ksAdv N extSetup E Rel B ≤ (q : ℝ) * ksOneAdv N extSetup E Rel (guessProof q B) := by
  cases q with
  | zero =>
    have hz : ksAdv N extSetup E Rel B = 0 := by
      refine pr_eq_zero_of_forall_mem_support fun b hb => ?_
      simp only [ksExperiment, ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
        PMF.mem_support_pure_iff] at hb
      obtain ⟨ct, hct, proofs, hp, rfl⟩ := hb
      rw [List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero (hq ct hct proofs hp))]
      rfl
    rw [hz, Nat.cast_zero, zero_mul]
  | succ k =>
    have hmass : ProbComp.eval (ksExperiment N extSetup E Rel B) true ≤
        ((k + 1 : ℕ) : ℝ≥0∞) *
          ProbComp.eval (ksOneExperiment N extSetup E Rel (guessProof (k + 1) B)) true := by
      simp only [ksExperiment, ksOneExperiment, guessProof, bind_assoc, pure_bind,
        ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_unifFin, PMF.bind_apply]
      rw [← ENNReal.tsum_mul_left]
      refine tsum_le_tsum fun ct => ?_
      by_cases hct : ct ∈ (ProbComp.eval extSetup).support
      · rw [mul_left_comm]
        refine mul_le_mul_of_nonneg_left ?_ zero_le
        rw [← ENNReal.tsum_mul_left]
        refine tsum_le_tsum fun proofs => ?_
        by_cases hp : proofs ∈ (ProbComp.eval (B ct.1)).support
        · rw [mul_left_comm]
          refine mul_le_mul_of_nonneg_left ?_ zero_le
          cases hany : proofs.any fun xπ => Escapes N E Rel ct.1 ct.2 xπ.1 xπ.2 with
          | false =>
            simp only [PMF.pure_apply, Bool.true_eq_false, ite_false, zero_le]
          | true =>
            obtain ⟨xπ, hxπ, hesc⟩ := List.any_eq_true.mp hany
            obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hxπ
            let idx : Fin (k + 1) := ⟨i, lt_of_lt_of_le hi (hq ct hct proofs hp)⟩
            have hterm : ((k + 1 : ℕ) : ℝ≥0∞)⁻¹ ≤
                ∑' j : Fin (k + 1), PMF.uniformOfFintype (Fin (k + 1)) j *
                  PMF.pure (match proofs[j.val]? with
                    | none => false
                    | some xπ => Escapes N E Rel ct.1 ct.2 xπ.1 xπ.2) true := by
              refine le_trans ?_ (le_tsum _ idx)
              simp only [idx, PMF.uniformOfFintype_apply, Fintype.card_fin,
                List.getElem?_eq_getElem hi, hesc, PMF.pure_apply, ite_true, mul_one, le_refl]
            calc PMF.pure true true = 1 := by simp [PMF.pure_apply]
              _ = ((k + 1 : ℕ) : ℝ≥0∞) * ((k + 1 : ℕ) : ℝ≥0∞)⁻¹ :=
                  (ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k))
                    (ENNReal.natCast_ne_top _)).symm
              _ ≤ _ := mul_le_mul_of_nonneg_left hterm zero_le
        · rw [(PMF.apply_eq_zero_iff _ proofs).mpr hp, zero_mul, zero_mul, mul_zero]
      · rw [(PMF.apply_eq_zero_iff _ ct).mpr hct, zero_mul, zero_mul, mul_zero]
    have hreal := ENNReal.toReal_mono
      (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (PMF.apply_ne_top _ _)) hmass
    rw [ENNReal.toReal_mul, ENNReal.toReal_natCast] at hreal
    exact hreal

end NIZK

end MoleSpec.Credential
