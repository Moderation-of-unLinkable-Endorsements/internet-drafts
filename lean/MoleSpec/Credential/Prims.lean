module

public import MoleSpec.Credential.Reduction
public import CslibFrontier.Crypto.Computational.Commitment.Scheme
public import CslibFrontier.Crypto.Computational.Signature.Scheme
public import CslibFrontier.Crypto.Protocols.NIZK.CRS

/-!
# The primitives of VOLE-ACT and their games

VOLE-ACT is built from three primitives (VOLE-ACT, `{#overview}`): a signature scheme, a
commitment, and a non-interactive zero-knowledge proof. This module takes them from
`cslib-frontier` and states the security of each as a game in the vocabulary of
`MoleSpec.Games`, with the oracles that the reductions of `MoleSpec.Credential.Discharge` call.

* The signature scheme is a `Cslib.Crypto.Signature.Scheme`. Its game is existential
  unforgeability under chosen-message attack, `sigGame`; it is the experiment
  `Cslib.Crypto.Signature.Scheme.eufCmaExperiment` written with the state in the open
  (`pr_run_sigGame`).
* The commitment is a function of a key, a message and an opening, as `Com` of VOLE-ACT is
  (`{#commitment}`), packaged as `HashCommitment`. Opening it is recomputing it, which makes it
  a `Cslib.Crypto.Commitment.Scheme` (`HashCommitment.toScheme`). Binding is that scheme's
  `bindingExperiment`. Hiding is the game `hideGame`, in which an adversary asks for
  commitments to the left or to the right message of pairs of its choice, many times.
* The proof system is a `Cslib.Crypto.Protocols.CRSNIZK`. Zero knowledge is the pair of games
  `zkRealGame` and `zkSimGame`, in which an adversary asks for proofs of true statements of its
  choice, many times; with one query they are `CRSNIZK.zkRealExperiment` and
  `CRSNIZK.zkSimExperiment`. Knowledge soundness is `ksExperiment`: an extractor that holds the
  trapdoor must find a witness in every accepting proof the adversary outputs.

## Main definitions

* `MoleSpec.Credential.sigGame`, `MoleSpec.Credential.sigUfAdv`.
* `MoleSpec.Credential.HashCommitment`, `MoleSpec.Credential.HashCommitment.toScheme`,
  `MoleSpec.Credential.hideGame`, `MoleSpec.Credential.hideAdv`,
  `MoleSpec.Credential.bindAdv`.
* `MoleSpec.Credential.zkRealGame`, `MoleSpec.Credential.zkSimGame`,
  `MoleSpec.Credential.zkAdv`.
* `MoleSpec.Credential.Extractor`, `MoleSpec.Credential.ksExperiment`,
  `MoleSpec.Credential.ksAdv`.

## Main results

* `MoleSpec.Credential.pr_run_sigGame`: `sigGame` is the experiment `eufCmaExperiment` of
  `cslib-frontier`.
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
  /-- Sample a key. A fixed public function has a key space with one element. -/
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

end Commitment

/-! ### Non-interactive zero-knowledge proofs -/

section NIZK

open Cslib.Crypto.Protocols

variable {CRS Trap X W Pi : Type}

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

/-- The zero-knowledge advantage of `B`: its advantage in telling honest proofs under an honest
reference string from simulated proofs under a simulated one. -/
noncomputable def zkAdv (N : CRSNIZK CRS Trap X W Pi) (Rel : W → X → Prop)
    (B : CRS → ProbOracleComp (fun _ : TrueStatement Rel => Pi) Bool) : ℝ≥0 :=
  Adv[(zkRealGame N Rel).run B, (zkSimGame N Rel).run B]

/-- A knowledge extractor for a proof system: from the trapdoor of a simulated reference string,
a statement and a proof, it computes a candidate witness. -/
abbrev Extractor (CRS Trap X W Pi : Type) : Type := CRS → Trap → X → Pi → Option W

/-- A proof escapes the extractor when it is accepted but the extractor does not find a witness
of its statement in it. -/
def Escapes (N : CRSNIZK CRS Trap X W Pi) (E : Extractor CRS Trap X W Pi) (Rel : W → X → Prop)
    [∀ w x, Decidable (Rel w x)] (crs : CRS) (td : Trap) (x : X) (π : Pi) : Bool :=
  N.verify crs x π && !((E crs td x π).any fun w => decide (Rel w x))

/-- **Knowledge soundness**, as an experiment. The adversary receives a reference string that
comes with a trapdoor it does not see, and outputs statements with proofs. It wins when one of
the proofs is accepted but the extractor, which holds the trapdoor, finds no witness in it. -/
def ksExperiment (N : CRSNIZK CRS Trap X W Pi) (E : Extractor CRS Trap X W Pi)
    (Rel : W → X → Prop) [∀ w x, Decidable (Rel w x)] (B : CRS → ProbComp (List (X × Pi))) :
    Experiment :=
  N.simSetup >>= fun ct => B ct.1 >>= fun proofs =>
    pure (proofs.any fun xπ => Escapes N E Rel ct.1 ct.2 xπ.1 xπ.2)

/-- The knowledge-soundness advantage of `B` against the extractor `E`. -/
noncomputable def ksAdv (N : CRSNIZK CRS Trap X W Pi) (E : Extractor CRS Trap X W Pi)
    (Rel : W → X → Prop) [∀ w x, Decidable (Rel w x)] (B : CRS → ProbComp (List (X × Pi))) : ℝ :=
  Pr[ksExperiment N E Rel B]

end NIZK

end MoleSpec.Credential
