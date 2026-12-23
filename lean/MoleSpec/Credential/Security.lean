module

public import MoleSpec.Credential.Invariant
import CslibFrontier.Tactic.SuppCases

/-!
# Credentials: conservation and revocation

The security of a Credential scheme for Moderators (architecture draft, "Security Goals and
Threat Model": an accepted Credential is one the Moderator issued, and once presented it is not
accepted again unless the Moderator issues a replacement). This module states it for a
deployment with many Moderators, any of which the adversary may corrupt, and reduces it to
properties of the scheme at a single Moderator.

The properties of the scheme are the two advantages below. They are assumptions about an
abstract scheme here; `MoleSpec.Credential.Discharge` bounds them for VOLE-ACT.

* `actConservationAdv`: the probability that an adversary playing every Client of one Moderator
  spends more credits in some credential context than the Moderator granted and refunded there.
* `actHonestZeroForgeAdv`: the probability that an adversary holding the Credentials of honest
  Clients has a presentation accepted that spends from Credentials of balance zero.

## Main definitions

* `MoleSpec.Credential.consExperiment`, `MoleSpec.Credential.actConservationAdv`: credit
  conservation at one Moderator.
* `MoleSpec.Credential.honestExperiment`, `MoleSpec.Credential.actHonestZeroForgeAdv`,
  `MoleSpec.Credential.actHonestForgeAdv`: revocation at one Moderator.
* `MoleSpec.Credential.multiConsExperiment`, `MoleSpec.Credential.multiForgeExperiment`,
  `MoleSpec.Credential.multiHonestExperiment`, `MoleSpec.Credential.multiBinExperiment`: the same
  games with `n` Moderators and corruption.

## Main results

* `MoleSpec.Credential.s4_credit_conservation`: `S4`. At every Moderator that is not corrupted,
  and in every credential context, the credits spent do not exceed the credits granted and
  refunded, except with probability at most the sum of `n` conservation advantages.
* `MoleSpec.Credential.h2_unforgeability`: `H2`. At a Moderator that is not corrupted, no
  presentation is accepted in a context in which the Moderator issued nothing.
* `MoleSpec.Credential.s6_revocation_sticks`: `S6`. At a Moderator that is not corrupted, a
  Credential that an honest Client received with balance zero cannot be presented for a
  positive amount, except with probability at most the sum of `n` advantages
  `actHonestZeroForgeAdv`.
* `MoleSpec.Credential.pr_binExperiment`, `MoleSpec.Credential.s4_binary`: the two-valued
  specialization. The number of accepted presentations does not exceed the number of
  Credentials issued as `ok`, with exactly the conservation advantage of the translated
  adversary; issuances as `blocked` add nothing.
-/

@[expose] public section

namespace MoleSpec.Credential

open Cslib Cslib.Crypto Cslib.Probability

variable {w : ℕ} {T : ActTypes} [DecidableEq T.Ctx] [DecidableEq T.Nf]

/-! ### Averaging over the public parameters -/

/-- An experiment that, for every outcome of a setup, succeeds no more often than another does
so after averaging over the setup. -/
private theorem pr_bind_le {α : Type} (setup : ProbComp α) {X Y : α → Experiment}
    (h : ∀ a ∈ (ProbComp.eval setup).support,
      ProbComp.eval (X a) true ≤ ProbComp.eval (Y a) true) :
    Pr[setup >>= X] ≤ Pr[setup >>= Y] := by
  have hsum := eval_bind_true_le_sum (Finset.univ : Finset Unit) setup (X := X)
    (Y := fun _ => Y) (fun a ha => by simpa using h a ha)
  exact pr_le_of_eval_le (by simpa using hsum)

/-- The bound of `eval_run_multiGame_le` for games that depend on public parameters, averaged
over the parameters: winning at a copy that is not corrupted is at most as likely as the sum,
over the positions, of winning the single game with the reduction that plants it there. -/
private theorem pr_bind_multiGame_le {PP Query σ Pub Out K : Type} {spec : Query → Type}
    (setup : ProbComp PP) (n : ℕ) (G : PP → OracleGame spec σ Pub Out) (key : σ → K)
    (A : PP → (Fin n → Pub) →
      ProbOracleComp (MultiQuery.Reply (n := n) spec K) (Fin n × Out)) :
    Pr[setup >>= fun pp => (multiGame n (G pp) key).run (A pp)] ≤
      ∑ m : Fin n,
        Pr[setup >>= fun pp => (G pp).run ((multiReduction n (G pp) key m).adv (A pp))] :=
  pr_le_sum_of_eval_le Finset.univ (eval_bind_true_le_sum Finset.univ setup
    fun pp _ => eval_run_multiGame_le n (G pp) key (A pp))

/-! ### One Moderator -/

/-- An adversary against credit conservation at one Moderator: given the public parameters and
the Moderator's public key, it plays every Client and names a credential context. -/
abbrev ConsAdversary (w : ℕ) (T : ActTypes) : Type :=
  T.PP → T.PK → ProbOracleComp (ModQuery.Reply (w := w) (T := T)) T.Ctx

/-- The credit conservation experiment: sample the public parameters and play `consGame`. -/
def consExperiment (S : ActScheme w T) (A : ConsAdversary w T) : Experiment :=
  S.setup >>= fun pp => (consGame S pp).run (A pp)

/-- **The conservation advantage** of `A`: the probability that, in the context it names, the
Moderator accepted presentations spending more credits than it granted and refunded. -/
noncomputable def actConservationAdv (S : ActScheme w T) (A : ConsAdversary w T) : ℝ :=
  Pr[consExperiment S A]

/-- An adversary in the game for revocation at one Moderator. -/
abbrev HonestAdversary (w : ℕ) (T : ActTypes) : Type :=
  T.PP → T.PK → ProbOracleComp (HonestQuery.Reply (w := w) (T := T)) Unit

/-- The experiment for revocation: sample the public parameters and play `honestGame`. -/
def honestExperiment (S : ActScheme w T) (zero : Bool) (A : HonestAdversary w T) : Experiment :=
  S.setup >>= fun pp => (honestGame S pp zero).run (A pp)

/-- **The zero-balance forgery advantage** of `A`: the probability that the Moderator accepts a
presentation, submitted by `A`, that spends at least one credit under the nullifier of honest
Credentials that all have balance zero. -/
noncomputable def actHonestZeroForgeAdv (S : ActScheme w T) (A : HonestAdversary w T) : ℝ :=
  Pr[honestExperiment S true A]

/-- The honest-Credential forgery advantage of `A`: the probability that the Moderator accepts a
presentation, submitted by `A`, that is not covered by an honest Credential with the same
context and nullifier and a balance of at least the amount spent. -/
noncomputable def actHonestForgeAdv (S : ActScheme w T) (A : HonestAdversary w T) : ℝ :=
  Pr[honestExperiment S false A]

/-- Spending from revoked Credentials is a special case of spending what no honest Credential
covers. -/
theorem actHonestZeroForgeAdv_le (S : ActScheme w T) (A : HonestAdversary w T) :
    actHonestZeroForgeAdv S A ≤ actHonestForgeAdv S A := by
  refine pr_bind_le S.setup fun pp _ => ?_
  -- The two games are one game with two events, and the first event implies the second.
  exact OracleGame.eval_run_true_le_of_imp (honestGame S pp false) (honestGame S pp true).finish
    (honestGame S pp false).finish (A pp) fun z _ => honestGame_finish_zero_imp S pp z.1 z.2

/-! ### Many Moderators, some corrupted -/

/-- An adversary against credit conservation at `n` Moderators: it plays every Client, may
corrupt Moderators and receive their secret keys, and names a Moderator and a context. -/
abbrev MultiConsAdversary (w : ℕ) (T : ActTypes) (n : ℕ) : Type :=
  T.PP → (Fin n → T.PK) → ProbOracleComp
    (MultiQuery.Reply (n := n) (ModQuery.Reply (w := w) (T := T)) T.SK) (Fin n × T.Ctx)

/-- Credit conservation with `n` Moderators: the adversary wins when the Moderator it names is
not corrupted and, in the context it names, that Moderator accepted presentations spending more
credits than it granted and refunded. -/
def multiConsExperiment (S : ActScheme w T) (n : ℕ) (A : MultiConsAdversary w T n) : Experiment :=
  S.setup >>= fun pp => (multiGame n (consGame S pp) (·.sk)).run (A pp)

/-- The adversary against one Moderator that `A` yields when the Moderator is planted at
position `m` among `n`, and the reduction runs the other `n - 1` Moderators itself. -/
def multiConsReduction (S : ActScheme w T) (n : ℕ) (m : Fin n) (A : MultiConsAdversary w T n) :
    ConsAdversary w T :=
  fun pp => (multiReduction n (consGame S pp) (·.sk) m).adv (A pp)

/-- **`S4`: credit is conserved at every Moderator that is not corrupted.** In a deployment with
`n` Moderators, an adversary that plays every Client and corrupts Moderators as it likes makes
some uncorrupted Moderator accept, in some credential context, presentations spending more than
that Moderator granted at initial issuance plus what it refunded in updates, with probability at
most the sum over the Moderators of the conservation advantage of `multiConsReduction`. -/
theorem s4_credit_conservation (S : ActScheme w T) (n : ℕ) (A : MultiConsAdversary w T n) :
    Pr[multiConsExperiment S n A] ≤
      ∑ m : Fin n, actConservationAdv S (multiConsReduction S n m A) :=
  pr_bind_multiGame_le S.setup n (fun pp => consGame S pp) (·.sk) A

/-- The reductions of `s4_credit_conservation` make at most as many queries as `A`. -/
theorem isQueryBounded_multiConsReduction (S : ActScheme w T) (n : ℕ) (m : Fin n)
    {A : MultiConsAdversary w T n} {q : ℕ} (hA : ∀ pp pks, (A pp pks).IsQueryBounded q)
    (pp : T.PP) (pk : T.PK) : (multiConsReduction S n m A pp pk).IsQueryBounded q :=
  isQueryBounded_multiReduction n (consGame S pp) (·.sk) m (hA pp) pk

/-- The experiment for `H2` with `n` Moderators: the adversary wins when the Moderator it names
is not corrupted and accepted a presentation spending a positive amount in the context it names,
although it never granted or refunded a credit in that context. -/
def multiForgeExperiment (S : ActScheme w T) (n : ℕ) (A : MultiConsAdversary w T n) : Experiment :=
  S.setup >>= fun pp =>
    (multiGame n ((consGame S pp).withFinish fun ctx st =>
      decide (st.ledger.granted ctx = 0 ∧ st.ledger.refunded ctx = 0 ∧ 0 < st.ledger.spent ctx))
      (·.sk)).run (A pp)

/-- **`H2`: only the Moderator's own Credentials are accepted.** A Moderator that is not
corrupted accepts no presentation of a positive amount in a context in which it issued nothing,
except with probability at most the bound of `s4_credit_conservation`. -/
theorem h2_unforgeability (S : ActScheme w T) (n : ℕ) (A : MultiConsAdversary w T n) :
    Pr[multiForgeExperiment S n A] ≤
      ∑ m : Fin n, actConservationAdv S (multiConsReduction S n m A) := by
  refine le_trans (pr_bind_le S.setup fun pp _ => ?_) (s4_credit_conservation S n A)
  -- Both experiments measure an event of the same many-Moderator game. A Moderator that
  -- granted and refunded nothing in a context but accepted a positive spend there did not
  -- conserve credit there.
  refine OracleGame.eval_run_true_le_of_imp (multiGame n (consGame S pp) (·.sk))
    (fun out st => decide (out.1 ∉ st.corrupted) &&
      decide ((st.inst out.1).ledger.granted out.2 = 0 ∧
        (st.inst out.1).ledger.refunded out.2 = 0 ∧ 0 < (st.inst out.1).ledger.spent out.2))
    (multiGame n (consGame S pp) (·.sk)).finish (A pp) fun z _ hz => ?_
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hz
  obtain ⟨hcorrupt, hgranted, hrefunded, hspent⟩ := hz
  simp only [multiGame, consGame, Ledger.Conserved, Bool.and_eq_true, decide_eq_true_eq,
    Bool.not_eq_true']
  exact ⟨hcorrupt, decide_eq_false (by omega)⟩

/-- An adversary in the game for revocation at `n` Moderators. -/
abbrev MultiHonestAdversary (w : ℕ) (T : ActTypes) (n : ℕ) : Type :=
  T.PP → (Fin n → T.PK) → ProbOracleComp
    (MultiQuery.Reply (n := n) (HonestQuery.Reply (w := w) (T := T)) T.SK) (Fin n × Unit)

/-- The game for revocation with `n` Moderators, each serving its own honest Clients. The
adversary wins at the Moderator it names if that Moderator is not corrupted. -/
def multiHonestExperiment (S : ActScheme w T) (n : ℕ) (zero : Bool)
    (A : MultiHonestAdversary w T n) : Experiment :=
  S.setup >>= fun pp => (multiGame n (honestGame S pp zero) (·.sk)).run (A pp)

/-- The adversary against one Moderator that `A` yields when the Moderator is planted at
position `m` among `n`. -/
def multiHonestReduction (S : ActScheme w T) (n : ℕ) (zero : Bool) (m : Fin n)
    (A : MultiHonestAdversary w T n) : HonestAdversary w T :=
  fun pp => (multiReduction n (honestGame S pp zero) (·.sk) m).adv (A pp)

/-- **`S6`: revocation sticks.** If an honest Client's replacement Credential is issued with
balance zero, then no adversary, even one that holds that Credential and the Credentials of
every other honest Client and corrupts other Moderators, has a presentation of a positive amount
accepted under that Credential's nullifier at a Moderator that is not corrupted, except with
probability at most the sum over the Moderators of `actHonestZeroForgeAdv`. -/
theorem s6_revocation_sticks (S : ActScheme w T) (n : ℕ) (A : MultiHonestAdversary w T n) :
    Pr[multiHonestExperiment S n true A] ≤
      ∑ m : Fin n, actHonestZeroForgeAdv S (multiHonestReduction S n true m A) :=
  pr_bind_multiGame_le S.setup n (fun pp => honestGame S pp true) (·.sk) A

/-- The stronger form of `S6`: at a Moderator that is not corrupted, every accepted presentation
that the adversary submits is covered by an honest Credential with the same nullifier and a
balance of at least the amount spent. -/
theorem s6_honest_credentials_cover (S : ActScheme w T) (n : ℕ)
    (A : MultiHonestAdversary w T n) :
    Pr[multiHonestExperiment S n false A] ≤
      ∑ m : Fin n, actHonestForgeAdv S (multiHonestReduction S n false m A) :=
  pr_bind_multiGame_le S.setup n (fun pp => honestGame S pp false) (·.sk) A

/-- The reductions of `s6_revocation_sticks` make at most as many queries as `A`. -/
theorem isQueryBounded_multiHonestReduction (S : ActScheme w T) (n : ℕ) (zero : Bool)
    (m : Fin n) {A : MultiHonestAdversary w T n} {q : ℕ}
    (hA : ∀ pp pks, (A pp pks).IsQueryBounded q) (pp : T.PP) (pk : T.PK) :
    (multiHonestReduction S n zero m A pp pk).IsQueryBounded q :=
  isQueryBounded_multiReduction n (honestGame S pp zero) (·.sk) m (hA pp) pk

/-! ### The two-valued specialization -/

/-- An adversary against a two-valued Moderator. -/
abbrev BinAdversary (T : ActTypes) : Type :=
  T.PP → T.PK → ProbOracleComp (BinQuery.Reply (T := T)) T.Ctx

/-- The two-valued conservation experiment at one Moderator. -/
def binExperiment (S : ActScheme 16 T) (A : BinAdversary T) : Experiment :=
  S.setup >>= fun pp => (binGame S pp).run (A pp)

/-- The 16-bit adversary that a two-valued adversary stands for. -/
def BinAdversary.toCons (A : BinAdversary T) : ConsAdversary 16 T :=
  fun pp pk => binToMod (A pp pk)

/-- **`S4` for the two-valued Credential, at one Moderator.** The probability that a two-valued
Moderator accepts more presentations in a context than it issued Credentials as `ok` there is
exactly the conservation advantage of the 16-bit adversary `A.toCons`. -/
theorem pr_binExperiment (S : ActScheme 16 T) (A : BinAdversary T) :
    Pr[binExperiment S A] = actConservationAdv S A.toCons := by
  have heval : ProbComp.eval (binExperiment S A) = ProbComp.eval (consExperiment S A.toCons) :=
    eval_bind_congr_of_support S.setup fun pp _ => eval_run_binGame S pp (A pp)
  rw [actConservationAdv, heval]

omit [DecidableEq T.Ctx] [DecidableEq T.Nf] in
/-- The translation of a two-valued adversary makes as many queries as the adversary. -/
theorem isQueryBounded_toCons {A : BinAdversary T} {q : ℕ}
    (hA : ∀ pp pk, (A pp pk).IsQueryBounded q) (pp : T.PP) (pk : T.PK) :
    (A.toCons pp pk).IsQueryBounded q :=
  ProbOracleComp.IsQueryBounded.simulate
    (fun q : BinQuery T => ProbOracleComp.IsQueryBounded.query q.toMod) (hA pp pk)

/-- An adversary against `n` two-valued Moderators with corruption. -/
abbrev MultiBinAdversary (T : ActTypes) (n : ℕ) : Type :=
  T.PP → (Fin n → T.PK) → ProbOracleComp
    (MultiQuery.Reply (n := n) (BinQuery.Reply (T := T)) T.SK) (Fin n × T.Ctx)

/-- The two-valued conservation experiment with `n` Moderators and corruption. -/
def multiBinExperiment (S : ActScheme 16 T) (n : ℕ) (A : MultiBinAdversary T n) : Experiment :=
  S.setup >>= fun pp => (multiGame n (binGame S pp) (·.sk)).run (A pp)

/-- The two-valued adversary against one Moderator that `A` yields when the Moderator is planted
at position `m` among `n`. -/
def multiBinReduction (S : ActScheme 16 T) (n : ℕ) (m : Fin n) (A : MultiBinAdversary T n) :
    BinAdversary T :=
  fun pp => (multiReduction n (binGame S pp) (·.sk) m).adv (A pp)

/-- **`S4` for the two-valued Credential.** At every two-valued Moderator that is not corrupted,
and in every context, the number of accepted presentations does not exceed the number of
Credentials issued as `ok`, at initial issuance or as a replacement, except with probability at
most the sum over the Moderators of the 16-bit conservation advantage of the translated
reduction. Issuances as `blocked` are not counted: they add no budget. -/
theorem s4_binary (S : ActScheme 16 T) (n : ℕ) (A : MultiBinAdversary T n) :
    Pr[multiBinExperiment S n A] ≤
      ∑ m : Fin n, actConservationAdv S (multiBinReduction S n m A).toCons :=
  (pr_bind_multiGame_le S.setup n (fun pp => binGame S pp) (·.sk) A).trans
    (Finset.sum_le_sum fun m _ => (pr_binExperiment S (multiBinReduction S n m A)).le)

/-- Issuing a Credential as `blocked` adds nothing to the number of Credentials issued as `ok`:
neither an initial issuance nor a replacement with standing `blocked` changes the count. -/
theorem okIssued_blocked (S : ActScheme 16 T) (pp : T.PP) (st : BinState T) :
    (∀ ctx req, ∀ z ∈ (ProbComp.eval (binOracle S pp (.issue ctx .blocked req) st)).support,
      z.2.ledger.okIssued = st.ledger.okIssued) ∧
    ∀ h, ∀ z ∈ (ProbComp.eval (binOracle S pp (.replace h .blocked) st)).support,
      z.2.ledger.okIssued = st.ledger.okIssued := by
  refine ⟨fun ctx req z hz => ?_, fun h z hz => ?_⟩
  · simp only [binOracle] at hz
    supp_cases hz with ⟨o, -, hz⟩
    cases o with
    | none =>
      supp_cases hz
      rfl
    | some resp =>
      supp_cases hz
      exact Function.update_eq_self ctx st.ledger.okIssued
  · simp only [binOracle] at hz
    split at hz
    · rename_i ctx pres _
      supp_cases hz with ⟨o, -, hz⟩
      cases o with
      | none =>
        supp_cases hz
        rfl
      | some u =>
        supp_cases hz
        exact Function.update_eq_self ctx st.ledger.okIssued
    · supp_cases hz
      rfl

end MoleSpec.Credential
