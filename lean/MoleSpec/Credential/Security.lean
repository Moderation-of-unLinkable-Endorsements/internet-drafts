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

The properties of the scheme are the single-Moderator advantages below. They are assumptions about
an abstract scheme here; `MoleSpec.Credential.Discharge` bounds them for VOLE-ACT.

* `actConservationAdv`: the probability that an adversary playing every Client of one Moderator
  spends more credits in the credential context it names than the Moderator granted and refunded
  there.
* `actForgeAdv`: the probability that an adversary playing every Client of one Moderator has at
  least one presentation accepted (including `s = 0`) in a named context where the Moderator
  completed zero initial issuances (`issuedCount ctx = 0`).
* `actHonestZeroForgeAdv` (and the stronger `actHonestForgeAdv`): in `honestGame` (no raw `issue`
  even for `c = 0`, no `update` on `submit` even for `r = 0`, and `present` gated on
  `Balance.update`), the probability that an accepted submission satisfies `SpendsRevoked` (resp.
  `¬Covered`) against the *final* list of honest Credentials `st.notes`.

Every `n`-Moderator experiment below uses `multiGame`, which tests only the single `(m, out)`
named by the adversary at the end of the run (checking `m ∉ corrupted`). In `consGame`,
`forgeGame` and `binGame`, the adversary sees every ledger change, so naming `(m, ctx)` is
equivalent up to output bookkeeping; in `honestGame`, the adversary may not know which `m`
triggered `SpendsRevoked` without calling `reveal`, and `SpendsRevoked`/`Covered` are evaluated on
the final `st.notes` rather than at `submit` time.

## Main definitions

* `MoleSpec.Credential.consExperiment`, `MoleSpec.Credential.actConservationAdv`: credit
  conservation at one Moderator.
* `MoleSpec.Credential.forgeGame`, `MoleSpec.Credential.forgeExperiment`,
  `MoleSpec.Credential.actForgeAdv`: unissued-context unforgeability at one Moderator.
* `MoleSpec.Credential.honestExperiment`, `MoleSpec.Credential.actHonestZeroForgeAdv`,
  `MoleSpec.Credential.actHonestForgeAdv`: revocation and coverage at one Moderator.
* `MoleSpec.Credential.multiConsExperiment`, `MoleSpec.Credential.multiForgeExperiment`,
  `MoleSpec.Credential.multiHonestExperiment`, `MoleSpec.Credential.multiBinExperiment`: the same
  games with `n` Moderators and corruption.

## Main results

* `MoleSpec.Credential.s4_credit_conservation`: `S4`. At the adversary-named Moderator (if
  uncorrupted) and named context at the end of the run, spent credits exceed granted plus refunded
  credits with probability at most the sum of `n` conservation advantages.
* `MoleSpec.Credential.h2_unforgeability`: `H2`. At the adversary-named Moderator (if uncorrupted)
  and named context with `issuedCount ctx = 0`, the probability that any presentation is accepted
  (including `s = 0` and subsequent `refund` bootstrapping) is at most the sum of `n` advantages
  `actForgeAdv`. Contexts with `issuedCount ctx > 0` are not covered by `H2`.
* `MoleSpec.Credential.s6_revocation_sticks`: `S6` (`zero = true`). At the adversary-named
  Moderator (if uncorrupted) in `honestGame`, the probability that an accepted positive-amount
  submission shares `(ctx, nf)` with honest Credentials in the final `st.notes` that *all* have
  balance zero (excluding nullifier collisions with positive-balance honest notes, even issued
  later) is at most the sum of `n` advantages `actHonestZeroForgeAdv`. Fresh-nullifier forgeries
  and overspends are bounded instead by `s6_honest_credentials_cover` (`zero = false`).
* `MoleSpec.Credential.pr_binExperiment`, `MoleSpec.Credential.s4_binary`: the two-valued
  specialization. At the named uncorrupted Moderator and named context, accepted presentations
  exceed Credentials issued as `ok` (at initial issuance or as a replacement) with probability at
  most the sum of the translated 16-bit conservation advantages; `blocked` issuances add nothing.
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

/-- **The unissued-context forgery game** at one Moderator, for public parameters `pp`. It runs
`consGame`, and the adversary wins when, in the context it names at the end, the Moderator
completed no initial issuance (`issuedCount ctx = 0`, including zero-balance issuances) yet
accepted at least one presentation (including `s = 0`, so `s = 0` followed by `refund`
bootstrapping also counts as a win). -/
def forgeGame (S : ActScheme w T) (pp : T.PP) :
    OracleGame (ModQuery.Reply (w := w) (T := T)) (ModState T) T.PK T.Ctx :=
  (consGame S pp).withFinish fun ctx st =>
    decide (st.ledger.issuedCount ctx = 0 ∧ st.ledger.HasAccepted ctx)

/-- The unissued-context forgery experiment: sample the public parameters and play `forgeGame`. -/
def forgeExperiment (S : ActScheme w T) (A : ConsAdversary w T) : Experiment :=
  S.setup >>= fun pp => (forgeGame S pp).run (A pp)

/-- **The unissued-context forgery advantage** of `A`: the probability that, in the context it
names, the Moderator completed no initial issuance yet accepted at least one presentation
(including `s = 0`). -/
noncomputable def actForgeAdv (S : ActScheme w T) (A : ConsAdversary w T) : ℝ :=
  Pr[forgeExperiment S A]

/-- An adversary in the game for revocation at one Moderator. -/
abbrev HonestAdversary (w : ℕ) (T : ActTypes) : Type :=
  T.PP → T.PK → ProbOracleComp (HonestQuery.Reply (w := w) (T := T)) Unit

/-- The experiment for revocation: sample the public parameters and play `honestGame`. -/
def honestExperiment (S : ActScheme w T) (zero : Bool) (A : HonestAdversary w T) : Experiment :=
  S.setup >>= fun pp => (honestGame S pp zero).run (A pp)

/-- **The zero-balance forgery advantage** of `A`: in `honestGame` (evaluated on the final
`st.notes`), the probability that the Moderator accepts a presentation submitted by `A` that
spends at least one credit under the nullifier of honest Credentials in the same context that all
have balance zero (so a collision with a positive-balance honest note, even issued later, does not
count as a win). -/
noncomputable def actHonestZeroForgeAdv (S : ActScheme w T) (A : HonestAdversary w T) : ℝ :=
  Pr[honestExperiment S true A]

/-- The honest-Credential forgery advantage of `A`: in `honestGame` (evaluated on the final
`st.notes`), the probability that the Moderator accepts a presentation submitted by `A` that is
not covered by any honest Credential with the same context and nullifier and a balance of at least
the amount spent. -/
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

/-- **`S4`: credit conservation at an adversary-named uncorrupted Moderator.** In a deployment
with `n` Moderators, an adversary that plays every Client and adaptively corrupts Moderators
outputs `(m, ctx)` at the end of the run; the probability that `m` is uncorrupted and, in `ctx`,
accepted presentations spending more than it granted at initial issuance plus what it refunded in
updates is at most the sum over `m : Fin n` of `actConservationAdv` of `multiConsReduction`. -/
theorem s4_credit_conservation (S : ActScheme w T) (n : ℕ) (A : MultiConsAdversary w T n) :
    Pr[multiConsExperiment S n A] ≤
      ∑ m : Fin n, actConservationAdv S (multiConsReduction S n m A) :=
  pr_bind_multiGame_le S.setup n (fun pp => consGame S pp) (·.sk) A

/-- The reductions of `s4_credit_conservation` and `h2_unforgeability` make at most as many
queries as `A`. -/
theorem isQueryBounded_multiConsReduction (S : ActScheme w T) (n : ℕ) (m : Fin n)
    {A : MultiConsAdversary w T n} {q : ℕ} (hA : ∀ pp pks, (A pp pks).IsQueryBounded q)
    (pp : T.PP) (pk : T.PK) : (multiConsReduction S n m A pp pk).IsQueryBounded q :=
  isQueryBounded_multiReduction n (consGame S pp) (·.sk) m (hA pp) pk

/-- The experiment for `H2` with `n` Moderators: the adversary wins when the Moderator `m` it
names at the end is not corrupted, completed no initial issuance in the named context `ctx`
(`issuedCount ctx = 0`, including zero-balance issuances), and accepted at least one presentation
in `ctx` (including `s = 0`, catching `s = 0` followed by `refund` bootstrapping). -/
def multiForgeExperiment (S : ActScheme w T) (n : ℕ) (A : MultiConsAdversary w T n) : Experiment :=
  S.setup >>= fun pp => (multiGame n (forgeGame S pp) (·.sk)).run (A pp)

/-- **`H2`: no presentation is accepted in an unissued context.** For the `(m, ctx)` named by `A`
at the end of the run, the probability that `m` is uncorrupted, has `issuedCount ctx = 0`, and
accepted at least one presentation in `ctx` (including `s = 0` or `s = 0` followed by `refund`) is
at most the sum over `m : Fin n` of `actForgeAdv` of `multiConsReduction`. This does not constrain
contexts with `issuedCount ctx > 0` (which are covered by `s4_credit_conservation` and `S6`). -/
theorem h2_unforgeability (S : ActScheme w T) (n : ℕ) (A : MultiConsAdversary w T n) :
    Pr[multiForgeExperiment S n A] ≤
      ∑ m : Fin n, actForgeAdv S (multiConsReduction S n m A) :=
  pr_bind_multiGame_le S.setup n (fun pp => forgeGame S pp) (·.sk) A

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

/-- **`S6`: revocation sticks (`zero = true`).** At the single Moderator `m` named by `A` at the
end of the `n`-Moderator `honestGame` (no raw `issue` even for `c = 0`, no `update` on `submit`
even for `r = 0`, `present` gated on `Balance.update`), the probability that `m` is uncorrupted
and accepted a positive-amount submission under a `(ctx, nf)` that appears in `m`'s *final*
`st.notes` and whose matching honest Credentials *all* have balance zero is at most the sum over
`m : Fin n` of `actHonestZeroForgeAdv`. Nullifier collisions with a positive-balance honest
Credential in the same context (even issued later) are excluded by `SpendsRevoked`, `A` may not
know which `m` won without calling `reveal`, and fresh-nullifier forgeries are covered instead by
`s6_honest_credentials_cover`. -/
theorem s6_revocation_sticks (S : ActScheme w T) (n : ℕ) (A : MultiHonestAdversary w T n) :
    Pr[multiHonestExperiment S n true A] ≤
      ∑ m : Fin n, actHonestZeroForgeAdv S (multiHonestReduction S n true m A) :=
  pr_bind_multiGame_le S.setup n (fun pp => honestGame S pp true) (·.sk) A

/-- The stronger form of `S6` (`zero = false`): at the single Moderator `m` named by `A` at the
end of the `n`-Moderator `honestGame`, the probability that `m` is uncorrupted and accepted a
submission not covered by any honest Credential in `m`'s *final* `st.notes` with the same context,
the same nullifier, and a balance of at least the amount spent (covering fresh-nullifier forgeries
and overspends, under `honestGame`'s oracle restrictions) is at most the sum over `m : Fin n` of
`actHonestForgeAdv`. -/
theorem s6_honest_credentials_cover (S : ActScheme w T) (n : ℕ)
    (A : MultiHonestAdversary w T n) :
    Pr[multiHonestExperiment S n false A] ≤
      ∑ m : Fin n, actHonestForgeAdv S (multiHonestReduction S n false m A) :=
  pr_bind_multiGame_le S.setup n (fun pp => honestGame S pp false) (·.sk) A

/-- The reductions of `s6_revocation_sticks` and `s6_honest_credentials_cover` make at most as
many queries as `A`. -/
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

/-- **`S4` for the two-valued Credential.** For the `(m, ctx)` named by `A` at the end of the
`n`-Moderator `binGame`, the probability that `m` is uncorrupted and accepted more presentations
in `ctx` than it issued Credentials as `ok` there (at initial issuance or as a replacement) is at
most the sum over `m : Fin n` of the 16-bit conservation advantage of the translated reduction.
Issuances as `blocked` are not counted: they add no budget. -/
theorem s4_binary (S : ActScheme 16 T) (n : ℕ) (A : MultiBinAdversary T n) :
    Pr[multiBinExperiment S n A] ≤
      ∑ m : Fin n, actConservationAdv S (multiBinReduction S n m A).toCons :=
  (pr_bind_multiGame_le S.setup n (fun pp => binGame S pp) (·.sk) A).trans
    (Finset.sum_le_sum fun m _ => (pr_binExperiment S (multiBinReduction S n m A)).le)

/-- The reductions of `s4_binary` make at most as many queries as `A`. -/
theorem isQueryBounded_multiBinReduction (S : ActScheme 16 T) (n : ℕ) (m : Fin n)
    {A : MultiBinAdversary T n} {q : ℕ} (hA : ∀ pp pks, (A pp pks).IsQueryBounded q)
    (pp : T.PP) (pk : T.PK) : (multiBinReduction S n m A pp pk).IsQueryBounded q :=
  isQueryBounded_multiReduction n (binGame S pp) (·.sk) m (hA pp) pk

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
    next ctx pres _ =>
      supp_cases hz with ⟨o, -, hz⟩
      cases o with
      | none =>
        supp_cases hz
        rfl
      | some u =>
        supp_cases hz
        exact Function.update_eq_self ctx st.ledger.okIssued
    next =>
      supp_cases hz
      rfl

end MoleSpec.Credential
