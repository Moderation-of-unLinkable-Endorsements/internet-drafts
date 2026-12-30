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

/-! ### Simultaneous (`∃ m`, `∃ ctx`) security without naming the winning Moderator or context -/

section Simultaneous

private theorem pr_bind_multiGameAny_le {PP Query σ Pub K β : Type} {spec : Query → Type}
    (setup : ProbComp PP) (n : ℕ) (G : PP → OracleGame spec σ Pub Unit) (key : σ → K)
    (A : PP → (Fin n → Pub) → ProbOracleComp (MultiQuery.Reply (n := n) spec K) β) :
    Pr[setup >>= fun pp => (multiGameAny n (G pp) key).run (A pp)] ≤
      ∑ m : Fin n,
        Pr[setup >>= fun pp => (G pp).run (multiReductionAny n (G pp) key m (A pp))] :=
  pr_le_sum_of_eval_le Finset.univ (eval_bind_true_le_sum Finset.univ setup
    fun pp _ => eval_run_multiGameAny_le n (G pp) key (A pp))

/-- An `n`-Moderator revocation adversary returning an arbitrary value `β` (without naming a target
Moderator). -/
abbrev MultiHonestAnyAdversary (w : ℕ) (T : ActTypes) (n : ℕ) (β : Type) : Type :=
  T.PP → (Fin n → T.PK) → ProbOracleComp
    (MultiQuery.Reply (n := n) (HonestQuery.Reply (w := w) (T := T)) T.SK) β

/-- Simultaneous `n`-Moderator revocation experiment: the adversary wins if *any* uncorrupted
Moderator satisfies `honestGame`'s winning condition at the end of the run, without naming it. -/
def multiHonestAnyExperiment {β : Type} (S : ActScheme w T) (n : ℕ) (zero : Bool)
    (A : MultiHonestAnyAdversary w T n β) : Experiment :=
  S.setup >>= fun pp => (multiGameAny n (honestGame S pp zero) (·.sk)).run (A pp)

/-- Single-Moderator reduction for `multiHonestAnyExperiment` planting the challenge at `m`. -/
def multiHonestAnyReduction {β : Type} (S : ActScheme w T) (n : ℕ) (zero : Bool) (m : Fin n)
    (A : MultiHonestAnyAdversary w T n β) : HonestAdversary w T :=
  fun pp => multiReductionAny n (honestGame S pp zero) (·.sk) m (A pp)

/-- `multiHonestAnyReduction` makes at most as many queries as `A`. -/
theorem isQueryBounded_multiHonestAnyReduction {β : Type} (S : ActScheme w T) (n : ℕ) (zero : Bool)
    (m : Fin n) {A : MultiHonestAnyAdversary w T n β} {q : ℕ}
    (hA : ∀ pp pks, (A pp pks).IsQueryBounded q) (pp : T.PP) (pk : T.PK) :
    (multiHonestAnyReduction S n zero m A pp pk).IsQueryBounded q :=
  isQueryBounded_multiReductionAny n (honestGame S pp zero) (·.sk) m (hA pp) pk

/-- **Simultaneous `S6` (`zero = true`).** Without requiring `A` to name the winning Moderator
(even when `A` never calls `reveal`), the probability that *some* uncorrupted Moderator accepts a
`SpendsRevoked` submission is at most the sum over `m : Fin n` of `actHonestZeroForgeAdv`. -/
theorem s6_revocation_sticks_any {β : Type} (S : ActScheme w T) (n : ℕ)
    (A : MultiHonestAnyAdversary w T n β) :
    Pr[multiHonestAnyExperiment S n true A] ≤
      ∑ m : Fin n, actHonestZeroForgeAdv S (multiHonestAnyReduction S n true m A) :=
  pr_bind_multiGameAny_le S.setup n (fun pp => honestGame S pp true) (·.sk) A

/-- **Simultaneous stronger `S6` (`zero = false`).** Without requiring `A` to name the winning
Moderator, the probability that *some* uncorrupted Moderator accepts a submission not covered by
any honest Credential in its final `st.notes` is at most the sum over `m : Fin n` of
`actHonestForgeAdv`. -/
theorem s6_honest_credentials_cover_any {β : Type} (S : ActScheme w T) (n : ℕ)
    (A : MultiHonestAnyAdversary w T n β) :
    Pr[multiHonestAnyExperiment S n false A] ≤
      ∑ m : Fin n, actHonestForgeAdv S (multiHonestAnyReduction S n false m A) :=
  pr_bind_multiGameAny_le S.setup n (fun pp => honestGame S pp false) (·.sk) A

/-- Single-Moderator conservation game with a simultaneous (`∃ ctx`) winning predicate, checked
computably over `st.ledger.seen` (equivalent to `∃ ctx : T.Ctx, ¬st.ledger.Conserved ctx` on every
reachable state; see `consAny_iff_exists_ctx` and `consAnyGame_spent_eq_zero`). -/
def consAnyGame (S : ActScheme w T) (pp : T.PP) :
    OracleGame (ModQuery.Reply (w := w) (T := T)) (ModState T) T.PK Unit where
  init := (consGame S pp).init
  oracle := modOracle S pp
  finish _ st := decide (∃ p ∈ st.ledger.seen, ¬st.ledger.Conserved p.1)

/-- Single-Moderator unissued-context forgery game with a simultaneous (`∃ ctx`) winning predicate,
checked computably over `st.ledger.seen` (equivalent to
`∃ ctx, st.ledger.issuedCount ctx = 0 ∧ st.ledger.HasAccepted ctx`; see
`forgeAny_iff_exists_ctx`). -/
def forgeAnyGame (S : ActScheme w T) (pp : T.PP) :
    OracleGame (ModQuery.Reply (w := w) (T := T)) (ModState T) T.PK Unit where
  init := (consGame S pp).init
  oracle := modOracle S pp
  finish _ st := decide (∃ p ∈ st.ledger.seen, st.ledger.issuedCount p.1 = 0)

/-- Single-Moderator two-valued conservation game with a simultaneous (`∃ ctx`) winning predicate,
checked computably over `st.ledger.seen` (see `binAny_iff_exists_ctx` and
`binAnyGame_presented_pos_iff`). -/
def binAnyGame (S : ActScheme 16 T) (pp : T.PP) :
    OracleGame (BinQuery.Reply (T := T)) (BinState T) T.PK Unit where
  init := (binGame S pp).init
  oracle := binOracle S pp
  finish _ st := decide (∃ p ∈ st.ledger.seen, ¬st.ledger.presented p.1 ≤ st.ledger.okIssued p.1)

/-- Single-Moderator two-valued blocked-only game: wins when *some* context has an accepted
presentation (`p ∈ st.ledger.seen`) despite zero `ok` issuances/replacements
(`okIssued p.1 = 0`), regardless of how many `blocked` Credentials were issued. -/
def binBlockedOnlyGame (S : ActScheme 16 T) (pp : T.PP) :
    OracleGame (BinQuery.Reply (T := T)) (BinState T) T.PK Unit where
  init := (binGame S pp).init
  oracle := binOracle S pp
  finish _ st := decide (∃ p ∈ st.ledger.seen, st.ledger.okIssued p.1 = 0)

/-- `modOracle` leaves `spent ctx = 0` in every context with no accepted presentation. -/
theorem modOracle_spent_eq_zero (S : ActScheme w T) (pp : T.PP) (q : ModQuery w T)
    (st : ModState T) (h : ∀ ctx, ¬st.ledger.HasAccepted ctx → st.ledger.spent ctx = 0) :
    ∀ z ∈ (ProbComp.eval (modOracle S pp q st)).support,
      ∀ ctx, ¬z.2.ledger.HasAccepted ctx → z.2.ledger.spent ctx = 0 := by
  intro z hz ctx hno
  cases q with
  | issue ctx' c req =>
    simp only [modOracle] at hz
    supp_cases hz with ⟨o, -, hz⟩
    cases o <;> supp_cases hz <;> exact h ctx hno
  | spend ctx' chal s pres =>
    simp only [modOracle] at hz
    cases hv : S.verify pp st.sk ctx' chal pres with
    | none => rw [hv] at hz; supp_cases hz; exact h ctx hno
    | some ns =>
      rcases ns with ⟨nf, s'⟩
      rw [hv] at hz
      dsimp only at hz
      split_ifs at hz with hc
      · supp_cases hz
        have hne : ctx ≠ ctx' := fun heq => hno ⟨nf, by simp [Ledger.accept, heq]⟩
        simp only [Ledger.accept, Function.update_of_ne hne]
        exact h ctx fun ⟨nf', hm⟩ => hno ⟨nf', List.mem_cons_of_mem _ hm⟩
      · supp_cases hz; exact h ctx hno
  | refund idx r =>
    simp only [modOracle] at hz
    split at hz
    · supp_cases hz with ⟨o, -, hz⟩
      cases o <;> supp_cases hz <;> exact h ctx hno
    · supp_cases hz; exact h ctx hno

/-- On every reachable state of `consAnyGame`, unseen contexts have `spent = 0`. -/
theorem consAnyGame_spent_eq_zero (S : ActScheme w T) (pp : T.PP)
    (A : T.PK → ProbOracleComp (ModQuery.Reply (w := w) (T := T)) Unit) :
    ∀ z ∈ ((consAnyGame S pp).law A).support,
      ∀ ctx, ¬z.2.ledger.HasAccepted ctx → z.2.ledger.spent ctx = 0 := by
  refine OracleGame.forall_mem_support_law (consAnyGame S pp)
    (fun st => ∀ ctx, ¬st.ledger.HasAccepted ctx → st.ledger.spent ctx = 0) ?_ ?_ A
  · intro ps hps ctx _
    simp only [consAnyGame, consGame] at hps
    supp_cases hps with ⟨_, -, rfl⟩
    rfl
  · intro q st hst z hz
    exact modOracle_spent_eq_zero S pp q st hst z hz

omit [DecidableEq T.Ctx] [DecidableEq T.Nf] in
/-- When unseen contexts have `spent = 0`, checking conservation over `l.seen` is equivalent to
checking every `ctx : T.Ctx`. -/
theorem consAny_iff_exists_ctx {l : Ledger T}
    (h : ∀ ctx, ¬l.HasAccepted ctx → l.spent ctx = 0) :
    (∃ p ∈ l.seen, ¬l.Conserved p.1) ↔ ∃ ctx : T.Ctx, ¬l.Conserved ctx := by
  constructor
  · rintro ⟨p, -, hp⟩; exact ⟨p.1, hp⟩
  · rintro ⟨ctx, hnc⟩
    by_cases ha : l.HasAccepted ctx
    · obtain ⟨nf, hm⟩ := ha; exact ⟨(ctx, nf), hm, hnc⟩
    · exact absurd (show l.spent ctx ≤ l.granted ctx + l.refunded ctx by
        rw [h ctx ha]; exact Nat.zero_le _) hnc

omit [DecidableEq T.Ctx] [DecidableEq T.Nf] in
/-- Checking `issuedCount = 0` over `l.seen` is unconditionally equivalent to finding an unissued
context with `HasAccepted`. -/
theorem forgeAny_iff_exists_ctx (l : Ledger T) :
    (∃ p ∈ l.seen, l.issuedCount p.1 = 0) ↔
      ∃ ctx : T.Ctx, l.issuedCount ctx = 0 ∧ l.HasAccepted ctx := by
  constructor
  · rintro ⟨⟨ctx, nf⟩, hm, hz⟩; exact ⟨ctx, hz, nf, hm⟩
  · rintro ⟨ctx, hz, nf, hm⟩; exact ⟨(ctx, nf), hm, hz⟩

/-- `binOracle` maintains `0 < presented ctx ↔ ∃ nf, (ctx, nf) ∈ seen`. -/
theorem binOracle_presented_pos_iff (S : ActScheme 16 T) (pp : T.PP) (q : BinQuery T)
    (st : BinState T)
    (h : ∀ ctx, 0 < st.ledger.presented ctx ↔ ∃ nf, (ctx, nf) ∈ st.ledger.seen) :
    ∀ z ∈ (ProbComp.eval (binOracle S pp q st)).support,
      ∀ ctx, 0 < z.2.ledger.presented ctx ↔ ∃ nf, (ctx, nf) ∈ z.2.ledger.seen := by
  intro z hz ctx
  cases q with
  | issue ctx' sd req =>
    simp only [binOracle] at hz
    supp_cases hz with ⟨o, -, hz⟩
    cases o <;> supp_cases hz <;> exact h ctx
  | present ctx' chal pres =>
    simp only [binOracle] at hz
    cases hv : S.verify pp st.sk ctx' chal pres with
    | none => rw [hv] at hz; supp_cases hz; exact h ctx
    | some ns =>
      rcases ns with ⟨nf, s'⟩
      rw [hv] at hz
      dsimp only at hz
      split_ifs at hz with hc
      · supp_cases hz
        by_cases heq : ctx = ctx'
        · subst heq
          simp only [Function.update_self, Nat.add_pos_right _ Nat.one_pos, true_iff]
          exact ⟨nf, List.mem_cons_self⟩
        · simp only [Function.update_of_ne heq, List.mem_cons, Prod.mk.injEq, heq, false_and,
            false_or]
          exact h ctx
      · supp_cases hz; exact h ctx
  | replace idx sd =>
    simp only [binOracle] at hz
    split at hz
    · supp_cases hz with ⟨o, -, hz⟩
      cases o <;> supp_cases hz <;> exact h ctx
    · supp_cases hz; exact h ctx

/-- On every reachable state of `binAnyGame`, a context has `0 < presented ctx` iff it appears in
`seen`. -/
theorem binAnyGame_presented_pos_iff (S : ActScheme 16 T) (pp : T.PP)
    (A : T.PK → ProbOracleComp (BinQuery.Reply (T := T)) Unit) :
    ∀ z ∈ ((binAnyGame S pp).law A).support,
      ∀ ctx, 0 < z.2.ledger.presented ctx ↔ ∃ nf, (ctx, nf) ∈ z.2.ledger.seen := by
  refine OracleGame.forall_mem_support_law (binAnyGame S pp)
    (fun st => ∀ ctx, 0 < st.ledger.presented ctx ↔ ∃ nf, (ctx, nf) ∈ st.ledger.seen) ?_ ?_ A
  · intro ps hps ctx
    simp only [binAnyGame, binGame] at hps
    supp_cases hps with ⟨_, -, rfl⟩
    simp
  · intro q st hst z hz
    exact binOracle_presented_pos_iff S pp q st hst z hz

omit [DecidableEq T.Ctx] [DecidableEq T.Nf] in
/-- When `0 < presented ctx ↔ ∃ nf, (ctx, nf) ∈ seen`, checking `binAnyGame`'s condition over
`l.seen` is equivalent to checking every `ctx : T.Ctx`. -/
theorem binAny_iff_exists_ctx {l : BinLedger T}
    (h : ∀ ctx, 0 < l.presented ctx ↔ ∃ nf, (ctx, nf) ∈ l.seen) :
    (∃ p ∈ l.seen, ¬l.presented p.1 ≤ l.okIssued p.1) ↔
      ∃ ctx : T.Ctx, ¬l.presented ctx ≤ l.okIssued ctx := by
  constructor
  · rintro ⟨p, -, hp⟩; exact ⟨p.1, hp⟩
  · rintro ⟨ctx, hnc⟩
    have hpos : 0 < l.presented ctx := by omega
    obtain ⟨nf, hm⟩ := (h ctx).mp hpos
    exact ⟨(ctx, nf), hm, hnc⟩

/-- Stateful reduction that forwards every `ModQuery` unchanged while mirroring the Moderator's
public `Ledger`, then selects a context using `pick`. -/
def trackModRed (pick : Ledger T → T.Ctx) :
    Reduction (ModQuery.Reply (w := w) (T := T)) (ModQuery.Reply (w := w) (T := T))
      (Ledger T) T.PK T.PK Unit T.Ctx where
  init pk := pure (pk, Ledger.empty)
  handler
    | .issue ctx c req => fun l => do
      let r ← ProbOracleComp.query (ModQuery.issue ctx c req)
      pure (r, match r with | none => l | some _ => l.grant ctx c.val)
    | .spend ctx chal s pres => fun l => do
      let r ← ProbOracleComp.query (ModQuery.spend ctx chal s pres)
      pure (r, match r with | none => l | some (nf, _) => l.accept ctx nf s pres)
    | .refund h r => fun l => do
      let u ← ProbOracleComp.query (ModQuery.refund h r)
      pure (u, match l.pending[h]?, u with
        | some (some (ctx, _)), some _ => l.refund h ctx r
        | _, _ => l)
  out _ l := pick l

omit [DecidableEq T.Nf] in
private theorem isQueryBounded_trackModRed (pick : Ledger T → T.Ctx) {q : ℕ}
    {B : T.PK → ProbOracleComp (ModQuery.Reply (w := w) (T := T)) Unit}
    (hB : ∀ pk, (B pk).IsQueryBounded q) (pk : T.PK) :
    ((trackModRed (w := w) pick).adv B pk).IsQueryBounded q := by
  have h := (trackModRed (w := w) pick).isQueryBounded_adv (k := 1) (fun qr l => ?_) hB pk
  · rwa [Nat.one_mul] at h
  · cases qr <;> exact (ProbOracleComp.IsQueryBounded.query _).bind fun _ => .pure _ 0

private theorem eval_map_runState_query_pure {Q : Type} {spec : Q → Type} {σ ρ : Type}
    (O : (q : Q) → StateT σ ProbComp (spec q)) (q : Q) (f : spec q → ρ) (s : σ) :
    ProbComp.eval ((fun x : (spec q × ρ) × σ => (x.1.1, x.1.2, x.2)) <$>
      ((ProbOracleComp.query q >>= fun r => pure (r, f r)).runState O).run s) =
    (ProbComp.eval (O q s)).bind fun x => PMF.pure (x.1, f x.1, x.2) := by
  simp only [ProbOracleComp.runState_bind, ProbOracleComp.runState_query,
    ProbOracleComp.runState_pure, StateT.run_bind, StateT.run_pure, map_bind, map_pure,
    ProbComp.eval_bind, ProbComp.eval_pure]
  rfl

private theorem eval_run_trackMod_le (S : ActScheme w T) (pp : T.PP)
    (bad : Ledger T → T.Ctx → Bool) (pick : Ledger T → T.Ctx)
    (hpick : ∀ l, (∃ p ∈ l.seen, bad l p.1 = true) → bad l (pick l) = true)
    (B : T.PK → ProbOracleComp (ModQuery.Reply (w := w) (T := T)) Unit) :
    ProbComp.eval (((consAnyGame S pp).withFinish fun _ st =>
        decide (∃ p ∈ st.ledger.seen, bad st.ledger p.1 = true)).run B) true ≤
      ProbComp.eval (((consGame S pp).withFinish fun ctx st => bad st.ledger ctx).run
        ((trackModRed pick).adv B)) true := by
  let G₀ := (consAnyGame S pp).withFinish fun _ st =>
    decide (∃ p ∈ st.ledger.seen, bad st.ledger p.1 = true)
  let G₁ := (consGame S pp).withFinish fun ctx st => bad st.ledger ctx
  have hlaw : (G₀.law B).map (Prod.map id fun st : ModState T => (st.ledger, st)) =
      ((trackModRed pick).game G₁).law B := by
    refine OracleGame.law_map_of_represent G₀ ((trackModRed pick).game G₁)
      (fun st => (st.ledger, st)) ?_ ?_ B
    · simp only [G₀, G₁, OracleGame.withFinish, consAnyGame, consGame, Reduction.game,
        trackModRed, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind, PMF.pure_map,
        PMF.bind_bind, PMF.pure_bind]
      rfl
    · intro q st
      cases q with
      | issue ctx c req =>
        refine Eq.trans ?_ (eval_map_runState_query_pure (modOracle S pp) (.issue ctx c req)
          (fun r => match r with | none => st.ledger | some _ => st.ledger.grant ctx c.val) st).symm
        simp only [OracleGame.oracleLaw, G₀, OracleGame.withFinish, consAnyGame, consGame,
          modOracle, ProbComp.eval_bind, PMF.map_bind, PMF.bind_bind]
        refine congrArg _ (funext fun o => ?_)
        cases o <;> simp [PMF.pure_bind, PMF.pure_map]
      | spend ctx chal s pres =>
        refine Eq.trans ?_ (eval_map_runState_query_pure (modOracle S pp) (.spend ctx chal s pres)
          (fun r => match r with
            | none => st.ledger | some (nf, _) => st.ledger.accept ctx nf s pres) st).symm
        simp only [OracleGame.oracleLaw, G₀, OracleGame.withFinish, consAnyGame, consGame,
          modOracle]
        cases S.verify pp st.sk ctx chal pres with
        | none => simp [PMF.pure_bind, PMF.pure_map]
        | some ns =>
          rcases ns with ⟨nf, s'⟩
          dsimp only
          split_ifs <;> simp [PMF.pure_bind, PMF.pure_map]
      | refund h r =>
        refine Eq.trans ?_ (eval_map_runState_query_pure (modOracle S pp) (.refund h r)
          (fun u => match st.ledger.pending[h]?, u with
            | some (some (ctx, _)), some _ => st.ledger.refund h ctx r
            | _, _ => st.ledger) st).symm
        simp only [OracleGame.oracleLaw, G₀, OracleGame.withFinish, consAnyGame, consGame,
          modOracle]
        rcases st.ledger.pending[h]? with _ | _ | ⟨ctx, pres⟩
        · simp [PMF.pure_bind, PMF.pure_map]
        · simp [PMF.pure_bind, PMF.pure_map]
        · simp only [ProbComp.eval_bind, PMF.map_bind, PMF.bind_bind]
          refine congrArg _ (funext fun o => ?_)
          cases o <;> simp [PMF.pure_bind, PMF.pure_map]
  change ProbComp.eval (G₀.run B) true ≤ ProbComp.eval (G₁.run ((trackModRed pick).adv B)) true
  rw [← Reduction.run_game, OracleGame.eval_run_true, OracleGame.eval_run_true, ← hlaw,
    PMF.toOuterMeasure_map_apply]
  refine PMF.toOuterMeasure_mono _ fun z hz => ?_
  exact hpick z.2.ledger (of_decide_eq_true hz.1)

/-- Stateful reduction that forwards every `BinQuery` unchanged while mirroring the Moderator's
public `BinLedger`, then selects a context using `pick`. -/
def trackBinRed (pick : BinLedger T → T.Ctx) :
    Reduction (BinQuery.Reply (T := T)) (BinQuery.Reply (T := T))
      (BinLedger T) T.PK T.PK Unit T.Ctx where
  init pk := pure (pk, ⟨fun _ => 0, fun _ => 0, [], []⟩)
  handler
    | .issue ctx sd req => fun l => do
      let r ← ProbOracleComp.query (BinQuery.issue ctx sd req)
      pure (r, match r with
        | none => l
        | some _ => { l with okIssued := Function.update l.okIssued ctx (l.okIssued ctx +
            okCount sd) })
    | .present ctx chal pres => fun l => do
      let r ← ProbOracleComp.query (BinQuery.present ctx chal pres)
      pure (r, match r with
        | none => l
        | some (nf, _) =>
          { l with
            presented := Function.update l.presented ctx (l.presented ctx + 1)
            seen := (ctx, nf) :: l.seen
            pending := l.pending ++ [some (ctx, pres)] })
    | .replace h sd => fun l => do
      let u ← ProbOracleComp.query (BinQuery.replace h sd)
      pure (u, match l.pending[h]?, u with
        | some (some (ctx, _)), some _ =>
          { l with
            okIssued := Function.update l.okIssued ctx (l.okIssued ctx + okCount sd)
            pending := l.pending.set h none }
        | _, _ => l)
  out _ l := pick l

omit [DecidableEq T.Nf] in
private theorem isQueryBounded_trackBinRed (pick : BinLedger T → T.Ctx) {q : ℕ}
    {B : T.PK → ProbOracleComp (BinQuery.Reply (T := T)) Unit}
    (hB : ∀ pk, (B pk).IsQueryBounded q) (pk : T.PK) :
    ((trackBinRed pick).adv B pk).IsQueryBounded q := by
  have h := (trackBinRed pick).isQueryBounded_adv (k := 1) (fun qr l => ?_) hB pk
  · rwa [Nat.one_mul] at h
  · cases qr <;> exact (ProbOracleComp.IsQueryBounded.query _).bind fun _ => .pure _ 0

/-- Return the first component of the first pair in `seen` satisfying `p`, or `default` if none
exists. -/
def pickSeen {α β : Type} [Inhabited α] (seen : List (α × β)) (p : α → Bool) : α :=
  match seen.find? (fun x => p x.1) with
  | some x => x.1
  | none => default

private theorem pickSeen_spec {α β : Type} [Inhabited α] {seen : List (α × β)} {p : α → Bool}
    (h : ∃ x ∈ seen, p x.1 = true) : p (pickSeen seen p) = true := by
  unfold pickSeen
  have hs : (seen.find? fun x => p x.1).isSome := List.find?_isSome.mpr h
  cases hf : seen.find? fun x => p x.1 with
  | none => simp [hf] at hs
  | some x =>
    have hx := List.find?_some hf
    exact hx

section InhabitedCtx

variable [Inhabited T.Ctx]

/-- Turn a `Unit`-returning `consAnyGame` adversary into a `ConsAdversary` by tracking the public
ledger and returning the first violating seen context (or `default` if none). -/
def trackConsAdv (B : T.PP → T.PK → ProbOracleComp (ModQuery.Reply (w := w) (T := T)) Unit) :
    ConsAdversary w T :=
  fun pp => (trackModRed fun l => pickSeen l.seen fun ctx => !decide (l.Conserved ctx)).adv (B pp)

/-- Turn a `Unit`-returning `forgeAnyGame` adversary into a `ConsAdversary` by tracking the public
ledger and returning the first seen context with `issuedCount = 0` (or `default` if none). -/
def trackForgeAdv (B : T.PP → T.PK → ProbOracleComp (ModQuery.Reply (w := w) (T := T)) Unit) :
    ConsAdversary w T :=
  fun pp => (trackModRed fun l => pickSeen l.seen fun ctx =>
    decide (l.issuedCount ctx = 0 ∧ l.HasAccepted ctx)).adv (B pp)

/-- Turn a `Unit`-returning `binAnyGame` adversary into a `BinAdversary` by tracking the public
`BinLedger` and returning the first violating seen context (or `default` if none). -/
def trackBinAdv (B : T.PP → T.PK → ProbOracleComp (BinQuery.Reply (T := T)) Unit) :
    BinAdversary T :=
  fun pp => (trackBinRed fun l => pickSeen l.seen fun ctx =>
    !decide (l.presented ctx ≤ l.okIssued ctx)).adv (B pp)

omit [DecidableEq T.Nf] in
/-- `trackConsAdv` makes at most as many queries as `B`. -/
theorem isQueryBounded_trackConsAdv
    {B : T.PP → T.PK → ProbOracleComp (ModQuery.Reply (w := w) (T := T)) Unit} {q : ℕ}
    (hB : ∀ pp pk, (B pp pk).IsQueryBounded q) (pp : T.PP) (pk : T.PK) :
    (trackConsAdv B pp pk).IsQueryBounded q :=
  isQueryBounded_trackModRed _ (hB pp) pk

omit [DecidableEq T.Nf] in
/-- `trackForgeAdv` makes at most as many queries as `B`. -/
theorem isQueryBounded_trackForgeAdv
    {B : T.PP → T.PK → ProbOracleComp (ModQuery.Reply (w := w) (T := T)) Unit} {q : ℕ}
    (hB : ∀ pp pk, (B pp pk).IsQueryBounded q) (pp : T.PP) (pk : T.PK) :
    (trackForgeAdv B pp pk).IsQueryBounded q :=
  isQueryBounded_trackModRed _ (hB pp) pk

omit [DecidableEq T.Nf] in
/-- `trackBinAdv` makes at most as many queries as `B`. -/
theorem isQueryBounded_trackBinAdv
    {B : T.PP → T.PK → ProbOracleComp (BinQuery.Reply (T := T)) Unit} {q : ℕ}
    (hB : ∀ pp pk, (B pp pk).IsQueryBounded q) (pp : T.PP) (pk : T.PK) :
    (trackBinAdv B pp pk).IsQueryBounded q :=
  isQueryBounded_trackBinRed _ (hB pp) pk

/-- Single-Moderator `consAnyGame` reduces with factor 1 to `consGame` via `trackConsAdv`. -/
theorem eval_run_consAnyGame_le (S : ActScheme w T) (pp : T.PP)
    (B : T.PP → T.PK → ProbOracleComp (ModQuery.Reply (w := w) (T := T)) Unit) :
    ProbComp.eval ((consAnyGame S pp).run (B pp)) true ≤
      ProbComp.eval ((consGame S pp).run (trackConsAdv B pp)) true := by
  have h := eval_run_trackMod_le S pp (fun l ctx => !decide (l.Conserved ctx))
    (fun l => pickSeen l.seen fun ctx => !decide (l.Conserved ctx))
    (fun l => pickSeen_spec (seen := l.seen) (p := fun ctx => !decide (l.Conserved ctx))) (B pp)
  refine le_trans ?_ h
  exact OracleGame.eval_run_true_le_of_imp (consAnyGame S pp) (consAnyGame S pp).finish _ (B pp)
    fun z _ hz => by simpa [consAnyGame] using hz

/-- Single-Moderator `forgeAnyGame` reduces with factor 1 to `forgeGame` via `trackForgeAdv`. -/
theorem eval_run_forgeAnyGame_le (S : ActScheme w T) (pp : T.PP)
    (B : T.PP → T.PK → ProbOracleComp (ModQuery.Reply (w := w) (T := T)) Unit) :
    ProbComp.eval ((forgeAnyGame S pp).run (B pp)) true ≤
      ProbComp.eval ((forgeGame S pp).run (trackForgeAdv B pp)) true := by
  have h := eval_run_trackMod_le S pp
    (fun l ctx => decide (l.issuedCount ctx = 0 ∧ l.HasAccepted ctx))
    (fun l => pickSeen l.seen fun ctx => decide (l.issuedCount ctx = 0 ∧ l.HasAccepted ctx))
    (fun l => pickSeen_spec (seen := l.seen)
      (p := fun ctx => decide (l.issuedCount ctx = 0 ∧ l.HasAccepted ctx))) (B pp)
  refine le_trans ?_ h
  exact OracleGame.eval_run_true_le_of_imp (consAnyGame S pp) (forgeAnyGame S pp).finish _ (B pp)
    fun z _ hz => by
      obtain ⟨⟨ctx, nf⟩, hm, h0⟩ := of_decide_eq_true hz
      exact decide_eq_true ⟨(ctx, nf), hm, decide_eq_true ⟨h0, nf, hm⟩⟩

/-- Single-Moderator `binAnyGame` reduces with factor 1 to `binGame` via `trackBinAdv`. -/
theorem eval_run_binAnyGame_le (S : ActScheme 16 T) (pp : T.PP)
    (B : T.PP → T.PK → ProbOracleComp (BinQuery.Reply (T := T)) Unit) :
    ProbComp.eval ((binAnyGame S pp).run (B pp)) true ≤
      ProbComp.eval ((binGame S pp).run (trackBinAdv B pp)) true := by
  let pick : BinLedger T → T.Ctx :=
    fun l => pickSeen l.seen fun ctx => !decide (l.presented ctx ≤ l.okIssued ctx)
  have hlaw : ((binAnyGame S pp).law (B pp)).map
        (Prod.map id fun st : BinState T => (st.ledger, st)) =
      ((trackBinRed pick).game (binGame S pp)).law (B pp) := by
    refine OracleGame.law_map_of_represent (binAnyGame S pp)
      ((trackBinRed pick).game (binGame S pp)) (fun st => (st.ledger, st)) ?_ ?_ (B pp)
    · simp only [binAnyGame, binGame, Reduction.game, trackBinRed, ProbComp.eval_bind,
        ProbComp.eval_pure, PMF.map_bind, PMF.pure_map, PMF.bind_bind, PMF.pure_bind]
      rfl
    · intro q st
      cases q with
      | issue ctx sd req =>
        refine Eq.trans ?_ (eval_map_runState_query_pure (binOracle S pp) (.issue ctx sd req)
          (fun r => match r with
            | none => st.ledger
            | some _ => { st.ledger with
                okIssued := Function.update st.ledger.okIssued ctx
                  (st.ledger.okIssued ctx + okCount sd) }) st).symm
        simp only [OracleGame.oracleLaw, binAnyGame, binGame, binOracle, ProbComp.eval_bind,
          PMF.map_bind, PMF.bind_bind]
        refine congrArg _ (funext fun o => ?_)
        cases o <;> simp only [ProbComp.eval_pure, PMF.pure_bind, PMF.pure_map] <;> rfl
      | present ctx chal pres =>
        refine Eq.trans ?_ (eval_map_runState_query_pure (binOracle S pp) (.present ctx chal pres)
          (fun r => match r with
            | none => st.ledger
            | some (nf, _) =>
              { st.ledger with
                presented := Function.update st.ledger.presented ctx (st.ledger.presented ctx + 1)
                seen := (ctx, nf) :: st.ledger.seen
                pending := st.ledger.pending ++ [some (ctx, pres)] }) st).symm
        simp only [OracleGame.oracleLaw, binAnyGame, binGame, binOracle]
        cases S.verify pp st.sk ctx chal pres with
        | none => simp only [ProbComp.eval_pure, PMF.pure_bind, PMF.pure_map]; rfl
        | some ns =>
          rcases ns with ⟨nf, s'⟩
          dsimp only
          split_ifs <;> simp only [ProbComp.eval_pure, PMF.pure_bind, PMF.pure_map] <;> rfl
      | replace h sd =>
        refine Eq.trans ?_ (eval_map_runState_query_pure (binOracle S pp) (.replace h sd)
          (fun u => match st.ledger.pending[h]?, u with
            | some (some (ctx, _)), some _ =>
              { st.ledger with
                okIssued := Function.update st.ledger.okIssued ctx
                  (st.ledger.okIssued ctx + okCount sd)
                pending := st.ledger.pending.set h none }
            | _, _ => st.ledger) st).symm
        simp only [OracleGame.oracleLaw, binAnyGame, binGame, binOracle]
        rcases st.ledger.pending[h]? with _ | _ | ⟨ctx, pres⟩
        · simp only [ProbComp.eval_pure, PMF.pure_bind, PMF.pure_map]; rfl
        · simp only [ProbComp.eval_pure, PMF.pure_bind, PMF.pure_map]; rfl
        · simp only [ProbComp.eval_bind, PMF.map_bind, PMF.bind_bind]
          refine congrArg _ (funext fun o => ?_)
          cases o <;> simp only [ProbComp.eval_pure, PMF.pure_bind, PMF.pure_map] <;> rfl
  change _ ≤ ProbComp.eval ((binGame S pp).run ((trackBinRed pick).adv (B pp))) true
  rw [← Reduction.run_game, OracleGame.eval_run_true, OracleGame.eval_run_true, ← hlaw,
    PMF.toOuterMeasure_map_apply]
  refine PMF.toOuterMeasure_mono _ fun z hz => ?_
  refine pickSeen_spec (seen := z.2.ledger.seen)
    (p := fun ctx => !decide (z.2.ledger.presented ctx ≤ z.2.ledger.okIssued ctx)) ?_
  obtain ⟨p, hp, hlt⟩ := of_decide_eq_true hz.1
  exact ⟨p, hp, by simpa using hlt⟩

/-- An `n`-Moderator conservation adversary returning an arbitrary `β` (without naming
`(m, ctx)`). -/
abbrev MultiConsAnyAdversary (w : ℕ) (T : ActTypes) (n : ℕ) (β : Type) : Type :=
  T.PP → (Fin n → T.PK) → ProbOracleComp
    (MultiQuery.Reply (n := n) (ModQuery.Reply (w := w) (T := T)) T.SK) β

/-- An `n`-Moderator two-valued adversary returning an arbitrary `β` (without naming
`(m, ctx)`). -/
abbrev MultiBinAnyAdversary (T : ActTypes) (n : ℕ) (β : Type) : Type :=
  T.PP → (Fin n → T.PK) → ProbOracleComp
    (MultiQuery.Reply (n := n) (BinQuery.Reply (T := T)) T.SK) β

/-- Simultaneous `n`-Moderator, all-context `S4` experiment. -/
def multiConsAnyExperiment {β : Type} (S : ActScheme w T) (n : ℕ)
    (A : MultiConsAnyAdversary w T n β) : Experiment :=
  S.setup >>= fun pp => (multiGameAny n (consAnyGame S pp) (·.sk)).run (A pp)

/-- Simultaneous `n`-Moderator, all-context `H2` experiment. -/
def multiForgeAnyExperiment {β : Type} (S : ActScheme w T) (n : ℕ)
    (A : MultiConsAnyAdversary w T n β) : Experiment :=
  S.setup >>= fun pp => (multiGameAny n (forgeAnyGame S pp) (·.sk)).run (A pp)

/-- Simultaneous `n`-Moderator, all-context two-valued `S4` experiment. -/
def multiBinAnyExperiment {β : Type} (S : ActScheme 16 T) (n : ℕ)
    (A : MultiBinAnyAdversary T n β) : Experiment :=
  S.setup >>= fun pp => (multiGameAny n (binAnyGame S pp) (·.sk)).run (A pp)

/-- Simultaneous `n`-Moderator, all-context blocked-only `S4` experiment: wins when some
uncorrupted Moderator accepts a presentation in a context with `okIssued = 0`. -/
def multiBinBlockedOnlyExperiment {β : Type} (S : ActScheme 16 T) (n : ℕ)
    (A : MultiBinAnyAdversary T n β) : Experiment :=
  S.setup >>= fun pp => (multiGameAny n (binBlockedOnlyGame S pp) (·.sk)).run (A pp)

/-- The single-Moderator `consGame` reduction in `s4_credit_conservation_any` makes at most `q`
queries whenever `A` makes at most `q` queries. -/
theorem isQueryBounded_s4AnyReduction {β : Type} (S : ActScheme w T) (n : ℕ) (m : Fin n)
    {A : MultiConsAnyAdversary w T n β} {q : ℕ}
    (hA : ∀ pp pks, (A pp pks).IsQueryBounded q) (pp : T.PP) (pk : T.PK) :
    (trackConsAdv (fun pp => multiReductionAny n (consAnyGame S pp) (·.sk) m (A pp))
      pp pk).IsQueryBounded q :=
  isQueryBounded_trackConsAdv
    (fun pp' => isQueryBounded_multiReductionAny n (consAnyGame S pp') (·.sk) m (hA pp')) pp pk

/-- The single-Moderator `forgeGame` reduction in `h2_unforgeability_any` makes at most `q` queries
whenever `A` makes at most `q` queries. -/
theorem isQueryBounded_h2AnyReduction {β : Type} (S : ActScheme w T) (n : ℕ) (m : Fin n)
    {A : MultiConsAnyAdversary w T n β} {q : ℕ}
    (hA : ∀ pp pks, (A pp pks).IsQueryBounded q) (pp : T.PP) (pk : T.PK) :
    (trackForgeAdv (fun pp => multiReductionAny n (forgeAnyGame S pp) (·.sk) m (A pp))
      pp pk).IsQueryBounded q :=
  isQueryBounded_trackForgeAdv
    (fun pp' => isQueryBounded_multiReductionAny n (forgeAnyGame S pp') (·.sk) m (hA pp')) pp pk

/-- The single-Moderator `consGame` reduction in `s4_binary_any` and `s4_binary_blocked_only` makes
at most `q` queries whenever `A` makes at most `q` queries. -/
theorem isQueryBounded_s4BinAnyReduction {β : Type} (S : ActScheme 16 T) (n : ℕ) (m : Fin n)
    {A : MultiBinAnyAdversary T n β} {q : ℕ}
    (hA : ∀ pp pks, (A pp pks).IsQueryBounded q) (pp : T.PP) (pk : T.PK) :
    ((trackBinAdv (fun pp => multiReductionAny n (binAnyGame S pp) (·.sk) m (A pp))).toCons
      pp pk).IsQueryBounded q :=
  isQueryBounded_toCons
    (isQueryBounded_trackBinAdv
      (fun pp' => isQueryBounded_multiReductionAny n (binAnyGame S pp') (·.sk) m (hA pp'))) pp pk

/-- **Simultaneous `S4` (all uncorrupted Moderators, all contexts).** -/
theorem s4_credit_conservation_any {β : Type} (S : ActScheme w T) (n : ℕ)
    (A : MultiConsAnyAdversary w T n β) :
    Pr[multiConsAnyExperiment S n A] ≤
      ∑ m : Fin n, actConservationAdv S
        (trackConsAdv fun pp => multiReductionAny n (consAnyGame S pp) (·.sk) m (A pp)) :=
  (pr_bind_multiGameAny_le S.setup n (fun pp => consAnyGame S pp) (·.sk) A).trans
    (Finset.sum_le_sum fun m _ => pr_bind_le S.setup fun pp _ =>
      eval_run_consAnyGame_le S pp
        (fun pp => multiReductionAny n (consAnyGame S pp) (·.sk) m (A pp)))

/-- **Simultaneous `H2` (all uncorrupted Moderators, all unissued contexts).** -/
theorem h2_unforgeability_any {β : Type} (S : ActScheme w T) (n : ℕ)
    (A : MultiConsAnyAdversary w T n β) :
    Pr[multiForgeAnyExperiment S n A] ≤
      ∑ m : Fin n, actForgeAdv S
        (trackForgeAdv fun pp => multiReductionAny n (forgeAnyGame S pp) (·.sk) m (A pp)) :=
  (pr_bind_multiGameAny_le S.setup n (fun pp => forgeAnyGame S pp) (·.sk) A).trans
    (Finset.sum_le_sum fun m _ => pr_bind_le S.setup fun pp _ =>
      eval_run_forgeAnyGame_le S pp
        (fun pp => multiReductionAny n (forgeAnyGame S pp) (·.sk) m (A pp)))

/-- **Simultaneous two-valued `S4` (all uncorrupted Moderators, all contexts).** -/
theorem s4_binary_any {β : Type} (S : ActScheme 16 T) (n : ℕ)
    (A : MultiBinAnyAdversary T n β) :
    Pr[multiBinAnyExperiment S n A] ≤
      ∑ m : Fin n, actConservationAdv S
        (trackBinAdv fun pp => multiReductionAny n (binAnyGame S pp) (·.sk) m (A pp)).toCons :=
  (pr_bind_multiGameAny_le S.setup n (fun pp => binAnyGame S pp) (·.sk) A).trans
    (Finset.sum_le_sum fun m _ =>
      (pr_bind_le S.setup fun pp _ =>
        eval_run_binAnyGame_le S pp
          (fun pp => multiReductionAny n (binAnyGame S pp) (·.sk) m (A pp))).trans_eq
        (pr_binExperiment S _))

/-- **Blocked-only `S4`: zero `ok` issuances grant zero presentation budget.** Across all
uncorrupted Moderators and all contexts, even after arbitrarily many `blocked` issuances, the
probability of any accepted presentation in a context with `okIssued = 0` is bounded by the sum of
the `n` single-Moderator 16-bit conservation advantages. -/
theorem s4_binary_blocked_only {β : Type} (S : ActScheme 16 T) (n : ℕ)
    (A : MultiBinAnyAdversary T n β) :
    Pr[multiBinBlockedOnlyExperiment S n A] ≤
      ∑ m : Fin n, actConservationAdv S
        (trackBinAdv fun pp => multiReductionAny n (binAnyGame S pp) (·.sk) m (A pp)).toCons := by
  refine (pr_bind_multiGameAny_le S.setup n (fun pp => binBlockedOnlyGame S pp) (·.sk) A).trans
    (Finset.sum_le_sum fun m _ => ?_)
  let B : T.PP → T.PK → ProbOracleComp (BinQuery.Reply (T := T)) Unit :=
    fun pp => multiReductionAny n (binAnyGame S pp) (·.sk) m (A pp)
  refine (pr_bind_le S.setup fun pp _ => ?_).trans_eq (pr_binExperiment S (trackBinAdv B))
  refine le_trans ?_ (eval_run_binAnyGame_le S pp B)
  exact OracleGame.eval_run_true_le_of_imp (binAnyGame S pp) (binBlockedOnlyGame S pp).finish
    (binAnyGame S pp).finish (B pp) fun z hz hw => by
      obtain ⟨⟨ctx, nf⟩, hm, h0⟩ := of_decide_eq_true hw
      have hpos : 0 < z.2.ledger.presented ctx :=
        (binAnyGame_presented_pos_iff S pp (B pp) z hz ctx).mpr ⟨nf, hm⟩
      exact decide_eq_true ⟨(ctx, nf), hm, by dsimp only at h0 ⊢; omega⟩

end InhabitedCtx

end Simultaneous

end MoleSpec.Credential
