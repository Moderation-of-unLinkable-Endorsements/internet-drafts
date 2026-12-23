module

public import MoleSpec.Endorsement.Hybrid

/-!
# Unified unlinkability

Anchor Protocol `#vole-ihat-presentation` and `#privacy-considerations`. The bit chooses a whole
schedule, not a single issuer. Both schedules have the same public metadata. First replace the
left view by the ideal one, then replace the ideal view by the right one. This uses two
simulation gaps for the same randomized observer, not a loss per pair of presentations.
-/

@[expose] public section

namespace MoleSpec.Endorsement

open Cslib Cslib.Crypto AnonymousToken.MintPresent
open scoped NNReal

variable {C : IhatCarriers} [DecidableEq C.PK] [Fintype C.NfKey] [Nonempty C.NfKey]
  {M R σ : Type} {u v : ℕ} {H : Binding C M R} (S : IhatPrivScheme C)
  (P : Schedule S.toIhatScheme H u v) (A : Issuers P σ) (D : View C v σ → Experiment)

/-- The observer sees the Anchor state and the Moderator's anonymous presentations, not the
challenger's keys or the full vector of proof-oracle inputs. -/
noncomputable def unlinkGame (b : Bool) : Experiment :=
  realView S P A b >>= fun z => D z.2

/-- Distinguishing the two real schedules. -/
noncomputable def unlinkAdv : ℝ≥0 :=
  Experiment.advantage (unlinkGame S P A D false) (unlinkGame S P A D true)

variable [Fintype C.Nullifier] [Nonempty C.Nullifier]

/-- Larger of the two simulation gaps for this observer. -/
noncomputable def ihatSimAdv : ℝ≥0 :=
  max (simGap S P A false (P.direct false) (fun _ => D))
    (simGap S P A true (P.direct true) (fun _ => D))

/-- Game 3 does not depend on the challenge bit. Only public statements remain. -/
theorem ideal_independent : game3 S P A false (P.direct false) (fun _ => D) =
    game3 S P A true (P.direct true) (fun _ => D) := rfl

/-- The two hops through the common ideal distribution. -/
theorem unlinkability : unlinkAdv S P A D ≤ 2 * ihatSimAdv S P A D := by
  let ideal := game3 S P A false (P.direct false) (fun _ => D)
  rw [two_mul]
  refine (advantage_triangle _ ideal _).trans (add_le_add ?_ ?_)
  · exact le_max_left _ _
  · rw [Game.advantage_comm]
    exact le_max_right _ _

/-- **P_GRANT.** One challenge redemption from either of two eligible grants; the issuing
Anchor may differ, and the observer retains *all* issuance transcripts. -/
theorem P_GRANT (Q : Schedule S.toIhatScheme H u 1) (B : Issuers Q σ)
    (E : View C 1 σ → Experiment) : unlinkAdv S Q B E ≤ 2 * ihatSimAdv S Q B E :=
  unlinkability S Q B E

/-- For a two-Moderator challenge, compare reuse of the same grant with independent grants. -/
structure CrossChallenge (S : IhatPrivScheme C) (H : Binding C M R) (u : ℕ) where
  plan : Schedule S.toIhatScheme H u 2
  distinct : (plan.intent 0).1 ≠ (plan.intent 1).1
  same : plan.slot false 0 = plan.slot false 1
  different : plan.slot true 0 ≠ plan.slot true 1

/-- **P_CROSS.** Two distinct Moderator origins, with a joint observer. -/
theorem P_CROSS (Q : CrossChallenge S H u) (B : Issuers Q.plan σ)
    (E : View C 2 σ → Experiment) : unlinkAdv S Q.plan B E ≤ 2 * ihatSimAdv S Q.plan B E :=
  unlinkability S Q.plan B E

/-- For a multishow challenge, compare one grant with a distinct grant at every position. -/
structure MultiChallenge (S : IhatPrivScheme C) (H : Binding C M R) (u v : ℕ) where
  plan : Schedule S.toIhatScheme H u v
  multiple : 2 ≤ v
  sameModerator : ∀ i j, (plan.intent i).1 = (plan.intent j).1
  sameGrant : ∀ i j, plan.slot false i = plan.slot false j
  different : Function.Injective (plan.slot true)

/-- **P_MULTI.** Even at one Moderator the hidden indices may vary across worlds. -/
theorem P_MULTI (Q : MultiChallenge S H u v) (B : Issuers Q.plan σ)
    (E : View C v σ → Experiment) : unlinkAdv S Q.plan B E ≤ 2 * ihatSimAdv S Q.plan B E :=
  unlinkability S Q.plan B E

/-- Both simulation gaps are bounded by the sum of concrete primitive costs on their side. -/
theorem ihatSimAdv_le [DecidableEq C.Com] [Nontrivial (IhatComMsg C.NfKey C.Context)]
    [Fintype C.Context] [DecidableEq C.Context] :
    ihatSimAdv S P A D ≤ max (primitiveCost S P A false (P.direct false) (fun _ => D))
      (primitiveCost S P A true (P.direct true) (fun _ => D)) :=
  max_le_max (simGap_le _ _ _ _ _ _) (simGap_le _ _ _ _ _ _)

end MoleSpec.Endorsement
