module

public import MoleSpec.Endorsement.Defs

/-!
# The Moderator's atomic replay check

Anchor Protocol `{#presentation-verification}`, `{#security-considerations}`. At a fixed Moderator
and policy, discard invalid proofs and replays. Keep the original requests as evidence, not just
the count. The most recent attempt is at the head, so the tail is processed first.
-/

@[expose] public section

namespace MoleSpec.Endorsement

open Cslib Cslib.Crypto AnonymousToken IHAT

variable {T : Types} [DecidableEq T.Nullifier]

/-- Public verification at a fixed policy. -/
abbrev Verify (T : Types) := OmufRedemption T → Option T.Nullifier

/-- Records returned to the one-more game and the corresponding spent set. -/
structure Ledger (T : Types) where
  /-- Accepted redemption requests, most recent first. -/
  accepted : List (OmufRedemption T)
  /-- Nullifiers of the accepted requests, in matching order and without duplicates. -/
  spent : List T.Nullifier

/-- Verify before inserting. A failed verification cannot consume a nullifier. -/
def record (check : Verify T) (r : OmufRedemption T) (s : Ledger T) : Ledger T :=
  match check r with
  | none => s
  | some nf => if nf ∈ s.spent then s else ⟨r :: s.accepted, nf :: s.spent⟩

/-- Run the replay store starting from the empty ledger. -/
def replay (check : Verify T) (rs : List (OmufRedemption T)) : Ledger T :=
  rs.foldr (record check) ⟨[], []⟩

/-- Every recorded presentation verifies and each recorded nullifier occurs exactly once. -/
theorem replay_invariant (check : Verify T) (rs : List (OmufRedemption T)) :
    (replay check rs).accepted.mapM check = some (replay check rs).spent ∧
      (replay check rs).spent.Nodup := by
  induction rs with
  | nil => exact ⟨rfl, List.nodup_nil⟩
  | cons r rs ih =>
    change (record check r (replay check rs)).accepted.mapM check =
      some (record check r (replay check rs)).spent ∧ (record check r (replay check rs)).spent.Nodup
    cases h : check r with
    | none => simpa only [record, h] using ih
    | some nf =>
      by_cases hn : nf ∈ (replay check rs).spent
      · simpa only [record, h, hn, ↓reduceIte] using ih
      · simp [record, h, hn, ih.1, ih.2]

/-- Replay checking never accepts more redemptions than were attempted. -/
theorem replay_length_le (check : Verify T) (rs : List (OmufRedemption T)) :
    (replay check rs).accepted.length ≤ rs.length := by
  induction rs with
  | nil => exact le_rfl
  | cons r rs ih =>
    change (record check r (replay check rs)).accepted.length ≤ rs.length + 1
    cases h : check r with
    | none => simpa only [record, h] using Nat.le_succ_of_le ih
    | some nf =>
      by_cases hn : nf ∈ (replay check rs).spent
      · simpa only [record, h, hn, ↓reduceIte] using Nat.le_succ_of_le ih
      · simpa only [record, h, hn, ↓reduceIte, List.length_cons] using Nat.succ_le_succ ih

/-- Presentations reaching this Moderator, with challenges recomputed from request bytes. -/
def candidates {C : MintPresent.IhatCarriers} {M R : Type} (H : Binding C M R) (m : M)
    (rs : Attempts C R) : List (OmufRedemption (MintPresent.ihatTypes C)) :=
  rs.map fun r => ⟨r.2, (H.bind (m, r.1)).2⟩

/-- The one-more output retains precisely the accepted requests and public policy. -/
def evidence (S : Scheme T) (p : EndorsementPolicy T.PK T.Context) (red : T.Context)
    (rs : List (OmufRedemption T)) : OmufOutput T :=
  let check : Verify T := fun r =>
    S.verifyRedeem ⟨p.anchorSet, p.issuanceContext, red, r.chal, p.presentationLimit⟩ r.req
  ⟨p.anchorSet, p.issuanceContext, red, p.presentationLimit, (replay check rs).accepted⟩

/-- The one-more evidence contains at most as many redemptions as the input attempt list. -/
theorem evidence_length_le (S : Scheme T) (p : EndorsementPolicy T.PK T.Context)
    (red : T.Context) (rs : List (OmufRedemption T)) :
    (evidence S p red rs).redemptions.length ≤ rs.length :=
  replay_length_le _ rs

/-- For honest Anchor Sets, exceeding the policy budget supplies an IHAT one-more transcript. -/
theorem oneMore_of_overflow [DecidableEq T.PK] [DecidableEq T.Context] {N : ℕ}
    (S : Scheme T) (p : EndorsementPolicy T.PK T.Context) (red : T.Context)
    (rs : List (OmufRedemption T)) (pks : Fin N → T.PK) (st : OmufState T N)
    (hp : p.WellFormed) (hh : allHonestAnchors pks p.anchorSet = true)
    (hover : p.presentationLimit * st.budgetOn pks p.anchorSet p.issuanceContext <
      (evidence S p red rs).redemptions.length) :
    omufAccept S pks st (evidence S p red rs) = true := by
  let check : Verify T := fun r =>
    S.verifyRedeem ⟨p.anchorSet, p.issuanceContext, red, r.chal, p.presentationLimit⟩ r.req
  obtain ⟨hv, hd⟩ := replay_invariant check rs
  change p.presentationLimit * st.budgetOn pks p.anchorSet p.issuanceContext <
    (replay check rs).accepted.length at hover
  simp only [omufAccept, evidence, OmufOutput.redeemParams, hp.validAnchorSet, hh,
    hp.one_le_presentationLimit, decide_true, Bool.and_self, Bool.not_true, Bool.false_eq_true,
    ↓reduceIte]
  dsimp only [check] at hv hd hover
  rw [hv]
  exact decide_eq_true ⟨hd, hover⟩

end MoleSpec.Endorsement
