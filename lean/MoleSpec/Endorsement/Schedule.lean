module

public import MoleSpec.Endorsement.GameHelpers

/-!
# The left-or-right challenge schedule

Anchor Protocol `#presentation-creation` and `#privacy-considerations`. The colluding Anchors
and Moderators select a finite batch of issuances and a pair of admissible presentation schedules.
Each position has the same public policy, request and origin on both sides. Token handles,
issuer positions and private show indices may differ. The schedule is fixed before issuance;
this batch game does not assert security for adaptive rescheduling after seeing presentations.
-/

@[expose] public section

namespace MoleSpec.Endorsement

open Cslib Cslib.Crypto AnonymousToken MintPresent

/-- The 16-bit show-index space. Policy validation imposes the tighter `index < L ≤ 65535`. -/
abbrev Domain (C : IhatCarriers) := C.Context × Fin 65536

variable {C : IhatCarriers} [DecidableEq C.PK] {M R : Type} {u v w : ℕ}

/-- The public and private choices in `u` issuances and `v` presentations. All issuers may be
malicious. `fresh` expresses atomic reservation of `(token, ctx_red, show_index)` on each side. -/
structure Schedule (S : IhatScheme C) (H : Binding C M R) (u v : ℕ) where
  pk : Fin u → C.PK
  epoch : Fin u → C.Context
  policy : Fin v → EndorsementPolicy C.PK C.Context
  intent : Fin v → M × R
  slot : Bool → Fin v → Fin u
  issuer : Bool → (i : Fin v) → Fin (policy i).anchorSet.length
  index : Bool → Fin v → Fin 65536
  valid : ∀ i, (policy i).WellFormed
  showCap : ∀ i, withinCap S.cfg.maxShowsCap (policy i).presentationLimit = true
  anchorCap : ∀ i, withinCap S.cfg.maxAnchorsCap (policy i).anchorSet.length = true
  member : ∀ b i, (policy i).anchorSet[issuer b i] = pk (slot b i)
  sameEpoch : ∀ b i, (policy i).issuanceContext = epoch (slot b i)
  inRange : ∀ b i, (index b i).val < (policy i).presentationLimit
  fresh : ∀ b, Function.Injective fun i => (slot b i, H.red (intent i).1, index b i)

variable {S : IhatScheme C} {H : Binding C M R} (P : Schedule S H u v)

/-- Actual coordinates queried on one side. -/
def Schedule.coords (b : Bool) : Fin v ↪ Fin u × Domain C :=
  ⟨fun i => (P.slot b i, H.red (P.intent i).1, P.index b i), P.fresh b⟩

/-- Select the `v` visible coordinates of a vector of `w` distinct PRF queries. Key secrecy
reserves one extra verification coordinate which never reaches the adversary. -/
structure Layout (P : Schedule S H u v) (b : Bool) (w : ℕ) where
  query : Fin w ↪ Fin u × Domain C
  visible : Fin v → Fin w
  agrees : ∀ i, query (visible i) = P.coords b i

/-- No hidden checks are needed for ordinary unlinkability. -/
def Schedule.direct (b : Bool) : Layout P b v := ⟨P.coords b, id, fun _ => rfl⟩

/-- The public statement contains neither the selected issuer nor the token handle. -/
def Schedule.stmt (i : Fin v) (nf : C.Nullifier) : Statement C :=
  IhatRedeemStmt.ofParams (C := C) (H.params (P.policy i) (P.intent i)) nf

/-- A successful batch has a checked signature on every commitment. The experiment also
allows the adversary to cause a public abort, identically on both sides. -/
abbrev Schedule.Responses (cs : Fin u → C.Com) :=
  {s : Fin u → C.Sig // ∀ j, S.cfg.mint.sig.verify (P.pk j)
    (S.cfg.mint.tag (cs j) (P.epoch j)) (s j) = true}

/-- Joint malicious-Anchor algorithm: see all blinded requests, retain arbitrary state, and
supply responses or abort. The state can include all signing keys and all Moderator data. -/
abbrev Issuers (P : Schedule S H u v) (σ : Type) :=
  (cs : Fin u → C.Com) → ProbComp (σ × Option (P.Responses cs))

/-- The colluding parties' final view: retained state plus anonymous presentations, or abort. -/
abbrev View (C : IhatCarriers) (v : ℕ) (σ : Type) :=
  σ × Option (Fin v → IhatRedeemRequest C.Nullifier C.RedeemProof)

/-- Committed message for each slot. -/
def Schedule.message (keys : Fin u → C.NfKey) (j : Fin u) : IhatComMsg C.NfKey C.Context :=
  ⟨keys j, P.epoch j⟩

/-- The proof-free blinded requests seen by the Anchors. -/
def Schedule.blind (keys : Fin u → C.NfKey) (rs : Fin u → C.Opening) (j : Fin u) : C.Com :=
  S.cfg.mint.com.eval (P.message keys j) (rs j)

/-- The per-token finite PRF used in the final hop. -/
def deriveAt (S : IhatScheme C) (k : C.NfKey) (x : Domain C) : C.Nullifier :=
  S.cfg.deriveNf k x.1 x.2.val

/-- Every requested honest proof has a witness for the actual library relation. -/
def Schedule.proofInput (b : Bool) (keys : Fin u → C.NfKey) (rs : Fin u → C.Opening)
    (s : P.Responses (P.blind keys rs)) (i : Fin v) : ProofInput S := by
  let j := P.slot b i
  let nf := deriveAt S (keys j) (P.coords b i).2
  refine ⟨(P.stmt i nf, ⟨(P.issuer b i).val, keys j, rs j, (P.index b i).val, s.val j⟩),
    (S.cfg.redeemRel_iff _ _).mpr ?_⟩
  refine ⟨?_, P.showCap i, P.anchorCap i, (P.issuer b i).isLt, P.inRange b i, rfl, ?_⟩
  · change IHAT.validAnchorSet (P.policy i).anchorSet = true
    have hn := List.ne_nil_of_length_pos (P.valid i).length_anchorSet_pos
    simp [IHAT.validAnchorSet, hn, (P.valid i).nodup_anchorSet]
  · change S.cfg.mint.sig.verify (P.policy i).anchorSet[P.issuer b i]
      (S.cfg.mint.tag (S.cfg.mint.com.eval ⟨keys j, (P.policy i).issuanceContext⟩ (rs j))
        (P.policy i).issuanceContext) (s.val j) = true
    rw [P.member, P.sameEpoch]
    exact s.property j

end MoleSpec.Endorsement
