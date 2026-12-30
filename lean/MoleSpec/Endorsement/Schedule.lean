module

public import MoleSpec.Endorsement.GameHelpers

/-!
# The left-or-right challenge schedule

Anchor Protocol `{#presentation-creation}` and `{#privacy-considerations}`. The colluding Anchors
and Moderators select a finite batch of `u` issuances and a pair of presentation plans of length
`v`. Each position has the same public policy, request and origin on both sides. Token handles,
issuer positions and private show indices may differ. `Plan` holds the shared structure without
the reservation rule; `Schedule` extends `Plan` with `fresh`.

## Scope boundaries

* **Static batch:** the plan (including all policies and intents) is fixed before issuance. This
  game does not model adaptive choice of `policy` or `intent` after seeing the blinded commitments
  `cs`, nor adaptive rescheduling after seeing presentations.
* **All-or-nothing issuance abort:** `PlanIssuers` either supplies a verified signature on every
  one of the `u` commitments or aborts the entire batch (`none`). Selective abort of a subset of
  (possibly unused) grants is not modeled here.
* **Stored issuer index:** `Plan.proofInput` passes `(P.issuer b i).val` directly (Anchor Protocol
  `{#vole-ihat-finalization}`), rather than `commitProveIHAT.redeemReq`'s `findLastMatchIdx?` scan;
  see `IhatScheme.redeemReq_eq` and `realView_eval_eq_scheme` in `Hybrid`.
-/

@[expose] public section

namespace MoleSpec.Endorsement

open Cslib Cslib.Crypto AnonymousToken MintPresent

variable {C : IhatCarriers} [DecidableEq C.PK] {M R : Type} {u v w : ℕ}

/-- The public and private choices in `u` issuances and `v` presentations, without the
coordinate-freshness rule of `Schedule`. All issuing Anchors may be malicious. -/
structure Plan (S : IhatScheme C) (H : Binding C M R) (u v : ℕ) where
  /-- Public key of the (possibly malicious) Anchor for each of the `u` issuance slots. -/
  pk : Fin u → C.PK
  /-- Issuance context (`ctx_iss`) committed and tagged in each issuance slot. -/
  epoch : Fin u → C.Context
  /-- Public Endorsement policy at each presentation position, shared by both sides. -/
  policy : Fin v → EndorsementPolicy C.PK C.Context
  /-- Public `(origin, IssuanceRequest)` pair at each presentation position, shared by both
  sides. -/
  intent : Fin v → M × R
  /-- Which issued token slot backs presentation `i` on challenge side `b`. -/
  slot : Bool → Fin v → Fin u
  /-- Position of the issuing Anchor inside `(policy i).anchorSet` on challenge side `b`. -/
  issuer : Bool → (i : Fin v) → Fin (policy i).anchorSet.length
  /-- Private 16-bit show index used for presentation `i` on challenge side `b`. -/
  index : Bool → Fin v → Fin 65536
  /-- Every presentation policy satisfies the Moderator Protocol's well-formedness rules. -/
  valid : ∀ i, (policy i).WellFormed
  /-- Every presentation policy's limit obeys the scheme's optional `maxShowsCap`. -/
  showCap : ∀ i, withinCap S.cfg.maxShowsCap (policy i).presentationLimit = true
  /-- Every presentation policy's Anchor Set size obeys the scheme's optional `maxAnchorsCap`. -/
  anchorCap : ∀ i, withinCap S.cfg.maxAnchorsCap (policy i).anchorSet.length = true
  /-- The selected Anchor Set entry matches the public key of the chosen token slot. -/
  member : ∀ b i, (policy i).anchorSet[issuer b i] = pk (slot b i)
  /-- Each presentation policy's issuance context matches the chosen token slot's epoch. -/
  sameEpoch : ∀ b i, (policy i).issuanceContext = epoch (slot b i)
  /-- Each private show index lies strictly below the policy's presentation limit. -/
  inRange : ∀ b i, (index b i).val < (policy i).presentationLimit

/-- An admissible static batch schedule: a `Plan` in which `fresh` enforces atomic reservation of
`(token, ctx_red, show_index)` on each side of the challenge. -/
structure Schedule (S : IhatScheme C) (H : Binding C M R) (u v : ℕ) extends Plan S H u v where
  /-- No `(token, ctx_red, show_index)` coordinate is repeated on either challenge side. -/
  fresh : ∀ b, Function.Injective fun i => (slot b i, H.red (intent i).1, index b i)

variable {S : IhatScheme C} {H : Binding C M R}

namespace Plan

variable (P : Plan S H u v)

/-- The reservation rule of `Schedule`: no `(token, ctx_red, show_index)` is used twice. -/
def Fresh : Prop :=
  ∀ b, Function.Injective fun i => (P.slot b i, H.red (P.intent i).1, P.index b i)

/-- The per-Moderator rule: each origin has its own allowance of show indices, and no
`(token, origin, show_index)` is used twice. -/
def Reserved : Prop :=
  ∀ b, Function.Injective fun i => (P.slot b i, (P.intent i).1, P.index b i)

/-- A plan obeying the reservation rule is a `Schedule`. -/
def toSchedule (h : P.Fresh) : Schedule S H u v :=
  { P with fresh := h }

/-- The rule of `Schedule` implies the per-Moderator rule. -/
theorem Fresh.reserved {P : Plan S H u v} (h : P.Fresh) : P.Reserved := fun b i j e => h b (by
  simp only [Prod.mk.injEq] at e ⊢
  exact ⟨e.1, congrArg H.red e.2.1, e.2.2⟩)

/-- When `ctx_red` separates origins, the per-Moderator rule is the rule of `Schedule`. -/
theorem Reserved.fresh {P : Plan S H u v} (h : P.Reserved) (inj : Function.Injective H.red) :
    P.Fresh := fun b i j e => h b (by
  simp only [Prod.mk.injEq] at e ⊢
  exact ⟨e.1, inj e.2.1, e.2.2⟩)

/-- The public statement contains neither the selected issuer nor the token handle. -/
def stmt (i : Fin v) (nf : C.Nullifier) : Statement C :=
  IhatRedeemStmt.ofParams (C := C) (H.params (P.policy i) (P.intent i)) nf

/-- A successful batch has a checked signature on every commitment. The experiment allows the
adversary to abort the entire batch, identically on both sides (all-or-nothing, not per-slot). -/
abbrev Responses (cs : Fin u → C.Com) :=
  {s : Fin u → C.Sig // ∀ j, S.cfg.mint.sig.verify (P.pk j)
    (S.cfg.mint.tag (cs j) (P.epoch j)) (s j) = true}

/-- Committed message for each issuance slot. -/
def message (keys : Fin u → C.NfKey) (j : Fin u) : IhatComMsg C.NfKey C.Context :=
  ⟨keys j, P.epoch j⟩

/-- The proof-free blinded requests seen by the Anchors. -/
def blind (keys : Fin u → C.NfKey) (rs : Fin u → C.Opening) (j : Fin u) : C.Com :=
  S.cfg.mint.com.eval (P.message keys j) (rs j)

/-- The nullifier revealed by presentation `i` on side `b`. -/
def nullifier (b : Bool) (keys : Fin u → C.NfKey) (i : Fin v) : C.Nullifier :=
  deriveAt S (keys (P.slot b i)) (H.red (P.intent i).1, P.index b i)

/-- Every requested honest proof has a witness for the actual library relation, passing the stored
issuing Anchor index `(P.issuer b i).val` directly (Anchor Protocol `{#vole-ihat-finalization}`;
compare `IhatScheme.redeemReq_eq` for `findLastMatchIdx?`). -/
def proofInput (b : Bool) (keys : Fin u → C.NfKey) (rs : Fin u → C.Opening)
    (s : P.Responses (P.blind keys rs)) (i : Fin v) : ProofInput S := by
  let j := P.slot b i
  refine ⟨(P.stmt i (P.nullifier b keys i),
    ⟨(P.issuer b i).val, keys j, rs j, (P.index b i).val, s.val j⟩),
    (S.cfg.redeemRel_iff _ _).mpr ?_⟩
  refine ⟨(P.valid i).validAnchorSet, P.showCap i, P.anchorCap i, (P.issuer b i).isLt,
    P.inRange b i, rfl, ?_⟩
  change S.cfg.mint.sig.verify (P.policy i).anchorSet[P.issuer b i]
    (S.cfg.mint.tag (S.cfg.mint.com.eval ⟨keys j, (P.policy i).issuanceContext⟩ (rs j))
      (P.policy i).issuanceContext) (s.val j) = true
  rw [P.member, P.sameEpoch]
  exact s.property j

end Plan

/-- Joint malicious-Anchor algorithm for a `Plan`: see all blinded requests, retain arbitrary
state, and supply verified responses for every slot or abort the entire batch (`none`). The state
can include all signing keys and all Moderator data. -/
abbrev PlanIssuers (P : Plan S H u v) (σ : Type) :=
  (cs : Fin u → C.Com) → ProbComp (σ × Option (P.Responses cs))

/-- Joint malicious-Anchor algorithm for an admissible `Schedule` (all-or-nothing abort). -/
abbrev Issuers (P : Schedule S H u v) (σ : Type) :=
  PlanIssuers P.toPlan σ

/-- The colluding parties' final view: retained state plus anonymous presentations, or abort. -/
abbrev View (C : IhatCarriers) (v : ℕ) (σ : Type) :=
  σ × Option (Fin v → IhatRedeemRequest C.Nullifier C.RedeemProof)

variable (P : Schedule S H u v)

/-- Actual coordinates queried on one side of an admissible schedule. -/
def Schedule.coords (b : Bool) : Fin v ↪ Fin u × Domain C :=
  ⟨fun i => (P.slot b i, H.red (P.intent i).1, P.index b i), P.fresh b⟩

/-- Select the `v` visible coordinates of a vector of `w` distinct PRF queries. Key secrecy
reserves one extra verification coordinate which never reaches the adversary. -/
structure Layout (P : Schedule S H u v) (b : Bool) (w : ℕ) where
  /-- Embedding of all `w` distinct `(slot, ctx_red, show_index)` PRF query coordinates. -/
  query : Fin w ↪ Fin u × Domain C
  /-- Map picking out which of the `w` queries supplies each of the `v` visible presentations. -/
  visible : Fin v → Fin w
  /-- Each visible query matches the schedule's actual coordinate on side `b`. -/
  agrees : ∀ i, query (visible i) = P.coords b i

/-- No hidden checks are needed for ordinary unlinkability. -/
def Schedule.direct (b : Bool) : Layout P b v := ⟨P.coords b, id, fun _ => rfl⟩

end MoleSpec.Endorsement
