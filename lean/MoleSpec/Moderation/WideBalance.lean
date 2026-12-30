module

public import MoleSpec.Moderation.Bridge

/-!
# Parameterized balance width (`1..64` bits) with 4-octet (`U32`) wire amounts

The core `MoleSpec.Moderation` model fixes spend, top-up, and refund amounts to `U16`
(`Balance 16`), leaving untouched all existing `Moderation.Msg` and `Deploy.WireMsg` signatures.
The Moderator Protocol (`{#moderator-configuration-format}`, `{#spend-context}`,
`{#refund-context}`) permits a deployment balance width `w` in `1..64` bits (`ValidBalanceWidth w`)
while encoding spend, `max_top_up`, and refund amounts on the wire as 4-octet unsigned integers
(`Deploy.U32`).

This module provides an additive parameterized-width Moderation model (`SpendParamsW`, `MsgW`,
`StateW`, `QueryW`, `handlerW`, `Deployment.reductionW`, `expW`) using `Deploy.U32` wire amounts
and an explicit balance width `w : ℕ`:

* **Wire range vs. balance width:** `PresentOkW w` checks `p.spend.val < 2 ^ w` and `CapOkW w`
  checks both `amount.val ≤ p.spend.val + p.maxTopUp.val` and `amount.val < 2 ^ w`. When `w ≥ 32`
  (up to `w = 64`), every `Deploy.U32` value automatically fits in `w` bits; when `w < 32` (such as
  `w = 16` or binary `w = 1`), the `2 ^ w` check rejects out-of-range wire amounts.
* **Explicit refund / finalize overflow condition (`UpdateOverflowOk`):** When a Client finalizes a
  spend of `s` credits from balance `c : Balance w` (leaving change `t' = c.val - s.val`) with
  refund `r : Deploy.U32`, the new balance fits in `w` bits if and only if
  `UpdateOverflowOk w t' r` (`t' + r.val < 2 ^ w`). `finalizeBalanceW_eq_some_iff` and
  `finalizeBalanceW_eq_none_of_overflow` characterize this exact boundary, while
  `CapOkW.exists_finalizeBalanceW_of_headroom` and `CapOkW.exists_finalizeBalanceW_of_noTopUp` show
  when headroom or `maxTopUp = 0` rules out overflow.
* **Direct `Deploy.WireMsg` bridge and `w = 16` specialization:** `WireCodec.toWireW` maps `MsgW`
  injectively into the existing `Deploy.WireMsg` across all `U32` wire amounts, and `Msg.toWide`
  embeds the untouched `U16` `Moderation.Msg` into `MsgW` with `CapOk_iff_CapOkW_16` and
  `WireCodec.toWireW_toWide_eq_toWire`.

## Main definitions

* `MoleSpec.Moderation.ValidBalanceWidth`, `MoleSpec.Moderation.UpdateOverflowOk`,
  `MoleSpec.Moderation.finalizeBalanceW`.
* `MoleSpec.Moderation.SpendParamsW`, `SpentW`, `ReceiptW`, `MsgW`, `StateW`, `QueryW`,
  `Deployment.CapOkW`, `Deployment.PresentOkW`, `handlerW`, `Deployment.reductionW`, `expW`,
  `InvW`.
* `MoleSpec.Moderation.WireCodec.toWireW`, `MoleSpec.Moderation.Msg.toWide`.

## Main results

* `finalizeBalanceW_eq_some_iff`, `finalizeBalanceW_eq_none_of_overflow`,
  `Deployment.CapOkW.exists_finalizeBalanceW_of_overflowOk`,
  `Deployment.CapOkW.exists_finalizeBalanceW_of_headroom`,
  `Deployment.CapOkW.exists_finalizeBalanceW_of_noTopUp`.
* `Deployment.isQueryBounded_reductionW`, `invW_of_mem_support`, `S5_wide_eq_zero`,
  `spend_context_wide_le`, `S7_wide_le`, `S7_payload_wide_le`, `S8_wide_eq_zero`,
  `S9_wide_eq_zero`, `S9_wide_le`, `S10_wide_le`, `S10_nonce_wide_le`, `S10b_wide_le`,
  `refund_cap_wide_eq_zero`, `refund_conservation_wide_eq_zero`,
  `refund_conservation_noTopUp_wide_eq_zero`.
* `WireCodec.toWireW_injective`, `WireCodec.toWireW_role`,
  `WireCodec.taggedEnc_comp_toWireW_injective`, `Msg.toWide_injective`, `CapOk_iff_CapOkW_16`,
  `WireCodec.toWireW_toWide_eq_toWire`.
-/

@[expose] public section

namespace MoleSpec.Moderation

open Cslib Cslib.Crypto Cslib.Probability Deploy

/-! ### Balance width `1..64` and refund / finalize overflow condition -/

/-- Valid MOLE balance width per `{#moderator-configuration-format}`: `1 ≤ w ≤ 64` bits
(maximum balance `2 ^ w - 1`). -/
def ValidBalanceWidth (w : ℕ) : Prop :=
  1 ≤ w ∧ w ≤ 64

instance (w : ℕ) : Decidable (ValidBalanceWidth w) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- Binary standing (`w = 1`) is a valid balance width. -/
theorem validBalanceWidth_1 : ValidBalanceWidth 1 := ⟨by decide, by decide⟩

/-- The default 16-bit balance width (`w = 16`) is valid. -/
theorem validBalanceWidth_16 : ValidBalanceWidth 16 := ⟨by decide, by decide⟩

/-- A 32-bit balance width (`w = 32`) is valid. -/
theorem validBalanceWidth_32 : ValidBalanceWidth 32 := ⟨by decide, by decide⟩

/-- The maximum 64-bit balance width (`w = 64`) is valid. -/
theorem validBalanceWidth_64 : ValidBalanceWidth 64 := ⟨by decide, by decide⟩

/-- Every valid balance width satisfies `2 ≤ 2 ^ w`. -/
theorem two_le_two_pow_of_valid {w : ℕ} (hw : ValidBalanceWidth w) : 2 ≤ 2 ^ w := by
  have := Nat.pow_le_pow_right (by decide : 0 < 2) hw.1
  simpa using this

/-- Every `Deploy.U32` wire amount fits strictly below `2 ^ w` whenever `32 ≤ w`. -/
theorem u32_lt_two_pow_of_ge_32 {w : ℕ} (hw : 32 ≤ w) (x : U32) : x.val < 2 ^ w :=
  lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by decide : 0 < 2) hw)

/-- Explicit refund / finalize overflow guard for a `w`-bit balance: given remaining change `t'`
after a spend and a 4-octet wire refund `r : Deploy.U32`, the updated balance `t' + r` does not
overflow `2 ^ w`. -/
def UpdateOverflowOk (w : ℕ) (t' : ℕ) (r : U32) : Prop :=
  t' + r.val < 2 ^ w

instance (w : ℕ) (t' : ℕ) (r : U32) : Decidable (UpdateOverflowOk w t' r) :=
  inferInstanceAs (Decidable (_ < _))

/-- Finalize a `w`-bit Credential balance `c` after spending `s : U32` and receiving refund
`r : U32`. Returns `none` if `c < s` or if `c - s + r ≥ 2 ^ w` (`¬ UpdateOverflowOk`). -/
def finalizeBalanceW (w : ℕ) (c : Balance w) (s r : U32) : Option (Balance w) :=
  c.update s.val r.val

/-- Exact characterization of `finalizeBalanceW`: succeeds iff `s ≤ c` and
`UpdateOverflowOk w (c.val - s.val) r` (`t' + r < 2 ^ w`). -/
theorem finalizeBalanceW_eq_some_iff {w : ℕ} {c c' : Balance w} {s r : U32} :
    finalizeBalanceW w c s r = some c' ↔
      s.val ≤ c.val ∧ UpdateOverflowOk w (c.val - s.val) r ∧
        c'.val = c.val - s.val + r.val := by
  simp only [finalizeBalanceW, UpdateOverflowOk, Balance.update_eq_some_iff]

/-- Finalization rejects (returns `none`) whenever `t' + r ≥ 2 ^ w` overflows the `w`-bit balance
width. -/
theorem finalizeBalanceW_eq_none_of_overflow {w : ℕ} {c : Balance w} {s r : U32}
    (hov : ¬ UpdateOverflowOk w (c.val - s.val) r) :
    finalizeBalanceW w c s r = none := by
  cases h : finalizeBalanceW w c s r with
  | none => rfl
  | some c' => exact absurd (finalizeBalanceW_eq_some_iff.mp h).2.1 hov

/-- Finalization rejects whenever the spend `s` exceeds the current `w`-bit balance `c`. -/
theorem finalizeBalanceW_eq_none_of_insufficient {w : ℕ} {c : Balance w} {s r : U32}
    (hgt : c.val < s.val) : finalizeBalanceW w c s r = none := by
  cases h : finalizeBalanceW w c s r with
  | none => rfl
  | some c' => exact absurd (finalizeBalanceW_eq_some_iff.mp h).1 (by omega)

/-! ### Parameterized-width wire values and protocol state (`Deploy.U32` amounts) -/

/-- Spend challenge parameters carrying 4-octet (`Deploy.U32`) wire amounts (`{#spend-context}`). -/
structure SpendParamsW (M R : Type) where
  /-- The Moderator the Client presents to (`moderator_url`). -/
  moderator : M
  /-- Spend amount on the wire (4-octet `U32`). -/
  spend : U32
  /-- Maximum net balance increase above `spend` on the wire (4-octet `U32`). -/
  maxTopUp : U32
  /-- Relying Party origin (present under `FIX_ORIGIN`). -/
  origin : Option R
  /-- Fresh 32-octet challenge nonce (present under `FIX_SPEND_NONCE`). -/
  nonce : Option Nonce
  deriving DecidableEq

/-- Receipt payload for `SpendParamsW`. -/
structure SpentW (M R Nf T : Type) where
  /-- Spend challenge parameters. -/
  params : SpendParamsW M R
  /-- Spend context authenticator. -/
  ctx : T
  /-- Presentation nullifier. -/
  nf : Nf
  deriving DecidableEq

/-- Moderator receipt for `SpendParamsW`. -/
structure ReceiptW (M R Nf T : Type) where
  /-- Receipt payload. -/
  spent : SpentW M R Nf T
  /-- Moderator receipt authenticator. -/
  tag : T
  deriving DecidableEq

/-- Authenticated RP-Moderator messages with 4-octet (`Deploy.U32`) wire amounts. -/
inductive MsgW (M R Nf T : Type) where
  /-- RP to Moderator: spend challenge parameters. -/
  | spend (p : SpendParamsW M R)
  /-- Moderator to RP: receipt payload. -/
  | receipt (x : SpentW M R Nf T)
  /-- RP to Moderator: 4-octet refund amount for a receipt. -/
  | refund (amount : U32) (x : ReceiptW M R Nf T)
  deriving DecidableEq

/-- Protocol role of a `MsgW`. -/
def MsgW.role {M R Nf T : Type} : MsgW M R Nf T → AuthRole
  | .spend _ => .spendContext
  | .receipt _ => .receipt
  | .refund _ _ => .refundContext

/-- Issued spend challenge in `StateW`. -/
structure ChallengeW (M R T : Type) where
  /-- Issuing Relying Party. -/
  rp : R
  /-- Spend parameters. -/
  params : SpendParamsW M R
  /-- Spend context tag. -/
  ctx : T
  deriving DecidableEq

/-- Accepted presentation in `StateW`. -/
structure PresentationW (M R Nf T : Type) where
  /-- Claimed origin whose key was used. -/
  origin : R
  /-- Issued receipt. -/
  receipt : ReceiptW M R Nf T
  deriving DecidableEq

/-- Opened RP session in `StateW`. -/
structure SessionW (M R Nf T : Type) where
  /-- Relying Party. -/
  rp : R
  /-- Accepted receipt. -/
  receipt : ReceiptW M R Nf T
  deriving DecidableEq

/-- Refund grant issued by an RP in `StateW`. -/
structure GrantW (M R Nf T : Type) where
  /-- Relying Party. -/
  rp : R
  /-- Session receipt. -/
  receipt : ReceiptW M R Nf T
  /-- 4-octet refund amount. -/
  amount : U32
  /-- Refund context tag. -/
  ctx : T
  deriving DecidableEq

/-- Update issued by a Moderator in `StateW`. -/
structure UpdateW (M R Nf T : Type) where
  /-- Updated presentation. -/
  presentation : PresentationW M R Nf T
  /-- 4-octet refund amount. -/
  amount : U32
  /-- Whether requested by an RP refund context. -/
  byRP : Bool
  deriving DecidableEq

/-- Honest RP and Moderator bookkeeping for the parameterized-width Moderation protocol. -/
structure StateW (M R Nf T : Type) where
  /-- Issued spend challenges. -/
  challenges : List (ChallengeW M R T) := []
  /-- Accepted presentations. -/
  presented : List (PresentationW M R Nf T) := []
  /-- Opened sessions. -/
  sessions : List (SessionW M R Nf T) := []
  /-- Granted refunds. -/
  grants : List (GrantW M R Nf T) := []
  /-- Issued updates. -/
  updates : List (UpdateW M R Nf T) := []
  /-- Corrupted Relying Parties, newest first. -/
  corrupted : List R := []

namespace StateW

variable {M R Nf T : Type}

/-- Initial empty `StateW`. -/
def init : StateW M R Nf T := {}

/-- Append a challenge. -/
def addChallenge (s : StateW M R Nf T) (c : ChallengeW M R T) : StateW M R Nf T :=
  { s with challenges := s.challenges ++ [c] }

/-- Append a session. -/
def addSession (s : StateW M R Nf T) (q : SessionW M R Nf T) : StateW M R Nf T :=
  { s with sessions := s.sessions ++ [q] }

/-- Append a grant. -/
def addGrant (s : StateW M R Nf T) (g : GrantW M R Nf T) : StateW M R Nf T :=
  { s with grants := s.grants ++ [g] }

/-- Append an update. -/
def addUpdate (s : StateW M R Nf T) (u : UpdateW M R Nf T) : StateW M R Nf T :=
  { s with updates := s.updates ++ [u] }

/-- Record a corrupted RP. -/
def addCorrupted (s : StateW M R Nf T) (r : R) : StateW M R Nf T :=
  { s with corrupted := r :: s.corrupted }

variable [DecidableEq M] [DecidableEq R] [DecidableEq Nf] [DecidableEq T]

/-- Whether `(m, nf)` has already been presented. -/
def Used (s : StateW M R Nf T) (m : M) (nf : Nf) : Prop :=
  ∃ pr ∈ s.presented, pr.receipt.spent.params.moderator = m ∧ pr.receipt.spent.nf = nf

instance (s : StateW M R Nf T) (m : M) (nf : Nf) : Decidable (s.Used m nf) :=
  inferInstanceAs (Decidable (∃ pr ∈ s.presented, _))

/-- Number of challenges issued by `r`. -/
def issuedBy (s : StateW M R Nf T) (r : R) : ℕ :=
  s.challenges.countP fun c => decide (c.rp = r)

/-- Whether `r` issued `(p, ctx)`. -/
def Issued (s : StateW M R Nf T) (r : R) (p : SpendParamsW M R) (ctx : T) : Prop :=
  ∃ c ∈ s.challenges, c.rp = r ∧ c.params = p ∧ c.ctx = ctx

instance (s : StateW M R Nf T) (r : R) (p : SpendParamsW M R) (ctx : T) :
    Decidable (s.Issued r p ctx) :=
  inferInstanceAs (Decidable (∃ c ∈ s.challenges, _))

/-- Whether `r` has opened a session answering nonce `n`. -/
def Answered (s : StateW M R Nf T) (r : R) (n : Option Nonce) : Prop :=
  ∃ q ∈ s.sessions, q.rp = r ∧ q.receipt.spent.params.nonce = n

instance (s : StateW M R Nf T) (r : R) (n : Option Nonce) : Decidable (s.Answered r n) :=
  inferInstanceAs (Decidable (∃ q ∈ s.sessions, _))

/-- Count of sessions opened by `r` on receipt `x`. -/
def sessionCount (s : StateW M R Nf T) (r : R) (x : ReceiptW M R Nf T) : ℕ :=
  s.sessions.count ⟨r, x⟩

/-- Count of refund grants issued by `r` on receipt `x`. -/
def grantCount (s : StateW M R Nf T) (r : R) (x : ReceiptW M R Nf T) : ℕ :=
  s.grants.countP fun g => decide (g.rp = r ∧ g.receipt = x)

/-- Whether `r` may issue a refund grant for `x`. -/
def AuthorizeOk (s : StateW M R Nf T) (r : R) (x : ReceiptW M R Nf T) : Prop :=
  s.grantCount r x < s.sessionCount r x

instance (s : StateW M R Nf T) (r : R) (x : ReceiptW M R Nf T) : Decidable (s.AuthorizeOk r x) :=
  inferInstanceAs (Decidable (_ < _))

/-- Find the recorded presentation for receipt `x`. -/
def presentationOf (s : StateW M R Nf T) (x : ReceiptW M R Nf T) :
    Option (PresentationW M R Nf T) :=
  s.presented.find? fun pr => decide (pr.receipt = x)

/-- A found presentation is in `s.presented` and carries receipt `x`. -/
theorem of_presentationOf_eq_some {s : StateW M R Nf T} {x : ReceiptW M R Nf T}
    {pr : PresentationW M R Nf T} (h : s.presentationOf x = some pr) :
    pr ∈ s.presented ∧ pr.receipt = x :=
  ⟨List.mem_of_find?_eq_some h, by simpa using List.find?_some h⟩

/-- Sum of recorded refund amounts for presentation `pr`. -/
def credited (s : StateW M R Nf T) (pr : PresentationW M R Nf T) : ℕ :=
  ((s.updates.filter fun u => decide (u.presentation = pr)).map fun u => u.amount.val).sum

/-- Every accepted presentation forbids net top-ups (`maxTopUp = 0`). -/
def NoTopUp (s : StateW M R Nf T) : Prop :=
  ∀ pr ∈ s.presented, pr.receipt.spent.params.maxTopUp = 0

instance (s : StateW M R Nf T) : Decidable s.NoTopUp :=
  inferInstanceAs (Decidable (∀ pr ∈ s.presented, _))

/-- Total refund amount recorded at Moderator `m`. -/
def modRefunded (s : StateW M R Nf T) (m : M) : ℕ :=
  ((s.updates.filter fun u => decide (u.presentation.receipt.spent.params.moderator = m)).map
    fun u => u.amount.val).sum

/-- Total spend amount accepted at Moderator `m`. -/
def modSpent (s : StateW M R Nf T) (m : M) : ℕ :=
  ((s.presented.filter fun pr => decide (pr.receipt.spent.params.moderator = m)).map
    fun pr => pr.receipt.spent.params.spend.val).sum

/-- Total `maxTopUp` allowance accepted at Moderator `m`. -/
def modTopUp (s : StateW M R Nf T) (m : M) : ℕ :=
  ((s.presented.filter fun pr => decide (pr.receipt.spent.params.moderator = m)).map
    fun pr => pr.receipt.spent.params.maxTopUp.val).sum

end StateW

/-! ### Parameterized-width Moderator checks and overflow-safe finalization lemmas -/

namespace Deployment

variable {I M R Nf T : Type}

/-- Default refund for a `SpendParamsW`: `0` under `FIX_ZERO_DEFAULT`, else `p.spend`. -/
def defaultRefundW (D : Deployment I M R) (p : SpendParamsW M R) : U32 :=
  if D.fixes.zeroDefault then 0 else p.spend

/-- Parameterized-width Moderator refund bound: `amount ≤ spend + maxTopUp` AND `amount < 2 ^ w`
(so the 4-octet wire refund fits in the deployment's `w`-bit Credential balance). -/
def CapOkW (w : ℕ) (amount : U32) (p : SpendParamsW M R) : Prop :=
  amount.val ≤ p.spend.val + p.maxTopUp.val ∧ amount.val < 2 ^ w

instance (w : ℕ) (amount : U32) (p : SpendParamsW M R) : Decidable (CapOkW w amount p) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- The default refund satisfies `CapOkW w` whenever `p.spend.val < 2 ^ w`. -/
theorem capOkW_defaultRefundW (D : Deployment I M R) {w : ℕ} {p : SpendParamsW M R}
    (hs : p.spend.val < 2 ^ w) : CapOkW w (D.defaultRefundW p) p := by
  unfold defaultRefundW CapOkW
  split_ifs
  · exact ⟨Nat.zero_le _, Nat.two_pow_pos w⟩
  · exact ⟨Nat.le_add_right _ _, hs⟩

/-- **Overflow-guarded `w`-bit finalization.** Whenever a `w`-bit balance `c` covers `p.spend`,
`amount` passes `CapOkW w`, and `UpdateOverflowOk w (c.val - p.spend.val) amount`
(`t' + r < 2 ^ w`) holds, `finalizeBalanceW w` succeeds with updated balance at most
`c.val + p.maxTopUp.val`. -/
theorem CapOkW.exists_finalizeBalanceW_of_overflowOk {w : ℕ} {amount : U32} {p : SpendParamsW M R}
    (hcap : CapOkW w amount p) {c : Balance w} (hc : p.spend.val ≤ c.val)
    (hov : UpdateOverflowOk w (c.val - p.spend.val) amount) :
    ∃ c' : Balance w, finalizeBalanceW w c p.spend amount = some c' ∧
      c'.val = c.val - p.spend.val + amount.val ∧ c'.val ≤ c.val + p.maxTopUp.val := by
  have hlt : c.val - p.spend.val + amount.val < 2 ^ w := hov
  refine ⟨⟨c.val - p.spend.val + amount.val, hlt⟩,
    finalizeBalanceW_eq_some_iff.mpr ⟨hc, hov, rfl⟩, rfl, ?_⟩
  have ha := hcap.1
  dsimp only
  omega

/-- **Headroom implies `UpdateOverflowOk` and overflow-free `w`-bit finalization.** Whenever `c`
covers `p.spend`, has headroom `c.val + p.maxTopUp.val < 2 ^ w`, and `amount` passes `CapOkW w`,
`UpdateOverflowOk` holds automatically and `finalizeBalanceW w` succeeds with updated balance at
most `c.val + p.maxTopUp.val`. -/
theorem CapOkW.exists_finalizeBalanceW_of_headroom {w : ℕ} {amount : U32} {p : SpendParamsW M R}
    (hcap : CapOkW w amount p) {c : Balance w} (hc : p.spend.val ≤ c.val)
    (hhead : c.val + p.maxTopUp.val < 2 ^ w) :
    UpdateOverflowOk w (c.val - p.spend.val) amount ∧
      ∃ c' : Balance w, finalizeBalanceW w c p.spend amount = some c' ∧
        c'.val ≤ c.val + p.maxTopUp.val := by
  have ha := hcap.1
  have hov : UpdateOverflowOk w (c.val - p.spend.val) amount := by
    unfold UpdateOverflowOk; omega
  obtain ⟨c', hf, _, hle⟩ := hcap.exists_finalizeBalanceW_of_overflowOk hc hov
  exact ⟨hov, c', hf, hle⟩

/-- **Zero `maxTopUp` never overflows a `w`-bit balance.** When `p.maxTopUp = 0`, `c` covers
`p.spend`, and `amount` passes `CapOkW w`, `UpdateOverflowOk` holds without any headroom hypothesis
and `finalizeBalanceW w` succeeds with `c' ≤ c`. -/
theorem CapOkW.exists_finalizeBalanceW_of_noTopUp {w : ℕ} {amount : U32} {p : SpendParamsW M R}
    (hcap : CapOkW w amount p) (hzero : p.maxTopUp = 0) {c : Balance w}
    (hc : p.spend.val ≤ c.val) :
    UpdateOverflowOk w (c.val - p.spend.val) amount ∧
      ∃ c' : Balance w, finalizeBalanceW w c p.spend amount = some c' ∧ c' ≤ c := by
  have hz : p.maxTopUp.val = 0 := by simp [hzero]
  have hhead : c.val + p.maxTopUp.val < 2 ^ w := by have := c.isLt; omega
  obtain ⟨hov, c', hf, hle⟩ := hcap.exists_finalizeBalanceW_of_headroom hc hhead
  exact ⟨hov, c', hf, show c'.val ≤ c.val by omega⟩

variable [DecidableEq M] [DecidableEq R] [DecidableEq Nf] [DecidableEq T]

/-- Parameters of the next spend challenge for RP `r` using 4-octet `U32` amounts. -/
def nextParamsW (D : Deployment I M R) (s : StateW M R Nf T) (r : R) (spend maxTopUp : U32) :
    SpendParamsW M R where
  moderator := D.moderatorOf (D.keyOf r)
  spend := spend
  maxTopUp := maxTopUp
  origin := if D.fixes.origin then some r else none
  nonce := if D.fixes.spendNonce then some (Nonce.ofNat (s.issuedBy r)) else none

/-- Moderator acceptance guard for balance width `w`: checks Moderator ownership, `FIX_ORIGIN`,
nullifier freshness, and `p.spend.val < 2 ^ w`. -/
def PresentOkW (D : Deployment I M R) (w : ℕ) (s : StateW M R Nf T) (o : R) (p : SpendParamsW M R)
    (nf : Nf) : Prop :=
  D.moderatorOf (D.keyOf o) = p.moderator ∧ (D.fixes.origin = true → p.origin = some o) ∧
    ¬s.Used p.moderator nf ∧ p.spend.val < 2 ^ w

instance (D : Deployment I M R) (w : ℕ) (s : StateW M R Nf T) (o : R) (p : SpendParamsW M R)
    (nf : Nf) : Decidable (D.PresentOkW w s o p nf) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

/-- Relying Party receipt delivery guard for `StateW`. -/
def DeliverOkW (D : Deployment I M R) (s : StateW M R Nf T) (r : R) (x : ReceiptW M R Nf T) :
    Prop :=
  (D.fixes.origin = true → x.spent.params.origin = some r) ∧
    (D.fixes.spendNonce = true →
      s.Issued r x.spent.params x.spent.ctx ∧ ¬s.Answered r x.spent.params.nonce)

instance (D : Deployment I M R) (s : StateW M R Nf T) (r : R) (x : ReceiptW M R Nf T) :
    Decidable (D.DeliverOkW s r x) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- Record an accepted presentation (and optional immediate default-refund update). -/
def presentW (D : Deployment I M R) (s : StateW M R Nf T) (pr : PresentationW M R Nf T)
    (immediate : Bool) : StateW M R Nf T :=
  { s with
    presented := s.presented ++ [pr]
    updates := if immediate then
        s.updates ++ [⟨pr, D.defaultRefundW pr.receipt.spent.params, false⟩]
      else s.updates }

/-- Record or deduplicate an update in `StateW`. -/
def applyUpdateW (D : Deployment I M R) (s : StateW M R Nf T) (u : UpdateW M R Nf T) :
    Option U32 × StateW M R Nf T :=
  if ∃ v ∈ s.updates, v.presentation = u.presentation ∧ v.amount = u.amount then
    (some u.amount, s)
  else if D.fixes.oneUpdate = true ∧ ∃ v ∈ s.updates, v.presentation = u.presentation then
    (none, s)
  else (some u.amount, s.addUpdate u)

end Deployment

/-! ### Queries, handler, reduction, and invariant for `StateW` -/

/-- Adversary queries for the parameterized-width Moderation protocol (`Deploy.U32` wire amounts).
-/
inductive QueryW (M R Nf T : Type) where
  /-- Issue a spend challenge with 4-octet `U32` `spend` and `maxTopUp`. -/
  | challenge (r : R) (spend maxTopUp : U32)
  /-- Present a nullifier against `SpendParamsW` (checked against `p.spend < 2 ^ w`). -/
  | present (origin : R) (p : SpendParamsW M R) (ctx : T) (nf : Nf) (immediate : Bool)
  /-- Deliver a receipt to RP `r`. -/
  | deliver (r : R) (x : ReceiptW M R Nf T)
  /-- Authorize a 4-octet `U32` refund at RP `r`. -/
  | authorize (r : R) (x : ReceiptW M R Nf T) (amount : U32)
  /-- Request a replacement update from the Moderator (checked against `CapOkW w`). -/
  | finalize (x : ReceiptW M R Nf T) (refund : Option (U32 × T))
  /-- Corrupt RP `r`. -/
  | corrupt (r : R)
  /-- Forge an authenticator tag using corrupted RP `r`'s key. -/
  | forge (r : R) (v : MsgW M R Nf T)

/-- Reply type of `QueryW`. -/
@[reducible] def QueryW.Resp (K : Type) {M R Nf T : Type} : QueryW M R Nf T → Type
  | .challenge .. => SpendParamsW M R × T
  | .present .. => Option T
  | .deliver .. => Bool
  | .authorize .. => Option T
  | .finalize .. => Option U32
  | .corrupt _ => K
  | .forge .. => Option T

/-- Oracle interface of the parameterized-width Moderation protocol. -/
abbrev SpecW (K M R Nf T : Type) : QueryW M R Nf T → Type := QueryW.Resp K

/-- Underlying authenticator oracle interface over `MsgW`. -/
abbrev AuthSpecW (I K M R Nf T : Type) : Auth.Query I (MsgW M R Nf T) T → Type :=
  Auth.Spec I K (MsgW M R Nf T) T

/-- Authenticator challenger state over `MsgW`. -/
abbrev AStateW (I K M R Nf T : Type) : Type := Auth.State I K (MsgW M R Nf T) T

/-- Adversary against the parameterized-width Moderation protocol. -/
abbrev AdversaryW (K P M R Nf T β : Type) : Type := P → ProbOracleComp (SpecW K M R Nf T) β

section ProtocolW

variable {I K P M R Nf T β : Type}

/-- Issue an authenticator for a `MsgW` under key index `i`. -/
def issueW (i : I) (v : MsgW M R Nf T) : ProbOracleComp (AuthSpecW I K M R Nf T) T :=
  ProbOracleComp.query (spec := AuthSpecW I K M R Nf T) (.issue i v)

/-- Verify an authenticator tag `t` for a `MsgW` under key index `i`. -/
def verifyW (i : I) (v : MsgW M R Nf T) (t : T) :
    ProbOracleComp (AuthSpecW I K M R Nf T) Bool :=
  ProbOracleComp.query (spec := AuthSpecW I K M R Nf T) (.verify i v t)

/-- Reveal authenticator key index `i`. -/
def revealW (i : I) : ProbOracleComp (AuthSpecW I K M R Nf T) K :=
  ProbOracleComp.query (spec := AuthSpecW I K M R Nf T) (.corrupt i)

variable [DecidableEq M] [DecidableEq R] [DecidableEq Nf] [DecidableEq T]

/-- Oracle handler for the parameterized-width Moderation protocol (`w`-bit balance checks,
4-octet `U32` wire amounts). -/
def handlerW (D : Deployment I M R) (w : ℕ) : (q : QueryW M R Nf T) →
    StateT (StateW M R Nf T) (ProbOracleComp (AuthSpecW I K M R Nf T)) (q.Resp K)
  | .challenge r spend maxTopUp => fun s => do
    let p := D.nextParamsW s r spend maxTopUp
    let t ← issueW (D.keyOf r) (.spend p)
    pure ((p, t), s.addChallenge ⟨r, p, t⟩)
  | .present o p ctx nf immediate => fun s =>
    if D.PresentOkW w s o p nf then do
      let ok ← verifyW (D.keyOf o) (.spend p) ctx
      if ok then do
        let rt ← issueW (D.keyOf o) (.receipt ⟨p, ctx, nf⟩)
        pure (some rt, D.presentW s ⟨o, ⟨⟨p, ctx, nf⟩, rt⟩⟩ immediate)
      else pure (none, s)
    else pure (none, s)
  | .deliver r x => fun s =>
    if D.DeliverOkW s r x then do
      let ok ← verifyW (D.keyOf r) (.receipt x.spent) x.tag
      if ok then pure (true, s.addSession ⟨r, x⟩) else pure (false, s)
    else pure (false, s)
  | .authorize r x amount => fun s =>
    if s.AuthorizeOk r x then do
      let t ← issueW (D.keyOf r) (.refund amount x)
      pure (some t, s.addGrant ⟨r, x, amount, t⟩)
    else pure (none, s)
  | .finalize x refund => fun s =>
    match s.presentationOf x, refund with
    | none, _ => pure (none, s)
    | some pr, none => pure (D.applyUpdateW s ⟨pr, D.defaultRefundW x.spent.params, false⟩)
    | some pr, some (amount, t) =>
      if Deployment.CapOkW w amount x.spent.params then do
        let ok ← verifyW (D.keyOf pr.origin) (.refund amount x) t
        if ok then pure (D.applyUpdateW s ⟨pr, amount, true⟩) else pure (none, s)
      else pure (none, s)
  | .corrupt r => fun s => do
    let k ← revealW (D.keyOf r)
    pure (k, s.addCorrupted r)
  | .forge r v => fun s =>
    if r ∈ s.corrupted then do
      let t ← issueW (D.keyOf r) v
      pure (some t, s)
    else pure (none, s)

/-- Reduction wrapping a parameterized-width Moderation adversary into an `Auth.Adversary` over
`MsgW`. -/
def Deployment.reductionW (D : Deployment I M R) (w : ℕ) (A : AdversaryW K P M R Nf T β) :
    Auth.Adversary I K P (MsgW M R Nf T) T (β × StateW M R Nf T) :=
  fun pub => (ProbOracleComp.simulateState (handlerW D w) (A pub)).run StateW.init

private theorem handlerW_isQueryBounded (D : Deployment I M R) (w : ℕ) (q : QueryW M R Nf T)
    (s : StateW M R Nf T) : (handlerW (K := K) D w q s).IsQueryBounded 2 := by
  have hq : ∀ {q' : Auth.Query I (MsgW M R Nf T) T},
      (ProbOracleComp.query (spec := AuthSpecW I K M R Nf T) q').IsQueryBounded 1 :=
    fun {_} => ProbOracleComp.IsQueryBounded.query _
  cases q with
  | challenge => exact (hq.bind fun _ => .pure _ 0).mono (by omega)
  | present =>
    simp only [handlerW]; split_ifs
    · refine hq.bind (m := 1) fun ok => ?_
      split_ifs
      · exact hq.bind (m := 0) fun _ => .pure _ 0
      · exact .pure _ 1
    · exact .pure _ 2
  | deliver =>
    simp only [handlerW]; split_ifs
    · exact (hq.bind fun ok => by split_ifs <;> exact .pure _ 0).mono (by omega)
    · exact .pure _ 2
  | authorize =>
    simp only [handlerW]; split_ifs
    · exact (hq.bind fun _ => .pure _ 0).mono (by omega)
    · exact .pure _ 2
  | finalize x refund =>
    simp only [handlerW]
    cases s.presentationOf x with
    | none => exact .pure _ 2
    | some _ =>
      rcases refund with _ | ⟨_, _⟩
      · exact .pure _ 2
      · dsimp only; split_ifs
        · exact (hq.bind fun ok => by split_ifs <;> exact .pure _ 0).mono (by omega)
        · exact .pure _ 2
  | corrupt => exact (hq.bind fun _ => .pure _ 0).mono (by omega)
  | forge =>
    simp only [handlerW]; split_ifs
    · exact (hq.bind fun _ => .pure _ 0).mono (by omega)
    · exact .pure _ 2

/-- `D.reductionW w A` makes at most `2 * n` authenticator queries when `A` makes at most `n`
protocol queries. -/
theorem Deployment.isQueryBounded_reductionW (D : Deployment I M R) (w : ℕ)
    {A : AdversaryW K P M R Nf T β} {n : ℕ} (hA : ∀ pub, (A pub).IsQueryBounded n) (pub : P) :
    (D.reductionW w A pub).IsQueryBounded (2 * n) :=
  ProbOracleComp.simulateState_isQueryBounded (handlerW D w) (handlerW_isQueryBounded D w)
    (hA pub) StateW.init

variable [DecidableEq I]

/-- Security experiment for the parameterized-width Moderation protocol. -/
def expW (D : Deployment I M R) (w : ℕ) (auth : AuthScheme I K P (MsgW M R Nf T) T)
    (bad : StateW M R Nf T → AStateW I K M R Nf T → Bool) (A : AdversaryW K P M R Nf T β) :
    Experiment :=
  Auth.exp auth (fun out a => bad out.2 a) (D.reductionW w A)

private noncomputable def stepW (D : Deployment I M R) (w : ℕ)
    (auth : AuthScheme I K P (MsgW M R Nf T) T) (q : QueryW M R Nf T) :
    StateT (StateW M R Nf T × AStateW I K M R Nf T) PMF (q.Resp K) := fun st =>
  (ProbOracleComp.runWith (Auth.step auth) ((handlerW D w q).run st.1) st.2).map
    fun ⟨⟨r, s'⟩, a'⟩ => (r, s', a')

private theorem law_invariantW (D : Deployment I M R) (w : ℕ)
    (auth : AuthScheme I K P (MsgW M R Nf T) T)
    (inv : StateW M R Nf T → AStateW I K M R Nf T → Prop)
    (hinit : ∀ keys, inv StateW.init (Auth.State.init keys))
    (hstep : ∀ (q : QueryW M R Nf T) s a, inv s a →
      ∀ resp s' a',
        ((resp, s'), a') ∈ (ProbOracleComp.runWith (Auth.step auth) (handlerW D w q s) a).support →
          inv s' a')
    (A : AdversaryW K P M R Nf T β) :
    ∀ z ∈ (Auth.law auth (D.reductionW w A)).support, inv z.1.2 z.2 := by
  intro z hz
  obtain ⟨pk, -, hrun⟩ := Auth.mem_support_law.mp hz
  unfold Deployment.reductionW at hrun
  rw [ProbOracleComp.runWith_simulateState] at hrun
  obtain ⟨⟨out, s, a⟩, hy, hEq⟩ := (PMF.mem_support_map_iff _ _ _).mp hrun
  cases hEq
  exact ProbOracleComp.runWith_invariant (stepW D w auth) (fun st => inv st.1 st.2)
    (fun q st hst r st' h => by
      simp only [stepW, StateT.run, PMF.mem_support_map_iff] at h
      obtain ⟨⟨⟨r', s'⟩, a'⟩, h', heq⟩ := h
      simp only [Prod.mk.injEq] at heq
      obtain ⟨rfl, rfl, rfl⟩ := heq
      exact hstep q st.1 st.2 hst r' s' a' h')
    (A pk.1) _ (hinit pk.2) out (s, a) hy

/-- Joint invariant of the parameterized-width Moderation protocol. -/
structure InvW (D : Deployment I M R) (w : ℕ) (s : StateW M R Nf T)
    (a : AStateW I K M R Nf T) : Prop where
  /-- Every corrupted RP's key index is corrupted. -/
  corrupted : ∀ r ∈ s.corrupted, D.keyOf r ∈ a.corrupted
  /-- Provenance of uncorrupted spend contexts. -/
  log_spend : ∀ x ∈ a.log, x.key ∉ a.corrupted → ∀ p, x.value = .spend p →
    ∃ c ∈ s.challenges, D.keyOf c.rp = x.key ∧ c.params = p ∧ c.ctx = x.tag
  /-- Provenance of uncorrupted receipts. -/
  log_receipt : ∀ x ∈ a.log, x.key ∉ a.corrupted → ∀ y, x.value = .receipt y →
    ∃ pr ∈ s.presented, D.keyOf pr.origin = x.key ∧ pr.receipt = ⟨y, x.tag⟩
  /-- Provenance of uncorrupted refund contexts. -/
  log_refund : ∀ x ∈ a.log, x.key ∉ a.corrupted → ∀ amount y, x.value = .refund amount y →
    ∃ g ∈ s.grants, D.keyOf g.rp = x.key ∧ g.receipt = y ∧ g.amount = amount ∧ g.ctx = x.tag
  /-- Challenge origin under `FIX_ORIGIN`. -/
  challenge_origin : D.fixes.origin = true → ∀ c ∈ s.challenges, c.params.origin = some c.rp
  /-- Single-use nullifiers per Moderator. -/
  presented_nodup : (s.presented.map fun pr =>
    (pr.receipt.spent.params.moderator, pr.receipt.spent.nf)).Nodup
  /-- Every accepted presentation spend amount fits in `w` bits. -/
  presented_spend_lt : ∀ pr ∈ s.presented, pr.receipt.spent.params.spend.val < 2 ^ w
  /-- Presentation origin under `FIX_ORIGIN`. -/
  presented_origin : D.fixes.origin = true →
    ∀ pr ∈ s.presented, pr.receipt.spent.params.origin = some pr.origin
  /-- Presentation Moderator alignment. -/
  presented_moderator :
    ∀ pr ∈ s.presented, D.moderatorOf (D.keyOf pr.origin) = pr.receipt.spent.params.moderator
  /-- Session origin under `FIX_ORIGIN`. -/
  session_origin : D.fixes.origin = true →
    ∀ q ∈ s.sessions, q.receipt.spent.params.origin = some q.rp
  /-- Session issued challenge under `FIX_SPEND_NONCE`. -/
  session_issued : D.fixes.spendNonce = true →
    ∀ q ∈ s.sessions, s.Issued q.rp q.receipt.spent.params q.receipt.spent.ctx
  /-- Distinct session nonces per RP under `FIX_SPEND_NONCE`. -/
  session_nonce : D.fixes.spendNonce = true →
    (s.sessions.map fun q => (q.rp, q.receipt.spent.params.nonce)).Nodup
  /-- At most one grant per session. -/
  grant_count : ∀ r x, s.grantCount r x ≤ s.sessionCount r x
  /-- Every update is for an accepted presentation. -/
  update_presented : ∀ u ∈ s.updates, u.presentation ∈ s.presented
  /-- Every update satisfies `CapOkW w` (including `amount.val < 2 ^ w`). -/
  update_cap : ∀ u ∈ s.updates, Deployment.CapOkW w u.amount u.presentation.receipt.spent.params
  /-- Every non-RP update carries the default refund. -/
  update_default : ∀ u ∈ s.updates, u.byRP = false →
    u.amount = D.defaultRefundW u.presentation.receipt.spent.params
  /-- Distinct `(presentation, amount)` updates. -/
  update_nodup : (s.updates.map fun u => (u.presentation, u.amount)).Nodup
  /-- At most one update per presentation under `FIX_ONE_UPDATE`. -/
  update_one : D.fixes.oneUpdate = true → (s.updates.map fun u => u.presentation).Nodup
  /-- Spend-context authenticity absent strong forgery. -/
  presented_auth : a.forged = false → ∀ pr ∈ s.presented, D.keyOf pr.origin ∉ a.corrupted →
    ∃ c ∈ s.challenges, D.keyOf c.rp = D.keyOf pr.origin ∧
      c.params = pr.receipt.spent.params ∧ c.ctx = pr.receipt.spent.ctx
  /-- Tag-exact receipt authenticity absent strong forgery. -/
  session_auth : a.forged = false → ∀ q ∈ s.sessions, D.keyOf q.rp ∉ a.corrupted →
    ∃ pr ∈ s.presented, D.keyOf pr.origin = D.keyOf q.rp ∧ pr.receipt = q.receipt
  /-- Payload-level receipt authenticity absent existential forgery. -/
  session_payload_auth :
    (∀ f ∈ a.forgeries, ∃ y ∈ f.before, y.key = f.record.key ∧ y.value = f.record.value) →
    ∀ q ∈ s.sessions, D.keyOf q.rp ∉ a.corrupted →
    ∃ pr ∈ s.presented, D.keyOf pr.origin = D.keyOf q.rp ∧ pr.receipt.spent = q.receipt.spent
  /-- Refund-context authenticity absent strong forgery. -/
  update_auth : a.forged = false → ∀ u ∈ s.updates, u.byRP = true →
    D.keyOf u.presentation.origin ∉ a.corrupted →
    ∃ g ∈ s.grants, D.keyOf g.rp = D.keyOf u.presentation.origin ∧
      g.receipt = u.presentation.receipt ∧ g.amount = u.amount

omit [DecidableEq I] in
private theorem invW_congr_auth {D : Deployment I M R} {w : ℕ} {s : StateW M R Nf T}
    {a a' : AStateW I K M R Nf T} (h : InvW D w s a) (hlog : a'.log = a.log)
    (hcor : a'.corrupted = a.corrupted) (hf : a'.forged = false → a.forged = false)
    (hsub : ∀ f ∈ a.forgeries, f ∈ a'.forgeries) : InvW D w s a' :=
  { h with
    corrupted := by rw [hcor]; exact h.corrupted
    log_spend := by rw [hlog, hcor]; exact h.log_spend
    log_receipt := by rw [hlog, hcor]; exact h.log_receipt
    log_refund := by rw [hlog, hcor]; exact h.log_refund
    presented_auth := fun hf' => by rw [hcor]; exact h.presented_auth (hf hf')
    session_auth := fun hf' => by rw [hcor]; exact h.session_auth (hf hf')
    session_payload_auth := fun he' => by
      rw [hcor]; exact h.session_payload_auth fun f hf' => he' f (hsub f hf')
    update_auth := fun hf' => by rw [hcor]; exact h.update_auth (hf hf') }

private theorem invW_verified {D : Deployment I M R} {w : ℕ} {s : StateW M R Nf T}
    {a : AStateW I K M R Nf T} (h : InvW D w s a) (x : Issued I (MsgW M R Nf T) T) (ok : Bool) :
    InvW D w s (a.verified x ok) :=
  invW_congr_auth h (Auth.State.log_verified a x ok) (Auth.State.corrupted_verified a x ok)
    (fun hf => (Auth.State.of_forged_verified_eq_false hf).1)
    (fun f hf => by
      unfold Auth.State.verified
      split_ifs
      · exact List.mem_append_left _ hf
      · exact hf)

private theorem runWith_issueW_bind {auth : AuthScheme I K P (MsgW M R Nf T) T} {α : Type}
    {i : I} {v : MsgW M R Nf T} {f : T → ProbOracleComp (AuthSpecW I K M R Nf T) α}
    {a : AStateW I K M R Nf T} {z : α × AStateW I K M R Nf T} :
    z ∈ (ProbOracleComp.runWith (Auth.step auth) (issueW i v >>= f) a).support ↔
      ∃ t, Auth.Issues auth a ⟨i, v, t⟩ ∧
        z ∈ (ProbOracleComp.runWith (Auth.step auth) (f t) (a.issued ⟨i, v, t⟩)).support := by
  simp only [issueW, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
    PMF.mem_support_bind_iff]
  constructor
  · rintro ⟨⟨t, b⟩, hb, hz⟩
    obtain ⟨ht, hb'⟩ := Auth.mem_support_step_issue.mp hb
    dsimp only at ht hb' hz
    subst hb'
    exact ⟨t, ht, hz⟩
  · rintro ⟨t, ht, hz⟩
    exact ⟨(t, a.issued ⟨i, v, t⟩), Auth.mem_support_step_issue.mpr ⟨ht, rfl⟩, hz⟩

private theorem runWith_verifyW_bind {auth : AuthScheme I K P (MsgW M R Nf T) T} {α : Type}
    {i : I} {v : MsgW M R Nf T} {t : T} {f : Bool → ProbOracleComp (AuthSpecW I K M R Nf T) α}
    {a : AStateW I K M R Nf T} {z : α × AStateW I K M R Nf T} :
    z ∈ (ProbOracleComp.runWith (Auth.step auth) (verifyW i v t >>= f) a).support ↔
      ∃ ok, Auth.Verdict auth a ⟨i, v, t⟩ ok ∧
        z ∈ (ProbOracleComp.runWith (Auth.step auth) (f ok)
          (a.verified ⟨i, v, t⟩ ok)).support := by
  simp only [verifyW, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
    PMF.mem_support_bind_iff]
  constructor
  · rintro ⟨⟨ok, b⟩, hb, hz⟩
    obtain ⟨hok, hb'⟩ := Auth.mem_support_step_verify.mp hb
    dsimp only at hok hb' hz
    subst hb'
    exact ⟨ok, hok, hz⟩
  · rintro ⟨ok, hok, hz⟩
    exact ⟨(ok, a.verified ⟨i, v, t⟩ ok), Auth.mem_support_step_verify.mpr ⟨hok, rfl⟩, hz⟩

private theorem nodup_map_append_w {α γ : Type} {f : α → γ} {l : List α} {x : α}
    (h : (l.map f).Nodup) (hx : ∀ y ∈ l, f y ≠ f x) : ((l ++ [x]).map f).Nodup := by
  rw [List.map_append, List.map_singleton]
  refine List.Nodup.append h (List.nodup_singleton _) fun b hb hb' => ?_
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hb
  exact hx y hy (List.mem_singleton.mp hb')

private theorem invW_step_present {D : Deployment I M R} {w : ℕ}
    {auth : AuthScheme I K P (MsgW M R Nf T) T} {o : R} {p : SpendParamsW M R} {ctx : T} {nf : Nf}
    {immediate : Bool} {s : StateW M R Nf T} {a : AStateW I K M R Nf T} (h : InvW D w s a)
    {resp : Option T} {s' : StateW M R Nf T} {a' : AStateW I K M R Nf T}
    (hz : ((resp, s'), a') ∈
      (ProbOracleComp.runWith (Auth.step auth)
        (handlerW D w (.present o p ctx nf immediate) s) a).support) :
    InvW D w s' a' := by
  simp only [handlerW] at hz
  split_ifs at hz with hc
  · rw [runWith_verifyW_bind] at hz
    obtain ⟨ok, hok, hz⟩ := hz
    cases ok with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, ProbOracleComp.runWith_pure,
        PMF.mem_support_pure_iff, Prod.mk.injEq, Auth.State.verified_false] at hz
      obtain ⟨⟨_, rfl⟩, rfl⟩ := hz; exact h
    | true =>
      simp only [↓reduceIte, runWith_issueW_bind, ProbOracleComp.runWith_pure,
        PMF.mem_support_pure_iff, Prod.mk.injEq] at hz
      obtain ⟨rt, -, ⟨_, rfl⟩, rfl⟩ := hz
      have h1 := invW_verified h ⟨D.keyOf o, .spend p, ctx⟩ true
      let pr : PresentationW M R Nf T := ⟨o, ⟨⟨p, ctx, nf⟩, rt⟩⟩
      have hnd_pr : ((s.presented ++ [pr]).map fun q =>
          (q.receipt.spent.params.moderator, q.receipt.spent.nf)).Nodup :=
        nodup_map_append_w h.presented_nodup fun q hq heq => by
          simp only [Prod.mk.injEq, pr] at heq
          exact hc.2.2.1 ⟨q, hq, heq.1, heq.2⟩
      have hcap0 := D.capOkW_defaultRefundW hc.2.2.2
      have hupd_mem : ∀ u ∈ (D.presentW s pr immediate).updates,
          u ∈ s.updates ∨ u = ⟨pr, D.defaultRefundW p, false⟩ := fun u hu => by
        unfold Deployment.presentW at hu; dsimp only at hu
        split_ifs at hu
        · rcases List.mem_append.mp hu with hu | hu
          · exact Or.inl hu
          · exact Or.inr (List.mem_singleton.mp hu)
        · exact Or.inl hu
      have hpr_not_mem : pr ∉ s.presented := fun hmem =>
        hc.2.2.1 ⟨pr, hmem, rfl, rfl⟩
      refine
        { corrupted := by simpa [Deployment.presentW] using h1.corrupted
          log_spend := fun x hx hk q hv => by
            simp only [Auth.State.log_issued, Auth.State.corrupted_issued, List.mem_append,
              List.mem_singleton] at hx hk
            rcases hx with hx | rfl
            · exact h1.log_spend x hx hk q hv
            · cases hv
          log_receipt := fun x hx hk y hv => by
            simp only [Auth.State.log_issued, Auth.State.corrupted_issued, List.mem_append,
              List.mem_singleton] at hx hk
            rcases hx with hx | rfl
            · obtain ⟨q, hq, hrest⟩ := h1.log_receipt x hx hk y hv
              exact ⟨q, List.mem_append_left _ hq, hrest⟩
            · cases hv; exact ⟨pr, List.mem_append_right _ (List.mem_singleton_self _), rfl, rfl⟩
          log_refund := fun x hx hk amt y hv => by
            simp only [Auth.State.log_issued, Auth.State.corrupted_issued, List.mem_append,
              List.mem_singleton] at hx hk
            rcases hx with hx | rfl
            · exact h1.log_refund x hx hk amt y hv
            · cases hv
          challenge_origin := h.challenge_origin
          presented_nodup := hnd_pr
          presented_spend_lt := fun q hq => by
            rcases List.mem_append.mp hq with hq | hq
            · exact h.presented_spend_lt q hq
            · rw [List.mem_singleton.mp hq]; exact hc.2.2.2
          presented_origin := fun hf q hq => by
            rcases List.mem_append.mp hq with hq | hq
            · exact h.presented_origin hf q hq
            · rw [List.mem_singleton.mp hq]; exact hc.2.1 hf
          presented_moderator := fun q hq => by
            rcases List.mem_append.mp hq with hq | hq
            · exact h.presented_moderator q hq
            · rw [List.mem_singleton.mp hq]; exact hc.1
          session_origin := h.session_origin
          session_issued := h.session_issued
          session_nonce := h.session_nonce
          grant_count := h.grant_count
          update_presented := fun u hu => by
            rcases hupd_mem u hu with hu | rfl
            · exact List.mem_append_left _ (h.update_presented u hu)
            · exact List.mem_append_right _ (List.mem_singleton_self _)
          update_cap := fun u hu => by
            rcases hupd_mem u hu with hu | rfl
            · exact h.update_cap u hu
            · exact hcap0
          update_default := fun u hu hbr => by
            rcases hupd_mem u hu with hu | rfl
            · exact h.update_default u hu hbr
            · rfl
          update_nodup := by
            unfold Deployment.presentW; dsimp only; split_ifs
            · exact nodup_map_append_w h.update_nodup fun v hv heq => by
                have hveq : v.presentation = pr := (Prod.mk.inj heq).1
                exact hpr_not_mem (hveq ▸ h.update_presented v hv)
            · exact h.update_nodup
          update_one := fun hf => by
            unfold Deployment.presentW; dsimp only; split_ifs
            · exact nodup_map_append_w (h.update_one hf) fun v hv heq => by
                have hveq : v.presentation = pr := heq
                exact hpr_not_mem (hveq ▸ h.update_presented v hv)
            · exact h.update_one hf
          presented_auth := fun hf q hq hk => by
            simp only [Auth.State.forged_issued, Auth.State.corrupted_issued] at hf hk
            rcases List.mem_append.mp hq with hq | hq
            · exact h1.presented_auth hf q hq hk
            · obtain rfl := List.mem_singleton.mp hq
              have hmem := Auth.State.mem_log_of_forged_verified_eq_false hf hk
              exact h1.log_spend ⟨D.keyOf o, .spend p, ctx⟩ hmem hk p rfl
          session_auth := fun hf q hq hk => by
            simp only [Auth.State.forged_issued, Auth.State.corrupted_issued] at hf hk
            obtain ⟨q', hq', hrest⟩ := h1.session_auth hf q hq hk
            exact ⟨q', List.mem_append_left _ hq', hrest⟩
          session_payload_auth := fun he q hq hk => by
            simp only [Auth.State.corrupted_issued, Auth.State.forgeries_issued] at he hk
            obtain ⟨q', hq', hrest⟩ := h1.session_payload_auth he q hq hk
            exact ⟨q', List.mem_append_left _ hq', hrest⟩
          update_auth := fun hf u hu hbr hk => by
            simp only [Auth.State.forged_issued, Auth.State.corrupted_issued] at hf hk
            rcases hupd_mem u hu with hu | rfl
            · exact h1.update_auth hf u hu hbr hk
            · cases hbr }
  · simp only [ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hz
    obtain ⟨⟨_, rfl⟩, rfl⟩ := hz; exact h

private theorem invW_step_deliver {D : Deployment I M R} {w : ℕ}
    {auth : AuthScheme I K P (MsgW M R Nf T) T} {r : R} {x : ReceiptW M R Nf T}
    {s : StateW M R Nf T} {a : AStateW I K M R Nf T} (h : InvW D w s a)
    {resp : Bool} {s' : StateW M R Nf T} {a' : AStateW I K M R Nf T}
    (hz : ((resp, s'), a') ∈
      (ProbOracleComp.runWith (Auth.step auth) (handlerW D w (.deliver r x) s) a).support) :
    InvW D w s' a' := by
  simp only [handlerW] at hz
  split_ifs at hz with hc
  · rw [runWith_verifyW_bind] at hz
    obtain ⟨ok, -, hz⟩ := hz
    cases ok with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, ProbOracleComp.runWith_pure,
        PMF.mem_support_pure_iff, Prod.mk.injEq, Auth.State.verified_false] at hz
      obtain ⟨⟨_, rfl⟩, rfl⟩ := hz; exact h
    | true =>
      simp only [↓reduceIte, ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff,
        Prod.mk.injEq] at hz
      obtain ⟨⟨_, rfl⟩, rfl⟩ := hz
      have h1 := invW_verified h ⟨D.keyOf r, .receipt x.spent, x.tag⟩ true
      refine { h1 with
        session_origin := fun hf q hq => by
          rcases List.mem_append.mp hq with hq | hq
          · exact h.session_origin hf q hq
          · rw [List.mem_singleton.mp hq]; exact hc.1 hf
        session_issued := fun hf q hq => by
          rcases List.mem_append.mp hq with hq | hq
          · exact h.session_issued hf q hq
          · rw [List.mem_singleton.mp hq]; exact (hc.2 hf).1
        session_nonce := fun hf =>
          nodup_map_append_w (h.session_nonce hf) fun q hq heq => by
            simp only [Prod.mk.injEq] at heq
            exact (hc.2 hf).2 ⟨q, hq, heq.1, heq.2⟩
        grant_count := fun r' x' => by
          refine (h.grant_count r' x').trans ?_
          simp only [StateW.sessionCount, StateW.addSession, List.count_append]
          omega
        session_auth := fun hf q hq hk => by
          rcases List.mem_append.mp hq with hq | hq
          · exact h1.session_auth hf q hq hk
          · obtain rfl := List.mem_singleton.mp hq
            have hmem := Auth.State.mem_log_of_forged_verified_eq_false hf hk
            exact h1.log_receipt ⟨D.keyOf r, .receipt x.spent, x.tag⟩ hmem hk x.spent rfl
        session_payload_auth := fun he q hq hk => by
          rcases List.mem_append.mp hq with hq | hq
          · exact h1.session_payload_auth he q hq hk
          · obtain rfl := List.mem_singleton.mp hq
            have hcor : D.keyOf r ∉ a.corrupted := by
              simpa [Auth.State.corrupted_verified] using hk
            have he0 : (a.verified ⟨D.keyOf r, .receipt x.spent, x.tag⟩ true).eufForged = false :=
              Auth.State.eufForged_eq_false_iff.mpr he
            have ⟨y, hy, hyk, hyv⟩ :=
              (Auth.State.of_eufForged_verified_eq_false he0).2 rfl hcor
            obtain ⟨pr, hpr, hpk, hprx⟩ := h.log_receipt y hy (hyk.symm ▸ hcor) x.spent hyv
            exact ⟨pr, hpr, hpk.trans hyk, by rw [hprx]⟩ }
  · simp only [ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hz
    obtain ⟨⟨_, rfl⟩, rfl⟩ := hz; exact h

private theorem invW_step_finalize {D : Deployment I M R} {w : ℕ}
    {auth : AuthScheme I K P (MsgW M R Nf T) T} {x : ReceiptW M R Nf T} {refund : Option (U32 × T)}
    {s : StateW M R Nf T} {a : AStateW I K M R Nf T} (h : InvW D w s a)
    {resp : Option U32} {s' : StateW M R Nf T} {a' : AStateW I K M R Nf T}
    (hz : ((resp, s'), a') ∈
      (ProbOracleComp.runWith (Auth.step auth) (handlerW D w (.finalize x refund) s) a).support) :
    InvW D w s' a' := by
  have happly : ∀ (a₁ : AStateW I K M R Nf T) (h₁ : InvW D w s a₁) (u : UpdateW M R Nf T),
      u.presentation ∈ s.presented →
      Deployment.CapOkW w u.amount u.presentation.receipt.spent.params →
      (u.byRP = false → u.amount = D.defaultRefundW u.presentation.receipt.spent.params) →
      (a₁.forged = false → u.byRP = true → D.keyOf u.presentation.origin ∉ a₁.corrupted →
        ∃ g ∈ s.grants, D.keyOf g.rp = D.keyOf u.presentation.origin ∧
          g.receipt = u.presentation.receipt ∧ g.amount = u.amount) →
      InvW D w (D.applyUpdateW s u).2 a₁ := by
    intro a₁ h₁ u hpr hcap hdef hauth
    unfold Deployment.applyUpdateW; split_ifs with hdup hone
    · exact h₁
    · exact h₁
    · refine { h₁ with
        update_presented := fun v hv => by
          rcases List.mem_append.mp hv with hv | hv
          · exact h₁.update_presented v hv
          · rw [List.mem_singleton.mp hv]; exact hpr
        update_cap := fun v hv => by
          rcases List.mem_append.mp hv with hv | hv
          · exact h₁.update_cap v hv
          · rw [List.mem_singleton.mp hv]; exact hcap
        update_default := fun v hv hbr => by
          rcases List.mem_append.mp hv with hv | hv
          · exact h₁.update_default v hv hbr
          · rw [List.mem_singleton.mp hv] at hbr ⊢; exact hdef hbr
        update_nodup := nodup_map_append_w h₁.update_nodup fun v hv heq =>
          hdup ⟨v, hv, (Prod.mk.inj heq).1, (Prod.mk.inj heq).2⟩
        update_one := fun hf => nodup_map_append_w (h₁.update_one hf) fun v hv heq =>
          hone ⟨hf, v, hv, heq⟩
        update_auth := fun hf v hv hbr hk => by
          rcases List.mem_append.mp hv with hv | hv
          · exact h₁.update_auth hf v hv hbr hk
          · rw [List.mem_singleton.mp hv] at hbr hk ⊢; exact hauth hf hbr hk }
  simp only [handlerW] at hz
  cases hpr : s.presentationOf x with
  | none =>
    simp only [hpr, ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hz
    obtain ⟨⟨_, rfl⟩, rfl⟩ := hz; exact h
  | some pr =>
    obtain ⟨hmem, hrEq⟩ := StateW.of_presentationOf_eq_some hpr
    rcases refund with _ | ⟨amount, t⟩
    · simp only [hpr, ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hz
      obtain ⟨hpair, rfl⟩ := hz
      have hs' : s' = (D.applyUpdateW s ⟨pr, D.defaultRefundW x.spent.params, false⟩).2 :=
        congrArg Prod.snd hpair
      rw [hs']
      have hsp := h.presented_spend_lt pr hmem
      rw [hrEq] at hsp
      exact happly a' h ⟨pr, D.defaultRefundW x.spent.params, false⟩ hmem
        (by rw [hrEq]; exact D.capOkW_defaultRefundW hsp)
        (fun _ => by rw [hrEq]) (fun _ hb => by cases hb)
    · simp only [hpr] at hz
      split_ifs at hz with hcap
      · rw [runWith_verifyW_bind] at hz
        obtain ⟨ok, -, hz⟩ := hz
        cases ok with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, ProbOracleComp.runWith_pure,
            PMF.mem_support_pure_iff, Prod.mk.injEq, Auth.State.verified_false] at hz
          obtain ⟨⟨_, rfl⟩, rfl⟩ := hz; exact h
        | true =>
          simp only [↓reduceIte, ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff,
            Prod.mk.injEq] at hz
          obtain ⟨hpair, rfl⟩ := hz
          have hs' : s' = (D.applyUpdateW s ⟨pr, amount, true⟩).2 := congrArg Prod.snd hpair
          rw [hs']
          have h1 := invW_verified h ⟨D.keyOf pr.origin, .refund amount x, t⟩ true
          exact happly _ h1 ⟨pr, amount, true⟩ hmem (by rwa [hrEq]) (fun hb => by cases hb)
            fun hf _ hk => by
              have hmemLog := Auth.State.mem_log_of_forged_verified_eq_false hf hk
              obtain ⟨g, hg, hk', hr', hamt, _⟩ :=
                h1.log_refund ⟨D.keyOf pr.origin, .refund amount x, t⟩ hmemLog hk amount x rfl
              exact ⟨g, hg, hk', hr'.trans hrEq.symm, hamt⟩
      · simp only [ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hz
        obtain ⟨⟨_, rfl⟩, rfl⟩ := hz; exact h

omit [DecidableEq I] in
/-- `InvW` holds on the initial empty `StateW` and fresh `Auth.State`. -/
theorem InvW.init (D : Deployment I M R) (w : ℕ) (keys : I → K) :
    InvW D w (StateW.init : StateW M R Nf T) (Auth.State.init keys) := by
  constructor <;> simp [StateW.init, StateW.grantCount, StateW.sessionCount]

/-- Recording a verification result in `Auth.State` preserves `InvW`. -/
theorem InvW.verified {D : Deployment I M R} {w : ℕ} {s : StateW M R Nf T}
    {a : AStateW I K M R Nf T} (h : InvW D w s a) (x : Issued I (MsgW M R Nf T) T) (ok : Bool) :
    InvW D w s (a.verified x ok) :=
  invW_verified h x ok

omit [DecidableEq I] in
/-- Corrupting a Relying Party `r` in both `StateW` and `Auth.State` preserves `InvW`. -/
theorem InvW.corrupt {D : Deployment I M R} {w : ℕ} {s : StateW M R Nf T}
    {a : AStateW I K M R Nf T} (h : InvW D w s a) (r : R) :
    InvW D w (s.addCorrupted r) (a.corrupt (D.keyOf r)) :=
  { h with
    corrupted := fun r' hr' => by
      rcases List.mem_cons.mp hr' with rfl | hr'
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (h.corrupted r' hr')
    log_spend := fun y hy hk => h.log_spend y hy fun hk' => hk (List.mem_cons_of_mem _ hk')
    log_receipt := fun y hy hk => h.log_receipt y hy fun hk' => hk (List.mem_cons_of_mem _ hk')
    log_refund := fun y hy hk => h.log_refund y hy fun hk' => hk (List.mem_cons_of_mem _ hk')
    presented_auth := fun hf pr hpr hk =>
      h.presented_auth hf pr hpr fun hk' => hk (List.mem_cons_of_mem _ hk')
    session_auth := fun hf q hq hk =>
      h.session_auth hf q hq fun hk' => hk (List.mem_cons_of_mem _ hk')
    session_payload_auth := fun he q hq hk =>
      h.session_payload_auth he q hq fun hk' => hk (List.mem_cons_of_mem _ hk')
    update_auth := fun hf u hu hbr hk =>
      h.update_auth hf u hu hbr fun hk' => hk (List.mem_cons_of_mem _ hk') }

omit [DecidableEq I] in
/-- Appending a verified update `u` preserves `InvW`. -/
theorem InvW.addUpdate {D : Deployment I M R} {w : ℕ} {s : StateW M R Nf T}
    {a : AStateW I K M R Nf T} (h : InvW D w s a) {u : UpdateW M R Nf T}
    (hpr : u.presentation ∈ s.presented)
    (hcap : Deployment.CapOkW w u.amount u.presentation.receipt.spent.params)
    (hdef : u.byRP = false → u.amount = D.defaultRefundW u.presentation.receipt.spent.params)
    (hdup : ∀ v ∈ s.updates, (v.presentation, v.amount) ≠ (u.presentation, u.amount))
    (hone : D.fixes.oneUpdate = true → ∀ v ∈ s.updates, v.presentation ≠ u.presentation)
    (hauth : a.forged = false → u.byRP = true → D.keyOf u.presentation.origin ∉ a.corrupted →
      ∃ g ∈ s.grants, D.keyOf g.rp = D.keyOf u.presentation.origin ∧
        g.receipt = u.presentation.receipt ∧ g.amount = u.amount) :
    InvW D w (s.addUpdate u) a :=
  { h with
    update_presented := fun v hv => by
      rcases List.mem_append.mp hv with hv | hv
      · exact h.update_presented v hv
      · obtain rfl := List.mem_singleton.mp hv; exact hpr
    update_cap := fun v hv => by
      rcases List.mem_append.mp hv with hv | hv
      · exact h.update_cap v hv
      · obtain rfl := List.mem_singleton.mp hv; exact hcap
    update_default := fun v hv hbr => by
      rcases List.mem_append.mp hv with hv | hv
      · exact h.update_default v hv hbr
      · obtain rfl := List.mem_singleton.mp hv; exact hdef hbr
    update_nodup := nodup_map_append_w h.update_nodup hdup
    update_one := fun hf => nodup_map_append_w (h.update_one hf) (hone hf)
    update_auth := fun hf v hv hbr hk => by
      rcases List.mem_append.mp hv with hv | hv
      · exact h.update_auth hf v hv hbr hk
      · obtain rfl := List.mem_singleton.mp hv; exact hauth hf hbr hk }

/-- Every single-query execution of `handlerW` against `Auth.step` preserves `InvW`. -/
theorem invW_step {D : Deployment I M R} {w : ℕ} {auth : AuthScheme I K P (MsgW M R Nf T) T}
    {q : QueryW M R Nf T} {s : StateW M R Nf T} {a : AStateW I K M R Nf T} (h : InvW D w s a)
    {resp : q.Resp K} {s' : StateW M R Nf T} {a' : AStateW I K M R Nf T}
    (hz : ((resp, s'), a') ∈
      (ProbOracleComp.runWith (Auth.step auth) (handlerW D w q s) a).support) :
    InvW D w s' a' := by
  cases q with
  | challenge r spend maxTopUp =>
    simp only [handlerW, runWith_issueW_bind, ProbOracleComp.runWith_pure,
      PMF.mem_support_pure_iff, Prod.mk.injEq] at hz
    obtain ⟨t, -, ⟨_, rfl⟩, rfl⟩ := hz
    refine { h with
      log_spend := fun x hx hk q hv => by
        simp only [Auth.State.log_issued, Auth.State.corrupted_issued, List.mem_append,
          List.mem_singleton] at hx hk
        rcases hx with hx | rfl
        · obtain ⟨c, hc, hrest⟩ := h.log_spend x hx hk q hv
          exact ⟨c, List.mem_append_left _ hc, hrest⟩
        · cases hv; exact ⟨⟨r, D.nextParamsW s r spend maxTopUp, t⟩,
            List.mem_append_right _ (List.mem_singleton_self _), rfl, rfl, rfl⟩
      log_receipt := fun x hx hk y hv => by
        simp only [Auth.State.log_issued, Auth.State.corrupted_issued, List.mem_append,
          List.mem_singleton] at hx hk
        rcases hx with hx | rfl
        · exact h.log_receipt x hx hk y hv
        · cases hv
      log_refund := fun x hx hk amt y hv => by
        simp only [Auth.State.log_issued, Auth.State.corrupted_issued, List.mem_append,
          List.mem_singleton] at hx hk
        rcases hx with hx | rfl
        · exact h.log_refund x hx hk amt y hv
        · cases hv
      challenge_origin := fun hf c hc => by
        rcases List.mem_append.mp hc with hc | hc
        · exact h.challenge_origin hf c hc
        · rw [List.mem_singleton.mp hc]; simp [Deployment.nextParamsW, hf]
      session_issued := fun hf q hq => by
        obtain ⟨c, hc, hrest⟩ := h.session_issued hf q hq
        exact ⟨c, List.mem_append_left _ hc, hrest⟩
      presented_auth := fun hf pr hpr hk => by
        simp only [Auth.State.forged_issued, Auth.State.corrupted_issued] at hf hk
        obtain ⟨c, hc, hrest⟩ := h.presented_auth hf pr hpr hk
        exact ⟨c, List.mem_append_left _ hc, hrest⟩
      session_auth := fun hf q hq hk => by
        simp only [Auth.State.forged_issued, Auth.State.corrupted_issued] at hf hk
        exact h.session_auth hf q hq hk
      session_payload_auth := fun he q hq hk => by
        simp only [Auth.State.forgeries_issued, Auth.State.corrupted_issued] at he hk
        exact h.session_payload_auth he q hq hk
      update_auth := fun hf u hu hbr hk => by
        simp only [Auth.State.forged_issued, Auth.State.corrupted_issued] at hf hk
        exact h.update_auth hf u hu hbr hk }
  | present => exact invW_step_present h hz
  | deliver => exact invW_step_deliver h hz
  | authorize r x amount =>
    simp only [handlerW] at hz
    split_ifs at hz with hok
    · simp only [runWith_issueW_bind, ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff,
        Prod.mk.injEq] at hz
      obtain ⟨t, -, ⟨_, rfl⟩, rfl⟩ := hz
      refine { h with
        log_spend := fun y hy hk q hv => by
          simp only [Auth.State.log_issued, Auth.State.corrupted_issued, List.mem_append,
            List.mem_singleton] at hy hk
          rcases hy with hy | rfl
          · exact h.log_spend y hy hk q hv
          · cases hv
        log_receipt := fun y hy hk z hv => by
          simp only [Auth.State.log_issued, Auth.State.corrupted_issued, List.mem_append,
            List.mem_singleton] at hy hk
          rcases hy with hy | rfl
          · exact h.log_receipt y hy hk z hv
          · cases hv
        log_refund := fun y hy hk amt z hv => by
          simp only [Auth.State.log_issued, Auth.State.corrupted_issued, List.mem_append,
            List.mem_singleton] at hy hk
          rcases hy with hy | rfl
          · obtain ⟨g, hg, hrest⟩ := h.log_refund y hy hk amt z hv
            exact ⟨g, List.mem_append_left _ hg, hrest⟩
          · cases hv; exact ⟨⟨r, x, amount, t⟩,
              List.mem_append_right _ (List.mem_singleton_self _), rfl, rfl, rfl, rfl⟩
        grant_count := fun r' x' => by
          simp only [StateW.grantCount, StateW.addGrant, List.countP_append, List.countP_cons,
            List.countP_nil]
          split_ifs with heq
          · obtain ⟨rfl, rfl⟩ := of_decide_eq_true heq; exact hok
          · simpa [StateW.grantCount, StateW.sessionCount, StateW.addGrant] using
              h.grant_count r' x'
        presented_auth := fun hf pr hpr hk => by
          simp only [Auth.State.forged_issued, Auth.State.corrupted_issued] at hf hk
          exact h.presented_auth hf pr hpr hk
        session_auth := fun hf q hq hk => by
          simp only [Auth.State.forged_issued, Auth.State.corrupted_issued] at hf hk
          exact h.session_auth hf q hq hk
        session_payload_auth := fun he q hq hk => by
          simp only [Auth.State.forgeries_issued, Auth.State.corrupted_issued] at he hk
          exact h.session_payload_auth he q hq hk
        update_auth := fun hf u hu hbr hk => by
          simp only [Auth.State.forged_issued, Auth.State.corrupted_issued] at hf hk
          obtain ⟨g, hg, hrest⟩ := h.update_auth hf u hu hbr hk
          exact ⟨g, List.mem_append_left _ hg, hrest⟩ }
    · simp only [ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hz
      obtain ⟨⟨_, rfl⟩, rfl⟩ := hz; exact h
  | finalize => exact invW_step_finalize h hz
  | corrupt r =>
    simp only [handlerW, revealW, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
      ProbOracleComp.runWith_pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff,
      Prod.mk.injEq] at hz
    obtain ⟨⟨_, b⟩, hb, ⟨_, rfl⟩, rfl⟩ := hz
    have hbeq := Auth.mem_support_step_corrupt.mp hb
    cases hbeq
    exact h.corrupt r
  | forge r v =>
    simp only [handlerW] at hz
    split_ifs at hz with hcor
    · simp only [runWith_issueW_bind, ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff,
        Prod.mk.injEq] at hz
      obtain ⟨t, -, ⟨_, rfl⟩, rfl⟩ := hz
      exact { h with
        log_spend := fun y hy hk q hv => by
          simp only [Auth.State.log_issued, Auth.State.corrupted_issued, List.mem_append,
            List.mem_singleton] at hy hk
          rcases hy with hy | rfl
          · exact h.log_spend y hy hk q hv
          · exact absurd (h.corrupted r hcor) hk
        log_receipt := fun y hy hk z hv => by
          simp only [Auth.State.log_issued, Auth.State.corrupted_issued, List.mem_append,
            List.mem_singleton] at hy hk
          rcases hy with hy | rfl
          · exact h.log_receipt y hy hk z hv
          · exact absurd (h.corrupted r hcor) hk
        log_refund := fun y hy hk amt z hv => by
          simp only [Auth.State.log_issued, Auth.State.corrupted_issued, List.mem_append,
            List.mem_singleton] at hy hk
          rcases hy with hy | rfl
          · exact h.log_refund y hy hk amt z hv
          · exact absurd (h.corrupted r hcor) hk
        presented_auth := fun hf pr hpr hk => by
          simp only [Auth.State.forged_issued, Auth.State.corrupted_issued] at hf hk
          exact h.presented_auth hf pr hpr hk
        session_auth := fun hf q hq hk => by
          simp only [Auth.State.forged_issued, Auth.State.corrupted_issued] at hf hk
          exact h.session_auth hf q hq hk
        session_payload_auth := fun he q hq hk => by
          simp only [Auth.State.forgeries_issued, Auth.State.corrupted_issued] at he hk
          exact h.session_payload_auth he q hq hk
        update_auth := fun hf u hu hbr hk => by
          simp only [Auth.State.forged_issued, Auth.State.corrupted_issued] at hf hk
          exact h.update_auth hf u hu hbr hk }
    · simp only [ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hz
      obtain ⟨⟨_, rfl⟩, rfl⟩ := hz; exact h

/-- `InvW` holds on every reachable final state of `expW`. -/
theorem invW_of_mem_support (D : Deployment I M R) (w : ℕ)
    (auth : AuthScheme I K P (MsgW M R Nf T) T) (A : AdversaryW K P M R Nf T β) :
    ∀ z ∈ (Auth.law auth (D.reductionW w A)).support, InvW D w z.1.2 z.2 :=
  law_invariantW D w auth (InvW D w) (InvW.init D w)
    (fun _ _ _ h _ _ _ hz => invW_step h hz) A

/-! ### Security predicates and headline theorems for parameterized-width Moderation -/

/-- Nullifier reuse in `StateW`. -/
def NullifierReuseW (s : StateW M R Nf T) : Prop :=
  ¬(s.presented.map fun pr => (pr.receipt.spent.params.moderator, pr.receipt.spent.nf)).Nodup

instance (s : StateW M R Nf T) : Decidable (NullifierReuseW s) := inferInstanceAs (Decidable (¬_))

/-- Unbacked presentation in `StateW`. -/
def UnbackedPresentationW (D : Deployment I M R) (s : StateW M R Nf T)
    (a : AStateW I K M R Nf T) : Prop :=
  ∃ pr ∈ s.presented, D.keyOf pr.origin ∉ a.corrupted ∧
    ¬∃ c ∈ s.challenges, D.keyOf c.rp = D.keyOf pr.origin ∧
      c.params = pr.receipt.spent.params ∧ c.ctx = pr.receipt.spent.ctx

instance (D : Deployment I M R) (s : StateW M R Nf T) (a : AStateW I K M R Nf T) :
    Decidable (UnbackedPresentationW D s a) :=
  inferInstanceAs (Decidable (∃ pr ∈ s.presented, _))

/-- Tag-exact unbacked session in `StateW`. -/
def UnbackedSessionW (D : Deployment I M R) (s : StateW M R Nf T)
    (a : AStateW I K M R Nf T) : Prop :=
  ∃ q ∈ s.sessions, D.keyOf q.rp ∉ a.corrupted ∧
    ¬∃ pr ∈ s.presented, D.keyOf pr.origin = D.keyOf q.rp ∧ pr.receipt = q.receipt

instance (D : Deployment I M R) (s : StateW M R Nf T) (a : AStateW I K M R Nf T) :
    Decidable (UnbackedSessionW D s a) :=
  inferInstanceAs (Decidable (∃ q ∈ s.sessions, _))

/-- Payload-level unbacked session in `StateW`. -/
def UnbackedSessionPayloadW (D : Deployment I M R) (s : StateW M R Nf T)
    (a : AStateW I K M R Nf T) : Prop :=
  ∃ q ∈ s.sessions, D.keyOf q.rp ∉ a.corrupted ∧
    ¬∃ pr ∈ s.presented, D.keyOf pr.origin = D.keyOf q.rp ∧ pr.receipt.spent = q.receipt.spent

instance (D : Deployment I M R) (s : StateW M R Nf T) (a : AStateW I K M R Nf T) :
    Decidable (UnbackedSessionPayloadW D s a) :=
  inferInstanceAs (Decidable (∃ q ∈ s.sessions, _))

/-- Receipt replay at one RP in `StateW`. -/
def ReceiptReuseW (s : StateW M R Nf T) : Prop :=
  ¬(s.sessions.map fun q => (q.rp, q.receipt.spent)).Nodup

instance (s : StateW M R Nf T) : Decidable (ReceiptReuseW s) := inferInstanceAs (Decidable (¬_))

/-- Cross-RP receipt sharing in `StateW`. -/
def SharedReceiptW (D : Deployment I M R) (s : StateW M R Nf T)
    (a : AStateW I K M R Nf T) : Prop :=
  ∃ q ∈ s.sessions, ∃ q' ∈ s.sessions, q.rp ≠ q'.rp ∧ q.receipt.spent = q'.receipt.spent ∧
    D.keyOf q.rp ∉ a.corrupted ∧ D.keyOf q'.rp ∉ a.corrupted

instance (D : Deployment I M R) (s : StateW M R Nf T) (a : AStateW I K M R Nf T) :
    Decidable (SharedReceiptW D s a) :=
  inferInstanceAs (Decidable (∃ q ∈ s.sessions, _))

/-- Excess refund above all same-key RP grants in `StateW`. -/
def ExcessRefundW (D : Deployment I M R) (s : StateW M R Nf T)
    (a : AStateW I K M R Nf T) : Prop :=
  ∃ pr ∈ s.presented, D.keyOf pr.origin ∉ a.corrupted ∧ 0 < s.credited pr ∧
    ∀ g ∈ s.grants, D.keyOf g.rp = D.keyOf pr.origin → g.receipt = pr.receipt →
      g.amount.val < s.credited pr

instance (D : Deployment I M R) (s : StateW M R Nf T) (a : AStateW I K M R Nf T) :
    Decidable (ExcessRefundW D s a) :=
  inferInstanceAs (Decidable (∃ pr ∈ s.presented, _))

/-- Unbacked RP-initiated update in `StateW`. -/
def UnbackedUpdateW (D : Deployment I M R) (s : StateW M R Nf T)
    (a : AStateW I K M R Nf T) : Prop :=
  ∃ u ∈ s.updates, u.byRP = true ∧ D.keyOf u.presentation.origin ∉ a.corrupted ∧
    ¬∃ g ∈ s.grants, D.keyOf g.rp = D.keyOf u.presentation.origin ∧
      g.receipt = u.presentation.receipt ∧ g.amount = u.amount

instance (D : Deployment I M R) (s : StateW M R Nf T) (a : AStateW I K M R Nf T) :
    Decidable (UnbackedUpdateW D s a) :=
  inferInstanceAs (Decidable (∃ u ∈ s.updates, _))

/-- Refund-cap or `w`-bit range violation in `StateW`. -/
def RefundCapViolationW (w : ℕ) (s : StateW M R Nf T) : Prop :=
  ∃ u ∈ s.updates, u.presentation ∉ s.presented ∨
    ¬Deployment.CapOkW w u.amount u.presentation.receipt.spent.params

instance (w : ℕ) (s : StateW M R Nf T) : Decidable (RefundCapViolationW w s) :=
  inferInstanceAs (Decidable (∃ u ∈ s.updates, _))

/-- Total refund conservation violation in `StateW`. -/
def RefundConservationViolationW (s : StateW M R Nf T) : Prop :=
  (s.presented.map fun pr => pr.receipt.spent.params.spend.val +
      pr.receipt.spent.params.maxTopUp.val).sum <
    (s.updates.map fun u => u.amount.val).sum

instance (s : StateW M R Nf T) : Decidable (RefundConservationViolationW s) :=
  inferInstanceAs (Decidable (_ < _))

/-- No-top-up refund conservation violation in `StateW`. -/
def RefundConservationNoTopUpViolationW (s : StateW M R Nf T) : Prop :=
  s.NoTopUp ∧ (s.presented.map fun pr => pr.receipt.spent.params.spend.val).sum <
    (s.updates.map fun u => u.amount.val).sum

instance (s : StateW M R Nf T) : Decidable (RefundConservationNoTopUpViolationW s) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- **`S5` (parameterized balance width `w`, `U32` wire amounts):** no Moderator accepts a
nullifier twice (probability `0`). -/
theorem S5_wide_eq_zero (D : Deployment I M R) (w : ℕ)
    (auth : AuthScheme I K P (MsgW M R Nf T) T) (A : AdversaryW K P M R Nf T β) :
    Pr[expW D w auth (fun s _ => decide (NullifierReuseW s)) A] = 0 :=
  Auth.pr_exp_eq_zero fun z hz =>
    decide_eq_false (not_not.mpr (invW_of_mem_support D w auth A z hz).presented_nodup)

/-- **Spend-context authenticity (parameterized balance width `w`, `U32` wire amounts).** -/
theorem spend_context_wide_le (D : Deployment I M R) (w : ℕ)
    (auth : AuthScheme I K P (MsgW M R Nf T) T) (A : AdversaryW K P M R Nf T β) :
    Pr[expW D w auth (fun s a => decide (UnbackedPresentationW D s a)) A] ≤
      auth.ufAdv (D.reductionW w A) :=
  Auth.pr_exp_mono fun z hz hbad => by
    by_contra hf
    obtain ⟨pr, hpr, hk, hno⟩ := of_decide_eq_true hbad
    exact hno ((invW_of_mem_support D w auth A z hz).presented_auth (Bool.eq_false_iff.mpr hf)
      pr hpr hk)

/-- **`S7` (tag-exact receipt authenticity, parameterized balance width `w`, `U32` wire amounts).**
-/
theorem S7_wide_le (D : Deployment I M R) (w : ℕ)
    (auth : AuthScheme I K P (MsgW M R Nf T) T) (A : AdversaryW K P M R Nf T β) :
    Pr[expW D w auth (fun s a => decide (UnbackedSessionW D s a)) A] ≤
      auth.ufAdv (D.reductionW w A) :=
  Auth.pr_exp_mono fun z hz hbad => by
    by_contra hf
    obtain ⟨q, hq, hk, hno⟩ := of_decide_eq_true hbad
    exact hno ((invW_of_mem_support D w auth A z hz).session_auth (Bool.eq_false_iff.mpr hf)
      q hq hk)

/-- **`S7` payload-level receipt authenticity (parameterized balance width `w`, `U32` wire
amounts).** -/
theorem S7_payload_wide_le (D : Deployment I M R) (w : ℕ)
    (auth : AuthScheme I K P (MsgW M R Nf T) T) (A : AdversaryW K P M R Nf T β) :
    Pr[expW D w auth (fun s a => decide (UnbackedSessionPayloadW D s a)) A] ≤
      auth.eufAdv (D.reductionW w A) :=
  Auth.pr_exp_mono fun z hz hbad => by
    by_contra hf
    obtain ⟨q, hq, hk, hno⟩ := of_decide_eq_true hbad
    have he := Auth.State.eufForged_eq_false_iff.mp (Bool.eq_false_iff.mpr hf)
    exact hno ((invW_of_mem_support D w auth A z hz).session_payload_auth he q hq hk)

/-- **`S8` (receipt single-use under `FIX_SPEND_NONCE`, parameterized balance width `w`, `U32`
wire amounts):** probability `0`. -/
theorem S8_wide_eq_zero (D : Deployment I M R) (w : ℕ) (hsn : D.fixes.spendNonce = true)
    (auth : AuthScheme I K P (MsgW M R Nf T) T) (A : AdversaryW K P M R Nf T β) :
    Pr[expW D w auth (fun s _ => decide (ReceiptReuseW s)) A] = 0 :=
  Auth.pr_exp_eq_zero fun z hz => by
    refine decide_eq_false (not_not.mpr ?_)
    have hnd := (invW_of_mem_support D w auth A z hz).session_nonce hsn
    have hproj : (z.1.2.sessions.map fun q => (q.rp, q.receipt.spent.params.nonce)) =
        (z.1.2.sessions.map fun q => (q.rp, q.receipt.spent)).map
          fun p => (p.1, p.2.params.nonce) := by
      simp [List.map_map, Function.comp_def]
    rw [hproj] at hnd
    exact List.Nodup.of_map _ hnd

/-- **`S9` under `FIX_ORIGIN` (parameterized balance width `w`, `U32` wire amounts):** probability
`0`. -/
theorem S9_wide_eq_zero (D : Deployment I M R) (w : ℕ) (ho : D.fixes.origin = true)
    (auth : AuthScheme I K P (MsgW M R Nf T) T) (A : AdversaryW K P M R Nf T β) :
    Pr[expW D w auth (fun s a => decide (SharedReceiptW D s a)) A] = 0 :=
  Auth.pr_exp_eq_zero fun z hz => by
    refine decide_eq_false fun hsh => ?_
    obtain ⟨q, hq, q', hq', hne, hsp, -, -⟩ := hsh
    have hinv := invW_of_mem_support D w auth A z hz
    have h1 := hinv.session_origin ho q hq
    have h2 := hinv.session_origin ho q' hq'
    rw [hsp] at h1
    exact hne (Option.some.inj (h1.symm.trans h2))

/-- **`S9` under injective `keyOf` (parameterized balance width `w`, `U32` wire amounts).** -/
theorem S9_wide_le (D : Deployment I M R) (w : ℕ) (hinj : Function.Injective D.keyOf)
    (auth : AuthScheme I K P (MsgW M R Nf T) T) (A : AdversaryW K P M R Nf T β) :
    Pr[expW D w auth (fun s a => decide (SharedReceiptW D s a)) A] ≤
      auth.ufAdv (D.reductionW w A) :=
  Auth.pr_exp_mono fun z hz hbad => by
    by_contra hf
    have hf' := Bool.eq_false_iff.mpr hf
    obtain ⟨q, hq, q', hq', hne, hsp, hk, hk'⟩ := of_decide_eq_true hbad
    have hinv := invW_of_mem_support D w auth A z hz
    obtain ⟨pr, hpr, hpk, hprq⟩ := hinv.session_auth hf' q hq hk
    obtain ⟨pr', hpr', hpk', hprq'⟩ := hinv.session_auth hf' q' hq' hk'
    have hmod : pr.receipt.spent.params.moderator = pr'.receipt.spent.params.moderator := by
      rw [hprq, hprq', hsp]
    have hnf : pr.receipt.spent.nf = pr'.receipt.spent.nf := by
      rw [hprq, hprq', hsp]
    have hpreq : pr = pr' := by
      have hnd := hinv.presented_nodup
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hpr
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hpr'
      have hij : i = j := by
        rw [List.nodup_iff_injective_getElem] at hnd
        exact Fin.val_eq_of_eq (hnd (a₁ := ⟨i, by simpa using hi⟩) (a₂ := ⟨j, by simpa using hj⟩)
          (by simp [hmod, hnf]))
      subst hij; rfl
    exact hne (hinj (hpk.symm.trans (hpreq ▸ hpk')))

/-- **`S10` under `FIX_ZERO_DEFAULT` and `FIX_ONE_UPDATE` (parameterized balance width `w`, `U32`
wire amounts).** -/
theorem S10_wide_le (D : Deployment I M R) (w : ℕ) (hzd : D.fixes.zeroDefault = true)
    (hou : D.fixes.oneUpdate = true) (auth : AuthScheme I K P (MsgW M R Nf T) T)
    (A : AdversaryW K P M R Nf T β) :
    Pr[expW D w auth (fun s a => decide (ExcessRefundW D s a)) A] ≤
      auth.ufAdv (D.reductionW w A) :=
  Auth.pr_exp_mono fun z hz hbad => by
    by_contra hf
    have hf' := Bool.eq_false_iff.mpr hf
    obtain ⟨pr, hpr, hk, hpos, hall⟩ := of_decide_eq_true hbad
    have hinv := invW_of_mem_support D w auth A z hz
    have hfilt : ∀ u ∈ z.1.2.updates.filter (fun u => decide (u.presentation = pr)),
        ∀ v ∈ z.1.2.updates.filter (fun u => decide (u.presentation = pr)), u = v := by
      intro u hu v hv
      have hu' := List.mem_filter.mp hu
      have hv' := List.mem_filter.mp hv
      have hnd := hinv.update_one hou
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu'.1
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hv'.1
      have hij : i = j := by
        rw [List.nodup_iff_injective_getElem] at hnd
        exact Fin.val_eq_of_eq (hnd (a₁ := ⟨i, by simpa using hi⟩) (a₂ := ⟨j, by simpa using hj⟩)
          (by simp [of_decide_eq_true hu'.2, of_decide_eq_true hv'.2]))
      subst hij; rfl
    cases hfl : z.1.2.updates.filter (fun u => decide (u.presentation = pr)) with
    | nil => simp [StateW.credited, hfl] at hpos
    | cons u rest =>
      have hrest : rest = [] := by
        cases rest with
        | nil => rfl
        | cons v _ =>
          have huv := hfilt u (by simp [hfl]) v (by simp [hfl])
          have hnd : (z.1.2.updates.filter fun u => decide (u.presentation = pr)).Nodup :=
            (List.Nodup.of_map _ (hinv.update_one hou)).filter _
          rw [hfl, List.nodup_cons] at hnd
          exact absurd (huv ▸ List.mem_cons_self) hnd.1
      subst hrest
      have hu : u ∈ z.1.2.updates ∧ u.presentation = pr := by
        have hm := List.mem_filter.mp
          (show u ∈ z.1.2.updates.filter (fun u => decide (u.presentation = pr)) by rw [hfl]; simp)
        exact ⟨hm.1, of_decide_eq_true hm.2⟩
      have hcr : z.1.2.credited pr = u.amount.val := by simp [StateW.credited, hfl]
      cases hbr : u.byRP with
      | false =>
        have hd := hinv.update_default u hu.1 hbr
        simp only [Deployment.defaultRefundW, hzd, ↓reduceIte] at hd
        rw [hcr, hd] at hpos; simp at hpos
      | true =>
        obtain ⟨g, hg, hgk, hgr, hga⟩ := hinv.update_auth hf' u hu.1 hbr (hu.2 ▸ hk)
        have hlt := hall g hg (hu.2 ▸ hgk) (hu.2 ▸ hgr)
        rw [hcr, hga] at hlt; exact Nat.lt_irrefl _ hlt

/-- **`S10b` (refund-context authenticity, parameterized balance width `w`, `U32` wire amounts).**
-/
theorem S10b_wide_le (D : Deployment I M R) (w : ℕ)
    (auth : AuthScheme I K P (MsgW M R Nf T) T) (A : AdversaryW K P M R Nf T β) :
    Pr[expW D w auth (fun s a => decide (UnbackedUpdateW D s a)) A] ≤
      auth.ufAdv (D.reductionW w A) :=
  Auth.pr_exp_mono fun z hz hbad => by
    by_contra hf
    obtain ⟨u, hu, hbr, hk, hno⟩ := of_decide_eq_true hbad
    exact hno ((invW_of_mem_support D w auth A z hz).update_auth (Bool.eq_false_iff.mpr hf)
      u hu hbr hk)

/-- **Refund-cap and `w`-bit range safety (`CapOkW w`):** every recorded update is for an accepted
presentation and satisfies `amount ≤ spend + maxTopUp` and `amount < 2 ^ w` (probability `0`). -/
theorem refund_cap_wide_eq_zero (D : Deployment I M R) (w : ℕ)
    (auth : AuthScheme I K P (MsgW M R Nf T) T) (A : AdversaryW K P M R Nf T β) :
    Pr[expW D w auth (fun s _ => decide (RefundCapViolationW w s)) A] = 0 :=
  Auth.pr_exp_eq_zero fun z hz => by
    refine decide_eq_false fun hbad => ?_
    obtain ⟨u, hu, hno | hnc⟩ := hbad
    · exact hno ((invW_of_mem_support D w auth A z hz).update_presented u hu)
    · exact hnc ((invW_of_mem_support D w auth A z hz).update_cap u hu)

private theorem sum_map_le_of_nodup_map_w {α γ : Type} {f : α → γ} {wt : α → ℕ} {B : γ → ℕ} :
    ∀ {l : List α} {m : List γ}, (l.map f).Nodup →
      (∀ x ∈ l, f x ∈ m) → (∀ x ∈ l, wt x ≤ B (f x)) → (l.map wt).sum ≤ (m.map B).sum
  | [], _, _, _, _ => by simp
  | x :: l, m, hnd, hmem, hle => by
    rw [List.map_cons, List.nodup_cons] at hnd
    obtain ⟨m₁, m₂, rfl⟩ := List.append_of_mem (hmem x List.mem_cons_self)
    have hrec : (l.map wt).sum ≤ ((m₁ ++ m₂).map B).sum :=
      sum_map_le_of_nodup_map_w hnd.2 (fun y hy => by
        have hne : f y ≠ f x := fun heq => hnd.1 (heq ▸ List.mem_map_of_mem hy)
        rcases List.mem_append.mp (hmem y (List.mem_cons_of_mem _ hy)) with h₁ | h₂
        · exact List.mem_append_left _ h₁
        · rcases List.mem_cons.mp h₂ with h₂ | h₂
          · exact absurd h₂ hne
          · exact List.mem_append_right _ h₂)
        (fun y hy => hle y (List.mem_cons_of_mem _ hy))
    have hx := hle x List.mem_cons_self
    simp only [List.map_cons, List.sum_cons, List.map_append, List.sum_append] at hrec ⊢
    omega

/-- **Refund conservation under `FIX_ONE_UPDATE` (parameterized balance width `w`, `U32` wire
amounts):** total refunds never exceed `∑ (spend + maxTopUp)` (probability `0`). -/
theorem refund_conservation_wide_eq_zero (D : Deployment I M R) (w : ℕ)
    (hou : D.fixes.oneUpdate = true) (auth : AuthScheme I K P (MsgW M R Nf T) T)
    (A : AdversaryW K P M R Nf T β) :
    Pr[expW D w auth (fun s _ => decide (RefundConservationViolationW s)) A] = 0 :=
  Auth.pr_exp_eq_zero fun z hz => by
    refine decide_eq_false (Nat.not_lt.mpr ?_)
    have hinv := invW_of_mem_support D w auth A z hz
    exact sum_map_le_of_nodup_map_w (hinv.update_one hou) hinv.update_presented
      fun u hu => (hinv.update_cap u hu).1

/-- **No-top-up refund conservation under `FIX_ONE_UPDATE` (parameterized balance width `w`, `U32`
wire amounts):** when every accepted presentation has `maxTopUp = 0`, total refunds never exceed
`∑ spend` (probability `0`). -/
theorem refund_conservation_noTopUp_wide_eq_zero (D : Deployment I M R) (w : ℕ)
    (hou : D.fixes.oneUpdate = true) (auth : AuthScheme I K P (MsgW M R Nf T) T)
    (A : AdversaryW K P M R Nf T β) :
    Pr[expW D w auth (fun s _ => decide (RefundConservationNoTopUpViolationW s)) A] = 0 :=
  Auth.pr_exp_eq_zero fun z hz => by
    refine decide_eq_false fun ⟨hnt, hlt⟩ => Nat.not_lt.mpr ?_ hlt
    have hinv := invW_of_mem_support D w auth A z hz
    exact sum_map_le_of_nodup_map_w (hinv.update_one hou) hinv.update_presented fun u hu => by
      have hcap := (hinv.update_cap u hu).1
      have hzero := hnt u.presentation (hinv.update_presented u hu)
      simp only [hzero, Fin.val_zero, Nat.add_zero] at hcap
      exact hcap

end ProtocolW

/-! ### Direct injective bridge from `MsgW` to `Deploy.WireMsg` (4-octet `U32` amounts) -/

namespace WireCodec

variable {M R Nf T : Type} (c : WireCodec M R Nf T)

/-- Pack serialized `SpendParamsW` (with 4-octet `U32` amounts) together with `ctx` into a `Field`.
-/
def encSpendCtxW (p : SpendParamsW M R) (ctx : T) : Field :=
  ⟨Deploy.i2osp 4 p.spend.val ++
    (Deploy.i2osp 4 p.maxTopUp.val ++
      (lp (c.encMod p.moderator) ++
        (lp (c.encOptOrigin p.origin) ++
          (lp (encodeOptNonce p.nonce) ++ lp (c.encTag ctx))))), by
    have hm := c.encMod_len p.moderator
    have ho := c.length_encOptOrigin_le p.origin
    have hn := length_encodeOptNonce_le p.nonce
    have ht := c.encTag_len ctx
    simp only [List.length_append, length_i2osp, length_lp]
    omega⟩

/-- `encSpendCtxW` is at most `36048` octets. -/
theorem length_encSpendCtxW_le (p : SpendParamsW M R) (ctx : T) :
    (c.encSpendCtxW p ctx).val.length ≤ 36048 := by
  have hm := c.encMod_len p.moderator
  have ho := c.length_encOptOrigin_le p.origin
  have hn := length_encodeOptNonce_le p.nonce
  have ht := c.encTag_len ctx
  simp only [encSpendCtxW, List.length_append, length_i2osp, length_lp]
  omega

/-- `encSpendCtxW` uniquely determines both `p` and `ctx`. -/
theorem encSpendCtxW_inj {p p' : SpendParamsW M R} {ctx ctx' : T}
    (h : c.encSpendCtxW p ctx = c.encSpendCtxW p' ctx') : p = p' ∧ ctx = ctx' := by
  have hv := congrArg Subtype.val h
  dsimp only [encSpendCtxW] at hv
  obtain ⟨hs, h₁⟩ := amount_append_inj hv
  obtain ⟨ht, h₂⟩ := amount_append_inj h₁
  obtain ⟨hm, h₃⟩ := lp_append_inj h₂
  obtain ⟨ho, h₄⟩ := lp_append_inj h₃
  obtain ⟨hn, h₅⟩ := lp_append_inj h₄
  have hctx := c.encTag_injective (lp_inj h₅)
  cases p; cases p'
  simp only [SpendParamsW.mk.injEq]
  exact ⟨⟨c.encMod_injective hm, hs, ht, c.encOptOrigin_injective ho,
    encodeOptNonce_injective hn⟩, hctx⟩

/-- Pack a `ReceiptW` into a single `Field` for `Deploy.WireMsg.refund`. -/
def encReceiptW (x : ReceiptW M R Nf T) : Field :=
  ⟨lp (c.encSpendCtxW x.spent.params x.spent.ctx) ++
    (lp (c.encNf x.spent.nf) ++ lp (c.encTag x.tag)), by
    have hsc := c.length_encSpendCtxW_le x.spent.params x.spent.ctx
    have hnf := c.encNf_len x.spent.nf
    have ht := c.encTag_len x.tag
    simp only [List.length_append, length_lp]
    omega⟩

/-- `encReceiptW` is injective. -/
theorem encReceiptW_injective : Function.Injective c.encReceiptW := by
  rintro ⟨⟨p, ctx, nf⟩, tag⟩ ⟨⟨p', ctx', nf'⟩, tag'⟩ h
  have hv := congrArg Subtype.val h
  dsimp only [encReceiptW] at hv
  obtain ⟨hsc, h₁⟩ := lp_append_inj hv
  obtain ⟨hnf, h₂⟩ := lp_append_inj h₁
  obtain ⟨rfl, rfl⟩ := c.encSpendCtxW_inj hsc
  rw [c.encNf_injective hnf, c.encTag_injective (lp_inj h₂)]

/-- Map `MsgW` (4-octet `U32` amounts) directly into the untouched `Deploy.WireMsg`. -/
def toWireW : MsgW M R Nf T → WireMsg
  | .spend p => .spend p.spend p.maxTopUp (c.encMod p.moderator)
      (c.encOptOrigin p.origin) (encodeOptNonce p.nonce)
  | .receipt x => .receipt (c.encSpendCtxW x.params x.ctx) (c.encNf x.nf)
  | .refund amount x => .refund amount (c.encReceiptW x)

/-- `toWireW` preserves protocol roles. -/
theorem toWireW_role (m : MsgW M R Nf T) : (c.toWireW m).role = m.role := by
  cases m <;> rfl

/-- `toWireW` is injective across all 4-octet `U32` wire amounts. -/
theorem toWireW_injective : Function.Injective c.toWireW := by
  intro a b h
  cases a with
  | spend p =>
    cases b with
    | spend p' =>
      simp only [toWireW, WireMsg.spend.injEq] at h
      obtain ⟨hs, ht, hm, ho, hn⟩ := h
      cases p; cases p'
      simp only [MsgW.spend.injEq, SpendParamsW.mk.injEq]
      exact ⟨c.encMod_injective hm, hs, ht, c.encOptOrigin_injective ho,
        encodeOptNonce_injective hn⟩
    | receipt _ => simp [toWireW] at h
    | refund _ _ => simp [toWireW] at h
  | receipt x =>
    cases b with
    | spend _ => simp [toWireW] at h
    | receipt x' =>
      simp only [toWireW, WireMsg.receipt.injEq] at h
      obtain ⟨hsc, hnf⟩ := h
      obtain ⟨hp, hc⟩ := c.encSpendCtxW_inj hsc
      cases x; cases x'
      simp only [MsgW.receipt.injEq, SpentW.mk.injEq]
      exact ⟨hp, hc, c.encNf_injective hnf⟩
    | refund _ _ => simp [toWireW] at h
  | refund amt x =>
    cases b with
    | spend _ => simp [toWireW] at h
    | receipt _ => simp [toWireW] at h
    | refund amt' x' =>
      simp only [toWireW, WireMsg.refund.injEq] at h
      obtain ⟨rfl, hx⟩ := h
      rw [c.encReceiptW_injective hx]

/-- `Deploy.taggedEnc ∘ c.toWireW` is unconditionally injective across all `U32` wire amounts. -/
theorem taggedEnc_comp_toWireW_injective : Function.Injective (Deploy.taggedEnc ∘ c.toWireW) :=
  Deploy.taggedEnc_injective.comp c.toWireW_injective

end WireCodec

/-! ### Specialization to `w = 16` (preserving untouched `Moderation.Msg`) -/

/-- Widen existing 16-bit `SpendParams` into 4-octet `SpendParamsW`. -/
def SpendParams.toWide {M R : Type} (p : SpendParams M R) : SpendParamsW M R where
  moderator := p.moderator
  spend := u16ToU32 p.spend
  maxTopUp := u16ToU32 p.maxTopUp
  origin := p.origin
  nonce := p.nonce

/-- Widen existing 16-bit `Spent` into `SpentW`. -/
def Spent.toWide {M R Nf T : Type} (x : Spent M R Nf T) : SpentW M R Nf T where
  params := x.params.toWide
  ctx := x.ctx
  nf := x.nf

/-- Widen existing 16-bit `Receipt` into `ReceiptW`. -/
def Receipt.toWide {M R Nf T : Type} (x : Receipt M R Nf T) : ReceiptW M R Nf T where
  spent := x.spent.toWide
  tag := x.tag

/-- Widen existing untouched 16-bit `Moderation.Msg` into `MsgW`. -/
def Msg.toWide {M R Nf T : Type} : Msg M R Nf T → MsgW M R Nf T
  | .spend p => .spend p.toWide
  | .receipt x => .receipt x.toWide
  | .refund amt x => .refund (u16ToU32 amt) x.toWide

/-- `Msg.toWide` preserves protocol roles. -/
theorem Msg.toWide_role {M R Nf T : Type} (m : Msg M R Nf T) : m.toWide.role = m.role := by
  cases m <;> rfl

/-- `Msg.toWide` is injective. -/
theorem Msg.toWide_injective {M R Nf T : Type} :
    Function.Injective (Msg.toWide (M := M) (R := R) (Nf := Nf) (T := T)) := by
  intro a b h
  cases a with
  | spend p =>
    cases b with
    | spend p' =>
      cases p; cases p'
      simp only [Msg.toWide, SpendParams.toWide, MsgW.spend.injEq, SpendParamsW.mk.injEq] at h
      obtain ⟨rfl, hs, ht, rfl, rfl⟩ := h
      rw [u16ToU32_injective hs, u16ToU32_injective ht]
    | receipt _ | refund _ _ => simp [Msg.toWide] at h
  | receipt x =>
    cases b with
    | receipt x' =>
      rcases x with ⟨⟨m, s, t, o, n⟩, ctx, nf⟩
      rcases x' with ⟨⟨m', s', t', o', n'⟩, ctx', nf'⟩
      simp only [Msg.toWide, Spent.toWide, SpendParams.toWide, MsgW.receipt.injEq,
        SpentW.mk.injEq, SpendParamsW.mk.injEq] at h
      obtain ⟨⟨rfl, hs, ht, rfl, rfl⟩, rfl, rfl⟩ := h
      rw [u16ToU32_injective hs, u16ToU32_injective ht]
    | spend _ | refund _ _ => simp [Msg.toWide] at h
  | refund amt x =>
    cases b with
    | refund amt' x' =>
      rcases x with ⟨⟨⟨m, s, t, o, n⟩, ctx, nf⟩, tag⟩
      rcases x' with ⟨⟨⟨m', s', t', o', n'⟩, ctx', nf'⟩, tag'⟩
      simp only [Msg.toWide, Receipt.toWide, Spent.toWide, SpendParams.toWide, MsgW.refund.injEq,
        ReceiptW.mk.injEq, SpentW.mk.injEq, SpendParamsW.mk.injEq] at h
      obtain ⟨ha, ⟨⟨rfl, hs, ht, rfl, rfl⟩, rfl, rfl⟩, rfl⟩ := h
      rw [u16ToU32_injective ha, u16ToU32_injective hs, u16ToU32_injective ht]
    | spend _ | receipt _ => simp [Msg.toWide] at h

/-- At `w = 16`, `Deployment.CapOk` on `U16` amounts coincides identically with `Deployment.CapOkW
16` on the widened `U32` wire amounts. -/
theorem CapOk_iff_CapOkW_16 {M R : Type} (amount : U16) (p : SpendParams M R) :
    Deployment.CapOk amount p ↔ Deployment.CapOkW 16 (u16ToU32 amount) p.toWide := by
  simp only [Deployment.CapOk, Deployment.CapOkW, SpendParams.toWide, val_u16ToU32]
  exact ⟨fun h => ⟨h, amount.isLt⟩, fun h => h.1⟩

/-- Widening `Moderation.Msg` via `Msg.toWide` and applying `toWireW` reproduces the untouched
`WireCodec.toWire` byte-for-byte. -/
theorem WireCodec.toWireW_toWide_eq_toWire {M R Nf T : Type} (c : WireCodec M R Nf T)
    (m : Msg M R Nf T) : c.toWireW m.toWide = c.toWire m := by
  cases m <;> rfl

end MoleSpec.Moderation
