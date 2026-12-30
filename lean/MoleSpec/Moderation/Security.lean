module

public import MoleSpec.Moderation.Invariant

/-!
# The moderation protocol: security theorems

Each theorem here names something that must not happen, as a predicate of what the honest
parties remember at the end of a run, and bounds the probability that an adversary makes it
happen. The adversary plays every Client, schedules every request, chooses the amounts of the
challenges and the refunds that Relying Parties decide, and corrupts Relying Parties.

There are two kinds of bound. Where the honest parties' own bookkeeping excludes the event, the
probability is zero, for every authenticator. Where the event needs an honest party to accept a
value that was not issued, the probability is at most the unforgeability advantage (strong
`ufAdv`, or existential `eufAdv` for payload-level receipt statements), against the authenticator
in use, of the reduction that plays the protocol (`Deployment.reduction`). A key that a corrupted
Relying Party holds is excluded from every statement that relies on it: with shared keys,
corrupting one Relying Party corrupts all that share its key.

## Shared-key vs. exact-origin and `sum` vs. `max` accounting

The base authenticity and refund predicates (`spend_context_game`, `S7_game`, `S10_game`,
`S10b_game`) attribute actions to *some Relying Party sharing the key index* (`D.keyOf`). Under
`FIX_ORIGIN` or per-Relying-Party keys (`Function.Injective D.keyOf`), the `*_exact_game`
variants upgrade attribution to the exact Relying Party. Similarly, `State.credited` sums the
distinct update amounts recorded for a presentation (which relies on `Deployment.applyUpdate`'s
unconditional `(presentation, amount)` idempotency, ignores duplication of the change balance
`c - s`, and over-approximates single-nullifier VOLE-ACT/EC-ACT updates), while
`State.maxCredited` takes the maximum update amount (matching single-nullifier ACT updates, where
a Client can spend only one update per presentation) and `multiple_updates_game` directly tracks
whether any presentation received more than one update.

* `S5_game_eq_zero`: a Moderator never accepts a nullifier twice. Probability `0`.
* `spend_context_game_le`, `spend_context_exact_game_le`: a Moderator accepts a presentation only
  for a challenge of a Relying Party sharing its key (or of `pr.origin` itself under origin
  binding). At most `ufAdv`.
* `S7_game_le`, `S7_exact_game_le`: *tag-exact* receipt authenticity (`pr.receipt = q.receipt`)
  for a presentation sharing `q.rp`'s key (or with `pr.origin = q.rp` under origin binding). At
  most `ufAdv`.
* `S7_payload_game_le`: *payload-level* receipt authenticity (`pr.receipt.spent = q.receipt.spent`,
  allowing a different receipt tag). At most `eufAdv`.
* `S8_game_eq_zero`: under `FIX_SPEND_NONCE`, a Relying Party never opens two sessions on the same
  `spent` receipt payload `(q.rp, q.receipt.spent)`. Probability `0`.
* `S8_nullifier_game_le`: under `FIX_SPEND_NONCE`, a Relying Party with an uncorrupted key never
  opens two sessions carrying the same nullifier `(q.rp, q.receipt.spent.nf)`. At most `eufAdv`.
* `S9_game_le`, `S9_game_eq_zero`: under `FIX_ORIGIN` (probability `0`), or with a key for each
  Relying Party (at most `ufAdv`), two Relying Parties do not open sessions on one receipt.
* `S10_game_le`: under `FIX_ZERO_DEFAULT` and `FIX_ONE_UPDATE`, the refund credited for a
  presentation is `0` or at most *some* grant of a Relying Party sharing its key (so `0` when
  *every* grant for that receipt from any Relying Party sharing its key is zero, or none exists).
  At most `ufAdv`.
* `S10_game_nonce_le`: the same under `FIX_ZERO_DEFAULT` and `FIX_SPEND_NONCE`, with origin
  binding (`FIX_ORIGIN` or injective `keyOf`), relying on `Deployment.applyUpdate`'s
  `(presentation, amount)` idempotency. At most `ufAdv`.
* `S10_exact_game_le`: exact-origin version of `S10` under `FIX_ZERO_DEFAULT`, origin binding, and
  either `FIX_ONE_UPDATE` or `FIX_SPEND_NONCE`. At most `ufAdv`.
* `strict_revocation_game_le`, `max_revocation_game_le`: under `FIX_ZERO_DEFAULT`,
  `FIX_SPEND_NONCE`, and origin binding, both `State.credited` and `State.maxCredited` are at most
  *every* grant by `pr.origin` for `pr.receipt` (so a zero grant enforces revocation). At most
  `ufAdv`.
* `S10b_game_le`, `S10b_exact_game_le`: a Moderator makes an update on a refund context only for a
  refund granted by a Relying Party sharing its key (or by `pr.origin` itself under origin
  binding). At most `ufAdv`.
* `multiple_updates_game_eq_zero`: under `FIX_ONE_UPDATE`, no presentation receives more than one
  update. Probability `0`.
* `refund_cap_game_eq_zero`: every update is for an accepted presentation and satisfies
  `amount.val ≤ spend.val + maxTopUp.val` (`Deployment.CapOk`). Probability `0`.
* `credited_cap_game_eq_zero`, `refund_conservation_game_eq_zero`,
  `refund_conservation_noTopUp_game_eq_zero`: under `FIX_ONE_UPDATE`, each presentation's credited
  refund is at most `spend + maxTopUp` (and fits in 16 bits, `Inv.credited_lt_of_oneUpdate`), the
  sum of all refunds is at most `∑ (spend + maxTopUp)`, and when every accepted presentation has
  `maxTopUp = 0` (`State.NoTopUp`), at most `∑ spend`. Probability `0`.
* `mod_refund_conservation_game_eq_zero`, `mod_refund_conservation_noTopUp_game_eq_zero`: the same
  conservation bounds restricted to a single Moderator `m : M`. Probability `0`.
* `credited_cap_nonce_game_le`: under `FIX_ZERO_DEFAULT`, `FIX_SPEND_NONCE`, and origin binding,
  the sum of refunds credited to each presentation under an uncorrupted key stays within
  `spend + maxTopUp` (relying on `(presentation, amount)` idempotency). At most `ufAdv`.

`MoleSpec.Moderation.Necessity` proves sharpness counterexamples for these hypotheses.
-/

@[expose] public section

namespace MoleSpec.Moderation

open Cslib Cslib.Crypto Cslib.Probability

variable {I K P M R Nf T β : Type} [DecidableEq M] [DecidableEq R] [DecidableEq Nf]
  [DecidableEq T]

/-! ### Credit accounting and 16-bit balance updates -/

/-- The sum of the refund amounts of all updates recorded for a presentation `pr`.

Two caveats govern this additive metric when `FIX_ONE_UPDATE` is off:
1. `Deployment.applyUpdate` unconditionally deduplicates identical `(presentation, amount)`
   pairs, so replaying the same refund amount is counted once, and `credited` does not count
   duplication of the change balance `c - s` when two distinct updates (such as `0` and `2`) are
   recorded.
2. In single-nullifier credential schemes such as VOLE-ACT and EC-ACT, a presentation commits to
   one next-credential nullifier, so the Client can spend at most one update per presentation and
   obtains `State.maxCredited`, not `State.credited`. Thus `credited` over-approximates
   single-nullifier ACT updates; under `FIX_ONE_UPDATE`, the two coincide
   (`Inv.maxCredited_eq_credited_of_oneUpdate`). -/
def State.credited (s : State M R Nf T) (pr : Presentation M R Nf T) : ℕ :=
  ((s.updates.filter fun u => decide (u.presentation = pr)).map fun u => u.amount.val).sum

/-- The largest refund amount among the updates recorded for a presentation `pr` (`0` if none).
This matches single-nullifier credential schemes (VOLE-ACT, EC-ACT), where issuing multiple
updates for one presentation lets the Client pick the largest refund rather than summing them. -/
def State.maxCredited (s : State M R Nf T) (pr : Presentation M R Nf T) : ℕ :=
  ((s.updates.filter fun u => decide (u.presentation = pr)).map fun u => u.amount.val).foldr max 0

private theorem foldr_max_le_sum : ∀ l : List ℕ, l.foldr max 0 ≤ l.sum
  | [] => by simp
  | x :: xs => by
    have ih := foldr_max_le_sum xs
    simp only [List.foldr_cons, List.sum_cons]
    omega

private theorem foldr_max_le {c : ℕ} : ∀ {l : List ℕ}, (∀ x ∈ l, x ≤ c) → l.foldr max 0 ≤ c
  | [], _ => Nat.zero_le c
  | x :: xs, h => by
    have hx := h x List.mem_cons_self
    have ih := foldr_max_le fun y hy => h y (List.mem_cons_of_mem _ hy)
    simp only [List.foldr_cons]
    omega

private theorem sum_map_add {α : Type} (f g : α → ℕ) :
    ∀ l : List α, (l.map fun x => f x + g x).sum = (l.map f).sum + (l.map g).sum
  | [] => by simp
  | x :: xs => by
    have ih := sum_map_add f g xs
    simp only [List.map_cons, List.sum_cons]
    omega

/-- The maximum credited refund for a presentation never exceeds the sum of its updates. -/
theorem State.maxCredited_le_credited (s : State M R Nf T) (pr : Presentation M R Nf T) :
    s.maxCredited pr ≤ s.credited pr :=
  foldr_max_le_sum _

/-- Even when `FIX_ONE_UPDATE` is off, `State.maxCredited` always fits in 16 bits. -/
theorem State.maxCredited_lt (s : State M R Nf T) (pr : Presentation M R Nf T) :
    s.maxCredited pr < 2 ^ 16 := by
  have hle : s.maxCredited pr ≤ 2 ^ 16 - 1 := by
    refine foldr_max_le fun e he => ?_
    obtain ⟨u, -, rfl⟩ := List.mem_map.mp he
    have := u.amount.isLt
    omega
  omega

/-- Every accepted presentation in `s` forbids net top-ups (`maxTopUp = 0`). -/
def State.NoTopUp (s : State M R Nf T) : Prop :=
  ∀ pr ∈ s.presented, pr.receipt.spent.params.maxTopUp = 0

instance (s : State M R Nf T) : Decidable s.NoTopUp :=
  inferInstanceAs (Decidable (∀ pr ∈ s.presented, _))

/-- Every accepted presentation at Moderator `m` forbids net top-ups (`maxTopUp = 0`). -/
def State.ModNoTopUp (s : State M R Nf T) (m : M) : Prop :=
  ∀ pr ∈ s.presented, pr.receipt.spent.params.moderator = m →
    pr.receipt.spent.params.maxTopUp = 0

instance (s : State M R Nf T) (m : M) : Decidable (s.ModNoTopUp m) :=
  inferInstanceAs (Decidable (∀ pr ∈ s.presented, _))

/-- Total refund amount recorded across all updates at Moderator `m`. -/
def State.modRefunded (s : State M R Nf T) (m : M) : ℕ :=
  ((s.updates.filter fun u => decide (u.presentation.receipt.spent.params.moderator = m)).map
    fun u => u.amount.val).sum

/-- Total spend amount across all accepted presentations at Moderator `m`. -/
def State.modSpent (s : State M R Nf T) (m : M) : ℕ :=
  ((s.presented.filter fun pr => decide (pr.receipt.spent.params.moderator = m)).map
    fun pr => pr.receipt.spent.params.spend.val).sum

/-- Total `maxTopUp` allowance across all accepted presentations at Moderator `m`. -/
def State.modTopUp (s : State M R Nf T) (m : M) : ℕ :=
  ((s.presented.filter fun pr => decide (pr.receipt.spent.params.moderator = m)).map
    fun pr => pr.receipt.spent.params.maxTopUp.val).sum

omit [DecidableEq M] [DecidableEq R] in
/-- **A capped refund respects 16-bit balance headroom.** Whenever a balance `c` covers the spend
of `p`, has headroom `c.val + p.maxTopUp.val < 2 ^ 16` for the net top-up, and `amount` passes
`Deployment.CapOk` (`amount.val ≤ p.spend.val + p.maxTopUp.val`), the 16-bit update
`c.update p.spend.val amount.val` succeeds and leaves a balance at most
`c.val + p.maxTopUp.val`. -/
theorem Deployment.CapOk.exists_update_le {amount : U16} {p : SpendParams M R}
    (hcap : Deployment.CapOk amount p) {c : U16} (hc : p.spend ≤ c)
    (hhead : c.val + p.maxTopUp.val < 2 ^ 16) :
    ∃ c' : U16, c.update p.spend.val amount.val = some c' ∧
      c'.val ≤ c.val + p.maxTopUp.val := by
  have hs : p.spend.val ≤ c.val := hc
  have ha : amount.val ≤ p.spend.val + p.maxTopUp.val := hcap
  have hlt : c.val - p.spend.val + amount.val < 2 ^ 16 := by omega
  exact ⟨⟨c.val - p.spend.val + amount.val, hlt⟩,
    Balance.update_eq_some_iff.mpr ⟨hs, hlt, rfl⟩,
    show c.val - p.spend.val + amount.val ≤ c.val + p.maxTopUp.val by omega⟩

omit [DecidableEq M] [DecidableEq R] in
/-- **A capped refund with no top-up never increases or overflows a 16-bit balance.** When
`p.maxTopUp = 0`, `c` covers `p.spend`, and `amount` passes `Deployment.CapOk`, the 16-bit update
succeeds without any extra headroom hypothesis and leaves a balance at most `c`. -/
theorem Deployment.CapOk.exists_update_le_of_noTopUp {amount : U16} {p : SpendParams M R}
    (hcap : Deployment.CapOk amount p) (hzero : p.maxTopUp = 0) {c : U16} (hc : p.spend ≤ c) :
    ∃ c' : U16, c.update p.spend.val amount.val = some c' ∧ c' ≤ c := by
  have hz : p.maxTopUp.val = 0 := by simp [hzero]
  obtain ⟨c', hupd, hle⟩ := hcap.exists_update_le hc (by have := c.isLt; omega)
  exact ⟨c', hupd, show c'.val ≤ c.val by omega⟩

/-! ### What must not happen -/

section Violations

variable [DecidableEq I] (D : Deployment I M R) (s : State M R Nf T) (a : AState I K M R Nf T)

/-- A Moderator accepted a nullifier twice. -/
def NullifierReuse : Prop :=
  ¬(s.presented.map fun pr => (pr.receipt.spent.params.moderator, pr.receipt.spent.nf)).Nodup

instance : Decidable (NullifierReuse s) := inferInstanceAs (Decidable (¬_))

/-- A Moderator accepted, under an uncorrupted key, a presentation that answers no challenge of
any Relying Party sharing that key index. -/
def UnbackedPresentation : Prop :=
  ∃ pr ∈ s.presented, D.keyOf pr.origin ∉ a.corrupted ∧
    ¬∃ c ∈ s.challenges, D.keyOf c.rp = D.keyOf pr.origin ∧
      c.params = pr.receipt.spent.params ∧ c.ctx = pr.receipt.spent.ctx

instance : Decidable (UnbackedPresentation D s a) :=
  inferInstanceAs (Decidable (∃ pr ∈ s.presented, _))

/-- A Moderator accepted, under an uncorrupted key, a presentation that answers no challenge issued
by its exact origin `pr.origin` (not merely a Relying Party sharing its key). -/
def UnbackedPresentationExact : Prop :=
  ∃ pr ∈ s.presented, D.keyOf pr.origin ∉ a.corrupted ∧
    ¬∃ c ∈ s.challenges, c.rp = pr.origin ∧
      c.params = pr.receipt.spent.params ∧ c.ctx = pr.receipt.spent.ctx

instance : Decidable (UnbackedPresentationExact D s a) :=
  inferInstanceAs (Decidable (∃ pr ∈ s.presented, _))

/-- *Tag-exact* unbacked session: a Relying Party with an uncorrupted key opened a session on a
receipt whose exact `(spent, tag)` pair (`pr.receipt = q.receipt`) its Moderator did not issue for
any presentation of a Relying Party sharing that key index. See `UnbackedSessionPayload` for the
payload-level variant (`pr.receipt.spent = q.receipt.spent`). -/
def UnbackedSession : Prop :=
  ∃ q ∈ s.sessions, D.keyOf q.rp ∉ a.corrupted ∧
    ¬∃ pr ∈ s.presented, D.keyOf pr.origin = D.keyOf q.rp ∧ pr.receipt = q.receipt

instance : Decidable (UnbackedSession D s a) :=
  inferInstanceAs (Decidable (∃ q ∈ s.sessions, _))

/-- *Tag-exact, exact-origin* unbacked session: a Relying Party with an uncorrupted key opened a
session on a receipt not equal to the receipt of any presentation made for `q.rp` itself. -/
def UnbackedSessionExact : Prop :=
  ∃ q ∈ s.sessions, D.keyOf q.rp ∉ a.corrupted ∧
    ¬∃ pr ∈ s.presented, pr.origin = q.rp ∧ pr.receipt = q.receipt

instance : Decidable (UnbackedSessionExact D s a) :=
  inferInstanceAs (Decidable (∃ q ∈ s.sessions, _))

/-- *Payload-level* unbacked session: a Relying Party with an uncorrupted key opened a session on
a receipt whose `spent` payload (`pr.receipt.spent = q.receipt.spent`, ignoring the receipt tag)
matches no presentation accepted under a Relying Party sharing that key index. -/
def UnbackedSessionPayload : Prop :=
  ∃ q ∈ s.sessions, D.keyOf q.rp ∉ a.corrupted ∧
    ¬∃ pr ∈ s.presented, D.keyOf pr.origin = D.keyOf q.rp ∧ pr.receipt.spent = q.receipt.spent

instance : Decidable (UnbackedSessionPayload D s a) :=
  inferInstanceAs (Decidable (∃ q ∈ s.sessions, _))

/-- A Relying Party opened two sessions on the same `spent` receipt payload
`(q.rp, q.receipt.spent)`. Note that this checks equality of the whole `Spent` record rather than
the nullifier `(q.rp, q.receipt.spent.nf)` alone; see `SessionNullifierReuse` for the nullifier
variant (which also needs receipt-payload authenticity). -/
def ReceiptReuse : Prop := ¬(s.sessions.map fun q => (q.rp, q.receipt.spent)).Nodup

instance : Decidable (ReceiptReuse s) := inferInstanceAs (Decidable (¬_))

/-- A Relying Party with an uncorrupted key opened two sessions carrying the same nullifier
`(q.rp, q.receipt.spent.nf)`. -/
def SessionNullifierReuse : Prop :=
  ¬((s.sessions.filter fun q => decide (D.keyOf q.rp ∉ a.corrupted)).map
    fun q => (q.rp, q.receipt.spent.nf)).Nodup

instance : Decidable (SessionNullifierReuse D s a) := inferInstanceAs (Decidable (¬_))

/-- Two different Relying Parties with uncorrupted keys opened sessions on what one receipt
states: the receipt was not bound to one origin. -/
def SharedReceipt : Prop :=
  ∃ q ∈ s.sessions, ∃ q' ∈ s.sessions, q.rp ≠ q'.rp ∧ q.receipt.spent = q'.receipt.spent ∧
    D.keyOf q.rp ∉ a.corrupted ∧ D.keyOf q'.rp ∉ a.corrupted

instance : Decidable (SharedReceipt D s a) :=
  inferInstanceAs (Decidable (∃ q ∈ s.sessions, _))

/-- A presentation under an uncorrupted key was credited a positive refund (`State.credited`) that
exceeds *every* refund granted for its receipt by any Relying Party sharing its key. Thus
`¬ExcessRefund` gives `credited = 0` when *every* grant for that receipt (from any Relying Party
sharing its key) is zero, or none exists; if two grants differ (e.g., `0` and `2`), `¬ExcessRefund`
bounds `credited` by the larger grant. See `ExcessRefundExact` and `StrictRevocationViolation` for
exact-origin and per-grant revocation. -/
def ExcessRefund : Prop :=
  ∃ pr ∈ s.presented, D.keyOf pr.origin ∉ a.corrupted ∧ 0 < s.credited pr ∧
    ∀ g ∈ s.grants, D.keyOf g.rp = D.keyOf pr.origin → g.receipt = pr.receipt →
      g.amount.val < s.credited pr

instance : Decidable (ExcessRefund D s a) :=
  inferInstanceAs (Decidable (∃ pr ∈ s.presented, _))

/-- Exact-origin variant of `ExcessRefund`: a presentation under an uncorrupted key was credited a
positive refund exceeding every refund granted for its receipt by `pr.origin` itself. -/
def ExcessRefundExact : Prop :=
  ∃ pr ∈ s.presented, D.keyOf pr.origin ∉ a.corrupted ∧ 0 < s.credited pr ∧
    ∀ g ∈ s.grants, g.rp = pr.origin → g.receipt = pr.receipt →
      g.amount.val < s.credited pr

instance : Decidable (ExcessRefundExact D s a) :=
  inferInstanceAs (Decidable (∃ pr ∈ s.presented, _))

/-- Strict revocation violation (additive `State.credited`): for some presentation under an
uncorrupted key, `pr.origin` granted some refund `g` for `pr.receipt` (for example `0` to revoke),
yet `s.credited pr` exceeds `g.amount.val`. -/
def StrictRevocationViolation : Prop :=
  ∃ pr ∈ s.presented, D.keyOf pr.origin ∉ a.corrupted ∧
    ∃ g ∈ s.grants, g.rp = pr.origin ∧ g.receipt = pr.receipt ∧ g.amount.val < s.credited pr

instance : Decidable (StrictRevocationViolation D s a) :=
  inferInstanceAs (Decidable (∃ pr ∈ s.presented, _))

/-- Strict revocation violation (single-nullifier `State.maxCredited`): for some presentation under
an uncorrupted key, `pr.origin` granted some refund `g` for `pr.receipt` (for example `0` to
revoke), yet some update for `pr` exceeded `g.amount.val` (`g.amount.val < s.maxCredited pr`). -/
def MaxRevocationViolation : Prop :=
  ∃ pr ∈ s.presented, D.keyOf pr.origin ∉ a.corrupted ∧
    ∃ g ∈ s.grants, g.rp = pr.origin ∧ g.receipt = pr.receipt ∧ g.amount.val < s.maxCredited pr

instance : Decidable (MaxRevocationViolation D s a) :=
  inferInstanceAs (Decidable (∃ pr ∈ s.presented, _))

/-- A Moderator made, for a presentation under an uncorrupted key, an update that a refund
context asked for, with a refund that no Relying Party sharing that key index granted for the
receipt. -/
def UngrantedRefund : Prop :=
  ∃ u ∈ s.updates, u.byRP = true ∧ D.keyOf u.presentation.origin ∉ a.corrupted ∧
    ¬∃ g ∈ s.grants, D.keyOf g.rp = D.keyOf u.presentation.origin ∧
      g.receipt = u.presentation.receipt ∧ g.amount = u.amount

instance : Decidable (UngrantedRefund D s a) :=
  inferInstanceAs (Decidable (∃ u ∈ s.updates, _))

/-- Exact-origin variant of `UngrantedRefund`: an update triggered by a refund context under an
uncorrupted key carries a refund that `u.presentation.origin` itself did not grant. -/
def UngrantedRefundExact : Prop :=
  ∃ u ∈ s.updates, u.byRP = true ∧ D.keyOf u.presentation.origin ∉ a.corrupted ∧
    ¬∃ g ∈ s.grants, g.rp = u.presentation.origin ∧
      g.receipt = u.presentation.receipt ∧ g.amount = u.amount

instance : Decidable (UngrantedRefundExact D s a) :=
  inferInstanceAs (Decidable (∃ u ∈ s.updates, _))

/-- A Moderator recorded more than one update for the same presentation. -/
def MultipleUpdates : Prop := ¬(s.updates.map Update.presentation).Nodup

instance : Decidable (MultipleUpdates s) := inferInstanceAs (Decidable (¬_))

/-- A Moderator made an update for a presentation it has no record of, or with a refund exceeding
`spend + maxTopUp` (`¬Deployment.CapOk`). -/
def RefundOutOfBounds : Prop :=
  ∃ u ∈ s.updates, u.presentation ∉ s.presented ∨
    ¬Deployment.CapOk u.amount u.presentation.receipt.spent.params

instance : Decidable (RefundOutOfBounds s) :=
  inferInstanceAs (Decidable (∃ u ∈ s.updates, _))

/-- A presentation was credited (`State.credited`), across all its updates together, more than
`spend + maxTopUp`. -/
def CreditedOutOfBounds : Prop :=
  ∃ pr ∈ s.presented,
    pr.receipt.spent.params.spend.val + pr.receipt.spent.params.maxTopUp.val < s.credited pr

instance : Decidable (CreditedOutOfBounds s) :=
  inferInstanceAs (Decidable (∃ pr ∈ s.presented, _))

/-- A presentation under an uncorrupted key was credited (`State.credited`), across all its updates
together, more than `spend + maxTopUp`. -/
def UncorruptedCreditedOutOfBounds : Prop :=
  ∃ pr ∈ s.presented, D.keyOf pr.origin ∉ a.corrupted ∧
    pr.receipt.spent.params.spend.val + pr.receipt.spent.params.maxTopUp.val < s.credited pr

instance : Decidable (UncorruptedCreditedOutOfBounds D s a) :=
  inferInstanceAs (Decidable (∃ pr ∈ s.presented, _))

/-- Across all updates together, the total refund credited exceeds the sum of `spend + maxTopUp`
over all accepted presentations. -/
def TotalRefundExceedsCap : Prop :=
  (s.presented.map fun pr =>
    pr.receipt.spent.params.spend.val + pr.receipt.spent.params.maxTopUp.val).sum <
    (s.updates.map fun u => u.amount.val).sum

instance : Decidable (TotalRefundExceedsCap s) :=
  inferInstanceAs (Decidable (_ < _))

/-- Across all updates together, the total refund credited exceeds the total spend of all accepted
presentations (across all Moderators; see `ModRefundExceedsSpend` for one Moderator). -/
def TotalRefundExceedsSpend : Prop :=
  (s.presented.map fun pr => pr.receipt.spent.params.spend.val).sum <
    (s.updates.map fun u => u.amount.val).sum

instance : Decidable (TotalRefundExceedsSpend s) :=
  inferInstanceAs (Decidable (_ < _))

/-- At Moderator `m`, total refunds credited exceed total `spend` plus total `maxTopUp` of accepted
presentations at `m`. -/
def ModRefundExceedsCap (m : M) : Prop :=
  s.modSpent m + s.modTopUp m < s.modRefunded m

instance (m : M) : Decidable (ModRefundExceedsCap s m) :=
  inferInstanceAs (Decidable (_ < _))

/-- At Moderator `m`, total refunds credited exceed total `spend` of accepted presentations at
`m`. -/
def ModRefundExceedsSpend (m : M) : Prop :=
  s.modSpent m < s.modRefunded m

instance (m : M) : Decidable (ModRefundExceedsSpend s m) :=
  inferInstanceAs (Decidable (_ < _))

end Violations

/-! ### The invariant excludes them -/

private theorem sum_le_of_nodup : ∀ {N : List ℕ} {c : ℕ}, N.Nodup →
    (∀ e ∈ N, e = 0 ∨ e = c) → N.sum ≤ c
  | [], _, _, _ => by simp
  | e :: N, c, hN, h => by
    obtain ⟨heN, hN⟩ := List.nodup_cons.mp hN
    rw [List.sum_cons]
    have hrec : N.sum ≤ c := sum_le_of_nodup hN fun e' he' => h e' (List.mem_cons_of_mem _ he')
    rcases h e List.mem_cons_self with he | he
    · omega
    · have hzero : N.sum = 0 := List.sum_eq_zero fun e' he' => by
        rcases h e' (List.mem_cons_of_mem _ he') with he'' | he''
        · exact he''
        · exact absurd (he''.trans he.symm ▸ he') heN
      omega

private theorem eq_of_countP_le_one {α : Type} {p : α → Bool} : ∀ {l : List α},
    l.countP p ≤ 1 → ∀ {x y : α}, x ∈ l → y ∈ l → p x = true → p y = true → x = y
  | [], _, _, _, hx, _, _, _ => absurd hx List.not_mem_nil
  | z :: l, h, x, y, hx, hy, hpx, hpy => by
    rw [List.countP_cons] at h
    rcases List.mem_cons.mp hx with hxz | hxl <;> rcases List.mem_cons.mp hy with hyz | hyl
    · rw [hxz, hyz]
    · have hpos : 0 < l.countP p := List.countP_pos_iff.mpr ⟨y, hyl, hpy⟩
      simp only [← hxz, hpx, ↓reduceIte] at h
      omega
    · have hpos : 0 < l.countP p := List.countP_pos_iff.mpr ⟨x, hxl, hpx⟩
      simp only [← hyz, hpy, ↓reduceIte] at h
      omega
    · exact eq_of_countP_le_one (l := l) (by split_ifs at h <;> omega) hxl hyl hpx hpy

private theorem sum_map_le_of_nodup_map {α γ : Type} {f : α → γ} {w : α → ℕ} {B : γ → ℕ} :
    ∀ {l : List α} {m : List γ}, (l.map f).Nodup →
      (∀ x ∈ l, f x ∈ m) → (∀ x ∈ l, w x ≤ B (f x)) →
      (l.map w).sum ≤ (m.map B).sum
  | [], _, _, _, _ => by simp
  | x :: l, m, hnd, hmem, hle => by
    rw [List.map_cons, List.nodup_cons] at hnd
    obtain ⟨m₁, m₂, rfl⟩ := List.append_of_mem (hmem x List.mem_cons_self)
    have hrec : (l.map w).sum ≤ ((m₁ ++ m₂).map B).sum :=
      sum_map_le_of_nodup_map hnd.2 (fun y hy => by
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

namespace Inv

variable {D : Deployment I M R} {s : State M R Nf T} {a : AState I K M R Nf T}

private theorem session_of_grant (h : Inv D s a) {g : Grant M R Nf T} (hg : g ∈ s.grants) :
    (⟨g.rp, g.receipt⟩ : Session M R Nf T) ∈ s.sessions := by
  have hpos : 0 < s.grantCount g.rp g.receipt :=
    List.countP_pos_iff.mpr ⟨g, hg, by simp⟩
  exact List.count_pos_iff.mp (hpos.trans_le (h.grant_count _ _))

/-- The invariant excludes the reuse of a nullifier at a Moderator. -/
theorem not_nullifierReuse (h : Inv D s a) : ¬NullifierReuse s := fun hbad =>
  hbad h.presented_nodup

/-- Without a forgery, every presentation under an uncorrupted key answers a challenge of a
Relying Party sharing that key. -/
theorem not_unbackedPresentation (h : Inv D s a) (hf : a.forged = false) :
    ¬UnbackedPresentation D s a := fun ⟨pr, hpr, hk, hno⟩ =>
  hno (h.presented_auth hf pr hpr hk)

/-- Under origin binding (`FIX_ORIGIN` or injective `keyOf`) and without a forgery, every
presentation under an uncorrupted key answers a challenge issued by `pr.origin` itself. -/
theorem presented_auth_exact (h : Inv D s a) (hf : a.forged = false)
    (hfix : D.fixes.origin = true ∨ Function.Injective D.keyOf)
    {pr : Presentation M R Nf T} (hpr : pr ∈ s.presented) (hk : D.keyOf pr.origin ∉ a.corrupted) :
    ∃ c ∈ s.challenges, c.rp = pr.origin ∧
      c.params = pr.receipt.spent.params ∧ c.ctx = pr.receipt.spent.ctx := by
  obtain ⟨c, hc, hkey, hp, hctx⟩ := h.presented_auth hf pr hpr hk
  refine ⟨c, hc, ?_, hp, hctx⟩
  rcases hfix with ho | hinj
  · have h₁ := h.challenge_origin ho c hc
    have h₂ := h.presented_origin ho pr hpr
    rw [hp] at h₁
    exact Option.some.inj (h₁.symm.trans h₂)
  · exact hinj hkey

/-- Under origin binding and without a forgery, no presentation under an uncorrupted key lacks a
challenge from its exact origin. -/
theorem not_unbackedPresentationExact (h : Inv D s a) (hf : a.forged = false)
    (hfix : D.fixes.origin = true ∨ Function.Injective D.keyOf) :
    ¬UnbackedPresentationExact D s a := fun ⟨_, hpr, hk, hno⟩ =>
  hno (h.presented_auth_exact hf hfix hpr hk)

/-- Without a strong forgery, every session under an uncorrupted key is on the exact receipt of a
presentation under that key. -/
theorem not_unbackedSession (h : Inv D s a) (hf : a.forged = false) :
    ¬UnbackedSession D s a := fun ⟨q, hq, hk, hno⟩ => hno (h.session_auth hf q hq hk)

/-- Under origin binding (`FIX_ORIGIN` or injective `keyOf`) and without a strong forgery, every
session under an uncorrupted key is on the exact receipt of a presentation made for `q.rp`
itself. -/
theorem session_auth_exact (h : Inv D s a) (hf : a.forged = false)
    (hfix : D.fixes.origin = true ∨ Function.Injective D.keyOf)
    {q : Session M R Nf T} (hq : q ∈ s.sessions) (hk : D.keyOf q.rp ∉ a.corrupted) :
    ∃ pr ∈ s.presented, pr.origin = q.rp ∧ pr.receipt = q.receipt := by
  obtain ⟨pr, hpr, hkey, hrec⟩ := h.session_auth hf q hq hk
  refine ⟨pr, hpr, ?_, hrec⟩
  rcases hfix with ho | hinj
  · have h₁ := h.presented_origin ho pr hpr
    have h₂ := h.session_origin ho q hq
    rw [hrec] at h₁
    exact Option.some.inj (h₁.symm.trans h₂)
  · exact hinj hkey

/-- Under origin binding and without a strong forgery, no session under an uncorrupted key lacks an
exact-origin, exact-tag presentation. -/
theorem not_unbackedSessionExact (h : Inv D s a) (hf : a.forged = false)
    (hfix : D.fixes.origin = true ∨ Function.Injective D.keyOf) :
    ¬UnbackedSessionExact D s a := fun ⟨_, hq, hk, hno⟩ =>
  hno (h.session_auth_exact hf hfix hq hk)

/-- Without an existential forgery, every session under an uncorrupted key carries the `spent`
payload of a presentation accepted under that key. -/
theorem not_unbackedSessionPayload [DecidableEq I] (h : Inv D s a) (he : a.eufForged = false) :
    ¬UnbackedSessionPayload D s a := fun ⟨q, hq, hk, hno⟩ =>
  hno (h.session_payload_auth (Auth.State.eufForged_eq_false_iff.mp he) q hq hk)

/-- Under `FIX_SPEND_NONCE`, a Relying Party never opens two sessions on one `spent` receipt
payload: the sessions of a Relying Party are on challenges with different nonces. -/
theorem not_receiptReuse (h : Inv D s a) (hn : D.fixes.spendNonce = true) :
    ¬ReceiptReuse s := by
  intro hbad
  have hnd := h.session_nonce hn
  have hmap : (s.sessions.map fun q => (q.rp, q.receipt.spent.params.nonce)) =
      (s.sessions.map fun q => (q.rp, q.receipt.spent)).map
        fun y => (y.1, y.2.params.nonce) := by
    rw [List.map_map]
    rfl
  rw [hmap] at hnd
  exact hbad (hnd.of_map _)

/-- Under `FIX_SPEND_NONCE` and without an existential forgery, no Relying Party with an
uncorrupted key opens two sessions carrying the same nullifier: both sessions trace to
presentations at the same Moderator with the same nullifier, hence the same `spent` payload, hence
the same nonce. -/
theorem not_sessionNullifierReuse [DecidableEq I] (h : Inv D s a) (he : a.eufForged = false)
    (hn : D.fixes.spendNonce = true) : ¬SessionNullifierReuse D s a := by
  intro hbad
  apply hbad
  have he' := Auth.State.eufForged_eq_false_iff.mp he
  have hnd : (s.sessions.filter fun q => decide (D.keyOf q.rp ∉ a.corrupted)).Nodup :=
    ((h.session_nonce hn).of_map _).filter _
  refine hnd.map_on fun q hq q' hq' heq => ?_
  obtain ⟨hqm, hqk⟩ := List.mem_filter.mp hq
  obtain ⟨hq'm, hq'k⟩ := List.mem_filter.mp hq'
  obtain ⟨hrp, hnf⟩ := Prod.mk.inj heq
  obtain ⟨pr, hpr, hkey, hsp⟩ := h.session_payload_auth he' q hqm (of_decide_eq_true hqk)
  obtain ⟨pr', hpr', hkey', hsp'⟩ := h.session_payload_auth he' q' hq'm (of_decide_eq_true hq'k)
  have hmod : pr.receipt.spent.params.moderator = pr'.receipt.spent.params.moderator := by
    rw [← h.presented_moderator pr hpr, ← h.presented_moderator pr' hpr', hkey, hkey', hrp]
  have hpreq : pr = pr' := List.inj_on_of_nodup_map h.presented_nodup hpr hpr'
    (Prod.ext hmod (by rw [hsp, hsp', hnf]))
  have hspeq : q.receipt.spent = q'.receipt.spent := by rw [← hsp, ← hsp', hpreq]
  exact List.inj_on_of_nodup_map (h.session_nonce hn) hqm hq'm
    (Prod.ext hrp (by rw [hspeq]))

/-- Under `FIX_ORIGIN`, two Relying Parties never have sessions on one receipt: each checked
that the receipt names itself. -/
theorem not_sharedReceipt_of_origin (h : Inv D s a) (ho : D.fixes.origin = true) :
    ¬SharedReceipt D s a := by
  rintro ⟨q, hq, q', hq', hne, hsp, -, -⟩
  have h₁ := h.session_origin ho q hq
  have h₂ := h.session_origin ho q' hq'
  rw [hsp] at h₁
  exact hne (Option.some.inj (h₁.symm.trans h₂))

/-- With a key for each Relying Party and without a forgery, two Relying Parties never have
sessions on one receipt: the two sessions are on presentations with the same nullifier at the
same Moderator, hence on one presentation, made under one key. -/
theorem not_sharedReceipt_of_injective (h : Inv D s a) (hf : a.forged = false)
    (hinj : Function.Injective D.keyOf) : ¬SharedReceipt D s a := by
  rintro ⟨q, hq, q', hq', hne, hsp, hk, hk'⟩
  obtain ⟨pr, hpr, hkey, hrec⟩ := h.session_auth hf q hq hk
  obtain ⟨pr', hpr', hkey', hrec'⟩ := h.session_auth hf q' hq' hk'
  have heq : pr = pr' := List.inj_on_of_nodup_map h.presented_nodup hpr hpr'
    (by rw [hrec, hrec', hsp])
  subst heq
  exact hne (hinj (hkey.symm.trans hkey'))

/-- Without a forgery, every update that a refund context asked for carries a refund granted by a
Relying Party sharing that key. -/
theorem not_ungrantedRefund (h : Inv D s a) (hf : a.forged = false) :
    ¬UngrantedRefund D s a := fun ⟨u, hu, hb, hk, hno⟩ => hno (h.update_auth hf u hu hb hk)

/-- Under origin binding (`FIX_ORIGIN` or injective `keyOf`) and without a forgery, every update
triggered by a refund context under an uncorrupted key carries a refund granted by
`u.presentation.origin` itself. -/
theorem update_auth_exact (h : Inv D s a) (hf : a.forged = false)
    (hfix : D.fixes.origin = true ∨ Function.Injective D.keyOf)
    {u : Update M R Nf T} (hu : u ∈ s.updates) (hb : u.byRP = true)
    (hk : D.keyOf u.presentation.origin ∉ a.corrupted) :
    ∃ g ∈ s.grants, g.rp = u.presentation.origin ∧
      g.receipt = u.presentation.receipt ∧ g.amount = u.amount := by
  obtain ⟨g, hg, hkey, hrec, hamt⟩ := h.update_auth hf u hu hb hk
  refine ⟨g, hg, ?_, hrec, hamt⟩
  rcases hfix with ho | hinj
  · have h₁ := h.session_origin ho _ (h.session_of_grant hg)
    have h₂ := h.presented_origin ho _ (h.update_presented u hu)
    dsimp only at h₁
    rw [hrec] at h₁
    exact Option.some.inj (h₁.symm.trans h₂)
  · exact hinj hkey

/-- Under origin binding and without a forgery, no update triggered by a refund context under an
uncorrupted key lacks a grant from its presentation's exact origin. -/
theorem not_ungrantedRefundExact (h : Inv D s a) (hf : a.forged = false)
    (hfix : D.fixes.origin = true ∨ Function.Injective D.keyOf) :
    ¬UngrantedRefundExact D s a := fun ⟨_, hu, hb, hk, hno⟩ =>
  hno (h.update_auth_exact hf hfix hu hb hk)

/-- Under `FIX_ONE_UPDATE`, no presentation receives more than one update. -/
theorem not_multipleUpdates (h : Inv D s a) (ho : D.fixes.oneUpdate = true) :
    ¬MultipleUpdates s := fun hbad => hbad (h.update_one ho)

/-- The invariant excludes an update out of bounds. -/
theorem not_refundOutOfBounds (h : Inv D s a) : ¬RefundOutOfBounds s := by
  rintro ⟨u, hu, hno | hcap⟩
  · exact hno (h.update_presented u hu)
  · exact hcap (h.update_cap u hu)

/-- If every update of a presentation refunds either nothing or `c`, the presentation is
credited at most `c`: its updates carry different refunds (`Inv.update_nodup`, from
`Deployment.applyUpdate`'s unconditional `(presentation, amount)` idempotency). -/
theorem credited_le (h : Inv D s a) (pr : Presentation M R Nf T) {c : ℕ}
    (hc : ∀ u ∈ s.updates, u.presentation = pr → u.amount.val = 0 ∨ u.amount.val = c) :
    s.credited pr ≤ c := by
  refine sum_le_of_nodup ?_ ?_
  · have hnd : (s.updates.filter fun u => decide (u.presentation = pr)).Nodup :=
      (h.update_nodup.of_map _).filter _
    refine hnd.map_on fun u hu v hv heq => ?_
    have hu' := List.mem_filter.mp hu
    have hv' := List.mem_filter.mp hv
    refine List.inj_on_of_nodup_map h.update_nodup hu'.1 hv'.1 ?_
    rw [Prod.mk.injEq]
    exact ⟨(of_decide_eq_true hu'.2).trans (of_decide_eq_true hv'.2).symm, Fin.ext heq⟩
  · intro e he
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp he
    have hu' := List.mem_filter.mp hu
    exact hc u hu'.1 (of_decide_eq_true hu'.2)

/-- Under `FIX_ONE_UPDATE`, `State.maxCredited` and `State.credited` coincide because every
presentation has at most one update. -/
theorem maxCredited_eq_credited_of_oneUpdate (h : Inv D s a) (ho : D.fixes.oneUpdate = true)
    (pr : Presentation M R Nf T) : s.maxCredited pr = s.credited pr := by
  unfold State.maxCredited State.credited
  have hsub : (s.updates.filter fun u => decide (u.presentation = pr)).Sublist s.updates :=
    List.filter_sublist
  have hnd : ((s.updates.filter fun u => decide (u.presentation = pr)).map
      Update.presentation).Nodup :=
    (hsub.map _).nodup (h.update_one ho)
  cases hl : s.updates.filter fun u => decide (u.presentation = pr) with
  | nil => simp
  | cons u rest =>
    cases rest with
    | nil => simp
    | cons v _ =>
      have hum : u ∈ s.updates.filter fun u => decide (u.presentation = pr) := by
        rw [hl]; exact List.mem_cons_self
      have hvm : v ∈ s.updates.filter fun u => decide (u.presentation = pr) := by
        rw [hl]; exact List.mem_cons_of_mem u List.mem_cons_self
      have hu : u.presentation = pr := of_decide_eq_true (List.mem_filter.mp hum).2
      have hv : v.presentation = pr := of_decide_eq_true (List.mem_filter.mp hvm).2
      rw [hl] at hnd
      simp [hu, hv] at hnd

/-- Even when `FIX_ONE_UPDATE` is off and every Relying Party is corrupted, the largest refund
recorded for any presentation is at most `spend + maxTopUp`. -/
theorem maxCredited_le_cap (h : Inv D s a) (pr : Presentation M R Nf T) :
    s.maxCredited pr ≤
      pr.receipt.spent.params.spend.val + pr.receipt.spent.params.maxTopUp.val := by
  refine foldr_max_le fun e he => ?_
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp he
  obtain ⟨hum, hup⟩ := List.mem_filter.mp hu
  rw [← of_decide_eq_true hup]
  exact h.update_cap u hum

/-- Even when `FIX_ONE_UPDATE` is off, `State.maxCredited` always fits in 16 bits. -/
theorem maxCredited_lt (_ : Inv D s a) (pr : Presentation M R Nf T) :
    s.maxCredited pr < 2 ^ 16 :=
  s.maxCredited_lt pr

/-- Under `FIX_SPEND_NONCE`, with `FIX_ORIGIN` or a key for each Relying Party, the Relying
Parties that share a key grant at most one refund for a receipt: only one of them has a session
on the receipt, it has only one, and it decides once for each session. -/
theorem grant_unique (h : Inv D s a) (hn : D.fixes.spendNonce = true)
    (hfix : D.fixes.origin = true ∨ Function.Injective D.keyOf) {g g' : Grant M R Nf T}
    (hg : g ∈ s.grants) (hg' : g' ∈ s.grants) (hkey : D.keyOf g.rp = D.keyOf g'.rp)
    (hrec : g.receipt = g'.receipt) : g = g' := by
  have hrp : g.rp = g'.rp := by
    rcases hfix with ho | hinj
    · have h₁ := h.session_origin ho _ (h.session_of_grant hg)
      have h₂ := h.session_origin ho _ (h.session_of_grant hg')
      rw [hrec] at h₁
      exact Option.some.inj (h₁.symm.trans h₂)
    · exact hinj hkey
  have hcount : s.grantCount g.rp g.receipt ≤ 1 :=
    (h.grant_count _ _).trans
      (List.nodup_iff_count_le_one.mp ((h.session_nonce hn).of_map _) _)
  exact eq_of_countP_le_one hcount hg hg' (by simp) (by simp [hrp, hrec])

/-- **Refunds stay within some shared-key grant.** Under `FIX_ZERO_DEFAULT`, and under either
`FIX_ONE_UPDATE` or `FIX_SPEND_NONCE` with receipts bound to one origin, and without a forgery,
every presentation under an uncorrupted key is credited `0` or at most *some* refund granted for
its receipt by a Relying Party sharing its key (hence `0` when every such grant is zero or none
exists).

A positive update comes from a refund context, since the default refund is zero. Without a forgery
that update carries a granted refund `c`. Under `FIX_ONE_UPDATE` it is the only update. Under
`FIX_SPEND_NONCE` there is only one grant, so every update carries `c` or `0`, and
`Deployment.applyUpdate` deduplicates repeated `(presentation, amount)` pairs. -/
theorem not_excessRefund (h : Inv D s a) (hf : a.forged = false)
    (hz : D.fixes.zeroDefault = true)
    (hfix : D.fixes.oneUpdate = true ∨ (D.fixes.spendNonce = true ∧
      (D.fixes.origin = true ∨ Function.Injective D.keyOf))) : ¬ExcessRefund D s a := by
  rintro ⟨pr, -, hk, hpos, hall⟩
  have hdefault : ∀ u ∈ s.updates, u.byRP = false → u.amount.val = 0 := by
    intro u hu hb
    rw [h.update_default u hu hb]
    simp [Deployment.defaultRefund, hz]
  obtain ⟨u, hu, rfl, hne⟩ : ∃ u ∈ s.updates, u.presentation = pr ∧ u.amount.val ≠ 0 := by
    by_contra hno
    have hle : s.credited pr ≤ 0 := h.credited_le pr fun u hu hup =>
      Or.inl (by_contra fun hne => hno ⟨u, hu, hup, hne⟩)
    omega
  have hb : u.byRP = true := by
    by_contra hb
    exact hne (hdefault u hu (by simpa using hb))
  obtain ⟨g₀, hg₀, hkey₀, hrec₀, hamt₀⟩ := h.update_auth hf u hu hb hk
  have hle : s.credited u.presentation ≤ g₀.amount.val := by
    refine h.credited_le _ fun v hv hvp => ?_
    by_cases hvb : v.byRP = true
    · right
      rcases hfix with ho | ⟨hn, hfix⟩
      · rw [List.inj_on_of_nodup_map (h.update_one ho) hv hu hvp, hamt₀]
      · obtain ⟨g, hg, hkey, hrec, hamt⟩ := h.update_auth hf v hv hvb (by rw [hvp]; exact hk)
        rw [← hamt, h.grant_unique hn hfix hg hg₀ (by rw [hkey, hkey₀, hvp])
          (by rw [hrec, hrec₀, hvp])]
    · exact Or.inl (hdefault v hv (by simpa using hvb))
  exact absurd (hall g₀ hg₀ hkey₀ hrec₀) (by omega)

/-- Exact-origin version of `Inv.not_excessRefund`: under `FIX_ZERO_DEFAULT`, origin binding, and
either `FIX_ONE_UPDATE` or `FIX_SPEND_NONCE`, and without a forgery, every presentation under an
uncorrupted key is credited `0` or at most some refund granted by `pr.origin` itself. -/
theorem not_excessRefundExact (h : Inv D s a) (hf : a.forged = false)
    (hz : D.fixes.zeroDefault = true)
    (horig : D.fixes.origin = true ∨ Function.Injective D.keyOf)
    (hupd : D.fixes.oneUpdate = true ∨ D.fixes.spendNonce = true) :
    ¬ExcessRefundExact D s a := by
  rintro ⟨pr, hpr, hk, hpos, hall⟩
  refine h.not_excessRefund hf hz (hupd.imp_right fun hn => ⟨hn, horig⟩)
    ⟨pr, hpr, hk, hpos, fun g hg hkey hrec => hall g hg ?_ hrec⟩
  rcases horig with ho | hinj
  · have h₁ := h.session_origin ho _ (h.session_of_grant hg)
    have h₂ := h.presented_origin ho pr hpr
    dsimp only at h₁
    rw [hrec] at h₁
    exact Option.some.inj (h₁.symm.trans h₂)
  · exact hinj hkey

/-- **Strict revocation (additive `State.credited`).** Under `FIX_ZERO_DEFAULT`, `FIX_SPEND_NONCE`,
and origin binding, and without a forgery, the refund credited to a presentation under an
uncorrupted key is at most *every* grant issued by `pr.origin` for `pr.receipt` (relying on
`Deployment.applyUpdate`'s `(presentation, amount)` idempotency when `FIX_ONE_UPDATE` is off). -/
theorem credited_le_all_grants (h : Inv D s a) (hf : a.forged = false)
    (hz : D.fixes.zeroDefault = true) (hn : D.fixes.spendNonce = true)
    (hfix : D.fixes.origin = true ∨ Function.Injective D.keyOf)
    (pr : Presentation M R Nf T) (hk : D.keyOf pr.origin ∉ a.corrupted) :
    ∀ g ∈ s.grants, g.rp = pr.origin → g.receipt = pr.receipt →
      s.credited pr ≤ g.amount.val := by
  intro g hg hrp hrec
  refine h.credited_le pr fun v hv hvp => ?_
  by_cases hvb : v.byRP = true
  · right
    obtain ⟨g', hg', hkey', hrec', hamt'⟩ := h.update_auth hf v hv hvb (by rw [hvp]; exact hk)
    rw [← hamt', h.grant_unique hn hfix hg' hg (by rw [hkey', hvp, hrp])
      (by rw [hrec', hvp, hrec])]
  · left
    rw [h.update_default v hv (by simpa using hvb)]
    simp [Deployment.defaultRefund, hz]

/-- **Strict revocation (single-nullifier `State.maxCredited`).** Under `FIX_ZERO_DEFAULT`,
`FIX_SPEND_NONCE`, and origin binding, and without a forgery, every update recorded for a
presentation under an uncorrupted key is at most *every* grant issued by `pr.origin` for
`pr.receipt` (so a zero grant cannot be upgraded to a positive update). -/
theorem maxCredited_le_all_grants (h : Inv D s a) (hf : a.forged = false)
    (hz : D.fixes.zeroDefault = true) (hn : D.fixes.spendNonce = true)
    (hfix : D.fixes.origin = true ∨ Function.Injective D.keyOf)
    (pr : Presentation M R Nf T) (hk : D.keyOf pr.origin ∉ a.corrupted) :
    ∀ g ∈ s.grants, g.rp = pr.origin → g.receipt = pr.receipt →
      s.maxCredited pr ≤ g.amount.val :=
  fun g hg hrp hrec =>
    (s.maxCredited_le_credited pr).trans
      (h.credited_le_all_grants hf hz hn hfix pr hk g hg hrp hrec)

/-- Under `FIX_ONE_UPDATE`, the total refund credited for any presentation is at most
`spend + maxTopUp`, even when every Relying Party is corrupted. -/
theorem credited_le_cap_of_oneUpdate (h : Inv D s a) (ho : D.fixes.oneUpdate = true)
    (pr : Presentation M R Nf T) :
    s.credited pr ≤
      pr.receipt.spent.params.spend.val + pr.receipt.spent.params.maxTopUp.val := by
  rw [← h.maxCredited_eq_credited_of_oneUpdate ho pr]
  exact h.maxCredited_le_cap pr

/-- Under `FIX_ONE_UPDATE`, the total refund credited for any presentation fits in 16 bits (even
when `spend.val + maxTopUp.val ≥ 2 ^ 16`), because it is either `0` or a single `U16` update
amount. -/
theorem credited_lt_of_oneUpdate (h : Inv D s a) (ho : D.fixes.oneUpdate = true)
    (pr : Presentation M R Nf T) : s.credited pr < 2 ^ 16 := by
  rw [← h.maxCredited_eq_credited_of_oneUpdate ho pr]
  exact h.maxCredited_lt pr

/-- Under `FIX_ONE_UPDATE`, the sum of all refunds credited across all updates is at most the sum
of `spend + maxTopUp` over all accepted presentations, even when every Relying Party is
corrupted. -/
theorem total_refund_le_total_spend_add_topUp (h : Inv D s a) (ho : D.fixes.oneUpdate = true) :
    (s.updates.map fun u => u.amount.val).sum ≤
      (s.presented.map fun pr =>
        pr.receipt.spent.params.spend.val + pr.receipt.spent.params.maxTopUp.val).sum :=
  sum_map_le_of_nodup_map (h.update_one ho) h.update_presented fun u hu => h.update_cap u hu

/-- Under `FIX_ONE_UPDATE` and `State.NoTopUp` (every accepted presentation has `maxTopUp = 0`),
the sum of all refunds credited across all updates is at most the sum of the spend amounts of all
accepted presentations, even when every Relying Party is corrupted. -/
theorem total_refund_le_total_spend (h : Inv D s a) (ho : D.fixes.oneUpdate = true)
    (hnt : s.NoTopUp) :
    (s.updates.map fun u => u.amount.val).sum ≤
      (s.presented.map fun pr => pr.receipt.spent.params.spend.val).sum := by
  refine sum_map_le_of_nodup_map (h.update_one ho) h.update_presented fun u hu => ?_
  have hcap : u.amount.val ≤ u.presentation.receipt.spent.params.spend.val +
      u.presentation.receipt.spent.params.maxTopUp.val := h.update_cap u hu
  have hz : u.presentation.receipt.spent.params.maxTopUp.val = 0 := by
    simp [hnt _ (h.update_presented u hu)]
  omega

/-- **Per-Moderator refund cap.** Under `FIX_ONE_UPDATE`, total refunds recorded at Moderator `m`
are at most `s.modSpent m + s.modTopUp m`, even when every Relying Party is corrupted. -/
theorem mod_refund_le_mod_spend_add_topUp (h : Inv D s a) (ho : D.fixes.oneUpdate = true)
    (m : M) : s.modRefunded m ≤ s.modSpent m + s.modTopUp m := by
  unfold State.modRefunded State.modSpent State.modTopUp
  rw [← sum_map_add]
  have hsub : (s.updates.filter fun u =>
      decide (u.presentation.receipt.spent.params.moderator = m)).Sublist s.updates :=
    List.filter_sublist
  refine sum_map_le_of_nodup_map ((hsub.map Update.presentation).nodup (h.update_one ho))
    (fun u hu => ?_) (fun u hu => h.update_cap u (List.mem_filter.mp hu).1)
  obtain ⟨hum, hmod⟩ := List.mem_filter.mp hu
  exact List.mem_filter.mpr ⟨h.update_presented u hum, hmod⟩

/-- **Per-Moderator refund conservation without top-ups.** Under `FIX_ONE_UPDATE` and
`s.ModNoTopUp m`, total refunds recorded at Moderator `m` are at most `s.modSpent m`, even when
every Relying Party is corrupted. -/
theorem mod_refund_le_mod_spend_of_noTopUp (h : Inv D s a) (ho : D.fixes.oneUpdate = true)
    (m : M) (hnt : s.ModNoTopUp m) : s.modRefunded m ≤ s.modSpent m := by
  have hle := h.mod_refund_le_mod_spend_add_topUp ho m
  have hz : s.modTopUp m = 0 := by
    refine List.sum_eq_zero fun e he => ?_
    obtain ⟨pr, hpr, rfl⟩ := List.mem_map.mp he
    obtain ⟨hprm, hmod⟩ := List.mem_filter.mp hpr
    simp [hnt pr hprm (of_decide_eq_true hmod)]
  omega

/-- Under `FIX_ZERO_DEFAULT` and `FIX_SPEND_NONCE`, with receipts bound to one origin and without
a forgery, the sum of refunds credited for a presentation under an uncorrupted key is at most
`spend + maxTopUp` (relying on `Deployment.applyUpdate`'s unconditional `(presentation, amount)`
idempotency). -/
theorem credited_le_cap_of_nonce (h : Inv D s a) (hf : a.forged = false)
    (hz : D.fixes.zeroDefault = true) (hn : D.fixes.spendNonce = true)
    (hfix : D.fixes.origin = true ∨ Function.Injective D.keyOf)
    (pr : Presentation M R Nf T) (hk : D.keyOf pr.origin ∉ a.corrupted) :
    s.credited pr ≤
      pr.receipt.spent.params.spend.val + pr.receipt.spent.params.maxTopUp.val := by
  have hdefault : ∀ u ∈ s.updates, u.byRP = false → u.amount.val = 0 := by
    intro u hu hb
    rw [h.update_default u hu hb]
    simp [Deployment.defaultRefund, hz]
  by_cases hex : ∃ u ∈ s.updates, u.presentation = pr ∧ u.byRP = true
  · obtain ⟨u, hu, rfl, hb⟩ := hex
    obtain ⟨g₀, hg₀, hkey₀, hrec₀, hamt₀⟩ := h.update_auth hf u hu hb hk
    have hle : s.credited u.presentation ≤ u.amount.val := by
      refine h.credited_le _ fun v hv hvp => ?_
      by_cases hvb : v.byRP = true
      · right
        obtain ⟨g, hg, hkey, hrec, hamt⟩ := h.update_auth hf v hv hvb (by rw [hvp]; exact hk)
        rw [← hamt, ← hamt₀, h.grant_unique hn hfix hg hg₀ (by rw [hkey, hkey₀, hvp])
          (by rw [hrec, hrec₀, hvp])]
      · exact Or.inl (hdefault v hv (by simpa using hvb))
    exact hle.trans (h.update_cap u hu)
  · have hle : s.credited pr ≤ 0 := h.credited_le pr fun u hu hup => by
      left
      refine hdefault u hu ?_
      by_contra hb
      exact hex ⟨u, hu, hup, by simpa using hb⟩
    omega

/-- Under `FIX_ONE_UPDATE`, no presentation is credited beyond `spend + maxTopUp`. -/
theorem not_creditedOutOfBounds (h : Inv D s a) (ho : D.fixes.oneUpdate = true) :
    ¬CreditedOutOfBounds s := by
  rintro ⟨pr, -, hbad⟩
  exact not_lt.mpr (h.credited_le_cap_of_oneUpdate ho pr) hbad

/-- Under `FIX_ONE_UPDATE`, total refunds never exceed `∑ (spend + maxTopUp)`. -/
theorem not_totalRefundExceedsCap (h : Inv D s a) (ho : D.fixes.oneUpdate = true) :
    ¬TotalRefundExceedsCap s :=
  not_lt.mpr (h.total_refund_le_total_spend_add_topUp ho)

/-- Under `FIX_ONE_UPDATE` and `State.NoTopUp`, total refunds never exceed total spends. -/
theorem not_totalRefundExceedsSpend (h : Inv D s a) (ho : D.fixes.oneUpdate = true)
    (hnt : s.NoTopUp) : ¬TotalRefundExceedsSpend s :=
  not_lt.mpr (h.total_refund_le_total_spend ho hnt)

/-- Under `FIX_ZERO_DEFAULT` and `FIX_SPEND_NONCE`, with receipts bound to one origin and without
a forgery, no presentation under an uncorrupted key is credited beyond `spend + maxTopUp`. -/
theorem not_uncorruptedCreditedOutOfBounds (h : Inv D s a) (hf : a.forged = false)
    (hz : D.fixes.zeroDefault = true) (hn : D.fixes.spendNonce = true)
    (hfix : D.fixes.origin = true ∨ Function.Injective D.keyOf) :
    ¬UncorruptedCreditedOutOfBounds D s a := by
  rintro ⟨pr, -, hk, hbad⟩
  exact not_lt.mpr (h.credited_le_cap_of_nonce hf hz hn hfix pr hk) hbad

end Inv

/-! ### The experiments -/

section Games

variable [DecidableEq I] (D : Deployment I M R) (auth : AuthScheme I K P (Msg M R Nf T) T)
  (A : Adversary K P M R Nf T β)

/-- The adversary wins when a Moderator accepts a nullifier twice. -/
def S5_game : Experiment := exp D auth (fun s _ => decide (NullifierReuse s)) A

/-- The adversary wins when a Moderator accepts, under an uncorrupted key, a presentation that
answers no challenge of any Relying Party sharing that key. -/
def spend_context_game : Experiment :=
  exp D auth (fun s a => decide (UnbackedPresentation D s a)) A

/-- The adversary wins when a Moderator accepts, under an uncorrupted key, a presentation that
answers no challenge issued by its exact origin. -/
def spend_context_exact_game : Experiment :=
  exp D auth (fun s a => decide (UnbackedPresentationExact D s a)) A

/-- *Tag-exact* S7 experiment: the adversary wins when a Relying Party with an uncorrupted key
opens a session on a receipt whose exact `(spent, tag)` pair was not issued for a presentation
under that key index. -/
def S7_game : Experiment := exp D auth (fun s a => decide (UnbackedSession D s a)) A

/-- *Tag-exact, exact-origin* S7 experiment: the adversary wins when a Relying Party with an
uncorrupted key opens a session on a receipt not issued for a presentation of that exact Relying
Party. -/
def S7_exact_game : Experiment := exp D auth (fun s a => decide (UnbackedSessionExact D s a)) A

/-- *Payload-level* S7 experiment: the adversary wins when a Relying Party with an uncorrupted key
opens a session on a receipt whose `spent` payload matches no presentation under that key index. -/
def S7_payload_game : Experiment := exp D auth (fun s a => decide (UnbackedSessionPayload D s a)) A

/-- The adversary wins when a Relying Party opens two sessions on the same `spent` receipt
payload `(q.rp, q.receipt.spent)`. -/
def S8_game : Experiment := exp D auth (fun s _ => decide (ReceiptReuse s)) A

/-- The adversary wins when a Relying Party with an uncorrupted key opens two sessions carrying the
same nullifier `(q.rp, q.receipt.spent.nf)`. -/
def S8_nullifier_game : Experiment :=
  exp D auth (fun s a => decide (SessionNullifierReuse D s a)) A

/-- The adversary wins when two Relying Parties with uncorrupted keys open sessions on one
receipt. -/
def S9_game : Experiment := exp D auth (fun s a => decide (SharedReceipt D s a)) A

/-- The adversary wins when a presentation under an uncorrupted key is credited a positive refund
(`State.credited`) beyond every refund granted for its receipt by any Relying Party sharing its
key. -/
def S10_game : Experiment := exp D auth (fun s a => decide (ExcessRefund D s a)) A

/-- Exact-origin S10 experiment: the adversary wins when a presentation under an uncorrupted key is
credited a positive refund beyond every refund granted for its receipt by `pr.origin` itself. -/
def S10_exact_game : Experiment := exp D auth (fun s a => decide (ExcessRefundExact D s a)) A

/-- The adversary wins when `State.credited pr` exceeds *some* grant by `pr.origin` for
`pr.receipt` under an uncorrupted key. -/
def strict_revocation_game : Experiment :=
  exp D auth (fun s a => decide (StrictRevocationViolation D s a)) A

/-- The adversary wins when `State.maxCredited pr` exceeds *some* grant by `pr.origin` for
`pr.receipt` under an uncorrupted key (for instance, upgrading a `0` revocation to a positive
refund). -/
def max_revocation_game : Experiment :=
  exp D auth (fun s a => decide (MaxRevocationViolation D s a)) A

/-- The adversary wins when a Moderator makes, on a refund context under an uncorrupted key, an
update for a refund that no Relying Party sharing that key granted. -/
def S10b_game : Experiment := exp D auth (fun s a => decide (UngrantedRefund D s a)) A

/-- Exact-origin S10b experiment: the adversary wins when a Moderator makes, on a refund context
under an uncorrupted key, an update for a refund that the presentation's exact origin did not
grant. -/
def S10b_exact_game : Experiment := exp D auth (fun s a => decide (UngrantedRefundExact D s a)) A

/-- The adversary wins when some presentation receives more than one recorded update. -/
def multiple_updates_game : Experiment := exp D auth (fun s _ => decide (MultipleUpdates s)) A

/-- The adversary wins when a Moderator makes an update for an unknown presentation or exceeding
`spend + maxTopUp`. -/
def refund_cap_game : Experiment := exp D auth (fun s _ => decide (RefundOutOfBounds s)) A

/-- The adversary wins when `State.credited` for some presentation exceeds `spend + maxTopUp`. -/
def credited_cap_game : Experiment := exp D auth (fun s _ => decide (CreditedOutOfBounds s)) A

/-- The adversary wins when `State.credited` for some presentation under an uncorrupted key exceeds
`spend + maxTopUp`. -/
def credited_cap_nonce_game : Experiment :=
  exp D auth (fun s a => decide (UncorruptedCreditedOutOfBounds D s a)) A

/-- The adversary wins when the sum of all refunds credited exceeds the sum of `spend + maxTopUp`
over all accepted presentations. -/
def refund_conservation_game : Experiment :=
  exp D auth (fun s _ => decide (TotalRefundExceedsCap s)) A

/-- The adversary wins when every accepted presentation has `maxTopUp = 0` (`State.NoTopUp`) yet
the sum of all refunds credited exceeds the sum of all spends. -/
def refund_conservation_noTopUp_game : Experiment :=
  exp D auth (fun s _ => decide (s.NoTopUp ∧ TotalRefundExceedsSpend s)) A

/-- The adversary wins when, at Moderator `m`, total refunds credited exceed
`s.modSpent m + s.modTopUp m`. -/
def mod_refund_conservation_game (m : M) : Experiment :=
  exp D auth (fun s _ => decide (ModRefundExceedsCap s m)) A

/-- The adversary wins when every accepted presentation at Moderator `m` has `maxTopUp = 0` yet
total refunds credited at `m` exceed `s.modSpent m`. -/
def mod_refund_conservation_noTopUp_game (m : M) : Experiment :=
  exp D auth (fun s _ => decide (s.ModNoTopUp m ∧ ModRefundExceedsSpend s m)) A

end Games

/-! ### The theorems -/

section Theorems

variable [DecidableEq I] (D : Deployment I M R) (auth : AuthScheme I K P (Msg M R Nf T) T)
  (A : Adversary K P M R Nf T β)

/-- An event that the invariant excludes has probability zero. -/
theorem pr_exp_eq_zero_of_inv {bad : State M R Nf T → AState I K M R Nf T → Prop}
    [∀ s a, Decidable (bad s a)] (h : ∀ s a, Inv D s a → ¬bad s a) :
    Pr[exp D auth (fun s a => decide (bad s a)) A] = 0 :=
  pr_exp_eq_zero fun _ hz => decide_eq_false (h _ _ (inv_of_mem_support hz))

/-- An event that the invariant excludes as long as no strong forgery is accepted is at most as
likely as a strong forgery by the reduction. -/
theorem pr_exp_le_ufAdv_of_inv {bad : State M R Nf T → AState I K M R Nf T → Prop}
    [∀ s a, Decidable (bad s a)] (h : ∀ s a, Inv D s a → a.forged = false → ¬bad s a) :
    Pr[exp D auth (fun s a => decide (bad s a)) A] ≤ auth.ufAdv (D.reduction A) :=
  pr_exp_le_ufAdv fun z hz hbad => by
    by_contra hf
    exact h _ _ (inv_of_mem_support hz) (by simpa using hf) (of_decide_eq_true hbad)

/-- An event that the invariant excludes as long as no existential (value-fresh) forgery is
accepted is at most as likely as an existential forgery by the reduction. -/
theorem pr_exp_le_eufAdv_of_inv {bad : State M R Nf T → AState I K M R Nf T → Prop}
    [∀ s a, Decidable (bad s a)] (h : ∀ s a, Inv D s a → a.eufForged = false → ¬bad s a) :
    Pr[exp D auth (fun s a => decide (bad s a)) A] ≤ auth.eufAdv (D.reduction A) :=
  pr_exp_le_eufAdv fun z hz hbad => by
    by_contra he
    exact h _ _ (inv_of_mem_support hz) (by simpa using he) (of_decide_eq_true hbad)

/-- **S5: a nullifier is accepted once by a Moderator.** For every authenticator and every
adversary, with any rules in force, no Moderator accepts the same nullifier twice. -/
theorem S5_game_eq_zero : Pr[S5_game D auth A] = 0 :=
  pr_exp_eq_zero_of_inv D auth A fun _ _ h => h.not_nullifierReuse

/-- **Spend contexts are authentic (up to shared key).** A Moderator accepts a presentation, under
an uncorrupted key, only for the parameters and spend context of a challenge that a Relying Party
sharing its key issued, except with the probability of a strong forgery. For attribution to the
exact origin `pr.origin`, see `spend_context_exact_game_le`. -/
theorem spend_context_game_le :
    Pr[spend_context_game D auth A] ≤ auth.ufAdv (D.reduction A) :=
  pr_exp_le_ufAdv_of_inv D auth A fun _ _ h hf => h.not_unbackedPresentation hf

/-- **Spend contexts are authentic (exact origin).** Under `FIX_ORIGIN` or per-Relying-Party keys,
a Moderator accepts a presentation under an uncorrupted key only for a challenge issued by
`pr.origin` itself, except with the probability of a strong forgery. -/
theorem spend_context_exact_game_le
    (hfix : D.fixes.origin = true ∨ Function.Injective D.keyOf) :
    Pr[spend_context_exact_game D auth A] ≤ auth.ufAdv (D.reduction A) :=
  pr_exp_le_ufAdv_of_inv D auth A fun _ _ h hf => h.not_unbackedPresentationExact hf hfix

/-- **S7 (tag-exact, up to shared key): receipts are authentic.** A Relying Party whose key is not
corrupted opens a session only on an exact receipt (`pr.receipt = q.receipt`, including its tag)
that its Moderator issued for a presentation of a Relying Party sharing its key, except with the
probability of a strong forgery (`ufAdv`). This says nothing about a Relying Party sharing its key
with a corrupted one. See `S7_exact_game_le` for exact-origin attribution and `S7_payload_game_le`
for the payload-level bound using only `eufAdv`. -/
theorem S7_game_le : Pr[S7_game D auth A] ≤ auth.ufAdv (D.reduction A) :=
  pr_exp_le_ufAdv_of_inv D auth A fun _ _ h hf => h.not_unbackedSession hf

/-- **S7 (tag-exact, exact origin).** Under `FIX_ORIGIN` or per-Relying-Party keys, a Relying Party
with an uncorrupted key opens a session only on the exact receipt of a presentation made for that
Relying Party itself, except with the probability of a strong forgery. -/
theorem S7_exact_game_le (hfix : D.fixes.origin = true ∨ Function.Injective D.keyOf) :
    Pr[S7_exact_game D auth A] ≤ auth.ufAdv (D.reduction A) :=
  pr_exp_le_ufAdv_of_inv D auth A fun _ _ h hf => h.not_unbackedSessionExact hf hfix

/-- **S7 (payload-level): receipt payloads require only existential unforgeability.** A Relying
Party with an uncorrupted key opens a session only on a receipt whose `spent` payload matches a
presentation of a Relying Party sharing its key (possibly with a mauled tag), except with the
probability of an existential forgery (`eufAdv`). -/
theorem S7_payload_game_le : Pr[S7_payload_game D auth A] ≤ auth.eufAdv (D.reduction A) :=
  pr_exp_le_eufAdv_of_inv D auth A fun _ _ h he => h.not_unbackedSessionPayload he

/-- **S8: one receipt payload, one session.** Under `FIX_SPEND_NONCE`, for every authenticator and
every adversary, no Relying Party opens two sessions on the same `spent` receipt payload
`(q.rp, q.receipt.spent)`. (This checks the full `Spent` record, not `(q.rp, q.receipt.spent.nf)`;
see `S8_nullifier_game_le` for nullifier-level uniqueness.) -/
theorem S8_game_eq_zero (hn : D.fixes.spendNonce = true) : Pr[S8_game D auth A] = 0 :=
  pr_exp_eq_zero_of_inv D auth A fun _ _ h => h.not_receiptReuse hn

/-- **S8 (nullifier-level): one nullifier, one session per uncorrupted Relying Party.** Under
`FIX_SPEND_NONCE`, no Relying Party with an uncorrupted key opens two sessions carrying the same
nullifier, except with the probability of an existential forgery (`eufAdv`, hence also `ufAdv` by
`AuthScheme.eufAdv_le_ufAdv`). -/
theorem S8_nullifier_game_le (hn : D.fixes.spendNonce = true) :
    Pr[S8_nullifier_game D auth A] ≤ auth.eufAdv (D.reduction A) :=
  pr_exp_le_eufAdv_of_inv D auth A fun _ _ h he => h.not_sessionNullifierReuse he hn

/-- **S9: a receipt is bound to one origin.** If either `FIX_ORIGIN` is in force or each Relying
Party has its own key, two Relying Parties with uncorrupted keys do not open sessions on one
receipt, except with the probability of a strong forgery. -/
theorem S9_game_le (hfix : D.fixes.origin = true ∨ Function.Injective D.keyOf) :
    Pr[S9_game D auth A] ≤ auth.ufAdv (D.reduction A) :=
  pr_exp_le_ufAdv_of_inv D auth A fun _ _ h hf => hfix.elim
    (fun ho => h.not_sharedReceipt_of_origin ho) fun hinj =>
    h.not_sharedReceipt_of_injective hf hinj

/-- Under `FIX_ORIGIN`, the bound of S9 is zero: each Relying Party checks the origin itself. -/
theorem S9_game_eq_zero (ho : D.fixes.origin = true) : Pr[S9_game D auth A] = 0 :=
  pr_exp_eq_zero_of_inv D auth A fun _ _ h => h.not_sharedReceipt_of_origin ho

/-- **S10 (up to shared key, with `FIX_ONE_UPDATE`).** Under `FIX_ZERO_DEFAULT` and
`FIX_ONE_UPDATE`, a presentation under an uncorrupted key is credited `0` or at most *some* refund
granted for its receipt by a Relying Party sharing its key, except with the probability of a strong
forgery. In particular, it is credited `0` when *every* grant for that receipt (from any Relying
Party sharing its key) is zero, or none exists. Without `FIX_ORIGIN` (with shared keys) or without
`FIX_SPEND_NONCE`, a second positive grant can override a zero grant; see `S10_exact_game_le` and
`strict_revocation_game_le`. -/
theorem S10_game_le (hz : D.fixes.zeroDefault = true) (ho : D.fixes.oneUpdate = true) :
    Pr[S10_game D auth A] ≤ auth.ufAdv (D.reduction A) :=
  pr_exp_le_ufAdv_of_inv D auth A fun _ _ h hf => h.not_excessRefund hf hz (Or.inl ho)

/-- **S10 without `FIX_ONE_UPDATE`.** Under `FIX_ZERO_DEFAULT` and `FIX_SPEND_NONCE`, with receipts
bound to one origin (`FIX_ORIGIN` or injective `keyOf`), `S10_game` is bounded by `ufAdv`: one
receipt has at most one session and one grant, so every update carries that grant or `0`.

Caveats: (a) this critically relies on `Deployment.applyUpdate`'s unconditional
`(presentation, amount)` idempotency (and ignores duplication of the change balance `c - s` if
both a `0` default update and a positive update are recorded); (b) `State.credited` (`sum`)
over-approximates single-nullifier VOLE-ACT/EC-ACT updates, which yield `State.maxCredited` (see
`max_revocation_game_le` and `multiple_updates_game_eq_zero`). -/
theorem S10_game_nonce_le (hz : D.fixes.zeroDefault = true)
    (hn : D.fixes.spendNonce = true)
    (hfix : D.fixes.origin = true ∨ Function.Injective D.keyOf) :
    Pr[S10_game D auth A] ≤ auth.ufAdv (D.reduction A) :=
  pr_exp_le_ufAdv_of_inv D auth A fun _ _ h hf => h.not_excessRefund hf hz (Or.inr ⟨hn, hfix⟩)

/-- **S10 (exact origin).** Under `FIX_ZERO_DEFAULT`, origin binding, and either `FIX_ONE_UPDATE`
or `FIX_SPEND_NONCE`, a presentation under an uncorrupted key is credited `0` or at most some
refund granted for its receipt by `pr.origin` itself, except with the probability of a strong
forgery. -/
theorem S10_exact_game_le (hz : D.fixes.zeroDefault = true)
    (horig : D.fixes.origin = true ∨ Function.Injective D.keyOf)
    (hupd : D.fixes.oneUpdate = true ∨ D.fixes.spendNonce = true) :
    Pr[S10_exact_game D auth A] ≤ auth.ufAdv (D.reduction A) :=
  pr_exp_le_ufAdv_of_inv D auth A fun _ _ h hf => h.not_excessRefundExact hf hz horig hupd

/-- **Strict revocation (additive `State.credited`).** Under `FIX_ZERO_DEFAULT`, `FIX_SPEND_NONCE`,
and origin binding, `State.credited pr` never exceeds *any* grant by `pr.origin` for `pr.receipt`
(so a single zero grant enforces zero refund), except with the probability of a strong forgery.
When `FIX_ONE_UPDATE` is off, this relies on `Deployment.applyUpdate`'s `(presentation, amount)`
idempotency. -/
theorem strict_revocation_game_le (hz : D.fixes.zeroDefault = true)
    (hn : D.fixes.spendNonce = true)
    (hfix : D.fixes.origin = true ∨ Function.Injective D.keyOf) :
    Pr[strict_revocation_game D auth A] ≤ auth.ufAdv (D.reduction A) :=
  pr_exp_le_ufAdv_of_inv D auth A fun _ _ h hf ⟨pr, _, hk, g, hg, hrp, hrec, hlt⟩ =>
    not_lt.mpr (h.credited_le_all_grants hf hz hn hfix pr hk g hg hrp hrec) hlt

/-- **Strict revocation (single-nullifier `State.maxCredited`).** Under `FIX_ZERO_DEFAULT`,
`FIX_SPEND_NONCE`, and origin binding, no update recorded for a presentation under an uncorrupted
key exceeds *any* grant by `pr.origin` for `pr.receipt`, except with the probability of a strong
forgery. -/
theorem max_revocation_game_le (hz : D.fixes.zeroDefault = true)
    (hn : D.fixes.spendNonce = true)
    (hfix : D.fixes.origin = true ∨ Function.Injective D.keyOf) :
    Pr[max_revocation_game D auth A] ≤ auth.ufAdv (D.reduction A) :=
  pr_exp_le_ufAdv_of_inv D auth A fun _ _ h hf ⟨pr, _, hk, g, hg, hrp, hrec, hlt⟩ =>
    not_lt.mpr (h.maxCredited_le_all_grants hf hz hn hfix pr hk g hg hrp hrec) hlt

/-- **S10b (up to shared key): refund contexts are authentic.** A Moderator makes an update on a
refund context, for a presentation under an uncorrupted key, only with a refund that a Relying
Party sharing its key granted for the receipt of that presentation, except with the probability of
a strong forgery. See `S10b_exact_game_le` for exact-origin attribution. -/
theorem S10b_game_le : Pr[S10b_game D auth A] ≤ auth.ufAdv (D.reduction A) :=
  pr_exp_le_ufAdv_of_inv D auth A fun _ _ h hf => h.not_ungrantedRefund hf

/-- **S10b (exact origin).** Under `FIX_ORIGIN` or per-Relying-Party keys, an update on a refund
context under an uncorrupted key carries a refund granted by the presentation's exact origin,
except with the probability of a strong forgery. -/
theorem S10b_exact_game_le (hfix : D.fixes.origin = true ∨ Function.Injective D.keyOf) :
    Pr[S10b_exact_game D auth A] ≤ auth.ufAdv (D.reduction A) :=
  pr_exp_le_ufAdv_of_inv D auth A fun _ _ h hf => h.not_ungrantedRefundExact hf hfix

/-- **At most one update per presentation.** Under `FIX_ONE_UPDATE`, for every authenticator and
every adversary (even corrupting every Relying Party), no presentation receives more than one
recorded update. -/
theorem multiple_updates_game_eq_zero (ho : D.fixes.oneUpdate = true) :
    Pr[multiple_updates_game D auth A] = 0 :=
  pr_exp_eq_zero_of_inv D auth A fun _ _ h => h.not_multipleUpdates ho

/-- **Refunds are bounded by `spend + maxTopUp`.** For every authenticator and every adversary,
even one that corrupts every Relying Party, every update is for a presentation the Moderator
accepted, and its 16-bit refund satisfies `amount.val ≤ spend.val + maxTopUp.val`
(`Deployment.CapOk`). -/
theorem refund_cap_game_eq_zero : Pr[refund_cap_game D auth A] = 0 :=
  pr_exp_eq_zero_of_inv D auth A fun _ _ h => h.not_refundOutOfBounds

/-- **Per-presentation refund cap.** Under `FIX_ONE_UPDATE`, for every authenticator and every
adversary, even one that corrupts every Relying Party, the total refund credited to each
presentation is at most `spend + maxTopUp` (and strictly below `2 ^ 16`, by
`Inv.credited_lt_of_oneUpdate`). -/
theorem credited_cap_game_eq_zero (ho : D.fixes.oneUpdate = true) :
    Pr[credited_cap_game D auth A] = 0 :=
  pr_exp_eq_zero_of_inv D auth A fun _ _ h => h.not_creditedOutOfBounds ho

/-- **Per-presentation refund cap without `FIX_ONE_UPDATE`.** Under `FIX_ZERO_DEFAULT` and
`FIX_SPEND_NONCE`, with receipts bound to one origin, `State.credited` for each presentation under
an uncorrupted key stays within `spend + maxTopUp`, except with the probability of a strong
forgery.

Caveats: (a) this relies on `Deployment.applyUpdate`'s unconditional `(presentation, amount)`
idempotency (and ignores duplication of the change balance `c - s`); (b) `State.credited` (`sum`)
over-approximates single-nullifier VOLE-ACT/EC-ACT updates, for which `State.maxCredited` is
unconditionally at most `spend + maxTopUp` (`Inv.maxCredited_le_cap`). -/
theorem credited_cap_nonce_game_le (hz : D.fixes.zeroDefault = true)
    (hn : D.fixes.spendNonce = true)
    (hfix : D.fixes.origin = true ∨ Function.Injective D.keyOf) :
    Pr[credited_cap_nonce_game D auth A] ≤ auth.ufAdv (D.reduction A) :=
  pr_exp_le_ufAdv_of_inv D auth A fun _ _ h hf =>
    h.not_uncorruptedCreditedOutOfBounds hf hz hn hfix

/-- **Aggregate refund cap.** Under `FIX_ONE_UPDATE`, for every authenticator and every adversary,
even one that corrupts every Relying Party, the sum of all refunds credited never exceeds the sum
of `spend + maxTopUp` over all accepted presentations. (When `maxTopUp > 0`, a corrupted Relying
Party can mint up to `maxTopUp` net credits per presentation; see
`refund_conservation_noTopUp_game_eq_zero` for the `maxTopUp = 0` conservation bound.) -/
theorem refund_conservation_game_eq_zero (ho : D.fixes.oneUpdate = true) :
    Pr[refund_conservation_game D auth A] = 0 :=
  pr_exp_eq_zero_of_inv D auth A fun _ _ h => h.not_totalRefundExceedsCap ho

/-- **Aggregate refund conservation without top-ups.** Under `FIX_ONE_UPDATE`, whenever every
accepted presentation has `maxTopUp = 0` (`State.NoTopUp`), the sum of all refunds credited never
exceeds the sum of all spends, even when every Relying Party is corrupted. -/
theorem refund_conservation_noTopUp_game_eq_zero (ho : D.fixes.oneUpdate = true) :
    Pr[refund_conservation_noTopUp_game D auth A] = 0 :=
  pr_exp_eq_zero_of_inv D auth A fun _ _ h ⟨hnt, hbad⟩ =>
    h.not_totalRefundExceedsSpend ho hnt hbad

/-- **Per-Moderator refund cap.** Under `FIX_ONE_UPDATE`, for every Moderator `m`, total refunds
credited at `m` never exceed `s.modSpent m + s.modTopUp m`, even when every Relying Party is
corrupted. -/
theorem mod_refund_conservation_game_eq_zero (ho : D.fixes.oneUpdate = true) (m : M) :
    Pr[mod_refund_conservation_game D auth A m] = 0 :=
  pr_exp_eq_zero_of_inv D auth A fun _ _ h hbad =>
    not_lt.mpr (h.mod_refund_le_mod_spend_add_topUp ho m) hbad

/-- **Per-Moderator refund conservation without top-ups.** Under `FIX_ONE_UPDATE`, for every
Moderator `m`, whenever every accepted presentation at `m` has `maxTopUp = 0`, total refunds
credited at `m` never exceed `s.modSpent m`, even when every Relying Party is corrupted. -/
theorem mod_refund_conservation_noTopUp_game_eq_zero (ho : D.fixes.oneUpdate = true) (m : M) :
    Pr[mod_refund_conservation_noTopUp_game D auth A m] = 0 :=
  pr_exp_eq_zero_of_inv D auth A fun _ _ h ⟨hnt, hbad⟩ =>
    not_lt.mpr (h.mod_refund_le_mod_spend_of_noTopUp ho m hnt) hbad

end Theorems

/-! ### Global and `(ctx, nf)`-keyed S8, cross-RP strict revocation, and three-way splits -/

section ExtendedViolations

variable [DecidableEq I] (D : Deployment I M R) (s : State M R Nf T) (a : AState I K M R Nf T)

/-- Two sessions anywhere in the deployment (even at distinct or corrupted Relying Parties) carry
the same full `Spent` receipt payload. -/
def GlobalReceiptReuse : Prop := ¬(s.sessions.map fun q => q.receipt.spent).Nodup

/-- Decidability of `GlobalReceiptReuse`. -/
instance : Decidable (GlobalReceiptReuse s) := inferInstanceAs (Decidable (¬_))

/-- A single Relying Party opened two sessions carrying the same `(spend_context, nullifier)` pair
`(q.rp, q.receipt.spent.ctx, q.receipt.spent.nf)`, ignoring plaintext `SpendParams`. -/
def CtxNfReuse : Prop :=
  ¬(s.sessions.map fun q => (q.rp, q.receipt.spent.ctx, q.receipt.spent.nf)).Nodup

/-- Decidability of `CtxNfReuse`. -/
instance : Decidable (CtxNfReuse s) := inferInstanceAs (Decidable (¬_))

/-- Two sessions anywhere in the deployment (even at distinct Relying Parties) carry the same
`(spend_context, nullifier)` pair `(q.receipt.spent.ctx, q.receipt.spent.nf)`. -/
def GlobalCtxNfReuse : Prop :=
  ¬(s.sessions.map fun q => (q.receipt.spent.ctx, q.receipt.spent.nf)).Nodup

/-- Decidability of `GlobalCtxNfReuse`. -/
instance : Decidable (GlobalCtxNfReuse s) := inferInstanceAs (Decidable (¬_))

/-- Cross-Relying-Party strict revocation violation (additive `State.credited`): for some
presentation `pr` under an uncorrupted key, *some* Relying Party `g.rp` granted a refund `g` for
`pr.receipt` (with `g.rp`'s key uncorrupted unless `FIX_ORIGIN` is in force), yet `s.credited pr`
exceeds `g.amount.val`. -/
def StrictRevocationAnyRP : Prop :=
  ∃ pr ∈ s.presented, D.keyOf pr.origin ∉ a.corrupted ∧
    ∃ g ∈ s.grants, (D.fixes.origin = true ∨ D.keyOf g.rp ∉ a.corrupted) ∧
      g.receipt = pr.receipt ∧ g.amount.val < s.credited pr

/-- Decidability of `StrictRevocationAnyRP`. -/
instance : Decidable (StrictRevocationAnyRP D s a) :=
  inferInstanceAs (Decidable (∃ pr ∈ s.presented, _))

end ExtendedViolations

namespace Inv

variable {D : Deployment I M R} {s : State M R Nf T} {a : AState I K M R Nf T}

/-- Under `FIX_SPEND_NONCE` and `FIX_ORIGIN`, no two sessions anywhere in the deployment share a
`Spent` receipt payload: `FIX_ORIGIN` identifies the Relying Party and `FIX_SPEND_NONCE` forces
distinct nonces per Relying Party. -/
theorem not_globalReceiptReuse (h : Inv D s a) (hn : D.fixes.spendNonce = true)
    (ho : D.fixes.origin = true) : ¬GlobalReceiptReuse s := by
  intro hbad
  apply hbad
  refine ((h.session_nonce hn).of_map _).map_on fun q hq q' hq' hsp => ?_
  have h₁ := h.session_origin ho q hq
  have h₂ := h.session_origin ho q' hq'
  rw [hsp] at h₁
  have hrp : q.rp = q'.rp := Option.some.inj (h₁.symm.trans h₂)
  exact List.inj_on_of_nodup_map (h.session_nonce hn) hq hq' (Prod.ext hrp (by rw [hsp]))

/-- Under `FIX_SPEND_NONCE` and without an authenticator tag collision, no Relying Party opens two
sessions with the same `(ctx, nf)` pair: both `ctx` values come from logged challenges, so equal
tags force equal `SpendParams` and hence equal nonces. -/
theorem not_ctxNfReuse [DecidableEq I] (h : Inv D s a) (hcl : ChallengeLogged D s a)
    (hcol : a.collided = false) (hn : D.fixes.spendNonce = true) : ¬CtxNfReuse s := by
  intro hbad
  apply hbad
  refine ((h.session_nonce hn).of_map _).map_on fun q hq q' hq' heq => ?_
  obtain ⟨hrp, hctx, -⟩ := by
    simpa only [Prod.mk.injEq] using heq
  obtain ⟨c, hc, -, hcp, hcctx⟩ := h.session_issued hn q hq
  obtain ⟨c', hc', -, hc'p, hc'ctx⟩ := h.session_issued hn q' hq'
  have hval := (Auth.State.eq_of_collided_eq_false hcol (hcl c hc) (hcl c' hc')
    (by dsimp only; rw [hcctx, hc'ctx, hctx])).2
  have hp : q.receipt.spent.params = q'.receipt.spent.params :=
    hcp.symm.trans ((Msg.spend.inj hval).trans hc'p)
  exact List.inj_on_of_nodup_map (h.session_nonce hn) hq hq' (Prod.ext hrp (by rw [hp]))

/-- Under `FIX_SPEND_NONCE`, origin binding (`FIX_ORIGIN` or injective `keyOf`), and without an
authenticator tag collision, no two sessions anywhere in the deployment share `(ctx, nf)`. (Origin
binding is needed because `Deployment.nextParams` uses a per-Relying-Party counter nonce modulo
`2 ^ 256` rather than a single global counter.) -/
theorem not_globalCtxNfReuse [DecidableEq I] (h : Inv D s a) (hcl : ChallengeLogged D s a)
    (hcol : a.collided = false) (hn : D.fixes.spendNonce = true)
    (hfix : D.fixes.origin = true ∨ Function.Injective D.keyOf) : ¬GlobalCtxNfReuse s := by
  intro hbad
  apply hbad
  refine ((h.session_nonce hn).of_map _).map_on fun q hq q' hq' heq => ?_
  have hctx : q.receipt.spent.ctx = q'.receipt.spent.ctx := (Prod.mk.inj heq).1
  obtain ⟨c, hc, hcrp, hcp, hcctx⟩ := h.session_issued hn q hq
  obtain ⟨c', hc', hc'rp, hc'p, hc'ctx⟩ := h.session_issued hn q' hq'
  obtain ⟨hkey, hval⟩ := Auth.State.eq_of_collided_eq_false hcol (hcl c hc) (hcl c' hc')
    (by dsimp only; rw [hcctx, hc'ctx, hctx])
  have hp : q.receipt.spent.params = q'.receipt.spent.params :=
    hcp.symm.trans ((Msg.spend.inj hval).trans hc'p)
  have hrp : q.rp = q'.rp := by
    rcases hfix with ho | hinj
    · have h₁ := h.session_origin ho q hq
      have h₂ := h.session_origin ho q' hq'
      rw [hp] at h₁
      exact Option.some.inj (h₁.symm.trans h₂)
    · dsimp only at hkey
      exact hcrp ▸ hc'rp ▸ hinj hkey
  exact List.inj_on_of_nodup_map (h.session_nonce hn) hq hq' (Prod.ext hrp (by rw [hp]))

/-- Under `FIX_ZERO_DEFAULT`, `FIX_SPEND_NONCE`, origin binding, and without a strong forgery,
`StrictRevocationAnyRP` cannot occur: any qualifying grant `g` for `pr.receipt` must come from
`pr.origin` itself. -/
theorem not_strictRevocationAnyRP (h : Inv D s a) (hf : a.forged = false)
    (hz : D.fixes.zeroDefault = true) (hn : D.fixes.spendNonce = true)
    (hfix : D.fixes.origin = true ∨ Function.Injective D.keyOf) :
    ¬StrictRevocationAnyRP D s a := by
  rintro ⟨pr, hpr, hk, g, hg, hgk, hrec, hlt⟩
  have hsess : (⟨g.rp, g.receipt⟩ : Session M R Nf T) ∈ s.sessions := h.session_of_mem_grants hg
  have hrp : g.rp = pr.origin := by
    rcases hfix with ho | hinj
    · have h₁ := h.session_origin ho _ hsess
      have h₂ := h.presented_origin ho pr hpr
      dsimp only at h₁
      rw [hrec] at h₁
      exact Option.some.inj (h₁.symm.trans h₂)
    · rcases hgk with ho | hgk
      · have h₁ := h.session_origin ho _ hsess
        have h₂ := h.presented_origin ho pr hpr
        dsimp only at h₁
        rw [hrec] at h₁
        exact Option.some.inj (h₁.symm.trans h₂)
      · obtain ⟨pr', hpr', hkey', hrec'⟩ := h.session_auth hf _ hsess hgk
        dsimp only at hkey' hrec'
        have hpreq : pr' = pr := List.inj_on_of_nodup_map h.presented_nodup hpr' hpr
          (by rw [hrec', hrec])
        subst hpreq
        exact (hinj hkey').symm
  exact not_lt.mpr (h.credited_le_all_grants hf hz hn hfix pr hk g hg hrp hrec) hlt

end Inv

section ExtendedTheorems

variable [DecidableEq I] (D : Deployment I M R) (auth : AuthScheme I K P (Msg M R Nf T) T)
  (A : Adversary K P M R Nf T β)

/-- Global S8 experiment: the adversary wins when two sessions anywhere in the deployment carry the
same `Spent` receipt payload. -/
def S8_global_game : Experiment := exp D auth (fun s _ => decide (GlobalReceiptReuse s)) A

/-- Per-Relying-Party `(ctx, nf)`-keyed S8 experiment: the adversary wins when one Relying Party
opens two sessions with the same `(spend_context, nullifier)` pair. -/
def S8_ctx_game : Experiment := exp D auth (fun s _ => decide (CtxNfReuse s)) A

/-- Global `(ctx, nf)`-keyed S8 experiment: the adversary wins when two sessions anywhere in the
deployment carry the same `(spend_context, nullifier)` pair. -/
def S8_global_ctx_game : Experiment := exp D auth (fun s _ => decide (GlobalCtxNfReuse s)) A

/-- Cross-Relying-Party strict revocation experiment: the adversary wins when `State.credited pr`
exceeds a grant for `pr.receipt` issued by any Relying Party (uncorrupted unless `FIX_ORIGIN` is
on). -/
def strict_revocation_any_rp_game : Experiment :=
  exp D auth (fun s a => decide (StrictRevocationAnyRP D s a)) A

/-- An event excluded by `Inv` and `ChallengeLogged` whenever no tag collision occurred is at most
as likely as a tag collision by the reduction. -/
theorem pr_exp_le_collAdv_of_inv {bad : State M R Nf T → AState I K M R Nf T → Prop}
    [∀ s a, Decidable (bad s a)]
    (h : ∀ s a, Inv D s a → ChallengeLogged D s a → a.collided = false → ¬bad s a) :
    Pr[exp D auth (fun s a => decide (bad s a)) A] ≤ auth.collAdv (D.reduction A) :=
  pr_exp_le_collAdv fun z hz hbad => by
    by_contra hc
    exact h _ _ (inv_of_mem_support hz) (challengeLogged_of_mem_support hz)
      (by simpa using hc) (of_decide_eq_true hbad)

/-- **S8 (global, full `Spent` payload).** Under `FIX_SPEND_NONCE` and `FIX_ORIGIN`, no two sessions
anywhere in the deployment share a `Spent` receipt payload (violation probability zero). -/
theorem S8_global_game_eq_zero (hn : D.fixes.spendNonce = true) (ho : D.fixes.origin = true) :
    Pr[S8_global_game D auth A] = 0 :=
  pr_exp_eq_zero_of_inv D auth A fun _ _ h => h.not_globalReceiptReuse hn ho

/-- **S8 (per-Relying-Party, `(ctx, nf)`-keyed).** Under `FIX_SPEND_NONCE`, no Relying Party
(including a corrupted one) opens two sessions with the same `(spend_context, nullifier)` pair,
except with probability at most `auth.collAdv (D.reduction A)`. Note that `collAdv` is an
**undischarged, known-key** collision-resistance assumption (includes corrupted-key `issue` /
`forge` queries after `corrupt` reveals `K`; not implied by PRF security or SUF-CMA; trivially
broken on CBC-MAC, CMAC, or GMAC once any single key is corrupted; see `AuthScheme.collAdv`). -/
theorem S8_ctx_game_le (hn : D.fixes.spendNonce = true) :
    Pr[S8_ctx_game D auth A] ≤ auth.collAdv (D.reduction A) :=
  pr_exp_le_collAdv_of_inv D auth A fun _ _ h hcl hc => h.not_ctxNfReuse hcl hc hn

/-- **S8 (global, `(ctx, nf)`-keyed).** Under `FIX_SPEND_NONCE` and origin binding (`FIX_ORIGIN` or
injective `keyOf`), no two sessions anywhere in the deployment (including at corrupted Relying
Parties) share `(spend_context, nullifier)`, except with probability at most
`auth.collAdv (D.reduction A)`. Note that `collAdv` is an **undischarged, known-key**
collision-resistance assumption (includes corrupted-key `issue` / `forge` queries after `corrupt`
reveals `K`; not implied by PRF security or SUF-CMA; trivially broken on CBC-MAC, CMAC, or GMAC once
any single key is corrupted; see `AuthScheme.collAdv`). -/
theorem S8_global_ctx_game_le (hn : D.fixes.spendNonce = true)
    (hfix : D.fixes.origin = true ∨ Function.Injective D.keyOf) :
    Pr[S8_global_ctx_game D auth A] ≤ auth.collAdv (D.reduction A) :=
  pr_exp_le_collAdv_of_inv D auth A fun _ _ h hcl hc => h.not_globalCtxNfReuse hcl hc hn hfix

/-- **Cross-Relying-Party strict revocation.** Under `FIX_ZERO_DEFAULT`, `FIX_SPEND_NONCE`, and
origin binding, for any presentation `pr` under an uncorrupted key, `State.credited pr` never
exceeds a grant for `pr.receipt` issued by *any* Relying Party (whose key is uncorrupted when
`FIX_ORIGIN` is off), except with the probability of a strong forgery. -/
theorem strict_revocation_any_rp_game_le (hz : D.fixes.zeroDefault = true)
    (hn : D.fixes.spendNonce = true)
    (hfix : D.fixes.origin = true ∨ Function.Injective D.keyOf) :
    Pr[strict_revocation_any_rp_game D auth A] ≤ auth.ufAdv (D.reduction A) :=
  pr_exp_le_ufAdv_of_inv D auth A fun _ _ h hf => h.not_strictRevocationAnyRP hf hz hn hfix

/-- Three-way forgery split of `spend_context_game_le` into fresh-tag forgery, cross-role reuse,
and same-role rebinding. -/
theorem spend_context_game_split :
    Pr[spend_context_game D auth A] ≤
      auth.freshAdv (D.reduction A) + auth.crossRoleAdv Msg.role (D.reduction A) +
        auth.rebindAdv Msg.role (D.reduction A) :=
  (spend_context_game_le D auth A).trans (auth.ufAdv_le_split Msg.role (D.reduction A))

/-- Three-way forgery split of `spend_context_exact_game_le`. -/
theorem spend_context_exact_game_split
    (hfix : D.fixes.origin = true ∨ Function.Injective D.keyOf) :
    Pr[spend_context_exact_game D auth A] ≤
      auth.freshAdv (D.reduction A) + auth.crossRoleAdv Msg.role (D.reduction A) +
        auth.rebindAdv Msg.role (D.reduction A) :=
  (spend_context_exact_game_le D auth A hfix).trans (auth.ufAdv_le_split Msg.role (D.reduction A))

/-- Three-way forgery split of `S7_game_le`. -/
theorem S7_game_split :
    Pr[S7_game D auth A] ≤
      auth.freshAdv (D.reduction A) + auth.crossRoleAdv Msg.role (D.reduction A) +
        auth.rebindAdv Msg.role (D.reduction A) :=
  (S7_game_le D auth A).trans (auth.ufAdv_le_split Msg.role (D.reduction A))

/-- Three-way forgery split of `S7_exact_game_le`. -/
theorem S7_exact_game_split (hfix : D.fixes.origin = true ∨ Function.Injective D.keyOf) :
    Pr[S7_exact_game D auth A] ≤
      auth.freshAdv (D.reduction A) + auth.crossRoleAdv Msg.role (D.reduction A) +
        auth.rebindAdv Msg.role (D.reduction A) :=
  (S7_exact_game_le D auth A hfix).trans (auth.ufAdv_le_split Msg.role (D.reduction A))

/-- Three-way forgery split of `S9_game_le`. -/
theorem S9_game_split (hfix : D.fixes.origin = true ∨ Function.Injective D.keyOf) :
    Pr[S9_game D auth A] ≤
      auth.freshAdv (D.reduction A) + auth.crossRoleAdv Msg.role (D.reduction A) +
        auth.rebindAdv Msg.role (D.reduction A) :=
  (S9_game_le D auth A hfix).trans (auth.ufAdv_le_split Msg.role (D.reduction A))

/-- Three-way forgery split of `S10_game_le`. -/
theorem S10_game_split (hz : D.fixes.zeroDefault = true) (ho : D.fixes.oneUpdate = true) :
    Pr[S10_game D auth A] ≤
      auth.freshAdv (D.reduction A) + auth.crossRoleAdv Msg.role (D.reduction A) +
        auth.rebindAdv Msg.role (D.reduction A) :=
  (S10_game_le D auth A hz ho).trans (auth.ufAdv_le_split Msg.role (D.reduction A))

/-- Three-way forgery split of `S10_game_nonce_le`. -/
theorem S10_game_nonce_split (hz : D.fixes.zeroDefault = true)
    (hn : D.fixes.spendNonce = true)
    (hfix : D.fixes.origin = true ∨ Function.Injective D.keyOf) :
    Pr[S10_game D auth A] ≤
      auth.freshAdv (D.reduction A) + auth.crossRoleAdv Msg.role (D.reduction A) +
        auth.rebindAdv Msg.role (D.reduction A) :=
  (S10_game_nonce_le D auth A hz hn hfix).trans (auth.ufAdv_le_split Msg.role (D.reduction A))

/-- Three-way forgery split of `S10_exact_game_le`. -/
theorem S10_exact_game_split (hz : D.fixes.zeroDefault = true)
    (horig : D.fixes.origin = true ∨ Function.Injective D.keyOf)
    (hupd : D.fixes.oneUpdate = true ∨ D.fixes.spendNonce = true) :
    Pr[S10_exact_game D auth A] ≤
      auth.freshAdv (D.reduction A) + auth.crossRoleAdv Msg.role (D.reduction A) +
        auth.rebindAdv Msg.role (D.reduction A) :=
  (S10_exact_game_le D auth A hz horig hupd).trans (auth.ufAdv_le_split Msg.role (D.reduction A))

/-- Three-way forgery split of `strict_revocation_game_le`. -/
theorem strict_revocation_game_split (hz : D.fixes.zeroDefault = true)
    (hn : D.fixes.spendNonce = true)
    (hfix : D.fixes.origin = true ∨ Function.Injective D.keyOf) :
    Pr[strict_revocation_game D auth A] ≤
      auth.freshAdv (D.reduction A) + auth.crossRoleAdv Msg.role (D.reduction A) +
        auth.rebindAdv Msg.role (D.reduction A) :=
  (strict_revocation_game_le D auth A hz hn hfix).trans
    (auth.ufAdv_le_split Msg.role (D.reduction A))

/-- Three-way forgery split of `strict_revocation_any_rp_game_le`. -/
theorem strict_revocation_any_rp_game_split (hz : D.fixes.zeroDefault = true)
    (hn : D.fixes.spendNonce = true)
    (hfix : D.fixes.origin = true ∨ Function.Injective D.keyOf) :
    Pr[strict_revocation_any_rp_game D auth A] ≤
      auth.freshAdv (D.reduction A) + auth.crossRoleAdv Msg.role (D.reduction A) +
        auth.rebindAdv Msg.role (D.reduction A) :=
  (strict_revocation_any_rp_game_le D auth A hz hn hfix).trans
    (auth.ufAdv_le_split Msg.role (D.reduction A))

/-- Three-way forgery split of `max_revocation_game_le`. -/
theorem max_revocation_game_split (hz : D.fixes.zeroDefault = true)
    (hn : D.fixes.spendNonce = true)
    (hfix : D.fixes.origin = true ∨ Function.Injective D.keyOf) :
    Pr[max_revocation_game D auth A] ≤
      auth.freshAdv (D.reduction A) + auth.crossRoleAdv Msg.role (D.reduction A) +
        auth.rebindAdv Msg.role (D.reduction A) :=
  (max_revocation_game_le D auth A hz hn hfix).trans (auth.ufAdv_le_split Msg.role (D.reduction A))

/-- Three-way forgery split of `S10b_game_le`. -/
theorem S10b_game_split :
    Pr[S10b_game D auth A] ≤
      auth.freshAdv (D.reduction A) + auth.crossRoleAdv Msg.role (D.reduction A) +
        auth.rebindAdv Msg.role (D.reduction A) :=
  (S10b_game_le D auth A).trans (auth.ufAdv_le_split Msg.role (D.reduction A))

/-- Three-way forgery split of `S10b_exact_game_le`. -/
theorem S10b_exact_game_split (hfix : D.fixes.origin = true ∨ Function.Injective D.keyOf) :
    Pr[S10b_exact_game D auth A] ≤
      auth.freshAdv (D.reduction A) + auth.crossRoleAdv Msg.role (D.reduction A) +
        auth.rebindAdv Msg.role (D.reduction A) :=
  (S10b_exact_game_le D auth A hfix).trans (auth.ufAdv_le_split Msg.role (D.reduction A))

end ExtendedTheorems

end MoleSpec.Moderation
