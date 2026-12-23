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
value that was not issued, the probability is at most the unforgeability advantage, against the
authenticator in use, of the reduction that plays the protocol (`Deployment.reduction`). A key
that a corrupted Relying Party holds is excluded from every statement that relies on it: with
shared keys, corrupting one Relying Party corrupts all that share its key.

* `S5_game_eq_zero`: a Moderator never accepts a nullifier twice. Probability `0`.
* `spend_context_game_le`: a Moderator accepts a presentation only for a challenge. At most
  `ufAdv`.
* `S7_game_le`: a Relying Party opens a session only on a presentation. At most `ufAdv`.
* `S8_game_eq_zero`: under `FIX_SPEND_NONCE`, a Relying Party never opens two sessions on one
  receipt. Probability `0`.
* `S9_game_le`: under `FIX_ORIGIN`, or with a key for each Relying Party, two Relying Parties
  do not open sessions on one receipt. At most `ufAdv`.
* `S10_game_le`: under `FIX_ZERO_DEFAULT` and `FIX_ONE_UPDATE`, the refunds credited for a
  presentation stay within the grants of its Relying Party. At most `ufAdv`.
* `S10_game_nonce_le`: the same under `FIX_ZERO_DEFAULT` and `FIX_SPEND_NONCE`, when receipts
  are bound to one origin by `FIX_ORIGIN` or by a key for each Relying Party. At most `ufAdv`.
* `S10b_game_le`: a Moderator makes an update on a refund context only for a granted refund.
  At most `ufAdv`.
* `refund_cap_game_eq_zero`: a refund never exceeds the spend or the top-up bound.
  Probability `0`.
* `credited_cap_game_eq_zero`, `refund_conservation_game_eq_zero`: under `FIX_ONE_UPDATE`, the
  total refund credited to each presentation stays within its spend and top-up bound (and fits in
  16 bits), and the sum of all refunds never exceeds the sum of all spends. Probability `0`.
* `credited_cap_nonce_game_le`: under `FIX_ZERO_DEFAULT` and `FIX_SPEND_NONCE`, with receipts
  bound to one origin, the total refund credited to each presentation under an uncorrupted key
  stays within its spend and top-up bound. At most `ufAdv`.

`MoleSpec.Moderation.Necessity` shows that none of the rules named here can be dropped.
-/

@[expose] public section

namespace MoleSpec.Moderation

open Cslib Cslib.Crypto Cslib.Probability

variable {I K P M R Nf T β : Type} [DecidableEq M] [DecidableEq R] [DecidableEq Nf]
  [DecidableEq T]

/-! ### What must not happen -/

/-- The refund credited for a presentation: the sum of the refunds of its updates. -/
def State.credited (s : State M R Nf T) (pr : Presentation M R Nf T) : ℕ :=
  ((s.updates.filter fun u => decide (u.presentation = pr)).map fun u => u.amount.val).sum

omit [DecidableEq M] [DecidableEq R] in
/-- **A capped refund never overflows a 16-bit balance.** Whenever a balance `c` covers the spend
of `p` and `amount` passes `Deployment.CapOk`, the 16-bit update `c.update p.spend.val amount.val`
succeeds and leaves a balance at most `c`. -/
theorem Deployment.CapOk.exists_update_le {amount : U16} {p : SpendParams M R}
    (hcap : Deployment.CapOk amount p) {c : U16} (hc : p.spend ≤ c) :
    ∃ c' : U16, c.update p.spend.val amount.val = some c' ∧ c' ≤ c := by
  have hs : p.spend.val ≤ c.val := hc
  have ha : amount.val ≤ p.spend.val := hcap.1
  have hlt : c.val - p.spend.val + amount.val < 2 ^ 16 := by
    have := c.isLt
    omega
  exact ⟨⟨c.val - p.spend.val + amount.val, hlt⟩,
    Balance.update_eq_some_iff.mpr ⟨hs, hlt, rfl⟩,
    show c.val - p.spend.val + amount.val ≤ c.val by omega⟩

section Violations

variable [DecidableEq I] (D : Deployment I M R) (s : State M R Nf T) (a : AState I K M R Nf T)

/-- A Moderator accepted a nullifier twice. -/
def NullifierReuse : Prop :=
  ¬(s.presented.map fun pr => (pr.receipt.spent.params.moderator, pr.receipt.spent.nf)).Nodup

instance : Decidable (NullifierReuse s) := inferInstanceAs (Decidable (¬_))

/-- A Moderator accepted, under an uncorrupted key, a presentation that answers no challenge of
a Relying Party with that key. -/
def UnbackedPresentation : Prop :=
  ∃ pr ∈ s.presented, D.keyOf pr.origin ∉ a.corrupted ∧
    ¬∃ c ∈ s.challenges, D.keyOf c.rp = D.keyOf pr.origin ∧
      c.params = pr.receipt.spent.params ∧ c.ctx = pr.receipt.spent.ctx

instance : Decidable (UnbackedPresentation D s a) :=
  inferInstanceAs (Decidable (∃ pr ∈ s.presented, _))

/-- A Relying Party with an uncorrupted key opened a session on a receipt that its Moderator
did not issue for a presentation under that key. -/
def UnbackedSession : Prop :=
  ∃ q ∈ s.sessions, D.keyOf q.rp ∉ a.corrupted ∧
    ¬∃ pr ∈ s.presented, D.keyOf pr.origin = D.keyOf q.rp ∧ pr.receipt = q.receipt

instance : Decidable (UnbackedSession D s a) :=
  inferInstanceAs (Decidable (∃ q ∈ s.sessions, _))

/-- A Relying Party opened two sessions on what one receipt states: one spend, two sessions. -/
def ReceiptReuse : Prop := ¬(s.sessions.map fun q => (q.rp, q.receipt.spent)).Nodup

instance : Decidable (ReceiptReuse s) := inferInstanceAs (Decidable (¬_))

/-- Two different Relying Parties with uncorrupted keys opened sessions on what one receipt
states: the receipt was not bound to one origin. -/
def SharedReceipt : Prop :=
  ∃ q ∈ s.sessions, ∃ q' ∈ s.sessions, q.rp ≠ q'.rp ∧ q.receipt.spent = q'.receipt.spent ∧
    D.keyOf q.rp ∉ a.corrupted ∧ D.keyOf q'.rp ∉ a.corrupted

instance : Decidable (SharedReceipt D s a) :=
  inferInstanceAs (Decidable (∃ q ∈ s.sessions, _))

/-- A presentation under an uncorrupted key was credited a positive refund that exceeds every
refund a Relying Party with that key granted for its receipt. In particular, a presentation
whose Relying Party granted nothing, or granted a refund of zero to revoke the Client, was
credited something. -/
def ExcessRefund : Prop :=
  ∃ pr ∈ s.presented, D.keyOf pr.origin ∉ a.corrupted ∧ 0 < s.credited pr ∧
    ∀ g ∈ s.grants, D.keyOf g.rp = D.keyOf pr.origin → g.receipt = pr.receipt →
      g.amount.val < s.credited pr

instance : Decidable (ExcessRefund D s a) :=
  inferInstanceAs (Decidable (∃ pr ∈ s.presented, _))

/-- A Moderator made, for a presentation under an uncorrupted key, an update that a refund
context asked for, with a refund that no Relying Party with that key granted for the
receipt. -/
def UngrantedRefund : Prop :=
  ∃ u ∈ s.updates, u.byRP = true ∧ D.keyOf u.presentation.origin ∉ a.corrupted ∧
    ¬∃ g ∈ s.grants, D.keyOf g.rp = D.keyOf u.presentation.origin ∧
      g.receipt = u.presentation.receipt ∧ g.amount = u.amount

instance : Decidable (UngrantedRefund D s a) :=
  inferInstanceAs (Decidable (∃ u ∈ s.updates, _))

/-- A Moderator made an update for a presentation it has no record of, or with a refund above
the spend amount or above the top-up bound of the presentation's spend parameters. -/
def RefundOutOfBounds : Prop :=
  ∃ u ∈ s.updates, u.presentation ∉ s.presented ∨
    ¬Deployment.CapOk u.amount u.presentation.receipt.spent.params

instance : Decidable (RefundOutOfBounds s) :=
  inferInstanceAs (Decidable (∃ u ∈ s.updates, _))

/-- A presentation was credited, across all its updates together, more than its spend amount or
more than its top-up bound. -/
def CreditedOutOfBounds : Prop :=
  ∃ pr ∈ s.presented, pr.receipt.spent.params.spend.val < s.credited pr ∨
    pr.receipt.spent.params.maxTopUp.val < s.credited pr

instance : Decidable (CreditedOutOfBounds s) :=
  inferInstanceAs (Decidable (∃ pr ∈ s.presented, _))

/-- A presentation under an uncorrupted key was credited, across all its updates together, more
than its spend amount or more than its top-up bound. -/
def UncorruptedCreditedOutOfBounds : Prop :=
  ∃ pr ∈ s.presented, D.keyOf pr.origin ∉ a.corrupted ∧
    (pr.receipt.spent.params.spend.val < s.credited pr ∨
      pr.receipt.spent.params.maxTopUp.val < s.credited pr)

instance : Decidable (UncorruptedCreditedOutOfBounds D s a) :=
  inferInstanceAs (Decidable (∃ pr ∈ s.presented, _))

/-- Across all updates together, the total refund credited exceeds the total spend of all accepted
presentations. -/
def TotalRefundExceedsSpend : Prop :=
  (s.presented.map fun pr => pr.receipt.spent.params.spend.val).sum <
    (s.updates.map fun u => u.amount.val).sum

instance : Decidable (TotalRefundExceedsSpend s) :=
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

/-- The invariant excludes the reuse of a nullifier at a Moderator. -/
theorem not_nullifierReuse (h : Inv D s a) : ¬NullifierReuse s := fun hbad =>
  hbad h.presented_nodup

/-- Without a forgery, every presentation under an uncorrupted key answers a challenge. -/
theorem not_unbackedPresentation (h : Inv D s a) (hf : a.forged = false) :
    ¬UnbackedPresentation D s a := fun ⟨pr, hpr, hk, hno⟩ =>
  hno (h.presented_auth hf pr hpr hk)

/-- Without a forgery, every session under an uncorrupted key is on a presentation. -/
theorem not_unbackedSession (h : Inv D s a) (hf : a.forged = false) :
    ¬UnbackedSession D s a := fun ⟨q, hq, hk, hno⟩ => hno (h.session_auth hf q hq hk)

/-- Under `FIX_SPEND_NONCE`, a Relying Party never opens two sessions on one receipt: the
sessions of a Relying Party are on challenges with different fresh values. -/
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

/-- Without a forgery, every update that a refund context asked for carries a granted refund. -/
theorem not_ungrantedRefund (h : Inv D s a) (hf : a.forged = false) :
    ¬UngrantedRefund D s a := fun ⟨u, hu, hb, hk, hno⟩ => hno (h.update_auth hf u hu hb hk)

/-- The invariant excludes an update out of bounds. -/
theorem not_refundOutOfBounds (h : Inv D s a) : ¬RefundOutOfBounds s := by
  rintro ⟨u, hu, hno | hcap⟩
  · exact hno (h.update_presented u hu)
  · exact hcap (h.update_cap u hu)

/-- If every update of a presentation refunds either nothing or `c`, the presentation is
credited at most `c`: its updates carry different refunds. -/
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

/-- Under `FIX_SPEND_NONCE`, with `FIX_ORIGIN` or a key for each Relying Party, the Relying
Parties that share a key grant at most one refund for a receipt: only one of them has a session
on the receipt, it has only one, and it decides once for each session. -/
theorem grant_unique (h : Inv D s a) (hn : D.fixes.spendNonce = true)
    (hfix : D.fixes.origin = true ∨ Function.Injective D.keyOf) {g g' : Grant M R Nf T}
    (hg : g ∈ s.grants) (hg' : g' ∈ s.grants) (hkey : D.keyOf g.rp = D.keyOf g'.rp)
    (hrec : g.receipt = g'.receipt) : g = g' := by
  have hs : ∀ g ∈ s.grants, (⟨g.rp, g.receipt⟩ : Session M R Nf T) ∈ s.sessions := by
    intro g hg
    have hpos : 0 < s.grantCount g.rp g.receipt :=
      List.countP_pos_iff.mpr ⟨g, hg, by simp⟩
    exact List.count_pos_iff.mp (hpos.trans_le (h.grant_count _ _))
  have hrp : g.rp = g'.rp := by
    rcases hfix with ho | hinj
    · have h₁ := h.session_origin ho _ (hs g hg)
      have h₂ := h.session_origin ho _ (hs g' hg')
      rw [hrec] at h₁
      exact Option.some.inj (h₁.symm.trans h₂)
    · exact hinj hkey
  have hcount : s.grantCount g.rp g.receipt ≤ 1 :=
    (h.grant_count _ _).trans
      (List.nodup_iff_count_le_one.mp ((h.session_nonce hn).of_map _) _)
  exact eq_of_countP_le_one hcount hg hg' (by simp) (by simp [hrp, hrec])

/-- **Refunds stay within the grants.** Under `FIX_ZERO_DEFAULT`, and under either
`FIX_ONE_UPDATE` or `FIX_SPEND_NONCE` with receipts bound to one origin, and without a forgery,
no presentation under an uncorrupted key is credited more than some refund granted for its
receipt, and none is credited anything when nothing was granted.

A credited refund comes from an update that a refund context asked for, since the default
refund is zero. Without a forgery that update carries a granted refund `c`. Under
`FIX_ONE_UPDATE` it is the only update. Under `FIX_SPEND_NONCE` there is only one grant, so
every update carries `c` or nothing, and updates do not repeat. -/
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

/-- Under `FIX_ONE_UPDATE`, the total refund credited for any presentation is at most its spend
amount and at most its top-up bound, even when every Relying Party is corrupted. -/
theorem credited_le_cap_of_oneUpdate (h : Inv D s a) (ho : D.fixes.oneUpdate = true)
    (pr : Presentation M R Nf T) :
    s.credited pr ≤ pr.receipt.spent.params.spend.val ∧
      s.credited pr ≤ pr.receipt.spent.params.maxTopUp.val := by
  by_cases hex : ∃ u ∈ s.updates, u.presentation = pr
  · obtain ⟨u, hu, rfl⟩ := hex
    have hle : s.credited u.presentation ≤ u.amount.val :=
      h.credited_le _ fun v hv hvp =>
        Or.inr (by rw [List.inj_on_of_nodup_map (h.update_one ho) hv hu hvp])
    have hcap := h.update_cap u hu
    exact ⟨hle.trans hcap.1, hle.trans hcap.2⟩
  · have hle : s.credited pr ≤ 0 :=
      h.credited_le pr fun u hu hup => absurd ⟨u, hu, hup⟩ hex
    omega

/-- Under `FIX_ONE_UPDATE`, the total refund credited for any presentation fits in 16 bits. -/
theorem credited_lt_of_oneUpdate (h : Inv D s a) (ho : D.fixes.oneUpdate = true)
    (pr : Presentation M R Nf T) : s.credited pr < 2 ^ 16 :=
  (h.credited_le_cap_of_oneUpdate ho pr).1.trans_lt pr.receipt.spent.params.spend.isLt

/-- Under `FIX_ONE_UPDATE`, the sum of all refunds credited across all updates is at most the sum
of the spend amounts of all accepted presentations, even when every Relying Party is corrupted. -/
theorem total_refund_le_total_spend (h : Inv D s a) (ho : D.fixes.oneUpdate = true) :
    (s.updates.map fun u => u.amount.val).sum ≤
      (s.presented.map fun pr => pr.receipt.spent.params.spend.val).sum :=
  sum_map_le_of_nodup_map (h.update_one ho) h.update_presented fun u hu => (h.update_cap u hu).1

/-- Under `FIX_ZERO_DEFAULT` and `FIX_SPEND_NONCE`, with receipts bound to one origin and without
a forgery, the total refund credited for a presentation under an uncorrupted key is at most its
spend amount and at most its top-up bound. -/
theorem credited_le_cap_of_nonce (h : Inv D s a) (hf : a.forged = false)
    (hz : D.fixes.zeroDefault = true) (hn : D.fixes.spendNonce = true)
    (hfix : D.fixes.origin = true ∨ Function.Injective D.keyOf)
    (pr : Presentation M R Nf T) (hk : D.keyOf pr.origin ∉ a.corrupted) :
    s.credited pr ≤ pr.receipt.spent.params.spend.val ∧
      s.credited pr ≤ pr.receipt.spent.params.maxTopUp.val := by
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
    have hcap := h.update_cap u hu
    exact ⟨hle.trans hcap.1, hle.trans hcap.2⟩
  · have hle : s.credited pr ≤ 0 := h.credited_le pr fun u hu hup => by
      left
      refine hdefault u hu ?_
      by_contra hb
      exact hex ⟨u, hu, hup, by simpa using hb⟩
    omega

/-- Under `FIX_ONE_UPDATE`, no presentation is credited beyond its spend or top-up bound. -/
theorem not_creditedOutOfBounds (h : Inv D s a) (ho : D.fixes.oneUpdate = true) :
    ¬CreditedOutOfBounds s := by
  rintro ⟨pr, -, hbad⟩
  have hcap := h.credited_le_cap_of_oneUpdate ho pr
  omega

/-- Under `FIX_ONE_UPDATE`, total refunds never exceed total spends. -/
theorem not_totalRefundExceedsSpend (h : Inv D s a) (ho : D.fixes.oneUpdate = true) :
    ¬TotalRefundExceedsSpend s :=
  not_lt.mpr (h.total_refund_le_total_spend ho)

/-- Under `FIX_ZERO_DEFAULT` and `FIX_SPEND_NONCE`, with receipts bound to one origin and without
a forgery, no presentation under an uncorrupted key is credited beyond its spend or top-up
bound. -/
theorem not_uncorruptedCreditedOutOfBounds (h : Inv D s a) (hf : a.forged = false)
    (hz : D.fixes.zeroDefault = true) (hn : D.fixes.spendNonce = true)
    (hfix : D.fixes.origin = true ∨ Function.Injective D.keyOf) :
    ¬UncorruptedCreditedOutOfBounds D s a := by
  rintro ⟨pr, -, hk, hbad⟩
  have hcap := h.credited_le_cap_of_nonce hf hz hn hfix pr hk
  omega

end Inv

/-! ### The experiments -/

section Games

variable [DecidableEq I] (D : Deployment I M R) (auth : AuthScheme I K P (Msg M R Nf T) T)
  (A : Adversary K P M R Nf T β)

/-- The adversary wins when a Moderator accepts a nullifier twice. -/
def S5_game : Experiment := exp D auth (fun s _ => decide (NullifierReuse s)) A

/-- The adversary wins when a Moderator accepts, under an uncorrupted key, a presentation that
answers no challenge. -/
def spend_context_game : Experiment :=
  exp D auth (fun s a => decide (UnbackedPresentation D s a)) A

/-- The adversary wins when a Relying Party with an uncorrupted key opens a session on a
receipt that was not issued for a presentation. -/
def S7_game : Experiment := exp D auth (fun s a => decide (UnbackedSession D s a)) A

/-- The adversary wins when a Relying Party opens two sessions on one receipt. -/
def S8_game : Experiment := exp D auth (fun s _ => decide (ReceiptReuse s)) A

/-- The adversary wins when two Relying Parties with uncorrupted keys open sessions on one
receipt. -/
def S9_game : Experiment := exp D auth (fun s a => decide (SharedReceipt D s a)) A

/-- The adversary wins when a presentation under an uncorrupted key is credited a refund beyond
every refund granted for its receipt. -/
def S10_game : Experiment := exp D auth (fun s a => decide (ExcessRefund D s a)) A

/-- The adversary wins when a Moderator makes, on a refund context under an uncorrupted key, an
update for a refund that was not granted. -/
def S10b_game : Experiment := exp D auth (fun s a => decide (UngrantedRefund D s a)) A

/-- The adversary wins when a Moderator makes an update out of bounds. -/
def refund_cap_game : Experiment := exp D auth (fun s _ => decide (RefundOutOfBounds s)) A

/-- The adversary wins when the total refund credited for some presentation exceeds its spend
amount or its top-up bound. -/
def credited_cap_game : Experiment := exp D auth (fun s _ => decide (CreditedOutOfBounds s)) A

/-- The adversary wins when the total refund credited for some presentation under an uncorrupted
key exceeds its spend amount or its top-up bound. -/
def credited_cap_nonce_game : Experiment :=
  exp D auth (fun s a => decide (UncorruptedCreditedOutOfBounds D s a)) A

/-- The adversary wins when the sum of all refunds credited exceeds the sum of all spends of
accepted presentations. -/
def refund_conservation_game : Experiment :=
  exp D auth (fun s _ => decide (TotalRefundExceedsSpend s)) A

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

/-- An event that the invariant excludes as long as no forgery is accepted is at most as likely
as a forgery by the reduction. -/
theorem pr_exp_le_ufAdv_of_inv {bad : State M R Nf T → AState I K M R Nf T → Prop}
    [∀ s a, Decidable (bad s a)] (h : ∀ s a, Inv D s a → a.forged = false → ¬bad s a) :
    Pr[exp D auth (fun s a => decide (bad s a)) A] ≤ auth.ufAdv (D.reduction A) :=
  pr_exp_le_ufAdv fun z hz hbad => by
    by_contra hf
    exact h _ _ (inv_of_mem_support hz) (by simpa using hf) (of_decide_eq_true hbad)

/-- **S5: a nullifier is accepted once by a Moderator.** For every authenticator and every
adversary, with any rules in force, no Moderator accepts the same nullifier twice. -/
theorem S5_game_eq_zero : Pr[S5_game D auth A] = 0 :=
  pr_exp_eq_zero_of_inv D auth A fun _ _ h => h.not_nullifierReuse

/-- **Spend contexts are authentic.** A Moderator accepts a presentation, under an uncorrupted
key, only for the parameters and the spend context of a challenge that a Relying Party with
that key issued, except with the probability of a forgery. So a Client cannot have a Moderator
count a spend for parameters that no Relying Party chose. -/
theorem spend_context_game_le :
    Pr[spend_context_game D auth A] ≤ auth.ufAdv (D.reduction A) :=
  pr_exp_le_ufAdv_of_inv D auth A fun _ _ h hf => h.not_unbackedPresentation hf

/-- **S7: receipts are authentic.** A Relying Party whose key is not corrupted opens a session
only on a receipt that its Moderator issued for a presentation under that key, except with the
probability of a forgery. The statement says nothing about a Relying Party that shares its key
with a corrupted one. -/
theorem S7_game_le : Pr[S7_game D auth A] ≤ auth.ufAdv (D.reduction A) :=
  pr_exp_le_ufAdv_of_inv D auth A fun _ _ h hf => h.not_unbackedSession hf

/-- **S8: one receipt, one session.** Under `FIX_SPEND_NONCE`, for every authenticator and every
adversary, no Relying Party opens two sessions on one receipt. -/
theorem S8_game_eq_zero (hn : D.fixes.spendNonce = true) : Pr[S8_game D auth A] = 0 :=
  pr_exp_eq_zero_of_inv D auth A fun _ _ h => h.not_receiptReuse hn

/-- **S9: a receipt is bound to one origin.** If either `FIX_ORIGIN` is in force or each Relying
Party has its own key, two Relying Parties with uncorrupted keys do not open sessions on one
receipt, except with the probability of a forgery. -/
theorem S9_game_le (hfix : D.fixes.origin = true ∨ Function.Injective D.keyOf) :
    Pr[S9_game D auth A] ≤ auth.ufAdv (D.reduction A) :=
  pr_exp_le_ufAdv_of_inv D auth A fun _ _ h hf => hfix.elim
    (fun ho => h.not_sharedReceipt_of_origin ho) fun hinj =>
    h.not_sharedReceipt_of_injective hf hinj

/-- Under `FIX_ORIGIN`, the bound of S9 is zero: each Relying Party checks the origin itself. -/
theorem S9_game_eq_zero (ho : D.fixes.origin = true) : Pr[S9_game D auth A] = 0 :=
  pr_exp_eq_zero_of_inv D auth A fun _ _ h => h.not_sharedReceipt_of_origin ho

/-- **S10: a Relying Party's refund decision is enforced.** Under `FIX_ZERO_DEFAULT` and
`FIX_ONE_UPDATE`, a presentation under an uncorrupted key is credited at most a refund that a
Relying Party with that key granted for its receipt, and nothing if none was granted or every
grant was zero, except with the probability of a forgery. A Relying Party that revokes a Client
by granting no refund is obeyed. -/
theorem S10_game_le (hz : D.fixes.zeroDefault = true) (ho : D.fixes.oneUpdate = true) :
    Pr[S10_game D auth A] ≤ auth.ufAdv (D.reduction A) :=
  pr_exp_le_ufAdv_of_inv D auth A fun _ _ h hf => h.not_excessRefund hf hz (Or.inl ho)

/-- **S10 without `FIX_ONE_UPDATE`.** The same holds under `FIX_ZERO_DEFAULT` and
`FIX_SPEND_NONCE`, provided receipts are bound to one origin, by `FIX_ORIGIN` or by a key for
each Relying Party: then one receipt has one session, one session has one refund decision, and
the Moderator does not repeat an update. -/
theorem S10_game_nonce_le (hz : D.fixes.zeroDefault = true)
    (hn : D.fixes.spendNonce = true)
    (hfix : D.fixes.origin = true ∨ Function.Injective D.keyOf) :
    Pr[S10_game D auth A] ≤ auth.ufAdv (D.reduction A) :=
  pr_exp_le_ufAdv_of_inv D auth A fun _ _ h hf => h.not_excessRefund hf hz (Or.inr ⟨hn, hfix⟩)

/-- **S10b: refund contexts are authentic.** A Moderator makes an update on a refund context,
for a presentation under an uncorrupted key, only with a refund that a Relying Party with that
key granted for the receipt of that presentation, except with the probability of a forgery. -/
theorem S10b_game_le : Pr[S10b_game D auth A] ≤ auth.ufAdv (D.reduction A) :=
  pr_exp_le_ufAdv_of_inv D auth A fun _ _ h hf => h.not_ungrantedRefund hf

/-- **Refunds are bounded by the spend.** For every authenticator and every adversary, even one
that corrupts every Relying Party, every update is for a presentation the Moderator accepted,
and its refund is at most the spend amount and at most the top-up bound of that presentation's
spend parameters, as 16-bit integers. -/
theorem refund_cap_game_eq_zero : Pr[refund_cap_game D auth A] = 0 :=
  pr_exp_eq_zero_of_inv D auth A fun _ _ h => h.not_refundOutOfBounds

/-- **Per-presentation refund cap.** Under `FIX_ONE_UPDATE`, for every authenticator and every
adversary, even one that corrupts every Relying Party, the total refund credited to each
presentation is at most its spend amount and at most its top-up bound. -/
theorem credited_cap_game_eq_zero (ho : D.fixes.oneUpdate = true) :
    Pr[credited_cap_game D auth A] = 0 :=
  pr_exp_eq_zero_of_inv D auth A fun _ _ h => h.not_creditedOutOfBounds ho

/-- **Per-presentation refund cap without `FIX_ONE_UPDATE`.** Under `FIX_ZERO_DEFAULT` and
`FIX_SPEND_NONCE`, with receipts bound to one origin, the total refund credited to each
presentation under an uncorrupted key stays within its spend amount and top-up bound, except with
the probability of a forgery. -/
theorem credited_cap_nonce_game_le (hz : D.fixes.zeroDefault = true)
    (hn : D.fixes.spendNonce = true)
    (hfix : D.fixes.origin = true ∨ Function.Injective D.keyOf) :
    Pr[credited_cap_nonce_game D auth A] ≤ auth.ufAdv (D.reduction A) :=
  pr_exp_le_ufAdv_of_inv D auth A fun _ _ h hf =>
    h.not_uncorruptedCreditedOutOfBounds hf hz hn hfix

/-- **Aggregate refund conservation.** Under `FIX_ONE_UPDATE`, for every authenticator and every
adversary, even one that corrupts every Relying Party, the sum of all refunds credited never
exceeds the sum of the spend amounts of all accepted presentations. -/
theorem refund_conservation_game_eq_zero (ho : D.fixes.oneUpdate = true) :
    Pr[refund_conservation_game D auth A] = 0 :=
  pr_exp_eq_zero_of_inv D auth A fun _ _ h => h.not_totalRefundExceedsSpend ho

end Theorems

end MoleSpec.Moderation
