module

public import MoleSpec.Moderation.Security
public import MoleSpec.Deploy.Instances

/-!
# The moderation protocol: every rule is needed

Each security theorem of `MoleSpec.Moderation.Security` is sharp: dropping any of the protocol
rules in `Fixes` (individually for `S8`, `S9`, `S10` via `zeroDefault`, `multiple_updates_game`,
`credited_cap_game`, and `refund_conservation_game`; and dropping `oneUpdate` *together with*
`spendNonce` or origin binding for `S10`, matching the disjunction in `S10_game_le` /
`S10_game_nonce_le`), or dropping role separation or strong unforgeability of the authenticator,
admits an explicit adversary that wins the corresponding experiment with probability one. Every
protocol-rule counterexample works against *every* complete authenticator (with
`AuthScheme.Deterministic` additionally required for `crossRP_*` when `FIX_SPEND_NONCE` is on,
because `State.Issued` checks `c.ctx`), including authenticators with `ufAdv = 0`, and leaves all
other rules in `Fixes` arbitrary (except `multiple_updates_necessity_game_eq_one`, which sets
`zeroDefault = true` to separate the `0` default update from a positive grant;
`corruptRP_double_refund_*` leave all three other rules arbitrary).

* `replay_game_eq_one` (breaks `S8_game`): without `FIX_SPEND_NONCE`, one receipt opens two
  sessions at the same Relying Party.
* `crossRP_game_eq_one` (breaks `S9_game`): without `FIX_ORIGIN`, when two distinct Relying
  Parties share a key, one receipt opens a session at each. When `FIX_SPEND_NONCE` is on, this
  relies on `Deployment.nextParams`'s deterministic per-Relying-Party counter starting at `0` (in
  contrast to `nonce = random(32)`, which collides with probability `2 ^ (-256)`) and on
  `auth.Deterministic` (satisfied by deterministic MACs such as HMAC via `Deploy.Mac.ofDet`; see
  `MoleSpec.Moderation.WireCodec.crossRP_macTagged_eq_one`) so both challenges receive the same
  spend-context tag `ctx`.
* `finalize_game_eq_one` (breaks `S10_game`): without `FIX_ZERO_DEFAULT`, for any `spend > 0`
  (even `maxTopUp = 0`), a Client-initiated `finalize` collects the positive default refund
  `spend` with no grant from any Relying Party.
* `multiple_updates_necessity_game_eq_one` (breaks `multiple_updates_game`, only `oneUpdate` off,
  zero corruption): with `FIX_ZERO_DEFAULT` on and `FIX_SPEND_NONCE`/`FIX_ORIGIN` arbitrary,
  calling `finalize` with no refund context (`0`) and then with an honest positive grant records
  two updates for one presentation.
* `corruptRP_double_refund_eq_one`, `corruptRP_double_refund_conservation_eq_one`,
  `corruptRP_double_refund_multiple_updates_eq_one` (only `oneUpdate` off; `spendNonce`, `origin`,
  and `zeroDefault` all arbitrary): a corrupted Relying Party forges two distinct in-bounds refund
  contexts for one presentation, breaking `credited_cap_game`, `refund_conservation_game`, and
  `multiple_updates_game`.
* `double_refund_game_eq_one` (breaks `S10_game`), `double_refund_credited_cap_eq_one` (breaks
  `credited_cap_game`), `double_refund_conservation_eq_one` (breaks `refund_conservation_game`),
  `double_refund_multiple_updates_eq_one` (breaks `multiple_updates_game`): without both
  `FIX_ONE_UPDATE` and `FIX_SPEND_NONCE`, replaying one receipt yields two sessions, two distinct
  in-bounds refund grants `a₁ ≠ a₂`, and two updates. Note that `a₁ + a₂` uses additive
  `State.credited`, which over-approximates single-nullifier VOLE-ACT/EC-ACT updates (where a
  Client can spend only `max(a₁, a₂)`, not `a₁ + a₂`).
* `upgrade_revocation_game_eq_one` (breaks `max_revocation_game`): without `FIX_ONE_UPDATE` and
  `FIX_SPEND_NONCE`, replaying one receipt upgrades a `0` revocation grant to a positive refund
  `amt` in `State.maxCredited` (capturing the genuine single-nullifier ACT hazard).
* `crossRP_double_refund_game_eq_one` (breaks `S10_game`): without `FIX_ONE_UPDATE` and without
  `FIX_ORIGIN`, two Relying Parties sharing a key can each open a session on one receipt and grant
  distinct positive refunds, even when `FIX_ZERO_DEFAULT` and `FIX_SPEND_NONCE` are both on
  (subject to the same counter-nonce, `auth.Deterministic`, and additive-`State.credited` caveats).
  This shows the origin-binding hypothesis of `S10_game_nonce_le` is needed.
* `role_confusion_game_eq_one` (breaks `S10b_game`) and `role_confusion_S10_eq_one` (breaks
  `S10_game`): an *abstract* `AuthScheme` separation showing `roleSepAdv` is needed beyond
  `ufRoleAdv` and `bindAdv`, even under `Fixes.all`. `ConfusesSpendWithRefund` is *not*
  instantiated by `Deploy.draftEnc` over any key-dependent MAC; `Witness.confusingEnc` satisfies
  it by hardcoding `singleLookup`'s deterministic counter tags `0` and `1`.
* `malleable_sig_game_eq_one` (breaks *tag-exact* `S7_game`): over `Deploy.Sig.pad`, which keeps
  existential unforgeability (`Deploy.Sig.pad_eufAdv`) while ignoring one bit of the signature,
  flipping that bit on a receipt produces an accepted receipt tag that the Moderator never issued,
  even under `Fixes.all` and an injective encoding. This breaks only tag-exact `S7`
  (`pr.receipt = q.receipt`), not payload-level `S7_payload_game_le`
  (`pr.receipt.spent = q.receipt.spent`): under `FIX_SPEND_NONCE` it yields no second session, and
  `finalize` rejects the mauled receipt because `State.presentationOf` matches the exact receipt.

The `Witness` namespace instantiates every counterexample on concrete finite party, key-index and
nullifier types (with `ℕ` lookup identifiers for `Deploy.lookup`, or `Unit` for `sharedDetLookup`
and the inhabitation-only `trivialSig`) with zero remaining hypotheses, and contrasts them with
the zero-probability bounds under `Fixes.all` and `Deploy.lookup`.
-/

@[expose] public section

namespace MoleSpec.Moderation

open Cslib Cslib.Crypto Cslib.Probability

variable {I K P M R Nf T α : Type} [DecidableEq I] [DecidableEq M] [DecidableEq R]
  [DecidableEq Nf] [DecidableEq T] {D : Deployment I M R}
  {auth : AuthScheme I K P (Msg M R Nf T) T} {s s' : State M R Nf T}
  {a a' : AState I K M R Nf T}

/-! ### Following an honest run -/

/-- A program that starts with a request continues from an outcome of that request. -/
theorem mem_support_runWith_query_bind {q : Query M R Nf T}
    {f : q.Resp K → ProbOracleComp (Spec K M R Nf T) α}
    {z : α × State M R Nf T × AState I K M R Nf T}
    (h : z ∈ (ProbOracleComp.runWith (step D auth)
      (ProbOracleComp.query (spec := Spec K M R Nf T) q >>= f) (s, a)).support) :
    ∃ resp s' a', Step D auth q s a resp s' a' ∧
      z ∈ (ProbOracleComp.runWith (step D auth) (f resp) (s', a')).support := by
  rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, PMF.mem_support_bind_iff] at h
  obtain ⟨⟨resp, s', a'⟩, h₁, h₂⟩ := h; exact ⟨resp, s', a', h₁, h₂⟩

private theorem eq_of_mem_support_runWith_pure {x : α}
    {z : α × State M R Nf T × AState I K M R Nf T}
    (h : z ∈ (ProbOracleComp.runWith (step D auth) (pure x) (s, a)).support) :
    z.2.1 = s ∧ z.2.2 = a := by
  rw [ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff] at h; rw [h]; exact ⟨rfl, rfl⟩

omit [DecidableEq I] [DecidableEq M] [DecidableEq R] [DecidableEq Nf] [DecidableEq T] in
/-- A complete authenticator accepts a record that it issued, with the keys of the run, once
the record is among the issued ones. -/
theorem verdict_eq_true (hauth : auth.Complete) {pk : P × (I → K)}
    (hpk : pk ∈ (ProbComp.eval auth.keyGen).support) {a₀ : AState I K M R Nf T}
    {x : Issued I (Msg M R Nf T) T} (h₀ : a₀.keys = pk.2) (hiss : Auth.Issues auth a₀ x)
    (ha : a.keys = pk.2) (hmem : x ∈ a.log) {ok : Bool} (hok : Auth.Verdict auth a x ok) :
    ok = true := by
  unfold Auth.Issues at hiss; unfold Auth.Verdict at hok; rw [h₀] at hiss; rw [ha] at hok
  exact hauth.verify_of_issue pk hpk _ x.key x.value x.tag hiss a.log hmem ok hok

/-- A presentation succeeds when the Moderator's checks pass and the spend context is an issued
record that verifies. -/
theorem step_present_of_accepts {o : R} {p : SpendParams M R} {ctx : T} {nf : Nf}
    {immediate : Bool} {resp : Option T}
    (h : Step D auth (.present o p ctx nf immediate) s a resp s' a')
    (hc : D.PresentOk s o p nf)
    (hmem : (⟨D.keyOf o, .spend p, ctx⟩ : Issued I (Msg M R Nf T) T) ∈ a.log)
    (hv : ∀ ok, Auth.Verdict auth a ⟨D.keyOf o, .spend p, ctx⟩ ok → ok = true) :
    ∃ rt, Auth.Issues auth a ⟨D.keyOf o, .receipt ⟨p, ctx, nf⟩, rt⟩ ∧ resp = some rt ∧
      s' = D.present s ⟨o, ⟨⟨p, ctx, nf⟩, rt⟩⟩ immediate ∧
      a' = a.issued ⟨D.keyOf o, .receipt ⟨p, ctx, nf⟩, rt⟩ := by
  have hnf : a.verified ⟨D.keyOf o, .spend p, ctx⟩ true = a :=
    Auth.State.verified_of_not_fresh (fun hf => hf.2 hmem) true
  rcases step_present h with ⟨-, -, -, hno | hno⟩ | ⟨-, -, rt, hrt, rfl, rfl, rfl⟩
  · exact absurd hc hno
  · exact absurd (hv false hno) (by simp)
  · rw [hnf] at hrt ⊢; exact ⟨rt, hrt, rfl, rfl, rfl⟩

/-- A delivery succeeds when the Relying Party's checks pass and the receipt verifies, whether or
not the receipt was previously issued. -/
theorem step_deliver_of_verifies {r : R} {x : Receipt M R Nf T} {resp : Bool}
    (h : Step D auth (.deliver r x) s a resp s' a') (hc : D.DeliverOk s r x)
    (hv : ∀ ok, Auth.Verdict auth a ⟨D.keyOf r, .receipt x.spent, x.tag⟩ ok → ok = true) :
    resp = true ∧ s' = s.addSession ⟨r, x⟩ ∧
      a' = a.verified ⟨D.keyOf r, .receipt x.spent, x.tag⟩ true := by
  rcases step_deliver h with ⟨-, -, -, hno | hno⟩ | ⟨-, -, rfl, rfl, rfl⟩
  · exact absurd hc hno
  · exact absurd (hv false hno) (by simp)
  · exact ⟨rfl, rfl, rfl⟩

/-- A delivery succeeds without changing the challenger's state when the Relying Party's checks
pass and the receipt is an issued record that verifies. -/
theorem step_deliver_of_accepts {r : R} {x : Receipt M R Nf T} {resp : Bool}
    (h : Step D auth (.deliver r x) s a resp s' a') (hc : D.DeliverOk s r x)
    (hmem : (⟨D.keyOf r, .receipt x.spent, x.tag⟩ : Issued I (Msg M R Nf T) T) ∈ a.log)
    (hv : ∀ ok, Auth.Verdict auth a ⟨D.keyOf r, .receipt x.spent, x.tag⟩ ok → ok = true) :
    resp = true ∧ s' = s.addSession ⟨r, x⟩ ∧ a' = a := by
  obtain ⟨hresp, hs', ha'⟩ := step_deliver_of_verifies h hc hv
  exact ⟨hresp, hs', ha'.trans (Auth.State.verified_of_not_fresh (fun hf => hf.2 hmem) true)⟩

/-- A refund is granted when the Relying Party has a session awaiting a decision. -/
theorem step_authorize_of_ok {r : R} {x : Receipt M R Nf T} {amount : U16} {resp : Option T}
    (h : Step D auth (.authorize r x amount) s a resp s' a') (hc : s.AuthorizeOk r x) :
    ∃ t, Auth.Issues auth a ⟨D.keyOf r, .refund amount x, t⟩ ∧ resp = some t ∧
      s' = s.addGrant ⟨r, x, amount, t⟩ ∧ a' = a.issued ⟨D.keyOf r, .refund amount x, t⟩ := by
  rcases step_authorize h with ⟨-, -, -, hno⟩ | ⟨-, t, ht, rfl, rfl, rfl⟩
  · exact absurd hc hno
  · exact ⟨t, ht, rfl, rfl, rfl⟩

/-- An update at the Client's request is made for a presentation on record. -/
theorem step_finalize_client {x : Receipt M R Nf T} {resp : Option U16}
    {pr : Presentation M R Nf T} (h : Step D auth (.finalize x none) s a resp s' a')
    (hpr : s.presentationOf x = some pr) :
    (resp, s') = D.applyUpdate s ⟨pr, D.defaultRefund x.spent.params, false⟩ ∧ a' = a := by
  rcases step_finalize h with ⟨-, -, -, hno | ⟨_, _, hno, -⟩⟩ | ⟨pr', hpr', -, heq, rfl⟩ |
    ⟨_, _, _, -, hno, -⟩
  · rw [hpr] at hno; exact absurd hno (by simp)
  · exact absurd hno (by simp)
  · rw [hpr] at hpr'; obtain rfl := Option.some.inj hpr'; exact ⟨heq, rfl⟩
  · exact absurd hno (by simp)

/-- An update on a refund context is made when the refund is within bounds and the refund context
verifies, whether or not the refund context was previously issued. -/
theorem step_finalize_of_verifies {x : Receipt M R Nf T} {amount : U16} {t : T}
    {resp : Option U16} {pr : Presentation M R Nf T}
    (h : Step D auth (.finalize x (some (amount, t))) s a resp s' a')
    (hpr : s.presentationOf x = some pr) (hcap : Deployment.CapOk amount x.spent.params)
    (hv : ∀ ok, Auth.Verdict auth a ⟨D.keyOf pr.origin, .refund amount x, t⟩ ok → ok = true) :
    (resp, s') = D.applyUpdate s ⟨pr, amount, true⟩ ∧
      a' = a.verified ⟨D.keyOf pr.origin, .refund amount x, t⟩ true := by
  rcases step_finalize h with ⟨-, -, -, hno | ⟨amount', t', heq, hno | ⟨pr', hpr', hno⟩⟩⟩ |
    ⟨_, -, hno, -⟩ | ⟨pr', amount', t', hpr', heq, -, -, hupd, rfl⟩
  · rw [hpr] at hno; exact absurd hno (by simp)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj heq); exact absurd hcap hno
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj heq)
    rw [hpr] at hpr'; obtain rfl := Option.some.inj hpr'; exact absurd (hv false hno) (by simp)
  · exact absurd hno (by simp)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj heq)
    rw [hpr] at hpr'; obtain rfl := Option.some.inj hpr'; exact ⟨hupd, rfl⟩

/-- An update on a refund context is made without changing the challenger's state when the refund
is within bounds and the refund context is an issued record that verifies. -/
theorem step_finalize_of_accepts {x : Receipt M R Nf T} {amount : U16} {t : T}
    {resp : Option U16} {pr : Presentation M R Nf T}
    (h : Step D auth (.finalize x (some (amount, t))) s a resp s' a')
    (hpr : s.presentationOf x = some pr) (hcap : Deployment.CapOk amount x.spent.params)
    (hmem : (⟨D.keyOf pr.origin, .refund amount x, t⟩ : Issued I (Msg M R Nf T) T) ∈ a.log)
    (hv : ∀ ok, Auth.Verdict auth a ⟨D.keyOf pr.origin, .refund amount x, t⟩ ok → ok = true) :
    (resp, s') = D.applyUpdate s ⟨pr, amount, true⟩ ∧ a' = a := by
  obtain ⟨hupd, ha'⟩ := step_finalize_of_verifies h hpr hcap hv
  exact ⟨hupd, ha'.trans (Auth.State.verified_of_not_fresh (fun hf => hf.2 hmem) true)⟩

/-- A `forge` request succeeds when the Relying Party `r` is already corrupted. -/
theorem step_forge_of_corrupted {r : R} {v : Msg M R Nf T} {resp : Option T}
    (h : Step D auth (.forge r v) s a resp s' a') (hr : r ∈ s.corrupted) :
    ∃ t, Auth.Issues auth a ⟨D.keyOf r, v, t⟩ ∧ resp = some t ∧ s' = s ∧
      a' = a.issued ⟨D.keyOf r, v, t⟩ := by
  rcases step_forge h with ⟨-, -, -, hno⟩ | ⟨-, t, ht, rfl, rfl, rfl⟩
  · exact absurd hr hno
  · exact ⟨t, ht, rfl, rfl, rfl⟩

/-! ### Without `FIX_SPEND_NONCE`: one receipt, two sessions -/

/-- The adversary that answers one challenge of the Relying Party `r` and delivers the receipt
twice. -/
def replayAdversary (r : R) (spend maxTopUp : U16) (nf : Nf) :
    Adversary K P M R Nf T Unit := fun _ => do
  let c ← ProbOracleComp.query (spec := Spec K M R Nf T) (.challenge r spend maxTopUp)
  let rt ← ProbOracleComp.query (spec := Spec K M R Nf T) (.present r c.1 c.2 nf false)
  match rt with
  | none => pure ()
  | some rt => do
    let _ ← ProbOracleComp.query (spec := Spec K M R Nf T) (.deliver r ⟨⟨c.1, c.2, nf⟩, rt⟩)
    let _ ← ProbOracleComp.query (spec := Spec K M R Nf T) (.deliver r ⟨⟨c.1, c.2, nf⟩, rt⟩)
    pure ()

/-- The experiment of S8 against `replayAdversary`. -/
def replay_game (D : Deployment I M R) (auth : AuthScheme I K P (Msg M R Nf T) T) (r : R)
    (spend maxTopUp : U16) (nf : Nf) : Experiment :=
  S8_game D auth (replayAdversary r spend maxTopUp nf)

/-- **`FIX_SPEND_NONCE` is necessary for S8.** Without it, for every complete authenticator and
any setting of the other rules, delivering one receipt twice opens two sessions at `r` with
probability one. -/
theorem replay_game_eq_one (hauth : auth.Complete) (hn : D.fixes.spendNonce = false) (r : R)
    (spend maxTopUp : U16) (nf : Nf) : Pr[replay_game D auth r spend maxTopUp nf] = 1 := by
  unfold replay_game S8_game
  refine pr_exp_eq_one fun z hz => ?_
  obtain ⟨pk, hpk, hrun⟩ := mem_support_law hz
  unfold replayAdversary at hrun
  obtain ⟨c, s₁, a₁, h₁, hrun⟩ := mem_support_runWith_query_bind hrun
  obtain ⟨t, ht, rfl, rfl, rfl⟩ := step_challenge h₁
  obtain ⟨rt, s₂, a₂, h₂, hrun⟩ := mem_support_runWith_query_bind hrun
  obtain ⟨rt, hrt, rfl, rfl, rfl⟩ := step_present_of_accepts h₂
    ⟨rfl, fun ho => by simp [Deployment.nextParams, ho],
      by simp [State.Used, State.addChallenge, State.init]⟩
    (by simp) (fun _ => verdict_eq_true hauth hpk rfl ht (by simp) (by simp))
  dsimp only at hrun
  obtain ⟨_, s₃, a₃, h₃, hrun⟩ := mem_support_runWith_query_bind hrun
  obtain ⟨-, rfl, rfl⟩ := step_deliver_of_accepts h₃
    ⟨fun ho => by simp [Deployment.nextParams, ho], fun h => by simp [hn] at h⟩
    (by simp) (fun _ => verdict_eq_true hauth hpk (by simp) hrt (by simp) (by simp))
  obtain ⟨_, s₄, a₄, h₄, hrun⟩ := mem_support_runWith_query_bind hrun
  obtain ⟨-, rfl, rfl⟩ := step_deliver_of_accepts h₄
    ⟨fun ho => by simp [Deployment.nextParams, ho], fun h => by simp [hn] at h⟩
    (by simp) (fun _ => verdict_eq_true hauth hpk (by simp) hrt (by simp) (by simp))
  obtain ⟨hs, -⟩ := eq_of_mem_support_runWith_pure hrun
  dsimp only at hs ⊢
  rw [hs, decide_eq_true_eq]
  simp [ReceiptReuse, State.addSession, Deployment.present, State.addChallenge, State.init]

/-! ### Without `FIX_ORIGIN` and with a shared key: one receipt, two Relying Parties -/

/-- The adversary that asks `r₁` and `r₂` for matching spend challenges, answers `r₁`'s challenge
once, and delivers the resulting receipt to both `r₁` and `r₂`. Asking `r₂` for a challenge makes
the run succeed even when `FIX_SPEND_NONCE` is on, because each Relying Party's counter starts at
`0` (unique per Relying Party, not across Relying Parties). -/
def crossRPAdversary (r₁ r₂ : R) (spend maxTopUp : U16) (nf : Nf) :
    Adversary K P M R Nf T Unit := fun _ => do
  let c₁ ← ProbOracleComp.query (spec := Spec K M R Nf T) (.challenge r₁ spend maxTopUp)
  let _ ← ProbOracleComp.query (spec := Spec K M R Nf T) (.challenge r₂ spend maxTopUp)
  let rt ← ProbOracleComp.query (spec := Spec K M R Nf T) (.present r₁ c₁.1 c₁.2 nf false)
  match rt with
  | none => pure ()
  | some rt => do
    let _ ← ProbOracleComp.query (spec := Spec K M R Nf T) (.deliver r₁ ⟨⟨c₁.1, c₁.2, nf⟩, rt⟩)
    let _ ← ProbOracleComp.query (spec := Spec K M R Nf T) (.deliver r₂ ⟨⟨c₁.1, c₁.2, nf⟩, rt⟩)
    pure ()

/-- The experiment of S9 against `crossRPAdversary`. -/
def crossRP_game (D : Deployment I M R) (auth : AuthScheme I K P (Msg M R Nf T) T) (r₁ r₂ : R)
    (spend maxTopUp : U16) (nf : Nf) : Experiment :=
  S9_game D auth (crossRPAdversary r₁ r₂ spend maxTopUp nf)

omit [DecidableEq I] [DecidableEq M] [DecidableEq Nf] [DecidableEq T] in
private theorem nextParams_second_eq (ho : D.fixes.origin = false) {r₁ r₂ : R} (hne : r₁ ≠ r₂)
    (hkey : D.keyOf r₁ = D.keyOf r₂) (spend maxTopUp : U16) (p : SpendParams M R) (t : T) :
    D.nextParams ((State.init : State M R Nf T).addChallenge ⟨r₁, p, t⟩) r₂ spend maxTopUp =
      D.nextParams (State.init : State M R Nf T) r₁ spend maxTopUp := by
  simp [Deployment.nextParams, State.issuedBy, State.addChallenge, State.init, ho, hkey, hne]

private theorem crossRP_prefix_support (hauth : auth.Complete) (ho : D.fixes.origin = false)
    (hdet : D.fixes.spendNonce = true → auth.Deterministic) {r₁ r₂ : R} (hne : r₁ ≠ r₂)
    (hkey : D.keyOf r₁ = D.keyOf r₂) (spend maxTopUp : U16) (nf : Nf)
    {pk : P × (I → K)} (hpk : pk ∈ (ProbComp.eval auth.keyGen).support)
    (k : Receipt M R Nf T → ProbOracleComp (Spec K M R Nf T) Unit)
    {z : Unit × State M R Nf T × AState I K M R Nf T}
    (hrun : z ∈ (ProbOracleComp.runWith (step D auth) (do
      let c₁ ← ProbOracleComp.query (spec := Spec K M R Nf T) (.challenge r₁ spend maxTopUp)
      let _ ← ProbOracleComp.query (spec := Spec K M R Nf T) (.challenge r₂ spend maxTopUp)
      let rt ← ProbOracleComp.query (spec := Spec K M R Nf T) (.present r₁ c₁.1 c₁.2 nf false)
      match rt with
      | none => pure ()
      | some rt => do
        let x : Receipt M R Nf T := ⟨⟨c₁.1, c₁.2, nf⟩, rt⟩
        let _ ← ProbOracleComp.query (spec := Spec K M R Nf T) (.deliver r₁ x)
        let _ ← ProbOracleComp.query (spec := Spec K M R Nf T) (.deliver r₂ x)
        k x) (State.init, Auth.State.init pk.2)).support) :
    ∃ (t₁ t₂ rt : T),
      let p := D.nextParams (State.init : State M R Nf T) r₁ spend maxTopUp
      let x : Receipt M R Nf T := ⟨⟨p, t₁, nf⟩, rt⟩
      let s₅ := ((D.present
        (((State.init : State M R Nf T).addChallenge ⟨r₁, p, t₁⟩).addChallenge ⟨r₂, p, t₂⟩)
        ⟨r₁, x⟩ false).addSession ⟨r₁, x⟩).addSession ⟨r₂, x⟩
      let a₅ := (((Auth.State.init pk.2).issued ⟨D.keyOf r₁, .spend p, t₁⟩).issued
        ⟨D.keyOf r₂, .spend p, t₂⟩).issued ⟨D.keyOf r₁, .receipt ⟨p, t₁, nf⟩, rt⟩
      z ∈ (ProbOracleComp.runWith (step D auth) (k x) (s₅, a₅)).support := by
  obtain ⟨c₁, s₁, a₁, h₁, hrun⟩ := mem_support_runWith_query_bind hrun
  obtain ⟨t₁, ht₁, rfl, rfl, rfl⟩ := step_challenge h₁
  obtain ⟨c₂, s₂, a₂, h₂, hrun⟩ := mem_support_runWith_query_bind hrun
  obtain ⟨t₂, ht₂, rfl, rfl, rfl⟩ := step_challenge h₂
  set p := D.nextParams (State.init : State M R Nf T) r₁ spend maxTopUp
  have hp : D.nextParams ((State.init : State M R Nf T).addChallenge ⟨r₁, p, t₁⟩)
      r₂ spend maxTopUp = p := nextParams_second_eq ho hne hkey spend maxTopUp p t₁
  rw [hp] at ht₂ hrun
  obtain ⟨rt, s₃, a₃, h₃, hrun⟩ := mem_support_runWith_query_bind hrun
  obtain ⟨rt, hrt, rfl, rfl, rfl⟩ := step_present_of_accepts h₃
    ⟨rfl, fun h => by simp [ho] at h,
      by simp [State.Used, State.addChallenge, State.init]⟩
    (by simp [p]) (fun _ => verdict_eq_true hauth hpk rfl ht₁ (by simp) (by simp [p]))
  dsimp only at hrun
  set x : Receipt M R Nf T := ⟨⟨p, t₁, nf⟩, rt⟩
  obtain ⟨_, s₄, a₄, h₄, hrun⟩ := mem_support_runWith_query_bind hrun
  obtain ⟨-, rfl, rfl⟩ := step_deliver_of_accepts h₄
    ⟨fun h => by simp [ho] at h, fun _ =>
      ⟨by simp [State.Issued, Deployment.present, State.addChallenge, State.init, x, p],
       by simp [State.Answered, Deployment.present, State.addChallenge, State.init]⟩⟩
    (by simp [x, p]) (fun _ => verdict_eq_true hauth hpk (by simp) hrt (by simp) (by simp [p]))
  obtain ⟨_, s₅, a₅, h₅, hrun⟩ := mem_support_runWith_query_bind hrun
  obtain ⟨-, rfl, rfl⟩ := step_deliver_of_accepts h₅
    ⟨fun h => by simp [ho] at h, fun hn => by
      have ht : t₂ = t₁ := by
        unfold Auth.Issues at ht₁ ht₂
        simp only [Auth.State.keys_init, Auth.State.keys_issued] at ht₁ ht₂
        rw [← hkey] at ht₂
        exact hdet hn pk hpk _ _ (D.keyOf r₁) (.spend p) t₂ ht₂ t₁ ht₁
      exact ⟨⟨⟨r₂, p, t₂⟩, List.mem_append_right _ (List.mem_singleton_self _), rfl, rfl, ht⟩,
        by simp [State.Answered, State.addSession, Deployment.present, State.addChallenge,
             State.init, hne]⟩⟩
    (by simp [← hkey, x, p])
    (fun _ hok => by
      dsimp only [x] at hok
      rw [← hkey] at hok
      exact verdict_eq_true hauth hpk (by simp) hrt (by simp) (by simp [p]) hok)
  exact ⟨t₁, t₂, rt, hrun⟩

/-- **`FIX_ORIGIN` or per-Relying-Party keys are necessary for S9.** When `FIX_ORIGIN` is off and
two distinct Relying Parties share a key, one receipt opens a session at both Relying Parties with
probability one for every complete authenticator and any setting of `zeroDefault` and `oneUpdate`.

Caveat when `FIX_SPEND_NONCE` is on: this attack relies on (1) `Deployment.nextParams` issuing a
deterministic per-Relying-Party counter nonce starting at `0` (a worst-case reading of
"unique to this challenge"; under the draft's `nonce = random(32)` example, two Relying Parties'
nonces collide with probability `2 ^ (-256)`, not `1`), and (2) `auth.Deterministic` (satisfied by
deterministic MACs such as HMAC via `Deploy.Mac.ofDet`, not by counter-based `Deploy.lookup` or
randomized signatures), because `State.Issued` checks that the receipt's spend-context tag `ctx`
matches the tag `r₂` issued. When `FIX_SPEND_NONCE` is off, `hdet` is vacuous and no nonce
collision or determinism is needed. -/
theorem crossRP_game_eq_one (hauth : auth.Complete) (ho : D.fixes.origin = false)
    (hdet : D.fixes.spendNonce = true → auth.Deterministic) {r₁ r₂ : R}
    (hne : r₁ ≠ r₂) (hkey : D.keyOf r₁ = D.keyOf r₂) (spend maxTopUp : U16) (nf : Nf) :
    Pr[crossRP_game D auth r₁ r₂ spend maxTopUp nf] = 1 := by
  unfold crossRP_game S9_game
  refine pr_exp_eq_one fun z hz => ?_
  obtain ⟨pk, hpk, hrun⟩ := mem_support_law hz
  obtain ⟨t₁, _, rt, hrun⟩ :=
    crossRP_prefix_support hauth ho hdet hne hkey spend maxTopUp nf hpk (fun _ => pure ()) hrun
  obtain ⟨hs, ha⟩ := eq_of_mem_support_runWith_pure hrun
  dsimp only at hs ha ⊢
  rw [hs, ha, decide_eq_true_eq]
  set p := D.nextParams (State.init : State M R Nf T) r₁ spend maxTopUp
  set x : Receipt M R Nf T := ⟨⟨p, t₁, nf⟩, rt⟩
  exact ⟨⟨r₁, x⟩, by simp [State.addSession, Deployment.present, State.addChallenge, State.init,
      x, p],
    ⟨r₂, x⟩, by simp [State.addSession, Deployment.present, State.addChallenge, State.init, x, p],
    hne, rfl, by simp, by simp⟩

/-! ### Without `FIX_ZERO_DEFAULT`: refund without a grant -/

/-- The adversary that answers one challenge of `r` and immediately asks the Moderator for a
Client-initiated update, with no refund context from `r`. -/
def finalizeAdversary (r : R) (spend maxTopUp : U16) (nf : Nf) :
    Adversary K P M R Nf T Unit := fun _ => do
  let c ← ProbOracleComp.query (spec := Spec K M R Nf T) (.challenge r spend maxTopUp)
  let rt ← ProbOracleComp.query (spec := Spec K M R Nf T) (.present r c.1 c.2 nf false)
  match rt with
  | none => pure ()
  | some rt => do
    let _ ← ProbOracleComp.query (spec := Spec K M R Nf T)
      (.finalize ⟨⟨c.1, c.2, nf⟩, rt⟩ none)
    pure ()

/-- The experiment of S10 against `finalizeAdversary`. -/
def finalize_game (D : Deployment I M R) (auth : AuthScheme I K P (Msg M R Nf T) T) (r : R)
    (spend maxTopUp : U16) (nf : Nf) : Experiment :=
  S10_game D auth (finalizeAdversary r spend maxTopUp nf)

/-- **`FIX_ZERO_DEFAULT` is necessary for S10.** Without it, whenever `spend` is positive (even
when `maxTopUp = 0`), for every complete authenticator and any setting of the other rules, a
Client-initiated update credits the full default refund `spend > 0` with no grant from any Relying
Party, with probability one. -/
theorem finalize_game_eq_one (hauth : auth.Complete) (hz : D.fixes.zeroDefault = false) (r : R)
    {spend maxTopUp : U16} (hs : 0 < spend.val) (nf : Nf) :
    Pr[finalize_game D auth r spend maxTopUp nf] = 1 := by
  unfold finalize_game S10_game
  refine pr_exp_eq_one fun z hmem => ?_
  obtain ⟨pk, hpk, hrun⟩ := mem_support_law hmem
  unfold finalizeAdversary at hrun
  obtain ⟨c, s₁, a₁, h₁, hrun⟩ := mem_support_runWith_query_bind hrun
  obtain ⟨t, ht, rfl, rfl, rfl⟩ := step_challenge h₁
  obtain ⟨rt, s₂, a₂, h₂, hrun⟩ := mem_support_runWith_query_bind hrun
  obtain ⟨rt, -, rfl, rfl, rfl⟩ := step_present_of_accepts h₂
    ⟨rfl, fun ho => by simp [Deployment.nextParams, ho],
      by simp [State.Used, State.addChallenge, State.init]⟩
    (by simp) (fun _ => verdict_eq_true hauth hpk rfl ht (by simp) (by simp))
  dsimp only at hrun
  set p := D.nextParams (State.init : State M R Nf T) r spend maxTopUp
  set x : Receipt M R Nf T := ⟨⟨p, t, nf⟩, rt⟩
  set pr : Presentation M R Nf T := ⟨r, x⟩
  obtain ⟨_, s₃, a₃, h₃, hrun⟩ := mem_support_runWith_query_bind hrun
  obtain ⟨hupd, rfl⟩ := step_finalize_client (pr := pr) h₃
    (by simp [State.presentationOf, Deployment.present, State.addChallenge, State.init, pr, x])
  have hs₃ : s₃ = _ := congrArg Prod.snd hupd
  obtain ⟨hzs, hza⟩ := eq_of_mem_support_runWith_pure hrun
  dsimp only at hzs hza ⊢
  rw [hzs, hs₃, hza, decide_eq_true_eq]
  refine ⟨pr, ?_, by simp, ?_, ?_⟩
  · simp [Deployment.applyUpdate, State.addUpdate, Deployment.present, State.addChallenge,
      State.init, pr, x]
  · simp [State.credited, Deployment.applyUpdate, State.addUpdate, Deployment.present,
      State.addChallenge, State.init, Deployment.defaultRefund, hz, p, Deployment.nextParams,
      pr, x, hs]
  · simp [Deployment.applyUpdate, State.addUpdate, Deployment.present, State.addChallenge,
      State.init]

/-! ### Without `FIX_ONE_UPDATE` and `FIX_SPEND_NONCE`: two refunds for one presentation -/

/-- The adversary that answers one challenge of `r`, delivers the receipt twice, obtains two
refund contexts for amounts `amt₁` and `amt₂`, and submits both to `finalize`. -/
def doubleRefundAdversary (r : R) (spend maxTopUp amt₁ amt₂ : U16) (nf : Nf) :
    Adversary K P M R Nf T Unit := fun _ => do
  let c ← ProbOracleComp.query (spec := Spec K M R Nf T) (.challenge r spend maxTopUp)
  let rt ← ProbOracleComp.query (spec := Spec K M R Nf T) (.present r c.1 c.2 nf false)
  match rt with
  | none => pure ()
  | some rt => do
    let x : Receipt M R Nf T := ⟨⟨c.1, c.2, nf⟩, rt⟩
    let _ ← ProbOracleComp.query (spec := Spec K M R Nf T) (.deliver r x)
    let _ ← ProbOracleComp.query (spec := Spec K M R Nf T) (.deliver r x)
    let g₁ ← ProbOracleComp.query (spec := Spec K M R Nf T) (.authorize r x amt₁)
    let g₂ ← ProbOracleComp.query (spec := Spec K M R Nf T) (.authorize r x amt₂)
    match g₁, g₂ with
    | some t₁, some t₂ => do
      let _ ← ProbOracleComp.query (spec := Spec K M R Nf T) (.finalize x (some (amt₁, t₁)))
      let _ ← ProbOracleComp.query (spec := Spec K M R Nf T) (.finalize x (some (amt₂, t₂)))
      pure ()
    | _, _ => pure ()

/-- The experiment of S10 against `doubleRefundAdversary`. -/
def double_refund_game (D : Deployment I M R) (auth : AuthScheme I K P (Msg M R Nf T) T) (r : R)
    (spend maxTopUp amt₁ amt₂ : U16) (nf : Nf) : Experiment :=
  S10_game D auth (doubleRefundAdversary r spend maxTopUp amt₁ amt₂ nf)

private theorem doubleRefund_support (hauth : auth.Complete) (hn : D.fixes.spendNonce = false)
    (hu : D.fixes.oneUpdate = false) (r : R) {spend maxTopUp amt₁ amt₂ : U16}
    (hne : amt₁ ≠ amt₂) (h₁ : amt₁.val ≤ spend.val + maxTopUp.val)
    (h₂ : amt₂.val ≤ spend.val + maxTopUp.val) (nf : Nf)
    {z : (Unit × State M R Nf T) × AState I K M R Nf T}
    (hz : z ∈ (Auth.law auth
      (D.reduction (doubleRefundAdversary r spend maxTopUp amt₁ amt₂ nf))).support) :
    ∃ (t rt t₁ t₂ : T),
      let p := D.nextParams (State.init : State M R Nf T) r spend maxTopUp
      let x : Receipt M R Nf T := ⟨⟨p, t, nf⟩, rt⟩
      let pr : Presentation M R Nf T := ⟨r, x⟩
      z.1.2.presented = [pr] ∧
      z.1.2.grants = [⟨r, x, amt₁, t₁⟩, ⟨r, x, amt₂, t₂⟩] ∧
      z.1.2.updates = [⟨pr, amt₁, true⟩, ⟨pr, amt₂, true⟩] ∧
      z.2.corrupted = [] := by
  obtain ⟨pk, hpk, hrun⟩ := mem_support_law hz
  unfold doubleRefundAdversary at hrun
  obtain ⟨c, s₁, a₁, hq₁, hrun⟩ := mem_support_runWith_query_bind hrun
  obtain ⟨t, ht, rfl, rfl, rfl⟩ := step_challenge hq₁
  obtain ⟨rt, s₂, a₂, hq₂, hrun⟩ := mem_support_runWith_query_bind hrun
  obtain ⟨rt, hrt, rfl, rfl, rfl⟩ := step_present_of_accepts hq₂
    ⟨rfl, fun ho => by simp [Deployment.nextParams, ho],
      by simp [State.Used, State.addChallenge, State.init]⟩
    (by simp) (fun _ => verdict_eq_true hauth hpk rfl ht (by simp) (by simp))
  dsimp only at hrun
  set p := D.nextParams (State.init : State M R Nf T) r spend maxTopUp
  set x : Receipt M R Nf T := ⟨⟨p, t, nf⟩, rt⟩
  set pr : Presentation M R Nf T := ⟨r, x⟩
  obtain ⟨_, s₃, a₃, h₃, hrun⟩ := mem_support_runWith_query_bind hrun
  obtain ⟨-, rfl, rfl⟩ := step_deliver_of_accepts h₃
    ⟨fun ho => by simp [x, p, Deployment.nextParams, ho], fun h => by simp [hn] at h⟩
    (by simp [x, p]) (fun _ => verdict_eq_true hauth hpk (by simp) hrt (by simp) (by simp [p]))
  obtain ⟨_, s₄, a₄, h₄, hrun⟩ := mem_support_runWith_query_bind hrun
  obtain ⟨-, rfl, rfl⟩ := step_deliver_of_accepts h₄
    ⟨fun ho => by simp [x, p, Deployment.nextParams, ho], fun h => by simp [hn] at h⟩
    (by simp [x, p]) (fun _ => verdict_eq_true hauth hpk (by simp) hrt (by simp) (by simp [p]))
  obtain ⟨g₁, s₅, a₅, h₅, hrun⟩ := mem_support_runWith_query_bind hrun
  obtain ⟨t₁, ht₁, rfl, rfl, rfl⟩ := step_authorize_of_ok h₅
    (by simp [State.AuthorizeOk, State.grantCount, State.sessionCount, State.addSession,
      Deployment.present, State.addChallenge, State.init])
  obtain ⟨g₂, s₆, a₆, h₆, hrun⟩ := mem_support_runWith_query_bind hrun
  obtain ⟨t₂, ht₂, rfl, rfl, rfl⟩ := step_authorize_of_ok h₆
    (by simp [State.AuthorizeOk, State.grantCount, State.sessionCount, State.addGrant,
      State.addSession, Deployment.present, State.addChallenge, State.init])
  dsimp only at hrun
  obtain ⟨_, s₇, a₇, h₇, hrun⟩ := mem_support_runWith_query_bind hrun
  obtain ⟨hupd₁, rfl⟩ := step_finalize_of_accepts (pr := pr) h₇
    (by simp [State.presentationOf, State.addGrant, State.addSession, Deployment.present,
      State.addChallenge, State.init, pr, x])
    h₁ (by simp [pr, x])
    (fun _ => verdict_eq_true hauth hpk (by simp) ht₁ (by simp) (by simp [x]))
  have hs₇ : s₇ = _ := congrArg Prod.snd hupd₁
  simp only [Deployment.applyUpdate, State.addGrant, State.addSession, Deployment.present,
    State.addChallenge, State.init, Bool.false_eq_true, ↓reduceIte, List.not_mem_nil, false_and,
    exists_false, and_false] at hs₇
  subst hs₇
  obtain ⟨_, s₈, a₈, h₈, hrun⟩ := mem_support_runWith_query_bind hrun
  obtain ⟨hupd₂, rfl⟩ := step_finalize_of_accepts (pr := pr) h₈
    (by simp [State.presentationOf, State.addUpdate, pr, x])
    h₂ (by simp [pr, x])
    (fun _ => verdict_eq_true hauth hpk (by simp) ht₂ (by simp) (by simp [x]))
  have hs₈ : s₈ = _ := congrArg Prod.snd hupd₂
  simp only [Deployment.applyUpdate, State.addUpdate, List.nil_append, List.mem_singleton,
    exists_eq_left, true_and, hne, ↓reduceIte, hu, Bool.false_eq_true, false_and] at hs₈
  subst hs₈
  obtain ⟨hzs, hza⟩ := eq_of_mem_support_runWith_pure hrun
  dsimp only at hzs hza
  exact ⟨t, rt, t₁, t₂, by simp [hzs, pr, x, p], by simp [hzs, x, p], by simp [hzs, pr, x, p],
    by simp [hza]⟩

/-- **At least one of `FIX_ONE_UPDATE` and `FIX_SPEND_NONCE` is necessary for S10.** When both are
off, even with `FIX_ZERO_DEFAULT`, `FIX_ORIGIN`, and per-Relying-Party keys, two distinct positive
in-bounds refunds `amt₁ ≠ amt₂` (each `≤ spend + maxTopUp`) for two sessions on one receipt are
both recorded, giving `State.credited = amt₁ + amt₂` and exceeding every grant with probability
one.

Caveats: (a) distinctness `amt₁ ≠ amt₂` is needed because `Deployment.applyUpdate` unconditionally
deduplicates repeated `(presentation, amount)` pairs; (b) `State.credited` (`sum`)
over-approximates single-nullifier VOLE-ACT/EC-ACT updates, which yield `State.maxCredited` (`max`,
not `sum`). For the single-nullifier ACT hazards, see `upgrade_revocation_game_eq_one` and
`double_refund_multiple_updates_eq_one`. -/
theorem double_refund_game_eq_one (hauth : auth.Complete) (hn : D.fixes.spendNonce = false)
    (hu : D.fixes.oneUpdate = false) (r : R) {spend maxTopUp amt₁ amt₂ : U16}
    (h₁pos : 0 < amt₁.val) (h₂pos : 0 < amt₂.val) (hne : amt₁ ≠ amt₂)
    (h₁ : amt₁.val ≤ spend.val + maxTopUp.val) (h₂ : amt₂.val ≤ spend.val + maxTopUp.val)
    (nf : Nf) : Pr[double_refund_game D auth r spend maxTopUp amt₁ amt₂ nf] = 1 := by
  unfold double_refund_game S10_game
  refine pr_exp_eq_one fun z hz => ?_
  obtain ⟨t, rt, t₁, t₂, hpr, hgr, hup, hcor⟩ :=
    doubleRefund_support hauth hn hu r hne h₁ h₂ nf hz
  rw [decide_eq_true_eq]
  set p := D.nextParams (State.init : State M R Nf T) r spend maxTopUp
  set pr : Presentation M R Nf T := ⟨r, ⟨⟨p, t, nf⟩, rt⟩⟩
  have hcred : z.1.2.credited pr = amt₁.val + amt₂.val := by
    simp [State.credited, hup, pr, p]
  refine ⟨pr, by simp [hpr, pr, p], by simp [hcor], by omega, fun g hg _ _ => ?_⟩
  rw [hgr] at hg
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl <;> (dsimp only; omega)

/-- Without `FIX_ONE_UPDATE` and `FIX_SPEND_NONCE`, two distinct in-bounds refunds summing past
`spend + maxTopUp` (for example `1 + 2 > 2 + 0`) break the additive per-presentation refund cap
`credited_cap_game` with probability one, even though every individual update passes
`Deployment.CapOk`.

Caveats: (a) distinctness avoids `Deployment.applyUpdate`'s `(presentation, amount)` idempotency;
(b) `State.credited` (`sum`) over-approximates single-nullifier VOLE-ACT/EC-ACT updates, where
`State.maxCredited` remains `≤ spend + maxTopUp` (`Inv.maxCredited_le_cap`). -/
theorem double_refund_credited_cap_eq_one (hauth : auth.Complete)
    (hn : D.fixes.spendNonce = false) (hu : D.fixes.oneUpdate = false) (r : R)
    {spend maxTopUp amt₁ amt₂ : U16} (hne : amt₁ ≠ amt₂)
    (h₁ : amt₁.val ≤ spend.val + maxTopUp.val) (h₂ : amt₂.val ≤ spend.val + maxTopUp.val)
    (hsum : spend.val + maxTopUp.val < amt₁.val + amt₂.val) (nf : Nf) :
    Pr[credited_cap_game D auth (doubleRefundAdversary r spend maxTopUp amt₁ amt₂ nf)] = 1 := by
  unfold credited_cap_game
  refine pr_exp_eq_one fun z hz => ?_
  obtain ⟨t, rt, _, _, hpr, -, hup, -⟩ :=
    doubleRefund_support hauth hn hu r hne h₁ h₂ nf hz
  rw [decide_eq_true_eq]
  set p := D.nextParams (State.init : State M R Nf T) r spend maxTopUp
  refine ⟨⟨r, ⟨⟨p, t, nf⟩, rt⟩⟩, by simp [hpr, p], ?_⟩
  simp [State.credited, hup, p, Deployment.nextParams, hsum]

/-- Without `FIX_ONE_UPDATE` and `FIX_SPEND_NONCE`, the same two distinct in-bounds refunds break
additive aggregate refund conservation `refund_conservation_game` with probability one. Subject to
the same caveats as `double_refund_credited_cap_eq_one`: `(presentation, amount)` idempotency
requires `amt₁ ≠ amt₂`, and `sum` over-approximates single-nullifier ACT (`max`). -/
theorem double_refund_conservation_eq_one (hauth : auth.Complete)
    (hn : D.fixes.spendNonce = false) (hu : D.fixes.oneUpdate = false) (r : R)
    {spend maxTopUp amt₁ amt₂ : U16} (hne : amt₁ ≠ amt₂)
    (h₁ : amt₁.val ≤ spend.val + maxTopUp.val) (h₂ : amt₂.val ≤ spend.val + maxTopUp.val)
    (hsum : spend.val + maxTopUp.val < amt₁.val + amt₂.val) (nf : Nf) :
    Pr[refund_conservation_game D auth
      (doubleRefundAdversary r spend maxTopUp amt₁ amt₂ nf)] = 1 := by
  unfold refund_conservation_game
  refine pr_exp_eq_one fun z hz => ?_
  obtain ⟨_, _, _, _, hpr, -, hup, -⟩ :=
    doubleRefund_support hauth hn hu r hne h₁ h₂ nf hz
  rw [decide_eq_true_eq]
  simp [TotalRefundExceedsCap, hpr, hup, Deployment.nextParams, hsum]

/-- Without `FIX_ONE_UPDATE` and `FIX_SPEND_NONCE`, `doubleRefundAdversary` records two distinct
updates for the same presentation, winning `multiple_updates_game` with probability one. -/
theorem double_refund_multiple_updates_eq_one (hauth : auth.Complete)
    (hn : D.fixes.spendNonce = false) (hu : D.fixes.oneUpdate = false) (r : R)
    {spend maxTopUp amt₁ amt₂ : U16} (hne : amt₁ ≠ amt₂)
    (h₁ : amt₁.val ≤ spend.val + maxTopUp.val) (h₂ : amt₂.val ≤ spend.val + maxTopUp.val)
    (nf : Nf) :
    Pr[multiple_updates_game D auth
      (doubleRefundAdversary r spend maxTopUp amt₁ amt₂ nf)] = 1 := by
  unfold multiple_updates_game
  refine pr_exp_eq_one fun z hz => ?_
  obtain ⟨_, _, _, _, -, -, hup, -⟩ :=
    doubleRefund_support hauth hn hu r hne h₁ h₂ nf hz
  rw [decide_eq_true_eq]
  simp [MultipleUpdates, hup]

/-- The single-nullifier revocation-upgrade experiment: `max_revocation_game` against
`doubleRefundAdversary` obtaining a `0` revocation grant followed by a positive grant `amt`. -/
def upgrade_revocation_game (D : Deployment I M R) (auth : AuthScheme I K P (Msg M R Nf T) T)
    (r : R) (spend maxTopUp amt : U16) (nf : Nf) : Experiment :=
  max_revocation_game D auth (doubleRefundAdversary r spend maxTopUp 0 amt nf)

/-- **Revocation upgrade under `State.maxCredited`.** Without `FIX_SPEND_NONCE` and
`FIX_ONE_UPDATE`, even with `FIX_ZERO_DEFAULT`, `FIX_ORIGIN`, and per-Relying-Party keys, replaying
one receipt after a `0` revocation grant and obtaining a positive in-bounds grant `amt` upgrades
`State.maxCredited` from `0` to `amt`, winning `max_revocation_game` with probability one. Unlike
the additive `double_refund_*` bounds, this reflects a genuine single-nullifier VOLE-ACT/EC-ACT
hazard. -/
theorem upgrade_revocation_game_eq_one (hauth : auth.Complete)
    (hn : D.fixes.spendNonce = false) (hu : D.fixes.oneUpdate = false) (r : R)
    {spend maxTopUp amt : U16} (hpos : 0 < amt.val)
    (hcap : amt.val ≤ spend.val + maxTopUp.val) (nf : Nf) :
    Pr[upgrade_revocation_game D auth r spend maxTopUp amt nf] = 1 := by
  unfold upgrade_revocation_game max_revocation_game
  refine pr_exp_eq_one fun z hz => ?_
  have hne : (0 : U16) ≠ amt := fun h => by simp [← h] at hpos
  obtain ⟨t, rt, t₁, _, hpr, hgr, hup, hcor⟩ :=
    doubleRefund_support hauth hn hu r hne (Nat.zero_le _) hcap nf hz
  rw [decide_eq_true_eq]
  set p := D.nextParams (State.init : State M R Nf T) r spend maxTopUp
  set x : Receipt M R Nf T := ⟨⟨p, t, nf⟩, rt⟩
  set pr : Presentation M R Nf T := ⟨r, x⟩
  refine ⟨pr, by simp [hpr, pr, x, p], by simp [hcor], ⟨r, x, 0, t₁⟩,
    by simp [hgr, x, p], rfl, rfl, ?_⟩
  simp [State.maxCredited, hup, pr, x, p, hpos]

/-! ### Without `FIX_ONE_UPDATE` alone: multiple updates and corrupt-RP double refund -/

/-- The adversary (with zero corruptions) that answers one challenge of `r`, triggers a
Client-initiated default `finalize`, then delivers the receipt once, obtains an honest refund
context for `amt`, and calls `finalize` a second time. -/
def honestMultipleUpdatesAdversary (r : R) (spend maxTopUp amt : U16) (nf : Nf) :
    Adversary K P M R Nf T Unit := fun _ => do
  let c ← ProbOracleComp.query (spec := Spec K M R Nf T) (.challenge r spend maxTopUp)
  let rt ← ProbOracleComp.query (spec := Spec K M R Nf T) (.present r c.1 c.2 nf false)
  match rt with
  | none => pure ()
  | some rt => do
    let x : Receipt M R Nf T := ⟨⟨c.1, c.2, nf⟩, rt⟩
    let _ ← ProbOracleComp.query (spec := Spec K M R Nf T) (.finalize x none)
    let _ ← ProbOracleComp.query (spec := Spec K M R Nf T) (.deliver r x)
    let g ← ProbOracleComp.query (spec := Spec K M R Nf T) (.authorize r x amt)
    match g with
    | none => pure ()
    | some t => do
      let _ ← ProbOracleComp.query (spec := Spec K M R Nf T) (.finalize x (some (amt, t)))
      pure ()

/-- The `multiple_updates_game` experiment against `honestMultipleUpdatesAdversary`. -/
def multiple_updates_necessity_game (D : Deployment I M R)
    (auth : AuthScheme I K P (Msg M R Nf T) T) (r : R) (spend maxTopUp amt : U16) (nf : Nf) :
    Experiment :=
  multiple_updates_game D auth (honestMultipleUpdatesAdversary r spend maxTopUp amt nf)

/-- **`FIX_ONE_UPDATE` is necessary for `multiple_updates_game` even without corruption.** When
`FIX_ONE_UPDATE` is off and `FIX_ZERO_DEFAULT` is on (with `FIX_SPEND_NONCE` and `FIX_ORIGIN`
arbitrary, in particular all three other rules on), a Client-initiated `finalize` (`0`) followed
by an honest positive refund `amt` records two updates for the same presentation with probability
one. (In an additive scheme this would also duplicate the change balance `c - s`, and in
`Credential/` it violates the one-update-per-presentation invariant.) -/
theorem multiple_updates_necessity_game_eq_one (hauth : auth.Complete)
    (hu : D.fixes.oneUpdate = false) (hz : D.fixes.zeroDefault = true) (r : R)
    {spend maxTopUp amt : U16} (hpos : 0 < amt.val)
    (hcap : amt.val ≤ spend.val + maxTopUp.val) (nf : Nf) :
    Pr[multiple_updates_necessity_game D auth r spend maxTopUp amt nf] = 1 := by
  unfold multiple_updates_necessity_game multiple_updates_game
  refine pr_exp_eq_one fun z hmem => ?_
  obtain ⟨pk, hpk, hrun⟩ := mem_support_law hmem
  unfold honestMultipleUpdatesAdversary at hrun
  obtain ⟨c, s₁, a₁, h₁, hrun⟩ := mem_support_runWith_query_bind hrun
  obtain ⟨t, ht, rfl, rfl, rfl⟩ := step_challenge h₁
  obtain ⟨rt, s₂, a₂, h₂, hrun⟩ := mem_support_runWith_query_bind hrun
  obtain ⟨rt, hrt, rfl, rfl, rfl⟩ := step_present_of_accepts h₂
    ⟨rfl, fun ho => by simp [Deployment.nextParams, ho],
      by simp [State.Used, State.addChallenge, State.init]⟩
    (by simp) (fun _ => verdict_eq_true hauth hpk rfl ht (by simp) (by simp))
  dsimp only at hrun
  set p := D.nextParams (State.init : State M R Nf T) r spend maxTopUp
  set x : Receipt M R Nf T := ⟨⟨p, t, nf⟩, rt⟩
  set pr : Presentation M R Nf T := ⟨r, x⟩
  obtain ⟨_, s₃, a₃, h₃, hrun⟩ := mem_support_runWith_query_bind hrun
  obtain ⟨hupd₁, rfl⟩ := step_finalize_client (pr := pr) h₃
    (by simp [State.presentationOf, Deployment.present, State.addChallenge, State.init, pr, x])
  have hs₃ : s₃ = _ := congrArg Prod.snd hupd₁
  simp only [Deployment.applyUpdate, Deployment.present, State.addChallenge, State.init,
    Deployment.defaultRefund, hz, Bool.false_eq_true, ↓reduceIte, List.not_mem_nil, false_and,
    exists_false, and_false] at hs₃
  subst hs₃
  obtain ⟨_, s₄, a₄, h₄, hrun⟩ := mem_support_runWith_query_bind hrun
  obtain ⟨-, rfl, rfl⟩ := step_deliver_of_accepts h₄
    ⟨fun ho => by simp [x, p, Deployment.nextParams, ho], fun _ =>
      ⟨by simp [State.Issued, State.addUpdate, x, p],
       by simp [State.Answered, State.addUpdate]⟩⟩
    (by simp [x, p]) (fun _ => verdict_eq_true hauth hpk (by simp) hrt (by simp) (by simp [p]))
  obtain ⟨g, s₅, a₅, h₅, hrun⟩ := mem_support_runWith_query_bind hrun
  obtain ⟨tg, htg, rfl, rfl, rfl⟩ := step_authorize_of_ok h₅
    (by simp [State.AuthorizeOk, State.grantCount, State.sessionCount, State.addSession,
      State.addUpdate])
  dsimp only at hrun
  obtain ⟨_, s₆, a₆, h₆, hrun⟩ := mem_support_runWith_query_bind hrun
  obtain ⟨hupd₂, rfl⟩ := step_finalize_of_accepts (pr := pr) h₆
    (by simp [State.presentationOf, State.addGrant, State.addSession, State.addUpdate, pr, x])
    hcap (by simp [pr, x])
    (fun _ => verdict_eq_true hauth hpk (by simp) htg (by simp) (by simp [x]))
  have hne : (0 : U16) ≠ amt := fun h => by simp [← h] at hpos
  have hs₆ : s₆ = _ := congrArg Prod.snd hupd₂
  simp only [Deployment.applyUpdate, State.addGrant, State.addSession, State.addUpdate,
    List.nil_append, List.mem_singleton, exists_eq_left, true_and, hne, ↓reduceIte, hu,
    Bool.false_eq_true, false_and] at hs₆
  subst hs₆
  obtain ⟨hzs, -⟩ := eq_of_mem_support_runWith_pure hrun
  dsimp only at hzs ⊢
  rw [hzs, decide_eq_true_eq]
  simp [MultipleUpdates]

/-- The adversary that answers one challenge of `r`, corrupts `r`, forges two refund contexts for
amounts `amt₁` and `amt₂` on the same receipt, and submits both to `finalize`. -/
def corruptRPDoubleRefundAdversary (r : R) (spend maxTopUp amt₁ amt₂ : U16) (nf : Nf) :
    Adversary K P M R Nf T Unit := fun _ => do
  let c ← ProbOracleComp.query (spec := Spec K M R Nf T) (.challenge r spend maxTopUp)
  let rt ← ProbOracleComp.query (spec := Spec K M R Nf T) (.present r c.1 c.2 nf false)
  match rt with
  | none => pure ()
  | some rt => do
    let x : Receipt M R Nf T := ⟨⟨c.1, c.2, nf⟩, rt⟩
    let _ ← ProbOracleComp.query (spec := Spec K M R Nf T) (.corrupt r)
    let f₁ ← ProbOracleComp.query (spec := Spec K M R Nf T) (.forge r (.refund amt₁ x))
    let f₂ ← ProbOracleComp.query (spec := Spec K M R Nf T) (.forge r (.refund amt₂ x))
    match f₁, f₂ with
    | some t₁, some t₂ => do
      let _ ← ProbOracleComp.query (spec := Spec K M R Nf T) (.finalize x (some (amt₁, t₁)))
      let _ ← ProbOracleComp.query (spec := Spec K M R Nf T) (.finalize x (some (amt₂, t₂)))
      pure ()
    | _, _ => pure ()

private theorem corruptRPDoubleRefund_support (hauth : auth.Complete)
    (hu : D.fixes.oneUpdate = false) (r : R) {spend maxTopUp amt₁ amt₂ : U16}
    (hne : amt₁ ≠ amt₂) (h₁ : amt₁.val ≤ spend.val + maxTopUp.val)
    (h₂ : amt₂.val ≤ spend.val + maxTopUp.val) (nf : Nf)
    {z : (Unit × State M R Nf T) × AState I K M R Nf T}
    (hz : z ∈ (Auth.law auth
      (D.reduction (corruptRPDoubleRefundAdversary r spend maxTopUp amt₁ amt₂ nf))).support) :
    ∃ (t rt : T),
      let p := D.nextParams (State.init : State M R Nf T) r spend maxTopUp
      let pr : Presentation M R Nf T := ⟨r, ⟨⟨p, t, nf⟩, rt⟩⟩
      z.1.2.presented = [pr] ∧ z.1.2.updates = [⟨pr, amt₁, true⟩, ⟨pr, amt₂, true⟩] := by
  obtain ⟨pk, hpk, hrun⟩ := mem_support_law hz
  unfold corruptRPDoubleRefundAdversary at hrun
  obtain ⟨c, s₁, a₁, hq₁, hrun⟩ := mem_support_runWith_query_bind hrun
  obtain ⟨t, ht, rfl, rfl, rfl⟩ := step_challenge hq₁
  obtain ⟨rt, s₂, a₂, hq₂, hrun⟩ := mem_support_runWith_query_bind hrun
  obtain ⟨rt, -, rfl, rfl, rfl⟩ := step_present_of_accepts hq₂
    ⟨rfl, fun ho => by simp [Deployment.nextParams, ho],
      by simp [State.Used, State.addChallenge, State.init]⟩
    (by simp) (fun _ => verdict_eq_true hauth hpk rfl ht (by simp) (by simp))
  dsimp only at hrun
  set p := D.nextParams (State.init : State M R Nf T) r spend maxTopUp
  set x : Receipt M R Nf T := ⟨⟨p, t, nf⟩, rt⟩
  set pr : Presentation M R Nf T := ⟨r, x⟩
  obtain ⟨_, s₃, a₃, hq₃, hrun⟩ := mem_support_runWith_query_bind hrun
  obtain ⟨-, rfl, rfl⟩ := step_corrupt hq₃
  obtain ⟨f₁, s₄, a₄, hq₄, hrun⟩ := mem_support_runWith_query_bind hrun
  obtain ⟨t₁, ht₁, rfl, rfl, rfl⟩ := step_forge_of_corrupted hq₄ (by simp [State.addCorrupted])
  obtain ⟨f₂, s₅, a₅, hq₅, hrun⟩ := mem_support_runWith_query_bind hrun
  obtain ⟨t₂, ht₂, rfl, rfl, rfl⟩ := step_forge_of_corrupted hq₅ (by simp [State.addCorrupted])
  dsimp only at hrun
  obtain ⟨_, s₆, a₆, hq₆, hrun⟩ := mem_support_runWith_query_bind hrun
  obtain ⟨hupd₁, rfl⟩ := step_finalize_of_accepts (pr := pr) hq₆
    (by simp [State.presentationOf, State.addCorrupted, Deployment.present, State.addChallenge,
      State.init, pr, x])
    h₁ (by simp [pr, x])
    (fun _ => verdict_eq_true hauth hpk (by simp) ht₁ (by simp) (by simp [x]))
  have hs₆ : s₆ = _ := congrArg Prod.snd hupd₁
  simp only [Deployment.applyUpdate, State.addCorrupted, Deployment.present, State.addChallenge,
    State.init, Bool.false_eq_true, ↓reduceIte, List.not_mem_nil, false_and, exists_false,
    and_false] at hs₆
  subst hs₆
  obtain ⟨_, s₇, a₇, hq₇, hrun⟩ := mem_support_runWith_query_bind hrun
  obtain ⟨hupd₂, rfl⟩ := step_finalize_of_accepts (pr := pr) hq₇
    (by simp [State.presentationOf, State.addUpdate, pr, x])
    h₂ (by simp [pr, x])
    (fun _ => verdict_eq_true hauth hpk (by simp) ht₂ (by simp) (by simp [x]))
  have hs₇ : s₇ = _ := congrArg Prod.snd hupd₂
  simp only [Deployment.applyUpdate, State.addUpdate, List.nil_append, List.mem_singleton,
    exists_eq_left, true_and, hne, ↓reduceIte, hu, Bool.false_eq_true, false_and] at hs₇
  subst hs₇
  obtain ⟨hzs, -⟩ := eq_of_mem_support_runWith_pure hrun
  dsimp only at hzs
  exact ⟨t, rt, by simp [hzs, pr, x, p], by simp [hzs, pr, x, p]⟩

/-- **`FIX_ONE_UPDATE` alone is necessary for `credited_cap_game`.** With only `oneUpdate = false`
(`spendNonce`, `origin`, and `zeroDefault` all arbitrary, in particular all `true`), a corrupted
Relying Party forges two distinct in-bounds refund contexts summing past `spend + maxTopUp` and
wins `credited_cap_game` with probability one.

Caveats: (a) distinctness avoids `Deployment.applyUpdate`'s `(presentation, amount)` idempotency;
(b) `State.credited` (`sum`) over-approximates single-nullifier VOLE-ACT/EC-ACT updates, which
yield `State.maxCredited` (`max`, bounded by `spend + maxTopUp`). -/
theorem corruptRP_double_refund_eq_one (hauth : auth.Complete) (hu : D.fixes.oneUpdate = false)
    (r : R) {spend maxTopUp amt₁ amt₂ : U16} (hne : amt₁ ≠ amt₂)
    (h₁ : amt₁.val ≤ spend.val + maxTopUp.val) (h₂ : amt₂.val ≤ spend.val + maxTopUp.val)
    (hsum : spend.val + maxTopUp.val < amt₁.val + amt₂.val) (nf : Nf) :
    Pr[credited_cap_game D auth
      (corruptRPDoubleRefundAdversary r spend maxTopUp amt₁ amt₂ nf)] = 1 := by
  unfold credited_cap_game
  refine pr_exp_eq_one fun z hz => ?_
  obtain ⟨t, rt, hpr, hup⟩ := corruptRPDoubleRefund_support hauth hu r hne h₁ h₂ nf hz
  rw [decide_eq_true_eq]
  set p := D.nextParams (State.init : State M R Nf T) r spend maxTopUp
  refine ⟨⟨r, ⟨⟨p, t, nf⟩, rt⟩⟩, by simp [hpr, p], ?_⟩
  simp [State.credited, hup, p, Deployment.nextParams, hsum]

/-- **`FIX_ONE_UPDATE` alone is necessary for `refund_conservation_game`.** With only
`oneUpdate = false` (all other rules arbitrary), a corrupted Relying Party wins
`refund_conservation_game` with probability one. Subject to the same caveats as
`corruptRP_double_refund_eq_one` (`(presentation, amount)` idempotency and additive `sum`
over-approximating single-nullifier ACT `max`). -/
theorem corruptRP_double_refund_conservation_eq_one (hauth : auth.Complete)
    (hu : D.fixes.oneUpdate = false) (r : R) {spend maxTopUp amt₁ amt₂ : U16} (hne : amt₁ ≠ amt₂)
    (h₁ : amt₁.val ≤ spend.val + maxTopUp.val) (h₂ : amt₂.val ≤ spend.val + maxTopUp.val)
    (hsum : spend.val + maxTopUp.val < amt₁.val + amt₂.val) (nf : Nf) :
    Pr[refund_conservation_game D auth
      (corruptRPDoubleRefundAdversary r spend maxTopUp amt₁ amt₂ nf)] = 1 := by
  unfold refund_conservation_game
  refine pr_exp_eq_one fun z hz => ?_
  obtain ⟨_, _, hpr, hup⟩ := corruptRPDoubleRefund_support hauth hu r hne h₁ h₂ nf hz
  rw [decide_eq_true_eq]
  simp [TotalRefundExceedsCap, hpr, hup, Deployment.nextParams, hsum]

/-- **`FIX_ONE_UPDATE` alone is necessary for `multiple_updates_game` (all other rules
arbitrary).** With only `oneUpdate = false`, a corrupted Relying Party causes two distinct updates
to be recorded for one presentation with probability one. -/
theorem corruptRP_double_refund_multiple_updates_eq_one (hauth : auth.Complete)
    (hu : D.fixes.oneUpdate = false) (r : R) {spend maxTopUp amt₁ amt₂ : U16} (hne : amt₁ ≠ amt₂)
    (h₁ : amt₁.val ≤ spend.val + maxTopUp.val) (h₂ : amt₂.val ≤ spend.val + maxTopUp.val)
    (nf : Nf) :
    Pr[multiple_updates_game D auth
      (corruptRPDoubleRefundAdversary r spend maxTopUp amt₁ amt₂ nf)] = 1 := by
  unfold multiple_updates_game
  refine pr_exp_eq_one fun z hz => ?_
  obtain ⟨_, _, -, hup⟩ := corruptRPDoubleRefund_support hauth hu r hne h₁ h₂ nf hz
  rw [decide_eq_true_eq]
  simp [MultipleUpdates, hup]

/-! ### Without `FIX_ONE_UPDATE` and `FIX_ORIGIN`: `S10_game_nonce_le` needs origin binding -/

/-- The adversary that gets matching challenges from `r₁` and `r₂`, answers `r₁`'s challenge once,
delivers the receipt to both, obtains refund `amt₁` from `r₁` and `amt₂` from `r₂`, and submits
both to `finalize`. -/
def crossRPDoubleRefundAdversary (r₁ r₂ : R) (spend maxTopUp amt₁ amt₂ : U16) (nf : Nf) :
    Adversary K P M R Nf T Unit := fun _ => do
  let c₁ ← ProbOracleComp.query (spec := Spec K M R Nf T) (.challenge r₁ spend maxTopUp)
  let _ ← ProbOracleComp.query (spec := Spec K M R Nf T) (.challenge r₂ spend maxTopUp)
  let rt ← ProbOracleComp.query (spec := Spec K M R Nf T) (.present r₁ c₁.1 c₁.2 nf false)
  match rt with
  | none => pure ()
  | some rt => do
    let x : Receipt M R Nf T := ⟨⟨c₁.1, c₁.2, nf⟩, rt⟩
    let _ ← ProbOracleComp.query (spec := Spec K M R Nf T) (.deliver r₁ x)
    let _ ← ProbOracleComp.query (spec := Spec K M R Nf T) (.deliver r₂ x)
    let g₁ ← ProbOracleComp.query (spec := Spec K M R Nf T) (.authorize r₁ x amt₁)
    let g₂ ← ProbOracleComp.query (spec := Spec K M R Nf T) (.authorize r₂ x amt₂)
    match g₁, g₂ with
    | some t₁, some t₂ => do
      let _ ← ProbOracleComp.query (spec := Spec K M R Nf T) (.finalize x (some (amt₁, t₁)))
      let _ ← ProbOracleComp.query (spec := Spec K M R Nf T) (.finalize x (some (amt₂, t₂)))
      pure ()
    | _, _ => pure ()

/-- The experiment of S10 against `crossRPDoubleRefundAdversary`. -/
def crossRP_double_refund_game (D : Deployment I M R) (auth : AuthScheme I K P (Msg M R Nf T) T)
    (r₁ r₂ : R) (spend maxTopUp amt₁ amt₂ : U16) (nf : Nf) : Experiment :=
  S10_game D auth (crossRPDoubleRefundAdversary r₁ r₂ spend maxTopUp amt₁ amt₂ nf)

/-- **`S10_game_nonce_le` needs origin binding.** Even when `FIX_ZERO_DEFAULT` and
`FIX_SPEND_NONCE` are both on, if `FIX_ONE_UPDATE` and `FIX_ORIGIN` are off and two distinct
Relying Parties share a key, each can grant a distinct positive in-bounds refund on the same
receipt and both updates are recorded, winning `S10_game` with probability one.

Caveats: (1) when `FIX_SPEND_NONCE` is on, this relies on `Deployment.nextParams`'s deterministic
per-Relying-Party counter nonce starting at `0` (versus `nonce = random(32)`, collision
probability `2 ^ (-256)`) and on `auth.Deterministic` (because `State.Issued` checks `c.ctx`);
(2) distinctness `amt₁ ≠ amt₂` avoids `Deployment.applyUpdate`'s `(presentation, amount)`
idempotency; (3) `State.credited` (`sum`) over-approximates single-nullifier VOLE-ACT/EC-ACT
updates (which yield `State.maxCredited`, not `sum`). -/
theorem crossRP_double_refund_game_eq_one (hauth : auth.Complete) (ho : D.fixes.origin = false)
    (hu : D.fixes.oneUpdate = false) (hdet : D.fixes.spendNonce = true → auth.Deterministic)
    {r₁ r₂ : R} (hr : r₁ ≠ r₂) (hkey : D.keyOf r₁ = D.keyOf r₂)
    {spend maxTopUp amt₁ amt₂ : U16} (h₁pos : 0 < amt₁.val) (h₂pos : 0 < amt₂.val)
    (hne : amt₁ ≠ amt₂) (h₁ : amt₁.val ≤ spend.val + maxTopUp.val)
    (h₂ : amt₂.val ≤ spend.val + maxTopUp.val) (nf : Nf) :
    Pr[crossRP_double_refund_game D auth r₁ r₂ spend maxTopUp amt₁ amt₂ nf] = 1 := by
  unfold crossRP_double_refund_game S10_game
  refine pr_exp_eq_one fun z hz => ?_
  obtain ⟨pk, hpk, hrun⟩ := mem_support_law hz
  obtain ⟨t₁, t₂, rt, hrun⟩ := crossRP_prefix_support hauth ho hdet hr hkey spend maxTopUp nf hpk
    (fun x => do
      let g₁ ← ProbOracleComp.query (spec := Spec K M R Nf T) (.authorize r₁ x amt₁)
      let g₂ ← ProbOracleComp.query (spec := Spec K M R Nf T) (.authorize r₂ x amt₂)
      match g₁, g₂ with
      | some t₁, some t₂ => do
        let _ ← ProbOracleComp.query (spec := Spec K M R Nf T) (.finalize x (some (amt₁, t₁)))
        let _ ← ProbOracleComp.query (spec := Spec K M R Nf T) (.finalize x (some (amt₂, t₂)))
        pure ()
      | _, _ => pure ()) hrun
  set p := D.nextParams (State.init : State M R Nf T) r₁ spend maxTopUp
  set x : Receipt M R Nf T := ⟨⟨p, t₁, nf⟩, rt⟩
  set pr : Presentation M R Nf T := ⟨r₁, x⟩
  dsimp only at hrun
  obtain ⟨g₁, s₆, a₆, h₆, hrun⟩ := mem_support_runWith_query_bind hrun
  obtain ⟨u₁, hu₁, rfl, rfl, rfl⟩ := step_authorize_of_ok h₆
    (by simp [State.AuthorizeOk, State.grantCount, State.sessionCount, State.addSession,
      Deployment.present, State.addChallenge, State.init, hr.symm])
  obtain ⟨g₂, s₇, a₇, h₇, hrun⟩ := mem_support_runWith_query_bind hrun
  obtain ⟨u₂, hu₂, rfl, rfl, rfl⟩ := step_authorize_of_ok h₇
    (by simp [State.AuthorizeOk, State.grantCount, State.sessionCount, State.addGrant,
      State.addSession, Deployment.present, State.addChallenge, State.init, hr])
  dsimp only at hrun
  obtain ⟨_, s₈, a₈, h₈, hrun⟩ := mem_support_runWith_query_bind hrun
  obtain ⟨hupd₁, rfl⟩ := step_finalize_of_accepts (pr := pr) h₈
    (by simp [State.presentationOf, State.addGrant, State.addSession, Deployment.present,
      State.addChallenge, State.init, pr, x, p])
    h₁ (by simp [pr, p])
    (fun _ => verdict_eq_true hauth hpk (by simp) hu₁ (by simp) (by simp [p]))
  have hs₈ : s₈ = _ := congrArg Prod.snd hupd₁
  simp only [Deployment.applyUpdate, State.addGrant, State.addSession, Deployment.present,
    State.addChallenge, State.init, Bool.false_eq_true, ↓reduceIte, List.not_mem_nil, false_and,
    exists_false, and_false] at hs₈
  subst hs₈
  obtain ⟨_, s₉, a₉, h₉, hrun⟩ := mem_support_runWith_query_bind hrun
  obtain ⟨hupd₂, rfl⟩ := step_finalize_of_accepts (pr := pr) h₉
    (by simp [State.presentationOf, State.addUpdate, pr, x, p])
    h₂ (by simp [pr, p, hkey])
    (fun _ hok => by
      dsimp only [pr] at hok
      rw [hkey] at hok
      exact verdict_eq_true hauth hpk (by simp) hu₂ (by simp) (by simp [p]) hok)
  have hs₉ : s₉ = _ := congrArg Prod.snd hupd₂
  simp only [Deployment.applyUpdate, State.addUpdate, List.nil_append, List.mem_singleton,
    exists_eq_left, true_and, hne, ↓reduceIte, hu, Bool.false_eq_true, false_and] at hs₉
  subst hs₉
  obtain ⟨hzs, hza⟩ := eq_of_mem_support_runWith_pure hrun
  dsimp only at hzs hza ⊢
  rw [hzs, hza, decide_eq_true_eq]
  refine ⟨pr, by simp [pr, x, p], by simp, ?_, fun g hg _ _ => ?_⟩
  · simp only [State.credited, List.nil_append, List.cons_append, List.filter_cons,
      List.filter_nil, decide_true, ↓reduceIte, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero]
    omega
  · simp only [List.nil_append, List.cons_append, List.mem_cons, List.not_mem_nil, or_false] at hg
    simp only [State.credited, List.nil_append, List.cons_append, List.filter_cons,
      List.filter_nil, decide_true, ↓reduceIte, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero]
    rcases hg with rfl | rfl <;> (dsimp only; omega)

/-! ### Without role separation: a spend context accepted as a refund context -/

section RoleConfusion

variable {W : Type}

/-- The adversary that asks `r` for a spend challenge, presents it to get a receipt, and then
submits the spend context itself as a refund context for `amount`, without ever calling `deliver`
or `authorize`. -/
def roleConfusionAdversary (r : R) (spend maxTopUp : U16) (nf : Nf) (amount : U16) :
    Adversary K P M R Nf T Unit := fun _ => do
  let c ← ProbOracleComp.query (spec := Spec K M R Nf T) (.challenge r spend maxTopUp)
  let rt ← ProbOracleComp.query (spec := Spec K M R Nf T) (.present r c.1 c.2 nf false)
  match rt with
  | none => pure ()
  | some rt => do
    let _ ← ProbOracleComp.query (spec := Spec K M R Nf T)
      (.finalize ⟨⟨c.1, c.2, nf⟩, rt⟩ (some (amount, c.2)))
    pure ()

/-- The encoding `enc` sends the first spend challenge of `r` to the same encoded value as the
refund of `amount` for every receipt that `S` can issue in answer to it (across all keys in
`S.keyGen`'s support).

Scope note: this is an *abstract* `AuthScheme` separation condition. It is **not** satisfiable by
`Deploy.draftEnc` over any key-dependent MAC (whenever `.refund` is injective in the receipt tag
`rt` and two keys yield `rt₁ ≠ rt₂`, both cannot equal the key-independent `enc (.spend p)`). It is
instantiated in `Witness.confusingEnc` over `singleLookup` (whose counter tags `0` and `1` are
key-independent) to show that `ufRoleAdv = 0` and `bindAdv = 0` do not imply `S10b` or `S10`
without `roleSepAdv`. -/
def ConfusesSpendWithRefund (D : Deployment I M R) (S : AuthScheme I K P W T)
    (enc : Msg M R Nf T → W) (r : R) (spend maxTopUp : U16) (nf : Nf) (amount : U16) : Prop :=
  let p := D.nextParams (State.init : State M R Nf T) r spend maxTopUp
  ∀ pk ∈ (ProbComp.eval S.keyGen).support,
    ∀ ctx ∈ (ProbComp.eval (S.issue (pk.2 (D.keyOf r)) [] (D.keyOf r) (enc (.spend p)))).support,
      ∀ rt ∈ (ProbComp.eval (S.issue (pk.2 (D.keyOf r)) [⟨D.keyOf r, enc (.spend p), ctx⟩]
        (D.keyOf r) (enc (.receipt ⟨p, ctx, nf⟩)))).support,
        enc (.spend p) = enc (.refund amount ⟨⟨p, ctx, nf⟩, rt⟩)

/-- The experiment of S10b against `roleConfusionAdversary` when the authenticator `S` is used
through the encoding `enc`. -/
def role_confusion_game (D : Deployment I M R) (S : AuthScheme I K P W T)
    (enc : Msg M R Nf T → W) (r : R) (spend maxTopUp : U16) (nf : Nf) (amount : U16) :
    Experiment :=
  S10b_game D (S.comap enc) (roleConfusionAdversary r spend maxTopUp nf amount)

private theorem roleConfusion_support {S : AuthScheme I K P W T} (hS : S.Complete)
    {enc : Msg M R Nf T → W} (r : R) {spend maxTopUp amount : U16} (nf : Nf)
    (hcap : amount.val ≤ spend.val + maxTopUp.val)
    (hcol : ConfusesSpendWithRefund D S enc r spend maxTopUp nf amount)
    {z : (Unit × State M R Nf T) × AState I K M R Nf T}
    (hz : z ∈ (Auth.law (S.comap enc)
      (D.reduction (roleConfusionAdversary r spend maxTopUp nf amount))).support) :
    ∃ (t rt : T),
      let p := D.nextParams (State.init : State M R Nf T) r spend maxTopUp
      let pr : Presentation M R Nf T := ⟨r, ⟨⟨p, t, nf⟩, rt⟩⟩
      z.1.2.presented = [pr] ∧ z.1.2.grants = [] ∧
      z.1.2.updates = [⟨pr, amount, true⟩] ∧ z.2.corrupted = [] := by
  have hauth : (S.comap enc).Complete := hS.comap enc
  obtain ⟨pk, hpk, hrun⟩ := mem_support_law hz
  unfold roleConfusionAdversary at hrun
  obtain ⟨c, s₁, a₁, h₁, hrun⟩ := mem_support_runWith_query_bind hrun
  obtain ⟨t, ht, rfl, rfl, rfl⟩ := step_challenge h₁
  obtain ⟨rt, s₂, a₂, h₂, hrun⟩ := mem_support_runWith_query_bind hrun
  obtain ⟨rt, hrt, rfl, rfl, rfl⟩ := step_present_of_accepts h₂
    ⟨rfl, fun ho => by simp [Deployment.nextParams, ho],
      by simp [State.Used, State.addChallenge, State.init]⟩
    (by simp) (fun _ => verdict_eq_true hauth hpk rfl ht (by simp) (by simp))
  dsimp only at hrun
  set p := D.nextParams (State.init : State M R Nf T) r spend maxTopUp
  set x : Receipt M R Nf T := ⟨⟨p, t, nf⟩, rt⟩
  set pr : Presentation M R Nf T := ⟨r, x⟩
  have henc : enc (.spend p) = enc (.refund amount x) := hcol pk hpk t ht rt hrt
  obtain ⟨_, s₃, a₃, h₃, hrun⟩ := mem_support_runWith_query_bind hrun
  obtain ⟨hupd, rfl⟩ := step_finalize_of_verifies (pr := pr) h₃
    (by simp [State.presentationOf, Deployment.present, State.addChallenge, State.init, pr, x])
    hcap (fun ok hok => by
      refine hS.verify_of_issue pk hpk [] (D.keyOf r) (enc (.spend p)) t ht
        ([⟨D.keyOf r, .spend p, t⟩, ⟨D.keyOf r, .receipt ⟨p, t, nf⟩, rt⟩].map (Issued.map enc))
        (by simp [Issued.map]) ok ?_
      simpa [Auth.Verdict, AuthScheme.comap, pr, x, ← henc] using hok)
  have hs₃ : s₃ = _ := congrArg Prod.snd hupd
  obtain ⟨hzs, hza⟩ := eq_of_mem_support_runWith_pure hrun
  dsimp only at hzs hza
  refine ⟨t, rt, ?_, ?_, ?_, by simp [hza]⟩
  · simp [hzs, hs₃, Deployment.applyUpdate, State.addUpdate, Deployment.present,
      State.addChallenge, State.init, pr, x, p]
  · simp [hzs, hs₃, Deployment.applyUpdate, State.addUpdate, Deployment.present,
      State.addChallenge, State.init]
  · simp [hzs, hs₃, Deployment.applyUpdate, State.addUpdate, Deployment.present,
      State.addChallenge, State.init, pr, x, p]

/-- **Role separation is necessary for S10b (abstract `AuthScheme` separation).** Even when every
rule in `Fixes` is on and the underlying authenticator `S` is complete and unforgeable, if `enc`
satisfies `ConfusesSpendWithRefund`, `roleConfusionAdversary` obtains an ungranted update with
probability one. Together with `Witness.confusingLookup_ufRoleAdv_and_bindAdv`, this shows
`roleSepAdv` is needed beyond `ufRoleAdv` and `bindAdv`; it is *not* instantiated by
`Deploy.draftEnc` over a key-dependent MAC (see `ConfusesSpendWithRefund`). -/
theorem role_confusion_game_eq_one {S : AuthScheme I K P W T} (hS : S.Complete)
    {enc : Msg M R Nf T → W} (r : R) {spend maxTopUp amount : U16} (nf : Nf)
    (hcap : amount.val ≤ spend.val + maxTopUp.val)
    (hcol : ConfusesSpendWithRefund D S enc r spend maxTopUp nf amount) :
    Pr[role_confusion_game D S enc r spend maxTopUp nf amount] = 1 := by
  unfold role_confusion_game S10b_game
  refine pr_exp_eq_one fun z hz => ?_
  obtain ⟨t, rt, -, hgr, hup, hcor⟩ :=
    roleConfusion_support hS r nf hcap hcol hz
  rw [decide_eq_true_eq]
  set p := D.nextParams (State.init : State M R Nf T) r spend maxTopUp
  exact ⟨⟨⟨r, ⟨⟨p, t, nf⟩, rt⟩⟩, amount, true⟩,
    by simp [hup, p], rfl, by simp [hcor], by simp [hgr]⟩

/-- When the confused refund amount is positive, `roleConfusionAdversary` also breaks `S10_game`
with probability one, even under `Fixes.all`. As in `role_confusion_game_eq_one`, this is an
abstract `AuthScheme` separation (not instantiated by `Deploy.draftEnc` over a key-dependent
MAC). -/
theorem role_confusion_S10_eq_one {S : AuthScheme I K P W T} (hS : S.Complete)
    {enc : Msg M R Nf T → W} (r : R) {spend maxTopUp amount : U16} (nf : Nf)
    (hpos : 0 < amount.val) (hcap : amount.val ≤ spend.val + maxTopUp.val)
    (hcol : ConfusesSpendWithRefund D S enc r spend maxTopUp nf amount) :
    Pr[S10_game D (S.comap enc) (roleConfusionAdversary r spend maxTopUp nf amount)] = 1 := by
  unfold S10_game
  refine pr_exp_eq_one fun z hz => ?_
  obtain ⟨t, rt, hpr, hgr, hup, hcor⟩ :=
    roleConfusion_support hS r nf hcap hcol hz
  rw [decide_eq_true_eq]
  set p := D.nextParams (State.init : State M R Nf T) r spend maxTopUp
  exact ⟨⟨r, ⟨⟨p, t, nf⟩, rt⟩⟩,
    by simp [hpr, p], by simp [hcor], by simp [State.credited, hup, p, hpos], by simp [hgr]⟩

end RoleConfusion

/-! ### Without strong unforgeability: a mauled receipt opens a session -/

section MalleableSig

variable {SK VK W : Type}

/-- The adversary that answers one challenge of `r`, flips the trailing bit of the receipt's
signature, and delivers the modified receipt to `r`. -/
def malleableSigAdversary (r : R) (spend maxTopUp : U16) (nf : Nf) :
    Adversary (SK × VK) (I → VK) M R Nf (T × Bool) Unit := fun _ => do
  let c ← ProbOracleComp.query (spec := Spec (SK × VK) M R Nf (T × Bool))
    (.challenge r spend maxTopUp)
  let rt ← ProbOracleComp.query (spec := Spec (SK × VK) M R Nf (T × Bool))
    (.present r c.1 c.2 nf false)
  match rt with
  | none => pure ()
  | some rt => do
    let _ ← ProbOracleComp.query (spec := Spec (SK × VK) M R Nf (T × Bool))
      (.deliver r ⟨⟨c.1, c.2, nf⟩, (rt.1, !rt.2)⟩)
    pure ()

/-- The experiment of S7 against `malleableSigAdversary`, over a padded signature scheme
`sig.pad` and any encoding `enc`. -/
def malleable_sig_game (D : Deployment I M R) (sig : Deploy.Sig SK VK W T)
    (keyGen : ProbComp (I → SK × VK)) (enc : Msg M R Nf (T × Bool) → W) (r : R)
    (spend maxTopUp : U16) (nf : Nf) : Experiment :=
  S7_game D ((sig.pad.auth keyGen).comap enc) (malleableSigAdversary r spend maxTopUp nf)

/-- **Strong unforgeability is necessary for *tag-exact* S7 (`S7_game`).** For every complete
signature scheme `sig`, every encoding `enc` (even injective), and every deployment `D` (even
`Fixes.all` with per-Relying-Party keys), flipping the ignored bit of a receipt signature under
`sig.pad` causes `r` to accept a receipt tag the Moderator never issued, winning `S7_game` with
probability one.

Scope note: together with `Deploy.Sig.pad_eufAdv`, this shows *tag-exact* `S7_game_le`
(`pr.receipt = q.receipt`, relevant if a deployment deduplicates raw receipt bytes) cannot weaken
SUF-CMA to EUF-CMA. The accepted receipt carries the *same* `spent` payload as the genuine
presentation: EUF-CMA suffices for payload-level `S7_payload_game_le`
(`pr.receipt.spent = q.receipt.spent`), under `FIX_SPEND_NONCE` `S8_game_eq_zero` still prevents a
second session (deduplicating by nonce, not raw receipt bytes), and `finalize` rejects the mauled
receipt because `State.presentationOf` matches the exact receipt (only locking out the Client's own
refund). -/
theorem malleable_sig_game_eq_one {sig : Deploy.Sig SK VK W T}
    {keyGen : ProbComp (I → SK × VK)} (hsig : sig.Complete keyGen)
    (enc : Msg M R Nf (T × Bool) → W) (r : R) (spend maxTopUp : U16) (nf : Nf) :
    Pr[malleable_sig_game D sig keyGen enc r spend maxTopUp nf] = 1 := by
  have hauth : ((sig.pad.auth keyGen).comap enc).Complete := hsig.pad.auth.comap enc
  unfold malleable_sig_game S7_game
  refine pr_exp_eq_one fun z hz => ?_
  obtain ⟨pk, hpk, hrun⟩ := mem_support_law hz
  obtain ⟨keys, hkeys, rfl⟩ : ∃ keys ∈ (ProbComp.eval keyGen).support,
      ((fun i => (keys i).2, keys) : (I → VK) × (I → SK × VK)) = pk := by
    simpa [AuthScheme.comap, Deploy.Sig.auth] using hpk
  unfold malleableSigAdversary at hrun
  obtain ⟨c, s₁, a₁, h₁, hrun⟩ := mem_support_runWith_query_bind hrun
  obtain ⟨t, ht, rfl, rfl, rfl⟩ := step_challenge h₁
  obtain ⟨rt, s₂, a₂, h₂, hrun⟩ := mem_support_runWith_query_bind hrun
  obtain ⟨rt, hrt, rfl, rfl, rfl⟩ := step_present_of_accepts h₂
    ⟨rfl, fun ho => by simp [Deployment.nextParams, ho],
      by simp [State.Used, State.addChallenge, State.init]⟩
    (by simp) (fun _ => verdict_eq_true hauth hpk rfl ht (by simp) (by simp))
  dsimp only at hrun
  set p := D.nextParams (State.init : State M R Nf (T × Bool)) r spend maxTopUp
  obtain ⟨t₀, ht₀, rfl⟩ :
      ∃ t₀ ∈ (ProbComp.eval (sig.sign (keys (D.keyOf r)).1 (enc (.receipt ⟨p, t, nf⟩)))).support,
        (t₀, false) = rt := by
    simpa [Auth.Issues, AuthScheme.comap, Deploy.Sig.auth, Deploy.Sig.pad, p] using hrt
  obtain ⟨_, s₃, a₃, h₃, hrun⟩ := mem_support_runWith_query_bind hrun
  obtain ⟨-, rfl, rfl⟩ := step_deliver_of_verifies h₃
    ⟨fun ho => by simp [p, Deployment.nextParams, ho], fun _ =>
      ⟨by simp [State.Issued, Deployment.present, State.addChallenge, State.init, p],
       by simp [State.Answered, Deployment.present, State.addChallenge, State.init]⟩⟩
    (fun ok hok => by
      have hok : ok = sig.verify (keys (D.keyOf r)).2 (enc (.receipt ⟨p, t, nf⟩)) t₀ := by
        simpa [Auth.Verdict, AuthScheme.comap, Deploy.Sig.auth, Deploy.Sig.pad, p] using hok
      rw [hok]
      exact hsig keys hkeys (D.keyOf r) _ t₀ ht₀)
  obtain ⟨hzs, hza⟩ := eq_of_mem_support_runWith_pure hrun
  dsimp only at hzs hza ⊢
  rw [hzs, hza, decide_eq_true_eq]
  refine ⟨⟨r, ⟨⟨p, t, nf⟩, (t₀, true)⟩⟩,
    by simp [State.addSession, Deployment.present, State.addChallenge, State.init, p],
    by simp, ?_⟩
  simp [State.addSession, Deployment.present, State.addChallenge, State.init]

end MalleableSig

/-! ### Exact-origin cross-RP attack (no determinism or nonce collision needed) -/

/-- The 3-query adversary that requests a challenge from `r₂`, presents it to the Moderator as if
for `r₁` (which shares `r₂`'s key), and delivers the resulting receipt back to `r₂`. Unlike
`crossRPAdversary`, it never asks `r₁` for a challenge, so it needs neither
`AuthScheme.Deterministic` nor colliding nonces even when `FIX_SPEND_NONCE` is on. -/
def crossRPOriginAdversary (r₁ r₂ : R) (spend maxTopUp : U16) (nf : Nf) :
    Adversary K P M R Nf T Unit := fun _ => do
  let c ← ProbOracleComp.query (spec := Spec K M R Nf T) (.challenge r₂ spend maxTopUp)
  let rt ← ProbOracleComp.query (spec := Spec K M R Nf T) (.present r₁ c.1 c.2 nf false)
  match rt with
  | none => pure ()
  | some rt => do
    let _ ← ProbOracleComp.query (spec := Spec K M R Nf T) (.deliver r₂ ⟨⟨c.1, c.2, nf⟩, rt⟩)
    pure ()

omit [DecidableEq M] [DecidableEq R] [DecidableEq Nf] [DecidableEq T] in
/-- `crossRPOriginAdversary` makes at most 3 protocol requests. -/
theorem isQueryBounded_crossRPOriginAdversary (r₁ r₂ : R) (spend maxTopUp : U16) (nf : Nf)
    (pub : P) :
    (crossRPOriginAdversary (K := K) (P := P) (M := M) (T := T)
      r₁ r₂ spend maxTopUp nf pub).IsQueryBounded 3 := by
  refine (ProbOracleComp.IsQueryBounded.query _).bind (m := 2) fun _ =>
    (ProbOracleComp.IsQueryBounded.query _).bind (m := 1) fun rt => ?_
  cases rt with
  | none => exact .pure () 1
  | some _ => exact (ProbOracleComp.IsQueryBounded.query _).bind (m := 0) fun _ => .pure () 0

private theorem crossRPOrigin_support (hauth : auth.Complete) (ho : D.fixes.origin = false)
    {r₁ r₂ : R} (hkey : D.keyOf r₁ = D.keyOf r₂) (spend maxTopUp : U16) (nf : Nf)
    {z : (Unit × State M R Nf T) × AState I K M R Nf T}
    (hz : z ∈ (Auth.law auth
      (D.reduction (crossRPOriginAdversary r₁ r₂ spend maxTopUp nf))).support) :
    ∃ t rt : T,
      let p := D.nextParams (State.init : State M R Nf T) r₂ spend maxTopUp
      let x : Receipt M R Nf T := ⟨⟨p, t, nf⟩, rt⟩
      z.1.2.challenges = [⟨r₂, p, t⟩] ∧
      z.1.2.presented = [⟨r₁, x⟩] ∧
      z.1.2.sessions = [⟨r₂, x⟩] ∧
      z.2.corrupted = [] := by
  obtain ⟨pk, hpk, hrun⟩ := mem_support_law hz
  unfold crossRPOriginAdversary at hrun
  obtain ⟨c, s₁, a₁, h₁, hrun⟩ := mem_support_runWith_query_bind hrun
  obtain ⟨t, ht, rfl, rfl, rfl⟩ := step_challenge h₁
  set p := D.nextParams (State.init : State M R Nf T) r₂ spend maxTopUp
  obtain ⟨rt, s₂, a₂, h₂, hrun⟩ := mem_support_runWith_query_bind hrun
  obtain ⟨rt, hrt, rfl, rfl, rfl⟩ := step_present_of_accepts h₂
    ⟨by simp [p, Deployment.nextParams, hkey], fun h => by simp [ho] at h,
      by simp [State.Used, State.addChallenge, State.init]⟩
    (by simp [hkey, p])
    (fun _ hok => by
      rw [hkey] at hok
      exact verdict_eq_true hauth hpk rfl ht (by simp) (by simp [p]) hok)
  dsimp only at hrun
  set x : Receipt M R Nf T := ⟨⟨p, t, nf⟩, rt⟩
  obtain ⟨_, s₃, a₃, h₃, hrun⟩ := mem_support_runWith_query_bind hrun
  obtain ⟨-, rfl, rfl⟩ := step_deliver_of_accepts h₃
    ⟨fun h => by simp [ho] at h, fun _ =>
      ⟨by simp [State.Issued, Deployment.present, State.addChallenge, State.init, x, p],
       by simp [State.Answered, Deployment.present, State.addChallenge, State.init]⟩⟩
    (by simp [← hkey, x, p])
    (fun _ hok => by
      dsimp only [x] at hok
      rw [← hkey] at hok
      exact verdict_eq_true hauth hpk (by simp) hrt (by simp) (by simp [p]) hok)
  obtain ⟨hzs, hza⟩ := eq_of_mem_support_runWith_pure hrun
  dsimp only at hzs hza
  refine ⟨t, rt, ?_, ?_, ?_, ?_⟩ <;>
    simp [hzs, hza, State.addSession, Deployment.present, State.addChallenge, State.init, x, p]

/-- **Origin binding is necessary for exact-origin S7, without determinism or nonce collision.**
Whenever `FIX_ORIGIN` is off and two distinct Relying Parties share a key, `crossRPOriginAdversary`
causes `r₂` to accept a receipt issued for a presentation claiming origin `r₁` with probability
one, for every complete authenticator (including randomized or counter-based ones such as
`Deploy.lookup`) and any setting of `spendNonce`, `zeroDefault`, and `oneUpdate`. -/
theorem crossRP_exact_game_eq_one (hauth : auth.Complete) (ho : D.fixes.origin = false)
    {r₁ r₂ : R} (hne : r₁ ≠ r₂) (hkey : D.keyOf r₁ = D.keyOf r₂)
    (spend maxTopUp : U16) (nf : Nf) :
    Pr[S7_exact_game D auth (crossRPOriginAdversary r₁ r₂ spend maxTopUp nf)] = 1 := by
  unfold S7_exact_game
  refine pr_exp_eq_one fun z hz => ?_
  obtain ⟨t, rt, -, hpr, hsess, hcor⟩ :=
    crossRPOrigin_support hauth ho hkey spend maxTopUp nf hz
  rw [decide_eq_true_eq]
  refine ⟨⟨r₂, ⟨⟨D.nextParams (State.init : State M R Nf T) r₂ spend maxTopUp, t, nf⟩, rt⟩⟩,
    by simp [hsess], by simp [hcor], ?_⟩
  simp [hpr, hne]

/-- **Origin binding is necessary for exact-origin spend-context authenticity, without determinism
or nonce collision.** The same 3-query `crossRPOriginAdversary` causes the Moderator to accept a
presentation for `r₁` backed only by a challenge from `r₂` with probability one, for every complete
authenticator and any setting of `spendNonce`, `zeroDefault`, and `oneUpdate`. -/
theorem crossRP_spend_context_exact_game_eq_one (hauth : auth.Complete)
    (ho : D.fixes.origin = false) {r₁ r₂ : R} (hne : r₁ ≠ r₂) (hkey : D.keyOf r₁ = D.keyOf r₂)
    (spend maxTopUp : U16) (nf : Nf) :
    Pr[spend_context_exact_game D auth (crossRPOriginAdversary r₁ r₂ spend maxTopUp nf)] = 1 := by
  unfold spend_context_exact_game
  refine pr_exp_eq_one fun z hz => ?_
  obtain ⟨t, rt, hch, hpr, -, hcor⟩ :=
    crossRPOrigin_support hauth ho hkey spend maxTopUp nf hz
  rw [decide_eq_true_eq]
  refine ⟨⟨r₁, ⟨⟨D.nextParams (State.init : State M R Nf T) r₂ spend maxTopUp, t, nf⟩, rt⟩⟩,
    by simp [hpr], by simp [hcor], ?_⟩
  simp [hch, hne.symm]

/-! ### Without `FIX_ZERO_DEFAULT`: bypassing an explicit zero-refund revocation -/

/-- The 5-query adversary that completes an honest challenge, presentation, and delivery at `r`,
has `r` explicitly revoke the receipt (`authorize r x 0`), and then ignores the zero-refund context
and calls Client-initiated `finalize x none` to collect the default refund `spend`. -/
def finalizeAfterRevokeAdversary (r : R) (spend maxTopUp : U16) (nf : Nf) :
    Adversary K P M R Nf T Unit := fun _ => do
  let c ← ProbOracleComp.query (spec := Spec K M R Nf T) (.challenge r spend maxTopUp)
  let rt ← ProbOracleComp.query (spec := Spec K M R Nf T) (.present r c.1 c.2 nf false)
  match rt with
  | none => pure ()
  | some rt => do
    let x : Receipt M R Nf T := ⟨⟨c.1, c.2, nf⟩, rt⟩
    let _ ← ProbOracleComp.query (spec := Spec K M R Nf T) (.deliver r x)
    let _ ← ProbOracleComp.query (spec := Spec K M R Nf T) (.authorize r x 0)
    let _ ← ProbOracleComp.query (spec := Spec K M R Nf T) (.finalize x none)
    pure ()

omit [DecidableEq M] [DecidableEq R] [DecidableEq Nf] [DecidableEq T] in
/-- `finalizeAfterRevokeAdversary` makes at most 5 protocol requests. -/
theorem isQueryBounded_finalizeAfterRevokeAdversary (r : R) (spend maxTopUp : U16) (nf : Nf)
    (pub : P) :
    (finalizeAfterRevokeAdversary (K := K) (P := P) (M := M) (T := T)
      r spend maxTopUp nf pub).IsQueryBounded 5 := by
  refine (ProbOracleComp.IsQueryBounded.query _).bind (m := 4) fun _ =>
    (ProbOracleComp.IsQueryBounded.query _).bind (m := 3) fun rt => ?_
  cases rt with
  | none => exact .pure () 3
  | some _ =>
    exact (ProbOracleComp.IsQueryBounded.query _).bind (m := 2) fun _ =>
      (ProbOracleComp.IsQueryBounded.query _).bind (m := 1) fun _ =>
        (ProbOracleComp.IsQueryBounded.query _).bind (m := 0) fun _ => .pure () 0

private theorem finalizeAfterRevoke_support (hauth : auth.Complete)
    (hz : D.fixes.zeroDefault = false) (r : R) (spend maxTopUp : U16) (nf : Nf)
    {z : (Unit × State M R Nf T) × AState I K M R Nf T}
    (hmem : z ∈ (Auth.law auth
      (D.reduction (finalizeAfterRevokeAdversary r spend maxTopUp nf))).support) :
    ∃ t rt gt : T,
      let p := D.nextParams (State.init : State M R Nf T) r spend maxTopUp
      let x : Receipt M R Nf T := ⟨⟨p, t, nf⟩, rt⟩
      let pr : Presentation M R Nf T := ⟨r, x⟩
      z.1.2.presented = [pr] ∧
      z.1.2.grants = [⟨r, x, 0, gt⟩] ∧
      z.1.2.updates = [⟨pr, spend, false⟩] ∧
      z.2.corrupted = [] := by
  obtain ⟨pk, hpk, hrun⟩ := mem_support_law hmem
  unfold finalizeAfterRevokeAdversary at hrun
  obtain ⟨c, s₁, a₁, h₁, hrun⟩ := mem_support_runWith_query_bind hrun
  obtain ⟨t, ht, rfl, rfl, rfl⟩ := step_challenge h₁
  set p := D.nextParams (State.init : State M R Nf T) r spend maxTopUp
  obtain ⟨rt, s₂, a₂, h₂, hrun⟩ := mem_support_runWith_query_bind hrun
  obtain ⟨rt, hrt, rfl, rfl, rfl⟩ := step_present_of_accepts h₂
    ⟨rfl, fun ho => by simp [p, Deployment.nextParams, ho],
      by simp [State.Used, State.addChallenge, State.init]⟩
    (by simp [p]) (fun _ => verdict_eq_true hauth hpk rfl ht (by simp) (by simp [p]))
  dsimp only at hrun
  set x : Receipt M R Nf T := ⟨⟨p, t, nf⟩, rt⟩
  set pr : Presentation M R Nf T := ⟨r, x⟩
  obtain ⟨_, s₃, a₃, h₃, hrun⟩ := mem_support_runWith_query_bind hrun
  obtain ⟨-, rfl, rfl⟩ := step_deliver_of_accepts h₃
    ⟨fun ho => by simp [x, p, Deployment.nextParams, ho], fun _ =>
      ⟨by simp [State.Issued, Deployment.present, State.addChallenge, State.init, x, p],
       by simp [State.Answered, Deployment.present, State.addChallenge, State.init]⟩⟩
    (by simp [x, p]) (fun _ => verdict_eq_true hauth hpk (by simp) hrt (by simp) (by simp [p]))
  obtain ⟨_, s₄, a₄, h₄, hrun⟩ := mem_support_runWith_query_bind hrun
  obtain ⟨gt, -, -, rfl, rfl⟩ := step_authorize_of_ok h₄
    (by simp [State.AuthorizeOk, State.grantCount, State.sessionCount, State.addSession,
      Deployment.present, State.addChallenge, State.init, x, p])
  obtain ⟨_, s₅, a₅, h₅, hrun⟩ := mem_support_runWith_query_bind hrun
  obtain ⟨hupd, rfl⟩ := step_finalize_client (pr := pr) h₅
    (by simp [State.presentationOf, State.addGrant, State.addSession, Deployment.present,
      State.addChallenge, State.init, pr, x, p])
  have hs₅ : s₅ = _ := congrArg Prod.snd hupd
  obtain ⟨hzs, hza⟩ := eq_of_mem_support_runWith_pure hrun
  dsimp only at hzs hza
  refine ⟨t, rt, gt, ?_, ?_, ?_, ?_⟩ <;>
    simp [hzs, hs₅, hza, Deployment.applyUpdate, State.addUpdate, State.addGrant, State.addSession,
      Deployment.present, State.addChallenge, State.init, Deployment.defaultRefund, hz,
      Deployment.nextParams, pr, x, p]

/-- **Bypassing an explicit revocation (additive `State.credited`).** Without `FIX_ZERO_DEFAULT`,
even after `r` opens a session and issues a `0` revocation grant, and even when `spendNonce`,
`origin`, and `oneUpdate` are all on, `finalizeAfterRevokeAdversary` wins `strict_revocation_game`
with probability one for any `spend > 0` and every complete authenticator. -/
theorem finalize_after_revoke_strict_eq_one (hauth : auth.Complete)
    (hz : D.fixes.zeroDefault = false) (r : R) {spend maxTopUp : U16} (hs : 0 < spend.val)
    (nf : Nf) :
    Pr[strict_revocation_game D auth (finalizeAfterRevokeAdversary r spend maxTopUp nf)] = 1 := by
  unfold strict_revocation_game
  refine pr_exp_eq_one fun z hmem => ?_
  obtain ⟨t, rt, gt, hpr, hgr, hupd, hcor⟩ :=
    finalizeAfterRevoke_support hauth hz r spend maxTopUp nf hmem
  rw [decide_eq_true_eq]
  set x : Receipt M R Nf T :=
    ⟨⟨D.nextParams (State.init : State M R Nf T) r spend maxTopUp, t, nf⟩, rt⟩
  exact ⟨⟨r, x⟩, by simp [hpr, x], by simp [hcor], ⟨r, x, 0, gt⟩, by simp [hgr, x], rfl, rfl,
    by simp [State.credited, hupd, x, hs]⟩

/-- **Bypassing an explicit revocation (single-nullifier `State.maxCredited`).** Without
`FIX_ZERO_DEFAULT`, `finalizeAfterRevokeAdversary` also wins `max_revocation_game` with probability
one, even under `spendNonce`, `origin`, and `oneUpdate`. -/
theorem finalize_after_revoke_max_eq_one (hauth : auth.Complete)
    (hz : D.fixes.zeroDefault = false) (r : R) {spend maxTopUp : U16} (hs : 0 < spend.val)
    (nf : Nf) :
    Pr[max_revocation_game D auth (finalizeAfterRevokeAdversary r spend maxTopUp nf)] = 1 := by
  unfold max_revocation_game
  refine pr_exp_eq_one fun z hmem => ?_
  obtain ⟨t, rt, gt, hpr, hgr, hupd, hcor⟩ :=
    finalizeAfterRevoke_support hauth hz r spend maxTopUp nf hmem
  rw [decide_eq_true_eq]
  set x : Receipt M R Nf T :=
    ⟨⟨D.nextParams (State.init : State M R Nf T) r spend maxTopUp, t, nf⟩, rt⟩
  exact ⟨⟨r, x⟩, by simp [hpr, x], by simp [hcor], ⟨r, x, 0, gt⟩, by simp [hgr, x], rfl, rfl,
    by simp [State.maxCredited, hupd, x, hs]⟩

/-- **Bypassing an explicit revocation (`S10_game`).** Without `FIX_ZERO_DEFAULT`,
`finalizeAfterRevokeAdversary` wins `S10_game` with probability one despite `r`'s explicit `0`
grant. -/
theorem finalize_after_revoke_S10_eq_one (hauth : auth.Complete)
    (hz : D.fixes.zeroDefault = false) (r : R) {spend maxTopUp : U16} (hs : 0 < spend.val)
    (nf : Nf) :
    Pr[S10_game D auth (finalizeAfterRevokeAdversary r spend maxTopUp nf)] = 1 := by
  unfold S10_game
  refine pr_exp_eq_one fun z hmem => ?_
  obtain ⟨t, rt, gt, hpr, hgr, hupd, hcor⟩ :=
    finalizeAfterRevoke_support hauth hz r spend maxTopUp nf hmem
  rw [decide_eq_true_eq]
  set x : Receipt M R Nf T :=
    ⟨⟨D.nextParams (State.init : State M R Nf T) r spend maxTopUp, t, nf⟩, rt⟩
  refine ⟨⟨r, x⟩, by simp [hpr, x], by simp [hcor], by simp [State.credited, hupd, x, hs], ?_⟩
  have hs' : (0 : U16) < spend := hs
  simp [State.credited, hgr, hupd, x, hs']

/-- **The current-draft baseline (`Fixes.draft`) still permits revocation bypass** when a Moderator
uses a positive default refund (`spend > 0`) on Client-initiated finalization. -/
theorem finalize_after_revoke_draft_eq_one (hauth : auth.Complete) (hd : D.fixes = Fixes.draft)
    (r : R) {spend maxTopUp : U16} (hs : 0 < spend.val) (nf : Nf) :
    Pr[strict_revocation_game D auth (finalizeAfterRevokeAdversary r spend maxTopUp nf)] = 1 :=
  finalize_after_revoke_strict_eq_one hauth (by simp [hd, Fixes.draft]) r hs nf

/-! ### Executability: an honest receipt is accepted under every `Fixes` -/

/-- The 3-query honest-execution driver: request a challenge from `r`, present it for `r` (without
an immediate update), and deliver the receipt to `r`. -/
def honestAcceptAdversary (r : R) (spend maxTopUp : U16) (nf : Nf) :
    Adversary K P M R Nf T Unit := fun _ => do
  let c ← ProbOracleComp.query (spec := Spec K M R Nf T) (.challenge r spend maxTopUp)
  let rt ← ProbOracleComp.query (spec := Spec K M R Nf T) (.present r c.1 c.2 nf false)
  match rt with
  | none => pure ()
  | some rt => do
    let _ ← ProbOracleComp.query (spec := Spec K M R Nf T) (.deliver r ⟨⟨c.1, c.2, nf⟩, rt⟩)
    pure ()

omit [DecidableEq M] [DecidableEq R] [DecidableEq Nf] [DecidableEq T] in
/-- `honestAcceptAdversary` makes at most 3 protocol requests. -/
theorem isQueryBounded_honestAcceptAdversary (r : R) (spend maxTopUp : U16) (nf : Nf) (pub : P) :
    (honestAcceptAdversary (K := K) (P := P) (M := M) (T := T)
      r spend maxTopUp nf pub).IsQueryBounded 3 := by
  refine (ProbOracleComp.IsQueryBounded.query _).bind (m := 2) fun _ =>
    (ProbOracleComp.IsQueryBounded.query _).bind (m := 1) fun rt => ?_
  cases rt with
  | none => exact .pure () 1
  | some _ => exact (ProbOracleComp.IsQueryBounded.query _).bind (m := 0) fun _ => .pure () 0

/-- Executability experiment: succeeds when `r` opens a session on a receipt carrying `nf` backed
by a presentation for `r`, with no corrupted keys and no accepted forgery. -/
def exec_receipt_accepted_game (D : Deployment I M R) (auth : AuthScheme I K P (Msg M R Nf T) T)
    (r : R) (spend maxTopUp : U16) (nf : Nf) : Experiment :=
  exp D auth (fun s a => decide (a.corrupted = [] ∧ a.forged = false ∧
    ∃ q ∈ s.sessions, q.rp = r ∧ q.receipt.spent.nf = nf ∧
      ∃ pr ∈ s.presented, pr.origin = r ∧ pr.receipt = q.receipt))
    (honestAcceptAdversary r spend maxTopUp nf)

/-- **Executability (non-vacuity) of receipt acceptance.** Under *every* choice of `Fixes`
(including `Fixes.all`, `Fixes.draft`, and `Fixes.none`) and every complete authenticator, an
honest challenge, presentation, and delivery opens a session with probability one, without
corrupting any key or triggering any forgery. -/
theorem exec_receipt_accepted_eq_one (hauth : auth.Complete) (r : R) (spend maxTopUp : U16)
    (nf : Nf) :
    Pr[exec_receipt_accepted_game D auth r spend maxTopUp nf] = 1 := by
  unfold exec_receipt_accepted_game
  refine pr_exp_eq_one fun z hmem => ?_
  obtain ⟨pk, hpk, hrun⟩ := mem_support_law hmem
  unfold honestAcceptAdversary at hrun
  obtain ⟨c, s₁, a₁, h₁, hrun⟩ := mem_support_runWith_query_bind hrun
  obtain ⟨t, ht, rfl, rfl, rfl⟩ := step_challenge h₁
  set p := D.nextParams (State.init : State M R Nf T) r spend maxTopUp
  obtain ⟨rt, s₂, a₂, h₂, hrun⟩ := mem_support_runWith_query_bind hrun
  obtain ⟨rt, hrt, rfl, rfl, rfl⟩ := step_present_of_accepts h₂
    ⟨rfl, fun ho => by simp [p, Deployment.nextParams, ho],
      by simp [State.Used, State.addChallenge, State.init]⟩
    (by simp [p]) (fun _ => verdict_eq_true hauth hpk rfl ht (by simp) (by simp [p]))
  dsimp only at hrun
  set x : Receipt M R Nf T := ⟨⟨p, t, nf⟩, rt⟩
  obtain ⟨_, s₃, a₃, h₃, hrun⟩ := mem_support_runWith_query_bind hrun
  obtain ⟨-, rfl, rfl⟩ := step_deliver_of_accepts h₃
    ⟨fun ho => by simp [x, p, Deployment.nextParams, ho], fun _ =>
      ⟨by simp [State.Issued, Deployment.present, State.addChallenge, State.init, x, p],
       by simp [State.Answered, Deployment.present, State.addChallenge, State.init]⟩⟩
    (by simp [x, p]) (fun _ => verdict_eq_true hauth hpk (by simp) hrt (by simp) (by simp [p]))
  obtain ⟨hzs, hza⟩ := eq_of_mem_support_runWith_pure hrun
  dsimp only at hzs hza ⊢
  rw [hzs, hza, decide_eq_true_eq]
  refine ⟨by simp, by simp, ⟨r, x⟩,
    by simp [State.addSession, Deployment.present, State.addChallenge, State.init, x, p],
    rfl, rfl, ⟨r, x⟩,
    by simp [State.addSession, Deployment.present, State.addChallenge, State.init, x, p],
    rfl, rfl⟩

/-! ### Concrete consistency witnesses -/

namespace Witness

/-- One Moderator, one Relying Party, one key, with the chosen rules. -/
def single (fixes : Fixes) : Deployment Unit Unit Unit := ⟨fun _ => (), fun _ => (), fixes⟩

/-- One Moderator and two Relying Parties (`Bool`) sharing one key, with the chosen rules. -/
def shared (fixes : Fixes) : Deployment Unit Unit Bool := ⟨fun _ => (), fun _ => (), fixes⟩

/-- The perfectly unforgeable lookup authenticator for the single-Relying-Party deployment. -/
def singleLookup : AuthScheme Unit Unit Unit (Msg Unit Unit Unit ℕ) ℕ :=
  Deploy.lookup Unit (Msg Unit Unit Unit ℕ)

/-- The perfectly unforgeable lookup authenticator for the shared-key deployment. -/
def sharedLookup : AuthScheme Unit Unit Unit (Msg Unit Bool Unit ℕ) ℕ :=
  Deploy.lookup Unit (Msg Unit Bool Unit ℕ)

/-- A deterministic-tag idealized set-lookup authenticator for the shared-key deployment: issuing
always returns `()` and verifying checks whether `⟨i, v, t⟩` is in the issuance log. It is
complete, deterministic, and has `ufAdv = 0`. (This is an idealized stateful set-lookup, *not* a
stateless MAC; for a stateless deterministic MAC `Deploy.Mac.ofDet tag` such as HMAC, see
`MoleSpec.Moderation.WireCodec.crossRP_macTagged_eq_one`.) -/
def sharedDetLookup : AuthScheme Unit Unit Unit (Msg Unit Bool Unit Unit) Unit where
  keyGen := pure ((), fun _ => ())
  issue _ _ _ _ := pure ()
  verify _ log i v t := pure (decide (⟨i, v, t⟩ ∈ log))

/-- `sharedDetLookup` is complete. -/
theorem sharedDetLookup_complete : sharedDetLookup.Complete where
  verify_of_issue _ _ _ i v t _ log' hlog' ok hok := by
    have hok : ok = decide ((⟨i, v, t⟩ : Issued Unit (Msg Unit Bool Unit Unit) Unit) ∈ log') := by
      simpa [sharedDetLookup] using hok
    rw [hok]
    simpa using hlog'

/-- `sharedDetLookup` issues deterministically (its only tag is `()`). -/
theorem sharedDetLookup_deterministic : sharedDetLookup.Deterministic :=
  fun _ _ _ _ _ _ _ _ _ _ => rfl

/-- `sharedDetLookup` has zero strong unforgeability advantage against every adversary. -/
theorem sharedDetLookup_ufAdv {β : Type}
    (A : Auth.Adversary Unit Unit Unit (Msg Unit Bool Unit Unit) Unit β) :
    sharedDetLookup.ufAdv A = 0 := by
  refine Auth.pr_exp_eq_zero fun z hz => ?_
  refine Auth.State.forged_eq_false_iff.mpr
    (Auth.law_invariant (fun a => a.forgeries = []) (fun _ => rfl) (fun q a ha z hz => ?_) A z hz)
  cases q with
  | issue _ _ => rw [(Auth.mem_support_step_issue.mp hz).2]; exact ha
  | verify i v t =>
    obtain ⟨hok, hz⟩ := Auth.mem_support_step_verify.mp hz
    have hok : z.1 = decide ((⟨i, v, t⟩ : Issued Unit (Msg Unit Bool Unit Unit) Unit) ∈ a.log) :=
      by simpa [sharedDetLookup, Auth.Verdict] using hok
    rw [hz]
    by_cases hmem : (⟨i, v, t⟩ : Issued Unit (Msg Unit Bool Unit Unit) Unit) ∈ a.log
    · rw [Auth.State.verified_of_not_fresh fun h => h.2 hmem]; exact ha
    · rw [hok, decide_eq_false hmem, Auth.State.verified_false]; exact ha
  | corrupt _ => rw [Auth.mem_support_step_corrupt.mp hz]; exact ha

/-- With all four rules on and `singleLookup`, the adversary wins `S7_game` with probability zero
(that is, S7 is never violated). -/
theorem all_fixes_S7_eq_zero {β : Type}
    (A : Adversary Unit Unit Unit Unit Unit ℕ β) :
    Pr[S7_game (single Fixes.all) singleLookup A] = 0 :=
  le_antisymm
    ((S7_game_le (single Fixes.all) singleLookup A).trans_eq (Deploy.lookup_ufAdv _))
    ENNReal.toReal_nonneg

/-- With all four rules on and `singleLookup`, the adversary wins `S10_game` with probability zero
(that is, S10 is never violated). -/
theorem all_fixes_S10_eq_zero {β : Type}
    (A : Adversary Unit Unit Unit Unit Unit ℕ β) :
    Pr[S10_game (single Fixes.all) singleLookup A] = 0 :=
  le_antisymm
    ((S10_game_le (single Fixes.all) singleLookup A rfl rfl).trans_eq (Deploy.lookup_ufAdv _))
    ENNReal.toReal_nonneg

/-- Concrete witness for `replay_game_eq_one` (only `spendNonce` off, `ufAdv = 0`). -/
theorem replay_eq_one :
    Pr[replay_game (single { Fixes.all with spendNonce := false }) singleLookup () 1 0 ()] = 1 :=
  replay_game_eq_one Deploy.lookup_complete rfl () 1 0 ()

/-- Concrete witness for `crossRP_game_eq_one` with `spendNonce = true` (only `origin` off, shared
key, deterministic idealized set-lookup `sharedDetLookup` with `ufAdv = 0`, using per-RP counter
nonces starting at `0`). -/
theorem crossRP_eq_one :
    Pr[crossRP_game (shared { Fixes.all with origin := false }) sharedDetLookup
      false true 1 0 ()] = 1 :=
  crossRP_game_eq_one sharedDetLookup_complete rfl (fun _ => sharedDetLookup_deterministic)
    Bool.false_ne_true rfl 1 0 ()

/-- Concrete witness for `crossRP_game_eq_one` over counter-based `sharedLookup` (`ufAdv = 0`, no
determinism needed) when both `origin` and `spendNonce` are off. -/
theorem crossRP_no_nonce_eq_one :
    Pr[crossRP_game (shared { Fixes.all with spendNonce := false, origin := false }) sharedLookup
      false true 1 0 ()] = 1 :=
  crossRP_game_eq_one Deploy.lookup_complete rfl (fun h => absurd h (by decide))
    Bool.false_ne_true rfl 1 0 ()

/-- Concrete witness for `finalize_game_eq_one` (only `zeroDefault` off, `spend = 1`,
`maxTopUp = 0`, `ufAdv = 0`). -/
theorem finalize_eq_one :
    Pr[finalize_game (single { Fixes.all with zeroDefault := false }) singleLookup () 1 0 ()] = 1 :=
  finalize_game_eq_one Deploy.lookup_complete rfl () (by decide) ()

/-- Concrete witness for `double_refund_game_eq_one` (`spend = 2`, `maxTopUp = 0`, refunds `1` and
`2`, `zeroDefault` and `origin` on, `ufAdv = 0`; additive `State.credited`). -/
theorem double_refund_eq_one :
    Pr[double_refund_game (single { Fixes.all with spendNonce := false, oneUpdate := false })
      singleLookup () 2 0 1 2 ()] = 1 :=
  double_refund_game_eq_one Deploy.lookup_complete rfl rfl ()
    (by decide) (by decide) (by decide) (by decide) (by decide) ()

/-- Concrete witness for `double_refund_credited_cap_eq_one`: `1 + 2 = 3 > 2 + 0` (additive
`State.credited`). -/
theorem double_refund_credited_cap_eq_one :
    Pr[credited_cap_game (single { Fixes.all with spendNonce := false, oneUpdate := false })
      singleLookup (doubleRefundAdversary () 2 0 1 2 ())] = 1 :=
  Moderation.double_refund_credited_cap_eq_one Deploy.lookup_complete rfl rfl ()
    (by decide) (by decide) (by decide) (by decide) ()

/-- Concrete witness for `double_refund_conservation_eq_one`: `1 + 2 = 3 > 2 + 0` (additive
aggregate refund cap). -/
theorem double_refund_conservation_eq_one :
    Pr[refund_conservation_game
      (single { Fixes.all with spendNonce := false, oneUpdate := false })
      singleLookup (doubleRefundAdversary () 2 0 1 2 ())] = 1 :=
  Moderation.double_refund_conservation_eq_one Deploy.lookup_complete rfl rfl ()
    (by decide) (by decide) (by decide) (by decide) ()

/-- Concrete witness for `double_refund_multiple_updates_eq_one` (`spend = 2`, `maxTopUp = 0`,
refunds `1` and `2`, `ufAdv = 0`). -/
theorem double_refund_multiple_updates_eq_one :
    Pr[multiple_updates_game (single { Fixes.all with spendNonce := false, oneUpdate := false })
      singleLookup (doubleRefundAdversary () 2 0 1 2 ())] = 1 :=
  Moderation.double_refund_multiple_updates_eq_one Deploy.lookup_complete rfl rfl ()
    (by decide) (by decide) (by decide) ()

/-- Concrete witness for `upgrade_revocation_game_eq_one`: upgrading a `0` revocation grant to `2`
in `State.maxCredited` (`spend = 2`, `maxTopUp = 0`, `ufAdv = 0`). -/
theorem upgrade_revocation_eq_one :
    Pr[upgrade_revocation_game (single { Fixes.all with spendNonce := false, oneUpdate := false })
      singleLookup () 2 0 2 ()] = 1 :=
  upgrade_revocation_game_eq_one Deploy.lookup_complete rfl rfl () (by decide) (by decide) ()

/-- Concrete witness for `multiple_updates_necessity_game_eq_one` (only `oneUpdate` off, zero
corruption, `spend = 1`, `maxTopUp = 0`, `amt = 1`, `ufAdv = 0`). -/
theorem multiple_updates_eq_one :
    Pr[multiple_updates_necessity_game (single { Fixes.all with oneUpdate := false })
      singleLookup () 1 0 1 ()] = 1 :=
  multiple_updates_necessity_game_eq_one Deploy.lookup_complete rfl rfl ()
    (by decide) (by decide) ()

/-- Concrete witness for `corruptRP_double_refund_eq_one` (only `oneUpdate` off, `spend = 2`,
`maxTopUp = 0`, refunds `1` and `2`, `ufAdv = 0`; additive `State.credited`). -/
theorem corruptRP_double_refund_eq_one :
    Pr[credited_cap_game (single { Fixes.all with oneUpdate := false })
      singleLookup (corruptRPDoubleRefundAdversary () 2 0 1 2 ())] = 1 :=
  Moderation.corruptRP_double_refund_eq_one Deploy.lookup_complete rfl ()
    (by decide) (by decide) (by decide) (by decide) ()

/-- Concrete witness for `corruptRP_double_refund_conservation_eq_one` (only `oneUpdate` off,
`spend = 2`, `maxTopUp = 0`, refunds `1` and `2`, `ufAdv = 0`). -/
theorem corruptRP_double_refund_conservation_eq_one :
    Pr[refund_conservation_game (single { Fixes.all with oneUpdate := false })
      singleLookup (corruptRPDoubleRefundAdversary () 2 0 1 2 ())] = 1 :=
  Moderation.corruptRP_double_refund_conservation_eq_one Deploy.lookup_complete rfl ()
    (by decide) (by decide) (by decide) (by decide) ()

/-- Concrete witness for `corruptRP_double_refund_multiple_updates_eq_one` (only `oneUpdate` off,
`spend = 2`, `maxTopUp = 0`, refunds `1` and `2`, `ufAdv = 0`). -/
theorem corruptRP_double_refund_multiple_updates_eq_one :
    Pr[multiple_updates_game (single { Fixes.all with oneUpdate := false })
      singleLookup (corruptRPDoubleRefundAdversary () 2 0 1 2 ())] = 1 :=
  Moderation.corruptRP_double_refund_multiple_updates_eq_one Deploy.lookup_complete rfl ()
    (by decide) (by decide) (by decide) ()

/-- Concrete witness for `crossRP_double_refund_game_eq_one` (`zeroDefault` and `spendNonce` both
on, `origin` and `oneUpdate` off, shared key, `sharedDetLookup` with `ufAdv = 0`, `spend = 2`,
`maxTopUp = 0`, refunds `1` and `2`). -/
theorem crossRP_double_refund_eq_one :
    Pr[crossRP_double_refund_game
      (shared { Fixes.all with origin := false, oneUpdate := false })
      sharedDetLookup false true 2 0 1 2 ()] = 1 :=
  crossRP_double_refund_game_eq_one sharedDetLookup_complete rfl rfl
    (fun _ => sharedDetLookup_deterministic) Bool.false_ne_true rfl
    (by decide) (by decide) (by decide) (by decide) (by decide) ()

/-- The first challenge parameters of `single Fixes.all` for spend `1` and top-up `1`. -/
def firstParams : SpendParams Unit Unit :=
  (single Fixes.all).nextParams (State.init : State Unit Unit Unit ℕ) () 1 1

/-- The receipt `singleLookup` returns when `firstParams` is presented immediately (hardcoding
`singleLookup`'s deterministic counter tags `0` and `1`). -/
def firstReceipt : Receipt Unit Unit Unit ℕ := ⟨⟨firstParams, 0, ()⟩, 1⟩

/-- An abstract encoding that is injective on every role, yet sends `.spend firstParams` to
`.refund 1 firstReceipt` by hardcoding `singleLookup`'s deterministic counter tags `0` and `1`.
Used solely for the abstract `AuthScheme` separation showing `roleSepAdv` is needed beyond
`ufRoleAdv` and `bindAdv`; it does not represent `Deploy.draftEnc` over a key-dependent MAC. -/
def confusingEnc (v : Msg Unit Unit Unit ℕ) : Msg Unit Unit Unit ℕ :=
  if v = .spend firstParams then .refund 1 firstReceipt else v

/-- `confusingEnc` is injective within each role. -/
theorem confusingEnc_injective_of_role {u v : Msg Unit Unit Unit ℕ}
    (hrole : u.role = v.role) (h : confusingEnc u = confusingEnc v) : u = v := by
  unfold confusingEnc at h
  split_ifs at h with hu hv hv
  · exact hu.trans hv.symm
  · subst hu; subst h; cases hrole
  · subst hv; subst h; cases hrole
  · exact h

/-- Over `singleLookup`, `confusingEnc` has zero within-role forgery advantage and zero binding
advantage against every adversary. -/
theorem confusingLookup_ufRoleAdv_and_bindAdv {β : Type}
    (A : Auth.Adversary Unit Unit Unit (Msg Unit Unit Unit ℕ) ℕ β) :
    (singleLookup.comap confusingEnc).ufRoleAdv Msg.role A = 0 ∧
      (singleLookup.comap confusingEnc).bindAdv Msg.role A = 0 :=
  ⟨Deploy.lookup_comap_ufRoleAdv confusingEnc_injective_of_role A,
   Deploy.lookup_comap_bindAdv confusingEnc_injective_of_role A⟩

private theorem confusingEnc_collides :
    ConfusesSpendWithRefund (single Fixes.all) singleLookup confusingEnc () 1 1 () 1 := by
  intro pk _ ctx hctx rt hrt
  have hctx' : ctx = 0 := by simpa [singleLookup, Deploy.lookup] using hctx
  have hrt' : rt = 1 := by simpa [singleLookup, Deploy.lookup] using hrt
  rw [hctx', hrt']
  simp [confusingEnc, firstParams, firstReceipt]

/-- Concrete abstract-separation witness for `role_confusion_game_eq_one` under `Fixes.all`, with
`ufRoleAdv = 0` and `bindAdv = 0` (using `confusingEnc` over `singleLookup`, not `draftEnc` over a
key-dependent MAC). -/
theorem role_confusion_eq_one :
    Pr[role_confusion_game (single Fixes.all) singleLookup confusingEnc () 1 1 () 1] = 1 :=
  role_confusion_game_eq_one Deploy.lookup_complete () () (by decide) confusingEnc_collides

/-- Concrete abstract-separation witness for `role_confusion_S10_eq_one` under `Fixes.all`, with
`ufRoleAdv = 0` and `bindAdv = 0` (using `confusingEnc` over `singleLookup`, not `draftEnc` over a
key-dependent MAC). -/
theorem role_confusion_S10_eq_one :
    Pr[S10_game (single Fixes.all) (singleLookup.comap confusingEnc)
      (roleConfusionAdversary () 1 1 () 1)] = 1 :=
  Moderation.role_confusion_S10_eq_one Deploy.lookup_complete () () (by decide) (by decide)
    confusingEnc_collides

/-- A trivial always-accepting signature scheme, used only to witness that the completeness
hypothesis of `malleable_sig_game_eq_one` is inhabited. (It is not existentially unforgeable; the
separation from existential unforgeability is `Deploy.Sig.pad_eufAdv` together with
`malleable_sig_game_eq_one` for an arbitrary `sig`.) -/
def trivialSig (W : Type) : Deploy.Sig Unit Unit W Unit where
  sign _ _ := pure ()
  verify _ _ _ := true

/-- `trivialSig` is complete. -/
theorem trivialSig_complete (W : Type) :
    (trivialSig W).Complete (pure (fun _ : Unit => ((), ()))) :=
  fun _ _ _ _ _ _ => rfl

/-- **Inhabitation-only witness** for `malleable_sig_game_eq_one` under `Fixes.all` and the
identity encoding, instantiated on the always-accepting `trivialSig`. This does *not* by itself
exhibit an EUF-CMA-secure scheme (since `trivialSig` is not existentially unforgeable); it only
confirms the hypotheses of `malleable_sig_game_eq_one` are non-vacuous. The actual conditional
separation between EUF-CMA and tag-exact `S7_game` is `Deploy.Sig.pad_eufAdv` paired with
`malleable_sig_game_eq_one` for an arbitrary `sig`. -/
theorem malleable_sig_eq_one :
    Pr[malleable_sig_game (single Fixes.all) (trivialSig (Msg Unit Unit Unit (Unit × Bool)))
      (pure fun _ => ((), ())) id () 1 1 ()] = 1 :=
  malleable_sig_game_eq_one (trivialSig_complete _) id () 1 1 ()

/-- Concrete witness for `crossRP_exact_game_eq_one` over counter-based `sharedLookup`
(`ufAdv = 0`, non-deterministic across log lengths) with `spendNonce = true` and only `origin`
off. -/
theorem crossRP_exact_eq_one :
    Pr[S7_exact_game (shared { Fixes.all with origin := false }) sharedLookup
      (crossRPOriginAdversary false true 1 0 ())] = 1 :=
  crossRP_exact_game_eq_one Deploy.lookup_complete rfl Bool.false_ne_true rfl 1 0 ()

/-- Concrete witness for `crossRP_spend_context_exact_game_eq_one` over `sharedLookup` with
`spendNonce = true` and only `origin` off. -/
theorem crossRP_spend_context_exact_eq_one :
    Pr[spend_context_exact_game (shared { Fixes.all with origin := false }) sharedLookup
      (crossRPOriginAdversary false true 1 0 ())] = 1 :=
  crossRP_spend_context_exact_game_eq_one Deploy.lookup_complete rfl Bool.false_ne_true rfl 1 0 ()

/-- Concrete witness for `finalize_after_revoke_strict_eq_one` (only `zeroDefault` off, `spend = 1`,
`maxTopUp = 0`, `ufAdv = 0`). -/
theorem finalize_after_revoke_eq_one :
    Pr[strict_revocation_game (single { Fixes.all with zeroDefault := false }) singleLookup
      (finalizeAfterRevokeAdversary () 1 0 ())] = 1 :=
  finalize_after_revoke_strict_eq_one Deploy.lookup_complete rfl () (by decide) ()

/-- Concrete witness for `finalize_after_revoke_draft_eq_one` under `Fixes.draft` (`spend = 1`,
`maxTopUp = 0`, `ufAdv = 0`). -/
theorem finalize_after_revoke_draft_eq_one :
    Pr[strict_revocation_game (single Fixes.draft) singleLookup
      (finalizeAfterRevokeAdversary () 1 0 ())] = 1 :=
  Moderation.finalize_after_revoke_draft_eq_one Deploy.lookup_complete rfl () (by decide) ()

/-- Concrete executability witness under `Fixes.all` and `singleLookup`. -/
theorem exec_receipt_accepted_all_eq_one :
    Pr[exec_receipt_accepted_game (single Fixes.all) singleLookup () 1 0 ()] = 1 :=
  exec_receipt_accepted_eq_one Deploy.lookup_complete () 1 0 ()

/-- Concrete executability witness under `Fixes.draft` and `singleLookup`. -/
theorem exec_receipt_accepted_draft_eq_one :
    Pr[exec_receipt_accepted_game (single Fixes.draft) singleLookup () 1 0 ()] = 1 :=
  exec_receipt_accepted_eq_one Deploy.lookup_complete () 1 0 ()

/-- Concrete executability witness under `Fixes.none` and `singleLookup`. -/
theorem exec_receipt_accepted_none_eq_one :
    Pr[exec_receipt_accepted_game (single Fixes.none) singleLookup () 1 0 ()] = 1 :=
  exec_receipt_accepted_eq_one Deploy.lookup_complete () 1 0 ()

end Witness

end MoleSpec.Moderation
