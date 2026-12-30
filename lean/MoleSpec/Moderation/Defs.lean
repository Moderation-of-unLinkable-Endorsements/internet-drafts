module

public import MoleSpec.Auth.Adv

/-!
# The moderation protocol: parties, values and state

The Moderator Protocol runs between a Client, a Moderator and a Relying Party. The Relying Party
challenges the Client to spend credits; the Client presents its Credential to the Moderator and
gets a receipt; the Client hands the receipt to the Relying Party, which opens a session; later
the Relying Party decides a refund, and the Client turns the receipt into an updated Credential
at the Moderator. The Relying Party and the Moderator never talk to each other, so each of these
steps rests on a value that one of them authenticates for the other: the spend context, the
receipt, the refund context.

This module fixes the vocabulary of the model: which rules of the protocol are in force
(`Fixes`), who shares keys with whom (`Deployment`), the authenticated values (`Msg`), and what
the honest Relying Parties and Moderators remember (`State`). The Credential itself is not
modelled here: a presentation is its nullifier, and the Moderator's bookkeeping of nullifiers and
of the refunds it has granted is all that this layer sees of it.

## The model, and where it is stricter or looser than the draft

* **Many Moderators and Relying Parties, shared keys.** A Relying Party `r` uses the key index
  `keyOf r`, shared with the Moderator `moderatorOf (keyOf r)`. Injective `keyOf` means a key
  for each Relying Party; a `keyOf` that identifies two Relying Parties means they share a key
  with the Moderator, as Relying Parties hosted on one platform may. Each `r : R` maps to a
  single Moderator; a Relying Party accepting multiple Moderators is modeled by splitting it into
  distinct `R` values.
* **Amounts and `max_top_up` (`CapOk` draft gap).** Spend amounts, top-up bounds and refunds are
  16-bit (`U16`), whereas `{#moderator-configuration-format}` permits `balance_width` in `1..64`
  and `{#spend-context}` / `{#refund-context}` encode wire amounts in four octets (`U32`).
  Matching MOLE's net-increase semantics (`0 ≤ t ≤ s + a`, placing the updated balance in
  `[c - s, c + a]`), `maxTopUp` is the maximum net balance increase above `spend`, and
  `Deployment.CapOk` checks `amount.val ≤ p.spend.val + p.maxTopUp.val` (in `ℕ`, with
  `amount : U16` enforcing `amount.val < 2 ^ 16`). Note that the Moderator Protocol
  (`{#rp-initiated-update}`) does not yet explicitly mandate checking `CapOk` at `/finalize`;
  this model enforces it (a draft gap alongside `FIX_ZERO_DEFAULT` and `FIX_ONE_UPDATE`). When
  `maxTopUp > 0`, a corrupted Relying Party can authorize a net increase of up to `maxTopUp` per
  presentation unless the Moderator restricts `maxTopUp = 0`.
* **Fresh values (`Nonce`).** `Nonce` is `Fin (2 ^ 256)` (32 octets, matching the length of
  `nonce = random(32)` in `{#spend-context}` and permitting an injective `Msg → WireMsg` bridge
  in `MoleSpec.Moderation.Bridge`). Under `FIX_SPEND_NONCE`, `Deployment.nextParams` assigns a
  deterministic per-Relying-Party counter `s.issuedBy r mod 2 ^ 256`, starting at `0` (a
  worst-case reading of per-Relying-Party uniqueness, rather than globally random 32-octet
  nonces). After `2 ^ 256` challenges from one Relying Party the counter wraps; `DeliverOk`'s
  `¬Answered` check still prevents nonce reuse, so safety holds unconditionally and only liveness
  past `2 ^ 256` challenges would be affected. `State.Issued` checks both `c.params` and `c.ctx`.
* **What a receipt says.** `Msg.receipt` authenticates `(params, ctx, nf)` directly, whereas
  `Deploy.WireMsg.receipt` and `{#receipts}` authenticate only `(spend_context, nullifier)` with
  `spend_context = nonce || HMAC(k, input)` (the Relying Party recovers `params` from its stored
  challenge via `nonce`). `MoleSpec.Moderation.Bridge` reconciles this by packing serialized
  `params` together with `ctx` into `WireMsg.receipt.spendContext`. Also, `present` permits
  reusing one `spend_context` with two distinct nullifiers, which only costs the Client an extra
  spend. The proposed `presentation-binding` extension (adding an opaque 32-octet
  `presentation_binding` to presentations and receipts, with `Deploy.PresWireMsg` and
  `Deploy.receiptMacInput`) is modeled additively in `MoleSpec.Moderation.PresentationBinding`.
* **Updates and idempotency.** The Moderator finds the presentation a receipt belongs to in its
  own records (`State.presentationOf`). `Deployment.applyUpdate` unconditionally deduplicates
  repeated requests for the same `(presentation, amount)` even when `FIX_ONE_UPDATE` is off
  (so a later `byRP = true` request for an already-recorded `(pr, 0)` with `byRP = false` returns
  `(some 0, s)` without updating `byRP`). `MoleSpec.Moderation.Security` exposes both
  `State.credited` (sum of updates, which over-approximates single-nullifier VOLE-ACT/EC-ACT
  updates and ignores duplication of the change balance `c - s` in additive schemes) and
  `State.maxCredited` (maximum update, matching single-nullifier ACT where the Client can spend
  at most one replacement credential per presentation), alongside `MultipleUpdates`.
* **Corruption.** All Moderators are honest in this layer (there is no `CorruptModerator` query).
  Corrupting a Relying Party reveals its key index and enables `Query.forge` on *any* `Msg`,
  including `.receipt` (exact for a shared-key MAC; conservative — stronger for the adversary —
  for asymmetric signatures or per-issuer lookup).

## Main definitions

* `MoleSpec.Moderation.Fixes`: the four rules whose necessity this specification examines.
* `MoleSpec.Moderation.Deployment`: the assignment of keys, and the rules in force.
* `MoleSpec.Moderation.SpendParams`, `MoleSpec.Moderation.Spent`, `MoleSpec.Moderation.Receipt`,
  `MoleSpec.Moderation.Msg`: spend parameters, what a receipt states, a receipt, and the values
  that are authenticated.
* `MoleSpec.Moderation.State`: the memory of the honest parties.
* `MoleSpec.Moderation.Deployment.PresentOk`, `MoleSpec.Moderation.Deployment.DeliverOk`,
  `MoleSpec.Moderation.State.AuthorizeOk`, `MoleSpec.Moderation.Deployment.applyUpdate`: the
  checks and the bookkeeping of the honest parties.
-/

@[expose] public section

namespace MoleSpec.Moderation

/-! ### Rules and keys -/

/-- Four rules of the protocol. Each can be switched off, to examine what it is needed for. The
first two are in the Moderator Protocol (`{#spend-context}`, "Presentation"); the last two are
what its update flow ("Update") needs and does not yet say. -/
structure Fixes where
  /-- `FIX_SPEND_NONCE`: a spend context carries a fresh value, and a Relying Party accepts a
  receipt only for a challenge it issued and has not yet seen answered. -/
  spendNonce : Bool
  /-- `FIX_ORIGIN`: a spend context names the Relying Party that issued it; the Moderator
  refuses a presentation for another origin, and a Relying Party refuses a receipt for another
  origin. -/
  origin : Bool
  /-- `FIX_ZERO_DEFAULT`: an update that no Relying Party asked for refunds nothing. -/
  zeroDefault : Bool
  /-- `FIX_ONE_UPDATE`: the Moderator makes at most one update for a presentation. -/
  oneUpdate : Bool
  deriving DecidableEq, Repr

/-- Every rule in force. -/
def Fixes.all : Fixes := ⟨true, true, true, true⟩

/-- The rules currently mandated by the Moderator Protocol (`{#spend-context}`, "Presentation",
"Client Initiated"): `FIX_SPEND_NONCE` and `FIX_ORIGIN` are on, while `FIX_ZERO_DEFAULT` and
`FIX_ONE_UPDATE` are not yet mandated. -/
def Fixes.draft : Fixes := ⟨true, true, false, false⟩

/-- No rule in force (the baseline prior to binding `spend_context` to a fresh nonce and Relying
Party origin). -/
def Fixes.none : Fixes := ⟨false, false, false, false⟩

/-- Who shares keys with whom, and which rules are in force. `I` is the type of key indices, `M`
of Moderators and `R` of Relying Parties. -/
structure Deployment (I M R : Type) where
  /-- The key index a Relying Party uses. Relying Parties with the same index share a key. -/
  keyOf : R → I
  /-- The Moderator that holds the key of an index. -/
  moderatorOf : I → M
  /-- The rules in force. -/
  fixes : Fixes

/-! ### Authenticated values -/

/-- A 32-octet (256-bit) spend-challenge nonce, matching the width of `nonce = random(32)` in
`{#spend-context}`. -/
abbrev Nonce : Type := Fin (2 ^ 256)

/-- Embed a natural-number counter into `Nonce` modulo `2 ^ 256`. -/
def Nonce.ofNat (n : ℕ) : Nonce := ⟨n % 2 ^ 256, Nat.mod_lt _ (Nat.two_pow_pos 256)⟩

/-- The parameters of a spend challenge ("Spend Challenge"), as a spend context authenticates
them. -/
structure SpendParams (M R : Type) where
  /-- The Moderator the Client is to present to (`moderator_url`). -/
  moderator : M
  /-- The number of credits to spend. -/
  spend : U16
  /-- The maximum net balance increase above `spend` (`max_top_up`), so a permitted refund `t`
  satisfies `0 ≤ t ≤ spend + maxTopUp` (with `t < 2 ^ 16`). -/
  maxTopUp : U16
  /-- The Relying Party that issued the challenge. Present under `FIX_ORIGIN`. -/
  origin : Option R
  /-- The fresh 32-octet value of the challenge. Present under `FIX_SPEND_NONCE`. -/
  nonce : Option Nonce
  deriving DecidableEq

/-- What a receipt states: the presentation with nullifier `nf` answered the spend challenge
with parameters `params` and spend context `ctx`. -/
structure Spent (M R Nf T : Type) where
  /-- The spend parameters. -/
  params : SpendParams M R
  /-- The authenticator of the spend parameters: the spend context the Client carried. -/
  ctx : T
  /-- The nullifier of the presentation. -/
  nf : Nf
  deriving DecidableEq

/-- A receipt, as the Client carries it: what it states and the Moderator's authenticator. -/
structure Receipt (M R Nf T : Type) where
  /-- What the receipt states. -/
  spent : Spent M R Nf T
  /-- The Moderator's authenticator of it. -/
  tag : T
  deriving DecidableEq

/-- The values a Relying Party and a Moderator authenticate to each other. -/
inductive Msg (M R Nf T : Type) where
  /-- The Relying Party to the Moderator: the parameters of a spend challenge. -/
  | spend (p : SpendParams M R)
  /-- The Moderator to the Relying Party: a presentation answered a spend challenge. -/
  | receipt (x : Spent M R Nf T)
  /-- The Relying Party to the Moderator: the refund for a receipt. -/
  | refund (amount : U16) (x : Receipt M R Nf T)
  deriving DecidableEq

/-- The role of an authenticated value. -/
def Msg.role {M R Nf T : Type} : Msg M R Nf T → AuthRole
  | .spend _ => .spendContext
  | .receipt _ => .receipt
  | .refund _ _ => .refundContext

/-! ### State -/

/-- A spend challenge a Relying Party issued. -/
structure Challenge (M R T : Type) where
  /-- The Relying Party. -/
  rp : R
  /-- The parameters of the challenge. -/
  params : SpendParams M R
  /-- The spend context issued for them. -/
  ctx : T
  deriving DecidableEq

/-- A presentation a Moderator accepted. The Moderator is the one its spend parameters name. -/
structure Presentation (M R Nf T : Type) where
  /-- The origin the presentation was made for, whose key the Moderator used. -/
  origin : R
  /-- The receipt the Moderator returned. -/
  receipt : Receipt M R Nf T
  deriving DecidableEq

/-- A session a Relying Party opened on a receipt. -/
structure Session (M R Nf T : Type) where
  /-- The Relying Party. -/
  rp : R
  /-- The receipt it accepted. -/
  receipt : Receipt M R Nf T
  deriving DecidableEq

/-- A refund a Relying Party granted for a session. -/
structure Grant (M R Nf T : Type) where
  /-- The Relying Party. -/
  rp : R
  /-- The receipt of the session. -/
  receipt : Receipt M R Nf T
  /-- The refund. -/
  amount : U16
  /-- The refund context issued for it. -/
  ctx : T
  deriving DecidableEq

/-- An update a Moderator made: a new Credential for the Client of a presentation, with a
refund. -/
structure Update (M R Nf T : Type) where
  /-- The presentation that is updated. -/
  presentation : Presentation M R Nf T
  /-- The refund. -/
  amount : U16
  /-- Whether a Relying Party's refund context asked for the update. Otherwise the Moderator
  made it with its default refund, at the presentation or at the Client's request. -/
  byRP : Bool
  deriving DecidableEq

/-- What the honest Relying Parties and Moderators remember. Each list is in the order of the
events it records, oldest first, except `corrupted`, which is most recent first. -/
structure State (M R Nf T : Type) where
  /-- The spend challenges issued. -/
  challenges : List (Challenge M R T) := []
  /-- The presentations accepted. -/
  presented : List (Presentation M R Nf T) := []
  /-- The sessions opened. -/
  sessions : List (Session M R Nf T) := []
  /-- The refunds granted. -/
  grants : List (Grant M R Nf T) := []
  /-- The updates made. -/
  updates : List (Update M R Nf T) := []
  /-- The Relying Parties whose keys the adversary has learned, most recent first. -/
  corrupted : List R := []

variable {I M R Nf T : Type}

namespace State

/-- The state at the start: nothing has happened. -/
def init : State M R Nf T := {}

/-- Record a spend challenge. -/
def addChallenge (s : State M R Nf T) (c : Challenge M R T) : State M R Nf T :=
  { s with challenges := s.challenges ++ [c] }

/-- Record a session. -/
def addSession (s : State M R Nf T) (q : Session M R Nf T) : State M R Nf T :=
  { s with sessions := s.sessions ++ [q] }

/-- Record a granted refund. -/
def addGrant (s : State M R Nf T) (g : Grant M R Nf T) : State M R Nf T :=
  { s with grants := s.grants ++ [g] }

/-- Record an update. -/
def addUpdate (s : State M R Nf T) (u : Update M R Nf T) : State M R Nf T :=
  { s with updates := s.updates ++ [u] }

/-- Record a corruption. -/
def addCorrupted (s : State M R Nf T) (r : R) : State M R Nf T :=
  { s with corrupted := r :: s.corrupted }

variable [DecidableEq M] [DecidableEq R] [DecidableEq Nf] [DecidableEq T]

/-- The nullifier `nf` has been presented to the Moderator `m`. -/
def Used (s : State M R Nf T) (m : M) (nf : Nf) : Prop :=
  ∃ pr ∈ s.presented, pr.receipt.spent.params.moderator = m ∧ pr.receipt.spent.nf = nf

instance (s : State M R Nf T) (m : M) (nf : Nf) : Decidable (s.Used m nf) :=
  inferInstanceAs (Decidable (∃ pr ∈ s.presented, _))

/-- The number of spend challenges the Relying Party `r` has issued. -/
def issuedBy (s : State M R Nf T) (r : R) : ℕ := s.challenges.countP fun c => decide (c.rp = r)

/-- The Relying Party `r` issued a challenge with the parameters `p` and spend context `ctx`. -/
def Issued (s : State M R Nf T) (r : R) (p : SpendParams M R) (ctx : T) : Prop :=
  ∃ c ∈ s.challenges, c.rp = r ∧ c.params = p ∧ c.ctx = ctx

instance (s : State M R Nf T) (r : R) (p : SpendParams M R) (ctx : T) :
    Decidable (s.Issued r p ctx) :=
  inferInstanceAs (Decidable (∃ c ∈ s.challenges, _))

/-- The Relying Party `r` has opened a session on a challenge with the fresh value `n`. -/
def Answered (s : State M R Nf T) (r : R) (n : Option Nonce) : Prop :=
  ∃ q ∈ s.sessions, q.rp = r ∧ q.receipt.spent.params.nonce = n

instance (s : State M R Nf T) (r : R) (n : Option Nonce) : Decidable (s.Answered r n) :=
  inferInstanceAs (Decidable (∃ q ∈ s.sessions, _))

/-- The number of sessions the Relying Party `r` has opened on the receipt `x`. -/
def sessionCount (s : State M R Nf T) (r : R) (x : Receipt M R Nf T) : ℕ :=
  s.sessions.count ⟨r, x⟩

/-- The number of refunds the Relying Party `r` has granted for the receipt `x`. -/
def grantCount (s : State M R Nf T) (r : R) (x : Receipt M R Nf T) : ℕ :=
  s.grants.countP fun g => decide (g.rp = r ∧ g.receipt = x)

/-- A Relying Party grants a refund for a receipt when it has a session on the receipt for
which it has not yet decided: one refund decision for each session. -/
def AuthorizeOk (s : State M R Nf T) (r : R) (x : Receipt M R Nf T) : Prop :=
  s.grantCount r x < s.sessionCount r x

instance (s : State M R Nf T) (r : R) (x : Receipt M R Nf T) : Decidable (s.AuthorizeOk r x) :=
  inferInstanceAs (Decidable (_ < _))

/-- The presentation a Moderator has on record for a receipt. -/
def presentationOf (s : State M R Nf T) (x : Receipt M R Nf T) :
    Option (Presentation M R Nf T) :=
  s.presented.find? fun pr => decide (pr.receipt = x)

/-- The presentation `pr` is found for its own receipt once it is on record. -/
theorem presentationOf_isSome_of_mem {s : State M R Nf T} {pr : Presentation M R Nf T}
    (h : pr ∈ s.presented) : (s.presentationOf pr.receipt).isSome := by
  rw [presentationOf, List.find?_isSome]
  exact ⟨pr, h, by simp⟩

/-- A presentation found for a receipt is on record and has that receipt. -/
theorem of_presentationOf_eq_some {s : State M R Nf T} {x : Receipt M R Nf T}
    {pr : Presentation M R Nf T} (h : s.presentationOf x = some pr) :
    pr ∈ s.presented ∧ pr.receipt = x :=
  ⟨List.mem_of_find?_eq_some h, by simpa using List.find?_some h⟩

end State

/-! ### The checks of the honest parties -/

namespace Deployment

/-- The refund of an update that no Relying Party asked for: nothing under `FIX_ZERO_DEFAULT`,
and otherwise a full refund of `p.spend`. (Any positive default refund up to
`min (p.spend.val + p.maxTopUp.val) 65535` would likewise break `S10` without
`FIX_ZERO_DEFAULT`.) -/
def defaultRefund (D : Deployment I M R) (p : SpendParams M R) : U16 :=
  if D.fixes.zeroDefault then 0 else p.spend

/-- The Moderator's bound on a refund: `amount.val ≤ p.spend.val + p.maxTopUp.val` (as natural
numbers, with `amount : U16` enforcing `amount.val < 2 ^ 16`), matching MOLE's `0 ≤ t ≤ s + a`
net-increase semantics where `max_top_up` is the maximum net balance increase above `spend`. -/
def CapOk (amount : U16) (p : SpendParams M R) : Prop :=
  amount.val ≤ p.spend.val + p.maxTopUp.val

instance (amount : U16) (p : SpendParams M R) : Decidable (CapOk amount p) :=
  inferInstanceAs (Decidable (_ ≤ _))

/-- The default refund is within the Moderator's bound. -/
theorem capOk_defaultRefund (D : Deployment I M R) (p : SpendParams M R) :
    CapOk (D.defaultRefund p) p := by
  unfold defaultRefund CapOk
  split_ifs
  · exact Nat.zero_le _
  · exact Nat.le_add_right _ _

variable [DecidableEq M] [DecidableEq R] [DecidableEq Nf] [DecidableEq T]

/-- The parameters of the next spend challenge of the Relying Party `r`, for the amounts it
chooses: its Moderator, its own origin under `FIX_ORIGIN`, and under `FIX_SPEND_NONCE` the
per-Relying-Party counter `Nonce.ofNat (s.issuedBy r)` (distinct across `r`'s first `2 ^ 256`
challenges; wraps modulo `2 ^ 256` thereafter without affecting safety because `DeliverOk` still
checks `¬Answered`). -/
def nextParams (D : Deployment I M R) (s : State M R Nf T) (r : R) (spend maxTopUp : U16) :
    SpendParams M R where
  moderator := D.moderatorOf (D.keyOf r)
  spend := spend
  maxTopUp := maxTopUp
  origin := if D.fixes.origin then some r else none
  nonce := if D.fixes.spendNonce then some (Nonce.ofNat (s.issuedBy r)) else none

/-- The Moderator's checks on a presentation made for the origin `o`, before it verifies the
spend context: it is the Moderator that the parameters name and that holds the key of `o`;
under `FIX_ORIGIN` the spend context is for `o`; and the nullifier has not been presented to it
before. -/
def PresentOk (D : Deployment I M R) (s : State M R Nf T) (o : R) (p : SpendParams M R)
    (nf : Nf) : Prop :=
  D.moderatorOf (D.keyOf o) = p.moderator ∧ (D.fixes.origin = true → p.origin = some o) ∧
    ¬s.Used p.moderator nf

instance (D : Deployment I M R) (s : State M R Nf T) (o : R) (p : SpendParams M R) (nf : Nf) :
    Decidable (D.PresentOk s o p nf) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- The Relying Party's checks on a receipt, before it verifies it: under `FIX_ORIGIN` the
receipt is for its own origin, and under `FIX_SPEND_NONCE` it answers a challenge (matching both
`params` and `ctx`) that the Relying Party issued and whose nonce it has not yet seen answered. -/
def DeliverOk (D : Deployment I M R) (s : State M R Nf T) (r : R) (x : Receipt M R Nf T) :
    Prop :=
  (D.fixes.origin = true → x.spent.params.origin = some r) ∧
    (D.fixes.spendNonce = true →
      s.Issued r x.spent.params x.spent.ctx ∧ ¬s.Answered r x.spent.params.nonce)

instance (D : Deployment I M R) (s : State M R Nf T) (r : R) (x : Receipt M R Nf T) :
    Decidable (D.DeliverOk s r x) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- Record an accepted presentation. When the Moderator updates at once, it also records an
update with the default refund. -/
def present (D : Deployment I M R) (s : State M R Nf T) (pr : Presentation M R Nf T)
    (immediate : Bool) : State M R Nf T :=
  { s with
    presented := s.presented ++ [pr]
    updates := if immediate then
        s.updates ++ [⟨pr, D.defaultRefund pr.receipt.spent.params, false⟩]
      else s.updates }

/-- The Moderator's bookkeeping of an update `u` it is asked for. A request it has already
served, for the same `(presentation, amount)`, is unconditionally answered again and changes
nothing (even when `FIX_ONE_UPDATE` is off; this idempotency ignores `byRP`, and
`S10_game_nonce_le` / `credited_cap_nonce_game_le` rely on it). Under `FIX_ONE_UPDATE` any other
request for a presentation that has an update is refused. Otherwise the update is made and
recorded. The answer is the refund of the update, if there is one. -/
def applyUpdate (D : Deployment I M R) (s : State M R Nf T) (u : Update M R Nf T) :
    Option U16 × State M R Nf T :=
  if ∃ v ∈ s.updates, v.presentation = u.presentation ∧ v.amount = u.amount then
    (some u.amount, s)
  else if D.fixes.oneUpdate = true ∧ ∃ v ∈ s.updates, v.presentation = u.presentation then
    (none, s)
  else (some u.amount, s.addUpdate u)

end Deployment

end MoleSpec.Moderation
