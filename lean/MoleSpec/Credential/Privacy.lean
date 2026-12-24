module

public import MoleSpec.Credential.Defs
public import MoleSpec.Credential.Reduction
import CslibFrontier.Tactic.SuppCases

/-!
# Credentials: unlinkability of update chains (`P_CRED`)

A Client presents its Credential, receives a replacement, presents the replacement, and so on.
The privacy goal *Credential Issuances and Presentations are Unlinkable* (architecture draft,
`{#privacy-properties}`) asks that a Moderator, which sees every message and holds the key,
cannot tell which Client a presentation in such a chain comes from.

This module states that goal as a game under honestly generated public parameters `pp` (sampled
from `P.setup`). The adversary plays the Moderator against `k` honest Clients, with no `reveal`
query (in particular, no post-pair `reveal`). It issues Credentials under keys of its choosing,
asks Clients to present, and answers their requests for a replacement as it likes. In a *pair*
query (`presentPair`), two distinct Clients present at once, and a hidden bit decides the order in
which the adversary receives the two presentations. The game permits at most one pending pair at a
time (sequential, not concurrent, pairs), and requires both Clients of a pair to hold Credentials
under the same `pk` and `ctx` and to present with the same spend `s` and the same challenge `chal`
(a modeling restriction: in practice two distinct presentations usually carry distinct
challenges). The adversary wins by guessing the bit.

How the experiment handles the adversary's answers to a pair matters. A Moderator can answer one
request for a replacement correctly and the other not, and afterwards observe which of the two
Clients still holds a Credential: this selective failure links the Clients to their presentations
with certainty. Likewise, unequal refunds (`r₁ ≠ r₂`) or a shared refund `r` that overflows only
one Client's balance (`bal₁ - s + r < 2 ^ w ≤ bal₂ - s + r`) would distinguish the two Clients.
The game therefore has three rules:

* `PairRule.joint`: a **game-level admissibility restriction** (not a local Client rule and not a
  mechanism in `draft-authors-mole-moderator-protocol.md`, since two independent anonymous Clients
  cannot observe whether the other's update succeeded, overflowed, or carried the same refund).
  The two Clients keep their replacements only if both updates finalize to live Credentials and
  satisfy `sameRefund`; otherwise both are reset to `idle`. This suppresses selective failure,
  differential-refund tagging, and differential-overflow probing.
* `PairRule.retire`: the two presentations are the last use of their Credentials; no update is
  accepted.
* `PairRule.individual`: each Client decides for itself. This is the rule the selective failure
  attack breaks.

The theorem reduces the game, under the first two rules, to the simulation advantage of the
scheme: the advantage in telling the real Clients from a simulator that never sees a Credential
or a Client's identity.

## Main definitions

* `MoleSpec.Credential.PrivQuery`, `MoleSpec.Credential.privRealGame`,
  `MoleSpec.Credential.privIdealGame`: the Clients' side of the protocol, run with the real
  algorithms and with the simulator.
* `MoleSpec.Credential.actSimAdv`: the simulation advantage.
* `MoleSpec.Credential.lrHandler`, `MoleSpec.Credential.pCredAdv`: the game with the hidden bit
  and the adversary's advantage in it.
* `MoleSpec.Credential.selectiveFailureSpendAdv`, `MoleSpec.Credential.selectiveFailureAdv`: the
  Moderator that answers the first of two replacement requests (with refund `s` for spend `s`, or
  `s = 0` in `selectiveFailureAdv`) and withholds the second (`none`).

## Main results

* `MoleSpec.Credential.eval_privIdealExperiment_lrAdv`: under `PairRule.joint` or
  `PairRule.retire`, the simulated Clients behave the same for both values of the hidden bit.
* `MoleSpec.Credential.pCredAdv_le`: under `PairRule.joint` or `PairRule.retire`, the advantage in
  `P_CRED` is at most the sum of the simulation advantages of `lrAdv false A` and `lrAdv true A`
  (concrete reduction, applicable to computational schemes).
* `MoleSpec.Credential.pCredAdv_le_two_mul_of_class`: uniform `2 * ε` bound over any adversary
  class `Adm` closed under `lrAdv`.
* `MoleSpec.Credential.pCredAdv_le_two_mul`: information-theoretic specialization quantifying over
  all (computationally unbounded) `n`-query adversaries.
* `MoleSpec.Credential.selective_failure_links_spend`,
  `MoleSpec.Credential.selective_failure_links`: under `PairRule.individual` (not `PairRule.joint`
  or `PairRule.retire`), the selective failure attack has advantage one against every correct
  scheme, for any `s ≤ c.val` (including `s = 1` when `1 ≤ c.val`, and `s = 0`).
-/

@[expose] public section

namespace MoleSpec.Credential

open Cslib Cslib.Crypto Cslib.Probability
open scoped NNReal

variable {w : ℕ} {T : ActTypes} {k : ℕ}

/-! ### The Clients' side -/

/-- How the privacy experiment resolves the Moderator's answers to a pair query. -/
inductive PairRule where
  /-- Game-level admissibility restriction (not a local Client rule or in
  `draft-authors-mole-moderator-protocol.md`): both Clients keep their replacements only if both
  updates finalize to live Credentials and satisfy `sameRefund`; otherwise both become `idle`.
  Suppresses selective failure, differential-refund tagging (`r₁ ≠ r₂`), and differential-overflow
  probing (`bal₁ - s + r < 2 ^ w ≤ bal₂ - s + r`). -/
  | joint
  /-- The Clients do not ask for replacements: the presentations retire their Credentials. -/
  | retire
  /-- Each Client accepts or rejects its own update independently. -/
  | individual
  deriving DecidableEq

/-- The queries of a Moderator to `k` honest Clients. -/
inductive PrivQuery (w : ℕ) (T : ActTypes) (k : ℕ) where
  /-- Have Client `i` request a Credential of balance `c` under the key `pk` and context
  `ctx`. -/
  | issue (i : Fin k) (pk : T.PK) (ctx : T.Ctx) (c : Balance w)
  /-- Answer Client `i`'s issuance request. -/
  | issueDone (i : Fin k) (resp : T.IssueResp)
  /-- Have Client `i` present, spending `s`. -/
  | present (i : Fin k) (chal : T.Chal) (s : ℕ)
  /-- Answer Client `i`'s request for a replacement, or decline to. -/
  | update (i : Fin k) (upd : Option T.Upd)
  /-- Have distinct Clients `i` and `j` present under the same `chal`, spending `s` each (only
  answered when no pair is currently pending and both share `pk` and `ctx`). -/
  | presentPair (i j : Fin k) (chal : T.Chal) (s : ℕ)
  /-- Answer the two requests for a replacement of the last pair query, in the order in which
  the presentations were received. -/
  | updatePair (u₁ u₂ : Option T.Upd)

/-- The answer to a query: the Client's message, or whether the Client accepted the answer. -/
abbrev PrivQuery.Reply : PrivQuery w T k → Type
  | .issue .. => Option T.IssueReq
  | .issueDone .. => Bool
  | .present .. => Option T.Pres
  | .update .. => Bool
  | .presentPair .. => Option (T.Pres × T.Pres)
  | .updatePair .. => Bool

/-- The state of a real Client. -/
inductive RealClient (w : ℕ) (T : ActTypes) where
  /-- The Client holds nothing. -/
  | idle
  /-- The Client has sent an issuance request. -/
  | issuing (pk : T.PK) (ctx : T.Ctx) (c : Balance w) (ist : T.IssueState)
  /-- The Client holds a Credential. -/
  | live (pk : T.PK) (ctx : T.Ctx) (cred : T.Cred)
  /-- The Client has presented and awaits its update. -/
  | presenting (pk : T.PK) (ctx : T.Ctx) (ps : T.PresState)
  /-- The Client has presented in a pair query and awaits the update of the pair. -/
  | paired (pk : T.PK) (ctx : T.Ctx) (ps : T.PresState)

/-- Whether a real Client holds a Credential. -/
def RealClient.isLive : RealClient w T → Bool
  | .live .. => true
  | _ => false

/-- The state of the real game: the Clients, and the pair that awaits its update. -/
structure RealState (w : ℕ) (T : ActTypes) (k : ℕ) where
  /-- The state of each Client. -/
  clients : Fin k → RealClient w T
  /-- The Clients of the last pair query, in the order of their presentations, while they
  await the update. -/
  pair : Option (Fin k × Fin k)

/-- A real Client's state after the Moderator's answer to its request for a replacement. -/
def realFinalize (S : ActScheme w T) (pp : T.PP) (pk : T.PK) (ctx : T.Ctx) (ps : T.PresState) :
    Option T.Upd → RealClient w T
  | none => .idle
  | some u =>
    match S.finalizeUpdate pp pk ctx ps u with
    | some cred => .live pk ctx cred
    | none => .idle

/-- Whether two answers are updates that announce the same refund. -/
def sameRefund (S : ActScheme w T) : Option T.Upd → Option T.Upd → Bool
  | some u₁, some u₂ => decide (S.refundOf u₁ = S.refundOf u₂)
  | _, _ => false

variable [DecidableEq T.PK] [DecidableEq T.Ctx]

/-- The Clients' side of the protocol with the real algorithms.

A Client accepts an issuance response when it finalizes to a Credential of the balance it asked
for (Moderator Protocol, "Issuance": the Client checks the balance against the published
`initial_balance`). It presents only within its balance. A pair query is answered only when no
pair is pending (sequential, not concurrent, pairs) and the two Clients are distinct and hold
Credentials under the same `pk` and `ctx` whose balances both cover `s`; both present with the
same `s` and the same `chal`. There is no `reveal` query. -/
def privRealOracle (S : ActScheme w T) (rule : PairRule) (pp : T.PP) :
    (q : PrivQuery w T k) → StateT (RealState w T k) ProbComp q.Reply
  | .issue i pk ctx c => fun st =>
    match st.clients i with
    | .idle => do
      let (ist, req) ← S.issueReq pp pk ctx c
      pure (some req, { st with clients := Function.update st.clients i (.issuing pk ctx c ist) })
    | _ => pure (none, st)
  | .issueDone i resp => fun st =>
    match st.clients i with
    | .issuing pk ctx c ist =>
      match S.finalizeIssue pp pk ctx c ist resp with
      | some cred =>
        if S.balance cred = c then
          pure (true, { st with clients := Function.update st.clients i (.live pk ctx cred) })
        else pure (false, { st with clients := Function.update st.clients i .idle })
      | none => pure (false, { st with clients := Function.update st.clients i .idle })
    | _ => pure (false, st)
  | .present i chal s => fun st =>
    match st.clients i with
    | .live pk ctx cred =>
      if s ≤ (S.balance cred).val then do
        match ← S.present pp pk ctx chal cred s with
        | some (ps, pres) =>
          pure (some pres,
            { st with clients := Function.update st.clients i (.presenting pk ctx ps) })
        | none => pure (none, { st with clients := Function.update st.clients i .idle })
      else pure (none, st)
    | _ => pure (none, st)
  | .update i u => fun st =>
    match st.clients i with
    | .presenting pk ctx ps =>
      let cl := realFinalize S pp pk ctx ps u
      pure (cl.isLive, { st with clients := Function.update st.clients i cl })
    | _ => pure (false, st)
  | .presentPair i j chal s => fun st =>
    match st.pair, st.clients i, st.clients j with
    | none, .live pk ctx cred, .live pk' ctx' cred' =>
      if i ≠ j ∧ pk = pk' ∧ ctx = ctx' ∧ s ≤ (S.balance cred).val ∧
          s ≤ (S.balance cred').val then do
        let o ← S.present pp pk ctx chal cred s
        let o' ← S.present pp pk ctx chal cred' s
        match o, o' with
        | some (ps, pres), some (ps', pres') =>
          if rule = .retire then
            pure (some (pres, pres'), { st with
              clients := Function.update (Function.update st.clients i .idle) j .idle })
          else
            pure (some (pres, pres'),
              ⟨Function.update (Function.update st.clients i (.paired pk ctx ps)) j
                (.paired pk ctx ps'), some (i, j)⟩)
        | _, _ =>
          pure (none, { st with
            clients := Function.update (Function.update st.clients i .idle) j .idle })
      else pure (none, st)
    | _, _, _ => pure (none, st)
  | .updatePair u₁ u₂ => fun st =>
    match st.pair with
    | some (a, b) =>
      match st.clients a, st.clients b with
      | .paired pk ctx ps, .paired pk' ctx' ps' =>
        let ca := realFinalize S pp pk ctx ps u₁
        let cb := realFinalize S pp pk' ctx' ps' u₂
        if rule = .individual then
          pure (ca.isLive && cb.isLive,
            ⟨Function.update (Function.update st.clients a ca) b cb, none⟩)
        else if ca.isLive && cb.isLive && sameRefund S u₁ u₂ then
          pure (true, ⟨Function.update (Function.update st.clients a ca) b cb, none⟩)
        else
          pure (false, ⟨Function.update (Function.update st.clients a .idle) b .idle, none⟩)
      | _, _ => pure (false, { st with pair := none })
    | none => pure (false, st)

/-- The real game: `k` Clients running the scheme, against an adversary that plays the
Moderator and outputs a bit. -/
def privRealGame (S : ActScheme w T) (rule : PairRule) (k : ℕ) (pp : T.PP) :
    OracleGame (PrivQuery.Reply (w := w) (T := T) (k := k)) (RealState w T k) Unit Bool where
  init := pure ((), ⟨fun _ => .idle, none⟩)
  oracle := privRealOracle S rule pp
  finish b _ := b

/-- The state of a Client in the ideal game: what a Moderator knows about it anyway. -/
inductive IdealClient (w : ℕ) (T : ActTypes) where
  /-- The Client holds nothing. -/
  | idle
  /-- The Client has sent an issuance request. -/
  | issuing (pk : T.PK) (ctx : T.Ctx) (c : Balance w) (req : T.IssueReq)
  /-- The Client holds a Credential of this balance. -/
  | live (pk : T.PK) (ctx : T.Ctx) (bal : Balance w)
  /-- The Client has presented this message and awaits its update; `bal` is what is left of
  its balance. -/
  | presenting (pk : T.PK) (ctx : T.Ctx) (bal : ℕ) (pres : T.Pres)
  /-- The Client has presented in a pair query; `bal` is what is left of its balance. -/
  | paired (pk : T.PK) (ctx : T.Ctx) (bal : ℕ)

/-- Whether an ideal Client holds a Credential. -/
def IdealClient.isLive : IdealClient w T → Bool
  | .live .. => true
  | _ => false

/-- The state of the ideal game: the Clients, and the pair that awaits its update together with
the two presentations in the order they were made. -/
structure IdealState (w : ℕ) (T : ActTypes) (k : ℕ) where
  /-- The state of each Client. -/
  clients : Fin k → IdealClient w T
  /-- The Clients of the last pair query and their two presentations. -/
  pair : Option (Fin k × Fin k × T.Pres × T.Pres)

/-- An ideal Client's state after the Moderator's answer to its request for a replacement: the
update must be valid for the presentation, and the refund must keep the balance in range. -/
def idealFinalize (P : ActPrivScheme w T) (pp : T.PP) (pk : T.PK) (ctx : T.Ctx) (bal : ℕ)
    (pres : T.Pres) : Option T.Upd → IdealClient w T
  | none => .idle
  | some u =>
    if h : P.validUpdate pp pk ctx pres u = true ∧ bal + P.refundOf u < 2 ^ w then
      .live pk ctx ⟨bal + P.refundOf u, h.2⟩
    else .idle

/-- The Clients' side of the protocol with the simulator. The simulator is given the key, the
context, the challenge and the amount of each message, and nothing else; the game keeps each
Client's balance as a number. -/
def privIdealOracle (P : ActPrivScheme w T) (rule : PairRule) (pp : T.PP) (td : T.SimTrap) :
    (q : PrivQuery w T k) → StateT (IdealState w T k) ProbComp q.Reply
  | .issue i pk ctx c => fun st =>
    match st.clients i with
    | .idle => do
      let req ← P.simIssueReq pp td pk ctx c
      pure (some req, { st with clients := Function.update st.clients i (.issuing pk ctx c req) })
    | _ => pure (none, st)
  | .issueDone i resp => fun st =>
    match st.clients i with
    | .issuing pk ctx c req =>
      if P.validIssue pp pk ctx c req resp then
        pure (true, { st with clients := Function.update st.clients i (.live pk ctx c) })
      else pure (false, { st with clients := Function.update st.clients i .idle })
    | _ => pure (false, st)
  | .present i chal s => fun st =>
    match st.clients i with
    | .live pk ctx bal =>
      if s ≤ bal.val then do
        let pres ← P.simPresent pp td pk ctx chal s
        pure (some pres, { st with
          clients := Function.update st.clients i (.presenting pk ctx (bal.val - s) pres) })
      else pure (none, st)
    | _ => pure (none, st)
  | .update i u => fun st =>
    match st.clients i with
    | .presenting pk ctx bal pres =>
      let cl := idealFinalize P pp pk ctx bal pres u
      pure (cl.isLive, { st with clients := Function.update st.clients i cl })
    | _ => pure (false, st)
  | .presentPair i j chal s => fun st =>
    match st.pair, st.clients i, st.clients j with
    | none, .live pk ctx bal, .live pk' ctx' bal' =>
      if i ≠ j ∧ pk = pk' ∧ ctx = ctx' ∧ s ≤ bal.val ∧ s ≤ bal'.val then do
        let pres ← P.simPresent pp td pk ctx chal s
        let pres' ← P.simPresent pp td pk ctx chal s
        if rule = .retire then
          pure (some (pres, pres'), { st with
            clients := Function.update (Function.update st.clients i .idle) j .idle })
        else
          pure (some (pres, pres'),
            ⟨Function.update (Function.update st.clients i (.paired pk ctx (bal.val - s))) j
              (.paired pk ctx (bal'.val - s)), some (i, j, pres, pres')⟩)
      else pure (none, st)
    | _, _, _ => pure (none, st)
  | .updatePair u₁ u₂ => fun st =>
    match st.pair with
    | some (a, b, pres, pres') =>
      match st.clients a, st.clients b with
      | .paired pk ctx bal, .paired pk' ctx' bal' =>
        let ca := idealFinalize P pp pk ctx bal pres u₁
        let cb := idealFinalize P pp pk' ctx' bal' pres' u₂
        if rule = .individual then
          pure (ca.isLive && cb.isLive,
            ⟨Function.update (Function.update st.clients a ca) b cb, none⟩)
        else if ca.isLive && cb.isLive && sameRefund P.toActScheme u₁ u₂ then
          pure (true, ⟨Function.update (Function.update st.clients a ca) b cb, none⟩)
        else
          pure (false, ⟨Function.update (Function.update st.clients a .idle) b .idle, none⟩)
      | _, _ => pure (false, { st with pair := none })
    | none => pure (false, st)

/-- The ideal game: `k` simulated Clients. -/
def privIdealGame (P : ActPrivScheme w T) (rule : PairRule) (k : ℕ) (pp : T.PP)
    (td : T.SimTrap) :
    OracleGame (PrivQuery.Reply (w := w) (T := T) (k := k)) (IdealState w T k) Unit Bool where
  init := pure ((), ⟨fun _ => .idle, none⟩)
  oracle := privIdealOracle P rule pp td
  finish b _ := b

/-- An adversary against the Clients: given the public parameters, it queries the Clients and
outputs a bit. -/
abbrev PrivAdversary (w : ℕ) (T : ActTypes) (k : ℕ) : Type :=
  T.PP → ProbOracleComp (PrivQuery.Reply (w := w) (T := T) (k := k)) Bool

/-- The real experiment: honest public parameters and real Clients. -/
def privRealExperiment (P : ActPrivScheme w T) (rule : PairRule) (k : ℕ)
    (A : PrivAdversary w T k) : Experiment :=
  P.setup >>= fun pp => (privRealGame P.toActScheme rule k pp).run fun _ => A pp

/-- The ideal experiment: simulated public parameters and simulated Clients. -/
def privIdealExperiment (P : ActPrivScheme w T) (rule : PairRule) (k : ℕ)
    (A : PrivAdversary w T k) : Experiment :=
  P.simSetup >>= fun ppt => (privIdealGame P rule k ppt.1 ppt.2).run fun _ => A ppt.1

/-- **The simulation advantage** of `A`: its advantage in telling `k` real Clients from `k`
simulated ones. -/
noncomputable def actSimAdv (P : ActPrivScheme w T) (rule : PairRule) (k : ℕ)
    (A : PrivAdversary w T k) : ℝ≥0 :=
  Adv[privRealExperiment P rule k A, privIdealExperiment P rule k A]

/-! ### The game with a hidden bit -/

/-- The game with hidden bit `b`, as a wrapper of the Clients' side: with `b` set, the two
Clients of a pair query present in the opposite order. Every other query is passed on. -/
def lrHandler (b : Bool) :
    (q : PrivQuery w T k) → ProbOracleComp (PrivQuery.Reply (w := w) (T := T) (k := k)) q.Reply
  | .presentPair i j chal s =>
    if b then ProbOracleComp.query (PrivQuery.presentPair j i chal s)
    else ProbOracleComp.query (PrivQuery.presentPair i j chal s)
  | .issue i pk ctx c => ProbOracleComp.query (PrivQuery.issue i pk ctx c)
  | .issueDone i resp => ProbOracleComp.query (PrivQuery.issueDone i resp)
  | .present i chal s => ProbOracleComp.query (PrivQuery.present i chal s)
  | .update i u => ProbOracleComp.query (PrivQuery.update i u)
  | .updatePair u₁ u₂ => ProbOracleComp.query (PrivQuery.updatePair u₁ u₂)

/-- The adversary against the Clients that runs `A` in the game with hidden bit `b`. -/
def lrAdv (b : Bool) (A : PrivAdversary w T k) : PrivAdversary w T k :=
  fun pp => ProbOracleComp.simulate (lrHandler b) (A pp)

/-- The update-chain unlinkability experiment with hidden bit `b`. -/
def pCredExperiment (P : ActPrivScheme w T) (rule : PairRule) (k : ℕ) (b : Bool)
    (A : PrivAdversary w T k) : Experiment :=
  P.setup >>= fun pp =>
    ((privRealGame P.toActScheme rule k pp).comap (lrHandler b)).run fun _ => A pp

/-- **The advantage in `P_CRED`**: the advantage of `A` in telling the two values of the hidden
bit apart. -/
noncomputable def pCredAdv (P : ActPrivScheme w T) (rule : PairRule) (k : ℕ)
    (A : PrivAdversary w T k) : ℝ≥0 :=
  Adv[pCredExperiment P rule k false A, pCredExperiment P rule k true A]

/-! ### The ideal world does not depend on the hidden bit -/

omit [DecidableEq T.PK] [DecidableEq T.Ctx] in
/-- With the hidden bit cleared, the wrapper passes every query on. -/
private theorem runState_lrHandler_false {σ : Type}
    (O : (q : PrivQuery w T k) → StateT σ ProbComp q.Reply) (q : PrivQuery w T k) :
    (lrHandler false q).runState O = O q := by
  cases q <;> simp [lrHandler]

/-- The ideal state with the two Clients of the pending pair exchanged. -/
private def IdealState.swap (st : IdealState w T k) : IdealState w T k :=
  ⟨st.clients, st.pair.map fun x => (x.2.1, x.1, x.2.2)⟩

/-- The pending pair of an ideal state is in good order: its two Clients are distinct and have
presented under the same key and context. -/
private def IdealState.WellPaired (st : IdealState w T k) : Prop :=
  ∀ a b p p', st.pair = some (a, b, p, p') →
    a ≠ b ∧ ∃ pk ctx bal bal',
      st.clients a = .paired pk ctx bal ∧ st.clients b = .paired pk ctx bal'

omit [DecidableEq T.PK] [DecidableEq T.Ctx] in
/-- A state without a pending pair is in good order. -/
private theorem IdealState.wellPaired_of_pair_eq_none {st : IdealState w T k}
    (h : st.pair = none) : st.WellPaired := by
  intro a b p p' hp
  rw [h] at hp
  cases hp

omit [DecidableEq T.PK] [DecidableEq T.Ctx] in
/-- A Client that is not part of a pair may change its state. -/
private theorem IdealState.WellPaired.update {st : IdealState w T k} (hst : st.WellPaired)
    (i : Fin k) (v : IdealClient w T) (hi : ∀ pk ctx bal, st.clients i ≠ .paired pk ctx bal) :
    IdealState.WellPaired { st with clients := Function.update st.clients i v } := by
  intro a b p p' hp
  obtain ⟨hab, pk, ctx, bal, bal', ha, hb⟩ := hst a b p p' hp
  have hai : a ≠ i := fun h => hi pk ctx bal (h ▸ ha)
  have hbi : b ≠ i := fun h => hi pk ctx bal' (h ▸ hb)
  exact ⟨hab, pk, ctx, bal, bal', (Function.update_of_ne hai _ _).trans ha,
    (Function.update_of_ne hbi _ _).trans hb⟩

/-- Every oracle procedure of the ideal game keeps the pending pair in good order. -/
private theorem wellPaired_privIdealOracle (P : ActPrivScheme w T) (rule : PairRule) (pp : T.PP)
    (td : T.SimTrap) (q : PrivQuery w T k) (s : IdealState w T k) (hs : s.WellPaired) :
    ∀ z ∈ (ProbComp.eval (privIdealOracle P rule pp td q s)).support, z.2.WellPaired := by
  intro z hz
  cases q with
  | issue i pk ctx c =>
    simp only [privIdealOracle] at hz
    split at hz
    next h =>
      supp_cases hz
      exact hs.update i _ (by simp [h])
    next => supp_cases hz; exact hs
  | issueDone i resp =>
    simp only [privIdealOracle] at hz
    split at hz
    next h => split at hz <;> supp_cases hz <;> exact hs.update i _ (by simp [h])
    next => supp_cases hz; exact hs
  | present i chal s₀ =>
    simp only [privIdealOracle] at hz
    split at hz
    next h =>
      split at hz <;> supp_cases hz
      · exact hs.update i _ (by simp [h])
      · exact hs
    next => supp_cases hz; exact hs
  | update i u =>
    simp only [privIdealOracle] at hz
    split at hz
    next h => supp_cases hz; exact hs.update i _ (by simp [h])
    next => supp_cases hz; exact hs
  | presentPair i j chal s₀ =>
    simp only [privIdealOracle] at hz
    split at hz
    next hp hi hj =>
      split at hz
      next hg =>
        supp_cases hz with ⟨pres, -, pres', -, hz⟩
        split at hz <;> supp_cases hz
        · exact IdealState.wellPaired_of_pair_eq_none hp
        · intro a b p p' h
          cases h
          exact ⟨hg.1, _, _, _, _,
            (Function.update_of_ne hg.1 _ _).trans (Function.update_self ..),
            Function.update_self ..⟩
      next => supp_cases hz; exact hs
    next => supp_cases hz; exact hs
  | updatePair u₁ u₂ =>
    simp only [privIdealOracle] at hz
    split at hz
    next hp =>
      split at hz
      next =>
        split at hz
        · supp_cases hz; exact IdealState.wellPaired_of_pair_eq_none rfl
        · split at hz <;> supp_cases hz <;> exact IdealState.wellPaired_of_pair_eq_none rfl
      next => supp_cases hz; exact IdealState.wellPaired_of_pair_eq_none rfl
    next => supp_cases hz; exact hs

omit [DecidableEq T.PK] [DecidableEq T.Ctx] in
/-- When two Clients accept updates that announce the same refund, what each ends with depends
only on its balance: each would have ended the same had it received the other's update in answer
to the other's presentation. -/
private theorem idealFinalize_exchange (P : ActPrivScheme w T) (pp : T.PP) (pk : T.PK)
    (ctx : T.Ctx) (bal bal' : ℕ) (p p' : T.Pres) {u₁ u₂ : Option T.Upd}
    (h : ((idealFinalize P pp pk ctx bal p u₁).isLive &&
      (idealFinalize P pp pk ctx bal' p' u₂).isLive && sameRefund P.toActScheme u₁ u₂) = true) :
    idealFinalize P pp pk ctx bal' p u₁ = idealFinalize P pp pk ctx bal' p' u₂ ∧
      idealFinalize P pp pk ctx bal p' u₂ = idealFinalize P pp pk ctx bal p u₁ := by
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨h₁, h₂⟩, hr⟩ := h
  cases u₁ with
  | none => simp [sameRefund] at hr
  | some v₁ =>
    cases u₂ with
    | none => simp [sameRefund] at hr
    | some v₂ =>
      have hr' : P.refundOf v₁ = P.refundOf v₂ := by simpa [sameRefund] using hr
      simp only [idealFinalize, hr'] at h₁ h₂ ⊢
      by_cases hv₁ : P.validUpdate pp pk ctx p v₁ = true ∧ bal + P.refundOf v₂ < 2 ^ w
      · by_cases hv₂ : P.validUpdate pp pk ctx p' v₂ = true ∧ bal' + P.refundOf v₂ < 2 ^ w
        · simp [hv₁.1, hv₁.2, hv₂.1, hv₂.2]
        · simp [hv₂, IdealClient.isLive] at h₂
      · simp [hv₁, IdealClient.isLive] at h₁

omit [DecidableEq T.PK] [DecidableEq T.Ctx] in
/-- Whether the two Clients of a pair keep their replacements under the joint rule does not
depend on which of them the Moderator takes each presentation to come from. -/
private theorem jointAccept_comm (P : ActPrivScheme w T) (pp : T.PP) (pk : T.PK) (ctx : T.Ctx)
    (bal bal' : ℕ) (p p' : T.Pres) (u₁ u₂ : Option T.Upd) :
    ((idealFinalize P pp pk ctx bal' p u₁).isLive &&
        (idealFinalize P pp pk ctx bal p' u₂).isLive && sameRefund P.toActScheme u₁ u₂) =
      ((idealFinalize P pp pk ctx bal p u₁).isLive &&
        (idealFinalize P pp pk ctx bal' p' u₂).isLive && sameRefund P.toActScheme u₁ u₂) := by
  refine Bool.eq_iff_iff.mpr ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨h₁, h₂⟩ := idealFinalize_exchange P pp pk ctx bal' bal p p' h
    rw [h₁, h₂]
    simp only [Bool.and_eq_true] at h ⊢
    exact ⟨⟨h.1.2, h.1.1⟩, h.2⟩
  · obtain ⟨h₁, h₂⟩ := idealFinalize_exchange P pp pk ctx bal bal' p p' h
    rw [h₁, h₂]
    simp only [Bool.and_eq_true] at h ⊢
    exact ⟨⟨h.1.2, h.1.1⟩, h.2⟩

/-- The oracle procedures of the ideal game commute with exchanging the two Clients of the
pending pair, when the pair query itself is asked with its Clients exchanged. -/
private theorem map_swap_privIdealOracle (P : ActPrivScheme w T) (rule : PairRule)
    (hrule : rule ≠ .individual) (pp : T.PP) (td : T.SimTrap) (q : PrivQuery w T k)
    (s : IdealState w T k) (hs : s.WellPaired) :
    (ProbComp.eval (privIdealOracle P rule pp td q s)).map (Prod.map id IdealState.swap) =
      ProbComp.eval (((lrHandler true q).runState (privIdealOracle P rule pp td)) s.swap) := by
  cases q with
  -- A query to a single Client neither reads nor changes the pending pair.
  | issue i pk ctx c =>
    simp only [lrHandler, ProbOracleComp.runState_query, privIdealOracle, IdealState.swap]
    cases s.clients i <;> dsimp only <;>
      simp [ProbComp.eval_pure, PMF.pure_map, PMF.map_comp, Function.comp_def, IdealState.swap]
  | issueDone i resp =>
    simp only [lrHandler, ProbOracleComp.runState_query, privIdealOracle, IdealState.swap]
    cases s.clients i <;> dsimp only <;> (try split) <;>
      simp [ProbComp.eval_pure, PMF.pure_map, IdealState.swap]
  | present i chal s₀ =>
    simp only [lrHandler, ProbOracleComp.runState_query, privIdealOracle, IdealState.swap]
    cases s.clients i <;> dsimp only <;> (try split) <;>
      simp [ProbComp.eval_pure, PMF.pure_map, PMF.map_comp, Function.comp_def, IdealState.swap]
  | update i u =>
    simp only [lrHandler, ProbOracleComp.runState_query, privIdealOracle, IdealState.swap]
    cases s.clients i <;> dsimp only <;>
      simp [ProbComp.eval_pure, PMF.pure_map, IdealState.swap]
  | presentPair i j chal s₀ =>
    -- With the hidden bit set the pair query is asked as `presentPair j i`. Both worlds draw
    -- two simulated presentations with the same parameters and move the same two Clients; the
    -- pairs they record differ by the exchange.
    simp only [lrHandler, ite_true, ProbOracleComp.runState_query, privIdealOracle,
      IdealState.swap]
    split
    next pk ctx bal pk' ctx' bal' hp hi hj =>
      simp only [hp, hi, hj, Option.map_none]
      by_cases hg : i ≠ j ∧ pk = pk' ∧ ctx = ctx' ∧ s₀ ≤ bal.val ∧ s₀ ≤ bal'.val
      · obtain ⟨hij, rfl, rfl, hb, hb'⟩ := hg
        rw [ite_eq_left ⟨hij, rfl, rfl, hb, hb'⟩, ite_eq_left ⟨hij.symm, rfl, rfl, hb', hb⟩]
        simp only [ProbComp.eval_bind, PMF.map_bind]
        refine congrArg _ (funext fun pres => congrArg _ (funext fun pres' => ?_))
        split <;> rw [Function.update_comm hij] <;>
          simp [ProbComp.eval_pure, PMF.pure_map, IdealState.swap]
      · rw [ite_eq_right hg, ite_eq_right fun h =>
          hg ⟨h.1.symm, h.2.1.symm, h.2.2.1.symm, h.2.2.2.2, h.2.2.2.1⟩]
        simp [ProbComp.eval_pure, PMF.pure_map, IdealState.swap, hp]
    next hneg =>
      split
      next pk ctx bal pk' ctx' bal' hp hj hi =>
        exact (hneg _ _ _ _ _ _ (Option.map_eq_none_iff.mp hp) hi hj).elim
      next => simp [ProbComp.eval_pure, PMF.pure_map, IdealState.swap]
  | updatePair u₁ u₂ =>
    simp only [lrHandler, ProbOracleComp.runState_query, privIdealOracle]
    rcases s with ⟨cl, pr⟩
    cases pr with
    | none => simp [ProbComp.eval_pure, PMF.pure_map, IdealState.swap]
    | some x =>
      -- The pending pair is in good order, so its two Clients wait under the same key and
      -- context. Both worlds then accept under the same condition and reach the same state.
      obtain ⟨a, b, p, p'⟩ := x
      obtain ⟨hab, pk, ctx, bal, bal', ha, hb⟩ := hs a b p p' rfl
      simp only at ha hb
      simp only [IdealState.swap, Option.map_some, ha, hb, hrule, ite_false]
      rw [jointAccept_comm P pp pk ctx bal bal' p p' u₁ u₂]
      by_cases hL : ((idealFinalize P pp pk ctx bal p u₁).isLive &&
          (idealFinalize P pp pk ctx bal' p' u₂).isLive && sameRefund P.toActScheme u₁ u₂) = true
      · obtain ⟨h₁, h₂⟩ := idealFinalize_exchange P pp pk ctx bal bal' p p' hL
        rw [ite_eq_left hL, ite_eq_left hL, h₁, h₂, Function.update_comm hab]
        simp [ProbComp.eval_pure, PMF.pure_map, IdealState.swap]
      · rw [ite_eq_right hL, ite_eq_right hL, Function.update_comm hab]
        simp [ProbComp.eval_pure, PMF.pure_map, IdealState.swap]

/-- **The ideal world does not depend on the hidden bit.** Under the joint rule, or when pair
presentations retire their Credentials, the simulated Clients answer the adversary in the same
way whichever of the two Clients of a pair presents first. -/
theorem eval_privIdealExperiment_lrAdv (P : ActPrivScheme w T) (rule : PairRule)
    (hrule : rule ≠ .individual) (k : ℕ) (A : PrivAdversary w T k) :
    ProbComp.eval (privIdealExperiment P rule k (lrAdv false A)) =
      ProbComp.eval (privIdealExperiment P rule k (lrAdv true A)) := by
  simp only [privIdealExperiment, ProbComp.eval_bind]
  refine congrArg _ (funext fun ppt => ?_)
  -- Both sides run `A` against the ideal game seen through the wrapper.
  have hcomap (b : Bool) :
      ProbComp.eval ((privIdealGame P rule k ppt.1 ppt.2).run fun _ => lrAdv b A ppt.1) =
        ProbComp.eval
          (((privIdealGame P rule k ppt.1 ppt.2).comap (lrHandler b)).run fun _ => A ppt.1) :=
    (OracleGame.eval_run_comap _ _ _).symm
  rw [hcomap false, hcomap true, OracleGame.eval_run, OracleGame.eval_run]
  -- The two wrapped games are related by exchanging the Clients of the pending pair.
  rw [← OracleGame.law_map_of_represent_of_invariant
    ((privIdealGame P rule k ppt.1 ppt.2).comap (lrHandler false))
    ((privIdealGame P rule k ppt.1 ppt.2).comap (lrHandler true))
    IdealState.swap IdealState.WellPaired ?_ ?_ ?_ (fun _ => A ppt.1), PMF.map_comp]
  · -- The outcome is the adversary's output, which the exchange does not touch.
    rfl
  · -- Initially no pair is pending.
    simp [privIdealGame, ProbComp.eval_pure, PMF.pure_map, IdealState.swap]
  · intro ps hps
    simp only [OracleGame.init_comap, privIdealGame, ProbComp.eval_pure,
      PMF.mem_support_pure_iff] at hps
    subst hps
    exact IdealState.wellPaired_of_pair_eq_none rfl
  · -- Every query commutes with the exchange and keeps the pending pair in good order.
    intro q s hs
    refine ⟨?_, ?_⟩
    · simp only [OracleGame.oracleLaw, OracleGame.comap, runState_lrHandler_false]
      exact map_swap_privIdealOracle P rule hrule _ _ q s hs
    · simp only [OracleGame.oracleLaw, OracleGame.comap, runState_lrHandler_false]
      exact wellPaired_privIdealOracle P rule _ _ q s hs

/-- The game with hidden bit `b` is the real experiment against the adversary `lrAdv b A`. -/
theorem eval_pCredExperiment (P : ActPrivScheme w T) (rule : PairRule) (k : ℕ) (b : Bool)
    (A : PrivAdversary w T k) :
    ProbComp.eval (pCredExperiment P rule k b A) =
      ProbComp.eval (privRealExperiment P rule k (lrAdv b A)) := by
  simp only [pCredExperiment, privRealExperiment, ProbComp.eval_bind]
  exact congrArg _ (funext fun pp => OracleGame.eval_run_comap _ _ _)

/-- **`P_CRED`: update chains are unlinkable.** Under `PairRule.joint` (a game-level admissibility
restriction; see `PairRule`) or `PairRule.retire`, with honest `pp`, sequential single-pending
pairs, same `pk`/`ctx`/`s`/`chal` per pair, and no `reveal` query, the advantage of a Moderator in
linking the Clients of pair queries to their presentations is at most the sum of the simulation
advantages of `lrAdv false A` and `lrAdv true A`. Each makes at most the same number of queries as
`A` (`lrAdv true A` swaps `i` and `j` on `presentPair`). -/
theorem pCredAdv_le (P : ActPrivScheme w T) (rule : PairRule) (hrule : rule ≠ .individual)
    (k : ℕ) (A : PrivAdversary w T k) :
    pCredAdv P rule k A ≤
      actSimAdv P rule k (lrAdv false A) + actSimAdv P rule k (lrAdv true A) := by
  -- In the ideal world the two adversaries cannot be told apart, so the simulation advantage
  -- of `lrAdv true A` is its advantage against the ideal world of `lrAdv false A`.
  have hideal : Adv[privIdealExperiment P rule k (lrAdv false A),
      privRealExperiment P rule k (lrAdv true A)] =
        Adv[privRealExperiment P rule k (lrAdv true A),
          privIdealExperiment P rule k (lrAdv true A)] := by
    rw [eval_privIdealExperiment_lrAdv P rule hrule k A]
    exact Game.advantage_comm _ _
  -- Hop from the real world with the bit cleared to the ideal world, and from there to the
  -- real world with the bit set.
  unfold pCredAdv actSimAdv
  rw [eval_pCredExperiment, eval_pCredExperiment, ← hideal]
  exact advantage_triangle _ (privIdealExperiment P rule k (lrAdv false A)) _

omit [DecidableEq T.PK] [DecidableEq T.Ctx] in
/-- The adversaries of `pCredAdv_le` make as many queries as `A`. -/
theorem isQueryBounded_lrAdv (b : Bool) {A : PrivAdversary w T k} {n : ℕ}
    (hA : ∀ pp, (A pp).IsQueryBounded n) (pp : T.PP) : (lrAdv b A pp).IsQueryBounded n := by
  refine ProbOracleComp.IsQueryBounded.simulate (fun q => ?_) (hA pp)
  cases q with
  | presentPair i j chal s =>
    cases b
    · exact ProbOracleComp.IsQueryBounded.query _
    · exact ProbOracleComp.IsQueryBounded.query _
  | _ => exact ProbOracleComp.IsQueryBounded.query _

/-- `P_CRED` in one bound over an adversary class `Adm` closed under `lrAdv`: if every `B` in
`Adm` making at most `n` queries has simulation advantage at most `ε`, then every `A` in `Adm`
making at most `n` queries has advantage at most `2 * ε` in `P_CRED`. -/
theorem pCredAdv_le_two_mul_of_class (P : ActPrivScheme w T) (rule : PairRule)
    (hrule : rule ≠ .individual) (k n : ℕ) (Adm : PrivAdversary w T k → Prop)
    (hclosed : ∀ b B, Adm B → Adm (lrAdv b B)) (ε : ℝ≥0)
    (hsim : ∀ B, Adm B → (∀ pp, (B pp).IsQueryBounded n) → actSimAdv P rule k B ≤ ε)
    (A : PrivAdversary w T k) (hAdm : Adm A) (hA : ∀ pp, (A pp).IsQueryBounded n) :
    pCredAdv P rule k A ≤ 2 * ε :=
  calc pCredAdv P rule k A
      ≤ actSimAdv P rule k (lrAdv false A) + actSimAdv P rule k (lrAdv true A) :=
        pCredAdv_le P rule hrule k A
    _ ≤ ε + ε := add_le_add
        (hsim _ (hclosed false A hAdm) (isQueryBounded_lrAdv false hA))
        (hsim _ (hclosed true A hAdm) (isQueryBounded_lrAdv true hA))
    _ = 2 * ε := (two_mul ε).symm

/-- `P_CRED` in one bound (information-theoretic): if every computationally unbounded adversary
making at most `n` queries has simulation advantage at most `ε`, then every adversary making at
most `n` queries has advantage at most `2 * ε` in `P_CRED`. Because `hsim` quantifies over all
`PrivAdversary` programs without a complexity restriction, it holds with small `ε` only for
statistically private schemes; for computational schemes use `pCredAdv_le` or
`pCredAdv_le_two_mul_of_class`. -/
theorem pCredAdv_le_two_mul (P : ActPrivScheme w T) (rule : PairRule)
    (hrule : rule ≠ .individual) (k n : ℕ) (ε : ℝ≥0)
    (hsim : ∀ B : PrivAdversary w T k, (∀ pp, (B pp).IsQueryBounded n) → actSimAdv P rule k B ≤ ε)
    (A : PrivAdversary w T k) (hA : ∀ pp, (A pp).IsQueryBounded n) :
    pCredAdv P rule k A ≤ 2 * ε :=
  pCredAdv_le_two_mul_of_class P rule hrule k n (fun _ => True) (fun _ _ _ => trivial) ε
    (fun B _ => hsim B) A trivial hA

/-! ### The selective failure attack -/

/-- **The selective failure attack with spend `s` and refund `s`.** The Moderator issues a
Credential of balance `c` to Clients `0` and `1`, has them present together spending `s` each,
answers the first request for a replacement honestly with refund `s`, and withholds the second
update (`none`). It then asks Client `0` to present again spending `s`, and outputs whether Client
`0` still can. Taking `s = 1` (with `1 ≤ c.val`) covers deployments that forbid `s = 0`. -/
def selectiveFailureSpendAdv (S : ActScheme w T) (ctx : T.Ctx) (chal : T.Chal) (c : Balance w)
    (s k : ℕ) : PrivAdversary w T (k + 2) := fun pp => do
  let (pk, sk) ← ProbOracleComp.sample (S.keyGen pp)
  let some req₀ ← ProbOracleComp.query (PrivQuery.issue 0 pk ctx c) | pure false
  let some resp₀ ← ProbOracleComp.sample (S.issue pp sk ctx c req₀) | pure false
  let _ ← ProbOracleComp.query (PrivQuery.issueDone (w := w) 0 resp₀)
  let some req₁ ← ProbOracleComp.query (PrivQuery.issue 1 pk ctx c) | pure false
  let some resp₁ ← ProbOracleComp.sample (S.issue pp sk ctx c req₁) | pure false
  let _ ← ProbOracleComp.query (PrivQuery.issueDone (w := w) 1 resp₁)
  let some (pres, _) ← ProbOracleComp.query (PrivQuery.presentPair (w := w) 0 1 chal s)
    | pure false
  let upd ← ProbOracleComp.sample (S.update pp sk ctx pres s)
  let _ ← ProbOracleComp.query (PrivQuery.updatePair (w := w) (k := k + 2) upd none)
  let again ← ProbOracleComp.query (PrivQuery.present (w := w) (0 : Fin (k + 2)) chal s)
  pure again.isSome

/-- **The selective failure attack** at `s = 0, r = 0`: issues balance `c` to Clients `0` and `1`,
has them present together spending `0`, answers the first replacement honestly with refund `0`,
withholds the second update (`none`), and probes Client `0` with a `0`-credit presentation. See
`selectiveFailureSpendAdv` for positive spend amounts such as `s = 1`. -/
def selectiveFailureAdv (S : ActScheme w T) (ctx : T.Ctx) (chal : T.Chal) (c : Balance w)
    (k : ℕ) : PrivAdversary w T (k + 2) :=
  selectiveFailureSpendAdv S ctx chal c 0 k

omit [DecidableEq T.PK] [DecidableEq T.Ctx] in
/-- `selectiveFailureSpendAdv` makes at most seven queries. -/
theorem isQueryBounded_selectiveFailureSpendAdv (S : ActScheme w T) (ctx : T.Ctx) (chal : T.Chal)
    (c : Balance w) (s k : ℕ) (pp : T.PP) :
    (selectiveFailureSpendAdv S ctx chal c s k pp).IsQueryBounded 7 := by
  unfold selectiveFailureSpendAdv
  refine ProbOracleComp.isCostBounded_sample_bind fun _ => ?_
  refine ProbOracleComp.isCostBounded_query_bind (n := 6) fun r => ?_
  rcases r with _ | req₀
  · exact .pure false 6
  refine ProbOracleComp.isCostBounded_sample_bind fun r => ?_
  rcases r with _ | resp₀
  · exact .pure false 6
  refine ProbOracleComp.isCostBounded_query_bind (n := 5) fun _ => ?_
  refine ProbOracleComp.isCostBounded_query_bind (n := 4) fun r => ?_
  rcases r with _ | req₁
  · exact .pure false 4
  refine ProbOracleComp.isCostBounded_sample_bind fun r => ?_
  rcases r with _ | resp₁
  · exact .pure false 4
  refine ProbOracleComp.isCostBounded_query_bind (n := 3) fun _ => ?_
  refine ProbOracleComp.isCostBounded_query_bind (n := 2) fun r => ?_
  rcases r with _ | ⟨pres, _⟩
  · exact .pure false 2
  refine ProbOracleComp.isCostBounded_sample_bind fun _ => ?_
  refine ProbOracleComp.isCostBounded_query_bind (n := 1) fun _ => ?_
  refine ProbOracleComp.isCostBounded_query_bind (n := 0) fun _ => ?_
  exact .pure _ 0

omit [DecidableEq T.PK] [DecidableEq T.Ctx] in
/-- The selective failure attack makes at most seven queries. -/
theorem isQueryBounded_selectiveFailureAdv (S : ActScheme w T) (ctx : T.Ctx) (chal : T.Chal)
    (c : Balance w) (k : ℕ) (pp : T.PP) :
    (selectiveFailureAdv S ctx chal c k pp).IsQueryBounded 7 :=
  isQueryBounded_selectiveFailureSpendAdv S ctx chal c 0 k pp

/-! ### Honest steps of the real Clients -/

/-- A query to the real Clients behind the wrapper runs the wrapper's handler. -/
private theorem oracle_comap_lrHandler (S : ActScheme w T) (rule : PairRule) (pp : T.PP)
    (b : Bool) (q : PrivQuery w T k) :
    ((privRealGame S rule k pp).comap (lrHandler b)).oracle q =
      (lrHandler b q).runState (privRealOracle S rule pp) := rfl

/-- An idle Client that is asked to request a Credential sends a request and waits. -/
private theorem privRealOracle_issue_of_idle (S : ActScheme w T) (rule : PairRule) (pp : T.PP)
    {st st' : RealState w T k} {i : Fin k} {pk : T.PK} {ctx : T.Ctx} {c : Balance w}
    {r : Option T.IssueReq} (hi : st.clients i = .idle)
    (h : (r, st') ∈
      (ProbComp.eval ((privRealOracle S rule pp (.issue i pk ctx c)).run st)).support) :
    ∃ ist req, (ist, req) ∈ (ProbComp.eval (S.issueReq pp pk ctx c)).support ∧ r = some req ∧
      st' = { st with clients := Function.update st.clients i (.issuing pk ctx c ist) } := by
  simp only [privRealOracle, StateT.run, hi] at h
  supp_cases h with ⟨⟨ist, req⟩, hreq, rfl, rfl⟩
  exact ⟨ist, req, hreq, rfl, rfl⟩

/-- A waiting Client that receives an honest issuance response holds the Credential. -/
private theorem privRealOracle_issueDone_of_issuing (S : ActScheme w T) (rule : PairRule)
    (pp : T.PP) {st st' : RealState w T k} {i : Fin k} {pk : T.PK} {ctx : T.Ctx} {c : Balance w}
    {ist : T.IssueState} {resp : T.IssueResp} {cred : T.Cred} {r : Bool}
    (hi : st.clients i = .issuing pk ctx c ist)
    (hfin : S.finalizeIssue pp pk ctx c ist resp = some cred) (hbal : S.balance cred = c)
    (h : (r, st') ∈
      (ProbComp.eval ((privRealOracle S rule pp (.issueDone i resp)).run st)).support) :
    st' = { st with clients := Function.update st.clients i (.live pk ctx cred) } := by
  simp only [privRealOracle, StateT.run, hi, hfin, hbal, ite_true] at h
  supp_cases h with ⟨-, rfl⟩
  rfl

/-- Two distinct Clients that hold valid Credentials under the same key and context answer a
pair query within their balances, and wait for the update of the pair. -/
private theorem privRealOracle_presentPair_of_live {S : ActScheme w T}
    {Valid : T.PP → T.PK → T.SK → T.Ctx → T.Cred → Prop} (hS : S.Correct Valid)
    {rule : PairRule} (hrule : rule ≠ .retire) {pp : T.PP} {st st' : RealState w T k}
    {i j : Fin k} {pk : T.PK} {sk : T.SK} {ctx : T.Ctx} {cred cred' : T.Cred} {chal : T.Chal}
    {s : ℕ} {r : Option (T.Pres × T.Pres)} (hp : st.pair = none)
    (hi : st.clients i = .live pk ctx cred) (hj : st.clients j = .live pk ctx cred')
    (hij : i ≠ j) (hv : Valid pp pk sk ctx cred) (hv' : Valid pp pk sk ctx cred')
    (hs : s ≤ (S.balance cred).val) (hs' : s ≤ (S.balance cred').val)
    (h : (r, st') ∈
      (ProbComp.eval ((privRealOracle S rule pp (.presentPair i j chal s)).run st)).support) :
    ∃ ps pres ps' pres',
      some (ps, pres) ∈ (ProbComp.eval (S.present pp pk ctx chal cred s)).support ∧
      some (ps', pres') ∈ (ProbComp.eval (S.present pp pk ctx chal cred' s)).support ∧
      r = some (pres, pres') ∧
      st' = ⟨Function.update (Function.update st.clients i (.paired pk ctx ps)) j
        (.paired pk ctx ps'), some (i, j)⟩ := by
  simp only [privRealOracle, StateT.run, hp, hi, hj] at h
  rw [ite_eq_left ⟨hij, trivial, trivial, hs, hs'⟩] at h
  supp_cases h with ⟨o, ho, o', ho', h⟩
  obtain ⟨ps, pres, rfl, -⟩ := hS.present hv hs ho
  obtain ⟨ps', pres', rfl, -⟩ := hS.present hv' hs' ho'
  simp only [hrule, ite_false] at h
  supp_cases h with ⟨rfl, rfl⟩
  exact ⟨ps, pres, ps', pres', ho, ho', rfl, rfl⟩

/-- Under the individual rule each Client of the pending pair finalizes its own update. -/
private theorem privRealOracle_updatePair_of_paired (S : ActScheme w T) (pp : T.PP)
    {st st' : RealState w T k} {a b : Fin k} {pk pk' : T.PK} {ctx ctx' : T.Ctx}
    {ps ps' : T.PresState} {u₁ u₂ : Option T.Upd} {r : Bool} (hp : st.pair = some (a, b))
    (ha : st.clients a = .paired pk ctx ps) (hb : st.clients b = .paired pk' ctx' ps')
    (h : (r, st') ∈ (ProbComp.eval
      ((privRealOracle S .individual pp (.updatePair u₁ u₂)).run st)).support) :
    st' = ⟨Function.update (Function.update st.clients a (realFinalize S pp pk ctx ps u₁)) b
      (realFinalize S pp pk' ctx' ps' u₂), none⟩ := by
  simp only [privRealOracle, StateT.run, hp, ha, hb, ite_true] at h
  supp_cases h with ⟨-, rfl⟩
  rfl

/-- A Client that holds a valid Credential presents within its balance. -/
private theorem privRealOracle_present_of_live {S : ActScheme w T}
    {Valid : T.PP → T.PK → T.SK → T.Ctx → T.Cred → Prop} (hS : S.Correct Valid)
    {rule : PairRule} {pp : T.PP} {st st' : RealState w T k} {i : Fin k} {pk : T.PK} {sk : T.SK}
    {ctx : T.Ctx} {cred : T.Cred} {chal : T.Chal} {s : ℕ} {r : Option T.Pres}
    (hi : st.clients i = .live pk ctx cred) (hv : Valid pp pk sk ctx cred)
    (hs : s ≤ (S.balance cred).val)
    (h : (r, st') ∈
      (ProbComp.eval ((privRealOracle S rule pp (.present i chal s)).run st)).support) :
    r.isSome = true := by
  simp only [privRealOracle, StateT.run, hi] at h
  rw [ite_eq_left hs] at h
  supp_cases h with ⟨o, ho, h⟩
  obtain ⟨ps, pres, rfl, -⟩ := hS.present hv hs ho
  supp_cases h with ⟨rfl, -⟩
  rfl

/-- A Client that holds nothing does not present. -/
private theorem privRealOracle_present_of_idle (S : ActScheme w T) (rule : PairRule) (pp : T.PP)
    {st st' : RealState w T k} {i : Fin k} {chal : T.Chal} {s : ℕ} {r : Option T.Pres}
    (hi : st.clients i = .idle)
    (h : (r, st') ∈
      (ProbComp.eval ((privRealOracle S rule pp (.present i chal s)).run st)).support) :
    r = none := by
  simp only [privRealOracle, StateT.run, hi] at h
  supp_cases h with ⟨rfl, -⟩
  rfl

/-- Against a correct scheme, the selective failure attack with spend `amt ≤ c.val` outputs the
negation of the hidden bit on every run. -/
private theorem selectiveFailureSpendAdv_output {S : ActScheme w T}
    {Valid : T.PP → T.PK → T.SK → T.Ctx → T.Cred → Prop} (hS : S.Correct Valid) (ctx : T.Ctx)
    (chal : T.Chal) (c : Balance w) (amt : ℕ) (hamt : amt ≤ c.val) (k : ℕ) {pp : T.PP}
    (hpp : pp ∈ (ProbComp.eval S.setup).support) (b : Bool) :
    ∀ z ∈ (ProbComp.eval (((selectiveFailureSpendAdv S ctx chal c amt k pp).runState
        ((privRealGame S .individual (k + 2) pp).comap (lrHandler b)).oracle).run
          ⟨fun _ => .idle, none⟩)).support, z.1 = !b := by
  have h01 : (0 : Fin (k + 2)) ≠ 1 := Fin.zero_ne_one
  have h10 : (1 : Fin (k + 2)) ≠ 0 := h01.symm
  unfold selectiveFailureSpendAdv
  -- The Moderator generates its key.
  refine forall_mem_support_runState_bind fun ks s h => ?_
  obtain ⟨hks, rfl⟩ := mem_support_runState_sample h
  obtain ⟨pk, sk⟩ := ks
  -- Client `0` requests a Credential and receives an honest response.
  refine forall_mem_support_runState_bind fun r s h => ?_
  simp only [ProbOracleComp.runState_query, oracle_comap_lrHandler, lrHandler] at h
  obtain ⟨ist₀, req₀, hreq₀, rfl, rfl⟩ := privRealOracle_issue_of_idle S _ pp rfl h
  dsimp only
  refine forall_mem_support_runState_bind fun o s h => ?_
  obtain ⟨ho, rfl⟩ := mem_support_runState_sample h
  obtain ⟨resp₀, cred₀, rfl, hfin₀, hv₀, hbal₀⟩ := hS.issue hpp hks hreq₀ ho
  dsimp only
  refine forall_mem_support_runState_bind fun r s h => ?_
  simp only [ProbOracleComp.runState_query, oracle_comap_lrHandler, lrHandler] at h
  have hs := privRealOracle_issueDone_of_issuing S _ pp (by simp) hfin₀ hbal₀ h
  subst hs
  -- Client `1` requests a Credential and receives an honest response.
  refine forall_mem_support_runState_bind fun r s h => ?_
  simp only [ProbOracleComp.runState_query, oracle_comap_lrHandler, lrHandler] at h
  obtain ⟨ist₁, req₁, hreq₁, rfl, rfl⟩ := privRealOracle_issue_of_idle S _ pp (by simp [h10]) h
  dsimp only
  refine forall_mem_support_runState_bind fun o s h => ?_
  obtain ⟨ho, rfl⟩ := mem_support_runState_sample h
  obtain ⟨resp₁, cred₁, rfl, hfin₁, hv₁, hbal₁⟩ := hS.issue hpp hks hreq₁ ho
  dsimp only
  refine forall_mem_support_runState_bind fun r s h => ?_
  simp only [ProbOracleComp.runState_query, oracle_comap_lrHandler, lrHandler] at h
  have hs := privRealOracle_issueDone_of_issuing S _ pp (by simp) hfin₁ hbal₁ h
  subst hs
  -- The two Clients present together, in the order the hidden bit decides.
  refine forall_mem_support_runState_bind fun r s h => ?_
  simp only [ProbOracleComp.runState_query, oracle_comap_lrHandler, lrHandler] at h
  cases b with
  | false =>
    simp only [Bool.false_eq_true, ite_false, ProbOracleComp.runState_query] at h
    obtain ⟨ps₀, pres₀, ps₁, pres₁, hpres₀, -, rfl, rfl⟩ :=
      privRealOracle_presentPair_of_live hS (by decide) rfl (by simp [h01]) (by simp) h01 hv₀ hv₁
        (hbal₀ ▸ hamt) (hbal₁ ▸ hamt) h
    dsimp only
    -- The Moderator answers the first request, which is that of Client `0`.
    refine forall_mem_support_runState_bind fun o s h => ?_
    obtain ⟨ho, rfl⟩ := mem_support_runState_sample h
    have hupd : (S.balance cred₀).update amt amt = some c := by
      rw [hbal₀, Balance.update_eq_some_iff]
      exact ⟨hamt, by rw [Nat.sub_add_cancel hamt]; exact c.isLt, (Nat.sub_add_cancel hamt).symm⟩
    obtain ⟨u, cred', rfl, -, hfin', hv', hbal'⟩ :=
      hS.update hv₀ hpres₀ hupd ho
    refine forall_mem_support_runState_bind fun r s h => ?_
    simp only [ProbOracleComp.runState_query, oracle_comap_lrHandler, lrHandler] at h
    have hs := privRealOracle_updatePair_of_paired S pp (a := 0) (b := 1) (pk := pk) (ctx := ctx)
      (ps := ps₀) (pk' := pk) (ctx' := ctx) (ps' := ps₁) rfl (by simp [h01]) (by simp) h
    subst hs
    -- Client `0` holds the replacement and presents again.
    refine forall_mem_support_runState_bind fun r s h => ?_
    simp only [ProbOracleComp.runState_query, oracle_comap_lrHandler, lrHandler] at h
    have hr := privRealOracle_present_of_live hS (cred := cred')
      (by simp [h01, realFinalize, hfin']) hv' (hbal' ▸ hamt) h
    intro z hz
    rw [mem_support_runState_pure hz, hr]
    rfl
  | true =>
    simp only [ite_true, ProbOracleComp.runState_query] at h
    obtain ⟨ps₁, pres₁, ps₀, pres₀, -, -, rfl, rfl⟩ :=
      privRealOracle_presentPair_of_live hS (by decide) rfl (by simp) (by simp [h01]) h10 hv₁ hv₀
        (hbal₁ ▸ hamt) (hbal₀ ▸ hamt) h
    dsimp only
    -- The Moderator answers the first request, which is that of Client `1`.
    refine forall_mem_support_runState_bind fun o s h => ?_
    obtain ⟨-, rfl⟩ := mem_support_runState_sample h
    refine forall_mem_support_runState_bind fun r s h => ?_
    simp only [ProbOracleComp.runState_query, oracle_comap_lrHandler, lrHandler] at h
    have hs := privRealOracle_updatePair_of_paired S pp (a := 1) (b := 0) (pk := pk) (ctx := ctx)
      (ps := ps₁) (pk' := pk) (ctx' := ctx) (ps' := ps₀) rfl (by simp) (by simp) h
    subst hs
    -- Client `0` received no update, holds nothing and cannot present.
    refine forall_mem_support_runState_bind fun r s h => ?_
    simp only [ProbOracleComp.runState_query, oracle_comap_lrHandler, lrHandler] at h
    have hr := privRealOracle_present_of_idle S _ pp (by simp [realFinalize]) h
    intro z hz
    rw [mem_support_runState_pure hz, hr]
    rfl

/-- **Selective failure links with certainty for any spend `s ≤ c.val`.** Under
`PairRule.individual` (where each Client accepts or rejects its own update, unlike
`PairRule.joint` and `PairRule.retire`), against every correct scheme, `selectiveFailureSpendAdv`
(spending `s`, refunding `s` on the first presentation, and withholding the second update as
`none`) distinguishes the two values of the hidden bit with advantage one. -/
theorem selective_failure_links_spend (P : ActPrivScheme w T)
    {Valid : T.PP → T.PK → T.SK → T.Ctx → T.Cred → Prop} (hP : P.toActScheme.Correct Valid)
    (ctx : T.Ctx) (chal : T.Chal) (c : Balance w) (s : ℕ) (hs : s ≤ c.val) (k : ℕ) :
    pCredAdv P .individual (k + 2)
      (selectiveFailureSpendAdv P.toActScheme ctx chal c s k) = 1 := by
  -- With hidden bit `b`, every run of the game outputs the negation of `b`.
  have hout (b : Bool) : ∀ o ∈ (ProbComp.eval (pCredExperiment P .individual (k + 2) b
      (selectiveFailureSpendAdv P.toActScheme ctx chal c s k))).support, o = !b := by
    intro o ho
    unfold pCredExperiment OracleGame.run at ho
    supp_cases ho with ⟨pp, hpp, ps, hps, z, hz, rfl⟩
    simp only [OracleGame.init_comap, privRealGame, ProbComp.eval_pure,
      PMF.mem_support_pure_iff] at hps
    subst hps
    exact selectiveFailureSpendAdv_output hP ctx chal c s hs k hpp b z hz
  rw [← NNReal.coe_inj, NNReal.coe_one, pCredAdv, MoleSpec.coe_advantage,
    pr_eq_one_of_forall_mem_support (hout false), pr_eq_zero_of_forall_mem_support (hout true),
    sub_zero, abs_one]

/-- **Selective failure links with certainty (`s = 0, r = 0`).** Under `PairRule.individual`
(unlike `PairRule.joint` and `PairRule.retire`), against every correct scheme,
`selectiveFailureAdv` (using `s = 0, r = 0` and withholding the second update as `none`)
distinguishes the two values of the hidden bit with advantage one. -/
theorem selective_failure_links (P : ActPrivScheme w T)
    {Valid : T.PP → T.PK → T.SK → T.Ctx → T.Cred → Prop} (hP : P.toActScheme.Correct Valid)
    (ctx : T.Ctx) (chal : T.Chal) (c : Balance w) (k : ℕ) :
    pCredAdv P .individual (k + 2) (selectiveFailureAdv P.toActScheme ctx chal c k) = 1 :=
  selective_failure_links_spend P hP ctx chal c 0 (Nat.zero_le _) k

/-! ### Selective failure via a malformed update response, and missing issuer-key check -/

/-- **Selective failure with an explicit malformed update response.** Like
`selectiveFailureSpendAdv`, except instead of withholding the second update as `none`, the
malicious Moderator delivers `some badUpd` sampled from `bad pp pk sk pres₁` (which fails
`finalizeUpdate`). -/
def selectiveFailureInvalidAdv (S : ActScheme w T) (ctx : T.Ctx) (chal : T.Chal) (c : Balance w)
    (s : ℕ) (bad : T.PP → T.PK → T.SK → T.Pres → ProbComp T.Upd) (k : ℕ) :
    PrivAdversary w T (k + 2) := fun pp => do
  let (pk, sk) ← ProbOracleComp.sample (S.keyGen pp)
  let some req₀ ← ProbOracleComp.query (PrivQuery.issue 0 pk ctx c) | pure false
  let some resp₀ ← ProbOracleComp.sample (S.issue pp sk ctx c req₀) | pure false
  let _ ← ProbOracleComp.query (PrivQuery.issueDone (w := w) 0 resp₀)
  let some req₁ ← ProbOracleComp.query (PrivQuery.issue 1 pk ctx c) | pure false
  let some resp₁ ← ProbOracleComp.sample (S.issue pp sk ctx c req₁) | pure false
  let _ ← ProbOracleComp.query (PrivQuery.issueDone (w := w) 1 resp₁)
  let some (pres₀, pres₁) ← ProbOracleComp.query (PrivQuery.presentPair (w := w) 0 1 chal s)
    | pure false
  let upd ← ProbOracleComp.sample (S.update pp sk ctx pres₀ s)
  let badUpd ← ProbOracleComp.sample (bad pp pk sk pres₁)
  let _ ← ProbOracleComp.query (PrivQuery.updatePair (w := w) (k := k + 2) upd (some badUpd))
  let again ← ProbOracleComp.query (PrivQuery.present (w := w) (0 : Fin (k + 2)) chal s)
  pure again.isSome

omit [DecidableEq T.PK] [DecidableEq T.Ctx] in
/-- `selectiveFailureInvalidAdv` makes at most seven queries. -/
theorem isQueryBounded_selectiveFailureInvalidAdv (S : ActScheme w T) (ctx : T.Ctx) (chal : T.Chal)
    (c : Balance w) (s : ℕ) (bad : T.PP → T.PK → T.SK → T.Pres → ProbComp T.Upd) (k : ℕ)
    (pp : T.PP) :
    (selectiveFailureInvalidAdv S ctx chal c s bad k pp).IsQueryBounded 7 := by
  unfold selectiveFailureInvalidAdv
  refine ProbOracleComp.isCostBounded_sample_bind fun _ => ?_
  refine ProbOracleComp.isCostBounded_query_bind (n := 6) fun r => ?_
  rcases r with _ | _
  · exact .pure false 6
  refine ProbOracleComp.isCostBounded_sample_bind fun r => ?_
  rcases r with _ | _
  · exact .pure false 6
  refine ProbOracleComp.isCostBounded_query_bind (n := 5) fun _ => ?_
  refine ProbOracleComp.isCostBounded_query_bind (n := 4) fun r => ?_
  rcases r with _ | _
  · exact .pure false 4
  refine ProbOracleComp.isCostBounded_sample_bind fun r => ?_
  rcases r with _ | _
  · exact .pure false 4
  refine ProbOracleComp.isCostBounded_query_bind (n := 3) fun _ => ?_
  refine ProbOracleComp.isCostBounded_query_bind (n := 2) fun r => ?_
  rcases r with _ | ⟨_, _⟩
  · exact .pure false 2
  refine ProbOracleComp.isCostBounded_sample_bind fun _ => ?_
  refine ProbOracleComp.isCostBounded_sample_bind fun _ => ?_
  refine ProbOracleComp.isCostBounded_query_bind (n := 1) fun _ => ?_
  refine ProbOracleComp.isCostBounded_query_bind (n := 0) fun _ => ?_
  exact .pure _ 0

private theorem selectiveFailureInvalidAdv_output {S : ActScheme w T}
    {Valid : T.PP → T.PK → T.SK → T.Ctx → T.Cred → Prop} (hS : S.Correct Valid) (ctx : T.Ctx)
    (chal : T.Chal) (c : Balance w) (amt : ℕ) (hamt : amt ≤ c.val)
    (bad : T.PP → T.PK → T.SK → T.Pres → ProbComp T.Upd)
    (hbad : ∀ pp ∈ (ProbComp.eval S.setup).support, ∀ pk sk,
      (pk, sk) ∈ (ProbComp.eval (S.keyGen pp)).support →
      ∀ cred, Valid pp pk sk ctx cred → ∀ ps pres,
      some (ps, pres) ∈ (ProbComp.eval (S.present pp pk ctx chal cred amt)).support →
      ∀ u ∈ (ProbComp.eval (bad pp pk sk pres)).support,
      S.finalizeUpdate pp pk ctx ps u = none)
    (k : ℕ) {pp : T.PP} (hpp : pp ∈ (ProbComp.eval S.setup).support) (b : Bool) :
    ∀ z ∈ (ProbComp.eval (((selectiveFailureInvalidAdv S ctx chal c amt bad k pp).runState
        ((privRealGame S .individual (k + 2) pp).comap (lrHandler b)).oracle).run
          ⟨fun _ => .idle, none⟩)).support, z.1 = !b := by
  have h01 : (0 : Fin (k + 2)) ≠ 1 := Fin.zero_ne_one
  have h10 : (1 : Fin (k + 2)) ≠ 0 := h01.symm
  unfold selectiveFailureInvalidAdv
  refine forall_mem_support_runState_bind fun ks s h => ?_
  obtain ⟨hks, rfl⟩ := mem_support_runState_sample h
  obtain ⟨pk, sk⟩ := ks
  refine forall_mem_support_runState_bind fun r s h => ?_
  simp only [ProbOracleComp.runState_query, oracle_comap_lrHandler, lrHandler] at h
  obtain ⟨ist₀, req₀, hreq₀, rfl, rfl⟩ := privRealOracle_issue_of_idle S _ pp rfl h
  dsimp only
  refine forall_mem_support_runState_bind fun o s h => ?_
  obtain ⟨ho, rfl⟩ := mem_support_runState_sample h
  obtain ⟨resp₀, cred₀, rfl, hfin₀, hv₀, hbal₀⟩ := hS.issue hpp hks hreq₀ ho
  dsimp only
  refine forall_mem_support_runState_bind fun r s h => ?_
  simp only [ProbOracleComp.runState_query, oracle_comap_lrHandler, lrHandler] at h
  have hs := privRealOracle_issueDone_of_issuing S _ pp (by simp) hfin₀ hbal₀ h
  subst hs
  refine forall_mem_support_runState_bind fun r s h => ?_
  simp only [ProbOracleComp.runState_query, oracle_comap_lrHandler, lrHandler] at h
  obtain ⟨ist₁, req₁, hreq₁, rfl, rfl⟩ := privRealOracle_issue_of_idle S _ pp (by simp [h10]) h
  dsimp only
  refine forall_mem_support_runState_bind fun o s h => ?_
  obtain ⟨ho, rfl⟩ := mem_support_runState_sample h
  obtain ⟨resp₁, cred₁, rfl, hfin₁, hv₁, hbal₁⟩ := hS.issue hpp hks hreq₁ ho
  dsimp only
  refine forall_mem_support_runState_bind fun r s h => ?_
  simp only [ProbOracleComp.runState_query, oracle_comap_lrHandler, lrHandler] at h
  have hs := privRealOracle_issueDone_of_issuing S _ pp (by simp) hfin₁ hbal₁ h
  subst hs
  refine forall_mem_support_runState_bind fun r s h => ?_
  simp only [ProbOracleComp.runState_query, oracle_comap_lrHandler, lrHandler] at h
  cases b with
  | false =>
    simp only [Bool.false_eq_true, ite_false, ProbOracleComp.runState_query] at h
    obtain ⟨ps₀, pres₀, ps₁, pres₁, hpres₀, -, rfl, rfl⟩ :=
      privRealOracle_presentPair_of_live hS (by decide) rfl (by simp [h01]) (by simp) h01 hv₀ hv₁
        (hbal₀ ▸ hamt) (hbal₁ ▸ hamt) h
    dsimp only
    refine forall_mem_support_runState_bind fun o s h => ?_
    obtain ⟨ho, rfl⟩ := mem_support_runState_sample h
    have hupd : (S.balance cred₀).update amt amt = some c := by
      rw [hbal₀, Balance.update_eq_some_iff]
      exact ⟨hamt, by rw [Nat.sub_add_cancel hamt]; exact c.isLt, (Nat.sub_add_cancel hamt).symm⟩
    obtain ⟨u, cred', rfl, -, hfin', hv', hbal'⟩ := hS.update hv₀ hpres₀ hupd ho
    refine forall_mem_support_runState_bind fun bu s h => ?_
    obtain ⟨-, rfl⟩ := mem_support_runState_sample h
    refine forall_mem_support_runState_bind fun r s h => ?_
    simp only [ProbOracleComp.runState_query, oracle_comap_lrHandler, lrHandler] at h
    have hs := privRealOracle_updatePair_of_paired S pp (a := 0) (b := 1) (pk := pk) (ctx := ctx)
      (ps := ps₀) (pk' := pk) (ctx' := ctx) (ps' := ps₁) rfl (by simp [h01]) (by simp) h
    subst hs
    refine forall_mem_support_runState_bind fun r s h => ?_
    simp only [ProbOracleComp.runState_query, oracle_comap_lrHandler, lrHandler] at h
    have hr := privRealOracle_present_of_live hS (cred := cred')
      (by simp [h01, realFinalize, hfin']) hv' (hbal' ▸ hamt) h
    intro z hz
    rw [mem_support_runState_pure hz, hr]
    rfl
  | true =>
    simp only [ite_true, ProbOracleComp.runState_query] at h
    obtain ⟨ps₁, pres₁, ps₀, pres₀, -, hpres₀, rfl, rfl⟩ :=
      privRealOracle_presentPair_of_live hS (by decide) rfl (by simp) (by simp [h01]) h10 hv₁ hv₀
        (hbal₁ ▸ hamt) (hbal₀ ▸ hamt) h
    dsimp only
    refine forall_mem_support_runState_bind fun o s h => ?_
    obtain ⟨-, rfl⟩ := mem_support_runState_sample h
    refine forall_mem_support_runState_bind fun bu s h => ?_
    obtain ⟨hbu, rfl⟩ := mem_support_runState_sample h
    have hfail := hbad pp hpp pk sk hks cred₀ hv₀ ps₀ pres₀ hpres₀ bu hbu
    refine forall_mem_support_runState_bind fun r s h => ?_
    simp only [ProbOracleComp.runState_query, oracle_comap_lrHandler, lrHandler] at h
    have hs := privRealOracle_updatePair_of_paired S pp (a := 1) (b := 0) (pk := pk) (ctx := ctx)
      (ps := ps₁) (pk' := pk) (ctx' := ctx) (ps' := ps₀) rfl (by simp) (by simp) h
    subst hs
    refine forall_mem_support_runState_bind fun r s h => ?_
    simp only [ProbOracleComp.runState_query, oracle_comap_lrHandler, lrHandler] at h
    have hr := privRealOracle_present_of_idle S _ pp (by simp [realFinalize, hfail]) h
    intro z hz
    rw [mem_support_runState_pure hz, hr]
    rfl

/-- **Selective failure via a malformed update links with certainty.** Under `PairRule.individual`,
for any spend `s ≤ c.val` and any sampler `bad` whose outputs fail `finalizeUpdate`, returning
`some badUpd` to the second presentation (rather than withholding it as `none`) distinguishes the
hidden bit with advantage one. -/
theorem selective_failure_links_invalid (P : ActPrivScheme w T)
    {Valid : T.PP → T.PK → T.SK → T.Ctx → T.Cred → Prop} (hP : P.toActScheme.Correct Valid)
    (ctx : T.Ctx) (chal : T.Chal) (c : Balance w) (s : ℕ) (hs : s ≤ c.val)
    (bad : T.PP → T.PK → T.SK → T.Pres → ProbComp T.Upd)
    (hbad : ∀ pp ∈ (ProbComp.eval P.setup).support, ∀ pk sk,
      (pk, sk) ∈ (ProbComp.eval (P.keyGen pp)).support →
      ∀ cred, Valid pp pk sk ctx cred → ∀ ps pres,
      some (ps, pres) ∈ (ProbComp.eval (P.present pp pk ctx chal cred s)).support →
      ∀ u ∈ (ProbComp.eval (bad pp pk sk pres)).support,
      P.finalizeUpdate pp pk ctx ps u = none) (k : ℕ) :
    pCredAdv P .individual (k + 2)
      (selectiveFailureInvalidAdv P.toActScheme ctx chal c s bad k) = 1 := by
  have hout (b : Bool) : ∀ o ∈ (ProbComp.eval (pCredExperiment P .individual (k + 2) b
      (selectiveFailureInvalidAdv P.toActScheme ctx chal c s bad k))).support, o = !b := by
    intro o ho
    unfold pCredExperiment OracleGame.run at ho
    supp_cases ho with ⟨pp, hpp, ps, hps, z, hz, rfl⟩
    simp only [OracleGame.init_comap, privRealGame, ProbComp.eval_pure,
      PMF.mem_support_pure_iff] at hps
    subst hps
    exact selectiveFailureInvalidAdv_output hP ctx chal c s hs bad hbad k hpp b z hz
  rw [← NNReal.coe_inj, NNReal.coe_one, pCredAdv, MoleSpec.coe_advantage,
    pr_eq_one_of_forall_mem_support (hout false), pr_eq_zero_of_forall_mem_support (hout true),
    sub_zero, abs_one]

/-- **Missing issuer-key-check (tagged-issuance) attack on `P_CRED`.** A 5-query adversary that
issues Client `0` an honest response under `(pk, sk)` and Client `1` a tagged/alternate-key
response `altResp pp pk sk req₁` (both under the same claimed `pk` and `ctx`), calls `presentPair`
once, and applies `test` to the first returned presentation. When a Client omits the `pk`
signature check at issuance and presentation, this succeeds under **every** `PairRule` (including
`.retire` and `.joint`), without any update query. -/
def noKeyCheckAdv (S : ActScheme w T) (ctx : T.Ctx) (chal : T.Chal) (c : Balance w) (s : ℕ)
    (altResp : T.PP → T.PK → T.SK → T.IssueReq → ProbComp T.IssueResp)
    (test : T.PP → T.PK → T.SK → T.Pres → Bool) (k : ℕ) :
    PrivAdversary w T (k + 2) := fun pp => do
  let (pk, sk) ← ProbOracleComp.sample (S.keyGen pp)
  let some req₀ ← ProbOracleComp.query (PrivQuery.issue 0 pk ctx c) | pure false
  let some resp₀ ← ProbOracleComp.sample (S.issue pp sk ctx c req₀) | pure false
  let _ ← ProbOracleComp.query (PrivQuery.issueDone (w := w) 0 resp₀)
  let some req₁ ← ProbOracleComp.query (PrivQuery.issue 1 pk ctx c) | pure false
  let resp₁ ← ProbOracleComp.sample (altResp pp pk sk req₁)
  let _ ← ProbOracleComp.query (PrivQuery.issueDone (w := w) 1 resp₁)
  let some (pres₀, _) ← ProbOracleComp.query (PrivQuery.presentPair (w := w) 0 1 chal s)
    | pure false
  pure (test pp pk sk pres₀)

omit [DecidableEq T.PK] [DecidableEq T.Ctx] in
/-- `noKeyCheckAdv` makes at most five queries. -/
theorem isQueryBounded_noKeyCheckAdv (S : ActScheme w T) (ctx : T.Ctx) (chal : T.Chal)
    (c : Balance w) (s : ℕ) (altResp : T.PP → T.PK → T.SK → T.IssueReq → ProbComp T.IssueResp)
    (test : T.PP → T.PK → T.SK → T.Pres → Bool) (k : ℕ) (pp : T.PP) :
    (noKeyCheckAdv S ctx chal c s altResp test k pp).IsQueryBounded 5 := by
  unfold noKeyCheckAdv
  refine ProbOracleComp.isCostBounded_sample_bind fun _ => ?_
  refine ProbOracleComp.isCostBounded_query_bind (n := 4) fun r => ?_
  rcases r with _ | _
  · exact .pure false 4
  refine ProbOracleComp.isCostBounded_sample_bind fun r => ?_
  rcases r with _ | _
  · exact .pure false 4
  refine ProbOracleComp.isCostBounded_query_bind (n := 3) fun _ => ?_
  refine ProbOracleComp.isCostBounded_query_bind (n := 2) fun r => ?_
  rcases r with _ | _
  · exact .pure false 2
  refine ProbOracleComp.isCostBounded_sample_bind fun _ => ?_
  refine ProbOracleComp.isCostBounded_query_bind (n := 1) fun _ => ?_
  refine ProbOracleComp.isCostBounded_query_bind (n := 0) fun r => ?_
  rcases r with _ | ⟨_, _⟩ <;> exact .pure _ 0

private theorem privRealOracle_presentPair_reply {S : ActScheme w T} {rule : PairRule}
    {pp : T.PP} {st st' : RealState w T k} {i j : Fin k} {pk : T.PK} {ctx : T.Ctx}
    {cred cred' : T.Cred} {chal : T.Chal} {s : ℕ} {r : Option (T.Pres × T.Pres)}
    (hp : st.pair = none) (hi : st.clients i = .live pk ctx cred)
    (hj : st.clients j = .live pk ctx cred') (hij : i ≠ j)
    (hs : s ≤ (S.balance cred).val) (hs' : s ≤ (S.balance cred').val)
    (ho₁ : ∀ op ∈ (ProbComp.eval (S.present pp pk ctx chal cred s)).support,
      ∃ ps pres, op = some (ps, pres))
    (ho₂ : ∀ op ∈ (ProbComp.eval (S.present pp pk ctx chal cred' s)).support,
      ∃ ps pres, op = some (ps, pres))
    (h : (r, st') ∈
      (ProbComp.eval ((privRealOracle S rule pp (.presentPair i j chal s)).run st)).support) :
    ∃ ps pres ps' pres',
      some (ps, pres) ∈ (ProbComp.eval (S.present pp pk ctx chal cred s)).support ∧
      some (ps', pres') ∈ (ProbComp.eval (S.present pp pk ctx chal cred' s)).support ∧
      r = some (pres, pres') := by
  simp only [privRealOracle, StateT.run, hp, hi, hj] at h
  rw [ite_eq_left ⟨hij, trivial, trivial, hs, hs'⟩] at h
  supp_cases h with ⟨o, ho, o', ho', h⟩
  obtain ⟨ps, pres, rfl⟩ := ho₁ o ho
  obtain ⟨ps', pres', rfl⟩ := ho₂ o' ho'
  split_ifs at h <;> supp_cases h with ⟨rfl, -⟩ <;> exact ⟨ps, pres, ps', pres', ho, ho', rfl⟩

/-- **Accepting an alternate-key (tagged) issuance response breaks `P_CRED` under every
`PairRule`.** Whenever honest issuance produces presentations passing `test` while `altResp` is
accepted by `finalizeIssue` and produces presentations failing `test`, `noKeyCheckAdv` achieves
`pCredAdv = 1` for every `rule : PairRule` (including `.retire` and `.joint`). -/
theorem noKeyCheck_links (P : ActPrivScheme w T) (rule : PairRule) (ctx : T.Ctx) (chal : T.Chal)
    (c : Balance w) (s : ℕ) (hs : s ≤ c.val)
    (altResp : T.PP → T.PK → T.SK → T.IssueReq → ProbComp T.IssueResp)
    (test : T.PP → T.PK → T.SK → T.Pres → Bool)
    (h₀ : ∀ pp ∈ (ProbComp.eval P.setup).support, ∀ pk sk,
      (pk, sk) ∈ (ProbComp.eval (P.keyGen pp)).support →
      ∀ ist req, (ist, req) ∈ (ProbComp.eval (P.issueReq pp pk ctx c)).support →
      ∀ o ∈ (ProbComp.eval (P.issue pp sk ctx c req)).support,
      ∃ resp cred, o = some resp ∧ P.finalizeIssue pp pk ctx c ist resp = some cred ∧
        P.balance cred = c ∧
        ∀ op ∈ (ProbComp.eval (P.present pp pk ctx chal cred s)).support,
          ∃ ps pres, op = some (ps, pres) ∧ test pp pk sk pres = true)
    (h₁ : ∀ pp ∈ (ProbComp.eval P.setup).support, ∀ pk sk,
      (pk, sk) ∈ (ProbComp.eval (P.keyGen pp)).support →
      ∀ ist req, (ist, req) ∈ (ProbComp.eval (P.issueReq pp pk ctx c)).support →
      ∀ resp ∈ (ProbComp.eval (altResp pp pk sk req)).support,
      ∃ cred, P.finalizeIssue pp pk ctx c ist resp = some cred ∧ P.balance cred = c ∧
        ∀ op ∈ (ProbComp.eval (P.present pp pk ctx chal cred s)).support,
          ∃ ps pres, op = some (ps, pres) ∧ test pp pk sk pres = false)
    (k : ℕ) :
    pCredAdv P rule (k + 2)
      (noKeyCheckAdv P.toActScheme ctx chal c s altResp test k) = 1 := by
  have h01 : (0 : Fin (k + 2)) ≠ 1 := Fin.zero_ne_one
  have h10 : (1 : Fin (k + 2)) ≠ 0 := h01.symm
  have hout (b : Bool) : ∀ o ∈ (ProbComp.eval (pCredExperiment P rule (k + 2) b
      (noKeyCheckAdv P.toActScheme ctx chal c s altResp test k))).support, o = !b := by
    intro o ho
    unfold pCredExperiment OracleGame.run at ho
    supp_cases ho with ⟨pp, hpp, ps, hps, z, hz, rfl⟩
    simp only [OracleGame.init_comap, privRealGame, ProbComp.eval_pure,
      PMF.mem_support_pure_iff] at hps
    subst hps
    revert z hz
    unfold noKeyCheckAdv
    refine forall_mem_support_runState_bind fun ks st h => ?_
    obtain ⟨hks, rfl⟩ := mem_support_runState_sample h
    obtain ⟨pk, sk⟩ := ks
    refine forall_mem_support_runState_bind fun r st h => ?_
    simp only [ProbOracleComp.runState_query, oracle_comap_lrHandler, lrHandler] at h
    obtain ⟨ist₀, req₀, hreq₀, rfl, rfl⟩ :=
      privRealOracle_issue_of_idle P.toActScheme rule pp rfl h
    dsimp only
    refine forall_mem_support_runState_bind fun o st h => ?_
    obtain ⟨ho₀, rfl⟩ := mem_support_runState_sample h
    obtain ⟨resp₀, cred₀, rfl, hfin₀, hbal₀, hpr₀⟩ := h₀ pp hpp pk sk hks ist₀ req₀ hreq₀ o ho₀
    dsimp only
    refine forall_mem_support_runState_bind fun r st h => ?_
    simp only [ProbOracleComp.runState_query, oracle_comap_lrHandler, lrHandler] at h
    have hst := privRealOracle_issueDone_of_issuing P.toActScheme rule pp (by simp) hfin₀ hbal₀ h
    subst hst
    refine forall_mem_support_runState_bind fun r st h => ?_
    simp only [ProbOracleComp.runState_query, oracle_comap_lrHandler, lrHandler] at h
    obtain ⟨ist₁, req₁, hreq₁, rfl, rfl⟩ :=
      privRealOracle_issue_of_idle P.toActScheme rule pp (by simp [h10]) h
    dsimp only
    refine forall_mem_support_runState_bind fun resp₁ st h => ?_
    obtain ⟨ho₁, rfl⟩ := mem_support_runState_sample h
    obtain ⟨cred₁, hfin₁, hbal₁, hpr₁⟩ := h₁ pp hpp pk sk hks ist₁ req₁ hreq₁ resp₁ ho₁
    refine forall_mem_support_runState_bind fun r st h => ?_
    simp only [ProbOracleComp.runState_query, oracle_comap_lrHandler, lrHandler] at h
    have hst := privRealOracle_issueDone_of_issuing P.toActScheme rule pp (by simp) hfin₁ hbal₁ h
    subst hst
    refine forall_mem_support_runState_bind fun r st h => ?_
    simp only [ProbOracleComp.runState_query, oracle_comap_lrHandler, lrHandler] at h
    cases b with
    | false =>
      simp only [Bool.false_eq_true, ite_false, ProbOracleComp.runState_query] at h
      obtain ⟨ps₀, pres₀, _, _, hp₀, -, rfl⟩ :=
        privRealOracle_presentPair_reply rfl (by simp [h01]) (by simp) h01
          (hbal₀ ▸ hs) (hbal₁ ▸ hs)
          (fun op hop => let ⟨a, b, he, _⟩ := hpr₀ op hop; ⟨a, b, he⟩)
          (fun op hop => let ⟨a, b, he, _⟩ := hpr₁ op hop; ⟨a, b, he⟩) h
      obtain ⟨_, _, heq, ht⟩ := hpr₀ _ hp₀
      obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj heq)
      intro z hz
      rw [mem_support_runState_pure hz]
      exact ht
    | true =>
      simp only [ite_true, ProbOracleComp.runState_query] at h
      obtain ⟨ps₁, pres₁, _, _, hp₁, -, rfl⟩ :=
        privRealOracle_presentPair_reply rfl (by simp) (by simp [h01]) h10
          (hbal₁ ▸ hs) (hbal₀ ▸ hs)
          (fun op hop => let ⟨a, b, he, _⟩ := hpr₁ op hop; ⟨a, b, he⟩)
          (fun op hop => let ⟨a, b, he, _⟩ := hpr₀ op hop; ⟨a, b, he⟩) h
      obtain ⟨_, _, heq, ht⟩ := hpr₁ _ hp₁
      obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj heq)
      intro z hz
      rw [mem_support_runState_pure hz]
      exact ht
  rw [← NNReal.coe_inj, NNReal.coe_one, pCredAdv, MoleSpec.coe_advantage,
    pr_eq_one_of_forall_mem_support (hout false), pr_eq_zero_of_forall_mem_support (hout true),
    sub_zero, abs_one]

end MoleSpec.Credential
