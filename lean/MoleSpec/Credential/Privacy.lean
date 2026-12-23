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

This module states that goal as a game. The adversary plays the Moderator against `k` honest
Clients. It issues Credentials under keys of its choosing, asks Clients to present, and answers
their requests for a replacement as it likes. In a *pair* query two Clients present at once, and
a hidden bit decides the order in which the adversary receives the two presentations. The
adversary wins by guessing the bit.

How the two Clients of a pair treat the adversary's answers matters. A Moderator can answer one
request for a replacement correctly and the other not, and afterwards observe which of the two
Clients still holds a Credential: this selective failure links the Clients to their
presentations with certainty. The game therefore has three rules.

* `PairRule.joint`: the two Clients keep their replacements only if both updates are accepted
  and grant the same refund; otherwise both are left without a Credential.
* `PairRule.retire`: the two presentations are the last use of their Credentials; no update is
  accepted.
* `PairRule.individual`: each Client decides for itself. This is the rule the attack breaks.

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
* `MoleSpec.Credential.selectiveFailureAdv`: the Moderator that answers one of two requests for
  a replacement.

## Main results

* `MoleSpec.Credential.eval_privIdealExperiment_lrAdv`: under the joint rule or for retiring
  presentations, the simulated Clients behave the same for both values of the hidden bit.
* `MoleSpec.Credential.pCredAdv_le`: under the joint rule or for retiring presentations, the
  advantage in `P_CRED` is at most the sum of two simulation advantages.
* `MoleSpec.Credential.pCredAdv_le_two_mul`: so it is at most twice any bound on the simulation
  advantage.
* `MoleSpec.Credential.selective_failure_links`: without the joint rule, the selective failure
  attack has advantage one against every correct scheme.
-/

@[expose] public section

namespace MoleSpec.Credential

open Cslib Cslib.Crypto Cslib.Probability
open scoped NNReal

variable {w : ℕ} {T : ActTypes} {k : ℕ}

/-! ### The Clients' side -/

/-- How the two Clients of a pair query treat the Moderator's answers. -/
inductive PairRule where
  /-- Both Clients keep their replacements, or neither does. -/
  | joint
  /-- The Clients do not ask for replacements: the presentations retire their Credentials. -/
  | retire
  /-- Each Client accepts or rejects its own update. -/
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
  /-- Have Clients `i` and `j` present, spending `s` each. -/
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
`initial_balance`). It presents only within its balance. A pair query is answered when no pair
is pending and the two Clients are distinct and hold Credentials under the same key and context
whose balances both cover the spend. -/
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

/-- **`P_CRED`: update chains are unlinkable.** Under the joint rule, or when the pair
presentations retire their Credentials, the advantage of a Moderator in linking the Clients of
pair queries to their presentations is at most the sum of the simulation advantages of the two
adversaries `lrAdv false A` and `lrAdv true A`, each of which makes exactly the queries of
`A`. -/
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

/-- `P_CRED` in one bound: if no adversary making at most `n` queries has simulation advantage
more than `ε`, no adversary making at most `n` queries has advantage more than `2 * ε` in
`P_CRED`. -/
theorem pCredAdv_le_two_mul (P : ActPrivScheme w T) (rule : PairRule)
    (hrule : rule ≠ .individual) (k n : ℕ) (ε : ℝ≥0)
    (hsim : ∀ B : PrivAdversary w T k, (∀ pp, (B pp).IsQueryBounded n) → actSimAdv P rule k B ≤ ε)
    (A : PrivAdversary w T k) (hA : ∀ pp, (A pp).IsQueryBounded n) :
    pCredAdv P rule k A ≤ 2 * ε :=
  calc pCredAdv P rule k A
      ≤ actSimAdv P rule k (lrAdv false A) + actSimAdv P rule k (lrAdv true A) :=
        pCredAdv_le P rule hrule k A
    _ ≤ ε + ε :=
        add_le_add (hsim _ (isQueryBounded_lrAdv false hA)) (hsim _ (isQueryBounded_lrAdv true hA))
    _ = 2 * ε := (two_mul ε).symm

/-! ### The selective failure attack -/

/-- **The selective failure attack.** The Moderator issues a Credential of balance `c` to
Clients `0` and `1`, has them present together without spending, and answers the first request
for a replacement honestly and the second not at all. It then asks Client `0` to present again,
and outputs whether Client `0` still can. -/
def selectiveFailureAdv (S : ActScheme w T) (ctx : T.Ctx) (chal : T.Chal) (c : Balance w)
    (k : ℕ) : PrivAdversary w T (k + 2) := fun pp => do
  let (pk, sk) ← ProbOracleComp.sample (S.keyGen pp)
  let some req₀ ← ProbOracleComp.query (PrivQuery.issue 0 pk ctx c) | pure false
  let some resp₀ ← ProbOracleComp.sample (S.issue pp sk ctx c req₀) | pure false
  let _ ← ProbOracleComp.query (PrivQuery.issueDone (w := w) 0 resp₀)
  let some req₁ ← ProbOracleComp.query (PrivQuery.issue 1 pk ctx c) | pure false
  let some resp₁ ← ProbOracleComp.sample (S.issue pp sk ctx c req₁) | pure false
  let _ ← ProbOracleComp.query (PrivQuery.issueDone (w := w) 1 resp₁)
  let some (pres, _) ← ProbOracleComp.query (PrivQuery.presentPair (w := w) 0 1 chal 0)
    | pure false
  let upd ← ProbOracleComp.sample (S.update pp sk ctx pres 0)
  let _ ← ProbOracleComp.query (PrivQuery.updatePair (w := w) (k := k + 2) upd none)
  let again ← ProbOracleComp.query (PrivQuery.present (w := w) (0 : Fin (k + 2)) chal 0)
  pure again.isSome

/-- A private sample before a program keeps its query budget. -/
private theorem isQueryBounded_sample_bind {Query α β : Type} {spec : Query → Type}
    {p : ProbComp α} {next : α → ProbOracleComp spec β} {n : ℕ}
    (h : ∀ a, (next a).IsQueryBounded n) :
    (ProbOracleComp.sample p >>= next).IsQueryBounded n := by
  simpa only [Nat.zero_add] using (ProbOracleComp.IsQueryBounded.sample p).bind h

/-- A query before a program adds one to its query budget. -/
private theorem isQueryBounded_query_bind {Query β : Type} {spec : Query → Type} {q : Query}
    {next : spec q → ProbOracleComp spec β} {n : ℕ} (h : ∀ r, (next r).IsQueryBounded n) :
    (ProbOracleComp.query q >>= next).IsQueryBounded (n + 1) := by
  rw [Nat.add_comm]
  exact (ProbOracleComp.IsQueryBounded.query q).bind h

omit [DecidableEq T.PK] [DecidableEq T.Ctx] in
/-- The selective failure attack makes seven queries. -/
theorem isQueryBounded_selectiveFailureAdv (S : ActScheme w T) (ctx : T.Ctx) (chal : T.Chal)
    (c : Balance w) (k : ℕ) (pp : T.PP) :
    (selectiveFailureAdv S ctx chal c k pp).IsQueryBounded 7 := by
  unfold selectiveFailureAdv
  refine isQueryBounded_sample_bind fun ks => ?_
  refine isQueryBounded_query_bind (n := 6) fun r => ?_
  rcases r with _ | req₀
  · exact .pure false 6
  refine isQueryBounded_sample_bind fun r => ?_
  rcases r with _ | resp₀
  · exact .pure false 6
  refine isQueryBounded_query_bind (n := 5) fun _ => ?_
  refine isQueryBounded_query_bind (n := 4) fun r => ?_
  rcases r with _ | req₁
  · exact .pure false 4
  refine isQueryBounded_sample_bind fun r => ?_
  rcases r with _ | resp₁
  · exact .pure false 4
  refine isQueryBounded_query_bind (n := 3) fun _ => ?_
  refine isQueryBounded_query_bind (n := 2) fun r => ?_
  rcases r with _ | ⟨pres, _⟩
  · exact .pure false 2
  refine isQueryBounded_sample_bind fun upd => ?_
  refine isQueryBounded_query_bind (n := 1) fun _ => ?_
  refine isQueryBounded_query_bind (n := 0) fun again => ?_
  exact .pure _ 0

/-! ### Honest steps of the real Clients -/

/-- A property holds for every outcome of a sequenced program if, from every state the first
part can reach, it holds for every outcome of the continuation. -/
private theorem forall_mem_support_runState_bind {Query σ α β : Type} {spec : Query → Type}
    {A : ProbOracleComp spec α} {next : α → ProbOracleComp spec β}
    {O : (q : Query) → StateT σ ProbComp (spec q)} {s : σ} {Q : β × σ → Prop}
    (h : ∀ a s', (a, s') ∈ (ProbComp.eval ((A.runState O).run s)).support →
      ∀ z ∈ (ProbComp.eval (((next a).runState O).run s')).support, Q z) :
    ∀ z ∈ (ProbComp.eval (((A >>= next).runState O).run s)).support, Q z := by
  intro z hz
  rw [ProbOracleComp.runState_bind, StateT.run_bind, ProbComp.eval_bind,
    PMF.mem_support_bind_iff] at hz
  obtain ⟨⟨a, s'⟩, ha, hz⟩ := hz
  exact h a s' ha z hz

/-- A private sample returns a possible value and keeps the state. -/
private theorem mem_support_runState_sample {Query σ α : Type} {spec : Query → Type}
    {p : ProbComp α} {O : (q : Query) → StateT σ ProbComp (spec q)} {s s' : σ} {a : α}
    (h : (a, s') ∈ (ProbComp.eval (((ProbOracleComp.sample (spec := spec) p).runState O).run
      s)).support) : a ∈ (ProbComp.eval p).support ∧ s' = s := by
  rw [ProbOracleComp.runState_sample, StateT.run_lift] at h
  supp_cases h with ⟨a', ha, rfl, rfl⟩
  exact ⟨ha, rfl⟩

/-- Returning a value keeps the state. -/
private theorem mem_support_runState_pure {Query σ α : Type} {spec : Query → Type}
    {a : α} {O : (q : Query) → StateT σ ProbComp (spec q)} {s : σ} {z : α × σ}
    (h : z ∈ (ProbComp.eval (((pure a : ProbOracleComp spec α).runState O).run s)).support) :
    z = (a, s) := by
  rwa [ProbOracleComp.runState_pure, StateT.run_pure, ProbComp.eval_pure,
    PMF.mem_support_pure_iff] at h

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

/-- Against a correct scheme, the selective failure attack outputs the negation of the hidden
bit on every run. -/
private theorem selectiveFailureAdv_output {S : ActScheme w T}
    {Valid : T.PP → T.PK → T.SK → T.Ctx → T.Cred → Prop} (hS : S.Correct Valid) (ctx : T.Ctx)
    (chal : T.Chal) (c : Balance w) (k : ℕ) {pp : T.PP}
    (hpp : pp ∈ (ProbComp.eval S.setup).support) (b : Bool) :
    ∀ z ∈ (ProbComp.eval (((selectiveFailureAdv S ctx chal c k pp).runState
        ((privRealGame S .individual (k + 2) pp).comap (lrHandler b)).oracle).run
          ⟨fun _ => .idle, none⟩)).support, z.1 = !b := by
  have h01 : (0 : Fin (k + 2)) ≠ 1 := Fin.zero_ne_one
  have h10 : (1 : Fin (k + 2)) ≠ 0 := h01.symm
  unfold selectiveFailureAdv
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
        (Nat.zero_le _) (Nat.zero_le _) h
    dsimp only
    -- The Moderator answers the first request, which is that of Client `0`.
    refine forall_mem_support_runState_bind fun o s h => ?_
    obtain ⟨ho, rfl⟩ := mem_support_runState_sample h
    obtain ⟨u, cred', rfl, -, hfin', hv', -⟩ :=
      hS.update hv₀ hpres₀ (Balance.update_zero_zero _) ho
    refine forall_mem_support_runState_bind fun r s h => ?_
    simp only [ProbOracleComp.runState_query, oracle_comap_lrHandler, lrHandler] at h
    have hs := privRealOracle_updatePair_of_paired S pp (a := 0) (b := 1) (pk := pk) (ctx := ctx)
      (ps := ps₀) (pk' := pk) (ctx' := ctx) (ps' := ps₁) rfl (by simp [h01]) (by simp) h
    subst hs
    -- Client `0` holds the replacement and presents again.
    refine forall_mem_support_runState_bind fun r s h => ?_
    simp only [ProbOracleComp.runState_query, oracle_comap_lrHandler, lrHandler] at h
    have hr := privRealOracle_present_of_live hS (cred := cred')
      (by simp [h01, realFinalize, hfin']) hv' (Nat.zero_le _) h
    intro z hz
    rw [mem_support_runState_pure hz, hr]
    rfl
  | true =>
    simp only [ite_true, ProbOracleComp.runState_query] at h
    obtain ⟨ps₁, pres₁, ps₀, pres₀, -, -, rfl, rfl⟩ :=
      privRealOracle_presentPair_of_live hS (by decide) rfl (by simp) (by simp [h01]) h10 hv₁ hv₀
        (Nat.zero_le _) (Nat.zero_le _) h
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

/-- **Selective failure links with certainty.** If each Client of a pair decides for itself
whether to accept its update, then against every correct scheme the selective failure attack
tells the two values of the hidden bit apart with advantage one. -/
theorem selective_failure_links (P : ActPrivScheme w T)
    {Valid : T.PP → T.PK → T.SK → T.Ctx → T.Cred → Prop} (hP : P.toActScheme.Correct Valid)
    (ctx : T.Ctx) (chal : T.Chal) (c : Balance w) (k : ℕ) :
    pCredAdv P .individual (k + 2) (selectiveFailureAdv P.toActScheme ctx chal c k) = 1 := by
  -- With hidden bit `b`, every run of the game outputs the negation of `b`.
  have hout (b : Bool) : ∀ o ∈ (ProbComp.eval (pCredExperiment P .individual (k + 2) b
      (selectiveFailureAdv P.toActScheme ctx chal c k))).support, o = !b := by
    intro o ho
    unfold pCredExperiment OracleGame.run at ho
    supp_cases ho with ⟨pp, hpp, ps, hps, z, hz, rfl⟩
    simp only [OracleGame.init_comap, privRealGame, ProbComp.eval_pure,
      PMF.mem_support_pure_iff] at hps
    subst hps
    exact selectiveFailureAdv_output hP ctx chal c k hpp b z hz
  rw [← NNReal.coe_inj, NNReal.coe_one, pCredAdv, MoleSpec.coe_advantage,
    pr_eq_one_of_forall_mem_support (hout false), pr_eq_zero_of_forall_mem_support (hout true),
    sub_zero, abs_one]

end MoleSpec.Credential
