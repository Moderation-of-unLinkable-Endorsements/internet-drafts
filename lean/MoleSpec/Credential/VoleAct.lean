module

public import MoleSpec.Credential.Defs
public import MoleSpec.Credential.Prims

/-!
# VOLE-ACT as a Credential scheme

VOLE-ACT (`{#overview}`) builds a Credential from a signature scheme, a commitment and a
zero-knowledge proof. A Credential is a commitment to a nullifier, the credential context and a
credit `t`, together with the Moderator's signature on a tag that binds the commitment to a
refund `x`; the balance is `t + x`. To present, the Client reveals the nullifier, commits to a
fresh nullifier and the change `t' = t + x - s`, and proves in zero knowledge that it holds a
signed Credential, that the new commitment opens to the change, and that the amounts add up over
the integers. The Moderator answers by signing a tag on the new commitment.

This module writes that scheme against the primitives of `MoleSpec.Credential.Prims`, in the
salted form with proof-free issuance:

* The tag the Moderator signs is `(commitment, salt, is_init, ctx_cred, amount)`. The Moderator
  draws the salt afresh for every signature. The flag `is_init` tells an initial issuance from an
  update, and the amount is the initial balance for the former and the refund for the latter.
* An issuance request is a commitment with no proof. The initial balance is carried by the tag,
  and the presentation proves that a Credential signed with `is_init` set commits to the credit
  zero.
* The credential context is bound twice, in the commitment and in the tag.
* Committed credits and tag amounts have type `Balance w` (strictly below `2 ^ w`), and `spendRel`,
  `credOk`, `verify`, `update`, `finalizeUpdate` and `validUpdate` enforce `< 2 ^ w` bounds so
  that fixed-width `w`-bit encodings (and bounded-width proof verifiers) instantiate the
  primitives without silent truncation.

Three of these bindings can be switched off with `Binding`, to obtain the weakened schemes that
`MoleSpec.Credential.Attacks` breaks; `Binding.full` enables all three.

## Relationship to `draft-authors-mole-vole-act.md` and modeling scope

This module models the salted, proof-free variant of VOLE-ACT at the abstract primitive level and
differs from the current text of `draft-authors-mole-vole-act.md` in five respects:

1. **Salted, proof-free issuance (`is_init`) vs. `IssueRelation`:** the draft (`{#issuance}`)
   specifies proof-bearing issuance (`IssueRelation`, `pf_iss`) and an unsalted two-argument
   `Tag(c, x)` with the context only inside `Com`. Here issuance carries no proof; instead the
   5-tuple `TagMsg` binds `salt`, `is_init` and `ctx_cred`, and `spendRel` forces `t = 0` when
   `is_init = true`.
2. **Unmodeled `Tag` hash and inert `Salt`:** `TagMsg` is an injective 5-tuple signed directly by
   `P.sig`. Thus `P.sig` models salted hash-and-sign, absorbing `KP800` `Tag` collision resistance
   and the salted hash-and-sign-to-UOV random-oracle bridge into `P.sig`'s EUF-CMA advantage (no
   separate `tagCollision` term is stated here). Consequently `V.Salt` is cryptographically inert
   at this interface: every theorem holds with `V.Salt = Unit`.
3. **Zero initial balance (`T_init = 0`):** `voleAct.issue` and `ActScheme.Correct.issue` permit
   `c = 0`, matching `draft-authors-mole-moderator-protocol.md` (nonnegative `initial_balance`)
   and the two-valued `blocked` standing, whereas `draft-authors-mole-vole-act.md` (`{#issuance}`)
   rejects `T_init = 0`.
4. **`finalizeUpdate` overflow-check timing:** `voleAct.finalizeUpdate` rejects immediately when
   `¬(ps.t' + u.1 < 2 ^ w)`, whereas `FinalizeSpend` in `draft-authors-mole-vole-act.md` checks
   only `x' < 2 ^ w` and defers the `t' < 2 ^ w` check to the next `SpendRequest` step 5. Checking
   `ps.t' + u.1 < 2 ^ w` at `finalizeUpdate` makes acceptance depend on `ps.t'` upon overflow; in
   `P_CRED`, differential-overflow probing is masked by the game-level `PairRule.joint` rule.
5. **Challenge binding (`st.chal`):** `SpendStmt.chal` is passed into `P.nizk`, but `spendRel`
   places no constraint on `st.chal`, and neither `modOracle` nor `honestOracle` checks challenge
   freshness, simulation soundness or non-malleability. A `CRSNIZK` that ignores `st.chal`
   satisfies every theorem here; only nullifier single-use prevents replay in this layer.

For the proof-system abstraction (dual-mode straight-line CRS extraction versus VOLEitH's
random-oracle / Fiat–Shamir extraction), see `MoleSpec.Credential.Prims`.

## Main definitions

* `MoleSpec.Credential.VoleActTypes`, `MoleSpec.Credential.VoleActPrims`: the carrier types and
  the three primitives (indexed by the balance width `w`).
* `MoleSpec.Credential.Binding`: which bindings the scheme enforces.
* `MoleSpec.Credential.SpendStmt`, `MoleSpec.Credential.SpendWit`,
  `MoleSpec.Credential.spendRel`: the statement, the witness and the relation of a presentation
  (VOLE-ACT, `{#spending}`, `SpendRelation`, constraints V1 to V4, adapted to `is_init`).
* `MoleSpec.Credential.voleAct`: the scheme, with its simulator.

## Main results

* `MoleSpec.Credential.spendRel_bounds`: every satisfying witness and statement keeps `t`, `x`,
  `s` and `t'` strictly below `2 ^ w`.
* `MoleSpec.Credential.spendRel_of_spendOk`: the witness an honest Client builds satisfies the
  relation.
-/

@[expose] public section

namespace MoleSpec.Credential

open Cslib Cslib.Crypto Cslib.Probability Cslib.Crypto.Protocols

/-! ### Types and primitives -/

/-- The carrier types of VOLE-ACT. -/
structure VoleActTypes : Type 1 where
  /-- Commitment keys. -/
  CK : Type
  /-- Commitments. -/
  Com : Type
  /-- Commitment openings. -/
  Opn : Type
  /-- The Moderator's public signature keys. -/
  SPK : Type
  /-- The Moderator's secret signature keys. -/
  SSK : Type
  /-- Signatures. -/
  Sg : Type
  /-- Reference strings of the proof system. -/
  CRS : Type
  /-- Trapdoors of the proof system. -/
  Trap : Type
  /-- Proofs. -/
  Pi : Type
  /-- Credential contexts. -/
  Ctx : Type
  /-- Challenges. -/
  Chal : Type
  /-- Nullifiers. -/
  Nf : Type
  /-- The salts the Moderator draws for its signatures. -/
  Salt : Type

/-- What a commitment commits to: a nullifier, the credential context, and a `w`-bit credit. -/
abbrev ComMsg (w : ℕ) (V : VoleActTypes) : Type := V.Nf × V.Ctx × Balance w

/-- The tag the Moderator signs: a commitment, a salt, the flag `is_init`, the credential
context, and a `w`-bit amount, which is the initial balance when `is_init` is set and the refund
otherwise. -/
abbrev TagMsg (w : ℕ) (V : VoleActTypes) : Type := V.Com × V.Salt × Bool × V.Ctx × Balance w

/-- The statement of a presentation (`SpendRelation`, instance): the commitment key, the
Moderator's public key, the credential context, the challenge passed to the proof system
(unconstrained by `spendRel`; see the module docstring), the nullifier of the presented
Credential, the amount spent, and the commitment to the change. -/
structure SpendStmt (V : VoleActTypes) where
  /-- The commitment key. -/
  ck : V.CK
  /-- The Moderator's public key. -/
  pk : V.SPK
  /-- The credential context. -/
  ctx : V.Ctx
  /-- The challenge passed in the statement (not constrained by `spendRel`; freshness and
  non-malleability are outside this module's scope). -/
  chal : V.Chal
  /-- The nullifier of the presented Credential. -/
  nf : V.Nf
  /-- The credits spent. -/
  s : ℕ
  /-- The commitment to the updated state. -/
  com' : V.Com

/-- The witness of a presentation (`SpendRelation`, witness): the presented Credential, and the
opening of the commitment to the change. -/
structure SpendWit (V : VoleActTypes) where
  /-- The credit of the presented Credential. -/
  t : ℕ
  /-- The opening of its commitment. -/
  opn : V.Opn
  /-- The salt of its tag. -/
  salt : V.Salt
  /-- The flag `is_init` of its tag. -/
  isInit : Bool
  /-- The amount of its tag: the refund it carries, or its initial balance. -/
  x : ℕ
  /-- The Moderator's signature on its tag. -/
  sig : V.Sg
  /-- The nullifier of the updated state. -/
  nf' : V.Nf
  /-- The credit of the updated state. -/
  t' : ℕ
  /-- The opening of the commitment to the updated state. -/
  opn' : V.Opn

/-- The three primitives of VOLE-ACT for balances of bit width `w`. -/
structure VoleActPrims (w : ℕ) (V : VoleActTypes) where
  /-- The commitment `Com` (`{#commitment}`), over `w`-bit credits. -/
  com : HashCommitment V.CK (ComMsg w V) V.Com V.Opn
  /-- The signature scheme with which the Moderator certifies `w`-bit tags (modeling salted
  hash-and-sign, absorbing `Tag` collision resistance and the UOV random-oracle bridge). -/
  sig : Signature.Scheme V.SPK V.SSK (TagMsg w V) V.Sg
  /-- The proof system for the presentation relation. -/
  nizk : CRSNIZK V.CRS V.Trap (SpendStmt V) (SpendWit V) V.Pi

/-- Which bindings the scheme enforces. Each field switches one binding on. -/
structure Binding where
  /-- The tag binds the flag `is_init`. -/
  init : Bool
  /-- Both the commitment and the tag bind the credential context (toggled together). -/
  ctx : Bool
  /-- The amounts of a presentation add up over the integers (`t + x = t' + s`). When this is off
  they only add up modulo `2 ^ w`; all four `< 2 ^ w` width bounds on `t`, `x`, `s` and `t'` stay
  enforced either way so that this flag isolates modular wraparound. -/
  range : Bool
  deriving DecidableEq

/-- Every binding enforced: the salted, proof-free scheme with all three bindings enabled. -/
def Binding.full : Binding := ⟨true, true, true⟩

variable {V : VoleActTypes} [Inhabited V.Ctx]

/-- The message committed to for a nullifier, a context and a `w`-bit credit. Without the context
binding the context is replaced by a fixed value. -/
def comMsg {w : ℕ} (b : Binding) (nf : V.Nf) (ctx : V.Ctx) (t : Balance w) : ComMsg w V :=
  (nf, if b.ctx then ctx else default, t)

/-- The tag for a commitment, a salt, the flag `is_init`, a context and a `w`-bit amount. Without
the `is_init` binding the flag is replaced by a fixed value, and without the context binding the
context is. -/
def tagMsg {w : ℕ} (b : Binding) (c : V.Com) (salt : V.Salt) (isInit : Bool) (ctx : V.Ctx)
    (x : Balance w) : TagMsg w V :=
  (c, salt, b.init && isInit, if b.ctx then ctx else default, x)

/-! ### The presentation relation -/

/-- **The presentation relation** (`SpendRelation`) for balances of width `w`:

* width bounds (V4): `t`, `x`, `t'` and `s` are all strictly below `2 ^ w` (enforced whether or
  not `b.range` is set);
* V1: the Moderator signed the tag of the presented state, whose commitment opens to the
  revealed nullifier, the context and the `w`-bit credit `t`;
* V2: the new commitment opens to the new nullifier, the context and the `w`-bit credit `t'`;
* `is_init` (proof-free issuance): a state signed with `is_init` set commits to the credit zero,
  so that its balance is the initial balance in its tag;
* V3: `t + x = t' + s` over the integers (natural numbers). When `b.range` is false the amounts
  are only compared modulo `2 ^ w`.

Note that `st.chal` is unconstrained here; see the module docstring. -/
def spendRel (w : ℕ) (b : Binding) (P : VoleActPrims w V) (wt : SpendWit V) (st : SpendStmt V) :
    Prop :=
  ∃ (ht : wt.t < 2 ^ w) (hx : wt.x < 2 ^ w) (ht' : wt.t' < 2 ^ w),
    st.s < 2 ^ w ∧
    P.sig.verify st.pk
        (tagMsg b (P.com.com st.ck (comMsg b st.nf st.ctx ⟨wt.t, ht⟩) wt.opn)
          wt.salt wt.isInit st.ctx ⟨wt.x, hx⟩) wt.sig = true ∧
    st.com' = P.com.com st.ck (comMsg b wt.nf' st.ctx ⟨wt.t', ht'⟩) wt.opn' ∧
    (wt.isInit = true → wt.t = 0) ∧
    if b.range then wt.t + wt.x = wt.t' + st.s
    else (wt.t + wt.x) % 2 ^ w = (wt.t' + st.s) % 2 ^ w

instance [DecidableEq V.Com] (w : ℕ) (b : Binding) (P : VoleActPrims w V) (wt : SpendWit V)
    (st : SpendStmt V) : Decidable (spendRel w b P wt st) :=
  if ht : wt.t < 2 ^ w then
    if hx : wt.x < 2 ^ w then
      if ht' : wt.t' < 2 ^ w then
        decidable_of_iff
          (st.s < 2 ^ w ∧
            P.sig.verify st.pk
                (tagMsg b (P.com.com st.ck (comMsg b st.nf st.ctx ⟨wt.t, ht⟩) wt.opn)
                  wt.salt wt.isInit st.ctx ⟨wt.x, hx⟩) wt.sig = true ∧
            st.com' = P.com.com st.ck (comMsg b wt.nf' st.ctx ⟨wt.t', ht'⟩) wt.opn' ∧
            (wt.isInit = true → wt.t = 0) ∧
            if b.range then wt.t + wt.x = wt.t' + st.s
            else (wt.t + wt.x) % 2 ^ w = (wt.t' + st.s) % 2 ^ w)
          ⟨fun h => ⟨ht, hx, ht', h⟩, fun ⟨_, _, _, h⟩ => h⟩
      else isFalse fun ⟨_, _, h, _⟩ => ht' h
    else isFalse fun ⟨_, h, _⟩ => hx h
  else isFalse fun ⟨h, _⟩ => ht h

section SpendRelProj

variable {w : ℕ} {b : Binding} {P : VoleActPrims w V} {wt : SpendWit V} {st : SpendStmt V}

/-- The presented committed credit in `spendRel` is below `2 ^ w`. -/
theorem spendRel.t_lt (h : spendRel w b P wt st) : wt.t < 2 ^ w := h.1

/-- The presented tag amount in `spendRel` is below `2 ^ w`. -/
theorem spendRel.x_lt (h : spendRel w b P wt st) : wt.x < 2 ^ w := h.2.1

/-- The updated committed credit in `spendRel` is below `2 ^ w`. -/
theorem spendRel.t'_lt (h : spendRel w b P wt st) : wt.t' < 2 ^ w := h.2.2.1

/-- The spend amount in `spendRel` is below `2 ^ w`. -/
theorem spendRel.s_lt (h : spendRel w b P wt st) : st.s < 2 ^ w := h.2.2.2.1

/-- The signature check in `spendRel` holds on the `w`-bit tag. -/
theorem spendRel.sig_ok (h : spendRel w b P wt st) :
    P.sig.verify st.pk
      (tagMsg b (P.com.com st.ck (comMsg b st.nf st.ctx ⟨wt.t, h.t_lt⟩) wt.opn)
        wt.salt wt.isInit st.ctx ⟨wt.x, h.x_lt⟩) wt.sig = true :=
  h.2.2.2.2.1

/-- The output commitment in `spendRel` opens to `(nf', ctx, t')`. -/
theorem spendRel.com'_eq (h : spendRel w b P wt st) :
    st.com' = P.com.com st.ck (comMsg b wt.nf' st.ctx ⟨wt.t', h.t'_lt⟩) wt.opn' :=
  h.2.2.2.2.2.1

/-- An initial-issuance witness in `spendRel` commits to credit zero. -/
theorem spendRel.init_zero (h : spendRel w b P wt st) : wt.isInit = true → wt.t = 0 :=
  h.2.2.2.2.2.2.1

/-- The balance equation in `spendRel` (exact over `ℕ` when `b.range = true`). -/
theorem spendRel.sum_eq (h : spendRel w b P wt st) (hr : b.range = true) :
    wt.t + wt.x = wt.t' + st.s := by
  simpa only [hr, ite_true] using h.2.2.2.2.2.2.2

/-- Every satisfying pair of `spendRel` satisfies all four `w`-bit width bounds. -/
theorem spendRel_bounds (h : spendRel w b P wt st) :
    wt.t < 2 ^ w ∧ wt.x < 2 ^ w ∧ st.s < 2 ^ w ∧ wt.t' < 2 ^ w :=
  ⟨h.t_lt, h.x_lt, h.s_lt, h.t'_lt⟩

end SpendRelProj

/-! ### The scheme -/

/-- A Client's stored Credential (the token `(nf, t, r, x, s)` of VOLE-ACT, with its commitment
and the salt and flag of its tag). Its balance is `t + x`. -/
structure VCred (V : VoleActTypes) where
  /-- The nullifier. -/
  nf : V.Nf
  /-- The committed credit. -/
  t : ℕ
  /-- The opening of the commitment. -/
  opn : V.Opn
  /-- The commitment. -/
  com : V.Com
  /-- The salt of the tag. -/
  salt : V.Salt
  /-- The flag `is_init` of the tag. -/
  isInit : Bool
  /-- The amount of the tag. -/
  x : ℕ
  /-- The Moderator's signature on the tag. -/
  sig : V.Sg

/-- A Client's state between an issuance request and its response (`pending_token`): the
nullifier, the opening and the commitment it sent. -/
structure VIssueState (V : VoleActTypes) where
  /-- The nullifier of the Credential being issued. -/
  nf : V.Nf
  /-- The opening of the commitment. -/
  opn : V.Opn
  /-- The commitment sent to the Moderator. -/
  com : V.Com

/-- A presentation on the wire (`SpendRequest`): the nullifier, the amount, the commitment to
the updated state, and the proof. -/
abbrev VPres (V : VoleActTypes) : Type := V.Nf × ℕ × V.Com × V.Pi

/-- A Client's state between a presentation and its update (`pending_spend`): the updated
state it committed to, and the presentation it sent, which a Client keeps so that it can send it
again. -/
structure VPresState (V : VoleActTypes) where
  /-- The nullifier of the updated state. -/
  nf' : V.Nf
  /-- The credit of the updated state. -/
  t' : ℕ
  /-- The opening of the commitment to the updated state. -/
  opn' : V.Opn
  /-- The commitment to the updated state. -/
  com' : V.Com
  /-- The presentation sent to the Moderator. -/
  pres : VPres V

/-- The types of VOLE-ACT as a Credential scheme. The public parameters are a commitment key
and a reference string. A Moderator's secret key contains its public key, with which it verifies
presentations: VOLE-ACT is publicly verifiable. An issuance request is a commitment, and an
update is a refund, a salt and a signature. -/
abbrev voleActTypes (V : VoleActTypes) : ActTypes where
  PP := V.CK × V.CRS
  PK := V.SPK
  SK := V.SPK × V.SSK
  Ctx := V.Ctx
  Chal := V.Chal
  Nf := V.Nf
  Cred := VCred V
  IssueState := VIssueState V
  IssueReq := V.Com
  IssueResp := V.Salt × V.Sg
  PresState := VPresState V
  Pres := VPres V
  Upd := ℕ × V.Salt × V.Sg
  SimTrap := V.Trap

/-- The part of the check before a presentation that does not involve the opening: `t`, `x` and
`s` are below `2 ^ w`, the Moderator's signature on the Credential's tag is valid for this key and
context, a state signed with `is_init` set has credit zero, the balance covers `s`, and the change
is below `2 ^ w`. -/
def credOk (w : ℕ) (b : Binding) (P : VoleActPrims w V) (pk : V.SPK) (ctx : V.Ctx)
    (cred : VCred V) (s : ℕ) : Prop :=
  ∃ (_ht : cred.t < 2 ^ w) (hx : cred.x < 2 ^ w),
    s < 2 ^ w ∧
    P.sig.verify pk (tagMsg b cred.com cred.salt cred.isInit ctx ⟨cred.x, hx⟩) cred.sig = true ∧
    (cred.isInit = true → cred.t = 0) ∧ s ≤ cred.t + cred.x ∧ cred.t + cred.x - s < 2 ^ w

instance (w : ℕ) (b : Binding) (P : VoleActPrims w V) (pk : V.SPK) (ctx : V.Ctx)
    (cred : VCred V) (s : ℕ) : Decidable (credOk w b P pk ctx cred s) :=
  if ht : cred.t < 2 ^ w then
    if hx : cred.x < 2 ^ w then
      decidable_of_iff
        (s < 2 ^ w ∧
          P.sig.verify pk (tagMsg b cred.com cred.salt cred.isInit ctx ⟨cred.x, hx⟩)
            cred.sig = true ∧
          (cred.isInit = true → cred.t = 0) ∧ s ≤ cred.t + cred.x ∧ cred.t + cred.x - s < 2 ^ w)
        ⟨fun h => ⟨ht, hx, h⟩, fun ⟨_, _, h⟩ => h⟩
    else isFalse fun ⟨_, h, _⟩ => hx h
  else isFalse fun ⟨h, _⟩ => ht h

/-- The change `cred.t + cred.x - s` of a Credential satisfying `credOk` fits in `w` bits. -/
theorem credOk.change_lt {w : ℕ} {b : Binding} {P : VoleActPrims w V} {pk : V.SPK} {ctx : V.Ctx}
    {cred : VCred V} {s : ℕ} (h : credOk w b P pk ctx cred s) :
    cred.t + cred.x - s < 2 ^ w :=
  h.2.2.2.2.2.2

/-- Whether a stored Credential's committed credit is below `2 ^ w` and its commitment opens to
its nullifier, the context `ctx` and its credit. -/
def credOpens (w : ℕ) (b : Binding) (P : VoleActPrims w V) (ck : V.CK) (ctx : V.Ctx)
    (cred : VCred V) : Prop :=
  ∃ ht : cred.t < 2 ^ w, cred.com = P.com.com ck (comMsg b cred.nf ctx ⟨cred.t, ht⟩) cred.opn

instance [DecidableEq V.Com] (w : ℕ) (b : Binding) (P : VoleActPrims w V) (ck : V.CK)
    (ctx : V.Ctx) (cred : VCred V) : Decidable (credOpens w b P ck ctx cred) :=
  if ht : cred.t < 2 ^ w then
    decidable_of_iff (cred.com = P.com.com ck (comMsg b cred.nf ctx ⟨cred.t, ht⟩) cred.opn)
      ⟨fun h => ⟨ht, h⟩, fun ⟨_, h⟩ => h⟩
  else isFalse fun ⟨h, _⟩ => ht h

/-- An honest Client presents a Credential for `s` credits only if `credOpens` and `credOk` both
hold (`SpendRequest`, steps 2 to 5: the token was issued by this Moderator for this context, all
amounts fit in `w` bits, the balance suffices, and the change does not overflow). -/
def spendOk (w : ℕ) (b : Binding) (P : VoleActPrims w V) (ck : V.CK) (pk : V.SPK) (ctx : V.Ctx)
    (cred : VCred V) (s : ℕ) : Prop :=
  credOpens w b P ck ctx cred ∧ credOk w b P pk ctx cred s

instance [DecidableEq V.Com] (w : ℕ) (b : Binding) (P : VoleActPrims w V) (ck : V.CK)
    (pk : V.SPK) (ctx : V.Ctx) (cred : VCred V) (s : ℕ) :
    Decidable (spendOk w b P ck pk ctx cred s) := by
  unfold spendOk
  infer_instance

/-- The statement of the presentation of `cred` for `s` credits with new commitment `c'`. -/
def spendStmt (ck : V.CK) (pk : V.SPK) (ctx : V.Ctx) (chal : V.Chal) (cred : VCred V) (s : ℕ)
    (c' : V.Com) : SpendStmt V :=
  ⟨ck, pk, ctx, chal, cred.nf, s, c'⟩

/-- The witness of the presentation of `cred` for `s` credits with new nullifier `nf'` and new
opening `o'`. -/
def spendWit (cred : VCred V) (s : ℕ) (nf' : V.Nf) (o' : V.Opn) : SpendWit V :=
  ⟨cred.t, cred.opn, cred.salt, cred.isInit, cred.x, cred.sig, nf', cred.t + cred.x - s, o'⟩

/-- The witness an honest Client builds satisfies the presentation relation. -/
theorem spendRel_of_spendOk {w : ℕ} {b : Binding} {P : VoleActPrims w V} {ck : V.CK} {pk : V.SPK}
    {ctx : V.Ctx} {cred : VCred V} {s : ℕ} (h : spendOk w b P ck pk ctx cred s) (chal : V.Chal)
    (nf' : V.Nf) (o' : V.Opn) :
    spendRel w b P (spendWit cred s nf' o')
      (spendStmt ck pk ctx chal cred s
        (P.com.com ck (comMsg b nf' ctx ⟨cred.t + cred.x - s, h.2.change_lt⟩) o')) := by
  obtain ⟨⟨ht, hcom⟩, _, hx, hslt, hsig, hinit, hs, hlt⟩ := h
  refine ⟨ht, hx, hlt, hslt, ?_, rfl, hinit, ?_⟩
  · simpa only [spendWit, spendStmt, ← hcom] using hsig
  · simp only [spendWit, spendStmt]
    split
    · omega
    · rw [Nat.sub_add_cancel hs]

variable [DecidableEq V.Com] [Fintype V.Nf] [Inhabited V.Nf] [Fintype V.Salt] [Nonempty V.Salt]

/-- The message that simulated commitments commit to. -/
def dummyMsg (w : ℕ) (V : VoleActTypes) [Inhabited V.Ctx] [Inhabited V.Nf] : ComMsg w V :=
  (default, default, ⟨0, Nat.two_pow_pos w⟩)

/-- **VOLE-ACT** (salted, proof-free variant) with balances of width `w`, with the bindings `b`,
over the primitives `P`, together with its simulator.

* `setup` samples the commitment key and the reference string.
* Issuance (`{#issuance}`, proof-free variant; permits `c = 0`): the Client commits to a fresh
  nullifier, the context and the credit zero; the Moderator draws a salt and signs the tag with
  `is_init` set and the initial balance; the Client checks the signature.
* Presentation (`{#spending}`): the Client checks `spendOk`, draws a new nullifier and opening,
  commits to the change, and proves `spendRel`. The Moderator checks `s < 2 ^ w` and verifies the
  proof, reading off the nullifier and the amount.
* Update: the Moderator rejects `r ≥ 2 ^ w` (`SpendResponse` step 3), and otherwise draws a salt
  and signs the tag of the new commitment with `is_init` unset and the refund; the Client checks
  that `t' + r < 2 ^ w` and verifies the signature.
* The simulator commits to `dummyMsg`, draws a fresh nullifier for every presentation, and
  simulates the proof. It judges responses by the signature check (and `r < 2 ^ w` for updates). -/
noncomputable def voleAct (w : ℕ) (b : Binding) (P : VoleActPrims w V) :
    ActPrivScheme w (voleActTypes V) where
  setup := P.com.keyGen >>= fun ck => P.nizk.setup >>= fun crs => pure (ck, crs)
  keyGen _ := P.sig.keyGen >>= fun keys => pure (keys.1, (keys.1, keys.2))
  issueReq pp _ ctx _ :=
    ProbComp.uniform V.Nf >>= fun nf => P.com.openGen >>= fun o =>
      pure (⟨nf, o, P.com.com pp.1 (comMsg b nf ctx ⟨0, Nat.two_pow_pos w⟩) o⟩,
        P.com.com pp.1 (comMsg b nf ctx ⟨0, Nat.two_pow_pos w⟩) o)
  issue _ sk ctx c req :=
    ProbComp.uniform V.Salt >>= fun salt =>
      P.sig.sign sk.2 (tagMsg b req salt true ctx c) >>= fun σ => pure (some (salt, σ))
  finalizeIssue _ pk ctx c ist resp :=
    if P.sig.verify pk (tagMsg b ist.com resp.1 true ctx c) resp.2 then
      some ⟨ist.nf, 0, ist.opn, ist.com, resp.1, true, c.val, resp.2⟩
    else none
  present pp pk ctx chal cred s :=
    if h : spendOk w b P pp.1 pk ctx cred s then
      ProbComp.uniform V.Nf >>= fun nf' => P.com.openGen >>= fun o' =>
        let c' := P.com.com pp.1 (comMsg b nf' ctx ⟨cred.t + cred.x - s, h.2.change_lt⟩) o'
        P.nizk.prove pp.2 (spendStmt pp.1 pk ctx chal cred s c') (spendWit cred s nf' o') >>=
          fun π =>
            pure (some (⟨nf', cred.t + cred.x - s, o', c', (cred.nf, s, c', π)⟩,
              (cred.nf, s, c', π)))
    else pure none
  verify pp sk ctx chal pres :=
    if pres.2.1 < 2 ^ w ∧
        P.nizk.verify pp.2 ⟨pp.1, sk.1, ctx, chal, pres.1, pres.2.1, pres.2.2.1⟩
          pres.2.2.2 = true then
      some (pres.1, pres.2.1)
    else none
  update _ sk ctx pres r :=
    if hr : r < 2 ^ w then
      ProbComp.uniform V.Salt >>= fun salt =>
        P.sig.sign sk.2 (tagMsg b pres.2.2.1 salt false ctx ⟨r, hr⟩) >>= fun σ =>
          pure (some (r, salt, σ))
    else pure none
  finalizeUpdate _ pk ctx ps u :=
    if h : ps.t' + u.1 < 2 ^ w then
      if P.sig.verify pk
          (tagMsg b ps.com' u.2.1 false ctx ⟨u.1, Nat.lt_of_le_of_lt (Nat.le_add_left _ _) h⟩)
          u.2.2 = true then
        some ⟨ps.nf', ps.t', ps.opn', ps.com', u.2.1, false, u.1, u.2.2⟩
      else none
    else none
  nullifier cred := cred.nf
  balance cred :=
    if h : cred.t + cred.x < 2 ^ w then ⟨cred.t + cred.x, h⟩ else ⟨0, Nat.two_pow_pos w⟩
  refundOf u := u.1
  simSetup := P.com.keyGen >>= fun ck => P.nizk.simSetup >>= fun ct => pure ((ck, ct.1), ct.2)
  simIssueReq pp _ _ _ _ := P.com.openGen >>= fun o => pure (P.com.com pp.1 (dummyMsg w V) o)
  validIssue _ pk ctx c req resp := P.sig.verify pk (tagMsg b req resp.1 true ctx c) resp.2
  simPresent pp td pk ctx chal s :=
    ProbComp.uniform V.Nf >>= fun nf => P.com.openGen >>= fun o =>
      P.nizk.simProve pp.2 td ⟨pp.1, pk, ctx, chal, nf, s, P.com.com pp.1 (dummyMsg w V) o⟩ >>=
        fun π => pure (nf, s, P.com.com pp.1 (dummyMsg w V) o, π)
  validUpdate _ pk ctx pres u :=
    if hu : u.1 < 2 ^ w then
      P.sig.verify pk (tagMsg b pres.2.2.1 u.2.1 false ctx ⟨u.1, hu⟩) u.2.2
    else false

end MoleSpec.Credential
