module

public import MoleSpec.Credential.Security
public import MoleSpec.Credential.VoleAct
import CslibFrontier.Tactic.SuppCases

/-!
# Credit conservation and unissued-context unforgeability for VOLE-ACT

This module bounds `actConservationAdv` (for every balance width `w` with `1 < 2 ^ w`, in particular
`w = 16`, `MoleSpec.U16`) and `actForgeAdv` (for every `w`) for the salted, proof-free VOLE-ACT
scheme with all bindings enabled (`Binding.full`).

The proof runs in three parts:

1. **Offline accounting (`sum_spent_le_of_wits`).** Suppose every accepted presentation comes with
   a valid witness of `spendRel w .full P` (whose `t`, `x`, `s`, `t'` are all below `2 ^ w`), no
   two openings of one commitment disagree, every presented tag was signed by the Moderator, and
   the update tags answer distinct accepted presentations. Distinctness of `(ctx, nf)` across
   accepted presentations and commitment binding make the presented tags pairwise distinct, so the
   sum of their balances `t + x` is at most the sum of the values of all signed tags. Because
   `is_init` forces `t = 0` on initial issuances and binding matches each update tag's `t` to its
   parent presentation's change `t'`, summing `t + x = t' + s` within a single fixed context `ctx`
   cancels the change terms and leaves `spent ≤ granted + refunded`.
2. **Online conservation reduction (`actConservationAdv_voleAct_le`).** First replace the honest
   reference string by the marginal of an arbitrary extraction setup
   `extSetup : ProbComp (V.CRS × ExtTrap)` (separate from `P.nizk.simSetup`, admitting dual-mode
   NIZKs), paying `distAdvantage P.nizk.setup (Prod.fst <$> extSetup)` for `consCrsDist`. Then run
   the Moderator around the signing oracle of `sigGame` while recording `ConsLog` (`consLogRed`).
   A violation of conservation implies that either an accepted proof escapes the extractor
   (`consKsReduction`, outputting at most `q` proofs for a `q`-query adversary), an extracted
   witness carries a signature on an unsigned tag (`consSigReduction`, making at most `q` signing
   queries), or two extracted openings collide (`consBindReduction`).
3. **Online unissued-context unforgeability (`actForgeAdv_voleAct_le`).** To catch `s = 0`
   forgeries and `s = 0 → refund` bootstrapping even if a later `refund` in the same context draws
   a colliding salt (e.g., `V.Salt = Unit`), `forgeHandler` extracts on each accepted `spend`
   against the tags signed *so far* and, in the stopping variant (`stop = true`), stops querying
   the signing oracle once a forgery is recorded. An `IdenticalUntilBad` step equates the capture
   probabilities of the non-stopping and stopping runs, giving a three-term bound
   (`distAdvantage + ksAdv + sigUfAdv`) with no `bindAdv`, no `1 < 2 ^ w`, and reusing
   `consKsReduction`.

The extraction, forgery-search, collision-search, and reference-string-hop helpers in this module
are also shared with `MoleSpec.Credential.Discharge.Revocation`.

## Main definitions

* `MoleSpec.Credential.ConsLog`: the Moderator's transcript.
* `MoleSpec.Credential.consCrsDist`, `MoleSpec.Credential.consKsReduction`,
  `MoleSpec.Credential.consSigReduction`, `MoleSpec.Credential.consBindReduction`: the four
  explicit reductions for conservation.
* `MoleSpec.Credential.forgeCrsDist`, `MoleSpec.Credential.forgeSigReduction`: the explicit
  reductions for `H2` (sharing `consKsReduction`).

## Main results

* `MoleSpec.Credential.sum_spent_le_of_wits`: the offline conservation inequality.
* `MoleSpec.Credential.actConservationAdv_voleAct_le`: the concrete bound on
  `actConservationAdv` for VOLE-ACT.
* `MoleSpec.Credential.actForgeAdv_voleAct_le`: the concrete three-term bound on `actForgeAdv` for
  VOLE-ACT.
* `MoleSpec.Credential.isQueryBounded_consSigReduction`,
  `MoleSpec.Credential.isQueryBounded_forgeSigReduction`,
  `MoleSpec.Credential.length_le_of_mem_support_consKsReduction`: query and proof-count bounds.
-/

@[expose] public section

namespace MoleSpec.Credential

open Cslib Cslib.Crypto Cslib.Probability Cslib.Crypto.Protocols

/-! ### Lists -/

/-- The sum of a function with natural values over a list is monotone in the list, up to
reordering. -/
private theorem sum_map_le_of_subperm {α : Type} {l₁ l₂ : List α} (h : l₁.Subperm l₂)
    (f : α → ℕ) : (l₁.map f).sum ≤ (l₂.map f).sum := by
  obtain ⟨l, hperm, hsub⟩ := h
  rw [← (hperm.map f).sum_eq]
  exact (hsub.map f).sum_le_sum fun _ _ => Nat.zero_le _

/-- Clearing the entry `some a` of a list of optional values removes one copy of `g a` from the
images of its entries. -/
private theorem perm_filterMap_set_none {α β : Type} (g : α → β) (a : α) :
    ∀ (l : List (Option α)) (h : ℕ), l[h]? = some (some a) →
      (g a :: (l.set h none).filterMap (Option.map g)).Perm (l.filterMap (Option.map g))
  | [], h, hl => by simp at hl
  | x :: l, 0, hl => by
    obtain rfl : x = some a := by simpa using hl
    simp
  | x :: l, h + 1, hl => by
    have ih := perm_filterMap_set_none g a l h (by simpa using hl)
    cases x with
    | none => simpa using ih
    | some b =>
      simp only [List.set_cons_succ, List.filterMap_cons, Option.map_some]
      exact (List.Perm.swap _ _ _).trans (ih.cons _)

variable {V : VoleActTypes}

/-! ### The transcript of a Moderator -/

/-- What the Moderator of the reduction remembers: its public key, its books, the tags it had
signed, newest first, and the statements and proofs of the presentations it accepted, newest
first. -/
structure ConsLog (w : ℕ) (V : VoleActTypes) where
  /-- The Moderator's public key. -/
  pk : V.SPK
  /-- The Moderator's books. -/
  ledger : Ledger (voleActTypes V)
  /-- The tags the Moderator had signed. -/
  tags : List (TagMsg w V)
  /-- The statements and proofs of the accepted presentations. -/
  spends : List (SpendStmt V × V.Pi)

/-- The amount of a signed tag, counted when the tag has the flag `isInit` and the context
`ctx`. -/
def tagCredit {w : ℕ} [DecidableEq V.Ctx] (isInit : Bool) (ctx : V.Ctx) (τ : TagMsg w V) : ℕ :=
  if τ.2.2.1 = isInit ∧ τ.2.2.2.1 = ctx then τ.2.2.2.2.val else 0

/-- The context and the commitment of every tag signed in an update. -/
def refundKeys {w : ℕ} (tags : List (TagMsg w V)) : List (V.Ctx × V.Com) :=
  (tags.filter fun τ => !τ.2.2.1).map fun τ => (τ.2.2.2.1, τ.1)

/-- The context and the new commitment of every accepted presentation that awaits its
update. -/
def pendingKeys (pending : List (Option (V.Ctx × VPres V))) : List (V.Ctx × V.Com) :=
  pending.filterMap (Option.map fun cp => (cp.1, cp.2.2.2.1))

/-! ### Extracted witnesses -/

/-- A commitment together with a `w`-bit message and an opening for it. -/
abbrev Opening (w : ℕ) (V : VoleActTypes) : Type := V.Com × ComMsg w V × V.Opn

/-- The `w`-bit tag of the Credential that a valid witness presents: the tag on which the witness
holds a signature. -/
def inTag [Inhabited V.Ctx] {w : ℕ} (P : VoleActPrims w V)
    (p : TrueStatement (spendRel w .full P)) : TagMsg w V :=
  (P.com.com p.val.1.ck (p.val.1.nf, p.val.1.ctx, ⟨p.val.2.t, p.property.t_lt⟩) p.val.2.opn,
    p.val.2.salt, p.val.2.isInit, p.val.1.ctx, ⟨p.val.2.x, p.property.x_lt⟩)

/-- The opening of the commitment of the Credential that a valid witness presents. -/
def inOpening [Inhabited V.Ctx] {w : ℕ} (P : VoleActPrims w V)
    (p : TrueStatement (spendRel w .full P)) : Opening w V :=
  (P.com.com p.val.1.ck (p.val.1.nf, p.val.1.ctx, ⟨p.val.2.t, p.property.t_lt⟩) p.val.2.opn,
    (p.val.1.nf, p.val.1.ctx, ⟨p.val.2.t, p.property.t_lt⟩), p.val.2.opn)

/-- The opening of the new commitment of a presentation that a valid witness names. -/
def outOpening [Inhabited V.Ctx] {w : ℕ} {P : VoleActPrims w V}
    (p : TrueStatement (spendRel w .full P)) : Opening w V :=
  (p.val.1.com', (p.val.2.nf', p.val.1.ctx, ⟨p.val.2.t', p.property.t'_lt⟩), p.val.2.opn')

/-- Every opening that a list of valid statement-witness pairs names. -/
def openings [Inhabited V.Ctx] {w : ℕ} (P : VoleActPrims w V)
    (wits : List (TrueStatement (spendRel w .full P))) : List (Opening w V) :=
  wits.map (inOpening P) ++ wits.map outOpening

/-- The statements whose proofs the extractor opens, each paired with its valid witness and proof
of `spendRel w .full P`. -/
def extractWits {ExtTrap : Type} [Inhabited V.Ctx] [DecidableEq V.Com] (w : ℕ)
    (P : VoleActPrims w V) (E : Extractor V.CRS ExtTrap (SpendStmt V) (SpendWit V) V.Pi)
    (crs : V.CRS) (td : ExtTrap) (spends : List (SpendStmt V × V.Pi)) :
    List (TrueStatement (spendRel w .full P)) :=
  spends.filterMap fun x =>
    (E crs td x.1 x.2).bind fun wt =>
      if h : spendRel w .full P wt x.1 then some ⟨(x.1, wt), h⟩ else none

/-- The statement of an extracted witness was accepted with some proof. -/
theorem of_mem_extractWits {ExtTrap : Type} [Inhabited V.Ctx] [DecidableEq V.Com] {w : ℕ}
    {P : VoleActPrims w V} {E : Extractor V.CRS ExtTrap (SpendStmt V) (SpendWit V) V.Pi}
    {crs : V.CRS} {td : ExtTrap} {spends : List (SpendStmt V × V.Pi)}
    {p : TrueStatement (spendRel w .full P)} (hp : p ∈ extractWits w P E crs td spends) :
    ∃ π, (p.val.1, π) ∈ spends := by
  obtain ⟨x, hx, hpx⟩ := List.mem_filterMap.mp hp
  obtain ⟨wt, -, hwt⟩ := Option.bind_eq_some_iff.mp hpx
  split at hwt
  next hrel =>
    obtain rfl : (⟨(x.1, wt), hrel⟩ : TrueStatement (spendRel w .full P)) = p :=
      Option.some.inj hwt
    exact ⟨x.2, hx⟩
  next => exact absurd hwt (by simp)

/-- If every accepted proof verifies and none escapes the extractor, the extractor finds a
valid witness for every accepted statement, in order. -/
theorem map_fst_extractWits {ExtTrap : Type} [Inhabited V.Ctx] [DecidableEq V.Com] (w : ℕ)
    (P : VoleActPrims w V) (E : Extractor V.CRS ExtTrap (SpendStmt V) (SpendWit V) V.Pi)
    (crs : V.CRS) (td : ExtTrap) :
    ∀ spends : List (SpendStmt V × V.Pi),
      (∀ x ∈ spends, P.nizk.verify crs x.1 x.2 = true) →
      (spends.any fun x => Escapes P.nizk E (spendRel w .full P) crs td x.1 x.2) = false →
      (extractWits w P E crs td spends).map (fun p => p.val.1) = spends.map Prod.fst
  | [], _, _ => rfl
  | x :: spends, hverify, hks => by
    simp only [List.any_cons, Bool.or_eq_false_iff] at hks
    have ih := map_fst_extractWits w P E crs td spends
      (fun y hy => hverify y (List.mem_cons_of_mem _ hy)) hks.2
    have hx := hks.1
    simp only [Escapes, hverify x List.mem_cons_self, Bool.true_and, Bool.not_eq_false',
      Option.any_eq_true, decide_eq_true_eq] at hx
    obtain ⟨wt, hwt, hrel⟩ := hx
    simp only [extractWits, List.filterMap_cons, hwt, Option.bind_some, dite_eq_left hrel,
      List.map_cons] at ih ⊢
    rw [ih]

/-! ### Forgeries and collisions among the extracted witnesses -/

/-- The first extracted witness, if any, that presents a Credential whose tag is not among the
signed tags, as that tag with the signature the witness holds on it. -/
def findForgery [Inhabited V.Ctx] [DecidableEq V.Com] [DecidableEq V.Salt] [DecidableEq V.Ctx]
    {w : ℕ} (P : VoleActPrims w V) (tags : List (TagMsg w V))
    (wits : List (TrueStatement (spendRel w .full P))) : Option (TagMsg w V × V.Sg) :=
  (wits.map fun p => (inTag P p, p.val.2.sig)).find? fun c => decide (c.1 ∉ tags)

/-- Without a forgery, every extracted witness presents a signed tag. -/
theorem mem_of_findForgery_eq_none [Inhabited V.Ctx] [DecidableEq V.Com] [DecidableEq V.Salt]
    [DecidableEq V.Ctx] {w : ℕ} {P : VoleActPrims w V} {tags : List (TagMsg w V)}
    {wits : List (TrueStatement (spendRel w .full P))}
    (h : findForgery P tags wits = none) : ∀ p ∈ wits, inTag P p ∈ tags := by
  intro p hp
  have := List.find?_eq_none.mp h (inTag P p, p.val.2.sig) (List.mem_map.mpr ⟨p, hp, rfl⟩)
  simpa using this

/-- A forgery is the tag of an extracted witness with the signature the witness holds, and the
tag is not a signed tag. -/
theorem of_findForgery_eq_some [Inhabited V.Ctx] [DecidableEq V.Com] [DecidableEq V.Salt]
    [DecidableEq V.Ctx] {w : ℕ} {P : VoleActPrims w V} {tags : List (TagMsg w V)}
    {wits : List (TrueStatement (spendRel w .full P))} {c : TagMsg w V × V.Sg}
    (h : findForgery P tags wits = some c) :
    (∃ p ∈ wits, c = (inTag P p, p.val.2.sig)) ∧ c.1 ∉ tags := by
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some h)
  exact ⟨⟨p, hp, rfl⟩, by simpa using List.find?_some h⟩

/-- The first pair of openings, if any, of one commitment to two different messages. -/
def findCollision [DecidableEq V.Com] [DecidableEq V.Nf] [DecidableEq V.Ctx] {w : ℕ}
    (os : List (Opening w V)) : Option (Commitment.BindingCollision (ComMsg w V) V.Com V.Opn) :=
  ((os.product os).find? fun ab => decide (ab.1.1 = ab.2.1 ∧ ab.1.2.1 ≠ ab.2.2.1)).map fun ab =>
    ⟨ab.1.1, ab.1.2.1, ab.1.2.2, ab.2.2.1, ab.2.2.2⟩

/-- Without a collision, two openings of one commitment are to the same message. -/
theorem eq_of_findCollision_eq_none [DecidableEq V.Com] [DecidableEq V.Nf] [DecidableEq V.Ctx]
    {w : ℕ} {os : List (Opening w V)} (h : findCollision os = none) :
    ∀ a ∈ os, ∀ b ∈ os, a.1 = b.1 → a.2.1 = b.2.1 := by
  intro a ha b hb hab
  have := List.find?_eq_none.mp (Option.map_eq_none_iff.mp h) (a, b)
    (List.mem_product.mpr ⟨ha, hb⟩)
  simpa [hab] using this

/-- A collision among openings that are all valid under the key `ck` wins the binding
experiment for `ck`. -/
theorem isBindingCollision_of_findCollision [DecidableEq V.Com] [DecidableEq V.Nf]
    [DecidableEq V.Ctx] {w : ℕ} (P : VoleActPrims w V) (hM : ∃ m₀ m₁ : ComMsg w V, m₀ ≠ m₁)
    (ck : V.CK) {os : List (Opening w V)}
    {c : Commitment.BindingCollision (ComMsg w V) V.Com V.Opn}
    (hvalid : ∀ o ∈ os, P.com.com ck o.2.1 o.2.2 = o.1) (h : findCollision os = some c) :
    (P.com.toScheme hM).isBindingCollision ck c = true := by
  obtain ⟨ab, hfind, rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨ha, hb⟩ := List.mem_product.mp (List.mem_of_find?_eq_some hfind)
  have hab := List.find?_some hfind
  simp only [decide_eq_true_eq] at hab
  simp only [Commitment.Scheme.isBindingCollision, HashCommitment.toScheme, hvalid _ ha,
    hvalid _ hb, hab.1, Bool.and_eq_true, decide_eq_true_eq, and_true]
  exact hab.2

/-! ### The accounting -/

/-- The value of the signed tags of a context, when a tag signed in an update is worth its
refund plus `credit` of its commitment: the credits granted, the credits refunded, and `credit`
of the commitments of the updates. -/
private theorem sum_map_tagValue {w : ℕ} [DecidableEq V.Ctx] (ctx : V.Ctx) (credit : V.Com → ℕ) :
    ∀ tags : List (TagMsg w V),
      (tags.map fun τ =>
          if τ.2.2.2.1 = ctx then τ.2.2.2.2.val + (if τ.2.2.1 = true then 0 else credit τ.1)
          else 0).sum =
        (tags.map (tagCredit true ctx)).sum + (tags.map (tagCredit false ctx)).sum +
          ((refundKeys tags).map fun k => if k.1 = ctx then credit k.2 else 0).sum
  | [] => rfl
  | (c, salt, isInit, ctx', x) :: tags => by
    have ih := sum_map_tagValue ctx credit tags
    simp only [refundKeys] at ih
    cases isInit <;> by_cases hctx : ctx' = ctx <;>
      simp [refundKeys, tagCredit, hctx, ih] <;> omega

/-- **The accounting behind conservation.** Take valid statement-witness pairs for
`spendRel w .full P` such that the nullifiers of each context are pairwise distinct, no two
openings named by the witnesses open one commitment to different messages, every witness presents
a signed tag, and the tags signed in updates answer distinct presentations, each carrying the
context and the new commitment of its presentation. Then in any fixed context `ctx` the credits
spent do not exceed the amounts of the tags signed there. -/
theorem sum_spent_le_of_wits [Inhabited V.Ctx] [DecidableEq V.Ctx] {w : ℕ}
    {P : VoleActPrims w V} {wits : List (TrueStatement (spendRel w .full P))}
    {tags : List (TagMsg w V)}
    (hnf : (wits.map fun p => (p.val.1.ctx, p.val.1.nf)).Nodup)
    (hbind : ∀ a ∈ openings P wits, ∀ b ∈ openings P wits, a.1 = b.1 → a.2.1 = b.2.1)
    (hforge : ∀ p ∈ wits, inTag P p ∈ tags)
    (href : (refundKeys tags).Subperm (wits.map fun p => (p.val.1.ctx, p.val.1.com')))
    (ctx : V.Ctx) :
    (wits.map fun p => if p.val.1.ctx = ctx then p.val.1.s else 0).sum ≤
      (tags.map (tagCredit true ctx)).sum + (tags.map (tagCredit false ctx)).sum := by
  classical
  have hin (p) (hp : p ∈ wits) : inOpening P p ∈ openings P wits :=
    List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨p, hp, rfl⟩))
  have hout (p) (hp : p ∈ wits) : outOpening p ∈ openings P wits :=
    List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨p, hp, rfl⟩))
  -- The credit a commitment carries: the credit `t'` of the first presentation that names it
  -- as its new commitment. Every presentation that names it has that credit.
  let credit : V.Com → ℕ := fun c =>
    ((wits.find? fun p => decide (p.val.1.com' = c)).map fun p => p.val.2.t').getD 0
  have hcredit (p) (hp : p ∈ wits) : credit p.val.1.com' = p.val.2.t' := by
    cases hfind : wits.find? fun q => decide (q.val.1.com' = p.val.1.com') with
    | none => simpa using List.find?_eq_none.mp hfind p hp
    | some q =>
      have hq : q.val.1.com' = p.val.1.com' := by simpa using List.find?_some hfind
      have hmsg := hbind _ (hout q (List.mem_of_find?_eq_some hfind)) _ (hout p hp) hq
      simp only [credit, hfind, Option.map_some, Option.getD_some]
      exact congrArg (fun m : ComMsg w V => m.2.2.val) hmsg
  -- The value of a tag in the context: its amount, plus the credit of its commitment if it
  -- was signed in an update.
  let value : TagMsg w V → ℕ := fun τ =>
    if τ.2.2.2.1 = ctx then τ.2.2.2.2.val + (if τ.2.2.1 = true then 0 else credit τ.1) else 0
  -- A witness presents a Credential of balance `t + x`, the value of its tag.
  have hvalue (p) (hp : p ∈ wits) :
      value (inTag P p) = if p.val.1.ctx = ctx then p.val.2.t + p.val.2.x else 0 := by
    simp only [value, inTag]
    by_cases hctx : p.val.1.ctx = ctx
    · simp only [ite_eq_left hctx]
      cases hinit : p.val.2.isInit with
      | true =>
        have := p.property.init_zero hinit
        simp only [ite_true]
        omega
      | false =>
        -- The tag was signed in an update, which answered a presentation `q` with the same
        -- new commitment: the witness presents the Credential that `q` committed to.
        have hmem : (p.val.1.ctx,
            P.com.com p.val.1.ck (p.val.1.nf, p.val.1.ctx, ⟨p.val.2.t, p.property.t_lt⟩)
              p.val.2.opn) ∈ refundKeys tags :=
          List.mem_map.mpr ⟨inTag P p,
            List.mem_filter.mpr ⟨hforge p hp, by simp [inTag, hinit]⟩, rfl⟩
        obtain ⟨q, hq, hkey⟩ := List.mem_map.mp (href.subset hmem)
        have hcom : q.val.1.com' =
            P.com.com p.val.1.ck (p.val.1.nf, p.val.1.ctx, ⟨p.val.2.t, p.property.t_lt⟩)
              p.val.2.opn :=
          congrArg Prod.snd hkey
        have hmsg := hbind _ (hout q hq) _ (hin p hp) hcom
        have ht : q.val.2.t' = p.val.2.t := congrArg (fun m : ComMsg w V => m.2.2.val) hmsg
        simp only [Bool.false_eq_true, ite_false, ← hcom, hcredit q hq, ht]
        omega
    · simp only [ite_eq_right hctx]
  -- The witnesses present pairwise distinct tags, all of them signed.
  have hnodup : (wits.map (inTag P)).Nodup := by
    refine List.Nodup.map_on (fun p hp q hq hpq => ?_) (List.Nodup.of_map _ hnf)
    have hcom : (inTag P p).1 = (inTag P q).1 := congrArg Prod.fst hpq
    have hmsg := hbind _ (hin p hp) _ (hin q hq) hcom
    exact List.inj_on_of_nodup_map hnf hp hq
      (Prod.ext (congrArg (fun m : ComMsg w V => m.2.1) hmsg)
        (congrArg (fun m : ComMsg w V => m.1) hmsg))
  have hsubset : wits.map (inTag P) ⊆ tags := fun τ hτ => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hτ
    exact hforge p hp
  have hle : ((wits.map (inTag P)).map value).sum ≤ (tags.map value).sum :=
    sum_map_le_of_subperm (List.subperm_of_subset hnodup hsubset) value
  -- The updates answer distinct presentations, so the credits of their commitments add up to
  -- at most the credits `t'` of the presentations.
  have hrefund : ((refundKeys tags).map fun k => if k.1 = ctx then credit k.2 else 0).sum ≤
      (wits.map fun p => if p.val.1.ctx = ctx then p.val.2.t' else 0).sum := by
    refine (sum_map_le_of_subperm href _).trans (le_of_eq ?_)
    rw [List.map_map]
    refine congrArg List.sum (List.map_congr_left fun p hp => ?_)
    simp only [Function.comp_apply, hcredit p hp]
  -- Each presentation spends `s` and leaves `t'` out of a balance `t + x`.
  have hsplit : (wits.map fun p => if p.val.1.ctx = ctx then p.val.1.s else 0).sum +
      (wits.map fun p => if p.val.1.ctx = ctx then p.val.2.t' else 0).sum =
        ((wits.map (inTag P)).map value).sum := by
    rw [← List.sum_map_add, List.map_map]
    refine congrArg List.sum (List.map_congr_left fun p hp => ?_)
    have := p.property.sum_eq rfl
    simp only [Function.comp_apply, hvalue p hp]
    split <;> omega
  have htags : (tags.map value).sum = _ := sum_map_tagValue ctx credit tags
  omega

/-! ### The transcript is consistent with the books -/

namespace ConsLog

section Transitions

variable {w : ℕ} [DecidableEq V.Ctx]

/-- The transcript after an initial issuance of `c` credits in context `ctx` on the request
`req`, signed with the salt `salt`. -/
def issue (ρ : ConsLog w V) (ctx : V.Ctx) (c : Balance w) (req : V.Com) (salt : V.Salt) :
    ConsLog w V :=
  { ρ with
    ledger := ρ.ledger.grant ctx c.val
    tags := (req, salt, true, ctx, c) :: ρ.tags }

/-- The statement the Moderator verifies for a presentation. -/
def stmt (ρ : ConsLog w V) (ck : V.CK) (ctx : V.Ctx) (chal : V.Chal) (pres : VPres V) :
    SpendStmt V :=
  ⟨ck, ρ.pk, ctx, chal, pres.1, pres.2.1, pres.2.2.1⟩

/-- The Moderator accepts a presentation when its spend is below `2 ^ w`, its proof verifies, it
states the amount asked for, and its nullifier is fresh in its context. -/
def Accepts (ρ : ConsLog w V) (P : VoleActPrims w V) (ck : V.CK) (crs : V.CRS) (ctx : V.Ctx)
    (chal : V.Chal) (s : ℕ) (pres : VPres V) : Prop :=
  (pres.2.1 < 2 ^ w ∧ P.nizk.verify crs (ρ.stmt ck ctx chal pres) pres.2.2.2 = true) ∧
    pres.2.1 = s ∧ (ctx, pres.1) ∉ ρ.ledger.seen

instance [DecidableEq V.Nf] (ρ : ConsLog w V) (P : VoleActPrims w V) (ck : V.CK) (crs : V.CRS)
    (ctx : V.Ctx) (chal : V.Chal) (s : ℕ) (pres : VPres V) :
    Decidable (ρ.Accepts P ck crs ctx chal s pres) := by
  unfold Accepts
  infer_instance

/-- The transcript after an accepted presentation. -/
def spend (ρ : ConsLog w V) (ck : V.CK) (ctx : V.Ctx) (chal : V.Chal) (s : ℕ) (pres : VPres V) :
    ConsLog w V :=
  { ρ with
    ledger := ρ.ledger.accept ctx pres.1 s pres
    spends := (ρ.stmt ck ctx chal pres, pres.2.2.2) :: ρ.spends }

/-- The transcript after the update of the presentation `pres` with handle `h`, with a `w`-bit
refund of `r` credits, signed with the salt `salt`. -/
def refund (ρ : ConsLog w V) (h : ℕ) (ctx : V.Ctx) (pres : VPres V) (r : Balance w)
    (salt : V.Salt) : ConsLog w V :=
  { ρ with
    ledger := ρ.ledger.refund h ctx r.val
    tags := (pres.2.2.1, salt, false, ctx, r) :: ρ.tags }

/-- **The transcript explains the books.** In every context, the credits granted and refunded
are the amounts of the tags signed at issuance and in updates, every initial-issuance tag lies in
a context with positive `issuedCount`, and the credits spent are the amounts of the accepted
statements. The nullifier store lists the nullifiers of the accepted statements without repetition,
pending presentations plus signed updates account for the accepted statements, and every accepted
statement uses `(ck, ρ.pk)` with a verifying proof under `crs`. -/
structure Sound (P : VoleActPrims w V) (ck : V.CK) (crs : V.CRS) (ρ : ConsLog w V) :
    Prop where
  /-- The credits granted are the amounts of the tags signed at issuance. -/
  granted : ∀ ctx, ρ.ledger.granted ctx = (ρ.tags.map (tagCredit true ctx)).sum
  /-- Every tag signed at initial issuance comes from a context with `issuedCount > 0`. -/
  issued : ∀ τ ∈ ρ.tags, τ.2.2.1 = true → 0 < ρ.ledger.issuedCount τ.2.2.2.1
  /-- The credits refunded are the amounts of the tags signed in updates. -/
  refunded : ∀ ctx, ρ.ledger.refunded ctx = (ρ.tags.map (tagCredit false ctx)).sum
  /-- The credits spent are the amounts of the accepted statements. -/
  spent : ∀ ctx,
    ρ.ledger.spent ctx = (ρ.spends.map fun x => if x.1.ctx = ctx then x.1.s else 0).sum
  /-- The nullifier store lists the nullifiers of the accepted statements. -/
  seen : ρ.ledger.seen = ρ.spends.map fun x => (x.1.ctx, x.1.nf)
  /-- No nullifier is accepted twice in one context. -/
  nodup : ρ.ledger.seen.Nodup
  /-- Pending presentations and signed updates account for the accepted statements. -/
  pending : (pendingKeys ρ.ledger.pending ++ refundKeys ρ.tags).Perm
    (ρ.spends.map fun x => (x.1.ctx, x.1.com'))
  /-- Every accepted statement is for the right keys, and its proof verifies. -/
  valid : ∀ x ∈ ρ.spends, x.1.ck = ck ∧ x.1.pk = ρ.pk ∧ P.nizk.verify crs x.1 x.2 = true

variable {P : VoleActPrims w V} {ck : V.CK} {crs : V.CRS} {ρ : ConsLog w V}

/-- The transcript of a Moderator that has done nothing yet explains its books. -/
private theorem sound_empty (P : VoleActPrims w V) (ck : V.CK) (crs : V.CRS) (pk : V.SPK) :
    Sound P ck crs (⟨pk, Ledger.empty, [], []⟩ : ConsLog w V) where
  granted _ := rfl
  issued _ hτ := absurd hτ List.not_mem_nil
  refunded _ := rfl
  spent _ := rfl
  seen := rfl
  nodup := List.nodup_nil
  pending := List.Perm.refl _
  valid _ hx := absurd hx List.not_mem_nil

/-- An initial issuance keeps the transcript consistent with the books. -/
private theorem Sound.issue (hρ : ρ.Sound P ck crs) (ctx : V.Ctx) (c : Balance w) (req : V.Com)
    (salt : V.Salt) : (ρ.issue ctx c req salt).Sound P ck crs where
  granted ctx' := by
    simp only [ConsLog.issue, Ledger.grant, Function.update_apply, List.map_cons, List.sum_cons,
      tagCredit, hρ.granted]
    by_cases h : ctx' = ctx
    · subst h
      simp only [and_self, ite_true]
      omega
    · simp only [h, Ne.symm h, and_false, ite_false, Nat.zero_add]
  issued τ hτ hinit := by
    simp only [ConsLog.issue, Ledger.grant, Function.update_apply]
    rcases List.mem_cons.mp hτ with rfl | hτ
    · simp only [ite_true]
      omega
    · have hpos := hρ.issued τ hτ hinit
      split <;> omega
  refunded ctx' := by
    simp only [ConsLog.issue, Ledger.grant, List.map_cons, List.sum_cons, tagCredit, hρ.refunded,
      Bool.true_eq_false, false_and, ite_false, Nat.zero_add]
  spent := hρ.spent
  seen := hρ.seen
  nodup := hρ.nodup
  pending := hρ.pending
  valid := hρ.valid

/-- An accepted presentation keeps the transcript consistent with the books. -/
private theorem Sound.spend (hρ : ρ.Sound P ck crs) {ctx : V.Ctx} {chal : V.Chal} {s : ℕ}
    {pres : VPres V} (hacc : ρ.Accepts P ck crs ctx chal s pres) :
    (ρ.spend ck ctx chal s pres).Sound P ck crs where
  granted := hρ.granted
  issued := hρ.issued
  refunded := hρ.refunded
  spent ctx' := by
    simp only [ConsLog.spend, Ledger.accept, Function.update_apply, List.map_cons, List.sum_cons,
      ConsLog.stmt, hρ.spent, hacc.2.1]
    by_cases h : ctx' = ctx
    · subst h
      simp only [ite_true]
      omega
    · simp only [h, Ne.symm h, ite_false, Nat.zero_add]
  seen := congrArg (List.cons (ctx, pres.1)) hρ.seen
  nodup := List.nodup_cons.mpr ⟨hacc.2.2, hρ.nodup⟩
  pending := by
    simp only [ConsLog.spend, Ledger.accept, pendingKeys, List.filterMap_append,
      List.filterMap_cons, List.filterMap_nil, Option.map_some, List.map_cons, ConsLog.stmt,
      List.append_assoc, List.singleton_append]
    exact List.perm_middle.trans (hρ.pending.cons _)
  valid x hx := by
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨rfl, rfl, hacc.1.2⟩
    · exact hρ.valid x hx

/-- An update keeps the transcript consistent with the books. -/
private theorem Sound.refund (hρ : ρ.Sound P ck crs) {h : ℕ} {ctx : V.Ctx} {pres : VPres V}
    (hpend : ρ.ledger.pending[h]? = some (some (ctx, pres))) (r : Balance w) (salt : V.Salt) :
    (ρ.refund h ctx pres r salt).Sound P ck crs where
  granted ctx' := by
    simp only [ConsLog.refund, Ledger.refund, List.map_cons, List.sum_cons, tagCredit,
      hρ.granted, Bool.false_eq_true, false_and, ite_false, Nat.zero_add]
  issued τ hτ hinit := by
    rcases List.mem_cons.mp hτ with rfl | hτ
    · exact Bool.noConfusion hinit
    · exact hρ.issued τ hτ hinit
  refunded ctx' := by
    simp only [ConsLog.refund, Ledger.refund, Function.update_apply, List.map_cons,
      List.sum_cons, tagCredit, hρ.refunded]
    by_cases h : ctx' = ctx
    · subst h
      simp only [and_self, ite_true]
      omega
    · simp only [h, Ne.symm h, and_false, ite_false, Nat.zero_add]
  spent := hρ.spent
  seen := hρ.seen
  nodup := hρ.nodup
  pending := by
    have hset := perm_filterMap_set_none (fun cp : V.Ctx × VPres V => (cp.1, cp.2.2.2.1))
      (ctx, pres) ρ.ledger.pending h hpend
    simp only [ConsLog.refund, Ledger.refund, pendingKeys, refundKeys, List.filter_cons,
      Bool.not_false, ite_true, List.map_cons]
    exact List.perm_middle.trans ((hset.append_right _).trans hρ.pending)
  valid := hρ.valid

/-- In a context with no initial issuance and no accepted presentation yet, no signed tag carries
that context (initial tags are ruled out by `issuedCount = 0`, and update tags by `pending` and
`seen`). -/
private theorem Sound.no_tag_of_unissued (hρ : ρ.Sound P ck crs) {ctx : V.Ctx}
    (hiss : ρ.ledger.issuedCount ctx = 0) (hno : ¬ρ.ledger.HasAccepted ctx) :
    ∀ τ ∈ ρ.tags, τ.2.2.2.1 ≠ ctx := by
  intro τ hτ hctx
  cases hinit : τ.2.2.1 with
  | true =>
    have hpos := hρ.issued τ hτ hinit
    rw [hctx, hiss] at hpos
    omega
  | false =>
    have hmem : (τ.2.2.2.1, τ.1) ∈ refundKeys ρ.tags :=
      List.mem_map.mpr ⟨τ, List.mem_filter.mpr ⟨hτ, by simp [hinit]⟩, rfl⟩
    have hsp := hρ.pending.subset (List.mem_append_right _ hmem)
    obtain ⟨x, hx, hkey⟩ := List.mem_map.mp hsp
    have hxctx : x.1.ctx = ctx := (congrArg Prod.fst hkey).trans hctx
    refine hno ⟨x.1.nf, ?_⟩
    rw [hρ.seen, ← hxctx]
    exact List.mem_map.mpr ⟨x, hx, rfl⟩

end Transitions

/-! ### What the trapdoor finds in a transcript -/

section Events

variable {ExtTrap : Type} [Inhabited V.Ctx] [DecidableEq V.Com] [DecidableEq V.Ctx]
  [DecidableEq V.Nf] [DecidableEq V.Salt] {w : ℕ} {P : VoleActPrims w V}
  {E : Extractor V.CRS ExtTrap (SpendStmt V) (SpendWit V) V.Pi} {ck : V.CK} {crs : V.CRS}
  {td : ExtTrap} {ρ : ConsLog w V}

/-- Whether some accepted proof escapes the extractor. -/
def escapes (w : ℕ) (P : VoleActPrims w V)
    (E : Extractor V.CRS ExtTrap (SpendStmt V) (SpendWit V) V.Pi) (crs : V.CRS) (td : ExtTrap)
    (ρ : ConsLog w V) : Bool :=
  ρ.spends.any fun x => Escapes P.nizk E (spendRel w .full P) crs td x.1 x.2

/-- A tag with a signature, found in an extracted witness, that the Moderator never signed. -/
def forgery (w : ℕ) (P : VoleActPrims w V)
    (E : Extractor V.CRS ExtTrap (SpendStmt V) (SpendWit V) V.Pi) (crs : V.CRS) (td : ExtTrap)
    (ρ : ConsLog w V) : Option (TagMsg w V × V.Sg) :=
  findForgery P ρ.tags (extractWits w P E crs td ρ.spends)

/-- Two openings of one commitment to different messages, found among the extracted
witnesses. -/
def collision (w : ℕ) (P : VoleActPrims w V)
    (E : Extractor V.CRS ExtTrap (SpendStmt V) (SpendWit V) V.Pi) (crs : V.CRS) (td : ExtTrap)
    (ρ : ConsLog w V) : Option (Commitment.BindingCollision (ComMsg w V) V.Com V.Opn) :=
  findCollision (openings P (extractWits w P E crs td ρ.spends))

/-- **Conservation, offline.** If the transcript explains the books, no accepted proof escapes
the extractor, no extracted witness holds a signature on a tag that was never signed, and no two
extracted openings collide, then credit is conserved in every context. -/
theorem Sound.conserved (hρ : ρ.Sound P ck crs) (hks : ρ.escapes w P E crs td = false)
    (hforge : ρ.forgery w P E crs td = none) (hbind : ρ.collision w P E crs td = none)
    (ctx : V.Ctx) : ρ.ledger.Conserved ctx := by
  have hfst := map_fst_extractWits w P E crs td ρ.spends (fun x hx => (hρ.valid x hx).2.2) hks
  have hmap {α : Type} (f : SpendStmt V → α) :
      (extractWits w P E crs td ρ.spends).map (fun p => f p.val.1) =
        ρ.spends.map fun x => f x.1 := by
    have := congrArg (List.map f) hfst
    simpa only [List.map_map, Function.comp_def] using this
  have hle := sum_spent_le_of_wits (ctx := ctx) (tags := ρ.tags)
    (by rw [hmap fun st => (st.ctx, st.nf), ← hρ.seen]; exact hρ.nodup)
    (eq_of_findCollision_eq_none hbind) (mem_of_findForgery_eq_none hforge)
    (by
      rw [hmap fun st => (st.ctx, st.com')]
      exact (List.sublist_append_right _ _).subperm.trans hρ.pending.subperm)
  rw [hmap fun st => if st.ctx = ctx then st.s else 0, ← hρ.spent, ← hρ.granted,
    ← hρ.refunded] at hle
  exact hle

omit [DecidableEq V.Nf] in
/-- A forgery found in a consistent transcript is a valid signature, under the Moderator's
key, on a tag the Moderator never signed. -/
private theorem Sound.verify_forgery (hρ : ρ.Sound P ck crs) {c : TagMsg w V × V.Sg}
    (hc : ρ.forgery w P E crs td = some c) :
    P.sig.verify ρ.pk c.1 c.2 = true ∧ c.1 ∉ ρ.tags := by
  obtain ⟨⟨p, hp, rfl⟩, hnot⟩ := of_findForgery_eq_some hc
  obtain ⟨π, hπ⟩ := of_mem_extractWits hp
  refine ⟨?_, hnot⟩
  rw [← (hρ.valid _ hπ).2.1]
  exact p.property.sig_ok

omit [DecidableEq V.Salt] in
/-- A collision found in a consistent transcript wins the binding experiment for the
commitment key of the transcript. -/
private theorem Sound.isBindingCollision_collision (hρ : ρ.Sound P ck crs)
    (hM : ∃ m₀ m₁ : ComMsg w V, m₀ ≠ m₁)
    {c : Commitment.BindingCollision (ComMsg w V) V.Com V.Opn}
    (hc : ρ.collision w P E crs td = some c) :
    (P.com.toScheme hM).isBindingCollision ck c = true := by
  refine isBindingCollision_of_findCollision P hM ck (fun o ho => ?_) hc
  rcases List.mem_append.mp ho with ho | ho
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ho
    obtain ⟨π, hπ⟩ := of_mem_extractWits hp
    have hck : p.val.1.ck = ck := (hρ.valid _ hπ).1
    simp only [inOpening, hck]
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ho
    obtain ⟨π, hπ⟩ := of_mem_extractWits hp
    rw [← (hρ.valid _ hπ).1]
    exact p.property.com'_eq.symm

end Events

end ConsLog

/-! ### Shared helpers for the extraction reductions -/

section Shared

/-- With every binding on, a tag is the tuple of its parts. -/
theorem tagMsg_full {w : ℕ} [Inhabited V.Ctx] (c : V.Com) (salt : V.Salt) (isInit : Bool)
    (ctx : V.Ctx) (x : Balance w) :
    tagMsg .full c salt isInit ctx x = (c, salt, isInit, ctx, x) := rfl

/-- With every binding on, a commitment message is the tuple of its parts. -/
theorem comMsg_full {w : ℕ} [Inhabited V.Ctx] (nf : V.Nf) (ctx : V.Ctx) (t : Balance w) :
    comMsg (V := V) .full nf ctx t = (nf, ctx, t) := rfl

/-- For every width `w` with `1 < 2 ^ w` (matching `1 ≤ balance_width`), the commitment message
space of VOLE-ACT has at least two distinct messages (`0 ≠ 1 : Balance w`). -/
theorem comMsg_nontrivial (w : ℕ) (hw : 1 < 2 ^ w) (V : VoleActTypes)
    [Inhabited V.Nf] [Inhabited V.Ctx] : ∃ m₀ m₁ : ComMsg w V, m₀ ≠ m₁ :=
  ⟨(default, default, ⟨0, Nat.two_pow_pos w⟩), (default, default, ⟨1, hw⟩), fun h => by
    have := congrArg (fun m : ComMsg w V => m.2.2.val) h
    simp at this⟩

/-- A fallback candidate forgery, returned by a reduction when no forgery was found. -/
def dummyForgery [Inhabited V.Ctx] [Inhabited V.Nf] [Inhabited V.Opn] [Inhabited V.Sg] {w : ℕ}
    (P : VoleActPrims w V) (ck : V.CK) (salt : V.Salt) : TagMsg w V × V.Sg :=
  ((P.com.com ck (dummyMsg w V) default, salt, false, default, ⟨0, Nat.two_pow_pos w⟩), default)

/-- A fallback candidate collision, returned by a reduction when no collision was found. -/
def dummyCollision [Inhabited V.Ctx] [Inhabited V.Nf] [Inhabited V.Opn] {w : ℕ}
    (P : VoleActPrims w V) (ck : V.CK) :
    Commitment.BindingCollision (ComMsg w V) V.Com V.Opn :=
  ⟨P.com.com ck (dummyMsg w V) default, dummyMsg w V, default, dummyMsg w V, default⟩

/-- The signing game with a trivial output, used to execute a reduction and read its transcript
without choosing a fallback forgery. -/
def sigTraceGame {PK SK M Sg : Type} (S : Signature.Scheme PK SK M Sg) :
    OracleGame (fun _ : M => Sg) ((PK × SK) × List M) PK Unit where
  init := S.keyGen >>= fun keys => pure (keys.1, (keys, []))
  oracle m := fun st => S.sign st.1.2 m >>= fun σ => pure (σ, (st.1, m :: st.2))
  finish _ _ := false

/-- Unfolding one step of `sigGame`'s signing oracle. -/
theorem run_sigGame_oracle {PK SK M Sg : Type} [DecidableEq M]
    (S : Signature.Scheme PK SK M Sg) (m : M) (st : (PK × SK) × List M) :
    ((sigGame S).oracle m).run st = S.sign st.1.2 m >>= fun σ => pure (σ, (st.1, m :: st.2)) := rfl

/-- Unfolding one step of `sigTraceGame`'s signing oracle. -/
theorem run_sigTraceGame_oracle {PK SK M Sg : Type} (S : Signature.Scheme PK SK M Sg) (m : M)
    (st : (PK × SK) × List M) :
    ((sigTraceGame S).oracle m).run st =
      S.sign st.1.2 m >>= fun σ => pure (σ, (st.1, m :: st.2)) := rfl

/-- **Switching to an extraction reference string.** Replacing `N.setup` by the reference-string
marginal of `extSetup` lowers the success probability of an experiment by at most
`distAdvantage N.setup (Prod.fst <$> extSetup)` of the distinguisher that samples the commitment
key and runs the experiment. -/
theorem pr_le_extCrs_add {CRS Trap ExtTrap X W Pi CK : Type} (N : CRSNIZK CRS Trap X W Pi)
    (extSetup : ProbComp (CRS × ExtTrap)) (keyGen : ProbComp CK) (E : CK → CRS → Experiment) :
    Pr[keyGen >>= fun ck => N.setup >>= fun crs => E ck crs] ≤
      (distAdvantage N.setup (Prod.fst <$> extSetup)
        (fun crs => keyGen >>= fun ck => E ck crs) : ℝ) +
        Pr[keyGen >>= fun ck => extSetup >>= fun ct => E ck ct.1] := by
  have hreal : ProbComp.eval (keyGen >>= fun ck => N.setup >>= fun crs => E ck crs) =
      ProbComp.eval (N.setup >>= fun crs => keyGen >>= fun ck => E ck crs) := by
    simp only [ProbComp.eval_bind]
    exact PMF.bind_comm _ _ _
  have hsim : ProbComp.eval (keyGen >>= fun ck => extSetup >>= fun ct => E ck ct.1) =
      ProbComp.eval
        ((Prod.fst <$> extSetup) >>= fun crs => keyGen >>= fun ck => E ck crs) := by
    simp only [bind_map_left, ProbComp.eval_bind]
    exact PMF.bind_comm _ _ _
  have hadv : (distAdvantage N.setup (Prod.fst <$> extSetup)
        (fun crs => keyGen >>= fun ck => E ck crs) : ℝ) =
      |Pr[N.setup >>= fun crs => keyGen >>= fun ck => E ck crs] -
        Pr[(Prod.fst <$> extSetup) >>= fun crs => keyGen >>= fun ck => E ck crs]| :=
    Experiment.coe_advantage _ _
  have hle := le_abs_self (Pr[N.setup >>= fun crs => keyGen >>= fun ck => E ck crs] -
    Pr[(Prod.fst <$> extSetup) >>= fun crs => keyGen >>= fun ck => E ck crs])
  rw [hreal, hsim, hadv]
  linarith

/-- A private sample taken by an adversary before interacting with a game commutes with the game's
initialization. -/
theorem eval_run_sample_bind {Query σ Pub Out α : Type} {spec : Query → Type}
    (G : OracleGame spec σ Pub Out) (setup : ProbComp α)
    (B : α → Pub → ProbOracleComp spec Out) :
    ProbComp.eval (G.run fun pub => ProbOracleComp.sample setup >>= fun a => B a pub) =
      ProbComp.eval (setup >>= fun a => G.run (B a)) := by
  simp only [OracleGame.run, ProbOracleComp.runState_bind, ProbOracleComp.runState_sample,
    StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind, ProbComp.eval_bind]
  exact PMF.bind_comm _ _ _

/-- A three-way union bound over events of one game, averaged over a setup and expressed as real
probabilities. -/
theorem pr_bind_le_three {α : Type} (setup : ProbComp α) {X Y₀ Y₁ Y₂ : α → Experiment}
    (h : ∀ a, ProbComp.eval (X a) true ≤
      ProbComp.eval (Y₀ a) true + ProbComp.eval (Y₁ a) true + ProbComp.eval (Y₂ a) true) :
    Pr[setup >>= X] ≤ Pr[setup >>= Y₀] + Pr[setup >>= Y₁] + Pr[setup >>= Y₂] := by
  let Y : Fin 3 → α → Experiment := fun | 0 => Y₀ | 1 => Y₁ | 2 => Y₂
  have hsum := pr_le_sum_of_eval_le (Finset.univ : Finset (Fin 3))
    (eval_bind_true_le_sum Finset.univ setup (X := X) (Y := Y) fun a _ => by
      simpa only [Fin.sum_univ_three, Y] using h a)
  simpa only [Fin.sum_univ_three, Y] using hsum

/-- A three-way union bound over `Finalize` predicates of one game. -/
theorem eval_run_true_le_three {Query σ Pub Out : Type} {spec : Query → Type}
    (G : OracleGame spec σ Pub Out) (f g₀ g₁ g₂ : Out → σ → Bool)
    (A : Pub → ProbOracleComp spec Out)
    (h : ∀ z ∈ (G.law A).support, f z.1 z.2 = true →
      g₀ z.1 z.2 = true ∨ g₁ z.1 z.2 = true ∨ g₂ z.1 z.2 = true) :
    ProbComp.eval ((G.withFinish f).run A) true ≤
      ProbComp.eval ((G.withFinish g₀).run A) true +
        ProbComp.eval ((G.withFinish g₁).run A) true +
        ProbComp.eval ((G.withFinish g₂).run A) true := by
  let g : Fin 3 → Out → σ → Bool := fun | 0 => g₀ | 1 => g₁ | 2 => g₂
  have hsum := OracleGame.eval_run_true_le_sum (Finset.univ : Finset (Fin 3)) G f g A
    fun z hz hf => by
      rcases h z hz hf with h₀ | h₁ | h₂
      · exact ⟨0, Finset.mem_univ _, h₀⟩
      · exact ⟨1, Finset.mem_univ _, h₁⟩
      · exact ⟨2, Finset.mem_univ _, h₂⟩
  simpa only [Fin.sum_univ_three, g] using hsum

/-- The joint setup of the extraction reductions: a commitment key, an extraction reference string
with its trapdoor from `extSetup`, and a spare salt for the fallback forgery. -/
noncomputable def extractSetup {ExtTrap : Type} [Fintype V.Salt] [Nonempty V.Salt] {w : ℕ}
    (P : VoleActPrims w V) (extSetup : ProbComp (V.CRS × ExtTrap)) :
    ProbComp (V.CK × (V.CRS × ExtTrap) × V.Salt) :=
  P.com.keyGen >>= fun ck => extSetup >>= fun ct =>
    ProbComp.uniform V.Salt >>= fun salt => pure (ck, ct, salt)

/-- Dropping the spare salt of `extractSetup` leaves the commitment key and extraction reference
string. -/
theorem eval_extractSetup_bind {ExtTrap : Type} [Fintype V.Salt] [Nonempty V.Salt] {w : ℕ}
    (P : VoleActPrims w V) (extSetup : ProbComp (V.CRS × ExtTrap))
    (f : V.CK → V.CRS × ExtTrap → Experiment) :
    ProbComp.eval (extractSetup P extSetup >>= fun s => f s.1 s.2.1) =
      ProbComp.eval (P.com.keyGen >>= fun ck => extSetup >>= fun ct => f ck ct) := by
  simp only [extractSetup, bind_assoc, pure_bind, ProbComp.eval_bind, PMF.bind_const]

end Shared

/-! ### The Moderator around a signing oracle -/

section Online

variable [DecidableEq V.Ctx] [DecidableEq V.Nf] [Fintype V.Salt] [Nonempty V.Salt]

/-- The operations of the VOLE-ACT Moderator, with every signature obtained from a signing oracle
and every signed tag and accepted presentation recorded in `ConsLog`. -/
noncomputable def consHandler (w : ℕ) (P : VoleActPrims w V) (ck : V.CK) (crs : V.CRS) :
    (q : ModQuery w (voleActTypes V)) →
      StateT (ConsLog w V) (ProbOracleComp (fun _ : TagMsg w V => V.Sg)) q.Reply
  | .issue ctx c req => fun ρ =>
    ProbOracleComp.sample (ProbComp.uniform V.Salt) >>= fun salt =>
    ProbOracleComp.query (spec := fun _ : TagMsg w V => V.Sg)
      (req, salt, true, ctx, c) >>= fun σ =>
    pure (some (salt, σ), ρ.issue ctx c req salt)
  | .spend ctx chal s pres => fun ρ =>
    if ρ.Accepts P ck crs ctx chal s pres then
      pure (some (pres.1, ρ.ledger.pending.length), ρ.spend ck ctx chal s pres)
    else pure (none, ρ)
  | .refund h r => fun ρ =>
    match ρ.ledger.pending[h]? with
    | some (some (ctx, pres)) =>
      if hr : r < 2 ^ w then
        ProbOracleComp.sample (ProbComp.uniform V.Salt) >>= fun salt =>
        ProbOracleComp.query (spec := fun _ : TagMsg w V => V.Sg)
          (pres.2.2.1, salt, false, ctx, ⟨r, hr⟩) >>= fun σ =>
        pure (some (r, salt, σ), ρ.refund h ctx pres ⟨r, hr⟩ salt)
      else pure (none, ρ)
    | _ => pure (none, ρ)

/-- The reduction that plays the VOLE-ACT Moderator around a signing oracle, returning `out` of
the adversary's context and the final transcript. -/
noncomputable def consLogRed (w : ℕ) (P : VoleActPrims w V) (ck : V.CK) (crs : V.CRS) {Out' : Type}
    (out : V.Ctx → ConsLog w V → Out') :
    Reduction (ModQuery.Reply (w := w) (T := voleActTypes V)) (fun _ : TagMsg w V => V.Sg)
      (ConsLog w V) V.SPK V.SPK V.Ctx Out' where
  init pk := pure (pk, ⟨pk, Ledger.empty, [], []⟩)
  handler := consHandler w P ck crs
  out := out

/-- Run `A` against the VOLE-ACT Moderator and return its output together with the transcript and
the signing game's state. -/
noncomputable def consTrace (w : ℕ) (P : VoleActPrims w V) (ck : V.CK) (crs : V.CRS)
    (A : V.SPK → ProbOracleComp (ModQuery.Reply (w := w) (T := voleActTypes V)) V.Ctx) :
    ProbComp (V.Ctx × ConsLog w V × ((V.SPK × V.SSK) × List (TagMsg w V))) :=
  ((consLogRed w P ck crs fun _ _ => ()).game (sigTraceGame P.sig)).exec A

/-- **Knowledge-soundness reduction for conservation and `H2`.** Given `crs`, sample a commitment
key, run the Moderator and `A`, and output the statements and proofs of all accepted
presentations. -/
noncomputable def consKsReduction (w : ℕ) (P : VoleActPrims w V)
    (A : ConsAdversary w (voleActTypes V)) : V.CRS → ProbComp (List (SpendStmt V × V.Pi)) :=
  fun crs =>
    P.com.keyGen >>= fun ck =>
      consTrace w P ck crs (A (ck, crs)) >>= fun z => pure z.2.1.spends

/-- Every list of proofs output by `consKsReduction` has length at most `q` when `A` makes at most
`q` Moderator queries. -/
theorem length_le_of_mem_support_consKsReduction (w : ℕ) (P : VoleActPrims w V)
    {A : ConsAdversary w (voleActTypes V)} {q : ℕ}
    (hA : ∀ pp pk, (A pp pk).IsQueryBounded q) (crs : V.CRS) :
    ∀ proofs ∈ (ProbComp.eval (consKsReduction w P A crs)).support, proofs.length ≤ q := by
  intro proofs hp
  simp only [consKsReduction, ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
    PMF.mem_support_pure_iff] at hp
  obtain ⟨ck, -, z, hz, rfl⟩ := hp
  rw [consTrace, OracleGame.eval_exec] at hz
  have hle := OracleGame.measure_le_of_queryBounded
    ((consLogRed w P ck crs fun _ _ => ()).game (sigTraceGame P.sig))
    (fun st => st.1.spends.length) 0 ?_ ?_ (hA (ck, crs)) z hz
  · simpa only [Nat.zero_add] using hle
  · intro ps hps
    simp only [Reduction.game, consLogRed, sigTraceGame, bind_assoc, pure_bind] at hps
    supp_cases hps with ⟨_, -, rfl⟩
    exact le_rfl
  · intro qry st r hr
    cases qry with
    | issue ctx c req =>
      simp only [OracleGame.oracleLaw, Reduction.game, consLogRed, consHandler, StateT.run,
        ProbOracleComp.runState_bind, ProbOracleComp.runState_sample,
        ProbOracleComp.runState_query, ProbOracleComp.runState_pure] at hr
      change r ∈ (ProbComp.eval ((fun x => (x.1.1, x.1.2, x.2)) <$>
        ((StateT.lift (ProbComp.uniform V.Salt) >>= fun salt =>
          (sigTraceGame P.sig).oracle (req, salt, true, ctx, c) >>= fun σ =>
            pure (some (salt, σ), st.1.issue ctx c req salt)).run st.2))).support at hr
      simp only [StateT.run_bind, StateT.run_lift, StateT.run_pure, run_sigTraceGame_oracle,
        map_bind, map_pure, bind_assoc, pure_bind] at hr
      supp_cases hr with ⟨_, _, -, rfl⟩
      exact Nat.le_succ _
    | spend ctx chal s pres =>
      simp only [OracleGame.oracleLaw, Reduction.game, consLogRed, consHandler] at hr
      by_cases hacc : st.1.Accepts P ck crs ctx chal s pres
      · simp only [StateT.run, ite_eq_left hacc, ProbOracleComp.runState_pure] at hr
        change r ∈ (ProbComp.eval (pure (some (pres.1, st.1.ledger.pending.length),
          st.1.spend ck ctx chal s pres, st.2))).support at hr
        supp_cases hr
        exact le_rfl
      · simp only [StateT.run, ite_eq_right hacc, ProbOracleComp.runState_pure] at hr
        change r ∈ (ProbComp.eval (pure (none, st.1, st.2))).support at hr
        supp_cases hr
        exact Nat.le_succ _
    | refund hd amt =>
      change r ∈ (ProbComp.eval ((fun x => (x.1.1, x.1.2, x.2)) <$>
        ((consHandler w P ck crs (.refund hd amt) st.1).runState
          (sigTraceGame P.sig).oracle).run st.2)).support at hr
      simp only [consHandler] at hr
      rcases hpend : st.1.ledger.pending[hd]? with _ | _ | ⟨ctx, pres⟩
      · simp only [hpend, ProbOracleComp.runState_pure, StateT.run_pure, map_pure] at hr
        supp_cases hr
        exact Nat.le_succ _
      · simp only [hpend, ProbOracleComp.runState_pure, StateT.run_pure, map_pure] at hr
        supp_cases hr
        exact Nat.le_succ _
      · by_cases hamt : amt < 2 ^ w
        · simp only [hpend, dite_eq_left hamt, ProbOracleComp.runState_bind,
            ProbOracleComp.runState_sample, ProbOracleComp.runState_query,
            ProbOracleComp.runState_pure, StateT.run_bind, StateT.run_lift, StateT.run_pure,
            run_sigTraceGame_oracle, map_bind, map_pure, bind_assoc, pure_bind] at hr
          supp_cases hr with ⟨_, _, -, rfl⟩
          exact Nat.le_succ _
        · simp only [hpend, dite_eq_right hamt, ProbOracleComp.runState_pure, StateT.run_pure,
            map_pure] at hr
          supp_cases hr
          exact Nat.le_succ _

/-- Each query to `consHandler` makes at most one signing query. -/
private theorem isQueryBounded_consHandler (w : ℕ) (P : VoleActPrims w V) (ck : V.CK)
    (crs : V.CRS) (q : ModQuery w (voleActTypes V)) (ρ : ConsLog w V) :
    (consHandler w P ck crs q ρ).IsQueryBounded 1 := by
  cases q with
  | issue ctx c req =>
    exact ProbOracleComp.isCostBounded_sample_bind fun _ =>
      ProbOracleComp.isCostBounded_query_bind (n := 0) fun _ => OracleComp.IsCostBounded.pure _ 0
  | spend ctx chal s pres =>
    simp only [consHandler]
    split <;> exact OracleComp.IsCostBounded.pure _ 1
  | refund h r =>
    simp only [consHandler]
    split
    · split
      · exact ProbOracleComp.isCostBounded_sample_bind fun _ =>
          ProbOracleComp.isCostBounded_query_bind (n := 0) fun _ =>
            OracleComp.IsCostBounded.pure _ 0
      · exact OracleComp.IsCostBounded.pure _ 1
    · exact OracleComp.IsCostBounded.pure _ 1

/-- The conservation game wrapped around `sigGame` via `consLogRed`. -/
private noncomputable abbrev consLogGame [DecidableEq V.Com] [DecidableEq V.Salt] (w : ℕ)
    (P : VoleActPrims w V) (ck : V.CK) (crs : V.CRS)
    (out : V.Ctx → ConsLog w V → TagMsg w V × V.Sg) :
    OracleGame (ModQuery.Reply (w := w) (T := voleActTypes V))
      (ConsLog w V × ((V.SPK × V.SSK) × List (TagMsg w V))) V.SPK V.Ctx :=
  (consLogRed w P ck crs out).game (sigGame P.sig)

/-- Drop the transcript and signing log to recover the Moderator's state. -/
private def consRep {w : ℕ} (st : ConsLog w V × ((V.SPK × V.SSK) × List (TagMsg w V))) :
    ModState (voleActTypes V) :=
  ⟨(st.1.pk, st.2.1.2), st.1.ledger⟩

/-- The invariant of `consLogGame`: the reduction stores the signing game's public key and exact
list of signed tags, and its transcript explains the Moderator's books. -/
private structure ConsInv {w : ℕ} (P : VoleActPrims w V) (ck : V.CK) (crs : V.CRS)
    (st : ConsLog w V × ((V.SPK × V.SSK) × List (TagMsg w V))) : Prop where
  /-- The reduction holds the public key of the signing game. -/
  pk_eq : st.1.pk = st.2.1.1
  /-- The signing game's log equals the transcript's signed tags. -/
  signed_eq : st.2.2 = st.1.tags
  /-- The transcript explains the Moderator's books. -/
  sound : st.1.Sound P ck crs

variable [DecidableEq V.Com] [DecidableEq V.Salt]

private theorem oracle_consLogGame {w : ℕ} {P : VoleActPrims w V} {ck : V.CK} {crs : V.CRS}
    {out : V.Ctx → ConsLog w V → TagMsg w V × V.Sg} (q : ModQuery w (voleActTypes V))
    (st : ConsLog w V × ((V.SPK × V.SSK) × List (TagMsg w V))) :
    (consLogGame w P ck crs out).oracle q st = (fun x => (x.1.1, x.1.2, x.2)) <$>
      ((consHandler w P ck crs q st.1).runState (sigGame P.sig).oracle).run st.2 := rfl

/-- `ConsInv` holds on every run of `consLogGame`. -/
private theorem consInv_law (w : ℕ) (P : VoleActPrims w V) (ck : V.CK) (crs : V.CRS)
    (out : V.Ctx → ConsLog w V → TagMsg w V × V.Sg)
    (A : V.SPK → ProbOracleComp (ModQuery.Reply (w := w) (T := voleActTypes V)) V.Ctx) :
    ∀ z ∈ ((consLogGame w P ck crs out).law A).support, ConsInv P ck crs z.2 := by
  refine OracleGame.forall_mem_support_law _ _ ?_ ?_ A
  · intro ps hps
    simp only [consLogGame, Reduction.game, consLogRed, sigGame, bind_assoc, pure_bind] at hps
    supp_cases hps with ⟨keys, -, rfl⟩
    exact ⟨rfl, rfl, ConsLog.sound_empty P ck crs keys.1⟩
  · intro q st h z hz
    cases q with
    | issue ctx c req =>
      simp only [OracleGame.oracleLaw, oracle_consLogGame, consHandler,
        ProbOracleComp.runState_bind, ProbOracleComp.runState_sample,
        ProbOracleComp.runState_query, ProbOracleComp.runState_pure, StateT.run_bind,
        StateT.run_lift, StateT.run_pure, run_sigGame_oracle, map_bind, map_pure, bind_assoc,
        pure_bind] at hz
      supp_cases hz with ⟨salt, σ, -, rfl⟩
      exact ⟨h.pk_eq, congrArg (List.cons _) h.signed_eq, h.sound.issue ctx c req salt⟩
    | spend ctx chal s pres =>
      simp only [OracleGame.oracleLaw, oracle_consLogGame, consHandler] at hz
      by_cases hacc : st.1.Accepts P ck crs ctx chal s pres
      · simp only [ite_eq_left hacc, ProbOracleComp.runState_pure, StateT.run_pure, map_pure] at hz
        supp_cases hz
        exact ⟨h.pk_eq, h.signed_eq, h.sound.spend hacc⟩
      · simp only [ite_eq_right hacc, ProbOracleComp.runState_pure, StateT.run_pure, map_pure] at hz
        supp_cases hz
        exact h
    | refund hd r =>
      simp only [OracleGame.oracleLaw, oracle_consLogGame, consHandler] at hz
      rcases hpend : st.1.ledger.pending[hd]? with _ | _ | ⟨ctx, pres⟩
      · simp only [hpend, ProbOracleComp.runState_pure, StateT.run_pure, map_pure] at hz
        supp_cases hz
        exact h
      · simp only [hpend, ProbOracleComp.runState_pure, StateT.run_pure, map_pure] at hz
        supp_cases hz
        exact h
      · by_cases hr : r < 2 ^ w
        · simp only [hpend, dite_eq_left hr, ProbOracleComp.runState_bind,
            ProbOracleComp.runState_sample, ProbOracleComp.runState_query,
            ProbOracleComp.runState_pure, StateT.run_bind, StateT.run_lift, StateT.run_pure,
            run_sigGame_oracle, map_bind, map_pure, bind_assoc, pure_bind] at hz
          supp_cases hz with ⟨salt, σ, -, rfl⟩
          exact ⟨h.pk_eq, congrArg (List.cons _) h.signed_eq, h.sound.refund hpend ⟨r, hr⟩ salt⟩
        · simp only [hpend, dite_eq_right hr, ProbOracleComp.runState_pure, StateT.run_pure,
            map_pure] at hz
          supp_cases hz
          exact h

variable [Inhabited V.Ctx] [Fintype V.Nf] [Inhabited V.Nf]

/-- **The bridge.** Dropping the transcript and signing log turns `consLogGame` into `consGame`
for VOLE-ACT with full bindings. -/
private theorem map_consRep_law (w : ℕ) (P : VoleActPrims w V) (ck : V.CK) (crs : V.CRS)
    (out : V.Ctx → ConsLog w V → TagMsg w V × V.Sg)
    (A : V.SPK → ProbOracleComp (ModQuery.Reply (w := w) (T := voleActTypes V)) V.Ctx) :
    ((consLogGame w P ck crs out).law A).map (Prod.map id consRep) =
      (consGame (voleAct w .full P).toActScheme (ck, crs)).law A := by
  refine OracleGame.law_map_of_represent _ _ consRep ?_ ?_ A
  · simp only [consLogGame, Reduction.game, consLogRed, sigGame, consGame, voleAct, bind_assoc,
      pure_bind, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind, PMF.pure_map]
    rfl
  · intro q st
    cases q with
    | issue ctx c req =>
      simp only [OracleGame.oracleLaw, oracle_consLogGame, consHandler, consGame, modOracle,
        voleAct, tagMsg_full, ProbOracleComp.runState_bind, ProbOracleComp.runState_sample,
        ProbOracleComp.runState_query, ProbOracleComp.runState_pure, StateT.run_bind,
        StateT.run_lift, StateT.run_pure, run_sigGame_oracle, map_bind, map_pure, bind_assoc,
        pure_bind, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind, PMF.pure_map]
      rfl
    | spend ctx chal s pres =>
      simp only [OracleGame.oracleLaw, oracle_consLogGame, consHandler, consGame, modOracle,
        voleAct, consRep, ConsLog.Accepts, ConsLog.stmt]
      by_cases hv : pres.2.1 < 2 ^ w ∧
          P.nizk.verify crs ⟨ck, st.1.pk, ctx, chal, pres.1, pres.2.1, pres.2.2.1⟩
            pres.2.2.2 = true
      · simp only [hv.1, hv.2, and_self, true_and, ite_true]
        by_cases hc : pres.2.1 = s ∧ (ctx, pres.1) ∉ st.1.ledger.seen
        · simp only [hc, not_false_eq_true, and_self, ite_true, ProbOracleComp.runState_pure,
            StateT.run_pure, map_pure, ProbComp.eval_pure, PMF.pure_map]
          rfl
        · simp only [hc, ite_false, ProbOracleComp.runState_pure, StateT.run_pure, map_pure,
            ProbComp.eval_pure, PMF.pure_map]
          rfl
      · simp only [hv, false_and, ite_false, ProbOracleComp.runState_pure,
          StateT.run_pure, map_pure, ProbComp.eval_pure, PMF.pure_map]
        rfl
    | refund hd r =>
      simp only [OracleGame.oracleLaw, oracle_consLogGame, consHandler, consGame, modOracle,
        voleAct, tagMsg_full, consRep]
      rcases st.1.ledger.pending[hd]? with _ | _ | ⟨ctx, pres⟩
      · simp only [ProbOracleComp.runState_pure, StateT.run_pure, map_pure, ProbComp.eval_pure,
          PMF.pure_map]
        rfl
      · simp only [ProbOracleComp.runState_pure, StateT.run_pure, map_pure, ProbComp.eval_pure,
          PMF.pure_map]
        rfl
      · by_cases hr : r < 2 ^ w
        · simp only [dite_eq_left hr, ProbOracleComp.runState_bind, ProbOracleComp.runState_sample,
            ProbOracleComp.runState_query, ProbOracleComp.runState_pure, StateT.run_bind,
            StateT.run_lift, StateT.run_pure, run_sigGame_oracle, map_bind, map_pure, bind_assoc,
            pure_bind, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind, PMF.pure_map]
          rfl
        · simp only [dite_eq_right hr, ProbOracleComp.runState_pure, StateT.run_pure, map_pure,
            pure_bind, ProbComp.eval_pure, PMF.pure_map]
          rfl

/-! ### The four reductions and the conservation bound -/

/-- **Reference-string distinguisher for conservation.** Given `crs`, sample a commitment key and
run the conservation game of VOLE-ACT against `A`. -/
noncomputable def consCrsDist (w : ℕ) (P : VoleActPrims w V)
    (A : ConsAdversary w (voleActTypes V)) : V.CRS → Experiment := fun crs =>
  P.com.keyGen >>= fun ck => (consGame (voleAct w .full P).toActScheme (ck, crs)).run (A (ck, crs))

/-- **Signature-forgery reduction for conservation.** Given the Moderator's public key, sample a
commitment key, an extraction reference string with its trapdoor from `extSetup`, and a fallback
salt; play the Moderator around the signing oracle; extract witnesses from all accepted
presentations; and output the first unsigned tag with its signature (or `dummyForgery` if none
exists). -/
noncomputable def consSigReduction {ExtTrap : Type} [Inhabited V.Opn] [Inhabited V.Sg] (w : ℕ)
    (P : VoleActPrims w V) (extSetup : ProbComp (V.CRS × ExtTrap))
    (E : Extractor V.CRS ExtTrap (SpendStmt V) (SpendWit V) V.Pi)
    (A : ConsAdversary w (voleActTypes V)) : Signature.Forger V.SPK (TagMsg w V) V.Sg := fun pk =>
  ProbOracleComp.sample (extractSetup P extSetup) >>= fun s =>
    (consLogRed w P s.1 s.2.1.1 fun _ ρ =>
      (ρ.forgery w P E s.2.1.1 s.2.1.2).getD (dummyForgery P s.1 s.2.2)).adv
        (A (s.1, s.2.1.1)) pk

/-- **Commitment-binding reduction for conservation.** Given a commitment key, sample an extraction
reference string with its trapdoor from `extSetup`, run the Moderator and `A`, extract witnesses
from all accepted presentations, and output the first colliding pair of openings (or
`dummyCollision` if none exists). -/
noncomputable def consBindReduction {ExtTrap : Type} [Inhabited V.Opn] (w : ℕ)
    (P : VoleActPrims w V) (extSetup : ProbComp (V.CRS × ExtTrap))
    (E : Extractor V.CRS ExtTrap (SpendStmt V) (SpendWit V) V.Pi)
    (A : ConsAdversary w (voleActTypes V)) :
    V.CK → ProbComp (Commitment.BindingCollision (ComMsg w V) V.Com V.Opn) := fun ck =>
  extSetup >>= fun ct =>
    consTrace w P ck ct.1 (A (ck, ct.1)) >>= fun z =>
      pure ((z.2.1.collision w P E ct.1 ct.2).getD (dummyCollision P ck))

omit [Fintype V.Nf] in
/-- The signature-forgery reduction for conservation makes at most as many signing queries as `A`
makes Moderator queries. -/
theorem isQueryBounded_consSigReduction {ExtTrap : Type} [Inhabited V.Opn] [Inhabited V.Sg]
    (w : ℕ) (P : VoleActPrims w V) (extSetup : ProbComp (V.CRS × ExtTrap))
    (E : Extractor V.CRS ExtTrap (SpendStmt V) (SpendWit V) V.Pi)
    {A : ConsAdversary w (voleActTypes V)} {q : ℕ}
    (hA : ∀ pp pk, (A pp pk).IsQueryBounded q) (pk : V.SPK) :
    (consSigReduction w P extSetup E A pk).IsQueryBounded q := by
  refine ProbOracleComp.isCostBounded_sample_bind fun s => ?_
  have h := (consLogRed w P s.1 s.2.1.1 fun _ ρ =>
    (ρ.forgery w P E s.2.1.1 s.2.1.2).getD (dummyForgery P s.1 s.2.2)).isQueryBounded_adv
      (isQueryBounded_consHandler w P s.1 s.2.1.1) (hA (s.1, s.2.1.1)) pk
  rw [Nat.one_mul] at h
  exact h

/-- **Credit conservation of VOLE-ACT.** For every balance width `w` with `1 < 2 ^ w`, every
extraction setup `extSetup` and extractor `E`, and every adversary `A`, the conservation advantage
of `voleAct w .full P` is at most the sum of four primitive advantages: extraction reference-string
indistinguishability, knowledge soundness under `extSetup`, existential unforgeability of the
signature scheme, and commitment binding. -/
theorem actConservationAdv_voleAct_le {ExtTrap : Type} [Inhabited V.Opn] [Inhabited V.Sg] (w : ℕ)
    (hw : 1 < 2 ^ w) (P : VoleActPrims w V) (extSetup : ProbComp (V.CRS × ExtTrap))
    (E : Extractor V.CRS ExtTrap (SpendStmt V) (SpendWit V) V.Pi)
    (A : ConsAdversary w (voleActTypes V)) :
    actConservationAdv (voleAct w .full P).toActScheme A ≤
      (distAdvantage P.nizk.setup (Prod.fst <$> extSetup) (consCrsDist w P A) : ℝ) +
        ksAdv P.nizk extSetup E (spendRel w .full P) (consKsReduction w P A) +
        sigUfAdv P.sig (consSigReduction w P extSetup E A) +
        bindAdv P.com (comMsg_nontrivial w hw V) (consBindReduction w P extSetup E A) := by
  let hM := comMsg_nontrivial w hw V
  -- Step 1: replace the honest reference string by the extraction reference string.
  have hsetup : consExperiment (voleAct w .full P).toActScheme A =
      P.com.keyGen >>= fun ck => P.nizk.setup >>= fun crs =>
        (consGame (voleAct w .full P).toActScheme (ck, crs)).run (A (ck, crs)) := by
    simp only [consExperiment, voleAct, bind_assoc, pure_bind]
  have hcrs := pr_le_extCrs_add P.nizk extSetup P.com.keyGen
    (fun ck crs => (consGame (voleAct w .full P).toActScheme (ck, crs)).run (A (ck, crs)))
  -- Step 2: under an extraction reference string, split a conservation failure into escape,
  -- forgery, or commitment collision.
  let out (s : V.CK × (V.CRS × ExtTrap) × V.Salt) : V.Ctx → ConsLog w V → TagMsg w V × V.Sg :=
    fun _ ρ => (ρ.forgery w P E s.2.1.1 s.2.1.2).getD (dummyForgery P s.1 s.2.2)
  let G (s : V.CK × (V.CRS × ExtTrap) × V.Salt) := consLogGame w P s.1 s.2.1.1 (out s)
  let Y₀ (s : V.CK × (V.CRS × ExtTrap) × V.Salt) : Experiment :=
    ((G s).withFinish fun _ st => st.1.escapes w P E s.2.1.1 s.2.1.2).run (A (s.1, s.2.1.1))
  let Y₁ (s : V.CK × (V.CRS × ExtTrap) × V.Salt) : Experiment :=
    (G s).run (A (s.1, s.2.1.1))
  let Y₂ (s : V.CK × (V.CRS × ExtTrap) × V.Salt) : Experiment :=
    ((G s).withFinish fun _ st => (P.com.toScheme hM).isBindingCollision s.1
      ((st.1.collision w P E s.2.1.1 s.2.1.2).getD (dummyCollision P s.1))).run (A (s.1, s.2.1.1))
  have hsplit : Pr[extractSetup P extSetup >>= fun s =>
      (consGame (voleAct w .full P).toActScheme (s.1, s.2.1.1)).run (A (s.1, s.2.1.1))] ≤
      Pr[extractSetup P extSetup >>= Y₀] + Pr[extractSetup P extSetup >>= Y₁] +
        Pr[extractSetup P extSetup >>= Y₂] := by
    refine pr_bind_le_three (extractSetup P extSetup) fun s => ?_
    have hbridge : ProbComp.eval
        ((consGame (voleAct w .full P).toActScheme (s.1, s.2.1.1)).run (A (s.1, s.2.1.1))) =
        ProbComp.eval (((G s).withFinish fun ctx st =>
          !decide (st.1.ledger.Conserved ctx)).run (A (s.1, s.2.1.1))) := by
      rw [OracleGame.eval_run, OracleGame.eval_run, OracleGame.law_withFinish,
        ← map_consRep_law w P s.1 s.2.1.1 (out s) (A (s.1, s.2.1.1)), PMF.map_comp]
      rfl
    rw [hbridge]
    refine eval_run_true_le_three (G s) _ _ (G s).finish _ (A (s.1, s.2.1.1)) fun z hz hfail => ?_
    have hinv := consInv_law w P s.1 s.2.1.1 (out s) (A (s.1, s.2.1.1)) z hz
    have hnot : ¬z.2.1.ledger.Conserved z.1 := by
      simpa only [Bool.not_eq_true', decide_eq_false_iff_not] using hfail
    cases hks : z.2.1.escapes w P E s.2.1.1 s.2.1.2 with
    | true => exact Or.inl rfl
    | false =>
      cases hfg : z.2.1.forgery w P E s.2.1.1 s.2.1.2 with
      | some c =>
        obtain ⟨hv, hfresh⟩ := hinv.sound.verify_forgery hfg
        refine Or.inr (Or.inl ?_)
        simp only [G, consLogGame, Reduction.game, consLogRed, sigGame, out, hfg, Option.getD_some,
          ← hinv.pk_eq, hinv.signed_eq, hv, hfresh, not_false_eq_true, decide_true, Bool.and_self]
      | none =>
        cases hcol : z.2.1.collision w P E s.2.1.1 s.2.1.2 with
        | some c =>
          refine Or.inr (Or.inr ?_)
          simpa only [Option.getD_some] using hinv.sound.isBindingCollision_collision hM hcol
        | none => exact (hnot (hinv.sound.conserved hks hfg hcol z.1)).elim
  -- Step 3: identify each averaged event with the corresponding primitive experiment.
  have hX := eval_extractSetup_bind P extSetup fun ck ct =>
    (consGame (voleAct w .full P).toActScheme (ck, ct.1)).run (A (ck, ct.1))
  have hY₀ : ProbComp.eval (extractSetup P extSetup >>= Y₀) =
      ProbComp.eval
        (ksExperiment P.nizk extSetup E (spendRel w .full P) (consKsReduction w P A)) := by
    have hdrop := eval_extractSetup_bind P extSetup fun ck ct =>
      consTrace w P ck ct.1 (A (ck, ct.1)) >>= fun z =>
        pure (z.2.1.escapes w P E ct.1 ct.2)
    have heq : Y₀ = fun s => consTrace w P s.1 s.2.1.1 (A (s.1, s.2.1.1)) >>= fun z =>
        pure (z.2.1.escapes w P E s.2.1.1 s.2.1.2) := by
      funext s
      exact OracleGame.run_eq_exec _ _
    rw [heq, hdrop]
    simp only [ksExperiment, consKsReduction, ConsLog.escapes, bind_assoc, pure_bind,
      ProbComp.eval_bind]
    exact PMF.bind_comm _ _ _
  have hY₁ : ProbComp.eval (extractSetup P extSetup >>= Y₁) =
      ProbComp.eval ((sigGame P.sig).run (consSigReduction w P extSetup E A)) := by
    unfold consSigReduction
    rw [eval_run_sample_bind]
    refine congrArg ProbComp.eval (congrArg _ (funext fun s => ?_))
    exact Reduction.run_game _ _ _
  have hY₂ : ProbComp.eval (extractSetup P extSetup >>= Y₂) =
      ProbComp.eval
        ((P.com.toScheme hM).bindingExperiment (consBindReduction w P extSetup E A)) := by
    have hdrop := eval_extractSetup_bind P extSetup fun ck ct =>
      consTrace w P ck ct.1 (A (ck, ct.1)) >>= fun z =>
        pure ((P.com.toScheme hM).isBindingCollision ck
          ((z.2.1.collision w P E ct.1 ct.2).getD (dummyCollision P ck)))
    have heq : Y₂ = fun s => consTrace w P s.1 s.2.1.1 (A (s.1, s.2.1.1)) >>= fun z =>
        pure ((P.com.toScheme hM).isBindingCollision s.1
          ((z.2.1.collision w P E s.2.1.1 s.2.1.2).getD (dummyCollision P s.1))) := by
      funext s
      exact OracleGame.run_eq_exec _ _
    rw [heq, hdrop]
    simp only [Commitment.Scheme.bindingExperiment, HashCommitment.toScheme, consBindReduction,
      bind_assoc, pure_bind]
  rw [actConservationAdv, hsetup]
  rw [hX, hY₀, hY₁, hY₂] at hsplit
  unfold consCrsDist ksAdv sigUfAdv bindAdv
  dsimp only [hM] at hsplit
  linarith

end Online

/-! ### Unissued-context unforgeability (`H2`) -/

section Forge

/-- Record the first extracted signature on a tag not in `tags`, keeping an earlier `found` forgery
once one has been captured. -/
def stepForgery {ExtTrap : Type} [Inhabited V.Ctx] [DecidableEq V.Com] [DecidableEq V.Ctx]
    [DecidableEq V.Salt] (w : ℕ) (P : VoleActPrims w V)
    (E : Extractor V.CRS ExtTrap (SpendStmt V) (SpendWit V) V.Pi) (crs : V.CRS) (td : ExtTrap)
    (tags : List (TagMsg w V)) (st : SpendStmt V) (π : V.Pi)
    (found : Option (TagMsg w V × V.Sg)) : Option (TagMsg w V × V.Sg) :=
  match found with
  | some f => some f
  | none =>
    match E crs td st π with
    | none => none
    | some wt =>
      if h : spendRel w .full P wt st then
        let τ := inTag P ⟨(st, wt), h⟩
        if τ ∈ tags then none else some (τ, wt.sig)
      else none

private theorem stepForgery_isSome_of_isSome {ExtTrap : Type} [Inhabited V.Ctx] [DecidableEq V.Com]
    [DecidableEq V.Ctx] [DecidableEq V.Salt] {w : ℕ} {P : VoleActPrims w V}
    {E : Extractor V.CRS ExtTrap (SpendStmt V) (SpendWit V) V.Pi} {crs : V.CRS} {td : ExtTrap}
    {tags : List (TagMsg w V)} {st : SpendStmt V} {π : V.Pi}
    {found : Option (TagMsg w V × V.Sg)} (h : found.isSome = true) :
    (stepForgery w P E crs td tags st π found).isSome = true := by
  cases found with
  | none => exact Bool.noConfusion h
  | some _ => rfl

private theorem stepForgery_eq_some {ExtTrap : Type} [Inhabited V.Ctx] [DecidableEq V.Com]
    [DecidableEq V.Ctx] [DecidableEq V.Salt] {w : ℕ} {P : VoleActPrims w V}
    {E : Extractor V.CRS ExtTrap (SpendStmt V) (SpendWit V) V.Pi} {crs : V.CRS} {td : ExtTrap}
    {tags : List (TagMsg w V)} {st : SpendStmt V} {π : V.Pi} {f : TagMsg w V × V.Sg}
    (h : stepForgery w P E crs td tags st π none = some f) :
    P.sig.verify st.pk f.1 f.2 = true ∧ f.1 ∉ tags := by
  simp only [stepForgery] at h
  cases hE : E crs td st π with
  | none => simp only [hE] at h; cases h
  | some wt =>
    simp only [hE] at h
    split at h
    next hrel =>
      split at h
      next => cases h
      next hnot =>
        obtain rfl := Option.some.inj h
        exact ⟨hrel.sig_ok, hnot⟩
    next => cases h

private theorem stepForgery_isSome_of_no_tag {ExtTrap : Type} [Inhabited V.Ctx] [DecidableEq V.Com]
    [DecidableEq V.Ctx] [DecidableEq V.Salt] {w : ℕ} {P : VoleActPrims w V}
    {E : Extractor V.CRS ExtTrap (SpendStmt V) (SpendWit V) V.Pi} {crs : V.CRS} {td : ExtTrap}
    {tags : List (TagMsg w V)} {st : SpendStmt V} {π : V.Pi}
    {found : Option (TagMsg w V × V.Sg)} (hv : P.nizk.verify crs st π = true)
    (hesc : Escapes P.nizk E (spendRel w .full P) crs td st π = false)
    (hno : ∀ τ ∈ tags, τ.2.2.2.1 ≠ st.ctx) :
    (stepForgery w P E crs td tags st π found).isSome = true := by
  cases found with
  | some _ => rfl
  | none =>
    simp only [Escapes, hv, Bool.true_and, Bool.not_eq_false', Option.any_eq_true,
      decide_eq_true_eq] at hesc
    obtain ⟨wt, hwt, hrel⟩ := hesc
    have hnot : inTag P ⟨(st, wt), hrel⟩ ∉ tags := fun hmem => hno _ hmem rfl
    simp only [stepForgery, hwt, dite_eq_left hrel, ite_eq_right hnot, Option.isSome_some]

variable [Inhabited V.Ctx] [DecidableEq V.Com] [DecidableEq V.Ctx] [DecidableEq V.Salt]
  [DecidableEq V.Nf] [Fintype V.Salt] [Nonempty V.Salt]

/-- The VOLE-ACT Moderator around a signing oracle, extracting on each accepted `spend` against the
tags signed so far. When `stop = true` and a forgery has already been recorded, later queries
return `none` without calling the signing oracle, so a later `issue` or `refund` (even with a
colliding salt, e.g., `V.Salt = Unit`) cannot sign the captured tag. -/
noncomputable def forgeHandler {ExtTrap : Type} (w : ℕ) (P : VoleActPrims w V)
    (E : Extractor V.CRS ExtTrap (SpendStmt V) (SpendWit V) V.Pi) (ck : V.CK) (crs : V.CRS)
    (td : ExtTrap) (stop : Bool) :
    (q : ModQuery w (voleActTypes V)) →
      StateT (ConsLog w V × Option (TagMsg w V × V.Sg))
        (ProbOracleComp (fun _ : TagMsg w V => V.Sg)) q.Reply
  | .issue ctx c req => fun st =>
    if stop && st.2.isSome then pure (none, st)
    else consHandler w P ck crs (.issue ctx c req) st.1 >>= fun r => pure (r.1, (r.2, st.2))
  | .spend ctx chal s pres => fun st =>
    if stop && st.2.isSome then pure (none, st)
    else if st.1.Accepts P ck crs ctx chal s pres then
      pure (some (pres.1, st.1.ledger.pending.length),
        (st.1.spend ck ctx chal s pres,
          stepForgery w P E crs td st.1.tags (st.1.stmt ck ctx chal pres) pres.2.2.2 st.2))
    else pure (none, st)
  | .refund h r => fun st =>
    if stop && st.2.isSome then pure (none, st)
    else consHandler w P ck crs (.refund h r) st.1 >>= fun res => pure (res.1, (res.2, st.2))

/-- The reduction that plays `forgeHandler` around a signing oracle, returning `out` of the
adversary's context and the final transcript and captured forgery. -/
noncomputable def forgeLogRed {ExtTrap : Type} (w : ℕ) (P : VoleActPrims w V)
    (E : Extractor V.CRS ExtTrap (SpendStmt V) (SpendWit V) V.Pi) (ck : V.CK) (crs : V.CRS)
    (td : ExtTrap) (stop : Bool) {Out' : Type}
    (out : V.Ctx → ConsLog w V × Option (TagMsg w V × V.Sg) → Out') :
    Reduction (ModQuery.Reply (w := w) (T := voleActTypes V)) (fun _ : TagMsg w V => V.Sg)
      (ConsLog w V × Option (TagMsg w V × V.Sg)) V.SPK V.SPK V.Ctx Out' where
  init pk := pure (pk, (⟨pk, Ledger.empty, [], []⟩, none))
  handler := forgeHandler w P E ck crs td stop
  out := out

private noncomputable abbrev forgeLogGame {ExtTrap : Type} (w : ℕ) (P : VoleActPrims w V)
    (E : Extractor V.CRS ExtTrap (SpendStmt V) (SpendWit V) V.Pi) (ck : V.CK) (crs : V.CRS)
    (td : ExtTrap) (stop : Bool)
    (out : V.Ctx → ConsLog w V × Option (TagMsg w V × V.Sg) → TagMsg w V × V.Sg) :
    OracleGame (ModQuery.Reply (w := w) (T := voleActTypes V))
      ((ConsLog w V × Option (TagMsg w V × V.Sg)) × ((V.SPK × V.SSK) × List (TagMsg w V)))
      V.SPK V.Ctx :=
  (forgeLogRed w P E ck crs td stop out).game (sigGame P.sig)

private theorem oracle_forgeLogGame {ExtTrap : Type} {w : ℕ} {P : VoleActPrims w V}
    {E : Extractor V.CRS ExtTrap (SpendStmt V) (SpendWit V) V.Pi} {ck : V.CK} {crs : V.CRS}
    {td : ExtTrap} {stop : Bool}
    {out : V.Ctx → ConsLog w V × Option (TagMsg w V × V.Sg) → TagMsg w V × V.Sg}
    (q : ModQuery w (voleActTypes V))
    (st : (ConsLog w V × Option (TagMsg w V × V.Sg)) × ((V.SPK × V.SSK) × List (TagMsg w V))) :
    (forgeLogGame w P E ck crs td stop out).oracle q st =
      (fun x => (x.1.1, x.1.2, x.2)) <$>
        ((forgeHandler w P E ck crs td stop q st.1).runState (sigGame P.sig).oracle).run st.2 := rfl

private theorem isQueryBounded_forgeHandler {ExtTrap : Type} (w : ℕ) (P : VoleActPrims w V)
    (E : Extractor V.CRS ExtTrap (SpendStmt V) (SpendWit V) V.Pi) (ck : V.CK) (crs : V.CRS)
    (td : ExtTrap) (stop : Bool) (q : ModQuery w (voleActTypes V))
    (st : ConsLog w V × Option (TagMsg w V × V.Sg)) :
    (forgeHandler w P E ck crs td stop q st).IsQueryBounded 1 := by
  cases q with
  | issue ctx c req =>
    simp only [forgeHandler]
    split
    · exact OracleComp.IsCostBounded.pure _ 1
    · simpa only [Nat.add_zero] using
        (isQueryBounded_consHandler w P ck crs (.issue ctx c req) st.1).bind fun _ =>
          OracleComp.IsCostBounded.pure _ 0
  | spend ctx chal s pres =>
    simp only [forgeHandler]
    split
    · exact OracleComp.IsCostBounded.pure _ 1
    · split <;> exact OracleComp.IsCostBounded.pure _ 1
  | refund h r =>
    simp only [forgeHandler]
    split
    · exact OracleComp.IsCostBounded.pure _ 1
    · simpa only [Nat.add_zero] using
        (isQueryBounded_consHandler w P ck crs (.refund h r) st.1).bind fun _ =>
          OracleComp.IsCostBounded.pure _ 0

private theorem map_forgeToCons_law {ExtTrap : Type} (w : ℕ) (P : VoleActPrims w V)
    (E : Extractor V.CRS ExtTrap (SpendStmt V) (SpendWit V) V.Pi) (ck : V.CK) (crs : V.CRS)
    (td : ExtTrap)
    (out : V.Ctx → ConsLog w V × Option (TagMsg w V × V.Sg) → TagMsg w V × V.Sg)
    (out' : V.Ctx → ConsLog w V → TagMsg w V × V.Sg)
    (A : V.SPK → ProbOracleComp (ModQuery.Reply (w := w) (T := voleActTypes V)) V.Ctx) :
    ((forgeLogGame w P E ck crs td false out).law A).map
        (Prod.map id fun st => (st.1.1, st.2)) =
      (consLogGame w P ck crs out').law A := by
  refine OracleGame.law_map_of_represent (forgeLogGame w P E ck crs td false out)
    (consLogGame w P ck crs out') (fun st => (st.1.1, st.2)) ?_ ?_ A
  · simp only [forgeLogGame, consLogGame, Reduction.game, forgeLogRed, consLogRed, sigGame,
      bind_assoc, pure_bind, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind, PMF.pure_map]
    rfl
  · intro q st
    cases q with
    | issue ctx c req =>
      simp only [OracleGame.oracleLaw, oracle_forgeLogGame, oracle_consLogGame, forgeHandler,
        Bool.false_and, Bool.false_eq_true, ite_false, ProbOracleComp.runState_bind,
        ProbOracleComp.runState_pure, StateT.run_bind, StateT.run_pure, map_bind, map_pure,
        ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_map, ← PMF.bind_pure_comp,
        Function.comp_def, PMF.bind_bind, PMF.pure_bind]
      rfl
    | spend ctx chal s pres =>
      simp only [OracleGame.oracleLaw, oracle_forgeLogGame, oracle_consLogGame, forgeHandler,
        consHandler, Bool.false_and, Bool.false_eq_true, ite_false]
      by_cases hacc : st.1.1.Accepts P ck crs ctx chal s pres
      · simp only [ite_eq_left hacc, ProbOracleComp.runState_pure, StateT.run_pure, map_pure,
          ProbComp.eval_pure, PMF.pure_map]
        rfl
      · simp only [ite_eq_right hacc, ProbOracleComp.runState_pure, StateT.run_pure, map_pure,
          ProbComp.eval_pure, PMF.pure_map]
        rfl
    | refund h r =>
      simp only [OracleGame.oracleLaw, oracle_forgeLogGame, oracle_consLogGame, forgeHandler,
        Bool.false_and, Bool.false_eq_true, ite_false, ProbOracleComp.runState_bind,
        ProbOracleComp.runState_pure, StateT.run_bind, StateT.run_pure, map_bind, map_pure,
        ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_map, ← PMF.bind_pure_comp,
        Function.comp_def, PMF.bind_bind, PMF.pure_bind]
      rfl

private theorem identicalUntilBad_forgeLogGame {ExtTrap : Type} (w : ℕ) (P : VoleActPrims w V)
    (E : Extractor V.CRS ExtTrap (SpendStmt V) (SpendWit V) V.Pi) (ck : V.CK) (crs : V.CRS)
    (td : ExtTrap)
    (out : V.Ctx → ConsLog w V × Option (TagMsg w V × V.Sg) → TagMsg w V × V.Sg) :
    ProbOracleComp.IdenticalUntilBad
      (forgeLogGame w P E ck crs td false out).oracleLaw
      (forgeLogGame w P E ck crs td true out).oracleLaw
      (fun st => st.1.2.isSome = true) := by
  refine ProbOracleComp.identicalUntilBad_iff.mpr ⟨?_, ?_, ?_⟩
  · intro q st hbad a st' _
    have hf : st.1.2.isSome = false := Bool.eq_false_iff.mpr hbad
    cases q <;>
      simp only [OracleGame.oracleLaw, oracle_forgeLogGame, forgeHandler, hf, Bool.and_false]
  · intro q st hbad x hx
    cases q with
    | issue ctx c req =>
      simp only [OracleGame.oracleLaw, oracle_forgeLogGame, forgeHandler, Bool.false_and,
        Bool.false_eq_true, ite_false, ProbOracleComp.runState_bind, ProbOracleComp.runState_pure,
        StateT.run_bind, StateT.run_pure, map_bind, map_pure] at hx
      supp_cases hx with ⟨_, -, rfl⟩
      exact hbad
    | spend ctx chal s pres =>
      simp only [OracleGame.oracleLaw, oracle_forgeLogGame, forgeHandler, Bool.false_and,
        Bool.false_eq_true, ite_false] at hx
      by_cases hacc : st.1.1.Accepts P ck crs ctx chal s pres
      · simp only [ite_eq_left hacc, ProbOracleComp.runState_pure, StateT.run_pure, map_pure] at hx
        supp_cases hx
        exact stepForgery_isSome_of_isSome hbad
      · simp only [ite_eq_right hacc, ProbOracleComp.runState_pure, StateT.run_pure, map_pure] at hx
        supp_cases hx
        exact hbad
    | refund h r =>
      simp only [OracleGame.oracleLaw, oracle_forgeLogGame, forgeHandler, Bool.false_and,
        Bool.false_eq_true, ite_false, ProbOracleComp.runState_bind, ProbOracleComp.runState_pure,
        StateT.run_bind, StateT.run_pure, map_bind, map_pure] at hx
      supp_cases hx with ⟨_, -, rfl⟩
      exact hbad
  · intro q st hbad x hx
    cases q <;>
      (simp only [OracleGame.oracleLaw, oracle_forgeLogGame, forgeHandler, hbad, Bool.and_self,
        ite_true, ProbOracleComp.runState_pure, StateT.run_pure, map_pure] at hx
       supp_cases hx
       exact hbad)

private def ForgeFalseInv {ExtTrap : Type} {w : ℕ} (P : VoleActPrims w V)
    (E : Extractor V.CRS ExtTrap (SpendStmt V) (SpendWit V) V.Pi) (ck : V.CK) (crs : V.CRS)
    (td : ExtTrap)
    (st : (ConsLog w V × Option (TagMsg w V × V.Sg)) × ((V.SPK × V.SSK) × List (TagMsg w V))) :
    Prop :=
  st.1.1.Sound P ck crs ∧
    ∀ ctx, st.1.1.ledger.issuedCount ctx = 0 → st.1.1.ledger.HasAccepted ctx →
      st.1.1.escapes w P E crs td = true ∨ st.1.2.isSome = true

private theorem forgeInv_false_law {ExtTrap : Type} (w : ℕ) (P : VoleActPrims w V)
    (E : Extractor V.CRS ExtTrap (SpendStmt V) (SpendWit V) V.Pi) (ck : V.CK) (crs : V.CRS)
    (td : ExtTrap)
    (out : V.Ctx → ConsLog w V × Option (TagMsg w V × V.Sg) → TagMsg w V × V.Sg)
    (A : V.SPK → ProbOracleComp (ModQuery.Reply (w := w) (T := voleActTypes V)) V.Ctx) :
    ∀ z ∈ ((forgeLogGame w P E ck crs td false out).law A).support,
      ForgeFalseInv P E ck crs td z.2 := by
  refine OracleGame.forall_mem_support_law _ _ ?_ ?_ A
  · intro ps hps
    simp only [forgeLogGame, Reduction.game, forgeLogRed, sigGame, bind_assoc, pure_bind] at hps
    supp_cases hps with ⟨keys, -, rfl⟩
    exact ⟨ConsLog.sound_empty P ck crs keys.1, fun _ _ ⟨_, h⟩ => absurd h List.not_mem_nil⟩
  · intro q st h z hz
    cases q with
    | issue ctx c req =>
      simp only [OracleGame.oracleLaw, oracle_forgeLogGame, forgeHandler, Bool.false_and,
        Bool.false_eq_true, ite_false, consHandler, ProbOracleComp.runState_bind,
        ProbOracleComp.runState_sample, ProbOracleComp.runState_query, ProbOracleComp.runState_pure,
        StateT.run_bind, StateT.run_lift, StateT.run_pure, run_sigGame_oracle, map_bind, map_pure,
        bind_assoc, pure_bind] at hz
      supp_cases hz with ⟨salt, _, -, rfl⟩
      refine ⟨h.1.issue ctx c req salt, fun ctx' hiss hhas => ?_⟩
      simp only [ConsLog.issue, Ledger.grant, Function.update_apply] at hiss
      by_cases hctx : ctx' = ctx
      · simp only [hctx, ite_true] at hiss; omega
      · simp only [hctx, ite_false] at hiss
        exact h.2 ctx' hiss hhas
    | spend ctx chal s pres =>
      simp only [OracleGame.oracleLaw, oracle_forgeLogGame, forgeHandler, Bool.false_and,
        Bool.false_eq_true, ite_false] at hz
      by_cases hacc : st.1.1.Accepts P ck crs ctx chal s pres
      · simp only [ite_eq_left hacc, ProbOracleComp.runState_pure, StateT.run_pure, map_pure] at hz
        supp_cases hz
        refine ⟨h.1.spend hacc, fun ctx' hiss hhas => ?_⟩
        by_cases hold : st.1.1.ledger.HasAccepted ctx'
        · rcases h.2 ctx' hiss hold with hesc | hsome
          · exact Or.inl (by
              simp only [ConsLog.escapes, ConsLog.spend, List.any_cons, Bool.or_eq_true]
              exact Or.inr hesc)
          · exact Or.inr (stepForgery_isSome_of_isSome hsome)
        · obtain ⟨nf, hnf⟩ := hhas
          rcases List.mem_cons.mp hnf with heq | hmem
          · have hctx : ctx' = ctx := congrArg Prod.fst heq
            subst hctx
            cases hesc : Escapes P.nizk E (spendRel w .full P) crs td
                (st.1.1.stmt ck ctx' chal pres) pres.2.2.2 with
            | true =>
              exact Or.inl (by
                simp only [ConsLog.escapes, ConsLog.spend, List.any_cons, hesc, Bool.true_or])
            | false =>
              exact Or.inr (stepForgery_isSome_of_no_tag hacc.1.2 hesc
                (h.1.no_tag_of_unissued hiss hold))
          · exact (hold ⟨nf, hmem⟩).elim
      · simp only [ite_eq_right hacc, ProbOracleComp.runState_pure, StateT.run_pure, map_pure] at hz
        supp_cases hz
        exact h
    | refund hd r =>
      simp only [OracleGame.oracleLaw, oracle_forgeLogGame, forgeHandler, Bool.false_and,
        Bool.false_eq_true, ite_false, consHandler] at hz
      rcases hpend : st.1.1.ledger.pending[hd]? with _ | _ | ⟨ctx, pres⟩
      · simp only [hpend, pure_bind, ProbOracleComp.runState_pure, StateT.run_pure, map_pure] at hz
        supp_cases hz; exact h
      · simp only [hpend, pure_bind, ProbOracleComp.runState_pure, StateT.run_pure, map_pure] at hz
        supp_cases hz; exact h
      · by_cases hr : r < 2 ^ w
        · simp only [hpend, dite_eq_left hr, ProbOracleComp.runState_bind,
            ProbOracleComp.runState_sample, ProbOracleComp.runState_query,
            ProbOracleComp.runState_pure, StateT.run_bind, StateT.run_lift, StateT.run_pure,
            run_sigGame_oracle, map_bind, map_pure, bind_assoc, pure_bind] at hz
          supp_cases hz with ⟨salt, _, -, rfl⟩
          exact ⟨h.1.refund hpend ⟨r, hr⟩ salt, h.2⟩
        · simp only [hpend, dite_eq_right hr, pure_bind, ProbOracleComp.runState_pure,
            StateT.run_pure, map_pure] at hz
          supp_cases hz; exact h

private def ForgeTrueInv {w : ℕ} (P : VoleActPrims w V)
    (st : (ConsLog w V × Option (TagMsg w V × V.Sg)) × ((V.SPK × V.SSK) × List (TagMsg w V))) :
    Prop :=
  st.1.1.pk = st.2.1.1 ∧ st.2.2 = st.1.1.tags ∧
    ∀ f, st.1.2 = some f → P.sig.verify st.1.1.pk f.1 f.2 = true ∧ f.1 ∉ st.1.1.tags

private theorem forgeInv_true_law {ExtTrap : Type} (w : ℕ) (P : VoleActPrims w V)
    (E : Extractor V.CRS ExtTrap (SpendStmt V) (SpendWit V) V.Pi) (ck : V.CK) (crs : V.CRS)
    (td : ExtTrap)
    (out : V.Ctx → ConsLog w V × Option (TagMsg w V × V.Sg) → TagMsg w V × V.Sg)
    (A : V.SPK → ProbOracleComp (ModQuery.Reply (w := w) (T := voleActTypes V)) V.Ctx) :
    ∀ z ∈ ((forgeLogGame w P E ck crs td true out).law A).support, ForgeTrueInv P z.2 := by
  refine OracleGame.forall_mem_support_law _ _ ?_ ?_ A
  · intro ps hps
    simp only [forgeLogGame, Reduction.game, forgeLogRed, sigGame, bind_assoc, pure_bind] at hps
    supp_cases hps with ⟨_, -, rfl⟩
    exact ⟨rfl, rfl, fun _ hf => by simp at hf⟩
  · intro q st h z hz
    cases hfound : st.1.2 with
    | some f =>
      have hs : st.1.2.isSome = true := by simp only [hfound, Option.isSome_some]
      cases q <;>
        (simp only [OracleGame.oracleLaw, oracle_forgeLogGame, forgeHandler, hs, Bool.and_self,
          ite_true, ProbOracleComp.runState_pure, StateT.run_pure, map_pure] at hz
         supp_cases hz
         exact h)
    | none =>
      cases q with
      | issue ctx c req =>
        simp only [OracleGame.oracleLaw, oracle_forgeLogGame, forgeHandler, hfound,
          Option.isSome_none, Bool.and_false, Bool.false_eq_true, ite_false, consHandler,
          ProbOracleComp.runState_bind, ProbOracleComp.runState_sample,
          ProbOracleComp.runState_query, ProbOracleComp.runState_pure, StateT.run_bind,
          StateT.run_lift, StateT.run_pure, run_sigGame_oracle, map_bind, map_pure, bind_assoc,
          pure_bind] at hz
        supp_cases hz with ⟨_, _, -, rfl⟩
        exact ⟨h.1, congrArg (List.cons _) h.2.1, fun _ hf => by simp at hf⟩
      | spend ctx chal s pres =>
        simp only [OracleGame.oracleLaw, oracle_forgeLogGame, forgeHandler, hfound,
          Option.isSome_none, Bool.and_false, Bool.false_eq_true, ite_false] at hz
        by_cases hacc : st.1.1.Accepts P ck crs ctx chal s pres
        · simp only [ite_eq_left hacc, ProbOracleComp.runState_pure, StateT.run_pure, map_pure]
            at hz
          supp_cases hz
          exact ⟨h.1, h.2.1, fun _ hf => stepForgery_eq_some hf⟩
        · simp only [ite_eq_right hacc, ProbOracleComp.runState_pure, StateT.run_pure, map_pure]
            at hz
          supp_cases hz
          exact h
      | refund hd r =>
        simp only [OracleGame.oracleLaw, oracle_forgeLogGame, forgeHandler, hfound,
          Option.isSome_none, Bool.and_false, Bool.false_eq_true, ite_false, consHandler] at hz
        rcases hpend : st.1.1.ledger.pending[hd]? with _ | _ | ⟨ctx, pres⟩
        · simp only [hpend, pure_bind, ProbOracleComp.runState_pure, StateT.run_pure, map_pure]
            at hz
          supp_cases hz
          exact ⟨h.1, h.2.1, fun _ hf => by simp at hf⟩
        · simp only [hpend, pure_bind, ProbOracleComp.runState_pure, StateT.run_pure, map_pure]
            at hz
          supp_cases hz
          exact ⟨h.1, h.2.1, fun _ hf => by simp at hf⟩
        · by_cases hr : r < 2 ^ w
          · simp only [hpend, dite_eq_left hr, ProbOracleComp.runState_bind,
              ProbOracleComp.runState_sample, ProbOracleComp.runState_query,
              ProbOracleComp.runState_pure, StateT.run_bind, StateT.run_lift, StateT.run_pure,
              run_sigGame_oracle, map_bind, map_pure, bind_assoc, pure_bind] at hz
            supp_cases hz with ⟨_, _, -, rfl⟩
            exact ⟨h.1, congrArg (List.cons _) h.2.1, fun _ hf => by simp at hf⟩
          · simp only [hpend, dite_eq_right hr, pure_bind, ProbOracleComp.runState_pure,
              StateT.run_pure, map_pure] at hz
            supp_cases hz
            exact ⟨h.1, h.2.1, fun _ hf => by simp at hf⟩

variable [Inhabited V.Nf]

/-- **Signature-forgery reduction for `H2`.** Given the Moderator's public key, sample a commitment
key, an extraction reference string with its trapdoor from `extSetup`, and a fallback salt; run the
stopping `forgeHandler` (`stop = true`) around the signing oracle so that once an accepted `spend`
extracts an unsigned tag no further signing queries are made; and output that tag and signature (or
`dummyForgery` if none was captured). -/
noncomputable def forgeSigReduction {ExtTrap : Type} [Inhabited V.Opn] [Inhabited V.Sg] (w : ℕ)
    (P : VoleActPrims w V) (extSetup : ProbComp (V.CRS × ExtTrap))
    (E : Extractor V.CRS ExtTrap (SpendStmt V) (SpendWit V) V.Pi)
    (A : ConsAdversary w (voleActTypes V)) : Signature.Forger V.SPK (TagMsg w V) V.Sg := fun pk =>
  ProbOracleComp.sample (extractSetup P extSetup) >>= fun s =>
    (forgeLogRed w P E s.1 s.2.1.1 s.2.1.2 true fun _ st =>
      st.2.getD (dummyForgery P s.1 s.2.2)).adv (A (s.1, s.2.1.1)) pk

/-- The signature-forgery reduction for `H2` makes at most as many signing queries as `A` makes
Moderator queries. -/
theorem isQueryBounded_forgeSigReduction {ExtTrap : Type} [Inhabited V.Opn] [Inhabited V.Sg]
    (w : ℕ) (P : VoleActPrims w V) (extSetup : ProbComp (V.CRS × ExtTrap))
    (E : Extractor V.CRS ExtTrap (SpendStmt V) (SpendWit V) V.Pi)
    {A : ConsAdversary w (voleActTypes V)} {q : ℕ}
    (hA : ∀ pp pk, (A pp pk).IsQueryBounded q) (pk : V.SPK) :
    (forgeSigReduction w P extSetup E A pk).IsQueryBounded q := by
  refine ProbOracleComp.isCostBounded_sample_bind fun s => ?_
  have h := (forgeLogRed w P E s.1 s.2.1.1 s.2.1.2 true fun _ st =>
    st.2.getD (dummyForgery P s.1 s.2.2)).isQueryBounded_adv
      (isQueryBounded_forgeHandler w P E s.1 s.2.1.1 s.2.1.2 true) (hA (s.1, s.2.1.1)) pk
  rw [Nat.one_mul] at h
  exact h

variable [Fintype V.Nf]

/-- **Reference-string distinguisher for `H2`.** Given `crs`, sample a commitment key and run
`forgeGame` of VOLE-ACT against `A`. -/
noncomputable def forgeCrsDist (w : ℕ) (P : VoleActPrims w V)
    (A : ConsAdversary w (voleActTypes V)) : V.CRS → Experiment := fun crs =>
  P.com.keyGen >>= fun ck => (forgeGame (voleAct w .full P).toActScheme (ck, crs)).run (A (ck, crs))

/-- **Unissued-context unforgeability (`H2`) of VOLE-ACT.** For every balance width `w` (no
`1 < 2 ^ w` needed), every extraction setup `extSetup` and extractor `E`, and every adversary `A`,
the probability that `A` gets any presentation accepted (including `s = 0` and `s = 0 → refund`
bootstrapping) in a named context with `issuedCount = 0` is at most the sum of three primitive
advantages: extraction reference-string indistinguishability, knowledge soundness under `extSetup`
(reusing `consKsReduction`), and existential unforgeability of the signature scheme. No commitment
binding term is needed. -/
theorem actForgeAdv_voleAct_le {ExtTrap : Type} [Inhabited V.Opn] [Inhabited V.Sg] (w : ℕ)
    (P : VoleActPrims w V) (extSetup : ProbComp (V.CRS × ExtTrap))
    (E : Extractor V.CRS ExtTrap (SpendStmt V) (SpendWit V) V.Pi)
    (A : ConsAdversary w (voleActTypes V)) :
    actForgeAdv (voleAct w .full P).toActScheme A ≤
      (distAdvantage P.nizk.setup (Prod.fst <$> extSetup) (forgeCrsDist w P A) : ℝ) +
        ksAdv P.nizk extSetup E (spendRel w .full P) (consKsReduction w P A) +
        sigUfAdv P.sig (forgeSigReduction w P extSetup E A) := by
  have hsetup : Credential.forgeExperiment (voleAct w .full P).toActScheme A =
      P.com.keyGen >>= fun ck => P.nizk.setup >>= fun crs =>
        (forgeGame (voleAct w .full P).toActScheme (ck, crs)).run (A (ck, crs)) := by
    simp only [Credential.forgeExperiment, voleAct, bind_assoc, pure_bind]
  have hcrs := pr_le_extCrs_add P.nizk extSetup P.com.keyGen
    (fun ck crs => (forgeGame (voleAct w .full P).toActScheme (ck, crs)).run (A (ck, crs)))
  let out (s : V.CK × (V.CRS × ExtTrap) × V.Salt) :
      V.Ctx → ConsLog w V × Option (TagMsg w V × V.Sg) → TagMsg w V × V.Sg :=
    fun _ st => st.2.getD (dummyForgery P s.1 s.2.2)
  let out' (s : V.CK × (V.CRS × ExtTrap) × V.Salt) : V.Ctx → ConsLog w V → TagMsg w V × V.Sg :=
    fun _ _ => dummyForgery P s.1 s.2.2
  let G₀ (s : V.CK × (V.CRS × ExtTrap) × V.Salt) :=
    forgeLogGame w P E s.1 s.2.1.1 s.2.1.2 false (out s)
  let G₁ (s : V.CK × (V.CRS × ExtTrap) × V.Salt) :=
    forgeLogGame w P E s.1 s.2.1.1 s.2.1.2 true (out s)
  let Gc (s : V.CK × (V.CRS × ExtTrap) × V.Salt) := consLogGame w P s.1 s.2.1.1 (out' s)
  let Y₀ (s : V.CK × (V.CRS × ExtTrap) × V.Salt) : Experiment :=
    ((Gc s).withFinish fun _ st => st.1.escapes w P E s.2.1.1 s.2.1.2).run (A (s.1, s.2.1.1))
  let Y₁ (s : V.CK × (V.CRS × ExtTrap) × V.Salt) : Experiment :=
    (G₁ s).run (A (s.1, s.2.1.1))
  have hsplit : Pr[extractSetup P extSetup >>= fun s =>
      (forgeGame (voleAct w .full P).toActScheme (s.1, s.2.1.1)).run (A (s.1, s.2.1.1))] ≤
      Pr[extractSetup P extSetup >>= Y₀] + Pr[extractSetup P extSetup >>= Y₁] := by
    let Y : Fin 2 → V.CK × (V.CRS × ExtTrap) × V.Salt → Experiment := fun | 0 => Y₀ | 1 => Y₁
    have hsum := pr_le_sum_of_eval_le (Finset.univ : Finset (Fin 2))
      (eval_bind_true_le_sum Finset.univ (extractSetup P extSetup)
        (X := fun s => (forgeGame (voleAct w .full P).toActScheme (s.1, s.2.1.1)).run
          (A (s.1, s.2.1.1))) (Y := Y) fun s _ => ?_)
    · simpa only [Fin.sum_univ_two, Y] using hsum
    · simp only [Fin.sum_univ_two, Y]
      have hproj := map_forgeToCons_law w P E s.1 s.2.1.1 s.2.1.2 (out s) (out' s)
        (A (s.1, s.2.1.1))
      have hbridge : ProbComp.eval
          ((forgeGame (voleAct w .full P).toActScheme (s.1, s.2.1.1)).run (A (s.1, s.2.1.1))) =
          ProbComp.eval (((G₀ s).withFinish fun ctx st =>
            decide (st.1.1.ledger.issuedCount ctx = 0 ∧ st.1.1.ledger.HasAccepted ctx)).run
              (A (s.1, s.2.1.1))) := by
        rw [forgeGame, OracleGame.eval_run, OracleGame.eval_run, OracleGame.law_withFinish,
          OracleGame.law_withFinish,
          ← map_consRep_law w P s.1 s.2.1.1 (out' s) (A (s.1, s.2.1.1)), ← hproj, PMF.map_comp,
          PMF.map_comp]
        rfl
      let g : Fin 2 → V.Ctx →
          (ConsLog w V × Option (TagMsg w V × V.Sg)) × ((V.SPK × V.SSK) × List (TagMsg w V)) →
          Bool := fun
        | 0 => fun _ st => st.1.1.escapes w P E s.2.1.1 s.2.1.2
        | 1 => fun _ st => st.1.2.isSome
      have hunion := OracleGame.eval_run_true_le_sum (Finset.univ : Finset (Fin 2)) (G₀ s)
        (fun ctx st => decide (st.1.1.ledger.issuedCount ctx = 0 ∧ st.1.1.ledger.HasAccepted ctx))
        g (A (s.1, s.2.1.1)) fun z hz hwin => by
          have hinv := forgeInv_false_law w P E s.1 s.2.1.1 s.2.1.2 (out s) (A (s.1, s.2.1.1)) z hz
          obtain ⟨hiss, hhas⟩ := decide_eq_true_eq.mp hwin
          rcases hinv.2 z.1 hiss hhas with hesc | hsome
          · exact ⟨0, Finset.mem_univ _, hesc⟩
          · exact ⟨1, Finset.mem_univ _, hsome⟩
      simp only [Fin.sum_univ_two, g] at hunion
      have hesc_eq : ProbComp.eval (((G₀ s).withFinish fun _ st =>
          st.1.1.escapes w P E s.2.1.1 s.2.1.2).run (A (s.1, s.2.1.1))) =
          ProbComp.eval (Y₀ s) := by
        dsimp only [Y₀, Gc]
        rw [OracleGame.eval_run, OracleGame.eval_run, OracleGame.law_withFinish,
          OracleGame.law_withFinish, ← hproj, PMF.map_comp]
        rfl
      have hbad_eq : ProbComp.eval (((G₀ s).withFinish fun _ st => st.1.2.isSome).run
          (A (s.1, s.2.1.1))) true =
          ProbComp.eval (((G₁ s).withFinish fun _ st => st.1.2.isSome).run
            (A (s.1, s.2.1.1))) true := by
        simp only [OracleGame.eval_run_true, OracleGame.law_withFinish]
        exact OracleGame.toOuterMeasure_bad_eq_of_identicalUntilBad (G₀ s) (G₁ s)
          (fun st => st.1.2.isSome = true) rfl
          (identicalUntilBad_forgeLogGame w P E s.1 s.2.1.1 s.2.1.2 (out s)) (A (s.1, s.2.1.1))
      have hbad_le : ProbComp.eval (((G₁ s).withFinish fun _ st => st.1.2.isSome).run
          (A (s.1, s.2.1.1))) true ≤ ProbComp.eval (Y₁ s) true := by
        refine OracleGame.eval_run_true_le_of_imp (G₁ s) _ (G₁ s).finish (A (s.1, s.2.1.1))
          fun z hz hsome => ?_
        have hinv := forgeInv_true_law w P E s.1 s.2.1.1 s.2.1.2 (out s) (A (s.1, s.2.1.1)) z hz
        obtain ⟨f, hf⟩ := Option.isSome_iff_exists.mp hsome
        obtain ⟨hv, hfresh⟩ := hinv.2.2 f hf
        simp only [G₁, forgeLogGame, Reduction.game, forgeLogRed, sigGame, out, hf,
          Option.getD_some, ← hinv.1, hinv.2.1, hv, hfresh, not_false_eq_true, decide_true,
          Bool.and_self]
      rw [hbridge]
      refine hunion.trans ?_
      rw [hesc_eq, hbad_eq]
      exact add_le_add le_rfl hbad_le
  have hX := eval_extractSetup_bind P extSetup fun ck ct =>
    (forgeGame (voleAct w .full P).toActScheme (ck, ct.1)).run (A (ck, ct.1))
  have hY₀ : ProbComp.eval (extractSetup P extSetup >>= Y₀) =
      ProbComp.eval
        (ksExperiment P.nizk extSetup E (spendRel w .full P) (consKsReduction w P A)) := by
    have hdrop := eval_extractSetup_bind P extSetup fun ck ct =>
      consTrace w P ck ct.1 (A (ck, ct.1)) >>= fun z =>
        pure (z.2.1.escapes w P E ct.1 ct.2)
    have heq : Y₀ = fun s => consTrace w P s.1 s.2.1.1 (A (s.1, s.2.1.1)) >>= fun z =>
        pure (z.2.1.escapes w P E s.2.1.1 s.2.1.2) := by
      funext s
      exact OracleGame.run_eq_exec _ _
    rw [heq, hdrop]
    simp only [ksExperiment, consKsReduction, ConsLog.escapes, bind_assoc, pure_bind,
      ProbComp.eval_bind]
    exact PMF.bind_comm _ _ _
  have hY₁ : ProbComp.eval (extractSetup P extSetup >>= Y₁) =
      ProbComp.eval ((sigGame P.sig).run (forgeSigReduction w P extSetup E A)) := by
    unfold forgeSigReduction
    rw [eval_run_sample_bind]
    refine congrArg ProbComp.eval (congrArg _ (funext fun s => ?_))
    exact Reduction.run_game _ _ _
  rw [actForgeAdv, hsetup]
  rw [hX, hY₀, hY₁] at hsplit
  unfold forgeCrsDist ksAdv sigUfAdv
  linarith

end Forge

end MoleSpec.Credential
