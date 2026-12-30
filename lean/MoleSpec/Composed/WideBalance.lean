module

public import MoleSpec.Composed.Reductions.Endorsement
public import MoleSpec.Composed.Reductions.Credential
public import MoleSpec.Moderation.WideBalance
public import MoleSpec.Credential.VoleAct
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Tactic.SuppCases

/-!
# Composed three-layer protocol with parameterized balance width (`1..64` bits)

The core `MoleSpec.Composed` modules fix Credential balances and Moderation wire amounts to 16 bits
(`U16`), preserving all existing `Moderation.Msg`, `Deploy.WireMsg`, and `MoleSpec.Composed`
signatures unchanged. This additive module lifts the unified three-layer composition to any valid
balance width `w` in `1..64` bits (`Moderation.ValidBalanceWidth w`) with 4-octet (`Deploy.U32`)
wire amounts (`Moderation.WideBalance`), and explicitly captures the `t' + r < 2 ^ w` refund and
finalization overflow boundary in both `Moderation.finalizeBalanceW` and `Credential.voleAct`.

## Main definitions

* `MoleSpec.Composed.ConfigW`, `MoleSpec.Composed.JointStateW`, `MoleSpec.Composed.QueryW`,
  `MoleSpec.Composed.ConfigW.jointGameW`, `MoleSpec.Composed.ConfigW.jointExpW`: the parameterized-
  width three-layer game with `Deploy.U32` wire amounts and `Moderation.Deployment.CapOkW w`.
* `MoleSpec.Composed.JInvW`: joint invariant for `jointGameW`.
* `MoleSpec.Composed.ConfigW.ihatAdvW`, `MoleSpec.Composed.ConfigW.actMultiAdvW`,
  `MoleSpec.Composed.ConfigW.actAdvW`, `MoleSpec.Composed.ConfigW.authAdvW`: explicit single-layer
  reductions with query bounds.

## Main results

* **VOLE-ACT refund/finalize overflow boundary (`t' + r < 2 ^ w`):**
  `voleAct_update_eq_none_of_ge_two_pow`, `voleAct_finalizeUpdate_eq_some_iff`,
  `voleAct_finalizeUpdate_eq_none_of_overflow`, `voleAct_finalizeUpdate_balance_of_some`,
  `voleAct_finalizeUpdate_matches_finalizeBalanceW`.
* **Parameterized-width composed security:** `jinvW_of_mem_support`, `e2e_wide_S5`, `e2e_wide_S7`,
  `e2e_wide_S7_payload`, `e2e_wide_S10`, `e2e_wide_refund_cap`, `e2e_rate_limit_wide`,
  `e2e_rate_limit_wide_noTopUp`, `e2e_rate_limit_wide_16`, plus explicit query bounds
  (`isQueryBounded_ihatAdvW`, `isQueryBounded_actAdvW`, `isQueryBounded_authAdvW`).
-/

@[expose] public section

namespace MoleSpec.Composed

open Cslib Cslib.Crypto Cslib.Probability AnonymousToken MintPresent Deploy
open scoped Endorsement NNReal ENNReal

/-! ### Explicit VOLE-ACT refund / finalize overflow characterization (`t' + r < 2 ^ w`) -/

section VoleActOverflow

variable {V : Credential.VoleActTypes} [Inhabited V.Ctx] [DecidableEq V.Com]
  [Fintype V.Nf] [Inhabited V.Nf] [Fintype V.Salt] [Nonempty V.Salt]

/-- In `Credential.voleAct`, `update` rejects any 4-octet wire refund `r : U32` with `2 ^ w ≤ r`.
-/
theorem voleAct_update_eq_none_of_ge_two_pow {w : ℕ} (b : Credential.Binding)
    (P : Credential.VoleActPrims w V) (pp : V.CK × V.CRS) (sk : V.SPK × V.SSK) (ctx : V.Ctx)
    (pres : Credential.VPres V) {r : U32} (hr : 2 ^ w ≤ r.val) :
    (Credential.voleAct w b P).update pp sk ctx pres r.val = pure none := by
  have hnot : ¬(r.val < 2 ^ w) := Nat.not_lt.mpr hr
  simp [Credential.voleAct, hnot]

/-- Exact characterization of `Credential.voleAct.finalizeUpdate` for a 4-octet wire refund `r`:
succeeds iff `Moderation.UpdateOverflowOk w ps.t' r` (`ps.t' + r < 2 ^ w`) and the Moderator's
signature verifies on the replacement tag. -/
theorem voleAct_finalizeUpdate_eq_some_iff {w : ℕ} (b : Credential.Binding)
    (P : Credential.VoleActPrims w V) (pp : V.CK × V.CRS) (pk : V.SPK) (ctx : V.Ctx)
    (ps : Credential.VPresState V) (r : U32) (salt : V.Salt) (sig : V.Sg)
    (cred' : Credential.VCred V) :
    (Credential.voleAct w b P).finalizeUpdate pp pk ctx ps (r.val, salt, sig) = some cred' ↔
      ∃ hov : Moderation.UpdateOverflowOk w ps.t' r,
        P.sig.verify pk
            (Credential.tagMsg b ps.com' salt false ctx
              ⟨r.val, Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hov⟩) sig = true ∧
          cred' = ⟨ps.nf', ps.t', ps.opn', ps.com', salt, false, r.val, sig⟩ := by
  simp only [Credential.voleAct, Moderation.UpdateOverflowOk]
  by_cases hov : ps.t' + r.val < 2 ^ w
  · rw [dite_eq_left hov]
    by_cases hv : P.sig.verify pk
        (Credential.tagMsg b ps.com' salt false ctx
          ⟨r.val, Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hov⟩) sig = true
    · rw [ite_eq_left hv, Option.some.injEq]
      exact ⟨fun h => ⟨hov, hv, h.symm⟩, fun ⟨_, _, h⟩ => h.symm⟩
    · rw [ite_eq_right hv]
      exact ⟨fun h => (by cases h), fun ⟨_, h, _⟩ => False.elim (hv h)⟩
  · rw [dite_eq_right hov]
    exact ⟨fun h => (by cases h), fun ⟨h, _, _⟩ => False.elim (hov h)⟩

/-- `Credential.voleAct.finalizeUpdate` rejects whenever `t' + r ≥ 2 ^ w` overflows the `w`-bit
balance width (`¬ Moderation.UpdateOverflowOk w ps.t' r`). -/
theorem voleAct_finalizeUpdate_eq_none_of_overflow {w : ℕ} (b : Credential.Binding)
    (P : Credential.VoleActPrims w V) (pp : V.CK × V.CRS) (pk : V.SPK) (ctx : V.Ctx)
    (ps : Credential.VPresState V) {r : U32} (salt : V.Salt) (sig : V.Sg)
    (hov : ¬ Moderation.UpdateOverflowOk w ps.t' r) :
    (Credential.voleAct w b P).finalizeUpdate pp pk ctx ps (r.val, salt, sig) = none := by
  have hnot : ¬(ps.t' + r.val < 2 ^ w) := hov
  simp [Credential.voleAct, hnot]

/-- Every Credential accepted by `Credential.voleAct.finalizeUpdate` satisfies
`Moderation.UpdateOverflowOk w ps.t' r` and carries updated balance `ps.t' + r.val`. -/
theorem voleAct_finalizeUpdate_balance_of_some {w : ℕ} (b : Credential.Binding)
    (P : Credential.VoleActPrims w V) (pp : V.CK × V.CRS) (pk : V.SPK) (ctx : V.Ctx)
    (ps : Credential.VPresState V) (r : U32) (salt : V.Salt) (sig : V.Sg)
    {cred' : Credential.VCred V}
    (hfin : (Credential.voleAct w b P).finalizeUpdate pp pk ctx ps (r.val, salt, sig) =
      some cred') :
    Moderation.UpdateOverflowOk w ps.t' r ∧
      ((Credential.voleAct w b P).balance cred').val = ps.t' + r.val := by
  obtain ⟨hov, -, rfl⟩ := (voleAct_finalizeUpdate_eq_some_iff b P pp pk ctx ps r salt sig _).mp hfin
  refine ⟨hov, ?_⟩
  have hlt : ps.t' + r.val < 2 ^ w := hov
  simp [Credential.voleAct, hlt]

/-- Whenever `ps.t' = c.val - s.val` for a spend `s ≤ c`, a successful
`Credential.voleAct.finalizeUpdate` yields the exact `w`-bit balance computed by
`Moderation.finalizeBalanceW w c s r`. -/
theorem voleAct_finalizeUpdate_matches_finalizeBalanceW {w : ℕ} (b : Credential.Binding)
    (P : Credential.VoleActPrims w V) (pp : V.CK × V.CRS) (pk : V.SPK) (ctx : V.Ctx)
    (ps : Credential.VPresState V) {c : Balance w} {s r : U32} (hs : s.val ≤ c.val)
    (ht' : ps.t' = c.val - s.val) (salt : V.Salt) (sig : V.Sg) {cred' : Credential.VCred V}
    (hfin : (Credential.voleAct w b P).finalizeUpdate pp pk ctx ps (r.val, salt, sig) =
      some cred') :
    Moderation.finalizeBalanceW w c s r = some ((Credential.voleAct w b P).balance cred') := by
  obtain ⟨hov, hbal⟩ := voleAct_finalizeUpdate_balance_of_some b P pp pk ctx ps r salt sig hfin
  exact Moderation.finalizeBalanceW_eq_some_iff.mpr ⟨hs, ht' ▸ hov, ht' ▸ hbal⟩

end VoleActOverflow

/-! ### Parameterized-width three-layer types, configuration, and game -/

/-- Parameterized-width spend challenge parameters (`Deploy.U32` amounts). -/
abbrev SpendParamsW (K : Carriers) (M : ℕ) : Type := Moderation.SpendParamsW (Fin M) K.RP

/-- Parameterized-width receipt. -/
abbrev ReceiptW (K : Carriers) (M : ℕ) : Type :=
  Moderation.ReceiptW (Fin M) K.RP K.cred.Nf K.Tag

/-- Parameterized-width authenticated Moderation message (`Deploy.U32` amounts). -/
abbrev MsgW (K : Carriers) (M : ℕ) : Type := Moderation.MsgW (Fin M) K.RP K.cred.Nf K.Tag

/-- Parameterized-width Moderation presentation record. -/
abbrev PresentationW (K : Carriers) (M : ℕ) : Type :=
  Moderation.PresentationW (Fin M) K.RP K.cred.Nf K.Tag

/-- Parameterized-width Relying Party session record. -/
abbrev SessionW (K : Carriers) (M : ℕ) : Type :=
  Moderation.SessionW (Fin M) K.RP K.cred.Nf K.Tag

/-- Parameterized-width Relying Party refund grant record. -/
abbrev GrantW (K : Carriers) (M : ℕ) : Type := Moderation.GrantW (Fin M) K.RP K.cred.Nf K.Tag

/-- Parameterized-width Moderation update record. -/
abbrev UpdateW (K : Carriers) (M : ℕ) : Type := Moderation.UpdateW (Fin M) K.RP K.cred.Nf K.Tag

/-- Parameterized-width Moderation memory of honest Relying Parties and Moderators. -/
abbrev ModMemW (K : Carriers) (M : ℕ) : Type := Moderation.StateW (Fin M) K.RP K.cred.Nf K.Tag

/-- Parameterized-width authenticator challenger state. -/
abbrev AuthStateW (K : Carriers) (M : ℕ) : Type :=
  Moderation.AStateW K.KeyIdx K.AuthKey (Fin M) K.RP K.cred.Nf K.Tag

/-- Parameterized-width authenticator oracle interface. -/
abbrev AuthSpecW (K : Carriers) (M : ℕ) : Auth.Query K.KeyIdx (MsgW K M) K.Tag → Type :=
  Moderation.AuthSpecW K.KeyIdx K.AuthKey (Fin M) K.RP K.cred.Nf K.Tag

/-- Parameterized-width multi-Moderator Credential conservation oracle interface. -/
abbrev MultiCredSpecW (w : ℕ) (K : Carriers) (M : ℕ) :
    Credential.MultiQuery M (Credential.ModQuery w K.cred) → Type :=
  Credential.MultiQuery.Reply (n := M) (Credential.ModQuery.Reply (w := w) (T := K.cred))
    K.cred.SK

/-- Three-layer MOLE deployment configuration parameterized by balance width `w` (`1 ≤ w ≤ 64`)
with 4-octet (`Deploy.U32`) wire amounts. Preserves `Composed.Config` unchanged. -/
structure ConfigW (w : ℕ) (K : Carriers) (N M : ℕ) [DecidableEq K.endorse.PK] where
  /-- Proof that `1 ≤ w ≤ 64` per `{#moderator-configuration-format}`. -/
  validWidth : Moderation.ValidBalanceWidth w
  /-- Endorsement scheme (`VOLE-IHAT`). -/
  ihat : Endorsement.IhatScheme K.endorse
  /-- `w`-bit Credential scheme (`VOLE-ACT`). -/
  act : Credential.ActScheme w K.cred
  /-- Authenticator over `MsgW` (4-octet `U32` wire amounts). -/
  auth : AuthScheme K.KeyIdx K.AuthKey K.AuthPub (MsgW K M) K.Tag
  /-- Key assignment, Moderator ownership, and active `Moderation.Fixes` rules. -/
  deploy : Moderation.Deployment K.KeyIdx (Fin M) K.RP
  /-- Duplicate-free list of Relying Parties assigned to each Moderator. -/
  rpsOf : Fin M → List K.RP
  /-- Exact membership characterization of `rpsOf`. -/
  mem_rpsOf : ∀ m r, r ∈ rpsOf m ↔ deploy.moderatorOf (deploy.keyOf r) = m
  /-- No duplicate entries in `rpsOf m`. -/
  rpsOf_nodup : ∀ m, (rpsOf m).Nodup
  /-- Two-stage Endorsement binding. -/
  bind : Endorsement.Binding K.endorse (Fin M) K.cred.IssueReq
  /-- Each Moderator's accepted Endorsement policy. -/
  policy : Fin M → (Fin N → K.endorse.PK) → EndorsementPolicy K.endorse.PK K.endorse.Context
  /-- Each Moderator's active credential context. -/
  credCtx : Fin M → K.cred.Ctx
  /-- Each Moderator's `w`-bit initial balance (`Balance w`). -/
  initBal : Fin M → Balance w
  /-- Moderator-side per-origin `maxTopUp` cap (4-octet `U32`). -/
  maxAllowedTopUp : Fin M → K.RP → U32
  /-- Credential presentation challenge derivation from `(origin, params, spendCtx)`. -/
  spendChal : K.RP → SpendParamsW K M → K.Tag → K.cred.Chal

namespace ConfigW

variable {w : ℕ} {K : Carriers} {N M : ℕ} [DecidableEq K.endorse.PK]

private theorem le_foldr_maxW : ∀ {l : List ℕ} {x : ℕ}, x ∈ l → x ≤ l.foldr max 0
  | [], _, hx => absurd hx List.not_mem_nil
  | y :: ys, x, hx => by
    rw [List.foldr_cons]
    rcases List.mem_cons.mp hx with rfl | hx
    · exact le_max_left _ _
    · exact (le_foldr_maxW hx).trans (le_max_right _ _)

/-- Largest number of Relying Parties assigned to any Moderator in `cfg`. -/
def maxRps (cfg : ConfigW w K N M) : ℕ :=
  ((List.finRange M).map fun m => (cfg.rpsOf m).length).foldr max 0

/-- Every Moderator's Relying Party list has length at most `cfg.maxRps`. -/
theorem length_rpsOf_le_maxRps (cfg : ConfigW w K N M) (m : Fin M) :
    (cfg.rpsOf m).length ≤ cfg.maxRps :=
  le_foldr_maxW (List.mem_map_of_mem (List.mem_finRange m))

/-- Public Endorsement verification at Moderator `m`. -/
def endCheck (cfg : ConfigW w K N M) (pks : Fin N → K.endorse.PK) (m : Fin M) :
    Endorsement.Verify (ihatTypes K.endorse) :=
  fun r =>
    let pol := cfg.policy m pks
    cfg.ihat.scheme.verifyRedeem
      ⟨pol.anchorSet, pol.issuanceContext, cfg.bind.red m, r.chal, pol.presentationLimit⟩ r.req

/-- Whether Moderator `m`'s Endorsement policy is well formed and trusts only honest Anchors. -/
def PolicyHonest (cfg : ConfigW w K N M) (m : Fin M) (pks : Fin N → K.endorse.PK) : Prop :=
  (cfg.policy m pks).WellFormed ∧
    IHAT.allHonestAnchors pks (cfg.policy m pks).anchorSet = true

instance (cfg : ConfigW w K N M) (m : Fin M) (pks : Fin N → K.endorse.PK) :
    Decidable (cfg.PolicyHonest m pks) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- Pre-verification checks on a parameterized-width spend request: origin key belongs to
`p.moderator`, `FIX_ORIGIN` matches, `p.spend.val < 2 ^ w` fits in the balance width, and
`p.maxTopUp ≤ cfg.maxAllowedTopUp p.moderator origin`. -/
def SpendPreOkW (cfg : ConfigW w K N M) (origin : K.RP) (p : SpendParamsW K M) : Prop :=
  cfg.deploy.moderatorOf (cfg.deploy.keyOf origin) = p.moderator ∧
    (cfg.deploy.fixes.origin = true → p.origin = some origin) ∧
    p.spend.val < 2 ^ w ∧
    p.maxTopUp ≤ cfg.maxAllowedTopUp p.moderator origin

instance [DecidableEq K.RP] (cfg : ConfigW w K N M) (origin : K.RP) (p : SpendParamsW K M) :
    Decidable (cfg.SpendPreOkW origin p) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

/-- Whether receipts are bound to a single Relying Party origin (`FIX_ORIGIN` or injective
`keyOf`). -/
def OriginBound (cfg : ConfigW w K N M) : Prop :=
  cfg.deploy.fixes.origin = true ∨ Function.Injective cfg.deploy.keyOf

end ConfigW

/-- Presentation-to-handle link in `JointStateW`. -/
structure PresEntryW (K : Carriers) (M : ℕ) where
  /-- Moderation presentation record. -/
  presentation : PresentationW K M
  /-- Pending handle in `Credential.Ledger.pending`. -/
  handle : ℕ
  /-- Raw wire Credential presentation. -/
  pres : K.cred.Pres

/-- Joint state of the parameterized-width three-layer MOLE game. -/
structure JointStateW (K : Carriers) (N M : ℕ) where
  /-- Honest Anchor key pairs. -/
  anchorKeys : Fin N → IHAT.KeyPair K.endorse.PK K.endorse.SK
  /-- Honest Anchor grant log. -/
  omuf : IHAT.OmufState (ihatTypes K.endorse) N
  /-- Per-Moderator Endorsement replay ledger. -/
  endLedger : Fin M → Endorsement.Ledger (ihatTypes K.endorse)
  /-- Accepted Endorsement redemptions, newest first. -/
  redemptions : List (Redemption K M)
  /-- Shared Credential public parameters. -/
  actPP : K.cred.PP
  /-- Multi-Moderator Credential state. -/
  cred : Credential.MultiState M (Credential.ModState K.cred)
  /-- Parameterized-width Moderation memory. -/
  mod : ModMemW K M
  /-- Authenticator challenger state over `MsgW`. -/
  auth : AuthStateW K M
  /-- Presentation-to-handle link table, oldest first. -/
  presTable : List (PresEntryW K M)
  /-- Cached Credential updates, oldest first. -/
  updCache : List (UpdateW K M × K.cred.Upd)
  /-- Directly corrupted Relying Parties. -/
  directCorruptRPs : Finset K.RP

/-- Look up the `PresEntryW` recorded for receipt `x`. -/
def findPresInW {K : Carriers} {M : ℕ} [DecidableEq K.RP] [DecidableEq K.cred.Nf]
    [DecidableEq K.Tag] (tbl : List (PresEntryW K M)) (x : ReceiptW K M) :
    Option (PresEntryW K M) :=
  tbl.find? fun e => decide (e.presentation.receipt = x)

/-- Look up a cached Credential update for `(pr, amt)`. -/
def findCachedInW {K : Carriers} {M : ℕ} [DecidableEq K.RP] [DecidableEq K.cred.Nf]
    [DecidableEq K.Tag] (cache : List (UpdateW K M × K.cred.Upd)) (pr : PresentationW K M)
    (amt : U32) : Option K.cred.Upd :=
  (cache.find? fun p => decide (p.1.presentation = pr ∧ p.1.amount = amt)).map Prod.snd

/-- Whether `mod` already records an update for presentation `pr`. -/
def hasUpdateInW {K : Carriers} {M : ℕ} [DecidableEq K.RP] [DecidableEq K.cred.Nf]
    [DecidableEq K.Tag] (mod : ModMemW K M) (pr : PresentationW K M) : Bool :=
  mod.updates.any fun v => decide (v.presentation = pr)

namespace JointStateW

variable {w : ℕ} {K : Carriers} {N M : ℕ}

/-- Public keys of the `N` honest Anchors. -/
def anchorPKs (st : JointStateW K N M) : Fin N → K.endorse.PK := fun k => (st.anchorKeys k).pk

/-- Accepted Endorsement redemptions at Moderator `m`, newest first. -/
def redemptionsAt (st : JointStateW K N M) (m : Fin M) : List (Redemption K M) :=
  st.redemptions.filter fun rd => decide (rd.moderator = m)

/-- Accepted `(req, token)` attempts at Moderator `m`, newest first. -/
def attempts (st : JointStateW K N M) (m : Fin M) :
    Endorsement.Attempts K.endorse K.cred.IssueReq :=
  attemptsOf st.redemptions m

/-- Moderation presentations accepted by Moderator `m`, oldest first. -/
def presentedAt (st : JointStateW K N M) (m : Fin M) : List (PresentationW K M) :=
  st.mod.presented.filter fun pr => decide (pr.receipt.spent.params.moderator = m)

/-- Moderation updates recorded by Moderator `m`, oldest first. -/
def updatesAt (st : JointStateW K N M) (m : Fin M) : List (UpdateW K M) :=
  st.mod.updates.filter fun u => decide (u.presentation.receipt.spent.params.moderator = m)

/-- Honest Anchor grants credited toward Moderator `m`'s Endorsement policy. -/
def anchorGrants [DecidableEq K.endorse.PK] [DecidableEq K.endorse.Context]
    (cfg : ConfigW w K N M) (st : JointStateW K N M) (m : Fin M) : ℕ :=
  let pol := cfg.policy m st.anchorPKs
  st.omuf.budgetOn st.anchorPKs pol.anchorSet pol.issuanceContext

/-- Presentation limit `L` of Moderator `m`'s Endorsement policy. -/
def showLimit [DecidableEq K.endorse.PK] (cfg : ConfigW w K N M) (st : JointStateW K N M)
    (m : Fin M) : ℕ :=
  (cfg.policy m st.anchorPKs).presentationLimit

section AccountingW

variable [DecidableEq K.endorse.PK] [DecidableEq K.KeyIdx] (cfg : ConfigW w K N M)
  (st : JointStateW K N M) (m : Fin M)

/-- Uncorrupted-key sessions at Moderator `m`. -/
def honestSessionsW : List (SessionW K M) :=
  st.mod.sessions.filter fun q =>
    decide (cfg.deploy.moderatorOf (cfg.deploy.keyOf q.rp) = m ∧
      cfg.deploy.keyOf q.rp ∉ st.auth.corrupted)

/-- Uncorrupted-key refund grants at Moderator `m`. -/
def honestGrantsW : List (GrantW K M) :=
  st.mod.grants.filter fun g =>
    decide (cfg.deploy.moderatorOf (cfg.deploy.keyOf g.rp) = m ∧
      cfg.deploy.keyOf g.rp ∉ st.auth.corrupted)

/-- Uncorrupted-key accepted presentations at Moderator `m`. -/
def honestPresentedW : List (PresentationW K M) :=
  (st.presentedAt m).filter fun pr => decide (cfg.deploy.keyOf pr.origin ∉ st.auth.corrupted)

/-- Corrupted-key accepted presentations at Moderator `m`. -/
def corruptPresentedW : List (PresentationW K M) :=
  (st.presentedAt m).filter fun pr => decide (cfg.deploy.keyOf pr.origin ∈ st.auth.corrupted)

/-- Uncorrupted-key updates at Moderator `m`. -/
def honestUpdatesW : List (UpdateW K M) :=
  (st.updatesAt m).filter fun u =>
    decide (cfg.deploy.keyOf u.presentation.origin ∉ st.auth.corrupted)

/-- Corrupted-key updates at Moderator `m`. -/
def corruptUpdatesW : List (UpdateW K M) :=
  (st.updatesAt m).filter fun u =>
    decide (cfg.deploy.keyOf u.presentation.origin ∈ st.auth.corrupted)

/-- Total credits spent across uncorrupted-key sessions at Moderator `m`. -/
def honestRpSpendW : ℕ :=
  ((st.honestSessionsW cfg m).map fun q => q.receipt.spent.params.spend.val).sum

/-- Total refunds authorized by uncorrupted-key Relying Parties of Moderator `m`. -/
def honestRpRefundsW : ℕ := ((st.honestGrantsW cfg m).map fun g => g.amount.val).sum

/-- Total credits spent in corrupted-key presentations at Moderator `m`. -/
def corruptPresentedSpendW : ℕ :=
  ((st.corruptPresentedW cfg m).map fun pr => pr.receipt.spent.params.spend.val).sum

/-- Total `maxTopUp` allowance across corrupted-key presentations at Moderator `m`. -/
def corruptPresentedTopUpW : ℕ :=
  ((st.corruptPresentedW cfg m).map fun pr => pr.receipt.spent.params.maxTopUp.val).sum

/-- Total refunds issued for corrupted-key presentations at Moderator `m`. -/
def corruptUpdatedRefundW : ℕ :=
  ((st.corruptUpdatesW cfg m).map fun u => u.amount.val).sum

end AccountingW

end JointStateW

/-- Oracle queries of the parameterized-width three-layer MOLE game (`Deploy.U32` wire amounts). -/
inductive QueryW (K : Carriers) (N M : ℕ) where
  /-- Request an Endorsement grant from an honest Anchor. -/
  | endorse (q : IHAT.OmufQuery (ihatTypes K.endorse) N)
  /-- Redeem an Endorsement at Moderator `m` to mint an initial `w`-bit Credential. -/
  | redeemIssue (m : Fin M) (req : K.cred.IssueReq)
      (token : (ihatTypes K.endorse).RedeemRequest)
  /-- Ask Relying Party `r` for a spend challenge with 4-octet `U32` amounts. -/
  | challenge (r : K.RP) (spend maxTopUp : U32)
  /-- Present a Credential `pres` to `p.moderator` under `SpendParamsW`. -/
  | spend (origin : K.RP) (p : SpendParamsW K M) (spendCtx : K.Tag) (pres : K.cred.Pres)
      (immediate : Bool)
  /-- Deliver receipt `x` to Relying Party `r`. -/
  | deliver (r : K.RP) (x : ReceiptW K M)
  /-- Have Relying Party `r` grant a 4-octet `U32` refund `amount` for receipt `x`. -/
  | authorize (r : K.RP) (x : ReceiptW K M) (amount : U32)
  /-- Finalize receipt `x` with an optional RP-signed `U32` refund context. -/
  | finalize (x : ReceiptW K M) (refund : Option (U32 × K.Tag))
  /-- Adaptively corrupt Relying Party `r`. -/
  | corruptRP (r : K.RP)
  /-- Have a corrupted Relying Party authenticate an arbitrary `MsgW`. -/
  | forge (r : K.RP) (v : MsgW K M)
  /-- Adaptively corrupt Moderator `m`. -/
  | corruptModerator (m : Fin M)

/-- Reply type of `QueryW`. -/
@[reducible] def QueryW.Reply {K : Carriers} {N M : ℕ} : QueryW K N M → Type
  | .endorse _ => Option (ihatTypes K.endorse).IssueResponse
  | .redeemIssue .. => Option K.cred.IssueResp
  | .challenge .. => SpendParamsW K M × K.Tag
  | .spend .. => Option (ReceiptW K M × Option K.cred.Upd)
  | .deliver .. => Bool
  | .authorize .. => Option K.Tag
  | .finalize .. => Option (U32 × K.cred.Upd)
  | .corruptRP _ => K.AuthKey
  | .forge .. => Option K.Tag
  | .corruptModerator _ => K.cred.SK × List (K.RP × K.AuthKey)

/-- Oracle interface of the parameterized-width three-layer game. -/
abbrev SpecW (K : Carriers) (N M : ℕ) : QueryW K N M → Type := QueryW.Reply

/-- Adversary against the parameterized-width three-layer game. -/
abbrev AdversaryW (K : Carriers) (N M : ℕ) (β : Type) : Type :=
  Pub K N M → ProbOracleComp (SpecW K N M) β

/-- Corrupt a list of Relying Parties in `ModMemW` and `AuthSpecW`. -/
def corruptRPListW {K : Carriers} {M : ℕ} (D : Moderation.Deployment K.KeyIdx (Fin M) K.RP) :
    List K.RP → StateT (ModMemW K M) (ProbOracleComp (AuthSpecW K M)) (List (K.RP × K.AuthKey))
  | [] => fun s => pure ([], s)
  | r :: rs => fun s => do
    let k ← Moderation.revealW (D.keyOf r)
    let (ks, s') ← corruptRPListW D rs (s.addCorrupted r)
    pure ((r, k) :: ks, s')

/-- `corruptRPListW` makes at most `rs.length` authenticator queries. -/
theorem isQueryBounded_corruptRPListW {K : Carriers} {M : ℕ}
    (D : Moderation.Deployment K.KeyIdx (Fin M) K.RP) (rs : List K.RP) (s : ModMemW K M) :
    (corruptRPListW D rs s).IsQueryBounded rs.length := by
  induction rs generalizing s with
  | nil => exact OracleComp.IsCostBounded.pure _ 0
  | cons r rs ih =>
    have hq : (Moderation.revealW (K := K.AuthKey) (M := Fin M) (R := K.RP) (Nf := K.cred.Nf)
        (T := K.Tag) (D.keyOf r)).IsQueryBounded 1 :=
      ProbOracleComp.IsQueryBounded.query _
    have hb := hq.bind fun k =>
      (ih (s.addCorrupted r)).bind fun z =>
        OracleComp.IsCostBounded.pure ((r, k) :: z.1, z.2) 0
    simpa [corruptRPListW, Nat.add_comm] using hb

/-- Deterministic execution of `corruptRPListW` against `Auth.oracle`. -/
theorem runState_corruptRPListW {K : Carriers} {M : ℕ}
    [DecidableEq K.KeyIdx] [DecidableEq K.RP] [DecidableEq K.cred.Nf] [DecidableEq K.Tag]
    (D : Moderation.Deployment K.KeyIdx (Fin M) K.RP)
    (auth : AuthScheme K.KeyIdx K.AuthKey K.AuthPub (MsgW K M) K.Tag)
    (rs : List K.RP) (s : ModMemW K M) (a : AuthStateW K M) :
    ((corruptRPListW D rs s).runState (Auth.oracle auth)).run a =
      pure ((rs.map fun r => (r, a.keys (D.keyOf r)),
          rs.foldl Moderation.StateW.addCorrupted s),
        rs.foldl (fun a' r => a'.corrupt (D.keyOf r)) a) := by
  induction rs generalizing s a with
  | nil => simp [corruptRPListW, ProbOracleComp.runState_pure]
  | cons r rs ih =>
    simp only [corruptRPListW, Moderation.revealW, ProbOracleComp.runState_bind,
      ProbOracleComp.runState_query, ProbOracleComp.runState_pure, StateT.run_bind,
      StateT.run_pure, Auth.oracle, pure_bind, ih, List.map_cons, List.foldl_cons]
    simp only [StateT.run, Auth.corruptOracle, pure_bind, Auth.State.keys_corrupt]

namespace ConfigW

section JointW

variable {w : ℕ} {K : Carriers} {N M : ℕ} [DecidableEq K.endorse.PK]

/-- Run a single parameterized-width Moderation query against `Auth.oracle cfg.auth`. -/
def runModW [DecidableEq K.cred.Nf] [DecidableEq K.KeyIdx] [DecidableEq K.RP] [DecidableEq K.Tag]
    (cfg : ConfigW w K N M) (mq : Moderation.QueryW (Fin M) K.RP K.cred.Nf K.Tag)
    (s : ModMemW K M) (a : AuthStateW K M) :
    ProbComp ((mq.Resp K.AuthKey × ModMemW K M) × AuthStateW K M) :=
  (((Moderation.handlerW cfg.deploy w mq).run s).runState (Auth.oracle cfg.auth)).run a

/-- Issue (or replay from cache) a Credential update of 4-octet refund `amt` for `e`. -/
def applyCredUpdateW [DecidableEq K.cred.Ctx] [DecidableEq K.cred.Nf] [DecidableEq K.RP]
    [DecidableEq K.Tag] (cfg : ConfigW w K N M) (e : PresEntryW K M) (amt : U32) (byRP : Bool)
    (st : JointStateW K N M) : ProbComp (Option (U32 × K.cred.Upd) × JointStateW K N M) :=
  let pr := e.presentation
  match findCachedInW st.updCache pr amt with
  | some upd => pure (some (amt, upd), st)
  | none =>
    if cfg.deploy.fixes.oneUpdate = true ∧ hasUpdateInW st.mod pr = true then
      pure (none, st)
    else
      let m := pr.receipt.spent.params.moderator
      let mst := st.cred.inst m
      do
        match ← cfg.act.update st.actPP mst.sk (cfg.credCtx m) e.pres amt.val with
        | none => pure (none, st)
        | some upd =>
          let u : UpdateW K M := ⟨pr, amt, byRP⟩
          let mst' : Credential.ModState K.cred :=
            { mst with ledger := mst.ledger.refund e.handle (cfg.credCtx m) amt.val }
          pure (some (amt, upd), { st with
            cred := { st.cred with inst := Function.update st.cred.inst m mst' }
            mod := st.mod.addUpdate u
            updCache := st.updCache ++ [(u, upd)] })

/-- Initialize the parameterized-width three-layer game at fixed `pp`. -/
def jointInitAtW [DecidableEq K.cred.Ctx] [DecidableEq K.cred.Nf] (cfg : ConfigW w K N M)
    (pp : K.cred.PP) : ProbComp (Pub K N M × JointStateW K N M) := do
  let akeys ← OracleComp.replicateFin N cfg.ihat.scheme.keyGen
  let (mpks, cred) ← (Credential.multiGame M (Credential.consGame cfg.act pp) (·.sk)).init
  let (apub, authKeys) ← cfg.auth.keyGen
  let pub : Pub K N M := ⟨fun k => (akeys k).pk, pp, mpks, apub⟩
  let st : JointStateW K N M :=
    ⟨akeys, ⟨[]⟩, fun _ => ⟨[], []⟩, [], pp, cred, Moderation.StateW.init,
      Auth.State.init authKeys, [], [], ∅⟩
  pure (pub, st)

/-- Initialize the parameterized-width three-layer game. -/
def jointInitW [DecidableEq K.cred.Ctx] [DecidableEq K.cred.Nf] (cfg : ConfigW w K N M) :
    ProbComp (Pub K N M × JointStateW K N M) :=
  cfg.act.setup >>= cfg.jointInitAtW

variable [DecidableEq K.endorse.Nullifier] [DecidableEq K.cred.Ctx] [DecidableEq K.cred.Nf]
  [DecidableEq K.KeyIdx] [DecidableEq K.RP] [DecidableEq K.Tag]

/-- Oracle handler of the parameterized-width three-layer MOLE game. -/
def jointOracleW (cfg : ConfigW w K N M) :
    (q : QueryW K N M) → StateT (JointStateW K N M) ProbComp q.Reply
  | .endorse q => fun st => do
    let (resp, omuf') ← IHAT.omufOracle cfg.ihat.scheme st.anchorKeys q st.omuf
    pure (resp, { st with omuf := omuf' })
  | .redeemIssue m req tok => fun st =>
    let pol := cfg.policy m st.anchorPKs
    match cfg.ihat.scheme.verifyRedeem (cfg.bind.params pol (m, req)) tok with
    | none => pure (none, st)
    | some enf =>
      if enf ∈ (st.endLedger m).spent then pure (none, st)
      else do
        let (oresp, mst') ←
          Credential.modOracle cfg.act st.actPP (.issue (cfg.credCtx m) (cfg.initBal m) req)
            (st.cred.inst m)
        let cred' := { st.cred with inst := Function.update st.cred.inst m mst' }
        match oresp with
        | none => pure (none, { st with cred := cred' })
        | some resp =>
          let r : IHAT.OmufRedemption (ihatTypes K.endorse) := ⟨tok, (cfg.bind.bind (m, req)).2⟩
          let el := st.endLedger m
          pure (some resp, { st with
            endLedger := Function.update st.endLedger m ⟨r :: el.accepted, enf :: el.spent⟩
            redemptions := ⟨m, req, tok, enf⟩ :: st.redemptions
            cred := cred' })
  | .challenge r spend maxTopUp => fun st => do
    let ((resp, mod'), auth') ← cfg.runModW (.challenge r spend maxTopUp) st.mod st.auth
    pure (resp, { st with mod := mod', auth := auth' })
  | .spend origin p spendCtx pres immediate => fun st =>
    if cfg.SpendPreOkW origin p then do
      let (ok, a₁) ←
        Auth.verifyOracle cfg.auth (cfg.deploy.keyOf origin) (.spend p) spendCtx st.auth
      if ok then
        let m := p.moderator
        let chal := cfg.spendChal origin p spendCtx
        let (ores, mst₁) ←
          Credential.modOracle cfg.act st.actPP (.spend (cfg.credCtx m) chal p.spend.val pres)
            (st.cred.inst m)
        let cred₁ := { st.cred with inst := Function.update st.cred.inst m mst₁ }
        match ores with
        | none => pure (none, { st with cred := cred₁, auth := a₁ })
        | some (nf, h) => do
          let (rt, a₂) ←
            Auth.issueOracle cfg.auth (cfg.deploy.keyOf origin) (.receipt ⟨p, spendCtx, nf⟩) a₁
          let rcpt : ReceiptW K M := ⟨⟨p, spendCtx, nf⟩, rt⟩
          let pr : PresentationW K M := ⟨origin, rcpt⟩
          let e : PresEntryW K M := ⟨pr, h, pres⟩
          let st₁ : JointStateW K N M := { st with
            cred := cred₁
            mod := cfg.deploy.presentW st.mod pr false
            auth := a₂
            presTable := st.presTable ++ [e] }
          if immediate then do
            let (ou, st₂) ← cfg.applyCredUpdateW e (cfg.deploy.defaultRefundW p) false st₁
            pure (some (rcpt, ou.map Prod.snd), st₂)
          else pure (some (rcpt, none), st₁)
      else pure (none, { st with auth := a₁ })
    else pure (none, st)
  | .deliver r x => fun st => do
    let ((resp, mod'), auth') ← cfg.runModW (.deliver r x) st.mod st.auth
    pure (resp, { st with mod := mod', auth := auth' })
  | .authorize r x amount => fun st => do
    let ((resp, mod'), auth') ← cfg.runModW (.authorize r x amount) st.mod st.auth
    pure (resp, { st with mod := mod', auth := auth' })
  | .finalize x refund => fun st =>
    match findPresInW st.presTable x, refund with
    | none, _ => pure (none, st)
    | some e, none =>
      cfg.applyCredUpdateW e (cfg.deploy.defaultRefundW x.spent.params) false st
    | some e, some (amt, t) =>
      if Moderation.Deployment.CapOkW w amt x.spent.params then do
        let (ok, a₁) ←
          Auth.verifyOracle cfg.auth (cfg.deploy.keyOf e.presentation.origin)
            (.refund amt x) t st.auth
        if ok then cfg.applyCredUpdateW e amt true { st with auth := a₁ }
        else pure (none, { st with auth := a₁ })
      else pure (none, st)
  | .corruptRP r => fun st => do
    let ((k, mod'), auth') ← cfg.runModW (.corrupt r) st.mod st.auth
    pure (k, { st with
      mod := mod'
      auth := auth'
      directCorruptRPs := insert r st.directCorruptRPs })
  | .forge r v => fun st => do
    let ((resp, mod'), auth') ← cfg.runModW (.forge r v) st.mod st.auth
    pure (resp, { st with mod := mod', auth := auth' })
  | .corruptModerator m => fun st => do
    let sk := (st.cred.inst m).sk
    let ((ks, mod'), auth') ←
      ((corruptRPListW cfg.deploy (cfg.rpsOf m) st.mod).runState (Auth.oracle cfg.auth)).run st.auth
    pure ((sk, ks), { st with
      cred := { st.cred with corrupted := insert m st.cred.corrupted }
      mod := mod'
      auth := auth' })

/-- Parameterized-width three-layer `OracleGame` at fixed `pp`. -/
def jointGameAtW {β : Type} (cfg : ConfigW w K N M) (pp : K.cred.PP)
    (finish : β → JointStateW K N M → Bool) :
    OracleGame (SpecW K N M) (JointStateW K N M) (Pub K N M) β where
  init := cfg.jointInitAtW pp
  oracle := cfg.jointOracleW
  finish := finish

/-- Parameterized-width three-layer `OracleGame`. -/
def jointGameW {β : Type} (cfg : ConfigW w K N M) (finish : β → JointStateW K N M → Bool) :
    OracleGame (SpecW K N M) (JointStateW K N M) (Pub K N M) β where
  init := cfg.jointInitW
  oracle := cfg.jointOracleW
  finish := finish

/-- Parameterized-width three-layer experiment. -/
def jointExpW {β : Type} (cfg : ConfigW w K N M) (finish : β → JointStateW K N M → Bool)
    (A : AdversaryW K N M β) : Experiment :=
  (cfg.jointGameW finish).run A

/-- Running `jointGameW` samples `act.setup` and then runs `jointGameAtW`. -/
theorem run_jointGameW_eq_bind {β : Type} (cfg : ConfigW w K N M)
    (finish : β → JointStateW K N M → Bool) (A : AdversaryW K N M β) :
    (cfg.jointGameW finish).run A =
      cfg.act.setup >>= fun pp => (cfg.jointGameAtW pp finish).run A := by
  simp only [OracleGame.run, jointGameW, jointGameAtW, jointInitW, bind_assoc]

end JointW


end ConfigW

/-! ### Joint invariant `JInvW` and deterministic accounting -/

private theorem sum_map_le_of_nodup_mapW {α γ : Type} {f : α → γ} {wt : α → ℕ} {B : γ → ℕ} :
    ∀ {l : List α} {m : List γ}, (l.map f).Nodup →
      (∀ x ∈ l, f x ∈ m) → (∀ x ∈ l, wt x ≤ B (f x)) →
      (l.map wt).sum ≤ (m.map B).sum
  | [], _, _, _, _ => by simp
  | x :: l, m, hnd, hmem, hle => by
    rw [List.map_cons, List.nodup_cons] at hnd
    obtain ⟨m₁, m₂, rfl⟩ := List.append_of_mem (hmem x List.mem_cons_self)
    have hrec : (l.map wt).sum ≤ ((m₁ ++ m₂).map B).sum :=
      sum_map_le_of_nodup_mapW hnd.2 (fun y hy => by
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

private theorem sum_map_addW {α : Type} (f g : α → ℕ) :
    ∀ l : List α, (l.map fun x => f x + g x).sum = (l.map f).sum + (l.map g).sum
  | [] => rfl
  | x :: xs => by
    have ih := sum_map_addW f g xs
    simp only [List.map_cons, List.sum_cons, ih]; omega

private theorem sum_filter_add_notW {α : Type} (p : α → Bool) (wt : α → ℕ) :
    ∀ l : List α,
      ((l.filter p).map wt).sum + ((l.filter fun x => !p x).map wt).sum = (l.map wt).sum
  | [] => rfl
  | x :: xs => by
    have ih := sum_filter_add_notW p wt xs
    cases hp : p x <;> simp only [List.filter_cons, hp, Bool.not_false, Bool.not_true,
      Bool.false_eq_true, ↓reduceIte, List.map_cons, List.sum_cons] <;> omega

private theorem foldl_addCorruptedW_fields {K : Carriers} {M : ℕ} (rs : List K.RP)
    (s : ModMemW K M) :
    (rs.foldl Moderation.StateW.addCorrupted s).presented = s.presented ∧
      (rs.foldl Moderation.StateW.addCorrupted s).updates = s.updates ∧
      ∀ r, r ∈ (rs.foldl Moderation.StateW.addCorrupted s).corrupted ↔
        r ∈ rs ∨ r ∈ s.corrupted := by
  induction rs generalizing s with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨hp, hu, hm⟩ := ih (s.addCorrupted x)
    refine ⟨hp, hu, fun r => ?_⟩
    rw [List.foldl_cons, hm, Moderation.StateW.addCorrupted, List.mem_cons, List.mem_cons]
    tauto

private theorem foldl_corruptW_inv {w : ℕ} {K : Carriers} {M : ℕ}
    [DecidableEq K.RP] [DecidableEq K.cred.Nf] [DecidableEq K.Tag]
    {D : Moderation.Deployment K.KeyIdx (Fin M) K.RP} (rs : List K.RP)
    {s : ModMemW K M} {a : AuthStateW K M} (h : Moderation.InvW D w s a)
    (hc : a.corrupted = s.corrupted.map D.keyOf) :
    Moderation.InvW D w (rs.foldl Moderation.StateW.addCorrupted s)
        (rs.foldl (fun a' r => a'.corrupt (D.keyOf r)) a) ∧
      (rs.foldl (fun a' r => a'.corrupt (D.keyOf r)) a).corrupted =
        (rs.foldl Moderation.StateW.addCorrupted s).corrupted.map D.keyOf := by
  induction rs generalizing s a with
  | nil => exact ⟨h, hc⟩
  | cons x xs ih =>
    exact ih (h.corrupt x) (by simp [Moderation.StateW.addCorrupted, hc])

private theorem verifyRedeem_nf_eqW {C : IhatCarriers} [DecidableEq C.PK]
    (S : Endorsement.IhatScheme C) {params : IHAT.RedeemParams (ihatTypes C)}
    {tok : (ihatTypes C).RedeemRequest} {nf : C.Nullifier}
    (h : S.scheme.verifyRedeem params tok = some nf) : tok.nf = nf := by
  simp only [Endorsement.IhatScheme.scheme, commitProveIHAT] at h
  split_ifs at h; exact Option.some.inj h

section InvariantW

variable {w : ℕ} {K : Carriers} {N M : ℕ} [DecidableEq K.endorse.PK]
  [DecidableEq K.endorse.Nullifier]
  [DecidableEq K.cred.Ctx] [DecidableEq K.cred.Nf] [DecidableEq K.KeyIdx] [DecidableEq K.RP]
  [DecidableEq K.Tag]

/-- Endorsement-layer invariant for `JointStateW`. -/
structure EndInvW (cfg : ConfigW w K N M) (st : JointStateW K N M) : Prop where
  /-- Honest Anchor keys come from `ihat.scheme.keyGen`. -/
  anchorKeys_mem : ∀ k, st.anchorKeys k ∈ (ProbComp.eval cfg.ihat.scheme.keyGen).support
  /-- Per-Moderator replay ledger matches `Endorsement.replay` of recorded attempts. -/
  ledger_eq : ∀ m, st.endLedger m =
    Endorsement.replay (cfg.endCheck st.anchorPKs m)
      (Endorsement.candidates cfg.bind m (st.attempts m))
  /-- Every recorded redemption verifies under the Moderator's policy and binding. -/
  redemption_valid : ∀ rd ∈ st.redemptions,
    cfg.ihat.scheme.verifyRedeem
      (cfg.bind.params (cfg.policy rd.moderator st.anchorPKs) (rd.moderator, rd.req))
      rd.token = some rd.nf

/-- Cross-layer link between Endorsement redemptions and `w`-bit initial Credential issuances. -/
structure RedeemLinkW (cfg : ConfigW w K N M) (st : JointStateW K N M) : Prop where
  /-- Granted credits in `credCtx m` equal `(initBal m).val * (endLedger m).accepted.length`. -/
  granted_eq : ∀ m, (st.cred.inst m).ledger.granted (cfg.credCtx m) =
    (cfg.initBal m).val * (st.endLedger m).accepted.length
  /-- No credits granted outside `credCtx m`. -/
  granted_other : ∀ m ctx, ctx ≠ cfg.credCtx m → (st.cred.inst m).ledger.granted ctx = 0
  /-- Accepted redemption nullifiers equal `(endLedger m).spent`. -/
  redemptions_nf_eq : ∀ m, (st.redemptionsAt m).map (·.nf) = (st.endLedger m).spent
  /-- Number of redemptions at `m` equals `(endLedger m).accepted.length`. -/
  issuances_eq : ∀ m, (st.redemptionsAt m).length = (st.endLedger m).accepted.length

/-- Cross-layer link between Credential presentations/updates and parameterized-width Moderation. -/
structure SpendLinkW (cfg : ConfigW w K N M) (st : JointStateW K N M) : Prop where
  /-- `presTable` maps bijectively onto `mod.presented`. -/
  presTable_map : st.presTable.map (·.presentation) = st.mod.presented
  /-- `updCache` maps bijectively onto `mod.updates`. -/
  updCache_map : st.updCache.map Prod.fst = st.mod.updates
  /-- Every accepted presentation obeys `cfg.maxAllowedTopUp`. -/
  presented_topUp : ∀ pr ∈ st.mod.presented,
    pr.receipt.spent.params.maxTopUp ≤
      cfg.maxAllowedTopUp pr.receipt.spent.params.moderator pr.origin
  /-- Credential nullifier store matches `presentedAt m`. -/
  seen_eq : ∀ m, (st.cred.inst m).ledger.seen =
    ((st.presentedAt m).map fun pr => (cfg.credCtx m, pr.receipt.spent.nf)).reverse
  /-- Credential `spent` counter equals sum of `spend.val` in `presentedAt m`. -/
  spent_eq : ∀ m, (st.cred.inst m).ledger.spent (cfg.credCtx m) =
    ((st.presentedAt m).map fun pr => pr.receipt.spent.params.spend.val).sum
  /-- Credential `refunded` counter equals sum of `amount.val` in `updatesAt m`. -/
  refunded_eq : ∀ m, (st.cred.inst m).ledger.refunded (cfg.credCtx m) =
    ((st.updatesAt m).map fun u => u.amount.val).sum
  /-- Every entry handle is within `ledger.pending.length`. -/
  handle_lt : ∀ e ∈ st.presTable,
    e.handle < (st.cred.inst e.presentation.receipt.spent.params.moderator).ledger.pending.length
  /-- Distinct entries at the same Moderator have distinct handles. -/
  handle_inj : ∀ e₁ ∈ st.presTable, ∀ e₂ ∈ st.presTable,
    e₁.presentation.receipt.spent.params.moderator =
      e₂.presentation.receipt.spent.params.moderator →
    e₁.handle = e₂.handle → e₁ = e₂
  /-- Un-updated presentations remain pending at their handle. -/
  pending_of_no_update : ∀ e ∈ st.presTable, hasUpdateInW st.mod e.presentation = false →
    (st.cred.inst e.presentation.receipt.spent.params.moderator).ledger.pending[e.handle]? =
      some (some (cfg.credCtx e.presentation.receipt.spent.params.moderator, e.pres))

/-- Exact corruption tracking across Credential, parameterized-width Moderation, and Auth. -/
structure CorruptLinkW (cfg : ConfigW w K N M) (corruptMods : Finset (Fin M))
    (directRPs : Finset K.RP) (mod : ModMemW K M) (auth : AuthStateW K M) : Prop where
  /-- Corrupted key indices equal `mod.corrupted.map cfg.deploy.keyOf`. -/
  auth_corrupted_eq : auth.corrupted = mod.corrupted.map cfg.deploy.keyOf
  /-- `r ∈ mod.corrupted` iff `r ∈ directRPs` or its Moderator is corrupted. -/
  mem_mod_corrupted_iff : ∀ r, r ∈ mod.corrupted ↔
    r ∈ directRPs ∨ cfg.deploy.moderatorOf (cfg.deploy.keyOf r) ∈ corruptMods

/-- Full joint invariant of `ConfigW.jointGameW`. -/
structure JInvW (cfg : ConfigW w K N M) (st : JointStateW K N M) : Prop where
  /-- Endorsement invariant. -/
  endorse : EndInvW cfg st
  /-- Credential ledger well-formedness. -/
  cred : ∀ m, (st.cred.inst m).ledger.WellFormed
  /-- Parameterized-width Moderation invariant (`InvW`). -/
  mod : Moderation.InvW cfg.deploy w st.mod st.auth
  /-- Redemption-to-issuance link. -/
  redeem : RedeemLinkW cfg st
  /-- Presentation/update link. -/
  spend : SpendLinkW cfg st
  /-- Cross-layer corruption link. -/
  corrupt : CorruptLinkW cfg st.cred.corrupted st.directCorruptRPs st.mod st.auth

end InvariantW

/-! ### Invariant preservation proofs for `ConfigW.jointGameW` -/

section InvariantProofsW

variable {w : ℕ} {K : Carriers} {N M : ℕ} [DecidableEq K.endorse.PK]
  [DecidableEq K.endorse.Nullifier]
  [DecidableEq K.cred.Ctx] [DecidableEq K.cred.Nf] [DecidableEq K.KeyIdx] [DecidableEq K.RP]
  [DecidableEq K.Tag]

omit [DecidableEq K.KeyIdx] in
private theorem jinvW_init (cfg : ConfigW w K N M) (pp : K.cred.PP)
    {z : Pub K N M × JointStateW K N M}
    (hz : z ∈ (ProbComp.eval (cfg.jointInitAtW pp)).support) : JInvW cfg z.2 := by
  simp only [ConfigW.jointInitAtW, Credential.multiGame, Credential.consGame] at hz
  supp_cases hz with ⟨akeys, hakeys, ⟨mpks, cred⟩, hcred, ⟨apub, akeys'⟩, -, rfl⟩
  rcases hcred with ⟨f, hf, hfeq⟩
  cases hfeq
  rw [OracleComp.replicateFin_eq_pi] at hakeys
  have hak' := (ProbComp.mem_support_pi_iff _ akeys).mp hakeys
  have hle : ∀ m, (f m).2.ledger = Credential.Ledger.empty := fun m => by
    have hm := (ProbComp.mem_support_pi_iff _ f).mp hf m
    supp_cases hm with ⟨⟨pk, sk⟩, -, hfm⟩
    rw [hfm]
  refine ⟨⟨hak', fun m => by simp [JointStateW.attempts, attemptsOf, Endorsement.candidates,
      Endorsement.replay], by simp⟩,
    fun m => by rw [hle m]; exact Credential.Ledger.wellFormed_empty,
    Moderation.InvW.init cfg.deploy w akeys',
    ⟨fun m => by simp [hle, Credential.Ledger.empty],
     fun m ctx _ => by simp [hle, Credential.Ledger.empty],
     fun m => by simp [JointStateW.redemptionsAt],
     fun m => by simp [JointStateW.redemptionsAt]⟩,
    ⟨rfl, rfl, by simp [Moderation.StateW.init],
     fun m => by
       simp [hle, Credential.Ledger.empty, JointStateW.presentedAt, Moderation.StateW.init],
     fun m => by
       simp [hle, Credential.Ledger.empty, JointStateW.presentedAt, Moderation.StateW.init],
     fun m => by
       simp [hle, Credential.Ledger.empty, JointStateW.updatesAt, Moderation.StateW.init],
     by simp, by simp, by simp⟩,
    ⟨by simp [Moderation.StateW.init, Auth.State.init],
     fun r => by simp [Moderation.StateW.init]⟩⟩

omit [DecidableEq K.KeyIdx] in
private theorem jinvW_applyCredUpdate {cfg : ConfigW w K N M} {st : JointStateW K N M}
    (h : JInvW cfg st) {e : PresEntryW K M} (he : e ∈ st.presTable) {amt : U32} {byRP : Bool}
    (hcap : Moderation.Deployment.CapOkW w amt e.presentation.receipt.spent.params)
    (hdef : byRP = false →
      amt = cfg.deploy.defaultRefundW e.presentation.receipt.spent.params)
    (hauth : st.auth.forged = false → byRP = true →
      cfg.deploy.keyOf e.presentation.origin ∉ st.auth.corrupted →
      ∃ g ∈ st.mod.grants, cfg.deploy.keyOf g.rp = cfg.deploy.keyOf e.presentation.origin ∧
        g.receipt = e.presentation.receipt ∧ g.amount = amt)
    {z : Option (U32 × K.cred.Upd) × JointStateW K N M}
    (hz : z ∈ (ProbComp.eval (cfg.applyCredUpdateW e amt byRP st)).support) :
    JInvW cfg z.2 := by
  unfold ConfigW.applyCredUpdateW at hz
  cases hfc : findCachedInW st.updCache e.presentation amt with
  | some upd =>
    simp only [hfc, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hz; subst hz; exact h
  | none =>
    simp only [hfc] at hz
    split_ifs at hz with hone
    · simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hz; subst hz; exact h
    · simp only [ProbComp.eval_bind, PMF.mem_support_bind_iff] at hz
      obtain ⟨ou, -, hz⟩ := hz
      cases ou with
      | none =>
        simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hz; subst hz; exact h
      | some upd =>
        simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hz; subst hz; dsimp only
        set pr := e.presentation
        set m := pr.receipt.spent.params.moderator
        set u : UpdateW K M := ⟨pr, amt, byRP⟩
        have hpr_mem : pr ∈ st.mod.presented := by
          rw [← h.spend.presTable_map]; exact List.mem_map_of_mem he
        have hdup : ∀ v ∈ st.mod.updates, (v.presentation, v.amount) ≠ (pr, amt) := by
          intro v hv heq
          rw [← h.spend.updCache_map, List.mem_map] at hv
          obtain ⟨p, hp, rfl⟩ := hv
          have hsome : (st.updCache.find? fun q =>
              decide (q.1.presentation = pr) && decide (q.1.amount = amt)).isSome = true :=
            List.find?_isSome.mpr ⟨p, hp, by
              obtain ⟨h1, h2⟩ := Prod.mk.inj heq; simp [h1, h2]⟩
          have hnone : (st.updCache.find? fun q =>
              decide (q.1.presentation = pr) && decide (q.1.amount = amt)) = none := by
            simpa [findCachedInW] using hfc
          simp [hnone] at hsome
        have hone' : cfg.deploy.fixes.oneUpdate = true →
            ∀ v ∈ st.mod.updates, v.presentation ≠ pr := by
          intro hfo v hv hveq
          have hhas : hasUpdateInW st.mod pr = true :=
            List.any_eq_true.mpr ⟨v, hv, decide_eq_true hveq⟩
          exact hone ⟨hfo, hhas⟩
        have hmod' : Moderation.InvW cfg.deploy w (st.mod.addUpdate u) st.auth :=
          h.mod.addUpdate hpr_mem hcap hdef hdup hone' hauth
        refine ⟨⟨h.endorse.anchorKeys_mem, h.endorse.ledger_eq, h.endorse.redemption_valid⟩,
          fun m' => ?_, hmod', ?_, ?_,
          ⟨h.corrupt.auth_corrupted_eq, h.corrupt.mem_mod_corrupted_iff⟩⟩
        · by_cases hm : m' = m
          · subst m'; simp only [Function.update_self]
            exact ⟨(h.cred m).nodup_seen, by
              simpa [Credential.Ledger.refund] using (h.cred m).length_seen⟩
          · simp only [Function.update_of_ne hm]; exact h.cred m'
        · refine ⟨fun m' => ?_, fun m' ctx hne => ?_, h.redeem.redemptions_nf_eq,
            h.redeem.issuances_eq⟩
          · by_cases hm : m' = m
            · subst m'; simp [Credential.Ledger.refund, h.redeem.granted_eq]
            · simp [Function.update_of_ne hm, h.redeem.granted_eq]
          · by_cases hm : m' = m
            · subst m'; simp [Credential.Ledger.refund, h.redeem.granted_other _ _ hne]
            · simp [Function.update_of_ne hm, h.redeem.granted_other _ _ hne]
        · refine ⟨h.spend.presTable_map,
            by simp [Moderation.StateW.addUpdate, h.spend.updCache_map],
            h.spend.presented_topUp, fun m' => ?_, fun m' => ?_, fun m' => ?_, fun e' he' => ?_,
            h.spend.handle_inj, fun e' he' hno => ?_⟩
          · by_cases hm : m' = m
            · subst m'
              simpa [Credential.Ledger.refund, JointStateW.presentedAt,
                Moderation.StateW.addUpdate] using h.spend.seen_eq m
            · simp only [Function.update_of_ne hm, JointStateW.presentedAt,
                Moderation.StateW.addUpdate]
              exact h.spend.seen_eq m'
          · by_cases hm : m' = m
            · subst m'
              simpa [Credential.Ledger.refund, JointStateW.presentedAt,
                Moderation.StateW.addUpdate] using h.spend.spent_eq m
            · simp only [Function.update_of_ne hm, JointStateW.presentedAt,
                Moderation.StateW.addUpdate]
              exact h.spend.spent_eq m'
          · by_cases hm : m' = m
            · subst m'
              simp only [Function.update_self, Credential.Ledger.refund, u, pr, m,
                JointStateW.updatesAt, Moderation.StateW.addUpdate, List.filter_append,
                List.filter_cons, decide_true, ↓reduceIte, List.filter_nil, List.map_append,
                List.sum_append, List.map_singleton, List.sum_singleton, h.spend.refunded_eq]
            · have hne_m : e.presentation.receipt.spent.params.moderator ≠ m' := Ne.symm hm
              simp only [Function.update_of_ne hm, JointStateW.updatesAt, u, pr,
                Moderation.StateW.addUpdate, List.filter_append, List.filter_cons,
                decide_eq_false hne_m, Bool.false_eq_true, ↓reduceIte, List.filter_nil,
                List.append_nil, h.spend.refunded_eq]
          · by_cases hm : e'.presentation.receipt.spent.params.moderator = m
            · rw [hm]; simp only [Function.update_self, Credential.Ledger.refund, List.length_set]
              simpa [hm] using h.spend.handle_lt e' he'
            · simp only [Function.update_of_ne hm]; exact h.spend.handle_lt e' he'
          · have hno0 : hasUpdateInW st.mod e'.presentation = false := by
              simp only [hasUpdateInW, Moderation.StateW.addUpdate, List.any_append,
                Bool.or_eq_false_iff] at hno
              exact hno.1
            have hne_pr : e'.presentation ≠ pr := by
              intro heq
              simp only [hasUpdateInW, Moderation.StateW.addUpdate, u, List.any_append,
                List.any_cons, heq, decide_true, Bool.true_or, Bool.or_true,
                Bool.true_eq_false] at hno
            by_cases hm : e'.presentation.receipt.spent.params.moderator = m
            · have hne_h : e'.handle ≠ e.handle := fun hh =>
                hne_pr (congrArg PresEntryW.presentation (h.spend.handle_inj e' he' e he hm hh))
              rw [hm]; simp only [Function.update_self, Credential.Ledger.refund]
              rw [List.getElem?_set_ne hne_h.symm]
              simpa [hm] using h.spend.pending_of_no_update e' he' hno0
            · simp only [Function.update_of_ne hm]
              exact h.spend.pending_of_no_update e' he' hno0

private theorem jinvW_step_redeemIssue {cfg : ConfigW w K N M} {st : JointStateW K N M}
    (h : JInvW cfg st) (m : Fin M) (req : K.cred.IssueReq)
    (tok : (ihatTypes K.endorse).RedeemRequest)
    {z : Option K.cred.IssueResp × JointStateW K N M}
    (hz : z ∈ (ProbComp.eval (cfg.jointOracleW (.redeemIssue m req tok) st)).support) :
    JInvW cfg z.2 := by
  simp only [ConfigW.jointOracleW] at hz
  cases hv : cfg.ihat.scheme.verifyRedeem (cfg.bind.params (cfg.policy m st.anchorPKs) (m, req))
      tok with
  | none => simp only [hv, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hz; subst hz; exact h
  | some enf =>
    simp only [hv] at hz
    split_ifs at hz with hsp
    · simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hz; subst hz; exact h
    · simp only [ProbComp.eval_bind, PMF.mem_support_bind_iff] at hz
      obtain ⟨⟨oresp, mst'⟩, hmo, hz⟩ := hz
      simp only [Credential.modOracle, ProbComp.eval_bind, PMF.mem_support_bind_iff] at hmo
      obtain ⟨or', -, hmo⟩ := hmo
      cases or' with
      | none =>
        simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hmo
        obtain ⟨rfl, rfl⟩ := hmo
        simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hz; subst hz
        simpa [Function.update_eq_self] using h
      | some resp =>
        simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hmo
        obtain ⟨rfl, rfl⟩ := hmo
        simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hz; subst hz; dsimp only
        have hnf_tok : tok.nf = enf := verifyRedeem_nf_eqW cfg.ihat hv
        have hend : EndInvW cfg
            { st with
              endLedger := Function.update st.endLedger m
                ⟨⟨tok, (cfg.bind.bind (m, req)).2⟩ :: (st.endLedger m).accepted,
                  enf :: (st.endLedger m).spent⟩
              redemptions := ⟨m, req, tok, enf⟩ :: st.redemptions
              cred := { st.cred with
                inst := Function.update st.cred.inst m
                  { st.cred.inst m with
                    ledger :=
                      (st.cred.inst m).ledger.grant (cfg.credCtx m) (cfg.initBal m).val } } } := by
          refine ⟨h.endorse.anchorKeys_mem, fun m' => ?_, fun rd hrd => ?_⟩
          · by_cases hm : m' = m
            · subst hm
              have hcheck : cfg.endCheck st.anchorPKs m'
                  ⟨tok, (cfg.bind.bind (m', req)).2⟩ = some enf := hv
              have hcons : attemptsOf (⟨m', req, tok, enf⟩ :: st.redemptions) m' =
                  (req, tok) :: st.attempts m' := by
                simp [attemptsOf, JointStateW.attempts]
              change Function.update st.endLedger m' _ m' =
                Endorsement.replay (cfg.endCheck st.anchorPKs m')
                  (Endorsement.candidates cfg.bind m'
                    (attemptsOf (⟨m', req, tok, enf⟩ :: st.redemptions) m'))
              rw [Function.update_self, hcons, Endorsement.candidates, List.map_cons,
                Endorsement.replay, List.foldr_cons, Endorsement.record, hcheck]
              change _ = if enf ∈ (Endorsement.replay (cfg.endCheck st.anchorPKs m')
                  (Endorsement.candidates cfg.bind m' (st.attempts m'))).spent then _ else _
              rw [← h.endorse.ledger_eq m', ite_eq_right hsp]
              exact congrArg (fun (l : Endorsement.Ledger (ihatTypes K.endorse)) =>
                (⟨⟨tok, (cfg.bind.bind (m', req)).2⟩ :: l.accepted, enf :: l.spent⟩ :
                  Endorsement.Ledger (ihatTypes K.endorse)))
                (h.endorse.ledger_eq m')
            · simp only [Function.update_of_ne hm, JointStateW.attempts, attemptsOf,
                List.filter_cons,
                decide_eq_false (Ne.symm hm), Bool.false_eq_true, ↓reduceIte]
              exact h.endorse.ledger_eq m'
          · rcases List.mem_cons.mp hrd with rfl | hrd
            · exact hv
            · exact h.endorse.redemption_valid rd hrd
        refine ⟨hend, fun m' => ?_, h.mod, ?_, ?_, h.corrupt⟩
        · by_cases hm : m' = m
          · subst hm; simp only [Function.update_self]
            exact ⟨(h.cred m').nodup_seen, by
              simpa [Credential.Ledger.grant] using (h.cred m').length_seen⟩
          · simp only [Function.update_of_ne hm]; exact h.cred m'
        · refine ⟨fun m' => ?_, fun m' ctx hne => ?_, fun m' => ?_, fun m' => ?_⟩
          · by_cases hm : m' = m
            · subst hm
              simp only [Function.update_self, Credential.Ledger.grant, List.length_cons,
                h.redeem.granted_eq]
              ring
            · simp only [Function.update_of_ne hm]; exact h.redeem.granted_eq m'
          · by_cases hm : m' = m
            · subst hm
              simp only [Function.update_self, Credential.Ledger.grant, Function.update_of_ne hne]
              exact h.redeem.granted_other m' ctx hne
            · simp only [Function.update_of_ne hm]; exact h.redeem.granted_other m' ctx hne
          · by_cases hm : m' = m
            · subst hm
              simp only [Function.update_self, JointStateW.redemptionsAt, List.filter_cons,
                decide_true, ↓reduceIte, List.map_cons]
              exact congrArg (enf :: ·) (h.redeem.redemptions_nf_eq m')
            · simp only [Function.update_of_ne hm, JointStateW.redemptionsAt, List.filter_cons,
                decide_eq_false (Ne.symm hm), Bool.false_eq_true, ↓reduceIte]
              exact h.redeem.redemptions_nf_eq m'
          · by_cases hm : m' = m
            · subst hm
              simp only [Function.update_self, JointStateW.redemptionsAt, List.filter_cons,
                decide_true, ↓reduceIte, List.length_cons]
              exact congrArg (· + 1) (h.redeem.issuances_eq m')
            · simp only [Function.update_of_ne hm, JointStateW.redemptionsAt, List.filter_cons,
                decide_eq_false (Ne.symm hm), Bool.false_eq_true, ↓reduceIte]
              exact h.redeem.issuances_eq m'
        · refine ⟨h.spend.presTable_map, h.spend.updCache_map, h.spend.presented_topUp,
            fun m' => ?_, fun m' => ?_, fun m' => ?_, fun e' he' => ?_, h.spend.handle_inj,
            fun e' he' hno => ?_⟩
          · by_cases hm : m' = m
            · subst hm
              simpa [Credential.Ledger.grant, JointStateW.presentedAt] using h.spend.seen_eq m'
            · simp only [Function.update_of_ne hm]; exact h.spend.seen_eq m'
          · by_cases hm : m' = m
            · subst hm
              simpa [Credential.Ledger.grant, JointStateW.presentedAt] using h.spend.spent_eq m'
            · simp only [Function.update_of_ne hm]; exact h.spend.spent_eq m'
          · by_cases hm : m' = m
            · subst hm
              simpa [Credential.Ledger.grant, JointStateW.updatesAt] using h.spend.refunded_eq m'
            · simp only [Function.update_of_ne hm]; exact h.spend.refunded_eq m'
          · by_cases hm : e'.presentation.receipt.spent.params.moderator = m
            · rw [hm]; simpa [Credential.Ledger.grant, hm] using h.spend.handle_lt e' he'
            · simp only [Function.update_of_ne hm]; exact h.spend.handle_lt e' he'
          · by_cases hm : e'.presentation.receipt.spent.params.moderator = m
            · rw [hm]; simpa [Credential.Ledger.grant, hm] using
                h.spend.pending_of_no_update e' he' hno
            · simp only [Function.update_of_ne hm]; exact h.spend.pending_of_no_update e' he' hno

private theorem jinvW_step_spend_accept {cfg : ConfigW w K N M} {st : JointStateW K N M}
    (h : JInvW cfg st) (origin : K.RP) (p : SpendParamsW K M) (spendCtx : K.Tag)
    (pres : K.cred.Pres) (nf : K.cred.Nf) (rt : K.Tag)
    (hpre : cfg.SpendPreOkW origin p)
    (hfresh : (cfg.credCtx p.moderator, nf) ∉ (st.cred.inst p.moderator).ledger.seen) :
    let m := p.moderator
    let rcpt : ReceiptW K M := ⟨⟨p, spendCtx, nf⟩, rt⟩
    let pr : PresentationW K M := ⟨origin, rcpt⟩
    let hIdx := (st.cred.inst m).ledger.pending.length
    let e : PresEntryW K M := ⟨pr, hIdx, pres⟩
    JInvW cfg
      { st with
        cred := { st.cred with
          inst := Function.update st.cred.inst m
            { st.cred.inst m with
              ledger := (st.cred.inst m).ledger.accept (cfg.credCtx m) nf p.spend.val pres } }
        mod := cfg.deploy.presentW st.mod pr false
        auth := (st.auth.verified ⟨cfg.deploy.keyOf origin, .spend p, spendCtx⟩ true).issued
          ⟨cfg.deploy.keyOf origin, .receipt ⟨p, spendCtx, nf⟩, rt⟩
        presTable := st.presTable ++ [e] } := by
  intro m rcpt pr hIdx e
  have hmod₁ := h.mod.verified ⟨cfg.deploy.keyOf origin, .spend p, spendCtx⟩ true
  have hcor₁ : CorruptLinkW cfg st.cred.corrupted st.directCorruptRPs st.mod
      (st.auth.verified ⟨cfg.deploy.keyOf origin, .spend p, spendCtx⟩ true) :=
    ⟨by rw [Auth.State.corrupted_verified]; exact h.corrupt.auth_corrupted_eq,
     h.corrupt.mem_mod_corrupted_iff⟩
  have hnf_mod_fresh : ¬∃ q ∈ st.mod.presented,
      q.receipt.spent.params.moderator = p.moderator ∧ q.receipt.spent.nf = nf := by
    rintro ⟨q, hq, hqm, hqnf⟩
    apply hfresh
    rw [h.spend.seen_eq m, List.mem_reverse, List.mem_map]
    exact ⟨q, List.mem_filter.mpr ⟨hq, decide_eq_true hqm⟩, by simp [hqnf, m]⟩
  have hmod₂ : Moderation.InvW cfg.deploy w (cfg.deploy.presentW st.mod pr false)
      ((st.auth.verified ⟨cfg.deploy.keyOf origin, .spend p, spendCtx⟩ true).issued
        ⟨cfg.deploy.keyOf origin, .receipt ⟨p, spendCtx, nf⟩, rt⟩) := by
    have hnd : ((st.mod.presented ++ [pr]).map fun q =>
        (q.receipt.spent.params.moderator, q.receipt.spent.nf)).Nodup := by
      rw [List.map_append, List.map_singleton]
      refine List.Nodup.append h.mod.presented_nodup (List.nodup_singleton _) ?_
      intro b hb hb'
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hb
      have heq := Prod.mk.inj (List.mem_singleton.mp hb')
      exact hnf_mod_fresh ⟨q, hq, heq.1, heq.2⟩
    refine
      { corrupted := by
          simpa [Moderation.Deployment.presentW, Auth.State.corrupted_issued] using hmod₁.corrupted
        log_spend := fun x hx hk q hv' => by
          simp only [Auth.State.log_issued, Auth.State.corrupted_issued, List.mem_append,
            List.mem_singleton] at hx hk
          rcases hx with hx | rfl
          · exact hmod₁.log_spend x hx hk q hv'
          · cases hv'
        log_receipt := fun x hx hk y hv' => by
          simp only [Auth.State.log_issued, Auth.State.corrupted_issued, List.mem_append,
            List.mem_singleton] at hx hk
          rcases hx with hx | rfl
          · obtain ⟨q, hq, hrest⟩ := hmod₁.log_receipt x hx hk y hv'
            exact ⟨q, List.mem_append_left _ hq, hrest⟩
          · cases hv'
            exact ⟨pr, List.mem_append_right _ (List.mem_singleton_self _), rfl, rfl⟩
        log_refund := fun x hx hk amt y hv' => by
          simp only [Auth.State.log_issued, Auth.State.corrupted_issued, List.mem_append,
            List.mem_singleton] at hx hk
          rcases hx with hx | rfl
          · exact hmod₁.log_refund x hx hk amt y hv'
          · cases hv'
        challenge_origin := h.mod.challenge_origin
        presented_nodup := hnd
        presented_spend_lt := fun q hq => by
          rcases List.mem_append.mp hq with hq | hq
          · exact h.mod.presented_spend_lt q hq
          · obtain rfl := List.mem_singleton.mp hq; exact hpre.2.2.1
        presented_origin := fun hf q hq => by
          rcases List.mem_append.mp hq with hq | hq
          · exact h.mod.presented_origin hf q hq
          · obtain rfl := List.mem_singleton.mp hq; exact hpre.2.1 hf
        presented_moderator := fun q hq => by
          rcases List.mem_append.mp hq with hq | hq
          · exact h.mod.presented_moderator q hq
          · obtain rfl := List.mem_singleton.mp hq; exact hpre.1
        session_origin := h.mod.session_origin
        session_issued := h.mod.session_issued
        session_nonce := h.mod.session_nonce
        grant_count := h.mod.grant_count
        update_presented := fun u hu => List.mem_append_left _ (h.mod.update_presented u hu)
        update_cap := h.mod.update_cap
        update_default := h.mod.update_default
        update_nodup := h.mod.update_nodup
        update_one := h.mod.update_one
        presented_auth := fun hf q hq hk => by
          simp only [Auth.State.forged_issued, Auth.State.corrupted_issued] at hf hk
          rcases List.mem_append.mp hq with hq | hq
          · exact hmod₁.presented_auth hf q hq hk
          · obtain rfl := List.mem_singleton.mp hq
            have hmem := Auth.State.mem_log_of_forged_verified_eq_false hf hk
            obtain ⟨c, hc, hk', rfl, rfl⟩ := hmod₁.log_spend _ hmem hk p rfl
            exact ⟨c, hc, hk', rfl, rfl⟩
        session_auth := fun hf q hq hk => by
          simp only [Auth.State.forged_issued, Auth.State.corrupted_issued] at hf hk
          obtain ⟨pr', hpr', hk', hr'⟩ := hmod₁.session_auth hf q hq hk
          exact ⟨pr', List.mem_append_left _ hpr', hk', hr'⟩
        session_payload_auth := fun he q hq hk => by
          simp only [Auth.State.forgeries_issued, Auth.State.corrupted_issued] at he hk
          obtain ⟨pr', hpr', hk', hr'⟩ := hmod₁.session_payload_auth he q hq hk
          exact ⟨pr', List.mem_append_left _ hpr', hk', hr'⟩
        update_auth := fun hf u hu hby hk => by
          simp only [Auth.State.forged_issued, Auth.State.corrupted_issued] at hf hk
          exact hmod₁.update_auth hf u hu hby hk }
  refine ⟨⟨h.endorse.anchorKeys_mem, h.endorse.ledger_eq, h.endorse.redemption_valid⟩,
    fun m' => ?_, hmod₂, ?_, ?_,
    ⟨by simp [Moderation.Deployment.presentW, Auth.State.corrupted_issued,
          Auth.State.corrupted_verified, h.corrupt.auth_corrupted_eq],
     by simpa [Moderation.Deployment.presentW] using hcor₁.mem_mod_corrupted_iff⟩⟩
  · by_cases hm : m' = m
    · subst m'; simp only [Function.update_self]
      exact ⟨List.nodup_cons.mpr ⟨hfresh, (h.cred m).nodup_seen⟩, by
        simpa [Credential.Ledger.accept] using (h.cred m).length_seen⟩
    · simp only [Function.update_of_ne hm]; exact h.cred m'
  · refine ⟨fun m' => ?_, fun m' ctx hne => ?_, h.redeem.redemptions_nf_eq, h.redeem.issuances_eq⟩
    · by_cases hm : m' = m
      · subst m'; simp [Credential.Ledger.accept, h.redeem.granted_eq]
      · simp [Function.update_of_ne hm, h.redeem.granted_eq]
    · by_cases hm : m' = m
      · subst m'; simp [Credential.Ledger.accept, h.redeem.granted_other _ _ hne]
      · simp [Function.update_of_ne hm, h.redeem.granted_other _ _ hne]
  · refine ⟨by simp [e, Moderation.Deployment.presentW, h.spend.presTable_map],
      by simpa [Moderation.Deployment.presentW] using h.spend.updCache_map,
      fun q hq => by
        simp only [Moderation.Deployment.presentW, List.mem_append, List.mem_singleton] at hq
        rcases hq with hq | rfl
        · exact h.spend.presented_topUp q hq
        · exact hpre.2.2.2,
      fun m' => ?_, fun m' => ?_, fun m' => ?_, fun e' he' => ?_,
      fun e₁ he₁ e₂ he₂ hm' hh => ?_, fun e' he' hno => ?_⟩
    · by_cases hm : m' = m
      · subst m'
        simp only [Function.update_self, Credential.Ledger.accept, JointStateW.presentedAt,
          Moderation.Deployment.presentW, List.filter_append, List.filter_cons, decide_true,
          ↓reduceIte, List.filter_nil, List.map_append, List.map_singleton, List.reverse_append,
          List.reverse_singleton, List.singleton_append, h.spend.seen_eq, pr, rcpt, m]
      · have hne_m : p.moderator ≠ m' := Ne.symm hm
        simp only [Function.update_of_ne hm, JointStateW.presentedAt, pr, rcpt,
          Moderation.Deployment.presentW, List.filter_append, List.filter_cons,
          decide_eq_false hne_m, Bool.false_eq_true, ↓reduceIte, List.filter_nil, List.append_nil,
          h.spend.seen_eq]
    · by_cases hm : m' = m
      · subst m'
        simp only [Function.update_self, Credential.Ledger.accept, JointStateW.presentedAt,
          Moderation.Deployment.presentW, List.filter_append, List.filter_cons, decide_true,
          ↓reduceIte, List.filter_nil, List.map_append, List.map_singleton, List.sum_append,
          List.sum_singleton, h.spend.spent_eq, pr, rcpt, m]
      · have hne_m : p.moderator ≠ m' := Ne.symm hm
        simp only [Function.update_of_ne hm, JointStateW.presentedAt, pr, rcpt,
          Moderation.Deployment.presentW, List.filter_append, List.filter_cons,
          decide_eq_false hne_m, Bool.false_eq_true, ↓reduceIte, List.filter_nil, List.append_nil,
          h.spend.spent_eq]
    · by_cases hm : m' = m
      · subst m'; simpa [Credential.Ledger.accept, JointStateW.updatesAt,
          Moderation.Deployment.presentW] using h.spend.refunded_eq m
      · simpa [Function.update_of_ne hm, JointStateW.updatesAt,
          Moderation.Deployment.presentW] using h.spend.refunded_eq m'
    · rcases List.mem_append.mp he' with he' | he'
      · by_cases hm : e'.presentation.receipt.spent.params.moderator = m
        · rw [hm]; simp only [Function.update_self, Credential.Ledger.accept, List.length_append,
            List.length_singleton]
          exact Nat.lt_succ_of_lt (by simpa [hm] using h.spend.handle_lt e' he')
        · simp only [Function.update_of_ne hm]; exact h.spend.handle_lt e' he'
      · obtain rfl := List.mem_singleton.mp he'
        simp only [e, pr, rcpt, hIdx, m, Function.update_self, Credential.Ledger.accept,
          List.length_append, List.length_singleton]
        exact Nat.lt_succ_self _
    · rcases List.mem_append.mp he₁ with h1 | h1 <;> rcases List.mem_append.mp he₂ with h2 | h2
      · exact h.spend.handle_inj e₁ h1 e₂ h2 hm' hh
      · obtain rfl := List.mem_singleton.mp h2
        have hlt := h.spend.handle_lt e₁ h1
        rw [hm', hh] at hlt; exact absurd hlt (Nat.lt_irrefl _)
      · obtain rfl := List.mem_singleton.mp h1
        have hlt := h.spend.handle_lt e₂ h2
        rw [← hm', ← hh] at hlt; exact absurd hlt (Nat.lt_irrefl _)
      · exact (List.mem_singleton.mp h1).trans (List.mem_singleton.mp h2).symm
    · rcases List.mem_append.mp he' with he' | he'
      · by_cases hm : e'.presentation.receipt.spent.params.moderator = m
        · rw [hm]; simp only [Function.update_self, Credential.Ledger.accept]
          have hlt : e'.handle < (st.cred.inst m).ledger.pending.length := by
            simpa [hm] using h.spend.handle_lt e' he'
          rw [List.getElem?_append_left hlt]
          simpa [hm, Moderation.Deployment.presentW] using
            h.spend.pending_of_no_update e' he' hno
        · simp only [Function.update_of_ne hm]
          simpa [Moderation.Deployment.presentW] using h.spend.pending_of_no_update e' he' hno
      · obtain rfl := List.mem_singleton.mp he'
        simp [e, pr, rcpt, hIdx, m, Credential.Ledger.accept]

private theorem jinvW_step_spend {cfg : ConfigW w K N M} {st : JointStateW K N M}
    (h : JInvW cfg st) (origin : K.RP) (p : SpendParamsW K M) (spendCtx : K.Tag)
    (pres : K.cred.Pres) (immediate : Bool)
    {z : Option (ReceiptW K M × Option K.cred.Upd) × JointStateW K N M}
    (hz : z ∈ (ProbComp.eval
      (cfg.jointOracleW (.spend origin p spendCtx pres immediate) st)).support) :
    JInvW cfg z.2 := by
  simp only [ConfigW.jointOracleW] at hz
  by_cases hpre : cfg.SpendPreOkW origin p
  · simp only [ite_eq_left hpre, Auth.verifyOracle] at hz
    supp_cases hz with ⟨⟨ok, a₁⟩, ha₁, hz⟩
    rcases ha₁ with ⟨_, -, ha₁⟩; cases ha₁
    cases ok with
    | false =>
      have hmod₁ := h.mod.verified ⟨cfg.deploy.keyOf origin, .spend p, spendCtx⟩ false
      have hcor₁ : CorruptLinkW cfg st.cred.corrupted st.directCorruptRPs st.mod
          (st.auth.verified ⟨cfg.deploy.keyOf origin, .spend p, spendCtx⟩ false) :=
        ⟨by rw [Auth.State.corrupted_verified]; exact h.corrupt.auth_corrupted_eq,
         h.corrupt.mem_mod_corrupted_iff⟩
      simp only [Bool.false_eq_true, ↓reduceIte, ProbComp.eval_pure,
        PMF.mem_support_pure_iff] at hz
      subst hz; dsimp only
      exact ⟨⟨h.endorse.anchorKeys_mem, h.endorse.ledger_eq, h.endorse.redemption_valid⟩,
        fun m => h.cred m, hmod₁,
        ⟨h.redeem.granted_eq, h.redeem.granted_other, h.redeem.redemptions_nf_eq,
         h.redeem.issuances_eq⟩,
        ⟨h.spend.presTable_map, h.spend.updCache_map, h.spend.presented_topUp,
         h.spend.seen_eq, h.spend.spent_eq, h.spend.refunded_eq,
         h.spend.handle_lt, h.spend.handle_inj, h.spend.pending_of_no_update⟩,
        hcor₁⟩
    | true =>
      have hmod₁ := h.mod.verified ⟨cfg.deploy.keyOf origin, .spend p, spendCtx⟩ true
      have hcor₁ : CorruptLinkW cfg st.cred.corrupted st.directCorruptRPs st.mod
          (st.auth.verified ⟨cfg.deploy.keyOf origin, .spend p, spendCtx⟩ true) :=
        ⟨by rw [Auth.State.corrupted_verified]; exact h.corrupt.auth_corrupted_eq,
         h.corrupt.mem_mod_corrupted_iff⟩
      simp only [↓reduceIte, ProbComp.eval_bind, PMF.mem_support_bind_iff] at hz
      obtain ⟨⟨ores, mst₁⟩, hmo, hz⟩ := hz
      set m := p.moderator
      simp only [Credential.modOracle] at hmo
      cases hv : cfg.act.verify st.actPP (st.cred.inst m).sk (cfg.credCtx m)
          (cfg.spendChal origin p spendCtx) pres with
      | none =>
        simp only [hv, ProbComp.eval_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hmo
        obtain ⟨rfl, rfl⟩ := hmo
        simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hz; subst hz; dsimp only
        rw [Function.update_eq_self]
        exact ⟨⟨h.endorse.anchorKeys_mem, h.endorse.ledger_eq, h.endorse.redemption_valid⟩,
          fun m' => h.cred m', hmod₁,
          ⟨h.redeem.granted_eq, h.redeem.granted_other, h.redeem.redemptions_nf_eq,
           h.redeem.issuances_eq⟩,
          ⟨h.spend.presTable_map, h.spend.updCache_map, h.spend.presented_topUp,
           h.spend.seen_eq, h.spend.spent_eq, h.spend.refunded_eq,
           h.spend.handle_lt, h.spend.handle_inj, h.spend.pending_of_no_update⟩,
          hcor₁⟩
      | some ns =>
        obtain ⟨nf, s'⟩ := ns
        simp only [hv] at hmo
        split_ifs at hmo with hcond
        · obtain ⟨hs', hfresh⟩ := hcond
          simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hmo
          obtain ⟨rfl, rfl⟩ := hmo
          simp only [Auth.issueOracle] at hz
          supp_cases hz with ⟨⟨rt, a₂⟩, ha₂, hz⟩
          rcases ha₂ with ⟨_, -, ha₂⟩; cases ha₂
          let rcpt : ReceiptW K M := ⟨⟨p, spendCtx, nf⟩, rt⟩
          let pr : PresentationW K M := ⟨origin, rcpt⟩
          let hIdx := (st.cred.inst m).ledger.pending.length
          let e : PresEntryW K M := ⟨pr, hIdx, pres⟩
          have hst₁ := jinvW_step_spend_accept h origin p spendCtx pres nf rt hpre hfresh
          cases immediate with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, ProbComp.eval_pure,
              PMF.mem_support_pure_iff] at hz
            rcases hz with rfl; exact hst₁
          | true =>
            simp only [↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure,
              PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hz
            obtain ⟨⟨ou, st₂⟩, hup, rfl⟩ := hz
            exact jinvW_applyCredUpdate hst₁
              (List.mem_append_right _ (List.mem_singleton_self _))
              (cfg.deploy.capOkW_defaultRefundW hpre.2.2.1) (fun _ => rfl)
              (fun _ hb => by cases hb) hup
        · simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hmo
          obtain ⟨rfl, rfl⟩ := hmo
          simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hz; subst hz; dsimp only
          rw [Function.update_eq_self]
          exact ⟨⟨h.endorse.anchorKeys_mem, h.endorse.ledger_eq, h.endorse.redemption_valid⟩,
            fun m' => h.cred m', hmod₁,
            ⟨h.redeem.granted_eq, h.redeem.granted_other, h.redeem.redemptions_nf_eq,
             h.redeem.issuances_eq⟩,
            ⟨h.spend.presTable_map, h.spend.updCache_map, h.spend.presented_topUp,
             h.spend.seen_eq, h.spend.spent_eq, h.spend.refunded_eq,
             h.spend.handle_lt, h.spend.handle_inj, h.spend.pending_of_no_update⟩,
            hcor₁⟩
  · simp only [ite_eq_right hpre, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hz
    subst hz; exact h

private theorem jinvW_step_finalize {cfg : ConfigW w K N M} {st : JointStateW K N M}
    (h : JInvW cfg st) (x : ReceiptW K M) (refund : Option (U32 × K.Tag))
    {z : Option (U32 × K.cred.Upd) × JointStateW K N M}
    (hz : z ∈ (ProbComp.eval (cfg.jointOracleW (.finalize x refund) st)).support) :
    JInvW cfg z.2 := by
  simp only [ConfigW.jointOracleW] at hz
  cases hfp : findPresInW st.presTable x with
  | none => simp only [hfp, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hz; subst hz; exact h
  | some e =>
    have he_mem : e ∈ st.presTable := List.mem_of_find?_eq_some hfp
    have hrec_eq : e.presentation.receipt = x := by
      have hf : st.presTable.find? (fun e => decide (e.presentation.receipt = x)) = some e := hfp
      exact of_decide_eq_true
        (List.find?_some (p := fun (e : PresEntryW K M) => decide (e.presentation.receipt = x)) hf)
    have hpr_mem : e.presentation ∈ st.mod.presented := by
      rw [← h.spend.presTable_map]; exact List.mem_map_of_mem he_mem
    cases refund with
    | none =>
      simp only [hfp] at hz
      have hsp := h.mod.presented_spend_lt e.presentation hpr_mem
      rw [hrec_eq] at hsp
      exact jinvW_applyCredUpdate h he_mem
        (by rw [hrec_eq]; exact cfg.deploy.capOkW_defaultRefundW hsp)
        (fun _ => by rw [hrec_eq]) (fun _ hb => by cases hb) hz
    | some rt =>
      obtain ⟨amt, t⟩ := rt
      simp only [hfp] at hz
      split_ifs at hz with hcap
      · simp only [Auth.verifyOracle] at hz
        supp_cases hz with ⟨⟨ok, a₁⟩, ha₁, hz⟩
        rcases ha₁ with ⟨_, -, ha₁⟩; cases ha₁
        have hmod₁ := h.mod.verified ⟨cfg.deploy.keyOf e.presentation.origin, .refund amt x, t⟩ ok
        have hcor₁ : CorruptLinkW cfg st.cred.corrupted st.directCorruptRPs st.mod
            (st.auth.verified ⟨cfg.deploy.keyOf e.presentation.origin, .refund amt x, t⟩ ok) :=
          ⟨by rw [Auth.State.corrupted_verified]; exact h.corrupt.auth_corrupted_eq,
           h.corrupt.mem_mod_corrupted_iff⟩
        have h₁ : JInvW cfg { st with
            auth :=
              st.auth.verified ⟨cfg.deploy.keyOf e.presentation.origin, .refund amt x, t⟩ ok } :=
          ⟨⟨h.endorse.anchorKeys_mem, h.endorse.ledger_eq, h.endorse.redemption_valid⟩,
            fun m => h.cred m, hmod₁,
            ⟨h.redeem.granted_eq, h.redeem.granted_other, h.redeem.redemptions_nf_eq,
             h.redeem.issuances_eq⟩,
            ⟨h.spend.presTable_map, h.spend.updCache_map, h.spend.presented_topUp,
             h.spend.seen_eq, h.spend.spent_eq, h.spend.refunded_eq,
             h.spend.handle_lt, h.spend.handle_inj, h.spend.pending_of_no_update⟩,
            hcor₁⟩
        cases ok with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, ProbComp.eval_pure,
            PMF.mem_support_pure_iff] at hz
          subst hz; exact h₁
        | true =>
          simp only [↓reduceIte] at hz
          exact jinvW_applyCredUpdate h₁ he_mem (by rwa [hrec_eq]) (fun hb => by cases hb)
            (fun hf _ hk => by
              have hmem := Auth.State.mem_log_of_forged_verified_eq_false hf hk
              obtain ⟨g, hg, hk', hr', hamt, _⟩ := hmod₁.log_refund _ hmem hk amt x rfl
              exact ⟨g, hg, hk', hr'.trans hrec_eq.symm, hamt⟩) hz
      · simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hz; subst hz; exact h

omit [DecidableEq K.endorse.Nullifier] [DecidableEq K.cred.Ctx] in
private theorem runModW_mem_support {cfg : ConfigW w K N M}
    {mq : Moderation.QueryW (Fin M) K.RP K.cred.Nf K.Tag}
    {s s' : ModMemW K M} {a a' : AuthStateW K M} {resp : mq.Resp K.AuthKey}
    (hz : ((resp, s'), a') ∈ (ProbComp.eval (cfg.runModW mq s a)).support) :
    ((resp, s'), a') ∈ (ProbOracleComp.runWith (Auth.step cfg.auth)
      (Moderation.handlerW cfg.deploy w mq s) a).support := by
  rw [ConfigW.runModW, ProbOracleComp.eval_runState] at hz
  exact hz

private theorem jinvW_step {cfg : ConfigW w K N M} (q : QueryW K N M) {st : JointStateW K N M}
    (h : JInvW cfg st) {z : q.Reply × JointStateW K N M}
    (hz : z ∈ (ProbComp.eval (cfg.jointOracleW q st)).support) : JInvW cfg z.2 := by
  cases q with
  | endorse q =>
    simp only [ConfigW.jointOracleW, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hz
    obtain ⟨⟨_, omuf'⟩, -, rfl⟩ := hz; dsimp only
    exact ⟨⟨h.endorse.anchorKeys_mem, h.endorse.ledger_eq, h.endorse.redemption_valid⟩,
      fun m => h.cred m, h.mod,
      ⟨h.redeem.granted_eq, h.redeem.granted_other, h.redeem.redemptions_nf_eq,
       h.redeem.issuances_eq⟩,
      ⟨h.spend.presTable_map, h.spend.updCache_map, h.spend.presented_topUp,
       h.spend.seen_eq, h.spend.spent_eq, h.spend.refunded_eq,
       h.spend.handle_lt, h.spend.handle_inj, h.spend.pending_of_no_update⟩,
      h.corrupt⟩
  | redeemIssue m req tok => exact jinvW_step_redeemIssue h m req tok hz
  | challenge r spend maxTopUp =>
    simp only [ConfigW.jointOracleW, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hz
    obtain ⟨⟨⟨_, mod'⟩, auth'⟩, hrm, rfl⟩ := hz; dsimp only
    have hrm' := runModW_mem_support hrm
    have hmod' := Moderation.invW_step h.mod hrm'
    simp only [Moderation.handlerW, Moderation.issueW, ProbOracleComp.runWith_bind,
      ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure, PMF.mem_support_bind_iff,
      PMF.mem_support_pure_iff, Prod.mk.injEq] at hrm'
    obtain ⟨⟨t, b⟩, hb, ⟨_, rfl⟩, rfl⟩ := hrm'
    obtain ⟨-, haeq⟩ := Auth.mem_support_step_issue.mp hb
    dsimp only at haeq
    have hcor : auth'.corrupted = st.auth.corrupted := by rw [haeq]; rfl
    exact ⟨⟨h.endorse.anchorKeys_mem, h.endorse.ledger_eq, h.endorse.redemption_valid⟩,
      fun m => h.cred m, hmod',
      ⟨h.redeem.granted_eq, h.redeem.granted_other, h.redeem.redemptions_nf_eq,
       h.redeem.issuances_eq⟩,
      ⟨h.spend.presTable_map, h.spend.updCache_map, h.spend.presented_topUp,
       h.spend.seen_eq, h.spend.spent_eq, h.spend.refunded_eq,
       h.spend.handle_lt, h.spend.handle_inj, h.spend.pending_of_no_update⟩,
      ⟨by rw [hcor]; exact h.corrupt.auth_corrupted_eq, h.corrupt.mem_mod_corrupted_iff⟩⟩
  | spend origin p spendCtx pres immediate =>
    exact jinvW_step_spend h origin p spendCtx pres immediate hz
  | deliver r x =>
    simp only [ConfigW.jointOracleW, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hz
    obtain ⟨⟨⟨_, mod'⟩, auth'⟩, hrm, rfl⟩ := hz; dsimp only
    have hrm' := runModW_mem_support hrm
    have hmod' := Moderation.invW_step h.mod hrm'
    have hpres_eq : mod'.presented = st.mod.presented ∧ mod'.updates = st.mod.updates ∧
        mod'.corrupted = st.mod.corrupted ∧ auth'.corrupted = st.auth.corrupted := by
      simp only [Moderation.handlerW] at hrm'
      split_ifs at hrm'
      · simp only [Moderation.verifyW, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
          PMF.mem_support_bind_iff] at hrm'
        obtain ⟨⟨ok, b⟩, hb, hrm'⟩ := hrm'
        obtain ⟨-, hbeq⟩ := Auth.mem_support_step_verify.mp hb
        dsimp only at hbeq
        cases ok <;>
        · simp only [Bool.false_eq_true, ↓reduceIte, ProbOracleComp.runWith_pure,
            PMF.mem_support_pure_iff, Prod.mk.injEq] at hrm'
          obtain ⟨⟨_, rfl⟩, rfl⟩ := hrm'
          exact ⟨rfl, rfl, rfl, by rw [hbeq]; exact Auth.State.corrupted_verified _ _ _⟩
      · simp only [ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hrm'
        obtain ⟨⟨_, rfl⟩, rfl⟩ := hrm'; exact ⟨rfl, rfl, rfl, rfl⟩
    obtain ⟨hp, hu, hc, ha⟩ := hpres_eq
    refine ⟨⟨h.endorse.anchorKeys_mem, h.endorse.ledger_eq, h.endorse.redemption_valid⟩,
      fun m => h.cred m, hmod',
      ⟨h.redeem.granted_eq, h.redeem.granted_other, h.redeem.redemptions_nf_eq,
       h.redeem.issuances_eq⟩,
      ⟨by rw [hp]; exact h.spend.presTable_map, by rw [hu]; exact h.spend.updCache_map,
       by rw [hp]; exact h.spend.presented_topUp,
       fun m => by simpa [JointStateW.presentedAt, hp] using h.spend.seen_eq m,
       fun m => by simpa [JointStateW.presentedAt, hp] using h.spend.spent_eq m,
       fun m => by simpa [JointStateW.updatesAt, hu] using h.spend.refunded_eq m,
       h.spend.handle_lt, h.spend.handle_inj,
       fun e he hno => h.spend.pending_of_no_update e he (by simpa [hasUpdateInW, hu] using hno)⟩,
      ⟨by rw [ha, hc]; exact h.corrupt.auth_corrupted_eq,
       by rw [hc]; exact h.corrupt.mem_mod_corrupted_iff⟩⟩
  | authorize r x amount =>
    simp only [ConfigW.jointOracleW, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hz
    obtain ⟨⟨⟨_, mod'⟩, auth'⟩, hrm, rfl⟩ := hz; dsimp only
    have hrm' := runModW_mem_support hrm
    have hmod' := Moderation.invW_step h.mod hrm'
    have hpres_eq : mod'.presented = st.mod.presented ∧ mod'.updates = st.mod.updates ∧
        mod'.corrupted = st.mod.corrupted ∧ auth'.corrupted = st.auth.corrupted := by
      simp only [Moderation.handlerW] at hrm'
      split_ifs at hrm'
      · simp only [Moderation.issueW, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
          ProbOracleComp.runWith_pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff,
          Prod.mk.injEq] at hrm'
        obtain ⟨⟨t, b⟩, hb, ⟨_, rfl⟩, rfl⟩ := hrm'
        obtain ⟨-, hbeq⟩ := Auth.mem_support_step_issue.mp hb
        dsimp only at hbeq
        exact ⟨rfl, rfl, rfl, by rw [hbeq]; rfl⟩
      · simp only [ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hrm'
        obtain ⟨⟨_, rfl⟩, rfl⟩ := hrm'; exact ⟨rfl, rfl, rfl, rfl⟩
    obtain ⟨hp, hu, hc, ha⟩ := hpres_eq
    refine ⟨⟨h.endorse.anchorKeys_mem, h.endorse.ledger_eq, h.endorse.redemption_valid⟩,
      fun m => h.cred m, hmod',
      ⟨h.redeem.granted_eq, h.redeem.granted_other, h.redeem.redemptions_nf_eq,
       h.redeem.issuances_eq⟩,
      ⟨by rw [hp]; exact h.spend.presTable_map, by rw [hu]; exact h.spend.updCache_map,
       by rw [hp]; exact h.spend.presented_topUp,
       fun m => by simpa [JointStateW.presentedAt, hp] using h.spend.seen_eq m,
       fun m => by simpa [JointStateW.presentedAt, hp] using h.spend.spent_eq m,
       fun m => by simpa [JointStateW.updatesAt, hu] using h.spend.refunded_eq m,
       h.spend.handle_lt, h.spend.handle_inj,
       fun e he hno => h.spend.pending_of_no_update e he (by simpa [hasUpdateInW, hu] using hno)⟩,
      ⟨by rw [ha, hc]; exact h.corrupt.auth_corrupted_eq,
       by rw [hc]; exact h.corrupt.mem_mod_corrupted_iff⟩⟩
  | finalize x refund => exact jinvW_step_finalize h x refund hz
  | corruptRP r =>
    simp only [ConfigW.jointOracleW, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hz
    obtain ⟨⟨⟨_, mod'⟩, auth'⟩, hrm, rfl⟩ := hz; dsimp only
    have hrm' := runModW_mem_support hrm
    have hmod' := Moderation.invW_step h.mod hrm'
    simp only [Moderation.handlerW, Moderation.revealW, ProbOracleComp.runWith_bind,
      ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure, PMF.mem_support_bind_iff,
      PMF.mem_support_pure_iff, Prod.mk.injEq] at hrm'
    obtain ⟨⟨_, b⟩, hb, ⟨_, rfl⟩, rfl⟩ := hrm'
    cases Auth.mem_support_step_corrupt.mp hb
    refine ⟨⟨h.endorse.anchorKeys_mem, h.endorse.ledger_eq, h.endorse.redemption_valid⟩,
      fun m => h.cred m, hmod',
      ⟨h.redeem.granted_eq, h.redeem.granted_other, h.redeem.redemptions_nf_eq,
       h.redeem.issuances_eq⟩,
      ⟨h.spend.presTable_map, h.spend.updCache_map, h.spend.presented_topUp,
       h.spend.seen_eq, h.spend.spent_eq, h.spend.refunded_eq,
       h.spend.handle_lt, h.spend.handle_inj, h.spend.pending_of_no_update⟩,
      ⟨by simp [Moderation.StateW.addCorrupted, h.corrupt.auth_corrupted_eq], fun r' => ?_⟩⟩
    simp only [Moderation.StateW.addCorrupted, List.mem_cons, Finset.mem_insert,
      h.corrupt.mem_mod_corrupted_iff]
    tauto
  | forge r v =>
    simp only [ConfigW.jointOracleW, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hz
    obtain ⟨⟨⟨_, mod'⟩, auth'⟩, hrm, rfl⟩ := hz; dsimp only
    have hrm' := runModW_mem_support hrm
    have hmod' := Moderation.invW_step h.mod hrm'
    have hpres_eq : mod' = st.mod ∧ auth'.corrupted = st.auth.corrupted := by
      simp only [Moderation.handlerW] at hrm'
      split_ifs at hrm'
      · simp only [Moderation.issueW, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
          ProbOracleComp.runWith_pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff,
          Prod.mk.injEq] at hrm'
        obtain ⟨⟨t, b⟩, hb, ⟨_, rfl⟩, rfl⟩ := hrm'
        obtain ⟨-, hbeq⟩ := Auth.mem_support_step_issue.mp hb
        dsimp only at hbeq
        exact ⟨rfl, by rw [hbeq]; rfl⟩
      · simp only [ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hrm'
        obtain ⟨⟨_, rfl⟩, rfl⟩ := hrm'; exact ⟨rfl, rfl⟩
    obtain ⟨rfl, ha⟩ := hpres_eq
    exact ⟨⟨h.endorse.anchorKeys_mem, h.endorse.ledger_eq, h.endorse.redemption_valid⟩,
      fun m => h.cred m, hmod',
      ⟨h.redeem.granted_eq, h.redeem.granted_other, h.redeem.redemptions_nf_eq,
       h.redeem.issuances_eq⟩,
      ⟨h.spend.presTable_map, h.spend.updCache_map, h.spend.presented_topUp,
       h.spend.seen_eq, h.spend.spent_eq, h.spend.refunded_eq,
       h.spend.handle_lt, h.spend.handle_inj, h.spend.pending_of_no_update⟩,
      ⟨by rw [ha]; exact h.corrupt.auth_corrupted_eq, h.corrupt.mem_mod_corrupted_iff⟩⟩
  | corruptModerator m =>
    simp only [ConfigW.jointOracleW, runState_corruptRPListW, pure_bind, ProbComp.eval_pure,
      PMF.mem_support_pure_iff] at hz
    subst hz; dsimp only
    obtain ⟨hmod', hac'⟩ := foldl_corruptW_inv (cfg.rpsOf m) h.mod h.corrupt.auth_corrupted_eq
    obtain ⟨hp, hu, hm⟩ := foldl_addCorruptedW_fields (cfg.rpsOf m) st.mod
    refine ⟨⟨h.endorse.anchorKeys_mem, h.endorse.ledger_eq, h.endorse.redemption_valid⟩,
      fun m' => h.cred m', hmod',
      ⟨h.redeem.granted_eq, h.redeem.granted_other, h.redeem.redemptions_nf_eq,
       h.redeem.issuances_eq⟩,
      ⟨by rw [hp]; exact h.spend.presTable_map, by rw [hu]; exact h.spend.updCache_map,
       by rw [hp]; exact h.spend.presented_topUp,
       fun m' => by simpa [JointStateW.presentedAt, hp] using h.spend.seen_eq m',
       fun m' => by simpa [JointStateW.presentedAt, hp] using h.spend.spent_eq m',
       fun m' => by simpa [JointStateW.updatesAt, hu] using h.spend.refunded_eq m',
       h.spend.handle_lt, h.spend.handle_inj,
       fun e he hno => h.spend.pending_of_no_update e he (by simpa [hasUpdateInW, hu] using hno)⟩,
      ⟨hac', fun r => by
        rw [hm, cfg.mem_rpsOf, h.corrupt.mem_mod_corrupted_iff, Finset.mem_insert]; tauto⟩⟩

/-- **`JInvW` holds on every reachable final state of `ConfigW.jointGameW`.** -/
theorem jinvW_of_mem_support {β : Type} (cfg : ConfigW w K N M)
    (finish : β → JointStateW K N M → Bool) (A : AdversaryW K N M β) :
    ∀ z ∈ ((cfg.jointGameW finish).law A).support, JInvW cfg z.2 := by
  refine OracleGame.forall_mem_support_law (cfg.jointGameW finish) (JInvW cfg) ?_ ?_ A
  · intro ps hps
    simp only [ConfigW.jointGameW, ConfigW.jointInitW, ProbComp.eval_bind,
      PMF.mem_support_bind_iff] at hps
    obtain ⟨pp, -, hps⟩ := hps
    exact jinvW_init cfg pp hps
  · intro q st h z hz
    exact jinvW_step q h hz
omit [DecidableEq K.cred.Ctx] in
/-- Under `FIX_SPEND_NONCE` and origin binding, absent authenticator forgery, uncorrupted-key
sessions at `m` spend at most the total spend of uncorrupted-key presentations at `m`. -/
theorem JInvW.honestRpSpendW_le_honestPresentedW {cfg : ConfigW w K N M} {st : JointStateW K N M}
    (h : JInvW cfg st) (m : Fin M) (hf : st.auth.forged = false)
    (hn : cfg.deploy.fixes.spendNonce = true) (horig : cfg.OriginBound) :
    st.honestRpSpendW cfg m ≤
      ((st.honestPresentedW cfg m).map fun pr => pr.receipt.spent.params.spend.val).sum := by
  have hnd_sess : (st.honestSessionsW cfg m).Nodup :=
    ((h.mod.session_nonce hn).of_map _).filter _
  have hnd_rec : ((st.honestSessionsW cfg m).map fun q => q.receipt).Nodup := by
    refine hnd_sess.map_on fun q₁ hq₁ q₂ hq₂ hrec => ?_
    obtain ⟨hm₁, hpred₁⟩ := List.mem_filter.mp hq₁
    obtain ⟨hm₂, hpred₂⟩ := List.mem_filter.mp hq₂
    obtain ⟨-, hk₁⟩ := of_decide_eq_true hpred₁
    obtain ⟨-, hk₂⟩ := of_decide_eq_true hpred₂
    have hrp : q₁.rp = q₂.rp := by
      rcases horig with ho | hinj
      · have h1 := h.mod.session_origin ho q₁ hm₁
        have h2 := h.mod.session_origin ho q₂ hm₂
        rw [hrec] at h1; exact Option.some.inj (h1.symm.trans h2)
      · obtain ⟨pr₁, hpr₁, hk1, hr1⟩ := h.mod.session_auth hf q₁ hm₁ hk₁
        obtain ⟨pr₂, hpr₂, hk2, hr2⟩ := h.mod.session_auth hf q₂ hm₂ hk₂
        have hpeq : pr₁ = pr₂ := List.inj_on_of_nodup_map h.mod.presented_nodup hpr₁ hpr₂
          (by rw [hr1, hr2, hrec])
        exact hinj (hk1.symm.trans (hpeq ▸ hk2))
    cases q₁; cases q₂; cases hrp; cases hrec; rfl
  have hle := sum_map_le_of_nodup_mapW (f := fun q : SessionW K M => q.receipt)
    (wt := fun q => q.receipt.spent.params.spend.val)
    (B := fun x : ReceiptW K M => x.spent.params.spend.val)
    (m := (st.honestPresentedW cfg m).map fun pr => pr.receipt)
    hnd_rec (fun q hq => by
      obtain ⟨hqm, hpred⟩ := List.mem_filter.mp hq
      obtain ⟨hmod, hk⟩ := of_decide_eq_true hpred
      obtain ⟨pr, hpr, hkey, hrec⟩ := h.mod.session_auth hf q hqm hk
      refine List.mem_map.mpr ⟨pr, ?_, hrec⟩
      refine List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨hpr, decide_eq_true ?_⟩,
        decide_eq_true (hkey ▸ hk)⟩
      rw [← h.mod.presented_moderator pr hpr, hkey, hmod])
    (fun _ _ => le_rfl)
  simpa only [JointStateW.honestRpSpendW, List.map_map, Function.comp_def] using hle

omit [DecidableEq K.cred.Ctx] in
/-- Under `FIX_ZERO_DEFAULT` and absent authenticator forgery, uncorrupted-key updates at `m` refund
at most the total refunds granted by uncorrupted-key Relying Parties of `m`. -/
theorem JInvW.honestUpdatedRefundW_le_honestRpRefundsW {cfg : ConfigW w K N M}
    {st : JointStateW K N M} (h : JInvW cfg st) (m : Fin M) (hf : st.auth.forged = false)
    (hz : cfg.deploy.fixes.zeroDefault = true) :
    ((st.honestUpdatesW cfg m).map fun u => u.amount.val).sum ≤ st.honestRpRefundsW cfg m := by
  let us := st.honestUpdatesW cfg m
  let byRp := us.filter fun u => u.byRP
  let notRp := us.filter fun u => !u.byRP
  have hsplit := sum_filter_add_notW (fun u : UpdateW K M => u.byRP) (fun u => u.amount.val) us
  have hzero : (notRp.map fun u => u.amount.val).sum = 0 := by
    refine List.sum_eq_zero fun n hn => ?_
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hn
    obtain ⟨hu₁, hnb⟩ := List.mem_filter.mp hu
    obtain ⟨hu₂, -⟩ := List.mem_filter.mp hu₁
    obtain ⟨hu₃, -⟩ := List.mem_filter.mp hu₂
    have hb : u.byRP = false := by simpa using hnb
    rw [h.mod.update_default u hu₃ hb]
    simp [Moderation.Deployment.defaultRefundW, hz]
  have hnd_u : byRp.Nodup := (((h.mod.update_nodup.of_map _).filter _).filter _).filter _
  have hnd_f : (byRp.map fun u => (u.presentation.receipt, u.amount)).Nodup := by
    refine hnd_u.map_on fun u₁ h₁ u₂ h₂ heq => ?_
    have hu₁ := (List.mem_filter.mp (List.mem_filter.mp (List.mem_filter.mp h₁).1).1).1
    have hu₂ := (List.mem_filter.mp (List.mem_filter.mp (List.mem_filter.mp h₂).1).1).1
    obtain ⟨hrec, hamt⟩ := Prod.mk.inj heq
    have hpr : u₁.presentation = u₂.presentation :=
      List.inj_on_of_nodup_map h.mod.presented_nodup
        (h.mod.update_presented u₁ hu₁) (h.mod.update_presented u₂ hu₂) (by rw [hrec])
    exact List.inj_on_of_nodup_map h.mod.update_nodup hu₁ hu₂ (Prod.ext hpr hamt)
  have hle := sum_map_le_of_nodup_mapW
    (f := fun u : UpdateW K M => (u.presentation.receipt, u.amount))
    (wt := fun u => u.amount.val)
    (B := fun x : ReceiptW K M × U32 => x.2.val)
    (m := (st.honestGrantsW cfg m).map fun g => (g.receipt, g.amount))
    hnd_f (fun u hu => by
      obtain ⟨h₁, hb⟩ := List.mem_filter.mp hu
      obtain ⟨h₂, hk⟩ := List.mem_filter.mp h₁
      obtain ⟨h₃, hm⟩ := List.mem_filter.mp h₂
      have hk' := of_decide_eq_true hk
      have hm' := of_decide_eq_true hm
      obtain ⟨g, hg, hkey, hrec, hamt⟩ := h.mod.update_auth hf u h₃ hb hk'
      refine List.mem_map.mpr ⟨g, List.mem_filter.mpr ⟨hg, decide_eq_true ⟨?_, hkey ▸ hk'⟩⟩,
        Prod.ext hrec hamt⟩
      rw [hkey, h.mod.presented_moderator _ (h.mod.update_presented u h₃), hm'])
    (fun _ _ => le_rfl)
  simp only [List.map_map, Function.comp_def] at hle
  change (us.map fun u => u.amount.val).sum ≤ st.honestRpRefundsW cfg m
  change (byRp.map fun u => u.amount.val).sum + (notRp.map fun u => u.amount.val).sum = _ at hsplit
  rw [hzero, Nat.add_zero] at hsplit
  exact hsplit.symm.le.trans hle

omit [DecidableEq K.cred.Ctx] in
/-- Under `FIX_ONE_UPDATE`, corrupted-key refunds at `m` do not exceed `spend + maxTopUp` across
corrupted-key presentations at `m`. -/
theorem JInvW.corrupt_refund_le_spend_add_topUp {cfg : ConfigW w K N M} {st : JointStateW K N M}
    (h : JInvW cfg st) (m : Fin M) (hone : cfg.deploy.fixes.oneUpdate = true) :
    st.corruptUpdatedRefundW cfg m ≤
      st.corruptPresentedSpendW cfg m + st.corruptPresentedTopUpW cfg m := by
  have hnd : ((st.corruptUpdatesW cfg m).map fun u => u.presentation).Nodup := by
    have hsub : (st.corruptUpdatesW cfg m).Sublist st.mod.updates :=
      (List.filter_sublist).trans List.filter_sublist
    exact (hsub.map _).nodup (h.mod.update_one hone)
  have hle : st.corruptUpdatedRefundW cfg m ≤
      ((st.corruptPresentedW cfg m).map fun pr =>
        pr.receipt.spent.params.spend.val + pr.receipt.spent.params.maxTopUp.val).sum :=
    sum_map_le_of_nodup_mapW hnd (fun u hu => by
      obtain ⟨h₁, hk⟩ := List.mem_filter.mp hu
      obtain ⟨h₂, hm⟩ := List.mem_filter.mp h₁
      exact List.mem_filter.mpr
        ⟨List.mem_filter.mpr ⟨h.mod.update_presented u h₂, hm⟩, hk⟩)
      (fun u hu => (h.mod.update_cap u (List.mem_filter.mp (List.mem_filter.mp hu).1).1).1)
  rwa [sum_map_addW] at hle

omit [DecidableEq K.cred.Ctx] in
/-- If `cfg.maxAllowedTopUp m r = 0` for all `r`, then `corruptPresentedTopUpW` at `m` is `0`. -/
theorem JInvW.corruptPresentedTopUpW_eq_zero {cfg : ConfigW w K N M} {st : JointStateW K N M}
    (h : JInvW cfg st) (m : Fin M) (htop : ∀ r, cfg.maxAllowedTopUp m r = 0) :
    st.corruptPresentedTopUpW cfg m = 0 := by
  refine List.sum_eq_zero fun n hn => ?_
  obtain ⟨pr, hpr, rfl⟩ := List.mem_map.mp hn
  obtain ⟨hpr₁, -⟩ := List.mem_filter.mp hpr
  obtain ⟨hpr₂, hm⟩ := List.mem_filter.mp hpr₁
  have hle : pr.receipt.spent.params.maxTopUp.val ≤
      (cfg.maxAllowedTopUp pr.receipt.spent.params.moderator pr.origin).val :=
    h.spend.presented_topUp pr hpr₂
  rw [of_decide_eq_true hm, htop pr.origin] at hle
  exact Nat.eq_zero_of_le_zero hle

omit [DecidableEq K.cred.Ctx] in
/-- Deterministic parameterized-width end-to-end rate-limit inequality when no layer-level bad event
occurs. -/
theorem JInvW.honest_rp_spend_le {cfg : ConfigW w K N M} {st : JointStateW K N M}
    (h : JInvW cfg st) (m : Fin M) (hz : cfg.deploy.fixes.zeroDefault = true)
    (hone : cfg.deploy.fixes.oneUpdate = true) (hn : cfg.deploy.fixes.spendNonce = true)
    (horig : cfg.OriginBound) (hf : st.auth.forged = false)
    (hcons : (st.cred.inst m).ledger.Conserved (cfg.credCtx m))
    {B : ℕ} (hend : (st.endLedger m).accepted.length ≤ B) :
    st.honestRpSpendW cfg m ≤
      (cfg.initBal m).val * B + st.honestRpRefundsW cfg m + st.corruptPresentedTopUpW cfg m := by
  have hpsplit : ((st.honestPresentedW cfg m).map fun pr => pr.receipt.spent.params.spend.val).sum +
      st.corruptPresentedSpendW cfg m =
      ((st.presentedAt m).map fun pr => pr.receipt.spent.params.spend.val).sum := by
    have hs := sum_filter_add_notW
      (fun pr : PresentationW K M => decide (cfg.deploy.keyOf pr.origin ∉ st.auth.corrupted))
      (fun pr => pr.receipt.spent.params.spend.val) (st.presentedAt m)
    simpa [JointStateW.honestPresentedW, JointStateW.corruptPresentedW,
      JointStateW.corruptPresentedSpendW] using hs
  have husplit : ((st.honestUpdatesW cfg m).map fun u => u.amount.val).sum +
      st.corruptUpdatedRefundW cfg m =
      ((st.updatesAt m).map fun u => u.amount.val).sum := by
    have hs := sum_filter_add_notW
      (fun u : UpdateW K M => decide (cfg.deploy.keyOf u.presentation.origin ∉ st.auth.corrupted))
      (fun u => u.amount.val) (st.updatesAt m)
    simpa [JointStateW.honestUpdatesW, JointStateW.corruptUpdatesW,
      JointStateW.corruptUpdatedRefundW] using hs
  have h1 := h.honestRpSpendW_le_honestPresentedW m hf hn horig
  have h2 := h.honestUpdatedRefundW_le_honestRpRefundsW m hf hz
  have h3 : (st.cred.inst m).ledger.granted (cfg.credCtx m) ≤ (cfg.initBal m).val * B := by
    rw [h.redeem.granted_eq m]; exact Nat.mul_le_mul_left _ hend
  have h4 : (st.cred.inst m).ledger.spent (cfg.credCtx m) ≤
      (st.cred.inst m).ledger.granted (cfg.credCtx m) +
        (st.cred.inst m).ledger.refunded (cfg.credCtx m) := hcons
  rw [h.spend.spent_eq m, h.spend.refunded_eq m] at h4
  have h5 := h.corrupt_refund_le_spend_add_topUp m hone
  omega

end InvariantProofsW

/-! ### Explicit single-layer reductions for `ConfigW.jointGameW` -/

private theorem qb_sample_bindW {Q α β : Type} {spec : Q → Type} {k : ℕ} (p : ProbComp α)
    {f : α → ProbOracleComp spec β} (hf : ∀ a, (f a).IsQueryBounded k) :
    (ProbOracleComp.sample p >>= f).IsQueryBounded k :=
  ProbOracleComp.isCostBounded_sample_bind hf

private theorem qb_query_bindW {Q β : Type} {spec : Q → Type} {k : ℕ} (q : Q)
    {f : spec q → ProbOracleComp spec β} (hf : ∀ a, (f a).IsQueryBounded k) :
    (ProbOracleComp.query (spec := spec) q >>= f).IsQueryBounded (1 + k) :=
  (ProbOracleComp.IsQueryBounded.query q).bind hf

private theorem runState_sample_bind_eqW {Q σ α β : Type} {spec : Q → Type}
    (O : (q : Q) → StateT σ ProbComp (spec q)) (p : ProbComp α)
    (f : α → ProbOracleComp spec β) (s : σ) :
    (((ProbOracleComp.sample p >>= f).runState O).run s) =
      p >>= fun a => ((f a).runState O).run s := by
  simp only [ProbOracleComp.runState_bind, ProbOracleComp.runState_sample, StateT.run_bind,
    StateT.run_lift, bind_assoc, pure_bind]

private theorem runState_query_bind_eqW {Q σ β : Type} {spec : Q → Type}
    (O : (q : Q) → StateT σ ProbComp (spec q)) (q : Q)
    (f : spec q → ProbOracleComp spec β) (s : σ) :
    (((ProbOracleComp.query q >>= f).runState O).run s) =
      O q s >>= fun z => ((f z.1).runState O).run z.2 := by
  simp only [ProbOracleComp.runState_bind, ProbOracleComp.runState_query, StateT.run_bind]
  rfl

private theorem runState_pure_eqW {Q σ α : Type} {spec : Q → Type}
    (O : (q : Q) → StateT σ ProbComp (spec q)) (a : α) (s : σ) :
    (((pure a : ProbOracleComp spec α).runState O).run s) = pure (a, s) := by
  simp only [ProbOracleComp.runState_pure, StateT.run_pure]

private theorem pmf_map_eq_bindW {α β : Type} (f : α → β) (p : PMF α) :
    p.map f = p.bind fun a => PMF.pure (f a) := rfl

private theorem red_oracleLaw_eqW {Q Q' ρ σ Pub' Pub'' Out Out' : Type}
    {spec : Q → Type} {spec' : Q' → Type}
    (R : Credential.Reduction spec spec' ρ Pub' Pub'' Out Out')
    (P : OracleGame spec' σ Pub'' Out') (q : Q) (rs : ρ × σ) :
    (R.game P).oracleLaw q rs =
      ProbComp.eval ((fun x : (spec q × ρ) × σ => (x.1.1, x.1.2, x.2)) <$>
        (((R.handler q rs.1).runState P.oracle).run rs.2)) := rfl

private theorem eval_map_runState_sampleW {Q σ α γ : Type} {spec : Q → Type}
    (O : (q : Q) → StateT σ ProbComp (spec q)) (p : ProbComp α) (s : σ) (g : α × σ → γ) :
    ProbComp.eval (g <$> ((ProbOracleComp.sample p).runState O).run s) =
      (ProbComp.eval p).map fun a => g (a, s) := by
  simp only [ProbOracleComp.runState_sample, StateT.run_lift, map_bind, map_pure,
    ProbComp.eval_bind, ProbComp.eval_pure]
  rfl

/-! #### Reduction 1: Endorsement (`VOLE-IHAT`) -/

/-- Internal state of the Endorsement reduction for `jointGameW`. -/
structure IhatSimStateW (K : Carriers) (N M : ℕ) where
  /-- Honest Anchor public keys supplied by the IHAT challenger. -/
  anchorPKs : Fin N → K.endorse.PK
  /-- Per-Moderator Endorsement replay ledger. -/
  endLedger : Fin M → Endorsement.Ledger (ihatTypes K.endorse)
  /-- Accepted Endorsement redemptions. -/
  redemptions : List (Redemption K M)
  /-- Locally sampled Credential public parameters. -/
  actPP : K.cred.PP
  /-- Locally simulated multi-Moderator Credential state. -/
  cred : Credential.MultiState M (Credential.ModState K.cred)
  /-- Locally maintained parameterized-width Moderation memory. -/
  mod : ModMemW K M
  /-- Locally simulated authenticator challenger state. -/
  auth : AuthStateW K M
  /-- Presentation-to-handle table. -/
  presTable : List (PresEntryW K M)
  /-- Cached Credential updates. -/
  updCache : List (UpdateW K M × K.cred.Upd)
  /-- Directly corrupted Relying Parties. -/
  directCorruptRPs : Finset K.RP

/-- Project `JointStateW` into `(IhatSimStateW, IhatGameState)`. -/
def splitIhatW {K : Carriers} {N M : ℕ} (st : JointStateW K N M) :
    IhatSimStateW K N M × IhatGameState K.endorse N :=
  (⟨st.anchorPKs, st.endLedger, st.redemptions, st.actPP, st.cred, st.mod, st.auth,
    st.presTable, st.updCache, st.directCorruptRPs⟩, (st.anchorKeys, st.omuf))

namespace ConfigW

section IhatRedW

variable {w : ℕ} {K : Carriers} {N M : ℕ} [DecidableEq K.endorse.PK] [DecidableEq K.cred.Ctx]
  [DecidableEq K.cred.Nf] [DecidableEq K.RP] [DecidableEq K.Tag]

/-- Local update step inside `ihatRedW`. -/
def ihatApplyUpdateW (cfg : ConfigW w K N M) (e : PresEntryW K M) (amt : U32) (byRP : Bool)
    (ρ : IhatSimStateW K N M) : ProbComp (Option (U32 × K.cred.Upd) × IhatSimStateW K N M) :=
  let pr := e.presentation
  match findCachedInW ρ.updCache pr amt with
  | some upd => pure (some (amt, upd), ρ)
  | none =>
    if cfg.deploy.fixes.oneUpdate = true ∧ hasUpdateInW ρ.mod pr = true then
      pure (none, ρ)
    else
      let m := pr.receipt.spent.params.moderator
      let mst := ρ.cred.inst m
      do
        match ← cfg.act.update ρ.actPP mst.sk (cfg.credCtx m) e.pres amt.val with
        | none => pure (none, ρ)
        | some upd =>
          let u : UpdateW K M := ⟨pr, amt, byRP⟩
          let mst' : Credential.ModState K.cred :=
            { mst with ledger := mst.ledger.refund e.handle (cfg.credCtx m) amt.val }
          pure (some (amt, upd), { ρ with
            cred := { ρ.cred with inst := Function.update ρ.cred.inst m mst' }
            mod := ρ.mod.addUpdate u
            updCache := ρ.updCache ++ [(u, upd)] })

private theorem map_ihatApplyUpdateW (cfg : ConfigW w K N M) (e : PresEntryW K M) (amt : U32)
    (byRP : Bool) (st : JointStateW K N M) :
    (ProbComp.eval (cfg.applyCredUpdateW e amt byRP st)).map (Prod.map id splitIhatW) =
      (ProbComp.eval (cfg.ihatApplyUpdateW e amt byRP (splitIhatW st).1)).map
        fun z => (z.1, z.2, (splitIhatW st).2) := by
  simp only [applyCredUpdateW, ihatApplyUpdateW, splitIhatW]
  cases findCachedInW st.updCache e.presentation amt with
  | some _ => simp [ProbComp.eval_pure, PMF.pure_map, splitIhatW]
  | none =>
    dsimp only
    by_cases h1 : cfg.deploy.fixes.oneUpdate = true ∧ hasUpdateInW st.mod e.presentation = true
    · simp [h1.1, h1.2, ProbComp.eval_pure, PMF.pure_map, splitIhatW]
    · simp only [h1, ↓reduceIte, ProbComp.eval_bind, PMF.map_bind]
      refine congrArg _ (funext fun o => ?_)
      cases o with
      | none => simp only [ProbComp.eval_pure, PMF.pure_map, Prod.map, id_eq, splitIhatW]
      | some _ => simp only [ProbComp.eval_pure, PMF.pure_map, Prod.map, id_eq, splitIhatW]; rfl

variable [DecidableEq K.endorse.Nullifier] [DecidableEq K.KeyIdx]

/-- Explicit stateful reduction from `jointGameW` to `IHAT.omufOracle` targeting Moderator `m`. -/
def ihatRedW {β : Type} (cfg : ConfigW w K N M) (m : Fin M) :
    Credential.Reduction (SpecW K N M) (Endorsement.Issue K.endorse N) (IhatSimStateW K N M)
      (Pub K N M) (Fin N → K.endorse.PK) β
      (IHAT.OmufOutput (ihatTypes K.endorse)) where
  init apks := do
    let pp ← cfg.act.setup
    let (mpks, cred) ← (Credential.multiGame M (Credential.consGame cfg.act pp) (·.sk)).init
    let (apub, authKeys) ← cfg.auth.keyGen
    pure (⟨apks, pp, mpks, apub⟩,
      ⟨apks, fun _ => ⟨[], []⟩, [], pp, cred, Moderation.StateW.init,
        Auth.State.init authKeys, [], [], ∅⟩)
  handler
    | .endorse q => fun ρ => do
      let resp ← ProbOracleComp.query (spec := Endorsement.Issue K.endorse N) q
      pure (resp, ρ)
    | .redeemIssue m' req tok => fun ρ =>
      let pol := cfg.policy m' ρ.anchorPKs
      match cfg.ihat.scheme.verifyRedeem (cfg.bind.params pol (m', req)) tok with
      | none => pure (none, ρ)
      | some enf =>
        if enf ∈ (ρ.endLedger m').spent then pure (none, ρ)
        else do
          let (oresp, mst') ← ProbOracleComp.sample
            (Credential.modOracle cfg.act ρ.actPP (.issue (cfg.credCtx m') (cfg.initBal m') req)
              (ρ.cred.inst m'))
          let cred' := { ρ.cred with inst := Function.update ρ.cred.inst m' mst' }
          match oresp with
          | none => pure (none, { ρ with cred := cred' })
          | some resp =>
            let r : IHAT.OmufRedemption (ihatTypes K.endorse) :=
              ⟨tok, (cfg.bind.bind (m', req)).2⟩
            let el := ρ.endLedger m'
            pure (some resp, { ρ with
              endLedger := Function.update ρ.endLedger m' ⟨r :: el.accepted, enf :: el.spent⟩
              redemptions := ⟨m', req, tok, enf⟩ :: ρ.redemptions
              cred := cred' })
    | .challenge r s mt => fun ρ => do
      let ((resp, mod'), auth') ←
        ProbOracleComp.sample (cfg.runModW (.challenge r s mt) ρ.mod ρ.auth)
      pure (resp, { ρ with mod := mod', auth := auth' })
    | .spend origin p spendCtx pres immediate => fun ρ =>
      if cfg.SpendPreOkW origin p then do
        let (ok, a₁) ← ProbOracleComp.sample
          (Auth.verifyOracle cfg.auth (cfg.deploy.keyOf origin) (.spend p) spendCtx ρ.auth)
        if ok then
          let m' := p.moderator
          let chal := cfg.spendChal origin p spendCtx
          let (ores, mst₁) ← ProbOracleComp.sample
            (Credential.modOracle cfg.act ρ.actPP (.spend (cfg.credCtx m') chal p.spend.val pres)
              (ρ.cred.inst m'))
          let cred₁ := { ρ.cred with inst := Function.update ρ.cred.inst m' mst₁ }
          match ores with
          | none => pure (none, { ρ with cred := cred₁, auth := a₁ })
          | some (nf, h) => do
            let (rt, a₂) ← ProbOracleComp.sample
              (Auth.issueOracle cfg.auth (cfg.deploy.keyOf origin)
                (.receipt ⟨p, spendCtx, nf⟩) a₁)
            let rcpt : ReceiptW K M := ⟨⟨p, spendCtx, nf⟩, rt⟩
            let pr : PresentationW K M := ⟨origin, rcpt⟩
            let e : PresEntryW K M := ⟨pr, h, pres⟩
            let ρ₁ : IhatSimStateW K N M := { ρ with
              cred := cred₁
              mod := cfg.deploy.presentW ρ.mod pr false
              auth := a₂
              presTable := ρ.presTable ++ [e] }
            if immediate then do
              let (ou, ρ₂) ← ProbOracleComp.sample
                (cfg.ihatApplyUpdateW e (cfg.deploy.defaultRefundW p) false ρ₁)
              pure (some (rcpt, ou.map Prod.snd), ρ₂)
            else pure (some (rcpt, none), ρ₁)
        else pure (none, { ρ with auth := a₁ })
      else pure (none, ρ)
    | .deliver r x => fun ρ => do
      let ((resp, mod'), auth') ←
        ProbOracleComp.sample (cfg.runModW (.deliver r x) ρ.mod ρ.auth)
      pure (resp, { ρ with mod := mod', auth := auth' })
    | .authorize r x amt => fun ρ => do
      let ((resp, mod'), auth') ←
        ProbOracleComp.sample (cfg.runModW (.authorize r x amt) ρ.mod ρ.auth)
      pure (resp, { ρ with mod := mod', auth := auth' })
    | .finalize x refund => fun ρ =>
      match findPresInW ρ.presTable x, refund with
      | none, _ => pure (none, ρ)
      | some e, none =>
        ProbOracleComp.sample (cfg.ihatApplyUpdateW e (cfg.deploy.defaultRefundW x.spent.params)
          false ρ)
      | some e, some (amt, t) =>
        if Moderation.Deployment.CapOkW w amt x.spent.params then do
          let (ok, a₁) ← ProbOracleComp.sample
            (Auth.verifyOracle cfg.auth (cfg.deploy.keyOf e.presentation.origin)
              (.refund amt x) t ρ.auth)
          if ok then ProbOracleComp.sample (cfg.ihatApplyUpdateW e amt true { ρ with auth := a₁ })
          else pure (none, { ρ with auth := a₁ })
        else pure (none, ρ)
    | .corruptRP r => fun ρ => do
      let ((k, mod'), auth') ←
        ProbOracleComp.sample (cfg.runModW (.corrupt r) ρ.mod ρ.auth)
      pure (k, { ρ with
        mod := mod', auth := auth', directCorruptRPs := insert r ρ.directCorruptRPs })
    | .forge r v => fun ρ => do
      let ((resp, mod'), auth') ←
        ProbOracleComp.sample (cfg.runModW (.forge r v) ρ.mod ρ.auth)
      pure (resp, { ρ with mod := mod', auth := auth' })
    | .corruptModerator m' => fun ρ => do
      let sk := (ρ.cred.inst m').sk
      let ((ks, mod'), auth') ← ProbOracleComp.sample
        (((corruptRPListW cfg.deploy (cfg.rpsOf m') ρ.mod).runState
          (Auth.oracle cfg.auth)).run ρ.auth)
      pure ((sk, ks), { ρ with
        cred := { ρ.cred with corrupted := insert m' ρ.cred.corrupted }
        mod := mod', auth := auth' })
  out _ ρ :=
    let pol := cfg.policy m ρ.anchorPKs
    ⟨pol.anchorSet, pol.issuanceContext, cfg.bind.red m, pol.presentationLimit,
      (ρ.endLedger m).accepted⟩

/-- Single-layer Endorsement adversary extracted from `A` for Moderator `m` in `jointGameW`. -/
def ihatAdvW {β : Type} (cfg : ConfigW w K N M) (m : Fin M) (A : AdversaryW K N M β) :
    (Fin N → K.endorse.PK) →
      ProbOracleComp (Endorsement.Issue K.endorse N)
        (IHAT.OmufOutput (ihatTypes K.endorse)) :=
  (cfg.ihatRedW m).adv A

/-- `cfg.ihatAdvW m A` makes at most `q` Endorsement issuance queries. -/
theorem isQueryBounded_ihatAdvW {β : Type} (cfg : ConfigW w K N M) (m : Fin M)
    {A : AdversaryW K N M β} {q : ℕ} (hA : ∀ pub, (A pub).IsQueryBounded q)
    (apks : Fin N → K.endorse.PK) :
    (cfg.ihatAdvW m A apks).IsQueryBounded q := by
  have h1 : ∀ qry ρ, ((cfg.ihatRedW (β := β) m).handler qry ρ).IsQueryBounded 1 := by
    intro qry ρ
    cases qry with
    | endorse q => exact qb_query_bindW (k := 0) q fun _ => .pure _ 0
    | redeemIssue m' req tok =>
      simp only [ihatRedW]
      cases cfg.ihat.scheme.verifyRedeem _ tok with
      | none => exact .pure _ 1
      | some enf =>
        dsimp only; split_ifs
        · exact .pure _ 1
        · exact qb_sample_bindW _ fun ⟨o, _⟩ => by cases o <;> exact .pure _ 1
    | spend origin p spendCtx pres immediate =>
      simp only [ihatRedW]
      by_cases hpre : cfg.SpendPreOkW origin p
      · simp only [ite_eq_left hpre]
        refine qb_sample_bindW _ fun ⟨ok, _⟩ => ?_
        cases ok with
        | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact .pure _ 1
        | true =>
          simp only [↓reduceIte]
          refine qb_sample_bindW _ fun ⟨ores, _⟩ => ?_
          cases ores with
          | none => exact .pure _ 1
          | some _ =>
            refine qb_sample_bindW _ fun _ => ?_
            cases immediate with
            | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact .pure _ 1
            | true => simp only [↓reduceIte]; exact qb_sample_bindW _ fun _ => .pure _ 1
      · simp only [ite_eq_right hpre]; exact .pure _ 1
    | finalize x refund =>
      simp only [ihatRedW]
      cases findPresInW ρ.presTable x with
      | none => exact .pure _ 1
      | some e =>
        cases refund with
        | none => exact (ProbOracleComp.IsQueryBounded.sample _).mono (Nat.zero_le 1)
        | some rt =>
          dsimp only; split_ifs
          · refine qb_sample_bindW _ fun ⟨ok, _⟩ => ?_
            cases ok with
            | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact .pure _ 1
            | true =>
              simp only [↓reduceIte]
              exact (ProbOracleComp.IsQueryBounded.sample _).mono (Nat.zero_le 1)
          · exact .pure _ 1
    | challenge | deliver | authorize | corruptRP | forge | corruptModerator =>
      exact qb_sample_bindW _ fun _ => .pure _ 1
  have h := Credential.Reduction.isQueryBounded_adv (cfg.ihatRedW m) (k := 1) h1 hA apks
  rwa [Nat.one_mul] at h

private theorem law_jointW_map_splitIhatW {β : Type} (cfg : ConfigW w K N M) (m : Fin M)
    (fin : IHAT.OmufOutput (ihatTypes K.endorse) → IhatGameState K.endorse N → Bool)
    (A : AdversaryW K N M β) :
    ((cfg.jointGameW fun _ _ => false).law A).map (Prod.map id splitIhatW) =
      (((cfg.ihatRedW m).game (ihatOracleGame cfg.ihat N fin)).law A) := by
  refine OracleGame.law_map_of_represent _ _ splitIhatW ?_ ?_ A
  · simp only [jointGameW, jointInitW, jointInitAtW, Credential.Reduction.game, ihatRedW,
      ihatOracleGame, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind, PMF.pure_map,
      PMF.bind_bind, PMF.pure_bind]
    rw [PMF.bind_comm]
    refine congrArg _ (funext fun akeys => congrArg _ (funext fun pp =>
      congrArg _ (funext fun mc => congrArg _ (funext fun ak => ?_))))
    rfl
  · intro q st
    rw [red_oracleLaw_eqW]
    cases q with
    | endorse q =>
      simp only [OracleGame.oracleLaw, jointGameW, jointOracleW, ihatRedW, ihatOracleGame,
        runState_query_bind_eqW, runState_pure_eqW, bind_assoc, pure_bind, map_bind, map_pure,
        ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind, PMF.pure_map, splitIhatW]
      rfl
    | redeemIssue m' req tok =>
      simp only [OracleGame.oracleLaw, jointGameW, jointOracleW, ihatRedW, splitIhatW]
      cases cfg.ihat.scheme.verifyRedeem _ tok with
      | none =>
        simp only [runState_pure_eqW, map_pure, ProbComp.eval_pure, PMF.pure_map, Prod.map,
          id_eq, splitIhatW]
      | some enf =>
        dsimp only
        by_cases hmem : enf ∈ (st.endLedger m').spent
        · simp [ite_eq_left hmem, PMF.pure_map, splitIhatW]
        · simp only [ite_eq_right hmem, runState_sample_bind_eqW, map_bind, ProbComp.eval_bind,
            PMF.map_bind]
          refine congrArg _ (funext fun ⟨o, mst'⟩ => ?_)
          cases o <;>
            (simp only [runState_pure_eqW, map_pure, ProbComp.eval_pure, PMF.pure_map, Prod.map,
              id_eq, splitIhatW]; rfl)
    | challenge r s mt =>
      simp only [OracleGame.oracleLaw, jointGameW, jointOracleW, ihatRedW,
        runState_sample_bind_eqW, runState_pure_eqW, map_bind, map_pure, ProbComp.eval_bind,
        ProbComp.eval_pure, PMF.map_bind, PMF.pure_map, splitIhatW]
      rfl
    | spend origin p spendCtx pres immediate =>
      simp only [OracleGame.oracleLaw, jointGameW, jointOracleW, ihatRedW, splitIhatW]
      by_cases hpre : cfg.SpendPreOkW origin p
      · simp only [ite_eq_left hpre, runState_sample_bind_eqW, map_bind, ProbComp.eval_bind,
          PMF.map_bind]
        refine congrArg _ (funext fun ⟨ok, a₁⟩ => ?_)
        cases ok with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, runState_pure_eqW, map_pure,
            ProbComp.eval_pure, PMF.pure_map, Prod.map, id_eq, splitIhatW]; rfl
        | true =>
          simp only [↓reduceIte, runState_sample_bind_eqW, map_bind, ProbComp.eval_bind,
            PMF.map_bind]
          refine congrArg _ (funext fun ⟨ores, mst₁⟩ => ?_)
          cases ores with
          | none =>
            simp only [runState_pure_eqW, map_pure, ProbComp.eval_pure, PMF.pure_map, Prod.map,
              id_eq, splitIhatW]; rfl
          | some pnf =>
            simp only [runState_sample_bind_eqW, map_bind, ProbComp.eval_bind, PMF.map_bind]
            refine congrArg _ (funext fun ⟨rt, a₂⟩ => ?_)
            cases immediate with
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte, runState_pure_eqW, map_pure,
                ProbComp.eval_pure, PMF.pure_map, Prod.map, id_eq, splitIhatW]; rfl
            | true =>
              simp only [↓reduceIte, runState_sample_bind_eqW, runState_pure_eqW, map_bind,
                map_pure, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind, PMF.pure_map]
              let rcpt : ReceiptW K M := ⟨⟨p, spendCtx, pnf.1⟩, rt⟩
              have hm := map_ihatApplyUpdateW cfg ⟨⟨origin, rcpt⟩, pnf.2, pres⟩
                (cfg.deploy.defaultRefundW p) false
                { st with
                  cred := { st.cred with inst := Function.update st.cred.inst p.moderator mst₁ }
                  mod := cfg.deploy.presentW st.mod ⟨origin, rcpt⟩ false
                  auth := a₂
                  presTable := st.presTable ++ [⟨⟨origin, rcpt⟩, pnf.2, pres⟩] }
              have h1 := congrArg (PMF.map fun z => (some (rcpt, z.1.map Prod.snd), z.2)) hm
              simp only [pmf_map_eq_bindW, PMF.bind_bind, PMF.pure_bind] at h1
              exact h1
      · simp [ite_eq_right hpre, PMF.pure_map, splitIhatW]
    | deliver r x =>
      simp only [OracleGame.oracleLaw, jointGameW, jointOracleW, ihatRedW,
        runState_sample_bind_eqW, runState_pure_eqW, map_bind, map_pure, ProbComp.eval_bind,
        ProbComp.eval_pure, PMF.map_bind, PMF.pure_map, splitIhatW]
      rfl
    | authorize r x amt =>
      simp only [OracleGame.oracleLaw, jointGameW, jointOracleW, ihatRedW,
        runState_sample_bind_eqW, runState_pure_eqW, map_bind, map_pure, ProbComp.eval_bind,
        ProbComp.eval_pure, PMF.map_bind, PMF.pure_map, splitIhatW]
      rfl
    | finalize x refund =>
      simp only [OracleGame.oracleLaw, jointGameW, jointOracleW, ihatRedW, splitIhatW]
      cases findPresInW st.presTable x with
      | none => simp [PMF.pure_map, splitIhatW]
      | some e =>
        cases refund with
        | none =>
          rw [eval_map_runState_sampleW]
          exact map_ihatApplyUpdateW cfg e (cfg.deploy.defaultRefundW x.spent.params) false st
        | some rt =>
          dsimp only; split_ifs
          · simp only [runState_sample_bind_eqW, map_bind, ProbComp.eval_bind, PMF.map_bind]
            refine congrArg _ (funext fun ⟨ok, a₁⟩ => ?_)
            cases ok with
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte, runState_pure_eqW, map_pure,
                ProbComp.eval_pure, PMF.pure_map, Prod.map, id_eq, splitIhatW]; rfl
            | true =>
              simp only [↓reduceIte, eval_map_runState_sampleW]
              exact map_ihatApplyUpdateW cfg e rt.1 true { st with auth := a₁ }
          · simp [PMF.pure_map, splitIhatW]
    | corruptRP r =>
      simp only [OracleGame.oracleLaw, jointGameW, jointOracleW, ihatRedW,
        runState_sample_bind_eqW, runState_pure_eqW, map_bind, map_pure, ProbComp.eval_bind,
        ProbComp.eval_pure, PMF.map_bind, PMF.pure_map, splitIhatW]
      rfl
    | forge r v =>
      simp only [OracleGame.oracleLaw, jointGameW, jointOracleW, ihatRedW,
        runState_sample_bind_eqW, runState_pure_eqW, map_bind, map_pure, ProbComp.eval_bind,
        ProbComp.eval_pure, PMF.map_bind, PMF.pure_map, splitIhatW]
      rfl
    | corruptModerator m' =>
      simp only [OracleGame.oracleLaw, jointGameW, jointOracleW, ihatRedW,
        runState_sample_bind_eqW, runState_pure_eqW, map_bind, map_pure, ProbComp.eval_bind,
        ProbComp.eval_pure, PMF.map_bind, PMF.pure_map, splitIhatW]
      rfl

/-- Endorsement overflow in `jointGameW` at Moderator `m` is bounded by `ihatOneMoreAdv`. -/
theorem pr_ihatOverflowW_le [DecidableEq K.endorse.Context] {β : Type} (cfg : ConfigW w K N M)
    (m : Fin M) (A : AdversaryW K N M β) :
    Pr[cfg.jointExpW (fun _ st =>
      decide (cfg.PolicyHonest m st.anchorPKs ∧
        st.showLimit cfg m * st.anchorGrants cfg m < (st.endLedger m).accepted.length)) A] ≤
      (Endorsement.ihatOneMoreAdv cfg.ihat (cfg.ihatAdvW m A) : ℝ) := by
  let fin : IHAT.OmufOutput (ihatTypes K.endorse) → IhatGameState K.endorse N → Bool :=
    fun out gs => IHAT.omufAccept cfg.ihat.scheme (fun k => (gs.1 k).pk) gs.2 out
  have hred : ProbComp.eval (cfg.jointExpW (fun _ st =>
        decide (cfg.PolicyHonest m st.anchorPKs ∧
          st.showLimit cfg m * st.anchorGrants cfg m < (st.endLedger m).accepted.length)) A) true ≤
      ProbComp.eval ((ihatOracleGame cfg.ihat N fin).run (cfg.ihatAdvW m A)) true := by
    rw [ihatAdvW, ← Credential.Reduction.run_game, jointExpW]
    have heq : ProbComp.eval (((cfg.ihatRedW m).game (ihatOracleGame cfg.ihat N fin)).run A) =
        ProbComp.eval ((cfg.jointGameW fun o st =>
          fin ((cfg.ihatRedW m).out o (splitIhatW st).1) (splitIhatW st).2).run A) := by
      rw [OracleGame.eval_run, OracleGame.eval_run, ← law_jointW_map_splitIhatW cfg m fin A,
        PMF.map_comp]
      rfl
    rw [congrArg (fun p : PMF Bool => p true) heq]
    refine OracleGame.eval_run_true_le_of_imp (cfg.jointGameW fun _ _ => false) _ _ A
      fun z hz hbad => ?_
    have hinv := jinvW_of_mem_support cfg (fun _ _ => false) A z hz
    obtain ⟨⟨hwf, hhon⟩, hlt⟩ := of_decide_eq_true hbad
    have hled := hinv.endorse.ledger_eq m
    have hout : (cfg.ihatRedW m).out z.1 (splitIhatW z.2).1 =
        Endorsement.evidence cfg.ihat.scheme (cfg.policy m z.2.anchorPKs) (cfg.bind.red m)
          (Endorsement.candidates cfg.bind m (z.2.attempts m)) := by
      simp only [ihatRedW, splitIhatW, Endorsement.evidence]
      exact congrArg (IHAT.OmufOutput.mk _ _ _ _) (congrArg Endorsement.Ledger.accepted hled)
    change IHAT.omufAccept cfg.ihat.scheme z.2.anchorPKs z.2.omuf
      ((cfg.ihatRedW m).out z.1 (splitIhatW z.2).1) = true
    rw [hout]
    refine Endorsement.oneMore_of_overflow _ _ _ _ _ _ hwf hhon ?_
    change _ < (Endorsement.replay (cfg.endCheck z.2.anchorPKs m)
      (Endorsement.candidates cfg.bind m (z.2.attempts m))).accepted.length
    rw [← hled]
    exact hlt
  have homuf : ProbComp.eval ((ihatOracleGame cfg.ihat N fin).run (cfg.ihatAdvW m A)) =
      ProbComp.eval (IHAT.omufExperiment cfg.ihat.scheme N (cfg.ihatAdvW m A)) := by
    rw [eval_run_ihatOracleGame]
    rfl
  rw [Endorsement.ihatOneMoreAdv, Experiment.coe_succProbability]
  exact pr_le_of_eval_le (homuf ▸ hred)

end IhatRedW

/-! #### Reduction 2: Credential conservation (`VOLE-ACT`, width `w`) -/

/-- Internal state of the Credential reduction for `jointGameW`. -/
structure ActSimStateW (K : Carriers) (N M : ℕ) where
  /-- Locally sampled Anchor key pairs. -/
  anchorKeys : Fin N → IHAT.KeyPair K.endorse.PK K.endorse.SK
  /-- Locally maintained Endorsement grant log. -/
  omuf : IHAT.OmufState (ihatTypes K.endorse) N
  /-- Per-Moderator Endorsement replay ledger. -/
  endLedger : Fin M → Endorsement.Ledger (ihatTypes K.endorse)
  /-- Accepted Endorsement redemptions. -/
  redemptions : List (Redemption K M)
  /-- Locally maintained parameterized-width Moderation memory. -/
  mod : ModMemW K M
  /-- Locally simulated authenticator state. -/
  auth : AuthStateW K M
  /-- Presentation-to-handle table. -/
  presTable : List (PresEntryW K M)
  /-- Cached Credential updates. -/
  updCache : List (UpdateW K M × K.cred.Upd)
  /-- Directly corrupted Relying Parties. -/
  directCorruptRPs : Finset K.RP

/-- Project `JointStateW` into `(ActSimStateW, MultiState)`. -/
def splitActW {K : Carriers} {N M : ℕ} (st : JointStateW K N M) :
    ActSimStateW K N M × Credential.MultiState M (Credential.ModState K.cred) :=
  (⟨st.anchorKeys, st.omuf, st.endLedger, st.redemptions, st.mod, st.auth,
    st.presTable, st.updCache, st.directCorruptRPs⟩, st.cred)

section ActRedW

variable {w : ℕ} {K : Carriers} {N M : ℕ} [DecidableEq K.endorse.PK] [DecidableEq K.cred.Nf]
  [DecidableEq K.RP] [DecidableEq K.Tag]

/-- Update step inside `actMultiRedW`. -/
def actApplyUpdateW (cfg : ConfigW w K N M) (e : PresEntryW K M) (amt : U32) (byRP : Bool)
    (ρ : ActSimStateW K N M) :
    ProbOracleComp (MultiCredSpecW w K M) (Option (U32 × K.cred.Upd) × ActSimStateW K N M) :=
  let pr := e.presentation
  match findCachedInW ρ.updCache pr amt with
  | some upd => pure (some (amt, upd), ρ)
  | none =>
    if cfg.deploy.fixes.oneUpdate = true ∧ hasUpdateInW ρ.mod pr = true then
      pure (none, ρ)
    else
      let m := pr.receipt.spent.params.moderator
      do
        match ← ProbOracleComp.query (spec := MultiCredSpecW w K M)
            (.inst m (.refund e.handle amt.val)) with
        | none => pure (none, ρ)
        | some upd =>
          let u : UpdateW K M := ⟨pr, amt, byRP⟩
          pure (some (amt, upd), { ρ with
            mod := ρ.mod.addUpdate u
            updCache := ρ.updCache ++ [(u, upd)] })

private theorem isQueryBounded_actApplyUpdateW (cfg : ConfigW w K N M) (e : PresEntryW K M)
    (amt : U32) (byRP : Bool) (ρ : ActSimStateW K N M) :
    (cfg.actApplyUpdateW e amt byRP ρ).IsQueryBounded 1 := by
  dsimp only [actApplyUpdateW]
  cases findCachedInW ρ.updCache e.presentation amt with
  | some _ => exact .pure _ 1
  | none =>
    split_ifs
    · exact .pure _ 1
    · refine qb_query_bindW (k := 0) _ fun o => ?_
      cases o <;> exact .pure _ 0

private theorem map_actApplyUpdateW [DecidableEq K.cred.Ctx] (cfg : ConfigW w K N M)
    (pp : K.cred.PP) (hone : cfg.deploy.fixes.oneUpdate = true) (e : PresEntryW K M)
    (amt : U32) (byRP : Bool) (st : JointStateW K N M) (hpp : st.actPP = pp)
    (hpend : hasUpdateInW st.mod e.presentation = false →
      (st.cred.inst e.presentation.receipt.spent.params.moderator).ledger.pending[e.handle]? =
        some (some (cfg.credCtx e.presentation.receipt.spent.params.moderator, e.pres))) :
    (ProbComp.eval (cfg.applyCredUpdateW e amt byRP st)).map (Prod.map id splitActW) =
      ProbComp.eval ((fun ⟨⟨a, r⟩, s⟩ => (a, r, s)) <$>
        (((cfg.actApplyUpdateW e amt byRP (splitActW st).1).runState
          (Credential.multiGame M (Credential.consGame cfg.act pp) (·.sk)).oracle).run
            (splitActW st).2)) := by
  simp only [applyCredUpdateW, actApplyUpdateW, splitActW]
  cases findCachedInW st.updCache e.presentation amt with
  | some _ => simp [ProbComp.eval_pure, PMF.pure_map, splitActW]
  | none =>
    dsimp only
    by_cases hhu : hasUpdateInW st.mod e.presentation = true
    · simp [hone, hhu, ProbComp.eval_pure, PMF.pure_map, splitActW]
    · have hhu' : hasUpdateInW st.mod e.presentation = false := Bool.eq_false_iff.mpr hhu
      have hp := hpend hhu'
      simp only [hhu', Bool.false_eq_true, and_false, ↓reduceIte, runState_query_bind_eqW,
        Credential.multiGame, Credential.consGame, Credential.modOracle, hp, hpp, bind_assoc,
        pure_bind, map_bind, ProbComp.eval_bind, PMF.map_bind]
      refine congrArg _ (funext fun o => ?_)
      cases o with
      | none => simp [ProbComp.eval_pure, PMF.pure_map, Function.update_eq_self, splitActW]
      | some upd => simp [ProbComp.eval_pure, PMF.pure_map, splitActW]

variable [DecidableEq K.endorse.Nullifier] [DecidableEq K.cred.Ctx] [DecidableEq K.KeyIdx]

/-- Explicit stateful reduction from `jointGameAtW pp` to `Credential.multiGame` of `consGame`. -/
def actMultiRedW {β : Type} (cfg : ConfigW w K N M) (pp : K.cred.PP) (m : Fin M) :
    Credential.Reduction (SpecW K N M) (MultiCredSpecW w K M) (ActSimStateW K N M)
      (Pub K N M) (Fin M → K.cred.PK) β (Fin M × K.cred.Ctx) where
  init mpks := do
    let akeys ← OracleComp.replicateFin N cfg.ihat.scheme.keyGen
    let (apub, authKeys) ← cfg.auth.keyGen
    pure (⟨fun k => (akeys k).pk, pp, mpks, apub⟩,
      ⟨akeys, ⟨[]⟩, fun _ => ⟨[], []⟩, [], Moderation.StateW.init,
        Auth.State.init authKeys, [], [], ∅⟩)
  handler
    | .endorse q => fun ρ => do
      let (resp, omuf') ←
        ProbOracleComp.sample (IHAT.omufOracle cfg.ihat.scheme ρ.anchorKeys q ρ.omuf)
      pure (resp, { ρ with omuf := omuf' })
    | .redeemIssue m' req tok => fun ρ =>
      let pol := cfg.policy m' (fun k => (ρ.anchorKeys k).pk)
      match cfg.ihat.scheme.verifyRedeem (cfg.bind.params pol (m', req)) tok with
      | none => pure (none, ρ)
      | some enf =>
        if enf ∈ (ρ.endLedger m').spent then pure (none, ρ)
        else do
          let oresp ← ProbOracleComp.query (spec := MultiCredSpecW w K M)
            (.inst m' (.issue (cfg.credCtx m') (cfg.initBal m') req))
          match oresp with
          | none => pure (none, ρ)
          | some resp =>
            let r : IHAT.OmufRedemption (ihatTypes K.endorse) :=
              ⟨tok, (cfg.bind.bind (m', req)).2⟩
            let el := ρ.endLedger m'
            pure (some resp, { ρ with
              endLedger := Function.update ρ.endLedger m' ⟨r :: el.accepted, enf :: el.spent⟩
              redemptions := ⟨m', req, tok, enf⟩ :: ρ.redemptions })
    | .challenge r s mt => fun ρ => do
      let ((resp, mod'), auth') ←
        ProbOracleComp.sample (cfg.runModW (.challenge r s mt) ρ.mod ρ.auth)
      pure (resp, { ρ with mod := mod', auth := auth' })
    | .spend origin p spendCtx pres immediate => fun ρ =>
      if cfg.SpendPreOkW origin p then do
        let (ok, a₁) ← ProbOracleComp.sample
          (Auth.verifyOracle cfg.auth (cfg.deploy.keyOf origin) (.spend p) spendCtx ρ.auth)
        if ok then
          let m' := p.moderator
          let chal := cfg.spendChal origin p spendCtx
          let ores ← ProbOracleComp.query (spec := MultiCredSpecW w K M)
            (.inst m' (.spend (cfg.credCtx m') chal p.spend.val pres))
          match ores with
          | none => pure (none, { ρ with auth := a₁ })
          | some (nf, h) => do
            let (rt, a₂) ← ProbOracleComp.sample
              (Auth.issueOracle cfg.auth (cfg.deploy.keyOf origin)
                (.receipt ⟨p, spendCtx, nf⟩) a₁)
            let rcpt : ReceiptW K M := ⟨⟨p, spendCtx, nf⟩, rt⟩
            let pr : PresentationW K M := ⟨origin, rcpt⟩
            let e : PresEntryW K M := ⟨pr, h, pres⟩
            let ρ₁ : ActSimStateW K N M := { ρ with
              mod := cfg.deploy.presentW ρ.mod pr false
              auth := a₂
              presTable := ρ.presTable ++ [e] }
            if immediate then do
              let (ou, ρ₂) ← cfg.actApplyUpdateW e (cfg.deploy.defaultRefundW p) false ρ₁
              pure (some (rcpt, ou.map Prod.snd), ρ₂)
            else pure (some (rcpt, none), ρ₁)
        else pure (none, { ρ with auth := a₁ })
      else pure (none, ρ)
    | .deliver r x => fun ρ => do
      let ((resp, mod'), auth') ←
        ProbOracleComp.sample (cfg.runModW (.deliver r x) ρ.mod ρ.auth)
      pure (resp, { ρ with mod := mod', auth := auth' })
    | .authorize r x amt => fun ρ => do
      let ((resp, mod'), auth') ←
        ProbOracleComp.sample (cfg.runModW (.authorize r x amt) ρ.mod ρ.auth)
      pure (resp, { ρ with mod := mod', auth := auth' })
    | .finalize x refund => fun ρ =>
      match findPresInW ρ.presTable x, refund with
      | none, _ => pure (none, ρ)
      | some e, none =>
        cfg.actApplyUpdateW e (cfg.deploy.defaultRefundW x.spent.params) false ρ
      | some e, some (amt, t) =>
        if Moderation.Deployment.CapOkW w amt x.spent.params then do
          let (ok, a₁) ← ProbOracleComp.sample
            (Auth.verifyOracle cfg.auth (cfg.deploy.keyOf e.presentation.origin)
              (.refund amt x) t ρ.auth)
          if ok then cfg.actApplyUpdateW e amt true { ρ with auth := a₁ }
          else pure (none, { ρ with auth := a₁ })
        else pure (none, ρ)
    | .corruptRP r => fun ρ => do
      let ((k, mod'), auth') ←
        ProbOracleComp.sample (cfg.runModW (.corrupt r) ρ.mod ρ.auth)
      pure (k, { ρ with
        mod := mod', auth := auth', directCorruptRPs := insert r ρ.directCorruptRPs })
    | .forge r v => fun ρ => do
      let ((resp, mod'), auth') ←
        ProbOracleComp.sample (cfg.runModW (.forge r v) ρ.mod ρ.auth)
      pure (resp, { ρ with mod := mod', auth := auth' })
    | .corruptModerator m' => fun ρ => do
      let sk ← ProbOracleComp.query (spec := MultiCredSpecW w K M) (.corrupt m')
      let ((ks, mod'), auth') ← ProbOracleComp.sample
        (((corruptRPListW cfg.deploy (cfg.rpsOf m') ρ.mod).runState
          (Auth.oracle cfg.auth)).run ρ.auth)
      pure ((sk, ks), { ρ with mod := mod', auth := auth' })
  out _ _ := (m, cfg.credCtx m)

/-- Multi-Moderator Credential adversary extracted from `A` for Moderator `m` in `jointGameW`. -/
def actMultiAdvW {β : Type} (cfg : ConfigW w K N M) (m : Fin M) (A : AdversaryW K N M β) :
    Credential.MultiConsAdversary w K.cred M :=
  fun pp => (cfg.actMultiRedW pp m).adv A

/-- Single-Moderator Credential conservation adversary extracted from `A` at Moderator `m`. -/
def actAdvW {β : Type} (cfg : ConfigW w K N M) (m : Fin M) (A : AdversaryW K N M β) :
    Credential.ConsAdversary w K.cred :=
  Credential.multiConsReduction cfg.act M m (cfg.actMultiAdvW m A)

/-- `cfg.actAdvW m A` makes at most `2 * q` Credential oracle queries. -/
theorem isQueryBounded_actAdvW {β : Type} (cfg : ConfigW w K N M) (m : Fin M)
    {A : AdversaryW K N M β} {q : ℕ} (hA : ∀ pub, (A pub).IsQueryBounded q)
    (pp : K.cred.PP) (pk : K.cred.PK) :
    (cfg.actAdvW m A pp pk).IsQueryBounded (2 * q) := by
  have h1 : ∀ qry ρ, ((cfg.actMultiRedW (β := β) pp m).handler qry ρ).IsQueryBounded 2 := by
    intro qry ρ
    cases qry with
    | redeemIssue m' req tok =>
      simp only [actMultiRedW]
      cases cfg.ihat.scheme.verifyRedeem _ tok with
      | none => exact .pure _ 2
      | some enf =>
        dsimp only; split_ifs
        · exact .pure _ 2
        · exact (qb_query_bindW (k := 0) _ fun o => by cases o <;> exact .pure _ 0).mono (by omega)
    | spend origin p spendCtx pres immediate =>
      simp only [actMultiRedW]
      by_cases hpre : cfg.SpendPreOkW origin p
      · simp only [ite_eq_left hpre]
        refine qb_sample_bindW _ fun ⟨ok, _⟩ => ?_
        cases ok with
        | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact .pure _ 2
        | true =>
          simp only [↓reduceIte]
          refine (qb_query_bindW (k := 1) _ fun ores => ?_).mono (by omega)
          cases ores with
          | none => exact .pure _ 1
          | some _ =>
            refine qb_sample_bindW _ fun _ => ?_
            cases immediate with
            | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact .pure _ 1
            | true =>
              simp only [↓reduceIte]
              exact ((cfg.isQueryBounded_actApplyUpdateW _ _ _ _).bind fun _ =>
                .pure _ 0).mono (by omega)
      · simp only [ite_eq_right hpre]; exact .pure _ 2
    | finalize x refund =>
      simp only [actMultiRedW]
      cases findPresInW ρ.presTable x with
      | none => exact .pure _ 2
      | some e =>
        cases refund with
        | none => exact (cfg.isQueryBounded_actApplyUpdateW _ _ _ _).mono (by omega)
        | some rt =>
          dsimp only; split_ifs
          · refine qb_sample_bindW _ fun ⟨ok, _⟩ => ?_
            cases ok with
            | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact .pure _ 2
            | true =>
              simp only [↓reduceIte]
              exact (cfg.isQueryBounded_actApplyUpdateW _ _ _ _).mono (by omega)
          · exact .pure _ 2
    | corruptModerator m' =>
      exact (qb_query_bindW (k := 0) _ fun _ => qb_sample_bindW _ fun _ => .pure _ 0).mono
        (by omega)
    | endorse | challenge | deliver | authorize | corruptRP | forge =>
      exact qb_sample_bindW _ fun _ => .pure _ 2
  have hmulti : ∀ mpks, (cfg.actMultiAdvW m A pp mpks).IsQueryBounded (2 * q) :=
    Credential.Reduction.isQueryBounded_adv (cfg.actMultiRedW pp m) h1 hA
  exact Credential.isQueryBounded_multiConsReduction cfg.act M m
    (fun pp' mpks' => Credential.Reduction.isQueryBounded_adv (cfg.actMultiRedW pp' m) h1 hA mpks')
    pp pk

omit [DecidableEq K.endorse.Nullifier] [DecidableEq K.KeyIdx] in
private theorem applyCredUpdateW_actPP {cfg : ConfigW w K N M} (e : PresEntryW K M) (amt : U32)
    (byRP : Bool) {st : JointStateW K N M} {z : Option (U32 × K.cred.Upd) × JointStateW K N M}
    (hz : z ∈ (ProbComp.eval (cfg.applyCredUpdateW e amt byRP st)).support) :
    z.2.actPP = st.actPP := by
  unfold ConfigW.applyCredUpdateW at hz
  cases hfc : findCachedInW st.updCache e.presentation amt with
  | some _ => simp only [hfc] at hz; supp_cases hz; rfl
  | none =>
    simp only [hfc] at hz
    split_ifs at hz
    · supp_cases hz; rfl
    · supp_cases hz with ⟨ou, -, hz⟩
      cases ou <;> (supp_cases hz; rfl)

private theorem jointOracleW_actPP {cfg : ConfigW w K N M} (q : QueryW K N M)
    {st : JointStateW K N M} {z : q.Reply × JointStateW K N M}
    (hz : z ∈ (ProbComp.eval (cfg.jointOracleW q st)).support) : z.2.actPP = st.actPP := by
  cases q with
  | endorse | challenge | deliver | authorize | corruptRP | forge | corruptModerator =>
    simp only [ConfigW.jointOracleW] at hz
    supp_cases hz with ⟨_, -, rfl⟩; rfl
  | redeemIssue m' req tok =>
    simp only [ConfigW.jointOracleW] at hz
    cases hv : cfg.ihat.scheme.verifyRedeem
        (cfg.bind.params (cfg.policy m' st.anchorPKs) (m', req)) tok with
    | none => simp only [hv] at hz; supp_cases hz; rfl
    | some enf =>
      simp only [hv] at hz
      by_cases hsp : enf ∈ (st.endLedger m').spent
      · simp only [ite_eq_left hsp] at hz; supp_cases hz; rfl
      · simp only [ite_eq_right hsp] at hz
        supp_cases hz with ⟨⟨o, _⟩, -, hz⟩
        cases o <;> (supp_cases hz; rfl)
  | spend origin p spendCtx pres immediate =>
    simp only [ConfigW.jointOracleW] at hz
    by_cases hpre : cfg.SpendPreOkW origin p
    · simp only [ite_eq_left hpre] at hz
      supp_cases hz with ⟨⟨ok, _⟩, -, hz⟩
      cases ok with
      | false => simp only [Bool.false_eq_true, ↓reduceIte] at hz; supp_cases hz; rfl
      | true =>
        simp only [↓reduceIte] at hz
        supp_cases hz with ⟨⟨ores, _⟩, -, hz⟩
        cases ores with
        | none => supp_cases hz; rfl
        | some _ =>
          supp_cases hz with ⟨_, -, hz⟩
          cases immediate with
          | false => simp only [Bool.false_eq_true, ↓reduceIte] at hz; supp_cases hz; rfl
          | true =>
            simp only [↓reduceIte] at hz
            supp_cases hz with ⟨⟨_, st₂⟩, hup, rfl⟩
            exact applyCredUpdateW_actPP _ _ _ hup
    · simp only [ite_eq_right hpre] at hz; supp_cases hz; rfl
  | finalize x refund =>
    simp only [ConfigW.jointOracleW] at hz
    cases hfp : findPresInW st.presTable x with
    | none => simp only [hfp] at hz; supp_cases hz; rfl
    | some e =>
      cases refund with
      | none => simp only [hfp] at hz; exact applyCredUpdateW_actPP _ _ _ hz
      | some rt =>
        simp only [hfp] at hz
        by_cases hcap : Moderation.Deployment.CapOkW w rt.1 x.spent.params
        · simp only [ite_eq_left hcap] at hz
          supp_cases hz with ⟨⟨ok, a₁⟩, -, hz⟩
          cases ok with
          | false => simp only [Bool.false_eq_true, ↓reduceIte] at hz; supp_cases hz; rfl
          | true =>
            simp only [↓reduceIte] at hz
            exact applyCredUpdateW_actPP (st := { st with auth := a₁ }) _ _ _ hz
        · simp only [ite_eq_right hcap] at hz; supp_cases hz; rfl

private theorem law_jointAtW_map_splitActW {β : Type} (cfg : ConfigW w K N M) (pp : K.cred.PP)
    (hone : cfg.deploy.fixes.oneUpdate = true) (m : Fin M) (A : AdversaryW K N M β) :
    ((cfg.jointGameAtW pp fun _ _ => false).law A).map (Prod.map id splitActW) =
      (((cfg.actMultiRedW pp m).game
        (Credential.multiGame M (Credential.consGame cfg.act pp) (·.sk))).law A) := by
  refine OracleGame.law_map_of_represent_of_invariant _ _ splitActW
    (fun st => JInvW cfg st ∧ st.actPP = pp) ?_ ?_ ?_ A
  · simp only [jointGameAtW, jointInitAtW, Credential.Reduction.game, actMultiRedW,
      ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind, PMF.pure_map, PMF.bind_bind,
      PMF.pure_bind]
    rw [PMF.bind_comm]
    rfl
  · intro ps hps
    have hpp : ps.2.actPP = pp := by
      simp only [jointGameAtW, jointInitAtW, ProbComp.eval_bind, ProbComp.eval_pure,
        PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hps
      obtain ⟨_, -, _, -, _, -, rfl⟩ := hps; rfl
    exact ⟨jinvW_init cfg pp hps, hpp⟩
  · intro q st ⟨hinv, hpp⟩
    refine ⟨?_, fun z hz => ⟨jinvW_step q hinv hz, (jointOracleW_actPP q hz).trans hpp⟩⟩
    rw [red_oracleLaw_eqW]
    cases q with
    | endorse _ | challenge _ _ _ | deliver _ _ | authorize _ _ _ | corruptRP _ | forge _ _ =>
      simp only [OracleGame.oracleLaw, jointGameAtW, jointOracleW, actMultiRedW,
        runState_sample_bind_eqW, runState_pure_eqW, map_bind, map_pure, ProbComp.eval_bind,
        ProbComp.eval_pure, PMF.map_bind, PMF.pure_map, splitActW]
      rfl
    | redeemIssue m' req tok =>
      simp only [OracleGame.oracleLaw, jointGameAtW, jointOracleW, actMultiRedW, splitActW,
        show st.anchorPKs = fun k => (st.anchorKeys k).pk from rfl, hpp]
      cases cfg.ihat.scheme.verifyRedeem _ tok with
      | none => simp [PMF.pure_map, splitActW]
      | some enf =>
        dsimp only
        by_cases hmem : enf ∈ (st.endLedger m').spent
        · simp [ite_eq_left hmem, PMF.pure_map, splitActW]
        · simp only [ite_eq_right hmem, runState_query_bind_eqW, Credential.multiGame,
            Credential.consGame, bind_assoc, pure_bind, map_bind, ProbComp.eval_bind,
            PMF.map_bind]
          refine congrArg _ (funext fun ⟨o, mst'⟩ => ?_)
          cases o <;> simp [PMF.pure_map, splitActW]
    | spend origin p spendCtx pres immediate =>
      simp only [OracleGame.oracleLaw, jointGameAtW, jointOracleW, actMultiRedW, splitActW, hpp]
      by_cases hpre : cfg.SpendPreOkW origin p
      · simp only [ite_eq_left hpre, runState_sample_bind_eqW, map_bind, ProbComp.eval_bind,
          PMF.map_bind]
        refine congrArg _ (funext fun ⟨ok, a₁⟩ => ?_)
        cases ok with
        | false => simp [PMF.pure_map, splitActW]
        | true =>
          simp only [↓reduceIte, runState_query_bind_eqW, Credential.multiGame, Credential.consGame,
            Credential.modOracle]
          cases cfg.act.verify pp (st.cred.inst p.moderator).sk (cfg.credCtx p.moderator)
              (cfg.spendChal origin p spendCtx) pres with
          | none => simp [PMF.pure_map, splitActW]
          | some ns =>
            obtain ⟨nf, s'⟩ := ns
            dsimp only
            by_cases hc : s' = p.spend.val ∧
                (cfg.credCtx p.moderator, nf) ∉ (st.cred.inst p.moderator).ledger.seen
            · simp only [ite_eq_left hc, pure_bind, runState_sample_bind_eqW, map_bind,
                ProbComp.eval_bind, PMF.map_bind]
              refine congrArg _ (funext fun ⟨rt, a₂⟩ => ?_)
              cases immediate with
              | false => simp [PMF.pure_map, splitActW]
              | true =>
                simp only [↓reduceIte, ProbOracleComp.runState_bind, StateT.run_bind,
                  runState_pure_eqW, map_bind, map_pure, ProbComp.eval_bind, ProbComp.eval_pure,
                  PMF.map_bind, PMF.pure_map]
                let h := (st.cred.inst p.moderator).ledger.pending.length
                let mst₁ : Credential.ModState K.cred :=
                  { st.cred.inst p.moderator with
                    ledger := (st.cred.inst p.moderator).ledger.accept
                      (cfg.credCtx p.moderator) nf p.spend.val pres }
                let st₁ : JointStateW K N M :=
                  { st with
                    actPP := pp
                    cred := { st.cred with inst := Function.update st.cred.inst p.moderator mst₁ }
                    mod := cfg.deploy.presentW st.mod ⟨origin, ⟨⟨p, spendCtx, nf⟩, rt⟩⟩ false
                    auth := a₂
                    presTable := st.presTable ++ [⟨⟨origin, ⟨⟨p, spendCtx, nf⟩, rt⟩⟩, h, pres⟩] }
                have hu := map_actApplyUpdateW cfg pp hone
                  ⟨⟨origin, ⟨⟨p, spendCtx, nf⟩, rt⟩⟩, h, pres⟩ (cfg.deploy.defaultRefundW p) false
                  st₁ rfl (fun _ => by simp [st₁, mst₁, h, Credential.Ledger.accept])
                have h1 := congrArg (fun μ => μ.map fun z =>
                  (some ((⟨⟨p, spendCtx, nf⟩, rt⟩ : ReceiptW K M), z.1.map Prod.snd), z.2)) hu
                simp only [ProbComp.eval_map, pmf_map_eq_bindW, PMF.bind_bind,
                  PMF.pure_bind] at h1
                exact h1
            · simp [ite_eq_right hc, PMF.pure_map, splitActW]
      · simp [ite_eq_right hpre, PMF.pure_map, splitActW]
    | finalize x refund =>
      simp only [OracleGame.oracleLaw, jointGameAtW, jointOracleW, actMultiRedW, splitActW]
      cases hfp : findPresInW st.presTable x with
      | none => simp [PMF.pure_map, splitActW]
      | some e =>
        have he : e ∈ st.presTable := List.mem_of_find?_eq_some hfp
        cases refund with
        | none =>
          exact map_actApplyUpdateW cfg pp hone e (cfg.deploy.defaultRefundW x.spent.params)
            false st hpp (hinv.spend.pending_of_no_update e he)
        | some rt =>
          dsimp only; split_ifs
          · simp only [runState_sample_bind_eqW, map_bind, ProbComp.eval_bind, PMF.map_bind]
            refine congrArg _ (funext fun ⟨ok, a₁⟩ => ?_)
            cases ok with
            | false => simp [PMF.pure_map, splitActW]
            | true =>
              simp only [↓reduceIte]
              exact map_actApplyUpdateW cfg pp hone e rt.1 true { st with auth := a₁ } hpp
                (hinv.spend.pending_of_no_update e he)
          · simp [PMF.pure_map, splitActW]
    | corruptModerator m' =>
      simp only [OracleGame.oracleLaw, jointGameAtW, jointOracleW, actMultiRedW,
        runState_query_bind_eqW, Credential.multiGame, Credential.consGame,
        runState_sample_bind_eqW, runState_pure_eqW, pure_bind, map_bind, map_pure,
        ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind, PMF.pure_map, splitActW]
      rfl

/-- Credential conservation failure at Moderator `m` in `jointGameW` (under `FIX_ONE_UPDATE`) is
bounded by `Credential.actConservationAdv (cfg.actAdvW m A)`. -/
theorem pr_actBadW_le_consAdv {β : Type} (cfg : ConfigW w K N M)
    (hone : cfg.deploy.fixes.oneUpdate = true) (m : Fin M) (A : AdversaryW K N M β) :
    Pr[cfg.jointExpW (fun _ st =>
      decide (m ∉ st.cred.corrupted ∧ ¬(st.cred.inst m).ledger.Conserved (cfg.credCtx m))) A] ≤
      Credential.actConservationAdv cfg.act (cfg.actAdvW m A) := by
  rw [jointExpW, run_jointGameW_eq_bind]
  refine pr_le_of_eval_le ?_
  simp only [Credential.consExperiment, ProbComp.eval_bind,
    PMF.bind_apply]
  refine tsum_le_tsum fun pp => mul_le_mul_of_nonneg_left ?_ zero_le
  have hlaw := law_jointAtW_map_splitActW cfg pp hone m A
  have hstep1 : ProbComp.eval ((cfg.jointGameAtW pp fun _ st =>
        decide (m ∉ st.cred.corrupted ∧ ¬(st.cred.inst m).ledger.Conserved (cfg.credCtx m))).run A)
        true =
      ProbComp.eval (((Credential.multiGame M (Credential.consGame cfg.act pp) (·.sk)).withFinish
        fun out st => decide (m ∉ st.corrupted) &&
          (Credential.consGame cfg.act pp).finish out.2 (st.inst m)).run
        (cfg.actMultiAdvW m A pp)) true := by
    rw [actMultiAdvW, ← Credential.Reduction.run_game, OracleGame.eval_run, OracleGame.eval_run]
    have hlaw' : ((cfg.jointGameAtW pp fun _ st =>
        decide (m ∉ st.cred.corrupted ∧
          ¬(st.cred.inst m).ledger.Conserved (cfg.credCtx m))).law A).map
          (Prod.map id splitActW) =
        (((cfg.actMultiRedW pp m).game
          ((Credential.multiGame M (Credential.consGame cfg.act pp) (·.sk)).withFinish
            fun out st => decide (m ∉ st.corrupted) &&
              (Credential.consGame cfg.act pp).finish out.2 (st.inst m))).law A) := hlaw
    rw [← hlaw', PMF.map_comp]
    refine congrArg (fun p : PMF Bool => p true) (congrArg (fun f => PMF.map f _) ?_)
    funext ⟨out, st⟩
    simp only [Function.comp_apply, Prod.map, id_eq, jointGameAtW, Credential.Reduction.game,
      actMultiRedW, Credential.consGame, OracleGame.withFinish, splitActW, Bool.decide_and,
      decide_not]
    rfl
  rw [hstep1]
  have hout : ∀ z ∈ ((Credential.multiGame M (Credential.consGame cfg.act pp) (·.sk)).law
      (cfg.actMultiAdvW m A pp)).support, z.1.1 = m := by
    intro z hz
    simp only [OracleGame.law, actMultiAdvW, Credential.Reduction.adv,
      ProbOracleComp.runWith_bind, ProbOracleComp.runWith_pure, PMF.mem_support_bind_iff,
      PMF.mem_support_pure_iff] at hz
    obtain ⟨_, -, _, -, _, -, rfl⟩ := hz
    rfl
  refine le_trans ?_ (eval_run_multiGame_at_le M (Credential.consGame cfg.act pp) (·.sk) m
    (cfg.actMultiAdvW m A pp))
  exact OracleGame.eval_run_true_le_of_imp
    (Credential.multiGame M (Credential.consGame cfg.act pp) (·.sk))
    (fun out st => decide (m ∉ st.corrupted) &&
      (Credential.consGame cfg.act pp).finish out.2 (st.inst m))
    (fun out st => decide (m ∉ st.corrupted) &&
      (Credential.consGame cfg.act pp).finish out.2 (st.inst m))
    (cfg.actMultiAdvW m A pp) fun _ _ h => h

end ActRedW

/-! #### Reduction 3: Authenticator (`AuthScheme` over `MsgW`) -/

/-- Internal state of the authenticator reduction for `jointGameW`. -/
structure AuthSimStateW (K : Carriers) (N M : ℕ) where
  /-- Locally sampled honest Anchor key pairs. -/
  anchorKeys : Fin N → IHAT.KeyPair K.endorse.PK K.endorse.SK
  /-- Locally maintained Endorsement grant log. -/
  omuf : IHAT.OmufState (ihatTypes K.endorse) N
  /-- Per-Moderator Endorsement replay ledger. -/
  endLedger : Fin M → Endorsement.Ledger (ihatTypes K.endorse)
  /-- Accepted Endorsement redemptions. -/
  redemptions : List (Redemption K M)
  /-- Locally sampled Credential public parameters. -/
  actPP : K.cred.PP
  /-- Locally simulated Credential state. -/
  cred : Credential.MultiState M (Credential.ModState K.cred)
  /-- Locally maintained parameterized-width Moderation memory. -/
  mod : ModMemW K M
  /-- Presentation-to-handle table. -/
  presTable : List (PresEntryW K M)
  /-- Cached Credential updates. -/
  updCache : List (UpdateW K M × K.cred.Upd)
  /-- Directly corrupted Relying Parties. -/
  directCorruptRPs : Finset K.RP

/-- Project `JointStateW` into `(AuthSimStateW, AuthStateW)`. -/
def splitAuthW {K : Carriers} {N M : ℕ} (st : JointStateW K N M) :
    AuthSimStateW K N M × AuthStateW K M :=
  (⟨st.anchorKeys, st.omuf, st.endLedger, st.redemptions, st.actPP, st.cred, st.mod,
    st.presTable, st.updCache, st.directCorruptRPs⟩, st.auth)

section AuthRedW

variable {w : ℕ} {K : Carriers} {N M : ℕ} [DecidableEq K.endorse.PK] [DecidableEq K.cred.Ctx]
  [DecidableEq K.cred.Nf] [DecidableEq K.RP] [DecidableEq K.Tag]

/-- Local update step inside `authRedW`. -/
def authApplyUpdateW (cfg : ConfigW w K N M) (e : PresEntryW K M) (amt : U32) (byRP : Bool)
    (ρ : AuthSimStateW K N M) : ProbComp (Option (U32 × K.cred.Upd) × AuthSimStateW K N M) :=
  let pr := e.presentation
  match findCachedInW ρ.updCache pr amt with
  | some upd => pure (some (amt, upd), ρ)
  | none =>
    if cfg.deploy.fixes.oneUpdate = true ∧ hasUpdateInW ρ.mod pr = true then
      pure (none, ρ)
    else
      let m := pr.receipt.spent.params.moderator
      let mst := ρ.cred.inst m
      do
        match ← cfg.act.update ρ.actPP mst.sk (cfg.credCtx m) e.pres amt.val with
        | none => pure (none, ρ)
        | some upd =>
          let u : UpdateW K M := ⟨pr, amt, byRP⟩
          let mst' : Credential.ModState K.cred :=
            { mst with ledger := mst.ledger.refund e.handle (cfg.credCtx m) amt.val }
          pure (some (amt, upd), { ρ with
            cred := { ρ.cred with inst := Function.update ρ.cred.inst m mst' }
            mod := ρ.mod.addUpdate u
            updCache := ρ.updCache ++ [(u, upd)] })

private theorem map_authApplyUpdateW (cfg : ConfigW w K N M) (e : PresEntryW K M) (amt : U32)
    (byRP : Bool) (st : JointStateW K N M) :
    (ProbComp.eval (cfg.applyCredUpdateW e amt byRP st)).map (Prod.map id splitAuthW) =
      (ProbComp.eval (cfg.authApplyUpdateW e amt byRP (splitAuthW st).1)).map
        fun z => (z.1, z.2, (splitAuthW st).2) := by
  simp only [applyCredUpdateW, authApplyUpdateW, splitAuthW]
  cases findCachedInW st.updCache e.presentation amt with
  | some _ => simp [ProbComp.eval_pure, PMF.pure_map, splitAuthW]
  | none =>
    dsimp only
    by_cases h1 : cfg.deploy.fixes.oneUpdate = true ∧ hasUpdateInW st.mod e.presentation = true
    · simp [h1, ProbComp.eval_pure, PMF.pure_map, splitAuthW]
    · simp only [h1, ↓reduceIte, ProbComp.eval_bind, PMF.map_bind]
      refine congrArg _ (funext fun o => ?_)
      cases o <;> simp [ProbComp.eval_pure, PMF.pure_map, splitAuthW]

variable [DecidableEq K.endorse.Nullifier]

/-- Explicit stateful reduction from `jointGameW` to `Auth.game cfg.auth`. -/
def authRedW {β : Type} (cfg : ConfigW w K N M) :
    Credential.Reduction (SpecW K N M) (AuthSpecW K M) (AuthSimStateW K N M)
      (Pub K N M) K.AuthPub β Unit where
  init apub := do
    let pp ← cfg.act.setup
    let akeys ← OracleComp.replicateFin N cfg.ihat.scheme.keyGen
    let (mpks, cred) ← (Credential.multiGame M (Credential.consGame cfg.act pp) (·.sk)).init
    pure (⟨fun k => (akeys k).pk, pp, mpks, apub⟩,
      ⟨akeys, ⟨[]⟩, fun _ => ⟨[], []⟩, [], pp, cred, Moderation.StateW.init, [], [], ∅⟩)
  handler
    | .endorse q => fun ρ => do
      let (resp, omuf') ←
        ProbOracleComp.sample (IHAT.omufOracle cfg.ihat.scheme ρ.anchorKeys q ρ.omuf)
      pure (resp, { ρ with omuf := omuf' })
    | .redeemIssue m' req tok => fun ρ =>
      let pol := cfg.policy m' (fun k => (ρ.anchorKeys k).pk)
      match cfg.ihat.scheme.verifyRedeem (cfg.bind.params pol (m', req)) tok with
      | none => pure (none, ρ)
      | some enf =>
        if enf ∈ (ρ.endLedger m').spent then pure (none, ρ)
        else do
          let (oresp, mst') ← ProbOracleComp.sample
            (Credential.modOracle cfg.act ρ.actPP (.issue (cfg.credCtx m') (cfg.initBal m') req)
              (ρ.cred.inst m'))
          let cred' := { ρ.cred with inst := Function.update ρ.cred.inst m' mst' }
          match oresp with
          | none => pure (none, { ρ with cred := cred' })
          | some resp =>
            let r : IHAT.OmufRedemption (ihatTypes K.endorse) :=
              ⟨tok, (cfg.bind.bind (m', req)).2⟩
            let el := ρ.endLedger m'
            pure (some resp, { ρ with
              endLedger := Function.update ρ.endLedger m' ⟨r :: el.accepted, enf :: el.spent⟩
              redemptions := ⟨m', req, tok, enf⟩ :: ρ.redemptions
              cred := cred' })
    | .challenge r s mt => fun ρ => do
      let (resp, mod') ← (Moderation.handlerW cfg.deploy w (.challenge r s mt)).run ρ.mod
      pure (resp, { ρ with mod := mod' })
    | .spend origin p spendCtx pres immediate => fun ρ =>
      if cfg.SpendPreOkW origin p then do
        let ok ← Moderation.verifyW (cfg.deploy.keyOf origin) (.spend p) spendCtx
        if ok then
          let m' := p.moderator
          let chal := cfg.spendChal origin p spendCtx
          let (ores, mst₁) ← ProbOracleComp.sample
            (Credential.modOracle cfg.act ρ.actPP (.spend (cfg.credCtx m') chal p.spend.val pres)
              (ρ.cred.inst m'))
          let cred₁ := { ρ.cred with inst := Function.update ρ.cred.inst m' mst₁ }
          match ores with
          | none => pure (none, { ρ with cred := cred₁ })
          | some (nf, h) => do
            let rt ← Moderation.issueW (cfg.deploy.keyOf origin) (.receipt ⟨p, spendCtx, nf⟩)
            let rcpt : ReceiptW K M := ⟨⟨p, spendCtx, nf⟩, rt⟩
            let pr : PresentationW K M := ⟨origin, rcpt⟩
            let e : PresEntryW K M := ⟨pr, h, pres⟩
            let ρ₁ : AuthSimStateW K N M := { ρ with
              cred := cred₁
              mod := cfg.deploy.presentW ρ.mod pr false
              presTable := ρ.presTable ++ [e] }
            if immediate then do
              let (ou, ρ₂) ← ProbOracleComp.sample
                (cfg.authApplyUpdateW e (cfg.deploy.defaultRefundW p) false ρ₁)
              pure (some (rcpt, ou.map Prod.snd), ρ₂)
            else pure (some (rcpt, none), ρ₁)
        else pure (none, ρ)
      else pure (none, ρ)
    | .deliver r x => fun ρ => do
      let (resp, mod') ← (Moderation.handlerW cfg.deploy w (.deliver r x)).run ρ.mod
      pure (resp, { ρ with mod := mod' })
    | .authorize r x amt => fun ρ => do
      let (resp, mod') ← (Moderation.handlerW cfg.deploy w (.authorize r x amt)).run ρ.mod
      pure (resp, { ρ with mod := mod' })
    | .finalize x refund => fun ρ =>
      match findPresInW ρ.presTable x, refund with
      | none, _ => pure (none, ρ)
      | some e, none =>
        ProbOracleComp.sample (cfg.authApplyUpdateW e (cfg.deploy.defaultRefundW x.spent.params)
          false ρ)
      | some e, some (amt, t) =>
        if Moderation.Deployment.CapOkW w amt x.spent.params then do
          let ok ← Moderation.verifyW (cfg.deploy.keyOf e.presentation.origin) (.refund amt x) t
          if ok then ProbOracleComp.sample (cfg.authApplyUpdateW e amt true ρ)
          else pure (none, ρ)
        else pure (none, ρ)
    | .corruptRP r => fun ρ => do
      let (k, mod') ← (Moderation.handlerW cfg.deploy w (.corrupt r)).run ρ.mod
      pure (k, { ρ with mod := mod', directCorruptRPs := insert r ρ.directCorruptRPs })
    | .forge r v => fun ρ => do
      let (resp, mod') ← (Moderation.handlerW cfg.deploy w (.forge r v)).run ρ.mod
      pure (resp, { ρ with mod := mod' })
    | .corruptModerator m' => fun ρ => do
      let sk := (ρ.cred.inst m').sk
      let (ks, mod') ← corruptRPListW cfg.deploy (cfg.rpsOf m') ρ.mod
      pure ((sk, ks), { ρ with
        cred := { ρ.cred with corrupted := insert m' ρ.cred.corrupted }, mod := mod' })
  out _ _ := ()

/-- Authenticator adversary extracted from `A` against `jointGameW`. -/
def authAdvW {β : Type} (cfg : ConfigW w K N M) (A : AdversaryW K N M β) :
    Auth.Adversary K.KeyIdx K.AuthKey K.AuthPub (MsgW K M) K.Tag Unit :=
  cfg.authRedW.adv A

/-- `cfg.authAdvW A` makes at most `max 2 cfg.maxRps * q` authenticator queries. -/
theorem isQueryBounded_authAdvW {β : Type} (cfg : ConfigW w K N M)
    {A : AdversaryW K N M β} {q : ℕ} (hA : ∀ pub, (A pub).IsQueryBounded q) (apub : K.AuthPub) :
    (cfg.authAdvW A apub).IsQueryBounded (max 2 cfg.maxRps * q) := by
  let B := max 2 cfg.maxRps
  have h2le : 2 ≤ B := le_max_left 2 cfg.maxRps
  have h1 : ∀ qry ρ, ((cfg.authRedW (β := β)).handler qry ρ).IsQueryBounded B := by
    intro qry ρ
    cases qry with
    | endorse => exact (qb_sample_bindW _ fun _ => .pure _ 0).mono (Nat.zero_le _)
    | redeemIssue m' req tok =>
      simp only [authRedW]
      cases cfg.ihat.scheme.verifyRedeem _ tok with
      | none => exact .pure _ B
      | some enf =>
        dsimp only; split_ifs
        · exact .pure _ B
        · exact (qb_sample_bindW _ fun ⟨o, _⟩ => by cases o <;> exact .pure _ 0).mono
            (Nat.zero_le _)
    | spend origin p spendCtx pres immediate =>
      simp only [authRedW]
      by_cases hpre : cfg.SpendPreOkW origin p
      · simp only [ite_eq_left hpre, Moderation.verifyW]
        refine (qb_query_bindW (k := 1) _ fun ok => ?_).mono h2le
        cases ok with
        | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact .pure _ 1
        | true =>
          simp only [↓reduceIte]
          refine qb_sample_bindW _ fun ⟨ores, _⟩ => ?_
          cases ores with
          | none => exact .pure _ 1
          | some _ =>
            simp only [Moderation.issueW]
            refine (qb_query_bindW (k := 0) _ fun _ => ?_).mono (by omega)
            cases immediate with
            | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact .pure _ 0
            | true => simp only [↓reduceIte]; exact qb_sample_bindW _ fun _ => .pure _ 0
      · simp only [ite_eq_right hpre]; exact .pure _ B
    | finalize x refund =>
      simp only [authRedW]
      cases findPresInW ρ.presTable x with
      | none => exact .pure _ B
      | some e =>
        cases refund with
        | none => exact (ProbOracleComp.IsQueryBounded.sample _).mono (Nat.zero_le _)
        | some rt =>
          dsimp only
          by_cases hcap : Moderation.Deployment.CapOkW w rt.1 x.spent.params
          · simp only [ite_eq_left hcap, Moderation.verifyW]
            refine (qb_query_bindW (k := 0) _ fun ok => ?_).mono (by omega)
            cases ok with
            | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact .pure _ 0
            | true => simp only [↓reduceIte]; exact ProbOracleComp.IsQueryBounded.sample _
          · simp only [ite_eq_right hcap]; exact .pure _ B
    | challenge r s mt =>
      simp only [authRedW, Moderation.handlerW, Moderation.issueW]
      exact (qb_query_bindW (k := 0) _ fun _ => .pure _ 0).mono (by omega)
    | deliver r x =>
      simp only [authRedW]
      have h : (Moderation.handlerW (K := K.AuthKey) cfg.deploy w
          (.deliver r x) ρ.mod).IsQueryBounded 1 := by
        simp only [Moderation.handlerW]
        split_ifs
        · simp only [Moderation.verifyW]
          exact qb_query_bindW (k := 0) _ fun ok => by cases ok <;> exact .pure _ 0
        · exact .pure _ 1
      exact (h.bind fun _ => .pure _ 0).mono (by omega)
    | authorize r x amt =>
      simp only [authRedW]
      have h : (Moderation.handlerW (K := K.AuthKey) cfg.deploy w
          (.authorize r x amt) ρ.mod).IsQueryBounded 1 := by
        simp only [Moderation.handlerW]
        split_ifs
        · simp only [Moderation.issueW]
          exact qb_query_bindW (k := 0) _ fun _ => .pure _ 0
        · exact .pure _ 1
      exact (h.bind fun _ => .pure _ 0).mono (by omega)
    | corruptRP r =>
      simp only [authRedW, Moderation.handlerW, Moderation.revealW]
      exact (qb_query_bindW (k := 0) _ fun _ => .pure _ 0).mono (by omega)
    | forge r v =>
      simp only [authRedW]
      have h : (Moderation.handlerW (K := K.AuthKey) cfg.deploy w
          (.forge r v) ρ.mod).IsQueryBounded 1 := by
        simp only [Moderation.handlerW]
        split_ifs
        · simp only [Moderation.issueW]
          exact qb_query_bindW (k := 0) _ fun _ => .pure _ 0
        · exact .pure _ 1
      exact (h.bind fun _ => .pure _ 0).mono (by omega)
    | corruptModerator m' =>
      have hrp := isQueryBounded_corruptRPListW cfg.deploy (cfg.rpsOf m') ρ.mod
      have hle : (cfg.rpsOf m').length ≤ B :=
        (cfg.length_rpsOf_le_maxRps m').trans (le_max_right _ _)
      exact (hrp.bind fun _ => .pure _ 0).mono (by omega)
  exact Credential.Reduction.isQueryBounded_adv cfg.authRedW h1 hA apub

variable [DecidableEq K.KeyIdx]

private theorem law_jointW_map_splitAuthW {β : Type} (cfg : ConfigW w K N M)
    (win : AuthStateW K M → Bool) (A : AdversaryW K N M β) :
    ((cfg.jointGameW fun _ _ => false).law A).map (Prod.map id splitAuthW) =
      ((cfg.authRedW.game (Auth.game cfg.auth fun _ a => win a)).law A) := by
  refine OracleGame.law_map_of_represent _ _ splitAuthW ?_ ?_ A
  · simp only [jointGameW, jointInitW, jointInitAtW, Credential.Reduction.game, authRedW, Auth.game,
      ProbComp.eval_map, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind, PMF.pure_map,
      PMF.bind_map, PMF.bind_bind, PMF.pure_bind, Function.comp_def]
    symm
    rw [PMF.bind_comm]
    refine congrArg _ (funext fun pp => ?_)
    rw [PMF.bind_comm]
    refine congrArg _ (funext fun akeys => ?_)
    rw [PMF.bind_comm]
    refine congrArg _ (funext fun mc => congrArg _ (funext fun ak => ?_))
    rfl
  · intro q st
    rw [red_oracleLaw_eqW]
    cases q with
    | endorse q =>
      simp only [OracleGame.oracleLaw, jointGameW, jointOracleW, authRedW,
        runState_sample_bind_eqW, runState_pure_eqW, map_bind, map_pure, ProbComp.eval_bind,
        ProbComp.eval_pure, PMF.map_bind, PMF.pure_map, splitAuthW]
      rfl
    | redeemIssue m' req tok =>
      simp only [OracleGame.oracleLaw, jointGameW, jointOracleW, authRedW, splitAuthW,
        show st.anchorPKs = fun k => (st.anchorKeys k).pk from rfl]
      cases cfg.ihat.scheme.verifyRedeem _ tok with
      | none => simp [PMF.pure_map, splitAuthW]
      | some enf =>
        dsimp only
        by_cases hmem : enf ∈ (st.endLedger m').spent
        · simp [ite_eq_left hmem, PMF.pure_map, splitAuthW]
        · simp only [ite_eq_right hmem, runState_sample_bind_eqW, map_bind, ProbComp.eval_bind,
            PMF.map_bind]
          refine congrArg _ (funext fun ⟨o, _⟩ => ?_)
          cases o <;> simp [PMF.pure_map, splitAuthW]
    | challenge r s mt =>
      simp only [OracleGame.oracleLaw, jointGameW, jointOracleW, authRedW, runModW, Auth.game,
        ProbOracleComp.runState_bind, StateT.run_bind, runState_pure_eqW,
        map_bind, map_pure, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind, PMF.pure_map,
        splitAuthW]
      rfl
    | spend origin p spendCtx pres immediate =>
      simp only [OracleGame.oracleLaw, jointGameW, jointOracleW, authRedW, splitAuthW]
      by_cases hpre : cfg.SpendPreOkW origin p
      · simp only [ite_eq_left hpre, Moderation.verifyW, runState_query_bind_eqW, Auth.game,
          Auth.oracle, map_bind, ProbComp.eval_bind, PMF.map_bind]
        refine congrArg _ (funext fun ⟨ok, a₁⟩ => ?_)
        cases ok with
        | false => simp [PMF.pure_map, splitAuthW]
        | true =>
          simp only [↓reduceIte, runState_sample_bind_eqW, map_bind, ProbComp.eval_bind,
            PMF.map_bind]
          refine congrArg _ (funext fun ⟨ores, mst₁⟩ => ?_)
          cases ores with
          | none => simp [PMF.pure_map, splitAuthW]
          | some pnf =>
            simp only [Moderation.issueW, runState_query_bind_eqW, Auth.oracle,
              map_bind, ProbComp.eval_bind, PMF.map_bind]
            refine congrArg _ (funext fun ⟨rt, a₂⟩ => ?_)
            cases immediate with
            | false => simp [PMF.pure_map, splitAuthW]
            | true =>
              simp only [↓reduceIte, runState_sample_bind_eqW, runState_pure_eqW, map_bind,
                map_pure, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind, PMF.pure_map]
              let rcpt : ReceiptW K M := ⟨⟨p, spendCtx, pnf.1⟩, rt⟩
              have hm := map_authApplyUpdateW cfg ⟨⟨origin, rcpt⟩, pnf.2, pres⟩
                (cfg.deploy.defaultRefundW p) false
                { st with
                  cred := { st.cred with inst := Function.update st.cred.inst p.moderator mst₁ }
                  mod := cfg.deploy.presentW st.mod ⟨origin, rcpt⟩ false
                  auth := a₂
                  presTable := st.presTable ++ [⟨⟨origin, rcpt⟩, pnf.2, pres⟩] }
              have h1 := congrArg (PMF.map fun z => (some (rcpt, z.1.map Prod.snd), z.2)) hm
              simp only [pmf_map_eq_bindW, PMF.bind_bind, PMF.pure_bind] at h1
              exact h1
      · simp [ite_eq_right hpre, PMF.pure_map, splitAuthW]
    | deliver r x =>
      simp only [OracleGame.oracleLaw, jointGameW, jointOracleW, authRedW, runModW, Auth.game,
        ProbOracleComp.runState_bind, StateT.run_bind, runState_pure_eqW,
        map_bind, map_pure, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind, PMF.pure_map,
        splitAuthW]
      rfl
    | authorize r x amt =>
      simp only [OracleGame.oracleLaw, jointGameW, jointOracleW, authRedW, runModW, Auth.game,
        ProbOracleComp.runState_bind, StateT.run_bind, runState_pure_eqW,
        map_bind, map_pure, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind, PMF.pure_map,
        splitAuthW]
      rfl
    | finalize x refund =>
      simp only [OracleGame.oracleLaw, jointGameW, jointOracleW, authRedW, splitAuthW]
      cases findPresInW st.presTable x with
      | none => simp [PMF.pure_map, splitAuthW]
      | some e =>
        cases refund with
        | none =>
          rw [eval_map_runState_sampleW]
          exact map_authApplyUpdateW cfg e (cfg.deploy.defaultRefundW x.spent.params) false st
        | some rt =>
          dsimp only; split_ifs
          · simp only [Moderation.verifyW, runState_query_bind_eqW, Auth.game, Auth.oracle,
              map_bind, ProbComp.eval_bind, PMF.map_bind]
            refine congrArg _ (funext fun ⟨ok, a₁⟩ => ?_)
            cases ok with
            | false => simp [PMF.pure_map, splitAuthW]
            | true =>
              simp only [↓reduceIte, eval_map_runState_sampleW]
              exact map_authApplyUpdateW cfg e rt.1 true { st with auth := a₁ }
          · simp [PMF.pure_map, splitAuthW]
    | corruptRP r =>
      simp only [OracleGame.oracleLaw, jointGameW, jointOracleW, authRedW, runModW, Auth.game,
        ProbOracleComp.runState_bind, StateT.run_bind, runState_pure_eqW,
        map_bind, map_pure, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind, PMF.pure_map,
        splitAuthW]
      rfl
    | forge r v =>
      simp only [OracleGame.oracleLaw, jointGameW, jointOracleW, authRedW, runModW, Auth.game,
        ProbOracleComp.runState_bind, StateT.run_bind, runState_pure_eqW,
        map_bind, map_pure, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind, PMF.pure_map,
        splitAuthW]
      rfl
    | corruptModerator m' =>
      simp only [OracleGame.oracleLaw, jointGameW, jointOracleW, authRedW, Auth.game,
        ProbOracleComp.runState_bind, StateT.run_bind, runState_pure_eqW,
        map_bind, map_pure, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind, PMF.pure_map,
        splitAuthW]
      rfl

/-- Strong authenticator forgery probability in `jointGameW` equals `cfg.auth.ufAdv`.
-/
theorem pr_authForgedW_eq_ufAdv {β : Type} (cfg : ConfigW w K N M) (A : AdversaryW K N M β) :
    Pr[cfg.jointExpW (fun _ st => st.auth.forged) A] = cfg.auth.ufAdv (cfg.authAdvW A) := by
  have hlaw := law_jointW_map_splitAuthW cfg Auth.State.forged A
  have hev : ProbComp.eval (cfg.jointExpW (fun _ st => st.auth.forged) A) =
      ProbComp.eval ((Auth.game cfg.auth fun _ a => a.forged).run (cfg.authAdvW A)) := by
    rw [authAdvW, ← Credential.Reduction.run_game, jointExpW, OracleGame.eval_run,
      OracleGame.eval_run, ← hlaw, PMF.map_comp]
    rfl
  exact congrArg (fun p : PMF Bool => (p true).toReal) hev

/-- Existential authenticator forgery probability in `jointGameW` equals
`cfg.auth.eufAdv (cfg.authAdvW A)`. -/
theorem pr_authEufForgedW_eq_eufAdv {β : Type} (cfg : ConfigW w K N M) (A : AdversaryW K N M β) :
    Pr[cfg.jointExpW (fun _ st => st.auth.eufForged) A] = cfg.auth.eufAdv (cfg.authAdvW A) := by
  have hlaw := law_jointW_map_splitAuthW cfg Auth.State.eufForged A
  have hev : ProbComp.eval (cfg.jointExpW (fun _ st => st.auth.eufForged) A) =
      ProbComp.eval ((Auth.game cfg.auth fun _ a => a.eufForged).run (cfg.authAdvW A)) := by
    rw [authAdvW, ← Credential.Reduction.run_game, jointExpW, OracleGame.eval_run,
      OracleGame.eval_run, ← hlaw, PMF.map_comp]
    rfl
  exact congrArg (fun p : PMF Bool => (p true).toReal) hev

end AuthRedW

end ConfigW

/-! ### Headline composed parameterized-width security theorems (`1 ≤ w ≤ 64`, `U32`) -/

section WideSecurity

variable {w : ℕ} {K : Carriers} {N M : ℕ} {β : Type} [DecidableEq K.endorse.PK]
  [DecidableEq K.endorse.Nullifier] [DecidableEq K.cred.Ctx] [DecidableEq K.cred.Nf]
  [DecidableEq K.KeyIdx] [DecidableEq K.RP] [DecidableEq K.Tag]

private theorem pr_game_eq_zeroW {Q σ Pub' Out : Type} {spec : Q → Type}
    (G : OracleGame spec σ Pub' Out) (A : Pub' → ProbOracleComp spec Out)
    (h : ∀ z ∈ (G.law A).support, G.finish z.1 z.2 = false) : Pr[G.run A] = 0 := by
  rw [OracleGame.eval_run_true_eq_zero G A h, ENNReal.toReal_zero]

private theorem pr_game_le_oneW {Q σ Pub' Out : Type} {spec : Q → Type}
    (G : OracleGame spec σ Pub' Out) (f g : Out → σ → Bool)
    (A : Pub' → ProbOracleComp spec Out)
    (h : ∀ z ∈ (G.law A).support, f z.1 z.2 = true → g z.1 z.2 = true) :
    Pr[(G.withFinish f).run A] ≤ Pr[(G.withFinish g).run A] :=
  pr_le_of_eval_le (OracleGame.eval_run_true_le_of_imp G f g A h)

private theorem pr_game_le_twoW {Q σ Pub' Out : Type} {spec : Q → Type}
    (G : OracleGame spec σ Pub' Out) (f g₁ g₂ : Out → σ → Bool)
    (A : Pub' → ProbOracleComp spec Out)
    (h : ∀ z ∈ (G.law A).support, f z.1 z.2 = true →
      g₁ z.1 z.2 = true ∨ g₂ z.1 z.2 = true) :
    Pr[(G.withFinish f).run A] ≤ Pr[(G.withFinish g₁).run A] + Pr[(G.withFinish g₂).run A] := by
  have hsum := pr_le_sum_of_eval_le (Finset.univ : Finset Bool)
    (OracleGame.eval_run_true_le_sum Finset.univ G f (fun b => if b then g₁ else g₂) A
      fun z hz hf => by
        rcases h z hz hf with h1 | h2
        · exact ⟨true, Finset.mem_univ _, h1⟩
        · exact ⟨false, Finset.mem_univ _, h2⟩)
  simpa [Fintype.sum_bool] using hsum

private theorem pr_game_le_threeW {Q σ Pub' Out : Type} {spec : Q → Type}
    (G : OracleGame spec σ Pub' Out) (f g₁ g₂ g₃ : Out → σ → Bool)
    (A : Pub' → ProbOracleComp spec Out)
    (h : ∀ z ∈ (G.law A).support, f z.1 z.2 = true →
      g₁ z.1 z.2 = true ∨ g₂ z.1 z.2 = true ∨ g₃ z.1 z.2 = true) :
    Pr[(G.withFinish f).run A] ≤
      Pr[(G.withFinish g₁).run A] + Pr[(G.withFinish g₂).run A] +
        Pr[(G.withFinish g₃).run A] := by
  refine (pr_game_le_twoW G f (fun o s => g₁ o s || g₂ o s) g₃ A fun z hz hf => ?_).trans ?_
  · rcases h z hz hf with h1 | h2 | h3
    · exact Or.inl (by simp [h1])
    · exact Or.inl (by simp [h2])
    · exact Or.inr h3
  · exact add_le_add_left (pr_game_le_twoW G _ g₁ g₂ A fun _ _ hb => by simpa using hb) _

/-- Three-layer nullifier reuse predicate for `JointStateW`. -/
def AnyNullifierReuseW (st : JointStateW K N M) : Prop :=
  Moderation.NullifierReuseW st.mod ∨
    (∃ m : Fin M, ¬(st.cred.inst m).ledger.seen.Nodup) ∨
    (∃ m : Fin M, ¬(st.endLedger m).spent.Nodup)

instance (st : JointStateW K N M) : Decidable (AnyNullifierReuseW st) :=
  inferInstanceAs (Decidable (_ ∨ _ ∨ _))

/-- End-to-end parameterized-width rate-limit violation at Moderator `m`. -/
def RateLimitViolationW [DecidableEq K.endorse.Context] (cfg : ConfigW w K N M) (m : Fin M)
    (st : JointStateW K N M) : Prop :=
  m ∉ st.cred.corrupted ∧ cfg.PolicyHonest m st.anchorPKs ∧
    (cfg.initBal m).val * st.showLimit cfg m * st.anchorGrants cfg m + st.honestRpRefundsW cfg m +
      st.corruptPresentedTopUpW cfg m < st.honestRpSpendW cfg m

instance [DecidableEq K.endorse.Context] (cfg : ConfigW w K N M) (m : Fin M)
    (st : JointStateW K N M) : Decidable (RateLimitViolationW cfg m st) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- No-top-up parameterized-width rate-limit violation at Moderator `m`. -/
def NoTopUpRateLimitViolationW [DecidableEq K.endorse.Context] (cfg : ConfigW w K N M) (m : Fin M)
    (st : JointStateW K N M) : Prop :=
  m ∉ st.cred.corrupted ∧ cfg.PolicyHonest m st.anchorPKs ∧
    (cfg.initBal m).val * st.showLimit cfg m * st.anchorGrants cfg m + st.honestRpRefundsW cfg m <
      st.honestRpSpendW cfg m

instance [DecidableEq K.endorse.Context] (cfg : ConfigW w K N M) (m : Fin M)
    (st : JointStateW K N M) : Decidable (NoTopUpRateLimitViolationW cfg m st) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- **Composed `S5` at parameterized balance width `w` (`1 ≤ w ≤ 64`, `U32` wire amounts).** No
Moderator reuses an Endorsement, Credential, or Moderation nullifier (probability `0`). -/
theorem e2e_wide_S5 (cfg : ConfigW w K N M) (A : AdversaryW K N M β) :
    Pr[cfg.jointExpW (fun _ st => decide (AnyNullifierReuseW st)) A] = 0 :=
  pr_game_eq_zeroW _ A fun z hz => by
    have hinv := jinvW_of_mem_support cfg _ A z hz
    refine decide_eq_false fun hbad => ?_
    rcases hbad with hm | ⟨m, hc⟩ | ⟨m, he⟩
    · exact hm hinv.mod.presented_nodup
    · exact hc (hinv.cred m).nodup_seen
    · have hnd := (Endorsement.replay_invariant (cfg.endCheck z.2.anchorPKs m)
        (Endorsement.candidates cfg.bind m (z.2.attempts m))).2
      rw [← hinv.endorse.ledger_eq m] at hnd
      exact he hnd

/-- **Composed tag-exact `S7` at parameterized balance width `w` (`U32` wire amounts).** -/
theorem e2e_wide_S7 (cfg : ConfigW w K N M) (A : AdversaryW K N M β) :
    Pr[cfg.jointExpW (fun _ st =>
        decide (Moderation.UnbackedSessionW cfg.deploy st.mod st.auth)) A] ≤
      cfg.auth.ufAdv (cfg.authAdvW A) := by
  rw [← cfg.pr_authForgedW_eq_ufAdv A]
  exact pr_game_le_oneW (cfg.jointGameW fun _ _ => false) _ _ A fun z hz hbad => by
    have hinv := jinvW_of_mem_support cfg _ A z hz
    obtain ⟨q, hq, hk, hno⟩ := of_decide_eq_true hbad
    by_contra hf
    exact hno (hinv.mod.session_auth (Bool.eq_false_iff.mpr hf) q hq hk)

/-- **Composed payload-level `S7` at parameterized balance width `w` (`U32` wire amounts).** -/
theorem e2e_wide_S7_payload (cfg : ConfigW w K N M) (A : AdversaryW K N M β) :
    Pr[cfg.jointExpW (fun _ st =>
        decide (Moderation.UnbackedSessionPayloadW cfg.deploy st.mod st.auth)) A] ≤
      cfg.auth.eufAdv (cfg.authAdvW A) := by
  rw [← cfg.pr_authEufForgedW_eq_eufAdv A]
  exact pr_game_le_oneW (cfg.jointGameW fun _ _ => false) _ _ A fun z hz hbad => by
    have hinv := jinvW_of_mem_support cfg _ A z hz
    obtain ⟨q, hq, hk, hno⟩ := of_decide_eq_true hbad
    by_contra hf
    exact hno (hinv.mod.session_payload_auth
      (Auth.State.eufForged_eq_false_iff.mp (Bool.eq_false_iff.mpr hf)) q hq hk)

/-- **Composed `S10` (refund enforcement) at parameterized balance width `w` (`U32` wire amounts).**
-/
theorem e2e_wide_S10 (cfg : ConfigW w K N M) (hzd : cfg.deploy.fixes.zeroDefault = true)
    (hou : cfg.deploy.fixes.oneUpdate = true) (A : AdversaryW K N M β) :
    Pr[cfg.jointExpW (fun _ st =>
        decide (Moderation.ExcessRefundW cfg.deploy st.mod st.auth)) A] ≤
      cfg.auth.ufAdv (cfg.authAdvW A) := by
  rw [← cfg.pr_authForgedW_eq_ufAdv A]
  exact pr_game_le_oneW (cfg.jointGameW fun _ _ => false) _ _ A fun z hz hbad => by
    have hinv := jinvW_of_mem_support cfg _ A z hz
    obtain ⟨pr, hpr, hk, hpos, hall⟩ := of_decide_eq_true hbad
    by_contra hf
    have hf' : z.2.auth.forged = false := Bool.eq_false_iff.mpr hf
    cases hfl : z.2.mod.updates.filter (fun u => decide (u.presentation = pr)) with
    | nil => simp [Moderation.StateW.credited, hfl] at hpos
    | cons u rest =>
      have hrest : rest = [] := by
        cases rest with
        | nil => rfl
        | cons v vs =>
          have hnd : ((z.2.mod.updates.filter (fun u => decide (u.presentation = pr))).map
              fun u => u.presentation).Nodup :=
            (List.filter_sublist.map _).nodup (hinv.mod.update_one hou)
          have huv : u.presentation = v.presentation := by
            have hu := List.mem_filter.mp (show u ∈ _ by rw [hfl]; simp)
            have hv := List.mem_filter.mp (show v ∈ _ by rw [hfl]; simp)
            exact (of_decide_eq_true hu.2).trans (of_decide_eq_true hv.2).symm
          rw [hfl, List.map_cons, List.map_cons, List.nodup_cons] at hnd
          exact absurd (huv ▸ List.mem_cons_self) hnd.1
      subst hrest
      have hu : u ∈ z.2.mod.updates ∧ u.presentation = pr := by
        have hm := List.mem_filter.mp (show u ∈ _ by rw [hfl]; simp)
        exact ⟨hm.1, of_decide_eq_true hm.2⟩
      have hcr : z.2.mod.credited pr = u.amount.val := by simp [Moderation.StateW.credited, hfl]
      cases hbr : u.byRP with
      | false =>
        have hd := hinv.mod.update_default u hu.1 hbr
        simp only [Moderation.Deployment.defaultRefundW, hzd, ↓reduceIte] at hd
        rw [hcr, hd] at hpos; simp at hpos
      | true =>
        obtain ⟨g, hg, hgk, hgr, hga⟩ := hinv.mod.update_auth hf' u hu.1 hbr (hu.2 ▸ hk)
        have hlt := hall g hg (hu.2 ▸ hgk) (hu.2 ▸ hgr)
        rw [hcr, hga] at hlt; exact Nat.lt_irrefl _ hlt

/-- **Composed `w`-bit refund-cap compliance (`U32` wire amounts).** Every recorded update obeys
`amount.val ≤ spend.val + maxTopUp.val ∧ amount.val < 2 ^ w` (probability `0` violation). -/
theorem e2e_wide_refund_cap (cfg : ConfigW w K N M) (A : AdversaryW K N M β) :
    Pr[cfg.jointExpW (fun _ st => decide (Moderation.RefundCapViolationW w st.mod)) A] = 0 :=
  pr_game_eq_zeroW _ A fun z hz => by
    have hinv := jinvW_of_mem_support cfg _ A z hz
    exact decide_eq_false fun ⟨u, hu, hnot⟩ => by
      rcases hnot with h1 | h2
      · exact h1 (hinv.mod.update_presented u hu)
      · exact h2 (hinv.mod.update_cap u hu)

/-- **End-to-end parameterized-width rate limit (`1 ≤ w ≤ 64`, 4-octet `U32` wire amounts).**
At any uncorrupted Moderator `m` with a well-formed, all-honest Endorsement policy, under
`FIX_ZERO_DEFAULT`, `FIX_ONE_UPDATE`, `FIX_SPEND_NONCE`, and `OriginBound`, total spend across
uncorrupted-key Relying Party sessions at `m` is at most
`(initBal m).val * L * anchorGrants + honestRpRefundsW + corruptPresentedTopUpW` except with
probability at most `ihatOneMoreAdv + actConservationAdv + auth.ufAdv`. -/
theorem e2e_rate_limit_wide [DecidableEq K.endorse.Context] (cfg : ConfigW w K N M) (m : Fin M)
    (hzd : cfg.deploy.fixes.zeroDefault = true) (hou : cfg.deploy.fixes.oneUpdate = true)
    (hsn : cfg.deploy.fixes.spendNonce = true) (horig : cfg.OriginBound)
    (A : AdversaryW K N M β) :
    Pr[cfg.jointExpW (fun _ st => decide (RateLimitViolationW cfg m st)) A] ≤
      (Endorsement.ihatOneMoreAdv cfg.ihat (cfg.ihatAdvW m A) : ℝ) +
        Credential.actConservationAdv cfg.act (cfg.actAdvW m A) +
        cfg.auth.ufAdv (cfg.authAdvW A) := by
  have hthree := pr_game_le_threeW (cfg.jointGameW fun _ _ => false)
    (fun _ st => decide (RateLimitViolationW cfg m st))
    (fun _ st => decide (cfg.PolicyHonest m st.anchorPKs ∧
      st.showLimit cfg m * st.anchorGrants cfg m < (st.endLedger m).accepted.length))
    (fun _ st => decide (m ∉ st.cred.corrupted ∧
      ¬(st.cred.inst m).ledger.Conserved (cfg.credCtx m)))
    (fun _ st => st.auth.forged) A fun z hz hbad => by
      have hinv := jinvW_of_mem_support cfg _ A z hz
      obtain ⟨hm, hpol, hgt⟩ := of_decide_eq_true hbad
      by_cases hf : z.2.auth.forged = true
      · exact .inr (.inr hf)
      · by_cases hcons : (z.2.cred.inst m).ledger.Conserved (cfg.credCtx m)
        · by_cases hend : (z.2.endLedger m).accepted.length ≤
              z.2.showLimit cfg m * z.2.anchorGrants cfg m
          · have hle := hinv.honest_rp_spend_le m hzd hou hsn horig (Bool.eq_false_iff.mpr hf)
              hcons hend
            rw [← Nat.mul_assoc] at hle
            exact absurd hle (Nat.not_le.mpr hgt)
          · exact .inl (decide_eq_true ⟨hpol, Nat.lt_of_not_le hend⟩)
        · exact .inr (.inl (decide_eq_true ⟨hm, hcons⟩))
  have h1 := cfg.pr_ihatOverflowW_le m A
  have h2 := cfg.pr_actBadW_le_consAdv hou m A
  have h3 := cfg.pr_authForgedW_eq_ufAdv A
  have hwf : ∀ (f : β → JointStateW K N M → Bool),
      (cfg.jointGameW fun _ _ => false).withFinish f = cfg.jointGameW f := fun _ => rfl
  simp only [hwf] at hthree
  simp only [ConfigW.jointExpW] at h1 h2 h3 ⊢
  exact hthree.trans (by linarith)

/-- **No-top-up parameterized-width rate limit (`1 ≤ w ≤ 64`, `U32` wire amounts).** When
`cfg.maxAllowedTopUp m r = 0` for every origin `r`, `corruptPresentedTopUpW` vanishes. -/
theorem e2e_rate_limit_wide_noTopUp [DecidableEq K.endorse.Context] (cfg : ConfigW w K N M)
    (m : Fin M) (hzd : cfg.deploy.fixes.zeroDefault = true)
    (hou : cfg.deploy.fixes.oneUpdate = true) (hsn : cfg.deploy.fixes.spendNonce = true)
    (horig : cfg.OriginBound) (htop : ∀ r, cfg.maxAllowedTopUp m r = 0)
    (A : AdversaryW K N M β) :
    Pr[cfg.jointExpW (fun _ st => decide (NoTopUpRateLimitViolationW cfg m st)) A] ≤
      (Endorsement.ihatOneMoreAdv cfg.ihat (cfg.ihatAdvW m A) : ℝ) +
        Credential.actConservationAdv cfg.act (cfg.actAdvW m A) +
        cfg.auth.ufAdv (cfg.authAdvW A) := by
  have hmono : Pr[cfg.jointExpW (fun _ st => decide (NoTopUpRateLimitViolationW cfg m st)) A] ≤
      Pr[cfg.jointExpW (fun _ st => decide (RateLimitViolationW cfg m st)) A] :=
    pr_game_le_oneW (cfg.jointGameW fun _ _ => false) _ _ A fun z hz hbad => by
      have hinv := jinvW_of_mem_support cfg _ A z hz
      obtain ⟨hm, hpol, hgt⟩ := of_decide_eq_true hbad
      have h0 := hinv.corruptPresentedTopUpW_eq_zero m htop
      exact decide_eq_true ⟨hm, hpol, by omega⟩
  exact hmono.trans (e2e_rate_limit_wide cfg m hzd hou hsn horig A)

/-- **16-bit specialization (`w = 16`) of `e2e_rate_limit_wide`.** Shows that the parameterized-
width model (`1 ≤ w ≤ 64`, `U32` wire amounts) specializes directly to `U16` (`Balance 16`)
without modifying any existing `Composed.Config` or `Moderation.Msg` declaration. -/
theorem e2e_rate_limit_wide_16 [DecidableEq K.endorse.Context] (cfg : ConfigW 16 K N M)
    (m : Fin M) (hzd : cfg.deploy.fixes.zeroDefault = true)
    (hou : cfg.deploy.fixes.oneUpdate = true) (hsn : cfg.deploy.fixes.spendNonce = true)
    (horig : cfg.OriginBound) (A : AdversaryW K N M β) :
    Pr[cfg.jointExpW (fun _ st => decide (RateLimitViolationW cfg m st)) A] ≤
      (Endorsement.ihatOneMoreAdv cfg.ihat (cfg.ihatAdvW m A) : ℝ) +
        Credential.actConservationAdv cfg.act (cfg.actAdvW m A) +
        cfg.auth.ufAdv (cfg.authAdvW A) :=
  e2e_rate_limit_wide cfg m hzd hou hsn horig A

end WideSecurity

end MoleSpec.Composed
