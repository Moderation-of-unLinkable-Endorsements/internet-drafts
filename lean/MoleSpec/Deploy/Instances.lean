module

public import MoleSpec.Deploy.Encoding

/-!
# Three deployments of the authenticator

The Moderator Protocol names three ways for a Relying Party and a Moderator to authenticate
spend contexts, receipts and refund contexts (`{#spend-context}`): a MAC under a shared key, a
digital signature, and an identifier that the verifier looks up out of band. This module builds
each as an `AuthScheme` and states what its unforgeability rests on.

* **MAC.** With the role-labelled encoding the deployment is exactly as unforgeable as the MAC
  (`macTagged_ufAdv`). With the encoding of the draft it is not unforgeable on full `U32` inputs:
  one tag serves two roles (`macDraft_roleSepAdv`, `macDraft_roleSepAdv_realistic`). The encoding
  of the draft is safe again when each role has its own *independent* key (`macPerRole_ufAdv`,
  `macPerRole_ufAdv_eq_sufAdv`; see `MoleSpec.Deploy.MultiKey` for the `Fin N` i.i.d. reduction to
  single-key `vqForgeExperiment` with loss `N` / `3 * N`). For deterministic MACs (`Mac.ofDet`,
  such as HMAC), existential and strong unforgeability coincide (`Mac.ofDet_eufAdv_eq_sufAdv`).
* **Signature.** `sigTagged` (one shared key pair per index) and `sigAsym` (distinct Relying Party
  and Moderator key pairs per index, keyed by `AuthRole.issuer` via `AuthIssuer`) are each as
  strongly unforgeable as the underlying multi-key signature scheme (`sig_suf_ufAdv`,
  `sigAsym_ufAdv_eq_sufAdv`; see `MoleSpec.Deploy.MultiKey` for the `Fin N` i.i.d. reduction to
  `Cslib.Crypto.Signature.Scheme.sufCmaExperiment` with loss `N` / `2 * N`). Strong
  unforgeability cannot be weakened to existential unforgeability for `AuthScheme.ufAdv` or for
  *tag-exact* `S7` (nor for deployments that deduplicate raw receipt bytes): `Sig.pad` appends one
  ignored bit, keeps existential unforgeability (`Sig.pad_eufAdv`), and is forged in `ufAdv` with
  probability one (`sig_malleable_ufAdv`, `sigTagged_malleable_ufAdv`). By contrast, existential
  unforgeability suffices for payload-level `S7` (`MoleSpec.Moderation.S7_payload_game_le`).
* **Lookup.** When the verifier looks the value up in the issuer's records, kept per role,
  nothing can be forged (`lookup_ufAdv`). When the records are octet strings under the encoding
  of the draft, shared by the roles, the lookup stays unforgeable within a role (excluding
  exact-tag cross-role replays) and binding (`lookupBytes_ufRoleAdv`, `lookupBytes_bindAdv`), yet
  confuses roles on `U32` inputs like the MAC does (`lookupBytes_roleSepAdv`). Note that `lookup`
  uses a single global counter `log.length` across all indices `I`, which is sound for
  unforgeability but leaks cross-Relying-Party volume and must not be reused in privacy games.

The unforgeability notion for the MAC and for the signature scheme is the game of
`MoleSpec.Auth`: many keys, tagging and verification queries, adaptive corruption of keys, and a
forgery counted when it is verified. For one key and no corruption it is the textbook strong
unforgeability under chosen-message attack with verification queries.

## Main definitions

* `MoleSpec.Deploy.Mac`, `MoleSpec.Deploy.Mac.ofDet`, `MoleSpec.Deploy.Mac.auth`,
  `MoleSpec.Deploy.Mac.sufAdv`: a MAC, a deterministic MAC such as HMAC, the authenticator it
  gives, and its strong unforgeability advantage.
* `MoleSpec.Deploy.macTagged`, `MoleSpec.Deploy.macDraft`, `MoleSpec.Deploy.macPerRole`: the
  three MAC deployments.
* `MoleSpec.Deploy.Sig`, `MoleSpec.Deploy.Sig.auth`, `MoleSpec.Deploy.Sig.sufAdv`,
  `MoleSpec.Deploy.Sig.eufAdv`, `MoleSpec.Deploy.sigTagged`, `MoleSpec.Deploy.AuthIssuer`,
  `MoleSpec.Deploy.sigAsym`: a signature scheme, its strong and existential unforgeability
  advantages, the shared-key-per-index deployment, and the asymmetric per-issuer deployment.
* `MoleSpec.Deploy.Sig.pad`: the signature scheme with one ignored bit.
* `MoleSpec.Deploy.lookup`, `MoleSpec.Deploy.lookupBytes`: the two lookup deployments.
-/

@[expose] public section

namespace MoleSpec.Deploy

open Cslib Cslib.Crypto Cslib.Probability Auth

variable {I K W T β : Type}

/-! ### MAC -/

/-- A message authentication code for messages of type `W`: a tagging algorithm, which may be
randomized, and a deterministic verification algorithm. -/
structure Mac (K W T : Type) where
  /-- Compute a tag for a message. -/
  tag : K → W → ProbComp T
  /-- Decide whether a tag is valid for a message. -/
  verify : K → W → T → Bool

namespace Mac

/-- A MAC is complete when every tag it computes verifies. -/
def Complete (mac : Mac K W T) : Prop :=
  ∀ k w, ∀ t ∈ (ProbComp.eval (mac.tag k w)).support, mac.verify k w t = true

/-- A deterministic MAC, such as HMAC, whose verification recomputes the tag and compares for
equality. -/
def ofDet [DecidableEq T] (tag : K → W → T) : Mac K W T where
  tag k w := pure (tag k w)
  verify k w t := decide (tag k w = t)

/-- Every deterministic MAC built with `ofDet` is complete. -/
theorem complete_ofDet [DecidableEq T] (tag : K → W → T) : (ofDet tag).Complete := by
  intro k w t ht
  have ht : t = tag k w := by simpa [ofDet] using ht
  simp [ofDet, ht]

/-- The authenticator a MAC gives, for keys sampled by `keyGen`: tag to issue, verify to
verify. It has no public parameters and ignores the records. -/
def auth (mac : Mac K W T) (keyGen : ProbComp (I → K)) : AuthScheme I K Unit W T where
  keyGen := (fun keys => ((), keys)) <$> keyGen
  issue k _ _ w := mac.tag k w
  verify k _ _ w t := pure (mac.verify k w t)

/-- The authenticator of a complete MAC is complete. -/
theorem Complete.auth {mac : Mac K W T} (h : mac.Complete) (keyGen : ProbComp (I → K)) :
    (mac.auth keyGen).Complete where
  verify_of_issue pk _ _ i w t ht _ _ ok hok := by
    have hok : ok = mac.verify (pk.2 i) w t := by simpa [Mac.auth] using hok
    rw [hok]
    exact h (pk.2 i) w t ht

/-- The authenticator of a deterministic MAC built with `ofDet` issues deterministically. -/
theorem deterministic_ofDet [DecidableEq T] (tag : K → W → T) (keyGen : ProbComp (I → K)) :
    ((ofDet tag).auth keyGen).Deterministic := by
  intro pk _ _ _ i w t₁ ht₁ t₂ ht₂
  have h₁ : t₁ = tag (pk.2 i) w := by simpa [Mac.auth, ofDet] using ht₁
  have h₂ : t₂ = tag (pk.2 i) w := by simpa [Mac.auth, ofDet] using ht₂
  exact h₁.trans h₂.symm

variable [DecidableEq I] [DecidableEq W] [DecidableEq T]

/-- **Strong unforgeability of a MAC**, with many keys, verification queries and corruption:
the probability that the adversary has a message accepted, under a key that is not corrupted,
with a tag that the tagging oracle did not return for that message under that key. This is
parameterized by an arbitrary `keyGen`; meaningful multi-key security requires `keyGen` to sample
independent keys across indices (see `MoleSpec.Deploy.MultiKey`). -/
noncomputable def sufAdv (mac : Mac K W T) (keyGen : ProbComp (I → K))
    (A : Adversary I K Unit W T β) : ℝ :=
  (mac.auth keyGen).ufAdv A

/-- **Existential unforgeability of a MAC**, with many keys, verification queries and corruption:
the probability that the adversary has a message accepted, under an uncorrupted key, when no tag
had been issued for that message under that key. -/
noncomputable def eufAdv (mac : Mac K W T) (keyGen : ProbComp (I → K))
    (A : Adversary I K Unit W T β) : ℝ :=
  (mac.auth keyGen).eufAdv A

/-- **For a deterministic MAC, existential and strong unforgeability coincide.** Because each
`(key, message)` has a unique valid tag `tag k w`, no adversary can produce a second valid tag on
an already-tagged message. -/
theorem ofDet_eufAdv_eq_sufAdv (tag : K → W → T) (keyGen : ProbComp (I → K))
    (A : Adversary I K Unit W T β) :
    (ofDet tag).eufAdv keyGen A = (ofDet tag).sufAdv keyGen A := by
  refine le_antisymm (AuthScheme.eufAdv_le_ufAdv _ _) (pr_exp_mono fun z hz hforged => ?_)
  have hinv := law_invariant (S := (ofDet tag).auth keyGen)
    (fun a => (∀ x ∈ a.log, x.tag = tag (a.keys x.key) x.value) ∧
      ∀ f ∈ a.forgeries, f.newValue = true)
    (fun _ => ⟨fun _ hx => absurd hx List.not_mem_nil, fun _ hf => absurd hf List.not_mem_nil⟩)
    (fun q a ⟨hlog, hfg⟩ z' hz' => by
      cases q with
      | issue i w =>
        obtain ⟨ht, hz'⟩ := mem_support_step_issue.mp hz'
        have ht : z'.1 = tag (a.keys i) w := by simpa [Mac.auth, ofDet, Issues] using ht
        rw [hz', ht]
        refine ⟨fun x hx => ?_, hfg⟩
        rcases List.mem_append.mp hx with hx | hx
        · exact hlog x hx
        · rw [List.mem_singleton.mp hx]; rfl
      | corrupt i =>
        rw [mem_support_step_corrupt.mp hz']
        exact ⟨hlog, hfg⟩
      | verify i w t =>
        obtain ⟨hok, hz'⟩ := mem_support_step_verify.mp hz'
        have hok : z'.1 = decide (tag (a.keys i) w = t) := by
          simpa [Mac.auth, ofDet, Verdict] using hok
        rw [hz']
        refine ⟨by simpa using hlog, ?_⟩
        rw [State.verified]
        split_ifs with hc
        · obtain ⟨hz1, -, hnot⟩ := hc
          have htag : tag (a.keys i) w = t := of_decide_eq_true (hok.symm.trans hz1)
          intro f hf
          rcases List.mem_append.mp hf with hf | hf
          · exact hfg f hf
          · obtain rfl := List.mem_singleton.mp hf
            simp only [Forgery.newValue, Bool.not_eq_true', List.any_eq_false, Bool.and_eq_true,
              decide_eq_true_eq, not_and]
            intro y hy hyk hyw
            have hyt : y.tag = t := by rw [hlog y hy, hyk, hyw, htag]
            have hyeq : y = ⟨i, w, t⟩ := by cases y; simp_all
            exact hnot (hyeq ▸ hy)
        · exact hfg) A z hz
  obtain ⟨f, fs, hfs⟩ := List.exists_cons_of_ne_nil
    (l := z.2.forgeries) (by simpa [State.forged] using hforged)
  exact List.any_eq_true.mpr ⟨f, by simp [hfs], hinv.2 f (by simp [hfs])⟩

/-- The MAC that has one key for each role: a message is tagged, and verified, under the key
of the role it is labelled with. -/
def perRole (mac : Mac K W T) : Mac (AuthRole → K) (AuthRole × W) T where
  tag keys x := mac.tag (keys x.1) x.2
  verify keys x t := mac.verify (keys x.1) x.2 t

omit [DecidableEq W] [DecidableEq T] in
/-- Keying a complete MAC by role keeps it complete. -/
theorem Complete.perRole {mac : Mac K W T} (h : mac.Complete) : mac.perRole.Complete :=
  fun keys x t ht => h (keys x.1) x.2 t ht

/-- Forward a query against a role-keyed MAC (index `I`, key `AuthRole → K`) to the same MAC
indexed by `I × AuthRole`. Corrupting an index corrupts its three role keys. -/
def uncurryQuery : (q : Query I (AuthRole × W) T) →
    ProbOracleComp (Spec (I × AuthRole) K W T) (q.Resp (AuthRole → K))
  | .issue i (r, w) =>
    ProbOracleComp.query (spec := Spec (I × AuthRole) K W T) (.issue (i, r) w)
  | .verify i (r, w) t =>
    ProbOracleComp.query (spec := Spec (I × AuthRole) K W T) (.verify (i, r) w t)
  | .corrupt i => do
    let k₁ ← ProbOracleComp.query (spec := Spec (I × AuthRole) K W T) (.corrupt (i, .spendContext))
    let k₂ ← ProbOracleComp.query (spec := Spec (I × AuthRole) K W T) (.corrupt (i, .receipt))
    let k₃ ← ProbOracleComp.query (spec := Spec (I × AuthRole) K W T) (.corrupt (i, .refundContext))
    pure fun
      | .spendContext => k₁
      | .receipt => k₂
      | .refundContext => k₃

/-- Turn an adversary against `mac.perRole` (indexed by `I`) into an adversary against `mac`
indexed by `I × AuthRole`. Each `issue` or `verify` query becomes one query; each `corrupt` query
becomes three. -/
def uncurryAdversary (A : Adversary I (AuthRole → K) Unit (AuthRole × W) T β) :
    Adversary (I × AuthRole) K Unit W T β :=
  fun pub => ProbOracleComp.simulate uncurryQuery (A pub)

private theorem isCostBounded_mul {ι : Type*} {spec : OracleSpec ι} {α : Type*}
    {cost : ι → ℕ} {program : OracleComp spec α} {n : ℕ}
    (h : OracleComp.IsCostBounded cost program n) (k : ℕ) :
    OracleComp.IsCostBounded (fun q => k * cost q) program (k * n) := by
  induction h with
  | pure a n => exact .pure a (k * n)
  | liftBind q cont n _ ih => exact Nat.mul_add k n (cost q) ▸ .liftBind q cont (k * n) ih

omit [DecidableEq I] [DecidableEq W] [DecidableEq T] in
/-- `uncurryAdversary` makes at most three times as many queries as `A`. -/
theorem isQueryBounded_uncurryAdversary {A : Adversary I (AuthRole → K) Unit (AuthRole × W) T β}
    {n : ℕ} (hA : ∀ pub, (A pub).IsQueryBounded n) (pub : Unit) :
    (uncurryAdversary A pub).IsQueryBounded (3 * n) := by
  refine ProbOracleComp.isCostBounded_simulate (cost := fun _ => 3) (fun q => ?_) ?_
  · rcases q with ⟨i, ⟨r, w⟩⟩ | ⟨i, ⟨r, w⟩, t⟩ | i
    · exact (ProbOracleComp.IsQueryBounded.query _).mono (by omega)
    · exact (ProbOracleComp.IsQueryBounded.query _).mono (by omega)
    · refine ((ProbOracleComp.IsQueryBounded.query _).bind fun _ =>
        (ProbOracleComp.IsQueryBounded.query _).bind fun _ =>
          (ProbOracleComp.IsQueryBounded.query _).bind fun _ => .pure _ 0).mono (by omega)
  · exact (isCostBounded_mul (hA pub) 3).of_le fun q => by cases q <;> simp

private def uncurryIssued (x : Issued I (AuthRole × W) T) : Issued (I × AuthRole) W T :=
  ⟨(x.key, x.value.1), x.value.2, x.tag⟩

omit [DecidableEq I] [DecidableEq W] [DecidableEq T] in
private theorem uncurryIssued_injective :
    Function.Injective (uncurryIssued (I := I) (W := W) (T := T)) := by
  rintro ⟨i, ⟨r, w⟩, t⟩ ⟨j, ⟨r', w'⟩, t'⟩ h
  simp only [uncurryIssued, Issued.mk.injEq, Prod.mk.injEq] at h
  obtain ⟨⟨rfl, rfl⟩, rfl, rfl⟩ := h
  rfl

private def uncurryState (a : State I (AuthRole → K) (AuthRole × W) T) :
    State (I × AuthRole) K W T where
  keys := Function.uncurry a.keys
  log := a.log.map uncurryIssued
  corrupted := a.corrupted.flatMap fun i =>
    [(i, .refundContext), (i, .receipt), (i, .spendContext)]
  forgeries := a.forgeries.map fun f => ⟨uncurryIssued f.record, f.before.map uncurryIssued⟩

private theorem uncurryState_verified (a : State I (AuthRole → K) (AuthRole × W) T)
    (x : Issued I (AuthRole × W) T) (ok : Bool) :
    uncurryState (a.verified x ok) = (uncurryState a).verified (uncurryIssued x) ok := by
  have hcor : (uncurryIssued x).key ∈ (uncurryState a).corrupted ↔ x.key ∈ a.corrupted := by
    rcases x with ⟨i, ⟨r, w⟩, t⟩
    cases r <;> simp [uncurryState, uncurryIssued]
  have hfresh : (uncurryState a).Fresh (uncurryIssued x) ↔ a.Fresh x := by
    rw [State.Fresh, State.Fresh, hcor]
    simp only [uncurryState, List.mem_map_of_injective uncurryIssued_injective]
  simp only [State.verified, hfresh]
  split_ifs
  · simp [uncurryState]
  · rfl

/-- **Keying a MAC by role is a multi-key MAC.** Strong unforgeability of `mac.perRole` over key
indices `I` equals strong unforgeability of `mac` over key indices `I × AuthRole`, with at most a
factor-of-three query overhead from corrupting the three role keys of an index together. -/
theorem perRole_sufAdv (mac : Mac K W T) (keyGen : ProbComp (I → AuthRole → K))
    (A : Adversary I (AuthRole → K) Unit (AuthRole × W) T β) :
    mac.perRole.sufAdv keyGen A =
      mac.sufAdv (Function.uncurry <$> keyGen) (uncurryAdversary A) := by
  unfold sufAdv AuthScheme.ufAdv AuthScheme.ufExp exp
  have hop : ProbComp.eval ((game (mac.perRole.auth keyGen) fun _ a => a.forged).run A) =
      ProbComp.eval (((game (mac.auth (Function.uncurry <$> keyGen)) fun _ a => a.forged).comap
        (uncurryQuery (K := K))).run A) := by
    refine OracleGame.eval_run_eq_of_represent _ _ uncurryState ?_ ?_ ?_ A
    · simp only [game, OracleGame.init_comap, Mac.auth, ProbComp.eval_map, PMF.map_comp]
      rfl
    · intro q a
      rw [OracleGame.oracleLaw_comap]
      rcases q with ⟨i, ⟨r, w⟩⟩ | ⟨i, ⟨r, w⟩, t⟩ | i
      · simp only [OracleGame.oracleLaw, game, oracle, uncurryQuery, ProbOracleComp.runWith_query,
          issueOracle, Mac.auth, Mac.perRole, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind,
          PMF.pure_map, Prod.map_apply, id_eq]
        congr 1; funext t
        simp [uncurryState, uncurryIssued, State.issued]
      · simp only [OracleGame.oracleLaw, game, oracle, uncurryQuery, ProbOracleComp.runWith_query,
          verifyOracle, Mac.auth, Mac.perRole, ProbComp.eval_bind, ProbComp.eval_pure,
          PMF.pure_bind, PMF.pure_map, Prod.map_apply, id_eq, uncurryState_verified]
        rfl
      · simp only [OracleGame.oracleLaw, game, oracle, uncurryQuery, ProbOracleComp.runWith_bind,
          ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure, corruptOracle,
          ProbComp.eval_pure, PMF.pure_bind, PMF.pure_map, Prod.map_apply, id_eq,
          State.keys_corrupt]
        have hfn : (fun r : AuthRole => match r with
            | .spendContext => a.keys i .spendContext
            | .receipt => a.keys i .receipt
            | .refundContext => a.keys i .refundContext) = a.keys i := by
          funext r; cases r <;> rfl
        simp only [uncurryState, Function.uncurry_apply_pair, State.corrupt, List.flatMap_cons,
          List.cons_append, List.nil_append, hfn]
    · intro _ a
      simp [game, State.forged, uncurryState]
  rw [hop, OracleGame.eval_run_comap]
  rfl

end Mac

section MacDeployments

variable [DecidableEq I] [DecidableEq T]

/-- The MAC deployment with the role-labelled encoding: the tag of a value is the MAC of
`taggedEnc` of the value. -/
def macTagged (mac : Mac K OctetString T) (keyGen : ProbComp (I → K)) :
    AuthScheme I K Unit WireMsg T :=
  (mac.auth keyGen).comap taggedEnc

/-- **The role-labelled MAC deployment is exactly as unforgeable as the MAC.** The advantage of
an adversary `A` against the deployment is the strong unforgeability advantage against the MAC
of the adversary that encodes the queries of `A`. Both role separation and unforgeability
within a role follow, by `AuthScheme.roleSepAdv_le_ufAdv` and `AuthScheme.ufRoleAdv_le_ufAdv`. -/
theorem macTagged_ufAdv (mac : Mac K OctetString T) (keyGen : ProbComp (I → K))
    (A : Adversary I K Unit WireMsg T β) :
    (macTagged mac keyGen).ufAdv A = mac.sufAdv keyGen (A.comap taggedEnc) :=
  AuthScheme.ufAdv_comap _ taggedEnc_injective A

/-- Tag-collision advantage of `macTagged` equals that of `mac.auth` on `taggedEnc`-encoded
queries. -/
theorem macTagged_collAdv (mac : Mac K OctetString T) (keyGen : ProbComp (I → K))
    (A : Adversary I K Unit WireMsg T β) :
    (macTagged mac keyGen).collAdv A = (mac.auth keyGen).collAdv (A.comap taggedEnc) :=
  AuthScheme.collAdv_comap _ taggedEnc_injective A

/-- The MAC deployment with the ASCII-labelled encoding `asciiTaggedEnc`
(`"MOLE-...-v1" || 0x00 || draftEnc`). -/
def macAsciiTagged (mac : Mac K OctetString T) (keyGen : ProbComp (I → K)) :
    AuthScheme I K Unit WireMsg T :=
  (mac.auth keyGen).comap asciiTaggedEnc

/-- **The ASCII-labelled MAC deployment is exactly as unforgeable as the MAC.** -/
theorem macAsciiTagged_ufAdv (mac : Mac K OctetString T) (keyGen : ProbComp (I → K))
    (A : Adversary I K Unit WireMsg T β) :
    (macAsciiTagged mac keyGen).ufAdv A = mac.sufAdv keyGen (A.comap asciiTaggedEnc) :=
  AuthScheme.ufAdv_comap _ asciiTaggedEnc_injective A

/-- Tag-collision advantage of `macAsciiTagged` equals that of `mac.auth` on
`asciiTaggedEnc`-encoded queries. -/
theorem macAsciiTagged_collAdv (mac : Mac K OctetString T) (keyGen : ProbComp (I → K))
    (A : Adversary I K Unit WireMsg T β) :
    (macAsciiTagged mac keyGen).collAdv A = (mac.auth keyGen).collAdv (A.comap asciiTaggedEnc) :=
  AuthScheme.collAdv_comap _ asciiTaggedEnc_injective A

/-- The MAC deployment the draft describes: one key for the three roles, and the tag of a value
is the MAC of `draftEnc` of the value. -/
def macDraft (mac : Mac K OctetString T) (keyGen : ProbComp (I → K)) :
    AuthScheme I K Unit WireMsg T :=
  (mac.auth keyGen).comap draftEnc

/-- **The MAC deployment of the draft confuses roles, whatever the MAC.** For every complete
MAC, the adversary that obtains the tag of the spend context `collidingSpend` and presents it
for the refund context `collidingRefund` wins the role-separation game with probability one.
The MAC is not broken: both values have the same encoding. -/
theorem macDraft_roleSepAdv {mac : Mac K OctetString T} (hmac : mac.Complete)
    (keyGen : ProbComp (I → K)) (i : I) :
    (macDraft mac keyGen).roleSepAdv WireMsg.role
      (transplant i collidingSpend collidingRefund) = 1 :=
  roleSepAdv_comap_draftEnc (hmac.auth keyGen) i

/-- Cross-key-aware `crossRoleAdv` form of `macDraft_roleSepAdv` (minimal witness). -/
theorem macDraft_crossRoleAdv {mac : Mac K OctetString T} (hmac : mac.Complete)
    (keyGen : ProbComp (I → K)) (i : I) :
    (macDraft mac keyGen).crossRoleAdv WireMsg.role
      (transplant i collidingSpend collidingRefund) = 1 :=
  crossRoleAdv_comap_draftEnc (hmac.auth keyGen) i

/-- Cross-key-aware `crossRoleAdv` form of `macDraft_roleSepAdv_realistic`. -/
theorem macDraft_crossRoleAdv_realistic {mac : Mac K OctetString T} (hmac : mac.Complete)
    (keyGen : ProbComp (I → K)) (i : I) :
    (macDraft mac keyGen).crossRoleAdv WireMsg.role
      (transplant i realisticCollidingSpend realisticCollidingRefund) = 1 :=
  crossRoleAdv_comap_draftEnc_realistic (hmac.auth keyGen) i

/-- **The MAC deployment of the draft confuses roles on realistic `U32` inputs.** For every
complete MAC, transplanting the tag of `realisticCollidingSpend` (`spend = 2`,
`maxTopUp = 7471104`, `https://` URL/origin, 32-octet nonce) onto `realisticCollidingRefund`
(`amount = 2`) wins the role-separation game with probability one. -/
theorem macDraft_roleSepAdv_realistic {mac : Mac K OctetString T} (hmac : mac.Complete)
    (keyGen : ProbComp (I → K)) (i : I) :
    (macDraft mac keyGen).roleSepAdv WireMsg.role
      (transplant i realisticCollidingSpend realisticCollidingRefund) = 1 :=
  roleSepAdv_comap_draftEnc_realistic (hmac.auth keyGen) i

/-- A deployment with role-separation advantage one is forged with probability one. -/
theorem macDraft_ufAdv {mac : Mac K OctetString T} (hmac : mac.Complete)
    (keyGen : ProbComp (I → K)) (i : I) :
    (macDraft mac keyGen).ufAdv (transplant i collidingSpend collidingRefund) = 1 :=
  le_antisymm (Probability.PMF.toReal_apply_le_one _ _)
    ((macDraft_roleSepAdv hmac keyGen i).symm.le.trans
      (AuthScheme.roleSepAdv_le_ufAdv _ _ _))

/-- The MAC deployment with a key for each role: the tag of a value is the MAC of `draftEnc` of
the value under the key of the value's role. -/
def macPerRole (mac : Mac K OctetString T) (keyGen : ProbComp (I → AuthRole → K)) :
    AuthScheme I (AuthRole → K) Unit WireMsg T :=
  (mac.perRole.auth keyGen).comap fun x => (x.role, draftEnc x)

/-- **With a key for each role, the encoding of the draft suffices (given independent role keys).**
The advantage of an adversary against the deployment with per-role keys equals the strong
unforgeability advantage against `mac.perRole`. The encoding of the draft is injective within a
role (`draftEnc_injective_of_role`), and distinct keys separate the roles. This equality holds for
every `keyGen`, so the right-hand side is small only when `keyGen` samples independent keys across
roles and indices (if `keyGen` reuses one key across all three roles, the right-hand side is `1`
by `macDraft_ufAdv`); see `MoleSpec.Deploy.macPerRole_ufAdv_le_vqForge` for the `3 * N` i.i.d.
single-key reduction. -/
theorem macPerRole_ufAdv (mac : Mac K OctetString T) (keyGen : ProbComp (I → AuthRole → K))
    (A : Adversary I (AuthRole → K) Unit WireMsg T β) :
    (macPerRole mac keyGen).ufAdv A =
      mac.perRole.sufAdv keyGen (A.comap fun x => (x.role, draftEnc x)) :=
  AuthScheme.ufAdv_comap _ role_draftEnc_injective A

/-- The per-role MAC deployment reduces directly to the multi-key strong unforgeability of `mac`
indexed by `I × AuthRole`. Because this is an exact equality for an arbitrary `keyGen`, it carries
no implicit independence hypothesis: if `keyGen` assigns the same key to all three roles, both
sides can be `1`. Security requires `keyGen` to draw independent keys for each `(i, role)` pair,
as in `MoleSpec.Deploy.macPerRole_ufAdv_le_vqForge` (loss `3 * N` to single-key
`vqForgeExperiment`). -/
theorem macPerRole_ufAdv_eq_sufAdv (mac : Mac K OctetString T)
    (keyGen : ProbComp (I → AuthRole → K))
    (A : Adversary I (AuthRole → K) Unit WireMsg T β) :
    (macPerRole mac keyGen).ufAdv A =
      mac.sufAdv (Function.uncurry <$> keyGen)
        (Mac.uncurryAdversary (A.comap fun x => (x.role, draftEnc x))) := by
  rw [macPerRole_ufAdv, Mac.perRole_sufAdv]

end MacDeployments

/-! ### Signatures -/

variable {SK VK : Type}

/-- A signature scheme for messages of type `W`: a signing algorithm, which may be randomized,
and a deterministic verification algorithm under the public key. -/
structure Sig (SK VK W T : Type) where
  /-- Sign a message. -/
  sign : SK → W → ProbComp T
  /-- Decide whether a signature is valid for a message. -/
  verify : VK → W → T → Bool

namespace Sig

/-- A signature scheme is complete for a key generator when, for every key pair the generator
can produce, every signature verifies. -/
def Complete (sig : Sig SK VK W T) (keyGen : ProbComp (I → SK × VK)) : Prop :=
  ∀ keys ∈ (ProbComp.eval keyGen).support, ∀ i w,
    ∀ t ∈ (ProbComp.eval (sig.sign (keys i).1 w)).support, sig.verify (keys i).2 w t = true

/-- The authenticator a signature scheme gives, for key pairs sampled by `keyGen`: sign to
issue, verify to verify. The public parameters are the verification keys. It ignores the
records. -/
def auth (sig : Sig SK VK W T) (keyGen : ProbComp (I → SK × VK)) :
    AuthScheme I (SK × VK) (I → VK) W T where
  keyGen := (fun keys => (fun i => (keys i).2, keys)) <$> keyGen
  issue k _ _ w := sig.sign k.1 w
  verify k _ _ w t := pure (sig.verify k.2 w t)

/-- The authenticator of a complete signature scheme is complete. -/
theorem Complete.auth {sig : Sig SK VK W T} {keyGen : ProbComp (I → SK × VK)}
    (h : sig.Complete keyGen) : (sig.auth keyGen).Complete where
  verify_of_issue pk hpk _ i w t ht _ _ ok hok := by
    have hok : ok = sig.verify (pk.2 i).2 w t := by simpa [Sig.auth] using hok
    obtain ⟨keys, hkeys, rfl⟩ : ∃ keys ∈ (ProbComp.eval keyGen).support,
        ((fun i => (keys i).2, keys) : (I → VK) × (I → SK × VK)) = pk := by
      simpa [Sig.auth] using hpk
    rw [hok]
    exact h keys hkeys i w t ht

variable [DecidableEq I] [DecidableEq W] [DecidableEq T]

/-- **Strong unforgeability of a signature scheme**, with many keys and corruption: the
adversary, given the verification keys, has a message accepted, under a key that is not
corrupted, with a signature that the signing oracle did not return for that message under that
key. A new signature on a signed message counts. Meaningful multi-key security requires `keyGen`
to draw independent key pairs across indices (see `MoleSpec.Deploy.MultiKey`). -/
noncomputable def sufAdv (sig : Sig SK VK W T) (keyGen : ProbComp (I → SK × VK))
    (A : Adversary I (SK × VK) (I → VK) W T β) : ℝ :=
  (sig.auth keyGen).ufAdv A

/-- The scheme whose signatures carry one extra bit that verification ignores. Signing appends
`false`. A signature on a message can be turned into a second one by flipping the bit, but no
signature on a new message is any easier to find. -/
def pad (sig : Sig SK VK W T) : Sig SK VK W (T × Bool) where
  sign sk w := (fun t => (t, false)) <$> sig.sign sk w
  verify vk w t := sig.verify vk w t.1

omit [DecidableEq I] [DecidableEq W] [DecidableEq T] in
/-- Padding keeps completeness. -/
theorem Complete.pad {sig : Sig SK VK W T} {keyGen : ProbComp (I → SK × VK)}
    (h : sig.Complete keyGen) : sig.pad.Complete keyGen := by
  intro keys hkeys i w t ht
  obtain ⟨t₀, ht₀, rfl⟩ : ∃ t₀ ∈ (ProbComp.eval (sig.sign (keys i).1 w)).support,
      (t₀, false) = t := by
    simpa [Sig.pad] using ht
  exact h keys hkeys i w t₀ ht₀

/-- Whether a forgery is on a message that was never signed before under the same key (ignoring
the signature). Alias for `Auth.Forgery.newValue`. -/
abbrev isNewMessage {T' : Type} (f : Forgery I W T') : Bool := f.newValue

/-- **Existential unforgeability of a signature scheme**, with many keys and corruption: the
adversary, given the verification keys, has a message accepted under an uncorrupted key when no
signature had been issued for that message under that key. A new signature on an already-signed
message does not count. -/
noncomputable def eufAdv (sig : Sig SK VK W T) (keyGen : ProbComp (I → SK × VK))
    (A : Adversary I (SK × VK) (I → VK) W T β) : ℝ :=
  (sig.auth keyGen).eufAdv A

/-- Existential unforgeability is implied by strong unforgeability. -/
theorem eufAdv_le_sufAdv (sig : Sig SK VK W T) (keyGen : ProbComp (I → SK × VK))
    (A : Adversary I (SK × VK) (I → VK) W T β) :
    sig.eufAdv keyGen A ≤ sig.sufAdv keyGen A :=
  AuthScheme.eufAdv_le_ufAdv _ _

/-- Forward a query against `sig.pad` to `sig` by appending `false` to issued signatures and
dropping the extra bit on verification. -/
def unpadQuery : (q : Query I W (T × Bool)) →
    ProbOracleComp (Spec I (SK × VK) W T) (q.Resp (SK × VK))
  | .issue i w => do
    let t ← ProbOracleComp.query (spec := Spec I (SK × VK) W T) (.issue i w)
    pure (t, false)
  | .verify i w t => ProbOracleComp.query (spec := Spec I (SK × VK) W T) (.verify i w t.1)
  | .corrupt i => ProbOracleComp.query (spec := Spec I (SK × VK) W T) (.corrupt i)

/-- The adversary against `sig` that runs an adversary `A` against `sig.pad` and strips the
ignored bit. It makes the same number of queries as `A`. -/
def unpadAdversary (A : Adversary I (SK × VK) (I → VK) W (T × Bool) β) :
    Adversary I (SK × VK) (I → VK) W T β :=
  fun pub => ProbOracleComp.simulate unpadQuery (A pub)

omit [DecidableEq I] [DecidableEq W] [DecidableEq T] in
/-- Stripping the ignored bit preserves the query budget. -/
theorem isQueryBounded_unpadAdversary {A : Adversary I (SK × VK) (I → VK) W (T × Bool) β}
    {n : ℕ} (hA : ∀ pub, (A pub).IsQueryBounded n) (pub : I → VK) :
    (unpadAdversary A pub).IsQueryBounded n :=
  OracleGame.isQueryBounded_simulate (fun q => by
    cases q with
    | issue i w => exact (ProbOracleComp.IsQueryBounded.query _).bind fun _ => .pure _ 0
    | verify i w t => exact ProbOracleComp.IsQueryBounded.query _
    | corrupt i => exact ProbOracleComp.IsQueryBounded.query _) hA pub

private def unpadIssued (x : Issued I W (T × Bool)) : Issued I W T := ⟨x.key, x.value, x.tag.1⟩

private def unpadForgery (f : Forgery I W (T × Bool)) : Forgery I W T :=
  ⟨unpadIssued f.record, f.before.map unpadIssued⟩

private def unpadState (a : State I (SK × VK) W (T × Bool)) : State I (SK × VK) W T where
  keys := a.keys
  log := a.log.map unpadIssued
  corrupted := a.corrupted
  forgeries := (a.forgeries.filter fun f =>
    decide (unpadIssued f.record ∉ f.before.map unpadIssued)).map unpadForgery

private theorem unpadState_verified (a : State I (SK × VK) W (T × Bool))
    (x : Issued I W (T × Bool)) (ok : Bool) :
    unpadState (a.verified x ok) = (unpadState a).verified (unpadIssued x) ok := by
  cases ok with
  | false => simp
  | true =>
    have hku : (unpadIssued x).key = x.key := rfl
    by_cases hk : x.key ∈ a.corrupted
    · simp only [State.verified, State.Fresh, unpadState, hku, hk, not_true_eq_false, false_and,
        and_false, ↓reduceIte]
    · by_cases hu : unpadIssued x ∈ a.log.map unpadIssued
      · by_cases hx : x ∈ a.log
        · simp only [State.verified, State.Fresh, unpadState, hku, hk, hx, hu, not_true_eq_false,
            not_false_eq_true, and_false, ↓reduceIte]
        · simp only [State.verified, State.Fresh, unpadState, hku, hk, hx, hu, not_false_eq_true,
            not_true_eq_false, and_self, and_false, ↓reduceIte, List.filter_append,
            List.filter_cons, List.filter_nil, decide_false, Bool.false_eq_true, List.append_nil]
      · have hx : x ∉ a.log := fun h => hu (List.mem_map_of_mem h)
        simp only [State.verified, State.Fresh, unpadState, hku, hk, hx, hu, not_false_eq_true,
          and_self, ↓reduceIte, List.filter_append, List.filter_cons, List.filter_nil, decide_true,
          List.map_append, List.map_cons, List.map_nil, unpadForgery]

omit [DecidableEq T] in
private theorem isNewMessage_unpadForgery (f : Forgery I W (T × Bool)) :
    isNewMessage (unpadForgery f) = isNewMessage f := by
  apply Bool.eq_iff_iff.mpr
  simp only [isNewMessage, Forgery.newValue, Bool.not_eq_true', List.any_eq_false,
    Bool.and_eq_true, decide_eq_true_eq, not_and]
  simp [unpadForgery, unpadIssued]

/-- **Padding does not affect existential unforgeability.** Every adversary against `sig.pad` has
the exact same existential unforgeability advantage as `unpadAdversary A` against `sig`, with the
same query budget. Together with `sig_malleable_ufAdv`, this separates existential from strong
unforgeability for `AuthScheme.ufAdv` (and tag-exact `S7`). -/
theorem pad_eufAdv (sig : Sig SK VK W T) (keyGen : ProbComp (I → SK × VK))
    (A : Adversary I (SK × VK) (I → VK) W (T × Bool) β) :
    sig.pad.eufAdv keyGen A = sig.eufAdv keyGen (unpadAdversary A) := by
  unfold eufAdv AuthScheme.eufAdv AuthScheme.eufExp exp State.eufForged
  have hop : ProbComp.eval ((game (sig.pad.auth keyGen)
        fun _ a => a.forgeries.any isNewMessage).run A) =
      ProbComp.eval (((game (sig.auth keyGen)
        fun _ a => a.forgeries.any isNewMessage).comap (unpadQuery (SK := SK) (VK := VK))).run
        A) := by
    refine OracleGame.eval_run_eq_of_represent _ _ unpadState ?_ ?_ ?_ A
    · simp only [game, OracleGame.init_comap, Sig.auth, ProbComp.eval_map, PMF.map_comp]
      rfl
    · intro q a
      rw [OracleGame.oracleLaw_comap]
      cases q with
      | issue i w =>
        simp only [OracleGame.oracleLaw, game, oracle, unpadQuery, ProbOracleComp.runWith_bind,
          ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure, issueOracle, Sig.auth,
          Sig.pad, ProbComp.eval_bind, ProbComp.eval_map, ProbComp.eval_pure, PMF.bind_map,
          PMF.map_bind, PMF.pure_bind, PMF.pure_map, PMF.bind_bind, Function.comp_def,
          Prod.map_apply, id_eq]
        congr 1; funext t
        simp [unpadState, unpadIssued, State.issued]
      | verify i w t =>
        simp only [OracleGame.oracleLaw, game, oracle, unpadQuery, ProbOracleComp.runWith_query,
          verifyOracle, Sig.auth, Sig.pad, ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind,
          PMF.pure_map, Prod.map_apply, id_eq, unpadState_verified]
        rfl
      | corrupt i =>
        simp only [OracleGame.oracleLaw, game, oracle, unpadQuery, ProbOracleComp.runWith_query,
          corruptOracle, ProbComp.eval_pure, PMF.pure_map, Prod.map_apply, id_eq]
        rfl
    · intro _ a
      apply Bool.eq_iff_iff.mpr
      simp only [game, OracleGame.finish_comap, unpadState, List.any_eq_true, List.mem_map,
        List.mem_filter, decide_eq_true_eq]
      constructor
      · rintro ⟨f, hf, hnew⟩
        refine ⟨unpadForgery f, ⟨f, ⟨hf, ?_⟩, rfl⟩, ?_⟩
        · rintro ⟨y, hy, hyx⟩
          simp only [isNewMessage, Forgery.newValue, Bool.not_eq_true', List.any_eq_false,
            Bool.and_eq_true, decide_eq_true_eq, not_and] at hnew
          simp only [unpadIssued, Issued.mk.injEq] at hyx
          exact hnew y hy hyx.1 hyx.2.1
        · rwa [isNewMessage_unpadForgery]
      · rintro ⟨_, ⟨f, ⟨hf, -⟩, rfl⟩, hnew⟩
        exact ⟨f, hf, by rwa [← isNewMessage_unpadForgery]⟩
  rw [hop, OracleGame.eval_run_comap]
  rfl

end Sig

section SigDeployments

variable [DecidableEq I] [DecidableEq T]

/-- The shared-key-per-index signature deployment: each index `i` holds a *single* `(SK, VK)` key
pair used to sign and verify `taggedEnc` of values in all three roles (so `corrupt i` reveals the
signing key for receipts as well as spend and refund contexts). For the non-co-located deployment
where the Relying Party and Moderator hold *distinct* signing keys, use `sigAsym`. -/
def sigTagged (sig : Sig SK VK OctetString T) (keyGen : ProbComp (I → SK × VK)) :
    AuthScheme I (SK × VK) (I → VK) WireMsg T :=
  (sig.auth keyGen).comap taggedEnc

/-- **The shared-key-per-index signature deployment is as strongly unforgeable as `sig`.** The
advantage of an adversary `A` against `sigTagged` equals the strong unforgeability advantage
against `sig` of the adversary that encodes the queries of `A`. -/
theorem sig_suf_ufAdv (sig : Sig SK VK OctetString T) (keyGen : ProbComp (I → SK × VK))
    (A : Adversary I (SK × VK) (I → VK) WireMsg T β) :
    (sigTagged sig keyGen).ufAdv A = sig.sufAdv keyGen (A.comap taggedEnc) :=
  AuthScheme.ufAdv_comap _ taggedEnc_injective A

/-- Existential unforgeability of `sigTagged` equals that of `sig` on `taggedEnc`-encoded
queries. -/
theorem sig_euf_eufAdv (sig : Sig SK VK OctetString T) (keyGen : ProbComp (I → SK × VK))
    (A : Adversary I (SK × VK) (I → VK) WireMsg T β) :
    (sigTagged sig keyGen).eufAdv A = sig.eufAdv keyGen (A.comap taggedEnc) :=
  AuthScheme.eufAdv_comap _ taggedEnc_injective A

/-- Tag-collision advantage of `sigTagged` equals that of `sig.auth` on `taggedEnc`-encoded
queries. -/
theorem sigTagged_collAdv (sig : Sig SK VK OctetString T) (keyGen : ProbComp (I → SK × VK))
    (A : Adversary I (SK × VK) (I → VK) WireMsg T β) :
    (sigTagged sig keyGen).collAdv A = (sig.auth keyGen).collAdv (A.comap taggedEnc) :=
  AuthScheme.collAdv_comap _ taggedEnc_injective A

/-- The shared-key-per-index signature deployment using the ASCII-labelled encoding
`asciiTaggedEnc` (`"MOLE-...-v1" || 0x00 || draftEnc`). -/
def sigAsciiTagged (sig : Sig SK VK OctetString T) (keyGen : ProbComp (I → SK × VK)) :
    AuthScheme I (SK × VK) (I → VK) WireMsg T :=
  (sig.auth keyGen).comap asciiTaggedEnc

/-- **The ASCII-labelled signature deployment is as strongly unforgeable as `sig`.** -/
theorem sigAsciiTagged_ufAdv (sig : Sig SK VK OctetString T) (keyGen : ProbComp (I → SK × VK))
    (A : Adversary I (SK × VK) (I → VK) WireMsg T β) :
    (sigAsciiTagged sig keyGen).ufAdv A = sig.sufAdv keyGen (A.comap asciiTaggedEnc) :=
  AuthScheme.ufAdv_comap _ asciiTaggedEnc_injective A

/-- Existential unforgeability of `sigAsciiTagged` equals that of `sig` on `asciiTaggedEnc`-encoded
queries. -/
theorem sigAsciiTagged_eufAdv (sig : Sig SK VK OctetString T) (keyGen : ProbComp (I → SK × VK))
    (A : Adversary I (SK × VK) (I → VK) WireMsg T β) :
    (sigAsciiTagged sig keyGen).eufAdv A = sig.eufAdv keyGen (A.comap asciiTaggedEnc) :=
  AuthScheme.eufAdv_comap _ asciiTaggedEnc_injective A

variable [DecidableEq W]

/-- The adversary that asks for a signature on the value `w` under the index `i`, flips the
last bit of the signature, and has the value verified against the result. -/
def maul (i : I) (w : W) : Adversary I (SK × VK) (I → VK) W (T × Bool) Unit := fun _ => do
  let t ← ProbOracleComp.query (spec := Spec I (SK × VK) W (T × Bool)) (.issue i w)
  let _ ← ProbOracleComp.query (spec := Spec I (SK × VK) W (T × Bool)) (.verify i w (t.1, !t.2))
  pure ()

omit [DecidableEq I] [DecidableEq T] [DecidableEq W] in
/-- `maul` makes at most two queries (one `issue` and one `verify`). -/
theorem isQueryBounded_maul (i : I) (w : W) (pub : I → VK) :
    (maul (SK := SK) (VK := VK) (T := T) i w pub).IsQueryBounded 2 :=
  (ProbOracleComp.IsQueryBounded.query _).bind (m := 1) fun _ =>
    (ProbOracleComp.IsQueryBounded.query _).bind (m := 0) fun _ => .pure () 0

/-- **Strong unforgeability is necessary for `AuthScheme.ufAdv`.** Over the padded scheme, whose
signatures can be changed without changing what they sign, the adversary `maul` wins `ufExp` with
probability one: the flipped signature verifies and was never issued. Together with
`Sig.pad_eufAdv`, this shows existential unforgeability does not suffice for `AuthScheme.ufAdv`
(nor for *tag-exact* `S7` or deployments that deduplicate raw receipt bytes); it does, however,
suffice for payload-level `S7` (`MoleSpec.Moderation.S7_payload_game_le`). -/
theorem sig_malleable_ufAdv {sig : Sig SK VK W T} {keyGen : ProbComp (I → SK × VK)}
    (hsig : sig.Complete keyGen) (i : I) (w : W) :
    (sig.pad.auth keyGen).ufAdv (maul i w) = 1 := by
  refine pr_exp_eq_one fun z hz => ?_
  obtain ⟨pk, hpk, hrun⟩ := mem_support_law.mp hz
  simp only [maul, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
    ProbOracleComp.runWith_pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hrun
  obtain ⟨⟨t, a₁⟩, h₁, ⟨ok, a₂⟩, h₂, rfl⟩ := hrun
  obtain ⟨ht, ha₁⟩ := mem_support_step_issue.mp h₁
  obtain ⟨hok, ha₂⟩ := mem_support_step_verify.mp h₂
  dsimp only [Issues, Verdict] at ht ha₁ hok ha₂ ⊢
  subst ha₁ ha₂
  obtain ⟨keys, hkeys, rfl⟩ : ∃ keys ∈ (ProbComp.eval keyGen).support,
      ((fun i => (keys i).2, keys) : (I → VK) × (I → SK × VK)) = pk := by
    simpa [Sig.auth] using hpk
  obtain ⟨t₀, ht₀, rfl⟩ : ∃ t₀ ∈ (ProbComp.eval (sig.sign (keys i).1 w)).support,
      (t₀, false) = t := by
    simpa [Sig.auth, Sig.pad] using ht
  have hok : ok = true := by
    have hok : ok = sig.verify (keys i).2 w t₀ := by simpa [Sig.auth, Sig.pad] using hok
    rw [hok]
    exact hsig keys hkeys i w t₀ ht₀
  have hfresh : ((State.init keys : State I (SK × VK) W (T × Bool)).issued
      ⟨i, w, (t₀, false)⟩).Fresh ⟨i, w, (t₀, true)⟩ := by
    simp [State.Fresh]
  rw [hok]
  simp [State.forged, State.forgeries_verified_of_fresh hfresh]

/-- A role-labelled encoding does not stop signature malleability: `sigTagged` over a padded
signature scheme still has `ufAdv = 1` against `maul` (breaking strong, tag-exact unforgeability,
not existential unforgeability; see `Sig.pad_eufAdv`). -/
theorem sigTagged_malleable_ufAdv {sig : Sig SK VK OctetString T}
    {keyGen : ProbComp (I → SK × VK)} (hsig : sig.Complete keyGen) (i : I) (w : WireMsg) :
    (sigTagged sig.pad keyGen).ufAdv (maul i w) = 1 := by
  rw [sig_suf_ufAdv]
  have hmaul : (maul (SK := SK) (VK := VK) (T := T) i w).comap taggedEnc =
      maul i (taggedEnc w) := by
    funext _
    simp [Adversary.comap, maul, encodeQuery]
  rw [hmaul]
  exact sig_malleable_ufAdv hsig i (taggedEnc w)

/-- The adversary that asks for a tag on `w` under index `i`, transforms it with an arbitrary
mauling map `f : T → T`, and submits `(w, f t)` for verification. -/
def maulWith {P : Type} (f : T → T) (i : I) (w : W) : Adversary I K P W T Unit := fun _ => do
  let t ← ProbOracleComp.query (spec := Spec I K W T) (.issue i w)
  let _ ← ProbOracleComp.query (spec := Spec I K W T) (.verify i w (f t))
  pure ()

omit [DecidableEq I] [DecidableEq T] [DecidableEq W] in
/-- `maulWith` makes at most two queries (one `issue` and one `verify`). -/
theorem isQueryBounded_maulWith {P : Type} (f : T → T) (i : I) (w : W) (pub : P) :
    (maulWith (K := K) (P := P) f i w pub).IsQueryBounded 2 :=
  (ProbOracleComp.IsQueryBounded.query _).bind (m := 1) fun _ =>
    (ProbOracleComp.IsQueryBounded.query _).bind (m := 0) fun _ => .pure () 0

private theorem sig_maul_support {sig : Sig SK VK W T} {keyGen : ProbComp (I → SK × VK)}
    {f : T → T} {i : I} {w : W}
    (hm : ∀ keys ∈ (ProbComp.eval keyGen).support,
      ∀ t ∈ (ProbComp.eval (sig.sign (keys i).1 w)).support,
        sig.verify (keys i).2 w (f t) = true ∧ f t ≠ t)
    {z : Unit × State I (SK × VK) W T}
    (hz : z ∈ (law (sig.auth keyGen) (maulWith f i w)).support) :
    ∃ keys t, f t ≠ t ∧
      z.2.forgeries = [⟨⟨i, w, f t⟩, [⟨i, w, t⟩]⟩] ∧ z.2.keys = keys := by
  obtain ⟨pk, hpk, hrun⟩ := mem_support_law.mp hz
  simp only [maulWith, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
    ProbOracleComp.runWith_pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hrun
  obtain ⟨⟨t, a₁⟩, h₁, ⟨ok, a₂⟩, h₂, rfl⟩ := hrun
  obtain ⟨ht, ha₁⟩ := mem_support_step_issue.mp h₁
  obtain ⟨hok, ha₂⟩ := mem_support_step_verify.mp h₂
  dsimp only [Issues, Verdict] at ht ha₁ hok ha₂ ⊢
  subst ha₁ ha₂
  obtain ⟨keys, hkeys, rfl⟩ : ∃ keys ∈ (ProbComp.eval keyGen).support,
      ((fun i => (keys i).2, keys) : (I → VK) × (I → SK × VK)) = pk := by
    simpa [Sig.auth] using hpk
  obtain ⟨hv, hne⟩ := hm keys hkeys t (by simpa [Sig.auth] using ht)
  have hok : ok = true := by
    have hok' : ok = sig.verify (keys i).2 w (f t) := by simpa [Sig.auth] using hok
    exact hok'.trans hv
  have hfresh : ((State.init keys : State I (SK × VK) W T).issued ⟨i, w, t⟩).Fresh
      ⟨i, w, f t⟩ := by
    simp [State.Fresh, hne]
  refine ⟨keys, t, hne, ?_, by simp⟩
  rw [hok, State.forgeries_verified_of_fresh hfresh]
  simp

/-- **Arbitrary signature malleability breaks `AuthScheme.ufAdv`.** For any signature scheme `sig`
and any mauling map `f : T → T` (such as ECDSA's `s ↦ n - s`) that turns every honest signature on
`w` under index `i` into a distinct valid signature on `w`, `maulWith f i w` achieves `ufAdv = 1`.
This generalizes `sig_malleable_ufAdv` beyond `Sig.pad`. -/
theorem sig_maul_ufAdv (sig : Sig SK VK W T) (keyGen : ProbComp (I → SK × VK))
    (f : T → T) (i : I) (w : W)
    (hm : ∀ keys ∈ (ProbComp.eval keyGen).support,
      ∀ t ∈ (ProbComp.eval (sig.sign (keys i).1 w)).support,
        sig.verify (keys i).2 w (f t) = true ∧ f t ≠ t) :
    (sig.auth keyGen).ufAdv (maulWith f i w) = 1 := by
  refine pr_exp_eq_one fun z hz => ?_
  obtain ⟨_, _, _, hfs, _⟩ := sig_maul_support hm hz
  simp [State.forged, hfs]

/-- A mauled signature is a globally fresh-tag forgery (`freshAdv = 1`), since `f t` was never
issued. -/
theorem sig_maul_freshAdv (sig : Sig SK VK W T) (keyGen : ProbComp (I → SK × VK))
    (f : T → T) (i : I) (w : W)
    (hm : ∀ keys ∈ (ProbComp.eval keyGen).support,
      ∀ t ∈ (ProbComp.eval (sig.sign (keys i).1 w)).support,
        sig.verify (keys i).2 w (f t) = true ∧ f t ≠ t) :
    (sig.auth keyGen).freshAdv (maulWith f i w) = 1 := by
  refine pr_exp_eq_one fun z hz => ?_
  obtain ⟨_, _, hne, hfs, _⟩ := sig_maul_support hm hz
  simp [hfs, Forgery.isFresh, hne.symm]

/-- Domain-separated `sigTagged` remains vulnerable to any signature mauling map `f : T → T` in
`ufAdv` (tag-exact unforgeability). -/
theorem sigTagged_maul_ufAdv (sig : Sig SK VK OctetString T) (keyGen : ProbComp (I → SK × VK))
    (f : T → T) (i : I) (w : WireMsg)
    (hm : ∀ keys ∈ (ProbComp.eval keyGen).support,
      ∀ t ∈ (ProbComp.eval (sig.sign (keys i).1 (taggedEnc w))).support,
        sig.verify (keys i).2 (taggedEnc w) (f t) = true ∧ f t ≠ t) :
    (sigTagged sig keyGen).ufAdv (maulWith f i w) = 1 := by
  rw [sig_suf_ufAdv]
  have hmaul : (maulWith (K := SK × VK) (P := I → VK) f i w).comap taggedEnc =
      maulWith f i (taggedEnc w) := by
    funext _; simp [Adversary.comap, maulWith, encodeQuery]
  rw [hmaul]
  exact sig_maul_ufAdv sig keyGen f i (taggedEnc w) hm

/-- ASCII-labelled `sigAsciiTagged` likewise has `ufAdv = 1` under any signature mauling map. -/
theorem sigAsciiTagged_maul_ufAdv (sig : Sig SK VK OctetString T) (keyGen : ProbComp (I → SK × VK))
    (f : T → T) (i : I) (w : WireMsg)
    (hm : ∀ keys ∈ (ProbComp.eval keyGen).support,
      ∀ t ∈ (ProbComp.eval (sig.sign (keys i).1 (asciiTaggedEnc w))).support,
        sig.verify (keys i).2 (asciiTaggedEnc w) (f t) = true ∧ f t ≠ t) :
    (sigAsciiTagged sig keyGen).ufAdv (maulWith f i w) = 1 := by
  rw [sigAsciiTagged_ufAdv]
  have hmaul : (maulWith (K := SK × VK) (P := I → VK) f i w).comap asciiTaggedEnc =
      maulWith f i (asciiTaggedEnc w) := by
    funext _; simp [Adversary.comap, maulWith, encodeQuery]
  rw [hmaul]
  exact sig_maul_ufAdv sig keyGen f i (asciiTaggedEnc w) hm

end SigDeployments

/-! ### Asymmetric (per-issuer) signature deployment -/

/-- The two parties that issue authenticated values in the moderation protocol: the Relying Party
(for `spendContext` and `refundContext`) and the Moderator (for `receipt`). -/
inductive AuthIssuer where
  /-- The Relying Party's signing key pair (issues spend and refund contexts). -/
  | relyingParty
  /-- The Moderator's signing key pair (issues receipts). -/
  | moderator
  deriving DecidableEq, Repr

/-- Embed `AuthIssuer` into `Role`. -/
def AuthIssuer.toRole : AuthIssuer → Role
  | .relyingParty => .relyingParty
  | .moderator => .moderator

/-- The issuer of an `AuthRole`, matching `AuthRole.issuer`. -/
def AuthIssuer.ofRole : AuthRole → AuthIssuer
  | .spendContext => .relyingParty
  | .receipt => .moderator
  | .refundContext => .relyingParty

/-- `AuthIssuer.ofRole` agrees with `AuthRole.issuer` on every role. -/
@[simp] theorem AuthIssuer.toRole_ofRole (r : AuthRole) :
    (AuthIssuer.ofRole r).toRole = r.issuer := by
  cases r <;> rfl

/-- Pairing `AuthIssuer.ofRole` with `taggedEnc` is injective. -/
theorem issuer_taggedEnc_injective :
    Function.Injective fun x : WireMsg => (AuthIssuer.ofRole x.role, taggedEnc x) := by
  intro x y h
  exact taggedEnc_injective (Prod.mk.inj h).2

namespace Sig

/-- The authenticator of a signature scheme with distinct Relying Party and Moderator key pairs at
each index `i : I`. Messages of type `AuthIssuer × W` are signed and verified under the key pair
of their `AuthIssuer`.

Note on corruption: because `Auth.Query.corrupt i` reveals the entire key at index `i`, corrupting
`i` exposes both the Relying Party's and the Moderator's signing keys for index `i`. This is
conservative (stronger for the adversary) for security bounds on uncorrupted indices; to model
leaking only the Relying Party's signing key while keeping the Moderator's signing key honest,
use `sig.auth` indexed by `I × AuthIssuer` directly (where `corrupt (i, .relyingParty)` leaves
`(i, .moderator)` uncorrupted). -/
def perIssuerAuth (sig : Sig SK VK W T) (keyGen : ProbComp (I → AuthIssuer → SK × VK)) :
    AuthScheme I (AuthIssuer → SK × VK) (I → AuthIssuer → VK) (AuthIssuer × W) T where
  keyGen := (fun keys => (fun i u => (keys i u).2, keys)) <$> keyGen
  issue k _ _ x := sig.sign (k x.1).1 x.2
  verify k _ _ x t := pure (sig.verify (k x.1).2 x.2 t)

/-- `perIssuerAuth` is complete when `sig` is complete on the uncurried key generator. -/
theorem Complete.perIssuerAuth {sig : Sig SK VK W T}
    {keyGen : ProbComp (I → AuthIssuer → SK × VK)}
    (h : sig.Complete (Function.uncurry <$> keyGen)) : (sig.perIssuerAuth keyGen).Complete where
  verify_of_issue pk hpk _ i x t ht _ _ ok hok := by
    have hok : ok = sig.verify (pk.2 i x.1).2 x.2 t := by simpa [Sig.perIssuerAuth] using hok
    obtain ⟨keys, hkeys, rfl⟩ : ∃ keys ∈ (ProbComp.eval keyGen).support,
        ((fun i u => (keys i u).2, keys) :
          (I → AuthIssuer → VK) × (I → AuthIssuer → SK × VK)) = pk := by
      simpa [Sig.perIssuerAuth] using hpk
    rw [hok]
    refine h (Function.uncurry keys) ?_ (i, x.1) x.2 t ht
    simp only [ProbComp.eval_map, PMF.mem_support_map_iff]
    exact ⟨keys, hkeys, rfl⟩

/-- Forward a query against `sig.perIssuerAuth` (index `I`) to `sig.auth` indexed by
`I × AuthIssuer`. Corrupting `i` corrupts both `(i, .relyingParty)` and `(i, .moderator)`. -/
def uncurryIssuerQuery : (q : Query I (AuthIssuer × W) T) →
    ProbOracleComp (Spec (I × AuthIssuer) (SK × VK) W T) (q.Resp (AuthIssuer → SK × VK))
  | .issue i (u, w) =>
    ProbOracleComp.query (spec := Spec (I × AuthIssuer) (SK × VK) W T) (.issue (i, u) w)
  | .verify i (u, w) t =>
    ProbOracleComp.query (spec := Spec (I × AuthIssuer) (SK × VK) W T) (.verify (i, u) w t)
  | .corrupt i => do
    let k₁ ← ProbOracleComp.query (spec := Spec (I × AuthIssuer) (SK × VK) W T)
      (.corrupt (i, .relyingParty))
    let k₂ ← ProbOracleComp.query (spec := Spec (I × AuthIssuer) (SK × VK) W T)
      (.corrupt (i, .moderator))
    pure fun
      | .relyingParty => k₁
      | .moderator => k₂

/-- Turn an adversary against `sig.perIssuerAuth` into an adversary against `sig.auth` indexed by
`I × AuthIssuer`. Each `issue` or `verify` query becomes one query; each `corrupt` query becomes
two. -/
def uncurryIssuerAdversary
    (A : Adversary I (AuthIssuer → SK × VK) (I → AuthIssuer → VK) (AuthIssuer × W) T β) :
    Adversary (I × AuthIssuer) (SK × VK) (I × AuthIssuer → VK) W T β :=
  fun vks => ProbOracleComp.simulate uncurryIssuerQuery (A (Function.curry vks))

/-- `uncurryIssuerAdversary` makes at most twice as many queries as `A`. -/
theorem isQueryBounded_uncurryIssuerAdversary
    {A : Adversary I (AuthIssuer → SK × VK) (I → AuthIssuer → VK) (AuthIssuer × W) T β}
    {n : ℕ} (hA : ∀ pub, (A pub).IsQueryBounded n) (vks : I × AuthIssuer → VK) :
    (uncurryIssuerAdversary A vks).IsQueryBounded (2 * n) := by
  refine ProbOracleComp.isCostBounded_simulate (cost := fun _ => 2) (fun q => ?_) ?_
  · rcases q with ⟨i, ⟨u, w⟩⟩ | ⟨i, ⟨u, w⟩, t⟩ | i
    · exact (ProbOracleComp.IsQueryBounded.query _).mono (by omega)
    · exact (ProbOracleComp.IsQueryBounded.query _).mono (by omega)
    · refine ((ProbOracleComp.IsQueryBounded.query _).bind fun _ =>
        (ProbOracleComp.IsQueryBounded.query _).bind fun _ => .pure _ 0).mono (by omega)
  · exact (Mac.isCostBounded_mul (hA (Function.curry vks)) 2).of_le fun q => by cases q <;> simp

private def uncurryIssuerIssued (x : Issued I (AuthIssuer × W) T) :
    Issued (I × AuthIssuer) W T :=
  ⟨(x.key, x.value.1), x.value.2, x.tag⟩

private theorem uncurryIssuerIssued_injective :
    Function.Injective (uncurryIssuerIssued (I := I) (W := W) (T := T)) := by
  rintro ⟨i, ⟨u, w⟩, t⟩ ⟨j, ⟨u', w'⟩, t'⟩ h
  simp only [uncurryIssuerIssued, Issued.mk.injEq, Prod.mk.injEq] at h
  obtain ⟨⟨rfl, rfl⟩, rfl, rfl⟩ := h
  rfl

private def uncurryIssuerState (a : State I (AuthIssuer → SK × VK) (AuthIssuer × W) T) :
    State (I × AuthIssuer) (SK × VK) W T where
  keys := Function.uncurry a.keys
  log := a.log.map uncurryIssuerIssued
  corrupted := a.corrupted.flatMap fun i => [(i, .moderator), (i, .relyingParty)]
  forgeries := a.forgeries.map fun f =>
    ⟨uncurryIssuerIssued f.record, f.before.map uncurryIssuerIssued⟩

private theorem uncurryIssuerState_verified [DecidableEq I] [DecidableEq W] [DecidableEq T]
    (a : State I (AuthIssuer → SK × VK) (AuthIssuer × W) T) (x : Issued I (AuthIssuer × W) T)
    (ok : Bool) :
    uncurryIssuerState (a.verified x ok) =
      (uncurryIssuerState a).verified (uncurryIssuerIssued x) ok := by
  have hcor : (uncurryIssuerIssued x).key ∈ (uncurryIssuerState a).corrupted ↔
      x.key ∈ a.corrupted := by
    rcases x with ⟨i, ⟨u, w⟩, t⟩
    cases u <;> simp [uncurryIssuerState, uncurryIssuerIssued]
  have hfresh : (uncurryIssuerState a).Fresh (uncurryIssuerIssued x) ↔ a.Fresh x := by
    rw [State.Fresh, State.Fresh, hcor]
    simp only [uncurryIssuerState, List.mem_map_of_injective uncurryIssuerIssued_injective]
  simp only [State.verified, hfresh]
  split_ifs
  · simp [uncurryIssuerState]
  · rfl

/-- **Per-issuer signatures reduce to multi-key signatures over `I × AuthIssuer`.** Strong
unforgeability of `sig.perIssuerAuth` equals strong unforgeability of `sig` indexed by
`I × AuthIssuer`, with at most a factor-of-two query overhead. -/
theorem perIssuerAuth_ufAdv [DecidableEq I] [DecidableEq W] [DecidableEq T]
    (sig : Sig SK VK W T) (keyGen : ProbComp (I → AuthIssuer → SK × VK))
    (A : Adversary I (AuthIssuer → SK × VK) (I → AuthIssuer → VK) (AuthIssuer × W) T β) :
    (sig.perIssuerAuth keyGen).ufAdv A =
      sig.sufAdv (Function.uncurry <$> keyGen) (uncurryIssuerAdversary A) := by
  unfold sufAdv AuthScheme.ufAdv AuthScheme.ufExp exp
  let G₁ : OracleGame (Spec (I × AuthIssuer) (SK × VK) W T)
      (State (I × AuthIssuer) (SK × VK) W T) (I → AuthIssuer → VK) β :=
    { init := (fun keys => (fun i u => (keys i u).2, State.init (Function.uncurry keys))) <$>
        keyGen
      oracle := oracle (sig.auth (Function.uncurry <$> keyGen))
      finish := fun _ a => a.forged }
  have hop : ProbComp.eval ((game (sig.perIssuerAuth keyGen) fun _ a => a.forged).run A) =
      ProbComp.eval ((G₁.comap (uncurryIssuerQuery (SK := SK) (VK := VK))).run A) := by
    refine OracleGame.eval_run_eq_of_represent _ _ uncurryIssuerState ?_ ?_ ?_ A
    · simp only [game, G₁, OracleGame.init_comap, perIssuerAuth, ProbComp.eval_map, PMF.map_comp]
      rfl
    · intro q a
      rw [OracleGame.oracleLaw_comap]
      rcases q with ⟨i, ⟨u, w⟩⟩ | ⟨i, ⟨u, w⟩, t⟩ | i
      · simp only [OracleGame.oracleLaw, game, G₁, oracle, uncurryIssuerQuery,
          ProbOracleComp.runWith_query, issueOracle, perIssuerAuth, Sig.auth, ProbComp.eval_bind,
          ProbComp.eval_pure, PMF.map_bind, PMF.pure_map, Prod.map_apply, id_eq]
        congr 1; funext t
        simp [uncurryIssuerState, uncurryIssuerIssued, State.issued]
      · simp only [OracleGame.oracleLaw, game, G₁, oracle, uncurryIssuerQuery,
          ProbOracleComp.runWith_query, verifyOracle, perIssuerAuth, Sig.auth, ProbComp.eval_bind,
          ProbComp.eval_pure, PMF.pure_bind, PMF.pure_map, Prod.map_apply, id_eq,
          uncurryIssuerState_verified]
        rfl
      · simp only [OracleGame.oracleLaw, game, G₁, oracle, uncurryIssuerQuery,
          ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure,
          corruptOracle, ProbComp.eval_pure, PMF.pure_bind, PMF.pure_map, Prod.map_apply, id_eq,
          State.keys_corrupt]
        simp only [uncurryIssuerState, Function.uncurry_apply_pair, State.corrupt,
          List.flatMap_cons, List.cons_append, List.nil_append]
        exact congrArg (fun f => PMF.pure (f, _)) (funext fun u => by cases u <;> rfl)
    · intro _ a
      simp [game, G₁, State.forged, uncurryIssuerState]
  rw [hop, OracleGame.eval_run_comap]
  simp only [OracleGame.run, G₁, game, Sig.auth, uncurryIssuerAdversary, ProbComp.eval_bind,
    ProbComp.eval_map, PMF.bind_map, Function.comp_def]
  rfl

end Sig

section SigAsym

variable [DecidableEq I] [DecidableEq T]

/-- **The asymmetric signature deployment** for non-co-located Relying Parties and Moderators
(`{#spend-context}`): each index `i` holds two distinct key pairs, one for the Relying Party
(signing `spendContext` and `refundContext`) and one for the Moderator (signing `receipt`),
selected by `AuthIssuer.ofRole` (matching `AuthRole.issuer`). Values are still encoded with
`taggedEnc` because the Relying Party signs both `spendContext` and `refundContext` under its own
key. Note that in `AuthScheme`, `corrupt i` reveals both key pairs for index `i` (conservative
for bounds on uncorrupted indices; see `Sig.perIssuerAuth`). -/
def sigAsym (sig : Sig SK VK OctetString T) (keyGen : ProbComp (I → AuthIssuer → SK × VK)) :
    AuthScheme I (AuthIssuer → SK × VK) (I → AuthIssuer → VK) WireMsg T :=
  (sig.perIssuerAuth keyGen).comap fun x => (AuthIssuer.ofRole x.role, taggedEnc x)

omit [DecidableEq I] [DecidableEq T] in
/-- `sigAsym` is complete whenever `sig` is complete on the uncurried key generator. -/
theorem sigAsym_complete {sig : Sig SK VK OctetString T}
    {keyGen : ProbComp (I → AuthIssuer → SK × VK)}
    (h : sig.Complete (Function.uncurry <$> keyGen)) : (sigAsym sig keyGen).Complete :=
  h.perIssuerAuth.comap _

/-- **The asymmetric signature deployment reduces to multi-key strong unforgeability of `sig`
over `I × AuthIssuer`.** As with `macPerRole_ufAdv_eq_sufAdv`, this equality holds for any
`keyGen`; meaningful security requires `keyGen` to draw independent key pairs for each
`(i, issuer)` pair, as in `MoleSpec.Deploy.sigAsym_ufAdv_le_sufCma` (loss `2 * N` to single-key
`Signature.Scheme.sufCmaExperiment`). -/
theorem sigAsym_ufAdv_eq_sufAdv (sig : Sig SK VK OctetString T)
    (keyGen : ProbComp (I → AuthIssuer → SK × VK))
    (A : Adversary I (AuthIssuer → SK × VK) (I → AuthIssuer → VK) WireMsg T β) :
    (sigAsym sig keyGen).ufAdv A =
      sig.sufAdv (Function.uncurry <$> keyGen)
        (Sig.uncurryIssuerAdversary
          (A.comap fun x => (AuthIssuer.ofRole x.role, taggedEnc x))) := by
  rw [sigAsym, AuthScheme.ufAdv_comap _ issuer_taggedEnc_injective, Sig.perIssuerAuth_ufAdv]

end SigAsym

/-! ### Per-role signature deployment -/

namespace Sig

/-- The authenticator of a signature scheme with three distinct key pairs at each index `i : I`,
one for each `AuthRole`. Because `Auth.Query.corrupt i` reveals the entire key at index `i`,
corrupting `i` reveals all three role key pairs for `i` (conservative for bounds on uncorrupted
indices; use `sig.auth` indexed by `I × AuthRole` directly to corrupt a single role's key). -/
def perRoleAuth (sig : Sig SK VK W T) (keyGen : ProbComp (I → AuthRole → SK × VK)) :
    AuthScheme I (AuthRole → SK × VK) (I → AuthRole → VK) (AuthRole × W) T where
  keyGen := (fun keys => (fun i r => (keys i r).2, keys)) <$> keyGen
  issue k _ _ x := sig.sign (k x.1).1 x.2
  verify k _ _ x t := pure (sig.verify (k x.1).2 x.2 t)

/-- `perRoleAuth` is complete when `sig` is complete on the uncurried key generator. -/
theorem Complete.perRoleAuth {sig : Sig SK VK W T}
    {keyGen : ProbComp (I → AuthRole → SK × VK)}
    (h : sig.Complete (Function.uncurry <$> keyGen)) : (sig.perRoleAuth keyGen).Complete where
  verify_of_issue pk hpk _ i x t ht _ _ ok hok := by
    have hok : ok = sig.verify (pk.2 i x.1).2 x.2 t := by simpa [Sig.perRoleAuth] using hok
    obtain ⟨keys, hkeys, rfl⟩ : ∃ keys ∈ (ProbComp.eval keyGen).support,
        ((fun i r => (keys i r).2, keys) :
          (I → AuthRole → VK) × (I → AuthRole → SK × VK)) = pk := by
      simpa [Sig.perRoleAuth] using hpk
    rw [hok]
    refine h (Function.uncurry keys) ?_ (i, x.1) x.2 t ht
    simp only [ProbComp.eval_map, PMF.mem_support_map_iff]
    exact ⟨keys, hkeys, rfl⟩

/-- Turn an adversary against `sig.perRoleAuth` into an adversary against `sig.auth` indexed by
`I × AuthRole`, reusing `Mac.uncurryQuery`. Each `issue` or `verify` query becomes one query; each
`corrupt` query becomes three. -/
def uncurryRoleAdversary
    (A : Adversary I (AuthRole → SK × VK) (I → AuthRole → VK) (AuthRole × W) T β) :
    Adversary (I × AuthRole) (SK × VK) (I × AuthRole → VK) W T β :=
  fun vks => ProbOracleComp.simulate (Mac.uncurryQuery (K := SK × VK)) (A (Function.curry vks))

/-- `uncurryRoleAdversary` makes at most three times as many queries as `A`. -/
theorem isQueryBounded_uncurryRoleAdversary
    {A : Adversary I (AuthRole → SK × VK) (I → AuthRole → VK) (AuthRole × W) T β}
    {n : ℕ} (hA : ∀ pub, (A pub).IsQueryBounded n) (vks : I × AuthRole → VK) :
    (uncurryRoleAdversary A vks).IsQueryBounded (3 * n) := by
  refine ProbOracleComp.isCostBounded_simulate (cost := fun _ => 3) (fun q => ?_) ?_
  · rcases q with ⟨i, ⟨r, w⟩⟩ | ⟨i, ⟨r, w⟩, t⟩ | i
    · exact (ProbOracleComp.IsQueryBounded.query _).mono (by omega)
    · exact (ProbOracleComp.IsQueryBounded.query _).mono (by omega)
    · refine ((ProbOracleComp.IsQueryBounded.query _).bind fun _ =>
        (ProbOracleComp.IsQueryBounded.query _).bind fun _ =>
          (ProbOracleComp.IsQueryBounded.query _).bind fun _ => .pure _ 0).mono (by omega)
  · exact (Mac.isCostBounded_mul (hA (Function.curry vks)) 3).of_le fun q => by cases q <;> simp

/-- **Per-role signatures reduce to multi-key signatures over `I × AuthRole`.** Strong
unforgeability of `sig.perRoleAuth` equals strong unforgeability of `sig` indexed by
`I × AuthRole`, with at most a factor-of-three query overhead. -/
theorem perRoleAuth_ufAdv [DecidableEq I] [DecidableEq W] [DecidableEq T]
    (sig : Sig SK VK W T) (keyGen : ProbComp (I → AuthRole → SK × VK))
    (A : Adversary I (AuthRole → SK × VK) (I → AuthRole → VK) (AuthRole × W) T β) :
    (sig.perRoleAuth keyGen).ufAdv A =
      sig.sufAdv (Function.uncurry <$> keyGen) (uncurryRoleAdversary A) := by
  unfold sufAdv AuthScheme.ufAdv AuthScheme.ufExp exp
  let G₁ : OracleGame (Spec (I × AuthRole) (SK × VK) W T)
      (State (I × AuthRole) (SK × VK) W T) (I → AuthRole → VK) β :=
    { init := (fun keys => (fun i r => (keys i r).2, State.init (Function.uncurry keys))) <$>
        keyGen
      oracle := oracle (sig.auth (Function.uncurry <$> keyGen))
      finish := fun _ a => a.forged }
  have hop : ProbComp.eval ((game (sig.perRoleAuth keyGen) fun _ a => a.forged).run A) =
      ProbComp.eval ((G₁.comap (Mac.uncurryQuery (K := SK × VK))).run A) := by
    refine OracleGame.eval_run_eq_of_represent _ _ Mac.uncurryState ?_ ?_ ?_ A
    · simp only [game, G₁, OracleGame.init_comap, perRoleAuth, ProbComp.eval_map, PMF.map_comp]
      rfl
    · intro q a
      rw [OracleGame.oracleLaw_comap]
      rcases q with ⟨i, ⟨r, w⟩⟩ | ⟨i, ⟨r, w⟩, t⟩ | i
      · simp only [OracleGame.oracleLaw, game, G₁, oracle, Mac.uncurryQuery,
          ProbOracleComp.runWith_query, issueOracle, perRoleAuth, Sig.auth, ProbComp.eval_bind,
          ProbComp.eval_pure, PMF.map_bind, PMF.pure_map, Prod.map_apply, id_eq]
        congr 1; funext t
        simp [Mac.uncurryState, Mac.uncurryIssued, State.issued]
      · simp only [OracleGame.oracleLaw, game, G₁, oracle, Mac.uncurryQuery,
          ProbOracleComp.runWith_query, verifyOracle, perRoleAuth, Sig.auth, ProbComp.eval_bind,
          ProbComp.eval_pure, PMF.pure_bind, PMF.pure_map, Prod.map_apply, id_eq,
          Mac.uncurryState_verified]
        rfl
      · simp only [OracleGame.oracleLaw, game, G₁, oracle, Mac.uncurryQuery,
          ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure,
          corruptOracle, ProbComp.eval_pure, PMF.pure_bind, PMF.pure_map, Prod.map_apply, id_eq,
          State.keys_corrupt]
        simp only [Mac.uncurryState, Function.uncurry_apply_pair, State.corrupt,
          List.flatMap_cons, List.cons_append, List.nil_append]
        exact congrArg (fun f => PMF.pure (f, _)) (funext fun r => by cases r <;> rfl)
    · intro _ a
      simp [game, G₁, State.forged, Mac.uncurryState]
  rw [hop, OracleGame.eval_run_comap]
  simp only [OracleGame.run, G₁, game, Sig.auth, uncurryRoleAdversary, ProbComp.eval_bind,
    ProbComp.eval_map, PMF.bind_map, Function.comp_def]
  rfl

end Sig

section SigPerRole

variable [DecidableEq I] [DecidableEq T]

/-- **The per-role signature deployment** over the draft's untagged encoding `draftEnc`: each
index `i` holds one `(SK, VK)` key pair per `AuthRole`, so `draftEnc`'s within-role injectivity
suffices without a role label (and the Moderator's receipt key is distinct from the Relying Party's
spend and refund keys). As with `sigAsym`, `corrupt i` reveals all three key pairs for index `i`. -/
def sigPerRole (sig : Sig SK VK OctetString T) (keyGen : ProbComp (I → AuthRole → SK × VK)) :
    AuthScheme I (AuthRole → SK × VK) (I → AuthRole → VK) WireMsg T :=
  (sig.perRoleAuth keyGen).comap fun x => (x.role, draftEnc x)

omit [DecidableEq I] [DecidableEq T] in
/-- `sigPerRole` is complete whenever `sig` is complete on the uncurried key generator. -/
theorem sigPerRole_complete {sig : Sig SK VK OctetString T}
    {keyGen : ProbComp (I → AuthRole → SK × VK)}
    (h : sig.Complete (Function.uncurry <$> keyGen)) : (sigPerRole sig keyGen).Complete :=
  h.perRoleAuth.comap _

/-- Strong unforgeability of `sigPerRole` equals that of `sig.perRoleAuth` on `(role, draftEnc)`
queries. -/
theorem sigPerRole_ufAdv (sig : Sig SK VK OctetString T)
    (keyGen : ProbComp (I → AuthRole → SK × VK))
    (A : Adversary I (AuthRole → SK × VK) (I → AuthRole → VK) WireMsg T β) :
    (sigPerRole sig keyGen).ufAdv A =
      (sig.perRoleAuth keyGen).ufAdv (A.comap fun x => (x.role, draftEnc x)) :=
  AuthScheme.ufAdv_comap _ role_draftEnc_injective A

/-- **The per-role signature deployment reduces to multi-key strong unforgeability of `sig` over
`I × AuthRole`.** Meaningful security requires `keyGen` to draw independent key pairs for each
`(i, role)` pair, as in `MoleSpec.Deploy.sigPerRole_ufAdv_le_sufCma` (loss `3 * N` to single-key
`Signature.Scheme.sufCmaExperiment`). -/
theorem sigPerRole_ufAdv_eq_sufAdv (sig : Sig SK VK OctetString T)
    (keyGen : ProbComp (I → AuthRole → SK × VK))
    (A : Adversary I (AuthRole → SK × VK) (I → AuthRole → VK) WireMsg T β) :
    (sigPerRole sig keyGen).ufAdv A =
      sig.sufAdv (Function.uncurry <$> keyGen)
        (Sig.uncurryRoleAdversary (A.comap fun x => (x.role, draftEnc x))) := by
  rw [sigPerRole_ufAdv, Sig.perRoleAuth_ufAdv]

end SigPerRole

/-! ### Out-of-band lookup -/

section Lookup

variable {V : Type} [DecidableEq I] [DecidableEq V]

/-- The out-of-band deployment: the issuer keeps what it issued and returns an identifier for
it, here the number of records so far, and the verifier asks the issuer whether the identifier
belongs to the value. There are no keys. Since the value kept includes its role, this is one
table for each role.

Because `issue` uses a single global counter `log.length` across all key indices `I`, this model
is suitable for unforgeability only; do not reuse it in privacy games, as the counter leaks
cross-Relying-Party issuance volume. -/
def lookup (I V : Type) [DecidableEq I] [DecidableEq V] : AuthScheme I Unit Unit V ℕ where
  keyGen := pure ((), fun _ => ())
  issue _ log _ _ := pure log.length
  verify _ log i v t := pure (decide (⟨i, v, t⟩ ∈ log))

/-- A lookup accepts the identifiers it issued. -/
theorem lookup_complete : (lookup I V).Complete where
  verify_of_issue _ _ _ i v t _ log' hlog' ok hok := by
    have hok : ok = decide ((⟨i, v, t⟩ : Issued I V ℕ) ∈ log') := by simpa [lookup] using hok
    rw [hok]
    simpa using hlog'

/-- **A lookup in per-role records cannot be forged.** The verifier accepts a value only if the
issuer recorded it, so no adversary, however many queries it makes and whatever it corrupts,
has a forgery accepted. -/
theorem lookup_ufAdv (A : Adversary I Unit Unit V ℕ β) : (lookup I V).ufAdv A = 0 := by
  refine pr_exp_eq_zero fun z hz => ?_
  refine State.forged_eq_false_iff.mpr
    (law_invariant (fun a => a.forgeries = []) (fun _ => rfl) (fun q a ha z hz => ?_) A z hz)
  cases q with
  | issue i v => rw [(mem_support_step_issue.mp hz).2]; exact ha
  | verify i v t =>
    obtain ⟨hok, hz⟩ := mem_support_step_verify.mp hz
    have hok : z.1 = decide ((⟨i, v, t⟩ : Issued I V ℕ) ∈ a.log) := by
      simpa [lookup, Verdict] using hok
    rw [hz]
    by_cases hmem : (⟨i, v, t⟩ : Issued I V ℕ) ∈ a.log
    · rw [State.verified_of_not_fresh fun h => h.2 hmem]
      exact ha
    · rw [hok, decide_eq_false hmem, State.verified_false]
      exact ha
  | corrupt i => rw [mem_support_step_corrupt.mp hz]; exact ha

/-- The out-of-band deployment in which the issuer keeps, in one table for the three roles, the
octet strings that `draftEnc` gives. -/
def lookupBytes (I : Type) [DecidableEq I] : AuthScheme I Unit Unit WireMsg ℕ :=
  (lookup I OctetString).comap draftEnc

/-- **A lookup in shared records of octet strings confuses roles.** With one table of
`draftEnc` encodings for the three roles, the identifier issued for the spend context
`collidingSpend` is accepted for the refund context `collidingRefund`, with probability one. -/
theorem lookupBytes_roleSepAdv (i : I) :
    (lookupBytes I).roleSepAdv WireMsg.role
      (transplant i collidingSpend collidingRefund) = 1 :=
  roleSepAdv_comap_draftEnc lookup_complete i

section LookupComap

variable [DecidableEq W]

private theorem lookup_comap_forgeries_cross {enc : V → W} {role : V → AuthRole}
    (hinj : ∀ {x y : V}, role x = role y → enc x = enc y → x = y)
    (A : Adversary I Unit Unit V ℕ β) :
    ∀ z ∈ (law ((lookup I W).comap enc) A).support,
      ∀ f ∈ z.2.forgeries, Forgery.crossesRoles role f = true ∧
        Forgery.rebinds role f = false := by
  intro z hz
  refine (law_invariant
    (fun a => (∀ x ∈ a.log, x.tag < a.log.length) ∧ (a.log.map Issued.tag).Nodup ∧
      ∀ f ∈ a.forgeries, Forgery.crossesRoles role f = true ∧ Forgery.rebinds role f = false)
    (fun _ => ⟨fun _ hx => absurd hx List.not_mem_nil, by simp,
      fun _ hf => absurd hf List.not_mem_nil⟩)
    (fun q a ⟨hlt, hnd, ha⟩ z' hz' => ?_) A z hz).2.2
  cases q with
  | issue i v =>
    obtain ⟨ht, hz'⟩ := mem_support_step_issue.mp hz'
    have ht : z'.1 = a.log.length := by
      simpa [lookup, AuthScheme.comap, Issues] using ht
    rw [hz', ht]
    refine ⟨?_, ?_, ha⟩
    · intro x hx
      simp only [State.log_issued, List.length_append, List.length_singleton]
      rcases List.mem_append.mp hx with hx | hx
      · exact Nat.lt_succ_of_lt (hlt x hx)
      · rw [List.mem_singleton.mp hx]; exact Nat.lt_succ_self _
    · simp only [State.log_issued, List.map_append, List.map_singleton]
      refine List.Nodup.append hnd (List.nodup_singleton _) fun n hn hn' => ?_
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hn
      have := hlt x hx
      rw [List.mem_singleton.mp hn'] at this
      exact Nat.lt_irrefl _ this
  | corrupt i =>
    rw [mem_support_step_corrupt.mp hz']
    exact ⟨hlt, hnd, ha⟩
  | verify i v t =>
    obtain ⟨hok, hz'⟩ := mem_support_step_verify.mp hz'
    have hok : z'.1 = decide ((⟨i, enc v, t⟩ : Issued I W ℕ) ∈ a.log.map (Issued.map enc)) := by
      simpa [lookup, AuthScheme.comap, Verdict] using hok
    rw [hz']
    refine ⟨by simpa using hlt, by simpa using hnd, ?_⟩
    rw [State.verified]
    split_ifs with hc
    · obtain ⟨hz1, -, hnot⟩ := hc
      have hmem : (⟨i, enc v, t⟩ : Issued I W ℕ) ∈ a.log.map (Issued.map enc) :=
        of_decide_eq_true (hok.symm.trans hz1)
      obtain ⟨y, hy, hyx⟩ := List.mem_map.mp hmem
      simp only [Issued.map, Issued.mk.injEq] at hyx
      obtain ⟨hyk, hyenc, hyt⟩ := hyx
      have hne : y.value ≠ v := by
        intro hv
        apply hnot
        have hyeq : y = ⟨i, v, t⟩ := by cases y; simp_all
        exact hyeq ▸ hy
      have hrole : role y.value ≠ role v := fun hr => hne (hinj hr hyenc)
      intro f hf
      rcases List.mem_append.mp hf with hf | hf
      · exact ha f hf
      · obtain rfl := List.mem_singleton.mp hf
        refine ⟨List.any_eq_true.mpr ⟨y, hy, by simp [hyk, hyt, hrole]⟩, ?_⟩
        rw [Forgery.rebinds, Forgery.reuses, List.any_eq_false]
        intro y' hy'
        simp only [Bool.and_eq_true, decide_eq_true_eq, not_and]
        rintro ⟨_, hy't⟩ hy'r
        have hyy' : y = y' := List.inj_on_of_nodup_map hnd hy hy' (hyt.trans hy't.symm)
        exact hrole (hyy' ▸ hy'r)
    · exact ha

/-- A lookup table indexed through an encoding that is injective on each role cannot be forged
within a role: every accepted forgery moves an identifier from one role to another. -/
theorem lookup_comap_ufRoleAdv {enc : V → W} {role : V → AuthRole}
    (hinj : ∀ {x y : V}, role x = role y → enc x = enc y → x = y)
    (A : Adversary I Unit Unit V ℕ β) :
    ((lookup I W).comap enc).ufRoleAdv role A = 0 := by
  refine pr_exp_eq_zero fun z hz => ?_
  rw [List.any_eq_false]
  intro f hf
  simp [(lookup_comap_forgeries_cross hinj A z hz f hf).1]

/-- A lookup table indexed through an encoding that is injective on each role is perfectly binding
within each role: each issued identifier is unique and determines its value once the role is
fixed. -/
theorem lookup_comap_bindAdv {enc : V → W} {role : V → AuthRole}
    (hinj : ∀ {x y : V}, role x = role y → enc x = enc y → x = y)
    (A : Adversary I Unit Unit V ℕ β) :
    ((lookup I W).comap enc).bindAdv role A = 0 := by
  refine pr_exp_eq_zero fun z hz => ?_
  rw [List.any_eq_false]
  intro f hf
  simp [(lookup_comap_forgeries_cross hinj A z hz f hf).2]

end LookupComap

/-- The shared-table lookup deployment under `draftEnc` is unforgeable within every role. Together
with `lookupBytes_roleSepAdv`, this shows its only failure is role separation. -/
theorem lookupBytes_ufRoleAdv (A : Adversary I Unit Unit WireMsg ℕ β) :
    (lookupBytes I).ufRoleAdv WireMsg.role A = 0 :=
  lookup_comap_ufRoleAdv draftEnc_injective_of_role A

/-- The shared-table lookup deployment under `draftEnc` is binding within every role. -/
theorem lookupBytes_bindAdv (A : Adversary I Unit Unit WireMsg ℕ β) :
    (lookupBytes I).bindAdv WireMsg.role A = 0 :=
  lookup_comap_bindAdv draftEnc_injective_of_role A

/-- The counter-based lookup deployment never issues the same handle twice, so `collAdv = 0`. -/
theorem lookup_collAdv (A : Adversary I Unit Unit V ℕ β) : (lookup I V).collAdv A = 0 := by
  refine pr_exp_eq_zero fun z hz => ?_
  exact (law_invariant (fun a => (∀ x ∈ a.log, x.tag < a.log.length) ∧ a.collided = false)
    (fun _ => ⟨fun _ hx => absurd hx List.not_mem_nil, rfl⟩)
    (fun q a ⟨hlt, hc⟩ z' hz' => by
      cases q with
      | issue i v =>
        obtain ⟨ht, hz'⟩ := mem_support_step_issue.mp hz'
        have ht : z'.1 = a.log.length := by simpa [lookup, Issues] using ht
        rw [hz', ht]
        refine ⟨?_, State.collided_issued_eq_false hc fun y hy => Nat.ne_of_lt (hlt y hy)⟩
        intro x hx
        simp only [State.log_issued, List.length_append, List.length_singleton]
        rcases List.mem_append.mp hx with hx | hx
        · exact Nat.lt_succ_of_lt (hlt x hx)
        · rw [List.mem_singleton.mp hx]; exact Nat.lt_succ_self _
      | verify i v t =>
        rw [(mem_support_step_verify.mp hz').2]
        exact ⟨by simpa using hlt, by simpa using hc⟩
      | corrupt i =>
        rw [mem_support_step_corrupt.mp hz']
        exact ⟨hlt, hc⟩) A z hz).2

/-- Realistic-witness role confusion for `lookupBytes`. -/
theorem lookupBytes_roleSepAdv_realistic (i : I) :
    (lookupBytes I).roleSepAdv WireMsg.role
      (transplant i realisticCollidingSpend realisticCollidingRefund) = 1 :=
  roleSepAdv_comap_draftEnc_realistic lookup_complete i

/-- Cross-key-aware `crossRoleAdv` form of `lookupBytes_roleSepAdv`. -/
theorem lookupBytes_crossRoleAdv (i : I) :
    (lookupBytes I).crossRoleAdv WireMsg.role
      (transplant i collidingSpend collidingRefund) = 1 :=
  crossRoleAdv_comap_draftEnc lookup_complete i

section LookupGen

variable [DecidableEq T]

/-- **Generalized out-of-band lookup deployment** with an arbitrary handle type `T` (such as UUIDs
or `Octets 32`) and a possibly randomized handle generator `gen : List T → ProbComp T` given the
list of handles issued so far. Verification accepts `(i, v, t)` iff `⟨i, v, t⟩` is in the issuance
log. For finite `T`, collision-freedom requires a query budget `q ≤ |T|` (see `lookupGen_collAdv`);
an unbounded generator avoiding every `used : List T` can exist only when `T` is infinite. -/
def lookupGen (I V : Type) [DecidableEq I] [DecidableEq V] (gen : List T → ProbComp T) :
    AuthScheme I Unit Unit V T where
  keyGen := pure ((), fun _ => ())
  issue _ log _ _ := gen (log.map Issued.tag)
  verify _ log i v t := pure (decide (⟨i, v, t⟩ ∈ log))

/-- `lookupGen` is complete for every handle generator `gen`. -/
theorem lookupGen_complete (gen : List T → ProbComp T) : (lookupGen I V gen).Complete where
  verify_of_issue _ _ _ i v t _ log' hlog' ok hok := by
    have hok : ok = decide ((⟨i, v, t⟩ : Issued I V T) ∈ log') := by
      simpa [lookupGen] using hok
    rw [hok]
    simpa using hlog'

/-- **A per-role `lookupGen` table cannot be forged**, for any handle generator `gen` and any
adversary (even with adaptive corruption). -/
theorem lookupGen_ufAdv (gen : List T → ProbComp T) (A : Adversary I Unit Unit V T β) :
    (lookupGen I V gen).ufAdv A = 0 := by
  refine pr_exp_eq_zero fun z hz => ?_
  refine State.forged_eq_false_iff.mpr
    (law_invariant (fun a => a.forgeries = []) (fun _ => rfl) (fun q a ha z' hz' => ?_) A z hz)
  cases q with
  | issue _ _ => rw [(mem_support_step_issue.mp hz').2]; exact ha
  | verify i v t =>
    obtain ⟨hok, hz'⟩ := mem_support_step_verify.mp hz'
    have hok : z'.1 = decide ((⟨i, v, t⟩ : Issued I V T) ∈ a.log) := by
      simpa [lookupGen, Verdict] using hok
    rw [hz']
    by_cases hmem : (⟨i, v, t⟩ : Issued I V T) ∈ a.log
    · rw [State.verified_of_not_fresh fun h => h.2 hmem]; exact ha
    · rw [hok, decide_eq_false hmem, State.verified_false]; exact ha
  | corrupt _ => rw [mem_support_step_corrupt.mp hz']; exact ha

private theorem lookupGen_runWith_collided (gen : List T → ProbComp T) {q : ℕ}
    (hgen : ∀ used, used.length < q → ∀ u ∈ (ProbComp.eval (gen used)).support, u ∉ used)
    {α : Type} {prog : ProbOracleComp (Spec I Unit V T) α} {r : ℕ}
    (hp : prog.IsQueryBounded r) :
    ∀ (a : State I Unit V T), a.log.length + r ≤ q → a.collided = false →
      ∀ z ∈ (ProbOracleComp.runWith (step (lookupGen I V gen)) prog a).support,
        z.2.collided = false := by
  induction hp with
  | pure _ _ =>
    intro a _ hc z hz
    rw [ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff] at hz
    subst hz; exact hc
  | liftBind qr cont n _ ih =>
    intro a hle hc z hz
    rcases qr with k | qr
    · change z ∈ (ProbOracleComp.runWith (step (lookupGen I V gen))
          (ProbOracleComp.sample (ProbComp.unifFin k) >>= cont) a).support at hz
      rw [ProbOracleComp.runWith_sample_bind, PMF.mem_support_bind_iff] at hz
      obtain ⟨x, -, hz⟩ := hz
      exact ih x a (by simpa only [Sum.elim_inl, Nat.add_zero] using hle) hc z hz
    · change z ∈ (ProbOracleComp.runWith (step (lookupGen I V gen))
          (ProbOracleComp.query qr >>= cont) a).support at hz
      rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
        PMF.mem_support_bind_iff] at hz
      obtain ⟨z', hstep, hz⟩ := hz
      simp only [Sum.elim_inr] at hle
      cases qr with
      | issue _ _ =>
        obtain ⟨ht, hz'⟩ := mem_support_step_issue.mp hstep
        have hlt : (a.log.map Issued.tag).length < q := by
          rw [List.length_map]; omega
        have hfresh : z'.1 ∉ a.log.map Issued.tag :=
          hgen _ hlt z'.1 (by simpa [lookupGen, Issues] using ht)
        refine ih z'.1 z'.2 ?_ ?_ z hz
        · rw [hz', State.log_issued, List.length_append, List.length_singleton]; omega
        · rw [hz']
          exact State.collided_issued_eq_false hc fun y hy hyt =>
            hfresh (List.mem_map.mpr ⟨y, hy, hyt⟩)
      | verify _ _ _ =>
        have hz' := (mem_support_step_verify.mp hstep).2
        refine ih z'.1 z'.2 ?_ ?_ z hz
        · have hl : z'.2.log.length = a.log.length := by rw [hz']; simp
          omega
        · rw [hz']; simpa using hc
      | corrupt _ =>
        have hz' := mem_support_step_corrupt.mp hstep
        refine ih z'.1 z'.2 ?_ ?_ z hz
        · have hl : z'.2.log.length = a.log.length := by rw [hz']; simp
          omega
        · rw [hz']; exact hc

/-- **A `lookupGen` table whose generator avoids already-issued handles up to `q` issuances never
collides against a `q`-query adversary.** The length guard `used.length < q` keeps `hgen`
satisfiable for finite handle types `T` (such as 128-bit UUIDs or `Octets 32`) whenever `q ≤ |T|`
via a deduplicating or rejection-sampling generator; an unbounded `∀ used, ...` hypothesis would
force `T` to be infinite, and a uniform generator without deduplication has a birthday-bound
collision probability rather than `0`. -/
theorem lookupGen_collAdv (gen : List T → ProbComp T) {q : ℕ}
    (hgen : ∀ used, used.length < q → ∀ u ∈ (ProbComp.eval (gen used)).support, u ∉ used)
    (A : Adversary I Unit Unit V T β) (hA : ∀ pub, (A pub).IsQueryBounded q) :
    (lookupGen I V gen).collAdv A = 0 := by
  refine pr_exp_eq_zero fun z hz => ?_
  obtain ⟨pk, -, hrun⟩ := mem_support_law.mp hz
  exact lookupGen_runWith_collided gen hgen (hA pk.1) (State.init pk.2)
    (by simp [State.init]) rfl z hrun

/-- A single shared `lookupGen` table storing untagged `draftEnc` octet strings for all three
roles. -/
def lookupGenBytes (I : Type) [DecidableEq I] (gen : List T → ProbComp T) :
    AuthScheme I Unit Unit WireMsg T :=
  (lookupGen I OctetString gen).comap draftEnc

/-- **A shared `lookupGenBytes` table confuses roles** (minimal witness), for any handle generator
`gen`. -/
theorem lookupGenBytes_roleSepAdv (gen : List T → ProbComp T) (i : I) :
    (lookupGenBytes I gen).roleSepAdv WireMsg.role
      (transplant i collidingSpend collidingRefund) = 1 :=
  roleSepAdv_comap_draftEnc (lookupGen_complete gen) i

/-- **A shared `lookupGenBytes` table confuses roles on realistic `U32` inputs**, for any handle
generator `gen`. -/
theorem lookupGenBytes_roleSepAdv_realistic (gen : List T → ProbComp T) (i : I) :
    (lookupGenBytes I gen).roleSepAdv WireMsg.role
      (transplant i realisticCollidingSpend realisticCollidingRefund) = 1 :=
  roleSepAdv_comap_draftEnc_realistic (lookupGen_complete gen) i

/-- Cross-key-aware `crossRoleAdv` form of `lookupGenBytes_roleSepAdv`. -/
theorem lookupGenBytes_crossRoleAdv (gen : List T → ProbComp T) (i : I) :
    (lookupGenBytes I gen).crossRoleAdv WireMsg.role
      (transplant i collidingSpend collidingRefund) = 1 :=
  crossRoleAdv_comap_draftEnc (lookupGen_complete gen) i

/-- Cross-key-aware `crossRoleAdv` form of `lookupGenBytes_roleSepAdv_realistic`. -/
theorem lookupGenBytes_crossRoleAdv_realistic (gen : List T → ProbComp T) (i : I) :
    (lookupGenBytes I gen).crossRoleAdv WireMsg.role
      (transplant i realisticCollidingSpend realisticCollidingRefund) = 1 :=
  crossRoleAdv_comap_draftEnc_realistic (lookupGen_complete gen) i

end LookupGen

end Lookup

end MoleSpec.Deploy
