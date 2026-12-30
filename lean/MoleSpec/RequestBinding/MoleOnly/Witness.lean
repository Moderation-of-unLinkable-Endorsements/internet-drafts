module

public import MoleSpec.RequestBinding.MoleOnly.Necessity
import CslibFrontier.Tactic.SuppCases

/-!
# Non-vacuous concrete witnesses for MOLE-only request binding

This module exhibits concrete, unconditional witnesses confirming that the core definitions,
honest executions, main security and privacy bounds, and probability-`1` necessity attacks of
`MoleSpec.RequestBinding.MoleOnly` are mutually consistent and free of contradictory hypotheses
(not every sibling variant — such as `S1`/`S2_discharge`, `*_keyed`, `*_wire` bounds, `*_multi`,
`S4_binary*`, or `S6_all*` — is separately instantiated):

* **Deterministic envelope codec (`bitEnvelopeCodec`):** a computable, strictly canonical
  `DeterministicEnvelopeCodec` (one bit per octet via `delimitBits` / `pairBits` / `listBits`,
  *not* RFC 8949 CBOR wire syntax), instantiated for both Endorsement redemption requests and
  16-bit VOLE-ACT presentations, with `;body` zero-circularity (`req0_wrapBody_zero_circularity`),
  header and `;body` wire-level honest traces (no separate standalone header round-trip lemma),
  bad-octet `[2]` rejection, and trailing-byte rejection (`= none`).
* **Concrete `HashCR` families and HTTP requests:** injective `List Bool` hashes (`idBodyHash`,
  `idSigBaseHash`, `idSpendHash`, each with `digestCollAdv = 0`), constant colliding hashes, an
  inhabitation-only 32-octet `WireSpendReqBinding` (`wireSpendBinding`, unused by the theorems
  below and not collision-resistant), and concrete `POST` and bodyless `GET` requests (with a
  `POST` `formatRfc9421` sanity check using schemeless `rp.example` and `checkReq` proofs).
* **16-bit (`U16`) Credential spend witnesses:**
  * `reqSoundPrimsOf` / `reqSoundPrims` (identity commitment, challenge-checking witness-in-the-
    clear proof system, and parametric `sig` / `reqEchoSig`): honest `100 → 75` spend-signed HTTP
    request trace (`honest_spend_100_to_75_eq_one`, `Pr = 1`, both `.header` and `.body`, both
    `SpendSignMode`s), honest wire-level trace (`honest_spend_wire_eq_one`, `Pr = 1`,
    `maxBodyBytes = none`), hypothesis-inhabitation instantiations of `moleOnly_act_reqBind`,
    `moleOnly_act_reqBind_voleAct_u16` (where `crsSimExtractAdv`, both `bindingExperiment` terms,
    and both `collisionExperiment` terms vanish, while `zkAdv`, `eufCmaExperiment`, and
    `q * hidingExperiment` **survive** and can reach `1`), `S4`, `H2`, `S5`, and `S6`, and concrete
    `Pr = 1` witnesses for `reqFree_spend_transplant_eq_one`,
    `colliding_spend_digest_transplant_eq_one`, `omitted_body_digest_swap_eq_one`,
    `colliding_body_digest_swap_eq_one`, and `rawIssue_shadows_spend_nf_eq_one`, alongside the
    verbatim-replay `Pr = 0` baseline `reqSound_spendTransplant_eq_zero` (there are no separate
    `Pr = 0` counterparts for `rawIssueShadowAdv` in `.honest`, `omitted_body_digest_swap` under
    `strictPol`, or `colliding_body_digest_swap` under `idSpendBinding`).
  * `reqPrivPrims` (constant commitment, constant proof, 1-bit signature): `zkAdv = 0` and
    `hideAdv = 0`, giving `spendPrivAdv = 0` (`.joint` and `.retire`) and
    `spendPrivDistinctAdv = 0`, plus `actBindAdv = 1` (`reqPriv_chalFree_spend_transplant_eq_one`)
    because its verifier ignores `chal`.
* **Endorsement witnesses (`ihatPriv` and `ihatChalFreeScheme`):** full function-table nullifier
  key (`PRF.advantage = 0`), constant commitment, and `RedeemProof := Option (List Bool)` echoing
  `some st.chal` (complete, perfectly zero-knowledge, rejecting `none` and wrong-challenge
  replays; `ihatChalFreeScheme` instead always accepts in `redeemSys.verify`). Gives an honest
  Endorsement-signed HTTP request trace (`honest_ihat_req_eq_one`, `Pr = 1`, plus wire-level
  `honest_ihat_wire_eq_one` with `maxBodyBytes = none`), hypothesis-inhabitation instantiations of
  `moleOnly_ihat_reqBind`, `moleOnly_ihat_reqBind_discharge` (for any `ext`, leaving
  `simExtractFailExperiment` and `uniformTarget` surviving), `moleOnly_ihat_S1`, and
  `moleOnly_ihat_S2`, unlinkability `unlinkAdv = 0` via `moleOnly_ihat_unlink_discharge`
  (`ihat_unlink_eq_zero`), `moleOnly_ihat_unlink_multishow` (`ihat_unlink_multishow_eq_zero`), and
  `moleOnly_ihat_unlink_cross` (`ihat_unlink_cross_eq_zero`), the verbatim-replay `Pr = 0` baseline
  `ihat_transplant_bound_eq_zero`, and concrete `Pr = 1` witnesses for all Endorsement necessity
  attacks (including `ihat_chalFree_transplant_eq_one` and `polluting_nullifier_dos_eq_one`) vs.
  `.fastPath` and `.verifyFirst` (`Pr[dos || accepted.length ≠ 1] = 0`).

## Scope note (consistency witnesses, not cryptographic instantiations)

Following `MoleSpec.Credential.Witness` and `MoleSpec.Endorsement.Witness`, these are toy
information-theoretic consistency and separation witnesses: `reqSoundPrims` is neither hiding nor
zero-knowledge; `reqEchoSig`, `reqPrivPrims.sig` (`verify _ _ σ = σ`), and `ihatSig` are not
EUF-CMA-secure; `reqPrivPrims`, `ihatPriv`, and `ihatChalFreeScheme` are neither binding nor sound;
`ihatDerive` is trivially invertible (not target-preimage-resistant); `ihatCarriers.PK = Unit`
restricts well-formed Anchor Sets to a single Anchor; `wireSpendBinding` truncates/zero-pads to 32
octets and is not collision-resistant; and `idBodyHash` / `idSigBaseHash` / `idSpendHash` are
non-compressing injective encodings rather than fixed-output cryptographic hashes such as SHA-256.
No single toy witness makes all RHS terms of `moleOnly_act_reqBind_voleAct_u16` or
`moleOnly_ihat_reqBind_discharge` simultaneously small; those instantiations are
hypothesis-inhabitation checks (collapsing only a subset of RHS terms), not `Pr = 0` or tightness
claims.
-/

@[expose] public section

namespace MoleSpec.RequestBinding.MoleOnly.Witness

open Cslib Cslib.Crypto Cslib.Probability Cslib.Crypto.Protocols
open Cslib.Crypto.AnonymousToken Cslib.Crypto.AnonymousToken.MintPresent
open MoleSpec.Credential
open scoped NNReal
open scoped MoleSpec.Endorsement
open scoped MoleSpec.RequestBinding.MoleOnly

/-! ### Computable bit-string codecs and `DeterministicEnvelopeCodec` witness -/

/-- Parse one `delimitBits`-encoded prefix together with the remaining suffix. -/
def parseDelimited : List Bool → Option (List Bool × List Bool)
  | false :: rest => some ([], rest)
  | true :: b :: rest => (parseDelimited rest).map fun p => (b :: p.1, p.2)
  | _ => none

/-- `parseDelimited` inverts `delimitBits xs ++ r`. -/
theorem parseDelimited_append :
    ∀ (xs r : List Bool), parseDelimited (delimitBits xs ++ r) = some (xs, r)
  | [], _ => rfl
  | b :: xs, r => by
    simp [delimitBits, parseDelimited, parseDelimited_append xs r]

/-- Fuel-bounded parser for `listBits`. -/
def parseListBitsAux : ℕ → List Bool → Option (List (List Bool))
  | 0, _ => none
  | _ + 1, [false] => some []
  | fuel + 1, true :: rest => do
    let (x, tail) ← parseDelimited rest
    let xs ← parseListBitsAux fuel tail
    some (x :: xs)
  | _ + 1, _ => none

/-- `parseListBitsAux` inverts `listBits xs` whenever `xs.length < fuel`. -/
theorem parseListBitsAux_listBits :
    ∀ (xs : List (List Bool)) (fuel : ℕ), xs.length < fuel →
      parseListBitsAux fuel (listBits xs) = some xs
  | [], _ + 1, _ => rfl
  | x :: xs, fuel + 1, h => by
    have h' : xs.length < fuel := Nat.lt_of_succ_lt_succ h
    simp [listBits, pairBits, parseListBitsAux, parseDelimited_append,
      parseListBitsAux_listBits xs fuel h']

private theorem length_le_listBits : ∀ (xs : List (List Bool)), xs.length ≤ (listBits xs).length
  | [] => Nat.zero_le _
  | x :: xs => by
    have ih := length_le_listBits xs
    simp only [listBits, pairBits, List.length_cons, List.length_append]
    omega

/-- Parse a `listBits`-encoded list of bit strings. -/
def parseListBits (bs : List Bool) : Option (List (List Bool)) :=
  parseListBitsAux (bs.length + 1) bs

/-- `parseListBits` inverts `listBits`. -/
theorem parseListBits_listBits (xs : List (List Bool)) :
    parseListBits (listBits xs) = some xs :=
  parseListBitsAux_listBits xs _ (Nat.lt_succ_of_le (length_le_listBits xs))

/-- Parse an `optionBits`-encoded optional bit string. -/
def parseOptionBits : List Bool → Option (Option (List Bool))
  | [false] => some none
  | true :: xs => some (some xs)
  | _ => none

/-- `parseOptionBits` inverts `optionBits`. -/
theorem parseOptionBits_optionBits :
    ∀ (o : Option (List Bool)), parseOptionBits (optionBits o) = some o
  | none => rfl
  | some _ => rfl

/-- Decode a little-endian binary bit list to a natural number. -/
def decodeNatBits : List Bool → ℕ
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * decodeNatBits bs

private theorem decodeNatBits_aux :
    ∀ (fuel n : ℕ), n < fuel → decodeNatBits (natBitsAux fuel n) = n
  | 0, _, h => by omega
  | fuel + 1, n, h => by
    unfold natBitsAux
    split_ifs with hn
    · exact hn.symm
    · have ih := decodeNatBits_aux fuel (n / 2) (by omega)
      simp only [decodeNatBits, ih]
      split_ifs with hm
      · have := of_decide_eq_true hm; omega
      · have := of_decide_eq_false (Bool.eq_false_iff.mpr hm); omega

/-- `decodeNatBits` inverts `natBits`. -/
theorem decodeNatBits_natBits (n : ℕ) : decodeNatBits (natBits n) = n :=
  decodeNatBits_aux (n + 1) n (Nat.lt_succ_self n)

/-- A computable bit-string encoder with a left-inverse decoder. -/
structure BitCodec (α : Type) where
  /-- Encode a value as a bit string. -/
  enc : α → List Bool
  /-- Decode a bit string back to a value. -/
  dec : List Bool → Option α
  /-- Left-inverse law: decoding an encoded value recovers it. -/
  dec_enc : ∀ x, dec (enc x) = some x

namespace BitCodec

/-- Identity `BitCodec` on `List Bool`. -/
def bits : BitCodec (List Bool) := ⟨id, some, fun _ => rfl⟩

/-- `BitCodec` on `Unit`. -/
def unit : BitCodec Unit := ⟨fun _ => [], fun _ => some (), fun _ => rfl⟩

/-- `BitCodec` on `Bool`. -/
def bool : BitCodec Bool where
  enc b := [b]
  dec
    | [b] => some b
    | _ => none
  dec_enc _ := rfl

/-- `BitCodec` on `ℕ` via `natBits`. -/
def nat : BitCodec ℕ := ⟨natBits, fun bs => some (decodeNatBits bs), fun n =>
  congrArg some (decodeNatBits_natBits n)⟩

/-- `BitCodec` on `Fin n`. -/
def fin (n : ℕ) : BitCodec (Fin n) where
  enc x := natBits x.val
  dec bs := if h : decodeNatBits bs < n then some ⟨decodeNatBits bs, h⟩ else none
  dec_enc x := by
    simp [decodeNatBits_natBits, x.isLt]

/-- `BitCodec` on `String` via `stringBits`. -/
def string : BitCodec String where
  enc := stringBits
  dec bs := (parseListBits bs).map fun cs =>
    String.ofList (cs.map fun c => Char.ofNat (decodeNatBits c))
  dec_enc s := by
    simp only [stringBits, parseListBits_listBits, Option.map_some, List.map_map,
      Function.comp_def, decodeNatBits_natBits, Char.ofNat_toNat, List.map_id',
      String.ofList_toList]

/-- `BitCodec` on `α × β` via `pairBits`. -/
def prod {α β : Type} (ca : BitCodec α) (cb : BitCodec β) : BitCodec (α × β) where
  enc p := pairBits (ca.enc p.1) (cb.enc p.2)
  dec bs := do
    let (a, b) ← parseDelimited bs
    let x ← ca.dec a
    let y ← cb.dec b
    some (x, y)
  dec_enc p := by
    simp [pairBits, parseDelimited_append, ca.dec_enc, cb.dec_enc]

/-- `BitCodec` on `Option α` via `optionBits`. -/
def option {α : Type} (ca : BitCodec α) : BitCodec (Option α) where
  enc o := optionBits (o.map ca.enc)
  dec bs := do
    match ← parseOptionBits bs with
    | none => some none
    | some x => (ca.dec x).map some
  dec_enc
    | none => rfl
    | some x => by simp [optionBits, parseOptionBits, ca.dec_enc]

private theorem mapM_dec_enc {α : Type} (ca : BitCodec α) :
    ∀ (xs : List α), (xs.map ca.enc).mapM ca.dec = some xs
  | [] => rfl
  | x :: xs => by simp [ca.dec_enc, mapM_dec_enc ca xs]

/-- `BitCodec` on `List α` via `listBits`. -/
def list {α : Type} (ca : BitCodec α) : BitCodec (List α) where
  enc xs := listBits (xs.map ca.enc)
  dec bs := do
    let ys ← parseListBits bs
    ys.mapM ca.dec
  dec_enc xs := by
    rw [parseListBits_listBits]
    exact mapM_dec_enc ca xs

/-- Transport a `BitCodec` across an equivalence. -/
def ofEquiv {α β : Type} (e : α ≃ β) (cb : BitCodec β) : BitCodec α where
  enc x := cb.enc (e x)
  dec bs := (cb.dec bs).map e.symm
  dec_enc x := by simp [cb.dec_enc]

/-- `BitCodec` on `OctetString` (`List (Fin 256)`). -/
def octets : BitCodec OctetString := list (fin 256)

/-- `BitCodec` on `SignedBodyEnvelope Proof`. -/
def envelope {Proof : Type} (cp : BitCodec Proof) : BitCodec (SignedBodyEnvelope Proof) :=
  ofEquiv
    { toFun := fun e => (e.contentType, e.payload, e.signatures)
      invFun := fun t => ⟨t.1, t.2.1, t.2.2⟩
      left_inv := fun ⟨_, _, _⟩ => rfl
      right_inv := fun ⟨_, _, _⟩ => rfl }
    (prod (option string) (prod (option octets) (list (prod string cp))))

end BitCodec

/-- Encode each bit as octet `0` or `1`. -/
def bitsToOctets (bs : List Bool) : OctetString :=
  bs.map fun b => if b then ⟨1, by decide⟩ else ⟨0, by decide⟩

/-- Decode an `OctetString` of `0`/`1` octets back to bits, rejecting any octet `≥ 2`. -/
def octetsToBits (os : OctetString) : Option (List Bool) :=
  os.mapM fun o =>
    if o.val = 0 then some false
    else if o.val = 1 then some true
    else none

/-- `octetsToBits` inverts `bitsToOctets`. -/
theorem octetsToBits_bitsToOctets :
    ∀ (bs : List Bool), octetsToBits (bitsToOctets bs) = some bs
  | [] => rfl
  | false :: bs => by
    have ih := octetsToBits_bitsToOctets bs
    simp only [bitsToOctets, octetsToBits, List.map_cons, Bool.false_eq_true, ↓reduceIte,
      List.mapM_cons] at ih ⊢
    rw [ih]; rfl
  | true :: bs => by
    have ih := octetsToBits_bitsToOctets bs
    simp only [bitsToOctets, octetsToBits, List.map_cons, ↓reduceIte, List.mapM_cons] at ih ⊢
    rw [ih]; rfl

/-- Computable, strictly deterministic `DeterministicEnvelopeCodec` built from any `BitCodec Proof`
(one bit per octet; a non-vacuity witness, not RFC 8949 CBOR wire syntax). -/
def bitEnvelopeCodec {Proof : Type} (cp : BitCodec Proof) :
    DeterministicEnvelopeCodec Proof where
  encode env := bitsToOctets ((BitCodec.envelope cp).enc env)
  decode raw :=
    match octetsToBits raw with
    | none => none
    | some bs =>
      match (BitCodec.envelope cp).dec bs with
      | none => none
      | some env =>
        if env.Canonical ∧ bitsToOctets ((BitCodec.envelope cp).enc env) = raw then some env
        else none
  decode_encode env hcan := by
    simp [octetsToBits_bitsToOctets, (BitCodec.envelope cp).dec_enc, hcan]
  canonical_of_decode raw env h := by
    cases ho : octetsToBits raw with
    | none => simp [ho] at h
    | some bs =>
      simp only [ho] at h
      cases hd : (BitCodec.envelope cp).dec bs with
      | none => simp [hd] at h
      | some e =>
        simp only [hd] at h
        split_ifs at h with hc
        cases h; exact hc.1
  encode_of_decode raw env h := by
    cases ho : octetsToBits raw with
    | none => simp [ho] at h
    | some bs =>
      simp only [ho] at h
      cases hd : (BitCodec.envelope cp).dec bs with
      | none => simp [hd] at h
      | some e =>
        simp only [hd] at h
        split_ifs at h with hc
        cases h; exact hc.2

/-- `bitEnvelopeCodec` rejects the non-canonical single-octet payload `[2]`. -/
theorem bitEnvelopeCodec_rejects_bad_octet {Proof : Type} (cp : BitCodec Proof) :
    (bitEnvelopeCodec cp).decode [⟨2, by decide⟩] = none := rfl

private theorem listBits_append_inj :
    ∀ {xs ys : List (List Bool)} {r₀ r₁ : List Bool},
      listBits xs ++ r₀ = listBits ys ++ r₁ → xs = ys ∧ r₀ = r₁
  | [], [], _, _, h => ⟨rfl, (List.cons.inj h).2⟩
  | [], _ :: _, _, _, h => by simp [listBits] at h
  | _ :: _, [], _, _, h => by simp [listBits] at h
  | x :: xs, y :: ys, r₀, r₁, h => by
    simp only [listBits, pairBits, List.cons_append, List.append_assoc,
      List.cons.injEq, true_and] at h
    obtain ⟨rfl, htail⟩ := delimitBits_append_inj h
    obtain ⟨rfl, hr⟩ := listBits_append_inj htail
    exact ⟨rfl, hr⟩

/-- `bitEnvelopeCodec` rejects any envelope encoding with a trailing byte appended (returning
`none`, not merely a different envelope). -/
theorem bitEnvelopeCodec_rejects_trailing {Proof : Type} (cp : BitCodec Proof)
    (env : SignedBodyEnvelope Proof) (b : Octet) :
    (bitEnvelopeCodec cp).decode ((bitEnvelopeCodec cp).encode env ++ [b]) = none := by
  cases hd : (bitEnvelopeCodec cp).decode ((bitEnvelopeCodec cp).encode env ++ [b]) with
  | none => rfl
  | some env' =>
    exfalso
    have henc := (bitEnvelopeCodec cp).encode_of_decode _ _ hd
    dsimp only [bitEnvelopeCodec] at henc
    have hdec := congrArg octetsToBits henc
    rw [octetsToBits_bitsToOctets] at hdec
    have hbit : ∃ bit : Bool,
        (BitCodec.envelope cp).enc env' = (BitCodec.envelope cp).enc env ++ [bit] := by
      have hbase := octetsToBits_bitsToOctets ((BitCodec.envelope cp).enc env)
      simp only [octetsToBits, List.mapM_append, List.mapM_cons, List.mapM_nil] at hbase hdec
      rw [hbase] at hdec
      by_cases h0 : b.val = 0
      · exact ⟨false, by simpa [h0] using hdec⟩
      · by_cases h1 : b.val = 1
        · exact ⟨true, by simpa [h1] using hdec⟩
        · simp [h0, h1] at hdec
    obtain ⟨bit, hbit⟩ := hbit
    simp only [BitCodec.envelope, BitCodec.ofEquiv, BitCodec.prod, BitCodec.list,
      Equiv.coe_fn_mk, pairBits, List.append_assoc] at hbit
    have h1 := (delimitBits_append_inj hbit).2
    have h2 := (delimitBits_append_inj h1).2
    have h3 := listBits_append_inj ((List.append_nil _).trans h2)
    cases h3.2

/-! ### Concrete `HashCR` families and 32-octet `WireSpendReqBinding` -/

/-- Injective (non-compressing) `HashCR` over `OctetString` via `bytesToBitsBE`. -/
def idBodyHash : HashCR Unit OctetString (List Bool) :=
  HashCR.ofOctets fun _ bs => bs

/-- Injective (non-compressing) `HashCR` over `SignatureBase String (List Bool)`. -/
def idSigBaseHash : HashCR Unit (SignatureBase String (List Bool)) (List Bool) :=
  HashCR.ofSignatureBase (fun _ bs => bs) stringBits stringBits_injective id Function.injective_id

/-- Injective (non-compressing) `HashCR` over `String × SignatureBase String (List Bool)`. -/
def idSpendHash : HashCR Unit (String × SignatureBase String (List Bool)) (List Bool) :=
  HashCR.ofProd (fun _ bs => bs) stringBits stringBits_injective
    idSigBaseHash.encode idSigBaseHash.encode_injective

/-- Constant (always-colliding) `HashCR` over `OctetString`. -/
def constBodyHash : HashCR Unit OctetString (List Bool) :=
  HashCR.ofOctets fun _ _ => []

/-- Constant (always-colliding) `HashCR` over `SignatureBase String (List Bool)`. -/
def constSigBaseHash : HashCR Unit (SignatureBase String (List Bool)) (List Bool) :=
  HashCR.ofSignatureBase (fun _ _ => []) stringBits stringBits_injective id Function.injective_id

/-- Constant (always-colliding) `HashCR` over `String × SignatureBase String (List Bool)`. -/
def constSpendHash : HashCR Unit (String × SignatureBase String (List Bool)) (List Bool) :=
  HashCR.ofProd (fun _ _ => []) stringBits stringBits_injective
    idSigBaseHash.encode idSigBaseHash.encode_injective

/-- `idBodyHash.eval ()` is injective. -/
theorem idBodyHash_injective : Function.Injective (idBodyHash.eval ()) :=
  idBodyHash.encode_injective

/-- `idSigBaseHash.eval ()` is injective. -/
theorem idSigBaseHash_injective : Function.Injective (idSigBaseHash.eval ()) :=
  idSigBaseHash.encode_injective

/-- `idSpendHash.eval ()` is injective. -/
theorem idSpendHash_injective : Function.Injective (idSpendHash.eval ()) :=
  idSpendHash.encode_injective

/-- `idBodyHash` has zero collision-experiment success probability for every typed finder `F`. -/
theorem idBodyHash_collExp_eq_zero (F : ProbComp (OctetString × OctetString)) (n : ℕ) :
    Experiment.succProbability (collisionExperiment (Digest := fun _ => List Bool)
      idBodyHash.evalBits (fun _ _ _ => true) (idBodyHash.toConstFinder F) n ()) = 0 := by
  rw [← idBodyHash.digestCollAdv_eq_collisionExperiment]
  exact digestCollAdv_eq_zero_of_injective idBodyHash_injective F

/-- `idSigBaseHash` has zero collision-experiment success probability for every typed finder `F`. -/
theorem idSigBaseHash_collExp_eq_zero
    (F : ProbComp (SignatureBase String (List Bool) × SignatureBase String (List Bool))) (n : ℕ) :
    Experiment.succProbability (collisionExperiment (Digest := fun _ => List Bool)
      idSigBaseHash.evalBits (fun _ _ _ => true) (idSigBaseHash.toConstFinder F) n ()) = 0 := by
  rw [← idSigBaseHash.digestCollAdv_eq_collisionExperiment]
  exact digestCollAdv_eq_zero_of_injective idSigBaseHash_injective F

/-- `idSpendHash` has zero collision-experiment success probability for every typed finder `F`. -/
theorem idSpendHash_collExp_eq_zero
    (F : ProbComp ((String × SignatureBase String (List Bool)) ×
      (String × SignatureBase String (List Bool)))) (n : ℕ) :
    Experiment.succProbability (collisionExperiment (Digest := fun _ => List Bool)
      idSpendHash.evalBits (fun _ _ _ => true) (idSpendHash.toConstFinder F) n ()) = 0 := by
  rw [← idSpendHash.digestCollAdv_eq_collisionExperiment]
  exact digestCollAdv_eq_zero_of_injective idSpendHash_injective F

/-- Injective spend-request binding (`digestCollAdv = 0` for both hashes). -/
def idSpendBinding : SpendReqBinding String String (List Bool) (List Bool) :=
  SpendReqBinding.ofHashCR idSpendHash idBodyHash ()

/-- Request-free (constant `spendDigest`) spend-request binding for sharpness witnesses. -/
def constSpendBinding : SpendReqBinding String String (List Bool) (List Bool) :=
  SpendReqBinding.ofHashCR constSpendHash idBodyHash ()

/-- Spend-request binding with injective `spendDigest` and constant (colliding) `bodyHash`. -/
def collBodySpendBinding : SpendReqBinding String String (List Bool) (List Bool) :=
  SpendReqBinding.ofHashCR idSpendHash constBodyHash ()

/-- Wire-sized 32-octet `WireSpendReqBinding` built from `HashCR.toFixedBytes 32` applied to a fresh
`HashCR.ofProd` over `ChallengeDigest` (not `idSpendHash`) and `idBodyHash`. Truncates/zero-pads to
32 octets, so it collides trivially and fails `HashCR.digestCollAdv_toFixedBytes_eq`'s `8 * 32`-bit
length premise; an inhabitation-only witness, not SHA-256. -/
def wireSpendBinding : WireSpendReqBinding String String :=
  SpendReqBinding.ofHashCR
    (HashCR.toFixedBytes 32
      (HashCR.ofProd (fun (_ : Unit) bs => bs) stringBits stringBits_injective
        (SignatureBase.encodeBits stringBits (fun d : ChallengeDigest => bytesToBitsBE d.toList))
        (SignatureBase.encodeBits_injective stringBits_injective fun a b h =>
          List.ofFn_injective (show List.ofFn a = List.ofFn b from bytesToBitsBE_injective h))))
    (HashCR.toFixedBytes 32 idBodyHash) ()

/-! ### Concrete HTTP requests, `SignatureParams`, and `VerifyPolicy` -/

/-- Primary Relying Party authority (canonicalized `host[:port]` under a fixed `https` scheme). -/
def origin0 : String := "rp.example"

/-- Distinct secondary Relying Party authority (canonicalized `host[:port]` under fixed `https`). -/
def origin1 : String := "other.example"

/-- First sample HTTP body (`"a"`). -/
def body0 : OctetString := [⟨0x61, by decide⟩]

/-- Second sample HTTP body (`"b"`). -/
def body1 : OctetString := [⟨0x62, by decide⟩]

/-- `body0` and `body1` are distinct. -/
theorem body0_ne_body1 : body0 ≠ body1 := by decide

/-- Sample `POST` request at `origin0` carrying `Content-Type`, `Content-Digest`, and one extra
header `x-action: create`. -/
def postReq (bodyHash : OctetString → List Bool) (body : OctetString) :
    HttpRequest String (List Bool) where
  method := "POST"
  origin := origin0
  targetUri := "https://rp.example/post"
  contentType := some "application/json"
  contentDigest := some (bodyHash body)
  headers := [("x-action", "create")]
  body := body

/-- Primary sample `POST` request with `idBodyHash`. -/
def req0 : HttpRequest String (List Bool) := postReq (idBodyHash.eval ()) body0

/-- Distinct sample `POST` request with `body1` and `idBodyHash`. -/
def req1 : HttpRequest String (List Bool) := postReq (idBodyHash.eval ()) body1

/-- `req0` and `req1` are distinct. -/
theorem req0_ne_req1 : req0 ≠ req1 := fun h =>
  body0_ne_body1 (congrArg HttpRequest.body h)

/-- Sample bodyless `GET` request at `origin0`. -/
def getReq : HttpRequest String (List Bool) where
  method := "GET"
  origin := origin0
  targetUri := "https://rp.example/feed"
  contentType := none
  contentDigest := none
  headers := []
  body := []

/-- Full-coverage `SignatureParams` for `postReq` in the chosen carrier mode. -/
def fullParams (carrier : CarrierMode) : SignatureParams where
  components := [.method, .authority, .targetUri, .contentType, .contentDigest, .header "x-action"]
  created := 1000
  expires := 1300
  alg := "mole-vole"
  keyid := "k1"
  tag := "mole-req"
  nonce := none
  carrier := carrier

/-- `SignatureParams` omitting `content-digest` (for the body-swap sharpness witness). -/
def noDigestParams : SignatureParams :=
  { fullParams .header with
    components := [.method, .authority, .targetUri, .contentType, .header "x-action"] }

/-- Full-coverage `SignatureParams` for the bodyless `getReq`. -/
def getParams : SignatureParams :=
  { fullParams .header with components := [.method, .authority, .targetUri] }

/-- Strict `VerifyPolicy` requiring `@authority`, `content-digest`, `content-type`, and
`FullyCovered`, pinned to `origin0` and timestamp `1100 ∈ [1000, 1300]`. -/
def strictPol : VerifyPolicy String where
  expectedOrigin := some origin0
  expectedAlg := some "mole-vole"
  expectedKeyId := some "k1"
  expectedTag := some "mole-req"
  now := some 1100
  requireAuthority := true
  requireContentDigest := true
  requireContentType := true
  requireFullCoverage := true
  expectedCarrier := none

/-- Relaxed `VerifyPolicy` allowing `content-digest` to be omitted. -/
def laxPol : VerifyPolicy String :=
  { strictPol with requireContentDigest := false, requireFullCoverage := false }

/-- Strict `VerifyPolicy` for bodyless `GET` requests (`requireFullCoverage = true`, so
`StrictBodyBound` still forbids attaching a body when `content-digest` is omitted). -/
def getPol : VerifyPolicy String :=
  { strictPol with requireContentDigest := false, requireContentType := false }

/-- Canonical `SignatureBase` of `(postReq bodyHash body, fullParams carrier)`. -/
def postSb (bodyHash : OctetString → List Bool) (body : OctetString) (carrier : CarrierMode) :
    SignatureBase String (List Bool) where
  lines :=
    [(.method, .text "POST"),
     (.authority, .origin origin0),
     (.targetUri, .text "https://rp.example/post"),
     (.contentType, .text "application/json"),
     (.contentDigest, .digest (bodyHash body)),
     (.header "x-action", .text "create")]
  params := fullParams carrier

/-- Canonical `SignatureBase` of `(req0, noDigestParams)`. -/
def noDigestSb : SignatureBase String (List Bool) where
  lines :=
    [(.method, .text "POST"),
     (.authority, .origin origin0),
     (.targetUri, .text "https://rp.example/post"),
     (.contentType, .text "application/json"),
     (.header "x-action", .text "create")]
  params := noDigestParams

/-- Canonical `SignatureBase` of `(getReq, getParams)`. -/
def getSb : SignatureBase String (List Bool) where
  lines :=
    [(.method, .text "GET"),
     (.authority, .origin origin0),
     (.targetUri, .text "https://rp.example/feed")]
  params := getParams

/-- `postReq` passes `strictPol.checkReq` in either carrier mode. -/
theorem checkReq_postReq (bodyHash : OctetString → List Bool) (body : OctetString)
    (carrier : CarrierMode) :
    strictPol.checkReq bodyHash (postReq bodyHash body) (fullParams carrier) =
      some (postSb bodyHash body carrier) := by
  have hxa : isReservedHeader "x-action" = false := by decide
  rw [VerifyPolicy.checkReq_eq_some_iff]
  constructor
  · simp [VerifyPolicy.acceptsMeta, strictPol, postReq, fullParams, HttpRequest.FullyCovered,
      HttpRequest.StrictBodyBound, HttpRequest.ContentDigestOk, hxa]
  · simp [sigBase, resolveLine, resolveComponent, postReq, fullParams, postSb, hxa,
      List.lookup]

/-- `strictPol.withOrigin origin0` equals `strictPol`. -/
theorem strictPol_withOrigin : strictPol.withOrigin origin0 = strictPol := rfl

/-- `req0` with `noDigestParams` passes `laxPol.checkReq`. -/
theorem checkReq_noDigest :
    laxPol.checkReq (idBodyHash.eval ()) req0 noDigestParams = some noDigestSb := by
  have hxa : isReservedHeader "x-action" = false := by decide
  rw [VerifyPolicy.checkReq_eq_some_iff]
  constructor
  · simp [VerifyPolicy.acceptsMeta, laxPol, strictPol, req0, postReq, noDigestParams, fullParams,
      HttpRequest.ContentDigestOk]
  · simp [sigBase, resolveLine, resolveComponent, req0, postReq, noDigestParams, fullParams,
      noDigestSb, hxa, List.lookup]

/-- Bodyless `getReq` passes `getPol.checkReq` (with `requireFullCoverage = true`). -/
theorem checkReq_getReq :
    getPol.checkReq (idBodyHash.eval ()) getReq getParams = some getSb := by
  rw [VerifyPolicy.checkReq_eq_some_iff]
  constructor
  · simp [VerifyPolicy.acceptsMeta, getPol, strictPol, getReq, getParams, fullParams,
      HttpRequest.FullyCovered, HttpRequest.StrictBodyBound, HttpRequest.ContentDigestOk]
  · simp [sigBase, resolveLine, resolveComponent, getReq, getParams, fullParams, getSb]

/-- `postReq` satisfies `BodyWellFormed` for `;body` wrapping. -/
theorem postReq_bodyWellFormed (bodyHash : OctetString → List Bool) (body : OctetString) :
    (postReq bodyHash body).BodyWellFormed bodyHash :=
  .inl ⟨rfl, rfl⟩

/-- `getReq` satisfies `BodyWellFormed` for `;body` wrapping. -/
theorem getReq_bodyWellFormed : getReq.BodyWellFormed (idBodyHash.eval ()) :=
  .inr ⟨rfl, rfl, rfl⟩

/-- `req0` and `req1` produce distinct signature bases under `idBodyHash`. -/
theorem postSb_ne (carrier : CarrierMode) :
    postSb (idBodyHash.eval ()) body0 carrier ≠ postSb (idBodyHash.eval ()) body1 carrier := by
  intro h
  have h0 := (VerifyPolicy.checkReq_eq_some_iff.mp
    (checkReq_postReq (idBodyHash.eval ()) body0 carrier)).2
  have h1 := (VerifyPolicy.checkReq_eq_some_iff.mp
    (checkReq_postReq (idBodyHash.eval ()) body1 carrier)).2
  rw [← h] at h1
  have hbh := bodyHash_eq_of_sigBase_eq h0 h1 (by simp [fullParams])
    (fun _ => rfl) (fun _ => rfl)
  exact body0_ne_body1 (idBodyHash_injective hbh)

/-- Header-carried and `;body`-carried signature bases for `req0` are distinct. -/
theorem postSb_header_ne_body :
    postSb (idBodyHash.eval ()) body0 .header ≠ postSb (idBodyHash.eval ()) body0 .body :=
  sigBase_carrier_ne
    (VerifyPolicy.checkReq_eq_some_iff.mp
      (checkReq_postReq (idBodyHash.eval ()) body0 .header)).2
    (VerifyPolicy.checkReq_eq_some_iff.mp
      (checkReq_postReq (idBodyHash.eval ()) body0 .body)).2
    (by decide)

/-- Sanity check on `SignatureBase.formatRfc9421` for a `;body`-carried `POST` signature base with
schemeless RFC 9421 `@authority` `"rp.example"`. -/
theorem formatRfc9421_body_example :
    SignatureBase.formatRfc9421
      ⟨[(.method, .text "POST"), (.authority, .origin "rp.example")],
        { getParams with components := [.method, .authority], carrier := .body }⟩ =
      "\"@method\": POST\n\"@authority\": rp.example\n\"@signature-params\": " ++
        "(\"@method\" \"@authority\");created=1000;expires=1300;alg=\"mole-vole\";" ++
        "keyid=\"k1\";tag=\"mole-req\";body" := by
  have h1 : Nat.repr 1000 = "1000" := by
    repeat rw [Nat.repr_of_ge (by decide)]
    rw [Nat.repr_of_lt (by decide), ← String.toList_inj]
    simp
  have h2 : Nat.repr 1300 = "1300" := by
    repeat rw [Nat.repr_of_ge (by decide)]
    rw [Nat.repr_of_lt (by decide), ← String.toList_inj]
    simp
  have ha : escapeSfString "mole-vole" = "mole-vole" := by decide
  have hk : escapeSfString "k1" = "k1" := by decide
  have ht : escapeSfString "mole-req" = "mole-req" := by decide
  simp [SignatureBase.formatRfc9421, SignatureParams.serialize, ComponentId.serialize,
    getParams, fullParams, h1, h2, ha, hk, ht]

/-- Concrete `;body` zero-circularity on `req0` with `bitEnvelopeCodec` and `maxBodyBytes = none`:
checks the extracted `sigBase` and that the reconstructed `R_inner` is independent of `pf₀`/`pf₁`
(does not separately assert full `extractBody` equality on `(req0, fullParams .body, pf₀)`). -/
theorem req0_wrapBody_zero_circularity {Proof : Type} (cp : BitCodec Proof) (pf₀ pf₁ : Proof) :
    (wrapBody (bitEnvelopeCodec cp) (idBodyHash.eval ()) req0 "mole" (fullParams .body) pf₀).bind
        (fun w => (extractBody (bitEnvelopeCodec cp) (idBodyHash.eval ()) none "mole" w).bind
          fun x => sigBase x.1 x.2.1) =
      some (postSb (idBodyHash.eval ()) body0 .body) ∧
    (wrapBody (bitEnvelopeCodec cp) (idBodyHash.eval ()) req0 "mole" (fullParams .body) pf₀).bind
        (fun w => (extractBody (bitEnvelopeCodec cp) (idBodyHash.eval ()) none "mole" w).map
          Prod.fst) =
      (wrapBody (bitEnvelopeCodec cp) (idBodyHash.eval ()) req0 "mole" (fullParams .body) pf₁).bind
        (fun w => (extractBody (bitEnvelopeCodec cp) (idBodyHash.eval ()) none "mole" w).map
          Prod.fst) := by
  have hz := wrapBody_zero_circularity (bitEnvelopeCodec cp) (idBodyHash.eval ()) req0 "mole"
    (fullParams .body) rfl (postReq_bodyWellFormed _ _) pf₀ pf₁
  have hsb := (VerifyPolicy.checkReq_eq_some_iff.mp
    (checkReq_postReq (idBodyHash.eval ()) body0 .body)).2
  exact ⟨hz.1.trans hsb, hz.2⟩

/-- Concrete `extractBody` rejection of a non-canonical wire body `[2]`. -/
theorem req0_extractBody_rejects_noncanonical {Proof : Type} (cp : BitCodec Proof) :
    extractBody (bitEnvelopeCodec cp) (idBodyHash.eval ()) none "mole"
      ⟨{ req0 with
          contentType := some signedBodyMediaType
          contentDigest := none
          body := [⟨2, by decide⟩] }, [("mole", fullParams .body)], []⟩ = none :=
  extractBody_rejects_noncanonical (bitEnvelopeCodec cp) _ none "mole"
    (bitEnvelopeCodec_rejects_bad_octet cp)

/-! ### Concrete 16-bit (`U16`) `VoleActPrims` soundness/binding witness -/

/-- Commitment type of the identity-commitment witness at width `w`. -/
abbrev ReqSoundCom (w : ℕ) : Type := Bool × Bool × Balance w

/-- Tag type of the identity-commitment witness at width `w`. -/
abbrev ReqSoundTag (w : ℕ) : Type := ReqSoundCom w × Unit × Bool × Bool × Balance w

/-- Carrier types for the challenge-checking, perfectly binding, perfectly
simulation-extractable VOLE-ACT witness (with `Chal := List Bool`). -/
abbrev reqSoundTypesOf (w : ℕ) (SPK SSK Sg : Type) : VoleActTypes where
  CK := Unit
  Com := ReqSoundCom w
  Opn := Unit
  SPK := SPK
  SSK := SSK
  Sg := Sg
  CRS := Unit
  Trap := Unit
  Pi := List Bool × ℕ × Bool × ℕ × Sg × Bool × ℕ
  Ctx := Bool
  Chal := List Bool
  Nf := Bool
  Salt := Unit

/-- Encode `(chal, wt)` as a proof in the clear for `reqSoundTypesOf`. -/
def encodeReqWit {w : ℕ} {SPK SSK Sg : Type} (chal : List Bool)
    (wt : SpendWit (reqSoundTypesOf w SPK SSK Sg)) : (reqSoundTypesOf w SPK SSK Sg).Pi :=
  (chal, wt.t, wt.isInit, wt.x, wt.sig, wt.nf', wt.t')

/-- Decode the witness portion of a `reqSoundTypesOf` proof. -/
def decodeReqWit {w : ℕ} {SPK SSK Sg : Type} (π : (reqSoundTypesOf w SPK SSK Sg).Pi) :
    SpendWit (reqSoundTypesOf w SPK SSK Sg) :=
  ⟨π.2.1, (), (), π.2.2.1, π.2.2.2.1, π.2.2.2.2.1, π.2.2.2.2.2.1, π.2.2.2.2.2.2, ()⟩

/-- Full-binding presentation relation for `reqSoundTypesOf` with identity commitment and `sig`. -/
def reqSoundRelOf {SPK SSK Sg : Type} (w : ℕ)
    (sig : Signature.Scheme SPK SSK (ReqSoundTag w) Sg)
    (wt : SpendWit (reqSoundTypesOf w SPK SSK Sg))
    (st : SpendStmt (reqSoundTypesOf w SPK SSK Sg)) : Prop :=
  ∃ (ht : wt.t < 2 ^ w) (hx : wt.x < 2 ^ w) (ht' : wt.t' < 2 ^ w),
    st.s < 2 ^ w ∧
    sig.verify st.pk
        (tagMsg (V := reqSoundTypesOf w SPK SSK Sg) .full
          (comMsg (V := reqSoundTypesOf w SPK SSK Sg) .full st.nf st.ctx ⟨wt.t, ht⟩)
          wt.salt wt.isInit st.ctx ⟨wt.x, hx⟩) wt.sig = true ∧
    st.com' = comMsg (V := reqSoundTypesOf w SPK SSK Sg) .full wt.nf' st.ctx ⟨wt.t', ht'⟩ ∧
    (wt.isInit = true → wt.t = 0) ∧
    wt.t + wt.x = wt.t' + st.s

/-- Decidability of `reqSoundRelOf`. -/
instance instDecidableReqSoundRelOf {SPK SSK Sg : Type} (w : ℕ)
    (sig : Signature.Scheme SPK SSK (ReqSoundTag w) Sg)
    (wt : SpendWit (reqSoundTypesOf w SPK SSK Sg))
    (st : SpendStmt (reqSoundTypesOf w SPK SSK Sg)) :
    Decidable (reqSoundRelOf w sig wt st) :=
  if ht : wt.t < 2 ^ w then
    if hx : wt.x < 2 ^ w then
      if ht' : wt.t' < 2 ^ w then
        decidable_of_iff
          (st.s < 2 ^ w ∧
            sig.verify st.pk
                (tagMsg (V := reqSoundTypesOf w SPK SSK Sg) .full
                  (comMsg (V := reqSoundTypesOf w SPK SSK Sg) .full st.nf st.ctx ⟨wt.t, ht⟩)
                  wt.salt wt.isInit st.ctx ⟨wt.x, hx⟩) wt.sig = true ∧
            st.com' = comMsg (V := reqSoundTypesOf w SPK SSK Sg) .full wt.nf' st.ctx ⟨wt.t', ht'⟩ ∧
            (wt.isInit = true → wt.t = 0) ∧
            wt.t + wt.x = wt.t' + st.s)
          ⟨fun h => ⟨ht, hx, ht', h⟩, fun ⟨_, _, _, h⟩ => h⟩
      else isFalse fun ⟨_, _, h, _⟩ => ht' h
    else isFalse fun ⟨_, h, _⟩ => hx h
  else isFalse fun ⟨h, _⟩ => ht h

/-- Primitives over `reqSoundTypesOf` parameterized by `sig`: identity commitment (perfectly
binding, not hiding) and a witness-in-the-clear proof system that also checks `π.1 = st.chal`
(complete, perfectly knowledge-sound and simulation-extractable, not zero-knowledge). -/
def reqSoundPrimsOf {SPK SSK Sg : Type} [Inhabited Sg] (w : ℕ)
    (sig : Signature.Scheme SPK SSK (ReqSoundTag w) Sg) :
    VoleActPrims w (reqSoundTypesOf w SPK SSK Sg) where
  com := { keyGen := pure (), com := fun _ m _ => m, openGen := pure () }
  sig := sig
  nizk :=
    { setup := pure ()
      prove := fun _ st wt => pure (encodeReqWit st.chal wt)
      verify := fun _ st π => decide (π.1 = st.chal ∧ reqSoundRelOf w sig (decodeReqWit π) st)
      simSetup := pure ((), ())
      simProve := fun _ _ st => pure (st.chal, 0, false, 0, default, false, 0) }

/-- Straight-line extractor for `reqSoundPrimsOf`. -/
def reqSoundExtractor {w : ℕ} {SPK SSK Sg : Type} :
    Extractor Unit Unit (SpendStmt (reqSoundTypesOf w SPK SSK Sg))
      (SpendWit (reqSoundTypesOf w SPK SSK Sg)) (reqSoundTypesOf w SPK SSK Sg).Pi :=
  fun _ _ _ π => some (decodeReqWit π)

/-- Message-echoing signature scheme over `ReqSoundTag w` (correct and message-binding, **not**
EUF-CMA-secure). -/
def reqEchoSig (w : ℕ) :
    Signature.Scheme Unit Unit (ReqSoundTag w) (Option (ReqSoundTag w)) where
  keyGen := pure ((), ())
  sign _ m := pure (some m)
  verify _ m σ := decide (σ = some m)

/-- `reqEchoSig w` is correct. -/
theorem reqEchoSig_correct (w : ℕ) : (reqEchoSig w).Correct := by
  intro _ _ m σ hσ
  simp only [reqEchoSig, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hσ
  subst hσ; exact decide_eq_true rfl

/-- Concrete `reqEchoSig`-instantiated carrier types at width `w`. -/
abbrev reqSoundTypes (w : ℕ) : VoleActTypes :=
  reqSoundTypesOf w Unit Unit (Option (ReqSoundTag w))

/-- Concrete `reqEchoSig`-instantiated `VoleActPrims` at width `w`. -/
def reqSoundPrims (w : ℕ) : VoleActPrims w (reqSoundTypes w) :=
  reqSoundPrimsOf w (reqEchoSig w)

/-- `BitCodec` for `VPres (reqSoundTypes 16)`. -/
def reqSoundPresCodec : BitCodec (VPres (reqSoundTypes 16)) :=
  let cCom : BitCodec (ReqSoundCom 16) :=
    BitCodec.prod .bool (BitCodec.prod .bool (.fin (2 ^ 16)))
  let cTag : BitCodec (ReqSoundTag 16) :=
    BitCodec.prod cCom (BitCodec.prod .unit (BitCodec.prod .bool
      (BitCodec.prod .bool (.fin (2 ^ 16)))))
  let cPi : BitCodec (reqSoundTypes 16).Pi :=
    BitCodec.prod .bits (BitCodec.prod .nat (BitCodec.prod .bool
      (BitCodec.prod .nat (BitCodec.prod (.option cTag) (BitCodec.prod .bool .nat)))))
  BitCodec.prod .bool (BitCodec.prod .nat (BitCodec.prod cCom cPi))

/-- `reqSoundPrimsOf`'s proof system is complete for `spendRel w .full`. -/
theorem reqSound_nizk_complete {SPK SSK Sg : Type} [Inhabited Sg] (w : ℕ)
    (sig : Signature.Scheme SPK SSK (ReqSoundTag w) Sg) :
    (reqSoundPrimsOf w sig).nizk.Complete (spendRel w .full (reqSoundPrimsOf w sig)) := by
  intro _ _ st wt hrel π hπ
  simp only [reqSoundPrimsOf, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hπ
  subst hπ
  exact decide_eq_true ⟨rfl, hrel⟩

/-- `voleAct w .full (reqSoundPrimsOf w sig)` is correct whenever `sig` is correct. -/
theorem reqSound_voleAct_correct {SPK SSK Sg : Type} [Inhabited Sg] (w : ℕ)
    {sig : Signature.Scheme SPK SSK (ReqSoundTag w) Sg} (hsig : sig.Correct) :
    (voleAct w .full (reqSoundPrimsOf w sig)).toActScheme.Correct
      (VoleActValid w .full (reqSoundPrimsOf w sig)) :=
  voleAct_correct w .full hsig (reqSound_nizk_complete w sig)

/-- `reqSoundPrimsOf` has zero `crsSimExtractAdv` under `simExtOfSimSetup` and
`reqSoundExtractor`. -/
theorem reqSound_crsSimExtractAdv_eq_zero {SPK SSK Sg : Type} [Inhabited Sg] [DecidableEq SPK]
    (w : ℕ) (sig : Signature.Scheme SPK SSK (ReqSoundTag w) Sg)
    (B : Unit → ProbOracleComp
      (fun _ : SpendStmt (reqSoundTypesOf w SPK SSK Sg) => (reqSoundTypesOf w SPK SSK Sg).Pi)
      (Option (SpendStmt (reqSoundTypesOf w SPK SSK Sg) × (reqSoundTypesOf w SPK SSK Sg).Pi))) :
    crsSimExtractAdv (reqSoundPrimsOf w sig).nizk
      (simExtOfSimSetup (reqSoundPrimsOf w sig).nizk) reqSoundExtractor
      (spendRel w .full (reqSoundPrimsOf w sig)) B = 0 :=
  crsSimExtractAdv_eq_zero_of_sound _ _ _ _
    (fun _ _ _ π hv => ⟨decodeReqWit π, rfl, (of_decide_eq_true hv).2⟩) B

/-- `reqSoundPrimsOf` has zero extraction-CRS distinguishing advantage. -/
theorem reqSound_extCrsAdv_eq_zero {SPK SSK Sg : Type} [Inhabited Sg] (w : ℕ)
    (sig : Signature.Scheme SPK SSK (ReqSoundTag w) Sg) (D : Unit → Experiment) :
    distAdvantage (reqSoundPrimsOf w sig).nizk.setup
      (Prod.fst <$> (pure ((), ()) : ProbComp (Unit × Unit))) D = 0 :=
  distAdvantage_eq_zero_of_eval_eq (by simp [reqSoundPrimsOf]) D

/-- `reqSoundPrimsOf` has zero `ksAdv` against `reqSoundExtractor`. -/
theorem reqSound_ksAdv_eq_zero {SPK SSK Sg : Type} [Inhabited Sg] (w : ℕ)
    (sig : Signature.Scheme SPK SSK (ReqSoundTag w) Sg)
    (B : Unit → ProbComp (List (SpendStmt (reqSoundTypesOf w SPK SSK Sg) ×
      (reqSoundTypesOf w SPK SSK Sg).Pi))) :
    ksAdv (reqSoundPrimsOf w sig).nizk (pure ((), ())) reqSoundExtractor
      (spendRel w .full (reqSoundPrimsOf w sig)) B = 0 := by
  refine pr_eq_zero_of_forall_mem_support fun o ho => ?_
  simp only [ksExperiment, pure_bind, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at ho
  obtain ⟨proofs, -, rfl⟩ := ho
  rw [List.any_eq_false]
  intro xπ _ hesc
  simp only [Escapes, reqSoundExtractor, Option.any_some, Bool.and_eq_true,
    Bool.not_eq_true'] at hesc
  exact of_decide_eq_false hesc.2 (of_decide_eq_true hesc.1).2

/-- `reqSoundPrimsOf` has zero commitment-binding probability (perfect binding). -/
theorem reqSound_binding_eq_zero {SPK SSK Sg : Type} [Inhabited Sg] (w : ℕ) (hw : 1 < 2 ^ w)
    (sig : Signature.Scheme SPK SSK (ReqSoundTag w) Sg)
    (B : Unit → ProbComp (Commitment.BindingCollision
      (ComMsg w (reqSoundTypesOf w SPK SSK Sg)) (ReqSoundCom w) Unit)) :
    Pr[((reqSoundPrimsOf w sig).com.toScheme
      (comMsg_nontrivial w hw (reqSoundTypesOf w SPK SSK Sg))).bindingExperiment B] = 0 := by
  refine pr_eq_zero_of_forall_mem_support fun o ho => ?_
  simp only [Commitment.Scheme.bindingExperiment, HashCommitment.toScheme, reqSoundPrimsOf,
    pure_bind, ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
    PMF.mem_support_pure_iff] at ho
  obtain ⟨c, -, rfl⟩ := ho
  simp only [Commitment.Scheme.isBindingCollision, Bool.and_eq_false_iff]
  by_cases h : c.msg₀ = c.msg₁
  · exact .inl (.inl (decide_eq_false (not_not.mpr h)))
  · by_cases h0 : c.msg₀ = c.commitment
    · exact .inr (decide_eq_false fun h1 => h (h0.trans h1.symm))
    · exact .inl (.inr (decide_eq_false h0))

/-! ### Honest `U16` `100 → 75` Credential-spend-signed HTTP request trace -/

/-- Two-query honest trace in `spendSignGame`: issue a `U16` Credential of balance `100` in context
`false`, then atomically sign and present `req0` (in `carrier` mode) spending `25` with refund `0`,
leaving balance `75`. -/
def honestSpend100To75Adv (carrier : CarrierMode) :
    SpendSignAdversary 16 (voleActTypes (reqSoundTypes 16)) String String (List Bool) Bool :=
  fun _ _ => do
    have h100 : 100 < 2 ^ 16 := by decide
    let some _ ← ProbOracleComp.query
        (SpendSignQuery.issue (SCtx := String) (Origin := String) (D := List Bool)
          false (⟨100, h100⟩ : U16)) | pure false
    let some (_, some _) ← ProbOracleComp.query
        (SpendSignQuery.present (w := 16) (T := voleActTypes (reqSoundTypes 16))
          0 "spend-v1" req0 (fullParams carrier) 25 0) | pure false
    pure true

/-- `honestSpend100To75Adv` makes at most `2` oracle queries. -/
theorem isQueryBounded_honestSpend100To75Adv (carrier : CarrierMode)
    (pp : Unit × Unit) (pk : Unit) :
    (honestSpend100To75Adv carrier pp pk).IsQueryBounded 2 := by
  unfold honestSpend100To75Adv
  refine ProbOracleComp.isCostBounded_query_bind (n := 1) fun r₀ => ?_
  cases r₀ with
  | none => exact .pure false 1
  | some _ =>
    refine ProbOracleComp.isCostBounded_query_bind (n := 0) fun r₁ => ?_
    rcases r₁ with _ | ⟨_, _ | _⟩ <;> exact .pure _ 0

/-- Whether slot `0` holds a live `U16` Credential of exact balance `bal`. -/
noncomputable def slot0HasBalance (bal : ℕ)
    (st : SpendSignState (voleActTypes (reqSoundTypes 16)) String String (List Bool)) : Bool :=
  match st.clients[0]? with
  | some (SpendClientSlot.live _ _ cred) =>
    decide (((voleAct 16 .full (reqSoundPrims 16)).balance cred).val = bal)
  | _ => false

/-- **Honest `U16` `100 → 75` spend-signed HTTP request trace (`Pr = 1`).** In both carrier modes
(`.header` and `.body`) and both `SpendSignMode`s, issuing `100` and signing `req0` with a spend of
`25` (refund `0`) succeeds, records `req0` with `acceptedSpendSum = 25` (conserving quota `100`),
and updates Client `0`'s live `U16` Credential balance to `75` with probability `1`. -/
theorem honest_spend_100_to_75_eq_one (mode : SpendSignMode) (carrier : CarrierMode) :
    Pr[spendSignExperiment (voleAct 16 .full (reqSoundPrims 16)).toActScheme
        idSpendBinding strictPol mode
        (fun ok st =>
          ok && slot0HasBalance 75 st &&
            decide (st.accepted.length = 1 ∧ st.acceptedSpendSum false = 25 ∧
              st.ledger.granted false = 100 ∧ st.ledger.refunded false = 0 ∧
              st.ledger.Conserved false ∧ ∃ a ∈ st.accepted, a.req = req0))
        (honestSpend100To75Adv carrier)] = 1 := by
  let S := (voleAct 16 .full (reqSoundPrims 16)).toActScheme
  have hcorr : S.Correct (VoleActValid 16 .full (reqSoundPrims 16)) :=
    reqSound_voleAct_correct 16 (reqEchoSig_correct 16)
  refine pr_eq_one_of_forall_mem_support fun b hb => ?_
  simp only [spendSignExperiment, OracleGame.run, spendSignGame, bind_assoc, pure_bind] at hb
  supp_cases hb with ⟨pp, hpp, ks, hks, z, hz, rfl⟩
  suffices h : ∀ z ∈ (ProbComp.eval (((honestSpend100To75Adv carrier pp ks.1).runState
      (spendSignOracle S idSpendBinding strictPol mode pp)).run
        (SpendSignState.empty ks.1 ks.2))).support,
      (z.1 && slot0HasBalance 75 z.2 &&
        decide (z.2.accepted.length = 1 ∧ z.2.acceptedSpendSum false = 25 ∧
          z.2.ledger.granted false = 100 ∧ z.2.ledger.refunded false = 0 ∧
          z.2.ledger.Conserved false ∧ ∃ a ∈ z.2.accepted, a.req = req0)) = true from h z hz
  unfold honestSpend100To75Adv
  refine forall_mem_support_runState_bind fun r₀ st₁ h₁ => ?_
  rw [ProbOracleComp.runState_query] at h₁
  simp only [StateT.run, spendSignOracle, SpendSignState.empty] at h₁
  supp_cases h₁ with ⟨ir, hir, o, ho, h₁⟩
  obtain ⟨resp, cred, rfl, hfin, hval, hbal⟩ := hcorr.issue hpp hks hir ho
  simp only [hfin] at h₁
  supp_cases h₁
  dsimp only
  have hupd : (S.balance cred).update 25 0 = some (⟨75, by decide⟩ : U16) := by
    rw [hbal]; decide
  have hchk : strictPol.checkReq idSpendBinding.bodyHash req0 (fullParams carrier) =
      some (postSb (idBodyHash.eval ()) body0 carrier) :=
    checkReq_postReq (idBodyHash.eval ()) body0 carrier
  refine forall_mem_support_runState_bind fun r₁ st₂ h₂ => ?_
  rw [ProbOracleComp.runState_query] at h₂
  simp only [StateT.run, spendSignOracle, hchk, List.nil_append, List.getElem?_cons_zero,
    hupd, Option.isSome_some, ↓reduceIte] at h₂
  supp_cases h₂ with ⟨op, hop, h₂⟩
  have hs : 25 ≤ (S.balance cred).val := by rw [hbal]; decide
  obtain ⟨ps, pres, rfl, hv⟩ := hcorr.present hval hs hop
  simp only [hv, Ledger.grant, Ledger.empty, List.not_mem_nil, not_false_eq_true, and_self,
    ↓reduceIte] at h₂
  supp_cases h₂ with ⟨ou, hou, h₂⟩
  obtain ⟨u, cred', rfl, -, hfu, -, hbal'⟩ := hcorr.update hval hop hupd hou
  simp only [hfu] at h₂
  supp_cases h₂
  intro z' hz'
  rw [mem_support_runState_pure hz']
  have hb75 : ((voleAct 16 .full (reqSoundPrims 16)).balance cred').val = 75 :=
    congrArg Fin.val hbal'
  simp [slot0HasBalance, hb75, SpendSignState.acceptedSpendSum, Ledger.Conserved,
    Ledger.refund, Ledger.accept]

/-- Three-query honest wire-level spend trace in `spendSignWireGame`: issue `100`, wrap a
`25`-credit spend-signed `req0` into `R_wire` (header or `;body`), and submit `R_wire`. -/
def honestSpendWireAdv (carrier : CarrierMode) :
    (Unit × Unit) → Unit → ProbOracleComp
      (SpendWireQuery.Reply (w := 16) (T := voleActTypes (reqSoundTypes 16))
        (SCtx := String) (Origin := String) (D := List Bool)) Bool :=
  fun _ _ => do
    have h100 : 100 < 2 ^ 16 := by decide
    let some _ ← ProbOracleComp.query
        (SpendWireQuery.inner (SpendSignQuery.issue false (⟨100, h100⟩ : U16))) | pure false
    let some wire ← ProbOracleComp.query
        (SpendWireQuery.spendSignWire 0 "mole" "spend-v1" req0 (fullParams carrier) 25)
      | pure false
    let some _ ← ProbOracleComp.query
        (SpendWireQuery.submitWire false "spend-v1" "mole" 25 wire) | pure false
    pure true

/-- `honestSpendWireAdv` makes at most `3` oracle queries. -/
theorem isQueryBounded_honestSpendWireAdv (carrier : CarrierMode)
    (pp : Unit × Unit) (pk : Unit) :
    (honestSpendWireAdv carrier pp pk).IsQueryBounded 3 := by
  unfold honestSpendWireAdv
  refine ProbOracleComp.isCostBounded_query_bind (n := 2) fun r₀ => ?_
  cases r₀ with
  | none => exact .pure false 2
  | some _ =>
    refine ProbOracleComp.isCostBounded_query_bind (n := 1) fun r₁ => ?_
    cases r₁ with
    | none => exact .pure false 1
    | some _ =>
      refine ProbOracleComp.isCostBounded_query_bind (n := 0) fun r₂ => ?_
      cases r₂ <;> exact .pure _ 0

/-- **Honest wire-level `U16` spend-signed request trace (`Pr = 1`)** for both `.header` and `;body`
transport using `bitEnvelopeCodec reqSoundPresCodec` (with `maxBodyBytes = none`), confirming one
accepted `req0` spend of `25` and `Ledger.Conserved false`. -/
theorem honest_spend_wire_eq_one (mode : SpendSignMode) (carrier : CarrierMode) :
    let S := (voleAct 16 .full (reqSoundPrims 16)).toActScheme
    Pr[S.setup >>= fun pp =>
      (spendSignWireGame S idSpendBinding (bitEnvelopeCodec reqSoundPresCodec) none strictPol mode
        pp (fun ok st => ok && decide (st.accepted.length = 1 ∧
          (∃ a ∈ st.accepted, a.req = req0) ∧ st.acceptedSpendSum false = 25 ∧
          st.ledger.Conserved false))).run
        (honestSpendWireAdv carrier pp)] = 1 := by
  intro S
  let fin : Bool → SpendSignState (voleActTypes (reqSoundTypes 16)) String String (List Bool) →
      Bool := fun ok st => ok && decide (st.accepted.length = 1 ∧
        (∃ a ∈ st.accepted, a.req = req0) ∧ st.acceptedSpendSum false = 25 ∧
        st.ledger.Conserved false)
  have hcorr : S.Correct (VoleActValid 16 .full (reqSoundPrims 16)) :=
    reqSound_voleAct_correct 16 (reqEchoSig_correct 16)
  have hev : ProbComp.eval (S.setup >>= fun pp =>
      (spendSignWireGame S idSpendBinding (bitEnvelopeCodec reqSoundPresCodec) none strictPol mode
        pp fin).run (honestSpendWireAdv carrier pp)) =
      ProbComp.eval (spendSignExperiment S idSpendBinding strictPol mode fin
        (spendWireToInner (bitEnvelopeCodec reqSoundPresCodec) idSpendBinding.bodyHash none
          (honestSpendWireAdv carrier))) :=
    eval_bind_congr_of_support S.setup fun pp _ => OracleGame.eval_run_comap _ _ _
  rw [hev]
  refine pr_eq_one_of_forall_mem_support fun b hb => ?_
  simp only [spendSignExperiment, OracleGame.run, spendSignGame, bind_assoc, pure_bind] at hb
  supp_cases hb with ⟨pp, hpp, ks, hks, z, hz, rfl⟩
  suffices h : ∀ z ∈ (ProbComp.eval (((spendWireToInner (bitEnvelopeCodec reqSoundPresCodec)
      idSpendBinding.bodyHash none (honestSpendWireAdv carrier) pp ks.1).runState
        (spendSignOracle S idSpendBinding strictPol mode pp)).run
          (SpendSignState.empty ks.1 ks.2))).support,
      fin z.1 z.2 = true from h z hz
  simp only [spendWireToInner, honestSpendWireAdv, ProbOracleComp.simulate_bind,
    ProbOracleComp.simulate_query, spendWireHandler]
  refine forall_mem_support_runState_bind fun r₀ st₁ h₁ => ?_
  rw [ProbOracleComp.runState_query] at h₁
  simp only [StateT.run, spendSignOracle, SpendSignState.empty] at h₁
  supp_cases h₁ with ⟨ir, hir, o, ho, h₁⟩
  obtain ⟨resp, cred, rfl, hfin, hval, hbal⟩ := hcorr.issue hpp hks hir ho
  simp only [hfin] at h₁; supp_cases h₁
  have hcan : canWrapByCarrier idSpendBinding.bodyHash req0 (fullParams carrier) = true := by
    cases carrier with
    | header => exact decide_eq_true (by decide)
    | body => exact decide_eq_true (postReq_bodyWellFormed _ _)
  simp only [ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query, spendWireHandler,
    hcan, ↓reduceIte, bind_assoc]
  have hchk : strictPol.checkReq idSpendBinding.bodyHash req0 (fullParams carrier) =
      some (postSb (idBodyHash.eval ()) body0 carrier) :=
    checkReq_postReq (idBodyHash.eval ()) body0 carrier
  have hs : 25 ≤ (S.balance cred).val := by rw [hbal]; decide
  refine forall_mem_support_runState_bind fun r₁ st₂ h₂ => ?_
  rw [ProbOracleComp.runState_query] at h₂
  simp only [StateT.run, spendSignOracle, hchk, List.nil_append, List.getElem?_cons_zero,
    hs, ↓reduceIte] at h₂
  supp_cases h₂ with ⟨op, hop, h₂⟩
  obtain ⟨ps, pres, rfl, hv⟩ := hcorr.present hval hs hop
  dsimp only at h₂; supp_cases h₂
  simp only [pure_bind]
  cases carrier with
  | header =>
    have hct : req0.contentType ≠ some signedBodyMediaType := by decide
    have hw : wrapHeader req0 "mole" (fullParams .header) pres =
        some ⟨req0, [("mole", fullParams .header)], [("mole", pres)]⟩ := by
      simp [wrapHeader, fullParams, hct]
    have hext := extractAny_wrapHeader (bitEnvelopeCodec reqSoundPresCodec)
      idSpendBinding.bodyHash none hw rfl
    simp only [wrapByCarrier, show (fullParams .header).carrier = .header from rfl, hw,
      ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query, spendWireHandler, hext]
    refine forall_mem_support_runState_bind fun r₂ st₃ h₃ => ?_
    rw [ProbOracleComp.runState_query] at h₃
    simp only [StateT.run, spendSignOracle, hchk, hv, Ledger.grant, Ledger.empty,
      List.not_mem_nil, not_false_eq_true, and_self, ↓reduceIte] at h₃
    supp_cases h₃
    intro z' hz'
    simp only [ProbOracleComp.simulate_pure] at hz'
    rw [mem_support_runState_pure hz']
    simp [fin, SpendSignState.acceptedSpendSum, Ledger.Conserved, Ledger.accept]
  | body =>
    have hwf : req0.BodyWellFormed idSpendBinding.bodyHash := postReq_bodyWellFormed _ _
    obtain ⟨w, hw⟩ : ∃ w, wrapBody (bitEnvelopeCodec reqSoundPresCodec) idSpendBinding.bodyHash
        req0 "mole" (fullParams .body) pres = some w := by
      simp [wrapBody, fullParams, hwf]
    have hext := extractAny_wrapBody (bitEnvelopeCodec reqSoundPresCodec)
      idSpendBinding.bodyHash none hw rfl
    simp only [wrapByCarrier, show (fullParams .body).carrier = .body from rfl, hw,
      ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query, spendWireHandler, hext]
    refine forall_mem_support_runState_bind fun r₂ st₃ h₃ => ?_
    rw [ProbOracleComp.runState_query] at h₃
    simp only [StateT.run, spendSignOracle, hchk, hv, Ledger.grant, Ledger.empty,
      List.not_mem_nil, not_false_eq_true, and_self, ↓reduceIte] at h₃
    supp_cases h₃
    intro z' hz'
    simp only [ProbOracleComp.simulate_pure] at hz'
    rw [mem_support_runState_pure hz']
    simp [fin, SpendSignState.acceptedSpendSum, Ledger.Conserved, Ledger.accept]

/-! ### Non-vacuity instantiations and separations for `CredentialSpendBind` -/

/-- Hypothesis-inhabitation check for `moleOnly_act_reqBind` on `reqSoundPrims 16` and
`idSpendBinding` (collapsing both `digestCollAdv` terms to `0`, not a `Pr = 0` or tightness claim):
the surviving `actBindAdv` term can reach `1` because `reqSoundPrims 16` is neither hiding nor
zero-knowledge and uses `reqEchoSig 16`. -/
theorem reqSound_act_reqBind_le {Out : Type} (mode : SpendSignMode)
    (A : SpendSignAdversary 16 (voleActTypes (reqSoundTypes 16)) String String (List Bool) Out) :
    let S := (voleAct 16 .full (reqSoundPrims 16)).toActScheme
    Pr[spendSignExperiment S idSpendBinding strictPol mode (fun _ st =>
        decide (FieldTransplanted st fun e a =>
          decide (e.req ≠ a.req ∨ e.sctx ≠ a.sctx ∨ e.sb ≠ a.sb ∨ e.s ≠ a.s))) A] ≤
      actBindAdv S idSpendBinding strictPol mode A := by
  intro S
  have h := moleOnly_act_reqBind S idSpendBinding strictPol rfl mode A
  rw [idSpendBinding, SpendReqBinding.pairDigest_ofHashCR, SpendReqBinding.bodyHash_ofHashCR,
    digestCollAdv_eq_zero_of_injective idSpendHash_injective,
    digestCollAdv_eq_zero_of_injective idBodyHash_injective,
    NNReal.coe_zero, add_zero, add_zero] at h
  exact h

/-- Hypothesis-inhabitation check for `moleOnly_act_reqBind_voleAct_u16` on `reqSoundPrimsOf 16 sig`
(`mode = .honest`, any correct `sig` including `reqEchoSig 16`, any `q`-query-bounded `A`).
Collapses only a subset of RHS terms (`crsSimExtractAdv`, both `bindingExperiment` terms, and both
`collisionExperiment` terms vanish); it is **not** a `Pr = 0` or tightness claim. Three RHS terms
survive — `zkAdv`, `Pr[sig.eufCmaExperiment]`, and `q * Adv[hidingExperiment]` — and because
`reqSoundPrimsOf` is neither hiding nor zero-knowledge, the LHS and surviving RHS can reach `1`
even for an EUF-CMA-secure `sig` (and `eufCmaExperiment` can also reach `1` for `reqEchoSig 16`). -/
theorem reqSound_act_reqBind_voleAct_u16 {SPK SSK Sg Out : Type} [Inhabited Sg]
    {sig : Signature.Scheme SPK SSK (ReqSoundTag 16) Sg} (hsig : sig.Correct)
    {A : SpendSignAdversary 16 (voleActTypes (reqSoundTypesOf 16 SPK SSK Sg))
      String String (List Bool) Out} {q : ℕ} (hA : ∀ pp pk, (A pp pk).IsQueryBounded q) :
    let P := reqSoundPrimsOf 16 sig
    let S := (voleAct 16 .full P).toActScheme
    let hM := comMsg_nontrivial 16 (by decide) (reqSoundTypesOf 16 SPK SSK Sg)
    let R := hideOneReduction P.com hM (dummyMsg 16 _) 1
      (bindHideReduction 16 (by decide) P (simExtOfSimSetup P.nizk) reqSoundExtractor
        idSpendBinding strictPol q A)
    Pr[spendSignExperiment S idSpendBinding strictPol .honest (fun _ st =>
        decide (FieldTransplanted st fun e a =>
          decide (e.req ≠ a.req ∨ e.sctx ≠ a.sctx ∨ e.sb ≠ a.sb ∨ e.s ≠ a.s))) A] ≤
      (zkAdv P.nizk (spendRel 16 .full P) (bindZkReduction 16 P idSpendBinding strictPol A) : ℝ) +
        Pr[sig.eufCmaExperiment
          (bindSigReduction 16 P (simExtOfSimSetup P.nizk) reqSoundExtractor
            idSpendBinding strictPol A)] +
        (q : ℝ) * (Adv[(P.com.toScheme hM).hidingExperiment R false,
          (P.com.toScheme hM).hidingExperiment R true] : ℝ) := by
  dsimp only
  let : DecidableEq SPK := Classical.decEq SPK
  have h := moleOnly_act_reqBind_voleAct_u16 (reqSoundPrimsOf 16 sig) hsig
    (simExtOfSimSetup (reqSoundPrimsOf 16 sig).nizk)
    (eval_fst_simExtOfSimSetup _) reqSoundExtractor idSpendHash idBodyHash 0 () strictPol rfl hA
  dsimp only at h
  rw [reqSound_crsSimExtractAdv_eq_zero, reqSound_binding_eq_zero 16 (by decide),
    reqSound_binding_eq_zero 16 (by decide), idSpendHash_collExp_eq_zero,
    idBodyHash_collExp_eq_zero, NNReal.coe_zero] at h
  simp only [add_zero] at h
  exact h

/-- Hypothesis-inhabitation check for `moleOnly_act_S4_voleAct_u16` on `reqSoundPrimsOf 16 sig`
(all modes; not a `Pr = 0` or tightness claim): `distAdvantage`, `ksAdv`, and `bindingExperiment`
vanish, leaving `Pr[sig.eufCmaExperiment]` (which can reach `1`, e.g. for `reqEchoSig 16`). -/
theorem reqSound_act_S4_le_eufCma {SPK SSK Sg : Type} [Inhabited Sg]
    (sig : Signature.Scheme SPK SSK (ReqSoundTag 16) Sg) (mode : SpendSignMode)
    (A : SpendSignAdversary 16 (voleActTypes (reqSoundTypesOf 16 SPK SSK Sg))
      String String (List Bool) Bool) :
    let P := reqSoundPrimsOf 16 sig
    let S := (voleAct 16 .full P).toActScheme
    Pr[spendSignExperiment S idSpendBinding strictPol mode (fun ctx st =>
        !decide (st.acceptedSpendSum ctx ≤ st.ledger.granted ctx + st.ledger.refunded ctx)) A] ≤
      Pr[sig.eufCmaExperiment (consSigReduction 16 P (pure ((), ())) reqSoundExtractor
        (spendConsAdv S idSpendBinding strictPol mode A))] := by
  dsimp only
  have h := moleOnly_act_S4_voleAct_u16 (reqSoundPrimsOf 16 sig) (pure ((), ()))
    reqSoundExtractor idSpendBinding strictPol mode A
  dsimp only at h
  rw [reqSound_extCrsAdv_eq_zero, NNReal.coe_zero, reqSound_ksAdv_eq_zero,
    reqSound_binding_eq_zero 16 (by decide), zero_add, zero_add, add_zero] at h
  exact h

/-- Hypothesis-inhabitation check for `moleOnly_act_H2_voleAct` on `reqSoundPrimsOf 16 sig`
(all modes; not a `Pr = 0` or tightness claim): `distAdvantage` and `ksAdv` vanish, leaving
`Pr[sig.eufCmaExperiment]` (which can reach `1`, e.g. for `reqEchoSig 16`). -/
theorem reqSound_act_H2_le_eufCma {SPK SSK Sg : Type} [Inhabited Sg]
    (sig : Signature.Scheme SPK SSK (ReqSoundTag 16) Sg) (mode : SpendSignMode)
    (A : SpendSignAdversary 16 (voleActTypes (reqSoundTypesOf 16 SPK SSK Sg))
      String String (List Bool) Bool) :
    let P := reqSoundPrimsOf 16 sig
    let S := (voleAct 16 .full P).toActScheme
    Pr[spendSignExperiment S idSpendBinding strictPol mode (fun ctx st =>
        decide (st.ledger.issuedCount ctx = 0 ∧ st.ledger.HasAccepted ctx)) A] ≤
      Pr[sig.eufCmaExperiment (forgeSigReduction 16 P (pure ((), ())) reqSoundExtractor
        (spendConsAdv S idSpendBinding strictPol mode A))] := by
  dsimp only
  have h := moleOnly_act_H2_voleAct 16 (reqSoundPrimsOf 16 sig) (pure ((), ()))
    reqSoundExtractor idSpendBinding strictPol mode A
  dsimp only at h
  rw [reqSound_extCrsAdv_eq_zero, NNReal.coe_zero, reqSound_ksAdv_eq_zero,
    zero_add, zero_add] at h
  exact h

/-- Hypothesis-inhabitation check for `moleOnly_act_S6_voleAct_u16` on `reqSoundPrimsOf 16 sig`
(`mode = .honest`, `spendS6Finish true`, assuming `sig.Correct`; not a `Pr = 0` or tightness
claim): `distAdvantage`, `ksAdv`, and `bindingExperiment` vanish, leaving
`Pr[sig.eufCmaExperiment]` (which can reach `1`, e.g. for `reqEchoSig 16`). -/
theorem reqSound_act_S6_le_eufCma {SPK SSK Sg Out : Type} [Inhabited Sg]
    {sig : Signature.Scheme SPK SSK (ReqSoundTag 16) Sg} (hsig : sig.Correct)
    (A : SpendSignAdversary 16 (voleActTypes (reqSoundTypesOf 16 SPK SSK Sg))
      String String (List Bool) Out) :
    let P := reqSoundPrimsOf 16 sig
    let S := (voleAct 16 .full P).toActScheme
    Pr[spendSignExperiment S idSpendBinding strictPol .honest (spendS6Finish true) A] ≤
      Pr[sig.eufCmaExperiment (revSigReduction 16 P (pure ((), ())) reqSoundExtractor
        (spendHonestAdv S (voleActPublicNullifier 16 .full P) idSpendBinding strictPol A))] := by
  dsimp only
  have h := moleOnly_act_S6_voleAct_u16 (reqSoundPrimsOf 16 sig) hsig (pure ((), ()))
    reqSoundExtractor idSpendBinding strictPol A
  dsimp only at h
  rw [reqSound_extCrsAdv_eq_zero, NNReal.coe_zero, reqSound_ksAdv_eq_zero,
    reqSound_binding_eq_zero 16 (by decide), zero_add, zero_add, add_zero] at h
  exact h

/-- Non-vacuous `S5` instantiation on `reqSoundPrims 16`. -/
theorem reqSound_act_S5_eq_zero {Out : Type} (mode : SpendSignMode)
    (A : SpendSignAdversary 16 (voleActTypes (reqSoundTypes 16)) String String (List Bool) Out) :
    Pr[spendSignExperiment (voleAct 16 .full (reqSoundPrims 16)).toActScheme
        idSpendBinding strictPol mode (fun _ st =>
          decide (¬st.ledger.seen.Nodup ∨
            ¬(st.accepted.map fun a => (a.ctx, a.nf)).Nodup)) A] = 0 :=
  moleOnly_act_S5 (voleAct 16 .full (reqSoundPrims 16)).toActScheme idSpendBinding strictPol mode A

/-- Verbatim-replay baseline: on `reqSoundPrims 16` with `idSpendBinding` and `strictPol`,
`spendTransplantAdv` replaying `req0`'s unmodified spend proof onto `req1` fails with probability
`1` (`Pr = 0`). Covers only verbatim replay by `spendTransplantAdv`, not an attacker re-proving with
the leaked witness-in-the-clear. -/
theorem reqSound_spendTransplant_eq_zero (mode : SpendSignMode) :
    Pr[spendSignExperiment (voleAct 16 .full (reqSoundPrims 16)).toActScheme
        idSpendBinding strictPol mode
        (fun _ st => decide (SignedTransplanted st fun e a => decide (e.req ≠ a.req)))
        (spendTransplantAdv false (⟨100, by decide⟩ : U16) 25
          "spend-v1" req0 (fullParams .header) "spend-v1" req1 (fullParams .header))] = 0 := by
  let S := (voleAct 16 .full (reqSoundPrims 16)).toActScheme
  have hcorr : S.Correct (VoleActValid 16 .full (reqSoundPrims 16)) :=
    reqSound_voleAct_correct 16 (reqEchoSig_correct 16)
  refine pr_eq_zero_of_forall_mem_support fun b hb => ?_
  simp only [spendSignExperiment, OracleGame.run, spendSignGame, bind_assoc, pure_bind] at hb
  supp_cases hb with ⟨pp, hpp, ks, hks, z, hz, rfl⟩
  refine decide_eq_false ?_
  suffices h : ∀ z ∈ (ProbComp.eval
      (((spendTransplantAdv false (⟨100, by decide⟩ : U16) 25
          "spend-v1" req0 (fullParams .header) "spend-v1" req1 (fullParams .header)
          pp ks.1).runState (spendSignOracle S idSpendBinding strictPol mode pp)).run
            (SpendSignState.empty ks.1 ks.2))).support,
      z.2.accepted = [] by
    rintro ⟨a, ha, -⟩
    rw [h z hz] at ha; cases ha
  unfold spendTransplantAdv
  refine forall_mem_support_runState_bind fun r₀ st₁ h₁ => ?_
  rw [ProbOracleComp.runState_query] at h₁
  simp only [StateT.run, spendSignOracle, SpendSignState.empty] at h₁
  supp_cases h₁ with ⟨ir, hir, o, ho, h₁⟩
  obtain ⟨resp, cred, rfl, hfin, hval, hbal⟩ := hcorr.issue hpp hks hir ho
  simp only [hfin] at h₁; supp_cases h₁
  dsimp only
  have hchk₀ := checkReq_postReq (idBodyHash.eval ()) body0 .header
  have hchk₁ := checkReq_postReq (idBodyHash.eval ()) body1 .header
  have hs : 25 ≤ (S.balance cred).val := by rw [hbal]; decide
  refine forall_mem_support_runState_bind fun r₁ st₂ h₂ => ?_
  rw [ProbOracleComp.runState_query] at h₂
  simp only [StateT.run, spendSignOracle,
    show idSpendBinding.bodyHash = idBodyHash.eval () from rfl,
    req0, hchk₀, List.nil_append, List.getElem?_cons_zero, hs, ↓reduceIte] at h₂
  supp_cases h₂ with ⟨op, hop, h₂⟩
  obtain ⟨ps, pres, rfl, hv₀⟩ := hcorr.present hval hs hop
  dsimp only at h₂; supp_cases h₂
  have hπ : pres.2.2.2.1 =
      idSpendBinding.spendDigest "spend-v1" (postSb (idBodyHash.eval ()) body0 .header) := by
    dsimp only [S, voleAct, reqSoundPrims, reqSoundPrimsOf] at hv₀
    split at hv₀
    · rename_i hok
      exact (of_decide_eq_true hok.2).1
    · cases hv₀
  have hne : idSpendBinding.spendDigest "spend-v1" (postSb (idBodyHash.eval ()) body0 .header) ≠
      idSpendBinding.spendDigest "spend-v1" (postSb (idBodyHash.eval ()) body1 .header) := by
    intro heq
    have := idSpendHash_injective heq
    exact postSb_ne .header (Prod.mk.inj this).2
  have hv₁ : S.verify pp ks.2 false
      (idSpendBinding.spendDigest "spend-v1" (postSb (idBodyHash.eval ()) body1 .header)) pres =
      none := by
    dsimp only [S, voleAct, reqSoundPrims, reqSoundPrimsOf]
    exact ite_eq_right fun hok => hne (hπ.symm.trans (of_decide_eq_true hok.2).1)
  dsimp only
  refine forall_mem_support_runState_bind fun r₂ st₃ h₃ => ?_
  rw [ProbOracleComp.runState_query] at h₃
  simp only [StateT.run, spendSignOracle,
    show idSpendBinding.bodyHash = idBodyHash.eval () from rfl,
    req1, hchk₁, hv₁] at h₃
  supp_cases h₃
  intro z' hz'
  rw [mem_support_runState_pure hz']

/-- Concrete `U16` witness for `reqFree_spend_transplant_eq_one` (`Pr = 1`). -/
theorem reqSound_reqFree_spend_transplant_eq_one (mode : SpendSignMode) :
    Pr[spendSignExperiment (voleAct 16 .full (reqSoundPrims 16)).toActScheme
        constSpendBinding strictPol mode
        (fun _ st => decide (SignedTransplanted st fun e a => decide (e.req ≠ a.req)))
        (spendTransplantAdv false (⟨100, by decide⟩ : U16) 25
          "spend-v1" req0 (fullParams .header) "spend-v1" req1 (fullParams .header))] = 1 :=
  reqFree_spend_transplant_eq_one (reqSound_voleAct_correct 16 (reqEchoSig_correct 16))
    constSpendBinding (fun _ _ _ => rfl) strictPol mode false ⟨100, by decide⟩ (by decide)
    "spend-v1" (checkReq_postReq _ body0 .header) (checkReq_postReq _ body1 .header) req0_ne_req1

/-- Concrete `U16` witness for `colliding_spend_digest_transplant_eq_one` (`Pr = 1`, using
`constSpendBinding` across distinct spend contexts `"spend-v1"` and `"spend-v2"` and distinct
requests `req0 ≠ req1`). -/
theorem reqSound_colliding_spend_digest_transplant_eq_one (mode : SpendSignMode) :
    Pr[spendSignExperiment (voleAct 16 .full (reqSoundPrims 16)).toActScheme
        constSpendBinding strictPol mode
        (fun _ st => decide (SignedTransplanted st fun e a => decide (e.req ≠ a.req)))
        (spendTransplantAdv false (⟨100, by decide⟩ : U16) 25
          "spend-v1" req0 (fullParams .header) "spend-v2" req1 (fullParams .header))] = 1 :=
  colliding_spend_digest_transplant_eq_one (reqSound_voleAct_correct 16 (reqEchoSig_correct 16))
    constSpendBinding strictPol mode false ⟨100, by decide⟩ (by decide)
    (checkReq_postReq _ body0 .header) (checkReq_postReq _ body1 .header) rfl req0_ne_req1

/-- Concrete `U16` witness for `omitted_body_digest_swap_eq_one` (`Pr = 1`). -/
theorem reqSound_omitted_body_digest_swap_eq_one (mode : SpendSignMode) :
    Pr[spendSignExperiment (voleAct 16 .full (reqSoundPrims 16)).toActScheme
        idSpendBinding laxPol mode
        (fun _ st => decide (SignedTransplanted st fun e a => decide (e.req.body ≠ a.req.body)))
        (spendTransplantAdv false (⟨100, by decide⟩ : U16) 25
          "spend-v1" req0 noDigestParams "spend-v1"
          { req0 with contentDigest := none, body := body1 } noDigestParams)] = 1 :=
  omitted_body_digest_swap_eq_one (reqSound_voleAct_correct 16 (reqEchoSig_correct 16))
    idSpendBinding laxPol rfl rfl rfl mode false ⟨100, by decide⟩ (by decide) "spend-v1"
    (by decide) checkReq_noDigest none body0_ne_body1

/-- Concrete `U16` witness for `colliding_body_digest_swap_eq_one` (`Pr = 1`, even under
`strictPol` with `requireFullCoverage = true`). -/
theorem reqSound_colliding_body_digest_swap_eq_one (mode : SpendSignMode) :
    let r₀ := postReq (constBodyHash.eval ()) body0
    Pr[spendSignExperiment (voleAct 16 .full (reqSoundPrims 16)).toActScheme
        collBodySpendBinding strictPol mode
        (fun _ st => decide (SignedTransplanted st fun e a => decide (e.req.body ≠ a.req.body)))
        (spendTransplantAdv false (⟨100, by decide⟩ : U16) 25
          "spend-v1" r₀ (fullParams .header) "spend-v1"
          { r₀ with body := body1 } (fullParams .header))] = 1 :=
  colliding_body_digest_swap_eq_one (reqSound_voleAct_correct 16 (reqEchoSig_correct 16))
    collBodySpendBinding strictPol mode false ⟨100, by decide⟩ (by decide) "spend-v1"
    (by simp [fullParams]) (checkReq_postReq _ body0 .header) body0_ne_body1 rfl

/-- Concrete `U16` witness for `rawIssue_shadows_spend_nf_eq_one` (`Pr = 1` in `.full`, even with
injective `idSpendBinding` and `strictPol`, while `Ledger.Conserved` still holds). -/
theorem reqSound_rawIssue_shadows_eq_one :
    Pr[spendSignExperiment (voleAct 16 .full (reqSoundPrims 16)).toActScheme
        idSpendBinding strictPol .full
        (fun _ st => decide (SignedTransplanted st (fun e a => decide (e.req ≠ a.req)) ∧
          st.ledger.Conserved false))
        (rawIssueShadowAdv 16 (reqSoundPrims 16) idSpendBinding false (⟨100, by decide⟩ : U16) 25
          "spend-v1" req0 (fullParams .header) "spend-v1" req1 (fullParams .header)
          (postSb (idBodyHash.eval ()) body1 .header))] = 1 :=
  rawIssue_shadows_spend_nf_eq_one 16 (reqEchoSig_correct 16)
    (reqSound_nizk_complete 16 (reqEchoSig 16)) idSpendBinding strictPol false
    ⟨100, by decide⟩ (by decide) (checkReq_postReq _ body0 .header)
    (checkReq_postReq _ body1 .header) req0_ne_req1

/-! ### Concrete 16-bit (`U16`) `VoleActPrims` privacy witness -/

/-- Carrier types for the perfectly hiding, perfectly zero-knowledge VOLE-ACT witness with
`Chal := List Bool`. -/
abbrev reqPrivTypes : VoleActTypes where
  CK := Unit
  Com := Unit
  Opn := Unit
  SPK := Unit
  SSK := Unit
  Sg := Bool
  CRS := Unit
  Trap := Unit
  Pi := Unit
  Ctx := Bool
  Chal := List Bool
  Nf := Bool
  Salt := Unit

/-- Perfectly hiding, perfectly zero-knowledge (non-binding, non-sound, non-unforgeable)
`VoleActPrims` toy witness at width `w`. -/
def reqPrivPrims (w : ℕ) : VoleActPrims w reqPrivTypes where
  com := { keyGen := pure (), com := fun _ _ _ => (), openGen := pure () }
  sig := { keyGen := pure ((), ()), sign := fun _ _ => pure true, verify := fun _ _ σ => σ }
  nizk :=
    { setup := pure ()
      prove := fun _ _ _ => pure ()
      verify := fun _ _ _ => true
      simSetup := pure ((), ())
      simProve := fun _ _ _ => pure () }

/-- `reqPrivPrims w` has zero multi-proof `zkAdv`. -/
theorem reqPriv_zkAdv_eq_zero (w : ℕ)
    (Rel : SpendWit reqPrivTypes → SpendStmt reqPrivTypes → Prop)
    (B : Unit → ProbOracleComp (fun _ : TrueStatement Rel => Unit) Bool) :
    zkAdv (reqPrivPrims w).nizk Rel B = 0 := by
  unfold zkAdv
  refine OracleGame.advantage_eq_zero_of_represent (zkRealGame (reqPrivPrims w).nizk Rel)
    (zkSimGame (reqPrivPrims w).nizk Rel) (fun _ => ((), ()))
    (by simp [zkRealGame, zkSimGame, reqPrivPrims, PMF.pure_map])
    (fun _ _ => by simp [OracleGame.oracleLaw, zkRealGame, zkSimGame, reqPrivPrims, PMF.pure_map])
    (fun _ _ => rfl) B

/-- `reqPrivPrims w` has zero multi-challenge `hideAdv`. -/
theorem reqPriv_hideAdv_eq_zero (w : ℕ)
    (B : Unit → ProbOracleComp (fun _ : ComMsg w reqPrivTypes × ComMsg w reqPrivTypes => Unit)
      Bool) :
    hideAdv (reqPrivPrims w).com B = 0 := by
  unfold hideAdv
  refine OracleGame.advantage_eq_zero_of_represent (hideGame (reqPrivPrims w).com false)
    (hideGame (reqPrivPrims w).com true) id
    (by simp [hideGame, reqPrivPrims, PMF.pure_map])
    (fun _ _ => by simp [OracleGame.oracleLaw, hideGame, reqPrivPrims, PMF.pure_map])
    (fun _ _ => rfl) B

/-- On the toy (non-binding, non-sound, non-unforgeable) witness `reqPrivPrims 16`,
`spendPrivAdv = 0` for `rule ≠ .individual` (`PairRule.joint` and `PairRule.retire`). -/
theorem reqPriv_spendPrivAdv_eq_zero (rule : PairRule) (hrule : rule ≠ .individual) (k : ℕ)
    (A : SpendPrivAdversary 16 (voleActTypes reqPrivTypes) String String (List Bool) k) :
    spendPrivAdv (voleAct 16 .full (reqPrivPrims 16)) idSpendBinding strictPol rule k A = 0 := by
  refine le_antisymm ?_ zero_le
  have h := moleOnly_act_unlink_voleAct_u16 (reqPrivPrims 16) idSpendBinding strictPol rule hrule
    k A
  dsimp only at h
  rw [reqPriv_zkAdv_eq_zero, reqPriv_hideAdv_eq_zero, reqPriv_zkAdv_eq_zero,
    reqPriv_hideAdv_eq_zero, add_zero, add_zero] at h
  exact h

/-- On the toy (non-binding, non-sound, non-unforgeable) witness `reqPrivPrims 16`,
`spendPrivDistinctAdv = 0` (distinct requests per pair, `.retire`). -/
theorem reqPriv_spendPrivDistinctAdv_eq_zero (k : ℕ)
    (A : SpendPrivDistinctAdversary 16 (voleActTypes reqPrivTypes) String String (List Bool) k) :
    spendPrivDistinctAdv (voleAct 16 .full (reqPrivPrims 16)) idSpendBinding strictPol k A = 0 := by
  refine le_antisymm ?_ zero_le
  have h := moleOnly_act_unlink_distinct_voleAct 16 .full (reqPrivPrims 16) idSpendBinding
    strictPol k A
  dsimp only at h
  rw [reqPriv_zkAdv_eq_zero, reqPriv_hideAdv_eq_zero, reqPriv_zkAdv_eq_zero,
    reqPriv_hideAdv_eq_zero, add_zero, add_zero] at h
  exact h

/-- Concrete `U16` witness for `chalFree_spend_transplant_eq_one`: because `reqPrivPrims 16` ignores
`st.chal`, `actBindAdv = 1` even with injective `idSpendBinding` and `strictPol`. -/
theorem reqPriv_chalFree_spend_transplant_eq_one (mode : SpendSignMode) :
    actBindAdv (voleAct 16 .full (reqPrivPrims 16)).toActScheme idSpendBinding strictPol mode
      (spendTransplantAdv false (⟨100, by decide⟩ : U16) 25
        "spend-v1" req0 (fullParams .header) "spend-v1" req1 (fullParams .header)) = 1 := by
  have hcorr := voleAct_correct 16 .full (P := reqPrivPrims 16)
    (fun _ _ _ _ hσ => by
      simp only [reqPrivPrims, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hσ; exact hσ)
    (fun _ _ _ _ _ _ _ => rfl)
  refine chalFree_spend_transplant_eq_one hcorr (fun _ _ _ _ _ _ => rfl) idSpendBinding strictPol
    mode false ⟨100, by decide⟩ (by decide) (checkReq_postReq _ body0 .header)
    (checkReq_postReq _ body1 .header) fun heq =>
      postSb_ne .header (Prod.mk.inj (idSpendHash_injective heq)).2

/-! ### Concrete `Endorsement.IhatPrivScheme` witness -/

/-- Endorsement witness carriers: `PK = Unit` (so well-formed Anchor Sets have size `1`), `Bool`
contexts, `List Bool` challenges, full function-table `NfKey`, `Fin 4` nullifiers, and
`RedeemProof := Option (List Bool)` (echoing `some st.chal`, so `none` and wrong-challenge proofs
are rejected). -/
abbrev ihatCarriers : IhatCarriers where
  PK := Unit
  SK := Unit
  Context := Bool
  Challenge := List Bool
  NfKey := Bool × Fin 65536 → Fin 4
  Nullifier := Fin 4
  Com := Unit
  Opening := Unit
  Target := Unit
  Sig := Bool × Unit
  IssueProof := Unit
  RedeemProof := Option (List Bool)

/-- `BitCodec` for `IhatRedeemRequest` of `ihatCarriers`. -/
def ihatRedeemCodec :
    BitCodec (IhatRedeemRequest ihatCarriers.Nullifier ihatCarriers.RedeemProof) :=
  BitCodec.ofEquiv
    { toFun := fun r => (r.nf, r.proof)
      invFun := fun p => ⟨p.1, p.2⟩
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }
    (BitCodec.prod (.fin 4) (.option .bits))

/-- Trivial perfectly hiding (non-binding) commitment for `ihatCarriers`. -/
def ihatCom : BlindCom (IhatComMsg ihatCarriers.NfKey ihatCarriers.Context) Unit Unit :=
  ⟨pure (), fun _ _ => ()⟩

/-- Salted, always-verifying (correct, not unforgeable) signature for `ihatCarriers`. -/
noncomputable def ihatSig : Signature.Scheme Unit Unit Unit (Bool × Unit) :=
  ⟨pure ((), ()), fun _ _ => do
    let salt ← ProbComp.uniform Bool
    return (salt, ()), fun _ _ _ => true⟩

/-- Function-table nullifier derivation for `ihatCarriers` (trivially invertible, not
target-preimage-resistant). -/
def ihatDerive (k : ihatCarriers.NfKey) (c : Bool) (i : ℕ) : Fin 4 :=
  k (c, ⟨i % 65536, Nat.mod_lt _ (by decide)⟩)

/-- Proof-free `IhatConfig` whose redemption proof echoes `some st.chal` (complete and perfectly
zero-knowledge, rejecting `none` and mismatched challenges; not sound or simulation-extractable). -/
noncomputable def ihatConfig : IhatConfig ihatCarriers where
  nfKeyGen := ProbComp.uniform ihatCarriers.NfKey
  deriveNf := ihatDerive
  proofFreeIssue := true
  mint := ⟨ihatCom, fun _ _ => (), ihatSig,
    ⟨fun _ _ => True, fun _ _ => pure (), fun _ _ => true, fun _ => pure ()⟩⟩
  redeemSys :=
    ⟨IhatRedeemRel (C := ihatCarriers) none none ihatDerive ihatCom (fun _ _ => ()) ihatSig,
      fun st _ => pure (some st.chal),
      fun st pf => decide (pf = some st.chal),
      fun st => pure (some st.chal)⟩
  issueRel_iff := fun _ _ => by simp [IhatIssueRel]
  redeemRel_iff := fun _ _ => Iff.rfl

/-- Concrete `Endorsement.IhatScheme` witness. -/
noncomputable def ihatScheme : Endorsement.IhatScheme ihatCarriers where
  cfg := ihatConfig
  proofFree := rfl
  emptyProof := inferInstanceAs (Subsingleton Unit)
  acceptIssue := fun _ _ => rfl
  Salt := Bool
  Body := Unit
  pack := Equiv.refl _
  saltGen := ProbComp.uniform Bool
  saltUniform := ⟨inferInstance, inferInstance, by simp, rfl⟩
  signBody := fun _ _ _ => pure ()
  verifyBody := fun _ _ _ _ => true
  sign_eq := fun _ _ => by simp [ihatConfig, ihatSig]
  verify_eq := fun _ _ _ _ => rfl

/-- Concrete `Endorsement.IhatPrivScheme` toy witness (not binding, sound, or unforgeable). -/
noncomputable def ihatPriv : Endorsement.IhatPrivScheme ihatCarriers where
  toIhatScheme := ihatScheme
  uniformKeys := rfl
  dummy := ⟨fun _ => 0, false⟩

/-- Challenge-ignoring `IhatConfig` (always-accepting `redeemSys.verify`, for the
`chalFree_endorsement_transplant_eq_one` witness; not sound or simulation-extractable). -/
noncomputable def ihatChalFreeConfig : IhatConfig ihatCarriers :=
  { ihatConfig with
    redeemSys :=
      ⟨IhatRedeemRel (C := ihatCarriers) none none ihatDerive ihatCom (fun _ _ => ()) ihatSig,
        fun _ _ => pure none, fun _ _ => true, fun _ => pure none⟩
    redeemRel_iff := fun _ _ => Iff.rfl }

/-- Challenge-ignoring `Endorsement.IhatScheme` toy witness (not sound, binding, or
unforgeable). -/
noncomputable def ihatChalFreeScheme : Endorsement.IhatScheme ihatCarriers :=
  { ihatScheme with
    cfg := ihatChalFreeConfig
    proofFree := rfl
    acceptIssue := fun _ _ => rfl
    sign_eq := ihatScheme.sign_eq
    verify_eq := fun _ _ _ _ => rfl }

/-- `ihatScheme.cfg.redeemSys` is complete. -/
theorem ihat_redeem_complete : ihatScheme.cfg.redeemSys.Complete := by
  intro st _ _ pf hpf
  simp only [ihatScheme, ihatConfig, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hpf
  subst hpf; exact decide_eq_true rfl

/-- `ihatScheme.cfg.mint.sig` is correct. -/
theorem ihat_sig_correct : ihatScheme.cfg.mint.sig.Correct :=
  fun _ _ _ _ _ => rfl

/-- `ihatScheme` always rejects `badPf = none`. -/
theorem ihat_verifyRedeem_none (rp : IHAT.RedeemParams (ihatTypes ihatCarriers)) (nf : Fin 4) :
    ihatScheme.scheme.verifyRedeem rp ⟨nf, none⟩ = none := by
  simp [Endorsement.IhatScheme.scheme, commitProveIHAT, ihatScheme, ihatConfig]

/-- `Endorsement.deriveAt ihatScheme` is exact table lookup. -/
theorem ihat_deriveAt : Endorsement.deriveAt ihatScheme = fun k x => k x := by
  funext k ⟨c, i⟩
  simp [Endorsement.deriveAt, ihatScheme, ihatConfig, ihatDerive, Nat.mod_eq_of_lt i.isLt]

private theorem eval_uniform_congr {α : Type} (i₁ i₂ : Fintype α) (n₁ n₂ : Nonempty α) :
    (@ProbComp.uniform α i₁ n₁).eval = (@ProbComp.uniform α i₂ n₂).eval := by
  rw [Subsingleton.elim i₁ i₂]

private theorem ihat_prf_real_eq_ideal_aux
    (D : PRF.Adversary (Endorsement.Domain ihatCarriers) ihatCarriers.Nullifier)
    (iK : Fintype ihatCarriers.NfKey) (nK : Nonempty ihatCarriers.NfKey)
    (iD : Fintype (Endorsement.Domain ihatCarriers))
    (dD : DecidableEq (Endorsement.Domain ihatCarriers))
    (iR : Fintype ihatCarriers.Nullifier) (nR : Nonempty ihatCarriers.Nullifier) :
    (@PRF.realExperiment _ _ _ iK nK (Endorsement.deriveAt ihatScheme) D).eval =
      (@PRF.idealExperiment _ _ iD dD iR nR D).eval := by
  simp only [PRF.realExperiment, PRF.idealExperiment, ihat_deriveAt, ProbComp.eval_bind]
  exact congrArg (fun p : PMF (Bool × Fin 65536 → Fin 4) =>
    p.bind fun a => (ProbOracleComp.run D fun x => pure (a x)).eval)
    (eval_uniform_congr _ _ _ _)

private theorem ihat_prf_adv_eq_zero_of_eq
    {iK : Fintype ihatCarriers.NfKey} {nK : Nonempty ihatCarriers.NfKey}
    {iD : Fintype (Endorsement.Domain ihatCarriers)}
    {dD : DecidableEq (Endorsement.Domain ihatCarriers)}
    {iR : Fintype ihatCarriers.Nullifier} {nR : Nonempty ihatCarriers.Nullifier}
    {F : ihatCarriers.NfKey → Endorsement.Domain ihatCarriers → ihatCarriers.Nullifier}
    {D : PRF.Adversary (Endorsement.Domain ihatCarriers) ihatCarriers.Nullifier}
    (hF : F = Endorsement.deriveAt ihatScheme) :
    @PRF.advantage _ _ _ iK nK iD dD iR nR F D = 0 := by
  subst hF
  have hzero : ∀ g₁ g₂ : Game, g₁ = g₂ → Game.advantage g₁ g₂ = 0 :=
    fun _ _ e => e ▸ Game.advantage_self _
  exact hzero _ _ (ihat_prf_real_eq_ideal_aux D iK nK iD dD iR nR)

/-- `Endorsement.deriveAt ihatScheme` has zero PRF advantage against every distinguisher. -/
theorem ihat_prf_adv_eq_zero
    (D : PRF.Adversary (Endorsement.Domain ihatCarriers) (Fin 4)) :
    PRF.advantage (Endorsement.deriveAt ihatScheme) D = 0 := by
  apply ihat_prf_adv_eq_zero_of_eq
  rfl

/-- `ihatScheme` has zero `Endorsement.zkAdv` because `prove` and `simProve` coincide. -/
theorem ihat_zkAdv_eq_zero
    (D : ProbOracleComp (fun _ : Endorsement.ProofInput ihatScheme => Option (List Bool)) Bool) :
    Endorsement.zkAdv ihatScheme D = 0 := by
  have heq : Endorsement.proofGame ihatScheme D false =
      Endorsement.proofGame ihatScheme D true := by
    simp [Endorsement.proofGame, ihatScheme, ihatConfig]
  unfold Endorsement.zkAdv
  rw [heq]
  exact Game.advantage_self _

/-- `ihatCom` has identical left and right hiding experiments. -/
theorem ihatCom_hiding_eq {τ : Type}
    (E : TwoStage Unit (MessagePair (IhatComMsg ihatCarriers.NfKey ihatCarriers.Context))
      Unit Bool τ) :
    ihatCom.toCommitmentScheme.hidingExperiment E false =
      ihatCom.toCommitmentScheme.hidingExperiment E true := by
  simp [Commitment.Scheme.hidingExperiment, lrExperiment, Commitment.Scheme.commitment,
    BlindCom.toCommitmentScheme, ihatCom]

/-- Origin-to-`ctx_red` map separating `origin0` (`false`) and `origin1` (`true`). -/
def ihatRed (o : String) : Bool := decide (o = origin1)

/-- Endorsement request binding with injective `challengeDigest` and `bodyHash` (note
`ihatRed : String → Bool` is *not* injective; it only separates `origin1` from other strings). -/
def idIhatBinding : IhatReqBinding ihatCarriers String (List Bool) :=
  IhatReqBinding.ofHashCR ihatRed idSigBaseHash idBodyHash ()

/-- Constant (colliding) `challengeDigest` Endorsement request binding. -/
def constIhatBinding : IhatReqBinding ihatCarriers String (List Bool) :=
  IhatReqBinding.ofHashCR ihatRed constSigBaseHash idBodyHash ()

/-- Single-Anchor Endorsement policy with show limit `1`. -/
def ihatPolicy : EndorsementPolicy Unit Bool :=
  ⟨TokenType.voleIhat, false, 1, [⟨(), ""⟩]⟩

/-- `ihatPolicy` is well formed. -/
theorem ihatPolicy_wf : ihatPolicy.WellFormed :=
  ⟨by decide, by decide, by simp [ihatPolicy], by simp [ihatPolicy, EndorsementPolicy.anchorSet]⟩

/-- Single-Anchor Endorsement policy with show limit `2` (for multishow unlinkability). -/
def ihatPolicy2 : EndorsementPolicy Unit Bool :=
  ⟨TokenType.voleIhat, false, 2, [⟨(), ""⟩]⟩

/-- `ihatPolicy2` is well formed. -/
theorem ihatPolicy2_wf : ihatPolicy2.WellFormed :=
  ⟨by decide, by decide, by simp [ihatPolicy2], by simp [ihatPolicy2, EndorsementPolicy.anchorSet]⟩

/-- Two-query honest Endorsement-signed HTTP request trace in `ihatReqGame`. -/
noncomputable def honestIhatReqAdv (carrier : CarrierMode) :
    IhatReqAdversary ihatCarriers 1 String (List Bool) Bool := fun _ => do
  let (pend, ireq) ← ProbOracleComp.sample (ihatScheme.scheme.issueReq false)
  let some resp ← ProbOracleComp.query
      (IhatReqQuery.issue (Origin := String) (D := List Bool) ⟨0, ireq, false⟩) | pure false
  let some tok := ihatScheme.scheme.finalizeIssue pend () false resp | pure false
  let some rreq ← ProbOracleComp.sample (ihatScheme.scheme.redeemReq tok
      (idIhatBinding.toEndorsementBinding.params ihatPolicy
        (origin0, postSb (idBodyHash.eval ()) body0 carrier)) 0) | pure false
  let some _ ← ProbOracleComp.query
      (IhatReqQuery.submit req0 (fullParams carrier) rreq) | pure false
  pure true

/-- `honestIhatReqAdv` makes at most `2` oracle queries. -/
theorem isQueryBounded_honestIhatReqAdv (carrier : CarrierMode) (pks : Fin 1 → Unit) :
    (honestIhatReqAdv carrier pks).IsQueryBounded 2 := by
  unfold honestIhatReqAdv
  refine ProbOracleComp.isCostBounded_sample_bind fun _ =>
    ProbOracleComp.isCostBounded_query_bind (n := 1) fun r₀ => ?_
  cases r₀ with
  | none => exact .pure false 1
  | some _ =>
    dsimp only; split
    · refine ProbOracleComp.isCostBounded_sample_bind fun r₁ => ?_
      cases r₁ with
      | none => exact .pure false 1
      | some _ =>
        refine ProbOracleComp.isCostBounded_query_bind (n := 0) fun r₂ => ?_
        cases r₂ <;> exact .pure _ 0
    · exact .pure false 1

/-- **Honest Endorsement-signed HTTP request trace (`Pr = 1`)** for both `.header` and `.body` and
both `.verifyFirst` and `.fastPath`. -/
theorem honest_ihat_req_eq_one (order : VerifyOrder) (horder : order ≠ .polluting)
    (carrier : CarrierMode) :
    Pr[(ihatReqGame ihatScheme idIhatBinding strictPol origin0 (fun _ => ihatPolicy) order
        (fun ok st => ok && decide (st.rp.accepted.length = 1 ∧
          ∃ a ∈ st.rp.accepted, a.req = req0))).run (honestIhatReqAdv carrier)] = 1 := by
  let fin : Bool → IhatReqState ihatCarriers 1 String (List Bool) → Bool :=
    fun ok st => ok && decide (st.rp.accepted.length = 1 ∧ ∃ a ∈ st.rp.accepted, a.req = req0)
  have hord : ProbComp.eval ((ihatReqGame ihatScheme idIhatBinding strictPol origin0
      (fun _ => ihatPolicy) order fin).run (honestIhatReqAdv carrier)) =
      ProbComp.eval ((ihatReqGame ihatScheme idIhatBinding strictPol origin0
        (fun _ => ihatPolicy) .verifyFirst fin).run (honestIhatReqAdv carrier)) := by
    cases order with
    | verifyFirst => rfl
    | fastPath => exact fastPath_equiv _ _ _ _ _ _ _
    | polluting => exact absurd rfl horder
  rw [hord]
  refine pr_eq_one_of_forall_mem_support fun b hb => ?_
  simp only [OracleGame.run, ihatReqGame, bind_assoc, pure_bind] at hb
  supp_cases hb with ⟨keys, -, z, hz, rfl⟩
  revert z hz
  unfold honestIhatReqAdv
  refine forall_mem_support_runState_bind fun pr st₁ h₁ => ?_
  obtain ⟨hpr, rfl⟩ := mem_support_runState_sample h₁
  obtain ⟨pend, ireq⟩ := pr
  refine forall_mem_support_runState_bind fun r₀ st₂ h₂ => ?_
  rw [ProbOracleComp.runState_query] at h₂
  simp only [StateT.run, ihatReqOracle, IHAT.omufOracle, Endorsement.IhatScheme.scheme,
    commitProveIHAT, ihatScheme, ihatConfig, ihatSig, Bool.not_true, Bool.false_eq_true,
    ↓reduceIte, ← bind_pure_comp, bind_assoc, pure_bind] at h₂
  supp_cases h₂ with ⟨salt, rfl, rfl⟩
  have hfin : ihatScheme.scheme.finalizeIssue pend () false (salt, ()) =
      some ⟨pend.nfKey, pend.r, (salt, ())⟩ := rfl
  simp only [hfin]
  refine forall_mem_support_runState_bind fun orr st₃ h₃ => ?_
  obtain ⟨horr, rfl⟩ := mem_support_runState_sample h₃
  have hred := ihatScheme.redeemReq_eq ⟨pend.nfKey, pend.r, (salt, ())⟩
    (idIhatBinding.toEndorsementBinding.params ihatPolicy
      (origin0, postSb (idBodyHash.eval ()) body0 carrier))
    ⟨0, Nat.zero_lt_one⟩ 0 ihatPolicy_wf.validAnchorSet rfl Nat.zero_lt_one rfl
    (fun j hj => by have hlt : j.val < 1 := j.isLt; have hgt : 0 < j.val := hj; omega)
  rw [hred] at horr
  simp only [ihatScheme, ihatConfig, map_pure, ProbComp.eval_pure, PMF.mem_support_pure_iff] at horr
  subst horr
  dsimp only
  obtain ⟨hmeta, hsb⟩ := VerifyPolicy.checkReq_eq_some_iff.mp
    (checkReq_postReq (idBodyHash.eval ()) body0 carrier)
  refine forall_mem_support_runState_bind fun r₁ st₄ h₄ => ?_
  rw [ProbOracleComp.runState_query] at h₄
  simp only [StateT.run, ihatReqOracle, ihatVerifyStep, strictPol_withOrigin,
    show idIhatBinding.bodyHash = idBodyHash.eval () from rfl, req0, hmeta, ↓reduceIte, hsb,
    Endorsement.IhatScheme.scheme, commitProveIHAT, ihatScheme, ihatConfig,
    Endorsement.Binding.params, IhatConfig.withinCaps, ihatPolicy_wf.validAnchorSet,
    IhatRedeemStmt.ofParams, decide_true, IhatRpState.empty, List.not_mem_nil,
    ProbComp.eval_pure, PMF.mem_support_pure_iff] at h₄
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj h₄
  intro z' hz'
  rw [mem_support_runState_pure hz']
  simp [fin, req0, withinCap, ihatPolicy]

/-- Two-query honest wire-level Endorsement-signed HTTP request trace in `ihatWireGame`. -/
noncomputable def honestIhatWireAdv (carrier : CarrierMode) :
    (Fin 1 → Unit) → ProbOracleComp
      (IhatWireQuery.Reply (C := ihatCarriers) (N := 1) (Origin := String) (D := List Bool)) Bool :=
  fun _ => do
    let (pend, ireq) ← ProbOracleComp.sample (ihatScheme.scheme.issueReq false)
    let some resp ← ProbOracleComp.query
        (IhatWireQuery.issue (Origin := String) (D := List Bool) ⟨0, ireq, false⟩) | pure false
    let some tok := ihatScheme.scheme.finalizeIssue pend () false resp | pure false
    let some rreq ← ProbOracleComp.sample (ihatScheme.scheme.redeemReq tok
        (idIhatBinding.toEndorsementBinding.params ihatPolicy
          (origin0, postSb (idBodyHash.eval ()) body0 carrier)) 0) | pure false
    let some wire := wrapByCarrier (bitEnvelopeCodec ihatRedeemCodec) idIhatBinding.bodyHash
      req0 "mole" (fullParams carrier) rreq | pure false
    let some _ ← ProbOracleComp.query (IhatWireQuery.submitWire "mole" wire) | pure false
    pure true

/-- `honestIhatWireAdv` makes at most `2` oracle queries. -/
theorem isQueryBounded_honestIhatWireAdv (carrier : CarrierMode) (pks : Fin 1 → Unit) :
    (honestIhatWireAdv carrier pks).IsQueryBounded 2 := by
  unfold honestIhatWireAdv
  refine ProbOracleComp.isCostBounded_sample_bind fun _ =>
    ProbOracleComp.isCostBounded_query_bind (n := 1) fun r₀ => ?_
  cases r₀ with
  | none => exact .pure false 1
  | some _ =>
    dsimp only; split
    · refine ProbOracleComp.isCostBounded_sample_bind fun r₁ => ?_
      cases r₁ with
      | none => exact .pure false 1
      | some _ =>
        dsimp only; split
        · refine ProbOracleComp.isCostBounded_query_bind (n := 0) fun r₂ => ?_
          cases r₂ <;> exact .pure _ 0
        · exact .pure false 1
    · exact .pure false 1

/-- **Honest wire-level Endorsement-signed HTTP request trace (`Pr = 1`)** for both `.header` and
`;body` transport (via `bitEnvelopeCodec ihatRedeemCodec`, with `maxBodyBytes = none`) and both
`.verifyFirst` and `.fastPath` (`order ≠ .polluting`). -/
theorem honest_ihat_wire_eq_one (order : VerifyOrder) (horder : order ≠ .polluting)
    (carrier : CarrierMode) :
    Pr[(ihatWireGame ihatScheme idIhatBinding (bitEnvelopeCodec ihatRedeemCodec) none strictPol
        origin0 (fun _ => ihatPolicy) order
        (fun ok st => ok && decide (st.rp.accepted.length = 1 ∧
          ∃ a ∈ st.rp.accepted, a.req = req0))).run (honestIhatWireAdv carrier)] = 1 := by
  have hsim : ihatWireToReq (bitEnvelopeCodec ihatRedeemCodec) idIhatBinding.bodyHash none
      (honestIhatWireAdv carrier) = honestIhatReqAdv carrier := by
    funext pks
    simp only [ihatWireToReq, honestIhatWireAdv, honestIhatReqAdv, ProbOracleComp.simulate_bind,
      ProbOracleComp.simulate_sample, ProbOracleComp.simulate_query, ihatWireHandler]
    refine bind_congr fun ⟨pend, ireq⟩ => bind_congr fun r₀ => ?_
    cases r₀ with
    | none => simp
    | some resp =>
      dsimp only
      cases ihatScheme.scheme.finalizeIssue pend () false resp with
      | none => simp
      | some tok =>
        simp only [ProbOracleComp.simulate_bind, ProbOracleComp.simulate_sample]
        refine bind_congr fun r₁ => ?_
        cases r₁ with
        | none => simp
        | some rreq =>
          cases carrier with
          | header =>
            have hct : req0.contentType ≠ some signedBodyMediaType := by decide
            have hw : wrapHeader req0 "mole" (fullParams .header) rreq =
                some ⟨req0, [("mole", fullParams .header)], [("mole", rreq)]⟩ := by
              simp [wrapHeader, fullParams, hct]
            have hext := extractAny_wrapHeader (bitEnvelopeCodec ihatRedeemCodec)
              idIhatBinding.bodyHash none hw rfl
            simp only [wrapByCarrier, show (fullParams .header).carrier = .header from rfl, hw,
              ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query, ihatWireHandler, hext]
            exact bind_congr fun r₂ => by cases r₂ <;> simp
          | body =>
            have hwf : req0.BodyWellFormed idIhatBinding.bodyHash := postReq_bodyWellFormed _ _
            obtain ⟨w, hw⟩ : ∃ w, wrapBody (bitEnvelopeCodec ihatRedeemCodec) idIhatBinding.bodyHash
                req0 "mole" (fullParams .body) rreq = some w := by
              simp [wrapBody, fullParams, hwf]
            have hext := extractAny_wrapBody (bitEnvelopeCodec ihatRedeemCodec)
              idIhatBinding.bodyHash none hw rfl
            simp only [wrapByCarrier, show (fullParams .body).carrier = .body from rfl, hw,
              ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query, ihatWireHandler, hext]
            exact bind_congr fun r₂ => by cases r₂ <;> simp
  let fin : Bool → IhatReqState ihatCarriers 1 String (List Bool) → Bool :=
    fun ok st => ok && decide (st.rp.accepted.length = 1 ∧ ∃ a ∈ st.rp.accepted, a.req = req0)
  have hev : ProbComp.eval ((ihatWireGame ihatScheme idIhatBinding
      (bitEnvelopeCodec ihatRedeemCodec) none strictPol origin0 (fun _ => ihatPolicy) order
      fin).run (honestIhatWireAdv carrier)) =
      ProbComp.eval ((ihatReqGame ihatScheme idIhatBinding strictPol origin0 (fun _ => ihatPolicy)
        order fin).run (ihatWireToReq (bitEnvelopeCodec ihatRedeemCodec) idIhatBinding.bodyHash none
          (honestIhatWireAdv carrier))) :=
    OracleGame.eval_run_comap _ _ _
  rw [hev, hsim]
  exact honest_ihat_req_eq_one order horder carrier

/-- Honest `IhatReqTarget` for `req0` under `idIhatBinding` and `strictPol`. -/
noncomputable def ihatTarget : IhatReqTarget ihatScheme idIhatBinding strictPol where
  orig := origin0
  req := req0
  params := fullParams .header
  sb := postSb (idBodyHash.eval ()) body0 .header
  reqOk := checkReq_postReq (idBodyHash.eval ()) body0 .header
  policy := ihatPolicy
  issuer := ⟨0, Nat.zero_lt_one⟩
  index := ⟨0, Nat.zero_lt_one⟩
  valid := ihatPolicy_wf
  showCap := rfl
  anchorCap := rfl

/-- Hypothesis-inhabitation check for `moleOnly_ihat_reqBind` on `ihatScheme` (collapsing both
`digestCollAdv` terms to `0`, not a `Pr = 0` or tightness claim): the surviving `ihatMalleateAdv`
term can reach `1` because `ihatScheme` accepts `some st.chal` without a witness. -/
theorem ihat_reqBind_le {σ : Type} (A : IhatReqBinder ihatScheme ihatTarget σ) :
    Experiment.succProbability (ihatReqBindGame ihatScheme idIhatBinding strictPol ihatTarget A
        fun sub sb' => decide (ihatTarget.req ≠ sub.req ∨ ihatTarget.orig ≠ sub.orig ∨
          ihatTarget.sb ≠ sb')) ≤
      Endorsement.ihatMalleateAdv ihatScheme idIhatBinding.toEndorsementBinding
        ihatTarget.toTarget A.toBinder := by
  have h := moleOnly_ihat_reqBind ihatScheme idIhatBinding strictPol rfl ihatTarget A
  rw [show idIhatBinding.challengeDigest = idSigBaseHash.eval () from rfl,
    show idIhatBinding.bodyHash = idBodyHash.eval () from rfl,
    digestCollAdv_eq_zero_of_injective idSigBaseHash_injective,
    digestCollAdv_eq_zero_of_injective idBodyHash_injective, add_zero, add_zero] at h
  exact h

private theorem ihat_targetHideCost_eq_zero {M R : Type}
    (H : Endorsement.Binding ihatCarriers M R)
    (T : Endorsement.Target ihatPriv.toIhatScheme M R)
    (I : ihatCarriers.Com → ihatCarriers.Nullifier →
      ProbComp (Option (Endorsement.Preimage ihatCarriers))) :
    Endorsement.targetHideCost ihatPriv H T I = 0 := by
  unfold Endorsement.targetHideCost
  dsimp only
  rw [show ihatPriv.cfg.mint.com = ihatCom from rfl, ihatCom_hiding_eq]
  simp [Experiment.advantage]

private theorem ihatPriv_zkAdv_eq_zero
    (D : ProbOracleComp (fun _ : Endorsement.ProofInput ihatPriv.toIhatScheme =>
      Option (List Bool)) Bool) :
    Endorsement.zkAdv ihatPriv.toIhatScheme D = 0 := by
  have heq : Endorsement.proofGame ihatPriv.toIhatScheme D false =
      Endorsement.proofGame ihatPriv.toIhatScheme D true := by
    simp [Endorsement.proofGame, ihatPriv, ihatScheme, ihatConfig]
  unfold Endorsement.zkAdv
  rw [heq]
  exact Game.advantage_self _

private theorem ihat_reqBind_discharge_raw {σ : Type}
    (ext : Endorsement.Extractor ihatCarriers)
    (T : IhatReqTarget ihatPriv.toIhatScheme
      (IhatReqBinding.ofHashCR ihatRed idSigBaseHash idBodyHash ()) strictPol)
    (A : IhatReqBinder ihatPriv.toIhatScheme T σ) :
    let B := IhatReqBinding.ofHashCR ihatRed idSigBaseHash idBodyHash ()
    let H := B.toEndorsementBinding
    let I := Endorsement.preimageReduction ihatPriv.toIhatScheme H T.toTarget A.toBinder ext
    Experiment.succProbability (ihatReqBindGame ihatPriv.toIhatScheme B strictPol T A
        fun sub sb' => decide (T.req ≠ sub.req ∨ T.orig ≠ sub.orig ∨ T.sb ≠ sb')) ≤
      Experiment.succProbability (simExtractFailExperiment ihatPriv.cfg.redeemSys ext
        (Endorsement.extractReduction ihatPriv.toIhatScheme H T.toTarget A.toBinder)) +
      Experiment.succProbability (Endorsement.uniformTarget ihatPriv
        (Endorsement.uniformReduction ihatPriv I)) := by
  have h := moleOnly_ihat_reqBind_discharge ihatPriv ext ihatRed
    idSigBaseHash idBodyHash 0 () strictPol rfl T A
  have hzero : ∀ {x a b c d e f g : ℝ≥0},
      x ≤ (a + (b + (c + d)) + e) + f + g →
      c = 0 → d = 0 → e = 0 → f = 0 → g = 0 → x ≤ a + b := by
    rintro _ _ _ _ _ _ _ _ hx rfl rfl rfl rfl rfl; simpa using hx
  refine hzero h ?_ ?_ ?_ ?_ ?_
  · exact ihat_targetHideCost_eq_zero _ _ _
  · apply ihat_prf_adv_eq_zero_of_eq
    exact congrArg (fun s : Endorsement.IhatScheme ihatCarriers => Endorsement.deriveAt s) rfl
  · exact ihatPriv_zkAdv_eq_zero _
  · exact idSigBaseHash_collExp_eq_zero _ 0
  · exact idBodyHash_collExp_eq_zero _ 0

/-- Hypothesis-inhabitation check for `moleOnly_ihat_reqBind_discharge` on `ihatPriv` for any
extractor `ext` (collapsing `targetHideCost`, `PRF.advantage`, `zkAdv`, and both
`collisionExperiment` terms to `0`; **not** a `Pr = 0` or tightness claim). Both
`simExtractFailExperiment` and `Endorsement.uniformTarget` survive on the RHS, and their sum can
reach `1` because `ihatPriv` is not simulation-extractable and `ihatDerive` is trivially
invertible (e.g., for `ext := fun _ _ => none`, `uniformTarget` is trivially `0` while
`simExtractFailExperiment` reaches `1` on `some (idSigBaseHash.eval () sb₁)`). -/
theorem ihat_reqBind_discharge {σ : Type} (ext : Endorsement.Extractor ihatCarriers)
    (A : IhatReqBinder ihatScheme ihatTarget σ) :
    let H := idIhatBinding.toEndorsementBinding
    let I := Endorsement.preimageReduction ihatScheme H ihatTarget.toTarget A.toBinder ext
    Experiment.succProbability (ihatReqBindGame ihatScheme idIhatBinding strictPol ihatTarget A
        fun sub sb' => decide (ihatTarget.req ≠ sub.req ∨ ihatTarget.orig ≠ sub.orig ∨
          ihatTarget.sb ≠ sb')) ≤
      Experiment.succProbability (simExtractFailExperiment ihatScheme.cfg.redeemSys ext
        (Endorsement.extractReduction ihatScheme H ihatTarget.toTarget A.toBinder)) +
      Experiment.succProbability (Endorsement.uniformTarget ihatPriv
        (Endorsement.uniformReduction ihatPriv I)) := by
  have hS : ihatScheme = ihatPriv.toIhatScheme := rfl
  have hB : idIhatBinding = IhatReqBinding.ofHashCR ihatRed idSigBaseHash idBodyHash () := rfl
  have hgen : ∀ (S₀ : Endorsement.IhatScheme ihatCarriers)
      (B₀ : IhatReqBinding ihatCarriers String (List Bool)),
      S₀ = ihatPriv.toIhatScheme →
      B₀ = IhatReqBinding.ofHashCR ihatRed idSigBaseHash idBodyHash () →
      ∀ (T₀ : IhatReqTarget S₀ B₀ strictPol) (A₀ : IhatReqBinder S₀ T₀ σ),
        Experiment.succProbability (ihatReqBindGame S₀ B₀ strictPol T₀ A₀
            fun sub sb' => decide (T₀.req ≠ sub.req ∨ T₀.orig ≠ sub.orig ∨ T₀.sb ≠ sb')) ≤
          Experiment.succProbability (simExtractFailExperiment S₀.cfg.redeemSys ext
            (Endorsement.extractReduction S₀ B₀.toEndorsementBinding T₀.toTarget A₀.toBinder)) +
          Experiment.succProbability (Endorsement.uniformTarget ihatPriv
            (Endorsement.uniformReduction ihatPriv
              (Endorsement.preimageReduction S₀ B₀.toEndorsementBinding T₀.toTarget A₀.toBinder
                ext))) := by
    rintro _ _ rfl rfl T₀ A₀
    exact ihat_reqBind_discharge_raw ext T₀ A₀
  exact hgen ihatScheme idIhatBinding hS hB ihatTarget A

/-- Hypothesis-inhabitation check for `moleOnly_ihat_S1` on `ihatScheme` (`N = 1`,
`order ≠ .polluting`; not a `Pr = 0` or tightness claim): the surviving `ihatOneMoreAdv` term can
reach `1` because `ihatScheme` is neither sound nor unforgeable. -/
theorem ihat_S1_le {Out : Type} {order : VerifyOrder} (horder : order ≠ .polluting)
    (A : IhatReqAdversary ihatCarriers 1 String (List Bool) Out) :
    Experiment.succProbability ((ihatReqGame ihatScheme idIhatBinding strictPol origin0
        (fun _ => ihatPolicy) order
        (ihatReqRateFinish (fun _ => ihatPolicy) fun _ g a => decide (g = 0 ∧ 0 < a))).run A) ≤
      Endorsement.ihatOneMoreAdv ihatScheme (Endorsement.oneMoreReduction ihatScheme
        idIhatBinding.toEndorsementBinding origin0 (fun _ => ihatPolicy)
        (ihatReqGrantAdv ihatScheme idIhatBinding strictPol origin0 (fun _ => ihatPolicy) A)) :=
  moleOnly_ihat_S1 ihatScheme idIhatBinding strictPol origin0 (fun _ => ihatPolicy) horder A

/-- Hypothesis-inhabitation check for `moleOnly_ihat_S2` on `ihatScheme` (`N = 1`,
`order ≠ .polluting`; not a `Pr = 0` or tightness claim): the surviving `ihatOneMoreAdv` term can
reach `1` because `ihatScheme` is neither sound nor unforgeable. -/
theorem ihat_S2_le {Out : Type} {order : VerifyOrder} (horder : order ≠ .polluting)
    (A : IhatReqAdversary ihatCarriers 1 String (List Bool) Out) :
    Experiment.succProbability ((ihatReqGame ihatScheme idIhatBinding strictPol origin0
        (fun _ => ihatPolicy2) order
        (ihatReqRateFinish (fun _ => ihatPolicy2) fun l g a => decide (l * g < a))).run A) ≤
      Endorsement.ihatOneMoreAdv ihatScheme (Endorsement.oneMoreReduction ihatScheme
        idIhatBinding.toEndorsementBinding origin0 (fun _ => ihatPolicy2)
        (ihatReqGrantAdv ihatScheme idIhatBinding strictPol origin0 (fun _ => ihatPolicy2) A)) :=
  moleOnly_ihat_S2 ihatScheme idIhatBinding strictPol origin0 (fun _ => ihatPolicy2) horder A

/-- Verbatim-replay baseline: on `ihatScheme` with `idIhatBinding`, replaying `req0`'s unmodified
proof onto `req1` via `ihatTransplantBinder` fails (`succProbability = 0`). Covers only verbatim
replay, not an attacker outputting `some (idSigBaseHash.eval () sb₁)`. -/
theorem ihat_transplant_bound_eq_zero :
    Experiment.succProbability (ihatReqBindGame ihatScheme idIhatBinding strictPol ihatTarget
      (ihatTransplantBinder ihatTarget (fun _ => pure ⟨(true, ()), rfl⟩)
        origin0 req1 (fullParams .header))
      fun sub _ => decide (ihatTarget.req ≠ sub.req)) = 0 := by
  apply NNReal.eq
  change Pr[_] = 0
  refine pr_eq_zero_of_forall_mem_support fun b hb => ?_
  simp only [ihatReqBindGame, ihatReqBindTrace, Endorsement.prepare, IhatReqBinder.toBinder,
    ihatTransplantBinder, ProbComp.eval_map, ProbComp.eval_bind,
    PMF.mem_support_map_iff, PMF.mem_support_bind_iff] at hb
  obtain ⟨t?, ⟨z, ⟨k, -, r, -, hz⟩, ht⟩, rfl⟩ := hb
  obtain ⟨z₀, ⟨sig, hsig, rfl⟩, hz'⟩ := hz
  rw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hsig hz'
  subst hsig; subst hz'
  simp only [Option.map_some, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at ht
  obtain ⟨pf, hpf, sub, rfl, rfl⟩ := ht
  simp only [ihatScheme, ihatConfig, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hpf
  subst hpf
  have hchk₁ := checkReq_postReq (idBodyHash.eval ()) body1 .header
  have hne : idSigBaseHash.eval () (postSb (idBodyHash.eval ()) body0 .header) ≠
      idSigBaseHash.eval () (postSb (idBodyHash.eval ()) body1 .header) :=
    fun heq => postSb_ne .header (idSigBaseHash_injective heq)
  simp [ihatReqBindWin, strictPol_withOrigin, idIhatBinding, IhatReqBinding.ofHashCR, req1, hchk₁,
    Endorsement.IhatScheme.scheme, commitProveIHAT, ihatScheme, ihatConfig, ihatTarget,
    Endorsement.Target.input, Endorsement.Target.stmt, IhatReqTarget.toTarget,
    Endorsement.Binding.params, Endorsement.Binding.bind,
    IhatReqBinding.toEndorsementBinding, IhatRedeemStmt.ofParams, hne]

/-- Concrete witness for `reqFree_endorsement_transplant_eq_one` (`succProbability = 1`). -/
theorem ihat_reqFree_transplant_eq_one :
    let T : IhatReqTarget ihatScheme constIhatBinding strictPol :=
      ⟨origin0, req0, fullParams .header, postSb (idBodyHash.eval ()) body0 .header,
        checkReq_postReq _ body0 .header, ihatPolicy, ⟨0, Nat.zero_lt_one⟩, ⟨0, Nat.zero_lt_one⟩,
        ihatPolicy_wf, rfl, rfl⟩
    Experiment.succProbability (ihatReqBindGame ihatScheme constIhatBinding strictPol T
      (ihatTransplantBinder T (fun _ => pure ⟨(true, ()), rfl⟩) origin0 req1 (fullParams .header))
      fun sub _ => decide (T.req ≠ sub.req)) = 1 :=
  reqFree_endorsement_transplant_eq_one ihat_redeem_complete constIhatBinding (fun _ _ => rfl)
    strictPol _ (fun _ => pure ⟨(true, ()), rfl⟩) (checkReq_postReq _ body1 .header) req0_ne_req1

/-- Concrete witness for `colliding_digest_transplant_eq_one` (`succProbability = 1`, reusing
`constIhatBinding` as the colliding `challengeDigest`). -/
theorem ihat_colliding_digest_transplant_eq_one :
    let T : IhatReqTarget ihatScheme constIhatBinding strictPol :=
      ⟨origin0, req0, fullParams .header, postSb (idBodyHash.eval ()) body0 .header,
        checkReq_postReq _ body0 .header, ihatPolicy, ⟨0, Nat.zero_lt_one⟩, ⟨0, Nat.zero_lt_one⟩,
        ihatPolicy_wf, rfl, rfl⟩
    Experiment.succProbability (ihatReqBindGame ihatScheme constIhatBinding strictPol T
      (ihatTransplantBinder T (fun _ => pure ⟨(true, ()), rfl⟩) origin0 req1 (fullParams .header))
      fun sub _ => decide (T.req ≠ sub.req)) = 1 :=
  colliding_digest_transplant_eq_one ihat_redeem_complete constIhatBinding strictPol _
    (fun _ => pure ⟨(true, ()), rfl⟩) (checkReq_postReq _ body1 .header) rfl req0_ne_req1

/-- Concrete witness for `chalFree_endorsement_transplant_eq_one` (`ihatReqBindGame`
`succProbability = 1` on `ihatChalFreeScheme`, even with `idIhatBinding`'s injective
`challengeDigest`). -/
theorem ihat_chalFree_transplant_eq_one :
    let T : IhatReqTarget ihatChalFreeScheme idIhatBinding strictPol :=
      ⟨origin0, req0, fullParams .header, postSb (idBodyHash.eval ()) body0 .header,
        checkReq_postReq _ body0 .header, ihatPolicy, ⟨0, Nat.zero_lt_one⟩, ⟨0, Nat.zero_lt_one⟩,
        ihatPolicy_wf, rfl, rfl⟩
    Experiment.succProbability (ihatReqBindGame ihatChalFreeScheme idIhatBinding strictPol T
      (ihatTransplantBinder T (fun _ => pure ⟨(true, ()), rfl⟩) origin0 req1 (fullParams .header))
      fun sub _ => decide (T.req ≠ sub.req)) = 1 :=
  chalFree_endorsement_transplant_eq_one (fun _ _ _ _ _ => rfl) (fun _ _ _ => rfl)
    idIhatBinding strictPol _ (fun _ => pure ⟨(true, ()), rfl⟩)
    (checkReq_postReq _ body1 .header) req0_ne_req1

/-- Concrete witness for `omitted_body_digest_swap_ihat_eq_one` (`succProbability = 1`). -/
theorem ihat_omitted_body_digest_swap_eq_one :
    let T : IhatReqTarget ihatScheme idIhatBinding laxPol :=
      ⟨origin0, req0, noDigestParams, noDigestSb, checkReq_noDigest,
        ihatPolicy, ⟨0, Nat.zero_lt_one⟩, ⟨0, Nat.zero_lt_one⟩, ihatPolicy_wf, rfl, rfl⟩
    Experiment.succProbability (ihatReqBindGame ihatScheme idIhatBinding laxPol T
      (ihatTransplantBinder T (fun _ => pure ⟨(true, ()), rfl⟩) origin0
        { req0 with contentDigest := none, body := body1 } noDigestParams)
      fun sub _ => decide (T.req.body ≠ sub.req.body)) = 1 :=
  omitted_body_digest_swap_ihat_eq_one ihat_redeem_complete idIhatBinding laxPol rfl rfl rfl _
    (by decide) (fun _ => pure ⟨(true, ()), rfl⟩) none body0_ne_body1

/-- Concrete witness for `polluting_nullifier_dos_eq_one` (`Pr = 1` with `badPf = none`). -/
theorem ihat_polluting_dos_eq_one :
    Pr[(ihatReqGame ihatScheme idIhatBinding strictPol origin0 (fun _ => ihatPolicy) .polluting
        (fun dos st => dos && decide (st.rp.accepted = [] ∧ st.rp.seen.length = 1))).run
      (pollutingDosAdv ihatScheme idIhatBinding origin0 (fun _ => ihatPolicy) (0 : Fin 1)
        req0 (fullParams .header) (postSb (idBodyHash.eval ()) body0 .header) none)] = 1 :=
  polluting_nullifier_dos_eq_one ihat_sig_correct ihat_redeem_complete idIhatBinding strictPol
    origin0 (fun _ => ihatPolicy) 0 (fun _ => ⟨ihatPolicy_wf, rfl, rfl, rfl⟩)
    (checkReq_postReq _ body0 .header) none (fun _ nf => ihat_verifyRedeem_none _ nf)

/-- Matching concrete safety under `.fastPath` (`Pr[dos || (accepted.length ≠ 1)] = 0`). -/
theorem ihat_fastPath_no_dos_eq_zero :
    Pr[(ihatReqGame ihatScheme idIhatBinding strictPol origin0 (fun _ => ihatPolicy) .fastPath
        (fun dos st => dos || decide (st.rp.accepted.length ≠ 1))).run
      (pollutingDosAdv ihatScheme idIhatBinding origin0 (fun _ => ihatPolicy) (0 : Fin 1)
        req0 (fullParams .header) (postSb (idBodyHash.eval ()) body0 .header) none)] = 0 := by
  have hchk : (strictPol.withOrigin origin0).checkReq idIhatBinding.bodyHash req0
      (fullParams .header) = some (postSb (idBodyHash.eval ()) body0 .header) :=
    checkReq_postReq (idBodyHash.eval ()) body0 .header
  exact fastPath_no_polluting_dos_eq_zero ihat_sig_correct ihat_redeem_complete idIhatBinding
    strictPol origin0 (fun _ => ihatPolicy) (0 : Fin 1)
    (fun _ => ⟨ihatPolicy_wf, rfl, rfl, rfl⟩) hchk none (fun _ nf => ihat_verifyRedeem_none _ nf)

/-- Matching concrete safety under `.verifyFirst` (`Pr[dos || (accepted.length ≠ 1)] = 0`). -/
theorem ihat_verifyFirst_no_dos_eq_zero :
    Pr[(ihatReqGame ihatScheme idIhatBinding strictPol origin0 (fun _ => ihatPolicy) .verifyFirst
        (fun dos st => dos || decide (st.rp.accepted.length ≠ 1))).run
      (pollutingDosAdv ihatScheme idIhatBinding origin0 (fun _ => ihatPolicy) (0 : Fin 1)
        req0 (fullParams .header) (postSb (idBodyHash.eval ()) body0 .header) none)] = 0 := by
  have hchk : (strictPol.withOrigin origin0).checkReq idIhatBinding.bodyHash req0
      (fullParams .header) = some (postSb (idBodyHash.eval ()) body0 .header) :=
    checkReq_postReq (idBodyHash.eval ()) body0 .header
  exact verifyFirst_no_polluting_dos_eq_zero ihat_sig_correct ihat_redeem_complete idIhatBinding
    strictPol origin0 (fun _ => ihatPolicy) (0 : Fin 1)
    (fun _ => ⟨ihatPolicy_wf, rfl, rfl, rfl⟩) hchk none (fun _ nf => ihat_verifyRedeem_none _ nf)

private theorem ihat_primitiveCost_eq_zero {u v : ℕ} {σ : Type}
    (P : Endorsement.Schedule ihatScheme idIhatBinding.toEndorsementBinding u v)
    (A : Endorsement.Issuers P σ) (E : Endorsement.View ihatCarriers v σ → Experiment) (b : Bool) :
    Endorsement.primitiveCost ihatPriv P A b (P.direct b) (fun _ => E) = 0 := by
  have hcom0 : ∀ {τ : Type}
      (D : TwoStage Unit (MessagePair (IhatComMsg ihatCarriers.NfKey ihatCarriers.Context))
        Unit Bool τ),
      Adv[ihatCom.toCommitmentScheme.hidingExperiment D false,
        ihatCom.toCommitmentScheme.hidingExperiment D true] = 0 := fun D => by
    rw [ihatCom_hiding_eq]; exact Game.advantage_self _
  have h3 : ∀ {a b c : ℝ≥0}, a = 0 → b = 0 → c = 0 → a + b + c = 0 := by
    rintro _ _ _ rfl rfl rfl; simp
  have hhide : Endorsement.commitmentCost ihatPriv P A b (P.direct b) (fun _ => E) = 0 :=
    mul_eq_zero_of_right _ (hcom0 _)
  have hrf : Endorsement.rfCost (Endorsement.deriveAt ihatScheme) (P.direct b).query
      (Endorsement.afterHiding ihatPriv P A b (P.direct b) (fun _ => E)) = 0 :=
    Finset.sum_eq_zero fun _ _ => ihat_prf_adv_eq_zero _
  exact h3 (ihat_zkAdv_eq_zero _) hhide hrf

private theorem ihat_simAdv_eq_zero {u v : ℕ} {σ : Type}
    (P : Endorsement.Schedule ihatScheme idIhatBinding.toEndorsementBinding u v)
    (A : Endorsement.Issuers P σ) (E : Endorsement.View ihatCarriers v σ → Experiment) :
    Endorsement.ihatSimAdv ihatPriv P A E = 0 := by
  have hmax : ∀ {a b : ℝ≥0}, a = 0 → b = 0 → max a b = 0 := by rintro _ _ rfl rfl; simp
  exact le_antisymm ((Endorsement.ihatSimAdv_le ihatPriv P A E).trans
    (hmax (ihat_primitiveCost_eq_zero P A E false) (ihat_primitiveCost_eq_zero P A E true)).le)
    zero_le

/-- On the toy (non-binding, non-sound, non-unforgeable) witness `ihatPriv`, every admissible
schedule has `unlinkAdv = 0` via `moleOnly_ihat_unlink_discharge`. -/
theorem ihat_unlink_eq_zero {u v : ℕ} {σ : Type}
    (P : Endorsement.Schedule ihatScheme idIhatBinding.toEndorsementBinding u v)
    (A : Endorsement.Issuers P σ) (E : Endorsement.View ihatCarriers v σ → Experiment) :
    Endorsement.unlinkAdv ihatPriv P A E = 0 := by
  have h2 : ∀ {a b : ℝ≥0}, a = 0 → b = 0 → 2 * max a b = 0 := by rintro _ _ rfl rfl; simp
  exact le_antisymm ((moleOnly_ihat_unlink_discharge ihatPriv idIhatBinding P A E).trans
    (h2 (ihat_primitiveCost_eq_zero P A E false) (ihat_primitiveCost_eq_zero P A E true)).le)
    zero_le

/-- Concrete multishow `Plan` signing two distinct requests (`req0`, `req1`) at `origin0` with
distinct `showIndex` values `0` and `1` on the reuse side. -/
noncomputable def ihatMultiPlan :
    Endorsement.Plan ihatScheme idIhatBinding.toEndorsementBinding 2 2 where
  pk _ := ()
  epoch _ := false
  policy _ := ihatPolicy2
  intent i := (origin0, if i = 0 then postSb (idBodyHash.eval ()) body0 .header
    else postSb (idBodyHash.eval ()) body1 .header)
  slot b i := if b then i else 0
  issuer _ _ := ⟨0, Nat.zero_lt_one⟩
  index b i := if b then 0 else ⟨i.val, by omega⟩
  valid _ := ihatPolicy2_wf
  showCap _ := rfl
  anchorCap _ := rfl
  member _ _ := rfl
  sameEpoch _ _ := rfl
  inRange b i := by cases b <;> (dsimp [ihatPolicy2]; omega)

/-- Concrete same-origin multishow unlinkability (`unlinkAdv = 0`) for distinct requests on the toy
witness `ihatPriv`, routed through `moleOnly_ihat_unlink_multishow`. -/
theorem ihat_unlink_multishow_eq_zero
    (E : Endorsement.View ihatCarriers 2 Unit → Experiment) :
    let Q := mkMultiShowChallenge ihatPriv idIhatBinding ihatMultiPlan le_rfl
      (fun _ _ => rfl) (fun _ _ => rfl)
      (fun i j h => by
        simp only [ihatMultiPlan, Bool.false_eq_true, ↓reduceIte, Fin.mk.injEq] at h
        exact Fin.ext h)
      (fun _ _ h => h)
    Endorsement.unlinkAdv ihatPriv Q.plan
      (fun _ => pure ((), some ⟨fun _ => (true, ()), fun _ => rfl⟩)) E = 0 := by
  intro Q
  have hle := moleOnly_ihat_unlink_multishow ihatPriv idIhatBinding ihatMultiPlan le_rfl
    (fun _ _ => rfl) (fun _ _ => rfl)
    (fun i j h => by
      simp only [ihatMultiPlan, Bool.false_eq_true, ↓reduceIte, Fin.mk.injEq] at h
      exact Fin.ext h)
    (fun _ _ h => h)
    (fun _ => pure ((), some ⟨fun _ => (true, ()), fun _ => rfl⟩)) E
  have hsim := ihat_simAdv_eq_zero Q.plan
    (fun _ => pure ((), some ⟨fun _ => (true, ()), fun _ => rfl⟩)) E
  have h0 : ∀ {a b : ℝ≥0}, a ≤ 2 * b → b = 0 → a = 0 := by
    rintro a _ hab rfl; simpa using hab
  exact h0 hle hsim

/-- Concrete cross-origin `Plan` signing matching `POST` signature bases at `origin0` and `origin1`
with equal `showIndex` `0`. -/
noncomputable def ihatCrossPlan :
    Endorsement.Plan ihatScheme idIhatBinding.toEndorsementBinding 2 2 where
  pk _ := ()
  epoch _ := false
  policy _ := ihatPolicy
  intent i :=
    if i = 0 then (origin0, postSb (idBodyHash.eval ()) body0 .header)
    else (origin1,
      { lines :=
          [(.method, .text "POST"),
           (.authority, .origin origin1),
           (.targetUri, .text "https://other.example/post"),
           (.contentType, .text "application/json"),
           (.contentDigest, .digest (idBodyHash.eval () body0)),
           (.header "x-action", .text "create")]
        params := fullParams .header })
  slot b i := if b then i else 0
  issuer _ _ := ⟨0, Nat.zero_lt_one⟩
  index _ _ := 0
  valid _ := ihatPolicy_wf
  showCap _ := rfl
  anchorCap _ := rfl
  member _ _ := rfl
  sameEpoch _ _ := rfl
  inRange _ _ := Nat.zero_lt_one

/-- Concrete cross-origin unlinkability (`unlinkAdv = 0`) for separated `ctx_red` on the toy witness
`ihatPriv`, routed through `moleOnly_ihat_unlink_cross`. -/
theorem ihat_unlink_cross_eq_zero
    (E : Endorsement.View ihatCarriers 2 Unit → Experiment) :
    let Q := mkCrossOriginChallenge ihatPriv idIhatBinding ihatCrossPlan
      (by decide) rfl (by decide)
    Endorsement.unlinkAdv ihatPriv Q.plan
      (fun _ => pure ((), some ⟨fun _ => (true, ()), fun _ => rfl⟩)) E = 0 := by
  intro Q
  have hle := moleOnly_ihat_unlink_cross ihatPriv idIhatBinding ihatCrossPlan
    (by decide) rfl (by decide)
    (fun _ => pure ((), some ⟨fun _ => (true, ()), fun _ => rfl⟩)) E
  have hsim := ihat_simAdv_eq_zero Q.plan
    (fun _ => pure ((), some ⟨fun _ => (true, ()), fun _ => rfl⟩)) E
  have h0 : ∀ {a b : ℝ≥0}, a ≤ 2 * b → b = 0 → a = 0 := by
    rintro a _ hab rfl; simpa using hab
  exact h0 hle hsim

end MoleSpec.RequestBinding.MoleOnly.Witness
