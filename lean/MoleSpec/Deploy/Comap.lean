module

public import MoleSpec.Auth.Adv

/-!
# Authenticating a value through its encoding

A MAC or a signature scheme authenticates octet strings, while the protocol authenticates
structured values: spend parameters, a receipt, a refund. A deployment therefore authenticates
the *encoding* of a value. `AuthScheme.comap` is that construction: it pulls an authenticator for
encodings back along the encoding function.

Everything then depends on the encoding. If it is injective, the game against the pulled-back
authenticator is the game against the original one, played by the adversary that encodes its
queries: the unforgeability advantage is preserved exactly (`AuthScheme.ufAdv_comap`). If two
values of different roles have the same encoding, a tag issued for one is accepted for the
other, whatever the authenticator underneath, and role separation fails with certainty
(`AuthScheme.roleSepAdv_comap_eq_one`).

## Main definitions

* `MoleSpec.AuthScheme.comap`: the authenticator for values that authenticates their encodings.
* `MoleSpec.Auth.Adversary.comap`: the adversary that encodes the values in its queries.
* `MoleSpec.Auth.transplant`: the adversary that asks for a tag on one value and verifies
  another value against it.

## Main results

* `MoleSpec.Auth.Adversary.isQueryBounded_comap`: encoding queries preserves the query budget.
* `MoleSpec.AuthScheme.ufAdv_comap`, `MoleSpec.AuthScheme.eufAdv_comap`: an injective encoding
  preserves strong and existential unforgeability advantages exactly.
* `MoleSpec.AuthScheme.roleSepAdv_comap_eq_one`: an encoding that identifies two values of
  different roles gives role-separation advantage one.
* `MoleSpec.AuthScheme.bindAdv_comap_eq_one`: an encoding that identifies two values of the same
  role gives binding advantage one.
-/

@[expose] public section

namespace MoleSpec

open Cslib Cslib.Crypto Cslib.Probability

variable {I K P V W T β : Type}

namespace AuthScheme

/-- The authenticator for values of type `V` that authenticates their encodings under `enc`
with the authenticator `S`. The records `S` reads are the encoded ones. -/
def comap (S : AuthScheme I K P W T) (enc : V → W) : AuthScheme I K P V T where
  keyGen := S.keyGen
  issue k log i v := S.issue k (log.map (Issued.map enc)) i (enc v)
  verify k log i v t := S.verify k (log.map (Issued.map enc)) i (enc v) t

/-- Authenticating through an encoding keeps completeness. -/
theorem Complete.comap {S : AuthScheme I K P W T} (h : S.Complete) (enc : V → W) :
    (S.comap enc).Complete where
  verify_of_issue pk hpk _ i v t ht _ hlog' ok hok :=
    h.verify_of_issue pk hpk _ i (enc v) t ht _
      (List.mem_map_of_mem (f := Issued.map enc) hlog') ok hok

/-- Authenticating through an encoding preserves deterministic issuance. -/
theorem Deterministic.comap {S : AuthScheme I K P W T} (h : S.Deterministic) (enc : V → W) :
    (S.comap enc).Deterministic :=
  fun pk hpk log₁ log₂ i v t₁ ht₁ t₂ ht₂ =>
    h pk hpk (log₁.map (Issued.map enc)) (log₂.map (Issued.map enc)) i (enc v) t₁ ht₁ t₂ ht₂

end AuthScheme

namespace Auth

/-- A forgery with its values encoded. -/
def Forgery.map (enc : V → W) (f : Forgery I V T) : Forgery I W T :=
  ⟨f.record.map enc, f.before.map (Issued.map enc)⟩

/-- The challenger's state with every value encoded. -/
def State.map (enc : V → W) (a : State I K V T) : State I K W T where
  keys := a.keys
  log := a.log.map (Issued.map enc)
  corrupted := a.corrupted
  forgeries := a.forgeries.map (Forgery.map enc)

/-- Encoding the initial state gives the initial state. -/
@[simp] theorem State.map_init (enc : V → W) (keys : I → K) :
    (State.init keys : State I K V T).map enc = State.init keys := rfl

/-- Encoding a state preserves whether a forgery has been accepted. -/
@[simp] theorem State.forged_map (enc : V → W) (a : State I K V T) :
    (a.map enc).forged = a.forged := by
  simp [State.forged, State.map]

/-- Encoding a state with an injective encoding preserves whether an existential forgery has been
accepted. -/
theorem State.eufForged_map [DecidableEq I] [DecidableEq V] [DecidableEq W] {enc : V → W}
    (henc : Function.Injective enc) (a : State I K V T) :
    (a.map enc).eufForged = a.eufForged := by
  apply Bool.eq_iff_iff.mpr
  simp only [State.eufForged, State.map, List.any_eq_true, List.mem_map, exists_exists_and_eq_and,
    Forgery.newValue, Bool.not_eq_true', List.any_eq_false, Bool.and_eq_true, decide_eq_true_eq,
    not_and, Forgery.map, Issued.map_key, Issued.map_value, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, henc.eq_iff]

/-- Encoding a state with an injective encoding preserves whether a tag collision has occurred. -/
theorem State.collided_map [DecidableEq I] [DecidableEq V] [DecidableEq W] [DecidableEq T]
    {enc : V → W} (henc : Function.Injective enc) (a : State I K V T) :
    (a.map enc).collided = a.collided := by
  apply Bool.eq_iff_iff.mpr
  simp only [State.collided_eq_true_iff, State.map, List.mem_map, exists_exists_and_eq_and,
    Issued.map_key, Issued.map_value, Issued.map_tag, ne_eq, henc.eq_iff]

/-- Encoding a state preserves whether a globally fresh-tag forgery has been accepted. -/
@[simp] theorem State.any_isFresh_map [DecidableEq T] (enc : V → W) (a : State I K V T) :
    (a.map enc).forgeries.any Forgery.isFresh = a.forgeries.any Forgery.isFresh := by
  apply Bool.eq_iff_iff.mpr
  simp only [State.map, List.any_eq_true, List.mem_map, exists_exists_and_eq_and, Forgery.isFresh,
    Bool.not_eq_true', List.any_eq_false, decide_eq_true_eq, Forgery.map, Issued.map_tag,
    forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]

/-- Whether a recorded forgery of `a` remains a forgery after applying a (not necessarily
injective) encoding `enc` to every issued record. -/
def State.forgedUnder [DecidableEq I] [DecidableEq W] [DecidableEq T] (enc : V → W)
    (a : State I K V T) : Bool :=
  a.forgeries.any fun f => decide (f.record.map enc ∉ f.before.map (Issued.map enc))

/-- No encoded forgery is present in the initial state. -/
@[simp] theorem State.forgedUnder_init [DecidableEq I] [DecidableEq W] [DecidableEq T]
    (enc : V → W) (keys : I → K) :
    (State.init keys : State I K V T).forgedUnder enc = false := rfl

/-- Recording an issued value leaves `forgedUnder` unchanged. -/
@[simp] theorem State.forgedUnder_issued [DecidableEq I] [DecidableEq W] [DecidableEq T]
    (enc : V → W) (a : State I K V T) (x : Issued I V T) :
    (a.issued x).forgedUnder enc = a.forgedUnder enc := rfl

/-- Recording a corruption leaves `forgedUnder` unchanged. -/
@[simp] theorem State.forgedUnder_corrupt [DecidableEq I] [DecidableEq W] [DecidableEq T]
    (enc : V → W) (a : State I K V T) (i : I) :
    (a.corrupt i).forgedUnder enc = a.forgedUnder enc := rfl

/-- If `forgedUnder enc` is `false` after recording an accepted verification of `x`, then it was
`false` before, and if `x.key` is uncorrupted then some earlier record in `a.log` shares `x`'s key,
tag, and `enc`-encoded value. -/
theorem State.of_forgedUnder_verified_eq_false [DecidableEq I] [DecidableEq V] [DecidableEq W]
    [DecidableEq T] {enc : V → W} {a : State I K V T} {x : Issued I V T}
    (h : (a.verified x true).forgedUnder enc = false) :
    a.forgedUnder enc = false ∧
      (x.key ∉ a.corrupted →
        ∃ y ∈ a.log, y.key = x.key ∧ enc y.value = enc x.value ∧ y.tag = x.tag) := by
  unfold State.verified at h
  by_cases hfr : a.Fresh x
  · simp only [true_and, hfr, ↓reduceIte, State.forgedUnder, List.any_append, List.any_cons,
      List.any_nil, Bool.or_false, Bool.or_eq_false_iff, decide_eq_false_iff_not, not_not] at h
    refine ⟨h.1, fun _ => ?_⟩
    obtain ⟨y, hy, hyeq⟩ := List.mem_map.mp h.2
    simp only [Issued.map, Issued.mk.injEq] at hyeq
    exact ⟨y, hy, hyeq.1, hyeq.2.1, hyeq.2.2⟩
  · simp only [true_and, hfr, ↓reduceIte] at h
    refine ⟨h, fun hk => ?_⟩
    have hx : x ∈ a.log := by
      by_contra hnot
      exact hfr ⟨hk, hnot⟩
    exact ⟨x, hx, rfl, rfl, rfl⟩

/-- If `forgedUnder enc` is `false` after any verification, it was `false` before. -/
theorem State.forgedUnder_of_verified_eq_false [DecidableEq I] [DecidableEq V] [DecidableEq W]
    [DecidableEq T] {enc : V → W} {a : State I K V T} {x : Issued I V T} {ok : Bool}
    (h : (a.verified x ok).forgedUnder enc = false) : a.forgedUnder enc = false := by
  cases ok with
  | false => simpa using h
  | true => exact (State.of_forgedUnder_verified_eq_false h).1

/-- Project a challenger state along a possibly non-injective encoding `enc`, keeping only those
forgeries that remain fresh after encoding. -/
private def State.project [DecidableEq I] [DecidableEq W] [DecidableEq T] (enc : V → W)
    (a : State I K V T) : State I K W T where
  keys := a.keys
  log := a.log.map (Issued.map enc)
  corrupted := a.corrupted
  forgeries :=
    (a.forgeries.filter fun f =>
      decide (f.record.map enc ∉ f.before.map (Issued.map enc))).map (Forgery.map enc)

private theorem State.project_verified [DecidableEq I] [DecidableEq V] [DecidableEq W]
    [DecidableEq T] (enc : V → W) (a : State I K V T) (x : Issued I V T) (ok : Bool) :
    (a.verified x ok).project enc = (a.project enc).verified (x.map enc) ok := by
  cases ok with
  | false => simp
  | true =>
    by_cases hk : x.key ∈ a.corrupted
    · have h1 : ¬a.Fresh x := fun h => h.1 hk
      have h2 : ¬(a.project enc).Fresh (x.map enc) := fun h => h.1 hk
      simp [State.verified, h1, h2]
    · by_cases hm : x.map enc ∈ a.log.map (Issued.map enc)
      · have h2 : ¬(a.project enc).Fresh (x.map enc) := fun h => h.2 hm
        by_cases hx : x ∈ a.log
        · have h1 : ¬a.Fresh x := fun h => h.2 hx
          simp [State.verified, h1, h2]
        · have h1 : a.Fresh x := ⟨hk, hx⟩
          have hd : decide (x.map enc ∉ a.log.map (Issued.map enc)) = false :=
            decide_eq_false fun h => h hm
          simp only [State.verified, true_and, h1, h2, ↓reduceIte]
          simp only [State.project, List.filter_append, List.filter_cons, List.filter_nil, hd,
            Bool.false_eq_true, ↓reduceIte, List.append_nil]
      · have hx : x ∉ a.log := fun h => hm (List.mem_map_of_mem h)
        have h1 : a.Fresh x := ⟨hk, hx⟩
        have h2 : (a.project enc).Fresh (x.map enc) := ⟨hk, hm⟩
        have hd : decide (x.map enc ∉ a.log.map (Issued.map enc)) = true := decide_eq_true hm
        simp only [State.verified, true_and, h1, h2, ↓reduceIte]
        simp only [State.project, List.filter_append, List.filter_cons, List.filter_nil, hd,
          ↓reduceIte, List.map_append, List.map_cons, List.map_nil, Forgery.map]

/-- Encoding commutes with recording an issued value. -/
@[simp] theorem State.map_issued (enc : V → W) (a : State I K V T) (x : Issued I V T) :
    (a.issued x).map enc = (a.map enc).issued (x.map enc) := by
  simp [State.map, State.issued]

/-- Encoding commutes with recording a corruption. -/
@[simp] theorem State.map_corrupt (enc : V → W) (a : State I K V T) (i : I) :
    (a.corrupt i).map enc = (a.map enc).corrupt i := rfl

/-- Encoding commutes with recording a verdict when the encoding is injective: a record was
issued exactly when its encoding was. -/
theorem State.map_verified [DecidableEq I] [DecidableEq V] [DecidableEq W] [DecidableEq T]
    {enc : V → W} (henc : Function.Injective enc) (a : State I K V T) (x : Issued I V T)
    (ok : Bool) : (a.verified x ok).map enc = (a.map enc).verified (x.map enc) ok := by
  have hfresh : (a.map enc).Fresh (x.map enc) ↔ a.Fresh x := by
    simp only [State.Fresh, State.map, Issued.map_key,
      List.mem_map_of_injective (Issued.map_injective henc)]
  simp only [State.verified, hfresh]
  split_ifs
  · simp [State.map, Forgery.map]
  · rfl

/-- Encode the value of a query. -/
def encodeQuery (enc : V → W) :
    (q : Query I V T) → ProbOracleComp (Spec I K W T) (q.Resp K)
  | .issue i v => ProbOracleComp.query (spec := Spec I K W T) (.issue i (enc v))
  | .verify i v t => ProbOracleComp.query (spec := Spec I K W T) (.verify i (enc v) t)
  | .corrupt i => ProbOracleComp.query (spec := Spec I K W T) (.corrupt i)

/-- The adversary against an authenticator for encodings that runs `A` and encodes the values
in its queries. It makes the same number of queries as `A`. -/
def Adversary.comap (A : Adversary I K P V T β) (enc : V → W) : Adversary I K P W T β :=
  fun pub => ProbOracleComp.simulate (encodeQuery enc) (A pub)

/-- Encoding the values of queries preserves the query budget. -/
theorem Adversary.isQueryBounded_comap {A : Adversary I K P V T β} (enc : V → W) {n : ℕ}
    (hA : ∀ pub, (A pub).IsQueryBounded n) (pub : P) :
    (A.comap enc pub).IsQueryBounded n :=
  OracleGame.isQueryBounded_simulate
    (fun q => by cases q <;> exact ProbOracleComp.IsQueryBounded.query _) hA pub

/-- The adversary that asks for a tag on the value `x` under the index `i`, and then verifies
the value `y` against that tag. -/
def transplant (i : I) (x y : V) : Adversary I K P V T Unit := fun _ => do
  let t ← ProbOracleComp.query (spec := Spec I K V T) (.issue i x)
  let _ ← ProbOracleComp.query (spec := Spec I K V T) (.verify i y t)
  pure ()

/-- `transplant` makes at most two queries (one `issue` and one `verify`). -/
theorem isQueryBounded_transplant (i : I) (x y : V) (pub : P) :
    (transplant (K := K) (P := P) (T := T) i x y pub).IsQueryBounded 2 :=
  (ProbOracleComp.IsQueryBounded.query _).bind (m := 1) fun _ =>
    (ProbOracleComp.IsQueryBounded.query _).bind (m := 0) fun _ => .pure () 0

/-- What the challenger's state is after `transplant`: the value `x` was issued with some tag
`t`, and the verdict of verifying `y` against `t` was recorded. -/
theorem transplant_support [DecidableEq I] [DecidableEq V] [DecidableEq T]
    {S : AuthScheme I K P V T} {i : I} {x y : V} {z : Unit × State I K V T}
    (hz : z ∈ (law S (transplant i x y)).support) :
    ∃ pk ∈ (ProbComp.eval S.keyGen).support, ∃ t ok,
      t ∈ (ProbComp.eval (S.issue (pk.2 i) [] i x)).support ∧
      ok ∈ (ProbComp.eval (S.verify (pk.2 i) [⟨i, x, t⟩] i y t)).support ∧
      z.2 = ((State.init pk.2).issued ⟨i, x, t⟩).verified ⟨i, y, t⟩ ok := by
  obtain ⟨pk, hpk, hrun⟩ := mem_support_law.mp hz
  simp only [transplant, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
    ProbOracleComp.runWith_pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hrun
  obtain ⟨⟨t, a₁⟩, h₁, ⟨ok, a₂⟩, h₂, rfl⟩ := hrun
  obtain ⟨ht, ha₁⟩ := mem_support_step_issue.mp h₁
  obtain ⟨hok, ha₂⟩ := mem_support_step_verify.mp h₂
  dsimp only [Issues, Verdict] at ht ha₁ hok ha₂ ⊢
  subst ha₁ ha₂
  exact ⟨pk, hpk, t, ok, ht, hok, rfl⟩

end Auth

namespace AuthScheme

open Auth

variable [DecidableEq I] [DecidableEq V] [DecidableEq W] [DecidableEq T]

private theorem eval_exp_comap (S : AuthScheme I K P W T) {enc : V → W}
    (henc : Function.Injective enc) (win : β → State I K V T → Bool)
    (win' : β → State I K W T → Bool) (hwin : ∀ out a, win out a = win' out (a.map enc))
    (A : Adversary I K P V T β) :
    ProbComp.eval (exp (S.comap enc) win A) = ProbComp.eval (exp S win' (A.comap enc)) := by
  unfold exp
  have hop₁ : ProbComp.eval ((game (S.comap enc) win).run A) =
      ProbComp.eval (((game S win').comap (encodeQuery (K := K) enc)).run A) := by
    refine OracleGame.eval_run_eq_of_represent _ _ (State.map enc) ?_ ?_ ?_ A
    · simp only [game, OracleGame.init_comap, ProbComp.eval_map, PMF.map_comp]
      rfl
    · intro q a
      cases q with
      | issue i v =>
        simp only [OracleGame.oracleLaw, OracleGame.comap, game, oracle, encodeQuery,
          ProbOracleComp.runState_query, issueOracle, comap, ProbComp.eval_bind,
          ProbComp.eval_pure, PMF.map_bind, PMF.pure_map, Prod.map_apply, id_eq,
          State.map_issued]
        rfl
      | verify i v t =>
        simp only [OracleGame.oracleLaw, OracleGame.comap, game, oracle, encodeQuery,
          ProbOracleComp.runState_query, verifyOracle, comap, ProbComp.eval_bind,
          ProbComp.eval_pure, PMF.map_bind, PMF.pure_map, Prod.map_apply, id_eq,
          State.map_verified henc]
        rfl
      | corrupt i =>
        simp only [OracleGame.oracleLaw, OracleGame.comap, game, oracle, encodeQuery,
          ProbOracleComp.runState_query, corruptOracle, ProbComp.eval_pure, PMF.pure_map,
          Prod.map_apply, id_eq, State.map_corrupt]
        rfl
    · intro out a
      exact hwin out a
  rw [hop₁, OracleGame.eval_run_comap]
  rfl

/-- **An injective encoding preserves strong unforgeability exactly.** The game against
`S.comap enc` is the game against `S` in which every value is replaced by its encoding. When `enc`
is injective a record was issued exactly when its encoding was, so the two games accept the same
forgeries, and the advantage of `A` against `S.comap enc` is the advantage against `S` of the
adversary that encodes the queries of `A`. -/
theorem ufAdv_comap (S : AuthScheme I K P W T) {enc : V → W} (henc : Function.Injective enc)
    (A : Adversary I K P V T β) : (S.comap enc).ufAdv A = S.ufAdv (A.comap enc) := by
  unfold ufAdv ufExp
  rw [eval_exp_comap S henc _ (fun _ a => a.forged) (fun _ a => (State.forged_map enc a).symm) A]

/-- **An injective encoding preserves existential unforgeability exactly.** The existential
unforgeability advantage of `A` against `S.comap enc` equals that of `A.comap enc` against `S`. -/
theorem eufAdv_comap (S : AuthScheme I K P W T) {enc : V → W} (henc : Function.Injective enc)
    (A : Adversary I K P V T β) : (S.comap enc).eufAdv A = S.eufAdv (A.comap enc) := by
  unfold eufAdv eufExp
  rw [eval_exp_comap S henc _ (fun _ a => a.eufForged)
    (fun _ a => (State.eufForged_map henc a).symm) A]

/-- **An injective encoding preserves tag-collision advantage exactly.** -/
theorem collAdv_comap (S : AuthScheme I K P W T) {enc : V → W} (henc : Function.Injective enc)
    (A : Adversary I K P V T β) : (S.comap enc).collAdv A = S.collAdv (A.comap enc) := by
  unfold collAdv collExp
  rw [eval_exp_comap S henc _ (fun _ a => a.collided)
    (fun _ a => (State.collided_map henc a).symm) A]

/-- **An injective encoding preserves fresh-tag unforgeability exactly.** -/
theorem freshAdv_comap (S : AuthScheme I K P W T) {enc : V → W} (henc : Function.Injective enc)
    (A : Adversary I K P V T β) : (S.comap enc).freshAdv A = S.freshAdv (A.comap enc) := by
  unfold freshAdv
  rw [eval_exp_comap S henc _ (fun _ a => a.forgeries.any Forgery.isFresh)
    (fun _ a => (State.any_isFresh_map enc a).symm) A]

private theorem eval_exp_comap_project (S : AuthScheme I K P W T) (enc : V → W)
    (win : β → State I K V T → Bool) (win' : β → State I K W T → Bool)
    (hwin : ∀ out a, win out a = win' out (a.project enc)) (A : Adversary I K P V T β) :
    ProbComp.eval (exp (S.comap enc) win A) = ProbComp.eval (exp S win' (A.comap enc)) := by
  unfold exp
  have hop : ProbComp.eval ((game (S.comap enc) win).run A) =
      ProbComp.eval (((game S win').comap (encodeQuery (K := K) enc)).run A) := by
    refine OracleGame.eval_run_eq_of_represent _ _ (State.project enc) ?_ ?_ hwin A
    · simp only [game, OracleGame.init_comap, ProbComp.eval_map, PMF.map_comp]
      rfl
    · intro q a
      cases q with
      | issue i v =>
        simp only [OracleGame.oracleLaw, OracleGame.comap, game, oracle, encodeQuery,
          ProbOracleComp.runState_query, issueOracle, comap, ProbComp.eval_bind,
          ProbComp.eval_pure, PMF.map_bind, PMF.pure_map, Prod.map_apply, id_eq]
        congr 1; funext t
        simp [State.project, State.issued, Issued.map]
      | verify i v t =>
        simp only [OracleGame.oracleLaw, OracleGame.comap, game, oracle, encodeQuery,
          ProbOracleComp.runState_query, verifyOracle, comap, ProbComp.eval_bind,
          ProbComp.eval_pure, PMF.map_bind, PMF.pure_map, Prod.map_apply, id_eq,
          State.project_verified]
        rfl
      | corrupt i =>
        simp only [OracleGame.oracleLaw, OracleGame.comap, game, oracle, encodeQuery,
          ProbOracleComp.runState_query, corruptOracle, ProbComp.eval_pure, PMF.pure_map,
          Prod.map_apply, id_eq]
        rfl
  rw [hop, OracleGame.eval_run_comap]
  rfl

/-- For **any** (possibly non-injective) encoding `enc`, the probability that `S.comap enc` accepts
a forgery that remains fresh under `enc` equals `S.ufAdv (A.comap enc)`. -/
theorem pr_forgedUnder_comap (S : AuthScheme I K P W T) (enc : V → W)
    (A : Adversary I K P V T β) :
    Pr[exp (S.comap enc) (fun _ a => a.forgedUnder enc) A] = S.ufAdv (A.comap enc) := by
  unfold ufAdv ufExp
  rw [eval_exp_comap_project S enc _ (fun _ a => a.forged) (fun _ a => by
    apply Bool.eq_iff_iff.mpr
    simp [State.forgedUnder, State.forged, State.project, List.filter_eq_nil_iff]) A]

/-- For **any** (possibly non-injective) encoding `enc`, the probability of a tag collision in the
encoded issuance log of `S.comap enc` equals `S.collAdv (A.comap enc)`. -/
theorem pr_collided_map_comap (S : AuthScheme I K P W T) (enc : V → W)
    (A : Adversary I K P V T β) :
    Pr[exp (S.comap enc) (fun _ a => (a.map enc).collided) A] = S.collAdv (A.comap enc) := by
  unfold collAdv collExp
  rw [eval_exp_comap_project S enc (fun _ a => (a.map enc).collided) (fun _ a => a.collided)
    (fun _ _ => rfl) A]

omit [DecidableEq W] in
/-- **An encoding that confuses roles breaks role separation.** Let `enc x = enc y` for values
`x` and `y` of different roles. Against `S.comap enc`, for any complete `S`, the adversary that
asks for a tag on `x` and verifies `y` against it wins the role-separation game with
probability one. -/
theorem roleSepAdv_comap_eq_one {S : AuthScheme I K P W T} (hS : S.Complete) {enc : V → W}
    {role : V → AuthRole} {x y : V} (hrole : role x ≠ role y) (henc : enc x = enc y) (i : I) :
    (S.comap enc).roleSepAdv role (transplant i x y) = 1 := by
  refine pr_exp_eq_one fun z hz => ?_
  obtain ⟨pk, hpk, t, ok, ht, hok, hz⟩ := transplant_support hz
  have hxy : x ≠ y := fun h => hrole (h ▸ rfl)
  have hok : ok = true := by
    refine hS.verify_of_issue pk hpk _ i (enc x) t ht [⟨i, enc x, t⟩] (by simp) ok ?_
    simpa [comap, Issued.map, henc] using hok
  have hfresh : ((State.init pk.2 : State I K V T).issued ⟨i, x, t⟩).Fresh ⟨i, y, t⟩ := by
    simp [State.Fresh, hxy.symm]
  rw [hz, hok, State.forgeries_verified_of_fresh hfresh]
  simp [Forgery.crossesRoles, Forgery.reuses, hrole]

omit [DecidableEq W] in
/-- **An encoding that confuses two values of a role breaks binding.** Let `enc x = enc y` for
distinct values `x` and `y` of the same role. Against `S.comap enc`, for any complete `S`, the
adversary that asks for a tag on `x` and verifies `y` against it wins the binding game with
probability one. -/
theorem bindAdv_comap_eq_one {S : AuthScheme I K P W T} (hS : S.Complete) {enc : V → W}
    {role : V → AuthRole} {x y : V} (hxy : x ≠ y) (hrole : role x = role y)
    (henc : enc x = enc y) (i : I) :
    (S.comap enc).bindAdv role (transplant i x y) = 1 := by
  refine pr_exp_eq_one fun z hz => ?_
  obtain ⟨pk, hpk, t, ok, ht, hok, hz⟩ := transplant_support hz
  have hok : ok = true := by
    refine hS.verify_of_issue pk hpk _ i (enc x) t ht [⟨i, enc x, t⟩] (by simp) ok ?_
    simpa [comap, Issued.map, henc] using hok
  have hfresh : ((State.init pk.2 : State I K V T).issued ⟨i, x, t⟩).Fresh ⟨i, y, t⟩ := by
    simp [State.Fresh, hxy.symm]
  rw [hz, hok, State.forgeries_verified_of_fresh hfresh]
  simp [Forgery.rebinds, Forgery.reuses, hrole]

omit [DecidableEq W] in
/-- **An encoding that confuses roles breaks `crossRoleAdv` (polymorphic in the role type).** For
any complete `S` and `enc x = enc y` with `role x ≠ role y`, `transplant i x y` wins with
probability one. -/
theorem crossRoleAdv_comap_eq_one {ρ : Type} [DecidableEq ρ] {S : AuthScheme I K P W T}
    (hS : S.Complete) {enc : V → W} {role : V → ρ} {x y : V} (hrole : role x ≠ role y)
    (henc : enc x = enc y) (i : I) :
    (S.comap enc).crossRoleAdv role (transplant i x y) = 1 := by
  refine pr_exp_eq_one fun z hz => ?_
  obtain ⟨pk, hpk, t, ok, ht, hok, hz⟩ := transplant_support hz
  have hxy : x ≠ y := fun h => hrole (h ▸ rfl)
  have hok : ok = true := by
    refine hS.verify_of_issue pk hpk _ i (enc x) t ht [⟨i, enc x, t⟩] (by simp) ok ?_
    simpa [comap, Issued.map, henc] using hok
  have hfresh : ((State.init pk.2 : State I K V T).issued ⟨i, x, t⟩).Fresh ⟨i, y, t⟩ := by
    simp [State.Fresh, hxy.symm]
  rw [hz, hok, State.forgeries_verified_of_fresh hfresh]
  simp [Forgery.crossesRolesAny, Forgery.reusesAny, hrole]

omit [DecidableEq W] in
/-- **An encoding that confuses two values of one role breaks `rebindAdv` (polymorphic in the role
type).** For any complete `S` and `enc x = enc y` with `x ≠ y` and `role x = role y`,
`transplant i x y` wins with probability one. -/
theorem rebindAdv_comap_eq_one {ρ : Type} [DecidableEq ρ] {S : AuthScheme I K P W T}
    (hS : S.Complete) {enc : V → W} {role : V → ρ} {x y : V} (hxy : x ≠ y)
    (hrole : role x = role y) (henc : enc x = enc y) (i : I) :
    (S.comap enc).rebindAdv role (transplant i x y) = 1 := by
  refine pr_exp_eq_one fun z hz => ?_
  obtain ⟨pk, hpk, t, ok, ht, hok, hz⟩ := transplant_support hz
  have hok : ok = true := by
    refine hS.verify_of_issue pk hpk _ i (enc x) t ht [⟨i, enc x, t⟩] (by simp) ok ?_
    simpa [comap, Issued.map, henc] using hok
  have hfresh : ((State.init pk.2 : State I K V T).issued ⟨i, x, t⟩).Fresh ⟨i, y, t⟩ := by
    simp [State.Fresh, hxy.symm]
  rw [hz, hok, State.forgeries_verified_of_fresh hfresh]
  simp [Forgery.rebindsAny, Forgery.reusesAny, hrole]

end AuthScheme

end MoleSpec
