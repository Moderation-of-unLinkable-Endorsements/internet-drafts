module

public import MoleSpec.Credential.Privacy
public import MoleSpec.Credential.VoleAct

/-!
# The hybrids between VOLE-ACT and its simulator

The simulation advantage of VOLE-ACT is bounded by a sequence of games. Each game runs the
Clients' side of the protocol with a variant of the scheme; consecutive games differ in one
respect, which one primitive hides.

* Game 0 is the real experiment: honest proofs, commitments to the Clients' true states.
* Game 1 replaces every proof by a simulated proof under a simulated reference string. The
  proof system's zero knowledge pays for this hop.
* Game 1' forgets the openings of the Clients' commitments, which nothing uses any more once
  the proofs are simulated. This hop is free.
* Game 2 replaces every commitment by a commitment to a fixed message. The hiding of the
  commitment pays for this hop.
* Game 3 is the ideal experiment, in which a nullifier is drawn when it is revealed and not
  when it is committed to. Since nothing depends on a committed nullifier before it is
  revealed, this hop is free.

This module defines the variants of the scheme and the experiments of games 1, 1' and 2.

## Main definitions

* `MoleSpec.Credential.hybridScheme`: VOLE-ACT with simulated proofs, with or without the
  openings, and with commitments to the true or to the fixed message.
* `MoleSpec.Credential.hybridExperiment`: the Clients' side run with a hybrid scheme under a
  simulated reference string.
-/

@[expose] public section

namespace MoleSpec.Credential

open Cslib Cslib.Crypto Cslib.Probability Cslib.Crypto.Protocols

variable {V : VoleActTypes} [Inhabited V.Ctx] [DecidableEq V.Com] [Fintype V.Nf] [Inhabited V.Nf]
  [Fintype V.Salt] [Nonempty V.Salt] [Inhabited V.Opn]

/-- **A hybrid of VOLE-ACT.** The Moderator's algorithms and the Client's two finalizations are
those of `voleAct`. Every proof is simulated from the trapdoor `td`, and the Client's two
randomized algorithms have two switches.

* `blind`: when set, the Client stores a fixed value in place of each opening, and does not
  check, before presenting, that its Credential's commitment opens as expected.
* `dummy`: when set, every commitment is to `dummyMsg` and not to the Client's state. -/
noncomputable def hybridScheme (w : ℕ) (b : Binding) (P : VoleActPrims w V) (td : V.Trap)
    (blind dummy : Bool) : ActScheme w (voleActTypes V) :=
  { (voleAct w b P).toActScheme with
    issueReq := fun pp _ ctx _ =>
      ProbComp.uniform V.Nf >>= fun nf => P.com.openGen >>= fun o =>
        let c := P.com.com pp.1
          (if dummy then dummyMsg w V else comMsg b nf ctx ⟨0, Nat.two_pow_pos w⟩) o
        pure (⟨nf, if blind then default else o, c⟩, c)
    present := fun pp pk ctx chal cred s =>
      if h : (blind = true ∨ credOpens w b P pp.1 ctx cred) ∧ credOk w b P pk ctx cred s then
        ProbComp.uniform V.Nf >>= fun nf' => P.com.openGen >>= fun o' =>
          let c' := P.com.com pp.1
            (if dummy then dummyMsg w V
              else comMsg b nf' ctx ⟨cred.t + cred.x - s, h.2.change_lt⟩) o'
          P.nizk.simProve pp.2 td (spendStmt pp.1 pk ctx chal cred s c') >>= fun π =>
            pure (some
              (⟨nf', cred.t + cred.x - s, if blind then default else o', c', (cred.nf, s, c', π)⟩,
                (cred.nf, s, c', π)))
      else pure none }

/-- **Games 1, 1' and 2.** The Clients' side of the protocol, run with the hybrid scheme with
simulated proofs, under a commitment key and a simulated reference string whose trapdoor the
hybrid holds. Game 1 is `blind := false`, `dummy := false`; game 1' is `blind := true`,
`dummy := false`; game 2 is `blind := true`, `dummy := true`. -/
noncomputable def hybridExperiment [DecidableEq V.SPK] [DecidableEq V.Ctx] (w : ℕ) (b : Binding)
    (P : VoleActPrims w V) (rule : PairRule) (k : ℕ) (blind dummy : Bool)
    (A : PrivAdversary w (voleActTypes V) k) : Experiment :=
  (voleAct w b P).simSetup >>= fun ppt =>
    (privRealGame (hybridScheme w b P ppt.2 blind dummy) rule k ppt.1).run fun _ =>
      A ppt.1

end MoleSpec.Credential
