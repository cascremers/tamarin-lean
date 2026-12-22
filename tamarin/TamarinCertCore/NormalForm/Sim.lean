/-
  The nodes of the book's steps.

  Besides the attacker's deduction, the graph has the nodes of the book's steps: protocol
  rule instances (with the canonical normal forms of the step's values), Fresh instances,
  `irecv` for a message sent that the attacker deconstructs, and `isend` for a message it
  sends. They keep `AInv` when their linear premises are not pool slots and they conclude no
  `KU` (`aInv_add_other`), and a realisation's invariant by `KeptByOther`
  (`aInv_add_other_inv`).
-/
import TamarinCertCore.NormalForm.Realisation

namespace Tamarin.Cert.NormalForm

open Tamarin.Semantics Tamarin.Cert


variable {FN PN : Type} [PubConst PN] [DecidableEq FN] [DecidableEq PN] {ND : NDSpec}

omit [DecidableEq FN] [DecidableEq PN] in
/-- **Other nodes keep the attacker's invariant**: they conclude no `KU`, a `KD` only of a
    message built from the signature, and their premises are not pool slots. -/
theorem aInv_add_other {T : Theory} {dg : DGraph FN PN} {pool : List (Nat × Nat)}
    (hi : AInv ND T dg pool) {g : GInst FN PN} {src : List (Nat × Nat)} (ok : NodeOk ND T dg g src)
    (hnku : ∀ m, g.conclusions ≠ [⟨"KU", true, [m]⟩])
    (hbuilt : ∀ m, g.conclusions = [⟨"KD", true, [m]⟩] → m.Built T.sig)
    (hsrc : ∀ (v : Nat) (c : Nat × Nat), src[v]? = some c → c ∉ pool) :
    AInv ND T (addNode dg g src) pool := by
  have hpre : (addNode dg g src).nodes = dg.nodes ++ [g] := rfl
  refine ⟨normal_addNode hi.normal ok, ?_, ?_, ?_, hi.poolNodup⟩
  · intro i m hk
    rcases hk with hk | hk
    · rcases addNode_kuConc dg g src hk with ⟨_, hk'⟩ | ⟨_, hc⟩
      · exact hi.built i m (.inl hk')
      · exact absurd hc (hnku m)
    · rcases addNode_kdConc dg g src hk with ⟨_, hk'⟩ | ⟨_, hc⟩
      · exact hi.built i m (.inr hk')
      · exact hbuilt m hc
  · intro s hs
    obtain ⟨n, hn⟩ := hi.poolFr s hs
    exact ⟨n, conc_prefix hpre hn⟩
  · intro s hs e he
    rcases mem_addNode_edges he with he | ⟨v, hv, _⟩
    · exact hi.poolUnused s hs e he
    · intro heq
      exact hsrc v _ hv (heq ▸ hs)

omit [DecidableEq FN] [DecidableEq PN] in
/-- `aInv_add_other` with an invariant that such nodes keep. -/
theorem aInv_add_other_inv {T : Theory} {I : DGraph FN PN → Prop} (hK : KeptByOther ND T I)
    {dg : DGraph FN PN} {pool : List (Nat × Nat)} (hi : AInv ND T dg pool) (hI : I dg)
    {g : GInst FN PN} {src : List (Nat × Nat)} (ok : NodeOk ND T dg g src)
    (hatt : ¬ AttRef g.ref) (hnku : ∀ m, g.conclusions ≠ [⟨"KU", true, [m]⟩])
    (hbuilt : ∀ m, g.conclusions = [⟨"KD", true, [m]⟩] → m.Built T.sig)
    (hsrc : ∀ (v : Nat) (c : Nat × Nat), src[v]? = some c → c ∉ pool) :
    AInv ND T (addNode dg g src) pool ∧ I (addNode dg g src) :=
  ⟨aInv_add_other hi ok hnku hbuilt hsrc, hK dg pool g src hi hI ok hatt hnku hbuilt hsrc⟩

end Tamarin.Cert.NormalForm
