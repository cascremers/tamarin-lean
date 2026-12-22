/-
  What a theory must provide of its message deduction.

  The normal-form theorem has two parts. The simulation (`Cert/NormalForm/Simulation.lean`,
  with the steps of `Cert/NormalForm/Step.lean` and the files after it) builds, step by step
  of an execution, a normal dependency graph with a corresponding trace; it is proved once,
  for every signature satisfying `RewriteRoots` with the facts `EqFacts`. Its one
  appeal to the attacker's deduction is the `In` step: a message that the book's attacker
  knows (`Knows`, `Cert/NormalForm/Attacker.lean`) needs a `KU` node of its canonical normal
  form. That is the realisation (`Realisation`), which each equational theory provides with
  its deduction rules and normal-form conditions; the fragment `GraphSig` is the first
  instance (`GraphSig.realisation`, `Cert/NormalForm/Instance.lean`). It is the part of
  [Meier]'s assumption A7 (the normal-form theorem for the rules `ND`) that depends on the
  theory, for its deduction `ND` (`NDSpec`, `Cert/DGraph.lean`: the rules `ND` and the
  normal-form conditions of the theory).

  The resources of the simulation for the attacker: for every message sent, a `KD` or a `KU`
  node of its canonical normal form, unless the attacker can build it (`ResO`), and for
  every fresh name it generated, a `KU` node or an unused `Fr` conclusion in the pool
  (`ResF`). A realisation has an invariant `inv` of its own, besides the generic `AInv`,
  that the simulation's other nodes keep (`KeptByOther`: the conditions under which they keep
  `AInv`, `aInv_add_other`).
-/
import TamarinCertCore.NormalForm.AttGraph

namespace Tamarin.Cert.NormalForm

open Tamarin.Semantics Tamarin.Cert

variable {FN PN : Type} [PubConst PN] [DecidableEq FN] [DecidableEq PN] {ND : NDSpec}

/-! ## The attacker's resources -/

/-- The attacker's resources in the graph: every message sent has a canonical normal form over
    the signature, with a `KD` or a `KU` node unless it has neither a fresh name nor a private
    symbol. -/
def ResO (T : Theory) (dg : DGraph FN PN) (O : Msg FN PN → Prop) : Prop :=
  ∀ o, O o → ∃ n : Msg FN PN, NFm T.sig n ∧ Semantics.EqE T.sig.equations o n ∧
    (HasKD dg n ∨ HasKU dg n ∨ ¬ n.HasFreshPriv T.sig)

/-- The form is the canonical normal form of the message's class. -/
theorem ResO.nfc {T : Theory} (hE : EqFacts FN PN T.sig) {dg : DGraph FN PN} {O : Msg FN PN → Prop}
    (h : ResO T dg O) {o : Msg FN PN} (ho : O o) :
    (HasKD dg (nfc hE o) ∨ HasKU dg (nfc hE o) ∨ ¬ (nfc hE o).HasFreshPriv T.sig) ∧
      NFm T.sig (nfc hE o) := by
  obtain ⟨n, hn, he, hr⟩ := h o ho
  rw [nfc_congr hE he, nfc_of_nfm hE hn]
  exact ⟨hr, hn⟩

omit [PubConst PN] [DecidableEq FN] [DecidableEq PN] in
theorem ResO.hasBuilt {T : Theory} {dg : DGraph FN PN} {O : Msg FN PN → Prop} (h : ResO T dg O)
    {o : Msg FN PN} (ho : O o) : HasBuilt T.sig (o.cls T.sig.equations) := by
  obtain ⟨n, hn, he, _⟩ := h o ho
  exact ⟨n, (Quotient.sound he : Msg.cls T.sig.equations o = Msg.cls T.sig.equations n).symm, hn.1⟩

/-- For every fresh name the attacker generated, a `KU` node or a pool slot. -/
def ResF (dg : DGraph FN PN) (pool : List (Nat × Nat)) (F : FN → Prop) : Prop :=
  ∀ n, F n → HasKU dg (.fresh n) ∨ ∃ s ∈ pool, dg.conc s = some ⟨"Fr", false, [.fresh n]⟩

omit [PubConst PN] [DecidableEq FN] [DecidableEq PN] in
theorem ResO.mono {T : Theory} {dg dg' : DGraph FN PN} {p p' : List (Nat × Nat)} {O : Msg FN PN → Prop}
    (h : ResO T dg O) (hg : AExt dg dg' p p') : ResO T dg' O := by
  intro o ho
  obtain ⟨n, h2, h3, h1⟩ := h o ho
  refine ⟨n, h2, h3, ?_⟩
  rcases h1 with h1 | h1 | h1
  · exact .inl (hg.hasKD h1)
  · exact .inr (.inl (hg.hasKU h1))
  · exact .inr (.inr h1)

omit [PubConst PN] [DecidableEq FN] [DecidableEq PN] in
theorem ResF.mono {dg dg' : DGraph FN PN} {p : List (Nat × Nat)} {F : FN → Prop}
    (h : ResF dg p F) (hg : AExt dg dg' p p) : ResF dg' p F := by
  intro n hn
  rcases h n hn with h1 | ⟨s, hs, hc⟩
  · exact .inl (hg.hasKU h1)
  · obtain ⟨⟨ns, hns, _⟩, _, _⟩ := hg
    exact .inr ⟨s, hs, conc_prefix hns hc⟩


/-! ## The realisation of the attacker's knowledge -/

omit [DecidableEq FN] [DecidableEq PN] in
/-- An invariant of graphs that every node kept by the attacker's invariant, of no attacker
    rule and concluding no `KU` keeps: the nodes of the simulation that are not the attacker's
    (protocol rule instances, Fresh, `irecv`, `isend`), under the hypotheses of
    `aInv_add_other`. -/
def KeptByOther (ND : NDSpec) (T : Theory) (I : DGraph FN PN → Prop) : Prop :=
  ∀ (dg : DGraph FN PN) (pool : List (Nat × Nat)) (g : GInst FN PN) (src : List (Nat × Nat)),
    AInv ND T dg pool → I dg → NodeOk ND T dg g src → ¬ AttRef g.ref →
    (∀ m, g.conclusions ≠ [⟨"KU", true, [m]⟩]) →
    (∀ m, g.conclusions = [⟨"KD", true, [m]⟩] → m.Built T.sig) →
    (∀ (v : Nat) (c : Nat × Nat), src[v]? = some c → c ∉ pool) → I (addNode dg g src)

/-- **The realisation of the attacker's knowledge**, what a theory provides to the simulation
    for its deduction `ND` (`NDSpec`): an invariant `inv` of the attacker's part of the graph,
    which the empty graph has and the other nodes keep and which gives the theory's own
    normal-form conditions (`inv_cond`; the conditions for every theory are kept by each node,
    `AInv`), and `realise`: for every message that the book's attacker knows from the
    messages sent and the fresh names it generated, and every graph with the attacker's
    invariant, `inv` and the resources for these, attacker nodes (`AExt`) that keep the
    invariants and the resources for the fresh names and give a `KU` node of the canonical
    normal form of the message. `θ0` is a valuation that respects sorts (the simulation has
    one from the step). -/
structure Realisation (ND : NDSpec) (T : Theory) (hE : EqFacts FN PN T.sig) where
  inv : DGraph FN PN → Prop
  inv_empty : inv ⟨[], []⟩
  inv_other : KeptByOther ND T inv
  inv_cond : ∀ dg pool, AInv ND T dg pool → inv dg → ND.cond T.sig dg
  realise : ∀ {θ0 : Semantics.GSubst FN PN}, θ0.RespectsSorts T.sig →
    ∀ {O : Msg FN PN → Prop} {F : FN → Prop} {m : Msg FN PN}, Knows T.sig O F m →
    ∀ (dg : DGraph FN PN) (pool : List (Nat × Nat)), AInv ND T dg pool → inv dg →
      ResO T dg O → ResF dg pool F →
      ∃ dg' pool', AInv ND T dg' pool' ∧ inv dg' ∧ AExt dg dg' pool pool' ∧ ResF dg' pool' F ∧
        HasKU dg' (nfc hE m)

end Tamarin.Cert.NormalForm
