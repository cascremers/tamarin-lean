/-
  Adding a `d_exp` node.

  * `dexpShape`, `dhTable_dexpShape`: every `d_exp` row of Tamarin's table takes `KD(x ^ _)` and
    concludes `KD(x)` or `KD(x ^ _)` for the same variable `x` (checked on the table).
  * `dexp_concl`: so the conclusion of a node `dexpNode c d e n` of the table is `c` or a power
    of `c`, and its accessible factors are those of `c ^ d` (`afactors_dexp`).
  * `dexp_nodeOk`: a `d_exp` node given by `CoverFact`, from a `KD(c ^ d)` node that is no
    `d_exp` node and a `KU(e)` node, is a normal node (`NodeOk`) that keeps `InvDH`, if its
    conclusion is new and has fresh names or private symbols.
-/
import TamarinCertCore.DH.Inv
import TamarinCertCore.DH.Table

set_option autoImplicit false

namespace Tamarin.Cert.DH

set_option linter.unusedSectionVars false

open Tamarin.Semantics Tamarin.Cert Tamarin.Cert.NormalForm

/-! ## The shape of the `d_exp` rows -/

/-- The argument of the `KD` premise is `x ^ _` and that of the conclusion `x` or `x ^ _`. -/
def shapeB : TheoryTerm → TheoryTerm → Bool
  | .app f [.var x, _], .var y => f == "exp" && x == y
  | .app f [.var x, _], .app g [.var y, _] => f == "exp" && g == "exp" && x == y
  | _, _ => false

/-- A `d_exp` row: two premises, one conclusion, each with one argument, of `shapeB`. -/
def dexpShape (r : NRule) : Bool :=
  match r.rule.premises, r.rule.conclusions with
  | [p, _], [k] =>
    match p.args, k.args with
    | [a], [b] => shapeB a b
    | _, _ => false
  | _, _ => false

/-- **Every `d_exp` row of the table keeps the base.** -/
theorem dhTable_dexpShape :
    (DH.dhTable.filter NRule.isDestr).all (fun r => r.ref != .destr "_exp" || dexpShape r) = true := by
  decide

variable {FN PN : Type} [PubConst PN] [DecidableEq FN] [DecidableEq PN]

theorem shapeB_spec {S : ACSyms} (hexp : "exp" ∉ S.ac ∧ "exp" ∉ S.c) {a b : TheoryTerm}
    (h : shapeB a b = true) (θ : GSubst FN PN) {c d : Msg FN PN}
    (ha : cn S (a.inst θ) = .app "exp" [c, d]) :
    cn S (b.inst θ) = c ∨ ∃ y, cn S (b.inst θ) = .app "exp" [c, y] := by
  unfold shapeB at h
  split at h
  · rename_i f x t y
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, rfl⟩ := h
    rw [Term.inst_app, cn_app_free hexp.1 hexp.2] at ha
    simp only [List.map_cons, List.map_nil, Term.app.injEq, List.cons.injEq, true_and] at ha
    exact .inl (by rw [Term.inst_var]; rw [Term.inst_var] at ha; exact ha.1)
  · rename_i f x t g y t'
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
    rw [Term.inst_app, cn_app_free hexp.1 hexp.2] at ha
    simp only [List.map_cons, List.map_nil, Term.app.injEq, List.cons.injEq, true_and] at ha
    refine .inr ⟨cn S (t'.inst θ), ?_⟩
    rw [Term.inst_app, cn_app_free hexp.1 hexp.2]
    simp only [List.map_cons, List.map_nil, Term.inst_var] at ha ⊢
    rw [ha.1]
  · cases h

/-- **The conclusion of a `d_exp` node of the table is the base or a power of it.** -/
theorem dexp_concl {sig : Signature} (hexp : "exp" ∉ (sigSyms sig).ac ∧ "exp" ∉ (sigSyms sig).c)
    {r : NRule} (hr : r ∈ dhRules sig) {θ : GSubst FN PN} {c d e n : Msg FN PN}
    (h : r.instC (sigSyms sig) θ = dexpNode c d e n) :
    n = c ∨ ∃ y, n = .app "exp" [c, y] := by
  unfold dhRules at hr
  split at hr
  · have href : r.ref = .destr "_exp" := congrArg GInst.ref h
    have hs : dexpShape r = true := by
      have := List.all_eq_true.1 dhTable_dexpShape r hr
      rw [href] at this
      simpa using this
    unfold dexpShape at hs
    split at hs
    · rename_i p q k hp hk
      split at hs
      · rename_i a b ha hb
        have hprem := congrArg GInst.premises h
        have hconc := congrArg GInst.conclusions h
        simp only [NRule.instC, dexpNode, hp, hk, List.map_cons, List.map_nil,
          List.cons.injEq] at hprem hconc
        have hpa := congrArg Semantics.Fact.args hprem.1
        have hka := congrArg Semantics.Fact.args hconc.1
        simp only [Semantics.Fact.instC, ha, hb, List.map_cons, List.map_nil, List.cons.injEq,
          and_true] at hpa hka
        rw [← hka]
        exact shapeB_spec hexp hs θ hpa
      · cases hs
    · cases hs
  · cases hr

/-- The accessible factors of the base or a power of it are those of the power `c ^ d`. -/
theorem afactors_dexp {bp : Bool} {c d n z : Msg FN PN} (hn : n = c ∨ ∃ y, n = .app "exp" [c, y])
    (hz : z ∈ afactors bp n) : z ∈ afactors bp (.app "exp" [c, d]) := by
  have hc : ∀ y, z ∈ afactors bp (.app "exp" [c, y] : Msg FN PN) ↔ z ∈ afactors bp c := by
    intro y
    rw [mem_afactors_app]
    simp [accArgs, gf]
  rw [hc]
  rcases hn with rfl | ⟨y, rfl⟩
  · exact hz
  · exact (hc y).1 hz

/-! ## Adding a `d_exp` node -/

/-- The arguments of a conclusion of a normal graph are normal. -/
theorem irr_of_conc {ND : NDSpec} {T : Theory} {dg : DGraph FN PN} (hn : dg.NormalCore ND T)
    {c : Nat × Nat} {f : SFact FN PN} (h : dg.conc c = some f) {m : Msg FN PN} (hm : m ∈ f.args) :
    IrrM T.sig m := by
  simp only [DGraph.conc, Option.bind_eq_some_iff] at h
  obtain ⟨g, hg, hf⟩ := h
  exact hn.n1 g (List.mem_of_getElem? hg) f
    (List.mem_append_right _ (List.mem_of_getElem? hf)) m hm

/-- **A `d_exp` node of the table** (given, e.g., by `CoverFact`) on a `KD(c ^ d)` node that is
    no `d_exp` node and a `KU(e)` node, with a new conclusion `KD(n)` that has fresh names or
    private symbols: a normal node, from persistent sources, that keeps `InvDH`; the
    attacker's invariant `AInv` holds for the graph with it, an attacker extension with the
    same pool. -/
theorem dexp_node {T : Theory} {hE : EqFacts FN PN T.sig}
    (hexp : "exp" ∉ (sigSyms T.sig).ac ∧ "exp" ∉ (sigSyms T.sig).c)
    {dg : DGraph FN PN} {pool : List (Nat × Nat)} (hi : AInv NDSpec.dh T dg pool) (hI : InvDH hE dg)
    {c d e n : Msg FN PN} {i0 : Nat} (hkd : dg.kdConc i0 (.app "exp" [c, d]))
    (hnd : ∀ g0 : GInst FN PN, dg.nodes[i0]? = some g0 → g0.ref.isDExp = false)
    (hku : HasKU dg e)
    {r : NRule} (hr : r ∈ dhRules T.sig) {θ : GSubst FN PN} (hθ : θ.RespectsSorts T.sig)
    (hg : r.instC (sigSyms T.sig) θ = dexpNode c d e n)
    (hn : n = nfc hE (.app "exp" [.app "exp" [c, d], e]))
    (hirr : IrrM T.sig n) (hb : n.Built T.sig) (hfp : n.HasFreshPriv T.sig)
    (hnkd : ¬ HasKD dg n) (hnku : ¬ HasKU dg n) (hnf : ¬ (dexpNode c d e n).ForbiddenExp T.sig)
    (hnp : ¬ dg.ForbiddenBP T.sig dg.nodes.length (dexpNode c d e n)) :
    let src := [(i0, 0), kuSrc dg e]
    NodeOk NDSpec.dh T dg (dexpNode c d e n) src ∧
      AInv NDSpec.dh T (addNode dg (dexpNode c d e n) src) pool ∧
      AExt dg (addNode dg (dexpNode c d e n) src) pool pool ∧
      InvDH hE (addNode dg (dexpNode c d e n) src) := by
  intro src
  let g := dexpNode c d e n
  have hsrcF : ∀ (v : Nat) (cc : Nat × Nat), src[v]? = some cc →
      dg.conc cc = g.premises[v]? ∧ ∃ f, dg.conc cc = some f ∧ f.persistent = true ∧ f.name ≠ "Fr" := by
    intro v cc hv
    match v, hv with
    | 0, hv =>
      simp only [src, List.getElem?_cons_zero, Option.some.injEq] at hv; subst hv
      exact ⟨by simpa [g, dexpNode] using conc_of_kdConc hkd, _, conc_of_kdConc hkd, rfl, by simp⟩
    | 1, hv =>
      simp only [src, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hv
      subst hv
      exact ⟨by simpa [g, dexpNode] using kuSrc_spec hku, _, kuSrc_spec hku, rfl, by simp⟩
    | _ + 2, hv => simp [src] at hv
  have hsrc_lt : ∀ (v : Nat) (cc : Nat × Nat), src[v]? = some cc → cc.1 < dg.nodes.length := by
    intro v cc hv
    obtain ⟨_, f, hf, _⟩ := hsrcF v cc hv
    exact conc_lt hf
  have hrnd : r ∈ dgRules NDSpec.dh T :=
    nd_mem (ND := NDSpec.dh) (by rw [NDSpec.dh_rules]; exact List.mem_append_right _ (List.mem_append_left _ hr))
  have ok : NodeOk NDSpec.dh T dg g src := by
    refine ⟨⟨r, hrnd, θ, hθ, hg.symm⟩, ?_, rfl, fun v cc hv => (hsrcF v cc hv).1, ?_, ?_, ?_, ?_, ?_⟩
    · intro fa hfa m hm
      simp only [g, dexpNode, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hfa
      rcases hfa with (rfl | rfl) | rfl
      · simp at hm; subst hm; exact irr_of_kdConc hi.normal hkd
      · simp at hm; subst hm
        obtain ⟨j, hj⟩ := hku
        exact irr_of_kuConc hi.normal hj
      · simp at hm; subst hm; exact hirr
    · intro v cc hv hlin
      obtain ⟨_, f, hf, hpf, _⟩ := hsrcF v cc hv
      obtain ⟨f', hf', hp'⟩ := hlin
      rw [hf] at hf'; cases hf'; rw [hpf] at hp'; cases hp'
    · intro h; cases h
    · intro m hm; simp [g, dexpNode] at hm
    · intro m hm; simp [g, dexpNode] at hm; subst hm
      exact ⟨fun i h => hnkd ⟨i, h⟩, fun i h => hnku ⟨i, h⟩, hfp⟩
    · intro m hm; simp [g, dexpNode] at hm
  obtain ⟨hinv, hext⟩ := aInv_add hi ok trivial (by simp [g, dexpNode])
    (fun v cc hv => by obtain ⟨_, f, hf, hp, _⟩ := hsrcF v cc hv; exact .inl ⟨f, hf, hp⟩)
    (by
      intro m hm
      simp only [g, dexpNode, List.cons.injEq, Semantics.Fact.mk.injEq, and_true] at hm
      rcases hm with hm | hm
      · exact absurd hm.1 (by decide)
      · rw [← hm.2.2]; exact hb)
  rw [pool_filter_eq hi (by
    intro cc hc
    obtain ⟨v, hv⟩ := List.mem_iff_getElem?.1 hc
    obtain ⟨_, f, hf, _, hn⟩ := hsrcF v cc hv
    exact ⟨f, hf, hn⟩)] at hinv hext
  refine ⟨ok, hinv, hext, ?_⟩
  have hdx : g.ref.isDExp = true := rfl
  refine hI.add (fun e he => ?_) hsrc_lt ?_ ?_ (fun _ => ⟨c, d, e, by rw [hn], hku, ⟨i0, hkd, hnd⟩, hnf⟩)
    (.inl rfl) hnp
  · obtain ⟨_, f, hc, hp⟩ := hi.normal.dg1 e he
    exact ⟨conc_lt hc, prem_lt hp⟩
  · intro _ v cc hv g0 hg0
    match v, hv with
    | 0, hv =>
      simp only [src, List.getElem?_cons_zero, Option.some.injEq] at hv; subst hv
      exact hnd g0 hg0
    | 1, hv =>
      simp only [src, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hv
      subst hv
      -- a `KU` node is no `d_exp` node (those conclude `KD`)
      cases hx : g0.ref.isDExp
      · rfl
      · obtain ⟨c', d', e', rfl, -, -⟩ := hI.dexp g0 (List.mem_of_getElem? hg0) hx
        have := kuSrc_spec hku
        simp only [DGraph.conc, hg0, Option.bind_some, dexpNode] at this
        cases h1 : (kuSrc dg e).2 with
        | zero => rw [h1] at this; simp at this
        | succ k => rw [h1] at this; simp at this
    | _ + 2, hv => simp [src] at hv
  · intro fa hfa m hm z hz
    simp only [dexpNode, List.mem_singleton] at hfa
    subst hfa
    simp only [List.mem_singleton] at hm
    subst hm
    have hz' := afactors_dexp (d := d) (dexp_concl hexp hr hg) hz
    exact (hI.avail (i0, 0) _ (conc_of_kdConc hkd) _ (List.mem_singleton_self _) z hz').add

end Tamarin.Cert.DH
