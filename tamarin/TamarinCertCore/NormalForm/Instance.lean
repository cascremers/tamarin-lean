/-
  The fragment `GraphSig` as a realisation of the attacker's knowledge.

  In the fragment the book's message deduction rules are `Out`, `In`, `FreshK`, `PubK`, `App_f`
  for the public symbols that are not destructors, and the element rules of the multiset
  union and of the AC symbols with an element destructor (`GraphSig.messageDeductionRules_eq`:
  no destructor rules, no number rules). So what the book's attacker knows (`Knows`) is in
  `BK` (`knows_bk`), which `bk_realize` (`Cert/NormalForm/Realize.lean`) turns into nodes of
  `ndRules ++ resultRules`. The shape of the `KU` nodes and the absence of consecutive
  overwrites of the same field (`OverwriteInv`) give the realisation of the fragment
  (`GraphSig.realisation`), with the side conditions `pairingOk` and `groundRhsOk` and element
  symbols that are binary symbols of the signature.
-/
import TamarinCertCore.NormalForm.Realize

namespace Tamarin.Cert.NormalForm

open Tamarin.Semantics Tamarin.Cert

set_option linter.unusedSimpArgs false

variable {FN PN : Type} [PubConst PN] [DecidableEq FN] [DecidableEq PN]

omit [PubConst PN] [DecidableEq FN] [DecidableEq PN] in
/-- **The attacker's rules in the fragment** `GraphSig`: the book's rules, with `App_f` for the
    public symbols that are not destructors, and the element rules of the multiset union and of
    the AC symbols with an element destructor; no destructor rules (no stated equation applies
    a destructor, `GraphSig.destKRules_eq`) and a number rule when enabled. -/
theorem _root_.Tamarin.Cert.GraphSig.messageDeductionRules_eq {sig : Signature} (h : GraphSig sig) :
    messageDeductionRules sig =
      [outRule, inRule, freshKRule, pubKRule] ++
        (sig.funs.filter (fun f => !f.priv && !sig.destructors.contains f.name)).map appKRule ++
        (elemSyms sig).map elemKRule ++
        (if sig.nat then [natKRule] else []) := by
  cases hm : sig.multiset <;>
    simp [messageDeductionRules, h.destKRules_eq, elemSyms, hm, unionKRule, List.map_map,
      Function.comp_def]

omit [DecidableEq FN] [DecidableEq PN] in
/-- **What the book's attacker knows** is in `BK`, for a signature whose attacker's rules are
    those of the fragment (`GraphSig.messageDeductionRules_eq`). -/
theorem knows_bk_of_rules {sig : Signature}
    (hrules : messageDeductionRules sig =
      [outRule, inRule, freshKRule, pubKRule] ++
        (sig.funs.filter (fun f => !f.priv && !sig.destructors.contains f.name)).map appKRule ++
        (elemSyms sig).map elemKRule ++
        (if sig.nat then [natKRule] else []))
    {O : Msg FN PN → Prop} {F : FN → Prop}
    {m : Msg FN PN} (h : Knows sig O F m) : BK sig O F m := by
  induction h with
  | out ho => exact .out ho
  | fresh hn => exact .fresh hn
  | eqv _ he ih => exact .eqv ih he
  | @rule r θ t hr hθ hprem _ hc ih =>
    simp only [hrules, List.mem_append, List.mem_cons, List.not_mem_nil,
      or_false, List.mem_map, List.mem_filter] at hr
    rcases hr with (((rfl | rfl | rfl | rfl) | ⟨f, ⟨hf, hfpriv⟩, rfl⟩) | ⟨f, hf, rfl⟩) | hr
    · -- `Out`: its premise is not `!K`
      obtain ⟨u, hu⟩ := hprem _ (List.mem_singleton_self _)
      simp [outRule] at hu
    · simp [inRule] at hc
    · -- `FreshK`: its premise is not `!K`
      obtain ⟨u, hu⟩ := hprem _ (List.mem_singleton_self _)
      simp [freshKRule] at hu
    · -- `PubK`: a public name
      simp only [pubKRule, List.mem_singleton, Semantics.Fact.mk.injEq, List.cons.injEq,
        and_true, true_and] at hc
      subst hc
      obtain ⟨q, hq⟩ := hθ ⟨"x", .pub⟩
      simp only [Term.inst_var, hq]
      exact .pub q
    · -- `App_f`: a public function symbol applied to known messages
      simp only [appKRule, List.mem_singleton, Semantics.Fact.mk.injEq, List.cons.injEq,
        and_true, true_and] at hc
      subst hc
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hfpriv
      have hpubf : canApply sig f.name ((List.range f.arity).map
          (fun i => (Term.var (deductionArgVar i)).inst θ)).length = true := by
        refine canApply_mk ?_ (by simpa using hfpriv.2)
        simp only [List.length_map, List.length_range, Signature.isPublic, List.any_eq_true]
        exact ⟨f, hf, by simpa using hfpriv.1⟩
      simp only [Term.inst_app, List.map_map, Function.comp_def]
      refine .app (by simpa [List.map_map, Function.comp_def] using hpubf) (fun a ha => ?_)
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 ha
      exact ih (.var (deductionArgVar i)) (by simp [appKRule]; exact ⟨i, List.mem_range.1 hi, rfl⟩)
    · -- `Elem_f`: an element of a known application
      simp only [elemKRule, List.mem_singleton, Semantics.Fact.mk.injEq, List.cons.injEq,
        and_true, true_and] at hc
      subst hc
      have hprem' := ih (.app f [deductionVarX, deductionVarY]) (by simp [elemKRule])
      simp only [Term.inst_app, List.map_cons, List.map_nil, deductionVarX, deductionVarY,
        Term.inst_var] at hprem' ⊢
      exact .elem hf (hθ ⟨"x", .msg⟩) (hθ ⟨"y", .msg⟩) hprem'
    · split at hr
      · rename_i hn
        obtain rfl := List.mem_singleton.mp hr
        simp only [natKRule, List.mem_singleton, Semantics.Fact.mk.injEq, List.cons.injEq,
          and_true, true_and] at hc
        subst hc
        rw [Term.inst_var]
        exact .number hn (hθ ⟨"x", .nat⟩)
      · cases hr

omit [DecidableEq FN] [DecidableEq PN] in
/-- **What the book's attacker knows, in the fragment**, is in `BK`. -/
theorem knows_bk {sig : Signature} (hfr : GraphSig sig) {O : Msg FN PN → Prop} {F : FN → Prop}
    {m : Msg FN PN} (h : Knows sig O F m) : BK sig O F m :=
  knows_bk_of_rules hfr.messageDeductionRules_eq h

/-- **The realisation of the fragment** `GraphSig`, for the standard deduction rules `NDSpec.std`: the
    invariant is the shape of the `KU` nodes (`ShapeKU`) and that destructing a union gives an
    element (`DGraph.UnionElem`), together with the input of every overwrite
    (`OverwriteInv`). The theorem `bk_realize` realises what
    the attacker knows (`knows_bk`). -/
def _root_.Tamarin.Cert.GraphSig.realisation {T : Theory} (hfr : GraphSig T.sig)
    (hE : EqFacts FN PN T.sig) (hpair : pairingOk T.sig = true) (hgr : groundRhsOk T.sig = true)
    (helem : ∀ f ∈ elemSyms T.sig, T.sig.hasSym f 2 = true) : Realisation .std T hE where
  inv dg := ShapeKU T.sig dg ∧ unionCond T.sig dg ∧ OverwriteInv T.sig dg
  inv_empty := ⟨by intro i m h; simp [DGraph.kuConc] at h, fun _ g hg => by simp at hg,
    OverwriteInv.empty _⟩
  inv_other := fun _ _ _ _ hi hI ok hatt hnku _ _ =>
    ⟨hI.1.add hnku, fun hu => (hI.2.1 hu).add (fun h => absurd (h ▸ trivial : AttRef _) hatt),
      hI.2.2.add_other hi.normal ok (overwrite_other hatt)⟩
  inv_cond := fun _ _ _ hI => ⟨hI.2.1, hI.2.2.noEdge⟩
  realise := by
    intro θ0 h0 O F m hK dg pool hi hI hro hrf
    obtain ⟨dg', pool', ⟨hi', hext⟩, hrf', hku⟩ :=
      bk_realize hfr h0 hE hpair hgr helem (knows_bk hfr hK) dg pool ⟨hi, hI.1, hI.2.1, hI.2.2⟩ hro hrf
    exact ⟨dg', pool', hi'.toAInv, ⟨hi'.shape, hi'.union, hi'.inv⟩, hext, hrf', hku⟩

end Tamarin.Cert.NormalForm
