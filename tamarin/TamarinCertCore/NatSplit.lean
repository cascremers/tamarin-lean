import TamarinCertCore.Counter

/-! A strict subterm of a natural number is itself a number, and has
a positive complement under addition. Both witnesses are recovered
modulo the signature axioms before the regular equation steps run. -/
namespace Tamarin.Cert
open Tamarin.Semantics
variable {FN PN : Type} [PubConst PN] {ND : NDSpec}
omit [PubConst PN] in
private theorem natPart {sig : Signature} (hn : sig.nat = true)
    {a b : Msg FN PN} (hs : SubSynt a b) (hb : b.IsNat) :
    a.IsNat ∧ ∃ d : Msg FN PN, d.IsNat ∧
      Semantics.EqE sig.acEquations b (.app BuiltinConstant.natPlus [a,d]) := by
  have hmem : BuiltinConstant.natPlus ∈ (sigSyms sig).ac := by simp [sigSyms, acNames, hn]
  induction hs with
  | arg h =>
    cases hb with
    | one => cases h
    | plus hx hy =>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl
      · exact ⟨hx, _, hy, .refl _⟩
      · exact ⟨hy, _, hx, (sigAxioms sig).eqE_comm (.inl hmem) _ _⟩
  | trans _ _ ih jh =>
    obtain ⟨hm, d, hd, he⟩ := jh hb
    obtain ⟨ha, z, hz, h'⟩ := ih hm
    exact ⟨ha, _, .plus hz hd, he.trans ((eqE_bin _ h' (.refl d)).trans
      ((sigAxioms sig).eqE_assoc hmem _ _ _).symm)⟩

private theorem natSubtermDiff {sig : Signature} (hfr : EqFacts FN PN sig) (hn : sig.nat = true)
    {a b : Msg FN PN} (hs : Subterm sig a b)
    (hb : b.IsNat) (hb' : (cn (sigSyms sig) b).Built sig)
    (hir : IrreducibleMod sig.acEquations sig.rewriteRules (cn (sigSyms sig) b)) :
    ∃ x d : Msg FN PN, x.IsNat ∧ d.IsNat ∧ Semantics.EqE sig.equations a x ∧
      Semantics.EqE sig.equations b (.app BuiltinConstant.natPlus [x,d]) := by
  obtain ⟨u,v,⟨_,hu,_⟩,⟨bv,hv,nv⟩,x,y,hx,hy,sub⟩ := hs
  have he := hfr.uniqueNF_eqs _ _ bv hb' (irr_of_normal nv) hir (hv.symm.trans (eqE_cn_sig sig _))
  have he' := (hy.trans he).trans (eqE_cn (sigAxioms sig) _).symm
  obtain ⟨hnx,d,hd,eq⟩ := natPart hn sub ((isNat_of_eqE (sigAxioms sig) he').mpr hb)
  exact ⟨x,d,hnx,hd,hu.trans (eqE_mono (acEquations_sub sig) hx.symm),
    eqE_mono (acEquations_sub sig) (he'.symm.trans eq)⟩

private theorem numeric_sound {sig : Signature} {θ : Valuation FN PN}
    (h : θ.RespectsSorts sig) (t : TheoryTerm) (ok : numeric t) : (t.inst θ.msg).IsNat := by
  induction t using Term.ind' with
  | hconst => contradiction
  | hvar v =>
    simp only [numeric,numericFor, beq_iff_eq] at ok
    simpa [ok,InDomain,Term.inst_var] using h v
  | happ f as ih =>
    match as with
    | [] =>
      simp only [numeric,numericFor,beq_iff_eq] at ok
      subst f
      exact .one
    | [a,b] =>
      simp only [numeric,numericFor, Bool.and_eq_true,beq_iff_eq] at ok
      obtain ⟨⟨rfl, ha⟩, hb⟩ := ok
      exact .plus (ih a (by simp) ha) (ih b (by simp) hb)
    | [_] | _::_::_::_ => contradiction

/-- Numeric messages consist only of one and addition. Message variables
can still become numeric after instantiation. -/
private def mayBeNumeric := numericFor (fun sort => sort == .nat || sort == .msg)

private theorem mayBeNumeric_of_nat {sig : Signature} {θ : Valuation FN PN}
    (hs : θ.RespectsSorts sig) (t : TheoryTerm) (h : (t.inst θ.msg).IsNat) :
    mayBeNumeric t := by
  induction t using Term.ind' with
  | hconst => cases h
  | hvar x =>
    have hdom := hs x
    simp only [Term.inst_var] at h
    cases hx : x.sort <;> simp [mayBeNumeric,numericFor,hx] <;>
      simp only [hx, InDomain] at hdom <;> obtain ⟨_,he⟩ := hdom <;> rw [he] at h <;> cases h
  | happ f args ih =>
    rw [Term.inst_app] at h
    match args with
    | [] =>
      cases h
      simp [mayBeNumeric,numericFor]
    | [a,b] =>
      simp only [List.map_cons, List.map_nil] at h
      cases h with
      | plus ha hb =>
        simp [mayBeNumeric, numericFor]
        exact ⟨ih a (by simp) ha, ih b (by simp) hb⟩
    | [_] | _::_::_::_ => cases h

/-- A normal term that cannot be numeric cannot be a part of a counter. -/
def excludesNumericPart (T : Theory) (Γ : System) (s t : TheoryTerm) : Bool :=
  T.sig.nat && numeric t && !mayBeNumeric s && normalTerm T Γ s && normalTerm T Γ t

theorem excludesNumericPart_sound {T : Theory} {Γ : System} {dg : DGraph FN PN}
    {θ : Valuation FN PN} {s t : TheoryTerm} (hM : Model ND T Γ dg θ)
    (hfr : EqFacts FN PN T.sig) (h : excludesNumericPart T Γ s t) :
    ¬ Subterm T.sig (s.inst θ.msg) (t.inst θ.msg) := by
  simp only [excludesNumericPart, Bool.and_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨hn,ht⟩,hs⟩,ns⟩,nt⟩ := h
  intro sub
  obtain ⟨x,y,hx,hy,xy⟩ := Smaller.of_subterm hM hfr sub ns nt
  have ax := sigAxioms T.sig
  have ny := (isNat_of_eqE ax (hy.trans (eqE_cn ax _).symm)).mpr (numeric_sound hM.sorts t ht)
  have nx := (natPart hn xy ny).1
  have hn := mayBeNumeric_of_nat hM.sorts s ((isNat_of_eqE ax (hx.trans (eqE_cn ax _).symm)).mp nx)
  simp [hs] at hn

private def natSplitFormula (s t : TheoryTerm) (x d : Var) : GF :=
  if numeric s then
    .guarded .ex [.msg d] [.eq (.app BuiltinConstant.natPlus [s,.var d]) t] (.conj [])
  else
    .guarded .ex [.msg x, .msg d] [.eq s (.var x),
      .eq (.app BuiltinConstant.natPlus [.var x,.var d]) t] (.conj [])

/-- Expose the difference as a fresh existential variable. For a
message-sorted operand also expose its numeric representative. -/
def natSplitStep (T : Theory) (s t : TheoryTerm) (x d : Var) (Γ : System) : Option (List System) :=
  if T.sig.nat = true ∧ numeric t = true ∧ normalTerm T Γ t = true ∧
    provesSubterm T Γ s t = true ∧ x.sort = .nat ∧ d.sort = .nat ∧ x ≠ d ∧
    x ∉ s.vars ∧ x ∉ t.vars ∧ d ∉ s.vars ∧ d ∉ t.vars then
    some [Γ.addFormulas [natSplitFormula s t x d]]
  else none

theorem natSplitStep_complete {T : Theory} {s t : TheoryTerm} {x d : Var} {Γ : System} {Γs : List System}
    (hfr : EqFacts FN PN T.sig) (h : natSplitStep T s t x d Γ = some Γs) :
    Complete FN PN ND T Γ Γs := by
  intro dg θ hM
  unfold natSplitStep at h
  split at h
  · rename_i hcond
    obtain ⟨hn,hb,hnorm,hst,hx,hd,hne,xs,xt,ds,dt⟩ := hcond
    obtain ⟨bt, it⟩ := normalTerm_sound hM hfr hnorm
    obtain ⟨u,v,hu,hv,he,eq⟩ := natSubtermDiff hfr hn (provesSubterm_sound hM hfr hst)
      (numeric_sound hM.sorts t hb) bt it
    cases h
    refine ⟨_, List.mem_singleton_self _, θ,
      { hM with holds := System.holds_addFormulas hM.holds ?_ }, rfl⟩
    intro g hg
    obtain rfl := List.mem_singleton.mp hg
    unfold natSplitFormula
    split
    all_goals simp only [GF.toFormula, qPrefix, List.foldr_cons, List.foldr_nil, Sat]
    · refine ⟨v, by simpa [hd,InDomain] using hv, ?_⟩
      simp only [GAtom.toFormula, bigAnd, List.map_cons, List.map_nil,
        List.foldr_cons, List.foldr_nil, Sat, Valuation.updMsg, Term.inst_app, Term.inst_var,
        ↓reduceIte, Term.inst_upd s ds, Term.inst_upd t dt, and_true]
      exact (eqE_bin _ he (.refl v)).trans eq.symm
    · refine ⟨u, by simpa [hx,InDomain] using hu, v, by simpa [hd,InDomain] using hv, ?_⟩
      simp only [GAtom.toFormula, bigAnd, List.map_cons, List.map_nil,
        List.foldr_cons, List.foldr_nil, Sat, Valuation.updMsg, Term.inst_app, Term.inst_var,
        hne, ↓reduceIte, Term.inst_upd s ds, Term.inst_upd t dt, Term.inst_upd s xs,
        Term.inst_upd t xt, and_true]
      exact ⟨he,eq.symm⟩
  · cases h

end Tamarin.Cert
