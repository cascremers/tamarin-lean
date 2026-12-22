/-
  The parts of a message that the attacker has by construction only (Tamarin's `requiresKU` in
  `insertAction`).

  An action `KU(f(a, b)) @ i` for a symbol `f` of the deduction's constructor-only symbols
  (`NDSpec.ctorOnly`; for the standard fragment `ctorOnly`: the pairing symbol, the multiset union
  if it is public) requires `KU(t) @ vk` at an earlier node for each part `t`:
  the components `a` and `b` of a pair, and every union of some but not all elements of a
  union (modulo its axioms, `f(a, b)` is the union of that part with the rest; an element is
  the case of one). The node at `i` concludes
  `KU(f(a, b))` (`kuActsConcs`, checked), so that the normal form gives an earlier node that
  concludes `KU(t)` (`DGraph.NormalMod.kuCtor`), which carries the action `KU(t)`
  (`kuConcsActs`, checked).
-/
import TamarinCertCore.EvalAtoms
import TamarinCertCore.AC.Equal

namespace Tamarin.Cert

open Tamarin.Semantics

set_option linter.unusedSimpArgs false

/-- A formula `KU(f(a₁, …, aₙ)) @ i` with `f` a symbol of `co` (the deduction's
    constructor-only symbols, `NDSpec.ctorOnly`), and `t` a part of the application:
    for an AC symbol (the union, the product), the application is `f(a, b)` and `f(t, u)` is
    `f(a, b)` modulo the axioms for a term `u`
    (the union of the arguments of the nested applications of `f`, `Term.flatN`, that remain
    when those of `t` are taken away: `t` is an element, or a union of some of the elements,
    and others remain); otherwise `t` is one of the arguments `aₖ`. Terms are compared modulo
    the axioms (`Term.eqv`). -/
def isCtorKU (T : Theory) (Γ : System) (co : List FunctionSymbolName) (i : TimepointVar) (t : TheoryTerm) :
    GF → Bool
  | .ato (.action ⟨"KU", false, [.app f args]⟩ j) =>
    j == i && co.contains f && normalTerm T Γ (.app f args) &&
    (if f ∈ (sigSyms T.sig).ac then
      match args with
      | [a, b] =>
        match acComplement (sigSyms T.sig) f t (.app f [a, b]) with
        | some u => Term.eqv (sigSyms T.sig) (.app f [t, u]) (.app f [a, b])
        | none => false
      | _ => false
    else args.any (Term.eqv (sigSyms T.sig) t))
  | _ => false

/-- A part `t` of an application `f(a₁, …, aₙ)` of a symbol of `ctorOnly` with
    `KU(f(a₁, …, aₙ)) @ i`:
    `KU(t) @ vk` with `vk < i`, for a new `vk`. `ka` and `kc` are `kuActsConcs ND T` and
    `kuConcsActs ND T`, and `co` the constructor-only symbols of the deduction (`NDSpec.ctorOnly`),
    computed once per check. The step uses the condition `kuCtor` of normal graphs. -/
def pairKUStep (T : Theory) (co : List FunctionSymbolName) (ka kc : Bool) (i vk : TimepointVar)
    (t : TheoryTerm) (Γ : System) : Option (List System) :=
  if ka = true ∧ kc = true ∧ Γ.freshTime vk = true ∧
      (∃ g ∈ Γ.formulas, isCtorKU T Γ co i t g = true) then
    some [(Γ.addFormulas [.ato (.action (kuAct t) vk)]).addLess (vk, i)]
  else none

variable {FN PN : Type} [PubConst PN] {ND : NDSpec}

theorem instC_one {S : ACSyms} {ρ : Semantics.GSubst FN PN} {f : Semantics.Fact TheoryTerm} {n : String}
    {p : Bool} {m : Msg FN PN} (h : f.instC S ρ = ⟨n, p, [m]⟩) :
    ∃ u, f = ⟨n, p, [u]⟩ ∧ cn S (u.inst ρ) = m := by
  obtain ⟨fn, fp, args⟩ := f
  simp only [Semantics.Fact.instC, Semantics.Fact.mk.injEq] at h
  obtain ⟨rfl, rfl, hargs⟩ := h
  match args, hargs with
  | [u], hargs =>
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hargs
    exact ⟨u, rfl, hargs⟩

theorem pairKUStep_complete {T : Theory} {co : List FunctionSymbolName} {ka kc : Bool}
    {i vk : TimepointVar} {t : TheoryTerm} {Γ : System} {Γs : List System}
    (hfr : EqFacts FN PN T.sig) (hco : co = ND.ctorOnly T.sig) (hka : ka = kuActsConcs ND T)
    (hkc : kc = kuConcsActs ND T) (h : pairKUStep T co ka kc i vk t Γ = some Γs) :
    Complete FN PN ND T Γ Γs := by
  subst hco hka hkc
  intro dg θ hM
  have hax := sigAxioms T.sig
  unfold pairKUStep at h
  split at h
  · rename_i hc
    obtain ⟨hku, hkc, hvk, gp, hgp, hpart⟩ := hc
    rw [System.freshTime_iff] at hvk
    cases h
    -- the formula `KU(f(a, b)) @ i`
    unfold isCtorKU at hpart
    split at hpart
    · rename_i f args j
      simp only [Bool.and_eq_true, beq_iff_eq] at hpart
      obtain ⟨⟨⟨hji, hfc⟩, hirr⟩, hpart⟩ := hpart
      have hfc := List.contains_iff_mem.1 hfc
      rw [hji] at hgp
      have hsat : Sat T.sig (dg.trace T.sig.equations) θ (.action (kuAct (.app f args)) i) := by
        have := hM.holds.formulas _ hgp
        simpa [GF.toFormula, GAtom.toFormula, kuAct] using this
      obtain ⟨k, g, hk, hg, ri, r, hri, ρ, hρ, hgr, ai, a', hai, haeq⟩ :=
        action_witness hM hfr (by simpa [kuAct] using hirr) hsat
      have hrmem : r ∈ dgRules ND T := List.mem_of_getElem? hri
      have hamem : a' ∈ r.rule.actions := List.mem_of_getElem? hai
      simp only [kuAct, Semantics.Fact.instC, List.map_cons, List.map_nil] at haeq
      obtain ⟨u, rfl, hu⟩ := instC_one haeq
      simp only [Term.inst_app] at hu
      -- the node at `i` concludes `KU` of the application
      have hcc := List.all_eq_true.1 (List.all_eq_true.1 hku r hrmem) _ hamem
      simp only [bne_self_eq_false, Bool.false_or, beq_iff_eq] at hcc
      have hconcs : g.conclusions = [⟨"KU", true, [cn (sigSyms T.sig) (u.inst ρ)]⟩] := by
        rw [hgr]; simp [NRule.instC, hcc, kuFact, Semantics.Fact.instC]
      rw [hu] at hconcs
      have hkuc : dg.kuConc k (cn (sigSyms T.sig) (.app f (args.map (·.inst θ.msg)))) :=
        ⟨g, hg, hconcs⟩
      have he0 : Semantics.EqE T.sig.acEquations
          (cn (sigSyms T.sig) (.app f (args.map (·.inst θ.msg))))
          (Semantics.Term.app f (args.map (·.inst θ.msg)) : Msg FN PN) :=
        .symm (eqE_cn hax _)
      -- an earlier node concludes `KU(t)` (`kuCtor`)
      have hearly : ∃ k', k' < k ∧ dg.kuConc k' (cn (sigSyms T.sig) (t.inst θ.msg)) := by
        by_cases hfa : f ∈ (sigSyms T.sig).ac
        · rw [ite_eq_left hfa] at hpart
          match args, hpart, hkuc, he0 with
          | [a, b], hpart, hkuc, he0 =>
            cases hr : acComplement (sigSyms T.sig) f t (.app f [a, b]) with
            | none => simp only [hr] at hpart; cases hpart
            | some u =>
              simp only [hr] at hpart
              have e1 := Term.eqv_sound hax θ.msg hpart
              simp only [Term.inst_app, List.map_cons, List.map_nil] at e1 he0
              exact (hM.normal.kuCtor k _ hkuc f hfc _ (he0.trans e1.symm)).2 _
                (List.mem_cons_self ..)
        · rw [ite_eq_right hfa] at hpart
          obtain ⟨a, ha, hta⟩ := List.any_eq_true.1 hpart
          obtain ⟨k1, hlt1, hk1⟩ :=
            (hM.normal.kuCtor k _ hkuc f hfc _ he0).2 _ (List.mem_map_of_mem ha)
          exact ⟨k1, hlt1, by rwa [cn_eq_of_eqE hax (Term.eqv_sound hax θ.msg hta)]⟩
      obtain ⟨k', hlt, g', hg', hc'⟩ := hearly
      -- which carries the action `KU(t)`
      obtain ⟨r', hr', ρ', _, hgr'⟩ := hM.normal.inst g' (List.mem_of_getElem? hg')
      have hmem : (⟨"KU", true, [cn (sigSyms T.sig) (t.inst θ.msg)]⟩ : SFact FN PN) ∈
          r'.rule.conclusions.map (·.instC (sigSyms T.sig) ρ') := by
        have : (r'.instC (sigSyms T.sig) ρ').conclusions =
            [⟨"KU", true, [cn (sigSyms T.sig) (t.inst θ.msg)]⟩] := hgr' ▸ hc'
        simp only [NRule.instC] at this
        rw [this]; simp
      obtain ⟨c, hcmem, hce⟩ := List.mem_map.1 hmem
      obtain ⟨w, rfl, hw⟩ := instC_one hce
      have hcr := List.all_eq_true.1 (List.all_eq_true.1 hkc r' hr') _ hcmem
      simp only [bne_self_eq_false, Bool.false_or] at hcr
      have hact : kuAct w ∈ r'.rule.actions := List.contains_iff_mem.1 hcr
      let θ' : Valuation FN PN := θ.updTime vk ((k' + 1 : Nat) : Rat)
      have hvk' : AtNode θ' vk k' := by
        show (if vk = vk then ((k' + 1 : Nat) : Rat) else θ.time vk) = _
        simp
      have hiΓ : i ∈ Γ.varsT := System.mem_varsT_formula hgp (by
        simp [GF.toFormula, GAtom.toFormula, Formula.freeT])
      have hik : θ'.time i = θ.time i := by
        show (if i = vk then ((k' + 1 : Nat) : Rat) else θ.time i) = _
        simp only [show ¬ i = vk from fun e => hvk (e ▸ hiΓ), ↓reduceIte]
      have hold : Γ.Holds dg T.sig θ' :=
        System.holds_congr (θ := θ) (θ' := θ') (fun _ _ => rfl) (fun t' ht' => by
          show θ.time t' = (if t' = vk then ((k' + 1 : Nat) : Rat) else θ.time t')
          simp only [show ¬ t' = vk from fun e => hvk (e ▸ ht'), ↓reduceIte]) hM.holds
      have hsat' : Sat T.sig (dg.trace T.sig.equations) θ' (.action (kuAct t) vk) := by
        refine sat_action_of_node hvk' hg' ?_
        rw [hgr']
        simp only [NRule.instC, List.mem_map]
        refine ⟨kuAct w, hact, ?_⟩
        simp only [kuAct, Semantics.Fact.instC, List.map_cons, List.map_nil, hw]
        rfl
      refine ⟨_, List.mem_singleton_self _, θ', ⟨hM.normal, hM.built, hM.admits, hM.sorts, hM.nf, ?_⟩,
        System.iface_val_updTime hvk _⟩
      refine System.holds_addLess (System.holds_addFormulas hold ?_) ?_
      · intro g'' hg''
        simp only [List.mem_singleton] at hg''
        subst hg''
        simpa [GF.toFormula, GAtom.toFormula] using hsat'
      · show θ'.time vk < θ'.time i
        rw [hik]
        simp only [AtNode] at hk hvk'
        rw [hvk', hk]
        exact Rat.natCast_lt_natCast.2 (by omega)
    · cases hpart
  · cases h

end Tamarin.Cert
