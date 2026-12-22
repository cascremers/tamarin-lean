import TamarinCertCore.Evidence
import TamarinShared.NoTrace

/-! A name consumed by a rule with no conclusions cannot reach a different event.
    Check this directly on normal dependency graphs, including a subterm under a
    context of constructors. This does not extend guarded conversion with a new atom. -/

namespace Tamarin.Cert.FreshSubterm

open Tamarin.Semantics Tamarin.Cert.Algebra

variable {FN PN : Type} [PubConst PN] {ND : NDSpec} {T : Theory} {dg : DGraph FN PN}
  {θ : Valuation FN PN}

/-- Any other node mentioning the name would require an edge out of the consumer. -/
private theorem onlyConsumer (hdg : dg.IsDGMod ND T) (hwf : freshWF ND T = true)
    {n : FN} {kc vc : Nat} {gc : GInst FN PN}
    (hgc : dg.nodes[kc]? = some gc) (hempty : gc.conclusions = [])
    (hp : dg.prem (kc, vc) = some ⟨"Fr", false, [.fresh n]⟩) :
    ∀ k g, dg.nodes[k]? = some g → g.ref ≠ .fresh → g.occ n → k = kc := by
  obtain ⟨kf, gf, hgf, hgfr, hgfc, edge⟩ := fresh_source hdg hwf hp
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro g hg href hocc
    rcases fresh_occ_source hdg hwf hgf hgfr hgfc edge k g hg href hocc with he |
      ⟨j, u, v, g', h, hlt, hg', ref', occ'⟩
    · exact he
    have hj := ih j hlt g' hg' ref' occ'
    obtain ⟨_, f, hf, _⟩ := hdg.dg1 _ h
    simp [DGraph.conc, hj, hgc, hempty] at hf

/-- If the semantic subterm is fresh, it must occur syntactically in the
    normalized value. Reordering by the AC axioms preserves fresh names. -/
private theorem occurs {sig : Signature} (e : EqFacts FN PN sig)
    {a b : Msg FN PN} (ha : a.Built sig) (hb : b.Built sig)
    (ia : IrreducibleMod sig.acEquations sig.rewriteRules a)
    (ib : IrreducibleMod sig.acEquations sig.rewriteRules b)
    {n : FN} (hn : cn (sigSyms sig) a = .fresh n) (hs : Subterm sig a b) :
    (Term.fresh n).Sub b := by
  obtain ⟨s, t, ⟨hs, ea, ns⟩, ⟨ht, eb, nt⟩, u, v, eu, ev, hsub⟩ := hs
  have hu : cn (sigSyms sig) u = .fresh n :=
    (cn_eq_of_eqE (sigAxioms sig) (eu.trans
      (e.uniqueNF_eqs _ _ ha hs ia (irr_of_normal ns) ea).symm)).trans hn
  have hv : cn (sigSyms sig) v = cn (sigSyms sig) b :=
    cn_eq_of_eqE (sigAxioms sig) (ev.trans (e.uniqueNF_eqs _ _ hb ht ib (irr_of_normal nt) eb).symm)
  have hu' : (Term.fresh n).Sub u := (sub_fresh_cn (sigSyms sig) _).mp (by rw [hu]; exact .refl _)
  apply (sub_fresh_cn (sigSyms sig) _).mp
  rw [← hv]
  apply (sub_fresh_cn (sigSyms sig) _).mpr
  clear hu hv eu ev
  revert hu'
  induction hsub with
  | arg hu => exact fun h => .arg _ hu h
  | trans _ _ ih1 ih2 => exact fun h => ih2 (ih1 h)

/-- Every producer of the first action consumes that fresh argument, emits
    no conclusions, and cannot itself carry the second action. -/
def isolated (a b : String) (r : NRule) : Bool :=
  r.rule.actions.all fun f =>
    if f.name == a then
      match f.args with
      | [.var n] => n.sort == .fresh && r.rule.premises.contains (frFact (.var n)) &&
        r.rule.conclusions.isEmpty && r.rule.actions.all (·.name != b)
      | _ => false
    else true

private theorem fromAction {A : String} {y : Var} {i : TimepointVar}
    (h : Model ND T {} dg θ) (e : EqFacts FN PN T.sig)
    (hy : termOk T.sig (.var y) = true)
    (act : Sat T.sig (dg.trace T.sig.equations) θ (.action ⟨A, false, [.var y]⟩ i)) :
    ∃ (k : Nat) (g : GInst FN PN), dg.nodes[k]? = some g ∧
    ∃ r ∈ dgRules ND T, ∃ ρ : Semantics.GSubst FN PN, ρ.RespectsSorts T.sig ∧
      g = r.instC (sigSyms T.sig) ρ ∧ ∃ a ∈ r.rule.actions, a.name = A ∧
      (a.instC (sigSyms T.sig) ρ).args = [cn (sigSyms T.sig) (θ.msg y)] := by
  obtain ⟨k, g, _, hg, ri, r, hr, ρ, hρ, hgr, ai, a, ha, he⟩ :=
    action_witness h e (fa := ⟨A, false, [.var y]⟩) (i := i)
      (by intro t ht; obtain rfl := List.mem_singleton.mp ht; exact normalTerm_of_termOk hy) act
  refine ⟨k, g, hg, r, List.mem_of_getElem? hr, ρ, hρ, hgr, a, List.mem_of_getElem? ha, ?_, ?_⟩
  · exact congrArg Semantics.Fact.name he
  · exact congrArg Semantics.Fact.args he

private theorem exclude {A B : String} {y x : Var} {i j : TimepointVar} {t : TheoryTerm}
    (h : Model ND T {} dg θ) (e : EqFacts FN PN T.sig) (wf : freshWF ND T = true)
    (iso : (dgRules ND T).all (isolated A B) = true) (ok : termOk T.sig t = true)
    (hy : termOk T.sig (.var y) = true) (hx : termOk T.sig (.var x) = true)
    (vars : t.vars.all (· == x) = true)
    (act₁ : Sat T.sig (dg.trace T.sig.equations) θ (.action ⟨A, false, [.var y]⟩ i))
    (act₂ : Sat T.sig (dg.trace T.sig.equations) θ (.action ⟨B, false, [.var x]⟩ j))
    (sub : Sat T.sig (dg.trace T.sig.equations) θ (.subterm (.var y) t)) : False := by
  obtain ⟨k, g, hg, r, hr, ρ, hρ, hgr, a, ha, hA, he⟩ := fromAction h e hy act₁
  have hp := List.all_eq_true.mp (List.all_eq_true.mp iso r hr) a ha
  simp only [hA, beq_self_eq_true, ↓reduceIte] at hp
  split at hp
  · rename_i v hv
    simp only [Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem,
      List.isEmpty_iff, List.all_eq_true, bne_iff_ne] at hp
    obtain ⟨⟨⟨hs, hfr⟩, hc⟩, hb⟩ := hp
    have dom := indomain_of_gsubst hρ v
    rw [hs] at dom
    obtain ⟨n, hn⟩ := dom
    have hf : cn (sigSyms T.sig) (θ.msg y) = .fresh n := by
      simpa [Semantics.Fact.instC, hv, Term.inst_var, hn] using he.symm
    obtain ⟨vc, hvc⟩ := index_of_mem hfr
    have hpr : dg.prem (k, vc) = some ⟨"Fr", false, [.fresh n]⟩ := by
      simp [DGraph.prem, hg, hgr, NRule.instC, List.getElem?_map, hvc, frFact,
        Semantics.Fact.instC, Term.inst_var, hn]
    have hocc : (Term.fresh n).Sub (t.inst θ.msg) :=
      occurs e (e.declaredBuilt θ.msg h.sorts (.var y) (termOk_decl hy))
        (e.declaredBuilt θ.msg h.sorts t (termOk_decl ok))
        (h.nf y) (e.instNormal θ.msg h.nf t (termOk_irr ok)) hf sub
    obtain ⟨z, hz, hz'⟩ := sub_fresh_inst t hocc
    obtain rfl := eq_of_beq (List.all_eq_true.mp vars z hz)
    obtain ⟨l, g', hg', r', hr', ρ', _, hgr', b, hb', hB, he'⟩ := fromAction h e hx act₂
    have hnf : g'.ref ≠ .fresh := by
      intro eq
      have hr'f : r'.ref = .fresh := by rw [hgr'] at eq; exact eq
      have hf' := List.all_eq_true.mp wf r' hr'
      simp only [hr'f, ↓reduceIte, isFreshShape, Bool.and_eq_true] at hf'
      simp [List.isEmpty_iff.mp hf'.1.2] at hb'
    have hocc' : g'.occ n := by
      refine ⟨b.instC (sigSyms T.sig) ρ', ?_, _, ?_, (sub_fresh_cn (sigSyms T.sig) _).mpr hz'⟩
      · rw [hgr']; simp only [NRule.instC, List.mem_append, List.mem_map]
        exact .inl (.inr ⟨b, hb', rfl⟩)
      · rw [he']; exact .head _
    have heq := onlyConsumer h.normal.toIsDGMod wf hg
      (by simp [hgr, NRule.instC, hc]) hpr l g' hg' hnf hocc'
    subst l
    have same := Option.some.inj (hg.symm.trans hg')
    rw [hgr, hgr'] at same
    have mem : b.instC (sigSyms T.sig) ρ' ∈ (r.instC (sigSyms T.sig) ρ).actions :=
      by rw [same]; exact List.mem_map_of_mem hb'
    obtain ⟨c, hc, eq⟩ := List.mem_map.mp mem
    exact hb c hc ((congrArg Semantics.Fact.name eq).trans hB)
  · contradiction

def blocked (ND : NDSpec) (T : Theory) : Formula → Formula → Formula → Bool
  | .action ⟨A, false, [.var y]⟩ _, .action ⟨B, false, [.var x]⟩ _, .subterm (.var z) t =>
    y == z && termOk T.sig (.var y) && termOk T.sig (.var x) && termOk T.sig t &&
      t.vars.all (· == x) && (dgRules ND T).all (isolated A B)
  | _, _, _ => false

private theorem blocked_false (e : EqFacts FN PN T.sig) (wf : freshWF ND T = true)
    (hd : rulesDeclared ND T = true) (hn : dg.NormalMod ND T)
    (ha : T.Admits (dg.trace T.sig.equations)) (hθ : θ.RespectsSorts T.sig)
    {a b c : Formula} (h : blocked ND T a b c = true)
    (act₁ : Sat T.sig (dg.trace T.sig.equations) θ a)
    (act₂ : Sat T.sig (dg.trace T.sig.equations) θ b)
    (sub : Sat T.sig (dg.trace T.sig.equations) θ c) : False := by
  obtain ⟨θ', ht, hsort, he, hnf⟩ := e.normalVal hθ
  have hM : Model ND T {} dg θ' := ⟨hn, DGraph.built_of_declared e hd hn.toIsDGMod,
    ha, hsort, hnf, by constructor <;> simp⟩
  have move := fun φ => (Sat_congr (sig := T.sig) (dg.trace T.sig.equations) φ θ θ' he ht.symm).mp
  unfold blocked at h
  split at h
  · simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨⟨rfl, hy⟩, hx⟩, ok⟩, vars⟩, iso⟩ := h
    exact exclude hM e wf iso ok hy hx vars (move _ act₁) (move _ act₂) (move _ sub)
  · contradiction

/-- Accept universal secrecy and the negation of the corresponding existential.
    The list of quantified variables is unrestricted. -/
def closed (ND : NDSpec) (T : Theory) : Bool → Formula → Bool
  | true, .all _ f => closed ND T true f
  | false, .ex _ f => closed ND T false f
  | true, .not f => closed ND T false f
  | true, .imp (.and a b) (.not c) => blocked ND T a b c
  | false, .and a (.and b c) => blocked ND T a b c
  | _, _ => false

omit [PubConst PN] in
private theorem upd {x : Var} {u : Msg FN PN} (hθ : θ.RespectsSorts T.sig)
    (hu : InDomain T.sig x.sort u) : (θ.updMsg x u).RespectsSorts T.sig := by
  intro z
  by_cases h : z = x
  · subst z; simpa [Valuation.updMsg] using hu
  · simpa [Valuation.updMsg, h] using hθ z

private theorem sound (e : EqFacts FN PN T.sig) (wf : freshWF ND T = true)
    (hd : rulesDeclared ND T = true) (hn : dg.NormalMod ND T)
    (ha : T.Admits (dg.trace T.sig.equations)) :
    ∀ p f, closed ND T p f = true → ∀ θ : Valuation FN PN, θ.RespectsSorts T.sig →
      if p then Sat T.sig (dg.trace T.sig.equations) θ f
      else ¬ Sat T.sig (dg.trace T.sig.equations) θ f := by
  intro p f
  fun_induction closed ND T p f with
  | case1 x f ih =>
    intro h θ hθ
    cases x with
    | msg x => intro u hu; exact ih h _ (upd hθ hu)
    | time i => intro q; exact ih h (θ.updTime i q) hθ
  | case2 x f ih =>
    intro h θ hθ bad
    cases x with
    | msg x =>
      obtain ⟨u, hu, sat⟩ := bad
      exact ih h _ (upd hθ hu) sat
    | time i =>
      obtain ⟨q, sat⟩ := bad
      exact ih h (θ.updTime i q) hθ sat
  | case3 f ih => exact ih
  | case4 =>
    intro h θ hθ hab hc
    exact blocked_false e wf hd hn ha hθ h hab.1 hab.2 hc
  | case5 =>
    intro h θ hθ hab
    exact blocked_false e wf hd hn ha hθ h hab.1 hab.2.1 hab.2.2
  | case6 => intro h; contradiction

def check (ND : NDSpec) (T : Theory) (L : Lemma) : Bool :=
  freshWF ND T && rulesDeclared ND T && closed ND T true L.formula

theorem holds [DecidableEq FN] [DecidableEq PN] {V : List Semantics.Rule} {U : Unifier} {L : Lemma}
    (E : Evidence FN PN T V U ND) (q : L.traceQuantifier = .allTraces)
    (hk : Tamarin.Cert.NormalForm.noKU L.formula = true) (hc : check ND (T.withRules V) L = true) : Holds FN PN T L := by
  simp only [check, Bool.and_eq_true] at hc
  apply E.holds q hk
  intro dg hn ha θ hθ counter
  exact counter (sound (T := T.withRules V) E.eqFacts hc.1.1 hc.1.2 hn ha true L.formula hc.2 θ hθ)

open NormalForm in
/-- Direct proof when every rule is its own variant. -/
def checkDirect (T : Theory) (L : Lemma) : Bool :=
  certFragment T && trivialVariants T && pairingOk T.sig && groundRhsOk T.sig &&
    equationsCheckC T.sig.rules && noKU L.formula && check .std T L

theorem direct {L : Lemma} (q : L.traceQuantifier = .allTraces)
    (hc : checkDirect T L = true) : Holds FV PV T L := by
  simp only [checkDirect, Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨⟨frag, triv⟩, pair⟩, ground⟩, conf⟩, hk⟩, hc⟩ := hc
  have E : Evidence FV PV T T.rules synUnifier :=
    Evidence.of_fragment frag ((SigCert.of_theory frag).toB.variantsComplete_of_trivial triv)
      pair ground conf (fun _ _ h => String.toByteArray_inj.1 h)
  exact holds E q hk hc

end Tamarin.Cert.FreshSubterm
