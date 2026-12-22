/-
  Evaluating atoms in formulas (Tamarin's `evalFormulaAtoms` with `simplifyGuarded`).

  Tamarin replaces the atoms of a formula whose truth the system decides by true or false
  and simplifies with its smart constructors, without going under quantifiers that bind
  variables. `evalGF` mirrors `simplifyGuardedOrReturn` exactly. The certificate gives the
  atoms with their values; the checker justifies each: true if the system entails it
  (`entails`), false if the system refutes it (`refutes`: an ordering against a path, a
  timepoint equality against a path, an equation that does not unify, an action that no
  action of its node unifies with). An equation is refuted by unification only between terms
  whose values are normal forms (`normalTerm`, `Cert/NodeSem.lean`). A node argument can
  witness a term modulo the axioms. A declared term may also combine subterms of such
  arguments under irreducible constructors.

  Unification is the checker's unifier (`Unifier`, `Cert/AC/Unify.lean`): an equation or an
  action is refuted when its answer is the empty list.
-/
import TamarinCertCore.NatSplit

namespace Tamarin.Cert

open Tamarin.Semantics

set_option linter.unusedSimpArgs false

/-- Tamarin's `simplifyGuardedOrReturn` for a valuation of atoms. -/
def evalGF (val : GAtom → Option Bool) : GF → GF
  | .ato a =>
    match val a with
    | some b => gtf b
    | none => .ato a
  | .disj gs => gdisj (gs.map (evalGF val))
  | .conj gs => gconj (gs.map (evalGF val))
  | .guarded q xs as b =>
    match q, xs with
    | .all, [] =>
      if as.any (fun a => val a == some false) then gtrue
      else gall [] (as.filter (fun a => val a == none)) (evalGF val b)
    | _, _ => .guarded q xs as b

variable {FN PN : Type} [PubConst PN] {ND : NDSpec}

section Sat

variable {sig : Signature} (tr : Trace FN PN sig.equations)

theorem sat_evalGF (θ : Valuation FN PN) (val : GAtom → Option Bool)
    (hval : ∀ a b, val a = some b → (Sat sig tr θ a.toFormula ↔ b = true)) :
    ∀ g, Sat sig tr θ (evalGF val g).toFormula ↔ Sat sig tr θ g.toFormula := by
  intro g
  induction g using GF.ind' with
  | hato a =>
    unfold evalGF
    split
    · rename_i b hb
      rw [sat_gtf]
      simp only [GF.toFormula]
      exact (hval a b hb).symm
    · rfl
  | hdisj gs ih =>
    simp only [evalGF, sat_gdisj, List.mem_map]
    rw [sat_disj]
    constructor
    · rintro ⟨_, ⟨g, hg, rfl⟩, hs⟩; exact ⟨g, hg, (ih g hg).1 hs⟩
    · rintro ⟨g, hg, hs⟩; exact ⟨_, ⟨g, hg, rfl⟩, (ih g hg).2 hs⟩
  | hconj gs ih =>
    simp only [evalGF, sat_gconj, List.forall_mem_map]
    rw [sat_conj]
    exact forall_congr' (fun g => imp_congr_right (fun hg => ih g hg))
  | hg q xs as b ih =>
    cases q with
    | ex => simp only [evalGF]
    | all =>
      cases xs with
      | cons x xs => simp only [evalGF]
      | nil =>
        have hdef : (GF.guarded .all [] as b).toFormula =
            .imp (guardsF as) b.toFormula := by
          simp [GF.toFormula, qPrefix, guardsF]
        simp only [evalGF]
        rw [hdef]
        split
        · rename_i hf
          obtain ⟨a, ha, hav⟩ := List.any_eq_true.1 hf
          have hav' : val a = some false := by simpa using hav
          have hna : ¬ Sat sig tr θ a.toFormula := by
            intro hs; have := (hval a false hav').1 hs; cases this
          simp only [sat_gtrue, true_iff]
          intro hg'
          exact absurd ((sat_guardsF tr θ as).1 hg' a ha) hna
        · rename_i hf
          rw [sat_gall]
          simp only [List.foldr_nil, Sat]
          rw [ih, sat_guardsF, sat_guardsF]
          have key : (∀ a ∈ as.filter (fun a => val a == none), Sat sig tr θ a.toFormula) ↔
              ∀ a ∈ as, Sat sig tr θ a.toFormula := by
            constructor
            · intro h a ha
              cases hv : val a with
              | none => exact h a (List.mem_filter.2 ⟨ha, by simp [hv]⟩)
              | some bv =>
                cases bv with
                | true => exact (hval a true hv).2 rfl
                | false =>
                  exact absurd (List.any_eq_true.2 ⟨a, ha, by simp [hv]⟩) hf
            · intro h a ha
              exact h a (List.mem_filter.1 ha).1
          rw [key]

end Sat

/-! ## Refuted atoms -/

/-- Two nodes of the system that are instances of different rules: they are not one node. -/
def diffRules (Γ : System) (i j : TimepointVar) : Bool :=
  match Γ.nodes.find? (·.id == i), Γ.nodes.find? (·.id == j) with
  | some a, some b => a.ref != b.ref
  | _, _ => false

/-- Two nodes of the system whose facts do not unify: they are not one node (Tamarin's
    `nonUnifiableNodes`). -/
def diffNodes (U : Unifier) (Γ : System) (i j : TimepointVar) : Bool :=
  match Γ.nodes.find? (·.id == i), Γ.nodes.find? (·.id == j) with
  | some a, some b => factsDisjoint U (nodeFact a) (nodeFact b)
  | _, _ => false

/-- An atom that no model of the system satisfies. -/
def refutes (U : Unifier) (T : Theory) (Γ : System) : GAtom → Bool
  | .less i j => i == j || (Γ.after j).contains i
  | .teq i j => (Γ.after i).contains j || (Γ.after j).contains i || diffRules Γ i j ||
      diffNodes U Γ i j
  | .subterm s t => excludesPart T Γ s t || excludesNumericPart T Γ s t ||
    (normalTerm T Γ s && normalTerm T Γ t && Counter.proves T Γ .ge s t)
  | .eq s t => normalTerm T Γ s && normalTerm T Γ t &&
      (factsDisjoint U ⟨"=", false, [s]⟩ ⟨"=", false, [t]⟩ ||
        Counter.proves T Γ .lt s t || Counter.proves T Γ .lt t s)
  | .action fa i => fa.args.all (normalTerm T Γ) &&
      match Γ.nodes.find? (·.id == i) with
      | some n => n.actions.all (fun b => factsDisjoint U b fa)
      | none => false

section Refutes

theorem refutes_sound {T : Theory} {Γ : System} {dg : DGraph FN PN} {θ : Valuation FN PN}
    {U : Unifier} (hM : Model ND T Γ dg θ) (hfr : EqFacts FN PN T.sig) (hU : U.Sound FN PN T.sig)
    {a : GAtom}
    (h : refutes U T Γ a = true) : ¬ Sat T.sig (dg.trace T.sig.equations) θ a.toFormula := by
  cases a with
  | less i j =>
    simp only [refutes, Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem] at h
    simp only [GAtom.toFormula, Sat]
    rcases h with rfl | h
    · exact Rat.lt_irrefl
    · intro hij
      exact Rat.lt_irrefl (rat_lt_trans hij (after_sound hM h))
  | teq i j =>
    simp only [refutes, Bool.or_eq_true, List.contains_iff_mem] at h
    simp only [GAtom.toFormula, Sat]
    intro hij
    rcases h with ((h | h) | h) | h
    · have := after_sound hM h; rw [hij] at this; exact Rat.lt_irrefl this
    · have := after_sound hM h; rw [hij] at this; exact Rat.lt_irrefl this
    · -- nodes of different rules at one time would be one node of the graph
      unfold diffRules at h
      split at h
      · rename_i a b ha hb
        have haid : a.id = i := by simpa using List.find?_some ha
        have hbid : b.id = j := by simpa using List.find?_some hb
        obtain ⟨k, hk, hgk⟩ := hM.holds.nodes a (List.mem_of_find?_eq_some ha)
        obtain ⟨l, hl, hgl⟩ := hM.holds.nodes b (List.mem_of_find?_eq_some hb)
        rw [haid] at hk
        rw [hbid] at hl
        have hkl : k = l := by
          simp only [AtNode] at hk hl
          have h2 : ((k + 1 : Nat) : Rat) = ((l + 1 : Nat) : Rat) := by rw [← hk, hij, hl]
          have := Rat.natCast_inj.1 h2
          omega
        subst hkl
        rw [hgk] at hgl
        have hinst := Option.some.inj hgl
        have hr : a.ref = b.ref := by simpa [Node.inst] using congrArg GInst.ref hinst
        simp [hr] at h
      · cases h
    · -- nodes whose facts do not unify, likewise
      unfold diffNodes at h
      split at h
      · rename_i a b ha hb
        have haid : a.id = i := by simpa using List.find?_some ha
        have hbid : b.id = j := by simpa using List.find?_some hb
        obtain ⟨k, hk, hgk⟩ := hM.holds.nodes a (List.mem_of_find?_eq_some ha)
        obtain ⟨l, hl, hgl⟩ := hM.holds.nodes b (List.mem_of_find?_eq_some hb)
        rw [haid] at hk
        rw [hbid] at hl
        have hkl : k = l := by
          simp only [AtNode] at hk hl
          have h2 : ((k + 1 : Nat) : Rat) = ((l + 1 : Nat) : Rat) := by rw [← hk, hij, hl]
          have := Rat.natCast_inj.1 h2
          omega
        subst hkl
        rw [hgk] at hgl
        have hinst := Option.some.inj hgl
        exact factsDisjoint_sound hM.sorts hU h (nodeFact_instC hinst)
      · cases h
  | subterm s t =>
    simp only [refutes, Bool.or_eq_true, Bool.and_eq_true, GAtom.toFormula, Sat] at h ⊢
    rcases h with (h | h) | ⟨⟨hs,ht⟩,hc⟩
    · exact excludesPart_sound hM hfr h
    · exact excludesNumericPart_sound hM hfr h
    exact fun hg => Counter.proves_sound hM hfr hc (Smaller.of_subterm hM hfr hg hs ht)
  | eq s t =>
    simp only [refutes, Bool.and_eq_true] at h
    obtain ⟨⟨hs, ht⟩, hd⟩ := h
    simp only [Bool.or_eq_true] at hd
    simp only [GAtom.toFormula, Sat]
    intro hst
    rcases hd with (hd | lt) | gt
    case eq.inr =>
      exact not_subterm_of_eq hfr hst.symm (Smaller.subterm hM hfr ht hs (Counter.proves_sound hM hfr gt))
    case eq.inl.inr =>
      exact not_subterm_of_eq hfr hst (Smaller.subterm hM hfr hs ht (Counter.proves_sound hM hfr lt))
    obtain ⟨hbs, his⟩ := normalTerm_sound hM hfr hs
    obtain ⟨hbt, hit⟩ := normalTerm_sound hM hfr ht
    have heq : cn (sigSyms T.sig) (s.inst θ.msg) = cn (sigSyms T.sig) (t.inst θ.msg) := by
      have := cn_eq_of_eqE (sigAxioms T.sig) (hfr.uniqueNF_eqs _ _ hbs hbt his hit
        ((eqE_cn_sig T.sig _).symm.trans (hst.trans (eqE_cn_sig T.sig _))))
      rwa [cn_idem (sigAxioms T.sig), cn_idem (sigAxioms T.sig)] at this
    have hfeq : (⟨"=", false, [s]⟩ : Semantics.Fact TheoryTerm).instC (sigSyms T.sig) θ.msg =
        (⟨"=", false, [t]⟩ : Semantics.Fact TheoryTerm).instC (sigSyms T.sig) θ.msg := by
      simp [Semantics.Fact.instC, heq]
    exact factsDisjoint_sound hM.sorts hU hd hfeq
  | action fa i =>
    simp only [refutes, Bool.and_eq_true, List.all_eq_true] at h
    obtain ⟨hirr, hn⟩ := h
    split at hn
    · rename_i n hfind
      have hnmem : n ∈ Γ.nodes := List.mem_of_find?_eq_some hfind
      have hnid : n.id = i := by simpa using List.find?_some hfind
      simp only [GAtom.toFormula]
      intro hsat
      obtain ⟨k, hk, ⟨h1, h2⟩, hat⟩ := hsat
      obtain ⟨l, hl', hgl⟩ := hM.holds.nodes n hnmem
      rw [hnid] at hl'
      have hkl : k = l + 1 := by
        simp only [AtNode] at hl'
        rw [hk] at hl'
        exact Rat.natCast_inj.1 hl'
      subst hkl
      simp only [Trace.at, DGraph.trace, Nat.add_sub_cancel, List.getElem?_map, hgl,
        Option.map_some, Option.getD_some, List.mem_map] at hat
      obtain ⟨a', ha', hcls⟩ := hat
      simp only [Node.inst, List.mem_map] at ha'
      obtain ⟨b, hb, rfl⟩ := ha'
      have hgmem : n.inst (sigSyms T.sig) θ.msg ∈ dg.nodes := List.mem_of_getElem? hgl
      have heq : b.instC (sigSyms T.sig) θ.msg = fa.instC (sigSyms T.sig) θ.msg := by
        refine instC_eq_of_cls_cn hfr ?_ ?_ hcls
        · intro m hm
          have hmem : b.instC (sigSyms T.sig) θ.msg ∈ (n.inst (sigSyms T.sig) θ.msg).premises ++
              (n.inst (sigSyms T.sig) θ.msg).actions ++ (n.inst (sigSyms T.sig) θ.msg).conclusions := by
            simp only [Node.inst, List.mem_append, List.mem_map]
            exact .inl (.inr ⟨b, hb, rfl⟩)
          exact ⟨hM.built _ hgmem _ hmem m hm, hM.normal.n1 _ hgmem _ hmem m hm⟩
        · intro t ht
          exact normalTerm_sound hM hfr (hirr t ht)
      exact factsDisjoint_sound hM.sorts hU (List.all_eq_true.1 hn b hb) heq
    · cases hn

end Refutes

/-! ## The step -/

/-- In addition to the store, arithmetic consequences and strict occurrences
    in normal terms can witness positive atoms during formula evaluation. -/
def confirms (T : Theory) (Γ : System) (a : GAtom) : Bool :=
  match a with
  | .subterm s t => provesSubterm T Γ s t
  | .eq s t => entails (sigSyms T.sig) Γ a || Counter.proves T Γ .eq s t
  | _ => entails (sigSyms T.sig) Γ a

theorem confirms_sound {T : Theory} {Γ : System} {dg : DGraph FN PN} {θ : Valuation FN PN}
    (hM : Model ND T Γ dg θ) (hfr : EqFacts FN PN T.sig) {a : GAtom}
    (h : confirms T Γ a = true) : Sat T.sig (dg.trace T.sig.equations) θ a.toFormula := by
  cases a with
  | subterm s t => exact provesSubterm_sound hM hfr h
  | eq s t =>
    rcases Bool.or_eq_true_iff.mp h with he | he
    · exact entails_sound hM he
    exact eqE_mono (acEquations_sub T.sig) (Counter.proves_sound hM hfr he)
  | _ => exact entails_sound hM h

/-- Evaluate atoms of a formula: the certificate gives the atoms and their values. -/
def evalStep (U : Unifier) (T : Theory) (g : GF) (vals : List (GAtom × Bool)) (Γ : System) :
    Option (List System) :=
  if g ∈ Γ.formulas ∧ (∀ p ∈ vals, (if p.2 then confirms T Γ p.1 else refutes U T Γ p.1) = true) then
    some [(Γ.eraseFormula g).addFormulas [evalGF (fun a => assoc a vals) g]]
  else none

theorem evalStep_complete {T : Theory} {g : GF}
    {vals : List (GAtom × Bool)} {Γ : System} {Γs : List System} {U : Unifier}
    (hfr : EqFacts FN PN T.sig) (hU : U.Sound FN PN T.sig)
    (h : evalStep U T g vals Γ = some Γs) : Complete FN PN ND T Γ Γs := by
  intro dg θ hM
  unfold evalStep at h
  split at h
  · rename_i hc
    obtain ⟨hg, hv⟩ := hc
    cases h
    have hval : ∀ a b, assoc a vals = some b →
        (Sat T.sig (dg.trace T.sig.equations) θ a.toFormula ↔ b = true) := by
      intro a b hab
      have hj := hv (a, b) (assoc_mem hab)
      cases b with
      | true =>
        simp only [↓reduceIte] at hj
        exact ⟨fun _ => rfl, fun _ => confirms_sound hM hfr hj⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hj
        exact ⟨fun hs => absurd hs (refutes_sound hM hfr hU hj), fun h => by cases h⟩
    refine ⟨_, List.mem_singleton_self _, θ,
      { hM with holds := System.holds_addFormulas (System.holds_eraseFormula hM.holds) ?_ }, rfl⟩
    intro g' hg'
    simp only [List.mem_singleton] at hg'
    subst hg'
    exact (sat_evalGF _ θ _ hval g).2 (hM.holds.formulas g hg)
  · cases h

end Tamarin.Cert
