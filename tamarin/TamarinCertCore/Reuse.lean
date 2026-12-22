/-
  Restrictions and reused lemmas in the initial system.

  Tamarin starts a proof from the negated lemma together with the theory's restrictions and
  the lemmas marked `[reuse]` that come before it (the safety formulas among them in its
  store of lemmas, the others conjoined with the negated lemma). Every admitted normal
  dependency graph satisfies these formulas (`Valid`): a restriction because the graph's
  trace is admitted, a lemma proven before because its own certificate shows that no such
  graph violates it (`NoCounterexample`, without the normal-form hypothesis). So a
  certificate checked from the larger initial system still shows that no such graph
  violates the lemma, and the normal-form hypothesis is needed for the last lemma only.
-/
import TamarinCertCore.Check

namespace Tamarin.Cert

open Tamarin.Semantics

set_option linter.unusedSimpArgs false

/-- An initial system with several formulas. -/
def System.ofGFs (gs : List GF) : System := { formulas := gs }

variable {FN PN : Type} [PubConst PN] {ND : NDSpec}

/-! ## Modulo the axioms of AC and commutative symbols -/

variable (FN PN) in
/-- A guarded formula that every admitted normal dependency graph modulo the axioms for the
    deduction `ND` satisfies. Omitting `ND` means `NDSpec.std`. -/
def ValidMod (T : Theory) (e : GF) (ND : NDSpec := .std) : Prop :=
  ∀ dg : DGraph FN PN, dg.NormalMod ND T → T.Admits (dg.trace T.sig.equations) →
    ∀ θ : Valuation FN PN, θ.RespectsSorts T.sig → Sat T.sig (dg.trace T.sig.equations) θ e.toFormula

/-- The valid formulas of an initial system: the theory's restrictions and the lemmas
    proven before. -/
def validExtra (T : Theory) (Ls : List Lemma) (n : Nat := 100) : List GF :=
  T.restrictions.filterMap (convert n false) ++ Ls.filterMap (fun L => convert n false L.formula)

/-- **The formulas of `validExtra` hold on the admitted graphs of a class `N`** on which the
    negation of no lemma of `Ls` holds: a restriction because the graph's trace is admitted,
    a lemma because its negation does not hold. -/
theorem validExtra_sat {T : Theory} {Ls : List Lemma} {n : Nat} {N : DGraph FN PN → Prop}
    (hLs : ∀ L ∈ Ls, ∀ dg : DGraph FN PN, N dg → T.Admits (dg.trace T.sig.equations) →
      ∀ θ : Valuation FN PN, θ.RespectsSorts T.sig →
        ¬ Sat T.sig (dg.trace T.sig.equations) θ (.not L.formula))
    {e : GF} (he : e ∈ validExtra T Ls n) {dg : DGraph FN PN} (hdg : N dg)
    (hadm : T.Admits (dg.trace T.sig.equations)) {θ : Valuation FN PN}
    (hθ : θ.RespectsSorts T.sig) : Sat T.sig (dg.trace T.sig.equations) θ e.toFormula := by
  simp only [validExtra, List.mem_append, List.mem_filterMap] at he
  rcases he with ⟨ρ, hρ, hc⟩ | ⟨L, hL, hc⟩
  · have := convert_sat (sig := T.sig) (dg.trace T.sig.equations) n false ρ e hc θ
    simp only [Bool.false_eq_true, ↓reduceIte] at this
    exact this.2 (hadm ρ hρ θ hθ)
  · have := convert_sat (sig := T.sig) (dg.trace T.sig.equations) n false L.formula e hc θ
    simp only [Bool.false_eq_true, ↓reduceIte] at this
    exact this.2 (Classical.byContradiction fun h =>
      hLs L hL dg hdg hadm θ hθ (by simpa [Sat] using h))

/-- The restrictions and the lemmas whose negation has no counterexample modulo the axioms
    are valid modulo the axioms. -/
theorem validExtra_validMod {T : Theory} {Ls : List Lemma} {n : Nat}
    (hLs : ∀ L ∈ Ls, NoCounterexampleMod FN PN T (.not L.formula) ND) :
    ∀ e ∈ validExtra T Ls n, ValidMod FN PN T e ND :=
  fun _ he _ hdg hadm _ hθ => validExtra_sat hLs he hdg hadm hθ

/-- **The start of the chain, with valid formulas.** If the system made of a guarded formula
    `g` that follows from `ψ` and of valid formulas has no model, no admitted normal
    dependency graph modulo the axioms satisfies `ψ`. -/
theorem noCounterexampleMod_of_noModel_ofGFs {T : Theory} {ψ : Formula} {g : GF}
    {extra : List GF}
    (hfr : EqFacts FN PN T.sig) (hd : rulesDeclared ND T = true)
    (hg : ∀ (tr : Trace FN PN T.sig.equations) (θ : Valuation FN PN), Sat T.sig tr θ ψ → Sat T.sig tr θ g.toFormula)
    (hextra : ∀ e ∈ extra, ValidMod FN PN T e ND)
    (h : NoModel FN PN ND T (.ofGFs (g :: extra))) : NoCounterexampleMod FN PN T ψ ND := by
  intro dg hdg hadm θ hθ hsat
  obtain ⟨θ', ht, hθ', heq, hnf⟩ := hfr.normalVal hθ
  apply h dg θ'
  refine ⟨hdg, DGraph.built_of_declared hfr hd hdg.toIsDGMod, hadm, hθ', hnf, ?_⟩
  refine { nodes := ?_, edges := ?_, chains := ?_, less := ?_, formulas := ?_,
           disjs := fun D h => by simp [System.ofGFs] at h }
  · intro n h; simp [System.ofGFs] at h
  · intro e h; simp [System.ofGFs] at h
  · intro e h; simp [System.ofGFs] at h
  · intro p h; simp [System.ofGFs] at h
  intro g' hg'
  simp only [System.ofGFs, List.mem_cons] at hg'
  rcases hg' with rfl | hg'
  · exact hg _ _ ((Sat_congr _ _ θ θ' heq ht.symm).1 hsat)
  · exact hextra g' hg' dg hdg hadm _ hθ'

/-! ## Without AC and commutative symbols -/

variable (FN PN) in
/-- A guarded formula that every admitted normal dependency graph for the deduction `ND`
    satisfies. Omitting `ND` means `NDSpec.std`. -/
def Valid (T : Theory) (e : GF) (ND : NDSpec := .std) : Prop :=
  ∀ dg : DGraph FN PN, dg.Normal ND T → T.Admits (dg.trace T.sig.equations) →
    ∀ θ : Valuation FN PN, θ.RespectsSorts T.sig → Sat T.sig (dg.trace T.sig.equations) θ e.toFormula

theorem Valid.toMod {T : Theory} {e : GF} (h : NoAxioms T.sig) (hv : Valid FN PN T e ND) :
    ValidMod FN PN T e ND :=
  fun dg hdg => hv dg ((DGraph.normalMod_iff h dg).1 hdg)

/-- The restrictions and the lemmas whose negation has no counterexample are valid. -/
theorem validExtra_valid {T : Theory} {Ls : List Lemma} {n : Nat}
    (hLs : ∀ L ∈ Ls, NoCounterexample FN PN T (.not L.formula) ND) :
    ∀ e ∈ validExtra T Ls n, Valid FN PN T e ND :=
  fun _ he _ hdg hadm _ hθ => validExtra_sat hLs he hdg hadm hθ

end Tamarin.Cert
