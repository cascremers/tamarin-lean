/-
  The normal-form theorem for every signature satisfying `RewriteRoots`, given a realisation of the
  attacker's knowledge.

  `simInv_all`: after every number of steps of a valid execution there is a graph with the
  simulation invariant (induction on the steps, by the cases of `step_cases`), whose
  attacker's part has the realisation's invariant. After the last step the graph is normal
  and its positions with actions other than `KU` correspond to the book's trace, so
  restrictions and formulas without `KU` carry over (`Cert/NormalForm/Transfer.lean`).

  **Theorem** (`normalFormHypMod_of_realisation`): for a theory whose signature satisfies
  `RewriteRoots` and has the facts about its equational theory (`EqFacts`), whose
  rules are in the fragment (`Rule.inFragment`: no reserved fact names), with a complete set
  of variants of its rules (`VariantsComplete`) as the rules of the dependency graphs and a
  realisation of the attacker's knowledge (`Realisation`, `Cert/NormalForm/Realisation.lean`)
  for the theory with these rules, the normal-form hypothesis modulo the axioms holds for
  every formula without `KU`, given restrictions without `KU`. The fragment `GraphSig` gives
  a realisation (`GraphSig.realisation`, `Cert/NormalForm/Instance.lean`), hence
  `normalFormHypMod_holds` (`Cert/NormalForm/Main.lean`).
-/
import TamarinCertCore.NormalForm.StepProto

namespace Tamarin.Cert.NormalForm

open Tamarin.Semantics Tamarin.Cert

variable {FN PN : Type} [PubConst PN] [DecidableEq FN] [DecidableEq PN] {ND : NDSpec}

/-- **The simulation of an execution.** -/
theorem simInv_all {T : Theory} {R0 : List Semantics.Rule}
    (hfrag : R0.all (Rule.inFragment T.sig) = true)
    (hvc : VariantsComplete FN PN (T.withRules R0) T.rules)
    (hsig : RewriteRoots T.sig) {hE : EqFacts FN PN T.sig} (R : Realisation ND T hE)
    {ex : Semantics.Execution FN PN T.sig.equations}
    (hv : ex.Valid T.sig (R0 ++ messageDeductionRules T.sig)) :
    ∀ j, j ≤ ex.seq.length → ∃ dg pool avail P, SimInv ND T R.inv ex j dg pool avail P := by
  intro j
  induction j with
  | zero => intro _; exact ⟨_, _, _, _, simInv_zero R.inv_empty hv.1⟩
  | succ j ih =>
    intro hj
    obtain ⟨dg, pool, avail, P, hs⟩ := ih (by omega)
    obtain ⟨p, hp⟩ : ∃ p, ex.seq[j]? = some p := ⟨ex.seq[j], List.getElem?_eq_getElem (by omega)⟩
    obtain ⟨⟨hgi, _, _, _⟩, _⟩ := steps_at hv.2.1 hp
    rcases step_cases hgi with ⟨ru, hru, θ, hθ, hg⟩ | ⟨m, θ, _, hθ, hg⟩ |
        ⟨m, θ, _, hθ, hg⟩ | ⟨n, hg⟩ | ⟨ha, hlK, hrK⟩ | ⟨n, hg⟩
    · obtain ⟨dg', avail', P', h⟩ := simInv_proto hfrag hvc hE R.inv_other hv hs hp hru hθ hg
      exact ⟨_, _, _, _, h⟩
    · obtain ⟨dg', avail', h⟩ := simInv_out hE R.inv_other hv hs hp hθ hg
      exact ⟨_, _, _, _, h⟩
    · obtain ⟨dg', pool', avail', P', h⟩ := simInv_in hfrag R hv hs hp hθ hg
      exact ⟨_, _, _, _, h⟩
    · obtain ⟨pool', avail', h⟩ := simInv_freshK hsig hE hv hs hp hg
      exact ⟨_, _, _, _, h⟩
    · exact ⟨_, _, _, _, simInv_kstep hv hs hp ha hlK hrK⟩
    · obtain ⟨dg', avail', h⟩ := simInv_fresh hsig hE R.inv_other hv hs hp hg
      exact ⟨_, _, _, _, h⟩

/-- A normal dependency graph representing an admissible trace. Its timepoints may differ
    and it can have additional internal deduction actions. Every other action corresponds in
    both directions under the same increasing bijection of timepoints. -/
def Represents (T : Theory) (V : List Semantics.Rule) (ND : NDSpec)
    (tr : Trace FN PN T.sig.equations) (dg : DGraph FN PN) : Prop :=
  dg.NormalMod ND (T.withRules V) ∧ T.Admits (dg.trace T.sig.equations) ∧
  ∃ φ, Corr tr (dg.trace T.sig.equations) φ

variable (FN PN) in
/-- Each admissible trace has at least one normal representation. -/
def TraceCoverage (T : Theory) (V : List Semantics.Rule) (ND : NDSpec) : Prop :=
  ∀ tr : Trace FN PN T.sig.equations, T.IsAdmissibleTrace tr →
    ∃ dg, Represents T V ND tr dg

variable (FN PN) in
/-- An all-traces property with internal deduction annotations. For each admissible trace,
    a representation exists and the formula is true on every such representation. When
    the formula requires a `KU` witness, that action must occur in the graph. -/
def HoldsOnAnnotations (T : Theory) (V : List Semantics.Rule) (ND : NDSpec) (L : Lemma) : Prop :=
  L.traceQuantifier = .allTraces ∧ TraceCoverage FN PN T V ND ∧
    ∀ tr : Trace FN PN T.sig.equations, T.IsAdmissibleTrace tr →
      ∀ dg, Represents T V ND tr dg → Models T.sig (dg.trace T.sig.equations) L.formula

omit [DecidableEq FN] [DecidableEq PN] in
/-- The annotation semantics agrees with the book on formulas without `KU`. -/
theorem TraceCoverage.iff_holds {T : Theory} {V : List Semantics.Rule} {L : Lemma}
    (hc : TraceCoverage FN PN T V ND) (hL : L.traceQuantifier = .allTraces)
    (hf : noKU L.formula = true) :
    HoldsOnAnnotations FN PN T V ND L ↔ Holds FN PN T L := by
  simp only [Holds, hL]
  constructor
  · intro h tr ht
    obtain ⟨dg, hdg⟩ := hc tr ht
    obtain ⟨φ, hφ⟩ := hdg.2.2
    exact (models_corr hφ hf).2 (h.2.2 tr ht dg hdg)
  · intro h
    refine ⟨hL, hc, ?_⟩
    rintro tr ht dg ⟨_, _, φ, hφ⟩
    exact (models_corr hφ hf).1 (h tr ht)

/-- Simulate a trace independently of the formula to be checked. -/
theorem traceCoverage_of_realisation {T : Theory} {V : List Semantics.Rule}
    (hsig : RewriteRoots T.sig) (hE : EqFacts FN PN T.sig) (R : Realisation ND (T.withRules V) hE)
    (hfrag : T.rules.all (Rule.inFragment T.sig) = true) (hvc : VariantsComplete FN PN T V)
    (hres : ∀ ρ ∈ T.restrictions, noKU ρ = true) : TraceCoverage FN PN T V ND := by
  intro tr ⟨htr, hadm⟩
  obtain ⟨ex, hv, rfl⟩ := htr
  obtain ⟨dg, pool, avail, P, hs⟩ :=
    simInv_all (T := T.withRules V) (R0 := T.rules) hfrag hvc hsig R hv ex.seq.length
      (Nat.le_refl _)
  have htrlen : ex.trace.length = ex.seq.length := by simp [Execution.trace, traceOf]
  have hc : Corr ex.trace (dg.trace T.sig.equations) (pl (ratPairs P)) := by
    refine corr_of_pairs P hs.pairsInc ?_ hs.pairsDG ?_
    · intro k F hF hk hat
      exact hs.pairsBook k F hF hk.1 (by rw [← htrlen]; exact hk.2) hat
    · intro k k' hm F hF
      obtain ⟨h1, h2, h3, h4⟩ := hs.pairsBound _ hm
      have hidx : idx ex.trace k := ⟨h1, by rw [htrlen]; exact h2⟩
      have hidx' : idx (dg.trace T.sig.equations) k' := ⟨h3, by simpa [DGraph.trace] using h4⟩
      have := hs.pairsFacts k k' hm F hF
      exact ⟨fun h => ⟨hidx', this.1 h.2⟩, fun h => ⟨hidx, this.2 h.2⟩⟩
  exact ⟨dg, ⟨hs.ainv.normal, R.inv_cond dg pool hs.ainv hs.inv⟩, (admits_corr hc hres).1 hadm, _, hc⟩

omit [DecidableEq FN] [DecidableEq PN] in
theorem TraceCoverage.nf {T : Theory} {V : List Semantics.Rule} {ψ : Formula}
    (hc : TraceCoverage FN PN T V ND) (hψ : noKU ψ = true) :
    NormalFormHypMod FN PN T V ψ ND := by
  intro tr htr hadm ⟨θ, hθ, hsat⟩
  obtain ⟨dg, hn, ha, φ, hφ⟩ := hc tr ⟨htr, hadm⟩
  exact ⟨dg, hn, ha, mapTime φ θ, hθ, (sat_corr hφ ψ hψ θ).1 hsat⟩

/-- **The normal-form theorem modulo the axioms, given a realisation** ([CSF] Theorem 1,
    [Meier] Theorem 9, for every signature satisfying `RewriteRoots`): a counterexample in the
    semantics gives a dependency graph, normal modulo the axioms, over a complete set of
    variants `V`, that is a counterexample too, if the attacker's knowledge has a realisation
    `R` in the graphs of the theory with the rules `V`. -/
theorem normalFormHypMod_of_realisation {ND : NDSpec} {T : Theory} {V : List Semantics.Rule}
    (hsig : RewriteRoots T.sig) (hE : EqFacts FN PN T.sig) (R : Realisation ND (T.withRules V) hE)
    (hfrag : T.rules.all (Rule.inFragment T.sig) = true) (hvc : VariantsComplete FN PN T V)
    {ψ : Formula} (hψ : noKU ψ = true) (hres : ∀ ρ ∈ T.restrictions, noKU ρ = true) :
    NormalFormHypMod FN PN T V ψ ND :=
  (traceCoverage_of_realisation hsig hE R hfrag hvc hres).nf hψ

end Tamarin.Cert.NormalForm
