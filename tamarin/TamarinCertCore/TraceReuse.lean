import TamarinCertCore.Evidence
import TamarinCertCore.TraceResult

/-! # Reusing trace results in a graph proof

A trace theorem can supply a premise on each representation of the trace.
This is weaker than the validity on arbitrary normal graphs required by
source derivations, so the checker here starts with an empty table. -/

namespace Tamarin.Cert.Algebra
open Tamarin.Semantics Tamarin.Cert Tamarin.Cert.NormalForm

/-- A proof without a source table can use previously certified trace
    statements on the graph representing the trace under consideration.
    No claim about graphs outside that representation is required. -/
theorem Evidence.holds_of_trace_reuse {FN PN : Type} [PubConst PN] [DecidableEq FN] [DecidableEq PN]
    {T : Theory} {V : List Semantics.Rule} {U : Unifier} {ND : NDSpec}
    (E : Evidence FN PN T V U ND) {L : Lemma} {n : Nat} {g : GF} {Ls : List Lemma}
    (hq : L.traceQuantifier = .allTraces) (hku : noKU L.formula = true)
    (hconv : convert n true L.formula = some g)
    (hs : ∀ l ∈ Ls, HoldsOnAnnotations FN PN T V ND l)
    (t : Cert)
    (hc : checkS U (T.withRules V) [] [] t
      (.ofGFs (g :: validExtra (T.withRules V) Ls)) ND = true) :
    Holds FN PN T L := by
  simp only [checkS, Bool.and_eq_true, buildTable] at hc
  obtain ⟨hd, hc⟩ := hc
  have hn : NoModel FN PN ND (T.withRules V)
      (.ofGFs (g :: validExtra (T.withRules V) Ls)) :=
    checkWith_sound (Step.applyU U (T.withRules V) (Tabs.of ND (T.withRules V)) []) _
      (Step.complete E.eqFacts E.sound (fun _ h => nomatch h)) (fun c => nomatch c) t _ hc
  simp only [Holds, hq]
  intro tr ht
  obtain ⟨dg, hr⟩ := E.coverage tr ht
  obtain ⟨φ, corr⟩ := hr.2.2
  apply (models_corr corr hku).2
  intro θ hθ
  apply Classical.byContradiction
  intro hf
  obtain ⟨θ', ht', hθ', heq, hnf⟩ := E.eqFacts.normalVal hθ
  apply hn dg θ'
  apply Model.ofFormulas hr.1 (DGraph.built_of_declared (T := T.withRules V) E.eqFacts hd hr.1.toIsDGMod) hr.2.1 hθ' hnf
  intro a ha
  simp only [List.mem_cons] at ha
  rcases ha with rfl | ha
  · have hc := convert_sat (sig := T.sig) (dg.trace T.sig.equations) n true L.formula a hconv θ'
    simp only [↓reduceIte] at hc
    exact hc.2 fun h => hf ((Sat_congr _ _ θ θ' heq ht'.symm).2 h)
  · apply validExtra_sat (T := T.withRules V) (N := Represents T V ND tr) _ ha hr hr.2.1 hθ'
    intro l hl d hrep _ η hη hneg
    exact hneg ((hs l hl).2.2 tr ht d hrep η hη)

end Tamarin.Cert.Algebra

namespace Tamarin.Cert
open Tamarin.Semantics Tamarin.Cert.NormalForm

/-- Transport an ordinary universal result to every representing graph.
    The quantifier premise excludes certified existential witnesses. -/
theorem TraceResult.onRepresentations {T : Theory} {V : List Semantics.Rule} {ND : NDSpec}
    {L : Lemma} (r : TraceResult T L .certified) (hq : L.traceQuantifier = .allTraces)
    (hc : TraceCoverage FV PV T V ND) :
    HoldsOnAnnotations FV PV T V ND L := by
  have hku : noKU L.formula = true :=
    List.all_eq_true.mpr fun _ ha => bne_iff_ne.mpr (r.external ha).1
  exact (hc.iff_holds hq hku).2 r.proof

end Tamarin.Cert
