import TamarinCertCore.AutoSources
import TamarinCertCore.Redundant

/-! # Annotated statements with source labels

With `--auto-sources` Tamarin adds actions (`AUTO_IN_…`, `AUTO_OUT_…`) to the rules and
generates the sources lemma `AUTO_typing` about them. No rule of the input has these
actions, so the lemma states nothing on the input's traces or on their representations.
It is a statement on the representations with the labels added. -/

namespace Tamarin.Cert.NormalForm

open Tamarin.Semantics Tamarin.Cert

variable {FN PN : Type} [PubConst PN] {T : Theory} {V W : List Semantics.Rule} {ND : NDSpec}

variable (FN PN) in
/-- An all-traces property of the representations with source labels. `W` gives the
    variants `V` further actions (`AutoSources.Labels`, `sourceLabelsOk`). Each admissible
    trace has a representation over `V`, each representation has a normal labelling over
    `W`, and the formula is true on every such labelling. As in
    `HoldsOnRestrictedAnnotations`, the trace satisfies the ordinary restrictions and the
    representation all of them. -/
def HoldsOnLabelledAnnotations (T : Theory) (V W : List Semantics.Rule) (ND : NDSpec)
    (L : Lemma) : Prop :=
  L.traceQuantifier = .allTraces ∧ TraceCoverage FN PN T.bookRestrictions V ND ∧
    ∀ tr : Trace FN PN T.sig.equations, T.bookRestrictions.IsAdmissibleTrace tr →
      ∀ dg₀, Represents T V ND tr dg₀ →
        (∃ dg, AutoSources.Labels (AutoSources.used ND T V) dg₀ dg ∧
          dg.NormalMod ND (T.withRules W)) ∧
        ∀ dg, AutoSources.Labels (AutoSources.used ND T V) dg₀ dg →
          dg.NormalMod ND (T.withRules W) → Models T.sig (dg.trace T.sig.equations) L.formula

/-- Redundant restrictions on internal actions keep the coverage of the ordinary ones. -/
theorem TraceCoverage.book (hc : TraceCoverage FN PN T V ND) (hs : T.redundantKU) :
    TraceCoverage FN PN T.bookRestrictions V ND := by
  intro tr ht
  obtain ⟨dg, ⟨⟨⟨a, b, c, d, e, f⟩, g, h, i, j, k, l⟩, m⟩, ha, hφ⟩ :=
    hc tr ((redundant_admissible_iff hs).mpr ht)
  exact ⟨dg, ⟨⟨⟨a, b, c, d, e, f⟩, g, h, i, j, k, l⟩, m⟩,
    fun ρ hρ => ha ρ (List.mem_filter.mp hρ).1, hφ⟩

/-- The checked proof of a lemma on the labelled rules, as a statement on the labelled
    representations of the admissible traces. -/
theorem labelled_of_noCounterexample {L : Lemma} (hL : L.traceQuantifier = .allTraces)
    (hc : TraceCoverage FN PN T.bookRestrictions V ND)
    (hw : sourceLabelsOk ND T V W = true)
    (hno : NoCounterexampleMod FN PN (T.withRules W) (.not L.formula) ND)
    (hs : ND = .std ∨ ND = .dh := by first | exact .inl rfl | exact .inr rfl) :
    HoldsOnLabelledAnnotations FN PN T V W ND L := by
  have hr : ∀ ρ ∈ T.restrictions, ∀ a ∈ ρ.actions, a.name ∈ AutoSources.used ND T V :=
    fun ρ hρ a ha => List.mem_map.mpr
      ⟨a, List.mem_append_right _ (List.mem_flatMap.mpr ⟨ρ, hρ, ha⟩), rfl⟩
  refine ⟨hL, hc, fun tr _ dg₀ ⟨hn, ha, _⟩ => ⟨?_, ?_⟩⟩
  · obtain ⟨dg, hl, hd, _⟩ := AutoSources.labelled hw hs hr hn ha
    exact ⟨dg, hl, hd⟩
  · intro dg hl hd θ hθ
    refine Classical.byContradiction (hno dg hd ?_ θ hθ)
    exact fun ρ hρ η hη => (hl.sat T.sig ρ (hr ρ hρ) η).mp (ha ρ hρ η hη)

end Tamarin.Cert.NormalForm
