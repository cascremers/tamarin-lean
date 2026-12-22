import TamarinCertCore.Annotated
import TamarinShared.NoTrace

/-! A KU restriction filters representations of ordinary traces. Both
quantifiers range over the same representations. When these filters are
redundant we recover the judgments for ordinary restrictions. -/

namespace Tamarin.Cert.NormalForm

open Tamarin.Semantics
variable {FN PN : Type} [PubConst PN] {T : Theory}
  {tr tr' : Trace FN PN T.sig.equations}

private theorem cannot_pair {a b : Fact TheoryTerm} {i : TimepointVar}
    (ht : IsTrace T.sig T.protocolAndDeductionRules tr) (hd : T.disjointActions a.name b.name)
    (θ : Valuation FN PN) (ha : Sat T.sig tr θ (.action a i)) (hb : Sat T.sig tr θ (.action b i)) :
    False := by
  classical
  obtain ⟨ex, hv, rfl⟩ := ht
  obtain ⟨k, hk, _, hka⟩ := ha
  obtain ⟨n, hn, _, hnb⟩ := hb
  have : k = n := Rat.natCast_inj.mp (hk.symm.trans hn)
  subst n
  simp only [Trace.at, Execution.trace, traceOf, List.getElem?_map] at hka hnb
  cases hp : ex.seq[k - 1]? with
  | none => simp [hp] at hka
  | some p =>
    simp only [hp, Option.map_some, Option.getD_some] at hka hnb
    obtain ⟨r, hr, σ, _, he⟩ := (steps_at (ex := ex) hv.2.1 hp).1.1
    have dis := List.all_eq_true.mp hd r hr
    rw [he] at hka hnb
    simp only [Rule.inst, List.mem_map] at hka hnb
    obtain ⟨f, hf, heq⟩ := hka
    obtain ⟨g, hg, geq⟩ := hnb
    have ha' := congrArg Fact.name heq
    change f.name = a.name at ha'
    have hb' := congrArg Fact.name geq
    change g.name = b.name at hb'
    have h₁ : r.actions.any (·.name == a.name) = true :=
      List.any_eq_true.mpr ⟨_, hf, beq_iff_eq.mpr ha'⟩
    have h₂ : r.actions.any (·.name == b.name) = true :=
      List.any_eq_true.mpr ⟨_, hg, beq_iff_eq.mpr hb'⟩
    simp [h₁, h₂] at dis

/-- A restriction that forces simultaneous incompatible actions rules out
    its own guard. Both actions have to be visible on the underlying trace. -/
private theorem blocked_sat (ht : IsTrace T.sig T.protocolAndDeductionRules tr)
    {φ : Rat → Rat} (hc : Corr tr tr' φ) :
    ∀ p q : Formula, T.blockedBy p q → noKU q →
    ∀ θ : Valuation FN PN, Sat T.sig tr' θ q → Sat T.sig tr' θ p := by
  intro p
  induction p with
  | all x p ih =>
    intro q hb hn θ h
    cases q <;> simp [Theory.blockedBy] at hb
    rename_i y q
    obtain ⟨rfl, hb⟩ := hb
    have hn' : noKU q := hn
    cases x with
    | msg x => exact fun u hu => ih q hb hn' _ (h u hu)
    | time i => exact fun t => ih q hb hn' _ (h t)
  | imp lhs rhs _ _ =>
    intro q hb hn θ h
    unfold Theory.blockedBy at hb
    split at hb <;> try contradiction
    rename_i a i _ c j b k heq
    cases heq
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
    obtain ⟨⟨rfl, rfl, rfl⟩, hd⟩ := hb
    simp only [noKU, Formula.actions, List.all_append, Bool.and_eq_true] at hn
    intro ha
    have hb' := h ha
    obtain ⟨t, he⟩ := hc.surj (θ.time i)
    let η : Valuation FN PN := ⟨θ.msg, fun _ => t⟩
    exact False.elim (cannot_pair ht hd η
      ((sat_corr hc (.action a i) hn.1 η).mpr (by simpa only [Sat, mapTime, η, he] using ha))
      ((sat_corr hc (.action b i) hn.2 η).mpr (by simpa only [Sat, mapTime, η, he] using hb')))
  | _ => intro q hb; cases q <;> contradiction

theorem redundant_admits (ht : IsTrace T.sig T.protocolAndDeductionRules tr)
    {φ : Rat → Rat} (hc : Corr tr tr' φ)
    (hs : T.redundantKU) (ha : T.bookRestrictions.Admits tr') :
    T.Admits tr' := by
  intro p hp
  rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp hs p hp) with h | h
  · exact ha p (List.mem_filter.mpr ⟨hp, h⟩)
  · obtain ⟨q, hq, hb⟩ := List.any_eq_true.mp h
    exact fun θ hθ => blocked_sat ht hc p q hb (List.mem_filter.mp hq).2 θ (ha q hq θ hθ)

/-- Redundancy on ordinary traces. The guard cannot fire even before
    the restrictions with internal actions are added. -/
theorem redundant_admissible_iff (hs : T.redundantKU) :
    T.IsAdmissibleTrace tr ↔ T.bookRestrictions.IsAdmissibleTrace tr := by
  constructor
  · exact fun ht => ⟨ht.1, fun ρ hρ => ht.2 ρ (List.mem_filter.mp hρ).1⟩
  · intro ht
    have hc : Corr tr tr id := ⟨fun _ _ h => h, fun y => ⟨y, rfl⟩, fun _ _ _ => Iff.rfl⟩
    exact ⟨ht.1, redundant_admits ht.1 hc hs ht.2⟩

private theorem normal_restrict {ND : NDSpec} {dg : DGraph FN PN} {V : List Semantics.Rule} :
    dg.NormalMod ND (T.bookRestrictions.withRules V) ↔ dg.NormalMod ND (T.withRules V) := by
  constructor <;> rintro ⟨⟨⟨a, b, c, d, e, f⟩, g, h, i, j, k, l⟩, m⟩ <;>
    exact ⟨⟨⟨a, b, c, d, e, f⟩, g, h, i, j, k, l⟩, m⟩

private theorem coverage_redundant {ND : NDSpec} {V : List Semantics.Rule}
    (hs : T.redundantKU) (h : TraceCoverage FN PN T.bookRestrictions V ND) :
    TraceCoverage FN PN T V ND := by
  intro tr ht
  obtain ⟨dg, hn, ha, φ, hc⟩ := h tr ((redundant_admissible_iff hs).mp ht)
  exact ⟨dg, normal_restrict.mp hn, redundant_admits ht.1 hc hs ha, φ, hc⟩

variable (FN PN) in
/-- The underlying trace satisfies the ordinary restrictions. `Represents T`
    applies *all* restrictions to the annotated graph. Coverage holds before
    this filter. Some ordinary traces can lose every representation. -/
def HoldsOnRestrictedAnnotations (T : Theory) (V : List Semantics.Rule) (ND : NDSpec)
    (L : Lemma) : Prop :=
  match L.traceQuantifier with
  | .allTraces =>
    TraceCoverage FN PN T.bookRestrictions V ND ∧
      ∀ tr : Trace FN PN T.sig.equations, T.bookRestrictions.IsAdmissibleTrace tr →
        ∀ dg, Represents T V ND tr dg → Models T.sig (dg.trace T.sig.equations) L.formula
  | .existsTrace =>
    ∃ tr : Trace FN PN T.sig.equations, T.bookRestrictions.IsAdmissibleTrace tr ∧
      ∃ dg, Represents T V ND tr dg ∧ Models T.sig (dg.trace T.sig.equations) L.formula

/-- The negated universal judgment alone could mean coverage failed. Given the
    coverage supplied by the certificate, a refuting representation exists. -/
theorem counterexample_of_not_restricted {V : List Semantics.Rule} {ND : NDSpec} {L : Lemma}
    (hq : L.traceQuantifier = .allTraces)
    (hc : TraceCoverage FN PN T.bookRestrictions V ND)
    (h : ¬ HoldsOnRestrictedAnnotations FN PN T V ND L) :
    ∃ tr : Trace FN PN T.sig.equations, T.bookRestrictions.IsAdmissibleTrace tr ∧
      ∃ dg, Represents T V ND tr dg ∧ ¬ Models T.sig (dg.trace T.sig.equations) L.formula := by
  rw [HoldsOnRestrictedAnnotations, hq] at h
  apply Classical.byContradiction
  intro hn
  apply h
  refine ⟨hc, ?_⟩
  intro tr ha dg hr
  exact Classical.byContradiction (fun hm => hn ⟨tr, ha, dg, hr, hm⟩)

/-- Redundant restrictions preserve both universal and existential statements,
    including ones whose formulas mention the internal annotations. -/
theorem restricted_iff_annotations {V : List Semantics.Rule} {ND : NDSpec} {L : Lemma}
    (hs : T.redundantKU) :
    HoldsOnRestrictedAnnotations FN PN T V ND L ↔
      match L.traceQuantifier with
      | .allTraces => HoldsOnAnnotations FN PN T V ND L
      | .existsTrace => WitnessOnAnnotations FN PN T V ND L := by
  cases hq : L.traceQuantifier with
  | allTraces =>
    simp only [HoldsOnRestrictedAnnotations, HoldsOnAnnotations, hq, true_and,
      ← redundant_admissible_iff hs]
    refine and_congr_left fun _ => ⟨coverage_redundant hs, ?_⟩
    intro hc tr ht
    obtain ⟨dg, hn, ha, hφ⟩ := hc tr ((redundant_admissible_iff hs).mpr ht)
    exact ⟨dg, normal_restrict.mpr hn, fun ρ hρ => ha ρ (List.mem_filter.mp hρ).1, hφ⟩
  | existsTrace =>
    simp only [HoldsOnRestrictedAnnotations, WitnessOnAnnotations, hq, true_and,
      ← redundant_admissible_iff hs]

/-- A closed search for an existential rules out every concrete witness on
    the same domain, including when restrictions mention deduction actions. -/
theorem noWitness_of_negation {V : List Semantics.Rule} {ND : NDSpec} {L : Lemma}
    (hq : L.traceQuantifier = .existsTrace)
    (h : HoldsOnRestrictedAnnotations FV PV T V ND (universalNegation L)) :
    ¬ HoldsOnRestrictedAnnotations FV PV T V ND L := by
  rw [HoldsOnRestrictedAnnotations, hq]
  rintro ⟨tr, ht, dg, hd, hm⟩
  let θ : Valuation FV PV := ⟨atomVal 0, fun _ => 0⟩
  have hθ : θ.RespectsSorts T.sig := atomVal_respects 0
  have hn : Sat T.sig (dg.trace T.sig.equations) θ (.not L.formula) := h.2 tr ht dg hd θ hθ
  exact hn (hm θ hθ)

/-- A trace result has exactly the same polarity on the graph semantics,
    independently of how its certificate was built. -/
theorem _root_.Tamarin.Cert.TraceResult.onRestrictedAnnotations
    {V : List Semantics.Rule} {ND : NDSpec} {L : Lemma} {v : TraceVerdict}
    (r : TraceResult T L v) (hc : TraceCoverage FV PV T.bookRestrictions V ND) :
    v.statement (HoldsOnRestrictedAnnotations FV PV T V ND L) := by
  have hs := (Bool.and_eq_true_iff.mp r.restrictions).1
  have he : HoldsOnRestrictedAnnotations FV PV T V ND L ↔ Holds FV PV T L :=
    (restricted_iff_annotations hs).trans
      (trace_iff_annotations (coverage_redundant hs hc) r.actions).symm
  rw [he]
  exact r.proof

end Tamarin.Cert.NormalForm

namespace Tamarin.Cert.Algebra
open Tamarin.Semantics Tamarin.Cert Tamarin.Cert.NormalForm
variable {FN PN : Type} [PubConst PN] [DecidableEq FN] [DecidableEq PN]

/-- The checked proof uses all restrictions, including those on KU. -/
theorem Evidence.restricted {T : Theory} {V : List Semantics.Rule} {U : Unifier} {ND : NDSpec}
    (E : Evidence FN PN T.bookRestrictions V U ND) {L : Lemma} (hL : L.traceQuantifier = .allTraces)
    (hno : NoCounterexampleMod FN PN (T.withRules V) (.not L.formula) ND) :
    HoldsOnRestrictedAnnotations FN PN T V ND L := by
  rw [HoldsOnRestrictedAnnotations, hL]
  refine ⟨E.coverage, ?_⟩
  rintro tr ht dg ⟨hn, ha, _⟩ θ hθ
  exact Classical.byContradiction (hno dg hn ha θ hθ)

/-- Restore the original restrictions for all checker judgments. The auxiliary
    theory supplies a representation whose actions rule out every added guard. -/
theorem Evidence.of_redundant {T : Theory} {V : List Semantics.Rule} {U : Unifier} {ND : NDSpec}
    (hs : T.redundantKU = true) (E : Evidence FN PN T.bookRestrictions V U ND) :
    Evidence FN PN T V U ND :=
  ⟨E.eqFacts, E.sound, coverage_redundant hs E.coverage,
    fun dg h => E.dropLast dg (normal_restrict.mpr h)⟩
end Tamarin.Cert.Algebra
