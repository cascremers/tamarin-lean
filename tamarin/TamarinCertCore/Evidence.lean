import TamarinCertCore.NormalForm
import TamarinCertCore.InductionCert

namespace Tamarin.Cert.Algebra

open Tamarin.Semantics Tamarin.Cert Tamarin.Cert.NormalForm

variable {FN PN : Type} [PubConst PN] [DecidableEq FN] [DecidableEq PN]

/-- **The theory-wide evidence of a generated file**: for the theory `T`, the variants `V` of
    its rules, the unifier `U` and the attacker's deduction `ND`, the facts about the
    equational theory (`EqFacts`), the unifier's contract (`Unifier.Sound`), the normal-form
    theorem modulo the axioms over `V` for every formula without `KU`, and what the induction
    asks of `ND` (`NDSpec.DropLastClosed`). Omitting `ND` means `NDSpec.std`. -/
structure Evidence (FN PN : Type) [PubConst PN] [DecidableEq FN] [DecidableEq PN] (T : Theory)
    (V : List Semantics.Rule) (U : Unifier) (ND : NDSpec := .std) : Prop where
  eqFacts : EqFacts FN PN T.sig
  sound : U.Sound FN PN T.sig
  coverage : TraceCoverage FN PN T V ND
  dropLast : ND.DropLastClosed FN PN (T.withRules V)

/-- **The evidence in the checker's fragment** (`certFragment`, without C and AC symbols),
    with syntactic unification, for a complete set of variants `V`. -/
theorem Evidence.of_fragment {T : Theory} {V : List Semantics.Rule}
    (hT : certFragment T = true) (hvc : VariantsComplete FN PN T V)
    (hpair : pairingOk T.sig = true) (hgr : groundRhsOk T.sig = true)
    (hconfC : equationsCheckC T.sig.rules = true) (hci : ConstInj PN) :
    Evidence FN PN T V synUnifier := by
  have hfr := SigCert.of_theory hT
  have hconf : Confluent FN PN T.sig.equations := by
    rw [hfr.equations_eq]; exact confluent_of_checkC hconfC
  have hin := inFragment_of_cert hT
  simp only [Theory.inFragment, Bool.and_eq_true, List.all_eq_true] at hin
  obtain ⟨⟨⟨_, hrules⟩, hres⟩, _⟩ := hin
  exact ⟨EqFacts.of_sigCert hfr hconf, synUnifier_sound hfr.noAxioms hci,
    traceCoverage_of_realisation hfr.toB.toAlg.toRewriteRoots (EqFacts.of_sigCert hfr hconf)
      (GraphSig.realisation (T := T.withRules V) hfr.toB.toGraphSig (EqFacts.of_sigCert hfr hconf)
        hpair hgr (by simp [Theory.withRules, SigCert.elemSyms_eq hfr])) (List.all_eq_true.2 hrules) hvc
      (fun ρ hρ => noKU_of_inFragment (hres ρ hρ)), NDSpec.std_dropLastClosed _⟩

/-- **The graph result of a checked certificate** (`checkS`, for the evidence's deduction
    `ND`): no admitted normal dependency graph modulo the axioms of the theory over the
    variants satisfies `φ`'s negation. -/
theorem Evidence.no_of_checkS {T : Theory} {V : List Semantics.Rule} {U : Unifier} {ND : NDSpec}
    (E : Evidence FN PN T V U ND) {φ : Formula} {n : Nat} {g : GF} {sextra extra : List GF}
    (hconv : convert n true φ = some g)
    (hsextra : ∀ e ∈ sextra, ValidMod FN PN (T.withRules V) e ND)
    (hextra : ∀ e ∈ extra, ValidMod FN PN (T.withRules V) e ND) (srcs : List SrcCert) (t : Cert)
    (hcheck : checkS U (T.withRules V) sextra srcs t (.ofGFs (g :: extra)) ND = true) :
    NoCounterexampleMod FN PN (T.withRules V) (.not φ) ND :=
  noCounterexampleMod_of_certS (T := T.withRules V) E.eqFacts E.sound hconv hsextra hextra
    srcs t hcheck

/-- **The graph result of a checked certificate of a proof by induction** (`checkSI`): as
    `Evidence.no_of_checkS`. -/
theorem Evidence.no_of_checkSI {T : Theory} {V : List Semantics.Rule} {U : Unifier} {ND : NDSpec}
    (E : Evidence FN PN T V U ND) {φ : Formula} {n : Nat} {g : GF} {sextra extra : List GF}
    {ℓ : TimepointVar} (hconv : convert n true φ = some g)
    (hsextra : ∀ e ∈ sextra, ValidMod FN PN (T.withRules V) e ND)
    (hextra : ∀ e ∈ extra, ValidMod FN PN (T.withRules V) e ND) (srcs : List SrcCert) (t : LCert)
    (hcheck : checkSI U (T.withRules V) n sextra srcs t g extra ℓ ND = true) :
    NoCounterexampleMod FN PN (T.withRules V) (.not φ) ND :=
  noCounterexampleMod_of_certSI (T := T.withRules V) E.eqFacts E.sound E.dropLast hconv hsextra
    hextra srcs t hcheck

/-- The original normal-form hypothesis follows by transporting a counterexample. -/
theorem Evidence.nf {T : Theory} {V : List Semantics.Rule} {U : Unifier} {ND : NDSpec}
    (E : Evidence FN PN T V U ND) {ψ : Formula} (hψ : noKU ψ = true) :
    NormalFormHypMod FN PN T V ψ ND :=
  E.coverage.nf hψ

/-- Every admissible trace has a normal representation, and every normal representation
    satisfies the checked lemma with its internal deduction events. -/
theorem Evidence.annotated {T : Theory} {V : List Semantics.Rule} {U : Unifier} {ND : NDSpec}
    (E : Evidence FN PN T V U ND) {L : Lemma} (hL : L.traceQuantifier = .allTraces)
    (hno : NoCounterexampleMod FN PN (T.withRules V) (.not L.formula) ND) :
    HoldsOnAnnotations FN PN T V ND L := by
  refine ⟨hL, E.coverage, ?_⟩
  rintro tr ht dg ⟨hn, ha, _⟩ θ hθ
  exact Classical.byContradiction (hno dg hn ha θ hθ)

/-- **From the graph result to the trace claim**: an all-traces lemma without `KU` holds in
    the semantics of `T` if no admitted normal dependency graph modulo the axioms of the
    theory over the variants violates it. -/
theorem Evidence.holds {T : Theory} {V : List Semantics.Rule} {U : Unifier} {ND : NDSpec}
    (E : Evidence FN PN T V U ND) {L : Lemma} (hL : L.traceQuantifier = .allTraces)
    (hku : noKU L.formula = true)
    (hno : NoCounterexampleMod FN PN (T.withRules V) (.not L.formula) ND) : Holds FN PN T L :=
  holds_of_no_counterexample_mod hL (E.nf (by simpa [noKU, Formula.actions] using hku)) hno

end Tamarin.Cert.Algebra
