/-
  The normal-form theorem.

  **Theorem** (`normalFormHypMod_holds`), the instance of the theorem for every signature of
  the algebra side given a realisation of the attacker's knowledge
  (`normalFormHypMod_of_realisation`, `Cert/NormalForm/Simulation.lean`) for the realisation
  of the fragment (`GraphSig.realisation`, `Cert/NormalForm/Instance.lean`): for a theory
  whose signature is in the fragment with
  C and AC symbols (`GraphSig`) and has the facts about its equational theory (`EqFacts`),
  whose rules are in the fragment, with a complete set of variants of its rules
  (`VariantsComplete`) as the rules of the dependency graphs, the pairing equations
  (`pairingOk`), only public symbols in ground right-hand sides (`groundRhsOk`) and element
  symbols that are binary symbols of the signature, the
  normal-form hypothesis modulo the axioms holds for every formula without `KU`, given
  restrictions without `KU`. `normalFormHyp_holds` is the instance without C and AC symbols,
  with confluent rewrite rules, and `normalFormHyp_of_inFragment` its use for the negation of
  every lemma of a theory of the fragment, which discharges the normal-form hypothesis of the
  checker's theorems.
-/
import TamarinCertCore.NormalForm.Simulation
import TamarinCertCore.NormalForm.Instance
import TamarinCertCore.SourceCert
import TamarinCertCore.AC.Rules
import TamarinShared.Equations.ConvergentCheck

namespace Tamarin.Cert.NormalForm

open Tamarin.Semantics Tamarin.Cert


variable {FN PN : Type} [PubConst PN] [DecidableEq FN] [DecidableEq PN]

/-- **The normal-form theorem modulo the axioms** ([CSF] Theorem 1, for the fragment with C and
    AC symbols): a counterexample in the semantics gives a dependency graph, normal modulo the
    axioms, over a complete set of variants `V`, that is a counterexample too. The instance of
    `normalFormHypMod_of_realisation` for the realisation of the fragment
    (`GraphSig.realisation`).
    Uses the default deduction rules (`NDSpec.std`). -/
theorem normalFormHypMod_holds {T : Theory} {V : List Semantics.Rule} (hfr : GraphSig T.sig)
    (hE : EqFacts FN PN T.sig)
    (hfrag : T.rules.all (Rule.inFragment T.sig) = true) (hvc : VariantsComplete FN PN T V)
    (hpair : pairingOk T.sig = true) (hgr : groundRhsOk T.sig = true)
    (helem : ∀ f ∈ elemSyms T.sig, T.sig.hasSym f 2 = true) {ψ : Formula} (hψ : noKU ψ = true)
    (hres : ∀ ρ ∈ T.restrictions, noKU ρ = true) : NormalFormHypMod FN PN T V ψ :=
  normalFormHypMod_of_realisation hfr.rewriteRoots hE
    (GraphSig.realisation (T := T.withRules V) hfr hE hpair hgr helem) hfrag hvc hψ hres

omit [PubConst PN] [DecidableEq FN] [DecidableEq PN] in
/-- Without the multiset built-in and AC symbols there is no symbol with an element rule. -/
theorem SigCert.elemSyms_eq {sig : Signature} (hfr : SigCert sig) : elemSyms sig = [] := by
  simp [elemSyms, hfr.multiset, hfr.ac]

/-- **The normal-form theorem** ([CSF] Theorem 1, for the fragment without C and AC symbols):
    the instance of `normalFormHypMod_holds`, where normal modulo the axioms is normal.
    Uses the default deduction rules (`NDSpec.std`). -/
theorem normalFormHyp_holds {T : Theory} {V : List Semantics.Rule} (hfr : SigCert T.sig)
    (hfrag : T.rules.all (Rule.inFragment T.sig) = true) (hvc : VariantsComplete FN PN T V)
    (hpair : pairingOk T.sig = true) (hgr : groundRhsOk T.sig = true)
    (hconf : Confluent FN PN T.sig.equations) {ψ : Formula} (hψ : noKU ψ = true)
    (hres : ∀ ρ ∈ T.restrictions, noKU ρ = true) : NormalFormHyp FN PN T V ψ :=
  (normalFormHypMod_holds hfr.toB.toGraphSig (EqFacts.of_sigCert hfr hconf) hfrag hvc hpair hgr
    (by rw [SigCert.elemSyms_eq hfr]; simp) hψ hres).toSyn hfr.noAxioms

omit [PubConst PN] [DecidableEq FN] [DecidableEq PN] in
theorem noKU_of_inFragment {sig : Signature} {φ : Formula} (h : φ.inFragment sig = true) : noKU φ = true := by
  simp only [Formula.inFragment, Bool.and_eq_true, List.all_eq_true] at h
  simp only [noKU, List.all_eq_true]
  intro fa hfa
  have := h.2 fa hfa
  exact this.1.1

/-- **The normal-form hypothesis for the lemmas of a theory of the checker's fragment**
    (`certFragment`, `Cert/Fragment.lean`) and a complete set of variants `V` of its rules.
    Uses the default deduction rules (`NDSpec.std`). -/
theorem normalFormHyp_of_inFragment {T : Theory} {V : List Semantics.Rule}
    (hT : certFragment T = true)
    (hvc : VariantsComplete FN PN T V) (hpair : pairingOk T.sig = true)
    (hgr : groundRhsOk T.sig = true) (hconf : Confluent FN PN T.sig.equations)
    {L : Lemma} (hL : L ∈ T.lemmas) : NormalFormHyp FN PN T V (.not L.formula) := by
  have hfr := SigCert.of_theory hT
  have hin := inFragment_of_cert hT
  simp only [Theory.inFragment, Bool.and_eq_true, List.all_eq_true] at hin
  obtain ⟨⟨⟨_, hrules⟩, hres⟩, hlem⟩ := hin
  refine normalFormHyp_holds hfr (List.all_eq_true.2 hrules) hvc hpair hgr hconf ?_
    (fun ρ hρ => noKU_of_inFragment (hres ρ hρ))
  have := noKU_of_inFragment (hlem L hL)
  simpa [noKU, Formula.actions] using this

/-! ## Certified lemmas without the normal-form hypothesis -/

/-- **A lemma with a checked certificate holds** in the semantics (`Tamarin.Semantics.Holds`),
    for a theory `T` of the checker's fragment (`certFragment`) with `pairingOk` and
    `groundRhsOk`, and a complete set `V` of variants of its rules (`VariantsComplete`): the
    certificate with its sources (`checkS`, `Cert/SourceCert.lean`) is checked for the theory
    with the rules `V`. `sextra` are the valid formulas of the sources' derivations and
    `extra` those of the lemma's initial system (restrictions and reused lemmas). The
    hypotheses that are not evaluations are `VariantsComplete`, `Confluent`, `ConstInj` and
    the validity of the further formulas.
    Uses the default deduction rules (`NDSpec.std`). -/
theorem holds_of_certS_variants {T : Theory} {V : List Semantics.Rule} {L : Lemma} {n : Nat}
    {g : GF} {sextra extra : List GF}
    (hT : certFragment T = true) (hvc : VariantsComplete FN PN T V)
    (hpair : pairingOk T.sig = true)
    (hgr : groundRhsOk T.sig = true) (hconf : Confluent FN PN T.sig.rules) (hci : ConstInj PN)
    (hLm : L ∈ T.lemmas) (hL : L.traceQuantifier = .allTraces)
    (hconv : convert n true L.formula = some g)
    (hsextra : ∀ e ∈ sextra, Valid FN PN (T.withRules V) e)
    (hextra : ∀ e ∈ extra, Valid FN PN (T.withRules V) e) (srcs : List SrcCert) (t : Cert)
    (hcheck : checkS synUnifier (T.withRules V) sextra srcs t (.ofGFs (g :: extra)) = true) :
    Holds FN PN T L := by
  have hfr := SigCert.of_theory hT
  have hconf' : Confluent FN PN T.sig.equations := by rw [hfr.equations_eq]; exact hconf
  exact holds_of_certS hL
    ((normalFormHyp_of_inFragment hT hvc hpair hgr hconf' hLm).toMod hfr.noAxioms)
    (EqFacts.of_sigCert hfr hconf') (synUnifier_sound hfr.noAxioms hci) hconv
    (fun e he => (hsextra e he).toMod hfr.noAxioms) (fun e he => (hextra e he).toMod hfr.noAxioms)
    srcs t hcheck

/-! ## Confluence checked by evaluation -/

/-- `holds_of_certS_variants` with confluence discharged by the evaluated check
    `equationsCheckC` (`confluent_of_checkC`, `Equations/ConvergentCheck.lean`).
    Uses the default deduction rules (`NDSpec.std`). -/
theorem holds_of_certS_nf_checked {T : Theory} {V : List Semantics.Rule} {L : Lemma} {n : Nat}
    {g : GF} {sextra extra : List GF}
    (hT : certFragment T = true) (hvc : VariantsComplete FN PN T V)
    (hpair : pairingOk T.sig = true)
    (hgr : groundRhsOk T.sig = true) (hconfC : equationsCheckC T.sig.rules = true) (hci : ConstInj PN)
    (hLm : L ∈ T.lemmas) (hL : L.traceQuantifier = .allTraces)
    (hconv : convert n true L.formula = some g)
    (hsextra : ∀ e ∈ sextra, Valid FN PN (T.withRules V) e)
    (hextra : ∀ e ∈ extra, Valid FN PN (T.withRules V) e) (srcs : List SrcCert) (t : Cert)
    (hcheck : checkS synUnifier (T.withRules V) sextra srcs t (.ofGFs (g :: extra)) = true) :
    Holds FN PN T L :=
  holds_of_certS_variants hT hvc hpair hgr (confluent_of_checkC hconfC) hci hLm hL hconv hsextra
    hextra srcs t hcheck

/-! ## Rules that are their own only variants

  With `trivialVariants` the rules as written are a complete set of variants
  (`SigCertB.variantsComplete_of_trivial`), and `T.withRules T.rules` is `T`. -/

/-- `holds_of_certS_variants` for a theory with trivial rule variants.
    Uses the default deduction rules (`NDSpec.std`). -/
theorem holds_of_certS_nf {T : Theory} {L : Lemma} {n : Nat} {g : GF} {sextra extra : List GF}
    (hT : certFragment T = true) (htv : trivialVariants T = true) (hpair : pairingOk T.sig = true)
    (hgr : groundRhsOk T.sig = true) (hconf : Confluent FN PN T.sig.rules) (hci : ConstInj PN)
    (hLm : L ∈ T.lemmas) (hL : L.traceQuantifier = .allTraces)
    (hconv : convert n true L.formula = some g) (hsextra : ∀ e ∈ sextra, Valid FN PN T e)
    (hextra : ∀ e ∈ extra, Valid FN PN T e) (srcs : List SrcCert) (t : Cert)
    (hcheck : checkS synUnifier T sextra srcs t (.ofGFs (g :: extra)) = true) : Holds FN PN T L :=
  holds_of_certS_variants (V := T.rules) hT
    ((SigCert.of_theory hT).toB.variantsComplete_of_trivial htv) hpair hgr hconf hci hLm hL hconv
    hsextra hextra srcs t hcheck

/-- A lemma found by name is a lemma of the theory (for `hLm` above). -/
theorem mem_of_find {l : List Lemma} {p : Lemma → Bool} {d : Lemma}
    (h : (l.find? p).isSome = true) : (l.find? p).getD d ∈ l := by
  cases hf : l.find? p with
  | none => simp [hf] at h
  | some a => simpa using List.mem_of_find?_eq_some hf

end Tamarin.Cert.NormalForm
