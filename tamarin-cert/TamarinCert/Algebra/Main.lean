import TamarinCertCore.Evidence
/-
  The checker over the variants computed by `tamarin-algebra`.

  A certificate is checked with its sources (`checkS`, `Cert/SourceCert.lean`): the
  certificates `srcs` of the sources come before the tree, `sextra` are the valid formulas of
  their derivations and `extra` those of the lemma's initial system (restrictions and reused
  lemmas), valid over the variants.

  The fragment with C and AC symbols (`sigCertBOk`, `sigChecks`); the normal-form hypothesis
  is the normal-form theorem modulo the axioms (`normalFormHypMod_of_checks`, from
  `normalFormHypMod_holds`):

  * `holds_of_certS_ac_computed`: for a theory whose rule variants `computeVariants` returns
    as `V`, a certificate checked with the hybrid unifier (`hybridUnifier`,
    `Cert/Algebra/Unify.lean`: syntactic unification for equations without C and AC symbols,
    the library's for what remains of the others after decomposition) over the theory with `V` as its rules proves the lemma. Every
    hypothesis but `ConstInj` and the validity of the further formulas is an evaluation;
  * `holds_of_certS_ac_checked`: the same for rule variants that `checkVariants` returns from
    given families of substitutions, which the kernel evaluates;
  * `holds_of_certS_ac_trivial`: the same for a theory whose rules use no reducible function
    symbol (`trivialVariants`), checked over the theory as written;
  * `holds_of_certS_ac`: for a complete set of variants and any sound unifier, of which the
    three are instances.

  The checker's fragment without C and AC symbols (`certFragment`), with syntactic
  unification: `holds_of_certS_checked`, for the variants of `checkVariants`, and
  `holds_of_certSI_checked`, its form for a lemma proven by induction (`checkSI`,
  `Cert/InductionCert.lean`).
-/
import TamarinCert.Algebra.Variants
import TamarinCert.Algebra.Canonical
import TamarinCertCore.NormalForm
import TamarinCertCore.InductionCert

namespace Tamarin.Cert.Algebra

open Tamarin.Semantics Tamarin.Cert Tamarin.Cert.NormalForm

variable {FN PN : Type} [PubConst PN] [DecidableEq FN] [DecidableEq PN]

/-- **The normal-form hypothesis modulo the axioms**, for a theory whose signature is in the
    fragment with C and AC symbols and passes the checks, whose rules are in the fragment and
    whose restrictions are without `KU`, and a complete set of variants `V` of its rules: for
    every formula without `KU`.
    Uses the default deduction rules (`NDSpec.std`). -/
theorem normalFormHypMod_of_checks {T : Theory} {V : List Semantics.Rule} {budget : Nat}
    (hsig : sigCertBOk T.sig = true) (hchk : sigChecks T.sig budget = true)
    (hrules : T.rules.all (Rule.inFragment T.sig) = true)
    (hres : T.restrictions.all noKU = true)
    (hvc : VariantsComplete FN PN T V)
    (hpair : pairingOk T.sig = true) (hgr : groundRhsOk T.sig = true)
    {ψ : Formula} (hψ : noKU ψ = true) : NormalFormHypMod FN PN T V ψ := by
  by_cases hne : Nonempty FN
  · exact normalFormHypMod_holds (sigCertB_of_ok hsig).toGraphSig (EqFacts.of_sigAlg (sigCertB_of_ok hsig).toAlg hchk)
      hrules hvc hpair hgr
      (fun f hf => hasSym2_of_sigChecks hchk f (.inl (elemSyms_ac hf))) hψ
      (fun ρ hρ => List.all_eq_true.1 hres ρ hρ)
  · intro tr _ _ ⟨θ, hθ, _⟩
    obtain ⟨k, -⟩ := hθ ⟨"", .fresh⟩
    exact absurd ⟨k⟩ hne

/-- **A lemma with a checked certificate holds, with C and AC symbols**: for a theory `T` whose
    signature is in the fragment with C and AC symbols (`sigCertBOk`) and passes the checks of
    its equational theory (`sigChecks`), whose rules are in the fragment, with `pairingOk` and
    `groundRhsOk`, restrictions and a lemma without `KU`, a complete set `V` of variants of
    its rules (`VariantsComplete`) and a sound unifier `U`, a certificate checked with `U`
    for the theory with the rules `V` proves the lemma in the semantics. The statement of
    which the three theorems below are instances.
    Uses the default deduction rules (`NDSpec.std`). -/
theorem holds_of_certS_ac {U : Unifier} {T : Theory} {V : List Semantics.Rule} {L : Lemma}
    {n : Nat} {g : GF} {sextra extra : List GF} {budget : Nat}
    (hL : L.traceQuantifier = .allTraces) (hsig : sigCertBOk T.sig = true)
    (hchk : sigChecks T.sig budget = true)
    (hrules : T.rules.all (Rule.inFragment T.sig) = true)
    (hres : T.restrictions.all noKU = true) (hLku : noKU L.formula = true)
    (hvc : VariantsComplete FN PN T V)
    (hpair : pairingOk T.sig = true) (hgr : groundRhsOk T.sig = true)
    (hU : U.Sound FN PN T.sig)
    (hconv : convert n true L.formula = some g)
    (hsextra : ∀ e ∈ sextra, ValidMod FN PN (T.withRules V) e)
    (hextra : ∀ e ∈ extra, ValidMod FN PN (T.withRules V) e)
    (srcs : List SrcCert) (t : Cert)
    (hcheck : checkS U (T.withRules V) sextra srcs t (.ofGFs (g :: extra)) = true) :
    Holds FN PN T L :=
  holds_of_certS_ac_of_nfHyp hL hsig hchk
    (normalFormHypMod_of_checks hsig hchk hrules hres hvc hpair hgr
      (by simpa [noKU, Formula.actions] using hLku))
    hU hconv hsextra hextra srcs t hcheck

/-- **A lemma with a checked certificate holds, with C and AC symbols and computed variants.**
    `holds_of_certS_ac` for the rule variants that `computeVariants` returns as `V` and the
    hybrid unifier (`hybridUnifier`). Every hypothesis but `ConstInj` and the validity of the
    further formulas is an evaluation.
    Uses the default deduction rules (`NDSpec.std`). -/
theorem holds_of_certS_ac_computed {T : Theory} {V : List Semantics.Rule} {L : Lemma} {n : Nat}
    {g : GF} {sextra extra : List GF} {budget fuel : Nat}
    (hL : L.traceQuantifier = .allTraces) (hsig : sigCertBOk T.sig = true)
    (hchk : sigChecks T.sig budget = true)
    (hrules : T.rules.all (Rule.inFragment T.sig) = true)
    (hres : T.restrictions.all noKU = true) (hLku : noKU L.formula = true)
    (hV : computeVariants T budget fuel = some V)
    (hpair : pairingOk T.sig = true) (hgr : groundRhsOk T.sig = true)
    (hci : ConstInj PN)
    (hconv : convert n true L.formula = some g)
    (hsextra : ∀ e ∈ sextra, ValidMod FN PN (T.withRules V) e)
    (hextra : ∀ e ∈ extra, ValidMod FN PN (T.withRules V) e)
    (srcs : List SrcCert) (t : Cert)
    (hcheck : checkS (hybridUnifier T.sig) (T.withRules V) sextra srcs t (.ofGFs (g :: extra)) = true) :
    Holds FN PN T L :=
  holds_of_certS_ac hL hsig hchk hrules hres hLku
    (variantsComplete_of_compute (sigCertB_of_ok hsig).nat hci hV) hpair hgr
    (hybridUnifier_sound T.sig hci) hconv hsextra hextra srcs t hcheck

/-- **A lemma with a checked certificate holds, with C and AC symbols and checked variants.**
    `holds_of_certS_ac_computed` with `checkVariants` in place of `computeVariants`: the rule
    variants `V` are those of given families of substitutions `fams`, one for each rule, that
    `tamarin-algebra` accepts as complete (`Api.variantsCheck`). The kernel evaluates
    `checkVariants` (`decide +kernel`), which it does not for the library's search; the
    families are not trusted (`variantFamilies` computes them).
    Uses the default deduction rules (`NDSpec.std`). -/
theorem holds_of_certS_ac_checked {T : Theory} {V : List Semantics.Rule} {L : Lemma} {n : Nat}
    {g : GF} {sextra extra : List GF} {budget fuel : Nat}
    {fams : List (List TamarinAlgebra.Api.Subst)}
    (hL : L.traceQuantifier = .allTraces) (hsig : sigCertBOk T.sig = true)
    (hchk : sigChecks T.sig budget = true)
    (hrules : T.rules.all (Rule.inFragment T.sig) = true)
    (hres : T.restrictions.all noKU = true) (hLku : noKU L.formula = true)
    (hV : checkVariants T budget fuel fams = some V)
    (hpair : pairingOk T.sig = true) (hgr : groundRhsOk T.sig = true)
    (hci : ConstInj PN)
    (hconv : convert n true L.formula = some g)
    (hsextra : ∀ e ∈ sextra, ValidMod FN PN (T.withRules V) e)
    (hextra : ∀ e ∈ extra, ValidMod FN PN (T.withRules V) e)
    (srcs : List SrcCert) (t : Cert)
    (hcheck : checkS (hybridUnifier T.sig) (T.withRules V) sextra srcs t (.ofGFs (g :: extra)) = true) :
    Holds FN PN T L :=
  holds_of_certS_ac hL hsig hchk hrules hres hLku
    (variantsComplete_of_check (sigCertB_of_ok hsig).nat hci hV) hpair hgr
    (hybridUnifier_sound T.sig hci) hconv hsextra hextra srcs t hcheck

/-- **A lemma with a checked certificate holds, with C and AC symbols, for rules without
    reducible function symbols** (`trivialVariants`): the rules as written are their own
    variants, and the certificate is checked with the hybrid unifier for the theory as
    written.
    Uses the default deduction rules (`NDSpec.std`). -/
theorem holds_of_certS_ac_trivial {T : Theory} {L : Lemma} {n : Nat} {g : GF}
    {sextra extra : List GF} {budget : Nat}
    (hL : L.traceQuantifier = .allTraces) (hsig : sigCertBOk T.sig = true)
    (hchk : sigChecks T.sig budget = true)
    (hrules : T.rules.all (Rule.inFragment T.sig) = true)
    (hres : T.restrictions.all noKU = true) (hLku : noKU L.formula = true)
    (htv : trivialVariants T = true)
    (hpair : pairingOk T.sig = true) (hgr : groundRhsOk T.sig = true)
    (hci : ConstInj PN)
    (hconv : convert n true L.formula = some g)
    (hsextra : ∀ e ∈ sextra, ValidMod FN PN T e)
    (hextra : ∀ e ∈ extra, ValidMod FN PN T e)
    (srcs : List SrcCert) (t : Cert)
    (hcheck : checkS (hybridUnifier T.sig) T sextra srcs t (.ofGFs (g :: extra)) = true) :
    Holds FN PN T L :=
  holds_of_certS_ac (V := T.rules) hL hsig hchk hrules hres hLku
    ((sigCertB_of_ok hsig).variantsComplete_of_trivial htv) hpair hgr
    (hybridUnifier_sound T.sig hci) hconv hsextra hextra srcs t hcheck

/-- **A lemma with a checked certificate holds, for checked variants**, in the checker's
    fragment without C and AC symbols (`certFragment`): for the rule variants that
    `checkVariants` returns as `V` from the families `fams`, a certificate checked with
    syntactic unification over the theory with `V` as its rules proves the lemma of the
    theory as written. Every hypothesis but `ConstInj` and the validity of the further
    formulas is an evaluation.
    Uses the default deduction rules (`NDSpec.std`). -/
theorem holds_of_certS_checked {T : Theory} {V : List Semantics.Rule} {L : Lemma}
    {n budget fuel : Nat} {g : GF} {sextra extra : List GF}
    {fams : List (List TamarinAlgebra.Api.Subst)}
    (hT : certFragment T = true) (hV : checkVariants T budget fuel fams = some V)
    (hpair : pairingOk T.sig = true) (hgr : groundRhsOk T.sig = true)
    (hconfC : equationsCheckC T.sig.rules = true) (hci : ConstInj PN)
    (hLm : L ∈ T.lemmas) (hL : L.traceQuantifier = .allTraces)
    (hconv : convert n true L.formula = some g)
    (hsextra : ∀ e ∈ sextra, Valid FN PN (T.withRules V) e)
    (hextra : ∀ e ∈ extra, Valid FN PN (T.withRules V) e) (srcs : List SrcCert) (t : Cert)
    (hcheck : checkS synUnifier (T.withRules V) sextra srcs t (.ofGFs (g :: extra)) = true) :
    Holds FN PN T L :=
  holds_of_certS_nf_checked hT (variantsComplete_of_check (SigCert.of_theory hT).nat hci hV)
    hpair hgr hconfC hci hLm hL hconv hsextra hextra srcs t hcheck

/-- **A lemma proven by induction with a checked certificate holds, for checked variants**: as
    `holds_of_certS_checked`, for the checker of induction certificates (`checkSI`,
    `Cert/InductionCert.lean`).
    Uses the default deduction rules (`NDSpec.std`). -/
theorem holds_of_certSI_checked {T : Theory} {V : List Semantics.Rule} {L : Lemma}
    {n budget fuel : Nat} {g : GF} {sextra extra : List GF} {ℓ : TimepointVar}
    {fams : List (List TamarinAlgebra.Api.Subst)}
    (hT : certFragment T = true) (hV : checkVariants T budget fuel fams = some V)
    (hpair : pairingOk T.sig = true) (hgr : groundRhsOk T.sig = true)
    (hconfC : equationsCheckC T.sig.rules = true) (hci : ConstInj PN)
    (hLm : L ∈ T.lemmas) (hL : L.traceQuantifier = .allTraces)
    (hconv : convert n true L.formula = some g)
    (hsextra : ∀ e ∈ sextra, Valid FN PN (T.withRules V) e)
    (hextra : ∀ e ∈ extra, Valid FN PN (T.withRules V) e) (srcs : List SrcCert) (t : LCert)
    (hcheck : checkSI synUnifier (T.withRules V) n sextra srcs t g extra ℓ = true) :
    Holds FN PN T L := by
  have hfr := SigCert.of_theory hT
  have hconf' : Confluent FN PN T.sig.equations := by
    rw [hfr.equations_eq]; exact confluent_of_checkC hconfC
  exact holds_of_certSI hL
    ((normalFormHyp_of_inFragment hT (variantsComplete_of_check hfr.nat hci hV) hpair hgr hconf'
      hLm).toMod hfr.noAxioms)
    (NDSpec.std_dropLastClosed _) (EqFacts.of_sigCert hfr hconf') (synUnifier_sound hfr.noAxioms hci)
    hconv (fun e he => (hsextra e he).toMod hfr.noAxioms)
    (fun e he => (hextra e he).toMod hfr.noAxioms) srcs t hcheck

/-! ## The interface of the generated files

  Generated graph proofs share the following structure.

  1. the theory-wide evidence `Evidence FN PN T V U ND`, once per file: the facts about the
     equational theory, a sound unifier `U` and the normal-form theorem modulo the axioms over
     the variants `V` for the attacker's deduction `ND` (`Evidence.of_fragment`: the checker's
     fragment, syntactic unification; `Evidence.of_ac`: the fragment with C and AC symbols, the
     hybrid unifier; both for `NDSpec.std`, the omitted argument; `Evidence.of_dh`:
     Diffie-Hellman, the hybrid unifier, `NDSpec.dh`; the variants checked or trivial,
     `VariantsComplete`);
  2. one graph result per lemma, `NoCounterexampleMod FN PN (T.withRules V) (.not L.formula) ND`,
     from its certificate checked for `ND`: `Evidence.no_of_checkS`, or `Evidence.no_of_checkSI` for a
     proof by induction. The lemmas that reuse it take this result (`validExtra_validMod`); a
     data-only lemma additionally gets `Evidence.annotated` for traces with deduction annotations;
  3. for a lemma with a statement, `Holds` by `Evidence.holds` from that same graph result:
     the one place where graph evidence becomes a trace claim.

  The certificates themselves enter only through the evaluated hypotheses `checkS … = true`
  and `checkSI … = true`, whatever computes them. -/

/-- **The evidence in the fragment with C and AC symbols** (`sigCertBOk`, `sigChecks`), with
    the hybrid unifier, for a complete set of variants `V`. -/
theorem Evidence.of_ac [Nonempty FN] {T : Theory} {V : List Semantics.Rule} {budget : Nat}
    (hsig : sigCertBOk T.sig = true) (hchk : sigChecks T.sig budget = true)
    (hrules : T.rules.all (Rule.inFragment T.sig) = true)
    (hres : T.restrictions.all noKU = true) (hvc : VariantsComplete FN PN T V)
    (hpair : pairingOk T.sig = true) (hgr : groundRhsOk T.sig = true) (hci : ConstInj PN) :
    Evidence FN PN T V (hybridUnifier T.sig) :=
  have hfr := sigCertB_of_ok hsig
  have hE : EqFacts FN PN T.sig := EqFacts.of_sigAlg hfr.toAlg hchk
  ⟨hE, hybridUnifier_sound T.sig hci,
    traceCoverage_of_realisation hfr.toAlg.toRewriteRoots hE
      (GraphSig.realisation (T := T.withRules V) hfr.toGraphSig hE hpair hgr
        (fun f hf => hasSym2_of_sigChecks hchk f (.inl (elemSyms_ac hf))))
      hrules hvc (List.all_eq_true.1 hres),
    NDSpec.std_dropLastClosed _⟩

/-- **The evidence for Diffie-Hellman** (`DH.sigDHB`: the signature has Diffie-Hellman and its
    other symbols are in the fragment with C and AC symbols; `sigChecks` with the product
    `mult` as an AC symbol), with the hybrid unifier and Diffie-Hellman's deduction
    `NDSpec.dh`, for a complete set of variants `V` that are factor-restricted
    (`DH.factorRestricted`): the normal-form theorem of `DH.normalFormHypMod_dh`. -/
theorem Evidence.of_dh [Nonempty FN] {T : Theory} {V : List Semantics.Rule} {budget : Nat}
    (hsig : DH.sigDHB T.sig = true) (hchk : sigChecks T.sig budget = true)
    (hrules : T.rules.all (Rule.inFragment T.sig) = true)
    (hres : T.restrictions.all noKU = true) (hvc : VariantsComplete FN PN T V)
    (hfac : DH.factorRestricted V T.sig.bp = true)
    (hpair : pairingOk T.sig = true) (hgr : groundRhsOk T.sig = true) (hci : ConstInj PN) :
    Evidence FN PN T V (hybridUnifier T.sig) NDSpec.dh :=
  have hD := DH.SigDH.of_check hsig
  have hE : EqFacts FN PN T.sig := EqFacts.of_sigAlg hD.alg hchk
  ⟨hE, hybridUnifier_sound T.sig hci,
    traceCoverage_of_realisation hD.alg.toRewriteRoots hE
      (DH.GraphDH.realisation (T := T) hD.toGraphDH hE hfac hpair hgr
        (fun f hf => hasSym2_of_sigChecks hchk f (.inl (elemSyms_ac hf))))
      hrules hvc (List.all_eq_true.1 hres),
    NDSpec.dh_dropLastClosed _⟩

end Tamarin.Cert.Algebra
