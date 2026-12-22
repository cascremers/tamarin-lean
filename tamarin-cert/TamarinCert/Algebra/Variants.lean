/-
  A complete set of variants of a theory's protocol rules,
  computed by `tamarin-algebra`.

  `computeVariants T budget fuel` checks the signature (`sigChecks`, `Cert/Algebra/Query.lean`)
  and computes, for each protocol rule, the variants of the list of all terms of the rule's
  facts (`termVariants`); a variant of the rule is the rule with each term replaced by the
  row's value for it (`variantRule`). The result is `none` when the library gives up or a
  check fails.

  `checkVariants T budget fuel fams` is the same from given families of substitutions, one
  for each rule, that the library checks (`termVariantsChecked`): the kernel evaluates it,
  which it does not for the library's search. `variantFamilies` computes the families with
  the search; no statement is about it. `checkVariantsK` is the same value in the form for
  the kernel (`checkVariantsK_eq`).

  `variantsComplete_of_compute`, `variantsComplete_of_check`: for a signature without
  natural numbers, the list is a complete set of variants modulo the axioms
  (`VariantsComplete`, `Cert/Variants.lean`), for every type of fresh values and of public
  constants: the values of a row are normal forms modulo the axioms of the rule's terms
  (`termVariants_complete`, `termVariantsChecked_complete`, `fillFacts_nf`). The signature
  may have built-in equational theories and AC symbols with rewrite rules: the rewrite rules
  are `Signature.rewriteRules`. `variantsComplete_of_theoryVariants` is the statement for
  `theoryVariants` and a signature that passes `sigChecks`.
-/
import TamarinCert.Algebra.Query
import TamarinCertCore.Variants
import TamarinCertCore.AC.Fragment

namespace Tamarin.Cert.Algebra

open Tamarin.Semantics Tamarin.Cert
open TamarinAlgebra.Rewriting (Aligned)

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

variable {FN PN : Type} [PubConst PN] [DecidableEq FN] [DecidableEq PN]

/-- The terms of a list of facts, in order. -/
def factTerms (l : List (Semantics.Fact TheoryTerm)) : List TheoryTerm := l.flatMap (·.args)

/-- The facts `l` with their arguments replaced, in order, by the terms `vals`. -/
def fillFacts : List (Semantics.Fact TheoryTerm) → List TheoryTerm → List (Semantics.Fact TheoryTerm)
  | [], _ => []
  | fa :: l, vals =>
    ⟨fa.name, fa.persistent, vals.take fa.args.length⟩ :: fillFacts l (vals.drop fa.args.length)

/-- All terms of a rule: of its premises, its actions and its conclusions. -/
def ruleTerms (ru : Semantics.Rule) : List TheoryTerm :=
  factTerms ru.premises ++ factTerms ru.actions ++ factTerms ru.conclusions

/-- The rule `ru` with its terms replaced, in order, by the terms `vals`. -/
def variantRule (ru : Semantics.Rule) (vals : List TheoryTerm) : Semantics.Rule :=
  let np := (factTerms ru.premises).length
  let na := (factTerms ru.actions).length
  ⟨ru.name, fillFacts ru.premises (vals.take np), fillFacts ru.actions ((vals.drop np).take na),
    fillFacts ru.conclusions (vals.drop (np + na))⟩

/-- The variants of a rule: one rule for each variant of the list of its terms. -/
def ruleVariants (sig : Signature) (fuel : Nat) (ru : Semantics.Rule) : Option (List Semantics.Rule) :=
  (termVariants sig fuel (ruleTerms ru)).map fun rows => rows.map (variantRule ru)

/-- Request one family per rule. A missing family fails the entire check. -/
def collectVariants (rules : List Semantics.Rule)
    (query : Semantics.Rule → Option (List Semantics.Rule)) :=
  (rules.mapM query).map List.flatten

/-- Each rule is independent. Collect the answers in rule order. -/
private def parallelVariants (rules : List Semantics.Rule)
    (query : Semantics.Rule → Option (List Semantics.Rule)) :=
  let jobs := rules.map fun ru => Task.spawn fun _ => query ru
  (jobs.mapM Task.get).map List.flatten

@[csimp] private theorem parallelVariants_eq : collectVariants = parallelVariants := by
  funext rules query
  simp only [parallelVariants, collectVariants, List.mapM_map, Function.comp_def, Task.spawn]

/-- The variants of all protocol rules of a theory. -/
def theoryVariants (T : Theory) (fuel : Nat) : Option (List Semantics.Rule) :=
  collectVariants T.rules (ruleVariants T.sig fuel)

/-- **The variants of the protocol rules of a theory, with the checks on its signature**:
    `none` if `tamarin-algebra` does not certify the encoded theory with the budget, a check
    fails, or the library gives up on a rule. -/
def computeVariants (T : Theory) (budget fuel : Nat) : Option (List Semantics.Rule) :=
  if sigChecks T.sig budget then theoryVariants T fuel else none

/-- The families of substitutions of the variants of the protocol rules that
    `tamarin-algebra` computes, one for each rule: the input of `checkVariants`. It is not
    part of any statement. -/
def variantFamilies (T : Theory) (fuel : Nat) : Option (List (List TamarinAlgebra.Api.Subst)) :=
  T.rules.mapM fun ru => termFamily T.sig fuel (ruleTerms ru)

/-- The variants of the rules `rus` from given families of substitutions, one for each rule,
    that `tamarin-algebra` checks; `none` if there is not one family for each rule or a
    family is not accepted. -/
def rulesVariantsChecked (sig : Signature) (fuel : Nat) :
    List Semantics.Rule → List (List TamarinAlgebra.Api.Subst) → Option (List Semantics.Rule)
  | [], [] => some []
  | ru :: rus, fam :: fams =>
    match termVariantsChecked sig fuel (ruleTerms ru) fam, rulesVariantsChecked sig fuel rus fams with
    | some rows, some V => some (rows.map (variantRule ru) ++ V)
    | _, _ => none
  | _, _ => none

/-- **The variants of the protocol rules of a theory from given families of substitutions,
    with the checks on its signature**: `none` if `tamarin-algebra` does not certify the
    encoded theory with the budget, a check fails, or the library does not accept a family
    as a complete family of variants of its rule (`Api.variantsCheck`). The kernel evaluates
    it; `computeVariants` runs the library's search, which the kernel does not evaluate. -/
def checkVariants (T : Theory) (budget fuel : Nat) (fams : List (List TamarinAlgebra.Api.Subst)) :
    Option (List Semantics.Rule) :=
  if sigChecks T.sig budget then rulesVariantsChecked T.sig fuel T.rules fams else none

/-- `rulesVariantsChecked` with `termVariantsCheckedK`. -/
def rulesVariantsCheckedK (sig : Signature) (fuel : Nat) :
    List Semantics.Rule → List (List TamarinAlgebra.Api.Subst) → Option (List Semantics.Rule)
  | [], [] => some []
  | ru :: rus, fam :: fams =>
    match termVariantsCheckedK sig fuel (ruleTerms ru) fam, rulesVariantsCheckedK sig fuel rus fams with
    | some rows, some V => some (rows.map (variantRule ru) ++ V)
    | _, _ => none
  | _, _ => none

/-- **`checkVariants` in the form for the kernel**: the same value (`checkVariantsK_eq`),
    computed with the library's `Api.variantsCheckK` for `Api.variantsCheck`, which the
    kernel evaluates in less time and memory. A proof of `checkVariants T budget fuel fams =
    some V` rewrites with `← checkVariantsK_eq` and evaluates (`decide +kernel`). -/
def checkVariantsK (T : Theory) (budget fuel : Nat) (fams : List (List TamarinAlgebra.Api.Subst)) :
    Option (List Semantics.Rule) :=
  if sigChecks T.sig budget then rulesVariantsCheckedK T.sig fuel T.rules fams else none

theorem rulesVariantsCheckedK_eq (sig : Signature) (fuel : Nat) :
    ∀ (rus : List Semantics.Rule) (fams : List (List TamarinAlgebra.Api.Subst)),
      rulesVariantsCheckedK sig fuel rus fams = rulesVariantsChecked sig fuel rus fams
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | ru :: rus, fam :: fams => by
    simp only [rulesVariantsCheckedK, rulesVariantsChecked, termVariantsCheckedK_eq,
      rulesVariantsCheckedK_eq sig fuel rus fams]

theorem checkVariantsK_eq (T : Theory) (budget fuel : Nat) (fams : List (List TamarinAlgebra.Api.Subst)) :
    checkVariantsK T budget fuel fams = checkVariants T budget fuel fams := by
  simp only [checkVariantsK, checkVariants, rulesVariantsCheckedK_eq]

section Normal

variable {sig : Signature} (σ θ : GSubst FN PN)

/-- Terms whose values under `σ` are messages over the signature in normal form modulo the
    axioms, equal modulo the equations to the values of the terms `lr` under `θ`, are normal
    forms of them (`NfTerms`). -/
theorem nfTerms_of_aligned : ∀ (lv lr : List TheoryTerm),
    Aligned (fun tv tr => (tv.inst σ).Built sig ∧
      IrreducibleMod sig.acEquations sig.rewriteRules (tv.inst σ) ∧
      Semantics.EqE sig.equations (tr.inst θ) (tv.inst σ)) lv lr →
    NfTerms sig σ θ lv lr
  | [], [], _ => trivial
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim
  | _ :: lv, _ :: lr, h =>
    ⟨⟨fun _ => h.1.1, h.1.2.1, h.1.2.2⟩, nfTerms_of_aligned lv lr h.2⟩

/-- The facts `l` filled with normal forms of their terms are facts of normal forms
    (`NfFacts`). -/
theorem fillFacts_nf : ∀ (l : List (Semantics.Fact TheoryTerm)) (vals : List TheoryTerm),
    Aligned (fun tv tr => (tv.inst σ).Built sig ∧
      IrreducibleMod sig.acEquations sig.rewriteRules (tv.inst σ) ∧
      Semantics.EqE sig.equations (tr.inst θ) (tv.inst σ)) vals (factTerms l) →
    NfFacts sig σ θ (fillFacts l vals) l
  | [], _, _ => trivial
  | fa :: l, vals, h => by
    have e : factTerms (fa :: l) = fa.args ++ factTerms l := by simp [factTerms]
    rw [e] at h
    obtain ⟨h1, h2⟩ := Aligned.split fa.args h
    exact ⟨rfl, rfl, nfTerms_of_aligned σ θ _ _ h1, fillFacts_nf l _ h2⟩

end Normal

/-- A rule filled with normal forms of its terms is a normal form of the rule. -/
theorem variantRule_nf {sig : Signature} (σ θ : GSubst FN PN) (ru : Semantics.Rule) {vals : List TheoryTerm}
    (hal : Aligned (fun tv tr => (tv.inst σ).Built sig ∧
      IrreducibleMod sig.acEquations sig.rewriteRules (tv.inst σ) ∧
      Semantics.EqE sig.equations (tr.inst θ) (tv.inst σ)) vals (ruleTerms ru)) :
    NfFacts sig σ θ (variantRule ru vals).premises ru.premises ∧
    NfFacts sig σ θ (variantRule ru vals).actions ru.actions ∧
    NfFacts sig σ θ (variantRule ru vals).conclusions ru.conclusions := by
  simp only [ruleTerms, List.append_assoc] at hal
  obtain ⟨h1, h23⟩ := Aligned.split _ hal
  obtain ⟨h2, h3⟩ := Aligned.split _ h23
  rw [List.drop_drop] at h3
  exact ⟨fillFacts_nf σ θ _ _ h1, fillFacts_nf σ θ _ _ h2, fillFacts_nf σ θ _ _ h3⟩

/-- **The checked variants are complete.** If the signature of `T` has no natural numbers and
    `checkVariants T budget fuel fams` is `some V`, for any families `fams`, then `V` is a
    complete set of variants of the protocol rules of `T`. -/
theorem variantsComplete_of_check {T : Theory} {budget fuel : Nat} {V : List Semantics.Rule}
    {fams : List (List TamarinAlgebra.Api.Subst)}
    (hnat : T.sig.nat = false) (hci : ConstInj PN) (h : checkVariants T budget fuel fams = some V) :
    VariantsComplete FN PN T V := by
  unfold checkVariants at h
  split at h
  rotate_left
  · cases h
  rename_i hsig
  have key : ∀ (rus : List Semantics.Rule) (fams : List (List TamarinAlgebra.Api.Subst))
      (V : List Semantics.Rule), rulesVariantsChecked T.sig fuel rus fams = some V →
      ∀ ru ∈ rus, ∀ θ : GSubst FN PN, θ.RespectsSorts T.sig →
        (∀ x, IrreducibleMod T.sig.acEquations T.sig.rewriteRules (θ x)) →
        ∃ rv ∈ V, ∃ σ : GSubst FN PN, σ.RespectsSorts T.sig ∧
          NfFacts T.sig σ θ rv.premises ru.premises ∧ NfFacts T.sig σ θ rv.actions ru.actions ∧
          NfFacts T.sig σ θ rv.conclusions ru.conclusions := by
    intro rus
    induction rus with
    | nil => intro _ _ _ ru hru; cases hru
    | cons r0 rus ih =>
      intro fams V hV ru hru θ hθ hirr
      cases fams with
      | nil => simp [rulesVariantsChecked] at hV
      | cons fam fams =>
        simp only [rulesVariantsChecked] at hV
        split at hV
        rotate_left
        · cases hV
        rename_i rows V' hrows hV'
        cases hV
        rcases List.mem_cons.1 hru with rfl | hru
        · obtain ⟨vals, hvals, σ, hσ, hal⟩ :=
            termVariantsChecked_complete hsig hnat hci hrows θ hθ hirr
          exact ⟨variantRule ru vals, List.mem_append_left _ (List.mem_map_of_mem hvals), σ, hσ,
            variantRule_nf σ θ ru hal⟩
        · obtain ⟨rv, hrv, rest⟩ := ih fams V' hV' ru hru θ hθ hirr
          exact ⟨rv, List.mem_append_right _ hrv, rest⟩
  exact fun ru hru θ hθ hirr => key T.rules fams V h ru hru θ hθ hirr

/-- **The computed variants are complete.** If the signature of `T` has no natural numbers and
    passes `sigChecks`, and `theoryVariants T fuel` is `some V`, then `V` is a complete set of
    variants of the protocol rules of `T`. The signature may have built-in equational
    theories and AC symbols with rewrite rules. -/
theorem variantsComplete_of_theoryVariants {T : Theory} {budget fuel : Nat} {V : List Semantics.Rule}
    (hnat : T.sig.nat = false) (hsig : sigChecks T.sig budget = true) (hci : ConstInj PN)
    (h : theoryVariants T fuel = some V) : VariantsComplete FN PN T V := by
  intro ru hru θ hθ hirr
  -- the variants of this rule
  cases hm : T.rules.mapM (ruleVariants T.sig fuel) with
  | none => simp [theoryVariants, collectVariants, hm] at h
  | some Vs =>
    have hV : V = Vs.flatten := by simpa [theoryVariants, collectVariants, hm] using h.symm
    obtain ⟨Vr, hVr, hrv⟩ := (Aligned.of_mapM hm).mem_right ru hru
    cases ht : termVariants T.sig fuel (ruleTerms ru) with
    | none => simp [ruleVariants, ht] at hrv
    | some rows =>
      have hVr' : Vr = rows.map (variantRule ru) := by simpa [ruleVariants, ht] using hrv.symm
      obtain ⟨vals, hvals, σ, hσ, hal⟩ := termVariants_complete hsig hnat hci ht θ hθ hirr
      refine ⟨variantRule ru vals, ?_, σ, hσ, ?_⟩
      · rw [hV]
        exact List.mem_flatten.mpr ⟨Vr, hVr, by rw [hVr']; exact List.mem_map_of_mem hvals⟩
      · exact variantRule_nf σ θ ru hal

/-- **The computed variants are complete**, for every signature without natural numbers: if
    `computeVariants T budget fuel` is `some V`, then `V` is a complete set of variants of the
    protocol rules of `T`. -/
theorem variantsComplete_of_compute {T : Theory} {budget fuel : Nat} {V : List Semantics.Rule}
    (hnat : T.sig.nat = false) (hci : ConstInj PN) (h : computeVariants T budget fuel = some V) :
    VariantsComplete FN PN T V := by
  unfold computeVariants at h
  split at h
  · exact variantsComplete_of_theoryVariants hnat ‹_› hci h
  · cases h

end Tamarin.Cert.Algebra
