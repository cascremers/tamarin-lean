/-
  The fragment check of `Fragment.lean`, in a form the kernel can evaluate (decision D248).

  `semantics_iff_dsl` asks that the theory and the lemma are in the fragment:
  `T.fragmentReport.1 = []` and `L.formula.fragmentIssue T.sig = none`. These are computations
  on the theory as data, but some of the functions they use (`Formula.guarded`, and
  `Semantics.Term.noRedex` and others through subterm convergence) recurse through `List.all` or a
  lexicographic measure, which Lean compiles by well-founded recursion. The kernel cannot
  evaluate those, so `decide` gets stuck.

  This file defines the same checks with structural recursion (suffix `K`) and proves them
  equal to the originals (`fragmentReportK_eq`, `fragmentIssueK_eq`). A theory's instance of
  `semantics_iff_dsl` then decides `T.fragmentReportK.1 = []` with `decide` (in the kernel, no
  `native_decide`, D227) and rewrites it into the hypothesis.
-/
import TamarinShared.Correspondence.Fragment
import TamarinShared.Equations.ConfluenceCheck

namespace TamarinDyLean
open Tamarin Tamarin.Semantics

/-! ## Guardedness -/

/-- The guard condition of a block over `xs` with the guards among the conjuncts of `f`. -/
def blockOK (xs : List QVar) (f : Formula) : Bool :=
  (remainingUnguarded xs (f.conjuncts.filter Formula.isGuard)).isEmpty

open Tamarin.Semantics.Formula in
mutual
/-- `Formula.guarded`, by structural recursion: each function matches on its formula and
    recurses only into proper subformulas (`exBlock xs f` falling back to `f.guarded` is
    unfolded one level). -/
def _root_.Tamarin.Semantics.Formula.guardedK : Formula → Bool
  | .all x g => allBlockK [x] g
  | .ex x g => exBlockK [x] g
  | .not g => g.guardedK
  | .and g h => g.guardedK && h.guardedK
  | .or g h => g.guardedK && h.guardedK
  | .imp g h => g.guardedK && h.guardedK
  | .iff g h => g.guardedK && h.guardedK
  | _ => true

def allBlockK (xs : List QVar) : Formula → Bool
  | .all y g => allBlockK (xs ++ [y]) g
  | .imp ante suc => blockOK xs ante && ante.guardedK && suc.guardedK
  | _ => false

/-- `exBlock xs f` for `f` not an `Ex`: the block condition and `f.guarded`. -/
def exBlockK (xs : List QVar) : Formula → Bool
  | .ex y g => exBlockK (xs ++ [y]) g
  | .and g h => blockOK xs (.and g h) && (g.guardedK && h.guardedK)
  | .action fa i => blockOK xs (.action fa i)
  | .eq s t => blockOK xs (.eq s t)
  | .teq i j => blockOK xs (.teq i j)
  | .all x g => blockOK xs (.all x g) && allBlockK [x] g
  | .not g => blockOK xs (.not g) && g.guardedK
  | .or g h => blockOK xs (.or g h) && (g.guardedK && h.guardedK)
  | .imp g h => blockOK xs (.imp g h) && (g.guardedK && h.guardedK)
  | .iff g h => blockOK xs (.iff g h) && (g.guardedK && h.guardedK)
  | .tless i j => blockOK xs (.tless i j)
  | .subterm s t => blockOK xs (.subterm s t)
  | .true => blockOK xs .true
  | .false => blockOK xs .false
end

theorem guarded_eq_all : ∀ φ : Formula,
    φ.guarded = φ.guardedK ∧ (∀ xs, allBlock xs φ = allBlockK xs φ) ∧
    (∀ xs, exBlock xs φ = exBlockK xs φ) := by
  intro φ
  induction φ with
  | action fa i =>
    refine ⟨by simp [Formula.guarded, Formula.guardedK], fun xs => by simp [allBlock, allBlockK],
      fun xs => ?_⟩
    simp [exBlock, exBlockK, blockOK, Formula.guarded]
  | tless i j =>
    refine ⟨by simp [Formula.guarded, Formula.guardedK], fun xs => by simp [allBlock, allBlockK],
      fun xs => ?_⟩
    simp [exBlock, exBlockK, blockOK, Formula.guarded]
  | subterm s t =>
    refine ⟨by simp [Formula.guarded, Formula.guardedK], fun xs => by simp [allBlock, allBlockK],
      fun xs => ?_⟩
    simp [exBlock, exBlockK, blockOK, Formula.guarded]
  | teq i j =>
    refine ⟨by simp [Formula.guarded, Formula.guardedK], fun xs => by simp [allBlock, allBlockK],
      fun xs => ?_⟩
    simp [exBlock, exBlockK, blockOK, Formula.guarded]
  | eq s t =>
    refine ⟨by simp [Formula.guarded, Formula.guardedK], fun xs => by simp [allBlock, allBlockK],
      fun xs => ?_⟩
    simp [exBlock, exBlockK, blockOK, Formula.guarded]
  | true =>
    refine ⟨by simp [Formula.guarded, Formula.guardedK], fun xs => by simp [allBlock, allBlockK],
      fun xs => ?_⟩
    simp [exBlock, exBlockK, blockOK, Formula.guarded]
  | false =>
    refine ⟨by simp [Formula.guarded, Formula.guardedK], fun xs => by simp [allBlock, allBlockK],
      fun xs => ?_⟩
    simp [exBlock, exBlockK, blockOK, Formula.guarded]
  | not g ih =>
    refine ⟨by simp [Formula.guarded, Formula.guardedK, ih.1], fun xs => by simp [allBlock, allBlockK],
      fun xs => ?_⟩
    simp [exBlock, exBlockK, blockOK, Formula.guarded, ih.1]
  | and g h ihg ihh =>
    refine ⟨by simp [Formula.guarded, Formula.guardedK, ihg.1, ihh.1], fun xs => by simp [allBlock, allBlockK],
      fun xs => ?_⟩
    simp [exBlock, exBlockK, blockOK, Formula.guarded, ihg.1, ihh.1]
  | or g h ihg ihh =>
    refine ⟨by simp [Formula.guarded, Formula.guardedK, ihg.1, ihh.1], fun xs => by simp [allBlock, allBlockK],
      fun xs => ?_⟩
    simp [exBlock, exBlockK, blockOK, Formula.guarded, ihg.1, ihh.1]
  | imp g h ihg ihh =>
    refine ⟨by simp [Formula.guarded, Formula.guardedK, ihg.1, ihh.1],
      fun xs => by simp [allBlock, allBlockK, blockOK, ihg.1, ihh.1],
      fun xs => ?_⟩
    simp [exBlock, exBlockK, blockOK, Formula.guarded, ihg.1, ihh.1]
  | iff g h ihg ihh =>
    refine ⟨by simp [Formula.guarded, Formula.guardedK, ihg.1, ihh.1], fun xs => by simp [allBlock, allBlockK],
      fun xs => ?_⟩
    simp [exBlock, exBlockK, blockOK, Formula.guarded, ihg.1, ihh.1]
  | all x g ih =>
    refine ⟨by simp [Formula.guarded, Formula.guardedK, ih.2.1], fun xs => by simp [allBlock, allBlockK, ih.2.1],
      fun xs => ?_⟩
    simp [exBlock, exBlockK, blockOK, Formula.guarded, ih.2.1]
  | ex x g ih =>
    refine ⟨by simp [Formula.guarded, Formula.guardedK, ih.2.2], fun xs => by simp [allBlock, allBlockK],
      fun xs => by simp [exBlock, exBlockK, ih.2.2]⟩

open Tamarin.Semantics.Formula in
theorem _root_.Tamarin.Semantics.Formula.guarded_eq (φ : Formula) : φ.guarded = φ.guardedK := (guarded_eq_all φ).1

/-! ## The fragment -/

open Tamarin.Semantics.Formula in
def _root_.Tamarin.Semantics.Formula.inFragmentK (sig : Signature) (φ : Formula) : Bool :=
  (!φ.hasSubterm || subtermInFragment sig) && φ.free.isEmpty && φ.guardedK &&
  φ.terms.all (fun t => Term.declared sig t && Term.irreducible sig t) &&
  φ.actions.all (fun fa => fa.name != "KU" && fa.name != "KD" &&
    (fa.name != "K" || (fa.args.length == 1 && !fa.persistent)))

open Tamarin.Semantics.Formula in
theorem _root_.Tamarin.Semantics.Formula.inFragment_eq (sig : Signature) (φ : Formula) : φ.inFragment sig = φ.inFragmentK sig := by
  simp [Formula.inFragment, Formula.inFragmentK, Formula.guarded_eq]

open Tamarin.Semantics.Formula in
def _root_.Tamarin.Semantics.Formula.fragmentIssueK (sig : Signature) (φ : Formula) : Option String :=
  if φ.hasSubterm && !subtermInFragment sig then some (subtermIssue sig)
  else if !φ.free.isEmpty then some "free variables"
  else if !φ.guardedK then some "not guarded"
  else if !φ.terms.all (Term.declared sig) then some "undeclared function symbol"
  else if !φ.terms.all (Term.irreducible sig) then some "reducible function symbol"
  else if !φ.inFragmentK sig then some "reserved action"
  else none

open Tamarin.Semantics.Formula in
theorem _root_.Tamarin.Semantics.Formula.fragmentIssue_eq (sig : Signature) (φ : Formula) :
    φ.fragmentIssue sig = φ.fragmentIssueK sig := by
  simp only [Formula.fragmentIssue, Formula.fragmentIssueK, Formula.guarded_eq,
    Formula.inFragment_eq]

def _root_.Tamarin.Semantics.Signature.subtermConvergentK (sig : Signature) : Bool :=
  sig.rules.all (Equation.subtermConvergentK sig.rules)

theorem _root_.Tamarin.Semantics.Signature.subtermConvergent_eq (sig : Signature) : sig.subtermConvergent = sig.subtermConvergentK := by
  have h : Equation.subtermConvergent sig.rules = Equation.subtermConvergentK sig.rules :=
    funext (Equation.subtermConvergent_eq_K sig.rules)
  simp only [Signature.subtermConvergent, Signature.subtermConvergentK, h]

def sigInFragmentK (sig : Signature) : Bool :=
  natInFragment sig && dhInFragment sig && acInFragment sig && (sig.subtermConvergentK || rulesStable sig.rules) &&
    sig.derivedFollow &&
    rhsDeclared sig && destrInFragment sig && multisetInFragment sig && xorInFragment sig

theorem sigInFragment_eq (sig : Signature) : sigInFragment sig = sigInFragmentK sig := by
  simp [sigInFragment, sigInFragmentK, Signature.subtermConvergent_eq]

open Tamarin.Semantics.Rule in
def _root_.Tamarin.Semantics.Rule.inFragmentK (sig : Signature) (ru : Rule) : Bool :=
  let facts := ru.premises ++ ru.actions ++ ru.conclusions
  facts.all (fun f => Term.declaredList sig f.args) &&
  ru.premises.all (fun f => f.name != "Fr" || (!f.persistent && match f.args with
    | [.var v] => v.sort != .pub && v.sort != .nat
    | _ => false)) &&
  ru.premises.all (fun f => f.name != "In" || (!f.persistent && f.args.length == 1)) &&
  ru.conclusions.all (fun f => f.name != "Out" || (!f.persistent && f.args.length == 1)) &&
  ru.premises.all (fun f => f.name != "Out" && !reservedName f.name) &&
  ru.conclusions.all (fun f => f.name != "Fr" && f.name != "In" && !reservedName f.name) &&
  ru.actions.all (fun f => !reservedName f.name)

open Tamarin.Semantics.Rule in
theorem _root_.Tamarin.Semantics.Rule.inFragment_eq (sig : Signature) (ru : Rule) : ru.inFragment sig = ru.inFragmentK sig := by
  unfold Rule.inFragment Rule.inFragmentK
  try rfl

open Tamarin.Semantics.Theory in
/-- `Theory.fragmentReport`, first component, with the versions above. -/
def _root_.Tamarin.Semantics.Theory.fragmentFailsK (T : Theory) : List String :=
  let badRules := T.rules.filter fun ru => !ru.inFragmentK T.sig
  let badRestrs := T.restrictions.filterMap (Formula.fragmentIssueK T.sig)
  let parts : List (String × Bool) :=
    [(if !natInFragment T.sig then
        "natural numbers with an equation that mentions %1 or %+, or with a function symbol named %1 or %+"
      else if !dhInFragment T.sig then
        "Diffie-Hellman or bilinear pairing with an equation that mentions one of their symbols, their symbols not declared as the built-ins declare them, or a user-defined AC symbol with the name of one"
      else if !acInFragment T.sig then
        "user-defined AC symbols with an equation that mentions one, or one not declared as the fragment asks"
      else if !(T.sig.subtermConvergentK || rulesStable T.sig.rules) then
        "equations not subterm-convergent, and rewriting at the root does not give normal forms"
      else if !T.sig.derivedFollow then
        "a derived rule that does not follow from the equations of the theory"
      else if !rhsDeclared T.sig then "equations with undeclared function symbols"
      else if !multisetInFragment T.sig then
        "multisets with an equation that mentions +, or + not declared as the built-in declares it"
      else if !xorInFragment T.sig then
        "exclusive or with an equation that mentions XOR or rewrites zero, or XOR and zero not declared as the built-in declares them"
      else if !derivedNoDestr T.sig then "a destructor with a derived rule"
      else "destructors over reducible symbols or with undeclared symbols in equations",
       sigInFragmentK T.sig),
     ("rules " ++ ", ".intercalate (badRules.map (·.name)), badRules.isEmpty),
     ("restrictions: " ++ ", ".intercalate badRestrs.eraseDups, badRestrs.isEmpty)]
  (parts.filter (!·.2)).map (·.1)

open Tamarin.Semantics.Theory in
theorem _root_.Tamarin.Semantics.Theory.fragmentFailsK_eq (T : Theory) : T.fragmentReport.1 = T.fragmentFailsK := by
  have hr : (fun ru => !Rule.inFragment T.sig ru) = (fun ru => !Rule.inFragmentK T.sig ru) := by
    funext ru; rw [Rule.inFragment_eq]
  have hi : Formula.fragmentIssue T.sig = Formula.fragmentIssueK T.sig := by
    funext φ; rw [Formula.fragmentIssue_eq]
  simp only [Theory.fragmentReport, Theory.fragmentFailsK, hr, hi, sigInFragment_eq,
    Signature.subtermConvergent_eq]

end TamarinDyLean
