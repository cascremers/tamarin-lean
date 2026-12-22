/-
  Certifying Tamarin's proofs, theories with C and AC symbols: the fragment of signatures
  with AC symbols that have no rewrite rules.

  `sigCertOk` (`Cert/Fragment.lean`) excludes every algorithmic built-in and every AC symbol.
  `sigCertBOk` is that check without the two exclusions that concern axioms alone: it admits
  the built-in `multiset` and declared AC symbols without a unit, whose only equations are
  the AC axioms, and as destructors the element destructors of declared AC symbols
  (`destructorsElem`: the equation `d(f(x, y)) = x` of an element destructor is not an
  equation of the theory, it gives the attacker's rule `Elem_f`). It still excludes exclusive or, Diffie-Hellman, bilinear pairing, natural
  numbers and AC symbols with a unit (their rewrite rules apply modulo the axioms, and
  Tamarin has deduction rules and normal-form conditions of their own for them), and it asks
  in addition that no stated equation mentions an AC symbol (`rulesAvoid`), so that rewriting
  with the stated equations and equality modulo the axioms do not overlap at a root.

  In addition to subterm results, `rebuiltResult` admits a new result built from
  irreducible symbols, or a result independently checked to be stable without
  axioms. Each has a corresponding rule in the standard deduction (`resultRules`).

  `SigCertB` is its propositional form (`sigCertB_of_ok`). `SigCert.toB`: the checker's
  fragment is an instance without `multiset` and AC symbols. In the larger fragment the rewrite
  rules are the stated equations (`SigCertB.rewriteRules_eq`), the equations of the theory
  are these and the axioms (`SigCertB.equations_eq`), and the axioms are those of
  `sigSyms sig` (`sigAxioms`, `Cert/AC/Canon.lean`).

  The normal-form theorem (`normalFormHypMod_holds`, `Cert/NormalForm/Main.lean`) is stated
  for `SigCertB`. `sigCertBOk` is a hypothesis of the certificate theorems of
  `Cert/Algebra/Main.lean` (`holds_of_certS_ac_computed`); the facts about its equational
  theory are in `Cert/AC/Facts.lean` and `Cert/Algebra/Canonical.lean`.
-/
import TamarinCertCore.Deduction
import TamarinCertCore.AC.Canon
import TamarinShared.Equations.DerivedRules

namespace Tamarin.Cert

open Tamarin.Semantics

set_option linter.unusedSimpArgs false

mutual
/-- The equation term applies none of the function symbols `N`. -/
def avoidsSyms (N : List FunctionSymbolName) : EquationTerm → Bool
  | .var _ => true
  | .app g ps => !N.contains g && avoidsSymsList N ps
  | .fresh n => nomatch n
  | .pub p => nomatch p
def avoidsSymsList (N : List FunctionSymbolName) : List EquationTerm → Bool
  | [] => true
  | p :: ps => avoidsSyms N p && avoidsSymsList N ps
end

/-- No stated equation applies an AC or commutative symbol. -/
def rulesAvoid (sig : Signature) : Bool :=
  sig.rules.all fun e =>
    avoidsSyms (acNames sig ++ cNames sig) e.lhs && avoidsSyms (acNames sig ++ cNames sig) e.rhs

/-- The destructors are element destructors of declared AC symbols, and no stated equation
    applies one: every destructor `d` is the element destructor of a declared AC symbol
    (`ACSym.elem`: the equation `d(f(x, y)) = x`, which is not among the stated equations and
    gives the attacker the rule `Elem_f` only), and neither side of a stated equation applies
    a destructor. Then no stated equation gives a destructor rule (`destKRules`), and the
    symbols of the stated equations are not destructors. -/
def destructorsElem (sig : Signature) : Bool :=
  sig.destructors.all (fun d => sig.ac.any (fun s => s.elem == some d)) &&
  sig.rules.all fun e => avoidsSyms sig.destructors e.lhs && avoidsSyms sig.destructors e.rhs

/-- With no axioms the first matching rule of a stable table gives a normal
    result. All derived equations must follow from the original ones, and
    introduce no additional redexes. -/
def orderedResults (sig : Signature) : Bool :=
  !sig.derived.isEmpty && sig.acEquations.isEmpty && sig.derivedFollow && sig.derivedRedexOfStated && rulesStable sig.rules

/-- A non-subterm result with variables bound by the left-hand side. Constructor
    results are normal under normal substitutions. Without axioms we can also
    check a reducible result by placing its equation first in `rulesStable`.
    A completed table can instead use its first matching rule (`orderedResults`).
    The separate overlap and convergence checks of the algebra still apply. -/
def rebuiltResult (sig : Signature) (e : Equation) : Bool :=
  (match e.lhs with | .app _ _ => true | .var _ => false) &&
    !e.rhs.vars.isEmpty && (occurrences e.lhs.toTerm e.rhs.toTerm).isEmpty &&
    e.rhs.vars.all e.lhs.vars.contains &&
    ((resultPath sig e).isSome || jointResult sig e.lhs.toTerm e.rhs.toTerm) &&
    (Term.irreducible sig e.rhs.toTerm ||
      (sig.acEquations.isEmpty && sig.rewriteRules.contains e && rulesStable (e :: sig.rewriteRules)) ||
      orderedResults sig)

def certifiedResults (sig : Signature) : Bool :=
  sig.rules.all fun e => e.subtermConvergent sig.rules || rebuiltResult sig e

theorem rebuiltResult_spec {sig : Signature} {e : Equation} (h : rebuiltResult sig e = true) :
    (∃ f ps, e.lhs = .app f ps) ∧ e.rhs.vars ≠ [] ∧
    (occurrences e.lhs.toTerm e.rhs.toTerm).isEmpty = true ∧
    (∀ n ∈ e.rhs.vars, n ∈ e.lhs.vars) ∧
    ((resultPath sig e).isSome = true ∨ jointResult sig e.lhs.toTerm e.rhs.toTerm = true) ∧
    ((Term.irreducible sig e.rhs.toTerm = true ∨
      (sig.acEquations = [] ∧ e ∈ sig.rewriteRules) ∧ rulesStable (e :: sig.rewriteRules) = true) ∨
        orderedResults sig = true) := by
  simp only [rebuiltResult, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true,
    List.contains_iff_mem, Bool.or_eq_true] at h
  obtain ⟨⟨⟨⟨⟨hl, hv⟩, ho⟩, hb⟩, hp⟩, hi⟩ := h
  refine ⟨?_, by simpa using hv, ho, hb, hp, hi.imp_left fun h =>
    h.imp_right fun q => ⟨⟨List.isEmpty_iff.1 q.1.1, q.1.2⟩, q.2⟩⟩
  split at hl
  · exact ⟨_, _, by assumption⟩
  · cases hl

/-- **The fragment of signatures with AC symbols without rewrite rules**: `sigCertOk` without
    the exclusion of `multiset` and of declared AC symbols without a unit, and with the
    element destructors of declared AC symbols as the only destructors (`destructorsElem`);
    no stated equation applies an AC symbol. Non-subterm results must pass `rebuiltResult`.
    The numeric addition symbol cannot double as an element destructor's AC operator. -/
def graphSigOk (sig : Signature) : Bool :=
  !sig.dh && !sig.xor && !sig.bp && (!sig.nat || !((elemSyms sig).contains BuiltinConstant.natPlus)) && sig.ac.all (fun s => s.unit.isNone) &&
  rulesAvoid sig &&
  (sig.derived.isEmpty || orderedResults sig) && destructorsElem sig &&
  certifiedResults sig && rhsDeclared sig && noNumHead sig

/-- What `graphSigOk` says, as propositions. -/
structure GraphSig (sig : Signature) : Prop where
  dh : sig.dh = false
  xor : sig.xor = false
  bp : sig.bp = false
  noNatElem : sig.nat = true → BuiltinConstant.natPlus ∉ elemSyms sig
  acUnit : ∀ s ∈ sig.ac, s.unit = none
  avoid : ∀ r ∈ sig.rules, avoidsSyms (acNames sig ++ cNames sig) r.lhs = true ∧
    avoidsSyms (acNames sig ++ cNames sig) r.rhs = true
  derived : sig.derived = [] ∨ orderedResults sig = true
  destrElem : ∀ d ∈ sig.destructors, ∃ s ∈ sig.ac, s.elem = some d
  destrAvoid : ∀ r ∈ sig.rules, avoidsSyms sig.destructors r.lhs = true ∧
    avoidsSyms sig.destructors r.rhs = true
  sc : ∀ r ∈ sig.rules, r.subtermConvergent sig.rules = true ∨ rebuiltResult sig r = true
  rhs : ∀ r ∈ sig.rules, EquationTerm.declaredB sig r.rhs = true
  numHead : ∀ r ∈ sig.rules, ∀ f ps, r.lhs = .app f ps →
    f ≠ BuiltinConstant.natOne ∧ f ≠ BuiltinConstant.natPlus

theorem graphSig_of_ok {sig : Signature} (h : graphSigOk sig = true) : GraphSig sig := by
  simp only [graphSigOk, destructorsElem, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_iff,
    certifiedResults, Bool.or_eq_true, rhsDeclared, noNumHead, rulesAvoid,
    List.all_eq_true, List.any_eq_true, beq_iff_eq, Option.isNone_iff_eq_none] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hdh, hxor⟩, hbp⟩, hnat⟩, hac⟩, hav⟩, hder⟩, hdel, hdav⟩, hsc⟩, hrd⟩, hnn⟩ := h
  refine ⟨hdh, hxor, hbp, ?_, hac, hav, hder, hdel, hdav, hsc, hrd, ?_⟩
  · intro hn
    simpa [hn] using hnat
  · intro r hr f ps hl
    have := hnn r hr
    rw [hl] at this
    simpa using this

/-- The algebra-backed checker additionally needs a signature without sorted numerals. -/
def sigCertBOk (sig : Signature) : Bool := !sig.nat && graphSigOk sig

structure SigCertB (sig : Signature) : Prop extends GraphSig sig where
  nat : sig.nat = false

theorem sigCertB_of_ok {sig : Signature} (h : sigCertBOk sig = true) : SigCertB sig := by
  simp only [sigCertBOk, Bool.and_eq_true, Bool.not_eq_true'] at h
  exact ⟨graphSig_of_ok h.2, h.1⟩

mutual
theorem avoidsSyms_nil : ∀ p : EquationTerm, avoidsSyms [] p = true
  | .var _ => rfl
  | .app g ps => by simp [avoidsSyms, avoidsSymsList_nil ps]
theorem avoidsSymsList_nil : ∀ ps : List EquationTerm, avoidsSymsList [] ps = true
  | [] => rfl
  | p :: ps => by simp [avoidsSymsList, avoidsSyms_nil p, avoidsSymsList_nil ps]
end

/-- **The checker's fragment is the instance without `multiset` and AC symbols.** -/
theorem SigCert.toB {sig : Signature} (h : SigCert sig) : SigCertB sig := by
  have hsyms := sigSyms_free h.multiset h.xor h.dh h.nat h.ac
  simp only [sigSyms] at hsyms
  refine ⟨⟨h.dh, h.xor, h.bp, by simp [h.nat], by simp [h.ac], ?_, .inl h.derived, by simp [h.destructors], ?_,
    fun r hr => .inl (h.sc r hr), h.rhs, h.numHead⟩, h.nat⟩
  · intro r _
    rw [hsyms.1, hsyms.2]
    exact ⟨avoidsSyms_nil _, avoidsSyms_nil _⟩
  · intro r _
    rw [h.destructors]
    exact ⟨avoidsSyms_nil _, avoidsSyms_nil _⟩

/-- A term that avoids the symbols `N` applies none of them at the root. -/
theorem avoidsSyms_root {N : List FunctionSymbolName} {g : FunctionSymbolName} {ps : List EquationTerm}
    (h : avoidsSyms N (.app g ps) = true) : N.contains g = false := by
  simp only [avoidsSyms, Bool.and_eq_true, Bool.not_eq_true'] at h; exact h.1

/-- No stated equation gives a destructor rule: no left-hand side applies a destructor. -/
theorem GraphSig.destKRules_eq {sig : Signature} (h : GraphSig sig) : destKRules sig = [] := by
  simp only [destKRules, List.filterMap_eq_nil_iff]
  intro e he
  have he' : e ∈ sig.rules := Signature.stated_sub he
  split
  · rename_i f ps hl
    have := (h.destrAvoid e he').1
    rw [hl] at this
    rw [avoidsSyms_root this]
    rfl
  · rfl

namespace GraphSig

variable {sig : Signature}

/-- Every stated equation rewrites an application. -/
theorem lhsApp (h : GraphSig sig) {r : Equation} (hr : r ∈ sig.rules) :
    ∃ g ps, r.lhs = .app g ps :=
  (h.sc _ hr).elim (fun hs => (Equation.subtermConvergent_spec hs).1)
    (fun hc => (rebuiltResult_spec hc).1)

/-- The rewrite rules are the stated equations: the AC symbols have none. -/
theorem rewriteRules_eq (h : GraphSig sig) : sig.rewriteRules = sig.stated := by
  have hu : sig.ac.flatMap acSymRewriteRules = [] := by
    rw [List.flatMap_eq_nil_iff]
    intro s hs
    simp [acSymRewriteRules, h.acUnit s hs]
  simp [Signature.rewriteRules, h.xor, h.dh, hu]

/-- **The equations of the theory are its stated equations and the axioms of its AC
    symbols.** -/
theorem equations_eq (h : GraphSig sig) : sig.equations = sig.stated ++ sig.acEquations := by
  have hu : ∀ l : List ACSym, (∀ s ∈ l, s.unit = none) →
      l.flatMap (fun s => acEqs s.name ++ acSymRewriteRules s) = l.flatMap (fun s => acEqs s.name) := by
    intro l hl
    induction l with
    | nil => rfl
    | cons s l ih =>
      rw [List.flatMap_cons, List.flatMap_cons, ih (fun t ht => hl t (by simp [ht]))]
      simp [acSymRewriteRules, hl s (by simp)]
  simp [Signature.equations, Signature.acEquations, h.xor, h.dh,
    hu sig.ac h.acUnit]

theorem rewrite_sub (h : GraphSig sig) {e : Equation} (he : e ∈ sig.rewriteRules) : e ∈ sig.rules :=
  Signature.stated_sub (h.rewriteRules_eq ▸ he)

theorem follows (h : GraphSig sig) : sig.derivedFollow = true := by
  rcases h.derived with h | h
  · exact sig.derivedFollow_of_derived_nil h
  · simp only [orderedResults, Bool.and_eq_true] at h
    exact h.1.1.2

end GraphSig

end Tamarin.Cert
