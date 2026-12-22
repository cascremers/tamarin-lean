/-
  Proof of design document §15.5 for destructors (D238, D239): the book's deconstruction
  rules (`destKRules`, `Tamarin/Semantics/MessageDeduction.lean`) against the DSL's attacker, which applies a
  destructor where an equation rewrites at the root (`Signature.canApply`).

  The semantics applies the deconstruction rule of `f(p1, …, pn) = r` to known messages that
  are, modulo `E`, instances of `p1, …, pn`. The DSL matches `p1, …, pn` against the normal
  forms of the known values. The two agree when `p1, …, pn` are built from irreducible
  symbols: then the normal form of an instance is the instance of the normal forms
  (`nf_inst_irreducible`; `SigFragment.destr_reduces` shows it for the canonical forms of
  `Signatures.lean`), so it matches. This is the fragment's condition `destrInFragment`.

  This file has what does not depend on how values are computed: the fragment's conditions
  on destructors, the deconstruction rules as rules of the semantics, and the normal forms of
  instances of constructor patterns. `Signatures.lean` derives from them the two properties of
  `SigOK` about destructors (`SigFragment.destr_match`, `SigFragment.destr_reduces`).
-/
import Tamarin.Semantics.MessageDeduction
import TamarinDyLean.Correspondence.Values

set_option linter.unusedSectionVars false

namespace TamarinDyLean
open Tamarin Tamarin.Semantics

open DY

/-! ## The fragment's conditions -/

section Conditions

/-- With destructors, the right-hand sides of the equations are declared. -/
theorem destr_rhs {sig : Signature} (h : destrInFragment sig = true) (hd : sig.destructors ≠ [])
    {e : Equation} (he : e ∈ sig.rules) : EquationTerm.declaredB sig e.rhs = true := by
  simp only [destrInFragment, Bool.or_eq_true, List.isEmpty_iff, List.all_eq_true,
    Bool.and_eq_true] at h
  rcases h with h | h
  · exact absurd h hd
  · exact (h.1 e he).1

/-- The arguments of an equation with a destructor at the root are irreducible patterns. -/
theorem destr_args {sig : Signature} (h : destrInFragment sig = true) {e : Equation}
    (he : e ∈ sig.rules) {f : String} {ps : List EquationTerm} (hl : e.lhs = .app f ps)
    (hf : sig.destructors.contains f = true) : ∀ p ∈ ps, EquationTerm.irreducibleB sig p = true := by
  rw [← EquationTerm.irreducibleListB_iff]
  simp only [destrInFragment, Bool.or_eq_true, List.isEmpty_iff, List.all_eq_true,
    Bool.and_eq_true] at h
  rcases h with h | h
  · rw [h] at hf; simp at hf
  · have := (h.1 e he).2
    rw [hl] at this
    simp only [Bool.or_eq_true, Bool.not_eq_true'] at this
    rcases this with h1 | h1
    · rw [hf] at h1; cases h1
    · exact h1

/-- A rule of the signature with a destructor at the root is an equation that the theory
    states, and not a derived rule. So the deconstruction rules of the book's attacker
    (`destKRules`), which come from the stated equations, are those of all rules of the
    signature (`destKRules_eq`). -/
theorem destr_stated {sig : Signature} (h : destrInFragment sig = true) {e : Equation}
    (he : e ∈ sig.rules) {f : String} {ps : List EquationTerm} (hl : e.lhs = .app f ps)
    (hf : sig.destructors.contains f = true) : e ∈ sig.stated := by
  refine List.mem_filter.2 ⟨he, decide_eq_true fun hd => ?_⟩
  simp only [destrInFragment, derivedNoDestr, Bool.or_eq_true, List.isEmpty_iff,
    List.all_eq_true, Bool.and_eq_true] at h
  rcases h with h | h
  · rw [h] at hf; simp at hf
  · have hnd : (!sig.destructors.contains f) = true := by
      have := h.2 e hd
      rw [hl] at this
      exact this
    rw [hf] at hnd
    cases hnd

private theorem filterMap_congr {α β : Type} {f g : α → Option β} :
    ∀ {l : List α}, (∀ a ∈ l, f a = g a) → l.filterMap f = l.filterMap g
  | [], _ => rfl
  | a :: l, h => by
    rw [List.filterMap_cons, List.filterMap_cons, h a (by simp),
      filterMap_congr fun b hb => h b (by simp [hb])]

/-- **The deconstruction rules are those of all rules of the signature**: with the fragment's
    condition on destructors, no derived rule gives a deconstruction rule, so it makes no
    difference that `destKRules` ranges over the equations that the theory states. -/
theorem destKRules_eq {sig : Signature} (h : destrInFragment sig = true) :
    destKRules sig = sig.rules.filterMap fun e => match e.lhs with
      | .app f ps =>
        if sig.destructors.contains f && sig.isPublic f ps.length then some (destKRule f ps e.rhs)
        else none
      | .var _ => none := by
  unfold destKRules Signature.stated
  rw [List.filterMap_filter]
  apply filterMap_congr
  intro e he
  cases hl : e.lhs using EquationTerm.cases with
  | var n => simp
  | app f ps =>
    by_cases hc : (sig.destructors.contains f && sig.isPublic f ps.length) = true
    · have hst := destr_stated h he hl (Bool.and_eq_true_iff.1 hc).1
      rw [ite_eq_left_of_eq_true _ _ (eq_true (List.mem_filter.1 hst).2)]
    · simp only [Bool.eq_false_iff.2 hc, Bool.false_eq_true, ↓reduceIte, ite_self]

/-- A deconstruction rule is that of an equation of a public destructor. -/
theorem mem_destKRules {sig : Signature} {ru : Rule} (h : ru ∈ destKRules sig) :
    ∃ e ∈ sig.rules, ∃ (f : String) (ps : List EquationTerm), e.lhs = .app f ps ∧
      sig.destructors.contains f = true ∧ sig.isPublic f ps.length = true ∧
      ru = destKRule f ps e.rhs := by
  obtain ⟨e, he, hm⟩ := List.mem_filterMap.1 h
  have he := Signature.stated_sub he
  cases hl : e.lhs using EquationTerm.cases with
  | var n => simp [hl] at hm
  | app f ps =>
    simp only [hl] at hm
    split at hm
    · next hc =>
      cases hm
      simp only [Bool.and_eq_true] at hc
      exact ⟨e, he, f, ps, hl, hc.1, hc.2, rfl⟩
    · cases hm

end Conditions

/-! ## Patterns as terms of rules -/

section EquationTerms

variable {FN PN : Type} [DecidableEq FN] [DecidableEq PN]

theorem eqVar_inj {m n : Nat} (h : equationVar m = equationVar n) : m = n := by
  simp only [equationVar, Var.mk.injEq, and_true] at h
  have h' : toString m = toString n := (String.append_right_inj _).1 h
  exact Nat.repr_injective h'

/-- The instance of a side of an equation, as a term of a rule. -/
theorem EquationTerm.term_inst [PubConst PN] (θ : GSubst FN PN) :
    ∀ p : EquationTerm, p.term.inst θ = p.inst (fun n => θ (equationVar n)) := by
  intro p
  induction p using EquationTerm.ind with
  | hvar n => simp [EquationTerm.term_var, Term.inst_var, EquationTerm.inst_var]
  | happ f ps ih =>
    simp only [EquationTerm.term_app, Term.inst_app, EquationTerm.inst_app, List.map_map]
    congr 1
    exact List.map_congr_left (fun p hp => by simpa using ih p hp)

/-- An application of an irreducible symbol is in root normal form. -/
theorem rootNf_irreducible {sig : Signature} {g : String} (hg : isReducible sig g = false)
    (args : List (Msg FN PN)) : rootNf sig.rules g args = .app g args := by
  unfold rootNf
  have : sig.rules.findSome? (fun r => r.grewrite? g args) = none := by
    rw [List.findSome?_eq_none_iff]
    intro r hr
    unfold Equation.grewrite?
    cases hl : r.lhs using EquationTerm.cases with
    | var n => rfl
    | app g' ps =>
      have : g' ≠ g := by
        intro e; subst e
        simp only [isReducible, Bool.or_eq_false_iff, List.any_eq_false] at hg
        have := hg.1.1 r hr
        simp [hl] at this
      simp [this]
  rw [this]

/-- **Normal forms of instances of constructor patterns.** For a pattern built from
    irreducible symbols, the normal form of an instance is the instance of the normal forms. -/
theorem nf_inst_irreducible {sig : Signature} (θ : Nat → Msg FN PN) :
    ∀ p : EquationTerm, EquationTerm.irreducibleB sig p = true →
      nf sig.rules (p.inst θ) = p.inst (fun n => nf sig.rules (θ n)) := by
  intro p
  induction p using EquationTerm.ind with
  | hvar n => intro _; simp [EquationTerm.inst_var]
  | happ g ps ih =>
    intro h
    simp only [EquationTerm.irreducibleB, Bool.and_eq_true, Bool.not_eq_true'] at h
    have hps := (EquationTerm.irreducibleListB_iff ps).1 h.2
    rw [EquationTerm.inst_app, nf_app, EquationTerm.inst_app, List.map_map, rootNf_irreducible h.1]
    congr 1
    exact List.map_congr_left (fun p hp => by simpa using ih p hp (hps p hp))

end EquationTerms

/-! ## The DSL's test, on values of messages -/

section Reduces

variable [Bytes.Def] [Bytes.Has AppF]
variable [Bytes.Has Literal.BytesPart.Functor] [Bytes.Has Random.BytesPart.Functor]
variable {sig : Signature} {ν : FV → FV}

theorem reduces_of_rewrite {f : String} {args : List Bytes} {e : Equation} (he : e ∈ sig.rules)
    {b : Bytes} (h : e.rewrite? f args = some b) : sig.reduces f args = true := by
  unfold Signature.reduces
  cases hf : sig.rules.findSome? (fun r => r.rewrite? f args) with
  | some _ => rfl
  | none =>
    rw [List.findSome?_eq_none_iff] at hf
    rw [hf e he] at h; cases h

end Reduces

end TamarinDyLean
