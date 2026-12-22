import Tamarin.Semantics.BuiltinEquationalTheories

/-! # The subterm relation `<<`

The Tamarin book introduces `<<` (also written `⊏`) with the natural numbers, in
the chapter “Built-in Equational Theories for Common Operators”, §“Numbers and
counters”, as “a less-than relation”. Tamarin accepts `s << t` for any two terms
of a formula, and there it means that `s` is a strict subterm of `t`. The book
does not define this relation. We follow the paper by Cremers, Jacomme, and
Lukert, “Subterm-based proof techniques for improving the automation and scope
of security protocol analysis” (CSF 2023, ePrint 2022/1130), §3.1.

The relation compares normal forms, modulo the AC axioms of the theory. Similar
to the strict subterm interpretation, on numbers it is the strict order: `%1 <<
%1 %+ %1`.
-/

namespace Tamarin.Semantics

variable {FreshValue PublicConstant : Type}

/-- A proper syntactic subterm occurs strictly below the root (Definition 1). -/
inductive SubSynt : Msg FreshValue PublicConstant → Msg FreshValue PublicConstant → Prop
  | arg {f : FunctionSymbolName} {args : List (Msg FreshValue PublicConstant)} {t : Msg FreshValue PublicConstant} : t ∈ args → SubSynt t (.app f args)
  | trans {a b c : Msg FreshValue PublicConstant} : SubSynt a b → SubSynt b c → SubSynt a c

/-- Modulo AC, `x + y` is a subterm of `y + (z + x)` (Definition 3). -/
def SubAC (AC : List Equation) (s t : Msg FreshValue PublicConstant) : Prop :=
  ∃ s' t', EqE AC s' s ∧ EqE AC t' t ∧ SubSynt s' t'

/-- The left-hand patterns that exclude a message from normal form. -/
def Signature.redexPatterns (sig : Signature) : List EquationTerm :=
  sig.rewriteRules.map Equation.lhs

/-- `m` is in normal form if no rewrite rule of the theory applies to it
  anywhere. No structurally equivalent representative (equal to `m` modulo
  `acEquations`) may contain an instance of a redex pattern, including at the
  root. The redex patterns are the left-hand sides of the equations in
  `rewriteRules`. -/
def NormalForm (sig : Signature) (m : Msg FreshValue PublicConstant) : Prop :=
  ∀ m', EqE sig.acEquations m m' → ∀ u, (u = m' ∨ SubSynt u m') →
    ∀ p ∈ sig.redexPatterns, ∀ θ : Nat → Msg FreshValue PublicConstant, u ≠ p.inst θ

/-- A representative of `m` in normal form must be built from the signature.
This excludes malformed candidates such as a unary application of a binary symbol. -/
def IsNormalFormOf (sig : Signature) (m n : Msg FreshValue PublicConstant) : Prop :=
  n.Built sig ∧ EqE sig.equations m n ∧ NormalForm sig n

/-- Definition 4 compares normal forms. Otherwise `x XOR x = zero` would make every `x`
a subterm of `zero`. On numbers this gives strict order, e.g. `%1 << %1 %+ %1` (§3.2). -/
def Subterm (sig : Signature) (s t : Msg FreshValue PublicConstant) : Prop :=
  ∃ s' t', IsNormalFormOf sig s s' ∧ IsNormalFormOf sig t t' ∧ SubAC sig.acEquations s' t'

end Tamarin.Semantics
