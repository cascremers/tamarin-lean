import Lean.Elab.BuiltinTerm

/-! # Terms

For the term definitions we directly follow the Tamarin book, i.e., the chapter “Foundations of Protocol Modeling in Tamarin”,
§“Terms”.

The book introduces the subsorts fr and pub in this chapter, but only much later
defines the built-in `natural-numbers` (chapter “Built-in Equational Theories
for Common Operators”, §“Numbers and counters”) as another sub-type of Msg. Here
we make numbers part of the core term language. A theory can use them only with
the built-in (`Signature.nat`).
-/

namespace Tamarin.Semantics

/-! ## Sorts -/

/-- The top sort *msg* and its incomparable subsorts *fr* (`fresh`), *pub* and *nat*. -/
inductive MSort where
  | msg
  | fresh
  | pub
  | nat
  deriving DecidableEq, Repr

/-! ## Fresh values and public constants

For the two subsorts fr and pub, we assume two countably infinite sets of
values. As in the book, we don't fix the concrete types for these sets, and we
take them as parameters for the semantics: `FreshValue` and `PublicConstant`.
-/

/-- Interprets a quoted constant `'c'` in the chosen public domain. -/
class PubConst (PublicConstant : Type) where
  /-- The public constant that the text `c` of a quoted constant `'c'` denotes. Tamarin takes
  constants with different texts to be different, so `const` must be injective for the
  semantics to agree with Tamarin (see `Holds`, in `Restrictions.lean`). -/
  const : String → PublicConstant

/-! ## Variables

Note that variables of a rule are local to that rule.
-/

/-- We write `x` for a message variable, `~x` for fresh, `$x` for public and `%x` for nat. -/
structure Var where
  /-- The name without the prefix that marks the sort. -/
  name : String
  /-- The sort. Two variables with the same name and different sorts are different variables. -/
  sort : MSort
  deriving DecidableEq, Repr

/-! ## Function symbols

In general, function symbols model the application of publicly known functions
or algorithms. They have a name and an arity, which is the expected number of
arguments. A theory declares them, as in `functions: H/1`. Additionally, some
functions can be declared private, e.g., `function: F/2[private]`: they can be
used in rules, but not by the adversary.

A constant such as `one` is a function symbol of arity zero, and the addition `x
%+ y` of numbers is a function symbol of arity two. Some symbols have a
shorthand. The pair `<a, b>` is `pair(a, b)`, and `<a, b, c>` is `pair(a,
pair(b, c))`.
-/

def FunctionSymbolName := String

/-- The function symbol with this name. `FunctionSymbolName` is irreducible, so a computed
string becomes a name only through this constructor. -/
@[match_pattern] abbrev FunctionSymbolName.mk (text : String) : FunctionSymbolName := text
/-- The name as text, for printing and for building names of rules. -/
abbrev FunctionSymbolName.text (f : FunctionSymbolName) : String := f

instance : DecidableEq FunctionSymbolName := (inferInstance : DecidableEq String)
instance : BEq FunctionSymbolName := (inferInstance : BEq String)
instance : LawfulBEq FunctionSymbolName := (inferInstance : LawfulBEq String)
instance : Repr FunctionSymbolName := (inferInstance : Repr String)
instance : Inhabited FunctionSymbolName := (inferInstance : Inhabited String)
instance : ToString FunctionSymbolName := ⟨FunctionSymbolName.text⟩

attribute [irreducible] FunctionSymbolName

open Lean Elab Term in
/-- Accept a quoted symbol such as `"senc"` in hand-written and generated terms.
    Computed strings require an explicit constructor at the syntax boundary. -/
@[term_elab str] def elabFunctionSymbolLiteral : TermElab := fun stx expected? => do
  let some expected := expected? | throwUnsupportedSyntax
  unless (← instantiateMVars expected).isConstOf ``FunctionSymbolName do throwUnsupportedSyntax
  let some spelling := stx.isStrLit? | throwUnsupportedSyntax
  return mkApp (mkConst ``FunctionSymbolName.mk) (mkStrLit spelling)

/-! ### Built-in constants

Some built-ins (chapter “Built-in Equational Theories for Common Operators”)
supply constants and symbols that are used in their equations and the semantics
of numbers.
-/

namespace BuiltinConstant

/-- The natural-number constant `%1`. -/
@[simp] abbrev natOne : FunctionSymbolName := "%1"

/-- The binary natural-number addition symbol `%+`. -/
@[simp] abbrev natPlus : FunctionSymbolName := "%+"

/-- The exponent group identity `1`. -/
@[simp] abbrev dhOne : FunctionSymbolName := "one"

/-- The Diffie-Hellman group element fixed by exponentiation. -/
@[simp] abbrev dhNeutral : FunctionSymbolName := "DH_neutral"

/-- The identity for exclusive or. -/
@[simp] abbrev xorZero : FunctionSymbolName := "zero"

/-- The result of successful signature verification. -/
@[simp] abbrev signTrue : FunctionSymbolName := "true"

end BuiltinConstant

/-! ## Terms

Terms are built from fresh values, public constants, variables, and function symbols. We use three term-like structures, all instances of `Term` below.
 - `TheoryTerm`: the terms of a theory
 - `Message`: the messages, and
 - `EquationTerm`: terms in equations.
`Term` allows us to define these as instantiations by using parameters for the sets of fresh values, public constants, and variables.
We could replace EquationTerm by TheoryTerm, but EquationTerms' positional variables have some efficiency and checking benefits.
-/

/-- The terms over the fresh values `FreshValue`, the public constants `PublicConstant` and the
variables `Variable`. -/
inductive Term (FreshValue PublicConstant Variable : Type) where
  /-- A fresh value, of sort *fr*. -/
  | fresh (n : FreshValue)
  /-- A public constant, of sort *pub*. -/
  | pub (p : PublicConstant)
  /-- A variable. -/
  | var (x : Variable)
  /-- A function symbol applied to terms. The type does not fix the number of arguments;
  `Msg.Built` (`Substitutions.lean`) holds of the messages that respect the declared arities.
  A number is such an application, of `%1` or `%+`. -/
  | app (f : FunctionSymbolName) (args : List (Term FreshValue PublicConstant Variable))
  deriving Repr

variable {FreshValue PublicConstant Variable : Type}

instance : Inhabited (Term FreshValue PublicConstant Variable) := ⟨.app default []⟩

/-! ## Deciding equality

Two terms are the same when they have the same constructor and the same parts.
`Term.same` tests this, and `Term.same_iff` proves that the test decides
equality, which gives terms `DecidableEq`. Lean cannot derive `DecidableEq`
here, because a term contains a list of terms (`Term` is a nested inductive
type).
-/

section DecidableEq

variable [DecidableEq FreshValue] [DecidableEq PublicConstant] [DecidableEq Variable]

mutual
/-- Two terms are the same: the same constructor with the same parts. -/
def Term.same : (a b : Term FreshValue PublicConstant Variable) → Bool
  | .fresh n, .fresh m => n == m
  | .pub s, .pub t => s == t
  | .var x, .var y => x == y
  | .app f as, .app g bs => f == g && Term.sameList as bs
  | _, _ => false
/-- Two lists of terms are the same. -/
def Term.sameList : (as bs : List (Term FreshValue PublicConstant Variable)) → Bool
  | [], [] => true
  | a :: as, b :: bs => Term.same a b && Term.sameList as bs
  | _, _ => false
end

mutual
/-- `Term.same` decides equality. -/
theorem Term.same_iff : (a b : Term FreshValue PublicConstant Variable) → (a.same b ↔ a = b)
  | .app f as, b => by cases b <;> simp [Term.same, Term.sameList_iff as]
  | .fresh _, b | .pub _, b | .var _, b => by cases b <;> simp [Term.same]
/-- `Term.sameList` decides equality of lists of terms. -/
theorem Term.sameList_iff :
    (as bs : List (Term FreshValue PublicConstant Variable)) → (Term.sameList as bs ↔ as = bs)
  | a :: as, bs => by cases bs <;> simp [Term.sameList, Term.same_iff a, Term.sameList_iff as]
  | [], bs => by cases bs <;> simp [Term.sameList]
end

/-- Two terms are the same, or not, as `Term.same` decides. -/
instance Term.instDecidableEq : DecidableEq (Term FreshValue PublicConstant Variable) :=
  fun a b => decidable_of_iff _ (Term.same_iff a b)

end DecidableEq

/-! We define the variables of a term together with those of a list of terms, so
that Lean’s kernel can compute them. -/

mutual
/-- The variables of a term. Occurrences retain their order and multiplicity. -/
def Term.vars : Term FreshValue PublicConstant Variable → List Variable
  | .fresh _ => []
  | .pub _ => []
  | .var x => [x]
  | .app _ args => Term.varsList args
/-- The variables of a list of terms, from left to right. -/
def Term.varsList : List (Term FreshValue PublicConstant Variable) → List Variable
  | [] => []
  | t :: ts => t.vars ++ Term.varsList ts
end

/- Build the result in front of a suffix so that no intermediate list
    of occurrences needs to be copied. -/
mutual
private def Term.varsOnto : Term FreshValue PublicConstant Variable → List Variable → List Variable
  | .fresh _, tail | .pub _, tail => tail
  | .var x, tail => x :: tail
  | .app _ args, tail => Term.varsListOnto args tail
private def Term.varsListOnto : List (Term FreshValue PublicConstant Variable) → List Variable → List Variable
  | [], tail => tail
  | t :: ts, tail => t.varsOnto (Term.varsListOnto ts tail)
end

private theorem Term.varsOnto_eq (t : Term FreshValue PublicConstant Variable)
    (tail : List Variable) : t.varsOnto tail = t.vars ++ tail := by
  induction t using Term.rec
    (motive_2 := fun ts => ∀ tail, Term.varsListOnto ts tail = Term.varsList ts ++ tail)
    generalizing tail with
  | fresh | pub | var | nil => rfl
  | app _ _ ih => exact ih _
  | cons _ _ ih ihs => simp only [varsListOnto, ih, ihs, varsList, List.append_assoc]

private def Term.collectVars (t : Term FreshValue PublicConstant Variable) := t.varsOnto []
private def Term.collectVarsList (ts : List (Term FreshValue PublicConstant Variable)) :=
  Term.varsListOnto ts []

@[csimp] private theorem Term.vars_eq : @Term.vars = @Term.collectVars := by
  funext F P V t
  simp only [collectVars, varsOnto_eq, List.append_nil]

@[csimp] private theorem Term.varsList_eq : @Term.varsList = @Term.collectVarsList := by
  funext F P V ts
  simpa only [varsOnto, vars, List.append_nil, collectVarsList] using
    (varsOnto_eq (Term.app "" ts) []).symm

/-! ## The terms of a theory
-/

/-- The terms of rules and formulas. -/
abbrev TheoryTerm := Term Empty String Var

/-- The book’s example `senc( < $C, ~nC, 'hello' >, ~k )`: the nested pair encrypted with the
key `~k`. -/
example : TheoryTerm :=
  .app "senc" [.app "pair" [.var ⟨"C", .pub⟩, .app "pair" [.var ⟨"nC", .fresh⟩, .pub "hello"]],
    .var ⟨"k", .fresh⟩]

/-! ## Messages
-/

/-- The ground terms over the fresh values `FreshValue` and the public constants
`PublicConstant`: they have no variables, as `Empty` has no elements. -/
abbrev Msg (FreshValue PublicConstant : Type) := Term FreshValue PublicConstant Empty

/-! ## Numbers
-/

/-- The nat domain consists of positive integers represented by `%1` and `%+`
(Cremers, Jacomme and Lukert, CSF 2023, §3.2). A number is thus a function application: it is
neither a public constant nor a fresh value, and a number has several representations, which
the AC axioms of `%+` identify (`natEqs`, in `BuiltinEquationalTheories.lean`). -/
inductive Msg.IsNat : Msg FreshValue PublicConstant → Prop
  | one : IsNat (.app BuiltinConstant.natOne [])
  | plus {a b : Msg FreshValue PublicConstant} : IsNat a → IsNat b → IsNat (.app BuiltinConstant.natPlus [a, b])

/-! ## The terms of equations

A theory states its equations between terms with variables, such as
`sdec(senc(m, k), k) = m` (§“Term equality and equational theories”,
`TermEquality.lean`). The terms of equations are terms without fresh values and
public constants, whose variables are numbers (effectively acting as positional
arguments).
-/

/-- A term on either side of an equation. -/
abbrev EquationTerm := Term Empty Empty Nat

/-- Use a nullary function symbol as an equation term. -/
abbrev EquationTerm.const (f : FunctionSymbolName) : EquationTerm := .app f []

end Tamarin.Semantics
