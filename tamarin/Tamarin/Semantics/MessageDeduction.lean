import Tamarin.Semantics.FactsAndRules
import Tamarin.Semantics.TermEquality

/-! # Default network model and message deduction rules

The Tamarin book gives the adversary’s rules in the chapter “Foundations of
Protocol Modeling in Tamarin”, §“Default network model and message deduction
rules”.

The persistent facts `!K(x)` model the adversary’s knowledge. Sending a message
adds it to this knowledge, and a rule can receive only a message that the
adversary knows. The action `K(x)` records when the adversary supplies `x`:

    [ Out(x) ]-->[ !K(x) ]
    [ !K(x) ]--[ K(x) ]->[ In(x) ]

Additionally, the adversary can produce fresh values, it initially knows the set
of public messages, and it can apply any function to the messages it already
knows:

    [ Fr(~x) ]-->[ !K(~x) ]
    [ ]-->[ !K($x) ]
    [ !K(x1), …, !K(xn) ]-->[ !K(f(x1, …, xn)) ]    for each function symbol f/n

The adversary cannot apply a private function symbol (§“Terms”). Since numbers
belong to our core term language, we add their rule here: the adversary knows
every number.

Tamarin has further rules that the book does not list for destructors and for
the elements of a multiset. We give them after the book’s rules, and
`messageDeductionRules` collects all of them.
-/

namespace Tamarin.Semantics

/-- Define a fixed variable x for use in the following rules -/
def deductionVarX : TheoryTerm := .var ⟨"x", .msg⟩

/-- The book’s `[ Out(x) ]-->[ !K(x) ]`: the adversary learns every message that is sent. The
rule consumes the `Out` fact, so no other rule receives the message from it. -/
def outRule : Rule :=
  { name := "Out", premises := [⟨"Out", false, [deductionVarX]⟩], actions := [], conclusions := [⟨"K", true, [deductionVarX]⟩] }

/-- The book’s `[ !K(x) ]--[ K(x) ]->[ In(x) ]`: the adversary supplies a message that it
knows. Its action, the linear fact `K(x)`, is what `K(x) @ #i` reads in a formula; no other
built-in rule has an action. -/
def inRule : Rule :=
  { name := "In", premises := [⟨"K", true, [deductionVarX]⟩], actions := [⟨"K", false, [deductionVarX]⟩],
    conclusions := [⟨"In", false, [deductionVarX]⟩] }

/-- The adversary can generate its own fresh value by consuming a Fresh rule
  conclusion and learning it. Since the Fr is consumed, this will be different
  from any freshness used by other rules. -/
def freshKRule : Rule :=
  { name := "FreshK", premises := [⟨"Fr", false, [.var ⟨"x", .fresh⟩]⟩], actions := [],
    conclusions := [⟨"K", true, [.var ⟨"x", .fresh⟩]⟩] }

/-- The book’s `[ ]-->[ !K($x) ]`: the adversary knows every public constant. -/
def pubKRule : Rule :=
  { name := "PubK", premises := [], actions := [], conclusions := [⟨"K", true, [.var ⟨"x", .pub⟩]⟩] }

/-- Every number is public. -/
def natKRule : Rule :=
  { name := "NatK", premises := [], actions := [], conclusions := [⟨"K", true, [.var ⟨"x", .nat⟩]⟩] }

/-- Define indexed variables for use in the following rule, e.g., `deductionArgVar 2`  corresponds to "x3" (+1 so we get the numbering in the book) -/
def deductionArgVar (i : Nat) : Var := ⟨s!"x{i+1}", .msg⟩

/-- Construction is available for public functions (§“Terms”). Destructors have separate rules. -/
def appKRule (f : FunSym) : Rule :=
  let xs : List TheoryTerm := (List.range f.arity).map (fun i => .var (deductionArgVar i))
  { name := "App_" ++ f.name.text, premises := xs.map (fun xi => ⟨"K", true, [xi]⟩), actions := [],
    conclusions := [⟨"K", true, [.app f.name xs]⟩] }

/-! ## Destructors

Tamarin extends the book's function attributes with the attribute
`[destructor]`. For a public destructor `f` with the equation `f(p₁, …, pₙ) =
r`, an adversary that knows matching arguments learns `r`. Unlike other
functions, the adversary cannot construct `f(p₁, …, pₙ)` freely
(`Theory/Tools/IntruderRules.hs`).
-/

/-- Turn a numbered EquationTerm variable into a TheoryTerm variable -/
def equationVar (n : Nat) : Var := ⟨s!"y{n}", .msg⟩

/-- An equation term as a term of a theory: the variable `xn` becomes `yn`. -/
def EquationTerm.term (p : EquationTerm) : TheoryTerm :=
  p.subst Empty.elim Empty.elim (fun n => .var (equationVar n))

/-- The deduction rule of the equation `f(p₁, …, pₙ) = r` for a destructor `f`:
`[ !K(p₁), …, !K(pₙ) ]-->[ !K(r) ]`. The book has no such rule; it follows Tamarin’s
destructor rules. -/
def destKRule (f : FunctionSymbolName) (ps : List EquationTerm) (r : EquationTerm) : Rule :=
  { name := "Dest_" ++ f.text, premises := ps.map (fun p => ⟨"K", true, [p.term]⟩), actions := [],
    conclusions := [⟨"K", true, [r.term]⟩] }

/-- One rule `destKRule` for each stated equation whose left-hand side applies a public
destructor. Derived rules give none, and a private destructor gives the adversary nothing. -/
def destKRules (sig : Signature) : List Rule :=
  sig.stated.filterMap fun e => match e.lhs with
    | .app f ps =>
      if sig.destructors.contains f && sig.isPublic f ps.length then some (destKRule f ps e.rhs)
      else none
    | .var _ => none

/-! ## Multiset elements

The book describes multisets in “Built-in Equational Theories for Common Operators”, §“Multisets (bags)”. Tamarin also lets the
adversary take an element from a union that it knows
-/

/-- Make a variable for deductionVarY the next rule, representing "the rest of the multiset" -/
def deductionVarY : TheoryTerm := .var ⟨"y", .msg⟩

/-- Rule to extract first element of a multiset. Modulo AC this allows for extracting any element. -/
def elemKRule (f : FunctionSymbolName) : Rule :=
  { name := "Elem_" ++ f.text, premises := [⟨"K", true, [.app f [deductionVarX, deductionVarY]]⟩], actions := [],
    conclusions := [⟨"K", true, [deductionVarX]⟩] }

/-- The element rule for the multiset union, Tamarin’s `d_union`. -/
def unionKRule : Rule := elemKRule "union"

/-! ## All message deduction rules -/

/-- Always include Out, In, FreshK, PubK. Add an App_f for each function symbol that is not private or a destructor, the destructor rules, and then optional support for multisets, user-AC symbols, and natural numbers. -/
def messageDeductionRules (sig : Signature) : List Rule :=
  [outRule, inRule, freshKRule, pubKRule] ++
    (sig.funs.filter (fun f => !f.priv && !sig.destructors.contains f.name)).map appKRule ++
    destKRules sig ++
    (if sig.multiset then [unionKRule] else []) ++
    (sig.ac.filter (·.elem.isSome)).map (fun s => elemKRule s.name) ++
    (if sig.nat then [natKRule] else [])

end Tamarin.Semantics
