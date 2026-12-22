import Tamarin.Semantics.TermEquality

/-! # Built-in equational theories

The Tamarin book describes the built-in equational theories in the chapter “Built-in Equational Theories for Common Operators”.

The pairing equations are always present: `pair/2` with the shorthand `<·,·>`,
as well as `fst/1` and `snd/1`, with the equations `fst(pair(x,y))=x` and
`snd(pair(x,y))=y`” (`Signature.pairing` in `Signature.lean`).

The built-ins in Tamarin come in two types: syntactic and algorithmic. Syntactic
built-ins (e.g., hashing, signing) are just predefined functions and equational
theories.

The equations of the algorithmic built-ins are collected by operator family in
`Signature.equations`. Equality uses their symmetric congruence. The subterm
relation also needs the structural laws and the left-hand patterns of reductions.
The executable model can choose a normalizer for each family.
-/

namespace Tamarin.Semantics

/-! ## Equation notation

The local operators follow the book. `s ≐ t` constructs an equation over
numbered variables. Both sides use the same substitution.
-/

private def x : EquationTerm := .var 0
private def y : EquationTerm := .var 1
private def z : EquationTerm := .var 2
private def p : EquationTerm := .var 3
private def q : EquationTerm := .var 4

local infix:40 " ≐ " => Equation.mk

local infixl:65 " XOR " => fun (s t : EquationTerm) => (Term.app "xor" [s, t] : EquationTerm)
local instance : HPow EquationTerm EquationTerm EquationTerm := ⟨fun s t => .app "exp" [s, t]⟩
local instance : Mul EquationTerm := ⟨fun s t => .app "mult" [s, t]⟩

private def inv (s : EquationTerm) : EquationTerm := .app "inv" [s]
private def pmult (s t : EquationTerm) : EquationTerm := .app "pmult" [s, t]
private def em (s t : EquationTerm) : EquationTerm := .app "em" [s, t]

local notation "zero" => EquationTerm.const BuiltinConstant.xorZero
local notation "one" => EquationTerm.const BuiltinConstant.dhOne
local notation "DH_neutral" => EquationTerm.const BuiltinConstant.dhNeutral

/-- The AC axioms of a binary function symbol `f`: `f(x, f(y, z)) = f(f(x, y), z)` and
`f(x, y) = f(y, x)`. -/
def acEqs (f : FunctionSymbolName) : List Equation :=
  [ .app f [x, .app f [y, z]] ≐ .app f [.app f [x, y], z],
    .app f [x, y] ≐ .app f [y, x] ]

/-! ## Multisets (bags)

The built-in `multiset` “defines a function symbol `+`, which takes two
arguments and is associative-commutative.” Tamarin writes `x + y` for `union(x,
y)`.
-/

/-- Book, §“Multisets (bags)”: `x + (y + z) = (x + y) + z` and `x + y = y + x`, the AC axioms
of `union`. -/
def multisetEqs : List Equation := acEqs "union"

/-! ## Exclusive-or

The built-in `xor` “declares the function symbol `XOR/2`, which can also be
written as ⊕, and the neutral element constant `zero/0`. The `XOR` function is
associative-commutative”, `zero` is its neutral element, and every term cancels
itself.
-/

/-- Book, §“Exclusive-or”. -/
def xorRewriteRules : List Equation :=
  [ x XOR zero ≐ x,
    x XOR x ≐ zero ]

/-! ## Diffie-Hellman exponentiation

The built-in `diffie-hellman` “provides exponentiation `^/2` (which can also be
written as `exp/2` using prefix notation) and multiplication `*/2`, limited to
the exponents. The multiplication is associative-commutative. The constant `1`
is neutral both for exponentiation and multiplication, the inverse function
`inv/1` gives the inverse and cancels multiplicatively, and `DH_neutral` is the
neutral element as the base of exponentiation.
-/

/-- The five identities in the book's §“Diffie-Hellman exponentiation”.
Here `one` denotes the book's `1`. -/
def dhIdentities : List Equation :=
  [ (x^y)^z ≐ x^(y*z),
    x^one ≐ x,
    x*one ≐ x,
    x*(inv x) ≐ one,
    DH_neutral^x ≐ DH_neutral ]

/-- The public DH theory also includes associativity and commutativity of multiplication. -/
def dhBasis : List Equation := acEqs "mult" ++ dhIdentities

/-- The eight additional rules in Tamarin's completed presentation modulo AC
(`dhRules` in `Term/Builtin/Rules.hs`). These complete the full Lankford presentation, and we can prove these follow directly from dhBasis. The only reason we need them in the semantics is to be able to properly define `<<` (subterm): their left-hand patterns allow us to recognize reducible terms. -/
def dhCompletionRules : List Equation :=
  [ inv (inv x) ≐ x,
    inv one ≐ one,
    (inv x)*(inv y) ≐ inv (x*y),
    (inv (x*y))*y ≐ inv x,
    inv ((inv x)*y) ≐ x*(inv y),
    x*((inv x)*y) ≐ y,
    (inv x)*((inv y)*z) ≐ (inv (x*y))*z,
    (inv (x*y))*(y*z) ≐ (inv x)*z ]

/-- Lankford's thirteen rules in Tamarin's normalization order. -/
def dhRewriteRules : List Equation := dhIdentities ++ dhCompletionRules

/-! ## Bilinear pairing

The built-in `bilinear-pairing` includes all of the previous `diffie-hellman`
theory (to match Tamarin's implementation) and adds point multiplication
`pmult(x, p)`, multiplying the scalar `x` with the point `p`, and the bilinear
map `em`, where `em` is commutative.
-/

/-- The commutativity of `em`, which the book states in words (§“Bilinear pairing”). It is an
axiom like the AC axioms, and `Signature.acEquations` collects it with them. -/
def emCommutativity : Equation := em p q ≐ em q p

/-- Book, §“Bilinear pairing”. These equations supplement the Diffie-Hellman equations. -/
def bpRewriteRules : List Equation :=
  [ pmult one p ≐ p,
    pmult x (pmult y p) ≐ pmult (x*y) p,
    em (pmult x p) q ≐ (em p q)^x ]

/-! ## Numbers and counters

The built-in `natural-numbers` provides the constant 1, denoted by `%1` or
`1:nat`, an addition operator `%+`, equality, and the relation `<<`. Numbers
are part of our core term language: their sort and symbols are in `Terms.lean`,
the adversary’s rule for them in `MessageDeduction.lean`, and `<<` in
`FormulaSyntax.lean` and `Subterm.lean`. Only the equations of `%+` are here,
since they are AC axioms like those above.
-/

/-- The book introduces `%+` in §“Numbers and counters”. Its AC axioms are given
  by Cremers, Jacomme and Lukert (CSF 2023, ePrint 2022/1130, Appendix B). -/
def natEqs : List Equation := acEqs BuiltinConstant.natPlus

/-! ## User-defined associative-commutative symbols

Tamarin 1.13 accepts binary symbols declared `[AC]`, extending the book’s
“Conditions on user-specified equational theories”, §“Associative-(commutative)
operators”. The extension was introduced by Dreier, Klein and Kremer, “Tamarin
Unchained: Handling User-Defined AC Operators” (CSF 2026, HAL hal-05196126). An
element destructor contributes a deduction rule only. Treating `d(f(x, y)) = x`
as an equality would give `x = d(f(x, y)) = d(f(y, x)) = y` by commutativity.
-/

/-- The equations of a user-defined AC symbol with a unit `e`, those of an exclusive or:
`f(x, e) = x`, `f(x, x) = e` and `f(f(x, y), x) = y`. A symbol without a unit has none, and an
element destructor (`ACSym.elem`) adds none. -/
def acSymRewriteRules (s : ACSym) : List Equation :=
  match s.unit with
  | some e =>
    [ .app s.name [x, EquationTerm.const e] ≐ x,
      .app s.name [x, x] ≐ EquationTerm.const e,
      .app s.name [.app s.name [x, y], x] ≐ y ]
  | none => []

/-! ## The equations of a theory -/

/-- The equations E used to interpret rules and trace formulas. -/
def Signature.equations (sig : Signature) : List Equation :=
  sig.stated ++
  (if sig.multiset then multisetEqs else []) ++
  (if sig.xor then acEqs "xor" ++ xorRewriteRules else []) ++
  (if sig.dh then dhBasis else []) ++
  (if sig.dh && sig.bp then [emCommutativity] ++ bpRewriteRules else []) ++
  (if sig.nat then natEqs else []) ++
  sig.ac.flatMap (fun s => acEqs s.name ++ acSymRewriteRules s)

/-! ## Structural laws and reductions used to recognize normal forms -/

/-- The axioms modulo which the theory rewrites: the AC axioms of the union, of `xor`, of
`mult`, of `%+` and of the user-defined AC symbols, and the commutativity of `em`, each for the
built-ins that the signature has. Bilinear pairing counts only together with Diffie-Hellman. -/
def Signature.acEquations (sig : Signature) : List Equation :=
  (if sig.multiset then multisetEqs else []) ++
  (if sig.xor then acEqs "xor" else []) ++
  (if sig.dh then acEqs "mult" else []) ++
  (if sig.dh && sig.bp then [emCommutativity] else []) ++
  (if sig.nat then natEqs else []) ++
  sig.ac.flatMap (fun s => acEqs s.name)

/-- Directed rewrite rules modulo AC (`acEquations`): the theory's stated equations and the
built-in rewrite systems (`xorRewriteRules`, Lankford's `dhRewriteRules`, `bpRewriteRules`, and
user-defined AC rules). -/
def Signature.rewriteRules (sig : Signature) : List Equation :=
  sig.stated ++
  (if sig.xor then xorRewriteRules else []) ++
  (if sig.dh then dhRewriteRules else []) ++
  (if sig.dh && sig.bp then bpRewriteRules else []) ++
  sig.ac.flatMap acSymRewriteRules

end Tamarin.Semantics
