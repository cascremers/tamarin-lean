/-
  The fragment covered by the DyLean correspondence proof (design
  document §15.1), as a decidable check on a theory given as data.

  These checks are optional for a source theory. The DyLean correspondence proof uses
  them for the theory and each query separately, alongside a proof of confluence.
-/
import Tamarin.Semantics.Guardedness
import Tamarin.Equations.Checks

namespace Tamarin
open Tamarin.Semantics

/-- The string has no quote among its bytes, as every constant that Tamarin accepts
    ("Public constants are written as text strings enclosed in single quotes"). -/
def noQuote (s : String) : Bool := s.toUTF8.data.toList.all (· != 39)

open Tamarin.Semantics.Term in
/-- The term has the sort `nat`, as its outermost symbol tells: a variable `%x`, the constant
    `%1`, or a sum `s %+ t`. -/
def _root_.Tamarin.Semantics.Term.isNum : TheoryTerm → Bool
  | .var x => x.sort == .nat
  | .pub _ => false
  | .app f _ => f == BuiltinConstant.natOne || f == BuiltinConstant.natPlus

/-- `%1` and `%+` applied as the built-in `natural-numbers` declares them: `%1` is a constant,
    and `%+ : nat × nat → nat` takes two terms of sort `nat` (Tamarin's well-formedness check
    "Nat Sorts"). -/
def natApp (f : FunctionSymbolName) (args : List TheoryTerm) : Bool :=
  match args with
  | [] => f == BuiltinConstant.natOne
  | [a, b] => f == BuiltinConstant.natPlus && a.isNum && b.isNum
  | _ => false

open Tamarin.Semantics.Term in
mutual
/-- All function symbols of the term are declared with their arity. The sort `nat`, `%1`
    and `%+` belong to the built-in `natural-numbers` (`sig.nat`): a variable `%x` occurs only
    in a theory with the built-in, and there `%1` and `%+` are applied as the built-in declares
    them (`natApp`). In such a theory no constant contains a quote (`noQuote`): the model
    encodes numbers as the literals `'1`, `'11`, … (`Semantics/Naturals.lean`), which no constant
    of Tamarin spells. -/
def _root_.Tamarin.Semantics.Term.declared (sig : Signature) : TheoryTerm → Bool
  | .var x => x.sort != .nat || sig.nat
  | .pub s => !sig.nat || noQuote s
  | .app f args =>
    (sig.hasSym f args.length || (sig.nat && natApp f args)) && Tamarin.Semantics.Term.declaredList sig args
def _root_.Tamarin.Semantics.Term.declaredList (sig : Signature) : List TheoryTerm → Bool
  | [] => true
  | t :: ts => Tamarin.Semantics.Term.declared sig t && Tamarin.Semantics.Term.declaredList sig ts
end

open Tamarin.Semantics.Term in
mutual
/-- The term uses only irreducible function symbols. -/
def _root_.Tamarin.Semantics.Term.irreducible (sig : Signature) : TheoryTerm → Bool
  | .var _ => true
  | .pub _ => true
  | .app f args => !isReducible sig f && Tamarin.Semantics.Term.irreducibleList sig args
def _root_.Tamarin.Semantics.Term.irreducibleList (sig : Signature) : List TheoryTerm → Bool
  | [] => true
  | t :: ts => Tamarin.Semantics.Term.irreducible sig t && Tamarin.Semantics.Term.irreducibleList sig ts
end

mutual
/-- All function symbols of a side of an equation are declared with their arity. -/
def EquationTerm.declaredB (sig : Signature) : EquationTerm → Bool
  | .var _ => true
  | .app f ps => sig.hasSym f ps.length && EquationTerm.declaredListB sig ps
def EquationTerm.declaredListB (sig : Signature) : List EquationTerm → Bool
  | [] => true
  | p :: ps => EquationTerm.declaredB sig p && EquationTerm.declaredListB sig ps
end

mutual
/-- A pattern built from variables and irreducible function symbols (constructors). -/
def EquationTerm.irreducibleB (sig : Signature) : EquationTerm → Bool
  | .var _ => true
  | .app f ps => !isReducible sig f && EquationTerm.irreducibleListB sig ps
def EquationTerm.irreducibleListB (sig : Signature) : List EquationTerm → Bool
  | [] => true
  | p :: ps => EquationTerm.irreducibleB sig p && EquationTerm.irreducibleListB sig ps
end

/-- No derived rule (`sig.derived`) has a destructor at the root of its left-hand side. -/
def derivedNoDestr (sig : Signature) : Bool :=
  sig.derived.all fun d => match d.lhs with
    | .app f _ => !sig.destructors.contains f
    | .var _ => true

/-- Destructors (`[destructor]`, `dest-…`; design document §14, item 34) are in the fragment
    when, for each equation `f(p1, …, pn) = r` with a destructor `f`, the arguments `p1, …, pn`
    are built from variables and irreducible symbols, and the right-hand sides of all
    equations use declared function symbols. No destructor has a derived rule (`derivedNoDestr`). -/
def destrInFragment (sig : Signature) : Bool :=
  sig.destructors.isEmpty ||
  (sig.rules.all fun e => EquationTerm.declaredB sig e.rhs && match e.lhs with
    | .app f ps => !sig.destructors.contains f || EquationTerm.irreducibleListB sig ps
    | .var _ => true) && derivedNoDestr sig

/-- The right-hand sides of the equations use declared function symbols, as Tamarin requires
    of every equation. -/
def rhsDeclared (sig : Signature) : Bool :=
  sig.rules.all fun e => EquationTerm.declaredB sig e.rhs

mutual
/-- A side of an equation does not mention the function symbol `f`. -/
def EquationTerm.avoidsB (f : FunctionSymbolName) : EquationTerm → Bool
  | .var _ => true
  | .app g ps => g != f && EquationTerm.avoidsListB f ps
def EquationTerm.avoidsListB (f : FunctionSymbolName) : List EquationTerm → Bool
  | [] => true
  | p :: ps => EquationTerm.avoidsB f p && EquationTerm.avoidsListB f ps
end

/-- The built-in `multiset` is in the fragment when its symbol `+` (`union`) is declared as the
    built-in declares it, with two arguments, public and not as a destructor, and no equation
    of the theory mentions it. -/
def multisetInFragment (sig : Signature) : Bool :=
  !sig.multiset ||
    (sig.isPublic "union" 2 && sig.funs.all (fun s => s.name != ("union" : FunctionSymbolName) || s.arity == 2) &&
     !sig.destructors.contains "union" &&
     sig.rules.all (fun e => EquationTerm.avoidsB "union" e.lhs && EquationTerm.avoidsB "union" e.rhs))

/-- The built-in `xor` is in the fragment when its symbols are declared as the built-in
    declares them, `XOR` (`xor`) with two arguments and the constant `zero`, no equation of
    the theory mentions `XOR`, and no equation rewrites `zero`. -/
def xorInFragment (sig : Signature) : Bool :=
  !sig.xor ||
    (sig.hasSym "zero" 0 && sig.funs.all (fun s => s.name != ("xor" : FunctionSymbolName) || s.arity == 2) &&
     sig.rules.all (fun e => EquationTerm.avoidsB "xor" e.lhs && EquationTerm.avoidsB "xor" e.rhs &&
       match e.lhs with
       | .app g _ => g != ("zero" : FunctionSymbolName)
       | .var _ => true))

/-- The user-defined AC symbols (`f/2 [AC]`, `sig.ac`) in the fragment. -/
def acInFragment (sig : Signature) : Bool :=
  sig.ac.all fun s =>
    sig.hasSym s.name 2 && sig.funs.all (fun g => g.name != s.name || g.arity == 2) &&
    s.name != ("⊥" : FunctionSymbolName) && !(sig.multiset && s.name == ("union" : FunctionSymbolName)) &&
    !(sig.xor && (s.name == ("xor" : FunctionSymbolName) || s.name == ("zero" : FunctionSymbolName))) &&
    sig.ac.all (fun s' => s'.name != s.name || s' == s) &&
    sig.rules.all (fun e => EquationTerm.avoidsB s.name e.lhs && EquationTerm.avoidsB s.name e.rhs) &&
    (match s.unit with
     | some e => sig.hasSym e 0 && !(sig.multiset && e == ("union" : FunctionSymbolName)) &&
         !(sig.xor && e == ("xor" : FunctionSymbolName)) &&
         sig.ac.all (fun s' => s'.name != e) && s.elem.isNone &&
         sig.rules.all (fun r => match r.lhs with
           | .app g _ => g != e
           | .var _ => true)
     | none => true) &&
    (s.elem.isNone || (sig.isPublic s.name 2 && !sig.destructors.contains s.name))

/-- The function symbols of the built-in `diffie-hellman` (and `bilinear-pairing`). -/
def dhSymbols (sig : Signature) : List (FunctionSymbolName × Nat) :=
  ([("exp", 2), ("mult", 2), ("inv", 1), ("one", 0), ("DH_neutral", 0)] : List (FunctionSymbolName × Nat)) ++
    (if sig.bp then ([("pmult", 2), ("em", 2)] : List (FunctionSymbolName × Nat)) else [])

/-- The built-in `diffie-hellman`, alone or with `bilinear-pairing`, in the fragment. -/
def dhInFragment (sig : Signature) : Bool :=
  !sig.dh ||
    ((dhSymbols sig).all (fun d => sig.isPublic d.1 d.2 && !sig.destructors.contains d.1 &&
       sig.funs.all (fun s => s.name != d.1 || s.arity == d.2) &&
       sig.ac.all (fun s => s.name != d.1 && s.unit != some d.1)) &&
     sig.rules.all (fun e =>
       (dhSymbols sig).all (fun d => EquationTerm.avoidsB d.1 e.lhs && EquationTerm.avoidsB d.1 e.rhs)))

/-- The signatures for which the DSL's subterm relation on values agrees with the semantics. -/
def subtermInFragment (sig : Signature) : Bool :=
  sig.derivedRedexOfStated

/-- Why a formula with an atom `s << t` is outside the fragment for a signature that fails
    `subtermInFragment`. -/
def subtermIssue (_sig : Signature) : String :=
  "subterm relation with derived rules whose left-hand side has no stated redex"

/-- Neither side of the equation uses `%1` or the addition symbol `%+`. -/
def noNumEq (e : Equation) : Bool :=
  EquationTerm.avoidsB BuiltinConstant.natOne e.lhs && EquationTerm.avoidsB BuiltinConstant.natOne e.rhs &&
  EquationTerm.avoidsB BuiltinConstant.natPlus e.lhs && EquationTerm.avoidsB BuiltinConstant.natPlus e.rhs

/-- The built-in `natural-numbers` in the fragment. -/
def natInFragment (sig : Signature) : Bool :=
  !sig.nat ||
    (sig.funs.all (fun s => s.name != BuiltinConstant.natOne && s.name != BuiltinConstant.natPlus) &&
     (sig.rules ++ sig.ac.flatMap (fun s => acEqs s.name ++ acSymRewriteRules s)).all noNumEq)

/-- Signature check for the semantics equivalence fragment. -/
def sigInFragment (sig : Signature) : Bool :=
  natInFragment sig && dhInFragment sig && acInFragment sig && (sig.subtermConvergent || rulesStable sig.rules) &&
    sig.derivedFollow &&
    rhsDeclared sig && destrInFragment sig && multisetInFragment sig && xorInFragment sig

/-- The names that Tamarin reserves for its own facts and actions. -/
def reservedName (n : String) : Bool := ["K", "KU", "KD"].contains n

open Tamarin.Semantics.Rule in
/-- A rule of the fragment (§15.1). -/
def _root_.Tamarin.Semantics.Rule.inFragment (sig : Signature) (ru : Rule) : Bool :=
  let facts := ru.premises ++ ru.actions ++ ru.conclusions
  -- declared function symbols
  facts.all (fun f => Term.declaredList sig f.args) &&
  -- `Fr` premises: one fresh or message variable, linear
  ru.premises.all (fun f => f.name != "Fr" || (!f.persistent && match f.args with
    | [.var v] => v.sort != .pub && v.sort != .nat
    | _ => false)) &&
  -- `In` premises and `Out` conclusions: linear, one argument
  ru.premises.all (fun f => f.name != "In" || (!f.persistent && f.args.length == 1)) &&
  ru.conclusions.all (fun f => f.name != "Out" || (!f.persistent && f.args.length == 1)) &&
  -- reserved facts in their places
  ru.premises.all (fun f => f.name != "Out" && !reservedName f.name) &&
  ru.conclusions.all (fun f => f.name != "Fr" && f.name != "In" && !reservedName f.name) &&
  ru.actions.all (fun f => !reservedName f.name)

open Tamarin.Semantics.Formula in
/-- The free variables of a formula. -/
def _root_.Tamarin.Semantics.Formula.free : Formula → List QVar
  | .action fa i => .time i :: termsQVars fa.args
  | .tless i j => [.time i, .time j]
  | .teq i j => [.time i, .time j]
  | .eq s t => termsQVars [s, t]
  | .subterm s t => termsQVars [s, t]
  | .true => []
  | .false => []
  | .not g => g.free
  | .and g h => g.free ++ h.free
  | .or g h => g.free ++ h.free
  | .imp g h => g.free ++ h.free
  | .iff g h => g.free ++ h.free
  | .all x g => g.free.filter (· != x)
  | .ex x g => g.free.filter (· != x)

open Tamarin.Semantics.Formula in
/-- The terms of a formula. -/
def _root_.Tamarin.Semantics.Formula.terms : Formula → List TheoryTerm
  | .action fa _ => fa.args
  | .eq s t => [s, t]
  | .subterm s t => [s, t]
  | .not g => g.terms
  | .and g h => g.terms ++ h.terms
  | .or g h => g.terms ++ h.terms
  | .imp g h => g.terms ++ h.terms
  | .iff g h => g.terms ++ h.terms
  | .all _ g => g.terms
  | .ex _ g => g.terms
  | _ => []

open Tamarin.Semantics.Formula in
/-- The formula has an atom `s << t`. -/
def _root_.Tamarin.Semantics.Formula.hasSubterm : Formula → Bool
  | .subterm .. => true
  | .not g => g.hasSubterm
  | .and g h => g.hasSubterm || h.hasSubterm
  | .or g h => g.hasSubterm || h.hasSubterm
  | .imp g h => g.hasSubterm || h.hasSubterm
  | .iff g h => g.hasSubterm || h.hasSubterm
  | .all _ g => g.hasSubterm
  | .ex _ g => g.hasSubterm
  | _ => false

open Tamarin.Semantics.Formula in
/-- A formula of the fragment: closed, guarded, and built from declared irreducible
    function symbols; `K` has one argument and is linear, and `KU`/`KD` do not occur. -/
def _root_.Tamarin.Semantics.Formula.inFragment (sig : Signature) (φ : Formula) : Bool :=
  (!φ.hasSubterm || subtermInFragment sig) && φ.free.isEmpty && φ.guarded &&
  φ.terms.all (fun t => Term.declared sig t && Term.irreducible sig t) &&
  φ.actions.all (fun fa => fa.name != "KU" && fa.name != "KD" &&
    (fa.name != "K" || (fa.args.length == 1 && !fa.persistent)))

/-- Each fact name is used with one multiplicity. -/
def consistentMultiplicity (fs : List (Fact TheoryTerm)) : Bool :=
  fs.all fun f => fs.all fun g => f.name != g.name || f.persistent == g.persistent

open Tamarin.Semantics.Theory in
/-- A theory of the fragment (design document §15.1). -/
def _root_.Tamarin.Semantics.Theory.inFragment (T : Theory) : Bool :=
  sigInFragment T.sig &&
  T.rules.all (Rule.inFragment T.sig) &&
  T.restrictions.all (Formula.inFragment T.sig) &&
  T.lemmas.all (fun L => L.formula.inFragment T.sig)

/-! ## A report for tools -/

open Tamarin.Semantics.Formula in
/-- Why a formula is outside the fragment, if it is. -/
def _root_.Tamarin.Semantics.Formula.fragmentIssue (sig : Signature) (φ : Formula) : Option String :=
  if φ.hasSubterm && !subtermInFragment sig then some (subtermIssue sig)
  else if !φ.free.isEmpty then some "free variables"
  else if !φ.guarded then some "not guarded"
  else if !φ.terms.all (Term.declared sig) then some "undeclared function symbol"
  else if !φ.terms.all (Term.irreducible sig) then some "reducible function symbol"
  else if !φ.inFragment sig then some "reserved action"
  else none

open Tamarin.Semantics.Theory in
/-- Report theory and lemma issues separately. Confluence is a separate hypothesis
    of the correspondence theorem and can be proved independently of `equationsCheckC`. -/
def _root_.Tamarin.Semantics.Theory.fragmentReport (T : Theory) : List String × List (String × String) :=
  let badRules := T.rules.filter fun ru => !ru.inFragment T.sig
  let badRestrs := T.restrictions.filterMap (Formula.fragmentIssue T.sig)
  let parts : List (String × Bool) :=
    [(if !natInFragment T.sig then
        "natural numbers with an equation that mentions %1 or %+, or with a function symbol named %1 or %+"
      else if !dhInFragment T.sig then
        "Diffie-Hellman or bilinear pairing with an equation that mentions one of their symbols, their symbols not declared as the built-ins declare them, or a user-defined AC symbol with the name of one"
      else if !acInFragment T.sig then
        "user-defined AC symbols with an equation that mentions one, or one not declared as the fragment asks"
      else if !(T.sig.subtermConvergent || rulesStable T.sig.rules) then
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
       sigInFragment T.sig),
     ("rules " ++ ", ".intercalate (badRules.map (·.name)), badRules.isEmpty),
     ("restrictions: " ++ ", ".intercalate badRestrs.eraseDups, badRestrs.isEmpty)]
  ((parts.filter (!·.2)).map (·.1),
   T.lemmas.filterMap fun L => (L.formula.fragmentIssue T.sig).map (L.name, ·))

open Tamarin.Semantics.Theory in
/-- Summarize eligibility for automated correspondence, including its confluence check. -/
def _root_.Tamarin.Semantics.Theory.fragmentSummary (T : Theory) (total : Nat) (unexpressed : List String) : String :=
  let (fails, issues) := T.fragmentReport
  if !fails.isEmpty then "out: " ++ "; ".intercalate fails
  else if !equationsCheckC T.sig.rules then "out: confluence check failed (equationsCheckC)"
  else
    let outside := issues.map (fun (n, r) => s!"{n} ({r})") ++
      unexpressed.map (· ++ " (last)")
    s!"in ({total - outside.length} of {total} lemmas)" ++
      (if outside.isEmpty then "" else "; outside: " ++ ", ".intercalate outside)

end Tamarin
