import TamarinShared.Equations.Identities
namespace Tamarin
open Semantics
/-- The equations of a list of sum symbols. -/
def sumEqs (S : List ACSym) : List Equation := S.flatMap ACSym.eqs
/-- The equations of the algorithmic built-ins that are enabled, as the book states them, and
    those of the user-defined AC symbols. -/
def Semantics.Signature.famEquations (sig : Signature) : List Equation :=
  (if sig.multiset then Semantics.multisetEqs else []) ++
  (if sig.xor then Semantics.acEqs "xor" ++ Semantics.xorRewriteRules else []) ++
  (if sig.dh then Semantics.dhBasis else []) ++
  (if sig.dh && sig.bp then [Semantics.emCommutativity] ++ Semantics.bpRewriteRules else []) ++
  sumEqs sig.ac

/-- **All equations of a signature**: its rules (the theory's own equations, and its derived
    rules), the equations of the algorithmic built-ins that are enabled, as the book states them,
    and those of the user-defined AC symbols (`ACSym.eqs`).
    The equations of the signature (`sig.equations`, `Tamarin/Semantics/BuiltinEquationalTheories.lean`) differ in two
    points. They have the equations that the theory states (`sig.stated`), without the derived
    rules, which follow from them (`Signature.eqE_stated`). With user-defined AC symbols, they
    have one more equation for each symbol with a neutral element, `f(f(x, y), x) = y`, which
    follows from the others. -/
def Semantics.Signature.allEquations (sig : Signature) : List Equation := sig.rules ++ sig.famEquations

theorem Semantics.Signature.allEquations_eq (sig : Signature) : sig.allEquations = sig.rules ++ sig.famEquations :=
  rfl
end Tamarin
