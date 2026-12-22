/-
  The fragment of Tamarin for which the DSL agrees with the semantics (design
  document §15.1), as a decidable check on a theory given as data.

  The pure definitions live in `Tamarin.Fragment` and are
  re-exported here in `namespace TamarinDyLean` alongside `ConvergentCheck` and `DerivedRules`.
-/
import Tamarin.Fragment
import TamarinShared.Equations.ConvergentCheck
import TamarinShared.Equations.DerivedRules

namespace TamarinDyLean

export Tamarin (noQuote natApp derivedNoDestr destrInFragment rhsDeclared
  multisetInFragment xorInFragment acInFragment dhSymbols dhInFragment
  subtermInFragment subtermIssue noNumEq natInFragment sigInFragment
  reservedName consistentMultiplicity)

namespace EquationTerm
export Tamarin.EquationTerm (declaredB declaredListB irreducibleB irreducibleListB avoidsB avoidsListB)
end EquationTerm

end TamarinDyLean
