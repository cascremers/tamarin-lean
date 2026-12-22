import Lean
namespace Tamarin
open Lean Elab Command in
/-- Check the transitive dependencies of the theorem actually being exported. -/
elab "#tamarin_check_axioms " thm:ident : command => do
  let name ← resolveGlobalConstNoOverload thm
  let axioms ← liftCoreM (collectAxioms name)
  for ax in axioms do
    unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwErrorAt thm "unexpected axiom {ax} in {name}"

end Tamarin
