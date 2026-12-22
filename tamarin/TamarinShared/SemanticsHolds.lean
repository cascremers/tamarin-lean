import Lean

/-! The axiom check of the `TamarinSemanticsHolds` library (D402).

A module of that library states a corpus lemma in Tamarin's trace semantics and proves it from
the corpus proof and the theory's `L.semantics_iff`. The command below checks that the step
adds no axiom: the theorem may use the axioms of the proof it is composed from and Lean's
standard ones, which is what the correspondence proof uses. -/

open Lean Elab Command

namespace TamarinDyLean

/-- `#semantics_holds_axioms thm via proof`: fails unless every axiom of `thm` is an axiom of
    `proof` or one of `propext`, `Classical.choice`, `Quot.sound`. -/
syntax (name := semanticsHoldsAxioms) "#semantics_holds_axioms " ident " via " ident : command

@[command_elab semanticsHoldsAxioms] def elabSemanticsHoldsAxioms : CommandElab := fun stx => do
  let thm ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo stx[1]
  let proof ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo stx[3]
  let allowed := (← liftCoreM <| collectAxioms proof) ++ #[``propext, ``Classical.choice, ``Quot.sound]
  let bad := (← liftCoreM <| collectAxioms thm).filter (!allowed.contains ·)
  unless bad.isEmpty do
    throwErrorAt stx[1] m!"{thm} uses axioms that {proof} does not: {bad.toList}"

end TamarinDyLean
