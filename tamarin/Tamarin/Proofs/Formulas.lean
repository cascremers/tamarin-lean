import Tamarin.Proofs.Rules

/-! # Reading a formula of a theory

`tamarin_sat` unfolds the satisfaction of a concrete formula (`Sat`) into the Lean proposition
that it denotes: quantifiers over messages of a sort and over rational timepoints, the
valuation looked up at each variable, `f @ #i` as a statement about a step of the step sequence
(`actionOccursAt_traceOf`), and facts instantiated to ground facts. Unfold the formula's
definition first, as in `simp only [T.L.deep]`, and use it on a goal or a hypothesis
`Sat sig (traceOf seq) θ φ`.
-/

namespace Tamarin.Semantics

/-- Unfold `Sat` of a concrete formula over the trace of a step sequence. -/
syntax (name := tamarinSat) "tamarin_sat" (Lean.Parser.Tactic.location)? : tactic

macro_rules
  | `(tactic| tamarin_sat $[$loc]?) => `(tactic|
    set_option linter.unusedSimpArgs false in
    simp only [Sat, Valuation.updMsg, Valuation.updTime, Fact.inst, Term.inst_var, Term.inst_pub,
      Term.inst_app, List.map, actionOccursAt_traceOf, TimepointVar.mk.injEq, Var.mk.injEq,
      String.reduceEq, reduceCtorEq, and_true, and_false, true_and, false_and, reduceIte] $[$loc]?)

end Tamarin.Semantics
