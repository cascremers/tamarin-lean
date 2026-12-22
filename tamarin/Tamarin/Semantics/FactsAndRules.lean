import Tamarin.Semantics.Terms

/-! # Facts and rules

The Tamarin book introduces facts and rules in the chapter “Foundations of Protocol Modeling in
Tamarin”, §“Facts”, §“Linear and persistent facts” and §“Rules”. This file follows these
sections.
-/

namespace Tamarin.Semantics

/-! ## Facts

Facts are built from a fact symbol and a number of term arguments. Facts do not
have a fixed arity (In practice, Tamarin checks for consistent usage to warn for
possible modeling errors.) Multisets of facts are used to defined the state of
the global transition system and the actions in traces.

Tamarin has several built-in fact symbols: `K(t)` (the adversary can derive
`t`), `In(t)` (`t` was received from the network), `Out(t)` (`t` was sent to the
network) and `Fr(t)` (`t` was freshly generated). The Fresh rule below and the
rules of `MessageDeduction.lean` use them by name.

All other facts are user-defined. Facts get their meaning from the rules that
use them. Action facts can additionally get meaning from restrictions, and are referred to in property specifications.
-/

/-! ## Linear and persistent facts

Tamarin distinguishes between linear and persistent facts. The default linear facts can be consumed from the state by rules, whereas persistent facts (prefixed with `!`) remain part of the state.
-/

structure Fact (T : Type) where
  /-- The fact symbol, without the exclamation mark. The names `K`, `In`, `Out` and `Fr` are
  those of the built-in facts. -/
  name : String
  /-- The name is written with a leading `!`. Two facts with the same name that differ in this
  flag are different facts. -/
  persistent : Bool
  /-- The arguments: terms in a rule or a formula, messages modulo E in a state or a trace. The
  type fixes no arity for a fact symbol. -/
  args : List T
  deriving DecidableEq, Repr

/-! ## Rules

Rules have the form `[ L ]--[ A ]->[ R ]`, where L, A, and R are each multisets
of facts. `L` refers to the premises and `R` to the conclusions. The main
purpose of the actions `A` is to serve as the ‘glue’ between the transition
system and the property specification language (`FormulaSyntax.lean`). We write
the three multisets as lists (`Transitions.lean`).

The book requires that every variable of `A` or `R` also occurs in `L`, except
for public variables, so that all executions can be trivially ground. Tamarin
checks this when it loads a theory. Our ground instances map every variable of a
rule to a message, so the definitions that follow do not depend on it.
-/

/-- In the book’s rule `[ L ] --[ A ]-> [ R ]`, all three lists denote multisets (§“Rules”). -/
structure Rule where
  /-- The name of the rule. The semantics does not read it: a ground instance keeps only the
  three lists of facts (`GroundRuleInstance`, in `Transitions.lean`). -/
  name : String
  /-- The premises `L`. -/
  premises : List (Fact TheoryTerm)
  /-- The actions `A`, which the trace records. -/
  actions : List (Fact TheoryTerm)
  /-- The conclusions `R`. -/
  conclusions : List (Fact TheoryTerm)
  deriving Repr

/-! ## The Fresh rule

The Fresh rule is always included and produces Fr facts:

    Fresh: []--[]->[ Fr(~x) ]

Condition (E3) of an execution requires that each fresh value is
generated at most once (`ExecutionsAndTraces.lean`).
-/

/-- The built-in Fresh rule introduces `Fr(~x)` without premises (§“Rules”). -/
def freshRule : Rule :=
  { name := "Fresh", premises := [], actions := [], conclusions := [⟨"Fr", false, [.var ⟨"x", .fresh⟩]⟩] }

end Tamarin.Semantics
