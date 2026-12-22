/-
# The semantics of Tamarin, after the Tamarin book

The files of `Semantics/` transcribe the semantics of trace properties that the
Tamarin book gives. Each file follows one section of the book:

Chapter “Foundations of Protocol Modeling in Tamarin”
* §“Terms”: `Terms.lean`
* §“Substitutions”: `Substitutions.lean`
* §“Term equality and equational theories”: `TermEquality.lean`
* §“Facts”, §“Linear and persistent facts” and §“Rules”: `FactsAndRules.lean`
* §“Default network model and message deduction rules”: `MessageDeduction.lean`
* §“The semantics of Tamarin's rules”, §“Transitions”: `Transitions.lean`
* §“The semantics of Tamarin's rules”, §“Executions and traces”: `ExecutionsAndTraces.lean`

Chapter “Specifying Trace Properties in Tamarin”
* §“Syntax”, and the kinds of lemmas: `FormulaSyntax.lean`
* §“Semantics of trace formulas”: `FormulaSemantics.lean`
* §“Restrictions”: `Restrictions.lean`, which also says when a lemma holds (`Holds`)

Chapter “Built-in Equational Theories for Common Operators”: `BuiltinEquationalTheories.lean`

Chapter “Common Workflows”, §“Guardedness of lemmas”: `Guardedness.lean`

We deviate from the book in one main aspect. The book introduces natural numbers
late, with the built-in `natural-numbers` (§“Numbers and counters”). We make
them part of the core term language: the sort *nat* and the symbols `%1` and
`%+` are in `Terms.lean`, the adversary’s rule for numbers is in
`MessageDeduction.lean`, and the relation `<<` is in `FormulaSyntax.lean`. The
book does not define `<<` on terms other than numbers; `Subterm.lean` follows
the paper that introduced it.

The terms of rules and formulas, the messages and the two sides of an equation
are all terms of one type `Term`, which takes the fresh values, the public
constants and the variables as parameters (`Terms.lean`). Each kind of term
fixes them: a message has no variables, and an equation has neither fresh values
nor public constants. A substitution extends to all of them by one function,
`Term.subst` (`Substitutions.lean`).

The other files support these:
* The signature of a theory is data that the semantics shares with the DyLean
  interpretation: the names of function symbols, the built-in constants and the terms of
  equations (in `Terms.lean`), and `Signature.lean` (declarations, equations and
  built-ins).
* `Blocked.lean`: a sufficient condition for a restriction to follow from other
  restrictions, used when checking internal knowledge annotations.
* `Multiset.lean`: multisets, for the book’s notation in §“Transitions”.
* `Lemmas.lean`: lemmas about terms, multisets and executions, for proofs. The other files hold
  definitions only.

Lean needs a definition before its use, which differs from the book’s order in
one place: the clause for `<<` in `FormulaSemantics.lean` uses the AC axioms and
rewrite rules of the built-ins (`BuiltinEquationalTheories.lean`).
-/
import Tamarin.Semantics.Terms
import Tamarin.Semantics.Signature
import Tamarin.Semantics.Substitutions
import Tamarin.Semantics.TermEquality
import Tamarin.Semantics.FactsAndRules
import Tamarin.Semantics.MessageDeduction
import Tamarin.Semantics.Multiset
import Tamarin.Semantics.Transitions
import Tamarin.Semantics.ExecutionsAndTraces
import Tamarin.Semantics.FormulaSyntax
import Tamarin.Semantics.FormulaSemantics
import Tamarin.Semantics.Restrictions
import Tamarin.Semantics.Blocked
import Tamarin.Semantics.BuiltinEquationalTheories
import Tamarin.Semantics.Subterm
import Tamarin.Semantics.Guardedness
import Tamarin.Semantics.Lemmas
