import Tamarin.Semantics.FactsAndRules
import Tamarin.Semantics.Signature

/-! # The syntax of trace formulas

The Tamarin book gives the syntax of trace formulas in the chapter “Specifying
Trace Properties in Tamarin”, §“Syntax”.

A formula quantifies over messages and timepoints (`All`, `Ex`) and combines its
atoms with `==>`, `&`, `|` and `not`. Tamarin also accepts `<=>`, `T` and `F`, which are not explicitly listed in the first edition of the book.
The atoms are

* `f @ #i`: the action `f` occurs at the timepoint `#i`,
* `#i < #j` and `#i = #j`: the order and equality of timepoints,
* `x = y`: the equality of messages, modulo the equations,
* `s << t`: `s` is a strict subterm of `t`, which on numbers is the order `<`.

Predicates `Pred(t1, …, tn)` are shorthands that the DSL expands before a
formula becomes data (§“Predicates”).
-/

namespace Tamarin.Semantics

/-- The book writes `#i` for a variable of the separate timepoint sort (§“Syntax”). -/
structure TimepointVar where
  name : String
  deriving DecidableEq, Repr

/-- A quantified variable: a message variable of one of the sorts of `Terms.lean`, or a
timepoint variable. -/
inductive QVar where
  | msg (x : Var)
  | time (i : TimepointVar)
  deriving DecidableEq, Repr

/-- A block such as `All x y.` expands to nested quantifiers. The book
  introduces `<<` (or `⊏`) as strict order on numbers in §“Numbers and
  counters”. `<<` allows arbitrary message terms on either side, because it is
  also for the subterm relation. -/
inductive Formula where
  /-- `fa @ #i`: the action `fa` occurs at the timepoint `#i`. -/
  | action (fa : Fact TheoryTerm) (i : TimepointVar)
  /-- `#i < #j`. -/
  | tless (i j : TimepointVar)
  /-- `#i = #j`. -/
  | teq (i j : TimepointVar)
  /-- `s = t`, equality of messages modulo E. -/
  | eq (s t : TheoryTerm)
  /-- `s << t`: `s` is a strict subterm of `t` (`Subterm.lean`). -/
  | subterm (s t : TheoryTerm)
  /-- The formula `T`. It is `protected`: in declarations about formulas, such as
  `Formula.isGuard`, a plain `true` remains the Boolean. -/
  | protected true
  /-- The formula `F`. -/
  | protected false
  /-- `not g`. -/
  | not (g : Formula)
  /-- `g & h`. -/
  | and (g h : Formula)
  /-- `g | h`. -/
  | or (g h : Formula)
  /-- `g ==> h`. -/
  | imp (g h : Formula)
  /-- `g <=> h`, which Tamarin accepts and the book’s list of connectives does not have. -/
  | iff (g h : Formula)
  /-- `All x. g`, for one message or timepoint variable. -/
  | all (x : QVar) (g : Formula)
  /-- `Ex x. g`, for one message or timepoint variable. -/
  | ex (x : QVar) (g : Formula)
  deriving Repr, Inhabited

/-- The actions of a formula. -/
def Formula.actions : Formula → List (Fact TheoryTerm)
  | .action fa _ => [fa]
  | .not g => g.actions
  | .and g h => g.actions ++ h.actions
  | .or g h => g.actions ++ h.actions
  | .imp g h => g.actions ++ h.actions
  | .iff g h => g.actions ++ h.actions
  | .all _ g => g.actions
  | .ex _ g => g.actions
  | _ => []

/-! ## Reducible function symbols
The book excludes reducible symbols from trace formulas (§“Syntax”, §“Error
messages and solutions”).

A reducible symbol may disappear when we rewrite a term with the equations. For
example, `adec` is reducible under `adec(aenc(m, pk(k)), k) = m`, while `aenc`
is not, and only `aenc` may occur in formulas.
-/
def isReducible (sig : Signature) (f : FunctionSymbolName) : Bool :=
  (sig.rules.any fun r => match r.lhs with
    | .app g _ => g == f
    | .var _ => false) ||
  ((sig.xor && f == ("xor" : FunctionSymbolName)) ||
   (sig.dh && ((["exp", "inv", "mult"] : List FunctionSymbolName).contains f ||
     (sig.bp && Signature.bpSyms.contains f)))) ||
  sig.ac.any (fun s => s.name == f && s.unit.isSome)

/-! ## Lemmas, restrictions and theories

A lemma states a formula about the traces of a theory. They are implicitly
considered to be ‘all-traces’ lemmas unless stated as an 'exists-trace' lemma.
-/

/-- The two kinds of lemmas (chapter “Specifying Trace Properties in Tamarin”). `Holds`
(`Restrictions.lean`) gives each its meaning. -/
inductive TraceQuantifier where
  /-- The formula holds for all traces; the default, also written `all-traces`. -/
  | allTraces
  /-- The formula holds for at least one trace (`exists-trace`). -/
  | existsTrace
  deriving DecidableEq, Repr

structure Lemma where
  /-- The name of the lemma. The semantics does not read it. -/
  name : String
  /-- Whether the lemma is about all traces or about some trace. -/
  traceQuantifier : TraceQuantifier
  /-- The trace formula. Its free variables are read as universally quantified (`Models`). -/
  formula : Formula
  deriving Repr

/--
A theory consists of its signature, its rules, its restrictions and its lemmas.
Restrictions have the same format as lemmas, but they limit the traces that we
consider (§“Restrictions”, `Restrictions.lean`).
-/
structure Theory where
  /-- The signature, which gives the equations E, the messages and the adversary’s rules. -/
  sig : Signature
  /-- The theory’s own rules, without the Fresh rule and the adversary’s rules, which
  `Theory.protocolAndDeductionRules` and `Steps` add. -/
  rules : List Rule
  /-- The restrictions, with those that the reader made from the restrictions embedded in
  rules. -/
  restrictions : List Formula
  /-- The lemmas. `Holds` speaks of one lemma at a time and does not read this list. -/
  lemmas : List Lemma

end Tamarin.Semantics
