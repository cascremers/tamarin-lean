import Tamarin.Semantics.Transitions

/-! # Executions and traces

The Tamarin book defines executions and traces in the chapter “Foundations of
Protocol Modeling in Tamarin”, §“Executions and traces”, the second part of
§“The semantics of Tamarin's rules”.

An execution of R with respect to an equational theory E is an alternating
sequence of states and ground rule instances `[S₀, [l₁]--[a₁]->[r₁], S₁, …,
[lₖ]--[aₖ]->[rₖ], Sₖ]` such that

 * (E1) `S₀` is the empty multiset,
 * (E2) each `(Sᵢ₋₁, [lᵢ]--[aᵢ]->[rᵢ], Sᵢ)` is a step of `steps(R)` (`Transitions.lean`), and
 * (E3) no two steps are instances of the Fresh rule `[ ]--[ ]->[ Fr(n) ]` with the same value `n`.

The trace of the execution is the sequence of its actions, `[set(a₁), …, set(aₖ)]`. idx(tr) is the set of all indices of the trace tr, and we write trᵢ for the i-th entry of the trace tr.

As in Tamarin's book semantics, we don't fix the type of the sets FreshValue and PubConst: they are parameters.
-/

namespace Tamarin.Semantics

variable {FreshValue PublicConstant : Type} [PubConst PublicConstant]

variable {E : List Equation}

/-! ## Executions -/

/-- An execution is an alternating sequence of states and steps, ending in a
  state (odd length): StepSequence is an execution without the initial state, so
  it is an even-length alternation of steps and states. -/
abbrev StepSequence (FreshValue PublicConstant : Type) (E : List Equation) :=
  List (GroundRuleInstance FreshValue PublicConstant E × State FreshValue PublicConstant E)

/-- An execution as an alternating sequence of states and steps ending in a
  state. -/
structure Execution (FreshValue PublicConstant : Type) (E : List Equation) where
  /-- The first state `S₀`. A valid execution starts from the empty multiset (E1). -/
  init : State FreshValue PublicConstant E
  /-- The rule instances `[lᵢ]--[aᵢ]->[rᵢ]`, each with its state `Sᵢ`. -/
  seq : StepSequence FreshValue PublicConstant E

/-- The fresh rule Fr is always part of the execution model because the
  execution model directly restricts it, as in the book. -/
def freshInst (n : MsgE FreshValue PublicConstant E) : GroundRuleInstance FreshValue PublicConstant E :=
  { premises := [], actions := [], conclusions := [⟨"Fr", false, [n]⟩] }

/-- Condition (E1): the execution starts from the empty multiset. -/
def Execution.startsEmpty (ex : Execution FreshValue PublicConstant E) : Prop :=
  ex.init = Multiset.empty

/-- Condition (E2), from the state `S` on: each rule instance of the sequence is a step of
`steps(R)` from the state before it to the state paired with it. -/
def followsSteps (sig : Signature) (R : List Rule) :
    State FreshValue PublicConstant E →
    StepSequence FreshValue PublicConstant E → Prop
  | _, [] => True
  | S, (g, S') :: rest => Steps sig R S g S' ∧ followsSteps sig R S' rest

/-- Condition (E3): no two steps of the sequence are the instance of the Fresh rule for the
same value. The value is a message modulo E, so that “equality here is modulo the equational
theory E”. -/
def freshValuesUnique (seq : StepSequence FreshValue PublicConstant E) : Prop :=
  ∀ (i j : Nat) (n : MsgE FreshValue PublicConstant E),
    (seq[i]?.map Prod.fst) = some (freshInst n) →
    (seq[j]?.map Prod.fst) = some (freshInst n) → i = j

/-- The book numbers the conditions (E1) empty initial state, (E2) valid transitions and
(E3) uniqueness of generated fresh values across the execution, modulo E. -/
def Execution.Valid (sig : Signature) (R : List Rule) (ex : Execution FreshValue PublicConstant E) : Prop :=
  ex.startsEmpty ∧ followsSteps sig R ex.init ex.seq ∧ freshValuesUnique ex.seq

/-! [SemanticsTests.lean](../../TamarinStandaloneTests/SemanticsTests.lean)
checks the book’s EX1 and EX2. Its `notE3_invalid` example fires two
individually valid Fresh steps that generate the same value.
-/

/-! ## Traces -/

/-- A trace: for each step, the set `set(aᵢ)` of its actions, as a predicate on ground
facts. -/
abbrev Trace (FreshValue PublicConstant : Type) (E : List Equation) := List (GFact FreshValue PublicConstant E → Prop)

/-- Each step contributes one set of actions, including an empty set for a silent step. -/
def traceOf (seq : StepSequence FreshValue PublicConstant E) :
    Trace FreshValue PublicConstant E :=
  seq.map (fun p f => f ∈ p.1.actions)

/-- The trace of an execution, `[set(a₁), …, set(aₖ)]`. -/
def Execution.trace (ex : Execution FreshValue PublicConstant E) : Trace FreshValue PublicConstant E :=
  traceOf ex.seq

/-- `tr` is a trace of the rules `R`: the trace of an execution that satisfies (E1) to (E3).
These are the elements of the book’s `traces(R)`. The Fresh rule need not be in `R`, since
`Steps` adds it. -/
def IsTrace (sig : Signature) (R : List Rule) (tr : Trace FreshValue PublicConstant E) : Prop :=
  ∃ ex : Execution FreshValue PublicConstant E, ex.Valid sig R ∧ ex.trace = tr

/-- The book numbers trace positions from 1, so we follow that convention, but it does not impact the semantics since we can only express ordering and equality on the timepoints. -/
def idx (tr : Trace FreshValue PublicConstant E) (k : Nat) : Prop := 1 ≤ k ∧ k ≤ tr.length

/-- The book’s `trᵢ`, the `k`-th entry of the trace, counted from 1. It is the empty set for
`k` greater than the length. For `k = 0` it is the first entry, as subtraction on `Nat` stops
at zero, so a use must also ask for `idx tr k`, as `Trace.actionOccursAt` does. -/
def Trace.at (tr : Trace FreshValue PublicConstant E) (k : Nat) : GFact FreshValue PublicConstant E → Prop :=
  (tr[k - 1]?).getD (fun _ => False)

end Tamarin.Semantics
