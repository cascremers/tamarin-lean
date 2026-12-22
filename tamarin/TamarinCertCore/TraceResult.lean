import Tamarin.DSL.Values
import Tamarin.Semantics.Blocked

/-! The statement shared by all certificate paths that conclude an ordinary trace
    verdict. An annotated graph result has a different type. -/
namespace Tamarin.Cert
open Tamarin.Semantics

/-- Internal knowledge annotations cannot be tested as ordinary trace actions. -/
def traceActions (f : Formula) : Bool :=
  f.actions.all fun a => a.name != "KU" && a.name != "KD"

/-- A KU restriction is admissible only when another restriction precludes its guard. -/
def traceRestrictions (T : Theory) : Bool :=
  T.redundantKU && T.restrictions.all fun f => f.actions.all (·.name != "KD")

inductive TraceVerdict where
  | certified
  | attack
  | noTrace

def TraceVerdict.accepts : TraceVerdict → TraceQuantifier → Bool
  | .certified, _ | .attack, .allTraces | .noTrace, .existsTrace => true
  | _, _ => false

def TraceVerdict.statement (v : TraceVerdict) (p : Prop) : Prop :=
  match v with
  | .certified => p
  | .attack | .noTrace => ¬ p

/-- All side conditions are positive obligations, including for a negative verdict.
    Only the original lemma's truth value is negated. -/
structure TraceResult (T : Theory) (L : Lemma) (v : TraceVerdict) : Prop where
  member : L ∈ T.lemmas
  actions : traceActions L.formula = true
  restrictions : traceRestrictions T = true
  quantifier : v.accepts L.traceQuantifier = true
  proof : v.statement (Holds FV PV T L)

/-- A trace result cannot mention internal knowledge, even under negation or binders. -/
theorem TraceResult.external {T L v} (r : TraceResult T L v)
    {a} (ha : a ∈ L.formula.actions) : a.name ≠ "KU" ∧ a.name ≠ "KD" := by
  have h := List.all_eq_true.mp r.actions a ha
  simpa using h

end Tamarin.Cert
