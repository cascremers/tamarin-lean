import TamarinShared.ProtocolProofs.ConstructorSchedule

namespace Tamarin.Semantics.ConstructorOccurrence
open Exposure

/-- Only sources able to use a protected argument can produce a matching
application. Forwarded variables remain candidates if their source is unknown. -/
def Layer.sources {T ex} (L : Layer T ex) (next : Pattern) (cols : Columns) (arg : Nat) :=
  (obligations next cols (T.protocolAndDeductionRules ++ [freshRule])).filter
    (fun ep => !(checkedInputs L.check arg ep.1 ep.2))

theorem Layer.origin {T ex} (L : Layer T ex) (valid : ex.Valid T.sig T.protocolAndDeductionRules)
    (next : Pattern) (cols : Columns) (want : List (Q T.sig.equations)) (ok : (model next (exactArgs want)).Respects T.sig.equations)
    (arg : Nat) (path : List Bool) (marked : guardedBy L.symbol L.guard L.laws arg path want = true)
    {i r σ} (fire : Execution.Fired T ex i r σ) (p : Fact TheoryTerm) (mem : p ∈ r.premises)
    (bad : ¬ Clear (exactArgs want) ok cols (p.inst _ σ)) :
    ∃ ep ∈ L.sources next cols arg, ∃ τ j, j < i ∧ Execution.Fired T ex j ep.1 τ ∧ value next (exactArgs want) τ ep.2 ≠ clear := by
  obtain ⟨ep,he,τ,j,lt,made,hit⟩ := earlier next _ ok cols valid fire p mem bad
  refine ⟨ep,List.mem_filter.mpr ⟨he,?_⟩,τ,j,lt,made,hit⟩
  change (!checkedInputs L.check arg ep.1 ep.2) = true
  cases h : checkedInputs L.check arg ep.1 ep.2 with
  | false => rfl
  | true =>
    have clear := L.clearSite made next arg path ep.2 h
    obtain ⟨rr,s⟩ := ep
    cases s with
    | «variable» => contradiction
    | application xs =>
      have same := arguments_of_hit hit
      have bit := congrFun clear []
      change guardedBy L.symbol L.guard L.laws arg path (xs.map (fun x => (x.inst τ).cls _)) = false at bit
      rw [same,marked] at bit
      contradiction

end Tamarin.Semantics.ConstructorOccurrence
