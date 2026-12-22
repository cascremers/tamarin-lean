import TamarinShared.ProtocolProofs.ProjectionMarks

namespace Tamarin.Semantics.Exposure.ProjectionFlow

/-- A message cannot occur both at a marked path and in a wholly clear
network field. Both invariants are checked over all protocol and deduction rules. -/
theorem disjoint {T : Theory} {tr : Trace FV PV T.sig.equations}
    (valid : IsTrace T.sig T.protocolAndDeductionRules tr)
    (ops : Operations) (name : String) (ok : (algebra ops (namedAtoms tr name)).Respects T.sig.equations)
    (cols : Columns) (extra : Rule → Var → Bool) (paths : Paths)
    (negative : (T.protocolAndDeductionRules ++ [freshRule]).all (check ops cols extra) = true)
    (positive : (T.protocolAndDeductionRules ++ [freshRule]).all (checkMarks ops paths name) = true)
    (exceptions : ∀ {i r σ}, FiringAt T tr i r σ → r ∈ T.protocolAndDeductionRules ++ [freshRule] →
      ∀ v, extra r v = true → environment ops (namedAtoms tr name) σ v = clear)
    {f g t u} (a : tr.actionOccursAt f t) (b : tr.actionOccursAt g u)
    {x : MsgE FV PV T.sig.equations} {path : List Bool}
    (marked : (x,path) ∈ fields paths f) (visible : x ∈ select cols g) : False := by
  obtain ⟨ex,v,rfl⟩ := valid
  have good := Execution.valid_action_invariant v (Safe ok cols) (by
    intro i r σ fire hr pre p hp
    exact preserves (T := T) ok cols fire.sorted extra (List.all_eq_true.mp negative r hr)
      (exceptions (fire.firingAt v) hr) pre p hp) b
  have origin := Execution.valid_action_invariant v (Marked ok paths) (by
    intro i r σ fire hr pre p hp
    exact preservesMarks (fire.firingAt v) ops name ok paths (List.all_eq_true.mp positive r hr) pre p hp) a
  have bit := origin (x,path) marked
  change (algebra ops (namedAtoms ex.trace name)).onClass ok x path = true at bit
  rw [good x visible] at bit
  exact Bool.noConfusion bit

end Tamarin.Semantics.Exposure.ProjectionFlow
