import TamarinShared.ProtocolProofs.ExposureFlow
import TamarinShared.ProtocolProofs.ExecutionInvariant

namespace Tamarin.Semantics.Exposure
variable {T : Theory} {ex : Execution FV PV T.sig.equations}

/-- A fresh variable allocated outside all emitters of the specified action
cannot contain a name allocated by one of those emitters. -/
theorem clearIndependentAllocation {tag : Nat} {name : String}
    (valid : ex.Valid T.sig T.protocolAndDeductionRules)
    (clean : T.protocolAndDeductionRules.all (fun r => r.conclusions.all (·.name != "Fr")) = true)
    (origin : Execution.AllocatedAt ex name (Msg.cls T.sig.equations (.fresh tag)))
    {i r σ} (fire : Execution.Fired T ex i r σ) {v : Var} (ok : independent name r v = true) :
    env tag σ v = clear := by
  simp only [independent,Bool.and_eq_true,beq_iff_eq,List.contains_iff_mem] at ok
  obtain ⟨⟨sort,has⟩,absent⟩ := ok
  apply clear_of_separate_fresh (fire.firingAt valid) v sort
  intro same
  have used : ⟨"Fr",false,[Msg.cls T.sig.equations (σ v)]⟩ ∈ (r.inst _ σ).premises :=
    List.mem_map_of_mem (f := Fact.inst T.sig.equations σ) has
  rw [same] at used
  obtain ⟨a,ha,eq⟩ := (fire.allocated_iff valid clean used name).mp origin
  exact bne_iff_ne.mp (List.all_eq_true.mp absent a ha) eq

end Tamarin.Semantics.Exposure
