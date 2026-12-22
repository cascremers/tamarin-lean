import TamarinShared.ProtocolProofs.AllocationSlots

namespace Tamarin.Semantics.Execution
variable {F P : Type} [PubConst P] {T : Theory} {ex : Execution F P T.sig.equations}

/-- Equal fresh allocations identify the ground rule instance. The names of its
conclusion facts survive substitution, so they also identify a source rule
whenever that list is unique in the theory. -/
theorem Fired.allocationConclusionNames {i j r s σ τ} (one : Fired T ex i r σ) (two : Fired T ex j s τ)
    (valid : ex.Valid T.sig T.protocolAndDeductionRules)
    (clean : T.protocolAndDeductionRules.all (fun r => r.conclusions.all (·.name != "Fr")) = true)
    {x y : TheoryTerm} (hx : ⟨"Fr",false,[x]⟩ ∈ r.premises) (hy : ⟨"Fr",false,[y]⟩ ∈ s.premises)
    (same : (x.inst σ).cls T.sig.equations = (y.inst τ).cls T.sig.equations) :
    r.conclusions.map Fact.name = s.conclusions.map Fact.name := by
  have eq := one.sameAllocation two valid clean same
    (List.mem_map_of_mem (f := Fact.inst T.sig.equations σ) hx)
    (List.mem_map_of_mem (f := Fact.inst T.sig.equations τ) hy)
  have names := congrArg (fun g : GroundRuleInstance F P T.sig.equations => g.conclusions.map Fact.name) eq
  simpa only [Rule.inst,List.map_map,Function.comp_def,Fact.inst] using names

end Tamarin.Semantics.Execution
