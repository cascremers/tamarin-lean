import TamarinShared.ProtocolProofs.AllocationShape

namespace Tamarin.Semantics.Execution
abbrev freshSlot (v : Var) : Fact TheoryTerm := ⟨"Fr",false,[.var v]⟩

/-- Identify fresh inputs allocated by a different kind of rule or in a distinct
position of the issuing rule. The latter case uses the order of two premises. -/
def otherAllocation (issuer : Rule) (key : Var) (r : Rule) (v : Var) :=
  v.sort == .fresh && r.premises.contains (freshSlot v) &&
    (r.conclusions.map Fact.name != issuer.conclusions.map Fact.name ||
     decide ([freshSlot v,freshSlot key].Sublist r.premises) ||
     decide ([freshSlot key,freshSlot v].Sublist r.premises))

theorem otherAllocation_fresh {issuer key r v} (h : otherAllocation issuer key r v = true) : v.sort = .fresh := by
  simp only [otherAllocation,Bool.and_eq_true,beq_iff_eq] at h
  exact h.1.1

theorem Fired.otherAllocation_ne {F P : Type} [PubConst P] {T : Theory} {ex : Execution F P T.sig.equations}
    {i j r issuer σ τ} (fire : Fired T ex i r σ) (issue : Fired T ex j issuer τ)
    (valid : ex.Valid T.sig T.protocolAndDeductionRules)
    (clean : T.protocolAndDeductionRules.all (fun r => r.conclusions.all (·.name != "Fr")) = true)
    (unique : (T.protocolAndDeductionRules ++ [freshRule]).filter
      (fun r => r.conclusions.map Fact.name == issuer.conclusions.map Fact.name) = [issuer])
    {v key : Var} {slot : Nat} (atSlot : issuer.premises[slot]? = some (freshSlot key))
    (member : r ∈ T.protocolAndDeductionRules ++ [freshRule]) (different : otherAllocation issuer key r v = true) :
    (σ v).cls T.sig.equations ≠ (τ key).cls T.sig.equations := by
  intro eq
  simp only [otherAllocation,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,bne_iff_ne,List.contains_iff_mem,
    decide_eq_true_eq] at different
  obtain ⟨⟨_,has⟩,other⟩ := different
  have names := fire.allocationConclusionNames issue valid clean (x := .var v) (y := .var key)
    has (List.mem_of_getElem? atSlot) eq
  rcases other with (diff | xy) | yx
  · exact diff names
  all_goals
    have h : r ∈ (T.protocolAndDeductionRules ++ [freshRule]).filter
        (fun s => s.conclusions.map Fact.name == issuer.conclusions.map Fact.name) :=
      List.mem_filter.mpr ⟨member,beq_iff_eq.mpr names⟩
    obtain rfl := List.mem_singleton.mp (unique ▸ h)
    apply fire.separateSlots issue valid clean (.var key) (.var v) slot atSlot _ eq
  · exact .inr xy
  · exact .inl yx

end Tamarin.Semantics.Execution
