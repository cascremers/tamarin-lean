import TamarinShared.ProtocolProofs.AllocationCheck

namespace Tamarin.Semantics.Execution
variable {F P : Type} [PubConst P] {T : Theory} {ex : Execution F P T.sig.equations}

/-- Distinguish allocations by their actions when several source rules
produce exactly the same kinds of state facts. -/
def otherByActions (issuer : Rule) (key : Var) (r : Rule) (v : Var) :=
  v.sort == .fresh && r.premises.contains (freshSlot v) &&
    (r.actions.map Fact.name != issuer.actions.map Fact.name ||
     decide ([freshSlot v,freshSlot key].Sublist r.premises) ||
     decide ([freshSlot key,freshSlot v].Sublist r.premises))

theorem Fired.otherByActions_ne {i j r issuer σ τ} (fire : Fired T ex i r σ) (issue : Fired T ex j issuer τ)
    (valid : ex.Valid T.sig T.protocolAndDeductionRules)
    (clean : T.protocolAndDeductionRules.all (fun r => r.conclusions.all (·.name != "Fr")) = true)
    (unique : (T.protocolAndDeductionRules ++ [freshRule]).filter
      (fun r => r.actions.map Fact.name == issuer.actions.map Fact.name) = [issuer])
    {v key : Var} {slot : Nat} (atSlot : issuer.premises[slot]? = some (freshSlot key))
    (member : r ∈ T.protocolAndDeductionRules ++ [freshRule]) (different : otherByActions issuer key r v = true) :
    (σ v).cls T.sig.equations ≠ (τ key).cls T.sig.equations := by
  intro eq
  simp only [otherByActions,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,bne_iff_ne,List.contains_iff_mem,
    decide_eq_true_eq] at different
  obtain ⟨⟨_,has⟩,other⟩ := different
  have ground := fire.sameAllocation issue valid clean eq
    (List.mem_map_of_mem (f := Fact.inst T.sig.equations σ) has)
    (List.mem_map_of_mem (f := Fact.inst T.sig.equations τ) (List.mem_of_getElem? atSlot))
  have names : r.actions.map Fact.name = issuer.actions.map Fact.name := by
    simpa only [Rule.inst,List.map_map,Function.comp_def,Fact.inst] using
      congrArg (fun g : GroundRuleInstance F P T.sig.equations => g.actions.map Fact.name) ground
  rcases other with (diff | xy) | yx
  · exact diff names
  all_goals
    have h : r ∈ (T.protocolAndDeductionRules ++ [freshRule]).filter (fun s => s.actions.map Fact.name == issuer.actions.map Fact.name) :=
      List.mem_filter.mpr ⟨member,beq_iff_eq.mpr names⟩
    obtain rfl := List.mem_singleton.mp (unique ▸ h)
    apply fire.separateSlots issue valid clean (.var key) (.var v) slot atSlot _ eq
  · exact .inr xy
  · exact .inl yx

end Tamarin.Semantics.Execution
