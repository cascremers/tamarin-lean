import TamarinShared.ProtocolProofs.ExecutionAgreement
import TamarinShared.ProtocolProofs.FiringFresh

namespace Tamarin.Semantics.Execution
variable {F P : Type} [PubConst P] {T : Theory} {ex : Execution F P T.sig.equations}

private abbrev fr {α : Type} (x : α) : Fact α := ⟨"Fr",false,[x]⟩

/-- Distinct fresh slots in one rule remain distinct even when comparing two
different firings. Equal allocations would identify the entire rule instance. -/
theorem Fired.separateSlots {i j r σ τ} (left : Fired T ex i r σ) (right : Fired T ex j r τ)
    (valid : ex.Valid T.sig T.protocolAndDeductionRules)
    (clean : T.protocolAndDeductionRules.all (fun r => r.conclusions.all (·.name != "Fr")) = true)
    (x y : TheoryTerm) (slot : Nat) (atSlot : r.premises[slot]? = some (fr x))
    (two : [fr x,fr y].Sublist r.premises ∨ [fr y,fr x].Sublist r.premises) :
    (y.inst σ).cls T.sig.equations ≠ (x.inst τ).cls T.sig.equations := by
  intro eq
  have hx := List.mem_of_getElem? atSlot
  have hy : fr y ∈ r.premises := by
    rcases two with h | h <;> exact h.subset (by simp)
  have both := left.sameAllocation right valid clean eq
    (List.mem_map_of_mem (f := Fact.inst T.sig.equations σ) hy) (List.mem_map_of_mem (f := Fact.inst T.sig.equations τ) hx)
  have same := congrArg (fun g : GroundRuleInstance F P T.sig.equations => g.premises[slot]?.bind (fun f => f.args[0]?)) both
  simp only [Rule.inst,List.getElem?_map,atSlot,Option.map_some,Option.bind_some,Fact.inst,fr,List.map_cons,List.map_nil,
    List.getElem?_cons_zero,Option.some.injEq] at same
  rcases two with h | h
  · exact (left.firingAt valid).distinctFreshPremises clean (h.map (Fact.inst _ σ)) (same.trans eq.symm)
  · exact (left.firingAt valid).distinctFreshPremises clean (h.map (Fact.inst _ σ)) (eq.trans same.symm)

/-- Allocations from rules distinguished by an action name cannot coincide. -/
theorem Fired.separateByAction {i j r r' σ τ} (fire : Fired T ex i r σ) (made : Fired T ex j r' τ)
    (valid : ex.Valid T.sig T.protocolAndDeductionRules)
    (clean : T.protocolAndDeductionRules.all (fun r => r.conclusions.all (·.name != "Fr")) = true)
    (x y : TheoryTerm) (hx : fr x ∈ r.premises) (hy : fr y ∈ r'.premises)
    (label : String) (right : r'.actions.any (·.name == label) = true) (left : r.actions.all (·.name != label) = true) :
    (x.inst σ).cls T.sig.equations ≠ (y.inst τ).cls T.sig.equations := by
  intro eq
  have used : fr ((x.inst σ).cls T.sig.equations) ∈ (r.inst T.sig.equations σ).premises := List.mem_map_of_mem (f := Fact.inst T.sig.equations σ) hx
  have target : fr ((y.inst τ).cls T.sig.equations) ∈ (r'.inst T.sig.equations τ).premises := List.mem_map_of_mem (f := Fact.inst T.sig.equations τ) hy
  obtain ⟨p,hp,name⟩ := List.any_eq_true.mp right
  have allocated := (made.allocated_iff valid clean target label).mpr ⟨p,hp,beq_iff_eq.mp name⟩
  rw [← eq] at allocated
  obtain ⟨a,ha,yes⟩ := (fire.allocated_iff valid clean used label).mp allocated
  exact bne_iff_ne.mp (List.all_eq_true.mp left a ha) yes

end Tamarin.Semantics.Execution
