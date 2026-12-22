import TamarinShared.ProtocolProofs.GroundActions

namespace Tamarin.Semantics.GroundExecution

variable {T : Theory}

/-- Keep the source position and full raw arguments together when checking a
formula over a concrete trace. Positions stored here are one-based. -/
def rows (steps : List (Application T)) (name : String) : List (Nat × List Message) :=
  steps.zipIdx.flatMap fun (a, i) =>
    (a.actions.filter (·.name == name)).map fun f => (i+1, f.args)

theorem row_of_occurs {steps : List (Application T)} {q : Rat} {f}
    (h : (actionsTrace steps).actionOccursAt f q) :
    ∃ row ∈ rows steps f.name, q = (row.1 : Rat) ∧ row.2.map (Msg.cls T.sig.equations) = f.args := by
  obtain ⟨i, a, hi, hq, hf⟩ := application_of_occurs h
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hf
  let raw := instantiate a.subst p
  refine ⟨(i+1, raw.args), List.mem_flatMap.mpr ⟨(a, i), ?_, ?_⟩, hq,
    congrArg Fact.args (quotient_instantiate _ _ _)⟩
  · exact List.mem_zipIdx_iff_getElem?.mpr (by simpa using hi)
  · exact List.mem_map.mpr ⟨raw, List.mem_filter.mpr ⟨List.mem_map.mpr ⟨p, hp, rfl⟩,
      by simp [raw, instantiate, Fact.inst]⟩, rfl⟩

theorem absent {steps : List (Application T)} {q : Rat} {f}
    (empty : positions steps f.name = []) (occ : (actionsTrace steps).actionOccursAt f q) : False := by
  obtain ⟨i, hi, _⟩ := position_of_occurs occ
  rw [empty] at hi
  exact List.not_mem_nil hi

end Tamarin.Semantics.GroundExecution
