import TamarinShared.ProtocolProofs.GroundActions

namespace Tamarin.Semantics.GroundExecution

variable {T : Theory} {α : Type _}

/-- Index and projected arguments of each occurrence of a named action. -/
def observations (steps : List (Application T)) (name : String)
    (key : List (MsgE FV PV T.sig.equations) → α) : List (Nat × α) :=
  steps.zipIdx.flatMap fun (a, i) =>
    ((a.ground.actions.filter (·.name == name)).map fun f => (i, key f.args))

theorem position_of_observation {steps : List (Application T)} {name : String}
    {key : List (MsgE FV PV T.sig.equations) → α} {row}
    (h : row ∈ observations steps name key) : row.1 ∈ positions steps name := by
  obtain ⟨⟨a, i⟩, hi, hrow⟩ := List.mem_flatMap.mp h
  obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hrow
  obtain ⟨hf, nameEq⟩ := List.mem_filter.mp hf
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hf
  have hai : steps[i]? = some a := by
    simpa using List.mem_zipIdx_iff_getElem?.mp hi
  refine List.mem_filter.mpr ⟨List.mem_range.mpr (List.getElem?_eq_some_iff.mp hai).1, ?_⟩
  simp only [hai, Option.any_some, List.any_eq_true]
  exact ⟨p, hp, nameEq⟩

theorem observation_of_occurs {steps : List (Application T)} {q : Rat} {f}
    (key : List (MsgE FV PV T.sig.equations) → α)
    (h : (actionsTrace steps).actionOccursAt f q) :
    ∃ i, (i, key f.args) ∈ observations steps f.name key ∧ q = ((i + 1 : Nat) : Rat) := by
  obtain ⟨i, a, hi, hq, hf⟩ := application_of_occurs h
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp hi
  refine ⟨i, List.mem_flatMap.mpr ⟨(steps[i], i), ?_, ?_⟩, hq⟩
  · exact List.mem_zipIdx_iff_getElem?.mpr (by simpa using List.getElem?_eq_getElem hi)
  · exact List.mem_map.mpr ⟨f, List.mem_filter.mpr ⟨hf, by simp⟩, rfl⟩

/-- Two occurrences with equal projected keys satisfy any time relation checked
on all matching rows. The projections take messages modulo the original equations. -/
theorem times_matching {steps : List (Application T)} {p q : Rat} {f g}
    (key₁ key₂ : List (MsgE FV PV T.sig.equations) → α) (rel : Rat → Rat → Prop)
    (check : ∀ a ∈ observations steps f.name key₁, ∀ b ∈ observations steps g.name key₂,
      a.2 = b.2 → rel ((a.1 + 1 : Nat) : Rat) ((b.1 + 1 : Nat) : Rat))
    (hf : (actionsTrace steps).actionOccursAt f p) (hg : (actionsTrace steps).actionOccursAt g q)
    (keys : key₁ f.args = key₂ g.args) : rel p q := by
  obtain ⟨i, hi, rfl⟩ := observation_of_occurs key₁ hf
  obtain ⟨j, hj, rfl⟩ := observation_of_occurs key₂ hg
  exact check _ hi _ hj keys

end Tamarin.Semantics.GroundExecution
