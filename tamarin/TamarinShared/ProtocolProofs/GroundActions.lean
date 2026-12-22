import TamarinShared.ProtocolProofs.GroundExecution

namespace Tamarin.Semantics.GroundExecution

variable {T : Theory}

/-- Zero-based application indices at which a named action can occur. -/
def positions (as : List (Application T)) (name : String) : List Nat :=
  (List.range as.length).filter fun i =>
    (as[i]?).any fun a => a.rule.actions.any (fun f => f.name == name)

theorem application_of_occurs {as : List (Application T)} {q : Rat} {f}
    (occ : (actionsTrace as).actionOccursAt f q) :
    ∃ (i : Nat) (a : Application T), as[i]? = some a ∧ q = ((i + 1 : Nat) : Rat) ∧
      f ∈ a.ground.actions := by
  obtain ⟨k, rfl, ⟨hk, hlen⟩, h⟩ := occ
  cases k with
  | zero => omega
  | succ i =>
    simp only [actionsTrace, List.length_map] at hlen
    have hi : i < as.length := by omega
    refine ⟨i, as[i], List.getElem?_eq_getElem hi, rfl, ?_⟩
    simpa [Trace.at, actionsTrace, List.getElem?_map, List.getElem?_eq_getElem hi] using h

theorem position_of_occurs {as : List (Application T)} {q : Rat} {f}
    (occ : (actionsTrace as).actionOccursAt f q) :
    ∃ i ∈ positions as f.name, q = ((i + 1 : Nat) : Rat) := by
  obtain ⟨i, a, hi, hq, hf⟩ := application_of_occurs occ
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hf
  refine ⟨i, List.mem_filter.mpr ⟨List.mem_range.mpr (List.getElem?_eq_some_iff.mp hi).1, ?_⟩, hq⟩
  simp only [hi, Option.any_some, List.any_eq_true, beq_iff_eq]
  exact ⟨p, hp, rfl⟩

/-- An occurrence in an extended run belongs to the original prefix when all
applications with its action label precede the extension. -/
theorem occurs_in_prefix (pre extra : List (Application T)) {q : Rat} {f}
    (before : (positions (pre ++ extra) f.name).all (· < pre.length) = true)
    (seen : (actionsTrace (pre ++ extra)).actionOccursAt f q) :
    (actionsTrace pre).actionOccursAt f q := by
  obtain ⟨i, a, hi, rfl, member⟩ := application_of_occurs seen
  obtain ⟨j, hj, eq⟩ := position_of_occurs seen
  have same : i + 1 = j + 1 := Rat.natCast_inj.mp eq
  have hjlt : j < pre.length := of_decide_eq_true (List.all_eq_true.mp before j hj)
  have bound : i < pre.length := by omega
  rw [List.getElem?_append_left bound] at hi
  refine ⟨i+1, rfl, ⟨by omega, ?_⟩, ?_⟩
  · simpa [actionsTrace] using (show i + 1 ≤ pre.length by omega)
  · simpa only [Trace.at, actionsTrace, Nat.add_sub_cancel, List.getElem?_map,
      hi, Option.map_some, Option.getD_some] using member

/-- A finite certificate can compare the times of two action labels even when
their ground arguments need reasoning modulo the model's equations. -/
theorem times_related {as : List (Application T)} {p q : Rat} {f g}
    (rel : Rat → Rat → Prop)
    (check : ∀ i ∈ positions as f.name, ∀ j ∈ positions as g.name,
      rel ((i + 1 : Nat) : Rat) ((j + 1 : Nat) : Rat))
    (hf : (actionsTrace as).actionOccursAt f p) (hg : (actionsTrace as).actionOccursAt g q) :
    rel p q := by
  obtain ⟨i, hi, rfl⟩ := position_of_occurs hf
  obtain ⟨j, hj, rfl⟩ := position_of_occurs hg
  exact check i hi j hj

/-- Raw argument lists of the named actions in a ground execution. -/
def arguments (as : List (Application T)) (name : String) : List (List Message) :=
  ((as.flatMap Application.actions).filter (·.name == name)).map (·.args)

theorem arguments_of_occurs {as : List (Application T)} {q : Rat} {f}
    (occ : (actionsTrace as).actionOccursAt f q) :
    ∃ xs ∈ arguments as f.name, xs.map (Msg.cls T.sig.equations) = f.args := by
  obtain ⟨i, a, hi, _, hf⟩ := application_of_occurs occ
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hf
  refine ⟨(instantiate a.subst p).args, List.mem_map.mpr ⟨_, ?_, rfl⟩, ?_⟩
  · exact List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨a, List.mem_of_getElem? hi,
      List.mem_map.mpr ⟨p, hp, rfl⟩⟩, by simp [instantiate, Fact.inst]⟩
  · exact congrArg Fact.args (quotient_instantiate _ _ _)

theorem equal_arguments {as : List (Application T)} {name : String} {q : Rat} {x y : Message}
    (check : ∀ xs ∈ arguments as name, ∃ a b, xs = [a,b] ∧ EqE T.sig.equations a b)
    (occ : (actionsTrace as).actionOccursAt
      ⟨name, false, [x.cls T.sig.equations, y.cls T.sig.equations]⟩ q) :
    EqE T.sig.equations x y := by
  obtain ⟨xs, hxs, h⟩ := arguments_of_occurs occ
  obtain ⟨a, b, rfl, he⟩ := check xs hxs
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at h
  exact Msg.cls_eq_iff.mp (h.1.symm.trans ((Msg.cls_eq_iff.mpr he).trans h.2))

end Tamarin.Semantics.GroundExecution
