import TamarinShared.ProtocolProofs.ProjectionFlow

namespace Tamarin.Semantics.Exposure.ProjectionFlow

/-- Only the fresh value named by this unary action is marked. Other values
allocated by the same rule, such as a public key identifier, stay distinct. -/
noncomputable def namedAtoms {E : List Equation} (tr : Trace FV PV E) (name : String) (n : FV) : Bits := by
  classical
  exact fun _ => decide (∃ t, tr.actionOccursAt ⟨name,false,[Msg.cls E (.fresh n)]⟩ t)

variable {T : Theory} {tr : Trace FV PV T.sig.equations}

theorem clearFresh {t r σ} (fire : FiringAt T tr t r σ)
    (clean : T.protocolAndDeductionRules.all (fun r => r.conclusions.all (·.name != "Fr")) = true)
    (ops : Operations) (name : String)
    (check : (T.protocolAndDeductionRules ++ [freshRule]).all (·.freshArgument name 0) = true)
    (v : Var) (sort : v.sort = .fresh) (prem : ⟨"Fr",false,[.var v]⟩ ∈ r.premises)
    (absent : ∀ a ∈ r.actions, a.inst T.sig.equations σ ≠ ⟨name,false,[Msg.cls _ (σ v)]⟩) :
    environment ops (namedAtoms tr name) σ v = clear := by
  classical
  have dom := fire.sorted v
  rw [sort] at dom
  obtain ⟨n,value⟩ := dom
  have p := List.mem_map_of_mem (f := Fact.inst T.sig.equations σ) prem
  have ground : ⟨"Fr",false,[Msg.cls T.sig.equations (.fresh n)]⟩ ∈ (r.inst T.sig.equations σ).premises := by
    simpa only [Rule.inst,Fact.inst,List.map_cons,List.map_nil,Term.inst_var,value] using p
  have unused : ¬∃ u, tr.actionOccursAt ⟨name,false,[Msg.cls _ (.fresh n)]⟩ u := by
    rintro ⟨u,h⟩
    have same := fire.timeOfFreshAction clean ground 0 check rfl h
    obtain ⟨a,ha,eq⟩ := List.mem_map.mp (fire.actionsAt (same ▸ h))
    exact absent a ha (value ▸ eq)
  unfold environment
  rw [value]
  funext path
  exact decide_eq_false unused

theorem clearIndependent {t r σ} (fire : FiringAt T tr t r σ)
    (clean : T.protocolAndDeductionRules.all (fun r => r.conclusions.all (·.name != "Fr")) = true)
    (ops : Operations) (name : String)
    (check : (T.protocolAndDeductionRules ++ [freshRule]).all (·.freshArgument name 0) = true)
    (v : Var) (eligible : independent name r v = true) :
    environment ops (namedAtoms tr name) σ v = clear := by
  simp only [independent,Bool.and_eq_true,beq_iff_eq,List.contains_iff_mem] at eligible
  obtain ⟨⟨sort,has⟩,absent⟩ := eligible
  exact clearFresh fire clean ops name check v sort has (fun a ha eq =>
    bne_iff_ne.mp (List.all_eq_true.mp absent a ha) (congrArg Fact.name eq))

theorem markedFresh {t r σ} (fire : FiringAt T tr t r σ) (ops : Operations) (name : String)
    (v : Var) (sort : v.sort = .fresh) (emits : ⟨name,false,[.var v]⟩ ∈ r.actions) (path : List Bool) :
    environment ops (namedAtoms tr name) σ v path = true := by
  classical
  have dom := fire.sorted v
  rw [sort] at dom
  obtain ⟨n,value⟩ := dom
  have act := fire.action _ emits
  change tr.actionOccursAt ⟨name,false,[Msg.cls _ (σ v)]⟩ t at act
  unfold environment
  rw [value] at act ⊢
  exact decide_eq_true (Exists.intro t act)

end Tamarin.Semantics.Exposure.ProjectionFlow
