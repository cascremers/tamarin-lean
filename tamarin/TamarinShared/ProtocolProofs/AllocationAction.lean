import TamarinShared.ProtocolProofs.ExecutionInvariant

namespace Tamarin.Semantics.Execution
variable {F P : Type} [PubConst P] {T : Theory} {ex : Execution F P T.sig.equations}

/-- The step consuming a fresh value performed the specified ground action. -/
def AllocatedWithAction {E : List Equation} (ex : Execution F P E) (x : MsgE F P E)
    (action : GFact F P E) : Prop :=
  ∃ (i : Nat) (hi : i < ex.seq.length), ⟨"Fr",false,[x]⟩ ∈ ex.seq[i].1.premises ∧ action ∈ ex.seq[i].1.actions

theorem Fired.allocation_action {i r σ} (fire : Fired T ex i r σ) (valid : ex.Valid T.sig T.protocolAndDeductionRules)
    (clean : T.protocolAndDeductionRules.all (fun r => r.conclusions.all (·.name != "Fr")) = true)
    (x : MsgE F P T.sig.equations) (fresh : ⟨"Fr",false,[x]⟩ ∈ (r.inst _ σ).premises) (action) :
    AllocatedWithAction ex x action ↔ action ∈ (r.inst _ σ).actions := by
  constructor
  · rintro ⟨j,hj,hfr,act⟩
    obtain rfl := ex.fresh_consumers_unique valid (fun rr hr p hp =>
      bne_iff_ne.mp (List.all_eq_true.mp (List.all_eq_true.mp clean rr hr) p hp)) x
      fire.within hj (fire.same ▸ fresh) hfr
    exact fire.same ▸ act
  · exact fun act => ⟨i,fire.within,fire.same ▸ fresh,fire.same ▸ act⟩

end Tamarin.Semantics.Execution
