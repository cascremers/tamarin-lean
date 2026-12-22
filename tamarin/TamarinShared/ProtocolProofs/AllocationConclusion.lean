import TamarinShared.ProtocolProofs.ExecutionInvariant

namespace Tamarin.Semantics.Execution
variable {F P : Type} [PubConst P] {T : Theory} {ex : Execution F P T.sig.equations}

/-- Identify a fresh allocation by the private state it creates, including
silent initialisation steps that emit no trace actions. -/
def AllocatedWith {E : List Equation} (ex : Execution F P E) (name : String) (x : MsgE F P E) : Prop :=
  ∃ (i : Nat) (hi : i < ex.seq.length), ⟨"Fr",false,[x]⟩ ∈ ex.seq[i].1.premises ∧
    ∃ c ∈ ex.seq[i].1.conclusions, c.name = name

theorem Fired.allocatedWith_iff {i r σ} (here : Fired T ex i r σ)
    (valid : ex.Valid T.sig T.protocolAndDeductionRules)
    (clean : T.protocolAndDeductionRules.all (fun r => r.conclusions.all (·.name != "Fr")) = true)
    {x} (fresh : ⟨"Fr",false,[x]⟩ ∈ (r.inst _ σ).premises) (name : String) :
    AllocatedWith ex name x ↔ ∃ c ∈ r.conclusions, c.name = name := by
  constructor
  · rintro ⟨j,hj,prior,c,hc,hn⟩
    obtain rfl := ex.fresh_consumers_unique valid (fun rr hr p hp =>
      bne_iff_ne.mp (List.all_eq_true.mp (List.all_eq_true.mp clean rr hr) p hp)) x
      here.within hj (here.same ▸ fresh) prior
    rw [here.same] at hc
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hc
    exact ⟨p,hp,hn⟩
  · rintro ⟨p,hp,hn⟩
    refine ⟨i,here.within,here.same ▸ fresh,p.inst _ σ,?_,hn⟩
    rw [here.same]
    exact List.mem_map_of_mem hp

/-- A message-sorted variable in an Fr premise still denotes a fresh
class. The unique producer is the semantics' fresh-name rule. -/
theorem Fired.freshClass {i r σ} (fire : Fired T ex i r σ)
    (valid : ex.Valid T.sig T.protocolAndDeductionRules)
    (clean : T.protocolAndDeductionRules.all (fun r => r.conclusions.all (·.name != "Fr")) = true)
    (v : Var) (prem : ⟨"Fr",false,[.var v]⟩ ∈ r.premises) :
    ∃ n : F, Msg.cls T.sig.equations (σ v) = Msg.cls T.sig.equations (.fresh n) := by
  obtain ⟨ep,he,τ,j,_,prod,eq⟩ := fire.origin valid _ prem
  obtain ⟨rr,hr,mem⟩ := List.mem_flatMap.mp he
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp mem
  obtain ⟨conc,name⟩ := List.mem_filter.mp hc
  rcases List.mem_append.mp hr with protocol | builtin
  · exact (bne_iff_ne.mp (List.all_eq_true.mp (List.all_eq_true.mp clean rr protocol) c conc)
      (beq_iff_eq.mp name)).elim
  · obtain rfl := List.mem_singleton.mp builtin
    obtain rfl := List.mem_singleton.mp conc
    obtain ⟨n,value⟩ := prod.sorted ⟨"x",.fresh⟩
    have same := congrArg (fun f : GFact F P T.sig.equations => f.args) eq
    change [Msg.cls T.sig.equations (τ ⟨"x",.fresh⟩)] = [Msg.cls T.sig.equations (σ v)] at same
    exact ⟨n,value ▸ (List.cons.inj same).1.symm⟩

end Tamarin.Semantics.Execution
