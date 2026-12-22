import TamarinShared.ProtocolProofs.ExecutionInvariant
import TamarinShared.ProtocolProofs.ChannelOrigin

namespace Tamarin.Semantics.Execution
open TupleTags
variable {F P : Type} [PubConst P] {T : Theory} {ex : Execution F P T.sig.equations}

/-- A fresh allocation can be consumed at only one execution index. -/
theorem Fired.sameAllocationTime {i j r r' σ τ} (h : Fired T ex i r σ) (h' : Fired T ex j r' τ)
    (valid : ex.Valid T.sig T.protocolAndDeductionRules)
    (clean : T.protocolAndDeductionRules.all (fun r => r.conclusions.all (·.name != "Fr")) = true)
    {x y : MsgE F P T.sig.equations} (eq : x = y) (a : ⟨"Fr",false,[x]⟩ ∈ (r.inst T.sig.equations σ).premises)
    (b : ⟨"Fr",false,[y]⟩ ∈ (r'.inst T.sig.equations τ).premises) : i = j := by
  subst y
  exact ex.fresh_consumers_unique valid (fun rr hr p hp =>
    bne_iff_ne.mp (List.all_eq_true.mp (List.all_eq_true.mp clean rr hr) p hp)) x
    h.within h'.within (h.same ▸ a) (h'.same ▸ b)

/-- Two steps consuming the same allocation have identical ground instances. -/
theorem Fired.sameAllocation {i j r r' σ τ} (h : Fired T ex i r σ) (h' : Fired T ex j r' τ)
    (valid : ex.Valid T.sig T.protocolAndDeductionRules)
    (clean : T.protocolAndDeductionRules.all (fun r => r.conclusions.all (·.name != "Fr")) = true)
    {x y : MsgE F P T.sig.equations} (eq : x = y) (a : ⟨"Fr",false,[x]⟩ ∈ (r.inst T.sig.equations σ).premises)
    (b : ⟨"Fr",false,[y]⟩ ∈ (r'.inst T.sig.equations τ).premises) : r.inst T.sig.equations σ = r'.inst T.sig.equations τ := by
  obtain rfl := h.sameAllocationTime h' valid clean eq a b
  exact h.same.symm.trans h'.same

theorem firedTagged (valid : ex.Valid T.sig T.protocolAndDeductionRules)
    (sig : TagSignature F P T.sig.equations) {time : Rat} {name : String} {args : List (MsgE F P T.sig.equations)}
    (event : ex.trace.actionOccursAt ⟨name,false,args⟩ time) (tags : List Tag) (seen : ∀ tag ∈ tags, tag.holds args) :
    ∃ ep ∈ (T.emitters name).filter (fun ep => tags.all (fun tag => tag.fits ep.2)),
      ∃ σ i, Fired T ex i ep.1 σ ∧ time = ((i+1 : Nat) : Rat) ∧ (ep.2.inst T.sig.equations σ).args = args := by
  obtain ⟨ep,he,σ,i,h,tm,eq⟩ := fired_of_action valid event
  have same := congrArg (fun f : GFact F P T.sig.equations => f.args) eq
  exact ⟨ep,List.mem_filter.mpr ⟨he,sig.fits tags same seen⟩,σ,i,h,tm,same⟩

end Tamarin.Semantics.Execution
