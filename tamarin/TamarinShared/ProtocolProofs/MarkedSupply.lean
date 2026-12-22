import TamarinShared.ProtocolProofs.UniqueProducer
import TamarinShared.ProtocolProofs.LinearBudget
import TamarinShared.ProtocolProofs.FiringOrigin

namespace Tamarin.Semantics

/-- A trace restriction can identify the sole producer of a family of linear
tokens. The consumer may ignore part of a token's payload. -/
theorem Theory.time_of_marked_supply {T : Theory} {F P : Type} [PubConst P]
    {tr : Trace F P T.sig.equations} (valid : IsTrace T.sig T.protocolAndDeductionRules tr)
    (mark : GFact F P T.sig.equations → Bool) (source : GFact F P T.sig.equations)
    (unique : ∀ i j, tr.actionOccursAt source i → tr.actionOccursAt source j → i = j)
    (producer : ∀ r ∈ T.protocolAndDeductionRules ++ [freshRule], ∀ σ t, FiringAt T tr t r σ →
      let n := (r.inst T.sig.equations σ).conclusions.countP mark
      n ≤ 1 ∧ (0 < n → tr.actionOccursAt source t))
    (use : GFact F P T.sig.equations → Prop)
    (consumer : ∀ r ∈ T.protocolAndDeductionRules ++ [freshRule], ∀ σ f, use f →
      f ∈ (r.inst T.sig.equations σ).actions →
      0 < ((r.inst T.sig.equations σ).premises.filter (fun p => !p.persistent)).countP mark)
    {f g i j} (hf : use f) (hg : use g) (a : tr.actionOccursAt f i) (b : tr.actionOccursAt g j) : i = j := by
  obtain ⟨ex,hv,rfl⟩ := valid
  let made := fun (s : GroundRuleInstance F P T.sig.equations × State F P T.sig.equations) => s.1.conclusions.countP mark
  let spent := fun (s : GroundRuleInstance F P T.sig.equations × State F P T.sig.equations) =>
    (s.1.premises.filter (fun p => !p.persistent)).countP mark
  have fund (k : Nat) (hk : k < ex.seq.length) :
      made ex.seq[k] ≤ 1 ∧ (0 < made ex.seq[k] → ex.trace.actionOccursAt source ((k+1 : Nat) : Rat)) := by
    obtain ⟨r,hr,σ,sorted,eq⟩ := followsSteps_instance hv.2.1 hk
    simpa only [made,eq] using producer r hr σ _ ⟨sorted,ex,hv,rfl,k,hk,rfl,eq⟩
  have supply := LinearBudget.sum_bound_of_unique_index ex.seq made (by
    intro x hx
    obtain ⟨k,hk,rfl⟩ := List.mem_iff_getElem.mp hx
    exact (fund k hk).1) (by
    intro k l hk hl h g
    have same := unique _ _ ((fund k hk).2 h) ((fund l hl).2 g)
    have : k+1 = l+1 := by exact_mod_cast same
    omega)
  have total : (ex.seq.map spent).sum ≤ 1 := Nat.le_trans (ex.marked_consumption hv mark) supply
  have hit {f k} (hk : k < ex.seq.length) (useF : use f) (mem : f ∈ ex.seq[k].1.actions) : 0 < spent ex.seq[k] := by
    obtain ⟨r,hr,σ,_,eq⟩ := followsSteps_instance hv.2.1 hk
    rw [eq] at mem
    simpa only [spent,eq] using consumer r hr σ f useF mem
  obtain ⟨k,rfl,⟨hk,hkl⟩,ha⟩ := a
  obtain ⟨l,rfl,⟨hl,hll⟩,hb⟩ := b
  simp only [Execution.trace,traceOf_length] at hkl hll
  have same := Execution.unique_index_of_sum_le_one spent total (i := k-1) (j := l-1) (by omega) (by omega)
    (hit (by omega) hf ((traceOf_at ex.seq hk hkl f).mp ha))
    (hit (by omega) hg ((traceOf_at ex.seq hl hll g).mp hb))
  exact congrArg Nat.cast (show k = l by omega)

end Tamarin.Semantics
