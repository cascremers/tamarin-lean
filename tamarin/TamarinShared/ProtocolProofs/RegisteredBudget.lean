import TamarinShared.ProtocolProofs.IndexedBudget
import TamarinShared.ProtocolProofs.UniqueProducer

namespace Tamarin.Semantics.IndexedBudget

open scoped Classical

private theorem named {F P : Type} {E : List Equation} {source : String} {x : MsgE F P E}
    {f : GFact F P E} (h : hit [(source,0)] x f = true) : f.name = source ∧ f.args[0]? = some x := by
  have eq := of_decide_eq_true h
  by_cases name : f.name = source
  · exact ⟨name,by simpa [field,List.lookup,name] using eq⟩
  · have ne : (f.name == source) = false := beq_eq_false_iff_ne.mpr name
    simp [field,List.lookup,ne] at eq

/-- Count a terminal event through arbitrary intermediate linear states when
a trace restriction permits one initialization for the chosen participant. -/
theorem uniqueFromAction {T : Theory} {F P : Type} [PubConst P] (states events : Fields) (source : String)
    (checked : (T.protocolAndDeductionRules ++ [freshRule]).all (balancedFrom states events source) = true)
    (shape : (T.protocolAndDeductionRules ++ [freshRule]).all (fun r =>
      r.actions.countP (·.name == source) ≤ 1 &&
      r.actions.all (fun a => a.name != source || (!a.persistent && a.args.length == 1))) = true)
    {tr : Trace F P T.sig.equations} (valid : IsTrace T.sig T.protocolAndDeductionRules tr)
    (x : MsgE F P T.sig.equations)
    (unique : ∀ i j, tr.actionOccursAt ⟨source,false,[x]⟩ i → tr.actionOccursAt ⟨source,false,[x]⟩ j → i = j)
    {f h : GFact F P T.sig.equations} (hitF : field events f = some x) (hitH : field events h = some x)
    {i j : Rat} (left : tr.actionOccursAt f i) (right : tr.actionOccursAt h j) : i = j := by
  obtain ⟨ex,hv,rfl⟩ := valid
  let supply := fun (s : GroundRuleInstance F P T.sig.equations × State F P T.sig.equations) =>
    s.1.actions.countP (hit [(source,0)] x)
  have funding (k : Nat) (hk : k < ex.seq.length) : supply ex.seq[k] ≤ 1 ∧
      (0 < supply ex.seq[k] → ex.trace.actionOccursAt ⟨source,false,[x]⟩ ((k+1 : Nat) : Rat)) := by
    obtain ⟨r,hr,σ,_,eq⟩ := followsSteps_instance hv.2.1 hk
    have checks := Bool.and_eq_true_iff.mp (List.all_eq_true.mp shape r hr)
    constructor
    · change ex.seq[k].1.actions.countP _ ≤ 1
      rw [eq]
      apply Nat.le_trans (List.countP_mono_left (q := fun f => f.name == source) (by
        intro f _ h; exact beq_iff_eq.mpr (named h).1))
      change (r.actions.map (Fact.inst _ σ)).countP _ ≤ 1
      rw [List.countP_map]
      exact of_decide_eq_true checks.1
    · intro pos
      obtain ⟨a,ha,hit⟩ := List.countP_pos_iff.mp pos
      obtain ⟨name,arg⟩ := named hit
      have raw := ha
      rw [eq] at raw
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp raw
      change p.name = source at name
      have good := List.all_eq_true.mp checks.2 p hp
      simp only [name,bne_self_eq_false,Bool.false_or,Bool.and_eq_true,Bool.not_eq_true',beq_iff_eq] at good
      have ps := List.length_eq_one_iff.mp good.2
      obtain ⟨v,args⟩ := ps
      change (p.args.map (fun v => (v.inst σ).cls T.sig.equations))[0]? = some x at arg
      rw [args] at arg
      have he : p.inst T.sig.equations σ = ⟨source,false,[x]⟩ := by
        simp [Fact.inst,name,good.1,args,Option.some.inj arg]
      exact ⟨k+1,rfl,⟨by omega,by simp only [Execution.trace,traceOf_length]; omega⟩,
        (traceOf_at ex.seq (by omega) (by omega) _).mpr (he ▸ ha)⟩
  have totalSupply := LinearBudget.sum_bound_of_unique_index ex.seq supply
    (by intro s hs; obtain ⟨k,hk,rfl⟩ := List.mem_iff_getElem.mp hs; exact (funding k hk).1)
    (by intro k l hk hl a b; have h := unique _ _ ((funding k hk).2 a) ((funding l hl).2 b)
        exact Nat.succ.inj (show k+1 = l+1 by exact_mod_cast h))
  have total := LinearBudget.sum_balance ex.seq (fun s => s.1.actions.countP (hit events x))
    (fun s => s.1.conclusions.countP (hit states x))
    (fun s => (s.1.premises.filter (fun f => !f.persistent)).countP (hit states x)) supply (by
      intro s hs
      obtain ⟨k,hk,rfl⟩ := List.mem_iff_getElem.mp hs
      exact balanceFrom states events source checked x _ (followsSteps_instance hv.2.1 hk))
  have spent := ex.marked_consumption hv (hit states x)
  have one : (ex.seq.map (fun s => s.1.actions.countP (hit events x))).sum ≤ 1 := by omega
  obtain ⟨k,rfl,⟨hk,hkl⟩,hf⟩ := left
  obtain ⟨l,rfl,⟨hl,hll⟩,hh⟩ := right
  simp only [Execution.trace,traceOf_length] at hkl hll
  have same := Execution.unique_index_of_sum_le_one _ one (i := k-1) (j := l-1) (by omega) (by omega)
    (List.countP_pos_iff.mpr ⟨f,(traceOf_at ex.seq hk hkl f).mp hf,by simp [hit,hitF]⟩)
    (List.countP_pos_iff.mpr ⟨h,(traceOf_at ex.seq hl hll h).mp hh,by simp [hit,hitH]⟩)
  exact congrArg Nat.cast (show k = l by omega)

end Tamarin.Semantics.IndexedBudget
