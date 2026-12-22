import TamarinShared.ProtocolProofs.LinearUse

namespace Tamarin.Semantics

theorem LinearBudget.sum_bound_of_unique_index {α : Type} (xs : List α) (w : α → Nat)
    (bound : ∀ a ∈ xs, w a ≤ 1)
    (unique : ∀ i j (hi : i < xs.length) (hj : j < xs.length), 0 < w xs[i] → 0 < w xs[j] → i = j) :
    (xs.map w).sum ≤ 1 := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    rw [List.map_cons,List.sum_cons]
    by_cases ha : w a = 0
    · rw [ha,Nat.zero_add]
      exact ih (fun x hx => bound x (.tail _ hx)) (fun i j hi hj v z =>
        Nat.succ.inj (unique (i+1) (j+1) (by simpa) (by simpa) v z))
    · have zero : (xs.map w).sum = 0 := by
        apply List.sum_eq_zero_iff_forall_eq_nat.mpr
        intro n hn
        obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hn
        obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hx
        apply Nat.eq_zero_of_not_pos
        intro h
        have := unique 0 (i+1) (by simp) (by simpa) (by simpa using Nat.pos_of_ne_zero ha)
          (by simpa using h)
        omega
      simpa only [zero,Nat.add_zero] using bound a (.head _)

private theorem named_supply {F P : Type} [PubConst P] {E : List Equation}
    {r : Rule} (σ : GSubst F P) (f : GFact F P E)
    (one : r.conclusions.countP (·.name == f.name) ≤ 1) :
    Multiset.ofList (r.inst E σ).conclusions f ≤ 1 := by
  classical
  letI : DecidableEq (GFact F P E) := fun a b => Classical.propDecidable (a = b)
  unfold Multiset.ofList
  rw [List.count_eq_countP]
  apply Nat.le_trans (List.countP_mono_left (q := fun x => x.name == f.name) (by
    intro x _ h
    obtain rfl := beq_iff_eq.mp h
    exact beq_self_eq_true _))
  change (r.conclusions.map (Fact.inst E σ)).countP _ ≤ 1
  rw [List.countP_map]
  exact one

/-- Two uses of a linear token coincide when its producer emits a unique
registration event and each producer creates at most one copy. -/
theorem Theory.time_of_registered_token {T : Theory} {F P : Type} [PubConst P]
    {tr : Trace F P T.sig.equations} (valid : IsTrace T.sig T.protocolAndDeductionRules tr)
    (token marker : String) (args : List (MsgE F P T.sig.equations))
    (one : (T.protocolAndDeductionRules ++ [freshRule]).all
      (fun r => r.conclusions.countP (·.name == token) ≤ 1) = true)
    (emits : (T.protocolAndDeductionRules ++ [freshRule]).all (fun r =>
      r.conclusions.all (fun c => c.name != token || r.actions.contains ⟨marker,false,c.args⟩)) = true)
    (unique : ∀ u v, tr.actionOccursAt ⟨marker,false,args⟩ u → tr.actionOccursAt ⟨marker,false,args⟩ v → u = v)
    {f g : GFact F P T.sig.equations}
    (usedF : ∀ s, IsGroundInstance T.sig (T.protocolAndDeductionRules ++ [freshRule]) s →
      f ∈ s.actions → ⟨token,false,args⟩ ∈ s.premises)
    (usedG : ∀ s, IsGroundInstance T.sig (T.protocolAndDeductionRules ++ [freshRule]) s →
      g ∈ s.actions → ⟨token,false,args⟩ ∈ s.premises)
    {i j} (a : tr.actionOccursAt f i) (b : tr.actionOccursAt g j) : i = j := by
  obtain ⟨ex,hv,rfl⟩ := valid
  let tok : GFact F P T.sig.equations := ⟨token,false,args⟩
  let weight := fun (p : GroundRuleInstance F P T.sig.equations × State F P T.sig.equations) =>
    Multiset.ofList p.1.conclusions tok
  have observed (k : Nat) (hk : k < ex.seq.length) (pos : 0 < weight ex.seq[k]) :
      ex.trace.actionOccursAt ⟨marker,false,args⟩ ((k+1 : Nat) : Rat) := by
    obtain ⟨r,hr,σ,_,eq⟩ := followsSteps_instance hv.2.1 hk
    have mem : tok ∈ ex.seq[k].1.conclusions := Multiset.toSet_ofList.mp pos
    rw [eq] at mem
    obtain ⟨p,hp,equal⟩ := List.mem_map.mp mem
    have name : p.name = token := congrArg Fact.name equal
    have check := List.all_eq_true.mp (List.all_eq_true.mp emits r hr) p hp
    simp [name] at check
    refine ⟨k+1,rfl,⟨by omega,?_⟩,?_⟩
    · simpa only [Execution.trace,traceOf_length] using (show k+1 ≤ ex.seq.length by omega)
    · apply (traceOf_at ex.seq (by omega) (by omega) _).mpr
      change _ ∈ ex.seq[k].1.actions
      rw [eq]
      exact List.mem_map.mpr ⟨_,check,congrArg (fun z : GFact F P _ => (⟨marker,false,z.args⟩ : GFact F P T.sig.equations)) equal⟩
  have supply := LinearBudget.sum_bound_of_unique_index ex.seq weight (by
    intro step h
    obtain ⟨k,hk,rfl⟩ := List.mem_iff_getElem.mp h
    obtain ⟨r,hr,σ,_,eq⟩ := followsSteps_instance hv.2.1 hk
    change Multiset.ofList ex.seq[k].1.conclusions tok ≤ 1
    rw [eq]
    exact named_supply σ tok (decide_eq_true_iff.mp (List.all_eq_true.mp one r hr))) (by
      intro i j hi hj vi vj
      have eq := unique _ _ (observed i hi vi) (observed j hj vj)
      have eq' : i+1 = j+1 := by exact_mod_cast eq
      omega)
  have spent := Nat.le_trans (ex.linear_consumption_le_production hv tok) supply
  obtain ⟨k,rfl,⟨hk,hlen⟩,ha⟩ := a
  obtain ⟨l,rfl,⟨hl,llen⟩,hb⟩ := b
  simp only [Execution.trace,traceOf_length] at hlen llen
  have same := Execution.unique_index_of_sum_le_one _ spent (i := k-1) (j := l-1) (by omega) (by omega)
    (Multiset.toSet_ofList.mpr (List.mem_filter.mpr ⟨usedF _ (followsSteps_instance hv.2.1 (by omega)) ((traceOf_at ex.seq hk hlen f).mp ha),rfl⟩))
    (Multiset.toSet_ofList.mpr (List.mem_filter.mpr ⟨usedG _ (followsSteps_instance hv.2.1 (by omega)) ((traceOf_at ex.seq hl llen g).mp hb),rfl⟩))
  exact congrArg Nat.cast (show k = l by omega)

/-- A statically checked action consumes a linear premise with the same arguments. -/
theorem action_consumes_token {sig : Signature} {rules : List Rule} {F P : Type} [PubConst P]
    {E : List Equation} (source token : String)
    (check : rules.all (fun r => r.actions.all (fun a =>
      a.name != source || r.premises.contains ⟨token,false,a.args⟩)) = true)
    {args : List (MsgE F P E)} {g : GroundRuleInstance F P E} (inst : IsGroundInstance sig rules g)
    (seen : ⟨source,false,args⟩ ∈ g.actions) : ⟨token,false,args⟩ ∈ g.premises := by
  obtain ⟨r,hr,σ,_,rfl⟩ := inst
  obtain ⟨p,hp,equal⟩ := List.mem_map.mp seen
  have name : p.name = source := congrArg Fact.name equal
  have chosen := List.all_eq_true.mp (List.all_eq_true.mp check r hr) p hp
  simp [name] at chosen
  exact List.mem_map.mpr ⟨_,chosen,congrArg (fun f : GFact F P _ => (⟨token,false,f.args⟩ : GFact F P E)) equal⟩

/-- A statically checked action consumes a linear premise with the same argument prefix. -/
theorem action_consumes_prefix {sig : Signature} {rules : List Rule} {F P : Type} [PubConst P]
    {E : List Equation} (source token : String) (width : Nat)
    (check : rules.all (fun r => r.actions.all (fun a =>
      a.name != source || r.premises.contains ⟨token,false,a.args.take width⟩)) = true)
    {args : List (MsgE F P E)} {g : GroundRuleInstance F P E} (inst : IsGroundInstance sig rules g)
    (seen : ⟨source,false,args⟩ ∈ g.actions) : ⟨token,false,args.take width⟩ ∈ g.premises := by
  obtain ⟨r,hr,σ,_,rfl⟩ := inst
  obtain ⟨p,hp,equal⟩ := List.mem_map.mp seen
  have name : p.name = source := congrArg Fact.name equal
  have chosen := List.all_eq_true.mp (List.all_eq_true.mp check r hr) p hp
  simp [name] at chosen
  apply List.mem_map.mpr
  refine ⟨_,chosen,?_⟩
  simpa only [Fact.inst,List.map_take] using congrArg (fun f : GFact F P _ => (⟨token,false,f.args.take width⟩ : GFact F P E)) equal

end Tamarin.Semantics
