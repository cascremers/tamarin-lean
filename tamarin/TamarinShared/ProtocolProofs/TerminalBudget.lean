import TamarinShared.ProtocolProofs.PrefixBudget

namespace Tamarin.Semantics

variable {F P : Type} [PubConst P] {E : List Equation} {sig : Signature} {R : List Rule}

private theorem spending_before {s : State F P E} {seq : StepSequence F P E}
    (chain : followsSteps sig R s seq) (f : GFact F P E) (k : Nat) (hk : k < seq.length) :
    ((seq.take (k+1)).map (fun p => lfacts p.1.premises f)).sum ≤
      s f + ((seq.take k).map (fun p => Multiset.ofList p.1.conclusions f)).sum := by
  induction seq generalizing s k with
  | nil => simp at hk
  | cons step seq ih =>
    obtain ⟨g,next⟩ := step
    obtain ⟨hs, tail⟩ := chain
    cases k with
    | zero => simpa using hs.2.2.1 f
    | succ k =>
      have bound := ih tail k (by simpa using hk)
      have nextEq := congrFun hs.2.1 f
      change next f = s f - lfacts g.premises f + Multiset.ofList g.conclusions f at nextEq
      have fits := hs.2.2.1 f
      simp only [List.take_succ_cons,List.map_cons,List.sum_cons]
      omega

private theorem marked_before {ex : Execution F P E} (valid : ex.Valid sig R)
    (mark : GFact F P E → Bool) (k : Nat) (hk : k < ex.seq.length) :
    ((ex.seq.take (k+1)).map (fun p => (p.1.premises.filter (fun f => !f.persistent)).countP mark)).sum ≤
      ((ex.seq.take k).map (fun p => p.1.conclusions.countP mark)).sum := by
  classical
  letI : DecidableEq (GFact F P E) := fun a b => Classical.propDecidable (a = b)
  let spent := (ex.seq.take (k+1)).flatMap (fun p => p.1.premises.filter (fun f => !f.persistent))
  let made := (ex.seq.take k).flatMap (fun p => p.1.conclusions)
  have counts (f : GFact F P E) : spent.count f ≤ made.count f := by
    have bound := spending_before valid.2.1 f k hk
    rw [show ex.init f = 0 from congrFun valid.1 f, Nat.zero_add] at bound
    simpa only [spent, made, List.count_flatMap, Function.comp_def, lfacts, Multiset.ofList,
      Nat.zero_add] using bound
  simpa only [spent,made,List.countP_flatMap,Function.comp_def] using LinearBudget.countP_mono mark counts

/-- A terminal event spends a linear token permanently. Any later firing
requiring that token would need a second credit from the same fresh allocation. -/
theorem Theory.not_after_terminal {T : Theory} {tr : Trace F P T.sig.equations}
    (valid : IsTrace T.sig T.protocolAndDeductionRules tr)
    (clean : T.protocolAndDeductionRules.all (fun r => r.conclusions.all (·.name != "Fr")) = true)
    (x : MsgE F P T.sig.equations) (mark terminal : GFact F P T.sig.equations → Bool)
    (balance : ∀ g, IsGroundInstance T.sig (T.protocolAndDeductionRules ++ [freshRule]) g →
      g.actions.countP terminal + g.conclusions.countP mark ≤
      (g.premises.filter (fun f => !f.persistent)).countP mark + lfacts g.premises ⟨"Fr",false,[x]⟩)
    {f h : GFact F P T.sig.equations} (last : terminal f = true)
    (uses : ∀ g, IsGroundInstance T.sig (T.protocolAndDeductionRules ++ [freshRule]) g → h ∈ g.actions →
      0 < (g.premises.filter (fun f => !f.persistent)).countP mark)
    {i j : Rat} (retired : tr.actionOccursAt f i) (used : tr.actionOccursAt h j) : ¬ i < j := by
  obtain ⟨ex, hv, rfl⟩ := valid
  obtain ⟨l,rfl,⟨hl,hlen⟩,hf⟩ := retired
  obtain ⟨k,rfl,⟨hk,klen⟩,hh⟩ := used
  have bl : l ≤ ex.seq.length := by simpa [Execution.trace,traceOf_length] using hlen
  have bk : k ≤ ex.seq.length := by simpa [Execution.trace,traceOf_length] using klen
  intro earlier
  have order : l < k := by exact_mod_cast earlier
  let index := k-1
  have hi : index < ex.seq.length := by dsimp [index]; omega
  let pre := ex.seq.take index
  let credit := fun p : GroundRuleInstance F P T.sig.equations × State F P T.sig.equations =>
    lfacts p.1.premises ⟨"Fr",false,[x]⟩
  let input := fun p : GroundRuleInstance F P T.sig.equations × State F P T.sig.equations =>
    (p.1.premises.filter (fun f => !f.persistent)).countP mark
  let out := fun p : GroundRuleInstance F P T.sig.equations × State F P T.sig.equations => p.1.conclusions.countP mark
  let endCount := fun p : GroundRuleInstance F P T.sig.equations × State F P T.sig.equations => p.1.actions.countP terminal
  have total := LinearBudget.sum_balance pre endCount out input credit (by
    intro step member
    obtain ⟨n,hn,rfl⟩ := List.mem_iff_getElem.mp (List.mem_of_mem_take member)
    exact balance _ (followsSteps_instance hv.2.1 hn))
  have spent := marked_before hv mark index hi
  rw [List.take_succ_eq_append_getElem hi,List.map_append,List.sum_append] at spent
  change (pre.map input).sum + (input ex.seq[index] + 0) ≤ (pre.map out).sum at spent
  have fresh := ex.fresh_consumption_bound hv (fun r hr p hp =>
    bne_iff_ne.mp (List.all_eq_true.mp (List.all_eq_true.mp clean r hr) p hp)) x
  change (ex.seq.map credit).sum ≤ 1 at fresh
  conv at fresh => lhs; rw [← List.take_append_drop index ex.seq,List.map_append,List.sum_append]
  change (pre.map credit).sum + _ ≤ 1 at fresh
  have needed : 0 < input ex.seq[index] :=
    uses _ (followsSteps_instance hv.2.1 hi) ((traceOf_at ex.seq hk bk h).mp hh)
  have ended : 0 < (pre.map endCount).sum := by
    apply List.sum_pos_iff_exists_pos_nat.mpr
    have hpre : l-1 < pre.length := by simp [pre,index]; omega
    refine ⟨_,List.mem_map_of_mem (List.getElem_mem hpre),?_⟩
    change 0 < (pre[l-1]).1.actions.countP terminal
    rw [show pre[l-1] = ex.seq[l-1] from List.getElem_take ..]
    exact List.countP_pos_iff.mpr ⟨f,(traceOf_at ex.seq hl bl f).mp hf,last⟩
  omega

end Tamarin.Semantics
