import TamarinShared.ProtocolProofs.LinearUse

namespace Tamarin.Semantics

theorem LinearBudget.countP_mono {α : Type} [DecidableEq α] (p : α → Bool) {xs ys : List α}
    (counts : ∀ a, xs.count a ≤ ys.count a) : xs.countP p ≤ ys.countP p := by
  induction xs generalizing ys with
  | nil => simp
  | cons a xs ih =>
    have pos := counts a
    simp at pos
    have mem : a ∈ ys := List.count_pos_iff.mp (by omega)
    have perm := List.perm_cons_erase mem
    have tails := ih (ys := ys.erase a) (by
      intro b
      have h := counts b
      rw [perm.count_eq] at h
      simpa only [List.count_cons, Nat.add_le_add_iff_right] using h)
    rw [perm.countP_eq]
    simp only [List.countP_cons]
    omega

variable {F P : Type} [PubConst P] {E : List Equation} {sig : Signature} {R : List Rule}

/-- Summing the pointwise linear-state balance over a selected set of facts
bounds the number of selected premises in the entire execution. -/
theorem Execution.marked_consumption {ex : Execution F P E} (valid : ex.Valid sig R)
    (mark : GFact F P E → Bool) :
    (ex.seq.map (fun step => (step.1.premises.filter (fun f => !f.persistent)).countP mark)).sum ≤
    (ex.seq.map (fun step => step.1.conclusions.countP mark)).sum := by
  classical
  letI : DecidableEq (GFact F P E) := fun a b => Classical.propDecidable (a = b)
  let spent := ex.seq.flatMap (fun step => step.1.premises.filter (fun f => !f.persistent))
  let made := ex.seq.flatMap (fun step => step.1.conclusions)
  have counts (a : GFact F P E) : spent.count a ≤ made.count a := by
    simpa only [spent, made, List.count_flatMap, Function.comp_def, lfacts, Multiset.ofList] using
      ex.linear_consumption_le_production valid a
  simpa only [spent, made, List.countP_flatMap, Function.comp_def] using LinearBudget.countP_mono mark counts

theorem LinearBudget.sum_balance {α : Type} (xs : List α) (a b c d : α → Nat)
    (localBound : ∀ x ∈ xs, a x + b x ≤ c x + d x) :
    (xs.map a).sum + (xs.map b).sum ≤ (xs.map c).sum + (xs.map d).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hd := localBound x (.head _)
    have tl := ih (fun y hy => localBound y (.tail _ hy))
    simp only [List.map_cons, List.sum_cons]
    omega

/-- A rule may fund a selected action by consuming a marked linear fact, or
pass that fact on as a marked conclusion. The initial credit comes from one
fresh allocation. Thus all selected actions occur at one execution index. -/
theorem Theory.action_time_of_budget {T : Theory} {tr : Trace F P T.sig.equations}
    (valid : IsTrace T.sig T.protocolAndDeductionRules tr)
    (clean : T.protocolAndDeductionRules.all (fun r => r.conclusions.all (·.name != "Fr")) = true)
    (x : MsgE F P T.sig.equations) (mark event : GFact F P T.sig.equations → Bool)
    (balance : ∀ g, IsGroundInstance T.sig (T.protocolAndDeductionRules ++ [freshRule]) g →
      g.actions.countP event + g.conclusions.countP mark ≤
      (g.premises.filter (fun f => !f.persistent)).countP mark + lfacts g.premises ⟨"Fr",false,[x]⟩)
    {f h : GFact F P T.sig.equations} (hitF : event f = true) (hitH : event h = true)
    {i j : Rat} (left : tr.actionOccursAt f i) (right : tr.actionOccursAt h j) : i = j := by
  obtain ⟨ex, hv, rfl⟩ := valid
  have total := LinearBudget.sum_balance ex.seq (fun step => step.1.actions.countP event)
    (fun step => step.1.conclusions.countP mark)
    (fun step => (step.1.premises.filter (fun f => !f.persistent)).countP mark)
    (fun step => lfacts step.1.premises ⟨"Fr",false,[x]⟩) (by
      intro step hs
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hs
      exact balance _ (followsSteps_instance hv.2.1 hk))
  have spent := ex.marked_consumption hv mark
  have fresh := ex.fresh_consumption_bound hv (fun r hr p hp =>
    bne_iff_ne.mp (List.all_eq_true.mp (List.all_eq_true.mp clean r hr) p hp)) x
  have one : (ex.seq.map (fun step => step.1.actions.countP event)).sum ≤ 1 := by omega
  obtain ⟨k, rfl, ⟨hk, hkl⟩, hf⟩ := left
  obtain ⟨l, rfl, ⟨hl, hll⟩, hh⟩ := right
  have bk : k ≤ ex.seq.length := by simpa [Execution.trace, traceOf_length] using hkl
  have bl : l ≤ ex.seq.length := by simpa [Execution.trace, traceOf_length] using hll
  have same := Execution.unique_index_of_sum_le_one _ one (i := k-1) (j := l-1) (by omega) (by omega)
    (List.countP_pos_iff.mpr ⟨f, (traceOf_at ex.seq hk bk f).mp hf, hitF⟩)
    (List.countP_pos_iff.mpr ⟨h, (traceOf_at ex.seq hl bl h).mp hh, hitH⟩)
  exact congrArg Nat.cast (show k = l by omega)

end Tamarin.Semantics
