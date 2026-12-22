import TamarinShared.ProtocolProofs.LinearBudget
import TamarinShared.ProtocolProofs.FiringOrigin

namespace Tamarin.Semantics.OrderedBudget
variable {F P : Type} [PubConst P] {E : List Equation} {sig : Signature} {R : List Rule}
private abbrev FactG (F P : Type) (E : List Equation) := GFact F P E
private abbrev linear (g : GroundRuleInstance F P E) := g.premises.filter (fun f => !f.persistent)

/-- The selected set of tokens can shrink at each observation. The input
belongs to the old selection and the output belongs to the new selection. -/
private def ledger (mask : Nat → FactG F P E → Bool) (outgoing : Bool) :
    Nat → StepSequence F P E → List (FactG F P E)
  | _, [] => []
  | k, (g,_) :: tail =>
    (if outgoing then g.conclusions.filter (mask (k+1)) else (linear g).filter (mask k)) ++
      ledger mask outgoing (k+1) tail

private theorem filter_count {α : Type _} [DecidableEq α] (p : α → Bool) (xs : List α) (a : α) :
    (xs.filter p).count a = if p a then xs.count a else 0 := by
  by_cases h : p a
  · simp [h]
  · simp only [h]
    exact List.count_eq_zero.mpr (fun x => h (List.mem_filter.mp x).2)

private theorem stock (mask : Nat → FactG F P E → Bool)
    (shrinks : ∀ k f, mask (k+1) f = true → mask k f = true)
    (s : State F P E) (seq : StepSequence F P E) (steps : followsSteps sig R s seq) (k : Nat) (f : FactG F P E) :
    letI : DecidableEq (FactG F P E) := fun a b => Classical.propDecidable (a = b)
    (ledger mask false k seq).count f ≤ (if mask k f then s f else 0) + (ledger mask true k seq).count f := by
  classical
  letI : DecidableEq (FactG F P E) := fun a b => Classical.propDecidable (a = b)
  induction seq generalizing s k with
  | nil => simp [ledger]
  | cons step tail ih =>
    obtain ⟨g,s'⟩ := step
    have next := congrFun steps.1.2.1 f
    change s' f = s f - (linear g).count f + g.conclusions.count f at next
    have fits := steps.1.2.2.1 f
    change (linear g).count f ≤ s f at fits
    have nlin : (linear g).count f = (if !f.persistent then g.premises.count f else 0) := filter_count _ _ _
    have after := ih s' steps.2 (k+1)
    simp only [ledger,Bool.false_eq_true,ite_false,ite_true,List.count_append,filter_count]
    cases before : mask k f <;> cases later : mask (k+1) f
    all_goals first
      | exact (Bool.noConfusion (before.symm.trans (shrinks _ _ later)))
      | simp only [later,ite_true,ite_false,Bool.false_eq_true,Nat.zero_add] at after ⊢
        omega

omit [PubConst P] in
private theorem sum_balance (mask : Nat → FactG F P E → Bool) (cost : Nat → Nat)
    (seed : GroundRuleInstance F P E → Nat) (seq : StepSequence F P E) (k : Nat)
    (localBound : ∀ i (hi : i < seq.length),
      cost (k+i) + seq[i].1.conclusions.countP (mask (k+i+1)) ≤
        (linear seq[i].1).countP (mask (k+i)) + seed seq[i].1) :
    ((List.range' k seq.length).map cost).sum + (ledger mask true k seq).length ≤
    (ledger mask false k seq).length + (seq.map (fun x => seed x.1)).sum := by
  induction seq generalizing k with
  | nil => simp [ledger]
  | cons step seq ih =>
    obtain ⟨g,s'⟩ := step
    have first := localBound 0 (by simp)
    simp only [Nat.add_zero,List.getElem_cons_zero] at first
    have tail := ih (k+1) (fun i hi => by
      have l := localBound (i+1) (by simpa using hi)
      simpa only [List.getElem_cons_succ,Nat.add_right_comm k 1 i,Nat.add_assoc] using l)
    simp only [List.length_cons,List.range'_succ,List.map_cons,List.sum_cons,ledger,
      Bool.false_eq_true,ite_false,ite_true,List.length_append,← List.countP_eq_length_filter]
    omega

variable {T : Theory} {tr : Trace F P T.sig.equations}

/-- A fresh allocation can pay for only one observation. Before the first
observation all tokens are counted, between observations a subset is counted,
and after the second none are counted. The model supplies the four local
balance inequalities for ordinary steps and the two observed steps. -/
theorem excludes (valid : IsTrace T.sig T.protocolAndDeductionRules tr)
    (clean : T.protocolAndDeductionRules.all (fun r => r.conclusions.all (·.name != "Fr")) = true)
    (key : MsgE F P T.sig.equations) (all some : FactG F P T.sig.equations → Bool)
    (subset : ∀ f, some f = true → all f = true)
    {f h : FactG F P T.sig.equations} {t u : Rat}
    (first : tr.actionOccursAt f t) (last : tr.actionOccursAt h u) (order : t < u)
    (balance : ∀ r ∈ T.protocolAndDeductionRules ++ [freshRule], ∀ σ v, FiringAt T tr v r σ →
      let g := r.inst T.sig.equations σ
      let fresh := lfacts g.premises ⟨"Fr",false,[key]⟩
      (g.conclusions.countP all ≤ (linear g).countP all + fresh) ∧
      (g.conclusions.countP some ≤ (linear g).countP some + fresh) ∧
      (f ∈ g.actions → 1 + g.conclusions.countP some ≤ (linear g).countP all + fresh) ∧
      (h ∈ g.actions → 1 ≤ (linear g).countP some + fresh)) : False := by
  obtain ⟨ex,hv,rfl⟩ := valid
  obtain ⟨i,rfl,⟨hi,hil⟩,hit⟩ := first
  obtain ⟨j,rfl,⟨hj,hjl⟩,late⟩ := last
  simp only [Execution.trace,traceOf_length] at hil hjl
  have ij : i < j := by exact_mod_cast order
  let mask (k : Nat) := if k < i then all else if k < j then some else fun _ => false
  let cost := fun (k : Nat) => if k+1 = i ∨ k+1 = j then 1 else 0
  let seed := fun (g : GroundRuleInstance F P T.sig.equations) => lfacts g.premises ⟨"Fr",false,[key]⟩
  have masks (k : Nat) (x) : mask (k+1) x = true → mask k x = true := by
    simp only [mask]
    split <;> split <;> grind
  classical
  letI : DecidableEq (FactG F P T.sig.equations) := fun a b => Classical.propDecidable (a = b)
  have spent : (ledger mask false 0 ex.seq).length ≤ (ledger mask true 0 ex.seq).length := by
    have h := LinearBudget.countP_mono (fun _ => true) (fun x =>
      show (ledger mask false 0 ex.seq).count x ≤ (ledger mask true 0 ex.seq).count x from by
        have h := stock mask masks ex.init ex.seq hv.2.1 0 x
        have empty := hv.1
        change ex.init = Multiset.empty at empty
        rw [empty] at h
        simpa [Multiset.empty] using h)
    simpa using h
  have budget := sum_balance mask cost seed ex.seq 0 (by
    intro k hk
    simp only [Nat.zero_add]
    obtain ⟨r,hr,σ,sorted,eq⟩ := followsSteps_instance hv.2.1 hk
    have ⟨normal,between,atFirst,atLast⟩ := balance r hr σ _ ⟨sorted,ex,hv,rfl,k,hk,rfl,eq⟩
    rw [eq]
    by_cases a : k+1 = i
    · have action := (traceOf_at ex.seq hi hil f).mp hit
      have idx : i-1 = k := by omega
      simp only [idx,eq] at action
      simpa [cost,mask,a,show k < i by omega,ij,seed] using atFirst action
    · by_cases b : k+1 = j
      · have action := (traceOf_at ex.seq hj hjl h).mp late
        have idx : j-1 = k := by omega
        simp only [idx,eq] at action
        simpa [cost,mask,b,show ¬k < i by omega,show k < j by omega,show ¬j < i by omega,seed] using atLast action
      · by_cases before : k < i
        · simpa [cost,mask,a,b,before,show k+1 < i by omega,seed] using normal
        · by_cases middle : k < j
          · simpa [cost,mask,a,b,before,middle,show ¬k+1 < i by omega,show k+1 < j by omega,seed] using between
          · simp [cost,mask,a,b,before,middle,show ¬k+1 < i by omega,show ¬k+1 < j by omega])
  have fresh := ex.fresh_consumption_bound hv (fun r hr p hp => bne_iff_ne.mp (List.all_eq_true.mp (List.all_eq_true.mp clean r hr) p hp)) key
  change (ex.seq.map (fun p => seed p.1)).sum ≤ 1 at fresh
  have bound : ((List.range' 0 ex.seq.length).map cost).sum ≤ 1 := by omega
  have ii : i-1 < (List.range' 0 ex.seq.length).length := by simp; omega
  have jj : j-1 < (List.range' 0 ex.seq.length).length := by simp; omega
  have same := Execution.unique_index_of_sum_le_one cost bound ii jj
    (by simp [cost,show i-1+1 = i by omega]) (by simp [cost,show j-1+1 = j by omega])
  omega

end Tamarin.Semantics.OrderedBudget
