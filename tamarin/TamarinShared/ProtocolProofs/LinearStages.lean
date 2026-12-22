import TamarinShared.ProtocolProofs.UniqueProducer
import TamarinShared.ProtocolProofs.LinearBudget
import TamarinShared.ProtocolProofs.ExecutionInvariant

namespace Tamarin.Semantics.LinearStages
variable {F P : Type} [PubConst P] {T : Theory}
abbrev Args (F P : Type) (E : List Equation) := List (MsgE F P E)

noncomputable def selected {E} (name : String) (fields : Args F P E → Prop) (f : GFact F P E) : Bool :=
  if f.name == name then @decide (fields f.args) (Classical.propDecidable _) else false

def Single (ex : Execution F P T.sig.equations) (name : String) (fields : Args F P T.sig.equations → Prop) : Prop :=
  (ex.seq.map (fun s => (s.1.premises.filter (fun f => !f.persistent)).countP (selected name fields))).sum ≤ 1

variable {ex : Execution F P T.sig.equations}
private theorem atMost {E : List Equation} (name : String) (fields : Args F P E → Prop) (r : Rule) (σ : GSubst F P) :
    (r.inst E σ).conclusions.countP (selected name fields) ≤ r.conclusions.countP (·.name == name) := by
  change (r.conclusions.map (Fact.inst E σ)).countP _ ≤ _
  rw [List.countP_map]
  apply List.countP_mono_left
  intro p _ h
  by_cases hn : p.name = name
  · simp [hn]
  · simp [selected, Fact.inst, hn] at h

theorem fresh (valid : ex.Valid T.sig T.protocolAndDeductionRules)
    (clean : T.protocolAndDeductionRules.all (fun r => r.conclusions.all (·.name != "Fr")) = true)
    (x : MsgE F P T.sig.equations) : Single ex "Fr" (· = [x]) := by
  classical
  let f : GFact F P T.sig.equations := ⟨"Fr",false,[x]⟩
  have eq (ps : List (GFact F P T.sig.equations)) :
      (ps.filter (fun p => !p.persistent)).countP (selected "Fr" (· = [x])) = lfacts ps f := by
    induction ps with
    | nil => rfl
    | cons h t ih =>
      rcases h with ⟨n,b,args⟩
      cases b <;> by_cases hn : n = "Fr" <;> by_cases ha : args = [x] <;>
        simp_all [lfacts,Multiset.ofList,selected,f,List.count_cons]
  unfold Single
  simp only [eq]
  exact ex.fresh_consumption_bound valid (fun r hr p hp => bne_iff_ne.mp
    (List.all_eq_true.mp (List.all_eq_true.mp clean r hr) p hp)) x

/-- A linear stage has at most one matching use if its matching outputs
all originate at one step, and that step produces at most one such fact. -/
theorem fromUniqueOutput (valid : ex.Valid T.sig T.protocolAndDeductionRules) (name : String)
    (fields : Args F P T.sig.equations → Prop)
    (bound : (T.protocolAndDeductionRules ++ [freshRule]).all (fun r => r.conclusions.countP (·.name == name) ≤ 1) = true)
    (unique : ∀ ep ∈ T.producers name, ∀ eq ∈ T.producers name, ∀ {i j σ τ},
      Execution.Fired T ex i ep.1 σ → Execution.Fired T ex j eq.1 τ →
      fields (ep.2.inst _ σ).args → fields (eq.2.inst _ τ).args → i = j) : Single ex name fields := by
  classical
  let weight := fun (s : GroundRuleInstance F P T.sig.equations × State F P T.sig.equations) =>
    s.1.conclusions.countP (selected name fields)
  apply Nat.le_trans (ex.marked_consumption valid (selected name fields))
  apply LinearBudget.sum_bound_of_unique_index ex.seq weight
  · intro s hs
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hs
    obtain ⟨r,hr,σ,_,eq⟩ := followsSteps_instance valid.2.1 hi
    change ex.seq[i].1.conclusions.countP (selected name fields) ≤ 1
    rw [eq]
    exact Nat.le_trans (atMost name fields r σ) (of_decide_eq_true (List.all_eq_true.mp bound r hr))
  · have source (i : Nat) (hi : i < ex.seq.length) (pos : 0 < weight ex.seq[i]) :
        ∃ ep ∈ T.producers name, ∃ σ, Execution.Fired T ex i ep.1 σ ∧ fields (ep.2.inst _ σ).args := by
      obtain ⟨r,hr,σ,sorted,eq⟩ := followsSteps_instance valid.2.1 hi
      obtain ⟨c,hc,yes⟩ := List.countP_pos_iff.mp pos
      rw [eq] at hc
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hc
      have tag : q.name = name := by
        apply Classical.byContradiction
        intro hn
        simp [selected,Fact.inst,hn] at yes
      have member : (r,q) ∈ T.producers name := List.mem_flatMap.mpr ⟨r,hr,List.mem_map.mpr
        ⟨q,List.mem_filter.mpr ⟨hq,by simp [tag]⟩,rfl⟩⟩
      exact ⟨_,member,σ,⟨sorted,hi,eq⟩,of_decide_eq_true (by simpa only [selected,
        show (q.inst _ σ).name = name from tag,beq_self_eq_true,if_true] using yes)⟩
    intro i j hi hj left right
    obtain ⟨p,hp,σ,f,pf⟩ := source i hi left
    obtain ⟨q,hq,τ,g,qf⟩ := source j hj right
    exact unique p hp q hq f g pf qf

/-- Transfer a single use through a stage. Every qualifying output must consume
an input from the preceding stage and be the only output with its name. -/
theorem transfer (valid : ex.Valid T.sig T.protocolAndDeductionRules)
    {input output : String} {prior next : Args F P T.sig.equations → Prop}
    (single : Single ex input prior)
    (step : ∀ ep ∈ T.producers output, ∀ {i σ}, Execution.Fired T ex i ep.1 σ →
      next (ep.2.inst T.sig.equations σ).args →
      ep.1.conclusions.countP (·.name == output) ≤ 1 ∧
        ∃ p ∈ ep.1.premises, p.persistent = false ∧ p.name = input ∧ prior (p.inst T.sig.equations σ).args) :
    Single ex output next := by
  classical
  apply Nat.le_trans (ex.marked_consumption valid (selected output next))
  apply Nat.le_trans _ single
  have mono {α : Type} (xs : List α) (a b : α → Nat) (le : ∀ s ∈ xs, a s ≤ b s) :
      (xs.map a).sum ≤ (xs.map b).sum := by
    induction xs with
    | nil => exact Nat.le_refl 0
    | cons s ss ih => exact Nat.add_le_add (le _ (.head _)) (ih (fun u hu => le _ (.tail _ hu)))
  apply mono
  intro s hs
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hs
  obtain ⟨r,hr,σ,sorted,eq⟩ := followsSteps_instance valid.2.1 hi
  rw [eq]
  by_cases positive : 0 < (r.inst T.sig.equations σ).conclusions.countP (selected output next)
  · obtain ⟨f,hf,yes⟩ := List.countP_pos_iff.mp positive
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hf
    have name : p.name = output := by
      apply Classical.byContradiction
      intro hn
      simp [selected,Fact.inst,hn] at yes
    have accepted : next (p.inst T.sig.equations σ).args := of_decide_eq_true (by simpa only [selected, show (p.inst T.sig.equations σ).name = output from name, beq_self_eq_true,if_true] using yes)
    have producer : (r,p) ∈ T.producers output :=
      List.mem_flatMap.mpr ⟨r,hr,List.mem_map.mpr ⟨p,List.mem_filter.mpr ⟨hp,by simp [name]⟩,rfl⟩⟩
    obtain ⟨bound,q,hq,linear,tag,hit⟩ := step _ producer ⟨sorted,hi,eq⟩ accepted
    apply Nat.le_trans (Nat.le_trans (atMost output next r σ) bound)
    apply List.countP_pos_iff.mpr
    exact ⟨q.inst _ σ,List.mem_filter.mpr ⟨List.mem_map_of_mem hq,by simp [Fact.inst,linear]⟩,by simpa only [selected,show (q.inst T.sig.equations σ).name = input from tag,beq_self_eq_true,if_true] using (decide_eq_true hit : @decide _ (Classical.propDecidable _) = true)⟩
  · omega

theorem unique {name : String} {fields : Args F P T.sig.equations → Prop} (single : Single ex name fields)
    {i j r s σ τ} (left : Execution.Fired T ex i r σ) (right : Execution.Fired T ex j s τ)
    {p q : Fact TheoryTerm} (hp : p ∈ r.premises) (hq : q ∈ s.premises)
    (lp : p.persistent = false) (lq : q.persistent = false) (np : p.name = name) (nq : q.name = name)
    (kp : fields (p.inst _ σ).args) (kq : fields (q.inst _ τ).args) : i = j := by
  classical
  unfold Single at single
  apply Execution.unique_index_of_sum_le_one _ single left.within right.within
  · rw [left.same]
    exact List.countP_pos_iff.mpr ⟨p.inst _ σ,List.mem_filter.mpr ⟨List.mem_map_of_mem hp,by simp [Fact.inst,lp]⟩,by simpa only [selected,show (p.inst T.sig.equations σ).name = name from np,beq_self_eq_true,if_true] using (decide_eq_true kp : @decide _ (Classical.propDecidable _) = true)⟩
  · rw [right.same]
    exact List.countP_pos_iff.mpr ⟨q.inst _ τ,List.mem_filter.mpr ⟨List.mem_map_of_mem hq,by simp [Fact.inst,lq]⟩,by simpa only [selected,show (q.inst T.sig.equations τ).name = name from nq,beq_self_eq_true,if_true] using (decide_eq_true kq : @decide _ (Classical.propDecidable _) = true)⟩

end Tamarin.Semantics.LinearStages
