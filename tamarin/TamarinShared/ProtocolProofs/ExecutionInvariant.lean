import TamarinShared.ProtocolProofs.FiringFresh

namespace Tamarin.Semantics.Execution
open CausalPredecessor
variable {F P : Type} [PubConst P] {T : Theory} {ex : Execution F P T.sig.equations}

/-- A rule instance in a particular execution. The index retains silent steps
and allocations whose fresh arguments do not appear in the visible trace. -/
structure Fired (T : Theory) (ex : Execution F P T.sig.equations) (i : Nat)
    (r : Rule) (σ : GSubst F P) : Prop where
  sorted : σ.RespectsSorts T.sig
  within : i < ex.seq.length
  same : ex.seq[i].1 = r.inst T.sig.equations σ

theorem Fired.firingAt {i r σ} (h : Fired T ex i r σ) (valid : ex.Valid T.sig T.protocolAndDeductionRules) :
    FiringAt T ex.trace ((i+1 : Nat) : Rat) r σ := ⟨h.sorted,ex,valid,rfl,i,h.within,rfl,h.same⟩

/-- Classify a fresh message by an action at the step that allocated it,
even when the action itself does not contain the message. -/
def AllocatedAt {E : List Equation} (ex : Execution F P E) (name : String) (x : MsgE F P E) : Prop :=
  ∃ (i : Nat) (hi : i < ex.seq.length), ⟨"Fr",false,[x]⟩ ∈ ex.seq[i].1.premises ∧
    ∃ a ∈ ex.seq[i].1.actions, a.name = name

theorem Fired.allocated_iff {i r σ} (here : Fired T ex i r σ) (valid : ex.Valid T.sig T.protocolAndDeductionRules)
    (clean : T.protocolAndDeductionRules.all (fun r => r.conclusions.all (·.name != "Fr")) = true)
    {x} (fresh : ⟨"Fr",false,[x]⟩ ∈ (r.inst _ σ).premises) (name : String) :
    AllocatedAt ex name x ↔ ∃ a ∈ r.actions, a.name = name := by
  constructor
  · rintro ⟨j,hj,prior,a,act,hn⟩
    obtain rfl := ex.fresh_consumers_unique valid (fun rr hr p hp =>
      bne_iff_ne.mp (List.all_eq_true.mp (List.all_eq_true.mp clean rr hr) p hp)) x
      here.within hj (here.same ▸ fresh) prior
    rw [here.same] at act
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp act
    exact ⟨p,hp,hn⟩
  · rintro ⟨p,hp,nameEq⟩
    refine ⟨i,here.within,here.same ▸ fresh,p.inst _ σ,?_,nameEq⟩
    rw [here.same]
    exact List.mem_map_of_mem hp

/-- An invariant may refer to other firings of this same execution.
Every premise used in the induction comes from a strictly earlier step. -/
theorem valid_step_invariant (valid : ex.Valid T.sig T.protocolAndDeductionRules)
    (property : GFact F P T.sig.equations → Prop)
    (step : ∀ {i r σ}, Fired T ex i r σ → r ∈ T.protocolAndDeductionRules ++ [freshRule] →
      (∀ p ∈ r.premises, property (p.inst _ σ)) →
      ∀ p ∈ r.conclusions ++ r.actions, property (p.inst _ σ))
    (i : Nat) (hi : i < ex.seq.length) :
    ∀ p ∈ ex.seq[i].1.conclusions ++ ex.seq[i].1.actions, property p := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    obtain ⟨r,hr,σ,sorted,eq⟩ := followsSteps_instance valid.2.1 hi
    have pre (p : Fact TheoryTerm) (hp : p ∈ r.premises) : property (p.inst _ σ) := by
      have prem : p.inst _ σ ∈ ex.seq[i].1.premises := eq ▸ List.mem_map_of_mem hp
      rcases earlier_conclusion valid.2.1 _ hi prem with empty | ⟨j,hj,mem⟩
      · rw [valid.1] at empty
        exact (Multiset.not_toSet_empty _ empty).elim
      · exact ih j hj (by omega) _ (List.mem_append_left _ mem)
    intro p hp
    rw [eq] at hp
    change p ∈ r.conclusions.map (Fact.inst _ σ) ++ r.actions.map (Fact.inst _ σ) at hp
    rw [← List.map_append] at hp
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
    exact step ⟨sorted,hi,eq⟩ hr pre q hq

theorem valid_action_invariant (valid : ex.Valid T.sig T.protocolAndDeductionRules)
    (property : GFact F P T.sig.equations → Prop)
    (step : ∀ {i r σ}, Fired T ex i r σ → r ∈ T.protocolAndDeductionRules ++ [freshRule] →
      (∀ p ∈ r.premises, property (p.inst _ σ)) →
      ∀ p ∈ r.conclusions ++ r.actions, property (p.inst _ σ))
    {f t} (seen : ex.trace.actionOccursAt f t) : property f := by
  obtain ⟨k,_,⟨positive,bound⟩,event⟩ := seen
  have len : k ≤ ex.seq.length := by simpa [Execution.trace,traceOf_length] using bound
  exact valid_step_invariant valid property step (k-1) (by omega) f (List.mem_append_right _ ((traceOf_at ex.seq positive len f).mp event))

theorem Fired.premise_invariant (valid : ex.Valid T.sig T.protocolAndDeductionRules)
    (property : GFact F P T.sig.equations → Prop)
    (step : ∀ {i r σ}, Fired T ex i r σ → r ∈ T.protocolAndDeductionRules ++ [freshRule] →
      (∀ p ∈ r.premises, property (p.inst _ σ)) →
      ∀ p ∈ r.conclusions ++ r.actions, property (p.inst _ σ))
    {i r σ} (fire : Fired T ex i r σ) (p : Fact TheoryTerm) (hp : p ∈ r.premises) :
    property (p.inst _ σ) := by
  have hi := fire.within
  have prem : p.inst _ σ ∈ ex.seq[i].1.premises := fire.same ▸ List.mem_map_of_mem hp
  rcases earlier_conclusion valid.2.1 _ fire.within prem with empty | ⟨j,hj,mem⟩
  · rw [valid.1] at empty
    exact (Multiset.not_toSet_empty _ empty).elim
  · exact valid_step_invariant valid property step j (by have := fire.within; omega) _ (List.mem_append_left _ mem)

theorem fired_of_action (valid : ex.Valid T.sig T.protocolAndDeductionRules) {time : Rat} {f}
    (seen : ex.trace.actionOccursAt f time) :
    ∃ ep ∈ T.emitters f.name, ∃ σ i, Fired T ex i ep.1 σ ∧ time = ((i+1 : Nat) : Rat) ∧ ep.2.inst _ σ = f := by
  obtain ⟨k,rfl,⟨positive,bound⟩,event⟩ := seen
  have len : k ≤ ex.seq.length := by simpa [Execution.trace,traceOf_length] using bound
  have act := (traceOf_at ex.seq positive len f).mp event
  obtain ⟨r,hr,σ,sorted,eq⟩ := followsSteps_instance valid.2.1 (k := k-1) (by omega)
  rw [eq] at act
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp act
  exact ⟨(r,p),List.mem_flatMap.mpr ⟨r,hr,List.mem_map.mpr ⟨p,List.mem_filter.mpr ⟨hp,by simp [Fact.inst]⟩,rfl⟩⟩,
    σ,k-1,⟨sorted,by omega,eq⟩,by exact_mod_cast (show k = k-1+1 by omega),rfl⟩

/-- Follow a premise to a producer within the same execution. -/
theorem Fired.origin {i r θ} (fire : Fired T ex i r θ) (valid : ex.Valid T.sig T.protocolAndDeductionRules)
    (p : Fact TheoryTerm) (hp : p ∈ r.premises) :
    ∃ ep ∈ T.producers p.name, ∃ σ j, j < i ∧ Fired T ex j ep.1 σ ∧ ep.2.inst T.sig.equations σ = p.inst T.sig.equations θ := by
  have hi := fire.within
  have mem : p.inst _ θ ∈ ex.seq[i].1.premises := by rw [fire.same]; exact List.mem_map_of_mem hp
  rcases Execution.earlier_conclusion valid.2.1 _ fire.within mem with empty | ⟨j, hj, produced⟩
  · rw [valid.1] at empty
    exact (Multiset.not_toSet_empty _ empty).elim
  obtain ⟨rule, hr, σ, sorted, he⟩ := followsSteps_instance valid.2.1 (k := j) (by omega)
  rw [he] at produced
  obtain ⟨a, ha, equal⟩ := List.mem_map.mp produced
  have name : a.name = p.name := congrArg (fun f : GFact F P T.sig.equations => f.name) equal
  refine ⟨(rule,a), List.mem_flatMap.mpr ⟨rule, hr, List.mem_map.mpr ⟨a, List.mem_filter.mpr ⟨ha, by simp [name]⟩, rfl⟩⟩,
    σ,j,hj,⟨sorted,by have := fire.within; omega,he⟩,equal⟩

end Tamarin.Semantics.Execution
