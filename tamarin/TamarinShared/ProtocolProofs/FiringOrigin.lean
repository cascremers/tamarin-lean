import TamarinShared.ProtocolProofs.RuleOccurrence

namespace Tamarin.Semantics

open CausalPredecessor
variable {F P : Type} [PubConst P] {T : Theory}

/-- A concrete rule firing, including silent rules. Its trace index supports
chaining origin arguments through any number of intermediate premises. -/
structure FiringAt (T : Theory) (tr : Trace F P T.sig.equations) (time : Rat)
    (r : Rule) (θ : GSubst F P) : Prop where
  sorted : θ.RespectsSorts T.sig
  occurred : ∃ ex : Execution F P T.sig.equations, ex.Valid T.sig T.protocolAndDeductionRules ∧
    ex.trace = tr ∧ ∃ k : Nat, ∃ hk : k < ex.seq.length,
      time = ((k + 1 : Nat) : Rat) ∧ ex.seq[k].1 = r.inst T.sig.equations θ

theorem FiringAt.action {tr : Trace F P T.sig.equations} {time r θ} (h : FiringAt T tr time r θ)
    (p : Fact TheoryTerm) (hp : p ∈ r.actions) : tr.actionOccursAt (p.inst _ θ) time := by
  obtain ⟨_, ex, _, rfl, k, hk, rfl, same⟩ := h
  refine ⟨k+1, rfl, ⟨by omega, ?_⟩, ?_⟩
  · simpa [Execution.trace, traceOf_length] using (show k+1 ≤ ex.seq.length by omega)
  · apply (traceOf_at ex.seq (by omega) (by omega) _).mpr
    change p.inst _ θ ∈ ex.seq[k].1.actions
    rw [same]
    exact List.mem_map_of_mem hp

/-- The trace letter at the firing's time contains only its instantiated
actions. This also applies when two action predicates refer to the same time. -/
theorem FiringAt.actionsAt {tr : Trace F P T.sig.equations} {time r θ} (h : FiringAt T tr time r θ)
    {f : GFact F P T.sig.equations} (seen : tr.actionOccursAt f time) :
    f ∈ (r.inst T.sig.equations θ).actions := by
  obtain ⟨_, ex, _, rfl, k, hk, rfl, same⟩ := h
  obtain ⟨j,hj,_,mem⟩ := seen
  have index : k+1 = j := by exact_mod_cast hj
  subst j
  have actual := (traceOf_at ex.seq (by omega : 1 ≤ k+1) (by omega) f).mp mem
  change f ∈ ex.seq[k].1.actions at actual
  simpa only [same] using actual

def Theory.producers (T : Theory) (name : String) : List (Rule × Fact TheoryTerm) :=
  (T.protocolAndDeductionRules ++ [freshRule]).flatMap fun r =>
    (r.conclusions.filter (·.name == name)).map fun p => (r, p)

theorem Theory.firing_of_action {tr : Trace F P T.sig.equations}
    (valid : IsTrace T.sig T.protocolAndDeductionRules tr) {time : Rat} {f}
    (event : tr.actionOccursAt f time) :
    ∃ ep ∈ T.emitters f.name, ∃ θ : GSubst F P, FiringAt T tr time ep.1 θ ∧
      ep.2.inst T.sig.equations θ = f := by
  obtain ⟨ex, v, rfl⟩ := valid
  obtain ⟨k, rfl, ⟨hk, hlen⟩, hf⟩ := event
  have bound : k ≤ ex.seq.length := by simpa [Execution.trace, traceOf_length] using hlen
  have act := (traceOf_at ex.seq hk bound f).mp hf
  obtain ⟨r, hr, θ, sorted, he⟩ := followsSteps_instance v.2.1 (k := k - 1) (by omega)
  rw [he] at act
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp act
  refine ⟨(r, p), List.mem_flatMap.mpr ⟨r, hr, List.mem_map.mpr ⟨p,
    List.mem_filter.mpr ⟨hp, by simp [Fact.inst]⟩, rfl⟩⟩, θ, ⟨sorted, ex, v, rfl, k-1, by omega, ?_, he⟩, rfl⟩
  exact_mod_cast (show k = k-1+1 by omega)

theorem Execution.earlier_conclusion {E : List Equation} {sig : Signature} {R : List Rule}
    {seq : StepSequence F P E} {s : State F P E} (chain : followsSteps sig R s seq)
    (f : GFact F P E) {k : Nat} (hk : k < seq.length) (prem : f ∈ seq[k].1.premises) :
    s.toSet f ∨ ∃ j : Nat, ∃ hj : j < k, f ∈ seq[j].1.conclusions := by
  induction seq generalizing s k with
  | nil => simp at hk
  | cons step seq ih =>
    cases k with
    | zero => exact Or.inl (premise_present chain.1 prem)
    | succ k =>
      rcases ih chain.2 (by simpa using hk) prem with next | ⟨j, hj, done⟩
      · rcases state_origin chain.1 next with held | produced
        · exact Or.inl held
        · exact Or.inr ⟨0, by omega, produced⟩
      · exact Or.inr ⟨j+1, by omega, done⟩

theorem FiringAt.origin {tr : Trace F P T.sig.equations} {time r θ} (h : FiringAt T tr time r θ)
    (p : Fact TheoryTerm) (hp : p ∈ r.premises) :
    ∃ ep ∈ T.producers p.name, ∃ σ : GSubst F P, ∃ t, t < time ∧ FiringAt T tr t ep.1 σ ∧
      ep.2.inst T.sig.equations σ = p.inst T.sig.equations θ := by
  obtain ⟨_, ex, v, rfl, k, hk, rfl, same⟩ := h
  have mem : p.inst _ θ ∈ ex.seq[k].1.premises := by rw [same]; exact List.mem_map_of_mem hp
  rcases Execution.earlier_conclusion v.2.1 _ hk mem with empty | ⟨j, hj, produced⟩
  · rw [v.1] at empty
    exact (Multiset.not_toSet_empty _ empty).elim
  obtain ⟨rule, hr, σ, sorted, he⟩ := followsSteps_instance v.2.1 (k := j) (by omega)
  rw [he] at produced
  obtain ⟨a, ha, equal⟩ := List.mem_map.mp produced
  have name : a.name = p.name := congrArg (fun f : GFact F P T.sig.equations => f.name) equal
  refine ⟨(rule,a), List.mem_flatMap.mpr ⟨rule, hr, List.mem_map.mpr ⟨a, List.mem_filter.mpr ⟨ha, by simp [name]⟩, rfl⟩⟩,
    σ, ((j+1 : Nat) : Rat), ?_, ⟨sorted, ex, v, rfl, j, by omega, rfl, he⟩, equal⟩
  exact_mod_cast (show j+1 < k+1 by omega)

end Tamarin.Semantics
