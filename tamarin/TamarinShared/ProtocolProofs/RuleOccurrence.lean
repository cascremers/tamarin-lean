import TamarinShared.ProtocolProofs.CausalPredecessor

namespace Tamarin.Semantics

open CausalPredecessor

variable {F P : Type} [PubConst P] {T : Theory}

/-- Evidence provided by a single firing. It can supply actions at the same
timepoint and trace predecessors of its premises. -/
structure RuleOccurrence (T : Theory) (tr : Trace F P T.sig.equations) (time : Rat)
    (r : Rule) (θ : GSubst F P) : Prop where
  sorted : θ.RespectsSorts T.sig
  together : ∀ p ∈ r.actions, tr.actionOccursAt (p.inst T.sig.equations θ) time
  before : ∀ (source marked : GFact F P T.sig.equations → Prop),
    (∀ g, IsGroundInstance T.sig (T.protocolAndDeductionRules ++ [freshRule]) g →
      Has marked g.conclusions → Has source g.actions ∨ Has marked g.premises) →
    Has marked (r.inst T.sig.equations θ).premises →
    ∃ (prior : Rat) (s : GFact F P T.sig.equations), tr.actionOccursAt s prior ∧ source s ∧ prior < time

/-- Each emitter is paired with the specific action pattern it contributes. -/
def Theory.emitters (T : Theory) (name : String) : List (Rule × Fact TheoryTerm) :=
  (T.protocolAndDeductionRules ++ [freshRule]).flatMap fun r =>
    (r.actions.filter (·.name == name)).map fun p => (r, p)

/-- Identify the emitting pattern within a given ground rule instance. -/
theorem Theory.emitter_of_instance {g : GroundRuleInstance F P T.sig.equations}
    (inst : IsGroundInstance T.sig (T.protocolAndDeductionRules ++ [freshRule]) g)
    {f : GFact F P T.sig.equations} (act : f ∈ g.actions) :
    ∃ ep ∈ T.emitters f.name, ∃ θ : GSubst F P,
      g = ep.1.inst T.sig.equations θ ∧ ep.2.inst T.sig.equations θ = f := by
  obtain ⟨r, hr, θ, _, rfl⟩ := inst
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp act
  exact ⟨(r,p), List.mem_flatMap.mpr ⟨r, hr, List.mem_map.mpr ⟨p,
    List.mem_filter.mpr ⟨hp, by simp [Fact.inst]⟩, rfl⟩⟩, θ, rfl, rfl⟩

theorem Theory.emitter_of_occurs {tr : Trace F P T.sig.equations}
    (valid : IsTrace T.sig T.protocolAndDeductionRules tr) {time : Rat} {f}
    (event : tr.actionOccursAt f time) :
    ∃ ep ∈ T.emitters f.name, ∃ θ : GSubst F P, RuleOccurrence T tr time ep.1 θ ∧
      ep.2.inst T.sig.equations θ = f := by
  obtain ⟨ex, ⟨empty, chain, _⟩, rfl⟩ := valid
  obtain ⟨k, rfl, ⟨hk, hlen⟩, hf⟩ := event
  have bound : k ≤ ex.seq.length := by simpa [Execution.trace, traceOf_length] using hlen
  have act := (traceOf_at ex.seq hk bound f).mp hf
  obtain ⟨r, hr, θ, sorted, he⟩ := followsSteps_instance chain (k := k - 1) (by omega)
  rw [he] at act
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp act
  refine ⟨(r, p), List.mem_flatMap.mpr ⟨r, hr, List.mem_map.mpr ⟨p,
    List.mem_filter.mpr ⟨hp, by simp [Fact.inst]⟩, rfl⟩⟩, θ, ⟨sorted, ?_, ?_⟩, rfl⟩
  · intro q hq
    refine ⟨k, rfl, ⟨hk, hlen⟩, (traceOf_at ex.seq hk bound _).mpr ?_⟩
    rw [he]
    exact List.mem_map_of_mem hq
  · intro source marked progress premise
    rw [← he] at premise
    rcases earlierPremise source marked chain progress (k := k - 1) (by omega) premise with
      ⟨f, present, _⟩ | ⟨j, hj, s, hs, hsrc⟩
    · rw [empty] at present
      exact (Multiset.not_toSet_empty _ present).elim
    · have hbound : j + 1 ≤ ex.seq.length := by omega
      refine ⟨(j+1 : Nat), s, ⟨j+1, rfl, ⟨by omega, ?_⟩, ?_⟩, hsrc, ?_⟩
      · simpa [Execution.trace, traceOf_length] using hbound
      · apply (traceOf_at ex.seq (by omega) hbound s).mpr
        simpa using hs
      · exact_mod_cast (show j+1 < k by omega)

end Tamarin.Semantics
