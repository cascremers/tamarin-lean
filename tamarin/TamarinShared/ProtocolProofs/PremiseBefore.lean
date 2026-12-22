import TamarinShared.ProtocolProofs.ExecutionInvariant

namespace Tamarin.Semantics.Execution
variable {F P : Type} [PubConst P] {T : Theory} {ex : Execution F P T.sig.equations}

/-- A fact used at the cutoff depends only on the conclusions of earlier steps. -/
theorem Fired.premiseBefore (valid : ex.Valid T.sig T.protocolAndDeductionRules) {cutoff}
    (property : GFact F P T.sig.equations → Prop)
    (step : ∀ {i r σ}, i < cutoff → Fired T ex i r σ → r ∈ T.protocolAndDeductionRules ++ [freshRule] →
      (∀ p ∈ r.premises, property (p.inst _ σ)) → ∀ p ∈ r.conclusions, property (p.inst _ σ))
    {i r σ} (fire : Fired T ex i r σ) (bound : i ≤ cutoff) (p : Fact TheoryTerm) (hp : p ∈ r.premises) :
    property (p.inst _ σ) := by
  induction i using Nat.strongRecOn generalizing r σ p with
  | ind i ih =>
    obtain ⟨ep,he,τ,j,lt,made,same⟩ := fire.origin valid p hp
    obtain ⟨rr,hr,mem⟩ := List.mem_flatMap.mp he
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp mem
    rw [← same]
    exact step (by omega) made hr (fun t ht => ih j lt made (by omega) t ht) q (List.mem_filter.mp hq).1


/-- Index the invariant by a fact's producer. A caller can use the strict
ordering of every premise's producer when proving the next conclusion. -/
theorem Fired.premiseOriginInvariant (valid : ex.Valid T.sig T.protocolAndDeductionRules)
    (property : Nat → GFact F P T.sig.equations → Prop)
    (step : ∀ {i r σ}, Fired T ex i r σ → r ∈ T.protocolAndDeductionRules ++ [freshRule] →
      (∀ p ∈ r.premises, ∃ j < i, property j (p.inst _ σ)) → ∀ p ∈ r.conclusions, property i (p.inst _ σ))
    {i r σ} (fire : Fired T ex i r σ) (p : Fact TheoryTerm) (mem : p ∈ r.premises) :
    ∃ j < i, property j (p.inst _ σ) := by
  induction i using Nat.strongRecOn generalizing r σ p with
  | ind i ih =>
    obtain ⟨ep,he,τ,j,lt,made,same⟩ := fire.origin valid p mem
    obtain ⟨rr,hr,mem⟩ := List.mem_flatMap.mp he
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp mem
    exact ⟨j,lt,same ▸ step made hr (fun t ht => ih j lt made t ht) q (List.mem_filter.mp hq).1⟩

end Tamarin.Semantics.Execution
