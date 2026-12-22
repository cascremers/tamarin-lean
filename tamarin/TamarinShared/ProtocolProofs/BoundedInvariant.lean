import TamarinShared.ProtocolProofs.ExecutionInvariant

namespace Tamarin.Semantics.Execution
variable {F P : Type} [PubConst P] {T : Theory} {ex : Execution F P T.sig.equations}

/-- A premise depends only on firings strictly before its consumer. The
invariant may consequently refer to a fixed deadline in the same execution. -/
theorem Fired.premise_before {bound i r σ} (valid : ex.Valid T.sig T.protocolAndDeductionRules)
    (property : GFact F P T.sig.equations → Prop)
    (preserve : ∀ {j s τ}, j < bound → Fired T ex j s τ → s ∈ T.protocolAndDeductionRules ++ [freshRule] →
      (∀ p ∈ s.premises, property (p.inst _ τ)) → ∀ q ∈ s.conclusions, property (q.inst _ τ))
    (fire : Fired T ex i r σ) (endBy : i ≤ bound) : ∀ p ∈ r.premises, property (p.inst _ σ) := by
  induction i using Nat.strongRecOn generalizing r σ with
  | ind i ih =>
    intro p hp
    obtain ⟨ep,found,τ,j,earlier,source,eq⟩ := fire.origin valid p hp
    obtain ⟨s,hs,fromRule⟩ := List.mem_flatMap.mp found
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp fromRule
    rw [← eq]
    exact preserve (by omega) source hs (ih j earlier source (by omega)) q (List.mem_filter.mp hq).1

end Tamarin.Semantics.Execution
