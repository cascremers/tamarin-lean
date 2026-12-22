import TamarinShared.ProtocolProofs.ProjectionFlow

namespace Tamarin.Semantics.Exposure.ProjectionFlow

/-- Only firings strictly before the chosen consumer can supply its premises. -/
theorem safeBefore {α : Type} [Interpretation α] {ops : FunctionSymbolName → α} {atoms : FV → Bits}
    {T : Theory} {ex : Execution FV PV T.sig.equations} (ok : (algebra ops atoms).Respects T.sig.equations)
    (cols : Columns) (extra : Rule → Var → Bool)
    (checked : (T.protocolAndDeductionRules ++ [freshRule]).all (check ops cols extra) = true)
    (valid : ex.Valid T.sig T.protocolAndDeductionRules) {cutoff}
    (exception : ∀ {i r σ}, i < cutoff → Execution.Fired T ex i r σ →
      r ∈ T.protocolAndDeductionRules ++ [freshRule] → ∀ v, extra r v = true → environment ops atoms σ v = clear)
    {i r σ} (fire : Execution.Fired T ex i r σ) (bound : i ≤ cutoff) (p : Fact TheoryTerm) (mem : p ∈ r.premises) :
    Safe ok cols (p.inst _ σ) := by
  induction i using Nat.strongRecOn generalizing r σ p with
  | ind i ih =>
    obtain ⟨ep,hm,τ,j,lt,made,eq⟩ := fire.origin valid p mem
    obtain ⟨q,hq,ends⟩ := List.mem_flatMap.mp hm
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp ends
    rw [← eq]
    exact preserves ok cols made.sorted extra (List.all_eq_true.mp checked _ hq)
      (exception (by omega) made hq) (fun a ha => ih j lt made (by omega) a ha)
      c (List.mem_append_left _ (List.mem_filter.mp hc).1)

end Tamarin.Semantics.Exposure.ProjectionFlow
