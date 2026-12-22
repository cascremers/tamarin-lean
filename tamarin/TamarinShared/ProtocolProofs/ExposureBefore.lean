import TamarinShared.ProtocolProofs.ExposureFlow
import TamarinShared.ProtocolProofs.ExecutionInvariant

namespace Tamarin.Semantics.Exposure
variable {T : Theory} {ex : Execution FV PV T.sig.equations}

/-- A premise only depends on strictly earlier firings. Exceptional variables
therefore need to be clear only before the specified consumer. -/
theorem safePremiseBefore {tag : Nat} (ok : (model tag).Respects T.sig.equations)
    (cols : Columns) (extra : Rule → Var → Bool)
    (checked : (T.protocolAndDeductionRules ++ [freshRule]).all (checkedUsing cols extra) = true)
    (valid : ex.Valid T.sig T.protocolAndDeductionRules) {cutoff}
    (extraClear : ∀ {i r σ}, i < cutoff → Execution.Fired T ex i r σ →
      r ∈ T.protocolAndDeductionRules ++ [freshRule] → ∀ v, extra r v = true → env tag σ v = clear)
    {i r σ} (fire : Execution.Fired T ex i r σ) (bound : i ≤ cutoff) (p : Fact TheoryTerm) (hp : p ∈ r.premises) :
    Safe ok cols (p.inst _ σ) := by
  induction i using Nat.strongRecOn generalizing r σ p with
  | ind i ih =>
    obtain ⟨ep,he,τ,j,lt,made,same⟩ := fire.origin valid p hp
    obtain ⟨rr,hr,mem⟩ := List.mem_flatMap.mp he
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp mem
    rw [← same]
    exact preservesUsing (made.firingAt valid) ok cols extra (List.all_eq_true.mp checked _ hr)
      (extraClear (by omega) made hr) (fun q hq => ih j lt made (by omega) q hq)
      _ (List.mem_append_left _ (List.mem_filter.mp hq).1)

/-- Trace-time version of the exposure bound. Firings at or after the consumer
do not contribute to any of its premises. -/
theorem safePremiseBeforeTime {tr : Trace FV PV T.sig.equations} {tag : Nat}
    (ok : (model tag).Respects T.sig.equations) (cols : Columns) (extra : Rule → Var → Bool)
    (checked : (T.protocolAndDeductionRules ++ [freshRule]).all (checkedUsing cols extra) = true)
    {t r σ} (fire : FiringAt T tr t r σ)
    (extraClear : ∀ {s q τ}, s < t → FiringAt T tr s q τ →
      q ∈ T.protocolAndDeductionRules ++ [freshRule] → ∀ v, extra q v = true → env tag τ v = clear)
    (p : Fact TheoryTerm) (hp : p ∈ r.premises) : Safe ok cols (p.inst _ σ) := by
  obtain ⟨sorted,ex,valid,rfl,i,within,rfl,same⟩ := fire
  exact safePremiseBefore ok cols extra checked valid (cutoff := i) (fun lt earlier =>
    extraClear (Rat.natCast_lt_natCast.mpr (Nat.succ_lt_succ lt)) (earlier.firingAt valid))
    ⟨sorted,within,same⟩ (Nat.le_refl i) p hp

end Tamarin.Semantics.Exposure
