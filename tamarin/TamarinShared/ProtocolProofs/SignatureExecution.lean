import TamarinShared.ProtocolProofs.SignedPayload
import TamarinShared.ProtocolProofs.ExecutionInvariant

namespace Tamarin.Semantics.SignatureOccurrence
open Exposure
variable {T : Theory} {ex : Execution FV PV T.sig.equations}

private theorem producer_mem {name : String} {ep} (h : ep ∈ T.producers name) :
    ep.1 ∈ T.protocolAndDeductionRules ++ [freshRule] ∧ ep.2 ∈ ep.1.conclusions := by
  obtain ⟨r,hr,mem⟩ := List.mem_flatMap.mp h
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp mem
  exact ⟨hr,(List.mem_filter.mp hc).1⟩

/-- Retain the execution index of an origin so that separate credential
registrations can be compared using fresh-name uniqueness in that execution. -/
theorem earlierIn (mark : Marker T.sig.equations) (ok : (model mark).Respects T.sig.equations)
    (valid : ex.Valid T.sig T.protocolAndDeductionRules) {i r σ} (fire : Execution.Fired T ex i r σ)
    (p : Fact TheoryTerm) (hp : p ∈ r.premises) (bad : ¬ Clean mark ok (p.inst _ σ)) :
    ∃ ep ∈ obligations (T.protocolAndDeductionRules ++ [freshRule]), ∃ τ j,
      j < i ∧ Execution.Fired T ex j ep.1 τ ∧ value mark τ ep.2 ≠ clear := by
  induction i using Nat.strongRecOn generalizing r σ p with
  | ind i ih =>
    obtain ⟨ep,he,ρ,j,lt,made,same⟩ := fire.origin valid p hp
    rw [← same] at bad
    by_cases pre : ∀ q ∈ ep.1.premises, Clean mark ok (q.inst _ ρ)
    · obtain ⟨site,mem,hit⟩ := site_or_input mark ok (producer_mem he).1 made.sorted (producer_mem he).2 bad pre
      exact ⟨(ep.1,site),mem,ρ,j,lt,made,hit⟩
    · simp only [Classical.not_forall] at pre
      obtain ⟨q,hq,dirty⟩ := pre
      obtain ⟨site,mem,τ,k,earlier,origin,hit⟩ := ih j lt made q hq dirty
      exact ⟨site,mem,τ,k,by omega,origin,hit⟩

end Tamarin.Semantics.SignatureOccurrence
