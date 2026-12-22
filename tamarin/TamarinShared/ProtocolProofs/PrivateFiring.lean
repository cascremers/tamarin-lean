import TamarinShared.ProtocolProofs.PrivateOrigin
import TamarinShared.ProtocolProofs.FiringInduction

namespace Tamarin.Semantics.GroundExecution.PrivateOrigin

/-- Recover the introducing firing even when that rule logs no action. -/
theorem earlierSite {T : Theory} (ok : signingAlgebra.Respects T.sig.equations)
    (tag : FunctionSymbolName) (ht : tag.text ≠ "true") (args : List Message)
    {tr : Trace FV PV T.sig.equations} {t r σ} (fire : FiringAt T tr t r σ)
    (p : Fact TheoryTerm) (hp : p ∈ r.premises) (contains : marked ok (.app tag args) (p.inst _ σ)) :
    ∃ ep ∈ obligations tag (T.protocolAndDeductionRules ++ [freshRule]), ∃ τ u,
      u < t ∧ FiringAt T tr u ep.1 τ ∧ ep.2.Hit (.app tag args) τ := by
  let made := fun (t : Rat) (f : GFact FV PV T.sig.equations) =>
    marked ok (.app tag args) f → ∃ ep ∈ obligations tag (T.protocolAndDeductionRules ++ [freshRule]),
      ∃ τ u, u ≤ t ∧ FiringAt T tr u ep.1 τ ∧ ep.2.Hit (.app tag args) τ
  have preserve : ∀ {t r σ}, FiringAt T tr t r σ → r ∈ T.protocolAndDeductionRules ++ [freshRule] →
      (∀ p ∈ r.premises, ∃ u, u < t ∧ made u (p.inst _ σ)) → ∀ c ∈ r.conclusions, made t (c.inst _ σ) := by
    intro t r σ fire member ih c hc contains
    rcases siteOrPremise ok tag ht args member fire.sorted hc contains with ⟨s,hm,hit⟩ | ⟨p,hp,earlier⟩
    · exact ⟨(r,s),hm,σ,t,Rat.le_refl,fire,hit⟩
    · obtain ⟨v,lt,has⟩ := ih p hp
      obtain ⟨ep,hm,τ,u,le,hf,hit⟩ := has earlier
      exact ⟨ep,hm,τ,u,Rat.le_trans le (Rat.le_of_lt lt),hf,hit⟩
  obtain ⟨v,lt,has⟩ := fire.premise_invariant made preserve p hp
  obtain ⟨ep,hm,τ,u,le,hf,hit⟩ := has contains
  exact ⟨ep,hm,τ,u,Std.lt_of_le_of_lt le lt,hf,hit⟩

end Tamarin.Semantics.GroundExecution.PrivateOrigin
