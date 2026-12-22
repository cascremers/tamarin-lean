import TamarinShared.ProtocolProofs.LinearOrigin
import TamarinShared.ProtocolProofs.FiringInduction

namespace Tamarin.Semantics
open IndexedBudget LinearHistory
variable {F P : Type} [PubConst P] {T : Theory} {tr : Trace F P T.sig.equations}

/-- Propagate a property of a selected linear state from an observed action
up to a later use. The induction needs to cover only intervening writers. -/
theorem FiringAt.linearInterval (states events : Fields) (key : MsgE F P T.sig.equations)
    (name : String) (property : GFact F P T.sig.equations → Prop)
    (clean : T.protocolAndDeductionRules.all (fun r => r.conclusions.all (·.name != "Fr")) = true)
    (balanced : (T.protocolAndDeductionRules ++ [freshRule]).all (IndexedBudget.balanced states []) = true)
    (touches : (T.protocolAndDeductionRules ++ [freshRule]).all (writes states events) = true)
    {i j : Rat} {f} (seen : tr.actionOccursAt f i) (marked : field events f = some key)
    (base : ∀ ep ∈ T.producers name, ∀ {σ}, FiringAt T tr i ep.1 σ →
      field states (ep.2.inst _ σ) = some key → property (ep.2.inst _ σ))
    (step : ∀ ep ∈ T.producers name, ∀ {u σ}, FiringAt T tr u ep.1 σ → i < u → u < j →
      field states (ep.2.inst _ σ) = some key →
      (∀ p ∈ ep.1.premises, p.name = name → p.persistent = false →
        field states (p.inst _ σ) = some key → property (p.inst _ σ)) → property (ep.2.inst _ σ))
    {t r σ} (fire : FiringAt T tr t r σ) (lower : i < t) (upper : t ≤ j)
    (p : Fact TheoryTerm) (hp : p ∈ r.premises) (hn : p.name = name) (lin : p.persistent = false)
    (selected : field states (p.inst _ σ) = some key) : property (p.inst _ σ) := by
  apply fire.inductEarlier (fun now rr ρ => i < now → now ≤ j → ∀ p ∈ rr.premises, p.name = name →
    p.persistent = false → field states (p.inst _ ρ) = some key → property (p.inst _ ρ)) _ lower upper p hp hn lin selected
  intro now rr ρ here earlier lt le a ha named linear hitA
  obtain ⟨ep,mem,τ,u,before,prev,same,gap⟩ := here.lastTrackedOrigin states events key clean balanced touches a ha linear hitA
  rw [named] at mem
  rw [← same] at hitA ⊢
  by_cases old : u < i
  · exact False.elim (gap seen marked old lt)
  by_cases start : u = i
  · subst u
    exact base ep mem prev hitA
  · have iu : i < u := by grind
    have uj := Std.lt_of_lt_of_le before le
    exact step ep mem prev iu uj hitA (earlier prev before iu (Std.le_of_lt uj))

end Tamarin.Semantics
