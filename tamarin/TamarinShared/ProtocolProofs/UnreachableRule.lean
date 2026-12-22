import TamarinShared.ProtocolProofs.FiringOrigin

namespace Tamarin.Semantics

variable {F P : Type} [PubConst P] {T : Theory} {tr : Trace F P T.sig.equations}

/-- Any occurrence of the action would require its unique emitter to fire. -/
theorem Theory.no_action_of_rule {r : Rule} (valid : IsTrace T.sig T.protocolAndDeductionRules tr)
    {f : GFact F P T.sig.equations} (name : String) (hn : f.name = name)
    (onlyRule : ∀ ep ∈ T.emitters name, ep.1 = r)
    (blocked : ∀ {t σ}, ¬ FiringAt T tr t r σ) {time : Rat} (seen : tr.actionOccursAt f time) : False := by
  obtain ⟨ep, he, σ, fire, _⟩ := T.firing_of_action valid seen
  rw [hn] at he
  have same := onlyRule ep he
  rw [same] at fire
  exact blocked fire

/-- A premise cannot be available if none of its producers can fire. -/
theorem FiringAt.requires_rule {r source : Rule} {t σ} (fire : FiringAt T tr t r σ)
    (p : Fact TheoryTerm) (hp : p ∈ r.premises)
    (onlyRule : ∀ ep ∈ T.producers p.name, ep.1 = source)
    (blocked : ∀ {u τ}, ¬ FiringAt T tr u source τ) : False := by
  obtain ⟨ep, he, τ, u, _, prev, _⟩ := fire.origin p hp
  have same := onlyRule ep he
  rw [same] at prev
  exact blocked prev

end Tamarin.Semantics
