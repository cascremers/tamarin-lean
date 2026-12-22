import TamarinShared.ProtocolProofs.FiringOrigin

namespace Tamarin.Semantics

variable {F P : Type} [PubConst P] {T : Theory} {tr : Trace F P T.sig.equations}

/-- Trace times of firings are positive natural indices. Induction over these
indices allows a rule to invoke the invariant at any strict predecessor. -/
theorem FiringAt.inductEarlier
    (motive : Rat → Rule → GSubst F P → Prop)
    (step : ∀ {t r σ}, FiringAt T tr t r σ →
      (∀ {u s τ}, FiringAt T tr u s τ → u < t → motive u s τ) → motive t r σ)
    {t r σ} (fire : FiringAt T tr t r σ) : motive t r σ := by
  have indexed {u s τ} (h : FiringAt T tr u s τ) : ∃ k : Nat, u = (k : Rat) := by
    obtain ⟨_,_,_,_,k,_,eq,_⟩ := h
    exact ⟨k+1,eq⟩
  have inductionAt (k : Nat) : ∀ {s τ}, FiringAt T tr (k : Rat) s τ → motive (k : Rat) s τ := by
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro s τ h
      apply step h
      intro u rr ρ prior earlier
      obtain ⟨j,rfl⟩ := indexed prior
      exact ih j (by exact_mod_cast earlier) prior
  obtain ⟨k,rfl⟩ := indexed fire
  exact inductionAt k fire

private theorem producer_mem {name : String} {ep} (he : ep ∈ T.producers name) :
    ep.1 ∈ T.protocolAndDeductionRules ++ [freshRule] ∧ ep.2 ∈ ep.1.conclusions := by
  obtain ⟨r, hr, hp⟩ := List.mem_flatMap.mp he
  obtain ⟨p,member,rfl⟩ := List.mem_map.mp hp
  exact ⟨hr, (List.mem_filter.mp member).1⟩

/-- Every premise was produced earlier at a time satisfying the given
invariant. The induction step sees all premises of the actual firing and can
combine facts that share a rule substitution or a trace index. -/
theorem FiringAt.premise_invariant
    (property : Rat → GFact F P T.sig.equations → Prop)
    (preserve : ∀ {t r σ}, FiringAt T tr t r σ → r ∈ T.protocolAndDeductionRules ++ [freshRule] →
      (∀ p ∈ r.premises, ∃ u, u < t ∧ property u (p.inst _ σ)) →
      ∀ c ∈ r.conclusions, property t (c.inst _ σ))
    {t r σ} (fire : FiringAt T tr t r σ) (p : Fact TheoryTerm) (hp : p ∈ r.premises) :
    ∃ u, u < t ∧ property u (p.inst _ σ) := by
  apply fire.inductEarlier (fun t r σ => ∀ p ∈ r.premises, ∃ u, u < t ∧ property u (p.inst _ σ)) _ p hp
  intro t r σ here ih p hp
  obtain ⟨ep, he, τ, u, lt, prev, eq⟩ := here.origin p hp
  obtain ⟨hr, hc⟩ := producer_mem he
  exact ⟨u, lt, eq ▸ preserve prev hr (ih prev lt) ep.2 hc⟩

/-- Induction restricted to selected protocol state facts. Each local proof
can inspect the exact conclusion pattern responsible for the predecessor. -/
theorem FiringAt.tracked_premise (names : List String)
    (property : Rat → GFact F P T.sig.equations → Prop)
    (preserve : ∀ name ∈ names, ∀ ep ∈ T.producers name, ∀ {t σ}, FiringAt T tr t ep.1 σ →
      (∀ p ∈ ep.1.premises, p.name ∈ names → ∃ u, u < t ∧ property u (p.inst _ σ)) →
      property t (ep.2.inst _ σ))
    {t r σ} (fire : FiringAt T tr t r σ) (p : Fact TheoryTerm) (hp : p ∈ r.premises)
    (tracked : p.name ∈ names) : ∃ u, u < t ∧ property u (p.inst _ σ) := by
  apply fire.inductEarlier (fun t r σ => ∀ p ∈ r.premises, p.name ∈ names →
    ∃ u, u < t ∧ property u (p.inst _ σ)) _ p hp tracked
  intro t r σ here ih p hp tracked
  obtain ⟨ep, he, τ, u, lt, prev, eq⟩ := here.origin p hp
  exact ⟨u,lt,eq ▸ preserve p.name tracked ep he prev (ih prev lt)⟩

end Tamarin.Semantics
