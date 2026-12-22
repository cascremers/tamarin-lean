import TamarinShared.ProtocolProofs.CausalPredecessor

namespace Tamarin.Semantics

open CausalPredecessor

variable {F P : Type} [PubConst P] {sig : Signature} {rules : List Rule}
  (stateOK actionOK : GFact F P sig.equations → Prop)

private theorem actions_of_chain {seq : StepSequence F P sig.equations} {s : State F P sig.equations}
    (chain : followsSteps sig rules s seq) (initial : ∀ f, s.toSet f → stateOK f)
    (stepOK : ∀ step ∈ seq, IsGroundInstance sig (rules ++ [freshRule]) step.1 →
      (∀ f ∈ step.1.premises, stateOK f) →
      (∀ f ∈ step.1.conclusions, stateOK f) ∧ (∀ f ∈ step.1.actions, actionOK f)) :
    ∀ step ∈ seq, ∀ f ∈ step.1.actions, actionOK f := by
  induction seq generalizing s with
  | nil => simp
  | cons step seq ih =>
    obtain ⟨g, next⟩ := step
    obtain ⟨firing, more⟩ := chain
    have result := stepOK _ (.head _) firing.1 (fun _ hf => initial _ (premise_present firing hf))
    intro current member
    rcases List.mem_cons.mp member with rfl | later
    · exact result.2
    · apply ih more _ (fun x hx => stepOK x (.tail _ hx)) current later
      intro f hf
      exact (state_origin firing hf).elim (initial f) (result.1 f)

/-- A rule may use facts about the actions that it actually contributes to this
trace. This permits invariants indexed by an observed run initializer. -/
theorem Theory.action_invariant {T : Theory} {tr : Trace F P T.sig.equations}
    (valid : IsTrace T.sig T.protocolAndDeductionRules tr)
    (stateOK actionOK : GFact F P T.sig.equations → Prop)
    (preserves : ∀ g, IsGroundInstance T.sig (T.protocolAndDeductionRules ++ [freshRule]) g →
      (∀ a ∈ g.actions, ∃ t, tr.actionOccursAt a t) → (∀ f ∈ g.premises, stateOK f) →
      (∀ f ∈ g.conclusions, stateOK f) ∧ (∀ f ∈ g.actions, actionOK f))
    {f : GFact F P T.sig.equations} {t : Rat} (seen : tr.actionOccursAt f t) : actionOK f := by
  obtain ⟨ex, ⟨empty, chain, _⟩, rfl⟩ := valid
  have inv := actions_of_chain stateOK actionOK chain (by rw [empty]; intro f h; exact (Multiset.not_toSet_empty f h).elim)
    (by
      intro step member inst
      apply preserves _ inst
      intro a ha
      obtain ⟨k, hk, same⟩ := List.getElem_of_mem member
      refine ⟨((k+1 : Nat) : Rat), k+1, rfl, ⟨by omega, ?_⟩, ?_⟩
      · simpa [Execution.trace, traceOf_length] using (show k+1 ≤ ex.seq.length by omega)
      · apply (traceOf_at ex.seq (by omega) (by omega) a).mpr
        simpa [same] using ha)
  obtain ⟨k, rfl, ⟨hk, hkl⟩, hf⟩ := seen
  have bound : k ≤ ex.seq.length := by simpa [Execution.trace, traceOf_length] using hkl
  exact inv _ (List.getElem_mem (l := ex.seq) (n := k-1) (by omega)) f ((traceOf_at ex.seq hk bound f).mp hf)

end Tamarin.Semantics
