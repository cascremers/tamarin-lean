import Tamarin.Proofs.Restrictions

namespace Tamarin.Semantics

variable {FreshValue PublicConstant : Type} [PubConst PublicConstant]

private theorem followsSteps_of_subset {sig : Signature} {small large : List Rule}
    {E : List Equation} (rules : small ⊆ large) {s : State FreshValue PublicConstant E}
    {seq : StepSequence FreshValue PublicConstant E} :
    followsSteps sig small s seq → followsSteps sig large s seq := by
  induction seq generalizing s with
  | nil => exact id
  | cons step tail ih =>
    obtain ⟨g, next⟩ := step
    rintro ⟨⟨⟨rule, member, instanceOf⟩, update⟩, rest⟩
    refine ⟨⟨⟨rule, ?_, instanceOf⟩, update⟩, ih rest⟩
    rcases List.mem_append.mp member with protocol | fresh
    · exact List.mem_append_left _ (rules protocol)
    · exact List.mem_append_right _ fresh

/-- An all-traces property carries to a model with fewer protocol rules and more
restrictions when both models use the same signature and deduction rules. -/
theorem Holds.of_rule_subset {source target : Theory} {L : Lemma}
    (proof : Holds FreshValue PublicConstant source L)
    (signature : target.sig = source.sig) (protocol : target.rules ⊆ source.rules)
    (restrictions : source.restrictions ⊆ target.restrictions)
    (universal : L.traceQuantifier = .allTraces) : Holds FreshValue PublicConstant target L := by
  obtain ⟨sig, rules, rs, ls⟩ := source
  obtain ⟨sig', rules', rs', ls'⟩ := target
  simp only at signature protocol restrictions
  subst sig'
  simp only [Holds, universal, Theory.IsAdmissibleTrace, Theory.Admits, Theory.protocolAndDeductionRules] at proof ⊢
  rintro tr ⟨⟨ex, ⟨empty, steps, fresh⟩, trace⟩, admits⟩
  apply proof tr
  refine ⟨⟨ex, ⟨empty, followsSteps_of_subset ?_ steps, fresh⟩, trace⟩,
    fun f hf => admits f (restrictions hf)⟩
  intro r hr
  rcases List.mem_append.mp hr with hr | hr
  · exact List.mem_append_left _ (protocol hr)
  · exact List.mem_append_right _ hr

end Tamarin.Semantics
