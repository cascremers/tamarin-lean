import TamarinShared.ProtocolProofs.ActionOrigin

/-! Derive a strict trace predecessor from two local rule obligations. A target action
requires a marked premise. A rule producing a marked conclusion must either emit a
source action itself or require another marked premise. -/

namespace Tamarin.Semantics.CausalPredecessor

variable {F P : Type} [PubConst P] {E : List Equation} {sig : Signature} {R : List Rule}

theorem premise_present {s s' : State F P E} {g} (hs : Steps sig R s g s')
    {f} (hf : f ∈ g.premises) : s.toSet f := by
  cases h : f.persistent with
  | false =>
    have hp : (lfacts g.premises).toSet f :=
      Multiset.toSet_ofList.mpr (List.mem_filter.mpr ⟨hf, by simp [h]⟩)
    exact Nat.lt_of_lt_of_le hp (hs.2.2.1 f)
  | true =>
    exact hs.2.2.2 f (Multiset.toSet_ofList.mpr (List.mem_filter.mpr ⟨hf, h⟩))

theorem state_origin {s s' : State F P E} {g} (hs : Steps sig R s g s')
    {f} (hf : s'.toSet f) : s.toSet f ∨ f ∈ g.conclusions := by
  rw [hs.2.1] at hf
  unfold Multiset.toSet Multiset.union Multiset.diff at hf
  rw [← Multiset.toSet_ofList]
  unfold Multiset.toSet
  omega

variable (source marked target : GFact F P E → Prop)

def Has {α : Type _} (p : α → Prop) (xs : List α) := ∃ x ∈ xs, p x

structure Preserves (g : GroundRuleInstance F P E) : Prop where
  targetPremise : Has target g.actions → Has marked g.premises
  marks : Has marked g.conclusions → Has source g.actions ∨ Has marked g.premises

theorem earlierPremise {seq : StepSequence F P E} {state : State F P E}
    (valid : followsSteps sig R state seq)
    (localRules : ∀ g, IsGroundInstance sig (R ++ [freshRule]) g →
      Has marked g.conclusions → Has source g.actions ∨ Has marked g.premises)
    {k : Nat} (hk : k < seq.length) (goal : Has marked seq[k].1.premises) :
    (∃ f, state.toSet f ∧ marked f) ∨
      ∃ (j : Nat) (hj : j < k), Has source seq[j].1.actions := by
  induction seq generalizing state k with
  | nil => simp at hk
  | cons step seq ih =>
    obtain ⟨g, next⟩ := step
    obtain ⟨hv, hrest⟩ := valid
    have laws := localRules g hv.1
    have present : Has marked g.premises → ∃ f, state.toSet f ∧ marked f := by
      rintro ⟨f, hf, hm⟩
      exact ⟨f, premise_present hv hf, hm⟩
    cases k with
    | zero => exact Or.inl (present goal)
    | succ k =>
      have hk' : k < seq.length := by simpa using hk
      rcases ih hrest hk' goal with ⟨f, hf, hm⟩ | ⟨j, hj, hs⟩
      · rcases state_origin hv hf with h | h
        · exact Or.inl ⟨f, h, hm⟩
        · rcases laws ⟨f, h, hm⟩ with hs | hp
          · exact Or.inr ⟨0, Nat.zero_lt_succ _, hs⟩
          · exact Or.inl (present hp)
      · exact Or.inr ⟨j + 1, Nat.succ_lt_succ hj, hs⟩

theorem precedes {tr : Trace F P E} (valid : IsTrace sig R tr)
    (localRules : ∀ g, IsGroundInstance sig (R ++ [freshRule]) g → Preserves source marked target g)
    {q : Rat} {f : GFact F P E} (occ : tr.actionOccursAt f q) (ht : target f) :
    ∃ (p : Rat) (s : GFact F P E), tr.actionOccursAt s p ∧ source s ∧ p < q := by
  obtain ⟨ex, ⟨empty, hv, _⟩, rfl⟩ := valid
  obtain ⟨k, rfl, ⟨hk, hk'⟩, hf⟩ := occ
  change k ≤ (traceOf ex.seq).length at hk'
  rw [traceOf_length] at hk'
  have he := (traceOf_at ex.seq hk hk' f).mp hf
  have rules := localRules _ (followsSteps_instance hv (k := k - 1) (by omega))
  rcases earlierPremise source marked hv (fun g hg => (localRules g hg).marks) (k := k - 1)
      (by omega) (rules.targetPremise ⟨f, he, ht⟩) with
    ⟨f, hf, _⟩ | ⟨j, hj, s, hs, hsrc⟩
  · rw [empty] at hf
    exact (Multiset.not_toSet_empty _ hf).elim
  · have hj' : j + 1 ≤ ex.seq.length := by omega
    refine ⟨(j + 1 : Nat), s, ⟨j+1, rfl, ⟨by omega, ?_⟩, ?_⟩, hsrc, ?_⟩
    · simpa [Execution.trace, traceOf_length] using hj'
    · apply (traceOf_at ex.seq (by omega) hj' s).mpr
      simpa using hs
    · exact_mod_cast (show j + 1 < k by omega)

end Tamarin.Semantics.CausalPredecessor
