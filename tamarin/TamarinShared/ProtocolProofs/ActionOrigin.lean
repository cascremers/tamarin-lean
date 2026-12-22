import Tamarin.Semantics.Lemmas
import Tamarin.Semantics.Restrictions

/-! Recover the source action and its sort-respecting substitution from an occurrence
in a semantic trace. Filtering by fact name keeps case splits local to its emitters. -/

namespace Tamarin.Semantics

def Theory.actionPatterns (T : Theory) (name : String) : List (Fact TheoryTerm) :=
  ((T.protocolAndDeductionRules ++ [freshRule]).flatMap Rule.actions).filter (·.name == name)

theorem followsSteps_instance {F P : Type} [PubConst P] {E : List Equation}
    {sig : Signature} {R : List Rule} {s : State F P E} {gs : StepSequence F P E}
    (valid : followsSteps sig R s gs) {k : Nat} (hk : k < gs.length) :
    IsGroundInstance sig (R ++ [freshRule]) gs[k].1 := by
  induction gs generalizing s k with
  | nil => simp at hk
  | cons step gs ih =>
    obtain ⟨g, next⟩ := step
    cases k with
    | zero => exact valid.1.1
    | succ k => exact ih valid.2 (by simpa using hk)

/-- Pair each possible pattern for an action with all actions of the same rule. -/
def Theory.actionFrames (T : Theory) (name : String) :
    List (Fact TheoryTerm × List (Fact TheoryTerm)) :=
  (T.protocolAndDeductionRules ++ [freshRule]).flatMap fun r =>
    (r.actions.filter (·.name == name)).map fun p => (p, r.actions)

theorem Theory.action_frame {T : Theory} {F P : Type} [PubConst P]
    {tr : Trace F P T.sig.equations} (valid : IsTrace T.sig T.protocolAndDeductionRules tr)
    {f : GFact F P T.sig.equations} {t : Rat} (occ : tr.actionOccursAt f t) :
    ∃ frame ∈ T.actionFrames f.name, ∃ θ : GSubst F P, θ.RespectsSorts T.sig ∧
      frame.1.inst T.sig.equations θ = f ∧
      ∀ p ∈ frame.2, tr.actionOccursAt (p.inst T.sig.equations θ) t := by
  obtain ⟨ex, ⟨_, chain, _⟩, rfl⟩ := valid
  obtain ⟨k, rfl, ⟨hk, hlen⟩, hf⟩ := occ
  have bound : k ≤ ex.seq.length := by simpa [Execution.trace, traceOf_length] using hlen
  have act := (traceOf_at ex.seq hk bound f).mp hf
  obtain ⟨r, hr, θ, sorted, he⟩ := followsSteps_instance chain (k := k - 1) (by omega)
  rw [he] at act
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp act
  refine ⟨(p, r.actions), List.mem_flatMap.mpr ⟨r, hr, List.mem_map.mpr ⟨p,
    List.mem_filter.mpr ⟨hp, by simp [Fact.inst]⟩, rfl⟩⟩, θ, sorted, rfl, ?_⟩
  intro q hq
  refine ⟨k, rfl, ⟨hk, hlen⟩, (traceOf_at ex.seq hk bound _).mpr ?_⟩
  rw [he]
  exact List.mem_map_of_mem hq

theorem Theory.action_origin {T : Theory} {F P : Type} [PubConst P]
    {tr : Trace F P T.sig.equations} (valid : IsTrace T.sig T.protocolAndDeductionRules tr)
    {f : GFact F P T.sig.equations} {t : Rat} (occ : tr.actionOccursAt f t) :
    ∃ a ∈ T.actionPatterns f.name, ∃ θ : GSubst F P,
      θ.RespectsSorts T.sig ∧ a.inst T.sig.equations θ = f := by
  obtain ⟨ex, ⟨_, chain, _⟩, rfl⟩ := valid
  obtain ⟨k, rfl, ⟨hk, hlen⟩, hf⟩ := occ
  change k ≤ (traceOf ex.seq).length at hlen
  rw [traceOf_length] at hlen
  have act := (traceOf_at ex.seq hk hlen f).mp hf
  obtain ⟨r, hr, θ, sorted, he⟩ := followsSteps_instance chain (k := k-1) (by omega)
  rw [he] at act
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp act
  exact ⟨a, List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨r, hr, ha⟩, by simp [Fact.inst]⟩,
    θ, sorted, rfl⟩

end Tamarin.Semantics
