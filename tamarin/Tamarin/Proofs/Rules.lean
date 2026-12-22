import Tamarin.Proofs.Facts

/-! # The steps of a theory, and the actions of its traces

The steps of a theory `T` are instances of its own rules, of the adversary's rules
(`messageDeductionRules`) and of the Fresh rule. This file says which of the three a step is
(`Theory.steps_cases`), what the instances of the adversary's rules look like
(`isGroundInstance_messageDeduction`), and hence that a step with an action, a conclusion or a premise that
is not a built-in fact is an instance of one of the theory's own rules
(`Theory.isGroundInstance_of_action`, `Theory.isGroundInstance_of_conclusion`, `Theory.isGroundInstance_of_premise`). It also
reads the atom `f @ #i` of a formula as a statement about a step (`actionOccursAt_traceOf`).
-/

namespace Tamarin.Semantics

variable {FreshValue PublicConstant : Type} [PubConst PublicConstant] {E : List Equation} {sig : Signature}

/-! ## Actions at timepoints -/

/-- The atom `f @ #i`: the action `f` occurs at the timepoint `q` of the trace of a step
sequence iff `q` is the number `k + 1` of a step (the book counts from 1, lists from 0) and `f`
is an action of that step. -/
theorem actionOccursAt_traceOf {seq : StepSequence FreshValue PublicConstant E}
    {f : GFact FreshValue PublicConstant E} {q : Rat} :
    (traceOf seq).actionOccursAt f q ↔
      ∃ (k : Nat) (g : GroundRuleInstance FreshValue PublicConstant E) (S' : State FreshValue PublicConstant E),
        q = (k : Rat) + 1 ∧ seq[k]? = some (g, S') ∧ f ∈ g.actions := by
  have cast : ∀ k : Nat, (k : Rat) + 1 = ((k + 1 : Nat) : Rat) := fun k => by simp
  simp only [cast]
  constructor
  · rintro ⟨k, rfl, ⟨h1, h2⟩, h3⟩
    rw [traceOf_length] at h2
    rw [traceOf_at seq h1 h2] at h3
    exact ⟨k - 1, (seq[k - 1]'(by omega)).1, (seq[k - 1]'(by omega)).2, by rw [Nat.sub_add_cancel h1],
      List.getElem?_eq_getElem (by omega), h3⟩
  · rintro ⟨k, g, S', rfl, hk, hf⟩
    have hlt : k < seq.length := by
      rcases Nat.lt_or_ge k seq.length with h | h
      · exact h
      · simp [List.getElem?_eq_none h] at hk
    refine ⟨k + 1, rfl, ⟨by omega, by rw [traceOf_length]; omega⟩, ?_⟩
    rw [traceOf_at seq (by omega) (by omega)]
    have : seq[k + 1 - 1]'(by omega) = (g, S') := by
      simpa [List.getElem?_eq_getElem hlt] using hk
    rw [this]; exact hf

/-- Two timepoints that are the numbers of steps are equal iff the steps are the same. -/
theorem stepTime_inj {i j : Nat} : ((i : Rat) + 1 = (j : Rat) + 1) ↔ i = j := by
  have cast : ∀ k : Nat, (k : Rat) + 1 = ((k + 1 : Nat) : Rat) := fun k => by simp
  rw [cast, cast, Rat.natCast_inj]; omega

/-- The order of timepoints that are the numbers of steps is the order of the steps. -/
theorem stepTime_lt {i j : Nat} : ((i : Rat) + 1 < (j : Rat) + 1) ↔ i < j := by
  have cast : ∀ k : Nat, (k : Rat) + 1 = ((k + 1 : Nat) : Rat) := fun k => by simp
  rw [cast, cast, Rat.natCast_lt_natCast]; omega

/-! ## The adversary's rules -/

/-- The facts of the adversary's rules: their conclusions are `!K(…)` and `In(…)`, their
premises `!K(…)`, `Out(…)` and `Fr(…)`, and only the rule that supplies a message has an
action. -/
theorem mem_messageDeductionRules {ru : Rule} (hru : ru ∈ messageDeductionRules sig) :
    (∀ c ∈ ru.conclusions, (c.name = "K" ∧ c.persistent = true) ∨ (c.name = "In" ∧ c.persistent = false)) ∧
    (∀ p ∈ ru.premises, (p.name = "K" ∧ p.persistent = true) ∨
      ((p.name = "Out" ∨ p.name = "Fr") ∧ p.persistent = false)) ∧
    (ru.actions = [] ∨ ru = inRule) := by
  simp only [messageDeductionRules, List.mem_append, List.mem_cons, List.mem_map, List.mem_filter,
    List.not_mem_nil, or_false, destKRules, List.mem_filterMap] at hru
  rcases hru with ((((((rfl | rfl | rfl | rfl) | ⟨f, _, rfl⟩) | ⟨e, _, he⟩) | hu) | ⟨s, _, rfl⟩) | hn)
  · simp [outRule]
  · simp [inRule]
  · simp [freshKRule]
  · simp [pubKRule]
  · simp [appKRule]
  · split at he
    · split at he
      · obtain rfl := Option.some.inj he
        simp [destKRule]
      · cases he
    · cases he
  · split at hu
    · obtain rfl := List.mem_singleton.mp hu
      simp [unionKRule, elemKRule]
    · cases hu
  · simp [elemKRule]
  · split at hn
    · obtain rfl := List.mem_singleton.mp hn
      simp [natKRule]
    · cases hn

/-- **The instances of the adversary's rules.** Their conclusions are `!K(…)` and, for the
rule that supplies a message, `In(…)`; their premises are `!K(…)`, `Out(…)` and `Fr(…)`; and the
only one with an action is the instance `[ !K(m) ]--[ K(m) ]->[ In(m) ]`. So a fact of a theory
with another name is neither produced nor consumed by the adversary. -/
theorem isGroundInstance_messageDeduction {g : GroundRuleInstance FreshValue PublicConstant E}
    (hg : IsGroundInstance sig (messageDeductionRules sig) g) :
    (∀ c ∈ g.conclusions, (c.name = "K" ∧ c.persistent = true) ∨ (c.name = "In" ∧ c.persistent = false)) ∧
    (∀ p ∈ g.premises, (p.name = "K" ∧ p.persistent = true) ∨
      ((p.name = "Out" ∨ p.name = "Fr") ∧ p.persistent = false)) ∧
    (∀ a ∈ g.actions, ∃ m : MsgE FreshValue PublicConstant E,
      a = ⟨"K", false, [m]⟩ ∧ g.premises = [⟨"K", true, [m]⟩] ∧ g.conclusions = [⟨"In", false, [m]⟩]) := by
  obtain ⟨ru, hru, θ, _, rfl⟩ := hg
  obtain ⟨h1, h2, h3⟩ := mem_messageDeductionRules hru
  refine ⟨?_, ?_, ?_⟩
  · intro c hc
    obtain ⟨c', hc', rfl⟩ := List.mem_map.mp hc
    exact h1 c' hc'
  · intro p hp
    obtain ⟨p', hp', rfl⟩ := List.mem_map.mp hp
    exact h2 p' hp'
  · intro a ha
    rcases h3 with h3 | rfl
    · simp [Rule.inst, h3] at ha
    · simp only [Rule.inst, inRule, List.map_cons, List.map_nil, List.mem_singleton] at ha
      exact ⟨_, ha, rfl, rfl⟩

/-- The adversary's rules leave `Fr` to the Fresh rule. -/
theorem noFreshConclusion_messageDeduction (sig : Signature) :
    NoFreshConclusion (messageDeductionRules sig) := by
  intro ru hru c hc hn
  rcases (mem_messageDeductionRules hru).1 c hc with ⟨h, _⟩ | ⟨h, _⟩ <;> simp [hn] at h

/-! ## The steps of a theory -/

/-- A theory leaves `Fr` to the Fresh rule if its own rules do. -/
theorem Theory.noFreshConclusion {T : Theory} (h : NoFreshConclusion T.rules) :
    NoFreshConclusion T.protocolAndDeductionRules := by
  intro ru hru
  rcases List.mem_append.mp hru with h' | h'
  · exact h ru h'
  · exact noFreshConclusion_messageDeduction T.sig ru h'

variable {T : Theory} {S S' : State FreshValue PublicConstant T.sig.equations}
  {g : GroundRuleInstance FreshValue PublicConstant T.sig.equations}

/-- **The steps of a theory.** A step is an instance of one of the theory's rules, an instance
of one of the adversary's rules, or the instance of the Fresh rule for a fresh value. -/
theorem Theory.steps_cases (h : Steps T.sig T.protocolAndDeductionRules S g S') :
    IsGroundInstance T.sig T.rules g ∨ IsGroundInstance T.sig (messageDeductionRules T.sig) g ∨
      ∃ k : FreshValue, g = freshInst (Msg.cls T.sig.equations (Term.fresh k : Msg FreshValue PublicConstant)) := by
  rcases h.cases with h | h
  · exact (isGroundInstance_append.mp h).imp id .inl
  · exact .inr (.inr h)

/-- A step with an action other than the adversary's `K(…)` is an instance of one of the
theory's rules. -/
theorem Theory.isGroundInstance_of_action (h : Steps T.sig T.protocolAndDeductionRules S g S')
    {a : GFact FreshValue PublicConstant T.sig.equations} (ha : a ∈ g.actions) (hK : a.name ≠ "K") :
    IsGroundInstance T.sig T.rules g := by
  rcases Theory.steps_cases h with h | h | ⟨k, rfl⟩
  · exact h
  · obtain ⟨m, rfl, _⟩ := (isGroundInstance_messageDeduction h).2.2 a ha
    exact (hK rfl).elim
  · simp [freshInst] at ha

/-- A step with a conclusion other than `K`, `In` and `Fr` is an instance of one of the
theory's rules. -/
theorem Theory.isGroundInstance_of_conclusion (h : Steps T.sig T.protocolAndDeductionRules S g S')
    {c : GFact FreshValue PublicConstant T.sig.equations} (hc : c ∈ g.conclusions)
    (hK : c.name ≠ "K") (hIn : c.name ≠ "In") (hFr : c.name ≠ "Fr") : IsGroundInstance T.sig T.rules g := by
  rcases Theory.steps_cases h with h | h | ⟨k, rfl⟩
  · exact h
  · rcases (isGroundInstance_messageDeduction h).1 c hc with ⟨h', _⟩ | ⟨h', _⟩
    · exact (hK h').elim
    · exact (hIn h').elim
  · simp only [freshInst, List.mem_singleton] at hc
    exact (hFr (by rw [hc])).elim

/-- A step with a premise other than `K`, `Out` and `Fr` is an instance of one of the theory's
rules. -/
theorem Theory.isGroundInstance_of_premise (h : Steps T.sig T.protocolAndDeductionRules S g S')
    {p : GFact FreshValue PublicConstant T.sig.equations} (hp : p ∈ g.premises)
    (hK : p.name ≠ "K") (hOut : p.name ≠ "Out") (hFr : p.name ≠ "Fr") : IsGroundInstance T.sig T.rules g := by
  rcases Theory.steps_cases h with h | h | ⟨k, rfl⟩
  · exact h
  · rcases (isGroundInstance_messageDeduction h).2.1 p hp with ⟨h', _⟩ | ⟨h' | h', _⟩
    · exact (hK h').elim
    · exact (hOut h').elim
    · exact (hFr h').elim
  · simp [freshInst] at hp

end Tamarin.Semantics
