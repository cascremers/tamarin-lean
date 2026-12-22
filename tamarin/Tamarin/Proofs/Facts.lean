import Tamarin.Proofs.Reachable

/-! # Where the facts of a state come from

General consequences of induction over executions (`Reachable.lean`), about any set of rules:

* the state is what the steps produced minus what they consumed (`Reachable.conservation`);
* a fact of the state, and a premise of a step, is a conclusion of an earlier step
  (`Reachable.produced_of_mem`, `Reachable.premise_produced`): the source of a premise, which
  Tamarin's constraint solving looks for;
* a linear fact that is produced at most once is consumed by at most one step
  (`Reachable.consumer_unique`), and one fact is produced at most as often as another if every
  step that concludes the first consumes the second (`Reachable.produced_le_produced`);
* each fact `Fr(n)` is produced at most once, if the rules leave `Fr` to the Fresh rule
  (`Reachable.produced_fresh_le_one`), so at most one step consumes it
  (`Reachable.fresh_consumer_unique`): the uniqueness of fresh values, (E3), in the form that
  proofs use.
-/

namespace Tamarin.Semantics

/-! ## Sums of counts -/

namespace Multiset

variable {α : Type}

/-- An element that is not in the list does not occur in its multiset. -/
theorem ofList_eq_zero {l : List α} {a : α} (h : a ∉ l) : ofList l a = 0 := by
  classical
  simp [ofList, List.count_eq_zero.mpr h]

/-- An element of the list occurs in its multiset. -/
theorem ofList_pos {l : List α} {a : α} : 0 < ofList l a ↔ a ∈ l := toSet_ofList

/-- The multiset of a list with one element. -/
theorem ofList_singleton (a b : α) : ofList [a] b = (open Classical in if a = b then 1 else 0) := by
  classical
  simp only [ofList, List.count_singleton, beq_iff_eq]

end Multiset

private theorem le_sum_of_getElem? : ∀ {l : List Nat} {i a : Nat}, l[i]? = some a → a ≤ l.sum
  | [], i, a, h => by simp at h
  | x :: l, 0, a, h => by simp at h; simp [h]
  | x :: l, i + 1, a, h => by
    have := le_sum_of_getElem? (l := l) (i := i) (by simpa using h)
    simp; omega

private theorem eq_of_sum_le_one : ∀ {l : List Nat} {i j a b : Nat}, l.sum ≤ 1 →
    l[i]? = some a → l[j]? = some b → 0 < a → 0 < b → i = j
  | [], i, j, a, b, _, h, _, _, _ => by simp at h
  | x :: l, 0, 0, _, _, _, _, _, _, _ => rfl
  | x :: l, 0, j + 1, a, b, hs, hi, hj, ha, hb => by
    have := le_sum_of_getElem? (l := l) (i := j) (by simpa using hj)
    simp at hi hs; omega
  | x :: l, i + 1, 0, a, b, hs, hi, hj, ha, hb => by
    have := le_sum_of_getElem? (l := l) (i := i) (by simpa using hi)
    simp at hj hs; omega
  | x :: l, i + 1, j + 1, a, b, hs, hi, hj, ha, hb => by
    have : l.sum ≤ 1 := by simp at hs; omega
    have := eq_of_sum_le_one this (by simpa using hi) (by simpa using hj) ha hb
    omega

private theorem sum_pos_iff : ∀ {l : List Nat}, 0 < l.sum ↔ ∃ i a : Nat, l[i]? = some a ∧ 0 < a
  | [] => by simp
  | x :: l => by
    constructor
    · intro h
      rcases Nat.eq_zero_or_pos x with hx | hx
      · have : 0 < l.sum := by simp at h; omega
        obtain ⟨i, a, hi, ha⟩ := sum_pos_iff.mp this
        exact ⟨i + 1, a, by simpa using hi, ha⟩
      · exact ⟨0, x, rfl, hx⟩
    · rintro ⟨i, a, hi, ha⟩
      have := le_sum_of_getElem? hi
      omega

section Facts

variable {FreshValue PublicConstant : Type} {E : List Equation}

/-! ## What a step sequence produces and consumes -/

/-- The multiset of the conclusions of all steps: how often the steps of `seq` produced each
fact. -/
noncomputable def produced (seq : StepSequence FreshValue PublicConstant E) : State FreshValue PublicConstant E :=
  fun f => (seq.map (fun p => Multiset.ofList p.1.conclusions f)).sum

/-- The multiset of the linear premises of all steps: how often the steps of `seq` consumed
each fact. A persistent premise consumes nothing. -/
noncomputable def consumed (seq : StepSequence FreshValue PublicConstant E) : State FreshValue PublicConstant E :=
  fun f => (seq.map (fun p => lfacts p.1.premises f)).sum

@[simp] theorem produced_nil (f : GFact FreshValue PublicConstant E) : produced [] f = 0 := rfl

@[simp] theorem consumed_nil (f : GFact FreshValue PublicConstant E) : consumed [] f = 0 := rfl

theorem produced_append (a b : StepSequence FreshValue PublicConstant E) (f : GFact FreshValue PublicConstant E) :
    produced (a ++ b) f = produced a f + produced b f := by
  simp [produced, List.sum_append]

theorem consumed_append (a b : StepSequence FreshValue PublicConstant E) (f : GFact FreshValue PublicConstant E) :
    consumed (a ++ b) f = consumed a f + consumed b f := by
  simp [consumed, List.sum_append]

@[simp] theorem produced_singleton (g : GroundRuleInstance FreshValue PublicConstant E)
    (S : State FreshValue PublicConstant E) (f : GFact FreshValue PublicConstant E) :
    produced [(g, S)] f = Multiset.ofList g.conclusions f := by
  simp [produced]

@[simp] theorem consumed_singleton (g : GroundRuleInstance FreshValue PublicConstant E)
    (S : State FreshValue PublicConstant E) (f : GFact FreshValue PublicConstant E) :
    consumed [(g, S)] f = lfacts g.premises f := by
  simp [consumed]

/-- A linear premise of a rule instance is among the facts that it consumes. -/
theorem lfacts_pos {l : List (GFact FreshValue PublicConstant E)} {f : GFact FreshValue PublicConstant E} :
    0 < lfacts l f ↔ f ∈ l ∧ f.persistent = false := by
  simp [lfacts, Multiset.ofList_pos]

/-- A fact was produced iff it is a conclusion of some step. -/
theorem produced_pos_iff {seq : StepSequence FreshValue PublicConstant E} {f : GFact FreshValue PublicConstant E} :
    0 < produced seq f ↔ ∃ (k : Nat) (g : GroundRuleInstance FreshValue PublicConstant E) (S' : State FreshValue PublicConstant E), seq[k]? = some (g, S') ∧ f ∈ g.conclusions := by
  simp only [produced, sum_pos_iff, List.getElem?_map]
  constructor
  · rintro ⟨i, a, hi, ha⟩
    cases h : seq[i]? with
    | none => simp [h] at hi
    | some p =>
      simp only [h, Option.map_some, Option.some.injEq] at hi
      exact ⟨i, p.1, p.2, h, Multiset.ofList_pos.mp (hi ▸ ha)⟩
  · rintro ⟨k, g, S', hk, hf⟩
    exact ⟨k, _, by simp [hk], Multiset.ofList_pos.mpr hf⟩

/-- A fact was consumed iff it is a linear premise of some step. -/
theorem consumed_pos_iff {seq : StepSequence FreshValue PublicConstant E} {f : GFact FreshValue PublicConstant E} :
    0 < consumed seq f ↔ ∃ (k : Nat) (g : GroundRuleInstance FreshValue PublicConstant E) (S' : State FreshValue PublicConstant E), seq[k]? = some (g, S') ∧ f ∈ g.premises ∧ f.persistent = false := by
  simp only [consumed, sum_pos_iff, List.getElem?_map]
  constructor
  · rintro ⟨i, a, hi, ha⟩
    cases h : seq[i]? with
    | none => simp [h] at hi
    | some p =>
      simp only [h, Option.map_some, Option.some.injEq] at hi
      exact ⟨i, p.1, p.2, h, lfacts_pos.mp (hi ▸ ha)⟩
  · rintro ⟨k, g, S', hk, hf⟩
    exact ⟨k, _, by simp [hk], lfacts_pos.mpr hf⟩

/-- One fact is produced at most as often as another is consumed, if each step concludes the
first at most as often as it consumes the second. -/
theorem produced_le_consumed {seq : StepSequence FreshValue PublicConstant E}
    {f h : GFact FreshValue PublicConstant E}
    (hall : ∀ p ∈ seq, Multiset.ofList p.1.conclusions f ≤ lfacts p.1.premises h) :
    produced seq f ≤ consumed seq h := by
  induction seq with
  | nil => simp
  | cons p rest ih =>
    have h1 := hall p (by simp)
    have h2 := ih (fun q hq => hall q (by simp [hq]))
    simp only [produced, consumed, List.map_cons, List.sum_cons] at h2 ⊢
    omega

/-- If the fact `f` is consumed at most once, at most one step has it as a linear premise. -/
theorem eq_of_consumed_le_one {seq : StepSequence FreshValue PublicConstant E} {f : GFact FreshValue PublicConstant E}
    (hc : consumed seq f ≤ 1) (hlin : f.persistent = false) {i j : Nat}
    {g g' : GroundRuleInstance FreshValue PublicConstant E} {S₁ S₂ : State FreshValue PublicConstant E}
    (hi : seq[i]? = some (g, S₁)) (hj : seq[j]? = some (g', S₂))
    (hfi : f ∈ g.premises) (hfj : f ∈ g'.premises) : i = j := by
  unfold consumed at hc
  exact eq_of_sum_le_one hc (by simp [hi]) (by simp [hj])
    (lfacts_pos.mpr ⟨hfi, hlin⟩) (lfacts_pos.mpr ⟨hfj, hlin⟩)

variable [PubConst PublicConstant] {sig : Signature} {R : List Rule}

/-! ## Steps -/

/-- A step needs each of its premises in the state, whether linear or persistent. -/
theorem Steps.premise_mem {S S' : State FreshValue PublicConstant E} {g : GroundRuleInstance FreshValue PublicConstant E}
    (h : Steps sig R S g S') {f : GFact FreshValue PublicConstant E} (hf : f ∈ g.premises) : S.toSet f := by
  cases hp : f.persistent with
  | false =>
    have h1 := h.2.2.1 f
    have h2 := lfacts_pos.mpr ⟨hf, hp⟩
    exact Nat.lt_of_lt_of_le h2 h1
  | true =>
    exact h.2.2.2 f (by simp [pfacts, Multiset.toSet_ofList, hf, hp])

/-- After a step, the state has each of its conclusions. -/
theorem Steps.conclusion_mem {S S' : State FreshValue PublicConstant E} {g : GroundRuleInstance FreshValue PublicConstant E}
    (h : Steps sig R S g S') {f : GFact FreshValue PublicConstant E} (hf : f ∈ g.conclusions) : S'.toSet f := by
  have := Multiset.ofList_pos.mpr hf
  rw [h.2.1]
  simp only [Multiset.toSet, Multiset.union]
  omega

/-- A persistent fact of the state stays in the state. -/
theorem Steps.persistent_mem {S S' : State FreshValue PublicConstant E} {g : GroundRuleInstance FreshValue PublicConstant E}
    (h : Steps sig R S g S') {f : GFact FreshValue PublicConstant E} (hp : f.persistent = true)
    (hf : S.toSet f) : S'.toSet f := by
  have : lfacts g.premises f = 0 := Multiset.ofList_eq_zero (by simp [hp])
  rw [h.2.1]
  simp only [Multiset.toSet, Multiset.union, Multiset.diff, this] at hf ⊢
  omega

/-! ## Conservation -/

/-- **Conservation of facts.** In a reachable state, the number of occurrences of a fact is
the number of times the steps produced it minus the number of times they consumed it. -/
theorem Reachable.conservation {seq : StepSequence FreshValue PublicConstant E} {S : State FreshValue PublicConstant E}
    (h : Reachable sig R seq S) (f : GFact FreshValue PublicConstant E) :
    S f + consumed seq f = produced seq f := by
  induction h with
  | empty => rfl
  | @step seq S g S' _ hs _ ih =>
    have h1 := hs.2.2.1 f
    rw [hs.2.1, produced_append, consumed_append, produced_singleton, consumed_singleton]
    simp only [Multiset.union, Multiset.diff]
    omega

/-- The steps consume a fact at most as often as they produce it. -/
theorem Reachable.consumed_le_produced {seq : StepSequence FreshValue PublicConstant E}
    {S : State FreshValue PublicConstant E} (h : Reachable sig R seq S) (f : GFact FreshValue PublicConstant E) :
    consumed seq f ≤ produced seq f := by
  have := h.conservation f; omega

/-- A fact of a reachable state is a conclusion of some step. -/
theorem Reachable.produced_of_mem {seq : StepSequence FreshValue PublicConstant E}
    {S : State FreshValue PublicConstant E} (h : Reachable sig R seq S) {f : GFact FreshValue PublicConstant E}
    (hf : S.toSet f) : ∃ (k : Nat) (g : GroundRuleInstance FreshValue PublicConstant E) (S' : State FreshValue PublicConstant E), seq[k]? = some (g, S') ∧ f ∈ g.conclusions := by
  have := h.conservation f
  exact produced_pos_iff.mp (by simp only [Multiset.toSet] at hf; omega)

/-- **The source of a premise.** Each premise of a step, linear or persistent, is a conclusion
of an earlier step. -/
theorem Reachable.premise_produced {seq : StepSequence FreshValue PublicConstant E}
    {S : State FreshValue PublicConstant E} (h : Reachable sig R seq S) {k : Nat}
    {g : GroundRuleInstance FreshValue PublicConstant E} {S' : State FreshValue PublicConstant E}
    (hk : seq[k]? = some (g, S')) {f : GFact FreshValue PublicConstant E} (hf : f ∈ g.premises) :
    ∃ (j : Nat) (g' : GroundRuleInstance FreshValue PublicConstant E) (S'' : State FreshValue PublicConstant E), j < k ∧ seq[j]? = some (g', S'') ∧ f ∈ g'.conclusions := by
  obtain ⟨hr, hs, _⟩ := h.step_at hk
  obtain ⟨j, g', S'', hj, hc⟩ := hr.produced_of_mem (hs.premise_mem hf)
  rw [List.getElem?_take] at hj
  by_cases hlt : j < k
  · exact ⟨j, g', S'', hlt, by simpa [hlt] using hj, hc⟩
  · simp [hlt] at hj

/-- **A linear fact that is produced at most once is consumed by at most one step.** -/
theorem Reachable.consumer_unique {seq : StepSequence FreshValue PublicConstant E}
    {S : State FreshValue PublicConstant E} (h : Reachable sig R seq S) {f : GFact FreshValue PublicConstant E}
    (hp : produced seq f ≤ 1) (hlin : f.persistent = false) {i j : Nat}
    {g g' : GroundRuleInstance FreshValue PublicConstant E} {S₁ S₂ : State FreshValue PublicConstant E}
    (hi : seq[i]? = some (g, S₁)) (hj : seq[j]? = some (g', S₂))
    (hfi : f ∈ g.premises) (hfj : f ∈ g'.premises) : i = j :=
  eq_of_consumed_le_one (Nat.le_trans (h.consumed_le_produced f) hp) hlin hi hj hfi hfj

/-- The fact `f` is produced at most as often as the fact `h`, if every step concludes `f` at
most as often as it consumes `h`: each `f` is paid for by an `h`. -/
theorem Reachable.produced_le_produced {seq : StepSequence FreshValue PublicConstant E}
    {S : State FreshValue PublicConstant E} (hr : Reachable sig R seq S) {f h : GFact FreshValue PublicConstant E}
    (hall : ∀ (S₀ S₁ : State FreshValue PublicConstant E) (g : GroundRuleInstance FreshValue PublicConstant E),
      Steps sig R S₀ g S₁ → Multiset.ofList g.conclusions f ≤ lfacts g.premises h) :
    produced seq f ≤ produced seq h :=
  Nat.le_trans
    (produced_le_consumed fun p hp => by
      obtain ⟨S₀, hs⟩ := hr.steps_of_mem hp
      exact hall _ _ _ hs)
    (hr.consumed_le_produced h)

/-! ## Invariants of the facts of a state -/

/-- **Induction for a property of the facts of the state.** A property `Q` of a fact, which
may depend on the steps so far and which further steps do not destroy, holds of every fact of a
reachable state if every step establishes it for its conclusions. The step case may use that it
holds of the facts of the state before, in particular of the premises of the step
(`Steps.premise_mem`). -/
theorem Reachable.fact_invariant
    {Q : StepSequence FreshValue PublicConstant E → GFact FreshValue PublicConstant E → Prop}
    (mono : ∀ seq x f, Q seq f → Q (seq ++ [x]) f)
    (step : ∀ {seq S g S'}, Reachable sig R seq S → (∀ f, S.toSet f → Q seq f) → Steps sig R S g S' →
      (∀ n, g = freshInst n → ¬ FreshOf seq n) → ∀ f ∈ g.conclusions, Q (seq ++ [(g, S')]) f)
    {seq : StepSequence FreshValue PublicConstant E} {S : State FreshValue PublicConstant E}
    (h : Reachable sig R seq S) : ∀ f, S.toSet f → Q seq f := by
  induction h with
  | empty => intro f hf; exact (Multiset.not_toSet_empty f hf).elim
  | @step seq S g S' hr hs hfr ih =>
    intro f hf
    by_cases hc : f ∈ g.conclusions
    · exact step hr ih hs hfr f hc
    · refine mono _ _ _ (ih f ?_)
      rw [hs.2.1] at hf
      simp only [Multiset.toSet, Multiset.union, Multiset.diff, Multiset.ofList_eq_zero hc] at hf ⊢
      omega

/-! ## Fresh values -/

/-- The ground fact `Fr(n)`. -/
abbrev frFact (n : MsgE FreshValue PublicConstant E) : GFact FreshValue PublicConstant E := ⟨"Fr", false, [n]⟩

/-- An instance of a rule of `A ++ B` is an instance of a rule of `A` or of `B`. -/
theorem isGroundInstance_append {A B : List Rule} {g : GroundRuleInstance FreshValue PublicConstant E} :
    IsGroundInstance sig (A ++ B) g ↔ IsGroundInstance sig A g ∨ IsGroundInstance sig B g := by
  simp only [IsGroundInstance, List.mem_append]
  constructor
  · rintro ⟨ru, h | h, rest⟩
    · exact .inl ⟨ru, h, rest⟩
    · exact .inr ⟨ru, h, rest⟩
  · rintro (⟨ru, h, rest⟩ | ⟨ru, h, rest⟩)
    · exact ⟨ru, .inl h, rest⟩
    · exact ⟨ru, .inr h, rest⟩

/-- No rule has an instance if there are no rules. -/
theorem isGroundInstance_nil {g : GroundRuleInstance FreshValue PublicConstant E} : ¬ IsGroundInstance sig [] g := by
  simp [IsGroundInstance]

/-- An instance of a rule of `ru :: R` is an instance of `ru` or of a rule of `R`: the case
distinction over the rules of a theory. -/
theorem isGroundInstance_cons {ru : Rule} {A : List Rule} {g : GroundRuleInstance FreshValue PublicConstant E} :
    IsGroundInstance sig (ru :: A) g ↔
      (∃ θ : GSubst FreshValue PublicConstant, θ.RespectsSorts sig ∧ g = ru.inst E θ) ∨ IsGroundInstance sig A g := by
  simp [IsGroundInstance]

/-- The instances of the Fresh rule are the instances `[ ]--[ ]->[ Fr(n) ]` of (E3), for the
fresh values `n`. -/
theorem isGroundInstance_freshRule {g : GroundRuleInstance FreshValue PublicConstant E} :
    IsGroundInstance sig [freshRule] g → ∃ k : FreshValue, g = freshInst (Msg.cls E (Term.fresh k : Msg FreshValue PublicConstant)) := by
  rintro ⟨ru, hru, θ, hθ, rfl⟩
  obtain rfl := List.mem_singleton.mp hru
  obtain ⟨k, hk⟩ := hθ ⟨"x", .fresh⟩
  exact ⟨k, by simp [freshInst, freshRule, Rule.inst, Fact.inst, Term.inst_var, hk]⟩

/-- A step is an instance of a rule of `R`, or the instance of the Fresh rule for a fresh
value. -/
theorem Steps.cases {S S' : State FreshValue PublicConstant E} {g : GroundRuleInstance FreshValue PublicConstant E}
    (h : Steps sig R S g S') :
    IsGroundInstance sig R g ∨ ∃ k : FreshValue, g = freshInst (Msg.cls E (Term.fresh k : Msg FreshValue PublicConstant)) :=
  (isGroundInstance_append.mp h.1).imp id isGroundInstance_freshRule

/-- The conclusions of an instance of a rule have the names of the rule's conclusions. -/
theorem isGroundInstance_conclusion_name {g : GroundRuleInstance FreshValue PublicConstant E} (hg : IsGroundInstance sig R g)
    {c : GFact FreshValue PublicConstant E} (hc : c ∈ g.conclusions) :
    ∃ ru ∈ R, ∃ c' ∈ ru.conclusions, c.name = c'.name ∧ c.persistent = c'.persistent := by
  obtain ⟨ru, hru, θ, _, rfl⟩ := hg
  obtain ⟨c', hc', rfl⟩ := List.mem_map.mp hc
  exact ⟨ru, hru, c', hc', rfl, rfl⟩

/-- `R` leaves the fact `Fr` to the Fresh rule: no rule of `R` has a conclusion named `Fr`.
The semantics assumes this of a theory and does not enforce it (`FactsAndRules.lean`); the
uniqueness of fresh values needs it. For the rules of a concrete theory, `by decide` proves
it. -/
def NoFreshConclusion (R : List Rule) : Prop :=
  ∀ ru ∈ R, ∀ c ∈ ru.conclusions, c.name ≠ "Fr"

instance (R : List Rule) : Decidable (NoFreshConclusion R) := by
  unfold NoFreshConclusion; infer_instance

/-- If `R` leaves `Fr` to the Fresh rule, a step that concludes `Fr(n)` is the instance
`[ ]--[ ]->[ Fr(n) ]` of the Fresh rule. -/
theorem Steps.eq_freshInst (hR : NoFreshConclusion R) {S S' : State FreshValue PublicConstant E}
    {g : GroundRuleInstance FreshValue PublicConstant E} (h : Steps sig R S g S')
    {n : MsgE FreshValue PublicConstant E} (hc : frFact n ∈ g.conclusions) : g = freshInst n := by
  rcases h.cases with hg | ⟨k, rfl⟩
  · obtain ⟨ru, hru, c', hc', hn, _⟩ := isGroundInstance_conclusion_name hg hc
    exact (hR ru hru c' hc' hn.symm).elim
  · simp only [freshInst, List.mem_singleton, Fact.mk.injEq, List.cons.injEq, and_true, true_and] at hc
    rw [hc]

/-- **Each fresh value is produced at most once.** If `R` leaves `Fr` to the Fresh rule, the
steps of an execution produce each fact `Fr(n)` at most once. -/
theorem Reachable.produced_fresh_le_one (hR : NoFreshConclusion R)
    {seq : StepSequence FreshValue PublicConstant E} {S : State FreshValue PublicConstant E}
    (h : Reachable sig R seq S) (n : MsgE FreshValue PublicConstant E) :
    produced seq (frFact n) ≤ 1 := by
  induction h with
  | empty => simp
  | @step seq S g S' hr hs hf ih =>
    rw [produced_append, produced_singleton]
    by_cases hc : frFact n ∈ g.conclusions
    · have hg := hs.eq_freshInst hR hc
      have h0 : produced seq (frFact n) = 0 := by
        apply Nat.eq_zero_of_not_pos
        intro hpos
        obtain ⟨k, g', S'', hk, hc'⟩ := produced_pos_iff.mp hpos
        exact hf n hg ⟨k, by simp [hk, (hr.step_at hk).2.1.eq_freshInst hR hc']⟩
      rw [h0, hg, freshInst, Multiset.ofList_singleton]
      simp
    · rw [Multiset.ofList_eq_zero hc]; exact ih

/-- **A fresh value is consumed by at most one step.** If `R` leaves `Fr` to the Fresh rule,
two steps of an execution that both have the premise `Fr(n)` are the same step. -/
theorem Reachable.fresh_consumer_unique (hR : NoFreshConclusion R)
    {seq : StepSequence FreshValue PublicConstant E} {S : State FreshValue PublicConstant E}
    (h : Reachable sig R seq S) {n : MsgE FreshValue PublicConstant E} {i j : Nat}
    {g g' : GroundRuleInstance FreshValue PublicConstant E} {S₁ S₂ : State FreshValue PublicConstant E}
    (hi : seq[i]? = some (g, S₁)) (hj : seq[j]? = some (g', S₂))
    (hfi : frFact n ∈ g.premises) (hfj : frFact n ∈ g'.premises) : i = j :=
  h.consumer_unique (h.produced_fresh_le_one hR n) rfl hi hj hfi hfj

end Facts

end Tamarin.Semantics
