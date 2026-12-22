import Tamarin.Semantics.Restrictions
import Tamarin.Semantics.Lemmas

/-! # Induction over executions

`Tamarin/Semantics/` defines an execution as a list of steps that satisfies (E1) to (E3), read
from its first step on (`followsSteps`), with (E3) a condition on the whole list
(`freshValuesUnique`). A proof that a formula holds of all traces needs the other direction: the
executions are generated from the empty one by adding one step at the end. This file states that
as an inductive predicate, `Reachable`, proves that it describes exactly the valid executions
(`Execution.valid_iff_reachable`), and derives what `Holds` means in terms of it
(`holds_allTraces_iff`, `holds_existsTrace_iff`).

Nothing here changes the semantics: the file adds definitions for proofs and theorems about the
definitions of `Tamarin/Semantics/`.

How the pieces of the semantics enter:

* The state and the trace are both functions of the step sequence: the state is the one paired
  with the last step (`stateAfter`), the trace is `traceOf seq`. An invariant is therefore a
  predicate on the step sequence and the state, and it can speak about the trace so far.
* Every step is an instance of a rule of `R` or of the Fresh rule (`Steps`); for a theory, `R`
  is `T.protocolAndDeductionRules`, the theory's rules with the adversary's rules.
* (E3) becomes the side condition of `Reachable.step`: a step that is the instance
  `[ ]--[ ]->[ Fr(n) ]` needs a value `n` that no earlier step generated.
* Restrictions are conditions on the whole trace (`Theory.Admits`) and are not closed under
  prefixes, so they are not part of `Reachable`: `holds_allTraces_iff` gives them as a
  hypothesis about the final trace, next to the reachability of the final state.
-/

namespace Tamarin.Semantics

section Reachable

variable {FreshValue PublicConstant : Type} [PubConst PublicConstant] {E : List Equation}
  {sig : Signature} {R : List Rule}

/-! ## The state after a step sequence -/

/-- The state that a step sequence leads to from `S`: the state paired with its last step, and
`S` itself for the empty sequence. -/
def stateAfter (S : State FreshValue PublicConstant E) (seq : StepSequence FreshValue PublicConstant E) :
    State FreshValue PublicConstant E :=
  (seq.getLast?.map Prod.snd).getD S

omit [PubConst PublicConstant] in
@[simp] theorem stateAfter_nil (S : State FreshValue PublicConstant E) : stateAfter S [] = S := rfl

omit [PubConst PublicConstant] in
@[simp] theorem stateAfter_concat (S : State FreshValue PublicConstant E)
    (seq : StepSequence FreshValue PublicConstant E) (g : GroundRuleInstance FreshValue PublicConstant E)
    (S' : State FreshValue PublicConstant E) : stateAfter S (seq ++ [(g, S')]) = S' := by
  simp [stateAfter]

omit [PubConst PublicConstant] in
theorem stateAfter_cons (S : State FreshValue PublicConstant E)
    (p : GroundRuleInstance FreshValue PublicConstant E × State FreshValue PublicConstant E)
    (seq : StepSequence FreshValue PublicConstant E) : stateAfter S (p :: seq) = stateAfter p.2 seq := by
  cases seq with
  | nil => rfl
  | cons q rest =>
    cases h : (q :: rest).getLast? with
    | none => simp at h
    | some r => simp [stateAfter, List.getLast?_cons_cons, h]

/-! ## Conditions (E2) and (E3), one step at the end -/

/-- (E2) for a sequence with one more step at its end: (E2) for the sequence, and the last
step is a step of `steps(R)` from the state that the sequence leads to. -/
theorem followsSteps_concat :
    ∀ {S : State FreshValue PublicConstant E} {seq : StepSequence FreshValue PublicConstant E}
      {g : GroundRuleInstance FreshValue PublicConstant E} {S' : State FreshValue PublicConstant E},
      followsSteps sig R S (seq ++ [(g, S')]) ↔
        followsSteps sig R S seq ∧ Steps sig R (stateAfter S seq) g S'
  | _, [], _, _ => by simp [followsSteps]
  | S, p :: rest, g, S' => by
    simp only [List.cons_append, followsSteps, stateAfter_cons]
    rw [followsSteps_concat (seq := rest), and_assoc]

omit [PubConst PublicConstant] in
/-- A sequence of one step generates `n` iff that step is the Fresh instance for `n`. -/
theorem FreshOf_singleton {g : GroundRuleInstance FreshValue PublicConstant E}
    {S' : State FreshValue PublicConstant E} {n : MsgE FreshValue PublicConstant E} :
    FreshOf [(g, S')] n ↔ g = freshInst n := by
  constructor
  · rintro ⟨i, hi⟩
    cases i with
    | zero => simpa using hi
    | succ i => simp at hi
  · intro h; exact ⟨0, by simp [h]⟩

/-- (E3) for a sequence with one more step at its end: (E3) for the sequence, and if the last
step is the Fresh instance for `n`, no step of the sequence generates `n`. -/
theorem freshValuesUnique_concat {seq : StepSequence FreshValue PublicConstant E}
    {g : GroundRuleInstance FreshValue PublicConstant E} {S' : State FreshValue PublicConstant E} :
    freshValuesUnique (seq ++ [(g, S')]) ↔
      freshValuesUnique seq ∧ ∀ n, g = freshInst n → ¬ FreshOf seq n := by
  have lt : ∀ {i : Nat} {n : MsgE FreshValue PublicConstant E},
      (seq[i]?.map Prod.fst) = some (freshInst n) → i < seq.length := by
    intro i n h
    rcases Nat.lt_or_ge i seq.length with h' | h'
    · exact h'
    · simp [List.getElem?_eq_none h'] at h
  constructor
  · intro h
    refine ⟨fun i j n hi hj => h i j n ?_ ?_, fun n hg ⟨i, hi⟩ => ?_⟩
    · rwa [List.getElem?_append_left (lt hi)]
    · rwa [List.getElem?_append_left (lt hj)]
    · have := h i seq.length n (by rwa [List.getElem?_append_left (lt hi)]) (by simp [hg])
      have := lt hi
      omega
  · rintro ⟨h1, h2⟩
    refine freshValuesUnique.append h1 ?_ (fun n ha hb => h2 n (FreshOf_singleton.mp hb) ha)
    intro i j n hi hj
    cases i <;> cases j <;> simp_all

/-! ## Reachable states -/

/-- `Reachable sig R seq S`: the step sequence `seq` is an execution of `R` from the empty
state, and it leads to the state `S`. The executions are generated from the empty one by adding
a step at the end, so `induction` on a proof of `Reachable` is induction over executions: a
property of the step sequence (hence of the trace so far, `traceOf seq`) and of the state that
holds initially and that every step preserves holds of every execution. -/
inductive Reachable (sig : Signature) (R : List Rule) :
    StepSequence FreshValue PublicConstant E → State FreshValue PublicConstant E → Prop
  /-- (E1): the empty execution, in the empty state. -/
  | empty : Reachable sig R [] Multiset.empty
  /-- One more step: a step of `steps(R)` from the state reached (E2), which does not generate
  a fresh value for the second time (E3). -/
  | step {seq : StepSequence FreshValue PublicConstant E} {S : State FreshValue PublicConstant E}
      {g : GroundRuleInstance FreshValue PublicConstant E} {S' : State FreshValue PublicConstant E} :
      Reachable sig R seq S → Steps sig R S g S' → (∀ n, g = freshInst n → ¬ FreshOf seq n) →
      Reachable sig R (seq ++ [(g, S')]) S'

/-- `Reachable` is the book's conditions (E2) and (E3) on a step sequence that starts in the
empty state, together with the state that the sequence leads to. -/
theorem reachable_iff {seq : StepSequence FreshValue PublicConstant E} {S : State FreshValue PublicConstant E} :
    Reachable sig R seq S ↔
      followsSteps sig R Multiset.empty seq ∧ freshValuesUnique seq ∧ S = stateAfter Multiset.empty seq := by
  constructor
  · intro h
    induction h with
    | empty => exact ⟨trivial, freshValuesUnique.nil, rfl⟩
    | step _ hs hf ih =>
      obtain ⟨ih1, ih2, rfl⟩ := ih
      exact ⟨followsSteps_concat.mpr ⟨ih1, hs⟩, freshValuesUnique_concat.mpr ⟨ih2, hf⟩, by simp⟩
  · have key : ∀ (n : Nat) (seq : StepSequence FreshValue PublicConstant E), seq.length = n →
        followsSteps sig R Multiset.empty seq → freshValuesUnique seq →
        Reachable sig R seq (stateAfter Multiset.empty seq) := by
      intro n
      induction n with
      | zero =>
        intro seq hlen _ _
        obtain rfl := List.length_eq_zero_iff.mp hlen
        exact .empty
      | succ n ih =>
        intro seq hlen h2 h3
        have hne : seq ≠ [] := by intro h; simp [h] at hlen
        obtain ⟨g, S', hp⟩ : ∃ g S', seq.getLast hne = (g, S') := ⟨_, _, rfl⟩
        have hseq : seq = seq.dropLast ++ [(g, S')] := by
          rw [← hp, List.dropLast_concat_getLast]
        rw [hseq] at h2 h3 ⊢
        obtain ⟨h2a, h2b⟩ := followsSteps_concat.mp h2
        obtain ⟨h3a, h3b⟩ := freshValuesUnique_concat.mp h3
        rw [stateAfter_concat]
        exact .step (ih _ (by simp [hlen]) h2a h3a) h2b h3b
    rintro ⟨h2, h3, rfl⟩
    exact key _ seq rfl h2 h3

/-- The state of `Reachable` is the one that the step sequence leads to. -/
theorem Reachable.state_eq {seq : StepSequence FreshValue PublicConstant E} {S : State FreshValue PublicConstant E}
    (h : Reachable sig R seq S) : S = stateAfter Multiset.empty seq :=
  (reachable_iff.mp h).2.2

/-- A reachable sequence with one more step: the sequence without it is reachable, and the
last step satisfies the conditions of `Reachable.step`. -/
theorem reachable_concat {seq : StepSequence FreshValue PublicConstant E}
    {g : GroundRuleInstance FreshValue PublicConstant E} {S' S'' : State FreshValue PublicConstant E} :
    Reachable sig R (seq ++ [(g, S')]) S'' ↔
      Reachable sig R seq (stateAfter Multiset.empty seq) ∧
      Steps sig R (stateAfter Multiset.empty seq) g S' ∧
      (∀ n, g = freshInst n → ¬ FreshOf seq n) ∧ S'' = S' := by
  simp only [reachable_iff, followsSteps_concat, freshValuesUnique_concat, stateAfter_concat]
  constructor
  · rintro ⟨⟨a, b⟩, ⟨c, d⟩, e⟩; exact ⟨⟨a, c, trivial⟩, b, d, e⟩
  · rintro ⟨⟨a, c, _⟩, b, d, e⟩; exact ⟨⟨a, b⟩, ⟨c, d⟩, e⟩

/-- The valid executions are the reachable step sequences from the empty state. -/
theorem Execution.valid_iff_reachable {ex : Execution FreshValue PublicConstant E} :
    ex.Valid sig R ↔
      ex.init = Multiset.empty ∧ Reachable sig R ex.seq (stateAfter Multiset.empty ex.seq) := by
  simp only [Execution.Valid, Execution.startsEmpty, reachable_iff, and_true]
  constructor
  · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h1 ▸ h2, h3⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h1 ▸ h2, h3⟩

/-- The traces of `R` are the traces of its reachable step sequences. -/
theorem isTrace_iff_reachable {tr : Trace FreshValue PublicConstant E} :
    IsTrace sig R tr ↔ ∃ seq S, Reachable sig R seq S ∧ traceOf seq = tr := by
  constructor
  · rintro ⟨ex, hv, rfl⟩
    exact ⟨ex.seq, _, (Execution.valid_iff_reachable.mp hv).2, rfl⟩
  · rintro ⟨seq, S, h, rfl⟩
    exact ⟨⟨Multiset.empty, seq⟩, Execution.valid_iff_reachable.mpr ⟨rfl, h.state_eq ▸ h⟩, rfl⟩

/-! ## Prefixes

A prefix of an execution is an execution. Hence every step of an execution starts from a
reachable state, and what an invariant gives for the final state it gives for the state before
each step.
-/

/-- The first `k` steps of a reachable sequence are a reachable sequence. -/
theorem Reachable.take {seq : StepSequence FreshValue PublicConstant E} {S : State FreshValue PublicConstant E}
    (h : Reachable sig R seq S) (k : Nat) :
    Reachable sig R (seq.take k) (stateAfter Multiset.empty (seq.take k)) := by
  induction h with
  | empty => rw [List.take_nil]; exact Reachable.empty
  | @step seq S g S' h hs hf ih =>
    rcases Nat.le_total k seq.length with hk | hk
    · rwa [List.take_append_of_le_length hk]
    · rcases Nat.eq_or_lt_of_le hk with hk | hk
      · rw [← hk, List.take_left']; · exact h.state_eq ▸ h
        rfl
      · rw [List.take_of_length_le (by simp; omega), stateAfter_concat]
        exact .step h hs hf

/-- The step at position `k` (counted from 0) of a reachable sequence: the steps before it are
a reachable sequence, the step is a step of `steps(R)` from the state they lead to, and it does
not generate a fresh value that they generated. -/
theorem Reachable.step_at {seq : StepSequence FreshValue PublicConstant E} {S : State FreshValue PublicConstant E}
    (h : Reachable sig R seq S) {k : Nat} {g : GroundRuleInstance FreshValue PublicConstant E}
    {S' : State FreshValue PublicConstant E} (hk : seq[k]? = some (g, S')) :
    Reachable sig R (seq.take k) (stateAfter Multiset.empty (seq.take k)) ∧
    Steps sig R (stateAfter Multiset.empty (seq.take k)) g S' ∧
    (∀ n, g = freshInst n → ¬ FreshOf (seq.take k) n) := by
  have h1 := h.take (k + 1)
  simp only [List.take_add_one, hk, Option.toList_some] at h1
  rw [reachable_concat] at h1
  obtain ⟨a, b, c, _⟩ := h1
  exact ⟨a, b, c⟩

/-- Every step of a reachable sequence is a step of `steps(R)` from some state. -/
theorem Reachable.steps_of_mem {seq : StepSequence FreshValue PublicConstant E} {S : State FreshValue PublicConstant E}
    (h : Reachable sig R seq S) {p : GroundRuleInstance FreshValue PublicConstant E × State FreshValue PublicConstant E}
    (hp : p ∈ seq) : ∃ S₀, Steps sig R S₀ p.1 p.2 := by
  obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hp
  exact ⟨_, (h.step_at hk).2.1⟩

/-- **Induction over executions.** A property of the step sequence and the state that holds of
the empty execution and that every step preserves holds of a valid execution, and of each of its
prefixes. The step case may use that the sequence so far is an execution (`Reachable`), and that
the new step does not repeat a fresh value. `induction` on `Reachable` is the same principle. -/
theorem Execution.Valid.induction
    {P : StepSequence FreshValue PublicConstant E → State FreshValue PublicConstant E → Prop}
    (empty : P [] Multiset.empty)
    (step : ∀ {seq S g S'}, Reachable sig R seq S → P seq S → Steps sig R S g S' →
      (∀ n, g = freshInst n → ¬ FreshOf seq n) → P (seq ++ [(g, S')]) S')
    {ex : Execution FreshValue PublicConstant E} (h : ex.Valid sig R) (k : Nat) :
    P (ex.seq.take k) (stateAfter Multiset.empty (ex.seq.take k)) := by
  have h := (Execution.valid_iff_reachable.mp h).2.take k
  generalize ex.seq.take k = seq at h
  generalize stateAfter Multiset.empty seq = S at h
  induction h with
  | empty => exact empty
  | step h hs hf ih => exact step h ih hs hf

end Reachable

/-! ## When a lemma holds -/

section Holds

variable (FreshValue PublicConstant : Type) [PubConst PublicConstant]

/-- An all-traces lemma holds iff its formula holds of the trace of every execution of the
theory's rules whose trace satisfies the restrictions. -/
theorem holds_allTraces_iff (T : Theory) (L : Lemma) (hL : L.traceQuantifier = .allTraces) :
    Holds FreshValue PublicConstant T L ↔
      ∀ (seq : StepSequence FreshValue PublicConstant T.sig.equations) (S : State FreshValue PublicConstant T.sig.equations),
        Reachable T.sig T.protocolAndDeductionRules seq S → T.Admits (traceOf seq) →
        Models T.sig (traceOf seq) L.formula := by
  simp only [Holds, hL, Theory.IsAdmissibleTrace, isTrace_iff_reachable]
  constructor
  · intro h seq S hr ha; exact h _ ⟨⟨seq, S, hr, rfl⟩, ha⟩
  · rintro h tr ⟨⟨seq, S, hr, rfl⟩, ha⟩; exact h seq S hr ha

/-- An exists-trace lemma holds iff its formula holds of the trace of some execution of the
theory's rules whose trace satisfies the restrictions. -/
theorem holds_existsTrace_iff (T : Theory) (L : Lemma) (hL : L.traceQuantifier = .existsTrace) :
    Holds FreshValue PublicConstant T L ↔
      ∃ (seq : StepSequence FreshValue PublicConstant T.sig.equations) (S : State FreshValue PublicConstant T.sig.equations),
        Reachable T.sig T.protocolAndDeductionRules seq S ∧ T.Admits (traceOf seq) ∧
        Models T.sig (traceOf seq) L.formula := by
  simp only [Holds, hL, Theory.IsAdmissibleTrace, isTrace_iff_reachable]
  constructor
  · rintro ⟨tr, ⟨⟨seq, S, hr, rfl⟩, ha⟩, hm⟩; exact ⟨seq, S, hr, ha, hm⟩
  · rintro ⟨seq, S, hr, ha, hm⟩; exact ⟨_, ⟨⟨seq, S, hr, rfl⟩, ha⟩, hm⟩

end Holds

end Tamarin.Semantics
