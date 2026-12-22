import Tamarin.DSL
import Tamarin.Proofs

open Tamarin.DSL

namespace ProofExamples

theory KeyCheck begin

// The key is sent, so that `Check` can fire and `AcceptOnlyKeys` is not vacuous (Tamarin
// verifies `exists-trace "Ex x #i. Accept(x) @ #i"` for this theory; it is not proven here).
rule Setup: [ Fr(~k) ] --[ Setup(~k), Once() ]-> [ !Key(~k), Out(~k) ]

rule Check: [ In(x), !Key(k) ] --[ Accept(x), _restrict(x = k) ]-> [ ]

restriction Once: "All #i #j. Once() @ #i & Once() @ #j ==> #i = #j"

lemma OneKey:
  "All k1 k2 #i #j. Setup(k1) @ #i & Setup(k2) @ #j ==> k1 = k2"

lemma AcceptOnlyKeys:
  "All x #i. Accept(x) @ #i ==> Ex #j. Setup(x) @ #j & #j < #i"

end

open Tamarin.Semantics

namespace KeyCheck

abbrev E := KeyCheck.deep.sig.equations

theorem rules : KeyCheck.deep.rules = [Setup.deep, Check.deep] := rfl

/-- A step with the action `Setup(c)` is an instance of `Setup`: these are its facts. -/
theorem setup_step {seq : StepSequence FV PV E} {S : State FV PV E}
    (hr : Reachable deep.sig deep.protocolAndDeductionRules seq S) {k : Nat}
    {g : GroundRuleInstance FV PV E} {S' : State FV PV E} (hk : seq[k]? = some (g, S'))
    {c : MsgE FV PV E} (hf : ⟨"Setup", false, [c]⟩ ∈ g.actions) :
    g.actions = [⟨"Setup", false, [c]⟩, ⟨"Once", false, []⟩] := by
  have hg := Theory.isGroundInstance_of_action (hr.step_at hk).2.1 hf (by simp)
  simp only [rules, isGroundInstance_cons, isGroundInstance_nil, or_false] at hg
  rcases hg with ⟨θ, -, rfl⟩ | ⟨θ, -, rfl⟩
  · simp [Rule.inst, Fact.inst, Setup.deep] at hf ⊢
    exact hf.symm
  · simp [Rule.inst, Fact.inst, Check.deep] at hf

/-- The restriction `Once` allows one `Setup` step, so there is one key. The proof needs no
induction: both steps are instances of `Setup`, which has the action `Once()`, and the
restriction makes them the same step. -/
theorem oneKey : KeyCheck.OneKey := by
  rw [KeyCheck.OneKey, holds_allTraces_iff _ _ _ _ rfl]
  intro seq S hr ha θ hθ
  have once := ha Once.deep (by simp [deep]) θ hθ
  simp only [Once.deep] at once
  tamarin_sat at once
  simp only [OneKey.deep]
  tamarin_sat
  rintro u₁ - u₂ - qi qj ⟨⟨ki, gi, Si, rfl, hki, hfi⟩, ⟨kj, gj, Sj, rfl, hkj, hfj⟩⟩
  have hi := setup_step hr hki hfi
  have hj := setup_step hr hkj hfj
  have := once _ _ ⟨⟨ki, gi, Si, rfl, hki, by simp [hi]⟩, ⟨kj, gj, Sj, rfl, hkj, by simp [hj]⟩⟩
  obtain rfl := stepTime_inj.mp this
  obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj (hki.symm.trans hkj))
  rw [hi] at hj
  simpa [Msg.cls_eq_iff] using hj

/-- A message is accepted only if it is a key that `Setup` created earlier. The embedded
restriction of `Check` makes the message equal to the key of the premise `!Key(k)`, and the
source of that premise is an earlier `Setup` step. -/
theorem acceptOnlyKeys : KeyCheck.AcceptOnlyKeys := by
  rw [KeyCheck.AcceptOnlyKeys, holds_allTraces_iff _ _ _ _ rfl]
  intro seq S hr ha θ hθ
  have eq := ha Restr_Check_1.deep (by simp [deep]) θ hθ
  simp only [Restr_Check_1.deep] at eq
  tamarin_sat at eq
  simp only [AcceptOnlyKeys.deep]
  tamarin_sat
  rintro u - qi ⟨ki, gi, Si, rfl, hki, hfi⟩
  -- The step is an instance of `Check`.
  have hg := Theory.isGroundInstance_of_action (hr.step_at hki).2.1 hfi (by simp)
  simp only [rules, isGroundInstance_cons, isGroundInstance_nil, or_false] at hg
  rcases hg with ⟨θc, hθc, rfl⟩ | ⟨θc, hθc, rfl⟩
  · simp [Rule.inst, Fact.inst, Setup.deep] at hfi
  -- Its restriction: the accepted message is the key.
  have hxk := eq _ (hθc ⟨"x", .msg⟩) _ (hθc ⟨"k", .msg⟩) _
    ⟨ki, _, Si, rfl, hki, by simp [Rule.inst, Fact.inst, Check.deep, Term.inst_var]⟩
  simp only [Rule.inst, Fact.inst, Check.deep, Term.inst_var, List.map, List.mem_cons, Fact.mk.injEq,
    List.cons.injEq, and_true, true_and, List.not_mem_nil, or_false] at hfi
  simp at hfi
  -- The source of the premise `!Key(k)` is a `Setup` step.
  obtain ⟨j, g', S'', hlt, hj, hc⟩ := hr.premise_produced hki
    (f := ⟨"Key", true, [Msg.cls E (θc ⟨"k", .msg⟩)]⟩) (by simp [Rule.inst, Fact.inst, Check.deep, Term.inst_var])
  have hg := Theory.isGroundInstance_of_conclusion (hr.step_at hj).2.1 hc (by simp) (by simp) (by simp)
  simp only [rules, isGroundInstance_cons, isGroundInstance_nil, or_false] at hg
  rcases hg with ⟨θs, -, rfl⟩ | ⟨θs, -, rfl⟩
  · refine ⟨(j : Rat) + 1, ⟨j, _, S'', rfl, hj, ?_⟩, stepTime_lt.mpr hlt⟩
    simp [Rule.inst, Fact.inst, Setup.deep, Term.inst_var] at hc ⊢
    rw [hfi, Msg.cls_eq_iff.mpr hxk, hc]
  · simp [Rule.inst, Fact.inst, Check.deep] at hc

end KeyCheck

end ProofExamples
