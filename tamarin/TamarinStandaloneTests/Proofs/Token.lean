import Tamarin.DSL
import Tamarin.Proofs

open Tamarin.DSL

namespace ProofExamples

theory Token begin

rule Init: [ Fr(~i) ] --[ Init(~i) ]-> [ Token(~i) ]

rule Use: [ Token(i) ] --[ Use(i) ]-> [ ]

lemma UseOnce:
  "All i #a #b. Use(i) @ #a & Use(i) @ #b ==> #a = #b"

end

open Tamarin.Semantics

abbrev Token.E := Token.deep.sig.equations

/-- `Token` is linear and each token is created from a fresh value, so it is used at most
once. The proof: a step with the action `Use(c)` consumes `Token(c)`; `Token(c)` is produced at
most as often as `Fr(c)`, since the only step that concludes it consumes `Fr(c)`; and `Fr(c)` is
produced at most once. -/
theorem Token.useOnce : Token.UseOnce := by
  have rules : Token.deep.rules = [Token.Init.deep, Token.Use.deep] := rfl
  rw [Token.UseOnce, holds_allTraces_iff _ _ _ _ rfl]
  intro seq S hr _ θ hθ
  simp only [Token.UseOnce.deep]
  tamarin_sat
  rintro u - qa qb ⟨⟨ka, ga, Sa, rfl, hka, hfa⟩, ⟨kb, gb, Sb, rfl, hkb, hfb⟩⟩
  rw [stepTime_inj]
  generalize Msg.cls Token.deep.sig.equations u = c at hfa hfb
  -- A step with the action `Use(c)` has the premise `Token(c)`.
  have use : ∀ {k : Nat} {g : GroundRuleInstance FV PV Token.deep.sig.equations} {S'},
      seq[k]? = some (g, S') → ⟨"Use", false, [c]⟩ ∈ g.actions → ⟨"Token", false, [c]⟩ ∈ g.premises := by
    intro k g S' hk hf
    have hg := Theory.isGroundInstance_of_action (hr.step_at hk).2.1 hf (by simp)
    simp only [rules, isGroundInstance_cons, isGroundInstance_nil, or_false] at hg
    rcases hg with ⟨θ, -, rfl⟩ | ⟨θ, -, rfl⟩
    · simp [Rule.inst, Fact.inst, Token.Init.deep] at hf
    · simp [Rule.inst, Fact.inst, Token.Use.deep] at hf ⊢
      exact hf
  -- `Token(c)` is produced at most once.
  have once : produced seq ⟨"Token", false, [c]⟩ ≤ 1 := by
    refine Nat.le_trans (hr.produced_le_produced (h := frFact c) ?_)
      (hr.produced_fresh_le_one (Theory.noFreshConclusion (by decide)) c)
    intro S₀ S₁ g hs
    by_cases hc : ⟨"Token", false, [c]⟩ ∈ g.conclusions
    · have hg := Theory.isGroundInstance_of_conclusion hs hc (by simp) (by simp) (by simp)
      simp only [rules, isGroundInstance_cons, isGroundInstance_nil, or_false] at hg
      rcases hg with ⟨θ, -, rfl⟩ | ⟨θ, -, rfl⟩
      · simp [Rule.inst, Fact.inst, Token.Init.deep] at hc
        simp [Rule.inst, Fact.inst, Token.Init.deep, lfacts, Multiset.ofList_singleton, hc]
      · simp [Rule.inst, Fact.inst, Token.Use.deep] at hc
    · rw [Multiset.ofList_eq_zero hc]; exact Nat.zero_le _
  exact hr.consumer_unique once rfl hka hkb (use hka hfa) (use hkb hfb)

end ProofExamples
