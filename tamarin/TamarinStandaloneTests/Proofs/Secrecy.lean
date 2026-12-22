import Tamarin.DSL
import Tamarin.Proofs

/-! A lemma about the adversary's knowledge, proven against the semantics: a key that no rule
sends stays secret. The theory has pairing and a hash function, so equality is modulo the
equations of pairing, and the adversary can pair, project and hash. -/

open Tamarin.DSL

namespace ProofExamples

theory Secrecy begin

builtins: hashing

rule Gen: [ Fr(~k) ] --[ Secret(~k) ]-> [ !Ltk(~k) ]

rule Echo: [ In(m), !Ltk(k) ] --[ Echo(m) ]-> [ Out(<m, h(m)>) ]

lemma KeySecret:
  "All k #i #j. Secret(k) @ #i & K(k) @ #j ==> F"

end

open Tamarin.Semantics

namespace Secrecy

abbrev E := deep.sig.equations

theorem rules : deep.rules = [Gen.deep, Echo.deep] := rfl

/-- The theory's equations are those of pairing, so the algebra of normal forms satisfies
them. -/
theorem hI : Satisfies (pairI (FreshValue := FV) (PublicConstant := PV)) E :=
  (show E = pairingEquations by decide) ▸ satisfies_pairI

/-- The adversary took the fresh value `n`: some step is `[ Fr(n) ]-->[ !K(n) ]`. -/
def Taken (seq : StepSequence FV PV E) (n : FV) : Prop :=
  ∃ (k : Nat) (S' : State FV PV E),
    seq[k]? = some (⟨[frFact (Msg.cls E (.fresh n))], [], [kFact (Msg.cls E (.fresh n))]⟩, S')

theorem Taken.append {seq : StepSequence FV PV E} {n : FV} (h : Taken seq n)
    (x : GroundRuleInstance FV PV E × State FV PV E) : Taken (seq ++ [x]) n := by
  obtain ⟨k, S', hk⟩ := h
  obtain ⟨hlt, -⟩ := List.getElem?_eq_some_iff.mp hk
  exact ⟨k, S', by rw [List.getElem?_append_left hlt]; exact hk⟩

/-- The invariant: every fresh value in a message that the adversary knows, or that is on the
network, was taken by the adversary. The rule `Echo` sends only what it received, and a
deduction makes no fresh value appear. -/
theorem known {seq : StepSequence FV PV E} {S : State FV PV E}
    (hr : Reachable deep.sig deep.protocolAndDeductionRules seq S) :
    ∀ m, Known S m → ∀ n, MsgE.Mentions hI n m → Taken seq n := by
  refine hr.knowledge_invariant (P := fun seq m => ∀ n, MsgE.Mentions hI n m → Taken seq n) (by decide)
    (fun seq x m h n hn => (h n hn).append x)
    (fun seq => deductionClosed_mentions hI rfl rfl rfl rfl (Taken seq)) ?fresh ?protocol
  case fresh =>
    intro seq S S' k _ _ n hn
    rw [MsgE.mentions_fresh] at hn
    subst hn
    exact ⟨seq.length, S', by simp⟩
  case protocol =>
    intro seq S g S' _ ih hs hg m hm n hn
    simp only [rules, isGroundInstance_cons, isGroundInstance_nil, or_false] at hg
    rcases hg with ⟨θ, -, rfl⟩ | ⟨θ, -, rfl⟩
    · simp [Rule.inst, Fact.inst, Gen.deep] at hm
    · -- `Echo` sends `<m, h(m)>` for a message `m` that it received.
      simp [Rule.inst, Fact.inst, Echo.deep, Term.inst_app, Term.inst_var] at hm
      subst hm
      have hin : Known S (Msg.cls E (θ ⟨"m", .msg⟩)) :=
        .inr (.inr (hs.premise_mem (by simp [Rule.inst, Fact.inst, Echo.deep, Term.inst_var])))
      refine (ih _ hin n ?_).append _
      obtain ⟨a, ha, hn⟩ := MsgE.mentions_app hI hn
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl
      · exact hn
      · obtain ⟨b, hb, hn⟩ := MsgE.mentions_app hI hn
        obtain rfl := List.mem_singleton.mp hb
        exact hn

/-- The key of `Gen` stays secret. If the adversary knew it, the adversary took it as a fresh
value (`known`); but `Gen` consumed that fresh value, and a fresh value is consumed by one step
only. -/
theorem keySecret : Secrecy.KeySecret := by
  rw [Secrecy.KeySecret, holds_allTraces_iff _ _ _ _ rfl]
  intro seq S hr _ θ hθ
  simp only [KeySecret.deep]
  tamarin_sat
  rintro u - qi qj ⟨⟨ki, gi, Si, rfl, hki, hfi⟩, ⟨kj, gj, Sj, rfl, hkj, hfj⟩⟩
  -- The step with `Secret(k)` is an instance of `Gen`, for a fresh value `n`.
  have hg := Theory.isGroundInstance_of_action (hr.step_at hki).2.1 hfi (by simp)
  simp only [rules, isGroundInstance_cons, isGroundInstance_nil, or_false] at hg
  rcases hg with ⟨θg, hθg, rfl⟩ | ⟨θg, -, rfl⟩
  rotate_left
  · simp [Rule.inst, Fact.inst, Echo.deep] at hfi
  obtain ⟨n, hn⟩ := hθg ⟨"k", .fresh⟩
  simp [Rule.inst, Fact.inst, Gen.deep, Term.inst_var, hn] at hfi
  -- The adversary knows `n` before the step with `K(k)`, so it took `n`.
  obtain ⟨hrj, hsj, -⟩ := hr.step_at hkj
  obtain ⟨k', S', hk'⟩ := known hrj _ (.inl (Theory.known_of_action (by decide) hsj hfj)) n
    (by rw [hfi]; simp)
  rw [List.getElem?_take] at hk'
  split at hk'
  rotate_left
  · cases hk'
  -- Both steps consume `Fr(n)`.
  have := hr.fresh_consumer_unique (Theory.noFreshConclusion (by decide)) hki hk'
    (n := Msg.cls E (.fresh n)) (by simp [Rule.inst, Fact.inst, Gen.deep, Term.inst_var, hn]) (by simp)
  subst this
  have := hki.symm.trans hk'
  simp [Rule.inst, Gen.deep] at this

end Secrecy

end ProofExamples
