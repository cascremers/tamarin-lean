/-
  Steps of the attacker's knowledge alone.

  A step without actions whose premises and conclusions are all the attacker's `!K` facts
  (the book's `PubK` and `App_f`) leaves the graph as it is (`simInv_kstep`).
-/
import TamarinCertCore.NormalForm.Step

namespace Tamarin.Cert.NormalForm

open Tamarin.Semantics Tamarin.Cert


variable {FN PN : Type} [PubConst PN] [DecidableEq FN] [DecidableEq PN] {ND : NDSpec}
variable {R0 : List Semantics.Rule} {I : DGraph FN PN → Prop}

omit [PubConst PN] [DecidableEq FN] [DecidableEq PN] in
theorem ofList_zero_of_not_mem {α : Type} {l : List α} {a : α} (h : a ∉ l) :
    Semantics.Multiset.ofList l a = 0 := by
  rcases Nat.eq_zero_or_pos (Semantics.Multiset.ofList l a) with h0 | h0
  · exact h0
  · exact absurd (ofList_pos_iff.1 h0) h

omit [DecidableEq FN] [DecidableEq PN] in
/-- **Steps of the attacker's knowledge**: no actions, and only `!K` premises and
    conclusions. The graph, the slots and the pairs stay as they are. -/
theorem simInv_kstep {T : Theory} {ex : Semantics.Execution FN PN T.sig.equations}
    (hv : ex.Valid T.sig (R0 ++ messageDeductionRules T.sig)) {j : Nat} {dg : DGraph FN PN} {pool avail P : List (Nat × Nat)}
    (hs : SimInv ND T I ex j dg pool avail P) {p : GroundRuleInstance FN PN T.sig.equations × Semantics.State FN PN T.sig.equations}
    (hp : ex.seq[j]? = some p) (ha : p.1.actions = [])
    (hl : ∀ f ∈ p.1.premises, f.name = "K" ∧ f.persistent = true)
    (hr : ∀ f ∈ p.1.conclusions, f.name = "K" ∧ f.persistent = true) :
    SimInv ND T I ex (j + 1) dg pool avail P := by
  obtain ⟨⟨_, hS', _, _⟩, heq⟩ := steps_at hv.2.1 hp
  have hstate : ∀ F, stateAt ex (j + 1) F =
      ((stateAt ex j).diff (lfacts p.1.premises)).union (Semantics.Multiset.ofList p.1.conclusions) F := by
    intro F; rw [heq, hS']
  refine ⟨hs.ainv, hs.availNodup, hs.availPool, hs.availLin, hs.availUnused, ?_, ?_, ?_, ?_, ?_,
    hs.pairsInc, ?_, ?_, hs.pairsDG, hs.pairsFacts, hs.inv⟩
  · intro F hF
    rw [hstate, state_after_step, ← hs.linear F hF]
    have h1 : Semantics.Multiset.ofList (p.1.premises.filter (fun f => !f.persistent)) F = 0 := by
      apply ofList_zero_of_not_mem
      intro hm
      simp only [List.mem_filter] at hm
      have := (hl F hm.1).2
      simp [this] at hm
    have h2 : Semantics.Multiset.ofList p.1.conclusions F = 0 := by
      apply ofList_zero_of_not_mem
      intro hm
      have := (hr F hm).2
      rw [hF] at this; cases this
    omega
  · intro F hF hK hpos
    rw [hstate, state_persistent hF] at hpos
    have h2 : Semantics.Multiset.ofList p.1.conclusions F = 0 :=
      ofList_zero_of_not_mem (fun hm => hK (hr F hm).1)
    exact hs.persistent F hF hK (by omega)
  · intro o ho
    rcases (outsBefore_succ hp _).1 ho with ho | ho
    · exact hs.resO o ho
    · exact absurd (hl _ ho).1 (by simp)
  · intro n hn
    rcases (freshBefore_succ hp n).1 hn with hn | ⟨hn, _⟩
    · exact hs.resF n hn
    · exact absurd (hl _ hn).1 (by simp)
  · intro i g hg hf
    obtain ⟨k, hk, q, n, hq⟩ := hs.fresh i g hg hf
    exact ⟨k, by omega, q, n, hq⟩
  · intro q hq
    obtain ⟨h1, h2, h3, h4⟩ := hs.pairsBound q hq
    exact ⟨h1, by omega, h3, h4⟩
  · intro k F hF h1 h2 hat
    by_cases hk : k = j + 1
    · subst hk
      rw [trace_at_step hp, ha] at hat
      cases hat
    · exact hs.pairsBook k F hF h1 (by omega) hat

end Tamarin.Cert.NormalForm
