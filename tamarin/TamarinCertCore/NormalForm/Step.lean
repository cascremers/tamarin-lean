/-
  The simulation of the book's steps.

  `SimInv I j` relates the state after `j` steps of an execution to a graph: the attacker's
  invariant `AInv` and the realisation's invariant `I`, slots for the state's linear facts and conclusions for its persistent facts
  (other than the attacker's `!K`), of messages over the signature, the attacker's resources for the messages sent and the
  fresh names generated so far, Fresh nodes that come from Fresh steps, and pairs of
  positions that carry actions other than `KU` (`Cert/NormalForm/Transfer.lean`). It holds for the empty graph before
  any step (`simInv_zero`); each step keeps it (`simInv_all`,
  `Cert/NormalForm/Simulation.lean`).
-/
import TamarinCertCore.NormalForm.Slots
import TamarinCertCore.NormalForm.Transfer

namespace Tamarin.Cert.NormalForm

open Tamarin.Semantics Tamarin.Cert


variable {FN PN : Type} [PubConst PN] [DecidableEq FN] [DecidableEq PN] {ND : NDSpec}

/-- The invariant of the simulation after `j` steps. -/
structure SimInv (ND : NDSpec) (T : Theory) (I : DGraph FN PN → Prop) (ex : Semantics.Execution FN PN T.sig.equations)
    (j : Nat) (dg : DGraph FN PN) (pool avail P : List (Nat × Nat)) : Prop where
  ainv : AInv ND T dg pool
  availNodup : avail.Nodup
  availPool : ∀ s ∈ avail, s ∉ pool
  availLin : ∀ s ∈ avail, ∃ f, dg.conc s = some f ∧ f.persistent = false ∧ ∀ m ∈ f.args, m.Built T.sig
  availUnused : ∀ s ∈ avail, ∀ e ∈ dg.edges, e.1 ≠ s
  linear : ∀ F : GFact FN PN T.sig.equations, F.persistent = false →
    stateAt ex j F = Semantics.Multiset.ofList (slotFacts T.sig.equations dg avail) F
  persistent : ∀ F : GFact FN PN T.sig.equations, F.persistent = true → F.name ≠ "K" →
    0 < stateAt ex j F → ∃ c f, dg.conc c = some f ∧ f.cls T.sig.equations = F ∧
      ∀ m ∈ f.args, m.Built T.sig
  resO : ResO T dg (fun m => outsBefore ex j (m.cls T.sig.equations))
  resF : ResF dg pool (freshBefore ex j)
  fresh : ∀ (i : Nat) (g : GInst FN PN), dg.nodes[i]? = some g → g.ref = .fresh →
    ∃ k < j, ∃ (q : GroundRuleInstance FN PN T.sig.equations × Semantics.State FN PN T.sig.equations) (n : FN),
      ex.seq[k]? = some q ∧ q.1 = freshInst (Msg.cls _ (Term.fresh n)) ∧ g.conclusions = [⟨"Fr", false, [.fresh n]⟩]
  pairsInc : IncN P
  pairsBound : ∀ q ∈ P, 1 ≤ q.1 ∧ q.1 ≤ j ∧ 1 ≤ q.2 ∧ q.2 ≤ dg.nodes.length
  pairsBook : ∀ k (F : GFact FN PN T.sig.equations), F.name ≠ "KU" → 1 ≤ k → k ≤ j →
    ex.trace.at k F → ∃ k', (k, k') ∈ P
  pairsDG : ∀ k' (F : GFact FN PN T.sig.equations), F.name ≠ "KU" → idx (dg.trace T.sig.equations) k' →
    (dg.trace T.sig.equations).at k' F → ∃ k, (k, k') ∈ P
  pairsFacts : ∀ k k', (k, k') ∈ P → ∀ F : GFact FN PN T.sig.equations, F.name ≠ "KU" →
    (ex.trace.at k F ↔ (dg.trace T.sig.equations).at k' F)
  /-- The realisation's invariant of the attacker's nodes. -/
  inv : I dg

omit [DecidableEq FN] [DecidableEq PN] in
theorem aInv_empty (T : Theory) : AInv ND T (⟨[], []⟩ : DGraph FN PN) [] :=
  ⟨normal_empty ND T, by intro i m h; simp [DGraph.kuConc, DGraph.kdConc] at h, by simp, by simp,
    List.nodup_nil⟩

omit [DecidableEq FN] [DecidableEq PN] in
/-- **Before any step.** -/
theorem simInv_zero {T : Theory} {I : DGraph FN PN → Prop} (hI : I ⟨[], []⟩)
    {ex : Semantics.Execution FN PN T.sig.equations} (hinit : ex.init = Semantics.Multiset.empty) :
    SimInv ND T I ex 0 ⟨[], []⟩ [] [] [] := by
  refine ⟨aInv_empty T, List.nodup_nil, by simp, by simp, by simp, ?_, ?_, ?_, ?_, ?_, trivial,
    by simp, ?_, ?_, by simp, hI⟩
  · intro F _; simp [stateAt, hinit, Semantics.Multiset.empty, slotFacts, ofList_nil']
  · intro F _ _ h; simp [stateAt, hinit, Semantics.Multiset.empty] at h
  · intro o ho; obtain ⟨i, hi, _⟩ := ho; omega
  · intro n hn; obtain ⟨i, hi, _⟩ := hn; omega
  · intro i g h; simp at h
  · intro k F _ h1 h2; omega
  · intro k' F _ h; simp [idx, DGraph.trace] at h; omega

/-! ## The state after a step -/

omit [PubConst PN] [DecidableEq FN] [DecidableEq PN] in
theorem state_after_step {E : List Equation} {S : Semantics.State FN PN E} {g : GroundRuleInstance FN PN E} {F : GFact FN PN E} :
    ((S.diff (lfacts g.premises)).union (Semantics.Multiset.ofList g.conclusions)) F =
      S F - Semantics.Multiset.ofList (g.premises.filter (fun f => !f.persistent)) F + Semantics.Multiset.ofList g.conclusions F := by
  simp [Semantics.Multiset.union, Semantics.Multiset.diff, lfacts]

omit [PubConst PN] [DecidableEq FN] [DecidableEq PN] in
theorem state_persistent {E : List Equation} {S : Semantics.State FN PN E} {g : GroundRuleInstance FN PN E} {F : GFact FN PN E}
    (hF : F.persistent = true) :
    ((S.diff (lfacts g.premises)).union (Semantics.Multiset.ofList g.conclusions)) F = S F + Semantics.Multiset.ofList g.conclusions F := by
  simp [Semantics.Multiset.union, Semantics.Multiset.diff, lfacts_persistent hF]

omit [PubConst PN] [DecidableEq FN] [DecidableEq PN] in
/-- The book's trace at the position of step `j`. -/
theorem trace_at_step {E : List Equation} {ex : Semantics.Execution FN PN E} {j : Nat}
    {p : GroundRuleInstance FN PN E × Semantics.State FN PN E} (hp : ex.seq[j]? = some p) (F : GFact FN PN E) :
    ex.trace.at (j + 1) F ↔ F ∈ p.1.actions := by
  simp [Trace.at, Execution.trace, traceOf, List.getElem?_map, hp]

omit [PubConst PN] [DecidableEq FN] [DecidableEq PN] in
theorem outsBefore_succ {E : List Equation} {ex : Semantics.Execution FN PN E} {j : Nat}
    {p : GroundRuleInstance FN PN E × Semantics.State FN PN E} (hp : ex.seq[j]? = some p) (c : MsgE FN PN E) :
    outsBefore ex (j + 1) c ↔ outsBefore ex j c ∨ (⟨"Out", false, [c]⟩ : GFact FN PN E) ∈ p.1.premises := by
  constructor
  · rintro ⟨i, hi, q, hq, hl⟩
    by_cases hij : i = j
    · subst hij; rw [hp] at hq; cases hq; exact .inr hl
    · exact .inl ⟨i, by omega, q, hq, hl⟩
  · rintro (⟨i, hi, q, hq, hl⟩ | hl)
    · exact ⟨i, by omega, q, hq, hl⟩
    · exact ⟨j, by omega, p, hp, hl⟩

omit [PubConst PN] [DecidableEq FN] [DecidableEq PN] in
theorem freshBefore_succ {E : List Equation} {ex : Semantics.Execution FN PN E} {j : Nat}
    {p : GroundRuleInstance FN PN E × Semantics.State FN PN E} (hp : ex.seq[j]? = some p) (n : FN) :
    freshBefore ex (j + 1) n ↔ freshBefore ex j n ∨
      ((⟨"Fr", false, [Msg.cls E (Term.fresh n)]⟩ : GFact FN PN E) ∈ p.1.premises ∧
        kFactG (Msg.cls E (Term.fresh n)) ∈ p.1.conclusions) := by
  constructor
  · rintro ⟨i, hi, q, hq, hl⟩
    by_cases hij : i = j
    · subst hij; rw [hp] at hq; cases hq; exact .inr hl
    · exact .inl ⟨i, by omega, q, hq, hl⟩
  · rintro (⟨i, hi, q, hq, hl⟩ | hl)
    · exact ⟨i, by omega, q, hq, hl⟩
    · exact ⟨j, by omega, p, hp, hl⟩

end Tamarin.Cert.NormalForm
