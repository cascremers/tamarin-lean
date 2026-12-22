/-
  The Fresh step.

  The book's Fresh step adds `Fr(n)`; the graph gets a Fresh node, unique by the book's
  condition (E3), and a slot for its conclusion (`simInv_fresh`).
-/
import TamarinCertCore.NormalForm.StepCases

namespace Tamarin.Cert.NormalForm

open Tamarin.Semantics Tamarin.Cert

set_option linter.unusedSimpArgs false

variable {FN PN : Type} [PubConst PN] [DecidableEq FN] [DecidableEq PN] {ND : NDSpec}
variable {R0 : List Semantics.Rule} {I : DGraph FN PN → Prop}

/-! ## The trace of a longer graph -/

omit [PubConst PN] [DecidableEq FN] [DecidableEq PN] in
theorem trace_at_prefix {dg dg' : DGraph FN PN} {ns : List (GInst FN PN)} (h : dg'.nodes = dg.nodes ++ ns)
    (E : List Equation) {k : Nat} (hk1 : 1 ≤ k) (hk : k ≤ dg.nodes.length) (F : GFact FN PN E) :
    (dg'.trace E).at k F ↔ (dg.trace E).at k F := by
  simp only [Trace.at, DGraph.trace, h, List.map_append]
  rw [List.getElem?_append_left (by simp; omega)]

omit [PubConst PN] [DecidableEq FN] [DecidableEq PN] in
theorem slotFacts_prefix {E : List Equation} {dg dg' : DGraph FN PN} {ns : List (GInst FN PN)}
    (h : dg'.nodes = dg.nodes ++ ns) {avail : List (Nat × Nat)}
    (ha : ∀ s ∈ avail, ∃ f, dg.conc s = some f) :
    slotFacts E dg' avail = slotFacts E dg avail := by
  induction avail with
  | nil => rfl
  | cons s rest ih =>
    obtain ⟨f, hf⟩ := ha s (List.mem_cons_self ..)
    have h1 : factAt E dg' s = factAt E dg s := by simp [factAt, hf, conc_prefix h hf]
    simp only [slotFacts, List.filterMap_cons, h1] at ih ⊢
    rw [ih (fun t ht => ha t (List.mem_cons_of_mem _ ht))]

/-! ## A default valuation -/

/-- A valuation that respects sorts, from a fresh name. -/
def atomVal (n : FN) : Semantics.GSubst FN PN := fun v =>
  match v.sort with
  | .fresh => .fresh n
  | .nat => .app BuiltinConstant.natOne []
  | _ => .pub (PubConst.const "")

omit [DecidableEq FN] [DecidableEq PN] in
theorem atomVal_respects {sig : Signature} (n : FN) :
    (atomVal n : Semantics.GSubst FN PN).RespectsSorts sig := by
  intro v
  show InDomain sig v.sort (atomVal n v)
  cases h : v.sort with
  | msg => simp only [atomVal, h]; exact .pub _
  | fresh => simp only [atomVal, h]; exact ⟨n, rfl⟩
  | pub => simp only [atomVal, h]; exact ⟨_, rfl⟩
  | nat => simp only [atomVal, h]; exact .one

/-! ## The Fresh step -/

/-- **The Fresh step**: a Fresh node, and a slot for its `Fr` conclusion. -/
theorem simInv_fresh {T : Theory} (hsig : RewriteRoots T.sig) (hE : EqFacts FN PN T.sig)
    (hK : KeptByOther ND T I) {ex : Semantics.Execution FN PN T.sig.equations}
    (hv : ex.Valid T.sig (R0 ++ messageDeductionRules T.sig)) {j : Nat} {dg : DGraph FN PN} {pool avail P : List (Nat × Nat)}
    (hs : SimInv ND T I ex j dg pool avail P) {p : GroundRuleInstance FN PN T.sig.equations × Semantics.State FN PN T.sig.equations}
    (hp : ex.seq[j]? = some p) {n : FN} (hg : p.1 = ⟨[], [], [⟨"Fr", false, [Msg.cls _ (Term.fresh n)]⟩]⟩) :
    ∃ dg' avail', SimInv ND T I ex (j + 1) dg' pool avail' P := by
  obtain ⟨⟨_, hS', _, _⟩, heq⟩ := steps_at hv.2.1 hp
  have hstate : ∀ F, stateAt ex (j + 1) F =
      ((stateAt ex j).diff (lfacts p.1.premises)).union (Semantics.Multiset.ofList p.1.conclusions) F := by
    intro F; rw [heq, hS']
  let r : NRule := ⟨.fresh, freshRule⟩
  have hr : r ∈ dgRules ND T := by simp [dgRules, r]
  let θ : Semantics.GSubst FN PN := fun _ => .fresh n
  let g := r.instC (sigSyms T.sig) θ
  have hgd : g = ⟨.fresh, [], [], [⟨"Fr", false, [.fresh n]⟩]⟩ := by
    simp [g, r, NRule.instC, freshRule, Semantics.Fact.instC, Term.inst_var, Term.inst_pub, Term.inst_app, θ, cn_fresh]
  have hcls : ∀ n' : FN, Msg.cls T.sig.equations (Term.fresh n' : Msg FN PN) = Msg.cls _ (Term.fresh n) → n' = n := by
    intro n' h
    exact fresh_inj_cls hE hsig h
  have ok : NodeOk ND T dg g [] := by
    refine ⟨?_, ?_, by simp [hgd], by simp, by simp, ?_, ?_, ?_, ?_⟩
    · obtain ⟨r', hr', θ', h1, he⟩ := inst_of_vars (T := T) hr (θ := θ) (atomVal_respects n)
        (fun v hv => by
          simp [ruleVars, r, freshRule, Term.vars_var, Term.vars_pub, Term.vars_app] at hv
          subst hv
          exact ⟨n, rfl⟩)
      exact ⟨r', hr', θ', h1, he⟩
    · rw [hgd]; intro fa hfa m hm; simp at hfa; subst hfa; simp at hm; subst hm
      exact irrM_fresh hsig _
    · intro _ i g' hg' hf' hc
      obtain ⟨k, hk, q, n', hq, hq1, hq2⟩ := hs.fresh i g' hg' hf'
      rw [hq2, hgd] at hc
      simp only [List.cons.injEq, Semantics.Fact.mk.injEq, Semantics.Term.fresh.injEq, and_true, true_and] at hc
      subst hc
      have := hv.2.2 k j (Msg.cls _ (Term.fresh n')) (by simp [hq, hq1]) (by simp [hp, hg, freshInst])
      omega
    · intro m hm; rw [hgd] at hm; simp at hm
    · intro m hm; rw [hgd] at hm; simp at hm
    · intro m hm; rw [hgd] at hm; simp at hm
  obtain ⟨hinv, hinvI⟩ := aInv_add_other_inv hK hs.ainv hs.inv ok (by rw [hgd]; exact id) (by intro m; rw [hgd]; simp)
    (by intro m hm; rw [hgd] at hm; simp at hm) (by simp)
  have hpre : (addNode dg g []).nodes = dg.nodes ++ [g] := rfl
  let s0 : Nat × Nat := (dg.nodes.length, 0)
  have hc0 : (addNode dg g []).conc s0 = some ⟨"Fr", false, [.fresh n]⟩ := by
    simp [s0, DGraph.conc, addNode_node_len, hgd]
  have hold : ∀ s ∈ avail, s.1 < dg.nodes.length := by
    intro s hs'
    obtain ⟨f, hf, _⟩ := hs.availLin s hs'
    exact conc_lt hf
  have hnew_edges : (addNode dg g []).edges = dg.edges := by simp [addNode]
  have hs0_avail : s0 ∉ avail := fun h => by have := hold s0 h; simp [s0] at this
  have hs0_pool : s0 ∉ pool := fun h => by
    obtain ⟨n', hn'⟩ := hs.ainv.poolFr s0 h
    have := conc_lt hn'; simp [s0] at this
  have hlen' : (addNode dg g []).nodes.length = dg.nodes.length + 1 := by simp [addNode]
  have hFr0 : factAt T.sig.equations (addNode dg g []) s0 = some ⟨"Fr", false, [Msg.cls _ (Term.fresh n)]⟩ := by
    simp [factAt, hc0, Fact.cls]
  have hslots : slotFacts T.sig.equations (addNode dg g []) (avail ++ [s0]) =
      slotFacts T.sig.equations dg avail ++ [⟨"Fr", false, [Msg.cls _ (Term.fresh n)]⟩] := by
    rw [show slotFacts T.sig.equations (addNode dg g []) (avail ++ [s0]) =
        slotFacts T.sig.equations (addNode dg g []) avail ++ slotFacts T.sig.equations (addNode dg g []) [s0] by
      simp [slotFacts, List.filterMap_append]]
    rw [slotFacts_prefix hpre (fun t ht => by obtain ⟨f, hf, _⟩ := hs.availLin t ht; exact ⟨f, hf⟩)]
    simp [slotFacts, hFr0]
  refine ⟨addNode dg g [], avail ++ [s0], ⟨hinv, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hs.pairsInc, ?_, ?_, ?_, ?_, ?_⟩⟩
  · rw [List.nodup_append]
    refine ⟨hs.availNodup, List.nodup_cons.2 ⟨List.not_mem_nil, List.nodup_nil⟩, ?_⟩
    intro a ha b hb
    simp only [List.mem_singleton] at hb
    subst hb
    intro e; subst e; exact hs0_avail ha
  · intro t ht
    rcases List.mem_append.1 ht with ht | ht
    · exact hs.availPool t ht
    · simp only [List.mem_singleton] at ht; subst ht; exact hs0_pool
  · intro t ht
    rcases List.mem_append.1 ht with ht | ht
    · obtain ⟨f, hf, h1, h2⟩ := hs.availLin t ht
      exact ⟨f, conc_prefix hpre hf, h1, h2⟩
    · simp only [List.mem_singleton] at ht; subst ht
      exact ⟨_, hc0, rfl, by intro m hm; simp at hm; subst hm; exact .fresh n⟩
  · intro t ht e he
    rw [hnew_edges] at he
    rcases List.mem_append.1 ht with ht | ht
    · exact hs.availUnused t ht e he
    · simp only [List.mem_singleton] at ht; subst ht
      intro heq
      obtain ⟨_, f, hf, _⟩ := hs.ainv.normal.dg1 e he
      have := conc_lt hf
      rw [heq] at this; simp [s0] at this
  · intro F hF
    rw [hstate, state_after_step, hg, hslots, ofList_append', ← hs.linear F hF]
    dsimp only
    simp only [List.filter_nil, ofList_nil', Nat.sub_zero]
  · intro F hF hK hpos
    rw [hstate, state_persistent hF, hg] at hpos
    dsimp only at hpos
    have h3 : Semantics.Multiset.ofList ([⟨"Fr", false, [Msg.cls _ (Term.fresh n)]⟩] : List (GFact FN PN T.sig.equations)) F = 0 := by
      apply ofList_zero_of_not_mem
      intro hm; simp only [List.mem_singleton] at hm; rw [hm] at hF; cases hF
    obtain ⟨c, f, hc, hfc⟩ := hs.persistent F hF hK (by omega)
    exact ⟨c, f, conc_prefix hpre hc, hfc⟩
  · intro o ho
    rcases (outsBefore_succ hp _).1 ho with ho | ho
    · obtain ⟨nn, h2, h3, h1⟩ := hs.resO o ho
      refine ⟨nn, h2, h3, ?_⟩
      rcases h1 with ⟨i, hk⟩ | ⟨i, hk⟩ | h1
      · exact .inl ⟨i, kdConc_mono g [] hk⟩
      · exact .inr (.inl ⟨i, kuConc_mono g [] hk⟩)
      · exact .inr (.inr h1)
    · rw [hg] at ho; simp at ho
  · intro n' hn'
    rcases (freshBefore_succ hp n').1 hn' with hn' | ⟨hl, _⟩
    · rcases hs.resF n' hn' with ⟨i, hk⟩ | ⟨t, ht, hc⟩
      · exact .inl ⟨i, kuConc_mono g [] hk⟩
      · exact .inr ⟨t, ht, conc_prefix hpre hc⟩
    · rw [hg] at hl; simp at hl
  · intro i g' hg' hf
    rcases addNode_node dg g [] hg' with ⟨_, h1⟩ | ⟨_, rfl⟩
    · obtain ⟨k, hk, q, n', hq⟩ := hs.fresh i g' h1 hf
      exact ⟨k, by omega, q, n', hq⟩
    · exact ⟨j, by omega, p, n, hp, by rw [hg]; rfl, by rw [hgd]⟩
  · intro q hq
    obtain ⟨h1, h2, h3, h4⟩ := hs.pairsBound q hq
    exact ⟨h1, by omega, h3, by rw [hlen']; omega⟩
  · intro k F hF h1 h2 hat
    by_cases hk : k = j + 1
    · subst hk; rw [trace_at_step hp, hg] at hat; simp at hat
    · exact hs.pairsBook k F hF h1 (by omega) hat
  · intro k' F hF hidx hat
    have hidx' := hidx
    simp only [idx, DGraph.trace, List.length_map, hlen'] at hidx'
    by_cases hk : k' ≤ dg.nodes.length
    · rw [trace_at_prefix hpre _ hidx'.1 hk] at hat
      exact hs.pairsDG k' F hF ⟨hidx'.1, by simpa [DGraph.trace] using hk⟩ hat
    · have : k' = dg.nodes.length + 1 := by omega
      subst this
      simp [Trace.at, DGraph.trace, addNode, hgd] at hat
  · intro k k' hm F hF
    obtain ⟨_, _, h3, h4⟩ := hs.pairsBound _ hm
    rw [trace_at_prefix hpre _ h3 h4]
    exact hs.pairsFacts k k' hm F hF
  · exact hinvI

end Tamarin.Cert.NormalForm
