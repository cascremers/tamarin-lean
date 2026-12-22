/-
  The `In` step.

  The book's `In` rule sends a message `c` that the attacker knows (`!K(c)`). In the graph the
  attacker's nodes for `KU` of its normal form are added (`k_knows` and the realisation's
  `realise`, `Cert/NormalForm/Realisation.lean`), then an
  `isend` node with the action `K` and a slot for `In` (`simInv_in`). The book's step and the
  `isend` node are a new pair of positions.
-/
import TamarinCertCore.NormalForm.StepOut

namespace Tamarin.Cert.NormalForm

open Tamarin.Semantics Tamarin.Cert

set_option linter.unusedSimpArgs false

variable {FN PN : Type} [PubConst PN] [DecidableEq FN] [DecidableEq PN] {ND : NDSpec}
variable {R0 : List Semantics.Rule} {I : DGraph FN PN → Prop}

theorem incN_append : ∀ (P : List (Nat × Nat)) (a b : Nat), IncN P → (∀ q ∈ P, q.1 < a ∧ q.2 < b) →
    IncN (P ++ [(a, b)])
  | [], _, _, _, _ => trivial
  | [(x, y)], a, b, _, h => by
    have := h (x, y) (by simp)
    exact ⟨this.1, this.2, trivial⟩
  | (x, y) :: (x', y') :: rest, a, b, hP, h => by
    refine ⟨hP.1, hP.2.1, ?_⟩
    exact incN_append ((x', y') :: rest) a b hP.2.2 (fun q hq => h q (List.mem_cons_of_mem _ hq))

omit [PubConst PN] [DecidableEq FN] [DecidableEq PN] in
/-- The positions of attacker nodes carry only `KU` actions. -/
theorem trace_att {dg dg1 : DGraph FN PN} {p p1 : List (Nat × Nat)} (h : AExt dg dg1 p p1)
    (E : List Equation) {k : Nat} (hk : dg.nodes.length < k) (F : GFact FN PN E)
    (hat : (dg1.trace E).at k F) : F.name = "KU" := by
  obtain ⟨⟨ns, hns, hatt⟩, _, _⟩ := h
  simp only [Trace.at, DGraph.trace, hns, List.map_append] at hat
  rw [List.getElem?_append_right (by simp; omega)] at hat
  simp only [List.length_map, List.getElem?_map] at hat
  cases hg : ns[k - 1 - dg.nodes.length]? with
  | none => simp [hg] at hat
  | some g =>
    simp only [hg, Option.map_some, Option.getD_some, List.mem_map] at hat
    obtain ⟨a, ha, rfl⟩ := hat
    exact (hatt g (List.mem_of_getElem? hg)).2 a ha

omit [PubConst PN] [DecidableEq FN] [DecidableEq PN] in
theorem AExt.prefix {dg dg1 : DGraph FN PN} {p p1 : List (Nat × Nat)} (h : AExt dg dg1 p p1) :
    ∃ ns, dg1.nodes = dg.nodes ++ ns := by
  obtain ⟨⟨ns, hns, _⟩, _, _⟩ := h
  exact ⟨ns, hns⟩

omit [PubConst PN] [DecidableEq FN] [DecidableEq PN] in
theorem AExt.not_fresh {dg dg1 : DGraph FN PN} {p p1 : List (Nat × Nat)} (h : AExt dg dg1 p p1)
    {i : Nat} {g : GInst FN PN} (hg : dg1.nodes[i]? = some g) (hi : dg.nodes.length ≤ i) :
    g.ref ≠ .fresh := by
  obtain ⟨⟨ns, hns, hatt⟩, _, _⟩ := h
  rw [hns, List.getElem?_append_right hi] at hg
  have := (hatt g (List.mem_of_getElem? hg)).1
  intro hf
  rw [hf] at this
  exact this

omit [DecidableEq FN] [DecidableEq PN] in
/-- Sending any message with a KU conclusion preserves the dependency graph. -/
theorem sendNodeOk {T : Theory} {dg1 : DGraph FN PN} {o : Msg FN PN}
    {θ0 : Semantics.GSubst FN PN} (h0 : θ0.RespectsSorts T.sig)
    (hob : o.Built T.sig) (hoirr : IrrM T.sig o) (hocn : cn (sigSyms T.sig) o = o)
    (hku1 : HasKU dg1 o) :
    NodeOk ND T dg1 ⟨.isend, [⟨"KU", true, [o]⟩], [⟨"K", false, [o]⟩], [⟨"In", false, [o]⟩]⟩
      [kuSrc dg1 o] := by
  -- the `isend` node
  let r : NRule := ⟨.isend, ⟨"isend", [kuFact vx], [kAct vx], [inFact vx]⟩⟩
  have hr : r ∈ dgRules ND T := special_mem (r := isendRule) (by simp [specialRules])
  let θ : Semantics.GSubst FN PN := fun _ => o
  let g := r.instC (sigSyms T.sig) θ
  have hgd : g = ⟨.isend, [⟨"KU", true, [o]⟩], [⟨"K", false, [o]⟩], [⟨"In", false, [o]⟩]⟩ := by
    simp [g, r, NRule.instC, Semantics.Fact.instC, kuFact, kAct, inFact, vx, Term.inst_var, Term.inst_pub, Term.inst_app, θ, hocn]
  let src := [kuSrc dg1 o]
  have hsrcc : dg1.conc (kuSrc dg1 o) = some ⟨"KU", true, [o]⟩ := kuSrc_spec hku1
  have ok : NodeOk ND T dg1 g src := by
    refine ⟨?_, ?_, by simp [src, hgd], ?_, ?_, ?_, ?_, ?_, ?_⟩
    · obtain ⟨r', hr', θ', h1, he⟩ := inst_of_vars (T := T) hr (θ := θ) h0
        (fun v hv => by
          simp [ruleVars, r, kuFact, kAct, inFact, vx, Term.vars_var, Term.vars_pub, Term.vars_app] at hv
          subst hv
          exact hob)
      exact ⟨r', hr', θ', h1, he⟩
    · rw [hgd]; intro fa hfa m' hm
      simp at hfa; rcases hfa with rfl | rfl | rfl <;> simp at hm <;> rw [hm] <;> exact hoirr
    · intro v c hv
      rw [hgd]
      cases v with
      | zero => simp [src] at hv; subst hv; simpa using hsrcc
      | succ v => simp [src] at hv
    · intro v c hv hlin
      cases v with
      | zero =>
        simp [src] at hv; subst hv
        obtain ⟨f, hf, hpf'⟩ := hlin
        rw [hsrcc] at hf; cases hf; cases hpf'
      | succ v => simp [src] at hv
    · intro h; rw [hgd] at h; cases h
    · intro m' hm; rw [hgd] at hm; simp at hm
    · intro m' hm; rw [hgd] at hm; simp at hm
    · intro m' hm; rw [hgd] at hm; simp at hm
  rw [← hgd]
  exact ok

/-- **The `In` step.** -/
theorem simInv_in {T : Theory} (hfrag : R0.all (Rule.inFragment T.sig) = true)
    {hE : EqFacts FN PN T.sig} (R : Realisation ND T hE) {ex : Semantics.Execution FN PN T.sig.equations}
    (hv : ex.Valid T.sig (R0 ++ messageDeductionRules T.sig)) {j : Nat} {dg : DGraph FN PN} {pool avail P : List (Nat × Nat)}
    (hs : SimInv ND T R.inv ex j dg pool avail P) {p : GroundRuleInstance FN PN T.sig.equations × Semantics.State FN PN T.sig.equations}
    (hp : ex.seq[j]? = some p) {m : Msg FN PN} {θ0 : Semantics.GSubst FN PN} (h0 : θ0.RespectsSorts T.sig)
    (hg : p.1 = ⟨[⟨"K", true, [m.cls _]⟩], [⟨"K", false, [m.cls _]⟩], [⟨"In", false, [m.cls _]⟩]⟩) :
    ∃ dg' pool' avail' P', SimInv ND T R.inv ex (j + 1) dg' pool' avail' P' := by
  obtain ⟨⟨_, hS', _, hpf⟩, heq⟩ := steps_at hv.2.1 hp
  have hstate : ∀ F, stateAt ex (j + 1) F =
      ((stateAt ex j).diff (lfacts p.1.premises)).union (Semantics.Multiset.ofList p.1.conclusions) F := by
    intro F; rw [heq, hS']
  -- the attacker knows the message: a `KU` node of its normal form
  have hK : 0 < stateAt ex j (kFactG (m.cls T.sig.equations)) := by
    apply hpf
    rw [hg]
    exact pfacts_mem (by simp [kFactG]) rfl
  have hkn := k_knows hfrag hv j _ hK m rfl
  obtain ⟨dg1, pool1, hi1, hI1, hx1, hrf1, hku1⟩ :=
    R.realise h0 hkn dg pool hs.ainv hs.inv hs.resO hs.resF
  have hg1 : AInv ND T dg1 pool1 ∧ AExt dg dg1 pool pool1 := ⟨hi1, hx1⟩
  obtain ⟨ns1, hpre1⟩ := hg1.2.prefix
  let o := nfc hE m
  have hocls : o.cls T.sig.equations = m.cls T.sig.equations := nfc_cls hE m
  have hob : o.Built T.sig := by obtain ⟨i, hk⟩ := hku1; exact hg1.1.built i o (.inl hk)
  have hnfm : NFm T.sig o := nfc_nfm hE ⟨o, hocls, hob⟩
  have hoirr : IrrM T.sig o := hnfm.2.1
  have hocn : cn (sigSyms T.sig) o = o := hnfm.2.2
  let g : GInst FN PN :=
    ⟨.isend, [⟨"KU", true, [o]⟩], [⟨"K", false, [o]⟩], [⟨"In", false, [o]⟩]⟩
  let src := [kuSrc dg1 o]
  have hsrcc : dg1.conc (kuSrc dg1 o) = some ⟨"KU", true, [o]⟩ := kuSrc_spec hku1
  have ok : NodeOk ND T dg1 g src := sendNodeOk h0 hob hoirr hocn hku1
  obtain ⟨hinv, hinvI⟩ := aInv_add_other_inv R.inv_other hg1.1 hI1 ok (by exact id) (by simp [g])
    (by simp [g])
    (by
      intro v c hv
      cases v with
      | zero =>
        simp [src] at hv; subst hv
        intro hc
        obtain ⟨n', hn'⟩ := hg1.1.poolFr _ hc
        rw [hsrcc] at hn'; simp at hn'
      | succ v => simp [src] at hv)
  let dg2 := addNode dg1 g src
  have hpre2 : dg2.nodes = dg1.nodes ++ [g] := rfl
  have hpre : dg2.nodes = dg.nodes ++ (ns1 ++ [g]) := by rw [hpre2, hpre1, List.append_assoc]
  have hlen1 : dg.nodes.length ≤ dg1.nodes.length := by rw [hpre1]; simp
  have hlen2 : dg2.nodes.length = dg1.nodes.length + 1 := by simp [dg2, addNode]
  let s0 : Nat × Nat := (dg1.nodes.length, 0)
  have hc0 : dg2.conc s0 = some ⟨"In", false, [o]⟩ := by
    simp [dg2, s0, DGraph.conc, addNode_node_len, g]
  have hold : ∀ t ∈ avail, t.1 < dg.nodes.length := by
    intro t ht
    obtain ⟨f, hf, _⟩ := hs.availLin t ht
    exact conc_lt hf
  have hIn0 : factAt T.sig.equations dg2 s0 = some ⟨"In", false, [m.cls _]⟩ := by
    simp [factAt, hc0, Fact.cls, hocls]
  have hslots : slotFacts T.sig.equations dg2 (avail ++ [s0]) =
      slotFacts T.sig.equations dg avail ++ [⟨"In", false, [m.cls _]⟩] := by
    rw [show slotFacts T.sig.equations dg2 (avail ++ [s0]) =
        slotFacts T.sig.equations dg2 avail ++ slotFacts T.sig.equations dg2 [s0] by
      simp [slotFacts, List.filterMap_append]]
    rw [slotFacts_prefix hpre (fun t ht => by obtain ⟨f, hf, _⟩ := hs.availLin t ht; exact ⟨f, hf⟩)]
    simp [slotFacts, hIn0]
  have hkd_mono : ∀ a, HasKD dg a → HasKD dg2 a := fun a ⟨i, h⟩ => ⟨i, kdConc_prefix hpre h⟩
  have hku_mono : ∀ a, HasKU dg1 a → HasKU dg2 a := fun a ⟨i, h⟩ => ⟨i, kuConc_mono g src h⟩
  -- the edges of the longer graph do not use the slots
  have hedges : ∀ e ∈ dg2.edges, e ∈ dg.edges ∨ (∃ f, dg2.conc e.1 = some f ∧ f.persistent = true) ∨
      e.1 ∈ pool := by
    intro e he
    rcases mem_addNode_edges he with he | ⟨v, hv, _⟩
    · obtain ⟨_, ⟨es, hes, hes2⟩, _⟩ := hg1.2
      rw [hes] at he
      rcases List.mem_append.1 he with he | he
      · exact .inl he
      · rcases hes2 e he with ⟨f, hf, hpf'⟩ | ⟨hp1, _⟩
        · exact .inr (.inl ⟨f, conc_prefix hpre2 hf, hpf'⟩)
        · exact .inr (.inr hp1)
    · cases v with
      | zero =>
        simp [src] at hv
        rw [← hv]
        exact .inr (.inl ⟨_, conc_prefix hpre2 hsrcc, rfl⟩)
      | succ v => simp [src] at hv
  refine ⟨dg2, pool1, avail ++ [s0], P ++ [(j + 1, dg1.nodes.length + 1)],
    ⟨hinv, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hinvI⟩⟩
  · rw [List.nodup_append]
    refine ⟨hs.availNodup, List.nodup_cons.2 ⟨List.not_mem_nil, List.nodup_nil⟩, ?_⟩
    intro a ha b hb
    simp only [List.mem_singleton] at hb
    subst hb
    intro e; subst e
    have := hold _ ha; simp [s0] at this; omega
  · intro t ht
    rcases List.mem_append.1 ht with ht | ht
    · exact fun h => hs.availPool t ht (hg1.2.sub t h)
    · simp only [List.mem_singleton] at ht; subst ht
      intro h
      obtain ⟨n', hn'⟩ := hg1.1.poolFr _ h
      have := conc_lt hn'; simp [s0] at this
  · intro t ht
    rcases List.mem_append.1 ht with ht | ht
    · obtain ⟨f, hf, h1, h2⟩ := hs.availLin t ht
      exact ⟨f, conc_prefix hpre hf, h1, h2⟩
    · simp only [List.mem_singleton] at ht; subst ht
      exact ⟨_, hc0, rfl, by intro m' hm; simp at hm; rw [hm]; exact hob⟩
  · intro t ht e he
    rcases List.mem_append.1 ht with ht | ht
    · obtain ⟨f, hf, hlin, _⟩ := hs.availLin t ht
      rcases hedges e he with he | ⟨f', hf', hp'⟩ | hp'
      · exact hs.availUnused t ht e he
      · intro heq; rw [heq, conc_prefix hpre hf] at hf'; cases hf'; rw [hlin] at hp'; cases hp'
      · intro heq; rw [heq] at hp'; exact hs.availPool t ht hp'
    · simp only [List.mem_singleton] at ht; subst ht
      intro heq
      rcases mem_addNode_edges he with he | ⟨v, hv, _⟩
      · obtain ⟨_, f, hf, _⟩ := hg1.1.normal.dg1 e he
        have := conc_lt hf
        rw [heq] at this; simp [s0] at this
      · cases v with
        | zero =>
          simp [src] at hv
          have := conc_lt hsrcc
          rw [hv, heq] at this; simp [s0] at this
        | succ v => simp [src] at hv
  · intro F hF
    rw [hstate, state_after_step, hg, hslots, ofList_append', ← hs.linear F hF]
    dsimp only
    have h0' : Semantics.Multiset.ofList (List.filter (fun f => !f.persistent)
        [(⟨"K", true, [m.cls T.sig.equations]⟩ : GFact FN PN T.sig.equations)]) F = 0 := by
      simp [ofList_nil']
    rw [h0']
    omega
  · intro F hF hK hpos
    rw [hstate, state_persistent hF, hg] at hpos
    dsimp only at hpos
    have h3 : Semantics.Multiset.ofList ([⟨"In", false, [m.cls _]⟩] : List (GFact FN PN T.sig.equations)) F = 0 := by
      apply ofList_zero_of_not_mem
      intro hm; simp only [List.mem_singleton] at hm; rw [hm] at hF; cases hF
    obtain ⟨c, f, hc, hfc⟩ := hs.persistent F hF hK (by omega)
    exact ⟨c, f, conc_prefix hpre hc, hfc⟩
  · intro o' ho'
    rcases (outsBefore_succ hp _).1 ho' with ho' | ho'
    · obtain ⟨nn, h2, h3, h1⟩ := hs.resO o' ho'
      refine ⟨nn, h2, h3, ?_⟩
      rcases h1 with h1 | h1 | h1
      · exact .inl (hkd_mono _ h1)
      · exact .inr (.inl (hku_mono _ (hg1.2.hasKU h1)))
      · exact .inr (.inr h1)
    · rw [hg] at ho'; simp at ho'
  · intro n' hn'
    rcases (freshBefore_succ hp n').1 hn' with hn' | ⟨hl', _⟩
    · rcases hrf1 n' hn' with h1 | ⟨t, ht, hc⟩
      · exact .inl (hku_mono _ h1)
      · exact .inr ⟨t, ht, conc_prefix hpre2 hc⟩
    · rw [hg] at hl'; simp at hl'
  · intro i g' hg' hf
    rcases addNode_node dg1 g src hg' with ⟨hi1, h1⟩ | ⟨_, rfl⟩
    · by_cases hi : i < dg.nodes.length
      · have h1' : dg.nodes[i]? = some g' := by rw [hpre1, List.getElem?_append_left hi] at h1; exact h1
        obtain ⟨k, hk, q, n', hq⟩ := hs.fresh i g' h1' hf
        exact ⟨k, by omega, q, n', hq⟩
      · exact absurd hf (hg1.2.not_fresh h1 (by omega))
    · cases hf
  · exact incN_append P _ _ hs.pairsInc (fun q hq => by
      obtain ⟨_, h2, _, h4⟩ := hs.pairsBound q hq; exact ⟨by omega, by omega⟩)
  · intro q hq
    rcases List.mem_append.1 hq with hq | hq
    · obtain ⟨h1, h2, h3, h4⟩ := hs.pairsBound q hq
      exact ⟨h1, by omega, h3, by rw [hlen2]; omega⟩
    · simp only [List.mem_singleton] at hq; subst hq
      exact ⟨by omega, Nat.le_refl _, by omega, by rw [hlen2]; exact Nat.le_refl _⟩
  · intro k F hF h1 h2 hat
    by_cases hk : k = j + 1
    · subst hk; exact ⟨_, List.mem_append_right _ (List.mem_singleton_self _)⟩
    · obtain ⟨k', hk'⟩ := hs.pairsBook k F hF h1 (by omega) hat
      exact ⟨k', List.mem_append_left _ hk'⟩
  · intro k' F hF hidx hat
    have hidx' := hidx
    simp only [idx, DGraph.trace, List.length_map, hlen2] at hidx'
    by_cases hk : k' ≤ dg.nodes.length
    · rw [trace_at_prefix hpre _ hidx'.1 hk] at hat
      obtain ⟨k, hm⟩ := hs.pairsDG k' F hF ⟨hidx'.1, by simpa [DGraph.trace] using hk⟩ hat
      exact ⟨k, List.mem_append_left _ hm⟩
    · by_cases hk1 : k' ≤ dg1.nodes.length
      · rw [trace_at_prefix hpre2 _ (by omega) hk1] at hat
        exact absurd (trace_att hg1.2 _ (by omega) F hat) hF
      · have : k' = dg1.nodes.length + 1 := by omega
        subst this
        exact ⟨j + 1, List.mem_append_right _ (List.mem_singleton_self _)⟩
  · intro k k' hm F hF
    rcases List.mem_append.1 hm with hm | hm
    · obtain ⟨_, _, h3, h4⟩ := hs.pairsBound _ hm
      rw [trace_at_prefix hpre _ h3 h4]
      exact hs.pairsFacts k k' hm F hF
    · simp only [List.mem_singleton, Prod.mk.injEq] at hm
      obtain ⟨rfl, rfl⟩ := hm
      rw [trace_at_step hp, hg]
      simp only [Trace.at, DGraph.trace, dg2, addNode, List.map_append, Nat.add_sub_cancel,
        List.length_map, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.map_cons,
        List.map_nil, List.getElem?_cons_zero, Option.getD_some, g]
      simp [Fact.cls, hocls]

end Tamarin.Cert.NormalForm
