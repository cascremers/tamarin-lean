/-
  The `Out` step.

  The book's `Out` rule takes an `Out(c)` fact and gives the attacker `!K(c)`. In the graph the
  slot of `Out(c)` is used by an `irecv` node concluding `KD` of the normal form `o` of `c`, if
  `o` has a fresh name or a private symbol and neither `KD(o)` nor `KU(o)` exists yet
  (ForbiddenKD, unique `KD`, `KD` before `KU`); otherwise the slot is dropped. Either way the
  attacker's resources cover `c` (`simInv_out`).
-/
import TamarinCertCore.NormalForm.StepFresh

namespace Tamarin.Cert.NormalForm

open Tamarin.Semantics Tamarin.Cert

set_option linter.unusedSimpArgs false

variable {FN PN : Type} [PubConst PN] [DecidableEq FN] [DecidableEq PN] {ND : NDSpec}
variable {R0 : List Semantics.Rule} {I : DGraph FN PN → Prop}

/-- **The `Out` step.** -/
theorem simInv_out {T : Theory} (hE : EqFacts FN PN T.sig) (hK : KeptByOther ND T I) {ex : Semantics.Execution FN PN T.sig.equations}
    (hv : ex.Valid T.sig (R0 ++ messageDeductionRules T.sig)) {j : Nat} {dg : DGraph FN PN} {pool avail P : List (Nat × Nat)}
    (hs : SimInv ND T I ex j dg pool avail P) {p : GroundRuleInstance FN PN T.sig.equations × Semantics.State FN PN T.sig.equations}
    (hp : ex.seq[j]? = some p) {m : Msg FN PN} {θ0 : Semantics.GSubst FN PN} (h0 : θ0.RespectsSorts T.sig)
    (hg : p.1 = ⟨[⟨"Out", false, [m.cls _]⟩], [], [⟨"K", true, [m.cls _]⟩]⟩) :
    ∃ dg' avail', SimInv ND T I ex (j + 1) dg' pool avail' P := by
  obtain ⟨⟨_, hS', hsub, _⟩, heq⟩ := steps_at hv.2.1 hp
  have hstate : ∀ F, stateAt ex (j + 1) F =
      ((stateAt ex j).diff (lfacts p.1.premises)).union (Semantics.Multiset.ofList p.1.conclusions) F := by
    intro F; rw [heq, hS']
  -- the slot of `Out(c)`
  have hpos : 0 < stateAt ex j ⟨"Out", false, [m.cls T.sig.equations]⟩ := by
    have := hsub ⟨"Out", false, [m.cls T.sig.equations]⟩
    rw [hg] at this
    simp only [lfacts, List.filter_cons, Bool.not_false, ↓reduceIte, List.filter_nil] at this
    rw [ofList_cons', ind_pos rfl, ofList_nil'] at this
    exact Nat.lt_of_lt_of_le (by decide) this
  obtain ⟨sl, hsl, hslF⟩ := slot_of_state hs rfl hpos
  have hconc := slot_canon_avail hE hs hsl hslF
  let o := nfc hE m
  have hcanon : canonFact hE (⟨"Out", false, [m.cls T.sig.equations]⟩ : GFact FN PN T.sig.equations) =
      ⟨"Out", false, [o]⟩ := by
    simp [canonFact, o, nfc]
  rw [hcanon] at hconc
  have hob : o.Built T.sig := by
    obtain ⟨f, hf, _, hb⟩ := hs.availLin sl hsl
    rw [hconc] at hf; cases hf
    exact hb o (by simp)
  have hnfm : NFm T.sig o := nfc_nfm hE ⟨o, nfc_cls hE m, hob⟩
  have hoirr : IrrM T.sig o := hnfm.2.1
  have hocn : cn (sigSyms T.sig) o = o := hnfm.2.2
  have hmem_erase : ∀ t ∈ avail.erase sl, t ∈ avail ∧ t ≠ sl := by
    intro t ht
    refine ⟨List.mem_of_mem_erase ht, ?_⟩
    rintro rfl
    exact (List.Nodup.not_mem_erase hs.availNodup) ht
  -- the linear state after the step
  have hlinear : ∀ F : GFact FN PN T.sig.equations, F.persistent = false →
      stateAt ex (j + 1) F + ind ((⟨"Out", false, [m.cls T.sig.equations]⟩ : GFact FN PN T.sig.equations) = F) =
        stateAt ex j F := by
    intro F hF
    rw [hstate, state_after_step, hg]
    dsimp only
    have h3 : Semantics.Multiset.ofList ([⟨"K", true, [m.cls _]⟩] : List (GFact FN PN T.sig.equations)) F = 0 := by
      apply ofList_zero_of_not_mem
      intro hm; simp only [List.mem_singleton] at hm; rw [hm] at hF; cases hF
    simp only [List.filter_cons, Bool.not_false, ↓reduceIte, List.filter_nil]
    rw [h3, ofList_cons', ofList_nil']
    have := ofList_erase_slot dg hs.availNodup hsl hslF F
    have h1 := hs.linear F hF
    omega
  have hpersistent : ∀ F : GFact FN PN T.sig.equations, F.persistent = true → F.name ≠ "K" →
      0 < stateAt ex (j + 1) F → 0 < stateAt ex j F := by
    intro F hF hK hpos'
    rw [hstate, state_persistent hF, hg] at hpos'
    dsimp only at hpos'
    have h3 : Semantics.Multiset.ofList ([⟨"K", true, [m.cls _]⟩] : List (GFact FN PN T.sig.equations)) F = 0 := by
      apply ofList_zero_of_not_mem
      intro hm; simp only [List.mem_singleton] at hm; rw [hm] at hK; exact hK rfl
    omega
  -- the classes sent: those before, and `c`
  have houts : ∀ o', outsBefore ex (j + 1) (o'.cls T.sig.equations) →
      outsBefore ex j (o'.cls T.sig.equations) ∨ nfc hE o' = o := by
    intro o' ho'
    rcases (outsBefore_succ hp _).1 ho' with ho' | ho'
    · exact .inl ho'
    · rw [hg] at ho'
      simp only [List.mem_singleton, Semantics.Fact.mk.injEq, List.cons.injEq, and_true, true_and] at ho'
      exact .inr (show nfc hE o' = nfc hE m from congrArg (canon hE) ho')
  by_cases hnode : o.HasFreshPriv T.sig ∧ ¬ HasKD dg o ∧ ¬ HasKU dg o
  · -- an `irecv` node
    obtain ⟨hfp, hnkd, hnku⟩ := hnode
    let r : NRule := ⟨.irecv, ⟨"irecv", [outFact vx], [], [kdFact vx]⟩⟩
    have hr : r ∈ dgRules ND T := special_mem (r := irecvRule) (by simp [specialRules])
    let θ : Semantics.GSubst FN PN := fun _ => o
    let g := r.instC (sigSyms T.sig) θ
    have hgd : g = ⟨.irecv, [⟨"Out", false, [o]⟩], [], [⟨"KD", true, [o]⟩]⟩ := by
      simp [g, r, NRule.instC, Semantics.Fact.instC, outFact, kdFact, vx, Term.inst_var, Term.inst_pub, Term.inst_app, θ, hocn]
    have ok : NodeOk ND T dg g [sl] := by
      refine ⟨?_, ?_, by simp [hgd], ?_, ?_, ?_, ?_, ?_, ?_⟩
      · obtain ⟨r', hr', θ', h1, he⟩ := inst_of_vars (T := T) hr (θ := θ) h0
          (fun v hv => by
            simp [ruleVars, r, outFact, kdFact, vx, Term.vars_var, Term.vars_pub, Term.vars_app] at hv
            subst hv
            exact hob)
        exact ⟨r', hr', θ', h1, he⟩
      · rw [hgd]; intro fa hfa m' hm
        simp at hfa; rcases hfa with rfl | rfl <;> simp at hm <;> rw [hm] <;> exact hoirr
      · intro v c hv
        rw [hgd]
        cases v with
        | zero => simp at hv; subst hv; simpa using hconc
        | succ v => simp at hv
      · intro v c hv _
        cases v with
        | zero =>
          simp at hv; subst hv
          refine ⟨hs.availUnused _ hsl, fun v' hv' => ?_⟩
          cases v' with
          | zero => rfl
          | succ _ => simp at hv'
        | succ v => simp at hv
      · intro h; rw [hgd] at h; cases h
      · intro m' hm; rw [hgd] at hm; simp at hm
      · intro m' hm; rw [hgd] at hm; simp at hm; subst hm
        exact ⟨fun i h => hnkd ⟨i, h⟩, fun i h => hnku ⟨i, h⟩, hfp⟩
      · intro m' hm; rw [hgd] at hm; simp at hm
    obtain ⟨hinv, hinvI⟩ := aInv_add_other_inv hK hs.ainv hs.inv ok (by rw [hgd]; exact id) (by intro m'; rw [hgd]; simp)
      (by intro m' hm; rw [hgd] at hm; simp at hm; subst hm; exact hob)
      (by intro v c hv; cases v with
        | zero => simp at hv; subst hv; exact hs.availPool _ hsl
        | succ v => simp at hv)
    have hpre : (addNode dg g [sl]).nodes = dg.nodes ++ [g] := rfl
    have hlen' : (addNode dg g [sl]).nodes.length = dg.nodes.length + 1 := by simp [addNode]
    have hkd_new : HasKD (addNode dg g [sl]) o := ⟨dg.nodes.length, g, addNode_node_len dg g [sl], by rw [hgd]⟩
    refine ⟨addNode dg g [sl], avail.erase sl, ⟨hinv, hs.availNodup.erase sl, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, hs.pairsInc, ?_, ?_, ?_, ?_, hinvI⟩⟩
    · intro t ht; exact hs.availPool t (hmem_erase t ht).1
    · intro t ht
      obtain ⟨f, hf, h1, h2⟩ := hs.availLin t (hmem_erase t ht).1
      exact ⟨f, conc_prefix hpre hf, h1, h2⟩
    · intro t ht e he
      obtain ⟨h1, h2⟩ := hmem_erase t ht
      rcases mem_addNode_edges he with he | ⟨v, hv, _⟩
      · exact hs.availUnused t h1 e he
      · cases v with
        | zero => simp at hv; rw [← hv]; exact fun h => h2 h.symm
        | succ v => simp at hv
    · intro F hF
      have h1 := hlinear F hF
      have h2 := ofList_erase_slot dg hs.availNodup hsl hslF F
      rw [slotFacts_prefix hpre (fun t ht => by
        obtain ⟨f, hf, _⟩ := hs.availLin t (hmem_erase t ht).1; exact ⟨f, hf⟩)]
      have h3 := hs.linear F hF
      omega
    · intro F hF hK hpos'
      obtain ⟨c, f, hc, hfc⟩ := hs.persistent F hF hK (hpersistent F hF hK hpos')
      exact ⟨c, f, conc_prefix hpre hc, hfc⟩
    · intro o' ho'
      rcases houts o' ho' with ho' | ho'
      · obtain ⟨nn, h2, h3, h1⟩ := hs.resO o' ho'
        refine ⟨nn, h2, h3, ?_⟩
        rcases h1 with ⟨i, hk⟩ | ⟨i, hk⟩ | h1
        · exact .inl ⟨i, kdConc_mono g _ hk⟩
        · exact .inr (.inl ⟨i, kuConc_mono g _ hk⟩)
        · exact .inr (.inr h1)
      · exact ⟨o, hnfm, ho' ▸ nfc_eqE hE o', .inl hkd_new⟩
    · intro n' hn'
      rcases (freshBefore_succ hp n').1 hn' with hn' | ⟨hl', _⟩
      · rcases hs.resF n' hn' with ⟨i, hk⟩ | ⟨t, ht, hc⟩
        · exact .inl ⟨i, kuConc_mono g _ hk⟩
        · exact .inr ⟨t, ht, conc_prefix hpre hc⟩
      · rw [hg] at hl'; simp at hl'
    · intro i g' hg' hf
      rcases addNode_node dg g [sl] hg' with ⟨_, h1⟩ | ⟨_, rfl⟩
      · obtain ⟨k, hk, q, n', hq⟩ := hs.fresh i g' h1 hf
        exact ⟨k, by omega, q, n', hq⟩
      · rw [hgd] at hf; cases hf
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
  · -- the slot is dropped
    refine ⟨dg, avail.erase sl, ⟨hs.ainv, hs.availNodup.erase sl, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, hs.pairsInc, ?_, ?_, hs.pairsDG, hs.pairsFacts, hs.inv⟩⟩
    · intro t ht; exact hs.availPool t (hmem_erase t ht).1
    · intro t ht; exact hs.availLin t (hmem_erase t ht).1
    · intro t ht; exact hs.availUnused t (hmem_erase t ht).1
    · intro F hF
      have h1 := hlinear F hF
      have h2 := ofList_erase_slot dg hs.availNodup hsl hslF F
      have h3 := hs.linear F hF
      omega
    · intro F hF hK hpos'
      exact hs.persistent F hF hK (hpersistent F hF hK hpos')
    · intro o' ho'
      rcases houts o' ho' with ho' | ho'
      · exact hs.resO o' ho'
      · refine ⟨o, hnfm, ho' ▸ nfc_eqE hE o', ?_⟩
        by_cases h1 : o.HasFreshPriv T.sig
        · by_cases h2 : HasKD dg o
          · exact .inl h2
          · by_cases h3 : HasKU dg o
            · exact .inr (.inl h3)
            · exact absurd ⟨h1, h2, h3⟩ hnode
        · exact .inr (.inr h1)
    · intro n' hn'
      rcases (freshBefore_succ hp n').1 hn' with hn' | ⟨hl', _⟩
      · exact hs.resF n' hn'
      · rw [hg] at hl'; simp at hl'
    · intro i g' hg' hf
      obtain ⟨k, hk, q, n', hq⟩ := hs.fresh i g' hg' hf
      exact ⟨k, by omega, q, n', hq⟩
    · intro q hq
      obtain ⟨h1, h2, h3, h4⟩ := hs.pairsBound q hq
      exact ⟨h1, by omega, h3, h4⟩
    · intro k F hF h1 h2 hat
      by_cases hk : k = j + 1
      · subst hk; rw [trace_at_step hp, hg] at hat; simp at hat
      · exact hs.pairsBook k F hF h1 (by omega) hat

end Tamarin.Cert.NormalForm
