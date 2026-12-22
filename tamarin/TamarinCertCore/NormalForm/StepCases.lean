/-
  The cases of a book step.

  `step_cases` sorts a ground instance of the theory's rules, the book's message deduction
  rules and Fresh by its rule, for every signature (`mdr_cases`). `simInv_freshK`: the book's `FreshK` takes an `Fr` fact; in the
  graph its slot moves to the attacker's pool.
-/
import TamarinCertCore.NormalForm.StepK

namespace Tamarin.Cert.NormalForm

open Tamarin.Semantics Tamarin.Cert

set_option linter.unusedSimpArgs false

variable {FN PN : Type} [PubConst PN] [DecidableEq FN] [DecidableEq PN] {ND : NDSpec}
variable {R0 : List Semantics.Rule} {I : DGraph FN PN → Prop}

omit [DecidableEq FN] [DecidableEq PN] in
/-- **The cases of a step** of the book's semantics, for every signature: a protocol rule,
    `Out`, `In`, `FreshK`, a rule of the attacker's knowledge alone (`mdr_cases`), Fresh. -/
theorem step_cases {T : Theory} {g : GroundRuleInstance FN PN T.sig.equations}
    (h : IsGroundInstance T.sig ((R0 ++ messageDeductionRules T.sig) ++ [freshRule]) g) :
    (∃ ru ∈ R0, ∃ θ : Semantics.GSubst FN PN, θ.RespectsSorts T.sig ∧
      g = ru.inst _ θ) ∨
    (∃ (m : Msg FN PN) (θ : Semantics.GSubst FN PN), m.Built T.sig ∧ θ.RespectsSorts T.sig ∧
      g = ⟨[⟨"Out", false, [m.cls _]⟩], [], [⟨"K", true, [m.cls _]⟩]⟩) ∨
    (∃ (m : Msg FN PN) (θ : Semantics.GSubst FN PN), m.Built T.sig ∧ θ.RespectsSorts T.sig ∧
      g = ⟨[⟨"K", true, [m.cls _]⟩], [⟨"K", false, [m.cls _]⟩], [⟨"In", false, [m.cls _]⟩]⟩) ∨
    (∃ n : FN, g = ⟨[⟨"Fr", false, [Msg.cls _ (Term.fresh n)]⟩], [], [⟨"K", true, [Msg.cls _ (Term.fresh n)]⟩]⟩) ∨
    (g.actions = [] ∧ (∀ f ∈ g.premises, f.name = "K" ∧ f.persistent = true) ∧
      (∀ f ∈ g.conclusions, f.name = "K" ∧ f.persistent = true)) ∨
    (∃ n : FN, g = ⟨[], [], [⟨"Fr", false, [Msg.cls _ (Term.fresh n)]⟩]⟩) := by
  obtain ⟨ru, hru, θ, hθ, rfl⟩ := h
  have hb : (θ ⟨"x", .msg⟩).Built T.sig := hθ ⟨"x", .msg⟩
  simp only [List.mem_append, List.mem_singleton] at hru
  rcases hru with (hru | hru) | rfl
  · exact .inl ⟨ru, hru, θ, hθ, rfl⟩
  · rcases mdr_cases hru with rfl | rfl | rfl | ⟨ha, hp, hc⟩
    · exact .inr (.inl ⟨θ ⟨"x", .msg⟩, θ, hb, hθ, by simp [Rule.inst, outRule, Fact.inst, deductionVarX, Term.inst_var, Term.inst_pub, Term.inst_app]⟩)
    · exact .inr (.inr (.inl ⟨θ ⟨"x", .msg⟩, θ, hb, hθ, by
        simp [Rule.inst, inRule, Fact.inst, deductionVarX, Term.inst_var, Term.inst_pub, Term.inst_app]⟩))
    · obtain ⟨n, hn⟩ := hθ ⟨"x", .fresh⟩
      exact .inr (.inr (.inr (.inl ⟨n, by simp [Rule.inst, freshKRule, Fact.inst, Term.inst_var, Term.inst_pub, Term.inst_app, hn]⟩)))
    · refine .inr (.inr (.inr (.inr (.inl ⟨by simp [Rule.inst, ha], ?_, ?_⟩))))
      · simp only [Rule.inst, List.mem_map]
        rintro _ ⟨fa, hfa, rfl⟩
        obtain ⟨u, rfl⟩ := hp fa hfa
        simp [Fact.inst]
      · simp only [Rule.inst, List.mem_map]
        rintro _ ⟨fa, hfa, rfl⟩
        obtain ⟨u, rfl⟩ := hc fa hfa
        simp [Fact.inst]
  · obtain ⟨n, hn⟩ := hθ ⟨"x", .fresh⟩
    exact .inr (.inr (.inr (.inr (.inr ⟨n, by simp [Rule.inst, freshRule, Fact.inst, Term.inst_var, Term.inst_pub, Term.inst_app, hn]⟩))))

/-- A slot's fact, of messages over the signature, is the canonical representative of its
    class. -/
theorem slot_canon {T : Theory} (hE : EqFacts FN PN T.sig) {dg : DGraph FN PN} (hn : dg.NormalCore ND T)
    {s : Nat × Nat} {F : GFact FN PN T.sig.equations} (h : factAt T.sig.equations dg s = some F)
    (hb : ∀ f, dg.conc s = some f → ∀ m ∈ f.args, m.Built T.sig) :
    dg.conc s = some (canonFact hE F) := by
  simp only [factAt, Option.map_eq_some_iff] at h
  obtain ⟨f, hf, rfl⟩ := h
  rw [hf]
  congr 1
  refine (canonFact_of_nfm hE ?_).symm
  intro m hm
  have hb' := hb f hf m hm
  simp only [DGraph.conc, Option.bind_eq_some_iff] at hf
  obtain ⟨g, hg, hgc⟩ := hf
  have hmem : f ∈ g.premises ++ g.actions ++ g.conclusions := by simp [List.mem_of_getElem? hgc]
  exact ⟨hb', hn.n1 g (List.mem_of_getElem? hg) f hmem m hm,
    cn_of_node hn.toIsDGMod (List.mem_of_getElem? hg) hmem hm⟩

/-- `slot_canon` for a slot of the linear state. -/
theorem slot_canon_avail {T : Theory} (hE : EqFacts FN PN T.sig)
    {ex : Semantics.Execution FN PN T.sig.equations} {j : Nat}
    {dg : DGraph FN PN} {pool avail P : List (Nat × Nat)} (hs : SimInv ND T I ex j dg pool avail P)
    {s : Nat × Nat} (hsl : s ∈ avail) {F : GFact FN PN T.sig.equations}
    (h : factAt T.sig.equations dg s = some F) : dg.conc s = some (canonFact hE F) := by
  refine slot_canon hE hs.ainv.normal h (fun f hf => ?_)
  obtain ⟨f', hf', _, hb⟩ := hs.availLin s hsl
  rw [hf] at hf'; cases hf'
  exact hb

omit [DecidableEq FN] [DecidableEq PN] in
/-- A linear fact of the state has a slot. -/
theorem slot_of_state {T : Theory} {ex : Semantics.Execution FN PN T.sig.equations} {j : Nat}
    {dg : DGraph FN PN} {pool avail P : List (Nat × Nat)} (hs : SimInv ND T I ex j dg pool avail P)
    {F : GFact FN PN T.sig.equations} (hF : F.persistent = false) (hpos : 0 < stateAt ex j F) :
    ∃ s ∈ avail, factAt T.sig.equations dg s = some F := by
  rw [hs.linear F hF] at hpos
  have := ofList_pos_iff.1 hpos
  simp only [slotFacts, List.mem_filterMap] at this
  exact this

/-- **`FreshK`**: the slot of the `Fr` fact moves to the attacker's pool. -/
theorem simInv_freshK {T : Theory} (hsig : RewriteRoots T.sig)
    (hE : EqFacts FN PN T.sig) {ex : Semantics.Execution FN PN T.sig.equations}
    (hv : ex.Valid T.sig (R0 ++ messageDeductionRules T.sig)) {j : Nat} {dg : DGraph FN PN} {pool avail P : List (Nat × Nat)}
    (hs : SimInv ND T I ex j dg pool avail P) {p : GroundRuleInstance FN PN T.sig.equations × Semantics.State FN PN T.sig.equations}
    (hp : ex.seq[j]? = some p) {n : FN}
    (hg : p.1 = ⟨[⟨"Fr", false, [Msg.cls _ (Term.fresh n)]⟩], [], [⟨"K", true, [Msg.cls _ (Term.fresh n)]⟩]⟩) :
    ∃ pool' avail', SimInv ND T I ex (j + 1) dg pool' avail' P := by
  obtain ⟨⟨_, hS', hsub, _⟩, heq⟩ := steps_at hv.2.1 hp
  let Fr : GFact FN PN T.sig.equations := ⟨"Fr", false, [Msg.cls _ (Term.fresh n)]⟩
  have hpos : 0 < stateAt ex j Fr := by
    have := hsub Fr
    rw [hg] at this
    simp only [lfacts, List.filter_cons, Bool.not_false, ↓reduceIte, List.filter_nil, Fr] at this
    rw [ofList_cons', ind_pos rfl, ofList_nil'] at this
    exact Nat.lt_of_lt_of_le (by decide) this
  obtain ⟨sl, hsl, hslF⟩ := slot_of_state hs rfl hpos
  have hconc := slot_canon_avail hE hs hsl hslF
  have hcanon : canonFact hE Fr = ⟨"Fr", false, [.fresh n]⟩ :=
    canonFact_of_nfm hE (F := ⟨"Fr", false, [.fresh n]⟩) (fun m hm => by
      simp only [List.mem_singleton] at hm; subst hm
      exact ⟨.fresh n, irrM_fresh hsig n, cn_fresh _ _⟩)
  rw [hcanon] at hconc
  have hstate : ∀ F, stateAt ex (j + 1) F =
      ((stateAt ex j).diff (lfacts p.1.premises)).union (Semantics.Multiset.ofList p.1.conclusions) F := by
    intro F; rw [heq, hS']
  have hmem_erase : ∀ t ∈ avail.erase sl, t ∈ avail ∧ t ≠ sl := by
    intro t ht
    refine ⟨List.mem_of_mem_erase ht, ?_⟩
    rintro rfl
    exact (List.Nodup.not_mem_erase hs.availNodup) ht
  have hcls_fresh : ∀ n' : FN, Msg.cls T.sig.equations (Term.fresh n' : Msg FN PN) = Msg.cls _ (Term.fresh n) →
      n' = n := by
    intro n' h
    exact fresh_inj_cls hE hsig h
  refine ⟨sl :: pool, avail.erase sl, ⟨⟨hs.ainv.normal, hs.ainv.built, ?_, ?_, ?_⟩,
    hs.availNodup.erase sl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hs.pairsInc, ?_, ?_,
    hs.pairsDG, hs.pairsFacts, hs.inv⟩⟩
  · intro t ht
    rcases List.mem_cons.1 ht with rfl | ht
    · exact ⟨n, hconc⟩
    · exact hs.ainv.poolFr t ht
  · intro t ht e he
    rcases List.mem_cons.1 ht with rfl | ht
    · exact hs.availUnused _ hsl e he
    · exact hs.ainv.poolUnused t ht e he
  · exact List.nodup_cons.2 ⟨hs.availPool sl hsl, hs.ainv.poolNodup⟩
  · intro t ht
    obtain ⟨h1, h2⟩ := hmem_erase t ht
    simp only [List.mem_cons, not_or]
    exact ⟨h2, hs.availPool t h1⟩
  · intro t ht; exact hs.availLin t (hmem_erase t ht).1
  · intro t ht; exact hs.availUnused t (hmem_erase t ht).1
  · intro F hF
    rw [hstate, state_after_step, hg]
    have h1 := hs.linear F hF
    have h2 := ofList_erase_slot dg hs.availNodup hsl hslF F
    simp only [Fr] at h2
    have h3 : Semantics.Multiset.ofList ([⟨"K", true, [Msg.cls _ (Term.fresh n)]⟩] : List (GFact FN PN T.sig.equations)) F = 0 := by
      apply ofList_zero_of_not_mem
      intro hm
      simp only [List.mem_singleton] at hm
      rw [hm] at hF; cases hF
    dsimp only
    simp only [List.filter_cons, Bool.not_false, ↓reduceIte, List.filter_nil]
    rw [h3, ofList_cons', ofList_nil']
    omega
  · intro F hF hK hpos
    rw [hstate, state_persistent hF, hg] at hpos
    dsimp only at hpos
    have h3 : Semantics.Multiset.ofList ([⟨"K", true, [Msg.cls _ (Term.fresh n)]⟩] : List (GFact FN PN T.sig.equations)) F = 0 := by
      apply ofList_zero_of_not_mem
      intro hm
      simp only [List.mem_singleton] at hm
      rw [hm] at hK; exact hK rfl
    exact hs.persistent F hF hK (by omega)
  · intro o ho
    rcases (outsBefore_succ hp _).1 ho with ho | ho
    · exact hs.resO o ho
    · rw [hg] at ho; simp at ho
  · intro n' hn'
    rcases (freshBefore_succ hp n').1 hn' with hn' | ⟨hl, _⟩
    · rcases hs.resF n' hn' with h | ⟨t, ht, hc⟩
      · exact .inl h
      · exact .inr ⟨t, List.mem_cons_of_mem _ ht, hc⟩
    · rw [hg] at hl
      simp only [List.mem_singleton, Semantics.Fact.mk.injEq, List.cons.injEq, and_true, true_and] at hl
      rw [hcls_fresh n' hl]
      exact .inr ⟨sl, List.mem_cons_self .., hconc⟩
  · intro i g' hg' hf
    obtain ⟨k, hk, q, n', hq⟩ := hs.fresh i g' hg' hf
    exact ⟨k, by omega, q, n', hq⟩
  · intro q hq
    obtain ⟨h1, h2, h3, h4⟩ := hs.pairsBound q hq
    exact ⟨h1, by omega, h3, h4⟩
  · intro k F hF h1 h2 hat
    by_cases hk : k = j + 1
    · subst hk
      rw [trace_at_step hp, hg] at hat
      simp at hat
    · exact hs.pairsBook k F hF h1 (by omega) hat

end Tamarin.Cert.NormalForm
