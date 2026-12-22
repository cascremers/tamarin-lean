/-
  The step of a protocol rule.

  A protocol rule's ground instance becomes a node of a variant of the rule (`VariantsComplete`):
  the node's facts are those of the rule under the step's values, in canonical normal form,
  which are the canonical representatives of the ground instance's facts.
  Its linear premises take slots, its persistent premises existing conclusions (`choose_src`),
  its linear conclusions become slots, and its position pairs with the book's step
  (`simInv_proto`).
-/
import TamarinCertCore.NormalForm.StepIn

namespace Tamarin.Cert.NormalForm

open Tamarin.Semantics Tamarin.Cert

set_option linter.unusedSimpArgs false

variable {FN PN : Type} [PubConst PN] [DecidableEq FN] [DecidableEq PN] {ND : NDSpec}
variable {R0 : List Semantics.Rule} {I : DGraph FN PN → Prop}

omit [PubConst PN] [DecidableEq FN] [DecidableEq PN] in
/-- What the fragment says about a protocol rule's facts. -/
theorem frag_rule {sig : Signature} {ru : Semantics.Rule} (h : ru.inFragment sig = true) :
    (∀ f ∈ ru.premises ++ ru.actions ++ ru.conclusions, ∀ t ∈ f.args, Term.declared sig t = true) ∧
    (∀ f ∈ ru.premises, f.name ≠ "Out" ∧ f.name ≠ "K") ∧
    (∀ f ∈ ru.conclusions, f.name ≠ "K" ∧ f.name ≠ "KU" ∧ f.name ≠ "KD") := by
  simp only [Rule.inFragment, Bool.and_eq_true, List.all_eq_true] at h
  refine ⟨fun f hf t ht => (declaredList_iff _ f.args).1 (h.1.1.1.1.1.1 f hf) t ht, ?_, ?_⟩
  · intro f hf
    have := h.1.1.2 f hf
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true', reservedName] at this
    refine ⟨this.1, ?_⟩
    intro hk; simp [hk] at this
  · intro f hf
    have := h.1.2 f hf
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true', reservedName] at this
    refine ⟨?_, ?_, ?_⟩ <;> intro hk <;> simp [hk] at this

omit [PubConst PN] [DecidableEq FN] [DecidableEq PN] in
/-- The slots of a node's linear conclusions. -/
theorem slotFacts_node {E : List Equation} {dg : DGraph FN PN} {i : Nat} {G : GInst FN PN}
    (hG : dg.nodes[i]? = some G) :
    ∀ (cs : List (SFact FN PN)) (k : Nat), (∀ (u : Nat) (f : SFact FN PN), cs[u]? = some f →
        G.conclusions[k + u]? = some f) →
      slotFacts E dg (((cs.zipIdx k).filter (fun q => !q.1.persistent)).map (fun q => (i, q.2))) =
        (cs.filter (fun f => !f.persistent)).map (Fact.cls E) := by
  intro cs
  induction cs with
  | nil => intro k _; simp [slotFacts]
  | cons c cs ih =>
    intro k hk
    have hc : G.conclusions[k]? = some c := by simpa using hk 0 c rfl
    have hrest := ih (k + 1) (fun u f h => by
      have := hk (u + 1) f (by simpa using h); rwa [show k + (u + 1) = k + 1 + u by omega] at this)
    have hconc : dg.conc (i, k) = some c := by simp [DGraph.conc, hG, hc]
    by_cases hp : c.persistent = true
    · simp only [List.zipIdx_cons, List.filter_cons, hp, Bool.not_true, Bool.false_eq_true,
        ↓reduceIte]
      exact hrest
    · have hp' : c.persistent = false := by simpa using hp
      simp only [List.zipIdx_cons, List.filter_cons, hp', Bool.not_false, ↓reduceIte, List.map_cons]
      rw [slotFacts_cons _ _ _ (F := c.cls E) (by simp [factAt, hconc]), hrest]

omit [PubConst PN] [DecidableEq FN] [DecidableEq PN] in
theorem nodup_slots_new {cs : List (SFact FN PN)} (i : Nat) :
    (((cs.zipIdx 0).filter (fun q => !q.1.persistent)).map (fun q => (i, q.2))).Nodup := by
  have h1 : (((cs.zipIdx 0).filter (fun q => !q.1.persistent)).map Prod.snd).Nodup := by
    apply List.Nodup.sublist (List.Sublist.map _ (List.filter_sublist))
    rw [List.zipIdx_map_snd]
    exact List.nodup_range' 1 (by decide)
  unfold List.Nodup at h1 ⊢
  rw [List.pairwise_map] at h1 ⊢
  exact h1.imp (fun hne heq => hne (by simp only [Prod.mk.injEq, true_and] at heq; exact heq))

omit [PubConst PN] [DecidableEq FN] [DecidableEq PN] in
theorem mem_slots_new {cs : List (SFact FN PN)} {i : Nat} {t : Nat × Nat}
    (ht : t ∈ ((cs.zipIdx 0).filter (fun q => !q.1.persistent)).map (fun q => (i, q.2))) :
    t.1 = i ∧ ∃ f, cs[t.2]? = some f ∧ f.persistent = false := by
  simp only [List.mem_map, List.mem_filter] at ht
  obtain ⟨q, ⟨hq, hlin⟩, rfl⟩ := ht
  refine ⟨rfl, q.1, ?_, by simpa using hlin⟩
  have := List.mem_zipIdx_iff_getElem?.1 hq
  simpa using this

omit [DecidableEq FN] [DecidableEq PN] in
/-- Filtering and mapping commute for facts whose classes and flags are those of their book
    counterparts. -/
theorem filter_map_facts {E : List Equation} {N : Semantics.Fact TheoryTerm → SFact FN PN}
    {θ : Semantics.GSubst FN PN} :
    ∀ (l : List (Semantics.Fact TheoryTerm)), (∀ fa ∈ l, (N fa).cls E = fa.inst E θ) →
      ((l.map N).filter (fun f => !f.persistent)).map (Fact.cls E) =
        (l.map (Fact.inst E θ)).filter (fun f => !f.persistent)
  | [], _ => rfl
  | fa :: l, h => by
    have h1 := h fa (List.mem_cons_self ..)
    have hrest := filter_map_facts l (fun f hf => h f (List.mem_cons_of_mem _ hf))
    have hp : (N fa).persistent = (fa.inst E θ).persistent := congrArg Semantics.Fact.persistent h1
    by_cases hpf : (N fa).persistent = true
    · have : (fa.inst E θ).persistent = true := hp ▸ hpf
      simp_all [List.filter_cons]
    · have h3 : (N fa).persistent = false := by simpa using hpf
      have h4 : (fa.inst E θ).persistent = false := hp ▸ h3
      simp only [List.map_cons, List.filter_cons, h3, h4, Bool.not_false, ↓reduceIte, List.map_cons]
      rw [h1, hrest]

omit [PubConst PN] [DecidableEq FN] [DecidableEq PN] in
/-- The trace at the position of a new node. -/
theorem trace_at_new (dg : DGraph FN PN) (g : GInst FN PN) (src : List (Nat × Nat)) (E : List Equation)
    (F : GFact FN PN E) :
    ((addNode dg g src).trace E).at (dg.nodes.length + 1) F ↔ F ∈ g.actions.map (Fact.cls E) := by
  rw [addNode_trace]
  simp only [Trace.at, Nat.add_sub_cancel]
  rw [List.getElem?_append_right (by simp [DGraph.trace])]
  simp [DGraph.trace]

/-- **The step of a protocol rule.** -/
theorem simInv_proto {T : Theory} (hfrag : R0.all (Rule.inFragment T.sig) = true)
    (hvc : VariantsComplete FN PN (T.withRules R0) T.rules)
    (hE : EqFacts FN PN T.sig) (hK : KeptByOther ND T I)
    {ex : Semantics.Execution FN PN T.sig.equations} (hv : ex.Valid T.sig (R0 ++ messageDeductionRules T.sig)) {j : Nat}
    {dg : DGraph FN PN} {pool avail P : List (Nat × Nat)} (hs : SimInv ND T I ex j dg pool avail P)
    {p : GroundRuleInstance FN PN T.sig.equations × Semantics.State FN PN T.sig.equations} (hp : ex.seq[j]? = some p)
    {ru : Semantics.Rule} (hru : ru ∈ R0) {θ0 : Semantics.GSubst FN PN} (hθ0 : θ0.RespectsSorts T.sig)
    (hg0 : p.1 = ru.inst _ θ0) :
    ∃ dg' avail' P', SimInv ND T I ex (j + 1) dg' pool avail' P' := by
  -- the step's valuation, normalised, gives the same ground instance
  let θ := nfVal hE θ0
  obtain ⟨hθ, hθeq, hθirr⟩ : θ.RespectsSorts T.sig ∧
      (∀ x, Semantics.EqE T.sig.equations (θ0 x) (θ x)) ∧ ∀ x, IrrM T.sig (θ x) := nfVal_spec hE hθ0
  have hg : p.1 = ru.inst _ θ := by
    rw [hg0]
    have hfa : ∀ fa : Semantics.Fact TheoryTerm, fa.inst T.sig.equations θ0 = fa.inst T.sig.equations θ :=
      fun fa => Fact.inst_congr (fun x => hθeq x) fa
    simp only [Semantics.Rule.inst]
    congr 1 <;> exact List.map_congr_left (fun fa _ => hfa fa)
  obtain ⟨⟨_, hS', hsub, hpf⟩, heq⟩ := steps_at hv.2.1 hp
  have hstate : ∀ F, stateAt ex (j + 1) F =
      ((stateAt ex j).diff (lfacts p.1.premises)).union (Semantics.Multiset.ofList p.1.conclusions) F := by
    intro F; rw [heq, hS']
  have hfrg := frag_rule (List.all_eq_true.1 hfrag ru hru)
  have hL : p.1.premises = ru.premises.map (Fact.inst T.sig.equations θ) := by rw [hg]; rfl
  have hA : p.1.actions = ru.actions.map (Fact.inst T.sig.equations θ) := by rw [hg]; rfl
  have hR : p.1.conclusions = ru.conclusions.map (Fact.inst T.sig.equations θ) := by rw [hg]; rfl
  -- sources for the premises
  have hcov : ∀ F, Semantics.Multiset.ofList (p.1.premises.filter (fun f => !f.persistent)) F ≤
      Semantics.Multiset.ofList (slotFacts T.sig.equations dg avail) F := by
    intro F
    by_cases hF : F.persistent = true
    · rw [ofList_zero_of_not_mem (fun hm => by
        simp only [List.mem_filter] at hm; rw [hF] at hm; simp at hm)]
      omega
    · have hF' : F.persistent = false := by simpa using hF
      rw [← hs.linear F hF']
      exact hsub F
  have hpers : ∀ F ∈ p.1.premises, F.persistent = true →
      ∃ c f, dg.conc c = some f ∧ f.persistent = true ∧ f.cls T.sig.equations = F ∧
        ∀ f', dg.conc c = some f' → ∀ m ∈ f'.args, m.Built T.sig := by
    intro F hF hp'
    have hpos : 0 < stateAt ex j F := hpf F (pfacts_mem hF hp')
    have hK : F.name ≠ "K" := by
      rw [hL] at hF
      obtain ⟨fa, hfa, rfl⟩ := List.mem_map.1 hF
      exact (hfrg.2.1 fa hfa).2
    obtain ⟨c, f, hc, hfc, hfb⟩ := hs.persistent F hp' hK hpos
    exact ⟨c, f, hc, by rw [← hfc] at hp'; simpa [Fact.cls] using hp', hfc,
      fun f' hf' => by rw [hc] at hf'; cases hf'; exact hfb⟩
  obtain ⟨src, hlen, hsrcB, hsrcF, hsrcL, rest, hrnd, hrest, hcount⟩ := choose_src dg
    (fun c => ∀ f', dg.conc c = some f' → ∀ m ∈ f'.args, m.Built T.sig) p.1.premises avail
    hs.availNodup (fun s h => by obtain ⟨f, hf, hl, _⟩ := hs.availLin s h; exact ⟨f, hf, hl⟩)
    (fun s h f' hf' => by obtain ⟨f, hf, _, hb⟩ := hs.availLin s h; rw [hf] at hf'; cases hf'; exact hb)
    hcov hpers
  -- the node: an instance of a variant, whose facts are those of the rule under `θ`, normalised
  obtain ⟨v, hvV, σ, hσ, hvP, hvA, hvC⟩ := hvc ru hru θ hθ hθirr
  let r : NRule := ⟨.proto v.name, v⟩
  have hr : r ∈ dgRules ND T := by
    simp only [dgRules, List.mem_append, List.mem_map]
    exact .inl (.inl ⟨v, hvV, rfl⟩)
  let N : Semantics.Fact TheoryTerm → SFact FN PN :=
    fun fa => ⟨fa.name, fa.persistent, fa.args.map fun t => nfc hE (t.inst θ)⟩
  let G := r.instC (sigSyms T.sig) σ
  have hbI : ∀ fa ∈ ru.premises ++ ru.actions ++ ru.conclusions, ∀ t ∈ fa.args,
      (t.inst θ).Built T.sig :=
    fun fa hfa t ht => hE.declaredBuilt θ hθ t (hfrg.1 fa hfa t ht)
  have hGP : G.premises = ru.premises.map N :=
    map_instC_of_nfFacts hE _ _ hvP (fun f hf t ht => hbI f (by simp [hf]) t ht)
  have hGA : G.actions = ru.actions.map N :=
    map_instC_of_nfFacts hE _ _ hvA (fun f hf t ht => hbI f (by simp [hf]) t ht)
  have hGC : G.conclusions = ru.conclusions.map N :=
    map_instC_of_nfFacts hE _ _ hvC (fun f hf t ht => hbI f (by simp [hf]) t ht)
  have hcan : ∀ fa : Semantics.Fact TheoryTerm, canonFact hE (fa.inst _ θ) = N fa := by
    intro fa
    simp only [canonFact, Fact.inst, N, List.map_map]
    rfl
  have hnfmN : ∀ fa ∈ ru.premises ++ ru.actions ++ ru.conclusions, ∀ m ∈ (N fa).args,
      NFm T.sig m := by
    intro fa hfa m hm
    simp only [N, List.mem_map] at hm
    obtain ⟨t, ht, rfl⟩ := hm
    exact nfc_nfm_built hE (hbI fa hfa t ht)
  have hcls : ∀ fa : Semantics.Fact TheoryTerm, (N fa).cls T.sig.equations = fa.inst _ θ := by
    intro fa
    rw [← hcan fa]
    exact canonFact_cls hE _
  have hGb : ∀ fa ∈ ru.premises ++ ru.actions ++ ru.conclusions, ∀ m ∈ (N fa).args, m.Built T.sig :=
    fun fa hfa m hm => (hnfmN fa hfa m hm).1
  have hnoKU : ∀ m, G.conclusions ≠ [⟨"KU", true, [m]⟩] := by
    intro m h
    have : (⟨"KU", true, [m]⟩ : SFact FN PN) ∈ G.conclusions := by rw [h]; simp
    simp only [hGC, List.mem_map] at this
    obtain ⟨fa, hfa, hfe⟩ := this
    have := congrArg Semantics.Fact.name hfe
    exact (hfrg.2.2 fa hfa).2.1 (by simpa [N] using this)
  have hnoKD : ∀ m, G.conclusions ≠ [⟨"KD", true, [m]⟩] := by
    intro m h
    have : (⟨"KD", true, [m]⟩ : SFact FN PN) ∈ G.conclusions := by rw [h]; simp
    simp only [hGC, List.mem_map] at this
    obtain ⟨fa, hfa, hfe⟩ := this
    have := congrArg Semantics.Fact.name hfe
    exact (hfrg.2.2 fa hfa).2.2 (by simpa [N] using this)
  have hsrcConc : ∀ (v : Nat) (c : Nat × Nat), src[v]? = some c → dg.conc c = G.premises[v]? := by
    intro v c hv
    have hF := hsrcF v c hv
    have hvl : v < ru.premises.length := by
      have := (List.getElem?_eq_some_iff.1 hv).1; rw [hlen, hL] at this; simpa using this
    rw [hL, List.getElem?_map, List.getElem?_eq_getElem hvl] at hF
    simp only [Option.map_some] at hF
    rw [slot_canon hE hs.ainv.normal hF (hsrcB c (List.mem_of_getElem? hv)), hcan _, hGP]
    simp [List.getElem?_map, List.getElem?_eq_getElem hvl]
  have ok : NodeOk ND T dg G src := by
    refine ⟨⟨r, hr, σ, hσ, rfl⟩, ?_, ?_, hsrcConc, ?_, ?_, ?_, ?_, ?_⟩
    · intro fa' hfa' m hm
      simp only [hGP, hGA, hGC, List.mem_append, List.mem_map] at hfa'
      rcases hfa' with (⟨fa, hfa, rfl⟩ | ⟨fa, hfa, rfl⟩) | ⟨fa, hfa, rfl⟩
      · exact (hnfmN fa (by simp [hfa]) m hm).2.1
      · exact (hnfmN fa (by simp [hfa]) m hm).2.1
      · exact (hnfmN fa (by simp [hfa]) m hm).2.1
    · simp [hGP, hlen, hL]
    · intro v c hv hlin
      obtain ⟨h1, h2⟩ := hsrcL v c hv (by
        obtain ⟨f, hf, hpf'⟩ := hlin; exact ⟨f, hf, hpf'⟩)
      exact ⟨hs.availUnused c h1, h2⟩
    · intro h; cases h
    · intro m hm; exact absurd hm (hnoKU m)
    · intro m hm; exact absurd hm (hnoKD m)
    · intro m hm; exact absurd hm (hnoKU m)
  obtain ⟨hinv, hinvI⟩ := aInv_add_other_inv hK hs.ainv hs.inv ok (fun h => h) hnoKU (fun m hm => absurd hm (hnoKD m)) (by
    intro v c hv hc
    obtain ⟨n', hn'⟩ := hs.ainv.poolFr c hc
    have := hsrcConc v c hv
    rw [hn'] at this
    -- a pool slot is linear: an available slot, which is not in the pool
    have hlin : ∃ f, dg.conc c = some f ∧ f.persistent = false := ⟨_, hn', rfl⟩
    exact hs.availPool c (hsrcL v c hv hlin).1 hc)
  let dg' := addNode dg G src
  have hpre : dg'.nodes = dg.nodes ++ [G] := rfl
  have hlen' : dg'.nodes.length = dg.nodes.length + 1 := by simp [dg', addNode]
  have hG : dg'.nodes[dg.nodes.length]? = some G := addNode_node_len dg G src
  let newSl := ((G.conclusions.zipIdx 0).filter (fun q => !q.1.persistent)).map (fun q => (dg.nodes.length, q.2))
  have hnewF : slotFacts T.sig.equations dg' newSl = p.1.conclusions.filter (fun f => !f.persistent) := by
    rw [slotFacts_node hG G.conclusions 0 (fun u f h => by simpa using h), hR, hGC]
    exact filter_map_facts ru.conclusions (fun fa _ => hcls fa)
  have hold : ∀ t ∈ avail, t.1 < dg.nodes.length := by
    intro t ht
    obtain ⟨f, hf, _⟩ := hs.availLin t ht
    exact conc_lt hf
  have hrest_slots : slotFacts T.sig.equations dg' rest = slotFacts T.sig.equations dg rest :=
    slotFacts_prefix hpre (fun t ht => by
      obtain ⟨f, hf, _⟩ := hs.availLin t (hrest t ht).1; exact ⟨f, hf⟩)
  have hconc_new : ∀ u (f : SFact FN PN), G.conclusions[u]? = some f → dg'.conc (dg.nodes.length, u) = some f := by
    intro u f h; simp [DGraph.conc, hG, h]
  refine ⟨dg', rest ++ newSl, P ++ [(j + 1, dg.nodes.length + 1)],
    ⟨hinv, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hinvI⟩⟩
  · rw [List.nodup_append]
    refine ⟨hrnd, nodup_slots_new _, ?_⟩
    intro a ha b hb e
    subst e
    have h1 := hold a (hrest a ha).1
    have h2 := (mem_slots_new hb).1
    omega
  · intro t ht
    rcases List.mem_append.1 ht with ht | ht
    · exact hs.availPool t (hrest t ht).1
    · intro h
      obtain ⟨n', hn'⟩ := hs.ainv.poolFr t h
      have := conc_lt hn'
      rw [(mem_slots_new ht).1] at this; omega
  · intro t ht
    rcases List.mem_append.1 ht with ht | ht
    · obtain ⟨f, hf, h1, h2⟩ := hs.availLin t (hrest t ht).1
      exact ⟨f, conc_prefix hpre hf, h1, h2⟩
    · obtain ⟨ht1, f, hf, hlin⟩ := mem_slots_new ht
      have ht' : t = (dg.nodes.length, t.2) := Prod.ext ht1 rfl
      refine ⟨f, by rw [ht']; exact hconc_new _ f hf, hlin, ?_⟩
      have hfm : f ∈ G.conclusions := List.mem_of_getElem? hf
      simp only [hGC, List.mem_map] at hfm
      obtain ⟨fa, hfa, rfl⟩ := hfm
      exact hGb fa (by simp [hfa])
  · intro t ht e he
    rcases mem_addNode_edges he with he | ⟨v, hv, _⟩
    · rcases List.mem_append.1 ht with ht | ht
      · exact hs.availUnused t (hrest t ht).1 e he
      · intro heq
        obtain ⟨_, f, hf, _⟩ := hs.ainv.normal.dg1 e he
        have := conc_lt hf
        rw [heq, (mem_slots_new ht).1] at this; omega
    · rcases List.mem_append.1 ht with ht | ht
      · intro heq
        exact (hrest t ht).2 (by rw [← heq]; exact List.mem_of_getElem? hv)
      · intro heq
        have hvl : v < p.1.premises.length := by
          have := (List.getElem?_eq_some_iff.1 hv).1; rw [hlen] at this; exact this
        have hfa := hsrcF v _ hv
        rw [List.getElem?_eq_getElem hvl] at hfa
        simp only [factAt, Option.map_eq_some_iff] at hfa
        obtain ⟨f, hf, _⟩ := hfa
        have := conc_lt hf
        rw [heq, (mem_slots_new ht).1] at this; omega
  · intro F hF
    rw [hstate, state_after_step]
    have hsplit : slotFacts T.sig.equations dg' (rest ++ newSl) =
        slotFacts T.sig.equations dg' rest ++ slotFacts T.sig.equations dg' newSl := by
      simp [slotFacts, List.filterMap_append]
    rw [hsplit, ofList_append', hrest_slots, hnewF]
    have h1 := hcount F
    simp only [ofList_filter_linear hF] at h1 ⊢
    have h2 := hs.linear F hF
    omega
  · intro F hF hK hpos
    rw [hstate, state_persistent hF] at hpos
    by_cases hold' : 0 < stateAt ex j F
    · obtain ⟨c, f, hc, hfc⟩ := hs.persistent F hF hK hold'
      exact ⟨c, f, conc_prefix hpre hc, hfc⟩
    · have hr' : 0 < Semantics.Multiset.ofList p.1.conclusions F := by omega
      have hmem := ofList_pos_iff.1 hr'
      rw [hR] at hmem
      obtain ⟨u, hu, hFu⟩ := List.getElem_of_mem hmem
      simp only [List.length_map] at hu
      simp only [List.getElem_map] at hFu
      refine ⟨(dg.nodes.length, u), N ru.conclusions[u], hconc_new u _ ?_, ?_, ?_⟩
      · simp [hGC, List.getElem?_map, List.getElem?_eq_getElem hu]
      · rw [hcls _, hFu]
      · exact hGb _ (by simp)
  · intro o' ho'
    rcases (outsBefore_succ hp _).1 ho' with ho' | ho'
    · obtain ⟨nn, h2, h3, h1⟩ := hs.resO o' ho'
      refine ⟨nn, h2, h3, ?_⟩
      rcases h1 with ⟨i, hk⟩ | ⟨i, hk⟩ | h1
      · exact .inl ⟨i, kdConc_mono G _ hk⟩
      · exact .inr (.inl ⟨i, kuConc_mono G _ hk⟩)
      · exact .inr (.inr h1)
    · rw [hL] at ho'
      obtain ⟨fa, hfa, hfe⟩ := List.mem_map.1 ho'
      have := congrArg Semantics.Fact.name hfe
      exact absurd (by simpa [Fact.inst] using this) (hfrg.2.1 fa hfa).1
  · intro n' hn'
    rcases (freshBefore_succ hp n').1 hn' with hn' | ⟨_, hr'⟩
    · rcases hs.resF n' hn' with ⟨i, hk⟩ | ⟨t, ht, hc⟩
      · exact .inl ⟨i, kuConc_mono G _ hk⟩
      · exact .inr ⟨t, ht, conc_prefix hpre hc⟩
    · rw [hR] at hr'
      obtain ⟨fa, hfa, hfe⟩ := List.mem_map.1 hr'
      have := congrArg Semantics.Fact.name hfe
      exact absurd (by simpa [Fact.inst, kFactG] using this) (hfrg.2.2 fa hfa).1
  · intro i g' hg' hf
    rcases addNode_node dg G src hg' with ⟨_, h1⟩ | ⟨_, rfl⟩
    · obtain ⟨k, hk, q, n', hq⟩ := hs.fresh i g' h1 hf
      exact ⟨k, by omega, q, n', hq⟩
    · cases hf
  · exact incN_append P _ _ hs.pairsInc (fun q hq => by
      obtain ⟨_, h2, _, h4⟩ := hs.pairsBound q hq; exact ⟨by omega, by omega⟩)
  · intro q hq
    rcases List.mem_append.1 hq with hq | hq
    · obtain ⟨h1, h2, h3, h4⟩ := hs.pairsBound q hq
      exact ⟨h1, by omega, h3, by rw [hlen']; omega⟩
    · simp only [List.mem_singleton] at hq; subst hq
      exact ⟨by omega, Nat.le_refl _, by omega, by rw [hlen']; exact Nat.le_refl _⟩
  · intro k F hF h1 h2 hat
    by_cases hk : k = j + 1
    · subst hk; exact ⟨_, List.mem_append_right _ (List.mem_singleton_self _)⟩
    · obtain ⟨k', hk'⟩ := hs.pairsBook k F hF h1 (by omega) hat
      exact ⟨k', List.mem_append_left _ hk'⟩
  · intro k' F hF hidx hat
    have hidx' := hidx
    simp only [idx, DGraph.trace, List.length_map, hlen'] at hidx'
    by_cases hk : k' ≤ dg.nodes.length
    · rw [trace_at_prefix hpre _ hidx'.1 hk] at hat
      obtain ⟨k, hm⟩ := hs.pairsDG k' F hF ⟨hidx'.1, by simpa [DGraph.trace] using hk⟩ hat
      exact ⟨k, List.mem_append_left _ hm⟩
    · have : k' = dg.nodes.length + 1 := by omega
      subst this
      exact ⟨j + 1, List.mem_append_right _ (List.mem_singleton_self _)⟩
  · intro k k' hm F hF
    rcases List.mem_append.1 hm with hm | hm
    · obtain ⟨_, _, h3, h4⟩ := hs.pairsBound _ hm
      rw [trace_at_prefix hpre _ h3 h4]
      exact hs.pairsFacts k k' hm F hF
    · simp only [List.mem_singleton, Prod.mk.injEq] at hm
      obtain ⟨rfl, rfl⟩ := hm
      rw [trace_at_step hp, hA, trace_at_new]
      simp only [hGA, List.map_map, Function.comp_def]
      constructor
      · intro h
        obtain ⟨fa, hfa, rfl⟩ := List.mem_map.1 h
        exact List.mem_map.2 ⟨fa, hfa, hcls fa⟩
      · intro h
        obtain ⟨fa, hfa, rfl⟩ := List.mem_map.1 h
        exact List.mem_map.2 ⟨fa, hfa, (hcls fa).symm⟩

end Tamarin.Cert.NormalForm
