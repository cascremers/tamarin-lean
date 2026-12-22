/-
  The attacker's nodes.

  The attacker's part of the graph grows by nodes of the deduction rules other than `isend`
  and `irecv` (`AttRef`). Their invariant `AInv`, for every signature: the graph is normal
  modulo the axioms, the messages of `KU` and `KD` nodes are built from the signature, and a
  pool of unused `Fr` conclusions is the attacker's supply of fresh names. (A realisation
  adds an invariant of its own: the shape of the `KU` nodes in the fragment, `ShapeKU`,
  `Cert/NormalForm/AttNodes.lean`.) `AExt` relates a
  graph to its extension by such nodes, whose linear premises come from the pool.
  `aInv_add` is the generic step; valuations are completed by `patch`, and the canonical
  instance of a rule is its syntactic instance where the instances of its terms are canonical
  (`instC_eq_instS_of`). The nodes' facts and the source of a `KU` message
  (`conc_of_kuConc`, `cn_of_node`, `kuSrc`, `nd_mem`, `special_mem`) close the file.
-/
import TamarinCertCore.NormalForm.Graph
import TamarinCertCore.Free

namespace Tamarin.Cert.NormalForm

open Tamarin.Semantics Tamarin.Cert


variable {FN PN : Type} [PubConst PN] {ND : NDSpec}

/-! ## Valuations for new nodes -/

/-- The variables of a rule. -/
def ruleVars (r : NRule) : List Var :=
  (r.rule.premises ++ r.rule.actions ++ r.rule.conclusions).flatMap (fun f => f.args.flatMap Term.vars)

/-- `θ` on the variables `vs`, `θ0` elsewhere. -/
def patch (vs : List Var) (θ θ0 : Semantics.GSubst FN PN) : Semantics.GSubst FN PN :=
  fun v => if v ∈ vs then θ v else θ0 v

theorem instC_patch (S : ACSyms) (r : NRule) (θ θ0 : Semantics.GSubst FN PN) :
    r.instC S (patch (ruleVars r) θ θ0) = r.instC S θ := by
  have hf : ∀ fa ∈ r.rule.premises ++ r.rule.actions ++ r.rule.conclusions,
      fa.instC S (patch (ruleVars r) θ θ0) = fa.instC S θ := by
    intro fa hfa
    simp only [Semantics.Fact.instC, Semantics.Fact.mk.injEq, true_and]
    refine List.map_congr_left (fun t ht => congrArg (cn S) (Term.inst_congr_vars t (fun x hx => ?_)))
    have : x ∈ ruleVars r := by
      simp only [ruleVars, List.mem_flatMap]
      exact ⟨fa, hfa, t, ht, hx⟩
    simp [patch, this]
  simp only [NRule.instC, GInst.mk.injEq, true_and]
  refine ⟨?_, ?_, ?_⟩
  · exact List.map_congr_left (fun fa h => hf fa (by simp [h]))
  · exact List.map_congr_left (fun fa h => hf fa (by simp [h]))
  · exact List.map_congr_left (fun fa h => hf fa (by simp [h]))

/-- The canonical instance of a rule is its syntactic instance, if the instances of its terms
    are canonical. -/
theorem instC_eq_instS_of (S : ACSyms) (r : NRule) (θ : Semantics.GSubst FN PN)
    (h : ∀ fa ∈ r.rule.premises ++ r.rule.actions ++ r.rule.conclusions, ∀ t ∈ fa.args,
      cn S (t.inst θ) = t.inst θ) : r.instC S θ = r.instS θ := by
  have hf : ∀ fa ∈ r.rule.premises ++ r.rule.actions ++ r.rule.conclusions,
      fa.instC S θ = fa.instS θ := by
    intro fa hfa
    simp only [Semantics.Fact.instC, Semantics.Fact.instS, Semantics.Fact.mk.injEq, true_and]
    exact List.map_congr_left (fun t ht => h fa hfa t ht)
  simp only [NRule.instC, NRule.instS, GInst.mk.injEq, true_and]
  refine ⟨?_, ?_, ?_⟩
  · exact List.map_congr_left (fun fa h => hf fa (by simp [h]))
  · exact List.map_congr_left (fun fa h => hf fa (by simp [h]))
  · exact List.map_congr_left (fun fa h => hf fa (by simp [h]))

omit [PubConst PN] in
theorem patch_respects {sig : Signature} {vs : List Var} {θ θ0 : Semantics.GSubst FN PN}
    (h0 : θ0.RespectsSorts sig) (h : ∀ v ∈ vs, InDomain sig v.sort (θ v)) :
    (patch vs θ θ0).RespectsSorts sig := by
  intro v
  by_cases hv : v ∈ vs
  · simp only [patch, hv, ↓reduceIte]; exact h v hv
  · simp only [patch, hv, ↓reduceIte]; exact h0 v

/-- A node that is a canonical instance of a rule of `dgRules`, from a valuation of the rule's
    variables that respects sorts, and a default valuation. -/
theorem inst_of_vars {T : Theory} {r : NRule} (hr : r ∈ dgRules ND T) {θ θ0 : Semantics.GSubst FN PN}
    (h0 : θ0.RespectsSorts T.sig)
    (hs : ∀ v ∈ ruleVars r, InDomain T.sig v.sort (θ v)) :
    ∃ r' ∈ dgRules ND T, ∃ θ' : Semantics.GSubst FN PN,
      θ'.RespectsSorts T.sig ∧ r.instC (sigSyms T.sig) θ = r'.instC (sigSyms T.sig) θ' :=
  ⟨r, hr, patch (ruleVars r) θ θ0, patch_respects h0 hs, (instC_patch _ r θ θ0).symm⟩

/-- `inst_of_vars` for a rule whose variables have the sort *msg*. -/
theorem inst_of_vars_msg {T : Theory} {r : NRule} (hr : r ∈ dgRules ND T) {θ θ0 : Semantics.GSubst FN PN}
    (h0 : θ0.RespectsSorts T.sig)
    (hs : ∀ v ∈ ruleVars r, v.sort = .msg)
    (hb : ∀ v ∈ ruleVars r, (θ v).Built T.sig) :
    ∃ r' ∈ dgRules ND T, ∃ θ' : Semantics.GSubst FN PN,
      θ'.RespectsSorts T.sig ∧ r.instC (sigSyms T.sig) θ = r'.instC (sigSyms T.sig) θ' :=
  inst_of_vars hr h0 (fun v hv => by rw [hs v hv]; exact hb v hv)

/-- The instance of a rule whose terms are variables, under canonical values, is canonical. -/
theorem instC_eq_instS_vars (S : ACSyms) (r : NRule) (θ : Semantics.GSubst FN PN)
    (hv : ∀ fa ∈ r.rule.premises ++ r.rule.actions ++ r.rule.conclusions, ∀ t ∈ fa.args, ∃ x, t = .var x)
    (hθ : ∀ v ∈ ruleVars r, cn S (θ v) = θ v) : r.instC S θ = r.instS θ := by
  refine instC_eq_instS_of S r θ (fun fa hfa t ht => ?_)
  obtain ⟨x, rfl⟩ := hv fa hfa t ht
  simp only [Term.inst_var]
  exact hθ x (by
    simp only [ruleVars, List.mem_flatMap]
    exact ⟨fa, hfa, _, ht, by simp [Term.vars_var]⟩)

/-! ## The invariant of the attacker's nodes -/

/-- The message has a `KU` node. -/
def HasKU (dg : DGraph FN PN) (m : Msg FN PN) : Prop := ∃ i, dg.kuConc i m

/-- The message has a `KD` node. -/
def HasKD (dg : DGraph FN PN) (m : Msg FN PN) : Prop := ∃ i, dg.kdConc i m

/-- The attacker's rules, other than `isend` and `irecv`. -/
def AttRef : RuleRef → Prop
  | .coerce | .pubConstr | .natConstr | .freshConstr | .constr _ | .destr _ => True
  | _ => False

/-- The invariant of the attacker's part of a graph, with its pool of `Fr` conclusions. -/
structure AInv (ND : NDSpec) (T : Theory) (dg : DGraph FN PN) (pool : List (Nat × Nat)) : Prop where
  normal : dg.NormalCore ND T
  built : ∀ i m, (dg.kuConc i m ∨ dg.kdConc i m) → m.Built T.sig
  poolFr : ∀ s ∈ pool, ∃ n, dg.conc s = some ⟨"Fr", false, [(.fresh n : Msg FN PN)]⟩
  poolUnused : ∀ s ∈ pool, ∀ e ∈ dg.edges, e.1 ≠ s
  poolNodup : pool.Nodup

/-- `dg'` extends `dg` by attacker nodes, whose linear premises come from `pool`. -/
structure AExt (dg dg' : DGraph FN PN) (pool pool' : List (Nat × Nat)) : Prop where
  nodes : ∃ ns, dg'.nodes = dg.nodes ++ ns ∧ ∀ g ∈ ns, AttRef g.ref ∧ ∀ a ∈ g.actions, a.name = "KU"
  edges : ∃ es, dg'.edges = dg.edges ++ es ∧ ∀ e ∈ es,
    (∃ f, dg'.conc e.1 = some f ∧ f.persistent = true) ∨ (e.1 ∈ pool ∧ e.1 ∉ pool')
  sub : ∀ s ∈ pool', s ∈ pool

omit [PubConst PN] in
theorem AExt.refl (dg : DGraph FN PN) (pool : List (Nat × Nat)) : AExt dg dg pool pool :=
  ⟨⟨[], by simp, by simp⟩, ⟨[], by simp, by simp⟩, fun _ h => h⟩

omit [PubConst PN] in
theorem conc_prefix {dg dg' : DGraph FN PN} {ns : List (GInst FN PN)} (h : dg'.nodes = dg.nodes ++ ns)
    {c : Nat × Nat} {f : SFact FN PN} (hc : dg.conc c = some f) : dg'.conc c = some f := by
  have hlt := conc_lt hc
  simp only [DGraph.conc, h, List.getElem?_append_left hlt]
  exact hc

omit [PubConst PN] in
theorem AExt.trans {dg dg' dg'' : DGraph FN PN} {p p' p'' : List (Nat × Nat)}
    (h1 : AExt dg dg' p p') (h2 : AExt dg' dg'' p' p'') : AExt dg dg'' p p'' := by
  obtain ⟨⟨ns, hn, hns⟩, ⟨es, he, hes⟩, hs⟩ := h1
  obtain ⟨⟨ns', hn', hns'⟩, ⟨es', he', hes'⟩, hs'⟩ := h2
  refine ⟨⟨ns ++ ns', by rw [hn', hn, List.append_assoc], ?_⟩,
    ⟨es ++ es', by rw [he', he, List.append_assoc], ?_⟩, fun s h => hs s (hs' s h)⟩
  · intro g hg
    rcases List.mem_append.1 hg with hg | hg
    · exact hns g hg
    · exact hns' g hg
  · intro e he
    rcases List.mem_append.1 he with he | he
    · rcases hes e he with ⟨f, hf, hp⟩ | ⟨h1, h2⟩
      · exact .inl ⟨f, conc_prefix hn' hf, hp⟩
      · exact .inr ⟨h1, fun h => h2 (hs' _ h)⟩
    · rcases hes' e he with hp | ⟨h1, h2⟩
      · exact .inl hp
      · exact .inr ⟨hs _ h1, h2⟩

omit [PubConst PN] in
theorem kuConc_prefix {dg dg' : DGraph FN PN} {ns : List (GInst FN PN)} (h : dg'.nodes = dg.nodes ++ ns)
    {i : Nat} {m : Msg FN PN} (hk : dg.kuConc i m) : dg'.kuConc i m := by
  obtain ⟨g, hg, hc⟩ := hk
  have hlt := (List.getElem?_eq_some_iff.1 hg).1
  exact ⟨g, by rw [h, List.getElem?_append_left hlt]; exact hg, hc⟩

omit [PubConst PN] in
theorem kdConc_prefix {dg dg' : DGraph FN PN} {ns : List (GInst FN PN)} (h : dg'.nodes = dg.nodes ++ ns)
    {i : Nat} {m : Msg FN PN} (hk : dg.kdConc i m) : dg'.kdConc i m := by
  obtain ⟨g, hg, hc⟩ := hk
  have hlt := (List.getElem?_eq_some_iff.1 hg).1
  exact ⟨g, by rw [h, List.getElem?_append_left hlt]; exact hg, hc⟩

omit [PubConst PN] in
theorem AExt.hasKU {dg dg' : DGraph FN PN} {p p' : List (Nat × Nat)} (h : AExt dg dg' p p')
    {m : Msg FN PN} (hk : HasKU dg m) : HasKU dg' m := by
  obtain ⟨⟨ns, hn, _⟩, _, _⟩ := h
  obtain ⟨i, hi⟩ := hk
  exact ⟨i, kuConc_prefix hn hi⟩

omit [PubConst PN] in
theorem AExt.hasKD {dg dg' : DGraph FN PN} {p p' : List (Nat × Nat)} (h : AExt dg dg' p p')
    {m : Msg FN PN} (hk : HasKD dg m) : HasKD dg' m := by
  obtain ⟨⟨ns, hn, _⟩, _, _⟩ := h
  obtain ⟨i, hi⟩ := hk
  exact ⟨i, kdConc_prefix hn hi⟩

/-! ## Adding an attacker node -/

/-- **The generic step.** A node of an attacker rule, normal with respect to the graph, whose
    linear premises are pool slots, keeps the invariant; its slots leave the pool. -/
theorem aInv_add {T : Theory} {dg : DGraph FN PN} {pool : List (Nat × Nat)} (hi : AInv ND T dg pool)
    {g : GInst FN PN} {src : List (Nat × Nat)} (ok : NodeOk ND T dg g src)
    (hatt : AttRef g.ref) (hacts : ∀ a ∈ g.actions, a.name = "KU")
    (hsrc : ∀ (v : Nat) (c : Nat × Nat), src[v]? = some c →
      (∃ f, dg.conc c = some f ∧ f.persistent = true) ∨ c ∈ pool)
    (hbuilt : ∀ m, (g.conclusions = [⟨"KU", true, [m]⟩] ∨ g.conclusions = [⟨"KD", true, [m]⟩]) → m.Built T.sig) :
    AInv ND T (addNode dg g src) (pool.filter (fun s => decide (s ∉ src))) ∧
      AExt dg (addNode dg g src) pool (pool.filter (fun s => decide (s ∉ src))) := by
  have hext : AExt dg (addNode dg g src) pool (pool.filter (fun s => decide (s ∉ src))) := by
    refine ⟨⟨[g], rfl, by simpa using ⟨hatt, hacts⟩⟩,
      ⟨src.zipIdx.map (fun cv => (cv.1, (dg.nodes.length, cv.2))), rfl, ?_⟩,
      fun s hs => (List.mem_filter.1 hs).1⟩
    intro e he
    obtain ⟨cv, hcv, rfl⟩ := List.mem_map.1 he
    have hv := List.mem_zipIdx_iff_getElem?.1 hcv
    rcases hsrc _ _ hv with ⟨f, hf, hp⟩ | hp
    · exact .inl ⟨f, conc_prefix (ns := [g]) rfl hf, hp⟩
    · refine .inr ⟨hp, ?_⟩
      simp only [List.mem_filter, decide_eq_true_eq, not_and]
      intro _ hn
      exact hn (List.mem_of_getElem? hv)
  refine ⟨⟨normal_addNode hi.normal ok, ?_, ?_, ?_, ?_⟩, hext⟩
  · intro i m hk
    rcases hk with hk | hk
    · rcases addNode_kuConc dg g src hk with ⟨_, hk'⟩ | ⟨_, hc⟩
      · exact hi.built i m (.inl hk')
      · exact hbuilt m (.inl hc)
    · rcases addNode_kdConc dg g src hk with ⟨_, hk'⟩ | ⟨_, hc⟩
      · exact hi.built i m (.inr hk')
      · exact hbuilt m (.inr hc)
  · intro s hs
    obtain ⟨n, hn⟩ := hi.poolFr s (List.mem_filter.1 hs).1
    exact ⟨n, conc_prefix (ns := [g]) rfl hn⟩
  · intro s hs e he
    obtain ⟨hs1, hs2⟩ := List.mem_filter.1 hs
    simp only [decide_eq_true_eq] at hs2
    rcases mem_addNode_edges he with he | ⟨v, hv, _⟩
    · exact hi.poolUnused s hs1 e he
    · intro heq
      exact hs2 (heq ▸ List.mem_of_getElem? hv)
  · exact hi.poolNodup.filter _

/-! ## Nodes of the graph -/

omit [PubConst PN] in
theorem conc_of_kuConc {dg : DGraph FN PN} {i : Nat} {m : Msg FN PN} (h : dg.kuConc i m) :
    dg.conc (i, 0) = some ⟨"KU", true, [m]⟩ := by
  obtain ⟨g, hg, hc⟩ := h
  simp [DGraph.conc, hg, hc]

omit [PubConst PN] in
theorem conc_of_kdConc {dg : DGraph FN PN} {i : Nat} {m : Msg FN PN} (h : dg.kdConc i m) :
    dg.conc (i, 0) = some ⟨"KD", true, [m]⟩ := by
  obtain ⟨g, hg, hc⟩ := h
  simp [DGraph.conc, hg, hc]

theorem irr_of_kuConc {T : Theory} {dg : DGraph FN PN} (hn : dg.NormalCore ND T) {i : Nat} {m : Msg FN PN}
    (h : dg.kuConc i m) : IrrM T.sig m := by
  obtain ⟨g, hg, hc⟩ := h
  exact hn.n1 g (List.mem_of_getElem? hg) ⟨"KU", true, [m]⟩ (by simp [hc]) m (by simp)

theorem irr_of_kdConc {T : Theory} {dg : DGraph FN PN} (hn : dg.NormalCore ND T) {i : Nat} {m : Msg FN PN}
    (h : dg.kdConc i m) : IrrM T.sig m := by
  obtain ⟨g, hg, hc⟩ := h
  exact hn.n1 g (List.mem_of_getElem? hg) ⟨"KD", true, [m]⟩ (by simp [hc]) m (by simp)

/-- The messages of a node are canonical representatives. -/
theorem cn_of_node {T : Theory} {dg : DGraph FN PN} (hn : dg.IsDGMod ND T) {g : GInst FN PN}
    (hg : g ∈ dg.nodes) {fa : SFact FN PN} (hfa : fa ∈ g.premises ++ g.actions ++ g.conclusions)
    {m : Msg FN PN} (hm : m ∈ fa.args) : cn (sigSyms T.sig) m = m := by
  obtain ⟨r, _, θ, _, rfl⟩ := hn.inst g hg
  have key : ∀ f : Semantics.Fact TheoryTerm, ∀ m ∈ (f.instC (sigSyms T.sig) θ).args,
      cn (sigSyms T.sig) m = m := by
    intro f m hm
    simp only [Semantics.Fact.instC, List.mem_map] at hm
    obtain ⟨t, _, rfl⟩ := hm
    exact cn_idem (sigAxioms T.sig) _
  simp only [NRule.instC, List.mem_append, List.mem_map] at hfa
  rcases hfa with (⟨f, _, rfl⟩ | ⟨f, _, rfl⟩) | ⟨f, _, rfl⟩ <;> exact key f m hm

theorem cn_of_kuConc {T : Theory} {dg : DGraph FN PN} (hn : dg.NormalCore ND T) {i : Nat} {m : Msg FN PN}
    (h : dg.kuConc i m) : cn (sigSyms T.sig) m = m := by
  obtain ⟨g, hg, hc⟩ := h
  exact cn_of_node hn.toIsDGMod (List.mem_of_getElem? hg) (fa := ⟨"KU", true, [m]⟩) (by simp [hc]) (by simp)

theorem cn_of_kdConc {T : Theory} {dg : DGraph FN PN} (hn : dg.NormalCore ND T) {i : Nat} {m : Msg FN PN}
    (h : dg.kdConc i m) : cn (sigSyms T.sig) m = m := by
  obtain ⟨g, hg, hc⟩ := h
  exact cn_of_node hn.toIsDGMod (List.mem_of_getElem? hg) (fa := ⟨"KD", true, [m]⟩) (by simp [hc]) (by simp)

/-- The rules of `ND` are rules of the graph. -/
theorem nd_mem {T : Theory} {r : NRule} (h : r ∈ ND.rules T.sig) : r ∈ dgRules ND T :=
  mem_dgRules_nd h

/-- The special rules are rules of the graph (`NDSpec.special`). -/
theorem special_mem {T : Theory} {r : NRule} (h : r ∈ specialRules) : r ∈ dgRules ND T :=
  mem_dgRules_nd (ND.special T.sig r h)

/-- Nodes whose premises are not `Fr` conclusions leave the pool as it is. -/
theorem pool_filter_eq {T : Theory} {dg : DGraph FN PN} {pool src : List (Nat × Nat)}
    (hi : AInv ND T dg pool) (h : ∀ c ∈ src, ∃ f, dg.conc c = some f ∧ f.name ≠ "Fr") :
    pool.filter (fun s => decide (s ∉ src)) = pool := by
  apply List.filter_eq_self.2
  intro s hs
  simp only [decide_eq_true_eq]
  intro hsrc
  obtain ⟨f, hf, hn⟩ := h s hsrc
  obtain ⟨n, hn'⟩ := hi.poolFr s hs
  rw [hn'] at hf
  cases hf
  exact hn rfl

/-- The source of a premise `KU(a)`: a `KU` node of `a`. -/
noncomputable def kuSrc (dg : DGraph FN PN) (a : Msg FN PN) : Nat × Nat :=
  open Classical in if h : HasKU dg a then (Classical.choose h, 0) else (0, 0)

omit [PubConst PN] in
theorem kuSrc_spec {dg : DGraph FN PN} {a : Msg FN PN} (h : HasKU dg a) :
    dg.conc (kuSrc dg a) = some ⟨"KU", true, [a]⟩ := by
  simp only [kuSrc, h, ↓reduceDIte]
  exact conc_of_kuConc (Classical.choose_spec h)

end Tamarin.Cert.NormalForm
