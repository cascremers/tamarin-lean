/-
  Growing normal dependency graphs.

  The graph of the normal-form theorem is built node by node. `DGraph.addNode` appends a node whose premises
  take their edges from given conclusions of the graph. `normal_addNode`: if the graph is
  normal modulo the axioms with the conditions for every theory (`DGraph.NormalCore`, for a
  deduction `ND`) and the new node is a canonical instance of a
  rule, in normal form modulo the axioms, its premises' sources are
  earlier conclusions with the same facts, its linear sources are unused (and distinct), and
  its conclusion is new where uniqueness requires it (Fresh, `KU`, `KD`; no `KD` after `KU`;
  ForbiddenKD; an application of a symbol of `ND.ctorOnly` is not coerced and its parts have
  `KU` nodes), then the graph with the node is normal. Every condition of
  `DGraph.NormalCore` holds for prefixes, so the final graph is normal by induction; the
  theory's own conditions (`NDSpec.cond`) come from its realisation (`Realisation.inv_cond`).
-/
import TamarinCertCore.NormalForm.Attacker

namespace Tamarin.Cert.NormalForm

open Tamarin.Semantics Tamarin.Cert

set_option linter.unusedSimpArgs false

variable {FN PN : Type} [PubConst PN] {ND : NDSpec}

/-- Append a node; premise `v` takes its edge from the conclusion `src[v]`. -/
def addNode (dg : DGraph FN PN) (g : GInst FN PN) (src : List (Nat × Nat)) : DGraph FN PN :=
  ⟨dg.nodes ++ [g], dg.edges ++ src.zipIdx.map (fun cv => (cv.1, (dg.nodes.length, cv.2)))⟩

omit [PubConst PN] in
theorem addNode_node_lt (dg : DGraph FN PN) (g : GInst FN PN) (src : List (Nat × Nat)) {i : Nat}
    (hi : i < dg.nodes.length) : (addNode dg g src).nodes[i]? = dg.nodes[i]? := by
  simp [addNode, List.getElem?_append_left hi]

omit [PubConst PN] in
theorem addNode_node_len (dg : DGraph FN PN) (g : GInst FN PN) (src : List (Nat × Nat)) :
    (addNode dg g src).nodes[dg.nodes.length]? = some g := by
  simp [addNode]

omit [PubConst PN] in
theorem addNode_node (dg : DGraph FN PN) (g : GInst FN PN) (src : List (Nat × Nat)) {i : Nat}
    {g' : GInst FN PN} (h : (addNode dg g src).nodes[i]? = some g') :
    (i < dg.nodes.length ∧ dg.nodes[i]? = some g') ∨ (i = dg.nodes.length ∧ g' = g) := by
  by_cases hi : i < dg.nodes.length
  · exact .inl ⟨hi, by rwa [addNode_node_lt dg g src hi] at h⟩
  · have hlen : (addNode dg g src).nodes.length = dg.nodes.length + 1 := by simp [addNode]
    have hi' : i < dg.nodes.length + 1 := by
      have := (List.getElem?_eq_some_iff.1 h).1; omega
    have : i = dg.nodes.length := by omega
    subst this
    rw [addNode_node_len] at h
    exact .inr ⟨rfl, (Option.some.inj h).symm⟩

omit [PubConst PN] in
theorem conc_lt {dg : DGraph FN PN} {c : Nat × Nat} {f : SFact FN PN} (h : dg.conc c = some f) :
    c.1 < dg.nodes.length := by
  simp only [DGraph.conc, Option.bind_eq_some_iff] at h
  obtain ⟨g, hg, _⟩ := h
  exact (List.getElem?_eq_some_iff.1 hg).1

omit [PubConst PN] in
theorem prem_lt {dg : DGraph FN PN} {p : Nat × Nat} {f : SFact FN PN} (h : dg.prem p = some f) :
    p.1 < dg.nodes.length := by
  simp only [DGraph.prem, Option.bind_eq_some_iff] at h
  obtain ⟨g, hg, _⟩ := h
  exact (List.getElem?_eq_some_iff.1 hg).1

omit [PubConst PN] in
theorem addNode_conc (dg : DGraph FN PN) (g : GInst FN PN) (src : List (Nat × Nat)) (c : Nat × Nat) :
    (addNode dg g src).conc c =
      if c.1 < dg.nodes.length then dg.conc c else if c.1 = dg.nodes.length then g.conclusions[c.2]? else none := by
  by_cases h1 : c.1 < dg.nodes.length
  · simp [DGraph.conc, h1, addNode_node_lt dg g src h1]
  · by_cases h2 : c.1 = dg.nodes.length
    · simp [DGraph.conc, h1, h2, addNode_node_len]
    · have hn : (addNode dg g src).nodes[c.1]? = none := by
        simp only [addNode, List.getElem?_eq_none_iff, List.length_append, List.length_singleton]
        omega
      simp [DGraph.conc, h1, h2, hn]

omit [PubConst PN] in
theorem addNode_prem (dg : DGraph FN PN) (g : GInst FN PN) (src : List (Nat × Nat)) (p : Nat × Nat) :
    (addNode dg g src).prem p =
      if p.1 < dg.nodes.length then dg.prem p else if p.1 = dg.nodes.length then g.premises[p.2]? else none := by
  by_cases h1 : p.1 < dg.nodes.length
  · simp [DGraph.prem, h1, addNode_node_lt dg g src h1]
  · by_cases h2 : p.1 = dg.nodes.length
    · simp [DGraph.prem, h1, h2, addNode_node_len]
    · have hn : (addNode dg g src).nodes[p.1]? = none := by
        simp only [addNode, List.getElem?_eq_none_iff, List.length_append, List.length_singleton]
        omega
      simp [DGraph.prem, h1, h2, hn]

omit [PubConst PN] in
theorem mem_addNode_edges {dg : DGraph FN PN} {g : GInst FN PN} {src : List (Nat × Nat)}
    {e : (Nat × Nat) × (Nat × Nat)} (h : e ∈ (addNode dg g src).edges) :
    e ∈ dg.edges ∨ ∃ v, src[v]? = some e.1 ∧ e.2 = (dg.nodes.length, v) := by
  simp only [addNode, List.mem_append, List.mem_map] at h
  rcases h with h | ⟨cv, hcv, rfl⟩
  · exact .inl h
  · refine .inr ⟨cv.2, ?_, rfl⟩
    exact List.mem_zipIdx_iff_getElem?.1 hcv

omit [PubConst PN] in
theorem new_edge_mem {dg : DGraph FN PN} {g : GInst FN PN} {src : List (Nat × Nat)} {v : Nat}
    {c : Nat × Nat} (h : src[v]? = some c) : (c, (dg.nodes.length, v)) ∈ (addNode dg g src).edges := by
  simp only [addNode, List.mem_append, List.mem_map]
  exact .inr ⟨(c, v), List.mem_zipIdx_iff_getElem?.2 h, rfl⟩

omit [PubConst PN] in
theorem addNode_kuConc (dg : DGraph FN PN) (g : GInst FN PN) (src : List (Nat × Nat)) {i : Nat}
    {m : Msg FN PN} (h : (addNode dg g src).kuConc i m) :
    (i < dg.nodes.length ∧ dg.kuConc i m) ∨ (i = dg.nodes.length ∧ g.conclusions = [⟨"KU", true, [m]⟩]) := by
  obtain ⟨g', hg', hc⟩ := h
  rcases addNode_node dg g src hg' with ⟨hi, h'⟩ | ⟨rfl, rfl⟩
  · exact .inl ⟨hi, g', h', hc⟩
  · exact .inr ⟨rfl, hc⟩

omit [PubConst PN] in
theorem addNode_kdConc (dg : DGraph FN PN) (g : GInst FN PN) (src : List (Nat × Nat)) {i : Nat}
    {m : Msg FN PN} (h : (addNode dg g src).kdConc i m) :
    (i < dg.nodes.length ∧ dg.kdConc i m) ∨ (i = dg.nodes.length ∧ g.conclusions = [⟨"KD", true, [m]⟩]) := by
  obtain ⟨g', hg', hc⟩ := h
  rcases addNode_node dg g src hg' with ⟨hi, h'⟩ | ⟨rfl, rfl⟩
  · exact .inl ⟨hi, g', h', hc⟩
  · exact .inr ⟨rfl, hc⟩

omit [PubConst PN] in
theorem kuConc_mono {dg : DGraph FN PN} (g : GInst FN PN) (src : List (Nat × Nat)) {i : Nat}
    {m : Msg FN PN} (h : dg.kuConc i m) : (addNode dg g src).kuConc i m := by
  obtain ⟨g', hg', hc⟩ := h
  exact ⟨g', by rw [addNode_node_lt dg g src (List.getElem?_eq_some_iff.1 hg').1]; exact hg', hc⟩

omit [PubConst PN] in
theorem kdConc_mono {dg : DGraph FN PN} (g : GInst FN PN) (src : List (Nat × Nat)) {i : Nat}
    {m : Msg FN PN} (h : dg.kdConc i m) : (addNode dg g src).kdConc i m := by
  obtain ⟨g', hg', hc⟩ := h
  exact ⟨g', by rw [addNode_node_lt dg g src (List.getElem?_eq_some_iff.1 hg').1]; exact hg', hc⟩

omit [PubConst PN] in
theorem addNode_trace (dg : DGraph FN PN) (g : GInst FN PN) (src : List (Nat × Nat)) (E : List Equation) :
    (addNode dg g src).trace E = dg.trace E ++ [fun f => f ∈ g.actions.map (Fact.cls E)] := by
  simp [addNode, DGraph.trace]

/-- The conditions on a new node for `normal_addNode`. -/
structure NodeOk (ND : NDSpec) (T : Theory) (dg : DGraph FN PN) (g : GInst FN PN) (src : List (Nat × Nat)) : Prop where
  inst : ∃ r ∈ dgRules ND T, ∃ θ : Semantics.GSubst FN PN,
    θ.RespectsSorts T.sig ∧ g = r.instC (sigSyms T.sig) θ
  irr : ∀ fa ∈ g.premises ++ g.actions ++ g.conclusions, ∀ m ∈ fa.args,
    IrreducibleMod T.sig.acEquations T.sig.rewriteRules m
  len : src.length = g.premises.length
  srcFact : ∀ (v : Nat) (c : Nat × Nat), src[v]? = some c → dg.conc c = g.premises[v]?
  srcLin : ∀ (v : Nat) (c : Nat × Nat), src[v]? = some c →
    (∃ f, dg.conc c = some f ∧ f.persistent = false) →
    (∀ e ∈ dg.edges, e.1 ≠ c) ∧ (∀ v' : Nat, src[v']? = some c → v' = v)
  fresh : g.ref = .fresh → ∀ (i : Nat) (g' : GInst FN PN), dg.nodes[i]? = some g' → g'.ref = .fresh →
    g'.conclusions ≠ g.conclusions
  ku : ∀ m : Msg FN PN, g.conclusions = [⟨"KU", true, [m]⟩] → ∀ i, ¬ dg.kuConc i m
  kd : ∀ m : Msg FN PN, g.conclusions = [⟨"KD", true, [m]⟩] →
    (∀ i, ¬ dg.kdConc i m) ∧ (∀ i, ¬ dg.kuConc i m) ∧ m.HasFreshPriv T.sig
  ctor : ∀ m : Msg FN PN, g.conclusions = [⟨"KU", true, [m]⟩] → ∀ f ∈ ND.ctorOnly T.sig, ∀ args,
    Semantics.EqE T.sig.acEquations m (.app f args) →
    g.ref ≠ .coerce ∧ ∀ a ∈ args, ∃ i, dg.kuConc i (cn (sigSyms T.sig) a)

/-- **Appending a node keeps a dependency graph normal.** -/
theorem normal_addNode {T : Theory} {dg : DGraph FN PN} (hn : dg.NormalCore ND T) {g : GInst FN PN}
    {src : List (Nat × Nat)} (ok : NodeOk ND T dg g src) : (addNode dg g src).NormalCore ND T := by
  have hedge_old : ∀ e ∈ dg.edges, e.1.1 < dg.nodes.length ∧ e.2.1 < dg.nodes.length := by
    intro e he
    obtain ⟨_, f, hc, hp⟩ := hn.dg1 e he
    exact ⟨conc_lt hc, prem_lt hp⟩
  have hsrc_lt : ∀ (v : Nat) (c : Nat × Nat), src[v]? = some c → c.1 < dg.nodes.length := by
    intro v c h
    have hv : v < g.premises.length := by
      rw [← ok.len]; exact (List.getElem?_eq_some_iff.1 h).1
    have := ok.srcFact v c h
    rw [List.getElem?_eq_getElem hv] at this
    exact conc_lt this
  refine
    { inst := ?_, dg1 := ?_, dg2 := ?_, dg2u := ?_, dg3 := ?_, dg4 := ?_, n1 := ?_,
      kuUnique := ?_, kdUnique := ?_, kdBeforeKu := ?_, forbiddenKD := ?_, kuCtor := ?_ }
  · intro g' hg'
    simp only [addNode, List.mem_append, List.mem_singleton] at hg'
    rcases hg' with hg' | rfl
    · exact hn.inst g' hg'
    · exact ok.inst
  · intro e he
    rcases mem_addNode_edges he with he | ⟨v, hv, he2⟩
    · obtain ⟨hlt, f, hc, hp⟩ := hn.dg1 e he
      have h1 := hedge_old e he
      refine ⟨hlt, f, ?_, ?_⟩
      · rw [addNode_conc]; simp [h1.1, hc]
      · rw [addNode_prem]; simp [h1.2, hp]
    · have hlt := hsrc_lt v _ hv
      have hvl : v < g.premises.length := by
        rw [← ok.len]; exact (List.getElem?_eq_some_iff.1 hv).1
      refine ⟨by rw [he2]; exact hlt, g.premises[v], ?_, ?_⟩
      · rw [addNode_conc]; simp only [hlt, ↓reduceIte]
        rw [ok.srcFact v _ hv, List.getElem?_eq_getElem hvl]
      · rw [he2, addNode_prem]; simp [List.getElem?_eq_getElem hvl]
  · intro p f hp
    rw [addNode_prem] at hp
    split at hp
    · obtain ⟨e, he, he2⟩ := hn.dg2 p f hp
      exact ⟨e, List.mem_append_left _ he, he2⟩
    · split at hp
      · next h2 =>
        have hvl : p.2 < src.length := by
          rw [ok.len]; exact (List.getElem?_eq_some_iff.1 hp).1
        obtain ⟨c, hc⟩ : ∃ c, src[p.2]? = some c := ⟨src[p.2], List.getElem?_eq_getElem hvl⟩
        refine ⟨(c, (dg.nodes.length, p.2)), new_edge_mem hc, ?_⟩
        obtain ⟨p1, p2⟩ := p
        simp only at h2
        simp [h2]
      · cases hp
  · intro e he e' he' heq
    rcases mem_addNode_edges he with he | ⟨v, hv, he2⟩ <;>
      rcases mem_addNode_edges he' with he' | ⟨v', hv', he2'⟩
    · exact hn.dg2u e he e' he' heq
    · have := (hedge_old e he).2; rw [heq, he2'] at this; simp at this
    · have := (hedge_old e' he').2; rw [← heq, he2] at this; simp at this
    · rw [he2, he2'] at heq
      simp only [Prod.mk.injEq, true_and] at heq
      subst heq
      rw [hv] at hv'
      exact Option.some.inj hv'
  · intro e he e' he' heq hlin
    obtain ⟨f, hf, hfp⟩ := hlin
    rcases mem_addNode_edges he with he | ⟨v, hv, he2⟩ <;>
      rcases mem_addNode_edges he' with he' | ⟨v', hv', he2'⟩
    · have h1 := hedge_old e he
      rw [addNode_conc] at hf
      simp only [h1.1, ↓reduceIte] at hf
      exact hn.dg3 e he e' he' heq ⟨f, hf, hfp⟩
    · have hlt := hsrc_lt v' _ hv'
      rw [addNode_conc, heq] at hf
      simp only [hlt, ↓reduceIte] at hf
      exact absurd heq ((ok.srcLin v' _ hv' ⟨f, hf, hfp⟩).1 e he)
    · have hlt := hsrc_lt v _ hv
      rw [addNode_conc] at hf
      simp only [hlt, ↓reduceIte] at hf
      exact absurd heq.symm ((ok.srcLin v _ hv ⟨f, hf, hfp⟩).1 e' he')
    · have hlt := hsrc_lt v _ hv
      rw [addNode_conc] at hf
      simp only [hlt, ↓reduceIte] at hf
      rw [heq] at hv
      have := (ok.srcLin v' _ hv' ⟨f, by rw [← heq]; exact hf, hfp⟩).2 v hv
      rw [he2, he2', this]
  · intro i j g1 g2 h1 h2 hf1 hf2 hc
    rcases addNode_node dg g src h1 with ⟨hi, h1'⟩ | ⟨hi, hg1⟩ <;>
      rcases addNode_node dg g src h2 with ⟨hj, h2'⟩ | ⟨hj, hg2⟩
    · exact hn.dg4 i j g1 g2 h1' h2' hf1 hf2 hc
    · subst hg2; exact absurd hc (ok.fresh hf2 i g1 h1' hf1)
    · subst hg1; exact absurd hc.symm (ok.fresh hf1 j g2 h2' hf2)
    · omega
  · intro g' hg' fa hfa m hm
    simp only [addNode, List.mem_append, List.mem_singleton] at hg'
    rcases hg' with hg' | rfl
    · exact hn.n1 g' hg' fa hfa m hm
    · exact ok.irr fa hfa m hm
  · intro i j m hi hj
    rcases addNode_kuConc dg g src hi with ⟨hi1, hi2⟩ | ⟨rfl, hc⟩ <;>
      rcases addNode_kuConc dg g src hj with ⟨hj1, hj2⟩ | ⟨rfl, hc'⟩
    · exact hn.kuUnique i j m hi2 hj2
    · exact absurd hi2 (ok.ku m hc' i)
    · exact absurd hj2 (ok.ku m hc j)
    · rfl
  · intro i j m hi hj
    rcases addNode_kdConc dg g src hi with ⟨hi1, hi2⟩ | ⟨rfl, hc⟩ <;>
      rcases addNode_kdConc dg g src hj with ⟨hj1, hj2⟩ | ⟨rfl, hc'⟩
    · exact hn.kdUnique i j m hi2 hj2
    · exact absurd hi2 ((ok.kd m hc').1 i)
    · exact absurd hj2 ((ok.kd m hc).1 j)
    · rfl
  · intro i j m hi hj
    rcases addNode_kdConc dg g src hi with ⟨hi1, hi2⟩ | ⟨rfl, hc⟩ <;>
      rcases addNode_kuConc dg g src hj with ⟨hj1, hj2⟩ | ⟨rfl, hc'⟩
    · exact hn.kdBeforeKu i j m hi2 hj2
    · exact hi1
    · exact absurd hj2 ((ok.kd m hc).2.1 j)
    · rw [hc] at hc'; simp at hc'
  · intro i m hi
    rcases addNode_kdConc dg g src hi with ⟨_, hi2⟩ | ⟨rfl, hc⟩
    · exact hn.forbiddenKD i m hi2
    · exact (ok.kd m hc).2.2
  · intro j m hj f hf args he
    rcases addNode_kuConc dg g src hj with ⟨hj1, hj2⟩ | ⟨rfl, hc⟩
    · obtain ⟨h1, h2⟩ := hn.kuCtor j m hj2 f hf args he
      refine ⟨fun g' hg' => h1 g' ?_, fun a ha => ?_⟩
      · rwa [addNode_node_lt dg g src hj1] at hg'
      · obtain ⟨i, hi, hki⟩ := h2 a ha
        exact ⟨i, hi, kuConc_mono g src hki⟩
    · obtain ⟨h1, h2⟩ := ok.ctor m hc f hf args he
      have hlt : ∀ {i : Nat} {a : Msg FN PN}, dg.kuConc i a → i < dg.nodes.length := by
        intro i a ⟨g', hg', _⟩
        exact (List.getElem?_eq_some_iff.1 hg').1
      refine ⟨fun g' hg' => ?_, fun a ha => ?_⟩
      · rw [addNode_node_len] at hg'
        cases hg'
        exact h1
      · obtain ⟨i, hki⟩ := h2 a ha
        exact ⟨i, hlt hki, kuConc_mono g src hki⟩

/-- The empty graph is normal. -/
theorem normal_empty (ND : NDSpec) (T : Theory) : (⟨[], []⟩ : DGraph FN PN).NormalCore ND T := by
  refine
    { inst := ?_, dg1 := ?_, dg2 := ?_, dg2u := ?_, dg3 := ?_, dg4 := ?_, n1 := ?_,
      kuUnique := ?_, kdUnique := ?_, kdBeforeKu := ?_, forbiddenKD := ?_, kuCtor := ?_ } <;>
    simp [DGraph.prem, DGraph.kuConc, DGraph.kdConc]

end Tamarin.Cert.NormalForm
