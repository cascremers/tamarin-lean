/-
  Merging nodes (Tamarin's `enforceNodeUniqueness` and `enforceEdgeUniqueness` in
  `Simplify.hs`).

  Two node variables denote the same node of every model if (`Same`):
  * both are `Fresh` instances with the same conclusion (DG4);
  * both have edges from the same conclusion index into the same premise (DG2, unique
    incoming edges);
  * both receive edges at the same premise index from the same linear conclusion (DG3);
  * both have the single conclusion `KD(t)` for the same `t` (unique `KD` conclusions);
  * both carry the action `KU(m)` for the same `m` (unique `KU` conclusions, since every
    rule with a `KU` action has that `KU` as its only conclusion);
  * the system states `#i = #j`.
  `mergeStep` then renames one into the other (`System.substT`). Two node constraints with
  the same variable denote the same rule instance: `nodeUnifyStep` unifies them and keeps
  one. When incoming edges into one premise come from different conclusion indices, or a
  linear conclusion feeds different premise indices, there is no model (`clashInStep`,
  `clashLinStep`).

  The conditions of `Same` compare terms of the system syntactically, which is sufficient
  modulo the axioms of AC and commutative symbols: equal terms have equal canonical
  instances. `nodeUnifyStep` unifies with the checker's unifier and gives one system for
  each unifier of the answer.
-/
import TamarinCertCore.NodeSteps

namespace Tamarin.Cert

open Tamarin.Semantics

set_option linter.unusedSimpArgs false

/-! ## Renaming node variables in systems -/

def Node.substT (r : TimepointVar → TimepointVar) (n : Node) : Node := { n with id := r n.id }

def renPos (r : TimepointVar → TimepointVar) (e : NodePos × NodePos) : NodePos × NodePos :=
  ((r e.1.1, e.1.2), (r e.2.1, e.2.2))

/-- Rename the node (timepoint) variables of a system. -/
def System.substT (r : TimepointVar → TimepointVar) (Γ : System) : System where
  nodes := Γ.nodes.map (Node.substT r)
  edges := Γ.edges.map (renPos r)
  chains := Γ.chains.map (renPos r)
  less := Γ.less.map (fun p => (r p.1, r p.2))
  formulas := Γ.formulas.map (GF.substT r)
  disjs := Γ.disjs
  iface := Γ.iface.substT r

/-- `j ↦ i`. -/
def renOne (j i : TimepointVar) (t : TimepointVar) : TimepointVar := if t = j then i else t

def System.eraseNode (Γ : System) (n : Node) : System := { Γ with nodes := Γ.nodes.erase n }

variable {FN PN : Type} [PubConst PN] {ND : NDSpec}

omit [PubConst PN] in
theorem atNode_inj {θ : Valuation FN PN} {t : TimepointVar} {k l : Nat} (hk : AtNode θ t k)
    (hl : AtNode θ t l) : k = l := by
  simp only [AtNode] at hk hl
  rw [hk] at hl
  have := Rat.natCast_inj.1 hl
  omega

/-- **Renaming node variables keeps a model** that gives each variable the value of its
    image, if no bound timepoint variable is captured. -/
theorem System.holds_substT {sig : Signature} {dg : DGraph FN PN} {θ : Valuation FN PN}
    {r : TimepointVar → TimepointVar} {Γ : System} (h : ∀ t, θ.time (r t) = θ.time t)
    (hc : ∀ g ∈ Γ.formulas, NoCapT r g.toFormula ∨ g.substT r = g) (hΓ : Γ.Holds dg sig θ) :
    (Γ.substT r).Holds dg sig θ := by
  have hθ : θ.compT r = θ := valuation_ext (fun _ => rfl) (fun t => h t)
  refine { nodes := ?_, edges := ?_, chains := ?_, less := ?_, formulas := ?_, disjs := hΓ.disjs }
  · intro n hn
    obtain ⟨n', hn', rfl⟩ := List.mem_map.1 hn
    obtain ⟨k, hk, hg⟩ := hΓ.nodes n' hn'
    refine ⟨k, ?_, hg⟩
    simp only [AtNode, Node.substT] at hk ⊢
    rw [h]; exact hk
  · intro e he
    obtain ⟨e', he', rfl⟩ := List.mem_map.1 he
    obtain ⟨k, l, hk, hl, hd⟩ := hΓ.edges e' he'
    refine ⟨k, l, ?_, ?_, hd⟩
    · simp only [AtNode, renPos] at hk ⊢; rw [h]; exact hk
    · simp only [AtNode, renPos] at hl ⊢; rw [h]; exact hl
  · intro e he
    obtain ⟨e', he', rfl⟩ := List.mem_map.1 he
    obtain ⟨k, l, hk, hl, hd⟩ := hΓ.chains e' he'
    refine ⟨k, l, ?_, ?_, hd⟩
    · simp only [AtNode, renPos] at hk ⊢; rw [h]; exact hk
    · simp only [AtNode, renPos] at hl ⊢; rw [h]; exact hl
  · intro p hp
    obtain ⟨p', hp', rfl⟩ := List.mem_map.1 hp
    simp only [h]
    exact hΓ.less p' hp'
  · intro g hg
    obtain ⟨g', hg', rfl⟩ := List.mem_map.1 hg
    rcases hc g' hg' with hcap | heq
    · rw [GF.toFormula_substT, Sat_compT _ _ _ _ hcap, hθ]
      exact hΓ.formulas g' hg'
    · rw [heq]
      exact hΓ.formulas g' hg'

theorem System.holds_eraseNode {sig : Signature} {dg : DGraph FN PN} {θ : Valuation FN PN}
    {Γ : System} {n : Node} (h : Γ.Holds dg sig θ) : (Γ.eraseNode n).Holds dg sig θ :=
  { h with nodes := fun n' hn' => h.nodes n' (List.mem_of_mem_erase hn') }

/-! ## Why two node variables denote the same node -/

/-- The single conclusion `KD(t)`. -/
def isKDConcs : List (Semantics.Fact TheoryTerm) → Bool
  | [⟨"KD", true, [_]⟩] => true
  | _ => false

theorem isKDConcs_spec : ∀ {l : List (Semantics.Fact TheoryTerm)}, isKDConcs l = true → ∃ t, l = [kdFact t]
  | [⟨"KD", true, [t]⟩], _ => ⟨t, rfl⟩
  | [], h => by simp [isKDConcs] at h
  | [⟨n, p, args⟩], h => by
    unfold isKDConcs at h
    split at h
    · rename_i t heq
      exact ⟨t, heq⟩
    · cases h
  | _ :: _ :: _, h => by simp [isKDConcs] at h

/-- Every rule with a `KU(t)` action has the single conclusion `KU(t)`. -/
def kuActsConcs (ND : NDSpec) (T : Theory) : Bool :=
  (dgRules ND T).all (fun r => r.rule.actions.all (fun a =>
    a.name != "KU" || match a.args with
      | [t] => r.rule.conclusions == [kuFact t]
      | _ => false))

/-- The reasons for merging two node variables. -/
inductive Same where
  /-- DG4: both are `Fresh` instances with the same conclusion. -/
  | fresh
  /-- DG2: edges `(i, u) ↣ p` and `(j, u) ↣ p`. -/
  | edgeIn (u : Nat) (p : NodePos)
  /-- DG3: edges `c ↣ (i, v)` and `c ↣ (j, v)` from a linear conclusion `c`. -/
  | linear (c : NodePos) (v : Nat)
  /-- Unique `KD` conclusions: both have the single conclusion `KD(t)`. -/
  | kd
  /-- Unique `KU` conclusions: both carry the action `KU(m)`. -/
  | ku (m : TheoryTerm)
  /-- The system states `#i = #j` (or `#j = #i`). -/
  | teq
  deriving Repr

/-- A linear conclusion of a node of the system. -/
def linearConc (Γ : System) (c : NodePos) : Prop :=
  ∃ n ∈ Γ.nodes, n.id = c.1 ∧ ∃ f ∈ n.conclusions[c.2]?, f.persistent = false

instance (Γ : System) (c : NodePos) : Decidable (linearConc Γ c) := by
  unfold linearConc; infer_instance

/-- The reason holds in the system. `ka` is `kuActsConcs ND T`, computed once per check
    (`Tabs`, `Cert/Check.lean`). -/
def Same.ok (T : Theory) (ka : Bool) (Γ : System) (i j : TimepointVar) : Same → Prop
  | .fresh => ∃ ni ∈ Γ.nodes, ni.id = i ∧ ni.ref = .fresh ∧
      ∃ nj ∈ Γ.nodes, nj.id = j ∧ nj.ref = .fresh ∧
        Facts.eqv (sigSyms T.sig) nj.conclusions ni.conclusions = true
  | .edgeIn u p => ((i, u), p) ∈ Γ.edges ∧ ((j, u), p) ∈ Γ.edges
  | .linear c v => (c, (i, v)) ∈ Γ.edges ∧ (c, (j, v)) ∈ Γ.edges ∧ linearConc Γ c
  | .kd => ∃ ni ∈ Γ.nodes, ni.id = i ∧ isKDConcs ni.conclusions = true ∧
      ∃ nj ∈ Γ.nodes, nj.id = j ∧ Facts.eqv (sigSyms T.sig) nj.conclusions ni.conclusions = true
  | .ku m => ka = true ∧ normalTerm T Γ m = true ∧
      Γ.hasAtom (sigSyms T.sig) (.action (kuAct m) i) = true ∧
      Γ.hasAtom (sigSyms T.sig) (.action (kuAct m) j) = true
  | .teq => GF.ato (.teq i j) ∈ Γ.formulas ∨ GF.ato (.teq j i) ∈ Γ.formulas

instance (T : Theory) (ka : Bool) (Γ : System) (i j : TimepointVar) (s : Same) :
    Decidable (s.ok T ka Γ i j) := by
  cases s <;> unfold Same.ok <;> infer_instance

theorem linearConc_sound {T : Theory} {Γ : System} {dg : DGraph FN PN} {θ : Valuation FN PN}
    (hM : Model ND T Γ dg θ) {c : NodePos} (hc : linearConc Γ c) {k : Nat} (hk : AtNode θ c.1 k) :
    ∃ f, dg.conc (k, c.2) = some f ∧ f.persistent = false := by
  obtain ⟨n, hn, hid, f, hf, hp⟩ := hc
  obtain ⟨k', hk', hg⟩ := hM.holds.nodes n hn
  rw [hid] at hk'
  rw [atNode_inj hk hk']
  refine ⟨f.instC (sigSyms T.sig) θ.msg, ?_, hp⟩
  simp only [DGraph.conc, hg, Option.bind_some, Node.inst, List.getElem?_map]
  rw [Option.mem_def] at hf
  rw [hf]; rfl

section Sound

/-- The node of a `KU(m)` action that holds has the single conclusion `KU(m)`. -/
theorem ku_witness_sat {T : Theory} {Γ : System} {dg : DGraph FN PN} {θ : Valuation FN PN}
    (hM : Model ND T Γ dg θ) (hfr : EqFacts FN PN T.sig) (hku : kuActsConcs ND T = true) {m : TheoryTerm}
    (hm : normalTerm T Γ m = true) {i : TimepointVar}
    (hsat : Sat T.sig (dg.trace T.sig.equations) θ (.action (kuAct m) i)) :
    ∃ k, AtNode θ i k ∧ dg.kuConc k (cn (sigSyms T.sig) (m.inst θ.msg)) := by
  obtain ⟨k, g, hk, hg, ri, r, hri, ρ, _, hgr, ai, a, hai, haeq⟩ :=
    action_witness hM hfr (by simpa [kuAct] using hm) hsat
  refine ⟨k, hk, g, hg, ?_⟩
  have hrmem : r ∈ dgRules ND T := List.mem_of_getElem? hri
  have hamem : a ∈ r.rule.actions := List.mem_of_getElem? hai
  have hc := List.all_eq_true.1 (List.all_eq_true.1 hku r hrmem) a hamem
  obtain ⟨an, ap, aargs⟩ := a
  simp only [Semantics.Fact.instC, kuAct, Semantics.Fact.mk.injEq] at haeq
  obtain ⟨rfl, rfl, hargs⟩ := haeq
  simp only [bne_self_eq_false, Bool.false_or] at hc
  match aargs, hargs, hc with
  | [], hargs, _ => simp at hargs
  | _ :: _ :: _, hargs, _ => simp at hargs
  | [t], hargs, hc =>
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hargs
    simp only [beq_iff_eq] at hc
    rw [hgr]
    simp only [NRule.instC, hc, kuFact, Semantics.Fact.instC, List.map_cons, List.map_nil, hargs]

/-- The node of a `KU(m)` action of the system has the single conclusion `KU(m)`. -/
theorem ku_witness {T : Theory} {Γ : System} {dg : DGraph FN PN} {θ : Valuation FN PN}
    (hM : Model ND T Γ dg θ) (hfr : EqFacts FN PN T.sig) (hku : kuActsConcs ND T = true) {m : TheoryTerm}
    (hm : normalTerm T Γ m = true) {i : TimepointVar}
    (hi : Γ.hasAtom (sigSyms T.sig) (.action (kuAct m) i) = true) :
    ∃ k, AtNode θ i k ∧ dg.kuConc k (cn (sigSyms T.sig) (m.inst θ.msg)) :=
  ku_witness_sat hM hfr hku hm (hasAtom_sat hM hi)

/-- **The reasons are sound**: both node variables denote the same node. -/
theorem Same.sound {T : Theory} {Γ : System} {dg : DGraph FN PN} {θ : Valuation FN PN}
    (hM : Model ND T Γ dg θ) (hfr : EqFacts FN PN T.sig) {i j : TimepointVar} :
    ∀ s : Same, s.ok T (kuActsConcs ND T) Γ i j → θ.time i = θ.time j
  | .fresh, ⟨ni, hni, hi, hfi, nj, hnj, hj, hfj, hcs⟩ => by
    obtain ⟨ki, hki, hgi⟩ := hM.holds.nodes ni hni
    obtain ⟨kj, hkj, hgj⟩ := hM.holds.nodes nj hnj
    have hcs' := Facts.eqv_instC (sigAxioms T.sig) θ.msg hcs
    have := hM.normal.dg4 ki kj _ _ hgi hgj (by simp [Node.inst, hfi]) (by simp [Node.inst, hfj])
      (by simp [Node.inst, hcs'])
    subst this
    rw [hi] at hki; rw [hj] at hkj
    simp only [AtNode] at hki hkj
    rw [hki, hkj]
  | .edgeIn u p, ⟨h1, h2⟩ => by
    obtain ⟨k1, l1, hk1, hl1, hd1⟩ := hM.holds.edges _ h1
    obtain ⟨k2, l2, hk2, hl2, hd2⟩ := hM.holds.edges _ h2
    simp only at hk1 hl1 hk2 hl2 hd1 hd2
    have hl := atNode_inj hl1 hl2
    subst hl
    have := hM.normal.dg2u _ hd1 _ hd2 rfl
    simp only [Prod.mk.injEq] at this
    obtain ⟨rfl, -⟩ := this
    simp only [AtNode] at hk1 hk2
    rw [hk1, hk2]
  | .linear c v, ⟨h1, h2, hlin⟩ => by
    obtain ⟨k1, l1, hk1, hl1, hd1⟩ := hM.holds.edges _ h1
    obtain ⟨k2, l2, hk2, hl2, hd2⟩ := hM.holds.edges _ h2
    simp only at hk1 hl1 hk2 hl2 hd1 hd2
    have hk := atNode_inj hk1 hk2
    subst hk
    have := hM.normal.dg3 _ hd1 _ hd2 rfl (linearConc_sound hM hlin hk1)
    simp only [Prod.mk.injEq] at this
    obtain ⟨rfl, -⟩ := this
    simp only [AtNode] at hl1 hl2
    rw [hl1, hl2]
  | .kd, ⟨ni, hni, hi, hkd, nj, hnj, hj, hcs⟩ => by
    obtain ⟨t, ht⟩ := isKDConcs_spec hkd
    obtain ⟨ki, hki, hgi⟩ := hM.holds.nodes ni hni
    obtain ⟨kj, hkj, hgj⟩ := hM.holds.nodes nj hnj
    have hci : dg.kdConc ki (cn (sigSyms T.sig) (t.inst θ.msg)) :=
      ⟨_, hgi, by simp [Node.inst, ht, kdFact, Semantics.Fact.instC]⟩
    have hcs' := Facts.eqv_instC (sigAxioms T.sig) θ.msg hcs
    have hcj : dg.kdConc kj (cn (sigSyms T.sig) (t.inst θ.msg)) :=
      ⟨_, hgj, by
        have hc : (nj.inst (sigSyms T.sig) θ.msg).conclusions =
            (ni.inst (sigSyms T.sig) θ.msg).conclusions := by simpa [Node.inst] using hcs'
        rw [hc]; simp [Node.inst, ht, kdFact, Semantics.Fact.instC]⟩
    have := hM.normal.kdUnique _ _ _ hci hcj
    subst this
    rw [hi] at hki; rw [hj] at hkj
    simp only [AtNode] at hki hkj
    rw [hki, hkj]
  | .ku m, ⟨hku, hm, hi, hj⟩ => by
    obtain ⟨ki, hki, hci⟩ := ku_witness hM hfr hku hm hi
    obtain ⟨kj, hkj, hcj⟩ := ku_witness hM hfr hku hm hj
    have := hM.normal.kuUnique _ _ _ hci hcj
    subst this
    simp only [AtNode] at hki hkj
    rw [hki, hkj]
  | .teq, h => by
    rcases h with h | h
    · have := hM.holds.formulas _ h
      simpa [GF.toFormula, GAtom.toFormula, Sat] using this
    · have := hM.holds.formulas _ h
      simp only [GF.toFormula, GAtom.toFormula, Sat] at this
      exact this.symm

end Sound

/-! ## Merging -/

private def GF.freshTime (g : GF) (i : TimepointVar) : Bool :=
  g.checkBound (fun | .msg _ => true | .time j => decide (j ≠ i))

private theorem GF.freshTime_iff (g : GF) (i : TimepointVar) :
    g.freshTime i = true ↔ i ∉ g.toFormula.tbinders := by
  refine (GF.checkBound_iff g (fun _ => true) (fun j => decide (j ≠ i))).trans ?_
  simp
  grind

/-- Merge node variable `j` into `i`. `ka` is `kuActsConcs ND T`, computed once per check. -/
def mergeStep (T : Theory) (ka : Bool) (why : Same) (i j : TimepointVar) (Γ : System) :
    Option (List System) :=
  -- no formula binds `i` where renaming `j` to `i` changes it
  if why.ok T ka Γ i j ∧ ∀ g ∈ Γ.formulas, g.freshTime i ∨ g.substT (renOne j i) = g then
    some [Γ.substT (renOne j i)]
  else none

theorem mergeStep_complete {T : Theory} {ka : Bool} {why : Same}
    {i j : TimepointVar} {Γ : System} {Γs : List System}
    (hfr : EqFacts FN PN T.sig) (hka : ka = kuActsConcs ND T) (h : mergeStep T ka why i j Γ = some Γs) :
    Complete FN PN ND T Γ Γs := by
  subst hka
  intro dg θ hM
  unfold mergeStep at h
  split at h
  · rename_i hc
    obtain ⟨hwhy, hb⟩ := hc
    cases h
    have hij := why.sound hM hfr hwhy
    have hr : ∀ t, θ.time (renOne j i t) = θ.time t := by
      intro t
      simp only [renOne]
      split
      · rename_i ht; subst ht; exact hij
      · rfl
    refine ⟨_, List.mem_singleton_self _, θ, { hM with holds := System.holds_substT hr ?_ hM.holds },
      Iface.val_substT (fun _ _ => rfl) (fun t _ => hr t)⟩
    · intro g hg
      rcases hb g hg with hb | heq
      · left
        intro b hbm t ht
        simp only [renOne] at ht
        split at ht
        · subst ht; exact absurd hbm ((GF.freshTime_iff g i).1 hb)
        · exact ht
      · exact .inr heq
  · cases h

/-! ## Clashes -/

/-- Edges into one premise from different conclusion indices (DG2: the source is unique). -/
def clashInStep (e1 e2 : NodePos × NodePos) (Γ : System) : Option (List System) :=
  if e1 ∈ Γ.edges ∧ e2 ∈ Γ.edges ∧ e1.2 = e2.2 ∧ e1.1.2 ≠ e2.1.2 then some []
  else none

/-- Edges from one linear conclusion into different premise indices (DG3: the target is
    unique). -/
def clashLinStep (e1 e2 : NodePos × NodePos) (Γ : System) : Option (List System) :=
  if e1 ∈ Γ.edges ∧ e2 ∈ Γ.edges ∧ e1.1 = e2.1 ∧ linearConc Γ e1.1 ∧ e1.2.2 ≠ e2.2.2 then some []
  else none

theorem clashIn_complete {T : Theory} {e1 e2 : NodePos × NodePos} {Γ : System}
    {Γs : List System} (h : clashInStep e1 e2 Γ = some Γs) : Complete FN PN ND T Γ Γs := by
  intro dg θ hM
  unfold clashInStep at h
  split at h
  · rename_i hc
    obtain ⟨h1, h2, hp, hu⟩ := hc
    obtain ⟨k1, l1, hk1, hl1, hd1⟩ := hM.holds.edges _ h1
    obtain ⟨k2, l2, hk2, hl2, hd2⟩ := hM.holds.edges _ h2
    rw [hp] at hl1
    have hl := atNode_inj hl1 hl2
    subst hl
    have := hM.normal.dg2u _ hd1 _ hd2 (by simp [hp])
    simp only [Prod.mk.injEq] at this
    exact absurd this.2 hu
  · cases h

theorem clashLin_complete {T : Theory} {e1 e2 : NodePos × NodePos} {Γ : System}
    {Γs : List System} (h : clashLinStep e1 e2 Γ = some Γs) : Complete FN PN ND T Γ Γs := by
  intro dg θ hM
  unfold clashLinStep at h
  split at h
  · rename_i hc
    obtain ⟨h1, h2, hc1, hlin, hv⟩ := hc
    obtain ⟨k1, l1, hk1, hl1, hd1⟩ := hM.holds.edges _ h1
    obtain ⟨k2, l2, hk2, hl2, hd2⟩ := hM.holds.edges _ h2
    rw [hc1] at hk1
    have hk := atNode_inj hk1 hk2
    subst hk
    have := hM.normal.dg3 _ hd1 _ hd2 (by simp [hc1]) (linearConc_sound hM hlin (hc1 ▸ hk2))
    simp only [Prod.mk.injEq] at this
    exact absurd this.2 hv
  · cases h

/-! ## Two node constraints for one node variable -/

/-- A fact as a term, so that the facts of two nodes unify as one term. -/
def factTerm (f : Semantics.Fact TheoryTerm) : TheoryTerm :=
  .app (f.name ++ if f.persistent then "!" else "") f.args

/-- A node's facts as one fact. -/
def nodeFact (n : Node) : Semantics.Fact TheoryTerm :=
  ⟨"node", false, [.app "premises" (n.premises.map factTerm), .app "actions" (n.actions.map factTerm),
    .app "conclusions" (n.conclusions.map factTerm)]⟩

/-- A ground fact as a message, as `factTerm` builds it, canonical at its root. -/
noncomputable def sfactMsg (S : ACSyms) (g : SFact FN PN) : Msg FN PN :=
  cnApp S (g.name ++ if g.persistent then "!" else "") g.args

theorem factTerm_inst (S : ACSyms) (θ : Semantics.GSubst FN PN) (f : Semantics.Fact TheoryTerm) :
    cn S ((factTerm f).inst θ) = sfactMsg S (f.instC S θ) := by
  cases f
  simp only [factTerm, Term.inst_var, Term.inst_pub, Term.inst_app, sfactMsg, Semantics.Fact.instC,
    cn_app, List.map_map]
  rfl

theorem app_factTerms_inst (S : ACSyms) (θ : Semantics.GSubst FN PN) (s : String)
    (l : List (Semantics.Fact TheoryTerm)) :
    cn S ((Term.app s (l.map factTerm)).inst θ) = cnApp S s ((l.map (·.instC S θ)).map (sfactMsg S)) := by
  simp only [Term.inst_var, Term.inst_pub, Term.inst_app, List.map_map, cn_app]
  congr 1
  exact List.map_congr_left (fun f _ => factTerm_inst S θ f)

theorem nodeFact_instC_eq (S : ACSyms) (θ : Semantics.GSubst FN PN) (n : Node) :
    (nodeFact n).instC S θ = ⟨"node", false,
      [cnApp S "premises" ((n.premises.map (·.instC S θ)).map (sfactMsg S)),
       cnApp S "actions" ((n.actions.map (·.instC S θ)).map (sfactMsg S)),
       cnApp S "conclusions" ((n.conclusions.map (·.instC S θ)).map (sfactMsg S))]⟩ := by
  simp only [nodeFact, Semantics.Fact.instC, List.map_cons, List.map_nil, app_factTerms_inst]

theorem nodeFact_instC {S : ACSyms} {θ : Semantics.GSubst FN PN} {n1 n2 : Node}
    (h : n1.inst S θ = n2.inst S θ) : (nodeFact n1).instC S θ = (nodeFact n2).instC S θ := by
  simp only [Node.inst, GInst.mk.injEq] at h
  obtain ⟨_, hp, ha, hc⟩ := h
  rw [nodeFact_instC_eq, nodeFact_instC_eq, hp, ha, hc]

/-- Unify the first two constraints at a node. The builder needs the
    bindings as well as the resulting system to follow the branch. -/
def unifyNodesWith {α : Type} (emit : System → Subst → α) (U : Unifier) (Γ : System)
    (n1 n2 : Node) : Option (List α) :=
  if n1.ref ≠ n2.ref then some []
  else unifyInWith emit U (Γ.eraseNode n2) (nodeFact n1) (nodeFact n2)

/-- Two node constraints for node variable `i`: unify their facts and keep one. -/
def nodeUnifyStep (U : Unifier) (i : TimepointVar) (Γ : System) :
    Option (List System) :=
  match Γ.nodes.filter (fun n => n.id == i) with
  | n1 :: n2 :: _ => unifyNodesWith System.applySubst U Γ n1 n2
  | _ => none

theorem nodeUnifyStep_complete {T : Theory} {i : TimepointVar} {Γ : System}
    {Γs : List System} {U : Unifier} (hU : U.Sound FN PN T.sig)
    (h : nodeUnifyStep U i Γ = some Γs) : Complete FN PN ND T Γ Γs := by
  intro dg θ hM
  unfold nodeUnifyStep at h
  split at h
  · rename_i n1 n2 rest hf
    have hm1 : n1 ∈ Γ.nodes.filter (fun n => n.id == i) := by rw [hf]; exact List.mem_cons_self
    have hm2 : n2 ∈ Γ.nodes.filter (fun n => n.id == i) := by
      rw [hf]; exact List.mem_cons_of_mem _ List.mem_cons_self
    simp only [List.mem_filter, beq_iff_eq] at hm1 hm2
    obtain ⟨k1, hk1, hg1⟩ := hM.holds.nodes n1 hm1.1
    obtain ⟨k2, hk2, hg2⟩ := hM.holds.nodes n2 hm2.1
    rw [hm1.2] at hk1; rw [hm2.2] at hk2
    have hk := atNode_inj hk1 hk2
    subst hk
    rw [hg1] at hg2
    have hinst : n1.inst (sigSyms T.sig) θ.msg = n2.inst (sigSyms T.sig) θ.msg := Option.some.inj hg2
    have hM0 : Model ND T (Γ.eraseNode n2) dg θ :=
      { hM with holds := System.holds_eraseNode hM.holds }
    unfold unifyNodesWith at h
    split at h
    · rename_i href
      have : n1.ref = n2.ref := by
        have := congrArg GInst.ref hinst
        simpa [Node.inst] using this
      exact absurd this href
    · obtain ⟨Γ3, hΓ3, θ', hM', -, hι⟩ := unifyIn_sound hM0 hU (nodeFact_instC hinst) h
      exact ⟨Γ3, hΓ3, θ', hM', hι⟩
  · cases h

/-! ## A merge that keeps its unifiers pending

Tamarin's equation store may keep the unifiers of two merged nodes as a disjunction and
decide among them later. `nodeUnifyDeferStep` does the same for all the nodes of one merge:
it keeps one constraint for each node and adds one pending disjunction with one alternative
for each unifier of all the equations between the merged constraints' facts,
which `disjSplitStep` and `disjFactorStep` then treat as they treat the
variants of a rule. -/

/-- The alternative of a unifier: each variable of the system that the equations or the
    unifier mention, with the unifier's term for it. The variables of the terms are local to
    the alternative; a variable that the unifier leaves alone is paired with itself, which
    ties the local one to the system's. -/
def altOfUnifier (keep : List Var) (E : Eqs) (σ : Subst) : Alt :=
  (((E.flatMap (fun p => p.1.vars ++ p.2.vars)) ++ σ.flatMap (fun b => b.1 :: b.2.vars)).eraseDups.filter
    (fun x => decide (x ∈ keep))).map (fun x => (.var x, σ.app x))

/-- The pairs of node constraints to merge for the node variables `is`: for each of them,
    the first constraint with the variable and each of the others. -/
def dupPairs (Γ : System) (is : List TimepointVar) : List (Node × Node) :=
  is.flatMap fun i =>
    match Γ.nodes.filter (fun n => n.id == i) with
    | n1 :: rest => rest.map (fun n => (n1, n))
    | [] => []

/-- The node constraints for each node variable of `is` (all those of one merge of
    Tamarin's): keep the first of each, with the unifiers of all their facts' equations
    together as the one pending disjunction `id`. -/
def nodeUnifyDeferStep (U : Unifier) (is : List TimepointVar) (id : Nat) (Γ : System) :
    Option (List System) :=
  let ps := dupPairs Γ is
  if ps = [] then none
  else if ps.any (fun p => decide (p.1.ref ≠ p.2.ref)) then some []
  else
    match ps.mapM (fun p => factEqs (nodeFact p.1) (nodeFact p.2)) with
    | none => some []
    | some Es =>
      match U.run Γ.varsM Es.flatten with
      | some σs =>
        some [(ps.foldl (fun Γ' p => Γ'.eraseNode p.2) Γ).addDisjs
          [⟨id, σs.map (altOfUnifier Γ.varsM Es.flatten)⟩]]
      | none => none

/-- **The alternative of a unifier of a complete set holds**: a valuation in normal form
    that respects sorts and is, on `keep`, an instance of the unifier by `θ0`, satisfies the
    unifier's alternative, with the values of `θ0` for its local variables. -/
theorem altOfUnifier_holds {sig : Signature} {keep : List Var} {E : Eqs} {σ : Subst}
    {θ θ0 : Semantics.GSubst FN PN} (hθ0 : θ0.RespectsSorts sig)
    (hnf : ∀ x, IrreducibleMod sig.acEquations sig.rewriteRules (θ x))
    (hagree : ∀ x ∈ keep, Semantics.EqE sig.acEquations ((σ.app x).inst θ0) (θ x)) :
    (altOfUnifier keep E σ).Holds sig θ := by
  have hmem : ∀ p ∈ altOfUnifier keep E σ, ∃ x ∈ keep, p = (.var x, σ.app x) := by
    intro p hp
    simp only [altOfUnifier, List.mem_map, List.mem_filter, decide_eq_true_eq] at hp
    obtain ⟨x, ⟨_, hx⟩, rfl⟩ := hp
    exact ⟨x, hx, rfl⟩
  refine ⟨θ0, hθ0, ?_, ?_⟩
  · intro p hp y hy
    obtain ⟨x, hx, rfl⟩ := hmem p hp
    exact Term.irreducibleMod_inst_var (σ.app x) hy ((hnf x).congr (.symm (hagree x hx)))
  · intro p hp
    obtain ⟨x, hx, rfl⟩ := hmem p hp
    simp only [Term.inst_var]
    exact .symm (hagree x hx)

theorem System.iface_eraseNodes :
    ∀ (ps : List (Node × Node)) (Γ : System), (ps.foldl (fun Γ' p => Γ'.eraseNode p.2) Γ).iface = Γ.iface
  | [], _ => rfl
  | p :: ps, Γ => System.iface_eraseNodes ps (Γ.eraseNode p.2)

theorem Model.eraseNodes {T : Theory} {dg : DGraph FN PN} {θ : Valuation FN PN} :
    ∀ (ps : List (Node × Node)) {Γ : System}, Model ND T Γ dg θ →
      Model ND T (ps.foldl (fun Γ' p => Γ'.eraseNode p.2) Γ) dg θ
  | [], _, hM => hM
  | p :: ps, Γ, hM =>
    Model.eraseNodes ps (Γ := Γ.eraseNode p.2) { hM with holds := System.holds_eraseNode hM.holds }

theorem mapM_some_of_forall {α β : Type} {f : α → Option β} {g : α → β} :
    ∀ {l : List α}, (∀ a ∈ l, f a = some (g a)) → l.mapM f = some (l.map g)
  | [], _ => rfl
  | a :: l, h => by
    have ha := h a List.mem_cons_self
    have hl := mapM_some_of_forall (f := f) (g := g) (l := l)
      (fun b hb => h b (List.mem_cons_of_mem _ hb))
    simp [List.mapM_cons, ha, hl]

theorem nodeUnifyDeferStep_complete {T : Theory} {is : List TimepointVar} {id : Nat} {Γ : System}
    {Γs : List System} {U : Unifier} (hU : U.Sound FN PN T.sig)
    (h : nodeUnifyDeferStep U is id Γ = some Γs) : Complete FN PN ND T Γ Γs := by
  intro dg θ hM
  unfold nodeUnifyDeferStep at h
  dsimp only at h
  -- each pair is two constraints of one node of the graph: the same instance
  have hinst : ∀ p ∈ dupPairs Γ is,
      p.1.inst (sigSyms T.sig) θ.msg = p.2.inst (sigSyms T.sig) θ.msg := by
    intro p hp
    simp only [dupPairs, List.mem_flatMap] at hp
    obtain ⟨i, -, hp⟩ := hp
    split at hp
    · rename_i n1 rest hf
      obtain ⟨n, hn, rfl⟩ := List.mem_map.1 hp
      have hm1 : n1 ∈ Γ.nodes.filter (fun n => n.id == i) := by rw [hf]; exact List.mem_cons_self
      have hm2 : n ∈ Γ.nodes.filter (fun n => n.id == i) := by
        rw [hf]; exact List.mem_cons_of_mem _ hn
      simp only [List.mem_filter, beq_iff_eq] at hm1 hm2
      obtain ⟨k1, hk1, hg1⟩ := hM.holds.nodes n1 hm1.1
      obtain ⟨k2, hk2, hg2⟩ := hM.holds.nodes n hm2.1
      rw [hm1.2] at hk1; rw [hm2.2] at hk2
      have hk := atNode_inj hk1 hk2
      subst hk
      rw [hg1] at hg2
      exact Option.some.inj hg2
    · cases hp
  split at h
  · cases h
  · split at h
    · rename_i href
      obtain ⟨p, hp, hne⟩ := List.any_eq_true.1 href
      have : p.1.ref = p.2.ref := by
        have := congrArg GInst.ref (hinst p hp)
        simpa [Node.inst] using this
      exact absurd this (of_decide_eq_true hne)
    · -- the facts of each pair are equal modulo the axioms under the valuation
      have hE : (dupPairs Γ is).mapM (fun p => factEqs (nodeFact p.1) (nodeFact p.2)) =
          some ((dupPairs Γ is).map (fun p => (nodeFact p.1).args.zip (nodeFact p.2).args)) :=
        mapM_some_of_forall (fun p hp => factEqs_of_instC_eq (nodeFact_instC (hinst p hp)))
      have hsat : SatEqsMod T.sig.acEquations θ.msg
          ((dupPairs Γ is).map (fun p => (nodeFact p.1).args.zip (nodeFact p.2).args)).flatten := by
        intro q hq
        obtain ⟨l, hl, hql⟩ := List.mem_flatten.1 hq
        obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hl
        have hmk := nodeFact_instC (hinst p hp)
        simp only [Semantics.Fact.instC, Semantics.Fact.mk.injEq] at hmk
        exact (cn_eq_iff (sigAxioms T.sig)).1 (zip_of_map_eq hmk.2.2 q hql)
      rw [hE] at h
      simp only at h
      split at h
      · rename_i σs hrun
        cases h
        obtain ⟨σ, hσ, θ0, hθ0, hagree⟩ := hU _ _ _ hrun θ.msg hM.sorts hsat
        refine ⟨_, List.mem_singleton.2 rfl, θ,
          Model.addDisjs (Model.eraseNodes _ hM) (fun d hd => ?_),
          congrArg (Iface.val (sigSyms T.sig) θ) (System.iface_eraseNodes _ Γ)⟩
        simp only [List.mem_singleton] at hd
        subst hd
        exact ⟨_, List.mem_map.2 ⟨σ, hσ, rfl⟩, altOfUnifier_holds hθ0 hM.nf hagree⟩
      · cases h

end Tamarin.Cert
