/-
  Injective fact instances (Tamarin's `simpleInjectiveFactInstances`, and the equations of
  `simpInjectiveFactEqMon` for the positions it finds constant).

  A linear fact `F(t, …)` is injective in a theory if every rule that concludes it either
  takes `Fr(t)` (it creates the instance) or has a premise `F(t, …)` with the same first
  term (it copies the instance), and the conclusions `F` of one rule have different first
  terms (`injConst`, checked on the rules, together with `frOnly`: only `Fresh` concludes
  `Fr`; Tamarin's condition). Then the conclusions `F(n, …)` of a dependency graph for one
  message `n` go back, premise by premise, to one node: the one that takes `Fr(n)`, since
  the `Fresh` node of `n` is unique (DG4) and its linear conclusion feeds one premise (DG3)
  (`conc_origin`, `fr_consumer_unique`).

  The first terms of a rule's conclusions `F` are different terms; their instances are
  different messages, which is proven and not assumed: two that the rule creates take `Fr`
  at two premises, and one `Fresh` conclusion feeds one premise; one that it creates and one
  that it copies would have two nodes taking `Fr` of the message; two that it copies would
  be two conclusions `F(n, …)` with edges into one node, against the thread below.

  A position is constant if every copying rule has the same term there in the premise and
  in the conclusion. Then all facts `F(n, …)` of the graph have the same message at that
  position (`inj_conc_const`, by induction on the positions of the two nodes; for premises
  `inj_prem_const`, each premise being the conclusion at the source of its edge, DG1–2).
  `injConstStep` unifies the two terms at such a position of two premises of the system
  with equal first terms.

  The conclusions `F(n, …)` of an injective fact (`injTag`) form one thread: a node has one
  of them (`conc_tag_unique`), and of two of them, the earlier one has its edge into a node
  that is not after the later one (`inj_thread`; both by one induction, `inj_uniq_thread`). So for an edge from `i` to `k` that carries `F(n, …)`
  and another node `j` with a fact `F(n, …)`: if `j` is after `i` and is not `k`, it is
  after `k` (`inj_order`; Tamarin's `nonInjectiveFactInstances`). `injOrderStep` adds the
  ordering, or closes the system when `i < j < k`. `injEdgeFact` is what it checks of the edge and of `j`, and
  `injEdgeFact_order` the order that gives in a model (for the merge with the last node of the
  induction's step case, `Cert/LastSteps.lean`).

  Modulo the axioms of AC and commutative symbols the nodes carry canonical
  representatives; the check compares the terms of a rule syntactically, and equal terms
  have equal instances and equal representatives.
-/
import TamarinCertCore.FreshOrder

namespace Tamarin.Cert

open Tamarin.Semantics

set_option linter.unusedSimpArgs false

/-- Only `Fresh` concludes `Fr`: the rules with origin `fresh` have its shape, and no other
    rule has a conclusion `Fr`. -/
def frOnly (ND : NDSpec) (T : Theory) : Bool :=
  (dgRules ND T).all (fun r =>
    if r.ref = .fresh then isFreshShape r
    else r.rule.conclusions.all (fun c => c.name != "Fr"))

/-- A linear fact `F` with `ar` arguments. -/
def isTag (F : String) (ar : Nat) (f : Semantics.Fact TheoryTerm) : Bool :=
  f.name == F && !f.persistent && f.args.length == ar

/-- The rule copies the conclusion `c` from a premise `F(t, …)` with the same first term
    and the same term at position `pos`. -/
def copies (F : String) (ar pos : Nat) (r : NRule) (c : Semantics.Fact TheoryTerm) : Bool :=
  r.rule.premises.any (fun p =>
    isTag F ar p && p.args[0]? == c.args[0]? && p.args[pos]? == c.args[pos]?)

/-- The rule takes `Fr(t)` for the first term `t` of the conclusion `c`. -/
def creates (r : NRule) (c : Semantics.Fact TheoryTerm) : Bool :=
  match c.args[0]? with
  | some t => decide (frFact t ∈ r.rule.premises)
  | none => false

/-- **The linear fact `F` with `ar` arguments is injective, and constant at position `pos`**:
    only `Fresh` concludes `Fr`, and in every rule each conclusion `F(t, …)` is copied from a
    premise `F(t, …)` with the same term at `pos`, or the rule takes `Fr(t)`; the first terms
    of the conclusions `F` of a rule are different terms. (Position `0`: the fact is
    injective, Tamarin's condition.) `rs` is the rules of the dependency graphs (`dgRules`)
    and `fo` is `frOnly`, computed once per check (`Tabs`, `Cert/Check.lean`). -/
def injConst (rs : List NRule) (fo : Bool) (F : String) (ar pos : Nat) : Bool :=
  fo &&
  rs.all (fun r =>
    let cs := r.rule.conclusions.filter (isTag F ar)
    cs.all (fun c => copies F ar pos r c || creates r c) &&
      decide ((cs.map (fun c => c.args[0]?)).Nodup))

variable {FN PN : Type} [PubConst PN] {ND : NDSpec}

/-- Two positions of a list whose elements pass `p` and have one image under `f` are one
    position, if the images of the elements that pass `p` are different. -/
theorem idx_unique_of_nodup {α β : Type} {p : α → Bool} {f : α → β} : ∀ {l : List α},
    ((l.filter p).map f).Nodup → ∀ {u1 u2 : Nat} {c1 c2 : α}, l[u1]? = some c1 → p c1 = true →
    l[u2]? = some c2 → p c2 = true → f c1 = f c2 → u1 = u2
  | [], _, _, _, _, _, h1, _, _, _, _ => by simp at h1
  | x :: xs, hnd, u1, u2, c1, c2, h1, hp1, h2, hp2, hf => by
    have hmem : ∀ {u : Nat} {c : α}, xs[u]? = some c → p c = true → f c ∈ (xs.filter p).map f :=
      fun hu hp => List.mem_map.2 ⟨_, List.mem_filter.2 ⟨List.mem_of_getElem? hu, hp⟩, rfl⟩
    rcases u1 with _ | u1 <;> rcases u2 with _ | u2
    · rfl
    · simp only [List.getElem?_cons_zero, Option.some.injEq] at h1
      subst h1
      simp only [List.getElem?_cons_succ] at h2
      have := hmem h2 hp2
      simp only [List.filter_cons, hp1, ↓reduceIte, List.map_cons, List.nodup_cons] at hnd
      exact absurd (hf ▸ this) hnd.1
    · simp only [List.getElem?_cons_zero, Option.some.injEq] at h2
      subst h2
      simp only [List.getElem?_cons_succ] at h1
      have := hmem h1 hp1
      simp only [List.filter_cons, hp2, ↓reduceIte, List.map_cons, List.nodup_cons] at hnd
      exact absurd (hf ▸ this) hnd.1
    · simp only [List.getElem?_cons_succ] at h1 h2
      have hnd' : ((xs.filter p).map f).Nodup := by
        simp only [List.filter_cons] at hnd
        split at hnd
        · simp only [List.map_cons, List.nodup_cons] at hnd; exact hnd.2
        · exact hnd
      rw [idx_unique_of_nodup hnd' h1 hp1 h2 hp2 hf]

theorem instC_args_get (S : ACSyms) (ρ : Semantics.GSubst FN PN) (f : Semantics.Fact TheoryTerm)
    (i : Nat) : (f.instC S ρ).args[i]? = (f.args[i]?).map (fun t => cn S (t.inst ρ)) := by
  simp [Semantics.Fact.instC, List.getElem?_map]

/-- A rule's fact with an instance `F(a)`, linear and with `ar` arguments, is an `F`. -/
theorem isTag_of_instC {S : ACSyms} {ρ : Semantics.GSubst FN PN} {c : Semantics.Fact TheoryTerm}
    {F : String} {ar : Nat} {a : List (Msg FN PN)} (h : c.instC S ρ = ⟨F, false, a⟩)
    (hlen : a.length = ar) : isTag F ar c = true ∧ a = (c.instC S ρ).args := by
  obtain ⟨n, p, args⟩ := c
  simp only [Semantics.Fact.instC, Semantics.Fact.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  simp only [List.length_map] at hlen
  simp [isTag, hlen, Semantics.Fact.instC]

theorem instC_of_isTag {S : ACSyms} {ρ : Semantics.GSubst FN PN} {p : Semantics.Fact TheoryTerm}
    {F : String} {ar : Nat} (h : isTag F ar p = true) :
    p.instC S ρ = ⟨F, false, (p.instC S ρ).args⟩ ∧ (p.instC S ρ).args.length = ar := by
  obtain ⟨n, pers, args⟩ := p
  simp only [isTag, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at h
  obtain ⟨⟨rfl, rfl⟩, hl⟩ := h
  simp [Semantics.Fact.instC, hl]

/-- The source of the edge into a premise `Fr(m)` is a `Fresh` node with the one conclusion
    `Fr(m)`. -/
theorem fr_source {T : Theory} {dg : DGraph FN PN} (hdg : dg.IsDGMod ND T) (hfo : frOnly ND T = true)
    {kc vc : Nat} {m : Msg FN PN} (hp : dg.prem (kc, vc) = some ⟨"Fr", false, [m]⟩) :
    ∃ kf gf, dg.nodes[kf]? = some gf ∧ gf.ref = .fresh ∧
      gf.conclusions = [⟨"Fr", false, [m]⟩] ∧ ((kf, 0), (kc, vc)) ∈ dg.edges := by
  obtain ⟨kf, u, g, he, _, hg, r, hr, ρ, hρ, hgr, c, hc, hce⟩ := prem_source hdg hp
  have hw := List.all_eq_true.1 hfo r hr
  have hcm : c ∈ r.rule.conclusions := List.mem_of_getElem? hc
  have hcn : c.name = "Fr" := by
    have := congrArg Semantics.Fact.name hce
    simpa [Semantics.Fact.instC] using this
  by_cases href : r.ref = .fresh
  · simp only [href, ↓reduceIte] at hw
    obtain ⟨y, hy, hconcs⟩ := isFreshShape_spec hw
    rw [hconcs] at hc
    have hu : u = 0 := by
      rcases u with _ | u
      · rfl
      · simp at hc
    subst hu
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hc
    subst hc
    have hgc : g.conclusions = [⟨"Fr", false, [m]⟩] := by
      rw [hgr]
      simp only [NRule.instC, hconcs, List.map_cons, List.map_nil, List.cons.injEq, and_true]
      exact hce
    exact ⟨kf, g, hg, by rw [hgr]; exact href, hgc, he⟩
  · simp only [href, ↓reduceIte] at hw
    have := List.all_eq_true.1 hw c hcm
    simp [hcn] at this

/-- **One node takes `Fr(m)`.** -/
theorem fr_consumer_unique {T : Theory} {dg : DGraph FN PN} (hdg : dg.IsDGMod ND T)
    (hfo : frOnly ND T = true) {k1 v1 k2 v2 : Nat} {m : Msg FN PN}
    (h1 : dg.prem (k1, v1) = some ⟨"Fr", false, [m]⟩)
    (h2 : dg.prem (k2, v2) = some ⟨"Fr", false, [m]⟩) : k1 = k2 := by
  obtain ⟨kf1, g1, hg1, hr1, hc1, he1⟩ := fr_source hdg hfo h1
  obtain ⟨kf2, g2, hg2, hr2, hc2, he2⟩ := fr_source hdg hfo h2
  have hkk := hdg.dg4 _ _ _ _ hg1 hg2 hr1 hr2 (by rw [hc1, hc2])
  subst hkk
  have hlin : ∃ f, dg.conc (kf1, 0) = some f ∧ f.persistent = false :=
    ⟨⟨"Fr", false, [m]⟩, by simp [DGraph.conc, hg1, hc1], rfl⟩
  have := hdg.dg3 _ he1 _ he2 rfl hlin
  simp only [Prod.mk.injEq] at this
  exact this.1

/-- A node takes `Fr(m)` at one premise. -/
theorem fr_premise_unique {T : Theory} {dg : DGraph FN PN} (hdg : dg.IsDGMod ND T)
    (hfo : frOnly ND T = true) {k v1 v2 : Nat} {m : Msg FN PN}
    (h1 : dg.prem (k, v1) = some ⟨"Fr", false, [m]⟩)
    (h2 : dg.prem (k, v2) = some ⟨"Fr", false, [m]⟩) : v1 = v2 := by
  obtain ⟨kf1, g1, hg1, hr1, hc1, he1⟩ := fr_source hdg hfo h1
  obtain ⟨kf2, g2, hg2, hr2, hc2, he2⟩ := fr_source hdg hfo h2
  have hkk := hdg.dg4 _ _ _ _ hg1 hg2 hr1 hr2 (by rw [hc1, hc2])
  subst hkk
  have hlin : ∃ f, dg.conc (kf1, 0) = some f ∧ f.persistent = false :=
    ⟨⟨"Fr", false, [m]⟩, by simp [DGraph.conc, hg1, hc1], rfl⟩
  have := hdg.dg3 _ he1 _ he2 rfl hlin
  simp only [Prod.mk.injEq] at this
  exact this.2

/-- **Where the conclusions `F(a)` of a node come from**, in a theory where `F` is injective
    and constant at `pos`. Each is copied (`P u`) from a conclusion `F(a')` of an earlier
    node with the same first message and the same message at `pos`, through the node's
    premise `V u`, or its node takes `Fr` of its first message; two conclusions that are not
    copied have different first messages, and two that are copied come through different
    premises. -/
theorem conc_origin {T : Theory} {dg : DGraph FN PN} (hdg : dg.IsDGMod ND T) {F : String}
    {ar pos : Nat} (hi : injConst (dgRules ND T) (frOnly ND T) F ar pos = true) (k : Nat) :
    ∃ (P : Nat → Bool) (V : Nat → Nat),
      (∀ u a, dg.conc (k, u) = some ⟨F, false, a⟩ → a.length = ar → P u = true →
        ∃ k' u' a', k' < k ∧ dg.conc (k', u') = some ⟨F, false, a'⟩ ∧ a'.length = ar ∧
          a'[0]? = a[0]? ∧ a'[pos]? = a[pos]? ∧ ((k', u'), (k, V u)) ∈ dg.edges) ∧
      (∀ u a, dg.conc (k, u) = some ⟨F, false, a⟩ → a.length = ar → P u = false →
        ∃ v m, a[0]? = some m ∧ dg.prem (k, v) = some ⟨"Fr", false, [m]⟩) ∧
      (∀ u1 a1 u2 a2, dg.conc (k, u1) = some ⟨F, false, a1⟩ → a1.length = ar →
        dg.conc (k, u2) = some ⟨F, false, a2⟩ → a2.length = ar →
        P u1 = false → P u2 = false → a1[0]? = a2[0]? → u1 = u2) ∧
      (∀ u1 a1 u2 a2, dg.conc (k, u1) = some ⟨F, false, a1⟩ → a1.length = ar →
        dg.conc (k, u2) = some ⟨F, false, a2⟩ → a2.length = ar →
        P u1 = true → P u2 = true → V u1 = V u2 → u1 = u2) := by
  cases hg : dg.nodes[k]? with
  | none =>
    refine ⟨fun _ => false, fun _ => 0, ?_, ?_, ?_, ?_⟩
    · intro u a hc; simp [DGraph.conc, hg] at hc
    · intro u a hc; simp [DGraph.conc, hg] at hc
    · intro u1 a1 u2 a2 hc; simp [DGraph.conc, hg] at hc
    · intro u1 a1 u2 a2 hc; simp [DGraph.conc, hg] at hc
  | some g =>
    obtain ⟨r, hr, ρ, hρ, hgr⟩ := hdg.inst g (List.mem_of_getElem? hg)
    simp only [injConst, Bool.and_eq_true] at hi
    obtain ⟨hfo, hall⟩ := hi
    have hrule := List.all_eq_true.1 hall r hr
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hrule
    obtain ⟨hcs, hone⟩ := hrule
    -- a conclusion of the node is the instance of a conclusion of the rule
    have hconc : ∀ (u : Nat) (f : SFact FN PN), dg.conc (k, u) = some f →
        ∃ c, r.rule.conclusions[u]? = some c ∧ c.instC (sigSyms T.sig) ρ = f := by
      intro u f hc
      simp only [DGraph.conc, hg, Option.bind_some, hgr, NRule.instC, List.getElem?_map,
        Option.map_eq_some_iff] at hc
      exact hc
    -- the premise that a conclusion is copied from
    let good : Semantics.Fact TheoryTerm → Semantics.Fact TheoryTerm → Bool := fun c p =>
      isTag F ar p && p.args[0]? == c.args[0]? && p.args[pos]? == c.args[pos]?
    have hgood : ∀ c, copies F ar pos r c = true →
        ∃ p, r.rule.premises[r.rule.premises.findIdx (good c)]? = some p ∧ good c p = true := by
      intro c hc
      have hex : ∃ p ∈ r.rule.premises, good c p = true := by
        simpa only [copies, List.any_eq_true] using hc
      have hlt := List.findIdx_lt_length_of_exists hex
      exact ⟨_, List.getElem?_eq_getElem hlt, List.findIdx_getElem (w := hlt)⟩
    refine ⟨fun u => match r.rule.conclusions[u]? with
      | some c => copies F ar pos r c
      | none => false,
      fun u => match r.rule.conclusions[u]? with
      | some c => r.rule.premises.findIdx (good c)
      | none => 0, ?_, ?_, ?_, ?_⟩
    · intro u a hc hlen hP
      obtain ⟨c, hcu, hce⟩ := hconc u ⟨F, false, a⟩ hc
      simp only [hcu] at hP ⊢
      obtain ⟨_, ha⟩ := isTag_of_instC hce hlen
      obtain ⟨p, hv, hpg⟩ := hgood c hP
      simp only [good, Bool.and_eq_true, beq_iff_eq] at hpg
      obtain ⟨⟨htag, h0⟩, hpos⟩ := hpg
      generalize r.rule.premises.findIdx (good c) = v at hv
      have hprem : dg.prem (k, v) = some (p.instC (sigSyms T.sig) ρ) := by
        simp [DGraph.prem, hg, hgr, NRule.instC, List.getElem?_map, hv]
      obtain ⟨k', u', g', hedge, hlt, hg', r', _, ρ', _, hgr', c', hc', hce'⟩ := prem_source hdg hprem
      obtain ⟨hpe, hpl⟩ := instC_of_isTag (S := sigSyms T.sig) (ρ := ρ) htag
      refine ⟨k', u', (p.instC (sigSyms T.sig) ρ).args, hlt, ?_, hpl, ?_, ?_, hedge⟩
      · rw [← hpe, ← hce']
        simp [DGraph.conc, hg', hgr', NRule.instC, List.getElem?_map, hc']
      · rw [ha, instC_args_get, instC_args_get, h0]
      · rw [ha, instC_args_get, instC_args_get, hpos]
    · intro u a hc hlen hP
      obtain ⟨c, hcu, hce⟩ := hconc u ⟨F, false, a⟩ hc
      simp only [hcu] at hP
      obtain ⟨htag, ha⟩ := isTag_of_instC hce hlen
      have hcm : c ∈ r.rule.conclusions.filter (isTag F ar) :=
        List.mem_filter.2 ⟨List.mem_of_getElem? hcu, htag⟩
      have hcr := List.all_eq_true.1 hcs c hcm
      simp only [hP, Bool.false_or] at hcr
      unfold creates at hcr
      split at hcr
      · rename_i t ht
        simp only [decide_eq_true_eq] at hcr
        obtain ⟨v, hv⟩ := index_of_mem hcr
        refine ⟨v, cn (sigSyms T.sig) (t.inst ρ), ?_, ?_⟩
        · rw [ha, instC_args_get, ht]; rfl
        · simp [DGraph.prem, hg, hgr, NRule.instC, List.getElem?_map, hv, frFact,
            Semantics.Fact.instC]
      · cases hcr
    · intro u1 a1 u2 a2 hc1 hl1 hc2 hl2 hP1 hP2 h0
      obtain ⟨c1, hcu1, hce1⟩ := hconc u1 ⟨F, false, a1⟩ hc1
      obtain ⟨c2, hcu2, hce2⟩ := hconc u2 ⟨F, false, a2⟩ hc2
      simp only [hcu1] at hP1
      simp only [hcu2] at hP2
      obtain ⟨htag1, ha1⟩ := isTag_of_instC hce1 hl1
      obtain ⟨htag2, ha2⟩ := isTag_of_instC hce2 hl2
      -- both take `Fr` of their first terms, at one premise: the terms are one term
      have hfr : ∀ c, c ∈ r.rule.conclusions.filter (isTag F ar) → copies F ar pos r c = false →
          ∃ (t : TheoryTerm) (v : Nat), c.args[0]? = some t ∧ r.rule.premises[v]? = some (frFact t) := by
        intro c hcm hP
        have hcr := List.all_eq_true.1 hcs c hcm
        simp only [hP, Bool.false_or] at hcr
        unfold creates at hcr
        split at hcr
        · rename_i t ht
          simp only [decide_eq_true_eq] at hcr
          obtain ⟨v, hv⟩ := index_of_mem hcr
          exact ⟨t, v, ht, hv⟩
        · cases hcr
      obtain ⟨t1, v1, ht1, hv1⟩ := hfr c1 (List.mem_filter.2 ⟨List.mem_of_getElem? hcu1, htag1⟩) hP1
      obtain ⟨t2, v2, ht2, hv2⟩ := hfr c2 (List.mem_filter.2 ⟨List.mem_of_getElem? hcu2, htag2⟩) hP2
      have hm : cn (sigSyms T.sig) (t1.inst ρ) = cn (sigSyms T.sig) (t2.inst ρ) := by
        rw [ha1, ha2, instC_args_get, instC_args_get, ht1, ht2] at h0
        simpa using h0
      have hp1 : dg.prem (k, v1) = some ⟨"Fr", false, [cn (sigSyms T.sig) (t1.inst ρ)]⟩ := by
        simp [DGraph.prem, hg, hgr, NRule.instC, List.getElem?_map, hv1, frFact,
          Semantics.Fact.instC]
      have hp2 : dg.prem (k, v2) = some ⟨"Fr", false, [cn (sigSyms T.sig) (t1.inst ρ)]⟩ := by
        rw [hm]
        simp [DGraph.prem, hg, hgr, NRule.instC, List.getElem?_map, hv2, frFact,
          Semantics.Fact.instC]
      have hvv := fr_premise_unique hdg hfo hp1 hp2
      subst hvv
      rw [hv1] at hv2
      have htt : t1 = t2 := by
        simp only [Option.some.injEq, frFact, Semantics.Fact.mk.injEq, List.cons.injEq, and_true,
          true_and] at hv2
        exact hv2
      exact idx_unique_of_nodup hone hcu1 htag1 hcu2 htag2 (by rw [ht1, ht2, htt])
    · intro u1 a1 u2 a2 hc1 hl1 hc2 hl2 hP1 hP2 hV
      obtain ⟨c1, hcu1, hce1⟩ := hconc u1 ⟨F, false, a1⟩ hc1
      obtain ⟨c2, hcu2, hce2⟩ := hconc u2 ⟨F, false, a2⟩ hc2
      simp only [hcu1] at hP1 hV
      simp only [hcu2] at hP2 hV
      obtain ⟨htag1, _⟩ := isTag_of_instC hce1 hl1
      obtain ⟨htag2, _⟩ := isTag_of_instC hce2 hl2
      obtain ⟨p1, hv1, hg1⟩ := hgood c1 hP1
      obtain ⟨p2, hv2, hg2⟩ := hgood c2 hP2
      rw [hV, hv2] at hv1
      cases hv1
      simp only [good, Bool.and_eq_true, beq_iff_eq] at hg1 hg2
      exact idx_unique_of_nodup hone hcu1 htag1 hcu2 htag2 (hg1.1.2.symm.trans hg2.1.2)

/-- **The conclusions `F(n, …)` of a dependency graph have one message at a constant
    position.** -/
theorem inj_conc_const {T : Theory} {dg : DGraph FN PN} (hdg : dg.IsDGMod ND T) {F : String}
    {ar pos : Nat} (hi : injConst (dgRules ND T) (frOnly ND T) F ar pos = true) :
    ∀ (N k1 u1 k2 u2 : Nat) (a1 a2 : List (Msg FN PN)), k1 + k2 = N →
      dg.conc (k1, u1) = some ⟨F, false, a1⟩ → a1.length = ar →
      dg.conc (k2, u2) = some ⟨F, false, a2⟩ → a2.length = ar →
      a1[0]? = a2[0]? → a1[pos]? = a2[pos]? := by
  have hfo : frOnly ND T = true := by
    simp only [injConst, Bool.and_eq_true] at hi
    exact hi.1
  intro N
  induction N using Nat.strongRecOn with
  | ind N ih =>
  intro k1 u1 k2 u2 a1 a2 hN hc1 hl1 hc2 hl2 h0
  by_cases hk : k1 = k2
  · subst hk
    obtain ⟨P, _, hcopy, _, hsame, _⟩ := conc_origin hdg hi k1
    cases hP1 : P u1 with
    | true =>
      obtain ⟨k', u', a', hlt, hc', hl', h0', hpos', _⟩ := hcopy u1 a1 hc1 hl1 hP1
      have := ih (k' + k1) (by omega) k' u' k1 u2 a' a2 rfl hc' hl' hc2 hl2 (h0'.trans h0)
      exact hpos'.symm.trans this
    | false =>
      cases hP2 : P u2 with
      | true =>
        obtain ⟨k', u', a', hlt, hc', hl', h0', hpos', _⟩ := hcopy u2 a2 hc2 hl2 hP2
        have := ih (k1 + k') (by omega) k1 u1 k' u' a1 a' rfl hc1 hl1 hc' hl' (h0.trans h0'.symm)
        exact this.trans hpos'
      | false =>
        have := hsame u1 a1 u2 a2 hc1 hl1 hc2 hl2 hP1 hP2 h0
        subst this
        rw [hc1] at hc2
        cases hc2
        rfl
  · obtain ⟨P1, _, hcopy1, hcreate1, _⟩ := conc_origin hdg hi k1
    obtain ⟨P2, _, hcopy2, hcreate2, _⟩ := conc_origin hdg hi k2
    cases hP1 : P1 u1 with
    | true =>
      obtain ⟨k', u', a', hlt, hc', hl', h0', hpos', _⟩ := hcopy1 u1 a1 hc1 hl1 hP1
      have := ih (k' + k2) (by omega) k' u' k2 u2 a' a2 rfl hc' hl' hc2 hl2 (h0'.trans h0)
      exact hpos'.symm.trans this
    | false =>
      cases hP2 : P2 u2 with
      | true =>
        obtain ⟨k', u', a', hlt, hc', hl', h0', hpos', _⟩ := hcopy2 u2 a2 hc2 hl2 hP2
        have := ih (k1 + k') (by omega) k1 u1 k' u' a1 a' rfl hc1 hl1 hc' hl' (h0.trans h0'.symm)
        exact this.trans hpos'
      | false =>
        -- both nodes take `Fr` of the first message: they are one node
        obtain ⟨v1, m1, hm1, hp1⟩ := hcreate1 u1 a1 hc1 hl1 hP1
        obtain ⟨v2, m2, hm2, hp2⟩ := hcreate2 u2 a2 hc2 hl2 hP2
        rw [hm1, hm2] at h0
        cases h0
        exact absurd (fr_consumer_unique hdg hfo hp1 hp2) hk

/-- **The premises `F(n, …)` of a dependency graph have one message at a constant
    position.** -/
theorem inj_prem_const {T : Theory} {dg : DGraph FN PN} (hdg : dg.IsDGMod ND T) {F : String}
    {ar pos : Nat} (hi : injConst (dgRules ND T) (frOnly ND T) F ar pos = true) {k1 v1 k2 v2 : Nat}
    {a1 a2 : List (Msg FN PN)}
    (hp1 : dg.prem (k1, v1) = some ⟨F, false, a1⟩) (hl1 : a1.length = ar)
    (hp2 : dg.prem (k2, v2) = some ⟨F, false, a2⟩) (hl2 : a2.length = ar)
    (h0 : a1[0]? = a2[0]?) : a1[pos]? = a2[pos]? := by
  obtain ⟨k1', u1, g1, _, _, hg1, r1, _, ρ1, _, hgr1, c1, hc1, hce1⟩ := prem_source hdg hp1
  obtain ⟨k2', u2, g2, _, _, hg2, r2, _, ρ2, _, hgr2, c2, hc2, hce2⟩ := prem_source hdg hp2
  have hcc1 : dg.conc (k1', u1) = some ⟨F, false, a1⟩ := by
    rw [← hce1]; simp [DGraph.conc, hg1, hgr1, NRule.instC, List.getElem?_map, hc1]
  have hcc2 : dg.conc (k2', u2) = some ⟨F, false, a2⟩ := by
    rw [← hce2]; simp [DGraph.conc, hg2, hgr2, NRule.instC, List.getElem?_map, hc2]
  exact inj_conc_const hdg hi _ k1' u1 k2' u2 a1 a2 rfl hcc1 hl1 hcc2 hl2 h0

/-! ## The thread of an injective fact -/

/-- **The linear fact `F` with `ar` arguments is injective** (Tamarin's condition): only
    `Fresh` concludes `Fr`; in every rule each conclusion `F(t, …)` is copied from a premise
    `F(t, …)` or the rule takes `Fr(t)`, and the first terms of its conclusions `F` are
    different terms. -/
def injTag (rs : List NRule) (fo : Bool) (F : String) (ar : Nat) : Bool :=
  injConst rs fo F ar 0

/-- A conclusion `F(m, …)` goes back to a node that takes `Fr(m)`. -/
theorem inj_creator {T : Theory} {dg : DGraph FN PN} (hdg : dg.IsDGMod ND T) {F : String}
    {ar pos : Nat} (hi : injConst (dgRules ND T) (frOnly ND T) F ar pos = true) :
    ∀ (k u : Nat) (a : List (Msg FN PN)), dg.conc (k, u) = some ⟨F, false, a⟩ → a.length = ar →
      ∃ kc vc m, kc ≤ k ∧ a[0]? = some m ∧ dg.prem (kc, vc) = some ⟨"Fr", false, [m]⟩ := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
  intro u a hc hl
  obtain ⟨P, _, hcopy, hcreate, _⟩ := conc_origin hdg hi k
  cases hP : P u with
  | true =>
    obtain ⟨k', u', a', hlt, hc', hl', h0', _, _⟩ := hcopy u a hc hl hP
    obtain ⟨kc, vc, m, hle, hm, hp⟩ := ih k' hlt u' a' hc' hl'
    exact ⟨kc, vc, m, by omega, by rw [← h0', hm], hp⟩
  | false =>
    obtain ⟨v, m, hm, hp⟩ := hcreate u a hc hl hP
    exact ⟨k, v, m, Nat.le_refl _, hm, hp⟩

/-- **The thread of an injective fact.** A node has one conclusion `F(n, …)`; and of two
    conclusions `F(n, …)`, the one of the earlier node has its edge into a node that is not
    after the later node. -/
theorem inj_uniq_thread {T : Theory} {dg : DGraph FN PN} (hdg : dg.IsDGMod ND T) {F : String}
    {ar : Nat} (hi : injTag (dgRules ND T) (frOnly ND T) F ar = true) :
    ∀ (k : Nat),
      (∀ (u1 u2 : Nat) (a1 a2 : List (Msg FN PN)), dg.conc (k, u1) = some ⟨F, false, a1⟩ →
        a1.length = ar → dg.conc (k, u2) = some ⟨F, false, a2⟩ → a2.length = ar →
        a1[0]? = a2[0]? → u1 = u2) ∧
      (∀ (ka ua ub : Nat) (a b : List (Msg FN PN)), ka < k →
        dg.conc (ka, ua) = some ⟨F, false, a⟩ → a.length = ar →
        dg.conc (k, ub) = some ⟨F, false, b⟩ → b.length = ar → a[0]? = b[0]? →
        ∃ k' v, ((ka, ua), (k', v)) ∈ dg.edges ∧ k' ≤ k) := by
  have hic : injConst (dgRules ND T) (frOnly ND T) F ar 0 = true := hi
  have hfo : frOnly ND T = true := by
    simp only [injConst, Bool.and_eq_true] at hic
    exact hic.1
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
  obtain ⟨P, V, hcopy, hcreate, hsame, hV⟩ := conc_origin hdg hic k
  -- a conclusion that the node copies and one that it creates have different first messages
  have hmixed : ∀ (u1 u2 : Nat) (a1 a2 : List (Msg FN PN)), dg.conc (k, u1) = some ⟨F, false, a1⟩ →
      a1.length = ar → dg.conc (k, u2) = some ⟨F, false, a2⟩ → a2.length = ar →
      a1[0]? = a2[0]? → P u1 = true → P u2 = false → False := by
    intro u1 u2 a1 a2 hc1 hl1 hc2 hl2 h0 hP1 hP2
    obtain ⟨k1, w1, b1, hlt1, hb1, hbl1, h01, _, _⟩ := hcopy u1 a1 hc1 hl1 hP1
    obtain ⟨kc, vc, m, hle, hm, hp⟩ := inj_creator hdg hic k1 w1 b1 hb1 hbl1
    obtain ⟨v, m2, hm2, hp2⟩ := hcreate u2 a2 hc2 hl2 hP2
    rw [h01, h0, hm2] at hm
    cases hm
    have := fr_consumer_unique hdg hfo hp hp2
    omega
  constructor
  · intro u1 u2 a1 a2 hc1 hl1 hc2 hl2 h0
    cases hP1 : P u1 with
    | true =>
      cases hP2 : P u2 with
      | true =>
        -- both are copied: their sources are one conclusion, by the thread before `k`
        obtain ⟨k1, w1, b1, hlt1, hb1, hbl1, h01, _, he1⟩ := hcopy u1 a1 hc1 hl1 hP1
        obtain ⟨k2, w2, b2, hlt2, hb2, hbl2, h02, _, he2⟩ := hcopy u2 a2 hc2 hl2 hP2
        have h12 : b1[0]? = b2[0]? := h01.trans (h0.trans h02.symm)
        rcases Nat.lt_trichotomy k1 k2 with h | h | h
        · obtain ⟨k', v', he', hle⟩ := (ih k2 hlt2).2 k1 w1 w2 b1 b2 h hb1 hbl1 hb2 hbl2 h12
          have := hdg.dg3 _ he' _ he1 rfl ⟨_, hb1, rfl⟩
          simp only [Prod.mk.injEq] at this
          omega
        · subst h
          have := (ih k1 hlt1).1 w1 w2 b1 b2 hb1 hbl1 hb2 hbl2 h12
          subst this
          have := hdg.dg3 _ he1 _ he2 rfl ⟨_, hb1, rfl⟩
          simp only [Prod.mk.injEq, true_and] at this
          exact hV u1 a1 u2 a2 hc1 hl1 hc2 hl2 hP1 hP2 this
        · obtain ⟨k', v', he', hle⟩ := (ih k1 hlt1).2 k2 w2 w1 b2 b1 h hb2 hbl2 hb1 hbl1 h12.symm
          have := hdg.dg3 _ he' _ he2 rfl ⟨_, hb2, rfl⟩
          simp only [Prod.mk.injEq] at this
          omega
      | false => exact (hmixed u1 u2 a1 a2 hc1 hl1 hc2 hl2 h0 hP1 hP2).elim
    | false =>
      cases hP2 : P u2 with
      | true => exact (hmixed u2 u1 a2 a1 hc2 hl2 hc1 hl1 h0.symm hP2 hP1).elim
      | false => exact hsame u1 a1 u2 a2 hc1 hl1 hc2 hl2 hP1 hP2 h0
  · intro ka ua ub a b hlt hca hla hcb hlb h0
    cases hP : P ub with
    | true =>
      obtain ⟨k2, u2, a2, hlt2, hc2, hl2, h02, _, hedge⟩ := hcopy ub b hcb hlb hP
      rcases Nat.lt_trichotomy k2 ka with h | h | h
      · -- the source is before `ka`: its edge would go into a node that is not after `ka`
        obtain ⟨k', v', he', hle⟩ := (ih ka hlt).2 k2 u2 ua a2 a h hc2 hl2 hca hla (h02.trans h0.symm)
        have := hdg.dg3 _ he' _ hedge rfl ⟨_, hc2, rfl⟩
        simp only [Prod.mk.injEq] at this
        omega
      · subst h
        have := (ih k2 hlt).1 u2 ua a2 a hc2 hl2 hca hla (h02.trans h0.symm)
        subst this
        exact ⟨k, V ub, hedge, Nat.le_refl _⟩
      · obtain ⟨k', v', he', hle⟩ := (ih k2 hlt2).2 ka ua u2 a a2 h hca hla hc2 hl2 (h0.trans h02.symm)
        exact ⟨k', v', he', by omega⟩
    | false =>
      -- `k` takes `Fr` of the first message, and so does a node that is not after `ka`
      obtain ⟨v, m, hm, hp⟩ := hcreate ub b hcb hlb hP
      obtain ⟨kc, vc, m', hle, hm', hp'⟩ := inj_creator hdg hic ka ua a hca hla
      rw [hm, hm'] at h0
      cases h0
      have := fr_consumer_unique hdg hfo hp' hp
      omega

/-- A node has one conclusion `F(n, …)`. -/
theorem conc_tag_unique {T : Theory} {dg : DGraph FN PN} (hdg : dg.IsDGMod ND T) {F : String}
    {ar : Nat} (hi : injTag (dgRules ND T) (frOnly ND T) F ar = true) {k u1 u2 : Nat} {a1 a2 : List (Msg FN PN)}
    (hc1 : dg.conc (k, u1) = some ⟨F, false, a1⟩) (hl1 : a1.length = ar)
    (hc2 : dg.conc (k, u2) = some ⟨F, false, a2⟩) (hl2 : a2.length = ar)
    (h0 : a1[0]? = a2[0]?) : u1 = u2 :=
  (inj_uniq_thread hdg hi k).1 u1 u2 a1 a2 hc1 hl1 hc2 hl2 h0

/-- **The thread of an injective fact**: of two conclusions `F(n, …)`, the one of the earlier
    node has its edge into a node that is not after the later node. -/
theorem inj_thread {T : Theory} {dg : DGraph FN PN} (hdg : dg.IsDGMod ND T) {F : String}
    {ar : Nat} (hi : injTag (dgRules ND T) (frOnly ND T) F ar = true) :
    ∀ (kb ka ua ub : Nat) (a b : List (Msg FN PN)), ka < kb →
      dg.conc (ka, ua) = some ⟨F, false, a⟩ → a.length = ar →
      dg.conc (kb, ub) = some ⟨F, false, b⟩ → b.length = ar → a[0]? = b[0]? →
      ∃ k' v, ((ka, ua), (k', v)) ∈ dg.edges ∧ k' ≤ kb :=
  fun kb ka ua ub a b => (inj_uniq_thread hdg hi kb).2 ka ua ub a b

/-- **A node with an injective fact that is after the source of an edge carrying it, and is
    not the edge's target, is after the target.** -/
theorem inj_order {T : Theory} {dg : DGraph FN PN} (hdg : dg.IsDGMod ND T) {F : String}
    {ar : Nat} (hi : injTag (dgRules ND T) (frOnly ND T) F ar = true) {ki ui kk vk kj : Nat} {a b : List (Msg FN PN)}
    (he : ((ki, ui), (kk, vk)) ∈ dg.edges) (hc : dg.conc (ki, ui) = some ⟨F, false, a⟩)
    (hla : a.length = ar)
    (hj : (∃ uj, dg.conc (kj, uj) = some ⟨F, false, b⟩) ∨
      (∃ vj, dg.prem (kj, vj) = some ⟨F, false, b⟩))
    (hlb : b.length = ar) (h0 : a[0]? = b[0]?) (hij : ki < kj) (hne : kj ≠ kk) : kk < kj := by
  rcases hj with ⟨uj, hcj⟩ | ⟨vj, hpj⟩
  · obtain ⟨k', v', he', hle⟩ := inj_thread hdg hi kj ki ui uj a b hij hc hla hcj hlb h0
    have := hdg.dg3 _ he _ he' rfl ⟨_, hc, rfl⟩
    simp only [Prod.mk.injEq] at this
    omega
  · obtain ⟨kc, uc, gc, hedge, hlt, hgc, rc, _, ρc, _, hgrc, cc, hcc, hcce⟩ := prem_source hdg hpj
    have hconc : dg.conc (kc, uc) = some ⟨F, false, b⟩ := by
      rw [← hcce]; simp [DGraph.conc, hgc, hgrc, NRule.instC, List.getElem?_map, hcc]
    rcases Nat.lt_trichotomy kc ki with h | h | h
    · obtain ⟨k', v', he', hle⟩ := inj_thread hdg hi ki kc uc ui b a h hconc hlb hc hla h0.symm
      have := hdg.dg3 _ he' _ hedge rfl ⟨_, hconc, rfl⟩
      simp only [Prod.mk.injEq] at this
      omega
    · subst h
      have := conc_tag_unique hdg hi hconc hlb hc hla h0.symm
      subst this
      have := hdg.dg3 _ he _ hedge rfl ⟨_, hc, rfl⟩
      simp only [Prod.mk.injEq] at this
      omega
    · obtain ⟨k', v', he', hle⟩ := inj_thread hdg hi kc ki ui uc a b h hc hla hconc hlb h0
      have := hdg.dg3 _ he _ he' rfl ⟨_, hc, rfl⟩
      simp only [Prod.mk.injEq] at this
      omega

/-! ## The step -/

/-- Premise `pi` of node `i` and premise `pj` of node `j` are linear facts `F(t, …)` with
    the same first term, `F` injective and constant at position `pos`: unify their terms at
    `pos`. `fo` is `frOnly ND T`, computed once per check. -/
def injConstStepWith {α : Type} (emit : System → Subst → α)
    (U : Unifier) (rs : List NRule) (fo : Bool) (i : TimepointVar) (pi : Nat) (j : TimepointVar)
    (pj pos : Nat) (Γ : System) : Option (List α) :=
  match Γ.nodes.find? (·.id == i), Γ.nodes.find? (·.id == j) with
  | some ni, some nj =>
    match ni.premises[pi]?, nj.premises[pj]? with
    | some fi, some fj =>
      match fi.args[pos]?, fj.args[pos]? with
      | some s, some t =>
        if fi.name = fj.name ∧ fi.persistent = false ∧ fj.persistent = false ∧
            fi.args.length = fj.args.length ∧ fi.args[0]? = fj.args[0]? ∧
            injConst rs fo fi.name fi.args.length pos = true then
          unifyInWith emit U Γ ⟨"=", false, [s]⟩ ⟨"=", false, [t]⟩
        else none
      | _, _ => none
    | _, _ => none
  | _, _ => none

def injConstStep := injConstStepWith System.applySubst

theorem injConstStep_complete {T : Theory} {rs : List NRule} {fo : Bool} {i j : TimepointVar}
    {pi pj pos : Nat} {Γ : System} {Γs : List System} {U : Unifier} (hU : U.Sound FN PN T.sig)
    (hrs : rs = dgRules ND T) (hfo : fo = frOnly ND T)
    (h : injConstStep U rs fo i pi j pj pos Γ = some Γs) :
    Complete FN PN ND T Γ Γs := by
  subst hrs hfo
  intro dg θ hM
  unfold injConstStep injConstStepWith at h
  split at h
  · rename_i ni nj hni hnj
    have hnim : ni ∈ Γ.nodes := List.mem_of_find?_eq_some hni
    have hnjm : nj ∈ Γ.nodes := List.mem_of_find?_eq_some hnj
    split at h
    · rename_i fi fj hfi hfj
      split at h
      · rename_i s t hs ht
        split at h
        · rename_i hc
          obtain ⟨hname, hpi, hpj, hlen, h0, hinj⟩ := hc
          obtain ⟨ki, _, hgi⟩ := hM.holds.nodes ni hnim
          obtain ⟨kj, _, hgj⟩ := hM.holds.nodes nj hnjm
          have hdg := hM.normal.toIsDGMod
          have hprem : ∀ (f : Semantics.Fact TheoryTerm), f.persistent = false →
              f.instC (sigSyms T.sig) θ.msg =
                ⟨f.name, false, (f.instC (sigSyms T.sig) θ.msg).args⟩ := by
            intro f hf
            obtain ⟨n, p, args⟩ := f
            simp only at hf
            subst hf
            rfl
          have hp1 : dg.prem (ki, pi) =
              some ⟨fi.name, false, (fi.instC (sigSyms T.sig) θ.msg).args⟩ := by
            rw [← hprem fi hpi]
            simp [DGraph.prem, hgi, Node.inst, List.getElem?_map, hfi]
          have hp2 : dg.prem (kj, pj) =
              some ⟨fi.name, false, (fj.instC (sigSyms T.sig) θ.msg).args⟩ := by
            rw [hname, ← hprem fj hpj]
            simp [DGraph.prem, hgj, Node.inst, List.getElem?_map, hfj]
          have hposeq := inj_prem_const hdg hinj hp1
            (by simp [Semantics.Fact.instC]) hp2
            (by simp [Semantics.Fact.instC, hlen])
            (by rw [instC_args_get, instC_args_get, h0])
          rw [instC_args_get, instC_args_get, hs, ht] at hposeq
          simp only [Option.map_some, Option.some.injEq] at hposeq
          have hfeq : (⟨"=", false, [s]⟩ : Semantics.Fact TheoryTerm).instC (sigSyms T.sig) θ.msg =
              (⟨"=", false, [t]⟩ : Semantics.Fact TheoryTerm).instC (sigSyms T.sig) θ.msg := by
            simp [Semantics.Fact.instC, hposeq]
          obtain ⟨Γ3, hΓ3, θ', hM', -, hι⟩ := unifyIn_sound hM hU hfeq h
          exact ⟨Γ3, hΓ3, θ', hM', hι⟩
        · cases h
      · cases h
    · cases h
  · cases h

omit [PubConst PN] in
theorem lt_of_atNode {θ : Valuation FN PN} {i j : TimepointVar} {k l : Nat} (hk : AtNode θ i k)
    (hl : AtNode θ j l) (h : θ.time i < θ.time j) : k < l := by
  simp only [AtNode] at hk hl
  rw [hk, hl] at h
  have := Rat.natCast_lt_natCast.1 h
  omega

/-- A node of the system that `otherNode` tells apart from `nj` is another node of the
    graph. -/
theorem otherNode_ne {T : Theory} {Γ : System} {dg : DGraph FN PN} {θ : Valuation FN PN}
    {U : Unifier} (hM : Model ND T Γ dg θ) (hU : U.Sound FN PN T.sig) {nj : Node} (hnj : nj ∈ Γ.nodes)
    {a : TimepointVar} (h : otherNode U Γ nj a) {kj ka : Nat} (hkj : AtNode θ nj.id kj)
    (hka : AtNode θ a ka) : kj ≠ ka := by
  intro e
  subst e
  obtain ⟨na, hna, hida, hd⟩ := h
  obtain ⟨k1, hk1, hg1⟩ := hM.holds.nodes na hna
  obtain ⟨k2, hk2, hg2⟩ := hM.holds.nodes nj hnj
  rw [hida] at hk1
  have := atNode_inj hk1 hka
  subst this
  have := atNode_inj hk2 hkj
  subst this
  rw [hg1] at hg2
  have hinst := Option.some.inj hg2
  rcases hd with hr | hd
  · exact hr (by simpa [Node.inst] using congrArg GInst.ref hinst)
  · exact factsDisjoint_sound hM.sorts hU hd (nodeFact_instC hinst)

/-- The edge `e` from node `i` to node `k` carries an injective fact `F(t, …)`, and node
    `j` has a fact `F(t, …)` (premise or conclusion `idx`).
    * `kind = none`: `i < j < k`: no case.
    * `kind = some true`: `j < k`, and `j` is not `i` (`otherNode`): `j < i`.
    * `kind = some false`: `i < j`, and `j` is not `k`: `k < j`.

    `fo` is `frOnly ND T`, computed once per check. -/
def injOrderStep (U : Unifier) (rs : List NRule) (fo : Bool) (e : NodePos × NodePos) (j : TimepointVar)
    (prem : Bool) (idx : Nat) (kind : Option Bool) (Γ : System) : Option (List System) :=
  match Γ.nodes.find? (·.id == e.1.1), Γ.nodes.find? (·.id == j) with
  | some ni, some nj =>
    match ni.conclusions[e.1.2]?, (if prem then nj.premises[idx]? else nj.conclusions[idx]?) with
    | some fi, some fj =>
      if e ∈ Γ.edges ∧ fi.name = fj.name ∧ fi.persistent = false ∧ fj.persistent = false ∧
          fi.args.length = fj.args.length ∧ fi.args[0]? = fj.args[0]? ∧
          injTag rs fo fi.name fi.args.length = true then
        match kind with
        | none => if j ∈ Γ.after e.1.1 ∧ e.2.1 ∈ Γ.after j then some [] else none
        | some true =>
          if e.2.1 ∈ Γ.after j ∧ otherNode U Γ nj e.1.1 then some [Γ.addLess (j, e.1.1)] else none
        | some false =>
          if j ∈ Γ.after e.1.1 ∧ otherNode U Γ nj e.2.1 then some [Γ.addLess (e.2.1, j)] else none
      else none
    | _, _ => none
  | _, _ => none

theorem injOrderStep_complete {T : Theory} {e : NodePos × NodePos} {j : TimepointVar}
    {prem : Bool} {idx : Nat} {kind : Option Bool} {Γ : System} {Γs : List System} {U : Unifier}
    {rs : List NRule} {fo : Bool} (hU : U.Sound FN PN T.sig) (hrs : rs = dgRules ND T)
    (hfo : fo = frOnly ND T) (h : injOrderStep U rs fo e j prem idx kind Γ = some Γs) :
    Complete FN PN ND T Γ Γs := by
  subst hrs hfo
  intro dg θ hM
  unfold injOrderStep at h
  split at h
  · rename_i ni nj hni hnj
    have hnim : ni ∈ Γ.nodes := List.mem_of_find?_eq_some hni
    have hnjm : nj ∈ Γ.nodes := List.mem_of_find?_eq_some hnj
    have hiid : ni.id = e.1.1 := by simpa using List.find?_some hni
    have hjid : nj.id = j := by simpa using List.find?_some hnj
    split at h
    · rename_i fi fj hfi hfj
      split at h
      · rename_i hc
        obtain ⟨hedge, hname, hpi, hpj, hlen, h0, hinj⟩ := hc
        have hdg := hM.normal.toIsDGMod
        obtain ⟨ki, kk, hki, hkk, hdge⟩ := hM.holds.edges e hedge
        obtain ⟨ki', hki', hgi⟩ := hM.holds.nodes ni hnim
        rw [hiid] at hki'
        have := atNode_inj hki' hki
        subst this
        obtain ⟨kj, hkj, hgj⟩ := hM.holds.nodes nj hnjm
        have hkj' : AtNode θ j kj := by rw [← hjid]; exact hkj
        have hfact : ∀ (f : Semantics.Fact TheoryTerm), f.persistent = false →
            f.instC (sigSyms T.sig) θ.msg =
              ⟨f.name, false, (f.instC (sigSyms T.sig) θ.msg).args⟩ := by
          intro f hf
          obtain ⟨n, p, args⟩ := f
          simp only at hf
          subst hf
          rfl
        have hci : dg.conc (ki', e.1.2) =
            some ⟨fi.name, false, (fi.instC (sigSyms T.sig) θ.msg).args⟩ := by
          rw [← hfact fi hpi]
          simp [DGraph.conc, hgi, Node.inst, List.getElem?_map, hfi]
        have hjf : (∃ uj, dg.conc (kj, uj) =
              some ⟨fi.name, false, (fj.instC (sigSyms T.sig) θ.msg).args⟩) ∨
            (∃ vj, dg.prem (kj, vj) =
              some ⟨fi.name, false, (fj.instC (sigSyms T.sig) θ.msg).args⟩) := by
          rw [hname, ← hfact fj hpj]
          cases prem with
          | true =>
            simp only [↓reduceIte] at hfj
            exact .inr ⟨idx, by simp [DGraph.prem, hgj, Node.inst, List.getElem?_map, hfj]⟩
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at hfj
            exact .inl ⟨idx, by simp [DGraph.conc, hgj, Node.inst, List.getElem?_map, hfj]⟩
        have hord : ki' < kj → kj ≠ kk → kk < kj :=
          inj_order hdg hinj hdge hci (by simp [Semantics.Fact.instC]) hjf
            (by simp [Semantics.Fact.instC, hlen]) (by rw [instC_args_get, instC_args_get, h0])
        split at h
        · split at h
          · rename_i hc
            cases h
            have h1 := lt_of_atNode hki hkj' (after_sound hM hc.1)
            have h2 := lt_of_atNode hkj' hkk (after_sound hM hc.2)
            have := hord h1 (by omega)
            omega
          · cases h
        · split at h
          · rename_i hc
            cases h
            have h2 := lt_of_atNode hkj' hkk (after_sound hM hc.1)
            have hne : kj ≠ ki' := otherNode_ne hM hU hnjm hc.2 hkj hki
            have hlt : kj < ki' := by
              rcases Nat.lt_trichotomy kj ki' with h | h | h
              · exact h
              · exact absurd h hne
              · have := hord h (by omega)
                omega
            exact ⟨_, List.mem_singleton_self _, θ,
              { hM with holds := System.holds_addLess hM.holds (atNode_lt hkj' hki hlt) }, rfl⟩
          · cases h
        · split at h
          · rename_i hc
            cases h
            have h1 := lt_of_atNode hki hkj' (after_sound hM hc.1)
            have hne : kj ≠ kk := otherNode_ne hM hU hnjm hc.2 hkj hkk
            exact ⟨_, List.mem_singleton_self _, θ,
              { hM with holds := System.holds_addLess hM.holds (atNode_lt hkk hkj' (hord h1 hne)) }, rfl⟩
          · cases h
      · cases h
    · cases h
  · cases h


/-- The facts of `injOrderStep`'s check: the edge `e` from node `i` to node `k` of the system
    carries an injective fact `F(t, …)` (`injTag`), and node `j` has a fact `F(t, …)` (premise
    or conclusion `idx`). -/
def injEdgeFact (rs : List NRule) (fo : Bool) (e : NodePos × NodePos) (j : TimepointVar)
    (prem : Bool) (idx : Nat) (Γ : System) : Bool :=
  match Γ.nodes.find? (·.id == e.1.1), Γ.nodes.find? (·.id == j) with
  | some ni, some nj =>
    match ni.conclusions[e.1.2]?, (if prem then nj.premises[idx]? else nj.conclusions[idx]?) with
    | some fi, some fj =>
      decide (e ∈ Γ.edges ∧ fi.name = fj.name ∧ fi.persistent = false ∧ fj.persistent = false ∧
          fi.args.length = fj.args.length ∧ fi.args[0]? = fj.args[0]?) &&
        injTag rs fo fi.name fi.args.length
    | _, _ => false
  | _, _ => false

/-- **In a model, `injEdgeFact` orders the nodes** (`inj_order`): if `j` is after `i` and is
    not `k`, it is after `k`. -/
theorem injEdgeFact_order {T : Theory} {Γ : System} {dg : DGraph FN PN} {θ : Valuation FN PN}
    {e : NodePos × NodePos} {j : TimepointVar} {prem : Bool} {idx : Nat}
    (hM : Model ND T Γ dg θ)
    (h : injEdgeFact (dgRules ND T) (frOnly ND T) e j prem idx Γ = true) :
    ∃ ki kk kj, AtNode θ e.1.1 ki ∧ AtNode θ e.2.1 kk ∧ AtNode θ j kj ∧
      (ki < kj → kj ≠ kk → kk < kj) := by
  unfold injEdgeFact at h
  split at h
  · rename_i ni nj hni hnj
    have hnim : ni ∈ Γ.nodes := List.mem_of_find?_eq_some hni
    have hnjm : nj ∈ Γ.nodes := List.mem_of_find?_eq_some hnj
    have hiid : ni.id = e.1.1 := by simpa using List.find?_some hni
    have hjid : nj.id = j := by simpa using List.find?_some hnj
    split at h
    · rename_i fi fj hfi hfj
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨hedge, hname, hpi, hpj, hlen, h0⟩, hinj⟩ := h
      have hdg := hM.normal.toIsDGMod
      obtain ⟨ki, kk, hki, hkk, hdge⟩ := hM.holds.edges e hedge
      obtain ⟨ki', hki', hgi⟩ := hM.holds.nodes ni hnim
      rw [hiid] at hki'
      have := atNode_inj hki' hki
      subst this
      obtain ⟨kj, hkj, hgj⟩ := hM.holds.nodes nj hnjm
      have hkj' : AtNode θ j kj := by rw [← hjid]; exact hkj
      have hfact : ∀ (f : Semantics.Fact TheoryTerm), f.persistent = false →
          f.instC (sigSyms T.sig) θ.msg =
            ⟨f.name, false, (f.instC (sigSyms T.sig) θ.msg).args⟩ := by
        intro f hf
        obtain ⟨n, p, args⟩ := f
        simp only at hf
        subst hf
        rfl
      have hci : dg.conc (ki', e.1.2) =
          some ⟨fi.name, false, (fi.instC (sigSyms T.sig) θ.msg).args⟩ := by
        rw [← hfact fi hpi]
        simp [DGraph.conc, hgi, Node.inst, List.getElem?_map, hfi]
      have hjf : (∃ uj, dg.conc (kj, uj) =
            some ⟨fi.name, false, (fj.instC (sigSyms T.sig) θ.msg).args⟩) ∨
          (∃ vj, dg.prem (kj, vj) =
            some ⟨fi.name, false, (fj.instC (sigSyms T.sig) θ.msg).args⟩) := by
        rw [hname, ← hfact fj hpj]
        cases prem with
        | true =>
          simp only [↓reduceIte] at hfj
          exact .inr ⟨idx, by simp [DGraph.prem, hgj, Node.inst, List.getElem?_map, hfj]⟩
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hfj
          exact .inl ⟨idx, by simp [DGraph.conc, hgj, Node.inst, List.getElem?_map, hfj]⟩
      exact ⟨ki', kk, kj, hki, hkk, hkj',
        inj_order hdg hinj hdge hci (by simp [Semantics.Fact.instC]) hjf
          (by simp [Semantics.Fact.instC, hlen]) (by rw [instC_args_get, instC_args_get, h0])⟩
    · cases h
  · cases h

end Tamarin.Cert
