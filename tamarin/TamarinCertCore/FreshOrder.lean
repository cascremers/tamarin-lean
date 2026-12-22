/-
  The ordering of fresh values (Tamarin's `freshOrdering`, CR-rule `S_fresh-order`, with its
  extension along a route).

  The node that consumes `Fr(~x)` comes before every other node whose facts contain `~x`.
  This follows from the dependency-graph conditions if the theory's rules introduce fresh
  values only through `Fresh` (`freshWF`, checked): every variable of another rule occurs in
  one of its premises or has public or numeric sort, and no other rule concludes `Fr`. Then a node
  containing the fresh name `n` got it through a premise, from an earlier node
  (`fresh_occ_source`), back to the one `Fresh` node
  of `n` (DG4), whose linear conclusion `Fr(n)` feeds exactly one premise (DG3): the
  consumer's.

  The extension: if the consumer has one conclusion, a linear fact, then only the node that
  takes that fact can contain `n` next, and so on along a route of such nodes
  (`fresh_route_first`): the route's last node comes before every node containing `n` that is
  not on the route. A node containing `n` has a premise from an earlier node containing `n`
  (`fresh_occ_source`); if that node is on the route before its end, its one linear
  conclusion feeds one premise (DG3), the next node's.

  Modulo the axioms of AC and commutative symbols nodes carry canonical representatives;
  a fresh name occurs in a message if and only if it occurs in its canonical representative
  (`sub_fresh_cn`), so the argument is the same.
-/
import TamarinCertCore.NormalSteps

namespace Tamarin.Cert

open Tamarin.Semantics

set_option linter.unusedSimpArgs false

/-- The shape of the Fresh rule: `[ ] --[ ]-> [ Fr(~y) ]`. -/
def isFreshShape (r : NRule) : Bool :=
  r.rule.premises.isEmpty && r.rule.actions.isEmpty &&
    match r.rule.conclusions with
    | [⟨"Fr", false, [.var y]⟩] => y.sort == .fresh
    | _ => false

/-- The variables of the premises of a rule. -/
def premVars (r : NRule) : List Var := r.rule.premises.flatMap factVars

/-- Fresh values come only from `Fresh`: the rules with origin `fresh` have its shape, and
    every other rule has its variables in its premises (or of public or numeric sort) and no `Fr` conclusion. -/
def freshWF (ND : NDSpec) (T : Theory) : Bool :=
  (dgRules ND T).all (fun r =>
    if r.ref = .fresh then isFreshShape r
    else r.vars.all (fun x => x.sort == .pub || x.sort == .nat || (premVars r).contains x) &&
      r.rule.conclusions.all (fun c => c.name != "Fr"))

theorem isFreshShape_spec {r : NRule} (h : isFreshShape r = true) :
    ∃ y : Var, y.sort = .fresh ∧ r.rule.conclusions = [frFact (.var y)] := by
  simp only [isFreshShape, Bool.and_eq_true] at h
  obtain ⟨_, h⟩ := h
  revert h
  split
  · rename_i y hc
    intro h
    simp only [beq_iff_eq] at h
    exact ⟨y, h, hc⟩
  · intro h; cases h

variable {FN PN : Type} [PubConst PN] {ND : NDSpec}

/-! ## Fresh names in messages -/

omit [PubConst PN] in
/-- A counter is built from one and addition, so it cannot carry a fresh name. -/
theorem noFreshInNumber {n : FN} {m : Msg FN PN} (h : m.IsNat) :
    ¬ (Term.fresh n).Sub m := by
  induction h with
  | one =>
    intro hs
    cases hs with
    | arg _ hm _ => cases hm
  | plus _ _ ih jh =>
    intro hs
    cases hs with
    | arg _ hm he =>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl
      · exact ih he
      · exact jh he

/-- The fresh name `n` occurs in a fact of a rule instance. -/
def GInst.occ (n : FN) (g : GInst FN PN) : Prop :=
  ∃ f ∈ g.premises ++ g.actions ++ g.conclusions, ∃ m ∈ f.args, (Term.fresh n : Msg FN PN).Sub m

theorem sub_fresh_inst {ρ : Semantics.GSubst FN PN} {n : FN} :
    ∀ t : TheoryTerm, (Term.fresh n : Msg FN PN).Sub (t.inst ρ) → ∃ x ∈ t.vars, (Term.fresh n).Sub (ρ x) := by
  intro t
  induction t using Term.ind' with
  | hvar x => intro h; exact ⟨x, by simp [Term.vars_var, Term.vars_pub, Term.vars_app], by simpa [Term.inst_var, Term.inst_pub, Term.inst_app] using h⟩
  | hconst c =>
    intro h
    simp only [Term.inst_var, Term.inst_pub, Term.inst_app] at h
    have := sub_atom h (fun _ _ e => by cases e)
    cases this
  | happ f args ih =>
    intro h
    simp only [Term.inst_var, Term.inst_pub, Term.inst_app] at h
    cases h with
    | arg _ hb hs =>
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hb
      obtain ⟨x, hx, hsx⟩ := ih a ha hs
      exact ⟨x, by simp only [Term.vars_var, Term.vars_pub, Term.vars_app, List.mem_flatMap]; exact ⟨a, ha, hx⟩, hsx⟩

theorem sub_inst_var {ρ : Semantics.GSubst FN PN} {x : Var} :
    ∀ t : TheoryTerm, x ∈ t.vars → (ρ x).Sub (t.inst ρ) := by
  intro t
  induction t using Term.ind' with
  | hvar y =>
    intro h
    simp only [Term.vars_var, Term.vars_pub, Term.vars_app, List.mem_singleton] at h
    subst h
    simpa [Term.inst_var, Term.inst_pub, Term.inst_app] using Term.Sub.refl (ρ x)
  | hconst c => intro h; simp [Term.vars_var, Term.vars_pub, Term.vars_app] at h
  | happ f args ih =>
    intro h
    simp only [Term.vars_var, Term.vars_pub, Term.vars_app, List.mem_flatMap] at h
    obtain ⟨a, ha, hx⟩ := h
    simp only [Term.inst_var, Term.inst_pub, Term.inst_app]
    exact .arg f (List.mem_map.2 ⟨a, ha, rfl⟩) (ih a ha hx)

omit [PubConst PN] in
/-- A fresh name is a subterm of a fresh name only if they are equal. -/
theorem sub_fresh_fresh {n n' : FN} (h : (Term.fresh n : Msg FN PN).Sub (.fresh n')) : n = n' := by
  have := sub_atom h (fun _ _ e => by cases e)
  cases this; rfl

/-! ## Fresh names in canonical representatives

  A fresh name occurs in the canonical representative of a message modulo the axioms iff it
  occurs in the message: the representative rearranges the arguments of AC and commutative
  symbols, and keeps the names. -/

section Occurs

omit [PubConst PN]

theorem sub_fresh_app {n : FN} {f : FunctionSymbolName} {args : List (Msg FN PN)} :
    (Term.fresh n : Msg FN PN).Sub (.app f args) ↔ ∃ a ∈ args, (Term.fresh n : Msg FN PN).Sub a := by
  constructor
  · intro h
    cases h with
    | arg _ hb hs => exact ⟨_, hb, hs⟩
  · rintro ⟨a, ha, hs⟩
    exact .arg f ha hs

theorem sub_fresh_foldAC {n : FN} {f : FunctionSymbolName} : ∀ {l : List (Msg FN PN)}, l ≠ [] →
    ((Term.fresh n : Msg FN PN).Sub (foldAC f l) ↔ ∃ x ∈ l, (Term.fresh n : Msg FN PN).Sub x)
  | [], h => absurd rfl h
  | [x], _ => by simp [foldAC]
  | x :: y :: r, _ => by
    rw [foldAC_two, sub_fresh_app]
    have ih := sub_fresh_foldAC (n := n) (f := f) (l := y :: r) (by simp)
    constructor
    · rintro ⟨a, ha, hs⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl
      · exact ⟨_, List.mem_cons_self, hs⟩
      · obtain ⟨z, hz, hsz⟩ := ih.1 hs
        exact ⟨z, List.mem_cons_of_mem _ hz, hsz⟩
    · rintro ⟨z, hz, hsz⟩
      rcases List.mem_cons.1 hz with rfl | hz
      · exact ⟨_, List.mem_cons_self, hsz⟩
      · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, ih.2 ⟨z, hz, hsz⟩⟩

theorem sub_fresh_unfoldAC {n : FN} (f : FunctionSymbolName) : ∀ m : Msg FN PN,
    (∃ x ∈ unfoldAC f m, (Term.fresh n : Msg FN PN).Sub x) ↔ (Term.fresh n : Msg FN PN).Sub m := by
  intro m
  induction m using msg_ind with
  | hpub s => simp [unfoldAC]
  | hfresh k => simp [unfoldAC]
  | happ g args ih =>
    by_cases hc : g = f ∧ args.length = 2
    · obtain ⟨rfl, hl⟩ := hc
      match args, hl, ih with
      | [a, b], _, ih =>
        rw [unfoldAC_bin, sub_fresh_app]
        constructor
        · rintro ⟨x, hx, hs⟩
          rcases List.mem_append.1 hx with hx | hx
          · exact ⟨a, by simp, (ih a (by simp)).1 ⟨x, hx, hs⟩⟩
          · exact ⟨b, by simp, (ih b (by simp)).1 ⟨x, hx, hs⟩⟩
        · rintro ⟨c, hc, hs⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
          rcases hc with rfl | rfl
          · obtain ⟨x, hx, hsx⟩ := (ih _ (by simp)).2 hs
            exact ⟨x, List.mem_append_left _ hx, hsx⟩
          · obtain ⟨x, hx, hsx⟩ := (ih _ (by simp)).2 hs
            exact ⟨x, List.mem_append_right _ hx, hsx⟩
    · simp [unfoldAC, hc]

theorem sub_fresh_cnApp {n : FN} (S : ACSyms) (f : FunctionSymbolName) (args : List (Msg FN PN)) :
    (Term.fresh n : Msg FN PN).Sub (cnApp S f args) ↔ ∃ a ∈ args, (Term.fresh n : Msg FN PN).Sub a := by
  classical
  unfold cnApp
  split
  · rename_i a b
    split
    · have hne : pickPerm (unfoldAC f a ++ unfoldAC f b) ≠ [] := by
        intro h
        have hp := pickPerm_perm (unfoldAC f a ++ unfoldAC f b)
        rw [h] at hp
        have := List.append_eq_nil_iff.1 hp.nil_eq.symm
        exact unfoldAC_ne_nil f a this.1
      rw [sub_fresh_foldAC hne]
      constructor
      · rintro ⟨x, hx, hs⟩
        rcases List.mem_append.1 ((pickPerm_perm _).mem_iff.1 hx) with hx | hx
        · exact ⟨a, by simp, (sub_fresh_unfoldAC f a).1 ⟨x, hx, hs⟩⟩
        · exact ⟨b, by simp, (sub_fresh_unfoldAC f b).1 ⟨x, hx, hs⟩⟩
      · rintro ⟨c, hc, hs⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl
        · obtain ⟨x, hx, hsx⟩ := (sub_fresh_unfoldAC f _).2 hs
          exact ⟨x, (pickPerm_perm _).mem_iff.2 (List.mem_append_left _ hx), hsx⟩
        · obtain ⟨x, hx, hsx⟩ := (sub_fresh_unfoldAC f _).2 hs
          exact ⟨x, (pickPerm_perm _).mem_iff.2 (List.mem_append_right _ hx), hsx⟩
    · split
      · rw [sub_fresh_app]
        exact ⟨fun ⟨x, hx, hs⟩ => ⟨x, (pickPerm_perm _).mem_iff.1 hx, hs⟩,
          fun ⟨x, hx, hs⟩ => ⟨x, (pickPerm_perm _).mem_iff.2 hx, hs⟩⟩
      · exact sub_fresh_app
  · exact sub_fresh_app

/-- **A fresh name occurs in the canonical representative iff it occurs in the message.** -/
theorem sub_fresh_cn {n : FN} (S : ACSyms) : ∀ m : Msg FN PN,
    (Term.fresh n : Msg FN PN).Sub (cn S m) ↔ (Term.fresh n : Msg FN PN).Sub m := by
  intro m
  induction m using msg_ind with
  | hpub s => simp
  | hfresh k => simp
  | happ f args ih =>
    rw [cn_app, sub_fresh_cnApp, sub_fresh_app]
    constructor
    · rintro ⟨a, ha, hs⟩
      obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha
      exact ⟨b, hb, (ih b hb).1 hs⟩
    · rintro ⟨b, hb, hs⟩
      exact ⟨cn S b, List.mem_map.2 ⟨b, hb, rfl⟩, (ih b hb).2 hs⟩

end Occurs

/-! ## The consumer of `Fr(n)` comes first -/

/-- The source of the edge into a premise `Fr(n)` is a `Fresh` node with conclusion
    `Fr(n)`. -/
theorem fresh_source {T : Theory} {dg : DGraph FN PN} (hdg : dg.IsDGMod ND T) (hwf : freshWF ND T = true)
    {kc vc : Nat} {n : FN} (hp : dg.prem (kc, vc) = some ⟨"Fr", false, [.fresh n]⟩) :
    ∃ kf gf, dg.nodes[kf]? = some gf ∧ gf.ref = .fresh ∧
      gf.conclusions = [⟨"Fr", false, [.fresh n]⟩] ∧ ((kf, 0), (kc, vc)) ∈ dg.edges := by
  obtain ⟨kf, u, g, he, _, hg, r, hr, ρ, hρ, hgr, c, hc, hce⟩ := prem_source hdg hp
  have hw := List.all_eq_true.1 hwf r hr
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
    have hgc : g.conclusions = [⟨"Fr", false, [.fresh n]⟩] := by
      rw [hgr]
      simp only [NRule.instC, hconcs, List.map_cons, List.map_nil, List.cons.injEq, and_true]
      exact hce
    exact ⟨kf, g, hg, by rw [hgr]; exact href, hgc, he⟩
  · simp only [href, ↓reduceIte, Bool.and_eq_true] at hw
    have := List.all_eq_true.1 hw.2 c hcm
    simp [hcn] at this

/-- A node other than `Fresh` that contains `n` is the consumer of `Fr(n)`, or one of its
    premises comes from an earlier such node. -/
theorem fresh_occ_source {T : Theory} {dg : DGraph FN PN} (hdg : dg.IsDGMod ND T)
    (hwf : freshWF ND T = true) {n : FN} {kf kc vc : Nat} {gf : GInst FN PN}
    (hgf : dg.nodes[kf]? = some gf) (hgfr : gf.ref = .fresh)
    (hgfc : gf.conclusions = [⟨"Fr", false, [.fresh n]⟩]) (hce : ((kf, 0), (kc, vc)) ∈ dg.edges) :
    ∀ k g, dg.nodes[k]? = some g → g.ref ≠ .fresh → g.occ n →
      k = kc ∨ ∃ k'' u v g'', ((k'', u), (k, v)) ∈ dg.edges ∧ k'' < k ∧
        dg.nodes[k'']? = some g'' ∧ g''.ref ≠ .fresh ∧ g''.occ n := by
  intro k g hg hgref hocc
  obtain ⟨r, hr, ρ, hρ, hgr⟩ := hdg.inst _ (List.mem_of_getElem? hg)
  have hrref : r.ref ≠ .fresh := by rw [hgr] at hgref; exact hgref
  have hw := List.all_eq_true.1 hwf r hr
  simp only [hrref, ↓reduceIte, Bool.and_eq_true] at hw
  -- the occurrence comes from a variable of the rule, which is in a premise
  obtain ⟨f, hf, m, hm, hsub⟩ := hocc
  rw [hgr] at hf
  simp only [NRule.instC, List.mem_append, List.mem_map] at hf
  have : ∃ fr ∈ r.rule.premises ++ r.rule.actions ++ r.rule.conclusions,
      f = fr.instC (sigSyms T.sig) ρ := by
    rcases hf with (⟨fr, h, rfl⟩ | ⟨fr, h, rfl⟩) | ⟨fr, h, rfl⟩
    · exact ⟨fr, by simp [h], rfl⟩
    · exact ⟨fr, by simp [h], rfl⟩
    · exact ⟨fr, by simp [h], rfl⟩
  obtain ⟨fr, hfr, rfl⟩ := this
  simp only [Semantics.Fact.instC, List.mem_map] at hm
  obtain ⟨t, ht, rfl⟩ := hm
  obtain ⟨x, hx, hsx⟩ := sub_fresh_inst t ((sub_fresh_cn _ _).1 hsub)
  have hxr : x ∈ r.vars := by
    unfold NRule.vars
    exact List.mem_flatMap.2 ⟨fr, hfr, List.mem_flatMap.2 ⟨t, ht, hx⟩⟩
  have hxw := List.all_eq_true.1 hw.1 x hxr
  simp only [Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem] at hxw
  rcases hxw with (hpub | hnat) | hprem
  · -- a public variable takes a public name, which contains no fresh name
    have := indomain_of_gsubst hρ x
    rw [hpub] at this
    obtain ⟨p, hp⟩ := this
    rw [hp] at hsx
    have := sub_atom hsx (fun _ _ e => by cases e)
    cases this
  · have hn := indomain_of_gsubst hρ x
    rw [hnat] at hn
    exact False.elim (noFreshInNumber hn hsx)
  · obtain ⟨q, hq, hxq⟩ := List.mem_flatMap.1 hprem
    obtain ⟨v, hv⟩ := index_of_mem hq
    have hprq : dg.prem (k, v) = some (q.instC (sigSyms T.sig) ρ) := by
      simp [DGraph.prem, hg, hgr, NRule.instC, List.getElem?_map, hv]
    obtain ⟨k'', u, g'', he, hlt, hg'', r'', hr'', ρ'', hρ'', hgr'', c, hc, hce'⟩ :=
      prem_source hdg hprq
    by_cases hf'' : g''.ref = .fresh
    · -- the source is a `Fresh` node: of `n`, so the premise is the consumer's
      have hw'' := List.all_eq_true.1 hwf r'' hr''
      have hr''f : r''.ref = .fresh := by rw [hgr''] at hf''; exact hf''
      simp only [hr''f, ↓reduceIte] at hw''
      obtain ⟨y, hy, hconcs⟩ := isFreshShape_spec hw''
      rw [hconcs] at hc
      have hu : u = 0 := by
        rcases u with _ | u
        · rfl
        · simp at hc
      subst hu
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hc
      subst hc
      have hdom := indomain_of_gsubst hρ'' y
      rw [hy] at hdom
      obtain ⟨n', hn'⟩ := hdom
      -- the premise `q ρ` is `Fr(n')`, and it contains `n`
      have hqe : q.instC (sigSyms T.sig) ρ = ⟨"Fr", false, [.fresh n']⟩ := by
        rw [← hce']
        simp [frFact, Semantics.Fact.instC, Term.inst_var, Term.inst_pub, Term.inst_app, hn']
      have hxin : (Term.fresh n : Msg FN PN).Sub (.fresh n') := by
        obtain ⟨tq, htq, hxtq⟩ := List.mem_flatMap.1 hxq
        have h2 := sub_inst_var (ρ := ρ) tq hxtq
        have hmem : cn (sigSyms T.sig) (tq.inst ρ) ∈ (q.instC (sigSyms T.sig) ρ).args := by
          simp only [Semantics.Fact.instC, List.mem_map]; exact ⟨tq, htq, rfl⟩
        rw [hqe] at hmem
        simp only [List.mem_singleton] at hmem
        have h3 := (sub_fresh_cn (sigSyms T.sig) _).2 (hsx.trans h2)
        rw [hmem] at h3
        exact h3
      have hnn := sub_fresh_fresh hxin
      subst hnn
      have hg''c : g''.conclusions = [⟨"Fr", false, [.fresh n]⟩] := by
        rw [hgr'']
        simp [NRule.instC, hconcs, frFact, Semantics.Fact.instC, Term.inst_var, Term.inst_pub, Term.inst_app, hn']
      have hkk := hdg.dg4 _ _ _ _ hg'' hgf hf'' hgfr (by rw [hg''c, hgfc])
      subst hkk
      have hlin : ∃ f, dg.conc (k'', 0) = some f ∧ f.persistent = false :=
        ⟨⟨"Fr", false, [.fresh n]⟩, by simp [DGraph.conc, hgf, hgfc], rfl⟩
      have := hdg.dg3 _ he _ hce rfl hlin
      simp only [Prod.mk.injEq] at this
      exact .inl this.1
    · -- the source is an earlier node that contains `n`
      have hocc'' : g''.occ n := by
        refine ⟨c.instC (sigSyms T.sig) ρ'', ?_, ?_⟩
        · rw [hgr'']
          simp only [NRule.instC, List.mem_append, List.mem_map]
          exact .inr ⟨c, List.mem_of_getElem? hc, rfl⟩
        · rw [hce']
          obtain ⟨tq, htq, hxtq⟩ := List.mem_flatMap.1 hxq
          refine ⟨cn (sigSyms T.sig) (tq.inst ρ), ?_,
            (sub_fresh_cn _ _).2 (hsx.trans (sub_inst_var tq hxtq))⟩
          simp only [Semantics.Fact.instC, List.mem_map]; exact ⟨tq, htq, rfl⟩
      exact .inr ⟨k'', u, v, g'', he, hlt, hg'', hf'', hocc''⟩

/-! ## Routes -/

/-- The last of a nonempty list, given by its head and tail. -/
def lastOf {α : Type} : α → List α → α
  | a, [] => a
  | _, b :: rest => lastOf b rest

/-- All but the last. -/
def initOf {α : Type} : α → List α → List α
  | _, [] => []
  | a, b :: rest => a :: initOf b rest

theorem head_init_or_last {α : Type} (a : α) (l : List α) : a ∈ initOf a l ∨ a = lastOf a l := by
  cases l with
  | nil => exact .inr rfl
  | cons b rest => exact .inl (by simp [initOf])

/-- Node `a` has one conclusion, a linear fact, with an edge to node `b`. -/
def DGraph.Passes (dg : DGraph FN PN) (a b : Nat) : Prop :=
  (∃ g c, dg.nodes[a]? = some g ∧ g.conclusions = [c] ∧ c.persistent = false) ∧
  ∃ v, ((a, 0), (b, v)) ∈ dg.edges

/-- A route: each node passes its one linear conclusion to the next. -/
def DGraph.Route (dg : DGraph FN PN) : Nat → List Nat → Prop
  | _, [] => True
  | a, b :: rest => dg.Passes a b ∧ DGraph.Route dg b rest

omit [PubConst PN] in
theorem DGraph.Route.next {dg : DGraph FN PN} : ∀ {l : List Nat} {a : Nat}, dg.Route a l →
    ∀ x ∈ initOf a l, ∃ y, dg.Passes x y ∧ (y ∈ initOf a l ∨ y = lastOf a l)
  | [], _, _, x, hx => by simp [initOf] at hx
  | b :: rest, a, h, x, hx => by
    simp only [initOf, List.mem_cons] at hx
    rcases hx with rfl | hx
    · refine ⟨b, h.1, ?_⟩
      rcases head_init_or_last b rest with hb | hb
      · exact .inl (by simp [initOf, hb])
      · exact .inr hb
    · obtain ⟨y, hy, hy'⟩ := DGraph.Route.next h.2 x hx
      refine ⟨y, hy, ?_⟩
      rcases hy' with hy' | hy'
      · exact .inl (by simp [initOf, hy'])
      · exact .inr hy'

/-- **The end of the consumer's route comes first** among the nodes other than `Fresh` that
    contain `n` and are not on the route before its end. -/
theorem fresh_route_first {T : Theory} {dg : DGraph FN PN} (hdg : dg.IsDGMod ND T)
    (hwf : freshWF ND T = true) {n : FN} {kf kc vc : Nat} {gf : GInst FN PN}
    (hgf : dg.nodes[kf]? = some gf) (hgfr : gf.ref = .fresh)
    (hgfc : gf.conclusions = [⟨"Fr", false, [.fresh n]⟩]) (hce : ((kf, 0), (kc, vc)) ∈ dg.edges)
    {rs : List Nat} (hroute : dg.Route kc rs) :
    ∀ k g, dg.nodes[k]? = some g → g.ref ≠ .fresh → g.occ n → k ∉ initOf kc rs →
      lastOf kc rs ≤ k := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
  intro g hg hgref hocc hnot
  rcases fresh_occ_source hdg hwf hgf hgfr hgfc hce k g hg hgref hocc with rfl |
    ⟨k'', u, v, g'', he, hlt, hg'', hf'', hocc''⟩
  · rcases head_init_or_last k rs with h | h
    · exact absurd h hnot
    · exact Nat.le_of_eq h.symm
  · by_cases hin : k'' ∈ initOf kc rs
    · -- the source is on the route: its one linear conclusion feeds the next node
      obtain ⟨y, ⟨⟨g0, c, hg0, hc0, hlin⟩, v', he'⟩, hy⟩ := hroute.next k'' hin
      obtain ⟨_, f, hcf, _⟩ := hdg.dg1 _ he
      have hu : u = 0 := by
        simp only [DGraph.conc, hg0, Option.bind_some, hc0] at hcf
        rcases u with _ | u
        · rfl
        · simp at hcf
      subst hu
      have := hdg.dg3 _ he _ he' rfl ⟨c, by simp [DGraph.conc, hg0, hc0], hlin⟩
      simp only [Prod.mk.injEq] at this
      obtain ⟨rfl, _⟩ := this
      rcases hy with hy | hy
      · exact absurd hy hnot
      · exact Nat.le_of_eq hy.symm
    · exact Nat.le_of_lt (Nat.lt_of_le_of_lt (ih k'' hlt g'' hg'' hf'' hocc'' hin) hlt)

/-! ## The step -/

/-- Node `a` of the system has one conclusion, a linear fact, with an edge to node `b`. -/
def passesOn (Γ : System) (a b : TimepointVar) : Prop :=
  (∃ na ∈ Γ.nodes, na.id = a ∧ na.conclusions.length = 1 ∧ ∀ c ∈ na.conclusions, c.persistent = false) ∧
  ∃ e ∈ Γ.edges, e.1 = (a, 0) ∧ e.2.1 = b

instance (Γ : System) (a b : TimepointVar) : Decidable (passesOn Γ a b) := by
  unfold passesOn; infer_instance

/-- A route of the system. -/
def routeOk (Γ : System) : TimepointVar → List TimepointVar → Prop
  | _, [] => True
  | a, b :: rest => passesOn Γ a b ∧ routeOk Γ b rest

instance (Γ : System) : ∀ (a : TimepointVar) (l : List TimepointVar), Decidable (routeOk Γ a l)
  | _, [] => isTrue trivial
  | a, b :: rest =>
    have := instDecidableRouteOk Γ b rest
    by unfold routeOk; infer_instance

/-- Node `a` is not node `nj`: by its rule, or its facts do not unify with those of `nj`. -/
def otherNode (U : Unifier) (Γ : System) (nj : Node) (a : TimepointVar) : Prop :=
  ∃ na ∈ Γ.nodes, na.id = a ∧
    (na.ref ≠ nj.ref ∨ factsDisjoint U (nodeFact na) (nodeFact nj) = true)

instance (U : Unifier) (Γ : System) (nj : Node) (a : TimepointVar) : Decidable (otherNode U Γ nj a) := by
  unfold otherNode; infer_instance

/-- A rule consumes a fresh value and also needs that value as part of
    another input. In a normal graph that input would have had to exist
    before the value was introduced. -/
def freshConflict (ps : List (Semantics.Fact TheoryTerm)) (x : Var) : Bool :=
  x.sort == .fresh && ps.contains (frFact (.var x)) &&
    ps.any (fun q => q.name != "Fr" && (factVars q).contains x)

theorem freshConflict_false {T : Theory} {Γ : System} {dg : DGraph FN PN} {θ : Valuation FN PN}
    (hM : Model ND T Γ dg θ) (hwf : freshWF ND T = true) {ni : Node} (hni : ni ∈ Γ.nodes)
    {x : Var} (bad : freshConflict ni.premises x = true) : False := by
  simp only [freshConflict, Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem, List.any_eq_true,
    bne_iff_ne] at bad
  obtain ⟨⟨hxs, hfr⟩, q, hq, hname, hxq⟩ := bad
  have hdg := hM.normal.toIsDGMod
  obtain ⟨n, hn⟩ : ∃ n, θ.msg x = .fresh n := by
    have := hM.sorts x; rw [hxs] at this; exact this
  obtain ⟨kc, _, hgc⟩ := hM.holds.nodes ni hni
  obtain ⟨vc, hvc⟩ := index_of_mem hfr
  have hpc : dg.prem (kc, vc) = some ⟨"Fr", false, [.fresh n]⟩ := by
    simp [DGraph.prem, hgc, Node.inst, List.getElem?_map, hvc, frFact, Semantics.Fact.instC,
      Term.inst_var, Term.inst_pub, Term.inst_app, hn]
  obtain ⟨kf, gf, hgf, hgfr, hgfc, hce⟩ := fresh_source hdg hwf hpc
  obtain ⟨v, hv⟩ := index_of_mem hq
  have hprq : dg.prem (kc, v) = some (q.instC (sigSyms T.sig) θ.msg) := by
    simp [DGraph.prem, hgc, Node.inst, List.getElem?_map, hv]
  obtain ⟨k, u, g, _, hlt, hg, r, hr, ρ, _, hgr, c, hc, hce'⟩ := prem_source hdg hprq
  have hnf : g.ref ≠ .fresh := by
    intro he
    have hrf : r.ref = .fresh := by rw [hgr] at he; exact he
    have hw := List.all_eq_true.1 hwf r hr
    simp only [hrf, ↓reduceIte] at hw
    obtain ⟨_, _, hconcs⟩ := isFreshShape_spec hw
    have hmem := List.mem_of_getElem? hc
    rw [hconcs, List.mem_singleton] at hmem
    exact hname (by simpa [hmem, frFact, Semantics.Fact.instC] using congrArg Semantics.Fact.name hce'.symm)
  have hocc : g.occ n := by
    obtain ⟨t, ht, hxt⟩ := List.mem_flatMap.1 hxq
    refine ⟨q.instC (sigSyms T.sig) θ.msg, ?_, cn (sigSyms T.sig) (t.inst θ.msg), ?_, ?_⟩
    · rw [hgr, ← hce']
      simp only [NRule.instC, List.mem_append, List.mem_map]
      exact .inr ⟨c, List.mem_of_getElem? hc, rfl⟩
    · simp only [Semantics.Fact.instC, List.mem_map]; exact ⟨t, ht, rfl⟩
    · have := sub_inst_var (ρ := θ.msg) t hxt
      rw [hn] at this
      exact (sub_fresh_cn _ _).2 this
  exact (Nat.not_le_of_lt hlt) (fresh_route_first hdg hwf hgf hgfr hgfc hce
    (rs := []) trivial k g hg hnf hocc (by simp [initOf]))

/-- Node `i` consumes `Fr(~x)` and `route` continues from it, each node passing its one
    linear conclusion to the next; node `j`, not a `Fresh` node and not unifiable with any
    node of the route, contains `~x`: the last node of the route is before `j` (without a
    route, `i < j`). With `i = j` and an empty route, a consumer that
    requires the same fresh value as another input is impossible.
    `wf` is `freshWF ND T`, computed once per check. -/
def freshOrderStep (U : Unifier) (wf : Bool) (i j : TimepointVar) (x : Var)
    (route : List TimepointVar) (Γ : System) : Option (List System) :=
  if i = j ∧ route = [] ∧ wf = true ∧
      (∃ ni ∈ Γ.nodes, ni.id = i ∧ freshConflict ni.premises x = true) then some []
  else if wf = true ∧ x.sort = .fresh ∧
      (∃ ni ∈ Γ.nodes, ni.id = i ∧ frFact (.var x) ∈ ni.premises) ∧ routeOk Γ i route ∧
      (∃ nj ∈ Γ.nodes, nj.id = j ∧ x ∈ nj.varsM ∧ nj.ref ≠ .fresh ∧
        ∀ a ∈ i :: route, otherNode U Γ nj a) then
    some [Γ.addLess (lastOf i route, j)]
  else none

/-- A route of the system is one of the graph. -/
theorem routeOk_model {T : Theory} {Γ : System} {dg : DGraph FN PN} {θ : Valuation FN PN}
    (hM : Model ND T Γ dg θ) : ∀ {route : List TimepointVar} {a : TimepointVar} {ka : Nat},
    routeOk Γ a route → AtNode θ a ka →
    ∃ ks, dg.Route ka ks ∧ AtNode θ (lastOf a route) (lastOf ka ks) ∧
      ∀ k, k ∈ initOf ka ks ∨ k = lastOf ka ks → ∃ b ∈ a :: route, AtNode θ b k
  | [], a, ka, _, hka => ⟨[], trivial, hka, fun k hk => by
      rcases hk with hk | hk
      · simp [initOf] at hk
      · exact ⟨a, by simp, by simpa [lastOf, hk] using hka⟩⟩
  | b :: rest, a, ka, h, hka => by
    obtain ⟨⟨⟨na, hna, hida, hlen, hlin⟩, e, he, he1, he2⟩, hrest⟩ := h
    obtain ⟨k, l, hk, hl, hedge⟩ := hM.holds.edges e he
    rw [he1] at hk hedge
    rw [he2] at hl
    have hkk := atNode_inj hk hka
    subst hkk
    obtain ⟨ks, hks, hlast, hall⟩ := routeOk_model hM hrest hl
    obtain ⟨k', hk', hg⟩ := hM.holds.nodes na hna
    rw [hida] at hk'
    have := atNode_inj hk' hka
    subst this
    obtain ⟨c, hc⟩ : ∃ c, na.conclusions = [c] := by
      match hcs : na.conclusions, hlen with
      | [c], _ => exact ⟨c, rfl⟩
    refine ⟨l :: ks, ⟨⟨⟨_, c.instC (sigSyms T.sig) θ.msg, hg, by simp [Node.inst, hc], ?_⟩, _, hedge⟩, hks⟩,
      hlast, ?_⟩
    · simpa [Semantics.Fact.instC] using hlin c (by simp [hc])
    · intro k0 hk0
      simp only [initOf, List.mem_cons, lastOf] at hk0
      rcases hk0 with (rfl | hk0) | hk0
      · exact ⟨a, by simp, hka⟩
      · obtain ⟨b', hb', hat⟩ := hall k0 (.inl hk0)
        exact ⟨b', List.mem_cons_of_mem _ hb', hat⟩
      · obtain ⟨b', hb', hat⟩ := hall k0 (.inr hk0)
        exact ⟨b', List.mem_cons_of_mem _ hb', hat⟩

theorem freshOrderStep_complete {T : Theory} {wf : Bool} {i j : TimepointVar} {x : Var}
    {route : List TimepointVar} {Γ : System}
    {Γs : List System} {U : Unifier} (hU : U.Sound FN PN T.sig) (hwf : wf = freshWF ND T)
    (h : freshOrderStep U wf i j x route Γ = some Γs) :
    Complete FN PN ND T Γ Γs := by
  subst hwf
  intro dg θ hM
  unfold freshOrderStep at h
  split at h
  · rename_i hi
    obtain ⟨_, _, hwf, ni, hni, _, bad⟩ := hi
    exact False.elim (freshConflict_false hM hwf hni bad)
  split at h
  · rename_i hc
    obtain ⟨hwf, hxs, ⟨ni, hni, hid, hfr⟩, hroute, nj, hnj, hjd, hxj, hjref, hdiff⟩ := hc
    cases h
    have hdg := hM.normal.toIsDGMod
    obtain ⟨n, hn⟩ : ∃ n, θ.msg x = .fresh n := by
      have := hM.sorts x; rw [hxs] at this; exact this
    -- the consumer and its `Fresh` node
    obtain ⟨kc, hkc, hgc⟩ := hM.holds.nodes ni hni
    obtain ⟨vc, hvc⟩ := index_of_mem hfr
    have hpc : dg.prem (kc, vc) = some ⟨"Fr", false, [.fresh n]⟩ := by
      simp [DGraph.prem, hgc, Node.inst, List.getElem?_map, hvc, frFact, Semantics.Fact.instC,
        Term.inst_var, Term.inst_pub, Term.inst_app, hn]
    obtain ⟨kf, gf, hgf, hgfr, hgfc, hce⟩ := fresh_source hdg hwf hpc
    -- node `j` contains `n`
    obtain ⟨kj, hkj, hgj⟩ := hM.holds.nodes nj hnj
    have hocc : (nj.inst (sigSyms T.sig) θ.msg).occ n := by
      unfold Node.varsM at hxj
      obtain ⟨f, hf, hxf⟩ := List.mem_flatMap.1 hxj
      obtain ⟨t, ht, hxt⟩ := List.mem_flatMap.1 hxf
      refine ⟨f.instC (sigSyms T.sig) θ.msg, ?_, cn (sigSyms T.sig) (t.inst θ.msg), ?_, ?_⟩
      · simp only [Node.inst, List.mem_append, List.mem_map] at hf ⊢
        rcases hf with (h | h) | h
        · exact .inl (.inl ⟨f, h, rfl⟩)
        · exact .inl (.inr ⟨f, h, rfl⟩)
        · exact .inr ⟨f, h, rfl⟩
      · simp only [Semantics.Fact.instC, List.mem_map]; exact ⟨t, ht, rfl⟩
      · have := sub_inst_var (ρ := θ.msg) t hxt
        rw [hn] at this
        exact (sub_fresh_cn _ _).2 this
    -- the route in the graph; `j` is none of its nodes
    rw [hid] at hkc
    obtain ⟨ks, hks, hlast, hall⟩ := routeOk_model hM hroute hkc
    have hne : ∀ k, k ∈ initOf kc ks ∨ k = lastOf kc ks → k ≠ kj := by
      intro k hk e
      subst e
      obtain ⟨b, hb, hat⟩ := hall k hk
      obtain ⟨nb, hnb, hidb, hd⟩ := hdiff b hb
      obtain ⟨kb, hkb, hgb⟩ := hM.holds.nodes nb hnb
      rw [hidb] at hkb
      have := atNode_inj hkb hat
      subst this
      rw [hgb] at hgj
      have hinst := Option.some.inj hgj
      rcases hd with hr | hd
      · exact hr (by simpa [Node.inst] using congrArg GInst.ref hinst)
      · exact factsDisjoint_sound hM.sorts hU hd (nodeFact_instC hinst)
    have hle := fresh_route_first hdg hwf hgf hgfr hgfc hce hks kj _ hgj
      (by simpa [Node.inst] using hjref) hocc (fun hin => hne kj (.inl hin) rfl)
    have hlt : lastOf kc ks < kj := Nat.lt_of_le_of_ne hle (hne _ (.inr rfl))
    rw [hjd] at hkj
    exact ⟨_, List.mem_singleton_self _, θ,
      { hM with holds := System.holds_addLess hM.holds (atNode_lt hlast hkj hlt) }, rfl⟩
  · cases h

end Tamarin.Cert
