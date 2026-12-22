/-
  Sources, applied as one step.

  Tamarin solves a premise or action goal with a precomputed case distinction (a source): the
  cases of the goal with variables for its terms, each solved further. A proof applies one
  source many times, so a certificate has each source's derivation once
  (`Cert/SourceCert.lean`) and the step of this file where a source is applied.

  * `Source`, `Source.OK`: a source is a goal (a fact over variables, as a premise or as an
    action of the node at `tp`) and its cases, systems whose interface (`Iface`) has the
    goal's terms and node variable as the case has them. A source is certified if, in every
    graph whose node at `tp` has the goal's instance, some case has a model that gives the
    case's interface the values of the goal's terms and node variable. A premise goal stands
    for every premise of the node with the fact: its case is for the conclusion whose edge
    the premise takes, and has the node of that conclusion as the last node of its
    interface.
  * `Model.union`: models of two systems on one graph, with no common message variable and
    equal timepoints for common node variables, give a model of their union.
  * `applySource`, `applySource_complete`: the step. The actual goal is an instance of the
    source's goal; each case is renamed (`renameStep`) to names that the system does not
    have, except the goal's node variable, which becomes the actual goal's; the system gets
    the case's constraints, for a premise goal the edge from the case's conclusion to the
    actual premise, and the terms of the case's interface are unified with the actual
    goal's.
-/
import TamarinCertCore.MoreSteps

namespace Tamarin.Cert

open Tamarin.Semantics

set_option linter.unusedSimpArgs false

variable {FN PN : Type} [PubConst PN] {ND : NDSpec}

/-! ## Certified sources -/

/-- The kind of goal of a source: a premise of a node (any premise with the fact), or an
    action of a node. -/
inductive GKind where
  | prem
  | act
  deriving Repr, DecidableEq

/-- Node `n` of the graph has the fact as its premise `v`, or (`act`, for any `v`) among its
    actions. -/
def GKind.At (k : GKind) (dg : DGraph FN PN) (n v : Nat) (fi : SFact FN PN) : Prop :=
  match k with
  | .prem => dg.prem (n, v) = some fi
  | .act => ∃ g, dg.nodes[n]? = some g ∧ fi ∈ g.actions

/-- What a case of a source gives, for the node at `n` with the goal's instance as its
    premise `v` (`prem`; the case is for conclusion `c` of a node, the last of its interface)
    or as an action: the value `x` of the case's interface is that of the goal's terms and
    node variable `g`, and for a premise also the timepoint of the node at `k'` whose
    conclusion `c` has the edge to the premise. -/
def GKind.Val (k : GKind) (dg : DGraph FN PN) (n v c : Nat) (g x : List (Msg FN PN) × List Rat) : Prop :=
  match k with
  | .prem => ∃ k', ((k', c), (n, v)) ∈ dg.edges ∧ x = (g.1, g.2 ++ [((k' + 1 : Nat) : Rat)])
  | .act => x = g

/-- A source: the goal (a fact at the node variable `tp`) and its cases, each with the
    conclusion that a premise goal takes (`GKind.Val`; `0` for an action goal). -/
structure Source where
  kind : GKind
  fact : Semantics.Fact TheoryTerm
  tp : TimepointVar
  cases : List (System × Nat)
  deriving Repr

/-- The interface of a source's goal: its terms and its node variable. -/
def Source.goal (s : Source) : Iface := ⟨s.fact.args, [s.tp]⟩

variable (FN PN) in
/-- **What a certified source states**: in every normal dependency graph that the theory
    admits and under every valuation with values in normal form, if the node at `tp` has the
    instance of the goal (as any premise `v`, or as an action), then some case has a model on
    the same graph whose valuation gives the case's interface the values of the goal's terms
    and node variable, for a premise goal with the node whose conclusion has the edge to
    premise `v` (`GKind.Val`). -/
def Source.OKAt (ND : NDSpec) (T : Theory) (s : Source) (n : Nat) : Prop :=
  ∀ (dg : DGraph FN PN) (θ : Valuation FN PN), dg.NormalMod ND T → dg.Built T.sig →
    T.Admits (dg.trace T.sig.equations) → θ.RespectsSorts T.sig →
    (∀ x, IrreducibleMod T.sig.acEquations T.sig.rewriteRules (θ.msg x)) →
    ∀ v, AtNode θ s.tp n → s.kind.At dg n v (s.fact.instC (sigSyms T.sig) θ.msg) →
    ∃ Δ ∈ s.cases, ∃ θ' : Valuation FN PN, Model ND T Δ.1 dg θ' ∧
      s.kind.Val dg n v Δ.2 (s.goal.val (sigSyms T.sig) θ) (Δ.1.iface.val (sigSyms T.sig) θ')

variable (FN PN) in
/-- A source covers its goal at every node of every admitted normal graph. -/
def Source.OK (ND : NDSpec) (T : Theory) (s : Source) : Prop :=
  ∀ n, s.OKAt FN PN ND T n

/-! ## The union of two systems -/

private def joinSystems (Γ Δ : System) (off : Nat) (known : GF → Bool) : System where
  nodes := Γ.nodes ++ Δ.nodes
  edges := Γ.edges ++ Δ.edges
  chains := Γ.chains ++ Δ.chains
  less := Γ.less ++ Δ.less
  formulas := Γ.formulas ++ Δ.formulas.filter (fun g => !known g)
  disjs := Γ.disjs ++ Δ.disjs.map (fun D => { D with id := D.id + off })
  iface := Γ.iface

/-- The union of two systems, with the interface of the first; `off` is added to the numbers
    of the second's pending disjunctions (steps name them by number). A formula of the
    second that the first has is not repeated (the cases of a source have the restrictions
    and reused lemmas, as the system does). -/
def System.union (Γ Δ : System) (off : Nat) : System :=
  joinSystems Γ Δ off Γ.formulas.contains

theorem System.holds_union {dg : DGraph FN PN} {sig : Signature}
    {θ : Valuation FN PN} {Γ Δ : System} (off : Nat)
    (hΓ : Γ.Holds dg sig θ) (hΔ : Δ.Holds dg sig θ) : (Γ.union Δ off).Holds dg sig θ := by
  refine { nodes := ?_, edges := ?_, chains := ?_, less := ?_, formulas := ?_, disjs := ?_ }
  · intro n hn; rcases List.mem_append.1 hn with h | h
    · exact hΓ.nodes n h
    · exact hΔ.nodes n h
  · intro e he; rcases List.mem_append.1 he with h | h
    · exact hΓ.edges e h
    · exact hΔ.edges e h
  · intro e he; rcases List.mem_append.1 he with h | h
    · exact hΓ.chains e h
    · exact hΔ.chains e h
  · intro p hp; rcases List.mem_append.1 hp with h | h
    · exact hΓ.less p h
    · exact hΔ.less p h
  · intro g hg; rcases List.mem_append.1 hg with h | h
    · exact hΓ.formulas g h
    · exact hΔ.formulas g (List.mem_filter.1 h).1
  · intro D hD; rcases List.mem_append.1 hD with h | h
    · exact hΓ.disjs D h
    · obtain ⟨D', hD', rfl⟩ := List.mem_map.1 h
      exact hΔ.disjs D' hD'

/-- **Models of two systems on one graph give a model of their union**, if the systems have
    no message variable in common and their common node variables have the same timepoints.
    The new valuation agrees with each model's on its system's variables. -/
theorem Model.union {T : Theory} {Γ Δ : System} {dg : DGraph FN PN} {θ θ1 : Valuation FN PN}
    (hM : Model ND T Γ dg θ) (hD : Model ND T Δ dg θ1) (off : Nat)
    (hm : ∀ x ∈ Δ.varsM, x ∉ Γ.varsM)
    (ht : ∀ t ∈ Δ.varsT, t ∈ Γ.varsT → θ1.time t = θ.time t) :
    ∃ θ2 : Valuation FN PN, Model ND T (Γ.union Δ off) dg θ2 ∧
      (∀ x ∈ Γ.varsM, θ2.msg x = θ.msg x) ∧ (∀ t ∈ Γ.varsT, θ2.time t = θ.time t) ∧
      (∀ x ∈ Δ.varsM, θ2.msg x = θ1.msg x) ∧ (∀ t ∈ Δ.varsT, θ2.time t = θ1.time t) := by
  classical
  let θ2 : Valuation FN PN :=
    ⟨fun x => if x ∈ Γ.varsM then θ.msg x else θ1.msg x,
     fun t => if t ∈ Γ.varsT then θ.time t else θ1.time t⟩
  have hΓM : ∀ x ∈ Γ.varsM, θ2.msg x = θ.msg x := fun x hx => by
    show (if x ∈ Γ.varsM then θ.msg x else θ1.msg x) = _
    simp only [hx, ↓reduceIte]
  have hΓT : ∀ t ∈ Γ.varsT, θ2.time t = θ.time t := fun t h => by
    show (if t ∈ Γ.varsT then θ.time t else θ1.time t) = _
    simp only [h, ↓reduceIte]
  have hΔM : ∀ x ∈ Δ.varsM, θ2.msg x = θ1.msg x := fun x hx => by
    show (if x ∈ Γ.varsM then θ.msg x else θ1.msg x) = _
    simp only [hm x hx, ↓reduceIte]
  have hΔT : ∀ t ∈ Δ.varsT, θ2.time t = θ1.time t := fun t h => by
    show (if t ∈ Γ.varsT then θ.time t else θ1.time t) = _
    split
    · rename_i hΓ; exact (ht t h hΓ).symm
    · rfl
  refine ⟨θ2, ⟨hM.normal, hM.built, hM.admits, ?_, ?_, ?_⟩, hΓM, hΓT, hΔM, hΔT⟩
  · intro x
    show InDomain T.sig x.sort (if x ∈ Γ.varsM then θ.msg x else θ1.msg x)
    split
    · exact hM.sorts x
    · exact hD.sorts x
  · intro x
    show IrreducibleMod _ _ (if x ∈ Γ.varsM then θ.msg x else θ1.msg x)
    split
    · exact hM.nf x
    · exact hD.nf x
  · exact System.holds_union off
      (System.holds_congr (fun x hx => (hΓM x hx).symm) (fun t h => (hΓT t h).symm) hM.holds)
      (System.holds_congr (fun x hx => (hΔM x hx).symm) (fun t h => (hΔT t h).symm) hD.holds)

/-! ## Applying a certified source -/

/-- The fact with the terms of a case's interface. -/
def caseFact (fa : Semantics.Fact TheoryTerm) (Δ : System) : Semantics.Fact TheoryTerm :=
  ⟨fa.name, fa.persistent, Δ.iface.tms⟩

/-- What an application gives for one case of a source: names for the case's message
    variables and node variables, and what is added to the numbers of its pending
    disjunctions. -/
structure CaseNames where
  vars : List (Var × Var) := []
  nodes : List (TimepointVar × TimepointVar) := []
  off : Nat := 0
  deriving Repr

/-- The edge that the application of a source adds for a case of a premise goal: from
    conclusion `c` of the case's node for the premise, the last node of its interface `tps`,
    to premise `v` of the actual goal's node `ia` (`GKind.Val`), after the other edges. -/
def System.srcEdge (Γ : System) (k : GKind) (tps : List TimepointVar) (c : Nat) (ia : TimepointVar)
    (v : Nat) : System :=
  match k, tps with
  | .prem, [_, j] => { Γ with edges := Γ.edges ++ [((j, c), (ia, v))] }
  | _, _ => Γ

/-- A formula mentioning a new variable cannot already be in the system.
    Reuse the case's freshness indices before scanning existing formulas. -/
private def knownFormula (Γ : System) (vm : Std.HashSet Var) (vt : Std.HashSet TimepointVar)
    (g : GF) : Bool :=
  let f := g.toFormula
  f.freeT.all vt.contains && f.freeM.all vm.contains && Γ.formulas.contains g

private theorem knownFormula_eq (Γ : System) :
    knownFormula Γ (.ofList Γ.varsM) (.ofList Γ.varsT) = Γ.formulas.contains := by
  funext g
  by_cases hg : g ∈ Γ.formulas
  · simp only [knownFormula, List.contains_iff_mem.mpr hg, Bool.and_true, Bool.and_eq_true,
      List.all_eq_true, Std.HashSet.contains_ofList, List.contains_iff_mem]
    exact ⟨fun _ => System.mem_varsT_formula hg, fun _ => System.mem_varsM_formula hg⟩
  · simp [knownFormula, hg]

/-- A substitution outside a node's variables leaves its rule instance unchanged. -/
private theorem fixedNode (s : Var → TheoryTerm) (n : Node)
    (h : ∀ x ∈ n.varsM, s x = .var x) : n.substF s = n := by
  have term (t : TheoryTerm) (ht : ∀ x ∈ t.vars, s x = .var x) : t.substF s = t := by
    induction t using Term.ind' with
    | hvar x => rw [Term.substF]; exact ht x (by simp [Term.vars_var])
    | hconst => rw [Term.substF]
    | happ f ts ih =>
      rw [Term.substF]
      congr 1
      refine (List.map_congr_left (g := id) ?_).trans (List.map_id _)
      exact fun a ha => ih a ha fun x hx =>
        ht x (by rw [Term.vars_app]; exact List.mem_flatMap.mpr ⟨a, ha, hx⟩)
  have facts (fs : List (Semantics.Fact TheoryTerm))
      (hf : ∀ f ∈ fs, f ∈ n.premises ++ n.actions ++ n.conclusions) :
      fs.map (·.substF s) = fs := by
    refine (List.map_congr_left (g := id) ?_).trans (List.map_id _)
    intro f hmem
    have args : f.args.map (·.substF s) = f.args := by
      refine (List.map_congr_left (g := id) ?_).trans (List.map_id _)
      exact fun t ht => term t fun x hx => h x (List.mem_flatMap.mpr
        ⟨f, hf f hmem, List.mem_flatMap.mpr ⟨t, ht, hx⟩⟩)
    simp [Semantics.Fact.substF, args]
  rw [Node.substF, facts n.premises (by intro f hf; simp [hf]),
      facts n.actions (by intro f hf; simp [hf]),
      facts n.conclusions (by intro f hf; simp [hf])]

/-- Apply a case unifier to the joined system. If every binding is local to
    the case, only its new nodes need substitution. -/
private def applyJoined (Γ Δ : System) (vm : Std.HashSet Var) (J : System) (σ : Subst) : System :=
  if σ.isEmpty then J
  else if σ.all (fun b => !vm.contains b.1) then
    let out := ({ J with nodes := Δ.nodes } : System).applySubst σ
    { out with nodes := Γ.nodes ++ out.nodes }
  else J.applySubst σ

private theorem applyJoined_eq (Γ Δ J : System) (hn : J.nodes = Γ.nodes ++ Δ.nodes)
    (σ : Subst) : applyJoined Γ Δ (.ofList Γ.varsM) J σ = J.applySubst σ := by
  unfold applyJoined
  split
  · rename_i h
    rw [List.isEmpty_iff.mp h]
    exact J.substF_var.symm
  split
  · rename_i hs
    have unchanged : Γ.nodes.map (Node.substF σ.app) = Γ.nodes := by
      refine (List.map_congr_left (g := id) ?_).trans (List.map_id _)
      intro n hmem
      apply fixedNode
      intro x hx
      have hv : x ∈ Γ.varsM := by
        simp only [System.varsM, List.mem_append]
        exact .inl (.inl (.inl (List.mem_flatMap.mpr ⟨n, hmem, hx⟩)))
      unfold Subst.app
      split
      · rename_i b hb
        have he : b.1 = x := by simpa using List.find?_some hb
        have h := List.all_eq_true.mp hs b (List.mem_of_find?_eq_some hb)
        simp [he, hv] at h
      · rfl
    simp only [System.applySubst, System.substF, hn, List.map_append, unchanged]
  · rfl

private theorem unifyJoined (Γ Δ J : System) (hn : J.nodes = Γ.nodes ++ Δ.nodes)
    (U : Unifier) (f g : Semantics.Fact TheoryTerm) :
    unifyInWith (applyJoined Γ Δ (.ofList Γ.varsM)) U J f g = unifyIn U J f g := by
  unfold unifyIn unifyInWith
  simp only [show applyJoined Γ Δ (.ofList Γ.varsM) J =
    System.applySubst J from funext (applyJoined_eq Γ Δ J hn)]

/-- One case of an applied source, for the actual goal `fa` at `ia` (premise `v` of `ia` for
    a premise goal, of kind `k`), with the conclusion `Δ.2` that a premise takes: the case is
    renamed by `r.vars` and `r.nodes`; after that it has no message variable of the system
    (`vm`), and of the system's node variables (`vt`) only `ia`, the first node variable of
    its interface. The system gets its constraints and the edge of a premise goal
    (`System.srcEdge`), and its interface's terms are unified with those of `fa` (one system
    per unifier). `finish` receives the substituted system and its unifier. -/
def applyCaseWith {α : Type} (finish : System → Subst → α) (U : Unifier)
    (Γ : System) (vm : Std.HashSet Var) (vt : Std.HashSet TimepointVar)
    (fa : Semantics.Fact TheoryTerm) (ia : TimepointVar) (k : GKind) (v : Nat) (Δ : System × Nat)
    (r : CaseNames) : Option (List α) :=
  match renameStep r.vars r.nodes Δ.1 with
  | some [Δ'] =>
    if (∀ x ∈ Δ'.varsM, x ∉ vm) ∧ (∀ t ∈ Δ'.varsT, t ∈ vt → t = ia) ∧
        Δ'.iface.tps.head? = some ia then
      unifyInWith (fun J σ => finish (applyJoined Γ Δ' vm J σ) σ) U
        ((joinSystems Γ Δ' r.off (knownFormula Γ vm vt)).srcEdge k Δ'.iface.tps Δ.2 ia v) (caseFact fa Δ') fa
    else none
  | _ => none

/-- The checker keeps the substituted system. The builder can also retain the
    corresponding bindings from the same unification. -/
def applyCase := applyCaseWith (fun J _ => J)

/-- The system has the goal: node `ia` with the fact as its premise `v`, or the action atom
    with terms whose values are normal forms (`normalTerm`). -/
def goalIn (T : Theory) (Γ : System) (fa : Semantics.Fact TheoryTerm) (ia : TimepointVar) (v : Nat) :
    GKind → Bool
  | .prem => Γ.nodes.any (fun n => decide (n.id = ia) && decide (n.premises[v]? = some fa))
  | .act => decide (GF.ato (.action fa ia) ∈ Γ.formulas) && fa.args.all (normalTerm T Γ)

/-- An application of a source of a table: the source, the actual goal (for a premise goal,
    premise `prem` of node `node`), the match of the source's goal with it, and the names for
    each case. -/
structure SrcApp where
  src : Nat
  fact : Semantics.Fact TheoryTerm
  node : TimepointVar
  /-- The index of the premise, for a premise goal. -/
  prem : Nat := 0
  /-- The variables of the source's goal as terms of the system. -/
  μ : Subst
  /-- The names for each case. -/
  rens : List CaseNames
  deriving Repr

/-- Test the source goal and its substitution independently of the cases.
    The builder already applies each case as it follows its branches. -/
def SrcApp.fits (a : SrcApp) (T : Theory) (Γ : System) (s : Source) : Bool :=
  decide (goalIn T Γ a.fact a.node a.prem s.kind = true ∧ s.fact.substF a.μ.app = a.fact ∧
    (∀ b ∈ a.μ, b.1 ∈ factVars s.fact ∧ sortOk T.sig b.1.sort b.2 = true) ∧
    a.rens.length = s.cases.length)

/-- **Apply a certified source** to a goal of the system: the source's goal under `μ` is the
    actual goal, and each case is added (`applyCase`). A case without unifier gives no
    system. -/
def applySource (U : Unifier) (T : Theory) (tbl : List Source) (a : SrcApp) (Γ : System) :
    Option (List System) :=
  match tbl[a.src]? with
  | none => none
  | some s =>
    if a.fits T Γ s then
      -- The same variables occur many times. Each case only tests membership.
      let vm := Std.HashSet.ofList Γ.varsM
      let vt := Std.HashSet.ofList Γ.varsT
      ((s.cases.zip a.rens).mapM (fun p => applyCase U Γ vm vt a.fact a.node s.kind a.prem p.1 p.2)).map
        List.flatten
    else none

theorem mem_zip_of_mem {α β : Type} {a : α} :
    ∀ {l : List α} {l' : List β}, a ∈ l → l'.length = l.length → ∃ b, (a, b) ∈ l.zip l'
  | [], _, h, _ => by cases h
  | _ :: _, [], _, hl => by simp at hl
  | x :: l, y :: l', h, hl => by
    rcases List.mem_cons.1 h with rfl | h
    · exact ⟨y, by simp⟩
    · obtain ⟨b, hb⟩ := mem_zip_of_mem h (by simpa using hl)
      exact ⟨b, by simp [hb]⟩

/-- **A goal of a system is in the graph of a model**: the node at the goal's node variable
    has the fact's instance, the instances of the fact's terms are in normal form, and the
    goal's variables are the system's. -/
theorem goalIn_sound {T : Theory} {Γ : System} {dg : DGraph FN PN} {θ : Valuation FN PN}
    (hM : Model ND T Γ dg θ) (hfr : EqFacts FN PN T.sig) {fa : Semantics.Fact TheoryTerm}
    {ia : TimepointVar} {v : Nat} {k : GKind} (h : goalIn T Γ fa ia v k = true) :
    (∃ n, AtNode θ ia n ∧ k.At dg n v (fa.instC (sigSyms T.sig) θ.msg)) ∧
    (∀ t ∈ fa.args, IrreducibleMod T.sig.acEquations T.sig.rewriteRules (t.inst θ.msg)) ∧
    (∀ x ∈ factVars fa, x ∈ Γ.varsM) := by
  cases k with
  | prem =>
    simp only [goalIn, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨n, hn, hid, hf⟩ := h
    obtain ⟨k, hk, hg⟩ := hM.holds.nodes n hn
    have hfm : fa ∈ n.premises := List.mem_of_getElem? hf
    refine ⟨⟨k, hid ▸ hk, ?_⟩, ?_, fun x hx => System.mem_varsM_node hn (.inl hfm) hx⟩
    · simp [GKind.At, DGraph.prem, hg, Node.inst, List.getElem?_map, hf]
    · intro t ht
      refine IrreducibleMod.congr (.symm (eqE_cn (sigAxioms T.sig) _))
        (hM.normal.n1 _ (List.mem_of_getElem? hg) (fa.instC (sigSyms T.sig) θ.msg) ?_ _ ?_)
      · simp only [Node.inst, List.mem_append, List.mem_map]
        exact .inl (.inl ⟨fa, hfm, rfl⟩)
      · simp only [Semantics.Fact.instC, List.mem_map]; exact ⟨t, ht, rfl⟩
  | act =>
    simp only [goalIn, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
    obtain ⟨hin, hirr⟩ := h
    have hsat := hM.holds.formulas _ hin
    simp only [GF.toFormula, GAtom.toFormula] at hsat
    obtain ⟨k, g, hk, hg, ri, r, hri, ρ, hρ, hgr, ai, af, hai, haeq⟩ :=
      action_witness hM hfr hirr hsat
    refine ⟨⟨k, hk, g, hg, ?_⟩,
      fun t ht => (normalTerm_sound hM hfr (hirr t ht)).2.congr (.symm (eqE_cn (sigAxioms T.sig) _)),
      fun x hx => System.mem_varsM_formula hin (by
        simp only [GF.toFormula, GAtom.toFormula, Formula.freeM]; exact hx)⟩
    rw [hgr, ← haeq]
    simp only [NRule.instC, List.mem_map]
    exact ⟨af, List.mem_of_getElem? hai, rfl⟩

/-- The valuation of a source's goal for an actual goal: the goal's variables take the values
    of their terms, its node variable the actual node's timepoint. -/
def matchVal (θ : Valuation FN PN) (μ : Subst) (tp ia : TimepointVar) : Valuation FN PN :=
  ⟨fun x => (μ.app x).inst θ.msg, fun t => if t = tp then θ.time ia else θ.time t⟩

/-- Source application only needs coverage at the actual node of the goal.
    This form also works with an induction hypothesis for earlier nodes. -/
theorem applySource_complete_at {U : Unifier} {T : Theory} {tbl : List Source} {a : SrcApp}
    {Γ : System} {Γs : List System} {dg : DGraph FN PN} {θ : Valuation FN PN}
    (hfr : EqFacts FN PN T.sig) (hU : U.Sound FN PN T.sig)
    (h : applySource U T tbl a Γ = some Γs) (hM : Model ND T Γ dg θ)
    (htbl : ∀ s ∈ tbl, ∀ n, AtNode θ a.node n → s.OKAt FN PN ND T n) :
    ∃ Γ' ∈ Γs, ∃ θ' : Valuation FN PN, Model ND T Γ' dg θ' ∧
      Γ'.iface.val (sigSyms T.sig) θ' = Γ.iface.val (sigSyms T.sig) θ := by
  unfold applySource at h
  split at h
  · cases h
  · rename_i s hs
    split at h
    · rename_i hc
      simp only [SrcApp.fits, decide_eq_true_eq] at hc
      obtain ⟨hgoal, hmatch, hμ, hlen⟩ := hc
      obtain ⟨⟨n, hn, hat⟩, hirrA, hfaΓ⟩ := goalIn_sound hM hfr hgoal
      -- the valuation of the source's goal
      let θg := matchVal θ a.μ s.tp a.node
      have hθg : θg.RespectsSorts T.sig := by
        intro z
        show InDomain T.sig z.sort ((a.μ.app z).inst θ.msg)
        unfold Subst.app
        split
        · rename_i b hb
          have hbz : b.1 = z := by simpa using List.find?_some hb
          rw [← hbz]
          exact sortOk_sound hfr hM.sorts _ _ (hμ b (List.mem_of_find?_eq_some hb)).2
        · simpa only [Term.inst_var, Term.inst_pub, Term.inst_app] using hM.sorts z
      -- the values of the goal's variables are subterms of the actual goal's instance
      have hnfg : ∀ x, IrreducibleMod T.sig.acEquations T.sig.rewriteRules (θg.msg x) := by
        intro z
        by_cases hz : z ∈ factVars s.fact
        · simp only [factVars, List.mem_flatMap] at hz
          obtain ⟨t, ht, hzt⟩ := hz
          have hta : t.substF a.μ.app ∈ a.fact.args := by
            rw [← hmatch]
            simp only [Semantics.Fact.substF, List.mem_map]
            exact ⟨t, ht, rfl⟩
          have := hirrA _ hta
          rw [Term.inst_comp] at this
          exact Term.irreducibleMod_inst_var t hzt this
        · show IrreducibleMod _ _ ((a.μ.app z).inst θ.msg)
          unfold Subst.app
          split
          · rename_i b hb
            have hbz : b.1 = z := by simpa using List.find?_some hb
            exact absurd (hbz ▸ (hμ b (List.mem_of_find?_eq_some hb)).1) hz
          · simpa only [Term.inst_var, Term.inst_pub, Term.inst_app] using hM.nf z
      -- the instance of the source's goal is the actual goal's
      have hinst : s.fact.instC (sigSyms T.sig) θg.msg = a.fact.instC (sigSyms T.sig) θ.msg := by
        rw [← hmatch]
        exact (Fact.instC_comp θ.msg a.μ.app s.fact).symm
      have htpg : θg.time s.tp = θ.time a.node := by
        show (if s.tp = s.tp then θ.time a.node else θ.time s.tp) = _
        simp
      have hng : AtNode θg s.tp n := by
        simp only [AtNode] at hn ⊢
        rw [htpg]; exact hn
      rw [← hinst] at hat
      obtain ⟨Δ, hΔ, θ', hL, hval⟩ :=
        htbl s (List.mem_of_getElem? hs) n hn dg θg hM.normal hM.built hM.admits hθg hnfg a.prem hng hat
      -- what the case's model gives: the goal's terms, its node, and for a premise goal the
      -- node whose conclusion `Δ.2` has the edge to the premise
      have hval' : (Δ.1.iface.val (sigSyms T.sig) θ').1 = (s.goal.val (sigSyms T.sig) θg).1 ∧
          ∃ l, (Δ.1.iface.val (sigSyms T.sig) θ').2 = (s.goal.val (sigSyms T.sig) θg).2 ++ l ∧
            (s.kind = .prem → ∃ k', ((k', Δ.2), (n, a.prem)) ∈ dg.edges ∧
              l = [((k' + 1 : Nat) : Rat)]) := by
        revert hval
        cases s.kind with
        | prem =>
          rintro ⟨k', he, hx⟩
          rw [hx]
          exact ⟨rfl, _, rfl, fun _ => ⟨k', he, rfl⟩⟩
        | act =>
          intro hx
          rw [hx]
          exact ⟨rfl, [], (List.append_nil _).symm, fun h => nomatch h⟩
      obtain ⟨hvalM0, l, hvalT0, hedge⟩ := hval'
      -- the case
      obtain ⟨r, hr⟩ := mem_zip_of_mem hΔ hlen
      obtain ⟨l', hcase, hsub⟩ := mapM_flatten_mem h hr
      unfold applyCase applyCaseWith at hcase
      split at hcase
      · rename_i Δ' hren
        split at hcase
        · rename_i hok
          obtain ⟨hdisj, hshared, hia⟩ := hok
          simp only [Std.HashSet.mem_ofList, List.contains_iff_mem] at hdisj hshared
          obtain ⟨Δ1, hΔ1, θ1, hM1, hι1⟩ :=
            renameStep_complete (FN := FN) (PN := PN) (T := T) hren dg θ' hL
          simp only [List.mem_singleton] at hΔ1
          subst hΔ1
          have hvalM : Δ1.iface.tms.map (fun t => cn (sigSyms T.sig) (t.inst θ1.msg)) =
              s.fact.args.map (fun t => cn (sigSyms T.sig) (t.inst θg.msg)) :=
            (congrArg Prod.fst hι1).trans hvalM0
          have hvalT : Δ1.iface.tps.map θ1.time = θ.time a.node :: l := by
            refine (congrArg Prod.snd hι1).trans (hvalT0.trans ?_)
            simp only [Iface.val, Source.goal, List.map_cons, List.map_nil, List.cons_append,
              List.nil_append]
            rw [htpg]
          obtain ⟨rest, htps⟩ : ∃ rest, Δ1.iface.tps = a.node :: rest := by
            cases hq : Δ1.iface.tps with
            | nil => rw [hq] at hia; cases hia
            | cons t rest => rw [hq] at hia; cases hia; exact ⟨rest, rfl⟩
          have hia1 : θ1.time a.node = θ.time a.node := by
            rw [htps, List.map_cons] at hvalT
            exact (List.cons.inj hvalT).1
          have hiaΔ : a.node ∈ Δ1.varsT := System.mem_varsT_iface (by rw [htps]; exact .head _)
          obtain ⟨θ2, hJ, hΓM, hΓT, hΔM, hΔT⟩ := Model.union hM hM1 r.off hdisj (fun t ht hΓ => by
            rw [hshared t ht hΓ]; exact hia1)
          -- the edge of a premise goal
          have hJ' : Model ND T ((Γ.union Δ1 r.off).srcEdge s.kind Δ1.iface.tps Δ.2 a.node a.prem) dg θ2 := by
            cases hk : s.kind with
            | act => exact hJ
            | prem =>
              obtain ⟨k', he, rfl⟩ := hedge hk
              rw [htps, List.map_cons] at hvalT
              obtain ⟨-, hrest⟩ := List.cons.inj hvalT
              obtain ⟨jn, rfl⟩ : ∃ jn, rest = [jn] := by
                cases rest with
                | nil => cases hrest
                | cons jn rest' =>
                  cases rest' with
                  | nil => exact ⟨jn, rfl⟩
                  | cons _ _ => simp at hrest
              have hjt : θ1.time jn = ((k' + 1 : Nat) : Rat) := by simpa using hrest
              rw [htps]
              refine { hJ with holds := { hJ.holds with edges := fun e he' => ?_ } }
              rcases List.mem_append.1 he' with he' | he'
              · exact hJ.holds.edges e he'
              · rw [List.mem_singleton.1 he']
                refine ⟨k', n, ?_, ?_, he⟩
                · show θ2.time jn = _
                  rw [hΔT jn (System.mem_varsT_iface (by rw [htps]; simp)), hjt]
                · show θ2.time a.node = _
                  rw [hΔT _ hiaΔ, hia1]; exact hn
          -- the case's goal and the actual goal have the same instance
          have heq : (caseFact a.fact Δ1).instC (sigSyms T.sig) θ2.msg =
              a.fact.instC (sigSyms T.sig) θ2.msg := by
            rw [Fact.instC_congr_vars a.fact (fun x hx => hΓM x (hfaΓ x hx)), ← hinst]
            have hname : a.fact.name = s.fact.name ∧ a.fact.persistent = s.fact.persistent := by
              rw [← hmatch]; exact ⟨rfl, rfl⟩
            simp only [caseFact, Semantics.Fact.instC, Semantics.Fact.mk.injEq]
            refine ⟨hname.1, hname.2, ?_⟩
            rw [← hvalM]
            refine List.map_congr_left (fun t ht => ?_)
            rw [Term.inst_congr_vars t (fun x hx =>
              hΔM x (System.mem_varsM_iface (List.mem_flatMap.2 ⟨t, ht, hx⟩)))]
          rw [knownFormula_eq, unifyJoined Γ Δ1 _ (by unfold System.srcEdge; split <;> rfl)] at hcase
          obtain ⟨Γ', hres, θ'', hM'', -, hι⟩ := unifyIn_sound hJ' hU heq hcase
          refine ⟨Γ', hsub Γ' hres, θ'', hM'', hι.trans ?_⟩
          have hif : ((Γ.union Δ1 r.off).srcEdge s.kind Δ1.iface.tps Δ.2 a.node a.prem).iface =
              Γ.iface := by
            unfold System.srcEdge; split <;> rfl
          rw [hif]
          exact System.iface_val_congr (Γ := Γ) hΓM hΓT
        · cases hcase
      · cases hcase
    · cases h

/-- Applying a table of certified sources preserves a model and the value of its interface. -/
theorem applySource_complete {U : Unifier} {T : Theory} {tbl : List Source} {a : SrcApp}
    {Γ : System} {Γs : List System}
    (hfr : EqFacts FN PN T.sig) (hU : U.Sound FN PN T.sig)
    (htbl : ∀ s ∈ tbl, s.OK FN PN ND T)
    (h : applySource U T tbl a Γ = some Γs) : Complete FN PN ND T Γ Γs :=
  fun _ _ hM => applySource_complete_at hfr hU h hM fun s hs n _ => htbl s hs n

end Tamarin.Cert
