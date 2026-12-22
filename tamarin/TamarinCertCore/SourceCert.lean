/-
  Certificates with sources.

  A certificate with sources has, before the tree of the lemma, the certificate of each
  source that the tree or a later source applies (`Step.source`, `Cert/Source.lean`): the
  goal and a tree of steps with open leaves, whose systems are the source's cases.

  * `SrcCert`, `SrcCert.roots`: the derivation of a source starts from the formulas `extra`
    (valid formulas: restrictions, lemmas proven before) and the goal: for an action goal
    the action atom, for a premise goal the cases of the goal itself (`premCases`), since a
    system has a premise only as part of a node. A premise goal is for any premise of its
    node with the fact: the cases have the new node before the goal's and as the last node
    of their interface, and the application adds the edge (`Cert/Source.lean`).
  * `Source.refine_ok`: optional induction on the node index. A case that
    requires a strictly earlier instance of the same goal can be removed
    when all its applications of the retained cases lead to contradictions.
  * `buildTable`, `buildTable_ok`: the sources of the certificates, each derived with the
    table of those before it; every source of the table is certified (`Source.OK`).
  * `checkS`, `noCounterexampleMod_of_certS`, `holds_of_certS`: the checker and the
    certificate theorem, for a theory with rewrite rules and axioms of AC and commutative
    symbols: an all-traces lemma holds if the checker accepts a certificate for its
    negation, under the hypotheses that the unifier is sound (`Unifier.Sound`), the facts
    about the equational theory (`EqFacts`, `Cert/System.lean`), the normal-form hypothesis
    modulo the axioms (`NormalFormHypMod`, `Cert/DGraph.lean`), and that the further
    formulas of the initial systems are valid. A certificate that applies no source has
    the empty list of sources.
  * `noCounterexample_of_certS`: the instance without AC and commutative symbols, with
    syntactic unification (`synUnifier`): what a reused lemma provides (`validExtra_valid`,
    `Cert/Reuse.lean`).
-/
import TamarinCertCore.Reuse

namespace Tamarin.Cert

open Tamarin.Semantics

set_option linter.unusedSimpArgs false

/-- Eliminate one open source case by applying the retained cases to a
    strictly earlier instance of the same goal. Each resulting system
    needs a closed proof, with no further source applications. -/
structure SourceCut where
  index : Nat
  app : SrcApp
  closed : List Cert

/-- The first timepoint of the case interface is the original goal.
    Only the induction hypothesis is available in the singleton table. -/
def SourceCut.check (U : Unifier) (T : Theory) (C : Tabs) (raw kept : Source) (c : SourceCut) : Bool :=
  match raw.cases[c.index]? with
  | none => false
  | some (Γ, _) =>
    match Γ.iface.tps.head?, applySource U T [kept] c.app Γ with
    | some i, some Δs =>
      (Γ.after c.app.node).contains i &&
        checkAll (Step.applyU U T C []) (fun e _ => nomatch e) c.closed Δs
    | _, _ => false

/-- The proposed cases of the induction hypothesis. -/
def Source.retain (s : Source) (cuts : List SourceCut) : Source :=
  { s with cases := (s.cases.zipIdx.filter fun p => !cuts.any (·.index == p.2)).map Prod.fst }

/-- Check all exclusions against the same set of retained cases. -/
def Source.refine (U : Unifier) (T : Theory) (C : Tabs) (cuts : List SourceCut) (s : Source) :
    Option Source :=
  if cuts.isEmpty then some s else
    let kept := s.retain cuts
    if cuts.all (SourceCut.check U T C s kept) then some kept else none

/-- The certificate of a source: the goal and its derivation. -/
structure SrcCert where
  kind : GKind
  fact : Semantics.Fact TheoryTerm
  tp : TimepointVar
  /-- The cases of the goal: for a premise goal those of `premCases`, for an action goal
      those of `actionCases`. -/
  cases : List RuleCase := []
  /-- One tree with open leaves for each system that the derivation starts from
      (`SrcCert.roots`). -/
  trees : List (CertTree Step Unit)
  /-- Optional induction on the goal node, after replaying the ordinary trees. -/
  cuts : List SourceCut := []

/-- The interface of the goal: its terms and its node variable. -/
def SrcCert.goal (d : SrcCert) : Iface := ⟨d.fact.args, [d.tp]⟩

/-- The systems that the derivation of a source starts from, with the goal as interface: for
    an action goal the cases of the action of a new node (`actionCases`) in the system of the
    action atom and the formulas `extra` (a graph whose node has the goal's instance as an
    action has the node's rule instance: the values of the goal's terms are normal forms
    there, which the action atom alone does not say); for a premise goal the cases of the goal
    at any premise of its node (`premCases` with `none`) in the system of `extra`, each with
    the conclusion that the premise takes. `C` is the theory's tables (`Tabs.of ND T`). -/
def SrcCert.roots (U : Unifier) (T : Theory) (C : Tabs) (extra : List GF) (d : SrcCert) :
    Option (List (System × Nat)) :=
  match d.kind with
  | .prem => premCases U T C.rs { formulas := extra, iface := d.goal } d.tp none d.fact d.cases
  | .act => (actionCases U T C.rs d.fact d.tp d.cases
      { formulas := .ato (.action d.fact d.tp) :: extra, iface := d.goal }).map (·.map (·, 0))

/-- The open leaves of the trees on systems with a number each (`leavesAll`), each leaf with
    the number of its tree's system. -/
def leavesTag (apply : Step → System → Option (List System)) :
    List (CertTree Step Unit) → List (System × Nat) → Option (List (System × Nat))
  | [], [] => some []
  | t :: ts, (Γ, c) :: Γs =>
    match leavesWith apply t Γ, leavesTag apply ts Γs with
    | some a, some b => some (a.map (·, c) ++ b)
    | _, _ => none
  | _, _ => none

/-- The source of a certificate: its cases are the open leaves of the trees, with the
    sources `tbl` for the steps that apply one, each with the conclusion of its root. `C` is
    the theory's tables (`Tabs.of ND T`). -/
def SrcCert.source (U : Unifier) (T : Theory) (C : Tabs) (extra : List GF) (tbl : List Source)
    (d : SrcCert) : Option Source :=
  (d.roots U T C extra).bind fun Γs =>
    (leavesTag (Step.applyU U T C tbl) d.trees Γs).bind fun ls =>
      Source.refine U T C d.cuts ⟨d.kind, d.fact, d.tp, ls⟩

/-- The table of the sources of a list of certificates, after the sources `tbl`: each is
    derived with the table of those before it. -/
def buildTable (U : Unifier) (T : Theory) (C : Tabs) (extra : List GF) :
    List SrcCert → List Source → Option (List Source)
  | [], tbl => some tbl
  | d :: ds, tbl =>
    match d.source U T C extra tbl with
    | some s => buildTable U T C extra ds (tbl ++ [s])
    | none => none

/-- Check a certificate with sources for a system: the table of the sources is built from
    their certificates over the formulas `sextra`, then the steps of the tree are applied.
    The theory's tables, for the attacker's deduction `ND`, are computed once, for all steps.
    Omitting `ND` means `NDSpec.std`. -/
def checkS (U : Unifier) (T : Theory) (sextra : List GF) (srcs : List SrcCert) (t : Cert)
    (Γ : System) (ND : NDSpec := .std) : Bool :=
  let C := Tabs.of ND T
  rulesDeclared ND T &&
  match buildTable U T C sextra srcs [] with
  | some tbl => checkWith (Step.applyU U T C tbl) (fun c _ => nomatch c) t Γ
  | none => false

variable {FN PN : Type} [PubConst PN] {ND : NDSpec}

/-- A system of formulas that a valuation satisfies, with any interface, has the model. -/
theorem Model.ofFormulas {T : Theory} {dg : DGraph FN PN} {θ : Valuation FN PN}
    (hdg : dg.NormalMod ND T) (hbuilt : dg.Built T.sig) (hadm : T.Admits (dg.trace T.sig.equations))
    (hθ : θ.RespectsSorts T.sig)
    (hnf : ∀ x, IrreducibleMod T.sig.acEquations T.sig.rewriteRules (θ.msg x)) {gs : List GF}
    (hgs : ∀ g ∈ gs, Sat T.sig (dg.trace T.sig.equations) θ g.toFormula) (ι : Iface) :
    Model ND T { formulas := gs, iface := ι } dg θ :=
  ⟨hdg, hbuilt, hadm, hθ, hnf,
    { nodes := fun _ h => (nomatch h), edges := fun _ h => (nomatch h),
      chains := fun _ h => (nomatch h), less := fun _ h => (nomatch h), formulas := hgs,
      disjs := fun _ h => (nomatch h) }⟩

/-- **The systems that a derivation starts from are complete for the goal**: in a graph
    whose node at `tp` has the goal's instance (as premise `v`, or as an action), one of
    them has a model that gives its interface the values of the goal's terms and node
    variable, for a premise goal with the node whose conclusion has the edge to the premise
    (`GKind.Val`). -/
theorem SrcCert.roots_ok {U : Unifier} {T : Theory} {extra : List GF}
    (hfr : EqFacts FN PN T.sig) (hU : U.Sound FN PN T.sig)
    (hextra : ∀ e ∈ extra, ValidMod FN PN T e ND) {d : SrcCert} {Γs : List (System × Nat)}
    (h : d.roots U T (Tabs.of ND T) extra = some Γs) (dg : DGraph FN PN) (θ : Valuation FN PN)
    (hdg : dg.NormalMod ND T) (hbuilt : dg.Built T.sig) (hadm : T.Admits (dg.trace T.sig.equations))
    (hθ : θ.RespectsSorts T.sig)
    (hnf : ∀ x, IrreducibleMod T.sig.acEquations T.sig.rewriteRules (θ.msg x))
    {n v : Nat} (hn : AtNode θ d.tp n) (hat : d.kind.At dg n v (d.fact.instC (sigSyms T.sig) θ.msg)) :
    ∃ p ∈ Γs, ∃ θ' : Valuation FN PN, Model ND T p.1 dg θ' ∧
      d.kind.Val dg n v p.2 (d.goal.val (sigSyms T.sig) θ) (p.1.iface.val (sigSyms T.sig) θ') := by
  have hsat : ∀ e ∈ extra, Sat T.sig (dg.trace T.sig.equations) θ e.toFormula :=
    fun e he => hextra e he dg hdg hadm θ hθ
  unfold SrcCert.roots at h
  split at h
  · rename_i hk
    rw [hk] at hat ⊢
    obtain ⟨k', u, he, p, hp, hpu, θ', hM', hv⟩ := premCases_complete hfr hU
      (Model.ofFormulas hdg hbuilt hadm hθ hnf hsat d.goal)
      (System.mem_varsT_iface (by simp [SrcCert.goal])) (w := v) (v := none) (fun _ h => nomatch h)
      (fun x hx => System.mem_varsM_iface (by simpa [SrcCert.goal, factVars] using hx)) hn hat h
    exact ⟨p, hp, θ', hM', k', hpu ▸ he, hv⟩
  · rename_i hk
    rw [hk] at hat ⊢
    obtain ⟨g, hg, hact⟩ := hat
    simp only [Option.map_eq_some_iff] at h
    obtain ⟨Δs, hΔs, rfl⟩ := h
    have hM := Model.ofFormulas (ND := ND) hdg hbuilt hadm hθ hnf (gs := .ato (.action d.fact d.tp) :: extra)
      (fun e he => by
        rcases List.mem_cons.1 he with rfl | he
        · simpa only [GF.toFormula, GAtom.toFormula] using sat_action_of_node hn hg hact
        · exact hsat e he) d.goal
    -- the node at `tp` is an instance of a rule with an action that is the goal's instance
    obtain ⟨r, hr, ρ, hρ, hgr⟩ := hdg.inst g (List.mem_of_getElem? hg)
    obtain ⟨ri, hri⟩ := mem_dgRules_index hr
    have hact' := hact
    rw [hgr] at hact'
    simp only [NRule.instC, List.mem_map] at hact'
    obtain ⟨a, ha, haeq⟩ := hact'
    obtain ⟨ai, hai⟩ := index_of_mem ha
    have hfa : ∀ x ∈ factVars d.fact,
        x ∈ System.varsM ({ formulas := .ato (.action d.fact d.tp) :: extra, iface := d.goal } : System) :=
      fun x hx =>
      System.mem_varsM_formula (List.mem_cons_self ..)
        (by simp only [GF.toFormula, GAtom.toFormula, Formula.freeM]; exact hx)
    obtain ⟨Γ', hΓ', θ', hM', hv⟩ :=
      actionCases_complete hfr hU rfl hΔs hM hfa hn hg hri hρ hgr hai haeq
    exact ⟨(Γ', 0), List.mem_map_of_mem hΓ', θ', hM', show _ = _ from hv⟩

/-- **The tagged open leaves of trees of complete steps** are complete for the systems they
    start from, each with the number of its system. -/
theorem leavesTag_complete {T : Theory} {apply : Step → System → Option (List System)}
    (happly : ∀ s Γ Γs, apply s Γ = some Γs → Complete FN PN ND T Γ Γs) :
    ∀ (ts : List (CertTree Step Unit)) (Γs Ls : List (System × Nat)),
      leavesTag apply ts Γs = some Ls → ∀ p ∈ Γs, ∀ (dg : DGraph FN PN) (θ : Valuation FN PN),
        Model ND T p.1 dg θ → ∃ q ∈ Ls, q.2 = p.2 ∧ ∃ θ' : Valuation FN PN, Model ND T q.1 dg θ' ∧
          q.1.iface.val (sigSyms T.sig) θ' = p.1.iface.val (sigSyms T.sig) θ
  | [], [], _, _ => by intro p h; cases h
  | t :: ts, (Γ, c) :: Γs, Ls, h => by
    simp only [leavesTag] at h
    split at h
    · rename_i a b ha hb
      simp only [Option.some.injEq] at h
      subst h
      intro p hp dg θ hM
      rcases List.mem_cons.1 hp with rfl | hp
      · obtain ⟨Δ, hΔ, θ', hM', hv⟩ := leavesWith_complete apply happly t _ a ha dg θ hM
        exact ⟨(Δ, c), List.mem_append_left _ (List.mem_map_of_mem hΔ), rfl, θ', hM', hv⟩
      · obtain ⟨q, hq, r⟩ := leavesTag_complete happly ts Γs b hb p hp dg θ hM
        exact ⟨q, List.mem_append_right _ hq, r⟩
    · cases h
  | [], _ :: _, _, h => by simp [leavesTag] at h
  | _ :: _, [], _, h => by simp [leavesTag] at h

/-- A case preserves the timepoint of the goal, even for a premise case
    whose interface also names the supplying node. -/
private theorem goalAt {s : Source} {dg : DGraph FN PN} {θ θ' : Valuation FN PN}
    {n v k : Nat} {Γ : System} {i : TimepointVar} {syms : ACSyms}
    (hn : AtNode θ s.tp n) (hi : Γ.iface.tps.head? = some i)
    (hv : s.kind.Val dg n v k (s.goal.val syms θ) (Γ.iface.val syms θ')) :
    AtNode θ' i n := by
  have ht : ∃ rest, Γ.iface.tps.map θ'.time = θ.time s.tp :: rest := by
    unfold GKind.Val at hv
    split at hv
    · obtain ⟨r, _, hr⟩ := hv
      exact ⟨[↑(r+1)], congrArg Prod.snd hr⟩
    · exact ⟨[], congrArg Prod.snd hv⟩
  obtain ⟨rest, hr⟩ := ht
  cases he : Γ.iface.tps with
  | nil => simp [he] at hi
  | cons j js =>
    simp only [he, List.head?_cons, Option.some.injEq] at hi
    rw [he, List.map_cons] at hr
    subst j
    exact (List.cons.inj hr).1.trans hn

/-- **Induction on the actual node index.** A model in an omitted case
    yields a strictly earlier instance. The retained cases cover that
    instance by induction, but the checked subtrees exclude them all. -/
theorem Source.refine_ok {U : Unifier} {T : Theory} {raw kept : Source} {cuts : List SourceCut}
    (hfr : EqFacts FN PN T.sig) (hU : U.Sound FN PN T.sig)
    (h : Source.refine U T (Tabs.of ND T) cuts raw = some kept)
    (hraw : raw.OK FN PN ND T) : kept.OK FN PN ND T := by
  unfold Source.refine at h
  by_cases hnil : cuts.isEmpty = true
  · simp [hnil] at h
    exact h ▸ hraw
  rw [ite_eq_right hnil] at h
  dsimp only at h
  split at h
  case isFalse => cases h
  rename_i hc
  rw [List.all_eq_true] at hc
  cases h
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro dg θ hdg hb ha hs hf v hn hat
    obtain ⟨⟨Γ, j⟩, hp, θ', hm, hv⟩ := hraw n dg θ hdg hb ha hs hf v hn hat
    obtain ⟨k, hk⟩ := List.getElem?_of_mem hp
    by_cases removed : ∃ c ∈ cuts, c.index = k
    · obtain ⟨c, hmem, rfl⟩ := removed
      have hcheck := hc c hmem
      simp only [SourceCut.check, hk] at hcheck
      split at hcheck
      · rename_i i Δs hi happ
        obtain ⟨hlt, hclosed⟩ := Bool.and_eq_true_iff.1 hcheck
        have hi' := goalAt (s := raw) hn hi hv
        have hrec : ∀ s ∈ [raw.retain cuts], ∀ m, AtNode θ' c.app.node m → s.OKAt FN PN ND T m := by
          intro s hmem m hm'
          rw [List.mem_singleton.1 hmem]
          exact ih m (lt_of_atNode hm' hi' (after_sound hm (List.contains_iff_mem.1 hlt)))
        obtain ⟨Δ, hΔ, ρ, hmodel, _⟩ := applySource_complete_at hfr hU happ hm hrec
        exact absurd hmodel (checkAll_sound (C := Empty) _ (fun e _ => nomatch e)
          (Step.complete (tbl := []) hfr hU (fun _ h => nomatch h))
          (fun e _ => nomatch e) _ _ hclosed Δ hΔ dg ρ)
      · cases hcheck
    · refine ⟨(Γ,j), ?_, θ', hm, hv⟩
      apply List.mem_map.2
      exact ⟨((Γ,j),k), List.mem_filter.2 ⟨List.mk_mem_zipIdx_iff_getElem?.2 hk,
        by simpa using removed⟩, rfl⟩

/-- **The source of a certificate is certified**, if the sources of the table are and the
    formulas are valid. -/
theorem SrcCert.source_ok {U : Unifier} {T : Theory} {extra : List GF} {tbl : List Source}
    (hfr : EqFacts FN PN T.sig) (hU : U.Sound FN PN T.sig)
    (hextra : ∀ e ∈ extra, ValidMod FN PN T e ND) (htbl : ∀ s ∈ tbl, s.OK FN PN ND T)
    {d : SrcCert} {s : Source} (h : d.source U T (Tabs.of ND T) extra tbl = some s) : s.OK FN PN ND T := by
  simp only [SrcCert.source, Option.bind_eq_some_iff] at h
  obtain ⟨Γs, hroots, ls, hls, hrefine⟩ := h
  apply Source.refine_ok hfr hU hrefine
  intro n dg θ hdg hbuilt hadm hθ hnf v hn hat
  obtain ⟨p, hp, θ', hM', hv⟩ := d.roots_ok hfr hU hextra hroots dg θ hdg hbuilt hadm hθ hnf hn hat
  obtain ⟨q, hq, hqc, θ'', hM'', hv'⟩ :=
    leavesTag_complete (Step.complete hfr hU htbl) d.trees Γs ls hls p hp dg θ' hM'
  refine ⟨q, hq, θ'', hM'', ?_⟩
  show d.kind.Val dg n v q.2 (d.goal.val (sigSyms T.sig) θ) (q.1.iface.val (sigSyms T.sig) θ'')
  rw [hqc, hv']
  exact hv

/-- **Every source of a built table is certified.** -/
theorem buildTable_ok {U : Unifier} {T : Theory} {extra : List GF}
    (hfr : EqFacts FN PN T.sig) (hU : U.Sound FN PN T.sig)
    (hextra : ∀ e ∈ extra, ValidMod FN PN T e ND) :
    ∀ (ds : List SrcCert) (tbl tbl' : List Source), (∀ s ∈ tbl, s.OK FN PN ND T) →
      buildTable U T (Tabs.of ND T) extra ds tbl = some tbl' → ∀ s ∈ tbl', s.OK FN PN ND T
  | [], tbl, tbl', htbl, h => by
    simp only [buildTable, Option.some.injEq] at h
    exact h ▸ htbl
  | d :: ds, tbl, tbl', htbl, h => by
    simp only [buildTable] at h
    split at h
    · rename_i s hs
      refine buildTable_ok hfr hU hextra ds _ tbl' (fun s' hs' => ?_) h
      rcases List.mem_append.1 hs' with h1 | h1
      · exact htbl s' h1
      · rw [List.mem_singleton.1 h1]
        exact d.source_ok hfr hU hextra htbl hs
    · cases h

/-- **A checked certificate with sources, from an initial system with valid formulas**,
    shows that no admitted normal dependency graph modulo the axioms violates the lemma.
    `sextra` are the valid formulas of the sources' derivations, `extra` those of the
    lemma's. -/
theorem noCounterexampleMod_of_certS {U : Unifier} {T : Theory} {φ : Formula} {n : Nat} {g : GF}
    {sextra extra : List GF}
    (hfr : EqFacts FN PN T.sig) (hU : U.Sound FN PN T.sig)
    (hconv : convert n true φ = some g) (hsextra : ∀ e ∈ sextra, ValidMod FN PN T e ND)
    (hextra : ∀ e ∈ extra, ValidMod FN PN T e ND) (srcs : List SrcCert) (t : Cert)
    (hcheck : checkS U T sextra srcs t (.ofGFs (g :: extra)) ND = true) :
    NoCounterexampleMod FN PN T (.not φ) ND := by
  simp only [checkS, Bool.and_eq_true] at hcheck
  obtain ⟨hd, hc⟩ := hcheck
  split at hc
  · rename_i tbl htbl
    have hok := buildTable_ok hfr hU hsextra srcs [] tbl (fun _ h => nomatch h) htbl
    apply noCounterexampleMod_of_noModel_ofGFs hfr hd _ hextra
      (checkWith_sound (Step.applyU U T (Tabs.of ND T) tbl) _ (Step.complete hfr hU hok) (fun c => nomatch c) t _ hc)
    intro tr θ hsat
    have := convert_sat (sig := T.sig) tr n true φ g hconv θ
    simp only [↓reduceIte] at this
    exact this.2 (by simpa [Sat] using hsat)
  · cases hc

/-- **The certificate theorem with sources**, for a theory with rewrite rules and axioms of
    AC and commutative symbols, with restrictions and reused lemmas: an all-traces lemma
    holds if the checker accepts the certificates of the sources and, with their table, a
    certificate for the lemma's negation, for any deduction `ND` of the attacker (`NDSpec`,
    `Cert/DGraph.lean`: its rules and normal-form conditions). The hypotheses: the
    normal-form hypothesis modulo the axioms for `ND`, the facts about the equational theory,
    a sound unifier, and that the formulas of the sources' derivations and of the lemma's
    initial system are valid. Omitting `ND` in a statement of it gives the standard fragment,
    `NDSpec.std`. -/
theorem holds_of_certS {ND : NDSpec} {U : Unifier} {T : Theory} {V : List Semantics.Rule}
    {L : Lemma} {n : Nat} {g : GF} {sextra extra : List GF}
    (hL : L.traceQuantifier = .allTraces) (hNF : NormalFormHypMod FN PN T V (.not L.formula) ND)
    (hfr : EqFacts FN PN T.sig) (hU : U.Sound FN PN T.sig)
    (hconv : convert n true L.formula = some g)
    (hsextra : ∀ e ∈ sextra, ValidMod FN PN (T.withRules V) e ND)
    (hextra : ∀ e ∈ extra, ValidMod FN PN (T.withRules V) e ND)
    (srcs : List SrcCert) (t : Cert)
    (hcheck : checkS U (T.withRules V) sextra srcs t (.ofGFs (g :: extra)) ND = true) :
    Holds FN PN T L :=
  holds_of_no_counterexample_mod hL hNF
    (noCounterexampleMod_of_certS (T := T.withRules V) hfr hU hconv hsextra hextra srcs t hcheck)

/-! ## Without AC and commutative symbols -/

variable [DecidableEq FN] [DecidableEq PN]

/-- **A checked certificate with sources, without AC and commutative symbols**, shows that
    no admitted normal dependency graph violates the lemma: the instance of
    `noCounterexampleMod_of_certS` with syntactic unification, for the signatures of
    `sigCertOk` with confluent equations and injective public constants.
    Uses the default deduction rules (`NDSpec.std`). -/
theorem noCounterexample_of_certS {T : Theory} {φ : Formula} {n : Nat} {g : GF}
    {sextra extra : List GF}
    (hfr : SigCert T.sig)
    (hconf : Confluent FN PN T.sig.equations) (hci : ConstInj PN)
    (hconv : convert n true φ = some g) (hsextra : ∀ e ∈ sextra, Valid FN PN T e)
    (hextra : ∀ e ∈ extra, Valid FN PN T e) (srcs : List SrcCert) (t : Cert)
    (hcheck : checkS synUnifier T sextra srcs t (.ofGFs (g :: extra)) = true) :
    NoCounterexample FN PN T (.not φ) :=
  (noCounterexampleMod_of_certS (EqFacts.of_sigCert hfr hconf) (synUnifier_sound hfr.noAxioms hci)
    hconv (fun e he => (hsextra e he).toMod hfr.noAxioms)
    (fun e he => (hextra e he).toMod hfr.noAxioms) srcs t hcheck).toSyn hfr.noAxioms

end Tamarin.Cert
