/-
  The steps that add nodes, solve equations and detect cycles, with their completeness.

  * `actionStep`: an action goal `fa @ i` for a new node `i` splits into one case per rule
    and action that unify with `fa` (Tamarin's `solveAction` with `labelNodeId`);
  * `actionAtStep`: an action goal at an existing node splits into one case per action of
    the node;
  * `premiseStep`: a premise goal `(i, v)` splits into one case per rule and conclusion that
    unify with the premise, with a new node and an edge (Tamarin's `solvePremise`, and, for
    `In` and `Fr` premises, the cases of `exploitPrems`);
  * `kuPremiseStep`: a `KU` premise of node `i` gives an action `KU(m) @ vk` with `vk < i`
    (`exploitPrems`), as every rule with a `KU` conclusion has the same `KU` action;
  * `eqStep`: an equation is solved by unification;
  * `cyclicStep`: a node variable after itself leaves no case (Tamarin's contradiction
    "cyclic").

  A case split lists the cases that the certificate follows, each with the rule's index in
  `dgRules ND T`, the index of the action or conclusion, the names for the new node and the
  rule's variables. Every other rule and action or conclusion must fail to unify, which the
  checker tests with names of its own (`†k`).

  Unification is the checker's unifier (`Unifier`, `Cert/AC/Unify.lean`), which answers with
  a list of unifiers: a case is dead if the list is empty (`isDead`), and a case that the
  certificate follows gives one system for each unifier (`liveSys`), in the order of the
  answer. Syntactic unification gives at most one.
-/
import TamarinCertCore.NodeSem

namespace Tamarin.Cert

open Tamarin.Semantics

set_option linter.unusedSimpArgs false

/-- Equality of rules is decidable: a case of a step covers every candidate with the same
    rule (a signature may give an attacker rule twice, as when a theory states the pairing
    equations that it also has built in). -/
instance : DecidableEq NRule := fun a b =>
  decidable_of_iff (a.ref = b.ref ∧ a.rule.name = b.rule.name ∧ a.rule.premises = b.rule.premises ∧
      a.rule.actions = b.rule.actions ∧ a.rule.conclusions = b.rule.conclusions) (by
    obtain ⟨ra, ⟨na, pa, aa, ca⟩⟩ := a
    obtain ⟨rb, ⟨nb, pb, ab, cb⟩⟩ := b
    simp)

instance : Repr NRule := ⟨fun r n => reprPrec (r.ref, r.rule.premises, r.rule.actions, r.rule.conclusions) n⟩

/-- A case of a split over rules, as the certificate gives it. -/
structure RuleCase where
  /-- The rule, by its index in `dgRules ND T`. -/
  rule : Nat
  /-- The action or conclusion, by its index. -/
  idx : Nat
  /-- The node variable of a new node (premise goals). -/
  node : TimepointVar := ⟨""⟩
  /-- Names for the rule's variables. -/
  ren : List (Var × Var)
  /-- A pattern for several rules at once (Tamarin's node for a rule with several variants):
      a rule and, for each rule of `dgRules ND T` that the case stands for, by index, the
      substitution that gives it from the pattern (`memberOk`). The node is an instance of the
      pattern, and the substitutions are the alternatives of a pending disjunction. -/
  abs : Option (NRule × List (Nat × Subst)) := none
  /-- The number of that disjunction. -/
  disj : Nat := 0
  deriving Repr

/-- The rules of `dgRules ND T` that a case stands for, by index. -/
def RuleCase.members (d : RuleCase) : List Nat :=
  match d.abs with
  | none => [d.rule]
  | some (_, ms) => ms.map (·.1)

/-- A case covers a candidate: the same action or conclusion, of a rule equal to one of the
    case's rules. `rs` is `dgRules ND T`, given by the step, which computes it once. -/
def RuleCase.covers (rs : Array NRule) (d : RuleCase) (c : Nat × Nat) : Prop :=
  d.idx = c.2 ∧ ∃ m ∈ d.members, rs[m]? = rs[c.1]?

instance (rs : Array NRule) (d : RuleCase) (c : Nat × Nat) : Decidable (d.covers rs c) := by
  unfold RuleCase.covers; infer_instance

/-- The rule with index `m.1` (in `rs`, which is `dgRules ND T`, given by the step) is the
    pattern `a` under the substitution `m.2`, whose bindings keep sorts.
    Facts compare position by position modulo the signature's axioms,
    since the order of a pairing's operands may vary by instance. -/
def memberOk (T : @& Theory) (rs : List NRule) (a : NRule) (m : Nat × Subst) : Bool :=
  match rs[m.1]? with
  | some v => decide (v.ref = a.ref) &&
      Facts.eqv (sigSyms T.sig) v.rule.premises (a.rule.premises.map (·.substF m.2.app)) &&
      Facts.eqv (sigSyms T.sig) v.rule.actions (a.rule.actions.map (·.substF m.2.app)) &&
      Facts.eqv (sigSyms T.sig) v.rule.conclusions (a.rule.conclusions.map (·.substF m.2.app)) &&
      m.2.all (fun b => sortOk T.sig b.1.sort b.2)
  | none => false

/-- The alternative of a member of a pattern: the node's name of each variable of the pattern
    with the member's term for it. -/
def altOfMember (a : NRule) (ren : List (Var × Var)) (τ : Subst) : Alt :=
  a.vars.eraseDups.map (fun z => (renM ren z, τ.app z))

/-- The rule of a case's node, and the disjunction that comes with it (`rs` is `dgRules ND T`,
    given by the step). -/
def RuleCase.pat (T : Theory) (rs : List NRule) (d : RuleCase) : Option (NRule × List Disj) :=
  match d.abs with
  | none => (rs[d.rule]?).map (fun r => (r, []))
  | some (a, ms) =>
    if ms.all (memberOk T rs a) = true then
      some (a, [⟨d.disj, ms.map (fun m => altOfMember a d.ren m.2)⟩])
    else none

def System.addDisjs (Γ : System) (D : List Disj) : System := { Γ with disjs := D ++ Γ.disjs }

/-- A case without a system: the facts cannot be equal. -/
def isDead : Option (List System) → Bool
  | some [] => true
  | _ => false

/-- The systems of a case that has some. -/
def liveSys {α : Type} : Option (List α) → Option (List α)
  | some (Γ :: Γs) => some (Γ :: Γs)
  | _ => none

/-- The checker's own names for the variables of a rule, for the cases it discards: `†k`
    (Tamarin's names never contain `†`). -/
def autoRen (r : NRule) : List (Var × Var) :=
  r.vars.eraseDups.zipIdx.map (fun p => (p.1, ⟨"†" ++ toString p.2, p.1.sort⟩))

theorem mapM_some_mem {α β : Type} {f : α → Option β} :
    ∀ {l : List α} {l' : List β}, l.mapM f = some l' → ∀ a ∈ l, ∃ b ∈ l', f a = some b
  | [], _, _, a, ha => by cases ha
  | x :: l, l', h, a, ha => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq] at h
    obtain ⟨b, hb, bs, hbs, rfl⟩ := h
    rcases List.mem_cons.1 ha with rfl | ha
    · exact ⟨b, List.mem_cons_self, hb⟩
    · obtain ⟨b', hb', hfb⟩ := mapM_some_mem hbs a ha
      exact ⟨b', List.mem_cons_of_mem _ hb', hfb⟩

/-- All pairs of a rule (by index) and one of its actions or conclusions (by index). -/
def candidates (rs : Array NRule) (part : NRule → List (Semantics.Fact TheoryTerm)) : List (Nat × Nat) :=
  (List.range rs.size).flatMap (fun ri =>
    match rs[ri]? with
    | some r => (List.range (part r).length).map (fun ai => (ri, ai))
    | none => [])

theorem mem_candidates {rs : List NRule} {part : NRule → List (Semantics.Fact TheoryTerm)} {ri ai : Nat}
    {r : NRule} {a : Semantics.Fact TheoryTerm} (hr : rs[ri]? = some r) (ha : (part r)[ai]? = some a) :
    (ri, ai) ∈ candidates rs.toArray part := by
  simp only [candidates, List.size_toArray, List.getElem?_toArray, List.mem_flatMap, List.mem_range]
  have hri : ri < rs.length := by
    rcases Nat.lt_or_ge ri rs.length with h | h
    · exact h
    · rw [List.getElem?_eq_none h] at hr; cases hr
  have hai : ai < (part r).length := by
    rcases Nat.lt_or_ge ai (part r).length with h | h
    · exact h
    · rw [List.getElem?_eq_none h] at ha; cases ha
  refine ⟨ri, hri, ?_⟩
  rw [hr]
  exact List.mem_map.2 ⟨ai, List.mem_range.2 hai, rfl⟩

theorem factVars_sub_rule {r : NRule} {fa : Semantics.Fact TheoryTerm}
    (h : fa ∈ r.rule.premises ∨ fa ∈ r.rule.actions ∨ fa ∈ r.rule.conclusions) {x : Var}
    (hx : x ∈ factVars fa) : x ∈ r.vars := by
  unfold NRule.vars
  refine List.mem_flatMap.2 ⟨fa, ?_, hx⟩
  rcases h with h | h | h
  · exact List.mem_append.2 (.inl (List.mem_append.2 (.inl h)))
  · exact List.mem_append.2 (.inl (List.mem_append.2 (.inr h)))
  · exact List.mem_append.2 (.inr h)

theorem System.mem_varsM_node {Γ : System} {n : Node} (hn : n ∈ Γ.nodes) {fa : Semantics.Fact TheoryTerm}
    (hfa : fa ∈ n.premises ∨ fa ∈ n.actions ∨ fa ∈ n.conclusions) {x : Var} (hx : x ∈ factVars fa) :
    x ∈ Γ.varsM := by
  unfold System.varsM
  refine List.mem_append.2 (.inl (List.mem_append.2 (.inl (List.mem_append.2
    (.inl (List.mem_flatMap.2 ⟨n, hn, ?_⟩))))))
  unfold Node.varsM
  refine List.mem_flatMap.2 ⟨fa, ?_, hx⟩
  rcases hfa with h | h | h
  · exact List.mem_append.2 (.inl (List.mem_append.2 (.inl h)))
  · exact List.mem_append.2 (.inl (List.mem_append.2 (.inr h)))
  · exact List.mem_append.2 (.inr h)

theorem liveSys_eq : ∀ {r : Option (List System)} {l : List System},
    liveSys r = some l → r = some l
  | some (_ :: _), _, h => by cases h; rfl
  | some [], _, h => by cases h
  | none, _, h => by cases h

theorem isDead_eq : ∀ {r : Option (List System)}, isDead r = true → r = some []
  | some [], _ => rfl
  | some (_ :: _), h => by cases h
  | none, h => by cases h

/-- The systems of the cases of a step, one list per case, in order. -/
theorem mapM_flatten_mem {α β : Type} {f : α → Option (List β)} {l : List α} {out : List β}
    (h : (l.mapM f).map List.flatten = some out) {a : α} (ha : a ∈ l) :
    ∃ bs, f a = some bs ∧ ∀ b ∈ bs, b ∈ out := by
  simp only [Option.map_eq_some_iff] at h
  obtain ⟨ls, hls, rfl⟩ := h
  obtain ⟨bs, hbs, hf⟩ := mapM_some_mem hls a ha
  exact ⟨bs, hf, fun b hb => List.mem_flatten.2 ⟨bs, hbs, hb⟩⟩

variable {FN PN : Type} [PubConst PN] {ND : NDSpec}

/-! ## Patterns -/

theorem System.holds_addDisjs {sig : Signature} {dg : DGraph FN PN} {θ : Valuation FN PN}
    {Γ : System} {D : List Disj} (h : Γ.Holds dg sig θ)
    (hD : ∀ d ∈ D, ∃ A ∈ d.alts, A.Holds sig θ.msg) : (Γ.addDisjs D).Holds dg sig θ :=
  { nodes := h.nodes, edges := h.edges, chains := h.chains, less := h.less, formulas := h.formulas
    disjs := fun d hd => by
      rcases List.mem_append.1 hd with h1 | h1
      · exact hD d h1
      · exact h.disjs d h1 }

theorem Model.addDisjs {T : Theory} {Γ : System} {dg : DGraph FN PN} {θ : Valuation FN PN}
    (hM : Model ND T Γ dg θ) {D : List Disj} (hD : ∀ d ∈ D, ∃ A ∈ d.alts, A.Holds T.sig θ.msg) :
    Model ND T (Γ.addDisjs D) dg θ :=
  { hM with holds := System.holds_addDisjs hM.holds hD }

omit [PubConst PN] in
theorem renM_isVar (ren : List (Var × Var)) (z : Var) : ∃ y, renM ren z = .var y := by
  unfold renM; split <;> exact ⟨_, rfl⟩

theorem getElem?_map_some {α β : Type} {f : α → β} {l : List α} {l' : List β} (h : l' = l.map f)
    (i : Nat) (b : β) (hb : l'[i]? = some b) : ∃ a, l[i]? = some a ∧ f a = b := by
  subst h
  simpa [List.getElem?_map, Option.map_eq_some_iff] using hb

/-- **What a case's rule or pattern gives for a rule that the case covers**: an instance of
    the covered rule is an instance of the case's rule, action by action and so on, and the
    case's disjunction holds once the node's names have the instance's values. -/
theorem RuleCase.pat_witness {T : Theory} (hfr : EqFacts FN PN T.sig) {d : RuleCase} {r' : NRule}
    {D : List Disj} (hp : d.pat T (dgRules ND T) = some (r', D)) {c : Nat × Nat} (hc : d.covers (dgRules ND T).toArray c)
    {r : NRule} (hr : (dgRules ND T)[c.1]? = some r) {ρ : Semantics.GSubst FN PN}
    (hρ : ρ.RespectsSorts T.sig) :
    ∃ ρ' : Semantics.GSubst FN PN, ρ'.RespectsSorts T.sig ∧
      r.instC (sigSyms T.sig) ρ = r'.instC (sigSyms T.sig) ρ' ∧
      (∀ (i : Nat) (q : Semantics.Fact TheoryTerm), r.rule.premises[i]? = some q →
        ∃ q' : Semantics.Fact TheoryTerm, r'.rule.premises[i]? = some q' ∧
        q'.instC (sigSyms T.sig) ρ' = q.instC (sigSyms T.sig) ρ) ∧
      (∀ (i : Nat) (q : Semantics.Fact TheoryTerm), r.rule.actions[i]? = some q →
        ∃ q' : Semantics.Fact TheoryTerm, r'.rule.actions[i]? = some q' ∧
        q'.instC (sigSyms T.sig) ρ' = q.instC (sigSyms T.sig) ρ) ∧
      (∀ (i : Nat) (q : Semantics.Fact TheoryTerm), r.rule.conclusions[i]? = some q →
        ∃ q' : Semantics.Fact TheoryTerm, r'.rule.conclusions[i]? = some q' ∧
        q'.instC (sigSyms T.sig) ρ' = q.instC (sigSyms T.sig) ρ) ∧
      ∀ θ' : Semantics.GSubst FN PN, (∀ x, IrreducibleMod T.sig.acEquations T.sig.rewriteRules (θ' x)) →
        (∀ x ∈ r'.vars, (renM d.ren x).inst θ' = ρ' x) → ∀ E ∈ D, ∃ A ∈ E.alts, A.Holds T.sig θ' := by
  obtain ⟨-, m, hm, hmr⟩ := hc
  simp only [List.getElem?_toArray] at hmr
  unfold RuleCase.pat at hp
  unfold RuleCase.members at hm
  split at hp
  · rename_i hnone
    rw [hnone] at hm
    simp only [List.mem_singleton] at hm
    subst hm
    rw [hmr, hr] at hp
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hp
    obtain ⟨rfl, rfl⟩ := hp
    exact ⟨ρ, hρ, rfl, fun i q h => ⟨q, h, rfl⟩, fun i q h => ⟨q, h, rfl⟩, fun i q h => ⟨q, h, rfl⟩,
      fun _ _ _ E hE => by cases hE⟩
  · rename_i a ms hsome
    rw [hsome] at hm
    obtain ⟨mm, hmm, rfl⟩ := List.mem_map.1 hm
    split at hp
    · rename_i hall
      simp only [Option.some.injEq, Prod.mk.injEq] at hp
      obtain ⟨rfl, rfl⟩ := hp
      have hok := List.all_eq_true.1 hall mm hmm
      unfold memberOk at hok
      rw [hmr, hr] at hok
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hok
      obtain ⟨⟨⟨⟨href, hprem⟩, hact⟩, hconc⟩, hsort⟩ := hok
      let ρ' : Semantics.GSubst FN PN := fun z => (mm.2.app z).inst ρ
      have hρ' : ρ'.RespectsSorts T.sig := by
        intro z
        show InDomain T.sig z.sort ((mm.2.app z).inst ρ)
        unfold Subst.app
        split
        · rename_i b hb
          have hbz : b.1 = z := by simpa using List.find?_some hb
          rw [← hbz]
          exact sortOk_sound hfr hρ _ _ (hsort b (List.mem_of_find?_eq_some hb))
        · simpa only [Term.inst_var, Term.inst_pub, Term.inst_app] using hρ z
      have hfact : ∀ q' : Semantics.Fact TheoryTerm,
          (q'.substF mm.2.app).instC (sigSyms T.sig) ρ = q'.instC (sigSyms T.sig) ρ' :=
        fun q' => Fact.instC_comp ρ mm.2.app q'
      have hfs {fs gs : List (Semantics.Fact TheoryTerm)}
          (hs : Facts.eqv (sigSyms T.sig) fs (gs.map (·.substF mm.2.app)) = true) :
          fs.map (·.instC (sigSyms T.sig) ρ) = gs.map (·.instC (sigSyms T.sig) ρ') := by
        rw [Facts.eqv_instC (sigAxioms T.sig) ρ hs, List.map_map]
        exact List.map_congr_left (fun q' _ => hfact q')
      have hpos {fs gs : List (Semantics.Fact TheoryTerm)}
          (hs : Facts.eqv (sigSyms T.sig) fs (gs.map (·.substF mm.2.app)) = true)
          (i : Nat) (q : Semantics.Fact TheoryTerm) (hq : fs[i]? = some q) :
          ∃ q', gs[i]? = some q' ∧ q'.instC (sigSyms T.sig) ρ' = q.instC (sigSyms T.sig) ρ := by
        have h := congrArg (fun l => l[i]?) (hfs hs).symm
        simpa only [List.getElem?_map, hq, Option.map_some, Option.map_eq_some_iff] using h
      refine ⟨ρ', hρ', ?_, hpos hprem, hpos hact, hpos hconc, ?_⟩
      · simp only [NRule.instC, href, hfs hprem, hfs hact, hfs hconc]
      · intro θ' hnf hrv E hE
        simp only [List.mem_singleton] at hE
        subst hE
        refine ⟨altOfMember a d.ren mm.2, List.mem_map.2 ⟨mm, hmm, rfl⟩, ρ, hρ, ?_, ?_⟩
        · intro p hp y hy
          simp only [altOfMember, List.mem_map, List.mem_eraseDups] at hp
          obtain ⟨z, hz, rfl⟩ := hp
          refine Term.irreducibleMod_inst_var (mm.2.app z) hy ?_
          show IrreducibleMod T.sig.acEquations T.sig.rewriteRules (ρ' z)
          rw [← hrv z hz]
          obtain ⟨y', hy'⟩ := renM_isVar d.ren z
          rw [hy']
          simpa only [Term.inst_var, Term.inst_pub, Term.inst_app] using hnf y'
        · intro p hp
          simp only [altOfMember, List.mem_map, List.mem_eraseDups] at hp
          obtain ⟨z, hz, rfl⟩ := hp
          show Semantics.EqE _ ((renM d.ren z).inst θ') (ρ' z)
          rw [hrv z hz]
          exact .refl _
    · cases hp

/-! ## Action goals at new nodes -/

/-- One case of an action goal: node `i` is an instance of rule `ri`, whose action `ai`
    unifies with `fa`. -/
def actCaseRW {α : Type} (emit : System → Subst → α)
    (U : Unifier) (Γ : System) (vm : List Var) (fa : Semantics.Fact TheoryTerm)
    (i : TimepointVar) (r : NRule) (D : List Disj) (ai : Nat) (ren : List (Var × Var)) : Option (List α) :=
  match r.rule.actions[ai]? with
  | none => none
  | some a =>
    if RenOkIn vm r.vars ren then
      unifyInWith emit U ((Γ.addNode (Node.ofRule i r ren)).addDisjs D) (a.substF (renM ren)) fa
    else none

/-- `actCaseRW` with the system's message variables (a step that tries many cases computes
    them once and calls `actCaseRW`). -/
def actCaseR (U : Unifier) (Γ : System) (fa : Semantics.Fact TheoryTerm) (i : TimepointVar)
    (r : NRule) (D : List Disj) (ai : Nat) (ren : List (Var × Var)) :
    Option (List System) :=
  actCaseRW System.applySubst U Γ Γ.varsM fa i r D ai ren

/-- The case of a certificate: the node is an instance of the case's rule or pattern (`rs`
    is `dgRules ND T`, given by the step). -/
def actCasePWith {α : Type} (emit : System → Subst → α)
    (U : Unifier) (T : Theory) (rs : List NRule) (Γ : System) (vm : List Var)
    (fa : Semantics.Fact TheoryTerm) (i : TimepointVar) (d : RuleCase) : Option (List α) :=
  match d.pat T rs with
  | none => none
  | some (r, D) => actCaseRW emit U Γ vm fa i r D d.idx d.ren

def actCaseP := actCasePWith System.applySubst

/-- A candidate (rule, action) that gives no case: its action has another name, kind or
    arity than the goal's fact, or the case with the checker's own names has no unifier.
    `rs` is `dgRules ND T` and `vm` the system's message variables, given by the step. -/
def actDead (U : Unifier) (rs : Array NRule) (vm : List Var) (Γ : System)
    (fa : Semantics.Fact TheoryTerm) (i : TimepointVar) (c : Nat × Nat) : Bool :=
  match rs[c.1]? with
  | some r =>
    (match r.rule.actions[c.2]? with
      | some a => (factEqs a fa).isNone
      | none => false) ||
    isDead (actCaseRW System.applySubst U Γ vm fa i r [] c.2 (autoRen r))
  | none => false

/-- The cases of the action `fa` of a new node `i`: one per rule case, each covering the
    candidates (rule, action) that do not give a dead case. `rs` is `dgRules ND T`. -/
def actionCases (U : Unifier) (T : Theory) (rs : List NRule) (fa : Semantics.Fact TheoryTerm)
    (i : TimepointVar) (cases : List RuleCase) (Γ : System) : Option (List System) :=
  -- (the system's variables, computed once for all candidates)
  let rules := rs.toArray
  let vm := Γ.varsM
  if ∀ c ∈ candidates rules (·.rule.actions),
      (∃ d ∈ cases, d.covers rules c) ∨ actDead U rules vm Γ fa i c = true then
    (cases.mapM (fun d => liveSys (actCaseP U T rs Γ vm fa i d))).map List.flatten
  else none

/-- Solve the action goal `fa @ i` with a new node `i` (`actionCases`), if the values of the
    fact's terms are normal forms (`normalTerm`). `rs` is `dgRules ND T`, computed once per
    check (`Tabs`, `Cert/Check.lean`). -/
def actionStep (U : Unifier) (T : Theory) (rs : List NRule) (fa : Semantics.Fact TheoryTerm)
    (i : TimepointVar) (cases : List RuleCase) (Γ : System) : Option (List System) :=
  if GF.ato (.action fa i) ∈ Γ.formulas ∧ (∀ t ∈ fa.args, normalTerm T Γ t = true) then
    actionCases U T rs fa i cases Γ
  else none

section Action

theorem actCaseR_model {T : Theory} {Γ : System} {dg : DGraph FN PN} {θ : Valuation FN PN}
    {U : Unifier} (hM : Model ND T Γ dg θ) (hU : U.Sound FN PN T.sig)
    {fa : Semantics.Fact TheoryTerm} {i : TimepointVar}
    (hfa : ∀ x ∈ factVars fa, x ∈ Γ.varsM) {k : Nat} {g : GInst FN PN} (hk : AtNode θ i k)
    (hg : dg.nodes[k]? = some g) {r : NRule}
    {ρ : Semantics.GSubst FN PN} (hρ : ρ.RespectsSorts T.sig) (hgr : g = r.instC (sigSyms T.sig) ρ)
    {ai : Nat} {a : Semantics.Fact TheoryTerm} (hai : r.rule.actions[ai]? = some a)
    (haeq : a.instC (sigSyms T.sig) ρ = fa.instC (sigSyms T.sig) θ.msg)
    {ren : List (Var × Var)} {D : List Disj}
    (hD : ∀ θ' : Semantics.GSubst FN PN, (∀ x, IrreducibleMod T.sig.acEquations T.sig.rewriteRules (θ' x)) →
      (∀ x ∈ r.vars, (renM ren x).inst θ' = ρ x) → ∀ E ∈ D, ∃ A ∈ E.alts, A.Holds T.sig θ') {res : List System}
    (h : actCaseR U Γ fa i r D ai ren = some res) :
    ∃ Γ' ∈ res, ∃ θ' : Valuation FN PN, Model ND T Γ' dg θ' ∧
      Γ'.iface.val (sigSyms T.sig) θ' = Γ.iface.val (sigSyms T.sig) θ := by
  unfold actCaseR actCaseRW at h
  simp only [hai] at h
  split at h
  · rename_i hren
    obtain ⟨hM0, hold, hrv, hι⟩ := Model.addNode hM hg hρ hgr hren (j := i) (fun _ => hk)
    have hM' := hM0.addDisjs (hD _ hM0.nf hrv)
    have ha : a ∈ r.rule.actions := List.mem_of_getElem? hai
    have heq : (a.substF (renM ren)).instC (sigSyms T.sig) (extVal θ ρ ren i ((k + 1 : Nat) : Rat)).msg =
        fa.instC (sigSyms T.sig) (extVal θ ρ ren i ((k + 1 : Nat) : Rat)).msg := by
      rw [Fact.instC_ren a (fun x hx => hrv x (factVars_sub_rule (.inr (.inl ha)) hx)), haeq]
      exact Fact.instC_congr_vars fa (fun x hx => (hold x (hfa x hx)).symm)
    obtain ⟨Γ', hres, θ', hM'', -, hι'⟩ := unifyIn_sound hM' hU heq h
    exact ⟨Γ', hres, θ', hM'', hι'.trans hι⟩
  · cases h

/-- **The cases of an action are complete** for the models whose node at `i` is an instance
    of a rule with an action that has the fact's instance (`action_witness`). -/
theorem actionCases_complete {T : Theory} {rs : List NRule} {fa : Semantics.Fact TheoryTerm}
    {i : TimepointVar} {cases : List RuleCase} {Γ : System} {Γs : List System} {U : Unifier}
    (hfr : EqFacts FN PN T.sig) (hU : U.Sound FN PN T.sig) (hrs : rs = dgRules ND T)
    (h : actionCases U T rs fa i cases Γ = some Γs) {dg : DGraph FN PN} {θ : Valuation FN PN}
    (hM : Model ND T Γ dg θ) (hfa : ∀ x ∈ factVars fa, x ∈ Γ.varsM)
    {k : Nat} {g : GInst FN PN} (hk : AtNode θ i k) (hg : dg.nodes[k]? = some g)
    {ri : Nat} {r : NRule} (hri : (dgRules ND T)[ri]? = some r)
    {ρ : Semantics.GSubst FN PN} (hρ : ρ.RespectsSorts T.sig) (hgr : g = r.instC (sigSyms T.sig) ρ)
    {ai : Nat} {a : Semantics.Fact TheoryTerm} (hai : r.rule.actions[ai]? = some a)
    (haeq : a.instC (sigSyms T.sig) ρ = fa.instC (sigSyms T.sig) θ.msg) :
    ∃ Γ' ∈ Γs, ∃ θ' : Valuation FN PN, Model ND T Γ' dg θ' ∧
      Γ'.iface.val (sigSyms T.sig) θ' = Γ.iface.val (sigSyms T.sig) θ := by
  subst hrs
  unfold actionCases at h
  dsimp only at h
  split at h
  · rename_i hcov
    rcases hcov _ (mem_candidates (part := (·.rule.actions)) hri hai) with ⟨d, hd, hdc⟩ | hdead
    · obtain ⟨l, hcase, hsub⟩ := mapM_flatten_mem h hd
      have hcase := liveSys_eq hcase
      unfold actCaseP actCasePWith at hcase
      split at hcase
      · cases hcase
      · rename_i r' D hpat
        obtain ⟨ρ', hρ', hinst, -, hacts, -, hDs⟩ := RuleCase.pat_witness hfr hpat hdc hri hρ
        obtain ⟨a', ha', ha'eq⟩ := hacts ai a hai
        rw [hdc.1] at hcase
        obtain ⟨Γ3, hΓ3, θ', hM'⟩ := actCaseR_model hM hU hfa hk hg hρ' (hgr.trans hinst) ha'
          (ha'eq.trans haeq) hDs hcase
        exact ⟨Γ3, hsub Γ3 hΓ3, θ', hM'⟩
    · unfold actDead at hdead
      simp only [List.getElem?_toArray, hri, hai, Bool.or_eq_true] at hdead
      rcases hdead with hname | hdead
      · rw [factEqs_of_instC_eq haeq] at hname
        cases hname
      have hres : actCaseR U Γ fa i r [] ai (autoRen r) = some [] := isDead_eq hdead
      obtain ⟨Γ3, hΓ3, _⟩ := actCaseR_model hM hU hfa hk hg hρ hgr hai haeq
        (fun _ _ _ E hE => by cases hE) hres
      cases hΓ3
  · cases h

theorem actionStep_complete {T : Theory} {rs : List NRule} {fa : Semantics.Fact TheoryTerm}
    {i : TimepointVar} {cases : List RuleCase} {Γ : System} {Γs : List System} {U : Unifier}
    (hfr : EqFacts FN PN T.sig) (hU : U.Sound FN PN T.sig) (hrs : rs = dgRules ND T)
    (h : actionStep U T rs fa i cases Γ = some Γs) : Complete FN PN ND T Γ Γs := by
  intro dg θ hM
  unfold actionStep at h
  split at h
  · rename_i hc
    obtain ⟨hmem, hirr⟩ := hc
    have hsat : Sat T.sig (dg.trace T.sig.equations) θ (.action fa i) := by
      have := hM.holds.formulas _ hmem
      simpa [GF.toFormula, GAtom.toFormula] using this
    have hfa : ∀ x ∈ factVars fa, x ∈ Γ.varsM := fun x hx =>
      System.mem_varsM_formula hmem (by simp only [GF.toFormula, GAtom.toFormula, Formula.freeM]; exact hx)
    obtain ⟨k, g, hk, hg, ri, r, hri, ρ, hρ, hgr, ai, a, hai, haeq⟩ :=
      action_witness hM hfr hirr hsat
    exact actionCases_complete hfr hU hrs h hM hfa hk hg hri hρ hgr hai haeq
  · cases h

end Action

/-! ## Action goals at existing nodes -/

/-- One case of an action goal at an existing node: its action `ai` unifies with `fa`. -/
def actAtCaseWith {α : Type} (emit : System → Subst → α)
    (U : Unifier) (Γ : System) (n : Node) (fa : Semantics.Fact TheoryTerm) (ai : Nat) : Option (List α) :=
  match n.actions[ai]? with
  | none => none
  | some a => unifyInWith emit U Γ a fa

def actAtCase := actAtCaseWith System.applySubst

/-- Solve the action goal `fa @ i` where `i` is a node of the system: one case per action
    of the node, given by its index. -/
def actionAtStep (U : Unifier) (T : Theory) (fa : Semantics.Fact TheoryTerm) (i : TimepointVar)
    (cases : List Nat) (Γ : System) : Option (List System) :=
  match Γ.nodes.find? (·.id == i) with
  | none => none
  | some n =>
    if GF.ato (.action fa i) ∈ Γ.formulas ∧ (∀ t ∈ fa.args, normalTerm T Γ t = true) ∧
        (∀ ai ∈ List.range n.actions.length,
          ai ∈ cases ∨ isDead (actAtCase U Γ n fa ai) = true) then
      (cases.mapM (fun d => liveSys (actAtCase U Γ n fa d))).map List.flatten
    else none

section ActionAt

theorem actionAtStep_complete {T : Theory} {fa : Semantics.Fact TheoryTerm} {i : TimepointVar}
    {cases : List Nat} {Γ : System} {Γs : List System} {U : Unifier}
    (hfr : EqFacts FN PN T.sig) (hU : U.Sound FN PN T.sig)
    (h : actionAtStep U T fa i cases Γ = some Γs) : Complete FN PN ND T Γ Γs := by
  intro dg θ hM
  unfold actionAtStep at h
  split at h
  · cases h
  · rename_i n hn
    have hnmem : n ∈ Γ.nodes := List.mem_of_find?_eq_some hn
    have hnid : n.id = i := by simpa using List.find?_some hn
    split at h
    · rename_i hc
      obtain ⟨hmem, hirr, hcov⟩ := hc
      have hsat : Sat T.sig (dg.trace T.sig.equations) θ (.action fa i) := by
        have := hM.holds.formulas _ hmem
        simpa [GF.toFormula, GAtom.toFormula] using this
      obtain ⟨k, hk, ⟨h1, h2⟩, hat⟩ := hsat
      obtain ⟨l, hl, hgl⟩ := hM.holds.nodes n hnmem
      rw [hnid] at hl
      have hkl : k = l + 1 := by
        simp only [AtNode] at hl
        rw [hk] at hl
        exact Rat.natCast_inj.1 hl
      subst hkl
      simp only [Trace.at, DGraph.trace, Nat.add_sub_cancel, List.getElem?_map, hgl,
        Option.map_some, Option.getD_some, List.mem_map] at hat
      obtain ⟨a', ha', hcls⟩ := hat
      simp only [Node.inst, List.mem_map] at ha'
      obtain ⟨a, ha, rfl⟩ := ha'
      obtain ⟨ai, hai⟩ := index_of_mem ha
      have hgmem : n.inst (sigSyms T.sig) θ.msg ∈ dg.nodes := List.mem_of_getElem? hgl
      have heq : a.instC (sigSyms T.sig) θ.msg = fa.instC (sigSyms T.sig) θ.msg := by
        refine instC_eq_of_cls_cn hfr ?_ ?_ hcls
        · intro m hm
          have hmem : a.instC (sigSyms T.sig) θ.msg ∈ (n.inst (sigSyms T.sig) θ.msg).premises ++
              (n.inst (sigSyms T.sig) θ.msg).actions ++ (n.inst (sigSyms T.sig) θ.msg).conclusions := by
            simp only [Node.inst, List.mem_append, List.mem_map]
            exact .inl (.inr ⟨a, ha, rfl⟩)
          exact ⟨hM.built _ hgmem _ hmem m hm, hM.normal.n1 _ hgmem _ hmem m hm⟩
        · intro t ht
          exact normalTerm_sound hM hfr (hirr t ht)
      have hai' : ai < n.actions.length := by
        rcases Nat.lt_or_ge ai n.actions.length with h' | h'
        · exact h'
        · rw [List.getElem?_eq_none h'] at hai; cases hai
      rcases hcov ai (List.mem_range.2 hai') with hd | hdead
      · obtain ⟨l, hcase, hsub⟩ := mapM_flatten_mem h hd
        have hres := liveSys_eq hcase
        unfold actAtCase actAtCaseWith at hres
        rw [hai] at hres
        obtain ⟨Γ3, hΓ3, θ', hM', -, hι⟩ := unifyIn_sound hM hU heq hres
        exact ⟨Γ3, hsub Γ3 hΓ3, θ', hM', hι⟩
      · have hres := isDead_eq hdead
        unfold actAtCase actAtCaseWith at hres
        rw [hai] at hres
        obtain ⟨Γ3, hΓ3, _⟩ := unifyIn_sound hM hU heq hres
        cases hΓ3
    · cases h

end ActionAt

/-! ## Premise goals -/

/-- How a case of a premise goal at node `i` links its new node `j`, by its conclusion `ci`:
    with an edge to premise `v` of `i` (`some v`); or, for the goal of a source, which stands
    for every premise of `i` with the fact (`none`), as earlier than `i` and as the last node
    of the interface, through which the application of the source adds the edge
    (`applyCase`, `Cert/Source.lean`). -/
def System.linkPrem (Γ : System) (j : TimepointVar) (ci : Nat) (i : TimepointVar) :
    Option Nat → System
  | some v => Γ.addEdge ((j, ci), (i, v))
  | none => { Γ with less := (j, i) :: Γ.less, iface := ⟨Γ.iface.tms, Γ.iface.tps ++ [j]⟩ }

/-- The value of the interface of a case of a premise goal, for a new node at index `k'` of
    the graph: that of the goal's system, and for the goal of a source (`none`) also the new
    node's timepoint (`System.linkPrem`). -/
noncomputable def linkVal (v : Option Nat) (x : List (Msg FN PN) × List Rat) (k' : Nat) :
    List (Msg FN PN) × List Rat :=
  match v with
  | some _ => x
  | none => (x.1, x.2 ++ [((k' + 1 : Nat) : Rat)])

/-- One case of a premise goal at node `i` (premise `v`, or for a source `none`) with fact
    `f`: a new node `j`, an instance of rule `ri`, whose conclusion `ci` is linked to the goal
    (`System.linkPrem`) and unifies with `f`. -/
def premCaseRW {α : Type} (emit : System → Subst → α)
    (U : Unifier) (Γ : System) (vm : List Var) (vt : List TimepointVar) (i : TimepointVar)
    (v : Option Nat) (f : Semantics.Fact TheoryTerm) (r : NRule) (D : List Disj) (ci : Nat)
    (j : TimepointVar) (ren : List (Var × Var)) : Option (List α) :=
  match r.rule.conclusions[ci]? with
  | none => none
  | some c =>
    if RenOkIn vm r.vars ren ∧ j ∉ vt then
      unifyInWith emit U (((Γ.addNode (Node.ofRule j r ren)).linkPrem j ci i v).addDisjs D)
        (c.substF (renM ren)) f
    else none

/-- `premCaseRW` with the system's variables (a step that tries many cases computes them
    once and calls `premCaseRW`). -/
def premCaseR (U : Unifier) (Γ : System) (i : TimepointVar) (v : Option Nat) (f : Semantics.Fact TheoryTerm)
    (r : NRule) (D : List Disj) (ci : Nat) (j : TimepointVar) (ren : List (Var × Var)) : Option (List System) :=
  premCaseRW System.applySubst U Γ Γ.varsM Γ.varsT i v f r D ci j ren

/-- The case of a certificate: the new node is an instance of the case's rule or pattern
    (`rs` is `dgRules ND T`, given by the step). -/
def premCasePWith {α : Type} (emit : System → Subst → α)
    (U : Unifier) (T : Theory) (rs : List NRule) (Γ : System) (vm : List Var) (vt : List TimepointVar)
    (i : TimepointVar) (v : Option Nat) (f : Semantics.Fact TheoryTerm) (d : RuleCase) : Option (List α) :=
  match d.pat T rs with
  | none => none
  | some (r, D) => premCaseRW emit U Γ vm vt i v f r D d.idx d.node d.ren

def premCaseP := premCasePWith System.applySubst

/-- A candidate (rule, conclusion) that gives no case: its conclusion has another name, kind
    or arity than the premise, or the case with the checker's own names has no unifier.
    `rs` is `dgRules ND T`, `vm` and `vt` the system's variables, given by the step. -/
def premDead (U : Unifier) (rs : Array NRule) (vm : List Var) (vt : List TimepointVar)
    (Γ : System) (i : TimepointVar) (v : Option Nat) (f : Semantics.Fact TheoryTerm) (c : Nat × Nat) : Bool :=
  match rs[c.1]? with
  | some r =>
    (match r.rule.conclusions[c.2]? with
      | some fc => (factEqs fc f).isNone
      | none => false) ||
    isDead (premCaseRW System.applySubst U Γ vm vt i v f r [] c.2 ⟨"†"⟩ (autoRen r))
  | none => false

/-- The cases of the premise goal at node `i` (premise `v`, or for a source `none`) with fact
    `f`: one for each case of `cases`, each system with the conclusion of its new node that
    the premise takes, and every candidate (rule, conclusion) is covered by one of them or
    gives no case. -/
def premCases (U : Unifier) (T : Theory) (rs : List NRule) (Γ : System) (i : TimepointVar)
    (v : Option Nat) (f : Semantics.Fact TheoryTerm) (cases : List RuleCase) :
    Option (List (System × Nat)) :=
  -- (the system's variables, computed once for all candidates; `rs` is `dgRules ND T`)
  let rules := rs.toArray
  let vm := Γ.varsM
  let vt := Γ.varsT
  if ∀ c ∈ candidates rules (·.rule.conclusions),
      (∃ d ∈ cases, d.covers rules c) ∨ premDead U rules vm vt Γ i v f c = true then
    (cases.mapM (fun d => (liveSys (premCaseP U T rs Γ vm vt i v f d)).map (·.map (·, d.idx)))).map
      List.flatten
  else none

/-- Solve the premise goal `(i, v)`. `rs` is `dgRules ND T`, computed once per check. -/
def premiseStep (U : Unifier) (T : Theory) (rs : List NRule) (i : TimepointVar) (v : Nat)
    (cases : List RuleCase) (Γ : System) : Option (List System) :=
  match Γ.nodes.find? (·.id == i) with
  | none => none
  | some n =>
    match n.premises[v]? with
    | none => none
    | some f => (premCases U T rs Γ i (some v) f cases).map (·.map (·.1))

theorem premCaseR_model {T : Theory} {Γ : System} {dg : DGraph FN PN} {θ : Valuation FN PN}
    {U : Unifier} (hM : Model ND T Γ dg θ) (hU : U.Sound FN PN T.sig) {i : TimepointVar}
    (hi : i ∈ Γ.varsT) {w : Nat} {v : Option Nat} (hv : ∀ v', v = some v' → v' = w)
    {f : Semantics.Fact TheoryTerm}
    (hfv : ∀ x ∈ factVars f, x ∈ Γ.varsM) {k : Nat} (hk : AtNode θ i k)
    {k' u : Nat} {g' : GInst FN PN} (he : ((k', u), (k, w)) ∈ dg.edges) (hlt : k' < k)
    (hg' : dg.nodes[k']? = some g') {r : NRule}
    {ρ : Semantics.GSubst FN PN} (hρ : ρ.RespectsSorts T.sig) (hgr : g' = r.instC (sigSyms T.sig) ρ)
    {c : Semantics.Fact TheoryTerm} (hc : r.rule.conclusions[u]? = some c)
    (hceq : c.instC (sigSyms T.sig) ρ = f.instC (sigSyms T.sig) θ.msg) {j : TimepointVar}
    {ren : List (Var × Var)} {D : List Disj}
    (hD : ∀ θ' : Semantics.GSubst FN PN, (∀ x, IrreducibleMod T.sig.acEquations T.sig.rewriteRules (θ' x)) →
      (∀ x ∈ r.vars, (renM ren x).inst θ' = ρ x) → ∀ E ∈ D, ∃ A ∈ E.alts, A.Holds T.sig θ') {res : List System}
    (h : premCaseR U Γ i v f r D u j ren = some res) :
    ∃ Γ' ∈ res, ∃ θ' : Valuation FN PN, Model ND T Γ' dg θ' ∧
      Γ'.iface.val (sigSyms T.sig) θ' = linkVal v (Γ.iface.val (sigSyms T.sig) θ) k' := by
  unfold premCaseR premCaseRW at h
  simp only [hc] at h
  split at h
  · rename_i hok
    obtain ⟨hren, hj⟩ := hok
    obtain ⟨hM', hold, hrv, hι⟩ := Model.addNode hM hg' hρ hgr hren (j := j) (fun h => absurd h hj)
    let θ' := extVal θ ρ ren j ((k' + 1 : Nat) : Rat)
    have hij : i ≠ j := fun e => hj (e ▸ hi)
    have hk' : AtNode θ' i k := by
      show (if i = j then ((k' + 1 : Nat) : Rat) else θ.time i) = _
      simp only [hij, ↓reduceIte]; exact hk
    have hj' : AtNode θ' j k' := by
      show (if j = j then ((k' + 1 : Nat) : Rat) else θ.time j) = _
      simp
    -- the link of the new node to the goal holds, and gives the interface its value
    have hL : Model ND T ((Γ.addNode (Node.ofRule j r ren)).linkPrem j u i v) dg θ' ∧
        ((Γ.addNode (Node.ofRule j r ren)).linkPrem j u i v).iface.val (sigSyms T.sig) θ' =
          linkVal v (Γ.iface.val (sigSyms T.sig) θ) k' := by
      cases v with
      | some v' =>
        obtain rfl := hv v' rfl
        exact ⟨{ hM' with holds := System.holds_addEdge hM'.holds ⟨k', k, hj', hk', he⟩ }, hι⟩
      | none =>
        refine ⟨{ hM' with holds := { hM'.holds with less := fun p hp => ?_ } }, ?_⟩
        · rcases List.mem_cons.1 hp with rfl | hp
          · show θ'.time j < θ'.time i
            rw [hj', hk']
            exact_mod_cast Nat.succ_lt_succ hlt
          · exact hM'.holds.less p hp
        · have hjt : (extVal θ ρ ren j ((k' + 1 : Nat) : Rat)).time j = ((k' + 1 : Nat) : Rat) := hj'
          have h1 := congrArg Prod.fst hι
          have h2 := congrArg Prod.snd hι
          simp only [Iface.val] at h1 h2
          show (List.map (fun t => cn (sigSyms T.sig) (t.inst (extVal θ ρ ren j ((k' + 1 : Nat) : Rat)).msg))
              Γ.iface.tms, List.map (extVal θ ρ ren j ((k' + 1 : Nat) : Rat)).time (Γ.iface.tps ++ [j])) =
            (List.map (fun t => cn (sigSyms T.sig) (t.inst θ.msg)) Γ.iface.tms,
              List.map θ.time Γ.iface.tps ++ [((k' + 1 : Nat) : Rat)])
          rw [List.map_append, List.map_singleton, hjt, h1, h2]
    have hM2 : Model ND T (((Γ.addNode (Node.ofRule j r ren)).linkPrem j u i v).addDisjs D) dg θ' :=
      Model.addDisjs hL.1 (hD _ hM'.nf hrv)
    have hcmem : c ∈ r.rule.conclusions := List.mem_of_getElem? hc
    have heq : (c.substF (renM ren)).instC (sigSyms T.sig) θ'.msg = f.instC (sigSyms T.sig) θ'.msg := by
      rw [Fact.instC_ren c (fun x hx => hrv x (factVars_sub_rule (.inr (.inr hcmem)) hx)), hceq]
      exact Fact.instC_congr_vars f (fun x hx => (hold x (hfv x hx)).symm)
    obtain ⟨Γ', hres, θ'', hM'', -, hι'⟩ := unifyIn_sound hM2 hU heq h
    exact ⟨Γ', hres, θ'', hM'', hι'.trans hL.2⟩
  · cases h

/-- **The cases of a premise goal are complete** for a model whose graph has the fact's
    instance as premise `w` of the node at `i`, for the goal of that premise (`v = some w`)
    or of a source (`v = none`): the premise's edge comes from conclusion `u` of the node at
    `k'`, and a case for that conclusion has a model. -/
theorem premCases_complete {T : Theory} {Γ : System} {dg : DGraph FN PN} {θ : Valuation FN PN}
    {U : Unifier} (hfr : EqFacts FN PN T.sig) (hU : U.Sound FN PN T.sig) (hM : Model ND T Γ dg θ)
    {i : TimepointVar} (hi : i ∈ Γ.varsT) {w : Nat} {v : Option Nat} (hv : ∀ v', v = some v' → v' = w)
    {f : Semantics.Fact TheoryTerm}
    (hfv : ∀ x ∈ factVars f, x ∈ Γ.varsM) {k : Nat} (hk : AtNode θ i k)
    (hprem : dg.prem (k, w) = some (f.instC (sigSyms T.sig) θ.msg))
    {cases : List RuleCase} {Γs : List (System × Nat)}
    (h : premCases U T (dgRules ND T) Γ i v f cases = some Γs) :
    ∃ k' u, ((k', u), (k, w)) ∈ dg.edges ∧ ∃ p ∈ Γs, p.2 = u ∧ ∃ θ' : Valuation FN PN,
      Model ND T p.1 dg θ' ∧ p.1.iface.val (sigSyms T.sig) θ' = linkVal v (Γ.iface.val (sigSyms T.sig) θ) k' := by
  unfold premCases at h
  dsimp only at h
  split at h
  · rename_i hcov
    obtain ⟨k', u, g', he, hlt, hg', ri, r, hri, ρ, hρ, hgr, c, hc, hceq⟩ :=
      prem_witness hM.normal hprem
    refine ⟨k', u, he, ?_⟩
    rcases hcov _ (mem_candidates (part := (·.rule.conclusions)) hri hc) with ⟨d, hd, hdc⟩ | hdead
    · obtain ⟨l, hcase, hsub⟩ := mapM_flatten_mem h hd
      simp only [Option.map_eq_some_iff] at hcase
      obtain ⟨l0, hcase, rfl⟩ := hcase
      have hcase := liveSys_eq hcase
      unfold premCaseP premCasePWith at hcase
      split at hcase
      · cases hcase
      · rename_i r' D hpat
        obtain ⟨ρ', hρ', hinst, -, -, hconcs, hDs⟩ := RuleCase.pat_witness hfr hpat hdc hri hρ
        obtain ⟨c', hc', hc'eq⟩ := hconcs u c hc
        rw [hdc.1] at hcase
        obtain ⟨Γ3, hΓ3, θ', hM'⟩ := premCaseR_model hM hU hi hv hfv hk he hlt hg' hρ'
          (hgr.trans hinst) hc' (hc'eq.trans hceq) hDs hcase
        exact ⟨(Γ3, d.idx), hsub _ (List.mem_map_of_mem hΓ3), hdc.1, θ', hM'⟩
    · unfold premDead at hdead
      simp only [List.getElem?_toArray, hri, hc, Bool.or_eq_true] at hdead
      rcases hdead with hname | hdead
      · rw [factEqs_of_instC_eq hceq] at hname
        cases hname
      have hres : premCaseR U Γ i v f r [] u ⟨"†"⟩ (autoRen r) = some [] := isDead_eq hdead
      obtain ⟨Γ3, hΓ3, _⟩ := premCaseR_model hM hU hi hv hfv hk he hlt hg' hρ hgr hc hceq
        (fun _ _ _ E hE => by cases hE) hres
      cases hΓ3
  · cases h

theorem premiseStep_complete {T : Theory} {rs : List NRule} {i : TimepointVar} {v : Nat}
    {cases : List RuleCase} {Γ : System} {Γs : List System} {U : Unifier}
    (hfr : EqFacts FN PN T.sig) (hU : U.Sound FN PN T.sig) (hrs : rs = dgRules ND T)
    (h : premiseStep U T rs i v cases Γ = some Γs) : Complete FN PN ND T Γ Γs := by
  subst hrs
  intro dg θ hM
  unfold premiseStep at h
  split at h
  · cases h
  · rename_i n hn
    have hnmem : n ∈ Γ.nodes := List.mem_of_find?_eq_some hn
    have hnid : n.id = i := by simpa using List.find?_some hn
    split at h
    · cases h
    · rename_i f hf
      obtain ⟨k, hk, hg⟩ := hM.holds.nodes n hnmem
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨ps, hps, rfl⟩ := h
      obtain ⟨_, _, _, p, hp, _, θ1, hM1, hv1⟩ :=
        premCases_complete hfr hU hM (hnid ▸ System.mem_varsT_node hnmem) (w := v)
          (fun _ h => (Option.some.inj h).symm)
          (fun x hx => System.mem_varsM_node hnmem (.inl (List.mem_of_getElem? hf)) hx) (hnid ▸ hk)
          (by simp [DGraph.prem, hg, Node.inst, List.getElem?_map, hf]) hps
      exact ⟨p.1, List.mem_map_of_mem hp, θ1, hM1, hv1⟩

/-! ## `KU` premises -/

/-- Every rule with a `KU` conclusion has the same `KU` as an action. -/
def kuConcsActs (ND : NDSpec) (T : Theory) : Bool :=
  (dgRules ND T).all (fun r => r.rule.conclusions.all (fun c =>
    c.name != "KU" || match c.args with
      | [t] => r.rule.actions.contains (kuAct t)
      | _ => false))

/-- A `KU` premise `KU(m)` of node `i` (premise `v`) gives the action `KU(m) @ vk` with
    `vk < i`, for a fresh `vk`. `kc` is `kuConcsActs ND T`, computed once per check. -/
def kuPremiseStep (kc : Bool) (i : TimepointVar) (v : Nat) (vk : TimepointVar) (Γ : System) :
    Option (List System) :=
  match Γ.nodes.find? (·.id == i) with
  | none => none
  | some n =>
    match n.premises[v]? with
    | some ⟨"KU", true, [m]⟩ =>
      if kc = true ∧ Γ.freshTime vk = true then
        some [(Γ.addFormulas [.ato (.action (kuAct m) vk)]).addLess (vk, i)]
      else none
    | _ => none

/-- An action of a node of the graph holds at the node's timepoint. -/
theorem sat_action_of_node {sig : Signature} {dg : DGraph FN PN} {θ : Valuation FN PN}
    {i : TimepointVar} {k : Nat} {g : GInst FN PN} (hk : AtNode θ i k) (hg : dg.nodes[k]? = some g)
    {fa : Semantics.Fact TheoryTerm} (ha : fa.instC (sigSyms sig) θ.msg ∈ g.actions) :
    Sat sig (dg.trace sig.equations) θ (.action fa i) := by
  have hlen : k < dg.nodes.length := by
    rcases Nat.lt_or_ge k dg.nodes.length with h' | h'
    · exact h'
    · rw [List.getElem?_eq_none h'] at hg; cases hg
  refine ⟨k + 1, hk, ⟨by omega, by simp [DGraph.trace]; omega⟩, ?_⟩
  simp only [Trace.at, DGraph.trace, Nat.add_sub_cancel, List.getElem?_map, hg, Option.map_some,
    Option.getD_some, List.mem_map]
  exact ⟨_, ha, Fact.cls_instC _ _ _⟩

theorem kuPremiseStep_complete {T : Theory} {kc : Bool} {i : TimepointVar} {v : Nat}
    {vk : TimepointVar} {Γ : System} {Γs : List System} (hkc : kc = kuConcsActs ND T)
    (h : kuPremiseStep kc i v vk Γ = some Γs) : Complete FN PN ND T Γ Γs := by
  subst hkc
  intro dg θ hM
  unfold kuPremiseStep at h
  split at h
  · cases h
  · rename_i n hn
    have hnmem : n ∈ Γ.nodes := List.mem_of_find?_eq_some hn
    have hnid : n.id = i := by simpa using List.find?_some hn
    split at h
    · rename_i m hf
      split at h
      · rename_i hok
        obtain ⟨hku, hvk⟩ := hok
        rw [System.freshTime_iff] at hvk
        cases h
        obtain ⟨k, hk, k', u, g', he, hlt, hg', ri, r, hri, ρ, hρ, hgr, c, hc, hceq⟩ :=
          premise_witness hM hnmem hf
        -- the conclusion is `KU(t)` with `t ρ = m θ`, and `KU(t)` is an action of the rule
        have hcmem : c ∈ r.rule.conclusions := List.mem_of_getElem? hc
        have hrmem : r ∈ dgRules ND T := List.mem_of_getElem? hri
        have hcr := List.all_eq_true.1 (List.all_eq_true.1 hku r hrmem) c hcmem
        obtain ⟨cn, cp, cargs⟩ := c
        simp only [Semantics.Fact.instC, Semantics.Fact.mk.injEq] at hceq
        obtain ⟨rfl, rfl, hargs⟩ := hceq
        simp only [bne_self_eq_false, Bool.false_or] at hcr
        match cargs, hargs, hcr with
        | [], hargs, _ => simp at hargs
        | _ :: _ :: _, hargs, _ => simp at hargs
        | [t], hargs, hcr =>
          simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hargs
          have hact : kuAct t ∈ r.rule.actions := List.contains_iff_mem.1 hcr
          let θ' : Valuation FN PN := θ.updTime vk ((k' + 1 : Nat) : Rat)
          have hvk' : AtNode θ' vk k' := by
            show (if vk = vk then ((k' + 1 : Nat) : Rat) else θ.time vk) = _
            simp
          have hiΓ : i ∈ Γ.varsT := hnid ▸ System.mem_varsT_node hnmem
          have hik : θ'.time i = θ.time i := by
            show (if i = vk then ((k' + 1 : Nat) : Rat) else θ.time i) = _
            simp only [show ¬ i = vk from fun e => hvk (e ▸ hiΓ), ↓reduceIte]
          have hold : Γ.Holds dg T.sig θ' :=
            System.holds_congr (θ := θ) (θ' := θ') (fun _ _ => rfl) (fun t ht => by
              show θ.time t = (if t = vk then ((k' + 1 : Nat) : Rat) else θ.time t)
              simp only [show ¬ t = vk from fun e => hvk (e ▸ ht), ↓reduceIte]) hM.holds
          have hsat : Sat T.sig (dg.trace T.sig.equations) θ' (.action (kuAct m) vk) := by
            refine sat_action_of_node hvk' hg' ?_
            rw [hgr]
            simp only [NRule.instC, List.mem_map]
            refine ⟨kuAct t, hact, ?_⟩
            simp only [kuAct, Semantics.Fact.instC, List.map_cons, List.map_nil, hargs]
            rfl
          refine ⟨_, List.mem_singleton_self _, θ', ⟨hM.normal, hM.built, hM.admits, hM.sorts, hM.nf, ?_⟩,
            System.iface_val_updTime hvk _⟩
          refine System.holds_addLess (System.holds_addFormulas hold ?_) ?_
          · intro g' hg''
            simp only [List.mem_singleton] at hg''
            subst hg''
            simpa [GF.toFormula, GAtom.toFormula] using hsat
          · show θ'.time vk < θ'.time i
            rw [hik]
            simp only [AtNode] at hk hvk'
            rw [hvk', ← hnid, hk]
            exact Rat.natCast_lt_natCast.2 (by omega)
      · cases h
    · cases h

/-! ## Equations and cycles -/

section Eq

/-- Solve an equation of the system by unification:
    one case, or none if the terms do not unify. -/
def eqStepWith {α : Type} (emit : System → Subst → α)
    (U : Unifier) (T : Theory) (s t : TheoryTerm) (Γ : System) :
    Option (List α) :=
  if GF.ato (.eq s t) ∈ Γ.formulas ∧ normalTerm T Γ s = true ∧
      normalTerm T Γ t = true then
    unifyInWith emit U (Γ.eraseFormula (.ato (.eq s t))) ⟨"=", false, [s]⟩ ⟨"=", false, [t]⟩
  else none

def eqStep := eqStepWith System.applySubst

theorem eqStep_complete {T : Theory} {s t : TheoryTerm} {Γ : System}
    {Γs : List System} {U : Unifier} (hfr : EqFacts FN PN T.sig) (hU : U.Sound FN PN T.sig)
    (h : eqStep U T s t Γ = some Γs) : Complete FN PN ND T Γ Γs := by
  intro dg θ hM
  unfold eqStep eqStepWith at h
  split at h
  · rename_i hc
    obtain ⟨hmem, hs, ht⟩ := hc
    have hsat := hM.holds.formulas _ hmem
    simp only [GF.toFormula, GAtom.toFormula, Sat] at hsat
    obtain ⟨hbs, his⟩ := normalTerm_sound hM hfr hs
    obtain ⟨hbt, hit⟩ := normalTerm_sound hM hfr ht
    have heq : cn (sigSyms T.sig) (s.inst θ.msg) = cn (sigSyms T.sig) (t.inst θ.msg) := by
      have h1 := hfr.uniqueNF_eqs _ _ hbs hbt his hit
        ((eqE_cn_sig T.sig _).symm.trans (hsat.trans (eqE_cn_sig T.sig _)))
      have h2 := cn_eq_of_eqE (sigAxioms T.sig) h1
      rwa [cn_idem (sigAxioms T.sig), cn_idem (sigAxioms T.sig)] at h2
    have hM0 : Model ND T (Γ.eraseFormula (.ato (.eq s t))) dg θ :=
      { hM with holds := System.holds_eraseFormula hM.holds }
    have hfeq : (⟨"=", false, [s]⟩ : Semantics.Fact TheoryTerm).instC (sigSyms T.sig) θ.msg =
        (⟨"=", false, [t]⟩ : Semantics.Fact TheoryTerm).instC (sigSyms T.sig) θ.msg := by
      simp [Semantics.Fact.instC, heq]
    obtain ⟨Γ3, hΓ3, θ', hM', -, hι⟩ := unifyIn_sound hM0 hU hfeq h
    exact ⟨Γ3, hΓ3, θ', hM', hι⟩
  · cases h

end Eq

/-- A node variable after itself (along orderings, edges and chains): no case. -/
def cyclicStep (i : TimepointVar) (Γ : System) : Option (List System) :=
  if i ∈ Γ.after i then some [] else none

theorem cyclicStep_complete {T : Theory} {i : TimepointVar} {Γ : System} {Γs : List System}
    (h : cyclicStep i Γ = some Γs) : Complete FN PN ND T Γ Γs := by
  intro dg θ hM
  unfold cyclicStep at h
  split at h
  · rename_i hi
    exact absurd (after_sound hM hi) Rat.lt_irrefl
  · cases h

end Tamarin.Cert
