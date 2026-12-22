/-
  The semantics behind the steps that add nodes.

  Solving an action goal `fa @ i` or a premise goal `(i, v)` splits into one case per rule
  (and action or conclusion) that could provide it. A model provides a witness: the node
  at `θ(i)`, or the source of the edge into the premise, is an instance `r ρ` of a rule `r`
  of the dependency graph (`action_witness`, `premise_witness`). The step adds that rule as
  a node with fresh names that the certificate supplies, and the model extends to it
  (`Model.addNode`). Then the action or conclusion and the goal's fact have the same
  instance with canonical representatives modulo the axioms: for premises by DG1, for
  actions because both are in normal form and equal modulo `E` (`instC_eq_of_cls`, from the
  uniqueness of normal forms, `EqFacts.uniqueNF`). The step unifies the two facts with the
  unifier it is given (`unifyIn`): the system after each unifier of the answer. One of them
  keeps the model, with a new valuation (`unifyIn_sound`, from `Model.unify`,
  `Cert/AC/Unify.lean`); an empty answer shows that the case has no model.
-/
import TamarinCertCore.AC.Unify
import Std.Data.HashSet.Lemmas

namespace Tamarin.Cert

open Tamarin.Semantics

set_option linter.unusedSimpArgs false

variable {FN PN : Type} [PubConst PN] {ND : NDSpec}

/-! ## Normal facts -/

section Canon

variable {S : ACSyms} {AC R : List Equation}

omit [PubConst PN] in
/-- **Facts with arguments in normal form that are equal modulo the equations have the same
    canonical arguments.** -/
theorem sfact_cn_eq_of_cls {E : List Equation} (hax : ACAxioms S AC) {P : Msg FN PN → Prop}
    (hu : ∀ a b : Msg FN PN, P a → P b → IrreducibleMod AC R a → IrreducibleMod AC R b →
      Semantics.EqE E a b → Semantics.EqE AC a b) {f1 f2 : SFact FN PN}
    (h1 : ∀ m ∈ f1.args, P m ∧ IrreducibleMod AC R m)
    (h2 : ∀ m ∈ f2.args, P m ∧ IrreducibleMod AC R m)
    (h : f1.cls E = f2.cls E) :
    f1.name = f2.name ∧ f1.persistent = f2.persistent ∧ f1.args.map (cn S) = f2.args.map (cn S) := by
  cases f1 with | mk n1 p1 a1 => ?_
  cases f2 with | mk n2 p2 a2 => ?_
  simp only [Semantics.Fact.cls, Semantics.Fact.mk.injEq] at h
  refine ⟨h.1, h.2.1, ?_⟩
  have key : ∀ {l1 l2 : List (Msg FN PN)}, (∀ m ∈ l1, P m ∧ IrreducibleMod AC R m) →
      (∀ m ∈ l2, P m ∧ IrreducibleMod AC R m) → l1.map (·.cls E) = l2.map (·.cls E) →
      l1.map (cn S) = l2.map (cn S) := by
    intro l1
    induction l1 with
    | nil => intro l2 _ _ h; cases l2 <;> simp at h ⊢
    | cons a l1 ih =>
      intro l2 h1 h2 h
      cases l2 with
      | nil => simp at h
      | cons b l2 =>
        simp only [List.map_cons, List.cons.injEq] at h ⊢
        exact ⟨cn_eq_of_eqE hax (hu a b (h1 a (by simp)).1 (h2 b (by simp)).1 (h1 a (by simp)).2
            (h2 b (by simp)).2 (Quotient.exact h.1)),
          ih (fun m hm => h1 m (by simp [hm])) (fun m hm => h2 m (by simp [hm])) h.2⟩
  exact key h1 h2 h.2.2

end Canon

omit [PubConst PN] in
/-- **Subterm-convergent, confluent rules have unique normal forms** (no axioms): the
    checker's theories without AC symbols. -/
theorem uniqueNF_of_confluent {R : List Equation} [DecidableEq FN] [DecidableEq PN]
    (hsc : ∀ r ∈ R, r.subtermConvergent R = true) (hc : Confluent FN PN R) :
    UniqueNF FN PN [] R := by
  intro a b ha hb h
  rw [eq_of_eqE hsc hc (irreducibleMod_nil.1 ha) (irreducibleMod_nil.1 hb) (by simpa using h)]
  exact .refl _

/-- **A fact of a node and a fact of the system with terms in normal form that are equal
    modulo `E` have the same instance with canonical representatives.** -/
theorem instC_eq_of_cls {sig : Signature} (hfr : EqFacts FN PN sig) {a fa : Semantics.Fact TheoryTerm}
    {ρ θ : Semantics.GSubst FN PN}
    (h1 : ∀ m ∈ (a.instC (sigSyms sig) ρ).args, m.Built sig ∧
      IrreducibleMod sig.acEquations sig.rewriteRules m)
    (h2 : ∀ t ∈ fa.args, (t.inst θ).Built sig ∧
      IrreducibleMod sig.acEquations sig.rewriteRules (t.inst θ))
    (h : (a.instC (sigSyms sig) ρ).cls sig.equations = fa.inst sig.equations θ) :
    a.instC (sigSyms sig) ρ = fa.instC (sigSyms sig) θ := by
  have h' : (a.instC (sigSyms sig) ρ).cls sig.equations = (fa.instS θ).cls sig.equations := by
    rw [Fact.cls_instS]; exact h
  obtain ⟨hn, hp, hargs⟩ := sfact_cn_eq_of_cls (S := sigSyms sig) (sigAxioms sig) hfr.uniqueNF_eqs h1
    (by
      intro m hm
      simp only [Semantics.Fact.instS, List.mem_map] at hm
      obtain ⟨t, ht, rfl⟩ := hm
      exact h2 t ht) h'
  simp only [Semantics.Fact.instC, Semantics.Fact.instS, List.map_map, Semantics.Fact.mk.injEq] at hn hp hargs ⊢
  refine ⟨hn, hp, ?_⟩
  refine Eq.trans (List.map_congr_left (fun t _ => ?_)) hargs
  simp [cn_idem (sigAxioms sig)]

/-! ## Sorts -/

omit [PubConst PN] in
theorem indomain_of_gsubst {sig : Signature} {θ : Semantics.GSubst FN PN} (h : θ.RespectsSorts sig)
    (x : Var) : InDomain sig x.sort (θ x) := h x

/-! ## Adding nodes, edges and orderings -/

def System.addNode (Γ : System) (n : Node) : System := { Γ with nodes := n :: Γ.nodes }
def System.addEdge (Γ : System) (e : NodePos × NodePos) : System := { Γ with edges := e :: Γ.edges }
def System.addLess (Γ : System) (p : TimepointVar × TimepointVar) : System := { Γ with less := p :: Γ.less }

theorem System.holds_addNode {sig : Signature} {dg : DGraph FN PN} {θ : Valuation FN PN}
    {Γ : System} {n : Node} (h : Γ.Holds dg sig θ)
    (hn : ∃ k, AtNode θ n.id k ∧ dg.nodes[k]? = some (n.inst (sigSyms sig) θ.msg)) :
    (Γ.addNode n).Holds dg sig θ :=
  { nodes := fun n' hn' => by
      rcases List.mem_cons.1 hn' with rfl | hn'
      · exact hn
      · exact h.nodes n' hn'
    edges := h.edges, chains := h.chains, less := h.less, formulas := h.formulas, disjs := h.disjs }

theorem System.holds_addEdge {sig : Signature} {dg : DGraph FN PN} {θ : Valuation FN PN}
    {Γ : System} {e : NodePos × NodePos} (h : Γ.Holds dg sig θ)
    (he : ∃ k l, AtNode θ e.1.1 k ∧ AtNode θ e.2.1 l ∧ ((k, e.1.2), (l, e.2.2)) ∈ dg.edges) :
    (Γ.addEdge e).Holds dg sig θ :=
  { nodes := h.nodes
    edges := fun e' he' => by
      rcases List.mem_cons.1 he' with rfl | he'
      · exact he
      · exact h.edges e' he'
    chains := h.chains, less := h.less, formulas := h.formulas, disjs := h.disjs }

theorem System.holds_addLess {sig : Signature} {dg : DGraph FN PN} {θ : Valuation FN PN}
    {Γ : System} {p : TimepointVar × TimepointVar} (h : Γ.Holds dg sig θ) (hp : θ.time p.1 < θ.time p.2) :
    (Γ.addLess p).Holds dg sig θ :=
  { nodes := h.nodes, edges := h.edges, chains := h.chains
    less := fun p' hp' => by
      rcases List.mem_cons.1 hp' with rfl | hp'
      · exact hp
      · exact h.less p' hp'
    formulas := h.formulas
    disjs := h.disjs }

/-! ## Rule instances as nodes -/

/-- The variables of a fact. -/
def factVars (fa : Semantics.Fact TheoryTerm) : List Var := fa.args.flatMap Term.vars

/-- The variables of a rule. -/
def NRule.vars (r : NRule) : List Var := (r.rule.premises ++ r.rule.actions ++ r.rule.conclusions).flatMap factVars

/-- The node `j : r` with the rule's variables renamed. -/
def Node.ofRule (j : TimepointVar) (r : NRule) (ren : List (Var × Var)) : Node :=
  ⟨j, r.ref, r.rule.premises.map (·.substF (renM ren)), r.rule.actions.map (·.substF (renM ren)),
    r.rule.conclusions.map (·.substF (renM ren))⟩

/-- A renaming of a rule's variables: it renames exactly them, injectively, keeping sorts,
    to names fresh in the system. -/
def RenOk (Γ : System) (r : NRule) (ren : List (Var × Var)) : Prop :=
  (∀ x ∈ r.vars, x ∈ ren.map Prod.fst) ∧ (∀ p ∈ ren, p.1 ∈ r.vars) ∧
  (ren.map Prod.fst).Nodup ∧ (ren.map Prod.snd).Nodup ∧
  (∀ p ∈ ren, p.1.sort = p.2.sort) ∧ (∀ p ∈ ren, p.2 ∉ Γ.varsM)

/-- `RenOk` with the system's variables given: deciding it computes them once. -/
def RenOkIn (vs rv : List Var) (ren : List (Var × Var)) : Prop :=
  (∀ x ∈ rv, x ∈ ren.map Prod.fst) ∧ (∀ p ∈ ren, p.1 ∈ rv) ∧
  (ren.map Prod.fst).Nodup ∧ (ren.map Prod.snd).Nodup ∧
  (∀ p ∈ ren, p.1.sort = p.2.sort) ∧ (∀ p ∈ ren, p.2 ∉ vs)

instance (vs rv : List Var) (ren : List (Var × Var)) : Decidable (RenOkIn vs rv ren) := by
  unfold RenOkIn; infer_instance

-- Equality still distinguishes variables of different sorts with the same name.
scoped instance : Hashable Var := ⟨fun x => hash x.name⟩

/-- Scan the system once for collisions with the new names. -/
private def freshRenaming (vs : List Var) (ren : List (Var × Var)) : Bool :=
  let targets := Std.HashSet.ofList (ren.map Prod.snd)
  ren.isEmpty || vs.all fun x => !targets.contains x

private theorem freshRenaming_iff (vs : List Var) (ren : List (Var × Var)) :
    freshRenaming vs ren = true ↔ ∀ p ∈ ren, p.2 ∉ vs := by
  simp only [freshRenaming, Bool.or_eq_true, List.isEmpty_iff, List.all_eq_true,
    Bool.not_eq_true', Std.HashSet.contains_eq_false_iff_not_mem, Std.HashSet.mem_ofList,
    List.contains_iff_mem, List.mem_map]
  grind

private def decideRenOkIn (vs rv : List Var) (ren : List (Var × Var)) :
    Decidable (RenOkIn vs rv ren) := by
  unfold RenOkIn
  -- Subset shares the projected domain across all membership and duplicate checks.
  rw [← freshRenaming_iff, ← List.subset_def]
  infer_instance

-- Keep the list-based decision procedure reducible in the kernel.
@[csimp] private theorem decideRenOkIn_eq : instDecidableRenOkIn = decideRenOkIn := by
  funext vs rv ren
  exact Subsingleton.elim _ _

instance (Γ : System) (r : NRule) (ren : List (Var × Var)) : Decidable (RenOk Γ r ren) :=
  decidable_of_iff (RenOkIn Γ.varsM r.vars ren) Iff.rfl

/-- The valuation of the new node: its variables take the instance's values, its node
    variable the node's timepoint. -/
def extVal (θ : Valuation FN PN) (ρ : Semantics.GSubst FN PN) (ren : List (Var × Var)) (j : TimepointVar)
    (q : Rat) : Valuation FN PN :=
  ⟨fun z => match assoc z (ren.map Prod.swap) with
    | some x => ρ x
    | none => θ.msg z,
   fun t => if t = j then q else θ.time t⟩

theorem Fact.instC_ren {S : ACSyms} {ren : List (Var × Var)} {θ ρ : Semantics.GSubst FN PN}
    (fa : Semantics.Fact TheoryTerm) (h : ∀ x ∈ factVars fa, (renM ren x).inst θ = ρ x) :
    (fa.substF (renM ren)).instC S θ = fa.instC S ρ := by
  rw [Fact.instC_comp]
  exact Fact.instC_congr_vars fa h

/-- **Adding a rule instance as a node keeps a model**, extended to the new names, and the
    value of the interface. -/
theorem Model.addNode {T : Theory} {Γ : System} {dg : DGraph FN PN} {θ : Valuation FN PN}
    (hM : Model ND T Γ dg θ) {k : Nat} {g : GInst FN PN} (hg : dg.nodes[k]? = some g)
    {r : NRule} {ρ : Semantics.GSubst FN PN} (hρ : ρ.RespectsSorts T.sig)
    (hgr : g = r.instC (sigSyms T.sig) ρ)
    {ren : List (Var × Var)} (hren : RenOk Γ r ren) {j : TimepointVar}
    (hj : j ∈ Γ.varsT → AtNode θ j k) :
    Model ND T (Γ.addNode (Node.ofRule j r ren)) dg (extVal θ ρ ren j ((k + 1 : Nat) : Rat)) ∧
    (∀ x ∈ Γ.varsM, (extVal θ ρ ren j ((k + 1 : Nat) : Rat)).msg x = θ.msg x) ∧
    (∀ x ∈ r.vars, (renM ren x).inst (extVal θ ρ ren j ((k + 1 : Nat) : Rat)).msg = ρ x) ∧
    Γ.iface.val (sigSyms T.sig) (extVal θ ρ ren j ((k + 1 : Nat) : Rat)) =
      Γ.iface.val (sigSyms T.sig) θ := by
  obtain ⟨hcov, hsrc, hn1, hn2, hsort, hfresh⟩ := hren
  let θ' := extVal θ ρ ren j ((k + 1 : Nat) : Rat)
  have hval : ∀ x y, (x, y) ∈ ren → θ'.msg y = ρ x := by
    intro x y hxy
    show (match assoc y (ren.map Prod.swap) with | some x => ρ x | none => θ.msg y) = _
    rw [assoc_of_mem (by rw [map_swap_fst]; exact hn2) (mem_swap.2 hxy)]
  have hold : ∀ z ∈ Γ.varsM, θ'.msg z = θ.msg z := by
    intro z hz
    show (match assoc z (ren.map Prod.swap) with | some x => ρ x | none => θ.msg z) = _
    rw [assoc_none_of_not_mem (by
      rw [map_swap_fst]; intro hm
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hm
      exact hfresh p hp hz)]
  have hrv : ∀ x ∈ r.vars, (renM ren x).inst θ'.msg = ρ x := by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 (hcov x hx)
    rw [renM_of_mem hn1 (show (p.1, p.2) ∈ ren from hp)]
    simp only [Term.inst_var, Term.inst_pub, Term.inst_app]
    exact hval p.1 p.2 hp
  have hgmem : g ∈ dg.nodes := List.mem_of_getElem? hg
  -- the values of the rule's variables are normal: they are subterms of the node's terms
  have hnorm : ∀ x ∈ r.vars, IrreducibleMod T.sig.acEquations T.sig.rewriteRules (ρ x) := by
    intro x hx
    simp only [NRule.vars, List.mem_flatMap, factVars] at hx
    obtain ⟨fa, hfa, t, ht, hxt⟩ := hx
    refine Term.irreducibleMod_inst_var t hxt (IrreducibleMod.congr (.symm (eqE_cn (sigAxioms T.sig) _))
      (hM.normal.n1 g hgmem (fa.instC (sigSyms T.sig) ρ) ?_ _ ?_))
    · rw [hgr]
      simp only [NRule.instC, List.mem_append, List.mem_map] at hfa ⊢
      rcases hfa with (h | h) | h
      · exact .inl (.inl ⟨fa, h, rfl⟩)
      · exact .inl (.inr ⟨fa, h, rfl⟩)
      · exact .inr ⟨fa, h, rfl⟩
    · simp only [Semantics.Fact.instC, List.mem_map]; exact ⟨t, ht, rfl⟩
  have htime : ∀ t ∈ Γ.varsT, θ'.time t = θ.time t := by
    intro t ht
    show (if t = j then ((k + 1 : Nat) : Rat) else θ.time t) = θ.time t
    split
    · rename_i htj; subst htj; exact (hj ht).symm
    · rfl
  refine ⟨⟨hM.normal, hM.built, hM.admits, ?_, ?_, ?_⟩, hold, hrv,
    System.iface_val_congr hold htime⟩
  · intro z
    show InDomain T.sig z.sort (match assoc z (ren.map Prod.swap) with | some x => ρ x | none => θ.msg z)
    split
    · rename_i x hx
      have hxz := mem_swap.1 (assoc_mem hx)
      rw [← hsort _ hxz]
      exact indomain_of_gsubst hρ x
    · exact hM.sorts z
  · intro z
    show IrreducibleMod _ _ (match assoc z (ren.map Prod.swap) with | some x => ρ x | none => θ.msg z)
    split
    · rename_i x hx
      exact hnorm x (hsrc _ (mem_swap.1 (assoc_mem hx)))
    · exact hM.nf z
  · refine System.holds_addNode (System.holds_congr (θ := θ) (fun x hx => (hold x hx).symm)
      (fun t ht => (htime t ht).symm) hM.holds) ⟨k, ?_, ?_⟩
    · show (if j = j then ((k + 1 : Nat) : Rat) else θ.time j) = _
      simp
    · rw [hg, hgr]
      simp only [Node.ofRule, Node.inst, NRule.instC, List.map_map, Option.some.injEq]
      congr 1 <;> refine List.map_congr_left (fun fa hfa => ?_) <;>
        simp only [Function.comp_apply] <;> refine (Fact.instC_ren fa (fun x hx => hrv x ?_)).symm <;>
        simp only [NRule.vars, List.mem_flatMap, List.mem_append] <;> exact ⟨fa, by simp [hfa], hx⟩

/-! ## Witnesses -/

theorem mem_dgRules_index {T : Theory} {r : NRule} (h : r ∈ dgRules ND T) :
    ∃ ri : Nat, (dgRules ND T)[ri]? = some r := by
  obtain ⟨ri, hri, he⟩ := List.mem_iff_getElem.1 h
  exact ⟨ri, by rw [List.getElem?_eq_getElem hri, he]⟩

theorem index_of_mem {α : Type} {l : List α} {a : α} (h : a ∈ l) : ∃ i : Nat, l[i]? = some a := by
  obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.1 h
  exact ⟨i, by rw [List.getElem?_eq_getElem hi, he]⟩

/-! ## Terms whose values are normal forms -/

omit [PubConst PN] in
/-- An argument of a message in normal form modulo the axioms is in normal form modulo the
    axioms. -/
theorem IrreducibleMod.arg {AC R : List Equation} {f : FunctionSymbolName} {args : List (Msg FN PN)}
    {b : Msg FN PN} (h : IrreducibleMod AC R (.app f args)) (hb : b ∈ args) : IrreducibleMod AC R b := by
  intro b' hb' u hu
  obtain ⟨pre, post, rfl⟩ := List.append_of_mem hb
  exact h _ (.cong f pre post hb') _ (.arg f pre post hu)

/-- `Term.subEqv S s t`: `s` is equal modulo the axioms of `S` (`Term.eqv`) to a syntactic
    subterm of `t`. -/
def Term.subEqv (S : ACSyms) (s : TheoryTerm) : TheoryTerm → Bool
  | t@(.var _) => Term.eqv S t s
  | t@(.pub _) => Term.eqv S t s
  | t@(.app _ args) => Term.eqv S t s || args.attach.any (fun ⟨a, _⟩ => Term.subEqv S s a)

/-- If the instance of `t` is in normal form modulo the axioms, so is the instance of a term
    that is equal modulo the axioms to a subterm of `t`. -/
theorem Term.subEqv_irr {sig : Signature} {ρ : Semantics.GSubst FN PN} {s : TheoryTerm} :
    ∀ t : TheoryTerm, Term.subEqv (sigSyms sig) s t = true →
      IrreducibleMod sig.acEquations sig.rewriteRules (t.inst ρ) →
      IrreducibleMod sig.acEquations sig.rewriteRules (s.inst ρ) := by
  intro t
  induction t using Term.ind' with
  | hvar x =>
    intro h hi
    simp only [Term.subEqv] at h
    exact hi.congr (Term.eqv_sound (sigAxioms sig) ρ h)
  | hconst c =>
    intro h hi
    simp only [Term.subEqv] at h
    exact hi.congr (Term.eqv_sound (sigAxioms sig) ρ h)
  | happ f args ih =>
    intro h hi
    simp only [Term.subEqv, Bool.or_eq_true, List.any_eq_true] at h
    rcases h with h | ⟨⟨a, ha⟩, _, hs⟩
    · exact hi.congr (Term.eqv_sound (sigAxioms sig) ρ h)
    · simp only [Term.inst_app] at hi
      exact ih a ha hs (hi.arg (List.mem_map.2 ⟨a, ha, rfl⟩))

/-- The arguments of the facts of a node constraint. -/
def Node.args (n : Node) : List TheoryTerm :=
  (n.premises ++ n.actions ++ n.conclusions).flatMap (·.args)

/-- A normal subterm of a node argument can occur inside a larger term whose
    other symbols are irreducible. At a reducible head we need a witness for
    the entire application, even if all its arguments are normal. -/
def normalParts (T : Theory) (Γ : System) : TheoryTerm → Bool
  | .var _ | .pub _ => true
  | t@(.app f args) =>
    (!isReducible T.sig f && args.attach.all (fun ⟨a, _⟩ => normalParts T Γ a)) ||
      Γ.nodes.any fun n => n.args.any (Term.subEqv (sigSyms T.sig) t)

/-- **A term whose values are normal forms**: a term without reducible symbols over declared
    ones (`termOk`), or, up to the axioms, an argument of a fact of a node of the system, or a
    declared term built from subterms of such arguments by irreducible symbols. The
    values of the arguments of the nodes' facts are normal by the normal-form condition of the
    graphs (Tamarin's N1), and so are their subterms: Tamarin keeps the terms of its systems in
    normal form under every solution. -/
def normalTerm (T : Theory) (Γ : System) (t : TheoryTerm) : Bool :=
  termOk T.sig t || Γ.nodes.any (fun n => (n.premises ++ n.actions ++ n.conclusions).any fun f =>
    f.args.any fun a => Term.eqv (sigSyms T.sig) a t) ||
  (Term.declared T.sig t && normalParts T Γ t)

theorem normalTerm_of_termOk {T : Theory} {Γ : System} {t : TheoryTerm} (h : termOk T.sig t = true) :
    normalTerm T Γ t = true := by
  simp [normalTerm, h]

/-- The instance of an argument of a fact of a node of a model is in normal form. -/
theorem Model.nodeArg_irr {T : Theory} {Γ : System} {dg : DGraph FN PN} {θ : Valuation FN PN}
    (hM : Model ND T Γ dg θ) {n : Node} (hn : n ∈ Γ.nodes) {f : Semantics.Fact TheoryTerm}
    (hf : f ∈ n.premises ++ n.actions ++ n.conclusions) {a : TheoryTerm} (ha : a ∈ f.args) :
    (cn (sigSyms T.sig) (a.inst θ.msg)).Built T.sig ∧
      IrreducibleMod T.sig.acEquations T.sig.rewriteRules (cn (sigSyms T.sig) (a.inst θ.msg)) := by
  obtain ⟨k, _, hg⟩ := hM.holds.nodes n hn
  have hgmem : n.inst (sigSyms T.sig) θ.msg ∈ dg.nodes := List.mem_of_getElem? hg
  have hmem : f.instC (sigSyms T.sig) θ.msg ∈ (n.inst (sigSyms T.sig) θ.msg).premises ++
      (n.inst (sigSyms T.sig) θ.msg).actions ++ (n.inst (sigSyms T.sig) θ.msg).conclusions := by
    simp only [List.mem_append] at hf
    simp only [Node.inst, List.mem_append, List.mem_map]
    rcases hf with (hf | hf) | hf
    · exact .inl (.inl ⟨f, hf, rfl⟩)
    · exact .inl (.inr ⟨f, hf, rfl⟩)
    · exact .inr ⟨f, hf, rfl⟩
  have ham : cn (sigSyms T.sig) (a.inst θ.msg) ∈ (f.instC (sigSyms T.sig) θ.msg).args := by
    simp only [Semantics.Fact.instC, List.mem_map]
    exact ⟨a, ha, rfl⟩
  exact ⟨hM.built _ hgmem _ hmem _ ham, hM.normal.n1 _ hgmem _ hmem _ ham⟩

/-- Apply `instNormal` to the same head on variables, assigning each
    variable the normal value of its argument. Equal arguments can share
    their first index. The variable names only occur in this template. -/
private theorem normalApp {sig : Signature} (hfr : EqFacts FN PN sig)
    (θ : Semantics.GSubst FN PN) (hn : ∀ x, IrreducibleMod sig.acEquations sig.rewriteRules (θ x))
    {f : FunctionSymbolName} {args : List TheoryTerm} (hf : isReducible sig f = false)
    (ha : ∀ a ∈ args, IrreducibleMod sig.acEquations sig.rewriteRules (a.inst θ)) :
    IrreducibleMod sig.acEquations sig.rewriteRules ((Term.app f args).inst θ) := by
  let v (a : TheoryTerm) : Var := ⟨String.ofList (List.replicate (args.idxOf a) 'x'), .msg⟩
  let ρ : Semantics.GSubst FN PN := fun x =>
    if h : x.name.length < args.length then args[x.name.length].inst θ else θ x
  have hρ : ∀ x, IrreducibleMod sig.acEquations sig.rewriteRules (ρ x) := by
    intro x
    unfold ρ
    split
    · exact ha _ (List.getElem_mem _)
    · exact hn x
  have hvars : ∀ l : List TheoryTerm,
      Term.irreducibleList sig (l.map fun a => .var (v a)) = true := by
    intro l
    induction l <;> simp_all only [List.map_cons, List.map_nil, Term.irreducibleList,
      Term.irreducible, Bool.and_self]
  have h := hfr.instNormal ρ hρ (.app f (args.map fun a => .var (v a)))
    (by simp only [Term.irreducible, hf, hvars, Bool.not_false, Bool.and_self])
  have he : (args.map fun a => ρ (v a)) = args.map fun a => a.inst θ := by
    apply List.map_congr_left
    intro a hmem
    have hi : args.idxOf a < args.length := List.idxOf_lt_length_iff.mpr hmem
    simp [ρ, v, hi, List.getElem_idxOf]
  simpa only [Term.inst_app, List.map_map, Function.comp_def, Term.inst_var, he] using h

theorem normalParts_irr {T : Theory} {Γ : System} {dg : DGraph FN PN} {θ : Valuation FN PN}
    (hM : Model ND T Γ dg θ) (hfr : EqFacts FN PN T.sig) {t : TheoryTerm}
    (h : normalParts T Γ t = true) :
    IrreducibleMod T.sig.acEquations T.sig.rewriteRules (t.inst θ.msg) := by
  induction t using Term.ind' with
  | hvar x => exact hfr.instNormal _ hM.nf (.var x) (by simp [Term.irreducible])
  | hconst c => exact hfr.instNormal _ hM.nf (.pub c) (by simp [Term.irreducible])
  | happ f args ih =>
    simp only [normalParts, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
      List.all_eq_true, List.any_eq_true] at h
    rcases h with ⟨hf, has⟩ | ⟨n, hn, a, ha, hsub⟩
    · exact normalApp hfr θ.msg hM.nf hf fun a ha => ih a ha (has ⟨a, ha⟩ (List.mem_attach ..))
    · simp only [Node.args, List.mem_flatMap] at ha
      obtain ⟨g, hg, ha⟩ := ha
      have hirr := (hM.nodeArg_irr hn hg ha).2.congr (.symm (eqE_cn (sigAxioms T.sig) _))
      exact Term.subEqv_irr a hsub hirr
/-- **The canonical value of a `normalTerm` is a normal form over the signature.** -/
theorem normalTerm_sound {T : Theory} {Γ : System} {dg : DGraph FN PN} {θ : Valuation FN PN}
    (hM : Model ND T Γ dg θ) (hfr : EqFacts FN PN T.sig) {t : TheoryTerm}
    (h : normalTerm T Γ t = true) :
    (cn (sigSyms T.sig) (t.inst θ.msg)).Built T.sig ∧
      IrreducibleMod T.sig.acEquations T.sig.rewriteRules (cn (sigSyms T.sig) (t.inst θ.msg)) := by
  simp only [normalTerm, Bool.or_eq_true, Bool.and_eq_true, List.any_eq_true] at h
  rcases h with (h | ⟨n, hn, f, hf, a, ha, heqv⟩) | ⟨hdecl, hparts⟩
  · exact ⟨hfr.cnBuilt _ (hfr.declaredBuilt _ hM.sorts t (termOk_decl h)),
      (hfr.instNormal _ hM.nf t (termOk_irr h)).cn (sigAxioms T.sig)⟩
  · have he : cn (sigSyms T.sig) (a.inst θ.msg) = cn (sigSyms T.sig) (t.inst θ.msg) :=
      cn_eq_of_eqE (sigAxioms T.sig) (Term.eqv_sound (sigAxioms T.sig) θ.msg heqv)
    rw [← he]
    exact hM.nodeArg_irr hn hf ha
  · exact ⟨hfr.cnBuilt _ (hfr.declaredBuilt _ hM.sorts t hdecl),
      (normalParts_irr hM hfr hparts).cn (sigAxioms T.sig)⟩

/-- `instC_eq_of_cls` with the canonical values of the fact's terms. -/
theorem instC_eq_of_cls_cn {sig : Signature} (hfr : EqFacts FN PN sig) {a fa : Semantics.Fact TheoryTerm}
    {ρ θ : Semantics.GSubst FN PN}
    (h1 : ∀ m ∈ (a.instC (sigSyms sig) ρ).args, m.Built sig ∧
      IrreducibleMod sig.acEquations sig.rewriteRules m)
    (h2 : ∀ t ∈ fa.args, (cn (sigSyms sig) (t.inst θ)).Built sig ∧
      IrreducibleMod sig.acEquations sig.rewriteRules (cn (sigSyms sig) (t.inst θ)))
    (h : (a.instC (sigSyms sig) ρ).cls sig.equations = fa.inst sig.equations θ) :
    a.instC (sigSyms sig) ρ = fa.instC (sigSyms sig) θ := by
  have h' : (a.instC (sigSyms sig) ρ).cls sig.equations = (fa.instC (sigSyms sig) θ).cls sig.equations := by
    exact h.trans (Fact.cls_instC sig θ fa).symm
  obtain ⟨hn, hp, hargs⟩ := sfact_cn_eq_of_cls (S := sigSyms sig) (sigAxioms sig) hfr.uniqueNF_eqs h1
    (by
      intro m hm
      simp only [Semantics.Fact.instC, List.mem_map] at hm
      obtain ⟨t, ht, rfl⟩ := hm
      exact h2 t ht) h'
  simp only [Semantics.Fact.instC, List.map_map, Semantics.Fact.mk.injEq] at hn hp hargs ⊢
  refine ⟨hn, hp, ?_⟩
  refine Eq.trans (List.map_congr_left (fun t _ => ?_)) (hargs.trans (List.map_congr_left (fun t _ => ?_)))
  · simp [cn_idem (sigAxioms sig)]
  · simp [cn_idem (sigAxioms sig)]

/-- **The witness of an action**: the node at its timepoint is an instance of a rule with an
    action that has the fact's instance, if the values of the fact's terms are normal forms
    (`normalTerm`). -/
theorem action_witness {T : Theory} {Γ : System} {dg : DGraph FN PN} {θ : Valuation FN PN}
    (hM : Model ND T Γ dg θ) (hfr : EqFacts FN PN T.sig)
    {fa : Semantics.Fact TheoryTerm} {i : TimepointVar}
    (hirr : ∀ t ∈ fa.args, normalTerm T Γ t = true)
    (h : Sat T.sig (dg.trace T.sig.equations) θ (.action fa i)) :
    ∃ (k : Nat) (g : GInst FN PN), AtNode θ i k ∧ dg.nodes[k]? = some g ∧
      ∃ (ri : Nat) (r : NRule), (dgRules ND T)[ri]? = some r ∧
      ∃ ρ : Semantics.GSubst FN PN, ρ.RespectsSorts T.sig ∧ g = r.instC (sigSyms T.sig) ρ ∧
      ∃ (ai : Nat) (a : Semantics.Fact TheoryTerm), r.rule.actions[ai]? = some a ∧
        a.instC (sigSyms T.sig) ρ = fa.instC (sigSyms T.sig) θ.msg := by
  obtain ⟨k, hk, ⟨h1, h2⟩, hat⟩ := h
  have hlen : k - 1 < dg.nodes.length := by simp [DGraph.trace] at h2; omega
  have hg : dg.nodes[k - 1]? = some dg.nodes[k - 1] := List.getElem?_eq_getElem hlen
  refine ⟨k - 1, dg.nodes[k - 1], ?_, hg, ?_⟩
  · simp only [AtNode]; rw [hk, Nat.sub_add_cancel h1]
  obtain ⟨r, hr, ρ, hρ, hgr⟩ := hM.normal.inst _ (List.getElem_mem hlen)
  obtain ⟨ri, hri⟩ := mem_dgRules_index hr
  refine ⟨ri, r, hri, ρ, hρ, hgr, ?_⟩
  simp only [Trace.at, DGraph.trace, List.getElem?_map, hg, Option.map_some, Option.getD_some,
    List.mem_map] at hat
  obtain ⟨a', ha', hcls⟩ := hat
  have ha'' := ha'
  rw [hgr] at ha''
  simp only [NRule.instC, List.mem_map] at ha''
  obtain ⟨a, ha, rfl⟩ := ha''
  obtain ⟨ai, hai⟩ := index_of_mem ha
  refine ⟨ai, a, hai, ?_⟩
  refine instC_eq_of_cls_cn hfr ?_ ?_ hcls
  · intro m hm
    have hmem : a.instC (sigSyms T.sig) ρ ∈ dg.nodes[k - 1].premises ++ dg.nodes[k - 1].actions ++
        dg.nodes[k - 1].conclusions := by
      simp only [List.mem_append]; exact .inl (.inr ha')
    exact ⟨hM.built _ (List.getElem_mem hlen) _ hmem m hm,
      hM.normal.n1 _ (List.getElem_mem hlen) _ hmem m hm⟩
  · intro t ht
    exact normalTerm_sound hM hfr (hirr t ht)

/-- **The witness of a premise of the graph**: the source of the edge into it is an instance
    of a rule with a conclusion that is the premise's fact (DG1, DG2). -/
theorem prem_witness {T : Theory} {dg : DGraph FN PN} (hdg : dg.NormalMod ND T) {k v : Nat}
    {fi : SFact FN PN} (hprem : dg.prem (k, v) = some fi) :
    ∃ (k' u : Nat) (g' : GInst FN PN), ((k', u), (k, v)) ∈ dg.edges ∧
      k' < k ∧ dg.nodes[k']? = some g' ∧ ∃ (ri : Nat) (r : NRule), (dgRules ND T)[ri]? = some r ∧
      ∃ ρ : Semantics.GSubst FN PN, ρ.RespectsSorts T.sig ∧ g' = r.instC (sigSyms T.sig) ρ ∧
      ∃ c : Semantics.Fact TheoryTerm, r.rule.conclusions[u]? = some c ∧
        c.instC (sigSyms T.sig) ρ = fi := by
  obtain ⟨e, he, he2⟩ := hdg.dg2 _ _ hprem
  obtain ⟨hlt, f', hc, hp⟩ := hdg.dg1 e he
  rw [he2, hprem] at hp
  cases hp
  obtain ⟨⟨k', u⟩, e2⟩ := e
  simp only at he2 hlt hc
  subst he2
  simp only [DGraph.conc, Option.bind_eq_some_iff] at hc
  obtain ⟨g', hg', hcu⟩ := hc
  obtain ⟨r, hr, ρ, hρ, hgr⟩ := hdg.inst _ (List.mem_of_getElem? hg')
  obtain ⟨ri, hri⟩ := mem_dgRules_index hr
  refine ⟨k', u, g', he, hlt, hg', ri, r, hri, ρ, hρ, hgr, ?_⟩
  rw [hgr] at hcu
  simp only [NRule.instC, List.getElem?_map, Option.map_eq_some_iff] at hcu
  obtain ⟨c, hc, hce⟩ := hcu
  exact ⟨c, hc, hce⟩

/-- **The witness of a premise of a node of a system**, in the graph of a model. -/
theorem premise_witness {T : Theory} {Γ : System} {dg : DGraph FN PN} {θ : Valuation FN PN}
    (hM : Model ND T Γ dg θ) {n : Node} (hn : n ∈ Γ.nodes) {v : Nat} {f : Semantics.Fact TheoryTerm}
    (hf : n.premises[v]? = some f) :
    ∃ k : Nat, AtNode θ n.id k ∧ ∃ (k' u : Nat) (g' : GInst FN PN), ((k', u), (k, v)) ∈ dg.edges ∧
      k' < k ∧ dg.nodes[k']? = some g' ∧ ∃ (ri : Nat) (r : NRule), (dgRules ND T)[ri]? = some r ∧
      ∃ ρ : Semantics.GSubst FN PN, ρ.RespectsSorts T.sig ∧ g' = r.instC (sigSyms T.sig) ρ ∧
      ∃ c : Semantics.Fact TheoryTerm, r.rule.conclusions[u]? = some c ∧
        c.instC (sigSyms T.sig) ρ = f.instC (sigSyms T.sig) θ.msg := by
  obtain ⟨k, hk, hg⟩ := hM.holds.nodes n hn
  exact ⟨k, hk, prem_witness hM.normal
    (by simp [DGraph.prem, hg, Node.inst, List.getElem?_map, hf])⟩

/-! ## Unifying two facts in a system -/

/-- The equations between the arguments of two facts, if their names, kinds and arities
    agree. -/
def factEqs (f1 f2 : Semantics.Fact TheoryTerm) : Option Eqs :=
  if f1.name = f2.name ∧ f1.persistent = f2.persistent ∧ f1.args.length = f2.args.length then
    some (f1.args.zip f2.args) else none

/-- Two facts with equal instances (each under its own valuation) have equations: their
    names, kinds and arities agree. -/
theorem factEqs_of_instC_eq {S : ACSyms} {f1 f2 : Semantics.Fact TheoryTerm}
    {ρ θ : Semantics.GSubst FN PN} (h : f1.instC S ρ = f2.instC S θ) :
    factEqs f1 f2 = some (f1.args.zip f2.args) := by
  simp only [Semantics.Fact.instC, Semantics.Fact.mk.injEq] at h
  obtain ⟨hname, hpers, hargs⟩ := h
  have hlen : f1.args.length = f2.args.length := by
    simpa using congrArg List.length hargs
  simp [factEqs, hname, hpers, hlen]

/-- The variables bound by a guarded formula are exactly those in its quantifier
    blocks. Test them without constructing the corresponding formula tree. -/
def GF.checkBound (test : QVar → Bool) : GF → Bool
  | .ato _ => true
  | .disj gs | .conj gs => gs.all fun g => g.checkBound test
  | .guarded _ xs _ b => xs.all test && b.checkBound test

theorem GF.checkBound_iff (g : GF) (m : Var → Bool) (t : TimepointVar → Bool) :
    g.checkBound (fun | .msg x => m x | .time i => t i) = true ↔
    (∀ x ∈ g.toFormula.binders, m x = true) ∧ (∀ i ∈ g.toFormula.tbinders, t i = true) := by
  induction g using GF.ind' with
  | hato a =>
    cases a <;> simp [GF.checkBound, GF.toFormula, GAtom.toFormula, Formula.binders, Formula.tbinders]
  | hdisj gs ih | hconj gs ih =>
    simp only [GF.checkBound, List.all_eq_true, GF.toFormula, bigOr, bigAnd]
    revert ih
    induction gs with
    | nil => simp [Formula.binders, Formula.tbinders]
    | cons g gs h =>
      intro ih
      have he := ih g (by simp)
      have ht := h (fun x hx => ih x (List.mem_cons_of_mem _ hx))
      simp only [List.map_cons, List.foldr_cons, Formula.binders, Formula.tbinders,
        List.forall_mem_cons, List.forall_mem_append, he, ht]
      grind only
  | hg q xs guards b ih =>
    have empty : (bigAnd (guards.map GAtom.toFormula)).binders = [] ∧
        (bigAnd (guards.map GAtom.toFormula)).tbinders = [] := by
      induction guards with
      | nil => simp [bigAnd, Formula.binders, Formula.tbinders]
      | cons a as ih =>
        cases a <;> simp [bigAnd, GAtom.toFormula, Formula.binders, Formula.tbinders] at ih ⊢ <;> exact ih
    simp only [GF.checkBound, Bool.and_eq_true, ih]
    cases q <;> induction xs with
    | nil => simp [GF.toFormula, qPrefix, Formula.binders, Formula.tbinders, empty]
    | cons x xs h =>
      cases x <;> simp only [GF.toFormula, qPrefix, List.foldr_cons, Formula.binders, Formula.tbinders,
        List.forall_mem_cons, List.all_cons, Bool.and_eq_true] at h ⊢ <;> grind only

/-- A formula may bind a name in the image only if the substitution leaves it unchanged. -/
private def preservesFormulas (gs : List GF) (σ : Subst) :=
  gs.all fun g => capFree σ g.toFormula || decide (g.substF σ.app = g)

/-- Only binders can capture an image. Collect the image variables once per
    unifier and inspect the quantifier blocks directly. -/
private def checkCapture (gs : List GF) (σ : Subst) :=
  if σ.isEmpty then true else
    let vars := σ.flatMap (·.2.vars)
    gs.all fun g => g.checkBound (fun | .msg x => !vars.contains x | .time _ => true) ||
      decide (g.substF σ.app = g)

@[csimp] private theorem checkCapture_eq : preservesFormulas = checkCapture := by
  funext gs σ
  simp only [preservesFormulas, checkCapture]
  split
  · rename_i h
    simp [List.isEmpty_iff.mp h, capFree]
  · apply Bool.eq_iff_iff.mpr
    simp only [List.all_eq_true, Bool.or_eq_true, GF.checkBound_iff, capFree, Bool.not_eq_true',
      Bool.eq_false_iff, List.contains_iff_mem, List.mem_flatMap]
    simp

/-- Apply a continuation to each capture-free unifier. The builder can retain
    the substitution along with the system it produces. -/
def unifyInWith {α : Type} (emit : System → Subst → α) (U : Unifier) (Γ : System) (f1 f2 : Semantics.Fact TheoryTerm) :
    Option (List α) :=
  match factEqs f1 f2 with
  | none => some []
  | some E =>
    match U.run Γ.varsM E with
    | some σs =>
      if σs.all (preservesFormulas Γ.formulas) then
        some (σs.map (emit Γ))
      else none
    | none => none

/-- Unify two facts with the given unifier and apply each unifier of its answer to the
    system: the systems after the unifiers (none if the facts cannot be equal), or `none` if
    the checker cannot tell (the unifier fails, or a unifier would capture a bound
    variable). -/
def unifyIn := unifyInWith System.applySubst

theorem zip_of_map_eq {α β : Type} {f : α → β} :
    ∀ {l1 l2 : List α}, l1.map f = l2.map f → ∀ p ∈ l1.zip l2, f p.1 = f p.2
  | [], _, _, p, hp => by simp at hp
  | _ :: _, [], _, p, hp => by simp at hp
  | a :: l1, b :: l2, h, p, hp => by
    simp only [List.map_cons, List.cons.injEq] at h
    simp only [List.zip_cons_cons, List.mem_cons] at hp
    rcases hp with rfl | hp
    · exact h.1
    · exact zip_of_map_eq h.2 p hp

private theorem satFactEqs {sig : Signature} {f₁ f₂ : Semantics.Fact TheoryTerm}
    {θ : Semantics.GSubst FN PN} (heq : f₁.instC (sigSyms sig) θ = f₂.instC (sigSyms sig) θ) :
    SatEqsMod sig.acEquations θ (f₁.args.zip f₂.args) := by
  simp only [Semantics.Fact.instC, Semantics.Fact.mk.injEq] at heq
  exact fun p hp => (cn_eq_iff (sigAxioms sig)).1 (zip_of_map_eq heq.2.2 p hp)

/-- To rule out equality we need only an empty answer. No substitution
is applied to the system, so there are no system variables to retain.
An inconclusive unification leaves equality possible. -/
def factsDisjoint (U : Unifier) (a b : Semantics.Fact TheoryTerm) : Bool :=
  match factEqs a b with
  | none => true
  | some E => (U.run ([] : List Var) E).any List.isEmpty

theorem factsDisjoint_sound {sig : Signature} {U : Unifier} {a b : Semantics.Fact TheoryTerm}
    {θ : Semantics.GSubst FN PN} (hs : θ.RespectsSorts sig) (hU : U.Sound FN PN sig)
    (h : factsDisjoint U a b) : a.instC (sigSyms sig) θ ≠ b.instC (sigSyms sig) θ := by
  intro heq
  simp only [factsDisjoint, factEqs_of_instC_eq heq, Option.any_eq_true, List.isEmpty_iff] at h
  obtain ⟨_,hr,rfl⟩ := h
  obtain ⟨_,hm,_⟩ := hU [] _ [] hr θ hs (satFactEqs heq)
  cases hm

/-- **Unifying two facts that a model makes equal keeps the model**, for one of the unifiers
    and a new valuation with the same timepoints. -/
theorem unifyIn_sound {T : Theory} {Γ : System} {dg : DGraph FN PN} {θ : Valuation FN PN}
    {U : Unifier} (hM : Model ND T Γ dg θ) (hU : U.Sound FN PN T.sig)
    {f1 f2 : Semantics.Fact TheoryTerm}
    (heq : f1.instC (sigSyms T.sig) θ.msg = f2.instC (sigSyms T.sig) θ.msg) {res : List System}
    (h : unifyIn U Γ f1 f2 = some res) :
    ∃ Γ' ∈ res, ∃ θ' : Valuation FN PN, Model ND T Γ' dg θ' ∧ θ'.time = θ.time ∧
      Γ'.iface.val (sigSyms T.sig) θ' = Γ.iface.val (sigSyms T.sig) θ := by
  have hE := factEqs_of_instC_eq heq
  have hsat := satFactEqs heq
  unfold unifyIn unifyInWith at h
  rw [hE] at h
  simp only at h
  split at h
  · rename_i σs hrun
    split at h
    · rename_i hcap
      cases h
      obtain ⟨σ, hσ, hmod⟩ := Model.unify hM (hU _ _ _ hrun) (fun x hx => hx) hsat
      obtain ⟨θ', hM', ht, hι⟩ := hmod (fun g hg => by
        rcases Bool.or_eq_true _ _ ▸ List.all_eq_true.1 (List.all_eq_true.1 hcap σ hσ) g hg with hc | hc
        · exact .inl (noCap_of_capFree hc)
        · exact .inr (of_decide_eq_true hc))
      exact ⟨_, List.mem_map.2 ⟨σ, hσ, rfl⟩, θ', hM', ht, hι⟩
    · cases h
  · cases h

end Tamarin.Cert
