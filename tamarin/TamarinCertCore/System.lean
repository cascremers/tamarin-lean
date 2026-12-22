/-
  Constraint systems, their models, and the checker.

  A constraint system mirrors (part of) Tamarin's `System` (`Theory/Constraint/System.hs`):
  node constraints `i : ri` with rule instances over variables, edges `(i, u) ↣ (j, v)`,
  deconstruction chains `(i, u) ⇢ (j, v)`, orderings `i ⋖ j`, and trace formulas
  ([Meier] §8.2.2 and §8.4.3, [CSF] §VI-B). A model is a normal dependency graph of the
  theory modulo the axioms of its AC and commutative symbols (`DGraph.NormalMod`), admitted
  by its restrictions, and a valuation that respects sorts, takes values in normal form
  modulo the axioms, and satisfies every constraint; a node constraint denotes the node made
  of the canonical representatives of its instance (`Node.inst`). Node variable `i` denotes the node at timepoint
  `θ(i)`, i.e. the `k`-th node when `θ(i) = k + 1` (the book counts trace positions from 1).

  A proof step reduces a system to a list of cases; it is *complete* if every model of the
  system extends to a model of some case ([Meier] calls this completeness; it is all a
  verification needs). A certificate is a tree of steps with contradictions
  at its leaves. `checkWith` checks a certificate given functions that apply steps and
  detect contradictions; `checkWith_sound` shows that a checked certificate leaves no
  model, provided every step is complete and every contradiction has no model. These two
  provisos are proven once per kind of step (later modules).

  `noCounterexampleMod_of_noModel_ofGFs` (`Cert/Reuse.lean`) starts the chain: if the system
  made of the negated lemma and of valid formulas has no model, no normal dependency graph
  is a counterexample (`Cert/DGraph.lean`). Its proof normalises the valuation
  (`EqFacts.normalVal`); that normal forms exist is one of the facts about the equational
  theory that the checker's proofs take as a hypothesis (`EqFacts`).
-/
import TamarinCertCore.GuardedSat

namespace Tamarin.Cert

open Tamarin.Semantics

set_option linter.unusedSimpArgs false

/-! ## Constraint systems -/

/-- A node constraint `i : ri`: a node variable and a rule instance over variables. -/
structure Node where
  id : TimepointVar
  ref : RuleRef
  premises : List (Semantics.Fact TheoryTerm)
  actions : List (Semantics.Fact TheoryTerm)
  conclusions : List (Semantics.Fact TheoryTerm)
  deriving Repr, DecidableEq

/-- A conclusion or premise: a node variable and an index (from 0). -/
abbrev NodePos := TimepointVar × Nat

/-- An alternative of a pending disjunction of substitutions: pairs of a term over the
    system's variables and a term over variables local to the alternative. -/
abbrev Alt := List (TheoryTerm × TheoryTerm)

/-- A pending disjunction of substitutions (Tamarin's equation store keeps the variants of a
    rule instance, and the unifiers of an equation, as such): its alternatives, and a number
    by which certificate steps name it. -/
structure Disj where
  id : Nat
  alts : List Alt
  deriving Repr, DecidableEq

/-- The interface of a constraint system: terms and node variables that are no constraints,
    whose values the steps keep (`Complete`). The steps substitute and rename them with the
    system, and no step takes one of their variables for a new name. The goal of a source's
    derivation is the interface of its systems (`Cert/Source.lean`). -/
structure Iface where
  tms : List TheoryTerm := []
  tps : List TimepointVar := []
  deriving Repr, DecidableEq

/-- A constraint system. -/
structure System where
  nodes : List Node := []
  /-- Edges from a conclusion to a premise. -/
  edges : List (NodePos × NodePos) := []
  /-- Deconstruction chains from a `KD` conclusion to a premise. -/
  chains : List (NodePos × NodePos) := []
  /-- Orderings `i ⋖ j`. -/
  less : List (TimepointVar × TimepointVar) := []
  /-- Guarded formulas, as Tamarin keeps them (`Cert/Guarded.lean`). -/
  formulas : List GF := []
  /-- Pending disjunctions of substitutions. -/
  disjs : List Disj := []
  /-- The interface (no constraint: `System.Holds` does not read it). -/
  iface : Iface := {}
  deriving Repr

/-! ## Semantics -/

variable {FN PN : Type} [PubConst PN]

/-- The node variable `i` denotes node `k`, at timepoint `k + 1`. -/
def AtNode (θ : Valuation FN PN) (i : TimepointVar) (k : Nat) : Prop :=
  θ.time i = ((k + 1 : Nat) : Rat)

/-- The ground instance of a node constraint, with canonical representatives modulo the
    axioms of the symbols `S` (`Fact.instC`, `Cert/DGraph.lean`). -/
noncomputable def Node.inst (S : ACSyms) (θ : Semantics.GSubst FN PN) (n : Node) : GInst FN PN :=
  ⟨n.ref, n.premises.map (·.instC S θ), n.actions.map (·.instC S θ), n.conclusions.map (·.instC S θ)⟩

/-- The deconstruction chain relation ([Meier] §8.4.2, [CSF] §V-C): `c ⇢ p` if `c` is a
    `KD` conclusion with an edge to `p`, or with an edge to the first premise of a node
    `j` whose first conclusion starts a chain to `p`. Every KD premise can be reached
    this way (`kd_chain`), even when the same rule has another KD premise, as in
    bilinear pairing. Those premises have their own chains. -/
inductive DGraph.Chain (dg : DGraph FN PN) : Nat × Nat → Nat × Nat → Prop
  | edge {c p : Nat × Nat} {m : Msg FN PN} : dg.conc c = some ⟨"KD", true, [m]⟩ →
      (c, p) ∈ dg.edges → DGraph.Chain dg c p
  | step {c p : Nat × Nat} {j : Nat} {m : Msg FN PN} : dg.conc c = some ⟨"KD", true, [m]⟩ →
      (c, (j, 0)) ∈ dg.edges → DGraph.Chain dg (j, 0) p → DGraph.Chain dg c p

/-- An alternative holds under a valuation of the system's variables: some sort-respecting
    valuation of its local variables, with values in normal form for those that occur, makes
    every pair equal modulo the axioms. -/
def Alt.Holds (sig : Signature) (θ : Semantics.GSubst FN PN) (A : Alt) : Prop :=
  ∃ ρ : Semantics.GSubst FN PN, ρ.RespectsSorts sig ∧
    (∀ p ∈ A, ∀ y ∈ p.2.vars, IrreducibleMod sig.acEquations sig.rewriteRules (ρ y)) ∧
    ∀ p ∈ A, Semantics.EqE sig.acEquations (p.1.inst θ) (p.2.inst ρ)

/-- A system holds in a dependency graph under a valuation ([Meier] §8.2.2: `(dg, θ) ⊫ Γ`).
    Formulas are evaluated on the graph's trace modulo the equations of `sig`. -/
structure System.Holds (dg : DGraph FN PN) (sig : Signature) (θ : Valuation FN PN)
    (Γ : System) : Prop where
  nodes : ∀ n ∈ Γ.nodes, ∃ k, AtNode θ n.id k ∧ dg.nodes[k]? = some (n.inst (sigSyms sig) θ.msg)
  edges : ∀ e ∈ Γ.edges, ∃ k l, AtNode θ e.1.1 k ∧ AtNode θ e.2.1 l ∧
    ((k, e.1.2), (l, e.2.2)) ∈ dg.edges
  chains : ∀ e ∈ Γ.chains, ∃ k l, AtNode θ e.1.1 k ∧ AtNode θ e.2.1 l ∧
    dg.Chain (k, e.1.2) (l, e.2.2)
  less : ∀ p ∈ Γ.less, θ.time p.1 < θ.time p.2
  formulas : ∀ g ∈ Γ.formulas, Sat sig (dg.trace sig.equations) θ g.toFormula
  disjs : ∀ D ∈ Γ.disjs, ∃ A ∈ D.alts, A.Holds sig θ.msg

/-- A model of a system for a theory and the attacker's deduction `ND`: a normal dependency
    graph modulo the axioms, admitted by the restrictions, and a sort-respecting valuation with
    values in normal form modulo the axioms that satisfies the system. -/
structure Model (ND : NDSpec) (T : Theory) (Γ : System) (dg : DGraph FN PN) (θ : Valuation FN PN) :
    Prop where
  normal : dg.NormalMod ND T
  built : dg.Built T.sig
  admits : T.Admits (dg.trace T.sig.equations)
  sorts : θ.RespectsSorts T.sig
  nf : ∀ x, IrreducibleMod T.sig.acEquations T.sig.rewriteRules (θ.msg x)
  holds : Γ.Holds dg T.sig θ

variable (FN PN) in
/-- **What the checker's proofs need of the equational theory** of a signature, with rewrite
    rules `R = sig.rewriteRules` and axioms `AC = sig.acEquations`:
    * normal forms over the signature are unique modulo the axioms (`UniqueNF`,
      `Cert/AC/Normal.lean`, for the messages over the signature);
    * every message of a sort is equal modulo the equations to a normal form of that sort;
    * a term built from irreducible symbols has a normal value under a normal valuation;
    * the value of a declared term is a message over the signature;
    * the canonical representative of a message over the signature is one.
    `EqFacts.of_sigCert` (`Cert/Check.lean`) proves them for the signatures without AC and
    commutative symbols of `sigCertOk` with confluent equations. -/
structure EqFacts (sig : Signature) : Prop where
  uniqueNF : ∀ a b : Msg FN PN, a.Built sig → b.Built sig →
    IrreducibleMod sig.acEquations sig.rewriteRules a →
    IrreducibleMod sig.acEquations sig.rewriteRules b →
    Semantics.EqE (sig.rewriteRules ++ sig.acEquations) a b → Semantics.EqE sig.acEquations a b
  normalise : ∀ (x : Var) (m : Msg FN PN), InDomain sig x.sort m →
    ∃ m' : Msg FN PN, InDomain sig x.sort m' ∧ Semantics.EqE sig.equations m m' ∧
      IrreducibleMod sig.acEquations sig.rewriteRules m'
  instNormal : ∀ θ : Semantics.GSubst FN PN,
    (∀ x, IrreducibleMod sig.acEquations sig.rewriteRules (θ x)) →
    ∀ t : TheoryTerm, Term.irreducible sig t = true →
      IrreducibleMod sig.acEquations sig.rewriteRules (t.inst θ)
  declaredBuilt : ∀ θ : Semantics.GSubst FN PN, θ.RespectsSorts sig →
    ∀ t : TheoryTerm, Term.declared sig t = true → (t.inst θ).Built sig
  cnBuilt : ∀ m : Msg FN PN, m.Built sig → (cn (sigSyms sig) m).Built sig

/-- `EqFacts.uniqueNF` for equality modulo the theory's equations `sig.equations`, which generate
    the same congruence as the rewrite rules with the axioms (`Signature.eqE_iff_completed`). -/
theorem EqFacts.uniqueNF_eqs {sig : Signature} (h : EqFacts FN PN sig) (a b : Msg FN PN)
    (ha : a.Built sig) (hb : b.Built sig) (hia : IrreducibleMod sig.acEquations sig.rewriteRules a)
    (hib : IrreducibleMod sig.acEquations sig.rewriteRules b) (hab : Semantics.EqE sig.equations a b) :
    Semantics.EqE sig.acEquations a b :=
  h.uniqueNF a b ha hb hia hib (Signature.eqE_iff_completed.1 hab)

/-- **The check on the rules of the dependency graphs**: the terms of the theory's rules and
    of the attacker's rules use declared symbols. -/
def rulesDeclared (ND : NDSpec) (T : Theory) : Bool :=
  (dgRules ND T).all fun r => (r.rule.premises ++ r.rule.actions ++ r.rule.conclusions).all fun f =>
    f.args.all (Term.declared T.sig)

/-- **The messages of a dependency graph are messages over the signature**, if the terms of
    its rules use declared symbols: its nodes are instances under valuations that respect
    sorts. -/
theorem DGraph.built_of_declared {ND : NDSpec} {T : Theory} (hfr : EqFacts FN PN T.sig)
    (hd : rulesDeclared ND T = true) {dg : DGraph FN PN} (hdg : dg.IsDGMod ND T) : dg.Built T.sig := by
  intro g hg fa hfa m hm
  obtain ⟨r, hr, θ, hθ, rfl⟩ := hdg.inst g hg
  simp only [rulesDeclared, List.all_eq_true] at hd
  have key : ∀ f ∈ r.rule.premises ++ r.rule.actions ++ r.rule.conclusions,
      ∀ m ∈ (f.instC (sigSyms T.sig) θ).args, m.Built T.sig := by
    intro f hf m hm
    simp only [Semantics.Fact.instC, List.mem_map] at hm
    obtain ⟨t, ht, rfl⟩ := hm
    exact hfr.cnBuilt _ (hfr.declaredBuilt θ hθ t (hd r hr f hf t ht))
  simp only [NRule.instC, List.mem_append, List.mem_map] at hfa
  rcases hfa with (⟨f, hf, rfl⟩ | ⟨f, hf, rfl⟩) | ⟨f, hf, rfl⟩
  · exact key f (by simp [hf]) m hm
  · exact key f (by simp [hf]) m hm
  · exact key f (by simp [hf]) m hm

/-- **A term that a step compares modulo the equations**: it has no reducible symbol, so its
    value under a normal valuation is in normal form, and its symbols are declared, so its
    value is a message over the signature. -/
def termOk (sig : Signature) (t : TheoryTerm) : Bool :=
  Term.irreducible sig t && Term.declared sig t

theorem termOk_irr {sig : Signature} {t : TheoryTerm} (h : termOk sig t = true) :
    Term.irreducible sig t = true := by
  simp only [termOk, Bool.and_eq_true] at h; exact h.1

theorem termOk_decl {sig : Signature} {t : TheoryTerm} (h : termOk sig t = true) :
    Term.declared sig t = true := by
  simp only [termOk, Bool.and_eq_true] at h; exact h.2

variable (FN PN) in
/-- A system has no model. -/
def NoModel (ND : NDSpec) (T : Theory) (Γ : System) : Prop :=
  ∀ (dg : DGraph FN PN) (θ : Valuation FN PN), ¬ Model ND T Γ dg θ

/-- The value of an interface: the canonical representatives of its terms' instances, and
    the timepoints of its node variables. -/
noncomputable def Iface.val (S : ACSyms) (θ : Valuation FN PN) (ι : Iface) :
    List (Msg FN PN) × List Rat :=
  (ι.tms.map (fun t => cn S (t.inst θ.msg)), ι.tps.map θ.time)

variable (FN PN) in
/-- A step from `Γ` to the cases `Γs` is complete: for every model `(dg, θ)` of `Γ` there
    are a case `Γ'` and a valuation `θ'` such that `(dg, θ')` is a model of `Γ'` and the value
    of `Γ'`'s interface under `θ'` is the value of `Γ`'s interface under `θ` (`Iface.val`:
    the canonical representatives modulo the axioms of the terms' instances, the node
    variables' timepoints). Nothing else
    relates `θ'` to `θ`. -/
def Complete (ND : NDSpec) (T : Theory) (Γ : System) (Γs : List System) : Prop :=
  ∀ (dg : DGraph FN PN) (θ : Valuation FN PN), Model ND T Γ dg θ →
    ∃ Γ' ∈ Γs, ∃ θ' : Valuation FN PN, Model ND T Γ' dg θ' ∧
      Γ'.iface.val (sigSyms T.sig) θ' = Γ.iface.val (sigSyms T.sig) θ

/-! ## Certificates and the generic checker -/

/-- A certificate: steps with one subtree per case, and contradictions at the leaves. `S`
    and `C` describe steps and contradictions (with their parameters). -/
inductive CertTree (S C : Type) where
  | step (s : S) (cs : List (CertTree S C))
  | leaf (c : C)

section Check

variable {S C : Type} (apply : S → System → Option (List System)) (contra : C → System → Bool)

mutual
/-- Check a certificate for a system: apply each step, then check one subtree per case. -/
def checkWith : CertTree S C → System → Bool
  | .leaf c, Γ => contra c Γ
  | .step s cs, Γ =>
    match apply s Γ with
    | some Γs => checkAll cs Γs
    | none => false

/-- Check the subtrees against the cases, one by one. -/
def checkAll : List (CertTree S C) → List System → Bool
  | [], [] => true
  | t :: ts, Γ :: Γs => checkWith t Γ && checkAll ts Γs
  | _, _ => false
end

section Generic

/-! The soundness of the checker for any notion of model `M` (a predicate on a system, a
    dependency graph and a valuation) whose steps keep a model and whose contradictions have
    none. `Model ND T` is the one of the checker (`checkWith_sound` below); the induction's
    step case uses a stronger one (`ModelL`, `Cert/LastSteps.lean`). -/

variable {M : System → DGraph FN PN → Valuation FN PN → Prop}
  (happlyM : ∀ s Γ Γs, apply s Γ = some Γs → ∀ dg θ, M Γ dg θ → ∃ Γ' ∈ Γs, ∃ θ', M Γ' dg θ')
  (hcontraM : ∀ c Γ, contra c Γ = true → ∀ dg θ, ¬ M Γ dg θ)

set_option linter.unusedSectionVars false in
include happlyM hcontraM in
mutual
/-- **Soundness of the checker for a notion of model.** A checked certificate leaves no
    model. -/
theorem checkWith_soundM : ∀ (t : CertTree S C) (Γ : System),
    checkWith apply contra t Γ = true → ∀ dg θ, ¬ M Γ dg θ
  | .leaf c, Γ, h => hcontraM c Γ h
  | .step s cs, Γ, h => by
    simp only [checkWith] at h
    split at h
    · rename_i Γs hs
      intro dg θ hm
      obtain ⟨Γ', hΓ', θ', hm'⟩ := happlyM s Γ Γs hs dg θ hm
      exact checkAll_soundM cs Γs h Γ' hΓ' dg θ' hm'
    · cases h

theorem checkAll_soundM : ∀ (ts : List (CertTree S C)) (Γs : List System),
    checkAll apply contra ts Γs = true → ∀ Γ ∈ Γs, ∀ dg θ, ¬ M Γ dg θ
  | [], [], _ => by intro Γ h; cases h
  | t :: ts, Γ :: Γs, h => by
    simp only [checkAll, Bool.and_eq_true] at h
    intro Γ' hΓ'
    rcases List.mem_cons.1 hΓ' with rfl | hΓ'
    · exact checkWith_soundM t Γ' h.1
    · exact checkAll_soundM ts Γs h.2 Γ' hΓ'
  | [], _ :: _, h => by simp [checkAll] at h
  | _ :: _, [], h => by simp [checkAll] at h
end

end Generic

variable {ND : NDSpec} {T : Theory}
  (happly : ∀ s Γ Γs, apply s Γ = some Γs → Complete FN PN ND T Γ Γs)
  (hcontra : ∀ c Γ, contra c Γ = true → NoModel FN PN ND T Γ)

set_option linter.unusedSectionVars false in
include happly hcontra in
/-- **Soundness of the checker.** A checked certificate leaves no model: the instance of
    `checkWith_soundM` for the checker's models. -/
theorem checkWith_sound : ∀ (t : CertTree S C) (Γ : System),
    checkWith apply contra t Γ = true → NoModel FN PN ND T Γ :=
  checkWith_soundM apply contra (M := Model ND T)
    (fun s Γ Γs hs dg θ hm => (happly s Γ Γs hs dg θ hm).imp fun _ ⟨h1, θ', h2, _⟩ => ⟨h1, θ', h2⟩)
    hcontra

set_option linter.unusedSectionVars false in
include happly hcontra in
theorem checkAll_sound : ∀ (ts : List (CertTree S C)) (Γs : List System),
    checkAll apply contra ts Γs = true → ∀ Γ ∈ Γs, NoModel FN PN ND T Γ :=
  checkAll_soundM apply contra (M := Model ND T)
    (fun s Γ Γs hs dg θ hm => (happly s Γ Γs hs dg θ hm).imp fun _ ⟨h1, θ', h2, _⟩ => ⟨h1, θ', h2⟩)
    hcontra

end Check

/-! ## Trees with open leaves -/

section Open

variable {S : Type} (apply : S → System → Option (List System))

mutual
/-- The open leaves of a tree of steps on a system: apply each step, then take the leaves of
    one subtree per case. A leaf of the tree leaves its system open. -/
def leavesWith : CertTree S Unit → System → Option (List System)
  | .leaf _, Γ => some [Γ]
  | .step s cs, Γ =>
    match apply s Γ with
    | some Γs => leavesAll cs Γs
    | none => none

/-- The open leaves of the subtrees on the cases, one by one. -/
def leavesAll : List (CertTree S Unit) → List System → Option (List System)
  | [], [] => some []
  | t :: ts, Γ :: Γs =>
    match leavesWith t Γ, leavesAll ts Γs with
    | some a, some b => some (a ++ b)
    | _, _ => none
  | _, _ => none
end

variable {ND : NDSpec} {T : Theory}
  (happly : ∀ s Γ Γs, apply s Γ = some Γs → Complete FN PN ND T Γ Γs)

set_option linter.unusedSectionVars false in
include happly in
mutual
/-- **A system is complete for the open leaves of a tree of complete steps.** -/
theorem leavesWith_complete : ∀ (t : CertTree S Unit) (Γ : System) (Ls : List System),
    leavesWith apply t Γ = some Ls → Complete FN PN ND T Γ Ls
  | .leaf _, Γ, Ls, h => by
    simp only [leavesWith, Option.some.injEq] at h
    subst h
    intro dg θ hM
    exact ⟨Γ, List.mem_singleton_self _, θ, hM, rfl⟩
  | .step s cs, Γ, Ls, h => by
    simp only [leavesWith] at h
    split at h
    · rename_i Γs hs
      intro dg θ hM
      obtain ⟨Γ', hΓ', θ', hM', hv⟩ := happly s Γ Γs hs dg θ hM
      obtain ⟨Δ, hΔ, θ'', hM'', hv'⟩ := leavesAll_complete cs Γs Ls h Γ' hΓ' dg θ' hM'
      exact ⟨Δ, hΔ, θ'', hM'', hv'.trans hv⟩
    · cases h

theorem leavesAll_complete : ∀ (ts : List (CertTree S Unit)) (Γs Ls : List System),
    leavesAll apply ts Γs = some Ls → ∀ Γ ∈ Γs, Complete FN PN ND T Γ Ls
  | [], [], _, _ => by intro Γ h; cases h
  | t :: ts, Γ :: Γs, Ls, h => by
    simp only [leavesAll] at h
    split at h
    · rename_i a b ha hb
      simp only [Option.some.injEq] at h
      subst h
      intro Γ' hΓ' dg θ hM
      rcases List.mem_cons.1 hΓ' with rfl | hΓ'
      · obtain ⟨Δ, hΔ, r⟩ := leavesWith_complete t Γ' a ha dg θ hM
        exact ⟨Δ, List.mem_append_left _ hΔ, r⟩
      · obtain ⟨Δ, hΔ, r⟩ := leavesAll_complete ts Γs b hb Γ' hΓ' dg θ hM
        exact ⟨Δ, List.mem_append_right _ hΔ, r⟩
    · cases h
  | [], _ :: _, _, h => by simp [leavesAll] at h
  | _ :: _, [], _, h => by simp [leavesAll] at h
end

end Open

/-! ## Satisfaction depends on values modulo `E` only -/

section Congr

variable {E : List Equation} {sig : Signature}

theorem eqE_app_map {θ θ' : Semantics.GSubst FN PN} (f : String) :
    ∀ (pre : List (Msg FN PN)) (args : List TheoryTerm),
      (∀ a ∈ args, Semantics.EqE E (a.inst θ) (a.inst θ')) →
      Semantics.EqE E (.app f (pre ++ args.map (·.inst θ))) (.app f (pre ++ args.map (·.inst θ')))
  | pre, [], _ => .refl _
  | pre, a :: args, h => by
    have h1 : Semantics.EqE E (.app f (pre ++ a.inst θ :: args.map (·.inst θ)))
        (.app f (pre ++ a.inst θ' :: args.map (·.inst θ))) := .cong f pre _ (h a (by simp))
    have h2 := eqE_app_map f (pre ++ [a.inst θ']) args (fun b hb => h b (by simp [hb]))
    simp only [List.map_cons]
    refine .trans h1 ?_
    simpa using h2

/-- Instances under pointwise `E`-equal valuations are `E`-equal. -/
theorem Term.inst_eqE {θ θ' : Semantics.GSubst FN PN} (h : ∀ x, Semantics.EqE E (θ x) (θ' x)) :
    ∀ t : TheoryTerm, Semantics.EqE E (t.inst θ) (t.inst θ') := by
  intro t
  induction t using Term.ind' with
  | hvar x => simpa [Term.inst_var, Term.inst_pub, Term.inst_app] using h x
  | hconst c => simp only [Term.inst_var, Term.inst_pub, Term.inst_app]; exact .refl _
  | happ f args ih =>
    simp only [Term.inst_var, Term.inst_pub, Term.inst_app]
    simpa using eqE_app_map (E := E) f [] args ih

theorem Term.inst_cls {θ θ' : Semantics.GSubst FN PN} (h : ∀ x, Semantics.EqE E (θ x) (θ' x)) (t : TheoryTerm) :
    (t.inst θ).cls E = (t.inst θ').cls E :=
  Quotient.sound (Term.inst_eqE h t)

theorem Fact.inst_congr {θ θ' : Semantics.GSubst FN PN} (h : ∀ x, Semantics.EqE E (θ x) (θ' x))
    (fa : Semantics.Fact TheoryTerm) : fa.inst E θ = fa.inst E θ' := by
  simp only [Semantics.Fact.inst]
  congr 1
  exact List.map_congr_left (fun t _ => Term.inst_cls h t)

omit [PubConst PN] in
/-- The subterm relation compares normal forms, so it does not tell `E`-equal messages apart. -/
theorem subterm_congr {a a' b b' : Msg FN PN}
    (ha : Semantics.EqE sig.equations a a') (hb : Semantics.EqE sig.equations b b') :
    Subterm sig a b ↔
      Subterm sig a' b' := by
  have key : ∀ {x x' n : Msg FN PN}, Semantics.EqE sig.equations x x' →
      IsNormalFormOf sig x n →
      IsNormalFormOf sig x' n :=
    fun hx ⟨h1, h2, h3⟩ => ⟨h1, .trans (.symm hx) h2, h3⟩
  constructor
  · rintro ⟨s', t', hs, ht, hsub⟩; exact ⟨s', t', key ha hs, key hb ht, hsub⟩
  · rintro ⟨s', t', hs, ht, hsub⟩; exact ⟨s', t', key (.symm ha) hs, key (.symm hb) ht, hsub⟩

/-- Satisfaction is invariant under replacing message values by `E`-equal ones. -/
theorem Sat_congr (tr : Trace FN PN sig.equations) (φ : Formula) :
    ∀ θ θ' : Valuation FN PN, (∀ x, Semantics.EqE sig.equations (θ.msg x) (θ'.msg x)) → θ.time = θ'.time →
      (Sat sig tr θ φ ↔ Sat sig tr θ' φ) := by
  induction φ with
  | action fa i =>
    intro θ θ' hm ht
    simp only [Sat, Fact.inst_congr hm fa, ht]
  | tless i j => intro θ θ' _ ht; simp only [Sat, ht]
  | teq i j => intro θ θ' _ ht; simp only [Sat, ht]
  | eq s t =>
    intro θ θ' hm _
    simp only [Sat, ← Msg.cls_eq_iff, Term.inst_cls hm s, Term.inst_cls hm t]
  | subterm s t =>
    intro θ θ' hm _
    simp only [Sat]
    exact subterm_congr (Term.inst_eqE hm s) (Term.inst_eqE hm t)
  | true => intro _ _ _ _; simp [Sat]
  | false => intro _ _ _ _; simp [Sat]
  | not g ih => intro θ θ' hm ht; simp only [Sat, ih θ θ' hm ht]
  | and g h ihg ihh => intro θ θ' hm ht; simp only [Sat, ihg θ θ' hm ht, ihh θ θ' hm ht]
  | or g h ihg ihh => intro θ θ' hm ht; simp only [Sat, ihg θ θ' hm ht, ihh θ θ' hm ht]
  | imp g h ihg ihh => intro θ θ' hm ht; simp only [Sat, ihg θ θ' hm ht, ihh θ θ' hm ht]
  | iff g h ihg ihh => intro θ θ' hm ht; simp only [Sat, ihg θ θ' hm ht, ihh θ θ' hm ht]
  | all x g ih =>
    intro θ θ' hm ht
    cases x with
    | msg x =>
      simp only [Sat]
      refine forall_congr' (fun u => imp_congr_right (fun _ => ih _ _ ?_ ht))
      intro y; simp only [Valuation.updMsg]; split
      · exact .refl _
      · exact hm y
    | time i =>
      simp only [Sat]
      refine forall_congr' (fun q => ih _ _ hm ?_)
      simp only [Valuation.updTime, ht]
  | ex x g ih =>
    intro θ θ' hm ht
    cases x with
    | msg x =>
      simp only [Sat]
      refine exists_congr (fun u => and_congr_right (fun _ => ih _ _ ?_ ht))
      intro y; simp only [Valuation.updMsg]; split
      · exact .refl _
      · exact hm y
    | time i =>
      simp only [Sat]
      refine exists_congr (fun q => ih _ _ hm ?_)
      simp only [Valuation.updTime, ht]

end Congr

/-- **A valuation that respects sorts is, modulo the equations, one with values in normal form
    modulo the axioms.** -/
theorem EqFacts.normalVal {sig : Signature} (h : EqFacts FN PN sig) {θ : Valuation FN PN}
    (hθ : θ.RespectsSorts sig) : ∃ θ' : Valuation FN PN, θ'.time = θ.time ∧ θ'.RespectsSorts sig ∧
      (∀ x, Semantics.EqE sig.equations (θ.msg x) (θ'.msg x)) ∧
      ∀ x, IrreducibleMod sig.acEquations sig.rewriteRules (θ'.msg x) := by
  have hx : ∀ x : Var, ∃ m' : Msg FN PN, InDomain sig x.sort m' ∧
      Semantics.EqE sig.equations (θ.msg x) m' ∧ IrreducibleMod sig.acEquations sig.rewriteRules m' :=
    fun x => h.normalise x _ (hθ x)
  refine ⟨⟨fun x => Classical.choose (hx x), θ.time⟩, rfl, ?_, ?_, ?_⟩
  · intro x; exact (Classical.choose_spec (hx x)).1
  · intro x; exact (Classical.choose_spec (hx x)).2.1
  · intro x; exact (Classical.choose_spec (hx x)).2.2

/-! ## The initial system -/

section Initial

variable [DecidableEq FN] [DecidableEq PN]

omit [PubConst PN] in
theorem nf_fresh (R : List Equation) (n : FN) : nf R (.fresh n : Msg FN PN) = .fresh n := by
  simp [nf]

omit [PubConst PN] in
theorem nf_pub (R : List Equation) (p : PN) : nf R (.pub p : Msg FN PN) = .pub p := by
  simp [nf]

omit [PubConst PN] in
theorem eqE_nf (R : List Equation) (t : Msg FN PN) : Semantics.EqE R t (nf R t) :=
  (TamarinDyLean.eqE_iff R).2 (Tamarin.EqE.of_steps (nf_steps R t))

end Initial

end Tamarin.Cert
