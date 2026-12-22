/-
  Certifying Tamarin's proofs, theories with C and AC symbols: the unifier that the checker is
  given, its contract, and what a step does with its answer.

  The checker unifies terms through a function that it is given (`Unifier`): from the
  variables of the constraint system and a list of equations it computes a list of
  substitutions, or fails. Its contract (`Unifier.Sound`) is that the list is a complete set
  of unifiers modulo the axioms, for valuations (what the completeness of a step needs):

  * `SatEqsMod AC θ E`: the valuation `θ` makes the two sides of every equation of `E` equal
    modulo the axioms;
  * `CompleteUnifiers sig AC keep E σs`: for every valuation `θ` that respects sorts and
    satisfies `E` modulo the axioms there are a unifier `σ` of the list `σs` and a valuation
    `θ'` that respects sorts such that `σ x` under `θ'` is `θ x` modulo the axioms, for every
    variable `x` of `keep` (the variables of the constraint system: `θ'` gives values to the
    variables that `σ` introduces, and these must be different from the variables of
    `keep` that `σ` leaves alone). The empty list says that no such valuation satisfies `E`.

  `synUnifier` is syntactic unification (`unify`, `Cert/Unify.lean`): the most general
  unifier, as a list of at most one substitution. Its answer is a complete set
  modulo the axioms for equations whose terms apply no AC or commutative symbol (`eqsAxFree`,
  `synUnifier_complete_axFree`): the canonical representatives of the values of a valuation
  that satisfies such equations modulo the axioms satisfy them syntactically
  (`Term.cn_inst_axFree`), and they keep the sorts *fresh*, *pub* and *nat* (`isNat_of_eqE`).
  The variables of the equations may have values that apply such symbols. So it is sound
  for a signature without AC and commutative symbols (`synUnifier_sound`). The unifier for
  signatures with such symbols is in `Cert/Algebra/Unify.lean`.

  `Model.unify` is what a step does with the answer: a model of a system whose valuation
  satisfies the equations modulo the axioms gives, for one unifier `σ` of a complete set, a
  model of the system after `σ`, with the same graph and a valuation that agrees on the
  timepoints. Its valuation takes the values of `θ'` on the variables that `σ` puts in the
  system and the model's values elsewhere, so its values are in normal form modulo the
  axioms (`Term.irreducibleMod_inst_var`); the nodes of the system after `σ` have the same
  canonical instances (`System.holds_congr_mod`, `System.holds_substF_comp`).
-/
import TamarinCertCore.AC.Normal
import TamarinCertCore.FormulaSteps

namespace Tamarin.Cert

open Tamarin.Semantics

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

variable {FN PN : Type} [PubConst PN] {ND : NDSpec}

/-! ## Normal messages -/

omit [PubConst PN] in
theorem irreducible_arg {R : List Equation} {f : FunctionSymbolName} {args : List (Msg FN PN)}
    (h : Irreducible R (.app f args)) {a : Msg FN PN} (ha : a ∈ args) : Irreducible R a := by
  intro b hab
  obtain ⟨pre, post, rfl⟩ := List.append_of_mem ha
  exact h _ (.arg f pre post hab)

/-- The value of a variable is a subterm of the value of a term it occurs in. -/
theorem Term.irreducible_inst_var {R : List Equation} {ρ : Semantics.GSubst FN PN} {x : Var} :
    ∀ t : TheoryTerm, x ∈ t.vars → Irreducible R (t.inst ρ) → Irreducible R (ρ x) := by
  intro t
  induction t using Term.ind' with
  | hvar y =>
    intro hx h
    simp only [Term.vars_var, Term.vars_pub, Term.vars_app, List.mem_singleton] at hx
    subst hx
    simpa only [Term.inst_var, Term.inst_pub, Term.inst_app] using h
  | hconst c => intro hx; simp [Term.vars_var, Term.vars_pub, Term.vars_app] at hx
  | happ f args ih =>
    intro hx h
    simp only [Term.vars_var, Term.vars_pub, Term.vars_app, List.mem_flatMap] at hx
    obtain ⟨a, ha, hxa⟩ := hx
    simp only [Term.inst_var, Term.inst_pub, Term.inst_app] at h
    exact ih a ha hxa (irreducible_arg h (List.mem_map.2 ⟨a, ha, rfl⟩))

/-- **The value of a variable of a term whose value is in normal form modulo the axioms is
    in normal form modulo the axioms.** -/
theorem Term.irreducibleMod_inst_var {AC R : List Equation} {ρ : Semantics.GSubst FN PN} {x : Var}
    (t : TheoryTerm) (hx : x ∈ t.vars) (h : IrreducibleMod AC R (t.inst ρ)) :
    IrreducibleMod AC R (ρ x) := by
  intro m' he
  let ρ' : Semantics.GSubst FN PN := fun y => if y = x then m' else ρ y
  have hρ : ∀ y, Semantics.EqE AC (ρ y) (ρ' y) := by
    intro y
    by_cases hy : y = x
    · simp only [ρ', hy, ite_true]; exact he
    · simp only [ρ', hy, ite_false]; exact .refl _
  have h' : Irreducible R (t.inst ρ') := h _ (Term.inst_eqE hρ t)
  have := Term.irreducible_inst_var t hx h'
  simpa only [ρ', ite_true] using this

/-! ## Complete sets of unifiers -/

/-- The valuation makes the two sides of every equation equal modulo the axioms. -/
def SatEqsMod (AC : List Equation) (θ : Semantics.GSubst FN PN) (E : Eqs) : Prop :=
  ∀ e ∈ E, Semantics.EqE AC (e.1.inst θ) (e.2.inst θ)

variable (FN PN) in
/-- **A complete set of unifiers modulo the axioms**, for valuations: every valuation that
    respects sorts and satisfies the equations modulo the axioms is, on the variables of
    `keep` and modulo the axioms, an instance of a unifier of the list by a valuation that
    respects sorts. -/
def CompleteUnifiers (sig : Signature) (AC : List Equation) (keep : List Var) (E : Eqs)
    (σs : List Subst) : Prop :=
  ∀ θ : Semantics.GSubst FN PN, θ.RespectsSorts sig → SatEqsMod AC θ E →
    ∃ σ ∈ σs, ∃ θ' : Semantics.GSubst FN PN, θ'.RespectsSorts sig ∧
      ∀ x ∈ keep, Semantics.EqE AC ((σ.app x).inst θ') (θ x)

/-- **The unifier that the checker is given**: from the variables of the constraint system
    and the equations, a list of substitutions; `none` if it cannot tell. -/
structure Unifier where
  /-- Syntactic unification ignores the retained variables. Collect them only when needed. -/
  run : Thunk (List Var) → Eqs → Option (List Subst)

variable (FN PN) in
/-- **The unifier's contract: solution coverage.** Every answer is a complete set of unifiers
    modulo the axioms of the signature (`CompleteUnifiers`): every solution of the equations
    (a valuation that respects sorts and satisfies them modulo the axioms) is, on the retained
    variables `keep`, an instance of one of the returned substitutions. That is all it says.
    Spurious branches are allowed: the contract gives no guarantee that a returned substitution
    solves the equations (a unifier that answers `some [[]]` to every problem satisfies it,
    with the solution itself as the instance). This is what the checker needs, since an extra
    branch only adds a case to close; a use that takes a returned substitution as a solution,
    e.g. to build a witness, needs a stronger contract. -/
def Unifier.Sound (sig : Signature) (U : Unifier) : Prop :=
  ∀ (keep : List Var) (E : Eqs) (σs : List Subst),
    U.run keep E = some σs → CompleteUnifiers FN PN sig sig.acEquations keep E σs

/-! ## Syntactic unification -/

/-- **Syntactic unification as a unifier**: the most general unifier; no substitution if
    the equations have no solution; `none` if `unify` cannot tell. -/
def synUnifier : Unifier :=
  ⟨fun _ E =>
    match unify E with
    | .ok τ => some [τ]
    | .fail => some []
    | .unknown => none⟩

/-! ## Syntactic unification of terms without AC and commutative symbols -/

mutual
/-- The term applies none of the function symbols `N`. -/
def Term.axFree (N : List FunctionSymbolName) : TheoryTerm → Bool
  | .var _ => true
  | .pub _ => true
  | .app f args => !N.contains f && Term.axFreeList N args
def Term.axFreeList (N : List FunctionSymbolName) : List TheoryTerm → Bool
  | [] => true
  | t :: ts => Term.axFree N t && Term.axFreeList N ts
end

/-- No side of an equation applies a function symbol of `N`. -/
def eqsAxFree (N : List FunctionSymbolName) (E : Eqs) : Bool :=
  E.all fun e => Term.axFree N e.1 && Term.axFree N e.2

theorem Term.axFreeList_mem {N : List FunctionSymbolName} :
    ∀ {l : List TheoryTerm}, Term.axFreeList N l = true → ∀ a ∈ l, Term.axFree N a = true
  | [], _, a, ha => by cases ha
  | b :: l, h, a, ha => by
    simp only [Term.axFreeList, Bool.and_eq_true] at h
    rcases List.mem_cons.1 ha with rfl | ha
    · exact h.1
    · exact Term.axFreeList_mem h.2 a ha

mutual
theorem Term.axFree_nil : ∀ t : TheoryTerm, Term.axFree [] t = true
  | .var _ => rfl
  | .pub _ => rfl
  | .app f args => by simp [Term.axFree, Term.axFreeList_nil args]
theorem Term.axFreeList_nil : ∀ l : List TheoryTerm, Term.axFreeList [] l = true
  | [] => rfl
  | t :: ts => by simp [Term.axFreeList, Term.axFree_nil t, Term.axFreeList_nil ts]
end

/-- **The canonical representative of an instance of a term without AC and commutative
    symbols is the instance by the canonical representatives of the values.** The values
    may apply such symbols. -/
theorem Term.cn_inst_axFree {S : ACSyms} (θ : Semantics.GSubst FN PN) :
    ∀ t : TheoryTerm, Term.axFree (S.ac ++ S.c) t = true →
      cn S (t.inst θ) = t.inst (fun x => cn S (θ x)) := by
  intro t
  induction t using Term.ind' with
  | hvar x => intro _; simp only [Term.inst_var]
  | hconst c => intro _; simp only [Term.inst_pub, cn_pub]
  | happ f args ih =>
    intro h
    simp only [Term.axFree, Bool.and_eq_true, Bool.not_eq_true'] at h
    have hn : f ∉ S.ac ++ S.c := fun hm => by
      rw [List.contains_iff_mem.2 hm] at h; exact absurd h.1 (by simp)
    simp only [Term.inst_app]
    rw [cn_app_free (fun h1 => hn (List.mem_append_left _ h1))
      (fun h2 => hn (List.mem_append_right _ h2)), List.map_map]
    congr 1
    exact List.map_congr_left (fun a ha => ih a ha (Term.axFreeList_mem h.2 a ha))

omit [PubConst PN] in
theorem isNat_bin {f : FunctionSymbolName} {x y : Msg FN PN} :
    Msg.IsNat (Semantics.Term.app f [x, y]) ↔ f = BuiltinConstant.natPlus ∧ x.IsNat ∧ y.IsNat := by
  constructor
  · intro h
    cases h with
    | plus ha hb => exact ⟨rfl, ha, hb⟩
  · rintro ⟨rfl, ha, hb⟩
    exact .plus ha hb

omit [PubConst PN] in
theorem isNat_cong {f : FunctionSymbolName} {pre post : List (Msg FN PN)} {a a' : Msg FN PN}
    (h : a.IsNat → a'.IsNat) (hn : Msg.IsNat (Semantics.Term.app f (pre ++ a :: post))) :
    Msg.IsNat (Semantics.Term.app f (pre ++ a' :: post)) := by
  generalize hm : Semantics.Term.app f (pre ++ a :: post) = m at hn
  cases hn with
  | one =>
    simp only [Semantics.Term.app.injEq] at hm
    exact absurd hm.2 (by simp)
  | @plus x y hx hy =>
    simp only [Semantics.Term.app.injEq] at hm
    obtain ⟨rfl, hl⟩ := hm
    match pre, hl with
    | [], hl =>
      simp only [List.nil_append, List.cons.injEq] at hl
      obtain ⟨rfl, rfl⟩ := hl
      exact .plus (h hx) hy
    | [z], hl =>
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at hl
      obtain ⟨rfl, rfl, rfl⟩ := hl
      exact .plus hx (h hy)
    | _ :: _ :: _, hl => simp at hl

omit [PubConst PN] in
/-- **Messages equal modulo the axioms are both natural numbers, or neither.** -/
theorem isNat_of_eqE {S : ACSyms} {AC : List Equation} (hax : ACAxioms S AC) {a b : Msg FN PN}
    (h : Semantics.EqE AC a b) : a.IsNat ↔ b.IsNat := by
  induction h with
  | refl => exact Iff.rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih jh => exact ih.trans jh
  | cong f pre post _ ih => exact ⟨isNat_cong ih.1, isNat_cong ih.2⟩
  | @inst e he θ =>
    rcases hax.sound e he with ⟨f, i, j, -, rfl⟩ | ⟨f, i, j, k, -, rfl⟩
    · rw [(inst_commEq f i j θ).1, (inst_commEq f i j θ).2, isNat_bin, isNat_bin]
      exact ⟨fun h => ⟨h.1, h.2.2, h.2.1⟩, fun h => ⟨h.1, h.2.2, h.2.1⟩⟩
    · rw [(inst_assocEq f i j k θ).1, (inst_assocEq f i j k θ).2]
      simp only [isNat_bin]
      exact ⟨fun h => ⟨h.1, ⟨h.1, h.2.1, h.2.2.2.1⟩, h.2.2.2.2⟩,
        fun h => ⟨h.1, h.2.1.2.1, h.1, h.2.1.2.2, h.2.2⟩⟩

/-- **For equations whose terms apply no AC or commutative symbol, syntactic unification is
    complete modulo the axioms.** A valuation that satisfies the equations modulo the axioms
    gives, with the canonical representatives of its values, a valuation that satisfies them
    syntactically (`Term.cn_inst_axFree`); the valuation is, modulo the axioms, an instance
    of the syntactic unifier by itself. -/
theorem synUnifier_complete_axFree {S : ACSyms} {AC : List Equation} (hax : ACAxioms S AC)
    (hci : ConstInj PN) {sig : Signature} {keep : List Var} {E : Eqs}
    {σs : List Subst} (hfree : eqsAxFree (S.ac ++ S.c) E = true)
    (hrun : synUnifier.run keep E = some σs) : CompleteUnifiers FN PN sig AC keep E σs := by
  intro θ hθ hsat
  have hfree' : ∀ e ∈ E, Term.axFree (S.ac ++ S.c) e.1 = true ∧ Term.axFree (S.ac ++ S.c) e.2 = true := by
    simpa only [eqsAxFree, List.all_eq_true, Bool.and_eq_true] using hfree
  have hsat' : SatEqs (fun x => cn S (θ x)) E := fun e he => by
    show e.1.inst _ = e.2.inst _
    rw [← Term.cn_inst_axFree θ e.1 (hfree' e he).1, ← Term.cn_inst_axFree θ e.2 (hfree' e he).2]
    exact cn_eq_of_eqE hax (hsat e he)
  have hsorts : ∀ x : Var, x.sort ≠ .msg → InDomain sig x.sort (cn S (θ x)) := by
    intro x _
    have hx := hθ x
    cases hxs : x.sort with
    | msg => exact absurd hxs ‹_›
    | fresh => rw [hxs] at hx; obtain ⟨n, hn⟩ := hx; rw [hn]; exact ⟨n, cn_fresh S n⟩
    | pub => rw [hxs] at hx; obtain ⟨p, hp⟩ := hx; rw [hp]; exact ⟨p, cn_pub S p⟩
    | nat => rw [hxs] at hx; exact (isNat_of_eqE hax (eqE_cn hax (θ x))).1 hx
  simp only [synUnifier] at hrun
  split at hrun
  · rename_i τ hu
    cases hrun
    refine ⟨τ, by simp, θ, hθ, fun x _ => ?_⟩
    refine .trans (Term.inst_eqE (fun y => eqE_cn hax (θ y)) (τ.app x)) ?_
    rw [unify_ok hu hsat' x]
    exact .symm (eqE_cn hax (θ x))
  · rename_i hu
    exact absurd hsat' (unify_fail hsorts hci hu)
  · cases hrun

/-- **Without AC and commutative symbols, syntactic unification is sound.** -/
theorem synUnifier_sound {sig : Signature} (h : NoAxioms sig) (hci : ConstInj PN) :
    synUnifier.Sound FN PN sig := by
  intro keep E σs hrun
  refine synUnifier_complete_axFree (sigAxioms sig) hci ?_ hrun
  rw [h.ac, h.c]
  exact List.all_eq_true.2 (fun e _ => by simp [Term.axFree_nil])

/-! ## Values modulo the axioms -/

/-- **A term after the substitution has, under the instantiating valuation, the value of the
    term, modulo the axioms.** -/
theorem Term.inst_substF_mod {AC : List Equation} {θ θ' : Semantics.GSubst FN PN} {s : Var → TheoryTerm}
    {keep : List Var} (h : ∀ x ∈ keep, Semantics.EqE AC ((s x).inst θ') (θ x)) (t : TheoryTerm)
    (ht : ∀ x ∈ t.vars, x ∈ keep) : Semantics.EqE AC ((t.substF s).inst θ') (t.inst θ) := by
  classical
  rw [Term.inst_comp]
  let θ2 : Semantics.GSubst FN PN := fun y => if y ∈ keep then (s y).inst θ' else θ y
  have e : t.inst (fun y => (s y).inst θ') = t.inst θ2 :=
    Term.inst_congr_vars t (fun x hx => by simp only [θ2, ht x hx, ite_true])
  rw [e]
  refine Term.inst_eqE (fun x => ?_) t
  by_cases hx : x ∈ keep
  · simp only [θ2, hx, ite_true]; exact h x hx
  · simp only [θ2, hx, ite_false]; exact .refl _

/-- Instances with canonical representatives under valuations that are pointwise equal modulo
    the axioms are the same. -/
theorem Fact.instC_eqE {S : ACSyms} {AC : List Equation} (hax : ACAxioms S AC)
    {θ θ' : Semantics.GSubst FN PN} (h : ∀ x, Semantics.EqE AC (θ x) (θ' x))
    (fa : Semantics.Fact TheoryTerm) : fa.instC S θ = fa.instC S θ' := by
  simp only [Semantics.Fact.instC]
  congr 1
  exact List.map_congr_left (fun t _ => cn_eq_of_eqE hax (Term.inst_eqE h t))

theorem Node.inst_eqE {S : ACSyms} {AC : List Equation} (hax : ACAxioms S AC)
    {θ θ' : Semantics.GSubst FN PN} (h : ∀ x, Semantics.EqE AC (θ x) (θ' x)) (n : Node) :
    n.inst S θ = n.inst S θ' := by
  simp only [Node.inst]
  congr 1 <;> exact List.map_congr_left (fun fa _ => Fact.instC_eqE hax h fa)

/-- **A system's truth depends on the values of its variables modulo the axioms only.** -/
theorem System.holds_congr_mod {sig : Signature} {dg : DGraph FN PN} {θ θ' : Valuation FN PN}
    {Γ : System} (hm : ∀ x ∈ Γ.varsM, Semantics.EqE sig.acEquations (θ.msg x) (θ'.msg x))
    (ht : θ'.time = θ.time) (h : Γ.Holds dg sig θ) :
    Γ.Holds dg sig θ' := by
  classical
  let θm : Valuation FN PN := ⟨fun x => if x ∈ Γ.varsM then θ'.msg x else θ.msg x, θ.time⟩
  have hall : ∀ x, Semantics.EqE sig.acEquations (θ.msg x) (θm.msg x) := by
    intro x
    show Semantics.EqE _ _ (if x ∈ Γ.varsM then θ'.msg x else θ.msg x)
    split
    · rename_i hx; exact hm x hx
    · exact .refl _
  have h1 : Γ.Holds dg sig θm :=
    { nodes := fun n hn => by
        obtain ⟨k, hk, hg⟩ := h.nodes n hn
        exact ⟨k, hk, by rw [hg, Node.inst_eqE (sigAxioms sig) hall n]⟩
      edges := h.edges, chains := h.chains, less := h.less
      disjs := fun D hD => Disj.holds_congr
        (fun _ _ p _ => (Term.inst_eqE hall p.1).symm) (h.disjs D hD)
      formulas := fun g hg =>
        (Sat_congr _ _ θ θm (fun x => eqE_mono (acEquations_sub sig) (hall x)) rfl).1
          (h.formulas g hg) }
  refine System.holds_congr (θ := θm) (fun x hx => ?_) (fun i _ => ?_) h1
  · show (if x ∈ Γ.varsM then θ'.msg x else θ.msg x) = _
    rw [ite_eq_left hx]
  · show θ.time i = θ'.time i
    rw [ht]

/-! ## Substitutions that leave a formula as it is -/

theorem map_eq_self {α : Type} {f : α → α} : ∀ {l : List α}, l.map f = l → ∀ a ∈ l, f a = a
  | [], _, a, ha => by cases ha
  | b :: l, h, a, ha => by
    simp only [List.map_cons, List.cons.injEq] at h
    rcases List.mem_cons.1 ha with rfl | ha
    · exact h.1
    · exact map_eq_self h.2 a ha

/-- A substitution that leaves a term as it is leaves its variables as they are. -/
theorem Term.substF_eq_self {s : Var → TheoryTerm} :
    ∀ t : TheoryTerm, t.substF s = t → ∀ x ∈ t.vars, s x = .var x := by
  intro t
  induction t using Term.ind' with
  | hvar y =>
    intro h x hx
    simp only [Term.vars_var, Term.vars_pub, Term.vars_app, List.mem_singleton] at hx
    subst hx
    simpa [Term.substF] using h
  | hconst c => intro _ x hx; simp [Term.vars_var, Term.vars_pub, Term.vars_app] at hx
  | happ f args ih =>
    intro h x hx
    simp only [Term.substF, Semantics.Term.app.injEq, true_and] at h
    simp only [Term.vars_var, Term.vars_pub, Term.vars_app, List.mem_flatMap] at hx
    obtain ⟨a, ha, hxa⟩ := hx
    exact ih a ha (map_eq_self h a ha) x hxa

theorem Fact.substF_eq_self {s : Var → TheoryTerm} {fa : Semantics.Fact TheoryTerm}
    (h : fa.substF s = fa) : ∀ x ∈ fa.args.flatMap Term.vars, s x = .var x := by
  intro x hx
  obtain ⟨t, ht, hxt⟩ := List.mem_flatMap.1 hx
  cases fa with | mk n p args => ?_
  simp only [Semantics.Fact.substF, Semantics.Fact.mk.injEq, true_and] at h
  exact Term.substF_eq_self t (map_eq_self h t ht) x hxt

/-- **A substitution that leaves a formula as it is leaves its free variables as they are.** -/
theorem Formula.substF_eq_self : ∀ (φ : Formula) (s : Var → TheoryTerm),
    φ.substF s = φ → ∀ x ∈ φ.freeM, s x = .var x := by
  intro φ
  induction φ with
  | action fa i =>
    intro s h x hx
    simp only [Formula.substF, Formula.action.injEq, and_true] at h
    exact Fact.substF_eq_self h x hx
  | eq a b =>
    intro s h x hx
    simp only [Formula.substF, Formula.eq.injEq] at h
    simp only [Formula.freeM, List.mem_append] at hx
    rcases hx with hx | hx
    · exact Term.substF_eq_self a h.1 x hx
    · exact Term.substF_eq_self b h.2 x hx
  | subterm a b =>
    intro s h x hx
    simp only [Formula.substF, Formula.subterm.injEq] at h
    simp only [Formula.freeM, List.mem_append] at hx
    rcases hx with hx | hx
    · exact Term.substF_eq_self a h.1 x hx
    · exact Term.substF_eq_self b h.2 x hx
  | tless i j => intro _ _ x hx; simp [Formula.freeM] at hx
  | teq i j => intro _ _ x hx; simp [Formula.freeM] at hx
  | true => intro _ _ x hx; simp [Formula.freeM] at hx
  | false => intro _ _ x hx; simp [Formula.freeM] at hx
  | not f ih =>
    intro s h x hx
    simp only [Formula.substF, Formula.not.injEq] at h
    exact ih s h x (by simpa [Formula.freeM] using hx)
  | and f g ihf ihg =>
    intro s h x hx
    simp only [Formula.substF, Formula.and.injEq] at h
    simp only [Formula.freeM, List.mem_append] at hx
    rcases hx with hx | hx
    · exact ihf s h.1 x hx
    · exact ihg s h.2 x hx
  | or f g ihf ihg =>
    intro s h x hx
    simp only [Formula.substF, Formula.or.injEq] at h
    simp only [Formula.freeM, List.mem_append] at hx
    rcases hx with hx | hx
    · exact ihf s h.1 x hx
    · exact ihg s h.2 x hx
  | imp f g ihf ihg =>
    intro s h x hx
    simp only [Formula.substF, Formula.imp.injEq] at h
    simp only [Formula.freeM, List.mem_append] at hx
    rcases hx with hx | hx
    · exact ihf s h.1 x hx
    · exact ihg s h.2 x hx
  | iff f g ihf ihg =>
    intro s h x hx
    simp only [Formula.substF, Formula.iff.injEq] at h
    simp only [Formula.freeM, List.mem_append] at hx
    rcases hx with hx | hx
    · exact ihf s h.1 x hx
    · exact ihg s h.2 x hx
  | all y f ih =>
    intro s h x hx
    simp only [Formula.substF, Formula.all.injEq, true_and] at h
    cases y with
    | msg y =>
      simp only [Formula.freeM, List.mem_filter, decide_eq_true_eq] at hx
      have := ih _ h x hx.1
      simpa [shadow, hx.2] using this
    | time i =>
      simp only [Formula.freeM] at hx
      have := ih _ h x hx
      simpa [shadow] using this
  | ex y f ih =>
    intro s h x hx
    simp only [Formula.substF, Formula.ex.injEq, true_and] at h
    cases y with
    | msg y =>
      simp only [Formula.freeM, List.mem_filter, decide_eq_true_eq] at hx
      have := ih _ h x hx.1
      simpa [shadow, hx.2] using this
    | time i =>
      simp only [Formula.freeM] at hx
      have := ih _ h x hx
      simpa [shadow] using this

/-! ## Applying a unifier to a system -/

/-- **The system after a substitution holds under a valuation if the system holds under the
    valuation of the substitution's instances**, if the substitution captures no bound
    variable of a formula it changes. -/
theorem System.holds_substF_comp {sig : Signature} {dg : DGraph FN PN} {θ : Valuation FN PN}
    {s : Var → TheoryTerm} {Γ : System}
    (hc : ∀ g ∈ Γ.formulas, NoCap s g.toFormula ∨ g.substF s = g)
    (hΓ : Γ.Holds dg sig (θ.comp s)) : (Γ.substF s).Holds dg sig θ := by
  refine { nodes := ?_, edges := hΓ.edges, chains := hΓ.chains, less := hΓ.less, formulas := ?_,
           disjs := ?_ }
  rotate_right
  · intro D hD
    simp only [System.substF, List.mem_map] at hD
    obtain ⟨D', hD', rfl⟩ := hD
    exact Disj.holds_substL (fun _ _ p _ => Term.inst_comp θ.msg s p.1) (hΓ.disjs D' hD')
  · intro n hn
    simp only [System.substF, List.mem_map] at hn
    obtain ⟨n', hn', rfl⟩ := hn
    obtain ⟨k, hk, hg⟩ := hΓ.nodes n' hn'
    refine ⟨k, hk, ?_⟩
    rw [hg]
    simp only [Node.substF, Node.inst, List.map_map, Valuation.comp]
    congr 2 <;> exact List.map_congr_left (fun fa _ => by simp [Fact.instC_comp])
  · intro g hg
    simp only [System.substF, List.mem_map] at hg
    obtain ⟨g', hg', rfl⟩ := hg
    have hsat := hΓ.formulas g' hg'
    rcases hc g' hg' with hcap | heq
    · rw [GF.toFormula_substF]
      exact (Sat_comp _ _ s θ hcap).2 hsat
    · rw [heq]
      have hfix : g'.toFormula.substF s = g'.toFormula := by
        rw [← GF.toFormula_substF, heq]
      refine (Sat_congr_free _ _ (θ.comp s) θ (fun x hx => ?_) (fun _ _ => rfl)).1 hsat
      show (s x).inst θ.msg = θ.msg x
      rw [Formula.substF_eq_self _ s hfix x hx]
      simp only [Term.inst_var, Term.inst_pub, Term.inst_app]

/-- **Applying a unifier of a complete set keeps a model.** A model of a system whose
    valuation satisfies the equations modulo the axioms gives, for a unifier of a complete
    set that captures no bound variable of a formula it changes, a model of the system
    after the unifier, with the same timepoints and the same value of the interface. -/
theorem Model.unify {T : Theory} {Γ : System} {dg : DGraph FN PN} {θ : Valuation FN PN}
    (hM : Model ND T Γ dg θ) {keep : List Var} {E : Eqs} {σs : List Subst}
    (hcu : CompleteUnifiers FN PN T.sig T.sig.acEquations keep E σs)
    (hkeep : ∀ x ∈ Γ.varsM, x ∈ keep) (hsat : SatEqsMod T.sig.acEquations θ.msg E) :
    ∃ σ ∈ σs, (∀ g ∈ Γ.formulas, NoCap σ.app g.toFormula ∨ g.substF σ.app = g) →
      ∃ θ' : Valuation FN PN, Model ND T (Γ.substF σ.app) dg θ' ∧ θ'.time = θ.time ∧
        (Γ.substF σ.app).iface.val (sigSyms T.sig) θ' = Γ.iface.val (sigSyms T.sig) θ := by
  classical
  obtain ⟨σ, hσ, θ0, hθ0, hagree⟩ := hcu θ.msg hM.sorts hsat
  refine ⟨σ, hσ, fun hcap => ?_⟩
  -- the values of `θ0` on the variables that `σ` puts in the system, the model's elsewhere
  let θ' : Valuation FN PN :=
    ⟨fun y => if ∃ x ∈ keep, y ∈ (σ.app x).vars then θ0 y else θ.msg y, θ.time⟩
  have hval : ∀ x ∈ keep, (σ.app x).inst θ'.msg = (σ.app x).inst θ0 := by
    intro x hx
    refine Term.inst_congr_vars _ (fun y hy => ?_)
    show (if ∃ x ∈ keep, y ∈ (σ.app x).vars then θ0 y else θ.msg y) = _
    rw [ite_eq_left ⟨x, hx, hy⟩]
  refine ⟨θ', ⟨hM.normal, hM.built, hM.admits, ?_, ?_, ?_⟩, rfl,
    Iface.val_substF (sigAxioms T.sig) (fun t ht => Term.inst_substF_mod (keep := keep)
      (fun x hx => by rw [hval x hx]; exact hagree x hx) t
      (fun x hx => hkeep x (System.mem_varsM_iface (List.mem_flatMap.2 ⟨t, ht, hx⟩))))
      (fun _ _ => rfl)⟩
  · intro y
    show InDomain T.sig y.sort (if ∃ x ∈ keep, y ∈ (σ.app x).vars then θ0 y else θ.msg y)
    split
    · exact hθ0 y
    · exact hM.sorts y
  · intro y
    show IrreducibleMod _ _ (if ∃ x ∈ keep, y ∈ (σ.app x).vars then θ0 y else θ.msg y)
    split
    · rename_i hy
      obtain ⟨x, hx, hyx⟩ := hy
      exact Term.irreducibleMod_inst_var (σ.app x) hyx ((hM.nf x).congr (.symm (hagree x hx)))
    · exact hM.nf y
  · refine System.holds_substF_comp hcap
      (System.holds_congr_mod (θ := θ) (θ' := θ'.comp σ.app) (fun x hx => ?_) rfl hM.holds)
    show Semantics.EqE _ (θ.msg x) ((σ.app x).inst θ'.msg)
    rw [hval x (hkeep x hx)]
    exact .symm (hagree x (hkeep x hx))

end Tamarin.Cert
