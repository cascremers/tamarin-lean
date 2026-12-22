/-
  Certifying Tamarin's proofs, theories with C and AC symbols: instances of terms without
  reducible symbols for rules whose left-hand sides may have an AC symbol at the root, and the
  signatures of the algebra side.

  `sub_of_eqE`: an application of a symbol `g`, a subterm of a message, lies modulo the
  axioms in an application of `g` that is a subterm of every message equal to it modulo the
  axioms (`free_sub_of_eqE`, `Cert/AC/Facts.lean`, is the case of a symbol without axioms,
  where it is that application). Hence `instNormal_of_reducible`: **the syntactic check
  `Term.irreducible` is right modulo the axioms** whenever the root of every left-hand side is
  a reducible symbol (`isReducible`), also when that root is an AC or commutative symbol
  (exclusive or, the multiplication of Diffie-Hellman exponents, a declared AC symbol with a
  unit).

  `sigAlgOk` (`SigAlg`): the signatures of the algebra side, for which the facts about the
  equational theory are proved from the checks on the algebra library
  (`EqFacts.of_sigAlg`, `Cert/Algebra/Canonical.lean`): no natural numbers, and a reducible
  symbol that is not of the natural numbers at the root of every left-hand side of a rewrite
  rule (`sigAlgOk_iff`). The fragment `SigCertB` is inside (`SigCertB.toAlg`,
  `sigAlgOk_of_sigCertBOk`); so are exclusive or,
  Diffie-Hellman exponentiation, bilinear pairing and AC symbols with a unit. The attacker's
  rules and the normal-form conditions of these theories are not part of it.

  The rewrite rules of a signature are compared with the rule table of `tamarin-algebra` by
  the library itself (`Api.Theory.rulesAgree`; `ruleChecks`, `Cert/Algebra/Query.lean`), so
  nothing here relates two lists of rules.
-/
import TamarinCertCore.AC.Facts

namespace Tamarin.Cert

open Tamarin.Semantics

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

variable {FN PN : Type} {S : ACSyms} {AC : List Equation}

/-! ## Subterms modulo the axioms -/

/-- **An application of `g` that is a subterm of a message lies, modulo the axioms, in an
    application of `g` that is a subterm of every message equal to it modulo the axioms**: if
    `m` and `m'` are equal modulo the axioms and `g(vs)` is a subterm of `m'`, then `m` has a
    subterm `g(vs0)` that is equal modulo the axioms to a message with the subterm `g(vs)`. -/
theorem sub_of_eqE (hax : ACAxioms S AC) {m m' : Msg FN PN} (h : Semantics.EqE AC m m')
    (g : FunctionSymbolName) :
    (∀ vs, Tamarin.Sub (.app g vs) m' →
      ∃ vs0 w, Tamarin.Sub (.app g vs0) m ∧ Semantics.EqE AC (.app g vs0) w ∧ Tamarin.Sub (.app g vs) w) ∧
    (∀ vs, Tamarin.Sub (.app g vs) m →
      ∃ vs0 w, Tamarin.Sub (.app g vs0) m' ∧ Semantics.EqE AC (.app g vs0) w ∧ Tamarin.Sub (.app g vs) w) := by
  have same : ∀ {x : Msg FN PN} vs, Tamarin.Sub (.app g vs) x →
      ∃ vs0 w, Tamarin.Sub (.app g vs0) x ∧ Semantics.EqE AC (.app g vs0) w ∧ Tamarin.Sub (.app g vs) w :=
    fun vs hs => ⟨vs, _, hs, .refl _, .refl _⟩
  induction h with
  | refl t => exact ⟨fun vs h => same vs h, fun vs h => same vs h⟩
  | symm _ ih => exact ⟨ih.2, ih.1⟩
  | trans _ _ ih1 ih2 =>
    refine ⟨fun vs h => ?_, fun vs h => ?_⟩
    · obtain ⟨vs1, w1, h1, e1, s1⟩ := ih2.1 vs h
      obtain ⟨vs0, w0, h0, e0, s0⟩ := ih1.1 vs1 h1
      obtain ⟨w, ew, sw⟩ := sub_congr s0 e1
      exact ⟨vs0, w, h0, e0.trans ew, sub_trans s1 sw⟩
    · obtain ⟨vs1, w1, h1, e1, s1⟩ := ih1.2 vs h
      obtain ⟨vs0, w0, h0, e0, s0⟩ := ih2.2 vs1 h1
      obtain ⟨w, ew, sw⟩ := sub_congr s0 e1
      exact ⟨vs0, w, h0, e0.trans ew, sub_trans s1 sw⟩
  | cong f pre post hab ih =>
    refine ⟨fun vs h => ?_, fun vs h => ?_⟩
    · rcases sub_app_iff.1 h with he | ⟨x, hx, hs⟩
      · simp only [Semantics.Term.app.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        exact ⟨_, _, .refl _, .cong _ pre post hab, .refl _⟩
      · simp only [List.mem_append, List.mem_cons] at hx
        rcases hx with hx | rfl | hx
        · exact ⟨vs, _, .arg (by simp [hx]) hs, .refl _, .refl _⟩
        · obtain ⟨vs0, w, h0, e0, s0⟩ := ih.1 vs hs
          exact ⟨vs0, w, .arg (by simp) h0, e0, s0⟩
        · exact ⟨vs, _, .arg (by simp [hx]) hs, .refl _, .refl _⟩
    · rcases sub_app_iff.1 h with he | ⟨x, hx, hs⟩
      · simp only [Semantics.Term.app.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        exact ⟨_, _, .refl _, .symm (.cong _ pre post hab), .refl _⟩
      · simp only [List.mem_append, List.mem_cons] at hx
        rcases hx with hx | rfl | hx
        · exact ⟨vs, _, .arg (by simp [hx]) hs, .refl _, .refl _⟩
        · obtain ⟨vs0, w, h0, e0, s0⟩ := ih.2 vs hs
          exact ⟨vs0, w, .arg (by simp) h0, e0, s0⟩
        · exact ⟨vs, _, .arg (by simp [hx]) hs, .refl _, .refl _⟩
  | @inst e he θ =>
    -- an instance of an axiom: a subterm of one side is the side, lies in a nested
    -- application of the symbol of the axiom (and then the other side, an application of the
    -- same symbol, is equal to the side that has it), or is a subterm of a value, and then a
    -- subterm of the other side
    have key : ∀ {f : FunctionSymbolName} {l r : List (Msg FN PN)} {xs : List (Msg FN PN)},
        Semantics.EqE AC (.app f l) (.app f r) →
        (∀ x ∈ xs, Tamarin.Sub x (.app f l)) →
        ∀ vs, Tamarin.Sub (.app g vs) (.app f r) →
          (.app g vs = Semantics.Term.app f r ∨ (g = f ∧ Tamarin.Sub (.app g vs) (.app f r)) ∨
            ∃ x ∈ xs, Tamarin.Sub (.app g vs) x) →
          ∃ vs0 w, Tamarin.Sub (.app g vs0) (.app f l) ∧ Semantics.EqE AC (.app g vs0) w ∧
            Tamarin.Sub (.app g vs) w := by
      intro f l r xs heq hxs vs hs hc
      rcases hc with he | ⟨rfl, hs'⟩ | ⟨x, hx, hs'⟩
      · simp only [Semantics.Term.app.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        exact ⟨l, _, .refl _, heq, .refl _⟩
      · exact ⟨l, _, .refl _, heq, hs'⟩
      · exact ⟨vs, _, sub_trans hs' (hxs x hx), .refl _, .refl _⟩
    rcases hax.sound _ he with ⟨f, i, j, hf, rfl⟩ | ⟨f, i, j, k, hf, rfl⟩
    · rw [(inst_commEq f i j θ).1, (inst_commEq f i j θ).2]
      have e1 : Semantics.EqE AC (.app f [θ i, θ j]) (.app f [θ j, θ i]) := hax.eqE_comm hf _ _
      refine ⟨fun vs h => key (xs := [θ i, θ j]) e1
          (fun x hx => .arg hx (.refl _)) vs h ?_,
        fun vs h => key (xs := [θ i, θ j]) e1.symm
          (fun x hx => .arg (by simpa [or_comm] using hx) (.refl _)) vs h ?_⟩
      · rcases sub_app_iff.1 h with he | ⟨x, hx, hs⟩
        · exact .inl he
        · exact .inr (.inr ⟨x, by simpa [or_comm] using hx, hs⟩)
      · rcases sub_app_iff.1 h with he | ⟨x, hx, hs⟩
        · exact .inl he
        · exact .inr (.inr ⟨x, hx, hs⟩)
    · rw [(inst_assocEq f i j k θ).1, (inst_assocEq f i j k θ).2]
      have e1 : Semantics.EqE AC (.app f [θ i, .app f [θ j, θ k]])
          (.app f [.app f [θ i, θ j], θ k]) := hax.eqE_assoc hf _ _ _
      have hl : ∀ x ∈ [θ i, θ j, θ k], Tamarin.Sub x (.app f [θ i, .app f [θ j, θ k]]) := by
        intro x hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl
        · exact .arg (by simp) (.refl _)
        · exact .arg (List.mem_cons_of_mem _ (List.mem_singleton_self _)) (.arg (by simp) (.refl _))
        · exact .arg (List.mem_cons_of_mem _ (List.mem_singleton_self _))
            (.arg (List.mem_cons_of_mem _ (List.mem_singleton_self _)) (.refl _))
      have hr : ∀ x ∈ [θ i, θ j, θ k], Tamarin.Sub x (.app f [.app f [θ i, θ j], θ k]) := by
        intro x hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl
        · exact .arg (a := .app f [θ i, θ j]) List.mem_cons_self (.arg List.mem_cons_self (.refl _))
        · exact .arg (a := .app f [θ i, θ j]) List.mem_cons_self
            (.arg (List.mem_cons_of_mem _ (List.mem_singleton_self _)) (.refl _))
        · exact .arg (List.mem_cons_of_mem _ (List.mem_singleton_self _)) (.refl _)
      refine ⟨fun vs h => key (xs := [θ i, θ j, θ k]) e1 hl vs h ?_,
        fun vs h => key (xs := [θ i, θ j, θ k]) e1.symm hr vs h ?_⟩
      · rcases sub_app_iff.1 h with he | ⟨x, hx, hs⟩
        · exact .inl he
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl
          · rcases sub_app_iff.1 hs with he | ⟨y, hy, hs'⟩
            · simp only [Semantics.Term.app.injEq] at he
              exact .inr (.inl ⟨he.1, h⟩)
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
              rcases hy with rfl | rfl
              · exact .inr (.inr ⟨θ i, by simp, hs'⟩)
              · exact .inr (.inr ⟨θ j, by simp, hs'⟩)
          · exact .inr (.inr ⟨θ k, by simp, hs⟩)
      · rcases sub_app_iff.1 h with he | ⟨x, hx, hs⟩
        · exact .inl he
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl
          · exact .inr (.inr ⟨θ i, by simp, hs⟩)
          · rcases sub_app_iff.1 hs with he | ⟨y, hy, hs'⟩
            · simp only [Semantics.Term.app.injEq] at he
              exact .inr (.inl ⟨he.1, h⟩)
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
              rcases hy with rfl | rfl
              · exact .inr (.inr ⟨θ j, by simp, hs'⟩)
              · exact .inr (.inr ⟨θ k, by simp, hs'⟩)

/-! ## Instances of terms without reducible symbols -/

variable [PubConst PN]

/-- **`Term.irreducible` is right modulo the axioms**, if the left-hand side of every rewrite
    rule is an application of a reducible symbol: an instance of a term without reducible
    symbols, under values in normal form modulo the axioms, is in normal form modulo the
    axioms. The root of a left-hand side may be an AC or commutative symbol. -/
theorem instNormal_of_reducible {sig : Signature} {R : List Equation} (hax : ACAxioms S AC)
    (hR : ∀ r ∈ R, ∃ g ps, r.lhs = .app g ps ∧ isReducible sig g = true)
    (θ : Semantics.GSubst FN PN) (hθ : ∀ x, IrreducibleMod AC R (θ x))
    (t : TheoryTerm) (ht : Term.irreducible sig t = true) : IrreducibleMod AC R (t.inst θ) := by
  classical
  intro m' he u hstep
  obtain ⟨v, hv, e, her, σ, hve⟩ := redex_of_step hstep
  obtain ⟨g, ps, hl, hgr⟩ := hR e her
  have hvs : Tamarin.Sub v m' := by
    rcases hv with rfl | hv
    · exact .refl _
    · exact sub_of_subSynt hv
  rw [hl, EquationTerm.inst_app] at hve
  subst hve
  obtain ⟨vs0, w, h0, e0, s0⟩ := (sub_of_eqE hax he g).1 _ hvs
  obtain ⟨x, hx⟩ := sub_inst_irreducible hgr t ht h0
  obtain ⟨m'', hem, hsm⟩ := sub_congr hx e0
  have hroot : Tamarin.Step R (e.lhs.inst σ) (e.rhs.inst σ) := .root her σ
  rw [hl, EquationTerm.inst_app] at hroot
  obtain ⟨t', ht'⟩ := (sub_trans s0 hsm).step hroot
  exact hθ x m'' hem t' ht'

/-- A message none of whose subterms is an application of a root of a left-hand side is in
    normal form modulo the axioms; the roots may be AC or commutative symbols. -/
theorem irreducibleMod_of_roots {R : List Equation} (hax : ACAxioms S AC) {G : FunctionSymbolName → Prop}
    (hR : ∀ r ∈ R, ∃ g ps, r.lhs = .app g ps ∧ G g)
    {m : Msg FN PN} (hm : ∀ g vs, G g → ¬ Tamarin.Sub (.app g vs) m) : IrreducibleMod AC R m := by
  intro m' he u hstep
  obtain ⟨v, hv, e, her, σ, hve⟩ := redex_of_step hstep
  obtain ⟨g, ps, hl, hgr⟩ := hR e her
  have hvs : Tamarin.Sub v m' := by
    rcases hv with rfl | hv
    · exact .refl _
    · exact sub_of_subSynt hv
  rw [hl, EquationTerm.inst_app] at hve
  subst hve
  obtain ⟨vs0, w, h0, -, -⟩ := (sub_of_eqE hax he g).1 _ hvs
  exact hm g vs0 hgr h0

/-! ## The signatures of the algebra side -/

/-- Check the root of each rewrite rule, including built-in rules. A reducible root
    distinct from the numeric symbols preserves irreducibility of numbers. This condition
    is independent of whether the algebra library supports the signature. -/
def rewriteRootsOk (sig : Signature) : Bool :=
  sig.rewriteRules.all fun r =>
    match r.lhs with
    | .app g _ => isReducible sig g && g != BuiltinConstant.natOne && g != BuiltinConstant.natPlus
    | _ => false

/-- What `rewriteRootsOk` says, as propositions. -/
structure RewriteRoots (sig : Signature) : Prop where
  roots : ∀ r ∈ sig.rewriteRules, ∃ g ps, r.lhs = .app g ps ∧ isReducible sig g = true ∧
    g ≠ BuiltinConstant.natOne ∧ g ≠ BuiltinConstant.natPlus

theorem rewriteRoots_of_ok {sig : Signature} (h : rewriteRootsOk sig = true) : RewriteRoots sig := by
  simp only [rewriteRootsOk, List.all_eq_true] at h
  refine ⟨fun r hr => ?_⟩
  have := h r hr
  split at this
  · rename_i g ps hl
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at this
    exact ⟨g, ps, hl, this.1.1, this.1.2, this.2⟩
  · cases this

/-- `rewriteRootsOk` is exactly `RewriteRoots`. -/
theorem rewriteRootsOk_iff {sig : Signature} : rewriteRootsOk sig = true ↔ RewriteRoots sig := by
  refine ⟨rewriteRoots_of_ok, fun h => ?_⟩
  simp only [rewriteRootsOk, List.all_eq_true]
  intro r hr
  obtain ⟨g, ps, hl, hg, h1, h2⟩ := h.roots r hr
  rw [hl]
  simp [hg, h1, h2]

/-- The algebra encoding additionally requires a signature without sorted numerals. -/
def sigAlgOk (sig : Signature) : Bool := !sig.nat && rewriteRootsOk sig

structure SigAlg (sig : Signature) : Prop extends RewriteRoots sig where
  nat : sig.nat = false

theorem sigAlgOk_iff {sig : Signature} : sigAlgOk sig = true ↔ SigAlg sig := by
  rw [sigAlgOk, Bool.and_eq_true, Bool.not_eq_true', rewriteRootsOk_iff]
  exact ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.nat, h.toRewriteRoots⟩⟩

theorem sigAlg_of_ok {sig : Signature} (h : sigAlgOk sig = true) : SigAlg sig :=
  sigAlgOk_iff.mp h

/-- The fragment with C and AC symbols without rewrite rules is inside. -/
theorem GraphSig.rewriteRoots {sig : Signature} (h : GraphSig sig) : RewriteRoots sig := by
  refine ⟨fun r hr => ?_⟩
  obtain ⟨g, ps, hl, -, -, hg⟩ := h.roots r hr
  exact ⟨g, ps, hl, hg, h.numHead r (h.rewrite_sub hr) g ps hl⟩

theorem SigCertB.toAlg {sig : Signature} (h : SigCertB sig) : SigAlg sig :=
  ⟨h.rewriteRoots, h.nat⟩

/-- `sigAlgOk` of a signature that passes `sigCertBOk`. -/
theorem sigAlgOk_of_sigCertBOk {sig : Signature} (h : sigCertBOk sig = true) :
    sigAlgOk sig = true :=
  sigAlgOk_iff.2 (sigCertB_of_ok h).toAlg

namespace RewriteRoots

variable {sig : Signature}

/-- Fresh names, public names and numbers are in normal form modulo the axioms. -/
theorem irreducibleMod_domain (h : RewriteRoots sig) {k : MSort} (hk : k ≠ .msg) {m : Msg FN PN}
    (hm : InDomain sig k m) : IrreducibleMod sig.acEquations sig.rewriteRules m := by
  refine irreducibleMod_of_roots (sigAxioms sig)
    (G := fun g => g ≠ BuiltinConstant.natOne ∧ g ≠ BuiltinConstant.natPlus) ?_ ?_
  · intro r hr
    obtain ⟨g, ps, hl, -, h1, h2⟩ := h.roots r hr
    exact ⟨g, ps, hl, h1, h2⟩
  · intro g vs hg hs
    cases k with
    | msg => exact hk rfl
    | fresh => obtain ⟨n, rfl⟩ := hm; cases hs
    | pub => obtain ⟨p, rfl⟩ := hm; cases hs
    | nat =>
      rcases isNat_sub hm hs with e | e
      · exact hg.1 e
      · exact hg.2 e

/-- **An instance of a term without reducible symbols under values in normal form modulo the
    axioms is in normal form modulo the axioms.** -/
theorem instNormal (h : RewriteRoots sig) (θ : Semantics.GSubst FN PN)
    (hθ : ∀ x, IrreducibleMod sig.acEquations sig.rewriteRules (θ x)) (t : TheoryTerm)
    (ht : Term.irreducible sig t = true) :
    IrreducibleMod sig.acEquations sig.rewriteRules (t.inst θ) :=
  instNormal_of_reducible (sigAxioms sig)
    (fun r hr => by obtain ⟨g, ps, hl, hg, -⟩ := h.roots r hr; exact ⟨g, ps, hl, hg⟩) θ hθ t ht

end RewriteRoots

/-- **In the fragment, rules without reducible function symbols are their own complete set of
    variants modulo the axioms.** -/
theorem SigCertB.variantsComplete_of_trivial [DecidableEq FN] [DecidableEq PN] {T : Theory}
    (h : SigCertB T.sig) (htv : trivialVariants T = true) : VariantsComplete FN PN T T.rules :=
  variantsComplete_of_instNormal htv h.toAlg.instNormal

end Tamarin.Cert
