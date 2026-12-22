/-
  Certifying Tamarin's proofs, theories with C and AC symbols: subterms of messages modulo
  the axioms, for the two facts about the equational theory (`EqFacts`, `Cert/System.lean`)
  that are about terms of the checker.

  `free_sub_of_eqE`: an application of a symbol that is not an AC or commutative symbol, a
  subterm of a message, is modulo the axioms a subterm of every message equal to it modulo
  the axioms (the axioms only rearrange applications of their symbols).
  `sub_inst_irreducible`: in an instance of a term without reducible symbols, an application
  of a reducible symbol lies in the value of a variable. `sub_congr`: a subterm of a message
  has, in a message with a subterm equal to it modulo the equations, a counterpart.
  `Cert/AC/Rules.lean` proves from these that the syntactic check `Term.irreducible` is
  right modulo the axioms (`instNormal_of_reducible`).

  `built_of_eqE`: a message equal modulo the axioms to a message over the signature is one,
  including signatures with natural numbers. `GraphSig.roots`: in the fragment `GraphSig`
  (`Cert/AC/Fragment.lean`), the root of every left-hand side of a rewrite rule is a
  reducible symbol that is no AC or commutative symbol and none of the natural numbers.
-/
import TamarinCertCore.AC.Fragment
import TamarinCertCore.AC.Unify
import TamarinCertCore.Free
import TamarinCertCore.Variants

namespace Tamarin.Cert

open Tamarin.Semantics

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

variable {FN PN : Type} {S : ACSyms} {AC R : List Equation}

/-! ## Subterms -/

theorem sub_app_iff {v : Msg FN PN} {f : FunctionSymbolName} {args : List (Msg FN PN)} :
    Tamarin.Sub v (.app f args) ↔ v = .app f args ∨ ∃ a ∈ args, Tamarin.Sub v a := by
  constructor
  · intro h
    cases h with
    | refl => exact .inl rfl
    | arg ha hs => exact .inr ⟨_, ha, hs⟩
  · rintro (rfl | ⟨a, ha, hs⟩)
    · exact .refl _
    · exact .arg ha hs

theorem sub_trans {a b c : Msg FN PN} (h1 : Tamarin.Sub a b) (h2 : Tamarin.Sub b c) : Tamarin.Sub a c := by
  induction h2 with
  | refl => exact h1
  | arg ha _ ih => exact .arg ha ih

theorem sub_of_subSynt {a b : Msg FN PN} (h : SubSynt a b) : Tamarin.Sub a b := by
  induction h with
  | arg ha => exact .arg ha (.refl _)
  | trans _ _ ih1 ih2 => exact sub_trans ih1 ih2

/-- A subterm can be replaced by a message equal to it modulo the equations. -/
theorem sub_congr {E : List Equation} {v0 v m : Msg FN PN} (hs : Tamarin.Sub v0 m)
    (he : Semantics.EqE E v0 v) : ∃ m', Semantics.EqE E m m' ∧ Tamarin.Sub v m' := by
  induction hs with
  | refl => exact ⟨v, he, .refl _⟩
  | arg ha _ ih =>
    obtain ⟨a', hea, hsa⟩ := ih
    obtain ⟨pre, post, rfl⟩ := List.append_of_mem ha
    exact ⟨_, .cong _ pre post hea, .arg (by simp) hsa⟩

/-! ## Subterms below symbols without axioms -/

/-- **The axioms only rearrange applications of their symbols**: an application of a symbol
    that is not AC or commutative, a subterm of a message, is modulo the axioms a subterm of
    every message equal to it modulo the axioms. -/
theorem free_sub_of_eqE (hax : ACAxioms S AC) {m m' : Msg FN PN} (h : Semantics.EqE AC m m')
    (g : FunctionSymbolName) (hg1 : g ∉ S.ac) (hg2 : g ∉ S.c) :
    (∀ vs, Tamarin.Sub (.app g vs) m' →
      ∃ vs0, Tamarin.Sub (.app g vs0) m ∧ Semantics.EqE AC (.app g vs0) (.app g vs)) ∧
    (∀ vs, Tamarin.Sub (.app g vs) m →
      ∃ vs0, Tamarin.Sub (.app g vs0) m' ∧ Semantics.EqE AC (.app g vs0) (.app g vs)) := by
  induction h with
  | refl t => exact ⟨fun vs h => ⟨vs, h, .refl _⟩, fun vs h => ⟨vs, h, .refl _⟩⟩
  | symm _ ih => exact ⟨ih.2, ih.1⟩
  | trans _ _ ih1 ih2 =>
    refine ⟨fun vs h => ?_, fun vs h => ?_⟩
    · obtain ⟨vs1, h1, e1⟩ := ih2.1 vs h
      obtain ⟨vs0, h0, e0⟩ := ih1.1 vs1 h1
      exact ⟨vs0, h0, .trans e0 e1⟩
    · obtain ⟨vs1, h1, e1⟩ := ih1.2 vs h
      obtain ⟨vs0, h0, e0⟩ := ih2.2 vs1 h1
      exact ⟨vs0, h0, .trans e0 e1⟩
  | cong f pre post hab ih =>
    refine ⟨fun vs h => ?_, fun vs h => ?_⟩
    · rcases sub_app_iff.1 h with he | ⟨x, hx, hs⟩
      · simp only [Semantics.Term.app.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        exact ⟨_, .refl _, .cong _ pre post hab⟩
      · simp only [List.mem_append, List.mem_cons] at hx
        rcases hx with hx | rfl | hx
        · exact ⟨vs, .arg (by simp [hx]) hs, .refl _⟩
        · obtain ⟨vs0, h0, e0⟩ := ih.1 vs hs
          exact ⟨vs0, .arg (by simp) h0, e0⟩
        · exact ⟨vs, .arg (by simp [hx]) hs, .refl _⟩
    · rcases sub_app_iff.1 h with he | ⟨x, hx, hs⟩
      · simp only [Semantics.Term.app.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        exact ⟨_, .refl _, .symm (.cong _ pre post hab)⟩
      · simp only [List.mem_append, List.mem_cons] at hx
        rcases hx with hx | rfl | hx
        · exact ⟨vs, .arg (by simp [hx]) hs, .refl _⟩
        · obtain ⟨vs0, h0, e0⟩ := ih.2 vs hs
          exact ⟨vs0, .arg (by simp) h0, e0⟩
        · exact ⟨vs, .arg (by simp [hx]) hs, .refl _⟩
  | inst he θ =>
    rcases hax.sound _ he with ⟨f, i, j, hf, rfl⟩ | ⟨f, i, j, k, hf, rfl⟩
    · have hgf : g ≠ f := by
        rintro rfl
        rcases hf with hf | hf
        · exact hg1 hf
        · exact hg2 hf
      simp only [commEq, EquationTerm.inst_app, EquationTerm.inst_var, List.map_cons, List.map_nil]
      refine ⟨fun vs h => ?_, fun vs h => ?_⟩ <;>
      · rcases sub_app_iff.1 h with he | ⟨x, hx, hs⟩
        · simp only [Semantics.Term.app.injEq] at he
          exact absurd he.1 hgf
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl
          · exact ⟨vs, .arg (by simp) hs, .refl _⟩
          · exact ⟨vs, .arg (by simp) hs, .refl _⟩
    · have hgf : g ≠ f := by
        rintro rfl
        exact hg1 hf
      simp only [assocEq, EquationTerm.inst_app, EquationTerm.inst_var, List.map_cons, List.map_nil]
      refine ⟨fun vs h => ?_, fun vs h => ?_⟩
      · rcases sub_app_iff.1 h with he | ⟨x, hx, hs⟩
        · simp only [Semantics.Term.app.injEq] at he
          exact absurd he.1 hgf
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl
          · rcases sub_app_iff.1 hs with he | ⟨y, hy, hs'⟩
            · simp only [Semantics.Term.app.injEq] at he
              exact absurd he.1 hgf
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
              rcases hy with rfl | rfl
              · exact ⟨vs, .arg (by simp) hs', .refl _⟩
              · exact ⟨vs, .arg (List.mem_cons_of_mem _ (List.mem_singleton_self _))
                  (.arg (by simp) hs'), .refl _⟩
          · exact ⟨vs, .arg (List.mem_cons_of_mem _ (List.mem_singleton_self _))
              (.arg (List.mem_cons_of_mem _ (List.mem_singleton_self _)) hs), .refl _⟩
      · rcases sub_app_iff.1 h with he | ⟨x, hx, hs⟩
        · simp only [Semantics.Term.app.injEq] at he
          exact absurd he.1 hgf
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl
          · exact ⟨vs, .arg (List.mem_cons_self) (.arg (List.mem_cons_self) hs), .refl _⟩
          · rcases sub_app_iff.1 hs with he | ⟨y, hy, hs'⟩
            · simp only [Semantics.Term.app.injEq] at he
              exact absurd he.1 hgf
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
              rcases hy with rfl | rfl
              · exact ⟨vs, .arg (List.mem_cons_self)
                  (.arg (List.mem_cons_of_mem _ (List.mem_singleton_self _)) hs'), .refl _⟩
              · exact ⟨vs, .arg (List.mem_cons_of_mem _ (List.mem_singleton_self _)) hs', .refl _⟩

/-! ## Instances of terms without reducible symbols -/

section
variable [PubConst PN]

theorem irreducibleList_mem {sig : Signature} : ∀ l : List TheoryTerm,
    Term.irreducibleList sig l = true → ∀ a ∈ l, Term.irreducible sig a = true
  | [], _, a, ha => by cases ha
  | b :: l, h, a, ha => by
    simp only [Term.irreducibleList, Bool.and_eq_true] at h
    rcases List.mem_cons.1 ha with rfl | ha
    · exact h.1
    · exact irreducibleList_mem l h.2 a ha

/-- An application of a reducible symbol in an instance of a term without reducible symbols
    lies in the value of a variable. -/
theorem sub_inst_irreducible {sig : Signature} {θ : Semantics.GSubst FN PN} {g : FunctionSymbolName}
    {vs : List (Msg FN PN)} (hg : isReducible sig g = true) :
    ∀ t : TheoryTerm, Term.irreducible sig t = true → Tamarin.Sub (.app g vs) (t.inst θ) →
      ∃ x, Tamarin.Sub (.app g vs) (θ x) := by
  intro t
  induction t using Term.ind' with
  | hvar x => intro _ h; rw [Term.inst_var] at h; exact ⟨x, h⟩
  | hconst c => intro _ h; rw [Term.inst_pub] at h; cases h
  | happ f args ih =>
    intro ht h
    simp only [Term.irreducible, Bool.and_eq_true, Bool.not_eq_true'] at ht
    rw [Term.inst_app] at h
    rcases sub_app_iff.1 h with he | ⟨a, ha, hs⟩
    · simp only [Semantics.Term.app.injEq] at he
      rw [he.1, ht.1] at hg
      cases hg
    · obtain ⟨t, htm, rfl⟩ := List.mem_map.1 ha
      exact ih t htm (irreducibleList_mem args ht.2 t htm) hs

theorem isNat_sub {m : Msg FN PN} (h : m.IsNat) {g : FunctionSymbolName} {vs : List (Msg FN PN)}
    (hs : Tamarin.Sub (.app g vs) m) : g = BuiltinConstant.natOne ∨ g = BuiltinConstant.natPlus := by
  induction h with
  | one =>
    rcases sub_app_iff.1 hs with he | ⟨a, ha, _⟩
    · simp only [Semantics.Term.app.injEq] at he; exact .inl he.1
    · cases ha
  | plus _ _ ih jh =>
    rcases sub_app_iff.1 hs with he | ⟨a, ha, hsa⟩
    · simp only [Semantics.Term.app.injEq] at he; exact .inr he.1
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl
      · exact ih hsa
      · exact jh hsa

end

/-! ## Messages over the signature -/

/-- Numerals are built by sort even though their symbols do not appear
in the function declarations. In either case all arguments are built. -/
theorem built_app_cases {sig : Signature} {f : FunctionSymbolName} {args : List (Msg FN PN)} :
    Msg.Built sig (.app f args : Msg FN PN) ↔
      (sig.hasSym f args.length = true ∨ (sig.nat = true ∧ Msg.IsNat (.app f args))) ∧
      ∀ a ∈ args, a.Built sig := by
  constructor
  · intro h
    refine ⟨?_,built_app_args h⟩
    cases h with
    | app _ _ hf _ => exact .inl hf
    | nat _ hn h => exact .inr ⟨hn,h⟩
  · rintro ⟨hf | ⟨hn,h⟩,ha⟩
    · exact .app _ _ hf ha
    · exact .nat _ hn h

private theorem built_undeclared {sig : Signature} {f : FunctionSymbolName}
    (hf : sig.hasSym f 2 ≠ true) (a b : Msg FN PN) :
    Msg.Built sig (.app f [a,b]) ↔ sig.nat = true ∧ Msg.IsNat (.app f [a,b]) := by
  constructor
  · intro h
    exact (built_app_cases.mp h).1.resolve_left hf
  · exact fun h => .nat _ h.1 h.2

/-- Equality modulo associativity and commutativity preserves membership
in the message domain. This also covers the sorted addition symbol. -/
theorem built_of_eqE {sig : Signature} (hax : ACAxioms S AC) {a b : Msg FN PN}
    (h : Semantics.EqE AC a b) : a.Built sig ↔ b.Built sig := by
  induction h with
  | refl => exact Iff.rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih jh => exact ih.trans jh
  | cong f pre post eq ih =>
    rw [built_app_cases,built_app_cases,isNat_of_eqE hax (.cong f pre post eq)]
    simp only [List.length_append,List.length_cons,List.mem_append,List.mem_cons,
      or_imp,forall_and,forall_eq,ih]
  | @inst e he θ =>
    have nat := isNat_of_eqE hax (Semantics.EqE.inst he θ)
    rcases hax.sound _ he with ⟨f, i, j, _, rfl⟩ | ⟨f, i, j, k, _, rfl⟩
    · rw [(inst_commEq f i j θ).1,(inst_commEq f i j θ).2] at nat ⊢
      by_cases hf : sig.hasSym f 2 = true
      · simp [built_app_cases,hf,and_comm]
      · rw [built_undeclared hf,built_undeclared hf,nat]
    · rw [(inst_assocEq f i j k θ).1,(inst_assocEq f i j k θ).2] at nat ⊢
      by_cases hf : sig.hasSym f 2 = true
      · simp [built_app_cases,hf,and_assoc]
      · rw [built_undeclared hf,built_undeclared hf,nat]

/-! ## The fragment -/

namespace GraphSig

variable {sig : Signature}

/-- In the fragment, the left-hand side of every rewrite rule is an application of a
    reducible symbol that is not AC or commutative. -/
theorem roots (h : GraphSig sig) : ∀ r ∈ sig.rewriteRules, ∃ g ps, r.lhs = .app g ps ∧
    g ∉ (sigSyms sig).ac ∧ g ∉ (sigSyms sig).c ∧ isReducible sig g = true := by
  intro r hr0
  have hr := h.rewrite_sub hr0
  obtain ⟨g, ps, hl⟩ := h.lhsApp hr
  have hav := (h.avoid r hr).1
  rw [hl] at hav
  simp only [avoidsSyms, Bool.and_eq_true, Bool.not_eq_true'] at hav
  have hn : g ∉ acNames sig ++ cNames sig := fun hm => by
    rw [List.contains_iff_mem.2 hm] at hav; cases hav.1
  refine ⟨g, ps, hl, fun h1 => hn (List.mem_append_left _ h1),
    fun h2 => hn (List.mem_append_right _ h2), ?_⟩
  simp only [isReducible, Bool.or_eq_true, List.any_eq_true]
  exact .inl (.inl ⟨r, hr, by simp [hl]⟩)

end GraphSig

end Tamarin.Cert
