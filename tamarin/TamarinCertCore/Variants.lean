/-
  The variants of the protocol rules.

  A rule that applies a reducible function symbol (the outermost symbol of an equation's
  left-hand side) has instances that reduce, and the normal form of such an instance is not
  an instance of the rule as written. Tamarin therefore replaces each protocol rule by its
  variants modulo the equations, and the protocol nodes of a normal dependency graph are
  instances of variants, with terms in normal form.

  The checker's dependency graphs take their protocol rules from the theory it is run on
  (`dgRules`); for a theory `T` with variants `V` it is run on `T.withRules V`
  (`Cert/DGraph.lean`). `VariantsComplete T V` says that `V` is a complete set of variants:
  a normal form modulo the axioms of AC and commutative symbols of every instance of a rule of
  `T` is an instance of a rule of `V` (`NfFacts`, `IsNormalFormOf`). It is the only thing
  that the normal-form theorem (`Cert/NormalForm/`) needs of `V`.

  The check `trivialVariants`: no protocol rule uses a reducible function symbol. Then the
  rules as written are a complete set of variants, if an instance of a term without
  reducible function symbols under values in normal form modulo the axioms is in normal form
  modulo the axioms (`variantsComplete_of_instNormal`); `SigCertB.variantsComplete_of_trivial`
  (`Cert/AC/Rules.lean`) is the instance for the fragment with AC symbols, which contains
  the signatures of `SigCert` (`SigCert.toB`).
-/
import TamarinCertCore.Free
import TamarinCertCore.DGraph

namespace Tamarin.Cert

open Tamarin.Semantics

set_option linter.unusedSimpArgs false

/-- No protocol rule of `T` uses a reducible function symbol (`Term.irreducible`). -/
def trivialVariants (T : Theory) : Bool :=
  T.rules.all fun r => (r.premises ++ r.actions ++ r.conclusions).all fun f => f.args.all (Term.irreducible T.sig)

variable {FN PN : Type} [PubConst PN] [DecidableEq FN] [DecidableEq PN]

/-! ## Complete sets of variants -/

/-- `m` is a normal form of `m0`: in normal form modulo the axioms and equal to `m0` modulo the
    equations; a message over the signature if `m0` is one. -/
def IsNormalFormOf (sig : Signature) (m0 m : Msg FN PN) : Prop :=
  (m0.Built sig → m.Built sig) ∧ IrreducibleMod sig.acEquations sig.rewriteRules m ∧
    Semantics.EqE sig.equations m0 m

/-- The terms `lv` under `σ` are normal forms of the terms `lr` under `θ`, one by one. -/
def NfTerms (sig : Signature) (σ θ : Semantics.GSubst FN PN) :
    List TheoryTerm → List TheoryTerm → Prop
  | [], [] => True
  | tv :: lv, tr :: lr => IsNormalFormOf sig (tr.inst θ) (tv.inst σ) ∧ NfTerms sig σ θ lv lr
  | _, _ => False

/-- The facts `lv` under `σ` are the facts `lr` under `θ` with every argument replaced by a
    normal form of it. -/
def NfFacts (sig : Signature) (σ θ : Semantics.GSubst FN PN) :
    List (Semantics.Fact TheoryTerm) → List (Semantics.Fact TheoryTerm) → Prop
  | [], [] => True
  | fv :: lv, fr :: lr => fv.name = fr.name ∧ fv.persistent = fr.persistent ∧
      NfTerms sig σ θ fv.args fr.args ∧ NfFacts sig σ θ lv lr
  | _, _ => False

variable (FN PN) in
/-- **`V` is a complete set of variants of the protocol rules of `T`**: for every rule and
    every valuation with values in normal form modulo the axioms, the rule's facts under the
    valuation, each argument replaced by a normal form modulo the axioms, are the facts of an
    instance of a rule of `V` (one valuation for the whole rule). The dependency graphs hold
    the canonical representatives of these normal forms (`Fact.instC`). -/
def VariantsComplete (T : Theory) (V : List Semantics.Rule) : Prop :=
  ∀ ru ∈ T.rules, ∀ θ : Semantics.GSubst FN PN, θ.RespectsSorts T.sig →
    (∀ x, IrreducibleMod T.sig.acEquations T.sig.rewriteRules (θ x)) →
    ∃ v ∈ V, ∃ σ : Semantics.GSubst FN PN, σ.RespectsSorts T.sig ∧
      NfFacts T.sig σ θ v.premises ru.premises ∧
      NfFacts T.sig σ θ v.actions ru.actions ∧
      NfFacts T.sig σ θ v.conclusions ru.conclusions

omit [DecidableEq FN] [DecidableEq PN] in
/-- The terms of a list without reducible function symbols, under values in normal form modulo
    the axioms, are their own normal forms, if such instances are in normal form. -/
theorem NfTerms.refl {sig : Signature} {θ : Semantics.GSubst FN PN} :
    ∀ l : List TheoryTerm,
      (∀ t ∈ l, IrreducibleMod sig.acEquations sig.rewriteRules (t.inst θ)) → NfTerms sig θ θ l l
  | [], _ => trivial
  | t :: l, h => ⟨⟨id, h t (by simp), .refl _⟩, NfTerms.refl l (fun u hu => h u (by simp [hu]))⟩

omit [DecidableEq FN] [DecidableEq PN] in
theorem NfFacts.refl {sig : Signature} {θ : Semantics.GSubst FN PN} :
    ∀ l : List (Semantics.Fact TheoryTerm),
      (∀ f ∈ l, ∀ t ∈ f.args, IrreducibleMod sig.acEquations sig.rewriteRules (t.inst θ)) →
      NfFacts sig θ θ l l
  | [], _ => trivial
  | f :: l, h => ⟨rfl, rfl, NfTerms.refl f.args (h f (by simp)),
      NfFacts.refl l (fun g hg => h g (by simp [hg]))⟩

omit [DecidableEq FN] [DecidableEq PN] in
/-- **Rules without reducible function symbols are their own complete set of variants**, for
    a signature in which an instance of a term without reducible function symbols under
    values in normal form modulo the axioms is in normal form modulo the axioms (`hin`:
    `EqFacts.instNormal`, `Cert/System.lean`). -/
theorem variantsComplete_of_instNormal {T : Theory} (h : trivialVariants T = true)
    (hin : ∀ θ : Semantics.GSubst FN PN,
      (∀ x, IrreducibleMod T.sig.acEquations T.sig.rewriteRules (θ x)) →
      ∀ t : TheoryTerm, Term.irreducible T.sig t = true →
        IrreducibleMod T.sig.acEquations T.sig.rewriteRules (t.inst θ)) :
    VariantsComplete FN PN T T.rules := by
  intro ru hru θ hθ hirr
  have key : ∀ l : List (Semantics.Fact TheoryTerm),
      (∀ f ∈ l, f ∈ ru.premises ++ ru.actions ++ ru.conclusions) → NfFacts T.sig θ θ l l := by
    intro l hl
    refine NfFacts.refl l (fun f hf t ht => hin θ hirr t ?_)
    exact List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 h ru hru) f (hl f hf)) t ht
  exact ⟨ru, hru, θ, hθ, key _ (fun f hf => by simp [hf]), key _ (fun f hf => by simp [hf]),
    key _ (fun f hf => by simp [hf])⟩

end Tamarin.Cert
