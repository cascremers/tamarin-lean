/-
  Certifying Tamarin's proofs, theories with C and AC symbols: normal forms modulo the axioms,
  and the two properties of an equational theory that the checker's model side rests on.

  For a theory with rewrite rules `R` and axioms `AC` (`Signature.rewriteRules`,
  `Signature.acEquations`), a message is in normal form when no message equal to it modulo
  the axioms has a redex: `IrreducibleMod AC R`. Without axioms it is `Irreducible R`
  (`irreducibleMod_nil`).

  `UniqueNF AC R`: two normal forms that are equal modulo the rules and the axioms are equal
  modulo the axioms. With canonical representatives (`cn`, `Cert/AC/Canon.lean`) they are
  then the same message (`cn_eq_of_normal`, `Cert/NormalForm/Canon.lean`; for facts
  `sfact_cn_eq_of_cls`, `Cert/NodeSem.lean`). Subterm-convergent, confluent rules without axioms have `UniqueNF []`
  (`uniqueNF_of_confluent`, `Cert/NodeSem.lean`).
-/
import TamarinCertCore.AC.Canon
import Tamarin.Semantics

namespace Tamarin.Cert

open Tamarin.Semantics

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

variable {FN PN : Type} {AC R : List Equation}

/-! ## Normal forms modulo the axioms -/

/-- **Normal form modulo the axioms**: no message equal to `m` modulo `AC` has a redex of
    `R`. -/
def IrreducibleMod (AC R : List Equation) (m : Msg FN PN) : Prop :=
  ∀ m', Semantics.EqE AC m m' → Irreducible R m'

theorem IrreducibleMod.irreducible {m : Msg FN PN} (h : IrreducibleMod AC R m) : Irreducible R m :=
  h m (.refl m)

theorem IrreducibleMod.congr {m m' : Msg FN PN} (he : Semantics.EqE AC m m')
    (h : IrreducibleMod AC R m) : IrreducibleMod AC R m' :=
  fun u hu => h u (.trans he hu)

/-- Without axioms, normal form modulo the axioms is irreducibility. -/
theorem irreducibleMod_nil {m : Msg FN PN} : IrreducibleMod [] R m ↔ Irreducible R m :=
  ⟨fun h => h.irreducible, fun h _ he => Semantics.EqE.eq_of_nil he ▸ h⟩

/-- A step rewrites the term or a proper subterm at its root. -/
theorem redex_of_step {m u : Msg FN PN} (h : Tamarin.Step R m u) :
    ∃ v, (v = m ∨ SubSynt v m) ∧ ∃ e ∈ R, ∃ θ : Nat → Msg FN PN, v = e.lhs.inst θ := by
  induction h with
  | root hr θ => exact ⟨_, .inl rfl, _, hr, θ, rfl⟩
  | arg f pre post _ ih =>
    obtain ⟨v, hv, rest⟩ := ih
    refine ⟨v, .inr ?_, rest⟩
    rcases hv with rfl | hv
    · exact .arg (by simp)
    · exact .trans hv (.arg (by simp))

/-! ## Unique normal forms -/

variable (FN PN) in
/-- **Normal forms are unique modulo the axioms**: two messages in normal form that are equal
    modulo the rules and the axioms are equal modulo the axioms. -/
def UniqueNF (AC R : List Equation) : Prop :=
  ∀ a b : Msg FN PN, IrreducibleMod AC R a → IrreducibleMod AC R b →
    Semantics.EqE (R ++ AC) a b → Semantics.EqE AC a b

section Canon

variable {S : ACSyms}

/-- The canonical representative of a normal form is a normal form. -/
theorem IrreducibleMod.cn (hax : ACAxioms S AC) {m : Msg FN PN} (h : IrreducibleMod AC R m) :
    IrreducibleMod AC R (cn S m) :=
  h.congr (eqE_cn hax m)

end Canon

end Tamarin.Cert
