import TamarinShared.Equations.Identities
namespace Tamarin
open Semantics
set_option linter.unusedSectionVars false
variable {FN PN : Type} [DecidableEq FN] [DecidableEq PN]
namespace Flat
def chain (c : String) : List (Semantics.Msg FN PN) → Semantics.Msg FN PN
  | [] => .app c []
  | [x] => x
  | x :: y :: r => .app c [x, chain c (y :: r)]
end Flat
local notation:70 a:70 " ⋆ " b:71 => Semantics.Term.app "mult" [a, b]
local notation:max a:max "⁻¹" => Semantics.Term.app "inv" [a]
local notation "𝟙" => Semantics.Term.app "one" []
local notation:75 a:76 " ^^ " b:75 => Semantics.Term.app "exp" [a, b]
section Group
variable {E : List Equation}
variable (hE : ∀ r ∈ dhEquations, r ∈ E)
include hE
/-- A chain of products is the product of its elements. -/
theorem EqE.chain_prodL : ∀ {L : List (Semantics.Msg FN PN)}, L ≠ [] → EqE E (Flat.chain "mult" L) (prodL L)
  | [], h => absurd rfl h
  | [x], _ => (EqE.dh_one hE x).symm
  | x :: y :: r, _ => EqE.mul2 (.refl x) (EqE.chain_prodL (L := y :: r) (by simp))

end Group
/-- The normal form of the quotient of the products of two lists of atoms, as `dhOfFactors`
    prints it: `1` if both lists are empty, the product of the first list if the second is
    empty, the inverse of the product of the second if the first is empty, and otherwise the
    product of the first list and the inverse of the product of the second, with the factors
    in the order `le`. For example, the lists `[a, a]` and `[b, c]` give `a*a*inv(b*c)`. -/
def groupMsg (le : Semantics.Msg FN PN → Semantics.Msg FN PN → Bool) :
    List (Semantics.Msg FN PN) → List (Semantics.Msg FN PN) → Semantics.Msg FN PN
  | [], [] => 𝟙
  | ps, [] => Flat.chain "mult" ps
  | [], ns => (Flat.chain "mult" ns)⁻¹
  | ps, ns => Flat.chain "mult" ((ps ++ [(Flat.chain "mult" ns)⁻¹]).mergeSort le)

/-- **The normal form equals the quotient** modulo the equations. -/
theorem EqE.quot_groupMsg {E : List Equation} (hE : ∀ r ∈ dhEquations, r ∈ E)
    (le : Semantics.Msg FN PN → Semantics.Msg FN PN → Bool) (PS NS : List (Semantics.Msg FN PN)) :
    EqE E (quot PS NS) (groupMsg le PS NS) := by
  rcases PS with _ | ⟨x, l⟩ <;> rcases NS with _ | ⟨y, l'⟩
  · exact EqE.dh_inv hE 𝟙
  · show EqE E (𝟙 ⋆ (prodL (y :: l'))⁻¹) (Flat.chain "mult" (y :: l'))⁻¹
    exact (EqE.one_mul hE _).trans (EqE.inv1 (EqE.chain_prodL hE (by simp)).symm)
  · show EqE E (prodL (x :: l) ⋆ 𝟙⁻¹) (Flat.chain "mult" (x :: l))
    exact ((EqE.mul2 (.refl _) (EqE.inv_one hE)).trans (EqE.dh_one hE _)).trans
      (EqE.chain_prodL hE (by simp)).symm
  · show EqE E (prodL (x :: l) ⋆ (prodL (y :: l'))⁻¹)
      (Flat.chain "mult" ((x :: l ++ [(Flat.chain "mult" (y :: l'))⁻¹]).mergeSort le))
    have hi : EqE E (prodL (y :: l'))⁻¹ (Flat.chain "mult" (y :: l'))⁻¹ :=
      EqE.inv1 (EqE.chain_prodL hE (by simp)).symm
    have hne : (x :: l ++ [(Flat.chain "mult" (y :: l'))⁻¹]).mergeSort le ≠ [] := fun e => by
      have := (List.mergeSort_perm (x :: l ++ [(Flat.chain "mult" (y :: l'))⁻¹]) le).length_eq
      rw [e] at this
      simp at this
    have h1 := (EqE.chain_prodL hE hne).trans (EqE.prodL_perm hE (List.mergeSort_perm _ le))
    have h2 : EqE E (prodL (x :: l ++ [(Flat.chain "mult" (y :: l'))⁻¹]))
        (prodL (x :: l) ⋆ (Flat.chain "mult" (y :: l'))⁻¹) :=
      (EqE.prodL_append hE _ _).trans (EqE.mul2 (.refl _) (EqE.dh_one hE _))
    exact ((EqE.mul2 (.refl _) hi).trans h2.symm).trans h1.symm
end Tamarin
