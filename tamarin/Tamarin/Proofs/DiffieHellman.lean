import Tamarin.Semantics.BuiltinEquationalTheories
import Tamarin.Semantics.Lemmas

/-! The completed DH rewrite rules hold under the seven public axioms. The quotient
by those axioms has a commutative multiplication with unit and inverses. -/

namespace Tamarin.Semantics
namespace DH

variable {FN PN : Type}
private abbrev Q (FN PN : Type) := MsgE FN PN dhBasis

private def times (x y : Q FN PN) : Q FN PN := Quotient.liftOn₂ x y
  (fun a b => Msg.cls dhBasis (.app "mult" [a, b])) (by
    intro a b c d hac hbd
    exact Quotient.sound ((EqE.cong "mult" [] [b] hac).trans (EqE.cong "mult" [c] [] hbd)))

private def inverse (x : Q FN PN) : Q FN PN := Quotient.liftOn x
  (fun a => Msg.cls dhBasis (.app "inv" [a])) (by
    intro a b h
    exact Quotient.sound (EqE.cong "inv" [] [] h))

private def one : Q FN PN := Msg.cls dhBasis (.app "one" [])

local infixl:70 " ⋆ " => times
local postfix:max "⁻¹" => inverse
local notation "𝟙" => one

private theorem assoc (x y z : Q FN PN) : (x ⋆ y) ⋆ z = x ⋆ (y ⋆ z) := by
  induction x using Quotient.inductionOn with | _ a =>
    induction y using Quotient.inductionOn with | _ b =>
      induction z using Quotient.inductionOn with | _ c =>
        apply Quotient.sound
        exact (EqE.inst (e := ⟨.app "mult" [.var 0, .app "mult" [.var 1, .var 2]],
            .app "mult" [.app "mult" [.var 0, .var 1], .var 2]⟩) (by decide +kernel)
          (fun n => match n with | 0 => a | 1 => b | _ => c)).symm

private theorem comm (x y : Q FN PN) : x ⋆ y = y ⋆ x := by
  induction x using Quotient.inductionOn with | _ a =>
    induction y using Quotient.inductionOn with | _ b =>
      apply Quotient.sound
      exact EqE.inst (e := ⟨.app "mult" [.var 0, .var 1], .app "mult" [.var 1, .var 0]⟩)
        (by decide +kernel) (fun n => if n = 0 then a else b)

private theorem unit (x : Q FN PN) : x ⋆ 𝟙 = x := by
  induction x using Quotient.inductionOn with | _ a =>
    apply Quotient.sound
    exact EqE.inst (e := ⟨.app "mult" [.var 0, .app "one" []], .var 0⟩)
      (by decide +kernel) (fun _ => a)

private theorem cancel (x : Q FN PN) : x ⋆ x⁻¹ = 𝟙 := by
  induction x using Quotient.inductionOn with | _ a =>
    apply Quotient.sound
    exact EqE.inst (e := ⟨.app "mult" [.var 0, .app "inv" [.var 0]], .app "one" []⟩)
      (by decide +kernel) (fun _ => a)

local instance : Std.Associative (@times FN PN) := ⟨assoc⟩
local instance : Std.Commutative (@times FN PN) := ⟨comm⟩

private theorem uniqueInv {x y : Q FN PN} (h : x ⋆ y = 𝟙) : x⁻¹ = y := by
  calc x⁻¹ = x⁻¹ ⋆ (x ⋆ y) := by rw [h, unit]
       _ = y ⋆ (x ⋆ x⁻¹) := by ac_rfl
       _ = y := by rw [cancel, unit]

private theorem double (x : Q FN PN) : (x⁻¹)⁻¹ = x := uniqueInv ((comm _ _).trans (cancel x))

private theorem invOne : (𝟙 : Q FN PN)⁻¹ = 𝟙 := uniqueInv (unit _)

private theorem invProduct (x y : Q FN PN) : (x ⋆ y)⁻¹ = x⁻¹ ⋆ y⁻¹ := by
  apply uniqueInv
  calc (x ⋆ y) ⋆ (x⁻¹ ⋆ y⁻¹) = (x ⋆ x⁻¹) ⋆ (y ⋆ y⁻¹) := by ac_rfl
       _ = 𝟙 := by rw [cancel, cancel, unit]

private theorem cancelTail (x y : Q FN PN) : x ⋆ (x⁻¹ ⋆ y) = y := by
  rw [← assoc, cancel, comm, unit]

private theorem peel (x y : Q FN PN) : (x ⋆ y)⁻¹ ⋆ y = x⁻¹ := by
  rw [invProduct, assoc, comm y⁻¹ y, cancel, unit]

/-- Each completion rule is a consequence of the public DH equations, for every
substitution of ground messages. -/
theorem completion_sound {r : Equation} (hr : r ∈ dhCompletionRules) (θ : Nat → Msg FN PN) :
    EqE dhBasis (r.lhs.inst θ) (r.rhs.inst θ) := by
  simp only [dhCompletionRules, List.mem_cons, List.not_mem_nil, or_false] at hr
  let x := Msg.cls dhBasis (θ 0)
  let y := Msg.cls dhBasis (θ 1)
  let z := Msg.cls dhBasis (θ 2)
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals apply Quotient.exact (s := Msg.setoid FN PN dhBasis)
  · exact double x
  · exact invOne (FN := FN) (PN := PN)
  · exact (invProduct x y).symm
  · exact peel x y
  · exact (invProduct x⁻¹ y).trans (congrArg (fun w => w ⋆ y⁻¹) (double x))
  · exact cancelTail x y
  · exact (assoc x⁻¹ y⁻¹ z).symm.trans (congrArg (fun w => w ⋆ z) (invProduct x y).symm)
  · exact (assoc (x ⋆ y)⁻¹ y z).symm.trans (congrArg (fun w => w ⋆ z) (peel x y))

end DH

/-- The extra axioms in the completed presentation come from DH. -/
theorem Signature.mem_completed_iff {sig : Signature} {e : Equation} :
    e ∈ sig.rewriteRules ++ sig.acEquations ↔
      e ∈ sig.equations ∨ (sig.dh = true ∧ e ∈ dhCompletionRules) := by
  unfold Signature.rewriteRules Signature.acEquations Signature.equations dhBasis dhRewriteRules
  cases sig.multiset <;> cases sig.xor <;> cases sig.dh <;> cases sig.bp <;> cases sig.nat <;>
    simp [List.mem_flatMap] <;> grind

theorem Signature.dhBasis_sub {sig : Signature} (hdh : sig.dh = true) {e : Equation}
    (he : e ∈ dhBasis) : e ∈ sig.equations := by
  simp [Signature.equations, hdh, he]

theorem Signature.acEquations_sub {sig : Signature} {e : Equation}
    (he : e ∈ sig.acEquations) : e ∈ sig.equations := by
  revert he
  unfold Signature.equations Signature.acEquations dhBasis
  cases sig.multiset <;> cases sig.xor <;> cases sig.dh <;> cases sig.bp <;> cases sig.nat <;>
    simp [List.mem_flatMap] <;> grind

/-- In every signature, the public equations generate the same congruence as the
completed rules together with the structural laws. Other enabled operators and
user equations may occur on either side of a ground instance. -/
theorem Signature.eqE_iff_completed {sig : Signature} {FN PN : Type} {a b : Msg FN PN} :
    EqE sig.equations a b ↔ EqE (sig.rewriteRules ++ sig.acEquations) a b := by
  constructor
  · exact EqE.mono fun _ he => mem_completed_iff.mpr (.inl he)
  · apply EqE.of_instances
    intro e he θ
    rcases mem_completed_iff.mp he with stated | ⟨hdh, completion⟩
    · exact .inst stated θ
    · exact (DH.completion_sound completion θ).mono (fun _ => dhBasis_sub hdh)

end Tamarin.Semantics
