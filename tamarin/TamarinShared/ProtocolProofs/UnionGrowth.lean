import TamarinShared.ProtocolProofs.ExposureAlgebra

namespace Tamarin.Semantics.UnionGrowth
open Exposure
/-- Each pair projection has a natural weight. Union adds the two weights and
one, while XOR uses bitwise exclusive-or. -/
abbrev Weight := List Bool → Nat
private def zero : Weight := fun _ => 0
private def branch (a b : Weight) : Weight
  | [] => 0
  | false::p => a p
  | true::p => b p

private def apply (op : Op) (xs : List Weight) : Weight :=
  match op,xs with
  | .pair,[a,b] => branch a b
  | .left,[a] => fun p => a (false::p)
  | .right,[a] => fun p => a (true::p)
  | .first,a::_ => a
  | .second,_::b::_ => b
  | .third, _ :: _ :: c :: _ => c
  | .firstThird,a::_::b::_ => branch a b
  | .join,[a,b] => fun p => a p + b p + 1
  | .xor,[a,b] => fun p => a p ^^^ b p
  | _,_ => zero

private def model (F P : Type) : EquationModel F P Weight where
  fresh _ := zero
  pub _ := zero
  app f xs := apply (operation f) xs

variable {F P : Type}

private theorem respects {E : List Equation} (allowed : ∀ e ∈ E, e ∈ Exposure.equations) :
    (model F P).Respects E := by
  intro e he σ
  have mem := allowed e he
  simp only [Exposure.equations,List.mem_append,Signature.pairing,Signature.symmetricEncryption,
    Signature.asymmetricEncryption,Signature.signing,Signature.revealingSigning,acEqs,
    dhRewriteRules,dhIdentities,dhCompletionRules,xorRewriteRules,List.mem_cons,List.not_mem_nil,or_false,or_assoc] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | rfl
    | funext p; change Nat.xor (Nat.xor _ _) _ = _; exact Exposure.natCancelRight ..
    | funext p; change Nat.xor _ (Nat.xor _ _) = _; exact Exposure.natCancelLeft ..
    | funext p; change Nat.xor (Nat.xor _ _) (Nat.xor _ _) = Nat.xor _ _; exact Exposure.natCancelMiddle ..
    | funext p
      change _ + (_ + _ + 1) + 1 = (_ + _ + 1) + _ + 1
      omega
    | funext p
      change _ + _ + 1 = _ + _ + 1
      omega
    | funext p
      exact (Nat.xor_assoc ..).symm
    | funext p
      exact Nat.xor_comm ..
    | funext p
      exact Nat.xor_zero ..
    | funext p
      exact Nat.xor_self ..

theorem no_self_extension {E : List Equation} (allowed : ∀ e ∈ E, e ∈ Exposure.equations)
    (x d : Msg F P) : ¬ EqE E x (.app "union" [x,d]) := by
  intro eq
  have sizes := congrFun ((model F P).sound (respects allowed) eq) []
  change (model F P).eval x [] = (model F P).eval x [] + (model F P).eval d [] + 1 at sizes
  omega

end Tamarin.Semantics.UnionGrowth
