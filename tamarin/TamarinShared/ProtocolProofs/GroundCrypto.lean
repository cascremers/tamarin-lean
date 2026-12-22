import TamarinShared.ProtocolProofs.GroundAC

namespace Tamarin.Semantics.GroundExecution.RootReducer
variable {E : List Equation}

/-- Collect the exponents of nested powers. The underlying reducer may also
reorder the resulting product by the declared multiset equations for mult. -/
def powers (base : RootReducer E) (law : dhRewriteRules[0] ∈ E) : RootReducer E where
  reduce f xs := match f, xs with
    | "exp", [.app "exp" [x, y], z] => .app "exp" [x, base.reduce "mult" [y,z]]
    | _, _ => base.reduce f xs
  sound := by
    intro f xs
    split
    · rename_i x y z
      apply Msg.cls_eq_iff.mpr
      refine (EqE.cong "exp" [x] [] (Msg.cls_eq_iff.mp (base.sound "mult" [y,z]))).trans ?_
      exact (EqE.inst law (fun i => if i = 0 then x else if i = 1 then y else z)).symm
    · exact base.sound _ _

/-- Apply the signature-verification equation when both message and key match. -/
def signatures (base : RootReducer E) (law : Tamarin.Semantics.Signature.signing.rules[0] ∈ E) : RootReducer E where
  reduce f xs := match f, xs with
    | "verify", [.app "sign" [m, k], n, .app "pk" [l]] =>
      if m = n ∧ k = l then .app "true" [] else base.reduce f xs
    | _, _ => base.reduce f xs
  sound := by
    intro f xs
    split
    · rename_i m k n l
      split
      · obtain ⟨rfl, rfl⟩ := ‹m = n ∧ k = l›
        exact Msg.cls_eq_iff.mpr ((EqE.inst law (fun i => if i = 0 then m else k)).symm)
      · exact base.sound _ _
    · exact base.sound _ _

end Tamarin.Semantics.GroundExecution.RootReducer
