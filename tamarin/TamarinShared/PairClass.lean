import TamarinShared.Common
namespace Tamarin.Semantics

variable {F P : Type} {E : List Equation}

theorem pairClassCong {a b c d : Msg F P} (first : Msg.cls E a = Msg.cls E c)
    (second : Msg.cls E b = Msg.cls E d) :
    Msg.cls E (.app "pair" [a,b]) = Msg.cls E (.app "pair" [c,d]) :=
  Msg.cls_eq_iff.mpr ((EqE.cong "pair" [] [b] (Msg.cls_eq_iff.mp first)).trans
    (EqE.cong "pair" [c] [] (Msg.cls_eq_iff.mp second)))

theorem pairClassParts (fstEq : Tamarin.Semantics.Signature.pairing.rules[0] ∈ E)
    (sndEq : Tamarin.Semantics.Signature.pairing.rules[1] ∈ E) {a b c d : Msg F P}
    (same : Msg.cls E (.app "pair" [a,b]) = Msg.cls E (.app "pair" [c,d])) :
    Msg.cls E a = Msg.cls E c ∧ Msg.cls E b = Msg.cls E d := by
  have pairEq := Msg.cls_eq_iff.mp same
  constructor
  · apply Msg.cls_eq_iff.mpr
    exact (EqE.inst fstEq (fun i => if i = 0 then a else b)).symm.trans
      ((EqE.cong "fst" [] [] pairEq).trans (EqE.inst fstEq (fun i => if i = 0 then c else d)))
  · apply Msg.cls_eq_iff.mpr
    exact (EqE.inst sndEq (fun i => if i = 0 then a else b)).symm.trans
      ((EqE.cong "snd" [] [] pairEq).trans (EqE.inst sndEq (fun i => if i = 0 then c else d)))

end Tamarin.Semantics
