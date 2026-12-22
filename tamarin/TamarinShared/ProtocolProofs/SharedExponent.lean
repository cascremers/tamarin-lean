import TamarinShared.Common
import TamarinShared.DHExtras

namespace TamarinDyLean
open Tamarin Tamarin.Semantics

private abbrev power {F P : Type} (x y : Msg F P) : Msg F P := .app "exp" [x,y]

/-- Equality of two DH shared secrets with the same peer exponent determines
the other party's public share, by commutation and cancellation. -/
theorem cancel_shared_exponent {F P : Type} {E : List Equation}
    (included : dhEquations.all E.contains = true) (g x a b : Msg F P)
    (same : Msg.cls E (power (power g x) a) = Msg.cls E (power (power g x) b)) :
    Msg.cls E (power g a) = Msg.cls E (power g b) := by
  classical
  have mem : ∀ r ∈ dhEquations, r ∈ E := fun r hr => List.contains_iff_mem.mp (List.all_eq_true.mp included r hr)
  let inv : Msg F P := .app "inv" [x]
  have recover (z : Msg F P) : Tamarin.EqE E (power (power (power g x) z) inv) (power g z) := by
    have swap := (Tamarin.EqE.dh_exp mem g x z).trans
      ((Tamarin.EqE.exp2 (.refl _) (Tamarin.EqE.dh_comm mem x z)).trans (Tamarin.EqE.dh_exp mem g z x).symm)
    exact (Tamarin.EqE.exp2 swap (.refl inv)).trans ((Tamarin.EqE.dh_exp mem (power g z) x inv).trans
      ((Tamarin.EqE.exp2 (.refl _) (Tamarin.EqE.dh_inv mem x)).trans (Tamarin.EqE.dh_exp_one mem (power g z))))
  apply Msg.cls_eq_iff.mpr
  apply (eqE_iff _).2
  exact (recover a).symm.trans ((Tamarin.EqE.exp2 ((eqE_iff _).1 (Msg.cls_eq_iff.mp same)) (.refl inv)).trans (recover b))

end TamarinDyLean
