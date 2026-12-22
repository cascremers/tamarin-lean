import TamarinShared.ProtocolProofs.QuotientApplication
import TamarinShared.ProtocolProofs.GroundAC

namespace Tamarin.Semantics

variable {F P : Type} {E : List Equation}
noncomputable abbrev MsgE.binary (f : FunctionSymbolName) (x y : MsgE F P E) := MsgE.applySym f [x,y]

theorem Msg.cls_binary (f : FunctionSymbolName) (x y : Msg F P) :
    Msg.cls E (.app f [x,y]) = MsgE.binary f (Msg.cls E x) (Msg.cls E y) :=
  Msg.cls_app f [x,y]

theorem MsgE.associative_binary (f : String) (ha : (acEqs f)[0]'(by simp [acEqs]) ∈ E) :
    Std.Associative (MsgE.binary (F := F) (P := P) (E := E) f) := by
  constructor
  intro x y z
  induction x using Quotient.inductionOn with | _ x =>
    induction y using Quotient.inductionOn with | _ y =>
      induction z using Quotient.inductionOn with | _ z =>
        change binary f (binary f (Msg.cls E x) (Msg.cls E y)) (Msg.cls E z) =
          binary f (Msg.cls E x) (binary f (Msg.cls E y) (Msg.cls E z))
        simp only [← Msg.cls_binary]
        exact Msg.cls_eq_iff.mpr (EqE.inst ha (fun i => if i = 0 then x else if i = 1 then y else z)).symm

theorem MsgE.commutative_binary (f : String) (hc : (acEqs f)[1]'(by simp [acEqs]) ∈ E) :
    Std.Commutative (MsgE.binary (F := F) (P := P) (E := E) f) := by
  constructor
  intro x y
  induction x using Quotient.inductionOn with | _ x =>
    induction y using Quotient.inductionOn with | _ y =>
      change binary f (Msg.cls E x) (Msg.cls E y) = binary f (Msg.cls E y) (Msg.cls E x)
      simp only [← Msg.cls_binary]
      exact Msg.cls_eq_iff.mpr (EqE.inst hc (fun i => if i = 0 then x else y))

end Tamarin.Semantics
