import TamarinShared.Common

namespace Tamarin.Semantics

/-- Application of a function symbol directly to message classes. -/
noncomputable def MsgE.applySym {F P : Type} {E : List Equation} (f : FunctionSymbolName)
    (xs : List (MsgE F P E)) : MsgE F P E :=
  Msg.cls E (.app f (xs.map (fun x => (Quotient.exists_rep x).choose)))

theorem Msg.cls_app {F P : Type} {E : List Equation} (f : FunctionSymbolName)
    (xs : List (Msg F P)) :
    Msg.cls E (.app f xs) = MsgE.applySym f (xs.map (Msg.cls E)) := by
  apply TamarinDyLean.cls_app_congr f []
  simp only [List.map_map, Function.comp_def, Msg.cls, Exists.choose_spec (Quotient.exists_rep _)]

end Tamarin.Semantics
