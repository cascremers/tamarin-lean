import TamarinShared.ProtocolProofs.SealedProjection
import TamarinShared.ProtocolProofs.OpaqueFlow

namespace Tamarin.Semantics.SealedExposure.SymmetricProjection
open Exposure
variable {E : List Equation}
abbrev Views := FunctionSymbolName → ArgumentView
abbrev Value (E : List Equation) := MsgE FV PV E × Stream

noncomputable def operate (ops : Views) (lock : MsgE FV PV E → Bool) (f : FunctionSymbolName) (xs : List (Value E)) : Stream :=
  match f.text,xs with
  | "senc",[body,key] => if lock key.1 then close body.2 else body.2
  | "sdec",[body,key] => if lock key.1 then unlock body.2 else body.2
  | _,_ => projectView (ops f) (xs.map Prod.snd)

noncomputable def model (ops : Views) (lock : MsgE FV PV E → Bool) (tag : Nat) : EquationModel FV PV (Value E) where
  fresh n := (Msg.cls E (.fresh n),fun _ => decide (n = tag))
  pub s := (Msg.cls E (.pub s),blank)
  app f xs := (MsgE.applySym f (xs.map Prod.fst),operate ops lock f xs)

theorem payload (ops : Views) (lock : MsgE FV PV E → Bool) (tag : Nat) (x : M) : ((model ops lock tag).eval x).1 = Msg.cls E x := by
  induction x using Msg.ind with
  | hfresh => rfl
  | hpub => rfl
  | happ f xs ih =>
    rw [Msg.cls_app]
    change MsgE.applySym f (((model ops lock tag).evalList xs).map Prod.fst) = _
    rw [EquationModel.evalList_eq_map,List.map_map]
    exact congrArg (MsgE.applySym f) (List.map_congr_left ih)

theorem round (b : Bool) (x : Stream) :
    (if b then unlock (if b then close x else x) else (if b then close x else x)) = x := by cases b <;> rfl

def views (ops : Views) (f : FunctionSymbolName) : Option ArgumentView :=
  if f.text = "senc" ∨ f.text = "sdec" then none else some (ops f)

noncomputable abbrev inspect (ops : Views) (lock : MsgE FV PV E → Bool) (tag : Nat) (m : M) :=
  visible ((model ops lock tag).eval m).2

noncomputable def observer {ops : Views} {lock : MsgE FV PV E → Bool} {tag : Nat} (ok : (model ops lock tag).Respects E) :
    OpaqueFlow.Observer E (views ops) where
  view x := visible ((model ops lock tag).onClass ok x).2
  literal _ := rfl
  ordinary f xs op eq := by
    unfold views at eq
    split at eq
    · contradiction
    · rename_i plain
      obtain rfl := Option.some.inj eq
      have ordinary (args : List (Value E)) : operate ops lock f args = projectView (ops f) (args.map Prod.snd) := by
        unfold operate
        split <;> first | rfl | exact False.elim (plain (.inl rfl)) | exact False.elim (plain (.inr rfl)) | grind
      change visible (operate ops lock f ((model ops lock tag).evalList xs)) = _
      rw [ordinary,visible_projectView,EquationModel.evalList_eq_map,List.map_map,List.map_map]
      rfl

theorem protectedPayload {ops : Views} {lock : MsgE FV PV E → Bool} {tag : Nat} {body key : M}
    (sealed : lock (Msg.cls E key) = true) : inspect ops lock tag (.app "senc" [body,key]) = clear := by
  change visible (if lock ((model ops lock tag).eval key).1 then close _ else _) = _
  rw [payload,sealed,ite_eq_left rfl,visible_close]

theorem sealClear {ops : Views} {lock : MsgE FV PV E → Bool} {tag : Nat} {body key : M}
    (clean : inspect ops lock tag body = clear) : inspect ops lock tag (.app "senc" [body,key]) = clear := by
  change visible (if lock ((model ops lock tag).eval key).1 then close _ else _) = _
  split
  · exact visible_close _
  · exact clean

theorem transparent {ops : Views} {lock : MsgE FV PV E → Bool} {tag : Nat} {body key : M}
    (openKey : lock (Msg.cls E key) = false) : inspect ops lock tag (.app "senc" [body,key]) = inspect ops lock tag body := by
  change visible (if lock ((model ops lock tag).eval key).1 then close _ else _) = _
  rw [payload,openKey,ite_eq_right (by decide : ¬ false = true)]

theorem decrypt {ops : Views} {lock : MsgE FV PV E → Bool} {tag : Nat} {body key : M}
    (openKey : lock (Msg.cls E key) = false) : inspect ops lock tag (.app "sdec" [body,key]) = inspect ops lock tag body := by
  change visible (if lock ((model ops lock tag).eval key).1 then unlock _ else _) = _
  rw [payload,openKey,ite_eq_right (by decide : ¬ false = true)]

end Tamarin.Semantics.SealedExposure.SymmetricProjection
