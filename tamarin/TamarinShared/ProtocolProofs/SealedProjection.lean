import TamarinShared.ProtocolProofs.SealedExposure
import TamarinShared.ProtocolProofs.ArgumentView

namespace Tamarin.Semantics.SealedExposure
open Exposure

def fork (a b : Stream) : Stream
  | .field false :: p => a p
  | .field true :: p => b p
  | _ => false

def project (side : Bool) (x : Stream) : Stream := fun p => x (.field side :: p)

def projectOp (op : Op) (xs : List Stream) : Stream :=
  match op,xs with
  | .pair,[a,b] => fork a b
  | .left,[a] => project false a
  | .right,[a] => project true a
  | .first,a::_ => a
  | .second,_::b::_ => b
  | .third,_::_::c::_ => c
  | .firstSecond,a::b::_ => fork a b
  | .rightSecond,_::b::_ => project true b
  | .firstThird,a::_::c::_ => fork a c
  | .xor,[a,b] => fun p => Bool.xor (a p) (b p)
  | .join,[a,b] => fun p => a p || b p
  | _,_ => blank

theorem visible_fork (a b : Stream) : visible (fork a b) = branch (visible a) (visible b) := by
  funext p
  cases p with
  | nil => rfl
  | cons side p => cases side <;> rfl

theorem visible_projectOp (op : Op) (xs : List Stream) :
    visible (projectOp op xs) = op.run (xs.map visible) := by
  cases op <;> rcases xs with _ | ⟨a,_ | ⟨b,_ | ⟨c,cs⟩⟩⟩ <;> first | rfl | exact visible_fork ..

def projectView : ArgumentView → List Stream → Stream
  | .primitive op, xs => projectOp op xs
  | .arg i, xs => xs[i]?.getD blank
  | .pair a b, xs => fork (projectView a xs) (projectView b xs)
  | .project side a, xs => project side (projectView a xs)
  | .projectArg side i, xs => project side (xs[i]?.getD blank)

theorem visible_projectView (v : ArgumentView) (xs : List Stream) :
    visible (projectView v xs) = v.run (xs.map visible) := by
  induction v with
  | primitive op => exact visible_projectOp op xs
  | arg i =>
    simp only [projectView,ArgumentView.run,List.getElem?_map]
    cases xs[i]? <;> rfl
  | pair a b ha hb => simp only [projectView,ArgumentView.run,visible_fork,ha,hb]
  | project side a ih => exact congrArg (fun x : Bits => fun p => x (side :: p)) ih

  | projectArg side i =>
    simp only [projectView,ArgumentView.run,List.getElem?_map]
    cases xs[i]? <;> rfl

end Tamarin.Semantics.SealedExposure
