import TamarinShared.ProtocolProofs.DHObservation
import TamarinShared.ProtocolProofs.OpaqueFlow

namespace Tamarin.Semantics.DHProjection
open Exposure
open DHObservation (View Public zero)

def visible (v : View) : Bits := fun p => !(v p).1 == 0 || (v p).2 0

theorem clear_iff (v : View) : visible v = clear ↔ Public v := by
  constructor
  · intro eq p
    have h := congrFun eq p
    simpa [visible,clear] using h
  · intro h
    funext p
    simp [visible,(h p).1,(h p).2,clear]

inductive Shape where | blank | arg (n : Nat) | fork (left right : Shape) | proj (right : Bool) (inner : Shape)

def Shape.run : Shape → List View → View
  | .blank,_ => zero
  | .arg n,xs => xs[n]?.getD zero
  | .fork a b,xs => DHObservation.pair (a.run xs) (b.run xs)
  | .proj side a,xs => fun p => a.run xs (side :: p)
def Shape.syntax : Shape → ArgumentView
  | .blank => .primitive .opaque
  | .arg n => .arg n
  | .fork a b => .pair a.syntax b.syntax
  | .proj side a => .project side a.syntax

theorem Shape.sound (s : Shape) (xs : List View) : visible (s.run xs) = s.syntax.run (xs.map visible) := by
  induction s with
  | blank => rfl
  | arg n =>
    simp only [Shape.run,Shape.syntax,ArgumentView.run,List.getElem?_map]
    cases xs[n]? <;> rfl
  | fork a b ha hb =>
    change visible (DHObservation.pair _ _) = branch _ _
    rw [← ha,← hb]
    funext p
    cases p with | nil => rfl | cons s p => cases s <;> rfl
  | proj s a ih =>
    exact congrArg (fun v : Bits => fun p => v (s :: p)) ih

end Tamarin.Semantics.DHProjection
