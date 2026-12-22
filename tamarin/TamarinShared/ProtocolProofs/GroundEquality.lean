import TamarinShared.ProtocolProofs.GroundRows
import TamarinShared.ProtocolProofs.GroundReduction

namespace Tamarin.Semantics.GroundExecution

variable {T : Theory}

def equalArguments (rep : Representatives T.sig.equations) (row : Nat × List Message) : Bool :=
  match row.2 with
  | [x,y] => rep.repr x == rep.repr y
  | _ => false

/-- Directly discharge a two-argument equality restriction on a concrete trace. -/
theorem equality_of_rows (rep : Representatives T.sig.equations) (as : List (Application T)) (name : String)
    (checked : (rows as name).all (equalArguments rep) = true) (x y : Message) (t : Rat)
    (seen : (actionsTrace as).actionOccursAt ⟨name, false, [Msg.cls _ x, Msg.cls _ y]⟩ t) :
    EqE T.sig.equations x y := by
  obtain ⟨⟨q,args⟩, hr, _, same⟩ := row_of_occurs seen
  have good := List.all_eq_true.mp checked (q,args) hr
  unfold equalArguments at good
  split at good
  · rename_i u v h
    change args = [u,v] at h
    subst args
    change [Msg.cls _ u, Msg.cls _ v] = [Msg.cls _ x, Msg.cls _ y] at same
    simp only [List.cons.injEq, and_true] at same
    apply Msg.cls_eq_iff.mp
    exact same.1.symm.trans ((rep.sound u).symm.trans
      ((congrArg (Msg.cls _) (eq_of_beq good)).trans ((rep.sound v).trans same.2)))
  · contradiction

end Tamarin.Semantics.GroundExecution
