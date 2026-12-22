import TamarinShared.ProtocolProofs.GroundRows
import TamarinShared.ProtocolProofs.EquationModel

namespace Tamarin.Semantics.GroundExecution

variable {T : Theory} {A : Type} (M : EquationModel FV PV A)

def images (as : List (Application T)) (name : String) : List (List A) :=
  (arguments as name).map (List.map M.eval)

theorem image_of_occurs (ok : M.Respects T.sig.equations) {as : List (Application T)} {q : Rat} {f}
    (seen : (actionsTrace as).actionOccursAt f q) : f.args.map (M.onClass ok) ∈ images M as f.name := by
  obtain ⟨xs, hx, same⟩ := arguments_of_occurs seen
  have eq := congrArg (List.map (M.onClass ok)) same
  rw [← eq, List.map_map]
  exact List.mem_map_of_mem hx

theorem unequal_arguments [DecidableEq A] (ok : M.Respects T.sig.equations) {as : List (Application T)}
    {name : String} (checked : (images M as name).all (fun xs => match xs with
      | [a,b] => decide (a ≠ b) | _ => false) = true)
    {q : Rat} {x y : Message}
    (seen : (actionsTrace as).actionOccursAt ⟨name, false, [Msg.cls _ x, Msg.cls _ y]⟩ q) :
    ¬ EqE T.sig.equations x y := by
  have offered := List.all_eq_true.mp checked _ (image_of_occurs M ok seen)
  have different : M.eval x ≠ M.eval y := of_decide_eq_true offered
  exact fun eq => different (M.sound ok eq)

end Tamarin.Semantics.GroundExecution
