import TamarinDyLean.Equations.TermLemmas

namespace TamarinDyLean.ApplicationOrder
open DY Tamarin
variable [Bytes.Def] [Bytes.Has AppF]

def Child (x y : Bytes) : Prop := ∃ v, y.view? AppF = some v ∧ x ∈ v.args
abbrev Below (x y : Bytes) := Relation.TransGen Child x y

theorem childOfNode {f xs x} (h : x ∈ xs) : Child x (node f xs) := ⟨_,view_node _ _,h⟩

private theorem wellFounded : WellFounded Child := by
  constructor
  apply app_induction (fun x => Acc Child x)
  · intro x none
    exact .intro _ fun _ ⟨_,v,_⟩ => by rw [none] at v; contradiction
  · intro v ih
    refine .intro _ fun x ⟨w,eq,mem⟩ => ?_
    rw [BytesView.view?_pack] at eq
    obtain rfl := Option.some.inj eq
    exact ih x mem

/-- A value cannot occur strictly below itself through free application nodes. -/
theorem irrefl (x : Bytes) : ¬ Below x x := by
  have acc := wellFounded.transGen.apply x
  induction acc with
  | intro x _ ih => exact fun loop => ih x loop loop

end TamarinDyLean.ApplicationOrder
