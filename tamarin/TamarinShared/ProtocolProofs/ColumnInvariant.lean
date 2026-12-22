import TamarinShared.ProtocolProofs.ExposureFlow
import TamarinShared.ProtocolProofs.ExecutionInvariant

namespace Tamarin.Semantics.ColumnInvariant
open Exposure
variable {F P : Type} [PubConst P] {E : List Equation}

def inputs (cols : Columns) (r : Rule) := r.premises.flatMap (select cols)
def outputs (cols : Columns) (r : Rule) := (r.conclusions ++ r.actions).flatMap (select cols)
def Holds (cols : Columns) (property : MsgE F P E → Prop) (f : GFact F P E) := ∀ x ∈ select cols f, property x
def Values (property : MsgE F P E → Prop) (σ : GSubst F P) (ts : List TheoryTerm) :=
  ∀ t ∈ ts, property ((t.inst σ).cls E)

theorem inputValues {cols : Columns} {property : MsgE F P E → Prop} {r : Rule} {σ : GSubst F P}
    (pre : ∀ p ∈ r.premises, Holds cols property (p.inst E σ)) : Values property σ (inputs cols r) := by
  intro t ht
  obtain ⟨p,hp,member⟩ := List.mem_flatMap.mp ht
  apply pre p hp
  rw [select_inst]
  exact List.mem_map_of_mem member

theorem outputHolds {cols : Columns} {property : MsgE F P E → Prop} {r : Rule} {σ : GSubst F P}
    (vals : Values property σ (outputs cols r)) : ∀ p ∈ r.conclusions ++ r.actions, Holds cols property (p.inst E σ) := by
  intro p hp x hx
  rw [select_inst] at hx
  obtain ⟨t,member,rfl⟩ := List.mem_map.mp hx
  exact vals t (List.mem_flatMap.mpr ⟨p,hp,member⟩)

end Tamarin.Semantics.ColumnInvariant
