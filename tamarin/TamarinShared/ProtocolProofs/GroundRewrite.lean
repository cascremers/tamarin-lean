import TamarinShared.ProtocolProofs.GroundReduction

namespace Tamarin.Semantics.GroundExecution.RootReducer
open Tamarin

/-- Apply the first successful source rewrite at the root. The rule and its
matching substitution give the equational proof for this particular step. -/
def sourceRules {E : List Equation} (rules : List Equation)
    (included : rules.all E.contains = true) : RootReducer E where
  reduce := rootNf rules
  sound := by
    intro f xs
    unfold rootNf
    split
    · rename_i result found
      obtain ⟨r, hr, matched⟩ := List.exists_of_findSome?_eq_some found
      obtain ⟨_, _, θ, _, _, rfl, lhs⟩ := Equation.grewrite?_some matched
      rw [← lhs]
      exact Msg.cls_eq_iff.mpr (EqE.inst (List.contains_iff_mem.mp (List.all_eq_true.mp included r hr)) θ.fn).symm
    · rfl

end Tamarin.Semantics.GroundExecution.RootReducer
