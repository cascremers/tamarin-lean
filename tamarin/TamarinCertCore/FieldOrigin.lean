import TamarinShared.ProtocolProofs.BranchingViews

/-! Common field selection and sort facts for tracking origins through
the argument views of a theory's functions. -/
namespace Tamarin.Cert.FieldOrigin
open Tamarin.Semantics Exposure BranchingViews
set_option autoImplicit false

abbrev Views := FunctionSymbolName → List ArgumentView

/-- Start with every field of every fact that is ever produced. -/
def allColumns (rules : List Semantics.Rule) : Columns := Id.run do
  let mut cols : Columns := []
  for r in rules do
    for f in r.conclusions do
      if (cols.lookup f.name).isNone then
        cols := (f.name, List.range f.args.length) :: cols
  return cols

variable {E : List Equation}

private theorem run_clear (v : ArgumentView) {xs : List Bits}
    (h : xs = [] ∨ xs = [clear, clear]) : v.run xs = clear := by
  have get (i : Nat) : xs[i]?.getD clear = clear := by
    rcases h with rfl|rfl
    · rfl
    · cases i with
      | zero => rfl
      | succ n => cases n <;> rfl
  induction v with
  | primitive op =>
    rcases h with rfl|rfl <;> cases op <;> first | rfl | exact branch_clear
  | arg => exact get _
  | pair _ _ a b => rw [ArgumentView.run, a, b, branch_clear]
  | project _ _ ih => rw [ArgumentView.run, ih]; rfl
  | projectArg => rw [ArgumentView.run, get]; rfl

theorem natural (ops : Operations E) (focus : Option String) (g : ConstructorOccurrence.Guard E)
    (atoms : FV → Bits) (one : focus ≠ some BuiltinConstant.natOne.text)
    (plus : focus ≠ some BuiltinConstant.natPlus.text) {x : Msg FV PV}
    (h : x.IsNat) : ((model ops focus g atoms).eval x).2 = clear := by
  induction h with
  | one =>
    rw [projected _ _ _ _ _ _ one]
    exact run_clear _ (.inl rfl)
  | plus _ _ a b =>
    rw [projected _ _ _ _ _ _ plus]
    simp only [List.map_cons, List.map_nil, a, b]
    exact run_clear _ (.inr rfl)

end Tamarin.Cert.FieldOrigin
