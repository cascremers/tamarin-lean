import TamarinShared.ProtocolProofs.BranchingOrigins

namespace Tamarin.Semantics.BranchingViews
open Exposure
open ConstructorOccurrence (Site Guard Q exactArgs)
variable {E : List Equation}

theorem markedApplication (ops : Operations E) (f : FunctionSymbolName) (g : Guard E) (xs : List (Msg FV PV)) :
    ((model ops (some f.text) g (fun _ => clear)).eval (.app f xs)).2 = fun _ => g (xs.map (Msg.cls E)) := by
  rw [EquationModel.eval]
  change (if _ then _ else _) = _
  rw [ite_eq_left rfl,EquationModel.evalList_eq_map,List.map_map]
  simp only [Function.comp_def,payload]

theorem argumentsOfHit (ops : Operations E) (focus) {σ : GSubst FV PV} {args : List TheoryTerm} {wanted : List (Q E)}
    (hit : value ops focus (exactArgs wanted) (fun _ => clear) σ (.application args) ≠ clear) :
    members (E := E) σ args = wanted := by
  classical
  apply Classical.byContradiction
  intro no
  exact hit (by funext p; exact decide_eq_false no)

/-- Trace an exact application in a selected premise back through all finite
projection branches to an earlier introduction of its arguments. -/
theorem applicationOrigin {T : Theory} {ex : Execution FV PV T.sig.equations} (ops : Operations T.sig.equations)
    (f : FunctionSymbolName) (xs : List (Msg FV PV)) (cols : Columns) (ignore : Rule → Site → Bool)
    (ok : (model ops (some f.text) (exactArgs (xs.map (Msg.cls T.sig.equations))) (fun _ => clear)).Respects T.sig.equations)
    (valid : ex.Valid T.sig T.protocolAndDeductionRules) {i r σ} (fire : Execution.Fired T ex i r σ)
    (p : Fact TheoryTerm) (mem : p ∈ r.premises) {t : TheoryTerm} (sel : t ∈ select cols p)
    (same : Msg.cls T.sig.equations (t.inst σ) = Msg.cls T.sig.equations (.app f xs))
    (skip : ∀ {j r τ}, j < i → Execution.Fired T ex j r τ → r ∈ T.protocolAndDeductionRules ++ [freshRule] →
      ∀ s, ignore r s = true → value ops (some f.text) (exactArgs (xs.map (Msg.cls T.sig.equations))) (fun _ => clear) τ s = clear) :
    ∃ ep ∈ sites ops (some f.text) cols ignore (T.protocolAndDeductionRules ++ [freshRule]), ∃ τ j, j < i ∧
      Execution.Fired T ex j ep.1 τ ∧ value ops (some f.text) (exactArgs (xs.map (Msg.cls T.sig.equations))) (fun _ => clear) τ ep.2 ≠ clear := by
  classical
  apply earlier ops _ _ _ ok cols ignore valid (cutoff := i) skip fire (Nat.le_refl _) p mem
  intro clean
  have sm := List.mem_map_of_mem (f := fun a : TheoryTerm => Msg.cls T.sig.equations (a.inst σ)) sel
  rw [← select_inst] at sm
  have off := clean _ sm
  rw [same] at off
  change ((model ops (some f.text) (exactArgs _) (fun _ => clear)).eval (.app f xs)).2 = clear at off
  have bit := congrFun ((markedApplication ops f _ xs).symm.trans off) []
  simp [exactArgs,clear] at bit

end Tamarin.Semantics.BranchingViews
