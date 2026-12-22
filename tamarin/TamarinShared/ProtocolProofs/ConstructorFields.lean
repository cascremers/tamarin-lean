import TamarinShared.ProtocolProofs.ConstructorOccurrence

namespace Tamarin.Semantics.ConstructorOccurrence
open Exposure
variable {E : List Equation}

noncomputable def exactArgs (wanted : List (Q E)) : Guard E := by
  classical
  exact fun xs => decide (xs = wanted)

theorem arguments_of_hit {symbol} {args : List TheoryTerm} {wanted : List (Q E)} {σ : GSubst FV PV}
    (hit : value symbol (exactArgs wanted) σ (.application args) ≠ clear) :
    args.map (fun x => (x.inst σ).cls E) = wanted := by
  classical
  apply Classical.byContradiction
  intro no
  exact hit (by funext path; simp [value,exactArgs,no,clear])

/-- A constructor whose selected-argument views respect the source equations
is injective on its argument classes, even for undecorated ground messages. -/
theorem application_fields (symbol : Pattern) (left right : List (Msg FV PV))
    (ok : (model symbol (exactArgs (right.map (Msg.cls E)))).Respects E)
    (same : Msg.cls E (.app symbol.name left) = Msg.cls E (.app symbol.name right)) :
    left.map (Msg.cls E) = right.map (Msg.cls E) := by
  classical
  have observed := congrArg Prod.snd ((model symbol _).sound ok (Msg.cls_eq_iff.mp same))
  have bit := congrFun observed [false]
  rw [applicationMark,applicationMark] at bit
  simpa only [exactArgs,decide_true,decide_eq_true_eq] using bit

theorem dirtyAt {symbol} {guard : Guard E} (ok : (model symbol guard).Respects E) (cols : Columns)
    {σ : GSubst FV PV} {p : Fact TheoryTerm} {t : TheoryTerm} {args}
    (selected : t ∈ select cols p) (site : .application args ∈ (encode symbol t).fields)
    (selectedArgs : guard (args.map (fun x => (x.inst σ).cls E)) = true) : ¬ Clear guard ok cols (p.inst E σ) := by
  intro h
  have mem := List.mem_map_of_mem (f := fun t : TheoryTerm => (t.inst σ).cls E) selected
  rw [← select_inst] at mem
  have good := (encode symbol t).clear_fields _ ((sound symbol guard σ t).trans (h _ mem)) _ site
  have impossible := congrFun good []
  change guard _ = false at impossible
  simp [selectedArgs] at impossible

/-- A projected input variable can carry a constructor established by an
earlier local state, even when the receive pattern names only the variable. -/
theorem dirtyVariable {symbol} {guard : Guard E} (ok : (model symbol guard).Respects E) (cols : Columns)
    {σ : GSubst FV PV} {p : Fact TheoryTerm} {t : TheoryTerm} {v : Var} {args : List (Msg FV PV)}
    (selected : t ∈ select cols p) (site : .variable v ∈ (encode symbol t).fields)
    (same : Msg.cls E (σ v) = Msg.cls E (.app symbol.name args))
    (marked : guard (args.map (Msg.cls E)) = true) : ¬ Clear guard ok cols (p.inst E σ) := by
  intro h
  have mem := List.mem_map_of_mem (f := fun t : TheoryTerm => (t.inst σ).cls E) selected
  rw [← select_inst] at mem
  have good := (encode symbol t).clear_fields _ ((sound symbol guard σ t).trans (h _ mem)) _ site
  have eq := congrArg Prod.snd ((model symbol guard).sound ok (Msg.cls_eq_iff.mp same))
  have bit := congrFun eq [false]
  change ((model symbol guard).eval (σ v)).2 = clear at good
  rw [good,applicationMark,marked] at bit
  exact Bool.noConfusion bit

end Tamarin.Semantics.ConstructorOccurrence
