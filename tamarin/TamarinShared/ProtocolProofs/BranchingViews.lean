import TamarinShared.ProtocolProofs.ConstructorFields

namespace Tamarin.Semantics.BranchingViews
open Exposure
open ConstructorOccurrence (Site Guard Q)

/-- A finite family of possible argument projections and the projection selected
by a ground application. Selection may depend on the argument classes. -/
structure Operations (E : List Equation) where
  alternatives : FunctionSymbolName → List ArgumentView
  choose : FunctionSymbolName → List (Q E) → ArgumentView
  allowed : ∀ f xs, choose f xs ∈ alternatives f

variable {E : List Equation}

noncomputable def model (ops : Operations E) (focus : Option String) (g : Guard E) (atoms : FV → Bits) :
    EquationModel FV PV (Q E × Bits) where
  fresh n := (Msg.cls E (.fresh n),atoms n)
  pub s := (Msg.cls E (.pub s),clear)
  app f xs := (MsgE.applySym f (xs.map Prod.fst),
    if focus = some f.text then fun _ => g (xs.map Prod.fst)
    else (ops.choose f (xs.map Prod.fst)).run (xs.map Prod.snd))

theorem payload (ops : Operations E) (focus g atoms) (x : Msg FV PV) :
    ((model ops focus g atoms).eval x).1 = Msg.cls E x := by
  induction x using Msg.ind with
  | hfresh => rfl
  | hpub => rfl
  | happ f xs ih =>
    rw [Msg.cls_app]
    change MsgE.applySym f (((model ops focus g atoms).evalList xs).map Prod.fst) = _
    rw [EquationModel.evalList_eq_map,List.map_map]
    exact congrArg (MsgE.applySym f) (List.map_congr_left ih)

theorem projected (ops : Operations E) (focus g atoms) (f : FunctionSymbolName) (xs : List (Msg FV PV))
    (unmarked : focus ≠ some f.text) : ((model ops focus g atoms).eval (.app f xs)).2 =
      (ops.choose f (xs.map (Msg.cls E))).run (xs.map (fun x => ((model ops focus g atoms).eval x).2)) := by
  rw [EquationModel.eval]
  change (if _ then _ else _) = _
  simp only [ite_eq_right unmarked,EquationModel.evalList_eq_map,List.map_map,Function.comp_def,payload]

abbrev members (σ : GSubst FV PV) (xs : List TheoryTerm) := xs.map fun t => Msg.cls E (t.inst σ)

noncomputable def value (ops : Operations E) (focus : Option String) (g : Guard E) (atoms : FV → Bits) (σ : GSubst FV PV) : Site → Bits
  | .variable v => ((model ops focus g atoms).eval (σ v)).2
  | .application xs => fun _ => g (members σ xs)

mutual
def candidates (alts : FunctionSymbolName → List ArgumentView) (focus : Option String) : TheoryTerm → List (Expr Site)
  | .fresh v => nomatch v
  | .pub _ => [.zero]
  | .var v => [.var (.variable v)]
  | .app f xs => if focus = some f.text then [.var (.application xs)]
    else (combinations alts focus xs).flatMap fun es => (alts f).map fun view => view.expr es
def combinations (alts : FunctionSymbolName → List ArgumentView) (focus : Option String) : List TheoryTerm → List (List (Expr Site))
  | [] => [[]]
  | t :: ts => (candidates alts focus t).flatMap fun e => (combinations alts focus ts).map (e :: ·)
end

mutual
theorem represents (ops : Operations E) (focus g atoms) (σ : GSubst FV PV) (t : TheoryTerm) :
    ∃ e ∈ candidates ops.alternatives focus t, e.eval (value ops focus g atoms σ) =
      ((model ops focus g atoms).eval (t.inst σ)).2 := by
  cases t with
  | fresh v => exact nomatch v
  | pub s => exact ⟨_,List.mem_singleton_self _,rfl⟩
  | var v => exact ⟨_,List.mem_singleton_self _,rfl⟩
  | app f xs =>
    let m := model ops focus g atoms
    have fst : (m.evalList (xs.map (Term.inst σ))).map Prod.fst = members (E := E) σ xs := by
      simp only [EquationModel.evalList_eq_map,List.map_map,Function.comp_def,m,payload,members]
    rw [Term.inst_app,EquationModel.eval,candidates]
    split
    next yes =>
      refine ⟨_,List.mem_singleton_self _,?_⟩
      change (fun _ => g (members σ xs)) = (if _ then _ else _)
      rw [ite_eq_left yes,fst]
    next no =>
      obtain ⟨es,he,eq⟩ := representList ops focus g atoms σ xs
      let view := ops.choose f (members σ xs)
      refine ⟨view.expr es,List.mem_flatMap.mpr ⟨es,he,List.mem_map_of_mem (ops.allowed f _)⟩,?_⟩
      change _ = (if _ then _ else _)
      rw [ite_eq_right no,fst,ArgumentView.eval_expr,eq]
theorem representList (ops : Operations E) (focus g atoms) (σ : GSubst FV PV) (ts : List TheoryTerm) :
    ∃ es ∈ combinations ops.alternatives focus ts, es.map (Expr.eval (value ops focus g atoms σ)) =
      ((model ops focus g atoms).evalList (ts.map (Term.inst σ))).map Prod.snd := by
  cases ts with
  | nil => exact ⟨[],List.mem_singleton_self _,rfl⟩
  | cons t ts =>
    obtain ⟨e,he,eq⟩ := represents ops focus g atoms σ t
    obtain ⟨es,hs,eqs⟩ := representList ops focus g atoms σ ts
    refine ⟨e :: es,List.mem_flatMap.mpr ⟨e,he,List.mem_map_of_mem hs⟩,?_⟩
    simp only [List.map_cons,EquationModel.evalList,eq,eqs]
end

/-- Required inputs must cover every possible branch. Recoverable fields
must occur in every branch, including when a default selects the fallback. -/
def needs (alts : FunctionSymbolName → List ArgumentView) (focus : Option String) (t : TheoryTerm) :=
  (candidates alts focus t).flatMap Expr.needs
def fields (alts : FunctionSymbolName → List ArgumentView) (focus : Option String) (t : TheoryTerm) :=
  let es := candidates alts focus t
  (es.head?.map Expr.fields |>.getD []).filter fun s => es.all fun e => e.fields.contains s

theorem clear_of_needs (ops : Operations E) (focus g atoms) (σ : GSubst FV PV) (t : TheoryTerm)
    (ok : ∀ s ∈ needs ops.alternatives focus t, value ops focus g atoms σ s = clear) :
    ((model ops focus g atoms).eval (t.inst σ)).2 = clear := by
  obtain ⟨e,he,eq⟩ := represents ops focus g atoms σ t
  exact eq.symm.trans (e.clear_of_needs _ (fun s hs => ok s (List.mem_flatMap.mpr ⟨e,he,hs⟩)))

theorem clear_fields (ops : Operations E) (focus g atoms) (σ : GSubst FV PV) {t : TheoryTerm}
    (ok : ((model ops focus g atoms).eval (t.inst σ)).2 = clear) {s} (hs : s ∈ fields ops.alternatives focus t) :
    value ops focus g atoms σ s = clear := by
  obtain ⟨e,he,eq⟩ := represents ops focus g atoms σ t
  exact e.clear_fields _ (eq.trans ok) s (List.contains_iff_mem.mp (List.all_eq_true.mp (List.mem_filter.mp hs).2 _ he))

end Tamarin.Semantics.BranchingViews
