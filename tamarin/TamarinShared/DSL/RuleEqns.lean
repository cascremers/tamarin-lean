/-
  The readable equation of a rule derived from its data (decision D229, D240).

  A generated rule `R` is defined from its data (`Tamarin.Semantics.Rule.exec`, `Semantics/RuleOfData.lean`).
  `#tamarin_rule_eqns R := e` states that `R` is the record `e`, the rule as Tamarin writes it
  (its readable form, D78), for all instantiations:
  * `R.eq_1 : R = e` and `R.eq_def : R = e`, proved by `Eq.refl R` and checked by Lean's kernel,
    which evaluates `Rule.exec` on the data; a rule whose derivation differs from `e` is an error;
  * `R` is tagged as a definition with equation lemmas of its own (as recursive definitions are),
    so that `simp [R]`, `simp only [R]` and `rw [R]` rewrite `R` to `e`, as they did when `R` was
    defined as `e`;
  * for `R := R.derive ()`, the elaborator's view of `R.derive` is `e` (Lean's smart unfolding,
    `R.derive._sunfold`): unification, `decide`, `rcases` and the anonymous constructor unfold `R`
    to the rule as written, as before; only the kernel unfolds `R` to its derivation, and `R.eq_1`
    is the kernel's check that the two agree.
-/
import Lean

register_option tamarin.deriveRules : Bool := {
  defValue := true
  descr := "derive a theory's rules from their data (decision D229); false: define them as written"
}

namespace Tamarin

open Lean Elab Command Term Meta

/-- `#tamarin_rule_eqns R := e`: `R.eq_1` and `R.eq_def`, `R = e`, checked by the kernel, used
    by `simp [R]` and `unfold R` (module comment). -/
syntax (name := ruleEqnsCmd) "#tamarin_rule_eqns " ident " := " term : command

@[command_elab ruleEqnsCmd] def elabRuleEqns : CommandElab := fun stx => do
  let declName ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo stx[1]
  liftTermElabM do
    let info ← getConstInfoDefn declName
    unless info.levelParams.isEmpty do
      throwError "#tamarin_rule_eqns: `{declName}` has universe parameters"
    let lhs := Lean.mkConst declName
    let rhs ← elabTermEnsuringType stx[3] info.type
    synthesizeSyntheticMVarsNoPostponing
    let rhs ← instantiateMVars rhs
    if rhs.hasMVar then throwError "#tamarin_rule_eqns: the right-hand side has metavariables"
    let type ← mkEq lhs rhs
    -- `Eq.refl R : R = R` at the type `R = e`: the kernel checks that `R` and `e` agree.
    let value ← mkEqRefl lhs
    -- `R.eq_def` is `R.eq_1`: the kernel evaluates the derivation once.
    addDecl (.thmDecl { name := declName ++ `eq_1, levelParams := [], type, value })
    addDecl (.thmDecl { name := declName ++ `eq_def, levelParams := [], type,
                        value := Lean.mkConst (declName ++ `eq_1) })
    for sfx in [`eq_1, `eq_def] do
      defeqAttr.setTag (declName ++ sfx)
    markAsRecursive declName
    -- `R := R.derive ()`: the elaborator unfolds `R.derive u` with Lean's smart-unfolding
    -- definition `R.derive._sunfold` when there is one (`Meta.unfoldDefinition?`), the kernel with
    -- `R.derive`'s own definition. `R.derive._sunfold u := e`, so that unification, `decide` and
    -- `rcases` see the rule as written, as before D229; `R.eq_1` checks that the two agree.
    if let .app (.const f []) _ := info.value then
      let fInfo ← getConstInfoDefn f
      let sunfold : DefinitionVal := { name := Name.str f "_sunfold", levelParams := [], type := fInfo.type,
                                       value := .lam `u (Lean.mkConst ``Unit) rhs .default, hints := .abbrev,
                                       safety := .safe }
      addDecl (.defnDecl sunfold)

/-- The proof `⟨rfl, …, rfl⟩` of a conjunction of equations, from the left-hand sides. -/
partial def rflConj (e : Expr) : MetaM Expr := do
  let e ← whnf e
  if e.isAppOfArity ``And 2 then
    return mkApp4 (Lean.mkConst ``And.intro) (e.getArg! 0) (e.getArg! 1) (← rflConj (e.getArg! 0))
      (← rflConj (e.getArg! 1))
  match e.eq? with
  | some (_, l, _) => mkEqRefl l
  | none => throwError "#tamarin_kernel_rfl: expected equations, got{indentExpr e}"

/-- `#tamarin_kernel_rfl n : T`: the theorem `n : T` for `T` of the form
    `∀ xs, a₁ = b₁ ∧ … ∧ aₙ = bₙ` (after unfolding definitions), proved by `rfl` and checked by
    the kernel only (the elaborator does not evaluate the two sides). -/
syntax (name := kernelRflCmd) "#tamarin_kernel_rfl " ident " : " term : command

@[command_elab kernelRflCmd] def elabKernelRfl : CommandElab := fun stx => do
  let n := (← getCurrNamespace) ++ stx[1].getId
  liftTermElabM do
    let type ← elabType stx[3]
    synthesizeSyntheticMVarsNoPostponing
    let type ← instantiateMVars type
    if type.hasMVar then throwError "#tamarin_kernel_rfl: the statement has metavariables"
    let value ← forallTelescopeReducing type fun xs body => do
      mkLambdaFVars xs (← rflConj body)
    addDecl (.thmDecl { name := n, levelParams := [], type, value })

end Tamarin
