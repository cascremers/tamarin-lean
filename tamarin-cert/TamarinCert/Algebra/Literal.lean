/-
  Values as terms, and the calls of `tamarin-algebra` under `cbv`,
  so that the evaluations of a certificate are checked by the kernel without `native_decide`.

  Nothing here is trusted: the terms and proofs made here are checked by the kernel.

  * `eval_lit% e`: the value of the closed term `e`, computed by compiled code and written as
    a term of constructors (through `ToExpr`, for the types of `tamarin-algebra`). The
    library's search for variants is not evaluated by the kernel; a family of substitutions
    written with `eval_lit%` is a term that the kernel and `cbv` can evaluate with. No
    statement relates the term to `e`, and none is needed: the checks are run on the term.
  * `kernelCall`, registered with `cbv` for closed calls of `Api.certify` and
    `Api.reduce`: `cbv` does not evaluate these (it stops at matches
    on data that carry proofs), the kernel does (`decide +kernel`). The call is replaced by
    its value, computed by compiled code, with the proof `of_decide_eq_true (Eq.refl true)`
    of the equation, which the kernel checks by evaluating the call.
-/
import TamarinCert.Algebra.Query

open Lean Elab Term Meta
open Tamarin.Semantics Tamarin.Cert

deriving instance ToExpr for TamarinAlgebra.SortId
deriving instance ToExpr for TamarinAlgebra.Variable
deriving instance ToExpr for TamarinAlgebra.Api.Symbol
deriving instance ToExpr for TamarinAlgebra.Api.Term
deriving instance ToExpr for TamarinAlgebra.Api.Variant
deriving instance ToExpr for TamarinAlgebra.Api.Reply
deriving instance ToExpr for TamarinAlgebra.CertifyVerdict

private unsafe def evalLitImpl (e : Expr) : MetaM Expr := do
  let q ← mkAppM ``toExpr #[e]
  evalExpr Expr (mkConst ``Expr) q

/-- The value of a closed term, computed by compiled code and written as a term. -/
@[implemented_by evalLitImpl] opaque evalLit (e : Expr) : MetaM Expr

/-- `eval_lit% e`: the value of the closed term `e`, computed by compiled code, as a term
    of constructors. Nothing is claimed about the relation of the result to `e`. -/
elab "eval_lit% " t:term : term <= ty => do
  let e ← elabTermEnsuringType t ty
  synthesizeSyntheticMVarsNoPostponing
  let e ← instantiateMVars e
  evalLit e

open Lean.Meta.Sym.Simp Lean.Meta.Tactic.Cbv in
/-- Evaluate a closed call of the library in the kernel. -/
def kernelCall : Simproc := fun e => do
  if e.hasLooseBVars || e.hasFVar || e.hasMVar then return .rfl
  let v ← evalLit e
  let v ← instantiateMVars v
  let eq ← mkEq e v
  let inst ← synthInstance (mkApp (mkConst ``Decidable) eq)
  let proof := mkApp3 (mkConst ``of_decide_eq_true) eq inst
    (mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``true))
  let v ← Sym.share v
  return .step v proof (done := true)

cbv_simproc cbv_eval certifyK (TamarinAlgebra.Api.certify _ _) := kernelCall
cbv_simproc cbv_eval reduceK (TamarinAlgebra.Api.reduce _ _ _) := kernelCall
