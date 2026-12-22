import TamarinShared.ProtocolProofs.ExposureTerms

namespace Tamarin.Semantics.Exposure

/-- A symbolic view of a function's arguments. Multi-field ciphertexts can expose
their plaintext and associated data through different destructor equations. -/
inductive ArgumentView where
  | primitive (op : Op)
  | arg (index : Nat)
  | pair (left right : ArgumentView)
  | project (right : Bool) (source : ArgumentView)
  /-- Project an argument, selecting the component directly when its symbolic structure is known. -/
  | projectArg (right : Bool) (index : Nat)

namespace ArgumentView

def run : ArgumentView → List Bits → Bits
  | .primitive op, xs => op.run xs
  | .arg i, xs => xs[i]?.getD clear
  | .pair a b, xs => branch (a.run xs) (b.run xs)
  | .project side a, xs => fun path => a.run xs (side :: path)
  | .projectArg side i, xs => fun path => (xs[i]?.getD clear) (side :: path)

variable {α : Type}

def expr : ArgumentView → List (Expr α) → Expr α
  | .primitive op, xs => op.expr xs
  | .arg i, xs => xs[i]?.getD .zero
  | .pair a b, xs => .pair (a.expr xs) (b.expr xs)
  | .project side a, xs => .project side (a.expr xs)
  | .projectArg side i, xs => match xs[i]?.getD .zero with
    | .pair a b => if side then b else a
    | e => .project side e

theorem eval_expr (view : ArgumentView) (xs : List (Expr α)) (env : α → Bits) :
    (view.expr xs).eval env = view.run (xs.map (Expr.eval env)) := by
  induction view with
  | primitive op => exact op.eval_expr xs env
  | arg i =>
    simp only [expr,run,List.getElem?_map]
    cases xs[i]? <;> rfl
  | pair a b ha hb => simp only [expr,Expr.eval,ha,hb,run]
  | project side a ih => exact congrArg (fun x : Bits => fun p => x (side :: p)) ih

  | projectArg side i =>
    simp only [expr,run,List.getElem?_map]
    cases h : xs[i]? with
    | none => rfl
    | some e => cases e <;> cases side <;> rfl

end ArgumentView
end Tamarin.Semantics.Exposure
