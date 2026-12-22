import TamarinShared.ProtocolProofs.ExposureAlgebra

namespace Tamarin.Semantics.Exposure

/-- The part of a term visible under the projection interpretation. -/
inductive Expr (α : Type := Var) where
  | zero
  | var (v : α)
  | pair (a b : Expr α)
  | project (right : Bool) (a : Expr α)
  | join (a b : Expr α)
  | add (a b : Expr α)

variable {α : Type}

def Expr.eval (env : α → Bits) : Expr α → Bits
  | .zero => clear
  | .var v => env v
  | .pair a b => branch (a.eval env) (b.eval env)
  | .project b a => fun path => a.eval env (b :: path)
  | .join a b => fun p => a.eval env p || b.eval env p
  | .add a b => fun path => Bool.xor (a.eval env path) (b.eval env path)

def Op.expr (op : Op) (xs : List (Expr α)) : Expr α :=
  match op, xs with
  | .pair, [a,b] => .pair a b
  | .left, [a] => .project false a
  | .right, [a] => .project true a
  | .first, a :: _ => a
  | .second, _ :: b :: _ => b
  | .third, _ :: _ :: c :: _ => c
  | .firstSecond, a :: b :: _ => .pair a b
  | .rightSecond, _ :: b :: _ => .project true b
  | .firstThird, a :: _ :: c :: _ => .pair a c
  | .join, [a,b] => .join a b
  | .xor, [a,b] => .add a b
  | _, _ => .zero

theorem Op.eval_expr (op : Op) (xs : List (Expr α)) (env : α → Bits) :
    (op.expr xs).eval env = op.run (xs.map (Expr.eval env)) := by
  rcases xs with _ | ⟨a,_ | ⟨b,_ | ⟨c,cs⟩⟩⟩ <;> cases op <;> rfl

mutual
def encode : TheoryTerm → Expr
  | .fresh v => nomatch v
  | .pub _ => .zero
  | .var v => .var v
  | .app f xs => (operation f).expr (encodeList xs)
def encodeList : List TheoryTerm → List Expr
  | [] => []
  | a :: xs => encode a :: encodeList xs
end

abbrev env (tag : Nat) (σ : GSubst FV PV) (v : Var) := (model tag).eval (σ v)

mutual
theorem encode_sound (tag : Nat) (σ : GSubst FV PV) (t : TheoryTerm) :
    (encode t).eval (env tag σ) = (model tag).eval (t.inst σ) := by
  cases t with
  | fresh v => cases v
  | pub => rfl
  | var => rfl
  | app f xs =>
    rw [encode,Op.eval_expr,encodeList_sound,Term.inst_app,EquationModel.eval,EquationModel.evalList_eq_map,List.map_map]
    rfl
theorem encodeList_sound (tag : Nat) (σ : GSubst FV PV) (xs : List TheoryTerm) :
    (encodeList xs).map (Expr.eval (env tag σ)) = xs.map (fun x => (model tag).eval (x.inst σ)) := by
  cases xs with
  | nil => rfl
  | cons a xs =>
    simp only [encodeList,List.map_cons,encode_sound tag σ a,encodeList_sound tag σ xs]
end

/-- These variables suffice to make the expression clear. -/
def Expr.needs : Expr α → List α
  | .zero => []
  | .var v => [v]
  | .pair a b | .add a b | .join a b => a.needs ++ b.needs
  | .project _ a => a.needs

/-- Each of these variables can be recovered by projections. -/
def Expr.fields : Expr α → List α
  | .var v => [v]
  | .pair a b | .join a b => a.fields ++ b.fields
  | _ => []

theorem Expr.clear_of_needs (env : α → Bits) (a : Expr α)
    (ok : ∀ v ∈ a.needs, env v = clear) : a.eval env = clear := by
  induction a with
  | zero => rfl
  | var v => exact ok v (.head _)
  | pair a b ha hb =>
    rw [eval,ha (fun v hv => ok v (List.mem_append_left _ hv)),hb (fun v hv => ok v (List.mem_append_right _ hv))]
    exact branch_clear
  | add a b ha hb | join a b ha hb =>
    rw [eval,ha (fun v hv => ok v (List.mem_append_left _ hv)),hb (fun v hv => ok v (List.mem_append_right _ hv))]
    rfl
  | project b a ha => rw [eval,ha ok]; rfl

theorem Expr.clear_fields (env : α → Bits) (a : Expr α) (ok : a.eval env = clear) :
    ∀ v ∈ a.fields, env v = clear := by
  induction a with
  | var x => intro v hv; obtain rfl := List.mem_singleton.mp hv; exact ok
  | pair a b ha hb =>
    intro v hv
    rcases List.mem_append.mp hv with left | right
    · exact ha (branch_fields ok).1 _ left
    · exact hb (branch_fields ok).2 _ right
  | join a b ha hb =>
    intro v hv
    rcases List.mem_append.mp hv with left | right
    · exact ha (join_fields ok).1 _ left
    · exact hb (join_fields ok).2 _ right
  | zero | add | project => intro v hv; contradiction

/-- An XOR with a statically clear operand exposes the other operand's bits.
This also applies below pairs and multiset unions. -/
def Expr.recoverable : Expr α → List α
  | .var v => [v]
  | .pair a b | .join a b => a.recoverable ++ b.recoverable
  | .add .zero b => b.recoverable
  | .add a .zero => a.recoverable
  | _ => []

theorem Expr.clear_recoverable (env : α → Bits) (a : Expr α) (ok : a.eval env = clear) :
    ∀ v ∈ a.recoverable, env v = clear := by
  induction a with
  | var x => intro v hv; obtain rfl := List.mem_singleton.mp hv; exact ok
  | pair a b ha hb | join a b ha hb =>
    intro v hv
    have parts : a.eval env = clear ∧ b.eval env = clear := by first | exact branch_fields ok | exact join_fields ok
    rcases List.mem_append.mp hv with left | right
    · exact ha parts.1 _ left
    · exact hb parts.2 _ right
  | add a b ha hb =>
    cases a
    case zero =>
      apply hb
      funext p
      simpa only [eval,clear,Bool.false_xor] using congrFun ok p
    all_goals
      cases b
      case zero =>
        apply ha
        funext p
        simpa only [eval,clear,Bool.xor_false] using congrFun ok p
      all_goals intro v hv; contradiction
  | zero | project => intro v hv; contradiction

end Tamarin.Semantics.Exposure
