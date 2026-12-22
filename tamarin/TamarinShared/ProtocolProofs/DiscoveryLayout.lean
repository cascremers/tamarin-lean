import TamarinShared.ProtocolProofs.DiscoveryMask

namespace Tamarin.Semantics.DiscoveryMask
open Exposure

/-- A finite description of the bit function of a field in a protocol fact. -/
inductive Layout where
  | zero | full | pair (left right : Layout)
  deriving DecidableEq, BEq, Inhabited

def Layout.bits : Layout → Bits
  | .zero => clear
  | .full => marked
  | .pair a b => branch a.bits b.bits

def Layout.make : Layout → Layout → Layout
  | .zero, .zero => .zero
  | a, b => .pair a b

def Layout.child (right : Bool) : Layout → Layout
  | .pair a b => if right then b else a
  | s => s

theorem Layout.make_bits (a b : Layout) : (make a b).bits = branch a.bits b.bits := by
  cases a <;> cases b <;> first | rfl | exact branch_clear.symm

theorem Layout.child_bits (s : Layout) (b : Bool) :
    (s.child b).bits = fun p => s.bits (b :: p) := by cases s <;> cases b <;> rfl

inductive Expression where
  | zero | var (v : Var)
  | pair (a b : Expression) | project (right : Bool) (a : Expression)
  | join (a b : Expression) | xor (a b : Expression) | mask (key input : Expression)

def Expression.eval (env : Var → Bits) : Expression → Bits
  | .zero => clear
  | .var v => env v
  | .pair a b => branch (a.eval env) (b.eval env)
  | .project b a => fun path => a.eval env (b :: path)
  | .join a b => fun p => (a.eval env p) || (b.eval env p)
  | .xor a b => fun p => Bool.xor (a.eval env p) (b.eval env p)
  | .mask a b => kdf (a.eval env) (b.eval env)

/-- Remove a clear summand before collecting fields from an XOR premise. -/
private def add : Expression → Expression → Expression
  | .zero, b => b
  | a, .zero => a
  | a, b => .xor a b

private def operand (f : FunctionSymbolName) (xs : List Expression) : Expression :=
  match f.text, xs with
  | "KDF", [k,v] => .mask k v
  | _, _ => match operation f, xs with
    | .pair, [a,b] => .pair a b
    | .left, [a] => .project false a
    | .right, [a] => .project true a
    | .first, a::_ => a
    | .second, _::b::_ => b
    | .third, _ :: _ :: c :: _ => c
    | .firstSecond, a::b::_ => .pair a b
    | .rightSecond, _::b::_ => .project true b
    | .firstThird, a::_::c::_ => .pair a c
    | .xor, [a,b] => add a b
    | .join, [a,b] => .join a b
    | _, _ => .zero

private theorem add_eval (a b : Expression) (env : Var → Bits) :
    (add a b).eval env = fun p => Bool.xor (a.eval env p) (b.eval env p) := by
  cases a <;> cases b <;> first | rfl | funext p; simp [add, Expression.eval, clear]

private theorem operand_eval {E} (ex : Execution FV PV E) (registration : String)
    (f : FunctionSymbolName) (xs : List Expression) (env : Var → Bits) :
    (operand f xs).eval env = (model ex registration).app f (xs.map (Expression.eval env)) := by
  rcases xs with _ | ⟨a,_ | ⟨b,_ | ⟨c,cs⟩⟩⟩ <;>
    by_cases name : f.text = "KDF" <;>
    cases op : operation f <;>
    simp only [operand, model, name, op, List.map_nil, List.map_cons] <;> first | rfl | exact add_eval .. | (split <;> first | contradiction | (split <;> first | contradiction | rfl | exact add_eval ..))

mutual
def encode : TheoryTerm → Expression
  | .fresh v => nomatch v
  | .pub _ => .zero
  | .var v => .var v
  | .app f xs => operand f (encodeList xs)
def encodeList : List TheoryTerm → List Expression
  | [] => []
  | a :: xs => encode a :: encodeList xs
end

noncomputable abbrev environment {E} (ex : Execution FV PV E) (registration : String) (σ : GSubst FV PV) (v : Var) :=
  (model ex registration).eval (σ v)

mutual
theorem sound {E} (ex : Execution FV PV E) (reg : String) (σ : GSubst FV PV) (t : TheoryTerm) :
    (encode t).eval (environment ex reg σ) = (model ex reg).eval (t.inst σ) := by
  cases t with
  | fresh v => cases v
  | pub => rfl
  | var => rfl
  | app f xs =>
    rw [encode,operand_eval ex reg,list_sound,Term.inst_app,EquationModel.eval,EquationModel.evalList_eq_map,List.map_map]
    rfl
theorem list_sound {E} (ex : Execution FV PV E) (reg : String) (σ : GSubst FV PV) (xs : List TheoryTerm) :
    (encodeList xs).map (Expression.eval (environment ex reg σ)) = xs.map (fun x => (model ex reg).eval (x.inst σ)) := by
  cases xs with
  | nil => rfl
  | cons a xs => simp only [encodeList,List.map_cons,sound ex reg σ a,list_sound ex reg σ xs]
end

/-- Facts recovered from a premise whose whole bit layout is known. -/
def Expression.fields : Expression → Layout → List (Var × Layout)
  | .var v, s => [(v,s)]
  | .pair a b, s => a.fields (s.child false) ++ b.fields (s.child true)
  | .join a b, .zero => a.fields .zero ++ b.fields .zero
  | _, _ => []

theorem Expression.fields_sound (env : Var → Bits) (e : Expression) (s : Layout)
    (h : e.eval env = s.bits) {v l} (member : (v,l) ∈ e.fields s) : env v = l.bits := by
  induction e generalizing s with
  | var w =>
    obtain ⟨rfl,rfl⟩ := Prod.ext_iff.mp (List.mem_singleton.mp member)
    exact h
  | pair a b ha hb =>
    rcases List.mem_append.mp member with left | right
    · apply ha _ _ left
      exact (congrArg (fun x : Bits => fun p => x (false :: p)) h).trans (Layout.child_bits ..).symm
    · apply hb _ _ right
      exact (congrArg (fun x : Bits => fun p => x (true :: p)) h).trans (Layout.child_bits ..).symm
  | join a b ha hb =>
    cases s <;> try contradiction
    rcases List.mem_append.mp member with left | right
    · exact ha .zero (join_fields h).1 left
    · exact hb .zero (join_fields h).2 right
  | zero | project | xor | mask => contradiction

end Tamarin.Semantics.DiscoveryMask
