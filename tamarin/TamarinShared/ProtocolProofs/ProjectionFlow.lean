import TamarinShared.ProtocolProofs.ExposureFlow
import TamarinShared.ProtocolProofs.ArgumentView
import TamarinShared.ProtocolProofs.ExecutionInvariant

namespace Tamarin.Semantics.Exposure.ProjectionFlow

/-- A projection can retain a particular operand of a protocol-specific
function. Each caller proves that its choices respect all source equations. -/
abbrev Operations := FunctionSymbolName → Op

private def project (right : Bool) (x : Expr) : Expr :=
  match x with
  | .pair a b => if right then b else a
  | .zero => .zero
  | _ => .project right x

private theorem project_eval (env : Var → Bits) (right : Bool) (x : Expr) :
    (project right x).eval env = fun p => x.eval env (right :: p) := by
  cases x <;> cases right <;> rfl

private def node (op : Op) (xs : List Expr) :=
  match op, xs with
  | .left, [a] => project false a
  | .right, [a] => project true a
  | _, _ => op.expr xs

private theorem node_eval (env : Var → Bits) (op : Op) (xs : List Expr) :
    (node op xs).eval env = op.run (xs.map (Expr.eval env)) := by
  cases op <;> rcases xs with _ | ⟨a,_ | ⟨b,_ | ⟨c,cs⟩⟩⟩ <;> first | rfl | exact project_eval env _ _

/-- The same rule-preservation check accepts primitive projections and structured
argument views. The latter cover destructors that select different ciphertext fields. -/
class Interpretation (α : Type) where
  run : α → List Bits → Bits
  expression : α → List Expr → Expr
  eval_expression (op : α) (xs : List Expr) (env : Var → Bits) :
    (expression op xs).eval env = run op (xs.map (Expr.eval env))

instance : Interpretation Op := ⟨Op.run,node,fun op xs env => node_eval env op xs⟩
instance : Interpretation ArgumentView := ⟨ArgumentView.run,ArgumentView.expr,ArgumentView.eval_expr⟩

variable {α : Type} [Interpretation α]

def algebra (ops : FunctionSymbolName → α) (atoms : FV → Bits) : EquationModel FV PV Bits :=
  ⟨atoms,fun _ => clear,fun f xs => Interpretation.run (ops f) xs⟩

mutual
def encode (ops : FunctionSymbolName → α) : TheoryTerm → Expr
  | .fresh v => nomatch v
  | .pub _ => .zero
  | .var v => .var v
  | .app f xs => Interpretation.expression (ops f) (encodeList ops xs)
def encodeList (ops : FunctionSymbolName → α) : List TheoryTerm → List Expr
  | [] => []
  | a :: xs => encode ops a :: encodeList ops xs
end

abbrev environment (ops : FunctionSymbolName → α) (atoms : FV → Bits) (σ : GSubst FV PV) (v : Var) :=
  (algebra ops atoms).eval (σ v)

mutual
theorem sound (ops : FunctionSymbolName → α) (atoms : FV → Bits) (σ : GSubst FV PV) (t : TheoryTerm) :
    (encode ops t).eval (environment ops atoms σ) = (algebra ops atoms).eval (t.inst σ) := by
  cases t with
  | fresh v => cases v
  | pub => rfl
  | var => rfl
  | app f xs =>
    rw [encode,Interpretation.eval_expression,list_sound,Term.inst_app,EquationModel.eval,EquationModel.evalList_eq_map,List.map_map]
    rfl
theorem list_sound (ops : FunctionSymbolName → α) (atoms : FV → Bits) (σ : GSubst FV PV) (xs : List TheoryTerm) :
    (encodeList ops xs).map (Expr.eval (environment ops atoms σ)) = xs.map (fun x => (algebra ops atoms).eval (x.inst σ)) := by
  cases xs with
  | nil => rfl
  | cons a xs => simp only [encodeList,List.map_cons,sound ops atoms σ a,list_sound ops atoms σ xs]
end

def inputs (ops : FunctionSymbolName → α) (cols : Columns) (r : Rule) :=
  (r.premises.flatMap (select cols)).flatMap fun t => (encode ops t).fields

def check (ops : FunctionSymbolName → α) (cols : Columns) (extra : Rule → Var → Bool) (r : Rule) :=
  let allowed := fun v : Var =>
    v.sort == .pub || (inputs ops cols r).contains v || extra r v
  (r.conclusions ++ r.actions).all (fun p => (select cols p).all (fun t => (encode ops t).needs.all allowed))

def Safe {E : List Equation} {ops : FunctionSymbolName → α} {atoms} (ok : (algebra ops atoms).Respects E) (cols : Columns) (f : GFact FV PV E) :=
  ∀ x ∈ select cols f, (algebra ops atoms).onClass ok x = clear

theorem preserves {T : Theory} {ops : FunctionSymbolName → α} {atoms} (ok : (algebra ops atoms).Respects T.sig.equations)
    (cols : Columns) {r : Rule} {σ : GSubst FV PV} (sorted : σ.RespectsSorts T.sig)
    (extra : Rule → Var → Bool) (checked : check ops cols extra r = true)
    (fresh : ∀ v, extra r v = true → environment ops atoms σ v = clear)
    (pre : ∀ p ∈ r.premises, Safe ok cols (p.inst _ σ))
    (p : Fact TheoryTerm) (hp : p ∈ r.conclusions ++ r.actions) : Safe ok cols (p.inst _ σ) := by
  intro x hx
  rw [select_inst] at hx
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hx
  change (algebra ops atoms).eval (t.inst σ) = clear
  rw [← sound]
  apply Expr.clear_of_needs
  intro v hv
  have allowed := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp checked p hp) t ht) v hv
  simp only [Bool.or_eq_true,beq_iff_eq,List.contains_iff_mem] at allowed
  rcases allowed with (pub | input) | new
  · have dom := sorted v
    rw [pub] at dom
    obtain ⟨_,eq⟩ := dom
    unfold environment
    rw [eq]
    rfl
  · obtain ⟨a,ha,field⟩ := List.mem_flatMap.mp input
    obtain ⟨q,hq,selected⟩ := List.mem_flatMap.mp ha
    have mem := List.mem_map_of_mem (f := fun t : TheoryTerm => (t.inst σ).cls T.sig.equations) selected
    rw [← select_inst] at mem
    exact (encode ops a).clear_fields _ ((sound ops atoms σ a).trans (pre q hq _ mem)) _ field
  · exact fresh _ new

/-- Mark exactly the fresh names consumed by a rule with the nominated
action. Distinct consumption sites in the same execution cannot coincide. -/
noncomputable def allocated {E : List Equation} (ex : Execution FV PV E) (source : String) (n : FV) : Bits := by
  classical
  exact fun _ => decide (ex.AllocatedAt source (Msg.cls E (.fresh n)))

theorem independent_clear {T : Theory} {ex : Execution FV PV T.sig.equations}
    (valid : ex.Valid T.sig T.protocolAndDeductionRules) {i r σ} (fire : Execution.Fired T ex i r σ)
    (clean : T.protocolAndDeductionRules.all (fun r => r.conclusions.all (·.name != "Fr")) = true)
    (ops : FunctionSymbolName → α) (source : String) (v : Var) (eligible : independent source r v = true) :
    environment ops (allocated ex source) σ v = clear := by
  classical
  simp only [independent,Bool.and_eq_true,beq_iff_eq,List.contains_iff_mem] at eligible
  obtain ⟨⟨sort,has⟩,absent⟩ := eligible
  have domain := fire.sorted v
  rw [sort] at domain
  obtain ⟨n,value⟩ := domain
  have fresh := List.mem_map_of_mem (f := Fact.inst T.sig.equations σ) has
  have prem : ⟨"Fr",false,[Msg.cls T.sig.equations (.fresh n)]⟩ ∈ (r.inst T.sig.equations σ).premises := by
    simpa only [Rule.inst,Fact.inst,List.map_cons,List.map_nil,Term.inst_var,value] using fresh
  have unused : ¬ex.AllocatedAt source (Msg.cls _ (.fresh n)) := by
    intro used
    obtain ⟨p,hp,eq⟩ := (fire.allocated_iff valid clean prem source).mp used
    exact bne_iff_ne.mp (List.all_eq_true.mp absent p hp) eq
  unfold environment
  rw [value]
  funext path
  exact decide_eq_false unused

end Tamarin.Semantics.Exposure.ProjectionFlow
