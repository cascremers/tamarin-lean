import TamarinShared.ProtocolProofs.ExposureFlow
import TamarinShared.ProtocolProofs.ArgumentView
import TamarinShared.ProtocolProofs.QuotientApplication
import TamarinShared.ProtocolProofs.ExecutionInvariant

namespace Tamarin.Semantics.ConstructorOccurrence
open Exposure
abbrev Q (E : List Equation) := MsgE FV PV E
abbrev Guard (E : List Equation) := List (Q E) → Bool

/-- Name the selected constructor and specify how surrounding operations expose
their arguments. Protocols with a different encryption API can supply their
plaintext and ciphertext positions when instantiating the observation. -/
structure Pattern where
  name : String
  operation : FunctionSymbolName → Op := Exposure.operation
  /-- Retain the second argument as the plaintext of a marked ciphertext. -/
  retainSecond : Bool := false
  /-- Recover constructor marks through XOR with a statically clear operand. -/
  recoverXor : Bool := false
  /-- A structured payload carried alongside the constructor mark. -/
  retained : Option ArgumentView := none
  /-- Override the ordinary operations for protocol-specific constructors and destructors. -/
  views : FunctionSymbolName → Option ArgumentView := fun _ => none

def Pattern.payloadView (symbol : Pattern) : Option ArgumentView :=
  symbol.retained.orElse fun _ => if symbol.retainSecond then some (.primitive .second) else none

def Pattern.argumentView (symbol : Pattern) (f : FunctionSymbolName) : ArgumentView :=
  (symbol.views f).getD (.primitive (symbol.operation f))

instance : Coe String Pattern := ⟨fun name => { name }⟩

/-- Select an application by its source-equivalence-class arguments.
A mark at the selected constructor is opaque to the surrounding protocol.
Other symbols use the ordinary projection, XOR and multiset interpretation. -/
private def observation (symbol : Pattern) (mark : Bits) (xs : List Bits) :=
  match symbol.payloadView with
  | some view => branch mark (view.run xs)
  | none => mark

noncomputable def model {E} (symbol : Pattern) (guard : Guard E) : EquationModel FV PV (Q E × Bits) where
  fresh n := (Msg.cls E (.fresh n),clear)
  pub p := (Msg.cls E (.pub p),clear)
  app f xs := (MsgE.applySym f (xs.map Prod.fst),
    if f.text = symbol.name then observation symbol (fun _ => guard (xs.map Prod.fst)) (xs.map Prod.snd) else (symbol.argumentView f).run (xs.map Prod.snd))

theorem payload {E} (symbol : Pattern) (guard : Guard E) (x : Msg FV PV) :
    ((model symbol guard).eval x).1 = Msg.cls E x := by
  induction x using Msg.ind with
  | hfresh => rfl
  | hpub => rfl
  | happ f xs ih =>
    rw [Msg.cls_app]
    change MsgE.applySym f (((model symbol guard).evalList xs).map Prod.fst) = _
    rw [EquationModel.evalList_eq_map,List.map_map]
    exact congrArg (MsgE.applySym f) (List.map_congr_left ih)

inductive Site where
  | variable (v : Var)
  | application (args : List TheoryTerm)
  deriving DecidableEq

mutual
def encode (symbol : Pattern) : TheoryTerm → Expr Site
  | .fresh v => nomatch v
  | .pub _ => .zero
  | .var v => .var (.variable v)
  | .app f xs => if f.text = symbol.name then
      match symbol.payloadView with
      | some view => .pair (.var (.application xs)) (view.expr (encodeList symbol xs))
      | none => .var (.application xs)
    else (symbol.argumentView f).expr (encodeList symbol xs)
def encodeList (symbol : Pattern) : List TheoryTerm → List (Expr Site)
  | [] => []
  | t :: ts => encode symbol t :: encodeList symbol ts
end

noncomputable def value {E} (symbol : Pattern) (guard : Guard E) (σ : GSubst FV PV) : Site → Bits
  | .variable v => ((model symbol guard).eval (σ v)).2
  | .application xs => fun _ => guard (xs.map (fun x => (x.inst σ).cls E))

private theorem selected {E symbol} (guard : Guard E) (f : FunctionSymbolName) (xs : List (Q E × Bits))
    (name : f.text = symbol.name) : ((model symbol guard).app f xs).2 = observation symbol (fun _ => guard (xs.map Prod.fst)) (xs.map Prod.snd) := by
  change (if f.text = symbol.name then _ else _) = _
  rw [ite_eq_left name]

theorem observedApplication {E} (symbol : Pattern) (guard : Guard E) (args : List (Msg FV PV))
    (opaqueMark : symbol.payloadView = none := by rfl) :
    ((model symbol guard).eval (.app symbol.name args)).2 = fun _ => guard (args.map (Msg.cls E)) := by
  rw [EquationModel.eval,selected guard _ _ rfl,EquationModel.evalList_eq_map,List.map_map]
  simp only [observation,opaqueMark,Bool.false_eq_true,ite_false,Function.comp_def,payload]

theorem applicationMark {E} (symbol : Pattern) (guard : Guard E) (args : List (Msg FV PV)) :
    ((model symbol guard).eval (.app symbol.name args)).2 [false] = guard (args.map (Msg.cls E)) := by
  rw [EquationModel.eval,selected guard _ _ rfl,EquationModel.evalList_eq_map,List.map_map]
  cases h : symbol.payloadView <;> simp only [observation,h,ite_false,ite_true,Bool.false_eq_true,Function.comp_def,payload,branch]

mutual
theorem sound {E} (symbol : Pattern) (guard : Guard E) (σ : GSubst FV PV) (t : TheoryTerm) :
    (encode symbol t).eval (value symbol guard σ) = ((model symbol guard).eval (t.inst σ)).2 := by
  cases t with
  | fresh v => cases v
  | pub => rfl
  | var => rfl
  | app f xs =>
    simp only [encode,Term.inst_app,EquationModel.eval,EquationModel.evalList_eq_map,List.map_map]
    by_cases name : f.text = symbol.name
    · rw [selected guard f _ name]
      cases keep : symbol.payloadView <;>
        simp only [ite_eq_left name,observation,keep,Bool.false_eq_true,ite_false,ite_true,Expr.eval,value,
          ArgumentView.eval_expr,list_sound,List.map_map,Function.comp_def,payload]
    · simp only [name,ite_false,model,ArgumentView.eval_expr,list_sound,List.map_map]
      rfl
theorem list_sound {E} (symbol : Pattern) (guard : Guard E) (σ : GSubst FV PV) (xs : List TheoryTerm) :
    (encodeList symbol xs).map (Expr.eval (value symbol guard σ)) =
      xs.map (fun x => ((model symbol guard).eval (x.inst σ)).2) := by
  cases xs with
  | nil => rfl
  | cons a xs => simp only [encodeList,List.map_cons,sound symbol guard σ a,list_sound symbol guard σ xs]
end

def Site.relevant : Site → Bool
  | .variable v => v.sort == .msg || v.sort == .nat
  | .application _ => true

private theorem relevant_of_hit {E sig} (symbol : Pattern) (guard : Guard E) {σ : GSubst FV PV}
    (sorted : σ.RespectsSorts sig) (s : Site) (hit : value symbol guard σ s ≠ clear) :
    s.relevant = true := by
  cases s with
  | application => rfl
  | «variable» v =>
    have dom := sorted v
    cases h : v.sort <;> rw [h] at dom
    case msg => simp [Site.relevant,h]
    case nat => simp [Site.relevant,h]
    all_goals
      obtain ⟨_,eq⟩ := dom
      apply False.elim
      apply hit
      change ((model symbol guard).eval (σ v)).2 = clear
      rw [eq]
      rfl

/-- The selected columns permit state facts to store opaque keys in
private positions outside the public-message invariant. -/
def inputs (symbol : Pattern) (cols : Columns) (r : Rule) :=
  (r.premises.flatMap (select cols)).flatMap fun t =>
    if symbol.recoverXor then (encode symbol t).recoverable else (encode symbol t).fields

def obligations (symbol : Pattern) (cols : Columns) (rules : List Rule) : List (Rule × Site) :=
  rules.flatMap fun r => (r.conclusions.flatMap (select cols)).flatMap fun t =>
    (((encode symbol t).needs.filter fun s => s.relevant && !(inputs symbol cols r).contains s).map (r, ·))

def Clear {E symbol} (guard : Guard E) (ok : (model symbol guard).Respects E) (cols : Columns) (f : GFact FV PV E) :=
  ∀ x ∈ select cols f, ((model symbol guard).onClass ok x).2 = clear

theorem site_or_input {T : Theory} (symbol : Pattern) (guard : Guard T.sig.equations)
    (ok : (model symbol guard).Respects T.sig.equations) (cols : Columns) {r : Rule} {rules : List Rule}
    (member : r ∈ rules) {σ : GSubst FV PV} (sorted : σ.RespectsSorts T.sig)
    {c} (hc : c ∈ r.conclusions) (bad : ¬ Clear guard ok cols (c.inst _ σ))
    (pre : ∀ p ∈ r.premises, Clear guard ok cols (p.inst _ σ)) :
    ∃ s, (r,s) ∈ obligations symbol cols rules ∧ value symbol guard σ s ≠ clear := by
  classical
  apply Classical.byContradiction
  intro no
  simp only [not_exists,not_and,Classical.not_not] at no
  apply bad
  rintro _ hx
  rw [select_inst] at hx
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
  change ((model symbol guard).eval (a.inst σ)).2 = clear
  rw [← sound]
  apply Expr.clear_of_needs
  intro s hs
  apply Classical.byContradiction
  intro hit
  by_cases held : s ∈ inputs symbol cols r
  · obtain ⟨t,tm,field⟩ := List.mem_flatMap.mp held
    obtain ⟨p,hp,ht⟩ := List.mem_flatMap.mp tm
    have mem := List.mem_map_of_mem (f := fun t : TheoryTerm => (t.inst σ).cls T.sig.equations) ht
    rw [← select_inst] at mem
    have good := pre p hp _ mem
    split at field
    · exact hit ((encode symbol t).clear_recoverable _ ((sound symbol guard σ t).trans good) s field)
    · exact hit ((encode symbol t).clear_fields _ ((sound symbol guard σ t).trans good) s field)
  · apply hit (no s ?_)
    exact List.mem_flatMap.mpr ⟨r,member,List.mem_flatMap.mpr ⟨a,List.mem_flatMap.mpr ⟨c,hc,ha⟩,
      List.mem_map.mpr ⟨s,List.mem_filter.mpr ⟨hs,by simp [relevant_of_hit symbol guard sorted s hit,held]⟩,rfl⟩⟩⟩

theorem earlier {T : Theory} {ex : Execution FV PV T.sig.equations} (symbol : Pattern) (guard : Guard T.sig.equations)
    (ok : (model symbol guard).Respects T.sig.equations) (cols : Columns)
    (valid : ex.Valid T.sig T.protocolAndDeductionRules) {i r σ} (fire : Execution.Fired T ex i r σ)
    (p : Fact TheoryTerm) (hp : p ∈ r.premises) (bad : ¬ Clear guard ok cols (p.inst _ σ)) :
    ∃ ep ∈ obligations symbol cols (T.protocolAndDeductionRules ++ [freshRule]), ∃ τ j,
      j < i ∧ Execution.Fired T ex j ep.1 τ ∧ value symbol guard τ ep.2 ≠ clear := by
  induction i using Nat.strongRecOn generalizing r σ p with
  | ind i ih =>
    obtain ⟨ep,he,ρ,j,lt,made,same⟩ := fire.origin valid p hp
    have membership : ep.1 ∈ T.protocolAndDeductionRules ++ [freshRule] ∧ ep.2 ∈ ep.1.conclusions := by
      obtain ⟨rr,hr,mem⟩ := List.mem_flatMap.mp he
      obtain ⟨c,hc,rfl⟩ := List.mem_map.mp mem
      exact ⟨hr,(List.mem_filter.mp hc).1⟩
    rw [← same] at bad
    by_cases pre : ∀ q ∈ ep.1.premises, Clear guard ok cols (q.inst _ ρ)
    · obtain ⟨site,mem,hit⟩ := site_or_input symbol guard ok cols membership.1 made.sorted membership.2 bad pre
      exact ⟨(ep.1,site),mem,ρ,j,lt,made,hit⟩
    · simp only [Classical.not_forall] at pre
      obtain ⟨q,hq,dirty⟩ := pre
      obtain ⟨site,mem,τ,k,earlier,origin,hit⟩ := ih j lt made q hq dirty
      exact ⟨site,mem,τ,k,by omega,origin,hit⟩

end Tamarin.Semantics.ConstructorOccurrence
