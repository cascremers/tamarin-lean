import TamarinShared.ProtocolProofs.ActionArguments
import TamarinShared.ProtocolProofs.QuotientApplication

namespace Tamarin.Semantics.CausalPredecessor

/-- An argument projection may put several fields under a constructor or add a
public tag. For instance, a channel's state fact can package three event arguments
in one tuple. -/
inductive KeyExpr where
  | arg (index : Nat)
  | pub (name : String)
  | app (f : FunctionSymbolName) (args : List KeyExpr)
  deriving Repr

structure KeyAlgebra (α : Type) where
  pub : String → α
  app : FunctionSymbolName → List α → α

variable {α : Type}

namespace KeyExpr
mutual
def eval (A : KeyAlgebra α) (xs : List α) : KeyExpr → α
  | .arg i => xs[i]?.getD (A.pub "")
  | .pub s => A.pub s
  | .app f es => A.app f (evals A xs es)
def evals (A : KeyAlgebra α) (xs : List α) : List KeyExpr → List α
  | [] => []
  | e :: es => eval A xs e :: evals A xs es
end

private def syntaxAlgebra : KeyAlgebra TheoryTerm := ⟨.pub, .app⟩
noncomputable def classAlgebra (F P : Type) [PubConst P] (E : List Equation) :
    KeyAlgebra (MsgE F P E) := ⟨fun s => Msg.cls E (.pub (PubConst.const s)), MsgE.applySym⟩

variable {F P : Type} [PubConst P] (E : List Equation) (θ : GSubst F P) (xs : List TheoryTerm)

mutual
private theorem eval_inst : ∀ e,
    eval (classAlgebra F P E) (xs.map (fun x => (x.inst θ).cls E)) e =
    ((eval syntaxAlgebra xs e).inst θ).cls E
  | .arg i => by
    simp only [eval, List.getElem?_map]
    cases xs[i]? <;> rfl
  | .pub _ => rfl
  | .app f es => by
    change MsgE.applySym f _ = Msg.cls E (Term.inst θ (.app f (evals syntaxAlgebra xs es)))
    rw [evals_inst, Term.inst_app, Msg.cls_app]
    simp [List.map_map, Function.comp_def]
private theorem evals_inst : ∀ es,
    evals (classAlgebra F P E) (xs.map (fun x => (x.inst θ).cls E)) es =
    (evals syntaxAlgebra xs es).map (fun x => (x.inst θ).cls E)
  | [] => rfl
  | e :: es => by simp only [evals, List.map_cons, eval_inst, evals_inst]
end
end KeyExpr

/-- Check an equality between two expressions over the fields of every
emitter, then instantiate that equality at the observed ground action. -/
theorem action_expression {T : Theory} {F P : Type} [PubConst P] {tr : Trace F P T.sig.equations}
    (valid : IsTrace T.sig T.protocolAndDeductionRules tr) (name : String) (lhs rhs : KeyExpr)
    (checked : (T.actionPatterns name).all (fun a =>
      lhs.eval KeyExpr.syntaxAlgebra a.args == rhs.eval KeyExpr.syntaxAlgebra a.args) = true)
    {f : GFact F P T.sig.equations} {t : Rat} (seen : tr.actionOccursAt f t) (hn : f.name = name) :
    lhs.eval (KeyExpr.classAlgebra F P _) f.args = rhs.eval (KeyExpr.classAlgebra F P _) f.args := by
  obtain ⟨a, ha, θ, _, rfl⟩ := T.action_origin valid seen
  rw [hn] at ha
  simp only [Fact.inst, KeyExpr.eval_inst]
  rw [beq_iff_eq.mp (List.all_eq_true.mp checked a ha)]

structure TermProjection where
  name : String
  persistent : Bool
  fields : List KeyExpr
  deriving Repr

def TermProjection.key (A : KeyAlgebra α) (p : TermProjection) (f : Fact α) : Option (List α) :=
  if f.name = p.name ∧ f.persistent = p.persistent
  then some (KeyExpr.evals A f.args p.fields) else none

def TermProjection.raw := TermProjection.key KeyExpr.syntaxAlgebra

noncomputable def TermProjection.ground {F P : Type} [PubConst P] (E : List Equation) :=
  TermProjection.key (KeyExpr.classAlgebra F P E)

theorem TermProjection.natural {F P : Type} [PubConst P] (E : List Equation)
    (p : TermProjection) (f : Fact TheoryTerm) (θ : GSubst F P) :
    ground E p (f.inst E θ) = (raw p f).map (List.map (fun x => (x.inst θ).cls E)) := by
  by_cases h : f.name = p.name ∧ f.persistent = p.persistent <;>
    simp [ground, raw, key, Fact.inst, h, KeyExpr.evals_inst]

open TamarinDyLean in
theorem priorTermArguments (T : Theory) (source target : TermProjection)
    (carriers : List TermProjection) (arity : Nat)
    (checked : (T.protocolAndDeductionRules ++ [freshRule]).all
      (ProjectedRoute.check TermProjection.raw ⟨[source], carriers, [target]⟩) = true)
    (typed : (T.actionPatterns source.name).all (fun a =>
      !a.persistent && a.args.length == arity && a.args.all (Term.declared T.sig)) = true)
    (hn : NatSyms T.sig)
    {tr : Trace FV PV T.sig.equations} (valid : IsTrace T.sig T.protocolAndDeductionRules tr)
    {f : GFact FV PV T.sig.equations} {t : Rat} (event : tr.actionOccursAt f t)
    {k : List (MsgE FV PV T.sig.equations)} (hk : TermProjection.ground _ target f = some k) :
    ∃ (q : Rat) (xs : Fin arity → Msg FV PV), (∀ i, (xs i).Built T.sig) ∧
      (let a : GFact FV PV T.sig.equations := ⟨source.name, false, (List.ofFn xs).map (Msg.cls _)⟩
       tr.actionOccursAt a q ∧ TermProjection.ground _ source a = some k) ∧ q < t := by
  obtain ⟨q, s, he, ⟨p, hp, hs⟩, hlt⟩ := ProjectedRoute.sound TermProjection.raw
    (TermProjection.ground _) (TermProjection.natural _) ⟨[source], carriers, [target]⟩
    checked k valid event ⟨target, .head _, hk⟩
  obtain rfl := List.mem_singleton.mp hp
  have nameEq : s.name = p.name := by
    unfold TermProjection.ground TermProjection.key at hs
    split at hs
    · exact ‹_ ∧ _›.1
    · contradiction
  obtain ⟨xs, built, rfl⟩ := T.action_arguments p.name arity hn typed valid he nameEq
  exact ⟨q, xs, built, ⟨he, hs⟩, hlt⟩

end Tamarin.Semantics.CausalPredecessor
