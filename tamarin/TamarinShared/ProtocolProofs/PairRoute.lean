import TamarinShared.ProtocolProofs.TermProjection

namespace Tamarin.Semantics.CausalPredecessor.PairRoute

private def applyTerm (f : FunctionSymbolName) (xs : List TheoryTerm) : TheoryTerm :=
  match f, xs with
  | "fst", [.app "pair" [x,_]] => x
  | "snd", [.app "pair" [_,y]] => y
  | _, _ => .app f xs

private def algebra : KeyAlgebra TheoryTerm := ⟨.pub,applyTerm⟩
def raw := TermProjection.key algebra

variable {F P : Type} [PubConst P] {E : List Equation}
variable (fstEq : Tamarin.Semantics.Signature.pairing.rules[0] ∈ E) (sndEq : Tamarin.Semantics.Signature.pairing.rules[1] ∈ E)
variable (θ : GSubst F P)
private abbrev value (θ : GSubst F P) (E : List Equation) (p : TheoryTerm) := (p.inst θ).cls E

include fstEq sndEq

private theorem app_sound (f : FunctionSymbolName) (xs : List TheoryTerm) :
    MsgE.applySym f (xs.map (value θ E)) = value θ E (applyTerm f xs) := by
  have ordinary : MsgE.applySym f (xs.map (value θ E)) = value θ E (.app f xs) := by
    rw [value,Term.inst_app,Msg.cls_app]
    simp [value,List.map_map,Function.comp_def]
  rw [ordinary]
  unfold applyTerm
  split
  next x y => exact Msg.cls_eq_iff.mpr (EqE.inst fstEq (fun i => if i = 0 then x.inst θ else y.inst θ))
  next x y => exact Msg.cls_eq_iff.mpr (EqE.inst sndEq (fun i => if i = 0 then x.inst θ else y.inst θ))
  next => rfl

mutual
private theorem eval_sound (xs : List TheoryTerm) : ∀ e,
    KeyExpr.eval (KeyExpr.classAlgebra F P E) (xs.map (value θ E)) e =
    value θ E (KeyExpr.eval algebra xs e)
  | .arg i => by
    simp only [KeyExpr.eval,List.getElem?_map]
    cases xs[i]? <;> rfl
  | .pub _ => rfl
  | .app f es => by
    change MsgE.applySym f _ = value θ E (applyTerm f _)
    rw [evals_sound xs es]
    exact app_sound fstEq sndEq θ _ _
private theorem evals_sound (xs : List TheoryTerm) : ∀ es,
    KeyExpr.evals (KeyExpr.classAlgebra F P E) (xs.map (value θ E)) es =
    (KeyExpr.evals algebra xs es).map (value θ E)
  | [] => rfl
  | e :: es => by
    simp only [KeyExpr.evals,List.map_cons,eval_sound xs e,evals_sound xs es]
end

theorem natural (p : TermProjection) (f : Fact TheoryTerm) :
    TermProjection.ground E p (f.inst E θ) = (raw p f).map (List.map (value θ E)) := by
  by_cases h : f.name = p.name ∧ f.persistent = p.persistent
  · simp only [TermProjection.ground,raw,TermProjection.key,Fact.inst,h,true_and,ite_true,Option.map_some,Option.some.injEq]
    exact evals_sound fstEq sndEq θ _ _
  · simp [TermProjection.ground,raw,TermProjection.key,Fact.inst,h]

omit fstEq sndEq

theorem priorArguments (T : Theory) (source target : TermProjection) (carriers : List TermProjection)
    (arity : Nat) (fstEq : Tamarin.Semantics.Signature.pairing.rules[0] ∈ T.sig.equations)
    (sndEq : Tamarin.Semantics.Signature.pairing.rules[1] ∈ T.sig.equations)
    (checked : (T.protocolAndDeductionRules ++ [freshRule]).all
      (ProjectedRoute.check raw ⟨[source], carriers, [target]⟩) = true)
    (typed : (T.actionPatterns source.name).all (fun a =>
      !a.persistent && a.args.length == arity && a.args.all (Term.declared T.sig)) = true)
    (hn : TamarinDyLean.NatSyms T.sig)
    {tr : Trace FV PV T.sig.equations} (valid : IsTrace T.sig T.protocolAndDeductionRules tr)
    {f : GFact FV PV T.sig.equations} {t : Rat} (event : tr.actionOccursAt f t)
    {k : List (MsgE FV PV T.sig.equations)} (hk : TermProjection.ground _ target f = some k) :
    ∃ (q : Rat) (xs : Fin arity → Msg FV PV), (∀ i, (xs i).Built T.sig) ∧
      (let a : GFact FV PV T.sig.equations := ⟨source.name,false,(List.ofFn xs).map (Msg.cls _)⟩
       tr.actionOccursAt a q ∧ TermProjection.ground _ source a = some k) ∧ q < t := by
  obtain ⟨q,s,seen,⟨p,hp,hs⟩,earlier⟩ := ProjectedRoute.sound raw (TermProjection.ground _)
    (fun p f θ => natural fstEq sndEq θ p f) ⟨[source],carriers,[target]⟩ checked k valid event ⟨target,.head _,hk⟩
  obtain rfl := List.mem_singleton.mp hp
  have name : s.name = p.name := by
    unfold TermProjection.ground TermProjection.key at hs
    split at hs
    · exact ‹_ ∧ _›.1
    · contradiction
  obtain ⟨xs,built,rfl⟩ := T.action_arguments _ arity hn typed valid seen name
  exact ⟨q,xs,built,⟨seen,hs⟩,earlier⟩

end Tamarin.Semantics.CausalPredecessor.PairRoute
