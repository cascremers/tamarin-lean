import TamarinShared.ProtocolProofs.ConstructorFields

namespace Tamarin.Semantics.ConstructorOccurrence
open Exposure
variable {E : List Equation}

abbrev SignatureGuard (E : List Equation) := Q E → Q E → Bool

/-- Select a two-argument signature by payload and public verification key. -/
noncomputable def signingGuard (g : SignatureGuard E) : Guard E
  | [m,k] => g m (MsgE.applySym "pk" [k])
  | _ => false

/-- In a model with protocol-specific ciphertext projections, verification
observes the signature mark and carries a separate truth bit. Each caller
checks this interpretation against its complete source equation list. -/
noncomputable def verificationWithTests (tests : List String) (sym : Pattern) (g : SignatureGuard E) : EquationModel FV PV ((Q E × Bits) × Bits) where
  fresh n := ((Msg.cls E (.fresh n),clear),clear)
  pub s := ((Msg.cls E (.pub s),clear),clear)
  app f xs := ((model sym (signingGuard g)).app f (xs.map Prod.fst),
    match f.text,xs with
    | "true", [] => fun _ => true
    | "verify", [s,m,k] => fun _ => !(g m.1.1 k.1.1) || s.1.2 []
    | _,_ => if tests.contains f.text then fun _ => true else (sym.argumentView f).run (xs.map Prod.snd))

theorem verificationWithTests_fst (tests : List String) (sym : Pattern) (g : SignatureGuard E) (x : Msg FV PV) :
    ((verificationWithTests tests sym g).eval x).1 = (model sym (signingGuard g)).eval x := by
  induction x using Msg.ind with
  | hfresh => rfl
  | hpub => rfl
  | happ f xs ih =>
    change (model sym _).app f (((verificationWithTests tests sym g).evalList xs).map Prod.fst) = _
    rw [EquationModel.eval,EquationModel.evalList_eq_map,EquationModel.evalList_eq_map,List.map_map]
    exact congrArg ((model sym _).app f) (List.map_congr_left ih)

theorem markedOfVerificationWithTests (tests : List String) (sym : Pattern) (g : SignatureGuard E) (ok : (verificationWithTests tests sym g).Respects E)
    {s m k : Msg FV PV} (verify : Msg.cls E (.app "verify" [s,m,k]) = Msg.cls E (.app "true" []))
    (selected : g (m.cls E) (k.cls E) = true) : ((model sym (signingGuard g)).eval s).2 [] = true := by
  have bit := congrFun (congrArg Prod.snd ((verificationWithTests tests sym g).sound ok (Msg.cls_eq_iff.mp verify))) []
  change (!(g ((verificationWithTests tests sym g).eval m).1.1 ((verificationWithTests tests sym g).eval k).1.1) ||
    ((verificationWithTests tests sym g).eval s).1.2 []) = true at bit
  simpa only [verificationWithTests_fst,payload,selected,Bool.not_true,Bool.false_or] using bit

noncomputable abbrev verification (sym : Pattern) (g : SignatureGuard E) := verificationWithTests [] sym g

theorem verification_fst (sym : Pattern) (g : SignatureGuard E) (x : Msg FV PV) :
    ((verification sym g).eval x).1 = (model sym (signingGuard g)).eval x := verificationWithTests_fst [] sym g x

theorem markedOfVerification (sym : Pattern) (g : SignatureGuard E) (ok : (verification sym g).Respects E)
    {s m k : Msg FV PV} (verify : Msg.cls E (.app "verify" [s,m,k]) = Msg.cls E (.app "true" []))
    (selected : g (m.cls E) (k.cls E) = true) : ((model sym (signingGuard g)).eval s).2 [] = true :=
  markedOfVerificationWithTests [] sym g ok verify selected

theorem dirtyMarkedVariable {sym : Pattern} {guard : Guard E} (ok : (model sym guard).Respects E)
    (cols : Columns) {σ : GSubst FV PV} {p : Fact TheoryTerm} {t : TheoryTerm} {v : Var}
    (selected : t ∈ select cols p) (site : .variable v ∈ (encode sym t).fields)
    (marked : ((model sym guard).eval (σ v)).2 [] = true) : ¬ Clear guard ok cols (p.inst E σ) := by
  intro clean
  have mem := List.mem_map_of_mem (f := fun t : TheoryTerm => (t.inst σ).cls E) selected
  rw [← select_inst] at mem
  have good := (encode sym t).clear_fields _ ((sound sym guard σ t).trans (clean _ mem)) _ site
  exact Bool.noConfusion (marked.symm.trans (congrFun good []))

end Tamarin.Semantics.ConstructorOccurrence
