import TamarinShared.ProtocolProofs.BranchingOrigins
import TamarinShared.ProtocolProofs.ConstructorVerification

namespace Tamarin.Semantics.BranchingViews
open Exposure
open ConstructorOccurrence (SignatureGuard signingGuard)
variable {E : List Equation}

noncomputable abbrev signatures (ops : Operations E) (g : SignatureGuard E) :=
  model ops (some "sign") (signingGuard g) (fun _ => clear)

/-- Preserve signature marks across a branch-dependent projection while
evaluating the result of a verification in a second component. -/
noncomputable def verification (ops : Operations E) (g : SignatureGuard E) :
    EquationModel FV PV ((ConstructorOccurrence.Q E × Bits) × Bits) where
  fresh n := ((Msg.cls E (.fresh n),clear),clear)
  pub s := ((Msg.cls E (.pub s),clear),clear)
  app f xs := ((signatures ops g).app f (xs.map Prod.fst),
    if f.text = "true" then fun _ => true else if f.text = "verify" then
      match xs with | [s,m,k] => fun _ => !(g m.1.1 k.1.1) || s.1.2 [] | _ => clear
    else (ops.choose f (xs.map (fun x => x.1.1))).run (xs.map Prod.snd))

theorem verification_fst (ops : Operations E) (g : SignatureGuard E) (x : Msg FV PV) :
    ((verification ops g).eval x).1 = (signatures ops g).eval x := by
  induction x using Msg.ind with
  | hfresh => rfl
  | hpub => rfl
  | happ f xs ih =>
    change (signatures ops g).app f (((verification ops g).evalList xs).map Prod.fst) = _
    rw [EquationModel.eval,EquationModel.evalList_eq_map,EquationModel.evalList_eq_map,List.map_map]
    exact congrArg ((signatures ops g).app f) (List.map_congr_left ih)

theorem verification_projected (ops : Operations E) (g : SignatureGuard E) (f : FunctionSymbolName) (xs : List (Msg FV PV))
    (ordinary : f.text ≠ "verify") (notTrue : f.text ≠ "true") :
    ((verification ops g).eval (.app f xs)).2 =
      (ops.choose f (xs.map (Msg.cls E))).run (xs.map fun x => ((verification ops g).eval x).2) := by
  rw [EquationModel.eval]
  change (if _ then _ else _) = _
  simp only [ite_eq_right notTrue,ite_eq_right ordinary,EquationModel.evalList_eq_map,List.map_map,Function.comp_def,
    verification_fst,signatures,payload]

theorem mark_of_verified (ops : Operations E) (g : SignatureGuard E) (ok : (verification ops g).Respects E)
    {s m k : Msg FV PV} (verify : Msg.cls E (.app "verify" [s,m,k]) = Msg.cls E (.app "true" []))
    (selected : g (m.cls E) (k.cls E) = true) : ((signatures ops g).eval s).2 [] = true := by
  have bit := congrFun (congrArg Prod.snd ((verification ops g).sound ok (Msg.cls_eq_iff.mp verify))) []
  change (!(g ((verification ops g).eval m).1.1 ((verification ops g).eval k).1.1) ||
    ((verification ops g).eval s).1.2 []) = true at bit
  simpa only [verification_fst,signatures,payload,selected,Bool.not_true,Bool.false_or] using bit

end Tamarin.Semantics.BranchingViews
