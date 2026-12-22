import TamarinShared.ProtocolProofs.EquationModel
import TamarinShared.ProtocolProofs.QuotientApplication

namespace Tamarin.Semantics.BagObservation
open Tamarin

/-- A constructor records its children, while a multiset records the
multiplicity of each actual message class. The class in the first component
also allows opaque leaves to be used as multiset elements. -/
inductive View (C : Type) where
  | atom
  | node (symbol : FunctionSymbolName) (children : List (C × View C))
  | bag (counts : List Nat → C → Nat)

variable {F P : Type} {E : List Equation}
abbrev C (F P : Type) (E : List Equation) := MsgE F P E
abbrev Observed (C : Type) := C × View C

def field {C : Type} (x : Observed C) : List Nat → Option C
  | [] => some x.1
  | i::is => match x.2 with
    | .node _ args => args[i]?.bind (fun a => field a is)
    | _ => none

noncomputable def multiplicity {C : Type} (x : Observed C) (path : List Nat) (key : C) : Nat := by
  classical
  exact match x.2 with
    | .bag counts => counts path key
    | _ => if field x path = some key then 1 else 0

noncomputable def app (f : FunctionSymbolName) (args : List (Observed (C F P E))) : Observed (C F P E) :=
  (MsgE.applySym f (args.map Prod.fst), match f, args with
    | "fst", [(_, .node "pair" [a,_])] => a.2
    | "snd", [(_, .node "pair" [_,b])] => b.2
    | "union", [a,b] => .bag fun path k => multiplicity a path k + multiplicity b path k
    | "pair", _ | "sign", _ | "pk", _ | "agg", _ => .node f args
    | _, _ => .atom)

noncomputable def model (F P : Type) (E : List Equation) : EquationModel F P (Observed (C F P E)) where
  fresh n := (Msg.cls E (.fresh n), .atom)
  pub p := (Msg.cls E (.pub p), .atom)
  app := app

theorem actual (m : Msg F P) : ((model F P E).eval m).1 = Msg.cls E m := by
  classical
  induction m using Msg.ind with
  | hfresh k => rfl
  | hpub p => rfl
  | happ f xs ih =>
    rw [EquationModel.eval, EquationModel.evalList_eq_map, Msg.cls_app]
    change MsgE.applySym f _ = MsgE.applySym f _
    congr 1
    rw [List.map_map]
    exact List.map_congr_left ih

/-- The observer respects the two projections, signature verification, and
associativity and commutativity of union. Each use fixes the actual equations
of its source signature. -/
theorem respects (subset : ∀ e ∈ E, e ∈ Signature.pairing.rules ++ Signature.signing.rules ++ acEqs "union") :
    (model F P E).Respects E := by
  intro e he θ
  apply Prod.ext
  · rw [actual, actual]
    exact Msg.cls_eq_iff.mpr (EqE.inst he θ)
  · have member := subset e he
    change e ∈ [Signature.pairing.rules[0], Signature.pairing.rules[1], Signature.signing.rules[0],
      (acEqs "union")[0], (acEqs "union")[1]] at member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl
    · rfl
    · rfl
    · rfl
    · apply congrArg View.bag
      funext path k
      change multiplicity _ path k + (multiplicity _ path k + multiplicity _ path k) =
        (multiplicity _ path k + multiplicity _ path k) + multiplicity _ path k
      omega
    · apply congrArg View.bag
      funext path k
      exact Nat.add_comm _ _

noncomputable def count (E : List Equation) (m : Msg F P) (key : C F P E) : Nat :=
  multiplicity ((model F P E).eval m) [] key

theorem count_union (x y : Msg F P) (key : C F P E) :
    count E (.app "union" [x,y]) key = count E x key + count E y key := rfl

theorem count_pair (x y : Msg F P) (key : C F P E) [dec : Decidable (Msg.cls E (.app "pair" [x,y]) = key)] :
    count E (.app "pair" [x,y]) key = if Msg.cls E (.app "pair" [x,y]) = key then 1 else 0 := by
  classical
  have shape : ((model F P E).eval (.app "pair" [x,y])).2 = .node "pair" [(model F P E).eval x, (model F P E).eval y] := rfl
  simp only [count, multiplicity, shape, field, actual, Option.some.injEq]

theorem count_congr (ok : (model F P E).Respects E) {x y : Msg F P} (same : Msg.cls E x = Msg.cls E y)
    (key : C F P E) : count E x key = count E y key :=
  congrArg (fun v => multiplicity v [] key) (congrArg ((model F P E).onClass ok) same)

noncomputable def countAt (E : List Equation) (path : List Nat) (m : Msg F P) (key : C F P E) : Nat :=
  multiplicity ((model F P E).eval m) path key

theorem countAt_union (path : List Nat) (x y : Msg F P) (key : C F P E) :
    countAt E path (.app "union" [x,y]) key = countAt E path x key + countAt E path y key := rfl

theorem countAt_congr (ok : (model F P E).Respects E) (path : List Nat) {x y : Msg F P}
    (same : Msg.cls E x = Msg.cls E y) (key : C F P E) : countAt E path x key = countAt E path y key :=
  congrArg (fun v => multiplicity v path key) (congrArg ((model F P E).onClass ok) same)

open scoped Classical in
theorem countAt_pair (path : List Nat) (x y : Msg F P) (key : C F P E) :
    countAt E (1::path) (.app "pair" [x,y]) key =
      if field ((model F P E).eval y) path = some key then 1 else 0 := by
  classical
  have shape : ((model F P E).eval (.app "pair" [x,y])).2 = .node "pair" [(model F P E).eval x, (model F P E).eval y] := rfl
  simp only [countAt, multiplicity, shape, field, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.bind_some]


end Tamarin.Semantics.BagObservation
