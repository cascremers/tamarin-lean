import TamarinShared.ProtocolProofs.SignatureOccurrence
import TamarinShared.ProtocolProofs.FiringInduction

namespace Tamarin.Semantics.SignatureOccurrence
open Exposure
inductive Site where
  | variable (v : Var)
  | signature (message key : TheoryTerm)
  | token (message key : TheoryTerm)
  deriving DecidableEq

def signed : List TheoryTerm → Expr Site
  | [m,k] => .var (.signature m k)
  | _ => .zero

def token : List TheoryTerm → List (Expr Site) → Expr Site
  | [m,k,_], [data,_,fmt] => .add (.var (.token m k)) (.pair data fmt)
  | _, _ => .zero

mutual
def encode : TheoryTerm → Expr Site
  | .fresh v => nomatch v
  | .pub _ => .zero
  | .var v => .var (.variable v)
  | .app f xs => if f.text = "sign" then signed xs else
    if f.text = "jwt" then token xs (encodeList xs) else (flowOperation f).expr (encodeList xs)
def encodeList : List TheoryTerm → List (Expr Site)
  | [] => []
  | t :: ts => encode t :: encodeList ts
end

noncomputable def value {E} (mark : Marker E) (σ : GSubst FV PV) : Site → Bits
  | .variable v => ((model mark).eval (σ v)).2
  | .signature m k => fun _ => mark ((m.inst σ).cls E) ((k.inst σ).cls E)

  | .token m k => tokenRoot (mark ((m.inst σ).cls E) ((k.inst σ).cls E))

private theorem signed_eval {E} (mark : Marker E) (σ : GSubst FV PV) (xs : List TheoryTerm) :
    (signed xs).eval (value mark σ) =
      (match xs.map (fun x => (model mark).eval (x.inst σ)) with
       | [m,k] => fun _ => mark m.1 k.1
       | _ => clear) := by
  rcases xs with _ | ⟨a,_ | ⟨b,_ | ⟨c,cs⟩⟩⟩ <;> first | rfl |
    simp only [List.map_cons,List.map_nil,payload]; rfl

private theorem token_eval {E} (mark : Marker E) (σ : GSubst FV PV) (xs : List TheoryTerm)
    (ys : List (Expr Site)) (same : ys.map (Expr.eval (value mark σ)) =
      xs.map (fun x => ((model mark).eval (x.inst σ)).2)) :
    (token xs ys).eval (value mark σ) =
      tokenBits mark (xs.map fun x => (model mark).eval (x.inst σ)) := by
  rcases xs with _ | ⟨a,_ | ⟨b,_ | ⟨c,_ | ⟨d,ds⟩⟩⟩⟩ <;> try rfl
  rcases ys with _ | ⟨m,_ | ⟨k,_ | ⟨fmt,_ | ⟨z,zs⟩⟩⟩⟩ <;> simp only [List.map_nil,List.map_cons,List.cons.injEq,
    reduceCtorEq,and_false] at same
  obtain ⟨data,_,form,_⟩ := same
  simp only [token,Expr.eval,value,data,form,List.map_cons,List.map_nil,tokenBits,payload]

mutual
theorem encode_sound {E} (mark : Marker E) (σ : GSubst FV PV) (t : TheoryTerm) :
    (encode t).eval (value mark σ) = ((model mark).eval (t.inst σ)).2 := by
  cases t with
  | fresh v => cases v
  | pub => rfl
  | var => rfl
  | app f xs =>
    simp only [encode,Term.inst_app,EquationModel.eval,EquationModel.evalList_eq_map,List.map_map]
    by_cases h : f.text = "sign"
    · simp only [h,ite_true,model]
      exact signed_eval mark σ xs
    · by_cases jwt : f.text = "jwt"
      · simp only [jwt,ite_true,model]
        exact token_eval mark σ xs _ (encodeList_sound mark σ xs)
      · simp only [h,ite_false,jwt,model,Op.eval_expr,encodeList_sound,List.map_map]
        rfl
theorem encodeList_sound {E} (mark : Marker E) (σ : GSubst FV PV) (xs : List TheoryTerm) :
    (encodeList xs).map (Expr.eval (value mark σ)) =
      xs.map (fun x => ((model mark).eval (x.inst σ)).2) := by
  cases xs with
  | nil => rfl
  | cons a xs => simp only [encodeList,List.map_cons,encode_sound mark σ a,encodeList_sound mark σ xs]
end

end Tamarin.Semantics.SignatureOccurrence
