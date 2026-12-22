import TamarinShared.ProtocolProofs.ExposureTerms
import TamarinShared.ProtocolProofs.QuotientApplication

namespace Tamarin.Semantics.GuardedEnvelope
open Exposure
abbrev Q (E : List Equation) := MsgE FV PV E
abbrev Guard (E : List Equation) := Q E → Q E → Bool

/-- At request sites the guard sees the recipient and body. At response sites
it sees the session and body. A protected request still exposes its recipient. -/
noncomputable def model (requests : Bool) {E} (tag : Nat) (guard : Guard E) : EquationModel FV PV (Q E × Bits) where
  fresh n := (Msg.cls E (.fresh n),fun _ => decide (n = tag))
  pub s := (Msg.cls E (.pub s),clear)
  app f xs := (MsgE.applySym f (xs.map Prod.fst),
    if f.text = "https_response" then
      match xs with
      | [id,body] => if guard id.1 body.1 then clear else body.2
      | _ => clear
    else if f.text == "https_request" && requests then
      match xs with
      | [id,_,body] => branch id.2 (if guard id.1 body.1 then clear else body.2)
      | _ => clear
    else (operation f).run (xs.map Prod.snd))

theorem payload (requests : Bool) {E} (tag : Nat) (guard : Guard E) (x : Msg FV PV) :
    ((model requests tag guard).eval x).1 = Msg.cls E x := by
  induction x using Msg.ind with
  | hfresh => rfl
  | hpub => rfl
  | happ f xs ih =>
    rw [Msg.cls_app]
    change MsgE.applySym f (((model requests tag guard).evalList xs).map Prod.fst) = _
    rw [EquationModel.evalList_eq_map,List.map_map]
    exact congrArg (MsgE.applySym f) (List.map_congr_left ih)

/-- The body of a response that misses the guard keeps all its observable projections. -/
theorem visibleResponse {E} (requests : Bool) (tag : Nat) (guard : Guard E) (id body : Msg FV PV)
    (visible : guard (id.cls E) (body.cls E) = false) :
    ((model requests tag guard).eval (.app "https_response" [id,body])).2 = ((model requests tag guard).eval body).2 := by
  change (if guard (((model requests tag guard).eval id).1) (((model requests tag guard).eval body).1)
    then clear else _) = _
  rw [payload,payload,visible]
  rfl

theorem respects (requests : Bool) {E} (tag : Nat) (guard : Guard E) (allowed : ∀ e ∈ E, e ∈ Exposure.equations) :
    (model requests tag guard).Respects E := by
  intro e he σ
  apply Prod.ext
  · rw [payload,payload]
    exact Msg.cls_eq_iff.mpr (.inst he σ)
  · have mem := allowed e he
    simp only [Exposure.equations, Signature.pairing, Signature.symmetricEncryption,
      Signature.asymmetricEncryption, Signature.signing, Signature.revealingSigning, acEqs,
      dhRewriteRules, dhIdentities, dhCompletionRules, xorRewriteRules, List.mem_append, List.mem_cons, List.not_mem_nil,
      or_false, or_assoc] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first
      | rfl
      | funext p; change Bool.xor (Bool.xor _ _) _ = _; exact Exposure.bitCancelRight ..
      | funext p; change Bool.xor _ (Bool.xor _ _) = _; exact Exposure.bitCancelLeft ..
      | funext p; change Bool.xor (Bool.xor _ _) (Bool.xor _ _) = Bool.xor _ _; exact Exposure.bitCancelMiddle ..
      | funext p; exact (Bool.or_assoc ..).symm
      | funext p; exact Bool.or_comm ..
      | funext p; exact (Bool.xor_assoc ..).symm
      | funext p; exact Bool.xor_comm ..
      | funext p; exact Bool.xor_false ..
      | funext p; exact Bool.xor_self ..

abbrev Policy := TheoryTerm → Bool

noncomputable def actual (requests : Bool) {E} (guard : Guard E) (σ : GSubst FV PV) : Policy
  | .app _ [id,body] => guard ((id.inst σ).cls E) ((body.inst σ).cls E)
  | .app _ [id,_,body] => requests && guard ((id.inst σ).cls E) ((body.inst σ).cls E)
  | _ => false

private def bodyExpr (blocked : Bool) : List Expr → Expr
  | [_,b] => if blocked then .zero else b
  | _ => .zero

private def requestExpr (blocked : Bool) : List Expr → Expr
  | [id,_,body] => .pair id (if blocked then .zero else body)
  | _ => .zero

mutual
def encode (requests : Bool) (policy : Policy) : TheoryTerm → Expr
  | .fresh v => nomatch v
  | .pub _ => .zero
  | .var v => .var v
  | .app f xs =>
    if f.text = "https_response" then bodyExpr (policy (.app f xs)) (encodeList requests policy xs)
    else if f.text == "https_request" && requests then requestExpr (policy (.app f xs)) (encodeList requests policy xs)
    else (operation f).expr (encodeList requests policy xs)
def encodeList (requests : Bool) (policy : Policy) : List TheoryTerm → List Expr
  | [] => []
  | t :: ts => encode requests policy t :: encodeList requests policy ts
end

noncomputable abbrev env (requests : Bool) {E} (tag : Nat) (guard : Guard E) (σ : GSubst FV PV) (v : Var) :=
  ((model requests tag guard).eval (σ v)).2

private theorem evalBody (env : Var → Bits) (blocked : Bool) (ts : List Expr) :
    (bodyExpr blocked ts).eval env = (match ts.map (Expr.eval env) with
      | [_,b] => if blocked then clear else b | _ => clear) := by
  rcases ts with _ | ⟨a,_ | ⟨b,_ | ⟨c,cs⟩⟩⟩ <;> cases blocked <;> rfl

private theorem evalRequest (env : Var → Bits) (blocked : Bool) (ts : List Expr) :
    (requestExpr blocked ts).eval env = (match ts.map (Expr.eval env) with
      | [id,_,body] => branch id (if blocked then clear else body) | _ => clear) := by
  rcases ts with _ | ⟨_,_ | ⟨_,_ | ⟨_,_ | ⟨_,_⟩⟩⟩⟩ <;> cases blocked <;> rfl

mutual
theorem sound (requests : Bool) {E} (tag : Nat) (guard : Guard E) (σ : GSubst FV PV) (t : TheoryTerm) :
    (encode requests (actual requests guard σ) t).eval (env requests tag guard σ) = ((model requests tag guard).eval (t.inst σ)).2 := by
  cases t with
  | fresh v => cases v
  | pub => rfl
  | var => rfl
  | app f xs =>
    simp only [encode,Term.inst_app,EquationModel.eval,EquationModel.evalList_eq_map,List.map_map]
    by_cases h : f.text = "https_response"
    · simp only [h,ite_true,evalBody,list_sound,model]
      rcases xs with _ | ⟨a,_ | ⟨b,_ | ⟨c,cs⟩⟩⟩ <;> first | rfl |
        change (if guard ((a.inst σ).cls E) ((b.inst σ).cls E) then clear else _) =
          (if guard (((model requests tag guard).eval (a.inst σ)).1) (((model requests tag guard).eval (b.inst σ)).1) then clear else _)
        rw [payload,payload]
        rfl
    · by_cases req : (f.text == "https_request" && requests) = true
      · have enabled : requests = true := by cases requests <;> simp_all
        subst requests
        simp only [h,ite_false,req,ite_true,evalRequest,list_sound,model]
        rcases xs with _ | ⟨a,_ | ⟨b,_ | ⟨c,_ | ⟨d,ds⟩⟩⟩⟩ <;> first | rfl |
          change branch _ (if guard ((a.inst σ).cls E) ((c.inst σ).cls E) then clear else _) =
            branch _ (if guard (((model true tag guard).eval (a.inst σ)).1) (((model true tag guard).eval (c.inst σ)).1) then clear else _)
          rw [payload,payload]
          rfl
      · simp only [h,req,model,Bool.false_eq_true,ite_false,Op.eval_expr,list_sound,List.map_map]
        rfl
theorem list_sound (requests : Bool) {E} (tag : Nat) (guard : Guard E) (σ : GSubst FV PV) (xs : List TheoryTerm) :
    (encodeList requests (actual requests guard σ) xs).map (Expr.eval (env requests tag guard σ)) =
      xs.map (fun x => ((model requests tag guard).eval (x.inst σ)).2) := by
  cases xs with
  | nil => rfl
  | cons a xs => simp only [encodeList,List.map_cons,sound requests tag guard σ a,list_sound requests tag guard σ xs]
end

end Tamarin.Semantics.GuardedEnvelope


namespace Tamarin.Semantics.GuardedResponse
open Exposure
export GuardedEnvelope (Q Guard Policy)
noncomputable abbrev actual {E} (guard : Guard E) (σ : GSubst FV PV) := GuardedEnvelope.actual false guard σ
noncomputable abbrev model {E} (tag : Nat) (guard : Guard E) := GuardedEnvelope.model false tag guard
theorem payload {E} (tag : Nat) (guard : Guard E) (x : Msg FV PV) :
    ((model tag guard).eval x).1 = Msg.cls E x := GuardedEnvelope.payload false tag guard x
theorem respects {E} (tag : Nat) (guard : Guard E) (allowed : ∀ e ∈ E, e ∈ Exposure.equations) :
    (model tag guard).Respects E := GuardedEnvelope.respects false tag guard allowed
abbrev encode := GuardedEnvelope.encode false
abbrev encodeList := GuardedEnvelope.encodeList false
noncomputable abbrev env {E} (tag : Nat) (guard : Guard E) := GuardedEnvelope.env false tag guard
theorem sound {E} (tag : Nat) (guard : Guard E) (σ : GSubst FV PV) (t : TheoryTerm) :
    (encode (actual guard σ) t).eval (env tag guard σ) = ((model tag guard).eval (t.inst σ)).2 := GuardedEnvelope.sound false tag guard σ t
theorem list_sound {E} (tag : Nat) (guard : Guard E) (σ : GSubst FV PV) (xs : List TheoryTerm) :
    (encodeList (actual guard σ) xs).map (Expr.eval (env tag guard σ)) =
      xs.map (fun x => ((model tag guard).eval (x.inst σ)).2) := GuardedEnvelope.list_sound false tag guard σ xs
end Tamarin.Semantics.GuardedResponse
