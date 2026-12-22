import TamarinShared.ProtocolProofs.SealedExposure

namespace Tamarin.Semantics.SealedExposure
open Exposure
inductive Atom
  | variable (x : Var)
  | box (f : FunctionSymbolName) (xs : List TheoryTerm)
  deriving DecidableEq

mutual
def syntaxOf (c : Cipher) : TheoryTerm → Expr Atom
  | .fresh v => nomatch v
  | .pub _ => .zero
  | .var v => .var (.variable v)
  | .app f xs => if f.text = c.seal ∨ f.text = c.openName then .var (.box f xs)
      else (base f).expr (syntaxList c xs)
def syntaxList (c : Cipher) : List TheoryTerm → List (Expr Atom)
  | [] => []
  | a::xs => syntaxOf c a :: syntaxList c xs
end

structure Observer (E : List Equation) where
  cipher : Cipher
  lock : Q E → Bool
  fresh : FV → Bool
  laws : (model cipher lock fresh).Respects E

noncomputable abbrev Observer.term {E} (C : Observer E) (x : M) := visible ((model C.cipher C.lock C.fresh).eval x).2
noncomputable abbrev Observer.view {E} (C : Observer E) (x : Q E) := visible ((model C.cipher C.lock C.fresh).onClass C.laws x).2
noncomputable def Observer.value {E} (C : Observer E) (σ : GSubst FV PV) : Atom → Bits
  | .variable v => C.term (σ v)
  | .box f xs => C.term (((.app f xs : TheoryTerm)).inst σ)

private theorem ordinary {E} (c : Cipher) (lock : Q E → Bool) (f : FunctionSymbolName) (xs : List (Q E × Stream))
    (h : ¬ (f.text = c.seal ∨ f.text = c.openName)) : marked c lock f xs = run (base f) (xs.map Prod.snd) := by
  rcases xs with _ | ⟨a,_ | ⟨b,_ | ⟨d,ds⟩⟩⟩ <;> simp only [marked,not_or.mp h |>.1,not_or.mp h |>.2,ite_false,List.map_cons,List.map_nil]

private theorem ordinaryView (f : FunctionSymbolName) (xs : List Stream) :
    visible (run (base f) xs) = (base f).run (xs.map visible) := by
  have ops : base f = .opaque ∨ base f = .pair ∨ base f = .left ∨ base f = .right ∨ base f = .first ∨ base f = .xor ∨ base f = .join := by
    unfold base; split <;> simp
  rcases ops with h | h | h | h | h | h | h <;> rw [h] <;> rcases xs with _ | ⟨a,_ | ⟨b,_ | ⟨d,ds⟩⟩⟩
  all_goals first | rfl | funext p; cases p with | nil => rfl | cons s p => cases s <;> rfl

mutual
theorem sound {E} (C : Observer E) (σ : GSubst FV PV) (t : TheoryTerm) :
    (syntaxOf C.cipher t).eval (C.value σ) = C.term (t.inst σ) := by
  cases t with
  | fresh v => cases v
  | pub => rfl
  | var => rfl
  | app f xs =>
    rw [syntaxOf]
    split
    · rfl
    · rename_i h
      rw [Op.eval_expr,soundList,Term.inst_app]
      change _ = visible (marked C.cipher C.lock f ((model C.cipher C.lock C.fresh).evalList _))
      rw [ordinary _ _ _ _ h,ordinaryView,EquationModel.evalList_eq_map]
      simp only [List.map_map]; rfl
theorem soundList {E} (C : Observer E) (σ : GSubst FV PV) (xs : List TheoryTerm) :
    (syntaxList C.cipher xs).map (Expr.eval (C.value σ)) = xs.map (fun x => C.term (x.inst σ)) := by
  cases xs with
  | nil => rfl
  | cons a xs => simp only [syntaxList,List.map_cons,sound C σ a,soundList C σ xs]
end

theorem sealClear {E} (C : Observer E) (a k : M) (safe : C.term a = clear) :
    C.term (.app C.cipher.seal [a,k]) = clear := by
  change visible (if C.cipher.seal = C.cipher.seal then (if C.lock ((model C.cipher C.lock C.fresh).eval k).1 then close _ else _) else _) = _
  rw [if_pos rfl]
  rw [message]
  split <;> first | exact visible_close _ | exact safe

theorem sealProtected {E} (C : Observer E) (a k : M) (hit : C.lock (Msg.cls E k) = true) :
    C.term (.app C.cipher.seal [a,k]) = clear := by
  change visible (if C.cipher.seal = C.cipher.seal then (if C.lock ((model C.cipher C.lock C.fresh).eval k).1 then close _ else _) else _) = _
  rw [if_pos rfl]
  rw [message,hit]
  exact visible_close _

theorem openClear {E} (C : Observer E) (a k : M) (no : C.lock (C.cipher.recipient (Msg.cls E k)) = false) (safe : C.term a = clear) :
    C.term (.app C.cipher.openName [a,k]) = clear := by
  have ne : C.cipher.openName ≠ C.cipher.seal := by cases C.cipher <;> decide
  change visible (if C.cipher.openName = C.cipher.seal then _ else if C.cipher.openName = C.cipher.openName then
    (if C.lock (C.cipher.recipient ((model C.cipher C.lock C.fresh).eval k).1) then unlock _ else _) else _) = _
  simpa only [ne,ite_false,ite_true,message,no,Bool.false_eq_true] using safe

end Tamarin.Semantics.SealedExposure
