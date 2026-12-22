import Tamarin.Semantics.Lemmas

/-! Any interpretation respecting the generating equations can distinguish messages
in the book's quotient. For a separation proof the interpretation need only respect
the equations, and can ignore distinctions that the proof does not use. -/

namespace Tamarin.Semantics

structure EquationModel (F P A : Type) where
  fresh : F → A
  pub : P → A
  app : FunctionSymbolName → List A → A

namespace EquationModel

variable {F P A : Type} (M : EquationModel F P A)

mutual
def eval (M : EquationModel F P A) : Msg F P → A
  | .fresh x => M.fresh x
  | .pub x => M.pub x
  | .var x => nomatch x
  | .app f ts => M.app f (M.evalList ts)
def evalList (M : EquationModel F P A) : List (Msg F P) → List A
  | [] => []
  | t :: ts => M.eval t :: M.evalList ts
end

theorem evalList_eq_map (M : EquationModel F P A) : ∀ ts, M.evalList ts = ts.map M.eval
  | [] => rfl
  | t :: ts => congrArg (M.eval t :: ·) (M.evalList_eq_map ts)

def Respects (E : List Equation) : Prop :=
  ∀ e ∈ E, ∀ θ : Nat → Msg F P, M.eval (e.lhs.inst θ) = M.eval (e.rhs.inst θ)

theorem sound {E : List Equation} (ok : M.Respects E) {s t : Msg F P} (eqn : EqE E s t) :
    M.eval s = M.eval t := by
  induction eqn with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | cong f pre post _ ih =>
    simp only [eval, evalList_eq_map, List.map_append, List.map_cons, ih]
  | inst h θ => exact ok _ h θ

def onClass {E : List Equation} (ok : M.Respects E) : MsgE F P E → A :=
  Quotient.lift M.eval (fun _ _ h => M.sound ok h)

end EquationModel
end Tamarin.Semantics
