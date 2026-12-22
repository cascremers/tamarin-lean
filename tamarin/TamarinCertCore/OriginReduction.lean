import TamarinShared.ProtocolProofs.QuotientApplication

/-! Case analysis on the producer of a premise. Treat rule variables as
distinct atoms, including when the producer and consumer share names.
Instantiate consumer fields from the producer, then reduce applications
with equations of the signature. Equality after this computation implies
equality for every actual firing of this pair. -/
namespace Tamarin.Cert.OriginReduction
open Tamarin.Semantics
set_option autoImplicit false

abbrev Expr := Msg (Bool × Var) String

variable {F P : Type} [PubConst P] {E : List Equation}
  {σ τ : GSubst F P}

def realize (σ τ : GSubst F P) : Expr → Msg F P
  | .fresh (fromParent,x) => if fromParent then τ x else σ x
  | .pub c => .pub (PubConst.const c)
  | .app f xs => .app f (xs.map (realize σ τ))

theorem realize_inst (θ : Nat → Expr) (e : EquationTerm) :
    realize σ τ (e.inst θ) = e.inst (realize σ τ ∘ θ) := by
  induction e using Term.rec (motive_2 := fun xs =>
    (xs.map (EquationTerm.inst θ)).map (realize σ τ) =
      xs.map (EquationTerm.inst (realize σ τ ∘ θ))) with
  | fresh v | pub v => exact v.elim
  | var => rfl
  | app f xs ih => rw [EquationTerm.inst_app,realize,EquationTerm.inst_app,ih]
  | nil => rfl
  | cons _ _ ih jh => simp only [List.map_cons,ih,jh]

def reduce (E : List Equation) (f : String) (xs : List Expr) : Expr :=
  ((E.findSome? fun e => e.grewrite? f xs).getD (.app f xs))

theorem reduce_ok (f : String) (xs : List Expr) :
    (realize σ τ (reduce E f xs)).cls E = (realize σ τ (.app f xs)).cls E := by
  unfold reduce
  cases h : E.findSome? (fun e => e.grewrite? f xs) with
  | none => rfl
  | some u =>
    obtain ⟨e,he,hu⟩ := List.exists_of_findSome?_eq_some h
    obtain ⟨_,_,s,_,_,rfl,hl⟩ := Equation.grewrite?_some hu
    simp only [Option.getD_some,← hl,realize_inst]
    exact Msg.cls_eq_iff.mpr (.symm (.inst he _))

def eval (E : List Equation) (env : Var → Expr) : TheoryTerm → Expr
  | .fresh e => e.elim
  | .pub s => .pub s
  | .var x => env x
  | .app f ts => reduce E f (ts.map (eval E env))

theorem eval_ok {env : Var → Expr} {θ : GSubst F P}
    (he : ∀ x, (realize σ τ (env x)).cls E = (θ x).cls E) (t : TheoryTerm) :
    (realize σ τ (eval E env t)).cls E = (t.inst θ).cls E := by
  induction t using Term.rec (motive_2 := fun ts =>
    ((ts.map (eval E env)).map (realize σ τ)).map (Msg.cls E) =
      (ts.map (Term.inst θ)).map (Msg.cls E)) with
  | fresh v => exact v.elim
  | pub => rw [eval,realize,Term.inst_pub]
  | var x => simpa only [eval,Term.inst_var] using he x
  | app f ts ih => rw [eval,reduce_ok,realize,Term.inst_app,Msg.cls_app,Msg.cls_app,ih]
  | nil => rfl
  | cons _ _ ih jh => simp only [List.map_cons,ih,jh]

def env (E : List Equation) (xs ys : List TheoryTerm) (x : Var) : Expr :=
  match xs.idxOf? (.var x) with
  | some i => (ys[i]?.map (eval E (fun v => .fresh (true,v)))).getD (.fresh (false,x))
  | none => .fresh (false,x)

theorem env_ok {xs ys : List TheoryTerm}
    (h : xs.map (fun u => (u.inst σ).cls E) = ys.map (fun u => (u.inst τ).cls E)) (x : Var) :
    (realize σ τ (env E xs ys x)).cls E = (σ x).cls E := by
  unfold env
  cases hi : xs.idxOf? (.var x) with
  | none => simp [realize]
  | some i =>
    simp only
    cases hy : ys[i]? with
    | none => simp [realize]
    | some t =>
      obtain ⟨hi,hit,_⟩ := List.idxOf?_eq_some_iff.mp hi
      have hx : xs[i]? = some (.var x) := by rw [List.getElem?_eq_getElem hi,hit]
      have eq := congrArg (fun us => us[i]?) h
      simp only [List.getElem?_map,hx,hy,Option.map_some,Term.inst_var,Option.some.injEq] at eq
      exact (eval_ok (σ := σ) (τ := τ) (θ := τ) (env := fun v => .fresh (true,v)) (fun _ => by simp [realize]) t).trans eq.symm

end Tamarin.Cert.OriginReduction
