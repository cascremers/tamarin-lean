import Tamarin.Semantics.Lemmas

/-! # Equality modulo E and algebras

Equality modulo E (`EqE`) is the congruence that the instances of the equations generate, so a
proof that two messages are *different* modulo E, or that a property of messages does not
depend on the representative, needs a model: an algebra in which the equations hold. This file
gives the value of a term in an algebra (`Term.evalIn`) and the soundness of `EqE`
(`EqE.eval_eq`): messages that are equal modulo E have the same value in every algebra that
satisfies E. A function on messages defined through such a value is a function on messages
modulo E (`MsgE.eval`).
-/

namespace Tamarin.Semantics

variable {FreshValue PublicConstant Variable : Type} {A : Type}

mutual
/-- The value of a term in the algebra with carrier `A` that interprets the function symbol
`f` by `I f`, given values for the fresh values, the public constants and the variables. The
interpretation takes the list of arguments, as a term fixes no arity. -/
def Term.evalIn (I : FunctionSymbolName → List A → A) (fr : FreshValue → A) (pu : PublicConstant → A)
    (ρ : Variable → A) : Term FreshValue PublicConstant Variable → A
  | .fresh n => fr n
  | .pub p => pu p
  | .var x => ρ x
  | .app f args => I f (Term.evalList I fr pu ρ args)
/-- `Term.evalIn` on each term of a list. -/
def Term.evalList (I : FunctionSymbolName → List A → A) (fr : FreshValue → A) (pu : PublicConstant → A)
    (ρ : Variable → A) : List (Term FreshValue PublicConstant Variable) → List A
  | [] => []
  | t :: ts => Term.evalIn I fr pu ρ t :: Term.evalList I fr pu ρ ts
end

/-- `Term.evalList` applies `Term.evalIn` to each term of the list. -/
theorem Term.evalList_eq (I : FunctionSymbolName → List A → A) (fr : FreshValue → A) (pu : PublicConstant → A)
    (ρ : Variable → A) : ∀ ts : List (Term FreshValue PublicConstant Variable),
      Term.evalList I fr pu ρ ts = ts.map (Term.evalIn I fr pu ρ)
  | [] => rfl
  | t :: ts => congrArg (Term.evalIn I fr pu ρ t :: ·) (Term.evalList_eq I fr pu ρ ts)

/-- The value of an application is the interpretation of its symbol at the values of the
arguments. -/
theorem Term.eval_app (I : FunctionSymbolName → List A → A) (fr : FreshValue → A) (pu : PublicConstant → A)
    (ρ : Variable → A) (f : FunctionSymbolName) (args : List (Term FreshValue PublicConstant Variable)) :
    (Term.app f args).evalIn I fr pu ρ = I f (args.map (Term.evalIn I fr pu ρ)) := by
  rw [Term.evalIn, Term.evalList_eq]

section Subst

variable {FreshValue' PublicConstant' Variable' : Type}

mutual
/-- Substitution and evaluation: the value of `tσ` is the value of `t` where each variable has
the value of its image. -/
theorem Term.eval_subst (I : FunctionSymbolName → List A → A) (fr : FreshValue' → A) (pu : PublicConstant' → A)
    (ρ : Variable' → A) (fr' : FreshValue → Term FreshValue' PublicConstant' Variable')
    (pu' : PublicConstant → Term FreshValue' PublicConstant' Variable')
    (σ : Variable → Term FreshValue' PublicConstant' Variable') :
    ∀ t : Term FreshValue PublicConstant Variable,
      (t.subst fr' pu' σ).evalIn I fr pu ρ =
        t.evalIn I (fun n => (fr' n).evalIn I fr pu ρ) (fun p => (pu' p).evalIn I fr pu ρ) (fun x => (σ x).evalIn I fr pu ρ)
  | .fresh _ => rfl
  | .pub _ => rfl
  | .var _ => rfl
  | .app f args => by
    simp only [Term.subst, Term.evalIn]
    rw [Term.evalList_subst I fr pu ρ fr' pu' σ args]
/-- `Term.eval_subst` for a list of terms. -/
theorem Term.evalList_subst (I : FunctionSymbolName → List A → A) (fr : FreshValue' → A) (pu : PublicConstant' → A)
    (ρ : Variable' → A) (fr' : FreshValue → Term FreshValue' PublicConstant' Variable')
    (pu' : PublicConstant → Term FreshValue' PublicConstant' Variable')
    (σ : Variable → Term FreshValue' PublicConstant' Variable') :
    ∀ ts : List (Term FreshValue PublicConstant Variable),
      Term.evalList I fr pu ρ (Term.substList fr' pu' σ ts) =
        Term.evalList I (fun n => (fr' n).evalIn I fr pu ρ) (fun p => (pu' p).evalIn I fr pu ρ)
          (fun x => (σ x).evalIn I fr pu ρ) ts
  | [] => rfl
  | t :: ts => by
    simp only [Term.substList, Term.evalList]
    rw [Term.eval_subst I fr pu ρ fr' pu' σ t, Term.evalList_subst I fr pu ρ fr' pu' σ ts]
end

end Subst

/-- The algebra satisfies the equations `E`: both sides of each equation have the same value,
whatever the values of its variables. -/
def Satisfies (I : FunctionSymbolName → List A → A) (E : List Equation) : Prop :=
  ∀ e ∈ E, ∀ ρ : Nat → A, e.lhs.evalIn I Empty.elim Empty.elim ρ = e.rhs.evalIn I Empty.elim Empty.elim ρ

/-- The value of a message, which has no variables. -/
abbrev Msg.eval (I : FunctionSymbolName → List A → A) (fr : FreshValue → A) (pu : PublicConstant → A)
    (m : Msg FreshValue PublicConstant) : A :=
  Term.evalIn I fr pu Empty.elim m

/-- **Soundness of equality modulo E.** Messages that are equal modulo E have the same value
in every algebra that satisfies E. -/
theorem EqE.eval_eq {E : List Equation} {I : FunctionSymbolName → List A → A} (hI : Satisfies I E)
    (fr : FreshValue → A) (pu : PublicConstant → A) {a b : Msg FreshValue PublicConstant} (h : EqE E a b) :
    a.eval I fr pu = b.eval I fr pu := by
  induction h with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | cong f pre post _ ih =>
    simp only [Msg.eval, Term.eval_app, List.map_append, List.map_cons] at ih ⊢; rw [ih]
  | inst he θ =>
    have e1 : (fun n : Empty => (Empty.elim n : Msg FreshValue PublicConstant).eval I fr pu) = Empty.elim :=
      funext fun n => n.elim
    have := hI _ he (fun n => (θ n).eval I fr pu)
    simp only [Msg.eval] at e1 ⊢
    simp only [EquationTerm.inst, Term.eval_subst]
    rw [e1]; exact this

/-- A function on messages that is defined through their value in an algebra that satisfies E
is a function on messages modulo E. -/
def MsgE.eval {E : List Equation} (I : FunctionSymbolName → List A → A) (hI : Satisfies I E)
    (fr : FreshValue → A) (pu : PublicConstant → A) (m : MsgE FreshValue PublicConstant E) : A :=
  Quotient.liftOn m (Msg.eval I fr pu) (fun _ _ h => EqE.eval_eq hI fr pu h)

@[simp] theorem MsgE.eval_cls {E : List Equation} (I : FunctionSymbolName → List A → A) (hI : Satisfies I E)
    (fr : FreshValue → A) (pu : PublicConstant → A) (m : Msg FreshValue PublicConstant) :
    MsgE.eval I hI fr pu (Msg.cls E m) = m.eval I fr pu := rfl

end Tamarin.Semantics
