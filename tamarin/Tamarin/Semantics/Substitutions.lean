import Tamarin.Semantics.Terms
import Tamarin.Semantics.Signature

/-! # Substitutions

The Tamarin book defines substitutions in the chapter “Foundations of Protocol
Modeling in Tamarin”, §“Substitutions”: Substitutions are functions from
variables to terms that are homomorphically extended to functions on terms,
written as tσ to denote applying the substitution σ to the term t.

We define the homomorphic extension once, for all the kinds of terms. The
semantics applies substitutions whose values are messages.
-/

namespace Tamarin.Semantics

/-! ## Homomorphic extension

`t.subst fr pu σ` replaces each variable `x` of the term `t` by the term `σ x`,
and keeps the function symbols: it is `tσ`. It also replaces each fresh value
`n` by `fr n` and each public constant `p` by `pu p`, so that the result may be
a different kind of term. We define it on a term and on a list of terms
together, so that Lean’s kernel can compute it.
-/

section HomomorphicExtension

variable {FreshValue PublicConstant Variable FreshValue' PublicConstant' Variable' : Type}

mutual
/-- Replace the fresh values, public constants and variables of a term by terms. -/
def Term.subst (fr : FreshValue → Term FreshValue' PublicConstant' Variable')
    (pu : PublicConstant → Term FreshValue' PublicConstant' Variable')
    (σ : Variable → Term FreshValue' PublicConstant' Variable') :
    Term FreshValue PublicConstant Variable → Term FreshValue' PublicConstant' Variable'
  | .fresh n => fr n
  | .pub p => pu p
  | .var x => σ x
  | .app f args => .app f (Term.substList fr pu σ args)
/-- `Term.subst` on each term of a list. -/
def Term.substList (fr : FreshValue → Term FreshValue' PublicConstant' Variable')
    (pu : PublicConstant → Term FreshValue' PublicConstant' Variable')
    (σ : Variable → Term FreshValue' PublicConstant' Variable') :
    List (Term FreshValue PublicConstant Variable) → List (Term FreshValue' PublicConstant' Variable')
  | [] => []
  | t :: ts => Term.subst fr pu σ t :: Term.substList fr pu σ ts
end

end HomomorphicExtension

variable {FreshValue PublicConstant : Type}

/-! ## The messages of each sort

`InDomain sig s m` states that the message `m` belongs to the sort `s`;
§“Semantics of trace formulas” calls this set the domain of `s`.
-/

/-- Ground instances use only terms over the signature (§“Transitions”).
  Ordinary symbols must have their declared arity. The natural-number built-in
  supplies `%1` and `%+` separately, with addition defined only on numbers. -/
inductive Msg.Built (sig : Signature) : Msg FreshValue PublicConstant → Prop
  | fresh (n : FreshValue) : Msg.Built sig (.fresh n)
  | pub (p : PublicConstant) : Msg.Built sig (.pub p)
  | app (f : FunctionSymbolName) (args : List (Msg FreshValue PublicConstant)) : sig.hasSym f args.length = true →
      (∀ a ∈ args, Msg.Built sig a) → Msg.Built sig (.app f args)
  | nat (t : Msg FreshValue PublicConstant) : sig.nat = true → t.IsNat → Msg.Built sig t

/-- Rule substitutions and trace-formula quantifiers use the same domain for each sort. The
domain of *nat* is the set of numbers whether or not the signature has the built-in; a number
is a message over the signature only with the built-in (`InDomain.built`, in `Lemmas.lean`). -/
def InDomain (sig : Signature) : MSort → Msg FreshValue PublicConstant → Prop
  | .msg, t => t.Built sig
  | .fresh, t => ∃ n, t = .fresh n
  | .pub, t => ∃ p, t = .pub p
  | .nat, t => t.IsNat

/-! ## Applying a substitution -/

/-- A substitution that maps every variable to a message. -/
abbrev GSubst (FreshValue PublicConstant : Type) := Var → Msg FreshValue PublicConstant

/-- The substitution maps each variable to a message of the variable’s sort. -/
def GSubst.RespectsSorts (θ : GSubst FreshValue PublicConstant) (sig : Signature) : Prop :=
  ∀ x : Var, InDomain sig x.sort (θ x)

variable [PubConst PublicConstant]

/-- `t.inst θ` is the book’s `tθ`. A quoted constant `'c'` becomes the public constant that it
denotes. -/
def Term.inst (θ : GSubst FreshValue PublicConstant) (t : TheoryTerm) : Msg FreshValue PublicConstant :=
  t.subst Empty.elim (fun s => .pub (PubConst.const s)) θ

end Tamarin.Semantics
