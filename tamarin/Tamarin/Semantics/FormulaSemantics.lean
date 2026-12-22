import Tamarin.Semantics.ExecutionsAndTraces
import Tamarin.Semantics.FormulaSyntax
import Tamarin.Semantics.BuiltinEquationalTheories
import Tamarin.Semantics.Subterm

/-! # The semantics of trace formulas

The Tamarin book gives the meaning of trace formulas in the chapter “Specifying
Trace Properties in Tamarin”, §“Semantics of trace formulas”.

We add the clause for `s << t`, which the table in the book's first edition does
not list: it is the subterm relation of `Subterm.lean`, on the normal forms of
`s` and `t`, introduced in the CSF paper.
-/

namespace Tamarin.Semantics

variable {FreshValue PublicConstant : Type} [PubConst PublicConstant]

/-! ## Valuations -/

/-- The book’s valuation θ, “a function from the set of all variables to terms and 𝒬”, in two
parts. `Valuation.RespectsSorts` states that it respects sorts. -/
structure Valuation (FreshValue PublicConstant : Type) where
  /-- The values of the message variables. -/
  msg : GSubst FreshValue PublicConstant
  /-- The values of the timepoint variables, which are rational numbers. -/
  time : TimepointVar → Rat

/-- The valuation gives every message variable a value in the domain of its sort. Timepoint
variables have one sort, so their values need no condition. -/
def Valuation.RespectsSorts (sig : Signature) (θ : Valuation FreshValue PublicConstant) : Prop :=
  GSubst.RespectsSorts θ.msg sig

/-- The book’s `θ[x ↦ u]` for a message variable. -/
def Valuation.updMsg (θ : Valuation FreshValue PublicConstant) (x : Var) (u : Msg FreshValue PublicConstant) : Valuation FreshValue PublicConstant :=
  { θ with msg := fun y => if y = x then u else θ.msg y }

/-- The book’s `θ[i ↦ q]` for a timepoint variable. -/
def Valuation.updTime (θ : Valuation FreshValue PublicConstant) (i : TimepointVar) (q : Rat) : Valuation FreshValue PublicConstant :=
  { θ with time := fun j => if j = i then q else θ.time j }

/-! ## Satisfaction

The first clause of the book’s definition reads: `(tr, θ) ⊨_E fa @ i` “iff θ(i)
∈ idx(tr) and faθ ∈_E tr_θ(i)”.
-/

/-- Timepoints range over the rationals. An action can occur only at a trace position
(§“Semantics of trace formulas”). -/
def Trace.actionOccursAt {E : List Equation} (tr : Trace FreshValue PublicConstant E) (fa : GFact FreshValue PublicConstant E) (q : Rat) : Prop :=
  ∃ k : Nat, q = k ∧ idx tr k ∧ tr.at k fa

/-- Interpret the formula on a trace over the equations of `sig`. -/
def Sat (sig : Signature) (tr : Trace FreshValue PublicConstant sig.equations) : Valuation FreshValue PublicConstant → Formula → Prop
  | θ, .action fa i => tr.actionOccursAt (fa.inst sig.equations θ.msg) (θ.time i)
  | θ, .tless i j => θ.time i < θ.time j
  | θ, .teq i j => θ.time i = θ.time j
  | θ, .eq s t => EqE sig.equations (s.inst θ.msg) (t.inst θ.msg)
  | θ, .subterm s t => Subterm sig (s.inst θ.msg) (t.inst θ.msg)
  | _, .true => True
  | _, .false => False
  | θ, .not g => ¬ Sat sig tr θ g
  | θ, .and g h => Sat sig tr θ g ∧ Sat sig tr θ h
  | θ, .or g h => Sat sig tr θ g ∨ Sat sig tr θ h
  | θ, .imp g h => Sat sig tr θ g → Sat sig tr θ h
  | θ, .iff g h => (Sat sig tr θ g ↔ Sat sig tr θ h)
  | θ, .all (.msg x) g => ∀ u : Msg FreshValue PublicConstant, InDomain sig x.sort u → Sat sig tr (θ.updMsg x u) g
  | θ, .all (.time i) g => ∀ q : Rat, Sat sig tr (θ.updTime i q) g
  | θ, .ex (.msg x) g => ∃ u : Msg FreshValue PublicConstant, InDomain sig x.sort u ∧ Sat sig tr (θ.updMsg x u) g
  | θ, .ex (.time i) g => ∃ q : Rat, Sat sig tr (θ.updTime i q) g

/-- The book’s `tr ⊨_E f` quantifies over all sort-respecting valuations of the
  free variables. -/
def Models (sig : Signature) (tr : Trace FreshValue PublicConstant sig.equations) (f : Formula) : Prop :=
  ∀ θ : Valuation FreshValue PublicConstant, θ.RespectsSorts sig → Sat sig tr θ f

end Tamarin.Semantics
