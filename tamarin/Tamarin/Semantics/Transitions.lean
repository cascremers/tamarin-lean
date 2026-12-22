import Tamarin.Semantics.FactsAndRules
import Tamarin.Semantics.Substitutions
import Tamarin.Semantics.TermEquality
import Tamarin.Semantics.Multiset

/-! # Transitions

The Tamarin book defines rules in “Foundations of Protocol Modeling in Tamarin”,
§“The semantics of Tamarin's rules”. This file follows its first part,
§“Transitions”; `ExecutionsAndTraces.lean` follows the second.

We introduce ground facts and the ground instances of rules (`IsGroundInstance`), states,
the linear and persistent facts of a multiset (`lfacts`, `pfacts`), and the
labeled transition relation `steps(R)` (`Steps`).
-/

namespace Tamarin.Semantics

variable {FreshValue PublicConstant : Type} [PubConst PublicConstant]

/-! ## Ground facts and ground rule instances
-/

/-- A ground fact: a fact whose arguments are messages modulo E. States and traces consist of
ground facts. -/
abbrev GFact (FreshValue PublicConstant : Type) (E : List Equation) := Fact (MsgE FreshValue PublicConstant E)

/-- The book’s `faθ` for a fact of a rule or a formula: each argument is instantiated and
taken modulo E. -/
def Fact.inst (E : List Equation) (θ : GSubst FreshValue PublicConstant) (fa : Fact TheoryTerm) : GFact FreshValue PublicConstant E :=
  { name := fa.name, persistent := fa.persistent, args := fa.args.map (fun t => (t.inst θ).cls E) }

/-- A ground rule instance `[ l ]--[ a ]->[ r ]`, the label of a transition. It keeps the
three lists of ground facts and not the name of the rule, so that instances of different rules
with the same facts are the same label. -/
structure GroundRuleInstance (FreshValue PublicConstant : Type) (E : List Equation) where
  /-- The premises `l`. -/
  premises : List (GFact FreshValue PublicConstant E)
  /-- The actions `a`, which become an entry of the trace. -/
  actions : List (GFact FreshValue PublicConstant E)
  /-- The conclusions `r`. -/
  conclusions : List (GFact FreshValue PublicConstant E)

/-- The instance of a rule under a substitution: every fact of the rule is instantiated. -/
def Rule.inst (E : List Equation) (θ : GSubst FreshValue PublicConstant) (ru : Rule) : GroundRuleInstance FreshValue PublicConstant E :=
  { premises := ru.premises.map (Fact.inst E θ), actions := ru.actions.map (Fact.inst E θ),
    conclusions := ru.conclusions.map (Fact.inst E θ) }

/-- In the book’s `ginst(R)`, each variable ranges over the ground messages of
  its sort. -/
def IsGroundInstance {E : List Equation} (sig : Signature) (R : List Rule) (g : GroundRuleInstance FreshValue PublicConstant E) : Prop :=
  ∃ ru ∈ R, ∃ θ : GSubst FreshValue PublicConstant, θ.RespectsSorts sig ∧ g = ru.inst E θ

/-! ## States and the transition relation

We define steps(R):

`(S, [l]--[a]->[r], S')` of `steps(R)` takes the state `S` to the state `S'`, if

1. `[l]--[a]->[r]` is a ground instance of a rule in R or of the Fresh rule,
2. `S'` is the result of removing the linear facts in `l` from `S`, and adding the facts in `r`,
3. the multiset of linear facts in `l` occurs in `S`, and
4. the set of persistent facts in `l` occurs in `S`.
-/

/-- A state of the transition system: a multiset of ground facts. -/
abbrev State (FreshValue PublicConstant : Type) (E : List Equation) := Multiset (GFact FreshValue PublicConstant E)

variable {E : List Equation}

/-- lfacts multiset -/
noncomputable def lfacts (l : List (GFact FreshValue PublicConstant E)) : State FreshValue PublicConstant E :=
  Multiset.ofList (l.filter (fun f => !f.persistent))

/-- pfacts multiset (converted into pfacts set inside Steps) -/
noncomputable def pfacts (l : List (GFact FreshValue PublicConstant E)) : State FreshValue PublicConstant E :=
  Multiset.ofList (l.filter (fun f => f.persistent))

def Steps (sig : Signature) (R : List Rule) (S : State FreshValue PublicConstant E) (g : GroundRuleInstance FreshValue PublicConstant E)
    (S' : State FreshValue PublicConstant E) : Prop :=
  IsGroundInstance sig (R ++ [freshRule]) g ∧
  S' = (S.diff (lfacts g.premises)).union (Multiset.ofList g.conclusions) ∧
  (lfacts g.premises).Sub S ∧
  (∀ f, (pfacts g.premises).toSet f → S.toSet f)

end Tamarin.Semantics
