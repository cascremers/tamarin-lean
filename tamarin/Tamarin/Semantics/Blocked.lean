import Tamarin.Semantics.Restrictions

/-! A restriction with an internal KU annotation may be redundant. The reader
checks this sufficient condition before emitting the lemma statements. The proof for
traces and their representations is in TamarinDyLean.Cert.Redundant. -/

namespace Tamarin.Semantics
/-- The only actions at an instant are the actions of a single ground rule. -/
def Theory.disjointActions (T : Theory) (a b : String) : Bool :=
  (T.protocolAndDeductionRules ++ [freshRule]).all fun r =>
    !(r.actions.any (·.name == a) && r.actions.any (·.name == b))

/-- Witness that a guard cannot fire. The other restriction must require a
    second, incompatible action at the same time, under the same binders. -/
def Theory.blockedBy (T : Theory) : Formula → Formula → Bool
  | .all x p, .all y q => decide (x = y) && T.blockedBy p q
  | .imp (.action a i) _, .imp (.action c j) (.action b k) =>
    decide (a = c ∧ i = j ∧ i = k) && T.disjointActions a.name b.name
  | _, _ => false

def Formula.bookActions (ρ : Formula) : Bool := ρ.actions.all (·.name != "KU")

def Theory.bookRestrictions (T : Theory) : Theory :=
  { T with restrictions := T.restrictions.filter Formula.bookActions }

/-- Only visibly redundant restrictions may use deduction annotations.
    Each must have a guard excluded by a restriction without annotations. -/
def Theory.redundantKU (T : Theory) : Bool :=
  T.restrictions.all fun ρ =>
    ρ.bookActions || T.bookRestrictions.restrictions.any (T.blockedBy ρ)
end Tamarin.Semantics
