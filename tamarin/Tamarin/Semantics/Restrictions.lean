import Tamarin.Semantics.FormulaSemantics
import Tamarin.Semantics.MessageDeduction

/-! # Restrictions, and when a lemma holds

The Tamarin book describes restrictions in the chapter “Specifying Trace
Properties in Tamarin”, §“Restrictions”.

The trace properties are evaluated over the set of traces after applying the
restrictions. This is encoded as the set of admissible traces, which is the set
of traces of the rules that satisfy every restriction. An all-traces lemma holds
if its formula holds for all admissible traces, and an exists-trace lemma holds
if its formula holds for some admissible trace.

The restrictions embedded in rules (§“Embedded restrictions”) are expanded by
the DSL into an action of the rule and a restriction of the theory, as Tamarin
does.
-/

namespace Tamarin.Semantics

variable {FreshValue PublicConstant : Type} [PubConst PublicConstant]

/-- The transition relation adds the built-in Fresh rule separately (§“Transitions”). -/
def Theory.protocolAndDeductionRules (T : Theory) : List Rule := T.rules ++ messageDeductionRules T.sig

/-- The trace satisfies every restriction of the theory. -/
def Theory.Admits (T : Theory) (tr : Trace FreshValue PublicConstant T.sig.equations) : Prop :=
  ∀ ρ ∈ T.restrictions, Models T.sig tr ρ

/-- The traces that a lemma of the theory speaks about: the traces of the theory’s rules, the
adversary’s rules and the Fresh rule that satisfy every restriction. -/
def Theory.IsAdmissibleTrace (T : Theory) (tr : Trace FreshValue PublicConstant T.sig.equations) : Prop :=
  IsTrace T.sig T.protocolAndDeductionRules tr ∧ T.Admits tr

variable (FreshValue PublicConstant) in
/-- `Holds FreshValue PublicConstant T L`: the lemma `L` holds of the theory `T`. Both lemma
quantifiers range only over executable traces satisfying every restriction.

`Holds` takes the fresh values and the public constants as type parameters, and it means what
Tamarin means only under two assumptions on them, which are not hypotheses of the definition.

* Both types are infinite, as the book’s sets of fresh values and public constants (§“Terms”).
  A rule instance and a valuation give every variable a value of its sort
  (`GSubst.RespectsSorts`). If `FreshValue` is empty there is no such assignment: no rule has a
  ground instance, the empty trace is the only trace, and `Models` holds of every formula, so
  every lemma holds, whether all-traces or exists-trace. If `FreshValue` has `n` elements, an
  execution generates at most `n` fresh values by condition (E3), and the traces that need more
  are missing. A finite type `PublicConstant` likewise leaves out the traces and the valuations
  that need more public constants.
* `PubConst.const` is injective. Tamarin takes `'a'` and `'b'` to be different constants. If
  `const` gives them the same value, `'a' = 'b'` holds in every formula and in every rule
  instance.

The `theory` command states its lemmas with `FV = Nat` for the fresh values and
`PV = ByteArray` for the public constants, where `'c'` denotes the UTF-8 encoding of `c`
(`Tamarin/DSL/Values.lean`). Both types are infinite and the encoding is injective, so this
instantiation satisfies both assumptions.

`Holds` also relies on the requirement on the built-in facts `K`, `Fr`, `In` and `Out` that
`FactsAndRules.lean` states, and it is defined whether or not the formula is guarded
(`Guardedness.lean`). -/
def Holds (T : Theory) (L : Lemma) : Prop :=
  match L.traceQuantifier with
  | .allTraces =>
    ∀ tr : Trace FreshValue PublicConstant T.sig.equations, T.IsAdmissibleTrace tr → Models T.sig tr L.formula
  | .existsTrace =>
    ∃ tr : Trace FreshValue PublicConstant T.sig.equations, T.IsAdmissibleTrace tr ∧ Models T.sig tr L.formula

end Tamarin.Semantics
