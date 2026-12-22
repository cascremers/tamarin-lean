import Tamarin.Fragment
import TamarinStandaloneTests.SemanticsDSLStandalone
import TamarinStandaloneTests.EquationScope

/-! Opt in to DyLean eligibility diagnostics on trace data, with no dependency on DyLean. -/

-- A failure of the confluence checker is separate from the structural conditions.
open Standalone
#guard NonConfluentEqs.deep.fragmentReport.1.isEmpty
#guard !Tamarin.equationsCheckC NonConfluentEqs.sig.rules
#guard (NonConfluentEqs.deep.fragmentSummary 1 []).startsWith "out: confluence"
#guard !DestructorOverReducible.deep.fragmentReport.1.isEmpty
#guard !GroundChain.deep.fragmentReport.1.isEmpty
#guard !WithBuiltinEquations.deep.fragmentReport.1.isEmpty
#guard !NoFiniteRefinement.deep.fragmentReport.1.isEmpty
#guard !CustomAC.deep.fragmentReport.1.isEmpty
#guard !UnguardedRestriction.deep.fragmentReport.1.isEmpty
#guard !SpecialFacts.deep.fragmentReport.1.isEmpty
#guard !OpenFormulas.deep.fragmentReport.1.isEmpty
#guard MultInFormula.deep.fragmentReport.2 == [("UsesMult", "reducible function symbol")]

-- These declarations need neither a special rule for the attacker nor a
-- different encoding of natural numbers in the model.
#guard NestedDestructors.deep.fragmentReport.1.isEmpty
#guard NatSpellings.deep.fragmentReport.1.isEmpty
#guard OpenFormulas.deep.fragmentReport.2 ==
    [("Reflexive", "free variables"), ("FreeAction", "free variables")]
#guard UnguardedLemma.deep.fragmentReport == ([], [("Unguarded", "not guarded")])
