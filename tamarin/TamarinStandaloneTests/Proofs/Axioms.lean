import TamarinStandaloneTests.Proofs.Token
import TamarinStandaloneTests.Proofs.KeyCheck
import TamarinStandaloneTests.Proofs.Secrecy

/-! The worked proofs use Lean's three standard axioms and nothing else, and the statement of
each is the lemma that the `theory` command emitted. -/

open Tamarin.Semantics ProofExamples

example : Token.UseOnce = Holds FV PV Token.deep Token.UseOnce.deep := rfl
example : KeyCheck.OneKey = Holds FV PV KeyCheck.deep KeyCheck.OneKey.deep := rfl
example : KeyCheck.AcceptOnlyKeys = Holds FV PV KeyCheck.deep KeyCheck.AcceptOnlyKeys.deep := rfl
example : Secrecy.KeySecret = Holds FV PV Secrecy.deep Secrecy.KeySecret.deep := rfl

/-- info: 'ProofExamples.Token.useOnce' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Token.useOnce

/-- info: 'ProofExamples.KeyCheck.oneKey' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KeyCheck.oneKey

/-- info: 'ProofExamples.KeyCheck.acceptOnlyKeys' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KeyCheck.acceptOnlyKeys

/-- info: 'ProofExamples.Secrecy.keySecret' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Secrecy.keySecret

/-! ## A note on `Trace.at`

`Trace.at tr 0` is the first entry of the trace, as `Trace.at tr 1` is, since `0 - 1 = 0` on
`Nat`. The atom `f @ #i` is not affected: `Trace.actionOccursAt` asks for `idx tr k`, which
excludes 0, and `actionOccursAt_traceOf` has the timepoint `k + 1` of the step `seq[k]`. A
statement that uses `Trace.at` without `idx` would be: -/

example (tr : Trace FV PV Token.E) : tr.at 0 = tr.at 1 := rfl
