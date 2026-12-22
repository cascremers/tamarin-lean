/- Reproduction of the named DyLean interface used by the signed proof and replay fixtures. -/
-- What a translated theory means
import TamarinDyLean.Semantics.Term
import TamarinDyLean.Semantics.Naturals
import TamarinDyLean.Semantics.Variants
import TamarinDyLean.Semantics.Model
-- The `theory` command
import TamarinDyLean.DSL.Notation
import TamarinDyLean.DSL.ProofSupport
import Tamarin.DSL.TheoryCommand
import TamarinDyLean.DSL.DataLink
import TamarinDyLean.DSL.StringLits
-- The semantics (the correspondence proof has its own root)
import Tamarin.Semantics
-- The normaliser decides the equational theory
import TamarinDyLean.Equations.TermLemmas
import TamarinDyLean.Equations.GroundTerm
import TamarinDyLean.Equations.Normalise
-- Tamarin's traces replayed
import TamarinDyLean.Replay.Checks
import TamarinDyLean.Replay.Eval
-- Facts about the model's traces
import TamarinDyLean.Traces.Events
import TamarinDyLean.Traces.Bridges
import TamarinDyLean.Traces.Runs
import TamarinDyLean.Traces.L2
import TamarinDyLean.Traces.Origin
import TamarinDyLean.Traces.Knows
-- Diff mode
import TamarinDyLean.Diff.System
import TamarinDyLean.Diff.Entries
import TamarinDyLean.Diff.Refute
-- Support for proofs of protocol lemmas
import TamarinDyLean.ProtocolProofs.Secrecy
import TamarinDyLean.ProtocolProofs.SumNormal
import TamarinDyLean.ProtocolProofs.Multiset
import TamarinDyLean.ProtocolProofs.Labels
import TamarinDyLean.ProtocolProofs.TraceInv
import TamarinDyLean.ProtocolProofs.TraceInvU
import TamarinDyLean.ProtocolProofs.TraceInvP
import TamarinDyLean.ProtocolProofs.ProofSetup
import TamarinDyLean.ProtocolProofs.DHNormal
import TamarinDyLean.ProtocolProofs.BPLabels
import TamarinDyLean.ProtocolProofs.XorNormal

open Lean Elab Command in
elab "#tamarin_proof_fixture" : command => do
  elabCommand (← `(open Tamarin.DSL))
  modifyEnv fun env => Tamarin.Elab.fixtureEmitter.setState env (some Tamarin.Elab.emitProofFixture)

/- Archived proofs use these spellings to unfold the executable equation operations. -/
namespace Tamarin.Semantics

-- Resolve the old spelling to the structure itself so field notation also uses Equation.
run_cmd Lean.modifyEnv fun env => Lean.addAlias env `Tamarin.Semantics.RRule ``Equation

namespace RRule
export Equation (mk lhs rhs grewrite? rewrite? isTest userRoles root? root?_of_rewrite overlapFree joinableK)
end RRule

end Tamarin.Semantics
