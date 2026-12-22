/-
  The proof setup of Bob DyLean's methodology (`TamarinDyLean/ProtocolProofs/ProofSetup.lean`) for a theory with user
  multisets (design document §14 item 38, D205): the same commands with `KnownEqsAC` and
  `App.attackerPublishableAC` (`TamarinDyLean/ProtocolProofs/ACLabels.lean`) in place of `KnownEqs`, which excludes
  user-defined AC symbols.

    #tamarin_proof_trace_invariant_ac   -- the trace invariant, `sig_knownAC : KnownEqsAC sig`
    #tamarin_proof_attacker_bp_ac       -- the attacker-knowledge theorem (given DHDrop, BPDrop)
    #tamarin_proof_attacker_ac          -- … with the default points (BPDrop)
    #tamarin_proof_invariant_ac         -- all of the above, with the default public powers
    #tamarin_proof_kit_ac               -- `#tamarin_proof_kit`, its tuple lemmas without `KnownEqs`
-/
import TamarinDyLean.ProtocolProofs.ProofSetup
import TamarinDyLean.ProtocolProofs.ACLabels

namespace Tamarin

open Lean Elab Command

set_option hygiene false in
/-- `sig_knownAC : KnownEqsAC sig`, by `decide`. -/
def sigKnownAC : CommandElabM (TSyntax `command) :=
  `(command|
    /-- The theory's equations are known to the label theory, and its AC symbols are user multisets
        (design document §14 item 38). -/
    theorem sig_knownAC : Tamarin.KnownEqsAC sig :=
      ⟨Tamarin.KnownEqs.of_check (by decide) (fun _ => rfl) (by decide), by decide⟩)

set_option hygiene false in
/-- `#tamarin_proof_trace_invariant` for a theory with user multisets: the trace invariant, and
    `sig_knownAC : KnownEqsAC sig` by `decide`. -/
elab "#tamarin_proof_trace_invariant_ac" : command => do proofTraceInvariant (← sigKnownAC)

set_option hygiene false in
/-- `#tamarin_proof_attacker_bp` for a theory with user multisets. -/
elab "#tamarin_proof_attacker_bp_ac" : command => do
  proofAttackerBP (← `(Tamarin.App.attackerPublishableAC sig_knownAC))

set_option hygiene false in
/-- `#tamarin_proof_attacker` for a theory with user multisets. -/
elab "#tamarin_proof_attacker_ac" : command => do
  proofAttacker (← `(Tamarin.App.attackerPublishableAC sig_knownAC))

set_option hygiene false in
/-- `#tamarin_proof_invariant` for a theory with user multisets. -/
elab "#tamarin_proof_invariant_ac" : command => do
  proofInvariant (← sigKnownAC) (← `(Tamarin.App.attackerPublishableAC sig_knownAC))

set_option hygiene false in
/-- `#tamarin_proof_kit` for a theory with user multisets: the same lemmas (`proofKit`) and
    `pair_free`, its tuple lemmas from `pair` being a free symbol and `KnownEqsAC`. -/
elab "#tamarin_proof_kit_ac" : command => do
  proofKit {
    cons := ← `(Tamarin.tuple_cons_of_free pair_free)
    inj := ← `(Tamarin.tuple_inj_of_free pair_free)
    pub := ← `(Tamarin.tuple_publishableAC sig_knownAC rfl) }

end Tamarin
