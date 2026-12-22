/-
  Usages of fresh values that depend on the value (design document §16).

  `RuleInv` and `RuleInvF` give a rule's fresh values labels that may depend on the value
  (`Bytes → Label`) but usages that do not. A protocol whose keys are fresh values used
  under their own names (an encryption predicate that names the key in its usage, e.g.
  `keyUsage k` for `!Key(k)`) needs the usage of the fresh `k` to be `keyUsage k`.
  `RuleInvU` allows this: its usages are functions of the value too (`Bytes → Usage`).
  The value is known before it is generated: the fresh value generated at length `t` is
  `freshAt t` (D62), so DyLean's `genRand` receives the usage of that value
  (`genFreshU_triple`, `TraceInv.lean`). `RuleInvF.toU` embeds the obligations with fixed usages.

  A protocol proof discharges `RuleInvU r L` for each rule `r` of the theory;
  `reachable_invariantU` then gives the invariant on every reachable trace. It follows from the
  general form's theorem (`RuleInvU.toG`, `reachable_invariantG`); the table at the top of
  `TraceInv.lean` lists the forms of the obligation.
-/
import TamarinDyLean.ProtocolProofs.TraceInv

set_option linter.unusedSectionVars false

namespace Tamarin

open DY

section Steps

variable [Bytes.Def] [Bytes.Has Random.BytesPart.Functor]
variable {F A : Type} [DecidableEq F]
variable [ExecTrace.Def]
variable [ExecTrace.Has Network.TracePart.Exec] [ExecTrace.Has Random.TracePart.Exec]
variable [ExecTrace.Has (PersistentGlobalState.State.TracePart.Exec (LFact F))]
variable [ExecTrace.Has (ProtocolEvent.TracePart.Exec (RuleInstance A))]
variable [ProofTrace.Def] [Bytes.Invariants.Def] [Bytes.Invariants.Lawful] [Trace.Invariant.Def]
variable [FactInv F] [ActInv A]
variable [ProofTrace.Has Network.TracePart.Proof] [Trace.Invariant.Has Network.TracePart.Proof]
variable [ProofTrace.Has Random.TracePart.Proof] [Trace.Invariant.Has Random.TracePart.Proof]
variable [ProofTrace.Has (PersistentGlobalState.State.TracePart.Proof (LFact F))]
variable [Trace.Invariant.Has (PersistentGlobalState.State.TracePart.Proof (LFact F))]
variable [ProofTrace.Has (ProtocolEvent.TracePart.Proof (RuleInstance A))]
variable [Trace.Invariant.Has (ProtocolEvent.TracePart.Proof (RuleInstance A))]
variable [Bytes.Invariants.Has Random.BytesPart.invariants]

/-- `RuleInvF`, with usages of the fresh values that depend on the value. -/
structure RuleInvU (r : Rule F A) (L : r.Vars → Nat → (Bytes → Label) × (Bytes → Usage)) : Prop where
  step : ∀ (σ : r.Vars) (hs : List Nat) (fr : Vector Bytes r.nFresh) (tr : ProofTrace),
    r.wf σ → tr.Invariant →
    (∀ i (hi : i < r.nFresh),
      fr[i].Invariant tr ∧ fr[i].label tr = (L σ i).1 fr[i] ∧ fr[i].HasUsage ((L σ i).2 fr[i]) tr) →
    (∀ i (hi : i < r.nFresh), isFresh fr[i] = true ∧ fr[i] = freshAt (tr.length - r.nFresh + i)) →
    hs.length = (r.prems σ fr).length →
    (∀ p ∈ r.prems σ fr, PersistentGlobalState.GlobalStateInv.Invariant p.fact tr) →
    ProtocolEvent.EventInv.Invariant tr (mkInstance r.name (r.actions σ fr) (r.prems σ fr) hs) ∧
    ∀ tr', tr ≤ tr' → tr'.Invariant →
      tr'.erase.EventLoggedAt (mkInstance r.name (r.actions σ fr) (r.prems σ fr) hs) tr.length →
      (∀ c ∈ r.concs σ fr, FactInv.inv c tr') ∧ (∀ m ∈ r.outs σ fr, m.Publishable tr')

/-- An obligation with fixed usages is one with usages that depend on the value. -/
theorem RuleInvF.toU {r : Rule F A} {L : r.Vars → Nat → (Bytes → Label) × Usage} (h : RuleInvF r L) :
    RuleInvU r (fun σ i => ((L σ i).1, fun _ => (L σ i).2)) :=
  ⟨fun σ hs fr tr hwf hinv hfr hpos hlen hps => h.step σ hs fr tr hwf hinv hfr hpos hlen hps⟩

theorem RuleInv.toU {r : Rule F A} {L : r.Vars → Nat → (Bytes → Label) × Usage} (h : RuleInv r L) :
    RuleInvU r (fun σ i => ((L σ i).1, fun _ => (L σ i).2)) :=
  h.toF.toU

/-- An obligation with usages that depend on the value is one in the general form. -/
theorem RuleInvU.toG {P : ExecTrace → Prop} {r : Rule F A} {L : r.Vars → Nat → (Bytes → Label) × (Bytes → Usage)}
    (h : RuleInvU r L) : RuleInvG P r L :=
  ⟨fun σ hs fr tr hwf hinv hfr hpos hlen hps _ _ =>
    let ⟨h1, h2⟩ := h.step σ hs fr tr hwf hinv hfr hpos hlen hps
    ⟨h1, fun tr' hle hi hlog _ => (h2 tr' hle hi hlog).imp_right RuleInvG.outs_later⟩⟩

variable [Bytes.AttackerKnows.Def] [Trace.BaseAttackerKnows.Def]
variable [Bytes.publishable_of_attackerKnows.Proof] [Trace.publishable_of_baseAttackerKnows.Proof]

/-- **Every reachable trace has a proof trace with the invariant**, for a theory whose rules
    satisfy their obligations with usages that depend on the value (`RuleInvU`). -/
theorem reachable_invariantU (rules : List (Rule F A))
    (hr : ∀ r ∈ rules, ∃ L : r.Vars → Nat → (Bytes → Label) × (Bytes → Usage), RuleInvU r L)
    (tr : ExecTrace) (h : tr.Reachable (theoryTransition rules)) :
    ∃ trP : ProofTrace, trP.erase = tr ∧ trP.Invariant :=
  reachable_invariantG rules (fun r hr' => let ⟨_, h⟩ := hr r hr'; ⟨_, h.toG⟩) tr h

end Steps

end Tamarin
