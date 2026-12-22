/-
  Outputs checked after the conclusions are stored (design document §14 item 33, D218).

  A rule step (`Rule.step`) logs its event, stores its conclusions, and only then sends its
  outputs. `RuleInvP` checks the outputs right after the event, so a label cannot name a fact that
  the step itself stores. `RuleInvS` checks them where `Rule.step` sends them: once the conclusions
  are stored (`Stored`). With it, the label of an output may name the state fact of its session,
  when no action records what the label needs, e.g. the peer `B` of Scott's `Init_1`, which sends
  `X = em(hp(A), hp(B))^(msk*~ex)` and records `B` only in its state fact `Init(~ex, A, B, X)`.

  Additive: `RuleInvP.toS` embeds the other obligations.

  A protocol proof discharges `RuleInvS r L` for each rule `r` of the theory;
  `reachable_invariantS` then gives the invariant on every reachable trace. It follows from the
  general form's theorem (`RuleInvS.toG`, `reachable_invariantG`); the table at the top of
  `TraceInv.lean` lists the forms of the obligation.
-/
import TamarinDyLean.ProtocolProofs.TraceInvP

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

/-- `RuleInvP`, where the obligation of the outputs may also assume that the step's conclusions are
    stored (D218): `Rule.step` sends its outputs after it stored its conclusions. -/
structure RuleInvS (r : Rule F A) (L : r.Vars → Nat → (Bytes → Label) × (Bytes → Usage)) : Prop where
  step : ∀ (σ : r.Vars) (hs : List Nat) (fr : Vector Bytes r.nFresh) (tr : ProofTrace),
    r.wf σ → tr.Invariant →
    (∀ i (hi : i < r.nFresh),
      fr[i].Invariant tr ∧ fr[i].label tr = (L σ i).1 fr[i] ∧ fr[i].HasUsage ((L σ i).2 fr[i]) tr) →
    (∀ i (hi : i < r.nFresh), isFresh fr[i] = true ∧ fr[i] = freshAt (tr.length - r.nFresh + i)) →
    hs.length = (r.prems σ fr).length →
    (∀ p ∈ r.prems σ fr, PersistentGlobalState.GlobalStateInv.Invariant p.fact tr) →
    (∀ q ∈ (r.prems σ fr).zip hs, (tr.erase.at? q.2 : Option (StE F)) = some ⟨q.1.fact⟩) →
    ProtocolEvent.EventInv.Invariant tr (mkInstance r.name (r.actions σ fr) (r.prems σ fr) hs) ∧
    ∀ tr', tr ≤ tr' → tr'.Invariant →
      tr'.erase.EventLoggedAt (mkInstance r.name (r.actions σ fr) (r.prems σ fr) hs) tr.length →
      (∀ c ∈ r.concs σ fr, FactInv.inv c tr') ∧
      ∀ tr'', tr' ≤ tr'' → tr''.Invariant → (∀ c ∈ r.concs σ fr, Stored tr''.erase c) →
        ∀ m ∈ r.outs σ fr, m.Publishable tr''

/-- An obligation that checks the outputs right after the event is one that checks them later. -/
theorem RuleInvP.toS {r : Rule F A} {L : r.Vars → Nat → (Bytes → Label) × (Bytes → Usage)} (h : RuleInvP r L) :
    RuleInvS r L :=
  ⟨fun σ hs fr tr hwf hinv hfr hpos hlen hps hst =>
    let ⟨h1, h2⟩ := h.step σ hs fr tr hwf hinv hfr hpos hlen hps hst
    ⟨h1, fun tr' hle hi hlog =>
      let ⟨hc, ho⟩ := h2 tr' hle hi hlog
      ⟨hc, fun tr'' hle' _ _ m hm => Bytes.Publishable.mono_fast m tr' tr'' hle' (ho m hm)⟩⟩⟩

theorem RuleInvF.toS {r : Rule F A} {L : r.Vars → Nat → (Bytes → Label) × Usage} (h : RuleInvF r L) :
    RuleInvS r (fun σ i => ((L σ i).1, fun _ => (L σ i).2)) :=
  h.toP.toS

theorem RuleInv.toS {r : Rule F A} {L : r.Vars → Nat → (Bytes → Label) × Usage} (h : RuleInv r L) :
    RuleInvS r (fun σ i => ((L σ i).1, fun _ => (L σ i).2)) :=
  h.toP.toS

/-- An obligation with the stored conclusions is one in the general form. -/
theorem RuleInvS.toG {P : ExecTrace → Prop} {r : Rule F A} {L : r.Vars → Nat → (Bytes → Label) × (Bytes → Usage)}
    (h : RuleInvS r L) : RuleInvG P r L :=
  ⟨fun σ hs fr tr hwf hinv hfr hpos hlen hps hst _ =>
    let ⟨h1, h2⟩ := h.step σ hs fr tr hwf hinv hfr hpos hlen hps hst
    ⟨h1, fun tr' hle hi hlog _ =>
      (h2 tr' hle hi hlog).imp_right fun ho tr'' hle' hi' hsc _ => ho tr'' hle' hi' hsc⟩⟩

variable [Bytes.AttackerKnows.Def] [Trace.BaseAttackerKnows.Def]
variable [Bytes.publishable_of_attackerKnows.Proof] [Trace.publishable_of_baseAttackerKnows.Proof]

/-- **Every reachable trace has a proof trace with the invariant**, for a theory whose rules
    satisfy their obligations with the stored conclusions (`RuleInvS`). -/
theorem reachable_invariantS (rules : List (Rule F A))
    (hr : ∀ r ∈ rules, ∃ L : r.Vars → Nat → (Bytes → Label) × (Bytes → Usage), RuleInvS r L)
    (tr : ExecTrace) (h : tr.Reachable (theoryTransition rules)) :
    ∃ trP : ProofTrace, trP.erase = tr ∧ trP.Invariant :=
  reachable_invariantG rules (fun r hr' => let ⟨_, h⟩ := hr r hr'; ⟨_, h.toG⟩) tr h

end Steps

end Tamarin
