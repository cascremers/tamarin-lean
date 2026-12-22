/-
  Where a rule's premises are stored (design document §16, D81).

  `RuleInvU` gives a rule's obligation the invariants of its premises. `RuleInvP` also gives the
  handles where they are stored: the entry of the trace at each premise's handle is that premise's
  fact. With it, a label or an invariant can name a stored fact that a step read, e.g. the message
  of a secure channel that a compromise step consumed, when no event names it. DyLean's triple for
  `getGlobalState` states only the invariant of the value read; `getGlobalState_at`
  (`TraceInv.lean`) unfolds `getEntry` for the entry itself (§17: a suggestion for Bob DyLean).

  A protocol proof discharges `RuleInvP r L` for each rule `r` of the theory;
  `reachable_invariantP` then gives the invariant on every reachable trace. It follows from the
  general form's theorem (`RuleInvP.toG`, `reachable_invariantG`); the table at the top of
  `TraceInv.lean` lists the forms of the obligation.

  Linearity is not a property of the transition system but of the traces that the lemmas quantify
  over (`AllTraces`), as the restrictions are; so the trace invariant cannot use it. Lemmas use it
  with the origin lemmas (`TamarinDyLean/Traces/Origin.lean`), e.g. for the uniqueness of a session's
  linear facts (Tamarin's injective facts).
-/
import TamarinDyLean.ProtocolProofs.TraceInvU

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

/-- `RuleInvU`, where the obligation may also assume that each premise's fact is stored at its
    handle (D81). -/
structure RuleInvP (r : Rule F A) (L : r.Vars → Nat → (Bytes → Label) × (Bytes → Usage)) : Prop where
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
      (∀ c ∈ r.concs σ fr, FactInv.inv c tr') ∧ (∀ m ∈ r.outs σ fr, m.Publishable tr')

/-- An obligation that does not read the entries is one that may. -/
theorem RuleInvU.toP {r : Rule F A} {L : r.Vars → Nat → (Bytes → Label) × (Bytes → Usage)} (h : RuleInvU r L) :
    RuleInvP r L :=
  ⟨fun σ hs fr tr hwf hinv hfr hpos hlen hps _ => h.step σ hs fr tr hwf hinv hfr hpos hlen hps⟩

theorem RuleInvF.toP {r : Rule F A} {L : r.Vars → Nat → (Bytes → Label) × Usage} (h : RuleInvF r L) :
    RuleInvP r (fun σ i => ((L σ i).1, fun _ => (L σ i).2)) :=
  h.toU.toP

theorem RuleInv.toP {r : Rule F A} {L : r.Vars → Nat → (Bytes → Label) × Usage} (h : RuleInv r L) :
    RuleInvP r (fun σ i => ((L σ i).1, fun _ => (L σ i).2)) :=
  h.toF.toU.toP

/-- An obligation with the entries is one in the general form. -/
theorem RuleInvP.toG {P : ExecTrace → Prop} {r : Rule F A} {L : r.Vars → Nat → (Bytes → Label) × (Bytes → Usage)}
    (h : RuleInvP r L) : RuleInvG P r L :=
  ⟨fun σ hs fr tr hwf hinv hfr hpos hlen hps hst _ =>
    let ⟨h1, h2⟩ := h.step σ hs fr tr hwf hinv hfr hpos hlen hps hst
    ⟨h1, fun tr' hle hi hlog _ => (h2 tr' hle hi hlog).imp_right RuleInvG.outs_later⟩⟩

variable [Bytes.AttackerKnows.Def] [Trace.BaseAttackerKnows.Def]
variable [Bytes.publishable_of_attackerKnows.Proof] [Trace.publishable_of_baseAttackerKnows.Proof]

/-- **Every reachable trace has a proof trace with the invariant**, for a theory whose rules
    satisfy their obligations with the entries (`RuleInvP`). -/
theorem reachable_invariantP (rules : List (Rule F A))
    (hr : ∀ r ∈ rules, ∃ L : r.Vars → Nat → (Bytes → Label) × (Bytes → Usage), RuleInvP r L)
    (tr : ExecTrace) (h : tr.Reachable (theoryTransition rules)) :
    ∃ trP : ProofTrace, trP.erase = tr ∧ trP.Invariant :=
  reachable_invariantG rules (fun r hr' => let ⟨_, h⟩ := hr r hr'; ⟨_, h.toG⟩) tr h

end Steps

/-! ## Stored entries in labels (D81, D82)

  Labels that read the stored entries (`Stored`, `TraceInv.lean`): a label fixed when a value is
  created can still name values that later steps store (a session's handshake state, say), as
  stored entries persist. -/

section Stored

variable [Bytes.Def] {F : Type} [ExecTrace.Def]
variable [ExecTrace.Has (PersistentGlobalState.State.TracePart.Exec (LFact F))]

/-- **A label read from the stored entries**: corrupt once some stored fact `f` has `p f` and a
    corrupt label `L f`. For example, "a stored handshake state of session `id` has a corrupt
    Diffie-Hellman part". -/
def Label.ofStored (p : F → Prop) (L : F → Label) : Label where
  IsCorrupt tr := ∃ f, Stored tr f ∧ p f ∧ (L f).IsCorrupt tr
  isCorrupt_mono tr1 tr2 hle := fun ⟨f, hs, hp, hc⟩ => ⟨f, hs.later hle, hp, (L f).isCorrupt_mono _ _ hle hc⟩

end Stored

end Tamarin
