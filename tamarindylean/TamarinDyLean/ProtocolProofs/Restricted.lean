/-
  Restrictions in the steps of the transition system (design document §14 item 31, §16; decision
  D152), as `L2.lean` does for `Linear`.

  A lemma's statement (`AllTraces`) filters the reachable traces by the restrictions. Bob DyLean's
  trace invariants (§16) hold on every reachable trace, also on the traces that violate a
  restriction, so an invariant cannot use a restriction at the step that the restriction
  constrains. SAPIC's store is the case in point: a `lookup` (`IsIn(k, v)`) may return any `v`, and
  only the restriction `set_in` ties `v` to the last `Insert(k, v)`.

  Many restrictions are *safety* properties: whether a trace violates them is decided when the step
  that logs the constrained action is taken, given the trace so far (`set_in`, `set_notin`,
  `locking`, `predicate_eq`, the restrictions of `if`, …). In Tamarin terms: if a trace satisfies the
  restriction, so does each of its prefixes (`PrefixClosed`).

  * `restricted ts P` is the transition system `ts` whose steps must leave a trace with `P`: one more
    precondition per step.
  * `reachable_restricted_iff` (the bridge): if `P` is prefix-closed (and holds on the empty trace),
    the traces of `restricted ts P` are the traces of `ts` with `P`:

        tr.Reachable (restricted ts P) ↔ tr.Reachable ts ∧ P tr

  * `RuleInvR P` is a rule's obligation (`RuleInvP`) that may assume `P` on the trace once the
    rule's event is logged: for a `lookup`, `set_in` then says that the looked-up value is the value
    of the last `Insert` before the step. `reachable_invariantR` assembles the obligations into an
    invariant of every trace of `restricted (theoryTransition rules) P`, and
    `invariant_of_restricted` gives it on every reachable trace with `P`, which is what a lemma's
    statement provides.

  A protocol proof discharges `RuleInvR P r L` for each rule `r` of the theory, and that `P` is
  prefix-closed (`PrefixClosed`), and applies `invariant_of_restricted`. The triple of a rule step
  is the general form's (`RuleInvR.toG`, `Rule.step_tripleG` in `TraceInv.lean`, whose table lists
  the forms of the obligation).

  `P` can be any prefix-closed property that holds on the traces a lemma quantifies over: a
  conjunction of restrictions, `Linear`, or a property proven separately with the origin lemmas
  (e.g. that a fresh value is inserted once).
-/
import TamarinDyLean.ProtocolProofs.TraceInvP

set_option linter.unusedSectionVars false

namespace Tamarin

open DY

/-! ## The restricted transition system

  `PrefixClosed` is defined in `TraceInv.lean`, with the general form of a rule's obligation. -/

section Bridge

variable [ExecTrace.Def]

/-- **The transition system `ts` restricted to `P`**: each step must leave a trace with `P`. -/
def restricted (ts : TransitionSystem) (P : ExecTrace → Prop) : TransitionSystem where
  Input := ts.Input
  PreCond inp tr := ts.PreCond inp tr ∧ P (((ts.step inp).snd.run tr).snd.val)
  step := ts.step

/-- A trace of `ts` with a prefix-closed `P` is a trace of `restricted ts P`. -/
theorem reachable_restricted {ts : TransitionSystem} {P : ExecTrace → Prop} (hP : PrefixClosed P)
    {tr : ExecTrace} (h : tr.Reachable ts) (hp : P tr) : tr.Reachable (restricted ts P) := by
  induction h with
  | base => exact .base
  | @step tr0 inp hpre _ ih =>
    have hle : tr0 ≤ (((ts.step inp).snd.run tr0).snd.val) := (((ts.step inp).snd.run tr0).snd).property
    exact Trace.Reachable.step (config := restricted ts P) inp ⟨hpre, hp⟩ (ih (hP _ _ hle hp))

/-- **The bridge**: for a prefix-closed `P` that holds on the empty trace, the traces of
    `restricted ts P` are the traces of `ts` with `P`. -/
theorem reachable_restricted_iff (ts : TransitionSystem) (P : ExecTrace → Prop) (hP : PrefixClosed P)
    (h0 : P Trace.empty) (tr : ExecTrace) :
    tr.Reachable (restricted ts P) ↔ tr.Reachable ts ∧ P tr := by
  constructor
  · intro h
    induction h with
    | base => exact ⟨.base, h0⟩
    | @step tr0 inp hpre _ ih => exact ⟨Trace.Reachable.step (config := ts) inp hpre.1 ih.1, hpre.2⟩
  · exact fun ⟨h, hp⟩ => reachable_restricted hP h hp

end Bridge

/-! ## Actions on prefixes -/

section Actions

variable [Bytes.Def] {A : Type} [ExecTrace.Def] [ExecTrace.Has (ProtocolEvent.TracePart.Exec (RuleInstance A))]

/-- An action of a longer trace at an index of a shorter one is an action of the shorter one. -/
theorem actionAt_of_le {tr1 tr2 : ExecTrace} (hle : tr1 ≤ tr2) {i : Nat} (hi : i < tr1.length) {a : LAction A}
    (h : ActionAt tr2 i a) : ActionAt tr1 i a := by
  obtain ⟨ri, hri, hm⟩ := h
  exact ⟨ri, Trace.eventLoggedAt_of_le_of_lt_length ri i tr1 tr2 hi hle hri, hm⟩

/-- SAPIC's restriction `set_in`, for the theory's actions `Insert` (`ins`) and `IsIn` (`isIn`): a
    lookup `IsIn(x, y)` returns the value of the last `Insert(x, y)` before it. -/
def SetIn (ins isIn : Bytes → Bytes → A) (tr : ExecTrace) : Prop :=
  ∀ (x y : Bytes) (t3 : Nat), ActionAt tr t3 (LAction.user (isIn x y)) →
    ∃ t2, (ActionAt tr t2 (LAction.user (ins x y)) ∧ t2 < t3) ∧
      ∀ (t1 : Nat) (yp : Bytes), ActionAt tr t1 (LAction.user (ins x yp)) → (t1 < t2 ∨ t1 = t2) ∨ t3 < t1

/-- SAPIC's restriction `set_in` of a theory with `delete` (`del`): moreover no `Delete(x)` is between
    the last `Insert(x, y)` and the lookup. -/
def SetInDel (ins : Bytes → Bytes → A) (del : Bytes → A) (isIn : Bytes → Bytes → A) (tr : ExecTrace) : Prop :=
  ∀ (x y : Bytes) (t3 : Nat), ActionAt tr t3 (LAction.user (isIn x y)) →
    ∃ t2, ((ActionAt tr t2 (LAction.user (ins x y)) ∧ t2 < t3) ∧
        ∀ (t1 : Nat), ActionAt tr t1 (LAction.user (del x)) → t1 < t2 ∨ t3 < t1) ∧
      ∀ (t1 : Nat) (yp : Bytes), ActionAt tr t1 (LAction.user (ins x yp)) → (t1 < t2 ∨ t1 = t2) ∨ t3 < t1

theorem SetInDel.prefixClosed (ins : Bytes → Bytes → A) (del : Bytes → A) (isIn : Bytes → Bytes → A) :
    PrefixClosed (SetInDel ins del isIn) := by
  intro tr1 tr2 hle h x y t3 h3
  have hlt := Trace.lt_length_of_eventLoggedAt _ _ _ h3.choose_spec.1
  obtain ⟨t2, ⟨⟨h2, hlt2⟩, hdel⟩, hall⟩ := h x y t3 (actionAt_later hle h3)
  exact ⟨t2, ⟨⟨actionAt_of_le hle (by omega) h2, hlt2⟩, fun t1 h1 => hdel t1 (actionAt_later hle h1)⟩,
    fun t1 yp h1 => hall t1 yp (actionAt_later hle h1)⟩

/-- SAPIC's restriction `set_notin`: `IsNotSet(x)` is before every `Insert(x, y)`. -/
def SetNotIn (ins : Bytes → Bytes → A) (notSet : Bytes → A) (tr : ExecTrace) : Prop :=
  ∀ (x : Bytes) (t3 : Nat), ActionAt tr t3 (LAction.user (notSet x)) →
    ∀ (t1 : Nat) (y : Bytes), ActionAt tr t1 (LAction.user (ins x y)) → t3 < t1

theorem SetIn.prefixClosed (ins isIn : Bytes → Bytes → A) : PrefixClosed (SetIn ins isIn) := by
  intro tr1 tr2 hle h x y t3 h3
  have hlt := Trace.lt_length_of_eventLoggedAt _ _ _ h3.choose_spec.1
  obtain ⟨t2, ⟨h2, hlt2⟩, hall⟩ := h x y t3 (actionAt_later hle h3)
  exact ⟨t2, ⟨actionAt_of_le hle (by omega) h2, hlt2⟩, fun t1 yp h1 => hall t1 yp (actionAt_later hle h1)⟩

theorem SetNotIn.prefixClosed (ins : Bytes → Bytes → A) (notSet : Bytes → A) :
    PrefixClosed (SetNotIn ins notSet) :=
  fun _ _ hle h x t3 h3 t1 y h1 => h x t3 (actionAt_later hle h3) t1 y (actionAt_later hle h1)

/-- Every action `a` of the trace has `p a`: the shape of a restriction that constrains one action
    (`predicate_eq`, the restrictions of SAPIC's `if`, …), prefix-closed. -/
def ActsOk (p : A → Prop) (tr : ExecTrace) : Prop := ∀ (i : Nat) (a : A), ActionAt tr i (LAction.user a) → p a

theorem ActsOk.prefixClosed (p : A → Prop) : PrefixClosed (ActsOk p) :=
  fun _ _ hle h i a hi => h i a (actionAt_later hle hi)

variable (A) in
theorem linear_prefixClosed : PrefixClosed (Linear A) :=
  fun _ _ hle h i₁ i₂ k₁ k₂ hh r₁ r₂ h1 h2 =>
    h i₁ i₂ k₁ k₂ hh r₁ r₂ (Trace.EventLoggedAt.mono _ _ _ _ hle h1) (Trace.EventLoggedAt.mono _ _ _ _ hle h2)

end Actions

/-! ## Rule obligations that may assume `P` -/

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

/-- **The obligation of a rule in the restricted transition system** (`RuleInvP`, D81), which may
    also assume `P` on the trace once the rule's event is logged: for the event's invariant, `P` on
    some trace that extends the current one by the event (at the current length); for the
    conclusions and outputs, `P` on the trace `tr'` where they are checked. -/
structure RuleInvR (P : ExecTrace → Prop) (r : Rule F A)
    (L : r.Vars → Nat → (Bytes → Label) × (Bytes → Usage)) : Prop where
  step : ∀ (σ : r.Vars) (hs : List Nat) (fr : Vector Bytes r.nFresh) (tr : ProofTrace),
    r.wf σ → tr.Invariant →
    (∀ i (hi : i < r.nFresh),
      fr[i].Invariant tr ∧ fr[i].label tr = (L σ i).1 fr[i] ∧ fr[i].HasUsage ((L σ i).2 fr[i]) tr) →
    (∀ i (hi : i < r.nFresh), isFresh fr[i] = true ∧ fr[i] = freshAt (tr.length - r.nFresh + i)) →
    hs.length = (r.prems σ fr).length →
    (∀ p ∈ r.prems σ fr, PersistentGlobalState.GlobalStateInv.Invariant p.fact tr) →
    (∀ q ∈ (r.prems σ fr).zip hs, (tr.erase.at? q.2 : Option (StE F)) = some ⟨q.1.fact⟩) →
    (∃ te : ExecTrace, tr.erase ≤ te ∧
      te.EventLoggedAt (mkInstance r.name (r.actions σ fr) (r.prems σ fr) hs) tr.length ∧ P te) →
    ProtocolEvent.EventInv.Invariant tr (mkInstance r.name (r.actions σ fr) (r.prems σ fr) hs) ∧
    ∀ tr', tr ≤ tr' → tr'.Invariant →
      tr'.erase.EventLoggedAt (mkInstance r.name (r.actions σ fr) (r.prems σ fr) hs) tr.length →
      P tr'.erase →
      (∀ c ∈ r.concs σ fr, FactInv.inv c tr') ∧ (∀ m ∈ r.outs σ fr, m.Publishable tr')

/-- An obligation that does not use `P`. -/
theorem RuleInvP.toR {P : ExecTrace → Prop} {r : Rule F A} {L : r.Vars → Nat → (Bytes → Label) × (Bytes → Usage)}
    (h : RuleInvP r L) : RuleInvR P r L :=
  ⟨fun σ hs fr tr hwf hinv hfr hpos hlen hps hst _ =>
    let ⟨h1, h2⟩ := h.step σ hs fr tr hwf hinv hfr hpos hlen hps hst
    ⟨h1, fun tr' hle hi hlog _ => h2 tr' hle hi hlog⟩⟩

theorem RuleInv.toR {P : ExecTrace → Prop} {r : Rule F A} {L : r.Vars → Nat → (Bytes → Label) × Usage}
    (h : RuleInv r L) : RuleInvR P r (fun σ i => ((L σ i).1, fun _ => (L σ i).2)) :=
  h.toP.toR

theorem RuleInvF.toR {P : ExecTrace → Prop} {r : Rule F A} {L : r.Vars → Nat → (Bytes → Label) × Usage}
    (h : RuleInvF r L) : RuleInvR P r (fun σ i => ((L σ i).1, fun _ => (L σ i).2)) :=
  h.toP.toR

/-- An obligation that may assume `P` is one in the general form. -/
theorem RuleInvR.toG {P : ExecTrace → Prop} {r : Rule F A} {L : r.Vars → Nat → (Bytes → Label) × (Bytes → Usage)}
    (h : RuleInvR P r L) : RuleInvG P r L :=
  ⟨fun σ hs fr tr hwf hinv hfr hpos hlen hps hst hte =>
    let ⟨h1, h2⟩ := h.step σ hs fr tr hwf hinv hfr hpos hlen hps hst hte
    ⟨h1, fun tr' hle hi hlog hp => (h2 tr' hle hi hlog hp).imp_right RuleInvG.outs_later⟩⟩

variable [Bytes.AttackerKnows.Def] [Trace.BaseAttackerKnows.Def]
variable [Bytes.publishable_of_attackerKnows.Proof] [Trace.publishable_of_baseAttackerKnows.Proof]

/-- **Every trace of the restricted transition system has a proof trace with the invariant**, for a
    prefix-closed `P` and a theory whose rules satisfy their obligations `RuleInvR P`. -/
theorem reachable_invariantR (rules : List (Rule F A)) (P : ExecTrace → Prop) (hP : PrefixClosed P)
    (hr : ∀ r ∈ rules, ∃ L : r.Vars → Nat → (Bytes → Label) × (Bytes → Usage), RuleInvR P r L)
    (tr : ExecTrace) (h : tr.Reachable (restricted (theoryTransition rules) P)) :
    ∃ trP : ProofTrace, trP.erase = tr ∧ trP.Invariant := by
  haveI : Trace.invariant_of_reachable.Part (restricted (theoryTransition rules) P) := ⟨fun ⟨c, x⟩ => by
    cases c with
    | random =>
      exact ⟨hoareTriple_weaken ((inferInstance : Trace.invariant_of_reachable.Part Random.transitionSystem).pf x).pf
        (fun _ h => h.1)⟩
    | isend => exact ⟨hoareTriple_weaken (isend_triple x) (fun _ h => h.1)⟩
    | rule i =>
      exact ⟨Rule.step_tripleG P hP _ _ (Classical.choose_spec (hr _ (List.get_mem rules i))).toG x.1 x.2⟩⟩
  exact Trace.invariant_of_reachable _ tr h

/-- **The invariant on the traces that a lemma quantifies over**: every reachable trace with a
    prefix-closed `P` (e.g. restrictions that the lemma's statement assumes) has a proof trace with
    the invariant, if the rules satisfy their obligations `RuleInvR P`. -/
theorem invariant_of_restricted (rules : List (Rule F A)) (P : ExecTrace → Prop) (hP : PrefixClosed P)
    (hr : ∀ r ∈ rules, ∃ L : r.Vars → Nat → (Bytes → Label) × (Bytes → Usage), RuleInvR P r L)
    (tr : ExecTrace) (h : tr.Reachable (theoryTransition rules)) (hp : P tr) :
    ∃ trP : ProofTrace, trP.erase = tr ∧ trP.Invariant :=
  reachable_invariantR rules P hP hr tr (reachable_restricted hP h hp)

end Steps

end Tamarin
