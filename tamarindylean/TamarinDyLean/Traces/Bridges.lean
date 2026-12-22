/-
  Proof support (stage 6, design decision D31): bridge lemmas between the translation and
  the facts that proofs need.

  * `K_implies_AttackerKnows`: an action `K(m)` in a reachable trace means that the
    attacker knows `m` (design decision D8). `K` is logged only by `isend`, whose
    precondition is the attacker's knowledge, and knowledge grows with the trace.

  The proofs track which events a computation can log (`LogsOnly`), compositionally over
  DyLean's monad: appending a non-event entry logs nothing, `logEvent ev` logs `ev`.
-/
import TamarinDyLean.Semantics.Model

set_option linter.unusedSectionVars false

namespace Tamarin

open DY

/-! ## Traces: positions are stable under extension -/

section Traces

variable [ExecTrace.Def]

theorem at?_of_le {EntryT : Type} [TraceEntryHas EntryT ExecTrace.Entry] {tr1 tr2 : ExecTrace}
    (h : tr1 ≤ tr2) {i : Nat} (hi : i < tr1.length) :
    (tr2.at? i : Option EntryT) = tr1.at? i := by
  have hi2 : i < tr2.length := Nat.lt_of_lt_of_le hi (Trace.length.mono tr1 tr2 h)
  simp only [Trace.at?, hi, hi2, dite_true]
  rw [Trace.at.mono tr1 tr2 i hi h]

variable {A : Type} [ExecTrace.Has (ProtocolEvent.TracePart.Exec A)]

theorem getEventAt_of_le {tr1 tr2 : ExecTrace} (h : tr1 ≤ tr2) {i : Nat} (hi : i < tr1.length) :
    tr2.eventAt? A i = tr1.eventAt? A i := by
  simp only [Trace.eventAt?, at?_of_le h hi]

theorem getEventAt_ge_length {tr : ExecTrace} {i : Nat} (hi : tr.length ≤ i) :
    tr.eventAt? A i = none := by
  simp [Trace.eventAt?, Trace.at?, Nat.not_lt.2 hi]

end Traces

/-! ## Which events a computation logs -/

section Logs

variable [ExecTrace.Def] {A : Type} [ExecTrace.Has (ProtocolEvent.TracePart.Exec A)]

/-- Every event that `x` adds to the trace satisfies `P`. -/
def LogsOnly (P : A → Prop) {α : Type} (x : Traceful α) : Prop :=
  ∀ (tr : ExecTrace) (i : Nat) (ev : A), tr.length ≤ i →
    ((x.run tr).2.val).eventAt? A i = some ev → P ev

namespace LogsOnly

variable {P : A → Prop}

theorem mono {Q : A → Prop} {α : Type} {x : Traceful α} (h : LogsOnly P x) (hq : ∀ ev, P ev → Q ev) :
    LogsOnly Q x := fun tr i ev hi he => hq ev (h tr i ev hi he)

theorem pure {α : Type} (a : α) : LogsOnly P (Pure.pure a : Traceful α) := by
  intro tr i ev hi he
  simp only [Traceful.run, Pure.pure] at he
  rw [getEventAt_ge_length hi] at he
  cases he

theorem failure {α : Type} : LogsOnly P (Alternative.failure : Traceful α) := by
  intro tr i ev hi he
  simp only [Traceful.run, Alternative.failure] at he
  rw [getEventAt_ge_length hi] at he
  cases he

theorem bind {α β : Type} {x : Traceful α} {f : α → Traceful β} (hx : LogsOnly P x)
    (hf : ∀ a, LogsOnly P (f a)) : LogsOnly P (x >>= f) := by
  intro tr i ev hi he
  have hx' := hx tr i ev hi
  simp only [Traceful.run] at hx' he
  simp only [Bind.bind] at he
  generalize hr : x tr = r at he hx'
  obtain ⟨o, trMid⟩ := r
  cases o with
  | none => exact hx' he
  | some a =>
    simp only at he
    by_cases hlt : i < trMid.val.length
    · rw [getEventAt_of_le (f a trMid.val).2.property hlt] at he
      exact hx' he
    · exact hf a trMid.val i ev (Nat.not_lt.1 hlt) he

theorem map {α β : Type} {x : Traceful α} (g : α → β) (hx : LogsOnly P x) : LogsOnly P (g <$> x) := by
  rw [← bind_pure_comp]
  exact hx.bind (fun a => pure (g a))

end LogsOnly

end Logs

/-! ## The events of the theory's steps -/

section Steps

variable [Bytes.Def] [Bytes.Has Random.BytesPart.Functor]
variable {F A : Type} [DecidableEq F]
variable [ExecTrace.Def]
variable [ExecTrace.Has Network.TracePart.Exec] [ExecTrace.Has Random.TracePart.Exec]
variable [ExecTrace.Has (PersistentGlobalState.State.TracePart.Exec (LFact F))]
variable [ExecTrace.Has (ProtocolEvent.TracePart.Exec (RuleInstance A))]

variable (F A) in
/-- Network, random and state entries are not events. This holds by DyLean's à-la-carte
    construction of traces, but DyLean exports no lemma for it (its projections are
    opaque), so the theorems below assume it; see §14 of the design document. -/
structure EntriesDisjoint : Prop where
  net : ∀ (tr : ExecTrace) (e : Network.TracePart.Exec),
    (tr.append e).eventAt? (RuleInstance A) tr.length = none
  rnd : ∀ (tr : ExecTrace) (e : Random.TracePart.Exec),
    (tr.append e).eventAt? (RuleInstance A) tr.length = none
  st : ∀ (tr : ExecTrace) (e : PersistentGlobalState.State.TracePart.Exec (LFact F)),
    (tr.append e).eventAt? (RuleInstance A) tr.length = none

/-- Appending an entry that is not an event logs nothing. -/
theorem logsOnly_append {EntryT : Type} [ExecTrace.Has EntryT] {P : RuleInstance A → Prop}
    (e : EntryT) (hd : ∀ tr : ExecTrace, (tr.append e).eventAt? (RuleInstance A) tr.length = none) :
    LogsOnly P (appendEntry e) := by
  intro tr i ev hi he
  simp only [Traceful.run, appendEntry, Traceful.mk] at he
  rcases Nat.lt_or_ge i (tr.length + 1) with h | h
  · have : i = tr.length := by omega
    subst this
    rw [hd tr] at he
    cases he
  · rw [getEventAt_ge_length (by rw [Trace.length_append]; exact h)] at he
    cases he

theorem logsOnly_getEntry {EntryT : Type} [ExecTrace.Has EntryT] {P : RuleInstance A → Prop}
    (n : Nat) : LogsOnly P (getEntry (EntryT := EntryT) n) := by
  intro tr i ev hi he
  simp only [Traceful.run, getEntry, Traceful.mk] at he
  rw [getEventAt_ge_length hi] at he
  cases he

theorem logsOnly_logEvent (ev : RuleInstance A) : LogsOnly (· = ev) (ProtocolEvent.logEvent ev) := by
  intro tr i ev' hi he
  simp only [ProtocolEvent.logEvent] at he
  simp only [Traceful.run, Bind.bind, appendEntry, Traceful.mk, Pure.pure] at he
  rcases Nat.lt_or_ge i (tr.length + 1) with h | h
  · have : i = tr.length := by omega
    subst this
    simp only [Trace.eventAt?, Trace.at?_append_length, Option.some.injEq] at he
    exact he.symm
  · rw [getEventAt_ge_length (by rw [Trace.length_append]; exact h)] at he
    cases he

variable (hd : EntriesDisjoint F A)
include hd

theorem logsOnly_genRand {P : RuleInstance A → Prop} (size : Nat) :
    LogsOnly P (Random.genRand size) := by
  unfold Random.genRand
  exact (logsOnly_append _ (hd.rnd · _)).bind (fun _ => .pure _)

theorem logsOnly_genFresh {P : RuleInstance A → Prop} :
    ∀ n, LogsOnly P (genFresh n)
  | 0 => .pure _
  | n + 1 => by
    unfold genFresh
    exact (logsOnly_genFresh n).bind (fun _ => (logsOnly_genRand hd 32).bind (fun _ => .pure _))

theorem logsOnly_store {P : RuleInstance A → Prop} (f : LFact F) :
    LogsOnly P (PersistentGlobalState.storeGlobalState f) := by
  unfold PersistentGlobalState.storeGlobalState
  exact logsOnly_append _ (hd.st · _)

theorem logsOnly_storeFacts {P : RuleInstance A → Prop} : ∀ fs : List (LFact F), LogsOnly P (storeFacts fs)
  | [] => .pure _
  | f :: fs => by
    unfold storeFacts
    exact (logsOnly_store hd f).bind (fun _ => logsOnly_storeFacts fs)

theorem logsOnly_send {P : RuleInstance A → Prop} (m : Bytes) : LogsOnly P (Network.sendMessage m) := by
  unfold Network.sendMessage
  exact logsOnly_append _ (hd.net · _)

theorem logsOnly_sendAll {P : RuleInstance A → Prop} : ∀ ms : List Bytes, LogsOnly P (sendAll ms)
  | [] => .pure _
  | m :: ms => by
    unfold sendAll
    exact (logsOnly_send hd m).bind (fun _ => logsOnly_sendAll ms)

theorem logsOnly_checkPrems {P : RuleInstance A → Prop} :
    ∀ ps : List (Prem F × Nat), LogsOnly P (checkPrems ps)
  | [] => .pure _
  | (p, h) :: rest => by
    unfold checkPrems
    refine (LogsOnly.map _ (logsOnly_getEntry h)).bind (fun f => ?_)
    refine LogsOnly.bind ?_ (fun _ => logsOnly_checkPrems rest)
    unfold guard
    split
    · exact .pure _
    · exact .failure

/-- A rule step logs only an instance of the rule. -/
theorem logsOnly_ruleStep_inst (r : Rule F A) (σ : r.Vars) (hs : List Nat) :
    LogsOnly (fun (ev : RuleInstance A) =>
      ∃ fr, ev = mkInstance r.name (r.actions σ fr) (r.prems σ fr) hs) (r.step σ hs) := by
  unfold Rule.step
  refine (logsOnly_genFresh hd r.nFresh).bind (fun fr => ?_)
  refine LogsOnly.bind ?_ (fun _ => ?_)
  · unfold guard; split
    · exact .pure _
    · exact .failure
  refine (logsOnly_checkPrems hd _).bind (fun _ => ?_)
  exact LogsOnly.bind ((logsOnly_logEvent _).mono (fun ev hev => ⟨fr, hev⟩)) (fun _ =>
    (logsOnly_storeFacts hd _).bind (fun _ => logsOnly_sendAll hd _))

/-- A rule step logs only events whose actions are the rule's own (no `K`). -/
theorem logsOnly_ruleStep (r : Rule F A) (σ : r.Vars) (hs : List Nat) :
    LogsOnly (fun (ev : RuleInstance A) => ∀ a ∈ ev.actions, ∃ u, a = LAction.user u) (r.step σ hs) := by
  refine (logsOnly_ruleStep_inst hd r σ hs).mono ?_
  intro ev ⟨fr, hev⟩ a ha
  subst hev
  simp only [mkInstance, List.mem_map] at ha
  obtain ⟨u, _, rfl⟩ := ha
  exact ⟨u, rfl⟩

variable [Trace.BaseAttackerKnows.Def] [Bytes.AttackerKnows.Def]

theorem logsOnly_isend (m : Bytes) :
    LogsOnly (fun (ev : RuleInstance A) => ev.actions = [LAction.K m]) (isend (F := F) (A := A) m) := by
  unfold isend
  refine LogsOnly.bind ((logsOnly_logEvent _).mono ?_) (fun _ =>
    (logsOnly_store hd _).bind (fun _ => .pure _))
  intro ev hev; subst hev; rfl

theorem logsOnly_random {P : RuleInstance A → Prop} (size : Nat) :
    LogsOnly P (Random.attackerGenRandAux size) := by
  unfold Random.attackerGenRandAux
  exact (logsOnly_genRand hd size).bind (fun r => logsOnly_send hd r)

end Steps

/-! ## The `K` bridge (design decision D8) -/

section KBridge

variable [Bytes.Def] [Bytes.Has Random.BytesPart.Functor]
variable {F A : Type} [DecidableEq F]
variable [ExecTrace.Def]
variable [ExecTrace.Has Network.TracePart.Exec] [ExecTrace.Has Random.TracePart.Exec]
variable [ExecTrace.Has (PersistentGlobalState.State.TracePart.Exec (LFact F))]
variable [ExecTrace.Has (ProtocolEvent.TracePart.Exec (RuleInstance A))]
variable [Trace.BaseAttackerKnows.Def] [Bytes.AttackerKnows.Def]

/-- **The `K` bridge.** In a reachable trace, an action `K(m)` means that the attacker
    knows `m`. -/
theorem K_implies_AttackerKnows (hd : EntriesDisjoint F A) (rules : List (Rule F A)) :
    ∀ tr : ExecTrace, tr.Reachable (theoryTransition rules) →
      ∀ (i : Nat) (m : Bytes), ActionAt tr i (LAction.K m : LAction A) → m.AttackerKnows tr := by
  intro tr hr
  induction hr with
  | base =>
    intro i m ⟨ri, hev, _⟩
    rw [Trace.eventLoggedAt_iff_eventAt?_eq_some, getEventAt_ge_length (by simp [Trace.empty, Trace.length])] at hev
    cases hev
  | @step tr0 inp hpre hreach ih =>
    intro i m ⟨ri, hev, hmem⟩
    have hle := ((((theoryTransition rules).step inp).snd).run tr0).snd.property
    rw [Trace.eventLoggedAt_iff_eventAt?_eq_some] at hev
    by_cases hi : i < tr0.length
    · rw [getEventAt_of_le hle hi] at hev
      exact Bytes.AttackerKnows.mono m tr0 _ hle
        (ih i m ⟨ri, by rw [Trace.eventLoggedAt_iff_eventAt?_eq_some]; exact hev, hmem⟩)
    · obtain ⟨c, x⟩ := inp
      cases c with
      | random =>
        exact (logsOnly_random (P := fun _ => False) hd x tr0 i ri (Nat.not_lt.1 hi) hev).elim
      | isend =>
        have hact := logsOnly_isend (F := F) hd x tr0 i ri (Nat.not_lt.1 hi) hev
        rw [hact, List.mem_singleton] at hmem
        cases hmem
        exact Bytes.AttackerKnows.mono _ tr0 _ hle hpre
      | rule j =>
        obtain ⟨σ, hs⟩ := x
        have hacts := logsOnly_ruleStep hd (rules.get j) σ hs tr0 i ri (Nat.not_lt.1 hi) hev
        obtain ⟨u, hu⟩ := hacts _ hmem
        cases hu

end KBridge

/-! ## Where events come from -/

section Origin

variable [Bytes.Def] [Bytes.Has Random.BytesPart.Functor]
variable {F A : Type} [DecidableEq F]
variable [ExecTrace.Def]
variable [ExecTrace.Has Network.TracePart.Exec] [ExecTrace.Has Random.TracePart.Exec]
variable [ExecTrace.Has (PersistentGlobalState.State.TracePart.Exec (LFact F))]
variable [ExecTrace.Has (ProtocolEvent.TracePart.Exec (RuleInstance A))]
variable [Trace.BaseAttackerKnows.Def] [Bytes.AttackerKnows.Def]

/-- Every event of a reachable trace is an instance of one of the theory's rules (with an
    instantiation satisfying the rule's precondition), or an `isend` with a single action
    `K(m)`. -/
theorem event_origin (hd : EntriesDisjoint F A) (rules : List (Rule F A)) :
    ∀ tr : ExecTrace, tr.Reachable (theoryTransition rules) →
      ∀ (i : Nat) (ev : RuleInstance A), tr.EventLoggedAt ev i →
        (∃ (j : Fin rules.length) (σ : (rules.get j).Vars) (fr : Vector Bytes (rules.get j).nFresh)
            (hs : List Nat),
          (rules.get j).wf σ ∧
          ev = mkInstance (rules.get j).name ((rules.get j).actions σ fr) ((rules.get j).prems σ fr) hs) ∨
        (∃ m, ev.actions = [LAction.K m]) := by
  intro tr hr
  induction hr with
  | base =>
    intro i ev hev
    rw [Trace.eventLoggedAt_iff_eventAt?_eq_some, getEventAt_ge_length (by simp [Trace.empty, Trace.length])] at hev
    cases hev
  | @step tr0 inp hpre hreach ih =>
    intro i ev hev
    have hle := ((((theoryTransition rules).step inp).snd).run tr0).snd.property
    rw [Trace.eventLoggedAt_iff_eventAt?_eq_some] at hev
    by_cases hi : i < tr0.length
    · rw [getEventAt_of_le hle hi] at hev
      exact ih i ev (by rw [Trace.eventLoggedAt_iff_eventAt?_eq_some]; exact hev)
    · obtain ⟨c, x⟩ := inp
      cases c with
      | random =>
        exact (logsOnly_random (P := fun _ => False) hd x tr0 i ev (Nat.not_lt.1 hi) hev).elim
      | isend => exact .inr ⟨x, logsOnly_isend (F := F) hd x tr0 i ev (Nat.not_lt.1 hi) hev⟩
      | rule j =>
        obtain ⟨σ, hs⟩ := x
        obtain ⟨fr, h⟩ := logsOnly_ruleStep_inst hd (rules.get j) σ hs tr0 i ev (Nat.not_lt.1 hi) hev
        exact .inl ⟨j, σ, fr, hs, hpre, h⟩

end Origin

end Tamarin
