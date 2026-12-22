/-
  The trace model: what the rules, restrictions and lemmas of a translated theory mean
  (design document §3–§5). Defined once, for all theories.

  Tamarin's semantics (the Tamarin book, Ch. "Foundations of Protocol Modeling in Tamarin",
  §"The semantics of Tamarin's rules") is a labelled transition system on multisets of facts:
  a ground instance `l --[ a ]-> r` of a rule fires in a state that contains `l`; it removes
  the linear facts of `l`, adds `r`, and appends the label `a` to the trace. DyLean's state is
  its trace: a list of entries (sent messages, random values, stored facts, logged events)
  that only grows. The model runs Tamarin's rules on it as follows.
  * A fact of the state is a stored fact (`LFact`), read by its handle: the position of its
    entry in the trace. Persistent and linear facts are stored alike.
  * Consuming a linear fact removes nothing: the event of the rule instance lists the handles
    of its linear premises, and `Linear` says that no handle is consumed twice. Every lemma
    quantifies over the linear traces only (`AllTraces`, `ExistsTrace`; decision D2, form L1).
  * A premise `Fr(~x)` is a random value of DyLean (`genFresh`). A random value carries the
    trace index at which it was generated, so it differs from every other one: Tamarin's
    `Fresh` rule, of which no two instances produce the same fresh value.
  * A conclusion `Out(m)` sends `m` on DyLean's network, which the attacker reads: Tamarin's
    rule `irecv`, `[ Out(x) ] --> [ !KD(x) ]` (in the book `!K`).
  * A premise `In(m)` reads a stored fact `In(m)`, which only `isend` stores, and only for a
    message that the attacker knows (DyLean's `AttackerKnows`): Tamarin's rule `isend`,
    `[ !KU(x) ] --[ K(x) ]-> [ In(x) ]` (in the book `!K`). The attacker's deduction rules are DyLean's, with
    `App.attackerKnows` (`Semantics/Term.lean`) for the theory's function symbols.
  * A rule instance at timepoint `#i` with its actions is one event (`RuleInstance`) logged at
    trace index `i`; `a @ #i` reads it (`ActionAt`).

  What the file defines, in reading order.
  1. `LFact`, `LAction`, `RuleInstance`, `Prem`: stored facts, actions, the event of a rule
     instance, premises.
  2. `Rule`: a multiset rewriting rule, as functions of an instantiation of its variables.
  3. `Rule.step`, with `genFresh`, `checkPrems`, `mkInstance`, `storeFacts`, `sendAll`: the
     step of a rule instance. It generates the fresh values, checks that each premise is
     stored at the handle given for it, logs the instance's event, stores the conclusions and
     then sends the outputs. `Rule.transition` adds the precondition `wf` (the sorts of the
     variables' values).
  4. `isend`, `isend.transition`: the attacker sends a message it knows to the protocol.
  5. `theoryTransition`: a theory's transition system: the attacker's own fresh values,
     `isend`, and the theory's rules.
  6. The atom of trace formulas that refers to the trace: `ActionAt` (`a @ #i`). (`IsLast` is
     a first reading of `last(#i)` that no statement uses, D21.)
  7. `Linear`, and the shapes of lemmas: `AllTraces` (`all-traces`) and `ExistsTrace`
     (`exists-trace`), over the reachable, linear traces that satisfy the restrictions.

  Where the evidence is that this is Tamarin's semantics.
  * Proven, for the semantics fragment (design document §15.1): a lemma holds in the
    semantics, transcribed in `Tamarin/Semantics/`, iff it holds in this model
    (`semantics_iff_dsl`, `Correspondence/Main.lean`); for each theory of the fragment, without
    hypotheses and for the generated statement itself, `L.semantics_iff` (`SemanticsIff.lean`, the
    modules of `TamarinSemanticsIff/`).
  * Tested, for all theories: the replay (`Replay/`, the modules of `TamarinReplay/`) rebuilds
    each trace that Tamarin finds (the witness of an `exists-trace` lemma, the counterexample
    of an `all-traces` lemma) as a run of `theoryTransition`, and decides the lemma on it.

  Decidable views of a concrete trace are in `Traces/Events.lean`; `Traces/` has the facts about
  this model that proofs use (which entries each step appends, where entries come from, the
  equivalent form of `Linear` as a precondition, `K(m)` and the attacker's knowledge).
-/
import TamarinDyLean.Semantics.Term
import DY.Actions.Network
import DY.Actions.Random
import DY.Actions.PersistentGlobalState
import DY.Actions.ProtocolEvent

namespace Tamarin

open DY

section Types

variable [Bytes.Def]

/-- Stored facts: Tamarin's `In(m)` plus the theory's own facts (`F` is the theory's type of
    facts, one constructor per fact symbol). `Out` and `Fr` are not stored: an `Out(m)` is a
    message on the network, an `Fr(~x)` a random value. -/
inductive LFact (F : Type) where
  | In (m : Bytes)
  | user (f : F)
  deriving DecidableEq

/-- Actions: Tamarin's `K(m)` (logged by `isend`) plus the theory's own actions (`A` is the
    theory's type of actions). -/
inductive LAction (A : Type) where
  | K (m : Bytes)
  | user (a : A)
  deriving DecidableEq

/-- The single trace event logged by a rule instance. Its trace index is the Tamarin
    timepoint of the instance; `actions` is its label; `linear` and `persistent` are the
    handles of the stored facts that its linear and its persistent premises read. -/
structure RuleInstance (A : Type) where
  rule : String
  actions : List (LAction A)
  linear : List Nat
  persistent : List Nat
  deriving DecidableEq

/-- A premise of a rule instance: a fact that the instance consumes (`linear`) or only reads
    (`persistent`, Tamarin's `!F`). -/
inductive Prem (F : Type) where
  | linear (f : LFact F)
  | persistent (f : LFact F)
  deriving DecidableEq

/-- The fact of a premise. -/
def Prem.fact {F : Type} : Prem F → LFact F
  | .linear f => f
  | .persistent f => f

/-- The premise consumes its fact. -/
def Prem.isLinear {F : Type} : Prem F → Bool
  | .linear _ => true
  | .persistent _ => false

/-- A multiset-rewriting rule `[ prems ] --[ actions ]-> [ concs, Out(outs) ]`. Everything
    except `Vars` and `nFresh` is a function of the instantiation `σ : Vars` of the rule's
    variables other than those of its `Fr` premises, and of the values of the `Fr` premises,
    in order. `prems` has the premises without `Fr`, `concs` the conclusions without `Out`,
    and `outs` the messages of the `Out` conclusions. -/
structure Rule (F A : Type) where
  name : String
  /-- The rule's non-fresh variables (Tamarin's substitution σ). -/
  Vars : Type
  /-- Sort constraints (`$x` public, `~x` fresh) and normal forms of σ (D11). -/
  wf : Vars → Prop
  /-- Number of `Fr` premises. -/
  nFresh : Nat
  prems : Vars → Vector Bytes nFresh → List (Prem F)
  actions : Vars → Vector Bytes nFresh → List A
  concs : Vars → Vector Bytes nFresh → List F
  outs : Vars → Vector Bytes nFresh → List Bytes

end Types

section Execution

variable [Bytes.Def] [Bytes.Has Random.BytesPart.Functor]
variable {F A : Type} [DecidableEq F]
variable [ExecTrace.Def]
variable [ExecTrace.Has Network.TracePart.Exec] [ExecTrace.Has Random.TracePart.Exec]
variable [ExecTrace.Has (PersistentGlobalState.State.TracePart.Exec (LFact F))]
variable [ExecTrace.Has (ProtocolEvent.TracePart.Exec (RuleInstance A))]

/-- Generate `n` fresh values (Tamarin's `Fr` premises): `n` random values of DyLean, each
    an entry of the trace. -/
def genFresh : (n : Nat) → Traceful (Vector Bytes n)
  | 0 => pure #v[]
  | n + 1 => do
    let v ← genFresh n
    let r ← Random.genRand 32
    pure (v.push r)

/-- Read each premise's fact by its handle and check it: the fact stored at the handle is
    the premise's fact. Writes nothing; the step fails if a check fails. -/
def checkPrems : List (Prem F × Nat) → Traceful Unit
  | [] => pure ()
  | (p, h) :: rest => do
    let f : LFact F ← PersistentGlobalState.getGlobalState h
    guard (f = p.fact)
    checkPrems rest

/-- Store the facts, in order: each becomes an entry of the trace, whose position is its
    handle. -/
def storeFacts : List (LFact F) → Traceful Unit
  | [] => pure ()
  | f :: rest => do
    let _ ← PersistentGlobalState.storeGlobalState f
    storeFacts rest

/-- Send the messages on the network, in order (the `Out` conclusions of a rule). -/
def sendAll : List Bytes → Traceful Unit
  | [] => pure ()
  | m :: rest => do
    let _ ← Network.sendMessage m
    sendAll rest

/-- The rule-instance event for premises `ps` read from handles `hs`. -/
def mkInstance (name : String) (acts : List A) (ps : List (Prem F)) (hs : List Nat) :
    RuleInstance A :=
  let pairs := ps.zip hs
  { rule := name,
    actions := acts.map LAction.user,
    linear := (pairs.filter (fun p => p.1.isLinear)).map (·.2),
    persistent := (pairs.filter (fun p => !p.1.isLinear)).map (·.2) }

/-- **The step of a rule instance** (design document §3.2): the instance `σ` of rule `r` fires,
    reading its premises at the handles `hs`. Check-then-commit: the only writes before the
    checks are fresh values, which correspond to unconsumed `Fresh` instances if a check
    fails. In Tamarin's terms (the book, §"Transitions"): the instance `l --[ a ]-> r` is
    applicable if `l` is in the state; the step removes the linear facts of `l`, adds `r` and
    emits `a`. -/
def Rule.step (r : Rule F A) (σ : r.Vars) (hs : List Nat) : Traceful Unit := do
  -- The `Fr(~x)` premises: one fresh value each, as from an instance of Tamarin's `Fresh` rule.
  let fr ← genFresh r.nFresh
  -- The other premises `l` of the instance (with `In(m)` as the fact `LFact.In m`).
  let ps := r.prems σ fr
  -- One handle for each premise.
  guard (hs.length = ps.length)
  -- `l` is in the state: the fact stored at each premise's handle is that premise.
  checkPrems (ps.zip hs)
  -- The label `a` at this timepoint: one event with the instance's actions. The event also
  -- records the handles of the linear premises, which is how they are consumed (`Linear`).
  ProtocolEvent.logEvent (mkInstance r.name (r.actions σ fr) ps hs)
  -- The conclusions `r` other than `Out` join the state.
  storeFacts ((r.concs σ fr).map LFact.user)
  -- The `Out(m)` conclusions: `m` goes to the network, after the conclusions are stored.
  sendAll (r.outs σ fr)

/-- The rule as a component of DyLean's transition system: the input is the
    instantiation and the premise handles; the precondition is `wf`. -/
def Rule.transition (r : Rule F A) : TransitionSystem where
  Input := r.Vars × List Nat
  PreCond := fun inp _ => r.wf inp.1
  step := fun inp => ⟨Unit, r.step inp.1 inp.2⟩

variable [Trace.BaseAttackerKnows.Def] [Bytes.AttackerKnows.Def]

/-- Tamarin's `isend`, `[ !KU(x) ] --[ K(x) ]-> [ In(x) ]` (in the book `!K`; decision D8): log
    the action `K(m)` and store the fact `In(m)`. The premise is the precondition of
    `isend.transition`. -/
def isend (m : Bytes) : Traceful Unit := do
  ProtocolEvent.logEvent
    ({ rule := "isend", actions := [LAction.K m], linear := [], persistent := [] } : RuleInstance A)
  let _ ← PersistentGlobalState.storeGlobalState (LFact.In m : LFact F)

variable (F A) in
/-- `isend` as a component of the transition system: the attacker may send any message that
    it knows (DyLean's `AttackerKnows`: Tamarin's `!K(m)`, derived from what was sent on the
    network with the deduction rules of the theory's function symbols). -/
def isend.transition : TransitionSystem where
  Input := Bytes
  PreCond := fun m tr => m.AttackerKnows tr
  step := fun m => ⟨Unit, isend (F := F) (A := A) m⟩

/-- The components of a theory's transition system. -/
inductive Component (n : Nat) where
  | random
  | isend
  | rule (i : Fin n)

/-- A theory's transition system: the attacker's fresh values (DyLean's `Random.transitionSystem`:
    a random value that is put on the network, as when the attacker uses Tamarin's `Fresh`
    rule for itself), `isend`, and the rules. -/
def theoryTransition (rules : List (Rule F A)) : TransitionSystem :=
  TransitionSystem.combine (fun c : Component rules.length =>
    match c with
    | .random => Random.transitionSystem
    | .isend => isend.transition F A
    | .rule i => (rules.get i).transition)

end Execution

section Properties

variable [Bytes.Def] {A : Type}
variable [ExecTrace.Def] [ExecTrace.Has (ProtocolEvent.TracePart.Exec (RuleInstance A))]

/-- `a @ #i`: action `a` belongs to the rule instance logged at trace index `i` (Tamarin's
    timepoint `#i`). -/
def ActionAt (tr : ExecTrace) (i : Nat) (a : LAction A) : Prop :=
  ∃ ri : RuleInstance A, tr.EventLoggedAt ri i ∧ a ∈ ri.actions

variable (A) in
/-- `last(#i)` as first translated: a rule instance is logged at `i`, and none later. This is
    not Tamarin's `last`: Tamarin's `Fresh` and deduction steps are positions too, log no event
    here, and a restriction can observe them (design document §5.3 and §14, item 8). No
    statement of a theory uses it: the `theory` command omits a lemma with `last` and rejects a
    restriction with it (D21). -/
def IsLast (tr : ExecTrace) (i : Nat) : Prop :=
  (∃ ri : RuleInstance A, tr.EventLoggedAt ri i) ∧
  ∀ (j : Nat) (ri : RuleInstance A), tr.EventLoggedAt ri j → j ≤ i

variable (A) in
/-- No linear fact occurrence (handle) is consumed twice, not even within one rule
    instance (design document §4.2). -/
def Linear (tr : ExecTrace) : Prop :=
  ∀ (i₁ i₂ k₁ k₂ h : Nat) (r₁ r₂ : RuleInstance A),
    tr.EventLoggedAt r₁ i₁ → tr.EventLoggedAt r₂ i₂ →
    r₁.linear[k₁]? = some h → r₂.linear[k₂]? = some h →
    i₁ = i₂ ∧ k₁ = k₂

variable (A) in
/-- Statement shape of an all-traces lemma (design document §5.1): `φ` holds on every trace
    of the theory that is linear and satisfies the restrictions. -/
def AllTraces (ts : TransitionSystem) (restrictions φ : ExecTrace → Prop) : Prop :=
  ∀ tr : ExecTrace, tr.Reachable ts → Linear A tr → restrictions tr → φ tr

variable (A) in
/-- Statement shape of an exists-trace lemma (design document §5.1): some trace of the theory
    that is linear and satisfies the restrictions satisfies `φ`. -/
def ExistsTrace (ts : TransitionSystem) (restrictions φ : ExecTrace → Prop) : Prop :=
  ∃ tr : ExecTrace, tr.Reachable ts ∧ Linear A tr ∧ restrictions tr ∧ φ tr

end Properties

end Tamarin
