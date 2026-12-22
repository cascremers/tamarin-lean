/-
  A Tamarin bi-system as two labelled transition systems, and the statement of observational
  equivalence (diff mode, design notes `docs/diff-mode.md`, decisions D90–D93, D291, D292).

  A side (the left or right projection of the bi-system's rules) is observed as follows. Its
  state is a trace of the trace model and the environment's view of it (`State`). The steps
  that change the trace are the steps of the trace model (rule steps, the attacker's random
  values and `isend`), in a transition system of its own (`Diff.transition`), which differs
  from the trace model's `theoryTransition` (`Semantics/Model.lean`) in one precondition: the
  attacker's `send` does not ask for `AttackerKnows`, since `Step` only lets it send the value
  of a recipe on the environment's view. The environment's view grows only by its visible
  steps. The labels:
  * `fresh n`: the attacker generates a random value (`Random.transitionSystem`; DyLean puts it on
    the network), which joins the view;
  * `send ρ`: the attacker sends the value of recipe `ρ` on its view (BDS15's `IN` step,
    Tamarin's `isend`);
  * `test ρ₁ ρ₂`: the values of `ρ₁` and `ρ₂` are defined and equal (Tamarin's `IEquality`,
    which exists only in diff mode);
  * `recv`: the environment receives one pending output of the protocol, which joins the view.
    A protocol step's outputs wait on the network as a multiset (BDS15's `Out` facts, received
    by their `OUT` rule); the side chooses which one is received, and the label does not say
    which (D292). So the environment does not see the order in which a step writes its
    conclusions;
  * `elem ρ`: the environment takes one element of the sum that `ρ` computes (Tamarin's
    `d_union`, and the deconstruction of an element destructor of a user-defined AC symbol);
    the side chooses the element, which joins the view, and the label does not say which
    (D291). So the environment does not see the order of a sum's normal form;
  * `rule i hs`: rule number `i` fires with its premises at handles `hs`.
  The environment sees every label except `rule` (`Label.visible`): protocol steps are silent,
  as in BDS15's Definition 1. Lockstep equivalence (notion (c)) sees `rule` labels too.

  The view (`viewOf`) is a list in the order of the visible steps that fed it; recipes refer to
  its entries by position (`Recipe.out n`). The side's state records which network message each
  entry is (`Seen.net i`); the environment does not see that index.

  Restrictions (decision D101): each side has its own (Tamarin's `[left]`/`[right]`, and the
  side's embedded `_restrict`). A step must keep them true: a side's traces are linear and
  satisfy its restrictions. The theories may only have *safety* restrictions
  (Tamarin's `isSafetyFormula`: no existential quantifier in the guarded normal form, no
  `last`); for these a trace satisfies the restriction iff all its prefixes do, so checking
  every state is the same as checking the trace, and a step that violates a restriction can
  never be made good by later steps. On a step that a restriction blocks on one side only, the
  environment can tell the sides apart (Tamarin's `AxiomDiffTest1–4`). `recv` and `elem` do not
  change the trace.
-/
import TamarinDyLean.Diff.Recipe
import DyLeanEquiv

set_option linter.unusedSectionVars false

namespace Tamarin.Diff

open Tamarin.Semantics

open DY

section System

variable [Bytes.Def] [Bytes.Has AppF]
variable [Bytes.Has Literal.BytesPart.Functor] [Bytes.Has Random.BytesPart.Functor]
variable {F A : Type} [DecidableEq F]
variable [ExecTrace.Def]
variable [ExecTrace.Has Network.TracePart.Exec] [ExecTrace.Has Random.TracePart.Exec]
variable [ExecTrace.Has (PersistentGlobalState.State.TracePart.Exec (LFact F))]
variable [ExecTrace.Has (ProtocolEvent.TracePart.Exec (RuleInstance A))]
variable [Trace.BaseAttackerKnows.Def] [Bytes.AttackerKnows.Def]

/-- The messages on the network, in order: the protocol's outputs and the environment's own
    random values. The environment does not see this list; it sees what its visible steps take
    from it (`viewOf`). -/
def frame (tr : ExecTrace) : List Bytes :=
  (List.range tr.length).filterMap (fun i => tr.messageSentAt? i)

/-- An entry of the environment's view (D291, D292): a network message that the environment
    has received (its own random value, or a protocol output it took with `recv`), by its index
    in `frame`, or an element of a sum that it took apart (`elem`). The index is part of the
    side's state, not of the label: the environment does not see it. -/
inductive Seen where
  | net (i : Nat)
  | elem (m : Bytes)

/-- The value of an entry of the view. -/
def Seen.value (fr : List Bytes) : Seen → Option Bytes
  | .net i => fr[i]?
  | .elem m => some m

/-- **What the environment has seen**, in the order of its visible steps; recipes refer to it
    by position (`Recipe.out n`). -/
def viewOf (fr : List Bytes) (vs : List Seen) : List Bytes := vs.filterMap (Seen.value fr)

/-- The elements of a sum that the environment may take: the arguments of the normal form of
    a multiset union, or of a sum of a user-defined AC symbol with an element destructor
    (Tamarin's `d_union`, and the deconstruction of `d(f(x, y)) = x`, D155, D106); none for any
    other value. -/
def elems (sig : Signature) (x : Bytes) : List Bytes :=
  match x.view? AppF with
  | some v => if elemSym sig v.sym then v.args else []
  | none => []

/-- What the environment sees of a step (BDS15's labels: the environment's rules with their
    recipes, and the silent protocol rules). -/
inductive Label where
  | fresh (size : Nat)
  | send (ρ : Recipe)
  | test (ρ₁ ρ₂ : Recipe)
  | recv
  | elem (ρ : Recipe)
  | rule (i : Nat) (hs : List Nat)

/-- BDS15: the environment does not see protocol steps. -/
def Label.visible : Label → Option Label
  | .rule _ _ => none
  | l => some l

/-- The steps of a side that change its trace: the attacker's random value, its `isend` of a
    message, and a rule step. -/
inductive TLabel where
  | fresh (size : Nat)
  | send (m : Bytes)
  | rule (i : Nat) (hs : List Nat)

/-- The components of a side's transition system on traces. -/
inductive Component (n : Nat) where
  | random
  | send
  | rule (i : Fin n)

variable (F A) in
/-- The attacker sends a message (Tamarin's `isend`). -/
def sendStep (m : Bytes) : Traceful Unit := isend (F := F) (A := A) m

/-- One side's transition system on traces: the components of the trace model's
    `theoryTransition` (`Semantics/Model.lean`), defined again here, with one difference: the
    step `send` (the step of `isend`) has the precondition `True` instead of `AttackerKnows`.
    Which messages the attacker sends is decided by `Step`: the value of a recipe on the
    environment's view. -/
def transition (rules : List (Rule F A)) : TransitionSystem :=
  TransitionSystem.combine (fun c : Component rules.length =>
    match c with
    | .random => Random.transitionSystem
    | .send => { Input := Bytes, PreCond := fun _ _ => True, step := fun m => ⟨Unit, sendStep F A m⟩ }
    | .rule i => (rules.get i).transition)

/-- The label of a step on traces. -/
def obs (rules : List (Rule F A)) : (transition rules).Input → TLabel
  | ⟨.random, n⟩ => .fresh n
  | ⟨.send, m⟩ => .send m
  | ⟨.rule i, inp⟩ => .rule i inp.2

/-- One side's steps on traces. Its traces are linear (`Linear`) and satisfy its restrictions
    `restr` (D101). -/
def system (rules : List (Rule F A)) (restr : ExecTrace → Prop) : DY.Equiv.Observed TLabel where
  ts := transition rules
  obs := obs rules
  good tr := Linear A tr ∧ restr tr

/-- A side's state: its trace and the environment's view of it (D291, D292). -/
abbrev State := ExecTrace × List Seen

/-- **The steps of one side.** Protocol steps (`rule`) and the attacker's random values and
    inputs change the trace; the environment's view grows only by its visible steps:
    * `fresh n`: a random value; DyLean puts it on the network, and the environment sees it;
    * `send ρ`: the attacker sends the value of `ρ` on its view (BDS15's `IN`, Tamarin's `isend`);
    * `test ρ₁ ρ₂`: the values of `ρ₁` and `ρ₂` are defined and equal (Tamarin's `IEquality`);
    * `recv`: the environment receives one pending protocol output, chosen by the side (BDS15's
      `OUT`; a step's outputs form a multiset: the label does not say which one, D292);
    * `elem ρ`: the environment takes one element of the sum `ρ`, chosen by the side
      (Tamarin's `d_union`, whose `K` fact does not say which element it is, D291);
    * `rule i hs`: rule `i` fires with its premises at handles `hs` (silent). -/
def Step (sig : Signature) (rules : List (Rule F A)) (restr : ExecTrace → Prop) :
    State → Label → State → Prop
  | (tr, vs), .fresh n, (tr', vs') =>
    (system rules restr).Step tr (.fresh n) tr' ∧ vs' = vs ++ [.net (frame tr).length]
  | (tr, vs), .send ρ, (tr', vs') =>
    ∃ m, ρ.eval sig (viewOf (frame tr) vs) = some m ∧ (system rules restr).Step tr (.send m) tr' ∧
      vs' = vs
  | (tr, vs), .test ρ₁ ρ₂, (tr', vs') =>
    tr' = tr ∧ vs' = vs ∧ (system rules restr).good tr ∧
      (ρ₁.eval sig (viewOf (frame tr) vs)).isSome ∧
      ρ₁.eval sig (viewOf (frame tr) vs) = ρ₂.eval sig (viewOf (frame tr) vs)
  | (tr, vs), .recv, (tr', vs') =>
    tr' = tr ∧ ∃ i, i < (frame tr).length ∧ Seen.net i ∉ vs ∧ vs' = vs ++ [.net i]
  | (tr, vs), .elem ρ, (tr', vs') =>
    tr' = tr ∧ ∃ x m, ρ.eval sig (viewOf (frame tr) vs) = some x ∧ m ∈ elems sig x ∧
      vs' = vs ++ [.elem m]
  | (tr, vs), .rule i hs, (tr', vs') =>
    (system rules restr).Step tr (.rule i hs) tr' ∧ vs' = vs

/-- One side as a labelled transition system: from the empty trace and an empty view, every
    step labelled. -/
def lts (sig : Signature) (rules : List (Rule F A)) (restr : ExecTrace → Prop) :
    DY.Equiv.LTS State Label where
  init := (Trace.empty, [])
  step s l s' := ∃ l', l = some l' ∧ Step sig rules restr s l' s'

/-- Statement (a), decision D90: the two sides of a bi-system, with their rules and
    restrictions, are observationally equivalent (BDS15, Definition 1), the environment seeing
    everything but protocol steps. -/
def ObservationalEquivalence (sig : Signature) (left : List (Rule F A)) (restrL : ExecTrace → Prop)
    (right : List (Rule F A)) (restrR : ExecTrace → Prop) : Prop :=
  DY.Equiv.ObsEquiv ((lts sig left restrL).hide Label.visible) ((lts sig right restrR).hide Label.visible)

/-- Notion (c), decision D90: the two sides are lockstep equivalent (the environment also sees
    which rule fires, with which premises). -/
def LockstepEquivalence (sig : Signature) (left : List (Rule F A)) (restrL : ExecTrace → Prop)
    (right : List (Rule F A)) (restrR : ExecTrace → Prop) : Prop :=
  DY.Equiv.StrongEquiv (lts sig left restrL) (lts sig right restrR)

/-- (c) implies (a). -/
theorem LockstepEquivalence.observational {sig : Signature} {left right : List (Rule F A)}
    {restrL restrR : ExecTrace → Prop} (h : LockstepEquivalence sig left restrL right restrR) :
    ObservationalEquivalence sig left restrL right restrR :=
  DY.Equiv.StrongEquiv.obsEquiv_hide h Label.visible

end System

end Tamarin.Diff
