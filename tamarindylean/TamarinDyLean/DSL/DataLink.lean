/-
  Definitions with which the `theory` command ties a theory's own types to the model of the
  theory as data (`Semantics/ModelOfData.lean`). They are not part of what a theory means: the
  statements that use them are the evidence that the generated definitions and the data agree.

  The `theory` command generates, for each theory, the inductive types `Fact` and `Action`
  (one constructor per fact or action symbol and arity), while the model of the theory as data
  has one type for both, `DFact` (a name, a multiplicity and a list of values). The generated
  `Action.toSemantics` writes an action as a `DFact`, and
  * `Action.ofSemantics? := guardBy Action.toSemantics Action.decode?` reads a `DFact` back (D223):
    `guardBy` keeps the decoder's answer only if it encodes back to the fact, so that
    `Action.ofSemantics?` only answers with a preimage under `Action.toSemantics`, whatever the decoder
    does (`guardBy_enc`), and answers for `Action.toSemantics a` if the decoder does
    (`guardBy_of_dec`);
  * `actAtVia Action.ofSemantics? tr` is `ActionAt tr` read through `Action.ofSemantics?`: with it, the
    formula of the data (`Formula.dsl`) speaks about the theory's own actions, and the
    generated `L.deep_iff` states, for each lemma or restriction `L`, that the generated
    formula is equivalent to the formula of the data.

  For rules, the corresponding statement is `Rule.AgreesE` (`Semantics/RuleOfData.lean`).
-/
import TamarinDyLean.Semantics.RuleOfData

namespace TamarinDyLean
open Tamarin Tamarin.Semantics

open DY

/-! ## The actions of a generated theory, read from the model's -/

section Actions

variable [Bytes.Def] [Bytes.Has AppF]
variable [Bytes.Has Literal.BytesPart.Functor] [Bytes.Has Random.BytesPart.Functor]
variable [ExecTrace.Def] {A : Type} [ExecTrace.Has (ProtocolEvent.TracePart.Exec (RuleInstance A))]

/-- The action atoms of a generated theory, read through its `Action.ofSemantics?`. -/
def actAtVia (ofSemantics? : DFact → Option A) (tr : ExecTrace) (i : Nat) : LAction DFact → Prop
  | .K m => ActionAt (A := A) tr i (.K m)
  | .user f => match ofSemantics? f with
    | some a => ActionAt tr i (.user a)
    | none => False

end Actions

/-! ## Decoders guarded by their encoding -/

section Guard

/-- A decoder guarded by its encoding (decision D223): the value that `dec` reads from `f`,
    kept only if it encodes back to `f`. A generated theory's `Action.ofSemantics?` is
    `guardBy Action.toSemantics Action.decode?`, so it only answers with a preimage of the fact under
    `Action.toSemantics` (`guardBy_enc`), whatever the decoder does: `Action.toSemantics_ofSemantics` needs no
    case analysis over the theory's actions. -/
def guardBy {F A : Type} [DecidableEq F] (enc : A → F) (dec : F → Option A) (f : F) : Option A :=
  match dec f with
  | some a => if enc a = f then some a else none
  | none => none

theorem guardBy_enc {F A : Type} [DecidableEq F] {enc : A → F} {dec : F → Option A} {f : F}
    {a : A} (h : guardBy enc dec f = some a) : enc a = f := by
  unfold guardBy at h
  split at h
  · split at h
    · cases h; assumption
    · cases h
  · cases h

theorem guardBy_of_dec {F A : Type} [DecidableEq F] {enc : A → F} {dec : F → Option A} {a : A}
    (h : dec (enc a) = some a) : guardBy enc dec (enc a) = some a := by
  simp [guardBy, h]

end Guard

/-! ## The sample test of rules (decision D34), no longer generated

  Before D229, the `theory` command tested each generated rule against the model of its data
  on one sample instantiation (`#guard ruleAgrees …`). Rules are now derived from their data
  and the agreement is proven for all instantiations (`R.agrees : Rule.AgreesE …`), so nothing
  on this branch uses these three definitions. They are kept because the `theory` command of
  the unmerged branches (certify, s5, spdm2, tls13-eku) still emits the test; delete them once
  those branches have taken over D229. -/

section Testing

variable [Bytes.Def] [Bytes.Has AppF]
variable [Bytes.Has Literal.BytesPart.Functor] [Bytes.Has Random.BytesPart.Functor]

/-- A sample value for each variable: distinct variables get distinct public names. -/
def sampleVal (v : Var) : Bytes :=
  Tamarin.pub ((match v.sort with | .msg => "" | .fresh => "~" | .pub => "$" | .nat => "%") ++ v.name)

/-- Sample fresh values. -/
def sampleFresh (n : Nat) : Vector Bytes n := Vector.ofFn fun i => freshValue (1000 + i.val)

/-- A generated rule agrees with the model on the instantiations `σ` and `σ'` and the
    sample fresh values: same name, number of fresh values, premises, actions,
    conclusions and outputs (facts and actions compared as `DFact`). -/
def ruleAgrees {F A : Type} (fF : F → DFact) (fA : A → DFact) (r : Tamarin.Rule F A)
    (m : Tamarin.Rule DFact DFact) (σ : r.Vars) (σ' : m.Vars) : Bool :=
  r.name == m.name && r.nFresh == m.nFresh &&
  ((r.prems σ (sampleFresh _)).map (Prem.map fF) == m.prems σ' (sampleFresh _)) &&
  ((r.actions σ (sampleFresh _)).map fA == m.actions σ' (sampleFresh _)) &&
  ((r.concs σ (sampleFresh _)).map fF == m.concs σ' (sampleFresh _)) &&
  (r.outs σ (sampleFresh _) == m.outs σ' (sampleFresh _))

end Testing

end TamarinDyLean
