/- A replay certificate for the generic DyLean model of a semantics theory. -/
import TamarinDyLean.DyLeanProof
import TamarinDyLean.Replay.Checks
import TamarinDyLean.Replay.Eval

open DY Tamarin

namespace TamarinDyLean.Replay
open Tamarin Tamarin.Semantics

variable [Bytes.Def] [Bytes.Has AppF] [Bytes.Has Literal.BytesPart.Functor]
  [Bytes.Has Random.BytesPart.Functor]

abbrev Bindings := List (Var × GTerm)

def ground (bs : Bindings) (v : Var) : GTerm := (bs.lookup v).getD (.pub "")
def env (sig : Signature) (bs : Bindings) (v : Var) : Bytes := (ground bs v).eval sig

def checkVar (sig : Signature) (bs : Bindings) (v : Var) : Bool :=
  match v.sort with
  | .msg => (ground bs v).wellSorted sig
  | .pub => isPubOf sig (env sig bs v)
  | .fresh => isFresh (env sig bs v)
  | .nat => isNat (env sig bs v)

theorem wf (sig : Signature) (r : Rule) (bs : Bindings)
    (fresh : r.frVars.Nodup) (valid : r.varsS.all (checkVar sig bs) = true) :
    r.wf sig (env sig bs) := by
  refine ⟨fresh, fun v hv => ?_⟩
  have h := List.all_eq_true.mp valid v hv
  cases hs : v.sort <;> simp only [checkVar, hs] at h ⊢
  case msg => exact GTerm.isNormal_eval sig _ h
  all_goals exact h

variable [ExecTrace.Def] [ExecTrace.Has (ProtocolEvent.TracePart.Exec (RuleInstance DFact))]

def eval (sig : Signature) (tr : ExecTrace) (f : Formula) : Option Bool :=
  ev sig (actionsOf (A := DFact) tr) (fun _ => dflt) (fun _ => 0) f

def verdict : Option Bool → String
  | some true => "true"
  | some false => "false"
  | none => "unknown"

def checkRestrictions (T : Theory) (tr : ExecTrace) : Bool :=
  T.restrictions.all fun f => eval T.sig tr f == some true

def restrictionVerdict (T : Theory) (tr : ExecTrace) : Option Bool :=
  let verdicts := T.restrictions.map (eval T.sig tr)
  if verdicts.contains (some false) then some false
  else if verdicts.contains none then none
  else some true

theorem restrictions (T : Theory) (tr : ExecTrace) (h : checkRestrictions T tr = true)
    (hd : BytesDisjoint := by constructor <;> intros <;> with_unfolding_all rfl) :
    T.restrictionsHold tr := by
  intro f hf
  exact ev_true (actionAt_iff tr) (eq_of_beq (List.all_eq_true.mp h f hf)) hd

def showFact (_T : Theory) (f : DFact) : String :=
  (if f.persistent then "!" else "") ++ f.name ++ "(" ++ ", ".intercalate (f.args.map spthyOf) ++ ")"

/-- Replay data for a single transition. Handles refer to entries of the
trace prefix, which can contain several entries per instruction. -/
inductive Instruction where
  | random
  | send (m : GTerm) (d : Deriv)
  | rule (index : Nat) (bs : Bindings) (handles : List Nat)

variable [ExecTrace.Has Network.TracePart.Exec] [ExecTrace.Has Random.TracePart.Exec]
  [ExecTrace.Has (PersistentGlobalState.State.TracePart.Exec (LFact DFact))]
  [Trace.BaseAttackerKnows.Def] [Bytes.AttackerKnows.Def]
  [Trace.BaseAttackerKnows.Has Network.TracePart.baseAttackerKnows]
  [Bytes.AttackerKnows.Has Literal.attackerKnows]

variable (T : Theory) [Bytes.AttackerKnows.Has (App.attackerKnows T.sig)]

/-- Resolve each rule by its position in the embedded theory. The subtype
carries precisely the precondition required by the transition system. -/
private def input (tr : ExecTrace) (inst : Instruction) :
    Option {i : T.transition.Input // T.transition.PreCond i tr} :=
  match inst with
  | .random => some ⟨⟨.random, 32⟩, trivial⟩
  | .send m d =>
    if h : d.value T.sig tr = some (m.eval T.sig) then
      some ⟨⟨.isend, m.eval T.sig⟩, Deriv.sound T.sig tr d _ h⟩
    else none
  | .rule n bs hs =>
    if h : n < T.rules.length then
      let r := T.rules[n]
      if hf : r.frVars.Nodup then
        if hv : r.varsS.all (checkVar T.sig bs) then by
          let i : Fin (T.rules.map (Rule.model T.sig)).length := ⟨n, by simpa using h⟩
          -- Rewrite the dependent input type and its precondition together.
          suffices {x : ((T.rules.map (Rule.model T.sig)).get i).transition.Input //
              ((T.rules.map (Rule.model T.sig)).get i).transition.PreCond x tr} by
            exact some ⟨⟨.rule i, this.val⟩, this.property⟩
          simp only [List.get_eq_getElem, i]
          rw [List.getElem_map]
          exact ⟨(env T.sig bs, hs), wf T.sig r bs hf hv⟩
        else none
      else none
    else none

private def executeFrom (tr : ExecTrace) (h : tr.Reachable T.transition) :
    List Instruction → Option {s : ExecTrace // s.Reachable T.transition}
  | [] => some ⟨tr, h⟩
  | x :: xs => do
    let i ← input T tr x
    executeFrom (runStep T.transition tr i.val) (reachable_step h i.val i.property) xs

/-- Replay in order, stopping at the first invalid instruction. -/
def execute (xs : List Instruction) := executeFrom T Trace.empty .base xs

/-- Only a successful replay can supply a trace for a certificate. -/
def checked (xs : List Instruction) (h : (execute T xs).isSome = true) :
    {s : ExecTrace // s.Reachable T.transition} :=
  -- Lean can continue evaluating declarations after reporting a failed proof
  -- of success. Keep the computation total even during error recovery.
  ⟨((execute T xs).map Subtype.val).getD Trace.empty, by
    cases he : execute T xs with
    | none => simp [he] at h
    | some s => exact s.property⟩

end TamarinDyLean.Replay
