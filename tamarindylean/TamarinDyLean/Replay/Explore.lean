/- Diagnostic companion to Replay.eval. This code only runs in the search pass.
   Certificates recheck the selected propositions without using its answers. -/
import TamarinDyLean.Replay.Semantics

namespace TamarinDyLean.Replay
open Tamarin Tamarin.Semantics DY

variable [Bytes.Def] [Bytes.Has AppF] [Bytes.Has Literal.BytesPart.Functor]
  [Bytes.Has Random.BytesPart.Functor]

private def guardsText (guards : List Formula) : String :=
  let names := guards.filterMap fun
    | .action a i => some (a.name ++ "@" ++ i.name)
    | _ => none
  if names.isEmpty then "" else " in " ++ ", ".intercalate names

/-- Follow one unknown branch of the three-valued evaluator, retaining the assignments
    it made before getting stuck. No conclusion follows from an empty candidate search. -/
private partial def explain (sig : Signature) (acts : List (Nat × LAction DFact))
    (ρ : Var → Bytes) (τ : TimepointVar → Nat) (f : Formula) : String :=
  match f with
  | .not g => explain sig acts ρ τ g
  | .and g h | .or g h | .imp g h | .iff g h =>
    explain sig acts ρ τ (if (ev sig acts ρ τ g).isNone then g else h)
  | .subterm .. => "subterm"
  | .all v g | .ex v g =>
    let universal := match f with | .all .. => true | _ => false
    let inner := if universal then (stripAll g).1 else (stripEx g).1
    let guards := if universal then allGuards g else exGuards g
    let binder := (if universal then "All " else "Ex ") ++
      (match v with | .msg x => x.name | .time i => "#" ++ i.name)
    let here := binder ++ guardsText guards
    if inner.contains v then here ++ " (shadowed)" else
    match v with
    | .msg x =>
      match guards.findSome? (msgPin sig acts ρ τ inner x) with
      | none => here ++ " (no pin)"
      | some cs =>
        let nf := decide (x ∈ g.nfVars sig)
        let check := if universal then guardAll sig nf else guardEx sig nf
        let unknown := fun b => (check b (ev sig acts (updEnv ρ x b) τ g)).isNone
        match (cs.filter (sortOk sig x.sort)).find? unknown with
        | none => here
        | some b =>
          let next := updEnv ρ x b
          binder ++ "=" ++ spthyOf b ++ guardsText guards ++ ", " ++
            (if (ev sig acts next τ g).isNone then explain sig acts next τ g
             else "normal form check")
    | .time i =>
      match guards.findSome? (timePin sig acts ρ τ inner i) with
      | none => here ++ " (no pin)"
      | some cs =>
        match cs.find? (fun n => (ev sig acts ρ (updTime τ i n) g).isNone) with
        | none => here
        | some n => binder ++ "=" ++ toString n ++ guardsText guards ++ ", " ++ explain sig acts ρ (updTime τ i n) g
  | _ => "unknown"

variable [ExecTrace.Def] [ExecTrace.Has (ProtocolEvent.TracePart.Exec (RuleInstance DFact))]

def diagnose (sig : Signature) (tr : ExecTrace) (f : Formula) : String :=
  match eval sig tr f with
  | some b => toString b
  | none => "unknown " ++ explain sig (actionsOf (A := DFact) tr) (fun _ => dflt) (fun _ => 0) f

def inspectTrace (T : Theory) (tr : ExecTrace) (targets : List Formula) : String :=
  let linear := decide ((consumptions (A := DFact) tr).map (fun c => c.2.2)).Nodup
  let events := (Tamarin.events (A := DFact) tr).map fun (_, e) =>
    e.rule ++ "|" ++ "|".intercalate ((e.actions.map fun a => match a with
      | .K m => "K(" ++ spthyOf m ++ ")"
      | .user u => showFact T u).toArray.qsort (· < ·) |>.toList)
  "\n".intercalate ([toString linear] ++ (T.restrictions.map (diagnose T.sig tr)) ++
    (targets.map (diagnose T.sig tr)) ++ events)

end TamarinDyLean.Replay
