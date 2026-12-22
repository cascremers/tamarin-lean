import Tamarin.Semantics.Blocked
import Tamarin.DSL.Values
import Tamarin.DSL.EncodeTheoryData
import Tamarin.DSL.GeneratedCommands
import Tamarin.DSL.ReadTheory
import Tamarin.DSL.DataOnly

/-! Elaborates the `theory` command, emitting theory data and lemma statements in the book’s trace semantics. -/

open Lean Elab Command
open Tamarin.Elab

namespace Tamarin.Elab

/-- The historical proof fixtures need their original named constructors, evaluation
    functions and rule kits. Their explicit file-local opt-in installs a consumer of
    the checked input. Imports of a fixture do not inherit that consumer. -/
abbrev FixtureEmitter := Syntax → PreparedTheory → CommandElabM Unit

initialize fixtureEmitter : EnvExtension (Option FixtureEmitter) ←
  registerEnvExtension (pure none)

/-- Optional inspection of the checked source, available only in the current file. -/
initialize inputInspector : EnvExtension (Option FixtureEmitter) ←
  registerEnvExtension (pure none)

/-- The namespace of the last theory that the `theory` command emitted in this file: a command
    after the theory can refer to it without being told its name (`#tamarin_dylean`). -/
initialize lastTheory : EnvExtension (Option Name) ← registerEnvExtension (pure none)

/-- Emit the theory data and its lemma statements in the namespace of the source theory: its
    name, followed by `tamarin.namespaceSuffix` if that is set (D414). -/
private def emitSemantics (stx : Syntax) (t : SemanticsInput) (afterEmit : CommandElabM Unit) : CommandElabM Unit := do
  let ns ← esc (identStr stx[1] ++ Tamarin.DSL.tamarin.namespaceSuffix.get (← getOptions))
  -- The DyLean correspondence is optional. Only require an encoding in the trace semantics.
  -- Prepare every declaration before opening the namespace. A theory with an
  -- unrepresentable item has no semantics interpretation, including its other lemmas.
  let rules ← t.outs.mapM fun o => do
    let some data := ruleSemantics o
      | throwErrorAt o.rule.ref m!"rule `{o.rule.name}` contains a term the syntax of the semantics cannot express"
    return (o.rule.ref, ← esc (o.leanName.getD o.rule.name), data)
  let restrictions ← t.restrictions.mapM fun r => do
    let some data := formSemantics r.φ
      | throwErrorAt r.ref m!"restriction `{r.name}` contains a formula the syntax of the semantics cannot express"
    return (r.ref, ← esc r.name, data)
  let lemmas ← t.kept.mapM fun l => do
    let some formula := formSemantics l.φ
      | throwErrorAt l.ref m!"lemma `{l.name}` contains a formula the syntax of the semantics cannot express"
    let data := lemmaSemantics l formula
    return (l.ref, ← esc l.name, data)
  -- The data-only lemmas (`DataOnly.lean`): their data, and nothing else. `lemmasInScope` has
  -- checked that the syntax of the semantics expresses their formulas.
  let dataOnly ← t.dataOnly.mapM fun d => do
    let some formula := formSemantics d.lemma.φ
      | throwErrorAt d.lemma.ref m!"lemma `{d.lemma.name}` contains a formula the syntax of the semantics cannot express"
    return (d, d.lemma.ref, ← esc d.lemma.name, lemmaSemantics d.lemma formula)
  -- The declarations of the theory's namespace: its `sig` and `deep`, `n.deep` for each rule,
  -- restriction and lemma `n`, and `n` for a lemma. Two items that would be one declaration
  -- are an error here, with the items named.
  let mut declared : List (String × String) :=
    [("sig", "the theory's signature"), ("deep", "the theory's data")]
  for (kind, items) in [("rule", rules.map fun (ref, n, _) => (ref, n)),
      ("restriction", restrictions.map fun (ref, n, _) => (ref, n)),
      ("lemma", lemmas.map fun (ref, n, _) => (ref, n)),
      ("data-only lemma", dataOnly.map fun (_, ref, n, _) => (ref, n))] do
    for (ref, n) in items do
      for d in (if kind == "lemma" then [n ++ ".deep", n] else [n ++ ".deep"]) do
        if let some (_, other) := declared.find? (·.1 == d) then
          throwErrorAt ref (m!"{kind} `{n}`: its Lean declaration `{ns}.{d}` is also that of {other}. " ++
            m!"Please rename one of them.")
        declared := declared ++ [(d, s!"{kind} `{n}`")]
  runCode stx s!"namespace {ns}"
  let theoryNs ← getCurrNamespace
  modifyEnv (lastTheory.setState · (some theoryNs))
  let fullName := s!"_root_.{theoryNs}"
  runCode stx t.sigText
  let emitData := fun (ty : String) (items : List (Syntax × String × String)) => do
    for (ref, n, data) in items do
      runCode ref s!"def {n}.deep : Tamarin.Semantics.{ty} := {data}"
    return bracketList (items.map fun (_, n, _) => s!"{fullName}.{n}.deep")
  let rs ← emitData "Rule" rules
  let fs ← emitData "Formula" restrictions
  let ls ← emitData "Lemma" lemmas
  runCode stx s!"def deep : Tamarin.Semantics.Theory := ⟨{fullName}.sig, {rs}, {fs}, {ls}⟩"
  -- A restriction on deduction actions can exclude an otherwise admissible
  -- trace. Its certificate must check those actions on the graph itself.
  unless tamarin.graphData.get (← getOptions) do
    -- Check the same predicate that the certificate proves on the full
    -- theory. No second representation of the rules or formulas is needed.
    if let some r := t.restrictions.find? (fun r => !(unsupportedAtoms r.φ).isEmpty) then
      let check := mkApp (mkConst ``Tamarin.Semantics.Theory.redundantKU) (mkConst (theoryNs.str "deep"))
      let ok ← liftTermElabM <| Meta.withTransparency .all <| Meta.isDefEq check (mkConst ``Bool.true)
      unless ok do
        throwErrorAt r.ref m!"restriction `{r.name}` uses KU without a proof that its guard is impossible"
      logWarningAt r.ref m!"restriction `{r.name}` retained with KU. Another restriction excludes its guard."
    for (ref, n, _) in lemmas do
      runCode ref s!"def {n} : Prop := Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV {fullName}.deep {fullName}.{n}.deep"
  -- A data-only lemma: its data `n.deep`, outside `deep` and without a statement, recorded for
  -- the tools (`dataOnlyLemmas`).
  for (d, ref, n, data) in dataOnly do
    runCode ref (s!"/-- Data only (D15, amended): `{d.lemma.name}` uses Tamarin's internal fact `KU`, so it " ++
      s!"is not a lemma of `{theoryNs}.deep` and has no `Holds` statement. -/\n" ++
      s!"def {n}.deep : Tamarin.Semantics.Lemma := {data}")
    let decl := (theoryNs.str d.lemma.name).str "deep"
    unless (← getEnv).contains decl do
      throwErrorAt ref m!"internal error: the data of lemma `{d.lemma.name}` is not `{decl}`"
    modifyEnv (dataOnlyExt.addEntry · { theory := theoryNs, name := d.lemma.name, decl, attrs := d.lemma.attrs })

  afterEmit
  runCode stx s!"end {ns}"

/-- The single entry point for Tamarin source, in either spelling. -/
@[command_elab Tamarin.DSL.theoryCmd] def elabTheory : CommandElab := fun stx => do
  let fixture := fixtureEmitter.getState (← getEnv)
  -- A theory that fails is not the file's last theory, nor does an earlier one stand for it.
  modifyEnv (lastTheory.setState · none)
  let inputs ← readTheoryInputs stx (if fixture.isSome then .executable else .semantics)
  if let some emit := fixture then
    return ← emit stx inputs.prepared.get
  emitSemantics stx inputs.semantics do
    if let some inspect := inputInspector.getState (← getEnv) then
      inspect stx inputs.prepared.get

end Tamarin.Elab
