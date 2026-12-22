/- Translation-validation output for the ordinary semantics input.

   `#tamarin_inspect_input`, before a theory, makes the `theory` command print what a tool needs
   of the theory, each part as one message that starts with a mark: the theory's Lean name and
   whether it is a bi-system (`@@THEORY@@`), its signature and its desugared rules in Tamarin's
   syntax (`@@SIGNATURE@@`, `@@MSR@@`), the fields of its rules (`@@FIELDS@@`), their Lean names
   (`@@RULES@@`), the user symbols that it renames (`@@RENAMES@@`) and its place in the semantics
   fragment (`@@SEMANTICS@@`). So a tool does not read the spthy text itself to find the theory's
   name, and nothing outside Lean rewrites a theory (`spthy2lean/source.py`).
   `#tamarin_inspect_mode`, after a theory that did not elaborate, prints whether it is a
   bi-system (`@@MODE@@`), if the `theory` command got as far as knowing it. -/
import Tamarin.DSL
import TamarinShared.Correspondence.Fragment

open Lean Elab Command
open Tamarin.Elab

namespace Tamarin.Elab

private def inspectInput (ref : Syntax) (t : InspectionInput) : CommandElabM Unit := do
  -- The inspector runs in the theory's namespace, after its declarations.
  let ns := (← getCurrNamespace).toString
  logInfoAt ref s!"@@THEORY@@\n{ns}\n{t.diffMode}"
  -- Compare the parent and every member under their original names. Only the
  -- first member emits the group. The fields and indices below use members.
  let rules := t.outs.map fun o =>
    String.join (o.restrictions.map (restrictionMsr · none)) ++
      (if o.rule.variantOf.isNone then o.msr ++ "\n\n" else
        match t.variantMsr.lookup (o.leanName.getD o.rule.name) with
        | some block => block ++ "\n\n"
        | none => "")
  let restrictions := t.globalRestrs.map (restrictionMsr · none)
  let lemmas := t.lemmas.map fun l => lemmaMsr l l.attrs (t.omitted.contains l.name) false
  let msr := s!"theory {identStr ref[1]} begin\n\n" ++ t.msrHead ++
    String.join (rules ++ restrictions ++ lemmas) ++ "end"
  logInfoAt ref s!"@@MSR@@\n{msr}"
  let mut fields := #[]
  let mut info := #[]
  for o in t.outs do
    -- the rule's Lean name: a rule that shares its name with a lemma or a restriction is renamed
    -- (`RuleOut.leanName`, `Tamarin/DSL/ReadTheory.lean`)
    info := info.push s!"{← esc (o.leanName.getD o.rule.name)}\tfalse"
    for (v, n) in ← ruleFieldsOf o do
      fields := fields.push s!"{o.leanName.getD o.rule.name}\t{n}\t{v.sort.pre}{v.name}"
  logInfoAt ref s!"@@FIELDS@@\n{"\n".intercalate fields.toList}"
  logInfoAt ref s!"@@RULES@@\n{"\n".intercalate info.toList}"
  logInfoAt ref s!"@@RENAMES@@\n{"\n".intercalate (t.renames.map fun (a, b) => a ++ "\t" ++ b)}"
  runCode ref "#eval IO.println (\"@@SIGNATURE@@\\n\" ++ sig.spthy)"
  runCode ref "#eval IO.println (\"@@SEMANTICS@@\\n\" ++ deep.fragmentSummary deep.lemmas.length [])"

elab "#tamarin_inspect_input" : command =>
  modifyEnv fun env => inputInspector.setState env (some fun ref t => inspectInput ref t.inspectionInput)

/-- For a theory that did not elaborate: whether it is a bi-system. -/
elab "#tamarin_inspect_mode" : command => do
  if let some diff := theoryModeExt.getState (← getEnv) then logInfo s!"@@MODE@@\n{diff}"

end Tamarin.Elab
