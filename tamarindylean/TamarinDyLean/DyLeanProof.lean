/- Transfer a downstream proof about the data model to the canonical semantics proposition. -/
import TamarinDyLean.DyLean
import TamarinDyLean.SemanticsIff

open Lean Elab Command

namespace Tamarin.SemanticsIff

/-- Inside a namespace created by `#tamarin_dylean`, prove equivalence for lemmas
    satisfying the hypotheses of the existing semantics correspondence theorem. -/
elab "#tamarin_model_correspondence" : command => do
  let stx ← getRef
  let model := (← getCurrNamespace).toString
  -- Check the theory before generating model facts. A failed proof must not leave
  -- a partially elaborated theorem in the environment, even under `#guard_msgs`.
  withScope (fun sc => { sc with opts := Elab.async.set sc.opts false }) do
    let snapshot ← get
    let errors ← errorCount
    run stx "theorem fragment : theoryData.fragmentReport.1 = [] := by
      rw [Tamarin.Semantics.Theory.fragmentFailsK_eq]; decide +kernel"
    if (← errorCount) > errors then
      set snapshot
      throwErrorAt stx m!"theory outside the DyLean fragment. Inspect `{model}.theoryData.fragmentReport.1`"
    emitConfluence stx model
    if (← errorCount) > errors then
      set snapshot
      throwErrorAt stx "could not prove confluence with `equationsCheckC`. The trace semantics is still available"
  let bytesInst ← instName "DY.Bytes.AttackerKnows.Def"
  let baseInst ← instName "DY.Trace.BaseAttackerKnows.Def"
  emitAttackerIff stx model bytesInst
  emitModelFacts stx model (model ++ ".TracePart") baseInst.toString
  run stx "theorem semantics_iff (L : Tamarin.Semantics.Lemma) (mem : L ∈ theoryData.lemmas)
      (ok : L.formula.fragmentIssueK sig = none) :
      Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV theoryData L ↔ Holds L :=
    TamarinDyLean.semantics_iff_dsl theoryData bytes_disjoint confluent dylean_facts fragment L mem
      (by rwa [Tamarin.Semantics.Formula.fragmentIssue_eq])"

/-- Specialize the checked correspondence to each representable query in a corpus module. -/
elab "#tamarin_model_lemmas " src:ident : command => do
  let stx ← getRef
  let name ← resolveGlobalConstNoOverload src
  let some (.defnInfo d) := (← getEnv).find? name | throwErrorAt src "expected semantics theory data"
  let lemmas := listConsts (d.value.getArg! 3)
  let mut proven := #[]
  let mut outside := #[]
  for (c, k) in lemmas.zipIdx do
    let snapshot ← get
    let count ← errorCount
    run stx s!"example : {c}.formula.fragmentIssueK sig = none := by decide +kernel"
    if (← errorCount) > count then
      set snapshot
      outside := outside.push s!"outside {c.getPrefix}"
      continue
    let thm := c.getPrefix ++ `semantics_iff_dsl
    run stx s!"theorem _root_.{thm} : _root_.{c.getPrefix} ↔ Holds _root_.{c} := semantics_iff _ {memProof k} (by decide +kernel)"
    let axs ← liftCoreM (Lean.collectAxioms thm)
    unless axs.all (fun a => [``propext, ``Classical.choice, ``Quot.sound].contains a) do
      throwErrorAt stx m!"unexpected axioms in {thm}: {axs}"
    proven := proven.push s!"proven {thm}"
  logInfoAt stx s!"@@SEMANTICSIFF@@ {proven.size} of {lemmas.length} lemmas (standard axioms only)\n{"\n".intercalate (proven ++ outside).toList}"

end Tamarin.SemanticsIff
