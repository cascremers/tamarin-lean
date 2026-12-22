/- Derive a DyLean transition system from a previously elaborated semantics theory. -/
import Tamarin.DSL
import TamarinDyLean.DSL.DyLeanInstances
import TamarinDyLean.Semantics.ModelOfData

open Lean Elab Command

namespace Tamarin.Elab

/-- Derive the byte and trace instances, transition system and lemma interpretation in a
    fresh namespace. The source may be any imported declaration of type `Semantics.Theory`. -/
def deriveDyLean (theoryName : Name) (ns : String) : CommandElabM Unit := do
  let ref ← getRef
  let src := s!"_root_.{theoryName}"
  runCode ref s!"namespace {ns}"
  runCode ref s!"def theoryData : Tamarin.Semantics.Theory := {src}"
  runCode ref "abbrev sig := theoryData.sig"
  for decl in bytesInstanceTexts do runCode ref decl
  runCode ref (traceInstanceTextFor "TamarinDyLean.DFact" "TamarinDyLean.DFact")
  runCode ref "def transition : DY.TransitionSystem := theoryData.transition"
  runCode ref "def Holds (L : Tamarin.Semantics.Lemma) : Prop := TamarinDyLean.DSL.Holds theoryData L"
  runCode ref s!"end {ns}"

elab "#tamarin_dylean " theoryId:ident " as " model:ident : command => do
  deriveDyLean (← resolveGlobalConstNoOverload theoryId) model.getId.toString

/-- The model of the theory `T` that the `theory` command last read in this file, as `T.DyLean`
    (what `spthy2lean convert --dylean` appends: it does not know the theory's name). -/
elab "#tamarin_dylean" : command => do
  let some t := Tamarin.Elab.lastTheory.getState (← getEnv)
    | throwError "#tamarin_dylean: this file has no theory"
  -- `namespace` is relative to the current namespace, in which the theory's is.
  let rel := t.replacePrefix (← getCurrNamespace) .anonymous
  deriveDyLean (t ++ `deep) s!"{rel}.DyLean"

end Tamarin.Elab
