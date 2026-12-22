import Lean

/-! Parses and elaborates generated Lean commands using the source position of the originating DSL item. -/

open Lean Elab Command

namespace Tamarin.Elab

/-- Give every node of generated syntax the (synthetic) position of the DSL item. -/
partial def setInfoRec (info : SourceInfo) : Syntax → Syntax
  | .node _ k args => .node info k (args.map (setInfoRec info))
  | .atom _ v => .atom info v
  | .ident _ raw n pre => .ident info raw n pre
  | .missing => .missing

/-- Parse and elaborate one generated command, positioned at `ref`. -/
def runCode (ref : Syntax) (code : String) : CommandElabM Unit := do
  match Parser.runParserCategory (← getEnv) `command code "<tamarin-generated>" with
  | .error e => throwErrorAt ref m!"internal error: generated code does not parse: {e}\n{code}"
  | .ok stx => withRef ref <| elabCommand (setInfoRec (SourceInfo.fromRef ref) stx)

end Tamarin.Elab
