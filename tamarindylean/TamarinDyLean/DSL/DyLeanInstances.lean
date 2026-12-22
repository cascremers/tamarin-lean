namespace Tamarin.Elab

/-- DyLean's instance, first part (after `sig`): the bytes of the theory are DyLean's literals and
    random values and the function applications of `sig` (`Tamarin.AppF`), and the attacker may
    apply every public function symbol of `sig`. -/
def bytesInstanceTexts : List String :=
  ["/-- DyLean's module name for the generic function-application node. -/\n" ++
   "abbrev App.BytesPart.Functor := Tamarin.AppF",
   "/-- The attacker may apply every public function symbol of `sig`. -/\n" ++
   "abbrev App.attackerKnows [DY.Bytes.Def] [DY.Bytes.Has Tamarin.AppF] :\n" ++
   "    DY.Bytes.AttackerKnows.Part Tamarin.AppF := Tamarin.App.attackerKnows sig",
   "#combine +toplevel into Bytes, Bytes.AttackerKnows from DY.Literal, DY.Random, App"]

/-- DyLean's instance, second part (after `Fact` and `Action`): a trace has network messages,
    random values, the state of facts (`Tamarin.LFact Fact`) and the logged rule instances
    (`Tamarin.RuleInstance Action`). -/
def traceInstanceTextFor (fact action : String) : String :=
  "#combine +toplevel into ExecTrace, Trace.BaseAttackerKnows from\n" ++
  "  DY.Network, DY.Random,\n" ++
  s!"  DY.PersistentGlobalState.State (Tamarin.LFact {fact}),\n" ++
  s!"  DY.ProtocolEvent (Tamarin.RuleInstance {action})"

end Tamarin.Elab
