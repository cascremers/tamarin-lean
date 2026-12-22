import Tamarin.DSL.Desugar

/-! Encodes checked rules, restrictions, and lemmas as Lean expressions for the semantics. -/

namespace Tamarin.Elab

/-- The sort of a message variable as data; `none` for timepoints. -/
def sortSemantics : VSort → Option String
  | .msg => some ".msg"
  | .pub => some ".pub"
  | .fresh => some ".fresh"
  | .nat => some ".nat"
  | .time => none

def varSemantics (v : TVar) : Option String := do
  return s!"⟨{v.name.quote}, {← sortSemantics v.sort}⟩"

def qvarSemantics (v : TVar) : Option String :=
  if v.sort == .time then some s!"(.time ⟨{v.name.quote}⟩)" else do
    return s!"(.msg {← varSemantics v})"

/-- A term as data (`none` if `Tamarin.Semantics.TheoryTerm` cannot express it). Tuples become
    nested `pair`s. Natural-number terms use `%1` and the binary symbol `%+`. -/
partial def termSemantics : TTerm → Option String
  | .var v => do return s!"(.var {← varSemantics v})"
  | .pubC s => some s!"(.pub {s.quote})"
  | .app "%1" [] => some s!"(.app {Semantics.BuiltinConstant.natOne.text.quote} [])"
  | .app "%+" [a, b] => do return s!"(.app {Semantics.BuiltinConstant.natPlus.text.quote} [{← termSemantics a}, {← termSemantics b}])"
  | .app "%1" _ | .app "%+" _ => none
  | .app f args => do return s!"(.app {f.quote} {bracketList (← args.mapM termSemantics)})"
  | .tuple [x] => termSemantics x
  | .tuple (x :: xs) => do return s!"(.app \"pair\" [{← termSemantics x}, {← termSemantics (.tuple xs)}])"
  | _ => none

def factSemantics (f : TFact) : Option String := do
  return s!"⟨{f.name.quote}, {f.persistent}, {bracketList (← f.args.mapM termSemantics)}⟩"

partial def formSemantics : TForm → Option String
  | .tru => some ".true"
  | .fls => some ".false"
  | .action f t => do return s!"(.action {← factSemantics f} ⟨{t.quote}⟩)"
  | .eq a b => do return s!"(.eq {← termSemantics a} {← termSemantics b})"
  | .subterm a b => do return s!"(.subterm {← termSemantics a} {← termSemantics b})"
  | .teq i j => some s!"(.teq ⟨{i.quote}⟩ ⟨{j.quote}⟩)"
  | .tless i j => some s!"(.tless ⟨{i.quote}⟩ ⟨{j.quote}⟩)"
  | .not φ => do return s!"(.not {← formSemantics φ})"
  | .and φ ψ => do return s!"(.and {← formSemantics φ} {← formSemantics ψ})"
  | .or φ ψ => do return s!"(.or {← formSemantics φ} {← formSemantics ψ})"
  | .imp φ ψ => do return s!"(.imp {← formSemantics φ} {← formSemantics ψ})"
  | .iff φ ψ => do return s!"(.iff {← formSemantics φ} {← formSemantics ψ})"
  | .all vs φ => do
    let body ← formSemantics φ
    vs.foldrM (fun v acc => do return s!"(.all {← qvarSemantics v} {acc})") body
  | .ex vs φ => do
    let body ← formSemantics φ
    vs.foldrM (fun v acc => do return s!"(.ex {← qvarSemantics v} {acc})") body
  | _ => none

/-- A rule as data. -/
def ruleSemantics (o : RuleOut) : Option String := do
  return "{ name := " ++ o.rule.name.quote ++
    ", premises := " ++ bracketList (← o.rule.prems.mapM factSemantics) ++
    ", actions := " ++ bracketList (← o.acts.mapM factSemantics) ++
    ", conclusions := " ++ bracketList (← o.rule.concs.mapM factSemantics) ++ " }"

/-- The lemma as data, with its Tamarin trace quantifier. -/
def lemmaSemantics (l : TLemma) (formula : String) : String :=
  let quantifier := match l.traceQuantifier with
    | .allTraces => ".allTraces"
    | .existsTrace => ".existsTrace"
  s!"\{ name := {l.name.quote}, traceQuantifier := {quantifier}, formula := {formula} }"

end Tamarin.Elab
