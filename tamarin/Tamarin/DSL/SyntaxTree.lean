import Tamarin.DSL.Grammar
import Tamarin.Semantics.FormulaSyntax

/-! Defines the DSL’s syntax tree and reads terms, facts, and formulas from Lean parser syntax into that tree. -/

open Lean Elab Command

namespace Tamarin.Elab

/-! ## A small Tamarin syntax tree -/

/-- The trace semantics or the archived executable proof fixtures. -/
inductive TheoryTarget where
  | semantics | executable
  deriving BEq

inductive VSort where
  | msg | pub | fresh | nat | time
  deriving BEq, Repr, Inhabited

def VSort.pre : VSort → String
  | .msg => "" | .pub => "$" | .fresh => "~" | .nat => "%" | .time => "#"

structure TVar where
  name : String
  sort : VSort
  deriving BEq, Repr, Inhabited

inductive TTerm where
  | var (v : TVar)
  | ident (s : String)
  | pubC (s : String)
  | freshC (s : String)
  | app (f : String) (args : List TTerm)
  | tuple (args : List TTerm)
  | exp (a b : TTerm)
  /-- A reference to the `let` definition `rule.name σ fr` of a rule (D79; Lean names). -/
  | letRef (rule name : String)
  deriving Repr, Inhabited

structure TFact where
  name : String
  persistent : Bool
  args : List TTerm
  deriving Repr, Inhabited

inductive TForm where
  | tru | fls
  | action (f : TFact) (t : String)
  | pred (f : TFact)
  | eq (a b : TTerm)
  | teq (i j : String)
  | tless (i j : String)
  | last (i : String)
  | subterm (a b : TTerm)
  | not (φ : TForm)
  | and (φ ψ : TForm)
  | or (φ ψ : TForm)
  | imp (φ ψ : TForm)
  | iff (φ ψ : TForm)
  | all (vs : List TVar) (φ : TForm)
  | ex (vs : List TVar) (φ : TForm)
  deriving Repr, Inhabited

inductive TAct where
  | fact (f : TFact)
  | restrict (φ : TForm)
  deriving Inhabited

structure FunInfo where
  name : String
  arity : Nat
  priv : Bool := false
  deriving Inhabited

structure TRule where
  name : String
  ref : Syntax
  lets : List (String × TTerm)
  prems : List TFact
  acts : List TAct
  concs : List TFact
  /-- An explicit variant: the rule it is a variant of (design document §14, item 35). -/
  variantOf : Option String := none

def _root_.Tamarin.Semantics.TraceQuantifier.keyword : Semantics.TraceQuantifier → String
  | .allTraces => "all-traces"
  | .existsTrace => "exists-trace"

structure TLemma where
  name : String
  ref : Syntax
  attrs : List String
  traceQuantifier : Semantics.TraceQuantifier
  φ : TForm

structure TRestriction where
  name : String
  ref : Syntax
  φ : TForm
  /-- Diff mode: `[left]` (`some true`), `[right]` (`some false`), or both sides (`none`). -/
  side : Option Bool := none

/-! ## Reading syntax -/

def identStr (stx : Syntax) : String := stx.getId.toString (escape := false)

def antiquotIdent? (stx : Syntax) : Option String :=
  if stx.isAntiquot then
    let t := stx.getAntiquotTerm
    if t.isIdent then some (identStr t) else none
  else none

/-- The function symbol of a binary operator: `*` (Diffie-Hellman), `XOR` and `⊕` (exclusive or),
    `+` and `++` (multisets), `%+` (natural numbers, the DSL's symbol `%+`). -/
def binOp? (k : SyntaxNodeKind) : Option String :=
  if k == ``Tamarin.DSL.tMult then some "mult"
  else if k == ``Tamarin.DSL.tNatPlus then some "%+"
  else if k == ``Tamarin.DSL.tXor || k == ``Tamarin.DSL.tXor2 then some "xor"
  else if k == ``Tamarin.DSL.tUnion || k == ``Tamarin.DSL.tUnion2 then some "union"
  else none

/-- A variable of sort `s` named `x`, as a term. Tamarin reads `%1` and `1:nat` as the natural
    number one before it reads a variable (the DSL's symbol `%1`), and `1` as the unit of
    Diffie-Hellman exponents (the name `1`, which `desugar` reads so). -/
def varTerm (x : String) (s : VSort) : TTerm :=
  if x == "1" && s == .nat then .app "%1" []
  else if s == .msg then .ident x
  else .var ⟨x, s⟩

/-- The sort of Tamarin's sorted variable `x:s`. -/
def sortOf (s : Syntax) : CommandElabM VSort :=
  match identStr s with
  | "msg" => pure .msg | "fresh" => pure .fresh | "pub" => pure .pub | "nat" => pure .nat
  | "node" => pure .time
  | x => throwErrorAt s s!"unknown sort `{x}` (Tamarin's sorts are msg, fresh, pub, nat and node)"

/-- Tamarin's sorted variable `x:s` as a term: `x:msg` is `x`, `x:fresh` is `~x`,
    `x:pub` is `$x`, `x:nat` is `%x` and `x:node` is `#x`. -/
def sortedTerm (stx : Syntax) : CommandElabM TTerm := do
  let s ← sortOf stx[2]
  -- `1` is Tamarin's literal, so `1:pub` is not a variable for it (a parse error there).
  if identStr stx[0] == "1" && s != .nat then
    throwErrorAt stx "`1` is a literal, not a variable: the only sorted `1` is `1:nat`"
  return varTerm (identStr stx[0]) s

/-- `1` is Tamarin's literal wherever a term is read, so a `let`, a macro or a predicate cannot
    bind it: Tamarin accepts `let 1 = t` and never uses it; here it would replace the literal. -/
def checkBinderNotOne (stx : Syntax) (x : String) : CommandElabM Unit := do
  if x == "1" then
    throwErrorAt stx "`1` is a literal, not a variable: it cannot be bound here"

partial def parseTerm (stx : Syntax) : CommandElabM TTerm := do
  if let some x := antiquotIdent? stx then return .var ⟨x, .pub⟩
  let k := stx.getKind
  if k == ``Tamarin.DSL.tVar then return .ident (identStr stx[0])
  if k == ``Tamarin.DSL.tPub then return .var ⟨identStr stx[1], .pub⟩
  if k == ``Tamarin.DSL.tFresh then return .var ⟨identStr stx[1], .fresh⟩
  if k == ``Tamarin.DSL.tNat then return varTerm (identStr stx[1]) .nat
  if k == ``Tamarin.DSL.tConst then return .pubC (Tamarin.DSL.Lex.nameOfLit (stx[0].isStrLit?.getD ""))
  if k == ``Tamarin.DSL.tFreshConst then return .freshC (Tamarin.DSL.Lex.nameOfLit (stx[1].isStrLit?.getD ""))
  if k == ``Tamarin.DSL.tApp then return .app (identStr stx[0]) (← stx[2].getSepArgs.toList.mapM parseTerm)
  if k == ``Tamarin.DSL.tCurly then
    -- Tamarin's `f{a, b}k` is `f(<a, b>, k)`.
    let inner ← stx[2].getSepArgs.toList.mapM parseTerm
    let key ← parseTerm stx[4]
    let first := match inner with
      | [x] => x
      | xs => .tuple xs
    return .app (identStr stx[0]) [first, key]
  if k == ``Tamarin.DSL.tTuple || k == ``Tamarin.DSL.tTupleA then
    return .tuple (← stx[1].getSepArgs.toList.mapM parseTerm)
  if k == ``Tamarin.DSL.tExp then return .exp (← parseTerm stx[0]) (← parseTerm stx[2])
  if let some f := binOp? k then return .app f [← parseTerm stx[0], ← parseTerm stx[2]]
  if k == ``Tamarin.DSL.tParen then return (← parseTerm stx[1])
  if k == ``Tamarin.DSL.tTime then return .var ⟨identStr stx[1], .time⟩
  if k == ``Tamarin.DSL.tSorted then return ← sortedTerm stx
  throwErrorAt stx "unsupported term syntax"

/-- Tamarin's special facts. Its parser (`mkProtoFact`, `Theory/Text/Parser/Fact.hs`) recognises
    six names in any capitalisation (after the upper-case first letter that it requires of every
    fact name, and the DSL does not), ignores a `!` (except `!Fr`, an error) and requires one
    argument: `!Out(m)` and `OUT(m)`
    are both `Out(m)`, and `DED(m)` is `Ded(m)` (Tamarin's own name for a logged deduction; here
    an ordinary fact, with Tamarin's spelling of it, D333). This is the one place where the
    reader normalises `!KU(m)` and `KU(m)` (one fact for Tamarin) to the non-persistent action
    `KU(m)` of the certificate checker (`parseFact`; data-only lemmas, D15 amended). -/
def specialFact? (name : String) : Option String :=
  match name.toUpper with
  | "OUT" => some "Out" | "IN" => some "In" | "FR" => some "Fr"
  | "KU" => some "KU" | "KD" => some "KD" | "DED" => some "Ded"
  | _ => none

def parseFact (stx : Syntax) : CommandElabM TFact := do
  let k := stx.getKind
  let (name, persistent, args) ←
    if k == ``Tamarin.DSL.fLin then
      pure (identStr stx[0], false, ← stx[2].getSepArgs.toList.mapM parseTerm)
    else if k == ``Tamarin.DSL.fPers then
      pure (identStr stx[1], true, ← stx[3].getSepArgs.toList.mapM parseTerm)
    else throwErrorAt stx "unsupported fact syntax"
  match specialFact? name with
  | some "Fr" =>
    if persistent then throwErrorAt stx "fresh facts cannot be persistent"
    unless args.length == 1 do
      throwErrorAt stx m!"fact `{name}` used with arity {args.length} instead of arity one"
    return { name := "Fr", persistent := false, args }
  | some special =>
    -- as Tamarin's parser (`singleTerm`)
    unless args.length == 1 do
      throwErrorAt stx m!"fact `{name}` used with arity {args.length} instead of arity one"
    return { name := special, persistent := false, args }
  | none => return { name, persistent, args }

def parseTime (stx : Syntax) : CommandElabM String := do
  let k := stx.getKind
  if k == ``Tamarin.DSL.timeHash then return identStr stx[1]
  if k == ``Tamarin.DSL.timePlain then return identStr stx[0]
  throwErrorAt stx "expected a timepoint"

def parseQVar (stx : Syntax) : CommandElabM TVar := do
  if let some x := antiquotIdent? stx then return ⟨x, .pub⟩
  let k := stx.getKind
  if k == ``Tamarin.DSL.qMsg then return ⟨identStr stx[0], .msg⟩
  if k == ``Tamarin.DSL.qTime then return ⟨identStr stx[1], .time⟩
  if k == ``Tamarin.DSL.qFresh then return ⟨identStr stx[1], .fresh⟩
  if k == ``Tamarin.DSL.qPub then return ⟨identStr stx[1], .pub⟩
  if k == ``Tamarin.DSL.qNat then return ⟨identStr stx[1], .nat⟩
  if k == ``Tamarin.DSL.qSorted then return ⟨identStr stx[0], ← sortOf stx[2]⟩
  throwErrorAt stx "unsupported quantified variable"

/-- Tamarin's `#i = j` is an equality of timepoints (the DSL's `#i = #j`), and
    `i = #j` is read as one here too. For Tamarin 1.13.0 the latter is a parse error, and
    `i = j` is an equality of two message variables: its parser tries an equality of terms
    before one of timepoints (`blatom`, `Theory/Text/Parser/Formula.hs`;
    `docs/tamarin-wellformedness.md`, row 4.1). -/
def timeEq? (stx : Syntax) : Option (String × String) :=
  let plainTime := fun (a b : Syntax) =>
    a.getKind == ``Tamarin.DSL.tVar && b.getKind == ``Tamarin.DSL.tTime
  if plainTime stx[0] stx[2] then some (identStr stx[0][0], identStr stx[2][1])
  else if plainTime stx[2] stx[0] then some (identStr stx[0][1], identStr stx[2][0])
  else none

/-- `operand`: `stx` is the operand of a `not` (where Tamarin has read its negation). -/
partial def parseForm (stx : Syntax) (operand := false) : CommandElabM TForm := do
  if stx.getKind == choiceKind then
    -- `#i = #j` is both a timepoint and a term equality (`#t` is a term for predicates).
    return ← parseForm ((stx.getArgs.find? (·.getKind == ``Tamarin.DSL.fmTimeEq)).getD stx[0]) operand
  -- Tamarin's `not` is a symbol without a word boundary, and Tamarin tries it before an atom
  -- (`negation` in `Theory/Text/Parser/Formula.hs`): where a formula may start with `not`, a
  -- name `note` is `not e`. The reader's tokens are whole names, so it cannot read it so.
  unless operand do
    if let some h := stx.getHead? then
      let w := if h.isIdent then h.getId.toString (escape := false) else ""
      if w.startsWith "not" && w.length > 3 then
        throwErrorAt h (m!"`{w}` at the start of a formula: Tamarin reads it as `not {w.drop 3}` " ++
          m!"(its `not` needs no space after it). Write `not ` and a space, or rename `{w}`")
  match stx.getKind with
  | ``Tamarin.DSL.fmAction => return .action (← parseFact stx[0]) (← parseTime stx[2])
  | ``Tamarin.DSL.fmPred => return .pred (← parseFact stx[0])
  | ``Tamarin.DSL.fmEq =>
    match timeEq? stx with
    | some (i, j) => return .teq i j
    | none => return .eq (← parseTerm stx[0]) (← parseTerm stx[2])
  | ``Tamarin.DSL.fmEqAnti =>
    match antiquotIdent? stx[0] with
    | some x => return .eq (.var ⟨x, .pub⟩) (← parseTerm stx[2])
    | none => throwErrorAt stx[0] "expected a term on the left of `=`"
  | ``Tamarin.DSL.fmTimeEq => return .teq (identStr stx[1]) (identStr stx[4])
  | ``Tamarin.DSL.fmLess => return .tless (← parseTime stx[0]) (← parseTime stx[2])
  | ``Tamarin.DSL.fmSubterm => return .subterm (← parseTerm stx[0]) (← parseTerm stx[3])
  | ``Tamarin.DSL.fmSubtermU => return .subterm (← parseTerm stx[0]) (← parseTerm stx[2])
  | ``Tamarin.DSL.fmLast => return .last (← parseTime stx[2])
  | ``Tamarin.DSL.fmTrue => return .tru
  | ``Tamarin.DSL.fmFalse => return .fls
  | ``Tamarin.DSL.fmTF =>
    match identStr stx[0] with
    | "T" => return .tru
    | "F" => return .fls
    | x => throwErrorAt stx s!"`{x}` is not a formula (only `T` and `F` are)"
  | ``Tamarin.DSL.fmParen => parseForm stx[1]
  | ``Tamarin.DSL.fmNot | ``Tamarin.DSL.fmNot' => return .not (← parseForm stx[1] (operand := true))
  | ``Tamarin.DSL.fmAnd | ``Tamarin.DSL.fmAnd' => return .and (← parseForm stx[0]) (← parseForm stx[2])
  | ``Tamarin.DSL.fmOr | ``Tamarin.DSL.fmOr' => return .or (← parseForm stx[0]) (← parseForm stx[2])
  | ``Tamarin.DSL.fmImp | ``Tamarin.DSL.fmImp' => return .imp (← parseForm stx[0]) (← parseForm stx[2])
  | ``Tamarin.DSL.fmIff | ``Tamarin.DSL.fmIff' => return .iff (← parseForm stx[0]) (← parseForm stx[2])
  | ``Tamarin.DSL.fmAll | ``Tamarin.DSL.fmAll' =>
    return .all (← stx[1].getArgs.toList.mapM parseQVar) (← parseForm stx[3])
  | ``Tamarin.DSL.fmEx | ``Tamarin.DSL.fmEx' =>
    return .ex (← stx[1].getArgs.toList.mapM parseQVar) (← parseForm stx[3])
  | _ => throwErrorAt stx "unsupported formula syntax"

def parseAttrs (stx : Syntax) : List String :=
  -- `stx` is the optional `[ attr, … ]` node.
  let list := if stx.getNumArgs == 3 then stx[1] else if stx.getNumArgs == 1 then stx[0][1] else Syntax.missing
  list.getSepArgs.toList.map fun a =>
    if a.getKind == ``Tamarin.DSL.attrVal then s!"{identStr a[0]}={identStr a[2]}"
    else if a.getKind == ``Tamarin.DSL.attrPrivate then "private"
    else identStr a[0]

end Tamarin.Elab
