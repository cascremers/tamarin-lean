/-
  The `theory` command, part 9 of 13: the readable forms `tamarin_rule`, `tamarin_lemma` and
  `tamarin_restriction` (D78). Printing and reading back; no meaning is decided here.

  The `theory` command does not elaborate the text of `DSL/Emit.lean` directly. It writes each
  desugared rule, lemma and restriction as a readable command (syntax and meaning:
  `TamarinDyLean/DSL/Notation.lean`), which `#tamarin_expand T` shows, and elaborates that
  command. The command reads its syntax back into a `RuleOut` (`TLemma`, `TRestriction`) and
  elaborates the text that `ruleCode` (`lemmaCode`, `restrictionCode`) of `DSL/Emit.lean` gives
  for it. Before that, the `theory` command checks for every item that reading its readable
  form back gives the item's own text, character for character (`ruleCompactChecked`,
  `compactChecked`): so what is elaborated is the text of `DSL/Emit.lean` for the desugared
  item, and the readable form is a faithful display of it.

  * Printing: `termCompact`, `factCompact`, `ruleCompact`; `formFlat`, `formLay`,
    `lemmaCompact`, `restrictionCompact`.
  * Reading back: `ruleTermOf`, `ruleFactOf`, `ruleOutOf`; `qvarOf`, `formOf`, `lemmaOf`,
    `restrictionOf`.
  * The commands: `elabRuleCmd`, `elabLemmaCmd`, `elabRestrictionCmd`.
-/
import TamarinDyLean.DSL.Notation
import TamarinDyLean.DSL.Emit

open Lean Elab Command

namespace Tamarin.Elab

/-! ## The readable form of a rule (D78)

  The `theory` command writes each desugared rule as a `tamarin_rule` command (syntax and
  meaning: `TamarinDyLean/DSL/Notation.lean`). That command reads its syntax back into a
  `RuleOut` and elaborates the commands of `ruleCode` (`DSL/Emit.lean`: the `structure`, the fresh values,
  the `let` definitions and the `def`). The `theory` command checks, for every rule, that these
  are the rule's own `ruleCode` commands, character for character. -/

/-- A Lean identifier for a function or fact name applied as `f(…)`: escaped also if `f(` is a
    token (Lean's `Std.Time` declares `time(` and `date(`, for example). -/
def escCall (s : String) : CommandElabM String := do
  if (Parser.getTokenTable (← getEnv)).find? (s ++ "(") |>.isSome then return s!"«{s}»" else esc s

def isExpTerm : TTerm → Bool
  | .app "exp" [_, _] => true
  | _ => false

/-- A resolved term in the notation of `Tamarin.Notation`. -/
partial def termCompact : TTerm → CommandElabM String
  | .var v => do
    let n ← esc v.name
    return match v.sort with
      | .fresh => "~" ++ n
      | .pub => "$" ++ n
      | .nat => "%" ++ n
      | _ => n
  | .pubC s => return s.quote
  | .app "%1" [] => return "%1"
  | .app "%+" [a, b] => do
    -- Left-associative: a sum on the right needs parentheses.
    let y ← termCompact b
    let y := match b with | .app "%+" _ => s!"({y})" | _ => y
    return s!"{← termCompact a} %+ {y}"
  | .app "exp" [a, b] => do
    let x ← termCompact a
    let y ← termCompact b
    let x := if isExpTerm a then s!"({x})" else x
    let y := if isExpTerm b then s!"({y})" else y
    return s!"{x} ^ₜ {y}"
  | .app f args => return s!"{← escCall f}({", ".intercalate (← args.mapM termCompact)})"
  | .tuple ts => return s!"⟪{", ".intercalate (← ts.mapM termCompact)}⟫"
  | .letRef _ n => return n
  | t => throwError m!"internal error: the unresolved term `{termMsr t}` in a rule"

def factCompact (f : TFact) : CommandElabM String := do
  return s!"{if f.persistent then "!" else ""}{← escCall f.name}({", ".intercalate (← f.args.mapM termCompact)})"

/-- `  label [ a, b ]`, or one item per line if that is too long. -/
def listCompact (label : String) (items : List String) : String :=
  let head := s!"  {label}{String.ofList (List.replicate (8 - label.length) ' ')}["
  if items.isEmpty then head ++ "]" else
    let line := s!"{head} {", ".intercalate items} ]"
    if line.length ≤ 100 then line
    else s!"{head} " ++ (",\n" ++ String.ofList (List.replicate (head.length + 1) ' ')).intercalate items ++ " ]"

/-- The rule as a `tamarin_rule` command: its `let` definitions under their Lean names (D79:
    primed where a name is taken), and its facts referring to them. -/
def ruleCompact (o : RuleOut) (fields : List (TVar × String)) : CommandElabM String := do
  let (prems, acts, concs) := o.code
  let mut out := s!"tamarin_rule {← esc o.rule.name} ({" ".intercalate (← o.vars.mapM (termCompact ∘ .var))})\n"
  let renamed ← fields.filterM fun (v, n) => return n != (← esc v.name)
  unless renamed.isEmpty do
    out := out ++ s!"  -- the fields of `{← esc o.rule.name}.Vars` for " ++
      ", ".intercalate (renamed.map fun (v, _) => s!"`{v.sort.pre}{v.name}`") ++ " are " ++
      ", ".intercalate (renamed.map fun (_, n) => s!"`{n}`") ++ "\n"
  for (d, t) in o.letDefs do
    out := out ++ s!"  let {d} := {← termCompact t}\n"
  let normal ← o.normal.mapM termCompact
  return out ++ listCompact "prems" (← prems.mapM factCompact) ++ "\n" ++
    listCompact "actions" (← acts.mapM factCompact) ++ "\n" ++
    listCompact "concs" (← concs.mapM factCompact) ++
    (if normal.isEmpty then "" else "\n" ++ listCompact "normal" normal)

/-- A message in the body of `tamarin_rule` (or of a formula); `lets` are the (escaped) names
    of the rule `rn`'s `let` definitions so far. -/
partial def ruleTermOf (lets : List String) (rn : String) (stx : Syntax) : CommandElabM TTerm := do
  if let some x := antiquotIdent? stx then return .var ⟨x, .pub⟩
  if let some s := stx.isStrLit? then return .pubC s
  let k := stx.getKind
  if k == ``Tamarin.Notation.msgFresh then return .var ⟨identStr stx[1], .fresh⟩
  if k == ``Tamarin.Notation.msgNat then return .var ⟨identStr stx[1], .nat⟩
  if k == ``Tamarin.Notation.msgNatOne then return .app "%1" []
  if k == ``Tamarin.Notation.msgNatPlus then
    return .app "%+" [← ruleTermOf lets rn stx[0], ← ruleTermOf lets rn stx[2]]
  if k == ``Tamarin.Notation.msgApp then
    return .app (identStr stx[0]) (← stx[2].getSepArgs.toList.mapM (ruleTermOf lets rn))
  if k == ``Tamarin.Notation.msgTuple then
    return .tuple (← stx[1].getSepArgs.toList.mapM (ruleTermOf lets rn))
  if k == ``Tamarin.Notation.msgExp then
    return .app "exp" [← ruleTermOf lets rn stx[0], ← ruleTermOf lets rn stx[2]]
  if k == ``Lean.Parser.Term.paren then return ← ruleTermOf lets rn stx[1]
  if stx.isIdent then
    let x ← esc (identStr stx)
    if lets.contains x then return .letRef rn x
    return .var ⟨identStr stx, .msg⟩
  throwErrorAt stx "expected a message: `x`, `~x`, `$x`, `\"c\"`, `f(…)`, `⟪…⟫` or `a ^ₜ e`"

def ruleFactOf (lets : List String) (rn : String) (stx : Syntax) : CommandElabM TFact := do
  let k := stx.getKind
  let (name, persistent, args) ←
    if k == ``Tamarin.Notation.rfLin then
      pure (identStr stx[0], false, ← stx[2].getSepArgs.toList.mapM (ruleTermOf lets rn))
    else if k == ``Tamarin.Notation.rfPers then
      pure (identStr stx[1], true, ← stx[3].getSepArgs.toList.mapM (ruleTermOf lets rn))
    else throwErrorAt stx "expected a fact `F(…)` or `!F(…)`"
  -- As in `parseFact`.
  match specialFact? name with
  | some special => return { name := special, persistent := false, args }
  | none => return { name, persistent, args }

/-- Read a `tamarin_rule` command. -/
def ruleOutOf (stx : Syntax) : CommandElabM RuleOut := do
  let name := identStr stx[1]
  let rn ← esc name
  let mut vars : List TVar := []
  for v in stx[3].getArgs do
    let tv : TVar ←
      if let some x := antiquotIdent? v then pure ⟨x, .pub⟩
      else if v.getKind == ``Tamarin.Notation.rvFresh then pure ⟨identStr v[1], .fresh⟩
      else if v.getKind == ``Tamarin.Notation.rvPub then pure ⟨identStr v[1], .pub⟩
      else if v.getKind == ``Tamarin.Notation.rvNat then pure ⟨identStr v[1], .nat⟩
      else if v.getKind == ``Tamarin.Notation.rvMsg then pure ⟨identStr v[0], .msg⟩
      else throwErrorAt v "expected a variable `x`, `~x` or `$x`"
    if vars.contains tv then throwErrorAt v m!"`{tv.sort.pre}{tv.name}` is listed twice"
    vars := vars ++ [tv]
  let mut lets : List String := []
  let mut letDefs : List (String × TTerm) := []
  for l in stx[5].getArgs do
    let d ← esc (identStr l[1])
    if lets.contains d || vars.any (·.name == identStr l[1]) || reservedRuleName (identStr l[1]) then
      throwErrorAt l[1] m!"`{d}` is taken (by another `let`, a variable or a generated name); prime it"
    letDefs := letDefs ++ [(d, ← ruleTermOf lets rn l[3])]
    lets := d :: lets
  let cPrems ← stx[8].getSepArgs.toList.mapM (ruleFactOf lets rn)
  let cActs ← stx[12].getSepArgs.toList.mapM (ruleFactOf lets rn)
  let cConcs ← stx[16].getSepArgs.toList.mapM (ruleFactOf lets rn)
  let normal ← if stx[18].getNumArgs == 0 then pure [] else
    stx[18][2].getSepArgs.toList.mapM (ruleTermOf lets rn)
  let ex := fun (f : TFact) => { f with args := f.args.map (expandLetRefs letDefs) }
  let (prems, acts, concs) := (cPrems.map ex, cActs.map ex, cConcs.map ex)
  let r : TRule := { name, ref := stx, lets := [], prems, acts := acts.map .fact, concs }
  checkSpecial .executable r
  let mut fresh : List TVar := []
  for f in prems do
    if f.name == "Fr" then
      match f.args with
      | [.var v] => fresh := fresh ++ [v]
      | _ => throwErrorAt stx m!"rule `{name}`: `Fr` must have a single variable argument"
  for v in vars do
    if fresh.contains v then
      throwErrorAt stx m!"rule `{name}`: `{v.sort.pre}{v.name}` is a fresh value (`Fr`), not a variable to list"
  for v in dedup ((prems ++ acts ++ concs).flatMap (·.args.flatMap termVars)) do
    unless vars.contains v || fresh.contains v do
      throwErrorAt stx m!"rule `{name}`: the variable `{v.sort.pre}{v.name}` is not listed"
  return { rule := r, vars, fresh, restrictions := [], acts, msr := ruleMsr name prems acts concs,
           letDefs, code := (cPrems, cActs, cConcs), nat := ← natOfEnv, normal }

@[command_elab Tamarin.Notation.ruleCmd] def elabRuleCmd : CommandElab := fun stx => do
  let (cmds, _, _) ← ruleCode (← ruleOutOf stx)
  for c in cmds do runCode stx c

def ruleFail {α : Type} (o : RuleOut) (c why : String) : CommandElabM α :=
  throwErrorAt o.rule.ref m!"internal error: the readable form of rule `{o.rule.name}` {why}:\n{c}"

/-- The readable form of a desugared rule, checked to stand for exactly the commands `cmds` of
    `ruleCode`. Needs `open Tamarin.Notation`. -/
def ruleCompactChecked (o : RuleOut) (fields : List (TVar × String)) (cmds : List String) :
    CommandElabM String := do
  let c ← ruleCompact o fields
  let fail := fun {α : Type} (why : String) => (ruleFail o c why : CommandElabM α)
  match Parser.runParserCategory (← getEnv) `command c "<tamarin-generated>" with
  | .error e => fail s!"does not parse: {e}"
  | .ok stx =>
    let cmds' ← try (·.1) <$> ruleCode (← ruleOutOf stx) catch e =>
      fail s!"cannot be read back: {← e.toMessageData.toString}"
    let a := "\n".intercalate cmds
    let b := "\n".intercalate cmds'
    if a != b then
      match ((a.splitOn "\n").zip (b.splitOn "\n")).find? (fun (x, y) => x != y) with
      | some (x, y) => fail s!"does not stand for its definition: the line\n{x}\nbecomes\n{y}"
      | none => fail "does not stand for its definition (the texts differ in length)"
    return c

/-! ## Readable lemmas and restrictions (D78)

  As for rules: `tamarin_lemma` and `tamarin_restriction` read their formula back and
  elaborate the text of `lemmaCode` and `restrictionCode` (`DSL/Emit.lean`), and the `theory` command checks,
  for each lemma and restriction, that this is its own text, character for character. -/

/-- A timepoint `#i` (escaped if `#i` is a token). -/
def timeCompact (t : String) : CommandElabM String := do
  if (Parser.getTokenTable (← getEnv)).find? ("#" ++ t) |>.isSome then return s!"#«{t}»"
  return "#" ++ (← esc t)

def qvarCompact (v : TVar) : CommandElabM String :=
  if v.sort == .time then timeCompact v.name else termCompact (.var v)

/-- Precedence of a formula in `tamarin_form`; a quantifier extends to the right (`0`). -/
def formLevel : TForm → Nat
  | .and .. => 40 | .or .. => 35 | .imp .. => 30 | .iff .. => 25
  | .all .. | .ex .. => 0
  | _ => 1024

/-- A formula on one line, in parentheses if its level is below `min`. -/
partial def formFlat (φ : TForm) (min : Nat) : CommandElabM String := do
  let s ← match φ with
    | .tru => pure "⊤"
    | .fls => pure "⊥"
    | .action f t => pure s!"{← factCompact f} @ {← timeCompact t}"
    | .eq a b => pure s!"{← termCompact a} = {← termCompact b}"
    | .teq i j => pure s!"{← timeCompact i} = {← timeCompact j}"
    | .tless i j => pure s!"{← timeCompact i} < {← timeCompact j}"
    | .last i => pure s!"last({← timeCompact i})"
    | .subterm a b => pure s!"{← termCompact a} ⊏ {← termCompact b}"
    | .pred f => throwError m!"internal error: the predicate `{f.name}` is not expanded"
    | .not ψ => pure s!"¬({← formFlat ψ 0})"
    | .and a b => pure s!"{← formFlat a 41} ∧ {← formFlat b 40}"
    | .or a b => pure s!"{← formFlat a 36} ∨ {← formFlat b 35}"
    | .imp a b => pure s!"{← formFlat a 31} ⇒ {← formFlat b 30}"
    | .iff a b => pure s!"{← formFlat a 26} ⇔ {← formFlat b 26}"
    | .all vs ψ => pure s!"∀ {" ".intercalate (← vs.mapM qvarCompact)}. {← formFlat ψ 0}"
    | .ex vs ψ => pure s!"∃ {" ".intercalate (← vs.mapM qvarCompact)}. {← formFlat ψ 0}"
  return if formLevel φ < min then s!"({s})" else s

/-- A formula laid out on lines of about 100 columns; `ind` is the indentation of its
    continuation lines. -/
partial def formLay (φ : TForm) (min ind : Nat) : CommandElabM String := do
  let flat ← formFlat φ min
  if ind + flat.length ≤ 100 then return flat
  let paren := formLevel φ < min
  let i := if paren then ind + 1 else ind
  let sp := fun (k : Nat) => String.ofList (List.replicate k ' ')
  -- A chain `a op b op c` of a right-associative connective.
  let chain := fun (op : String) (lp rp : Nat) (spine : TForm → Option (TForm × TForm)) => do
    let mut parts : List TForm := []
    let mut cur := φ
    repeat
      match spine cur with
      | some (a, b) => parts := parts ++ [a]; cur := b
      | none => break
    let mut out ← formLay parts.head! lp i
    for a in parts.tail do
      out := out ++ s!"\n{sp i}{op} " ++ (← formLay a lp (i + op.length + 1))
    return out ++ s!"\n{sp i}{op} " ++ (← formLay cur rp (i + op.length + 1))
  let body ← match φ with
    | .all vs ψ => pure s!"∀ {" ".intercalate (← vs.mapM qvarCompact)}.\n{sp (i + 2)}{← formLay ψ 0 (i + 2)}"
    | .ex vs ψ => pure s!"∃ {" ".intercalate (← vs.mapM qvarCompact)}.\n{sp (i + 2)}{← formLay ψ 0 (i + 2)}"
    | .not ψ => pure s!"¬({← formLay ψ 0 (i + 2)})"
    | .and .. => chain "∧" 41 40 fun | .and a b => some (a, b) | _ => none
    | .or .. => chain "∨" 36 35 fun | .or a b => some (a, b) | _ => none
    | .imp .. => chain "⇒" 31 30 fun | .imp a b => some (a, b) | _ => none
    | .iff a b => pure s!"{← formLay a 26 i}\n{sp i}⇔ {← formLay b 26 (i + 2)}"
    | _ => formFlat φ 0
  return if paren then s!"({body})" else body

def lemmaCompact (l : TLemma) : CommandElabM String := do
  let attrs ← if l.attrs.isEmpty then pure "" else do
    let as ← l.attrs.mapM fun a => match a.splitOn "=" with
      | [x, y] => return s!"{← esc x}={← esc y}"
      | _ => esc a
    pure s!" [{", ".intercalate as}]"
  let q := l.traceQuantifier.keyword
  return s!"tamarin_lemma {← esc l.name}{attrs} : {q}\n  {← formLay l.φ 0 2}"

def restrictionCompact (r : TRestriction) : CommandElabM String := do
  return s!"tamarin_restriction {← esc r.name} :\n  {← formLay r.φ 0 2}"

def qvarOf (stx : Syntax) : CommandElabM TVar := do
  if let some x := antiquotIdent? stx then return ⟨x, .pub⟩
  let k := stx.getKind
  if k == ``Tamarin.Notation.qvTime then return ⟨identStr stx[1], .time⟩
  if k == ``Tamarin.Notation.qvFresh then return ⟨identStr stx[1], .fresh⟩
  if k == ``Tamarin.Notation.qvPub then return ⟨identStr stx[1], .pub⟩
  if k == ``Tamarin.Notation.qvNat then return ⟨identStr stx[1], .nat⟩
  if k == ``Tamarin.Notation.qvMsg then return ⟨identStr stx[0], .msg⟩
  throwErrorAt stx "expected a variable `#i`, `x`, `~x` or `$x`"

/-- A formula of `tamarin_lemma` or `tamarin_restriction`. -/
partial def formOf (stx : Syntax) : CommandElabM TForm := do
  let k := stx.getKind
  let bin := fun (c : TForm → TForm → TForm) => do return c (← formOf stx[0]) (← formOf stx[2])
  if k == ``Tamarin.Notation.fTrue then return .tru
  if k == ``Tamarin.Notation.fFalse then return .fls
  if k == ``Tamarin.Notation.fAction then return .action (← ruleFactOf [] "" stx[0]) (identStr stx[3])
  if k == ``Tamarin.Notation.fEq then return .eq (← ruleTermOf [] "" stx[0]) (← ruleTermOf [] "" stx[2])
  if k == ``Tamarin.Notation.fEqAnti then
    match antiquotIdent? stx[0] with
    | some x => return .eq (.var ⟨x, .pub⟩) (← ruleTermOf [] "" stx[2])
    | none => throwErrorAt stx[0] "expected a message on the left of `=`"
  if k == ``Tamarin.Notation.fTimeEq then return .teq (identStr stx[1]) (identStr stx[4])
  if k == ``Tamarin.Notation.fLess then return .tless (identStr stx[1]) (identStr stx[4])
  if k == ``Tamarin.Notation.fLast then return .last (identStr stx[3])
  if k == ``Tamarin.Notation.fSubterm then return .subterm (← ruleTermOf [] "" stx[0]) (← ruleTermOf [] "" stx[2])
  if k == ``Tamarin.Notation.fParen then return ← formOf stx[1]
  if k == ``Tamarin.Notation.fNot then return .not (← formOf stx[1])
  if k == ``Tamarin.Notation.fAnd then return ← bin .and
  if k == ``Tamarin.Notation.fOr then return ← bin .or
  if k == ``Tamarin.Notation.fImp then return ← bin .imp
  if k == ``Tamarin.Notation.fIff then return ← bin .iff
  if k == ``Tamarin.Notation.fAll then return .all (← stx[1].getArgs.toList.mapM qvarOf) (← formOf stx[3])
  if k == ``Tamarin.Notation.fEx then return .ex (← stx[1].getArgs.toList.mapM qvarOf) (← formOf stx[3])
  throwErrorAt stx "expected a formula"

def lemmaOf (stx : Syntax) : CommandElabM TLemma := do
  let attrs := if stx[2].getNumArgs == 0 then [] else stx[2][1].getSepArgs.toList.map fun a =>
    if a.getKind == ``Tamarin.Notation.laVal then s!"{identStr a[0]}={identStr a[2]}" else identStr a[0]
  return { name := identStr stx[1], ref := stx, attrs,
           traceQuantifier := if (stx[4].find? (·.isToken "exists-trace")).isSome then .existsTrace else .allTraces,
           φ := ← formOf stx[5] }

def restrictionOf (stx : Syntax) : CommandElabM TRestriction := do
  return { name := identStr stx[1], ref := stx, φ := ← formOf stx[3] }

@[command_elab Tamarin.Notation.lemmaCmd] def elabLemmaCmd : CommandElab := fun stx => do
  runCode stx (← lemmaCode (← nfOfEnv stx) (← lemmaOf stx))

@[command_elab Tamarin.Notation.restrictionCmd] def elabRestrictionCmd : CommandElab := fun stx => do
  runCode stx (← restrictionCode (← nfOfEnv stx) (← restrictionOf stx))

/-- Check that the readable form `c` stands for the definition text `code`, read back with
    `back`. Needs `open Tamarin.Notation`. -/
def compactChecked (what : String) (ref : Syntax) (c code : String)
    (back : Syntax → CommandElabM String) : CommandElabM String := do
  match Parser.runParserCategory (← getEnv) `command c "<tamarin-generated>" with
  | .error e => throwErrorAt ref m!"internal error: the readable form of {what} does not parse: {e}\n{c}"
  | .ok stx =>
    let code' ← try back stx catch e =>
      throwErrorAt ref m!"internal error: the readable form of {what} cannot be read back: {e.toMessageData}\n{c}"
    if code' != code then
      let diff := (code.splitOn "\n").zip (code'.splitOn "\n") |>.find? (fun (a, b) => a != b)
      throwErrorAt ref (m!"internal error: the readable form of {what} does not stand for its definition:\n{c}\n" ++
        m!"{match diff with | some (a, b) => s!"the line\n{a}\nbecomes\n{b}" | none => "(lengths differ)"}")
    return c

end Tamarin.Elab
