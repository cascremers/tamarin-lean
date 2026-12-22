import Tamarin.Semantics.FormulaSyntax
import Tamarin.DSL.Desugar
import Tamarin.DSL.EncodeTheoryData
import Tamarin.DSL.Preprocess
import Tamarin.DSL.BuiltinNameConflicts
import Tamarin.DSL.BuildSignature

/-! Coordinates reading, desugaring, and checking a theory before its declarations are emitted. -/

open Lean Elab Command

namespace Tamarin.Elab

/-- The items of a theory, before they are read: Tamarin's preprocessor (verbatim spthy, D305:
    `#define`, `#ifdef`, `#include`; `expandItems`), D72's renaming of user symbols with a
    builtin's name (`planRenames`), and a rule repeated verbatim counted once (D151). `stx` is
    the `theory` command. Also: whether the theory is written in Tamarin's spelling (it has a
    quoted formula, a name `'c'`, a Tamarin comment or a rule arrow `--[`, `-->`), as opposed to
    the DSL's, in which the archived theories of the named proof interface are written. -/
def theoryItemsOf (stx : Syntax) : CommandElabM (Array Syntax × Bool × List (String × String)) := do
  -- Tamarin's preprocessor (verbatim spthy, D305): `#define`, `#ifdef`, `#include`.
  let fileMap ← getFileMap
  let opts ← getOptions
  let mainCopy := Tamarin.DSL.Lex.spthyCopy fileMap.source (stx[1].getPos?.getD 0).byteIdx
    (rustWhitespace := Tamarin.DSL.tamarin.rustWhitespace.get opts)
  let flags := ((Tamarin.DSL.tamarin.flags.get opts).splitOn ",").flatMap (·.splitOn " ") |>.filter (· != "")
  let fileName ← getFileName
  let fileDir := (System.FilePath.mk fileName).parent.getD "."
  let dir := match Tamarin.DSL.tamarin.includeDir.get opts with
    | "" => fileDir
    | d => if (System.FilePath.mk d).isAbsolute then System.FilePath.mk d else fileDir / d
  -- The theory's own text: D72's new names must avoid its words, not those of the rest of the
  -- file (a replay module names the renamed symbols below the theory).
  let theoryText := match stx.getRange? with
    | some r => (Substring.Raw.mk fileMap.source r.start r.stop).toString
    | none => fileMap.source
  let (items, pre) ← (expandItems stx[3].getArgs mainCopy fileName fileMap dir none).run
    { flags, texts := #[theoryText], tamarin := mainCopy.tamarin }
  -- D72's renaming, for a theory in Tamarin's spelling only: a theory written in the DSL's
  -- spelling keeps its names.
  let (renames, renamedConsts) ← if pre.tamarin then planRenames items ("\n".intercalate pre.texts.toList) else pure ([], [])
  unless renames.isEmpty do
    logInfoAt stx[1] m!"user symbols with a builtin's name, renamed (design document §7.1, D72): {", ".intercalate (renames.map fun (a, b) => s!"`{a}` as `{b}`")}"
  let items := items.map (renameFunSyntax renames renamedConsts)
  for it in items do
    if it.getKind == ``Tamarin.DSL.iRuleSide then
      throwErrorAt it "a rule with its own `left` and `right` rules is not supported (unsupported use of explicit variants)"
  -- A rule repeated verbatim under its name is one rule, as for Tamarin (D151).
  let items ← do
    let mut kept : Array Syntax := #[]
    for it in items do
      if it.getKind == ``Tamarin.DSL.iRule &&
          kept.any (fun k => k.getKind == ``Tamarin.DSL.iRule && identStr k[1] == identStr it[1] && k.structEq it) then
        logInfoAt it[1] m!"rule `{identStr it[1]}` repeated verbatim: one rule (D151)"
        continue
      -- Tamarin accepts only identical repeats; so does the DSL.
      if it.getKind == ``Tamarin.DSL.iRule &&
          kept.any (fun k => k.getKind == ``Tamarin.DSL.iRule && identStr k[1] == identStr it[1]) then
        throwErrorAt it[1] m!"two different rules named `{identStr it[1]}` (not supported)"
      kept := kept.push it
    pure kept
  -- Tamarin's spelling: what `spthyCopy` reports (quoted formulas, `'c'`, Tamarin's comments, …),
  -- or one of Tamarin's rule arrows `--[`, `-->` in the theory's text (replaced in the copy).
  let src := fileMap.source.toUTF8
  let cp := mainCopy.text.toUTF8
  let dash := '-'.toUInt8
  let arrows := Id.run do
    for i in [(stx.getPos?.getD 0).byteIdx : (stx.getTailPos?.getD 0).byteIdx] do
      if Tamarin.DSL.Lex.byteAt src i == dash && Tamarin.DSL.Lex.byteAt src (i + 1) == dash &&
          (Tamarin.DSL.Lex.byteAt src (i + 2) == '['.toUInt8 || Tamarin.DSL.Lex.byteAt src (i + 2) == '>'.toUInt8) &&
          Tamarin.DSL.Lex.byteAt cp i != dash then
        return true
    return false
  return (items, pre.tamarin || arrows, renames)

/-- The bare names in the terms of an item, and the names that its `let` binds: the names that
    Tamarin's parser reads as a nullary function symbol or macro if one is declared at that point
    of the file, and as a message variable otherwise (`nullaryApp` before the variables in `term`,
    `Theory/Text/Parser/Term.hs`; `x:msg` is always the variable). -/
partial def bareNames (stx : Syntax) : List String :=
  if stx.getKind == ``Tamarin.DSL.tVar then (if identStr stx[0] == "1" then [] else [identStr stx[0]])
  else if stx.getKind == ``Tamarin.DSL.tSorted then (if identStr stx[2] == "msg" then [identStr stx[0]] else [])
  else if stx.getKind == ``Tamarin.DSL.bindingDecl then identStr stx[0] :: bareNames stx[2]
  else if stx.getKind == ``Tamarin.DSL.bindingSorted then
    (if identStr stx[2] == "msg" then [identStr stx[0]] else []) ++ bareNames stx[4]
  else stx.getArgs.toList.flatMap bareNames

register_option tamarin.corpusLemmas : Bool := {
  defValue := false
  descr := "report and omit individual KU, KD or last queries during corpus validation" }

register_option tamarin.certifyRedundantKU : Bool := {
  defValue := false
  descr := "accept KU restrictions for certification only if their guards are provably impossible" }

register_option tamarin.graphData : Bool := {
  defValue := false
  descr := "emit theory and lemma data for graph checking without declaring trace propositions" }

/-- D336: a constant is declared before its first use. Tamarin reads a theory in order, and its
    parser knows only the function symbols and macros declared so far (the parser state's
    signature, `Theory/Text/Parser/Token.hs`): in `rule A: [ In(c) ] --> [ ]` followed by
    `functions: c/0`, the rule's `c` is a variable, without any warning. The `theory` command
    reads the whole signature first (`readDeclarations`), and would read that `c` as the
    constant. So a nullary function symbol (of `functions:` or of a builtin: `true`, `one`,
    `zero`) or a macro without parameters whose name occurs above its declaration as a bare name
    is an error. `DH_neutral` is exempt: it is a reserved word of Tamarin's parser
    (`Theory/Text/Parser/Term.hs`) and the constant wherever it occurs. Function symbols with arguments are not checked: where Tamarin
    does not know `f` yet, `f(x)` is a parse error and has no other reading. -/
def checkDeclaredBeforeUse (items : Array Syntax) : CommandElabM Unit := do
  let mut seen : Std.HashSet String := {}
  let mut declared : Std.HashSet String := {}
  let late := fun (ref : Syntax) (c what : String) =>
    throwErrorAt ref (m!"`{c}` is declared here as {what}, but it is used above this declaration. " ++
      m!"Tamarin reads a theory in order: above the declaration `{c}` is a variable, and only below it " ++
      m!"{what}. Declare `{c}` before its first use, or rename the variable")
  for it in items do
    let k := it.getKind
    if k == ``Tamarin.DSL.iBuiltins then
      for b in it[2].getSepArgs do
        let name := "-".intercalate (identStr b[0] :: b[1].getArgs.toList.map (fun p => identStr p[1]))
        for f in (builtinFuns name).getD [] do
          if f.arity == 0 && f.name != Semantics.BuiltinConstant.dhNeutral.text then
            if seen.contains f.name && !declared.contains f.name then
              late b f.name s!"a constant of the builtin `{name}`"
            declared := declared.insert f.name
    else if k == ``Tamarin.DSL.iFunctions || k == ``Tamarin.DSL.iFunction then
      for d in it[2].getSepArgs do
        if d[2].isNatLit? == some 0 then
          let c := identStr d[0]
          if seen.contains c && !declared.contains c then late d c "a constant"
          declared := declared.insert c
    else if k == ``Tamarin.DSL.iMacros then
      for d in it[2].getSepArgs do
        if d[2].getSepArgs.isEmpty then
          let c := identStr d[0]
          if seen.contains c && !declared.contains c then late d c "a macro without parameters"
          declared := declared.insert c
        seen := seen.insertMany (bareNames d[5])
    else
      seen := seen.insertMany (bareNames it)

/-- A lemma that the semantics target emits as data only (D15, amended; `DataOnly.lean`): a
    lemma whose formula uses `KU` (and neither `KD` nor `last`), read with
    `tamarin.corpusLemmas`. A type of its own, so that it cannot be passed where the lemmas of
    `T.deep` are expected (its statement, `checkSemanticsFragment`, the action symbols). -/
structure DataOnlyTLemma where
  lemma : TLemma

/-- The lemmas that are translated (`kept`), the names of those that are not lemmas of the
    theory (`omitted`), each with a warning, and among those the lemmas emitted as data only
    (`dataOnly`): a lemma that uses `KU`, `KD` (D15) or `last` (D21), and in a bi-system a lemma
    about Tamarin's internal diff-mode actions (D102). A lemma that uses `KU` and neither `KD` nor
    `last` is data only for the semantics target if the semantics' syntax expresses its formula; `KU` is the checker's non-persistent action, however written
    (`!KU`, `KU`: `parseFact`). -/
def lemmasInScope (diffMode : Bool) (lemmas : List TLemma) (target := TheoryTarget.executable) :
    CommandElabM (List TLemma × List String × List DataOnlyTLemma) := do
  let mut kept : List TLemma := []
  let mut omitted : List String := []
  let mut dataOnly : List DataOnlyTLemma := []
  for l in lemmas do
    let bad := unsupportedAtoms l.φ
    if target == .semantics && !bad.isEmpty && !tamarin.corpusLemmas.get (← getOptions) then
      throwErrorAt l.ref m!"lemma `{l.name}` uses {", ".intercalate bad}, which the semantics cannot express"
    -- A bi-system's trace lemmas hold of one side or both (`[left]`, `[right]`, D102); a lemma
    -- about Tamarin's internal diff-mode actions has no counterpart in the model.
    let internal := if diffMode then diffInternalActions l.φ else []
    if !internal.isEmpty then
      omitted := omitted ++ [l.name]
      logWarningAt l.ref (s!"lemma '{l.name}' omitted: it uses the Tamarin-internal diff-mode action(s) " ++
        s!"{", ".intercalate internal.eraseDups}, which mark the rule instances of Tamarin's diff-mode " ++
        "systems and have no counterpart in the model (decision D102).")
    else if bad.isEmpty then kept := kept ++ [l] else
      omitted := omitted ++ [l.name]
      let ku := bad.filter (·.startsWith "K")
      let lst := bad.filter (·.startsWith "last")
      let mainHint := if !ku.isEmpty && !l.attrs.any (fun a => ["sources", "typing", "reuse"].contains a) then
        " It has neither [sources] nor [reuse], so it may be a main property: consider restating it with K." else ""
      if target == .semantics && !diffMode && bad.all (·.startsWith "KU(") &&
          (formSemantics l.φ).isSome then
        dataOnly := dataOnly ++ [⟨l⟩]
        logWarningAt l.ref (s!"lemma '{l.name}' is data only (no statement): it uses the Tamarin-internal " ++
          s!"fact(s) {", ".intercalate ku}, which have no meaning on the traces of the semantics (design " ++
          s!"decision D15). `{l.name}.deep` is emitted outside the theory's lemmas and without a `Holds` " ++
          (if l.traceQuantifier == .allTraces then
            "statement; a proof of it can be checked on Tamarin's normal dependency graphs and reused by " ++
            "the lemmas after it." else
            "statement. A witness requires a normal graph with knowledge annotations.") ++ mainHint)
        continue
      let mut msg := s!"lemma '{l.name}' omitted: it uses " ++
        (if ku.isEmpty then "" else s!"the Tamarin-internal fact(s) {", ".intercalate ku} (design decision D15)") ++
        (if ku.isEmpty || lst.isEmpty then "" else " and ") ++
        (if lst.isEmpty then "" else s!"{", ".intercalate lst}, which is not supported (design decision D21)") ++ "."
      msg := msg ++ mainHint
      if bad.any (·.startsWith "KD") then
        msg := msg ++ " Note: no Tamarin rule logs a KD action, so a KD atom is always false."
      logWarningAt l.ref msg
  return (kept, omitted, dataOnly)

/-- The checked, desugared theory consumed by the Tamarin command. -/
structure PreparedTheory where
  ctx : Ctx
  builtins : List String
  userFuns : List FunInfo
  acNames : List String
  sigText : String
  acText : String
  msrHead : String
  roots : List String
  outs : List RuleOut
  restrictions : List TRestriction
  lemmas : List TLemma
  kept : List TLemma
  omitted : List String
  diffMode : Bool
  sides : List (String × List RuleOut)
  globalRestrs : List TRestriction
  variantMsr : List (String × String)
  /-- The user symbols with a builtin's name that the theory renames (D72): Tamarin's name and
      the DSL's (for tools that compare with Tamarin's output). -/
  renames : List (String × String)

/-- The declarations emitted for an ordinary semantics theory. -/
structure SemanticsInput where
  sigText : String
  outs : List RuleOut
  restrictions : List TRestriction
  kept : List TLemma
  /-- The lemmas emitted as data only (`DataOnly.lean`): not in `kept`, so not in `T.deep`. -/
  dataOnly : List DataOnlyTLemma := []

/-- The source information printed by the input inspector. -/
structure InspectionInput where
  variantMsr : List (String × String)
  msrHead : String
  outs : List RuleOut
  globalRestrs : List TRestriction
  lemmas : List TLemma
  omitted : List String
  diffMode : Bool
  renames : List (String × String)

def PreparedTheory.inspectionInput (t : PreparedTheory) : InspectionInput :=
  { variantMsr := t.variantMsr, msrHead := t.msrHead, outs := t.outs, globalRestrs := t.globalRestrs,
    lemmas := t.lemmas, omitted := t.omitted, diffMode := t.diffMode, renames := t.renames }

/-- A semantics theory and the additional output requested by a file-local consumer. -/
structure TheoryInputs where
  semantics : SemanticsInput
  prepared : Thunk PreparedTheory

private structure Declarations where
  ctx : Ctx
  builtins : List String
  userFuns : List FunInfo
  userDestrs : List String
  destrs : List String
  acNames : List String

/-- Tamarin reads the argument of a unary symbol as a tuple (`naryOpApp`: `h(a, b)` is
    `h(<a, b>)`), and a tuple has no comma at its end (`tupleterm`), unlike an argument list. -/
private partial def checkUnaryCommas (unary : List String) (stx : Syntax) : CommandElabM Unit := do
  if stx.getKind == ``Tamarin.DSL.tApp && unary.contains (identStr stx[0]) then
    let n := stx[2].getNumArgs
    if n > 0 && n % 2 == 0 then
      throwErrorAt stx[2][n - 1] (m!"a comma at the end of the argument of the unary symbol " ++
        m!"`{identStr stx[0]}`: Tamarin reads the argument as a tuple, which has none")
  for a in stx.getArgs do checkUnaryCommas unary a

private def readDeclarations (target : TheoryTarget) (items : Array Syntax) : CommandElabM Declarations := do
  let mut ctx : Ctx := { target, funs := pairingFuns }
  let mut builtins : List String := []
  let mut userFuns : List FunInfo := []
  -- Destructors (`[destructor]`, `dest-…`; design document §14, item 34).
  let mut destrs : List String := []
  let mut userDestrs : List String := []
  let mut acNames : List String := []
  -- The user symbols declared `[NDC]`.
  let mut ndcs : List String := []
  -- Tamarin identifies a function symbol by its name with its arity and options (`function` in
  -- `Theory/Text/Parser/Signature.hs`: arity, privacy, constructor or destructor, NDC). A
  -- second declaration of a name must have the same ones, and is then the same symbol.
  let options := fun (f : FunInfo) (destr ndc : Bool) =>
    s!"{f.name}/{f.arity} ({if f.priv then "private" else "public"}, " ++
    s!"{if destr then "destructor" else "constructor"}{if ndc then ", NDC" else ""})"
  for it in items do
    let k := it.getKind
    if k == ``Tamarin.DSL.iBuiltins then
      for b in it[2].getSepArgs do
        let name := "-".intercalate (identStr b[0] :: b[1].getArgs.toList.map (fun p => identStr p[1]))
        match builtinFuns name with
        | some fs =>
          -- A builtin's symbol that differs from a declared symbol of its name is an error, as
          -- for Tamarin (`extendSig`). (`fst` and `snd` are exempt, as in Tamarin's check:
          -- `dest-pairing` makes them destructors.)
          for f in fs do
            let destr := (builtinDestructors name).contains f.name
            if let some g := ctx.funs.find? (·.name == f.name) then
              let same := g.arity == f.arity && g.priv == f.priv && destrs.contains g.name == destr &&
                !ndcs.contains g.name
              unless same || (["fst", "snd"].contains f.name && f.arity == 1 && !f.priv) do
                throwErrorAt b (m!"builtin `{name}` declares {options f destr false}, and the theory already has " ++
                  m!"{options g (destrs.contains g.name) (ndcs.contains g.name)}: Tamarin would have two symbols of one name")
          builtins := builtins ++ [name]
          destrs := destrs ++ (builtinDestructors name).filter (!destrs.contains ·)
          ctx := { ctx with funs := ctx.funs ++ fs.filter (fun f => !ctx.funs.any (·.name == f.name)) }
        | none => throwErrorAt b (unsupportedBuiltin name)
    else if k == ``Tamarin.DSL.iFunctions || k == ``Tamarin.DSL.iFunction then
      for d in it[2].getSepArgs do
        let attrs := parseAttrs d[3]
        -- Tamarin's attributes of a function symbol. An attribute that the DSL does not know
        -- would otherwise be dropped without a word.
        if let some a := attrs.find? (fun a => !["private", "destructor", "constructor", "AC", "NDC"].contains a) then
          throwErrorAt d m!"function attribute `{a}` is not supported"
        let f : FunInfo := { name := identStr d[0], arity := d[2].isNatLit?.getD 0,
                             priv := attrs.contains "private" }
        let destr := attrs.contains "destructor"
        let ndc := attrs.contains "NDC"
        if attrs.contains "AC" then
          unless f.arity == 2 do throwErrorAt d "an AC function symbol has arity 2"
          if target == .executable && destr then throwErrorAt d "an AC destructor is not supported"
        if let some g := ctx.funs.find? (·.name == f.name) then
          let same := g.arity == f.arity && g.priv == f.priv && destrs.contains g.name == destr &&
            ndcs.contains g.name == ndc
          -- Tamarin keeps the predefined `fst` and `snd` as they are, whatever the options of
          -- a public unary redeclaration.
          unless same || (["fst", "snd"].contains f.name && f.arity == 1 && !f.priv) do
            throwErrorAt d (m!"function symbol {options f destr ndc} is already declared as " ++
              m!"{options g (destrs.contains g.name) (ndcs.contains g.name)}, by a builtin or an earlier " ++
              m!"declaration (for Tamarin a parse error: conflicting arities/options)")
          -- The same symbol again. (Tamarin's options do not include `AC`: it would add an AC
          -- symbol beside the one it has.)
          if attrs.contains "AC" != ctx.acs.contains f.name then
            throwErrorAt d m!"function symbol `{f.name}` is declared again, with and without `AC` (not supported)"
          -- The signature has it already: Tamarin holds a set.
          continue
        -- `NDC` (Tamarin's "no deconstruction chain") only prunes Tamarin's proof search.
        if ndc then ndcs := ndcs ++ [f.name]
        if attrs.contains "AC" then
          acNames := acNames ++ [f.name]
          ctx := { ctx with acs := ctx.acs ++ [f.name] }
        if destr then
          userDestrs := userDestrs ++ [f.name]
          destrs := destrs ++ [f.name]
        userFuns := userFuns ++ [f]
        ctx := { ctx with funs := ctx.funs ++ [f] }
    else if k == ``Tamarin.DSL.iMacros then
      for d in it[2].getSepArgs do
        for p in d[2].getSepArgs do checkBinderNotOne p (identStr p)
        ctx := { ctx with macros := ctx.macros ++
          [(identStr d[0], d[2].getSepArgs.toList.map identStr, ← parseTerm d[5])] }
    else if k == ``Tamarin.DSL.iPredicates || k == ``Tamarin.DSL.iPredicate then
      for d in it[2].getSepArgs do
        let ps ← d[2].getSepArgs.toList.mapM parseQVar
        for p in ps do if p.sort == .msg then checkBinderNotOne d p.name
        -- Tamarin's parser rejects a second predicate of the same name and arity ("duplicate
        -- predicate"); here the first one would be used.
        if ctx.preds.any (fun p => p.1 == identStr d[0] && p.2.1.length == ps.length) then
          throwErrorAt d m!"predicate `{identStr d[0]}` is declared twice (for Tamarin an error: duplicate predicate)"
        ctx := { ctx with preds := ctx.preds ++ [(identStr d[0], ps, ← parseForm d[5])] }
  let unary := ctx.funs.filterMap fun f => if f.arity == 1 then some f.name else none
  for it in items do checkUnaryCommas unary it
  return { ctx, builtins, userFuns, userDestrs, destrs, acNames }

private structure SourceEquations where
  all : List (TTerm × TTerm × Syntax)
  plain : List (TTerm × TTerm × Syntax)
  acInfo : List (String × Option String × Option String)
  convergent : Bool

private def readEquations (target : TheoryTarget) (items : Array Syntax) (decls : Declarations) : CommandElabM SourceEquations := do
  let mut userEqs : List (TTerm × TTerm × Syntax) := []
  let mut convergent := false
  -- The equations, and the theories of the user-defined AC symbols (`Tamarin.Semantics.ACSym`) that they
  -- form. The destructors of AC sums (`ACSym.elem`) are the attacker's only: rules and formulas
  -- may not use them.
  for it in items do
    let k := it.getKind
    if k == ``Tamarin.DSL.iEquations then
      if it[1].getNumArgs > 0 then
        unless identStr it[1][1] == "convergent" do
          throwErrorAt it[1] s!"unknown attribute `{identStr it[1][1]}` of `equations` (Tamarin knows `convergent`)"
        convergent := true
      for e in it[3].getSepArgs do
        -- Tamarin does not expand macros in equations: there, a macro's name is a function
        -- symbol that the theory has not declared.
        for side in [e[0], e[2]] do
          let t ← parseTerm side
          if let some m := (termSyms t ++ (termNames t).filter fun n =>
              decls.ctx.macros.any fun m => m.1 == n && m.2.1.isEmpty).find?
              (fun n => decls.ctx.macros.any (·.1 == n)) then
            throwErrorAt side m!"macro `{m}` in an equation: Tamarin does not expand macros in equations"
        userEqs := userEqs ++ [(← resolveTerm decls.ctx e (← parseTerm e[0]),
                               ← resolveTerm decls.ctx e (← parseTerm e[2]), e)]
  let nullaryNames := (decls.ctx.funs.filter (·.arity == 0)).map (·.name)
  checkEquationTerms userEqs
  let (acInfo, plainEqs) ← recogniseAC target decls.acNames decls.destrs nullaryNames
    ((decls.userFuns.filter (·.priv)).map (·.name)) userEqs
  return { all := userEqs, plain := plainEqs, acInfo, convergent }

private structure TheoryBody where
  rules : List TRule
  variantGroups : List (TRule × List String)
  restrictions : List TRestriction
  lemmas : List TLemma

private def readBody (items : Array Syntax) (ctx : Ctx) : CommandElabM TheoryBody := do
  let mut rules : List TRule := []
  -- Rules with explicit variants, and the names of their variants (design document §14, item 35).
  let mut variantGroups : List (TRule × List String) := []
  let mut restrictions : List TRestriction := []
  let mut lemmas : List TLemma := []
  for it in items do
    let k := it.getKind
    if k == ``Tamarin.DSL.iRule then
      let lets ← if it[4].getNumArgs == 0 then pure [] else
        it[4][1].getArgs.toList.mapM (fun b => do
          -- `let %z = t` binds the name `%z` (no Tamarin name contains `%`).
          if b.getKind != ``Tamarin.DSL.bindingNat then checkBinderNotOne b (identStr b[0])
          if b.getKind == ``Tamarin.DSL.bindingNat then return ("%" ++ identStr b[1], ← parseTerm b[3])
          if b.getKind == ``Tamarin.DSL.bindingSorted then
            match identStr b[2] with
            | "msg" => return (identStr b[0], ← parseTerm b[4])
            | "nat" => return ("%" ++ identStr b[0], ← parseTerm b[4])
            | s => throwErrorAt b m!"a `let` binds a variable of sort msg or nat, not `{s}` (as in Tamarin)"
          return (identStr b[0], ← parseTerm b[2]))
      let arrow := it[8]
      let acts ← if arrow.getKind == ``Tamarin.DSL.arrowActs then
          arrow[1].getSepArgs.toList.mapM (fun a => do
            if a.getKind == ``Tamarin.DSL.aRestrict then return TAct.restrict (← parseForm a[2])
            else return TAct.fact (← parseFact a[0]))
        else pure []
      let prems ← it[6].getSepArgs.toList.mapM parseFact
      let concs ← it[10].getSepArgs.toList.mapM parseFact
      let parent : TRule := { name := identStr it[1], ref := it, lets, prems, acts, concs }
      if it[12].getNumArgs == 0 then
        rules := rules ++ [parent]
      else
        if acts.any (fun a => match a with | .restrict _ => true | _ => false) then
          throwErrorAt it "an embedded restriction in a rule with explicit variants (unsupported use of explicit variants)"
        -- Explicit variants (design document §14, item 35): Tamarin's solver uses them in place
        -- of the rule, each as a rule modulo AC whose instances are in normal form. They are
        -- the theory's rules; the rule itself is kept for the comparison with Tamarin.
        let mut members : List TRule := []
        for v in it[12][1].getSepArgs do
          let varrow := v[8]
          let vacts ← if varrow.getKind == ``Tamarin.DSL.arrowActs then
              varrow[1].getSepArgs.toList.mapM (fun a => do
                if a.getKind == ``Tamarin.DSL.aRestrict then
                  throwErrorAt a "an embedded restriction in an explicit variant (unsupported use of explicit variants)"
                else return TAct.fact (← parseFact a[0]))
            else pure []
          let vprems ← v[6].getSepArgs.toList.mapM parseFact
          let vconcs ← v[10].getSepArgs.toList.mapM parseFact
          let m : TRule :=
            { name := identStr v[2], ref := v, lets := [], prems := vprems, acts := vacts,
              concs := vconcs, variantOf := some parent.name }
          members := members ++ [m]
        variantGroups := variantGroups ++ [(parent, members.map (·.name))]
        rules := rules ++ members
    else if k == ``Tamarin.DSL.iIntrRule then
      throwErrorAt it (m!"`rule (modulo AC) {identStr it[2]}` is one of Tamarin's intruder rules, as a printed " ++
        m!"theory lists them: the semantics has its own, from the signature. Please remove it")
    else if k == ``Tamarin.DSL.iRestriction then
      let attrs := parseAttrs it[2]
      for a in attrs do
        unless a == "left" || a == "right" do
          throwErrorAt it m!"restriction `{identStr it[1]}`: unknown attribute `{a}`"
      let φ ← resolveForm ctx it [] (← parseForm it[4])
      let side := if attrs.contains "left" then some true else if attrs.contains "right" then some false else none
      restrictions := restrictions ++ [{ name := identStr it[1], ref := it, φ, side }]
    else if k == ``Tamarin.DSL.iLemma then
      let q := it[4]
      let traceQuantifier : Semantics.TraceQuantifier :=
        if q.getNumArgs > 0 && q[0].getKind == ``Tamarin.DSL.tqEx then .existsTrace else .allTraces
      let φ ← resolveForm ctx it [] (← parseForm it[5])
      lemmas := lemmas ++ [{ name := identStr it[1], ref := it, attrs := parseAttrs it[2],
                             traceQuantifier, φ }]
  return { rules, variantGroups, restrictions, lemmas }

/-- Whether the last theory that the `theory` command read as far as its rules is a bi-system
    (diff mode). `#tamarin_inspect_input` prints it for a theory that did not elaborate, so that
    a tool knows how to run Tamarin on the file without reading its text. -/
initialize theoryModeExt : EnvExtension (Option Bool) ← registerEnvExtension (pure none)

private def checkTheoryMode (stx : Syntax) (target : TheoryTarget) (decls : Declarations)
    (eqs : SourceEquations) (body : TheoryBody) : CommandElabM Bool := do
  -- Diff mode (D90–D94): a theory whose rules mention `diff(l, r)` is a bi-system. Tamarin
  -- reserves `diff` and allows it only in the rules of such a theory.
  -- So is a theory whose restrictions or lemmas are about one side (`[left]`, `[right]`):
  -- its two sides may differ by their restrictions only (Tamarin's `AxiomDiffTest1–4`).
  let diffMode := body.rules.any TRule.hasDiff || decls.ctx.macros.any (fun m => m.2.2.hasDiff) ||
    body.restrictions.any (·.side.isSome) || body.lemmas.any (fun l => l.attrs.contains "left" || l.attrs.contains "right")
  modifyEnv (theoryModeExt.setState · (some diffMode))
  if target == .semantics then
    if diffMode then
      throwErrorAt stx[1] "the semantics DSL requires a single trace theory; diff theories need equivalence semantics"
    if decls.builtins.contains "natural-numbers" then
      if let some f := decls.userFuns.find? (fun f => f.name == Semantics.BuiltinConstant.natOne.text || f.name == Semantics.BuiltinConstant.natPlus.text) then
        throwErrorAt stx[1] m!"function `{f.name}` conflicts with the semantics encoding of natural numbers"
  for (lhs, rhs, e) in eqs.all do
    if lhs.hasDiff || rhs.hasDiff then
      throwErrorAt e "`diff(l, r)` cannot occur in an equation"
  for r in body.restrictions do
    if r.φ.hasDiff then throwErrorAt r.ref "`diff(l, r)` in a restriction is not supported"
  for l in body.lemmas do
    if l.φ.hasDiff then throwErrorAt l.ref "`diff(l, r)` in a lemma is not supported"
  return diffMode

private structure DesugaredRules where
  outs : List RuleOut
  roots : List String
  rewriting : List String
  sides : List (String × List RuleOut)
  variantMsr : List (String × String)

private def prepareRules (stx : Syntax) (ctx : Ctx) (builtins : List String) (eqs : SourceEquations)
    (body : TheoryBody) (diffMode tamarinSpelling renameClashes : Bool) : CommandElabM DesugaredRules := do
  -- Desugar the rules; embedded restrictions become actions and restrictions. A bi-system's
  -- rules are desugared three times: keeping `diff` (`outs`: the bi-theory, as Tamarin
  -- prints it with `--diff`) and once for each side (`sides`).
  let mut outs : List RuleOut := []
  -- The symbols whose applications may rewrite: the roots of the equations' left-hand sides,
  -- and the Diffie-Hellman, bilinear-pairing and exclusive-or symbols (their normal forms modulo
  -- AC). Which of these the signature has comes from the builtins' signatures (`dh`, `bp`,
  -- `xor`), not from their names: `bilinear-pairing` brings Diffie-Hellman (D293).
  let builtinSigs := builtins.filterMap Tamarin.Signature.builtin?
  let sigDh := builtinSigs.any (·.dh)
  let lhss := (Tamarin.Semantics.Signature.pairing.rules ++ builtins.flatMap builtinRules).map (·.lhs) ++
    eqs.all.map (fun e => toEquationTerm [] e.1)
  let roots := lhss.filterMap fun l => match l with | .app f _ => some f.text | _ => none
  let rewriting := roots ++
    -- of the builtins' symbols, those that the semantics fragment counts as reducible
    ((Tamarin.Semantics.Signature.dhSyms ++ Tamarin.Semantics.Signature.bpSyms ++ Tamarin.Semantics.Signature.xorSyms).filter
      (Tamarin.Semantics.isReducible
        { dh := sigDh, bp := builtinSigs.any (·.bp), xor := builtinSigs.any (·.xor) })).map (·.text)
  let mut taken : List String := body.rules.filter (·.variantOf.isNone) |>.map (·.name)
  -- The explicit variants' `msr` under their Tamarin names, by Lean name.
  let mut tamarinMsr : List (String × String) := []
  -- For Tamarin a rule may share its name with a lemma or a restriction. Here each is a
  -- declaration `T.<name>` (or `T.<name>.deep`), so such a rule is `T.<name>_rule` (with `_`
  -- added while another rule or statement has that name; not a prime, which the generated
  -- proofs use for their own names). Everything else keeps the Tamarin name: the rule's data,
  -- its `msr`, the names of its embedded restrictions. Only the semantics reader does so
  -- (`renameClashes`): the archived proof interface names a rule's declarations by its name.
  let statementNames := body.lemmas.map (·.name) ++ body.restrictions.map (·.name)
  for r in body.rules do
    -- The rule's Lean name, if it must differ from its Tamarin name.
    let mut renamed : Option String := none
    if renameClashes && r.variantOf.isNone && statementNames.contains r.name then
      let mut ln := r.name ++ "_rule"
      while taken.contains ln || statementNames.contains ln do ln := ln ++ "_"
      taken := taken ++ [ln]
      renamed := some ln
      logInfoAt r.ref m!"rule `{r.name}` shares its name with a lemma or a restriction: its Lean name is `{ln}`"
    let mut o := { ← desugarRule ctx r with leanName := renamed }
    if r.variantOf.isSome then
      unless o.fresh.isEmpty do
        throwErrorAt r.ref ("an explicit variant with `Fr` premises: its normal-form guard would " ++
          "depend on the fresh values (unsupported use of explicit variants)")
      -- The applications below which the instance must not rewrite, innermost first.
      let normal := ((o.rule.prems ++ o.acts ++ o.rule.concs).flatMap
        (·.args.flatMap (normalApps rewriting))).foldl
        (fun acc t => if acc.any (termMsr · == termMsr t) then acc else acc ++ [t]) []
      -- A variant's name need only be distinct among the rule's variants: prime it where
      -- another rule has it (its Tamarin name stays in `msr`).
      let mut ln := r.name
      while taken.contains ln || (renameClashes && statementNames.contains ln) do ln := ln ++ "'"
      taken := taken ++ [ln]
      tamarinMsr := tamarinMsr ++ [(ln, o.msr)]
      if renameClashes then
        -- Keep the original event name in the semantics, just as for a rule
        -- sharing its name with a lemma. Only the declaration needs a prime.
        o := { o with normal, leanName := some ln }
      else
        o := { o with normal, rule := { o.rule with name := ln },
                      msr := ruleMsr ln o.rule.prems o.acts o.rule.concs }
    outs := outs ++ [o]
  -- D340: Tamarin's check "Unbound variables" (`RuleOut.unbound`), as a warning, and only for a
  -- theory in Tamarin's spelling: the archived theories in the DSL's spelling had passed
  -- Tamarin's check, which exempts the variables of a SAPIC `lookup`.
  if tamarinSpelling then
    for o in outs do
      if o.rule.variantOf.isNone then
        if let v :: _ := o.unbound then
          logWarningAt o.rule.ref (m!"rule `{o.rule.name}`: the variable `{v.sort.pre}{v.name}` occurs in an action or " ++
            m!"a conclusion but in no premise. Tamarin reports this (\"Unbound variables\") unless a SAPIC " ++
            m!"`lookup` binds the variable, and its verdicts can then differ from the rule as it is read here: " ++
            m!"`{v.sort.pre}{v.name}` stands for any {if v.sort == .fresh then "fresh value" else "message"}, " ++
            m!"also for a fresh value that is generated later")
  let mut variantMsr : List (String × String) := []   -- first variant's Lean name ↦ the group
  for (parent, _) in body.variantGroups do
    let p ← desugarRule ctx parent
    let ms := outs.filter (·.rule.variantOf == some parent.name)
    let first := (ms.head?.map fun o => o.leanName.getD o.rule.name).getD ""
    let block := p.msr ++ "\n variants\n" ++
      ",\n".intercalate (ms.map fun o => (tamarinMsr.lookup (o.leanName.getD o.rule.name)).getD o.msr)
    variantMsr := variantMsr ++ [(first, block)]
  let mut sides : List (String × List RuleOut) := []
  if diffMode then
    -- Explicit variants (printed theories) have no counterpart in a bi-system's sides.
    unless body.variantGroups.isEmpty do
      throwErrorAt stx "explicit rule variants in a diff-mode theory are not supported"
    for (side, isLeft) in [("left", true), ("right", false)] do
      let mut so : List RuleOut := []
      for r in body.rules do
        so := so ++ [← desugarRule { ctx with side := some isLeft } r]
      sides := sides ++ [(side, so)]
  return { outs, roots, rewriting, sides, variantMsr }

private def checkFormulas (target : TheoryTarget) (diffMode : Bool) (restrictions : List TRestriction)
    (lemmas : List TLemma) (rewriting : List String) :
    CommandElabM (List TLemma × List String × List DataOnlyTLemma) := do
  -- Decision D101 (lifting D91): a bi-system may have safety restrictions (embedded ones
  -- included); each side must keep its restrictions true at every step.
  if diffMode then
    for r in restrictions do
      unless r.φ.isSafety do
        throwErrorAt r.ref (m!"restriction `{r.name}` is not a safety formula (its guarded normal form " ++
          m!"has an existential quantifier, or it uses `last`); a diff-mode theory may only have " ++
          m!"safety restrictions (decision D101)")
  -- Check global and embedded restrictions before filtering the lemmas (D15, D21).
  for r in restrictions do
    let bad := unsupportedAtoms r.φ
    -- KU restrictions require either a redundancy proof before emitting
    -- trace propositions or a data-only interpretation for graph checking.
    let opts ← getOptions
    let allowKU := target == .semantics && !diffMode &&
      tamarin.corpusLemmas.get opts && (tamarin.certifyRedundantKU.get opts || tamarin.graphData.get opts) &&
      bad.all (·.startsWith "KU(") &&
      (formActions r.φ).all (fun (a, k) => baseName a != "KU" || (a == "KU" && k == 1))
    unless bad.isEmpty || allowKU do
      throwErrorAt r.ref (m!"restriction `{r.name}` uses {", ".intercalate bad}, which cannot be " ++
        m!"translated; omitting a restriction would change the meaning of every lemma " ++
        m!"(design document §5.6). Please rewrite the restriction.")
  let (kept, omitted, dataOnly) ← lemmasInScope diffMode lemmas target
  -- The trace semantics interprets all formula terms modulo the equations. Only the
  -- archived interface imposes its own syntactic normal form here (D339).
  if target == .executable then
    let reducible := rewriting.filter (· != "mult")
    for r in restrictions do checkFormulaTerms reducible s!"restriction `{r.name}`" r.ref r.φ
    for l in kept do checkFormulaTerms reducible s!"lemma `{l.name}`" l.ref l.φ
  return (kept, omitted, dataOnly)

/-- The archived proof interface was written when the reader rejected a variable whose name is
    digits alone, wherever a term or a binder is read (Tamarin reads `2` as a variable, and so
    does the semantics reader). Its theories keep that reading: the archived tests state it. -/
private partial def checkLegacyNumerals (stx : Syntax) : CommandElabM Unit := do
  let k := stx.getKind
  let name? : Option Syntax :=
    if [``Tamarin.DSL.tVar, ``Tamarin.DSL.qMsg, ``Tamarin.DSL.timePlain, ``Tamarin.DSL.tSorted,
        ``Tamarin.DSL.qSorted, ``Tamarin.DSL.bindingDecl, ``Tamarin.DSL.bindingSorted].contains k then some stx[0]
    else if [``Tamarin.DSL.tPub, ``Tamarin.DSL.tFresh, ``Tamarin.DSL.tNat, ``Tamarin.DSL.qTime,
        ``Tamarin.DSL.qFresh, ``Tamarin.DSL.qPub, ``Tamarin.DSL.qNat, ``Tamarin.DSL.timeHash,
        ``Tamarin.DSL.bindingNat].contains k then some stx[1]
    else none
  if let some n := name? then
    let x := (identStr n).takeWhile (· != '.')
    if x != "1" && !x.isEmpty && x.all Char.isDigit then
      throwErrorAt stx "the only number in a term is `1`, the unit of Diffie-Hellman exponents"
  if k == ``Tamarin.DSL.macroDecl then
    for p in stx[2].getSepArgs do
      let x := identStr p
      if x != "1" && !x.isEmpty && x.all Char.isDigit then
        throwErrorAt stx "the only number in a term is `1`, the unit of Diffie-Hellman exponents"
  for c in stx.getArgs do checkLegacyNumerals c

/-- A product built only from public literals. No AC regrouping can
    introduce an inverse or the group unit. -/
private def publicProduct : TTerm → Bool
  | .pubC _ => true
  | .app "mult" [x, y] => publicProduct x && publicProduct y
  | _ => false

/-- A ground DH power with a public literal base and a product of literals
    as exponent is already normal. Its base cannot be a nested power or
    DH_neutral and its exponent cannot be the group unit. The DH fragment
    excludes additional rewrite rules for these symbols. -/
private def groundDHNormal : TTerm → Bool
  | .app "exp" [.pubC _, e] => publicProduct e
  | t => publicProduct t

/-- The cancelling instance of a decryption variant. The two message variables
    of the other member are the plaintext and key. Only pairing, encryption
    and this one decryption are allowed, even after macro expansion. -/
private partial def cancelDecryption (x k m key : TVar) : TTerm → Option TTerm
  | .var v =>
    if v == x then some (.app "senc" [.var m, .var key])
    else if v == k then some (.var key)
    else none
  | .pubC c => some (.pubC c)
  | .app "sdec" [.var y, .var l] => if y == x && l == k then some (.var m) else none
  | .app f args => do
    guard (f == "pair" || f == "senc")
    return .app f (← args.mapM (cancelDecryption x k m key))
  | .tuple args => do return .tuple (← args.mapM (cancelDecryption x k m key))
  | _ => none

/-- For symmetric encryption alone, the only instance rejected by the
    normal-form guard of `sdec(x,k)` on normal values has `x = senc(m,k)`.
    Dropping that guard adds no ground transition when a second, irreducible
    member has exactly the same premises, actions and conclusions on
    cancellation. Rule names are absent from ground instances. In particular,
    a name or argument change in an action must prevent this shortcut. -/
private def cancellationCovered (o : RuleOut) (outs : List RuleOut) (sameActions := true) : Bool := Id.run do
  let [.app "sdec" [.var x, .var k]] := o.normal | return false
  unless x.sort == .msg && k.sort == .msg && x != k do return false
  for sibling in outs do
    unless sibling.rule.variantOf == o.rule.variantOf && sibling.normal.isEmpty do continue
    let [a, b] := sibling.vars | continue
    unless a.sort == .msg && b.sort == .msg && a != b do continue
    -- Compare the exact encodings emitted by ruleSemantics, including
    -- the expansion of tuples into nested pairs.
    let some prems := sibling.rule.prems.mapM factSemantics | continue
    let some acts := sibling.acts.mapM factSemantics | continue
    let some concs := sibling.rule.concs.mapM factSemantics | continue
    for (m, key) in [(a, b), (b, a)] do
      let specialize := fun (f : TFact) => do
        factSemantics { f with args := ← f.args.mapM (cancelDecryption x k m key) }
      if o.rule.prems.mapM specialize == some prems &&
          (!sameActions || o.acts.mapM specialize == some acts) &&
          o.rule.concs.mapM specialize == some concs then
        return true
  return false

/-- Check declaration order, then resolve equations, rules, and formulas against the signature.
    Render the additional signature text only for a file-local consumer. -/
def readTheoryInputs (stx : Syntax) (target : TheoryTarget) : CommandElabM TheoryInputs := do
  modifyEnv (theoryModeExt.setState · none)
  let (items, tamarinSpelling, renames) ← theoryItemsOf stx
  if target == .executable then for it in items do checkLegacyNumerals it
  checkDeclaredBeforeUse items
  let decls ← readDeclarations target items
  let eqs ← readEquations target items decls
  let ctx := { decls.ctx with noUse := eqs.acInfo.filterMap (·.2.2) }
  let body ← readBody items ctx
  let diffMode ← checkTheoryMode stx target decls eqs body
  let rules ← prepareRules stx ctx decls.builtins eqs body diffMode tamarinSpelling (target == .semantics)
  let mut guarded := []
  -- The solver uses explicit members in place of their parent, including any
  -- extra actions. With only irreducible symbols, instantiating a member on
  -- normal values cannot create a redex, so it needs no guard. Inspect all
  -- desugared terms, including macro expansions and nullary applications.
  if target == .semantics then
    let sig := (decls.builtins.filterMap Tamarin.Signature.builtin?).foldl Semantics.Signature.merge {}
    let dh := eqs.all.isEmpty && sig.dh
    -- Free constructors cannot change the normal-form guard. Require the
    -- same rewrite rules and exclude additional equational theories.
    let symmetric := eqs.all.isEmpty && decls.acNames.isEmpty && sig.ac.isEmpty &&
      !sig.dh && !sig.bp && !sig.xor && !sig.multiset && sig.destructors.isEmpty &&
      sig.rules == Semantics.Signature.symmetricEncryption.rules
    for o in rules.outs, idx in [:rules.outs.length] do
      if let some parent := o.rule.variantOf then
        let facts := o.rule.prems ++ o.acts ++ o.rule.concs
        if facts.any (fun f => f.args.any fun t =>
            (termSyms t).any rules.rewriting.contains && !(dh && groundDHNormal t)) &&
            !(symmetric && !sig.nat && cancellationCovered o rules.outs) then
          match o.normal with
          | [.app "sdec" [.var x, .var k]] =>
            if symmetric && cancellationCovered o rules.outs false then
              guarded := (idx, x, k) :: guarded
            else throwErrorAt o.rule.ref m!"rule `{parent}` has explicit variants, whose normal-form guards have no semantics representation"
          | _ => throwErrorAt o.rule.ref m!"rule `{parent}` has explicit variants, whose normal-form guards have no semantics representation"
  let restrictions := rules.outs.flatMap (·.restrictions) ++ body.restrictions
  let (kept, omitted, dataOnly) ← checkFormulas target diffMode restrictions body.lemmas rules.rewriting
  let sigText ← sigCode target decls.builtins decls.userFuns decls.userDestrs decls.destrs decls.acNames
    eqs.acInfo eqs.plain eqs.all eqs.convergent
  let mut outs := rules.outs
  let mut restrictions' := restrictions
  if !guarded.isEmpty then
    -- A generic decryption may fire exactly when x ≠ senc(sdec(x,k),k).
    -- A private action carries the result so that the restriction itself
    -- contains no destructor. The source inspector keeps the original MSR.
    let rn := "Guard'cancel"
    let clashes := fun (a : String × Nat) => a.1 == rn || a.1 == "!" ++ rn
    if outs.any (fun o => (o.leanName.getD o.rule.name) == rn || o.acts.any (·.name == rn)) ||
        body.lemmas.any (fun l => l.name == rn || (formActions l.φ).any clashes) ||
        restrictions.any (fun r => r.name == rn || (formActions r.φ).any clashes) then
      throwErrorAt stx m!"name `{rn}` conflicts with the internal decryption guard"
    let x : TVar := ⟨"x", .msg⟩
    let k : TVar := ⟨"k", .msg⟩
    let m : TVar := ⟨"m", .msg⟩
    let cond := TForm.not (.eq (.var x) (.app "senc" [.var m, .var k]))
    let rf : TForm := .all [x,k,m,⟨"NOW", .time⟩]
      (.imp (.action ⟨rn, false, [.var x, .var k, .var m]⟩ "NOW") cond)
    restrictions' := restrictions' ++ [{ name := rn, ref := stx, φ := rf }]
    outs := outs.mapIdx fun idx o =>
      match guarded.lookup idx with
      | none => o
      | some (u,v) => {o with acts := o.acts ++ [⟨rn, false, [.var u, .var v, .app "sdec" [.var u, .var v]]⟩]}
  let semantics : SemanticsInput := { sigText, outs, restrictions := restrictions', kept, dataOnly }
  return { semantics, prepared := Thunk.mk fun _ => {
    ctx, builtins := decls.builtins, userFuns := decls.userFuns, acNames := decls.acNames, sigText,
    acText := acSymsText eqs.acInfo,
    msrHead := signatureMsr decls.builtins decls.userFuns decls.userDestrs decls.acNames eqs.all eqs.convergent,
    roots := rules.roots, outs := rules.outs, restrictions, lemmas := body.lemmas, kept,
    omitted, diffMode, sides := rules.sides,
    globalRestrs := body.restrictions, variantMsr := rules.variantMsr,
    renames } }

/-- The full checked input used by the executable fixture interface. -/
def readTheory (stx : Syntax) (target : TheoryTarget) : CommandElabM PreparedTheory := do
  return (← readTheoryInputs stx target).prepared.get

end Tamarin.Elab
