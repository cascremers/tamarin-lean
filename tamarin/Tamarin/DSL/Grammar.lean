import Lean
import Tamarin.DSL.NormalizeSpthy

/-! Defines the grammar for `theory … begin … end` and the DSL’s inspection commands. -/

open Lean Elab Command

namespace Tamarin.DSL

/-! ## Tamarin's spelling (verbatim spthy)

  Lean reads `--` as the start of a comment, before any token, so `--[` and `-->` cannot be
  tokens; nor can Lean read `'c'`, `// …` or `/* … */`. A theory is therefore parsed from a
  copy of the source in which, from the theory's name to the line `end` that closes it (and
  the whitespace and comments after that), Tamarin's spelling is replaced by the DSL's (`Lex.spthyCopy`, in
  `Tamarin/DSL/NormalizeSpthy.lean`; design document §7.1, §14 item 22). The copy has the same
  length, so every source position stays valid. Inside the theory, the parser uses only the
  DSL's tokens (`tamarinTokenTable`): Lean's keywords and operators (`in`, `at`, `date(`,
  `<<`, `>>`) are names and characters there, as in Tamarin. So a spthy file can be written
  verbatim below `import Tamarin.DSL` and `open Tamarin.DSL`. -/

/-- The tokens of the DSL's syntax inside a theory (the atoms of the syntax below). Lean's own
    tokens are not among them: inside a theory, `in`, `at` or `date` are names, and `>>` is two
    closing brackets. Tamarin's subterm relation `<<` is two tokens `<` (`fmSubterm`), so that
    `<<a, b>, c>` opens two tuples. -/
def tamarinTokens : List String :=
  ["$", "~", "%", "%+", "(", ")", ",", "{", "}", "⟨", "⟩", "<", ">", "^", "*", "XOR", "⊕", "+",
   "++", "#", "!", "_restrict", "@", "=", "last", "⊤", "⊥", "not", "¬", "&", "∧", "|", "∨",
   "==>", "⇒", "<=>", "⇔", "All", "∀", "Ex", "∃", ".", ";", "?", "⊏", "private", "/", "-", "[", "]",
   "-[", "]->", "->", "all-traces", "exists-trace", "builtins", ":", "functions", "function",
   "equations", "macros", "predicates", "predicate", "rule", "let", "in", "variants",
   "restriction", "axiom", "lemma", "begin", "end", "⟪AC⟫"]

def tamarinTokenTable : Lean.Parser.TokenTable :=
  tamarinTokens.foldl (fun t tk => t.insert tk tk) Lean.Data.Trie.empty

/-- Run `p` on the copy of the input with Tamarin's spelling replaced, with the DSL's tokens
    only. The token cache is reset before and after, since the tables differ. -/
def withTamarinArrowsFn (p : Lean.Parser.ParserFn) : Lean.Parser.ParserFn := fun c s =>
  let res := Lex.spthyCopy c.inputString s.pos.byteIdx
    (rustWhitespace := tamarin.rustWhitespace.get c.options)
  let noCache : Lean.Parser.TokenCacheEntry := { startPos := ⟨c.inputString.utf8ByteSize + 1⟩ }
  let ictx := Lean.Parser.InputContext.mk res.text c.fileName (fileMap := c.fileMap)
  let s := { s with cache := { s.cache with tokenCache := noCache } }
  let s := p.run ictx c.toParserModuleContext tamarinTokenTable s
  -- A public name that the DSL cannot spell: say so, instead of Lean's character-literal error.
  let s := match s.errorMsg, res.badAt? s.pos.byteIdx with
    | some _, some msg => s.setError { unexpected := msg }
    | _, _ => s
  -- Items outside the DSL's scope (SAPIC, accountability, equivalence mode): one error that
  -- names them all, whatever the parser made of them. Those in an `#ifdef` block are not
  -- among them (`CopyResult.branchScope`): the preprocessor reports them for the branch that
  -- is read, as Tamarin reads only that one.
  let s := match res.scopeError? with
    | some (pos, msg) => (s.setPos ⟨pos⟩).setError { unexpected := msg }
    | none => s
  let s := match res.misplacedError? with
    | some (pos, msg) => (s.setPos ⟨pos⟩).setError { unexpected := msg }
    | none => s
  { s with cache := { s.cache with tokenCache := noCache } }

def withTamarinArrows (p : Lean.Parser.Parser) : Lean.Parser.Parser :=
  { p with fn := withTamarinArrowsFn p.fn }

@[combinator_formatter withTamarinArrows]
def withTamarinArrows.formatter (p : Lean.PrettyPrinter.Formatter) : Lean.PrettyPrinter.Formatter := p

@[combinator_parenthesizer withTamarinArrows]
def withTamarinArrows.parenthesizer (p : Lean.PrettyPrinter.Parenthesizer) :
    Lean.PrettyPrinter.Parenthesizer := p

/-! ## Names that start with a digit

  Tamarin's identifiers are runs of letters, digits and `_` that may start with a digit
  (`5G_AV`, `theory 5G_aka`) or be digits alone (the SAPIC translation's `rule 0`, `$10`); Lean
  reads a digit as the start of a number. `tname` reads such a name as an identifier
  (`digitIdent`), and otherwise Lean's `ident`. As a term, Tamarin reads three literals before
  any identifier (`term` in `Theory/Text/Parser/Term.hs`): `1` (the unit of Diffie-Hellman
  exponents), `%1` and `1:nat` (the natural number one); so the name `1` is these, where a
  term stands (`parseTerm`), and a name like any other elsewhere (`$1`, `rule 1`). -/

/-- The end of the run of ASCII letters, digits and `_` from `p`, and whether it has a character
    other than a digit. -/
partial def digitIdentEnd (c : Lean.Parser.ParserContext) (p : String.Pos.Raw) (letter : Bool) :
    String.Pos.Raw × Bool :=
  if c.atEnd p then (p, letter) else
  let ch := c.get p
  if (ch.isAlphanum && ch.toNat < 128) || ch == '_' then digitIdentEnd c (c.next p) (letter || !ch.isDigit)
  else (p, letter)

def digitIdentFn : Lean.Parser.ParserFn := fun c s =>
  let start := s.pos
  if c.atEnd start || !(c.get start).isDigit then s.mkErrorAt "name" start else
  let (stop, _) := digitIdentEnd c start false
  Lean.Parser.mkIdResult start none (Name.mkSimple (c.substring start stop).toString) true c (s.setPos stop)

def digitIdent : Lean.Parser.Parser where
  fn := digitIdentFn
  info := { firstTokens := .tokens ["num"] }

@[combinator_formatter digitIdent]
def digitIdent.formatter : Lean.PrettyPrinter.Formatter := pure ()

@[combinator_parenthesizer digitIdent]
def digitIdent.parenthesizer : Lean.PrettyPrinter.Parenthesizer := pure ()

/-- The end of the run of digits from `p`. -/
partial def digitsEnd (c : Lean.Parser.ParserContext) (p : String.Pos.Raw) : String.Pos.Raw :=
  if !c.atEnd p && (c.get p).isDigit then digitsEnd c (c.next p) else p

/-- The end of the blanks from `p` (in a copy, comments are blanks). -/
partial def blanksEnd (c : Lean.Parser.ParserContext) (p : String.Pos.Raw) : String.Pos.Raw :=
  if !c.atEnd p && (c.get p).isWhitespace then blanksEnd c (c.next p) else p

/-- A name in a theory: Lean's identifier, or a Tamarin name that starts with a digit; either
    followed by `.` and digits, Tamarin's indexed variable `x.1`. As for Tamarin
    (`indexedIdentifier`: the name, the dot and the number are three tokens), blanks may stand
    before and after the dot. The index is a number, and no index is the index 0 (Tamarin's
    `LVar`): `x.0` is `x`, and `z.01` is `z.1`. -/
def tnameFn : Lean.Parser.ParserFn := fun c s =>
  let start := s.pos
  let s := if !c.atEnd start && (c.get start).isDigit then digitIdentFn c s else Lean.Parser.identFn c s
  if s.hasError then s else
  match s.stxStack.back with
  | .ident _ _ val _ =>
    let dot := s.pos
    if !c.atEnd dot && c.get dot == '.' then
      let p := blanksEnd c (c.next dot)
      if !c.atEnd p && (c.get p).isDigit then
        let q := digitsEnd c p
        let base := val.toString (escape := false)
        let idx := (c.substring p q).toString.toNat!
        let name := if idx == 0 then base else base ++ "." ++ toString idx
        Lean.Parser.mkIdResult start none (Name.mkSimple name) true c (s.popSyntax.setPos q)
      else s
    else s
  | _ => s

def tname : Lean.Parser.Parser where
  fn := tnameFn
  info := { firstTokens := .tokens ["ident", "num"] }

@[combinator_formatter tname]
def tname.formatter : Lean.PrettyPrinter.Formatter := pure ()

@[combinator_parenthesizer tname]
def tname.parenthesizer : Lean.PrettyPrinter.Parenthesizer := pure ()

/-! ## Syntax -/

declare_syntax_cat tterm
declare_syntax_cat tfact
declare_syntax_cat taction
declare_syntax_cat ttime
declare_syntax_cat tqvar
declare_syntax_cat tform
declare_syntax_cat tattr
declare_syntax_cat tbuiltin
declare_syntax_cat tfun
declare_syntax_cat teqn
declare_syntax_cat tvariant
declare_syntax_cat tmacro
declare_syntax_cat tpred
declare_syntax_cat tbinding
declare_syntax_cat tarrow
declare_syntax_cat ttraceq
-- `both`: an item may start with a word that is a name elsewhere (`left`, `right`).
declare_syntax_cat titem (behavior := both)

-- Terms. (`$A` is usually read by Lean as an antiquotation node; both forms are handled.)
scoped syntax:max (name := tVar) tname : tterm
scoped syntax:max (name := tPub) ("$" <|> "?") noWs tname : tterm
scoped syntax:max (name := tFresh) "~" noWs tname : tterm
scoped syntax:max (name := tNat) "%" noWs tname : tterm
scoped syntax:max (name := tConst) str : tterm
scoped syntax:max (name := tFreshConst) "~" noWs str : tterm
-- The comma at the end is Tamarin's `commaSep`: of an argument list, not of a tuple (`tupleterm`),
-- which the argument of a unary symbol is (`checkUnaryCommas`).
scoped syntax:max (name := tApp) tname "(" tterm,*,? ")" : tterm
scoped syntax:max (name := tCurly) tname "{" tterm,* "}" tterm:max : tterm
scoped syntax:max (name := tTuple) "⟨" tterm,* "⟩" : tterm
/-- Tamarin's spelling of a tuple. Inside a theory, `<<` and `>>` are not tokens, so
    `<<a, b>, c>` and `<a, <b, c>>` read as nested tuples. -/
scoped syntax:max (name := tTupleA) "<" tterm,* ">" : tterm
-- Diffie-Hellman (builtin `diffie-hellman`): `^` and `*`, left-associative as in Tamarin's
-- parser (`expterm`, `multterm`); `^` binds tighter than `*`, which binds tighter than `+`.
scoped syntax:70 (name := tExp) tterm:70 " ^ " tterm:71 : tterm
scoped syntax:68 (name := tMult) tterm:68 " * " tterm:69 : tterm
-- Exclusive or (builtin `xor`): Tamarin's `a XOR b` and `a ⊕ b`, left-associative (`xorterm`);
-- it binds tighter than `+` and less tightly than `*`.
scoped syntax:67 (name := tXor) tterm:67 " XOR " tterm:68 : tterm
scoped syntax:67 (name := tXor2) tterm:67 " ⊕ " tterm:68 : tterm
-- Natural numbers (builtin `natural-numbers`): Tamarin's `a %+ b`, left-associative (`natterm`);
-- it binds tighter than `+` and less tightly than `XOR`.
scoped syntax:66 (name := tNatPlus) tterm:66 " %+ " tterm:67 : tterm
-- Multiset union (builtin `multiset`): Tamarin's `a + b` and `a ++ b`.
scoped syntax:65 (name := tUnion) tterm:65 " + " tterm:66 : tterm
scoped syntax:65 (name := tUnion2) tterm:65 " ++ " tterm:66 : tterm
scoped syntax:max (name := tParen) "(" tterm ")" : tterm
/-- Tamarin's sorted variable `x:s` (`s` is `msg`, `fresh`, `pub`, `nat` or `node`). As in
    Tamarin, where the name, the colon and the sort are tokens, spaces may stand between them. -/
scoped syntax:max (name := tSorted) tname ":" ident : tterm
-- A timepoint as the argument of a predicate, as in `Exists(#t)`.
scoped syntax:max (name := tTime) "#" noWs tname : tterm

-- Facts and rule actions.
scoped syntax (name := fLin) tname "(" tterm,*,? ")" : tfact
scoped syntax (name := fPers) "!" tname "(" tterm,*,? ")" : tfact
scoped syntax (name := aFact) tfact : taction
scoped syntax (name := aRestrict) "_restrict" "(" tform ")" : taction

-- Formulas.
scoped syntax (name := timeHash) "#" noWs tname : ttime
scoped syntax (name := timePlain) tname : ttime
scoped syntax (name := qMsg) tname : tqvar
scoped syntax (name := qTime) "#" noWs tname : tqvar
scoped syntax (name := qFresh) "~" noWs tname : tqvar
scoped syntax (name := qPub) ("$" <|> "?") noWs tname : tqvar
scoped syntax (name := qNat) "%" noWs tname : tqvar
scoped syntax (name := qSorted) tname ":" ident : tqvar

scoped syntax:max (name := fmAction) tfact " @ " ttime : tform
scoped syntax:max (name := fmPred) tfact : tform
scoped syntax:max (name := fmEq) tterm " = " tterm : tform
-- A formula that starts with `$X` is read by Lean as an antiquotation; this trailing rule
-- turns `$X = t` back into an equation.
scoped syntax:50 (name := fmEqAnti) tform:max " = " tterm : tform
scoped syntax:max (name := fmTimeEq) "#" noWs tname " = " "#" noWs tname : tform
scoped syntax:max (name := fmLess) ttime " < " ttime : tform
-- Tamarin's `<<` is two tokens `<` without space between them (see `tamarinTokens`).
scoped syntax:max (name := fmSubterm) tterm " <" noWs "< " tterm : tform
scoped syntax:max (name := fmSubtermU) tterm " ⊏ " tterm : tform
scoped syntax:max (name := fmLast) "last" "(" ttime ")" : tform
scoped syntax:max (name := fmTrue) "⊤" : tform
scoped syntax:max (name := fmFalse) "⊥" : tform
/-- Tamarin's `T` and `F`: inside a formula, a name on its own (other names are errors). -/
scoped syntax:max (name := fmTF) ident : tform
scoped syntax:max (name := fmParen) "(" tform ")" : tform
scoped syntax:max (name := fmNot) "not " tform:max : tform
scoped syntax:max (name := fmNot') "¬" tform:max : tform
scoped syntax:40 (name := fmAnd) tform:41 " & " tform:40 : tform
scoped syntax:40 (name := fmAnd') tform:41 " ∧ " tform:40 : tform
scoped syntax:35 (name := fmOr) tform:36 " | " tform:35 : tform
scoped syntax:35 (name := fmOr') tform:36 " ∨ " tform:35 : tform
scoped syntax:30 (name := fmImp) tform:31 " ==> " tform:30 : tform
scoped syntax:30 (name := fmImp') tform:31 " ⇒ " tform:30 : tform
scoped syntax:25 (name := fmIff) tform:26 " <=> " tform:26 : tform
scoped syntax:25 (name := fmIff') tform:26 " ⇔ " tform:26 : tform
scoped syntax:max (name := fmAll) "All " tqvar+ (". " <|> "; ") tform : tform
scoped syntax:max (name := fmAll') "∀ " tqvar+ (". " <|> "; ") tform : tform
scoped syntax:max (name := fmEx) "Ex " tqvar+ (". " <|> "; ") tform : tform
scoped syntax:max (name := fmEx') "∃ " tqvar+ (". " <|> "; ") tform : tform

-- Theory items.
scoped syntax (name := attrPlain) ident : tattr
scoped syntax (name := attrVal) ident "=" ident : tattr
scoped syntax (name := attrPrivate) "private" : tattr
scoped syntax (name := builtinName) ident (noWs "-" noWs ident)* : tbuiltin
scoped syntax (name := funDecl) tname "/" num (" [" tattr,*,? "]")? : tfun
scoped syntax (name := eqnDecl) tterm " = " tterm : teqn
scoped syntax (name := macroDecl) tname "(" tname,*,? ")" " = " tterm : tmacro
scoped syntax (name := predDecl) tname "(" tqvar,*,? ")" " <=> " tform : tpred
scoped syntax (name := bindingDecl) tname " = " tterm : tbinding
/-- `let x:msg = t` and `let z:nat = t`: Tamarin's `let` binds a variable of sort msg or nat
    (`letBlock`, `Theory/Text/Parser/Let.hs`), with the sort as a suffix too. -/
scoped syntax (name := bindingSorted) tname ":" ident " = " tterm : tbinding
/-- `let %z = t`: a binding of a natural-number variable (Tamarin's `let`). -/
scoped syntax (name := bindingNat) "%" noWs tname " = " tterm : tbinding
scoped syntax (name := arrowActs) " -[ " taction,*,? " ]-> " : tarrow
scoped syntax (name := arrowNone) " -> " : tarrow
scoped syntax (name := tqAll) "all-traces" : ttraceq
scoped syntax (name := tqEx) "exists-trace" : ttraceq

scoped syntax (name := iBuiltins) "builtins" ": " tbuiltin,+ : titem
scoped syntax (name := iFunctions) "functions" ": " tfun,+ : titem
scoped syntax (name := iFunction) "function" ": " tfun,+ : titem
/-- `equations [convergent]:` (D143): Tamarin's attribute is kept in the signature. -/
scoped syntax (name := iEquations) "equations" (" [" ident "]")? ": " teqn,+ : titem
scoped syntax (name := iMacros) "macros" ": " tmacro,+ : titem
scoped syntax (name := iPredicates) "predicates" ": " tpred,+ : titem
scoped syntax (name := iPredicate) "predicate" ": " tpred,+ : titem
scoped syntax (name := iRule) "rule " tname (" [" tattr,*,? "]")? " : "
  ("let " tbinding+ " in ")? "[" tfact,*,? "]" tarrow "[" tfact,*,? "]" (" variants " tvariant,+)? : titem
/-- An explicit variant of a rule, as Tamarin prints it (`rule (modulo AC) R___VARIANT_1: …`;
    design document §14, item 35). -/
scoped syntax (name := variantDecl) "rule " ("⟪AC⟫ ")? tname (" [" tattr,*,? "]")? " : "
  "[" tfact,*,? "]" tarrow "[" tfact,*,? "]" : tvariant
/-- A rule modulo AC that is not a variant of a rule is one of Tamarin's intruder rules
    (`intrRule` in `Theory/Text/Parser/Rule.hs`), which a printed theory lists. -/
scoped syntax (name := iIntrRule) "rule " "⟪AC⟫ " tname (num)? " : "
  "[" tfact,*,? "]" tarrow "[" tfact,*,? "]" : titem
/-- `axiom` is Tamarin's old name of a restriction. -/
scoped syntax (name := iRestriction) ("restriction " <|> "axiom ") tname (" [" tattr,*,? "]")? " : " tform : titem
scoped syntax (name := iLemma) "lemma " tname (" [" tattr,*,? "]")? " : " (ttraceq)? tform : titem

/-! ### Tamarin's preprocessor (verbatim spthy, D305)

  `#define F` and `#include "p"` are items. An `#ifdef` block is one item that is read without
  parsing its branches (`ifdefBlock`): its condition, and the byte ranges of its two branches
  in the file. The `theory` command evaluates the conditions in order, with the flags of
  `tamarin.flags` and those defined so far, and parses only the branch that is read
  (`expandItems`), so that a branch that is not read may hold anything, as for Tamarin (D83:
  an include in a branch that is not read is not read).

  Both branches respect nested conditionals. The reader also checks the inactive
  branch boundary on the original input before selecting an active branch. -/

/-- The end of an `#ifdef` block whose branches start at `i` (after the condition), in the
    copy: the positions of its `#else` (if any) and of its `#endif`, which close it at nesting
    depth 1. In the copy a `#` before `ifdef`, `else` or `endif` is always a directive, as the
    scanner read it (`Lex.items`): comments are blank there, and a `#` inside a name or a
    string is written as another byte (`Lex.nameOfLit`). -/
def ifdefEnd (src : ByteArray) (i : Nat) : Option (Option Nat × Nat) := Id.run do
  let mut depth := 1
  let mut k := i
  let mut elseAt : Option Nat := none
  while k < src.size do
    if Lex.byteAt src k == '#'.toUInt8 then
      let w := Lex.directiveAt src k
      if w == "ifdef" then depth := depth + 1
      else if w == "else" && depth == 1 then elseAt := some k
      else if w == "endif" then
        depth := depth - 1
        if depth == 0 then return some (elseAt, k)
    k := k + 1
  return none

/-- An `#ifdef` block: the atoms `#ifdef` and the condition, then the start and end of the
    branch that is read if the condition holds, and of the other one, and whether the block
    has an `#else`. -/
def ifdefBlockFn : Lean.Parser.ParserFn := fun c s =>
  let src := c.inputString.toUTF8
  let i := s.pos.byteIdx
  if Lex.directiveAt src i != "ifdef" then s.mkErrorAt "#ifdef" s.pos else
  match Lex.condOr src (i + 6) with
  | none => s.mkErrorAt "a condition of `#ifdef`: flags with `not`, `&`, `|` and parentheses" ⟨i + 6⟩
  | some (_, condEnd) =>
  match ifdefEnd src condEnd with
  | none => s.mkErrorAt "#endif (this #ifdef has none)" s.pos
  | some (elseAt, endAt) =>
    let (thenEnd, elseStart) := match elseAt with
      | some e => (e, e + 5)
      | none => (endAt, endAt)
    let after := endAt + 6
    let num := fun (n : Nat) => Syntax.mkNumLit (toString n)
    let s := s.pushSyntax (Syntax.atom (SourceInfo.synthetic s.pos ⟨after⟩) "#ifdef")
    let s := s.pushSyntax (mkAtom (Lex.text src (i + 6) condEnd))
    let s := s.pushSyntax (num condEnd) |>.pushSyntax (num thenEnd)
    let s := s.pushSyntax (num elseStart) |>.pushSyntax (num endAt)
    let s := s.pushSyntax (num (if elseAt.isSome then 1 else 0))
    Lean.Parser.whitespace c (s.setPos ⟨after⟩)

def ifdefBlock : Lean.Parser.Parser where
  fn := ifdefBlockFn
  info := { firstTokens := .tokens ["#"] }

@[combinator_formatter ifdefBlock]
def ifdefBlock.formatter : Lean.PrettyPrinter.Formatter := pure ()

@[combinator_parenthesizer ifdefBlock]
def ifdefBlock.parenthesizer : Lean.PrettyPrinter.Parenthesizer := pure ()

/-- Tamarin's rule with its own rules for the two sides (`rule R: … left rule R: … right rule
    R: …`, `Rule.hs` `diffRule`): read, and rejected by the elaborator. -/
scoped syntax (name := iRuleSide) (&"left" <|> &"right") titem : titem
scoped syntax (name := iIfdef) ifdefBlock : titem
scoped syntax (name := iDefine) atomic("#" noWs &"define") tname : titem
scoped syntax (name := iInclude) atomic("#" noWs &"include") str : titem

/-- The name, `begin`, the items and `end` of a theory, in Tamarin's spelling or the DSL's (see
    above). -/
def theoryItems : Lean.Parser.Parser :=
  withTamarinArrows (tname >> Lean.Parser.symbol "begin" >>
    Lean.Parser.many (Lean.Parser.categoryParser `titem 0) >> Lean.Parser.symbol "end")

scoped syntax (name := theoryCmd) "theory " theoryItems : command
scoped syntax (name := msrCmd) "#tamarin_msr " ident : command
scoped syntax (name := expandCmd) "#tamarin_expand " ident : command

/-! ## Inspection commands -/

macro_rules
  | `(#tamarin_msr $x:ident) => `(#eval IO.println ($(mkIdent (x.getId ++ `msr)) : String))

macro_rules
  | `(#tamarin_expand $x:ident) => `(#eval IO.println ($(mkIdent (x.getId ++ `expansion)) : String))

/-! ## Tamarin's comments before `theory` (verbatim spthy) -/

/-- Tamarin's comments `// …` and `/* … */` before a theory (a file's header), with the
    whitespace (tabs too) and the comments after them. -/
def spthyCommentFn : Lean.Parser.ParserFn := fun c s =>
  let src := c.inputString.toUTF8
  let i := s.pos.byteIdx
  match Lex.tamarinComment? src i with
  | none => s.mkErrorAt "a Tamarin comment" s.pos
  | some _ =>
    let j := Id.run do
      let mut j := i
      while j < src.size do
        let b := Lex.byteAt src j
        if Lex.isBlank b || b == 10 then
          j := j + 1
          continue
        let u := Lex.uniSpace src j
        if u > 0 then
          j := j + u
          continue
        match Lex.tamarinComment? src j with
        | some k => j := k
        | none => break
      return j
    let s := s.pushSyntax (Syntax.atom (SourceInfo.synthetic s.pos ⟨j⟩) "/*")
    s.setPos ⟨j⟩

def spthyComment : Lean.Parser.Parser where
  fn := spthyCommentFn
  info := { firstTokens := .tokens ["/", "//"] }

@[combinator_formatter spthyComment]
def spthyComment.formatter : Lean.PrettyPrinter.Formatter := pure ()

@[combinator_parenthesizer spthyComment]
def spthyComment.parenthesizer : Lean.PrettyPrinter.Parenthesizer := pure ()

/-- Tamarin's comments before a theory: they do nothing. The command after them is part of
    this one, so that `set_option tamarin.flags "F" in` before a file's header comment holds
    for the theory. -/
scoped syntax (name := spthyCommentCmd) spthyComment (command)? : command

end Tamarin.DSL
