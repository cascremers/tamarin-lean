import Tamarin.DSL.SyntaxTree

/-! Expands `#include` and evaluates `#define` and `#ifdef` in source order before reading the theory’s items. -/

open Lean Elab Command

namespace Tamarin.Elab

/-! ## Tamarin's preprocessor (verbatim spthy, D305)

  `#define`, `#ifdef` and `#include` items are evaluated in order before anything else
  (`expandItems`). `#include "p"` reads `p` relative to the directory of the including file
  (for the Lean file: its directory, or `tamarin.includeDir`), with the flags defined so far;
  the flags it defines stay defined after it, as for Tamarin (D83). Items from an included
  file carry the position of the `#include` (errors in them point there); a parse error in an
  included file names the file, line and column. `lake build` does not know about included
  files: changing one does not rebuild the Lean file (as for `include_str`). -/

/-- The state of the preprocessor: the flags defined so far, the texts read (for D72), whether
    any uses Tamarin's spelling, and the files being included (to find cycles). -/
structure PreState where
  flags : List String
  texts : Array String := #[]
  tamarin : Bool := false
  /-- The same file can legitimately be revisited after a guard is defined.
      File and directory are canonicalized separately for relative includes. -/
  stack : List (String × String × List String) := []

/-- The items of the theory in the byte range `[a, b)` of the copy `copy` of a file. -/
def parseItemsAt (copy : Tamarin.DSL.Lex.CopyResult) (fileName : String) (fileMap : FileMap) (a b : Nat)
    (errRef : Option Syntax) (branch := false) : CommandElabM (Array Syntax) := do
  let pmctx : Lean.Parser.ParserModuleContext :=
    { env := ← getEnv, options := ← getOptions, currNamespace := ← getCurrNamespace,
      openDecls := ← getOpenDecls }
  let ictx := Lean.Parser.InputContext.mk copy.text fileName (fileMap := fileMap)
  let p := Lean.Parser.andthenFn Lean.Parser.whitespace
    (Lean.Parser.many (Lean.Parser.categoryParser `titem 0)).fn
  let s0 : Lean.Parser.ParserState := { cache := Lean.Parser.initCacheForInput copy.text, pos := ⟨a⟩ }
  let s := p.run ictx pmctx Tamarin.DSL.tamarinTokenTable s0
  let fail := fun (pos : Nat) (msg : String) => do
    match errRef with
    | some r =>
      let q := fileMap.toPosition ⟨pos⟩
      throwErrorAt r m!"{fileName}:{q.line}:{q.column + 1}: {msg}"
    | none => throwErrorAt (Syntax.atom (SourceInfo.synthetic ⟨pos⟩ ⟨pos⟩) "") msg
  if let some (pos, msg) :=
      -- Of an `#ifdef` branch: the items outside the scope that are its own.
      ({ copy with scope := if branch then copy.branchScope.filterMap fun (br, q, what) =>
            if br == a then some (q, what) else none else copy.scope }).scopeError? then
    fail pos msg
  if !branch then if let some (pos, msg) := copy.misplacedError? then fail pos msg
  if let some e := s.errorMsg then
    fail s.pos.byteIdx ((copy.badAt? s.pos.byteIdx).getD (toString e))
  if s.pos.byteIdx != b && s.pos.byteIdx < copy.text.utf8ByteSize then
    fail s.pos.byteIdx "unexpected text: not an item of the theory"
  return s.stxStack.back.getArgs

/-- Syntax with every position replaced by `r`'s (an item from an included file). -/
partial def repositionTo (r : Syntax) : Syntax → Syntax
  | .node _ k args => .node (SourceInfo.fromRef r) k (args.map (repositionTo r))
  | .atom _ v => .atom (SourceInfo.fromRef r) v
  | .ident _ raw v pre => .ident (SourceInfo.fromRef r) raw v pre
  | .missing => .missing

/-- The items with `#define`, `#ifdef` and `#include` evaluated, in order. `copy`, `fileName`,
    `fileMap` and `dir` are those of the file the items come from (`fileMap.source` is its
    text as written); `incRef` is the top-level `#include` that they come from, if any. -/
partial def expandItems (items : Array Syntax) (copy : Tamarin.DSL.Lex.CopyResult) (fileName : String)
    (fileMap : FileMap) (dir : System.FilePath) (incRef : Option Syntax) :
    StateT PreState CommandElabM (Array Syntax) := do
  let mut out : Array Syntax := #[]
  for it in items do
    let k := it.getKind
    if k == ``Tamarin.DSL.iDefine then
      let f := identStr it[2]
      unless (← get).flags.contains f do
        modify fun st => { st with flags := f :: st.flags }
    else if k == ``Tamarin.DSL.iIfdef then
      let num := fun (i : Nat) => (it[i].isNatLit?).getD 0
      let some (cond, _) := Tamarin.DSL.Lex.condOr it[1].getAtomVal.toUTF8 0
        | throwErrorAt (incRef.getD it) "malformed condition of `#ifdef`"
      let v := cond.eval (← get).flags
      let (thenStart, thenEnd, elseStart, endAt, hasElse) := (num 2, num 3, num 4, num 5, num 6 == 1)
      if !v || hasElse then
        let (start, stop) := if v then (elseStart, endAt) else (thenStart, thenEnd)
        if Tamarin.DSL.Lex.inactiveEnd? fileMap.source.toUTF8 start != some stop then
          throwErrorAt (incRef.getD it) "inactive branch boundary disagrees with tamarin-rs"
      let (a, b) := if v then (thenStart, thenEnd) else (elseStart, endAt)
      if a < b then
        let sub ← parseItemsAt copy fileName fileMap a b incRef (branch := true)
        out := out ++ (← expandItems sub copy fileName fileMap dir incRef)
    else if k == ``Tamarin.DSL.iInclude then
      let rel := Tamarin.DSL.Lex.nameOfLit ((it[2].isStrLit?).getD "")
      let ref := incRef.getD it
      let path := dir / rel
      let text ← try (IO.FS.readFile path : IO String)
        catch _ => throwErrorAt ref m!"#include: cannot read `{path}`"
      let real := (← (IO.FS.realPath path : IO System.FilePath)).toString
      let parent := path.parent.getD dir
      let realDir := (← (IO.FS.realPath parent : IO System.FilePath)).toString
      -- Flags can only grow, so equal sets on the active stack have identical order.
      let frame := (real, realDir, (← get).flags)
      if (← get).stack.contains frame then
        throwErrorAt ref m!"#include: `{path}` includes itself"
      let res := Tamarin.DSL.Lex.spthyCopy text 0 (header := false)
        (rustWhitespace := Tamarin.DSL.tamarin.rustWhitespace.get (← getOptions))
      modify fun st => { st with texts := st.texts.push text, tamarin := st.tamarin || res.tamarin,
                                 stack := frame :: st.stack }
      let fm := FileMap.ofString text
      let sub ← parseItemsAt res path.toString fm 0 text.utf8ByteSize (some ref)
      out := out ++ (← expandItems sub res path.toString fm parent (some ref))
      modify fun st => { st with stack := st.stack.drop 1 }
    else
      out := out.push (match incRef with | some r => repositionTo r it | none => it)
  return out

/-- Tamarin's comments before a theory do nothing. -/
@[command_elab Tamarin.DSL.spthyCommentCmd] def elabSpthyComment : CommandElab := fun stx => do
  if let some cmd := stx[1].getOptional? then elabCommand cmd

/-- The end of a spthy file held verbatim in a Lean file: Tamarin ignores all text after the
    `end` that closes a theory, and so does the `theory` command up to this marker
    (`Lex.endMarker?`). Without the marker, text after `end` is Lean's. -/
syntax (name := Tamarin.DSL.endSpthyCmd) "#end_spthy" : command

@[command_elab Tamarin.DSL.endSpthyCmd] def elabEndSpthy : CommandElab := fun _ => pure ()

end Tamarin.Elab
