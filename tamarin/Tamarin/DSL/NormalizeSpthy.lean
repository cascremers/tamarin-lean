import Lean

/-! Adapts Tamarin’s `.spthy` spelling for the Lean parser while preserving the byte positions used in diagnostics. -/

namespace Tamarin.DSL

register_option tamarin.rustWhitespace : Bool := {
  defValue := false
  descr := "use tamarin-rs whitespace, including after the opening quote of a public name"
}

register_option tamarin.flags : String := {
  defValue := ""
  descr := "the flags that are set for `#ifdef` in a theory (Tamarin's `-D`), separated by commas or spaces"
}

register_option tamarin.namespaceSuffix : String := {
  defValue := ""
  descr := "appended to the theory's name to form the namespace of its declarations, so that two readings of one file with different flags can be imported together (D414)"
}

register_option tamarin.includeDir : String := {
  defValue := ""
  descr := "the directory against which a theory's `#include` paths are resolved (default: the Lean file's directory; a relative path is relative to it)"
}

namespace Lex

/-- The byte at `i`, or 0 after the end. -/
@[inline] def byteAt (s : ByteArray) (i : Nat) : UInt8 := if i < s.size then s.get! i else 0

@[inline] def ch (c : Char) : UInt8 := c.toUInt8

@[inline] def isLetter (c : UInt8) : Bool := (c ≥ 65 && c ≤ 90) || (c ≥ 97 && c ≤ 122)

@[inline] def isDigit (c : UInt8) : Bool := c ≥ 48 && c ≤ 57

/-- A byte of a Tamarin name (ASCII letters, digits and `_`). -/
@[inline] def isWord (c : UInt8) : Bool := isLetter c || isDigit c || c == 95

/-- A byte that can continue a Lean name (non-ASCII bytes count: they may be letters). -/
@[inline] def isIdRest (c : UInt8) : Bool := isWord c || c ≥ 128 || c == ch '\'' || c == ch '!' || c == ch '?'

/-! Tamarin's whitespace is Haskell's `isSpace`: U+0020, U+0009–U+000D, U+00A0, and the
    characters of the category `Zs` (U+1680, U+2000–U+200A, U+202F, U+205F, U+3000). Rust also skips
    U+0085, U+2028 and U+2029. -/

/-- ASCII whitespace other than a newline. -/
@[inline] def isBlank (c : UInt8) : Bool :=
  c == 32 || c == 9 || c == 13 || c == 11 || c == 12

/-- The length in bytes of a non-ASCII whitespace character at `i`, or 0. -/
def uniSpace (s : ByteArray) (i : Nat) (rust := false) : Nat :=
  let a := byteAt s i
  let b := byteAt s (i + 1)
  let c := byteAt s (i + 2)
  if a == 0xC2 && (b == 0xA0 || (rust && b == 0x85)) then 2
  else if a == 0xE1 && b == 0x9A && c == 0x80 then 3
  else if a == 0xE2 && b == 0x80 && ((c ≥ 0x80 && c ≤ 0x8A) || c == 0xAF) then 3
  else if rust && a == 0xE2 && b == 0x80 && (c == 0xA8 || c == 0xA9) then 3
  else if a == 0xE2 && b == 0x81 && c == 0x9F then 3
  else if a == 0xE3 && b == 0x80 && c == 0x80 then 3
  else 0

/-- The character before `i` can be part of a name as Lean reads names (`Lean.isIdRest`:
    letters, digits, `_`, `'`, `!`, `?`, Greek and letter-like characters, subscripts). The
    copy is parsed by Lean's identifier parser, so this decides whether a word or a `'` at `i`
    starts a token or continues a name; an operator such as `⊕` or `¬` does not continue one. -/
def afterName (s : ByteArray) (i : Nat) : Bool := Id.run do
  if i == 0 then return false
  -- The first byte of the character that ends before `i`.
  let mut k := i - 1
  while k > 0 && byteAt s k ≥ 0x80 && byteAt s k < 0xC0 do k := k - 1
  match String.fromUTF8? (s.extract k i) with
  | some str => return str.toList.all Lean.isIdRest
  | none => return false

/-- The text that a string of the copy stands for: the copy writes `"`, `\` and `#` inside a
    name `'…'` or a string as the bytes 1, 2 and 3 (a copy has the length of its source; a `#`
    of the copy is then always a token of its own). -/
def nameOfLit (s : String) : String :=
  s.map fun c => if c == Char.ofNat 1 then '"' else if c == Char.ofNat 2 then '\\'
    else if c == Char.ofNat 3 then '#' else c

/-- The end of the name that starts at `i`. -/
def wordEnd (s : ByteArray) (i : Nat) : Nat := Id.run do
  let mut j := i
  while j < s.size && isWord (byteAt s j) do j := j + 1
  return j

def text (s : ByteArray) (i j : Nat) : String :=
  String.fromUTF8! (s.extract i j)

/-- The name that starts at `i` (empty if none). -/
def wordAt (s : ByteArray) (i : Nat) : String := text s i (wordEnd s i)

/-- The end of the line that `i` is on (the position of its newline, or the end). -/
def lineEnd (s : ByteArray) (i : Nat) : Nat := Id.run do
  let mut j := i
  while j < s.size && byteAt s j != 10 do j := j + 1
  return j

/-- Only whitespace before `i` on its line. -/
def atLineStart (s : ByteArray) (i : Nat) : Bool := Id.run do
  let mut j := i
  while j > 0 do
    let c := byteAt s (j - 1)
    if c == 10 then return true
    if !isBlank c then return false
    j := j - 1
  return true

/-- The end of a block comment that starts at `i` with `o₁ o₂` and ends with `c₁ c₂`; such
    comments nest (Tamarin's `nestedComments = True`, and Lean's). -/
def blockEnd (s : ByteArray) (i : Nat) (o₁ o₂ c₁ c₂ : UInt8) : Nat := Id.run do
  let mut depth := 1
  let mut j := i + 2
  while j < s.size && depth > 0 do
    if byteAt s j == o₁ && byteAt s (j + 1) == o₂ then
      depth := depth + 1
      j := j + 2
    else if byteAt s j == c₁ && byteAt s (j + 1) == c₂ then
      depth := depth - 1
      j := j + 2
    else j := j + 1
  return j

/-- A Tamarin comment starts at `i`; its end. -/
def tamarinComment? (s : ByteArray) (i : Nat) : Option Nat :=
  if byteAt s i == ch '/' && byteAt s (i + 1) == ch '/' then some (lineEnd s i)
  else if byteAt s i == ch '/' && byteAt s (i + 1) == ch '*' then some (blockEnd s i (ch '/') (ch '*') (ch '*') (ch '/'))
  else none

/-- A Lean comment starts at `i` (not a rule arrow `--[`, `-->`); its end. -/
def leanComment? (s : ByteArray) (i : Nat) : Option Nat :=
  if byteAt s i == ch '-' && byteAt s (i + 1) == ch '-' && byteAt s (i + 2) != ch '[' && byteAt s (i + 2) != ch '>' then
    some (lineEnd s i)
  else if byteAt s i == ch '/' && byteAt s (i + 1) == ch '-' then some (blockEnd s i (ch '/') (ch '-') (ch '-') (ch '/'))
  else none

/-- The next position at or after `i` that is not whitespace or a comment. -/
def skipWs (s : ByteArray) (i : Nat) : Nat := Id.run do
  let mut j := i
  while j < s.size do
    let c := byteAt s j
    if isBlank c || c == 10 then j := j + 1; continue
    let u := uniSpace s j
    if u > 0 then j := j + u; continue
    match tamarinComment? s j with
    | some k => j := k; continue
    | none => pure ()
    match leanComment? s j with
    | some k => j := k; continue
    | none => pure ()
    break
  return j

/-- A formal comment (`text{* … *}`, `section{* … *}`) starts at `i`; its end. In its body a
    backslash takes the next character with it (Tamarin's `formalComment`). -/
def formalComment? (s : ByteArray) (i : Nat) : Option Nat := Id.run do
  let j := wordEnd s i
  if j == i || !(List.range (j - i)).all (fun k => isLetter (byteAt s (i + k))) then return none
  unless byteAt s j == ch '{' && byteAt s (j + 1) == ch '*' do return none
  let mut k := j + 2
  while k < s.size && !(byteAt s k == ch '*' && byteAt s (k + 1) == ch '}') do
    k := k + (if byteAt s k == ch '\\' then 2 else 1)
  return some (min s.size (k + 2))

/-- The preprocessor directive at `i` (`ifdef`, `else`, `endif`, `define`, `include`), or "".
    For Tamarin a directive is a symbol, which needs no word boundary after it: `#endifrule`
    is `#endif` and `rule`. -/
def directiveAt (s : ByteArray) (i : Nat) : String :=
  if byteAt s i != ch '#' then "" else
  (["ifdef", "else", "endif", "define", "include"].find? fun d =>
    let o := d.toUTF8
    (List.range o.size).all fun k => byteAt s (i + 1 + k) == o.get! k).getD ""

/-- One of Tamarin's preprocessor directives starts at `i`. -/
def directive? (s : ByteArray) (i : Nat) : Bool := directiveAt s i != ""

/-- The next position at or after `i` that is not whitespace or one of Tamarin's comments (what
    Tamarin's lexer skips after a token). -/
def skipTamarinWs (s : ByteArray) (i : Nat) (rust := false) : Nat := Id.run do
  let mut j := i
  while j < s.size do
    let c := byteAt s j
    if isBlank c || c == 10 then j := j + 1; continue
    let u := uniSpace s j rust
    if u > 0 then j := j + u; continue
    match tamarinComment? s j with
    | some k => j := k; continue
    | none => pure ()
    break
  return j

/-- The symbol `sym` at `i`, after whitespace and comments; the position after it. -/
def symbol? (s : ByteArray) (i : Nat) (sym : String) : Option Nat :=
  let i := skipTamarinWs s i
  let o := sym.toUTF8
  if (List.range o.size).all (fun k => byteAt s (i + k) == o.get! k) then some (i + o.size) else none

/-- The name at `i`, after whitespace and comments, and the position after it; `none` if
    there is none. -/
def name? (s : ByteArray) (i : Nat) : Option (String × Nat) :=
  let i := skipTamarinWs s i
  let j := wordEnd s i
  if j == i then none else some (text s i j, j)

/-- The position after the `)` that closes the `(` at `i`; comments, `'…'` names and strings
    are skipped. -/
def parenEnd? (s : ByteArray) (i : Nat) : Option Nat := Id.run do
  let mut depth := 0
  let mut j := i
  while j < s.size do
    let c := byteAt s j
    match tamarinComment? s j with
    | some k => j := k; continue
    | none => pure ()
    if c == ch '(' then depth := depth + 1
    else if c == ch ')' then
      depth := depth - 1
      if depth == 0 then return some (j + 1)
    else if c == ch '"' then
      j := j + 1
      while j < s.size && byteAt s j != ch '"' do j := j + 1
    else if c == ch '\'' then
      j := j + 1
      while j < s.size && byteAt s j != ch '\'' && byteAt s j != 10 do j := j + 1
    j := j + 1
  return none

/-! ### Proof scripts and tactics

Tamarin's parser has no lines. The end of a proof script or of a `tactic:` item is where its
grammar ends, so the two grammars are followed here (`Theory/Text/Parser/Proof.hs`,
`Tactics.hs`); a goal `solve( … )` is skipped as a parenthesised text. Where the text does not
follow the grammar, Tamarin has a parse error, and the copy keeps the text, for an error of
the reader's. -/

/-- `proofMethod`: the position after the proof method at `i`. -/
def proofMethodEnd? (s : ByteArray) (i : Nat) : Option Nat := do
  let (w, j) ← name? s i
  if ["sorry", "simplify", "contradiction", "induction", "INVALIDATED", "UNFINISHABLE"].contains w then
    return j
  if w == "solve" then
    let k := skipTamarinWs s j
    if byteAt s k == ch '(' then return ← parenEnd? s k
  none

mutual
/-- `proofSkeleton`: `SOLVED`, `by` and a method, or a method followed by its cases
    (`case c … next case d … qed`) or by the rest of the proof. The position after it. -/
partial def proofSkeletonEnd? (s : ByteArray) (i : Nat) : Option Nat := do
  let (w, j) ← name? s i
  if w == "SOLVED" then return j
  if w == "by" then return ← proofMethodEnd? s j
  let m ← proofMethodEnd? s i
  match name? s m with
  | some ("qed", k) => return k
  | some ("case", _) => proofCasesEnd? s m
  | _ => proofSkeletonEnd? s m
/-- The cases of a proof method, from a `case` on, to the position after their `qed`. -/
partial def proofCasesEnd? (s : ByteArray) (i : Nat) : Option Nat := do
  let ("case", j) ← name? s i | none
  let (_, j) ← name? s j
  let j ← proofSkeletonEnd? s j
  match name? s j with
  | some ("qed", k) => return k
  | some ("next", k) => proofCasesEnd? s k
  | _ => none
end

/-- A function of a tactic with its parameters (`function`: a name and strings) starts at `i`,
    after an optional `not` or `¬`; the position after it. -/
def tacticFunctionEnd? (s : ByteArray) (i : Nat) : Option Nat := do
  let i := ((symbol? s i "¬").orElse fun _ => symbol? s i "not").getD i
  let (_, j) ← name? s i
  -- One or more strings. The quotes are symbols (`doubleQuoted`): whitespace and comments
  -- after the opening one are skipped.
  let mut j := skipTamarinWs s (← symbol? s j "\"")
  let mut last := j
  while true do
    while j < s.size && byteAt s j != ch '"' do j := j + 1
    if j ≥ s.size then none
    last := j + 1
    match symbol? s last "\"" with
    | some k => j := skipTamarinWs s k
    | none => break
  return last

/-- `disjuncts`: functions joined by `&`, `∧`, `|`, `∨`. -/
partial def tacticDisjunctsEnd? (s : ByteArray) (i : Nat) : Option Nat := do
  let j ← tacticFunctionEnd? s i
  match ["&", "∧", "|", "∨"].findSome? (symbol? s j) with
  | some k => tacticDisjunctsEnd? s k
  | none => return j

/-- `tactic`: the position after the `tactic:` item whose keyword is at `i`: its name, an
    optional `presort:`, then `prio:` blocks and `deprio:` blocks. -/
def tacticEnd? (s : ByteArray) (i : Nat) : Option Nat := do
  let ("tactic", j) ← name? s i | none
  let j ← symbol? s j ":"
  let (_, j) ← name? s j
  let mut j := j
  if let some ("presort", k) := name? s j then
    if let some k := symbol? s k ":" then
      let (_, k) ← name? s k
      j := k
  for kw in ["prio", "deprio"] do
    while true do
      let some (w, k) := name? s j | break
      unless w == kw do break
      let some k := symbol? s k ":" | break
      let mut k := k
      if let some b := symbol? s k "{" then
        let (_, b) ← name? s b
        k ← symbol? s b "}"
      -- one or more `disjuncts`
      k ← tacticDisjunctsEnd? s k
      while true do
        match tacticDisjunctsEnd? s k with
        | some k' => k := k'
        | none => break
      j := k
  return j

/-! ### Heuristics and attributes

Tamarin's parsers for a `heuristic:` item and for the attribute lists of rules and lemmas
(`Theory/Text/Parser/Signature.hs`, `Rule.hs`, `Lemma.hs`, `Token.hs`), on bytes: an attribute
may hold text that brackets and quotes do not delimit (`process=|…|`, `heuristic={a]b}`). -/

/-- Spaces (the character only) from `i` on. -/
def skipSpaces (s : ByteArray) (i : Nat) : Nat := Id.run do
  let mut j := i
  while byteAt s j == 32 do j := j + 1
  return j

/-- `many1 goalRanking`: rankings by letters, `{tactic}`, or `o "oracle"`; the position after
    them. -/
def goalRankingsEnd? (s : ByteArray) (i : Nat) : Option Nat := Id.run do
  let mut j := i
  let mut any := false
  while true do
    let c := byteAt s j
    if c == ch 'o' || c == ch 'O' then
      j := skipSpaces s (j + 1)
      if byteAt s j == ch '"' then
        let mut k := j + 1
        while k < s.size && byteAt s k != ch '"' && byteAt s k != 10 && byteAt s k != 13 do k := k + 1
        if byteAt s k == ch '"' && k > j + 1 then j := skipSpaces s (k + 1)
    else if c == ch '{' then
      j := skipSpaces s (j + 1)
      let mut k := j
      while k < s.size && !(["\"", "\n", "\r", "{", "}"].any fun x => byteAt s k == x.toUTF8.get! 0) do k := k + 1
      if k > j then
        unless byteAt s k == ch '}' do return none
        j := skipSpaces s (k + 1)
    else if isLetter c then
      while isLetter (byteAt s j) do j := j + 1
      j := skipSpaces s j
    else break
    any := true
  return if any then some j else none

/-- `betweenMatching` with `manyCharsExcept`: text between two matching symbols, without
    either of them inside. -/
def betweenMatching? (s : ByteArray) (i : Nat) : Option Nat := do
  let (l, r) ← [('"', '"'), ('\'', '\''), ('(', ')'), ('[', ']'), ('{', '}'), ('|', '|'), ('<', '>')].find?
    fun (l, _) => byteAt s i == ch l
  let mut k := skipTamarinWs s (i + 1)
  while k < s.size && byteAt s k != ch l && byteAt s k != ch r do k := k + 1
  k := skipTamarinWs s k
  if byteAt s k == ch r then some (skipTamarinWs s (k + 1)) else none

/-- `ruleAttribute`; the position after it (and the whitespace after it). -/
def ruleAttrEnd? (s : ByteArray) (i : Nat) : Option Nat := do
  if let some j := (symbol? s i "colour=").orElse fun _ => symbol? s i "color=" then
    let j := skipTamarinWs s j
    let quoted := byteAt s j == ch '\''
    let mut k := if quoted then skipTamarinWs s (j + 1) else j
    if byteAt s k == ch '#' then k := skipTamarinWs s (k + 1)
    let h := k
    while isDigit (byteAt s k) || (byteAt s k ≥ ch 'a' && byteAt s k ≤ ch 'f') || (byteAt s k ≥ ch 'A' && byteAt s k ≤ ch 'F') do k := k + 1
    if k == h then none
    if quoted then k ← symbol? s k "'"
    return skipTamarinWs s k
  if let some j := symbol? s i "process=" then return ← betweenMatching? s (skipTamarinWs s j)
  if let some j := (symbol? s i "no_derivcheck").orElse fun _ => symbol? s i "issapicrule" then
    return skipTamarinWs s j
  if let some j := symbol? s i "role=" then
    let j := skipTamarinWs s j
    unless byteAt s j == ch '\'' || byteAt s j == ch '"' do none
    let mut k := skipTamarinWs s (j + 1)
    while k < s.size && byteAt s k != ch '\'' && byteAt s k != ch '"' do k := k + 1
    if k ≥ s.size then none
    return skipTamarinWs s (k + 1)
  let j ← symbol? s i "x-"
  let k := wordEnd s j
  if k == j then none
  let k := skipTamarinWs s k
  if byteAt s k == ch '=' then betweenMatching? s (skipTamarinWs s (k + 1)) else some k

/-- `lemmaAttribute`; the position after it (and the whitespace after it). -/
def lemmaAttrEnd? (s : ByteArray) (i : Nat) : Option Nat := do
  let (w, j) ← name? s i
  let j := skipTamarinWs s j
  if ["typing", "sources", "reuse", "diff_reuse", "use_induction", "left", "right"].contains w then return j
  unless byteAt s j == ch '=' do none
  let j := skipTamarinWs s (j + 1)
  if w == "hide_lemma" then
    let k := wordEnd s j
    if k == j then none else return skipTamarinWs s k
  if w == "heuristic" then return skipTamarinWs s (← goalRankingsEnd? s j)
  if w == "output" then
    -- a list of names
    unless byteAt s j == ch '[' do none
    let mut k := skipTamarinWs s (j + 1)
    while byteAt s k != ch ']' do
      let e := wordEnd s k
      if e == k then none
      k := skipTamarinWs s e
      if byteAt s k == ch ',' then k := skipTamarinWs s (k + 1)
      else unless byteAt s k == ch ']' do none
    return skipTamarinWs s (k + 1)
  none

/-- Tamarin's `list` of attributes that opens at `i` with `[`: its elements (start, end, the
    comma after it) and the position after its `]`. `none` if it is not one. -/
def attrList? (s : ByteArray) (i : Nat) (attr : ByteArray → Nat → Option Nat) :
    Option (List (Nat × Nat × Option Nat) × Nat) := Id.run do
  let mut out := []
  let mut k := skipTamarinWs s (i + 1)
  while byteAt s k != ch ']' do
    let some e := attr s k | return none
    if byteAt s e == ch ',' then
      out := out ++ [(k, e, some e)]
      k := skipTamarinWs s (e + 1)
    else if byteAt s e == ch ']' then
      out := out ++ [(k, e, none)]
      k := e
    else return none
  return some (out, k + 1)

/-- The end of the `'…'` name that starts at `i` (the position of its closing quote), if the
    line has one. Tamarin's lexer skips whitespace and comments after the opening quote
    (`singleQuoted`: the quote is a `symbol`), so the name's text starts after them, and its
    line is the one that the text starts on. -/
def quoteEnd? (s : ByteArray) (i : Nat) (rust := false) : Option Nat := Id.run do
  let mut j := skipTamarinWs s (i + 1) rust
  while j < s.size do
    let c := byteAt s j
    if c == ch '\'' then return some j
    if c == 10 then return none
    j := j + 1
  return none

/-- The closing quote of a quoted formula that opens at `i`: comments and `'…'` names are
    skipped. -/
def formulaEnd? (s : ByteArray) (i : Nat) : Option Nat := Id.run do
  let mut j := i + 1
  while j < s.size do
    let c := byteAt s j
    if c == ch '"' then return some j
    match tamarinComment? s j with
    | some k => j := k; continue
    | none => pure ()
    if c == ch '\'' then
      match quoteEnd? s j with
      | some k => j := k + 1; continue
      | none => pure ()
    j := j + 1
  return none

/-- The `"` at `i` opens a quoted formula, not a string constant at the start of a formula in
    the DSL's spelling (`lemma L : "a" = x`): after its closing quote comes no operator. -/
def opensFormula (s : ByteArray) (i : Nat) : Bool :=
  match formulaEnd? s i with
  | none => false
  | some j =>
    let k := skipWs s (j + 1)
    let c := byteAt s k
    !(c == ch '=' || c == ch '<' || c == ch ',' || c == ch ')' || c == ch '>' || c == ch ']' ||
      c == ch '+' || c == ch '^' || c == ch '*' || c == ch '%' || wordAt s k == "XOR" ||
      -- `⊕` (E2 8A 95) and `⊏` (E2 8A 8F)
      (c == 0xE2 && byteAt s (k + 1) == 0x8A && (byteAt s (k + 2) == 0x95 || byteAt s (k + 2) == 0x8F)))

/-- The end of the bracketed list that opens at `i` (after its `]`), skipping quotes. -/
def bracketEnd (s : ByteArray) (i : Nat) : Nat := Id.run do
  let mut depth := 0
  let mut j := i
  while j < s.size do
    let c := byteAt s j
    if c == ch '[' then depth := depth + 1
    else if c == ch ']' then
      depth := depth - 1
      if depth == 0 then return j + 1
    else if c == ch '"' then
      j := j + 1
      while j < s.size && byteAt s j != ch '"' do j := j + 1
    else if c == ch '\'' then
      match quoteEnd? s j with
      | some k => j := k
      | none => pure ()
    j := j + 1
  return j

/-- An attribute that the DSL reads, in `[i, j)`: a name, or `name = name`. -/
def simpleAttr (s : ByteArray) (i j : Nat) : Bool := Id.run do
  let j := Id.run do
    -- without the whitespace and comments at its end
    let mut e := i
    let mut k := i
    while k < j do
      let k' := skipWs s k
      if k' > k then k := k' else
        k := k + 1
        e := k
    return e
  let mut k := skipWs s i
  let mut names := 0
  while k < j do
    let c := byteAt s k
    unless isLetter c || c == 95 || c ≥ 128 do return false
    while k < j && (isWord (byteAt s k) || byteAt s k ≥ 128) do k := k + 1
    names := names + 1
    k := skipWs s k
    if k < j && byteAt s k == ch '=' && names == 1 then k := skipWs s (k + 1)
    else break
  return names ≥ 1 && k ≥ j

/-- The elements of the bracketed list `[i, e)` (`s[i] = '['`, `s[e-1] = ']'`): for each, its
    start, its end, and the position of the comma after it (if any). -/
def listElements (s : ByteArray) (i e : Nat) : List (Nat × Nat × Option Nat) := Id.run do
  let mut out := []
  let mut a := i + 1
  let mut k := i + 1
  let mut depth := 0
  while k < e - 1 do
    let c := byteAt s k
    if let some ce := (tamarinComment? s k).orElse fun _ => leanComment? s k then
      k := ce
      continue
    if c == ch '"' then
      k := k + 1
      while k < e - 1 && byteAt s k != ch '"' do k := k + 1
    else if c == ch '(' || c == ch '[' || c == ch '{' then depth := depth + 1
    else if c == ch ')' || c == ch ']' || c == ch '}' then depth := depth - 1
    else if c == ch ',' && depth == 0 then
      out := out ++ [(a, k, some k)]
      a := k + 1
    k := k + 1
  if skipWs s a < e - 1 then out := out ++ [(a, e - 1, none)]
  return out

/-- A list of fact annotations (`+`, `++`, `-`, `no_precomp`: Tamarin's `factAnnotation`) opens
    at `i`; its end. -/
def factAnnotation? (s : ByteArray) (i : Nat) : Option Nat := Id.run do
  let j := bracketEnd s i
  let inner := (text s (i + 1) (j - 1)).splitOn ","
  let inner := if inner.getLast?.map (·.trimAscii.toString) == some "" then inner.dropLast else inner
  if inner.all (fun a => ["+", "++", "-", "no_precomp"].contains a.trimAscii.toString) then some j else none

/-- A line of at least ten `=` starts at `i` (Tamarin's summary block). -/
def equalsLine (s : ByteArray) (i : Nat) : Bool :=
  (List.range 10).all (fun k => byteAt s (i + k) == ch '=')

/-! ### `#ifdef` conditions -/

/-- The condition of an `#ifdef` (Tamarin's `FlagFormula`). -/
inductive Cond where
  | flag (name : String)
  | not (c : Cond)
  | and (c d : Cond)
  | or (c d : Cond)

def Cond.eval (flags : List String) : Cond → Bool
  | .flag f => flags.contains f
  | .not c => !c.eval flags
  | .and c d => c.eval flags && d.eval flags
  | .or c d => c.eval flags || d.eval flags

/-- One of the operators `ops` (strings) at `i`, after whitespace; the position after it. -/
def condOp? (s : ByteArray) (i : Nat) (ops : List String) : Option Nat :=
  let i := skipTamarinWs s i (rust := true)
  ops.findSome? fun op =>
    let o := op.toUTF8
    if (List.range o.size).all (fun k => byteAt s (i + k) == o.get! k) then some (i + o.size) else none

/-- Flag names can include non-ASCII letters and digits. Keep the whole
    UTF-8 token up to whitespace, an operator or an ASCII delimiter.
    In particular an ASCII prefix alone must never decide a branch. -/
def flagName? (s : ByteArray) (i : Nat) : Option (String × Nat) := Id.run do
  let i := skipTamarinWs s i (rust := true)
  let mut j := i
  while j < s.size do
    let c := byteAt s j
    if !isWord c && (c < 128 || uniSpace s j (rust := true) > 0 ||
        (condOp? s j ["¬", "∧", "∨"]).isSome) then
      break
    j := j + 1
  if i == j then return none
  return some (text s i j, j)

mutual
/-- `flagdisjuncts`: conjunctions separated by `|` or `∨`. The result is the condition and the
    position after it, as Tamarin's parser reads it (`Theory/Text/Parser.hs`); `none` where
    Tamarin has a parse error. -/
partial def condOr (s : ByteArray) (i : Nat) : Option (Cond × Nat) := do
  let (c, j) ← condAnd s i
  condOrRest s c j
partial def condOrRest (s : ByteArray) (c : Cond) (i : Nat) : Option (Cond × Nat) :=
  match condOp? s i ["|", "∨"] with
  | some j => do
    let (d, k) ← condAnd s j
    condOrRest s (.or c d) k
  | none => some (c, i)
/-- `flagconjuncts`: negations separated by `&` or `∧`. -/
partial def condAnd (s : ByteArray) (i : Nat) : Option (Cond × Nat) := do
  let (c, j) ← condNot s i
  condAndRest s c j
partial def condAndRest (s : ByteArray) (c : Cond) (i : Nat) : Option (Cond × Nat) :=
  match condOp? s i ["&", "∧"] with
  | some j => do
    let (d, k) ← condNot s j
    condAndRest s (.and c d) k
  | none => some (c, i)
/-- As in tamarin-rs, `not` must be a whole word. `nottimed` names a flag,
    while `not timed`, `not(timed)` and `¬timed` negate the flag `timed`. -/
partial def condNot (s : ByteArray) (i : Nat) : Option (Cond × Nat) :=
  let neg := (condOp? s i ["¬"]).orElse fun _ => do
    let ("not", j) ← flagName? s i | none
    return j
  match neg with
  | some j => do
    let (c, k) ← condAtom s j
    some (.not c, k)
  | none => condAtom s i
/-- `flagatom`: a flag, or a condition in parentheses. -/
partial def condAtom (s : ByteArray) (i : Nat) : Option (Cond × Nat) :=
  let i := skipTamarinWs s i (rust := true)
  if byteAt s i == ch '(' then do
    let (c, j) ← condOr s (i + 1)
    let k ← condOp? s j [")"]
    some (c, k)
  else
    (flagName? s i).map fun (f, j) => (.flag f, j)
end

/-- In inactive branches tamarin-rs reads only conditional directives at the start
    of a physical line. Scan the original bytes, since stripping a block comment
    before processing an inactive branch can hide such a directive. -/
def inactiveEnd? (s : ByteArray) (start : Nat) : Option Nat := Id.run do
  let mut k := start
  let mut depth := 0
  while k < s.size do
    if byteAt s k == ch '#' && atLineStart s k then
      let w := directiveAt s k
      let e := k + 1 + w.length
      if wordEnd s e == e && byteAt s e != ch '.' then
        if w == "ifdef" then depth := depth + 1
        if w == "else" && depth == 0 then return some k
        if w == "endif" then
          if depth == 0 then return some k
          depth := depth - 1
    k := k + 1
  return none

/-! ### The copy -/

/-- The copy of a text (`spthyCopy`). -/
structure CopyResult where
  text : String
  /-- Public names that the DSL cannot spell (start, end, message): an error if Lean reads them. -/
  bad : List (Nat × Nat × String) := []
  /-- The text uses Tamarin's spelling (quoted formulas, `'c'`, Tamarin's comments, proof
      scripts, …), not only the DSL's. -/
  tamarin : Bool := false
  /-- Items that are outside the DSL's scope (start, what): SAPIC processes, top-level `let`s
      and options, export items, accountability lemmas and tests, and the lemmas of Tamarin's
      equivalence mode. The `theory` command rejects a theory that has one, and names them all,
      so that a tool can tell a SAPIC theory from the first error. -/
  scope : List (Nat × String) := []
  /-- Such items in a branch of an `#ifdef` block (the start of the branch, start, what): the
      preprocessor reports them for a branch that is read. -/
  branchScope : List (Nat × Nat × String) := []
  /-- Preprocessor directives that do not begin their line (start, the directive). -/
  misplaced : List (Nat × String) := []

/-- Conditional directives must begin a line. -/
def CopyResult.misplacedError? (r : CopyResult) : Option (Nat × String) :=
  r.misplaced.head?.map fun (pos, w) =>
    (pos, s!"`#{w}` does not begin its line: the reader follows Tamarin's preprocessor directives " ++
      "at the beginning of a line only")

/-- The error for a theory with items outside the DSL's scope: the place of the first one, and
    all of them, each once, in the order of the text. -/
def CopyResult.scopeError? (r : CopyResult) : Option (Nat × String) :=
  match r.scope with
  | [] => none
  | (pos, _) :: _ =>
    some (pos, "out of scope: " ++ "; ".intercalate (r.scope.map (·.2)).eraseDups ++
      " (the DSL has Tamarin's multiset rewriting rules and trace lemmas only)")

/-- The start of the first line from `i` on that starts with `#end_spthy`, if there is one. Tamarin
    ignores all text after the `end` that closes a theory; a file that holds one spthy file
    verbatim says where that text stops with the command `#end_spthy`. -/
def endMarker? (s : ByteArray) (i : Nat) : Option Nat := Id.run do
  let mark := "#end_spthy".toUTF8
  let mut k := lineEnd s i + 1
  while k < s.size do
    if (List.range mark.size).all (fun x => byteAt s (k + x) == mark.get! x) &&
        !isWord (byteAt s (k + mark.size)) then return some k
    -- Another theory starts before the marker, which is then that theory's.
    let word := "theory".toUTF8
    if (List.range word.size).all (fun x => byteAt s (k + x) == word.get! x) &&
        !isWord (byteAt s (k + word.size)) then return none
    k := lineEnd s k + 1
  return none

/-- The message of a public name that the DSL cannot spell, if the parse error at `pos` is in one. -/
def CopyResult.badAt? (r : CopyResult) (pos : Nat) : Option String :=
  (r.bad.find? fun (a, e, _) => a ≤ pos && pos ≤ e + 1).map (·.2.2)

/-! ### The scanner

The copy is made in one pass that follows Tamarin's parser at two levels.

* **Tokens** (`tok`, `ws`). What is done to a token does not depend on where it stands:
  Tamarin's comments and whitespace become spaces, a name `'c'` becomes a string, `$x` becomes
  `?x`, a rule arrow loses its first `-`.
* **Items** (`items`). Tamarin's `addItems` looks for an item where the previous one ended, and
  nowhere else; its keywords are not reserved (only `rule`, `let`, `in` and `diff` are), so
  `end`, `lemma` or `functions` can be names inside an item. `items` does the same: it reads a
  keyword only at an item's position, and finds the item's end with the item's own grammar,
  as far as that needs: brackets (`group`), terms and formulas as operands and operators
  (`expr`), lists with Tamarin's optional comma at the end, the proof script of a lemma.
  What it cannot read is left as it is, token by token, for the grammar's error.

An `#ifdef` block's branches are item sequences of their own (`Tamarin` reads one of them, or
skips it as characters): nothing of a branch is carried to the text after the block. -/

structure Scan where
  b : ByteArray
  rustWhitespace : Bool := false
  bad : List (Nat × Nat × String) := []
  scope : List (Nat × String) := []
  branchScope : List (Nat × Nat × String) := []
  misplaced : List (Nat × String) := []
  tamarin : Bool := false

abbrev ScanM := StateM Scan

@[inline] def setB (i : Nat) (v : UInt8) : ScanM Unit :=
  modify fun st => { st with b := st.b.set! i v }

def blank (s : ByteArray) (i j : Nat) : ScanM Unit :=
  modify fun st => { st with b := Id.run do
    let mut b := st.b
    for k in [i:min j s.size] do if byteAt s k != 10 then b := b.set! k 32
    return b }

@[inline] def markTamarin : ScanM Unit := modify fun st => { st with tamarin := true }

/-- The string `sym` stands at `i`; the position after it. -/
def at? (s : ByteArray) (i : Nat) (sym : String) : Option Nat :=
  let o := sym.toUTF8
  if (List.range o.size).all (fun k => byteAt s (i + k) == o.get! k) then some (i + o.size) else none

/-- The word `w` stands at `i`, as a whole word; the position after it. -/
def wordAt? (s : ByteArray) (i : Nat) (w : String) : Option Nat :=
  if !afterName s i && wordAt s i == w then some (i + w.utf8ByteSize) else none

/-- `#ifdef`, `#else` or `#endif` at `i`: they end whatever they stand in. -/
def blockDirective (s : ByteArray) (i : Nat) : Bool :=
  ["ifdef", "else", "endif"].contains (directiveAt s i)

/-- Whitespace and comments from `i` on, made spaces; the position after them. -/
def ws (s : ByteArray) (i : Nat) : ScanM Nat := do
  let mut j := i
  while j < s.size do
    let c := byteAt s j
    if c == 10 then
      j := j + 1
      continue
    if isBlank c then
      setB j 32
      j := j + 1
      continue
    let u := uniSpace s j (← get).rustWhitespace
    if u > 0 then
      blank s j (j + u)
      j := j + u
      continue
    if let some e := tamarinComment? s j then
      blank s j e
      markTamarin
      j := e
      continue
    if let some e := leanComment? s j then
      -- Lean skips it. A `#` in it is not a directive (`nameOfLit`).
      for k in [j:min e s.size] do if byteAt s k == ch '#' then setB k 3
      j := e
      continue
    break
  return j

/-- One token at `i` (not whitespace), in the DSL's spelling; the position after it. -/
def tok (s : ByteArray) (i : Nat) : ScanM Nat := do
  let c := byteAt s i
  if c == ch '"' then
    -- A string constant in the DSL's spelling, a file name, or text that is not read.
    let mut j := i + 1
    while j < s.size && byteAt s j != ch '"' do
      if byteAt s j == ch '#' then setB j 3
      j := j + (if byteAt s j == ch '\\' then 2 else 1)
    return j + 1
  if c == ch '\'' then
    if afterName s i then return i + 1
    let rust := (← get).rustWhitespace
    match quoteEnd? s i rust with
    | none => return i + 1
    | some j =>
      -- Whitespace and comments after the opening quote are not part of the name
      -- (`quoteEnd?`): the copy's string opens after them.
      let i0 := i
      let i := skipTamarinWs s (i + 1) rust - 1
      blank s i0 i
      -- Tamarin's name is any text without `'` or a line break (`singleQuotedString`), and
      -- not empty. Lean's string is the same text, except that `"`, `\` and `#` are written
      -- as the bytes 1, 2 and 3 (`Lex.nameOfLit` reads them back); a name with these bytes
      -- cannot be written so.
      let inner := (List.range (j - i - 1)).map fun k => byteAt s (i + 1 + k)
      markTamarin
      if inner.isEmpty then
        modify fun st => { st with bad := st.bad ++ [(i, j, "an empty public name `''` (Tamarin has none)")] }
      else if inner.any fun x => x == 1 || x == 2 || x == 3 then
        modify fun st => { st with bad := st.bad ++ [(i, j, "this public name contains a control character (U+0001, U+0002 or U+0003), which a theory in Lean cannot spell")] }
      else
        setB i (ch '"')
        setB j (ch '"')
        for k in [i + 1:j] do
          if byteAt s k == ch '"' then setB k 1
          else if byteAt s k == ch '\\' then setB k 2
          else if byteAt s k == ch '#' then setB k 3
      return j + 1
  -- `$x.1` (an indexed public variable): Lean would read `$x` as an antiquotation, which a
  -- syntax category accepts without trying a longer reading; `?x.1` is read by the DSL.
  if c == ch '$' then
    if isWord (byteAt s (i + 1)) then setB i (ch '?')
    return i + 1
  -- Rule arrows: Lean reads `--` as the start of a comment.
  if c == ch '-' && byteAt s (i + 1) == ch '-' then
    if byteAt s (i + 2) == ch '[' then
      setB i 32
      return i + 2
    if byteAt s (i + 2) == ch '>' then
      setB i 32
      return i + 3
  if c == ch '.' then
    -- `All x #i.K(x)`: Lean would read `i.K` as one name.
    let d := byteAt s (i + 1)
    if afterName s i && (isLetter d || d == 95 || d ≥ 128) then setB i (ch ';')
    return i + 1
  if isWord c && !afterName s i then return wordEnd s i
  return i + 1

/-- The bracket `(` or `[` at `i` to its closing one, token by token; the position after it.
    `none` where it does not close before a directive or the end of the text. A list of fact
    annotations after a fact (`F(x)[+]`) is dropped. -/
partial def group (s : ByteArray) (i : Nat) : ScanM (Option Nat) := do
  let close := if byteAt s i == ch '(' then ch ')' else ch ']'
  let mut j := i + 1
  let mut prev : UInt8 := 0
  while true do
    j ← ws s j
    if j ≥ s.size || blockDirective s j then return none
    let c := byteAt s j
    if c == close then return some (j + 1)
    if c == ch ')' || c == ch ']' then return none
    if c == ch '(' || c == ch '[' then
      if c == ch '[' && prev == ch ')' then
        if let some e := factAnnotation? s j then
          blank s j e
          j := e
          continue
      match ← group s j with
      | some e =>
        prev := byteAt s (e - 1)
        j := e
      | none => return none
      continue
    let e ← tok s j
    prev := byteAt s (e - 1)
    j := e
  return none

/-- The tuple that opens at `i` with `<` or `⟨`, to its closing bracket. -/
partial def tuple (s : ByteArray) (i : Nat) : ScanM (Option Nat) := do
  let mut depth : Nat := 0
  let mut j := i
  while true do
    j ← ws s j
    if j ≥ s.size || blockDirective s j then return none
    let c := byteAt s j
    if c == ch '<' then
      depth := depth + 1
      j := j + 1
    else if let some e := at? s j "⟨" then
      depth := depth + 1
      j := e
    else if c == ch '>' || (at? s j "⟩").isSome then
      j := if c == ch '>' then j + 1 else j + 3
      depth := depth - 1
      if depth == 0 then return some j
    else if c == ch '(' || c == ch '[' then
      match ← group s j with
      | some e => j := e
      | none => return none
    else j ← tok s j
  return none

/-- A binary operator of a term (and of a formula, if `formula`) at `i`: the position after
    it, and whether it is the one that separates the two sides of a list's element (`=` in an
    equation or a macro, `<=>` in a predicate). -/
def binop? (s : ByteArray) (i : Nat) (formula : Bool) : Option (Nat × Bool) :=
  let sym := fun (xs : List String) => xs.findSome? (at? s i)
  if formula then
    if let some e := sym ["==>", "⇒", "⇔"] then some (e, false)
    else if let some e := at? s i "<=>" then some (e, true)
    else if let some e := sym ["<<", "<", "⊏", "@", "&", "∧", "|", "∨", "=", "^", "*", "⊕", "%+", "++", "+"] then some (e, false)
    else (wordAt? s i "XOR").map (·, false)
  else
    if let some e := at? s i "=" then some (e, true)
    else if let some e := sym ["^", "*", "⊕", "%+", "++", "+"] then some (e, false)
    else (wordAt? s i "XOR").map (·, false)

/-- The end of the name that starts at `i`, as Lean reads names (a Tamarin name, or one with
    primes and other letters in the DSL's spelling); `i` if none starts there. -/
def nameEnd (s : ByteArray) (i : Nat) : Nat := Id.run do
  -- `«…»`
  if let some o := at? s i "«" then
    let mut k := o
    while k < s.size && (at? s k "»").isNone && byteAt s k != 10 do k := k + 1
    return if (at? s k "»").isSome then k + 2 else i
  let mut j := i
  while j < s.size do
    let c := byteAt s j
    if isWord c then
      j := j + 1
      continue
    if c < 128 then
      if j > i && (c == ch '\'' || c == ch '!' || c == ch '?') then j := j + 1 else break
      continue
    let len := if c ≥ 0xF0 then 4 else if c ≥ 0xE0 then 3 else 2
    match String.fromUTF8? (s.extract j (j + len)) with
    | some str =>
      if str.toList.all (fun ch => if j == i then Lean.isIdFirst ch else Lean.isIdRest ch) then j := j + len
      else break
    | none => break
  return j

/-- A term (or a formula, if `formula`) outside brackets, from `i` on: operands joined by
    binary operators, as far as they go. The result is the position after the last operand,
    and whether the element's separator was among the operators (`binop?`). Tamarin's terms
    and formulas end where no operator follows an operand; what follows is the next item. -/
partial def expr (s : ByteArray) (i : Nat) (formula : Bool) : ScanM (Nat × Bool) := do
  let mut j := i
  let mut last := i
  let mut sep := false
  while true do
    j ← ws s j
    if j ≥ s.size || directive? s j then break
    let c := byteAt s j
    -- What stands before an operand.
    if formula then
      if let some k := ((wordAt? s j "All").orElse fun _ => (wordAt? s j "Ex").orElse fun _ =>
          (at? s j "∀").orElse fun _ => at? s j "∃") then
        -- The quantified variables, up to the dot.
        let mut k := k
        let mut dot := false
        while true do
          k ← ws s k
          if k ≥ s.size || blockDirective s k then break
          let d := byteAt s k
          k ← tok s k
          if d == ch '.' || d == ch ';' then
            dot := true
            break
        unless dot do break
        j := k
        last := k
        continue
      if let some k := ((at? s j "¬").orElse fun _ => wordAt? s j "not") then
        j := k
        last := k
        continue
    if c == ch '~' || c == ch '$' || c == ch '#' || c == ch '!' || (c == ch '%' && byteAt s (j + 1) != ch '+') then
      j ← tok s j
      last := j
      continue
    -- An operand.
    if c == ch '(' then
      match ← group s j with
      | some e => j := e
      | none => break
    else if c == ch '<' || (at? s j "⟨").isSome then
      match ← tuple s j with
      | some e => j := e
      | none => break
    else if c == ch '"' || (c == ch '\'' && !afterName s j) then
      j ← tok s j
    else if let some e := (if formula then (at? s j "⊤").orElse fun _ => at? s j "⊥" else none) then
      j := e
    else
      let e := nameEnd s j
      if e == j || afterName s j then break
      j := e
      -- `f(…)`; `x.1`; `x:msg`; `senc{m}k`, where the key is the next operand.
      let k := skipWs s j
      if byteAt s k == ch '(' then
        j ← ws s j
        match ← group s j with
        | some e =>
          j := e
          if formula then
            let a := skipWs s j
            if byteAt s a == ch '[' then
              if let some ae := factAnnotation? s a then
                discard <| ws s j
                blank s a ae
                markTamarin
                j := ae
        | none => break
      else if byteAt s k == ch '{' then
        let mut k := k + 1
        while k < s.size && byteAt s k != ch '}' && !blockDirective s k do
          k ← ws s k
          if byteAt s k == ch '(' || byteAt s k == ch '[' then
            match ← group s k with
            | some e => k := e
            | none => k := k + 1
          else if byteAt s k != ch '}' then k ← tok s k
        j := k + 1
        last := j
        continue
      else if byteAt s k == ch '.' && isDigit (byteAt s (skipWs s (k + 1))) then
        j := wordEnd s (skipWs s (k + 1))
      else if byteAt s k == ch ':' &&
          ["msg", "fresh", "pub", "node", "nat"].contains (wordAt s (skipWs s (k + 1))) then
        j := wordEnd s (skipWs s (k + 1))
    last := j
    -- An operator, or the end.
    j ← ws s j
    match binop? s j formula with
    | some (k, isSep) =>
      if isSep then sep := true
      j := k
    | none => break
  return (last, sep)

/-- Tamarin's builtins (`builtinTheory` in `Theory/Text/Parser/Signature.hs`): the elements of
    a `builtins:` list. -/
def tamarinBuiltins : List String :=
  ["diffie-hellman", "bilinear-pairing", "multiset", "xor", "symmetric-encryption",
   "asymmetric-encryption", "signing", "dest-pairing", "dest-symmetric-encryption",
   "dest-asymmetric-encryption", "dest-signing", "revealing-signing", "hashing",
   "natural-numbers", "locations-report", "reliable-channel"]

/-- An element of the list of the item `kw` starts at `i`; its end. `none` if what stands there
    is not one: after a comma, the list has ended, and the comma is its optional last one
    (Tamarin's `commaSep`). -/
partial def element (s : ByteArray) (kw : String) (i : Nat) : ScanM (Option Nat) := do
  let i ← ws s i
  if directive? s i || (formalComment? s i).isSome then return none
  if kw == "builtins" then
    let mut j := wordEnd s i
    while byteAt s j == ch '-' && isWord (byteAt s (j + 1)) do j := wordEnd s (j + 1)
    return if tamarinBuiltins.contains (text s i j) then some j else none
  if kw == "functions" || kw == "function" then
    let j := nameEnd s i
    if j == i then return none
    let k := skipWs s j
    if byteAt s k == ch '/' then
      -- `f/2 [private]`
      let d := skipWs s (k + 1)
      let e := wordEnd s d
      if e == d then return none
      discard <| ws s j
      discard <| ws s (k + 1)
      let a := skipWs s e
      if byteAt s a == ch '[' then
        discard <| ws s e
        return ← group s a
      return some e
    if byteAt s k == ch '(' then
      -- `f(bitstring): bitstring [private]`
      discard <| ws s j
      let some e ← group s k | return none
      let c := skipWs s e
      unless byteAt s c == ch ':' do return none
      discard <| ws s e
      let t ← ws s (c + 1)
      let e := wordEnd s t
      let a := skipWs s e
      if byteAt s a == ch '[' then
        discard <| ws s e
        return ← group s a
      return some e
    return none
  let (e, sep) ← expr s i (kw == "predicates" || kw == "predicate")
  return if sep then some e else none

/-- `(modulo E)` after `rule` or `lemma` says nothing (Tamarin's `moduloE`). `(modulo AC)`
    after `rule` marks a variant of a rule or an intruder rule (`moduloAC`): the grammar's
    token `⟪AC⟫`. The position after it; `none` if the `(` at `i` opens neither. -/
def modulo (s : ByteArray) (i : Nat) (rule : Bool) : ScanM (Option Nat) := do
  let some (thy, e) := (do
      let ("modulo", j) ← name? s (i + 1) | none
      let (thy, j) ← name? s j
      let e ← symbol? s j ")"
      pure (thy, e)) | return none
  unless thy == "E" || (thy == "AC" && rule) do return none
  blank s i e
  if thy == "AC" then
    let m := "⟪AC⟫".toUTF8
    for k in [0:m.size] do setB (i + k) (m.get! k)
  return some e

/-- A rule, from its keyword at `i`: its name and attributes (which are dropped), its `let`
    block, its premises, arrow and conclusions, and its variants. The position after it, or
    where it stops being one. -/
partial def rule (s : ByteArray) (i : Nat) : ScanM Nat := do
  let mut k ← ws s (wordEnd s i)
  if byteAt s k == ch '(' then
    match ← modulo s k true with
    | some e => k ← ws s e
    | none => return k
  let e := nameEnd s k
  if e == k then return k
  k ← ws s e
  -- The limit of an intruder rule.
  if isDigit (byteAt s k) then k ← ws s (wordEnd s k)
  if byteAt s k == ch '[' then
    let e := ((attrList? s k ruleAttrEnd?).map (·.2)).getD (bracketEnd s k)
    blank s k e
    k ← ws s e
  unless byteAt s k == ch ':' do return k
  k ← ws s (k + 1)
  if let some e := wordAt? s k "let" then
    k := e
    while true do
      k ← ws s k
      if k ≥ s.size || blockDirective s k then return k
      if let some e := wordAt? s k "in" then
        k := e
        break
      if byteAt s k == ch '(' || byteAt s k == ch '[' then
        match ← group s k with
        | some e => k := e
        | none => return k
      else k ← tok s k
    k ← ws s k
  unless byteAt s k == ch '[' do return k
  match ← group s k with
  | some e => k := e
  | none => return k
  -- The arrow, with its actions, and the conclusions after its `>`.
  let mut arrow := false
  while true do
    k ← ws s k
    let c := byteAt s k
    if c == ch '-' && byteAt s (k + 1) == ch '-' && (byteAt s (k + 2) == ch '[' || byteAt s (k + 2) == ch '>') then
      if byteAt s (k + 2) == ch '>' then arrow := true
      k ← tok s k
    else if c == ch '-' then k := k + 1
    else if c == ch '>' then
      arrow := true
      k := k + 1
    else if c == ch '[' then
      match ← group s k with
      | some e => k := e
      | none => return k
      if arrow then break
    else return k
  let v := skipWs s k
  if let some e := wordAt? s v "variants" then
    k := e
    let mut comma : Option Nat := none
    while true do
      k ← ws s k
      unless (wordAt? s k "rule").isSome do
        if let some c := comma then setB c 32
        break
      k ← rule s k
      let c ← ws s k
      if byteAt s c == ch ',' then
        comma := some c
        k := c + 1
      else
        k := c
        break
  return k

/-- The attributes of a lemma, in `[i, e)`: those that the DSL reads stay (names, and
    `name = name`), the others are dropped, each with a comma. -/
def lemmaAttrs (s : ByteArray) (i e : Nat) (els : List (Nat × Nat × Option Nat)) : ScanM Unit := do
  let keep := els.filter fun (a, b, _) => simpleAttr s a b
  if keep.isEmpty then
    blank s i e
    return
  let mut prevComma : Option Nat := none
  for (a, b, comma) in els do
    if simpleAttr s a b then prevComma := comma
    else
      blank s a b
      match comma, prevComma with
      | some c, _ => setB c 32
      | none, some c => setB c 32
      | none, none => pure ()

/-- The formula of a lemma or a restriction, from `i` on. A quoted formula loses its quotes,
    and a proof script after it is dropped (`proof`); otherwise the formula is in the DSL's
    spelling. The position after it. -/
def formulaBody (s : ByteArray) (i : Nat) (proof : Bool) : ScanM Nat := do
  if byteAt s i == ch '"' && opensFormula s i then
    let some e := formulaEnd? s i | return i + 1
    setB i 32
    markTamarin
    let mut p := i + 1
    let mut prev : UInt8 := 0
    while p < e do
      p ← ws s p
      if p ≥ e then break
      if byteAt s p == ch '[' && prev == ch ')' then
        if let some ae := factAnnotation? s p then
          if ae ≤ e then
            blank s p ae
            p := ae
            continue
      let q ← tok s p
      prev := byteAt s (q - 1)
      p := q
    setB e 32
    p := e + 1
    if proof then
      if let some pe := proofSkeletonEnd? s p then
        let q ← ws s p
        blank s q pe
        markTamarin
        p := pe
    return p
  let (e, _) ← expr s i true
  return e

/-- A lemma (`lemma := true`) or a restriction, from the end `i` of its keyword. -/
def statement (s : ByteArray) (i : Nat) (lemma : Bool) (note : Nat → String → ScanM Unit) : ScanM Nat := do
  let mut k ← ws s i
  if lemma && byteAt s k == ch '(' then
    match ← modulo s k false with
    | some e => k ← ws s e
    | none => return k
  let e := nameEnd s k
  if e == k then return k
  k ← ws s e
  if byteAt s k == ch '[' then
    -- Tamarin's attributes; otherwise a list in the DSL's spelling.
    let (els, e) := (if lemma then attrList? s k lemmaAttrEnd? else none).getD
      (listElements s k (bracketEnd s k), bracketEnd s k)
    if lemma then lemmaAttrs s k e els
    -- Comments among the attributes that stay.
    let dropped := if lemma then els.filter (fun (a, b, _) => !simpleAttr s a b) else []
    let mut p := k
    while p < e do
      if let some (_, b, _) := dropped.find? fun (a, b, _) => a ≤ p && p < b then
        p := b
        continue
      p ← ws s p
      if byteAt s p == ch '"' then
        p := p + 1
        while p < e && byteAt s p != ch '"' do p := p + 1
      p := if isWord (byteAt s p) then wordEnd s p else p + 1
    k ← ws s e
  unless byteAt s k == ch ':' do return k
  k ← ws s (k + 1)
  if lemma then
    if let some e := (at? s k "all-traces").orElse fun _ => at? s k "exists-trace" then k ← ws s e
    -- An accountability lemma: `lemma l: c₁, c₂ accounts for "…"`.
    let mut q := k
    -- (`lemmaAcc`: names with commas, then `accounts for` or `account for`.)
    while true do
      let some (_, e) := name? s q | break
      if let some e := symbol? s e "," then
        q := e
        continue
      match name? s e with
      | some (w, e') =>
        if (w == "accounts" || w == "account") && (name? s e').map (·.1) == some "for" then
          note (skipTamarinWs s e) "accountability lemma"
          return e'
      | none => pure ()
      break
  formulaBody s k lemma

/-- The end of the theory, after its `end` (which ends at `j`). Tabs and Tamarin's comments
    after it become spaces too, up to the next text, which belongs to Lean. -/
def theoryEnd (s : ByteArray) (j : Nat) : ScanM Unit := do
  let n := s.size
  let mut k := j
  -- With `#end_spthy` below, all text up to it is Tamarin's, which ignores it.
  if let some m := endMarker? s j then
    blank s j m
    markTamarin
    k := m
  while k < n do
    let x := byteAt s k
    if isBlank x then
      setB k 32
      k := k + 1
    else if x == 10 then k := k + 1
    else if uniSpace s k > 0 then
      blank s k (k + uniSpace s k)
      k := k + uniSpace s k
    else if x == ch '*' && byteAt s (k + 1) == ch '/' then
      -- A comment closer without an opener, which Tamarin ignores after `end`.
      blank s k (k + 2)
      k := k + 2
    else if equalsLine s k then
      -- Tamarin's summary after the theory (in its output files): from a line of `=` to the
      -- next one.
      let mut e := lineEnd s k
      while e < n && !equalsLine s (e + 1) do e := lineEnd s (e + 1)
      e := lineEnd s (e + 1)
      blank s k e
      k := e
    else match tamarinComment? s k with
      | some e =>
        blank s k e
        k := e
      | none => break

/-- Where a sequence of items stops. -/
inductive Stop where
  | eof
  | theoryEnd
  | elseAt (p : Nat)
  | endifAt (p : Nat)
  deriving Inhabited

/-- What an item that starts with the word `w` (ending at `j`) is, if it is outside the DSL's
    scope. `inScope`: the item before it was one, and may contain a `let`. -/
def scopeItem? (s : ByteArray) (w : String) (j : Nat) (inScope : Bool) : Option String :=
  let next := byteAt s (skipWs s j)
  if w == "process" && next == ch ':' then some "SAPIC process"
  else if w == "options" && next == ch ':' then some "SAPIC options"
  else if w == "export" && isWord next then some "export item (SAPIC/ProVerif)"
  else if w == "diffLemma" then some "diff lemma"
  else if w == "equivLemma" then some "equivLemma"
  else if w == "diffEquivLemma" then some "diffEquivLemma"
  else if w == "test" && isWord next then some "accountability test"
  else if w == "let" && !inScope then some "SAPIC top-level let"
  else none

/-- The items from `i` on (Tamarin's `addItems`), to the `end` of the theory or, in a branch
    of an `#ifdef` block (`branch`: where the branch starts), to its `#else` or `#endif`. -/
partial def items (s : ByteArray) (i : Nat) (branch : Option Nat) : ScanM Stop := do
  let n := s.size
  let note := fun (pos : Nat) (what : String) => modify fun st => match branch with
    | none => { st with scope := st.scope ++ [(pos, what)] }
    | some a => { st with branchScope := st.branchScope ++ [(a, pos, what)] }
  let mut j := i
  -- The text since the last item of the DSL's scope is of an item outside it (a SAPIC
  -- process, …), whose grammar is not followed here.
  let mut outside := false
  -- `j` is the end of a directive: a word that follows it directly is a word of its own.
  let mut glued := branch.isSome
  while true do
    let j0 := j
    j ← ws s j
    let afterDirective := glued && j == j0
    glued := false
    if j ≥ n then return .eof
    let c := byteAt s j
    if c == ch '#' then
      let w := directiveAt s j
      if w != "" && !atLineStart s j then
        modify fun st => { st with misplaced := st.misplaced ++ [(j, w)] }
      if w == "ifdef" then
        markTamarin
        match condOr s (j + 6) with
        | none =>
          j := j + 6
          continue
        | some (_, ce) =>
          match ← items s ce (some ce) with
          | .endifAt q => j := q + 6
          | .elseAt p =>
            match ← items s (p + 5) (some (p + 5)) with
            | .endifAt q => j := q + 6
            | .elseAt q => j := q + 5
            | st => return st
          | st => return st
          glued := true
          continue
      if w == "else" || w == "endif" then
        markTamarin
        if branch.isSome then return (if w == "else" then .elseAt j else .endifAt j)
        j := j + 1 + w.utf8ByteSize
        continue
      if w == "define" then
        markTamarin
        j ← ws s (j + 7)
        j := wordEnd s j
        continue
      if w == "include" then
        markTamarin
        j ← ws s (j + 8)
        if byteAt s j == ch '"' then j ← tok s j
        continue
    if isWord c && (afterDirective || !afterName s j) then
      let e := wordEnd s j
      let w := text s j e
      if let some fe := formalComment? s j then
        blank s j fe
        markTamarin
        j := fe
        continue
      -- Text of an item outside the scope is not parsed: there, `end` is the theory's only
      -- at the start of a line.
      if w == "end" && branch.isNone && (!outside || atLineStart (← get).b j) then
        theoryEnd s e
        return .theoryEnd
      if w == "heuristic" then
        -- `heuristic`: the colon, spaces, and the rankings.
        if let some he := (do
            let c := skipTamarinWs s e
            if byteAt s c == ch ':' then goalRankingsEnd? s (skipSpaces s (c + 1)) else none) then
          blank s j he
          markTamarin
          j := he
          continue
      if w == "tactic" then
        if let some te := tacticEnd? s j then
          blank s j te
          markTamarin
          j := te
          continue
      -- (As for `end`: inside such an item, only at the start of a line.)
      if let some what := (if !outside || atLineStart (← get).b j then scopeItem? s w e outside else none) then
        note j what
        outside := true
        j := e
        continue
      if ["builtins", "functions", "function", "equations", "macros", "predicates", "predicate"].contains w then
        outside := false
        let mut k := e
        if w == "equations" && byteAt s (skipWs s k) == ch '[' then
          k ← ws s k
          match ← group s k with
          | some e => k := e
          | none => pure ()
        k ← ws s k
        if byteAt s k == ch ':' then
          k := k + 1
          -- The comma after the last element is Tamarin's optional one: the list has ended.
          let mut comma : Option Nat := none
          while true do
            match ← element s w k with
            | none =>
              if let some c := comma then setB c 32
              break
            | some e =>
              let c ← ws s e
              if byteAt s c == ch ',' then
                comma := some c
                k := c + 1
              else
                k := c
                break
        j := k
        continue
      if w == "rule" then
        outside := false
        j ← rule s j
        continue
      if w == "lemma" || w == "restriction" || w == "axiom" then
        outside := false
        j ← statement s e (w == "lemma") note
        continue
      j := e
      continue
    if c == ch '(' || c == ch '[' then
      match ← group s j with
      | some e => j := e
      | none => j := j + 1
      continue
    -- No item starts with a quote: it is not the start of a string.
    if c == ch '"' then
      j := j + 1
      continue
    j ← tok s j
  return .eof

/-- `s` with Tamarin's spelling replaced by the DSL's, byte for byte, from byte `start` to the
    `end` that closes the theory, or to the end of `s`. `header`: the text starts with the
    theory's name and `begin` (not so in an included file, which has items only). -/
def spthyCopy (str : String) (start : Nat) (header := true)
    (rustWhitespace := false) : CopyResult :=
  let s := str.toUTF8
  let run : ScanM Unit := do
    let mut j := start
    if header then
      j ← ws s j
      while j < s.size && !isBlank (byteAt s j) && byteAt s j != 10 do j := j + 1
      j ← ws s j
      if (wordAt? s j "configuration").isSome && byteAt s (skipWs s (wordEnd s j)) == ch ':' then
        -- `configuration: "--auto-sources"` (Tamarin's command-line options) before `begin`.
        let q := skipWs s (skipWs s (wordEnd s j) + 1)
        let e := if byteAt s q == ch '"' then
            (Id.run do
              let mut k := q + 1
              while k < s.size && byteAt s k != ch '"' do k := k + 1
              return k + 1)
          else lineEnd s j
        blank s j e
        markTamarin
        j ← ws s e
      if let some e := wordAt? s j "begin" then j := e
    discard <| items s j none
  let (_, st) := run.run { b := s, rustWhitespace }
  { text := String.fromUTF8! st.b, bad := st.bad, tamarin := st.tamarin, scope := st.scope,
    branchScope := st.branchScope, misplaced := st.misplaced }

end Lex

end Tamarin.DSL
