import Tamarin.DSL

/-! Regression tests for the `theory` reader: inputs that Tamarin accepts and that the reader
once read as a different theory, or rejected with an error of Lean's. Each theory is checked
against what Tamarin (`--parse-only`, `--prove`) makes of the same text. -/

open Tamarin.DSL

namespace ReaderRegressions

open Tamarin.Semantics in
/-- The names of a theory's rules, the number of its restrictions, and the names of its lemmas. -/
def items (T : Theory) : List String × Nat × List String :=
  (T.rules.map (·.name), T.restrictions.length, T.lemmas.map (·.name))

open Tamarin.Semantics in
partial def term : TheoryTerm → String
  | .var x => (match x.sort with | .msg => "" | .fresh => "~" | .pub => "$" | .nat => "%") ++ x.name
  | .pub p => s!"'{p}'"
  | .app f args => s!"{f}({", ".intercalate (args.map term)})"
  | .fresh n => nomatch n

open Tamarin.Semantics in
/-- The actions of a theory's rules. -/
def actions (T : Theory) : List String :=
  T.rules.flatMap fun r => r.actions.map fun f => s!"{f.name}({", ".intercalate (f.args.map term)})"

/-! ## Proof scripts

Tamarin's parser has no lines: an item may follow a proof script on its last line, or stand
behind a comment. -/

theory AfterProof begin
rule X: [ In(x) ] --[ A(x) ]-> [ ]
lemma L1: "All x #i. A(x)@i ==> F"
by sorry
/* the restriction */ restriction r: "All x #i. A(x)@i ==> x = 'a'"
/* a rule */ rule Y: [ In(x) ] --[ B(x) ]-> [ ]
lemma L2: "All x #i. A(x)@i ==> F"
simplify
solve( A( x ) @ #i )
  case X
  by contradiction /* cyclic */
next
  case Y_case
  SOLVED // trace found
qed lemma L3: exists-trace "Ex x #i. B(x)@i" by sorry rule Z: [ In(x) ] --[ C(x) ]-> [ ]
end
#end_spthy

#guard items AfterProof.deep = (["X", "Y", "Z"], 1, ["L1", "L2", "L3"])

/-! ## `#ifdef`

A directive begins its line; an item may follow it there. Conditions have `¬`, `∧`, `∨`. -/

set_option tamarin.flags "B" in
theory Flags begin
rule X: [ In(x) ] --[ A(x) ]-> [ ]
#ifdef A ∨ B
rule Y1: [ In(x) ] --[ B(x) ]-> [ ]
#endif
#ifdef ¬B
rule Y2: [ In(x) ] --[ C(x) ]-> [ ]
#endif
#ifdef B ∧ A
rule Y3: [ In(x) ] --[ C(x) ]-> [ ]
#endif
#ifdef not (A | C) & B rule Y4: [ In(x) ] --[ C(x) ]-> [ ]
  #else rule Y5: [ ] --> [ ]
#endif rule Y6: [ ] --> [ ]
#ifdef A
rule Y7: [ ] --> [ ]
#else /* no A */ rule Y8: [ ] --> [ ]
#endif
end
#end_spthy

#guard (items Flags.deep).1 = ["X", "Y1", "Y4", "Y6", "Y8"]

set_option tamarin.flags "Aβ,notβ" in
theory UnicodeFlagNames begin
rule Start: [ Fr(~x) ] --[ Create(~x) ]-> [ ]
#ifdef Aβ∧notβ
restriction Only: "All x #i #j. Create(x) @ i & Create(x) @ j ==> #i = #j"
#endif
#ifdef A
rule Prefix: [ ] --> [ ]
#endif
#ifdef ¬Aβ∨B
rule Other: [ ] --> [ ]
#endif
end
#end_spthy

#guard items UnicodeFlagNames.deep = (["Start"], 1, [])

-- Unicode whitespace adjacent to an operator must not truncate the condition.
#guard ["\u0085", "\u2028", "\u2029"].all fun gap =>
  let input := ("A" ++ gap ++ "|B").toUTF8
  match Tamarin.DSL.Lex.condOr input 0 with
  | some (c, j) => j == input.size && c.eval ["B"]
  | none => false


-- A directive in a line comment does not start a new branch.
theory CommentedElse begin
rule X: [ In(x) ] --[ A(x) ]-> [ ]
#ifdef A
rule Y1: [ In(x) ] --[ B(x) ]-> [ ]
// #else
rule Y2: [ In(x) ] --[ C(x) ]-> [ ]
#endif
end
#end_spthy

#guard (items CommentedElse.deep).1 = ["X"]

theory NestedFlags begin
#ifdef OUTER
#ifdef INNER
rule Wrong: [ ] --> [ ]
#else
rule AlsoWrong: [ ] --> [ ]
#endif
#else
rule Right: [ ] --> [ ]
#endif
#define TRUE
#ifdef TRUE
rule First: [ ] --> [ ]
#else
#ifdef INNER
rule Unused: [ ] --> [ ]
#endif
#endif
end
#end_spthy

#guard (items NestedFlags.deep).1 = ["Right", "First"]

set_option tamarin.flags "A" in
theory CommentedElseRead begin
rule X: [ In(x) ] --[ A(x) ]-> [ ]
#ifdef A
rule Y1: [ In(x) ] --[ B(x) ]-> [ ]
// #else
rule Y2: [ In(x) ] --[ C(x) ]-> [ ]
#endif
end
#end_spthy

#guard (items CommentedElseRead.deep).1 = ["X", "Y1", "Y2"]

-- Tamarin's lexer skips the comments after the condition and after `#else` with them: a
-- directive named there ends nothing.
theory CommentAfterCondition begin
#ifdef A // see #endif below
rule Y1: [ ] --> [ ]
#endif
rule Y2: [ ] --> [ ]
end
#end_spthy

#guard (items CommentAfterCondition.deep).1 = ["Y2"]

set_option tamarin.flags "A" in
theory CommentAfterElse begin
#ifdef A
rule Y1: [ ] --> [ ]
#else // the #endif closes it
rule Y2: [ ] --> [ ]
#endif
end
#end_spthy

#guard (items CommentAfterElse.deep).1 = ["Y1"]

-- The flag used in manual/code/TimingExample.spthy is independent of `timed`.
theory FlagNames begin
#ifdef nottimed
rule Early: [ ] --> [ ]
#endif
#ifdef not timed
rule ByWord: [ ] --> [ ]
#endif
#ifdef ¬timed
rule BySymbol: [ ] --> [ ]
#endif
#ifdef not(timed)
rule ByParens: [ ] --> [ ]
#endif
#define timed
#define nottimed
#ifdef nottimed & timed
rule Both: [ ] --> [ ]
#endif
end
#end_spthy

#guard (items FlagNames.deep).1 = ["ByWord", "BySymbol", "ByParens", "Both"]

-- A directive that does not begin its line is rejected, in a branch that is read or not.
#guard ((Tamarin.DSL.Lex.spthyCopy "theory T begin\n#ifdef A\nrule Y: [ ] --> [ ] #endif\nend" 0).misplaced.map (·.2)) = ["endif"]
#guard ((Tamarin.DSL.Lex.spthyCopy "theory T begin\nrule Y: [ ] --> [ ] #define A\nend" 0).misplaced.map (·.2)) = ["define"]
#guard ((Tamarin.DSL.Lex.spthyCopy "theory T begin\n  #define A // #define B\n /* c */ #include \"x\"\nend" 0).misplaced.map (·.2)) = ["include"]

-- The argument of a unary symbol is a tuple, which has no comma at its end; an argument list
-- may have one.
/--
error: a comma at the end of the argument of the unary symbol `h`: Tamarin reads the argument as a tuple, which has none
-/
#guard_msgs in
theory UnaryComma begin
builtins: hashing
rule Y1: [ In(x), In(y) ] --> [ Out(h(x, y,)) ]
end
#end_spthy

theory ArgumentComma begin
functions: f/2
rule Y1: [ In(x), In(y), ] --> [ Out(f(x, y,)), ]
end
#end_spthy

/-! ## Items

Tamarin looks for an item where the previous one ended; its keywords are names elsewhere. -/

set_option tamarin.flags "A" in
theory ItemPositions begin
functions: f/1, test/1, process/1,
#ifdef B
it's "not read
#endif
rule X: [ In(x) ] --[ A(process(test(x))) ]-> [ St(x)[++, no_precomp] ]
text{* a formal comment: \*} still the comment *}
lemma L [heuristic={left}, reuse /*, sources */]: "All x #i. A(x)@i ==> F" by sorry rule Y: [ ] --> [ ] end
#end_spthy

#guard items ItemPositions.deep = (["X", "Y"], 0, ["L"])
#guard actions ItemPositions.deep = ["A(process(test(x)))"]

-- A declared name may be one in Lean's spelling (`«open»`, a name with a prime).
theory LeanNames begin
functions: f/1, «open»/2, g'/1,
equations: «open»(f(x), y) = g'(x)
rule «A.1»: [ In(x) ] --[ A(x) ]-> [ ]
end

#guard (items LeanNames.deep).1 = ["A.1"]
#guard LeanNames.sig.funs.map (·.name.text) = ["pair", "fst", "snd", "f", "open", "g'"]

-- A `heuristic:` item, a tactic's strings and attribute lists end where Tamarin's grammars
-- end them, not at a line end, a quote or a bracket.
set_option tamarin.flags "X" in
/* a header comment: the option above holds for the theory below */
theory ItemEnds begin
heuristic: C {t} o "or--acle"
#define Y
tactic: t
prio:
 regex "// a comment, then the value
 rule Hidden: [ ] --> [ ] "
equations: fst(<x, y>) = x,
#ifdef X & Y
rule A [process=|a]: [ ]|, color=#fff000]: [ In(x) ] --[ A(x) ]-> [ ]
#elselemma M: "F"
#endif
lemma L [heuristic={a]--b}, reuse]: "All x #i. A(x)@i ==> F"
end
#end_spthy

#guard items ItemEnds.deep = (["A"], 0, ["L"])

/-! ## Equations -/

-- Tamarin does not expand macros in equations.
/--
error: macro `m` in an equation: Tamarin does not expand macros in equations
-/
#guard_msgs in
theory MacroInEquation begin
functions: f/1, g/1
macros: m(x) = f(x)
equations: g(m(x)) = x
end

-- An equation of the theory that is also a rule derived from another one (D143) stays an
-- equation of the theory.
theory DerivedIsStated begin
functions: f/1, g/1, c/0
equations [convergent]: f(x) = c, f(x) = fst(<f(g(x)), x>)
end

#guard DerivedIsStated.sig.stated.map (fun r => r.lhs.spthy ++ " = " ++ r.rhs.spthy) =
    ["fst(pair(x0, x1)) = x0", "snd(pair(x0, x1)) = x1", "f(x0) = c", "f(x0) = c",
     "f(x0) = fst(pair(f(g(x0)), x0))"]

/-! ## Names -/

-- A user symbol with a builtin's name is renamed (D72), also where a nullary one is written
-- without parentheses.
/--
info: user symbols with a builtin's name, renamed (design document §7.1, D72): `sign` as `sign_u`
-/
#guard_msgs in
theory RenamedConstant begin
functions: sign/0, f/1
equations: f(sign()) = sign()
rule A: [ Fr(~k) ] --[ S(sign), S('c') ]-> [ Out(sign) ]
end
#end_spthy

#guard actions RenamedConstant.deep = ["S(sign_u())", "S('c')"]

-- Tamarin skips whitespace and comments after the quote that opens a name.
theory QuotedNames begin
builtins: xor
rule A: [ In(x) ] --[ S(' c'), S('/* x */c'), S('c '), S(x ⊕'c') ]-> [ ]
end
#end_spthy

#guard actions QuotedNames.deep = ["S('c')", "S('c')", "S('c ')", "S(xor(x, 'c'))"]

-- Tamarin's whitespace is Haskell's `isSpace`: U+00A0 is skipped, U+2028 is a character of the name.
theory NameWhitespace begin
rule A: [ In(x) ] --[ S(' c'), S(' c') ]-> [ ]
end
#end_spthy

#guard actions NameWhitespace.deep = ["S('c')", "S(' c')"]

-- Signing adds rewrite rules outside the symmetric decryption guard check.
/--
error: rule `Read` has explicit variants, whose normal-form guards have no semantics representation
-/
#guard_msgs in
theory AdditionalRewrite begin
builtins: signing, symmetric-encryption, natural-numbers
rule Read: [ In(<x,k>) ] --> [ Out(sdec(x,k)) ]
  variants
  rule (modulo AC) Read___VARIANT_2:
    [ In(<senc(z.2,k.1),k.1>) ] --> [ Out(z.2) ],
  rule (modulo AC) Read___VARIANT_1:
    [ In(<x.2,k.1>) ] --[ Kept(sdec(x.2,k.1)) ]-> [ Out(sdec(x.2,k.1)) ]
end

-- A rule modulo AC is a variant of a rule, or one of Tamarin's intruder rules.
/--
error: `rule (modulo AC) d_fst` is one of Tamarin's intruder rules, as a printed theory lists them: the semantics has its own, from the signature. Please remove it
-/
#guard_msgs in
theory IntruderRule begin
rule (modulo E) X: [ In(x) ] --[ A(x) ]-> [ ]
rule (modulo AC) d_fst: [ In( x ) ] --> [ Out( fst(x) ) ]
end

-- Tamarin identifies a symbol by its name, arity and options: a second declaration must agree.
/--
error: function symbol h/1 (private, constructor) is already declared as h/1 (public, constructor), by a builtin or an earlier declaration (for Tamarin a parse error: conflicting arities/options)
-/
#guard_msgs in
theory PrivateBuiltin begin
builtins: hashing
functions: h/1 [private]
end

/--
error: function symbol f/1 (public, constructor, NDC) is already declared as f/1 (public, constructor), by a builtin or an earlier declaration (for Tamarin a parse error: conflicting arities/options)
-/
#guard_msgs in
theory OptionsDiffer begin
functions: f/1, g/2 [destructor], g/2 [destructor], fst/1 [destructor]
functions: f/1 [NDC]
end

/--
error: lemma `sig`: its Lean declaration `LemmaNamedSig.sig` is also that of the theory's signature. Please rename one of them.
-/
#guard_msgs in
theory LemmaNamedSig begin
rule A: [ ] --[ S('c') ]-> [ ]
lemma sig: "All #i. S('c') @ i ==> T"
end

/--
error: lemma `x`: its Lean declaration `SharedName.x.deep` is also that of restriction `x`. Please rename one of them.
-/
#guard_msgs in
theory SharedName begin
rule A: [ ] --[ S('c') ]-> [ ]
restriction x: "All #i. S('c') @ i ==> T"
lemma x: "All #i. S('c') @ i ==> T"
end

/-! ## Formulas -/

-- A timepoint parameter of a predicate takes a timepoint.
/--
error: predicate `P`: the argument for its timepoint parameter `#i` must be a timepoint variable, written with `#`
-/
#guard_msgs in
theory PredicateTimepoint begin
predicates: P(#i) <=> Ex x. A(x) @ i
rule A: [ In(x) ] --[ A(x) ]-> [ ]
lemma l1: "All #i x. A(x) @ i ==> P('a')"
end

-- Tamarin reads the bare `j` as a message variable, not as the lemma's `#j`.
/--
error: predicate `P`: the argument for its timepoint parameter `#i` must be a timepoint variable, written with `#`
-/
#guard_msgs in
theory PredicateBareTimepoint begin
predicates: P(#i) <=> Ex x. A(x) @ i
rule A: [ In(x) ] --[ A(x) ]-> [ ]
lemma l1: "All #j x. A(x) @ j ==> P(j)"
end

-- Tamarin's `not` needs no space: where a formula may start with it, `note` is `not e`.
/--
error: `note` at the start of a formula: Tamarin reads it as `not e` (its `not` needs no space after it). Write `not ` and a space, or rename `note`
-/
#guard_msgs in
theory NotPrefix begin
rule A: [ In(note) ] --[ A(note) ]-> [ ]
lemma l0: "All note #i. A(note) @ i ==> not note = 'x' | (A(note) @ i & not (A(note) @ i))"
lemma l1: "All note #i. A(note) @ i ==> (note = 'x')"
end

/--
error: macro `m` uses itself: it has no expansion
-/
#guard_msgs in
theory RecursiveMacro begin
functions: f/1
macros: m(x) = f(m(x))
rule A: [ In(x) ] --[ A(m(x)) ]-> [ ]
end

/--
error: predicate `P` uses itself: it has no expansion
-/
#guard_msgs in
theory RecursivePredicate begin
predicates: P(x) <=> not P(x)
rule A: [ In(x) ] --[ A(x) ]-> [ ]
lemma l: "All x #i. A(x) @ i ==> P(x)"
end

-- A public variable at the start of a formula or after `not`.
theory PublicVariableAtoms begin
rule A: [ In(x), In($y) ] --[ A($y, x) ]-> [ ]
lemma l1: "All $x y #i. A($x, y) @ i ==> $x = y | not $x = y | $x << y | not $x << y"
end
#end_spthy

-- `<<` with Diffie-Hellman is read: the semantics has Tamarin's completed rules, for which
-- normal forms are unique (D401; the reader rejected it while it had the book's rules).
#guard_msgs in
theory SubtermWithDH begin
builtins: diffie-hellman
rule A: [ In(x) ] --[ A(x) ]-> [ ]
lemma l: "All x #i. A(x) @ i ==> not (x << x)"
end

-- Fact priority annotations (`[-]`, `[+]`, `[++]`, `[no_precomp]`) inside lemma and restriction formulas.
#guard_msgs in
theory FormulaFactAnnotations begin
rule A: [ In(x) ] --[ A(x) ]-> [ ]
restriction r: "All x #i. A(x)[+] @ #i ==> T"
lemma l1: "All x #i. A(x)[-] @ #i ==> not (Ex #j. K(x)[+]@#j)"
lemma l2: "All x #i. A(x)[++] @ #i ==> A(x)[no_precomp] @ #i"
end

-- Tamarin comments between entries (and after the last entry) of comma-separated declarations.
#guard_msgs in
theory CommentsInFunctionList begin
builtins: hashing // line comment after builtin
functions: f/1 // line comment before comma
         , g/2 /* block comment before comma */
         , priv/1 [private] // trailing comment
equations: f(priv(x)) = x // comment after equation
rule A: [ In(x) ] --[ A(f(g(x, priv(x)))) ]-> [ ]
lemma l: "All x #i. A(x) @ #i ==> T"
end

end ReaderRegressions
