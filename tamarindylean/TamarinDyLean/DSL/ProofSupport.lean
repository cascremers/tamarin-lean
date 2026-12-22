/-
  The Tamarin DSL (design document §7): the `theory … begin … end` command, which reads a
  Tamarin theory (in the DSL's spelling or, since D305, in Tamarin's: verbatim spthy) and
  elaborates it into the definitions of `TamarinDyLean/Semantics/`.

  This module is the table of contents: it only imports the thirteen parts, which are in
  `TamarinDyLean/DSL/`, and what they build on (the `Semantics/` modules and four small modules
  of `DSL/` that existed before, listed below). Each part uses only earlier ones, and each starts with a comment that
  says what it translates and what to compare it with. The parts, by what a reader needs them
  for:

  The ordinary semantics command passes its checked input to this emitter only in archived fixtures.

  Reading a theory (no meaning is decided)
    1  `DSL/Grammar.lean`                  the grammar, in both spellings; `#tamarin_msr`, `#tamarin_expand`
    2  `DSL/SyntaxTree.lean`               the syntax tree (`TTerm`, `TFact`, `TForm`, `TRule`, …) and the
                                           functions that read the syntax into it (`parseTerm`, …)
    3  `DSL/TermsAndFormulas.lean`         helpers on the syntax tree, the Tamarin-syntax printer
                                           (`termMsr`, …), Lean names for Tamarin names (`esc`)
    12 `DSL/Preprocess.lean`               Tamarin's preprocessor: `#define`, `#ifdef`, `#include`

  What a theory means (the parts to check against Tamarin)
    4  `DSL/BuildSignature.lean`           `builtins:`, `functions:`, `equations:`: the text of `T.sig`
    5  `DSL/BuiltinNameConflicts.lean`     user symbols with a builtin's name are renamed (D72; for
                                           theories in Tamarin's spelling)
    6  `DSL/Desugar.lean`                  macros, predicates, `let`, `_restrict`, n-ary applications,
                                           the sides of `diff`: `resolveTerm`, `resolveForm`, `desugarRule`
    8  `DSL/Emit.lean`                     the Lean text of a rule (`ruleCode`), a lemma (`lemmaCode`), a
                                           restriction (`restrictionCode`), a formula (`formLean`), a term
                                           (`termLean`), the types `Fact` and `Action`; with a table
                                           "Tamarin → generated Lean text"
    13 `DSL/Theory.lean`                   the fixture emitter: `emitProofFixture` (its steps are numbered), `emitRules`
                                           (`transition`), `emitProps` (`Restrictions`, the lemmas),
                                           `emitSide` (diff mode)

  Other forms of the same theory, and support
    7  `DSL/SemanticsData.lean`                 the theory as data (`Tamarin.Semantics`), on which the semantics is defined. A rule is defined from its data (D229),
                                           and the kernel checks that it is the rule as `DSL/Emit.lean`
                                           writes it (`R.eq_1`), so that file may be checked in its place
    9  `DSL/Readable.lean`                 the readable commands `tamarin_rule`, `tamarin_lemma`,
                                           `tamarin_restriction` (D78): printing, reading back, and the
                                           check that they stand for the text of `DSL/Emit.lean`
    10 `DSL/Checks.lean`                   `L.check`: a formula evaluated on a concrete trace (replays,
                                           tests); no lemma statement depends on it
    11 `DSL/Kits.lean`                     lemmas for proofs, stored as text: `ruleKit`, `originKit`; no
                                           lemma statement depends on them

  Already apart, as before: `DSL/Notation.lean` (the notation of the readable commands, D78),
  `DSL/NormalizeSpthy.lean` (Tamarin's spelling replaced byte for byte, D305), `DSL/RuleEqns.lean`
  (a derived rule's equation `R.eq_1`, D229) and `DSL/StringLits.lean` (distinct rule names,
  D224).

  A theory is elaborated in one go (D17): its items are read into the syntax tree (2), resolved
  and desugared (4–6), and Lean source text is generated (8, 13) and elaborated with source
  positions pointing to the theory's items; the generated text and the desugared theory in
  Tamarin's syntax are kept as strings (`#tamarin_expand T`, `#tamarin_msr T`). The steps are
  listed at the top of `DSL/Theory.lean`.

  Where each Tamarin construct is translated. For each construct: where its syntax is read into
  the syntax tree, where it is desugared or checked, and where its Lean text is generated
  (`Module: functions`; `elabTheory` is in `DSL/Theory.lean`, and "step" refers to its numbered
  comments). The grammar of every construct is in `DSL/Grammar.lean`.

  * rule: premises, actions, conclusions
      read                SyntaxTree: `parseFact`; `elabTheory` step 1c
      desugared, checked  Desugar: `desugarRule`
      generated           Emit: `ruleCode`; Theory: `emitRules` (`rules`, `transition`)
  * `Fr`, `In`, `Out` (and `Ded`: in any capitalisation, with one argument, as Tamarin's parser)
      read                SyntaxTree: `specialFact?`, `parseFact`
      desugared, checked  Desugar: `checkSpecial` (where they may occur), `desugarRule` (`Fr` binds
                          its variable, which must be a fresh or a message variable, D333)
      generated           Emit: `ruleCode` (`nFresh` and `R.x fr`; `Tamarin.LFact.In`; `outs`)
  * `K` (in formulas only)
      read                SyntaxTree: `parseFact` (one argument, no `!`, D333)
      desugared, checked  Desugar: `checkSpecial` (not a premise, an action or a conclusion of a
                          rule, D324; see the note on `K` in `DSL/Emit.lean`)
      generated           Emit: `formLean` (`Tamarin.LAction.K`)
  * `KU`, `KD`
      read                SyntaxTree: `specialFact?`
      desugared, checked  TermsAndFormulas: `unsupportedAtoms`; Theory: `lemmasInScope`, `elabTheory` step 3
      generated           nothing: such a lemma is omitted with a warning, such a restriction is an
                          error (D15)
  * `!F` (persistent facts and actions)
      read                SyntaxTree: `parseFact`
      desugared, checked  TermsAndFormulas: `actName` (`!A` and `A` are different actions)
      generated           Emit: `ruleCode` (`Tamarin.Prem.persistent`; see the note on `!F` in
                          `DSL/Emit.lean`)
  * variable sorts (`x`, `$x`, `~x`, `%x`, `#i`, `x:s`) and well-formedness
      read                SyntaxTree: `VSort`, `sortOf`, `parseTerm`, `parseQVar`
      desugared, checked  Desugar: `resolveTerm` (a bare name is a variable or a constant)
      generated           Emit: `ruleCode` (the rule's `wf`), `formLean` (`bind`: the guards of the
                          quantifiers)
  * `let … in`
      read                `elabTheory` step 1c
      desugared, checked  Desugar: `desugarRule`, `substLetRefs`, `expandLetRefs`, `natLetIdents`;
                          TermsAndFormulas: `substIdents`
      generated           Emit: `ruleCode` (the definitions `R.x σ fr`, D79)
  * `macros:`
      read                `elabTheory` step 1a
      desugared, checked  Desugar: `resolveTerm`
      generated           nothing of its own (expanded)
  * `predicates:`
      read                `elabTheory` step 1a
      desugared, checked  Desugar: `resolveForm`; TermsAndFormulas: `substForm`
      generated           nothing of its own (expanded)
  * `_restrict(φ)`
      read                `elabTheory` step 1c
      desugared, checked  Desugar: `desugarRule`, `rewrTerm`, `rewrForm`, `nowCount`
      generated           an action `Restr_<rule>_<k>` of the rule and a restriction, generated as
                          any other
  * formulas: `All`, `Ex`, `@`, `<`, `=`, `<<`, `T`, `F`, connectives
      read                SyntaxTree: `parseForm`, `parseQVar`, `parseTime`
      desugared, checked  Desugar: `resolveForm`; every variable is bound, with its sort
                          (`checkBoundVars`, `checkBoundTimes`), and no term applies a reducible
                          function symbol (`checkFormulaTerms`): Tamarin's check "Formula terms"
      generated           Emit: `formLean`, `subtermLean`
  * `last(#i)`
      read                SyntaxTree: `parseForm`
      desugared, checked  TermsAndFormulas: `unsupportedAtoms`; Theory: `lemmasInScope`, `elabTheory` step 3
      generated           nothing (D21: omitted or an error); `formLean` knows `Tamarin.IsLast`
  * lemmas: attributes, `all-traces`, `exists-trace`
      read                SyntaxTree: `parseAttrs`; `elabTheory` step 1c
      desugared, checked  Theory: `TLemma.sides` (`[left]`, `[right]`); other attributes have no
                          effect
      generated           Emit: `lemmaCode` (`Tamarin.AllTraces`, `Tamarin.ExistsTrace`); Theory:
                          `emitProps`
  * `restriction`, `axiom`
      read                `elabTheory` step 1c
      desugared, checked  Theory: `elabTheory` steps 2 and 3, `TRestriction.sides`
      generated           Emit: `restrictionCode`; Theory: `emitProps` (`Restrictions`)
  * `builtins:`
      read                `elabTheory` step 1a
      desugared, checked  BuildSignature: `builtinFuns`, `builtinDestructors`, `builtinLhss`
      generated           BuildSignature: `sigCode` (`builtinLean`)
  * `functions:` with `[private]`, `[destructor]`, `[AC]`
      read                `elabTheory` step 1a
      desugared, checked  BuildSignature: `recogniseAC`; BuiltinNameConflicts: `planRenames` (D72)
      generated           BuildSignature: `sigCode`, `acSymsText`
  * `equations:`, `equations [convergent]:`
      read                `elabTheory` step 1b
      desugared, checked  BuildSignature: `recogniseAC`, `sigCode` (the checks), `gpReducible`,
                          `mentionsAC`
      generated           BuildSignature: `sigCode` (`toEquationTerm` and `Convergent.leanText`; derived rules, D143)
  * explicit variants (`rule … variants …`)
      read                Syntax: `variantDecl`; `elabTheory` step 1c
      desugared, checked  Desugar: `normalApps`; Theory: `elabTheory` step 2
      generated           Emit: `ruleCode` (in `wf`: `Tamarin.Semantics.Signature.normalApps`)
  * natural numbers: `%x`, `%1`, `%+`
      read                SyntaxTree: `natOneTerm`, `binOp?`
      desugared, checked  Desugar: `resolveTerm`, `natSorted`, `natLetIdents`
      generated           Emit: `termLean`, `ruleCode`, `formLean` (`natScope`); as data:
                          SemanticsData: `sortSemantics`, `termSemantics` (`%1`, `%+`)
  * tuples `<a, b, c>`, `f{a, b}k`, `f(a, b)` for a unary `f`, AC symbols with n arguments
      read                SyntaxTree: `parseTerm`
      desugared, checked  Desugar: `resolveTerm` (Tamarin's `naryOpApp` and `fAppAC`)
      generated           Emit: `termLean` (`Tamarin.tuple`, `Tamarin.app`)
  * the operators `^`, `*`, `XOR`, `+`
      read                SyntaxTree: `parseTerm`, `binOp?`
      desugared, checked  Desugar: `resolveTerm` (the builtin must be loaded)
      generated           Emit: `termLean` (`Tamarin.app sig "exp"`, `"mult"`, `"xor"`, `"union"`)
  * diff mode: `diff(l, r)`, `[left]`, `[right]`
      read                `elabTheory` step 1d; TermsAndFormulas: `hasDiff`
      desugared, checked  Desugar: `resolveTerm` (`Ctx.side`); TermsAndFormulas: `TForm.isSafety`,
                          `diffInternalActions`
      generated           Theory: `emitSide`, `Observational_equivalence` (`elabTheory` step 5c)
  * Tamarin's well-formedness checks and the decisions of its parser, one by one:
    `docs/tamarin-wellformedness.md`
      checked             Theory: `checkDeclaredBeforeUse` (a constant is declared before its use),
                          `symbolsOf` (one arity per fact and action, one multiplicity per fact);
                          Desugar: `Ctx.isConst` (a constant's name is never a variable),
                          `checkSpecial`, `checkBoundVars`, `checkFormulaTerms`, `RuleOut.unbound`
  * `#ifdef`, `#define`, `#include`
      read                Syntax: `ifdefBlock`, `iDefine`, `iInclude`
      desugared, checked  Preprocess: `expandItems`; Theory: `theoryItemsOf`
      generated           nothing of their own (evaluated)
  * names: Lean keywords, names that start with a digit, `x.1`, clashes
      read                Grammar: `tname`
      desugared, checked  TermsAndFormulas: `esc`, `actName`; Desugar: `reservedRuleName`
      generated           Emit: `binderName`, `ruleCode` (field names); Readable: `escCall`,
                          `timeCompact`
-/
-- What the generated text refers to (a theory file imports `TamarinDyLean` only)
import Lean
import TamarinDyLean.Semantics.Model
import TamarinDyLean.DSL.Notation
import TamarinDyLean.Semantics.ModelOfData
import TamarinDyLean.Semantics.RuleOfData
import TamarinDyLean.DSL.RuleEqns
import TamarinDyLean.Correspondence.Fragment
import Tamarin.Equations.Convergent
import TamarinDyLean.DSL.StringLits
import Tamarin.DSL.NormalizeSpthy
-- The parts of the `theory` command, in order
import Tamarin.DSL.Grammar
import Tamarin.DSL.SyntaxTree
import Tamarin.DSL.TermsAndFormulas
import Tamarin.DSL.BuildSignature
import Tamarin.DSL.BuiltinNameConflicts
import Tamarin.DSL.Desugar
import TamarinDyLean.DSL.SemanticsData
import TamarinDyLean.DSL.Emit
import TamarinDyLean.DSL.Readable
import TamarinDyLean.DSL.Checks
import TamarinDyLean.DSL.Kits
import Tamarin.DSL.Preprocess
import TamarinDyLean.DSL.Theory
