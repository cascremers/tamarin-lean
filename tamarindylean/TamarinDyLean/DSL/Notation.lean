/-
  Readable notation for Tamarin messages and rules (design decision D78).

  Message notations (scoped: `open Tamarin.Notation` enables them):

    notation        meaning
    f(a, b)         Tamarin.app sig "f" [a, b]      `sig`: the signature in scope
    ⟪a, b, c⟫       Tamarin.tuple sig [a, b, c]     Tamarin's <a, b, c>
    a ^ₜ e          Tamarin.app sig "exp" [a, e]    Diffie-Hellman exponentiation
    %1              Tamarin.natOne                  the natural number one
    a %+ b          Tamarin.natPlus a b             addition of natural numbers

  Lean's own `^` is not used: an `HPow` instance would put a different function into the
  term. With the option `pp.tamarin` (default `true`) such terms are also printed this
  way, in proof goals too; `set_option pp.tamarin false` shows them in full.

  The `theory` command writes each rule as a `tamarin_rule` command, whose syntax is
  declared here (it is elaborated in `TamarinDyLean/DSL/Readable.lean`):

    tamarin_rule Init_2 (~eskI $I $R ~lkI hkI pkR Y)
      let exI := h1(⟪~eskI, ~lkI⟫)
      let kI := h2(⟪Y ^ₜ ~lkI, pkR ^ₜ exI, Y ^ₜ exI, $I, $R⟫)
      prems   [ Init_1(~eskI, $I, $R, ~lkI, hkI), !Pk($R, pkR), In(Y) ]
      actions [ Accept(~eskI, $I, $R, kI), Sid(~eskI, ⟪"Init", $I, $R, hkI, Y⟫) ]
      concs   [ !Sessk(~eskI, kI) ]

  It stands for the `structure Init_2.Vars`, the definitions of its `let`s and fresh values
  (D79) and the `def Init_2 : Tamarin.Rule Fact Action`: the command rebuilds their Lean text
  and elaborates it; the `theory` command checks that this is its own text. Since D229 the
  rule is derived from its data: `Init_2 := Init_2.derive ()`, where `Init_2.derive ()` is
  `Tamarin.Semantics.Rule.exec sig Init_2.deep …` (`TamarinDyLean/Semantics/RuleOfData.lean`), and the
  record described below is the equation `Init_2.eq_1` of that definition, which Lean's
  kernel checks. (In a theory whose rules are not written as data, with an action name of both
  multiplicities for instance, the record is the definition itself.)
  * The parenthesised variables, in this order, are the fields of `Init_2.Vars`, and give
    `wf` in this order: `~x` is `Tamarin.isFresh σ.x = true`, `$x` is
    `Tamarin.isPub σ.x = true`, a message variable `x` is `Tamarin.IsNormal sig σ.x`; with
    natural numbers, `%x` is `Tamarin.isNat σ.x = true` and `$x` is
    `Tamarin.isPubName σ.x = true` (`TamarinDyLean/Semantics/Naturals.lean`).
    A field is named after its variable, with a suffix (`x_fresh`, `x_pub`, `x_msg`, `x_nat`)
    when the name occurs with several sorts.
  * Each `Fr(~x)` premise is a fresh value: `nFresh` counts them, and `~x` stands for
    `Init_2.x fr`, the definition `abbrev Init_2.x (fr : Vector DY.Bytes n) := fr[i]` (D79).
    In the body, `x` stands for `σ.x`.
  * `let x := t` defines `abbrev Init_2.x (σ : Init_2.Vars) (fr) : DY.Bytes := t`, and `x`
    stands for `Init_2.x σ fr` in the rest of the rule (D79). The names are the DSL's: a
    Tamarin `let` that binds a name twice, or a name of a variable of the rule, is primed
    (`x'`), so each name is defined once.
  * `normal [ t, … ]` (an explicit variant of a rule, design document §14, item 35): an
    instance fires only if building each listed application rewrites nothing at its root,
    that is, the instance is in normal form, as Tamarin's solver requires of a variant's
    instances. It adds `Tamarin.Semantics.Signature.normalApps sig [("f", [a, …]), …] = true` to `wf`.
  * A premise `F(…)` is `Tamarin.Prem.linear (Tamarin.LFact.user (Fact.F …))`, `!F(…)`
    is `Tamarin.Prem.persistent (…)`, `In(m)` is `Tamarin.Prem.linear (Tamarin.LFact.In m)`;
    an action `A(…)` is `Action.A …`; a conclusion `F(…)` is `Fact.F …`, and `Out(m)`
    puts `m` into `outs`. A constant `"c"` is `Tamarin.pub "c"` (the DSL's spelling of
    Tamarin's `'c'`).

  Lemmas and restrictions are written as `tamarin_lemma` and `tamarin_restriction` commands
  in the same way (see "Lemmas and restrictions" below).
-/
import Lean
import TamarinDyLean.Semantics.Term

namespace Tamarin.Notation

open Lean

/-! ## Messages -/

/-- `f(a, b)`: the message `Tamarin.app sig "f" [a, b]`, with the signature `sig` in scope. -/
scoped syntax:max (name := msgApp) ident noWs "(" term,* ")" : term
/-- `⟪a, b, c⟫`: Tamarin's tuple `<a, b, c>`, that is `Tamarin.tuple sig [a, b, c]`. -/
scoped syntax:max (name := msgTuple) "⟪" term,* "⟫" : term
/-- `a ^ₜ e`: Diffie-Hellman exponentiation, `Tamarin.app sig "exp" [a, e]`
    (left-associative, as Tamarin's `^`). -/
scoped syntax:75 (name := msgExp) term:75 " ^ₜ " term:76 : term
/-- `~x`: the fresh variable `x`, in the body of `tamarin_rule` only. -/
scoped syntax:max (name := msgFresh) "~" noWs ident : term
/-- `%x`: the natural-number variable `x`, in the body of `tamarin_rule`, `tamarin_lemma` and
    `tamarin_restriction` only. `atomic`: Lean's `a % b` (with a space) must not commit to it. -/
scoped syntax:max (name := msgNat) atomic("%" noWs ident) : term
/-- `%1`: Tamarin's natural number one, `Tamarin.natOne`. -/
scoped syntax:max (name := msgNatOne) atomic("%" noWs num) : term
/-- `a %+ b`: Tamarin's addition of natural numbers, `Tamarin.natPlus a b` (left-associative,
    as Tamarin's `%+`). -/
scoped syntax:65 (name := msgNatPlus) term:65 " %+ " term:66 : term

/-- A function symbol written as an identifier. -/
def symbolName? (id : Syntax) : Option String :=
  match id.getId with
  | .str .anonymous s => some s
  | _ => none

/-- The `sig` of the theory in scope (deliberately not hygienic). -/
def sigIdent : Ident := mkIdent `sig

@[macro msgApp] def expandMsgApp : Macro := fun stx => do
  let some f := symbolName? stx[0] | Macro.throwErrorAt stx[0] "expected a function symbol"
  let args : Array Term := stx[2].getSepArgs.map (⟨·⟩)
  `(Tamarin.app $sigIdent $(quote f) [$args,*])

@[macro msgTuple] def expandMsgTuple : Macro := fun stx => do
  let args : Array Term := stx[1].getSepArgs.map (⟨·⟩)
  `(Tamarin.tuple $sigIdent [$args,*])

@[macro msgExp] def expandMsgExp : Macro := fun stx => do
  `(Tamarin.app $sigIdent "exp" [$(⟨stx[0]⟩), $(⟨stx[2]⟩)])

@[macro msgFresh] def expandMsgFresh : Macro := fun stx =>
  Macro.throwErrorAt stx "`~x` is a fresh variable of a rule: it can only occur in `tamarin_rule`"

@[macro msgNat] def expandMsgNat : Macro := fun stx =>
  Macro.throwErrorAt stx "`%x` is a natural-number variable: it can only occur in `tamarin_rule`, `tamarin_lemma` and `tamarin_restriction`"

@[macro msgNatOne] def expandMsgNatOne : Macro := fun stx => do
  unless stx[1].isNatLit? == some 1 do
    Macro.throwErrorAt stx "the only natural-number literal is `%1`"
  `(Tamarin.natOne)

@[macro msgNatPlus] def expandMsgNatPlus : Macro := fun stx => do
  `(Tamarin.natPlus $(⟨stx[0]⟩) $(⟨stx[2]⟩))

/-! ## Printing -/

register_option pp.tamarin : Bool := {
  defValue := true
  descr := "(pretty printer) print Tamarin messages as f(a, b), ⟪a, b⟫ and a ^ₜ e"
}

open PrettyPrinter Delaborator SubExpr

/-- The elements of a list literal, delaborated. -/
partial def delabListElems : DelabM (Array Term) := do
  let e ← getExpr
  if e.isAppOfArity ``List.nil 1 then return #[]
  if e.isAppOfArity ``List.cons 3 then
    let h ← withNaryArg 1 delab
    let t ← withNaryArg 2 delabListElems
    return #[h] ++ t
  failure

/-- `Tamarin.app sig "f" [a, b]` as `f(a, b)`, and `Tamarin.app sig "exp" [a, e]` as `a ^ₜ e`. -/
@[delab app.Tamarin.app]
def delabApp : Delab := do
  unless (← getOptions).getBool `pp.tamarin true do failure
  let e ← getExpr
  let n := e.getAppNumArgs
  unless n ≥ 3 do failure
  let .lit (.strVal f) := (e.getArg! (n - 2)).consumeMData | failure
  let args ← withNaryArg (n - 1) delabListElems
  if f == "exp" && args.size == 2 then
    return ⟨mkNode ``msgExp #[args[0]!, mkAtom "^ₜ", args[1]!]⟩
  return ⟨mkNode ``msgApp #[mkIdent (.mkSimple f), mkAtom "(",
    Syntax.mkSep (args.map (·.raw)) (mkAtom ","), mkAtom ")"]⟩

/-- `Tamarin.tuple sig [a, b]` as `⟪a, b⟫`. -/
@[delab app.Tamarin.tuple]
def delabTuple : Delab := do
  unless (← getOptions).getBool `pp.tamarin true do failure
  let e ← getExpr
  let n := e.getAppNumArgs
  unless n ≥ 2 do failure
  let args ← withNaryArg (n - 1) delabListElems
  return ⟨mkNode ``msgTuple #[mkAtom "⟪", Syntax.mkSep (args.map (·.raw)) (mkAtom ","),
    mkAtom "⟫"]⟩

/-! ## Rules (elaborated in `TamarinDyLean/DSL/Readable.lean`) -/

declare_syntax_cat tamarin_rvar
declare_syntax_cat tamarin_rfact

/-- A fresh variable `~x` of a rule. -/
scoped syntax (name := rvFresh) "~" noWs ident : tamarin_rvar
/-- A public variable `$x` of a rule (Lean may also read `$x` as an antiquotation). -/
scoped syntax (name := rvPub) "$" noWs ident : tamarin_rvar
/-- A natural-number variable `%x` of a rule. -/
scoped syntax (name := rvNat) "%" noWs ident : tamarin_rvar
/-- A message variable `x` of a rule. -/
scoped syntax (name := rvMsg) ident : tamarin_rvar

/-- A linear fact `F(…)` (or a fact that is neither, such as `In(m)` or an action). -/
scoped syntax (name := rfLin) ident noWs "(" term,* ")" : tamarin_rfact
/-- A persistent fact `!F(…)`. -/
scoped syntax (name := rfPers) "!" noWs ident noWs "(" term,* ")" : tamarin_rfact

/-- `let x := t`: Tamarin's `let`, substituted. The message ends with its line. -/
syntax ruleLet := "let " ident " := " withPosition(term)

/-- A Tamarin rule, see the head of this file. -/
scoped syntax (name := ruleCmd) "tamarin_rule " ident " (" tamarin_rvar* ")"
  ruleLet* &"prems" " [" tamarin_rfact,* "]" &"actions" " [" tamarin_rfact,* "]"
  &"concs" " [" tamarin_rfact,* "]" (&"normal" " [" term,* "]")? : command

/-! ## Lemmas and restrictions (elaborated in `TamarinDyLean/DSL/Readable.lean`)

  `tamarin_lemma L [attrs] : all-traces φ` (or `exists-trace`) stands for exactly the
  `def L : Prop := Tamarin.AllTraces Action transition Restrictions (fun tr => ⟦φ⟧)` that the
  DSL generated before D78, and `tamarin_restriction R : φ` for
  `def R (tr : DY.ExecTrace) : Prop := ⟦φ⟧`. The formula is Tamarin's, with the DSL's
  Unicode connectives and the message notation above:
  * `A(t, …) @ #i` is `Tamarin.ActionAt tr i (Tamarin.LAction.user (Action.A t …))`, and
    `K(t) @ #i` is `Tamarin.ActionAt tr i (Tamarin.LAction.K t : Tamarin.LAction Action)`;
  * `#i < #j` and `#i = #j` compare timepoints (`Nat`), `t = u` compares messages;
  * `last(#i)` is `Tamarin.IsLast Action tr i`, and `a ⊏ b` (Tamarin's `a << b`) is
    `Tamarin.StrictSubterm a b`;
  * `¬`, `∧`, `∨`, `⇒` (Lean's `→`), `⇔` (`↔`), `⊤` and `⊥` (`_root_.True`, `_root_.False`);
  * `∀ #i x $y ~z. φ` binds `i : Nat` and `x y z : DY.Bytes`, with the guards
    `Tamarin.isPub y = true` and `Tamarin.isFresh z = true` (`→` after `∀`, `∧` after `∃`).
    A message variable that occurs below a symbol that `Tamarin.app` normalises itself (the
    multiset union, a Diffie-Hellman symbol, exclusive or, `pmult` and `em` of bilinear
    pairing, a user-defined AC symbol: `TamarinDyLean.nfSym`) also gets the guard
    `Tamarin.IsNormal sig x` (D71). With natural numbers,
    `∀ %n` binds `n : DY.Bytes` with the guard `Tamarin.isNat n = true`, a public variable gets
    `Tamarin.isPubName y = true`, and `a ⊏ b` is `Tamarin.StrictSubtermN a b`. With user-defined
    AC symbols that no equation has at their root (`f/2 [AC]`, not an exclusive or), `a ⊏ b` is
    `Tamarin.StrictSubtermAC acs a b` (`Tamarin.StrictSubtermNAC acs a b` with numbers), with the
    sub-sums of the symbols `acs` (D290). -/

declare_syntax_cat tamarin_qvar
declare_syntax_cat tamarin_form
declare_syntax_cat tamarin_lattr

scoped syntax (name := qvTime) "#" noWs ident : tamarin_qvar
scoped syntax (name := qvFresh) "~" noWs ident : tamarin_qvar
scoped syntax (name := qvPub) "$" noWs ident : tamarin_qvar
scoped syntax (name := qvNat) "%" noWs ident : tamarin_qvar
scoped syntax (name := qvMsg) ident : tamarin_qvar

scoped syntax:max (name := fTrue) "⊤" : tamarin_form
scoped syntax:max (name := fFalse) "⊥" : tamarin_form
scoped syntax:max (name := fAction) tamarin_rfact " @ " "#" noWs ident : tamarin_form
scoped syntax:max (name := fEq) term:51 " = " term:51 : tamarin_form
/-- `$x = t`, which Lean reads as an antiquotation followed by `= t`. -/
scoped syntax:50 (name := fEqAnti) tamarin_form:max " = " term:51 : tamarin_form
scoped syntax:max (name := fTimeEq) "#" noWs ident " = " "#" noWs ident : tamarin_form
scoped syntax:max (name := fLess) "#" noWs ident " < " "#" noWs ident : tamarin_form
scoped syntax:max (name := fLast) &"last" noWs "(" "#" noWs ident ")" : tamarin_form
scoped syntax:max (name := fSubterm) term:51 " ⊏ " term:51 : tamarin_form
scoped syntax:max (name := fParen) "(" tamarin_form ")" : tamarin_form
scoped syntax:max (name := fNot) "¬" tamarin_form:max : tamarin_form
scoped syntax:40 (name := fAnd) tamarin_form:41 " ∧ " tamarin_form:40 : tamarin_form
scoped syntax:35 (name := fOr) tamarin_form:36 " ∨ " tamarin_form:35 : tamarin_form
scoped syntax:30 (name := fImp) tamarin_form:31 " ⇒ " tamarin_form:30 : tamarin_form
scoped syntax:25 (name := fIff) tamarin_form:26 " ⇔ " tamarin_form:26 : tamarin_form
scoped syntax:max (name := fAll) "∀ " tamarin_qvar+ ". " tamarin_form : tamarin_form
scoped syntax:max (name := fEx) "∃ " tamarin_qvar+ ". " tamarin_form : tamarin_form

scoped syntax (name := laPlain) ident : tamarin_lattr
scoped syntax (name := laVal) ident "=" ident : tamarin_lattr

/-- A Tamarin lemma, see above. -/
scoped syntax (name := lemmaCmd) "tamarin_lemma " ident (" [" tamarin_lattr,* "]")? " : "
  ("all-traces" <|> "exists-trace") tamarin_form : command

/-- A Tamarin restriction, see above. -/
scoped syntax (name := restrictionCmd) "tamarin_restriction " ident " : " tamarin_form : command

end Tamarin.Notation
