/-
  The `theory` command, part 8 of 13: the Lean text of rules, lemmas and restrictions.
  **This is the file to check**: together with `DSL/Desugar.lean` (what is desugared before)
  and `emitRules`/`emitProps` in `DSL/Theory.lean` (`transition`, `Restrictions`), it decides
  what a translated theory means.

  The `theory` command generates Lean source text and elaborates it. For a desugared rule
  (`RuleOut`), `ruleCode` writes a record `R : Tamarin.Rule Fact Action`; for a lemma or a
  restriction, `lemmaCode` and `restrictionCode` write a `Prop` whose body `formLean` writes.
  The targets are defined once for all theories: `Tamarin.Rule`, `Tamarin.Prem`,
  `Tamarin.LFact`, `Tamarin.LAction`, `Tamarin.ActionAt`, `Tamarin.AllTraces` and
  `Tamarin.ExistsTrace` in `TamarinDyLean/Semantics/Model.lean`; `Tamarin.app`, `Tamarin.tuple`,
  `Tamarin.pub`, `Tamarin.isPub`, `Tamarin.isFresh`, `Tamarin.IsNormal` and
  `Tamarin.StrictSubterm` in `TamarinDyLean/Semantics/Term.lean`; the natural numbers in
  `TamarinDyLean/Semantics/Naturals.lean`; the normal-form guard of explicit variants in
  `TamarinDyLean/Semantics/Variants.lean`. Compare with the Tamarin book, Ch. "Foundations of
  Protocol Modeling in Tamarin" (§"Terms", §"Facts", §"Rules") and Ch. "Specifying Trace
  Properties in Tamarin" (§"Syntax"), and with `#tamarin_expand T` on any theory.

  What is generated, for a rule `R` (all in `ruleCode`; terms by `termLean`, facts by `factCtor`):

    Tamarin                        generated Lean text
    ---------------------------    -------------------------------------------------------------
    message variable `x`           field `x : DY.Bytes` of `structure R.Vars`; in terms `σ.x`;
                                   in `wf`: `Tamarin.IsNormal sig σ.x`
    public variable `$x`           field `x`; in `wf`: `Tamarin.isPub σ.x = true`
                                   (with natural numbers: `Tamarin.isPubName σ.x = true`)
    fresh variable `~x`            field `x`; in `wf`: `Tamarin.isFresh σ.x = true`
      … bound by `Fr(~x)`          no field: `(R.x fr)`, where `abbrev R.x fr := fr[i]` is the
                                   value of the `i`-th `Fr` premise; `nFresh` counts them (D79)
    natural number `%x`            field `x`; in `wf`: `Tamarin.isNat σ.x = true`
    a name with several sorts      fields `x_msg`, `x_pub`, `x_fresh`, `x_nat`
    `let x = t in`                 `abbrev R.x (σ : R.Vars) (fr) : DY.Bytes := t`; in terms
                                   `(R.x σ fr)` (D79; primed if the name is taken)
    constant `'c'`                 `(Tamarin.pub "c")`
    `f(t₁, …, tₙ)`                 `(Tamarin.app sig "f" [t₁, …, tₙ])`; so are `a ^ b`
                                   (`exp`), `a * b` (`mult`), `a ⊕ b` (`xor`), `a + b` (`union`)
    tuple `<t₁, …, tₙ>`            `(Tamarin.tuple sig [t₁, …, tₙ])` (nested pairs)
    `%1`, `a %+ b`                 `Tamarin.natOne`, `(Tamarin.natPlus a b)`
    premise `F(ts)`                `Tamarin.Prem.linear (Tamarin.LFact.user (Fact.F ts))`
    premise `!F(ts)`               `Tamarin.Prem.persistent (Tamarin.LFact.user (Fact.F ts))`
    premise `In(m)`                `Tamarin.Prem.linear (Tamarin.LFact.In m)`
    premise `Fr(~x)`               no premise: one more fresh value (`nFresh`)
    action `A(ts)`, `!A(ts)`       `Action.A ts`, `Action.«!A» ts` in `actions`
    conclusion `F(ts)`, `!F(ts)`   `Fact.F ts` in `concs`: one constructor per fact name, and
                                   the premise that reads a fact says whether it consumes it
                                   (see the note on `!F` below)
    conclusion `Out(m)`            `m` in `outs`
    an explicit variant            in `wf` also `Tamarin.Semantics.Signature.normalApps sig [("f", [ts]), …]
                                   = true` (design document §14, item 35)
    a variable in two `Fr`         `wf := False`: the rule never fires (design document §15.6)

  `wf` is the conjunction of the variables' conditions, in the order of the fields (`True` if
  there are none); the test of each sort is written in one place, `sortGuard`, for the rules
  and for the quantifiers below. When the rule is derived from its data (D229, the default),
  the same record is the right-hand side of `R.eq_1`, and `R := R.derive ()`.

  Note on `!F`. For Tamarin, `!F` and `F` are different facts. For actions they are different
  constructors here too (`actName`). For the facts of the state there is one constructor
  `Fact.F`, which is right as long as each fact name has one multiplicity. Tamarin's
  well-formedness check reports a name with both ("Fact multiplicity issues", `factReports` in
  `Theory/Tools/Wellformedness.hs`), and so does the `theory` command, as an error (D322,
  `symbolsOf` in `DSL/Theory.lean`).

  Note on `K`. In a formula, `K(m) @ #i` is the attacker's action (`Tamarin.LAction.K`, logged
  by the model's `isend`). Tamarin reserves the name, and `KU`, `KD`, `In`, `Out` and `Fr`: its
  well-formedness check reports a rule that uses one of them as an action, and `K`, `KU` or
  `KD` anywhere in a rule (`reservedFactNameRules'`, `Theory/Tools/Wellformedness.hs`). The
  `theory` command rejects the same uses (`checkSpecial` in `DSL/Desugar.lean`, D324), and a
  `K` with another arity than one or with a `!` anywhere (`parseFact`, D333: for Tamarin that
  is a different fact, which no rule logs), so the only `K` of a theory is the attacker's.

  For a formula (all in `formLean`), on a trace `tr`:

    Tamarin                        generated Lean text
    ---------------------------    -------------------------------------------------------------
    `T`, `F`                       `_root_.True`, `_root_.False`
    `A(ts) @ #i`                   `Tamarin.ActionAt tr i (Tamarin.LAction.user (Action.A ts))`
    `K(m) @ #i`                    `Tamarin.ActionAt tr i (Tamarin.LAction.K m : …)`
    `s = t`                        `s = t` (equality of normal forms: terms are built by `app`)
    `#i = #j`, `#i < #j`           `i = j`, `i < j` (natural numbers)
    `s << t`                       `Tamarin.StrictSubterm s t` (`…N` with natural numbers,
                                   `…AC [fs]` with free user-defined AC symbols `fs`, D290)
    `last(#i)`                     `Tamarin.IsLast Action tr i` (the `theory` command rejects or
                                   omits formulas with `last`, D21)
    `not φ`, `φ & ψ`, `φ | ψ`      `¬ (φ)`, `(φ) ∧ (ψ)`, `(φ) ∨ (ψ)`
    `φ ==> ψ`, `φ <=> ψ`           `(φ) → (ψ)`, `(φ) ↔ (ψ)`
    `All #i. φ`                    `∀ (i : Nat), φ`
    `All x. φ`                     `∀ (x : DY.Bytes), φ`; if `x` occurs in `φ` below a symbol
                                   whose normal form does not determine its arguments (`nfOfEnv`:
                                   multiset union, Diffie-Hellman, `pmult` and `em`, exclusive
                                   or, `%+`, AC symbols):
                                   `∀ (x : DY.Bytes), Tamarin.IsNormal sig x → φ` (D71)
    `All $x. φ`                    `∀ (x : DY.Bytes), Tamarin.isPub x = true → φ`
                                   (with natural numbers: `Tamarin.isPubName`)
    `All ~x. φ`                    `∀ (x : DY.Bytes), Tamarin.isFresh x = true → φ`
    `All %x. φ`                    `∀ (x : DY.Bytes), Tamarin.isNat x = true → φ`
    `Ex …. φ`                      `∃ …, φ`, the sort's condition joined by `∧`
    `lemma L: all-traces "φ"`      `def L : Prop := Tamarin.AllTraces Action transition
                                   Restrictions (fun tr => φ)`
    `lemma L: exists-trace "φ"`    the same with `Tamarin.ExistsTrace`
    `restriction R: "φ"`           `def R (tr : DY.ExecTrace) : Prop := φ`

  A variable is written under its Tamarin name (`esc`; `binderName` adds a suffix where a
  formula binds a name with two sorts). Lemma attributes do not change the statement.

  Also here: the types `Fact` and `Action` (`factTypeText`, `actionTypeText`), DyLean's
  instance for the theory (`bytesInstanceTexts`, `traceInstanceText`), the signature's flags
  (`sigFlagTexts`) and how the readable commands read the theory in scope back from them
  (`nfOfEnv`, `natOfEnv`, `acNamesOfEnv`, `freeACNamesOfEnv`), and `runCode`, which parses and
  elaborates one generated command.
-/
import TamarinDyLean.Semantics.Model
import TamarinDyLean.DSL.SemanticsData
import Tamarin.DSL.GeneratedCommands
import TamarinDyLean.DSL.DyLeanInstances

open Lean Elab Command

namespace Tamarin.Elab

/-! ## Terms and facts -/

/-- Lean text of a resolved term; `var` maps a variable to its Lean expression. -/
partial def termLean (var : TVar → String) : TTerm → String
  | .var v => var v
  | .ident s => s!"(sorry /- unresolved {s} -/)"
  | .pubC s => s!"(Tamarin.pub {s.quote})"
  | .freshC _ => "(sorry /- fresh constant -/)"
  | .app "%1" [] => "Tamarin.natOne"
  | .app "%+" [a, b] => s!"(Tamarin.natPlus {termLean var a} {termLean var b})"
  | .app f args => s!"(Tamarin.app sig {f.quote} {bracketList (args.map (termLean var))})"
  | .tuple ts => s!"(Tamarin.tuple sig {bracketList (ts.map (termLean var))})"
  | .exp _ _ => "(sorry /- exponentiation -/)"
  | .letRef r n => s!"({r}.{n} σ fr)"

def factCtor (kind : String) (f : TFact) (var : TVar → String) : CommandElabM String := do
  let args := f.args.map (termLean var)
  let c := s!"{kind}.{← esc (if kind == "Action" then actName f else f.name)}"
  return if args.isEmpty then c else s!"({c} {" ".intercalate args})"

/-! ## Formulas -/

/-- The Boolean test of a variable's sort, as the name of a Lean function: `$x` is a public name
    (`Tamarin.isPub`; in a theory with natural numbers, `nat`, a public name that is not a
    number: `Tamarin.isPubName`), `~x` is a fresh value, `%x` is a number. None for a message
    variable (no test, or `Tamarin.IsNormal`) and for a timepoint. The one place that says what
    the sorts mean: a rule's `wf` (`ruleCode`), a quantifier's guard (`formLean`) and the
    Boolean checks (`DSL/Checks.lean`) use it. -/
def sortGuard (nat : Bool) : VSort → Option String
  | .pub => some (if nat then "Tamarin.isPubName" else "Tamarin.isPub")
  | .fresh => some "Tamarin.isFresh"
  | .nat => some "Tamarin.isNat"
  | _ => none

/-- Lean binder names for formula variables (suffixing names that occur with two sorts). -/
def binderName (scope : List (TVar × String)) (v : TVar) : CommandElabM String := do
  let base ← esc v.name
  if scope.any (fun p => p.2 == base) then
    esc (v.name ++ "_" ++ v.sort.suffix)
  else return base

/-- The entry that marks, in the initial `scope` of `formLean` and `formBool`, a theory with natural
    numbers (no Tamarin variable is called `%`): there `$x` ranges over the public names that are
    not numbers (`Tamarin.isPubName`), `%x` over the numbers (`Tamarin.isNat`), and `<<` also
    orders the numbers (`Tamarin.StrictSubtermN`; `TamarinDyLean/Semantics/Naturals.lean`). -/
def natMark : TVar × String := (⟨"%", .nat⟩, "")

/-- The initial scope of a formula of a theory with (`nat`) or without natural numbers. -/
def natScope (nat : Bool) : List (TVar × String) := if nat then [natMark] else []

/-- The scope is that of a theory with natural numbers. -/
def natScope? (scope : List (TVar × String)) : Bool := scope.any (·.1 == natMark.1)

/-- In a theory with natural numbers, `nf "%+"` is true (D71: the variables below `%+` are
    numbers, normal forms): the readable commands learn from `nf` that the theory has them. -/
def natOfNf (nf : String → Bool) : Bool := nf "%+"

/-- Whether the enclosing theory's signature flag `n` (`sig_multiset`, `sig_xor`, …) is `true`. -/
def sigFlagOfEnv (n : String) : CommandElabM Bool := do
  let env ← getEnv
  let rec find (ns : Name) (fuel : Nat) : Option ConstantInfo :=
    if env.contains (ns ++ `sig) then env.find? (ns ++ Name.mkSimple n) else
    match ns, fuel with
    | .str p _, k + 1 => find p k
    | _, _ => none
  let some c := find (← getCurrNamespace) 8 | return false
  return c.type.appArg!.isConstOf ``Bool.true

/-- All user-defined AC symbol names of the enclosing theory (`sig_ac`). -/
def allACNamesOfEnv : CommandElabM (List String) := do
  let env ← getEnv
  let rec find (ns : Name) (fuel : Nat) : Option ConstantInfo :=
    if env.contains (ns ++ `sig) then env.find? (ns ++ `sig_ac) else
    match ns, fuel with
    | .str p _, k + 1 => find p k
    | _, _ => none
  let some c := find (← getCurrNamespace) 8 | return []
  let some (_, elems) := c.type.appArg!.consumeMData.listLit? | return []
  return elems.filterMap fun e =>
    match e.consumeMData.getAppFnArgs with
    | (``Tamarin.Semantics.ACSym.mk, #[n, _, _]) =>
      let n := n.consumeMData
      let text := if n.isAppOfArity ``Tamarin.Semantics.FunctionSymbolName.mk 1 then n.appArg!.consumeMData else n
      match text with
      | .lit (.strVal s) => some s
      | _ => none
    | _ => none

/-- `(useAC, acs)` for `<<` in the enclosing theory, matching `TamarinDyLean.subtermOf`. -/
def subtermInfoOfEnv : CommandElabM (Bool × List String) := do
  let ms ← sigFlagOfEnv "sig_multiset"
  let xr ← sigFlagOfEnv "sig_xor"
  let dh ← sigFlagOfEnv "sig_dh"
  let fu ← sigFlagOfEnv "sig_freeUnionGt2"
  let userAC ← allACNamesOfEnv
  let acs := (if ms then ["union"] else []) ++ (if xr then ["xor"] else []) ++
    (if dh then ["mult"] else []) ++ userAC
  let useAC := fu || xr || dh || !userAC.isEmpty
  return (useAC, acs)

/-- `x << y` in a formula: `Tamarin.StrictSubterm` (`Tamarin.StrictSubtermN` with natural
    numbers) when `useAC` is false, and `Tamarin.StrictSubtermAC acs` (`Tamarin.StrictSubtermNAC acs`)
    otherwise; in a Boolean check (`bool`), `Tamarin.strictSubtermB` (`…NB`) with `acs`. -/
def subtermLean (nat bool useAC : Bool) (acs : List String) (a b : String) : String :=
  let acList := bracketList (acs.map String.quote)
  if bool then
    let rel := if nat then "Tamarin.strictSubtermNB" else "Tamarin.strictSubtermB"
    if useAC then s!"{rel} {a} {b} {acList}" else s!"{rel} {a} {b}"
  else
    let rel := if nat then "Tamarin.StrictSubtermN" else "Tamarin.StrictSubterm"
    if useAC then s!"{rel}AC {acList} {a} {b}" else s!"{rel} {a} {b}"

partial def formLean (nf : String → Bool) (scope : List (TVar × String)) : TForm → CommandElabM String
  | .tru => return "_root_.True"   -- `_root_`: a theory may name an item `True` or `False`
  | .fls => return "_root_.False"
  | .action f t => do
    let tv := (scope.lookup ⟨t, .time⟩).getD t
    let var := fun v => (scope.lookup v).getD v.name
    if f.name == "K" then
      let m := termLean var (f.args.headD (.ident "?"))
      return s!"Tamarin.ActionAt tr {tv} (Tamarin.LAction.K {m} : Tamarin.LAction Action)"
    return s!"Tamarin.ActionAt tr {tv} (Tamarin.LAction.user {← factCtor "Action" f var})"
  | .pred f => return s!"(sorry /- predicate {f.name} -/)"
  | .eq a b => do
    let var := fun v => (scope.lookup v).getD v.name
    return s!"{termLean var a} = {termLean var b}"
  | .teq i j => return s!"{(scope.lookup ⟨i, .time⟩).getD i} = {(scope.lookup ⟨j, .time⟩).getD j}"
  | .tless i j => return s!"{(scope.lookup ⟨i, .time⟩).getD i} < {(scope.lookup ⟨j, .time⟩).getD j}"
  | .last i => return s!"Tamarin.IsLast Action tr {(scope.lookup ⟨i, .time⟩).getD i}"
  | .subterm a b => do
    let var := fun v => (scope.lookup v).getD v.name
    let (useAC, acs) ← subtermInfoOfEnv
    return subtermLean (natScope? scope) false useAC acs (termLean var a) (termLean var b)
  | .not φ => return s!"¬ ({← formLean nf scope φ})"
  | .and φ ψ => return s!"({← formLean nf scope φ}) ∧ ({← formLean nf scope ψ})"
  | .or φ ψ => return s!"({← formLean nf scope φ}) ∨ ({← formLean nf scope ψ})"
  | .imp φ ψ => return s!"({← formLean nf scope φ}) → ({← formLean nf scope ψ})"
  | .iff φ ψ => return s!"({← formLean nf scope φ}) ↔ ({← formLean nf scope ψ})"
  | .all vs φ => do
    let (pre, scope') ← bind "∀" " → " vs scope (formNFVars nf φ)
    return pre ++ (← formLean nf scope' φ)
  | .ex vs φ => do
    let (pre, scope') ← bind "∃" " ∧ " vs scope (formNFVars nf φ)
    return pre ++ (← formLean nf scope' φ)
where
  /-- One binder per variable, each followed by its sort guard (`$x`: `isPub`, `~x`:
      `isFresh`), and by `IsNormal` for a message variable below a symbol whose normal form
      does not determine its arguments (`nfvs`, D71: the symbols of `nfOfEnv`), as in the model
      `Tamarin.Semantics.Formula.dsl`. -/
  bind (q conn : String) (vs : List TVar) (scope : List (TVar × String)) (nfvs : List TVar) :
      CommandElabM (String × List (TVar × String)) := do
    let mut pre := ""
    let mut sc := scope
    for v in vs do
      let n ← binderName sc v
      sc := (v, n) :: sc
      match v.sort, sortGuard (natScope? scope) v.sort with
      | .time, _ => pre := pre ++ s!"{q} ({n} : Nat), "
      | _, some g => pre := pre ++ s!"{q} ({n} : DY.Bytes), {g} {n} = true{conn}"
      | _, none =>
        if v.sort == .msg && nfvs.contains v then
          pre := pre ++ s!"{q} ({n} : DY.Bytes), Tamarin.IsNormal sig {n}{conn}"
        else pre := pre ++ s!"{q} ({n} : DY.Bytes), "
    return (pre, sc)


/-! ## The theory in scope (for the readable commands, which are elaborated inside it) -/

/-- The string literals of an expression, in order. -/
partial def strLits : Expr → List String
  | .lit (.strVal s) => [s]
  | .app a b => strLits a ++ strLits b
  | .mdata _ b => strLits b
  | _ => []

/-- The namespace of the theory being elaborated: the innermost enclosing namespace that has a
    `sig`. In a diff-mode theory, a side's rules, restrictions and lemmas are elaborated in the
    side's namespace (`left`, `right`) inside the theory's, where the shared signature is. -/
def thyNamespace : CommandElabM Name := do
  let rec go (ns : Name) (fuel : Nat) : CommandElabM Name := do
    if (← getEnv).contains (ns ++ `sig) then return ns
    match ns, fuel with
    | .str p _, k + 1 => go p k
    | _, _ => getCurrNamespace
  go (← getCurrNamespace) 8

/-- The theory's user-defined AC symbols (`sig_acNames`, in the namespace of the theory being
    elaborated); none outside a theory. -/
def acNamesOfEnv : CommandElabM (List String) := do
  match (← getEnv).find? ((← thyNamespace) ++ Name.mkSimple "sig_acNames") with
  | some c => return strLits c.type.appArg!
  | none => return []

/-! ## Rules -/

/-- The names of a rule's fresh values (`Fr(~x)` gives `R.x fr`), in the order of `fr` (D79). -/
def freshNames (ro : RuleOut) : CommandElabM (List (TVar × String)) := do
  let mut out : List (TVar × String) := []
  for v in ro.fresh do
    unless out.any (·.1 == v) do
      let mut n := v.name
      while reservedRuleName n do n := n ++ "'"
      out := out ++ [(v, ← esc n)]
  return out

/-- A variable of rule `rn` in the rule's Lean text: the fresh value `(R.x fr)` if an `Fr`
    premise binds it (`frNames`, D79), else the field `σ.x` of `R.Vars` (`fields`). -/
def ruleVar (rn : String) (frNames fields : List (TVar × String)) (v : TVar) : String :=
  match frNames.lookup v with
  | some n => s!"({rn}.{n} fr)"
  | none => s!"σ.{(fields.lookup v).getD v.name}"

/-- The theory elaborator sets this option (in the scope of its rules) when the theory's rules
    can be derived from their data (D229): not with an action name used with both
    multiplicities. -/
def rulesFromDataOpt : Name := `tamarin.rulesFromData.active

/-- The data of a rule from which `ruleCode` derives it (D229), if it does: the rule as data and,
    for an explicit variant, the applications in normal form as data. -/
def ruleDerivation? (ro : RuleOut) : CommandElabM (Option (String × Option String)) := do
  unless (← getOptions).getBool rulesFromDataOpt false do return none
  let some rb := ruleSemantics ro | return none
  if ro.normal.isEmpty then return some (rb, none)
  match ro.normal.mapM termSemantics with
  | some ts => return some (rb, some (bracketList ts))
  | none => return none

/-- The Lean text of a rule: its commands (the structure `R.Vars`, the fresh values `R.x fr`,
    the `let` definitions `R.x σ fr` and the record `R`, or, when the rule is derived from its
    data (D229), `R.deep`, `R.vals`, `R.derive`, `R := R.derive ()` with the record as its
    equation, and `R.agrees`), the text of `R.fields`, and the fields of `σ`. -/
def ruleCode (ro : RuleOut) : CommandElabM (List String × String × List (TVar × String)) := do
  let r := ro.rule
  let rn ← esc r.name
  let fields ← ruleFieldsOf ro
  let frNames ← freshNames ro
  let var := ruleVar rn frNames fields
  let nFr := ro.fresh.length
  let frTexts := frNames.map fun (v, n) =>
    s!"/-- The fresh value `{v.sort.pre}{v.name}` of rule `{r.name}` (its `Fr` premise, D79). -/\n" ++
    s!"abbrev {rn}.{n} (fr : Vector DY.Bytes {nFr}) : DY.Bytes := fr[{(indexOf? ro.fresh v).getD 0}]"
  let letTexts ← ro.letDefs.mapM fun (d, b) => do
    return s!"set_option linter.unusedVariables false in\n" ++
      s!"/-- `let {d} = {termMsr b}` of rule `{r.name}` (D79). -/\n" ++
      s!"abbrev {rn}.{d} (σ : {rn}.Vars) (fr : Vector DY.Bytes {nFr}) : DY.Bytes :=\n  {termLean var b}"
  let structText := "structure " ++ rn ++ ".Vars where\n" ++
    String.join (fields.map fun (_, n) => s!"  {n} : DY.Bytes\n")
  let wfs := fields.map fun (v, n) => match sortGuard ro.nat v.sort with
    | some g => s!"{g} σ.{n} = true"
    | none => s!"Tamarin.IsNormal sig σ.{n}"
  -- An explicit variant: its instances are in normal form (design document §14, item 35).
  let wfs := if ro.normal.isEmpty then wfs else wfs ++ ["Tamarin.Semantics.Signature.normalApps sig " ++
    bracketList (ro.normal.map fun t => match t with
      | .app f args => s!"({f.quote}, {bracketList (args.map (termLean var))})"
      | _ => "(\"?\", [])") ++ " = true"]
  let wf := if wfs.isEmpty then "_root_.True" else " ∧ ".intercalate wfs
  -- A variable in two `Fr` premises: two Fresh instances would produce the same fresh
  -- value, which (E3) forbids, so Tamarin never fires the rule (design document §15.6).
  let wf := if ro.fresh.eraseDups.length < ro.fresh.length then
      "_root_.False /- a variable occurs in two `Fr` premises: never fires (E3) -/" else wf
  let (cPrems, cActs, cConcs) := ro.code
  let mut prems : List String := []
  for f in cPrems do
    if f.name == "Fr" then continue
    if f.name == "In" then
      prems := prems ++ [s!"Tamarin.Prem.linear (Tamarin.LFact.In {termLean var (f.args.headD (.ident "?"))})"]
    else
      let c ← factCtor "Fact" f var
      prems := prems ++ [(if f.persistent then "Tamarin.Prem.persistent" else "Tamarin.Prem.linear") ++
        s!" (Tamarin.LFact.user {c})"]
  let acts ← cActs.mapM (fun f => factCtor "Action" f var)
  let concs ← (cConcs.filter (·.name != "Out")).mapM (fun f => factCtor "Fact" f var)
  let outs := (cConcs.filter (·.name == "Out")).map (fun f => termLean var (f.args.headD (.ident "?")))
  let defText :=
    s!"set_option linter.unusedVariables false in\n" ++
    s!"/-- Tamarin rule `{r.name}` (desugared):\n```\n{ro.msr}\n```\n-/\n" ++
    s!"def {rn} : Tamarin.Rule Fact Action where\n" ++
    s!"  name := {r.name.quote}\n" ++
    s!"  Vars := {rn}.Vars\n" ++
    s!"  wf := fun σ => {wf}\n" ++
    s!"  nFresh := {ro.fresh.length}\n" ++
    s!"  prems := fun σ fr => {bracketList prems}\n" ++
    s!"  actions := fun σ fr => {bracketList acts}\n" ++
    s!"  concs := fun σ fr => {bracketList concs}\n" ++
    s!"  outs := fun σ fr => {bracketList outs}\n"
  let fieldsText := s!"/-- The fields of `{rn}.Vars` and the Tamarin variables they hold. -/\n" ++
    s!"def {rn}.fields : List (String × String) := " ++
    bracketList (fields.map fun (v, n) => s!"({n.quote}, {(v.sort.pre ++ v.name).quote})")
  -- D229: the rule derived from its data (`Tamarin.Semantics.Rule.exec`), with the record above as
  -- its equation `R.eq_1`, checked by the kernel (`#tamarin_rule_eqns`, `TamarinDyLean/DSL/RuleEqns.lean`).
  match ← ruleDerivation? ro with
  | some (rb, normal?) =>
    let deepText := s!"/-- The rule as data. -/\ndef {rn}.deep : Tamarin.Semantics.Rule := {rb}"
    let valsText := s!"/-- The values of the variables of `{rn}`, in the order of `{rn}.deep.varsS` (D229). -/\n" ++
      s!"def {rn}.vals (σ : {rn}.Vars) : List DY.Bytes := " ++ bracketList (fields.map fun (_, n) => s!"σ.{n}")
    let normalTexts := match normal? with
      | some nt => [s!"/-- The applications that an instance of `{rn}` has in normal form, as data (D229). -/\n" ++
          s!"def {rn}.normal : List Tamarin.Semantics.TheoryTerm := {nt}"]
      | none => []
    let derivText :=
      s!"/-- Rule `{r.name}`, derived from its data `{rn}.deep` (D229; the argument only lets the elaborator " ++
      s!"unfold it to the rule as written, `#tamarin_rule_eqns`). -/\n" ++
      s!"def {rn}.derive (_ : Unit) : Tamarin.Rule Fact Action :=\n" ++
      s!"  Tamarin.Semantics.Rule.exec sig {rn}.deep {rn}.Vars {rn}.vals Fact.decode? Action.decode?" ++
      (if normal?.isSome then s!" {rn}.normal" else "")
    let defText' :=
      s!"/-- Tamarin rule `{r.name}` (desugared), derived from its data `{rn}.deep` (D229):\n```\n{ro.msr}\n```\n-/\n" ++
      s!"def {rn} : Tamarin.Rule Fact Action := {rn}.derive ()"
    let eqnText :=
      s!"set_option linter.unusedVariables false in\n" ++
      s!"/- The rule as Tamarin writes it: `{rn}.eq_1`, checked by the kernel (D229). -/\n" ++
      s!"#tamarin_rule_eqns {rn} :=\n  \{ name := {r.name.quote},\n" ++
      s!"    Vars := {rn}.Vars,\n" ++
      s!"    wf := fun σ => {wf},\n" ++
      s!"    nFresh := {ro.fresh.length},\n" ++
      s!"    prems := fun σ fr => {bracketList prems},\n" ++
      s!"    actions := fun σ fr => {bracketList acts},\n" ++
      s!"    concs := fun σ fr => {bracketList concs},\n" ++
      s!"    outs := fun σ fr => {bracketList outs} }"
    let agreesText :=
      s!"/- The rule agrees with the model of its data, for all instantiations (D229; the sample test of D34 for all " ++
      s!"`σ`): `{rn}.agrees`, checked by the kernel. -/\n" ++
      s!"#tamarin_kernel_rfl {rn}.agrees : Tamarin.Semantics.Rule.AgreesE Fact.toSemantics Action.toSemantics sig {rn}.deep {rn}.Vars " ++
      s!"{rn}.vals Fact.decode? Action.decode?" ++ (if normal?.isSome then s!" {rn}.normal" else "")
    return ([structText] ++ frTexts ++ letTexts ++ [deepText, valsText] ++ normalTexts ++ [derivText, defText', eqnText, agreesText],
      fieldsText, fields)
  | none =>
  return ([structText] ++ frTexts ++ letTexts ++ [defText], fieldsText, fields)

/-! ## Lemmas and restrictions -/

/-- The theory in scope has natural numbers: its `sig_nat` states `sig.nat = true` (the readable
    commands `tamarin_rule`, `tamarin_lemma` and `tamarin_restriction` are elaborated in it). -/
def natOfEnv : CommandElabM Bool := do
  match (← getEnv).find? ((← thyNamespace) ++ `sig_nat) with
  | some c => return c.type.appArg!.isConstOf ``Bool.true
  | none => return false

/-- The definition of a lemma (its text as generated before D78). -/
def lemmaCode (nf : String → Bool) (l : TLemma) : CommandElabM String := do
  let n ← esc l.name
  let body ← formLean nf (natScope (natOfNf nf)) l.φ
  let shape := match l.traceQuantifier with
    | .allTraces => "Tamarin.AllTraces"
    | .existsTrace => "Tamarin.ExistsTrace"
  let attrs := if l.attrs.isEmpty then "" else s!" [{", ".intercalate l.attrs}]"
  let q := l.traceQuantifier.keyword
  return s!"/-- lemma {l.name}{attrs}: {q} \"{formMsr l.φ}\" -/\n" ++
    s!"def {n} : Prop :=\n  {shape} Action transition Restrictions (fun tr =>\n    {body})"

/-- The definition of a restriction (its text as generated before D78). -/
def restrictionCode (nf : String → Bool) (r : TRestriction) : CommandElabM String := do
  let n ← esc r.name
  let body ← formLean nf (natScope (natOfNf nf)) r.φ
  return s!"/-- restriction {r.name}: \"{formMsr r.φ}\" -/\n" ++
    s!"def {n} (tr : DY.ExecTrace) : Prop :=\n  {body}"


/-- The symbols below which quantified message variables get the guard `IsNormal` (D71), from
    the theory's `sig_multiset`, `sig_dh`, `sig_xor` and `sig_bp`. -/
def nfOfEnv (ref : Syntax) : CommandElabM (String → Bool) := do
  -- In a diff-mode theory, lemmas and restrictions are in the namespace of a side, inside
  -- the theory's namespace: look in the enclosing namespaces too.
  let flag := fun (n : String) => do
    let rec find (ns : Name) (fuel : Nat) : CommandElabM (Option ConstantInfo) := do
      if let some c := (← getEnv).find? (ns ++ Name.mkSimple n) then return some c
      match ns, fuel with
      | .str p _, k + 1 => find p k
      | _, _ => return none
    let some c ← find (← getCurrNamespace) 8
      | throwErrorAt ref m!"`{n}` not found: `tamarin_lemma` and `tamarin_restriction` belong in the namespace of a theory"
    return c.type.appArg!.isConstOf ``Bool.true
  let ms ← flag "sig_multiset"
  let dh ← flag "sig_dh"
  let xr ← flag "sig_xor"
  let nat ← natOfEnv
  let bp ← flag "sig_bp"
  -- The names of the user-defined AC symbols: the string literals of `sig_acNames`.
  let acs ← acNamesOfEnv
  return fun f => (ms && f == "union") || (dh && Tamarin.Semantics.Signature.dhSyms.contains f) || (xr && f == "xor") ||
    (nat && f == "%+") || (dh && bp && Tamarin.Semantics.Signature.bpSyms.contains f) || acs.contains f

/-! ## The fact and action types, the DyLean instance, and the signature's flags -/

/-- One constructor of the generated `Fact` or `Action` type: a fact or action symbol and its
    arity, each argument a message (`DY.Bytes`). -/
def ctorLine (p : String × Nat) : CommandElabM String := do
  let n ← esc p.1
  if p.2 == 0 then return s!"  | {n}\n"
  let args := " ".intercalate ((List.range p.2).map (fun i => s!"(x{i+1} : DY.Bytes)"))
  return s!"  | {n} {args}\n"

/-- The type `Fact` of the theory's facts (name and arity; `Fr`, `In` and `Out` are
    `Tamarin.LFact`'s own constructors). -/
def factTypeText (facts : List (String × Nat)) : CommandElabM String := do
  return s!"/-- The theory's facts (`Fr`, `In` and `Out` are built in). -/\ninductive Fact where\n" ++
    String.join (← facts.mapM ctorLine) ++ "  deriving DecidableEq"

/-- The type `Action` of the theory's action facts (name and arity, `!F` apart from `F`; `K` is
    `Tamarin.LAction`'s own constructor). -/
def actionTypeText (actions : List (String × Nat)) : CommandElabM String := do
  return s!"/-- The theory's action facts (`K` is built in). -/\ninductive Action where\n" ++
    String.join (← actions.mapM ctorLine) ++ "  deriving DecidableEq"

def traceInstanceText : String := traceInstanceTextFor "Fact" "Action"

/-- The theorems `sig_multiset`, `sig_dh`, `sig_xor`, `sig_nat`, `sig_bp`, `sig_ac` and
    `sig_acNames`: the signature's flags, for the `simp` of the model tests and for the readable
    commands, which read them back (`nfOfEnv`, `natOfEnv`, `acNamesOfEnv`, `freeACNamesOfEnv`;
    D71). `acText` is `acSymsText` of the AC symbols. -/
def sigFlagTexts (hasMs hasDh hasXor natThy hasBp hasFreeUnionGt2 : Bool) (acText : String) (acNames : List String) :
    List String :=
  let sigFlagsText := "/-- The signature's multiset and Diffie-Hellman flags (for the model's normal-form " ++
    "guards, D71). -/\n" ++ s!"theorem sig_multiset : sig.multiset = {hasMs} := rfl"
  let sigDhText := s!"theorem sig_dh : sig.dh = {hasDh} := rfl"
  let sigXorText := s!"theorem sig_xor : sig.xor = {hasXor} := rfl"
  let sigBpText := s!"theorem sig_bp : sig.bp = {hasBp} := rfl"
  let sigFreeUnionText := s!"theorem sig_freeUnionGt2 : TamarinDyLean.hasFreeUnionGt2 sig = {hasFreeUnionGt2} := rfl"
  let sigAcText := s!"/-- The user-defined AC symbols (`Tamarin.Semantics.ACSym`). -/\n@[simp] theorem sig_ac : sig.ac = {acText} := rfl"
  let sigAcNamesText := s!"theorem sig_acNames : sig.ac.map Tamarin.Semantics.ACSym.name = {bracketList (acNames.map String.quote)} := rfl"
  let sigNatText := "/-- Whether the theory has natural numbers (the readable commands read it). -/\n" ++
    s!"theorem sig_nat : sig.nat = {natThy} := rfl"
  [sigFlagsText, sigDhText, sigXorText, sigNatText, sigBpText, sigFreeUnionText, sigAcText, sigAcNamesText]

end Tamarin.Elab
