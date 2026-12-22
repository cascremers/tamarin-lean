/-
  The model of a theory given as data (design document §15.4): rules, formulas and lemmas of
  a `Semantics.Theory` (`Tamarin/Semantics/FormulaSyntax.lean`) in the trace model of `Semantics/Model.lean`.

  The `theory` command generates a theory's own types and statements; this file defines the
  same meaning once, as a function of the theory as data. Facts and actions are `DFact` (a
  name, a multiplicity and the values of the arguments) instead of a generated inductive type
  per theory, and a rule's instantiation is a valuation `Var → Bytes` instead of a record.
  The proof that the model agrees with the Tamarin book (`Correspondence/`) and the replay's
  evaluator of formulas (`Replay/Eval.lean`) are about this model.

  What the file defines, in reading order.
  1. `DFact`; `appN`, `Term.ev`, `Term.evs`: the value of a term under a valuation of its
     variables (a constant `'c'` evaluates to `pub c`; an application is built with the normalising constructor `app`; in
     a theory with natural numbers, `%1` is the number one and `%+` the addition of numbers).
  2. `Rule.model`, with `isPubOf`, `Rule.frVars`, `Rule.allVarsS`, `Rule.varsS`, `Rule.env`,
     `Rule.wf`, `Rule.factE`, `Rule.premE`: a rule of the data as a `Tamarin.Rule`. `Fr`
     premises are the rule's fresh values, `In(m)` is the library's fact `In`, `Out(m)` an
     output; the precondition asks for the sorts of the variables' values (D11). In a theory
     with natural numbers the values of `%x` are the numbers, and those of `$x` the literals
     that do not encode numbers (`Semantics/Naturals.lean`).
  3. `Formula.dsl`, with `updEnv`, `updTime`, `nfSym`, `Term.nfVars`, `Formula.nfVars`,
     `freeACNames`, `subtermOf`: the proposition that a trace formula states. Message variables
     range over `Bytes`, with a guard for the sorts `$x`, `~x` and `%x`, and for a message
     variable below a symbol that `app` normalises itself (D71); timepoints range over trace
     indices; `s << t` is Tamarin's subterm relation on the values.
  4. `Theory.transition`, `Theory.formula`, `Theory.restrictionsHold` and `DSL.Holds`: a lemma
     of the theory, as `AllTraces` or `ExistsTrace` (design document §5.1).
  Unlike a generated `Action` type, where `!A` is a constructor of its own (`«!A»`; design
  document §14, item 10), the model's actions do not record a `!`; a theory with an action name
  of both multiplicities therefore has no data (D243).

  The functions of items 1 and 2 are also the ones with which `Rule.exec`
  (`Semantics/RuleOfData.lean`) computes a generated rule: the model and the generated rules
  have one evaluator of terms and facts. Their recursion is structural, so that Lean's kernel
  can evaluate them on a theory's data. Lemmas about them are in `Correspondence/ModelLemmas.lean`.

  Where the evidence is that a generated theory means what this model says (the test of
  decision D34 has become proofs).
  * Rules: a generated rule is derived from its data by `Rule.exec`
    (`Semantics/RuleOfData.lean`, D229), and `R.agrees` states, for all instantiations, that
    its premises, actions and conclusions are those of `Rule.model`; Lean's kernel checks it
    for each rule.
  * Formulas: for each restriction and lemma `L` that can be written as data, the `theory`
    command proves `L.deep_iff`: on every trace, the generated formula (of a lemma: its body)
    is equivalent to `Formula.dsl` of the data, with the actions read through the theory's
    `Action.ofSemantics?` (`actAtVia`, `DSL/DataLink.lean`).
  * `semantics_iff_dsl` (`Correspondence/Main.lean`): for a theory and a lemma of the semantics fragment,
    `DSL.Holds` is equivalent to the lemma in the semantics of the Tamarin book.
-/
import Tamarin.Semantics.FormulaSyntax
import TamarinDyLean.Semantics.Model
import TamarinDyLean.Semantics.Naturals

namespace TamarinDyLean
open Tamarin Tamarin.Semantics

open DY

section Model

variable [Bytes.Def] [Bytes.Has AppF]
variable [Bytes.Has Literal.BytesPart.Functor] [Bytes.Has Random.BytesPart.Functor]

/-- Facts and actions in the model: a name, a multiplicity (`persistent`: written `!F`) and
    the values of the arguments. -/
abbrev DFact := Fact Bytes

/-! ### The value of a term

  By structural recursion over terms and their argument lists, so that Lean's kernel can
  evaluate it on a theory's data (the `theory` command relies on that: `R.eq_1`, `R.agrees`).
  The variables of a term are the book's `Term.vars` and `Term.varsList`
  (`Tamarin/Semantics/Terms.lean`), which recurse in the same way. -/

/-- The value of the application `f(args)` in a rule or a formula. In a theory with the
    built-in `natural-numbers` (`sig.nat`), `%1` is the number
    one, and `a %+ b` is the sum of `a` and `b`: the numbers are atoms of the model,
    and `%+` is computed on them (`Semantics/Naturals.lean`). Every other application is built
    with the normalising constructor `app`.

    The definition is a case distinction on Boolean tests, the test for the built-in first, and
    not an `if`: Lean's kernel then reduces `appN sig f args` to `app sig f args` (or to the
    number) before it compares it with the term that the `theory` command writes (`R.eq_1`). With
    an `if` it unfolds `app` on the other side first, and the check of a rule with deeply nested
    applications does not end in time. -/
def appN (sig : Signature) (f : String) (args : List Bytes) : Bytes :=
  match sig.nat, f == BuiltinConstant.natOne.text, f == BuiltinConstant.natPlus.text, args with
  | true, true, _, [] => natOne
  | true, _, true, [a, b] => natPlus a b
  | _, _, _, _ => Tamarin.app sig f args

open Tamarin.Semantics.Term in
mutual
/-- The value of a term under the valuation `env` of its variables, as the `theory` command
    writes it in a generated rule or formula: a variable has its value in `env`, a constant
    `'c'` evaluates to `pub c`, an application is built with the normalising constructor
    `app`, and with natural numbers `%1` and `%+` are the number one and the addition of
    numbers (`appN`). -/
def _root_.Tamarin.Semantics.Term.ev (sig : Signature) (env : Var → Bytes) : TheoryTerm → Bytes
  | .var x => env x
  | .pub s => Tamarin.pub s
  | .app f args => appN sig f (Tamarin.Semantics.Term.evs sig env args)
/-- The values of a list of terms. -/
def _root_.Tamarin.Semantics.Term.evs (sig : Signature) (env : Var → Bytes) : List TheoryTerm → List Bytes
  | [] => []
  | t :: ts => Tamarin.Semantics.Term.ev sig env t :: Tamarin.Semantics.Term.evs sig env ts
end

/-- A placeholder value, for the argument of a malformed special fact. -/
def dflt : Bytes := Tamarin.pub ""

/-- `b` is a value of a public variable `$x`: a DyLean literal. When the theory uses
    `natural-numbers`, the literals reserved for `%x` are excluded (`isPubName`). -/
def isPubOf (sig : Signature) (b : Bytes) : Bool :=
  match sig.nat with
  | true => isPubName b
  | false => isPub b

section
open Tamarin.Semantics.Rule

/-- The variables of the `Fr` premises, in order: the rule's fresh values. -/
def _root_.Tamarin.Semantics.Rule.frVars (ru : Rule) : List Var :=
  ru.premises.filterMap fun f =>
    if f.name = "Fr" then (match f.args with | [.var v] => some v | _ => none) else none

/-- The variables of a rule's facts, without duplicates, in order of first occurrence in the
    premises, then the conclusions, then the actions. -/
def _root_.Tamarin.Semantics.Rule.allVarsS (ru : Rule) : List Var :=
  ((ru.premises ++ ru.conclusions ++ ru.actions).flatMap fun f => Term.varsList f.args).eraseDups

/-- The variables that the instantiation `σ` gives values: all except those of the `Fr`
    premises, which are the fresh values. The fields of a generated rule's record `R.Vars`
    are these variables, in this order. -/
def _root_.Tamarin.Semantics.Rule.varsS (ru : Rule) : List Var := ru.allVarsS.filter (fun v => !ru.frVars.contains v)

/-- The value of each variable: the `i`-th fresh value for the variable of the `i`-th `Fr`
    premise, otherwise its value in `σ`. -/
def _root_.Tamarin.Semantics.Rule.env (ru : Rule) (σ : Var → Bytes) (fr : Vector Bytes ru.frVars.length) : Var → Bytes :=
  fun v => match ru.frVars.idxOf? v with
    | some i => if h : i < ru.frVars.length then fr[i] else dflt
    | none => σ v

/-- The precondition of a rule instance: the value of each variable has the variable's sort
    (a public constant for `$x`, a fresh value for `~x`, a number for `%x`) or is a message of the
    theory (`IsNormal`, for a message variable; decision D11); and `False` if a variable
    occurs in two `Fr` premises, which no instance satisfies in Tamarin either (two `Fresh`
    instances never generate the same fresh value). -/
def _root_.Tamarin.Semantics.Rule.wf (sig : Signature) (ru : Rule) (σ : Var → Bytes) : Prop :=
  ru.frVars.Nodup ∧
  ∀ v ∈ ru.varsS, match v.sort with
    | .pub => isPubOf sig (σ v) = true
    | .fresh => isFresh (σ v) = true
    | .nat => isNat (σ v) = true
    | .msg => IsNormal sig (σ v)

/-- A fact of a rule as a fact of the model: its name, its multiplicity and the values of
    its arguments. -/
def _root_.Tamarin.Semantics.Rule.factE (sig : Signature) (env : Var → Bytes) (f : Fact TheoryTerm) : DFact :=
  { name := f.name, persistent := f.persistent, args := Term.evs sig env f.args }

/-- A premise: `In(m)` is the library's `In` fact; any other fact is persistent if it is
    written `!F`, and linear otherwise. `Fr` premises are not premises of the step: they are
    its fresh values. -/
def _root_.Tamarin.Semantics.Rule.premE (sig : Signature) (env : Var → Bytes) (f : Fact TheoryTerm) : Prem DFact :=
  if f.name = "In" then .linear (.In (Term.ev sig env (f.args.headD (.pub ""))))
  else if f.persistent then .persistent (.user (factE sig env f))
  else .linear (.user (factE sig env f))

/-- **The model of a rule**: the rule of the data as a `Tamarin.Rule`, the same rule that the
    `theory` command generates for it (`Rule.exec`, with the theory's own types; `R.agrees`).
    Premises are the rule's premises without `Fr`; actions are logged without `!`;
    conclusions are the rule's conclusions without `Out`, whose messages are the outputs. -/
def _root_.Tamarin.Semantics.Rule.model (sig : Signature) (ru : Rule) : Tamarin.Rule DFact DFact where
  name := ru.name
  Vars := Var → Bytes
  wf := ru.wf sig
  nFresh := ru.frVars.length
  prems := fun σ fr =>
    (ru.premises.filter (fun f => f.name ≠ "Fr")).map (premE sig (ru.env σ fr))
  actions := fun σ fr =>
    ru.actions.map (factE sig (ru.env σ fr))
  concs := fun σ fr =>
    (ru.conclusions.filter (fun f => f.name ≠ "Out")).map (factE sig (ru.env σ fr))
  outs := fun σ fr =>
    (ru.conclusions.filter (fun f => f.name = "Out")).map fun f =>
      Term.ev sig (ru.env σ fr) (f.args.headD (.pub ""))

end

end Model

section Formulas

variable [Bytes.Def] [Bytes.Has AppF]
variable [Bytes.Has Literal.BytesPart.Functor] [Bytes.Has Random.BytesPart.Functor]

/-- `env[x ↦ b]`. -/
def updEnv (env : Var → Bytes) (x : Var) (b : Bytes) : Var → Bytes :=
  fun y => if y = x then b else env y

/-- `τ[i ↦ n]`. -/
def updTime (τ : TimepointVar → Nat) (i : TimepointVar) (n : Nat) : TimepointVar → Nat :=
  fun j => if j = i then n else τ j

/-- The symbols whose normal forms do not determine their arguments: the multiset union,
    with Diffie-Hellman its symbols (decision D71), exclusive or, with bilinear pairing `pmult` and
    `em`, user-defined AC symbols (the same rule), and with natural numbers the addition `%+`.
    A guard binds a variable below them only through a normal form that flattens or
    cancels: `mkUnion` drops junk such as `node "union" []`. -/
def nfSym (sig : Signature) (f : String) : Bool :=
  (sig.multiset && f == "union") || (sig.dh && Signature.dhSyms.contains f) || (sig.xor && f == "xor") ||
    (sig.dh && sig.bp && Signature.bpSyms.contains f) || sig.ac.any (·.name == f) ||
    (sig.nat && f == BuiltinConstant.natPlus.text)

open Tamarin.Semantics.Term in
/-- The variables that occur below an `nfSym` in a term. -/
def _root_.Tamarin.Semantics.Term.nfVars (sig : Signature) : TheoryTerm → List Var
  | .var _ => []
  | .pub _ => []
  | .app f args => if nfSym sig f then Term.varsList args else args.flatMap (fun a => a.nfVars sig)

open Tamarin.Semantics.Formula in
/-- The variables that occur below an `nfSym` in a formula, by recursion. -/
def _root_.Tamarin.Semantics.Formula.nfVarsRec (sig : Signature) : Formula → List Var
  | .action fa _ => fa.args.flatMap (fun a => a.nfVars sig)
  | .eq s t | .subterm s t => s.nfVars sig ++ t.nfVars sig
  | .tless .. | .teq .. | .true | .false => []
  | .not g => g.nfVarsRec sig
  | .and g h | .or g h | .imp g h | .iff g h => g.nfVarsRec sig ++ h.nfVarsRec sig
  | .all _ g | .ex _ g => g.nfVarsRec sig

open Tamarin.Semantics.Formula in
/-- The variables that occur below an `nfSym` in a formula (D71): quantifiers over them range
    over normal forms (`IsNormal`), as Tamarin's range over terms modulo the equations. Without
    multisets, Diffie-Hellman (which bilinear pairing includes), exclusive or, user-defined
    AC symbols and natural numbers there are none, and the test comes first: unfolding
    `Formula.dsl` of a large formula (as elaborating a replayed trace's proof does) then does
    not traverse it. -/
def _root_.Tamarin.Semantics.Formula.nfVars (sig : Signature) (g : Formula) : List Var :=
  if sig.multiset || sig.dh || sig.xor || !sig.ac.isEmpty || sig.nat then g.nfVarsRec sig else []

/-- The theory declares a user function symbol `union` of more than two arguments without
    `builtins: multiset` (so `StrictSubterm`'s hardcoded `union` rule would not apply to it). -/
def hasFreeUnionGt2 (sig : Signature) : Bool :=
  !sig.multiset && sig.funs.any (fun g => g.name == "union" && 2 < g.arity)

/-- The AC symbols whose sub-sums are strict subterms in `<<`: `+` (`union`) with `multiset`,
    `XOR` (`xor`) with `xor`, `*` (`mult`) with `diffie-hellman`, and all user-defined AC symbols. -/
def subtermACNames (sig : Signature) : List String :=
  (if sig.multiset then ["union"] else []) ++
  (if sig.xor then ["xor"] else []) ++
  (if sig.dh then ["mult"] else []) ++
  sig.ac.map (·.name)

/-- `a << b` on values, in a theory with the signature `sig`: Tamarin's strict subterm relation
    on normal forms. For signatures with no `xor`, `diffie-hellman`, user-defined AC symbols, or
    free `union` of arity > 2, this is `StrictSubterm` (or `StrictSubtermN` with numbers); otherwise
    it is `StrictSubtermAC` (or `StrictSubtermNAC`) with `subtermACNames sig`. -/
def subtermOf (sig : Signature) (a b : Bytes) : Prop :=
  if hasFreeUnionGt2 sig || sig.xor || sig.dh || !sig.ac.isEmpty then
    if sig.nat then StrictSubtermNAC (subtermACNames sig) a b else StrictSubtermAC (subtermACNames sig) a b
  else
    if sig.nat then StrictSubtermN a b else StrictSubterm a b

open Tamarin.Semantics.Formula in
/-- **The proposition that a trace formula states**, as the `theory` command writes it for a
    generated lemma or restriction (`L.deep_iff`). `actAt i a` reads the action `a` at trace
    index `i`: in the model, `ActionAt tr i a`. `ρ` gives the values of the message variables
    and `τ` those of the timepoints. Message variables range over `Bytes`, with a guard right
    after the binder (`→` after `∀`, `∧` after `∃`) for the sorts `pub`, `fresh` and `nat`, and
    `IsNormal` for a message variable that occurs below a symbol that `app` normalises itself
    (`nfSym`: the multiset union, a Diffie-Hellman symbol, exclusive or, `pmult` and `em` of
    bilinear pairing, a user-defined AC symbol; `Formula.nfVars`, D71); timepoints range over
    trace indices. An action `K(m)` is the library's `K`; other actions are written without
    `!`. Equality of terms is equality of their values: Tamarin's equality modulo the
    equations. An atom `s << t` is the subterm relation on the values (`subtermOf`). -/
def _root_.Tamarin.Semantics.Formula.dsl (sig : Signature) (actAt : Nat → LAction DFact → Prop) :
    (Var → Bytes) → (TimepointVar → Nat) → Formula → Prop
  | ρ, τ, .action fa i =>
    if fa.name = "K" then actAt (τ i) (.K (Term.ev sig ρ (fa.args.headD (.pub ""))))
    else actAt (τ i) (.user { name := fa.name, persistent := fa.persistent,
                              args := fa.args.map (Term.ev sig ρ) })
  | _, τ, .tless i j => τ i < τ j
  | _, τ, .teq i j => τ i = τ j
  | ρ, _, .eq s t => Term.ev sig ρ s = Term.ev sig ρ t
  | ρ, _, .subterm s t => subtermOf sig (Term.ev sig ρ s) (Term.ev sig ρ t)
  | _, _, .true => True
  | _, _, .false => False
  | ρ, τ, .not g => ¬ g.dsl sig actAt ρ τ
  | ρ, τ, .and g h => g.dsl sig actAt ρ τ ∧ h.dsl sig actAt ρ τ
  | ρ, τ, .or g h => g.dsl sig actAt ρ τ ∨ h.dsl sig actAt ρ τ
  | ρ, τ, .imp g h => g.dsl sig actAt ρ τ → h.dsl sig actAt ρ τ
  | ρ, τ, .iff g h => (g.dsl sig actAt ρ τ ↔ h.dsl sig actAt ρ τ)
  | ρ, τ, .all (.msg x) g =>
    match x.sort with
    | .pub => ∀ b : Bytes, isPubOf sig b = true → g.dsl sig actAt (updEnv ρ x b) τ
    | .fresh => ∀ b : Bytes, isFresh b = true → g.dsl sig actAt (updEnv ρ x b) τ
    | .nat => ∀ b : Bytes, isNat b = true → g.dsl sig actAt (updEnv ρ x b) τ
    | .msg => if x ∈ g.nfVars sig then ∀ b : Bytes, IsNormal sig b → g.dsl sig actAt (updEnv ρ x b) τ
        else ∀ b : Bytes, g.dsl sig actAt (updEnv ρ x b) τ
  | ρ, τ, .all (.time i) g => ∀ n : Nat, g.dsl sig actAt ρ (updTime τ i n)
  | ρ, τ, .ex (.msg x) g =>
    match x.sort with
    | .pub => ∃ b : Bytes, isPubOf sig b = true ∧ g.dsl sig actAt (updEnv ρ x b) τ
    | .fresh => ∃ b : Bytes, isFresh b = true ∧ g.dsl sig actAt (updEnv ρ x b) τ
    | .nat => ∃ b : Bytes, isNat b = true ∧ g.dsl sig actAt (updEnv ρ x b) τ
    | .msg => if x ∈ g.nfVars sig then ∃ b : Bytes, IsNormal sig b ∧ g.dsl sig actAt (updEnv ρ x b) τ
        else ∃ b : Bytes, g.dsl sig actAt (updEnv ρ x b) τ
  | ρ, τ, .ex (.time i) g => ∃ n : Nat, g.dsl sig actAt ρ (updTime τ i n)

end Formulas

section Holds

variable [Bytes.Def] [Bytes.Has AppF]
variable [Bytes.Has Literal.BytesPart.Functor] [Bytes.Has Random.BytesPart.Functor]
variable [ExecTrace.Def]
variable [ExecTrace.Has Network.TracePart.Exec] [ExecTrace.Has Random.TracePart.Exec]
variable [ExecTrace.Has (PersistentGlobalState.State.TracePart.Exec (LFact DFact))]
variable [ExecTrace.Has (ProtocolEvent.TracePart.Exec (RuleInstance DFact))]
variable [Trace.BaseAttackerKnows.Def] [Bytes.AttackerKnows.Def]

open Tamarin.Semantics.Theory in
/-- The theory's transition system: attacker randomness, `isend`, and the rules. -/
def _root_.Tamarin.Semantics.Theory.transition (T : Theory) : TransitionSystem :=
  theoryTransition (T.rules.map (Rule.model T.sig))

open Tamarin.Semantics.Theory in
/-- A closed formula on a trace (the environment of a closed formula plays no role). -/
def _root_.Tamarin.Semantics.Theory.formula (T : Theory) (φ : Formula) (tr : ExecTrace) : Prop :=
  φ.dsl T.sig (fun i a => ActionAt tr i a) (fun _ => dflt) (fun _ => 0)

open Tamarin.Semantics.Theory in
/-- The restrictions hold on the trace (a generated theory's `Restrictions`). -/
def _root_.Tamarin.Semantics.Theory.restrictionsHold (T : Theory) (tr : ExecTrace) : Prop :=
  ∀ ρ ∈ T.restrictions, T.formula ρ tr

/-- The DSL's statement of a lemma (design document §5.1): `AllTraces` or
    `ExistsTrace` for the theory's transition system, restrictions and formula. -/
def DSL.Holds (T : Theory) (L : Lemma) : Prop :=
  match L.traceQuantifier with
  | .existsTrace => ExistsTrace DFact T.transition T.restrictionsHold (T.formula L.formula)
  | .allTraces => AllTraces DFact T.transition T.restrictionsHold (T.formula L.formula)

end Holds

end TamarinDyLean
