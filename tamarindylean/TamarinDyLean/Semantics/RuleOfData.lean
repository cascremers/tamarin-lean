/-
  The rule that a rule as data defines (decisions D229, D240): what a rule of a translated
  theory means.

  The `theory` command writes each rule `R` of a theory as data (`R.deep : Tamarin.Semantics.Rule`,
  `Tamarin/Semantics/FactsAndRules.lean`) and defines the rule itself from the data:

    def R.derive (_ : Unit) : Tamarin.Rule Fact Action :=
      Tamarin.Semantics.Rule.exec sig R.deep R.Vars R.vals Fact.decode? Action.decode?
    def R : Tamarin.Rule Fact Action := R.derive ()

  `Rule.exec` computes the fields of `Tamarin.Rule` (`Semantics/Model.lean`) from the data:
  * the `Fr(~x)` premises are the rule's fresh values, in order (`Rule.frVars`), and are not
    premises of the step;
  * a premise `In(m)` is the library's fact `In`, another premise is linear or persistent as
    it is written (`!F`), with the values of its arguments (`Rule.premE`, `Rule.factE`);
  * actions and conclusions likewise; a conclusion `Out(m)` is an output, not a stored fact;
  * the value of a term (`Term.ev`): a variable's value comes from the instantiation, or is
    the `i`-th fresh value for the variable of the `i`-th `Fr` premise (`Rule.envE`); a
    constant `'c'` evaluates to `pub c`; an application is built with the normalising
    constructor `app` (`Semantics/Term.lean`), and in a theory with natural numbers `%1` and
    `%+` are the number one and the addition of numbers (`appN`);
  * the precondition `wf`: the value of each variable has the variable's sort (`sortOK`: a
    public constant for `$x`, a fresh value for `~x`, a number for `%x`, a message of the theory for `x`);
    for an explicit variant, also the normal forms of `Semantics/Variants.lean`.
  Two things are the theory's own:
  * `R.Vars`, a record with one field per variable of the rule (in the order of `Rule.varsS`),
    whose values `R.vals σ` lists in that order;
  * the decoders `Fact.decode?` and `Action.decode?`, which read a fact or an action as data
    (`DFact`: a name, a multiplicity and a list of values) as a constructor of the theory's
    `Fact` or `Action` type, by its name, its multiplicity (facts) and its number of arguments.
  (Not in a theory with an action name used both with and without `!`, which has no rules as
  data, nor with `set_option tamarin.deriveRules false`: there each rule is the record as
  written.)

  What the file defines, in reading order: `conjL`, `sortOK` (the precondition); `Rule.valuation`,
  `Rule.envE` (the values of a rule's variables); `Rule.decPrem` (a premise, decoded);
  `Rule.exec`; and the statement `Rule.AgreesE`, with `Rule.premsE`, `Rule.actsE`, `Rule.concsE`,
  `LFact.map`, `Prem.map`. The variables and values of terms, facts and premises
  (`Term.vars`, `Term.ev`, `Rule.varsS`, `Rule.factE`, `Rule.premE`) are those of the model of
  the data (`Semantics/ModelOfData.lean`): there is one evaluator for both. All recursion in
  them is structural, so that Lean's kernel can evaluate `Rule.exec` on the data.

  Where the evidence is that `R` is the rule of the theory.
  * `R.eq_1`: for each rule, the `theory` command states the rule as Tamarin writes it (the
    record shown by `tamarin_rule`, design decision D78) as the equation of `R`, and Lean's
    kernel checks it, for all instantiations. Proofs unfold `R` to that form.
  * `R.agrees : Rule.AgreesE …`, also checked by the kernel: written back as data, the rule's
    premises, actions and conclusions are those of the model of the data (`Rule.model`,
    `Semantics/ModelOfData.lean`), which the proof that the model agrees with the Tamarin book is
    about. `Correspondence/ExecLink.lean` and `Correspondence/ExecCorr.lean` prove from it that `R` and
    the model's rule correspond, which gives `L.semantics_iff` for the theories of the semantics fragment
    (`SemanticsIff.lean`).
-/
import TamarinDyLean.Semantics.ModelOfData
import TamarinDyLean.Semantics.Variants

set_option linter.unusedSectionVars false

namespace TamarinDyLean
open Tamarin Tamarin.Semantics

open DY

/-! ## The rule, from its data -/

/-- A conjunction, written as Lean writes `p₁ ∧ p₂ ∧ … ∧ pₙ` (`True` for none). -/
def conjL : List Prop → Prop
  | [] => True
  | [p] => p
  | p :: ps => p ∧ conjL ps

section Exec

variable [Bytes.Def] [Bytes.Has AppF]
variable [Bytes.Has Literal.BytesPart.Functor] [Bytes.Has Random.BytesPart.Functor]

/-- The precondition of a variable's value by its sort (`Rule.wf`): a public constant, a fresh
    value, a number, or a normal form. -/
def sortOK (sig : Signature) : MSort → Bytes → Prop
  | .pub, b => isPubOf sig b = true
  | .fresh, b => isFresh b = true
  | .nat, b => isNat b = true
  | .msg, b => IsNormal sig b

section
open Tamarin.Semantics.Rule

/-- The valuation of the rule's variables for their listed values `vs` (`varsS`, in order):
    the instantiation of the model's rule (`Rule.model`'s `σ`) that the generated rule's
    `σ : R.Vars` stands for, with `vs = R.vals σ`. -/
def _root_.Tamarin.Semantics.Rule.valuation (ru : Rule) (vs : List Bytes) (v : Var) : Bytes :=
  ((ru.varsS.zip vs).lookup v).getD dflt

/-- The value of each variable: the `i`-th fresh value for the `i`-th `Fr` premise, otherwise
    the value listed for it (`Rule.env` of the model at `valuation`). -/
def _root_.Tamarin.Semantics.Rule.envE (ru : Rule) (vs : List Bytes) (fr : Vector Bytes ru.frVars.length) (v : Var) : Bytes :=
  match ru.frVars.idxOf? v with
  | some i => if h : i < ru.frVars.length then fr[i] else dflt
  | none => ru.valuation vs v

/-- A premise of the model, read with the theory's decoder of facts `dF` (`none` if the
    decoder does not read the fact; `In(m)` needs no decoder). -/
def _root_.Tamarin.Semantics.Rule.decPrem {F : Type} (dF : DFact → Option F) : Prem DFact → Option (Prem F)
  | .linear (.In m) => some (.linear (.In m))
  | .persistent (.In m) => some (.persistent (.In m))
  | .linear (.user f) => (dF f).map fun a => .linear (.user a)
  | .persistent (.user f) => (dF f).map fun a => .persistent (.user a)

/-- **The executable rule of a rule as data.** `V` is the record of the rule's variables and
    `vals σ` their values in the order of `varsS`; `dF` and `dA` read the model's facts and
    actions as the theory's; `normal` lists the applications that an instance of an explicit
    variant must have in normal form (design document §14, item 35). The precondition is that of
    the model (`Rule.wf`), as a conjunction over the variables in order, followed by the normal
    forms; premises, actions, conclusions and outputs are the model's (`Rule.model`), decoded. -/
def _root_.Tamarin.Semantics.Rule.exec {F A : Type} (sig : Signature) (ru : Rule) (V : Type) (vals : V → List Bytes)
    (dF : DFact → Option F) (dA : DFact → Option A) (normal : List TheoryTerm := []) :
    Tamarin.Rule F A where
  name := ru.name
  Vars := V
  wf := fun σ => conjL
    (if ru.frVars.Nodup then
      (ru.varsS.zip (vals σ)).map (fun p => sortOK sig p.1.sort p.2) ++
        (if normal.isEmpty then []
         else [Signature.normalApps sig (normal.map fun t => match t with
           | .app f args => (f, Term.evs sig (ru.valuation (vals σ)) args)
           | _ => ("?", [])) = true])
     else [False])
  nFresh := ru.frVars.length
  prems := fun σ fr =>
    (ru.premises.filter (fun f => f.name ≠ "Fr")).filterMap fun f =>
      decPrem dF (premE sig (ru.envE (vals σ) fr) f)
  actions := fun σ fr =>
    ru.actions.filterMap fun a => dA (factE sig (ru.envE (vals σ) fr) a)
  concs := fun σ fr =>
    (ru.conclusions.filter (fun f => f.name ≠ "Out")).filterMap fun f =>
      dF (factE sig (ru.envE (vals σ) fr) f)
  outs := fun σ fr =>
    (ru.conclusions.filter (fun f => f.name = "Out")).map fun f =>
      Term.ev sig (ru.envE (vals σ) fr) (f.args.headD (.pub ""))

/-- A stored fact with its own facts mapped by `g` (`In(m)` stays): a fact of the theory
    written as a fact of the model, with `g` the theory's `Fact.toSemantics`. -/
def _root_.Tamarin.LFact.map {F G : Type} (g : F → G) : LFact F → LFact G
  | .In m => .In m
  | .user f => .user (g f)

/-- A premise with its fact mapped by `g` (`LFact.map`); linear stays linear. -/
def _root_.Tamarin.Prem.map {F G : Type} (g : F → G) : Prem F → Prem G
  | .linear f => .linear (f.map g)
  | .persistent f => .persistent (f.map g)

/-- The premises of the model's rule under the valuation `env` (`Rule.model`'s `prems`). -/
def _root_.Tamarin.Semantics.Rule.premsE (sig : Signature) (ru : Rule) (env : Var → Bytes) : List (Prem DFact) :=
  (ru.premises.filter (fun f => f.name ≠ "Fr")).map (premE sig env)

/-- The actions of the model's rule under the valuation `env` (`Rule.model`'s `actions`). -/
def _root_.Tamarin.Semantics.Rule.actsE (sig : Signature) (ru : Rule) (env : Var → Bytes) : List DFact :=
  ru.actions.map (factE sig env)

/-- The conclusions of the model's rule under the valuation `env` (`Rule.model`'s `concs`). -/
def _root_.Tamarin.Semantics.Rule.concsE (sig : Signature) (ru : Rule) (env : Var → Bytes) : List DFact :=
  (ru.conclusions.filter (fun f => f.name ≠ "Out")).map (factE sig env)

/-- **The derived rule agrees with the model of its data**, for all instantiations and fresh
    values: its premises, actions and conclusions, written back with `eF` and `eA` (the
    theory's `Fact.toSemantics` and `Action.toSemantics`), are the model's at the valuation of `σ`
    (`AgreesE.model`, `Correspondence/ExecLink.lean`). So the decoders lost no premise, action or
    conclusion of the rule, and read each as the fact it is. The `theory` command proves it
    for each rule (`R.agrees`) by `rfl`, checked by the kernel. -/
def _root_.Tamarin.Semantics.Rule.AgreesE {F A : Type} (eF : F → DFact) (eA : A → DFact) (sig : Signature) (ru : Rule) (V : Type)
    (vals : V → List Bytes) (dF : DFact → Option F) (dA : DFact → Option A) (normal : List TheoryTerm := []) :
    Prop :=
  ∀ (σ : V) (fr : Vector Bytes ru.frVars.length),
    ((exec sig ru V vals dF dA normal).prems σ fr).map (Prem.map eF) = premsE sig ru (ru.envE (vals σ) fr) ∧
    ((exec sig ru V vals dF dA normal).actions σ fr).map eA = actsE sig ru (ru.envE (vals σ) fr) ∧
    ((exec sig ru V vals dF dA normal).concs σ fr).map eF = concsE sig ru (ru.envE (vals σ) fr)

end

end Exec

end TamarinDyLean
