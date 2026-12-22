/-
  The `theory` command, part 13 of 13: the command itself (`elabTheory`). **Decides what a
  theory means**, with `DSL/Desugar.lean` and `DSL/Emit.lean`.

  `theory T begin … end` is elaborated in one go (D17), in these steps (the numbers are those
  of the comments in `readTheory` and `elabTheory`):

  0. the items: Tamarin's preprocessor, D72's renaming, repeated rules (`theoryItemsOf`); a
     constant is declared before its first use (`checkDeclaredBeforeUse`, D336);
  1. read all items into the syntax tree (`DSL/SyntaxTree.lean`): (a) `builtins:`, `functions:`,
     `macros:`, `predicates:`; (b) `equations:` and the user-defined AC symbols; (c) rules
     with their explicit variants (resolved in step 2), restrictions and lemmas, resolved against
     the signature;
     (d) is the theory a bi-system (diff mode)?
  2. desugar the rules (`desugarRule`, `DSL/Desugar.lean`): once, and for a bi-system also once
     per side; embedded restrictions join the restrictions;
  3. check the scope: a restriction that uses `KU`, `KD` or `last` is an error (omitting it
     would change the meaning of every lemma, design document §5.6), such a lemma is omitted
     with a warning (`lemmasInScope`; D15, D21); a bi-system may only have safety
     restrictions (D101); no formula applies a reducible function symbol (`checkFormulaTerms`,
     D339), and a rule variable that no premise binds gives a warning (D340);
  4. collect the fact and action symbols with their arities (`symbolsOf`: one arity and, for a
     fact of the state, one multiplicity per name);
  5. generate and elaborate the Lean definitions, in the namespace `T`: (a) the signature `sig`
     (`sigCode`, `DSL/BuildSignature.lean`), DyLean's instance, the types `Fact` and `Action`
     (`DSL/Emit.lean`); (b) support for tests, replays and the data form (`DSL/Checks.lean`,
     `DSL/SemanticsData.lean`); (c) the rules and `transition` (`emitRules`), the restrictions,
     `Restrictions` and the lemmas (`emitProps`), for a bi-system once per side in the
     namespaces `left` and `right` (`emitSide`) and then `Observational_equivalence`
     (D90; `TamarinDyLean/Diff/`); (d) the theory as data (`deep`) and whether it is in the
     fragment of the semantics proof (`semanticsFragment`); (e) the strings `msr`, `ruleKit`, `originKit`
     and `expansion`.

  What the generated theory means is fixed by step 5a, by `emitRules` (each rule by `ruleCode`
  of `DSL/Emit.lean`, and `transition := Tamarin.theoryTransition [rules]`:
  `TamarinDyLean/Semantics/Model.lean`) and by `emitProps` (each restriction and lemma by
  `restrictionCode` and `lemmaCode`, and `Restrictions`, the conjunction of all restrictions,
  embedded ones included). When the rules are derived from their data (D229, the default), a
  rule `R` is defined as `R.derive ()`, the rule that `Tamarin.Semantics.Rule.exec` reads from
  `R.deep` with `Fact.decode?` and `Action.decode?` (`DSL/SemanticsData.lean`,
  `TamarinDyLean/Semantics/RuleOfData.lean`), and the kernel checks that it is the record that
  `ruleCode` writes (`R.eq_1`): a reader may check either. Everything else that these
  functions emit is support, and no lemma statement depends on it: data (`L.deep`,
  `L.deep_iff`), tests (`L.check`), tools (`ruleFields`, `ruleInfo`), proofs (`mem_rules`,
  `rule_names_nodup`, `Restrictions.of_eval`; and `rules`, over which a bi-system's
  `Observational_equivalence` is also stated) and inspection (`R.msr`, `R.expansion`).

  v1 scope (D14, D15, D21): lemmas using `KU`, `KD` or `last` are omitted with a warning; such
  atoms in a restriction and equations outside the supported classes are errors. Since v2 and
  v3: `<<`, Diffie-Hellman, bilinear pairing, multisets, exclusive or, natural numbers,
  user-defined AC symbols, and equations that are not subterm-convergent (with derived rules,
  `Tamarin/Equations/Convergent.lean`).
-/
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
import Tamarin.DSL.BuildSignature
import Tamarin.DSL.BuiltinNameConflicts
import TamarinDyLean.DSL.Readable
import TamarinDyLean.DSL.Checks
import TamarinDyLean.DSL.Kits
import Tamarin.DSL.ReadTheory

open Lean Elab Command

namespace Tamarin.Elab

/-! ## The rules, restrictions and lemmas of a theory, or of one side of a bi-system -/

/-- What generating a list of rules gives back to the theory elaborator. -/
structure RulesOut where
  expansion : Array String := #[]
  /-- Every rule can be expressed as data (`Tamarin.Semantics`). -/
  deepOk : Bool := true
  unexpressedItems : List String := []
  deepRules : List String := []
  kit : List String := []
  originInfos : List OriginInfo := []

/-- Generate the rules `outs` in the current namespace, whose full Lean name is `ns`: each rule
    in its readable form (D78), derived from its data form (D229, `ruleCode`), then `ruleFields`,
    `transition`, `rules`, `mem_rules` and `rule_names_nodup`. Used once for a theory, and once
    per side for a bi-system (diff mode, D90). -/
def emitRules (ref : Syntax) (ns : String) (outs : List RuleOut) (noData : Bool) :
    CommandElabM RulesOut := do
  let emit := fun (r : Syntax) (code : String) => runCode r code
  let mut res : RulesOut := {}
  -- Rules, in their readable form (D78). The notation is open only in this section.
  runCode ref "section"
  runCode ref "open Tamarin.Notation"
  res := { res with expansion := res.expansion.push "open Tamarin.Notation" }
  for o in outs do
    let (cmds, fl, fields) ← ruleCode o
    let kitTexts ← ruleKitTexts o fields
    let info : OriginInfo := ⟨← esc o.rule.name, o, fields, ← freshNames o⟩
    res := { res with kit := res.kit ++ kitTexts, originInfos := res.originInfos ++ [info] }
    let c ← ruleCompactChecked o fields cmds
    emit o.rule.ref c
    emit o.rule.ref fl
    let rn ← esc o.rule.name
    let derived := (← ruleDerivation? o).isSome
    match (if noData then none else ruleSemantics o) with
    | some _ =>
      -- D229: the rule is derived from its data (`ruleCode`), which `R.deep` holds.
      res := { res with deepRules := res.deepRules ++ [s!"_root_.{ns}.{rn}.deep"] }
    | none =>
      res := { res with deepOk := false }
      unless noData do res := { res with unexpressedItems := res.unexpressedItems ++ [s!"rule {o.rule.name}"] }
    -- With `set_option tamarin.deriveRules false` (D243), the rule as written and its data,
    -- without a link between them (the sample test of D34 is gone, D229).
    match (if noData || derived then none else ruleSemantics o) with
    | some rb => emit o.rule.ref s!"/-- The rule as data. -/\ndef {rn}.deep : Tamarin.Semantics.Rule := {rb}"
    | none => pure ()
    emit o.rule.ref s!"/-- The desugared Tamarin rule. -/\ndef {rn}.msr : String := {o.msr.quote}"
    emit o.rule.ref (s!"/-- The Lean definition generated for this rule: a `tamarin_rule` command, which " ++
      s!"stands for `{rn}.Vars`, its fresh values and `let` definitions, and `{rn}`. -/\ndef {rn}.expansion : String := {c.quote}")
    res := { res with expansion := res.expansion.push c }
  runCode ref "end"
  let ruleNames ← outs.mapM (fun o => esc o.rule.name)
  emit ref ("/-- The rules' names and the fields of their `Vars`, in order (for tools). -/\n" ++
    "def ruleFields : List (String × List (String × String)) := " ++
    bracketList ((outs.zip ruleNames).map fun (o, n) => s!"({o.rule.name.quote}, {n}.fields)"))
  emit ref ("/-- The rules' Lean names, in order, and whether an instance must be in normal form " ++
    "(explicit variants, design document §14, item 35; for tools). -/\n" ++
    "def ruleInfo : List (String × Bool) := " ++
    bracketList ((outs.zip ruleNames).map fun (o, n) => s!"({n.quote}, {!o.normal.isEmpty})"))
  let tsText := s!"/-- The theory's transition system: attacker randomness, `isend`, and the rules. -/\n" ++
    s!"def transition : DY.TransitionSystem :=\n  Tamarin.theoryTransition (F := Fact) (A := Action) {bracketList ruleNames}"
  emit ref tsText
  res := { res with expansion := res.expansion.push tsText }
  -- For proofs: the rules as a list, and a case split over them (`TamarinDyLean/Traces/Origin.lean`
  -- names the rule of a step as `r ∈ rules`). Neither changes the specification.
  emit ref ("/-- The theory's rules, in the order of `transition` (for proofs). -/\n" ++
    s!"abbrev rules : List (Tamarin.Rule Fact Action) := {bracketList ruleNames}")
  -- `r'` cannot clash with a rule name (Tamarin names have no `'`).
  let cases := if ruleNames.isEmpty then "False" else " ∨ ".intercalate (ruleNames.map (s!"r' = {·}"))
  emit ref ("/-- A rule of the theory is one of its rules (for proofs by cases over the rules). -/\n" ++
    s!"theorem mem_rules \{r' : Tamarin.Rule Fact Action} (h : r' ∈ rules) : {cases} := by\n" ++
    (if ruleNames.isEmpty then "  simp only [rules, List.not_mem_nil] at h"
     else "  simpa only [rules, List.mem_cons, List.not_mem_nil, or_false] using h"))
  -- `decide` compared the names pair by pair, evaluating `String.decEq` in the elaborator and
  -- the kernel (D124, D145: `decide +kernel` above 64 rules). `tamarin_nodup_strings` computes
  -- one number per name and compares numerals (D224, `TamarinDyLean/DSL/StringLits.lean`); `show`
  -- replaces the rules' names by their literals (by unfolding).
  let nameLits := bracketList (outs.map (·.rule.name.quote))
  emit ref ("/-- The theory's rules have distinct names (for proofs: a fresh value identifies the step\n" ++
    "    that generated it, `Tamarin.StepAt.fresh_unique`). -/\n" ++
    "theorem rule_names_nodup : (rules.map Tamarin.Rule.name).Nodup := by\n" ++
    s!"  show List.Nodup ({nameLits} : List String)\n  tamarin_nodup_strings")
  return res

/-- What `emitProps` reports back. -/
structure PropsOut where
  expansion : Array String := #[]
  /-- The restrictions and lemmas as data (`_root_.…deep`). -/
  deepRestrs : List String := []
  deepLemmas : List String := []
  /-- Kept lemmas that `Tamarin.Semantics` cannot express. -/
  unexpressed : List String := []
  /-- All restrictions are expressible as data. -/
  deepOk : Bool := true
  unexpressedItems : List String := []

/-- Emit restrictions and lemmas in the current namespace `ns` (the theory's, or a side's in a
    diff-mode theory, D102): their readable definitions (D78), tests, data and `Restrictions`. -/
def emitProps (ref : Syntax) (ns : String) (restrictions : List TRestriction) (kept : List TLemma)
    (noData natThy : Bool) (nfB : String → Bool) (decSimp : String) : CommandElabM PropsOut := do
  let emit := fun (r : Syntax) (code : String) => runCode r code
  let mut res : PropsOut := {}
  let mut restrNames : List String := []
  -- Restrictions and lemmas are stated in their readable form (D78), with the notation open
  -- only around each.
  let emitReadable := fun (r : Syntax) (what : String) (compact code : String)
      (back : Syntax → CommandElabM String) => do
    runCode ref "section"
    runCode ref "open Tamarin.Notation"
    let c ← compactChecked what r compact code back
    emit r c
    runCode ref "end"
    return c
  for r in restrictions do
    let n ← esc r.name
    let c ← emitReadable r.ref s!"restriction `{r.name}`" (← restrictionCompact r)
      (← restrictionCode nfB r) fun stx => do restrictionCode (← nfOfEnv stx) (← restrictionOf stx)
    res := { res with expansion := res.expansion.push c }
    restrNames := restrNames ++ [n]
    match (if noData then none else formSemantics r.φ) with
    | some fb =>
      emit r.ref s!"/-- The restriction as data. -/\ndef {n}.deep : Tamarin.Semantics.Formula := {fb}"
      res := { res with deepRestrs := res.deepRestrs ++ [s!"_root_.{ns}.{n}.deep"] }
      emit r.ref (s!"/-- Test (D34), and a lemma for proofs: the restriction is the model's. -/\n" ++
        s!"theorem {n}.deep_iff (tr : DY.ExecTrace) : {n} tr ↔ {dslText (n ++ ".deep")} := by\n" ++
        s!"  simp [{n}, {n}.deep, {modelSimp}, {decSimp}]")
    | none =>
      res := { res with deepOk := false }
      unless noData do res := { res with unexpressedItems := res.unexpressedItems ++ [s!"restriction {r.name}"] }
    let chk ← formBool (natScope natThy) r.φ
    emit r.ref (s!"/-- Test: does `{r.name}` hold on a concrete trace? -/\n" ++
      s!"def {n}.check (tr : DY.ExecTrace) : Bool := {chk}")
  let restrText := "/-- The conjunction of all restrictions (including those from `_restrict`). -/\n" ++
    "def Restrictions (tr : DY.ExecTrace) : Prop :=\n  " ++
    " ∧ ".intercalate (restrNames.map (· ++ " tr") ++ ["_root_.True"])
  emit ref restrText
  res := { res with expansion := res.expansion.push restrText }
  emit ref ("/-- Test: do all restrictions hold on a concrete trace? -/\n" ++
    "def Restrictions.check (tr : DY.ExecTrace) : Bool := " ++
    " && ".intercalate (restrNames.map (· ++ ".check tr") ++ ["true"]))
  -- For proofs on concrete traces: all restrictions from one evaluation (`TamarinDyLean.ev`).
  if res.deepRestrs.length == restrNames.length && !noData then
    let evOf := fun (d : String) =>
      s!"TamarinDyLean.ev sig (TamarinDyLean.actsOf Action.toSemantics tr) (fun _ => TamarinDyLean.dflt) (fun _ => 0) {d}"
    let k := restrNames.length
    let proj := fun (i : Nat) =>
      if k == 1 then "h" else if i + 1 == k then "h" ++ String.join (List.replicate i ".2")
      else "h" ++ String.join (List.replicate i ".2") ++ ".1"
    let parts := (List.range k).map fun i =>
      s!"({restrNames[i]!}.deep_iff tr).2 (TamarinDyLean.ev_true (actAt_iff tr) {proj i})"
    emit ref ("/-- The restrictions on a concrete trace, from one evaluation (for proofs). -/\n" ++
      "theorem Restrictions.of_eval (tr : DY.ExecTrace)\n" ++
      s!"    (h : ({bracketList (res.deepRestrs.map evOf)} : List (Option Bool)) = {bracketList (List.replicate k "some true")}) :\n" ++
      "    Restrictions tr := by\n" ++
      (if k == 0 then "  trivial" else
        "  simp only [List.cons.injEq, and_true] at h\n" ++
        s!"  exact ⟨{", ".intercalate (parts ++ ["trivial"])}⟩"))
  -- Lemmas.
  for l in kept do
    let n ← esc l.name
    let body ← formLean nfB (natScope natThy) l.φ
    let c ← emitReadable l.ref s!"lemma `{l.name}`" (← lemmaCompact l) (← lemmaCode nfB l)
      fun stx => do lemmaCode (← nfOfEnv stx) (← lemmaOf stx)
    res := { res with expansion := res.expansion.push c }
    let chk ← formBool (natScope natThy) l.φ
    emit l.ref (s!"/-- Test: does the formula of `{l.name}` hold on a concrete trace? -/\n" ++
      s!"def {n}.check (tr : DY.ExecTrace) : Bool := {chk}")
    if (formSemantics l.φ).isNone then res := { res with unexpressed := res.unexpressed ++ [l.name] }
    if let some fb := (if noData then none else formSemantics l.φ) then
      emit l.ref (s!"/-- The lemma as data. -/\ndef {n}.deep : Tamarin.Semantics.Lemma :=\n" ++
        "  " ++ lemmaSemantics l fb)
      res := { res with deepLemmas := res.deepLemmas ++ [s!"_root_.{ns}.{n}.deep"] }
      emit l.ref (s!"/-- Test (D34), and a lemma for proofs: the lemma's formula is the model's. -/\n" ++
        s!"theorem {n}.deep_iff (tr : DY.ExecTrace) : ({body}) ↔ {dslText (n ++ ".deep.formula")} := by\n" ++
        s!"  simp [{n}.deep, {modelSimp}, {decSimp}]")
  return res

/-- One side (`side`: `left` or `right`) of a bi-system (diff mode, D90), a theory of its own in
    the namespace `side` inside the theory's, with the shared signature, facts and actions: its
    rules `so` (`emitRules`), its restrictions (D101: the side's embedded ones, and those of
    `globalRestrs` for both sides or for this one) and its lemmas (D102: those of `kept` for both
    sides or for this one; `emitProps`), then the side as data (`deep`, `semanticsFragment`), in
    Tamarin syntax (`msr`) and its kits. Returns the side's part of the theory's `expansion`. -/
def emitSide (ref : Syntax) (ns thyName side : String) (so : List RuleOut) (globalRestrs : List TRestriction)
    (kept : List TLemma) (noData natThy : Bool) (nfB : String → Bool) (decSimp : String)
    (unexpressedItems : List String) (msrHead : String) (lemmaText : TLemma → List String → String) :
    CommandElabM (Array String) := do
  let emit := fun (r : Syntax) (code : String) => runCode r code
  let isLeft := side == "left"
  runCode ref s!"namespace {side}"
  let ro ← emitRules ref s!"{ns}.{side}" so noData
  let sideRestrs := so.flatMap (·.restrictions) ++ globalRestrs.filter (·.sides.contains isLeft)
  let sideKept := kept.filter (·.sides.contains isLeft)
  let po ← emitProps ref s!"{ns}.{side}" sideRestrs sideKept noData natThy nfB decSimp
  let expansion := (#[s!"namespace {side}"] ++ ro.expansion ++ po.expansion).push s!"end {side}"
  if !noData && ro.deepOk && po.deepOk then
    emit ref (s!"/-- The {side} side of the bi-system as data (design document §15.4). -/\n" ++
      "def deep : Tamarin.Semantics.Theory where\n  sig := sig\n" ++
      s!"  rules := {bracketList ro.deepRules}\n  restrictions := {bracketList po.deepRestrs}\n" ++
      s!"  lemmas := {bracketList po.deepLemmas}")
    emit ref ("/-- Is this side in the fragment of design document §15.1? -/\n" ++
      s!"def semanticsFragment : String := deep.fragmentSummary {sideKept.length} " ++
      bracketList (po.unexpressed.map String.quote))
  else
    emit ref ("/-- Is this side in the fragment of design document §15.1? -/\n" ++
      "def semanticsFragment : String := \"out: not expressible as data (" ++
      ", ".intercalate (unexpressedItems ++ ro.unexpressedItems ++ po.unexpressedItems) ++ ")\"")
  let sideMsr := s!"theory {thyName}_{side} begin\n\n" ++ msrHead ++
    String.join (so.map fun o => o.msr ++ "\n\n") ++
    String.join (sideRestrs.map (restrictionMsr · none)) ++
    String.join (sideKept.map fun l => lemmaText l (l.attrs.filter (fun a => a != "left" && a != "right"))) ++
    "end"
  emit ref (s!"/-- The {side} side of the bi-system, desugared, in Tamarin syntax. -/\n" ++
    s!"def msr : String := {sideMsr.quote}")
  emit ref (s!"/-- Lemmas for proofs about this side, elaborated by `#tamarin_rule_kit` (D79). -/\n" ++
    s!"def ruleKit : String := {(kitSep.intercalate ro.kit).quote}")
  emit ref (s!"/-- Origin lemmas for this side, elaborated by `#tamarin_origin_kit` (D82). -/\n" ++
    s!"def originKit : String := {(kitSep.intercalate (← originKitTexts ro.originInfos)).quote}")
  runCode ref s!"end {side}"
  return expansion

/-! ## The command -/

/-- The fact symbols of the rules (`facts`: name and arity; `factPers`: name and whether it is
    persistent) and the action symbols of the rules, restrictions and kept lemmas (`actions`:
    `actName` and arity): the constructors of `Fact` and `Action`. A fact symbol must have one
    arity and one multiplicity (D322; an action `!A` is a constructor of its own, as in Tamarin);
    `Fr`, `In`, `Out` and `K` are built in. -/
def symbolsOf (outs : List RuleOut) (restrictions : List TRestriction) (kept : List TLemma) :
    CommandElabM (List (String × Nat) × List (String × Bool) × List (String × Nat)) := do
  let mut facts : List (String × Nat) := []
  let mut factPers : List (String × Bool) := []
  let mut actions : List (String × Nat) := []
  for o in outs do
    for f in o.rule.prems ++ o.rule.concs do
      if ["Fr", "In", "Out"].contains f.name then continue
      match facts.lookup f.name with
      | some n =>
        unless n == f.args.length do
          throwErrorAt o.rule.ref m!"fact `{f.name}` is used with arities {n} and {f.args.length}"
        -- D322: `F` has one constructor, so a persistent premise `!F(x)` would read a linear
        -- conclusion `F(x)`. In Tamarin `!F` and `F` are different facts, and its
        -- well-formedness check reports such a theory ("Fact multiplicity issues").
        unless (factPers.lookup f.name).getD f.persistent == f.persistent do
          throwErrorAt o.rule.ref (m!"fact `{f.name}` is used both as a linear fact (`{f.name}(…)`) and as a " ++
            m!"persistent fact (`!{f.name}(…)`), here in rule `{o.rule.name}`. Tamarin treats them as two " ++
            m!"different facts and reports the theory as ill-formed (\"Fact multiplicity issues\"); use two names")
      | none =>
        facts := facts ++ [(f.name, f.args.length)]
        factPers := factPers ++ [(f.name, f.persistent)]
    for f in o.acts do
      match actions.lookup (actName f) with
      | some n => unless n == f.args.length do twoArities o.rule.ref s!"rule `{o.rule.name}`" (actName f) n f.args.length
      | none => actions := actions ++ [(actName f, f.args.length)]
  for (what, ref, φ) in restrictions.map (fun r => (s!"restriction `{r.name}`", r.ref, r.φ)) ++
      kept.map (fun l => (s!"lemma `{l.name}`", l.ref, l.φ)) do
    for (a, n) in formActions φ do
      match actions.lookup a with
      | some m => unless m == n do twoArities ref what a m n
      | none => actions := actions ++ [(a, n)]
  return (facts, factPers, actions)
where
  /-- An action symbol has one arity: `Action` has one constructor per name. For Tamarin `A/1`
      and `A/2` are two facts, and its well-formedness check reports them ("Fact arity issues",
      `factReports` in `Theory/Tools/Wellformedness.hs`). -/
  twoArities (ref : Syntax) (what a : String) (n m : Nat) : CommandElabM Unit :=
    throwErrorAt ref (m!"action `{a}` is used with arities {n} and {m}, here in {what}. Tamarin treats them as " ++
      m!"two different facts and reports the theory as ill-formed (\"Fact arity issues\"); use two names")

/-- Emit the declaration interface used by existing DyLean proofs from checked input. -/
def emitProofFixture (stx : Syntax) (input : PreparedTheory) : CommandElabM Unit := do
  let thyName := identStr stx[1]
  let {
      ctx := ctx, builtins, userFuns, acNames, sigText, acText,
      msrHead, roots, outs, restrictions, lemmas, kept,
      omitted, diffMode, sides,
      globalRestrs, variantMsr, renames := _ } := input
  let (facts, factPers, actions) ← symbolsOf outs restrictions kept
  -- 5. Generate and elaborate the Lean definitions.
  -- 5a. The signature `sig`, the DyLean instance, the types `Fact` and `Action`.
  let ref := stx
  let mut expansion : Array String := #[]
  let emit := fun (r : Syntax) (code : String) => runCode r code
  let ns ← esc thyName
  runCode ref s!"namespace {ns}"
  runCode ref "open DY Tamarin"
  -- A rule with hundreds of variables or facts (the explicit variant of
  -- `regression/trace/manual-variant-long-renaming`: 400 of each) exceeds Lean's default
  -- recursion depth in its definitions, whose lists and conjunctions nest that deep. As for
  -- D84, the limit grows linearly, here for the whole theory, and only above 200.
  let bigK := outs.foldl (fun m o => max m (o.vars.length + o.acts.length + o.rule.prems.length +
    o.rule.concs.length)) 0
  if bigK > 200 && 16 * bigK > maxRecDepth.get (← getOptions) then
    runCode ref s!"set_option maxRecDepth {16 * bigK}"
  -- The signature: builtins, user functions, the user-defined AC symbols and the equations as
  -- rewrite rules, each equation checked (`sigCode`, `DSL/BuildSignature.lean`).
  -- Bilinear pairing extends Diffie-Hellman (Tamarin's `enableBP` implies `enableDH`).
  let hasBp := builtins.contains "bilinear-pairing"
  let hasDh := builtins.contains "diffie-hellman" || hasBp
  -- D71: the symbols below which quantified variables range over normal forms
  -- (`TamarinDyLean.nfSym`), and the signature's flags for the model tests' `simp`.
  let hasMs := builtins.contains "multiset"
  let hasXor := builtins.contains "xor"
  -- Natural numbers (`TamarinDyLean/Semantics/Naturals.lean`): `natOfNf nfB` tells the formulas.
  let natThy := builtins.contains "natural-numbers"
  let nfB : String → Bool := fun f => (hasMs && f == "union") || (hasDh && Tamarin.Semantics.Signature.dhSyms.contains f) ||
    (hasXor && f == "xor") || (natThy && f == "%+") || (hasBp && Tamarin.Semantics.Signature.bpSyms.contains f) ||
    acNames.contains f
  let factText ← factTypeText facts
  let actionText ← actionTypeText actions
  for code in [sigText] ++ bytesInstanceTexts ++ [factText, actionText, traceInstanceText] do
    emit ref code
    expansion := expansion.push code
  -- The signature's flags (`sig_multiset`, …), which the readable commands read back.
  let hasFreeUnionGt2 := !hasMs && userFuns.any (fun f => f.name == "union" && 2 < f.arity)
  for c in sigFlagTexts hasMs hasDh hasXor natThy hasBp hasFreeUnionGt2 acText acNames do emit ref c
  -- 5b. Support for tests, replays and the data form: actions' arguments and printing, facts
  --     and actions as data and back (`DSL/Checks.lean`, `DSL/SemanticsData.lean`).
  -- Printing actions in Tamarin syntax (used to compare replayed traces with Tamarin's).
  for c in ← actionPrintTexts ns actions do emit ref c
  -- Facts and actions as data (for the tests of decision D34).
  for c in ← toSemanticsTexts ns facts factPers actions do emit ref c
  -- Reading an action back from a `TamarinDyLean.DFact` (D84, D223): `Action.decode?`, `Action.ofSemantics?`.
  let (decTexts, decNames) ← actionDecoderTexts ns actions
  for c in decTexts do emit ref c
  -- The definitions that `simp` unfolds to evaluate `Action.ofSemantics?` on a fact.
  let decSimp := ", ".intercalate (["Action.toSemantics", "Action.decode?"] ++ decNames)
  -- For proofs on concrete traces (`TamarinDyLean.ev`, design document §11 item 10): the
  -- model's action atoms are the trace's actions as data. `Action.toSemantics` preserves `!`,
  -- so it is injective even when an action name is used with both multiplicities.
  for c in ← actionBridgeTexts ns actions decSimp do emit ref c
  -- The natural-number encoding reserves the symbols for `%1` and `%+` in the data.
  let natClash := natThy && userFuns.any (fun f => f.name == Semantics.BuiltinConstant.natOne.text || f.name == Semantics.BuiltinConstant.natPlus.text)
  let noData := natClash
  -- D229: the rules are derived from their data, read with `Fact.decode?` and `Action.decode?`
  -- (`ruleCode`, `Tamarin.Semantics.Rule.exec`); `set_option tamarin.deriveRules false` keeps the
  -- rules as written, without a link to their data (D243).
  let derive := !noData && tamarin.deriveRules.get (← getOptions)
  if derive then
    for c in ← factDecoderTexts ns facts factPers do emit ref c
  let mut deepOk := !noData
  let mut unexpressedItems : List String :=
    (if natClash then ["a function symbol named %1 or %+ in a theory with natural numbers"] else [])
  let mut deepRules : List String := []
  let mut kit : List String := []
  let mut originInfos : List OriginInfo := []
  -- The signature part of the desugared theory in Tamarin syntax (`msr`).
  let mut deepRestrs : List String := []
  let mut deepLemmas : List String := []
  let mut unexpressed : List String := []
  -- A lemma in Tamarin syntax, with the attributes `attrs`.
  let lemmaText := fun (l : TLemma) (attrs : List String) =>
    lemmaMsr l attrs (omitted.contains l.name) diffMode
  -- 5c. The rules, restrictions and lemmas (`emitRules`, `emitProps`), once, or once per side
  --     of a bi-system.
  -- The rules' commands read whether to derive the rules from the scope's options (D229).
  let prevOpts := (← getScope).opts
  if derive then modifyScope fun sc => { sc with opts := sc.opts.setBool rulesFromDataOpt true }
  if !diffMode then
    let ro ← emitRules ref ns outs noData
    expansion := expansion ++ ro.expansion
    deepOk := deepOk && ro.deepOk
    unexpressedItems := unexpressedItems ++ ro.unexpressedItems
    deepRules := ro.deepRules
    kit := ro.kit
    originInfos := ro.originInfos
    let po ← emitProps ref ns restrictions kept noData natThy nfB decSimp
    expansion := expansion ++ po.expansion
    deepOk := deepOk && po.deepOk
    unexpressedItems := unexpressedItems ++ po.unexpressedItems
    deepRestrs := po.deepRestrs
    deepLemmas := po.deepLemmas
    unexpressed := po.unexpressed
  else
    -- Diff mode (D90): each side of the bi-system is a theory of its own, in the namespaces
    -- `left` and `right`, with the shared signature, facts and actions above: its rules, its
    -- restrictions (D101: the side's embedded ones, and those for both sides or for this one)
    -- and its lemmas (D102: those for both sides or for this one).
    for (side, so) in sides do
      expansion := expansion ++ (← emitSide ref ns thyName side so globalRestrs kept noData natThy nfB decSimp
        unexpressedItems msrHead lemmaText)
    emit ref ("/-- The rules' names and the fields of their `Vars` on the left side (for tools). -/\n" ++
      "def ruleFields : List (String × List (String × String)) := left.ruleFields")
    emit ref ("/-- The rules' Lean names and normal-form guards on the left side (for tools; the sides\n" ++
      "    have the same rules). -/\ndef ruleInfo : List (String × Bool) := left.ruleInfo")
    let eqText := "/-- Tamarin's `diffLemma Observational_equivalence` (decision D90): the two sides of the\n" ++
      "    bi-system, each with its restrictions (D101), are observationally equivalent (Basin, Dreier\n" ++
      "    and Sasse, CCS 2015, Definition 1). The environment sees the attacker's steps, labelled by\n" ++
      "    recipes, but not the protocol's. -/\n" ++
      "def Observational_equivalence : Prop :=\n" ++
      "  Tamarin.Diff.ObservationalEquivalence sig left.rules left.Restrictions right.rules right.Restrictions"
    emit ref eqText
    expansion := expansion.push eqText
  modifyScope fun sc => { sc with opts := prevOpts }
  -- 5d. The theory as data, and whether it is in the fragment of the semantics proof.
  -- The theory as data (design document §15.4), if `Tamarin.Semantics` can express its rules
  -- and restrictions; lemmas that it cannot express are left out.
  if diffMode then
    emit ref ("/-- A bi-system (diff mode) is not a theory of the fragment of design document §15.1;\n" ++
      "    each side is (`left.semanticsFragment`, `right.semanticsFragment`). -/\n" ++
      "def semanticsFragment : String := \"out: diff mode (left: \" ++ left.semanticsFragment ++ " ++
      "\"; right: \" ++ right.semanticsFragment ++ \")\"")
  else if deepOk then
    emit ref ("/-- The theory as data, after desugaring (design document §15.4). -/\n" ++
      "def deep : Tamarin.Semantics.Theory where\n  sig := sig\n" ++
      s!"  rules := {bracketList deepRules}\n  restrictions := {bracketList deepRestrs}\n" ++
      s!"  lemmas := {bracketList deepLemmas}")
    if variantMsr.isEmpty then
      emit ref ("/-- Is the theory in the fragment of design document §15.1? -/\n" ++
        s!"def semanticsFragment : String := deep.fragmentSummary {kept.length} " ++
        bracketList (unexpressed.map String.quote))
    else
      -- The data has the variants as rules, without their normal-form guards.
      emit ref ("/-- Is the theory in the fragment of design document §15.1? -/\n" ++
        "def semanticsFragment : String := \"out: explicit rule variants\"")
  else
    emit ref ("/-- Is the theory in the fragment of design document §15.1? -/\n" ++
      "def semanticsFragment : String := \"out: not expressible as data (" ++
      ", ".intercalate unexpressedItems ++ ")\"")
  -- 5e. For inspection and proofs: `msr`, the kits, `expansion`.
  -- The desugared theory and the full expansion, for inspection. For a bi-system, the rules
  -- keep `diff(l, r)`, and restrictions and lemmas are printed once per side, as Tamarin
  -- prints them with `--diff`.
  let sideName := fun (b : Bool) => if b then "left" else "right"
  let restrBlock := fun (r : TRestriction) =>
    if diffMode then String.join (r.sides.map fun b => restrictionMsr r (some b)) else restrictionMsr r none
  let lemmaBlock := fun (l : TLemma) =>
    if diffMode then
      let base := l.attrs.filter (fun a => a != "left" && a != "right")
      String.join (l.sides.map fun b => lemmaText l (base ++ [sideName b]))
    else lemmaText l l.attrs
  let msrText := s!"theory {thyName} begin\n\n" ++ msrHead ++
    String.join (outs.map fun o => String.join (o.restrictions.map restrBlock) ++
      (if o.rule.variantOf.isNone then o.msr ++ "\n\n" else
        match variantMsr.lookup o.rule.name with
        | some block => block ++ "\n\n"
        | none => "")) ++
    String.join (restrictions.filter (fun r => !(outs.any (·.restrictions.any (·.name == r.name)))) |>.map restrBlock) ++
    String.join (lemmas.map lemmaBlock) ++
    "end"
  -- Lemmas for proofs (`#tamarin_rule_kit`, D79).
  let syms := (ctx.funs.map (·.name)).eraseDups.filter fun f =>
    !roots.contains f && !(hasMs && f == "union") && !(hasDh && Tamarin.Semantics.Signature.dhSyms.contains f) &&
      !(hasXor && f == "xor") && !(natThy && (f == "%1" || f == "%+")) &&
      !(hasBp && Tamarin.Semantics.Signature.bpSyms.contains f) && !acNames.contains f
  kit := kit ++ (← termKitTexts ns syms hasDh)
  emit ref (s!"/-- Lemmas for proofs, elaborated by `#tamarin_rule_kit` (D79), separated by `/- ruleKit -/`. -/\n" ++
    s!"def ruleKit : String := {(kitSep.intercalate kit).quote}")
  emit ref (s!"/-- Origin and uniqueness lemmas, elaborated by `#tamarin_origin_kit` (D82), separated by `/- ruleKit -/`. -/\n" ++
    s!"def originKit : String := {(kitSep.intercalate (← originKitTexts originInfos)).quote}")
  emit ref s!"/-- The desugared theory in Tamarin syntax (`#tamarin_msr`). -/\ndef msr : String := {msrText.quote}"
  emit ref s!"/-- The generated Lean definitions (`#tamarin_expand`). -/\ndef expansion : String := {("\n\n".intercalate expansion.toList).quote}"
  runCode ref s!"end {ns}"
  -- Lean runs its linters once, after the whole `theory` command, over the info trees of all
  -- generated declarations, with the options in scope after the command. `linter.checkUnivs`
  -- (universe parameters that occur only in a `max`) walks the type of every new declaration:
  -- 2.8 s of the 3.1 s of linting for TLS 1.3 with extended key update. The generated
  -- declarations have no universe parameters, so the linter is switched off here, in the
  -- scope after the command (D225); it stays off for the rest of the file, unless set there.
  unless (← getOptions).contains `linter.checkUnivs do
    modifyScope fun sc => { sc with opts := sc.opts.setBool `linter.checkUnivs false }
  unless omitted.isEmpty do
    logInfoAt stx[1] s!"theory {thyName}: {omitted.length} of {lemmas.length} lemmas omitted ({", ".intercalate omitted})"

end Tamarin.Elab
