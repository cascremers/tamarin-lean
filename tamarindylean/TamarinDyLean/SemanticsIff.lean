/-
  Per-theory instances of `semantics_iff_dsl` without hypotheses (improvements items 6 and 7,
  decisions D247–D251).

  `semantics_iff_dsl` (`Correspondence/Main.lean`) is proven once, for every theory, from hypotheses:
  DyLean's parts are disjoint (`BytesDisjoint`), the equations are confluent (`Confluent`),
  DyLean's traces and attacker are as the theory builds them (`DyLeanFacts`), and the theory
  and the lemma are in the fragment. Written inside a generated theory's namespace, after the
  theory,

      namespace Tutorial
      #tamarin_semantics_iff
      end Tutorial

  proves all of them for that theory, and then, for each lemma `L` of the theory's data that
  is in the fragment,

      theorem L.semantics_iff_dsl :
          Tamarin.Semantics.Holds FV PV deep L.deep ↔ TamarinDyLean.DSL.Holds deep L.deep

  `Semantics.Holds` is the lemma in the semantics; `DSL.Holds` is the lemma in the DSL's
  model of the theory's data (`deep`, design document §15.4). The theorem uses only Lean's
  standard axioms (no `sorry`, no `native_decide`: every check is evaluated by the kernel).

  The hypotheses, as proven here (in the namespace `SemanticsIff` inside the theory's):
  * `bytes_disjoint`: by unfolding DyLean's definitions (`#tamarin_disjointness`, D70);
  * `confluent`: by the kernel's evaluation of `equationsCheckC` (`ConvergentCheck.lean`);
  * `dylean_facts`: the model's traces are DyLean traces of their own, with facts and actions
    as data (`TamarinDyLean.DFact`): the command combines them (`#combine`, as the DSL does for the
    theory's own `Fact` and `Action`). Their entries are disjoint (`trace_disjoint`, by
    `tamarin_noproj`), and the attacker's rules and base knowledge are exactly those of the
    theory (`attacker_iff`, `base_iff`), by unfolding the combined instances (D148);
  * `fragment`: the kernel evaluates the report (`FragmentCheck.lean`);
  * for each lemma, `L.deep ∈ deep.lemmas` by its position, and its formula is in the fragment
    (kernel evaluation). A lemma outside the fragment gets no theorem; the command says so.

  The link with the generated statement `L` itself (D251, `Correspondence/Transfer.lean`): the
  command also proves, for the theory's own traces (its `Fact` and `Action` types), that their
  entries are disjoint and its attacker is the one the DSL builds (`gen_trace_disjoint`,
  `gen_attacker_exact`), that facts as data are injective (`fact_inj`), that `Restrictions` are the
  data's (`restr_iff`), and that each lemma is a statement on lists of entries (`L.list_iff`); then

      theorem L.semantics_iff_of_rules (h : SemanticsIff.RulesCorr) :
          Tamarin.Semantics.Holds FV PV deep L.deep ↔ L

  `SemanticsIff.RulesCorr` says that each generated rule agrees with the rule of the data at its
  position for all instantiations (improvements item 5). Since D229 the rules are derived from
  their data, and the command proves it (D264, `Correspondence/ExecCorr.lean`): for each rule `R`,
  `SemanticsIff.R.corr` from `R.agrees` (proven by the `theory` command) and two facts about the record
  `R.Vars` that the kernel checks (`SemanticsIff.R.vals_length`; `SemanticsIff.R.vals_sec`, for the
  instantiation `SemanticsIff.R.sec ρ` with the values of a valuation `ρ` of the model); position by
  position, `SemanticsIff.rules_corr : SemanticsIff.RulesCorr`; and for each lemma, without hypotheses,

      theorem L.semantics_iff :
          Tamarin.Semantics.Holds FV PV deep L.deep ↔ L

  When `RulesCorr` cannot be proven (rules as written, `set_option tamarin.deriveRules false`,
  D243), the command states no `L.semantics_iff` and its report says why (D266).

  Bi-systems (diff mode). A theory with `diff`-terms defines two theories, its left and its
  right instance: "in the left instance `diff(x,y)` is replaced by `x`, and in the right
  instance by `y`" (Ch. "Observational Equivalence"). The book defines observational
  equivalence by the method that checks it and gives it no semantics of its own, so the
  equivalence statement of a bi-system (`T.Observational_equivalence`) has nothing in
  `Semantics/` to be compared with, and the command proves nothing about it. But "input files with
  `diff`-terms can still contain 'normal' lemmas stating trace properties, on one or on both
  'sides'", and each side is an ordinary theory, whose trace lemmas have the semantics.
  The `theory` command emits each side as data (`T.left.deep`, `T.right.deep`), with its own
  rules, restrictions and lemmas, while the signature, the types of facts and actions and the
  attacker exist once, in `T`. Written in the namespace of a bi-system,

      namespace T
      #tamarin_semantics_iff
      end T

  treats each side that is in the fragment as it treats an ordinary theory, and proves for
  each lemma `L` of that side

      theorem T.left.L.semantics_iff :
          Tamarin.Semantics.Holds FV PV T.left.deep T.left.L.deep ↔ T.left.L

  (and likewise for `T.right`), without hypotheses. The hypotheses that depend only on the
  shared declarations (`bytes_disjoint`, `confluent`, `dylean_facts`, `fact_inj`, the facts
  about the generated traces) are proven once, in `T.SemanticsIff`; the fragment, the restrictions,
  `RulesCorr` and the rules' agreement are proven per side, in `T.left.SemanticsIff` and
  `T.right.SemanticsIff`. A side outside the fragment gets no theorem, and the report says so. The
  command is used once per bi-system, in `T`, and not in `T.left` and `T.right`: it creates
  the DyLean instances of the model's traces, which both sides share, and a second use would
  find the instances of the first where it needs those of the generated theory.
-/
import TamarinDyLean.Correspondence
import Tamarin.DSL.GeneratedCommands
import TamarinDyLean.Correspondence.FragmentCheck
import TamarinDyLean.Correspondence.Transfer
import TamarinDyLean.Correspondence.ExecCorr
import TamarinDyLean.ProtocolProofs.ProofSetup

namespace Tamarin.SemanticsIff

open Lean Elab Command Meta

/-- Parse and elaborate generated code. -/
def run (ref : Syntax) (code : String) : CommandElabM Unit := do
  Tamarin.Elab.runCode ref code

/-- Parse a generated term. -/
def parseTerm (code : String) : CommandElabM Syntax := do
  match Parser.runParserCategory (← getEnv) `term code "<tamarin-semantics-iff>" with
  | .error e => throwError "internal error: generated code does not parse: {e}\n{code}"
  | .ok stx => pure stx

/-- The theorem `n : type`, whose value is elaborated without the statement and checked by the
    kernel only. For a rule `R := R.derive ()` (D229), the elaborator unfolds `R` to the rule as
    written (its smart unfolding, `TamarinDyLean/DSL/RuleEqns.lean`), the kernel to its derivation
    `Tamarin.Semantics.Rule.exec … R.deep …`, the form of `Rule.ruleCorr_of_exec`'s statement. -/
def kernelThm (ref : Syntax) (n : Name) (typeText valueText : String) : CommandElabM Unit := do
  let tStx ← parseTerm typeText
  let vStx ← parseTerm valueText
  withRef ref <| liftTermElabM do
    let type ← Term.elabType tStx
    Term.synthesizeSyntheticMVarsNoPostponing
    let value ← Term.elabTerm vStx none
    Term.synthesizeSyntheticMVarsNoPostponing
    let type ← instantiateMVars type
    let value ← instantiateMVars value
    if type.hasMVar || value.hasMVar then
      throwError "#tamarin_semantics_iff: {n}: the statement or its proof has metavariables"
    addDecl (.thmDecl { name := n, levelParams := [], type, value })

/-- The constant of the instance of a class that is found in the current scope. -/
def instName (cls : String) : CommandElabM Name := do
  let stx ← match Parser.runParserCategory (← getEnv) `term s!"(inferInstance : {cls})" "<tamarin-semantics-iff>" with
    | .error e => throwError "internal error: {e}"
    | .ok stx => pure stx
  liftTermElabM do
    let e ← Term.elabTerm stx none
    Term.synthesizeSyntheticMVarsNoPostponing
    let e ← instantiateMVars e
    let e ← whnfR e
    match e.getAppFn.constName? with
    | some n => return n
    | none => throwError "the instance of {cls} is not a constant: {e}"

/-- An expression with its `let` and `have` bindings substituted (a long list literal
    elaborates to `have` bindings of its chunks). -/
partial def unfoldLets (e : Expr) : Expr :=
  match e with
  | .letE _ _ v b _ => unfoldLets (b.instantiate1 v)
  | .mdata _ e => unfoldLets e
  | _ =>
    if e.isAppOfArity ``letFun 4 then
      match e.getArg! 3 with
      | .lam _ _ b _ => unfoldLets (b.instantiate1 (e.getArg! 2))
      | _ => e
    else e

/-- The constants in a list literal `[c₁, …, cₙ]`. -/
partial def listConsts (e : Expr) : List Name :=
  let e := unfoldLets e
  if e.isAppOfArity ``List.cons 3 then
    match unfoldLets (e.getArg! 1) with
    | .const n _ => n :: listConsts (e.getArg! 2)
    | _ => listConsts (e.getArg! 2)
  else []

/-- The number of errors in the message log. -/
def errorCount : CommandElabM Nat := do
  return (← get).messages.toList.filter (·.severity == .error) |>.length

/-- `List.Mem` at position `k`. -/
def memProof : Nat → String
  | 0 => "(.head _)"
  | k + 1 => s!"(.tail _ {memProof k})"

/-- The proof that a trace's base knowledge is what was sent (D148), by unfolding the combined
    instance `baseInst` of `Trace.BaseAttackerKnows` and its parts `tp`. -/
def baseIffText (thmName doc baseInst tp : String) : String :=
  let noNet := fun (k : Nat) =>
    s!"      | {k} =>\n" ++
    "        have h2 : (none : Option DY.Network.TracePart.Exec) = some ⟨b⟩ := by with_unfolding_all exact hi\n" ++
    "        cases h2\n"
  (s!"/-- {doc} -/\n" ++
    s!"theorem {thmName} (tr : DY.ExecTrace) (b : DY.Bytes) :\n" ++
    "    tr.BaseAttackerKnows b ↔ ∃ i, (DY.Trace.at? tr i : Option DY.Network.TracePart.Exec) = some ⟨b⟩ := by\n" ++
    "  constructor\n" ++
    "  · rintro ⟨i, hi, h⟩\n" ++
    s!"    unfold DY.Trace.BaseAttackerKnows.Def.whole {baseInst} {tp}.baseAttackerKnows at h\n" ++
    "    refine ⟨i, ?_⟩\n" ++
    "    unfold DY.Trace.at?\n" ++
    "    simp only [hi, ↓reduceDIte]\n" ++
    "    revert h\n" ++
    "    generalize DY.Trace.at tr i hi = e\n" ++
    "    rcases e with ⟨id, entry⟩\n" ++
    "    intro h\n" ++
    "    match id with\n" ++
    "    | 0 =>\n" ++
    s!"      simp only [DY.Trace.BaseAttackerKnows.combine, {tp}.baseAttackerKnows.internal,\n" ++
    "        DY.Network.TracePart.baseAttackerKnows] at h\n" ++
    "      subst h\n" ++
    "      with_unfolding_all rfl\n" ++
    s!"    | 1 => simp only [DY.Trace.BaseAttackerKnows.combine, {tp}.baseAttackerKnows.internal,\n" ++
    "        DY.Random.TracePart.baseAttackerKnows] at h\n" ++
    s!"    | 2 => simp only [DY.Trace.BaseAttackerKnows.combine, {tp}.baseAttackerKnows.internal,\n" ++
    "        DY.PersistentGlobalState.State.TracePart.baseAttackerKnows] at h\n" ++
    s!"    | 3 => simp only [DY.Trace.BaseAttackerKnows.combine, {tp}.baseAttackerKnows.internal,\n" ++
    "        DY.ProtocolEvent.TracePart.baseAttackerKnows] at h\n" ++
    "  · rintro ⟨i, hi⟩\n" ++
    "    unfold DY.Trace.at? at hi\n" ++
    "    split at hi\n" ++
    "    · next hlt =>\n" ++
    "      refine ⟨i, hlt, ?_⟩\n" ++
    s!"      unfold DY.Trace.BaseAttackerKnows.Def.whole {baseInst} {tp}.baseAttackerKnows\n" ++
    "      revert hi\n" ++
    "      generalize DY.Trace.at tr i hlt = e\n" ++
    "      rcases e with ⟨id, entry⟩\n" ++
    "      intro hi\n" ++
    "      match id with\n" ++
    "      | 0 =>\n" ++
    "        have h2 : (some entry : Option DY.Network.TracePart.Exec) = some ⟨b⟩ := by with_unfolding_all exact hi\n" ++
    "        cases h2\n" ++
    s!"        simp only [DY.Trace.BaseAttackerKnows.combine, {tp}.baseAttackerKnows.internal,\n" ++
    "          DY.Network.TracePart.baseAttackerKnows]\n" ++
    noNet 1 ++ noNet 2 ++ noNet 3 ++
    "    · cases hi")

/-- The theory's facts: constructor, number of arguments, and name as data (`Fact.toSemantics`). -/
def factInfo (ns : Name) : CommandElabM (List (Name × Nat × String)) := do
  let some (.inductInfo ind) := (← getEnv).find? (ns ++ `Fact)
    | throwError "#tamarin_semantics_iff: no inductive `{ns ++ `Fact}`"
  ind.ctors.mapM fun c => do
    let ci ← getConstInfo c
    let k := ci.type.getForallBinderNames.length
    let code := s!"{(ns ++ `Fact.toSemantics).toString} ({c.toString}" ++
      String.join (List.replicate k " TamarinDyLean.dflt") ++ ")"
    let stx ← match Parser.runParserCategory (← getEnv) `term code "<tamarin-semantics-iff>" with
      | .error e => throwError "internal error: {e}"
      | .ok stx => pure stx
    let name ← liftTermElabM do
      let e ← Term.elabTerm stx none
      Term.synthesizeSyntheticMVarsNoPostponing
      let e ← whnf (← instantiateMVars e)
      match (e.getArg! 1).consumeMData with
      | .lit (.strVal n) => return n
      | e' => throwError "#tamarin_semantics_iff: the name of {c} as data is not a literal: {e'}"
    return (c, k, name)

/-- A decoder of facts as data (`factDec?`, as the DSL's `Action.decode?`: by the number of
    arguments, then by the name, in chains of at most 32 tests), and the proof that it inverts
    `Fact.toSemantics` (`fact_dec`), hence that `Fact.toSemantics` is injective (`fact_inj`). -/
def factDecoder (stx : Syntax) (ns : Name) : CommandElabM Unit := do
  let nsS := ns.toString
  let facts ← factInfo ns
  if facts.isEmpty then
    run stx (s!"theorem fact_inj : ∀ a b : {nsS}.Fact, {nsS}.Fact.toSemantics a = {nsS}.Fact.toSemantics b → a = b :=
" ++
      "  fun a => nomatch a")
    return
  let chunkSize := 32
  let arities := (facts.map (·.2.1)).eraseDups.mergeSort (· ≤ ·)
  let mut decNames : List String := []
  let mut decCases : List String := []
  for n in arities do
    let bucket := facts.filter (·.2.1 == n)
    let xs := (List.range n).map (fun i => s!"x{i+1}")
    let params := String.join (xs.map fun x => s!" ({x} : DY.Bytes)")
    let args := String.join (xs.map (" " ++ ·))
    let nChunks := (bucket.length + chunkSize - 1) / chunkSize
    let decName := fun (j : Nat) => if j == 0 then s!"factDec?{n}" else s!"factDec?{n}_{j}"
    for j in (List.range nChunks).reverse do
      let tests := ((bucket.drop (j * chunkSize)).take chunkSize).map fun (c, _, name) =>
        s!"  if name = {name.quote} then some ({c.toString}{args}) else\n"
      let rest := if j + 1 < nChunks then s!"  {decName (j + 1)} name{args}" else "  none"
      run stx (s!"def {decName j} (name : String){params} : Option {nsS}.Fact :=\n" ++ String.join tests ++ rest)
      decNames := decNames ++ [decName j]
    decCases := decCases ++ [s!"  | {"[" ++ ", ".intercalate xs ++ "]"} => {decName 0} f.name{args}\n"]
  run stx (s!"def factDec? (f : TamarinDyLean.DFact) : Option {nsS}.Fact :=\n" ++
    "  match f.args with\n" ++ String.join decCases ++ "  | _ => none")
  let b := arities.foldl (fun m n => max m (facts.filter (·.2.1 == n)).length) 0
  let limits := if 64 * b * b > 200000 then s!"set_option maxHeartbeats {64 * b * b} in\n" else ""
  let simpSet := ", ".intercalate ([s!"{nsS}.Fact.toSemantics", "factDec?"] ++ decNames)
  run stx (limits ++ s!"theorem fact_dec (a : {nsS}.Fact) : factDec? ({nsS}.Fact.toSemantics a) = some a := by\n" ++
    s!"  cases a <;> simp only [{simpSet}, String.reduceEq, ↓reduceIte]")
  run stx ("/-- The theory's facts as data are injective. -/\n" ++
    s!"theorem fact_inj : ∀ a b : {nsS}.Fact, {nsS}.Fact.toSemantics a = {nsS}.Fact.toSemantics b → a = b :=\n" ++
    "  fun a b h => Option.some.inj (((fact_dec a).symm.trans (congrArg factDec? h)).trans (fact_dec b))")

/-- Proves the hypotheses of `semantics_iff_dsl` for the theory of the current namespace, and its
    instance for each lemma of the theory's data in the fragment (`L.semantics_iff_dsl`), with
    `L.semantics_iff` for the generated lemma `L`. In the namespace `T` of a bi-system (diff mode)
    it does so for each of the two sides `T.left` and `T.right` that is in the fragment
    (`T.left.L.semantics_iff`); the equivalence statement of the bi-system itself has no meaning
    in the semantics, and the command proves nothing about it. -/
syntax (name := semanticsIffCmd) "#tamarin_semantics_iff" : command

/-- The theories as data that the command treats in the namespace `sh`: the theory `sh.deep` of
    an ordinary theory, or the two sides `sh.left.deep` and `sh.right.deep` of a bi-system, each
    with the prefix of its line in the report. -/
def theoriesOf (env : Environment) (sh : Name) : List (Name × String) :=
  let isDeep := fun (n : Name) => match env.find? (n ++ `deep) with
    | some (.defnInfo _) => true
    | _ => false
  if isDeep sh then [(sh, "")]
  else ([(sh ++ `left, "left: "), (sh ++ `right, "right: ")]).filter (isDeep ·.1)

/-- Unfold the combined attacker instance of a model with this signature. -/
def emitAttackerIff (stx : Syntax) (shS : String) (bytesInst : Name) : CommandElabM Unit := do
  let ak := s!"{shS}.attackerKnows"
  run stx ("/-- The attacker's rules are those of literals and of the theory's function symbols\n" ++
    "    (D148), by unfolding the theory's `#combine`d instance. -/\n" ++
    "theorem attacker_iff (p : DY.Bytes → Prop) (b : DY.Bytes) : DY.Bytes.AttackerKnows.Def.whole.Pred p b ↔\n" ++
    s!"    (∃ l, b = DY.Literal.literalToBytes l) ∨ (Tamarin.App.attackerKnows {shS}.sig).Pred p b := by\n" ++
    s!"  unfold DY.Bytes.AttackerKnows.Def.whole {bytesInst} {ak}\n" ++
    "  unfold DY.Bytes.AttackerKnows.combine DY.Fixpoint.combine\n" ++
    "  constructor\n" ++
    "  · rintro ⟨id, h⟩\n" ++
    "    match id with\n" ++
    "    | 0 =>\n" ++
    s!"      unfold {ak}.internal DY.Literal.attackerKnows DY.Bytes.AttackerKnows.merge DY.Fixpoint.combine at h\n" ++
    "      obtain ⟨j, h⟩ := h\n" ++
    "      match j with\n" ++
    "      | 0 =>\n" ++
    "        unfold DY.Literal.attackerKnows.internal DY.Literal.literalToBytes.attackerKnows at h\n" ++
    "        exact .inl h\n" ++
    "    | 1 =>\n" ++
    s!"      unfold {ak}.internal DY.Random.attackerKnows at h\n" ++
    "      exact h.elim\n" ++
    "    | 2 =>\n" ++
    s!"      unfold {ak}.internal {shS}.App.attackerKnows at h\n" ++
    "      exact .inr h\n" ++
    "  · rintro (h | h)\n" ++
    "    · refine ⟨0, ?_⟩\n" ++
    s!"      unfold {ak}.internal DY.Literal.attackerKnows DY.Bytes.AttackerKnows.merge DY.Fixpoint.combine\n" ++
    "      refine ⟨0, ?_⟩\n" ++
    "      unfold DY.Literal.attackerKnows.internal DY.Literal.literalToBytes.attackerKnows\n" ++
    "      exact h\n" ++
    "    · refine ⟨2, ?_⟩\n" ++
    s!"      unfold {ak}.internal {shS}.App.attackerKnows\n" ++
    "      exact h")

/-- Discharge the representation hypotheses for the data model. -/
def emitModelFacts (stx : Syntax) (shS tp baseInst : String) : CommandElabM Unit := do
  run stx ("/-- DyLean's values are disjoint (design document §17, item 2), by unfolding. -/\n" ++
    "theorem bytes_disjoint : Tamarin.BytesDisjoint where\n" ++
    "  app_lit := by intro l; with_unfolding_all rfl\n" ++
    "  app_rnd := by intro t s; with_unfolding_all rfl\n" ++
    "  lit_rnd := by intro t s; with_unfolding_all rfl\n" ++
    "  lit_node := by intro f args; with_unfolding_all rfl\n" ++
    "  rnd_lit := by intro l; with_unfolding_all rfl\n" ++
    "  rnd_node := by intro f args; with_unfolding_all rfl")
  run stx ("/-- The model's trace entries are disjoint (design document §17, item 1), by unfolding. -/\n" ++
    "theorem trace_disjoint : TamarinDyLean.TraceDisjoint where\n" ++
    String.intercalate "\n" (["net_rnd", "net_st", "net_ev", "rnd_net", "rnd_st", "rnd_ev", "st_net",
      "st_rnd", "st_ev", "ev_net", "ev_rnd", "ev_st"].map (s!"  {·} := by tamarin_noproj")))
  run stx (baseIffText "base_iff"
    "The attacker's base knowledge in the model's traces is what was sent (D148), by unfolding." baseInst tp)
  run stx ("/-- The facts about DyLean that `semantics_iff_dsl` assumes, for this theory. -/\n" ++
    s!"theorem dylean_facts : TamarinDyLean.DyLeanFacts {shS}.sig := ⟨trace_disjoint, attacker_iff, base_iff⟩")

/-- Prove the confluence hypothesis by checking the oriented equations. -/
def emitConfluence (stx : Syntax) (shS : String) : CommandElabM Unit := do
  run stx ("/-- The theory's equations are confluent: the kernel evaluates the check of\n" ++
    "    `TamarinDyLean/Equations/ConvergentCheck.lean`. -/\n" ++
    s!"theorem confluent : Tamarin.Confluent Tamarin.Semantics.FV Tamarin.Semantics.PV {shS}.sig.rules :=\n" ++
    "  Tamarin.confluent_of_checkC (by decide +kernel)")

/-- The command, with a recursion depth for large theories (their data nests lists deeply).

    The current namespace `sh` has the declarations that the theory has once: the signature,
    the types of facts and actions, and the attacker. A theory as data `ns.deep` with its
    rules, restrictions and lemmas is `sh` itself for an ordinary theory, and `sh.left` and
    `sh.right` for a bi-system. What depends only on the shared declarations is proven once, in
    `sh.SemanticsIff`; what depends on the theory as data is proven for each, in `ns.SemanticsIff`. The
    statements about the generated theory's own traces come first, and those about the model's
    traces after the model's instances are combined: instances are found by recency. -/
def elabSemanticsIffCore (stx : Syntax) : CommandElabM Unit := do
  let sh ← getCurrNamespace
  let env ← getEnv
  let shS := sh.toString
  let candidates := theoriesOf env sh
  if candidates.isEmpty then
    throwErrorAt stx "#tamarin_semantics_iff: no theory as data `{sh ++ `deep}`, and no side `{sh ++ `left ++ `deep}` or `{sh ++ `right ++ `deep}` of a bi-system (a theory that `Tamarin.Semantics` cannot express)"
  let bi := candidates.any (·.2 != "")
  -- A side of a bi-system that is outside the fragment gets no theorem, and the command says so.
  let mut theories : List (Name × String) := []
  for (ns, tag) in candidates do
    if bi then
      let s ← get
      let e0 ← errorCount
      run stx s!"example : {ns.toString}.deep.fragmentFailsK = [] := by decide +kernel"
      if (← errorCount) > e0 then
        set s
        logInfoAt stx m!"@@SEMANTICSIFF@@ {tag}outside the fragment"
        continue
    theories := theories ++ [(ns, tag)]
  if theories.isEmpty then return
  let bytesInst ← instName "DY.Bytes.AttackerKnows.Def"
  run stx "namespace SemanticsIff"
  -- The generated theory's own traces (`Fact`, `Action`): the facts that `generated_iff` needs,
  -- proven before the model's traces are combined below (instances are found by recency).
  emitAttackerIff stx shS bytesInst
  let baseGen ← instName "DY.Trace.BaseAttackerKnows.Def"
  run stx ("/-- The generated theory's trace entries are disjoint (`#tamarin_disjointness`). -/\n" ++
    s!"theorem gen_trace_disjoint : Tamarin.TraceDisjoint {shS}.Fact {shS}.Action where\n" ++
    String.intercalate "\n" (["net_rnd", "net_st", "net_ev", "rnd_net", "rnd_st", "rnd_ev", "st_net",
      "st_rnd", "st_ev", "ev_net", "ev_rnd", "ev_st"].map (s!"  {·} := by tamarin_noproj")))
  run stx (baseIffText "gen_base_iff"
    "The attacker's base knowledge in the generated theory's traces is what was sent (D148)." baseGen.toString
    s!"{shS}.TracePart")
  run stx ("/-- The generated theory's attacker is the one the DSL builds (D148, design document §17 item 3). -/\n" ++
    s!"theorem gen_attacker_exact : Tamarin.AttackerExact {shS}.sig := ⟨attacker_iff, gen_base_iff⟩")
  factDecoder stx sh
  run stx "end SemanticsIff"
  for (ns, _) in theories do
    let nsS := ns.toString
    let some (.defnInfo d) := env.find? (ns ++ `deep) | throwErrorAt stx "#tamarin_semantics_iff: no `{ns ++ `deep}`"
    let lemmas := listConsts (d.value.getArg! 3)
    let restrs := listConsts (d.value.getArg! 2)
    let rel := ns.replacePrefix sh .anonymous
    run stx s!"namespace {(rel ++ `SemanticsIff).toString}"
    -- `Restrictions` is the conjunction of the data's restrictions (the generated `deep_iff`).
    let restrProof := restrs.foldr (fun r acc => s!"(and_congr ({r.getPrefix.toString}.deep_iff tr) {acc})") "Iff.rfl"
    run stx ("/-- The generated restrictions are the data's. -/\n" ++
      s!"theorem restr_iff (tr : DY.ExecTrace) : {nsS}.Restrictions tr ↔ ∀ ρ ∈ {nsS}.deep.restrictions,\n" ++
      s!"    ρ.dsl {shS}.sig (TamarinDyLean.actAtVia {shS}.Action.ofSemantics? tr) (fun _ => TamarinDyLean.dflt) (fun _ => 0) := by\n" ++
      s!"  rw [TamarinDyLean.forall_mem_iff_conj]\n  exact {restrProof}")
    -- Each generated lemma on lists (`generated_iff`).
    for c in lemmas do
      let L := c.getPrefix.toString
      run stx (s!"/-- `{c.getPrefix.getString!}` on lists of entries (`TamarinDyLean.generated_iff`). -/\n" ++
        s!"theorem _root_.{L}.list_iff : {L} ↔\n" ++
        s!"    TamarinDyLean.HoldsE {shS}.sig {nsS}.rules {shS}.Action.ofSemantics? {nsS}.deep.restrictions {c.toString} := by\n" ++
        s!"  have h := TamarinDyLean.generated_iff {shS}.SemanticsIff.gen_trace_disjoint {shS}.SemanticsIff.gen_attacker_exact {nsS}.rules\n" ++
        s!"    {shS}.Action.ofSemantics? {nsS}.deep.restrictions {c.toString} {nsS}.Restrictions {nsS}.SemanticsIff.restr_iff _ {L}.deep_iff\n" ++
        "  exact h")
    run stx s!"end {(rel ++ `SemanticsIff).toString}"
  run stx "namespace SemanticsIff"
  -- The DSL's model as DyLean traces of their own: facts and actions as data.
  run stx ("#combine +toplevel into ExecTrace, Trace.BaseAttackerKnows from\n" ++
    "  DY.Network, DY.Random,\n" ++
    "  DY.PersistentGlobalState.State (Tamarin.LFact TamarinDyLean.DFact),\n" ++
    "  DY.ProtocolEvent (Tamarin.RuleInstance TamarinDyLean.DFact)")
  let baseInst ← instName "DY.Trace.BaseAttackerKnows.Def"
  let tp := s!"{shS}.SemanticsIff.TracePart"
  emitModelFacts stx shS tp baseInst.toString
  emitConfluence stx shS
  run stx "end SemanticsIff"
  for (ns, tag) in theories do
    let nsS := ns.toString
    let some (.defnInfo d) := env.find? (ns ++ `deep) | throwErrorAt stx "#tamarin_semantics_iff: no `{ns ++ `deep}`"
    let lemmas := listConsts (d.value.getArg! 3)
    let rel := ns.replacePrefix sh .anonymous
    run stx s!"namespace {(rel ++ `SemanticsIff).toString}"
    run stx ("/-- The theory is in the fragment (design document §15.1): the kernel evaluates the report. -/\n" ++
      s!"theorem fragment : {nsS}.deep.fragmentReport.1 = [] := by\n" ++
      "  rw [Tamarin.Semantics.Theory.fragmentFailsK_eq]; decide +kernel")
    run stx s!"end {(rel ++ `SemanticsIff).toString}"
    -- One theorem per lemma of the data in the fragment.
    let mut done : List String := []
    let mut doneC : List Name := []
    let mut outside : List String := []
    for (c, k) in lemmas.zipIdx do
      let cS := c.toString
      let s ← get
      let e0 ← errorCount
      run stx s!"example : ({cS}).formula.fragmentIssueK {nsS}.deep.sig = none := by decide +kernel"
      if (← errorCount) > e0 then
        set s
        outside := outside ++ [c.getPrefix.toString]
        continue
      let thm := c.getPrefix ++ `semantics_iff_dsl
      run stx (s!"/-- **The semantics and the DSL's model agree** on `{c.getPrefix.getString!}`: an instance of\n" ++
        "    `TamarinDyLean.semantics_iff_dsl` (design document §15.2), without hypotheses. -/\n" ++
        s!"theorem _root_.{thm} :\n" ++
        s!"    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV {nsS}.deep {cS} ↔\n" ++
        s!"      TamarinDyLean.DSL.Holds {nsS}.deep {cS} :=\n" ++
        s!"  TamarinDyLean.semantics_iff_dsl {nsS}.deep {shS}.SemanticsIff.bytes_disjoint {shS}.SemanticsIff.confluent\n" ++
        s!"    {shS}.SemanticsIff.dylean_facts {nsS}.SemanticsIff.fragment {cS} {memProof k}\n" ++
        "    (by rw [Tamarin.Semantics.Formula.fragmentIssue_eq]; decide +kernel)")
      -- The audit of improvements item 1: only Lean's standard axioms (no `sorryAx`, and no
      -- axiom of `native_decide`).
      let axs ← liftCoreM (Lean.collectAxioms thm)
      let bad := axs.filter (fun a => ![``propext, ``Classical.choice, ``Quot.sound].contains a)
      unless bad.isEmpty do
        throwErrorAt stx m!"#tamarin_semantics_iff: {thm} uses axioms beyond Lean's standard ones: {bad.toList}"
      done := done ++ [thm.toString]
      doneC := doneC ++ [c]
    -- The composition with the generated statement, under the agreement of the rules (D251).
    run stx ("/-- Each generated rule agrees with the rule of the data at its position, for all\n" ++
      "    instantiations (improvements item 5; `SemanticsIff.rules_corr` when the rules are derived from\n" ++
      "    their data, D229, D264). -/\n" ++
      s!"abbrev _root_.{nsS}.SemanticsIff.RulesCorr : Prop := ∀ (i : Nat) (h1 : i < {nsS}.rules.length) (h2 : i < {nsS}.deep.rules.length),\n" ++
      s!"  TamarinDyLean.RuleCorr {shS}.Fact.toSemantics {shS}.Action.toSemantics {nsS}.rules[i]\n" ++
      s!"    (({nsS}.deep.rules[i]).model {nsS}.deep.sig)")
    -- `RulesCorr`, from the rules' derivations from their data (D229, D264): for each rule `R`,
    -- `R.agrees` (proven by the `theory` command) and two kernel checks about the record `R.Vars`
    -- give `SemanticsIff.R.corr` (`Tamarin.Semantics.Rule.ruleCorr_of_exec`); position by position, they are
    -- `SemanticsIff.rules_corr : SemanticsIff.RulesCorr` (`TamarinDyLean.CorrL.get`).
    let ruleCs : Option (List Name) := match env.find? (ns ++ `rules) with
      | some (.defnInfo rd) => some (listConsts rd.value)
      | _ => none
    let deepRuleCs := listConsts (d.value.getArg! 1)
    let mut corrNote := ""
    let mut corr := false
    match ruleCs with
    | none => corrNote := "no list `rules`"
    | some rcs =>
      if deepRuleCs != rcs.map (· ++ `deep) then
        corrNote := "the rules as data are not `R.deep` for the rules `R`, in order"
      else if let some c := rcs.find? (fun c => !env.contains (c ++ `agrees)) then
        corrNote := s!"rule {c} is not derived from its data (no `agrees`, D229)"
      else
        let s ← get
        let e0 ← errorCount
        try
          for c in rcs do
            let b := (rel ++ `SemanticsIff ++ c.replacePrefix ns .anonymous).toString
            let cS := c.toString
            let nFields := (getStructureFields env (c ++ `Vars)).size
            let secArgs := (List.range nFields).map fun i =>
              s!"ρ ({cS}.deep.varsS.getD {i} (Tamarin.Semantics.Var.mk \"\" Tamarin.Semantics.MSort.msg))"
            run stx (s!"/-- An instantiation of `{c.getString!}` with the values of `ρ` for its variables. -/\n" ++
              s!"def {b}.sec (ρ : Tamarin.Semantics.Var → DY.Bytes) : {cS}.Vars := ⟨{", ".intercalate secArgs}⟩")
            run stx (s!"#tamarin_kernel_rfl {b}.vals_length : ∀ σ : {cS}.Vars, ({cS}.vals σ).length = " ++
              s!"{cS}.deep.varsS.length")
            run stx (s!"#tamarin_kernel_rfl {b}.vals_sec : ∀ ρ : Tamarin.Semantics.Var → DY.Bytes, {cS}.vals ({b}.sec ρ) = " ++
              s!"{cS}.deep.varsS.map ρ")
            kernelThm stx (ns ++ `SemanticsIff ++ c.replacePrefix ns .anonymous ++ `corr)
              s!"TamarinDyLean.RuleCorr {shS}.Fact.toSemantics {shS}.Action.toSemantics {cS} ({cS}.deep.model {shS}.sig)"
              s!"Tamarin.Semantics.Rule.ruleCorr_of_exec {cS}.agrees {b}.vals_length {b}.sec {b}.vals_sec"
          let corrL := rcs.foldr (fun c acc =>
            s!"(TamarinDyLean.CorrL.cons {nsS}.{(`SemanticsIff ++ c.replacePrefix ns .anonymous).toString}.corr {acc})")
            s!"(TamarinDyLean.CorrL.nil (ef := {shS}.Fact.toSemantics) (ea := {shS}.Action.toSemantics) (sig := {shS}.sig))"
          kernelThm stx (ns ++ `SemanticsIff.rules_corr) s!"{nsS}.SemanticsIff.RulesCorr" s!"TamarinDyLean.CorrL.get {corrL}"
        catch e => logException e
        if (← errorCount) > e0 then
          let errs := (← get).messages.toList.filter (·.severity == .error)
          let first ← match errs.drop e0 with
            | m :: _ => m.data.toString
            | [] => pure ""
          set s
          corrNote := s!"{(first.replace "\n" " ").take 300}"
        else
          corr := true
    let mut doneU : List String := []
    for c in doneC do
      let L := c.getPrefix.toString
      run stx (s!"/-- **The semantics and the generated lemma `{c.getPrefix.getString!}` agree**, if the generated\n" ++
        "    rules agree with the data (`SemanticsIff.RulesCorr`). -/\n" ++
        s!"theorem _root_.{L}.semantics_iff_of_rules (h : {nsS}.SemanticsIff.RulesCorr) :\n" ++
        s!"    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV {nsS}.deep {c.toString} ↔ {L} :=\n" ++
        s!"  ({L}.semantics_iff_dsl).trans ((TamarinDyLean.dslHolds_iff {shS}.SemanticsIff.dylean_facts {c.toString}).trans\n" ++
        s!"    ((TamarinDyLean.holdsE_iff {shS}.SemanticsIff.fact_inj rfl h {shS}.Action.ofSemantics_toSemantics\n" ++
        s!"      (fun _ _ h => {shS}.Action.toSemantics_ofSemantics h) {c.toString}).symm.trans {L}.list_iff.symm))")
      let thm := c.getPrefix ++ `semantics_iff_of_rules
      let axs ← liftCoreM (Lean.collectAxioms thm)
      let bad := axs.filter (fun a => ![``propext, ``Classical.choice, ``Quot.sound].contains a)
      unless bad.isEmpty do
        throwErrorAt stx m!"#tamarin_semantics_iff: {thm} uses axioms beyond Lean's standard ones: {bad.toList}"
      -- Without hypotheses (D264): the rules agree with the data by their derivation (D229).
      if corr then
        run stx (s!"/-- **The semantics and the generated lemma `{c.getPrefix.getString!}` agree**, without\n" ++
          "    hypotheses: `semantics_iff_of_rules` with the rules' agreement with the data (`SemanticsIff.rules_corr`). -/\n" ++
          s!"theorem _root_.{L}.semantics_iff :\n" ++
          s!"    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV {nsS}.deep {c.toString} ↔ {L} :=\n" ++
          s!"  {L}.semantics_iff_of_rules {nsS}.SemanticsIff.rules_corr")
        let thm := c.getPrefix ++ `semantics_iff
        let axs ← liftCoreM (Lean.collectAxioms thm)
        let bad := axs.filter (fun a => ![``propext, ``Classical.choice, ``Quot.sound].contains a)
        unless bad.isEmpty do
          throwErrorAt stx m!"#tamarin_semantics_iff: {thm} uses axioms beyond Lean's standard ones: {bad.toList}"
        doneU := doneU ++ [thm.toString]
    logInfoAt stx m!"@@SEMANTICSIFF@@ {tag}{done.length} of {lemmas.length} lemmas (standard axioms only); with the generated statements under RulesCorr: {doneC.length}; RulesCorr: {if corr then "proven" else s!"not proven ({corrNote})"}; without hypotheses: {doneU.length}\n{"\n".intercalate (done.map (s!"proven {·}"))}{String.join (doneU.map (s!"\nunconditional {·}"))}{String.join (outside.map (s!"\noutside {·}"))}"


@[command_elab semanticsIffCmd] def elabSemanticsIff : CommandElab := fun stx =>
  withScope (fun sc => { sc with opts := maxRecDepth.set sc.opts 100000 }) (elabSemanticsIffCore stx)

end Tamarin.SemanticsIff
