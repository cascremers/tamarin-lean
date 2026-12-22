import Tamarin.DSL.TermsAndFormulas

/-! Resolves terms and formulas and expands rule syntax, including `let` bindings and embedded restrictions. -/

open Lean Elab Command

namespace Tamarin.Elab

/-! ## Desugaring and resolution -/

structure Ctx where
  target : TheoryTarget := .semantics
  funs : List FunInfo := []
  macros : List (String × List String × TTerm) := []
  preds : List (String × List TVar × TForm) := []
  /-- Symbols that only equations may use: the destructors of user-defined AC sums
      (`Tamarin.Semantics.ACSym.elem`), which only the attacker applies. -/
  noUse : List String := []
  /-- The user-defined AC symbols (`f/2 [AC]`), which Tamarin also applies to more arguments. -/
  acs : List String := []
  /-- Diff mode (D90–D94): `some true` resolves `diff(l, r)` to `l` (the left side of the
      bi-system), `some false` to `r`; `none` keeps the term `diff(l, r)` (the bi-theory, as
      Tamarin prints it with `--diff`). Like Tamarin's `getSide`, the projection happens after
      `let` and macros are expanded. -/
  side : Option Bool := none
  /-- In an embedded restriction, free variables become arguments of the generated
      action. In an ordinary trace formula, `Models` quantifies over free variables. -/
  embedded : Bool := false
  /-- The number of macros and predicates being expanded: a macro or a predicate that uses
      itself has no expansion. -/
  expanding : Nat := 0

/-- The context for the expansion of a macro or a predicate inside the current one. -/
def Ctx.expand (ctx : Ctx) (ref : Syntax) (what : String) : CommandElabM Ctx := do
  if ctx.expanding ≥ 256 then
    throwErrorAt ref m!"{what} uses itself: it has no expansion"
  return { ctx with expanding := ctx.expanding + 1 }

/-- `s` is a nullary function symbol or a macro without parameters. Tamarin's parser reads the
    bare name `s` as that symbol wherever it occurs, and never as a variable: `nullaryApp` is
    tried before a variable in `term` (`Theory/Text/Parser/Term.hs`), also where `s` is the name
    that a `let`, a macro's parameter or a predicate's parameter binds (D332, D337). -/
def Ctx.isConst (ctx : Ctx) (s : String) : Bool :=
  ctx.funs.any (fun f => f.name == s && f.arity == 0) || ctx.macros.any (fun m => m.1 == s && m.2.1.isEmpty)

/-- The theory has natural numbers (builtin `natural-numbers`). -/
def Ctx.nat (ctx : Ctx) : Bool := ctx.funs.any (·.name == "%+")

/-- A term of sort `nat` as Tamarin's well-formedness check "Nat Sorts" reads it: `%1`, a
    variable `%x` or a sum `a %+ b` (a reference to a `let` definition stands for its body, which
    is checked where it is substituted). -/
def natSorted : TTerm → Bool
  | .var v => v.sort == .nat
  | .app "%1" [] | .app "%+" _ | .letRef _ _ => true
  | _ => false

/-- For a `let` that binds a natural-number variable (`let %z = t`): the occurrences of the
    variables `%z` (`names` holds `z`) become the name `%z`, which `substIdents` substitutes. -/
partial def natLetIdents (names : List String) : TTerm → TTerm
  | .var v => if v.sort == .nat && names.contains v.name then .ident ("%" ++ v.name) else .var v
  | .app f args => .app f (args.map (natLetIdents names))
  | .tuple ts => .tuple (ts.map (natLetIdents names))
  | .exp a b => .exp (natLetIdents names a) (natLetIdents names b)
  | t => t

/-- Replace macros, resolve bare identifiers (variable or nullary function) and check
    arities. -/
partial def resolveTerm (ctx : Ctx) (ref : Syntax) : TTerm → CommandElabM TTerm
  | .ident s => do
    match ctx.macros.find? (·.1 == s) with
    | some (_, [], body) => do resolveTerm (← ctx.expand ref s!"macro `{s}`") ref body
    | _ =>
      if ctx.funs.any (fun f => f.name == s && f.arity == 0) then return .app s []
      -- Tamarin reserves `1`: the unit `one` of Diffie-Hellman exponents.
      if s == "1" then
        unless ctx.funs.any (·.name == Semantics.BuiltinConstant.dhOne.text) do
          throwErrorAt ref "`1` (the unit of Diffie-Hellman exponents) needs `builtins: diffie-hellman`"
        return .app Semantics.BuiltinConstant.dhOne.text []
      return .var ⟨s, .msg⟩
  | .app f args => do
    -- Diff mode: `diff(l, r)` is `l` on the left side and `r` on the right side.
    if f == "diff" && args.length == 2 then
      match ctx.side, args with
      | some true, [l, _] => return ← resolveTerm ctx ref l
      | some false, [_, r] => return ← resolveTerm ctx ref r
      | _, _ => return .app "diff" (← args.mapM (resolveTerm ctx ref))
    let args ← args.mapM (resolveTerm ctx ref)
    match ctx.macros.find? (·.1 == f) with
    | some (_, ps, body) =>
      unless ps.length == args.length do
        throwErrorAt ref m!"macro `{f}` expects {ps.length} arguments"
      -- D337: a parameter with the name of a declared constant binds nothing, as for `let`
      -- (D332): Tamarin reads the name in the macro's body as the constant (`Ctx.isConst`).
      resolveTerm (← ctx.expand ref s!"macro `{f}`") ref (substIdents ((ps.zip args).filter (!ctx.isConst ·.1)) body)
    | none =>
      -- Tamarin reads `f(a, b, …)` for a unary `f` as `f(<a, b, …>)` (its `naryOpApp`).
      let args := if args.length > 1 && ctx.funs.any (fun fi => fi.name == f && fi.arity == 1)
        then [TTerm.tuple args] else args
      -- Tamarin reads `f(a, b, c, …)` for an AC symbol `f` as one sum (its `fAppAC`), and `f(a)`
      -- as `a`; the DSL nests the arguments, which `app` flattens again.
      if ctx.acs.contains f && args.length != 2 then
        match args with
        | [] => throwErrorAt ref m!"the AC symbol `{f}` needs arguments"
        | [a] => return a
        | a :: rest => return rest.foldl (fun acc b => TTerm.app f [acc, b]) a
      if f == "mult" && !ctx.funs.any (·.name == "mult") then
        throwErrorAt ref "`*` (Diffie-Hellman multiplication) needs `builtins: diffie-hellman`"
      if f == "xor" && !ctx.funs.any (·.name == "xor") then
        throwErrorAt ref "`XOR` and `⊕` (exclusive or) need `builtins: xor`"
      if (f == "%+" || f == "%1") && !ctx.nat then
        throwErrorAt ref "`%1` and `%+` (natural numbers) need `builtins: natural-numbers`"
      -- Tamarin's well-formedness check "Nat Sorts": only terms of sort `nat` below `%+`.
      if f == "%+" then
        for a in args do
          unless natSorted a do
            throwErrorAt ref ("an argument of `%+` must be of sort nat (`%1`, a variable `%x` or a " ++
              "sum), as Tamarin's well-formedness check \"Nat Sorts\" requires")
      unless ctx.funs.any (fun fi => fi.name == f && fi.arity == args.length) do
        throwErrorAt ref m!"unknown function symbol `{f}/{args.length}`"
      if ctx.noUse.contains f then
        throwErrorAt ref (m!"the destructor `{f}` takes an element of a sum of a user-defined AC symbol; " ++
          m!"only the attacker applies it (Tamarin's deconstruction rule), rules and formulas may not use it")
      return .app f args
  | .tuple ts => return .tuple (← ts.mapM (resolveTerm ctx ref))
  | .exp a b => do
    unless ctx.funs.any (·.name == "exp") do
      throwErrorAt ref "`^` (Diffie-Hellman exponentiation) needs `builtins: diffie-hellman`"
    return .app "exp" [← resolveTerm ctx ref a, ← resolveTerm ctx ref b]
  | .freshC _ => throwErrorAt ref "fresh constants `~'n'` are not supported in v1"
  | .var v => do
    if v.sort == .nat && !ctx.nat then
      throwErrorAt ref "natural-number variables `%x` need `builtins: natural-numbers`"
    -- Tamarin's terms have no timepoints (`msgvar`, `Theory/Text/Parser/Token.hs`: a parse
    -- error); only a predicate takes one as an argument, and that one is substituted before
    -- the predicate's formula is resolved (`substTime`).
    if v.sort == .time then
      throwErrorAt ref (m!"the timepoint `#{v.name}` cannot occur in a term: only a predicate takes a timepoint " ++
        m!"as an argument (for Tamarin this is a parse error)")
    return .var v
  | t => return t

def resolveFact (ctx : Ctx) (ref : Syntax) (f : TFact) : CommandElabM TFact :=
  return { f with args := ← f.args.mapM (resolveTerm ctx ref) }

/-- The free variables of a formula as read (not yet resolved; `isConst`: the bare names that
    are constants), for a predicate's formula: the variables and timepoints that no quantifier
    of the formula binds and that are not among `bound` (the predicate's parameters). A bare
    name among the arguments of a nested predicate may be a timepoint: it counts as bound if
    `bound` has a variable of that name. -/
partial def formFreeVars (isConst : String → Bool) (bound : List TVar) : TForm → List TVar
  | .action f t => free (f.args.flatMap tv ++ [⟨t, .time⟩])
  | .pred f => (f.args.flatMap tv).filter fun v => !bound.any (·.name == v.name)
  | .eq a b | .subterm a b => free (tv a ++ tv b)
  | .teq i j | .tless i j => free [⟨i, .time⟩, ⟨j, .time⟩]
  | .last i => free [⟨i, .time⟩]
  | .not φ => formFreeVars isConst bound φ
  | .and φ ψ | .or φ ψ | .imp φ ψ | .iff φ ψ => formFreeVars isConst bound φ ++ formFreeVars isConst bound ψ
  | .all vs φ | .ex vs φ => formFreeVars isConst (vs ++ bound) φ
  | _ => []
where
  free (vs : List TVar) : List TVar := vs.filter (!bound.contains ·)
  tv : TTerm → List TVar
    | .var v => [v]
    | .ident s => if isConst s || s == "1" then [] else [⟨s, .msg⟩]
    | .app _ args | .tuple args => args.flatMap tv
    | .exp a b => tv a ++ tv b
    | _ => []

/-- D338: the variables of the (resolved) terms `ts` of a formula are bound by a quantifier,
    each with its sort (`bound`). For Tamarin a variable that no quantifier binds is a free
    variable of the formula, which its well-formedness check reports ("Formula terms":
    `checkTerms` in `Theory/Tools/Wellformedness.hs` allows only bound variables), and `x`, `~x`
    and `$x` are three variables. The generated Lean text writes a variable by its name: left
    unbound, the name would be read as whatever else has that name, for instance as the `~x` that
    the formula binds. -/
def checkBoundVars (ctx : Ctx) (ref : Syntax) (bound : List TVar) (ts : List TTerm) : CommandElabM Unit := do
  if ctx.embedded || ctx.target == .semantics then return
  for v in ts.flatMap termVars do
    unless bound.contains v do
      let hint := match bound.find? (·.name == v.name) with
        | some w => if w.sort == .time
            then s!" (it binds the timepoint `#{w.name}`: write `#{w.name}`, Tamarin reads `i = j` without `#` as an equality of messages)"
            else s!" (it binds `{w.sort.pre}{w.name}`, which is another variable)"
        | none => ""
      throwErrorAt ref (m!"the variable `{v.sort.pre}{v.name}` of the formula is not bound by a quantifier{hint}. " ++
        m!"For Tamarin it is a free variable, which its well-formedness check reports (\"Formula terms\")")

/-- D338, for timepoints: `#i` in `#i < #j`, `#i = #j` or `last(#i)` is bound by a quantifier
    (an action's timepoint is checked in `resolveForm`). -/
def checkBoundTimes (ctx : Ctx) (ref : Syntax) (bound : List TVar) (ts : List String) : CommandElabM Unit := do
  if ctx.embedded || ctx.target == .semantics then return
  for t in ts do
    unless bound.contains ⟨t, .time⟩ do
      let hint := match bound.find? (·.name == t) with
        | some w => s!" (the formula binds `{w.sort.pre}{w.name}`, which is not a timepoint)"
        | none => ""
      throwErrorAt ref m!"unbound timepoint `#{t}`{hint}"

/-- Inline predicates and resolve terms. The archived proof fixtures require closed
    formulas. In both interfaces, track the binders to avoid capturing predicate variables. -/
partial def resolveForm (ctx : Ctx) (ref : Syntax) (bound : List TVar) :
    TForm → CommandElabM TForm
  | .action f t => do
    if ctx.target == .executable || ctx.embedded then
      unless bound.contains ⟨t, .time⟩ do throwErrorAt ref m!"unbound timepoint `#{t}`"
    if ctx.target == .executable && f.name == "K" && (f.persistent || f.args.length != 1) then
      throwErrorAt ref ("`K` is the attacker's action `K(m)`: it takes one argument and is not persistent " ++
        "(for Tamarin, `K` with another arity or a `!` is a different, reserved fact)")
    let f ← resolveFact ctx ref f
    checkBoundVars ctx ref bound f.args
    return .action f t
  | .pred f => do
    match ctx.preds.find? (·.1 == f.name) with
    | some (_, ps, body) =>
      unless ps.length == f.args.length do
        throwErrorAt ref m!"predicate `{f.name}` expects {ps.length} arguments"
      -- D337: a message parameter with the name of a declared constant binds nothing, as for
      -- `let` (D332): Tamarin reads the name in the predicate's formula as the constant.
      let σ := (ps.zip f.args).filter fun (p, _) => !(p.sort == .msg && ctx.isConst p.name)
      -- Tamarin substitutes the arguments for the parameters as terms, whatever their sorts.
      -- A timepoint parameter stands where a formula has a timepoint, so its argument must be
      -- a timepoint variable `#j`: any other term (also a bare name `j`, which Tamarin reads
      -- as a message variable) gives a formula with a message for a timepoint, which the
      -- semantics does not have. (A timepoint for a message parameter is rejected with the term.)
      for (p, a) in ps.zip f.args do
        if p.sort == .time then
          let isTime : Bool := match a with | .var v => v.sort == .time | _ => false
          unless isTime do
            throwErrorAt ref (m!"predicate `{f.name}`: the argument for its timepoint parameter " ++
              m!"`#{p.name}` must be a timepoint variable, written with `#`")
      -- D338: in a lemma or a restriction, the variables of the predicate's formula are its
      -- parameters or bound in it. A free one would be captured where the predicate is used:
      -- with `P(x) <=> Ex #i. A(x, y) @ i`, `Ex y. P(y)` would read `A(y, y)`, whereas for
      -- Tamarin the formula's `y` stays a free variable (reported: "Formula terms"). In an
      -- embedded restriction a free variable is the rule's (and `#NOW` its timepoint).
      unless ctx.embedded do
        let free := formFreeVars ctx.isConst ps body
        if ctx.target == .semantics then
          if let some v := free.find? bound.contains then
            throwErrorAt ref m!"predicate `{f.name}`: expansion would capture free variable `{v.sort.pre}{v.name}`"
        else if let v :: _ := free then
          throwErrorAt ref (m!"predicate `{f.name}`: the variable `{v.sort.pre}{v.name}` of its formula is neither a " ++
            m!"parameter nor bound in it. In a lemma or a restriction it is a free variable, which Tamarin's " ++
            m!"well-formedness check reports (\"Formula terms\")")
      resolveForm (← ctx.expand ref s!"predicate `{f.name}`") ref bound (substForm σ body)
    | none => throwErrorAt ref m!"unknown predicate `{f.name}` (or missing `@ #i`)"
  | .eq a b => do
    let (a, b) := (← resolveTerm ctx ref a, ← resolveTerm ctx ref b)
    checkBoundVars ctx ref bound [a, b]
    return .eq a b
  | .subterm a b => do
    let (a, b) := (← resolveTerm ctx ref a, ← resolveTerm ctx ref b)
    checkBoundVars ctx ref bound [a, b]
    return .subterm a b
  | .teq i j => do
    checkBoundTimes ctx ref bound [i, j]
    return .teq i j
  | .tless i j => do
    checkBoundTimes ctx ref bound [i, j]
    return .tless i j
  | .last i => do
    checkBoundTimes ctx ref bound [i]
    return .last i
  | .not φ => return .not (← resolveForm ctx ref bound φ)
  | .and φ ψ => return .and (← resolveForm ctx ref bound φ) (← resolveForm ctx ref bound ψ)
  | .or φ ψ => return .or (← resolveForm ctx ref bound φ) (← resolveForm ctx ref bound ψ)
  | .imp φ ψ => return .imp (← resolveForm ctx ref bound φ) (← resolveForm ctx ref bound ψ)
  | .iff φ ψ => return .iff (← resolveForm ctx ref bound φ) (← resolveForm ctx ref bound ψ)
  -- A binder's sort is the one written (as in Tamarin): in `All x i. … @ i`, `i` is a
  -- message variable and `@ i` refers to an unbound timepoint `#i`.
  | .all vs φ => return .all vs (← resolveForm ctx ref (vs ++ bound) φ)
  | .ex vs φ => return .ex vs (← resolveForm ctx ref (vs ++ bound) φ)
  | φ => return φ

/-- The applications of `t` whose symbol may rewrite (`rewriting`), innermost first: the
    normal-form guard of an explicit variant (design document §14, item 35). -/
partial def normalApps (rewriting : List String) : TTerm → List TTerm
  | t@(.app f args) => args.flatMap (normalApps rewriting) ++
      (if rewriting.contains f && !args.isEmpty then [t] else [])
  | .tuple ts => ts.flatMap (normalApps rewriting)
  | _ => []

/-- The terms of a formula's atoms (Tamarin's `formulaTerms`, `Theory/Tools/Wellformedness.hs`). -/
partial def formTerms : TForm → List TTerm
  | .action f _ | .pred f => f.args
  | .eq a b | .subterm a b => [a, b]
  | .not φ | .all _ φ | .ex _ φ => formTerms φ
  | .and φ ψ | .or φ ψ | .imp φ ψ | .iff φ ψ => formTerms φ ++ formTerms ψ
  | _ => []

/-- D339: no term of the formula `φ` of `what` applies a reducible function symbol
    (`reducible`: the roots of the equations' left-hand sides, and `exp`, `inv`, `pmult`, `em`
    and `xor` of the builtins; not `*`, as for Tamarin). Tamarin's well-formedness check reports
    such a formula ("Formula terms", `checkTerms`: "reducible function symbols are disallowed"),
    and its solver compares the formula's terms as they are written: with `g(f(x)) = x`, no
    action equals the formula's `A(g(f(x)))`. Here a term is a value, in normal form
    (`Tamarin.app`), and the formula's `A(g(f(x)))` would be `A(x)`. -/
def checkFormulaTerms (reducible : List String) (what : String) (ref : Syntax) (φ : TForm) :
    CommandElabM Unit := do
  for t in formTerms φ do
    for f in termSyms t do
      if reducible.contains f then
        throwErrorAt ref (m!"{what}: the formula applies the reducible function symbol `{f}` (in `{termMsr t}`). " ++
          m!"Tamarin's well-formedness check reports it (\"Formula terms\") and compares the formula's terms " ++
          m!"without rewriting them, whereas here a term stands for its normal form; " ++
          m!"write the term in normal form, or let a rule log it in an action")

/-! ## Rules -/

structure RuleOut where
  rule : TRule
  /-- The rule's Lean name, where it differs from its Tamarin name `rule.name` (a rule that
      shares its name with a lemma or a restriction). -/
  leanName : Option String := none
  vars : List TVar
  fresh : List TVar
  restrictions : List TRestriction
  acts : List TFact
  msr : String
  /-- The rule's `let` definitions (D79): Lean name (primed where needed, escaped) and
      right-hand side, which refers to earlier definitions by `TTerm.letRef`. -/
  letDefs : List (String × TTerm) := []
  /-- Premises, actions and conclusions as generated: with references to the `let`
      definitions (`rule.prems`, `acts`, `rule.concs` have them substituted). -/
  code : List TFact × List TFact × List TFact := ([], [], [])
  /-- The theory has natural numbers: `$x` ranges over literals that do not encode numbers. -/
  nat : Bool := false
  /-- The applications that must be in normal form (an explicit variant's guard, design
      document §14, item 35): an instance fires only if building each of them rewrites
      nothing at its root (`Tamarin.Semantics.Signature.normalApps`). -/
  normal : List TTerm := []

/-- The semantics treats K, In, Out and Fr as facts, including in protocol rules.
    The archived model handles them specially. Neither interface has KU or KD. -/
def checkSpecial (target : TheoryTarget) (r : TRule) : CommandElabM Unit := do
  if target == .semantics then
    for f in r.prems ++ r.concs ++ r.acts.filterMap (fun | .fact f => some f | _ => none) do
      if f.name == "KU" || f.name == "KD" then
        throwErrorAt r.ref m!"rule `{r.name}` uses the internal fact `{f.name}`, which the semantics cannot express"
    return
  for f in r.prems do
    if ["Out", "K", "KU", "KD"].contains f.name then
      throwErrorAt r.ref m!"rule `{r.name}`: `{f.name}` cannot be a premise"
  for f in r.concs do
    if ["Fr", "In", "K", "KU", "KD"].contains f.name then
      throwErrorAt r.ref m!"rule `{r.name}`: `{f.name}` cannot be a conclusion"
  -- D324: Tamarin reserves these names among a rule's actions too ("Reserved names",
  -- `reservedFactNameRules'` in `Theory/Tools/Wellformedness.hs`). An action `K(m)` of a rule
  -- would be a user action `Action.K`, which a formula's `K(m) @ #i` (the attacker's
  -- `Tamarin.LAction.K`, logged by `isend`) does not read, whereas in Tamarin it is the same fact.
  for a in r.acts do
    if let .fact f := a then
      if ["Fr", "In", "Out", "K", "KU", "KD"].contains f.name then
        throwErrorAt r.ref (m!"rule `{r.name}`: `{f.name}` cannot be an action of a rule: Tamarin reserves the " ++
          m!"name and reports the rule as ill-formed (\"Reserved names\")")

/-- D340: the unbound variables of a rule, as Tamarin's check "Unbound variables" finds them
    (`unboundCheck`, `Theory/Tools/Wellformedness.hs`): the variables of the actions and the
    conclusions that occur in no premise and are not public. Read literally, as the generated
    rule does, such a variable stands for any message (`~x`: any fresh value), also for a fresh
    value that a later `Fr` generates. Tamarin's solver orders every use of a fresh value after its
    `Fr`, so its verdicts can differ from the literal reading (it warns: "the analysis results
    might be wrong"). The command does not reject such a rule, because the rules of a SAPIC
    `lookup` have unbound variables by design (Tamarin exempts them, `originatesFromLookup`, and
    their restrictions determine the variable); it warns for a theory in Tamarin's spelling
    (`elabTheory`). -/
def RuleOut.unbound (o : RuleOut) : List TVar :=
  let premVars := o.rule.prems.flatMap (·.args.flatMap termVars)
  (dedup ((o.acts ++ o.rule.concs).flatMap (·.args.flatMap termVars))).filter fun v =>
    v.sort != .pub && !premVars.contains v

/-- A desugared rule in Tamarin syntax. -/
def ruleMsr (name : String) (prems acts concs : List TFact) : String :=
  let arrow := if acts.isEmpty then "-->" else s!"--[ {", ".intercalate (acts.map factMsr)} ]->"
  s!"rule {name}:\n   [ {", ".intercalate (prems.map factMsr)} ]\n  {arrow}\n   [ {", ".intercalate (concs.map factMsr)} ]"

/-! ### Embedded restrictions, as Tamarin desugars them

  Tamarin turns `_restrict(φ)`, the `k`-th in rule `R`, into an action `Restr_R_k(t₁, …)`
  of the rule and a restriction `All x₁ … #NOW. Restr_R_k(x₁, …) @ #NOW ==> φ'`
  (`fromRuleRestriction` in `Theory/Model/Restriction.hs`). Its `rewrite` replaces, in each
  atom, every maximal subterm that contains a rule variable but no variable bound in `φ`
  by a fresh message variable `xᵢ`, which stands for `tᵢ`; tuples are nested pairs. The
  action's arguments are thus terms, in the order of their occurrence. -/

/-- A tuple's arguments as a pair: `<a, b, c>` is `<a, <b, c>>`. -/
def pairArgs : List TTerm → List TTerm
  | [a, b] => [a, b]
  | a :: rest => [a, .tuple rest]
  | ts => ts

/-- The tuple with these pair arguments: `<a, <b, c>>` is printed as `<a, b, c>`. -/
def ofPairArgs : List TTerm → TTerm
  | [a, .tuple bs] => if bs.length ≥ 2 then .tuple (a :: bs) else .tuple [a, .tuple bs]
  | ts => .tuple ts

structure RewrState where
  /-- Names to avoid for the fresh variables. -/
  avoid : List String
  /-- The fresh variables and the terms they stand for, in order. -/
  subst : List (TVar × TTerm) := []

partial def rewrTerm (bound : List TVar) (t : TTerm) : StateM RewrState TTerm := do
  let isFree := fun (v : TVar) => !bound.contains v && v.sort != .time
  let hasFree := fun (a : TTerm) => (termVars a).any isFree
  let hasBound := fun (a : TTerm) => (termVars a).any (bound.contains ·)
  let isNatTerm : TTerm → Bool
    | .var v => v.sort == .nat
    | .app "%1" [] => true
    | .app "%+" _ => true
    | _ => false
  let abstract : StateM RewrState TTerm := do
    let st ← get
    let v : TVar := ⟨freshName st.avoid "x", if isNatTerm t then .nat else .msg⟩
    set { st with avoid := v.name :: st.avoid, subst := st.subst ++ [(v, t)] }
    return .var v
  match t with
  | .var v => if isFree v then abstract else return t
  | .app f args =>
    if args.any hasFree && !args.any hasBound then abstract
    else if args.any hasFree then return .app f (← args.mapM (rewrTerm bound))
    else return t
  | .tuple ts =>
    let args := pairArgs ts
    if args.any hasFree && !args.any hasBound then abstract
    else if args.any hasFree then return ofPairArgs (← args.mapM (rewrTerm bound))
    else return t
  | _ => return t

partial def rewrForm (bound : List TVar) : TForm → StateM RewrState TForm
  | .action f t => return .action { f with args := ← f.args.mapM (rewrTerm bound) } t
  | .eq a b => return .eq (← rewrTerm bound a) (← rewrTerm bound b)
  | .subterm a b => return .subterm (← rewrTerm bound a) (← rewrTerm bound b)
  | .not φ => return .not (← rewrForm bound φ)
  | .and φ ψ => return .and (← rewrForm bound φ) (← rewrForm bound ψ)
  | .or φ ψ => return .or (← rewrForm bound φ) (← rewrForm bound ψ)
  | .imp φ ψ => return .imp (← rewrForm bound φ) (← rewrForm bound ψ)
  | .iff φ ψ => return .iff (← rewrForm bound φ) (← rewrForm bound ψ)
  | .all vs φ => return .all vs (← rewrForm (vs ++ bound) φ)
  | .ex vs φ => return .ex vs (← rewrForm (vs ++ bound) φ)
  | φ => return φ

/-- How often the timepoint `#NOW` occurs free. -/
partial def nowCount (bound : List String := []) : TForm → Nat
  | .action _ t | .last t => if t == "NOW" && !bound.contains t then 1 else 0
  | .teq i j | .tless i j =>
    (if i == "NOW" && !bound.contains i then 1 else 0) + (if j == "NOW" && !bound.contains j then 1 else 0)
  | .not φ => nowCount bound φ
  | .and φ ψ | .or φ ψ | .imp φ ψ | .iff φ ψ => nowCount bound φ + nowCount bound ψ
  | .all vs φ | .ex vs φ => nowCount ((vs.filter (·.sort == .time)).map (·.name) ++ bound) φ
  | _ => 0

/-! ### `let … in` (D79) -/

/-- Names that the DSL generates under a rule `R` (`R.Vars`, `R.fields`, …, the lemmas of
    `#tamarin_rule_kit`), that Lean reserves (`R.eq_1`, `R.eq_def`), or that the generated text
    under `R` uses unqualified (`sig`, `Fact`, `Tamarin`, …): a `let` definition or a fresh value
    does not take them (D79). -/
def reservedRuleName (s : String) : Bool :=
  ["Vars", "fields", "msr", "expansion", "deep", "sig", "Fact", "Action", "Tamarin", "DY", "Vector",
    "List", "Nat", "String", "Bool", "rfl", "vals", "normal", "agrees", "derive"].contains s ||
    ["prem_", "act_", "fresh_", "freshU_", "isFresh_", "eq_"].any (s.startsWith ·)

/-- Replace the `let`-bound names `names` (Tamarin name ↦ definition, latest first) by
    references to their definitions under rule `rn`. -/
partial def substLetRefs (rn : String) (names : List (String × String)) : TTerm → TTerm
  | .ident s => match names.lookup s with
    | some d => .letRef rn d
    | none => .ident s
  | .app f args => .app f (args.map (substLetRefs rn names))
  | .tuple ts => .tuple (ts.map (substLetRefs rn names))
  | .exp a b => .exp (substLetRefs rn names a) (substLetRefs rn names b)
  | t => t

/-- The `let` definitions that a term refers to. -/
partial def termLetRefs : TTerm → List String
  | .letRef _ d => [d]
  | .app _ args | .tuple args => args.flatMap termLetRefs
  | .exp a b => termLetRefs a ++ termLetRefs b
  | _ => []

/-- Substitute the `let` definitions `defs` (with references to earlier ones) into a term. -/
partial def expandLetRefs (defs : List (String × TTerm)) : TTerm → TTerm
  | .letRef _ d => match defs.lookup d with
    | some b => expandLetRefs defs b
    | none => .letRef "?" d
  | .app f args => .app f (args.map (expandLetRefs defs))
  | .tuple ts => .tuple (ts.map (expandLetRefs defs))
  | .exp a b => .exp (expandLetRefs defs a) (expandLetRefs defs b)
  | t => t

/-- Desugar one rule: `let`, macros, `_restrict` (Tamarin's expansion into an action
    `Restr_<rule>_<k>` and a restriction). -/
def desugarRule (ctx : Ctx) (r : TRule) : CommandElabM RuleOut := do
  -- `let %z = t` (a natural-number variable): `%z` in the rule's terms is the bound name `%z`.
  let natLets := r.lets.filterMap fun (x, _) =>
    if x.startsWith "%" then some (String.ofList (x.toList.drop 1)) else none
  let nl := fun (f : TFact) => { f with args := f.args.map (natLetIdents natLets) }
  let r := if natLets.isEmpty then r else
    { r with lets := r.lets.map (fun (x, t) => (x, natLetIdents natLets t)), prems := r.prems.map nl,
             concs := r.concs.map nl,
             acts := r.acts.map fun a => match a with | .fact f => .fact (nl f) | a => a }
  -- D332: a binding of a name that is a declared constant (`c/0`) binds nothing. Tamarin reads
  -- `c` as the constant wherever it occurs (its parser tries the nullary function before the
  -- variable), so the binding's variable `c` never occurs in the rule. The same holds for the
  -- name of a macro without parameters (D337, `Ctx.isConst`).
  let r := { r with lets := r.lets.filter fun (x, _) => !ctx.isConst x }
  let raw := r
  -- `let` bindings, as Tamarin reads them (its parser composes the bindings bottom-up): each
  -- right-hand side sees the earlier bindings, and the facts see the last binding of each
  -- name. `σ` lists the bindings, latest first (`List.lookup` finds the latest).
  let mut σ : List (String × TTerm) := []
  for (x, t) in r.lets do
    σ := (x, substIdents σ t) :: σ
  let subF := fun (f : TFact) => { f with args := f.args.map (substIdents σ) }
  let prems ← (r.prems.map subF).mapM (resolveFact ctx r.ref)
  let concs ← (r.concs.map subF).mapM (resolveFact ctx r.ref)
  let r := { r with prems, concs }
  checkSpecial ctx.target r
  -- Fresh variables bound by `Fr` premises.
  let mut fresh : List TVar := []
  for f in prems do
    if f.name == "Fr" then
      match f.args with
      | [.var v] =>
        -- D333: Tamarin's check "Fr facts must only use a fresh- or a msg-variable". A fresh
        -- value is neither a public constant nor a number, so `Fr($y)` never fires in Tamarin, while
        -- the fresh value generated here would stand for `$y`.
        if ctx.target == .executable && v.sort != .fresh && v.sort != .msg then
          throwErrorAt r.ref (m!"rule `{r.name}`: `Fr({v.sort.pre}{v.name})`: a `Fr` fact must use a fresh or a " ++
            m!"message variable (Tamarin reports the rule as ill-formed, and it never fires)")
        fresh := fresh ++ [v]
      | _ =>
        if ctx.target == .executable then
          throwErrorAt r.ref m!"rule `{r.name}`: `Fr` must have a single variable argument"
  -- Actions and embedded restrictions.
  let ruleVars := dedup ((prems ++ concs).flatMap (fun f => f.args.flatMap termVars))
  let mut acts : List TFact := []
  let mut restrs : List TRestriction := []
  let mut k := 0
  for a in r.acts do
    match a with
    | .fact f => acts := acts ++ [← resolveFact ctx r.ref (subF f)]
    | .restrict φ =>
      k := k + 1
      -- The `let` bindings apply inside `_restrict(…)` too; `#NOW` is in scope.
      let φ ← resolveForm { ctx with embedded := true } r.ref (⟨"NOW", .time⟩ :: ruleVars)
        (substForm (σ.map fun (x, t) =>
          (if x.startsWith "%" then ⟨String.ofList (x.toList.drop 1), .nat⟩ else ⟨x, .msg⟩, t)) φ)
      let rn := s!"Restr_{r.name}_{k}"
      -- Tamarin drops only the first `#NOW` from the action's arguments, so with a second
      -- occurrence the action takes the timepoint `#NOW` itself, which our actions (on
      -- messages) cannot express.
      if nowCount [] φ ≥ 2 then
        throwErrorAt r.ref (m!"rule `{r.name}`: an embedded restriction that mentions `#NOW` more than " ++
          m!"once cannot be translated (Tamarin then passes `#NOW` to the action `{rn}`)")
      let (φ', st) := (rewrForm [] φ).run { avoid := formNames φ }
      let xs := st.subst.map (·.1)
      acts := acts ++ [{ name := rn, persistent := false, args := st.subst.map (·.2) }]
      let rf : TForm := .all (xs ++ [⟨"NOW", .time⟩])
        (.imp (.action { name := rn, persistent := false, args := xs.map .var } "NOW") φ')
      restrs := restrs ++ [{ name := rn, ref := r.ref, φ := rf }]
  let allVars := dedup (ruleVars ++ acts.flatMap (fun f => f.args.flatMap termVars))
  let vars := allVars.filter (!fresh.contains ·)
  let r := { r with acts := acts.map .fact }
  -- D79: each binding becomes a definition `R.x σ fr`, named after its variable and primed
  -- while the name is taken: by an earlier binding, a variable of the rule, or a name the
  -- DSL generates for the rule. Primes cannot occur in Tamarin's identifiers. The facts refer
  -- to the definitions; an embedded restriction's action keeps the substituted terms.
  let rn ← esc r.name
  let mut taken := allVars.map (·.name)
  let mut names : List (String × String) := []   -- Tamarin name ↦ definition, latest first
  let mut letDefs : List (String × TTerm) := []
  for (x, t) in raw.lets do
    let body ← resolveTerm ctx raw.ref (substLetRefs rn names t)
    let mut d := if x.startsWith "%" then String.ofList (x.toList.drop 1) else x
    while taken.contains d || reservedRuleName d do d := d ++ "'"
    taken := d :: taken
    let dE ← esc d
    names := (x, dE) :: names
    letDefs := letDefs ++ [(dE, body)]
  let subL := fun (f : TFact) => resolveFact ctx raw.ref { f with args := f.args.map (substLetRefs rn names) }
  let codePrems ← raw.prems.mapM subL
  let codeConcs ← raw.concs.mapM subL
  let codeActs ← (raw.acts.zip acts).mapM fun (a, f) => match a with
    | .fact g => subL g
    | .restrict _ => pure f
  -- Only the definitions that the facts use (directly or through other definitions): an
  -- unused binding may mention variables that the rule does not have.
  let mut used : List String := (codePrems ++ codeActs ++ codeConcs).flatMap (·.args.flatMap termLetRefs)
  for (d, b) in letDefs.reverse do
    if used.contains d then used := used ++ termLetRefs b
  return { rule := r, vars, fresh, restrictions := restrs, acts, msr := ruleMsr r.name prems acts concs,
           letDefs := letDefs.filter (used.contains ·.1), code := (codePrems, codeActs, codeConcs),
           nat := ctx.nat }

/-- Lean field names for the variables of a desugared rule, used in validation metadata. -/
def ruleFieldsOf (ro : RuleOut) : CommandElabM (List (TVar × String)) := do
  -- Field names of `σ`: the variable name, suffixed if it occurs with several sorts.
  let mut fields : List (TVar × String) := []
  for v in ro.vars do
    let base ← esc v.name
    let n ← if fields.any (·.2 == base) || ro.vars.any (fun w => w.name == v.name && w.sort != v.sort)
      then esc (v.name ++ "_" ++ v.sort.suffix)
      else pure base
    fields := fields ++ [(v, n)]
  return fields

/-- A restriction in Tamarin syntax, as `--output-module=msr` prints it, with the side in a
    diff-mode theory and Tamarin's mark for safety formulas. -/
def restrictionMsr (r : TRestriction) (side : Option Bool) : String :=
  let s := match side with | some true => " [left]" | some false => " [right]" | none => ""
  s!"restriction {r.name}{s}:\n  \"{formMsr r.φ}\"\n" ++ (if r.φ.isSafety then "  // safety formula\n" else "") ++ "\n"

/-- The sides a restriction applies to in a diff-mode theory. -/
def TRestriction.sides (r : TRestriction) : List Bool :=
  match r.side with | some b => [b] | none => [true, false]

/-- The sides a lemma is about in a diff-mode theory (`[left]`, `[right]`, else both). -/
def TLemma.sides (l : TLemma) : List Bool :=
  if l.attrs.contains "left" then [true] else if l.attrs.contains "right" then [false] else [true, false]

/-- A lemma in Tamarin syntax, with the attributes `attrs`; `omitted`: the lemma is not
    translated (marked in the text; in a bi-system, `diffMode`, for any of the reasons of
    `lemmasInScope`). -/
def lemmaMsr (l : TLemma) (attrs : List String) (omitted diffMode : Bool) : String :=
  -- Tamarin prints the legacy lemma attribute `typing` as `sources`. Keep the original
  -- attributes in the theory and use the canonical spelling only for MSR comparison.
  let attrs := attrs.map fun a => if a == "typing" then "sources" else a
  (if omitted then
    (if diffMode then "// OMITTED:\n" else "// OMITTED (uses KU, KD or last):\n") else "") ++
  s!"lemma {l.name}{if attrs.isEmpty then "" else s!" [{", ".intercalate attrs}]"}:\n  " ++
  s!"{l.traceQuantifier.keyword}\n  \"{formMsr l.φ}\"\n\n"

end Tamarin.Elab
