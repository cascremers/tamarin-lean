import Tamarin.Equations.Convergent
import Tamarin.DSL.TermsAndFormulas

/-! Checks function declarations and equations and builds the Lean expression for the theory’s signature. -/

open Lean Elab Command

namespace Tamarin.Elab

/-! ## Signature knowledge (meta level; read from `Tamarin.Semantics.Signature` in `Term.lean`)

  What the elaborator knows of a builtin (its function symbols, its destructors, the left-hand
  sides of its equations) is computed from the builtin's signature `Tamarin.Signature.builtin?`,
  the one that the generated `sig` merges. -/

/-- A function symbol of a signature, as the elaborator records it. -/
def funInfo (f : Tamarin.Semantics.FunSym) : FunInfo := ⟨f.name.text, f.arity, f.priv⟩

def pairingFuns : List FunInfo := Tamarin.Semantics.Signature.pairing.funs.map funInfo

/-- The function symbols that terms may use with the builtin: those of its signature and, for
    natural numbers, the DSL's symbols `%1` and `%+` (Tamarin's names cannot contain `%`), which
    are not function symbols of `sig` (`TamarinDyLean/Semantics/Naturals.lean`). `none` for a
    name that is not a supported builtin. -/
def builtinFuns (b : String) : Option (List FunInfo) :=
  (Tamarin.Signature.builtin? b).map fun s =>
    s.funs.map funInfo ++ (if s.nat then [⟨"%1", 0, false⟩, ⟨"%+", 2, false⟩] else [])

/-- The destructors of the builtins `dest-…` (`Tamarin.Semantics.Signature.destPairing`, …). -/
def builtinDestructors (b : String) : List String :=
  ((Tamarin.Signature.builtin? b).map (·.destructors)).getD [] |>.map (·.text)

def builtinLean (spelling : String) : String :=
  ((Tamarin.Signature.builtinEntry? spelling).map (·.declaration)).getD ``Tamarin.Semantics.Signature.pairing |>.toString

def unsupportedBuiltin (b : String) : String :=
  if ["locations-report", "reliable-channel"].contains b then
    s!"builtin `{b}` belongs to SAPIC, which is out of scope"
  else s!"unknown builtin `{b}`"

/-! ## Symbols with equations modulo associativity and commutativity -/

/-- The term contains the multiset union or, with Diffie-Hellman (`dh`), one of its
    symbols (with bilinear pairing, `bp`, also `pmult` and `em`), or exclusive or (`xr`), or a
    user-defined AC symbol (`acs`): their equations, modulo associativity and commutativity, `app`
    applies itself. -/
partial def mentionsAC (dh : Bool) (xr : Bool := false) (bp : Bool := false) (acs : List String := []) :
    TTerm → Bool
  | .app f args =>
      let sym := Semantics.FunctionSymbolName.mk f
      f == "union" || (dh && Tamarin.Semantics.Signature.dhSyms.contains sym) ||
        (xr && Tamarin.Semantics.Signature.xorSyms.contains sym) || (bp && Tamarin.Semantics.Signature.bpSyms.contains sym) ||
        acs.contains f || args.any (mentionsAC dh xr bp acs)
  | .tuple ts => ts.any (mentionsAC dh xr bp acs)
  | .exp .. => true
  | _ => false

/-! ### User-defined AC symbols (design document §14, item 38)

  Every `f/2 [AC]` contributes associativity and commutativity. A complete XOR
  presentation can be stored in `ACSym.unit`. An element destructor is a deduction
  rule only, never an equality (which would identify arbitrary messages modulo AC).
  Other equations stay in the list of stated equations, in source order. -/

/-- The elements of a term below `f`, flattened. -/
partial def acFlat (f : String) : TTerm → List TTerm
  | .app g args => if g == f then args.flatMap (acFlat f) else [.app g args]
  | t => [t]

/-- The shape of an equation with an AC symbol `f` at the root of its left-hand side, modulo AC
    and renaming: `f(f(x, y), x) = y` (0), `f(x, x) = e` (1, with the constant `e`),
    `f(x, e) = x` (2, with `e`). -/
def acEqShape (f : String) (lhs rhs : TTerm) : Option (Nat × Option String) :=
  match acFlat f lhs, rhs with
  | [a, b, c], .var r =>
    let vs := [a, b, c].filterMap fun | .var v => some v | _ => none
    if vs.length == 3 && vs.count r == 1 && (vs.filter (· != r)).length == 2 &&
        (match vs.filter (· != r) with | [p, q] => p == q | _ => false) then some (0, none) else none
  | [.var x, .var y], .app e [] => if x == y then some (1, some e) else none
  | [.var x, .app e []], .var r => if x == r then some (2, some e) else none
  | [.app e [], .var x], .var r => if x == r then some (2, some e) else none
  | _, _ => none

/-- Use the compact XOR encoding only when it accounts for exactly the equations
    rooted at `f`. An incomplete presentation must not acquire extra laws. -/
private def xorUnit? (f : String) (nullary : List String)
    (eqs : List (TTerm × TTerm × Syntax)) : Option String := do
  let shapes ← eqs.mapM fun (l, r, _) => acEqShape f l r
  guard (shapes.length == 3 && (shapes.map Prod.fst).eraseDups.length == 3)
  let [u] := (shapes.filterMap Prod.snd).eraseDups | none
  guard (nullary.contains u)
  return u

/-- Recognise the special AC encodings independently for each symbol. Only the archived
    model requires all AC equations to have one of these encodings. -/
def recogniseAC (target : TheoryTarget) (acs destrs nullary privs : List String)
    (eqs : List (TTerm × TTerm × Syntax)) :
    CommandElabM (List (String × Option String × Option String) × List (TTerm × TTerm × Syntax)) := do
  let rootedAt := fun (f : String) (eq : TTerm × TTerm × Syntax) =>
    match eq.1 with | .app g _ => f == g | _ => false
  let mut units : List (String × String) := []
  for f in acs do
    let mine := eqs.filter (rootedAt f)
    if mine.isEmpty then continue
    -- A destructor needs the stated clauses for its deduction rules.
    if let some u := xorUnit? f nullary mine then
      if !destrs.contains f then
        if target == .executable && eqs.any (rootedAt u) then
          throwError s!"the unit `{u}` of the AC symbol `{f}` may not have equations of its own (planned for v3, design decision D14)"
        units := (f, u) :: units
        continue
    if target == .executable then
      throwError (s!"the equations of the AC symbol `{f}` are not those of an exclusive or " ++
        "(`f(f(x, y), x) = y`, `f(x, x) = e`, `f(x, e) = x` for a constant `e`) (planned for v3, design decision D14)")
  let mut elems : List (String × String) := []
  let mut rest := []
  for (lhs, rhs, e) in eqs do
    if let .app f _ := lhs then
      if (units.lookup f).isSome then continue
    if let (.app d [.app f [.var x, .var y]], .var r) := (lhs, rhs) then
      if destrs.contains d && acs.contains f && x != y && (r == x || r == y) then
        if privs.contains d then
          throwErrorAt e s!"a private element destructor `{d}` cannot be represented by a public deduction rule"
        -- ACSym records a single name per sum. Several sums can share that name.
        if elems.lookup f == some d then continue
        if (elems.lookup f).isSome then
          throwErrorAt e s!"a second element destructor `{d}` for `{f}` is not supported"
        if target == .executable then
          if (units.lookup f).isSome then
            throwError s!"an element destructor of the exclusive or `{f}` is not supported (planned for v3, design decision D14)"
          if privs.contains f then
            throwError s!"an element destructor of the private AC symbol `{f}` is not supported (planned for v3, design decision D14)"
        elems := (f, d) :: elems
        continue
    rest := rest ++ [(lhs, rhs, e)]
  if target == .executable then
    for (_, d) in elems do
      if rest.any (rootedAt d) then
        throwError s!"the element destructor `{d}` may not have other equations (planned for v3, design decision D14)"
  return (acs.map (fun f => (f, units.lookup f, elems.lookup f)), rest)

/-! ## Terms on the two sides of an equation (`Tamarin.Semantics.EquationTerm`, the rewrite rules of `Tamarin.Semantics.Signature`) -/

/-- A term that `toEquationTerm` can represent in an equation: variables, function applications
    and tuples. Any other term (a public name `'a'`) would become the equation's first variable,
    so `sigCode` rejects an equation with one (D342). -/
partial def isEquationTerm : TTerm → Bool
  | .var _ => true
  | .app _ args => args.all isEquationTerm
  | .tuple ts => ts.all isEquationTerm
  | _ => false

/-- D342: Tamarin's parser has no public names in equations (`equation` reads its terms with
    `llitNoPub`: `f('a') = 'b'` is a parse error). -/
def checkEquationTerms (eqs : List (TTerm × TTerm × Syntax)) : CommandElabM Unit := do
  for (lhs, rhs, e) in eqs do
    unless isEquationTerm lhs && isEquationTerm rhs do
      throwErrorAt e ("an equation is built from variables and function symbols only: a public name " ++
        "such as `'a'` cannot occur in it (a parse error in Tamarin)")
    -- EquationTerm numbers message variables. It cannot encode a sort constraint.
    let vs := termVars lhs
    if (vs ++ termVars rhs).any (·.sort == .nat) then
      throwErrorAt e "equation variables of sort nat cannot be represented by unsorted equation variables"
    if (vs ++ termVars rhs).any (·.sort != .msg) then
      throwErrorAt e ("equations with public or fresh variables (`$x`, `~x`) are not supported: " ++
        "their matching depends on the sort (planned for v3, design decision D14)")
    -- Keep Tamarin's equation syntax and the common variable numbering of both sides.
    unless (termVars rhs).all vs.contains do
      throwErrorAt e "the right-hand side of an equation may only use variables of the left-hand side"

/-- Translate an equation side, numbering variables by their positions in `vs`. -/
partial def toEquationTerm (vs : List TVar) : TTerm → Tamarin.Semantics.EquationTerm
  | .var v => .var ((indexOf? vs v).getD 0)
  | .app f args => .app (Semantics.FunctionSymbolName.mk f) (args.map (toEquationTerm vs))
  | .tuple [x] => toEquationTerm vs x
  | .tuple (x :: xs) => .app "pair" [toEquationTerm vs x, toEquationTerm vs (.tuple xs)]
  | _ => .var 0

private def ruleText (r : Tamarin.Semantics.Equation) : String :=
  s!"⟨{Tamarin.Convergent.leanText r.lhs}, {Tamarin.Convergent.leanText r.rhs}⟩"

/-- An equation as a rewrite rule, with the variables numbered by their first occurrences in
    the left-hand side. -/
def toEquation (lhs rhs : TTerm) : Tamarin.Semantics.Equation :=
  let vs := dedup (termVars lhs)
  ⟨toEquationTerm vs lhs, toEquationTerm vs rhs⟩

/-- The rewrite rules of the builtin `b` (`Tamarin.Signature.builtin?`). -/
def builtinRules (b : String) : List Tamarin.Semantics.Equation :=
  ((Tamarin.Signature.builtin? b).map (·.rules)).getD []

/-! ## The signature of a theory: `sig` -/

/-- The user-defined AC symbols as the text of a list of `Tamarin.Semantics.ACSym` (name, unit, element
    destructor), as `recogniseAC` found them: the field `ac` of `sig`, and `sig_ac`. -/
def acSymsText (acInfo : List (String × Option String × Option String)) : String :=
  let showOpt := fun (o : Option String) => match o with | some x => s!"some {x.quote}" | none => "none"
  bracketList (acInfo.map fun (f, u, d) => s!"⟨{f.quote}, {showOpt u}, {showOpt d}⟩")

/-- The archived interface interprets a formula directly on executable values. Keep its
    normaliser checks local to that interface. For a trace theory only the optional proof
    of correspondence needs a normaliser, and it checks the actual signature. -/
private def checkFixtureEquation (builtins destrs acNames : List String)
    (userEqs : List (TTerm × TTerm × Syntax)) (lhs rhs : TTerm) (e : Syntax) : CommandElabM Unit := do
  -- Bilinear pairing extends Diffie-Hellman (Tamarin's `enableBP` implies `enableDH`).
  let hasBp := builtins.contains "bilinear-pairing"
  let hasDh := builtins.contains "diffie-hellman" || hasBp
  -- Tamarin's deconstruction rules for an equation assume that the attacker can build the
  -- left-hand side below its root (`destructionRules`), which it cannot for a destructor;
  -- the attacker of the library applies a destructor only where it reduces (`canApply`).
  let inner := (match lhs with | .app _ args => args.flatMap termSyms | _ => []) ++ termSyms rhs
  if inner.any destrs.contains then
    throwErrorAt e ("a destructor below the root of an equation's left-hand side, or in its " ++
      "right-hand side: Tamarin's deconstruction rules then let the attacker use terms that it " ++
      "cannot build (unsupported use of destructors; design document §14, item 34)")
  if mentionsNat lhs || mentionsNat rhs then
    throwErrorAt e "equations with natural numbers (`%1`, `%+`) are not supported"
  if mentionsAC hasDh (builtins.contains "xor") hasBp acNames lhs then
    throwErrorAt e ("equations whose left-hand side contains the multiset union or a " ++
      "Diffie-Hellman symbol need matching modulo associativity and commutativity, which " ++
      "is not supported")
  if (termVars rhs).isEmpty then
    let rules := Tamarin.Semantics.Signature.pairing.rules ++ builtins.flatMap builtinRules ++
      userEqs.map (fun (l, r, _) => toEquation l r)
    if mentionsAC hasDh (builtins.contains "xor") hasBp acNames rhs ||
        Tamarin.Convergent.reducible rules (toEquationTerm [] rhs) then
      throwErrorAt e (s!"the ground right-hand side `{termMsr rhs}` is not in normal form (an " ++
        "equation applies to it, or it contains a multiset union); the normaliser needs it in " ++
        "normal form (planned for v3, design decision D14)")
  else if !Tamarin.Convergent.subtermRule (toEquation lhs rhs) then
    -- Not subterm-convergent (the right-hand side is not a subterm of the left-hand side):
    -- `app` builds its right-hand side from raw nodes, so it must not contain a symbol that
    -- `app` normalises itself, and derived rules make root rewriting complete.
    if mentionsAC hasDh (builtins.contains "xor") hasBp acNames rhs then
      throwErrorAt e (s!"the right-hand side `{termMsr rhs}` contains a multiset union, a " ++
        "Diffie-Hellman symbol or an exclusive or, which equations that are not " ++
        "subterm-convergent may not use (planned for v3, design decision D14)")

/-- Emit all stated equations, including those outside the normaliser's fragment. Derived
    rules are optional hints for the executable model. The trace semantics reads only
    `Signature.stated`, including for destructor deductions and subterm tests. -/
def sigCode (target : TheoryTarget) (builtins : List String) (userFuns : List FunInfo) (userDestrs destrs acNames : List String)
    (acInfo : List (String × Option String × Option String))
    (plainEqs userEqs : List (TTerm × TTerm × Syntax)) (convergent : Bool) :
    CommandElabM String := do
  -- User-defined AC symbols: their equations are recognised (`Tamarin.Semantics.ACSym`, before the rules).
  let acText := acSymsText acInfo
  -- Encode both equation terms using the left-hand side's variable numbering. An equation that is not
  -- subterm-convergent gets derived rules in front of it (D143, `Tamarin.Convergent`).
  let mut ruleTexts : List String := []
  let mut derivedTexts : List String := []
  let eqRules : List Tamarin.Semantics.Equation := plainEqs.map fun (lhs, rhs, _) => toEquation lhs rhs
  let allRules := Tamarin.Semantics.Signature.pairing.rules ++ builtins.flatMap builtinRules ++ eqRules
  for ((lhs, rhs, e), eqRule) in plainEqs.zip eqRules do
    if let .var _ := eqRule.lhs then
      throwErrorAt e "the left-hand side of an equation must be a function application"
    if target == .executable then
      checkFixtureEquation builtins destrs acNames userEqs lhs rhs e
    if !Tamarin.Convergent.subtermRule eqRule then
      unless convergent do
        logWarningAt e (s!"the equation `{termMsr lhs} = {termMsr rhs}` is not subterm-convergent; " ++
          "Tamarin warns about it unless the equations are marked `[convergent]` (D143)")
      match Tamarin.Convergent.derivedRules allRules eqRule with
      | .ok ds =>
        let ts := ds.map ruleText
        ruleTexts := ruleTexts ++ ts
        -- A derived rule that is itself an equation of the theory is not listed as derived:
        -- `Signature.stated` is the rules that are not.
        let derived := ds.filter (!allRules.contains ·)
        derivedTexts := derivedTexts ++ derived.map ruleText
      | .error msg =>
        -- No partial refinement is installed. The original equation below is still valid.
        if target == .executable then
          throwErrorAt e (s!"the equation `{termMsr lhs} = {termMsr rhs}` cannot be normalised by " ++
            s!"rewriting at the root with derived rules: {msg} (design decision D143)")
    ruleTexts := ruleTexts ++ [ruleText eqRule]
  let convergentField := if convergent then ", convergent := true" else ""
  let derived := if derivedTexts.isEmpty then "" else s!",\n      derived := {bracketList derivedTexts}"
  let base := builtins.foldl (fun acc b => s!"(Tamarin.Semantics.Signature.merge {acc} {builtinLean b})")
    "Tamarin.Semantics.Signature.pairing"
  let funs := userFuns.map (fun f => s!"⟨{f.name.quote}, {f.arity}, {f.priv}⟩")
  let ds := if userDestrs.isEmpty then "" else
    s!", destructors := {bracketList (userDestrs.map String.quote)}"
  let text := s!"/-- The signature: builtins, user functions and user equations (as data). -/\n" ++
    s!"def sig : Tamarin.Semantics.Signature :=\n  Tamarin.Semantics.Signature.merge {base}\n" ++
    s!"    \{ funs := {bracketList funs}, rules := {bracketList ruleTexts}{convergentField}{derived}{ds}, ac := {acText} }"
  return text

/-- The signature part of the desugared theory in Tamarin syntax (`msr`): `builtins:`,
    `functions:` with their attributes, and `equations:`. -/
def signatureMsr (builtins : List String) (userFuns : List FunInfo) (userDestrs acNames : List String)
    (userEqs : List (TTerm × TTerm × Syntax)) (convergent : Bool) : String :=
    (if builtins.isEmpty then "" else s!"builtins: {", ".intercalate builtins}\n") ++
    (if userFuns.isEmpty then "" else
      s!"functions: {", ".intercalate (userFuns.map fun f => s!"{f.name}/{f.arity}" ++
        (match f.priv, userDestrs.contains f.name, acNames.contains f.name with
         | true, true, true => "[private,destructor,AC]" | false, true, true => "[destructor,AC]"
         | true, true, _ => "[private,destructor]" | true, false, true => "[private,AC]"
         | true, false, false => "[private]" | false, true, _ => "[destructor]"
         | false, false, true => "[AC]" | false, false, false => ""))}\n") ++
    (if userEqs.isEmpty then "" else
      s!"equations{if convergent then " [convergent]" else ""}: " ++
      s!"{", ".intercalate (userEqs.map fun (a, b, _) => s!"{termMsr a} = {termMsr b}")}\n") ++
    "\n"

end Tamarin.Elab
