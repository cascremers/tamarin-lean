import Tamarin.DSL.TermsAndFormulas
import Tamarin.Signature

/-! Renames user-declared function symbols when their names conflict with built-in symbols. -/

open Lean Elab Command

namespace Tamarin.Elab

/-! ## User symbols with a builtin's name (D72)

  A declared function symbol that has the name of a builtin's symbol is renamed, if the theory
  does not load that builtin and the symbol occurs in an equation that is not a builtin's
  (design document §7.1). This is done for a theory written in Tamarin's spelling (verbatim
  spthy; every file that `spthy2lean` writes is one), before its items are read. A theory in
  the DSL's spelling keeps its names: on a renamed theory the renaming is not
  idempotent (after `sign` became `sign_u`, `verify(sign_u(x, y), x, pk(y)) = true` is no longer
  the builtin's equation), and a theory written by hand in the DSL means what it says. -/

/-- The symbols of the builtins that the label library reads by their builtin meaning. -/
def builtinSymbols : String → List String
  | "symmetric-encryption" | "dest-symmetric-encryption" => ["senc", "sdec"]
  | "asymmetric-encryption" | "dest-asymmetric-encryption" => ["aenc", "adec"]
  | "signing" | "dest-signing" => ["sign", "verify"]
  | "revealing-signing" => ["revealSign", "revealVerify", "getMessage"]
  | "diffie-hellman" => ["exp", "mult", "inv"]
  | "bilinear-pairing" => ["exp", "mult", "inv", "pmult", "em"]
  | _ => []

def allBuiltinSymbols : List String :=
  ["senc", "sdec", "aenc", "adec", "sign", "verify", "revealSign", "revealVerify", "getMessage",
   "exp", "mult", "inv", "pmult", "em"]

/-- A side of an equation of a signature in the form of `canonTerm` below: the variables numbered
    by first occurrence, a constant as its name. -/
partial def canonEquationTerm : Tamarin.Semantics.EquationTerm → StateM (List Nat) String
  | .var n => do
    let vs ← get
    match vs.findIdx? (· == n) with
    | some i => pure s!"v{i}"
    | none =>
      set (vs ++ [n])
      pure s!"v{vs.length}"
  | .app f [] => pure f.text
  | .app f args => do return s!"{f}({",".intercalate (← args.mapM canonEquationTerm)})"

/-- The builtins' equations, with their variables numbered by first occurrence (`canonTerm`):
    those of the builtins' signatures (`Tamarin.Signature.builtin?`). -/
def builtinEqsCanon : List String :=
  let canon (r : Tamarin.Semantics.Equation) : String :=
    let (l, vs) := Id.run ((canonEquationTerm r.lhs).run [])
    let rhs : String := Id.run ((canonEquationTerm r.rhs).run' vs)
    l ++ "=" ++ rhs
  (((Tamarin.Signature.builtinNames.filterMap Tamarin.Signature.builtin?).flatMap (·.rules)).map canon).eraseDups

/-- A term with its variables numbered by first occurrence; `consts` are the nullary symbols. -/
partial def canonTerm (consts : List String) : TTerm → StateM (List String) String
  | .var v => varName (v.sort.pre ++ v.name)
  | .ident s => if consts.contains s then pure s else varName s
  | .pubC s => pure s!"'{s}'"
  | .freshC s => pure s!"~'{s}'"
  | .app f args => do return s!"{f}({",".intercalate (← args.mapM (canonTerm consts))})"
  | .tuple args => do return s!"<{",".intercalate (← args.mapM (canonTerm consts))}>"
  | .exp a b => do return s!"exp({← canonTerm consts a},{← canonTerm consts b})"
  | .letRef r x => pure s!"{r}.{x}"
where
  varName (k : String) : StateM (List String) String := do
    let vs ← get
    match vs.findIdx? (· == k) with
    | some i => pure s!"v{i}"
    | none =>
      set (vs ++ [k])
      pure s!"v{vs.length}"

/-- The function symbols applied in a term; `consts` are the nullary symbols, which Tamarin
    reads a bare name as. -/
partial def appSyms (consts : List String) : TTerm → List String
  | .app f args => f :: args.flatMap (appSyms consts)
  | .tuple args => args.flatMap (appSyms consts)
  | .exp a b => "exp" :: appSyms consts a ++ appSyms consts b
  | .ident s => if consts.contains s then [s] else []
  | _ => []

/-- The names in a text (`[A-Za-z_][A-Za-z0-9_]*`), which a new name must avoid. -/
def textWords (s : String) : Std.HashSet String := Id.run do
  let mut out : Std.HashSet String := {}
  let mut cur := ""
  for c in s.toList do
    if (c.isAlpha && c.toNat < 128) || c == '_' || (c.isDigit && cur != "") then cur := cur.push c
    else
      if cur != "" then out := out.insert cur
      cur := ""
  if cur != "" then out := out.insert cur
  return out

/-- The renamings of D72 for the items of a theory, and those of them that are of nullary
    symbols; `source` is the file's text. -/
def planRenames (items : Array Syntax) (source : String) :
    CommandElabM (List (String × String) × List String) := do
  let mut loaded : List String := []
  let mut declared : List (String × Nat) := []
  let mut eqs : List Syntax := []
  for it in items do
    let k := it.getKind
    if k == ``Tamarin.DSL.iBuiltins then
      for b in it[2].getSepArgs do
        loaded := loaded ++ ["-".intercalate (identStr b[0] :: b[1].getArgs.toList.map (fun p => identStr p[1]))]
    else if k == ``Tamarin.DSL.iFunctions || k == ``Tamarin.DSL.iFunction then
      for d in it[2].getSepArgs do
        declared := (declared.filter (·.1 != identStr d[0])) ++ [(identStr d[0], d[2].isNatLit?.getD 0)]
    else if k == ``Tamarin.DSL.iEquations then
      eqs := eqs ++ it[3].getSepArgs.toList
  let provided := loaded.flatMap builtinSymbols
  let candidates := (declared.map (·.1)).filter (fun f => allBuiltinSymbols.contains f && !provided.contains f)
  if candidates.isEmpty then return ([], [])
  let consts := (declared.filter (·.2 == 0)).map (·.1) ++ [Semantics.BuiltinConstant.signTrue.text]
  let mut clash : List String := []
  for e in eqs do
    let lhs ← parseTerm e[0]
    let rhs ← parseTerm e[2]
    let canon := (do
      let l ← canonTerm consts lhs
      let r ← canonTerm consts rhs
      return l ++ "=" ++ r : StateM (List String) String).run' []
    unless builtinEqsCanon.contains canon do
      clash := clash ++ candidates.filter (fun f => (appSyms consts lhs ++ appSyms consts rhs).contains f)
  let words := textWords source
  let mut renames : List (String × String) := []
  for f in (clash.eraseDups.toArray.qsort (· < ·)).toList do
    let mut new := f ++ "_u"
    while words.contains new || renames.any (·.2 == new) do
      new := new ++ "_u"
    renames := renames ++ [(f, new)]
  return (renames, (renames.map (·.1)).filter fun f => declared.any fun d => d.1 == f && d.2 == 0)

/-- The items with the function symbols renamed: declarations and applications, and the bare
    names of the nullary symbols `nullary`, which Tamarin reads as these symbols. -/
partial def renameFunSyntax (m : List (String × String)) (nullary : List String) (stx : Syntax) : Syntax :=
  match stx with
  | .node info k args =>
    let args := args.map (renameFunSyntax m nullary)
    if (k == ``Tamarin.DSL.tApp || k == ``Tamarin.DSL.tCurly || k == ``Tamarin.DSL.funDecl ||
        (k == ``Tamarin.DSL.tVar && nullary.contains (identStr args[0]!))) && args.size > 0 then
      match m.lookup (identStr args[0]!) with
      | some new => .node info k (args.set! 0 (mkIdentFrom args[0]! (Name.mkSimple new)))
      | none => .node info k args
    else .node info k args
  | _ => stx

end Tamarin.Elab
