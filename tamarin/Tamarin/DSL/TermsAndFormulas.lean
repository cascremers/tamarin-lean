import Tamarin.DSL.SyntaxTree

/-! Implements substitution, analysis, and Tamarin-syntax printing for the DSL’s terms and formulas. -/

open Lean Elab Command

namespace Tamarin.Elab

/-! ## Terms and formulas: variables, names, substitution -/

/-- Tamarin reserves the symbol `diff` (two arguments) for the bi-systems of diff mode. -/
partial def TTerm.hasDiff : TTerm → Bool
  | .app f args => (f == "diff" && args.length == 2) || args.any TTerm.hasDiff
  | .tuple ts => ts.any TTerm.hasDiff
  | .exp a b => a.hasDiff || b.hasDiff
  | _ => false

/-- The term contains `%1` or `%+`. -/
partial def mentionsNat : TTerm → Bool
  | .app f args => f == "%1" || f == "%+" || args.any mentionsNat
  | .tuple ts => ts.any mentionsNat
  | .exp a b => mentionsNat a || mentionsNat b
  | _ => false

partial def substIdents (σ : List (String × TTerm)) : TTerm → TTerm
  | .ident s => (σ.lookup s).getD (.ident s)
  | .app f args => .app f (args.map (substIdents σ))
  | .tuple ts => .tuple (ts.map (substIdents σ))
  | .exp a b => .exp (substIdents σ a) (substIdents σ b)
  | t => t

partial def substTermVars (σ : List (TVar × TTerm)) : TTerm → TTerm
  | .var v => match σ.find? (·.1 == v) with
    | some (_, t) => t
    | none => .var v
  | .ident s => match σ.find? (fun p => p.1.name == s && p.1.sort == .msg) with
    | some (_, t) => t
    | none => .ident s
  | .app f args => .app f (args.map (substTermVars σ))
  | .tuple ts => .tuple (ts.map (substTermVars σ))
  | .exp a b => .exp (substTermVars σ a) (substTermVars σ b)
  | t => t

/-- The timepoint that a timepoint parameter is replaced with (predicates may take
    timepoints, as in `Exists(#t)`). -/
def substTime (σ : List (TVar × TTerm)) (t : String) : String :=
  match σ.find? (fun p => p.1.name == t && p.1.sort == .time) with
  | some (_, .var v) => v.name
  | some (_, .ident s) => s
  | _ => t

/-- The names in a term: variables of any sort and unresolved identifiers. -/
partial def termNames : TTerm → List String
  | .var v => [v.name]
  | .ident s => [s]
  | .app _ args | .tuple args => args.flatMap termNames
  | .exp a b => termNames a ++ termNames b
  | _ => []

/-- The names in a formula: variables, binders and timepoints. -/
partial def formNames : TForm → List String
  | .action f t => f.args.flatMap termNames ++ [t]
  | .pred f => f.args.flatMap termNames
  | .eq a b | .subterm a b => termNames a ++ termNames b
  | .teq i j | .tless i j => [i, j]
  | .last i => [i]
  | .not φ => formNames φ
  | .and φ ψ | .or φ ψ | .imp φ ψ | .iff φ ψ => formNames φ ++ formNames ψ
  | .all vs φ | .ex vs φ => vs.map (·.name) ++ formNames φ
  | _ => []

/-- A formula mentions `diff(l, r)`. -/
partial def TForm.hasDiff : TForm → Bool
  | .action f _ | .pred f => f.args.any TTerm.hasDiff
  | .eq a b | .subterm a b => a.hasDiff || b.hasDiff
  | .not φ => φ.hasDiff
  | .and φ ψ | .or φ ψ | .imp φ ψ | .iff φ ψ => φ.hasDiff || ψ.hasDiff
  | .all _ φ | .ex _ φ => φ.hasDiff
  | _ => false

/-- The formula has an atom `s << t`. -/
partial def TForm.hasSubterm : TForm → Bool
  | .subterm .. => true
  | .not φ => φ.hasSubterm
  | .and φ ψ | .or φ ψ | .imp φ ψ | .iff φ ψ => φ.hasSubterm || ψ.hasSubterm
  | .all _ φ | .ex _ φ => φ.hasSubterm
  | _ => false

/-- A rule mentions `diff(l, r)` (macros not yet expanded). -/
def TRule.hasDiff (r : TRule) : Bool :=
  r.lets.any (·.2.hasDiff) || (r.prems ++ r.concs).any (·.args.any TTerm.hasDiff) ||
    r.acts.any fun
      | .fact f => f.args.any TTerm.hasDiff
      | .restrict φ => φ.hasDiff

/-- A name `base.k` (Tamarin's indexed variables) that is not in `avoid`. -/
partial def freshName (avoid : List String) (base : String) (k : Nat := 1) : String :=
  if avoid.contains s!"{base}.{k}" then freshName avoid base (k + 1) else s!"{base}.{k}"

/-- Substitute predicate parameters, avoiding capture: a binder drops the substitution of
    the parameter it rebinds (same name and sort), and is renamed if it would capture a
    variable of a substituted argument (as Tamarin freshens bound variables). -/
partial def substForm (σ : List (TVar × TTerm)) : TForm → TForm
  | .action f t => .action { f with args := f.args.map (substTermVars σ) } (substTime σ t)
  | .teq i j => .teq (substTime σ i) (substTime σ j)
  | .tless i j => .tless (substTime σ i) (substTime σ j)
  | .last i => .last (substTime σ i)
  | .pred f => .pred { f with args := f.args.map (substTermVars σ) }
  | .eq a b => .eq (substTermVars σ a) (substTermVars σ b)
  | .subterm a b => .subterm (substTermVars σ a) (substTermVars σ b)
  | .not φ => .not (substForm σ φ)
  | .and φ ψ => .and (substForm σ φ) (substForm σ ψ)
  | .or φ ψ => .or (substForm σ φ) (substForm σ ψ)
  | .imp φ ψ => .imp (substForm σ φ) (substForm σ ψ)
  | .iff φ ψ => .iff (substForm σ φ) (substForm σ ψ)
  | .all vs φ => let (vs', φ') := rebind σ vs φ; .all vs' φ'
  | .ex vs φ => let (vs', φ') := rebind σ vs φ; .ex vs' φ'
  | φ => φ
where
  rebind (σ : List (TVar × TTerm)) (vs : List TVar) (φ : TForm) : List TVar × TForm := Id.run do
    let σ := σ.filter (fun p => !vs.contains p.1)
    let used := σ.flatMap (fun p => termNames p.2)
    let mut avoid := used ++ formNames φ ++ σ.map (·.1.name)
    let mut vs' : List TVar := []
    let mut body := φ
    for v in vs do
      if used.contains v.name then
        let base := (v.name.splitOn ".").headD v.name
        let n' := freshName avoid base
        avoid := n' :: avoid
        let v' : TVar := ⟨n', v.sort⟩
        body := substForm [(v, .var v')] body
        vs' := vs' ++ [v']
      else vs' := vs' ++ [v]
    return (vs', substForm σ body)

/-- The function symbols of a (resolved) term. -/
partial def termSyms : TTerm → List String
  | .app f args => f :: args.flatMap termSyms
  | .tuple ts => "pair" :: ts.flatMap termSyms
  | .exp a b => "exp" :: termSyms a ++ termSyms b
  | _ => []

/-- Variables of a (resolved) term, in order of first occurrence. -/
partial def termVars : TTerm → List TVar
  | .var v => [v]
  | .app _ args | .tuple args => args.flatMap termVars
  | .exp a b => termVars a ++ termVars b
  | _ => []

/-- The variables below a symbol whose normal form does not determine its arguments (`nf`:
    the multiset union and the Diffie-Hellman symbols, `TamarinDyLean.nfSym`; decision D71). -/
partial def termNFVars (nf : String → Bool) : TTerm → List TVar
  | .app f args => if nf f then args.flatMap termVars else args.flatMap (termNFVars nf)
  | .tuple ts => ts.flatMap (termNFVars nf)
  | .exp a b => termVars a ++ termVars b
  | _ => []

/-- The variables below an `nf` symbol in a formula (`Tamarin.Semantics.Formula.nfVars`, D71). -/
partial def formNFVars (nf : String → Bool) : TForm → List TVar
  | .action f _ | .pred f => f.args.flatMap (termNFVars nf)
  | .eq a b | .subterm a b => termNFVars nf a ++ termNFVars nf b
  | .not φ | .all _ φ | .ex _ φ => formNFVars nf φ
  | .and φ ψ | .or φ ψ | .imp φ ψ | .iff φ ψ => formNFVars nf φ ++ formNFVars nf ψ
  | _ => []

/-! ## Formulas: what they use, and whether they can be translated -/

def dedup (vs : List TVar) : List TVar :=
  vs.foldl (fun acc v => if acc.contains v then acc else acc ++ [v]) []

/-- Atoms that cannot be translated: Tamarin's internal `KU` and `KD` (D15), and `last`
    (D21; design document §14: Tamarin's trace positions without actions have no
    counterpart, and Tamarin itself warns about `last`). `<<` is supported since v2. -/
partial def unsupportedAtoms : TForm → List String
  | .action f t => if f.name == "KU" || f.name == "KD" then [s!"{f.name}(…) @ #{t}"] else []
  | .last t => [s!"last(#{t})"]
  | .not φ | .all _ φ | .ex _ φ => unsupportedAtoms φ
  | .and φ ψ | .or φ ψ | .imp φ ψ | .iff φ ψ => unsupportedAtoms φ ++ unsupportedAtoms ψ
  | _ => []

/-- No existential quantifier in negation normal form (`pos`: the polarity), and no `last`
    or unexpanded predicate. -/
partial def TForm.noEx (pos : Bool) : TForm → Bool
  | .last _ | .pred _ => false
  | .not φ => φ.noEx (!pos)
  | .and φ ψ | .or φ ψ => φ.noEx pos && ψ.noEx pos
  | .imp φ ψ => φ.noEx (!pos) && ψ.noEx pos
  | .iff φ ψ => φ.noEx pos && φ.noEx (!pos) && ψ.noEx pos && ψ.noEx (!pos)
  | .all _ φ => pos && φ.noEx pos
  | .ex _ φ => !pos && φ.noEx pos
  | _ => true

/-- A safety formula in Tamarin's sense (`isSafetyFormula`, `Theory/Constraint/System/Guarded.hs`):
    its guarded normal form has no existential quantifier and no `last` atom. A trace that
    violates it can never be extended to one that satisfies it. Diff mode allows only safety
    restrictions (decision D101). -/
def TForm.isSafety (φ : TForm) : Bool := φ.noEx true

/-- The name of an action in the generated `Action` type. Tamarin keeps the `!` of a
    persistent action: `!F` and `F` are different action facts, so they are different
    constructors (`«!F»` and `F`; Tamarin names contain no `!`). -/
def actName (f : TFact) : String := (if f.persistent then "!" else "") ++ f.name

/-- An action's name without the `!`. -/
def baseName (a : String) : String := if a.startsWith "!" then String.ofList (a.toList.drop 1) else a

/-- Action facts used in a formula (name, arity), excluding `K`. -/
partial def formActions : TForm → List (String × Nat)
  | .action f _ => if f.name == "K" then [] else [(actName f, f.args.length)]
  | .not φ | .all _ φ | .ex _ φ => formActions φ
  | .and φ ψ | .or φ ψ | .imp φ ψ | .iff φ ψ => formActions φ ++ formActions ψ
  | _ => []

/-- Actions of a formula that are Tamarin-internal in diff mode: `DiffIntr<rule>` and
    `DiffProto<rule>` mark the instances of the attacker's and the protocol's rules in
    Tamarin's diff-mode systems (`DiffIntrEquality` the equality test). -/
def diffInternalActions (φ : TForm) : List String :=
  ((formActions φ).map (·.1)).filter fun a => a.startsWith "DiffIntr" || a.startsWith "DiffProto"

/-! ## Printing in Tamarin syntax (for `#tamarin_msr`) -/

partial def termMsr : TTerm → String
  | .var v => v.sort.pre ++ v.name
  | .ident s => s
  | .pubC s => s!"'{s}'"
  | .freshC s => s!"~'{s}'"
  | .app f [] => f
  | .app "union" [a, b] => s!"({termMsr a} ++ {termMsr b})"
  | .app "exp" [a, b] => s!"({termMsr a})^({termMsr b})"
  | .app "mult" [a, b] => s!"({termMsr a} * {termMsr b})"
  | .app "xor" [a, b] => s!"({termMsr a} ⊕ {termMsr b})"
  | .app "%+" [a, b] => s!"({termMsr a} %+ {termMsr b})"
  | .app f args => s!"{f}({", ".intercalate (args.map termMsr)})"
  | .tuple ts => s!"<{", ".intercalate (ts.map termMsr)}>"
  | .exp a b => s!"{termMsr a}^{termMsr b}"
  | .letRef _ n => n

def factMsr (f : TFact) : String :=
  (if f.persistent then "!" else "") ++ f.name ++ "(" ++ ", ".intercalate (f.args.map termMsr) ++ ")"

partial def formMsr : TForm → String
  | .tru => "T" | .fls => "F"
  | .action f t => s!"{factMsr f} @ #{t}"
  | .pred f => factMsr f
  | .eq a b => s!"{termMsr a} = {termMsr b}"
  | .teq i j => s!"#{i} = #{j}"
  | .tless i j => s!"#{i} < #{j}"
  | .last i => s!"last(#{i})"
  | .subterm a b => s!"{termMsr a} << {termMsr b}"
  | .not φ => s!"not({formMsr φ})"
  | .and φ ψ => s!"({formMsr φ}) & ({formMsr ψ})"
  | .or φ ψ => s!"({formMsr φ}) | ({formMsr ψ})"
  | .imp φ ψ => s!"({formMsr φ}) ==> ({formMsr ψ})"
  | .iff φ ψ => s!"({formMsr φ}) <=> ({formMsr ψ})"
  | .all vs φ => s!"All {" ".intercalate (vs.map fun v => v.sort.pre ++ v.name)}. {formMsr φ}"
  | .ex vs φ => s!"Ex {" ".intercalate (vs.map fun v => v.sort.pre ++ v.name)}. {formMsr φ}"

/-! ## Lists and names in the generated Lean text -/

def bracketList (xs : List String) : String := "[" ++ ", ".intercalate xs ++ "]"

/-- A list as a pattern: `[x1, …, xn]`, or `x1 :: … :: xn :: []` for more than 32 elements,
    where Lean's list notation expands to `%[…]`, which is not a pattern (`Init/Data/List/Notation.lean`:
    a literal of 64 or more syntax elements, items and commas, is a tree literal). TLS 1.3 with
    extended key update has a fact with 33 arguments. -/
def listPattern (xs : List String) : String :=
  if xs.length ≤ 32 then bracketList xs else " :: ".intercalate xs ++ " :: []"

def indexOf? (xs : List TVar) (v : TVar) : Option Nat :=
  go xs 0
where
  go : List TVar → Nat → Option Nat
    | [], _ => none
    | x :: rest, i => if x == v then some i else go rest (i + 1)

/-- The suffix that tells apart, in Lean names, a Tamarin name that occurs with several sorts
    (`x_pub`, `x_fresh`, `x_msg`, `x_nat`, `x_t`): in the fields of a rule's variables
    (`ruleCode`) and in the binders of a formula (`binderName`). -/
def VSort.suffix : VSort → String
  | .pub => "pub" | .fresh => "fresh" | .time => "t" | .nat => "nat" | .msg => "msg"

def isIdentLike (s : String) : Bool :=
  !s.isEmpty && (s.front.isAlpha || s.front == '_') &&
    s.all (fun c => c.isAlphanum || c == '_' || c == '\'')

/-- A Lean identifier for a Tamarin name (escaped if it is a keyword). -/
def esc (s : String) : CommandElabM String := do
  let tokens := Parser.getTokenTable (← getEnv)
  if isIdentLike s && (tokens.find? s).isNone then return s else return s!"«{s}»"

end Tamarin.Elab
