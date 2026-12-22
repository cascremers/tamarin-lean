/-
  Equations that are not subterm-convergent (`equations [convergent]:`, decision D143).

  Tamarin orients every equation from left to right and normalises with the resulting
  rewrite system (Maude's `red`, `Term/Maude/Parser.hs`: `eq l = r [variant]`). The system
  must be convergent and have the finite variant property; Tamarin checks neither, it only
  warns when an equation is not subterm-convergent (the right-hand side is neither ground nor
  a subterm of the left-hand side), and `[convergent]` silences the warning.

  `app` (`Term.lean`) rewrites once at the root, with the first rule whose left-hand side
  matches the arguments (which are in normal form), and builds the instantiated right-hand
  side from raw nodes, without normalising it again. That is the normal form when the
  right-hand side is a variable, a subterm of the left-hand side or a ground normal form.
  For other equations it need not be:

    comb(pdec(c, k1), pdec(c, k2)) = dec(c, plus(k1, k2)),   dec(enc(m, pk(k)), k) = m

  give `comb(pdec(enc(m, pk(plus(a, b))), a), pdec(enc(m, pk(plus(a, b))), b))` the normal
  form `m`, two steps away. Instead of changing `app`, the DSL adds *derived rules* in
  front of such an equation: instances `lμ → r'` of it, with `r'` the normal form of
  `rμ`, for every way in which a subterm of the right-hand side can become a redex. Then
  root rewriting with the first matching rule gives normal forms again.

  `derivedRules R e` computes them by narrowing the right-hand side `r` of `e = (l → r)`:
  for each non-variable position `p` of `r` and each rule `l₂ → r₂` of `R` whose left-hand
  side unifies with `r|p` (most general unifier `μ`), the instance `lμ → (rμ)[r₂μ]_p`
  (right-hand side normalised as a pattern, its variables taken as constants) is refined in
  the same way, recursively; its refinements come first, then the instance itself. An
  instance whose left-hand side has a reducible argument for every value of its variables is
  dropped: it never matches arguments in normal form.

  Why root rewriting is then complete: let `f(args)` (arguments in normal form) match the
  first rule `l → r` of the list with `σ`. If `rσ` had a redex, it would not be below a
  variable (the values of variables are subterms of the arguments), so it is at a
  non-variable position `p` of `r`, and `r|pσ = l₂τ` for a rule `l₂ → r₂`. Then `μ` exists
  and `σ ∪ τ` is an instance of it, so `f(args)` is an instance of `lμ`: either `lμ` was
  dropped, and then an argument of `f(args)` would be reducible, or `lμ` is (up to the names
  of variables) the left-hand side of a rule before `l → r`, which `f(args)` matches. Both contradict the choice of `l → r`.
  Every refinement is a consequence of the equations (`lμ →* r'`), so the rules decide the
  same equational theory.

  Narrowing need not terminate (for rewrite systems without the finite variant property it
  does not); `derivedRules` gives up beyond a depth and a number of rules, and the trace
  theory then retains the original equation without these optimisations. For the convergent
  theories of Tamarin's repository the depth is at most one.

  This is meta-level code: the DSL runs it while elaborating a theory and writes the derived
  rules into the signature as data (`Signature.derived`). Nothing in the model depends on it
  being correct beyond those rules; the converter tests the normaliser against Maude with the
  theory's own equations (`spthy2lean normtest`).
-/
import Tamarin.Signature

namespace Tamarin.Convergent

open Tamarin Tamarin.Semantics

/-- The variables of a pattern, in order of first occurrence. -/
partial def vars : EquationTerm → List Nat
  | .var n => [n]
  | .app _ ps => ps.foldl (fun acc p => acc ++ (vars p).filter (!acc.contains ·)) []

partial def maxVar : EquationTerm → Nat
  | .var n => n
  | .app _ ps => ps.foldl (fun m p => max m (maxVar p)) 0

/-- Rename the variables apart: `n ↦ n + k`. -/
partial def shift (k : Nat) : EquationTerm → EquationTerm
  | .var n => .var (n + k)
  | .app f ps => .app f (ps.map (shift k))

abbrev PSubst := List (Nat × EquationTerm)

/-- Apply a substitution once (the values are not substituted again). -/
partial def inst (σ : PSubst) : EquationTerm → EquationTerm
  | .var n => (σ.lookup n).getD (.var n)
  | .app f ps => .app f (ps.map (inst σ))

/-- Apply a triangular substitution (a unifier) completely. -/
partial def subst (σ : PSubst) : EquationTerm → EquationTerm
  | .var n => match σ.lookup n with
    | some t => subst σ t
    | none => .var n
  | .app f ps => .app f (ps.map (subst σ))

partial def occurs (n : Nat) : EquationTerm → Bool
  | .var m => n == m
  | .app _ ps => ps.any (occurs n)

mutual
/-- A most general unifier extending `σ` (triangular), if there is one. -/
partial def unify (s t : EquationTerm) (σ : PSubst) : Option PSubst :=
  match subst σ s, subst σ t with
  | .var n, .var m => if n == m then some σ else some ((n, .var m) :: σ)
  | .var n, t => if occurs n t then none else some ((n, t) :: σ)
  | s, .var m => if occurs m s then none else some ((m, s) :: σ)
  | .app f ps, .app g qs =>
    if f == g && ps.length == qs.length then unifyList (ps.zip qs) σ else none

partial def unifyList : List (EquationTerm × EquationTerm) → PSubst → Option PSubst
  | [], σ => some σ
  | (s, t) :: rest, σ => (unify s t σ).bind (unifyList rest)
end

mutual
/-- Matching of the pattern `p` against `t`, whose variables are constants. -/
partial def matchP (p t : EquationTerm) (σ : PSubst) : Option PSubst :=
  match p, t with
  | .var n, t => match σ.lookup n with
    | some u => if u == t then some σ else none
    | none => some ((n, t) :: σ)
  | .app f ps, .app g ts =>
    if f == g && ps.length == ts.length then matchList (ps.zip ts) σ else none
  | .app .., .var _ => none

partial def matchList : List (EquationTerm × EquationTerm) → PSubst → Option PSubst
  | [], σ => some σ
  | (p, t) :: rest, σ => (matchP p t σ).bind (matchList rest)
end

/-- The paths of the non-variable subterms of a pattern (the root first). -/
partial def positions : EquationTerm → List (List Nat)
  | .var _ => []
  | .app _ ps => [] :: (ps.zipIdx.flatMap fun (p, i) => (positions p).map (i :: ·))

partial def atPos : EquationTerm → List Nat → EquationTerm
  | t, [] => t
  | .app _ ps, i :: path => atPos (ps.getD i (.var 0)) path
  | t, _ => t

partial def replaceAt : EquationTerm → List Nat → EquationTerm → EquationTerm
  | _, [], u => u
  | .app f ps, i :: path, u =>
    .app f (ps.zipIdx.map fun (p, j) => if j == i then replaceAt p path u else p)
  | t, _, _ => t

/-- Some rule's left-hand side matches the pattern at its root. -/
def redexAt (R : List Equation) (t : EquationTerm) : Bool :=
  R.any fun r => (matchP r.lhs t []).isSome

/-- Some non-variable subterm of the pattern is a redex, whatever its variables are. -/
partial def reducible (R : List Equation) : EquationTerm → Bool
  | .var _ => false
  | t@(.app _ ps) => redexAt R t || ps.any (reducible R)

/-- Innermost normal form of a pattern, with its variables taken as constants. Count
    visited nodes, since a single rewrite can duplicate the entire previous argument. -/
partial def norm (R : List Equation) (fuel : Nat) (t : EquationTerm) : Except String (Nat × EquationTerm) := do
  if fuel == 0 then throw "pattern normalisation exceeded its budget"
  match t with
  | .var n => return (fuel - 1, .var n)
  | .app f ps =>
    let mut fuel := fuel - 1
    let mut args : List EquationTerm := []
    for p in ps do
      let (k, a) ← norm R fuel p
      fuel := k
      args := args ++ [a]
    let t := Semantics.Term.app f args
    match R.findSome? (fun r => (matchP r.lhs t []).map (fun σ => inst σ r.rhs)) with
    | some u => norm R fuel u
    | none => return (fuel, t)

/-- Variables renumbered by first occurrence in the left-hand side. -/
def canon (r : Equation) : Equation :=
  let vs := vars r.lhs ++ (vars r.rhs).filter (!(vars r.lhs).contains ·)
  let σ : PSubst := vs.zipIdx.map fun (v, i) => (v, .var i)
  ⟨inst σ r.lhs, inst σ r.rhs⟩

/-- Same rule up to the names of variables. -/
def sameRule (r s : Equation) : Bool :=
  canon r == canon s

/-- The refinements of the rule `l → r` (see the module comment), most specific first, and
    finally `l → r'` with `r'` the normal form of `r`. -/
partial def refine (R : List Equation) (depth : Nat) (budget : Nat) (rule : Equation) :
    Except String (List Equation) := do
  let (_, r) ← norm R 1000 rule.rhs
  let l := rule.lhs
  let k := max (maxVar l) (maxVar r) + 1
  let mut kids : List Equation := []
  let mut seen : List EquationTerm := []
  for p in positions r do
    for r2 in R do
      let l2 := shift k r2.lhs
      match unify (atPos r p) l2 [] with
      | none => pure ()
      | some μ =>
        let l' := subst μ l
        -- An instance with a reducible argument never matches normal arguments.
        let reducibleArg := match l' with
          | .app _ args => args.any (reducible R)
          | .var _ => true
        if reducibleArg then continue
        if seen.any (fun s => (matchP s l' []).isSome && (matchP l' s []).isSome) then continue
        if depth == 0 then
          throw s!"the right-hand side `{r.spthy}` of `{l.spthy} = {rule.rhs.spthy}` can be narrowed too often"
        seen := seen ++ [l']
        let r' := subst μ (replaceAt r p (shift k r2.rhs))
        kids := kids ++ (← refine R (depth - 1) budget ⟨l', r'⟩)
        if kids.length > budget then
          throw s!"`{l.spthy} = {rule.rhs.spthy}` needs more than {budget} derived rules"
  return kids ++ [canon ⟨l, r⟩]

/-- The derived rules for the equation `e` in the rewrite system `R` (all rules of the
    signature, `e` included): its refinements, and `e` with its right-hand side normalised if
    that differs. They go in front of `e`. -/
def derivedRules (R : List Equation) (e : Equation) (depth : Nat := 6) (budget : Nat := 64) :
    Except String (List Equation) := do
  let rs ← refine R depth budget e
  return rs.filter (!sameRule · e)

/-- Tamarin's subterm convergence of one equation (`isSubtermConvergentCtxtRule`,
    `Term/SubtermRule.hs`): the right-hand side is ground or a subterm of the left-hand side. -/
partial def subtermRule (e : Equation) : Bool :=
  (vars e.rhs).isEmpty || occursIn e.rhs e.lhs
where
  occursIn (s : EquationTerm) : EquationTerm → Bool
    | t@(.var _) => s == t
    | t@(.app _ ps) => s == t || ps.any (occursIn s)

/-- A pattern as Lean source text (as the DSL writes equations). -/
partial def leanText : EquationTerm → String
  | .var n => s!"(Tamarin.Semantics.Term.var {n})"
  | .app f ps => s!"(Tamarin.Semantics.Term.app {f.text.quote} [{", ".intercalate (ps.map leanText)}])"

end Tamarin.Convergent
