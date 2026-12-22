/-
  Pure decidable checks on equational theories (`Equation` lists and `Signature`s), for the
  equivalence proof (`TamarinDyLean`).

  These definitions depend only on `Tamarin.Semantics` (no DyLean types):
  * ground matching and normal-form rewriting (`gmatch`, `Equation.grewrite?`, `rootNf`, `nf`);
  * subterm convergence (`Equation.subtermConvergent`, `Signature.subtermConvergent`, and the
    structurally recursive kernel-evaluable version `Equation.subtermConvergentK`);
  * root stability for equations that are not subterm-convergent (`rulesStable`);
  * confluence checks (`Equation.overlapFree`, `equationsCheck`, `Equation.joinableK`,
    `equationsCheckC`);
  * derived-rule checks (`Signature.derivedFollow`, `Signature.derivedRedexOfStated`).
-/
import Tamarin.Semantics.BuiltinEquationalTheories

set_option linter.unusedSectionVars false

namespace Tamarin

open Semantics

/-! ## Patterns, matching and instantiation on ground terms -/

section Matching

variable {FN PN : Type} [DecidableEq FN] [DecidableEq PN]

/-- A substitution as an association list, as matching (`gmatch`) computes it. Unlike the
    substitutions of the semantics (`Semantics.GSubst`), it binds finitely many variables. -/
abbrev MatchSubst (FN PN : Type) := List (Nat × Semantics.Msg FN PN)

/-- The value that `instEquationTerm` gives an unbound variable. -/
def bot : Semantics.Msg FN PN := .app "⊥" []

/-- The substitution as a function. -/
def MatchSubst.fn (s : MatchSubst FN PN) (n : Nat) : Semantics.Msg FN PN := (s.lookup n).getD bot

mutual
/-- Matching, as `matchEquationTerm` in `Term.lean`, on ground terms. -/
def gmatch : EquationTerm → Semantics.Msg FN PN → MatchSubst FN PN → Option (MatchSubst FN PN)
  | .var n, t, s =>
    match s.lookup n with
    | some t' => if t' = t then some s else none
    | none => some ((n, t) :: s)
  | .app g ps, .app f ts, s => if g = f then gmatchs ps ts s else none
  | .app _ _, _, _ => none
def gmatchs : List EquationTerm → List (Semantics.Msg FN PN) → MatchSubst FN PN → Option (MatchSubst FN PN)
  | [], [], s => some s
  | p :: ps, t :: ts, s => (gmatch p t s).bind (gmatchs ps ts)
  | _, _, _ => none
end

/-- Root rewriting with one rule, as `Equation.rewrite?` in `Term.lean`. -/
def Semantics.Equation.grewrite? (r : Equation) (f : FunctionSymbolName) (args : List (Semantics.Msg FN PN)) : Option (Semantics.Msg FN PN) :=
  match r.lhs with
  | .app g ps => if g = f then (gmatchs ps args []).map (fun s => r.rhs.inst s.fn) else none
  | .var _ => none

/-- Root normalisation with the first matching rule, as `app` in `Term.lean`. -/
def rootNf (R : List Equation) (f : FunctionSymbolName) (args : List (Semantics.Msg FN PN)) : Semantics.Msg FN PN :=
  match R.findSome? (fun r => r.grewrite? f args) with
  | some t => t
  | none => .app f args

/-- The normaliser on ground terms: `app` without `Bytes`. -/
def nf (R : List Equation) : Semantics.Msg FN PN → Semantics.Msg FN PN
  | .app f args => rootNf R f (args.map (fun a => nf R a))
  | t => t

/-! ## Subterm convergence -/

/-- No rule matches at the root of any subterm. -/
def Semantics.Term.noRedex (R : List Equation) : Semantics.Msg FN PN → Bool
  | .app f args => args.all (fun a => Semantics.Term.noRedex R a) && R.all (fun r => (r.grewrite? f args).isNone)
  | _ => true

end Matching

/-- `q.occursIn p`: `q` is `p` or a subpattern of it. -/
def Semantics.EquationTerm.occursIn (q : EquationTerm) : EquationTerm → Bool
  | .var n => decide (q = .var n)
  | .app f ps => decide (q = .app f ps) || ps.any (fun p => EquationTerm.occursIn q p)

/-- Subterm convergence of one rule, as the normaliser needs it: the left-hand side is an
    application, and the right-hand side is one of its variables, a ground term without
    redexes, or a subterm of one of its arguments (Tamarin's subterm convergence,
    `isSubtermConvergentCtxtRule` in `Term/SubtermRule.hs`, with ground right-hand sides in
    normal form; D143). -/
def Semantics.Equation.subtermConvergent (R : List Equation) (r : Equation) : Bool :=
  match r.lhs, r.rhs with
  | .app _ _, .var n => r.lhs.vars.contains n
  | .app _ ps, rhs => rhs.vars.isEmpty && (rhs.inst (fun _ => (bot : Semantics.Msg Empty Empty))).noRedex R ||
      ps.any (fun p => rhs.occursIn p)
  | .var _, _ => false

/-- All rules of the signature are subterm-convergent (decidable, e.g. by `decide`). -/
def Semantics.Signature.subtermConvergent (sig : Signature) : Bool :=
  sig.rules.all (Equation.subtermConvergent sig.rules)

/-! ## Overlap-free confluence check -/

/-- The root symbol of a rule's left-hand side. -/
def Semantics.Equation.head? (r : Equation) : Option FunctionSymbolName :=
  match r.lhs with
  | .app f _ => some f
  | .var _ => none

/-- The root symbols of the left-hand sides (the "defined" symbols). -/
def Semantics.Equation.heads (R : List Equation) : List FunctionSymbolName := R.filterMap Equation.head?

mutual
/-- `p.ctorOnly D`: no function symbol of `p` is in `D`. -/
def Semantics.EquationTerm.ctorOnly (D : List FunctionSymbolName) : EquationTerm → Bool
  | .var _ => true
  | .app f ps => !D.contains f && EquationTerm.ctorOnlys D ps
def Semantics.EquationTerm.ctorOnlys (D : List FunctionSymbolName) : List EquationTerm → Bool
  | [] => true
  | p :: ps => p.ctorOnly D && EquationTerm.ctorOnlys D ps
end

mutual
/-- Two patterns clash: at some position both have a function symbol, and the symbols (or
    their numbers of arguments) differ. Then no term is an instance of both. -/
def Semantics.EquationTerm.clash : EquationTerm → EquationTerm → Bool
  | .app f ps, .app g qs => f != g || EquationTerm.clashs ps qs
  | _, _ => false

/-- Two lists of patterns clash: they have different lengths, or two patterns at the same
    position clash. -/
def Semantics.EquationTerm.clashs : List EquationTerm → List EquationTerm → Bool
  | p :: ps, q :: qs => p.clash q || EquationTerm.clashs ps qs
  | [], [] => false
  | _, _ => true
end

mutual
def Semantics.EquationTerm.occursInK (q : EquationTerm) : EquationTerm → Bool
  | .var n => decide (q = .var n)
  | .app f ps => decide (q = .app f ps) || EquationTerm.occursInKs q ps
def Semantics.EquationTerm.occursInKs (q : EquationTerm) : List EquationTerm → Bool
  | [] => false
  | p :: ps => q.occursInK p || EquationTerm.occursInKs q ps
end

mutual
def Semantics.Term.noRedexK {FN PN : Type} [DecidableEq FN] [DecidableEq PN] (R : List Equation) :
    Semantics.Msg FN PN → Bool
  | .app f args => Semantics.Term.noRedexKs R args && R.all (fun r => (r.grewrite? f args).isNone)
  | _ => true
def Semantics.Term.noRedexKs {FN PN : Type} [DecidableEq FN] [DecidableEq PN] (R : List Equation) :
    List (Semantics.Msg FN PN) → Bool
  | [] => true
  | a :: as => a.noRedexK R && Semantics.Term.noRedexKs R as
end

/-- `Equation.subtermConvergent` with the structurally recursive versions above. -/
def Semantics.Equation.subtermConvergentK (R : List Equation) (r : Equation) : Bool :=
  match r.lhs, r.rhs with
  | .app _ _, .var n => r.lhs.vars.contains n
  | .app _ ps, rhs => rhs.vars.isEmpty && (EquationTerm.inst (fun _ => (bot : Semantics.Msg Empty Empty)) rhs).noRedexK R ||
      ps.any (fun p => rhs.occursInK p)
  | .var _, _ => false

/-- A pattern's variables, frozen as fresh atoms: `p.inst frz` is `p` as a message. -/
def frz : Nat → Semantics.Msg Nat Empty := fun n => .fresh n

/-- `r'.subsumes r`: `r`'s left-hand side is an instance of `r'`'s, and the same instance of
    `r'`'s right-hand side is `r`'s. -/
def Semantics.Equation.subsumes (r' r : Equation) : Bool :=
  match r'.lhs, r.lhs with
  | .app g ps', .app f ps => decide (g = f) &&
      match gmatchs ps' (ps.map (EquationTerm.inst frz)) [] with
      | some s => decide (EquationTerm.inst s.fn r'.rhs = EquationTerm.inst frz r.rhs)
      | none => false
  | _, _ => false

/-- The overlap-free check for one equation of `R`. -/
def Semantics.Equation.overlapFree (R : List Equation) (r : Equation) : Bool :=
  match r.lhs with
  | .app _ ps => ps.all (EquationTerm.ctorOnly (Equation.heads R)) &&
      R.all (fun r' => r'.lhs.clash r.lhs || r'.subsumes r || r.subsumes r')
  | .var _ => false

/-- The check for a list of equations: subterm convergence (`Equation.subtermConvergentK`) and
    `Equation.overlapFree`. The kernel evaluates it (`decide`). -/
def equationsCheck (R : List Equation) : Bool :=
  R.all (Equation.subtermConvergentK R) && R.all (Equation.overlapFree R)

/-! ## Root stability and joinable critical pairs (convergent equations) -/

mutual
/-- Replace the variable `x` by `t`. -/
def Semantics.EquationTerm.subst1 (x : Nat) (t : EquationTerm) : EquationTerm → EquationTerm
  | .var n => if n = x then t else .var n
  | .app f ps => .app f (EquationTerm.subst1s x t ps)
def Semantics.EquationTerm.subst1s (x : Nat) (t : EquationTerm) : List EquationTerm → List EquationTerm
  | [] => []
  | p :: ps => EquationTerm.subst1 x t p :: EquationTerm.subst1s x t ps
end

mutual
/-- The variable `x` occurs in the term. -/
def Semantics.EquationTerm.occursK (x : Nat) : EquationTerm → Bool
  | .var n => n == x
  | .app _ ps => EquationTerm.occursKs x ps
def Semantics.EquationTerm.occursKs (x : Nat) : List EquationTerm → Bool
  | [] => false
  | p :: ps => p.occursK x || EquationTerm.occursKs x ps
end

mutual
/-- Rename the variables: `n` becomes `n + k`. -/
def Semantics.EquationTerm.shiftK (k : Nat) : EquationTerm → EquationTerm
  | .var n => .var (n + k)
  | .app f ps => .app f (EquationTerm.shiftKs k ps)
def Semantics.EquationTerm.shiftKs (k : Nat) : List EquationTerm → List EquationTerm
  | [] => []
  | p :: ps => p.shiftK k :: EquationTerm.shiftKs k ps
end

mutual
/-- A number above all variables of the term. -/
def Semantics.EquationTerm.boundK : EquationTerm → Nat
  | .var n => n + 1
  | .app _ ps => EquationTerm.boundKs ps
def Semantics.EquationTerm.boundKs : List EquationTerm → Nat
  | [] => 0
  | p :: ps => max p.boundK (EquationTerm.boundKs ps)
end

mutual
/-- The subterms of a term that are not variables. -/
def Semantics.EquationTerm.subtermsK : EquationTerm → List EquationTerm
  | .var _ => []
  | .app f ps => .app f ps :: EquationTerm.subtermsKs ps
def Semantics.EquationTerm.subtermsKs : List EquationTerm → List EquationTerm
  | [] => []
  | p :: ps => p.subtermsK ++ EquationTerm.subtermsKs ps
end

/-- The equations between the arguments of two applications of the same symbol, if they have
    the same number of arguments. -/
def Semantics.EquationTerm.zipEqs : List EquationTerm → List EquationTerm → Option (List (EquationTerm × EquationTerm))
  | [], [] => some []
  | p :: ps, q :: qs => (EquationTerm.zipEqs ps qs).map ((p, q) :: ·)
  | _, _ => none

/-- Replace the variable `x` by `t` in a list of equations. -/
def substEqs (x : Nat) (t : EquationTerm) : List (EquationTerm × EquationTerm) → List (EquationTerm × EquationTerm)
  | [] => []
  | e :: es => (EquationTerm.subst1 x t e.1, EquationTerm.subst1 x t e.2) :: substEqs x t es

/-- Solve the equations `es` between terms, carrying the term `l` along. -/
def unifyK : Nat → List (EquationTerm × EquationTerm) → EquationTerm → Option (Option EquationTerm)
  | 0, _, _ => none
  | _ + 1, [], l => some (some l)
  | fuel + 1, (s, t) :: es, l =>
    match s with
    | .var x =>
      match t with
      | .var y =>
        if x = y then unifyK fuel es l
        else unifyK fuel (substEqs x (.var y) es) (EquationTerm.subst1 x (.var y) l)
      | .app g qs =>
        if EquationTerm.occursKs x qs then some none
        else unifyK fuel (substEqs x (.app g qs) es) (EquationTerm.subst1 x (.app g qs) l)
    | .app f ps =>
      match t with
      | .var y =>
        if EquationTerm.occursKs y ps then some none
        else unifyK fuel (substEqs y (.app f ps) es) (EquationTerm.subst1 y (.app f ps) l)
      | .app g qs =>
        if f = g then
          match EquationTerm.zipEqs ps qs with
          | some new => unifyK fuel (new ++ es) l
          | none => some none
        else some none

/-- The term `u` is an instance of the left-hand side of a rule of `R`. -/
def redexRootK (R : List Equation) (u : EquationTerm) : Bool :=
  R.any fun r => (gmatch r.lhs (EquationTerm.inst frz u) []).isSome

/-- An argument of the term has a redex, whatever the values of the variables. -/
def Semantics.EquationTerm.redexArgK (R : List Equation) : EquationTerm → Bool
  | .app _ ps => (EquationTerm.subtermsKs ps).any (redexRootK R)
  | .var _ => false

/-- The bound on the number of steps of a unification. -/
def unifyFuel : Nat := 400

/-- The stability check for the rule `r` of `R`, with the rules `pre` that come before it. -/
def Semantics.Equation.stableK (R pre : List Equation) (r : Equation) : Bool :=
  match r.lhs with
  | .var _ => false
  | .app _ _ =>
    r.rhs.vars.all (fun n => r.lhs.vars.contains n) &&
    r.rhs.subtermsK.all fun q =>
      R.all fun r2 =>
        match unifyK unifyFuel [(q, r2.lhs.shiftK (max r.lhs.boundK r.rhs.boundK))] r.lhs with
        | none => false
        | some none => true
        | some (some l') =>
          pre.any (fun r1 => (gmatch r1.lhs (EquationTerm.inst frz l') []).isSome) || l'.redexArgK R

/-- The check for the rules `rest`, which follow the rules `pre` in `R`. -/
def stableFrom (R : List Equation) : List Equation → List Equation → Bool
  | _, [] => true
  | pre, r :: rest => r.stableK R pre && stableFrom R (pre ++ [r]) rest

/-- **The check for a list of rules**: root rewriting with the first matching rule gives normal
    forms. The kernel evaluates it (`decide`). -/
def rulesStable (R : List Equation) : Bool := stableFrom R [] R

/-- Terms with variables as messages over frozen variables, and back. -/
abbrev M0 := Semantics.Msg Nat Empty

mutual
def unfrz : M0 → EquationTerm
  | .fresh n => .var n
  | .pub e => nomatch e
  | .app f as => .app f (unfrzs as)
def unfrzs : List M0 → List EquationTerm
  | [] => []
  | a :: as => unfrz a :: unfrzs as
end

mutual
/-- All subterms of a term, the term itself included. -/
def subsM : M0 → List M0
  | .app f as => .app f as :: subsMs as
  | m => [m]
def subsMs : List M0 → List M0
  | [] => []
  | a :: as => subsM a ++ subsMs as
end

/-- No instance of the term `t` is an instance of the left-hand side `l`: the two do not unify. -/
def Semantics.EquationTerm.noMatchK (l t : EquationTerm) : Bool :=
  match unifyK unifyFuel [(t, l.shiftK t.boundK)] t with
  | some none => true
  | _ => false

/-- Rewriting at the root of `g(ws)`, a term with variables, with the first rule that matches. -/
def srootK : List Equation → FunctionSymbolName → List M0 → Option M0
  | [], g, ws => some (.app g ws)
  | r :: rs, g, ws =>
    match r.grewrite? g ws with
    | some t => some t
    | none => if EquationTerm.noMatchK r.lhs (unfrz (.app g ws)) then srootK rs g ws else none

mutual
/-- The normaliser `nf` on a term with variables, given terms `K` whose instances are known to
    be irreducible. -/
def snfK (R : List Equation) (K : List M0) : M0 → Option M0
  | .app g ms =>
    if K.contains (.app g ms) then some (.app g ms)
    else match snfKs R K ms with
      | some ws => if K.contains (.app g ws) then some (.app g ws) else srootK R g ws
      | none => none
  | .fresh n => if K.contains (.fresh n) then some (.fresh n) else none
  | .pub e => nomatch e
def snfKs (R : List Equation) (K : List M0) : List M0 → Option (List M0)
  | [] => some []
  | m :: ms =>
    match snfK R K m, snfKs R K ms with
    | some w, some ws => some (w :: ws)
    | _, _ => none
end

/-- The two terms have the same normal form for all irreducible values of the terms `K`. -/
def joinK (R : List Equation) (K : List EquationTerm) (a b : EquationTerm) : Bool :=
  decide (a = b) ||
    match snfK R (subsMs (K.map (EquationTerm.inst frz))) (EquationTerm.inst frz a),
          snfK R (subsMs (K.map (EquationTerm.inst frz))) (EquationTerm.inst frz b) with
    | some u, some w => decide (u = w)
    | _, _ => false

/-- The variables as terms, renamed by `k`. -/
def varsShift (k : Nat) : List Nat → List EquationTerm
  | [] => []
  | n :: ns => .var (n + k) :: varsShift k ns

/-- The check for the critical pair of an instance of two terms `a`, `b`. -/
def cpJoinK (R : List Equation) (k : Nat) (e : EquationTerm × EquationTerm) (a b : EquationTerm) (xs ys : List Nat) : Bool :=
  match unifyK unifyFuel [e] (.app "" (a :: b :: (varsShift 0 xs ++ varsShift k ys))) with
  | none => false
  | some none => true
  | some (some (.app _ (a' :: b' :: K))) => joinK R K a' b'
  | some (some _) => false

/-- **The check for the critical pairs of the rule `r` of `R`.** -/
def Semantics.Equation.joinableK (R : List Equation) (r : Equation) : Bool :=
  match r.lhs with
  | .var _ => false
  | .app f ps =>
    let k := max (EquationTerm.boundKs ps) r.rhs.boundK
    (EquationTerm.subtermsKs ps).all (fun v => R.all fun r3 =>
      cpJoinK R k (v, r3.lhs.shiftK k) (.app f ps) r.rhs (Semantics.Term.varsList ps) r3.lhs.vars) &&
    R.all (fun r2 =>
      cpJoinK R k (.app f ps, r2.lhs.shiftK k) r.rhs (r2.rhs.shiftK k) (Semantics.Term.varsList ps) r2.lhs.vars)

/-- The confluence check for a list of equations with which root rewriting gives normal forms:
    the equations are subterm-convergent or pass `rulesStable`; and either their left-hand
    sides do not overlap, except at the root with an equation that subsumes them
    (`Equation.overlapFree`), or all their critical pairs join (`Equation.joinableK`). The kernel
    evaluates it (`decide`). -/
def equationsCheckC (R : List Equation) : Bool :=
  (R.all (Equation.subtermConvergentK R) || rulesStable R) &&
    (R.all (Equation.overlapFree R) || R.all (Equation.joinableK R))

/-! ## Derived rules checks -/

/-- Rewriting at the root of `g(ws)`, a term with variables, with the first rule that matches. -/
def rwRootK : List Equation → FunctionSymbolName → List (Semantics.Msg Nat Empty) → Semantics.Msg Nat Empty
  | [], g, ws => .app g ws
  | r :: rs, g, ws =>
    match r.grewrite? g ws with
    | some t => t
    | none => rwRootK rs g ws

mutual
/-- One pass of rewriting with the rules `E` over a term with variables: in the arguments first,
    then once at the root. -/
def rwK (E : List Equation) : Semantics.Msg Nat Empty → Semantics.Msg Nat Empty
  | .app g ms => rwRootK E g (rwKs E ms)
  | m => m
def rwKs (E : List Equation) : List (Semantics.Msg Nat Empty) → List (Semantics.Msg Nat Empty)
  | [] => []
  | m :: ms => rwK E m :: rwKs E ms
end

/-- `n` passes of rewriting. -/
def rwPassesK (E : List Equation) : Nat → Semantics.Msg Nat Empty → Semantics.Msg Nat Empty
  | 0, m => m
  | n + 1, m => rwPassesK E n (rwK E m)

/-- The number of passes of the check. A derived rule of the theories of Tamarin's repository
    needs two. -/
def derivedPasses : Nat := 16

/-- **The equation `d` follows from the equations `E`**: rewriting with `E` makes its two sides
    the same term. -/
def Semantics.Equation.followsK (E : List Equation) (d : Equation) : Bool :=
  decide (rwPassesK E derivedPasses (EquationTerm.inst frz d.lhs) = rwPassesK E derivedPasses (EquationTerm.inst frz d.rhs))

/-- **The check for the derived rules of a signature**: every derived rule follows from the
    equations that the theory states. -/
def Semantics.Signature.derivedFollow (sig : Signature) : Bool :=
  sig.derived.all (Equation.followsK sig.stated)

mutual
/-- Does `p` contain a subterm (at the root or below) that is an instance of the left-hand side
    of some rule in `E`? Structurally recursive so the kernel can evaluate it. -/
def hasRedexK (E : List Equation) : EquationTerm → Bool
  | .var _ => false
  | .app g ps =>
    E.any (fun e => (e.grewrite? g (ps.map (EquationTerm.inst frz))).isSome) || hasRedexListK E ps
def hasRedexListK (E : List Equation) : List EquationTerm → Bool
  | [] => false
  | p :: ps => hasRedexK E p || hasRedexListK E ps
end

/-- Every derived rule's left-hand side contains an instance of the left-hand side of a stated
    equation, so `sig.rules` and `sig.stated` have the same normal forms. -/
def Semantics.Signature.derivedRedexOfStated (sig : Signature) : Bool :=
  sig.derived.all fun d => hasRedexK sig.stated d.lhs

end Tamarin
