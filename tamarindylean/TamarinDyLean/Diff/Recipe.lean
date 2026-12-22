/-
  The attacker's recipes in diff mode (design notes `docs/diff-mode.md`, decision D90).

  For a trace property only *what* the attacker knows matters (`Bytes.AttackerKnows`). In an
  equivalence the environment must do *the same thing* on both sides, so its steps are labelled
  by recipes (BDS15, §2): how a message is computed from what the environment has seen. A
  recipe is
  * `out n`: the `n`-th entry of the environment's view (`Diff.viewOf`): what its visible steps
    gave it, in order (its random values, the protocol outputs it received, the elements of
    sums it took apart; D291, D292);
  * `lit l`: a literal (a public name);
  * `app f args`: a public function symbol that is not a destructor applied to recipes
    (Tamarin's construction rules `c_f`, which it has for exactly these symbols, D135, D105);
    the result is normalised, as by the model's attacker (`App.attackerKnows`);
  * `destr f args`: the same application, but it applies only if one of Tamarin's
    deconstruction rules for `f` applies (`destrApplies`): an equation rewrites `f(args)` at
    the root (e.g. `K(sdec(senc(m, k), k)) → K(m)`); for Diffie-Hellman, `d_exp` (the base is
    an exponentiation) and `d_inv` (the argument is an inverse); for exclusive or, `d_xor`
    (the first argument is a sum that shares an element with the second), and the same for a
    user-defined exclusive or (an AC symbol with a unit, D106). Whether a deconstruction
    applies is something the environment observes (BDS15 use Tamarin's deduction rules as the
    environment, §4.3). A destructor (D135) is applied only by `destr`.
  Taking an element of a sum (`d_union`) is not a recipe but a step of the environment
  (`Label.elem`, D291): the side chooses the element, which then joins the view.

  Every value a recipe computes is one the model's attacker knows.
-/
import TamarinDyLean.Semantics.Model

namespace Tamarin.Diff

open Tamarin.Semantics

open DY

/-- How the environment computes a message from what it has seen. -/
inductive Recipe where
  | out (n : Nat)
  | lit (l : ByteArray)
  | app (f : String) (args : List Recipe)
  | destr (f : String) (args : List Recipe)

section Eval

variable [Bytes.Def] [Bytes.Has AppF]
variable [Bytes.Has Literal.BytesPart.Functor] [Bytes.Has Random.BytesPart.Functor]

/-- Some equation of `sig` rewrites `f(args)` at the root. -/
def rewritesAtRoot (sig : Signature) (f : String) (args : List Bytes) : Bool :=
  (sig.rules.findSome? (fun r => r.rewrite? f args)).isSome

/-- The root symbol of a value, if it is an application. -/
def rootSym (b : Bytes) : Option String := (b.view? AppF).map (·.sym)

/-- The environment may take the elements of an `f`-sum: `f` is the multiset union, or a
    user-defined AC symbol with an element destructor (Tamarin's `d_union`, and the
    deconstruction rule of `d(f(x, y)) = x`, D155; as `App.attackerKnows`). -/
def elemSym (sig : Signature) (f : String) : Bool :=
  (sig.multiset && f == "union") || sig.ac.any (fun s => s.name == f && s.elem.isSome)

/-- One of Tamarin's deconstruction rules for `f` applies to `f(args)` (decision D100).
    * Diffie-Hellman: the 45 variants of `d_exp` all have the premise `K↓(x^y)`, so they
      apply iff the base is an exponentiation; `d_inv` (`K↓(inv(x)) → K↓(x)`) iff the
      argument is an inverse. Products have no deconstruction rule.
    * Bilinear pairing (with Diffie-Hellman, as in `Tamarin.app`; D302): the 45 variants of `d_pmult` all have the premise
      `K↓(pmult(x, y))` for the point, so `pmult(s, p)` applies iff the point `p` is itself a
      `pmult` (as `d_exp`'s base); the 27 variants of `d_em` have one or two `K↓` premises, each
      a `pmult` (the other, if any, a `K↑` variable: `bpVariantsIntruder`), so `em(p, q)`
      applies iff `p` or `q` is a `pmult`.
    * Exclusive or: `d_xor` (`K↓(x ⊕ y), K↑(y ⊕ z) → K↓(x ⊕ z)` and `K↓(x ⊕ y), K↑(y) →
      K↓(x)`, modulo AC) iff the first argument is a sum that shares an element with the second.
    * A user-defined exclusive or (an AC symbol `f` with a unit `e` and the equations
      `f(f(x, y), x) = y`, `f(x, x) = e`, `f(x, e) = x`, D154): as `d_xor` (D106). Tamarin's
      deconstruction rule of `f(f(x, y), x) = y` needs the second argument's elements among
      the first's; sharing one element is weaker, so the environment observes at least as
      much. A user-defined AC symbol without a unit has no deconstruction rule of its own
      (its elements are taken by the environment's `elem` step), and no equation has it at the
      root (D154).
    * Other symbols: an equation rewrites `f(args)` at the root (`rewritesAtRoot`); for
      `[convergent]` equations, `sig.rules` also holds their derived rules (D143), which are
      instances of the equations, so this is the same test.
    (Tamarin: `Theory/Tools/IntruderRules.hs`; `tamarin-prover variants` prints the DH and
    bilinear-pairing rules.) -/
def destrApplies (sig : Signature) (f : String) (args : List Bytes) : Bool :=
  if sig.dh && f = "exp" then
    match args with
    | [x, _] => rootSym x == some "exp"
    | _ => false
  else if sig.dh && f = "inv" then
    match args with
    | [x] => rootSym x == some "inv"
    | _ => false
  else if sig.dh && sig.bp && f = "pmult" then
    match args with
    | [_, p] => rootSym p == some "pmult"
    | _ => false
  else if sig.dh && sig.bp && f = "em" then
    match args with
    | [p, q] => rootSym p == some "pmult" || rootSym q == some "pmult"
    | _ => false
  else if sig.xor && f = "xor" then
    match args with
    | [x, y] => rootSym x == some "xor" && (xorArgs x).any (fun a => decide (a ∈ xorArgs y))
    | _ => false
  else match sig.acSym? f with
    | some s =>
      s.unit.isSome &&
        match args with
        | [x, y] => rootSym x == some s.name && (acArgs s x).any (fun a => decide (a ∈ acArgs s y))
        | _ => false
    | none => rewritesAtRoot sig f args

/-- Without Diffie-Hellman, exclusive or and user-defined AC symbols, a deconstruction applies
    iff an equation rewrites at the root. (Bilinear pairing comes with Diffie-Hellman: its cases
    are guarded by `sig.dh && sig.bp`, as `Tamarin.app` normalises `pmult` and `em` only then.) -/
theorem destrApplies_eq (sig : Signature) (hdh : sig.dh = false) (hxor : sig.xor = false)
    (f : String) (args : List Bytes) (hac : sig.ac = [] := by rfl) :
    destrApplies sig f args = rewritesAtRoot sig f args := by
  simp [destrApplies, hdh, hxor, hac]

mutual
/-- The value of a recipe, given the messages `fr` the environment has seen; `none` if the
    recipe does not apply (no such message, a private symbol, a deconstruction whose equation
    does not apply). -/
def Recipe.eval (sig : Signature) (fr : List Bytes) : Recipe → Option Bytes
  | .out n => fr[n]?
  | .lit l => some (Literal.literalToBytes l)
  | .app f args =>
    if sig.isPublic f args.length && !sig.destructors.contains f then
      match Recipe.evalList sig fr args with
      | some bs => some (Tamarin.app sig f bs)
      | none => none
    else none
  | .destr f args =>
    if sig.isPublic f args.length then
      match Recipe.evalList sig fr args with
      | some bs => if destrApplies sig f bs then some (Tamarin.app sig f bs) else none
      | none => none
    else none

/-- The values of a list of recipes, if all apply. -/
def Recipe.evalList (sig : Signature) (fr : List Bytes) : List Recipe → Option (List Bytes)
  | [] => some []
  | r :: rs =>
    match Recipe.eval sig fr r, Recipe.evalList sig fr rs with
    | some b, some bs => some (b :: bs)
    | _, _ => none
end

end Eval

end Tamarin.Diff
