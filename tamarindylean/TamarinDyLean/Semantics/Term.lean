import TamarinShared.Common
/-
  Tamarin messages inside DyLean's `Bytes`: what a term of a translated theory means.

  A Tamarin message is a ground term modulo the theory's equations. Here it is a value of
  DyLean's type `Bytes`, one of
  * a public constant (`'c'`, the value of `$A`)   -- DyLean's `Literal` module (`pub`, `isPub`),
  * a fresh value (the value of `~n`)           -- DyLean's `Random` module (`freshValue`, `isFresh`),
  * a function application `f(t₁, …, tₙ)`      -- the generic module `AppF` defined here (`node`).
  A natural number (builtin `natural-numbers`) is a DyLean literal with a reserved spelling
  (`Semantics/Naturals.lean`).

  Tamarin computes with terms in normal form modulo AC (`norm'` in `Term/Rewriting/Norm.hs`,
  which asks Maude to reduce a term with the theory's rewrite rules). Here a message *is* its
  normal form: a translated theory builds every term with the normalising constructor
  `app sig f args`, which takes arguments in normal form and returns the normal form of
  `f(args)`. So Tamarin's equality modulo the equations is Lean's `=` on `Bytes`.

  What the file defines, in reading order.
  1. `AppF`: the node `f(args)` as a part of DyLean's `Bytes`.
  2. The imported signature data (`Tamarin/Semantics/Signature.lean`, `Signature`): the function symbols with arity and
     `[private]` (`FunSym`; Tamarin's `functions:`), the equations as rewrite rules
     `lhs → rhs` over patterns (`EquationTerm`, `Equation`; Tamarin's `equations:`, oriented from left to
     right as Tamarin orients them), a flag for each builtin whose equations are not data
     (`multiset`, `dh`, `xor`, `nat`, `bp`), the destructors, and the user-defined AC symbols
     (`ACSym`). `Signature.builtin?` gives the signature of each supported builtin (Tamarin's
     `Term/Builtin/Signature.hs` and `Term/Builtin/Rules.hs`); `Signature.merge` joins
     signatures; `Signature.spthy` prints a signature back in Tamarin's syntax.
  3. One rewrite step at the root: `node` (the node `f(args)` as it is), `matchEquationTerm` (matching a
     left-hand side), `instEquationTerm` (the instance of a right-hand side), `Equation.rewrite?`.
  4. The normal forms of the symbols that Tamarin treats modulo AC: `mkUnion` (the multiset
     union), `mkXor` (exclusive or), `mkAC` (user-defined AC symbols), `dhApp` with `mkMult`,
     `mkInv`, `mkExp` (Diffie-Hellman), `bpApp` with `mkPMult`, `mkEm` (bilinear pairing).
     Each is described where it is defined, with Tamarin's rules for it.
  5. `app`, the normalising constructor (see below), and Tamarin's tuples (`tuple`).
  6. `Signature.canApply`: which function applications the attacker may build (Tamarin's
     construction and deconstruction rules, `Theory/Tools/IntruderRules.hs`).
  7. `IsNormal sig b`: `b` is a message of the theory, that is, built from literals and fresh
     values with `app` and the theory's symbols. Other values of `Bytes` are not Tamarin terms;
     rule preconditions and quantifiers exclude them where it matters (D11, D71).
  8. `StrictSubterm` and `StrictSubtermAC`: Tamarin's subterm relation `<<`.
  9. `App.attackerKnows`: the attacker's deduction rules for function applications, as a
     part of DyLean's `AttackerKnows`.

  `app sig f args` takes the first of these cases that applies:
  1. `union` with the builtin `multiset`: `mkUnion args`;
  2. a Diffie-Hellman symbol (`exp`, `mult`, `inv`, `one`, `DH_neutral`) with the builtin
     `diffie-hellman`: `dhApp f args`;
  3. `pmult` or `em` with the builtin `bilinear-pairing` (which includes Diffie-Hellman):
     `bpApp f args`;
  4. `xor` with the builtin `xor`: `mkXor args`;
  5. the first equation of `sig.rules` whose left-hand side matches `f(args)` at the root:
     the instance of its right-hand side (`Equation.rewrite?`);
  6. a user-defined AC symbol (`f/2 [AC]`): `mkAC`;
  7. otherwise the node `f(args)`.
  Case 5 rewrites once, at the root, and does not normalise the result again. That gives the
  normal form because the arguments are in normal form and, for subterm-convergent equations
  (Tamarin's check, without a warning), a right-hand side is a subterm of the left-hand side or
  a ground normal form: its instance is a part of the arguments, or the ground term itself (a
  ground right-hand side that is not a normal form gets derived rules, as below). Other convergent equations (`equations [convergent]:`) get derived rules
  in front of them in `sig.rules`, which the `theory` command computes by narrowing
  (`Equations/Convergent.lean`, D143); then the first matching rule gives the normal form again.

  Where the evidence is that these are Tamarin's normal forms.
  * Proven: for subterm-convergent, confluent equations without the builtins above and
    without user AC symbols, and for public constants, fresh values and applications that are distinct
    values, two ground terms have the same value iff they are equal modulo the equations
    (`eval_eq_iff_eqE`, `Equations/Normalise.lean`); the same with the builtin `multiset`,
    for binary unions and equations that do not mention `union`
    (`eval_eq_iff_eqE_ms`, `Equations/NormaliseMultiset.lean`); with the builtin `xor`, alone
    or with `multiset`, and with user-defined AC symbols, for the equations that the Tamarin
    book states (`val_eq_iff_eqE_xor`, `val_eq_iff_eqE_ac`, `Equations/NormaliseXor.lean`);
    with the builtin `diffie-hellman`, for the book's seven equations (`val_eq_iff_eqE_dh`,
    `Equations/NormaliseDH.lean`), and with `bilinear-pairing` (`val_eq_iff_eqE_bp`,
    `Equations/NormaliseBP.lean`); and for every combination of these builtins and
    user-defined AC symbols (`val_eq_iff_eqE_all`, `Equations/NormaliseAll.lean`). The
    theorems hold more generally for equations with which rewriting at the root gives normal
    forms (`RootStable`), which a check establishes for equations that are not
    subterm-convergent, with their derived rules (`rulesStable`,
    `Equations/ConvergentCheck.lean`); a second check shows that the derived rules follow
    from the equations of the theory (`Signature.derivedFollow`,
    `Equations/DerivedRules.lean`). Confluence is a hypothesis
    there; `Equations/ConfluenceCheck.lean` and `Equations/ConvergentCheck.lean` decide it in
    Lean's kernel for the theories of the semantics fragment, and the converter checks it by
    critical pairs for the others.
  * Tested against Maude with Tamarin's own rules (`spthy2lean normtest`, random terms over
    every signature of the corpus): Diffie-Hellman, exclusive or, bilinear pairing,
    user-defined AC symbols, their combinations with multisets, and equations that are not
    subterm-convergent. For equations that are not subterm-convergent and do not pass the
    checks above, this test and the replay are the evidence.
  * The replay (`Replay/`, `TamarinReplay/`) rebuilds the traces that Tamarin finds from
    Tamarin's own rule instances. Their premises match the stored facts, and the lemma's
    formula evaluates as Tamarin reports, only if the terms of those traces have the same
    normal forms here: a test on the terms that occur in Tamarin's traces.

  Lemmas about these definitions are in `Equations/TermLemmas.lean`.
-/
import Tamarin.Signature
import DY
import DY.EquationalTheory.Literal
import DY.Actions.Random

namespace Tamarin

open Semantics

open DY

/-! ## The generic function-application node -/

/-- A function application `sym(args)`. The constructor identifier of DyLean's
    representation is `(sym, args.length)`, so each symbol/arity pair is one constructor. -/
structure AppF (B : Type) where
  sym : String
  args : List B

instance : ALaCarte.FunctorSizeOf AppF where
  sizeOf x := (x.args.map sizeOf).sum

attribute [local instance] lexOrd in
instance : ALaCarte.Representable AppF where
  CtorId := String × Nat
  ctors | (_, n) => { Data := Unit, nRec := n }
  toRepr | ⟨sym, args⟩ => { id := (sym, args.length), data := (), as := ⟨args.toArray, by simp⟩ }
  fromRepr | ⟨(sym, _), _, as⟩ => ⟨sym, as.toList⟩
  fromRepr_toRepr | ⟨sym, args⟩ => by simp
  toRepr_fromRepr := by
    intro a x
    rcases x with ⟨⟨sym, n⟩, d, as⟩
    cases d
    rcases as with ⟨arr, h⟩
    change arr.size = n at h
    subst h
    rfl
  sizeOf_eq := by
    intro a _ x
    rcases x with ⟨sym, args⟩
    simp [ALaCarte.FunctorSizeOf.sizeOf]

instance : ALaCarte.RepresentableDecidableEq AppF where
  ctorIdDecEq := by
    simp only [ALaCarte.Representable.CtorId]
    exact inferInstance
  ctorDataDecEq := by
    intro id
    rcases id with ⟨_, _⟩
    exact (inferInstance : DecidableEq Unit)

attribute [local instance] lexOrd in
instance : ALaCarte.RepresentableOrd AppF where
  ctorDataOrd := fun _ => inferInstanceAs (Ord Unit)
  ctorDataOrd_lawfulEq := fun _ => inferInstanceAs (Std.LawfulEqOrd Unit)
  ctorDataOrd_trans := fun _ => inferInstanceAs (Std.TransOrd Unit)

instance : Bytes.Part AppF where

deriving instance Repr for EquationTerm
deriving instance Repr for Equation
deriving instance Repr for Signature

/-! ## The normalising constructor `app` and what it is made of -/

section Constructors

variable [Bytes.Def] [Bytes.Has AppF]
variable [Bytes.Has Literal.BytesPart.Functor] [Bytes.Has Random.BytesPart.Functor]

/-- The raw node `f(args)`, without normalisation. -/
def node (f : String) (args : List Bytes) : Bytes :=
  BytesView.pack ({ sym := f, args } : AppF Bytes)

/-- A substitution: the values of an equation's variables, by their numbers. -/
abbrev Subst := List (Nat × Bytes)

mutual
/-- Match an equation term against the value `b`, extending the substitution `s`: a variable
    matches any value, but the same value at each of its occurrences; an application
    `g(ps)` matches a node `g(args)` whose arguments match `ps`. Matching is syntactic: it reads
    the nodes of normal forms, and does not match modulo AC. -/
def matchEquationTerm : EquationTerm → Bytes → Subst → Option Subst
  | .var n, b, s =>
    match s.lookup n with
    | some b' => if b' = b then some s else none
    | none => some ((n, b) :: s)
  | .app g ps, b, s =>
    match b.view? AppF with
    | some x => if x.sym = g then matchEquationTerms ps x.args s else none
    | none => none
/-- Match a list of equation terms against a list of values of the same length. -/
def matchEquationTerms : List EquationTerm → List Bytes → Subst → Option Subst
  | [], [], s => some s
  | p :: ps, b :: bs, s => (matchEquationTerm p b s).bind (matchEquationTerms ps bs)
  | _, _, _ => none
end

mutual
/-- The instance of an equation's right-hand side under the substitution that matched its
    left-hand side, built from raw nodes (`node`): nothing is normalised again. The result is
    a normal form in each case that occurs:
    * the right-hand side is a subterm of the left-hand side (a variable, for instance): its
      instance is a part of the matched arguments, which are in normal form;
    * it is a ground term in normal form;
    * the rule is a derived rule (D143, `Equations/Convergent.lean`), whose right-hand side
      was normalised when the rule was computed, for every instance that reaches the rule.
    The `theory` command accepts an equation of the first two kinds as it is (the condition
    `Signature.subtermConvergent` of `Equations/Normalise.lean`) and derives rules for any
    other. It rejects an equation whose right-hand side uses a variable that the left-hand
    side does not bind, so the placeholder `⊥` for such a variable never arises. -/
def instEquationTerm (s : Subst) : EquationTerm → Bytes
  | .var n => (s.lookup n).getD (node "⊥" [])
  | .app g ps => node g (instEquationTerms s ps)
/-- Instantiate each equation term with the same substitution. -/
def instEquationTerms (s : Subst) : List EquationTerm → List Bytes
  | [] => []
  | p :: ps => instEquationTerm s p :: instEquationTerms s ps
end

/-- Rewrite with `r` at the root of `f(args)`, if its left-hand side matches. -/
def Semantics.Equation.rewrite? (r : Equation) (f : String) (args : List Bytes) : Option Bytes :=
  match r.lhs with
  | .app g ps => if g = f then (matchEquationTerms ps args []).map (fun s => instEquationTerm s r.rhs) else none
  | .var _ => none

/-- The elements of a multiset union (the value itself if it is not a union). -/
def unionArgs (b : Bytes) : List Bytes :=
  match b.view? AppF with
  | some x => if x.sym = "union" then x.args else [b]
  | none => [b]

/-- A multiset union in normal form: nested unions flattened, elements sorted. -/
def mkUnion (args : List Bytes) : Bytes :=
  match (args.flatMap unionArgs).mergeSort (fun a b => compare a b != .gt) with
  | [x] => x
  | xs => node "union" xs

/-! ### Exclusive or

  Tamarin's normal form of an exclusive or (`Term/Rewriting/Norm.hs`) is a flat sum without
  `zero` and without repeated elements. Here the elements are also sorted, as for multisets:
  nested sums are flattened, `zero` contributes no element, and after sorting, equal elements
  are adjacent and cancel in pairs (`x ⊕ x = zero`). No element is left: `zero`; one: the
  element itself. -/

/-- The elements of an exclusive or: its arguments, none for `zero`, the value itself
    otherwise. -/
def xorArgs (b : Bytes) : List Bytes :=
  match b.view? AppF with
  | some x => if x.sym = "xor" then x.args else if x.sym = "zero" ∧ x.args = [] then [] else [b]
  | none => [b]

/-- One step of `xorCancel`: `a` cancels the first kept element if they are equal. -/
def xorStep (a : Bytes) : List Bytes → List Bytes
  | b :: rest => if compare a b == .eq then rest else a :: b :: rest
  | [] => [a]

/-- Cancel equal neighbours in pairs: on a sorted list, each element is kept iff it occurs an
    odd number of times. -/
def xorCancel (l : List Bytes) : List Bytes := l.foldr xorStep []

/-- An exclusive or in normal form: flattened, sorted, pairs cancelled, `zero` if empty. -/
def mkXor (args : List Bytes) : Bytes :=
  match xorCancel ((args.flatMap xorArgs).mergeSort (fun a b => compare a b != .gt)) with
  | [] => node "zero" []
  | [x] => x
  | xs => node "xor" xs

/-! ### User-defined AC symbols

  A user-defined AC symbol `f` (`ACSym`) is normalised as the builtins are: nested `f`-terms
  are flattened and the elements sorted, as for the multiset union. With a unit `e` (the
  equations of an exclusive or: `f(x, x) = e`, `f(x, e) = x`, `f(f(x, y), x) = y`), `e`
  contributes no element and equal elements cancel in pairs, as for `mkXor`; no element left
  gives `e`, one gives the element itself. This is Tamarin's normal form (Maude's `red` with
  the equations modulo AC), with the elements sorted. -/

/-- The elements of an `f`-sum: its arguments, none for the unit, the value itself otherwise. -/
def acArgs (s : ACSym) (b : Bytes) : List Bytes :=
  match b.view? AppF with
  | some x => if x.sym = s.name then x.args
    else if s.unit = some x.sym ∧ x.args = [] then [] else [b]
  | none => [b]

/-- A user-defined AC term in normal form (see above). -/
def mkAC (s : ACSym) (args : List Bytes) : Bytes :=
  let sorted := (args.flatMap (acArgs s)).mergeSort (fun a b => compare a b != .gt)
  match (if s.unit.isSome then xorCancel sorted else sorted), s.unit with
  | [], some e => node e []
  | [x], _ => x
  | xs, _ => node s.name xs

/-! ### Diffie-Hellman

  Tamarin normalises Diffie-Hellman terms with Lankford's rewrite system modulo AC
  (`dhRules`, `Term/Builtin/Rules.hs`). In its normal form, an element of the group of
  exponents is the product of the atoms with a positive exponent, times the inverse of the
  product of those with a negative exponent: `a*a*inv(b*c)`. Atoms are the values that are
  not `one`, `mult` or `inv`. Here an element is computed as the map from its atoms to
  their (nonzero) exponents, and printed back in that normal form, with the elements of a
  product sorted (as for multisets). Exponentiation is folded:
  `exp(exp(x, y), z) = exp(x, y*z)`, `exp(x, one) = x`, `exp(DH_neutral, x) = DH_neutral`. -/

/-- One unfolding of `dhFactors` on the node `b = sym(args)`, with `r` for the recursive
    calls on the arguments: `one` has no atoms, a product collects those of its factors,
    an inverse negates its argument's exponents, and any other node is an atom. -/
def dhBody {α : Type} (b : Bytes) (sym : String) (args : List α)
    (r : α → List (Bytes × Int)) : List (Bytes × Int) :=
  if sym = "one" ∧ args = [] then [] else
  if sym = "mult" then args.flatMap r else
  if sym = "inv" then
    match args with
    | [y] => (r y).map fun (a, k) => (a, -k)
    | _ => [(b, 1)]
  else [(b, 1)]

omit [Bytes.Has AppF] [Bytes.Has Literal.BytesPart.Functor] [Bytes.Has Random.BytesPart.Functor] in
theorem sizeOf_le_sum {l : List Bytes} {y : Bytes} (hy : y ∈ l) : sizeOf y ≤ (l.map sizeOf).sum := by
  induction l with
  | nil => simp at hy
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp hy with h | h
    · subst h; omega
    · have := ih h; omega

omit [Bytes.Has Literal.BytesPart.Functor] [Bytes.Has Random.BytesPart.Functor] in
theorem dh_sizeOf_arg {x : Bytes.Functor Bytes} {v : AppF Bytes}
    (hx : ALaCarte.SubFunctorTC.proj (f := AppF) x = some v) {y : Bytes} (hy : y ∈ v.args) :
    sizeOf y ≤ ALaCarte.FunctorSizeOf.sizeOf x := by
  have hinj : ALaCarte.SubFunctorTC.inj v = x := by
    have := ALaCarte.SubFunctorTC.inj_proj_eq (f := AppF) x
    rw [hx] at this
    exact this
  rw [← hinj, ALaCarte.SubFunctorTC.sizeOf_commutes]
  exact sizeOf_le_sum hy

/-- `dhFactors` on a value of the whole functor, for DyLean's recursor `Bytes.rec`: an
    argument that is not an application is an atom. -/
def dhStep : Bytes.Function (List (Bytes × Int)) := fun x rec =>
  match hx : ALaCarte.SubFunctorTC.proj (f := AppF) x with
  | none => []
  | some v =>
    dhBody (BytesView.pack v) v.sym v.args.attach fun y =>
      match y.1.view? AppF with
      | none => [(y.1, 1)]
      | some _ => rec y.1 (dh_sizeOf_arg hx y.2)

/-- The atoms of a group element in normal form, with their exponents. Defined with DyLean's
    well-founded recursor on `Bytes`; its equations are `dhFactors_of_none` and
    `dhFactors_of_some` (`Equations/TermLemmas.lean`). -/
def dhFactors (b : Bytes) : List (Bytes × Int) :=
  match b.view? AppF with
  | none => [(b, 1)]
  | some _ => b.rec dhStep

/-- `dhStep` restricted to application nodes, for `Bytes.rec_pack`. -/
def dhStepApp : Bytes.Function.Part AppF (List (Bytes × Int)) := fun v rec =>
  dhStep (ALaCarte.SubFunctorTC.inj v) fun y h =>
    rec y (by rw [ALaCarte.SubFunctorTC.sizeOf_commutes] at h; exact h)

instance : Bytes.Function.Has dhStepApp dhStep where
  toALaCarte := by with_unfolding_all exact ⟨fun _ _ => rfl⟩

/-- Sorted by atom, equal atoms merged, cancelled atoms dropped. -/
def dhCollect (fs : List (Bytes × Int)) : List (Bytes × Int) :=
  let sorted := fs.mergeSort (fun a b => compare a.1 b.1 != .gt)
  let merged := sorted.foldr (fun (a, k) acc => match acc with
    | (b, l) :: rest => if compare a b == .eq then (a, k + l) :: rest else (a, k) :: acc
    | [] => [(a, k)]) []
  merged.filter (·.2 != 0)

/-- The normal form of the group element with these exponents (as `dhCollect` gives). -/
def dhOfFactors (fs : List (Bytes × Int)) : Bytes :=
  let rep := fun (p : Bytes × Int) => List.replicate p.2.natAbs p.1
  let pos := (fs.filter (·.2 > 0)).flatMap rep
  let neg := (fs.filter (·.2 < 0)).flatMap rep
  let prod : List Bytes → Bytes := fun
    | [x] => x
    | xs => node "mult" xs
  match pos, neg with
  | [], [] => node "one" []
  | ps, [] => prod ps
  | [], ns => node "inv" [prod ns]
  | ps, ns => node "mult" ((ps ++ [node "inv" [prod ns]]).mergeSort (fun a b => compare a b != .gt))

/-- The product of group elements in normal form: their atoms' exponents are added. -/
def mkMult (args : List Bytes) : Bytes := dhOfFactors (dhCollect (args.flatMap dhFactors))

/-- The inverse of a group element in normal form: its atoms' exponents are negated. -/
def mkInv (x : Bytes) : Bytes := dhOfFactors (dhCollect ((dhFactors x).map fun (a, k) => (a, -k)))

/-- `x^e`, for `x` and `e` in normal form. -/
def mkExp (x e : Bytes) : Bytes :=
  if e = node "one" [] then x else
  match x.view? AppF with
  | some v =>
    match v.sym, v.args with
    | "DH_neutral", [] => x
    | "exp", [b, e0] => let e' := mkMult [e0, e]; if e' = node "one" [] then b else node "exp" [b, e']
    | _, _ => node "exp" [x, e]
  | none => node "exp" [x, e]

/-- The normalising constructor for the Diffie-Hellman symbols. -/
def dhApp (f : String) (args : List Bytes) : Bytes :=
  match f, args with
  | "mult", args => mkMult args
  | "inv", [x] => mkInv x
  | "exp", [x, e] => mkExp x e
  | f, args => node f args

/-! ### Bilinear pairing

  Tamarin's rules (`bpRules`, `Term/Builtin/Rules.hs`) extend those of Diffie-Hellman:
  `pmult(one, P) → P`, `pmult(s, pmult(t, P)) → pmult(s*t, P)` and
  `em(P, pmult(s, Q)) → em(P, Q)^s`, with `em` commutative. In a normal form (`nfViaHaskell` in
  `Term/Rewriting/Norm.hs`), the point of a `pmult` is not a `pmult` and its scalar is not `one`,
  and neither argument of an `em` is a `pmult`. So a point is `P` or `pmult(s, P)`, with `P` not a
  `pmult`, and a pairing is `em(P, Q)^(s*t)` for `em(pmult(s, P), pmult(t, Q))`. The two arguments
  of `em` are sorted (Tamarin's normal form is modulo commutativity). -/

/-- A point as its scalar and its base point: `pmult(s, P)` is `(s, P)`, any other value `P` is
    `(one, P)`. -/
def bpSplit (p : Bytes) : Bytes × Bytes :=
  match p.view? AppF with
  | some v =>
    match v.sym, v.args with
    | "pmult", [s, q] => (s, q)
    | _, _ => (node "one" [], p)
  | none => (node "one" [], p)

/-- `pmult(s, p)`, for `s` and `p` in normal form: the scalars are multiplied, and the scalar
    `one` leaves the point. -/
def mkPMult (s p : Bytes) : Bytes :=
  let (t, q) := bpSplit p
  let st := mkMult [s, t]
  if st = node "one" [] then q else node "pmult" [st, q]

/-- `em(p, q)`, for `p` and `q` in normal form: the pairing of the base points (sorted), raised to
    the product of the scalars. -/
def mkEm (p q : Bytes) : Bytes :=
  let (s, p0) := bpSplit p
  let (t, q0) := bpSplit q
  let base := if compare p0 q0 != .gt then node "em" [p0, q0] else node "em" [q0, p0]
  mkExp base (mkMult [s, t])

/-- The normalising constructor for the symbols of bilinear pairing. -/
def bpApp (f : String) (args : List Bytes) : Bytes :=
  match f, args with
  | "pmult", [s, p] => mkPMult s p
  | "em", [p, q] => mkEm p q
  | f, args => node f args

/-- **The normalising constructor**: the normal form of `f(args)`, for arguments in normal
    form. The builtins that Tamarin treats modulo AC come first, each with its own normal form
    (multiset union, Diffie-Hellman, bilinear pairing, exclusive or); then the first equation
    whose left-hand side matches at the root rewrites, once (`Equation.rewrite?`); a user-defined
    AC symbol is normalised by `mkAC` (its equations are not in `sig.rules`, and no other
    equation has it at the root); any other application is the node `f(args)`. The head of
    this file says why one step at the root suffices, and where this is proven or tested. -/
def app (sig : Signature) (f : String) (args : List Bytes) : Bytes :=
  if sig.multiset && f = "union" then mkUnion args else
  if sig.dh && Signature.dhSyms.contains f then dhApp f args else
  if sig.dh && sig.bp && Signature.bpSyms.contains f then bpApp f args else
  if sig.xor && f = "xor" then mkXor args else
  match sig.rules.findSome? (fun r => r.rewrite? f args) with
  | some b => b
  | none =>
    match sig.acSym? f with
    | some s => mkAC s args
    | none => node f args

/-- Some equation rewrites `f(args)` at the root. (The equations of user-defined AC symbols are
    not in `rules`: an AC symbol is not a destructor, and an element destructor `d(f(x, y)) = x`
    never reduces here; the attacker takes the elements of sums instead, `App.attackerKnows`.) -/
def Semantics.Signature.reduces (sig : Signature) (f : String) (args : List Bytes) : Bool :=
  (sig.rules.findSome? fun r => r.rewrite? f args).isSome

/-- The attacker may apply `f` to `args`: `f` is public and, if it is a destructor, an equation
    rewrites `f(args)` at the root. This is Tamarin's attacker: a construction rule `c_f` for each
    public symbol that is not a destructor (`constructionRules`, `Theory/Tools/IntruderRules.hs`),
    and the deconstruction rules of the equations (`destructionRules`), which apply the root
    symbol of an equation's left-hand side where the equation rewrites. -/
def Semantics.Signature.canApply (sig : Signature) (f : String) (args : List Bytes) : Bool :=
  sig.isPublic f args.length && (!sig.destructors.contains f || sig.reduces f args)

/-- Tamarin's tuples `<a, b, c> = <a, <b, c>>`. -/
def tuple (sig : Signature) : List Bytes → Bytes
  | [] => node "⊥" []
  | [x] => x
  | x :: xs => app sig "pair" [x, tuple sig xs]

/-- A public constant such as `'c'` or the value of `$A`. -/
def pub (s : String) : Bytes := Literal.literalToBytes s.toUTF8

/-- The fresh value generated at trace index `ts` (with DyLean's default size 32). -/
def freshValue (ts : Nat) (size : Nat := 32) : Bytes :=
  BytesView.pack ({ timestamp := ts, size } : Random.BytesPart.Functor Bytes)

/-- `b` is a DyLean literal (DyLean's accessor `bytesToLiteral` has the round-trip
    lemma `bytesToLiteral_literalToBytes`). -/
def isPub (b : Bytes) : Bool := (Literal.bytesToLiteral b : Option ByteArray).isSome
/-- `b` is a fresh value: a random value of DyLean. -/
def isFresh (b : Bytes) : Bool := (b.view? Random.BytesPart.Functor).isSome

/-- The messages that correspond to Tamarin terms: built from literals and fresh values with
    the normalising constructor, for the theory's symbols at their arity. Excludes "junk"
    `Bytes`, such as the node `union()` without elements or an application of an undeclared
    symbol, which no Tamarin term denotes. A rule's precondition asks it of the value of each message variable
    (D11), and a lemma's quantifier of a variable below a symbol that `app` normalises itself
    (D71, `TamarinDyLean.nfSym`). -/
inductive IsNormal (sig : Signature) : Bytes → Prop where
  | pub (b : Bytes) : isPub b → IsNormal sig b
  | fresh (b : Bytes) : isFresh b → IsNormal sig b
  | app (f : String) (args : List Bytes) :
      sig.hasSym f args.length → (∀ x ∈ args, IsNormal sig x) → IsNormal sig (app sig f args)

end Constructors

/-! ## The subterm relation `<<` -/

section Subterms

variable [Bytes.Def] [Bytes.Has AppF]

/-- `x << y`, Tamarin's strict subterm relation on normal forms (Cremers, Jacomme and
    Lukert, CSF 2023): an argument of an application, transitively; for the associative
    and commutative multiset union, also every sub-multiset with at least two elements
    (in normal form a union's elements are sorted, so its sub-multisets are sublists). -/
inductive StrictSubterm : Bytes → Bytes → Prop where
  | arg {x y : Bytes} {f : String} {args : List Bytes} :
      y.view? AppF = some ⟨f, args⟩ → x ∈ args → StrictSubterm x y
  | union {xs args : List Bytes} {y : Bytes} :
      y.view? AppF = some ⟨"union", args⟩ → 2 ≤ xs.length → xs.length < args.length →
      List.Sublist xs args → StrictSubterm (node "union" xs) y
  | trans {x y z : Bytes} : StrictSubterm x y → StrictSubterm y z → StrictSubterm x z

/-- `x << y` in a theory with AC symbols `acs` (`union` for multiset, `xor` for exclusive or,
    `mult` for Diffie-Hellman, and user-defined `[AC]` symbols): an argument of an application,
    transitively, and every sub-sum of a sum of a symbol `f` in `acs` with at least two elements.
    (In normal form a sum's elements are sorted and none is itself an `f`-sum, so its sub-sums are
    the nodes of its sublists.) -/
inductive StrictSubtermAC (acs : List String) : Bytes → Bytes → Prop where
  | arg {x y : Bytes} {f : String} {args : List Bytes} :
      y.view? AppF = some ⟨f, args⟩ → x ∈ args → StrictSubtermAC acs x y
  | sum {f : String} {xs args : List Bytes} {y : Bytes} : f ∈ acs →
      y.view? AppF = some ⟨f, args⟩ → 2 ≤ xs.length → xs.length < args.length →
      List.Sublist xs args → StrictSubtermAC acs (node f xs) y
  | trans {x y z : Bytes} : StrictSubtermAC acs x y → StrictSubtermAC acs y z → StrictSubtermAC acs x z

end Subterms

/-! ## Attacker: may apply every public function symbol, and take multisets apart -/

/-- The attacker may apply every public function symbol, a destructor only where an equation
    rewrites the application (`Signature.canApply`). With multisets, it may also take
    an element of a multiset it knows: Tamarin's intruder rule `d_union` derives `x` from
    `x + y` (modulo AC; sub-multisets then follow by applying `union`). Likewise for a
    user-defined AC symbol `f` with a destructor `d(f(x, y)) = x` (`ACSym.elem`): Tamarin's
    deconstruction rule for `d` derives `x` from `f(x, y)` modulo AC. -/
def App.attackerKnows (sig : Signature) [Bytes.Def] [Bytes.Has AppF] :
    Bytes.AttackerKnows.Part AppF where
  Pred p out :=
    (∃ f args, sig.canApply f args = true ∧ out = app sig f args ∧ ∀ x ∈ args, p x) ∨
    (sig.multiset = true ∧ ∃ m args, p m ∧ m.view? AppF = some ⟨"union", args⟩ ∧ out ∈ args) ∨
    (∃ s ∈ sig.ac, s.elem.isSome = true ∧
      ∃ m args, p m ∧ m.view? AppF = some ⟨s.name, args⟩ ∧ out ∈ args)
  pred_monotone := by
    simp only [Fixpoint.Monotone]
    grind

end Tamarin
