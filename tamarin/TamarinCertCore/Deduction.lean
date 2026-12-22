/-
  The attacker's normal message deduction rules `ND`, computed from a signature as Tamarin
  computes them (`lib/theory/src/Theory/Tools/IntruderRules.hs`):

  * the special rules (`specialIntruderRules`):
    `Coerce`      `[ !KD(x) ] --[ KU(x) ]-> [ !KU(x) ]`,
    `PubConstr`   `[ ] --[ KU($x) ]-> [ !KU($x) ]`,
    `FreshConstr` `[ Fr(~x) ] --[ KU(~x) ]-> [ !KU(~x) ]`,
    `ISend`       `[ !KU(x) ] --[ K(x) ]-> [ In(x) ]`,
    `IRecv`       `[ Out(x) ] --> [ !KD(x) ]`;
  * a construction rule `[ !KU(x1) … !KU(xn) ] --[ KU(f(x1,…,xn)) ]-> [ !KU(f(x1,…,xn)) ]`
    for each public function symbol (`constructionRules`);
  * the destruction rules of each equation whose right-hand side occurs in its left-hand
    side (`destructionRules`, [Schmidt] §3.2.3 `drules`/`cprems`, [CSF] App. C
    `decon-rules`): to extract the subterm at position `p` of an instance of `l`, the
    attacker deconstructs `l|p'` for a position `p'` strictly above `p` (but not the root),
    and must construct the siblings met on the way;
  * a destruction rule `[ !KD(f(x, y)) ] --> [ !KD(x) ]` for the multiset union (Tamarin's
    `multisetIntruderRules`, `d_union`) and for each declared AC symbol `f` with an element
    destructor `d` (`elemSyms`, `elemRule`, `elemRules`): the rules `Elem_f` of the semantics.
    For a declared symbol Tamarin has the rule as the destruction rule of the equation
    `d(f(x, y)) = x` (`destructionRulesNoEq`: the variant of `d` applied to `f(x, y)`, then
    `destructionRules` for the position of `x`), so its name is `d_0_d`: the position `0` of
    the argument of `d` and the symbol `d`, as `destrRulesAt` names a rule.

  A construction rule is for a public symbol that is not a destructor (Tamarin's
  `constructionRules` takes the symbols marked as constructors; the semantics' `App_f`).

  These are the common rules of the standard and DH deductions. The standard deduction
  also has destruction rules for rebuilt results (see `resultRules`).

  The checker
  takes the rules of a deduction as data (`NDSpec.rules`), of which it asks only that they
  contain the special rules.

  Tamarin's final minimisation (`minimizeIntruderRules`: subsumed and "double premise"
  rules) and its constructors for derivable private constants are not reproduced.

  In Tamarin, `KU` and `KD` are persistent facts (written `!KU`, `!KD`); actions `KU(t)`
  mark the conclusions of construction rules ([Meier] Figure 8.10, `[K↑(t)]`), and `ISend`
  logs `K(x)`, the action of the book's `In` rule.
-/
import TamarinCertCore.Unify

namespace Tamarin.Cert

open Tamarin.Semantics

set_option linter.unusedSimpArgs false

/-! ## Facts of the attacker -/

def kuFact (t : TheoryTerm) : Semantics.Fact TheoryTerm := ⟨"KU", true, [t]⟩
def kdFact (t : TheoryTerm) : Semantics.Fact TheoryTerm := ⟨"KD", true, [t]⟩
/-- The action `KU(t)` of a construction rule. -/
def kuAct (t : TheoryTerm) : Semantics.Fact TheoryTerm := ⟨"KU", false, [t]⟩
/-- The action `K(x)` of `ISend` (the book's `In` rule logs the same action). -/
def kAct (t : TheoryTerm) : Semantics.Fact TheoryTerm := ⟨"K", false, [t]⟩
def frFact (t : TheoryTerm) : Semantics.Fact TheoryTerm := ⟨"Fr", false, [t]⟩
def outFact (t : TheoryTerm) : Semantics.Fact TheoryTerm := ⟨"Out", false, [t]⟩
def inFact (t : TheoryTerm) : Semantics.Fact TheoryTerm := ⟨"In", false, [t]⟩

/-! ## Rules with their origin -/

/-- Where a rule of a dependency graph comes from. -/
inductive RuleRef where
  /-- A rule of the theory (its trivial variant), by name. -/
  | proto (name : String)
  /-- The Fresh rule. -/
  | fresh
  | coerce
  | pubConstr
  | natConstr
  | freshConstr
  | isend
  | irecv
  /-- The construction rule of a function symbol. -/
  | constr (f : String)
  /-- A destruction rule, by Tamarin's name (e.g. `_0_fst`). -/
  | destr (name : String)
  deriving DecidableEq, Repr

/-- A rule and its origin. -/
structure NRule where
  ref : RuleRef
  rule : Semantics.Rule

def vx : TheoryTerm := .var ⟨"x", .msg⟩
def vxPub : TheoryTerm := .var ⟨"x", .pub⟩
def vxFresh : TheoryTerm := .var ⟨"x", .fresh⟩
def vy : TheoryTerm := .var ⟨"y", .msg⟩

/-- `Coerce`: `[ !KD(x) ] --[ KU(x) ]-> [ !KU(x) ]`. -/
def coerceRule : NRule := ⟨.coerce, ⟨"coerce", [kdFact vx], [kuAct vx], [kuFact vx]⟩⟩
/-- `PubConstr`: `[ ] --[ KU($x) ]-> [ !KU($x) ]`. -/
def pubRule : NRule := ⟨.pubConstr, ⟨"pub", [], [kuAct vxPub], [kuFact vxPub]⟩⟩
/-- Each positive numeral is available directly, matching the semantics' `NatK` rule. -/
def natRule : NRule :=
  let x : TheoryTerm := .var ⟨"x", .nat⟩
  ⟨.natConstr, ⟨"nat", [], [kuAct x], [kuFact x]⟩⟩
/-- `FreshConstr`: `[ Fr(~x) ] --[ KU(~x) ]-> [ !KU(~x) ]`. -/
def freshCRule : NRule := ⟨.freshConstr, ⟨"fresh", [frFact vxFresh], [kuAct vxFresh], [kuFact vxFresh]⟩⟩
/-- `ISend`: `[ !KU(x) ] --[ K(x) ]-> [ In(x) ]`. -/
def isendRule : NRule := ⟨.isend, ⟨"isend", [kuFact vx], [kAct vx], [inFact vx]⟩⟩
/-- `IRecv`: `[ Out(x) ] --> [ !KD(x) ]`. -/
def irecvRule : NRule := ⟨.irecv, ⟨"irecv", [outFact vx], [], [kdFact vx]⟩⟩

/-- `specialIntruderRules` (outside diff mode). -/
def specialRules : List NRule :=
  [coerceRule, pubRule, freshCRule, isendRule, irecvRule]

/-- The `i`-th variable of a construction rule, `x.(i+1)` as Tamarin writes it. -/
def cvar (i : Nat) : TheoryTerm := .var ⟨s!"x.{i + 1}", .msg⟩

/-- The attacker applies `f/n`: it is a public function symbol and not a destructor (the
    semantics' rule `App_f`; Tamarin's `constructionRules` takes the public symbols marked as
    constructors). -/
def canApply (sig : Signature) (f : FunctionSymbolName) (n : Nat) : Bool :=
  sig.isPublic f n && !sig.destructors.contains f

theorem isPublic_of_canApply {sig : Signature} {f : FunctionSymbolName} {n : Nat}
    (h : canApply sig f n = true) : sig.isPublic f n = true := by
  simp only [canApply, Bool.and_eq_true] at h; exact h.1

theorem not_destr_of_canApply {sig : Signature} {f : FunctionSymbolName} {n : Nat}
    (h : canApply sig f n = true) : sig.destructors.contains f = false := by
  simp only [canApply, Bool.and_eq_true, Bool.not_eq_true'] at h; exact h.2

/-- `constructionRules`: one rule per public function symbol that is not a destructor
    (`ndRules`). -/
def constrRule (f : FunSym) : NRule :=
  let xs := (List.range f.arity).map cvar
  let t : TheoryTerm := .app f.name xs
  ⟨.constr f.name, ⟨"c_" ++ f.name, xs.map kuFact, [kuAct t], [kuFact t]⟩⟩

/-! ## Destruction rules -/

/-- An equation's pattern as a term: pattern variable `n` is the message variable `x.n`. -/
def _root_.Tamarin.Semantics.EquationTerm.toTerm (p : EquationTerm) : TheoryTerm :=
  p.subst Empty.elim Empty.elim (fun n => .var ⟨s!"x.{n}", .msg⟩)

theorem _root_.Tamarin.Semantics.EquationTerm.toTerm_var (n : Nat) :
    EquationTerm.toTerm (.var n) = .var ⟨s!"x.{n}", .msg⟩ := rfl

theorem _root_.Tamarin.Semantics.EquationTerm.toTerm_app (f : FunctionSymbolName) (ps : List EquationTerm) :
    EquationTerm.toTerm (.app f ps) = .app f (ps.map (fun p => EquationTerm.toTerm p)) :=
  congrArg (Term.app f) (Term.substList_eq _ _ _ ps)

/-- The subterm at a position (a list of argument indices from 0). -/
def _root_.Tamarin.Semantics.Term.atPos : TheoryTerm → List Nat → Option TheoryTerm
  | t, [] => some t
  | .app _ args, i :: p => (args[i]?).bind (fun a => a.atPos p)
  | _, _ :: _ => none

/-- All positions of a term, in preorder. -/
def _root_.Tamarin.Semantics.Term.positions : TheoryTerm → List (List Nat)
  | .var _ => [[]]
  | .pub _ => [[]]
  | .app _ args =>
    [] :: (args.attach.zipIdx.flatMap (fun ⟨⟨a, _⟩, i⟩ => a.positions.map (i :: ·)))

/-- The positions where `r` occurs in `l`. -/
def occurrences (l r : TheoryTerm) : List (List Nat) :=
  l.positions.filter (fun p => l.atPos p == some r)

/-- `destructionRules` for one equation `l → r` and one position `pos` of `r` in `l`
    (not in diff mode). `go uprems t pos pd fs` walks down `t` along `pos`; `uprems` are the
    terms the attacker must construct (the siblings met so far), `pd` and `fs` the position
    and the function symbols so far, from which Tamarin names the rule (`_0_fst`). -/
def destrRulesAt (sig : Signature) (r : TheoryTerm) :
    List TheoryTerm → TheoryTerm → List Nat → String → List String → List NRule
  | _, _, [], _, _ => []
  | uprems, .app f as, i :: p, pd, fs =>
    -- the last step, to the right-hand side itself, needs no rule when `r` has variables
    if p.isEmpty && !r.vars.isEmpty then [] else
    if !sig.isPublic f as.length then [] else
    let t' := (as[i]?).getD r
    let up := uprems ++ (as.zipIdx.filter (fun ⟨_, j⟩ => j != i)).map (·.1)
    let pd' := "_" ++ toString i ++ pd
    let fs' := fs ++ [f]
    let nm := pd' ++ String.join (fs'.map ("_" ++ ·))
    let here : List NRule :=
      if t' != r && !up.contains r then
        [⟨.destr nm, ⟨"d" ++ nm, kdFact t' :: up.map kuFact, [], [kdFact r]⟩⟩]
      else []
    here ++ destrRulesAt sig r up t' p pd' fs'
  | _, _, _ :: _, _, _ => []

/-- The destruction rules of an equation: for each position where the right-hand side
    occurs in the left-hand side, provided the right-hand side has variables (equations
    with a ground public right-hand side need none: the attacker constructs it). -/
def destrRules (sig : Signature) (e : Equation) : List NRule :=
  let l := e.lhs.toTerm
  let r := e.rhs.toTerm
  match l with
  | .app _ _ =>
    if r.vars.isEmpty then [] else
    (occurrences l r).flatMap (fun pos => destrRulesAt sig r [] l pos "" [])
  | _ => []

/-- The AC symbols whose applications the attacker takes an element of: the multiset union and
    the declared AC symbols with an element destructor (the rules `Elem_f` of
    `Tamarin/Semantics/MessageDeduction.lean`). -/
def elemSyms (sig : Signature) : List FunctionSymbolName :=
  (if sig.multiset then ["union"] else []) ++ (sig.ac.filter (·.elem.isSome)).map (·.name)

/-- `f` is declared with the arity `n` only: every declaration of `f` in `sig.funs` has
    arity `n`. Tamarin identifies a symbol by its name and arity; the condition `kuCtor` of
    normal graphs speaks of every application of a symbol of `ctorOnly`, so a symbol joins it
    only with a single arity. -/
def soleArity (sig : Signature) (f : FunctionSymbolName) (n : Nat) : Bool :=
  sig.funs.all (fun s => s.name != f || s.arity == n)

theorem eq_of_soleArity {sig : Signature} {f : FunctionSymbolName} {n k : Nat}
    (h : soleArity sig f n = true) (hk : sig.hasSym f k = true) : k = n := by
  simp only [soleArity, List.all_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at h
  simp only [Signature.hasSym, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hk
  obtain ⟨s, hs, rfl, rfl⟩ := hk
  rcases h s hs with h | h
  · exact absurd rfl h
  · exact h

/-- The symbols whose applications the attacker has only by construction: the pairing symbol,
    and the multiset union if the attacker applies it (`canApply`), each if it is declared
    with arity 2 only (`soleArity`). A symbol is one of them only
    if the attacker can apply it (it is public and not a destructor, so that it has a
    construction rule) and can split
    each of its applications (the projections for pairs, the element rule `d_union` for the
    union, modulo its axioms any part of it): then a `KU` node of an application need not be
    a `Coerce` node, and the parts have earlier `KU` nodes (`DGraph.Normal.kuCtor`). Further
    built-ins (products and inverses of Diffie-Hellman, `NDSpec.dh`) can join. -/
def ctorOnly (sig : Signature) : List FunctionSymbolName :=
  (if soleArity sig "pair" 2 then ["pair"] else []) ++
    (if sig.multiset && canApply sig "union" 2 && soleArity sig "union" 2 then ["union"] else [])

/-- The symbols of `ctorOnly` are declared with arity 2 only. -/
theorem soleArity_of_ctorOnly {sig : Signature} {f : FunctionSymbolName} (h : f ∈ ctorOnly sig) :
    soleArity sig f 2 = true := by
  simp only [ctorOnly, List.mem_append] at h
  rcases h with h | h
  · split at h
    · simp only [List.mem_singleton] at h; subst h; assumption
    · simp at h
  · split at h
    · rename_i hc
      simp only [List.mem_singleton] at h; subst h
      simp only [Bool.and_eq_true] at hc; exact hc.2
    · simp at h

/-- The destruction rule of an element symbol `f`, under Tamarin's name `nm` of it:
    `KD(f(x, y))` gives `KD(x)` (modulo the axioms of `f`, any part of the application). -/
def elemRule (nm : String) (f : FunctionSymbolName) : NRule :=
  ⟨.destr nm, ⟨"d" ++ nm, [kdFact (.app f [vx, vy])], [], [kdFact vx]⟩⟩

/-- The element rules of a signature, one for each symbol of `elemSyms`: `d_union` for the
    multiset union, and for a declared AC symbol `f` with the element destructor `d` the rule
    `d_0_d`, Tamarin's destruction rule of the equation `d(f(x, y)) = x` (position `0` of `d`). -/
def elemRules (sig : Signature) : List NRule :=
  (if sig.multiset then [elemRule "_union" "union"] else []) ++
    sig.ac.filterMap (fun s => s.elem.map (fun d => elemRule ("_0_" ++ d) s.name))

/-- Every element symbol has its rule, under some name. -/
theorem elemRule_mem {sig : Signature} {f : FunctionSymbolName} (h : f ∈ elemSyms sig) :
    ∃ nm, elemRule nm f ∈ elemRules sig := by
  simp only [elemSyms, List.mem_append, List.mem_map, List.mem_filter] at h
  rcases h with h | ⟨s, ⟨hs, hel⟩, rfl⟩
  · cases hm : sig.multiset with
    | false => simp [hm] at h
    | true =>
      simp only [hm, ↓reduceIte, List.mem_singleton] at h
      subst h
      exact ⟨"_union", List.mem_append_left _ (by simp [hm])⟩
  · obtain ⟨d, hd⟩ := Option.isSome_iff_exists.1 hel
    exact ⟨"_0_" ++ d, List.mem_append_right _ (List.mem_filterMap.2 ⟨s, hs, by simp [hd]⟩)⟩

/-- The attacker's rules `ND` of a signature. -/
def ndRules (sig : Signature) : List NRule :=
  specialRules ++
    ((sig.funs.filter (fun f => !f.priv && !sig.destructors.contains f.name)).map constrRule ++
      (if sig.nat then [natRule] else [])) ++
    sig.rules.flatMap (destrRules sig) ++ elemRules sig

/-- When a destruction walk reaches this node by construction, the siblings
    already visited and the arguments of this node suffice to build the result.
    The construction case cannot arise at a private symbol. -/
def finishResult (sig : Signature) (r : TheoryTerm) (known : List TheoryTerm) : Bool :=
  match r with
  | .app g bs => canApply sig g bs.length && bs.all known.contains
  | _ => false

/-- Is this a destruction path at whose end the attacker can rebuild `r`?
    A path ends one step below the last constructor, just as for a projection.
    At every higher step, coercion uses the corresponding destruction rule. -/
def rebuildAt (sig : Signature) (r : TheoryTerm) :
    List TheoryTerm → TheoryTerm → List Nat → Bool
  | up, .app f as, i :: p =>
    match as[i]? with
    | none => false
    | some t =>
      if p.isEmpty then !sig.isPublic f as.length || finishResult sig r (up ++ as)
      else rebuildAt sig r (up ++ (as.zipIdx.filter (fun q => q.2 != i)).map (·.1)) t p
  | _, _, _ => false

/-- One successful walk suffices. Every sibling in the construction case is
    still available as an entire term, irrespective of the path selected. -/
def resultPath (sig : Signature) (e : Equation) : Option (List Nat) :=
  e.lhs.toTerm.positions.find? (rebuildAt sig e.rhs.toTerm [] e.lhs.toTerm)

/-- A binary reduction can need the components of both operands. At a
    coercion use the KD rule for that side. With both operands constructed
    build the result in two constructor steps from their components. -/
def jointResult (sig : Signature) (l r : TheoryTerm) : Bool :=
  match l, r with
  | .app _ [.app _ as, .app _ bs], .app f [x, .app g cs] =>
    canApply sig f 2 && canApply sig g cs.length &&
      (as ++ bs).contains x && cs.all (as ++ bs).contains
  | _, _ => false

/-- At each side the other operand is an entire KU premise. -/
def jointRules (l r : TheoryTerm) : List NRule :=
  match l with
  | .app f [a, b] =>
    let mk (pos : String) (t u : TheoryTerm) : NRule :=
      let n := pos ++ f.text
      ⟨.destr n, ⟨"d" ++ n, [kdFact t, kuFact u], [], [kdFact r]⟩⟩
    [mk "_0_" a b, mk "_1_" b a]
  | _ => []

/-- Rebuild non-ground results that are not projections of the left-hand side.
    Each rule starts with `KD`, preserving the
    chain invariant used to trace a deduction back to its source. -/
def resultRules (sig : Signature) : List NRule :=
  sig.rules.flatMap fun e =>
    if !e.rhs.vars.isEmpty && (occurrences e.lhs.toTerm e.rhs.toTerm).isEmpty then
      match resultPath sig e with
      | some pos => destrRulesAt sig e.rhs.toTerm [] e.lhs.toTerm pos "" []
      | none =>
        if jointResult sig e.lhs.toTerm e.rhs.toTerm then jointRules e.lhs.toTerm e.rhs.toTerm else []
    else []

end Tamarin.Cert
