import Tamarin.Semantics.FormulaSyntax

/-! # Guardedness of lemmas

The Tamarin book defines guarded formulas in the chapter “Common Workflows”,
§“Guardedness of lemmas”. Guarded lemmas have to meet:

* Variables that are universally quantified (i.e., quantified by `All`) must be
  directly used, either in a fact constraint `f@#i`, or in an equation `s=t`,
  and the following logical connector, i.e., the outermost connector inside the
  universal quantifier, must be an implication, i.e., `==>`.
* Variables that are existentially quantified (i.e., quantified by `Exists`)
  must be directly used, either in a fact constraint `f@#i`, or in an equation
  `s=t`, and the following logical connector, i.e., the outermost connector
  inside the existential quantifier, must be a conjunction, i.e., `&`.

The check follows Tamarin’s `formulaToGuarded` in
`Theory/Constraint/System/Guarded.hs`, which decides which lemmas Tamarin
accepts.

In some sense, one can see this as a restriction on the supported fragment, and not necessarily part of the semantics.
-/

namespace Tamarin.Semantics

/-- The variables of a list of terms, as quantified variables. -/
def termsQVars (ts : List TheoryTerm) : List QVar :=
  (ts.flatMap Term.vars).map QVar.msg

/-- The atoms that can guard a variable: an action, an equation between messages, or an
equation between timepoints. The book’s definition names the first two. -/
def Formula.isGuard : Formula → Bool
  | .action .. | .eq .. | .teq .. => true
  | _ => false

/-- The formula is an action atom `f @ #i`. -/
def Formula.isAction : Formula → Bool
  | .action .. => true
  | _ => false

/-- The top-level conjuncts of a formula, among which the guards of a quantifier block are
sought. -/
def Formula.conjuncts : Formula → List Formula
  | .and g h => g.conjuncts ++ h.conjuncts
  | f => [f]

/-- Actions guard their variables first. Equations are then visited once in source order.
If one side has no unguarded block variables, the other side becomes guarded as well. -/
def remainingUnguarded (ug : List QVar) (atoms : List Formula) : List QVar :=
  go ug (atoms.filter Formula.isAction ++ atoms.filter (fun a => !a.isAction))
where
  /-- The variables of `ug` that are not among `vs`. -/
  minus (ug vs : List QVar) : List QVar := ug.filter (fun v => !vs.contains v)
  /-- None of the variables `vs` is still unguarded. -/
  covered (vs ug : List QVar) : Bool := vs.all (fun v => !ug.contains v)
  /-- An equation whose one side has only guarded variables guards the variables of the other
  side. -/
  eqn (ug s t : List QVar) : List QVar :=
    if covered s ug then minus ug t else if covered t ug then minus ug s else ug
  /-- Visits the atoms in order and removes the variables that each one guards. -/
  go : List QVar → List Formula → List QVar
    | ug, [] => ug
    | ug, .action fa i :: rest => go (minus ug (.time i :: termsQVars fa.args)) rest
    | ug, .eq s t :: rest => go (eqn ug (termsQVars [s]) (termsQVars [t])) rest
    | ug, .teq i j :: rest => go (eqn ug [.time i] [.time j]) rest
    | ug, _ :: rest => go ug rest

mutual

/-- The formula is guarded: every quantifier block is, and so is every subformula. This is the
check of §“Guardedness of lemmas”, as Tamarin’s `formulaToGuarded` decides it. -/
def Formula.guarded : Formula → Bool
  | .all x g => allBlock [x] g
  | .ex x g => exBlock [x] g
  | .not g => g.guarded
  | .and g h => g.guarded && h.guarded
  | .or g h => g.guarded && h.guarded
  | .imp g h => g.guarded && h.guarded
  | .iff g h => g.guarded && h.guarded
  | _ => true
termination_by f => (sizeOf f, 0)

/-- A universal block that binds `xs` and continues with the given formula. Its body must be
an implication whose antecedent guards every variable of the block. -/
def allBlock (xs : List QVar) : Formula → Bool
  | .all y g => allBlock (xs ++ [y]) g
  | .imp ante suc =>
    (remainingUnguarded xs (ante.conjuncts.filter Formula.isGuard)).isEmpty &&
      ante.guarded && suc.guarded
  | _ => false
termination_by f => (sizeOf f, 1)

/-- An existential block that binds `xs` and continues with the given formula. The conjuncts
of its body must guard every variable of the block. -/
def exBlock (xs : List QVar) : Formula → Bool
  | .ex y g => exBlock (xs ++ [y]) g
  | f => (remainingUnguarded xs (f.conjuncts.filter Formula.isGuard)).isEmpty && f.guarded
termination_by f => (sizeOf f, 1)

end

end Tamarin.Semantics
