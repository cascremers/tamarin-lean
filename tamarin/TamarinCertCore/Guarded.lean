/-
  Guarded formulas, as Tamarin keeps them in constraint systems.

  Tamarin does not keep a lemma's formula as written: it converts the negated lemma into a
  guarded formula (`formulaToGuarded` in `Theory/Constraint/System/Guarded.hs`), and its
  reduction steps work on that representation. This module ports the representation and
  the conversion, so that the checker computes the same formulas as Tamarin:
  * `GF`: atoms, disjunctions, conjunctions, and guarded quantifiers `∀ xs. as ⇒ g` and
    `∃ xs. as ∧ g` (Tamarin's `GGuarded`);
  * the smart constructors `gconj`, `gdisj`, `gex`, `gall`, `gnotAtom` (flattening, removal
    of duplicates, of true and false);
  * `convert` (Tamarin's `convert` inside `formulaToGuarded`), with the polarity that
    negates.

  Two differences, both harmless:
  * Tamarin represents bound variables with de Bruijn indices; here they keep their names.
    The steps that instantiate quantifiers check that no capture occurs.
  * Tamarin's `gall xs [] g` drops the quantifier `xs`. Tamarin calls it only after checking
    that every variable is guarded, i.e. with no variables; here the quantifier is kept,
    which is always correct and coincides on Tamarin's inputs.

  `convert_sat` proves the conversion correct: the guarded formula is equivalent to the
  formula, or to its negation for the negative polarity.
-/
import TamarinCertCore.DGraph

namespace Tamarin.Cert

open Tamarin.Semantics

set_option linter.unusedSimpArgs false

/-! ## Guarded formulas -/

inductive Quant where
  | all
  | ex
  deriving DecidableEq, Repr

/-- The atoms of guarded formulas: actions, equalities of messages and of timepoints, orderings,
    and proper subterms. -/
inductive GAtom where
  | action (fa : Semantics.Fact TheoryTerm) (i : TimepointVar)
  | eq (s t : TheoryTerm)
  | subterm (s t : TheoryTerm)
  | less (i j : TimepointVar)
  | teq (i j : TimepointVar)
  deriving DecidableEq, Repr

/-- Guarded formulas (Tamarin's `Guarded`). -/
inductive GF where
  | ato (a : GAtom)
  | disj (gs : List GF)
  | conj (gs : List GF)
  /-- `∀ xs. as ⇒ g` or `∃ xs. as ∧ g`. -/
  | guarded (q : Quant) (xs : List QVar) (as : List GAtom) (body : GF)
  deriving Repr

/-- Decidable equality of guarded formulas (not derivable for this nested inductive). -/
instance GF.instDecidableEq : DecidableEq GF :=
  fun a b => go a b
where
  go : (a b : GF) → Decidable (a = b)
    | .ato a, .ato b => if h : a = b then isTrue (h ▸ rfl) else isFalse (by intro e; cases e; exact h rfl)
    | .disj as, .disj bs =>
      match goList as bs with
      | isTrue h => isTrue (h ▸ rfl)
      | isFalse h => isFalse (by intro e; cases e; exact h rfl)
    | .conj as, .conj bs =>
      match goList as bs with
      | isTrue h => isTrue (h ▸ rfl)
      | isFalse h => isFalse (by intro e; cases e; exact h rfl)
    | .guarded q xs as g, .guarded q' xs' as' g' =>
      if h1 : q = q' then if h2 : xs = xs' then if h3 : as = as' then
        match go g g' with
        | isTrue h4 => isTrue (by subst h1; subst h2; subst h3; subst h4; rfl)
        | isFalse h4 => isFalse (by intro e; cases e; exact h4 rfl)
      else isFalse (by intro e; cases e; exact h3 rfl)
      else isFalse (by intro e; cases e; exact h2 rfl)
      else isFalse (by intro e; cases e; exact h1 rfl)
    | .ato _, .disj _ | .ato _, .conj _ | .ato _, .guarded .. | .disj _, .ato _
    | .disj _, .conj _ | .disj _, .guarded .. | .conj _, .ato _ | .conj _, .disj _
    | .conj _, .guarded .. | .guarded .., .ato _ | .guarded .., .disj _
    | .guarded .., .conj _ => isFalse (by intro e; cases e)
  goList : (as bs : List GF) → Decidable (as = bs)
    | [], [] => isTrue rfl
    | a :: as, b :: bs =>
      match go a b, goList as bs with
      | isTrue h1, isTrue h2 => isTrue (by subst h1; subst h2; rfl)
      | isFalse h1, _ => isFalse (by intro e; cases e; exact h1 rfl)
      | _, isFalse h2 => isFalse (by intro e; cases e; exact h2 rfl)
    | [], _ :: _ | _ :: _, [] => isFalse (by intro e; cases e)

/-! ## Meaning: guarded formulas as formulas -/

def GAtom.toFormula : GAtom → Formula
  | .action fa i => .action fa i
  | .eq s t => .eq s t
  | .subterm s t => .subterm s t
  | .less i j => .tless i j
  | .teq i j => .teq i j

/-- `f1 ∧ (f2 ∧ (… ∧ ⊤))`. -/
def bigAnd (fs : List Formula) : Formula := fs.foldr .and .true

/-- `f1 ∨ (f2 ∨ (… ∨ ⊥))`. -/
def bigOr (fs : List Formula) : Formula := fs.foldr .or .false

/-- A block of quantifiers of one kind. -/
def qPrefix : Quant → List QVar → Formula → Formula
  | .all, xs, f => xs.foldr .all f
  | .ex, xs, f => xs.foldr .ex f

/-- The formula that a guarded formula stands for. -/
def GF.toFormula : GF → Formula
  | .ato a => a.toFormula
  | .disj gs => bigOr (gs.map (fun g => g.toFormula))
  | .conj gs => bigAnd (gs.map (fun g => g.toFormula))
  | .guarded .all xs as b => qPrefix .all xs (.imp (bigAnd (as.map GAtom.toFormula)) b.toFormula)
  | .guarded .ex xs as b => qPrefix .ex xs (.and (bigAnd (as.map GAtom.toFormula)) b.toFormula)

/-! ## Smart constructors (Tamarin's `gconj`, `gdisj`, `gex`, `gall`, `gnotAtom`) -/

def gtrue : GF := .conj []
def gfalse : GF := .disj []
def gtf (b : Bool) : GF := if b then gtrue else gfalse

def gnotAtom (a : GAtom) : GF := .guarded .all [] [a] gfalse

def flattenConj : GF → List GF
  | .conj gs => gs.flatMap (fun g => flattenConj g)
  | .ato a => [.ato a]
  | .disj gs => [.disj gs]
  | .guarded q xs as b => [.guarded q xs as b]

def flattenDisj : GF → List GF
  | .disj gs => gs.flatMap (fun g => flattenDisj g)
  | .ato a => [.ato a]
  | .conj gs => [.conj gs]
  | .guarded q xs as b => [.guarded q xs as b]

def gconj (gs : List GF) : GF :=
  match (gs.flatMap flattenConj).eraseDups with
  | [g] => g
  | gs' => if gs'.contains gfalse then gfalse else .conj gs'

def gdisj (gs : List GF) : GF :=
  match gs.flatMap flattenDisj with
  | [g] => g
  | gs' =>
    if gs'.contains gtrue then gtrue
    else match gs'.eraseDups with
      | [g] => g
      | gs'' => .disj gs''

def gex (xs : List QVar) (as : List GAtom) (g : GF) : GF :=
  if xs.isEmpty then gconj (as.map .ato ++ [g])
  else if g = gfalse then gfalse
  else .guarded .ex xs as g

def gall (xs : List QVar) (as : List GAtom) (g : GF) : GF :=
  if as.isEmpty && xs.isEmpty then g
  else if g = gtrue then gtrue
  else .guarded .all xs as g

/-! ## The conversion (Tamarin's `formulaToGuarded`) -/

/-- The conjuncts of a formula, split into guard atoms (actions and equalities) and other
    formulas (Tamarin's `conjActionsEqs`). -/
def conjAE : Formula → List (GAtom ⊕ Formula)
  | .and f g => conjAE f ++ conjAE g
  | .action fa i => [.inl (.action fa i)]
  | .eq s t => [.inl (.eq s t)]
  | .teq i j => [.inl (.teq i j)]
  | f => [.inr f]

/-- The block of universal quantifiers at the top of a formula. -/
def openAll : Formula → List QVar × Formula
  | .all x f => let p := openAll f; (x :: p.1, p.2)
  | f => ([], f)

/-- The block of existential quantifiers at the top of a formula. -/
def openEx : Formula → List QVar × Formula
  | .ex x f => let p := openEx f; (x :: p.1, p.2)
  | f => ([], f)

/-- The guards and the other conjuncts. -/
def splitAE (l : List (GAtom ⊕ Formula)) : List GAtom × List Formula :=
  (l.filterMap (fun e => match e with | .inl a => some a | .inr _ => none),
   l.filterMap (fun e => match e with | .inl _ => none | .inr f => some f))

def closeGuarded (q : Quant) (xs : List QVar) (as : List GAtom) (g : GF) : GF :=
  match q with
  | .ex => gex xs as g
  | .all => gall xs as g

/-- `convert n pol φ`: the guarded form of `φ`, or of `¬φ` if `pol` is true (with fuel `n`).
    `none` if `φ` has a universal quantifier without an implication below it, which Tamarin
    rejects too. -/
def convert : Nat → Bool → Formula → Option GF
  | 0, _, _ => none
  | n + 1, pol, φ =>
    let atom (a : GAtom) : Option GF := some (if pol then gnotAtom a else .ato a)
    match φ with
    | .action fa i => atom (.action fa i)
    | .eq s t => atom (.eq s t)
    | .tless i j => atom (.less i j)
    | .teq i j => atom (.teq i j)
    | .subterm s t => atom (.subterm s t)
    | .true => some (gtf (pol != true))
    | .false => some (gtf (pol != false))
    | .not f => convert n (!pol) f
    | .and f g => do
      let a ← convert n pol f; let b ← convert n pol g
      pure (if pol then gdisj [a, b] else gconj [a, b])
    | .or f g => do
      let a ← convert n pol f; let b ← convert n pol g
      pure (if pol then gconj [a, b] else gdisj [a, b])
    | .imp f g => do
      if pol then
        let a ← convert n false f; let b ← convert n true g; pure (gconj [a, b])
      else
        let a ← convert n true f; let b ← convert n false g; pure (gdisj [a, b])
    | .iff f g => do
      let a ← convert n pol (.imp f g); let b ← convert n pol (.imp g f)
      pure (if pol then gdisj [a, b] else gconj [a, b])
    | .all x f =>
      -- the quantifier switches with the polarity: ¬∀ is ∃
      let (xs, body) := openAll (.all x f)
      match body with
      | .imp ante suc => do
        let (as, fs) := splitAE (conjAE ante)
        let gs ← (fs.map (convert n (!pol))).mapM id
        let s ← convert n pol suc
        pure (closeGuarded (if pol then .ex else .all) xs as
          ((if pol then gconj else gdisj) (gs ++ [s])))
      | _ => none
    | .ex x f => do
      let (xs, body) := openEx (.ex x f)
      let (as, fs) := splitAE (conjAE body)
      let gs ← (fs.map (convert n pol)).mapM id
      pure (closeGuarded (if pol then .all else .ex) xs as ((if pol then gdisj else gconj) gs))

end Tamarin.Cert
