import TamarinAlgebra.Contract
import TamarinShared.AlgebraRules

/-! # Transporting certified algebra reductions into replay

An algebra symbol denotes a local function name. Its C/AC laws and its rewrite
rules must hold in the local equational theory. These obligations are per theory,
independent of the terms or the reducer's choice of representative modulo AC.
-/
namespace Tamarin.Replay.Algebra

open Tamarin.Semantics
open TamarinAlgebra.Rewriting (Reduces)

/-- The symbol interpretation of a backend signature. Rule tables are compared through it
alone: a rule contains no name. -/
structure Symbols (s : TamarinAlgebra.Signature) where
  free : s.FreeSym → FunctionSymbolName
  comm : s.CSym → FunctionSymbolName
  ac : s.ACSym → FunctionSymbolName

/-- The symbol and name interpretation of a backend signature, in the messages over the fresh
values `FN` and the public constants `PN` (the replay uses `GTerm`: numbers and strings). -/
structure Names (FN PN : Type) (s : TamarinAlgebra.Signature) extends Symbols s where
  atom : s.Atom → Msg FN PN

variable {FN PN : Type} [DecidableEq FN] [DecidableEq PN]
variable {s : TamarinAlgebra.Signature} (n : Names FN PN s)

def Names.term (n : Names FN PN s) (ρ : TamarinAlgebra.Variable → Msg FN PN) :
    TamarinAlgebra.Term s → Msg FN PN
  | .var v => ρ v
  | .atom a => n.atom a
  | .free f args => .app (n.free f) (List.ofFn fun i => n.term ρ (args i))
  | .comm f a b => .app (n.comm f) [n.term ρ a, n.term ρ b]
  | .ac f a b => .app (n.ac f) [n.term ρ a, n.term ρ b]

omit [DecidableEq FN] [DecidableEq PN] in
theorem term_subst (ρ : TamarinAlgebra.Variable → Msg FN PN)
    (σ : TamarinAlgebra.Variable → TamarinAlgebra.Term s) (t : TamarinAlgebra.Term s) :
    n.term ρ (t.subst σ) = n.term (fun v => n.term ρ (σ v)) t := by
  induction t with
  | var | atom => rfl
  | free f args ih => simp only [TamarinAlgebra.Term.subst, Names.term, ih]
  | comm _ _ _ ia ib | ac _ _ _ ia ib =>
    simp only [TamarinAlgebra.Term.subst, Names.term, ia, ib]

/-- A rule's variables are sorted in the algebra library. Keep distinct variables
distinct even if they have the same numerical identifier in different sorts. -/
def variableIndex (v : TamarinAlgebra.Variable) : Nat :=
  v.id * 5 + (match v.sort with | .msg => 0 | .pub => 1 | .fresh => 2 | .nat => 3 | .node => 4)

def variableAt (i : Nat) : TamarinAlgebra.Variable :=
  ⟨i / 5, match i % 5 with | 0 => .msg | 1 => .pub | 2 => .fresh | 3 => .nat | _ => .node⟩

theorem variableAt_index (v : TamarinAlgebra.Variable) : variableAt (variableIndex v) = v := by
  obtain ⟨i, s⟩ := v
  cases s <;> simp [variableAt, variableIndex] <;> omega

/-- Rules contain no rigid names. The separate check below rules out the dummy
pattern in the atom case before the pattern can be used as a local equation. -/
def pattern (n : Symbols s) (t : TamarinAlgebra.Term s) : EquationTerm :=
  match t with
  | .var v => .var (variableIndex v)
  | .atom _ => .var 0
  | .free f args => .app (n.free f) (List.ofFn fun i => pattern n (args i))
  | .comm f a b => .app (n.comm f) [pattern n a, pattern n b]
  | .ac f a b => .app (n.ac f) [pattern n a, pattern n b]

def noAtoms : TamarinAlgebra.Term s → Bool
  | .var _ => true
  | .atom _ => false
  | .free _ args => (List.ofFn fun i => noAtoms (args i)).all id
  | .comm _ a b | .ac _ a b => noAtoms a && noAtoms b

omit [DecidableEq FN] [DecidableEq PN] in
theorem pattern_inst (t : TamarinAlgebra.Term s) (ρ : TamarinAlgebra.Variable → Msg FN PN)
    (h : noAtoms t = true) : (pattern n.toSymbols t).inst (ρ ∘ variableAt) = n.term ρ t := by
  induction t with
  | var v => simp [pattern, EquationTerm.inst_var, Names.term, variableAt_index]
  | atom => cases h
  | free f args ih =>
    simp only [pattern, EquationTerm.inst_app, Names.term, List.map_ofFn, Function.comp_def]
    congr 2
    funext i
    exact ih i (List.all_eq_true.mp h _ (List.mem_ofFn.mpr ⟨i, rfl⟩))
  | comm _ _ _ ih jh | ac _ _ _ ih jh =>
    obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp h
    simp [pattern, EquationTerm.inst_app, Names.term, ih ha, jh hb]

/-- Test the backend's actual decoded rules against the local equation list.
The check can also accept a derived rule via the local symbolic rewrite checker. -/
def ruleChecks (n : Symbols s) (E : List Equation) (r : TamarinAlgebra.Equation s) : Bool :=
  let p : Equation := ⟨pattern n r.lhs, pattern n r.rhs⟩
  noAtoms r.lhs && noAtoms r.rhs && (E.contains p || schemaChecks E p)

theorem rules_of_check {E : List Equation} {R : TamarinAlgebra.Problem s}
    (ok : R.all (ruleChecks n.toSymbols E) = true) (r : TamarinAlgebra.Equation s) (hr : r ∈ R)
    (ρ : TamarinAlgebra.Variable → Msg FN PN) : EqE E (n.term ρ r.lhs) (n.term ρ r.rhs) := by
  let p : Equation := ⟨pattern n.toSymbols r.lhs, pattern n.toSymbols r.rhs⟩
  obtain ⟨hab, hp⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp ok r hr)
  obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp hab
  rw [← pattern_inst n _ ρ ha, ← pattern_inst n _ ρ hb]
  change EqE E (p.lhs.inst _) (p.rhs.inst _)
  rcases Bool.or_eq_true_iff.mp hp with he | hd
  · exact .step (.root (List.contains_iff_mem.mp he) _)
  · exact schema_sound hd _

private abbrev bin (f : FunctionSymbolName) (a b : Msg FN PN) : Msg FN PN := .app f [a,b]

/-- Each law used by the backend has a proof about the local messages. -/
structure Laws (E : List Equation) (R : TamarinAlgebra.Problem s) : Prop where
  comm_swap : ∀ f (a b : Msg FN PN), EqE E (bin (n.comm f) a b) (bin (n.comm f) b a)
  ac_swap : ∀ f (a b : Msg FN PN), EqE E (bin (n.ac f) a b) (bin (n.ac f) b a)
  ac_assoc : ∀ f (a b c : Msg FN PN), EqE E (bin (n.ac f) (bin (n.ac f) a b) c)
    (bin (n.ac f) a (bin (n.ac f) b c))
  rule : ∀ r ∈ R, ∀ ρ, EqE E (n.term ρ r.lhs) (n.term ρ r.rhs)

private theorem ofFn_congr {E : List Equation} (f : FunctionSymbolName) {k : Nat}
    (a b : Fin k → Msg FN PN) (h : ∀ i, EqE E (a i) (b i)) :
    EqE E (.app f (List.ofFn a)) (.app f (List.ofFn b)) := by
  simpa only [List.nil_append, List.map_ofFn, Function.comp_def, id_eq] using
    EqE.mapArgsCongr f a b [] (List.ofFn (id : Fin k → Fin k)) (fun i _ => h i)

variable {n} {E : List Equation} {R : TamarinAlgebra.Problem s} (laws : Laws n E R)
    (ρ : TamarinAlgebra.Variable → Msg FN PN) {a b : TamarinAlgebra.Term s}

include laws
private theorem basis (h : TamarinAlgebra.EquivB a b) : EqE E (n.term ρ a) (n.term ρ b) := by
  induction h with
  | refl => exact .refl _
  | symm _ ih => exact ih.symm
  | trans _ _ ih jh => exact ih.trans jh
  | free f a b _ ih => exact ofFn_congr _ _ _ ih
  | comm_congr _ _ _ ih jh | ac_congr _ _ _ ih jh => exact EqE.sum2 _ ih jh
  | comm_swap _ _ _ => exact laws.comm_swap _ _ _
  | ac_swap _ _ _ => exact laws.ac_swap _ _ _
  | ac_assoc _ _ _ _ => exact laws.ac_assoc _ _ _ _

private theorem step (h : TamarinAlgebra.Rewriting.Step (TamarinAlgebra.Rewriting.ruleRoot R) a b) :
    EqE E (n.term ρ a) (n.term ρ b) := by
  induction h with
  | root h =>
    obtain ⟨r, hr, σ, rfl, rfl⟩ := h
    simpa only [TamarinAlgebra.Substitution.apply, term_subst] using
      (laws.rule r hr (fun v => n.term ρ (σ.image v)))
  | free f args i h ih =>
    apply ofFn_congr
    intro j
    by_cases hj : j = i
    · subst j; simpa using ih
    · simp only [hj, ↓reduceIte]; exact .refl _
  | comm_left _ _ _ ih | ac_left _ _ _ ih => exact EqE.sum2 _ ih (.refl _)
  | comm_right _ _ _ ih | ac_right _ _ _ ih => exact EqE.sum2 _ (.refl _) ih

theorem of_reduces (h : Reduces (TamarinAlgebra.Rewriting.ruleRoot R) a b) :
    EqE E (n.term ρ a) (n.term ρ b) := by
  induction h with
  | basis h => exact basis laws ρ h
  | step h =>
    obtain ⟨_, _, ha, hs, hb⟩ := h
    exact (basis laws ρ ha).trans ((step laws ρ hs).trans (basis laws ρ hb))
  | trans _ _ ih jh => exact ih.trans jh
  | free _ _ _ _ ih => exact ofFn_congr _ _ _ ih
  | comm _ _ _ ih jh | ac _ _ _ ih jh => exact EqE.sum2 _ ih jh

omit laws

/-- A typed reduction reply proves the corresponding local ground equation.
The endpoint checks tie both messages and the rule table to this exact call. -/
theorem of_reduce {T : TamarinAlgebra.Api.Theory} {x y : TamarinAlgebra.Api.Term} {t u : Msg FN PN}
    (n : Names FN PN T.Sig) (ρ : TamarinAlgebra.Variable → Msg FN PN)
    {R : TamarinAlgebra.Problem T.Sig} (table : T.equations = some R) (laws : Laws n E R)
    (input : (T.denote x).map (n.term ρ) = some t)
    (output : (T.denote y).map (n.term ρ) = some u)
    {budget fuel : Nat} (cert : TamarinAlgebra.Api.certify T budget = .accepted)
    (answer : TamarinAlgebra.Api.reduce T x fuel = .answer y) : EqE E t u := by
  obtain ⟨rs, a, b, hr, ha, hb, reply⟩ := TamarinAlgebra.Api.reduce_correct cert answer
  rw [table] at hr
  cases hr
  rw [ha] at input
  rw [hb] at output
  cases input
  cases output
  exact of_reduces laws ρ reply.normalForm.1

end Tamarin.Replay.Algebra
