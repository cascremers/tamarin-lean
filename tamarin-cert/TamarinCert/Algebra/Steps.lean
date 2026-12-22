/-
  Rewriting in the semantics and rewriting in `tamarin-algebra`.

  `Replay/Algebra.lean` reads a term of an algebra signature as a message (`Names.term`) and
  shows that an algebra reduction is an equality modulo the local equations. This file is the
  two-way correspondence, for a rule table `R` of the algebra library that is, rule by rule,
  the local list of rewrite rules `E` (`Exact`, from the Boolean `exactChecks`; for the
  rewrite rules of a signature `R` is the table that the library reads from the list of
  these rules, `ruleChecks` of `Cert/Algebra/Query.lean`):

  * `step_lower`: an algebra step is a local step, between the messages that the two terms
    denote (for every reading of the variables; C and AC symbols included);
  * `step_lift`: a local step from the message of a *live* term (ground, over names that
    are read injectively) is the image of an algebra step to a live term. This needs that
    the reading is injective on live terms (`term_injective`): a rule matches the message
    exactly when it matches the term.

  Normal forms, which are modulo the axioms of C and AC symbols, are in
  `Cert/Algebra/Modulo.lean`.
-/
import TamarinBridge.Algebra
import TamarinShared.Common

namespace Tamarin.Cert.Algebra

open Tamarin.Semantics Tamarin.Replay.Algebra
open TamarinAlgebra (HasSort EquivB Variable Substitution)
open TamarinAlgebra.Rewriting (ruleRoot Reduces Normal NormalForm StepModulo)

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

variable {FN PN : Type} [DecidableEq FN] [DecidableEq PN]
variable {s : TamarinAlgebra.Signature}

local notation "AStep" => TamarinAlgebra.Rewriting.Step

/-! ## Lists of arguments -/

theorem ofFn_inj {α : Type} {k : Nat} {f g : Fin k → α} (h : List.ofFn f = List.ofFn g) : f = g := by
  funext i
  have : (List.ofFn f)[i.val]? = (List.ofFn g)[i.val]? := by rw [h]
  simpa using this

theorem take_getElem_drop {α : Type} (l : List α) (i : Nat) (h : i < l.length) :
    l = l.take i ++ l[i] :: l.drop (i + 1) := by
  have := List.take_append_drop i l
  rw [List.drop_eq_getElem_cons h] at this
  exact this.symm

theorem ofFn_update {α : Type} {k : Nat} (g : Fin k → α) (pre post : List α) (x u : α)
    (h : List.ofFn g = pre ++ x :: post) (i : Fin k) (hi : i.val = pre.length) :
    g i = x ∧ List.ofFn (fun j => if j = i then u else g j) = pre ++ u :: post := by
  have hlen : k = pre.length + (post.length + 1) := by
    have := congrArg List.length h
    simpa using this
  constructor
  · have : (List.ofFn g)[i.val]'(by simp) = x := by
      simp only [h]
      rw [List.getElem_append_right (by omega)]
      simp [hi]
    simpa using this
  · apply List.ext_getElem
    · simp only [List.length_ofFn, List.length_append, List.length_cons]; omega
    · intro j h1 h2
      simp only [List.getElem_ofFn]
      have hg : g ⟨j, by simpa using h1⟩ = (pre ++ x :: post)[j]'(by simp at h2 ⊢; omega) := by
        rw [← List.getElem_ofFn (f := g) (i := j) (by simpa using h1)]
        simp only [h]
      by_cases hj : j = pre.length
      · subst hj
        have : (⟨pre.length, by simpa using h1⟩ : Fin k) = i := Fin.ext hi.symm
        simp [this]
      · have : (⟨j, by simpa using h1⟩ : Fin k) ≠ i := fun e => hj (by rw [← hi, ← e])
        simp only [this, ↓reduceIte]
        rw [hg]
        by_cases hlt : j < pre.length
        · rw [List.getElem_append_left hlt, List.getElem_append_left hlt]
        · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
          have : j - pre.length = (j - pre.length - 1) + 1 := by omega
          rw [List.getElem_cons, List.getElem_cons]
          simp [show ¬ (j - pre.length = 0) by omega]

/-! ## Terms: atoms, live terms -/

/-- Every name of the term satisfies `P`. -/
def Atoms (P : s.Atom → Prop) : TamarinAlgebra.Term s → Prop
  | .var _ => True
  | .atom a => P a
  | .free _ args => ∀ i, Atoms P (args i)
  | .comm _ a b | .ac _ a b => Atoms P a ∧ Atoms P b

/-- A ground term over the names `A`. -/
def Live (A : s.Atom → Prop) : TamarinAlgebra.Term s → Prop
  | .var _ => False
  | .atom a => A a
  | .free _ args => ∀ i, Live A (args i)
  | .comm _ a b | .ac _ a b => Live A a ∧ Live A b

theorem Atoms.mono {P Q : s.Atom → Prop} (h : ∀ a, P a → Q a) : ∀ {t : TamarinAlgebra.Term s}, Atoms P t → Atoms Q t := by
  intro t
  induction t with
  | var => exact fun _ => trivial
  | atom a => exact h a
  | free f args ih => exact fun ht i => ih i (ht i)
  | comm _ _ _ ia ib | ac _ _ _ ia ib => exact fun ht => ⟨ia ht.1, ib ht.2⟩

theorem atoms_of_noAtoms (P : s.Atom → Prop) : ∀ {t : TamarinAlgebra.Term s}, noAtoms t = true → Atoms P t := by
  intro t
  induction t with
  | var => exact fun _ => trivial
  | atom a => intro h; cases h
  | free f args ih =>
    intro h i
    exact ih i (List.all_eq_true.mp h _ (List.mem_ofFn.mpr ⟨i, rfl⟩))
  | comm _ _ _ ia ib | ac _ _ _ ia ib =>
    intro h
    obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp h
    exact ⟨ia ha, ib hb⟩

/-- An instance by live terms of a term over the names `A` is live. -/
theorem live_subst {A : s.Atom → Prop} {ρ : Variable → TamarinAlgebra.Term s} : ∀ {t : TamarinAlgebra.Term s}, Atoms A t →
    (∀ v, t.Occurs v → Live A (ρ v)) → Live A (t.subst ρ) := by
  intro t
  induction t with
  | var v => exact fun _ h => h v rfl
  | atom a => exact fun h _ => h
  | free f args ih => exact fun ht h i => ih i (ht i) (fun v hv => h v ⟨i, hv⟩)
  | comm _ _ _ ia ib | ac _ _ _ ia ib =>
    exact fun ht h => ⟨ia ht.1 (fun v hv => h v (.inl hv)), ib ht.2 (fun v hv => h v (.inr hv))⟩

/-- The values of the variables of a live instance are live. -/
theorem live_of_subst {A : s.Atom → Prop} {ρ : Variable → TamarinAlgebra.Term s} : ∀ {t : TamarinAlgebra.Term s},
    Live A (t.subst ρ) → ∀ v, t.Occurs v → Live A (ρ v) := by
  intro t
  induction t with
  | var w => intro h v hv; cases hv; exact h
  | atom a => intro _ v hv; cases hv
  | free f args ih => intro h v ⟨i, hv⟩; exact ih i (h i) v hv
  | comm _ _ _ ia ib | ac _ _ _ ia ib =>
    intro h v hv
    rcases hv with hv | hv
    · exact ia h.1 v hv
    · exact ib h.2 v hv

theorem subst_congr {ρ ρ' : Variable → TamarinAlgebra.Term s} : ∀ {t : TamarinAlgebra.Term s}, (∀ v, t.Occurs v → ρ v = ρ' v) →
    t.subst ρ = t.subst ρ' := by
  intro t
  induction t with
  | var v => exact fun h => h v rfl
  | atom a => exact fun _ => rfl
  | free f args ih =>
    intro h
    simp only [TamarinAlgebra.Term.subst]
    congr 1
    funext i
    exact ih i (fun v hv => h v ⟨i, hv⟩)
  | comm _ _ _ ia ib | ac _ _ _ ia ib =>
    intro h
    simp only [TamarinAlgebra.Term.subst]
    rw [ia (fun v hv => h v (.inl hv)), ib (fun v hv => h v (.inr hv))]

variable (n : Names FN PN s)

/-! ## The rule table and the local rules -/

/-- A rule side of the library as a side of a local equation: the variable with the
    identifier `i` is the `i`-th variable. Used for sides whose variables have sort *msg*
    (`MsgVars`), on which the identifier determines the variable. (`pattern`, of
    `Replay/Algebra.lean`, numbers the variables of all sorts apart and is compared modulo
    renaming there; here the tables are compared literally.) -/
def patternM (n : Symbols s) : TamarinAlgebra.Term s → EquationTerm
  | .var v => .var v.id
  | .atom _ => .var 0
  | .free f args => .app (n.free f) (List.ofFn fun i => patternM n (args i))
  | .comm f a b => .app (n.comm f) [patternM n a, patternM n b]
  | .ac f a b => .app (n.ac f) [patternM n a, patternM n b]

/-- Every variable of the term has sort *msg*. -/
def MsgVars (t : TamarinAlgebra.Term s) : Prop := ∀ v, t.Occurs v → v.sort = .msg

theorem patternM_inst (t : TamarinAlgebra.Term s) (ρ : Variable → Msg FN PN) (h : noAtoms t = true)
    (hv : MsgVars t) : (patternM n.toSymbols t).inst (fun i => ρ ⟨i, .msg⟩) = n.term ρ t := by
  induction t with
  | var v =>
    have := hv v rfl
    obtain ⟨i, k⟩ := v
    simp only at this
    subst this
    rfl
  | atom => cases h
  | free f args ih =>
    simp only [patternM, EquationTerm.inst_app, Names.term, List.map_ofFn, Function.comp_def]
    congr 2
    funext i
    exact ih i (List.all_eq_true.mp h _ (List.mem_ofFn.mpr ⟨i, rfl⟩)) (fun v hv' => hv v ⟨i, hv'⟩)
  | comm _ _ _ ih jh | ac _ _ _ ih jh =>
    obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp h
    simp [patternM, EquationTerm.inst_app, Names.term, ih ha (fun v hv' => hv v (.inl hv')),
      jh hb (fun v hv' => hv v (.inr hv'))]

/-- A variable of the pattern is the identifier of a variable of the term. -/
theorem patternM_vars (n : Symbols s) : ∀ (p : TamarinAlgebra.Term s), noAtoms p = true →
    ∀ k ∈ (patternM n p).vars, ∃ v, p.Occurs v ∧ k = v.id := by
  intro p
  induction p with
  | var v => intro _ k hk; exact ⟨v, rfl, by simpa [patternM, Semantics.Term.vars] using hk⟩
  | atom x => intro h; cases h
  | free f args ih =>
    intro hno k hk
    simp only [patternM, Semantics.Term.vars_app, List.mem_flatMap, List.mem_ofFn] at hk
    obtain ⟨_, ⟨i, rfl⟩, hk⟩ := hk
    obtain ⟨v, hv, e⟩ := ih i (List.all_eq_true.mp hno _ (List.mem_ofFn.mpr ⟨i, rfl⟩)) k hk
    exact ⟨v, ⟨i, hv⟩, e⟩
  | comm _ c d ic id | ac _ c d ic id =>
    intro hno k hk
    obtain ⟨hc, hd⟩ := Bool.and_eq_true_iff.mp hno
    simp only [patternM, Semantics.Term.vars_app, List.mem_flatMap, List.mem_cons,
      List.not_mem_nil, or_false] at hk
    obtain ⟨_, (rfl | rfl), hk⟩ := hk
    · obtain ⟨v, hv, e⟩ := ic hc k hk; exact ⟨v, .inl hv, e⟩
    · obtain ⟨v, hv, e⟩ := id hd k hk; exact ⟨v, .inr hv, e⟩

/-- Every rule of the table is a local rule, without names and with variables of sort *msg*. -/
def RulesIn (n : Symbols s) (E : List Equation) (R : TamarinAlgebra.Problem s) : Prop :=
  ∀ r ∈ R, noAtoms r.lhs = true ∧ noAtoms r.rhs = true ∧ MsgVars r.lhs ∧ MsgVars r.rhs ∧
    (⟨patternM n r.lhs, patternM n r.rhs⟩ : Equation) ∈ E

/-- **The rule table is the local list of rules**: every rule of the table is a local rule,
    and every local rule is a rule of the table. -/
structure Exact (n : Symbols s) (E : List Equation) (R : TamarinAlgebra.Problem s) : Prop where
  sound : RulesIn n E R
  complete : ∀ e ∈ E, ∃ r ∈ R, e = ⟨patternM n r.lhs, patternM n r.rhs⟩

/-- The Boolean form of `Exact`, evaluated for each theory. -/
def exactChecks (n : Symbols s) (E : List Equation) (R : TamarinAlgebra.Problem s) : Bool :=
  R.all (fun r => noAtoms r.lhs && noAtoms r.rhs &&
    r.lhs.variables.all (fun v => v.sort == .msg) && r.rhs.variables.all (fun v => v.sort == .msg) &&
    E.contains ⟨patternM n r.lhs, patternM n r.rhs⟩) &&
  E.all (fun e => R.any fun r => e == (⟨patternM n r.lhs, patternM n r.rhs⟩ : Equation))

theorem exact_of_checks {n : Symbols s} {E : List Equation} {R : TamarinAlgebra.Problem s}
    (h : exactChecks n E R = true) : Exact n E R := by
  simp only [exactChecks, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, beq_iff_eq,
    List.contains_iff_mem, TamarinAlgebra.Term.mem_variables] at h
  refine ⟨fun r hr => ?_, fun e he => ?_⟩
  · obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h.1 r hr
    exact ⟨h1, h2, h3, h4, h5⟩
  · obtain ⟨r, hr, h3⟩ := h.2 e he
    exact ⟨r, hr, h3⟩

/-! ## An algebra step is a local step -/

variable {n} {E : List Equation} {R : TamarinAlgebra.Problem s}

theorem step_lower (hin : RulesIn n.toSymbols E R) (ρ : Variable → Msg FN PN) {a b : TamarinAlgebra.Term s}
    (h : AStep (ruleRoot R) a b) : Tamarin.Step E (n.term ρ a) (n.term ρ b) := by
  induction h with
  | root h =>
    obtain ⟨r, hr, σ, rfl, rfl⟩ := h
    obtain ⟨hl, hrr, hml, hmr, hmem⟩ := hin r hr
    simp only [Substitution.apply, term_subst]
    rw [← patternM_inst n _ _ hl hml, ← patternM_inst n _ _ hrr hmr]
    exact Tamarin.Step.root hmem _
  | @free f args i u h ih =>
    have hlt : i.val < (List.ofFn fun j => n.term ρ (args j)).length := by simp
    have h1 := take_getElem_drop (List.ofFn fun j => n.term ρ (args j)) i.val hlt
    simp only [List.getElem_ofFn] at h1
    obtain ⟨-, h2⟩ := ofFn_update (fun j => n.term ρ (args j)) _ _ _ (n.term ρ u) h1 i
      (by simp [Nat.min_eq_left (Nat.le_of_lt i.isLt)])
    simp only [Names.term]
    have e : (List.ofFn fun j => n.term ρ (if j = i then u else args j)) =
        List.ofFn (fun j => if j = i then n.term ρ u else n.term ρ (args j)) := by
      congr 1; funext j; split <;> rfl
    rw [e, h2]
    have h3 := Tamarin.Step.arg (R := E) (n.free f)
      ((List.ofFn fun j => n.term ρ (args j)).take i.val)
      ((List.ofFn fun j => n.term ρ (args j)).drop (i.val + 1)) ih
    rwa [← h1] at h3
  | comm_left _ c _ ih | ac_left _ c _ ih => exact Tamarin.Step.arg _ [] [n.term ρ c] ih
  | comm_right _ c _ ih | ac_right _ c _ ih => exact Tamarin.Step.arg _ [n.term ρ c] [] ih

/-- An algebra step is a step modulo the axioms. -/
theorem stepModulo_of_step {root : TamarinAlgebra.Rewriting.Root s} {a b : TamarinAlgebra.Term s}
    (h : AStep root a b) : StepModulo root a b := ⟨a, b, .refl a, h, .refl b⟩

/-! ## Live terms are read injectively -/

/-- The symbols of the signature have different names. -/
structure SymbolsInjective (n : Symbols s) : Prop where
  free : ∀ f g, n.free f = n.free g → f = g
  comm : ∀ f g, n.comm f = n.comm g → f = g
  ac : ∀ f g, n.ac f = n.ac g → f = g
  free_comm : ∀ f g, n.free f ≠ n.comm g
  free_ac : ∀ f g, n.free f ≠ n.ac g
  comm_ac : ∀ f g, n.comm f ≠ n.ac g

/-- The names `A` are read injectively, as messages that are not applications. -/
structure AtomsInjective (n : Names FN PN s) (A : s.Atom → Prop) : Prop where
  inj : ∀ a b, A a → A b → n.atom a = n.atom b → a = b
  notApp : ∀ a, A a → ∀ f args, n.atom a ≠ .app f args

variable {A : s.Atom → Prop}

section Lift

variable (hsym : SymbolsInjective n.toSymbols) (hat : AtomsInjective n A)
include hsym hat

/-- **Live terms with the same message are the same term.** -/
theorem term_injective (ρ : Variable → Msg FN PN) : ∀ {a b : TamarinAlgebra.Term s}, Live A a → Live A b →
    n.term ρ a = n.term ρ b → a = b := by
  intro a
  induction a with
  | var v => exact fun h => h.elim
  | atom x =>
    intro b ha hb h
    cases b with
    | var => exact hb.elim
    | atom y => rw [hat.inj x y ha hb h]
    | free g args => exact absurd h (hat.notApp x ha _ _)
    | comm g c d => exact absurd h (hat.notApp x ha _ _)
    | ac g c d => exact absurd h (hat.notApp x ha _ _)
  | free f args ih =>
    intro b ha hb h
    cases b with
    | var => exact hb.elim
    | atom y => exact absurd h.symm (hat.notApp y hb _ _)
    | free g args' =>
      simp only [Names.term, Semantics.Term.app.injEq] at h
      obtain rfl := hsym.free _ _ h.1
      congr 1
      funext i
      exact ih i (ha i) (hb i) (congrFun (ofFn_inj h.2) i)
    | comm g c d =>
      simp only [Names.term, Semantics.Term.app.injEq] at h
      exact absurd h.1 (hsym.free_comm _ _)
    | ac g c d =>
      simp only [Names.term, Semantics.Term.app.injEq] at h
      exact absurd h.1 (hsym.free_ac _ _)
  | comm f c d ic id =>
    intro b ha hb h
    cases b with
    | var => exact hb.elim
    | atom y => exact absurd h.symm (hat.notApp y hb _ _)
    | free g args' =>
      simp only [Names.term, Semantics.Term.app.injEq] at h
      exact absurd h.1.symm (hsym.free_comm _ _)
    | comm g c' d' =>
      simp only [Names.term, Semantics.Term.app.injEq, List.cons.injEq, and_true] at h
      obtain rfl := hsym.comm _ _ h.1
      rw [ic ha.1 hb.1 h.2.1, id ha.2 hb.2 h.2.2]
    | ac g c' d' =>
      simp only [Names.term, Semantics.Term.app.injEq] at h
      exact absurd h.1 (hsym.comm_ac _ _)
  | ac f c d ic id =>
    intro b ha hb h
    cases b with
    | var => exact hb.elim
    | atom y => exact absurd h.symm (hat.notApp y hb _ _)
    | free g args' =>
      simp only [Names.term, Semantics.Term.app.injEq] at h
      exact absurd h.1.symm (hsym.free_ac _ _)
    | comm g c' d' =>
      simp only [Names.term, Semantics.Term.app.injEq] at h
      exact absurd h.1.symm (hsym.comm_ac _ _)
    | ac g c' d' =>
      simp only [Names.term, Semantics.Term.app.injEq, List.cons.injEq, and_true] at h
      obtain rfl := hsym.ac _ _ h.1
      rw [ic ha.1 hb.1 h.2.1, id ha.2 hb.2 h.2.2]

/-! ## A local step is an algebra step -/

open Classical in
/-- The live term of a message, if there is one. -/
noncomputable def pick (n : Names FN PN s) (A : s.Atom → Prop) (ρ : Variable → Msg FN PN)
    (m : Msg FN PN) : TamarinAlgebra.Term s :=
  if h : ∃ a, Live A a ∧ n.term ρ a = m then h.choose else .var ⟨0, .msg⟩

/-- **Matching.** A live term whose message is an instance of a pattern is the instance of
    the pattern by live terms of the values. -/
theorem match_live (ρ : Variable → Msg FN PN) (θ : Nat → Msg FN PN) : ∀ (p : TamarinAlgebra.Term s),
    noAtoms p = true → ∀ a, Live A a → n.term ρ a = (patternM n.toSymbols p).inst θ →
    a = p.subst (fun v => pick n A ρ (θ v.id)) ∧
    ∀ v, p.Occurs v → Live A (pick n A ρ (θ v.id)) ∧
      n.term ρ (pick n A ρ (θ v.id)) = θ v.id := by
  intro p
  induction p with
  | var v =>
    intro _ a ha h
    simp only [patternM, EquationTerm.inst_var] at h
    have hex : ∃ a, Live A a ∧ n.term ρ a = θ v.id := ⟨a, ha, h⟩
    have hp : pick n A ρ (θ v.id) = hex.choose := by simp [pick, hex]
    have hc := hex.choose_spec
    refine ⟨?_, ?_⟩
    · simp only [TamarinAlgebra.Term.subst, hp]
      exact term_injective hsym hat ρ ha hc.1 (h.trans hc.2.symm)
    · intro w hw
      cases hw
      rw [hp]
      exact hc
  | atom x => intro h; cases h
  | free f args ih =>
    intro hno a ha h
    have hno' : ∀ i, noAtoms (args i) = true :=
      fun i => List.all_eq_true.mp hno _ (List.mem_ofFn.mpr ⟨i, rfl⟩)
    simp only [patternM, EquationTerm.inst_app, List.map_ofFn, Function.comp_def] at h
    cases a with
    | var => exact ha.elim
    | atom y => exact absurd h (hat.notApp y ha _ _)
    | free g args' =>
      simp only [Names.term, Semantics.Term.app.injEq] at h
      obtain rfl := hsym.free _ _ h.1
      have hi := fun i => ih i (hno' i) (args' i) (ha i) (congrFun (ofFn_inj h.2) i)
      refine ⟨?_, ?_⟩
      · simp only [TamarinAlgebra.Term.subst]
        congr 1
        funext i
        exact (hi i).1
      · rintro v ⟨i, hv⟩
        exact (hi i).2 v hv
    | comm g c d =>
      simp only [Names.term, Semantics.Term.app.injEq] at h
      exact absurd h.1.symm (hsym.free_comm _ _)
    | ac g c d =>
      simp only [Names.term, Semantics.Term.app.injEq] at h
      exact absurd h.1.symm (hsym.free_ac _ _)
  | comm f c d ic id =>
    intro hno a ha h
    obtain ⟨hc, hd⟩ := Bool.and_eq_true_iff.mp hno
    simp only [patternM, EquationTerm.inst_app, List.map_cons, List.map_nil] at h
    cases a with
    | var => exact ha.elim
    | atom y => exact absurd h (hat.notApp y ha _ _)
    | free g args' =>
      simp only [Names.term, Semantics.Term.app.injEq] at h
      exact absurd h.1 (hsym.free_comm _ _)
    | comm g c' d' =>
      simp only [Names.term, Semantics.Term.app.injEq, List.cons.injEq, and_true] at h
      obtain rfl := hsym.comm _ _ h.1
      have h1 := ic hc c' ha.1 h.2.1
      have h2 := id hd d' ha.2 h.2.2
      refine ⟨?_, ?_⟩
      · simp only [TamarinAlgebra.Term.subst]
        rw [← h1.1, ← h2.1]
      · rintro v (hv | hv)
        · exact h1.2 v hv
        · exact h2.2 v hv
    | ac g c' d' =>
      simp only [Names.term, Semantics.Term.app.injEq] at h
      exact absurd h.1.symm (hsym.comm_ac _ _)
  | ac f c d ic id =>
    intro hno a ha h
    obtain ⟨hc, hd⟩ := Bool.and_eq_true_iff.mp hno
    simp only [patternM, EquationTerm.inst_app, List.map_cons, List.map_nil] at h
    cases a with
    | var => exact ha.elim
    | atom y => exact absurd h (hat.notApp y ha _ _)
    | free g args' =>
      simp only [Names.term, Semantics.Term.app.injEq] at h
      exact absurd h.1 (hsym.free_ac _ _)
    | comm g c' d' =>
      simp only [Names.term, Semantics.Term.app.injEq] at h
      exact absurd h.1 (hsym.comm_ac _ _)
    | ac g c' d' =>
      simp only [Names.term, Semantics.Term.app.injEq, List.cons.injEq, and_true] at h
      obtain rfl := hsym.ac _ _ h.1
      have h1 := ic hc c' ha.1 h.2.1
      have h2 := id hd d' ha.2 h.2.2
      refine ⟨?_, ?_⟩
      · simp only [TamarinAlgebra.Term.subst]
        rw [← h1.1, ← h2.1]
      · rintro v (hv | hv)
        · exact h1.2 v hv
        · exact h2.2 v hv

variable (hex : Exact n.toSymbols E R) (hbound : TamarinAlgebra.ReferenceReduction.Bound R)
  (hlive : ∀ a : TamarinAlgebra.Term s, Live A a → HasSort a .msg)
include hex hbound hlive

/-- **A local step from the message of a live term is an algebra step to a live term.** -/
theorem step_lift (ρ : Variable → Msg FN PN) {m m' : Msg FN PN} (h : Tamarin.Step E m m') :
    ∀ a : TamarinAlgebra.Term s, Live A a → n.term ρ a = m →
      ∃ a', AStep (ruleRoot R) a a' ∧ Live A a' ∧ n.term ρ a' = m' := by
  induction h with
  | @root e he θ =>
    intro a ha hm
    obtain ⟨r, hr, rfl⟩ := hex.complete e he
    obtain ⟨hl, hrr, hml, hmr, -⟩ := hex.sound r hr
    obtain ⟨heq, hvars⟩ := match_live hsym hat ρ θ r.lhs hl a ha hm
    let σ : Substitution s :=
      { image := fun v => if v ∈ r.lhs.variables then pick n A ρ (θ v.id) else .var v
        support := r.lhs.variables
        outside := fun v hv => by simp [hv]
        sorted := fun v => by
          by_cases hv : v ∈ r.lhs.variables
          · have ho := (TamarinAlgebra.Term.mem_variables _ _).mp hv
            simp only [hv, ite_true]
            rw [hml v ho]
            exact hlive _ (hvars v ho).1
          · simp only [hv, ite_false]; exact .var v }
    have hσl : ∀ v, r.lhs.Occurs v → σ.image v = pick n A ρ (θ v.id) := by
      intro v hv
      simp [σ, (TamarinAlgebra.Term.mem_variables _ _).mpr hv]
    have hσr : ∀ v, r.rhs.Occurs v → σ.image v = pick n A ρ (θ v.id) :=
      fun v hv => hσl v (hbound r hr v hv)
    refine ⟨σ.apply r.rhs, .root ⟨r, hr, σ, ?_, rfl⟩, ?_, ?_⟩
    · rw [heq]
      exact (subst_congr hσl).symm
    · apply live_subst (atoms_of_noAtoms A hrr)
      intro v hv
      rw [hσr v hv]
      exact (hvars v (hbound r hr v hv)).1
    · simp only [Substitution.apply, term_subst]
      rw [← patternM_inst n _ _ hrr hmr]
      apply EquationTerm.inst_congr
      intro k hk
      obtain ⟨v, hv, rfl⟩ := patternM_vars n.toSymbols r.rhs hrr k hk
      have hsort := hmr v hv
      obtain ⟨i, vs⟩ := v
      simp only at hsort
      subst hsort
      simp only []
      rw [hσr _ hv]
      exact (hvars _ (hbound r hr _ hv)).2
  | @arg x x' f pre post h ih =>
    intro a ha hm
    cases a with
    | var => exact ha.elim
    | atom y => exact absurd hm (hat.notApp y ha _ _)
    | free g args =>
      simp only [Names.term, Semantics.Term.app.injEq] at hm
      obtain ⟨hf, hargs⟩ := hm
      have hlen : s.arity g = pre.length + (post.length + 1) := by
        have := congrArg List.length hargs
        simpa using this
      let i : Fin (s.arity g) := ⟨pre.length, by omega⟩
      obtain ⟨hi, -⟩ := ofFn_update (fun j => n.term ρ (args j)) pre post x x hargs i rfl
      obtain ⟨u, hu, hul, hum⟩ := ih (args i) (ha i) hi
      refine ⟨_, .free g args i hu, ?_, ?_⟩
      · intro j
        by_cases hj : j = i
        · simp only [hj, ite_true]; exact hul
        · simp only [hj, ite_false]; exact ha j
      · simp only [Names.term, hf]
        congr 1
        have e : (List.ofFn fun j => n.term ρ (if j = i then u else args j)) =
            List.ofFn (fun j => if j = i then x' else n.term ρ (args j)) := by
          congr 1; funext j; split
          · exact hum
          · rfl
        rw [e]
        exact (ofFn_update (fun j => n.term ρ (args j)) pre post x x' hargs i rfl).2
    | comm g c d =>
      simp only [Names.term, Semantics.Term.app.injEq] at hm
      obtain ⟨hf, hargs⟩ := hm
      match pre, hargs with
      | [], hargs =>
        simp only [List.nil_append, List.cons.injEq] at hargs
        obtain ⟨u, hu, hul, hum⟩ := ih c ha.1 hargs.1
        exact ⟨_, .comm_left g d hu, ⟨hul, ha.2⟩, by simp [Names.term, hf, hum, ← hargs.2]⟩
      | [y], hargs =>
        simp only [List.cons_append, List.nil_append, List.cons.injEq] at hargs
        obtain ⟨u, hu, hul, hum⟩ := ih d ha.2 hargs.2.1
        exact ⟨_, .comm_right g c hu, ⟨ha.1, hul⟩, by simp [Names.term, hf, hum, ← hargs.1, ← hargs.2.2]⟩
      | _ :: _ :: _, hargs => simp at hargs
    | ac g c d =>
      simp only [Names.term, Semantics.Term.app.injEq] at hm
      obtain ⟨hf, hargs⟩ := hm
      match pre, hargs with
      | [], hargs =>
        simp only [List.nil_append, List.cons.injEq] at hargs
        obtain ⟨u, hu, hul, hum⟩ := ih c ha.1 hargs.1
        exact ⟨_, .ac_left g d hu, ⟨hul, ha.2⟩, by simp [Names.term, hf, hum, ← hargs.2]⟩
      | [y], hargs =>
        simp only [List.cons_append, List.nil_append, List.cons.injEq] at hargs
        obtain ⟨u, hu, hul, hum⟩ := ih d ha.2 hargs.2.1
        exact ⟨_, .ac_right g c hu, ⟨ha.1, hul⟩, by simp [Names.term, hf, hum, ← hargs.1, ← hargs.2.2]⟩
      | _ :: _ :: _, hargs => simp at hargs

end Lift

end Tamarin.Cert.Algebra
