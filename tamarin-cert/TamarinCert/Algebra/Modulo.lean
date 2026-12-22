/-
  The bridge to `tamarin-algebra` modulo the axioms of C and AC
  symbols.

  `Cert/Algebra/Steps.lean` relates rewriting steps of the library and of the semantics.
  This file is the part modulo the axioms `B` of the library (`EquivB`), with the library's
  normal forms, for a reading `n` of a signature
  under which the local axioms `AC` are the axioms of the library's C and AC symbols
  (`AxiomsExact`, over the symbols `S` of `Cert/AC/Canon.lean`):

  * `equivB_lower`: terms equal modulo `B` denote messages equal modulo `AC`;
  * `eqE_lift`: a message equal modulo `AC` to the message of a live term is the message of
    a live term equal to it modulo `B` (in both directions: `LiftB`);
  * `normal_of_irreducibleMod`, `irreducibleMod_of_normal`: a term whose message is in normal
    form modulo `AC` (`IrreducibleMod`, `Cert/AC/Normal.lean`) is normal, and a live normal
    term denotes a message in normal form modulo `AC`;
  * `eqE_of_reducesMod`: a reduction of the library is an equality modulo the local rules
    and axioms;
  * `exists_normalForm`: every term has a normal form, for a canonical presentation (the
    library's `exists_reply`);
    `live_reducesG`: a reduction from a live term gives a live term (`live_equivB`,
    `live_stepG`).

  `unify_transfer`: **a complete set of unifiers of the library is complete in the
  semantics.** For a problem `p` whose terms are read as theory terms (`tterm`), and every
  valuation `θ` that respects sorts and makes the two sides of each equation equal modulo
  `AC`, there are a unifier `σ` of the set and a valuation `θ'` that respects sorts such
  that, for every variable `v` of the problem, the image of `v` under `σ`, read as a theory
  term, has under `θ'` the value of `v` under `θ`, modulo `AC`; `θ'` is `θ` on the names
  that are not names of variables of these images. The values of `θ` are read
  as live terms (`hrep`); `Typed` (`Cert/Algebra/Transfer.lean`) asks that C and
  AC symbols are declared binary symbols of sort *msg* (so the AC symbol `%+` of the natural
  numbers is not covered).

  `variants_transfer`: **a complete family of variants of the library is complete in the
  semantics.** For a rule table that is the local list of rules (`Exact`) with a canonical
  presentation, let `rows` be a complete family of variants (`CompleteVariants`) of a query
  `q`, read as theory terms. Then for every valuation `θ` that respects sorts and has values
  in normal form modulo `AC` there are a row and a valuation `σ` that respects sorts such
  that each value of the row under `σ` is a message over the signature, in normal form
  modulo `AC`, and equal modulo the rules and `AC` to the value of the query's term under
  `θ`. The proof reads `θ` as a normalised substitution of the library, takes a normal form
  of each instantiated term of the query (`exists_normalForm`), and reads the covering
  instance `δ` of the row back as `σ`: the row's value under `δ` is equal modulo `B` to that
  normal form.
-/
import TamarinCert.Algebra.Transfer
import TamarinCertCore.AC.Normal
import TamarinShared.Common

namespace Tamarin.Cert.Algebra

open Tamarin.Semantics Tamarin.Replay.Algebra
open TamarinAlgebra (HasSort EquivB Variable Substitution Subsort SortId)
open TamarinAlgebra.Rewriting (ruleRoot Reduces Normal NormalForm StepModulo Aligned Observed
  CompleteVariants Normalized)
open TamarinAlgebra.MaudeOperations (CanonicalPresentation)

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

variable {FN PN : Type} [DecidableEq FN] [DecidableEq PN]
variable {s : TamarinAlgebra.Signature}

local notation "AStep" => TamarinAlgebra.Rewriting.Step

/-! ## The axioms -/

/-- **The local axioms `AC` are the axioms of the library's C and AC symbols**, read by `n`:
    `AC` is the axioms of the symbols `S`, every C symbol and every AC symbol of the
    signature is read as one of them, and every symbol of `S` is the reading of one. -/
structure AxiomsExact (n : Symbols s) (S : ACSyms) (AC : List Equation) : Prop where
  ax : ACAxioms S AC
  comm : ∀ f : s.CSym, n.comm f ∈ S.ac ∨ n.comm f ∈ S.c
  ac : ∀ f : s.ACSym, n.ac f ∈ S.ac
  isC : ∀ g ∈ S.c, ∃ f : s.CSym, n.comm f = g
  isAC : ∀ g ∈ S.ac, ∃ f : s.ACSym, n.ac f = g

theorem eqE_app_map {E : List Equation} {α : Type} (f : FunctionSymbolName) (u w : α → Msg FN PN) :
    ∀ (pre : List (Msg FN PN)) (l : List α), (∀ i ∈ l, Semantics.EqE E (u i) (w i)) →
      Semantics.EqE E (.app f (pre ++ l.map u)) (.app f (pre ++ l.map w))
  | pre, [], _ => .refl _
  | pre, i :: rest, h => by
    have h1 : Semantics.EqE E (.app f (pre ++ u i :: rest.map u)) (.app f (pre ++ w i :: rest.map u)) :=
      .cong f pre _ (h i (by simp))
    have h2 := eqE_app_map f u w (pre ++ [w i]) rest (fun x hx => h x (by simp [hx]))
    simp only [List.append_assoc, List.cons_append, List.nil_append] at h2
    simpa using h1.trans h2

theorem eqE_ofFn {E : List Equation} (f : FunctionSymbolName) {k : Nat} (a b : Fin k → Msg FN PN)
    (h : ∀ i, Semantics.EqE E (a i) (b i)) :
    Semantics.EqE E (.app f (List.ofFn a)) (.app f (List.ofFn b)) := by
  simpa only [List.nil_append, List.map_ofFn, Function.comp_def, id_eq] using
    eqE_app_map (E := E) f a b [] (List.ofFn (id : Fin k → Fin k)) (fun i _ => h i)

section Lower

variable {n : Names FN PN s} {S : ACSyms} {AC : List Equation}
  (hx : AxiomsExact n.toSymbols S AC)
include hx

/-- **Terms equal modulo `B` denote messages equal modulo the local axioms.** -/
theorem equivB_lower (ρ : Variable → Msg FN PN) {a b : TamarinAlgebra.Term s} (h : EquivB a b) :
    Semantics.EqE AC (n.term ρ a) (n.term ρ b) := by
  induction h with
  | refl => exact .refl _
  | symm _ ih => exact .symm ih
  | trans _ _ ih jh => exact .trans ih jh
  | free f a b _ ih => exact eqE_ofFn _ _ _ ih
  | comm_congr _ _ _ ih jh | ac_congr _ _ _ ih jh => exact eqE_bin _ ih jh
  | comm_swap f a b => exact hx.ax.eqE_comm (hx.comm f) _ _
  | ac_swap f a b => exact hx.ax.eqE_comm (.inl (hx.ac f)) _ _
  | ac_assoc f a b c => exact .symm (hx.ax.eqE_assoc (hx.ac f) _ _ _)

/-- **A term whose message is in normal form modulo the axioms is normal.** -/
theorem normal_of_irreducibleMod {E : List Equation} {R : TamarinAlgebra.Problem s}
    (hin : RulesIn n.toSymbols E R) (ρ : Variable → Msg FN PN) {a : TamarinAlgebra.Term s}
    (h : IrreducibleMod AC E (n.term ρ a)) : Normal (ruleRoot R) a := by
  rintro u ⟨a', b', hab, hs, -⟩
  exact h _ (equivB_lower hx ρ hab) _ (step_lower hin ρ hs)

/-- **A reduction of the library is an equality modulo the local rules and axioms.** -/
theorem eqE_of_reducesMod {E : List Equation} {R : TamarinAlgebra.Problem s}
    (hin : RulesIn n.toSymbols E R) (ρ : Variable → Msg FN PN) {a b : TamarinAlgebra.Term s}
    (h : Reduces (ruleRoot R) a b) : Semantics.EqE (E ++ AC) (n.term ρ a) (n.term ρ b) := by
  have hB : ∀ {a b : TamarinAlgebra.Term s}, EquivB a b →
      Semantics.EqE (E ++ AC) (n.term ρ a) (n.term ρ b) :=
    fun h => eqE_mono (fun _ he => List.mem_append_right _ he) (equivB_lower hx ρ h)
  induction h with
  | basis h => exact hB h
  | step h =>
    obtain ⟨a', b', h1, hs, h2⟩ := h
    refine .trans (hB h1) (.trans ?_ (hB h2))
    exact eqE_mono (fun _ he => List.mem_append_left _ he)
      ((TamarinDyLean.eqE_iff E).2 (.step (step_lower hin ρ hs)))
  | trans _ _ ih jh => exact .trans ih jh
  | free f a b _ ih => exact eqE_ofFn _ _ _ ih
  | comm f _ _ ih jh | ac f _ _ ih jh => exact eqE_bin _ ih jh

end Lower

/-! ## Lifting equality modulo the axioms to live terms -/

/-- Every live term with the message `m` is equal modulo `B` to a live term with the
    message `m'`. -/
def LiftB (n : Names FN PN s) (A : s.Atom → Prop) (ρ : Variable → Msg FN PN) (m m' : Msg FN PN) : Prop :=
  ∀ a : TamarinAlgebra.Term s, Live A a → n.term ρ a = m →
    ∃ b, Live A b ∧ n.term ρ b = m' ∧ EquivB a b

section Lift

variable {n : Names FN PN s} {A : s.Atom → Prop} {S : ACSyms} {AC : List Equation}
  (hsym : SymbolsInjective n.toSymbols) (hat : AtomsInjective n A)
  (hx : AxiomsExact n.toSymbols S AC) (ρ : Variable → Msg FN PN)

include hat in
theorem liftB_cong {x x' : Msg FN PN} (h : LiftB n A ρ x x') (f : FunctionSymbolName)
    (pre post : List (Msg FN PN)) :
    LiftB n A ρ (.app f (pre ++ x :: post)) (.app f (pre ++ x' :: post)) := by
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
    obtain ⟨u, hul, hum, hB⟩ := h (args i) (ha i) hi
    refine ⟨.free g (fun j => if j = i then u else args j), ?_, ?_, ?_⟩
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
    · refine .free g _ _ (fun j => ?_)
      by_cases hj : j = i
      · simp only [hj, ite_true]; exact hB
      · simp only [hj, ite_false]; exact .refl _
  | comm g c d =>
    simp only [Names.term, Semantics.Term.app.injEq] at hm
    obtain ⟨hf, hargs⟩ := hm
    match pre, hargs with
    | [], hargs =>
      simp only [List.nil_append, List.cons.injEq] at hargs
      obtain ⟨u, hul, hum, hB⟩ := h c ha.1 hargs.1
      exact ⟨.comm g u d, ⟨hul, ha.2⟩, by simp [Names.term, hf, hum, ← hargs.2],
        .comm_congr g hB (.refl d)⟩
    | [y], hargs =>
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at hargs
      obtain ⟨u, hul, hum, hB⟩ := h d ha.2 hargs.2.1
      exact ⟨.comm g c u, ⟨ha.1, hul⟩, by simp [Names.term, hf, hum, ← hargs.1, ← hargs.2.2],
        .comm_congr g (.refl c) hB⟩
    | _ :: _ :: _, hargs => simp at hargs
  | ac g c d =>
    simp only [Names.term, Semantics.Term.app.injEq] at hm
    obtain ⟨hf, hargs⟩ := hm
    match pre, hargs with
    | [], hargs =>
      simp only [List.nil_append, List.cons.injEq] at hargs
      obtain ⟨u, hul, hum, hB⟩ := h c ha.1 hargs.1
      exact ⟨.ac g u d, ⟨hul, ha.2⟩, by simp [Names.term, hf, hum, ← hargs.2],
        .ac_congr g hB (.refl d)⟩
    | [y], hargs =>
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at hargs
      obtain ⟨u, hul, hum, hB⟩ := h d ha.2 hargs.2.1
      exact ⟨.ac g c u, ⟨ha.1, hul⟩, by simp [Names.term, hf, hum, ← hargs.1, ← hargs.2.2],
        .ac_congr g (.refl c) hB⟩
    | _ :: _ :: _, hargs => simp at hargs

include hsym hat hx

/-- A live term whose message is an application of an AC or commutative symbol of `S` to
    two messages is an application of a C or AC symbol with that name. -/
theorem live_bin {g : FunctionSymbolName} (hg : g ∈ S.ac ∨ g ∈ S.c) {a : TamarinAlgebra.Term s}
    (ha : Live A a) {x y : Msg FN PN} (hm : n.term ρ a = .app g [x, y]) :
    (∃ c u v, a = .comm c u v ∧ n.comm c = g ∧ Live A u ∧ Live A v ∧ n.term ρ u = x ∧ n.term ρ v = y) ∨
    (∃ c u v, a = .ac c u v ∧ n.ac c = g ∧ Live A u ∧ Live A v ∧ n.term ρ u = x ∧ n.term ρ v = y) := by
  cases a with
  | var => exact ha.elim
  | atom z => exact absurd hm (hat.notApp z ha _ _)
  | free f args =>
    simp only [Names.term, Semantics.Term.app.injEq] at hm
    rcases hg with hg | hg
    · obtain ⟨c, hc⟩ := hx.isAC g hg
      exact absurd (hm.1.trans hc.symm) (hsym.free_ac f c)
    · obtain ⟨c, hc⟩ := hx.isC g hg
      exact absurd (hm.1.trans hc.symm) (hsym.free_comm f c)
  | comm c u v =>
    simp only [Names.term, Semantics.Term.app.injEq, List.cons.injEq, and_true] at hm
    exact .inl ⟨c, u, v, rfl, hm.1, ha.1, ha.2, hm.2.1, hm.2.2⟩
  | ac c u v =>
    simp only [Names.term, Semantics.Term.app.injEq, List.cons.injEq, and_true] at hm
    exact .inr ⟨c, u, v, rfl, hm.1, ha.1, ha.2, hm.2.1, hm.2.2⟩

/-- For an AC symbol of `S` it is an application of the AC symbol with that name. -/
theorem live_ac {g : FunctionSymbolName} (hg : g ∈ S.ac) {a : TamarinAlgebra.Term s}
    (ha : Live A a) {x y : Msg FN PN} (hm : n.term ρ a = .app g [x, y]) :
    ∃ c u v, a = .ac c u v ∧ n.ac c = g ∧ Live A u ∧ Live A v ∧ n.term ρ u = x ∧ n.term ρ v = y := by
  rcases live_bin hsym hat hx ρ (.inl hg) ha hm with ⟨c, u, v, -, hc, -⟩ | h
  · obtain ⟨c', hc'⟩ := hx.isAC g hg
    exact absurd (hc.trans hc'.symm) (hsym.comm_ac c c')
  · exact h

theorem liftB_swap {g : FunctionSymbolName} (hg : g ∈ S.ac ∨ g ∈ S.c) (x y : Msg FN PN) :
    LiftB n A ρ (.app g [x, y]) (.app g [y, x]) := by
  intro a ha hm
  rcases live_bin hsym hat hx ρ hg ha hm with ⟨c, u, v, rfl, hc, hu, hv, rfl, rfl⟩ |
      ⟨c, u, v, rfl, hc, hu, hv, rfl, rfl⟩
  · exact ⟨.comm c v u, ⟨hv, hu⟩, by simp [Names.term, hc], .comm_swap c u v⟩
  · exact ⟨.ac c v u, ⟨hv, hu⟩, by simp [Names.term, hc], .ac_swap c u v⟩

theorem liftB_assoc {g : FunctionSymbolName} (hg : g ∈ S.ac) (x y z : Msg FN PN) :
    LiftB n A ρ (.app g [x, .app g [y, z]]) (.app g [.app g [x, y], z]) := by
  intro a ha hm
  obtain ⟨c, u, w, rfl, hc, hu, hw, rfl, hwm⟩ := live_ac hsym hat hx ρ hg ha hm
  obtain ⟨c', v, v2, rfl, hc', hv, hv2, rfl, rfl⟩ := live_ac hsym hat hx ρ hg hw hwm
  obtain rfl : c' = c := hsym.ac _ _ (hc'.trans hc.symm)
  exact ⟨.ac c' (.ac c' u v) v2, ⟨⟨hu, hv⟩, hv2⟩, by simp [Names.term, hc], .symm (.ac_assoc c' u v v2)⟩

theorem liftB_assoc' {g : FunctionSymbolName} (hg : g ∈ S.ac) (x y z : Msg FN PN) :
    LiftB n A ρ (.app g [.app g [x, y], z]) (.app g [x, .app g [y, z]]) := by
  intro a ha hm
  obtain ⟨c, w, v2, rfl, hc, hw, hv2, hwm, rfl⟩ := live_ac hsym hat hx ρ hg ha hm
  obtain ⟨c', u, v, rfl, hc', hu, hv, rfl, rfl⟩ := live_ac hsym hat hx ρ hg hw hwm
  obtain rfl : c' = c := hsym.ac _ _ (hc'.trans hc.symm)
  exact ⟨.ac c' u (.ac c' v v2), ⟨hu, hv, hv2⟩, by simp [Names.term, hc], .ac_assoc c' u v v2⟩

/-- **Messages equal modulo the local axioms, one of them the message of a live term, are
    messages of live terms equal modulo `B`.** -/
theorem eqE_lift {m m' : Msg FN PN} (h : Semantics.EqE AC m m') :
    LiftB n A ρ m m' ∧ LiftB n A ρ m' m := by
  induction h with
  | refl t => exact ⟨fun a ha hm => ⟨a, ha, hm, .refl a⟩, fun a ha hm => ⟨a, ha, hm, .refl a⟩⟩
  | symm _ ih => exact ⟨ih.2, ih.1⟩
  | trans _ _ ih jh =>
    refine ⟨fun a ha hm => ?_, fun a ha hm => ?_⟩
    · obtain ⟨b, hb, hbm, h1⟩ := ih.1 a ha hm
      obtain ⟨c, hc, hcm, h2⟩ := jh.1 b hb hbm
      exact ⟨c, hc, hcm, .trans h1 h2⟩
    · obtain ⟨b, hb, hbm, h1⟩ := jh.2 a ha hm
      obtain ⟨c, hc, hcm, h2⟩ := ih.2 b hb hbm
      exact ⟨c, hc, hcm, .trans h1 h2⟩
  | cong f pre post _ ih => exact ⟨liftB_cong hat ρ ih.1 f pre post, liftB_cong hat ρ ih.2 f pre post⟩
  | @inst e he θ =>
    rcases hx.ax.sound e he with ⟨f, i, j, hf, rfl⟩ | ⟨f, i, j, k, hf, rfl⟩
    · rw [(inst_commEq f i j θ).1, (inst_commEq f i j θ).2]
      exact ⟨liftB_swap hsym hat hx ρ hf _ _, liftB_swap hsym hat hx ρ hf _ _⟩
    · rw [(inst_assocEq f i j k θ).1, (inst_assocEq f i j k θ).2]
      exact ⟨liftB_assoc hsym hat hx ρ hf _ _ _, liftB_assoc' hsym hat hx ρ hf _ _ _⟩

/-- **A live normal term denotes a message in normal form modulo the axioms.** -/
theorem irreducibleMod_of_normal {E : List Equation} {R : TamarinAlgebra.Problem s}
    (hex : Exact n.toSymbols E R) (hbound : TamarinAlgebra.ReferenceReduction.Bound R)
    (hlive : ∀ a : TamarinAlgebra.Term s, Live A a → HasSort a .msg)
    {a : TamarinAlgebra.Term s} (ha : Live A a) (hn : Normal (ruleRoot R) a) :
    IrreducibleMod AC E (n.term ρ a) := by
  intro m' he u hu
  obtain ⟨a', ha', hm', hB⟩ := (eqE_lift hsym hat hx ρ he).1 a ha rfl
  obtain ⟨a'', hs, -, -⟩ := step_lift hsym hat hex hbound hlive ρ hu a' ha' hm'
  exact hn a'' ⟨a', a'', hB, hs, .refl _⟩

end Lift

/-! ## Normal forms of the library, live terms -/

/-- **Every term has a normal form**, for a canonical presentation: the library's
    `CanonicalPresentation.exists_reply`. -/
theorem exists_normalForm {root : TamarinAlgebra.Rewriting.Root s} (hc : CanonicalPresentation root)
    (t : TamarinAlgebra.Term s) : ∃ u, NormalForm root t u :=
  (hc.exists_reply t).imp fun _ h => h.normalForm

/-- Terms equal modulo `B` are both live, or neither. -/
theorem live_equivB {A : s.Atom → Prop} {a b : TamarinAlgebra.Term s} (h : EquivB a b) :
    Live A a ↔ Live A b := by
  induction h with
  | refl => exact Iff.rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih jh => exact ih.trans jh
  | free f a b _ ih => exact ⟨fun h i => (ih i).1 (h i), fun h i => (ih i).2 (h i)⟩
  | comm_congr f _ _ ih jh | ac_congr f _ _ ih jh =>
    exact ⟨fun h => ⟨ih.1 h.1, jh.1 h.2⟩, fun h => ⟨ih.2 h.1, jh.2 h.2⟩⟩
  | comm_swap f a b | ac_swap f a b => exact ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩
  | ac_assoc f a b c => exact ⟨fun h => ⟨h.1.1, h.1.2, h.2⟩, fun h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩⟩

section Live

variable {n : Names FN PN s} {A : s.Atom → Prop} {E : List Equation} {R : TamarinAlgebra.Problem s}

/-- A step of the rule table from a live term gives a live term. -/
theorem live_stepG (hex : Exact n.toSymbols E R) (hbound : TamarinAlgebra.ReferenceReduction.Bound R)
    {a b : TamarinAlgebra.Term s} (h : AStep (ruleRoot R) a b) : Live A a → Live A b := by
  induction h with
  | root h =>
    obtain ⟨r, hr, σ, rfl, rfl⟩ := h
    intro ha
    exact live_subst (atoms_of_noAtoms A (hex.sound r hr).2.1)
      (fun v hv => live_of_subst ha v (hbound r hr v hv))
  | free f args i h ih =>
    intro ha j
    by_cases hj : j = i
    · simp only [hj, ite_true]; exact ih (ha i)
    · simp only [hj, ite_false]; exact ha j
  | comm_left _ _ _ ih | ac_left _ _ _ ih => exact fun ha => ⟨ih ha.1, ha.2⟩
  | comm_right _ _ _ ih | ac_right _ _ _ ih => exact fun ha => ⟨ha.1, ih ha.2⟩

/-- A reduction from a live term gives a live term. -/
theorem live_reducesG (hex : Exact n.toSymbols E R) (hbound : TamarinAlgebra.ReferenceReduction.Bound R)
    {a b : TamarinAlgebra.Term s} (h : Reduces (ruleRoot R) a b) : Live A a → Live A b := by
  induction h with
  | basis h => exact (live_equivB h).1
  | step h =>
    obtain ⟨a', b', h1, hs, h2⟩ := h
    exact fun ha => (live_equivB h2).1 (live_stepG hex hbound hs ((live_equivB h1).1 ha))
  | trans _ _ ih jh => exact fun ha => jh (ih ha)
  | free _ _ _ _ ih => exact fun ha i => ih i (ha i)
  | comm _ _ _ ih jh | ac _ _ _ ih jh => exact fun ha => ⟨ih ha.1, jh ha.2⟩

end Live

/-! ## Sorts -/


section Sorts

variable {n : Names FN PN s} {sig : Signature} (ht : Typed n sig)
include ht

/-- Every term denotes a message over the signature. -/
theorem term_built {ρ : Variable → Msg FN PN} (hρ : ∀ v, (ρ v).Built sig) :
    ∀ t : TamarinAlgebra.Term s, (n.term ρ t).Built sig := by
  intro t
  induction t with
  | var v => exact hρ v
  | atom a => exact ht.atomBuilt a
  | free f args ih =>
    simp only [Names.term]
    refine .app _ _ (by simpa using ht.free f) ?_
    intro a ha
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
    exact ih i
  | comm f a b ia ib =>
    refine .app _ _ (by simpa using ht.comm f) ?_
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> assumption
  | ac f a b ia ib =>
    refine .app _ _ (by simpa using ht.ac f) ?_
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> assumption

/-- A term of a sort `k0` without proper subsorts that is not the result sort of a symbol
    is a variable or a name of that sort. -/
theorem term_sort {ρ : Variable → Msg FN PN} (k0 : SortId) (hk0 : k0 ≠ .msg)
    (hsub : ∀ a, Subsort a k0 → a = k0) (P : Msg FN PN → Prop)
    (hatom : ∀ a, s.atomSort a = k0 → P (n.atom a)) (hvar : ∀ v, v.sort = k0 → P (ρ v))
    {t : TamarinAlgebra.Term s} {k : SortId} (h : HasSort t k) : k = k0 → P (n.term ρ t) := by
  induction h with
  | var v => exact hvar v
  | atom a => exact hatom a
  | free f args _ _ => intro e; exact absurd ((ht.out f).symm.trans e).symm hk0
  | comm f _ _ _ _ _ _ => intro e; exact absurd ((ht.cOut f).symm.trans e).symm hk0
  | ac f _ _ _ _ _ _ => intro e; exact absurd ((ht.acOut f).symm.trans e).symm hk0
  | widen _ hs ih => intro e; subst e; exact ih (hsub _ hs)

end Sorts

/-! ## Unification -/

/-- The variables of a problem. -/
def problemVars (p : TamarinAlgebra.Problem s) : List Variable :=
  p.flatMap fun e => e.lhs.variables ++ e.rhs.variables

theorem mem_problemVars {p : TamarinAlgebra.Problem s} {v : Variable} :
    v ∈ problemVars p ↔ p.Occurs v := by
  simp only [problemVars, List.mem_flatMap, List.mem_append, TamarinAlgebra.Term.mem_variables,
    TamarinAlgebra.Problem.Occurs]

/-- **A complete set of unifiers of the library is complete in the semantics.** -/
theorem unify_transfer [PubConst PN] {n : Names FN PN s} {A : s.Atom → Prop} {S : ACSyms}
    {AC : List Equation} {sig : Signature}
    (hsym : SymbolsInjective n.toSymbols) (hat : AtomsInjective n A)
    (hx : AxiomsExact n.toSymbols S AC) (ht : Typed n sig)
    {p : TamarinAlgebra.Problem s} {σs : List (Substitution s)}
    (hcs : TamarinAlgebra.CompleteSet p σs)
    (c : s.Atom → String) (vn : Variable → Var)
    (hpa : ∀ e ∈ p, Atoms (fun a => A a ∧ n.atom a = .pub (PubConst.const (c a))) e.lhs ∧
      Atoms (fun a => A a ∧ n.atom a = .pub (PubConst.const (c a))) e.rhs)
    (θ : GSubst FN PN) (hθ : θ.RespectsSorts sig)
    (hrep : ∀ v, p.Occurs v → ∃ a : TamarinAlgebra.Term s, Live A a ∧
      (∀ ρ, n.term ρ a = θ (vn v)) ∧ HasSort a v.sort)
    (hsol : ∀ e ∈ p, Semantics.EqE AC ((tterm n.toSymbols c vn e.lhs).inst θ)
      ((tterm n.toSymbols c vn e.rhs).inst θ))
    (dec : Substitution s → Variable → Var)
    (hrows : ∀ σ ∈ σs, RowOk n c (dec σ) ((problemVars p).map σ.image)) :
    ∃ σ ∈ σs, ∃ θ' : GSubst FN PN, θ'.RespectsSorts sig ∧
      (∀ v, p.Occurs v →
        Semantics.EqE AC ((tterm n.toSymbols c (dec σ) (σ.image v)).inst θ') (θ (vn v))) ∧
      ∀ x, (∀ t ∈ (problemVars p).map σ.image, ∀ v, t.Occurs v → dec σ v ≠ x) → θ' x = θ x := by
  classical
  obtain ⟨k0, hk0⟩ := hθ ⟨"", .fresh⟩
  obtain ⟨p0, hp0⟩ := hθ ⟨"", .pub⟩
  let ρ0 : Variable → Msg FN PN := fun v => match v.sort with
    | .fresh => .fresh k0
    | _ => .pub p0
  have hρ0b : ∀ v, (ρ0 v).Built sig := by
    intro v; simp only [ρ0]; split
    · exact .fresh _
    · exact .pub _
  -- the valuation as a substitution of the library
  let img : Variable → TamarinAlgebra.Term s := fun v =>
    if h : p.Occurs v then (hrep v h).choose else .var v
  have himg : ∀ v (h : p.Occurs v), Live A (img v) ∧ (∀ ρ, n.term ρ (img v) = θ (vn v)) ∧
      HasSort (img v) v.sort := by
    intro v h
    simp only [img, h, dite_true]
    exact (hrep v h).choose_spec
  let ρa : Substitution s :=
    { image := img
      support := problemVars p
      outside := fun v hv => by
        have : ¬ p.Occurs v := fun ho => hv (mem_problemVars.2 ho)
        simp only [img, this, dite_false]
      sorted := fun v => by
        by_cases h : p.Occurs v
        · exact (himg v h).2.2
        · simp only [img, h, dite_false]; exact .var v }
  -- it solves the problem
  have hsolves : p.Solves ρa := by
    intro e he
    have hl : Live A (ρa.apply e.lhs) :=
      live_subst (Atoms.mono (fun _ h => h.1) (hpa e he).1)
        (fun v hv => (himg v ⟨e, he, .inl hv⟩).1)
    have hr : Live A (ρa.apply e.rhs) :=
      live_subst (Atoms.mono (fun _ h => h.1) (hpa e he).2)
        (fun v hv => (himg v ⟨e, he, .inr hv⟩).1)
    have hml : n.term ρ0 (ρa.apply e.lhs) = (tterm n.toSymbols c vn e.lhs).inst θ := by
      simp only [Substitution.apply, term_subst]
      exact tterm_inst n c vn _ θ (Atoms.mono (fun _ h => h.2) (hpa e he).1)
        (fun v hv => (himg v ⟨e, he, .inl hv⟩).2.1 ρ0)
    have hmr : n.term ρ0 (ρa.apply e.rhs) = (tterm n.toSymbols c vn e.rhs).inst θ := by
      simp only [Substitution.apply, term_subst]
      exact tterm_inst n c vn _ θ (Atoms.mono (fun _ h => h.2) (hpa e he).2)
        (fun v hv => (himg v ⟨e, he, .inr hv⟩).2.1 ρ0)
    obtain ⟨b, hb, hbm, hB⟩ := (eqE_lift hsym hat hx ρ0 (hsol e he)).1 _ hl hml
    have hbe : b = ρa.apply e.rhs := term_injective hsym hat ρ0 hb hr (hbm.trans hmr.symm)
    exact hbe ▸ hB
  obtain ⟨σ, hσ, δ, hδ⟩ := hcs.covers ρa hsolves
  have hrow := hrows σ hσ
  refine ⟨σ, hσ, ?_⟩
  -- the instantiating substitution as a valuation
  let vals := (problemVars p).map σ.image
  let θ' : GSubst FN PN := fun x =>
    if h : ∃ v, (∃ t ∈ vals, t.Occurs v) ∧ dec σ v = x then n.term ρ0 (δ.image h.choose)
    else θ x
  have hθ'v : ∀ t ∈ vals, ∀ v, t.Occurs v → θ' (dec σ v) = n.term ρ0 (δ.image v) := by
    intro t ht' v hv
    have hex : ∃ w, (∃ t ∈ vals, t.Occurs w) ∧ dec σ w = dec σ v := ⟨v, ⟨t, ht', hv⟩, rfl⟩
    obtain ⟨⟨t', ht'', hw⟩, he⟩ := hex.choose_spec
    have : hex.choose = v := hrow.inj t' ht'' t ht' _ _ hw hv he
    simp only [θ', hex, dite_true, this]
  refine ⟨θ', ?_, ?_, ?_⟩
  rotate_left 2
  · intro x hx
    have h : ¬ ∃ v, (∃ t ∈ vals, t.Occurs v) ∧ dec σ v = x :=
      fun ⟨v, ⟨t, ht', hv⟩, he⟩ => hx t ht' v hv he
    simp only [θ', h, dite_false]
  · intro x
    by_cases h : ∃ v, (∃ t ∈ vals, t.Occurs v) ∧ dec σ v = x
    · obtain ⟨⟨t, ht', hv⟩, he⟩ := h.choose_spec
      have hxe : θ' x = n.term ρ0 (δ.image h.choose) := by simp only [θ', h, dite_true]
      have hs := δ.sorted h.choose
      rw [hxe]
      rcases hrow.sorts t ht' _ hv with ⟨_, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [he] at h2
        rw [h2]
        exact term_built ht hρ0b _
      · rw [he] at h2
        rw [h2]
        exact term_sort ht .fresh (by simp)
          (fun a ha => by cases ha; rfl) (fun m => ∃ k, m = .fresh k) ht.atomFresh
          (fun v hv => by simp only [ρ0, hv]; exact ⟨_, rfl⟩) hs h1
      · rw [he] at h2
        rw [h2]
        exact term_sort ht .pub (by simp)
          (fun a ha => by cases ha; rfl) (fun m => ∃ p, m = .pub p) ht.atomPub
          (fun v hv => by simp only [ρ0, hv]; exact ⟨_, rfl⟩) hs h1
    · have hxe : θ' x = θ x := by simp only [θ', h, dite_false]
      rw [hxe]; exact hθ x
  · intro v hv
    have hmem : σ.image v ∈ vals := List.mem_map.2 ⟨v, mem_problemVars.2 hv, rfl⟩
    have e1 : (tterm n.toSymbols c (dec σ) (σ.image v)).inst θ' =
        n.term ρ0 (δ.apply (σ.image v)) := by
      simp only [Substitution.apply, term_subst]
      exact (tterm_inst n c (dec σ) _ θ' (hrow.atoms _ hmem)
        (fun w hw => (hθ'v _ hmem w hw).symm)).symm
    rw [e1, ← (himg v hv).2.1 ρ0]
    exact .symm (equivB_lower hx ρ0 (hδ v hv))

/-! ## Variants -/

/-- **A complete family of variants of the library is complete in the semantics.** For a
    query `q` read as theory terms with the variable names `vn`, and every valuation `θ` that
    respects sorts and has values in normal form modulo the axioms, there are a row and a
    valuation `σ` that respects sorts such that each value of the row, read as a theory term,
    has under `σ` a value over the signature, in normal form modulo the axioms, that is equal
    modulo the rules and the axioms to the value of the query's term under `θ`. -/
theorem variants_transfer [PubConst PN] {n : Names FN PN s} {A : s.Atom → Prop} {S : ACSyms}
    {AC E : List Equation} {R : TamarinAlgebra.Problem s} {sig : Signature}
    (hsym : SymbolsInjective n.toSymbols) (hat : AtomsInjective n A)
    (hx : AxiomsExact n.toSymbols S AC) (ht : Typed n sig)
    (hex : Exact n.toSymbols E R) (hbound : TamarinAlgebra.ReferenceReduction.Bound R)
    (hlive : ∀ a : TamarinAlgebra.Term s, Live A a → HasSort a .msg)
    (hc : CanonicalPresentation (ruleRoot R))
    {q : List (TamarinAlgebra.Term s)} {rows : List (TamarinAlgebra.Rewriting.Variant s)}
    (hcv : CompleteVariants (ruleRoot R) q rows)
    (c : s.Atom → String) (vn : Variable → Var)
    (hqa : ∀ t ∈ q, Atoms (fun a => A a ∧ n.atom a = .pub (PubConst.const (c a))) t)
    (θ : GSubst FN PN) (hθ : θ.RespectsSorts sig) (hirr : ∀ x, IrreducibleMod AC E (θ x))
    (hrep : ∀ v, Observed q v → ∃ a : TamarinAlgebra.Term s, Live A a ∧
      (∀ ρ, n.term ρ a = θ (vn v)) ∧ HasSort a v.sort)
    (dec : TamarinAlgebra.Rewriting.Variant s → Variable → Var)
    (hrows : ∀ r ∈ rows, RowOk n c (dec r) r.values) :
    ∃ r ∈ rows, ∃ σ : GSubst FN PN, σ.RespectsSorts sig ∧
      Aligned (fun tv tr => (tv.inst σ).Built sig ∧ IrreducibleMod AC E (tv.inst σ) ∧
          Semantics.EqE (E ++ AC) (tr.inst θ) (tv.inst σ))
        (r.values.map (tterm n.toSymbols c (dec r))) (q.map (tterm n.toSymbols c vn)) := by
  classical
  -- default values of the sorts, for the variables that the covering instance leaves
  obtain ⟨k0, hk0⟩ := hθ ⟨"", .fresh⟩
  obtain ⟨p0, hp0⟩ := hθ ⟨"", .pub⟩
  let ρ0 : Variable → Msg FN PN := fun v => match v.sort with
    | .fresh => .fresh k0
    | _ => .pub p0
  have hρ0b : ∀ v, (ρ0 v).Built sig := by
    intro v; simp only [ρ0]; split
    · exact .fresh _
    · exact .pub _
  -- the valuation as a substitution of the library
  let img : Variable → TamarinAlgebra.Term s := fun v =>
    if h : Observed q v then (hrep v h).choose else .var v
  have himg : ∀ v (h : Observed q v), Live A (img v) ∧ (∀ ρ, n.term ρ (img v) = θ (vn v)) ∧
      HasSort (img v) v.sort := by
    intro v h
    simp only [img, h, dite_true]
    exact (hrep v h).choose_spec
  let ρa : Substitution s :=
    { image := img
      support := q.flatMap TamarinAlgebra.Term.variables
      outside := fun v hv => by
        have : ¬ Observed q v := by
          rintro ⟨t, ht, ho⟩
          exact hv (List.mem_flatMap.mpr ⟨t, ht, (TamarinAlgebra.Term.mem_variables _ _).mpr ho⟩)
        simp only [img, this, dite_false]
      sorted := fun v => by
        by_cases h : Observed q v
        · exact (himg v h).2.2
        · simp only [img, h, dite_false]; exact .var v }
  have hnorm : Normalized (ruleRoot R) ρa := by
    intro v
    apply normal_of_irreducibleMod hx hex.sound (fun w => θ (vn w))
    by_cases h : Observed q v
    · show IrreducibleMod AC E (n.term _ (img v))
      rw [(himg v h).2.1]; exact hirr _
    · show IrreducibleMod AC E (n.term _ (img v))
      simp only [img, h, dite_false, Names.term]; exact hirr _
  -- normal forms of the instantiated query
  have hterm : ∀ t ∈ q, ∃ u, NormalForm (ruleRoot R) (ρa.apply t) u ∧ Live A u ∧
      Semantics.EqE (E ++ AC) ((tterm n.toSymbols c vn t).inst θ) (n.term ρ0 u) := by
    intro t ht'
    have hl : Live A (ρa.apply t) :=
      live_subst (Atoms.mono (fun _ h => h.1) (hqa t ht')) (fun v hv => (himg v ⟨t, ht', hv⟩).1)
    have hm : n.term ρ0 (ρa.apply t) = (tterm n.toSymbols c vn t).inst θ := by
      simp only [Substitution.apply, term_subst]
      exact tterm_inst n c vn _ θ (Atoms.mono (fun _ h => h.2) (hqa t ht'))
        (fun v hv => (himg v ⟨t, ht', hv⟩).2.1 ρ0)
    obtain ⟨u, hnf⟩ := exists_normalForm hc (ρa.apply t)
    exact ⟨u, hnf, live_reducesG hex hbound hnf.1 hl, hm ▸ eqE_of_reducesMod hx hex.sound ρ0 hnf.1⟩
  obtain ⟨us, hus⟩ := Aligned.of_forall hterm
  obtain ⟨r, hr, δ, -, -, hval⟩ := hcv.2 ρa hnorm us (Aligned.mono (fun _ _ h => h.1) hus)
  have hrow := hrows r hr
  refine ⟨r, hr, ?_⟩
  -- the covering instance as a valuation
  let σ : GSubst FN PN := fun x =>
    if h : ∃ v, (∃ t ∈ r.values, t.Occurs v) ∧ dec r v = x then n.term ρ0 (δ.image h.choose)
    else θ x
  have hσ : ∀ t ∈ r.values, ∀ v, t.Occurs v → σ (dec r v) = n.term ρ0 (δ.image v) := by
    intro t ht' v hv
    have hex' : ∃ w, (∃ t ∈ r.values, t.Occurs w) ∧ dec r w = dec r v :=
      ⟨v, ⟨t, ht', hv⟩, rfl⟩
    obtain ⟨⟨t', ht'', hw⟩, he⟩ := hex'.choose_spec
    have : hex'.choose = v := hrow.inj t' ht'' t ht' _ _ hw hv he
    simp only [σ, hex', dite_true, this]
  refine ⟨σ, ?_, ?_⟩
  · intro x
    by_cases h : ∃ v, (∃ t ∈ r.values, t.Occurs v) ∧ dec r v = x
    · obtain ⟨⟨t, ht', hv⟩, he⟩ := h.choose_spec
      have hx' : σ x = n.term ρ0 (δ.image h.choose) := by simp only [σ, h, dite_true]
      have hs := δ.sorted h.choose
      rw [hx']
      rcases hrow.sorts t ht' _ hv with ⟨_, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [he] at h2
        rw [h2]
        exact term_built ht hρ0b _
      · rw [he] at h2
        rw [h2]
        exact term_sort ht .fresh (by simp)
          (fun a ha => by cases ha; rfl) (fun m => ∃ k, m = .fresh k) ht.atomFresh
          (fun v hv => by simp only [ρ0, hv]; exact ⟨_, rfl⟩) hs h1
      · rw [he] at h2
        rw [h2]
        exact term_sort ht .pub (by simp)
          (fun a ha => by cases ha; rfl) (fun m => ∃ p, m = .pub p) ht.atomPub
          (fun v hv => by simp only [ρ0, hv]; exact ⟨_, rfl⟩) hs h1
    · have hx' : σ x = θ x := by simp only [σ, h, dite_false]
      rw [hx']; exact hθ x
  · apply aligned_comp hus hval
    intro t u v _ hv hP hQ
    have e1 : (tterm n.toSymbols c (dec r) v).inst σ = n.term ρ0 (δ.apply v) := by
      simp only [Substitution.apply, term_subst]
      exact (tterm_inst n c (dec r) _ σ (hrow.atoms v hv) (fun w hw => (hσ v hv w hw).symm)).symm
    have hAC : Semantics.EqE AC (n.term ρ0 u) (n.term ρ0 (δ.apply v)) := equivB_lower hx ρ0 hQ
    rw [e1]
    exact ⟨term_built ht hρ0b _,
      (irreducibleMod_of_normal hsym hat hx ρ0 hex hbound hlive hP.2.1 hP.1.2.1).congr hAC,
      .trans hP.2.2 (eqE_mono (fun _ he => List.mem_append_right _ he) hAC)⟩

end Tamarin.Cert.Algebra
