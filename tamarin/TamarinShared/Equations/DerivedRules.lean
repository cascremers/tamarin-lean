/-
  Derived rules follow from the equations of the theory.

  For an equation that is not subterm-convergent, the `theory` command puts *derived rules* in
  front of the equation in `sig.rules` (`Equations/Convergent.lean`, D143): instances
  `lμ → r'` of the equation `l → r`, with `r'` the normal form of `rμ`. The model normalises
  with `sig.rules`. The equational theory of the semantics has the equations that the theory states
  (`Signature.stated`, `Tamarin/Semantics/TermEquality.lean`), without the derived rules. The two agree
  if every derived rule follows from the stated equations. `Convergent.lean` argues that it
  does; here we check it for the rules that a signature has.

  The check (`Signature.derivedFollow`) rewrites the two sides of a derived rule with the stated
  equations, taking the variables as constants: first in the arguments, then at the root, a
  fixed number of times (`rwPassesK`). The rule passes if the two sides become the same term.
  For example, with the equations

      comb(pdec(c, k1), pdec(c, k2)) = dec(c, plus(k1, k2)),   dec(enc(m, pk(k)), k) = m

  the left-hand side of the derived rule

      comb(pdec(enc(m, pk(plus(k1, k2))), k1), pdec(enc(m, pk(plus(k1, k2))), k2)) = m

  rewrites to `dec(enc(m, pk(plus(k1, k2))), plus(k1, k2))` and then to `m`. Each rewrite step
  holds for all values of the variables, so the two sides of a rule that passes are equal modulo
  the stated equations (`Equation.eqE_of_followsK`). The kernel evaluates the check (`decide`).

  The theorem: with the check, the rules of the signature and the stated equations generate
  the same equational theory, also together with other equations `X` (those of the built-ins):

    `Signature.eqE_stated : sig.derivedFollow = true →
       (EqE (sig.rules ++ X) a b ↔ EqE (sig.stated ++ X) a b)`

  A signature without derived rules passes the check, and its stated equations are its rules
  (`Signature.stated_of_derived_nil`).
-/
import TamarinShared.Equations.ConfluenceCheck
import Tamarin.Semantics.BuiltinEquationalTheories

set_option linter.unusedSectionVars false

namespace Tamarin

open Semantics

/-! ## What the check in `Tamarin.Equations.Checks` gives -/

section Spec

variable {FN PN : Type} [DecidableEq FN] [DecidableEq PN] {E E' : List Equation}

private theorem eqE_arg {a b : Semantics.Msg FN PN} (f : String) (pre post : List (Semantics.Msg FN PN))
    (h : EqE E a b) : EqE E (.app f (pre ++ a :: post)) (.app f (pre ++ b :: post)) := by
  induction h with
  | step hs => exact .step (.arg f pre post hs)
  | refl => exact .refl _
  | symm _ ih => exact .symm ih
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2

theorem EqE.mapArgsCongr {α : Type} (f : String) (u w : α → Semantics.Msg FN PN) :
    ∀ (pre : List (Semantics.Msg FN PN)) (ms : List α), (∀ m ∈ ms, EqE E (u m) (w m)) →
      EqE E (.app f (pre ++ ms.map u)) (.app f (pre ++ ms.map w))
  | pre, [], _ => .refl _
  | pre, m :: ms, h => by
    have h1 := eqE_arg f pre (ms.map u) (h m (by simp))
    have h2 := EqE.mapArgsCongr f u w (pre ++ [w m]) ms (fun x hx => h x (by simp [hx]))
    simp only [List.append_assoc, List.cons_append, List.nil_append] at h2
    simpa using h1.trans h2

/-- If every rule of `R` holds modulo `R'`, for all values of its variables, then terms that
    are equal modulo `R` are equal modulo `R'`. -/
theorem EqE.of_rules {R R' : List Equation}
    (h : ∀ r ∈ R, ∀ θ : Nat → Semantics.Msg FN PN, EqE R' (r.lhs.inst θ) (r.rhs.inst θ))
    {a b : Semantics.Msg FN PN} (he : EqE R a b) : EqE R' a b := by
  induction he with
  | step hst =>
    induction hst with
    | root hr θ => exact h _ hr θ
    | arg f pre post _ ih => exact eqE_arg f pre post ih
  | refl => exact .refl _
  | symm _ ih => exact .symm ih
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2

/-- Rewriting at the root keeps every instance of the term in its class. -/
theorem rwRootK_spec (ρ : Nat → Semantics.Msg FN PN) (g : String) (ws : List (Semantics.Msg Nat Empty)) :
    ∀ rs : List Equation, (∀ r ∈ rs, r ∈ E') →
      EqE E' ((Semantics.Term.app g ws).thaw ρ) ((rwRootK rs g ws).thaw ρ)
  | [], _ => .refl _
  | r :: rs, h => by
    simp only [rwRootK]
    cases hrw : r.grewrite? g ws with
    | none => exact rwRootK_spec ρ g ws rs (fun r' hr' => h r' (List.mem_cons_of_mem _ hr'))
    | some t =>
      obtain ⟨_, _, s, _, _, rfl, hi⟩ := Equation.grewrite?_some hrw
      simp only
      rw [← hi, EquationTerm.thaw_inst, EquationTerm.thaw_inst]
      exact .step (.root (h r (by simp)) _)

theorem rwKs_eq (E : List Equation) : ∀ ms : List (Semantics.Msg Nat Empty), rwKs E ms = ms.map (rwK E)
  | [] => rfl
  | m :: ms => by simp [rwKs, rwKs_eq E ms]

/-- A pass of rewriting keeps every instance of the term in its class. -/
theorem rwK_spec (hE : ∀ r ∈ E, r ∈ E') (ρ : Nat → Semantics.Msg FN PN) :
    ∀ m : Semantics.Msg Nat Empty, EqE E' (m.thaw ρ) ((rwK E m).thaw ρ) := by
  intro m
  induction m using Semantics.Msg.ind with
  | hpub e => exact nomatch e
  | hfresh n => exact .refl _
  | happ g ms ih =>
    simp only [rwK, rwKs_eq]
    refine .trans ?_ (rwRootK_spec ρ g _ E hE)
    rw [Semantics.Term.thaw_app, Semantics.Term.thaw_app, List.map_map]
    exact EqE.mapArgsCongr g (Semantics.Term.thaw ρ) (Semantics.Term.thaw ρ ∘ rwK E) [] ms ih

theorem rwPassesK_spec (hE : ∀ r ∈ E, r ∈ E') (ρ : Nat → Semantics.Msg FN PN) :
    ∀ (n : Nat) (m : Semantics.Msg Nat Empty), EqE E' (m.thaw ρ) ((rwPassesK E n m).thaw ρ)
  | 0, _ => .refl _
  | n + 1, m => (rwK_spec hE ρ m).trans (rwPassesK_spec hE ρ n (rwK E m))

theorem eqE_of_rwPassesK_eq (hE : ∀ r ∈ E, r ∈ E') (ρ : Nat → Semantics.Msg FN PN) {n : Nat}
    {a b : Semantics.Msg Nat Empty} (h : rwPassesK E n a = rwPassesK E n b) :
    EqE E' (a.thaw ρ) (b.thaw ρ) := by
  have h1 := rwPassesK_spec hE ρ n a
  have h2 := rwPassesK_spec hE ρ n b
  rw [← h] at h2
  exact h1.trans h2.symm

/-- **An equation that follows from `E` holds modulo `E`**, for all values of its variables
    (and modulo every list of equations that has those of `E`). -/
theorem Semantics.Equation.eqE_of_followsK {d : Equation} (h : d.followsK E = true) (hE : ∀ r ∈ E, r ∈ E')
    (θ : Nat → Semantics.Msg FN PN) : Tamarin.EqE E' (d.lhs.inst θ) (d.rhs.inst θ) := by
  unfold Equation.followsK at h
  have h' := eqE_of_rwPassesK_eq hE θ (of_decide_eq_true h)
  rwa [EquationTerm.thaw_frz, EquationTerm.thaw_frz] at h'

end Spec

/-! ## The rules of a signature and the equations that the theory states -/

section Stated

variable {FN PN : Type} [DecidableEq FN] [DecidableEq PN] {sig : Signature}

/-- The stated equations are rules of the signature. -/
theorem Semantics.Signature.stated_sub {r : Equation} (h : r ∈ sig.stated) : r ∈ sig.rules :=
  (List.mem_filter.1 h).1

/-- Without derived rules, the stated equations are the rules of the signature. -/
theorem Semantics.Signature.stated_of_derived_nil (h : sig.derived = []) : sig.stated = sig.rules := by
  simp [Signature.stated, h]

/-- Without derived rules, the check holds. -/
theorem Semantics.Signature.derivedFollow_of_derived_nil (h : sig.derived = []) : sig.derivedFollow = true := by
  simp [Signature.derivedFollow, h]

/-- **Every rule of the signature holds modulo the stated equations**, if the derived rules
    follow (and modulo every list of equations `E` that has the stated ones). -/
theorem Semantics.Signature.eqE_rule (hd : sig.derivedFollow = true) {E : List Equation}
    (hE : ∀ r ∈ sig.stated, r ∈ E) {r : Equation} (hr : r ∈ sig.rules) (θ : Nat → Semantics.Msg FN PN) :
    Tamarin.EqE E (r.lhs.inst θ) (r.rhs.inst θ) := by
  by_cases hs : r ∈ sig.stated
  · exact .step (.root (hE r hs) θ)
  · have hdm : r ∈ sig.derived := by simpa [Signature.stated, hr] using hs
    exact Equation.eqE_of_followsK (List.all_eq_true.1 hd r hdm) hE θ

/-- **The rules of a signature and the equations that the theory states generate the same
    equational theory**, if the derived rules follow, also together with other equations `X`. -/
theorem Semantics.Signature.eqE_stated (hd : sig.derivedFollow = true) (X : List Equation) {a b : Semantics.Msg FN PN} :
    Tamarin.EqE (sig.rules ++ X) a b ↔ Tamarin.EqE (sig.stated ++ X) a b := by
  constructor
  · refine Tamarin.EqE.of_rules fun r hr θ => ?_
    rcases List.mem_append.1 hr with hr | hr
    · exact sig.eqE_rule hd (fun _ h => List.mem_append_left _ h) hr θ
    · exact .step (.root (List.mem_append_right _ hr) θ)
  · refine Tamarin.EqE.of_rules fun r hr θ => ?_
    rcases List.mem_append.1 hr with hr | hr
    · exact .step (.root (List.mem_append_left _ (Signature.stated_sub hr)) θ)
    · exact .step (.root (List.mem_append_right _ hr) θ)

/-- The same for the equations of the signature, when they are, up to order, the stated
    equations and `X`. -/
theorem Semantics.Signature.eqE_equations (hd : sig.derivedFollow = true) {X : List Equation}
    (hX : ∀ r, r ∈ sig.equations ↔ r ∈ sig.stated ++ X) {a b : Semantics.Msg FN PN} :
    Tamarin.EqE sig.equations a b ↔ Tamarin.EqE (sig.rules ++ X) a b := by
  rw [sig.eqE_stated hd X]
  exact ⟨Tamarin.EqE.of_rules fun r hr θ => .step (.root ((hX r).1 hr) θ),
    Tamarin.EqE.of_rules fun r hr θ => .step (.root ((hX r).2 hr) θ)⟩

theorem hasRedexListK_spec {E : List Equation} :
    ∀ {ps : List EquationTerm}, hasRedexListK E ps = true → ∃ q ∈ ps, hasRedexK E q = true
  | [], h => by simp [hasRedexListK] at h
  | p :: ps, h => by
    simp only [hasRedexListK, Bool.or_eq_true] at h
    rcases h with hp | hps
    · exact ⟨p, by simp, hp⟩
    · obtain ⟨q, hq, hqk⟩ := hasRedexListK_spec hps
      exact ⟨q, by simp [hq], hqk⟩

/-- If `hasRedexK E p = true`, every instance `p.inst ρ` contains a subterm that is an instance
    of the left-hand side of a rule in `E`. -/
theorem hasRedexK_spec {E : List Equation} (ρ : Nat → Semantics.Msg FN PN) :
    ∀ p : EquationTerm, hasRedexK E p = true →
      ∃ u, Tamarin.Sub u (p.inst ρ) ∧ ∃ e ∈ E, ∃ σ : Nat → Semantics.Msg FN PN, u = e.lhs.inst σ := by
  intro p
  induction p using EquationTerm.ind with
  | hvar _ => intro h; simp [hasRedexK] at h
  | happ g ps ih =>
    intro h
    simp only [hasRedexK, Bool.or_eq_true, List.any_eq_true, Option.isSome_iff_exists] at h
    rcases h with ⟨e, he, t, ht⟩ | hlist
    · obtain ⟨_, _, s, _, _, _, hi⟩ := Equation.grewrite?_some ht
      have hth := congrArg (Semantics.Term.thaw ρ) hi
      rw [EquationTerm.thaw_inst] at hth
      have hrhs : (Semantics.Term.app g (ps.map (EquationTerm.inst frz))).thaw ρ =
          EquationTerm.inst ρ (Semantics.Term.app g ps) := by
        rw [← EquationTerm.inst_app, EquationTerm.thaw_frz]
      rw [hrhs] at hth
      exact ⟨EquationTerm.inst ρ (Semantics.Term.app g ps), .refl _, e, he, fun n => (s.fn n).thaw ρ, hth.symm⟩
    · obtain ⟨q, hq, hqk⟩ := hasRedexListK_spec hlist
      obtain ⟨u, hu, e, he, σ, hu'⟩ := ih q hq hqk
      rw [EquationTerm.inst_app]
      exact ⟨u, .arg (List.mem_map_of_mem hq) hu, e, he, σ, hu'⟩

/-- If `sig.derivedRedexOfStated = true`, then every instance of a left-hand side of a rule in
    `sig.rules` contains a subterm that is an instance of the left-hand side of a stated equation. -/
theorem Semantics.Signature.redex_stated_of_rule (hred : sig.derivedRedexOfStated = true)
    {r : Equation} (hr : r ∈ sig.rules) (θ : Nat → Semantics.Msg FN PN) :
    ∃ u, Tamarin.Sub u (r.lhs.inst θ) ∧ ∃ e ∈ sig.stated, ∃ σ : Nat → Semantics.Msg FN PN, u = e.lhs.inst σ := by
  by_cases hs : r ∈ sig.stated
  · exact ⟨r.lhs.inst θ, .refl _, r, hs, θ, rfl⟩
  · have hdm : r ∈ sig.derived := by simpa [Signature.stated, hr] using hs
    exact hasRedexK_spec θ r.lhs (List.all_eq_true.1 hred r hdm)

end Stated

end Tamarin
