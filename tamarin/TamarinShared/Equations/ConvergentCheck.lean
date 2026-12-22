/-
  A check that root rewriting gives normal forms, for equations that are not
  subterm-convergent (`equations [convergent]:`, decision D143).

  The normaliser rewrites an application once, at the root, with the first equation of
  `sig.rules` whose left-hand side matches the arguments, and does not normalise the result
  again. The normaliser theorems need that this gives a normal form (`RootStable`,
  `Normalise.lean`). For a subterm-convergent equation it does. For other equations it need
  not: with

    `dec(enc(m, pk(k)), k) = m`,   `comb(pdec(c, k1), pdec(c, k2)) = dec(c, plus(k1, k2))`

  the instance `dec(enc(m, pk(plus(a, b))), plus(a, b))` of the second right-hand side is a
  redex. The `theory` command therefore puts *derived rules* in front of such an equation
  (`Equations/Convergent.lean`), here

    `comb(pdec(enc(m, pk(plus(k1, k2))), k1), pdec(enc(m, pk(plus(k1, k2))), k2)) = m`.

  This file gives a check on a list of rules that the kernel evaluates (`rulesStable`), and
  proves that a list that passes it has the property (`rootStable_of_check`).

  The check, for each rule `l = r` of the list (`Equation.stableK`): `l` is an application, the
  variables of `r` occur in `l`, and for every subterm `q` of `r` that is not a variable and
  every rule `l₂ = r₂` of the list, either `q` and `l₂` (its variables renamed apart) have no
  common instance, or, for their most general unifier `μ`, the instance `lμ` of the left-hand
  side is matched by a rule that comes before `l = r` in the list, or has an argument with a
  redex whatever the values of its variables.

  Why this suffices. Let `f(args)`, with irreducible arguments, match `l` by `σ`, and no
  earlier rule. A redex in `rσ` is not inside the value of a variable, since these values are
  subterms of the arguments. So it is `qσ = l₂τ` for a subterm `q` of `r` that is not a
  variable. Then `σ` and `τ` together are a unifier of `q` and `l₂`, so `f(args) = lσ` is an
  instance of `lμ`. If an earlier rule matches `lμ`, it matches `f(args)`; if an argument of
  `lμ` has a redex, so has an argument of `f(args)`. Both are excluded.

  Unification (`unifyK`) eliminates variables one by one and carries the left-hand side along.
  We do not prove that it finds a most general unifier, only what the argument needs: every
  common instance is an instance of what remains, and `lμ` has the same instance there as `l`
  (`unifyK_spec`). It has a bound on its number of steps; if the bound is reached, the check
  fails.

  The second half of the file extends the confluence check of `ConfluenceCheck.lean` to such
  lists of rules (`equationsCheckC`, `confluent_of_checkC`). Their left-hand sides often
  overlap, so the check also accepts equations whose critical pairs all join
  (`Equation.joinableK`, `confluent_of_joinable`); the section "Critical pairs that join" says how
  the kernel checks this, and why it suffices without a termination argument.
-/
import TamarinShared.Equations.ConfluenceCheck

set_option linter.unusedSectionVars false

namespace Tamarin

open Semantics

/-! ## What the definitions in `Tamarin.Equations.Checks` give -/

section Spec

variable {FN PN : Type} [DecidableEq FN] [DecidableEq PN]

theorem Semantics.EquationTerm.subst1s_eq (x : Nat) (t : EquationTerm) : ∀ ps : List EquationTerm, EquationTerm.subst1s x t ps = ps.map (EquationTerm.subst1 x t)
  | [] => rfl
  | p :: ps => by simp [EquationTerm.subst1s, EquationTerm.subst1s_eq x t ps]

theorem Semantics.EquationTerm.shiftKs_eq (k : Nat) : ∀ ps : List EquationTerm, EquationTerm.shiftKs k ps = ps.map (EquationTerm.shiftK k)
  | [] => rfl
  | p :: ps => by simp [EquationTerm.shiftKs, EquationTerm.shiftKs_eq k ps]

theorem Semantics.EquationTerm.subtermsKs_eq : ∀ ps : List EquationTerm, EquationTerm.subtermsKs ps = ps.flatMap EquationTerm.subtermsK
  | [] => rfl
  | p :: ps => by simp [EquationTerm.subtermsKs, EquationTerm.subtermsKs_eq ps]

/-- Replacing a variable by a term with the same value keeps the value of a term. -/
theorem Semantics.EquationTerm.inst_subst1 {θ : Nat → Semantics.Msg FN PN} {x : Nat} {t : EquationTerm} (h : θ x = t.inst θ) :
    ∀ p : EquationTerm, (EquationTerm.subst1 x t p).inst θ = p.inst θ := by
  intro p
  induction p using EquationTerm.ind with
  | hvar n =>
    simp only [EquationTerm.subst1]
    split
    · next e => subst e; rw [← h]; simp [EquationTerm.inst_var]
    · rfl
  | happ f ps ih =>
    simp only [EquationTerm.subst1, EquationTerm.subst1s_eq]
    rw [EquationTerm.inst_app, EquationTerm.inst_app, List.map_map]
    congr 1
    exact List.map_congr_left (fun p hp => ih p hp)

theorem Semantics.EquationTerm.inst_shiftK (θ : Nat → Semantics.Msg FN PN) (k : Nat) :
    ∀ p : EquationTerm, (p.shiftK k).inst θ = p.inst (fun n => θ (n + k)) := by
  intro p
  induction p using EquationTerm.ind with
  | hvar n => simp [EquationTerm.shiftK, EquationTerm.inst_var]
  | happ f ps ih =>
    simp only [EquationTerm.shiftK, EquationTerm.shiftKs_eq]
    rw [EquationTerm.inst_app, EquationTerm.inst_app, List.map_map]
    congr 1
    exact List.map_congr_left (fun p hp => ih p hp)

theorem Semantics.EquationTerm.boundKs_ge : ∀ {ps : List EquationTerm} {p : EquationTerm}, p ∈ ps → p.boundK ≤ EquationTerm.boundKs ps
  | q :: qs, p, h => by
    simp only [EquationTerm.boundKs]
    rcases List.mem_cons.1 h with rfl | h
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (EquationTerm.boundKs_ge h) (Nat.le_max_right _ _)

/-- The variables of a term are below its bound. -/
theorem Semantics.EquationTerm.lt_boundK : ∀ (p : EquationTerm) (n : Nat), n ∈ p.vars → n < p.boundK := by
  intro p
  induction p using EquationTerm.ind with
  | hvar m => intro n hn; simp [Semantics.Term.vars_var] at hn; subst hn; simp [EquationTerm.boundK]
  | happ f ps ih =>
    intro n hn
    simp only [Semantics.Term.vars_app, List.mem_flatMap] at hn
    obtain ⟨p, hp, hnp⟩ := hn
    simp only [EquationTerm.boundK]
    exact Nat.lt_of_lt_of_le (ih p hp n hnp) (EquationTerm.boundKs_ge hp)

/-- The values `σ` for the variables below `k`, and `τ` for the variables renamed by `k`. -/
def mergeS (k : Nat) (σ τ : Nat → Semantics.Msg FN PN) : Nat → Semantics.Msg FN PN :=
  fun n => if n < k then σ n else τ (n - k)

theorem Semantics.EquationTerm.inst_mergeS_left {k : Nat} (σ τ : Nat → Semantics.Msg FN PN) {p : EquationTerm} (h : ∀ n ∈ p.vars, n < k) :
    p.inst (mergeS k σ τ) = p.inst σ :=
  EquationTerm.inst_congr _ _ p (fun n hn => by simp [mergeS, h n hn])

theorem Semantics.EquationTerm.inst_mergeS_right (k : Nat) (σ τ : Nat → Semantics.Msg FN PN) (p : EquationTerm) :
    (p.shiftK k).inst (mergeS k σ τ) = p.inst τ := by
  rw [EquationTerm.inst_shiftK]
  exact EquationTerm.inst_congr _ _ p (fun n _ => by
    have : ¬ (n + k < k) := by omega
    simp [mergeS, this])

/-- The subterms of a term that are not variables: their instances are subterms of the
    instance, and their variables are variables of the term. -/
theorem Semantics.EquationTerm.subtermsK_spec (σ : Nat → Semantics.Msg FN PN) :
    ∀ p : EquationTerm, ∀ q ∈ p.subtermsK, Tamarin.Sub (q.inst σ) (p.inst σ) ∧ ∀ n ∈ q.vars, n ∈ p.vars := by
  intro p
  induction p using EquationTerm.ind with
  | hvar n => intro q hq; simp [EquationTerm.subtermsK] at hq
  | happ f ps ih =>
    intro q hq
    simp only [EquationTerm.subtermsK, EquationTerm.subtermsKs_eq, List.mem_cons, List.mem_flatMap] at hq
    rcases hq with rfl | ⟨p, hp, hq⟩
    · exact ⟨.refl _, fun _ h => h⟩
    · obtain ⟨h1, h2⟩ := ih p hp q hq
      refine ⟨?_, fun n hn => ?_⟩
      · rw [EquationTerm.inst_app]
        exact .arg (List.mem_map_of_mem hp) h1
      · simp only [Semantics.Term.vars_app, List.mem_flatMap]
        exact ⟨p, hp, h2 n hn⟩

/-- A subterm of an instance is inside the value of a variable, or it is the instance of a
    subterm that is not a variable. -/
theorem Semantics.EquationTerm.sub_inst_cases (σ : Nat → Semantics.Msg FN PN) :
    ∀ (p : EquationTerm) {s : Semantics.Msg FN PN}, Tamarin.Sub s (p.inst σ) →
      (∃ n ∈ p.vars, Tamarin.Sub s (σ n)) ∨ ∃ q ∈ p.subtermsK, s = q.inst σ := by
  intro p
  induction p using EquationTerm.ind with
  | hvar n => intro s hs; exact .inl ⟨n, by simp [Semantics.Term.vars_var], by simpa [EquationTerm.inst_var, EquationTerm.inst_app] using hs⟩
  | happ f ps ih =>
    intro s hs
    rw [EquationTerm.inst_app] at hs
    generalize ht : Semantics.Term.app f (ps.map (fun p => p.inst σ)) = t at hs
    cases hs with
    | refl =>
      subst ht
      exact .inr ⟨.app f ps, by simp [EquationTerm.subtermsK], by rw [EquationTerm.inst_app]⟩
    | arg ha hsub =>
      simp only [Semantics.Term.app.injEq] at ht
      obtain ⟨-, rfl⟩ := ht
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 ha
      rcases ih p hp hsub with ⟨n, hn, h⟩ | ⟨q, hq, h⟩
      · exact .inl ⟨n, by simp only [Semantics.Term.vars_app, List.mem_flatMap]; exact ⟨p, hp, hn⟩, h⟩
      · refine .inr ⟨q, ?_, h⟩
        simp only [EquationTerm.subtermsK, EquationTerm.subtermsKs_eq, List.mem_cons, List.mem_flatMap]
        exact .inr ⟨p, hp, hq⟩

theorem Sub.sizeOf_le {s t : Semantics.Msg FN PN} (h : Sub s t) : sizeOf s ≤ sizeOf t := by
  induction h with
  | refl => exact Nat.le_refl _
  | arg ha _ ih =>
    have := List.sizeOf_lt_of_mem ha
    simp only [Semantics.Term.app.sizeOf_spec]
    omega

theorem Semantics.EquationTerm.occursKs_eq (x : Nat) : ∀ ps : List EquationTerm, EquationTerm.occursKs x ps = ps.any (EquationTerm.occursK x)
  | [] => rfl
  | p :: ps => by simp [EquationTerm.occursKs, EquationTerm.occursKs_eq x ps]

/-- The value of a variable that occurs in a term is a subterm of the term's value. -/
theorem Semantics.EquationTerm.sub_of_occursK (θ : Nat → Semantics.Msg FN PN) {x : Nat} :
    ∀ p : EquationTerm, p.occursK x = true → Tamarin.Sub (θ x) (p.inst θ) := by
  intro p
  induction p using EquationTerm.ind with
  | hvar n =>
    intro h
    simp only [EquationTerm.occursK, beq_iff_eq] at h
    subst h
    simp only [EquationTerm.inst_var]
    exact .refl _
  | happ f ps ih =>
    intro h
    simp only [EquationTerm.occursK, EquationTerm.occursKs_eq, List.any_eq_true] at h
    obtain ⟨p, hp, hocc⟩ := h
    rw [EquationTerm.inst_app]
    exact .arg (List.mem_map_of_mem hp) (ih p hp hocc)

/-- The occurs check: a variable is not equal to an application in which it occurs. -/
theorem Semantics.EquationTerm.occurs_ne (θ : Nat → Semantics.Msg FN PN) {x : Nat} {g : String} {qs : List EquationTerm}
    (h : EquationTerm.occursKs x qs = true) (he : θ x = EquationTerm.inst θ (.app g qs)) : False := by
  rw [EquationTerm.occursKs_eq, List.any_eq_true] at h
  obtain ⟨q, hq, hocc⟩ := h
  have h1 := (EquationTerm.sub_of_occursK θ q hocc).sizeOf_le
  have h2 := List.sizeOf_lt_of_mem (List.mem_map_of_mem (f := fun p => EquationTerm.inst θ p) hq)
  rw [EquationTerm.inst_app] at he
  have h3 := congrArg sizeOf he
  simp only [Semantics.Term.app.sizeOf_spec] at h3
  omega

theorem substEqs_spec {θ : Nat → Semantics.Msg FN PN} {x : Nat} {t : EquationTerm} (h : θ x = t.inst θ) :
    ∀ es : List (EquationTerm × EquationTerm), (∀ e ∈ es, e.1.inst θ = e.2.inst θ) →
      ∀ e ∈ substEqs x t es, e.1.inst θ = e.2.inst θ
  | [], _ => by simp [substEqs]
  | e :: es, hes => by
    intro e' he'
    simp only [substEqs, List.mem_cons] at he'
    rcases he' with rfl | he'
    · simp only [EquationTerm.inst_subst1 h]
      exact hes e (by simp)
    · exact substEqs_spec h es (fun e'' h'' => hes e'' (List.mem_cons_of_mem _ h'')) e' he'

theorem Semantics.EquationTerm.zipEqs_spec (θ : Nat → Semantics.Msg FN PN) : ∀ (ps qs : List EquationTerm),
    ps.map (fun p => p.inst θ) = qs.map (fun q => q.inst θ) →
      ∃ new, EquationTerm.zipEqs ps qs = some new ∧ ∀ e ∈ new, e.1.inst θ = e.2.inst θ
  | [], [], _ => ⟨[], rfl, by simp⟩
  | p :: ps, q :: qs, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    obtain ⟨new, hn, hnew⟩ := EquationTerm.zipEqs_spec θ ps qs h.2
    refine ⟨(p, q) :: new, by simp [EquationTerm.zipEqs, hn], ?_⟩
    intro e he
    rcases List.mem_cons.1 he with rfl | he
    · exact h.1
    · exact hnew e he
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

/-- **What unification gives.** If the values `θ` solve the equations, the equations are not
    found unsolvable, and the term that is carried along keeps its value. -/
theorem unifyK_spec (θ : Nat → Semantics.Msg FN PN) : ∀ (fuel : Nat) (es : List (EquationTerm × EquationTerm)) (l : EquationTerm),
    (∀ e ∈ es, e.1.inst θ = e.2.inst θ) →
      match unifyK fuel es l with
      | none => True
      | some none => False
      | some (some l') => l'.inst θ = l.inst θ
  | 0, _, _, _ => by simp [unifyK]
  | _ + 1, [], l, _ => by simp [unifyK]
  | fuel + 1, (s, t) :: es, l, hes => by
    have hst : s.inst θ = t.inst θ := hes (s, t) (by simp)
    have hrest : ∀ e ∈ es, e.1.inst θ = e.2.inst θ := fun e he => hes e (List.mem_cons_of_mem _ he)
    have elim : ∀ (x : Nat) (u : EquationTerm), θ x = u.inst θ →
        match unifyK fuel (substEqs x u es) (EquationTerm.subst1 x u l) with
        | none => True
        | some none => False
        | some (some l') => l'.inst θ = l.inst θ := by
      intro x u hxu
      have := unifyK_spec θ fuel (substEqs x u es) (EquationTerm.subst1 x u l) (substEqs_spec hxu es hrest)
      rw [EquationTerm.inst_subst1 hxu] at this
      exact this
    cases s using EquationTerm.cases with
    | var x =>
      cases t using EquationTerm.cases with
      | var y =>
        by_cases hxy : x = y
        · simp only [unifyK, hxy, ↓reduceIte]
          exact unifyK_spec θ fuel es l hrest
        · simp only [unifyK, hxy, ↓reduceIte]
          exact elim x (.var y) (by simpa [EquationTerm.inst_var, EquationTerm.inst_app] using hst)
      | app g qs =>
        cases hocc : EquationTerm.occursKs x qs with
        | true =>
          simp only [unifyK, hocc, ↓reduceIte]
          exact EquationTerm.occurs_ne θ hocc (by simpa [EquationTerm.inst_var, EquationTerm.inst_app] using hst)
        | false =>
          simp only [unifyK, hocc, Bool.false_eq_true, ↓reduceIte]
          exact elim x (.app g qs) (by simpa [EquationTerm.inst_var, EquationTerm.inst_app] using hst)
    | app f ps =>
      cases t using EquationTerm.cases with
      | var y =>
        cases hocc : EquationTerm.occursKs y ps with
        | true =>
          simp only [unifyK, hocc, ↓reduceIte]
          exact EquationTerm.occurs_ne θ hocc (by simpa [EquationTerm.inst_var, EquationTerm.inst_app] using hst.symm)
        | false =>
          simp only [unifyK, hocc, Bool.false_eq_true, ↓reduceIte]
          exact elim y (.app f ps) (by simpa [EquationTerm.inst_var, EquationTerm.inst_app] using hst.symm)
      | app g qs =>
        rw [EquationTerm.inst_app, EquationTerm.inst_app] at hst
        simp only [Semantics.Term.app.injEq] at hst
        obtain ⟨rfl, hargs⟩ := hst
        obtain ⟨new, hn, hnew⟩ := EquationTerm.zipEqs_spec θ ps qs hargs
        simp only [unifyK, ↓reduceIte, hn]
        refine unifyK_spec θ fuel (new ++ es) l (fun e he => ?_)
        rcases List.mem_append.1 he with he | he
        · exact hnew e he
        · exact hrest e he

/-- A term that matches a left-hand side with its variables frozen is an instance of it for
    all values of the variables. -/
theorem gmatch_frz_inst {l u : EquationTerm} {s : MatchSubst Nat Empty} (h : gmatch l (EquationTerm.inst frz u) [] = some s)
    (θ : Nat → Semantics.Msg FN PN) : l.inst (fun n => (s.fn n).thaw θ) = u.inst θ := by
  obtain ⟨-, hi⟩ := gmatch_sound l _ [] s h
  have := congrArg (Semantics.Term.thaw θ) (hi s (.refl _))
  rwa [EquationTerm.thaw_inst, EquationTerm.thaw_frz] at this

/-- A rewrite step needs a redex: a subterm that is an instance of a left-hand side. -/
theorem Step.exists_redex {R : List Equation} {a u : Semantics.Msg FN PN} (h : Step R a u) :
    ∃ r ∈ R, ∃ τ : Nat → Semantics.Msg FN PN, Sub (r.lhs.inst τ) a := by
  induction h with
  | root hr θ => exact ⟨_, hr, θ, .refl _⟩
  | arg f pre post _ ih =>
    obtain ⟨r, hr, τ, hs⟩ := ih
    exact ⟨r, hr, τ, .arg (by simp) hs⟩

/-- A term with a redex is not irreducible. -/
theorem not_irreducible_of_redex {R : List Equation} {r : Equation} (hr : r ∈ R) {τ : Nat → Semantics.Msg FN PN}
    {t : Semantics.Msg FN PN} (hs : Sub (r.lhs.inst τ) t) : ¬ Irreducible R t := by
  intro hirr
  exact (hirr.sub hs) _ (Step.root hr τ)

theorem stableFrom_spec {R : List Equation} : ∀ (rest pre : List Equation), stableFrom R pre rest = true →
    ∀ l₁ r l₂, rest = l₁ ++ r :: l₂ → r.stableK R (pre ++ l₁) = true
  | [], _, _, l₁, r, l₂, h => by simp at h
  | a :: rest, pre, hst, l₁, r, l₂, h => by
    simp only [stableFrom, Bool.and_eq_true] at hst
    cases l₁ with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at h
      obtain ⟨rfl, -⟩ := h
      simpa using hst.1
    | cons b l₁ =>
      simp only [List.cons_append, List.cons.injEq] at h
      obtain ⟨rfl, h⟩ := h
      have := stableFrom_spec rest (pre ++ [a]) hst.2 l₁ r l₂ h
      simpa using this

end Spec

/-! ## The check suffices -/

/-- **A list of rules that passes the check has the property of the normaliser theorems**: root
    rewriting with the first matching rule gives normal forms. -/
theorem rootStable_of_check {R : List Equation} (h : rulesStable R = true) : RootStable R := by
  have hrule : ∀ l₁ r l₂, R = l₁ ++ r :: l₂ → r.stableK R l₁ = true := by
    intro l₁ r l₂ he
    simpa using stableFrom_spec R [] h l₁ r l₂ he
  have hmem : ∀ r ∈ R, ∃ l₁ l₂, R = l₁ ++ r :: l₂ := fun r hr => List.append_of_mem hr
  have hlhs : ∀ r ∈ R, ∃ g ps, r.lhs = .app g ps := by
    intro r hr
    obtain ⟨l₁, l₂, he⟩ := hmem r hr
    have := hrule l₁ r l₂ he
    unfold Equation.stableK at this
    cases hl : r.lhs using EquationTerm.cases with
    | var n => simp [hl] at this
    | app g ps => exact ⟨g, ps, rfl⟩
  have hvars : ∀ r ∈ R, ∀ n ∈ r.rhs.vars, n ∈ r.lhs.vars := by
    intro r hr n hn
    obtain ⟨l₁, l₂, he⟩ := hmem r hr
    have := hrule l₁ r l₂ he
    unfold Equation.stableK at this
    obtain ⟨g, ps, hl⟩ := hlhs r hr
    simp only [hl, Bool.and_eq_true, List.all_eq_true] at this
    have h1 := this.1 n hn
    rw [hl]
    simpa using h1
  refine ⟨hlhs, hvars, ?_⟩
  intro FN PN _ _ f args hargs
  unfold rootNf
  cases hfind : R.findSome? (fun r => r.grewrite? f args) with
  | none => exact irreducible_app hlhs (List.findSome?_eq_none_iff.1 hfind) hargs
  | some t =>
    obtain ⟨l₁, r, l₂, hR, hrw, hbefore⟩ := List.findSome?_eq_some_iff.1 hfind
    have hr : r ∈ R := by rw [hR]; simp
    obtain ⟨g, ps, s, hl, -, rfl, hi⟩ := Equation.grewrite?_some hrw
    have hst := hrule l₁ r l₂ hR
    unfold Equation.stableK at hst
    simp only [hl, Bool.and_eq_true, List.all_eq_true] at hst
    obtain ⟨-, hsub⟩ := hst
    -- the values of the variables are irreducible
    have hσ : ∀ n ∈ r.lhs.vars, Irreducible R (s.fn n) := by
      intro n hn
      rw [hl] at hn
      simp only [Semantics.Term.vars_app, List.mem_flatMap] at hn
      obtain ⟨p, hp, hnp⟩ := hn
      rw [hl, EquationTerm.inst_app] at hi
      simp only [Semantics.Term.app.injEq] at hi
      have hmem' : EquationTerm.inst s.fn p ∈ args := by rw [← hi.2]; exact List.mem_map_of_mem hp
      exact (hargs _ hmem').sub (EquationTerm.sub_inst s.fn p n hnp)
    simp only
    intro u hstep
    obtain ⟨r2, hr2, τ, hred⟩ := hstep.exists_redex
    rcases EquationTerm.sub_inst_cases s.fn r.rhs hred with ⟨n, hn, hin⟩ | ⟨q, hq, hqe⟩
    · exact not_irreducible_of_redex hr2 hin (hσ n (hvars r hr n hn))
    · -- the redex is the instance of a subterm that is not a variable
      let k := max r.lhs.boundK r.rhs.boundK
      let θ := mergeS k s.fn τ
      have hlk : ∀ n ∈ r.lhs.vars, n < k := fun n hn =>
        Nat.lt_of_lt_of_le (EquationTerm.lt_boundK _ n hn) (Nat.le_max_left _ _)
      have hqk : ∀ n ∈ q.vars, n < k := fun n hn =>
        Nat.lt_of_lt_of_le (EquationTerm.lt_boundK _ n ((EquationTerm.subtermsK_spec s.fn r.rhs q hq).2 n hn))
          (Nat.le_max_right _ _)
      have hunif : ∀ e ∈ [(q, r2.lhs.shiftK k)], e.1.inst θ = e.2.inst θ := by
        intro e he
        simp only [List.mem_singleton] at he
        subst he
        simp only [θ]
        rw [EquationTerm.inst_mergeS_left s.fn τ hqk, EquationTerm.inst_mergeS_right, ← hqe]
      have hspec := unifyK_spec θ unifyFuel _ r.lhs hunif
      have hchk := hsub q hq r2 hr2
      rw [← hl] at hchk
      revert hspec hchk
      cases unifyK unifyFuel [(q, r2.lhs.shiftK k)] r.lhs with
      | none => intro _ hchk; simp at hchk
      | some o =>
        cases o with
        | none => intro hspec _; exact hspec
        | some l' =>
          intro hspec hchk
          simp only at hspec hchk
          have hl' : l'.inst θ = Semantics.Term.app f args := by
            rw [hspec]
            simp only [θ]
            rw [EquationTerm.inst_mergeS_left s.fn τ hlk, hi]
          simp only [Bool.or_eq_true, List.any_eq_true, Option.isSome_iff_exists] at hchk
          rcases hchk with ⟨r1, hr1, s1, hm⟩ | hredarg
          · -- an earlier rule matches
            have hinst := gmatch_frz_inst hm θ
            rw [hl'] at hinst
            have hr1R : r1 ∈ R := by rw [hR]; simp [hr1]
            exact Equation.grewrite?_none (hbefore r1 hr1) (hlhs r1 hr1R) _ hinst
          · -- an argument has a redex
            cases l' using EquationTerm.cases with
            | var n => simp [EquationTerm.redexArgK] at hredarg
            | app g' ps' =>
              simp only [EquationTerm.redexArgK, List.any_eq_true, redexRootK, Option.isSome_iff_exists,
                EquationTerm.subtermsKs_eq, List.mem_flatMap] at hredarg
              obtain ⟨v, ⟨p', hp', hv⟩, r3, hr3, s3, hm⟩ := hredarg
              have hinst := gmatch_frz_inst hm θ
              rw [EquationTerm.inst_app] at hl'
              simp only [Semantics.Term.app.injEq] at hl'
              have hmem' : p'.inst θ ∈ args := by rw [← hl'.2]; exact List.mem_map_of_mem hp'
              have hsub' : Sub (r3.lhs.inst (fun n => (s3.fn n).thaw θ)) (p'.inst θ) := by
                rw [hinst]; exact (EquationTerm.subtermsK_spec θ p' v hv).1
              exact not_irreducible_of_redex hr3 hsub' (hargs _ hmem')

/-- Subterm-convergent equations, or equations that pass the check: root rewriting gives normal
    forms. -/
theorem rootStable_of_sc_or_check {R : List Equation}
    (h : (R.all (Equation.subtermConvergent R) || rulesStable R) = true) : RootStable R := by
  rcases Bool.or_eq_true_iff.1 h with h | h
  · exact rootStable_of_subtermConvergent (by simpa using h)
  · exact rootStable_of_check h

/-! ## Critical pairs that join

  The check `Equation.overlapFree` allows no overlap of left-hand sides but that of an equation
  with one that subsumes it. Equations that are not subterm-convergent often overlap: a derived
  rule is an instance of its equation, and trapdoor commitments have the equations

    `tdcommit(m2, f(m1, r, td, m2), td) = tdcommit(m1, r, td)`,
    `f(m1, f(m, r, td, m1), td, m2) = f(m, r, td, m2)`,

  the second of which rewrites inside the left-hand side of the first. For such equations we
  check that every critical pair joins: we unify a subterm of a left-hand side with another
  left-hand side, and normalise both sides of the resulting instance of the equation. The
  normaliser works on terms with variables (`snfK`). It follows `nf`: at each application it
  takes the first rule whose left-hand side matches, and it needs that no earlier rule can match
  an instance of the application (the two do not unify, `EquationTerm.noMatchK`); otherwise it gives up.
  The values of the variables of the two rules are irreducible, so the terms that the unifier
  substitutes for them are too (`K`), and the normaliser leaves them, and every term that it
  reaches and that is one of them, as they are. -/

section Join

variable {FN PN : Type} [DecidableEq FN] [DecidableEq PN] {R : List Equation}

theorem unfrzs_eq : ∀ as : List M0, unfrzs as = as.map unfrz
  | [] => rfl
  | a :: as => by simp [unfrzs, unfrzs_eq as]

theorem inst_unfrz (ρ : Nat → Semantics.Msg FN PN) : ∀ m : M0, (unfrz m).inst ρ = m.thaw ρ := by
  intro m
  induction m using Semantics.Msg.ind with
  | hpub e => exact nomatch e
  | hfresh n => simp [unfrz, EquationTerm.inst_var, Semantics.Term.thaw]
  | happ f as ih =>
    simp only [unfrz, unfrzs_eq]
    rw [EquationTerm.inst_app, Semantics.Term.thaw_app, List.map_map]
    congr 1
    exact List.map_congr_left (fun a ha => ih a ha)

theorem subsMs_eq : ∀ as : List M0, subsMs as = as.flatMap subsM
  | [] => rfl
  | a :: as => by simp [subsMs, subsMs_eq as]

/-- The instance of a subterm is a subterm of the instance. -/
theorem sub_of_mem_subsM (ρ : Nat → Semantics.Msg FN PN) : ∀ (m : M0), ∀ m' ∈ subsM m, Sub (m'.thaw ρ) (m.thaw ρ) := by
  intro m
  induction m using Semantics.Msg.ind with
  | hpub e => exact nomatch e
  | hfresh n => intro m' h; simp [subsM] at h; subst h; exact .refl _
  | happ f as ih =>
    intro m' h
    simp only [subsM, subsMs_eq, List.mem_cons, List.mem_flatMap] at h
    rcases h with rfl | ⟨a, ha, hm⟩
    · exact .refl _
    · rw [Semantics.Term.thaw_app]
      exact .arg (List.mem_map_of_mem ha) (ih a ha m' hm)

theorem Semantics.EquationTerm.noMatchK_spec {l t : EquationTerm} (h : EquationTerm.noMatchK l t = true) (ρ τ : Nat → Semantics.Msg FN PN) :
    l.inst τ ≠ t.inst ρ := by
  intro he
  have hspec := unifyK_spec (mergeS t.boundK ρ τ) unifyFuel [(t, l.shiftK t.boundK)] t (by
    intro e hmem
    simp only [List.mem_singleton] at hmem
    subst hmem
    simp only
    rw [EquationTerm.inst_mergeS_left ρ τ (fun n hn => EquationTerm.lt_boundK t n hn), EquationTerm.inst_mergeS_right, he])
  unfold EquationTerm.noMatchK at h
  revert h hspec
  cases unifyK unifyFuel [(t, l.shiftK t.boundK)] t with
  | none => intro h _; simp at h
  | some o =>
    cases o with
    | none => intro _ hspec; exact hspec
    | some l' => intro h _; simp at h

/-- Rewriting with a rule commutes with the instantiation of frozen variables. -/
theorem grewrite?_thaw {r : Equation} (hv : ∀ n ∈ r.rhs.vars, n ∈ r.lhs.vars) {g : String} {ws : List M0}
    {t : M0} (h : r.grewrite? g ws = some t) (ρ : Nat → Semantics.Msg FN PN) :
    r.grewrite? g (ws.map (Semantics.Term.thaw ρ)) = some (t.thaw ρ) := by
  obtain ⟨g', ps, s, hl, hs, rfl, hi⟩ := Equation.grewrite?_some h
  have hi' : r.lhs.inst (fun n => (s.fn n).thaw ρ) = .app g (ws.map (Semantics.Term.thaw ρ)) := by
    rw [← EquationTerm.thaw_inst, hi, Semantics.Term.thaw_app]
  rw [hl, EquationTerm.inst_app] at hi'
  simp only [Semantics.Term.app.injEq] at hi'
  obtain ⟨rfl, hargs⟩ := hi'
  obtain ⟨s', hs', -⟩ := gmatchs_complete (fun n => (s.fn n).thaw ρ) ps [] (fun _ _ h => by simp at h)
  rw [hargs] at hs'
  obtain ⟨-, hsound⟩ := gmatchs_sound ps _ [] s' hs'
  have he : r.lhs.inst s'.fn = r.lhs.inst (fun n => (s.fn n).thaw ρ) := by
    rw [hl, EquationTerm.inst_app, EquationTerm.inst_app, hsound s' (.refl _), hargs]
  have hag := EquationTerm.inst_eq_vars r.lhs he
  unfold Equation.grewrite?
  simp only [hl, ↓reduceIte, hs', Option.map_some, Option.some.injEq]
  rw [EquationTerm.inst_congr s'.fn (fun n => (s.fn n).thaw ρ) r.rhs (fun n hn => hag n (hv n hn)), EquationTerm.thaw_inst]

/-- What `srootK` gives: root rewriting of the instance. -/
theorem srootK_spec (ρ : Nat → Semantics.Msg FN PN) {g : String} {ws : List M0} :
    ∀ (rs : List Equation), (∀ r ∈ rs, ∀ n ∈ r.rhs.vars, n ∈ r.lhs.vars) → ∀ {t : M0}, srootK rs g ws = some t →
      (match rs.findSome? (fun r => r.grewrite? g (ws.map (Semantics.Term.thaw ρ))) with
        | some u => u
        | none => .app g (ws.map (Semantics.Term.thaw ρ))) = t.thaw ρ
  | [], _, t, h => by
    simp only [srootK, Option.some.injEq] at h
    subst h
    simp [Semantics.Term.thaw_app]
  | r :: rs, hv, t, h => by
    simp only [srootK] at h
    cases hrw : r.grewrite? g ws with
    | some u =>
      rw [hrw] at h
      simp only [Option.some.injEq] at h
      subst h
      simp only [List.findSome?_cons, grewrite?_thaw (hv r (by simp)) hrw ρ]
    | none =>
      rw [hrw] at h
      simp only at h
      split at h
      · next hnm =>
        have hnone : r.grewrite? g (ws.map (Semantics.Term.thaw ρ)) = none := by
          cases hc : r.grewrite? g (ws.map (Semantics.Term.thaw ρ)) with
          | none => rfl
          | some u =>
            exfalso
            obtain ⟨_, _, s, _, _, _, hi⟩ := Equation.grewrite?_some hc
            refine EquationTerm.noMatchK_spec hnm ρ s.fn ?_
            rw [hi, inst_unfrz, Semantics.Term.thaw_app]
        simp only [List.findSome?_cons, hnone]
        exact srootK_spec ρ rs (fun r' hr' => hv r' (List.mem_cons_of_mem _ hr')) h
      · cases h

theorem snfKs_spec (ρ : Nat → Semantics.Msg FN PN) {K : List M0} (f : M0 → Option M0) :
    ∀ (ms ws : List M0), (∀ m ∈ ms, ∀ w, snfK R K m = some w → nf R (m.thaw ρ) = w.thaw ρ) →
      snfKs R K ms = some ws → (ms.map (Semantics.Term.thaw ρ)).map (nf R) = ws.map (Semantics.Term.thaw ρ)
  | [], ws, _, h => by simp only [snfKs, Option.some.injEq] at h; subst h; rfl
  | m :: ms, ws, ih, h => by
    simp only [snfKs] at h
    cases h1 : snfK R K m with
    | none => rw [h1] at h; simp at h
    | some w =>
      cases h2 : snfKs R K ms with
      | none => rw [h1, h2] at h; simp at h
      | some ws' =>
        rw [h1, h2] at h
        simp only [Option.some.injEq] at h
        subst h
        simp only [List.map_cons, List.cons.injEq]
        exact ⟨ih m (by simp) w h1, snfKs_spec ρ f ms ws' (fun m' hm' => ih m' (List.mem_cons_of_mem _ hm')) h2⟩

/-- Root rewriting leaves an irreducible application as it is. -/
theorem rootNf_self_of_irreducible {f : String} {args : List (Semantics.Msg FN PN)}
    (h : Irreducible R (.app f args)) : rootNf R f args = .app f args := by
  unfold rootNf
  split
  · next t ht =>
    obtain ⟨r, hr, hrw⟩ := List.exists_of_findSome?_eq_some ht
    obtain ⟨_, _, s, _, _, rfl, hi⟩ := Equation.grewrite?_some hrw
    exact absurd (hi ▸ Step.root hr s.fn) (h _)
  · rfl

/-- **What the normaliser on terms with variables gives**: the normal form of every instance
    with irreducible values of the terms `K`. -/
theorem snfK_spec (hv : ∀ r ∈ R, ∀ n ∈ r.rhs.vars, n ∈ r.lhs.vars) (ρ : Nat → Semantics.Msg FN PN) {K : List M0}
    (hK : ∀ m ∈ K, Irreducible R (m.thaw ρ)) : ∀ (m : M0) (w : M0), snfK R K m = some w →
      nf R (m.thaw ρ) = w.thaw ρ := by
  intro m
  induction m using Semantics.Msg.ind with
  | hpub e => exact nomatch e
  | hfresh n =>
    intro w h
    simp only [snfK] at h
    split at h
    · next hc =>
      simp only [Option.some.injEq] at h
      subst h
      exact nf_eq_of_irreducible (hK _ (by simpa using hc))
    · cases h
  | happ g ms ih =>
    intro w h
    simp only [snfK] at h
    split at h
    · next hc =>
      simp only [Option.some.injEq] at h
      subst h
      exact nf_eq_of_irreducible (hK _ (by simpa using hc))
    · cases hs : snfKs R K ms with
      | none => rw [hs] at h; simp at h
      | some ws =>
        rw [hs] at h
        simp only at h
        rw [Semantics.Term.thaw_app, nf_app, snfKs_spec ρ (snfK R K) ms ws ih hs]
        split at h
        · next hc =>
          simp only [Option.some.injEq] at h
          subst h
          have hirr := hK _ (by simpa using hc)
          rw [Semantics.Term.thaw_app] at hirr ⊢
          exact rootNf_self_of_irreducible hirr
        · exact srootK_spec ρ R hv h

/-- **Terms that pass `joinK` have the same normal form**, for irreducible values of `K`. -/
theorem joinK_spec (hv : ∀ r ∈ R, ∀ n ∈ r.rhs.vars, n ∈ r.lhs.vars) {K : List EquationTerm} {a b : EquationTerm}
    (h : joinK R K a b = true) (ρ : Nat → Semantics.Msg FN PN) (hK : ∀ p ∈ K, Irreducible R (p.inst ρ)) :
    nf R (a.inst ρ) = nf R (b.inst ρ) := by
  unfold joinK at h
  rcases Bool.or_eq_true_iff.1 h with h | h
  · rw [of_decide_eq_true h]
  · have hK' : ∀ m ∈ subsMs (K.map (EquationTerm.inst frz)), Irreducible R (m.thaw ρ) := by
      intro m hm
      rw [subsMs_eq, List.mem_flatMap] at hm
      obtain ⟨m0, hm0, hsub⟩ := hm
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hm0
      have := sub_of_mem_subsM ρ _ m hsub
      rw [EquationTerm.thaw_frz] at this
      exact (hK p hp).sub this
    revert h
    cases ha : snfK R (subsMs (K.map (EquationTerm.inst frz))) (EquationTerm.inst frz a) with
    | none => intro h; simp at h
    | some u =>
      cases hb : snfK R (subsMs (K.map (EquationTerm.inst frz))) (EquationTerm.inst frz b) with
      | none => intro h; simp at h
      | some w =>
        intro h
        simp only [decide_eq_true_eq] at h
        subst h
        have h1 := snfK_spec hv ρ hK' _ _ ha
        have h2 := snfK_spec hv ρ hK' _ _ hb
        rw [EquationTerm.thaw_frz] at h1 h2
        rw [h1, h2]

theorem varsShift_inst (θ : Nat → Semantics.Msg FN PN) (k : Nat) :
    ∀ ns : List Nat, (varsShift k ns).map (fun p => p.inst θ) = ns.map (fun n => θ (n + k))
  | [] => rfl
  | n :: ns => by simp [varsShift, EquationTerm.inst_var, varsShift_inst θ k ns]

/-- **What the check of a critical pair gives**: for irreducible values that solve the equation,
    the two terms have the same normal form. -/
theorem cpJoinK_spec (hv : ∀ r ∈ R, ∀ n ∈ r.rhs.vars, n ∈ r.lhs.vars) {k : Nat} {e : EquationTerm × EquationTerm} {a b : EquationTerm}
    {xs ys : List Nat} (h : cpJoinK R k e a b xs ys = true) (θ : Nat → Semantics.Msg FN PN)
    (hθ : ∀ n, Irreducible R (θ n)) (he : e.1.inst θ = e.2.inst θ) :
    nf R (a.inst θ) = nf R (b.inst θ) := by
  have hspec := unifyK_spec θ unifyFuel [e] (.app "" (a :: b :: (varsShift 0 xs ++ varsShift k ys)))
    (by intro e' he'; simp only [List.mem_singleton] at he'; subst he'; exact he)
  unfold cpJoinK at h
  split at h
  · cases h
  · next heq => rw [heq] at hspec; exact absurd hspec id
  · next g a' b' K heq =>
    rw [heq] at hspec
    simp only at hspec
    rw [EquationTerm.inst_app, EquationTerm.inst_app] at hspec
    simp only [Semantics.Term.app.injEq, List.map_cons, List.cons.injEq] at hspec
    obtain ⟨-, ha, hb, hK⟩ := hspec
    rw [← ha, ← hb]
    refine joinK_spec hv h θ (fun p hp => ?_)
    have hmem : EquationTerm.inst θ p ∈ K.map (fun p => EquationTerm.inst θ p) := List.mem_map_of_mem hp
    rw [hK, List.map_append, varsShift_inst, varsShift_inst, List.mem_append] at hmem
    rcases hmem with hmem | hmem
    · obtain ⟨n, -, hn⟩ := List.mem_map.1 hmem
      rw [← hn]; exact hθ _
    · obtain ⟨n, -, hn⟩ := List.mem_map.1 hmem
      rw [← hn]; exact hθ _
  · cases h

/-- A reducible term has an innermost redex: an instance of a left-hand side whose arguments
    are irreducible. -/
theorem exists_innermost_redex (hl : ∀ r ∈ R, ∃ g ps, r.lhs = .app g ps) :
    ∀ t : Semantics.Msg FN PN, ¬ Irreducible R t →
      ∃ r ∈ R, ∃ τ : Nat → Semantics.Msg FN PN, Sub (r.lhs.inst τ) t ∧
        ∀ g as, r.lhs.inst τ = .app g as → ∀ a ∈ as, Irreducible R a := by
  intro t
  induction t using Semantics.Msg.ind with
  | hpub p => intro h; exact absurd (irreducible_atom hl (by simp)) h
  | hfresh n => intro h; exact absurd (irreducible_atom hl (by simp)) h
  | happ f args ih =>
    intro h
    by_cases hall : ∀ a ∈ args, Irreducible R a
    · -- the redex is at the root
      have hex : ∃ u, Step R (.app f args) u := by
        apply Classical.byContradiction
        intro hne
        exact h (fun u hs => hne ⟨u, hs⟩)
      obtain ⟨u, hs⟩ := hex
      suffices ∀ t u, Step R t u → t = .app f args →
          ∃ r ∈ R, ∃ τ : Nat → Semantics.Msg FN PN, Sub (r.lhs.inst τ) (.app f args) ∧
            ∀ g as, r.lhs.inst τ = .app g as → ∀ a ∈ as, Irreducible R a from this _ u hs rfl
      intro t u hs ht
      cases hs with
      | root hr θ =>
        refine ⟨_, hr, θ, by rw [ht]; exact .refl _, fun g as he a ha => ?_⟩
        rw [ht] at he
        simp only [Semantics.Term.app.injEq] at he
        obtain ⟨-, rfl⟩ := he
        exact hall a ha
      | arg f' pre post hab =>
        simp only [Semantics.Term.app.injEq] at ht
        obtain ⟨rfl, rfl⟩ := ht
        exact absurd hab (hall _ (by simp) _)
    · -- the redex is in an argument
      have hex : ∃ a ∈ args, ¬ Irreducible R a := by
        apply Classical.byContradiction
        intro hne
        exact hall (fun a ha => Classical.byContradiction (fun hna => hne ⟨a, ha, hna⟩))
      obtain ⟨a, ha, hna⟩ := hex
      obtain ⟨r, hr, τ, hsub, hinner⟩ := ih a ha hna
      exact ⟨r, hr, τ, .arg ha hsub, hinner⟩

/-- **The critical pairs join: a rewrite step at the root keeps the normal form.** -/
theorem nf_of_joinable (hst : RootStable R) (hj : ∀ r ∈ R, r.joinableK R = true) {r : Equation} (hr : r ∈ R)
    {θ : Nat → Semantics.Msg FN PN} (hθ : ∀ n, Irreducible R (θ n)) :
    nf R (r.lhs.inst θ) = nf R (r.rhs.inst θ) := by
  classical
  have hv := hst.vars
  obtain ⟨f, ps, hlr⟩ := hst.lhs r hr
  have hjr := hj r hr
  simp only [Equation.joinableK, hlr, Bool.and_eq_true, List.all_eq_true] at hjr
  obtain ⟨hinner, hroot⟩ := hjr
  -- the variables of the rule are below `k`
  have hlk : ∀ n ∈ (Semantics.Term.app f ps).vars, n < max (EquationTerm.boundKs ps) r.rhs.boundK := fun n hn =>
    Nat.lt_of_lt_of_le (EquationTerm.lt_boundK _ n hn) (Nat.le_max_left _ _)
  have hrk : ∀ n ∈ r.rhs.vars, n < max (EquationTerm.boundKs ps) r.rhs.boundK := fun n hn =>
    Nat.lt_of_lt_of_le (EquationTerm.lt_boundK _ n hn) (Nat.le_max_right _ _)
  have hxs : Semantics.Term.varsList ps = (Semantics.Term.app f ps).vars := rfl
  -- an irreducible term, for the variables that a rule does not bind
  have hirr0 : Irreducible R (nf R (bot : Semantics.Msg FN PN)) := hst.nf_irreducible _
  -- the values of the two rules' variables together
  have merged : ∀ (r3 : Equation) (τ : Nat → Semantics.Msg FN PN), (∀ n ∈ r3.lhs.vars, Irreducible R (τ n)) →
      ∃ θ' : Nat → Semantics.Msg FN PN, (∀ n, Irreducible R (θ' n)) ∧
        (∀ p : EquationTerm, (∀ n ∈ p.vars, n < max (EquationTerm.boundKs ps) r.rhs.boundK) → EquationTerm.inst θ' p = EquationTerm.inst θ p) ∧
        (r3.lhs.shiftK (max (EquationTerm.boundKs ps) r.rhs.boundK)).inst θ' = r3.lhs.inst τ ∧
        (r3 ∈ R → (r3.rhs.shiftK (max (EquationTerm.boundKs ps) r.rhs.boundK)).inst θ' = r3.rhs.inst τ) := by
    intro r3 τ hτ
    let τ' : Nat → Semantics.Msg FN PN := fun n => if n ∈ r3.lhs.vars then τ n else nf R bot
    refine ⟨mergeS _ θ τ', fun n => ?_, fun p hp => EquationTerm.inst_mergeS_left θ τ' hp, ?_, fun hr3 => ?_⟩
    · simp only [mergeS]
      split
      · exact hθ n
      · simp only [τ']
        split
        · exact hτ _ (by assumption)
        · exact hirr0
    · rw [EquationTerm.inst_mergeS_right]
      exact EquationTerm.inst_congr _ _ _ (fun n hn => by simp [τ', hn])
    · rw [EquationTerm.inst_mergeS_right]
      exact EquationTerm.inst_congr _ _ _ (fun n hn => by simp [τ', hv r3 hr3 n hn])
  by_cases hargs : ∀ p ∈ ps, Irreducible R (EquationTerm.inst θ p)
  · -- The arguments are irreducible: the first rule that matches at the root gives the normal form.
    have hargs' : ∀ a ∈ ps.map (fun p => EquationTerm.inst θ p), Irreducible R a := by
      intro a ha
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 ha
      exact hargs p hp
    have hnfargs : (ps.map (fun p => EquationTerm.inst θ p)).map (nf R) = ps.map (fun p => EquationTerm.inst θ p) := by
      rw [List.map_map]
      exact List.map_congr_left (fun p hp => nf_eq_of_irreducible (hargs p hp))
    have hstable := hst.root f _ hargs'
    rw [hlr, EquationTerm.inst_app, nf_app, hnfargs]
    unfold rootNf at hstable ⊢
    have hself : r.grewrite? f (ps.map (fun p => EquationTerm.inst θ p)) ≠ none := by
      obtain ⟨s', hs', _⟩ := gmatchs_complete θ ps [] (fun _ _ h => by simp at h)
      simp [Equation.grewrite?, hlr, hs']
    cases hfind : R.findSome? (fun r' => r'.grewrite? f (ps.map (fun p => EquationTerm.inst θ p))) with
    | none => exact absurd (List.findSome?_eq_none_iff.1 hfind r hr) hself
    | some t =>
      rw [hfind] at hstable
      simp only at hstable ⊢
      obtain ⟨r2, hr2, hrw⟩ := List.exists_of_findSome?_eq_some hfind
      obtain ⟨g, qs, s2, hl2, -, rfl, hi⟩ := Equation.grewrite?_some hrw
      have hτ : ∀ n ∈ r2.lhs.vars, Irreducible R (s2.fn n) := by
        intro n hn
        rw [hl2] at hn
        simp only [Semantics.Term.vars_app, List.mem_flatMap] at hn
        obtain ⟨q, hq, hnq⟩ := hn
        rw [hl2, EquationTerm.inst_app] at hi
        simp only [Semantics.Term.app.injEq] at hi
        have hmem : EquationTerm.inst s2.fn q ∈ ps.map (fun p => EquationTerm.inst θ p) := by rw [← hi.2]; exact List.mem_map_of_mem hq
        exact (hargs' _ hmem).sub (EquationTerm.sub_inst s2.fn q n hnq)
      obtain ⟨θ', hθ', hleft, hl2', hr2'⟩ := merged r2 s2.fn hτ
      have hcp := cpJoinK_spec hv (hroot r2 hr2) θ' hθ' (by
        show EquationTerm.inst θ' (.app f ps) = _
        rw [hleft _ hlk, hl2', hi, EquationTerm.inst_app])
      rw [hleft _ hrk, hr2' hr2, nf_eq_of_irreducible hstable] at hcp
      exact hcp.symm
  · -- An argument is reducible: it has an innermost redex, at a subterm that is not a variable.
    have hex : ∃ p ∈ ps, ¬ Irreducible R (EquationTerm.inst θ p) := by
      apply Classical.byContradiction
      intro hne
      exact hargs (fun p hp => Classical.byContradiction (fun hnp => hne ⟨p, hp, hnp⟩))
    obtain ⟨p, hp, hnp⟩ := hex
    obtain ⟨r3, hr3, τ, hsub, hin⟩ := exists_innermost_redex hst.lhs _ hnp
    rcases EquationTerm.sub_inst_cases θ p hsub with ⟨n, -, hsn⟩ | ⟨v, hvp, hve⟩
    · exact absurd (hθ n) (not_irreducible_of_redex hr3 hsn)
    · have hvmem : v ∈ EquationTerm.subtermsKs ps := by
        rw [EquationTerm.subtermsKs_eq, List.mem_flatMap]; exact ⟨p, hp, hvp⟩
      have hvk : ∀ n ∈ v.vars, n < max (EquationTerm.boundKs ps) r.rhs.boundK := fun n hn =>
        hlk n (by
          simp only [Semantics.Term.vars_app, List.mem_flatMap]
          exact ⟨p, hp, (EquationTerm.subtermsK_spec θ p v hvp).2 n hn⟩)
      have hτ : ∀ n ∈ r3.lhs.vars, Irreducible R (τ n) := by
        intro n hn
        obtain ⟨g3, qs3, hl3⟩ := hst.lhs r3 hr3
        rw [hl3] at hn
        simp only [Semantics.Term.vars_app, List.mem_flatMap] at hn
        obtain ⟨q, hq, hnq⟩ := hn
        have := hin g3 (qs3.map (fun q => EquationTerm.inst τ q)) (by rw [hl3, EquationTerm.inst_app]) (EquationTerm.inst τ q)
          (List.mem_map_of_mem hq)
        exact this.sub (EquationTerm.sub_inst τ q n hnq)
      obtain ⟨θ', hθ', hleft, hl3', -⟩ := merged r3 τ hτ
      have hcp := cpJoinK_spec hv (hinner v hvmem r3 hr3) θ' hθ' (by
        show v.inst θ' = _
        rw [hleft _ hvk, hl3', hve])
      rw [hleft _ hlk, hleft _ hrk] at hcp
      rw [hlr]
      exact hcp

/-- **Confluence from joinable critical pairs**, if root rewriting gives normal forms. -/
theorem confluent_of_joinable (hst : RootStable R) (hj : ∀ r ∈ R, r.joinableK R = true) :
    Confluent FN PN R := by
  apply confluent_of_nf_step
  intro a b h
  apply nf_step _ h
  intro r hr θ
  rw [nf_inst_nf hst θ r.lhs, nf_inst_nf hst θ r.rhs]
  exact nf_of_joinable hst hj hr (fun n => hst.nf_irreducible (θ n))

end Join

/-! ## Confluence -/

/-- **Confluence, checked by evaluation**, also for equations that are not subterm-convergent
    and for equations whose left-hand sides overlap. -/
theorem confluent_of_checkC {FN PN : Type} [DecidableEq FN] [DecidableEq PN] {R : List Equation}
    (h : equationsCheckC R = true) : Confluent FN PN R := by
  simp only [equationsCheckC, Bool.and_eq_true] at h
  have hst : RootStable R := by
    refine rootStable_of_sc_or_check ?_
    have hK : Equation.subtermConvergent R = Equation.subtermConvergentK R :=
      funext (Equation.subtermConvergent_eq_K R)
    rw [hK]
    exact h.1
  rcases Bool.or_eq_true_iff.1 h.2 with h2 | h2
  · exact confluent_of_overlapFree hst (by simpa using h2)
  · exact confluent_of_joinable hst (by simpa using h2)

end Tamarin
