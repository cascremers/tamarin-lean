/-
  Confluence of a theory's equations, checked in Lean (improvements item 7, decision D247).

  `Confluent FN PN R` (`Normalise.lean`) is a hypothesis of the normaliser theorem
  (`eqE_iff_nf`) and of `semantics_iff_dsl`. The converter checks it in Python by critical pairs
  (`spthy2lean/confluence.py`, D27). This file gives a check that the kernel evaluates
  (`decide`), and proves that it implies `Confluent`:

    `confluent_of_check : equationsCheck R = true → Confluent FN PN R`

  The check (`Equation.overlapFree`), for each equation `l = r` with `l = f(p₁, …, pₙ)`:
  * below the root, `l` has only function symbols that head no left-hand side (the
    equations' left-hand sides do not overlap below the root);
  * for every equation `l' = r'`, either `l'` clashes with `l` (two different function symbols at
    the same position), so that no term is an instance of both; or one of the two equations
    subsumes the other (`Equation.subsumes`): its left-hand side is an instance `l'τ` of the other's,
    and its right-hand side is the same instance `r'τ`. A copy of an equation subsumes it.

  In terms of critical pairs: the check allows only overlaps at the root, between equations of
  which one subsumes the other, whose critical pairs have equal sides (joinable in zero steps).
  Every theory of the semantics fragment passes it: their only overlaps are the duplicated equations of
  pairs, `fst(pair(x, y)) = x` and `snd(pair(x, y)) = y`, that Tamarin's SAPIC translation adds a
  second time. So does `soundness-sapic-destructor-patterns`, a theory with destructors (D230):
  `overlap(c(x), y) = x` subsumes `overlap(c(x), 'guard') = x`.

  No termination argument is needed. The normaliser `nf` is defined by structural recursion,
  so it always gives an answer, and `nf t` is reachable from `t` and irreducible if root
  rewriting gives normal forms (`nf_steps`, `RootStable.nf_irreducible`), as it does for
  subterm-convergent equations. Confluence follows if one
  rewrite step never changes the normal form (`confluent_of_nf_step`): two terms reachable
  from `a` then both rewrite to `nf a`. A step inside an argument keeps the normal form
  because `nf` normalises the arguments first; a step at the root keeps it by the check
  (`nf_root`).
-/
import TamarinShared.Common

set_option linter.unusedSectionVars false

namespace Tamarin

open Semantics

/-! ## Check definitions live in `Tamarin.Equations.Checks` -/

section Equal

variable {FN PN : Type} [DecidableEq FN] [DecidableEq PN]

theorem Semantics.EquationTerm.occursInKs_eq (q : EquationTerm) : ∀ ps : List EquationTerm, EquationTerm.occursInKs q ps = ps.any (EquationTerm.occursInK q)
  | [] => rfl
  | p :: ps => by simp [EquationTerm.occursInKs, EquationTerm.occursInKs_eq q ps]

theorem Semantics.EquationTerm.occursIn_eq_occursInK (q : EquationTerm) : ∀ p : EquationTerm, q.occursIn p = q.occursInK p := by
  intro p
  induction p using EquationTerm.ind with
  | hvar n => simp [EquationTerm.occursIn, EquationTerm.occursInK]
  | happ f ps ih =>
    simp only [EquationTerm.occursIn, EquationTerm.occursInK, EquationTerm.occursInKs_eq]
    congr 1
    induction ps with
    | nil => rfl
    | cons p ps ihl =>
      simp only [List.any_cons, ih p (by simp), ihl (fun p hp => ih p (by simp [hp]))]

theorem Semantics.Term.noRedexKs_eq (R : List Equation) :
    ∀ as : List (Semantics.Msg FN PN), Semantics.Term.noRedexKs R as = as.all (Semantics.Term.noRedexK R)
  | [] => rfl
  | a :: as => by simp [Semantics.Term.noRedexKs, Semantics.Term.noRedexKs_eq R as]

theorem Semantics.Term.noRedex_eq_noRedexK (R : List Equation) :
    ∀ t : Semantics.Msg FN PN, t.noRedex R = t.noRedexK R := by
  intro t
  induction t using Semantics.Msg.ind with
  | hpub s => simp [Semantics.Term.noRedex, Semantics.Term.noRedexK]
  | hfresh n => simp [Semantics.Term.noRedex, Semantics.Term.noRedexK]
  | happ f args ih =>
    simp only [Semantics.Term.noRedex, Semantics.Term.noRedexK, Semantics.Term.noRedexKs_eq]
    congr 1
    induction args with
    | nil => rfl
    | cons a as ihl =>
      simp only [List.all_cons, ih a (by simp), ihl (fun b hb => ih b (by simp [hb]))]

theorem Semantics.Equation.subtermConvergent_eq_K (R : List Equation) (r : Equation) :
    r.subtermConvergent R = r.subtermConvergentK R := by
  obtain ⟨lhs, rhs⟩ := r
  unfold Equation.subtermConvergent Equation.subtermConvergentK
  cases lhs using EquationTerm.cases <;> cases rhs using EquationTerm.cases <;>
    simp [Semantics.Term.noRedex_eq_noRedexK, EquationTerm.occursIn_eq_occursInK]

end Equal

/-! ## Patterns -/

section Patterns

variable {FN PN : Type} [DecidableEq FN] [DecidableEq PN]

theorem Semantics.EquationTerm.ctorOnlys_eq (D : List String) : ∀ ps : List EquationTerm, EquationTerm.ctorOnlys D ps = ps.all (EquationTerm.ctorOnly D)
  | [] => rfl
  | p :: ps => by simp [EquationTerm.ctorOnlys, EquationTerm.ctorOnlys_eq D ps]

/-- Two instances of a pattern that are equal agree on the pattern's variables. -/
theorem Semantics.EquationTerm.inst_eq_vars {θ₁ θ₂ : Nat → Semantics.Msg FN PN} :
    ∀ (p : EquationTerm), p.inst θ₁ = p.inst θ₂ → ∀ n ∈ p.vars, θ₁ n = θ₂ n := by
  intro p
  induction p using EquationTerm.ind with
  | hvar m => intro h n hn; simp [Semantics.Term.vars_var] at hn; subst hn; simpa [EquationTerm.inst_var, EquationTerm.inst_app] using h
  | happ f ps ih =>
    intro h n hn
    rw [EquationTerm.inst_app, EquationTerm.inst_app] at h
    simp only [Semantics.Term.app.injEq, true_and, List.map_inj_left] at h
    simp only [Semantics.Term.vars_app, List.mem_flatMap] at hn
    obtain ⟨p, hp, hnp⟩ := hn
    exact ih p hp (h p hp) n hnp

mutual
/-- Clashing patterns have no common instance. -/
theorem Semantics.EquationTerm.clash_inst : ∀ (p q : EquationTerm), p.clash q = true →
    ∀ (θ₁ θ₂ : Nat → Semantics.Msg FN PN), p.inst θ₁ ≠ q.inst θ₂
  | .app f ps, .app g qs, h, θ₁, θ₂ => by
    rw [EquationTerm.inst_app, EquationTerm.inst_app]
    simp only [EquationTerm.clash, Bool.or_eq_true, bne_iff_ne, ne_eq] at h
    intro he
    simp only [Semantics.Term.app.injEq] at he
    rcases h with h | h
    · exact h he.1
    · exact EquationTerm.clashs_inst ps qs h θ₁ θ₂ he.2
  | .var _, _, h, _, _ => by simp [EquationTerm.clash] at h
  | .app _ _, .var _, h, _, _ => by simp [EquationTerm.clash] at h
theorem Semantics.EquationTerm.clashs_inst : ∀ (ps qs : List EquationTerm), EquationTerm.clashs ps qs = true →
    ∀ (θ₁ θ₂ : Nat → Semantics.Msg FN PN), ps.map (fun p => p.inst θ₁) ≠ qs.map (fun q => q.inst θ₂)
  | p :: ps, q :: qs, h, θ₁, θ₂ => by
    simp only [EquationTerm.clashs, Bool.or_eq_true] at h
    intro he
    simp only [List.map_cons, List.cons.injEq] at he
    rcases h with h | h
    · exact EquationTerm.clash_inst p q h θ₁ θ₂ he.1
    · exact EquationTerm.clashs_inst ps qs h θ₁ θ₂ he.2
  | [], [], h, _, _ => by simp [EquationTerm.clashs] at h
  | [], _ :: _, _, _, _ => by simp
  | _ :: _, [], _, _, _ => by simp
end

end Patterns

/-! ## Frozen variables -/

section Frozen

variable {FN PN : Type} [DecidableEq FN] [DecidableEq PN]

/-- Replace the frozen variables (fresh atoms) of a message by values. -/
def Semantics.Term.thaw (θ : Nat → Semantics.Msg FN PN) : Semantics.Msg Nat Empty → Semantics.Msg FN PN
  | .fresh n => θ n
  | .pub e => nomatch e
  | .app f args => .app f (args.attach.map (fun ⟨a, _⟩ => a.thaw θ))

theorem Semantics.Term.thaw_app (θ : Nat → Semantics.Msg FN PN) (f : String) (args : List (Semantics.Msg Nat Empty)) :
    (Semantics.Term.app f args).thaw θ = .app f (args.map (Semantics.Term.thaw θ)) := by
  rw [Semantics.Term.thaw]
  congr 1
  conv => rhs; rw [← List.attach_map_subtype_val args]
  rw [List.map_map]
  rfl

/-- Thawing an instance: the values of the variables are thawed. -/
theorem Semantics.EquationTerm.thaw_inst (θ : Nat → Semantics.Msg FN PN) (σ : Nat → Semantics.Msg Nat Empty) :
    ∀ p : EquationTerm, (p.inst σ).thaw θ = p.inst (fun n => (σ n).thaw θ) := by
  intro p
  induction p using EquationTerm.ind with
  | hvar n => simp [EquationTerm.inst_var]
  | happ f ps ih =>
    rw [EquationTerm.inst_app, EquationTerm.inst_app, Semantics.Term.thaw_app, List.map_map]
    congr 1
    exact List.map_congr_left (fun p hp => ih p hp)

theorem Semantics.EquationTerm.thaw_frz (θ : Nat → Semantics.Msg FN PN) (p : EquationTerm) : (p.inst frz).thaw θ = p.inst θ := by
  rw [EquationTerm.thaw_inst]
  exact EquationTerm.inst_congr _ _ p (fun n _ => by simp [frz, Semantics.Term.thaw])

/-- What `subsumes` gives. -/
theorem Semantics.Equation.subsumes_spec {r' r : Equation} (h : r'.subsumes r = true) :
    ∃ σ : Nat → Semantics.Msg Nat Empty, r'.lhs.inst σ = r.lhs.inst frz ∧ r'.rhs.inst σ = r.rhs.inst frz := by
  unfold Equation.subsumes at h
  split at h
  · next g ps' f ps hl' hl =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨rfl, h⟩ := h
    split at h
    · next s hs =>
      simp only [decide_eq_true_eq] at h
      have hs' : gmatchs ps' (ps.map (fun p => EquationTerm.inst frz p)) [] = some s := hs
      obtain ⟨_, hi⟩ := gmatchs_sound ps' _ [] s hs'
      refine ⟨s.fn, ?_, h⟩
      rw [hl', hl, EquationTerm.inst_app, EquationTerm.inst_app, hi s (.refl _)]
    · cases h
  · cases h

end Frozen

/-! ## Rewriting -/

section Rewriting

variable {FN PN : Type} [DecidableEq FN] [DecidableEq PN] {R : List Equation}

/-- An irreducible term is its own normal form. -/
theorem nf_eq_of_irreducible {t : Semantics.Msg FN PN} (h : Irreducible R t) : nf R t = t :=
  (nf_steps R t).eq_of_irreducible h

theorem nf_nf (hst : RootStable R) (t : Semantics.Msg FN PN) :
    nf R (nf R t) = nf R t :=
  nf_eq_of_irreducible (hst.nf_irreducible t)

/-- Normalising a pattern's instance first normalises the values of its variables. -/
theorem nf_inst_nf (hst : RootStable R) (θ : Nat → Semantics.Msg FN PN) :
    ∀ p : EquationTerm, nf R (p.inst θ) = nf R (p.inst (fun n => nf R (θ n))) := by
  intro p
  induction p using EquationTerm.ind with
  | hvar n => simp [EquationTerm.inst_var, nf_nf hst]
  | happ f ps ih =>
    rw [EquationTerm.inst_app, EquationTerm.inst_app, nf_app, nf_app, List.map_map, List.map_map]
    congr 1
    exact List.map_congr_left (fun p hp => ih p hp)

/-- If no rewrite step changes the normal form, the rules are confluent: two terms reachable
    from `a` both rewrite to `nf a`. -/
theorem confluent_of_nf_step (hstep : ∀ a b : Semantics.Msg FN PN, Step R a b → nf R a = nf R b) :
    Confluent FN PN R := by
  have hs : ∀ {a b : Semantics.Msg FN PN}, Steps R a b → nf R a = nf R b := by
    intro a b h
    induction h with
    | refl => rfl
    | tail _ h ih => exact ih.trans (hstep _ _ h)
  intro a b c hb hc
  refine ⟨nf R a, ?_, ?_⟩
  · rw [hs hb]; exact nf_steps R b
  · rw [hs hc]; exact nf_steps R c

/-- A step keeps the normal form if a step at the root does: `nf` normalises the arguments
    first, so a step inside an argument keeps it. -/
theorem nf_step (hroot : ∀ r ∈ R, ∀ θ : Nat → Semantics.Msg FN PN, nf R (r.lhs.inst θ) = nf R (r.rhs.inst θ))
    {a b : Semantics.Msg FN PN} (h : Step R a b) : nf R a = nf R b := by
  induction h with
  | root hr θ => exact hroot _ hr θ
  | arg f pre post _ ih => simp only [nf_app, List.map_append, List.map_cons, ih]

/-- A rule whose root symbol is not `g` does not rewrite at the root of `g(args)`. -/
theorem grewrite?_none_of_not_head {r : Equation} (hr : r ∈ R) {g : String} (hg : (Equation.heads R).contains g = false)
    (args : List (Semantics.Msg FN PN)) : r.grewrite? g args = none := by
  unfold Equation.grewrite?
  split
  · next g' ps hl =>
    have : g' ∈ Equation.heads R := List.mem_filterMap.2 ⟨r, hr, by simp [Equation.head?, hl]⟩
    have hne : g' ≠ g := by
      intro e; subst e
      simp only [List.contains_eq_any_beq, List.any_eq_false, beq_iff_eq] at hg
      exact hg _ this rfl
    simp [hne]
  · rfl

/-- An instance of a pattern without root symbols of left-hand sides, by irreducible values,
    is irreducible. -/
theorem irreducible_inst_ctorOnly (hl : ∀ r ∈ R, ∃ g ps, r.lhs = .app g ps) {θ : Nat → Semantics.Msg FN PN}
    (hθ : ∀ n, Irreducible R (θ n)) :
    ∀ p : EquationTerm, p.ctorOnly (Equation.heads R) = true → Irreducible R (p.inst θ) := by
  intro p
  induction p using EquationTerm.ind with
  | hvar n => intro _; simpa [EquationTerm.inst_var, EquationTerm.inst_app] using hθ n
  | happ g ps ih =>
    intro h
    simp only [EquationTerm.ctorOnly, Bool.and_eq_true, Bool.not_eq_true', EquationTerm.ctorOnlys_eq, List.all_eq_true] at h
    rw [EquationTerm.inst_app]
    refine irreducible_app hl (fun r hr => grewrite?_none_of_not_head hr h.1 _) ?_
    intro a ha
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 ha
    exact ih p hp (h.2 p hp)

/-- **The root case.** For a rule of `R` that passes the check, and irreducible values of the
    variables, the normal form of the left-hand side's instance is the right-hand side's
    instance, which is irreducible. -/
theorem nf_root (hst : RootStable R) (hof : ∀ r ∈ R, r.overlapFree R = true)
    {r : Equation} (hr : r ∈ R) {θ : Nat → Semantics.Msg FN PN} (hθ : ∀ n, Irreducible R (θ n)) :
    nf R (r.lhs.inst θ) = r.rhs.inst θ ∧ Irreducible R (r.rhs.inst θ) := by
  have hl := hst.lhs
  have hofr := hof r hr
  obtain ⟨f, ps, hlr⟩ := hl r hr
  simp only [Equation.overlapFree, hlr, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true] at hofr
  obtain ⟨hctor, hothers⟩ := hofr
  -- The arguments are irreducible.
  have hargs : ∀ p ∈ ps, Irreducible R (EquationTerm.inst θ p) := fun p hp => irreducible_inst_ctorOnly hl hθ p (hctor p hp)
  have hargs' : ∀ a ∈ ps.map (fun p => EquationTerm.inst θ p), Irreducible R a := by
    intro a ha
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 ha
    exact hargs p hp
  have hnfargs : (ps.map (fun p => EquationTerm.inst θ p)).map (nf R) = ps.map (fun p => EquationTerm.inst θ p) := by
    rw [List.map_map]
    exact List.map_congr_left (fun p hp => nf_eq_of_irreducible (hargs p hp))
  have hrvars : ∀ n ∈ r.rhs.vars, n ∈ r.lhs.vars := hst.vars r hr
  -- Root rewriting gives the right-hand side's instance, and its result is irreducible.
  have hroot : rootNf R f (ps.map (fun p => EquationTerm.inst θ p)) = r.rhs.inst θ := by
    unfold rootNf
    -- `r` itself rewrites at the root, so the first rule that does gives the result.
    have hself : r.grewrite? f (ps.map (fun p => EquationTerm.inst θ p)) ≠ none := by
      obtain ⟨s', hs', _⟩ := gmatchs_complete θ ps [] (fun _ _ h => by simp at h)
      simp [Equation.grewrite?, hlr, hs']
    cases hfind : R.findSome? (fun r' => r'.grewrite? f (ps.map (fun p => EquationTerm.inst θ p))) with
    | none =>
      exact absurd (List.findSome?_eq_none_iff.1 hfind r hr) hself
    | some t =>
      obtain ⟨r', hr', hrw⟩ := List.exists_of_findSome?_eq_some hfind
      obtain ⟨g, qs, s, hlr'', hs, rfl, hi⟩ := Equation.grewrite?_some hrw
      have hinst : r'.lhs.inst s.fn = r.lhs.inst θ := by rw [hi, hlr, EquationTerm.inst_app]
      simp only
      rcases hothers r' hr' with (hcl | hsub) | hsub
      · rw [← hlr] at hcl
        exact absurd hinst (EquationTerm.clash_inst _ _ hcl s.fn θ)
      · -- `r'` subsumes `r`: its result is `r`'s.
        obtain ⟨σ, hl1, hr1⟩ := Equation.subsumes_spec hsub
        have he : r'.lhs.inst (fun n => (σ n).thaw θ) = r'.lhs.inst s.fn := by
          rw [← EquationTerm.thaw_inst, hl1, EquationTerm.thaw_frz, hinst]
        have hag := EquationTerm.inst_eq_vars r'.lhs he
        rw [EquationTerm.inst_congr s.fn (fun n => (σ n).thaw θ) r'.rhs
          (fun n hn => (hag n (hst.vars r' hr' n hn)).symm), ← EquationTerm.thaw_inst, hr1, EquationTerm.thaw_frz]
      · -- `r` subsumes `r'`: the same, the other way.
        obtain ⟨σ, hl1, hr1⟩ := Equation.subsumes_spec hsub
        have he : r.lhs.inst (fun n => (σ n).thaw s.fn) = r.lhs.inst θ := by
          rw [← EquationTerm.thaw_inst, hl1, EquationTerm.thaw_frz, hinst]
        have hag := EquationTerm.inst_eq_vars r.lhs he
        rw [EquationTerm.inst_congr θ (fun n => (σ n).thaw s.fn) r.rhs (fun n hn => (hag n (hrvars n hn)).symm),
          ← EquationTerm.thaw_inst, hr1, EquationTerm.thaw_frz]
  refine ⟨?_, ?_⟩
  · rw [hlr, EquationTerm.inst_app, nf_app, hnfargs, hroot]
  · rw [← hroot]
    exact hst.root f _ hargs'

/-- **Confluence from the check**, if root rewriting gives normal forms. -/
theorem confluent_of_overlapFree (hst : RootStable R)
    (hof : ∀ r ∈ R, r.overlapFree R = true) : Confluent FN PN R := by
  apply confluent_of_nf_step
  intro a b h
  apply nf_step _ h
  intro r hr θ
  have hθ : ∀ n, Irreducible R (nf R (θ n)) := fun n => hst.nf_irreducible (θ n)
  obtain ⟨h1, h2⟩ := nf_root hst hof hr hθ
  rw [nf_inst_nf hst θ r.lhs, nf_inst_nf hst θ r.rhs, h1, nf_eq_of_irreducible h2]

/-- **Confluence, checked by evaluation** (`by decide`). -/
theorem confluent_of_check (h : equationsCheck R = true) : Confluent FN PN R := by
  simp only [equationsCheck, Bool.and_eq_true, List.all_eq_true, ← Equation.subtermConvergent_eq_K] at h
  exact confluent_of_overlapFree (rootStable_of_subtermConvergent h.1) h.2

end Rewriting

end Tamarin
