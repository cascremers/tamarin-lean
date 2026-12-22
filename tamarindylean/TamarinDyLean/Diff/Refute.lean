/-
  Refuting observational equivalence of a bi-system (diff mode, decision D103).

  An attack on observational equivalence is a visible trace of one side that the other side
  cannot show (`DY.Equiv.ObsEquiv.not_of_wtrace`). On lists of entries:
  * `WTraceE`: a run of one side as `StepE` steps; its visible labels are the labels of its
    steps other than rule steps (`wtrace_of_wtraceE` makes it a visible trace of the side);
  * `not_obs_of_test`: the run's last visible step is an equality test, and an invariant of
    the other side (on its visible labels so far and its entries) rules out that the test
    succeeds after the same visible labels;
  * `ObservationalEquivalence.symm`: the attack may be on either side.
-/
import TamarinDyLean.Diff.Entries
import DyLeanEquiv.Traces

set_option linter.unusedSectionVars false

namespace DY.Equiv

variable {S₁ S₂ L : Type}

/-- Observational equivalence is symmetric. -/
theorem ObsEquiv.symm {A : LTS S₁ L} {B : LTS S₂ L} (h : ObsEquiv A B) : ObsEquiv B A := by
  obtain ⟨R, hinit, hAB, hBA⟩ := h
  exact ⟨fun b a => R a b, hinit, hBA, hAB⟩

/-- A silent step extends a visible trace. -/
theorem LTS.WTrace.silent {S : Type} {A : LTS S L} {w : List L} {s s' : S} (h : A.WTrace w s)
    (hs : A.step s none s') : A.WTrace w s' := by
  cases h with
  | nil h0 => exact .nil (h0.trans (.step hs (.refl _)))
  | snoc hw hstep hsil => exact .snoc hw hstep (hsil.trans (.step hs (.refl _)))

/-- A visible step extends a visible trace. -/
theorem LTS.WTrace.visible {S : Type} {A : LTS S L} {w : List L} {s s' : S} {o : L} (h : A.WTrace w s)
    (hs : A.step s (some o) s') : A.WTrace (w ++ [o]) s' :=
  .snoc h hs (.refl _)

end DY.Equiv

namespace Tamarin.Diff

open Tamarin.Semantics

open DY DY.Equiv

section Refute

variable [Bytes.Def] [Bytes.Has AppF]
variable [Bytes.Has Literal.BytesPart.Functor] [Bytes.Has Random.BytesPart.Functor]
variable {F A : Type} [DecidableEq F]
variable [ExecTrace.Def]
variable [ExecTrace.Has Network.TracePart.Exec] [ExecTrace.Has Random.TracePart.Exec]
variable [ExecTrace.Has (PersistentGlobalState.State.TracePart.Exec (LFact F))]
variable [ExecTrace.Has (ProtocolEvent.TracePart.Exec (RuleInstance A))]
variable [Trace.BaseAttackerKnows.Def] [Bytes.AttackerKnows.Def]

/-- Observational equivalence is symmetric. -/
theorem ObservationalEquivalence.symm {sig : Signature} {left right : List (Rule F A)}
    {restrL restrR : ExecTrace → Prop} (h : ObservationalEquivalence sig left restrL right restrR) :
    ObservationalEquivalence sig right restrR left restrL :=
  ObsEquiv.symm h

/-- The environment's view of a side: its steps, rule steps hidden. -/
abbrev view (sig : Signature) (rules : List (Rule F A)) (restr : ExecTrace → Prop) :
    LTS State Label :=
  (lts sig rules restr).hide Label.visible

variable (sig : Signature) (rules : List (Rule F A)) (restr : ExecTrace → Prop) in
/-- A run of one side on lists of entries and views, with the labels the environment sees. -/
inductive WTraceE : List Label → List (Entry F A) → List Seen → Prop
  | nil : WTraceE [] [] []
  | rule {w : List Label} {es es' : List (Entry F A)} {vs : List Seen} {i : Nat} {hs : List Nat} :
      WTraceE w es vs → StepE sig rules restr es vs (.rule i hs) es' vs → WTraceE w es' vs
  | fresh {w : List Label} {es es' : List (Entry F A)} {vs vs' : List Seen} {s : Nat} :
      WTraceE w es vs → StepE sig rules restr es vs (.fresh s) es' vs' → WTraceE (w ++ [.fresh s]) es' vs'
  | send {w : List Label} {es es' : List (Entry F A)} {vs : List Seen} {ρ : Recipe} :
      WTraceE w es vs → StepE sig rules restr es vs (.send ρ) es' vs → WTraceE (w ++ [.send ρ]) es' vs
  | test {w : List Label} {es : List (Entry F A)} {vs : List Seen} {ρ₁ ρ₂ : Recipe} :
      WTraceE w es vs → StepE sig rules restr es vs (.test ρ₁ ρ₂) es vs → WTraceE (w ++ [.test ρ₁ ρ₂]) es vs
  | recv {w : List Label} {es : List (Entry F A)} {vs vs' : List Seen} :
      WTraceE w es vs → StepE sig rules restr es vs .recv es vs' → WTraceE (w ++ [.recv]) es vs'
  | elem {w : List Label} {es : List (Entry F A)} {vs vs' : List Seen} {ρ : Recipe} :
      WTraceE w es vs → StepE sig rules restr es vs (.elem ρ) es vs' → WTraceE (w ++ [.elem ρ]) es vs'

variable (hd : TraceDisjoint F A)

/-- A step of `Diff.Step` with the same label. -/
theorem lts_step {sig : Signature} {rules : List (Rule F A)} {restr : ExecTrace → Prop} {s s' : State}
    {l : Label} (h : Step sig rules restr s l s') : (lts sig rules restr).step s (some l) s' :=
  ⟨l, rfl, h⟩

include hd in
/-- A run on entries is a visible trace of the side. -/
theorem wtrace_of_wtraceE {sig : Signature} {rules : List (Rule F A)} {restr : ExecTrace → Prop}
    {w : List Label} {es : List (Entry F A)} {vs : List Seen} (h : WTraceE sig rules restr w es vs) :
    (view sig rules restr).WTrace w (build es, vs) := by
  induction h with
  | nil => exact .nil (.refl _)
  | rule _ hs ih => exact ih.silent ⟨_, lts_step (step_of_stepE hd hs), rfl⟩
  | fresh _ hs ih => exact ih.visible ⟨_, lts_step (step_of_stepE hd hs), rfl⟩
  | send _ hs ih => exact ih.visible ⟨_, lts_step (step_of_stepE hd hs), rfl⟩
  | test _ hs ih => exact ih.visible ⟨_, lts_step (step_of_stepE hd hs), rfl⟩
  | recv _ hs ih => exact ih.visible ⟨_, lts_step (step_of_stepE hd hs), rfl⟩
  | elem _ hs ih => exact ih.visible ⟨_, lts_step (step_of_stepE hd hs), rfl⟩

/-- The label of a step that the environment sees as `o`. -/
theorem visible_eq {l o : Label} (h : Label.visible l = some o) : l = o := by
  cases l <;> simp [Label.visible] at h <;> exact h

/-- A step that the environment does not see is a rule step. -/
theorem visible_none {l : Label} (h : Label.visible l = none) : ∃ i hs, l = .rule i hs := by
  cases l <;> simp [Label.visible] at h
  exact ⟨_, _, rfl⟩

include hd in
/-- `step_build` for a state given as a pair. -/
theorem step_build' {sig : Signature} {rules : List (Rule F A)} {restr : ExecTrace → Prop}
    {es : List (Entry F A)} {vs : List Seen} {l : Label} {s' : State}
    (h : Step sig rules restr (build es, vs) l s') :
    ∃ es', StepE sig rules restr es vs l es' s'.2 ∧ s'.1 = build es' := by
  obtain ⟨tr', vs'⟩ := s'
  exact step_build hd h

/-- A rule step keeps the view. -/
theorem StepE.rule_vs {sig : Signature} {rules : List (Rule F A)} {restr : ExecTrace → Prop}
    {es es' : List (Entry F A)} {vs vs' : List Seen} {i : Nat} {hs : List Nat}
    (h : StepE sig rules restr es vs (.rule i hs) es' vs') : vs' = vs := by
  cases h; rfl

include hd in
/-- An invariant of a side's runs, on its visible labels so far, its entries and its view, holds
    on every visible trace (whose states are built from entries). -/
theorem wtrace_inv {sig : Signature} {rules : List (Rule F A)} {restr : ExecTrace → Prop}
    (Inv : List Label → List (Entry F A) → List Seen → Prop) (h0 : Inv [] [] [])
    (hsil : ∀ w es vs i hs es', Inv w es vs → StepE sig rules restr es vs (.rule i hs) es' vs → Inv w es' vs)
    (hvis : ∀ w es vs l o es' vs', Inv w es vs → StepE sig rules restr es vs l es' vs' →
      Label.visible l = some o → Inv (w ++ [o]) es' vs')
    {w : List Label} {t : State} (h : (view sig rules restr).WTrace w t) :
    ∃ es, t.1 = build es ∧ Inv w es t.2 := by
  -- Silent steps keep the invariant.
  have hsilent : ∀ {w : List Label} {es : List (Entry F A)} {vs : List Seen} {t' : State}, Inv w es vs →
      (view sig rules restr).Silent (build es, vs) t' → ∃ es', t'.1 = build es' ∧ Inv w es' t'.2 := by
    intro w es vs t' hI hs
    generalize e : ((build es, vs) : State) = t₀ at hs
    induction hs generalizing es vs with
    | refl => subst e; exact ⟨es, rfl, hI⟩
    | step hstep _ ih =>
      obtain ⟨l, ⟨l', hl', hst⟩, hv⟩ := hstep
      cases hl'
      subst e
      obtain ⟨i, hs', rfl⟩ := visible_none hv
      obtain ⟨es₁, hE, he₁⟩ := step_build' hd hst
      have hv₁ := hE.rule_vs
      exact ih (hsil w es vs i hs' es₁ hI (hv₁ ▸ hE)) (Prod.ext he₁.symm hv₁.symm)
  induction h with
  | nil hs => exact hsilent h0 hs
  | @snoc w s₀ s₁ s₂ o _ hstep hs ih =>
    obtain ⟨es, he, hI⟩ := ih
    obtain ⟨l, ⟨l', hl', hst⟩, hv⟩ := hstep
    cases hl'
    have e₀ : s₀ = (build es, s₀.2) := Prod.ext he rfl
    rw [e₀] at hst
    obtain ⟨es₁, hE, he₁⟩ := step_build' hd hst
    have e₁ : s₁ = (build es₁, s₁.2) := Prod.ext he₁ rfl
    rw [e₁] at hs
    exact hsilent (hvis _ es _ _ _ es₁ _ hI hE hv) hs

include hd in
/-- **Refuting observational equivalence with an equality test.** The left side shows the
    visible labels `w`, then a test `ρ₁ = ρ₂` that succeeds. On the right, an invariant of
    the runs (on their visible labels so far, their entries and their views) says that after
    `w` the test fails. -/
theorem not_obs_of_test {sig : Signature} {left right : List (Rule F A)}
    {restrL restrR : ExecTrace → Prop} {w : List Label} {ρ₁ ρ₂ : Recipe} {es : List (Entry F A)}
    {vs : List Seen}
    (hL : WTraceE sig left restrL (w ++ [.test ρ₁ ρ₂]) es vs)
    (Inv : List Label → List (Entry F A) → List Seen → Prop) (h0 : Inv [] [] [])
    (hsil : ∀ w es vs i hs es', Inv w es vs → StepE sig right restrR es vs (.rule i hs) es' vs → Inv w es' vs)
    (hvis : ∀ w es vs l o es' vs', Inv w es vs → StepE sig right restrR es vs l es' vs' →
      Label.visible l = some o → Inv (w ++ [o]) es' vs')
    (hfail : ∀ es vs, Inv w es vs → (ρ₁.eval sig (viewE es vs)).isSome = true →
      ρ₁.eval sig (viewE es vs) ≠ ρ₂.eval sig (viewE es vs)) :
    ¬ ObservationalEquivalence sig left restrL right restrR := by
  refine ObsEquiv.not_of_wtrace (wtrace_of_wtraceE hd hL) ?_
  intro t ht
  generalize e : w ++ [Label.test ρ₁ ρ₂] = w' at ht
  cases ht with
  | nil _ => simp at e
  | snoc hw hstep _ =>
    obtain ⟨e1, e2⟩ := List.append_inj' e rfl
    simp only [List.cons.injEq, and_true] at e2
    subst e1 e2
    obtain ⟨es₀, he, hI⟩ := wtrace_inv hd Inv h0 hsil hvis hw
    obtain ⟨l, ⟨l', hl', hst⟩, hv⟩ := hstep
    cases hl'
    have := visible_eq hv
    subst this
    rename_i s₀ _ _
    have e₀ : s₀ = (build es₀, s₀.2) := Prod.ext he rfl
    rw [e₀] at hst
    obtain ⟨es₁, hE, -⟩ := step_build' hd hst
    generalize s₀.2 = vs₀ at hE hI
    cases hE
    exact hfail es₀ _ hI (by assumption) (by assumption)

end Refute

end Tamarin.Diff
