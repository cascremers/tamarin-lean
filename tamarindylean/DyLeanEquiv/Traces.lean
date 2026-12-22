/-
  Visible traces, and how to refute observational equivalence (diff mode, design notes
  `docs/diff-mode.md`, decision D103).

  `LTS.WTrace A w s`: from its initial state, `A` reaches `s` by silent steps interleaved with
  visible steps labelled, in order, by `w`. The environment of BDS15 sees exactly this.

  * `ObsEquiv.wtrace`: observationally equivalent systems have the same visible traces (with
    related end states). Hence
  * `ObsEquiv.not_of_wtrace`: to refute observational equivalence, give a visible trace of one
    system that the other cannot show. This is how a Tamarin attack on observational
    equivalence becomes a Lean refutation: the attack's run on one side, and an invariant of
    the other side that rules the same visible labels out.

  Only `DyLeanEquiv.LTS` is imported, so that this file can move into DyLean unchanged (D93).
-/
import DyLeanEquiv.LTS

namespace DY.Equiv

variable {S S₁ S₂ L : Type}

/-- Silent steps compose. -/
theorem LTS.Silent.trans {A : LTS S L} {s s' s'' : S} (h : A.Silent s s') (h' : A.Silent s' s'') :
    A.Silent s s'' := by
  induction h with
  | refl => exact h'
  | step hs _ ih => exact .step hs (ih h')

/-- The visible traces of `A`: `A.WTrace w s` if `A` reaches `s` from its initial state by
    silent steps and visible steps labelled `w`, in order. -/
inductive LTS.WTrace (A : LTS S L) : List L → S → Prop
  | nil {s : S} : A.Silent A.init s → A.WTrace [] s
  | snoc {w : List L} {s s₁ s' : S} {o : L} :
      A.WTrace w s → A.step s (some o) s₁ → A.Silent s₁ s' → A.WTrace (w ++ [o]) s'

/-- A weak simulation matches silent steps by silent steps. -/
theorem LTS.WeakSim.silent {A : LTS S₁ L} {B : LTS S₂ L} {R : S₁ → S₂ → Prop}
    (h : A.WeakSim B R) {a a' : S₁} {b : S₂} (hab : R a b) (hs : A.Silent a a') :
    ∃ b', B.Silent b b' ∧ R a' b' := by
  induction hs generalizing b with
  | refl => exact ⟨b, .refl b, hab⟩
  | step hstep _ ih =>
    obtain ⟨b₁, hb₁, hR₁⟩ := (h _ b hab).2 _ hstep
    obtain ⟨b', hb', hR'⟩ := ih hR₁
    exact ⟨b', hb₁.trans hb', hR'⟩

/-- A weak simulation that relates the initial states matches visible traces. -/
theorem LTS.WeakSim.wtrace {A : LTS S₁ L} {B : LTS S₂ L} {R : S₁ → S₂ → Prop}
    (h : A.WeakSim B R) (hinit : R A.init B.init) {w : List L} {s : S₁} (hw : A.WTrace w s) :
    ∃ t, B.WTrace w t ∧ R s t := by
  induction hw with
  | nil hs =>
    obtain ⟨t, ht, hR⟩ := h.silent hinit hs
    exact ⟨t, .nil ht, hR⟩
  | snoc _ hstep hs ih =>
    obtain ⟨t, ht, hR⟩ := ih
    obtain ⟨t₁, ht₁, hR₁⟩ := (h _ t hR).1 _ _ hstep
    obtain ⟨t', ht', hR'⟩ := h.silent hR₁ hs
    exact ⟨t', .snoc ht ht₁ ht', hR'⟩

/-- **Observationally equivalent systems have the same visible traces.** -/
theorem ObsEquiv.wtrace {A : LTS S₁ L} {B : LTS S₂ L} (h : ObsEquiv A B) {w : List L} {s : S₁}
    (hw : A.WTrace w s) : ∃ t, B.WTrace w t := by
  obtain ⟨R, hinit, hAB, _⟩ := h
  obtain ⟨t, ht, _⟩ := hAB.wtrace hinit hw
  exact ⟨t, ht⟩

/-- **Refuting observational equivalence**: a visible trace of `A` that `B` cannot show. -/
theorem ObsEquiv.not_of_wtrace {A : LTS S₁ L} {B : LTS S₂ L} {w : List L} {s : S₁}
    (hA : A.WTrace w s) (hB : ∀ t, ¬ B.WTrace w t) : ¬ ObsEquiv A B := fun h =>
  let ⟨t, ht⟩ := h.wtrace hA
  hB t ht

/-- The end state of a visible trace is reachable. -/
theorem LTS.WTrace.reach {A : LTS S L} {w : List L} {s : S} (h : A.WTrace w s) : A.Reach s := by
  have hsil : ∀ {a b : S}, A.Reach a → A.Silent a b → A.Reach b := by
    intro a b ha hs
    induction hs with
    | refl => exact ha
    | step hstep _ ih => exact ih (.step ha hstep)
  induction h with
  | nil hs => exact hsil .init hs
  | snoc _ hstep hs ih => exact hsil (.step ih hstep) hs

end DY.Equiv
