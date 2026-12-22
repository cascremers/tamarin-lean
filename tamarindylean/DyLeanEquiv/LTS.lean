/-
  Labelled transition systems and two equivalences between them (diff mode, design notes
  `docs/diff-mode.md`, decisions D90 and D93). Nothing here depends on DyLean or Tamarin.

  * `ObsEquiv A B` is observational equivalence in the sense of Basin, Dreier and Sasse
    (CCS 2015, Definition 1): a relation containing the initial states in which a visible
    step (label `some o`) is matched by one step with the same label, and a silent step
    (label `none`) by any number of silent steps, in both directions.
  * `StrongEquiv A B` matches every step, silent or not, by one step with the same label (a
    strong bisimulation). When every step of a system carries a label, this is the lockstep
    notion (c) of the design notes.
  * `StrongEquiv.obsEquiv_hide`: hiding some labels (`LTS.hide`) turns the second into the
    first. This is the generic half of "prove (a) through (c)" (D90).
-/

namespace DY.Equiv

/-- A labelled transition system: an initial state and labelled steps. A step labelled
    `none` is silent (Tamarin: a protocol step, which the environment does not see). -/
structure LTS (S L : Type) where
  init : S
  step : S → Option L → S → Prop

variable {S S₁ S₂ L L' : Type}

/-- Zero or more silent steps. -/
inductive LTS.Silent (A : LTS S L) : S → S → Prop
  | refl (s : S) : A.Silent s s
  | step {s s' s'' : S} : A.step s none s' → A.Silent s' s'' → A.Silent s s''

/-- The states reachable from the initial state. -/
inductive LTS.Reach (A : LTS S L) : S → Prop
  | init : A.Reach A.init
  | step {s s' : S} {l : Option L} : A.Reach s → A.step s l s' → A.Reach s'

/-- One direction of BDS15's Definition 1 for the relation `R`: a visible step of `A` is
    matched by one step of `B` with the same label (items 1 and 3 of the definition), a silent
    step by zero or more silent steps (items 2 and 4). -/
def LTS.WeakSim (A : LTS S₁ L) (B : LTS S₂ L) (R : S₁ → S₂ → Prop) : Prop :=
  ∀ a b, R a b →
    (∀ o a', A.step a (some o) a' → ∃ b', B.step b (some o) b' ∧ R a' b') ∧
    (∀ a', A.step a none a' → ∃ b', B.Silent b b' ∧ R a' b')

/-- Observational equivalence (BDS15, Definition 1): some relation containing the initial
    states is a weak simulation in both directions. -/
def ObsEquiv (A : LTS S₁ L) (B : LTS S₂ L) : Prop :=
  ∃ R : S₁ → S₂ → Prop, R A.init B.init ∧ A.WeakSim B R ∧ B.WeakSim A (fun b a => R a b)

/-- One direction of a strong bisimulation: every step of `A`, silent or not, is matched by
    one step of `B` with the same label. -/
def LTS.StrongSim (A : LTS S₁ L) (B : LTS S₂ L) (R : S₁ → S₂ → Prop) : Prop :=
  ∀ a b, R a b → ∀ l a', A.step a l a' → ∃ b', B.step b l b' ∧ R a' b'

/-- Strong bisimilarity of the initial states. -/
def StrongEquiv (A : LTS S₁ L) (B : LTS S₂ L) : Prop :=
  ∃ R : S₁ → S₂ → Prop, R A.init B.init ∧ A.StrongSim B R ∧ B.StrongSim A (fun b a => R a b)

/-- The same system, observed through `vis`: a step labelled `some l` becomes a step labelled
    `vis l` (`none`: now silent). Steps labelled `none` are dropped, so `A` should label all
    of its steps. -/
def LTS.hide (A : LTS S L) (vis : L → Option L') : LTS S L' where
  init := A.init
  step s l' s' := ∃ l, A.step s (some l) s' ∧ vis l = l'

/-- A strong simulation is a weak simulation of the systems observed through `vis`: a step
    that becomes silent is matched by the one silent step that the strong simulation gives. -/
theorem LTS.StrongSim.weakSim_hide {A : LTS S₁ L} {B : LTS S₂ L} {R : S₁ → S₂ → Prop}
    (h : A.StrongSim B R) (vis : L → Option L') : (A.hide vis).WeakSim (B.hide vis) R := by
  intro a b hab
  constructor
  · rintro o a' ⟨l, hstep, hvis⟩
    obtain ⟨b', hb, hR⟩ := h a b hab (some l) a' hstep
    exact ⟨b', ⟨l, hb, hvis⟩, hR⟩
  · rintro a' ⟨l, hstep, hvis⟩
    obtain ⟨b', hb, hR⟩ := h a b hab (some l) a' hstep
    exact ⟨b', .step ⟨l, hb, hvis⟩ (.refl b'), hR⟩

/-- Proving (a) through (c), generically: lockstep equivalence implies observational
    equivalence for every choice of what the environment sees. -/
theorem StrongEquiv.obsEquiv_hide {A : LTS S₁ L} {B : LTS S₂ L} (h : StrongEquiv A B)
    (vis : L → Option L') : ObsEquiv (A.hide vis) (B.hide vis) := by
  obtain ⟨R, hinit, hAB, hBA⟩ := h
  exact ⟨R, hinit, hAB.weakSim_hide vis, hBA.weakSim_hide vis⟩

end DY.Equiv
