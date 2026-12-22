/-
  Equivalence of DyLean transition systems (diff mode, decisions D90 and D93).

  A DyLean `TransitionSystem` says which steps exist; it does not say what the environment
  (the attacker) sees of a step. `Observed` adds that: `obs` gives each input of a step a
  label. Its labelled transition system `Observed.lts` has the traces as states, the empty
  trace as initial state, and one step for each *successful* run of a step whose
  precondition holds and whose resulting trace is `good`. Steps that fail are not steps of
  the system (in Tamarin: a rule whose premises are not there does not fire).

  * `ObservationalEquivalence A B vis`: the environment sees a step's label `l` as `vis l`
    (`none`: it does not see the step). (Tamarin's diff mode uses `Observed` for the steps that
    change a side's trace; its statement (a) is on states that also hold the environment's view,
    `Tamarin.Diff.ObservationalEquivalence`, D291, D292.)
  * `LockstepEquivalence A B`: the environment sees every label; notion (c).
  * `LockstepEquivalence.observational`: (c) implies (a), for every `vis`.
  * `Observed.reachable_of_reach`: the traces of `Observed.lts` are reachable traces of the
    DyLean system, so the invariants proven with DyLean's methodology hold for them.

  Only DyLean is imported, so that this file can move into DyLean unchanged (D93).
-/
import DY
import DyLeanEquiv.LTS

namespace DY.Equiv

open DY

variable [ExecTrace.Def]

/-- A DyLean transition system together with what the environment sees of each step. -/
structure Observed (Label : Type) where
  ts : TransitionSystem
  /-- The label of a step, as a function of its input. -/
  obs : ts.Input → Label
  /-- The traces the system may reach; a step to a trace that is not `good` is not a step.
      Tamarin's linear facts use it (`Tamarin.Linear`); `True` for plain DyLean systems. -/
  good : ExecTrace → Prop := fun _ => True

variable {Label V : Type}

/-- `tr'` results from `tr` by a successful step with label `l`. -/
def Observed.Step (sys : Observed Label) (tr : ExecTrace) (l : Label) (tr' : ExecTrace) : Prop :=
  ∃ inp : sys.ts.Input, sys.obs inp = l ∧ sys.ts.PreCond inp tr ∧
    ((sys.ts.step inp).snd.run tr).1.isSome ∧ ((sys.ts.step inp).snd.run tr).2.val = tr' ∧
    sys.good tr'

/-- The labelled transition system of `sys`, with every step labelled. -/
def Observed.lts (sys : Observed Label) : LTS ExecTrace Label where
  init := Trace.empty
  step tr l tr' := ∃ l', l = some l' ∧ sys.Step tr l' tr'

/-- Statement (a): observational equivalence (BDS15, Definition 1) of two observed DyLean
    systems, where the environment sees a step with label `l` as `vis l`, and does not see it
    at all if `vis l = none`. -/
def ObservationalEquivalence (A B : Observed Label) (vis : Label → Option V) : Prop :=
  ObsEquiv (A.lts.hide vis) (B.lts.hide vis)

/-- Notion (c): lockstep equivalence. Every step of one system is matched by one step of the
    other with the same label, and the environment sees every label. -/
def LockstepEquivalence (A B : Observed Label) : Prop :=
  StrongEquiv A.lts B.lts

/-- (c) implies (a). -/
theorem LockstepEquivalence.observational {A B : Observed Label} (h : LockstepEquivalence A B)
    (vis : Label → Option V) : ObservationalEquivalence A B vis :=
  StrongEquiv.obsEquiv_hide h vis

/-- To prove (c), give a relation that contains the initial traces and is preserved by
    matching steps in both directions. -/
theorem LockstepEquivalence.of_sim {A B : Observed Label} (R : ExecTrace → ExecTrace → Prop)
    (hinit : R Trace.empty Trace.empty)
    (hAB : ∀ trA trB, R trA trB → ∀ l trA', A.Step trA l trA' → ∃ trB', B.Step trB l trB' ∧ R trA' trB')
    (hBA : ∀ trA trB, R trA trB → ∀ l trB', B.Step trB l trB' → ∃ trA', A.Step trA l trA' ∧ R trA' trB') :
    LockstepEquivalence A B := by
  refine ⟨R, hinit, ?_, ?_⟩
  · rintro a b hab l a' ⟨l', rfl, hs⟩
    obtain ⟨b', hb, hR⟩ := hAB a b hab l' a' hs
    exact ⟨b', ⟨l', rfl, hb⟩, hR⟩
  · rintro b a hab l b' ⟨l', rfl, hs⟩
    obtain ⟨a', ha, hR⟩ := hBA a b hab l' b' hs
    exact ⟨a', ⟨l', rfl, ha⟩, hR⟩

/-- The traces of `sys.lts` are reachable traces of the DyLean system `sys.ts`. -/
theorem Observed.reachable_of_reach {sys : Observed Label} {tr : ExecTrace}
    (h : sys.lts.Reach tr) : tr.Reachable sys.ts := by
  induction h with
  | init => exact .base
  | step _ hs ih =>
    obtain ⟨l', _, inp, _, hpre, _, htr, _⟩ := hs
    rw [← htr]
    exact .step inp hpre ih

end DY.Equiv
