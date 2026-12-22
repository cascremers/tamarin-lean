/-
  The L1⇔L2 bridge (design document §4.5, decision D2, and §14, item 5).

  The DSL states lemmas in form L1: `Linear` filters the reachable traces. Proofs by
  invariants are easier in form L2, where each rule step's precondition already excludes
  consuming a linear fact twice, so that every reachable trace is `Linear`. L2's
  precondition is: if the step's premises check, its linear handles are pairwise distinct
  and not consumed by an earlier event (`Rule.linearFresh`). A step whose premises do not
  check consumes nothing, so it stays allowed, as in L1.

  `reachableL2_iff` shows that both forms have the same traces:

      tr.Reachable (theoryTransitionL2 rules) ↔ tr.Reachable (theoryTransition rules) ∧ Linear A tr
-/
import TamarinDyLean.Traces.Runs
import TamarinDyLean.Traces.Bridges

set_option linter.unusedSectionVars false

namespace Tamarin

open DY

section L2

variable [Bytes.Def] [Bytes.Has Random.BytesPart.Functor]
variable {F A : Type} [DecidableEq F]
variable [ExecTrace.Def]
variable [ExecTrace.Has Network.TracePart.Exec] [ExecTrace.Has Random.TracePart.Exec]
variable [ExecTrace.Has (PersistentGlobalState.State.TracePart.Exec (LFact F))]
variable [ExecTrace.Has (ProtocolEvent.TracePart.Exec (RuleInstance A))]

/-- The premises of a step of rule `r` on the trace `tr` check: there is one handle per
    premise, and each holds the premise's fact. -/
def Rule.premsCheck (r : Rule F A) (σ : r.Vars) (hs : List Nat) (tr : ExecTrace) : Prop :=
  hs.length = (r.prems σ (freshVec tr.length r.nFresh)).length ∧
    ∀ q ∈ (r.prems σ (freshVec tr.length r.nFresh)).zip hs,
      (tr.at? q.2 : Option (StE F)) = some ⟨q.1.fact⟩

/-- The linear handles of a step of rule `r` on the trace `tr` are pairwise distinct, and
    no event of `tr` consumes them. -/
def Rule.linearFresh (r : Rule F A) (σ : r.Vars) (hs : List Nat) (tr : ExecTrace) : Prop :=
  (r.instAt σ hs tr.length).linear.Nodup ∧
    ∀ h ∈ (r.instAt σ hs tr.length).linear, ∀ (i : Nat) (ri : RuleInstance A),
      tr.EventLoggedAt ri i → h ∉ ri.linear

/-- **L2**: a rule as a component whose precondition also says that, if the premises
    check, the step consumes only fresh linear handles. The step is the same as in L1. -/
def Rule.transitionL2 (r : Rule F A) : TransitionSystem where
  Input := r.Vars × List Nat
  PreCond := fun inp tr => r.wf inp.1 ∧ (r.premsCheck inp.1 inp.2 tr → r.linearFresh inp.1 inp.2 tr)
  step := fun inp => ⟨Unit, r.step inp.1 inp.2⟩

variable [Trace.BaseAttackerKnows.Def] [Bytes.AttackerKnows.Def]

/-- A theory's transition system in form L2. -/
def theoryTransitionL2 (rules : List (Rule F A)) : TransitionSystem :=
  TransitionSystem.combine (fun c : Component rules.length =>
    match c with
    | .random => Random.transitionSystem
    | .isend => isend.transition F A
    | .rule i => (rules.get i).transitionL2)

end L2

/-! ## `Linear` on lists of entries -/

section LinearE

variable [Bytes.Def] {F A : Type}

/-- `Linear` on a list of entries: no linear handle is consumed twice. -/
def LinearE (es : List (Entry F A)) : Prop :=
  ∀ (i₁ i₂ k₁ k₂ h : Nat) (r₁ r₂ : RuleInstance A),
    es[i₁]? = some (.ev r₁) → es[i₂]? = some (.ev r₂) →
    r₁.linear[k₁]? = some h → r₂.linear[k₂]? = some h → i₁ = i₂ ∧ k₁ = k₂

/-- Handle `h` is consumed by an event of the list. -/
def ConsumedE (es : List (Entry F A)) (h : Nat) : Prop :=
  ∃ (i : Nat) (ri : RuleInstance A), es[i]? = some (.ev ri) ∧ h ∈ ri.linear

theorem LinearE.prefix {es new : List (Entry F A)} (h : LinearE (es ++ new)) : LinearE es := by
  intro i₁ i₂ k₁ k₂ hh r₁ r₂ h1 h2 hk1 hk2
  exact h i₁ i₂ k₁ k₂ hh r₁ r₂ (by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 h1).1]; exact h1)
    (by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 h2).1]; exact h2) hk1 hk2

/-- New events without linear handles keep `LinearE`. -/
theorem LinearE.nolin {es new : List (Entry F A)} (h : LinearE es)
    (hq : ∀ (j : Nat) (ri : RuleInstance A), new[j]? = some (.ev ri) → ri.linear = []) :
    LinearE (es ++ new) := by
  intro i₁ i₂ k₁ k₂ hh r₁ r₂ h1 h2 hk1 hk2
  have old : ∀ (i : Nat) (r : RuleInstance A) (k : Nat), (es ++ new)[i]? = some (.ev r) →
      r.linear[k]? = some hh → es[i]? = some (.ev r) := by
    intro i r k hi hk
    rcases Nat.lt_or_ge i es.length with hl | hl
    · rwa [List.getElem?_append_left hl] at hi
    · rw [List.getElem?_append_right hl] at hi; rw [hq _ r hi] at hk; simp at hk
  exact h i₁ i₂ k₁ k₂ hh r₁ r₂ (old _ _ _ h1 hk1) (old _ _ _ h2 hk2) hk1 hk2

/-- One new event whose linear handles are distinct and not yet consumed keeps
    `LinearE`. -/
theorem LinearE.event {es new : List (Entry F A)} (h : LinearE es) (j₀ : Nat) (ri₀ : RuleInstance A)
    (hev : ∀ (j : Nat) (ri : RuleInstance A), new[j]? = some (.ev ri) → j = j₀ ∧ ri = ri₀)
    (hnd : ri₀.linear.Nodup) (hfresh : ∀ hh ∈ ri₀.linear, ¬ ConsumedE es hh) : LinearE (es ++ new) := by
  intro i₁ i₂ k₁ k₂ hh r₁ r₂ h1 h2 hk1 hk2
  have cases : ∀ (i : Nat) (r : RuleInstance A), (es ++ new)[i]? = some (.ev r) →
      (es[i]? = some (.ev r)) ∨ (i = es.length + j₀ ∧ r = ri₀) := by
    intro i r hi
    rcases Nat.lt_or_ge i es.length with hl | hl
    · exact .inl (by rwa [List.getElem?_append_left hl] at hi)
    · rw [List.getElem?_append_right hl] at hi
      obtain ⟨e1, e2⟩ := hev _ r hi
      exact .inr ⟨by omega, e2⟩
  rcases cases i₁ r₁ h1 with h1' | ⟨rfl, rfl⟩ <;> rcases cases i₂ r₂ h2 with h2' | ⟨rfl, rfl⟩
  · exact h i₁ i₂ k₁ k₂ hh r₁ r₂ h1' h2' hk1 hk2
  · exact absurd ⟨i₁, r₁, h1', List.mem_of_getElem? hk1⟩ (hfresh hh (List.mem_of_getElem? hk2))
  · exact absurd ⟨i₂, r₂, h2', List.mem_of_getElem? hk2⟩ (hfresh hh (List.mem_of_getElem? hk1))
  · refine ⟨rfl, ?_⟩
    obtain ⟨hk1', e1⟩ := List.getElem?_eq_some_iff.1 hk1
    obtain ⟨hk2', e2⟩ := List.getElem?_eq_some_iff.1 hk2
    exact (List.Nodup.getElem_inj hnd).1 (e1.trans e2.symm)

/-- From `LinearE` after a new event: its linear handles are distinct and were not
    consumed before. -/
theorem LinearE.of_event {es new : List (Entry F A)} (h : LinearE (es ++ new)) {j₀ : Nat}
    {ri₀ : RuleInstance A} (hj : new[j₀]? = some (.ev ri₀)) :
    ri₀.linear.Nodup ∧ ∀ hh ∈ ri₀.linear, ¬ ConsumedE es hh := by
  have hj' : (es ++ new)[es.length + j₀]? = some (.ev ri₀) := by
    rw [List.getElem?_append_right (by omega)]; simpa using hj
  refine ⟨?_, ?_⟩
  · apply List.pairwise_iff_getElem.2
    intro a b ha hb hab e
    have := (h _ _ a b _ ri₀ ri₀ hj' hj' (List.getElem?_eq_getElem ha)
      (by rw [List.getElem?_eq_getElem hb, ← e])).2
    omega
  · rintro hh hm ⟨i, ri, hi, hm'⟩
    obtain ⟨k₁, hk₁⟩ := List.mem_iff_getElem?.1 hm'
    obtain ⟨k₂, hk₂⟩ := List.mem_iff_getElem?.1 hm
    have hi' : (es ++ new)[i]? = some (.ev ri) := by
      rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 hi).1]; exact hi
    have := (h i _ k₁ k₂ hh ri ri₀ hi' hj' hk₁ hk₂).1
    have := (List.getElem?_eq_some_iff.1 hi).1
    omega

variable [ExecTrace.Def]
variable [ExecTrace.Has Network.TracePart.Exec] [ExecTrace.Has Random.TracePart.Exec]
variable [ExecTrace.Has (PersistentGlobalState.State.TracePart.Exec (LFact F))]
variable [ExecTrace.Has (ProtocolEvent.TracePart.Exec (RuleInstance A))]

theorem linear_build (hd : TraceDisjoint F A) (es : List (Entry F A)) : Linear A (build es) ↔ LinearE es := by
  simp only [Linear, LinearE, eventLoggedAt_build hd]

/-- The disjointness of all kinds of entries gives that of `Bridges.lean`. -/
theorem TraceDisjoint.entries (hd : TraceDisjoint F A) : EntriesDisjoint F A := by
  refine ⟨fun tr e => ?_, fun tr e => ?_, fun tr e => ?_⟩
  · have := hd.net_ev tr e; simp only [Trace.eventAt?, this]
  · have := hd.rnd_ev tr e; simp only [Trace.eventAt?, this]
  · have := hd.st_ev tr e; simp only [Trace.eventAt?, this]

end LinearE

/-! ## The bridge -/

section Bridge

variable [Bytes.Def] [Bytes.Has Random.BytesPart.Functor]
variable {F A : Type} [DecidableEq F]
variable [ExecTrace.Def]
variable [ExecTrace.Has Network.TracePart.Exec] [ExecTrace.Has Random.TracePart.Exec]
variable [ExecTrace.Has (PersistentGlobalState.State.TracePart.Exec (LFact F))]
variable [ExecTrace.Has (ProtocolEvent.TracePart.Exec (RuleInstance A))]
variable [Trace.BaseAttackerKnows.Def] [Bytes.AttackerKnows.Def]
variable (hd : TraceDisjoint F A)
include hd

/-- On a built trace, the premises check iff the list's check does. -/
theorem premsCheck_build (r : Rule F A) (σ : r.Vars) (hs : List Nat) (es : List (Entry F A)) :
    r.premsCheck σ hs (build es) ↔ r.checksAt σ hs es := by
  simp only [Rule.premsCheck, Rule.checksAt, length_build, checkOK, List.all_eq_true, beq_iff_eq,
    at?_build_st hd]
  apply and_congr Iff.rfl
  apply forall₂_congr
  intro q _
  cases es[q.2]?.bind Entry.st? with
  | none => simp
  | some f =>
    simp only [Option.map_some, Option.some.injEq]
    constructor
    · intro e; cases e; rfl
    · intro e; rw [e]

theorem linearFresh_build (r : Rule F A) (σ : r.Vars) (hs : List Nat) (es : List (Entry F A)) :
    r.linearFresh σ hs (build es) ↔
      (r.instAt σ hs es.length).linear.Nodup ∧ ∀ hh ∈ (r.instAt σ hs es.length).linear, ¬ ConsumedE es hh := by
  simp only [Rule.linearFresh, length_build, eventLoggedAt_build hd, ConsumedE]
  apply and_congr Iff.rfl
  constructor
  · rintro h hh hm ⟨i, ri, hi, hm'⟩; exact h hh hm i ri hi hm'
  · intro h hh hm i ri hi hm'; exact h hh hm ⟨i, ri, hi, hm'⟩

/-- The events of a successful step's entries. -/
theorem okAt_ev (r : Rule F A) (σ : r.Vars) (hs : List Nat) (b : Nat) (j : Nat) (ri : RuleInstance A) :
    (r.okAt σ hs b)[j]? = some (.ev ri) ↔ j = r.nFresh ∧ ri = r.instAt σ hs b :=
  okEntries_ev j ri

/-- One step keeps `LinearE` iff, when its premises check, its linear handles are fresh. -/
theorem linearE_step (r : Rule F A) (σ : r.Vars) (hs : List Nat) (es : List (Entry F A)) (hl : LinearE es) :
    LinearE (es ++ stepEntries r σ hs es) ↔
      (r.checksAt σ hs es → (r.instAt σ hs es.length).linear.Nodup ∧
        ∀ hh ∈ (r.instAt σ hs es.length).linear, ¬ ConsumedE es hh) := by
  rw [stepEntries_eq]
  by_cases hc : r.checksAt σ hs es
  · simp only [hc, ↓reduceIte, true_imp_iff]
    constructor
    · intro h
      exact h.of_event ((okAt_ev hd r σ hs es.length r.nFresh _).2 ⟨rfl, rfl⟩)
    · rintro ⟨hnd, hfr⟩
      exact hl.event r.nFresh _ (fun j ri hj => (okAt_ev hd r σ hs es.length j ri).1 hj) hnd hfr
  · simp only [hc, ↓reduceIte, false_imp_iff, iff_true]
    refine hl.nolin (fun j ri hj => ?_)
    have := (List.mem_replicate.1 (List.mem_of_getElem? hj)).2
    cases this

/-- **The L1⇔L2 bridge** (design decision D2): the traces of L2 are the `Linear` traces
    of L1. -/
theorem reachableL2_iff (rules : List (Rule F A)) (tr : ExecTrace) :
    tr.Reachable (theoryTransitionL2 rules) ↔ tr.Reachable (theoryTransition rules) ∧ Linear A tr := by
  constructor
  · intro h
    -- along L2, the list of entries stays `ReachableE` and `LinearE`
    have key : ∃ es, tr = build es ∧ ReachableE rules es ∧ LinearE es := by
      induction h with
      | base => exact ⟨[], rfl, .nil, fun _ _ _ _ _ _ _ h => by simp at h⟩
      | @step tr0 inp hpre _ ih =>
        obtain ⟨es, rfl, hes, hl⟩ := ih
        obtain ⟨c, x⟩ := inp
        cases c with
        | random =>
          refine ⟨_, (Runs.attackerRand hd es x).2, .rand es x hes, hl.nolin fun j ri hj => ?_⟩
          match j with
          | 0 | 1 | _ + 2 => simp at hj
        | isend =>
          refine ⟨_, (Runs.isend hd es x).2, .isend es x hpre hes, hl.nolin fun j ri hj => ?_⟩
          match j with
          | 0 => simp at hj; subst hj; rfl
          | 1 | _ + 2 => simp at hj
        | rule j =>
          obtain ⟨σ, hs⟩ := x
          obtain ⟨o, hrun⟩ := Runs.ruleStep hd es (rules.get j) σ hs
          refine ⟨_, hrun.2, .rule es j σ hs hpre.1 hes, ?_⟩
          refine (linearE_step hd _ σ hs es hl).2 (fun hc => ?_)
          exact (linearFresh_build hd _ σ hs es).1 (hpre.2 ((premsCheck_build hd _ σ hs es).2 hc))
    obtain ⟨es, rfl, hes, hl⟩ := key
    exact ⟨reachable_of_reachableE hd hes, (linear_build hd es).2 hl⟩
  · rintro ⟨h, hlin⟩
    obtain ⟨es, rfl, hes⟩ := build_of_reachable hd h
    have hl := (linear_build hd es).1 hlin
    clear h hlin
    induction hes with
    | nil => exact .base
    | rand es s _ ih =>
      have hr := Trace.Reachable.step (config := theoryTransitionL2 rules) ⟨.random, s⟩ trivial (ih hl.prefix)
      have e : ((((theoryTransitionL2 rules).step ⟨.random, s⟩).snd).run (build es)).snd.val =
          build (es ++ [.rnd s, .net (freshValue es.length s)]) := (Runs.attackerRand hd es s).2
      rwa [e] at hr
    | isend es m hk _ ih =>
      have hr := Trace.Reachable.step (config := theoryTransitionL2 rules) ⟨.isend, m⟩ hk (ih hl.prefix)
      have e : ((((theoryTransitionL2 rules).step ⟨.isend, m⟩).snd).run (build es)).snd.val =
          build (es ++ [.ev (isendInst m), .st (.In m)]) := (Runs.isend hd es m).2
      rwa [e] at hr
    | rule es j σ hs hwf _ ih =>
      have hpre : (theoryTransitionL2 rules).PreCond ⟨.rule j, (σ, hs)⟩ (build es) := by
        refine ⟨hwf, fun hc => ?_⟩
        refine (linearFresh_build hd _ σ hs es).2 ?_
        exact (linearE_step hd _ σ hs es hl.prefix).1 hl ((premsCheck_build hd _ σ hs es).1 hc)
      have hr := Trace.Reachable.step (config := theoryTransitionL2 rules) ⟨.rule j, (σ, hs)⟩ hpre (ih hl.prefix)
      obtain ⟨o, hrun⟩ := Runs.ruleStep hd es (rules.get j) σ hs
      have e : ((((theoryTransitionL2 rules).step ⟨.rule j, (σ, hs)⟩).snd).run (build es)).snd.val =
          build (es ++ stepEntries (rules.get j) σ hs es) := hrun.2
      rwa [e] at hr

end Bridge

end Tamarin
