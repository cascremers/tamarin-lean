/-
  The steps of one side of a bi-system on traces built from entries (diff mode, D90).

  Proofs about the trace model work with lists of entries (`build es`, `TamarinDyLean/Traces/Runs.lean`).
  This file does the same for the observed systems of diff mode, whose states are a trace and
  the environment's view of it (`Diff.State`, D291, D292):
  * `frame_build`: the network messages of `build es` are `frameE es`;
  * `viewE es vs`: the environment's view of the state `(build es, vs)`;
  * `StepE`: the steps of a side (`Diff.Step`) on lists of entries;
  * `step_build` and `step_of_stepE`: they are exactly the steps of `Diff.Step` from `build es`;
  * `lockstep_of_entries`: to prove lockstep equivalence (notion (c)), give a relation on lists
    of entries and views that contains `([], [], [], [])` and is preserved by matching `StepE`
    steps both ways.
-/
import TamarinDyLean.Diff.System
import TamarinDyLean.Traces.L2

set_option linter.unusedSectionVars false

namespace Tamarin.Diff

open Tamarin.Semantics

open DY

theorem filterMap_congr' {α β : Type} {f g : α → Option β} :
    ∀ {l : List α}, (∀ x ∈ l, f x = g x) → l.filterMap f = l.filterMap g
  | [], _ => rfl
  | x :: l, h => by
    rw [List.filterMap_cons, List.filterMap_cons, h x (List.mem_cons_self ..),
      filterMap_congr' (fun y hy => h y (List.mem_cons_of_mem _ hy))]

/-- Filtering the indices of a list is filtering the list. -/
theorem filterMap_range_getElem {α β : Type} (l : List α) (f : α → Option β) :
    (List.range l.length).filterMap (fun i => l[i]?.bind f) = l.filterMap f := by
  induction l using snoc_induction with
  | nil => simp
  | snoc l a ih =>
    rw [List.length_append, List.length_singleton, List.range_succ, List.filterMap_append,
      List.filterMap_append]
    have h1 : (List.range l.length).filterMap (fun i => (l ++ [a])[i]?.bind f) =
        (List.range l.length).filterMap (fun i => l[i]?.bind f) := by
      apply filterMap_congr'
      intro i hi
      rw [List.getElem?_append_left (List.mem_range.1 hi)]
    rw [h1, ih]
    simp only [List.filterMap_cons, List.filterMap_nil]
    rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
    rfl

section Entries

variable [Bytes.Def] [Bytes.Has AppF]
variable [Bytes.Has Literal.BytesPart.Functor] [Bytes.Has Random.BytesPart.Functor]
variable {F A : Type} [DecidableEq F]
variable [ExecTrace.Def]
variable [ExecTrace.Has Network.TracePart.Exec] [ExecTrace.Has Random.TracePart.Exec]
variable [ExecTrace.Has (PersistentGlobalState.State.TracePart.Exec (LFact F))]
variable [ExecTrace.Has (ProtocolEvent.TracePart.Exec (RuleInstance A))]
variable [Trace.BaseAttackerKnows.Def] [Bytes.AttackerKnows.Def]

/-- What the environment has seen of a list of entries: its network messages, in order. -/
def frameE (es : List (Entry F A)) : List Bytes := es.filterMap Entry.net?

theorem frameE_append (es es' : List (Entry F A)) : frameE (es ++ es') = frameE es ++ frameE es' := by
  simp [frameE, List.filterMap_append]

variable (hd : TraceDisjoint F A)

include hd in
/-- The environment's view of `build es`. -/
theorem frame_build (es : List (Entry F A)) : frame (build es) = frameE es := by
  unfold frame frameE
  rw [length_build]
  have h : ∀ i, (build es).messageSentAt? i = es[i]?.bind Entry.net? := by
    intro i
    unfold Trace.messageSentAt?
    rw [at?_build_net hd]
    cases es[i]?.bind Entry.net? <;> rfl
  simp only [h]
  exact filterMap_range_getElem es Entry.net?

/-- The environment's view of the state `(build es, vs)`. -/
def viewE (es : List (Entry F A)) (vs : List Seen) : List Bytes := viewOf (frameE es) vs

variable (sig : Signature) (rules : List (Rule F A)) (restr : ExecTrace → Prop) in
/-- The steps of a side (`Diff.Step sig rules restr`) on lists of entries and views: the
    attacker's random value, its `isend` of a recipe's value, its equality test, receiving a
    pending output, taking an element of a sum, and a rule step whose premises check. A step
    that changes the trace must keep it linear and within the restrictions (`good`). -/
inductive StepE : List (Entry F A) → List Seen → Label → List (Entry F A) → List Seen → Prop
  | fresh (es : List (Entry F A)) (vs : List Seen) (s : Nat) :
      LinearE (es ++ [.rnd s, .net (freshValue es.length s)]) →
      restr (build (es ++ [.rnd s, .net (freshValue es.length s)])) →
      StepE es vs (.fresh s) (es ++ [.rnd s, .net (freshValue es.length s)]) (vs ++ [.net (frameE es).length])
  | send (es : List (Entry F A)) (vs : List Seen) (ρ : Recipe) (m : Bytes) :
      ρ.eval sig (viewE es vs) = some m → LinearE (es ++ [.ev (isendInst (A := A) m), .st (.In m)]) →
      restr (build (es ++ [.ev (isendInst (A := A) m), .st (.In m)])) →
      StepE es vs (.send ρ) (es ++ [.ev (isendInst (A := A) m), .st (.In m)]) vs
  | test (es : List (Entry F A)) (vs : List Seen) (ρ₁ ρ₂ : Recipe) :
      (ρ₁.eval sig (viewE es vs)).isSome = true → ρ₁.eval sig (viewE es vs) = ρ₂.eval sig (viewE es vs) →
      LinearE es → restr (build es) → StepE es vs (.test ρ₁ ρ₂) es vs
  | recv (es : List (Entry F A)) (vs : List Seen) (i : Nat) :
      i < (frameE es).length → Seen.net i ∉ vs → StepE es vs .recv es (vs ++ [.net i])
  | elem (es : List (Entry F A)) (vs : List Seen) (ρ : Recipe) (x m : Bytes) :
      ρ.eval sig (viewE es vs) = some x → m ∈ elems sig x → StepE es vs (.elem ρ) es (vs ++ [.elem m])
  | rule (es : List (Entry F A)) (vs : List Seen) (j : Fin rules.length) (σ : (rules.get j).Vars)
      (hs : List Nat) :
      (rules.get j).wf σ → (rules.get j).checksAt σ hs es →
      LinearE (es ++ (rules.get j).okAt σ hs es.length) →
      restr (build (es ++ (rules.get j).okAt σ hs es.length)) →
      StepE es vs (.rule j hs) (es ++ (rules.get j).okAt σ hs es.length) vs

include hd in
/-- A rule step, with its outcome: it succeeds exactly if its premises check. -/
theorem Runs.ruleStep_ok (es : List (Entry F A)) (r : Rule F A) (σ : r.Vars) (hs : List Nat) :
    Runs (r.step σ hs) (build es) (if r.checksAt σ hs es then some () else none)
      (build (es ++ stepEntries r σ hs es)) := by
  have key : r.checksAt σ hs es ↔ (hs.length = (r.prems σ (freshVec es.length r.nFresh)).length ∧
      checkOK (es ++ List.replicate r.nFresh (.rnd 32))
        ((r.prems σ (freshVec es.length r.nFresh)).zip hs) = true) := by
    unfold Rule.checksAt
    rw [checkOK_base]
  unfold Tamarin.Rule.step stepEntries
  have hfr := Runs.genFresh hd es r.nFresh
  simp only
  by_cases hc : r.checksAt σ hs es
  · have hc2 := key.1 hc
    rw [if_pos hc, if_pos hc2]
    obtain ⟨hlen, hok⟩ := hc2
    · refine Runs.bind_some hfr (Runs.bind_some (Runs.guard_true hlen) ?_)
      have hc := Runs.checkPrems hd (es ++ List.replicate r.nFresh (.rnd 32))
        ((r.prems σ (freshVec es.length r.nFresh)).zip hs)
      rw [if_pos hok] at hc
      refine Runs.bind_some hc ?_
      refine Runs.bind_some (Runs.logEvent hd _ _) ?_
      refine Runs.bind_some (Runs.storeFacts hd _ _) ?_
      have := Runs.sendAll hd (es ++ List.replicate r.nFresh (.rnd 32) ++
        [.ev (mkInstance r.name (r.actions σ (freshVec es.length r.nFresh))
          (r.prems σ (freshVec es.length r.nFresh)) hs)] ++
        ((r.concs σ (freshVec es.length r.nFresh)).map LFact.user).map Entry.st)
        (r.outs σ (freshVec es.length r.nFresh))
      simpa [List.map_map, Function.comp_def, List.append_assoc] using this
  · have hc2 : ¬ (hs.length = (r.prems σ (freshVec es.length r.nFresh)).length ∧
        checkOK (es ++ List.replicate r.nFresh (.rnd 32))
          ((r.prems σ (freshVec es.length r.nFresh)).zip hs) = true) := fun h => hc (key.2 h)
    rw [if_neg hc, if_neg hc2]
    by_cases hlen : hs.length = (r.prems σ (freshVec es.length r.nFresh)).length
    · have hok : ¬ checkOK (es ++ List.replicate r.nFresh (.rnd 32))
          ((r.prems σ (freshVec es.length r.nFresh)).zip hs) = true := fun h => hc2 ⟨hlen, h⟩
      refine Runs.bind_some hfr (Runs.bind_some (Runs.guard_true hlen) ?_)
      have hc3 := Runs.checkPrems hd (es ++ List.replicate r.nFresh (.rnd 32))
        ((r.prems σ (freshVec es.length r.nFresh)).zip hs)
      rw [if_neg hok] at hc3
      exact Runs.bind_none hc3
    · exact Runs.bind_some hfr (Runs.bind_none (Runs.guard_false hlen))

include hd in
/-- A step on traces from `build es` is the trace part of a `StepE` step. -/
theorem tstep_build {rules : List (Rule F A)} {restr : ExecTrace → Prop}
    {es : List (Entry F A)} {l : TLabel} {tr' : ExecTrace} (h : (system rules restr).Step (build es) l tr') :
    (∃ s, l = .fresh s ∧ LinearE (es ++ [.rnd s, .net (freshValue es.length s)]) ∧
        restr (build (es ++ [.rnd s, .net (freshValue es.length s)])) ∧
        tr' = build (es ++ [.rnd s, .net (freshValue es.length s)])) ∨
      (∃ m, l = .send m ∧ LinearE (es ++ [.ev (isendInst (A := A) m), .st (.In m)]) ∧
        restr (build (es ++ [.ev (isendInst (A := A) m), .st (.In m)])) ∧
        tr' = build (es ++ [.ev (isendInst (A := A) m), .st (.In m)])) ∨
      (∃ (j : Fin rules.length) (σ : (rules.get j).Vars) (hs : List Nat), l = .rule j hs ∧
        (rules.get j).wf σ ∧ (rules.get j).checksAt σ hs es ∧
        LinearE (es ++ (rules.get j).okAt σ hs es.length) ∧
        restr (build (es ++ (rules.get j).okAt σ hs es.length)) ∧
        tr' = build (es ++ (rules.get j).okAt σ hs es.length)) := by
  obtain ⟨⟨c, x⟩, hobs, hpre, hsome, htr, hgood, hres⟩ := h
  cases c with
  | random =>
    have hr := Runs.attackerRand hd es x
    have e : tr' = build (es ++ [.rnd x, .net (freshValue es.length x)]) := htr.symm.trans hr.2
    subst e
    exact .inl ⟨x, hobs.symm, (linear_build hd _).1 hgood, hres, rfl⟩
  | send =>
    change ((sendStep F A x).run (build es)).2.val = tr' at htr
    have hr := Runs.isend hd es x (F := F) (A := A)
    unfold sendStep at htr
    have e : tr' = build (es ++ [.ev (isendInst x), .st (.In x)]) := htr.symm.trans hr.2
    subst e
    exact .inr (.inl ⟨x, hobs.symm, (linear_build hd _).1 hgood, hres, rfl⟩)
  | rule j =>
    obtain ⟨σ, hs⟩ := x
    have hr := Runs.ruleStep_ok hd es (rules.get j) σ hs
    change (((rules.get j).step σ hs).run (build es)).1.isSome = true at hsome
    change (((rules.get j).step σ hs).run (build es)).2.val = tr' at htr
    rw [hr.1] at hsome
    have hc : (rules.get j).checksAt σ hs es := by
      by_cases hn : (rules.get j).checksAt σ hs es
      · exact hn
      · rw [if_neg hn] at hsome
        simp at hsome
    rw [hr.2, stepEntries_eq, if_pos hc] at htr
    subst htr
    exact .inr (.inr ⟨j, σ, hs, hobs.symm, hpre, hc, (linear_build hd _).1 hgood, hres, rfl⟩)

include hd in
/-- A step of `Diff.Step` from `build es` is a `StepE` step. -/
theorem step_build {sig : Signature} {rules : List (Rule F A)} {restr : ExecTrace → Prop}
    {es : List (Entry F A)} {vs : List Seen} {l : Label}
    {tr' : ExecTrace} {vs' : List Seen} (h : Step sig rules restr (build es, vs) l (tr', vs')) :
    ∃ es', StepE sig rules restr es vs l es' vs' ∧ tr' = build es' := by
  cases l with
  | fresh n =>
    obtain ⟨ht, rfl⟩ := h
    rcases tstep_build hd ht with ⟨s, hl, hlin, hres, rfl⟩ | ⟨m, hl, -⟩ | ⟨j, σ, hs, hl, -⟩ <;> cases hl
    rw [frame_build hd]
    exact ⟨_, .fresh es vs n hlin hres, rfl⟩
  | send ρ =>
    obtain ⟨m, hm, ht, rfl⟩ := h
    rcases tstep_build hd ht with ⟨s, hl, -⟩ | ⟨m', hl, hlin, hres, rfl⟩ | ⟨j, σ, hs, hl, -⟩ <;> cases hl
    rw [frame_build hd] at hm
    exact ⟨_, .send es _ ρ m hm hlin hres, rfl⟩
  | test ρ₁ ρ₂ =>
    obtain ⟨rfl, rfl, ⟨hgood, hres⟩, h1, h2⟩ := h
    rw [frame_build hd] at h1 h2
    exact ⟨es, .test es _ ρ₁ ρ₂ h1 h2 ((linear_build hd _).1 hgood) hres, rfl⟩
  | recv =>
    obtain ⟨rfl, i, hi, hn, rfl⟩ := h
    rw [frame_build hd] at hi
    exact ⟨es, .recv es vs i hi hn, rfl⟩
  | elem ρ =>
    obtain ⟨rfl, x, m, hx, hm, rfl⟩ := h
    rw [frame_build hd] at hx
    exact ⟨es, .elem es vs ρ x m hx hm, rfl⟩
  | rule i hs =>
    obtain ⟨ht, rfl⟩ := h
    rcases tstep_build hd ht with ⟨s, hl, -⟩ | ⟨m, hl, -⟩ | ⟨j, σ, hs', hl, hwf, hc, hlin, hres, rfl⟩ <;> cases hl
    exact ⟨_, .rule es _ j σ hs hwf hc hlin hres, rfl⟩

include hd in
/-- A `StepE` step is a step of `Diff.Step` from `build es`. -/
theorem step_of_stepE {sig : Signature} {rules : List (Rule F A)} {restr : ExecTrace → Prop}
    {es es' : List (Entry F A)} {vs vs' : List Seen} {l : Label} (h : StepE sig rules restr es vs l es' vs') :
    Step sig rules restr (build es, vs) l (build es', vs') := by
  cases h with
  | fresh s hl hres =>
    have hr := Runs.attackerRand hd es s
    refine ⟨⟨⟨.random, s⟩, rfl, trivial, ?_, hr.2, (linear_build hd _).2 hl, hres⟩, by rw [frame_build hd]⟩
    change ((Random.attackerGenRandAux s).run (build es)).1.isSome = true
    rw [hr.1]
    rfl
  | send ρ m hm hl hres =>
    refine ⟨m, by rw [frame_build hd]; exact hm, ⟨⟨.send, m⟩, rfl, trivial, ?_, ?_, (linear_build hd _).2 hl, hres⟩, rfl⟩
    · change ((sendStep F A m).run (build es)).1.isSome = true
      unfold sendStep
      rw [(Runs.isend hd es m (F := F) (A := A)).1]
      rfl
    · change ((sendStep F A m).run (build es)).2.val = _
      unfold sendStep
      rw [(Runs.isend hd es m (F := F) (A := A)).2]
  | test ρ₁ ρ₂ h1 h2 hl hres =>
    refine ⟨rfl, rfl, ⟨(linear_build hd _).2 hl, hres⟩, ?_, ?_⟩ <;> rw [frame_build hd]
    · exact h1
    · exact h2
  | recv i hi hn =>
    exact ⟨rfl, i, by rw [frame_build hd]; exact hi, hn, rfl⟩
  | elem ρ x m hx hm =>
    exact ⟨rfl, x, m, by rw [frame_build hd]; exact hx, hm, rfl⟩
  | rule j σ hs hwf hc hl hres =>
    have hr := Runs.ruleStep_ok hd es (rules.get j) σ hs
    refine ⟨⟨⟨.rule j, (σ, hs)⟩, rfl, hwf, ?_, ?_, (linear_build hd _).2 hl, hres⟩, rfl⟩
    · change (((rules.get j).step σ hs).run (build es)).1.isSome = true
      rw [hr.1, if_pos hc]
      rfl
    · change (((rules.get j).step σ hs).run (build es)).2.val = _
      rw [hr.2, stepEntries_eq, if_pos hc]

include hd in
/-- **Lockstep equivalence from a relation on lists of entries and views.** -/
theorem lockstep_of_entries {sig : Signature} {left right : List (Rule F A)}
    {restrL restrR : ExecTrace → Prop}
    (R : List (Entry F A) → List Seen → List (Entry F A) → List Seen → Prop) (h0 : R [] [] [] [])
    (hLR : ∀ esL vsL esR vsR, R esL vsL esR vsR → ∀ l esL' vsL', StepE sig left restrL esL vsL l esL' vsL' →
      ∃ esR' vsR', StepE sig right restrR esR vsR l esR' vsR' ∧ R esL' vsL' esR' vsR')
    (hRL : ∀ esL vsL esR vsR, R esL vsL esR vsR → ∀ l esR' vsR', StepE sig right restrR esR vsR l esR' vsR' →
      ∃ esL' vsL', StepE sig left restrL esL vsL l esL' vsL' ∧ R esL' vsL' esR' vsR') :
    LockstepEquivalence sig left restrL right restrR := by
  refine ⟨fun sL sR => ∃ esL esR, R esL sL.2 esR sR.2 ∧ sL.1 = build esL ∧ sR.1 = build esR,
    ⟨[], [], h0, rfl, rfl⟩, ?_, ?_⟩
  · rintro ⟨_, vsL⟩ ⟨_, vsR⟩ ⟨esL, esR, hR, rfl, rfl⟩ l ⟨trL', vsL'⟩ ⟨l', rfl, hs⟩
    obtain ⟨esL', hsE, rfl⟩ := step_build hd hs
    obtain ⟨esR', vsR', hsR, hR'⟩ := hLR esL vsL esR vsR hR l' esL' vsL' hsE
    exact ⟨(build esR', vsR'), ⟨l', rfl, step_of_stepE hd hsR⟩, esL', esR', hR', rfl, rfl⟩
  · rintro ⟨_, vsR⟩ ⟨_, vsL⟩ ⟨esL, esR, hR, rfl, rfl⟩ l ⟨trR', vsR'⟩ ⟨l', rfl, hs⟩
    obtain ⟨esR', hsE, rfl⟩ := step_build hd hs
    obtain ⟨esL', vsL', hsL, hR'⟩ := hRL esL vsL esR vsR hR l' esR' vsR' hsE
    exact ⟨(build esL', vsL'), ⟨l', rfl, step_of_stepE hd hsL⟩, esL', esR', hR', rfl, rfl⟩

end Entries

end Tamarin.Diff
