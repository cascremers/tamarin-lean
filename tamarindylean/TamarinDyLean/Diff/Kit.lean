/-
  Lemmas for proofs about bi-systems (diff mode): reading events and actions on traces built
  from entries, `LinearE` without linear premises, and one pattern of attack (D103).

  * The environment's view (`viewOf`, D291, D292): `NetOnly` (no elements of sums in it, as in
    every signature without sums), `viewOf_mem`, `viewOf_pointwise` (corresponding frames give
    corresponding views), `viewE_single`.
  * `not_obs_of_blocked`: one side can output a message by protocol steps alone, and the other
    side can take no protocol step at all (e.g. a restriction forbids its only rule, as in
    Tamarin's `AxiomDiffTest1`). The environment's first visible step, receiving an output,
    tells the sides apart.
  * `not_obs_of_recv_test`: one side outputs by a protocol step, the environment receives one
    output and tests it; on the other side every output satisfies `P`, and the test fails on
    every view `[v]` with `P v`.
-/
import TamarinDyLean.Diff.Refute

set_option linter.unusedSectionVars false

namespace Tamarin.Diff

open Tamarin.Semantics

open DY DY.Equiv

section Kit

variable [Bytes.Def] [Bytes.Has AppF]
variable [Bytes.Has Literal.BytesPart.Functor] [Bytes.Has Random.BytesPart.Functor]
variable {F A : Type} [DecidableEq F]
variable [ExecTrace.Def]
variable [ExecTrace.Has Network.TracePart.Exec] [ExecTrace.Has Random.TracePart.Exec]
variable [ExecTrace.Has (PersistentGlobalState.State.TracePart.Exec (LFact F))]
variable [ExecTrace.Has (ProtocolEvent.TracePart.Exec (RuleInstance A))]
variable [Trace.BaseAttackerKnows.Def] [Bytes.AttackerKnows.Def]

variable (hd : TraceDisjoint F A)

include hd in
/-- An event of a list of entries is logged in the trace built from it. -/
theorem loggedAt_build {es : List (Entry F A)} {i : Nat} {ri : RuleInstance A}
    (h : es[i]? = some (.ev ri)) : (build es).EventLoggedAt ri i := by
  simp only [Trace.EventLoggedAt]
  rw [at?_build_ev hd, h]
  rfl

include hd in
/-- An action of an event of a list of entries is an action of the trace built from it. -/
theorem actionAt_build {es : List (Entry F A)} {i : Nat} {ri : RuleInstance A}
    (h : es[i]? = some (.ev ri)) {a : LAction A} (ha : a ∈ ri.actions) : ActionAt (build es) i a :=
  ⟨ri, loggedAt_build hd h, ha⟩

/-- A list of entries whose events consume no linear facts is `LinearE`. -/
theorem linearE_of_nolin {es : List (Entry F A)}
    (h : ∀ (j : Nat) (ri : RuleInstance A), es[j]? = some (.ev ri) → ri.linear = []) : LinearE es := by
  intro i₁ i₂ k₁ k₂ hh r₁ r₂ h1 h2 hk1 hk2
  rw [h _ _ h1] at hk1
  simp at hk1

/-- Reading a stored fact from `checkOK`'s lookup. -/
theorem st_of_bind {es : List (Entry F A)} {h : Nat} {f : LFact F} (hb : es[h]?.bind Entry.st? = some f) :
    es[h]? = some (.st f) := by
  cases he : es[h]? with
  | none => rw [he] at hb; cases hb
  | some e =>
    rw [he] at hb
    cases e <;> simp_all [Entry.st?]

/-- The event of a rule step's entries. -/
theorem okAt_event (r : Rule F A) (σ : r.Vars) (hs : List Nat) (b : Nat) :
    (r.okAt σ hs b)[r.nFresh]? = some (.ev (r.instAt σ hs b)) := by
  unfold Rule.okAt
  rw [okEntries_getElem?]
  simp

/-- The events of a rule step's entries: only its instance. -/
theorem okAt_events {r : Rule F A} {σ : r.Vars} {hs : List Nat} {b j : Nat} {ri : RuleInstance A}
    (h : (r.okAt σ hs b)[j]? = some (.ev ri)) : ri = r.instAt σ hs b := by
  unfold Rule.okAt at h
  rw [okEntries_getElem?] at h
  split at h
  · cases h
  · split at h
    · cases h; rfl
    · split at h
      · cases hc : (r.concs σ (freshVec b r.nFresh))[j - (r.nFresh + 1)]? <;> rw [hc] at h <;> cases h
      · cases hc : (r.outs σ (freshVec b r.nFresh))[j - (r.nFresh + 1 + (r.concs σ (freshVec b r.nFresh)).length)]? <;>
          rw [hc] at h <;> cases h

/-- The event of a rule step's entries, with its index. -/
theorem okAt_events' {r : Rule F A} {σ : r.Vars} {hs : List Nat} {b j : Nat} {ri : RuleInstance A}
    (h : (r.okAt σ hs b)[j]? = some (.ev ri)) : j = r.nFresh ∧ ri = r.instAt σ hs b := by
  unfold Rule.okAt at h
  rw [okEntries_getElem?] at h
  split at h
  · cases h
  · split at h
    · rename_i hj; cases h; exact ⟨hj, rfl⟩
    · split at h
      · cases hc : (r.concs σ (freshVec b r.nFresh))[j - (r.nFresh + 1)]? <;> rw [hc] at h <;> cases h
      · cases hc : (r.outs σ (freshVec b r.nFresh))[j - (r.nFresh + 1 + (r.concs σ (freshVec b r.nFresh)).length)]? <;>
          rw [hc] at h <;> cases h

/-- The messages a rule step sends. -/
theorem frameE_okAt (r : Rule F A) (σ : r.Vars) (hs : List Nat) (b : Nat) :
    frameE (r.okAt σ hs b) = r.outs σ (freshVec b r.nFresh) := by
  have h1 : ∀ n, (List.replicate n (Entry.rnd 32 : Entry F A)).filterMap Entry.net? = [] := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [List.replicate_succ, List.filterMap_cons]; exact ih
  have h3 : ∀ cs : List F, (cs.map (fun f => (Entry.st (LFact.user f) : Entry F A))).filterMap Entry.net? = [] := by
    intro cs
    induction cs with
    | nil => rfl
    | cons c cs ih => rw [List.map_cons, List.filterMap_cons]; exact ih
  have h4 : ∀ ms : List Bytes, (ms.map (Entry.net : Bytes → Entry F A)).filterMap Entry.net? = ms := by
    intro ms
    induction ms with
    | nil => rfl
    | cons m ms ih => rw [List.map_cons, List.filterMap_cons]; exact congrArg (m :: ·) ih
  unfold frameE Rule.okAt okEntries
  rw [List.filterMap_append, List.filterMap_append, List.filterMap_append, h1, h3, h4]
  rfl

include hd in
/-- An action of a rule step is an action of the trace, at the index of the step's event. -/
theorem actionAt_okAt (es : List (Entry F A)) (r : Rule F A) (σ : r.Vars) (hs : List Nat) {a : A}
    (ha : a ∈ r.actions σ (freshVec es.length r.nFresh)) :
    ActionAt (build (es ++ r.okAt σ hs es.length)) (es.length + r.nFresh) (LAction.user a) := by
  refine actionAt_build hd (ri := r.instAt σ hs es.length) ?_ ?_
  · rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left, okAt_event]
  · simp [Rule.instAt, mkInstance, ha]

/-- A rule step without premise handles keeps `LinearE`. -/
theorem linearE_okAt_nil {es : List (Entry F A)} (h : LinearE es) (r : Rule F A) (σ : r.Vars) (b : Nat) :
    LinearE (es ++ r.okAt σ [] b) :=
  LinearE.nolin h fun j ri hj => by
    rw [okAt_events hj]
    simp [Rule.instAt, mkInstance]

/-- `LinearE` of the empty list. -/
theorem linearE_nil : LinearE ([] : List (Entry F A)) := fun _ _ _ _ _ _ _ h => by simp at h

/-! ### The environment's view -/

/-- The view holds network messages only (no elements of sums: always so without sums). -/
def NetOnly (vs : List Seen) : Prop := ∀ x ∈ vs, ∃ i, x = .net i

theorem NetOnly.nil : NetOnly [] := fun _ h => absurd h (List.not_mem_nil)

theorem NetOnly.append_net {vs : List Seen} (h : NetOnly vs) (i : Nat) : NetOnly (vs ++ [.net i]) := by
  intro x hx
  rcases List.mem_append.1 hx with hx | hx
  · exact h x hx
  · exact ⟨i, List.mem_singleton.1 hx⟩

/-- Without multisets and user-defined AC symbols, the environment cannot take elements. -/
theorem elems_nil {sig : Signature} (hms : sig.multiset = false) (hac : sig.ac = []) (x : Bytes) :
    elems sig x = [] := by
  unfold elems
  split
  · simp [elemSym, hms, hac]
  · rfl

theorem not_mem_elems {sig : Signature} (hms : sig.multiset = false) {x m : Bytes}
    (hac : sig.ac = [] := by rfl) : m ∉ elems sig x := by
  rw [elems_nil hms hac]; exact List.not_mem_nil

/-- What the environment has seen is on the network. -/
theorem viewOf_mem {fr : List Bytes} {vs : List Seen} (h : NetOnly vs) {a : Bytes} (ha : a ∈ viewOf fr vs) :
    a ∈ fr := by
  obtain ⟨x, hx, hv⟩ := List.mem_filterMap.1 ha
  obtain ⟨i, rfl⟩ := h x hx
  exact List.mem_of_getElem? hv

theorem viewOf_append (fr : List Bytes) (vs vs' : List Seen) :
    viewOf fr (vs ++ vs') = viewOf fr vs ++ viewOf fr vs' := by
  simp [viewOf, List.filterMap_append]

theorem viewOf_net {fr : List Bytes} {i : Nat} (hi : i < fr.length) : viewOf fr [.net i] = [fr[i]] := by
  simp [viewOf, Seen.value, List.getElem?_eq_getElem hi]

/-- The view after receiving the `i`-th network message as the first visible step. -/
theorem viewE_single {es : List (Entry F A)} {i : Nat} (hi : i < (frameE es).length) :
    viewE es [.net i] = [(frameE es)[i]] := viewOf_net hi

/-- **Corresponding frames give corresponding views**: a relation `P` that holds pointwise
    between two frames of the same length holds pointwise between the views of the same
    entries (lists in the style of `RenL` and of the proofs' `CorrL`). -/
theorem viewOf_pointwise {P : Bytes → Bytes → Prop} {frL frR : List Bytes} (hl : frL.length = frR.length)
    (hp : ∀ i (h : i < frL.length) (h' : i < frR.length), P frL[i] frR[i]) :
    ∀ {vs : List Seen}, NetOnly vs → (viewOf frL vs).length = (viewOf frR vs).length ∧
      ∀ i (h : i < (viewOf frL vs).length) (h' : i < (viewOf frR vs).length),
        P (viewOf frL vs)[i] (viewOf frR vs)[i]
  | [], _ => ⟨rfl, fun i h => absurd h (by simp [viewOf])⟩
  | x :: vs, hn => by
    obtain ⟨j, rfl⟩ := hn x List.mem_cons_self
    have ih := viewOf_pointwise hl hp (vs := vs) (fun y hy => hn y (List.mem_cons_of_mem _ hy))
    have hc : ∀ fr : List Bytes, viewOf fr (.net j :: vs) = (fr[j]?).toList ++ viewOf fr vs := by
      intro fr
      simp only [viewOf, List.filterMap_cons, Seen.value]
      cases fr[j]? <;> rfl
    rw [hc, hc]
    by_cases hj : j < frL.length
    · rw [List.getElem?_eq_getElem hj, List.getElem?_eq_getElem (hl ▸ hj)]
      simp only [Option.toList_some, List.singleton_append, List.length_cons]
      refine ⟨by rw [ih.1], fun i h h' => ?_⟩
      cases i with
      | zero => exact hp j hj (hl ▸ hj)
      | succ i => exact ih.2 i (by simpa using h) (by simpa using h')
    · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
      simpa using ih

theorem snoc_eq_single {α : Type} {w : List α} {o a : α} (h : w ++ [o] = [a]) : w = [] ∧ o = a := by
  cases w with
  | nil => simpa using h
  | cons x w => simp at h

include hd in
/-- **One side outputs by protocol steps alone, the other takes no protocol step.** The left
    side reaches `es`, whose frame is not empty, without visible steps; the right side cannot
    take any rule step. Then the left receives an output (its first visible step), which the
    right cannot: its network is empty. The test `out 0 = out 0` ends the run. -/
theorem not_obs_of_blocked {sig : Signature} {left right : List (Rule F A)}
    {restrL restrR : ExecTrace → Prop} {es : List (Entry F A)}
    (hL : WTraceE sig left restrL [] es []) (hout : 0 < (frameE es).length) (hlin : LinearE es)
    (hres : restrL (build es))
    (hR : ∀ es vs i hs es', StepE sig right restrR es vs (.rule i hs) es' vs → False) :
    ¬ ObservationalEquivalence sig left restrL right restrR := by
  have hrun : WTraceE sig left restrL ([] ++ [.recv] ++ [.test (.out 0) (.out 0)]) es [.net 0] := by
    refine .test (.recv hL (.recv es [] 0 hout List.not_mem_nil)) (.test es _ _ _ ?_ rfl hlin hres)
    simp only [viewE_single hout, Recipe.eval]
    rfl
  refine not_obs_of_test hd hrun (fun w es _ => (w = [] → frameE es = []) ∧ (w = [.recv] → False))
    ⟨fun _ => rfl, fun h => by simp at h⟩ ?_ ?_ ?_
  · intro w es vs i hs es' _ hE
    exact (hR _ _ _ _ _ hE).elim
  · intro w es vs l o es' vs' ⟨h1, _⟩ hE hv
    refine ⟨fun hw => by simp at hw, fun hw => ?_⟩
    obtain ⟨rfl, rfl⟩ := snoc_eq_single hw
    have := visible_eq hv
    subst this
    cases hE with
    | recv i hi _ => rw [h1 rfl] at hi; simp at hi
  · intro es vs ⟨_, h2⟩
    exact (h2 rfl).elim

include hd in
/-- The same, with the sides exchanged. -/
theorem not_obs_of_blocked_left {sig : Signature} {left right : List (Rule F A)}
    {restrL restrR : ExecTrace → Prop} {es : List (Entry F A)}
    (hR : WTraceE sig right restrR [] es []) (hout : 0 < (frameE es).length) (hlin : LinearE es)
    (hres : restrR (build es))
    (hL : ∀ es vs i hs es', StepE sig left restrL es vs (.rule i hs) es' vs → False) :
    ¬ ObservationalEquivalence sig left restrL right restrR := fun h =>
  not_obs_of_blocked hd hR hout hlin hres hL (ObservationalEquivalence.symm h)

include hd in
/-- **An invariant of the other side's entries and views.** The left side shows `w`, then a
    test that succeeds; on the right, an invariant of the entries and views holds initially,
    is kept by protocol steps and by every visible step, and rules the test out. -/
theorem not_obs_of_entries_inv {sig : Signature} {left right : List (Rule F A)}
    {restrL restrR : ExecTrace → Prop} {w : List Label} {ρ₁ ρ₂ : Recipe} {es : List (Entry F A)}
    {vs : List Seen}
    (hL : WTraceE sig left restrL (w ++ [.test ρ₁ ρ₂]) es vs)
    (Inv : List (Entry F A) → List Seen → Prop) (h0 : Inv [] [])
    (hrule : ∀ es vs i hs es', Inv es vs → StepE sig right restrR es vs (.rule i hs) es' vs → Inv es' vs)
    (hfresh : ∀ es vs s, Inv es vs →
      Inv (es ++ [.rnd s, .net (freshValue es.length s)]) (vs ++ [.net (frameE es).length]))
    (hsend : ∀ es vs m, Inv es vs → Inv (es ++ [.ev (isendInst m), .st (.In m)]) vs)
    (hrecv : ∀ es vs i, Inv es vs → i < (frameE es).length → Inv es (vs ++ [.net i]))
    (helem : ∀ es vs (ρ : Recipe) x m, Inv es vs → ρ.eval sig (viewE es vs) = some x → m ∈ elems sig x →
      Inv es (vs ++ [.elem m]))
    (hfail : ∀ es vs, Inv es vs → (ρ₁.eval sig (viewE es vs)).isSome = true →
      ρ₁.eval sig (viewE es vs) ≠ ρ₂.eval sig (viewE es vs)) :
    ¬ ObservationalEquivalence sig left restrL right restrR := by
  refine not_obs_of_test hd hL (fun _ es vs => Inv es vs) h0
    (fun _ es vs i hs es' hI hE => hrule es vs i hs es' hI hE) ?_ (fun es vs hI => hfail es vs hI)
  intro _ es vs l o es' vs' hI hE hv
  cases hE with
  | fresh s _ _ => exact hfresh es vs s hI
  | send ρ m _ _ _ => exact hsend es vs m hI
  | test _ _ _ _ _ _ => exact hI
  | recv i hi _ => exact hrecv es vs i hI hi
  | elem ρ x m hx hm => exact helem es vs ρ x m hI hx hm
  | rule j σ hs _ _ _ _ => simp [Label.visible] at hv

/-- A run of the pattern of `not_obs_of_recv_test`: one rule step, then the environment receives
    the first output and tests `ρ₁ = ρ₂` on it. -/
theorem wtraceE_rule_recv_test {sig : Signature} {rules : List (Rule F A)} {restr : ExecTrace → Prop}
    {i : Nat} {hs : List Nat} {es1 : List (Entry F A)} {ρ₁ ρ₂ : Recipe}
    (h1 : StepE sig rules restr [] [] (.rule i hs) es1 []) (hout : 0 < (frameE es1).length)
    (ht1 : (ρ₁.eval sig [(frameE es1)[0]]).isSome = true)
    (ht2 : ρ₁.eval sig [(frameE es1)[0]] = ρ₂.eval sig [(frameE es1)[0]])
    (hlin : LinearE es1) (hres : restr (build es1)) :
    WTraceE sig rules restr ([] ++ [.recv] ++ [.test ρ₁ ρ₂]) es1 [.net 0] :=
  .test (.recv (.rule .nil h1) (.recv es1 [] 0 hout List.not_mem_nil))
    (.test es1 _ _ _ (by rw [viewE_single hout]; exact ht1) (by rw [viewE_single hout]; exact ht2) hlin hres)

include hd in
/-- **One output received, then a test.** The left side runs to `es` and receives an output
    (`recv`), then tests `ρ₁ = ρ₂`, which succeeds. On the right, every network message before
    the environment's first visible step satisfies `P` (protocol steps keep this), and the test
    fails on every view `[v]` with `P v`. -/
theorem not_obs_of_recv_test {sig : Signature} {left right : List (Rule F A)}
    {restrL restrR : ExecTrace → Prop} {ρ₁ ρ₂ : Recipe} {es : List (Entry F A)} {vs : List Seen}
    (hL : WTraceE sig left restrL ([] ++ [.recv] ++ [.test ρ₁ ρ₂]) es vs)
    (P : Bytes → Prop)
    (hrule : ∀ es vs i hs es', (∀ m ∈ frameE es, P m) → StepE sig right restrR es vs (.rule i hs) es' vs →
      ∀ m ∈ frameE es', P m)
    (hfail : ∀ v, P v → (ρ₁.eval sig [v]).isSome = true → ρ₁.eval sig [v] ≠ ρ₂.eval sig [v]) :
    ¬ ObservationalEquivalence sig left restrL right restrR := by
  refine not_obs_of_test hd hL
    (fun w es vs => (w = [] → vs = [] ∧ ∀ m ∈ frameE es, P m) ∧
      (w = [.recv] → (∀ m ∈ frameE es, P m) ∧ ∃ i, i < (frameE es).length ∧ vs = [.net i]))
    ⟨fun _ => ⟨rfl, by simp [frameE]⟩, fun h => by simp at h⟩ ?_ ?_ ?_
  · intro w es vs i hs es' ⟨h1, h2⟩ hE
    refine ⟨fun hw => ?_, fun hw => ?_⟩
    · obtain ⟨hv, hP⟩ := h1 hw
      exact ⟨hv, hrule es vs i hs es' hP hE⟩
    · obtain ⟨hP, k, hk, rfl⟩ := h2 hw
      refine ⟨hrule es _ i hs es' hP hE, k, ?_, rfl⟩
      cases hE with
      | rule j σ hs' _ _ _ _ => rw [frameE_append, List.length_append]; omega
  · intro w es vs l o es' vs' ⟨h1, _⟩ hE hv
    refine ⟨fun hw => by simp at hw, fun hw => ?_⟩
    obtain ⟨rfl, rfl⟩ := snoc_eq_single hw
    have := visible_eq hv
    subst this
    obtain ⟨rfl, hP⟩ := h1 rfl
    cases hE with
    | recv i hi _ => exact ⟨hP, i, hi, rfl⟩
  · intro es vs ⟨_, h2⟩ h1
    obtain ⟨hP, i, hi, rfl⟩ := h2 rfl
    rw [viewE_single hi] at h1 ⊢
    exact hfail _ (hP _ (List.getElem_mem _)) h1

variable (sig : Signature) (rules : List (Rule F A)) (restr : ExecTrace → Prop) in
/-- Zero or more rule steps on entries (the view does not change). -/
inductive SilentE (vs : List Seen) : List (Entry F A) → List (Entry F A) → Prop
  | refl (es : List (Entry F A)) : SilentE vs es es
  | step {es es' es'' : List (Entry F A)} {i : Nat} {hs : List Nat} :
      StepE sig rules restr es vs (.rule i hs) es' vs → SilentE vs es' es'' → SilentE vs es es''

include hd in
theorem silent_of_silentE {sig : Signature} {rules : List (Rule F A)} {restr : ExecTrace → Prop}
    {vs : List Seen} {es es' : List (Entry F A)} (h : SilentE sig rules restr vs es es') :
    (view sig rules restr).Silent (build es, vs) (build es', vs) := by
  induction h with
  | refl => exact .refl _
  | step hs _ ih => exact .step ⟨_, lts_step (step_of_stepE hd hs), rfl⟩ ih

include hd in
/-- **Observational equivalence from a relation on lists of entries and views** (a weak
    bisimulation): a visible step of one side is matched by the same step of the other, a rule
    step by zero or more rule steps. -/
theorem obs_of_entries {sig : Signature} {left right : List (Rule F A)} {restrL restrR : ExecTrace → Prop}
    (R : List (Entry F A) → List Seen → List (Entry F A) → List Seen → Prop) (h0 : R [] [] [] [])
    (hLv : ∀ esL vsL esR vsR, R esL vsL esR vsR → ∀ l o esL' vsL', StepE sig left restrL esL vsL l esL' vsL' →
      Label.visible l = some o →
      ∃ esR' vsR', StepE sig right restrR esR vsR l esR' vsR' ∧ R esL' vsL' esR' vsR')
    (hLs : ∀ esL vsL esR vsR, R esL vsL esR vsR → ∀ i hs esL', StepE sig left restrL esL vsL (.rule i hs) esL' vsL →
      ∃ esR', SilentE sig right restrR vsR esR esR' ∧ R esL' vsL esR' vsR)
    (hRv : ∀ esL vsL esR vsR, R esL vsL esR vsR → ∀ l o esR' vsR', StepE sig right restrR esR vsR l esR' vsR' →
      Label.visible l = some o →
      ∃ esL' vsL', StepE sig left restrL esL vsL l esL' vsL' ∧ R esL' vsL' esR' vsR')
    (hRs : ∀ esL vsL esR vsR, R esL vsL esR vsR → ∀ i hs esR', StepE sig right restrR esR vsR (.rule i hs) esR' vsR →
      ∃ esL', SilentE sig left restrL vsL esL esL' ∧ R esL' vsL esR' vsR) :
    ObservationalEquivalence sig left restrL right restrR := by
  refine ⟨fun sL sR => ∃ esL esR, R esL sL.2 esR sR.2 ∧ sL.1 = build esL ∧ sR.1 = build esR,
    ⟨[], [], h0, rfl, rfl⟩, ?_, ?_⟩
  · rintro ⟨_, vsL⟩ ⟨_, vsR⟩ ⟨esL, esR, hR, rfl, rfl⟩
    constructor
    · rintro o sL' ⟨l, ⟨l', hl', hs⟩, hv⟩
      cases hl'
      obtain ⟨esL', hE, he⟩ := step_build' hd hs
      obtain ⟨esR', vsR', hE', hR'⟩ := hLv esL vsL esR vsR hR _ o esL' _ hE hv
      exact ⟨(build esR', vsR'), ⟨_, lts_step (step_of_stepE hd hE'), hv⟩, esL', esR', hR', he, rfl⟩
    · rintro sL' ⟨l, ⟨l', hl', hs⟩, hv⟩
      cases hl'
      obtain ⟨esL', hE, he⟩ := step_build' hd hs
      obtain ⟨i, hs', rfl⟩ := visible_none hv
      have hvs := hE.rule_vs
      rw [hvs] at hE
      obtain ⟨esR', hS, hR'⟩ := hLs esL vsL esR vsR hR i hs' esL' hE
      exact ⟨(build esR', vsR), silent_of_silentE hd hS, esL', esR', hvs ▸ hR', he, rfl⟩
  · rintro ⟨_, vsR⟩ ⟨_, vsL⟩ ⟨esL, esR, hR, rfl, rfl⟩
    constructor
    · rintro o sR' ⟨l, ⟨l', hl', hs⟩, hv⟩
      cases hl'
      obtain ⟨esR', hE, he⟩ := step_build' hd hs
      obtain ⟨esL', vsL', hE', hR'⟩ := hRv esL vsL esR vsR hR _ o esR' _ hE hv
      exact ⟨(build esL', vsL'), ⟨_, lts_step (step_of_stepE hd hE'), hv⟩, esL', esR', hR', rfl, he⟩
    · rintro sR' ⟨l, ⟨l', hl', hs⟩, hv⟩
      cases hl'
      obtain ⟨esR', hE, he⟩ := step_build' hd hs
      obtain ⟨i, hs', rfl⟩ := visible_none hv
      have hvs := hE.rule_vs
      rw [hvs] at hE
      obtain ⟨esL', hS, hR'⟩ := hRs esL vsL esR vsR hR i hs' esR' hE
      exact ⟨(build esL', vsL), silent_of_silentE hd hS, esL', esR', hvs ▸ hR', rfl, he⟩

end Kit

end Tamarin.Diff
