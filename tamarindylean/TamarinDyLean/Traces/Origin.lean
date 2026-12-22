/-
  Where entries come from (design document §14, item 6): invariants on stored facts and
  events, for all theories.

  In a reachable list of entries, every entry belongs to one step (`entry_origin`). So a
  stored fact `F(…)` is a conclusion of a successful rule step, at a known position after
  the step's event (`fact_origin`), and an `In(m)` follows the `isend` of `m`
  (`in_origin`). An event is a rule instance or an `isend` (`ev_origin`), and the facts
  that a rule instance reads are stored at its handles before it (`StepAt.prem`). Fresh
  values identify the step that generated them, because they carry its trace index
  (`freshValue_inj₂`).

  Proofs about a generated theory use these lemmas through `build_of_reachable`: every
  reachable trace is `build es` for a list `es` of `ReachableE`, and
  `actionAt_build` reads actions off `es`.
-/
import TamarinDyLean.Traces.L2

set_option linter.unusedSectionVars false

namespace Tamarin

open DY

section Origin

variable [Bytes.Def] [Bytes.Has Random.BytesPart.Functor]
variable {F A : Type} [DecidableEq F]
variable [ExecTrace.Def]
variable [ExecTrace.Has Network.TracePart.Exec] [ExecTrace.Has Random.TracePart.Exec]
variable [ExecTrace.Has (PersistentGlobalState.State.TracePart.Exec (LFact F))]
variable [ExecTrace.Has (ProtocolEvent.TracePart.Exec (RuleInstance A))]
variable [Trace.BaseAttackerKnows.Def] [Bytes.AttackerKnows.Def]
variable {rules : List (Rule F A)}

/-- The entries of one step after the entries `pre`. -/
inductive Seg (rules : List (Rule F A)) (pre : List (Entry F A)) : List (Entry F A) → Prop
  | rand (s : Nat) : Seg rules pre [.rnd s, .net (freshValue pre.length s)]
  | isend (m : Bytes) : m.AttackerKnows (build pre) → Seg rules pre [.ev (isendInst m), .st (.In m)]
  | rule (r : Rule F A) (hr : r ∈ rules) (σ : r.Vars) (hs : List Nat) : r.wf σ →
      Seg rules pre (stepEntries r σ hs pre)

/-- **Every entry belongs to a step.** -/
theorem entry_origin {es : List (Entry F A)} (h : ReachableE rules es) :
    ∀ {k : Nat}, k < es.length → ∃ pre seg post, es = pre ++ seg ++ post ∧ pre.length ≤ k ∧
      k < pre.length + seg.length ∧ ReachableE rules pre ∧ Seg rules pre seg := by
  induction h with
  | nil => intro k hk; simp at hk
  | rand es s hes ih =>
    intro k hk
    rcases Nat.lt_or_ge k es.length with hl | hl
    · obtain ⟨pre, seg, post, he, h1, h2, h3, h4⟩ := ih hl
      exact ⟨pre, seg, post ++ [.rnd s, .net (freshValue es.length s)], by rw [he]; simp, h1, h2, h3, h4⟩
    · exact ⟨es, _, [], by simp, hl, by simp at hk ⊢; omega, hes, .rand s⟩
  | isend es m hk' hes ih =>
    intro k hk
    rcases Nat.lt_or_ge k es.length with hl | hl
    · obtain ⟨pre, seg, post, he, h1, h2, h3, h4⟩ := ih hl
      exact ⟨pre, seg, post ++ [.ev (isendInst m), .st (.In m)], by rw [he]; simp, h1, h2, h3, h4⟩
    · exact ⟨es, _, [], by simp, hl, by simp at hk ⊢; omega, hes, .isend m hk'⟩
  | rule es j σ hs hwf hes ih =>
    intro k hk
    rcases Nat.lt_or_ge k es.length with hl | hl
    · obtain ⟨pre, seg, post, he, h1, h2, h3, h4⟩ := ih hl
      exact ⟨pre, seg, post ++ stepEntries (rules.get j) σ hs es, by rw [he]; simp, h1, h2, h3, h4⟩
    · exact ⟨es, _, [], by simp, hl, by simp at hk ⊢; omega, hes, .rule (rules.get j) (List.get_mem rules j) σ hs hwf⟩

/-- A successful step of rule `r` follows the entries `pre` in `es`: `pre` is reachable,
    the rule's precondition holds, its premises check against `pre`, and its entries come
    right after `pre`. -/
structure StepAt (rules : List (Rule F A)) (es pre : List (Entry F A)) (r : Rule F A)
    (σ : r.Vars) (hs : List Nat) : Prop where
  mem : r ∈ rules
  wf : r.wf σ
  reach : ReachableE rules pre
  checks : r.checksAt σ hs pre
  pfx : pre ++ r.okAt σ hs pre.length <+: es

/-- The entry at position `k` of `pre ++ seg ++ post`, inside `seg`. -/
theorem getElem?_mid {pre seg post : List (Entry F A)} {k : Nat} (h1 : pre.length ≤ k)
    (h2 : k < pre.length + seg.length) : (pre ++ seg ++ post)[k]? = seg[k - pre.length]? := by
  rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_right h1]

theorem getElem?_of_prefix {l l' : List (Entry F A)} (h : l <+: l') {k : Nat} (hk : k < l.length) :
    l'[k]? = l[k]? := by
  obtain ⟨t, rfl⟩ := h
  rw [List.getElem?_append_left hk]

section StepAt

variable {es pre : List (Entry F A)} {r : Rule F A} {σ : r.Vars} {hs : List Nat}

theorem StepAt.get (h : StepAt rules es pre r σ hs) {i : Nat} (hi : i < (r.okAt σ hs pre.length).length) :
    es[pre.length + i]? = (r.okAt σ hs pre.length)[i]? := by
  rw [getElem?_of_prefix h.pfx (by simp; omega), List.getElem?_append_right (by omega)]
  simp

/-- The step's event. -/
theorem StepAt.event (h : StepAt rules es pre r σ hs) :
    es[pre.length + r.nFresh]? = some (.ev (r.instAt σ hs pre.length)) := by
  rw [h.get (by simp [Rule.okAt, okEntries_length]; omega)]
  exact (okEntries_ev _ _).2 ⟨rfl, rfl⟩

/-- The step's conclusions. -/
theorem StepAt.conc (h : StepAt rules es pre r σ hs) (c : Nat)
    (hc : c < (r.concs σ (freshVec pre.length r.nFresh)).length) :
    es[pre.length + r.nFresh + 1 + c]? =
      some (.st (.user (r.concs σ (freshVec pre.length r.nFresh))[c])) := by
  have e : pre.length + r.nFresh + 1 + c = pre.length + (r.nFresh + 1 + c) := by omega
  rw [e, h.get (by simp only [Rule.okAt, okEntries_length]; omega)]
  exact okEntries_st c hc

/-- The facts that the step reads are stored at its handles, before it. -/
theorem StepAt.prem (h : StepAt rules es pre r σ hs) :
    ∀ q ∈ (r.prems σ (freshVec pre.length r.nFresh)).zip hs,
      q.2 < pre.length ∧ es[q.2]? = some (.st q.1.fact) := by
  intro q hq
  have hc := h.checks.2
  simp only [checkOK, List.all_eq_true, beq_iff_eq] at hc
  have h1 := hc q hq
  have hlt : q.2 < pre.length := by
    rcases Nat.lt_or_ge q.2 pre.length with hl | hl
    · exact hl
    · rw [List.getElem?_eq_none hl] at h1; simp at h1
  refine ⟨hlt, ?_⟩
  rw [getElem?_of_prefix h.pfx (by simp; omega), List.getElem?_append_left hlt]
  cases he : pre[q.2]? with
  | none => rw [he] at h1; simp at h1
  | some e => rw [he] at h1; cases e <;> simp [Entry.st?] at h1; rw [h1]

/-- The step's fresh values are random values at the indices right after `pre`. -/
theorem StepAt.fresh (_h : StepAt rules es pre r σ hs) (i : Nat) (hi : i < r.nFresh) :
    (freshVec pre.length r.nFresh)[i] = freshValue (pre.length + i) 32 :=
  freshVec_get _ _ i hi

/-- The step's random entries. -/
theorem StepAt.rnd (h : StepAt rules es pre r σ hs) {i : Nat} (hi : i < r.nFresh) :
    es[pre.length + i]? = some (.rnd 32) := by
  rw [h.get (by simp [Rule.okAt, okEntries_length]; omega)]
  simp [Rule.okAt, okEntries_getElem?, hi]

/-! ### Fresh values identify their step

  The `i`-th fresh value of a step after `pre` is `freshValue (pre.length + i) 32`, and
  `freshValue_inj₂` gives back the index `pre.length + i`. That index belongs to one
  successful step only, if the theory's rules have distinct names (`index_unique`): the
  step's random entries end at its event, and an event names its rule. An attacker's
  random value has another index (`index_ne_rand`). -/

/-- **A random index belongs to at most one successful step**, if the rules have distinct
    names. -/
theorem StepAt.index_unique (hnames : (rules.map Rule.name).Nodup)
    {pre' : List (Entry F A)} {r' : Rule F A} {σ' : r'.Vars} {hs' : List Nat}
    (h : StepAt rules es pre r σ hs) (h' : StepAt rules es pre' r' σ' hs')
    {i j : Nat} (hi : i < r.nFresh) (hj : j < r'.nFresh) (he : pre.length + i = pre'.length + j) :
    pre.length = pre'.length ∧ r = r' ∧ i = j := by
  have ev := h.event
  have ev' := h'.event
  rcases Nat.lt_trichotomy (pre.length + r.nFresh) (pre'.length + r'.nFresh) with hlt | heq | hgt
  · -- the first step's event would be a random entry of the second step
    have hr := h'.rnd (i := pre.length + r.nFresh - pre'.length) (by omega)
    rw [show pre'.length + (pre.length + r.nFresh - pre'.length) = pre.length + r.nFresh by omega, ev] at hr
    cases hr
  · rw [heq, ev'] at ev
    simp only [Option.some.injEq, Entry.ev.injEq] at ev
    have hname : r'.name = r.name := congrArg RuleInstance.rule ev
    obtain rfl := eq_of_nodup_map (f := Rule.name) hnames h'.mem h.mem hname
    exact ⟨by omega, rfl, by omega⟩
  · -- likewise, the other way around
    have hr := h.rnd (i := pre'.length + r'.nFresh - pre.length) (by omega)
    rw [show pre.length + (pre'.length + r'.nFresh - pre.length) = pre'.length + r'.nFresh by omega, ev'] at hr
    cases hr

/-- **Equal fresh values come from the same step**, if the rules have distinct names. -/
theorem StepAt.fresh_unique (hnames : (rules.map Rule.name).Nodup)
    {pre' : List (Entry F A)} {r' : Rule F A} {σ' : r'.Vars} {hs' : List Nat}
    (h : StepAt rules es pre r σ hs) (h' : StepAt rules es pre' r' σ' hs')
    {i j : Nat} (hi : i < r.nFresh) (hj : j < r'.nFresh)
    (he : freshValue (pre.length + i) 32 = freshValue (pre'.length + j) 32) :
    pre.length = pre'.length ∧ r = r' ∧ i = j :=
  h.index_unique hnames h' hi hj (freshValue_inj₂ he).1

/-- Fresh values of steps of differently named rules differ. -/
theorem StepAt.fresh_ne (hnames : (rules.map Rule.name).Nodup)
    {pre' : List (Entry F A)} {r' : Rule F A} {σ' : r'.Vars} {hs' : List Nat}
    (h : StepAt rules es pre r σ hs) (h' : StepAt rules es pre' r' σ' hs')
    {i j : Nat} (hi : i < r.nFresh) (hj : j < r'.nFresh) (hne : r.name ≠ r'.name) :
    freshValue (pre.length + i) 32 ≠ freshValue (pre'.length + j) 32 :=
  fun he => hne (congrArg Rule.name (h.fresh_unique hnames h' hi hj he).2.1)

/-- **A step's fresh value is not an attacker's random value.** -/
theorem StepAt.index_ne_rand (h : StepAt rules es pre r σ hs) {i : Nat} (hi : i < r.nFresh)
    {pre' : List (Entry F A)} {s : Nat} (h' : pre' ++ [.rnd s, .net (freshValue pre'.length s)] <+: es) :
    pre.length + i ≠ pre'.length := by
  intro he
  have hn : es[pre'.length + 1]? = some (.net (freshValue pre'.length s)) := by
    rw [getElem?_of_prefix h' (by simp)]; simp
  rcases Nat.lt_or_ge (i + 1) r.nFresh with hl | hl
  · rw [← he, show pre.length + i + 1 = pre.length + (i + 1) by omega, h.rnd hl] at hn
    cases hn
  · rw [← he, show pre.length + i + 1 = pre.length + r.nFresh by omega, h.event] at hn
    cases hn

theorem StepAt.fresh_ne_rand (h : StepAt rules es pre r σ hs) {i : Nat} (hi : i < r.nFresh)
    {pre' : List (Entry F A)} {s s' : Nat} (h' : pre' ++ [.rnd s, .net (freshValue pre'.length s)] <+: es) :
    freshValue (pre.length + i) s' ≠ freshValue pre'.length s :=
  fun he => h.index_ne_rand hi h' (freshValue_inj₂ he).1

/-- Two successful steps of the same rule at the same position are the same instance. -/
theorem StepAt.inst_eq (h : StepAt rules es pre r σ hs) {pre' : List (Entry F A)} {σ' : r.Vars}
    {hs' : List Nat} (h' : StepAt rules es pre' r σ' hs') (hp : pre.length = pre'.length) :
    r.instAt σ hs pre.length = r.instAt σ' hs' pre'.length := by
  have e := h.event
  have e' := h'.event
  rw [← hp] at e'
  rw [e] at e'
  simp only [Option.some.injEq, Entry.ev.injEq] at e'
  rw [← hp]; exact e'

/-- Two successful steps of the same rule at the same position store the same facts. -/
theorem StepAt.conc_eq (h : StepAt rules es pre r σ hs) {pre' : List (Entry F A)} {σ' : r.Vars}
    {hs' : List Nat} (h' : StepAt rules es pre' r σ' hs') (hp : pre.length = pre'.length) (c : Nat)
    (hc : c < (r.concs σ (freshVec pre.length r.nFresh)).length)
    (hc' : c < (r.concs σ' (freshVec pre'.length r.nFresh)).length) :
    (r.concs σ (freshVec pre.length r.nFresh))[c] = (r.concs σ' (freshVec pre'.length r.nFresh))[c] := by
  have e := h.conc c hc
  rw [show pre.length + r.nFresh + 1 + c = pre'.length + r.nFresh + 1 + c by omega, h'.conc c hc'] at e
  simp only [Option.some.injEq, Entry.st.injEq, LFact.user.injEq] at e
  exact e.symm

/-- **Two steps of one rule that consume the same handle at linear position `k` are one step**
    (D82): a linear trace consumes a handle once. -/
theorem StepAt.same_of_linear (hl : LinearE es) {pre' : List (Entry F A)} {σ' : r.Vars} {hs' : List Nat}
    (h1 : StepAt rules es pre r σ hs) (h2 : StepAt rules es pre' r σ' hs') {k u : Nat}
    (hk1 : (r.instAt σ hs pre.length).linear[k]? = some u)
    (hk2 : (r.instAt σ' hs' pre'.length).linear[k]? = some u) : pre.length = pre'.length := by
  obtain ⟨h, -⟩ := hl _ _ k k u _ _ h1.event h2.event hk1 hk2
  omega

/-- Entries at equal positions store equal facts (D82). -/
theorem entry_fact_eq {u u' : Nat} {f f' : F} (h : u = u') (hu : es[u]? = some (.st (.user f)))
    (hu' : es[u']? = some (.st (.user f'))) : f = f' := by
  subst h; rw [hu] at hu'; simpa using hu'

end StepAt

/-- From a rule segment that contains an event or a stored fact: the step succeeded. -/
theorem stepAt_of_seg {es pre post : List (Entry F A)} {r : Rule F A} (hr : r ∈ rules) {σ : r.Vars}
    {hs : List Nat} (hwf : r.wf σ) (hpre : ReachableE rules pre)
    (hes : es = pre ++ stepEntries r σ hs pre ++ post) {i : Nat}
    (hi : ∃ e, (stepEntries r σ hs pre)[i]? = some e ∧ ∀ s, e ≠ .rnd s) :
    StepAt rules es pre r σ hs ∧ stepEntries r σ hs pre = r.okAt σ hs pre.length := by
  rw [stepEntries_eq] at hes hi ⊢
  by_cases hc : r.checksAt σ hs pre
  · simp only [hc, ↓reduceIte] at hes hi ⊢
    exact ⟨⟨hr, hwf, hpre, hc, ⟨post, hes.symm⟩⟩, by trivial⟩
  · simp only [hc, ↓reduceIte] at hi
    obtain ⟨e, he, hne⟩ := hi
    exact absurd (List.mem_replicate.1 (List.mem_of_getElem? he)).2 (hne 32)

/-- **Stored facts come from successful rule steps.** A fact `f` stored at `k` is the
    `c`-th conclusion of a rule step whose event is at `k - c - 1`. -/
theorem fact_origin {es : List (Entry F A)} (h : ReachableE rules es) {k : Nat} {f : F}
    (hk : es[k]? = some (.st (.user f))) :
    ∃ (pre : List (Entry F A)) (r : Rule F A) (σ : r.Vars) (hs : List Nat) (c : Nat)
      (hc : c < (r.concs σ (freshVec pre.length r.nFresh)).length),
      StepAt rules es pre r σ hs ∧
        (r.concs σ (freshVec pre.length r.nFresh))[c] = f ∧
        k = pre.length + r.nFresh + 1 + c := by
  obtain ⟨pre, seg, post, rfl, h1, h2, hpre, hseg⟩ := entry_origin h (List.getElem?_eq_some_iff.1 hk).1
  rw [getElem?_mid h1 h2] at hk
  cases hseg with
  | rand s =>
    match hm : k - pre.length with
    | 0 | 1 | _ + 2 => rw [hm] at hk; simp at hk
  | isend m _ =>
    match hm : k - pre.length with
    | 0 | 1 | _ + 2 => rw [hm] at hk; simp at hk
  | rule r hr σ hs hwf =>
    obtain ⟨hstep, hok⟩ := stepAt_of_seg hr hwf hpre rfl ⟨_, hk, by simp⟩
    rw [hok] at hk
    simp only [Rule.okAt] at hk
    rw [okEntries_getElem?] at hk
    split at hk
    · simp at hk
    · split at hk
      · simp at hk
      · split at hk
        · next h3 h4 h5 =>
          let c := k - pre.length - (r.nFresh + 1)
          have hcl : c < (r.concs σ (freshVec pre.length r.nFresh)).length := by
            simp only [c]; omega
          refine ⟨pre, r, σ, hs, c, hcl, hstep, ?_, by simp only [c]; omega⟩
          rw [List.getElem?_eq_getElem hcl] at hk
          simpa using hk
        · cases ho : (r.outs σ (freshVec pre.length r.nFresh))[k - pre.length -
            (r.nFresh + 1 + (r.concs σ (freshVec pre.length r.nFresh)).length)]? <;>
            simp [ho] at hk

/-- `P` holds for every rule of the list: one conjunct per rule (the origin kit proves them one
    rule at a time, `fact_origin_rules`; D215). -/
def ForallRules (P : Rule F A → Prop) : List (Rule F A) → Prop
  | [] => True
  | r :: rs => P r ∧ ForallRules P rs

theorem ForallRules.mem {P : Rule F A → Prop} :
    {l : List (Rule F A)} → ForallRules P l → ∀ r ∈ l, P r
  | [], _, _, h => absurd h List.not_mem_nil
  | _ :: _, ⟨h1, h2⟩, _, h => by
    rcases List.mem_cons.1 h with rfl | h
    · exact h1
    · exact ForallRules.mem h2 _ h

/-- What the origin kit proves about rule `r` (D82, D215): every conclusion of every step of `r`,
    stored at its position, satisfies `O`. -/
abbrev ConcsOrigin (rules : List (Rule F A)) (es : List (Entry F A)) (O : Nat → F → Prop)
    (r : Rule F A) : Prop :=
  ∀ (pre : List (Entry F A)) (σ : r.Vars) (hs : List Nat) (c : Nat)
    (hc : c < (r.concs σ (freshVec pre.length r.nFresh)).length),
    StepAt rules es pre r σ hs →
      O (pre.length + r.nFresh + 1 + c) (r.concs σ (freshVec pre.length r.nFresh))[c]

/-- **Where stored facts come from, rule by rule** (D82, D215): if the conclusions of the steps
    of every rule satisfy `O` (`ConcsOrigin`, one conjunct per rule), every stored fact does. The
    origin kit proves its origin lemmas `origin_F` this way: one case analysis per rule, rather than
    one per fact and rule. -/
theorem fact_origin_rules {es : List (Entry F A)} {O : Nat → F → Prop}
    (hall : ForallRules (ConcsOrigin rules es O) rules) (h : ReachableE rules es) {k : Nat} {f : F}
    (hk : es[k]? = some (.st (.user f))) : O k f := by
  obtain ⟨pre, r, σ, hs, c, hc, hstep, rfl, rfl⟩ := fact_origin h hk
  exact ForallRules.mem hall r hstep.mem pre σ hs c hc hstep

/-- **Events are rule instances or `isend`s.** -/
theorem ev_origin {es : List (Entry F A)} (h : ReachableE rules es) {i : Nat} {ri : RuleInstance A}
    (hi : es[i]? = some (.ev ri)) :
    (∃ (pre : List (Entry F A)) (r : Rule F A) (σ : r.Vars) (hs : List Nat),
      StepAt rules es pre r σ hs ∧ i = pre.length + r.nFresh ∧
        ri = r.instAt σ hs pre.length) ∨
    (∃ (pre : List (Entry F A)) (m : Bytes), pre ++ [.ev (isendInst m), .st (.In m)] <+: es ∧
      i = pre.length ∧ ri = isendInst m ∧ m.AttackerKnows (build pre) ∧ ReachableE rules pre) := by
  obtain ⟨pre, seg, post, rfl, h1, h2, hpre, hseg⟩ := entry_origin h (List.getElem?_eq_some_iff.1 hi).1
  rw [getElem?_mid h1 h2] at hi
  cases hseg with
  | rand s =>
    match hm : i - pre.length with
    | 0 | 1 | _ + 2 => rw [hm] at hi; simp at hi
  | isend m hk =>
    match hm : i - pre.length with
    | 0 =>
      rw [hm] at hi
      simp only [List.getElem?_cons_zero, Option.some.injEq, Entry.ev.injEq] at hi
      exact .inr ⟨pre, m, ⟨post, by simp⟩, by omega, hi.symm, hk, hpre⟩
    | 1 | _ + 2 => rw [hm] at hi; simp at hi
  | rule r hr σ hs hwf =>
    obtain ⟨hstep, hok⟩ := stepAt_of_seg hr hwf hpre rfl ⟨_, hi, by simp⟩
    rw [hok] at hi
    simp only [Rule.okAt] at hi
    obtain ⟨e1, e2⟩ := (okEntries_ev _ ri).1 hi
    exact .inl ⟨pre, r, σ, hs, hstep, by omega, e2⟩

/-- **Events with an action of the theory are rule instances**, with that action among
    the rule's actions. -/
theorem user_action_origin {es : List (Entry F A)} (h : ReachableE rules es) {i : Nat}
    {ri : RuleInstance A} (hi : es[i]? = some (.ev ri)) {a : A} (ha : LAction.user a ∈ ri.actions) :
    ∃ (pre : List (Entry F A)) (r : Rule F A) (σ : r.Vars) (hs : List Nat),
      StepAt rules es pre r σ hs ∧ i = pre.length + r.nFresh ∧
        ri = r.instAt σ hs pre.length ∧
        a ∈ r.actions σ (freshVec pre.length r.nFresh) := by
  rcases ev_origin h hi with ⟨pre, r, σ, hs, hstep, hpos, rfl⟩ | ⟨pre, m, -, -, rfl, -, -⟩
  · refine ⟨pre, r, σ, hs, hstep, hpos, rfl, ?_⟩
    simp only [Rule.instAt, mkInstance, List.mem_map, LAction.user.injEq] at ha
    obtain ⟨b, hb, rfl⟩ := ha
    exact hb
  · simp [isendInst] at ha

/-- An `In(m)` fact is stored right after the `isend` of `m`. -/
theorem in_origin {es : List (Entry F A)} (h : ReachableE rules es) {k : Nat} {m : Bytes}
    (hk : es[k]? = some (.st (.In m))) :
    ∃ pre : List (Entry F A), pre ++ [.ev (isendInst m), .st (.In m)] <+: es ∧ k = pre.length + 1 ∧
      m.AttackerKnows (build pre) ∧ ReachableE rules pre := by
  obtain ⟨pre, seg, post, rfl, h1, h2, hpre, hseg⟩ := entry_origin h (List.getElem?_eq_some_iff.1 hk).1
  rw [getElem?_mid h1 h2] at hk
  cases hseg with
  | rand s =>
    match hm : k - pre.length with
    | 0 | 1 | _ + 2 => rw [hm] at hk; simp at hk
  | isend m' hkn =>
    match hm : k - pre.length with
    | 0 => rw [hm] at hk; simp at hk
    | 1 =>
      rw [hm] at hk
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq, Entry.st.injEq,
        LFact.In.injEq] at hk
      subst hk
      exact ⟨pre, ⟨post, by simp⟩, by omega, hkn, hpre⟩
    | _ + 2 => rw [hm] at hk; simp at hk
  | rule r hr σ hs hwf =>
    obtain ⟨-, hok⟩ := stepAt_of_seg (es := pre ++ stepEntries r σ hs pre ++ post) (post := post)
      hr hwf hpre rfl ⟨_, hk, by simp⟩
    rw [hok] at hk
    simp only [Rule.okAt] at hk
    rw [okEntries_getElem?] at hk
    split at hk
    · simp at hk
    · split at hk
      · simp at hk
      · split at hk
        · cases hc : (r.concs σ (freshVec pre.length r.nFresh))[k - pre.length -
            (r.nFresh + 1)]? <;> simp [hc] at hk
        · cases ho : (r.outs σ (freshVec pre.length r.nFresh))[k - pre.length -
            (r.nFresh + 1 + (r.concs σ (freshVec pre.length r.nFresh)).length)]? <;>
            simp [ho] at hk

/-- Actions on a trace built from entries. -/
theorem actionAt_build (hd : TraceDisjoint F A) (es : List (Entry F A)) (i : Nat) (a : LAction A) :
    ActionAt (build es) i a ↔ ∃ ri, es[i]? = some (.ev ri) ∧ a ∈ ri.actions := by
  simp only [ActionAt, eventLoggedAt_build hd]

/-- **`K(m)` is logged by an `isend` of `m`**, which the attacker knew before. -/
theorem k_origin (hd : TraceDisjoint F A) {es : List (Entry F A)} (h : ReachableE rules es) {j : Nat}
    {m : Bytes} (hj : ActionAt (build es) j (LAction.K m : LAction A)) :
    ∃ pre : List (Entry F A), pre ++ [.ev (isendInst m), .st (.In m)] <+: es ∧ j = pre.length ∧
      m.AttackerKnows (build pre) ∧ ReachableE rules pre := by
  obtain ⟨ri, hri, hmem⟩ := (actionAt_build hd es j _).1 hj
  rcases ev_origin h hri with ⟨pre, r, σ, hs, -, -, rfl⟩ | ⟨pre, m', hpfx, rfl, rfl, hk, hpre⟩
  · simp [Rule.instAt, mkInstance] at hmem
  · simp only [isendInst, List.mem_singleton, LAction.K.injEq] at hmem
    subst hmem
    exact ⟨pre, hpfx, rfl, hk, hpre⟩

/-- **The siblings of a logged action**: an action logged at `i` is an action of an instance of a
    rule of the theory (at the trace position `b + nFresh`, after its fresh values), and all that
    instance's actions are logged at `i`. -/
theorem action_siblings (hd : TraceDisjoint F A) {tr : ExecTrace} (hr : tr.Reachable (theoryTransition rules))
    {i : Nat} {a : A} (h : ActionAt tr i (LAction.user a)) :
    ∃ (r : Rule F A) (σ : r.Vars) (b : Nat), r ∈ rules ∧ i = b + r.nFresh ∧
      a ∈ r.actions σ (freshVec b r.nFresh) ∧
      ∀ c ∈ r.actions σ (freshVec b r.nFresh), ActionAt tr i (LAction.user c) := by
  obtain ⟨es, rfl, hes⟩ := build_of_reachable hd hr
  obtain ⟨ri, hri, hmem⟩ := (actionAt_build hd es i _).1 h
  obtain ⟨pre, r, σ, hs, hstep, hpos, rfl, hact⟩ := user_action_origin hes hri hmem
  refine ⟨r, σ, pre.length, hstep.mem, hpos, hact, fun c hc => (actionAt_build hd es i _).2 ⟨_, hri, ?_⟩⟩
  simp [Rule.instAt, mkInstance, hc]

/-- **Sent messages are the attacker's random values or outputs of rule steps.** -/
theorem net_origin {es : List (Entry F A)} (h : ReachableE rules es) {n : Nat} {m : Bytes}
    (hn : es[n]? = some (.net m)) :
    (∃ (pre : List (Entry F A)) (s : Nat), pre ++ [.rnd s, .net (freshValue pre.length s)] <+: es ∧
      n = pre.length + 1 ∧ m = freshValue pre.length s) ∨
    (∃ (pre : List (Entry F A)) (r : Rule F A) (σ : r.Vars) (hs : List Nat) (o : Nat)
      (ho : o < (r.outs σ (freshVec pre.length r.nFresh)).length),
      StepAt rules es pre r σ hs ∧ (r.outs σ (freshVec pre.length r.nFresh))[o] = m ∧
        n = pre.length + r.nFresh + 1 + (r.concs σ (freshVec pre.length r.nFresh)).length + o) := by
  obtain ⟨pre, seg, post, rfl, h1, h2, hpre, hseg⟩ := entry_origin h (List.getElem?_eq_some_iff.1 hn).1
  rw [getElem?_mid h1 h2] at hn
  cases hseg with
  | rand s =>
    match hm : n - pre.length with
    | 0 => rw [hm] at hn; simp at hn
    | 1 =>
      rw [hm] at hn
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq, Entry.net.injEq] at hn
      exact .inl ⟨pre, s, ⟨post, by simp⟩, by omega, hn.symm⟩
    | _ + 2 => rw [hm] at hn; simp at hn
  | isend m' _ =>
    match hm : n - pre.length with
    | 0 | 1 | _ + 2 => rw [hm] at hn; simp at hn
  | rule r hr σ hs hwf =>
    obtain ⟨hstep, hok⟩ := stepAt_of_seg hr hwf hpre rfl ⟨_, hn, by simp⟩
    rw [hok] at hn
    simp only [Rule.okAt] at hn
    rw [okEntries_getElem?] at hn
    split at hn
    · simp at hn
    · split at hn
      · simp at hn
      · split at hn
        · cases hc : (r.concs σ (freshVec pre.length r.nFresh))[n - pre.length - (r.nFresh + 1)]? <;>
            simp [hc] at hn
        · next h3 h4 h5 =>
          let o := n - pre.length - (r.nFresh + 1 + (r.concs σ (freshVec pre.length r.nFresh)).length)
          cases ho : (r.outs σ (freshVec pre.length r.nFresh))[o]? with
          | none => simp only [o] at ho; simp [ho] at hn
          | some m' =>
            simp only [o] at ho
            simp only [ho, Option.map_some, Option.some.injEq, Entry.net.injEq] at hn
            obtain ⟨hol, hoe⟩ := List.getElem?_eq_some_iff.1 ho
            refine .inr ⟨pre, r, σ, hs, _, hol, hstep, by rw [hoe, hn], ?_⟩
            have : n - pre.length < (r.okAt σ hs pre.length).length := by
              have := h2; rw [hok] at this; omega
            simp only [Rule.okAt, okEntries_length] at this
            omega

end Origin

/-! ### Chains of a linear token (design document §16)

A token (a linear fact, such as Tamarin's `A(x)` in a loop) is stored once initially, at `t0`, and
otherwise by a loop step `e` (at position `e + 1`) that consumed an earlier token; every token is
consumed by at most one step. Then the tokens form one chain: of two tokens, the earlier one was
consumed by a loop step before the later one was stored. -/

/-- **The order of a token chain.** `cons e t`: step `e` consumes the token at `t`; `loop e t`:
    the loop step `e` consumes the token at `t` and stores one at `e + 1`. -/
theorem chain_order {tok : Nat → Prop} {cons loop : Nat → Nat → Prop} {t0 : Nat}
    (hloop : ∀ e t, loop e t → cons e t ∧ t < e ∧ tok t)
    (horig : ∀ t, tok t → t = t0 ∨ ∃ e t', loop e t' ∧ t = e + 1)
    (hfirst : ∀ t, tok t → t0 ≤ t)
    (huniq : ∀ e e' t, cons e t → cons e' t → e = e') :
    ∀ t2 t1, tok t1 → tok t2 → t1 < t2 → ∃ e, loop e t1 ∧ e < t2 := by
  intro t2
  refine Nat.strongRecOn (motive := fun t2 => ∀ t1, tok t1 → tok t2 → t1 < t2 → ∃ e, loop e t1 ∧ e < t2) t2 ?_
  intro t2 ih t1 h1 h2 hlt
  rcases horig t2 h2 with rfl | ⟨e2, t3, hl3, rfl⟩
  · exact absurd (hfirst t1 h1) (by omega)
  · obtain ⟨hc3, hlt3, ht3⟩ := hloop e2 t3 hl3
    rcases Nat.lt_trichotomy t1 t3 with h | rfl | h
    · obtain ⟨e, he, hlt'⟩ := ih t3 (by omega) t1 h1 ht3 h
      exact ⟨e, he, by omega⟩
    · exact ⟨e2, hl3, by omega⟩
    · obtain ⟨e', he', hlt'⟩ := ih t1 hlt t3 ht3 h1 h
      obtain rfl := huniq _ _ _ (hloop e' t3 he').1 hc3
      omega

end Tamarin
