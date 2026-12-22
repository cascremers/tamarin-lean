/-
  Proof traces for the theories of the generic model (design document §16, step 2).

  Bob DyLean proves that every reachable trace has a proof trace that satisfies the trace
  invariant (`Trace.invariant_of_reachable`), from a Hoare triple for each step of the
  transition system. This file gives these triples for a generated theory:
  * the protocol states the invariants of its user facts (`FactInv`) and of its actions
    (`ActInv`); an `In(m)` fact and a `K(m)` action ask that `m` is publishable;
  * `isend` keeps the invariant, as the attacker knows only publishable values;
  * a rule step keeps it if the rule satisfies its obligation (`Rule.step_tripleG`): with labels
    and usages chosen for its fresh values (`L`), and given the invariants of its premises, its
    event satisfies the actions' invariants, and, once the event is logged, its conclusions
    satisfy the facts' invariants and its outputs are publishable.
  `reachable_invariant…` assemble them: a rule obligation per rule gives the invariant on every
  reachable trace.

  ## What a protocol proof has to discharge

  One obligation per rule of the theory, in one of the forms below, and then the theorem of that
  form. The step of a rule (`Rule.step`, `Semantics/Model.lean`) generates the fresh values, reads
  the premises, logs the event, stores the conclusions and sends the outputs, in this order; the
  forms differ in how much of this the proof of the obligation may assume. From `RuleInv` to
  `RuleInvS`, each form adds one assumption to the form above it (so it is easier to prove, and an
  obligation in one form is one in every form below it: `RuleInv.toF`, `RuleInvF.toU`,
  `RuleInvU.toP`, `RuleInvP.toS`); `RuleInvR` adds one to `RuleInvP` (`RuleInvP.toR`).

  form           module        the obligation may also assume          a protocol proof needs it when    then apply
  -------------  ------------  --------------------------------------  --------------------------------  -------------------------
  `RuleInv`      `TraceInv`    (the base form; the usage of a fresh    labels and invariants name only   `reachable_invariant'`
                               value is fixed by its position)         the rule's variables
  `RuleInvF`     `TraceInv`    the `Fr` values are fresh atoms,        it uses that fresh values are     `reachable_invariantF`
                               namely `freshAt` of the positions       unique to their rule instance,
                               before the event; the event is logged   or the position of the event
                               at the length of the trace (D60, D62)
  `RuleInvU`     `TraceInvU`   the usage of a fresh value may depend   a key's usage names the key       `reachable_invariantU`
                               on the value                            itself (`keyUsage k` for
                                                                       `!Key(k)`)
  `RuleInvP`     `TraceInvP`   each premise's fact is the entry        a label names a stored fact that  `reachable_invariantP`
                               stored at its handle (D81)              the step read and that no action
                                                                       records
  `RuleInvS`     `TraceInvS`   the outputs are checked once the        the label of an output names the  `reachable_invariantS`
                               conclusions are stored (D218)           state fact that the same step
                                                                       stores
  `RuleInvR P`   `Restricted`  as `RuleInvP`, and a prefix-closed      the invariant holds only on       `invariant_of_restricted`
                               property `P` of the trace once the      traces with a restriction, e.g.
                               event is logged (D152)                  SAPIC's `set_in`
  `RuleInvG P`   `TraceInv`    all of the above                        (the general form: the triple of  `reachable_invariantG`
                                                                       a rule step is proven once, for
                                                                       it)

  `RuleInvG` is the form for which the triple of a rule step is proven (`Rule.step_tripleG`); every
  other form embeds into it (`RuleInvF.toG`, `RuleInvU.toG`, `RuleInvP.toG`, `RuleInvS.toG`,
  `RuleInvR.toG`), and the theorems of the other forms follow from `reachable_invariantG`
  (`reachable_invariantR` in `Restricted.lean` from `Rule.step_tripleG`).
-/
import TamarinDyLean.ProtocolProofs.Labels
import TamarinDyLean.Semantics.Model

set_option linter.unusedSectionVars false

namespace Tamarin

open DY

/-! ## Weakest preconditions of `Traceful` -/

section WP

variable [ExecTrace.Def] [ProofTrace.Def] [Trace.Invariant.Def]

theorem wp_pure {α : Type} (x : α) {post : α → ProofTrace → Prop} {tr : ProofTrace}
    (hinv : tr.Invariant) (h : post x tr) : WP.wp (pure x : Traceful α) post tr := by
  simp only [WP.wp, Traceful.run_pure]
  exact ⟨tr, h, hinv, rfl, Trace.le_refl tr⟩

theorem wp_bind {α β : Type} {x : Traceful α} {f : α → Traceful β} {pre_x : ProofTrace → Prop}
    {post_x : α → ProofTrace → Prop} {post : β → ProofTrace → Prop}
    (hx : Triple x pre_x post_x) {tr : ProofTrace} (hinv : tr.Invariant) (hpre : pre_x tr)
    (hnext : ∀ tr_mid a, post_x a tr_mid → tr_mid.Invariant → tr ≤ tr_mid → WP.wp (f a) post tr_mid) :
    WP.wp (x >>= f) post tr := by
  have := hx tr hpre hinv
  simp_all only [WP.wp, Traceful.run_bind]
  grind [Trace.le_trans]

theorem wp_mono {α : Type} {x : Traceful α} {post1 post2 : α → ProofTrace → Prop} {tr : ProofTrace}
    (hw : WP.wp x post1 tr) (h : ∀ a tr', tr ≤ tr' → post1 a tr' → post2 a tr') : WP.wp x post2 tr := by
  simp only [WP.wp] at hw ⊢
  obtain ⟨tr', h1, h2, h3, h4⟩ := hw
  refine ⟨tr', ?_, h2, h3, h4⟩
  split at h1
  · trivial
  · exact h _ _ h4 h1

theorem guard_triple {c : Prop} [Decidable c] :
    Triple (guard c : Traceful Unit) (fun _ => True) (fun _ _ => c) := by
  intro tr _ hinv
  by_cases hc : c
  · have : (guard c : Traceful Unit) = pure () := by simp [guard, hc]
    rw [this]; exact wp_pure () hinv hc
  · have : (guard c : Traceful Unit) = failure := by simp [guard, hc]
    simp only [this, WP.wp, Traceful.run_failure]
    exact ⟨tr, trivial, hinv, rfl, Trace.le_refl tr⟩

/-- The trace that a program leaves is at least the one that its first part leaves. -/
theorem run_bind_le {α β : Type} (x : Traceful α) (f : α → Traceful β) (t : ExecTrace) :
    (x.run t).snd.val ≤ ((x >>= f).run t).snd.val := by
  rw [Traceful.run_bind]
  rcases hx : x.run t with ⟨o, t', ht'⟩
  cases o with
  | none => exact Trace.le_refl _
  | some a => exact ((f a).run t').snd.property

/-- `wp_bind`, where the continuation also learns `Q` of the trace that it leaves, given `Q` of the
    trace that the whole program leaves. -/
theorem wp_bind_fin {α β : Type} {x : Traceful α} {f : α → Traceful β} {pre_x : ProofTrace → Prop}
    {post_x : α → ProofTrace → Prop} {post : β → ProofTrace → Prop} {Q : ExecTrace → Prop}
    (hx : Triple x pre_x post_x) {tr : ProofTrace} (hinv : tr.Invariant) (hpre : pre_x tr)
    (hQ : Q ((x >>= f).run tr.erase).snd.val)
    (hnext : ∀ tr_mid a, post_x a tr_mid → tr_mid.Invariant → tr ≤ tr_mid →
      Q ((f a).run tr_mid.erase).snd.val → WP.wp (f a) post tr_mid) :
    WP.wp (x >>= f) post tr := by
  have hw := hx tr hpre hinv
  simp only [WP.wp] at hw ⊢
  rw [Traceful.run_bind] at hQ ⊢
  obtain ⟨⟨o, t, ht⟩, hrun⟩ : ∃ p, x.run tr.erase = p := ⟨_, rfl⟩
  rw [hrun] at hw hQ ⊢
  cases o with
  | none => simpa using hw
  | some a =>
    simp only at hw hQ ⊢
    obtain ⟨tr', hpost, hinv', he, hle⟩ := hw
    subst he
    have hn := hnext tr' a hpost hinv' hle hQ
    simp only [WP.wp] at hn
    obtain ⟨⟨o2, t2, ht2⟩, hrun2⟩ : ∃ p, (f a).run tr'.erase = p := ⟨_, rfl⟩
    rw [hrun2] at hn ⊢
    simp only at hn ⊢
    obtain ⟨tr'', h1, h2, h3, h4⟩ := hn
    exact ⟨tr'', h1, h2, h3, Trace.le_trans _ _ _ hle h4⟩

theorem hoareTriple_weaken {α : Type} {x : Traceful α} {pre pre' : ProofTrace → Prop} {post : α → ProofTrace → Prop}
    (h : Triple x pre post) (hw : ∀ tr, pre' tr → pre tr) : Triple x pre' post :=
  fun tr hp hinv => h tr (hw tr hp) hinv

end WP

/-! ## Prefix-closed properties of traces -/

section PrefixClosed

variable [ExecTrace.Def]

/-- A property of traces that holds on every prefix of a trace on which it holds: a safety
    property, such as a restriction that is decided when its action is logged. -/
def PrefixClosed (P : ExecTrace → Prop) : Prop := ∀ tr1 tr2 : ExecTrace, tr1 ≤ tr2 → P tr2 → P tr1

theorem PrefixClosed.and {P Q : ExecTrace → Prop} (hP : PrefixClosed P) (hQ : PrefixClosed Q) :
    PrefixClosed (fun tr => P tr ∧ Q tr) :=
  fun tr1 tr2 hle h => ⟨hP tr1 tr2 hle h.1, hQ tr1 tr2 hle h.2⟩

theorem PrefixClosed.true : PrefixClosed (fun _ => True) := fun _ _ _ _ => trivial

end PrefixClosed

/-! ## The protocol's invariants of facts and actions -/

section Invariants

variable [Bytes.Def] [ExecTrace.Def] [ProofTrace.Def] [Bytes.Invariants.Def] [Bytes.Invariants.Lawful]

/-- The invariant of the theory's user facts, kept on later traces. -/
class FactInv (F : Type) where
  inv : F → ProofTrace → Prop
  inv_later : ∀ f (tr1 tr2 : ProofTrace), tr1 ≤ tr2 → inv f tr1 → inv f tr2

/-- The invariant of the theory's user actions, at the trace where they are logged. It sees
    the other actions of its rule instance: Tamarin's restrictions, such as an equality
    check `Eq(x, y)`, filter traces rather than steps, so an invariant may hold only on
    condition that a sibling action passes its check (design document §16). -/
class ActInv (A : Type) where
  inv : A → List (LAction A) → ProofTrace → Prop

/-- Stored facts: `In(m)` has a publishable `m`. -/
instance factStateInv {F : Type} [FactInv F] : PersistentGlobalState.GlobalStateInv (LFact F) where
  Invariant st tr := match st with
    | .In m => m.Publishable tr
    | .user f => FactInv.inv f tr
  invariant_mono := by
    intro st tr1 tr2 hle h
    cases st with
    | In m => exact Bytes.Publishable.mono_fast m tr1 tr2 hle h
    | user f => exact FactInv.inv_later f tr1 tr2 hle h

/-- Logged events: every action satisfies its invariant; `K(m)` has a publishable `m`. -/
instance eventInv {A : Type} [ActInv A] : ProtocolEvent.EventInv (RuleInstance A) where
  Invariant tr ri := ∀ a ∈ ri.actions, match a with
    | .K m => m.Publishable tr
    | .user a => ActInv.inv a ri.actions tr

theorem stateInv_user {F : Type} [FactInv F] (f : F) (tr : ProofTrace) :
    PersistentGlobalState.GlobalStateInv.Invariant (LFact.user f) tr ↔ FactInv.inv f tr := Iff.rfl

theorem stateInv_In {F : Type} [FactInv F] (m : Bytes) (tr : ProofTrace) :
    PersistentGlobalState.GlobalStateInv.Invariant (LFact.In m : LFact F) tr ↔ m.Publishable tr := Iff.rfl

theorem eventInv_mkInstance {F A : Type} [ActInv A] {n : String} {acts : List A} {ps : List (Prem F)}
    {hs : List Nat} {tr : ProofTrace} :
    ProtocolEvent.EventInv.Invariant tr (mkInstance n acts ps hs) ↔
      ∀ a ∈ acts, ActInv.inv a (acts.map LAction.user) tr := by
  simp [ProtocolEvent.EventInv.Invariant, mkInstance]

end Invariants

section Logged

variable [Bytes.Def] {F A : Type} [ExecTrace.Def] [ExecTrace.Has (ProtocolEvent.TracePart.Exec (RuleInstance A))]

/-- An action of a logged rule instance. -/
theorem actionAt_of_logged {tr : ExecTrace} {n : String} {acts : List A} {ps : List (Prem F)}
    {hs : List Nat} (h : tr.EventLogged (mkInstance n acts ps hs)) {a : A} (ha : a ∈ acts) :
    ∃ i, ActionAt tr i (LAction.user a) := by
  obtain ⟨i, hi⟩ := h
  exact ⟨i, _, hi, by simp [mkInstance, ha]⟩

/-- An action of an instance logged at `i` is at `i`. -/
theorem actionAt_of_loggedAt {tr : ExecTrace} {n : String} {acts : List A} {ps : List (Prem F)}
    {hs : List Nat} {i : Nat} (h : tr.EventLoggedAt (mkInstance n acts ps hs) i) {a : A} (ha : a ∈ acts) :
    ActionAt tr i (LAction.user a) :=
  ⟨_, h, by simp [mkInstance, ha]⟩

/-- All actions of a logged instance are at its index. -/
theorem actionsAt_of_logged {tr : ExecTrace} {n : String} {acts : List A} {ps : List (Prem F)}
    {hs : List Nat} (h : tr.EventLogged (mkInstance n acts ps hs)) :
    ∃ i, ∀ a ∈ acts, ActionAt tr i (LAction.user a) := by
  obtain ⟨i, hi⟩ := h
  exact ⟨i, fun a ha => ⟨_, hi, by simp [mkInstance, ha]⟩⟩

/-- One rule instance is logged at an index: two actions at `i` belong to the same instance. -/
theorem eventLoggedAt_unique {tr : ExecTrace} {ri ri' : RuleInstance A} {i : Nat}
    (h : tr.EventLoggedAt ri i) (h' : tr.EventLoggedAt ri' i) : ri = ri' := by
  simp only [Trace.EventLoggedAt] at h h'
  rw [h] at h'
  simpa using h'

/-- Actions stay on later traces. -/
theorem actionAt_later {tr1 tr2 : ExecTrace} (hle : tr1 ≤ tr2) {i : Nat} {a : LAction A}
    (h : ActionAt tr1 i a) : ActionAt tr2 i a := by
  obtain ⟨ri, hri, hm⟩ := h
  exact ⟨ri, Trace.EventLoggedAt.mono ri i tr1 tr2 hle hri, hm⟩

/-- Actions on the prefix before `i` are actions before `i`. -/
theorem actionAt_prefix {tr : ExecTrace} {i j : Nat} {a : LAction A}
    (h : ActionAt (tr.prefix i) j a) : j < i ∧ ActionAt tr j a := by
  obtain ⟨ri, hri, hm⟩ := h
  have hlt := Trace.lt_length_of_eventLoggedAt ri j _ hri
  rw [Trace.length_prefix] at hlt
  exact ⟨by omega, ri, Trace.EventLoggedAt.mono ri j _ _ (Trace.prefix_le tr i) hri, hm⟩

end Logged

section Stored

variable [Bytes.Def] {F : Type} [ExecTrace.Def]
variable [ExecTrace.Has (PersistentGlobalState.State.TracePart.Exec (LFact F))]

/-- The fact `f` is stored in `tr`. -/
def Stored (tr : ExecTrace) (f : F) : Prop := ∃ i, (tr.at? i : Option (StE F)) = some ⟨LFact.user f⟩

theorem Stored.later {tr1 tr2 : ExecTrace} (hle : tr1 ≤ tr2) {f : F} (h : Stored tr1 f) : Stored tr2 f := by
  obtain ⟨i, hi⟩ := h
  have := Trace.at?.mono (EntryT := StE F) tr1 tr2 i hle
  rw [hi] at this
  exact ⟨i, this⟩

end Stored

section Values

variable [Bytes.Def] [ExecTrace.Def] [ProofTrace.Def] [Bytes.Invariants.Def] [Bytes.Invariants.Lawful]

/-- A value's invariant, label and usage stay on later traces. -/
theorem lift3 {l : Bytes} {L : Label} {u : Usage} {tr1 tr2 : ProofTrace} (hle : tr1 ≤ tr2)
    (h : l.Invariant tr1 ∧ l.label tr1 = L ∧ l.HasUsage u tr1) :
    l.Invariant tr2 ∧ l.label tr2 = L ∧ l.HasUsage u tr2 := by
  obtain ⟨hi, hl, hu⟩ := h
  have hwf := Bytes.wellFormed_of_invariant l tr1 hi
  exact ⟨Bytes.Invariant.mono_fast l tr1 tr2 hle hi, by rw [← Bytes.label.mono l tr1 tr2 hle hwf]; exact hl,
    Bytes.HasUsage.mono l u tr1 tr2 hwf hle hu⟩

omit [Bytes.Def] [Bytes.Invariants.Def] [Bytes.Invariants.Lawful] [ProofTrace.Def] in
/-- A label that flows to `pub` is corrupt now. -/
theorem corrupt_of_canFlow {l : Label} {tr : ExecTrace} (h : l.CanFlow Label.pub tr) : l.IsCorrupt tr :=
  h tr (Trace.le_refl tr) (Label.isCorrupt_pub tr)

omit [Bytes.Def] [Bytes.Invariants.Def] [Bytes.Invariants.Lawful] [ProofTrace.Def] in
/-- A secret label does not flow to `pub`. -/
theorem secret_not_pub {tr : ExecTrace} (h : Label.CanFlow Label.secret Label.pub tr) : False :=
  Label.not_isCorrupt_secret tr (corrupt_of_canFlow h)

end Values

/-! ## Hoare triples of the steps -/

section Steps

variable [Bytes.Def] [Bytes.Has Random.BytesPart.Functor]
variable {F A : Type} [DecidableEq F]
variable [ExecTrace.Def]
variable [ExecTrace.Has Network.TracePart.Exec] [ExecTrace.Has Random.TracePart.Exec]
variable [ExecTrace.Has (PersistentGlobalState.State.TracePart.Exec (LFact F))]
variable [ExecTrace.Has (ProtocolEvent.TracePart.Exec (RuleInstance A))]
variable [ProofTrace.Def] [Bytes.Invariants.Def] [Bytes.Invariants.Lawful] [Trace.Invariant.Def]
variable [FactInv F] [ActInv A]
variable [ProofTrace.Has Network.TracePart.Proof] [Trace.Invariant.Has Network.TracePart.Proof]
variable [ProofTrace.Has Random.TracePart.Proof] [Trace.Invariant.Has Random.TracePart.Proof]
variable [ProofTrace.Has (PersistentGlobalState.State.TracePart.Proof (LFact F))]
variable [Trace.Invariant.Has (PersistentGlobalState.State.TracePart.Proof (LFact F))]
variable [ProofTrace.Has (ProtocolEvent.TracePart.Proof (RuleInstance A))]
variable [Trace.Invariant.Has (ProtocolEvent.TracePart.Proof (RuleInstance A))]
variable [Bytes.Invariants.Has Random.BytesPart.invariants]

theorem sendAll_triple : ∀ ms : List Bytes,
    Triple (sendAll ms) (fun tr => ∀ m ∈ ms, m.Publishable tr) (fun _ _ => True)
  | [] => fun _ _ hinv => by unfold sendAll; exact wp_pure () hinv trivial
  | m :: ms => fun tr hpre hinv => by
    unfold sendAll
    refine wp_bind (Network.sendMessage.proof m).pf hinv (hpre m (by simp)) ?_
    intro tr' _ _ hinv' hle
    exact sendAll_triple ms tr'
      (fun m' hm' => Bytes.Publishable.mono_fast m' tr tr' hle (hpre m' (by simp [hm']))) hinv'

/-- The fresh value generated when the trace has length `t` (D62): DyLean's random value of
    size 32 with timestamp `t`. -/
def freshAt (t : Nat) : Bytes := BytesView.pack ({ timestamp := t, size := 32 } : Random.BytesPart.Functor Bytes)

theorem isFresh_freshAt (t : Nat) : isFresh (freshAt t) = true := by
  simp [isFresh, freshAt, BytesView.view?_pack]

/-- Fresh values generated at different times differ (D62). -/
theorem freshAt_inj {t1 t2 : Nat} (h : freshAt t1 = freshAt t2) : t1 = t2 := by
  have := congrArg (fun b => b.view? Random.BytesPart.Functor) h
  simp only [freshAt, BytesView.view?_pack, Option.some.injEq, Random.BytesPart.Functor.mk.injEq] at this
  exact this.1

/-- **A fresh value exists only after its generation** (D67): it is well-formed only on traces
    longer than its timestamp (DyLean's random values are well-formed when the trace has their
    entry). -/
theorem freshAt_wellFormed {t : Nat} {tr : ProofTrace} (h : (freshAt t).WellFormed tr) : t < tr.length := by
  simp only [freshAt, Bytes.wellFormed_pack, Random.BytesPart.invariants] at h
  obtain ⟨_, _, h⟩ := h
  rw [Trace.at?_eq_some_iff] at h
  exact h.1

/-- A triple, with what the program returns and the trace it leaves, from its run; the
    precondition fixes the length `L` of the trace it starts from (D62). -/
theorem triple_run {α : Type} {x : Traceful α} {pre : ProofTrace → Prop} {post : α → ProofTrace → Prop}
    (hx : Triple x pre post) (Q : Nat → α → ExecTrace → Prop)
    (hq : ∀ (tr : ExecTrace) a, (x.run tr).1 = some a → Q tr.length a (x.run tr).2.1) (L : Nat) :
    Triple x (fun tr => pre tr ∧ tr.length = L) (fun a tr => post a tr ∧ Q L a tr.erase) := by
  intro tr ⟨hpre, hL⟩ hinv
  have hw := hx tr hpre hinv
  simp only [WP.wp] at hw ⊢
  obtain ⟨tr', h1, h2, h3, h4⟩ := hw
  refine ⟨tr', ?_, h2, h3, h4⟩
  revert h1
  cases hr : (x.run tr.erase).1 with
  | none => intro _; trivial
  | some a =>
    intro h1
    refine ⟨h1, ?_⟩
    have := hq tr.erase a hr
    rw [Trace.length_erase, hL, h3] at this
    exact this

/-- A generated random value is the fresh value of the current length (D60, D62). -/
theorem genRand_run (tr : ExecTrace) (a : Bytes) (h : ((Random.genRand 32).run tr).1 = some a) :
    a = freshAt tr.length ∧ ((Random.genRand 32).run tr).2.1.length = tr.length + 1 := by
  simp only [Random.genRand, Traceful.run_bind, Traceful.run_pure, appendEntry, Traceful.run_mk] at h ⊢
  cases h
  refine ⟨by with_unfolding_all rfl, ?_⟩
  simp [Trace.append, Trace.length]

/-- `storeGlobalState f` stores `f` at the current length. -/
theorem storeGlobalState_run (f : LFact F) (tr : ExecTrace) :
    ((((PersistentGlobalState.storeGlobalState f : Traceful Nat).run tr).2.1).at? tr.length : Option (StE F)) =
      some ⟨f⟩ := by
  simp only [PersistentGlobalState.storeGlobalState, appendEntry, Traceful.run_mk]
  exact Trace.at?_append_length _ _

/-- `storeFacts_triple`, with the entries: afterwards, each fact is stored. -/
theorem storeFacts_tripleS : ∀ fs : List (LFact F),
    Triple (storeFacts fs) (fun tr => ∀ f ∈ fs, PersistentGlobalState.GlobalStateInv.Invariant f tr)
      (fun _ tr => ∀ f ∈ fs, ∃ i, (tr.erase.at? i : Option (StE F)) = some ⟨f⟩)
  | [] => fun _ _ hinv => by unfold storeFacts; exact wp_pure () hinv (by simp)
  | f :: fs => fun tr hpre hinv => by
    unfold storeFacts
    refine wp_bind (triple_run (PersistentGlobalState.storeGlobalState.proof f).pf
      (fun l _ e => (e.at? l : Option (StE F)) = some ⟨f⟩) (fun t _ _ => storeGlobalState_run f t) tr.length)
      hinv ⟨hpre f (by simp), rfl⟩ ?_
    intro tr1 _ ⟨_, hat⟩ hinv1 hle1
    refine wp_mono (storeFacts_tripleS fs tr1 (fun f' hf' =>
      PersistentGlobalState.GlobalStateInv.invariant_mono f' tr tr1 hle1 (hpre f' (by simp [hf']))) hinv1) ?_
    intro _ tr2 hle2 hall f' hf'
    rcases List.mem_cons.1 hf' with rfl | hf'
    · refine ⟨tr.length, ?_⟩
      have := Trace.at?.mono (EntryT := StE F) tr1.erase tr2.erase tr.length (Trace.erase.mono _ _ hle2)
      rw [hat] at this
      exact this
    · exact hall f' hf'

/-- **`getGlobalState` reads the entry at its handle**: the fact it returns is stored there, and
    satisfies its invariant. -/
theorem getGlobalState_at (h : Nat) :
    Triple (PersistentGlobalState.getGlobalState h : Traceful (LFact F)) (fun _ => True)
      (fun f tr => PersistentGlobalState.GlobalStateInv.Invariant f tr ∧
        (tr.erase.at? h : Option (StE F)) = some ⟨f⟩) := by
  intro tr _ hinv
  refine triple_run (PersistentGlobalState.getGlobalState.proof (StateT := LFact F) h).pf
    (fun _ f e => (e.at? h : Option (StE F)) = some ⟨f⟩) ?_ tr.length tr ⟨trivial, rfl⟩ hinv
  intro t a ha
  unfold PersistentGlobalState.getGlobalState at ha ⊢
  simp only [Traceful.run_bind, getEntry, Traceful.run_mk] at ha ⊢
  cases he : (t.at? h : Option (StE F)) with
  | none => simp [he] at ha
  | some e =>
    simp only [he, Traceful.run_pure, Option.some.injEq] at ha ⊢
    subst ha
    simp only [Traceful.run_mk]
    cases e
    exact he

/-- `checkPrems_triple`, with the entries: each premise's fact is stored at its handle. -/
theorem checkPrems_tripleP : ∀ ps : List (Prem F × Nat),
    Triple (checkPrems ps) (fun _ => True)
      (fun _ tr => ∀ q ∈ ps, PersistentGlobalState.GlobalStateInv.Invariant q.1.fact tr ∧
        (tr.erase.at? q.2 : Option (StE F)) = some ⟨q.1.fact⟩)
  | [] => fun _ _ hinv => by unfold checkPrems; exact wp_pure () hinv (by simp)
  | (p, h) :: rest => fun tr _ hinv => by
    unfold checkPrems
    refine wp_bind (getGlobalState_at h) hinv trivial ?_
    intro tr1 f ⟨hf, hat⟩ hinv1 _
    refine wp_bind guard_triple hinv1 trivial ?_
    intro tr2 _ hc hinv2 hle2
    refine wp_mono (checkPrems_tripleP rest tr2 trivial hinv2) ?_
    intro _ tr3 hle3 hall q hq
    rcases List.mem_cons.1 hq with rfl | hq
    · have hle := Trace.le_trans _ _ _ hle2 hle3
      subst hc
      refine ⟨PersistentGlobalState.GlobalStateInv.invariant_mono _ tr1 tr3 hle hf, ?_⟩
      have := Trace.at?.mono (EntryT := StE F) tr1.erase tr3.erase h (Trace.erase.mono _ _ hle)
      rw [hat] at this
      exact this
    · exact hall q hq

/-- A program that leaves the trace as it is. -/
def ReadOnly {α : Type} (x : Traceful α) : Prop := ∀ tr, (x.run tr).2.1 = tr

theorem ReadOnly.pure' {α : Type} (a : α) : ReadOnly (pure a : Traceful α) := fun tr => by
  rw [Traceful.run_pure]

theorem ReadOnly.bind' {α β : Type} {x : Traceful α} {f : α → Traceful β} (hx : ReadOnly x)
    (hf : ∀ a, ReadOnly (f a)) : ReadOnly (x >>= f) := fun tr => by
  rw [Traceful.run_bind]
  have h1 := hx tr
  revert h1
  rcases x.run tr with ⟨o, t, ht⟩
  intro h1
  simp only at h1
  subst h1
  cases o with
  | none => rfl
  | some a => exact hf a t

theorem guard_readOnly {c : Prop} [Decidable c] : ReadOnly (guard c : Traceful Unit) := fun tr => by
  by_cases hc : c
  · have : (guard c : Traceful Unit) = pure () := by simp [guard, hc]
    rw [this, Traceful.run_pure]
  · have : (guard c : Traceful Unit) = failure := by simp [guard, hc]
    rw [this, Traceful.run_failure]

theorem checkPrems_readOnly : ∀ ps : List (Prem F × Nat), ReadOnly (checkPrems ps)
  | [] => by unfold checkPrems; exact ReadOnly.pure' ()
  | (p, h) :: rest => by
    unfold checkPrems
    refine ReadOnly.bind' ?_ fun f => ReadOnly.bind' guard_readOnly fun _ => checkPrems_readOnly rest
    unfold PersistentGlobalState.getGlobalState
    refine ReadOnly.bind' (fun tr => ?_) fun e => ReadOnly.pure' _
    simp only [getEntry, Traceful.run_mk]

/-- `logEvent` logs its event at the current length (D62). -/
theorem logEvent_run (ev : RuleInstance A) (tr : ExecTrace) :
    ((ProtocolEvent.logEvent ev : Traceful Unit).run tr).2.1.EventLoggedAt ev tr.length := by
  simp only [ProtocolEvent.logEvent, Traceful.run_bind, appendEntry, Traceful.run_mk, Traceful.run_pure]
  exact Trace.at?_append_length _ _

/-- Generate `n` fresh values with the labels and usages `L i` (Tamarin's `Fr` premises): from a
    trace of length `M`, the `i`-th is the fresh value of length `M + i` (D60, D62). Its usage may
    depend on the value: the value is known before it is generated (`freshAt (M + i)`), so DyLean's
    `genRand` receives the usage of that value. -/
theorem genFreshU_triple (L : Nat → (Bytes → Label) × (Bytes → Usage)) : ∀ n M : Nat,
    Triple (genFresh n) (fun tr => tr.length = M)
      (fun fr tr => tr.length = M + n ∧ ∀ i (hi : i < n),
        fr[i].Invariant tr ∧ fr[i].label tr = (L i).1 fr[i] ∧ fr[i].HasUsage ((L i).2 fr[i]) tr ∧
          isFresh fr[i] = true ∧ fr[i] = freshAt (M + i))
  | 0, M => fun _ hM hinv => by
    unfold genFresh; exact wp_pure _ hinv ⟨hM, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  | n + 1, M => fun tr hM hinv => by
    unfold genFresh
    refine wp_bind (genFreshU_triple L n M) hinv hM ?_
    intro tr1 v ⟨hl1, hv⟩ hinv1 _
    refine wp_bind (triple_run (Random.genRand.proof 32 (L n).1 ((L n).2 (freshAt (M + n)))).pf
      (fun l a e => a = freshAt l ∧ e.length = l + 1) (fun t a h => genRand_run t a h) (M + n)) hinv1
      ⟨trivial, hl1⟩ ?_
    intro tr2 r ⟨hr, hrf, hl2⟩ hinv2 hle2
    refine wp_pure _ hinv2 ⟨by rw [← Trace.length_erase, hl2]; omega, ?_⟩
    intro i hi
    by_cases hin : i < n
    · rw [Vector.getElem_push_lt hin]
      obtain ⟨h1, h2, h3, h4, h5⟩ := hv i hin
      have hwf := Bytes.wellFormed_of_invariant _ tr1 h1
      refine ⟨Bytes.Invariant.mono_fast _ tr1 tr2 hle2 h1, ?_, Bytes.HasUsage.mono _ _ tr1 tr2 hwf hle2 h3, h4, h5⟩
      rw [← Bytes.label.mono _ tr1 tr2 hle2 hwf]; exact h2
    · obtain rfl : i = n := by omega
      rw [Vector.getElem_push_eq, hrf]
      exact ⟨hrf ▸ hr.1, hrf ▸ hr.2.1, hrf ▸ hr.2.2, isFresh_freshAt _, rfl⟩

/-- `genFreshU_triple` with usages that do not depend on the value. -/
theorem genFresh_triple (L : Nat → (Bytes → Label) × Usage) (n M : Nat) :
    Triple (genFresh n) (fun tr => tr.length = M)
      (fun fr tr => tr.length = M + n ∧ ∀ i (hi : i < n),
        fr[i].Invariant tr ∧ fr[i].label tr = (L i).1 fr[i] ∧ fr[i].HasUsage (L i).2 tr ∧ isFresh fr[i] = true ∧
          fr[i] = freshAt (M + i)) :=
  genFreshU_triple (fun i => ((L i).1, fun _ => (L i).2)) n M

/-- **The obligation of a rule** (design document §16, step 2). With the labels and usages
    `L σ i` of its fresh values, and given the invariants of its premises (on the trace
    after the checks): the actions of its event satisfy their invariants; and once the
    event is logged, its conclusions satisfy the facts' invariants and its outputs are
    publishable. -/
structure RuleInv (r : Rule F A) (L : r.Vars → Nat → (Bytes → Label) × Usage) : Prop where
  step : ∀ (σ : r.Vars) (hs : List Nat) (fr : Vector Bytes r.nFresh) (tr : ProofTrace),
    r.wf σ → tr.Invariant →
    (∀ i (hi : i < r.nFresh),
      fr[i].Invariant tr ∧ fr[i].label tr = (L σ i).1 fr[i] ∧ fr[i].HasUsage (L σ i).2 tr) →
    hs.length = (r.prems σ fr).length →
    (∀ p ∈ r.prems σ fr, PersistentGlobalState.GlobalStateInv.Invariant p.fact tr) →
    ProtocolEvent.EventInv.Invariant tr (mkInstance r.name (r.actions σ fr) (r.prems σ fr) hs) ∧
    ∀ tr', tr ≤ tr' → tr'.Invariant →
      tr'.erase.EventLogged (mkInstance r.name (r.actions σ fr) (r.prems σ fr) hs) →
      (∀ c ∈ r.concs σ fr, FactInv.inv c tr') ∧ (∀ m ∈ r.outs σ fr, m.Publishable tr')

/-- `RuleInv`, where the obligation may also assume that the fresh values are fresh atoms (D60),
    namely the fresh values of the positions just before the event (D62), and that the event is
    logged at the length of the trace (D62): each `Fr` premise receives a fresh value unique to
    their rule instance, as DyLean's random values are. -/
structure RuleInvF (r : Rule F A) (L : r.Vars → Nat → (Bytes → Label) × Usage) : Prop where
  step : ∀ (σ : r.Vars) (hs : List Nat) (fr : Vector Bytes r.nFresh) (tr : ProofTrace),
    r.wf σ → tr.Invariant →
    (∀ i (hi : i < r.nFresh),
      fr[i].Invariant tr ∧ fr[i].label tr = (L σ i).1 fr[i] ∧ fr[i].HasUsage (L σ i).2 tr) →
    (∀ i (hi : i < r.nFresh), isFresh fr[i] = true ∧ fr[i] = freshAt (tr.length - r.nFresh + i)) →
    hs.length = (r.prems σ fr).length →
    (∀ p ∈ r.prems σ fr, PersistentGlobalState.GlobalStateInv.Invariant p.fact tr) →
    ProtocolEvent.EventInv.Invariant tr (mkInstance r.name (r.actions σ fr) (r.prems σ fr) hs) ∧
    ∀ tr', tr ≤ tr' → tr'.Invariant →
      tr'.erase.EventLoggedAt (mkInstance r.name (r.actions σ fr) (r.prems σ fr) hs) tr.length →
      (∀ c ∈ r.concs σ fr, FactInv.inv c tr') ∧ (∀ m ∈ r.outs σ fr, m.Publishable tr')

theorem RuleInv.toF {r : Rule F A} {L : r.Vars → Nat → (Bytes → Label) × Usage} (h : RuleInv r L) :
    RuleInvF r L :=
  ⟨fun σ hs fr tr hwf hinv hfr _ hlen hps =>
    let ⟨h1, h2⟩ := h.step σ hs fr tr hwf hinv hfr hlen hps
    ⟨h1, fun tr' hle hi hlog => h2 tr' hle hi ⟨_, hlog⟩⟩⟩

theorem mem_zip_of_length {α β : Type} : ∀ {l : List α} {l' : List β}, l'.length = l.length →
    ∀ a ∈ l, ∃ b, (a, b) ∈ l.zip l'
  | [], _, _, _, ha => by cases ha
  | x :: xs, y :: ys, h, a, ha => by
    rcases List.mem_cons.1 ha with rfl | ha
    · exact ⟨y, by simp⟩
    · obtain ⟨b, hb⟩ := mem_zip_of_length (l := xs) (l' := ys) (by simpa using h) a ha
      exact ⟨b, by simp [hb]⟩
  | _ :: _, [], h, _, _ => by simp at h

/-- **The general form of a rule's obligation.** The forms that protocol proofs use (`RuleInv`,
    `RuleInvF`, `RuleInvU`, `RuleInvP`, `RuleInvS`, `RuleInvR`; the table at the top of this file)
    are instances of it. With the labels and usages `L σ i` of the rule's fresh values (the usage
    may depend on the value), the obligation is given, on the trace `tr` after the premises are
    read:
    * the fresh values with their labels and usages, which are the fresh atoms of the positions
      just before the event (D60, D62);
    * the invariants of the premises, and that each premise's fact is stored at its handle (D81);
    * a property `P` of the trace with the event (D152): `P` is a prefix-closed property of the
      traces that the lemmas quantify over, such as a restriction; `fun _ => True` if none is used.

    It has to show that the actions of the event satisfy their invariants; that once the event is
    logged (at the length of `tr`, D62), the conclusions satisfy the facts' invariants; and that
    once the conclusions are stored (D218), the outputs are publishable. This is the order in
    which `Rule.step` logs, stores and sends. -/
structure RuleInvG (P : ExecTrace → Prop) (r : Rule F A)
    (L : r.Vars → Nat → (Bytes → Label) × (Bytes → Usage)) : Prop where
  step : ∀ (σ : r.Vars) (hs : List Nat) (fr : Vector Bytes r.nFresh) (tr : ProofTrace),
    r.wf σ → tr.Invariant →
    (∀ i (hi : i < r.nFresh),
      fr[i].Invariant tr ∧ fr[i].label tr = (L σ i).1 fr[i] ∧ fr[i].HasUsage ((L σ i).2 fr[i]) tr) →
    (∀ i (hi : i < r.nFresh), isFresh fr[i] = true ∧ fr[i] = freshAt (tr.length - r.nFresh + i)) →
    hs.length = (r.prems σ fr).length →
    (∀ p ∈ r.prems σ fr, PersistentGlobalState.GlobalStateInv.Invariant p.fact tr) →
    (∀ q ∈ (r.prems σ fr).zip hs, (tr.erase.at? q.2 : Option (StE F)) = some ⟨q.1.fact⟩) →
    (∃ te : ExecTrace, tr.erase ≤ te ∧
      te.EventLoggedAt (mkInstance r.name (r.actions σ fr) (r.prems σ fr) hs) tr.length ∧ P te) →
    ProtocolEvent.EventInv.Invariant tr (mkInstance r.name (r.actions σ fr) (r.prems σ fr) hs) ∧
    ∀ tr', tr ≤ tr' → tr'.Invariant →
      tr'.erase.EventLoggedAt (mkInstance r.name (r.actions σ fr) (r.prems σ fr) hs) tr.length →
      P tr'.erase →
      (∀ c ∈ r.concs σ fr, FactInv.inv c tr') ∧
      ∀ tr'', tr' ≤ tr'' → tr''.Invariant → (∀ c ∈ r.concs σ fr, Stored tr''.erase c) → P tr''.erase →
        ∀ m ∈ r.outs σ fr, m.Publishable tr''

/-- Outputs that are publishable right after the event are publishable when they are sent: the
    step from an obligation that checks the outputs right after the event to the general form. -/
theorem RuleInvG.outs_later {P : ExecTrace → Prop} {ms : List Bytes} {cs : List F} {tr' : ProofTrace}
    (ho : ∀ m ∈ ms, m.Publishable tr') :
    ∀ tr'' : ProofTrace, tr' ≤ tr'' → tr''.Invariant → (∀ c ∈ cs, Stored tr''.erase c) → P tr''.erase →
      ∀ m ∈ ms, m.Publishable tr'' :=
  fun tr'' hle _ _ _ m hm => Bytes.Publishable.mono_fast m tr' tr'' hle (ho m hm)

/-- An obligation with fixed usages is one in the general form. -/
theorem RuleInvF.toG {P : ExecTrace → Prop} {r : Rule F A} {L : r.Vars → Nat → (Bytes → Label) × Usage}
    (h : RuleInvF r L) : RuleInvG P r (fun σ i => ((L σ i).1, fun _ => (L σ i).2)) :=
  ⟨fun σ hs fr tr hwf hinv hfr hpos hlen hps _ _ =>
    let ⟨h1, h2⟩ := h.step σ hs fr tr hwf hinv hfr hpos hlen hps
    ⟨h1, fun tr' hle hi hlog _ => (h2 tr' hle hi hlog).imp_right RuleInvG.outs_later⟩⟩

/-- **A rule step keeps the invariant**, if the rule satisfies its obligation in the general form
    for a prefix-closed `P`, and the step leaves a trace with `P`. (Without restrictions: `P` is
    `fun _ => True`, and the precondition is the rule's `wf`.) The proof follows `Rule.step`:
    generate the fresh values, check the lengths, read the premises, log the event, store the
    conclusions, send the outputs. -/
theorem Rule.step_tripleG (P : ExecTrace → Prop) (hP : PrefixClosed P) (r : Rule F A)
    (L : r.Vars → Nat → (Bytes → Label) × (Bytes → Usage)) (hr : RuleInvG P r L) (σ : r.Vars) (hs : List Nat) :
    Triple (r.step σ hs) (fun tr => r.wf σ ∧ P ((r.step σ hs).run tr.erase).snd.val) (fun _ _ => True) := by
  intro tr ⟨hwf, hP0⟩ hinv
  unfold Rule.step at hP0 ⊢
  refine wp_bind_fin (Q := P) (genFreshU_triple (L σ) r.nFresh tr.length) hinv rfl hP0 ?_
  intro tr1 fr ⟨hl1, hfr⟩ hinv1 _ hP1
  dsimp only at hP1 ⊢
  refine wp_bind_fin (Q := P) (triple_run guard_triple (fun l _ e => e.length = l)
    (fun t _ _ => by rw [guard_readOnly t]) tr1.length) hinv1 ⟨trivial, rfl⟩ hP1 ?_
  intro tr2 _ ⟨hlen, hl2⟩ hinv2 hle2 hP2
  refine wp_bind_fin (Q := P) (triple_run (checkPrems_tripleP _) (fun l _ e => e.length = l)
    (fun t _ _ => by rw [checkPrems_readOnly _ t]) tr2.length) hinv2 ⟨trivial, rfl⟩ hP2 ?_
  intro tr3 _ ⟨hprem, hl3⟩ hinv3 hle3 hP3
  have hL3 : tr3.length = tr.length + r.nFresh := by
    rw [← Trace.length_erase tr3, hl3, ← Trace.length_erase tr2, hl2, hl1]
  have hle13 := Trace.le_trans _ _ _ hle2 hle3
  have hfr3 : ∀ i (hi : i < r.nFresh),
      fr[i].Invariant tr3 ∧ fr[i].label tr3 = (L σ i).1 fr[i] ∧ fr[i].HasUsage ((L σ i).2 fr[i]) tr3 := by
    intro i hi
    obtain ⟨h1, h2, h3, -, -⟩ := hfr i hi
    have hwf' := Bytes.wellFormed_of_invariant _ tr1 h1
    refine ⟨Bytes.Invariant.mono_fast _ tr1 tr3 hle13 h1, ?_, Bytes.HasUsage.mono _ _ tr1 tr3 hwf' hle13 h3⟩
    rw [← Bytes.label.mono _ tr1 tr3 hle13 hwf']; exact h2
  have hps : ∀ p ∈ r.prems σ fr, PersistentGlobalState.GlobalStateInv.Invariant p.fact tr3 := by
    intro p hp
    obtain ⟨h, hh⟩ := mem_zip_of_length hlen p hp
    exact (hprem (p, h) hh).1
  have hst : ∀ q ∈ (r.prems σ fr).zip hs, (tr3.erase.at? q.2 : Option (StE F)) = some ⟨q.1.fact⟩ :=
    fun q hq => (hprem q hq).2
  have hpos : ∀ i (hi : i < r.nFresh), isFresh fr[i] = true ∧ fr[i] = freshAt (tr3.length - r.nFresh + i) :=
    fun i hi => ⟨(hfr i hi).2.2.2.1, by rw [(hfr i hi).2.2.2.2, hL3]; congr 1; omega⟩
  -- `P` on the trace with the event: a prefix of the trace that the step leaves
  have hte : ∃ te : ExecTrace, tr3.erase ≤ te ∧
      te.EventLoggedAt (mkInstance r.name (r.actions σ fr) (r.prems σ fr) hs) tr3.length ∧ P te := by
    refine ⟨((ProtocolEvent.logEvent (mkInstance r.name (r.actions σ fr) (r.prems σ fr) hs) : Traceful Unit).run
      tr3.erase).snd.val, ((ProtocolEvent.logEvent _ : Traceful Unit).run tr3.erase).snd.property, ?_, ?_⟩
    · have := logEvent_run (mkInstance r.name (r.actions σ fr) (r.prems σ fr) hs) tr3.erase
      rwa [Trace.length_erase] at this
    · exact hP _ _ (run_bind_le _ _ _) hP3
  obtain ⟨hev, hrest⟩ := hr.step σ hs fr tr3 hwf hinv3 hfr3 hpos hlen hps hst hte
  refine wp_bind_fin (Q := P) (triple_run (ProtocolEvent.logEvent.proof _).pf
    (fun l _ e => e.EventLoggedAt (mkInstance r.name (r.actions σ fr) (r.prems σ fr) hs) l)
    (fun t _ _ => logEvent_run _ t) tr3.length) hinv3 ⟨hev, rfl⟩ hP3 ?_
  intro tr4 _ ⟨_, hlog⟩ hinv4 hle4 hP4
  have hP4' : P tr4.erase := hP _ _ (run_bind_le _ _ _ |> Trace.le_trans _ _ _
    ((storeFacts _ : Traceful Unit).run tr4.erase).snd.property) hP4
  obtain ⟨hc, ho⟩ := hrest tr4 hle4 hinv4 hlog hP4'
  refine wp_bind_fin (Q := P) (storeFacts_tripleS _) hinv4 ?_ hP4 ?_
  · intro f hf
    obtain ⟨c, hc', rfl⟩ := List.mem_map.1 hf
    exact hc c hc'
  intro tr5 _ hstored hinv5 hle5 hP5
  have hsc : ∀ c ∈ r.concs σ fr, Stored tr5.erase c := fun c hc' =>
    hstored (LFact.user c) (List.mem_map.2 ⟨c, hc', rfl⟩)
  have hP5' : P tr5.erase := hP _ _ ((sendAll _ : Traceful Unit).run tr5.erase).snd.property hP5
  exact wp_mono (sendAll_triple _ tr5 (ho tr5 hle5 hinv5 hsc hP5') hinv5) (fun _ _ _ _ => trivial)

variable [Bytes.AttackerKnows.Def] [Trace.BaseAttackerKnows.Def]
variable [Bytes.publishable_of_attackerKnows.Proof] [Trace.publishable_of_baseAttackerKnows.Proof]

/-- **`isend` keeps the invariant**: the attacker knows only publishable values. -/
theorem isend_triple (m : Bytes) :
    Triple (isend (F := F) (A := A) m) (fun tr => m.AttackerKnows tr.erase) (fun _ _ => True) := by
  intro tr hk hinv
  have hp := Bytes.publishable_of_attackerKnows m tr hinv hk
  unfold isend
  refine wp_bind (ProtocolEvent.logEvent.proof _).pf hinv ?_ ?_
  · intro a ha
    simp only [List.mem_singleton] at ha
    subst ha
    exact hp
  intro tr1 _ _ hinv1 hle1
  refine wp_bind (PersistentGlobalState.storeGlobalState.proof (LFact.In m : LFact F)).pf hinv1
    (Bytes.Publishable.mono_fast m tr tr1 hle1 hp) ?_
  intro tr2 _ _ hinv2 _
  exact wp_pure () hinv2 trivial

/-- **Every reachable trace has a proof trace with the invariant**, for a theory whose rules
    satisfy their obligations in the general form, without a property of the trace (`RuleInvG`
    with `fun _ => True`; `reachable_invariantR` in `Restricted.lean` is the theorem with one).
    The theorems for the other forms of the obligation follow from this one. -/
theorem reachable_invariantG (rules : List (Rule F A))
    (hr : ∀ r ∈ rules, ∃ L : r.Vars → Nat → (Bytes → Label) × (Bytes → Usage), RuleInvG (fun _ => True) r L)
    (tr : ExecTrace) (h : tr.Reachable (theoryTransition rules)) :
    ∃ trP : ProofTrace, trP.erase = tr ∧ trP.Invariant := by
  haveI : Trace.invariant_of_reachable.Part (theoryTransition rules) := ⟨fun ⟨c, x⟩ => by
    cases c with
    | random => exact (inferInstance : Trace.invariant_of_reachable.Part Random.transitionSystem).pf x
    | isend => exact ⟨isend_triple x⟩
    | rule i =>
      exact ⟨hoareTriple_weaken (Rule.step_tripleG _ PrefixClosed.true _ _
        (Classical.choose_spec (hr _ (List.get_mem rules i))) x.1 x.2) (fun _ h => ⟨h, trivial⟩)⟩⟩
  exact Trace.invariant_of_reachable _ tr h

/-- **Every reachable trace has a proof trace with the invariant**, for a theory whose
    rules satisfy their obligations (`RuleInvF`, or `RuleInv` through `RuleInv.toF`), with the
    labels and usages `L i` of the fresh values of rule `i`. -/
theorem reachable_invariant (rules : List (Rule F A))
    (L : (i : Fin rules.length) → (rules.get i).Vars → Nat → (Bytes → Label) × Usage)
    (hr : ∀ i, RuleInvF (rules.get i) (L i)) (tr : ExecTrace)
    (h : tr.Reachable (theoryTransition rules)) :
    ∃ trP : ProofTrace, trP.erase = tr ∧ trP.Invariant :=
  reachable_invariantG rules (fun r hr' => by
    obtain ⟨i, rfl⟩ := List.mem_iff_get.1 hr'
    exact ⟨_, (hr i).toG⟩) tr h

/-- **A secret is never known**: a value with a secret label (at the prefix where an event
    recorded it) is not the argument of a `K` action, which would make it publishable. -/
theorem not_K_of_secret {trP : ProofTrace} (hinv : trP.Invariant) {i j : Nat} {m : Bytes}
    (hmi : m.Invariant (trP.prefix i)) (hml : m.label (trP.prefix i) = Label.secret)
    (hj : ActionAt trP.erase j (LAction.K m : LAction A)) : False := by
  obtain ⟨rj, hrj, hmj⟩ := hj
  have hkp : m.Publishable (trP.prefix j) := Trace.eventInv_of_eventLoggedAt rj j trP hinv hrj _ hmj
  have e1 := Bytes.label.mono m _ _ (Trace.prefix_le trP i) (Bytes.wellFormed_of_invariant m _ hmi)
  have e2 := Bytes.label.mono m _ _ (Trace.prefix_le trP j) (Bytes.wellFormed_of_invariant m _ hkp.1)
  have hflow := hkp.2
  rw [e2, ← e1, hml] at hflow
  exact secret_not_pub hflow

/-- `reachable_invariant`, with an obligation for each rule of the theory, which may assume that
    the rule's fresh values are fresh atoms (D60). -/
theorem reachable_invariantF (rules : List (Rule F A))
    (hr : ∀ r ∈ rules, ∃ L : r.Vars → Nat → (Bytes → Label) × Usage, RuleInvF r L) (tr : ExecTrace)
    (h : tr.Reachable (theoryTransition rules)) :
    ∃ trP : ProofTrace, trP.erase = tr ∧ trP.Invariant :=
  reachable_invariantG rules (fun r hr' => let ⟨_, h⟩ := hr r hr'; ⟨_, h.toG⟩) tr h

/-- `reachable_invariant`, with an obligation for each rule of the theory. -/
theorem reachable_invariant' (rules : List (Rule F A))
    (hr : ∀ r ∈ rules, ∃ L : r.Vars → Nat → (Bytes → Label) × Usage, RuleInv r L) (tr : ExecTrace)
    (h : tr.Reachable (theoryTransition rules)) :
    ∃ trP : ProofTrace, trP.erase = tr ∧ trP.Invariant :=
  reachable_invariantF rules (fun r hr' => (hr r hr').imp fun _ h => h.toF) tr h

end Steps

end Tamarin
