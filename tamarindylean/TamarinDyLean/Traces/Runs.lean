/-
  An exact account of the model's steps (design document §14, items 5 and 6).

  Every trace of a theory's transition system is built by appending four kinds of
  entries: sent messages, random values, stored facts and events (`Entry`, `build`). This
  file says exactly which entries each step appends (`Runs.*`, `stepEntries`), and that
  the reachable traces are those built from the lists of `ReachableE` (`build_of_reachable`,
  `reachable_of_reachableE`).

  Reading a built trace back needs one fact that holds by DyLean's construction but cannot
  be derived from its exported API: different kinds of trace entries are disjoint
  (`TraceDisjoint`, design document §14, item 4).
-/
import TamarinDyLean.Semantics.Model
import TamarinDyLean.Traces.Events
-- Lemmas about messages, for the proof files that build on this one
import TamarinDyLean.Equations.TermLemmas

set_option linter.unusedSectionVars false

namespace Tamarin

open DY

/-- Induction on a list from the end. -/
theorem snoc_induction {α : Type} {P : List α → Prop} (nil : P [])
    (snoc : ∀ l a, P l → P (l ++ [a])) : ∀ l, P l := by
  intro l
  rw [← List.reverse_reverse l]
  generalize l.reverse = r
  induction r with
  | nil => exact nil
  | cons a r ih => rw [List.reverse_cons]; exact snoc _ _ ih

section Entries

variable [Bytes.Def]

/-- The entries of the model's traces. -/
inductive Entry (F A : Type) where
  /-- A message sent on the network. -/
  | net (m : Bytes)
  /-- A random value of the given size (its timestamp is its index). -/
  | rnd (size : Nat)
  /-- A stored fact. -/
  | st (f : LFact F)
  /-- An event: a rule instance or an `isend`. -/
  | ev (e : RuleInstance A)

variable {F A : Type}

def Entry.net? : Entry F A → Option Bytes
  | .net m => some m
  | _ => none

def Entry.st? : Entry F A → Option (LFact F)
  | .st f => some f
  | _ => none

def Entry.ev? : Entry F A → Option (RuleInstance A)
  | .ev e => some e
  | _ => none

/-- DyLean's entry types. -/
abbrev NetE := Network.TracePart.Exec
abbrev RndE := Random.TracePart.Exec
abbrev StE (F : Type) := PersistentGlobalState.State.TracePart.Exec (LFact F)
abbrev EvE (A : Type) := ProtocolEvent.TracePart.Exec (RuleInstance A)

variable [ExecTrace.Def]
variable [ExecTrace.Has Network.TracePart.Exec] [ExecTrace.Has Random.TracePart.Exec]
variable [ExecTrace.Has (PersistentGlobalState.State.TracePart.Exec (LFact F))]
variable [ExecTrace.Has (ProtocolEvent.TracePart.Exec (RuleInstance A))]

/-- Append one entry to a trace. -/
def Entry.append (tr : ExecTrace) : Entry F A → ExecTrace
  | .net m => tr.append (⟨m⟩ : NetE)
  | .rnd s => tr.append (⟨s⟩ : RndE)
  | .st f => tr.append (⟨f⟩ : StE F)
  | .ev e => tr.append (⟨e⟩ : EvE A)

/-- The trace of a list of entries. -/
def build (es : List (Entry F A)) : ExecTrace := es.foldl Entry.append Trace.empty

/-- Projecting an entry of one kind as another gives `none`. -/
def NoProj (X Y : Type) [ExecTrace.Has X] [ExecTrace.Has Y] : Prop :=
  ∀ (tr : ExecTrace) (x : X), ((tr.append x).at? tr.length : Option Y) = none

variable (F A) in
/-- The kinds of trace entries are disjoint. This holds by DyLean's à-la-carte
    construction of traces, but its projections are opaque (design document §14, item 4;
    it extends `EntriesDisjoint`). -/
structure TraceDisjoint : Prop where
  net_rnd : NoProj NetE RndE
  net_st : NoProj NetE (StE F)
  net_ev : NoProj NetE (EvE A)
  rnd_net : NoProj RndE NetE
  rnd_st : NoProj RndE (StE F)
  rnd_ev : NoProj RndE (EvE A)
  st_net : NoProj (StE F) NetE
  st_rnd : NoProj (StE F) RndE
  st_ev : NoProj (StE F) (EvE A)
  ev_net : NoProj (EvE A) NetE
  ev_rnd : NoProj (EvE A) RndE
  ev_st : NoProj (EvE A) (StE F)

theorem Entry.append_length (tr : ExecTrace) (e : Entry F A) : (e.append tr).length = tr.length + 1 := by
  cases e <;> simp [Entry.append, Trace.length_append]

theorem Entry.le_append (tr : ExecTrace) (e : Entry F A) : tr ≤ e.append tr := by
  cases e <;> simp [Entry.append, Trace.le_append]

theorem build_append (es : List (Entry F A)) (e : Entry F A) : build (es ++ [e]) = e.append (build es) := by
  simp [build, List.foldl_append]

theorem length_build (es : List (Entry F A)) : (build es).length = es.length := by
  induction es using snoc_induction with
  | nil => rfl
  | snoc es e ih => rw [build_append, Entry.append_length, ih]; simp

theorem build_le (es es' : List (Entry F A)) : build es ≤ build (es ++ es') := by
  induction es' using snoc_induction with
  | nil => simp; exact Trace.le_refl _
  | snoc es' e ih =>
    rw [← List.append_assoc, build_append]
    exact Trace.le_trans _ _ _ ih (Entry.le_append _ _)

theorem at?_of_le' {EntryT : Type} [ExecTrace.Has EntryT] {tr1 tr2 : ExecTrace}
    (h : tr1 ≤ tr2) {i : Nat} (hi : i < tr1.length) :
    (tr2.at? i : Option EntryT) = tr1.at? i := by
  have hi2 : i < tr2.length := Nat.lt_of_lt_of_le hi (Trace.length.mono tr1 tr2 h)
  simp only [Trace.at?, hi, hi2, dite_true]
  rw [Trace.at.mono tr1 tr2 i hi h]

theorem at?_ge_length {EntryT : Type} [ExecTrace.Has EntryT] {tr : ExecTrace} {i : Nat}
    (hi : tr.length ≤ i) : (tr.at? i : Option EntryT) = none := by
  simp [Trace.at?, Nat.not_lt.2 hi]

variable (hd : TraceDisjoint F A)
include hd

theorem at?_append_net (tr : ExecTrace) (e : Entry F A) :
    (((e.append tr).at? tr.length : Option NetE)) = (e.net?).map (⟨·⟩) := by
  cases e with
  | net m => simp [Entry.append, Entry.net?, Trace.at?_append_length]
  | rnd s => exact hd.rnd_net tr _
  | st f => exact hd.st_net tr _
  | ev ev => exact hd.ev_net tr _

theorem at?_append_st (tr : ExecTrace) (e : Entry F A) :
    (((e.append tr).at? tr.length : Option (StE F))) = (e.st?).map (⟨·⟩) := by
  cases e with
  | net m => exact hd.net_st tr _
  | rnd s => exact hd.rnd_st tr _
  | st f => simp [Entry.append, Entry.st?, Trace.at?_append_length]
  | ev ev => exact hd.ev_st tr _

theorem at?_append_ev (tr : ExecTrace) (e : Entry F A) :
    (((e.append tr).at? tr.length : Option (EvE A))) = (e.ev?).map (⟨·⟩) := by
  cases e with
  | net m => exact hd.net_ev tr _
  | rnd s => exact hd.rnd_ev tr _
  | st f => exact hd.st_ev tr _
  | ev ev => simp [Entry.append, Entry.ev?, Trace.at?_append_length]

/-- Reading a trace built from entries. -/
theorem at?_build_net (es : List (Entry F A)) (i : Nat) :
    ((build es).at? i : Option NetE) = (es[i]?.bind Entry.net?).map (⟨·⟩) := by
  induction es using snoc_induction with
  | nil => simp [build, Trace.at?, Trace.empty, Trace.length]
  | snoc es e ih =>
    rw [build_append]
    rcases Nat.lt_trichotomy i es.length with h | h | h
    · rw [at?_of_le' (Entry.le_append _ e) (by rw [length_build]; exact h), ih,
        List.getElem?_append_left h]
    · subst h
      rw [← length_build es, at?_append_net hd, length_build]
      simp
    · rw [at?_ge_length (by rw [Entry.append_length, length_build]; omega)]
      rw [List.getElem?_eq_none (by simp; omega)]
      rfl

theorem at?_build_st (es : List (Entry F A)) (i : Nat) :
    ((build es).at? i : Option (StE F)) = (es[i]?.bind Entry.st?).map (⟨·⟩) := by
  induction es using snoc_induction with
  | nil => simp [build, Trace.at?, Trace.empty, Trace.length]
  | snoc es e ih =>
    rw [build_append]
    rcases Nat.lt_trichotomy i es.length with h | h | h
    · rw [at?_of_le' (Entry.le_append _ e) (by rw [length_build]; exact h), ih,
        List.getElem?_append_left h]
    · subst h
      rw [← length_build es, at?_append_st hd, length_build]
      simp
    · rw [at?_ge_length (by rw [Entry.append_length, length_build]; omega)]
      rw [List.getElem?_eq_none (by simp; omega)]
      rfl

theorem at?_build_ev (es : List (Entry F A)) (i : Nat) :
    ((build es).at? i : Option (EvE A)) = (es[i]?.bind Entry.ev?).map (⟨·⟩) := by
  induction es using snoc_induction with
  | nil => simp [build, Trace.at?, Trace.empty, Trace.length]
  | snoc es e ih =>
    rw [build_append]
    rcases Nat.lt_trichotomy i es.length with h | h | h
    · rw [at?_of_le' (Entry.le_append _ e) (by rw [length_build]; exact h), ih,
        List.getElem?_append_left h]
    · subst h
      rw [← length_build es, at?_append_ev hd, length_build]
      simp
    · rw [at?_ge_length (by rw [Entry.append_length, length_build]; omega)]
      rw [List.getElem?_eq_none (by simp; omega)]
      rfl

/-- A stored fact of `build es` is an entry of `es` (D82; for the origin lemmas). -/
theorem es_of_build_at {es : List (Entry F A)} {i : Nat} {f : F}
    (h : ((build es).at? i : Option (StE F)) = some ⟨LFact.user f⟩) : es[i]? = some (.st (.user f)) := by
  rw [at?_build_st hd] at h
  cases he : es[i]? with
  | none => simp [he] at h
  | some en => cases en <;> simp_all [Entry.st?]

/-- An event is logged at `i` iff the `i`-th entry is that event. -/
theorem eventLoggedAt_build (es : List (Entry F A)) (i : Nat) (ri : RuleInstance A) :
    (build es).EventLoggedAt ri i ↔ es[i]? = some (.ev ri) := by
  simp only [Trace.EventLoggedAt, at?_build_ev hd]
  cases h : es[i]? with
  | none => simp
  | some e => cases e <;> simp [Entry.ev?]

end Entries

/-! ## Fresh values of a step -/

section FreshVec

variable [Bytes.Def] [Bytes.Has Random.BytesPart.Functor]

/-- The fresh values of a rule instance whose step starts at index `base`. -/
def freshVec (base : Nat) : (n : Nat) → Vector Bytes n
  | 0 => #v[]
  | n + 1 => (freshVec base n).push (freshValue (base + n) 32)

theorem freshVec_get (base : Nat) : ∀ (n : Nat) (i : Nat) (hi : i < n),
    (freshVec base n)[i] = freshValue (base + i) 32
  | 0, i, hi => absurd hi (Nat.not_lt_zero _)
  | n + 1, i, hi => by
    simp only [freshVec]
    rcases Nat.lt_or_ge i n with h | h
    · rw [Vector.getElem_push_lt h]; exact freshVec_get base n i h
    · have : i = n := by omega
      subst this; simp

/-- Random values with different timestamps or sizes differ. -/
theorem freshValue_inj₂ {t t' s s' : Nat} (h : freshValue t s = freshValue t' s') : t = t' ∧ s = s' := by
  have := congrArg (fun b => b.view? Random.BytesPart.Functor) h
  simp only [freshValue, BytesView.view?_pack, Option.some.injEq,
    Random.BytesPart.Functor.mk.injEq] at this
  exact this

end FreshVec

/-! ## The entries of a successful rule step -/

section OkEntries

variable [Bytes.Def] {F A : Type}

/-- The entries that a successful rule step appends: its fresh values, its event, its
    conclusions and its outputs. -/
def okEntries (k : Nat) (inst : RuleInstance A) (concs : List F) (outs : List Bytes) : List (Entry F A) :=
  List.replicate k (Entry.rnd 32) ++ [.ev inst] ++ concs.map (fun f => .st (.user f)) ++ outs.map .net


variable {k : Nat} {inst : RuleInstance A} {concs : List F} {outs : List Bytes}

theorem okEntries_getElem? (j : Nat) :
    (okEntries k inst concs outs)[j]? =
      if j < k then some (.rnd 32) else if j = k then some (.ev inst)
      else if j < k + 1 + concs.length then (concs[j - (k + 1)]?).map (fun f => .st (.user f))
      else (outs[j - (k + 1 + concs.length)]?).map .net := by
  have hA : (List.replicate k (Entry.rnd 32 : Entry F A) ++ [Entry.ev inst]).length = k + 1 := by simp
  have hB : (List.replicate k (Entry.rnd 32 : Entry F A) ++ [Entry.ev inst] ++
      concs.map (fun f => Entry.st (.user f))).length = k + 1 + concs.length := by simp; omega
  simp only [okEntries]
  by_cases h1 : j < k
  · rw [if_pos h1, List.getElem?_append_left (by rw [hB]; omega), List.getElem?_append_left (by rw [hA]; omega),
      List.getElem?_append_left (by simp; omega)]
    simp [h1]
  · rw [if_neg h1]
    by_cases h2 : j = k
    · subst h2
      rw [if_pos rfl, List.getElem?_append_left (by rw [hB]; omega), List.getElem?_append_left (by rw [hA]; omega),
        List.getElem?_append_right (by simp)]
      simp
    · rw [if_neg h2]
      by_cases h3 : j < k + 1 + concs.length
      · rw [if_pos h3, List.getElem?_append_left (by rw [hB]; omega), List.getElem?_append_right (by rw [hA]; omega),
          hA, List.getElem?_map]
      · rw [if_neg h3, List.getElem?_append_right (by rw [hB]; omega), hB, List.getElem?_map]

theorem okEntries_length : (okEntries k inst concs outs).length = k + 1 + concs.length + outs.length := by
  simp [okEntries]; omega

theorem okEntries_ev (j : Nat) (ri : RuleInstance A) :
    (okEntries k inst concs outs)[j]? = some (.ev ri) ↔ j = k ∧ ri = inst := by
  rw [okEntries_getElem?]
  constructor
  · intro h
    split at h
    · simp at h
    · split at h
      · next hk => simp at h; exact ⟨hk, h.symm⟩
      · split at h
        · cases hc : concs[j - (k + 1)]? <;> simp [hc] at h
        · cases hc : outs[j - (k + 1 + concs.length)]? <;> simp [hc] at h
  · rintro ⟨rfl, rfl⟩; simp

theorem okEntries_net {j : Nat} {m : Bytes} (h : (okEntries k inst concs outs)[j]? = some (.net m)) :
    m ∈ outs := by
  rw [okEntries_getElem?] at h
  split at h
  · simp at h
  · split at h
    · simp at h
    · split at h
      · cases hc : concs[j - (k + 1)]? <;> simp [hc] at h
      · cases hc : outs[j - (k + 1 + concs.length)]? with
        | none => simp [hc] at h
        | some m' => simp [hc] at h; subst h; exact List.mem_of_getElem? hc

theorem okEntries_st (j : Nat) (hj : j < concs.length) :
    (okEntries k inst concs outs)[k + 1 + j]? = some (.st (.user concs[j])) := by
  rw [okEntries_getElem?, if_neg (by omega), if_neg (by omega), if_pos (by omega)]
  simp [show k + 1 + j - (k + 1) = j by omega, List.getElem?_eq_getElem hj]

end OkEntries

/-! ## Runs of the model's steps -/

section Runs

variable [Bytes.Def] [Bytes.Has Random.BytesPart.Functor]
variable {F A : Type} [DecidableEq F]
variable [ExecTrace.Def]
variable [ExecTrace.Has Network.TracePart.Exec] [ExecTrace.Has Random.TracePart.Exec]
variable [ExecTrace.Has (PersistentGlobalState.State.TracePart.Exec (LFact F))]
variable [ExecTrace.Has (ProtocolEvent.TracePart.Exec (RuleInstance A))]

/-- `x`, run on `tr`, gives `r` and the trace `tr'`. -/
def Runs {α : Type} (x : Traceful α) (tr : ExecTrace) (r : Option α) (tr' : ExecTrace) : Prop :=
  (x.run tr).1 = r ∧ (x.run tr).2.val = tr'

namespace Runs

variable {α β : Type} {tr tr1 tr2 : ExecTrace}

theorem bind_some {x : Traceful α} {f : α → Traceful β} {a : α} {r : Option β}
    (hx : Runs x tr (some a) tr1) (hf : Runs (f a) tr1 r tr2) : Runs (x >>= f) tr r tr2 := by
  obtain ⟨h1, h2⟩ := hx
  obtain ⟨h3, h4⟩ := hf
  simp only [Runs, Traceful.run, Bind.bind] at *
  generalize hxr : x tr = xr at h1 h2
  obtain ⟨o, trm⟩ := xr
  simp only at h1 h2
  subst h1 h2
  exact ⟨h3, h4⟩

theorem bind_none {x : Traceful α} {f : α → Traceful β}
    (hx : Runs x tr none tr1) : Runs (x >>= f) tr none tr1 := by
  obtain ⟨h1, h2⟩ := hx
  simp only [Runs, Traceful.run, Bind.bind] at *
  generalize hxr : x tr = xr at h1 h2
  obtain ⟨o, trm⟩ := xr
  simp only at h1 h2
  subst h1 h2
  exact ⟨rfl, rfl⟩

theorem pure (a : α) : Runs (Pure.pure a : Traceful α) tr (some a) tr := ⟨rfl, rfl⟩

theorem failure : Runs (Alternative.failure : Traceful α) tr none tr := ⟨rfl, rfl⟩

theorem appendEntry {EntryT : Type} [ExecTrace.Has EntryT] (e : EntryT) :
    Runs (DY.appendEntry e) tr (some tr.length) (tr.append e) := ⟨rfl, rfl⟩

theorem getEntry {EntryT : Type} [ExecTrace.Has EntryT] (h : Nat) :
    Runs (DY.getEntry (EntryT := EntryT) h) tr (tr.at? h) tr := ⟨rfl, rfl⟩

theorem guard_true {c : Prop} [Decidable c] (h : c) : Runs (guard c : Traceful Unit) tr (some ()) tr := by
  unfold guard; simp only [h, ↓reduceIte]; exact pure ()

theorem guard_false {c : Prop} [Decidable c] (h : ¬ c) : Runs (guard c : Traceful Unit) tr none tr := by
  unfold guard; simp only [h, ↓reduceIte]; exact failure

end Runs

/-- The premises check: each handle holds the premise's fact. -/
def checkOK (es : List (Entry F A)) (ps : List (Prem F × Nat)) : Bool :=
  ps.all fun (p, h) => es[h]?.bind Entry.st? == some p.fact


/-- The entries that a rule step appends: its fresh values, and if its premises check,
    its event, conclusions and outputs. -/
def stepEntries (r : Rule F A) (σ : r.Vars) (hs : List Nat) (es : List (Entry F A)) : List (Entry F A) :=
  let fr := freshVec es.length r.nFresh
  let ps := r.prems σ fr
  let base := List.replicate r.nFresh (Entry.rnd 32)
  if hs.length = ps.length ∧ checkOK (es ++ base) (ps.zip hs) = true then
    base ++ [.ev (mkInstance r.name (r.actions σ fr) ps hs)] ++
      (r.concs σ fr).map (fun f => .st (.user f)) ++ (r.outs σ fr).map .net
  else base

/-- The instance that rule `r` logs when its step starts at index `b`. -/
def Rule.instAt (r : Rule F A) (σ : r.Vars) (hs : List Nat) (b : Nat) : RuleInstance A :=
  mkInstance r.name (r.actions σ (freshVec b r.nFresh)) (r.prems σ (freshVec b r.nFresh)) hs

/-- The entries of a successful step of rule `r` that starts at index `b`. -/
def Rule.okAt (r : Rule F A) (σ : r.Vars) (hs : List Nat) (b : Nat) : List (Entry F A) :=
  okEntries r.nFresh (r.instAt σ hs b) (r.concs σ (freshVec b r.nFresh)) (r.outs σ (freshVec b r.nFresh))

/-- The premises of a step of rule `r` after the entries `es` check. -/
def Rule.checksAt (r : Rule F A) (σ : r.Vars) (hs : List Nat) (es : List (Entry F A)) : Prop :=
  hs.length = (r.prems σ (freshVec es.length r.nFresh)).length ∧
    checkOK es ((r.prems σ (freshVec es.length r.nFresh)).zip hs) = true

instance (r : Rule F A) (σ : r.Vars) (hs : List Nat) (es : List (Entry F A)) :
    Decidable (r.checksAt σ hs es) := by
  unfold Rule.checksAt; infer_instance

/-- The check ignores the step's own fresh values. -/
theorem checkOK_base (es : List (Entry F A)) (n : Nat) (ps : List (Prem F × Nat)) :
    checkOK (es ++ List.replicate n (Entry.rnd 32)) ps = checkOK es ps := by
  have key : ∀ h : Nat, (es ++ List.replicate n (Entry.rnd 32))[h]?.bind Entry.st? = es[h]?.bind Entry.st? := by
    intro h
    rcases Nat.lt_or_ge h es.length with hl | hl
    · rw [List.getElem?_append_left hl]
    · rw [List.getElem?_append_right hl, List.getElem?_eq_none hl]
      cases he : (List.replicate n (Entry.rnd 32 : Entry F A))[h - es.length]? with
      | none => rfl
      | some e => rw [(List.mem_replicate.1 (List.mem_of_getElem? he)).2]; rfl
  simp only [checkOK, key]

/-- **A rule step's entries**: its fresh values, and if its premises check, its event,
    conclusions and outputs. -/
theorem stepEntries_eq (r : Rule F A) (σ : r.Vars) (hs : List Nat) (es : List (Entry F A)) :
    stepEntries r σ hs es =
      if r.checksAt σ hs es then r.okAt σ hs es.length else List.replicate r.nFresh (Entry.rnd 32) := by
  simp only [stepEntries, Rule.checksAt, checkOK_base]
  rfl

/-- The event of `isend m`. -/
def isendInst (m : Bytes) : RuleInstance A :=
  { rule := "isend", actions := [LAction.K m], linear := [], persistent := [] }

variable (hd : TraceDisjoint F A)
include hd

theorem Runs.genRand (es : List (Entry F A)) (s : Nat) :
    Runs (Random.genRand s) (build es) (some (freshValue es.length s)) (build (es ++ [.rnd s])) := by
  unfold Random.genRand
  refine Runs.bind_some (Runs.appendEntry _) ?_
  rw [length_build, build_append]
  exact Runs.pure _

theorem Runs.genFresh (es : List (Entry F A)) : ∀ n,
    Runs (genFresh n) (build es) (some (freshVec es.length n)) (build (es ++ List.replicate n (.rnd 32)))
  | 0 => by simpa [Tamarin.genFresh, freshVec] using Runs.pure (tr := build es) (#v[] : Vector Bytes 0)
  | n + 1 => by
    unfold Tamarin.genFresh
    refine Runs.bind_some (Runs.genFresh es n) ?_
    refine Runs.bind_some (Runs.genRand hd _ 32) ?_
    have : es ++ List.replicate (n + 1) (Entry.rnd 32) = es ++ List.replicate n (.rnd 32) ++ [.rnd 32] := by
      simp [List.replicate_succ']
    rw [this]
    simp only [List.length_append, List.length_replicate]
    exact Runs.pure _

theorem Runs.storeFacts (es : List (Entry F A)) : ∀ fs : List (LFact F),
    Runs (Tamarin.storeFacts fs) (build es) (some ()) (build (es ++ fs.map .st))
  | [] => by simpa [Tamarin.storeFacts] using Runs.pure (tr := build es) ()
  | f :: fs => by
    unfold Tamarin.storeFacts
    refine Runs.bind_some (Runs.appendEntry (⟨f⟩ : StE F)) ?_
    have := Runs.storeFacts (es ++ [.st f]) fs
    rw [build_append] at this
    simp only [List.append_assoc, List.cons_append, List.nil_append] at this
    exact this

theorem Runs.sendAll (es : List (Entry F A)) : ∀ ms : List Bytes,
    Runs (Tamarin.sendAll ms) (build es) (some ()) (build (es ++ ms.map .net))
  | [] => by simpa [Tamarin.sendAll] using Runs.pure (tr := build es) ()
  | m :: ms => by
    unfold Tamarin.sendAll
    refine Runs.bind_some (Runs.appendEntry (⟨m⟩ : NetE)) ?_
    have := Runs.sendAll (es ++ [.net m]) ms
    rw [build_append] at this
    simp only [List.append_assoc, List.cons_append, List.nil_append] at this
    exact this

theorem Runs.logEvent (es : List (Entry F A)) (ev : RuleInstance A) :
    Runs (ProtocolEvent.logEvent ev) (build es) (some ()) (build (es ++ [.ev ev])) := by
  unfold ProtocolEvent.logEvent
  refine Runs.bind_some (Runs.appendEntry (⟨ev⟩ : EvE A)) ?_
  rw [build_append]
  exact Runs.pure _

theorem Runs.checkPrems (es : List (Entry F A)) : ∀ ps : List (Prem F × Nat),
    Runs (Tamarin.checkPrems ps) (build es) (if checkOK es ps then some () else none) (build es)
  | [] => by simpa [Tamarin.checkPrems, checkOK] using Runs.pure (tr := build es) ()
  | (p, h) :: rest => by
    unfold Tamarin.checkPrems
    unfold PersistentGlobalState.getGlobalState
    have hget := Runs.getEntry (EntryT := StE F) (tr := build es) h
    rw [at?_build_st hd] at hget
    cases he : es[h]?.bind Entry.st? with
    | none =>
      rw [he] at hget
      have : checkOK es ((p, h) :: rest) = false := by simp [checkOK, he]
      rw [this]
      exact Runs.bind_none (Runs.bind_none hget)
    | some f =>
      rw [he] at hget
      refine Runs.bind_some (Runs.bind_some hget (Runs.pure _)) ?_
      by_cases hf : f = p.fact
      · refine Runs.bind_some (Runs.guard_true hf) ?_
        have : checkOK es ((p, h) :: rest) = checkOK es rest := by simp [checkOK, he, hf]
        rw [this]
        exact Runs.checkPrems es rest
      · have : checkOK es ((p, h) :: rest) = false := by simp [checkOK, he, hf]
        rw [this]
        exact Runs.bind_none (Runs.guard_false hf)

theorem Runs.ruleStep (es : List (Entry F A)) (r : Rule F A) (σ : r.Vars) (hs : List Nat) :
    ∃ o, Runs (r.step σ hs) (build es) o (build (es ++ stepEntries r σ hs es)) := by
  unfold Tamarin.Rule.step stepEntries
  have hfr := Runs.genFresh hd es r.nFresh
  simp only
  by_cases hlen : hs.length = (r.prems σ (freshVec es.length r.nFresh)).length
  · by_cases hok : checkOK (es ++ List.replicate r.nFresh (.rnd 32))
        ((r.prems σ (freshVec es.length r.nFresh)).zip hs) = true
    · rw [if_pos (show _ ∧ _ from ⟨hlen, hok⟩)]
      refine ⟨some (), Runs.bind_some hfr (Runs.bind_some (Runs.guard_true hlen) ?_)⟩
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
    · rw [if_neg (fun h => hok h.2)]
      refine ⟨none, Runs.bind_some hfr (Runs.bind_some (Runs.guard_true hlen) ?_)⟩
      have hc := Runs.checkPrems hd (es ++ List.replicate r.nFresh (.rnd 32))
        ((r.prems σ (freshVec es.length r.nFresh)).zip hs)
      rw [if_neg hok] at hc
      exact Runs.bind_none hc
  · rw [if_neg (fun h => hlen h.1)]
    exact ⟨none, Runs.bind_some hfr (Runs.bind_none (Runs.guard_false hlen))⟩

variable [Trace.BaseAttackerKnows.Def] [Bytes.AttackerKnows.Def]

theorem Runs.isend (es : List (Entry F A)) (m : Bytes) :
    Runs (Tamarin.isend (F := F) (A := A) m) (build es) (some ())
      (build (es ++ [.ev (isendInst m), .st (.In m)])) := by
  unfold Tamarin.isend
  refine Runs.bind_some (Runs.logEvent hd es _) ?_
  refine Runs.bind_some (Runs.appendEntry (⟨LFact.In m⟩ : StE F)) ?_
  have : es ++ [Entry.ev (isendInst m), .st (.In m)] = es ++ [.ev (isendInst m)] ++ [.st (.In m)] := by simp
  rw [this]
  simp only [build_append, Entry.append, isendInst]
  exact Runs.pure _

theorem Runs.attackerRand (es : List (Entry F A)) (s : Nat) :
    Runs (Random.attackerGenRandAux s) (build es) (some (es.length + 1))
      (build (es ++ [.rnd s, .net (freshValue es.length s)])) := by
  unfold Random.attackerGenRandAux
  refine Runs.bind_some (Runs.genRand hd es s) ?_
  unfold Network.sendMessage
  have := Runs.appendEntry (tr := build (es ++ [.rnd s])) (⟨freshValue es.length s⟩ : NetE)
  rw [length_build] at this
  simp only [List.length_append, List.length_singleton] at this
  have e : es ++ [Entry.rnd s, .net (freshValue es.length s)] =
    es ++ [.rnd s] ++ [.net (freshValue es.length s)] := by simp
  rw [e]
  simp only [build_append, Entry.append] at this ⊢
  exact this

end Runs

/-! ## Reachable traces as lists of entries -/

section Reach

variable [Bytes.Def] [Bytes.Has Random.BytesPart.Functor]
variable {F A : Type} [DecidableEq F]
variable [ExecTrace.Def]
variable [ExecTrace.Has Network.TracePart.Exec] [ExecTrace.Has Random.TracePart.Exec]
variable [ExecTrace.Has (PersistentGlobalState.State.TracePart.Exec (LFact F))]
variable [ExecTrace.Has (ProtocolEvent.TracePart.Exec (RuleInstance A))]
variable [Trace.BaseAttackerKnows.Def] [Bytes.AttackerKnows.Def]

/-- The reachable traces of a theory with rules `rules`, as lists of entries: the
    attacker's random values, `isend`, and rule steps (with their precondition `wf`). -/
inductive ReachableE (rules : List (Rule F A)) : List (Entry F A) → Prop
  | nil : ReachableE rules []
  | rand (es : List (Entry F A)) (s : Nat) : ReachableE rules es →
      ReachableE rules (es ++ [.rnd s, .net (freshValue es.length s)])
  | isend (es : List (Entry F A)) (m : Bytes) : m.AttackerKnows (build es) → ReachableE rules es →
      ReachableE rules (es ++ [.ev (isendInst m), .st (.In m)])
  | rule (es : List (Entry F A)) (j : Fin rules.length) (σ : (rules.get j).Vars) (hs : List Nat) :
      (rules.get j).wf σ → ReachableE rules es →
      ReachableE rules (es ++ stepEntries (rules.get j) σ hs es)

variable (hd : TraceDisjoint F A)
include hd

/-- Every reachable trace is built from a list of entries of `ReachableE`. -/
theorem build_of_reachable {rules : List (Rule F A)} {tr : ExecTrace}
    (h : tr.Reachable (theoryTransition rules)) : ∃ es, tr = build es ∧ ReachableE rules es := by
  induction h with
  | base => exact ⟨[], rfl, .nil⟩
  | @step tr0 inp hpre _ ih =>
    obtain ⟨es, rfl, hes⟩ := ih
    obtain ⟨c, x⟩ := inp
    cases c with
    | random => exact ⟨_, (Runs.attackerRand hd es x).2, .rand es x hes⟩
    | isend => exact ⟨_, (Runs.isend hd es x).2, .isend es x hpre hes⟩
    | rule j =>
      obtain ⟨σ, hs⟩ := x
      obtain ⟨o, hrun⟩ := Runs.ruleStep hd es (rules.get j) σ hs
      exact ⟨_, hrun.2, .rule es j σ hs hpre hes⟩

/-- Every list of entries of `ReachableE` builds a reachable trace. -/
theorem reachable_of_reachableE {rules : List (Rule F A)} {es : List (Entry F A)}
    (h : ReachableE rules es) : (build es).Reachable (theoryTransition rules) := by
  induction h with
  | nil => exact .base
  | rand es s _ ih =>
    have hr := Trace.Reachable.step (config := theoryTransition rules) ⟨.random, s⟩ trivial ih
    have e : ((((theoryTransition rules).step ⟨.random, s⟩).snd).run (build es)).snd.val =
        build (es ++ [.rnd s, .net (freshValue es.length s)]) := (Runs.attackerRand hd es s).2
    rwa [e] at hr
  | isend es m hk _ ih =>
    have hr := Trace.Reachable.step (config := theoryTransition rules) ⟨.isend, m⟩ hk ih
    have e : ((((theoryTransition rules).step ⟨.isend, m⟩).snd).run (build es)).snd.val =
        build (es ++ [.ev (isendInst m), .st (.In m)]) := (Runs.isend hd es m).2
    rwa [e] at hr
  | rule es j σ hs hwf _ ih =>
    have hr := Trace.Reachable.step (config := theoryTransition rules) ⟨.rule j, (σ, hs)⟩ hwf ih
    obtain ⟨o, hrun⟩ := Runs.ruleStep hd es (rules.get j) σ hs
    have e : ((((theoryTransition rules).step ⟨.rule j, (σ, hs)⟩).snd).run (build es)).snd.val =
        build (es ++ stepEntries (rules.get j) σ hs es) := hrun.2
    rwa [e] at hr

end Reach

end Tamarin
