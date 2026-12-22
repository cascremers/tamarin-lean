/-
  Proof of design document §15.5, first layer: DyLean traces as lists of entries.

  Every trace of the DSL's model is built by appending four kinds of entries: sent
  messages, random values, stored facts and events (`Entry`, `build`). This file
  describes the model's steps (`ReachableL`), the attacker's knowledge (`KnowsL`), `Linear`
  and the formulas on such lists, and proves that the DSL's statement of a lemma is the
  same statement about lists (`dslHolds_iff`).

  This is the only part of the proof that depends on DyLean. It assumes three facts that
  hold by DyLean's construction but cannot be derived from its exported API
  (`DyLeanFacts`, design document §14): different kinds of trace entries are disjoint,
  and the attacker's knowledge and its base knowledge are exactly what the theory's parts
  contribute.
-/
import TamarinDyLean.Correspondence.Messages
import TamarinDyLean.Traces.Runs

set_option linter.unusedSectionVars false

namespace TamarinDyLean
open Tamarin Tamarin.Semantics

open DY

/-! ## Entries and runs, from the generic account (`TamarinDyLean/Traces/Runs.lean`) -/

section Entries

variable [Bytes.Def]

/-- The entries of the traces of the DSL's model. -/
abbrev Entry := Tamarin.Entry DFact DFact
abbrev StE := Tamarin.StE DFact
abbrev EvE := Tamarin.EvE DFact

variable [ExecTrace.Def]
variable [ExecTrace.Has Network.TracePart.Exec] [ExecTrace.Has Random.TracePart.Exec]
variable [ExecTrace.Has (PersistentGlobalState.State.TracePart.Exec (LFact DFact))]
variable [ExecTrace.Has (ProtocolEvent.TracePart.Exec (RuleInstance DFact))]

abbrev TraceDisjoint := Tamarin.TraceDisjoint DFact DFact

end Entries

/-! ## Reachability, the attacker's knowledge and statements on lists -/

section ListModel

variable [Bytes.Def] [Bytes.Has AppF]
variable [Bytes.Has Literal.BytesPart.Functor] [Bytes.Has Random.BytesPart.Functor]

/-- The attacker's knowledge on a list of entries: what was sent, all literals, public
    functions applied to known values, and (with multisets) elements of known unions. -/
inductive KnowsL (sig : Signature) (es : List Entry) : Bytes → Prop
  | sent {i : Nat} {m : Bytes} : es[i]? = some (.net m) → KnowsL sig es m
  | lit (l : ByteArray) : KnowsL sig es (Literal.literalToBytes l)
  | app (f : String) (args : List Bytes) : sig.canApply f args = true →
      (∀ x ∈ args, KnowsL sig es x) → KnowsL sig es (Tamarin.app sig f args)
  | elem {m x : Bytes} {args : List Bytes} : sig.multiset = true → KnowsL sig es m →
      m.view? AppF = some ⟨"union", args⟩ → x ∈ args → KnowsL sig es x
  | acElem {s : ACSym} {m x : Bytes} {args : List Bytes} : s ∈ sig.ac → s.elem.isSome = true →
      KnowsL sig es m → m.view? AppF = some ⟨s.name, args⟩ → x ∈ args → KnowsL sig es x

/-- The traces of the DSL's model of `T`, as lists of entries: the attacker's random
    values, `isend`, and rule steps (with their precondition `wf`). -/
inductive ReachableL (T : Theory) : List Entry → Prop
  | nil : ReachableL T []
  | rand (es : List Entry) (s : Nat) : ReachableL T es →
      ReachableL T (es ++ [.rnd s, .net (freshValue es.length s)])
  | isend (es : List Entry) (m : Bytes) : KnowsL T.sig es m → ReachableL T es →
      ReachableL T (es ++ [.ev (isendInst m), .st (.In m)])
  | rule (es : List Entry) (ru : Rule) (hru : ru ∈ T.rules) (σ : Var → Bytes) (hs : List Nat) :
      ru.wf T.sig σ → ReachableL T es →
      ReachableL T (es ++ stepEntries (ru.model T.sig) σ hs es)

/-- `Linear` on a list of entries: no linear handle is consumed twice. -/
def LinearL (es : List Entry) : Prop :=
  ∀ (i₁ i₂ k₁ k₂ h : Nat) (r₁ r₂ : RuleInstance DFact),
    es[i₁]? = some (.ev r₁) → es[i₂]? = some (.ev r₂) →
    r₁.linear[k₁]? = some h → r₂.linear[k₂]? = some h → i₁ = i₂ ∧ k₁ = k₂

/-- An action at index `i` of a list of entries. -/
def ActionAtL (es : List Entry) (i : Nat) (a : LAction DFact) : Prop :=
  ∃ ri, es[i]? = some (.ev ri) ∧ a ∈ ri.actions

open Tamarin.Semantics.Theory in
/-- A closed formula on a list of entries. -/
def _root_.Tamarin.Semantics.Theory.formulaL (T : Theory) (φ : Formula) (es : List Entry) : Prop :=
  φ.dsl T.sig (ActionAtL es) (fun _ => dflt) (fun _ => 0)

/-- The DSL's statement of a lemma, on lists of entries. -/
def HoldsL (T : Theory) (L : Lemma) : Prop :=
  match L.traceQuantifier with
  | .existsTrace =>
    ∃ es, ReachableL T es ∧ LinearL es ∧ (∀ ρ ∈ T.restrictions, T.formulaL ρ es) ∧ T.formulaL L.formula es
  | .allTraces =>
    ∀ es, ReachableL T es → LinearL es → (∀ ρ ∈ T.restrictions, T.formulaL ρ es) → T.formulaL L.formula es

variable [ExecTrace.Def]
variable [ExecTrace.Has Network.TracePart.Exec] [ExecTrace.Has Random.TracePart.Exec]
variable [ExecTrace.Has (PersistentGlobalState.State.TracePart.Exec (LFact DFact))]
variable [ExecTrace.Has (ProtocolEvent.TracePart.Exec (RuleInstance DFact))]
variable [Trace.BaseAttackerKnows.Def] [Bytes.AttackerKnows.Def]

/-- Facts about DyLean's construction that the proof assumes (design document §14): the
    kinds of trace entries are disjoint, the attacker's rules are exactly those of
    `Literal`, `Random` (none) and the theory's function symbols (`App.attackerKnows`),
    and its base knowledge is exactly what was sent. All three hold for the instances
    that the DSL creates with `#combine`, but follow only from its construction. -/
structure DyLeanFacts (sig : Signature) : Prop where
  trace : TraceDisjoint
  attacker : ∀ (p : Bytes → Prop) (b : Bytes), Bytes.AttackerKnows.Def.whole.Pred p b ↔
    (∃ l, b = Literal.literalToBytes l) ∨ (App.attackerKnows sig).Pred p b
  base : ∀ (tr : ExecTrace) (b : Bytes),
    tr.BaseAttackerKnows b ↔ ∃ i, (tr.at? i : Option NetE) = some ⟨b⟩

variable {sig : Signature} (hf : DyLeanFacts sig)
include hf

theorem baseKnows_build (es : List Entry) (b : Bytes) :
    (build es).BaseAttackerKnows b ↔ ∃ i : Nat, es[i]? = some (Entry.net b) := by
  rw [hf.base]
  constructor
  · rintro ⟨i, hi⟩
    rw [at?_build_net hf.trace] at hi
    refine ⟨i, ?_⟩
    cases he : es[i]? with
    | none => simp [he] at hi
    | some e => cases e <;> simp_all [Entry.net?]
  · rintro ⟨i, hi⟩
    exact ⟨i, by rw [at?_build_net hf.trace, hi]; rfl⟩

/-- The attacker's knowledge on a trace built from entries. -/
theorem attackerKnows_build (es : List Entry) (b : Bytes) :
    b.AttackerKnows (build es) ↔ KnowsL sig es b := by
  constructor
  · intro h
    refine Bytes.AttackerKnows.induction (KnowsL sig es) b (build es) ?_ ?_ h
    · intro x hx
      rcases (hf.attacker _ x).1 hx with ⟨l, rfl⟩ | happ
      · exact .lit l
      · rcases happ with ⟨f, args, hpub, rfl, hargs⟩ | ⟨hms, m, args, hm, hv, hx⟩ |
          ⟨s, hs, hel, m, args, hm, hv, hx⟩
        · exact .app f args hpub hargs
        · exact .elem hms hm hv hx
        · exact .acElem hs hel hm hv hx
    · intro x hx
      obtain ⟨i, hi⟩ := (baseKnows_build hf es x).1 hx
      exact .sent hi
  · intro h
    induction h with
    | sent hi => exact Bytes.AttackerKnows.of_base _ _ ((baseKnows_build hf es _).2 ⟨_, hi⟩)
    | lit l =>
      exact Bytes.AttackerKnows.of_operation Bytes.AttackerKnows.Def.whole _ _ ((hf.attacker _ _).2 (.inl ⟨l, rfl⟩))
    | app f args hpub _ ih =>
      exact Bytes.AttackerKnows.of_operation Bytes.AttackerKnows.Def.whole _ _
        ((hf.attacker _ _).2 (.inr (.inl ⟨f, args, hpub, rfl, ih⟩)))
    | elem hms _ hv hx ih =>
      exact Bytes.AttackerKnows.of_operation Bytes.AttackerKnows.Def.whole _ _
        ((hf.attacker _ _).2 (.inr (.inr (.inl ⟨hms, _, _, ih, hv, hx⟩))))
    | acElem hs hel _ hv hx ih =>
      exact Bytes.AttackerKnows.of_operation Bytes.AttackerKnows.Def.whole _ _
        ((hf.attacker _ _).2 (.inr (.inr (.inr ⟨_, hs, hel, _, _, ih, hv, hx⟩))))

end ListModel

/-! ## The DSL's statements are statements about lists -/

section Statements

variable [Bytes.Def] [Bytes.Has AppF]
variable [Bytes.Has Literal.BytesPart.Functor] [Bytes.Has Random.BytesPart.Functor]
variable [ExecTrace.Def]
variable [ExecTrace.Has Network.TracePart.Exec] [ExecTrace.Has Random.TracePart.Exec]
variable [ExecTrace.Has (PersistentGlobalState.State.TracePart.Exec (LFact DFact))]
variable [ExecTrace.Has (ProtocolEvent.TracePart.Exec (RuleInstance DFact))]
variable [Trace.BaseAttackerKnows.Def] [Bytes.AttackerKnows.Def]

/-- Equal rules with equal instantiations have equal steps, preconditions and entries. -/
theorem rule_congr
    {r₁ r₂ : Tamarin.Rule DFact DFact} (h : r₁ = r₂) {σ₁ : r₁.Vars} {σ₂ : r₂.Vars}
    (hσ : HEq σ₁ σ₂) :
    (∀ hs, r₁.step σ₁ hs = r₂.step σ₂ hs) ∧ (r₁.wf σ₁ ↔ r₂.wf σ₂) ∧
      (∀ hs es, stepEntries r₁ σ₁ hs es = stepEntries r₂ σ₂ hs es) := by
  subst h; cases hσ; exact ⟨fun _ => rfl, Iff.rfl, fun _ _ => rfl⟩

theorem get_map_model (T : Theory) (j : Fin (T.rules.map (Rule.model T.sig)).length) :
    (T.rules.map (Rule.model T.sig)).get j =
      Rule.model T.sig (T.rules[j.val]'(by simpa using j.isLt)) := by
  simp [List.get_eq_getElem]

variable {T : Theory} (hf : DyLeanFacts T.sig)
include hf

/-- Every reachable trace is built from a list of entries of `ReachableL`. -/
theorem build_of_reachable {tr : ExecTrace} (h : tr.Reachable T.transition) :
    ∃ es, tr = build es ∧ ReachableL T es := by
  induction h with
  | base => exact ⟨[], rfl, .nil⟩
  | @step tr0 inp hpre _ ih =>
    obtain ⟨es, rfl, hes⟩ := ih
    obtain ⟨c, x⟩ := inp
    cases c with
    | random =>
      exact ⟨_, (Runs.attackerRand hf.trace es x).2, .rand es x hes⟩
    | isend =>
      have hk : KnowsL T.sig es x := (attackerKnows_build hf es x).1 hpre
      exact ⟨_, (Runs.isend hf.trace es x).2, .isend es x hk hes⟩
    | rule j =>
      obtain ⟨σ, hs⟩ := x
      have hj := get_map_model T j
      have hmem : T.rules[j.val]'(by simpa using j.isLt) ∈ T.rules := List.getElem_mem _
      obtain ⟨hstep, hwf, hent⟩ := rule_congr hj (σ₂ := cast (congrArg Tamarin.Rule.Vars hj) σ)
        (cast_heq _ _).symm
      obtain ⟨o, hrun⟩ := Runs.ruleStep hf.trace es _ σ hs
      refine ⟨_, hrun.2, ?_⟩
      rw [hent hs es]
      exact .rule es _ hmem _ hs (hwf.1 hpre) hes

/-- Every list of entries of `ReachableL` builds a reachable trace. -/
theorem reachable_of_reachableL {es : List Entry} (h : ReachableL T es) :
    (build es).Reachable T.transition := by
  induction h with
  | nil => exact .base
  | rand es s _ ih =>
    have hr := Trace.Reachable.step (config := T.transition) ⟨.random, s⟩ trivial ih
    have e : ((((T.transition.step ⟨.random, s⟩).snd).run (build es)).snd : ExecTrace) =
        build (es ++ [.rnd s, .net (freshValue es.length s)]) := (Runs.attackerRand hf.trace es s).2
    rwa [e] at hr
  | isend es m hk _ ih =>
    have hr := Trace.Reachable.step (config := T.transition) ⟨.isend, m⟩
      ((attackerKnows_build hf es m).2 hk) ih
    have e : ((((T.transition.step ⟨.isend, m⟩).snd).run (build es)).snd : ExecTrace) =
        build (es ++ [.ev (isendInst m), .st (.In m)]) := (Runs.isend hf.trace es m).2
    rwa [e] at hr
  | rule es ru hru σ hs hwf _ ih =>
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hru
    let j : Fin (T.rules.map (Rule.model T.sig)).length := ⟨i, by simpa using hi⟩
    have hj : (T.rules.map (Rule.model T.sig)).get j = Rule.model T.sig T.rules[i] := get_map_model T j
    obtain ⟨hstep, hwf', hent⟩ := rule_congr hj (σ₁ := cast (congrArg Tamarin.Rule.Vars hj).symm σ)
      (cast_heq _ _)
    have hr := Trace.Reachable.step (config := T.transition)
      ⟨.rule j, (cast (congrArg Tamarin.Rule.Vars hj).symm σ, hs)⟩ (hwf'.2 hwf) ih
    obtain ⟨o, hrun⟩ := Runs.ruleStep hf.trace es ((T.rules.map (Rule.model T.sig)).get j)
      (cast (congrArg Tamarin.Rule.Vars hj).symm σ) hs
    have e : ((((T.transition.step ⟨.rule j, (cast (congrArg Tamarin.Rule.Vars hj).symm σ, hs)⟩).snd).run
        (build es)).snd : ExecTrace) = build (es ++ stepEntries (Rule.model T.sig T.rules[i]) σ hs es) := by
      rw [← hent hs es]; exact hrun.2
    rwa [e] at hr

theorem actionAt_build (es : List Entry) (i : Nat) (a : LAction DFact) :
    ActionAt (build es) i a ↔ ActionAtL es i a := by
  simp only [ActionAt, ActionAtL, eventLoggedAt_build hf.trace]

theorem formula_build (φ : Formula) (es : List Entry) : T.formula φ (build es) ↔ T.formulaL φ es := by
  have : (fun i a => ActionAt (build es) i a) = ActionAtL es := by
    funext i a; exact propext (actionAt_build hf es i a)
  simp only [Theory.formula, Theory.formulaL, this]

theorem linear_build (es : List Entry) : Linear DFact (build es) ↔ LinearL es := by
  simp only [Linear, LinearL, eventLoggedAt_build hf.trace]

/-- **First layer.** The DSL's statement of a lemma is a statement about lists of
    entries. -/
theorem dslHolds_iff (L : Lemma) : DSL.Holds T L ↔ HoldsL T L := by
  unfold DSL.Holds HoldsL AllTraces ExistsTrace Theory.restrictionsHold
  cases L.traceQuantifier
  case existsTrace =>
    constructor
    · rintro ⟨tr, hr, hl, hres, hφ⟩
      obtain ⟨es, rfl, hes⟩ := build_of_reachable hf hr
      exact ⟨es, hes, (linear_build hf es).1 hl, fun ρ hρ => (formula_build hf ρ es).1 (hres ρ hρ),
        (formula_build hf _ es).1 hφ⟩
    · rintro ⟨es, hes, hl, hres, hφ⟩
      exact ⟨build es, reachable_of_reachableL hf hes, (linear_build hf es).2 hl,
        fun ρ hρ => (formula_build hf ρ es).2 (hres ρ hρ), (formula_build hf _ es).2 hφ⟩
  case allTraces =>
    constructor
    · intro h es hes hl hres
      exact (formula_build hf _ es).1 (h (build es) (reachable_of_reachableL hf hes)
        ((linear_build hf es).2 hl) (fun ρ hρ => (formula_build hf ρ es).2 (hres ρ hρ)))
    · intro h tr hr hl hres
      obtain ⟨es, rfl, hes⟩ := build_of_reachable hf hr
      exact (formula_build hf _ es).2 (h es hes ((linear_build hf es).1 hl)
        (fun ρ hρ => (formula_build hf ρ es).1 (hres ρ hρ)))

end Statements

end TamarinDyLean
