/-
  The attacker's knowledge on lists of entries, for every theory.

  On a trace built from entries, DyLean's `AttackerKnows` is the inductive `KnowsE`: what
  was sent, all literals, the theory's public function symbols applied to known values
  (with its equations; a destructor only where an equation rewrites it), and, with multisets, elements of known unions
  (`attackerKnows_build`). This needs two facts about the instances that the DSL creates
  with `#combine` (`AttackerExact`): the attacker's rules are exactly those of `Literal`,
  `Random` (none) and the theory's function symbols, and its base knowledge is exactly
  what was sent. Both hold by construction but cannot be derived from DyLean's exported
  API (design document §14, item 19).
-/
import TamarinDyLean.Traces.Origin

set_option linter.unusedSectionVars false

namespace Tamarin

open Semantics

open DY

section Knows

variable [Bytes.Def] [Bytes.Has AppF]
variable [Bytes.Has Literal.BytesPart.Functor] [Bytes.Has Random.BytesPart.Functor]
variable {F A : Type}

/-- The attacker's knowledge on a list of entries. -/
inductive KnowsE (sig : Signature) (es : List (Entry F A)) : Bytes → Prop
  | sent {i : Nat} {m : Bytes} : es[i]? = some (.net m) → KnowsE sig es m
  | lit (l : ByteArray) : KnowsE sig es (Literal.literalToBytes l)
  | app (f : String) (args : List Bytes) : sig.canApply f args = true →
      (∀ x ∈ args, KnowsE sig es x) → KnowsE sig es (Tamarin.app sig f args)
  | elem {m x : Bytes} {args : List Bytes} : sig.multiset = true → KnowsE sig es m →
      m.view? AppF = some ⟨"union", args⟩ → x ∈ args → KnowsE sig es x
  | acElem {s : ACSym} {m x : Bytes} {args : List Bytes} : s ∈ sig.ac → s.elem.isSome = true →
      KnowsE sig es m → m.view? AppF = some ⟨s.name, args⟩ → x ∈ args → KnowsE sig es x

variable [DecidableEq F]
variable [ExecTrace.Def]
variable [ExecTrace.Has Network.TracePart.Exec] [ExecTrace.Has Random.TracePart.Exec]
variable [ExecTrace.Has (PersistentGlobalState.State.TracePart.Exec (LFact F))]
variable [ExecTrace.Has (ProtocolEvent.TracePart.Exec (RuleInstance A))]
variable [Trace.BaseAttackerKnows.Def] [Bytes.AttackerKnows.Def]

/-- The attacker of a generated theory: its rules are exactly those of `Literal`, `Random`
    (none) and the theory's function symbols, and its base knowledge is exactly what was
    sent. -/
structure AttackerExact (sig : Signature) : Prop where
  attacker : ∀ (p : Bytes → Prop) (b : Bytes), Bytes.AttackerKnows.Def.whole.Pred p b ↔
    (∃ l, b = Literal.literalToBytes l) ∨ (App.attackerKnows sig).Pred p b
  base : ∀ (tr : ExecTrace) (b : Bytes),
    tr.BaseAttackerKnows b ↔ ∃ i, (tr.at? i : Option NetE) = some ⟨b⟩

variable {sig : Signature} (hd : TraceDisjoint F A) (ha : AttackerExact sig)
include hd ha

theorem baseKnows_buildE (es : List (Entry F A)) (b : Bytes) :
    (build es).BaseAttackerKnows b ↔ ∃ i : Nat, es[i]? = some (Entry.net b) := by
  rw [ha.base]
  constructor
  · rintro ⟨i, hi⟩
    rw [at?_build_net hd] at hi
    refine ⟨i, ?_⟩
    cases he : es[i]? with
    | none => simp [he] at hi
    | some e => cases e <;> simp_all [Entry.net?]
  · rintro ⟨i, hi⟩
    exact ⟨i, by rw [at?_build_net hd, hi]; rfl⟩

/-- **The attacker's knowledge on a trace built from entries.** -/
theorem attackerKnows_buildE (es : List (Entry F A)) (b : Bytes) :
    b.AttackerKnows (build es) ↔ KnowsE sig es b := by
  constructor
  · intro h
    refine Bytes.AttackerKnows.induction (KnowsE sig es) b (build es) ?_ ?_ h
    · intro x hx
      rcases (ha.attacker _ x).1 hx with ⟨l, rfl⟩ | happ
      · exact .lit l
      · rcases happ with ⟨f, args, hpub, rfl, hargs⟩ | ⟨hms, m, args, hm, hv, hx⟩ |
          ⟨s, hs, hel, m, args, hm, hv, hx⟩
        · exact .app f args hpub hargs
        · exact .elem hms hm hv hx
        · exact .acElem hs hel hm hv hx
    · intro x hx
      obtain ⟨i, hi⟩ := (baseKnows_buildE hd ha es x).1 hx
      exact .sent hi
  · intro h
    induction h with
    | sent hi => exact Bytes.AttackerKnows.of_base _ _ ((baseKnows_buildE hd ha es _).2 ⟨_, hi⟩)
    | lit l =>
      exact Bytes.AttackerKnows.of_operation Bytes.AttackerKnows.Def.whole _ _ ((ha.attacker _ _).2 (.inl ⟨l, rfl⟩))
    | app f args hpub _ ih =>
      exact Bytes.AttackerKnows.of_operation Bytes.AttackerKnows.Def.whole _ _
        ((ha.attacker _ _).2 (.inr (.inl ⟨f, args, hpub, rfl, ih⟩)))
    | elem hms _ hv hx ih =>
      exact Bytes.AttackerKnows.of_operation Bytes.AttackerKnows.Def.whole _ _
        ((ha.attacker _ _).2 (.inr (.inr (.inl ⟨hms, _, _, ih, hv, hx⟩))))
    | acElem hs hel _ hv hx ih =>
      exact Bytes.AttackerKnows.of_operation Bytes.AttackerKnows.Def.whole _ _
        ((ha.attacker _ _).2 (.inr (.inr (.inr ⟨_, hs, hel, _, _, ih, hv, hx⟩))))

end Knows

end Tamarin
