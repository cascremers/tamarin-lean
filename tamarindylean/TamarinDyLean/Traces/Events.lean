/-
  Decidable views of a concrete trace.

  `ActionAt`, `Linear` and the other shapes of lemmas (`Semantics/Model.lean`) quantify over
  the events of a trace. For a concrete trace (one that the replay built from a trace of
  Tamarin, or a witness of an `exists-trace` lemma) the events are a finite list, and these
  statements can be decided by evaluation:
  * `events tr`: the rule-instance events of `tr`, with their indices (Tamarin's timepoints);
    `actionsOf tr`: its actions `(i, a)`, one for each `a @ #i`; `consumptions tr`: the linear
    facts that its rule instances consumed, as `(index, premise number, handle)`;
  * `actionAt_iff`: `ActionAt tr i a` iff `(i, a) ∈ actionsOf tr`; `forall_actionAt`: a
    property of all actions of `tr` holds if it holds of the list;
  * `linear_of_nodup`: `Linear A tr` holds if no handle occurs twice among `consumptions tr`.

  None of this is part of what a theory means: the definitions are in `Semantics/Model.lean`.
-/
import TamarinDyLean.Semantics.Model

namespace Tamarin

open DY

section Events

variable [Bytes.Def] {A : Type}
variable [ExecTrace.Def] [ExecTrace.Has (ProtocolEvent.TracePart.Exec (RuleInstance A))]

/-- All rule-instance events of a trace, with their indices. -/
def events (tr : ExecTrace) : List (Nat × RuleInstance A) :=
  (List.range tr.length).filterMap (fun i => (tr.eventAt? (RuleInstance A) i).map (i, ·))

def actionsOf (tr : ExecTrace) : List (Nat × LAction A) :=
  (events (A := A) tr).flatMap (fun e => e.2.actions.map (e.1, ·))

/-- All linear consumptions `(index, premise number, handle)`. -/
def consumptions (tr : ExecTrace) : List (Nat × Nat × Nat) :=
  (events (A := A) tr).flatMap (fun e => e.2.linear.zipIdx.map (fun p => (e.1, p.2, p.1)))

theorem mem_events (tr : ExecTrace) (i : Nat) (ri : RuleInstance A) :
    (i, ri) ∈ events tr ↔ tr.EventLoggedAt ri i := by
  constructor
  · intro h
    simp only [events, List.mem_filterMap, List.mem_range, Option.map_eq_some_iff] at h
    obtain ⟨j, _, ri', h1, h2⟩ := h
    simp only [Prod.mk.injEq] at h2
    obtain ⟨rfl, rfl⟩ := h2
    rw [Trace.eventLoggedAt_iff_eventAt?_eq_some]
    exact h1
  · intro h
    have hlt := Trace.lt_length_of_eventLoggedAt ri i tr h
    rw [Trace.eventLoggedAt_iff_eventAt?_eq_some] at h
    simp only [events, List.mem_filterMap, List.mem_range, Option.map_eq_some_iff]
    exact ⟨i, hlt, ri, h, rfl⟩

theorem actionAt_iff (tr : ExecTrace) (i : Nat) (a : LAction A) :
    ActionAt tr i a ↔ (i, a) ∈ actionsOf tr := by
  simp only [ActionAt, actionsOf, List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨ri, h, ha⟩
    exact ⟨(i, ri), (mem_events tr i ri).2 h, a, ha, rfl⟩
  · rintro ⟨⟨j, ri⟩, hmem, b, hb, hEq⟩
    simp only [Prod.mk.injEq] at hEq
    obtain ⟨rfl, rfl⟩ := hEq
    exact ⟨ri, (mem_events tr j ri).1 hmem, hb⟩

/-- To prove a property of all actions of a concrete trace, check the finite list. -/
theorem forall_actionAt (tr : ExecTrace) (P : Nat → LAction A → Prop)
    (h : ∀ p ∈ actionsOf tr, P p.1 p.2) : ∀ i a, ActionAt tr i a → P i a := by
  intro i a ha
  exact h (i, a) ((actionAt_iff tr i a).1 ha)

theorem mem_consumptions (tr : ExecTrace) (i k h : Nat) (ri : RuleInstance A)
    (hev : tr.EventLoggedAt ri i) (hk : ri.linear[k]? = some h) :
    (i, k, h) ∈ consumptions (A := A) tr := by
  simp only [consumptions, List.mem_flatMap, List.mem_map]
  refine ⟨(i, ri), (mem_events tr i ri).2 hev, (h, k), ?_, rfl⟩
  rw [List.mem_zipIdx_iff_getElem?]
  simpa using hk

omit [Bytes.Def] [ExecTrace.Def] in
/-- A function whose values on a list are pairwise different is injective on the list. -/
theorem eq_of_nodup_map {α : Type _} {β : Type _} {f : α → β} :
    ∀ {l : List α}, (l.map f).Nodup → ∀ {x y : α}, x ∈ l → y ∈ l → f x = f y → x = y
  | [], _, _, _, hx, _, _ => by cases hx
  | a :: l, h, x, y, hx, hy, he => by
    simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and] at h
    simp only [List.mem_cons] at hx hy
    rcases hx with rfl | hx <;> rcases hy with rfl | hy
    · rfl
    · exact absurd he.symm (h.1 y hy)
    · exact absurd he (h.1 x hx)
    · exact eq_of_nodup_map h.2 hx hy he

/-- `Linear` holds if no handle occurs twice among the consumptions (decidable). -/
theorem linear_of_nodup (tr : ExecTrace)
    (h : ((consumptions (A := A) tr).map (fun c => c.2.2)).Nodup) : Linear A tr := by
  intro i₁ i₂ k₁ k₂ hd r₁ r₂ h₁ h₂ hk₁ hk₂
  have m₁ := mem_consumptions tr i₁ k₁ hd r₁ h₁ hk₁
  have m₂ := mem_consumptions tr i₂ k₂ hd r₂ h₂ hk₂
  have := eq_of_nodup_map h m₁ m₂ rfl
  simp only [Prod.mk.injEq] at this
  exact ⟨this.1, this.2.1⟩

end Events

end Tamarin
