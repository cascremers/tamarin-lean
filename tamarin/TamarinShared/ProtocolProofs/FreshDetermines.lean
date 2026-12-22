import TamarinShared.ProtocolProofs.FreshAction

namespace Tamarin.Semantics

private theorem unique_named_action {F P : Type} [PubConst P] {sig : Signature} {rules : List Rule}
    {g : GroundRuleInstance F P sig.equations} (inst : IsGroundInstance sig rules g) (name : String)
    (one : rules.all (fun r => (r.actions.filter (·.name == name)).length ≤ 1) = true)
    {f h : GFact F P sig.equations} (hf : f ∈ g.actions) (hh : h ∈ g.actions)
    (left : f.name = name) (right : h.name = name) : f = h := by
  obtain ⟨r, hr, θ, _, rfl⟩ := inst
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hf
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hh
  have bound := of_decide_eq_true (List.all_eq_true.mp one r hr)
  change a.name = name at left
  change b.name = name at right
  have aIn : a ∈ r.actions.filter (·.name == name) := List.mem_filter.mpr ⟨ha, beq_iff_eq.mpr left⟩
  have bIn : b ∈ r.actions.filter (·.name == name) := List.mem_filter.mpr ⟨hb, beq_iff_eq.mpr right⟩
  generalize he : r.actions.filter (·.name == name) = acts at bound aIn bIn
  cases acts with
  | nil => contradiction
  | cons u us =>
    cases us with
    | nil => rw [List.mem_singleton.mp aIn, List.mem_singleton.mp bIn]
    | cons => simp at bound

/-- A trace letter determines the arguments of an action when each rule emits
at most one action with that name. -/
theorem Theory.sameTimeAction {T : Theory} {F P : Type} [PubConst P]
    {tr : Trace F P T.sig.equations} (valid : IsTrace T.sig T.protocolAndDeductionRules tr)
    (name : String) (one : (T.protocolAndDeductionRules ++ [freshRule]).all
      (fun r => (r.actions.filter (·.name == name)).length ≤ 1) = true)
    {f h : GFact F P T.sig.equations} (left : f.name = name) (right : h.name = name)
    {time : Rat} (first : tr.actionOccursAt f time) (second : tr.actionOccursAt h time) :
    f = h := by
  obtain ⟨ex, hv, rfl⟩ := valid
  obtain ⟨k, rfl, ⟨hk, hkl⟩, hf⟩ := first
  obtain ⟨l, same, _, hh⟩ := second
  obtain rfl : k = l := by exact_mod_cast same
  have bound : k ≤ ex.seq.length := by simpa [Execution.trace, traceOf_length] using hkl
  exact unique_named_action (followsSteps_instance hv.2.1 (k := k-1) (by omega))
    name one ((traceOf_at ex.seq hk bound f).mp hf) ((traceOf_at ex.seq hk bound h).mp hh) left right

/-- Two occurrences that consume the same fresh allocation come from the same
firing. If each rule contains at most one action of their name, their entire
argument lists agree. The allocation may occur inside a structured argument. -/
theorem Theory.action_determined_by_fresh {T : Theory} {F P : Type} [PubConst P]
    {tr : Trace F P T.sig.equations} (valid : IsTrace T.sig T.protocolAndDeductionRules tr)
    (clean : T.protocolAndDeductionRules.all (fun r => r.conclusions.all (·.name != "Fr")) = true)
    (name : String) (one : (T.protocolAndDeductionRules ++ [freshRule]).all
      (fun r => (r.actions.filter (·.name == name)).length ≤ 1) = true)
    (n : MsgE F P T.sig.equations) {f h : GFact F P T.sig.equations}
    (left : f.name = name) (right : h.name = name)
    (consumes : ∀ g, IsGroundInstance T.sig (T.protocolAndDeductionRules ++ [freshRule]) g →
      f ∈ g.actions ∨ h ∈ g.actions → ⟨"Fr", false, [n]⟩ ∈ g.premises)
    {p q : Rat} (first : tr.actionOccursAt f p) (second : tr.actionOccursAt h q) : f = h := by
  obtain ⟨ex, hv, rfl⟩ := valid
  obtain ⟨k, rfl, ⟨hk, hkl⟩, hf⟩ := first
  obtain ⟨l, rfl, ⟨hl, hll⟩, hh⟩ := second
  have bk : k ≤ ex.seq.length := by simpa [Execution.trace, traceOf_length] using hkl
  have bl : l ≤ ex.seq.length := by simpa [Execution.trace, traceOf_length] using hll
  have fa := (traceOf_at ex.seq hk bk f).mp hf
  have ha := (traceOf_at ex.seq hl bl h).mp hh
  have ki := followsSteps_instance hv.2.1 (k := k-1) (by omega)
  have li := followsSteps_instance hv.2.1 (k := l-1) (by omega)
  have indices := ex.fresh_consumers_unique hv (fun r hr s hs =>
    bne_iff_ne.mp (List.all_eq_true.mp (List.all_eq_true.mp clean r hr) s hs)) n
    (i := k-1) (j := l-1) (by omega) (by omega) (consumes _ ki (.inl fa)) (consumes _ li (.inr ha))
  have same : k = l := by omega
  subst l
  exact unique_named_action ki name one fa ha left right

end Tamarin.Semantics
