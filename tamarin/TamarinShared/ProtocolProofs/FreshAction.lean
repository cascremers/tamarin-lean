import TamarinShared.ProtocolProofs.LinearUse

namespace Tamarin.Semantics

/-- Every emitter of this action consumes the fresh fact for its argument at
the selected index. A repeated action at a different index would spend it twice. -/
def Rule.freshArgument (r : Rule) (name : String) (index : Nat) : Bool :=
  r.actions.all fun p => p.name != name || (p.args[index]?).any fun t =>
    r.premises.contains ⟨"Fr", false, [t]⟩

theorem consumes_fresh_argument {F P : Type} [PubConst P] {E : List Equation}
    {sig : Signature} {R : List Rule} {g : GroundRuleInstance F P E}
    (inst : IsGroundInstance sig R g) {f : GFact F P E} (act : f ∈ g.actions) (index : Nat)
    (check : R.all (fun r => r.freshArgument f.name index) = true)
    {x} (arg : f.args[index]? = some x) : ⟨"Fr", false, [x]⟩ ∈ g.premises := by
  obtain ⟨r, hr, θ, _, rfl⟩ := inst
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp act
  have hc := List.all_eq_true.mp (List.all_eq_true.mp check r hr) p hp
  cases ht : p.args[index]? with
  | none => simp [Fact.inst, ht] at hc
  | some t =>
    have hm : r.premises.contains ⟨"Fr", false, [t]⟩ = true := by
      simpa [Fact.inst, ht] using hc
    simp only [Fact.inst, List.getElem?_map, ht, Option.map_some, Option.some.injEq] at arg
    subst x
    exact List.mem_map.mpr ⟨⟨"Fr", false, [t]⟩, List.contains_iff_mem.mp hm, rfl⟩

/-- Occurrence times agree whenever the two observed actions must consume the
same fresh allocation, including conditions on a particular argument value. -/
theorem Theory.time_of_fresh_consumption {T : Theory} {F P : Type} [PubConst P]
    {tr : Trace F P T.sig.equations} (valid : IsTrace T.sig T.protocolAndDeductionRules tr)
    (clean : T.protocolAndDeductionRules.all (fun r => r.conclusions.all (·.name != "Fr")) = true)
    {f g : GFact F P T.sig.equations} (x : MsgE F P T.sig.equations)
    (fromFirst : ∀ g, IsGroundInstance T.sig (T.protocolAndDeductionRules ++ [freshRule]) g →
      f ∈ g.actions → ⟨"Fr", false, [x]⟩ ∈ g.premises)
    (fromSecond : ∀ h, IsGroundInstance T.sig (T.protocolAndDeductionRules ++ [freshRule]) h →
      g ∈ h.actions → ⟨"Fr", false, [x]⟩ ∈ h.premises) {p q : Rat}
    (first : tr.actionOccursAt f p) (second : tr.actionOccursAt g q) : p = q := by
  obtain ⟨ex, hv, rfl⟩ := valid
  obtain ⟨k, rfl, ⟨hk, hkl⟩, hf⟩ := first
  obtain ⟨l, rfl, ⟨hl, hll⟩, hg⟩ := second
  have bk : k ≤ ex.seq.length := by simpa [Execution.trace, traceOf_length] using hkl
  have bl : l ≤ ex.seq.length := by simpa [Execution.trace, traceOf_length] using hll
  have eq := ex.fresh_consumers_unique hv (fun r hr s hs =>
    bne_iff_ne.mp (List.all_eq_true.mp (List.all_eq_true.mp clean r hr) s hs)) x
    (i := k-1) (j := l-1) (by omega) (by omega)
    (fromFirst _ (followsSteps_instance hv.2.1 (by omega)) ((traceOf_at ex.seq hk bk f).mp hf))
    (fromSecond _ (followsSteps_instance hv.2.1 (by omega)) ((traceOf_at ex.seq hl bl g).mp hg))
  exact congrArg Nat.cast (show k = l by omega)

theorem Theory.fresh_action_time {T : Theory} {F P : Type} [PubConst P]
    {tr : Trace F P T.sig.equations} (valid : IsTrace T.sig T.protocolAndDeductionRules tr)
    (clean : T.protocolAndDeductionRules.all (fun r => r.conclusions.all (·.name != "Fr")) = true)
    {f g : GFact F P T.sig.equations} (i j : Nat)
    (one : (T.protocolAndDeductionRules ++ [freshRule]).all (·.freshArgument f.name i) = true)
    (two : (T.protocolAndDeductionRules ++ [freshRule]).all (·.freshArgument g.name j) = true)
    {x} (fi : f.args[i]? = some x) (gj : g.args[j]? = some x) {p q : Rat}
    (first : tr.actionOccursAt f p) (second : tr.actionOccursAt g q) : p = q :=
  Theory.time_of_fresh_consumption valid clean x
    (fun _ inst act => consumes_fresh_argument inst act i one fi)
    (fun _ inst act => consumes_fresh_argument inst act j two gj) first second

end Tamarin.Semantics
