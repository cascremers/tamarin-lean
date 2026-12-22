import TamarinShared.ProtocolProofs.FiringOrigin
import TamarinShared.ProtocolProofs.FreshAction

namespace Tamarin.Semantics

variable {T : Theory} {F P : Type} [PubConst P] {tr : Trace F P T.sig.equations}

theorem FiringAt.distinctFreshPremises {t r σ} (fire : FiringAt T tr t r σ)
    (clean : T.protocolAndDeductionRules.all (fun r => r.conclusions.all (·.name != "Fr")) = true)
    {x y : MsgE F P T.sig.equations}
    (two : [⟨"Fr",false,[x]⟩, ⟨"Fr",false,[y]⟩].Sublist (r.inst _ σ).premises) : x ≠ y := by
  classical
  letI : DecidableEq (GFact F P T.sig.equations) := fun a b => Classical.propDecidable (a = b)
  rintro rfl
  obtain ⟨_, ex, valid, _, k, hk, _, eq⟩ := fire
  have bound := ex.fresh_consumption_at valid (fun rr hr p hp =>
    bne_iff_ne.mp (List.all_eq_true.mp (List.all_eq_true.mp clean rr hr) p hp)) x hk
  let f : GFact F P T.sig.equations := ⟨"Fr",false,[x]⟩
  have sub := two.filter (fun p => !p.persistent)
  have lower := sub.count_le f
  change lfacts ex.seq[k].1.premises f ≤ 1 at bound
  rw [eq] at bound
  simp only [lfacts, Multiset.ofList] at bound
  change [f,f].count f ≤ _ at lower
  simp at lower
  exact (by decide : ¬ (2 ≤ 1)) (Nat.le_trans lower bound)

/-- Several actions at the same time can jointly identify the fresh name a rule consumed. -/
theorem FiringAt.timeOfObservedActions {t r σ} (fire : FiringAt T tr t r σ)
    (clean : T.protocolAndDeductionRules.all (fun r => r.conclusions.all (·.name != "Fr")) = true)
    {x : MsgE F P T.sig.equations} (here : ⟨"Fr",false,[x]⟩ ∈ (r.inst _ σ).premises)
    {f : GFact F P T.sig.equations}
    {u : Rat} (consumes : ∀ {g}, IsGroundInstance T.sig (T.protocolAndDeductionRules ++ [freshRule]) g →
      (∀ a, tr.actionOccursAt a u → a ∈ g.actions) → ⟨"Fr",false,[x]⟩ ∈ g.premises)
    (previous : tr.actionOccursAt f u) : u = t := by
  obtain ⟨_, ex, valid, rfl, k, hk, rfl, eq⟩ := fire
  obtain ⟨j, rfl, ⟨hj, hlen⟩, _⟩ := previous
  have bound : j ≤ ex.seq.length := by simpa [Execution.trace, traceOf_length] using hlen
  have prior := consumes (followsSteps_instance valid.2.1 (k := j-1) (by omega))
    (by
      intro a observed
      obtain ⟨v,equal,_,found⟩ := observed
      have index : j = v := by exact_mod_cast equal
      subst v
      exact (traceOf_at ex.seq hj bound a).mp found)
  have same := ex.fresh_consumers_unique valid (fun rr hr p hp =>
    bne_iff_ne.mp (List.all_eq_true.mp (List.all_eq_true.mp clean rr hr) p hp)) x hk (by omega) (eq ▸ here) prior
  exact_mod_cast (show j = k+1 by omega)

/-- A fresh premise and an observed action that consumed the same name identify one step. -/
theorem FiringAt.timeOfObservedConsumption {t r σ} (fire : FiringAt T tr t r σ)
    (clean : T.protocolAndDeductionRules.all (fun r => r.conclusions.all (·.name != "Fr")) = true)
    {x : MsgE F P T.sig.equations} (here : ⟨"Fr",false,[x]⟩ ∈ (r.inst _ σ).premises)
    {f : GFact F P T.sig.equations}
    (consumes : ∀ {g}, IsGroundInstance T.sig (T.protocolAndDeductionRules ++ [freshRule]) g →
      f ∈ g.actions → ⟨"Fr",false,[x]⟩ ∈ g.premises) {u : Rat}
    (previous : tr.actionOccursAt f u) : u = t :=
  fire.timeOfObservedActions clean here (fun inst actions => consumes inst (actions f previous)) previous

/-- A fresh premise and an observed action that consumed the same name identify one step. -/
theorem FiringAt.timeOfFreshAction {t r σ} (fire : FiringAt T tr t r σ)
    (clean : T.protocolAndDeductionRules.all (fun r => r.conclusions.all (·.name != "Fr")) = true)
    {x : MsgE F P T.sig.equations} (here : ⟨"Fr",false,[x]⟩ ∈ (r.inst _ σ).premises)
    {f : GFact F P T.sig.equations} (i : Nat)
    (check : (T.protocolAndDeductionRules ++ [freshRule]).all (·.freshArgument f.name i) = true)
    (arg : f.args[i]? = some x) {u : Rat}
    (previous : tr.actionOccursAt f u) : u = t :=
  fire.timeOfObservedConsumption clean here
    (fun inst act => consumes_fresh_argument inst act i check arg) previous

/-- A fresh premise at this firing cannot have been consumed by a preceding
action that determines the same fresh argument. -/
theorem FiringAt.excludesPriorFresh {t r σ} (fire : FiringAt T tr t r σ)
    (clean : T.protocolAndDeductionRules.all (fun r => r.conclusions.all (·.name != "Fr")) = true)
    {x : MsgE F P T.sig.equations} (here : ⟨"Fr",false,[x]⟩ ∈ (r.inst _ σ).premises)
    {f : GFact F P T.sig.equations} (i : Nat)
    (check : (T.protocolAndDeductionRules ++ [freshRule]).all (·.freshArgument f.name i) = true)
    (arg : f.args[i]? = some x) {u : Rat} (before : u < t) (previous : tr.actionOccursAt f u) : False := by
  exact (Rat.ne_of_lt before) (fire.timeOfFreshAction clean here i check arg previous)

end Tamarin.Semantics
