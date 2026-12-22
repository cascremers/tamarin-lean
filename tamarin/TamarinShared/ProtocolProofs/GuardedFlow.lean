import TamarinShared.ProtocolProofs.GuardedPolicies

namespace Tamarin.Semantics.GuardedEnvelope
open Exposure
variable {T : Theory} {tr : Trace FV PV T.sig.equations}

theorem clear_of_fresh (requests : Bool) {tag t r σ} {guard : Guard T.sig.equations} (fire : FiringAt T tr t r σ)
    (v : Var) (fresh : v.sort = .fresh) (clear : Exposure.env tag σ v = Exposure.clear) :
    GuardedEnvelope.env requests tag guard σ v = Exposure.clear := by
  have dom := fire.sorted v
  rw [fresh] at dom
  obtain ⟨n,value⟩ := dom
  unfold Exposure.env at clear
  unfold GuardedEnvelope.env
  rw [value] at clear ⊢
  exact clear

def Safe (requests : Bool) {E} (tag : Nat) (guard : Guard E) (ok : (model requests tag guard).Respects E) (cols : Columns)
    (p : GFact FV PV E) := ∀ x ∈ select cols p, ((model requests tag guard).onClass ok x).2 = clear

private theorem argument {α : Type} {cols : Columns} {p : Fact α} {x : α}
    (member : x ∈ select cols p) : x ∈ p.args := by
  obtain ⟨i,_,atIndex⟩ := List.mem_filterMap.mp member
  exact List.mem_of_getElem? atIndex

theorem preserves (requests : Bool) {tag guard} (ok : (model requests tag guard).Respects T.sig.equations) (cols : Columns)
    (extra : Extra) {t r σ} (fire : FiringAt T tr t r σ)
    (checked : check requests cols extra r (chosen requests r (actual requests guard σ)) = true)
    (free : ∀ v, extra r (chosen requests r (actual requests guard σ)) v = true → env requests tag guard σ v = clear)
    (pre : ∀ p ∈ r.premises, Safe requests tag guard ok cols (p.inst _ σ))
    (p : Fact TheoryTerm) (hp : p ∈ r.conclusions ++ r.actions) : Safe requests tag guard ok cols (p.inst _ σ) := by
  let chosenSites := chosen requests r (actual requests guard σ)
  intro x hx
  rw [select_inst] at hx
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
  change ((model requests tag guard).eval (a.inst σ)).2 = clear
  rw [← sound,← encoded requests (actual requests guard σ) (by simpa only [List.append_assoc] using List.mem_append_right r.premises hp) (argument ha)]
  apply Expr.clear_of_needs
  intro v hv
  have allowed := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp checked p hp) a ha) v hv
  simp only [Bool.or_eq_true,beq_iff_eq,List.contains_iff_mem] at allowed
  rcases allowed with (pub | input) | extraVar
  · have dom := fire.sorted v
    rw [pub] at dom
    obtain ⟨_,eq⟩ := dom
    unfold env
    rw [eq]
    rfl
  · obtain ⟨y,hy,field⟩ := List.mem_flatMap.mp input
    obtain ⟨q,hq,selected⟩ := List.mem_flatMap.mp hy
    have mem := List.mem_map_of_mem (f := fun t : TheoryTerm => (t.inst σ).cls T.sig.equations) selected
    rw [← select_inst] at mem
    have good := pre q hq _ mem
    rw [encoded requests (actual requests guard σ) (List.mem_append_left _ (List.mem_append_left _ hq)) (argument selected)] at field
    exact (encode requests (actual requests guard σ) y).clear_fields _ ((sound requests tag guard σ y).trans good) _ field
  · exact free v extraVar

/-- The guarded invariant holds at a premise even when the deduction that
supplied it has no action label in the trace. -/
theorem safePremise (requests : Bool) {tag guard} (ok : (model requests tag guard).Respects T.sig.equations)
    (cols : Columns) (extra : Extra)
    (checked : ∀ {t r σ}, FiringAt T tr t r σ → r ∈ T.protocolAndDeductionRules ++ [freshRule] →
      check requests cols extra r (chosen requests r (actual requests guard σ)) = true)
    (free : ∀ {t r σ}, FiringAt T tr t r σ → r ∈ T.protocolAndDeductionRules ++ [freshRule] →
      ∀ v, extra r (chosen requests r (actual requests guard σ)) v = true → env requests tag guard σ v = clear)
    {t r σ} (fire : FiringAt T tr t r σ) (p : Fact TheoryTerm) (hp : p ∈ r.premises) :
    Safe requests tag guard ok cols (p.inst _ σ) := by
  obtain ⟨_,_,safe⟩ := fire.premise_invariant (fun _ => Safe requests tag guard ok cols) (by
    intro t r ρ fired hr ih c hc
    exact preserves requests ok cols extra fired (checked fired hr) (free fired hr)
      (fun p hp => (ih p hp).choose_spec.2) c (List.mem_append_left _ hc)) p hp
  exact safe

end Tamarin.Semantics.GuardedEnvelope

namespace Tamarin.Semantics.GuardedResponse
open Exposure
variable {T : Theory} {tr : Trace FV PV T.sig.equations}
theorem clear_of_fresh {tag t r σ} {guard : Guard T.sig.equations} (fire : FiringAt T tr t r σ)
    (v : Var) (fresh : v.sort = .fresh) (clear : Exposure.env tag σ v = Exposure.clear) :
    GuardedResponse.env tag guard σ v = Exposure.clear :=
  GuardedEnvelope.clear_of_fresh false fire v fresh clear

abbrev Safe {E} (tag : Nat) (guard : Guard E) (ok : (model tag guard).Respects E) (cols : Columns)
    (p : GFact FV PV E) :=
  GuardedEnvelope.Safe false tag guard ok cols p

theorem preserves {tag guard} (ok : (model tag guard).Respects T.sig.equations) (cols : Columns)
    (extra : Extra) {t r σ} (fire : FiringAt T tr t r σ)
    (checked : check cols extra r (chosen r (actual guard σ)) = true)
    (free : ∀ v, extra r (chosen r (actual guard σ)) v = true → env tag guard σ v = clear)
    (pre : ∀ p ∈ r.premises, Safe tag guard ok cols (p.inst _ σ))
    (p : Fact TheoryTerm) (hp : p ∈ r.conclusions ++ r.actions) : Safe tag guard ok cols (p.inst _ σ) :=
  GuardedEnvelope.preserves false ok cols extra fire checked free pre p hp

end Tamarin.Semantics.GuardedResponse
