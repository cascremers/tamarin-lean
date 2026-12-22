import TamarinShared.ProtocolProofs.ExposureFlow

namespace Tamarin.Semantics.Exposure

variable {T : Theory} {tr : Trace FV PV T.sig.equations} {tag : Nat}

/-- A rule may use confidentiality of a premise of any strictly earlier firing,
for example when it follows a request body back through several redirect steps. -/
def EarlierSafe (ok : (model tag).Respects T.sig.equations) (cols : Columns)
    (tr : Trace FV PV T.sig.equations) (cutoff : Rat) : Prop :=
  ∀ {t r σ}, FiringAt T tr t r σ → t < cutoff →
    ∀ p ∈ r.premises, Safe ok cols (p.inst _ σ)

theorem safeActionFromHistory (ok : (model tag).Respects T.sig.equations) (cols : Columns)
    (extra : Rule → Var → Bool)
    (checked : (T.protocolAndDeductionRules ++ [freshRule]).all (checkedUsing cols extra) = true)
    (recover : ∀ {t r σ}, FiringAt T tr t r σ → r ∈ T.protocolAndDeductionRules ++ [freshRule] →
      EarlierSafe ok cols tr t →
      ∀ v, extra r v = true → env tag σ v = clear)
    (valid : IsTrace T.sig T.protocolAndDeductionRules tr)
    {f t} (seen : tr.actionOccursAt f t) : Safe ok cols f := by
  have premises {u r σ} (fire : FiringAt T tr u r σ) : ∀ p ∈ r.premises, Safe ok cols (p.inst _ σ) := by
    apply fire.inductEarlier (fun _ s τ => ∀ p ∈ s.premises, Safe ok cols (p.inst _ τ))
    intro time rule subst here ih p hp
    obtain ⟨ep,hm,τ,w,before,made,eq⟩ := here.origin p hp
    obtain ⟨s,hs,ends⟩ := List.mem_flatMap.mp hm
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp ends
    rw [← eq]
    exact preservesUsing made ok cols extra (List.all_eq_true.mp checked s hs)
      (recover made hs (fun earlier lt => ih earlier (Std.lt_trans lt before)))
      (ih made before) c (List.mem_append_left _ (List.mem_filter.mp hc).1)
  obtain ⟨ep,hm,σ,fire,rfl⟩ := T.firing_of_action valid seen
  obtain ⟨r,hr,acts⟩ := List.mem_flatMap.mp hm
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp acts
  exact preservesUsing fire ok cols extra (List.all_eq_true.mp checked r hr)
    (recover fire hr (fun earlier _ => premises earlier)) (premises fire) a
    (List.mem_append_right _ (List.mem_filter.mp ha).1)

end Tamarin.Semantics.Exposure
