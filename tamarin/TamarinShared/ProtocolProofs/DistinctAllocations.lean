import TamarinShared.ProtocolProofs.FiringFresh

namespace Tamarin.Semantics

private def freshPattern (v : TheoryTerm) : Fact TheoryTerm := ⟨"Fr",false,[v]⟩

/-- If the two labels occur in one rule, their selected fields consume two
separate linear fresh premises, in either order. -/
def Rule.separatesAllocations (r : Rule) (a b : String) (i j : Nat) : Bool :=
  r.actions.all fun p => p.name != a || r.actions.all fun q => q.name != b ||
    ((p.args[i]?).any fun x => (q.args[j]?).any fun y =>
      decide ([freshPattern x, freshPattern y].Sublist r.premises) ||
      decide ([freshPattern y, freshPattern x].Sublist r.premises))

theorem Theory.distinct_allocations {T : Theory} {F P : Type} [PubConst P]
    {tr : Trace F P T.sig.equations} (valid : IsTrace T.sig T.protocolAndDeductionRules tr)
    (clean : T.protocolAndDeductionRules.all (fun r => r.conclusions.all (·.name != "Fr")) = true)
    (a b : String) (i j : Nat)
    (aFresh : (T.protocolAndDeductionRules ++ [freshRule]).all (·.freshArgument a i) = true)
    (bFresh : (T.protocolAndDeductionRules ++ [freshRule]).all (·.freshArgument b j) = true)
    (separate : (T.protocolAndDeductionRules ++ [freshRule]).all (·.separatesAllocations a b i j) = true)
    {f h : GFact F P T.sig.equations} (af : f.name = a) (bh : h.name = b)
    {x} (fx : f.args[i]? = some x) (hx : h.args[j]? = some x) {u v : Rat}
    (first : tr.actionOccursAt f u) (second : tr.actionOccursAt h v) : False := by
  have times := Theory.fresh_action_time valid clean i j (af ▸ aFresh) (bh ▸ bFresh) fx hx first second
  subst v
  obtain ⟨ep, he, σ, fire, eq⟩ := T.firing_of_action valid first
  obtain ⟨r, hr, hp⟩ := List.mem_flatMap.mp he
  obtain ⟨p, hp', rfl⟩ := List.mem_map.mp hp
  obtain ⟨q, hq, qeq⟩ := List.mem_map.mp (fire.actionsAt second)
  obtain rfl := eq
  obtain rfl := qeq
  change p.name = a at af
  change q.name = b at bh
  have hc := List.all_eq_true.mp (List.all_eq_true.mp separate r hr) p (List.mem_filter.mp hp').1
  simp [af] at hc
  have h := (hc q hq).resolve_left (fun ne => ne bh)
  cases ex : p.args[i]? with
  | none => simp [ex] at h
  | some s =>
    cases ey : q.args[j]? with
    | none => simp [ey] at h
    | some t =>
      simp only [Fact.inst,List.getElem?_map,ex,ey,Option.map_some,Option.some.injEq] at fx hx
      simp only [ex,ey,Option.any_some,Bool.or_eq_true,decide_eq_true_eq] at h
      rcases h with sub | sub
      · exact fire.distinctFreshPremises clean (sub.map (Fact.inst _ σ)) (fx.trans hx.symm)
      · exact fire.distinctFreshPremises clean (sub.map (Fact.inst _ σ)) (hx.trans fx.symm)

end Tamarin.Semantics
