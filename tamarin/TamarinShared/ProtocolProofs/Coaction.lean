import TamarinShared.ProtocolProofs.FiringOrigin

namespace Tamarin.Semantics

/-- Identify an observed action with the sole matching action pattern in a
specific firing. Other labels in the same trace letter may also occur. -/
theorem FiringAt.identify_action {T : Theory} {F P : Type} [PubConst P]
    {tr : Trace F P T.sig.equations} {t r σ} (fire : FiringAt T tr t r σ)
    {f : GFact F P T.sig.equations} (name : String) (hn : f.name = name)
    (p : Fact TheoryTerm) (onlyOne : r.actions.filter (·.name == name) = [p])
    (seen : tr.actionOccursAt f t) : p.inst T.sig.equations σ = f := by
  obtain ⟨a,ha,equal⟩ := List.mem_map.mp (fire.actionsAt seen)
  have an : a.name = name := (congrArg Fact.name equal).trans hn
  have mem : a ∈ r.actions.filter (·.name == name) := List.mem_filter.mpr ⟨ha,beq_iff_eq.mpr an⟩
  rw [onlyOne] at mem
  exact List.mem_singleton.mp mem ▸ equal

/-- Distinct labels cannot share a trace index if no rule emitting the first
label contains the second. -/
theorem Theory.exclusive_actions {T : Theory} {F P : Type} [PubConst P]
    {tr : Trace F P T.sig.equations} (valid : IsTrace T.sig T.protocolAndDeductionRules tr)
    {f g : GFact F P T.sig.equations} (first second : String)
    (left : f.name = first) (right : g.name = second)
    (check : (T.emitters first).all (fun ep => ep.1.actions.all (·.name != second)) = true)
    {t : Rat} (a : tr.actionOccursAt f t) (b : tr.actionOccursAt g t) : False := by
  obtain ⟨ep, he, σ, fire, _⟩ := T.firing_of_action valid a
  rw [left] at he
  obtain ⟨p,hp,equal⟩ := List.mem_map.mp (fire.actionsAt b)
  have different := bne_iff_ne.mp (List.all_eq_true.mp (List.all_eq_true.mp check ep he) p hp)
  exact different ((congrArg Fact.name equal).trans right)

/-- An action whose arguments are the first fields of another action occurs in
the same trace letter whenever their rule patterns have this relation. -/
theorem Theory.coaction_prefix {T : Theory} {F P : Type} [PubConst P] {tr : Trace F P T.sig.equations}
    (valid : IsTrace T.sig T.protocolAndDeductionRules tr) (source target : String) (width : Nat)
    (check : (T.emitters source).all (fun ep =>
      ep.1.actions.contains ⟨target,false,ep.2.args.take width⟩) = true)
    {args : List (MsgE F P T.sig.equations)} {t : Rat}
    (seen : tr.actionOccursAt ⟨source,false,args⟩ t) :
    tr.actionOccursAt ⟨target,false,args.take width⟩ t := by
  obtain ⟨ep, he, σ, fire, same⟩ := T.firing_of_action valid seen
  have act := fire.action _ (List.contains_iff_mem.mp (List.all_eq_true.mp check ep he))
  have fields := congrArg (fun f : GFact F P T.sig.equations => f.args.take width) same
  rw [← fields]
  simpa only [Fact.inst,List.map_take] using act

end Tamarin.Semantics
