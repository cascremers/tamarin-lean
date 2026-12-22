import TamarinShared.ProtocolProofs.StateInvariant

namespace Tamarin.Semantics

def Theory.namedOutputs (T : Theory) (names : List String) : List (Rule × Fact TheoryTerm) :=
  (T.protocolAndDeductionRules ++ [freshRule]).flatMap fun r =>
    ((r.conclusions ++ r.actions).filter (fun f => names.contains f.name)).map (fun f => (r,f))

/-- Induction over the states of the book execution, with obligations only
for rules that produce one of the specified facts or actions. -/
theorem Theory.named_invariant {T : Theory} {F P : Type} [PubConst P] {tr : Trace F P T.sig.equations}
    (valid : IsTrace T.sig T.protocolAndDeductionRules tr) (names : List String)
    (I : List (MsgE F P T.sig.equations) → Prop)
    (preserves : ∀ ep ∈ T.namedOutputs names, ∀ σ : GSubst F P, σ.RespectsSorts T.sig →
      (∀ p ∈ ep.1.premises, p.name ∈ names → I (p.inst T.sig.equations σ).args) →
      I (ep.2.inst T.sig.equations σ).args)
    {f : GFact F P T.sig.equations} {t : Rat} (seen : tr.actionOccursAt f t) (hn : f.name ∈ names) : I f.args := by
  let ok (a : GFact F P T.sig.equations) := a.name ∈ names → I a.args
  apply Theory.action_invariant valid ok ok _ seen hn
  rintro _ ⟨r, hr, σ, sorted, rfl⟩ _ pre
  have output {p : Fact TheoryTerm} (hp : p ∈ r.conclusions ++ r.actions) : ok (p.inst _ σ) := by
    intro name
    exact preserves (r,p) (List.mem_flatMap.mpr ⟨r,hr,List.mem_map.mpr ⟨p,List.mem_filter.mpr
      ⟨hp,List.contains_iff_mem.mpr name⟩,rfl⟩⟩) σ sorted (fun q hq => pre _ (List.mem_map_of_mem hq))
  constructor
  · intro a ha
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp ha
    exact output (List.mem_append_left _ hp)
  · intro a ha
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp ha
    exact output (List.mem_append_right _ hp)

end Tamarin.Semantics
