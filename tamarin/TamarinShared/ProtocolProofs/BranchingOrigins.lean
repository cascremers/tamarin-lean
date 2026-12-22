import TamarinShared.ProtocolProofs.BranchingViews

namespace Tamarin.Semantics.BranchingViews
open Exposure
open ConstructorOccurrence (Site Guard Q)
variable {E : List Equation}

def inputs (ops : Operations E) (focus cols) (r : Rule) :=
  (r.premises.flatMap (select cols)).flatMap (fields ops.alternatives focus)

def sites (ops : Operations E) (focus cols) (ignore : Rule → Site → Bool) (rules : List Rule) :=
  rules.flatMap fun r => (r.conclusions.flatMap (select cols)).flatMap fun t =>
    ((needs ops.alternatives focus t).filter fun s => !ignore r s && !(inputs ops focus cols r).contains s).map (r, ·)

def Clear (ops : Operations E) (focus g atoms) (ok : (model ops focus g atoms).Respects E) (cols : Columns) (f : GFact FV PV E) :=
  ∀ x ∈ select cols f, ((model ops focus g atoms).onClass ok x).2 = clear

private theorem fromField (ops : Operations E) (focus g atoms) (ok : (model ops focus g atoms).Respects E)
    {σ : GSubst FV PV} {cols p t s} (selected : t ∈ select cols p) (site : s ∈ fields ops.alternatives focus t)
    (clean : Clear ops focus g atoms ok cols (p.inst E σ)) : value ops focus g atoms σ s = clear := by
  have mem := List.mem_map_of_mem (f := fun t : TheoryTerm => (t.inst σ).cls E) selected
  rw [← select_inst] at mem
  exact clear_fields ops focus g atoms σ (clean _ mem) site

theorem dirtyAt (ops : Operations E) (focus g atoms) (ok : (model ops focus g atoms).Respects E)
    {σ : GSubst FV PV} {cols p t s} (selected : t ∈ select cols p) (site : s ∈ fields ops.alternatives focus t)
    (hit : value ops focus g atoms σ s ≠ clear) : ¬ Clear ops focus g atoms ok cols (p.inst E σ) :=
  fun clean => hit (fromField ops focus g atoms ok selected site clean)

theorem earlier {T : Theory} {ex : Execution FV PV T.sig.equations} (ops : Operations T.sig.equations)
    (focus g atoms) (ok : (model ops focus g atoms).Respects T.sig.equations) (cols : Columns) (ignore : Rule → Site → Bool)
    (valid : ex.Valid T.sig T.protocolAndDeductionRules) {cutoff}
    (skipped : ∀ {i r σ}, i < cutoff → Execution.Fired T ex i r σ → r ∈ T.protocolAndDeductionRules ++ [freshRule] →
      ∀ s, ignore r s = true → value ops focus g atoms σ s = clear)
    {i r σ} (fire : Execution.Fired T ex i r σ) (bound : i ≤ cutoff) (p : Fact TheoryTerm) (mem : p ∈ r.premises)
    (dirty : ¬ Clear ops focus g atoms ok cols (p.inst _ σ)) :
    ∃ ep ∈ sites ops focus cols ignore (T.protocolAndDeductionRules ++ [freshRule]), ∃ τ j, j < i ∧
      Execution.Fired T ex j ep.1 τ ∧ value ops focus g atoms τ ep.2 ≠ clear := by
  classical
  induction i using Nat.strongRecOn generalizing r σ p with
  | ind i ih =>
    obtain ⟨ep,he,τ,j,lt,made,same⟩ := fire.origin valid p mem
    obtain ⟨s,hs,hm⟩ := List.mem_flatMap.mp he
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hm
    have produced := (List.mem_filter.mp hc).1
    rw [← same] at dirty
    by_cases pre : ∀ q ∈ s.premises, Clear ops focus g atoms ok cols (q.inst _ τ)
    · apply Classical.byContradiction
      intro no
      apply dirty
      rintro x hx
      rw [select_inst] at hx
      obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hx
      apply clear_of_needs ops focus g atoms τ t
      intro site need
      by_cases skip : ignore s site = true
      · exact skipped (by omega) made hs _ skip
      by_cases haveInput : site ∈ inputs ops focus cols s
      · obtain ⟨a,ha,field⟩ := List.mem_flatMap.mp haveInput
        obtain ⟨q,hq,selected⟩ := List.mem_flatMap.mp ha
        exact fromField ops focus g atoms ok selected field (pre q hq)
      · apply Classical.byContradiction
        intro hit
        apply no
        refine ⟨(s,site),List.mem_flatMap.mpr ⟨s,hs,List.mem_flatMap.mpr ⟨t,List.mem_flatMap.mpr ⟨c,produced,ht⟩,
          List.mem_map.mpr ⟨site,List.mem_filter.mpr ⟨need,?_⟩,rfl⟩⟩⟩,τ,j,lt,made,hit⟩
        simp [skip,List.contains_iff_mem,haveInput]
    · simp only [Classical.not_forall] at pre
      obtain ⟨q,hq,bad⟩ := pre
      obtain ⟨ep,hm,ρ,k,before,first,hit⟩ := ih j lt made (by omega) q hq bad
      exact ⟨ep,hm,ρ,k,by omega,first,hit⟩

end Tamarin.Semantics.BranchingViews
