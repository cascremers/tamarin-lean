import TamarinShared.ProtocolProofs.SignatureOrigin

namespace Tamarin.Semantics.SignatureOccurrence
open Exposure
variable {E : List Equation}

noncomputable def exactPair (m k : Q E) : Marker E := by
  classical
  exact fun a b => decide (a = m ∧ b = k)

theorem exact_hit {m k : Q E} {σ : GSubst FV PV} {a b : TheoryTerm}
    (hit : value (exactPair m k) σ (.signature a b) ≠ clear) :
    (a.inst σ).cls E = m ∧ (b.inst σ).cls E = k := by
  classical
  by_cases eq : (a.inst σ).cls E = m ∧ (b.inst σ).cls E = k
  · exact eq
  · exact (hit (by funext p; simp [value,exactPair,eq,clear])).elim

theorem visible_clear {mark : Marker E} (ok : (model mark).Respects E) (σ : GSubst FV PV)
    {p : Fact TheoryTerm} {t : TheoryTerm} {s : Site} (arg : t ∈ p.args)
    (visible : s ∈ (encode t).fields) (clean : Clean mark ok (p.inst E σ)) :
    value mark σ s = clear := by
  have safe := clean _ (List.mem_map_of_mem arg)
  exact (encode t).clear_fields _ ((encode_sound mark σ t).trans safe) _ visible

/-- A signature visible in a premise supplies the initial occurrence for
the backwards proof, including when nested inside a pair. -/
theorem dirty_signature {mark : Marker E} (ok : (model mark).Respects E) (σ : GSubst FV PV)
    {p : Fact TheoryTerm} {t m k : TheoryTerm} (arg : t ∈ p.args)
    (visible : .signature m k ∈ (encode t).fields)
    (hit : mark ((m.inst σ).cls E) ((k.inst σ).cls E) = true) : ¬ Clean mark ok (p.inst E σ) := by
  intro clean
  have no := visible_clear ok σ arg visible clean
  have bit := congrFun no []
  change mark ((m.inst σ).cls E) ((k.inst σ).cls E) = false at bit
  simp [hit] at bit

end Tamarin.Semantics.SignatureOccurrence
