import TamarinShared.ProtocolProofs.ProjectionBefore

namespace Tamarin.Semantics.Exposure.ConditionalProjection
open ProjectionFlow

/-- Only use input fields that may supply an output field. A theory can further
restrict these dependencies by channel, session, or record identity. -/
def needs (ops : FunctionSymbolName → ArgumentView) (cols : Columns) (q : Fact TheoryTerm) :=
  (select cols q).flatMap fun t => (ProjectionFlow.encode ops t).needs

def fields (ops : FunctionSymbolName → ArgumentView) (cols : Columns) (p : Fact TheoryTerm) :=
  (select cols p).flatMap fun t => (ProjectionFlow.encode ops t).fields

abbrev Route := Rule → Fact TheoryTerm → Fact TheoryTerm → Bool
abbrev Extra := Rule → Fact TheoryTerm → Var → Bool

def linked (ops : FunctionSymbolName → ArgumentView) (cols : Columns) (route : Route)
    (r : Rule) (q p : Fact TheoryTerm) :=
  route r q p && (fields ops cols p).any ((needs ops cols q).contains ·)

def inputs (ops : FunctionSymbolName → ArgumentView) (cols : Columns) (route : Route)
    (r : Rule) (q : Fact TheoryTerm) :=
  (r.premises.filter (linked ops cols route r q)).flatMap (fields ops cols)

def check (ops : FunctionSymbolName → ArgumentView) (cols : Columns) (route : Route) (extra : Extra) (r : Rule) :=
  r.conclusions.all fun q => (needs ops cols q).all fun v =>
    v.sort == .pub || (inputs ops cols route r q).contains v || extra r q v

/-- Exempt facts can contain a protected value. Every dependency of an ordinary
output must either be ordinary too or have its selected input fields proved clear. -/
theorem preserves {T : Theory} {ops : FunctionSymbolName → ArgumentView} {atoms : FV → Bits}
    (ok : (algebra ops atoms).Respects T.sig.equations) (cols : Columns) (route : Route) (extra : Extra)
    {r : Rule} {σ : GSubst FV PV} (sorted : σ.RespectsSorts T.sig) (checked : check ops cols route extra r = true)
    (q : Fact TheoryTerm) (hq : q ∈ r.conclusions)
    (new : ∀ v, v ∈ needs ops cols q → extra r q v = true → environment ops atoms σ v = clear)
    (pre : ∀ p ∈ r.premises, linked ops cols route r q p = true → ProjectionFlow.Safe ok cols (p.inst _ σ)) :
    ProjectionFlow.Safe ok cols (q.inst _ σ) := by
  intro x hx
  rw [select_inst] at hx
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hx
  change (algebra ops atoms).eval (t.inst σ) = clear
  rw [← ProjectionFlow.sound]
  apply Expr.clear_of_needs
  intro v hv
  have required : v ∈ needs ops cols q := List.mem_flatMap.mpr ⟨t,ht,hv⟩
  have allowed := List.all_eq_true.mp (List.all_eq_true.mp checked q hq) v required
  simp only [Bool.or_eq_true,beq_iff_eq,List.contains_iff_mem] at allowed
  rcases allowed with (pubSort | input) | exception
  · have dom := sorted v
    rw [pubSort] at dom
    obtain ⟨a,eq⟩ := dom
    unfold environment
    rw [eq]
    rfl
  · obtain ⟨p,hp,field⟩ := List.mem_flatMap.mp input
    obtain ⟨u,hu,mem⟩ := List.mem_flatMap.mp field
    have selected := List.mem_map_of_mem (f := fun z : TheoryTerm => (z.inst σ).cls T.sig.equations) hu
    rw [← select_inst] at selected
    have inputClear := pre p (List.mem_filter.mp hp).1 (List.mem_filter.mp hp).2 _ selected
    exact (ProjectionFlow.encode ops u).clear_fields _ ((ProjectionFlow.sound ops atoms σ u).trans inputClear) v mem
  · exact new v required exception

end Tamarin.Semantics.Exposure.ConditionalProjection
