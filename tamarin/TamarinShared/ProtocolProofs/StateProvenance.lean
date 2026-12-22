import TamarinShared.ProtocolProofs.FiringInduction
import TamarinShared.ProtocolProofs.TermProjection
import TamarinShared.ProtocolProofs.ExecutionInvariant

namespace Tamarin.Semantics.CausalPredecessor
namespace StateProvenance

/-- Select the first matching projection. Each model specifies which fields
of each state fact identify its session or its stored credential. -/
def key {α : Type} (A : KeyAlgebra α) (views : List TermProjection) (f : Fact α) :=
  views.findSome? (fun v => v.key A f)

theorem key_inst {F P : Type} [PubConst P] (E : List Equation) (views : List TermProjection)
    (f : Fact TheoryTerm) (σ : GSubst F P) :
    key (KeyExpr.classAlgebra F P E) views (f.inst E σ) =
      (key ⟨.pub,.app⟩ views f).map (List.map (fun x => (x.inst σ).cls E)) := by
  induction views with
  | nil => rfl
  | cons v vs ih =>
    unfold key at *
    simp only [List.findSome?_cons]
    have law := TermProjection.natural E v f σ
    change v.key (KeyExpr.classAlgebra F P E) (f.inst E σ) =
      (v.key ⟨.pub,.app⟩ f).map (List.map (fun x => (x.inst σ).cls E)) at law
    rw [law]
    cases v.key ⟨.pub,.app⟩ f <;> first | exact ih | rfl

local instance : DecidableEq Rule := fun a b =>
  decidable_of_iff (a.name = b.name ∧ a.premises = b.premises ∧ a.actions = b.actions ∧ a.conclusions = b.conclusions)
    (by cases a; cases b; simp)

private def provides (views : List TermProjection) (ps : List (Fact TheoryTerm)) (k : List TheoryTerm) :=
  ps.any fun p => key ⟨.pub,.app⟩ views p == some k

/-- A projected conclusion is either an origin or it inherits its fields from
a premise of the same firing. -/
def check (views : List TermProjection) (sources : List (Rule × Fact TheoryTerm)) (r : Rule) :=
  r.conclusions.all fun c => (key ⟨.pub,.app⟩ views c).all fun k =>
    sources.contains (r,c) || provides views r.premises k

variable {F P : Type} [PubConst P] {T : Theory} {tr : Trace F P T.sig.equations}

private theorem provides_inst (views : List TermProjection) (r : Rule) (σ : GSubst F P)
    {k : List TheoryTerm} (h : provides views r.premises k = true) :
    ∃ p ∈ r.premises, key (KeyExpr.classAlgebra F P T.sig.equations) views (p.inst _ σ) =
      some (k.map (fun x => (x.inst σ).cls T.sig.equations)) := by
  obtain ⟨p,hp,eq⟩ := List.any_eq_true.mp h
  exact ⟨p,hp,by rw [key_inst,beq_iff_eq.mp eq]; rfl⟩

theorem origin (views : List TermProjection) (sources : List (Rule × Fact TheoryTerm))
    (checked : (T.protocolAndDeductionRules ++ [freshRule]).all (check views sources) = true)
    {time r θ} (fire : FiringAt T tr time r θ) (p : Fact TheoryTerm) (hp : p ∈ r.premises)
    {k : List (MsgE F P T.sig.equations)}
    (held : key (KeyExpr.classAlgebra F P T.sig.equations) views (p.inst _ θ) = some k) :
    ∃ ep ∈ sources, ∃ σ t, t < time ∧ FiringAt T tr t ep.1 σ ∧
      key (KeyExpr.classAlgebra F P T.sig.equations) views (ep.2.inst _ σ) = some k := by
  let G := KeyExpr.classAlgebra F P T.sig.equations
  apply fire.inductEarlier (fun now rule subst => ∀ a ∈ rule.premises,
    key G views (a.inst _ subst) = some k → ∃ ep ∈ sources, ∃ σ t, t < now ∧
    FiringAt T tr t ep.1 σ ∧ key G views (ep.2.inst _ σ) = some k) _ p hp held
  intro now rule subst here ih a ha matchKey
  obtain ⟨ep,he,σ,u,lt,previous,eq⟩ := here.origin a ha
  have found : key G views (ep.2.inst _ σ) = some k := eq ▸ matchKey
  obtain ⟨s,hs,cs⟩ := List.mem_flatMap.mp he
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp cs
  have rawEq := found
  rw [show G = KeyExpr.classAlgebra F P T.sig.equations from rfl,key_inst,
    Option.map_eq_some_iff] at rawEq
  obtain ⟨raw,hraw,encoded⟩ := rawEq
  have localCheck := List.all_eq_true.mp (List.all_eq_true.mp checked s hs) c (List.mem_filter.mp hc).1
  change (key _ views c).all _ = true at localCheck
  rw [hraw] at localCheck
  rcases Bool.or_eq_true_iff.mp localCheck with start | inherit
  · exact ⟨(s,c),List.contains_iff_mem.mp start,σ,u,lt,previous,found⟩
  · obtain ⟨p,hp,carried⟩ := provides_inst (T := T) views s σ inherit
    obtain ⟨ep,mem,τ,v,before,atV,data⟩ := ih previous lt p hp (encoded ▸ carried)
    exact ⟨ep,mem,τ,v,Std.lt_trans before lt,atV,data⟩

/-- Recover the allocating rule on the same execution as the consumer. This
lets a later proof compare its fresh slots with another firing. -/
theorem originIn {ex : Execution F P T.sig.equations} (views : List TermProjection) (sources : List (Rule × Fact TheoryTerm))
    (checked : (T.protocolAndDeductionRules ++ [freshRule]).all (check views sources) = true)
    (valid : ex.Valid T.sig T.protocolAndDeductionRules) {i r θ} (fire : Execution.Fired T ex i r θ)
    (p : Fact TheoryTerm) (mem : p ∈ r.premises) {k : List (MsgE F P T.sig.equations)}
    (held : key (KeyExpr.classAlgebra F P T.sig.equations) views (p.inst _ θ) = some k) :
    ∃ ep ∈ sources, ∃ σ j, j < i ∧ Execution.Fired T ex j ep.1 σ ∧
      key (KeyExpr.classAlgebra F P T.sig.equations) views (ep.2.inst _ σ) = some k := by
  induction i using Nat.strongRecOn generalizing r θ p with
  | ind i ih =>
    obtain ⟨ep,he,σ,j,lt,previous,eq⟩ := fire.origin valid p mem
    obtain ⟨s,hs,cs⟩ := List.mem_flatMap.mp he
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp cs
    rw [← eq] at held
    have raw := held
    rw [key_inst,Option.map_eq_some_iff] at raw
    obtain ⟨terms,hraw,encoded⟩ := raw
    have localCheck := List.all_eq_true.mp (List.all_eq_true.mp checked s hs) c (List.mem_filter.mp hc).1
    change (key _ views c).all _ = true at localCheck
    rw [hraw] at localCheck
    rcases Bool.or_eq_true_iff.mp localCheck with start | inherit
    · exact ⟨(s,c),List.contains_iff_mem.mp start,σ,j,lt,previous,held⟩
    · obtain ⟨q,hq,carried⟩ := provides_inst (T := T) views s σ inherit
      obtain ⟨ep,member,τ,v,before,source,data⟩ := ih j lt previous q hq (encoded ▸ carried)
      exact ⟨ep,member,τ,v,by omega,source,data⟩

/-- Begin at the actual firing of an observed action, including actions
that appear in several different protocol rules. -/
theorem ofAction (target : TermProjection) (views : List TermProjection)
    (sources : List (Rule × Fact TheoryTerm))
    (checked : (T.protocolAndDeductionRules ++ [freshRule]).all (check views sources) = true)
    (starts : (T.emitters target.name).all (fun (r,a) =>
      (target.raw a).all (provides views r.premises)) = true)
    (valid : IsTrace T.sig T.protocolAndDeductionRules tr) {time : Rat} {f : GFact F P T.sig.equations}
    (seen : tr.actionOccursAt f time) (name : f.name = target.name) {k : List (MsgE F P T.sig.equations)}
    (held : TermProjection.ground _ target f = some k) :
    ∃ ep ∈ sources, ∃ σ t, t < time ∧ FiringAt T tr t ep.1 σ ∧
      key (KeyExpr.classAlgebra F P T.sig.equations) views (ep.2.inst _ σ) = some k := by
  obtain ⟨ep,he,σ,fire,rfl⟩ := T.firing_of_action valid seen
  rw [TermProjection.natural,Option.map_eq_some_iff] at held
  obtain ⟨raw,rawEq,rfl⟩ := held
  rw [name] at he
  have start := List.all_eq_true.mp starts ep he
  change (target.raw ep.2).all _ = true at start
  rw [rawEq] at start
  obtain ⟨p,hp,hk⟩ := provides_inst (T := T) views ep.1 σ start
  exact origin views sources checked fire p hp hk

end StateProvenance
end Tamarin.Semantics.CausalPredecessor
