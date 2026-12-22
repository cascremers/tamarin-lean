import TamarinShared.ProtocolProofs.SignatureSites
import TamarinShared.ProtocolProofs.ExposureFlow

namespace Tamarin.Semantics.SignatureOccurrence
open Exposure
variable {T : Theory} {tr : Trace FV PV T.sig.equations}

def Site.relevant : Site → Bool
  | .variable v => v.sort == .msg
  | .signature .. | .token .. => true

private theorem nat_clear {E} (mark : Marker E) {m : Msg FV PV} (h : m.IsNat) :
    ((model mark).eval m).2 = clear := by cases h <;> rfl

private theorem relevant_of_hit {E sig} (mark : Marker E) {σ : GSubst FV PV}
    (sorted : σ.RespectsSorts sig) (s : Site) (hit : value mark σ s ≠ clear) :
    s.relevant = true := by
  cases s with
  | signature | token => rfl
  | «variable» v =>
    have dom := sorted v
    cases h : v.sort <;> rw [h] at dom
    case msg => simp [Site.relevant,h]
    case nat => exact (hit (nat_clear mark dom)).elim
    all_goals
      obtain ⟨_,eq⟩ := dom
      apply False.elim
      apply hit
      change ((model mark).eval (σ v)).2 = clear
      rw [eq]
      rfl

def candidates (t : TheoryTerm) := (encode t).needs.filter Site.relevant

/-- A nonempty signature mark in the given term comes from an explicit
signature site or a message-sorted variable. -/
theorem candidate_of_mark {E sig} (mark : Marker E) {σ : GSubst FV PV} (sorted : σ.RespectsSorts sig)
    (t : TheoryTerm) (hit : ((model mark).eval (t.inst σ)).2 ≠ clear) :
    ∃ s ∈ candidates t, value mark σ s ≠ clear := by
  classical
  apply Classical.byContradiction
  intro absent
  simp only [not_exists,not_and,Classical.not_not] at absent
  apply hit
  rw [← encode_sound]
  apply Expr.clear_of_needs
  intro s mem
  apply Classical.byContradiction
  intro dirty
  exact dirty (absent s (List.mem_filter.mpr ⟨mem,relevant_of_hit mark sorted s dirty⟩))

def inputs (r : Rule) : List Site :=
  r.premises.flatMap (fun p => p.args.flatMap (fun t => (encode t).fields))

def obligations (rules : List Rule) : List (Rule × Site) :=
  rules.flatMap fun r => r.conclusions.flatMap fun c => c.args.flatMap fun t =>
    (((encode t).needs.filter fun s => s.relevant && !(inputs r).contains s).map (r, ·))

def Clean {E} (mark : Marker E) (ok : (model mark).Respects E) (p : GFact FV PV E) :=
  ∀ x ∈ p.args, ((model mark).onClass ok x).2 = clear

theorem site_or_input (mark : Marker T.sig.equations) (ok : (model mark).Respects T.sig.equations)
    {r : Rule} {rules : List Rule} (member : r ∈ rules) {σ : GSubst FV PV} (sorted : σ.RespectsSorts T.sig)
    {c} (hc : c ∈ r.conclusions) (bad : ¬ Clean mark ok (c.inst _ σ))
    (pre : ∀ p ∈ r.premises, Clean mark ok (p.inst _ σ)) :
    ∃ s, (r,s) ∈ obligations rules ∧ value mark σ s ≠ clear := by
  classical
  apply Classical.byContradiction
  intro no
  simp only [not_exists,not_and,Classical.not_not] at no
  apply bad
  rintro _ hx
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
  change ((model mark).eval (a.inst σ)).2 = clear
  rw [← encode_sound]
  apply Expr.clear_of_needs
  intro s hs
  apply Classical.byContradiction
  intro hit
  by_cases held : s ∈ inputs r
  · obtain ⟨p,hp,tmem⟩ := List.mem_flatMap.mp held
    obtain ⟨t,ht,field⟩ := List.mem_flatMap.mp tmem
    have clean := pre p hp ((t.inst σ).cls _) (List.mem_map_of_mem ht)
    exact hit ((encode t).clear_fields _ ((encode_sound mark σ t).trans clean) s field)
  · apply hit (no s ?_)
    exact List.mem_flatMap.mpr ⟨r,member,List.mem_flatMap.mpr ⟨c,hc,List.mem_flatMap.mpr ⟨a,ha,
      List.mem_map.mpr ⟨s,List.mem_filter.mpr ⟨hs,by simp [relevant_of_hit mark sorted s hit,held]⟩,rfl⟩⟩⟩⟩

/-- A marked premise has a strictly earlier firing that introduced a matching
signature, or an explicitly listed source of a message variable. -/
theorem earlier (mark : Marker T.sig.equations) (ok : (model mark).Respects T.sig.equations)
    {t r σ} (fire : FiringAt T tr t r σ) (p : Fact TheoryTerm) (hp : p ∈ r.premises)
    (bad : ¬ Clean mark ok (p.inst _ σ)) :
    ∃ ep ∈ obligations (T.protocolAndDeductionRules ++ [freshRule]), ∃ τ u,
      u < t ∧ FiringAt T tr u ep.1 τ ∧ value mark τ ep.2 ≠ clear := by
  classical
  let made := fun (t : Rat) (f : GFact FV PV T.sig.equations) =>
    ¬ Clean mark ok f → ∃ ep ∈ obligations (T.protocolAndDeductionRules ++ [freshRule]),
      ∃ τ u, u ≤ t ∧ FiringAt T tr u ep.1 τ ∧ value mark τ ep.2 ≠ clear
  obtain ⟨v,lt,has⟩ := fire.premise_invariant made (by
    intro t r σ here member ih c hc dirty
    by_cases pre : ∀ p ∈ r.premises, Clean mark ok (p.inst _ σ)
    · obtain ⟨s,hm,hit⟩ := site_or_input mark ok member here.sorted hc dirty pre
      exact ⟨(r,s),hm,σ,t,Rat.le_refl,here,hit⟩
    · simp only [Classical.not_forall] at pre
      obtain ⟨p,hp,unclean⟩ := pre
      obtain ⟨v,lt,src⟩ := ih p hp
      obtain ⟨ep,hm,τ,u,le,hf,hit⟩ := src unclean
      exact ⟨ep,hm,τ,u,Rat.le_trans le (Rat.le_of_lt lt),hf,hit⟩) p hp
  obtain ⟨ep,hm,τ,u,le,hf,hit⟩ := has bad
  exact ⟨ep,hm,τ,u,Std.lt_of_le_of_lt le lt,hf,hit⟩

end Tamarin.Semantics.SignatureOccurrence
