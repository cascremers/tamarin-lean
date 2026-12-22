import TamarinShared.ProtocolProofs.ConstructorFields

namespace Tamarin.Semantics.ConstructorOccurrence
open Exposure

/-- An observation is absent from every selected premise along this execution. -/
def Protected {T : Theory} (ex : Execution FV PV T.sig.equations) (symbol : Pattern) (guard : Guard T.sig.equations)
    (ok : (model symbol guard).Respects T.sig.equations) (cols : Columns) :=
  ∀ {i r σ}, Execution.Fired T ex i r σ → ∀ p ∈ r.premises, Clear guard ok cols (p.inst _ σ)

theorem protect {T : Theory} {ex : Execution FV PV T.sig.equations} {symbol guard ok cols}
    (valid : ex.Valid T.sig T.protocolAndDeductionRules)
    (exclude : ∀ ep ∈ obligations symbol cols (T.protocolAndDeductionRules ++ [freshRule]),
      ∀ {j τ}, Execution.Fired T ex j ep.1 τ → value symbol guard τ ep.2 = clear) :
    Protected ex symbol guard ok cols := by
  intro i r σ fire p mem
  apply Classical.byContradiction
  intro bad
  obtain ⟨ep,he,τ,j,_,made,hit⟩ := earlier symbol guard ok cols valid fire p mem bad
  exact hit (exclude ep he made)

theorem protectedInput {T : Theory} {ex : Execution FV PV T.sig.equations} {symbol guard ok cols}
    (prev : Protected ex symbol guard ok cols) {r i σ} (fire : Execution.Fired T ex i r σ)
    (s : Site) (h : s ∈ inputs symbol cols r) : value symbol guard σ s = clear := by
  obtain ⟨t,tm,field⟩ := List.mem_flatMap.mp h
  obtain ⟨p,hp,ht⟩ := List.mem_flatMap.mp tm
  have mem := List.mem_map_of_mem (f := fun t : TheoryTerm => (t.inst σ).cls T.sig.equations) ht
  rw [← select_inst] at mem
  have good := (sound symbol guard σ t).trans (prev fire p hp _ mem)
  split at field
  · exact (encode symbol t).clear_recoverable _ good s field
  · exact (encode symbol t).clear_fields _ good s field

def fromPremises (symbol : Pattern) (cols : Columns) (r : Rule) (t : TheoryTerm) : Bool :=
  (encode symbol t).needs.all fun s => !s.relevant || (inputs symbol cols r).contains s

theorem clearArgument {T : Theory} {ex : Execution FV PV T.sig.equations} {symbol guard ok cols}
    (prev : Protected ex symbol guard ok cols) {r i σ} (fire : Execution.Fired T ex i r σ)
    (t : TheoryTerm) (safe : fromPremises symbol cols r t = true) :
    ((model symbol guard).eval (t.inst σ)).2 = clear := by
  rw [← sound]
  apply Expr.clear_of_needs
  intro s hs
  have allow := List.all_eq_true.mp safe s hs
  cases s with
  | application args =>
    exact protectedInput prev fire _ (List.contains_iff_mem.mp allow)
  | «variable» v =>
    by_cases held : Site.variable v ∈ inputs symbol cols r
    · exact protectedInput prev fire _ held
    · have h : (Site.variable v).relevant = false := by simpa [List.contains_iff_mem,held] using allow
      change ((model symbol guard).eval (σ v)).2 = clear
      have dom := fire.sorted v
      cases eq : v.sort <;> rw [eq] at dom
      all_goals first
        | obtain ⟨_,same⟩ := dom; rw [same]; rfl
        | simp [Site.relevant,eq] at h

noncomputable def guardedBy {E} (symbol : Pattern) (guard : Guard E) (ok : (model symbol guard).Respects E)
    (arg : Nat) (path : List Bool) : Guard E := fun xs =>
  xs[arg]?.any fun x => ((model symbol guard).onClass ok x).2 path

end Tamarin.Semantics.ConstructorOccurrence
