import TamarinCertCore.FieldOrigin
import TamarinShared.ProtocolProofs.BranchingOrigins
import TamarinShared.ProtocolProofs.AllocationCheck

/-! Trace the first exposure of an allocated fresh value and recover
the issuing record from a premise that carries its key. -/
namespace Tamarin.Cert.FreshOrigin
open Tamarin.Semantics Exposure BranchingViews
open ConstructorOccurrence (Site Guard)
set_option autoImplicit false

/-- Track the fields outside an allocation's private state. In particular
a field containing a public image of a key can be tracked when the
argument view hides the key. The origin proof works for any selection. -/
def columns (views : FieldOrigin.Views) (rules : List Semantics.Rule)
    (issuer : Semantics.Rule) (key : Var) : Columns :=
  (FieldOrigin.allColumns rules).map fun (name,indices) =>
    (name, indices.filter fun i => name != "Fr" && issuer.conclusions.all fun f =>
      f.name != name || (f.args[i]?).all fun t =>
        !(needs views none t).contains (.variable key))

def skip (issuer : Semantics.Rule) (key : Var) (r : Semantics.Rule) : Site → Bool
  | .variable v => v.sort == .pub || v.sort == .nat || Execution.otherAllocation issuer key r v
  | _ => false

abbrev mark (n : FV) (x : FV) : Bits := fun _ => decide (x = n)
abbrev silent {E : List Equation} : Guard E := fun _ => false

variable {T : Theory} {ex : Execution FV PV T.sig.equations}

/-- If a tracked input contains the issued fresh value, some earlier rule
introduced it in a tracked output. Fresh allocations at other slots are
excluded by linearity. Which of the remaining sites may fire is a separate
obligation that can depend on restrictions of the complete trace. -/
theorem origin (ops : Operations T.sig.equations) (cols : Columns)
    (valid : ex.Valid T.sig T.protocolAndDeductionRules)
    {issuer : Semantics.Rule} {j : Nat} {τ : GSubst FV PV}
    (issue : Execution.Fired T ex j issuer τ)
    (clean : T.protocolAndDeductionRules.all (fun r => r.conclusions.all (·.name != "Fr")))
    (unique : (T.protocolAndDeductionRules ++ [freshRule]).filter
      (fun r => r.conclusions.map Fact.name == issuer.conclusions.map Fact.name) = [issuer])
    {key : Var} {slot : Nat} (atSlot : issuer.premises[slot]? = some (Execution.freshSlot key))
    {n : FV} (raw : τ key = .fresh n)
    (law : (model ops none silent (mark n)).Respects T.sig.equations)
    {i : Nat} {r : Semantics.Rule} {σ : GSubst FV PV}
    (use : Execution.Fired T ex i r σ) {p : Fact TheoryTerm} (mem : p ∈ r.premises)
    (seen : (τ key).cls T.sig.equations ∈ select cols (p.inst _ σ)) :
    ∃ ep ∈ sites ops none cols (skip issuer key) (T.protocolAndDeductionRules ++ [freshRule]),
      ∃ ρ u, u < i ∧ Execution.Fired T ex u ep.1 ρ ∧
        value ops none silent (mark n) ρ ep.2 ≠ clear := by
  have dirty : ¬ Clear ops none silent (mark n) law cols (p.inst _ σ) := by
    intro h
    have off := h _ seen
    rw [raw] at off
    have eq := congrFun off []
    change decide (n = n) = false at eq
    simp at eq
  refine earlier ops _ _ _ law cols _ valid ?_ use (Nat.le_refl _) p mem dirty
  intro u a ρ _ step member s skipped
  cases s with
  | application => contradiction
  | «variable» v =>
    have sorted := step.sorted v
    change ((model ops none silent (mark n)).eval (ρ v)).2 = clear
    simp only [skip,Bool.or_eq_true,beq_iff_eq] at skipped
    rcases skipped with (pub | nat) | other
    · rw [pub] at sorted
      obtain ⟨_,eq⟩ := sorted
      rw [eq]; rfl
    · rw [nat] at sorted
      exact FieldOrigin.natural ops none silent (mark n) (by decide) (by decide) sorted
    · rw [Execution.otherAllocation_fresh other] at sorted
      obtain ⟨m,eq⟩ := sorted
      rw [eq]
      funext path
      apply decide_eq_false
      rintro rfl
      exact step.otherAllocation_ne issue valid clean unique atSlot member other
        (congrArg (Msg.cls T.sig.equations) (eq.trans raw.symm))

theorem fresh_match {sig : Semantics.Signature} (ops : Operations sig.equations) {ρ : GSubst FV PV} {n : FV} {v : Var}
    (sorted : ρ.RespectsSorts sig) (hv : v.sort = .fresh)
    (hit : value ops none silent (mark n) ρ (.variable v) ≠ clear) : ρ v = .fresh n := by
  have dom := sorted v
  rw [hv] at dom
  obtain ⟨m,h⟩ := dom
  rw [h]
  by_cases hm : m = n
  · rw [hm]
  · apply False.elim
    apply hit
    change ((model ops none silent (mark n)).eval (ρ v)).2 = clear
    rw [h]
    funext p
    exact decide_eq_false hm

/-- A fact carrying an allocated key also identifies the rest of its
issuing record. The same slot in a second instance must have come from
the same firing because both instances consumed the same allocation. -/
theorem issued_record
    (valid : ex.Valid T.sig T.protocolAndDeductionRules)
    (clean : T.protocolAndDeductionRules.all (fun r => r.conclusions.all (·.name != "Fr")))
    {issuer r : Semantics.Rule} {i j : Nat} {σ τ : GSubst FV PV}
    (issue : Execution.Fired T ex j issuer τ)
    (use : Execution.Fired T ex i r σ)
    {p c : Fact TheoryTerm} (mem : p ∈ r.premises)
    (producer : T.producers p.name = [(issuer,c)])
    {out : Nat} (pos : issuer.conclusions[out]? = some c)
    {key : Var} (alloc : Execution.freshSlot key ∈ issuer.premises)
    {field : Nat} (atKey : c.args[field]? = some (.var key))
    (same : (p.inst _ σ).args[field]? = some ((τ key).cls T.sig.equations)) :
    p.inst T.sig.equations σ = c.inst T.sig.equations τ := by
  obtain ⟨ep,h,ρ,k,_,made,he⟩ := use.origin valid p mem
  rw [producer, List.mem_singleton] at h
  subst ep
  change c.inst _ ρ = _ at he
  rw [← he] at same
  simp only [Fact.inst, List.getElem?_map, atKey, Option.map_some,
    Term.inst_var, Option.some.injEq] at same
  have ground := made.sameAllocation issue valid clean same
    (List.mem_map_of_mem (f := Fact.inst _ ρ) alloc)
    (List.mem_map_of_mem (f := Fact.inst _ τ) alloc)
  have record := congrArg (fun g : GroundRuleInstance FV PV T.sig.equations =>
    g.conclusions[out]?) ground
  change (issuer.inst _ ρ).conclusions[out]? = _ at record
  rw [← he]
  simpa only [Rule.inst, List.getElem?_map, pos, Option.map_some, Option.some.injEq] using record

end Tamarin.Cert.FreshOrigin
