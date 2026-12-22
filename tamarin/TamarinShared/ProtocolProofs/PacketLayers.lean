import TamarinShared.ProtocolProofs.PacketFields
import TamarinShared.ProtocolProofs.PremiseBefore

namespace Tamarin.Semantics.ConstructorOccurrence
open Exposure
variable {T : Theory} {ex : Execution FV PV T.sig.equations}

def PacketPolicy.inputs (P : PacketPolicy) (s : Pattern) (r : Rule) :=
  (r.premises.flatMap P.terms).flatMap fun t =>
    if s.recoverXor then (encode s t).recoverable else (encode s t).fields

def PacketPolicy.checkTerm (P : PacketPolicy) (s : Pattern) (extra : Rule → Site → Bool) (r : Rule) (t : TheoryTerm) :=
  (encode s t).needs.all fun site => !site.relevant || (P.inputs s r).contains site || extra r site

def PacketPolicy.check (P : PacketPolicy) (s : Pattern) (extra : Rule → Site → Bool) (r : Rule) :=
  r.conclusions.all fun c => P.compatible r c && (P.terms c).all (P.checkTerm s extra r)

private theorem checkedTerm (P : PacketPolicy) (s : Pattern) {g : Guard T.sig.equations}
    (laws : (model s g).Respects T.sig.equations) (pack : PacketLaws T.sig.equations) {extra}
    {i r σ} (fire : Execution.Fired T ex i r σ)
    (pre : ∀ q ∈ r.premises, P.Safe (fun x => ((model s g).onClass laws x).2) (q.inst _ σ))
    (allowed : ∀ site, extra r site = true → value s g σ site = clear) (t : TheoryTerm)
    (checked : P.checkTerm s extra r t = true) : ((model s g).eval (t.inst σ)).2 = clear := by
  rw [← sound]
  apply Expr.clear_of_needs
  intro site hs
  have bound := List.all_eq_true.mp checked site hs
  simp only [Bool.or_eq_true,Bool.not_eq_true',List.contains_iff_mem] at bound
  rcases bound with (no | input) | ok
  · cases site with
    | application => contradiction
    | «variable» v =>
      have dom := fire.sorted v
      cases eq : v.sort <;> rw [eq] at dom
      all_goals first
        | obtain ⟨_,same⟩ := dom; change ((model s g).eval (σ v)).2 = clear; rw [same]; rfl
        | simp [Site.relevant,eq] at no
  · obtain ⟨term,ht,field⟩ := List.mem_flatMap.mp input
    obtain ⟨p,hp,mem⟩ := List.mem_flatMap.mp ht
    have clean := (sound s g σ term).trans (P.input pack (pre p hp) term mem)
    split at field
    · exact (encode s term).clear_recoverable _ clean site field
    · exact (encode s term).clear_fields _ clean site field
  · exact allowed site ok

/-- Check each honest rule and every deduction rule against the packet policy.
The caller identifies the rules excluded by the source compromise exceptions. -/
noncomputable def PacketPolicy.layer (P : PacketPolicy) (valid : ex.Valid T.sig T.protocolAndDeductionRules)
    (s : Pattern) (g : Guard T.sig.equations) (laws : (model s g).Respects T.sig.equations) (pack : PacketLaws T.sig.equations)
    (extra : Rule → Site → Bool)
    (extraSound : ∀ {i r σ}, Execution.Fired T ex i r σ → ∀ site, extra r site = true → value s g σ site = clear)
    (checked : ∀ {i r σ}, Execution.Fired T ex i r σ → r ∈ T.protocolAndDeductionRules ++ [freshRule] → P.check s extra r = true) :
    Layer T ex := by
  let view := fun x => ((model s g).onClass laws x).2
  have inv {i r σ} (fire : Execution.Fired T ex i r σ) (p : Fact TheoryTerm) (mem : p ∈ r.premises) : P.Safe view (p.inst _ σ) := by
    apply fire.premiseBefore valid (cutoff := i) (P.Safe view) _ (Nat.le_refl i) p mem
    intro k rr τ _ step hr pre q hq
    have both := Bool.and_eq_true_iff.mp (List.all_eq_true.mp (checked step hr) q hq)
    exact P.output pack pre both.1 (fun t ht => checkedTerm P s laws pack step pre (extraSound step) t (List.all_eq_true.mp both.2 t ht))
  refine ⟨s,g,laws,P.columns,?_,P.checkTerm s extra,?_⟩
  · intro i r σ fire p mem
    exact (inv fire p mem).fields
  · intro i r σ fire t h
    exact checkedTerm P s laws pack fire (inv fire) (extraSound fire) t h

end Tamarin.Semantics.ConstructorOccurrence
