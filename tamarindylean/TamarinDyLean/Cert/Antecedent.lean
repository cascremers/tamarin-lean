import TamarinDyLean.Replay.Eval

/-! Read positive conjuncts of the antecedent. Other guards may be
ignored when a smaller set of hypotheses suffices. -/
namespace Tamarin.Cert.Antecedent
open Tamarin.Semantics TamarinDyLean
set_option autoImplicit false

def actions (g : Formula) : List (Fact TheoryTerm × TimepointVar) :=
  (conjuncts g).filterMap fun
    | .action a i => some (a,i)
    | _ => none

variable {F P : Type} [PubConst P] {sig : Signature}
  {tr : Trace F P sig.equations} {θ : Valuation F P} {g : Formula}

theorem conjunct (hg : Sat sig tr θ g) {p : Formula} (hp : p ∈ conjuncts g) : Sat sig tr θ p := by
  induction g with
  | and a b ia ib =>
    rw [conjuncts,List.mem_append] at hp
    exact hp.elim (ia hg.1) (ib hg.2)
  | _ => simp only [conjuncts,List.mem_singleton] at hp; subst p; exact hg

theorem occurs (hg : Sat sig tr θ g) {a : Fact TheoryTerm} {i : TimepointVar}
    (h : (a,i) ∈ actions g) : tr.actionOccursAt (a.inst _ θ.msg) (θ.time i) := by
  obtain ⟨p,hp,eq⟩ := List.mem_filterMap.mp h
  cases p <;> try contradiction
  cases eq
  exact conjunct hg hp

end Tamarin.Cert.Antecedent
