import TamarinShared.EquationList
import TamarinBridge.AlgebraEncoding
import TamarinShared.Equations.ConvergentCheck

/-! Kernel-checkable algebraic equality for the ground terms used in replay. -/
namespace Tamarin.Replay.Algebra

open Tamarin.Semantics

private def publicNames : GTerm → List String
  | .pub p => [p]
  | .fresh _ => []
  | .app _ args => args.flatMap publicNames

/-- The normal form of a ground term that the library computes, as a term of the library's
interface: the reply of `reduce`. -/
private def normal (e : Encoding) (T : TamarinAlgebra.Api.Theory) (fuel : Nat)
    (t : GTerm) : Option TamarinAlgebra.Api.Term := do
  let x ← e.ground t
  guard ((T.denote x).map ((e.names T).term (fun _ => .pub "")) = some t)
  let .answer y := TamarinAlgebra.Api.reduce T x fuel | none
  return y

private theorem normal_sound {e : Encoding} {T : TamarinAlgebra.Api.Theory} {fuel : Nat}
    {E : List Equation} {R : TamarinAlgebra.Problem T.Sig} (table : T.equations = some R)
    (laws : Laws (e.names T) E R) (cert : TamarinAlgebra.Api.certify T fuel = .accepted)
    {t : GTerm} {y : TamarinAlgebra.Api.Term} (h : normal e T fuel t = some y) :
    ∃ u, T.denote y = some u ∧ EqE E t ((e.names T).term (fun _ => .pub "") u) := by
  unfold normal at h
  cases hx : e.ground t with
  | none => simp [hx] at h
  | some x =>
    by_cases hi : (T.denote x).map ((e.names T).term (fun _ => .pub "")) = some t
    · cases ha : TamarinAlgebra.Api.reduce T x fuel with
      | answer y' =>
        have hy : y' = y := by simpa [-Option.map_eq_some_iff, hx, hi, ha, guard] using h
        subst hy
        obtain ⟨R', a, b, -, -, hb, -⟩ := TamarinAlgebra.Api.reduce_correct cert ha
        exact ⟨b, hb, of_reduce _ _ table laws hi (by simp [hb]) cert ha⟩
      | gaveUp | malformed => simp [-Option.map_eq_some_iff, hx, hi, ha, guard] at h
    · simp [-Option.map_eq_some_iff, hx, hi, guard, failure] at h

/-- Prepare the ground normaliser for differential tests. An error carries the
    certification report, or `none` if encoding failed before certification. -/
def referenceReducer (sig : Signature) (fuel : Nat) (certificationBudget : Nat := fuel) :
    Except (Option TamarinAlgebra.Api.CertifyReport) (GTerm → Option GTerm) := do
  let base := Encoding.ofSignature sig []
  let some T := base.theory sig | throw none
  match TamarinAlgebra.Api.certifyReport T certificationBudget with
  | .accepted => pure ()
  | report => throw (some report)
  return fun t => do
    let e := { base with publics := publicNames t }
    return (e.names T).term (fun _ => .pub "") (← T.denote (← normal e T fuel t))

private def checkTheory (e : Encoding) (T : TamarinAlgebra.Api.Theory) (E : List Equation)
    (t u : GTerm) (fuel : Nat) : Bool :=
  match T.equations with
  | none => false
  | some R =>
    e.basisChecks T E && R.all (ruleChecks (e.symbols T) E) &&
      match normal e T fuel t, normal e T fuel u with
      | some a, some b => T.equalModB a b
      | _, _ => false

private theorem checkTheory_sound {e : Encoding} {T : TamarinAlgebra.Api.Theory} {E : List Equation}
    {t u : GTerm} {fuel : Nat} (hc : TamarinAlgebra.Api.certify T fuel = .accepted)
    (h : checkTheory e T E t u fuel = true) : EqE E t u := by
  unfold checkTheory at h
  cases ht : T.equations with
  | none => simp [ht] at h
  | some R =>
    simp only [ht, Bool.and_eq_true] at h
    obtain ⟨⟨hb, hr⟩, he⟩ := h
    have laws := Encoding.laws (TamarinAlgebra.Api.certify_valid hc) hb hr
    cases ha : normal e T fuel t <;> cases hb : normal e T fuel u <;> simp_all only [Bool.false_eq_true]
    obtain ⟨a', hda, hta⟩ := normal_sound ht laws hc ha
    obtain ⟨b', hdb, hub⟩ := normal_sound ht laws hc hb
    exact hta.trans ((of_reduces laws _ (.basis
      ((TamarinAlgebra.Api.equalModB_iff hda hdb).1 he).2.2)).trans hub.symm)

/-- Certification depends only on the signature. The replay tactic proves this
premise separately so that the kernel can use its fast primitive reductions. -/
def certified (sig : Signature) (fuel : Nat) : Bool :=
  ((Encoding.ofSignature sig []).theory sig).any fun T => decide (TamarinAlgebra.Api.certify T fuel = .accepted)

/-- Compare computed representatives modulo C/AC after checking the equations. -/
def sameNormalForm (sig : Signature) (t u : GTerm) (fuel : Nat) : Bool :=
  let e := Encoding.ofSignature sig (publicNames t ++ publicNames u)
  ((Encoding.ofSignature sig []).theory sig).any fun T => checkTheory e T sig.allEquations t u fuel

theorem check_sound {sig : Signature} {t u : GTerm} {fuel : Nat}
    (hc : certified sig fuel = true) (h : sameNormalForm sig t u fuel = true) :
    EqE sig.allEquations t u := by
  obtain ⟨T, ht, he⟩ := (Option.any_eq_true ..).mp h
  unfold certified at hc
  rw [ht] at hc
  exact checkTheory_sound (of_decide_eq_true hc) he

end Tamarin.Replay.Algebra
