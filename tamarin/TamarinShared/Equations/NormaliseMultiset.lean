import TamarinShared.Common
namespace Tamarin
open Semantics
set_option linter.unusedSectionVars false
variable {FN PN : Type} [DecidableEq FN] [DecidableEq PN]
variable {E : List Equation}

theorem Step.mono {R R' : List Equation} (h : ∀ r ∈ R, r ∈ R') {a b : Semantics.Msg FN PN} (hs : Step R a b) :
    Step R' a b := by
  induction hs with
  | root hr θ => exact .root (h _ hr) θ
  | arg f pre post _ ih => exact .arg f pre post ih

theorem EqE.mono {R R' : List Equation} (h : ∀ r ∈ R, r ∈ R') {a b : Semantics.Msg FN PN} (he : EqE R a b) :
    EqE R' a b := by
  induction he with
  | step hs => exact .step (hs.mono h)
  | refl => exact .refl _
  | symm _ ih => exact .symm ih
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2

theorem EqE.congr_arg {a b : Semantics.Msg FN PN} (f : String) (pre post : List (Semantics.Msg FN PN))
    (h : EqE E a b) : EqE E (.app f (pre ++ a :: post)) (.app f (pre ++ b :: post)) := by
  induction h with
  | step hs => exact .step (.arg f pre post hs)
  | refl => exact .refl _
  | symm _ ih => exact .symm ih
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2

/-- Congruence for all arguments. -/
theorem EqE.congr_args (f : String) (g : Semantics.Msg FN PN → Semantics.Msg FN PN) :
    ∀ (pre args : List (Semantics.Msg FN PN)), (∀ a ∈ args, EqE E a (g a)) →
      EqE E (.app f (pre ++ args)) (.app f (pre ++ args.map g))
  | pre, [], _ => by simpa using EqE.refl (R := E) (.app f pre)
  | pre, a :: rest, h => by
    have h1 := EqE.congr_arg f pre rest (h a (by simp))
    have h2 := EqE.congr_args f g (pre ++ [g a]) rest (fun x hx => h x (by simp [hx]))
    simp only [List.append_assoc, List.cons_append, List.nil_append] at h2
    simpa using h1.trans h2

end Tamarin
