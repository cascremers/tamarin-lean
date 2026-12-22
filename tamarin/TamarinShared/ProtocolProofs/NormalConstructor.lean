import TamarinShared.Message

namespace TamarinDyLean.NormalConstructor
open Tamarin Tamarin.Semantics

def other (symbol : FunctionSymbolName) : EquationTerm → Bool
  | .app f _ => f != symbol
  | .var _ => false

def inactive (sig : Signature) (symbol : FunctionSymbolName) :=
  sig.acEquations.all (fun e => other symbol e.lhs && other symbol e.rhs) &&
    sig.rewriteRules.all (fun e => other symbol e.lhs)

private def fields (AC : List Equation) (f : FunctionSymbolName) : M → Option (List (MsgE FV PV AC))
  | .app g xs => if g = f then some (xs.map (Msg.cls AC)) else none
  | _ => none

private theorem miss {AC f p} (h : other f p = true) (θ : Nat → M) : fields AC f (p.inst θ) = none := by
  cases p using EquationTerm.cases with
  | var n => contradiction
  | app g xs =>
    simp only [other,bne_iff_ne] at h
    simp [EquationTerm.inst_app,fields,h]

private theorem invariant {AC f} (safe : AC.all (fun e => other f e.lhs && other f e.rhs) = true)
    {x y : M} (eq : Semantics.EqE AC x y) : fields AC f x = fields AC f y := by
  induction eq with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ left right => exact left.trans right
  | cong g pre post rel _ => simp only [fields,List.map_append,List.map_cons,Msg.cls_eq_iff.mpr rel]
  | inst hr θ =>
    have h := Bool.and_eq_true_iff.mp (List.all_eq_true.mp safe _ hr)
    rw [miss h.1 θ,miss h.2 θ]

private theorem direct {x : M} {f args} (h : SubSynt x (.app f args)) :
    ∃ a ∈ args, x = a ∨ SubSynt x a := by
  generalize eq : (Term.app f args : M) = m at h
  induction h generalizing f args with
  | arg mem =>
    cases eq
    exact ⟨_,mem,Or.inl rfl⟩
  | trans low _ _ ih =>
    obtain ⟨a,ha,same | sub⟩ := ih eq
    · exact ⟨a,ha,Or.inr (same ▸ low)⟩
    · exact ⟨a,ha,Or.inr (.trans low sub)⟩

/-- A constructor absent from equation heads preserves normality of its
arguments, including when those arguments have AC representatives. -/
theorem application {sig : Signature} {f : FunctionSymbolName} (safe : inactive sig f = true)
    {xs : List M} (normal : ∀ a ∈ xs, NormalForm sig a) :
    NormalForm sig (.app f xs) := by
  obtain ⟨ac,rules⟩ := Bool.and_eq_true_iff.mp safe
  intro m eq u below pat hp θ redex
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hp
  have shape := invariant ac eq
  cases m using Msg.ind with
  | hfresh n => simp [fields] at shape
  | hpub p => simp [fields] at shape
  | happ g ys _ =>
    by_cases same : g = f
    · subst g
      simp [fields] at shape
      rcases below with rfl | sub
      · have bad := miss (AC := sig.acEquations) (List.all_eq_true.mp rules r hr) θ
        rw [← redex] at bad
        simp [fields] at bad
      · obtain ⟨a,ha,atA⟩ := direct sub
        have member := List.mem_map_of_mem (f := Msg.cls sig.acEquations) ha
        rw [← shape] at member
        obtain ⟨b,hb,matchA⟩ := List.mem_map.mp member
        exact normal b hb a (Msg.cls_eq_iff.mp matchA) u atA r.lhs hp θ redex
    · simp [fields,same] at shape

def applicationHead : EquationTerm → Bool
  | .app _ _ => true
  | .var _ => false

/-- AC rearrangements and rewrites in these signatures have application heads. -/
theorem literal {sig : Signature} (safe : sig.acEquations.all (fun e => applicationHead e.lhs && applicationHead e.rhs) = true)
    (rules : sig.rewriteRules.all (fun e => applicationHead e.lhs) = true) (p : PV) :
    NormalForm sig (.pub p : M) := by
  intro m eq u below pat hp θ redex
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hp
  have fixed {a b : M} (h : Semantics.EqE sig.acEquations a b) : (a = .pub p ↔ b = .pub p) := by
    induction h with
    | refl => rfl
    | symm _ ih => exact ih.symm
    | trans _ _ h1 h2 => exact h1.trans h2
    | cong => simp
    | inst hr θ =>
      have checked := Bool.and_eq_true_iff.mp (List.all_eq_true.mp safe _ hr)
      have noPub {q : EquationTerm} (hh : applicationHead q = true) : q.inst θ ≠ .pub p := by
        cases q using EquationTerm.cases with
        | var n => contradiction
        | app f xs => simp [EquationTerm.inst_app]
      simp [noPub checked.1,noPub checked.2]
  obtain rfl := (fixed eq).mp rfl
  rcases below with rfl | sub
  · have check := List.all_eq_true.mp rules _ hr
    cases lhs : r.lhs using EquationTerm.cases with
    | var n => rw [lhs] at check; contradiction
    | app f xs => simp [lhs,EquationTerm.inst_app] at redex
  · have subPublic {x y : M} (h : SubSynt x y) : y ≠ .pub p := by
      induction h with
      | arg => simp
      | trans _ _ _ ih => exact ih
    exact subPublic sub rfl

end TamarinDyLean.NormalConstructor
