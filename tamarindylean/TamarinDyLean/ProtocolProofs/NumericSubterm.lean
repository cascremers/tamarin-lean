import TamarinDyLean.Correspondence.NatSubterm

namespace TamarinDyLean.NumericSubterm
open DY Tamarin Tamarin.Semantics
variable [Bytes.Def] [Bytes.Has AppF] [Bytes.Has Literal.BytesPart.Functor] [Bytes.Has Random.BytesPart.Functor]

/-- Rearrangement by AC preserves the natural sort. A model checks this
property for its own list of AC axioms. -/
def Preserves (AC : List Equation) := ∀ e ∈ AC, ∀ θ : Nat → M,
  (e.lhs.inst θ).IsNat ↔ (e.rhs.inst θ).IsNat

def nonnumeric (r : Equation) := match r.lhs with
  | .app f _ => f != "%1" && f != "%+"
  | .var _ => false

private theorem eq_sort {AC : List Equation} (laws : Preserves AC) {a b : M}
    (eq : Semantics.EqE AC a b) : a.IsNat ↔ b.IsNat := by
  induction eq with
  | refl => exact Iff.rfl
  | symm _ ih => exact ih.symm
  | trans _ _ left right => exact left.trans right
  | cong f pre post _ ih => exact ⟨isNat_cong ih.mp,isNat_cong ih.mpr⟩
  | inst h θ => exact laws _ h θ

private theorem below {u m : M} (h : SubSynt u m) (hm : m.IsNat) : u.IsNat := by
  induction h with
  | @arg f args u hu =>
    cases hm with
    | one => exact False.elim (List.not_mem_nil hu)
    | plus ha hb =>
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
      rcases hu with rfl | rfl <;> assumption
  | trans _ _ first second => exact first (second hm)

theorem normal {sig : Signature} (ac : Preserves sig.acEquations)
    (roots : sig.rewriteRules.all nonnumeric = true) {m : M} (hm : m.IsNat) :
    NormalForm sig m := by
  intro m' acEq u atU pat hp θ rewrite
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hp
  have hm' := (eq_sort ac acEq).mp hm
  have sorted : u.IsNat := atU.elim (fun eq => eq ▸ hm') (fun p => below p hm')
  have root := List.all_eq_true.mp roots r hr
  cases h : r.lhs using EquationTerm.cases with
  | var n => simp [nonnumeric,h] at root
  | app f xs =>
    simp only [nonnumeric,h,Bool.and_eq_true,bne_iff_ne] at root
    rw [rewrite,h,EquationTerm.inst_app] at sorted
    exact not_isNat_of_ne root.1 root.2 _ sorted

/-- A numerical comparison gives the source subterm predicate, including
when the surrounding signature also has Diffie–Hellman equations. -/
theorem of_lt {sig : Signature} (enabled : sig.nat = true)
    (ac : Preserves sig.acEquations) (roots : sig.rewriteRules.all nonnumeric = true)
    {x y a b : M} (ha : a.IsNat) (hb : b.IsNat)
    (xa : Msg.cls sig.equations x = Msg.cls sig.equations a)
    (yb : Msg.cls sig.equations y = Msg.cls sig.equations b) (lt : a.ones < b.ones) :
    Subterm sig x y := by
  have incl : ∀ e ∈ natEqs, e ∈ sig.equations :=
    fun e h => Signature.acEquations_sub (natEqs_sub_ac enabled e h)
  let first := numS (a.ones-1) (FN := FV) (PN := PV)
  let second := numS (b.ones-1) (FN := FV) (PN := PV)
  have f : first.IsNat := numS_isNat _
  have s : second.IsNat := numS_isNat _
  refine ⟨first,second,⟨.nat _ enabled f,(Msg.cls_eq_iff.mp xa).trans (isNat_eqE incl ha),normal ac roots f⟩,
    ⟨.nat _ enabled s,(Msg.cls_eq_iff.mp yb).trans (isNat_eqE incl hb),normal ac roots s⟩,?_⟩
  exact subAC_numS (natEqs_sub_ac enabled) (by have := ha.ones_pos; omega)

theorem sameSize
    {sig : Signature} (ok : SigOK sig) (enabled : sig.nat = true) {x y : M}
    (hx : x.IsNat) (hy : y.IsNat) (same : Msg.cls sig.equations x = Msg.cls sig.equations y) :
    x.ones = y.ones := by
  have values := ok.respects inj_id same
  rw [vl_isNat enabled hx,vl_isNat enabled hy] at values
  exact natVal_inj values

end TamarinDyLean.NumericSubterm
