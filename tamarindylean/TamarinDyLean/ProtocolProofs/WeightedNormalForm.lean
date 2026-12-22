import TamarinDyLean.Correspondence.NatSubterm

namespace TamarinDyLean.WeightedNormalForm
open DY Tamarin Tamarin.Semantics
variable [Bytes.Def] [Bytes.Has AppF] [Bytes.Has Literal.BytesPart.Functor] [Bytes.Has Random.BytesPart.Functor]
variable {sig : Signature}

def weight (cost : FunctionSymbolName → Nat) : M → Nat
  | .fresh _ | .pub _ => 1
  | .app f xs => cost f + (xs.map (weight cost)).sum

def Well (sig : Signature) (a b : M) := (a.Built sig → b.Built sig) ∧ (a.IsNat → b.IsNat)

private theorem wellCong {a b : M} (h : Well sig a b) (f : FunctionSymbolName) (pre post : List M) :
    Well sig (.app f (pre ++ a :: post)) (.app f (pre ++ b :: post)) := by
  refine ⟨?_,isNat_cong h.2⟩
  intro built
  cases built with
  | nat _ en n => exact .nat _ en (isNat_cong h.2 n)
  | app _ _ decl args =>
    refine .app _ _ (by simpa only [List.length_append,List.length_cons] using decl) ?_
    intro x hx
    rcases List.mem_append.mp hx with mem | mem
    · exact args x (List.mem_append_left _ mem)
    · rcases List.mem_cons.mp mem with rfl | mem
      · exact h.1 (args a (by simp))
      · exact args x (by simp [mem])

structure Laws (sig : Signature) (cost : FunctionSymbolName → Nat) : Prop where
  ac : ∀ e ∈ sig.acEquations, ∀ θ : Nat → M,
    weight cost (e.lhs.inst θ) = weight cost (e.rhs.inst θ) ∧
    Well sig (e.lhs.inst θ) (e.rhs.inst θ) ∧ Well sig (e.rhs.inst θ) (e.lhs.inst θ)
  rewrite : ∀ e ∈ sig.rewriteRules, ∀ θ : Nat → M,
    weight cost (e.rhs.inst θ) < weight cost (e.lhs.inst θ) ∧ Well sig (e.lhs.inst θ) (e.rhs.inst θ)

private theorem acInvariant {cost} (laws : Laws sig cost) {x y : M} (h : Semantics.EqE sig.acEquations x y) :
    weight cost x = weight cost y ∧ Well sig x y ∧ Well sig y x := by
  induction h with
  | refl => exact ⟨rfl,⟨id,id⟩,⟨id,id⟩⟩
  | symm _ ih => exact ⟨ih.1.symm,ih.2.2,ih.2.1⟩
  | trans _ _ left right =>
    exact ⟨left.1.trans right.1,⟨right.2.1.1 ∘ left.2.1.1,right.2.1.2 ∘ left.2.1.2⟩,
      ⟨left.2.2.1 ∘ right.2.2.1,left.2.2.2 ∘ right.2.2.2⟩⟩
  | cong f pre post _ ih =>
    exact ⟨by simp only [weight,List.map_append,List.map_cons,List.sum_append,List.sum_cons,ih.1],
      wellCong ih.2.1 ..,wellCong ih.2.2 ..⟩
  | inst he θ => exact laws.ac _ he θ

private def Reduces (sig : Signature) (cost : FunctionSymbolName → Nat) (a b : M) :=
  Semantics.EqE sig.equations a b ∧ weight cost b < weight cost a ∧ Well sig a b

private theorem under {cost x t : _} (below : SubSynt x t) {y} (h : Reduces sig cost x y) :
    ∃ t', Reduces sig cost t t' := by
  induction below generalizing y with
  | @arg f args x member =>
    obtain ⟨pre,post,rfl⟩ := List.append_of_mem member
    refine ⟨.app f (pre ++ y :: post),.cong f pre post h.1,?_,wellCong h.2.2 ..⟩
    have := h.2.1
    simp only [weight,List.map_append,List.map_cons,List.sum_append,List.sum_cons]
    omega
  | trans _ _ a b =>
    obtain ⟨z,hz⟩ := a h
    exact b hz

/-- A strictly decreasing interpretation gives a built normal representative,
including for rewrite systems whose normal forms need not be unique. -/
theorem existsNormal {cost} (laws : Laws sig cost) (m : M) (built : m.Built sig) :
    ∃ n, IsNormalFormOf sig m n := by
  classical
  suffices all : ∀ k (x : M), weight cost x = k → x.Built sig →
      ∃ n, IsNormalFormOf sig x n by exact all _ m rfl built
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro x mass hx
    by_cases normal : NormalForm sig x
    · exact ⟨x,hx,.refl _,normal⟩
    simp only [NormalForm,Classical.not_forall,Classical.not_imp,Classical.not_not] at normal
    obtain ⟨x',eq,u,inside,pat,hp,θ,same⟩ := normal
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hp
    have ac := acInvariant laws eq
    have rule := laws.rewrite r hr θ
    have red : Reduces sig cost u (r.rhs.inst θ) := same ▸
      ⟨Signature.eqE_iff_completed.mpr (.inst (List.mem_append_left _ hr) θ),rule⟩
    have next : ∃ z, Reduces sig cost x' z := by
      rcases inside with rfl | sub
      · exact ⟨_,red⟩
      · exact under sub red
    obtain ⟨z,related,less,well⟩ := next
    obtain ⟨n,hn,ez,norm⟩ := ih _ (by omega) z rfl (well.1 (ac.2.1.1 hx))
    exact ⟨n,hn,(eq.mono (fun _ h => Signature.acEquations_sub h)).trans (related.trans ez),norm⟩

end TamarinDyLean.WeightedNormalForm
