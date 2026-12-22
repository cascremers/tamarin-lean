import TamarinDyLean.Semantics.ModelOfData

/-! Natural-number subterms shared by the trace evaluator and order proofs. -/
open DY Tamarin.Semantics TamarinDyLean

namespace Tamarin

variable [Bytes.Def] [Bytes.Has AppF] [Bytes.Has Literal.BytesPart.Functor]

private theorem below {acs : List String} (hd : ∀ l : ByteArray, (Literal.literalToBytes l : Bytes).view? AppF = none) {a b : Bytes}
    (h : StrictSubtermNAC acs a b) (hb : isNat b = true) :
    ∃ m n, natOf? a = some m ∧ natOf? b = some n ∧ m < n := by
  induction h with
  | arg hv _ | sum _ hv _ _ _ =>
    obtain ⟨k, _, rfl⟩ := isNat_iff.mp hb
    simp [natVal, hd] at hv
  | nat h₁ h₂ hlt => exact ⟨_, _, h₁, h₂, hlt⟩
  | trans _ _ ih jh =>
    obtain ⟨m, n, hm, hn, hmn⟩ := jh hb
    obtain ⟨k, p, hk, hp, hkp⟩ := ih (by simp [isNat, hm])
    rw [hm] at hp
    cases hp
    exact ⟨k, n, hk, hn, Nat.lt_trans hkp hmn⟩

variable {sig : Signature}

/-- A subterm of a number is a smaller number. -/
theorem smaller_of_nat_subterm (hd : ∀ l : ByteArray, (Literal.literalToBytes l : Bytes).view? AppF = none) (hnat : sig.nat = true) {a b : Bytes}
    (h : subtermOf sig a b) (hb : isNat b = true) :
    ∃ m n, natOf? a = some m ∧ natOf? b = some n ∧ m < n := by
  unfold subtermOf at h
  simp only [hnat, ↓reduceIte] at h
  split at h
  · exact below hd h hb
  · exact below hd (strictSubtermNAC_union.mpr h) hb

end Tamarin
