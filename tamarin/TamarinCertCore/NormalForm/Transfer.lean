/-
  Trace correspondence.

  The book's traces and those of dependency graphs differ in their positions: a dependency
  graph has nodes of the attacker's deduction (with actions `KU`, or none) where the book
  has steps of its message deduction rules (without actions). Formulas without `KU` cannot
  tell such traces apart. If an order-preserving bijection maps the positions that carry
  actions other than `KU` onto each other, with the same such actions, every formula without
  `KU` has the same truth value in both traces (`sat_corr`, `models_corr`, `admits_corr`).
  No guardedness is needed: the proof maps timepoints by a strictly increasing bijection of ℚ
  (`Corr`), a piecewise linear function through the corresponding positions
  (`corr_of_pairs`).
-/
import Tamarin.Semantics
import TamarinShared.Common

namespace Tamarin.Cert.NormalForm

open Tamarin.Semantics


variable {FN PN : Type} [PubConst PN] {E : List Equation} {sig : Signature}

/-! ## Formulas without `KU` -/

/-- The formula has no action `KU`. -/
def noKU (f : Formula) : Bool := f.actions.all (fun fa => fa.name != "KU")

/-! ## Correspondence under a bijection of ℚ -/

/-- The valuation with its timepoints mapped by `φ`. -/
def mapTime (φ : Rat → Rat) (θ : Valuation FN PN) : Valuation FN PN :=
  ⟨θ.msg, fun i => φ (θ.time i)⟩

omit [PubConst PN] in
theorem mapTime_updMsg (φ : Rat → Rat) (θ : Valuation FN PN) (x : Var) (u : Msg FN PN) :
    mapTime φ (θ.updMsg x u) = (mapTime φ θ).updMsg x u := rfl

omit [PubConst PN] in
theorem mapTime_updTime (φ : Rat → Rat) (θ : Valuation FN PN) (i : TimepointVar) (q : Rat) :
    mapTime φ (θ.updTime i q) = (mapTime φ θ).updTime i (φ q) := by
  simp only [mapTime, Valuation.updTime]
  congr 1
  funext j
  by_cases h : j = i <;> simp [h]

/-- Two traces correspond under `φ`: a strictly increasing bijection of ℚ that maps the
    positions with an action other than `KU` onto those of the other trace, with the same
    such actions. -/
structure Corr (tr tr' : Trace FN PN E) (φ : Rat → Rat) : Prop where
  mono : ∀ a b, a < b → φ a < φ b
  surj : ∀ y, ∃ x, φ x = y
  facts : ∀ (q : Rat) (F : GFact FN PN E), F.name ≠ "KU" →
    ((∃ k : Nat, q = k ∧ idx tr k ∧ tr.at k F) ↔ (∃ k : Nat, φ q = k ∧ idx tr' k ∧ tr'.at k F))

namespace Corr

variable {tr tr' : Trace FN PN E} {φ : Rat → Rat}

omit [PubConst PN] in
theorem lt_iff (hc : Corr tr tr' φ) {a b : Rat} : φ a < φ b ↔ a < b := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro hn
    rcases (show b < a ∨ b = a by grind) with hlt | heq
    · have := hc.mono b a hlt
      grind
    · subst heq
      exact Rat.lt_irrefl h
  · exact hc.mono a b

omit [PubConst PN] in
theorem inj (hc : Corr tr tr' φ) {a b : Rat} (h : φ a = φ b) : a = b := by
  apply Classical.byContradiction
  intro hn
  rcases (show a < b ∨ b < a by grind) with hlt | hlt
  · have := hc.mono a b hlt
    grind
  · have := hc.mono b a hlt
    grind

end Corr

/-- **Formulas without `KU` do not tell corresponding traces apart.** -/
theorem sat_corr {tr tr' : Trace FN PN sig.equations} {φ : Rat → Rat} (hc : Corr tr tr' φ) :
    ∀ f : Formula, noKU f = true → ∀ θ : Valuation FN PN, Sat sig tr θ f ↔ Sat sig tr' (mapTime φ θ) f := by
  intro f
  induction f with
  | action fa i =>
    intro hf θ
    simp only [noKU, Formula.actions, List.all_cons, List.all_nil, Bool.and_true, bne_iff_ne,
      ne_eq] at hf
    simp only [Sat, mapTime]
    exact hc.facts (θ.time i) (fa.inst sig.equations θ.msg) (by simpa [Fact.inst] using hf)
  | tless i j =>
    intro _ θ
    simp only [Sat, mapTime]
    exact hc.lt_iff.symm
  | teq i j =>
    intro _ θ
    simp only [Sat, mapTime]
    exact ⟨fun h => by rw [h], hc.inj⟩
  | eq s t => intro _ θ; exact Iff.rfl
  | subterm s t => intro _ θ; exact Iff.rfl
  | true => intro _ θ; exact Iff.rfl
  | false => intro _ θ; exact Iff.rfl
  | not g ih =>
    intro hf θ
    simp only [noKU, Formula.actions] at hf
    simp only [Sat]
    exact not_congr (ih hf θ)
  | and g h ihg ihh =>
    intro hf θ
    simp only [noKU, Formula.actions, List.all_append, Bool.and_eq_true] at hf
    simp only [Sat]
    exact and_congr (ihg hf.1 θ) (ihh hf.2 θ)
  | or g h ihg ihh =>
    intro hf θ
    simp only [noKU, Formula.actions, List.all_append, Bool.and_eq_true] at hf
    simp only [Sat]
    exact or_congr (ihg hf.1 θ) (ihh hf.2 θ)
  | imp g h ihg ihh =>
    intro hf θ
    simp only [noKU, Formula.actions, List.all_append, Bool.and_eq_true] at hf
    simp only [Sat]
    exact imp_congr (ihg hf.1 θ) (ihh hf.2 θ)
  | iff g h ihg ihh =>
    intro hf θ
    simp only [noKU, Formula.actions, List.all_append, Bool.and_eq_true] at hf
    simp only [Sat]
    exact iff_congr (ihg hf.1 θ) (ihh hf.2 θ)
  | all x g ih =>
    intro hf θ
    simp only [noKU, Formula.actions] at hf
    cases x with
    | msg x =>
      simp only [Sat]
      exact forall_congr' fun u => imp_congr_right fun _ => by
        rw [← mapTime_updMsg]; exact ih hf _
    | time i =>
      simp only [Sat]
      constructor
      · intro h q'
        obtain ⟨q, rfl⟩ := hc.surj q'
        rw [← mapTime_updTime]
        exact (ih hf _).1 (h q)
      · intro h q
        exact (ih hf _).2 (by rw [mapTime_updTime]; exact h (φ q))
  | ex x g ih =>
    intro hf θ
    simp only [noKU, Formula.actions] at hf
    cases x with
    | msg x =>
      simp only [Sat]
      exact exists_congr fun u => and_congr_right fun _ => by
        rw [← mapTime_updMsg]; exact ih hf _
    | time i =>
      simp only [Sat]
      constructor
      · rintro ⟨q, hq⟩
        exact ⟨φ q, by rw [← mapTime_updTime]; exact (ih hf _).1 hq⟩
      · rintro ⟨q', hq'⟩
        obtain ⟨q, rfl⟩ := hc.surj q'
        exact ⟨q, (ih hf _).2 (by rw [mapTime_updTime]; exact hq')⟩

theorem models_corr {tr tr' : Trace FN PN sig.equations} {φ : Rat → Rat} (hc : Corr tr tr' φ)
    {f : Formula} (hf : noKU f = true) : Models sig tr f ↔ Models sig tr' f := by
  constructor
  · intro h θ' hθ'
    let θ : Valuation FN PN := ⟨θ'.msg, fun i => Classical.choose (hc.surj (θ'.time i))⟩
    have he : mapTime φ θ = θ' := by
      obtain ⟨m, t⟩ := θ'
      simp only [mapTime, θ]
      congr 1
      funext i
      exact Classical.choose_spec (hc.surj _)
    rw [← he]
    exact (sat_corr hc f hf θ).1 (h θ hθ')
  · intro h θ hθ
    exact (sat_corr hc f hf θ).2 (h _ hθ)

theorem admits_corr {T : Theory} {tr tr' : Trace FN PN T.sig.equations} {φ : Rat → Rat}
    (hc : Corr tr tr' φ) (hr : ∀ ρ ∈ T.restrictions, noKU ρ = true) :
    T.Admits tr ↔ T.Admits tr' :=
  ⟨fun h ρ hρ => (models_corr hc (hr ρ hρ)).1 (h ρ hρ),
   fun h ρ hρ => (models_corr hc (hr ρ hρ)).2 (h ρ hρ)⟩

/-! ## A strictly increasing bijection through given points -/

/-- Strictly increasing in both coordinates. -/
def Inc : List (Rat × Rat) → Prop
  | (a, b) :: (a', b') :: rest => a < a' ∧ b < b' ∧ Inc ((a', b') :: rest)
  | _ => True

/-- The piecewise linear function through the points of `l`: a translation before the first
    point and after the last, linear in between. -/
def pl : List (Rat × Rat) → Rat → Rat
  | [], q => q
  | [(a, b)], q => q - a + b
  | (a, b) :: (a', b') :: rest, q =>
    if q ≤ a then q - a + b
    else if q ≤ a' then b + (q - a) * ((b' - b) / (a' - a))
    else pl ((a', b') :: rest) q

/-- The points with coordinates swapped: the inverse function. -/
def swapPts (l : List (Rat × Rat)) : List (Rat × Rat) := l.map (fun p => (p.2, p.1))

theorem inc_swap : ∀ l : List (Rat × Rat), Inc l → Inc (swapPts l)
  | [], _ => trivial
  | [_], _ => trivial
  | (_, _) :: (a', b') :: rest, h =>
    ⟨h.2.1, h.1, inc_swap ((a', b') :: rest) h.2.2⟩

theorem swapPts_swapPts (l : List (Rat × Rat)) : swapPts (swapPts l) = l := by
  simp [swapPts, List.map_map, Function.comp_def]

theorem pl_le_head (a b q : Rat) (rest : List (Rat × Rat)) (h : q ≤ a) :
    pl ((a, b) :: rest) q = q - a + b := by
  match rest with
  | [] => simp [pl]
  | (a', b') :: rest' => simp [pl, h]

/-- The slope of a segment, positive. -/
theorem slope_pos {a b a' b' : Rat} (ha : a < a') (hb : b < b') : 0 < (b' - b) / (a' - a) := by
  rw [Rat.div_def]
  exact Rat.mul_pos (by grind) (Rat.inv_pos.2 (by grind))

theorem mul_slope_lt {a q r s : Rat} (hs : 0 < s) (h : q < r) : (q - a) * s < (r - a) * s :=
  Rat.mul_lt_mul_of_pos_right (by grind) hs

theorem seg_end {a b a' b' : Rat} (ha : a < a') : b + (a' - a) * ((b' - b) / (a' - a)) = b' := by
  have : a' - a ≠ 0 := by grind
  grind

/-- After the first point, the function is above its value there. -/
theorem pl_gt_head : ∀ (rest : List (Rat × Rat)) (a b q : Rat), Inc ((a, b) :: rest) → a < q →
    b < pl ((a, b) :: rest) q
  | [], a, b, q, _, hq => by simp [pl]; grind
  | (a', b') :: rest, a, b, q, h, hq => by
    have hnq : ¬ q ≤ a := by grind
    simp only [pl, hnq, ↓reduceIte]
    split
    · have hs := slope_pos h.1 h.2.1
      have := mul_slope_lt (a := a) hs hq
      grind
    · next hq' =>
      have := pl_gt_head rest a' b' q h.2.2 (by grind)
      have := h.2.1
      grind

/-- Up to the first point of the rest, the function is at most the value there. -/
theorem seg_le {a b a' b' q : Rat} (ha : a < a') (hb : b < b') (hq : q ≤ a') :
    b + (q - a) * ((b' - b) / (a' - a)) ≤ b' := by
  rcases (show q < a' ∨ q = a' by grind) with hlt | heq
  · have := mul_slope_lt (a := a) (slope_pos ha hb) hlt
    have := seg_end (b := b) (b' := b') ha
    grind
  · subst heq; rw [seg_end ha]; exact Rat.le_refl

/-- **The function is strictly increasing.** -/
theorem pl_mono : ∀ (l : List (Rat × Rat)), Inc l → ∀ q r, q < r → pl l q < pl l r
  | [], _, q, r, h => by simpa [pl] using h
  | [(a, b)], _, q, r, h => by simp [pl]; grind
  | (a, b) :: (a', b') :: rest, hl, q, r, h => by
    by_cases hqa : q ≤ a
    · rw [pl_le_head a b q _ hqa]
      by_cases hra : r ≤ a
      · rw [pl_le_head a b r _ hra]; grind
      · have := pl_gt_head ((a', b') :: rest) a b r hl (by grind)
        grind
    · by_cases hqa' : q ≤ a'
      · have eq_q : pl ((a, b) :: (a', b') :: rest) q = b + (q - a) * ((b' - b) / (a' - a)) := by
          simp [pl, hqa, hqa']
        rw [eq_q]
        by_cases hra' : r ≤ a'
        · have hra : ¬ r ≤ a := by grind
          have eq_r : pl ((a, b) :: (a', b') :: rest) r = b + (r - a) * ((b' - b) / (a' - a)) := by
            simp [pl, hra, hra']
          rw [eq_r]
          have := mul_slope_lt (a := a) (slope_pos hl.1 hl.2.1) h
          grind
        · have hra : ¬ r ≤ a := by grind
          have eq_r : pl ((a, b) :: (a', b') :: rest) r = pl ((a', b') :: rest) r := by
            simp [pl, hra, hra']
          rw [eq_r]
          have h1 := pl_gt_head rest a' b' r hl.2.2 (by grind)
          have h2 := seg_le (b := b) (b' := b') (q := q) hl.1 hl.2.1 hqa'
          grind
      · have hra : ¬ r ≤ a := by grind
        have hra' : ¬ r ≤ a' := by grind
        have eq_q : pl ((a, b) :: (a', b') :: rest) q = pl ((a', b') :: rest) q := by
          simp [pl, hqa, hqa']
        have eq_r : pl ((a, b) :: (a', b') :: rest) r = pl ((a', b') :: rest) r := by
          simp [pl, hra, hra']
        rw [eq_q, eq_r]
        exact pl_mono ((a', b') :: rest) hl.2.2 q r h

/-- **The swapped points give the inverse function.** -/
theorem pl_swap : ∀ (l : List (Rat × Rat)), Inc l → ∀ q, pl (swapPts l) (pl l q) = q
  | [], _, q => by simp [pl, swapPts]
  | [(a, b)], _, q => by simp [pl, swapPts]; grind
  | (a, b) :: (a', b') :: rest, hl, q => by
    have hsw : swapPts ((a, b) :: (a', b') :: rest) = (b, a) :: (b', a') :: swapPts rest := rfl
    rw [hsw]
    by_cases hqa : q ≤ a
    · rw [pl_le_head a b q _ hqa]
      rw [pl_le_head b a _ _ (by grind)]
      grind
    · by_cases hqa' : q ≤ a'
      · have eq_q : pl ((a, b) :: (a', b') :: rest) q = b + (q - a) * ((b' - b) / (a' - a)) := by
          simp [pl, hqa, hqa']
        rw [eq_q]
        have hs := slope_pos hl.1 hl.2.1
        have hpos := mul_slope_lt (a := a) hs (show a < q by grind)
        have hle := seg_le (b := b) (b' := b') hl.1 hl.2.1 hqa'
        have hv1 : ¬ b + (q - a) * ((b' - b) / (a' - a)) ≤ b := by grind
        simp only [pl, hv1, hle, ↓reduceIte]
        have h1 : a' - a ≠ 0 := by grind
        have h2 : b' - b ≠ 0 := by grind
        grind
      · have eq_q : pl ((a, b) :: (a', b') :: rest) q = pl ((a', b') :: rest) q := by
          simp [pl, hqa, hqa']
        rw [eq_q]
        have hgt := pl_gt_head rest a' b' q hl.2.2 (by grind)
        have := hl.2.1
        have hv1 : ¬ pl ((a', b') :: rest) q ≤ b := by grind
        have hv2 : ¬ pl ((a', b') :: rest) q ≤ b' := by grind
        simp only [pl, hv1, hv2, ↓reduceIte]
        exact pl_swap ((a', b') :: rest) hl.2.2 q

theorem pl_surj (l : List (Rat × Rat)) (hl : Inc l) (y : Rat) : ∃ x, pl l x = y := by
  refine ⟨pl (swapPts l) y, ?_⟩
  have := pl_swap (swapPts l) (inc_swap l hl) y
  rwa [swapPts_swapPts] at this

/-- Beyond the second point, the first point plays no role. -/
theorem pl_drop {a b a' b' q : Rat} {rest : List (Rat × Rat)} (hl : Inc ((a, b) :: (a', b') :: rest))
    (hq : a' ≤ q) : pl ((a, b) :: (a', b') :: rest) q = pl ((a', b') :: rest) q := by
  have hqa : ¬ q ≤ a := by have := hl.1; grind
  rcases (show q = a' ∨ a' < q by grind) with heq | hlt
  · subst heq
    simp only [pl, hqa, Rat.le_refl, ↓reduceIte]
    rw [seg_end hl.1, pl_le_head _ _ _ _ (Rat.le_refl)]
    grind
  · have hqa' : ¬ q ≤ a' := by grind
    simp [pl, hqa, hqa']

/-- The first coordinates after the head are larger. -/
theorem inc_mem_gt : ∀ (rest : List (Rat × Rat)) (a b : Rat), Inc ((a, b) :: rest) →
    ∀ p ∈ rest, a < p.1
  | [], _, _, _, p, hp => by simp at hp
  | (a', b') :: rest, a, b, h, p, hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact h.1
    · have := inc_mem_gt rest a' b' h.2.2 p hp
      have := h.1
      grind

/-- **The function passes through its points.** -/
theorem pl_point : ∀ (l : List (Rat × Rat)), Inc l → ∀ p ∈ l, pl l p.1 = p.2
  | [], _, p, hp => by simp at hp
  | (a, b) :: rest, hl, p, hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · rw [pl_le_head _ _ _ _ (Rat.le_refl)]; grind
    · match rest, hl, hp with
      | (a', b') :: rest', hl, hp =>
        have hge : a' ≤ p.1 := by
          rcases List.mem_cons.1 hp with rfl | hp'
          · exact Rat.le_refl
          · exact Rat.le_of_lt (inc_mem_gt rest' a' b' hl.2.2 p hp')
        rw [pl_drop hl hge]
        exact pl_point ((a', b') :: rest') hl.2.2 p hp

/-! ## Corresponding positions -/

/-- Pairs of positions as rationals. -/
def ratPairs (P : List (Nat × Nat)) : List (Rat × Rat) := P.map (fun p => ((p.1 : Rat), (p.2 : Rat)))

/-- Strictly increasing pairs of positions. -/
def IncN : List (Nat × Nat) → Prop
  | (a, b) :: (a', b') :: rest => a < a' ∧ b < b' ∧ IncN ((a', b') :: rest)
  | _ => True

theorem inc_ratPairs : ∀ P : List (Nat × Nat), IncN P → Inc (ratPairs P)
  | [], _ => trivial
  | [_], _ => trivial
  | (_, _) :: (a', b') :: rest, h =>
    ⟨Rat.natCast_lt_natCast.2 h.1, Rat.natCast_lt_natCast.2 h.2.1, inc_ratPairs ((a', b') :: rest) h.2.2⟩

omit [PubConst PN] in
/-- **Corresponding positions give corresponding traces.** `P` pairs the positions of `tr`
    that carry an action other than `KU` with those of `tr'`, in increasing order, with the
    same such actions. -/
theorem corr_of_pairs {tr tr' : Trace FN PN E} (P : List (Nat × Nat)) (hP : IncN P)
    (h1 : ∀ k (F : GFact FN PN E), F.name ≠ "KU" → idx tr k → tr.at k F → ∃ k', (k, k') ∈ P)
    (h2 : ∀ k' (F : GFact FN PN E), F.name ≠ "KU" → idx tr' k' → tr'.at k' F → ∃ k, (k, k') ∈ P)
    (h3 : ∀ k k', (k, k') ∈ P → ∀ F : GFact FN PN E, F.name ≠ "KU" →
      (idx tr k ∧ tr.at k F ↔ idx tr' k' ∧ tr'.at k' F)) :
    Corr tr tr' (pl (ratPairs P)) := by
  have hinc := inc_ratPairs P hP
  have hpt : ∀ k k', (k, k') ∈ P → pl (ratPairs P) (k : Rat) = (k' : Rat) := by
    intro k k' hm
    exact pl_point (ratPairs P) hinc ((k : Rat), (k' : Rat))
      (List.mem_map.2 ⟨(k, k'), hm, rfl⟩)
  have hc0 : ∀ a b, a < b → pl (ratPairs P) a < pl (ratPairs P) b :=
    fun a b h => pl_mono _ hinc a b h
  refine ⟨hc0, pl_surj _ hinc, ?_⟩
  intro q F hF
  constructor
  · rintro ⟨k, rfl, hk, hat⟩
    obtain ⟨k', hm⟩ := h1 k F hF hk hat
    exact ⟨k', hpt k k' hm, (h3 k k' hm F hF).1 ⟨hk, hat⟩⟩
  · rintro ⟨k', hq, hk', hat⟩
    obtain ⟨k, hm⟩ := h2 k' F hF hk' hat
    have hqk : q = k := by
      apply Classical.byContradiction
      intro hn
      rcases (show q < k ∨ (k : Rat) < q by grind) with hlt | hlt
      · have := hc0 _ _ hlt; rw [hpt k k' hm] at this; grind
      · have := hc0 _ _ hlt; rw [hpt k k' hm] at this; grind
    exact ⟨k, hqk, (h3 k k' hm F hF).2 ⟨hk', hat⟩⟩

end Tamarin.Cert.NormalForm
