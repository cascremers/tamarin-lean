/-
  The conversion to guarded formulas is correct.

  `convert_sat`: if `convert n pol φ = some g`, then `g` is equivalent to `φ` (for
  `pol = false`) or to `¬φ` (for `pol = true`), under every valuation. The proof follows the
  conversion: the smart constructors keep the meaning of conjunctions, disjunctions and
  guarded quantifiers (`sat_gconj`, `sat_gdisj`, `sat_gex`, `sat_gall`), a block of
  quantifiers can be rewritten below (`sat_foldr_all_congr`), and the guards and other
  conjuncts of a formula are its conjuncts (`sat_conjAE`, `forall_splitAE`).
-/
import TamarinCertCore.Guarded

namespace Tamarin.Cert

open Tamarin.Semantics

set_option linter.unusedSimpArgs false

variable {FN PN : Type} [PubConst PN] {sig : Signature} (tr : Trace FN PN sig.equations)

/-- Induction on guarded formulas, with the hypothesis for every member of a list. -/
theorem GF.ind' {P : GF → Prop} (hato : ∀ a, P (.ato a))
    (hdisj : ∀ gs, (∀ g ∈ gs, P g) → P (.disj gs)) (hconj : ∀ gs, (∀ g ∈ gs, P g) → P (.conj gs))
    (hg : ∀ q xs as b, P b → P (.guarded q xs as b)) : ∀ g, P g
  | .ato a => hato a
  | .disj gs => hdisj gs (fun g _ => GF.ind' hato hdisj hconj hg g)
  | .conj gs => hconj gs (fun g _ => GF.ind' hato hdisj hconj hg g)
  | .guarded q xs as b => hg q xs as b (GF.ind' hato hdisj hconj hg b)

/-! ## Conjunctions, disjunctions and blocks of quantifiers -/

theorem sat_foldr_and (θ : Valuation FN PN) (fs : List Formula) :
    Sat sig tr θ (fs.foldr .and .true) ↔ ∀ f ∈ fs, Sat sig tr θ f := by
  induction fs with
  | nil => simp [Sat]
  | cons f fs ih => simp [Sat, ih]

theorem sat_foldr_or (θ : Valuation FN PN) (fs : List Formula) :
    Sat sig tr θ (fs.foldr .or .false) ↔ ∃ f ∈ fs, Sat sig tr θ f := by
  induction fs with
  | nil => simp [Sat]
  | cons f fs ih => simp [Sat, ih]

theorem sat_conj (θ : Valuation FN PN) (gs : List GF) :
    Sat sig tr θ (GF.conj gs).toFormula ↔ ∀ g ∈ gs, Sat sig tr θ g.toFormula := by
  simp only [GF.toFormula, bigAnd, sat_foldr_and, List.forall_mem_map]

theorem sat_disj (θ : Valuation FN PN) (gs : List GF) :
    Sat sig tr θ (GF.disj gs).toFormula ↔ ∃ g ∈ gs, Sat sig tr θ g.toFormula := by
  simp only [GF.toFormula, bigOr, sat_foldr_or, List.mem_map]
  constructor
  · rintro ⟨f, ⟨g, hg, rfl⟩, h⟩; exact ⟨g, hg, h⟩
  · rintro ⟨g, hg, h⟩; exact ⟨_, ⟨g, hg, rfl⟩, h⟩

theorem sat_gfalse (θ : Valuation FN PN) : ¬ Sat sig tr θ gfalse.toFormula := by
  simp [gfalse, sat_disj]

theorem sat_gtrue (θ : Valuation FN PN) : Sat sig tr θ gtrue.toFormula := by
  simp [gtrue, sat_conj]

theorem sat_gtf (θ : Valuation FN PN) (b : Bool) : Sat sig tr θ (gtf b).toFormula ↔ b = true := by
  cases b <;> simp [gtf, sat_gtrue, sat_gfalse]

theorem sat_gnotAtom (θ : Valuation FN PN) (a : GAtom) :
    Sat sig tr θ (gnotAtom a).toFormula ↔ ¬ Sat sig tr θ a.toFormula := by
  simp only [gnotAtom, GF.toFormula, qPrefix, List.foldr_nil, bigAnd, List.map_cons, List.map_nil,
    List.foldr_cons, Sat, and_true]
  have := sat_gfalse (sig := sig) tr θ
  simp only [gfalse] at this
  constructor
  · intro h ha; exact this (h ha)
  · intro h ha; exact absurd ha h

theorem sat_flattenConj (θ : Valuation FN PN) :
    ∀ g, (∀ g' ∈ flattenConj g, Sat sig tr θ g'.toFormula) ↔ Sat sig tr θ g.toFormula := by
  intro g
  induction g using GF.ind' with
  | hato a => simp [flattenConj]
  | hdisj gs _ => simp [flattenConj]
  | hg q xs as b _ => simp [flattenConj]
  | hconj gs ih =>
    rw [sat_conj]
    simp only [flattenConj, List.mem_flatMap]
    constructor
    · intro h g hg; exact (ih g hg).1 (fun g' hg' => h g' ⟨g, hg, hg'⟩)
    · rintro h g' ⟨g, hg, hg'⟩; exact (ih g hg).2 (h g hg) g' hg'

theorem sat_flattenDisj (θ : Valuation FN PN) :
    ∀ g, (∃ g' ∈ flattenDisj g, Sat sig tr θ g'.toFormula) ↔ Sat sig tr θ g.toFormula := by
  intro g
  induction g using GF.ind' with
  | hato a => simp [flattenDisj]
  | hconj gs _ => simp [flattenDisj]
  | hg q xs as b _ => simp [flattenDisj]
  | hdisj gs ih =>
    rw [sat_disj]
    simp only [flattenDisj, List.mem_flatMap]
    constructor
    · rintro ⟨g', ⟨g, hg, hg'⟩, h⟩; exact ⟨g, hg, (ih g hg).1 ⟨g', hg', h⟩⟩
    · rintro ⟨g, hg, h⟩
      obtain ⟨g', hg', h'⟩ := (ih g hg).2 h
      exact ⟨g', ⟨g, hg, hg'⟩, h'⟩

theorem sat_gconj (θ : Valuation FN PN) (gs : List GF) :
    Sat sig tr θ (gconj gs).toFormula ↔ ∀ g ∈ gs, Sat sig tr θ g.toFormula := by
  have key : (∀ g ∈ (gs.flatMap flattenConj).eraseDups, Sat sig tr θ g.toFormula) ↔
      ∀ g ∈ gs, Sat sig tr θ g.toFormula := by
    simp only [List.mem_eraseDups, List.mem_flatMap]
    constructor
    · intro h g hg; exact (sat_flattenConj tr θ g).1 (fun g' hg' => h g' ⟨g, hg, hg'⟩)
    · rintro h g' ⟨g, hg, hg'⟩; exact (sat_flattenConj tr θ g).2 (h g hg) g' hg'
  unfold gconj
  split
  · rename_i g hL; rw [← key, hL]; simp
  · split
    · rename_i hc
      rw [← key]
      have hm := List.contains_iff_mem.1 hc
      constructor
      · intro h; exact absurd h (sat_gfalse tr θ)
      · intro h; exact absurd (h _ hm) (sat_gfalse tr θ)
    · rw [sat_conj]; exact key

theorem sat_gdisj (θ : Valuation FN PN) (gs : List GF) :
    Sat sig tr θ (gdisj gs).toFormula ↔ ∃ g ∈ gs, Sat sig tr θ g.toFormula := by
  have key : (∃ g ∈ gs.flatMap flattenDisj, Sat sig tr θ g.toFormula) ↔
      ∃ g ∈ gs, Sat sig tr θ g.toFormula := by
    simp only [List.mem_flatMap]
    constructor
    · rintro ⟨g', ⟨g, hg, hg'⟩, h⟩; exact ⟨g, hg, (sat_flattenDisj tr θ g).1 ⟨g', hg', h⟩⟩
    · rintro ⟨g, hg, h⟩
      obtain ⟨g', hg', h'⟩ := (sat_flattenDisj tr θ g).2 h
      exact ⟨g', ⟨g, hg, hg'⟩, h'⟩
  unfold gdisj
  split
  · rename_i g hL; rw [← key, hL]; simp
  · split
    · rename_i hc
      rw [← key]
      have hm := List.contains_iff_mem.1 hc
      exact ⟨fun _ => ⟨_, hm, sat_gtrue tr θ⟩, fun _ => sat_gtrue tr θ⟩
    · have key' : (∃ g ∈ (gs.flatMap flattenDisj).eraseDups, Sat sig tr θ g.toFormula) ↔
          ∃ g ∈ gs, Sat sig tr θ g.toFormula := by
        simp only [List.mem_eraseDups]; exact key
      split
      · rename_i g hL; rw [← key', hL]; simp
      · rw [sat_disj]; exact key'

theorem sat_foldr_all_congr {A B : Formula} (h : ∀ θ : Valuation FN PN, Sat sig tr θ A ↔ Sat sig tr θ B) :
    ∀ (xs : List QVar) (θ : Valuation FN PN), Sat sig tr θ (xs.foldr .all A) ↔ Sat sig tr θ (xs.foldr .all B)
  | [], θ => h θ
  | x :: xs, θ => by
    cases x with
    | msg x =>
      simp only [List.foldr_cons, Sat]
      exact forall_congr' (fun u => imp_congr_right (fun _ => sat_foldr_all_congr h xs _))
    | time i =>
      simp only [List.foldr_cons, Sat]
      exact forall_congr' (fun q => sat_foldr_all_congr h xs _)

theorem sat_foldr_ex_congr {A B : Formula} (h : ∀ θ : Valuation FN PN, Sat sig tr θ A ↔ Sat sig tr θ B) :
    ∀ (xs : List QVar) (θ : Valuation FN PN), Sat sig tr θ (xs.foldr .ex A) ↔ Sat sig tr θ (xs.foldr .ex B)
  | [], θ => h θ
  | x :: xs, θ => by
    cases x with
    | msg x =>
      simp only [List.foldr_cons, Sat]
      exact exists_congr (fun u => and_congr_right (fun _ => sat_foldr_ex_congr h xs _))
    | time i =>
      simp only [List.foldr_cons, Sat]
      exact exists_congr (fun q => sat_foldr_ex_congr h xs _)

theorem not_sat_foldr_all {B : Formula} :
    ∀ (xs : List QVar) (θ : Valuation FN PN),
      ¬ Sat sig tr θ (xs.foldr .all B) ↔ Sat sig tr θ (xs.foldr .ex (.not B))
  | [], θ => by simp [Sat]
  | x :: xs, θ => by
    cases x with
    | msg x =>
      simp only [List.foldr_cons, Sat]
      constructor
      · intro h
        obtain ⟨u, hu⟩ := Classical.not_forall.1 h
        obtain ⟨hd, hn⟩ := not_imp.1 hu
        exact ⟨u, hd, (not_sat_foldr_all xs _).1 hn⟩
      · rintro ⟨u, hd, hs⟩ h
        exact (not_sat_foldr_all xs _).2 hs (h u hd)
    | time i =>
      simp only [List.foldr_cons, Sat, Classical.not_forall]
      exact exists_congr (fun q => not_sat_foldr_all xs _)

theorem not_sat_foldr_ex {B : Formula} :
    ∀ (xs : List QVar) (θ : Valuation FN PN),
      ¬ Sat sig tr θ (xs.foldr .ex B) ↔ Sat sig tr θ (xs.foldr .all (.not B))
  | [], θ => by simp [Sat]
  | x :: xs, θ => by
    cases x with
    | msg x =>
      simp only [List.foldr_cons, Sat, not_exists, not_and]
      exact forall_congr' (fun u => imp_congr_right (fun _ => not_sat_foldr_ex xs _))
    | time i =>
      simp only [List.foldr_cons, Sat, not_exists]
      exact forall_congr' (fun q => not_sat_foldr_ex xs _)

theorem sat_foldr_all_of {B : Formula} (h : ∀ θ : Valuation FN PN, Sat sig tr θ B) :
    ∀ (xs : List QVar) (θ : Valuation FN PN), Sat sig tr θ (xs.foldr .all B)
  | [], θ => h θ
  | x :: xs, θ => by
    cases x with
    | msg x => simp only [List.foldr_cons, Sat]; intro u _; exact sat_foldr_all_of h xs _
    | time i => simp only [List.foldr_cons, Sat]; intro q; exact sat_foldr_all_of h xs _

theorem not_sat_foldr_ex_of {B : Formula} (h : ∀ θ : Valuation FN PN, ¬ Sat sig tr θ B) :
    ∀ (xs : List QVar) (θ : Valuation FN PN), ¬ Sat sig tr θ (xs.foldr .ex B)
  | [], θ => h θ
  | x :: xs, θ => by
    cases x with
    | msg x => simp only [List.foldr_cons, Sat, not_exists, not_and]; intro u _; exact not_sat_foldr_ex_of h xs _
    | time i => simp only [List.foldr_cons, Sat, not_exists]; intro q; exact not_sat_foldr_ex_of h xs _

/-- The guards as one formula. -/
abbrev guardsF (as : List GAtom) : Formula := bigAnd (as.map GAtom.toFormula)

theorem sat_guardsF (θ : Valuation FN PN) (as : List GAtom) :
    Sat sig tr θ (guardsF as) ↔ ∀ a ∈ as, Sat sig tr θ a.toFormula := by
  simp only [guardsF, bigAnd, sat_foldr_and, List.forall_mem_map]

theorem sat_gex (θ : Valuation FN PN) (xs : List QVar) (as : List GAtom) (g : GF) :
    Sat sig tr θ (gex xs as g).toFormula ↔
      Sat sig tr θ (xs.foldr .ex (.and (guardsF as) g.toFormula)) := by
  unfold gex
  split
  · rename_i hx
    simp only [List.isEmpty_iff] at hx
    subst hx
    simp only [List.foldr_nil, Sat, sat_gconj, sat_guardsF, List.mem_append, List.mem_map,
      List.mem_singleton]
    have hato : ∀ a : GAtom, (GF.ato a).toFormula = a.toFormula := fun a => by simp [GF.toFormula]
    constructor
    · intro h; exact ⟨fun a ha => by simpa [hato] using h _ (.inl ⟨a, ha, rfl⟩), h g (.inr rfl)⟩
    · rintro ⟨h1, h2⟩ g' (⟨a, ha, rfl⟩ | rfl)
      · simpa [hato] using h1 a ha
      · exact h2
  · split
    · rename_i hg
      subst hg
      constructor
      · intro h; exact absurd h (sat_gfalse tr θ)
      · intro h
        exact absurd h (not_sat_foldr_ex_of tr (fun θ' h' => sat_gfalse tr θ' (by simp only [Sat] at h'; exact h'.2)) xs θ)
    · simp [GF.toFormula, qPrefix, guardsF]

theorem sat_gall (θ : Valuation FN PN) (xs : List QVar) (as : List GAtom) (g : GF) :
    Sat sig tr θ (gall xs as g).toFormula ↔
      Sat sig tr θ (xs.foldr .all (.imp (guardsF as) g.toFormula)) := by
  unfold gall
  split
  · rename_i h
    simp only [Bool.and_eq_true, List.isEmpty_iff] at h
    obtain ⟨rfl, rfl⟩ := h
    simp [Sat, guardsF, bigAnd]
  · split
    · rename_i hg
      subst hg
      exact ⟨fun _ => sat_foldr_all_of tr (fun θ' => by simp only [Sat]; intro _; exact sat_gtrue tr θ') xs θ,
        fun _ => sat_gtrue tr θ⟩
    · simp [GF.toFormula, qPrefix, guardsF]

/-! ## Guards and conjuncts -/

/-- An entry of `conjAE` as a formula. -/
def AE.toFormula : GAtom ⊕ Formula → Formula
  | .inl a => a.toFormula
  | .inr f => f

theorem sat_conjAE (θ : Valuation FN PN) :
    ∀ φ : Formula, Sat sig tr θ φ ↔ ∀ e ∈ conjAE φ, Sat sig tr θ (AE.toFormula e) := by
  intro φ
  induction φ with
  | and f g ihf ihg =>
    simp only [conjAE, List.mem_append, Sat]
    rw [ihf, ihg]
    constructor
    · rintro ⟨h1, h2⟩ e (he | he)
      · exact h1 e he
      · exact h2 e he
    · intro h; exact ⟨fun e he => h e (.inl he), fun e he => h e (.inr he)⟩
  | _ => simp [conjAE, AE.toFormula, GAtom.toFormula]

theorem forall_splitAE (θ : Valuation FN PN) :
    ∀ l : List (GAtom ⊕ Formula), (∀ e ∈ l, Sat sig tr θ (AE.toFormula e)) ↔
      (∀ a ∈ (splitAE l).1, Sat sig tr θ a.toFormula) ∧ (∀ f ∈ (splitAE l).2, Sat sig tr θ f)
  | [] => by simp [splitAE]
  | .inl a :: l => by
    have ih := forall_splitAE θ l
    have e1 : (splitAE (.inl a :: l)).1 = a :: (splitAE l).1 := rfl
    have e2 : (splitAE (.inl a :: l)).2 = (splitAE l).2 := rfl
    rw [e1, e2]
    simp only [List.mem_cons, forall_eq_or_imp]
    rw [ih]
    exact and_assoc.symm
  | .inr f :: l => by
    have ih := forall_splitAE θ l
    have e1 : (splitAE (.inr f :: l)).1 = (splitAE l).1 := rfl
    have e2 : (splitAE (.inr f :: l)).2 = f :: (splitAE l).2 := rfl
    rw [e1, e2]
    simp only [List.mem_cons, forall_eq_or_imp]
    rw [ih]
    constructor
    · rintro ⟨h1, h2, h3⟩; exact ⟨h2, h1, h3⟩
    · rintro ⟨h2, h1, h3⟩; exact ⟨h1, h2, h3⟩

theorem openAll_spec : ∀ φ : Formula, (openAll φ).1.foldr .all (openAll φ).2 = φ := by
  intro φ
  induction φ with
  | all x f ih => simp only [openAll, List.foldr_cons]; rw [ih]
  | _ => rfl

theorem openEx_spec : ∀ φ : Formula, (openEx φ).1.foldr .ex (openEx φ).2 = φ := by
  intro φ
  induction φ with
  | ex x f ih => simp only [openEx, List.foldr_cons]; rw [ih]
  | _ => rfl

/-- `mapM` over a converted list: every result comes from an argument and vice versa. -/
theorem mapM_rel {F : Formula → Option GF} {R : Formula → GF → Prop}
    (hF : ∀ f g, F f = some g → R f g) :
    ∀ (fs : List Formula) (gs : List GF), (fs.map F).mapM id = some gs →
      (∀ g ∈ gs, ∃ f ∈ fs, R f g) ∧ (∀ f ∈ fs, ∃ g ∈ gs, R f g)
  | [], gs, h => by simp at h; subst h; simp
  | f :: fs, gs, h => by
    simp only [List.map_cons, List.mapM_cons, id] at h
    cases hf : F f with
    | none => simp [hf] at h
    | some g =>
      cases hfs : (fs.map F).mapM id with
      | none => simp [hf, hfs] at h
      | some gs' =>
        simp [hf, hfs] at h
        subst h
        obtain ⟨ih1, ih2⟩ := mapM_rel hF fs gs' hfs
        have hfg := hF f g hf
        constructor
        · intro g'' hg''
          rcases List.mem_cons.1 hg'' with rfl | hg''
          · exact ⟨f, by simp, hfg⟩
          · obtain ⟨f', hf', h'⟩ := ih1 g'' hg''; exact ⟨f', by simp [hf'], h'⟩
        · intro f'' hf''
          rcases List.mem_cons.1 hf'' with rfl | hf''
          · exact ⟨g, by simp, hfg⟩
          · obtain ⟨g', hg', h'⟩ := ih2 f'' hf''; exact ⟨g', by simp [hg'], h'⟩

/-! ## Correctness of the conversion -/

/-- Correctness of one conversion: the guarded formula means `φ`, or `¬φ` if `pol`. -/
def ConvOk (pol : Bool) (φ : Formula) (g : GF) : Prop :=
  ∀ θ : Valuation FN PN, Sat sig tr θ g.toFormula ↔ (if pol then ¬ Sat sig tr θ φ else Sat sig tr θ φ)

theorem forall_cover {fs : List Formula} {gs : List GF} {P : Formula → Prop} {Q : GF → Prop}
    (h1 : ∀ g ∈ gs, ∃ f ∈ fs, (Q g ↔ P f)) (h2 : ∀ f ∈ fs, ∃ g ∈ gs, (Q g ↔ P f)) :
    (∀ g ∈ gs, Q g) ↔ (∀ f ∈ fs, P f) := by
  constructor
  · intro h f hf; obtain ⟨g, hg, e⟩ := h2 f hf; exact e.1 (h g hg)
  · intro h g hg; obtain ⟨f, hf, e⟩ := h1 g hg; exact e.2 (h f hf)

theorem exists_cover {fs : List Formula} {gs : List GF} {P : Formula → Prop} {Q : GF → Prop}
    (h1 : ∀ g ∈ gs, ∃ f ∈ fs, (Q g ↔ P f)) (h2 : ∀ f ∈ fs, ∃ g ∈ gs, (Q g ↔ P f)) :
    (∃ g ∈ gs, Q g) ↔ (∃ f ∈ fs, P f) := by
  constructor
  · rintro ⟨g, hg, hq⟩; obtain ⟨f, hf, e⟩ := h1 g hg; exact ⟨f, hf, e.1 hq⟩
  · rintro ⟨f, hf, hp⟩; obtain ⟨g, hg, e⟩ := h2 f hf; exact ⟨g, hg, e.2 hp⟩

theorem imp_iff_not_or' {p q : Prop} : (p → q) ↔ ¬ p ∨ q := by
  rcases Classical.em p with hp | hp <;> simp [hp]

/-- The conjuncts of a formula, split into guards and other formulas. -/
theorem sat_split (θ : Valuation FN PN) {φ : Formula} {as : List GAtom} {fs : List Formula}
    (h : splitAE (conjAE φ) = (as, fs)) :
    Sat sig tr θ φ ↔ (∀ a ∈ as, Sat sig tr θ a.toFormula) ∧ (∀ f ∈ fs, Sat sig tr θ f) := by
  rw [sat_conjAE tr θ φ, forall_splitAE tr θ, h]

/-- **The conversion is correct.** -/
theorem convert_sat : ∀ (n : Nat) (pol : Bool) (φ : Formula) (g : GF),
    convert n pol φ = some g → ConvOk (sig := sig) tr pol φ g
  | 0, _, _, _, h => by simp [convert] at h
  | n + 1, pol, φ, g, h => by
    cases φ with
    | action fa i =>
      simp only [convert, Option.some.injEq] at h; subst h
      intro θ; cases pol <;> simp [sat_gnotAtom, GF.toFormula, GAtom.toFormula]
    | eq s t | subterm s t =>
      simp only [convert, Option.some.injEq] at h; subst h
      intro θ; cases pol <;> simp [sat_gnotAtom, GF.toFormula, GAtom.toFormula]
    | tless i j =>
      simp only [convert, Option.some.injEq] at h; subst h
      intro θ; cases pol <;> simp [sat_gnotAtom, GF.toFormula, GAtom.toFormula]
    | teq i j =>
      simp only [convert, Option.some.injEq] at h; subst h
      intro θ; cases pol <;> simp [sat_gnotAtom, GF.toFormula, GAtom.toFormula]
    | true =>
      simp only [convert, Option.some.injEq] at h; subst h
      intro θ; cases pol <;> simp [sat_gtf, Sat]
    | false =>
      simp only [convert, Option.some.injEq] at h; subst h
      intro θ; cases pol <;> simp [sat_gtf, Sat]
    | not f =>
      simp only [convert] at h
      have ih := convert_sat n (!pol) f g h
      intro θ; have := ih θ
      cases pol <;> simp_all [Sat, Classical.not_not]
    | and f f' =>
      simp only [convert] at h
      cases ha : convert n pol f with
      | none => simp [ha] at h
      | some a =>
        cases hb : convert n pol f' with
        | none => simp [ha, hb] at h
        | some b =>
          simp [ha, hb] at h; subst h
          have iha := convert_sat n pol f a ha
          have ihb := convert_sat n pol f' b hb
          intro θ
          cases pol
          · simp [sat_gconj, Sat, iha θ, ihb θ]
          · simp [sat_gdisj, Sat, iha θ, ihb θ]
            rcases Classical.em (Sat sig tr θ f) with h1 | h1 <;> simp [h1]
    | or f f' =>
      simp only [convert] at h
      cases ha : convert n pol f with
      | none => simp [ha] at h
      | some a =>
        cases hb : convert n pol f' with
        | none => simp [ha, hb] at h
        | some b =>
          simp [ha, hb] at h; subst h
          have iha := convert_sat n pol f a ha
          have ihb := convert_sat n pol f' b hb
          intro θ
          cases pol
          · simp [sat_gdisj, Sat, iha θ, ihb θ]
          · simp [sat_gconj, Sat, iha θ, ihb θ, not_or]
    | imp f f' =>
      simp only [convert] at h
      cases pol
      · cases ha : convert n true f with
        | none => simp [ha] at h
        | some a =>
          cases hb : convert n false f' with
          | none => simp [ha, hb] at h
          | some b =>
            simp [ha, hb] at h; subst h
            have iha := convert_sat n true f a ha
            have ihb := convert_sat n false f' b hb
            intro θ
            simp [sat_gdisj, Sat, iha θ, ihb θ, imp_iff_not_or']
      · cases ha : convert n false f with
        | none => simp [ha] at h
        | some a =>
          cases hb : convert n true f' with
          | none => simp [ha, hb] at h
          | some b =>
            simp [ha, hb] at h; subst h
            have iha := convert_sat n false f a ha
            have ihb := convert_sat n true f' b hb
            intro θ
            simp [sat_gconj, Sat, iha θ, ihb θ]
    | iff f f' =>
      simp only [convert] at h
      cases ha : convert n pol (.imp f f') with
      | none => simp [ha] at h
      | some a =>
        cases hb : convert n pol (.imp f' f) with
        | none => simp [ha, hb] at h
        | some b =>
          simp [ha, hb] at h; subst h
          have iha := convert_sat n pol _ a ha
          have ihb := convert_sat n pol _ b hb
          intro θ
          have ea := iha θ
          have eb := ihb θ
          cases pol
          · simp only [Bool.false_eq_true, ↓reduceIte, Sat] at ea eb ⊢
            rw [sat_gconj]
            simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq, ea, eb]
            rcases Classical.em (Sat sig tr θ f) with h1 | h1 <;>
              rcases Classical.em (Sat sig tr θ f') with h2 | h2 <;> simp [h1, h2, ea, eb]
          · simp only [↓reduceIte, Sat] at ea eb ⊢
            rw [sat_gdisj]
            simp only [List.mem_cons, List.mem_nil_iff, or_false, exists_eq_or_imp, exists_eq, ea, eb]
            rcases Classical.em (Sat sig tr θ f) with h1 | h1 <;>
              rcases Classical.em (Sat sig tr θ f') with h2 | h2 <;> simp [h1, h2, ea, eb]
    | all x f =>
      simp only [convert] at h
      generalize hp : openAll (.all x f) = p at h
      obtain ⟨xs, body⟩ := p
      have hφ : Formula.all x f = xs.foldr .all body := by
        have := openAll_spec (.all x f); rw [hp] at this; exact this.symm
      cases body with
      | imp ante suc =>
        simp only at h
        generalize hs : splitAE (conjAE ante) = q at h
        obtain ⟨as, fs⟩ := q
        simp only at h
        cases hgs : (fs.map (convert n (!pol))).mapM id with
        | none => simp [hgs] at h
        | some gs =>
          cases hsuc : convert n pol suc with
          | none => simp [hgs, hsuc] at h
          | some sg =>
            simp [hgs, hsuc] at h; subst h
            have cov := mapM_rel (R := fun f g => ConvOk (sig := sig) tr (!pol) f g)
              (fun f g hfg => convert_sat n (!pol) f g hfg) fs gs hgs
            have ihs := convert_sat n pol suc sg hsuc
            intro θ
            rw [hφ]
            cases pol
            · -- ∀ xs. ante ⇒ suc
              simp only [closeGuarded, ↓reduceIte, Bool.false_eq_true]
              rw [sat_gall]
              try simp only [Bool.false_eq_true, ↓reduceIte]
              apply sat_foldr_all_congr
              intro θ'
              simp only [Sat, sat_guardsF, sat_gdisj, List.mem_append, List.mem_singleton]
              rw [sat_split tr θ' hs]
              have e1 : (∃ g ∈ gs, Sat sig tr θ' g.toFormula) ↔ ∃ f ∈ fs, ¬ Sat sig tr θ' f :=
                exists_cover (P := fun f => ¬ Sat sig tr θ' f) (Q := fun g => Sat sig tr θ' g.toFormula)
                  (fun g hg => by obtain ⟨f, hf, hr⟩ := cov.1 g hg; exact ⟨f, hf, by simpa using hr θ'⟩)
                  (fun f hf => by obtain ⟨g, hg, hr⟩ := cov.2 f hf; exact ⟨g, hg, by simpa using hr θ'⟩)
              have e2 : (∃ g, (g ∈ gs ∨ g = sg) ∧ Sat sig tr θ' g.toFormula) ↔
                  (∃ g ∈ gs, Sat sig tr θ' g.toFormula) ∨ Sat sig tr θ' sg.toFormula := by
                constructor
                · rintro ⟨g, hg | rfl, h⟩
                  · exact .inl ⟨g, hg, h⟩
                  · exact .inr h
                · rintro (⟨g, hg, h⟩ | h)
                  · exact ⟨g, .inl hg, h⟩
                  · exact ⟨sg, .inr rfl, h⟩
              rw [e2, e1]
              have hs' := ihs θ'
              simp only [Bool.false_eq_true, ↓reduceIte] at hs'
              rw [hs']
              constructor
              · rintro h ⟨ha, hf⟩
                rcases h ha with ⟨f, hf', hn⟩ | h
                · exact absurd (hf f hf') hn
                · exact h
              · intro h ha
                rcases Classical.em (∀ f ∈ fs, Sat sig tr θ' f) with hf | hf
                · exact .inr (h ⟨ha, hf⟩)
                · simp only [Classical.not_forall, not_imp] at hf
                  obtain ⟨f, hf', hn⟩ := hf
                  exact .inl ⟨f, hf', hn⟩
            · -- ¬∀ xs. ante ⇒ suc, i.e. ∃ xs. ante ∧ ¬suc
              simp only [closeGuarded, ↓reduceIte]
              rw [sat_gex, not_sat_foldr_all]
              apply sat_foldr_ex_congr
              intro θ'
              simp only [Sat, sat_guardsF, sat_gconj, List.mem_append, List.mem_singleton]
              rw [sat_split tr θ' hs]
              have e1 : (∀ g ∈ gs, Sat sig tr θ' g.toFormula) ↔ ∀ f ∈ fs, Sat sig tr θ' f :=
                forall_cover (P := fun f => Sat sig tr θ' f) (Q := fun g => Sat sig tr θ' g.toFormula)
                  (fun g hg => by obtain ⟨f, hf, hr⟩ := cov.1 g hg; exact ⟨f, hf, by simpa using hr θ'⟩)
                  (fun f hf => by obtain ⟨g, hg, hr⟩ := cov.2 f hf; exact ⟨g, hg, by simpa using hr θ'⟩)
              have e2 : (∀ g, g ∈ gs ∨ g = sg → Sat sig tr θ' g.toFormula) ↔
                  (∀ g ∈ gs, Sat sig tr θ' g.toFormula) ∧ Sat sig tr θ' sg.toFormula := by
                constructor
                · intro h; exact ⟨fun g hg => h g (.inl hg), h sg (.inr rfl)⟩
                · rintro ⟨h1, h2⟩ g (hg | rfl)
                  · exact h1 g hg
                  · exact h2
              rw [e2, e1]
              have hs' := ihs θ'
              simp only [↓reduceIte] at hs'
              rw [hs']
              constructor
              · rintro ⟨ha, hf, hn⟩; exact fun h => hn (h ⟨ha, hf⟩)
              · intro h
                simp only [not_imp] at h
                exact ⟨h.1.1, h.1.2, h.2⟩
      | _ => simp at h
    | ex x f =>
      simp only [convert] at h
      generalize hp : openEx (.ex x f) = p at h
      obtain ⟨xs, body⟩ := p
      have hφ : Formula.ex x f = xs.foldr .ex body := by
        have := openEx_spec (.ex x f); rw [hp] at this; exact this.symm
      simp only at h
      generalize hs : splitAE (conjAE body) = q at h
      obtain ⟨as, fs⟩ := q
      simp only at h
      cases hgs : (fs.map (convert n pol)).mapM id with
      | none => simp [hgs] at h
      | some gs =>
        simp [hgs] at h; subst h
        have cov := mapM_rel (R := fun f g => ConvOk (sig := sig) tr pol f g)
          (fun f g hfg => convert_sat n pol f g hfg) fs gs hgs
        intro θ
        rw [hφ]
        cases pol
        · -- ∃ xs. guards ∧ others
          simp only [closeGuarded, Bool.false_eq_true, ↓reduceIte]
          rw [sat_gex]
          apply sat_foldr_ex_congr
          intro θ'
          simp only [Sat, sat_guardsF, sat_gconj]
          rw [sat_split tr θ' hs]
          have e1 : (∀ g ∈ gs, Sat sig tr θ' g.toFormula) ↔ ∀ f ∈ fs, Sat sig tr θ' f :=
            forall_cover (P := fun f => Sat sig tr θ' f) (Q := fun g => Sat sig tr θ' g.toFormula)
              (fun g hg => by obtain ⟨f, hf, hr⟩ := cov.1 g hg; exact ⟨f, hf, by simpa using hr θ'⟩)
              (fun f hf => by obtain ⟨g, hg, hr⟩ := cov.2 f hf; exact ⟨g, hg, by simpa using hr θ'⟩)
          rw [e1]
        · -- ¬∃ xs. body, i.e. ∀ xs. guards ⇒ some other conjunct fails
          simp only [closeGuarded, ↓reduceIte]
          rw [sat_gall, not_sat_foldr_ex]
          apply sat_foldr_all_congr
          intro θ'
          simp only [Sat, sat_guardsF, sat_gdisj]
          rw [sat_split tr θ' hs]
          have e1 : (∃ g ∈ gs, Sat sig tr θ' g.toFormula) ↔ ∃ f ∈ fs, ¬ Sat sig tr θ' f :=
            exists_cover (P := fun f => ¬ Sat sig tr θ' f) (Q := fun g => Sat sig tr θ' g.toFormula)
              (fun g hg => by obtain ⟨f, hf, hr⟩ := cov.1 g hg; exact ⟨f, hf, by simpa using hr θ'⟩)
              (fun f hf => by obtain ⟨g, hg, hr⟩ := cov.2 f hf; exact ⟨g, hg, by simpa using hr θ'⟩)
          rw [e1]
          constructor
          · rintro h ⟨ha, hf⟩
            obtain ⟨f, hf', hn⟩ := h ha
            exact hn (hf f hf')
          · intro h ha
            rcases Classical.em (∀ f ∈ fs, Sat sig tr θ' f) with hf | hf
            · exact absurd ⟨ha, hf⟩ h
            · simp only [Classical.not_forall, not_imp] at hf
              obtain ⟨f, hf', hn⟩ := hf
              exact ⟨f, hf', hn⟩

end Tamarin.Cert
