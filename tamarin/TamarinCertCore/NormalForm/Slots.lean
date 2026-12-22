/-
  Tracking unused linear conclusions as slots in the dependency graph.

  The book's state is a multiset of facts modulo `E`. In the graph its linear facts are the
  unused linear conclusions (`slots`): the multiset of their classes is the state's linear
  part. A step's linear premises take slots with their facts (`choose_src`), which leave the
  list; its linear conclusions join it. The counting lemmas are about the book's multisets,
  which count with classical equality.
-/
import TamarinCertCore.NormalForm.Sim

namespace Tamarin.Cert.NormalForm

open Tamarin.Semantics Tamarin.Cert

set_option linter.unusedSimpArgs false

/-! ## The book's counting -/

section Count

variable {α : Type}

/-- `1` if `p` holds, else `0` (classically). -/
noncomputable def ind (p : Prop) : Nat := @ite _ p (Classical.propDecidable p) 1 0

theorem ind_pos {p : Prop} (h : p) : ind p = 1 := by simp [ind, h]

theorem ind_neg {p : Prop} (h : ¬ p) : ind p = 0 := by simp [ind, h]

theorem ofList_nil' (a : α) : Semantics.Multiset.ofList ([] : List α) a = 0 := by
  simp [Semantics.Multiset.ofList]

theorem ofList_cons' (b : α) (l : List α) (a : α) :
    Semantics.Multiset.ofList (b :: l) a = Semantics.Multiset.ofList l a + ind (b = a) := by
  simp only [Semantics.Multiset.ofList]
  letI : DecidableEq α := fun x y => Classical.propDecidable (x = y)
  rw [List.count_cons]
  congr 1
  by_cases h : b = a
  · rw [ind_pos h]; simp [h]
  · rw [ind_neg h]; simp [h]

theorem ofList_append' (l1 l2 : List α) (a : α) :
    Semantics.Multiset.ofList (l1 ++ l2) a = Semantics.Multiset.ofList l1 a + Semantics.Multiset.ofList l2 a := by
  induction l1 with
  | nil => simp [ofList_nil']
  | cons b l ih => rw [List.cons_append, ofList_cons', ofList_cons', ih]; omega

theorem ofList_pos_iff {l : List α} {a : α} : 0 < Semantics.Multiset.ofList l a ↔ a ∈ l := by
  induction l with
  | nil => simp [ofList_nil']
  | cons b l ih =>
    rw [ofList_cons']
    by_cases h : b = a
    · subst h; rw [ind_pos rfl]; simp
    · rw [ind_neg h]; simp [ih, Ne.symm h]

end Count

variable {FN PN : Type} [PubConst PN] {E : List Equation} {sig : Signature}

/-! ## Slots -/

/-- The class of the fact at a conclusion of the graph. -/
def factAt (E : List Equation) (dg : DGraph FN PN) (s : Nat × Nat) : Option (GFact FN PN E) :=
  (dg.conc s).map (Fact.cls E)

/-- The classes of the facts of a list of slots. -/
def slotFacts (E : List Equation) (dg : DGraph FN PN) (sl : List (Nat × Nat)) : List (GFact FN PN E) :=
  sl.filterMap (factAt E dg)

omit [PubConst PN] in
theorem slotFacts_cons (dg : DGraph FN PN) (s : Nat × Nat) (sl : List (Nat × Nat)) {F : GFact FN PN E}
    (h : factAt E dg s = some F) : slotFacts E dg (s :: sl) = F :: slotFacts E dg sl := by
  simp [slotFacts, List.filterMap_cons, h]

omit [PubConst PN] in
/-- Removing a slot removes one occurrence of its fact. -/
theorem ofList_erase_slot (dg : DGraph FN PN) {avail : List (Nat × Nat)} (hnd : avail.Nodup)
    {s : Nat × Nat} (hs : s ∈ avail) {F : GFact FN PN E} (hF : factAt E dg s = some F) (G : GFact FN PN E) :
    Semantics.Multiset.ofList (slotFacts E dg (avail.erase s)) G + ind (F = G) =
      Semantics.Multiset.ofList (slotFacts E dg avail) G := by
  obtain ⟨pre, post, rfl⟩ := List.append_of_mem hs
  have hpre : s ∉ pre := by
    intro h
    have := (List.nodup_append.1 hnd).2.2 s h s (List.mem_cons_self ..)
    exact this rfl
  rw [List.erase_append_right _ hpre, List.erase_cons_head]
  simp only [slotFacts, List.filterMap_append, List.filterMap_cons, hF]
  rw [ofList_append', ofList_append', ofList_cons']
  omega

omit [PubConst PN] in
theorem ofList_filter_linear {l : List (GFact FN PN E)} {F : GFact FN PN E} (hF : F.persistent = false) :
    Semantics.Multiset.ofList (l.filter (fun f => !f.persistent)) F = Semantics.Multiset.ofList l F := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    by_cases ha : a.persistent = true
    · have hne : a ≠ F := by intro h; rw [h, hF] at ha; cases ha
      simp only [List.filter_cons, ha, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      rw [ih, ofList_cons', ind_neg hne]; omega
    · have ha' : a.persistent = false := by simpa using ha
      simp only [List.filter_cons, ha', Bool.not_false, ↓reduceIte]
      rw [ofList_cons', ofList_cons', ih]

omit [PubConst PN] in
/-- **Choosing sources** for all premises of a step, in order: distinct slots for the linear
    ones (covered as a multiset), existing persistent conclusions for the persistent ones.
    A property `Q` of the slots and of these conclusions holds of the sources. -/
theorem choose_src (dg : DGraph FN PN) (Q : Nat × Nat → Prop) :
    ∀ (L : List (GFact FN PN E)) (avail : List (Nat × Nat)), avail.Nodup →
      (∀ s ∈ avail, ∃ f, dg.conc s = some f ∧ f.persistent = false) →
      (∀ s ∈ avail, Q s) →
      (∀ F, Semantics.Multiset.ofList (L.filter (fun f => !f.persistent)) F ≤
        Semantics.Multiset.ofList (slotFacts E dg avail) F) →
      (∀ F ∈ L, F.persistent = true →
        ∃ c f, dg.conc c = some f ∧ f.persistent = true ∧ f.cls E = F ∧ Q c) →
      ∃ src : List (Nat × Nat), src.length = L.length ∧ (∀ c ∈ src, Q c) ∧
        (∀ (v : Nat) (c : Nat × Nat), src[v]? = some c → factAt E dg c = L[v]?) ∧
        (∀ (v : Nat) (c : Nat × Nat), src[v]? = some c → (∃ f, dg.conc c = some f ∧ f.persistent = false) →
          c ∈ avail ∧ ∀ v', src[v']? = some c → v' = v) ∧
        ∃ rest : List (Nat × Nat), rest.Nodup ∧ (∀ s ∈ rest, s ∈ avail ∧ s ∉ src) ∧
          ∀ F, Semantics.Multiset.ofList (slotFacts E dg rest) F +
              Semantics.Multiset.ofList (L.filter (fun f => !f.persistent)) F =
            Semantics.Multiset.ofList (slotFacts E dg avail) F := by
  intro L
  induction L with
  | nil =>
    intro avail hnd _ _ _ _
    refine ⟨[], rfl, by simp, by simp, by simp, avail, hnd, fun s hs => ⟨hs, by simp⟩, fun F => by simp [ofList_nil']⟩
  | cons F L ih =>
    intro avail hnd hlin hQ hcov hpers
    by_cases hF : F.persistent = true
    · -- a persistent premise: an existing conclusion
      obtain ⟨c, f, hc, hfp, hfc, hqc⟩ := hpers F (List.mem_cons_self ..) hF
      have hcov' : ∀ G, Semantics.Multiset.ofList (L.filter (fun f => !f.persistent)) G ≤
          Semantics.Multiset.ofList (slotFacts E dg avail) G := by
        intro G; have := hcov G; simpa [List.filter_cons, hF] using this
      obtain ⟨src, hlen, hsrcQ, hsrc, hsrcl, rest, hrnd, hrest, hcount⟩ :=
        ih avail hnd hlin hQ hcov' (fun G hG => hpers G (List.mem_cons_of_mem _ hG))
      refine ⟨c :: src, by simp [hlen], fun c' hc' => by
        rcases List.mem_cons.1 hc' with rfl | h
        · exact hqc
        · exact hsrcQ _ h, ?_, ?_, rest, hrnd, ?_, ?_⟩
      · intro v c' hv
        cases v with
        | zero => simp at hv; subst hv; simp [factAt, hc, hfc]
        | succ v => simpa using hsrc v c' (by simpa using hv)
      · intro v c' hv hl'
        cases v with
        | zero =>
          simp at hv; subst hv
          obtain ⟨f', hf', hp'⟩ := hl'
          rw [hc] at hf'; cases hf'; rw [hfp] at hp'; cases hp'
        | succ v =>
          obtain ⟨h1, h2⟩ := hsrcl v c' (by simpa using hv) hl'
          refine ⟨h1, fun v' hv' => ?_⟩
          cases v' with
          | zero =>
            simp at hv'; subst hv'
            obtain ⟨f', hf', hp'⟩ := hl'
            rw [hc] at hf'; cases hf'; rw [hfp] at hp'; cases hp'
          | succ v' => exact congrArg (· + 1) (h2 v' (by simpa using hv'))
      · intro s hs
        obtain ⟨h1, h2⟩ := hrest s hs
        refine ⟨h1, ?_⟩
        simp only [List.mem_cons, not_or]
        refine ⟨?_, h2⟩
        rintro rfl
        obtain ⟨f', hf', hp'⟩ := hlin s h1
        rw [hc] at hf'; cases hf'; rw [hfp] at hp'; cases hp'
      · intro G
        have := hcount G
        simpa [List.filter_cons, hF] using this
    · -- a linear premise: a slot
      have hF' : F.persistent = false := by simpa using hF
      have hpos : 0 < Semantics.Multiset.ofList (slotFacts E dg avail) F := by
        have := hcov F
        simp only [List.filter_cons, hF', Bool.not_false, ↓reduceIte] at this
        rw [ofList_cons', ind_pos rfl] at this
        omega
      have hmem := ofList_pos_iff.1 hpos
      simp only [slotFacts, List.mem_filterMap] at hmem
      obtain ⟨s, hs, hsF⟩ := hmem
      have hnd' : (avail.erase s).Nodup := hnd.erase s
      have hcov' : ∀ G, Semantics.Multiset.ofList (L.filter (fun f => !f.persistent)) G ≤
          Semantics.Multiset.ofList (slotFacts E dg (avail.erase s)) G := by
        intro G
        have h1 := hcov G
        have h2 := ofList_erase_slot dg hnd hs hsF G
        simp only [List.filter_cons, hF', Bool.not_false, ↓reduceIte] at h1
        rw [ofList_cons'] at h1
        omega
      obtain ⟨src, hlen, hsrcQ, hsrc, hsrcl, rest, hrnd, hrest, hcount⟩ :=
        ih (avail.erase s) hnd' (fun t ht => hlin t (List.mem_of_mem_erase ht))
          (fun t ht => hQ t (List.mem_of_mem_erase ht)) hcov'
          (fun G hG => hpers G (List.mem_cons_of_mem _ hG))
      have hs_not : ∀ v' : Nat, src[v']? = some s → False := by
        intro v' hv'
        obtain ⟨f, hf, hp⟩ := hlin s hs
        have := (hsrcl v' s hv' ⟨f, hf, hp⟩).1
        exact (List.Nodup.not_mem_erase hnd) this
      refine ⟨s :: src, by simp [hlen], fun c' hc' => by
        rcases List.mem_cons.1 hc' with rfl | h
        · exact hQ _ hs
        · exact hsrcQ _ h, ?_, ?_, rest, hrnd, ?_, ?_⟩
      · intro v c hv
        cases v with
        | zero => simp at hv; subst hv; simpa using hsF
        | succ v => simpa using hsrc v c (by simpa using hv)
      · intro v c hv hl'
        cases v with
        | zero =>
          simp at hv; subst hv
          refine ⟨hs, fun v' hv' => ?_⟩
          cases v' with
          | zero => rfl
          | succ v' => exact absurd (by simpa using hv') (fun h => hs_not v' h)
        | succ v =>
          obtain ⟨h1, h2⟩ := hsrcl v c (by simpa using hv) hl'
          refine ⟨List.mem_of_mem_erase h1, fun v' hv' => ?_⟩
          cases v' with
          | zero =>
            simp at hv'; subst hv'
            exact absurd (by simpa using hv) (fun h => hs_not v h)
          | succ v' => exact congrArg (· + 1) (h2 v' (by simpa using hv'))
      · intro t ht
        obtain ⟨h1, h2⟩ := hrest t ht
        refine ⟨List.mem_of_mem_erase h1, ?_⟩
        simp only [List.mem_cons, not_or]
        refine ⟨?_, h2⟩
        rintro rfl
        exact (List.Nodup.not_mem_erase hnd) h1
      · intro G
        have h1 := hcount G
        have h2 := ofList_erase_slot dg hnd hs hsF G
        simp only [List.filter_cons, hF', Bool.not_false, ↓reduceIte]
        rw [ofList_cons']
        omega

end Tamarin.Cert.NormalForm
