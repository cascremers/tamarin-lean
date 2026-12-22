import TamarinShared.ProtocolProofs.ActionOrigin

namespace Tamarin.Semantics

variable {F P : Type} [PubConst P] {E : List Equation} {sig : Signature} {R : List Rule}

namespace Execution

private theorem spending_bound {s : State F P E} {seq : StepSequence F P E}
    (valid : followsSteps sig R s seq) (f : GFact F P E) :
    (seq.map (fun p => lfacts p.1.premises f)).sum ≤
      s f + (seq.map (fun p => Multiset.ofList p.1.conclusions f)).sum := by
  induction seq generalizing s with
  | nil => simp
  | cons step seq ih =>
    obtain ⟨g, s'⟩ := step
    obtain ⟨hstep, hrest⟩ := valid
    have haveNext := congrFun hstep.2.1 f
    change s' f = s f - lfacts g.premises f + Multiset.ofList g.conclusions f at haveNext
    have fits := hstep.2.2.1 f
    have tail := ih hrest
    simp only [List.map_cons, List.sum_cons]
    omega

private theorem member_le_sum {n : Nat} {xs : List Nat} (h : n ∈ xs) : n ≤ xs.sum := by
  induction xs with
  | nil => cases h
  | cons a xs ih =>
    simp only [List.sum_cons]
    rcases List.mem_cons.mp h with rfl | hm
    · omega
    · have := ih hm; omega

theorem unique_index_of_sum_le_one {α : Type} {xs : List α} (weight : α → Nat)
    (bound : (xs.map weight).sum ≤ 1) {i j : Nat} (hi : i < xs.length) (hj : j < xs.length)
    (v : 0 < weight xs[i]) (w : 0 < weight xs[j]) : i = j := by
  induction xs generalizing i j with
  | nil => simp at hi
  | cons a xs ih =>
    simp only [List.map_cons, List.sum_cons] at bound
    have lower (k : Nat) (hk : k < xs.length) : weight xs[k] ≤ (xs.map weight).sum :=
      member_le_sum (List.mem_map_of_mem (List.getElem_mem hk))
    cases i <;> cases j
    · rfl
    · simp only [List.getElem_cons_zero, List.getElem_cons_succ] at v w
      have := lower _ (by simpa using hj)
      omega
    · simp only [List.getElem_cons_zero, List.getElem_cons_succ] at v w
      have := lower _ (by simpa using hi)
      omega
    · exact congrArg Nat.succ (ih (by omega) (by simpa using hi) (by simpa using hj) v w)

private theorem fresh_producer (clean : ∀ r ∈ R, ∀ p ∈ r.conclusions, p.name ≠ "Fr")
    {g : GroundRuleInstance F P E} (inst : IsGroundInstance sig (R ++ [freshRule]) g)
    {x : MsgE F P E} (mem : ⟨"Fr", false, [x]⟩ ∈ g.conclusions) : g = freshInst x := by
  obtain ⟨r, hr, θ, _, rfl⟩ := inst
  rcases List.mem_append.mp hr with hr | hr
  · obtain ⟨p, hp, eq⟩ := List.mem_map.mp mem
    exact (clean r hr p hp (congrArg Fact.name eq)).elim
  · obtain rfl := List.mem_singleton.mp hr
    simp [freshRule, Rule.inst, Fact.inst] at mem
    subst x
    rfl

private theorem fresh_supply (clean : ∀ r ∈ R, ∀ p ∈ r.conclusions, p.name ≠ "Fr")
    {seq : StepSequence F P E} {s : State F P E} (steps : followsSteps sig R s seq)
    (distinct : freshValuesUnique seq) (x : MsgE F P E) :
    (seq.map (fun p => Multiset.ofList p.1.conclusions ⟨"Fr", false, [x]⟩)).sum ≤ 1 := by
  classical
  let f : GFact F P E := ⟨"Fr", false, [x]⟩
  have whenPositive {g : GroundRuleInstance F P E} (hg : IsGroundInstance sig (R ++ [freshRule]) g)
      (pos : 0 < Multiset.ofList g.conclusions f) : g = freshInst x :=
    fresh_producer clean hg (Multiset.toSet_ofList.mp pos)
  induction seq generalizing s with
  | nil => simp
  | cons step seq ih =>
    obtain ⟨g, s'⟩ := step
    have tailUnique : freshValuesUnique seq :=
      fun i j n hi hj => Nat.succ.inj (distinct (i+1) (j+1) n hi hj)
    have tail := ih steps.2 tailUnique
    change Multiset.ofList g.conclusions f + (seq.map (fun p => Multiset.ofList p.1.conclusions f)).sum ≤ 1
    by_cases h : 0 < Multiset.ofList g.conclusions f
    · obtain rfl := whenPositive steps.1.1 h
      have noMore (p) (hp : p ∈ seq) : Multiset.ofList p.1.conclusions f = 0 := by
        apply Nat.eq_zero_of_not_pos
        intro pos
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hp
        have inst : IsGroundInstance sig (R ++ [freshRule]) seq[i].1 := followsSteps_instance steps.2 hi
        have eq := whenPositive inst pos
        have impossible := distinct 0 (i+1) x rfl (by simp [List.getElem?_eq_getElem hi, eq])
        omega
      have zero : (seq.map (fun p => Multiset.ofList p.1.conclusions f)).sum = 0 := by
        apply List.sum_eq_zero_iff_forall_eq_nat.mpr
        intro n hn
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hn
        exact noMore p hp
      rw [zero]
      change Multiset.ofList [f] f + 0 ≤ 1
      simp [Multiset.ofList]
    · change (seq.map (fun p => Multiset.ofList p.1.conclusions f)).sum ≤ 1 at tail
      omega

theorem linear_consumption_le_production {ex : Execution F P E} (valid : ex.Valid sig R) (f : GFact F P E) :
    (ex.seq.map (fun p => lfacts p.1.premises f)).sum ≤
      (ex.seq.map (fun p => Multiset.ofList p.1.conclusions f)).sum := by
  have bound := spending_bound valid.2.1 f
  rw [valid.1] at bound
  change _ ≤ 0 + _ at bound
  simpa only [Nat.zero_add] using bound

/-- The complete execution can spend each linear fresh fact at most once,
including multiple occurrences within a single premise list. -/
theorem fresh_consumption_bound {ex : Execution F P E} (valid : ex.Valid sig R)
    (clean : ∀ r ∈ R, ∀ p ∈ r.conclusions, p.name ≠ "Fr") (x : MsgE F P E) :
    (ex.seq.map (fun p => lfacts p.1.premises ⟨"Fr", false, [x]⟩)).sum ≤ 1 := by
  let f : GFact F P E := ⟨"Fr", false, [x]⟩
  have spend := spending_bound valid.2.1 f
  have supply := fresh_supply clean valid.2.1 valid.2.2 x
  change (ex.seq.map (fun p => Multiset.ofList p.1.conclusions f)).sum ≤ 1 at supply
  rw [valid.1] at spend
  change _ ≤ 0 + _ at spend
  change (ex.seq.map (fun p => lfacts p.1.premises f)).sum ≤ 1
  omega

theorem fresh_consumption_at {ex : Execution F P E} (valid : ex.Valid sig R)
    (clean : ∀ r ∈ R, ∀ p ∈ r.conclusions, p.name ≠ "Fr") (x : MsgE F P E)
    {k : Nat} (hk : k < ex.seq.length) : lfacts ex.seq[k].1.premises ⟨"Fr",false,[x]⟩ ≤ 1 :=
  Nat.le_trans (member_le_sum (List.mem_map_of_mem (f := fun p => lfacts p.1.premises ⟨"Fr",false,[x]⟩)
    (List.getElem_mem hk))) (fresh_consumption_bound valid clean x)

/-- Two steps consuming the same linear fresh fact coincide when Fresh is its
only producer. This uses all three conditions on valid executions. -/
theorem fresh_consumers_unique {ex : Execution F P E} (valid : ex.Valid sig R)
    (clean : ∀ r ∈ R, ∀ p ∈ r.conclusions, p.name ≠ "Fr")
    (x : MsgE F P E) {i j : Nat} (hi : i < ex.seq.length) (hj : j < ex.seq.length)
    (a : ⟨"Fr", false, [x]⟩ ∈ ex.seq[i].1.premises)
    (b : ⟨"Fr", false, [x]⟩ ∈ ex.seq[j].1.premises) : i = j := by
  let f : GFact F P E := ⟨"Fr", false, [x]⟩
  apply unique_index_of_sum_le_one (fun p => lfacts p.1.premises f) (xs := ex.seq) (fresh_consumption_bound valid clean x) hi hj
  · exact Multiset.toSet_ofList.mpr (List.mem_filter.mpr ⟨a, rfl⟩)
  · exact Multiset.toSet_ofList.mpr (List.mem_filter.mpr ⟨b, rfl⟩)

end Execution
end Tamarin.Semantics
