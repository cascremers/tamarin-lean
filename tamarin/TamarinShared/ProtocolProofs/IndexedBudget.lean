import TamarinShared.ProtocolProofs.LinearBudget

namespace Tamarin.Semantics.IndexedBudget

open scoped Classical

abbrev Fields := List (String × Nat)

variable {α : Type}

def field (select : Fields) (f : Fact α) : Option α :=
  (select.lookup f.name).bind fun i => f.args[i]?

def freshField (f : Fact α) : Option α :=
  if f.name = "Fr" ∧ !f.persistent then
    match f.args with | [x] => some x | _ => none
  else none

/-- Each outgoing token or counted action can be charged to a consumed
token or a fresh allocation with the same argument. -/
def balanced (states events : Fields) (r : Rule) : Bool :=
  decide (((r.actions.filterMap (field events)) ++ r.conclusions.filterMap (field states)).Sublist
    (((r.premises.filter (fun f => !f.persistent)).filterMap (field states)) ++ r.premises.filterMap freshField))

variable {F P : Type} [PubConst P] {E : List Equation}

private abbrev inst (σ : GSubst F P) (E : List Equation) (t : TheoryTerm) := (t.inst σ).cls E

private theorem field_map (select : Fields) (f : Fact TheoryTerm) (σ : GSubst F P) :
    field select (f.inst E σ) = (field select f).map (inst σ E) := by
  unfold field
  change ((select.lookup f.name).bind fun i => (f.args.map (inst σ E))[i]?) = _
  cases select.lookup f.name <;> simp [List.getElem?_map]

private theorem fresh_map (f : Fact TheoryTerm) (σ : GSubst F P) :
    freshField (f.inst E σ) = (freshField f).map (inst σ E) := by
  rcases f with ⟨s,b,xs⟩
  rcases xs with _ | ⟨a,_ | ⟨b,rest⟩⟩ <;> simp [freshField,Fact.inst,inst] <;> split <;> rfl

noncomputable def hit (select : Fields) (x : MsgE F P E) (f : GFact F P E) : Bool :=
  decide (field select f = some x)

private theorem counts (select : Fields) (x : MsgE F P E) (fs : List (Fact TheoryTerm)) (σ : GSubst F P) :
    ((fs.map (Fact.inst E σ)).countP (hit select x)) =
      (((fs.filterMap (field select)).map (inst σ E)).count x) := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    simp only [List.map_cons,List.countP_cons,hit,field_map,List.filterMap_cons]
    cases field select f <;> simp [ih,List.count_cons,beq_iff_eq,hit]

private theorem freshCount (x : MsgE F P E) (fs : List (Fact TheoryTerm)) (σ : GSubst F P) :
    (((fs.filterMap freshField).map (inst σ E)).count x) =
      lfacts (fs.map (Fact.inst E σ)) ⟨"Fr",false,[x]⟩ := by
  classical
  letI : DecidableEq (GFact F P E) := fun a b => Classical.propDecidable (a = b)
  induction fs with
  | nil => simp [lfacts,Multiset.ofList]
  | cons f fs ih =>
    change _ = (((f.inst E σ :: fs.map (Fact.inst E σ)).filter (fun a => !a.persistent)).count ⟨"Fr",false,[x]⟩)
    change _ = (((fs.map (Fact.inst E σ)).filter (fun a => !a.persistent)).count ⟨"Fr",false,[x]⟩) at ih
    rcases f with ⟨n,b,xs⟩
    cases b <;> by_cases hn : n = "Fr" <;> rcases xs with _ | ⟨a,_ | ⟨b,rest⟩⟩ <;>
      simp [freshField,List.count_cons,Fact.inst,ih,hn,inst,beq_iff_eq]

theorem balance {T : Theory} (states events : Fields)
    (allRules : (T.protocolAndDeductionRules ++ [freshRule]).all (balanced states events) = true)
    (x : MsgE F P T.sig.equations) (g : GroundRuleInstance F P T.sig.equations)
    (hg : IsGroundInstance T.sig (T.protocolAndDeductionRules ++ [freshRule]) g) :
    g.actions.countP (hit events x) + g.conclusions.countP (hit states x) ≤
      (g.premises.filter (fun f => !f.persistent)).countP (hit states x) + lfacts g.premises ⟨"Fr",false,[x]⟩ := by
  obtain ⟨r,hr,σ,_,rfl⟩ := hg
  have sub := of_decide_eq_true (List.all_eq_true.mp allRules r hr)
  have bound := (sub.map (inst σ T.sig.equations)).count_le x
  simp only [List.map_append,List.count_append] at bound
  have filtered : ((r.inst T.sig.equations σ).premises.filter (fun f => !f.persistent)) =
      (r.premises.filter (fun f => !f.persistent)).map (Fact.inst T.sig.equations σ) := by
    simp [Rule.inst,List.filter_map,Function.comp_def,Fact.inst]
  rw [filtered]
  change ((r.actions.map _).countP _) + ((r.conclusions.map _).countP _) ≤ _ + lfacts (r.premises.map _) _
  simpa only [counts,← freshCount] using bound

theorem uniqueTime {T : Theory} (states events : Fields)
    (allRules : (T.protocolAndDeductionRules ++ [freshRule]).all (balanced states events) = true)
    (clean : T.protocolAndDeductionRules.all (fun r => r.conclusions.all (·.name != "Fr")) = true)
    {tr : Trace F P T.sig.equations} (valid : IsTrace T.sig T.protocolAndDeductionRules tr)
    {f g : GFact F P T.sig.equations} (x : MsgE F P T.sig.equations)
    (hitF : field events f = some x) (hitG : field events g = some x)
    {i j : Rat} (left : tr.actionOccursAt f i) (right : tr.actionOccursAt g j) : i = j :=
  Theory.action_time_of_budget valid clean x (hit states x) (hit events x)
    (balance states events allRules x) (by simp [hit,hitF]) (by simp [hit,hitG]) left right

def balancedFrom (states events : Fields) (source : String) (r : Rule) : Bool :=
  decide (((r.actions.filterMap (field events)) ++ r.conclusions.filterMap (field states)).Sublist
    (((r.premises.filter (fun f => !f.persistent)).filterMap (field states)) ++
      r.actions.filterMap (field [(source,0)])))

theorem balanceFrom {T : Theory} (states events : Fields) (source : String)
    (checked : (T.protocolAndDeductionRules ++ [freshRule]).all (balancedFrom states events source) = true)
    (x : MsgE F P T.sig.equations) (g : GroundRuleInstance F P T.sig.equations)
    (hg : IsGroundInstance T.sig (T.protocolAndDeductionRules ++ [freshRule]) g) :
    g.actions.countP (hit events x) + g.conclusions.countP (hit states x) ≤
      (g.premises.filter (fun f => !f.persistent)).countP (hit states x) +
        g.actions.countP (hit [(source,0)] x) := by
  obtain ⟨r,hr,σ,_,rfl⟩ := hg
  have sub := of_decide_eq_true (List.all_eq_true.mp checked r hr)
  have bound := (sub.map (inst σ T.sig.equations)).count_le x
  simp only [List.map_append,List.count_append] at bound
  have filtered : ((r.inst T.sig.equations σ).premises.filter (fun f => !f.persistent)) =
      (r.premises.filter (fun f => !f.persistent)).map (Fact.inst T.sig.equations σ) := by
    simp [Rule.inst,List.filter_map,Function.comp_def,Fact.inst]
  rw [filtered]
  change ((r.actions.map _).countP _) + ((r.conclusions.map _).countP _) ≤ _ + (r.actions.map _).countP _
  simpa only [counts] using bound

/-- Each selected state output consumes a fresh fact with the same argument. -/
def freshlyFunded (states : Fields) (r : Rule) : Bool :=
  decide ((r.conclusions.filterMap (field states)).Sublist (r.premises.filterMap freshField))

theorem uniqueConsumption {T : Theory} {ex : Execution F P T.sig.equations}
    (valid : ex.Valid T.sig T.protocolAndDeductionRules) (states : Fields)
    (funded : (T.protocolAndDeductionRules ++ [freshRule]).all (freshlyFunded states) = true)
    (clean : T.protocolAndDeductionRules.all (fun r => r.conclusions.all (·.name != "Fr")) = true)
    (x : MsgE F P T.sig.equations) {i j : Nat} (hi : i < ex.seq.length) (hj : j < ex.seq.length)
    {p q : GFact F P T.sig.equations} (left : p ∈ ex.seq[i].1.premises) (right : q ∈ ex.seq[j].1.premises)
    (pl : p.persistent = false) (ql : q.persistent = false)
    (keyP : field states p = some x) (keyQ : field states q = some x) : i = j := by
  let spent := fun (s : GroundRuleInstance F P T.sig.equations × State F P T.sig.equations) =>
    (s.1.premises.filter (fun f => !f.persistent)).countP (hit states x)
  have bound : (ex.seq.map (fun step => step.1.conclusions.countP (hit states x))).sum ≤
      (ex.seq.map (fun step => lfacts step.1.premises ⟨"Fr",false,[x]⟩)).sum := by
    have mono {α : Type} (xs : List α) (a b : α → Nat) (le : ∀ s ∈ xs, a s ≤ b s) :
        (xs.map a).sum ≤ (xs.map b).sum := by
      induction xs with
      | nil => exact Nat.le_refl 0
      | cons s ss ih =>
        exact Nat.add_le_add (le s (.head _)) (ih (fun t ht => le t (.tail _ ht)))
    apply mono
    intro step hs
    obtain ⟨k,hk,rfl⟩ := List.mem_iff_getElem.mp hs
    obtain ⟨r,hr,σ,_,eq⟩ := followsSteps_instance valid.2.1 hk
    rw [eq]
    have sub := of_decide_eq_true (List.all_eq_true.mp funded r hr)
    simpa only [Rule.inst,counts,← freshCount] using (sub.map (inst σ T.sig.equations)).count_le x
  have one := Nat.le_trans (ex.marked_consumption valid (hit states x)) (Nat.le_trans bound
    (ex.fresh_consumption_bound valid (fun r hr p hp => bne_iff_ne.mp
      (List.all_eq_true.mp (List.all_eq_true.mp clean r hr) p hp)) x))
  exact Execution.unique_index_of_sum_le_one spent one hi hj
    (List.countP_pos_iff.mpr ⟨p,List.mem_filter.mpr ⟨left,by simp [pl]⟩,by simp [hit,keyP]⟩)
    (List.countP_pos_iff.mpr ⟨q,List.mem_filter.mpr ⟨right,by simp [ql]⟩,by simp [hit,keyQ]⟩)

/-- Charge each selected conclusion either to a linear state carrying the same
field or to the fresh allocation of that field. Count the last state's output
separately so the bound applies at its producing step. -/
def balancedOutputs (states outputs : Fields) (r : Rule) : Bool :=
  decide (((r.conclusions.filterMap (field outputs)) ++ r.conclusions.filterMap (field states)).Sublist
    (((r.premises.filter (fun f => !f.persistent)).filterMap (field states)) ++ r.premises.filterMap freshField))

theorem uniqueOutput {T : Theory} {ex : Execution F P T.sig.equations}
    (valid : ex.Valid T.sig T.protocolAndDeductionRules) (states outputs : Fields)
    (checks : (T.protocolAndDeductionRules ++ [freshRule]).all (balancedOutputs states outputs) = true)
    (clean : T.protocolAndDeductionRules.all (fun r => r.conclusions.all (·.name != "Fr")) = true)
    (x : MsgE F P T.sig.equations) {i j : Nat} (hi : i < ex.seq.length) (hj : j < ex.seq.length)
    {p q : GFact F P T.sig.equations} (left : p ∈ ex.seq[i].1.conclusions) (right : q ∈ ex.seq[j].1.conclusions)
    (keyP : field outputs p = some x) (keyQ : field outputs q = some x) : i = j := by
  let produced := fun (s : GroundRuleInstance F P T.sig.equations × State F P T.sig.equations) =>
    s.1.conclusions.countP (hit outputs x)
  have total := LinearBudget.sum_balance ex.seq produced (fun s => s.1.conclusions.countP (hit states x))
    (fun s => (s.1.premises.filter (fun f => !f.persistent)).countP (hit states x))
    (fun s => lfacts s.1.premises ⟨"Fr",false,[x]⟩) (by
      intro s hs
      obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hs
      obtain ⟨r,hr,σ,_,eq⟩ := followsSteps_instance valid.2.1 hi
      simp only [produced,eq]
      have sub := of_decide_eq_true (List.all_eq_true.mp checks r hr)
      have bound := (sub.map (inst σ T.sig.equations)).count_le x
      simp only [List.map_append,List.count_append] at bound
      have filterEq : ((r.inst T.sig.equations σ).premises.filter (fun f => !f.persistent)) =
          (r.premises.filter (fun f => !f.persistent)).map (Fact.inst T.sig.equations σ) := by
        simp [Rule.inst,List.filter_map,Function.comp_def,Fact.inst]
      rw [filterEq]
      simpa only [Rule.inst,counts,← freshCount] using bound)
  have spent := ex.marked_consumption valid (hit states x)
  have fresh := ex.fresh_consumption_bound valid (fun r hr p hp => bne_iff_ne.mp
    (List.all_eq_true.mp (List.all_eq_true.mp clean r hr) p hp)) x
  have one : (ex.seq.map produced).sum ≤ 1 := by omega
  exact Execution.unique_index_of_sum_le_one produced one hi hj
    (List.countP_pos_iff.mpr ⟨p,left,by simp [hit,keyP]⟩)
    (List.countP_pos_iff.mpr ⟨q,right,by simp [hit,keyQ]⟩)

end Tamarin.Semantics.IndexedBudget
