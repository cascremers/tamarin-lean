import TamarinShared.ProtocolProofs.LinearBudget
import TamarinShared.ProtocolProofs.FiniteRows

namespace Tamarin.Semantics.PrefixBudget

open FiniteRows
open scoped Classical

structure Flow where
  states : List String
  event : String
  width : Nat
  seed : Var

def prefixes (names : List String) (width : Nat) : List (Fact TheoryTerm) → List (List TheoryTerm)
  | [] => []
  | f :: fs => if names.contains f.name then f.args.take width :: prefixes names width fs else prefixes names width fs

def Flow.outgoing (p : Flow) (r : Rule) :=
  prefixes [p.event] p.width r.actions ++ prefixes p.states p.width r.conclusions

def Flow.incoming (p : Flow) (r : Rule) :=
  prefixes p.states p.width (r.premises.filter (fun f => !f.persistent))

private def labels (ts : List TheoryTerm) : List String :=
  ts.tail.map (fun t => match t with | .pub s => s | _ => "")

def template (v : Var) (ss : List String) : List TheoryTerm := .var v :: ss.map .pub

def Flow.initializes (p : Flow) (r : Rule) : Bool :=
  let keys := p.outgoing r
  let rows := keys.map labels
  r.premises.contains ⟨"Fr", false, [.var p.seed]⟩ &&
    keys == rows.map (template p.seed) && decide rows.Nodup

def Flow.balanced (p : Flow) (r : Rule) : Bool :=
  decide ((p.outgoing r).Sublist (p.incoming r)) || p.initializes r

variable {F P : Type} [PubConst P] {E : List Equation}

noncomputable def hit (names : List String) (width : Nat) (key : List (MsgE F P E)) (f : GFact F P E) : Bool :=
  names.contains f.name && (f.args.take width == key)

private abbrev instKey (θ : GSubst F P) (E : List Equation) (xs : List TheoryTerm) :=
  xs.map (fun x => (x.inst θ).cls E)

private theorem countMatches (θ : GSubst F P) (names : List String) (width : Nat) (key : List (MsgE F P E))
    (fs : List (Fact TheoryTerm)) :
    ((fs.map (Fact.inst E θ)).countP (hit names width key)) =
      (((prefixes names width fs).map (instKey θ E)).count key) := by
  induction fs with
  | nil => simp [prefixes]
  | cons f fs ih =>
    by_cases hn : f.name ∈ names
    · simp [prefixes, List.countP_cons, List.count_cons, hit, Fact.inst, hn, instKey, ih]
    · simp [prefixes, List.countP_cons, hit, Fact.inst, hn, ih]

private theorem literalList_inj (inj : ∀ a b, lit (F := F) (P := P) (E := E) a = lit b → a = b)
    {xs ys : List String} (h : xs.map lit = ys.map (lit (F := F) (P := P) (E := E))) : xs = ys := by
  induction xs generalizing ys with
  | nil => simpa using h.symm
  | cons x xs ih =>
    cases ys with
    | nil => simp at h
    | cons y ys =>
      obtain ⟨a,b⟩ := List.cons.inj h
      rw [inj _ _ a, ih b]

private theorem initialBound {p : Flow} {r : Rule} (θ : GSubst F P) (x : MsgE F P E) (tail : List (MsgE F P E))
    (inj : ∀ a b, lit (F := F) (P := P) (E := E) a = lit b → a = b)
    (init : p.initializes r = true) :
    (((p.outgoing r).map (instKey θ E)).count (x :: tail)) ≤ lfacts (r.inst E θ).premises ⟨"Fr",false,[x]⟩ := by
  simp only [Flow.initializes, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at init
  obtain ⟨⟨fresh,shape⟩,distinct⟩ := init
  let rows := (p.outgoing r).map labels
  let inject (ss : List String) := ((θ p.seed).cls E) :: ss.map lit
  have shape' : (p.outgoing r).map (instKey θ E) = rows.map inject := by
    conv => lhs; rw [shape]
    simp [instKey, template, rows, inject, List.map_map, Function.comp_def, lit, Term.inst_var, Term.inst_pub]
  rw [shape']
  have nodup : (rows.map inject).Nodup := by
    apply List.pairwise_map.mpr
    exact distinct.imp (fun ne eq => ne (literalList_inj inj (List.cons.inj eq).2))
  rw [nodup.count]
  split
  next mem =>
    obtain ⟨ss, _, h⟩ := List.mem_map.mp mem
    have same := (List.cons.inj h).1
    have present : (⟨"Fr",false,[x]⟩ : GFact F P E) ∈ (r.inst E θ).premises := by
      exact same ▸ List.mem_map_of_mem (List.contains_iff_mem.mp fresh)
    exact Multiset.toSet_ofList.mpr (List.mem_filter.mpr ⟨present,rfl⟩)
  next => omega

theorem Flow.balance {T : Theory} (p : Flow)
    (complete : (T.protocolAndDeductionRules ++ [freshRule]).all p.balanced = true)
    (inj : ∀ a b, lit (F := F) (P := P) (E := T.sig.equations) a = lit b → a = b)
    (x : MsgE F P T.sig.equations) (tail : List (MsgE F P T.sig.equations))
    (g : GroundRuleInstance F P T.sig.equations)
    (inst : IsGroundInstance T.sig (T.protocolAndDeductionRules ++ [freshRule]) g) :
    g.actions.countP (hit [p.event] p.width (x :: tail)) +
      g.conclusions.countP (hit p.states p.width (x :: tail)) ≤
      (g.premises.filter (fun f => !f.persistent)).countP (hit p.states p.width (x :: tail)) +
      lfacts g.premises ⟨"Fr",false,[x]⟩ := by
  obtain ⟨r, hr, θ, _, rfl⟩ := inst
  let E := T.sig.equations
  have filtered : ((r.inst E θ).premises.filter (fun f => !f.persistent)) =
      (r.premises.filter (fun f => !f.persistent)).map (Fact.inst E θ) := by
    simp [Rule.inst, List.filter_map, Function.comp_def, Fact.inst]
  rw [filtered]
  change ((r.actions.map _).countP _) + ((r.conclusions.map _).countP _) ≤ _
  rw [countMatches, countMatches, countMatches]
  change _ ≤ (((p.incoming r).map (instKey θ E)).count (x :: tail)) + _
  rw [← List.count_append, ← List.map_append]
  rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp complete r hr) with direct | seed
  · have sub := of_decide_eq_true direct
    exact Nat.le_trans ((sub.map (instKey θ E)).count_le (x :: tail)) (Nat.le_add_right ..)
  · exact Nat.le_trans (initialBound θ x tail inj seed) (Nat.le_add_left ..)

/-- A matching action spends a token with the same argument prefix. -/
theorem Flow.uses {T : Theory} (p : Flow) (name : String)
    (checked : (T.protocolAndDeductionRules ++ [freshRule]).all (fun r => r.actions.all fun a =>
      a.name != name || (p.incoming r).contains (a.args.take p.width)) = true)
    {key : List (MsgE F P T.sig.equations)} {f : GFact F P T.sig.equations}
    (hn : f.name = name) (hk : f.args.take p.width = key)
    (g : GroundRuleInstance F P T.sig.equations) (inst : IsGroundInstance T.sig (T.protocolAndDeductionRules ++ [freshRule]) g)
    (seen : f ∈ g.actions) :
    0 < (g.premises.filter (fun f => !f.persistent)).countP (hit p.states p.width key) := by
  obtain ⟨r, hr, θ, _, rfl⟩ := inst
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp seen
  have localCheck := List.all_eq_true.mp (List.all_eq_true.mp checked r hr) a ha
  change a.name = name at hn
  have mem : a.args.take p.width ∈ p.incoming r := by simpa [hn] using localCheck
  have filtered : ((r.inst T.sig.equations θ).premises.filter (fun f => !f.persistent)) =
      (r.premises.filter (fun f => !f.persistent)).map (Fact.inst T.sig.equations θ) := by
    simp [Rule.inst, List.filter_map, Function.comp_def, Fact.inst]
  rw [filtered, countMatches, List.count_pos_iff]
  apply List.mem_map.mpr
  refine ⟨a.args.take p.width,mem,?_⟩
  simpa only [Fact.inst,List.map_take,instKey] using hk

theorem Flow.uniqueTime {T : Theory} (p : Flow)
    (complete : (T.protocolAndDeductionRules ++ [freshRule]).all p.balanced = true)
    (clean : T.protocolAndDeductionRules.all (fun r => r.conclusions.all (·.name != "Fr")) = true)
    (inj : ∀ a b, lit (F := F) (P := P) (E := T.sig.equations) a = lit b → a = b)
    {tr : Trace F P T.sig.equations} (valid : IsTrace T.sig T.protocolAndDeductionRules tr)
    (x : MsgE F P T.sig.equations) (tail : List (MsgE F P T.sig.equations))
    {f h : GFact F P T.sig.equations} (leftName : f.name = p.event) (rightName : h.name = p.event)
    (leftKey : f.args.take p.width = x :: tail) (rightKey : h.args.take p.width = x :: tail)
    {i j : Rat} (left : tr.actionOccursAt f i) (right : tr.actionOccursAt h j) : i = j := by
  apply Theory.action_time_of_budget valid clean x (hit p.states p.width (x :: tail)) (hit [p.event] p.width (x :: tail))
    _ (by simp [hit,leftName,leftKey]) (by simp [hit,rightName,rightKey]) left right
  exact p.balance complete inj x tail

end Tamarin.Semantics.PrefixBudget
