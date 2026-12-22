import TamarinShared.ProtocolProofs.ExecutionInvariant
import TamarinShared.ProtocolProofs.LinearBudget

namespace Tamarin.Semantics.LinearHistory
open CausalPredecessor
variable {F P : Type} [PubConst P] {E : List Equation}

abbrev G (F P : Type) (E : List Equation) := GFact F P E
abbrev GR (F P : Type) (E : List Equation) := GroundRuleInstance F P E

def inputs (pick : G F P E → Bool) (g : GR F P E) := (g.premises.filter (fun f => !f.persistent)).filter pick
def outputs (pick : G F P E → Bool) (g : GR F P E) := g.conclusions.filter pick

/-- A step either leaves this session's token alone or consumes the entire
previous token and installs its replacement. An empty list means no token. -/
def Link (pick : G F P E → Bool) (g : GR F P E) (before after : List (G F P E)) :=
  (inputs pick g = [] ∧ outputs pick g = [] ∧ before = after) ∨
    (inputs pick g = before ∧ outputs pick g = after)

private theorem counts {α : Type _} [DecidableEq α] (pick : α → Bool) {f : α} (yes : pick f = true) (xs : List α) :
    (xs.filter pick).count f = xs.count f := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    by_cases h : a = f
    · subst a; simp [yes,ih]
    · cases v : pick a <;> simp [v,ih,h]

private theorem same_single {α : Type} [DecidableEq α] (xs ys : List α)
    (dom : ∀ f, xs.count f ≤ ys.count f) (small : ys.length ≤ 1) (nonempty : xs ≠ []) : xs = ys := by
  have len := LinearBudget.countP_mono (xs := xs) (ys := ys) (fun _ => true) dom
  simp at len
  rcases xs with _ | ⟨x,xt⟩
  · contradiction
  rcases ys with _ | ⟨y,yt⟩
  · simp at len
  change xt.length + 1 ≤ yt.length + 1 at len
  change yt.length + 1 ≤ 1 at small
  have xt0 : xt.length = 0 := by omega
  have yt0 : yt.length = 0 := by omega
  obtain rfl := List.length_eq_zero_iff.mp xt0
  obtain rfl := List.length_eq_zero_iff.mp yt0
  apply Classical.byContradiction
  intro h
  have ne : x ≠ y := fun eq => h (eq ▸ rfl)
  have impossible := dom x
  simp [Ne.symm ne] at impossible

private theorem sequence {sig : Signature} {R : List Rule} (pick : G F P E → Bool)
    (pay : GR F P E → Nat) (seq : StepSequence F P E)
    (localBound : ∀ z ∈ seq, (outputs pick z.1).length ≤ (inputs pick z.1).length + pay z.1)
    (state : State F P E) (steps : followsSteps sig R state seq) (initial : List (G F P E))
    (stock : ∀ f, pick f = true → state f = Multiset.ofList initial f)
    (budget : initial.length + (seq.map (fun p => pay p.1)).sum ≤ 1) :
    ∃ history : Nat → List (G F P E), history 0 = initial ∧
      ∀ k (hk : k < seq.length), Link pick seq[k].1 (history k) (history (k+1)) := by
  classical
  letI : DecidableEq (G F P E) := fun a b => Classical.propDecidable (a = b)
  induction seq generalizing state initial with
  | nil => exact ⟨fun _ => initial,rfl,by simp⟩
  | cons z zs ih =>
    obtain ⟨g,state'⟩ := z
    have dom (f : G F P E) : (inputs pick g).count f ≤ initial.count f := by
      by_cases marked : pick f = true
      · rw [inputs,counts pick marked,← show state f = initial.count f from stock f marked]
        exact steps.1.2.2.1 f
      · have absent : f ∉ inputs pick g := fun m => marked (List.mem_filter.mp m).2
        simp [List.count_eq_zero.mpr absent]
    have bound := localBound (g,state') (.head _)
    change (outputs pick g).length ≤ (inputs pick g).length + pay g at bound
    simp only [List.map_cons,List.sum_cons] at budget
    let ins := inputs pick g
    let outs := outputs pick g
    have links : ∃ after, Link pick g initial after ∧
        (∀ f, pick f = true → state' f = after.count f) ∧ after.length + (zs.map (fun p => pay p.1)).sum ≤ 1 := by
      have update (f) (marked : pick f = true) : state' f = initial.count f - ins.count f + outs.count f := by
        have h := congrFun steps.1.2.1 f
        change state' f = state f - lfacts g.premises f + Multiset.ofList g.conclusions f at h
        rw [stock f marked] at h
        simpa only [ins,outs,inputs,outputs,counts pick marked,lfacts,Multiset.ofList] using h
      by_cases silent : ins = [] ∧ outs = []
      · refine ⟨initial,Or.inl ⟨silent.1,silent.2,rfl⟩,?_,by omega⟩
        intro f marked
        simpa [silent.1,silent.2] using update f marked
      · have same : ins = initial := by
          by_cases empty : ins = []
          · have pos : 0 < outs.length := List.length_pos_iff.mpr (fun zero => silent ⟨empty,zero⟩)
            change outs.length ≤ ins.length + pay g at bound
            rw [empty,List.length_nil] at bound
            have len : initial.length = 0 := by omega
            exact empty.trans (List.length_eq_zero_iff.mp len).symm
          · exact same_single _ _ dom (by omega) empty
        refine ⟨outs,Or.inr ⟨same,rfl⟩,?_,?_⟩
        · intro f marked
          simpa [same] using update f marked
        · change outs.length ≤ ins.length + pay g at bound
          rw [same] at bound
          omega
    obtain ⟨after,link,stock',budget'⟩ := links
    obtain ⟨history,zero,rest⟩ := ih (fun z hz => localBound z (.tail _ hz)) state' steps.2 after stock' budget'
    refine ⟨fun n => match n with | 0 => initial | k+1 => history k,rfl,?_⟩
    intro k hk
    cases k with
    | zero => simpa [zero] using link
    | succ k => exact rest k (by simpa using hk)

/-- Project one execution onto a single session. A new token must consume
the session's fresh name. The semantics bounds that supply by one. -/
theorem ofExecution {T : Theory} {ex : Execution F P T.sig.equations}
    (valid : ex.Valid T.sig T.protocolAndDeductionRules) (key : MsgE F P T.sig.equations)
    (pick : G F P T.sig.equations → Bool)
    (clean : T.protocolAndDeductionRules.all (fun r => r.conclusions.all (·.name != "Fr")) = true)
    (localBound : ∀ {i r σ}, Execution.Fired T ex i r σ → r ∈ T.protocolAndDeductionRules ++ [freshRule] →
      let g := r.inst T.sig.equations σ
      (outputs pick g).length ≤ (inputs pick g).length + lfacts g.premises ⟨"Fr",false,[key]⟩) :
    ∃ history : Nat → List (G F P T.sig.equations), history 0 = [] ∧
      ∀ i (hi : i < ex.seq.length), Link pick ex.seq[i].1 (history i) (history (i+1)) := by
  refine sequence pick (fun g => lfacts g.premises ⟨"Fr",false,[key]⟩) ex.seq ?_ ex.init valid.2.1 [] ?_ ?_
  · intro z hz
    obtain ⟨i,hi,eq⟩ := List.getElem_of_mem hz
    obtain ⟨r,hr,σ,sorted,same⟩ := followsSteps_instance valid.2.1 hi
    have h := localBound (i := i) (r := r) (σ := σ) ⟨sorted,hi,same⟩ hr
    simpa only [← eq,same] using h
  · intro f _
    rw [valid.1]
    rfl
  · simpa only [List.length_nil,Nat.zero_add] using ex.fresh_consumption_bound valid (fun rr hr p hp =>
      bne_iff_ne.mp (List.all_eq_true.mp (List.all_eq_true.mp clean rr hr) p hp)) key

end Tamarin.Semantics.LinearHistory
