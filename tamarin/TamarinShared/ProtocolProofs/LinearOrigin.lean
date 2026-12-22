import TamarinShared.ProtocolProofs.LinearHistory
import TamarinShared.ProtocolProofs.IndexedBudget

namespace Tamarin.Semantics
open CausalPredecessor IndexedBudget LinearHistory
variable {F P : Type} [PubConst P] {T : Theory} {tr : Trace F P T.sig.equations}

namespace LinearHistory
/-- Each observed action for this session must accompany a write to its token. -/
def writes (states events : Fields) (r : Rule) : Bool :=
  (r.actions.filterMap (field events)).all fun x => (r.conclusions.filterMap (field states)).contains x

variable {E : List Equation}

def Gap (tr : Trace F P E) (events : Fields) (key : MsgE F P E) (u t : Rat) : Prop :=
  ∀ {f k}, tr.actionOccursAt f k → field events f = some key → u < k → k < t → False

private theorem namedField (cols : Fields) (p : Fact TheoryTerm) (σ : GSubst F P) :
    field cols (p.inst T.sig.equations σ) =
      (field cols p).map (fun x => (x.inst σ).cls T.sig.equations) := by
  unfold field
  change ((cols.lookup p.name).bind fun i => (p.args.map (fun x => (x.inst σ).cls T.sig.equations))[i]?) = _
  cases cols.lookup p.name <;> simp [List.getElem?_map]

private theorem writesGround (states events : Fields) {r : Rule} (checked : writes states events r = true)
    (σ : GSubst F P) (key : MsgE F P T.sig.equations) {f} (act : f ∈ (r.inst _ σ).actions)
    (selected : field events f = some key) :
    ∃ c ∈ (r.inst _ σ).conclusions, hit states key c = true := by
  classical
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp act
  rw [namedField (T := T),Option.map_eq_some_iff] at selected
  obtain ⟨x,hx,rfl⟩ := selected
  have matched := List.all_eq_true.mp checked x (List.mem_filterMap.mpr ⟨p,hp,hx⟩)
  obtain ⟨c,hc,eq⟩ := List.mem_filterMap.mp (List.contains_iff_mem.mp matched)
  refine ⟨c.inst _ σ,List.mem_map_of_mem hc,?_⟩
  simp [hit,namedField (T := T),eq]

private theorem lastWriter {ex : Execution F P E} {pick : G F P E → Bool}
    {history : Nat → List (G F P E)} (empty : history 0 = [])
    (links : ∀ i (hi : i < ex.seq.length), Link pick ex.seq[i].1 (history i) (history (i+1)))
    {i : Nat} (hi : i ≤ ex.seq.length) {f : G F P E} (held : f ∈ history i) :
    ∃ j, ∃ hj : j < i, f ∈ outputs pick ex.seq[j].1 ∧
      ∀ k (jk : j < k) (ki : k < i), outputs pick ex.seq[k].1 = [] := by
  induction i with
  | zero => rw [empty] at held; contradiction
  | succ i ih =>
    rcases links i (by omega) with ⟨_,out,unchanged⟩ | ⟨_,set⟩
    · obtain ⟨j,hj,hf,no⟩ := ih (by omega) (unchanged ▸ held)
      refine ⟨j,by omega,hf,?_⟩
      intro k jk ki
      by_cases last : k = i
      · exact last ▸ out
      · exact no k jk (by omega)
    · exact ⟨i,by omega,set ▸ held,by intro k jk ki; omega⟩

end LinearHistory

/-- The immediate preceding writer of a linear session token. No monitored
action for the same key can occur between the write and the use. -/
theorem FiringAt.lastTrackedOrigin (states events : Fields) (key : MsgE F P T.sig.equations)
    (clean : T.protocolAndDeductionRules.all (fun r => r.conclusions.all (·.name != "Fr")) = true)
    (balanced : (T.protocolAndDeductionRules ++ [freshRule]).all (IndexedBudget.balanced states []) = true)
    (touches : (T.protocolAndDeductionRules ++ [freshRule]).all (LinearHistory.writes states events) = true)
    {t r σ} (fire : FiringAt T tr t r σ) (p : Fact TheoryTerm) (hp : p ∈ r.premises)
    (lin : p.persistent = false) (fieldEq : field states (p.inst _ σ) = some key) :
    ∃ ep ∈ T.producers p.name, ∃ τ u, u < t ∧ FiringAt T tr u ep.1 τ ∧
      ep.2.inst T.sig.equations τ = p.inst T.sig.equations σ ∧ Gap tr events key u t := by
  classical
  obtain ⟨sorted,ex,valid,rfl,i,hi,rfl,same⟩ := fire
  let pick := hit states key
  obtain ⟨history,empty,links⟩ := LinearHistory.ofExecution valid key pick clean (by
    intro k s θ current hs
    have budget := IndexedBudget.balance states [] balanced key (s.inst _ θ) ⟨s,hs,θ,current.sorted,rfl⟩
    simp only [outputs,inputs,← List.countP_eq_length_filter,pick]
    omega)
  have stored : p.inst T.sig.equations σ ∈ inputs pick ex.seq[i].1 := by
    rw [same]
    exact List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨List.mem_map_of_mem hp,by simp [Fact.inst,lin]⟩,by simp [pick,hit,fieldEq]⟩
  have now : p.inst T.sig.equations σ ∈ history i := by
    rcases links i hi with ⟨none,_,_⟩ | ⟨consumed,_⟩
    · rw [none] at stored; contradiction
    · exact consumed ▸ stored
  obtain ⟨j,hj,writer,gap⟩ := LinearHistory.lastWriter empty links (Nat.le_of_lt hi) now
  have earlier : j < ex.seq.length := by omega
  have produced := (List.mem_filter.mp writer).1
  obtain ⟨s,hs,τ,sort,eq⟩ := followsSteps_instance valid.2.1 earlier
  rw [eq] at produced
  obtain ⟨c,hc,found⟩ := List.mem_map.mp produced
  have cname : c.name = p.name := congrArg (fun f : GFact F P T.sig.equations => f.name) found
  refine ⟨(s,c),List.mem_flatMap.mpr ⟨s,hs,List.mem_map.mpr ⟨c,List.mem_filter.mpr ⟨hc,beq_iff_eq.mpr cname⟩,rfl⟩⟩,
    τ,((j+1 : Nat) : Rat),by exact_mod_cast (show j+1 < i+1 by omega),⟨sort,ex,valid,rfl,j,earlier,rfl,eq⟩,found,?_⟩
  intro f k seen matched first last
  obtain ⟨n,rfl,⟨pos,bound⟩,occurred⟩ := seen
  have lim : n ≤ ex.seq.length := by simpa [Execution.trace,traceOf_length] using bound
  have jn : j+1 < n := by exact_mod_cast first
  have ni : n < i+1 := by exact_mod_cast last
  have h := (traceOf_at ex.seq pos lim f).mp occurred
  obtain ⟨s,hs,θ,_,atStep⟩ := followsSteps_instance valid.2.1 (k := n-1) (by omega)
  rw [atStep] at h
  obtain ⟨c,hc,picked⟩ := LinearHistory.writesGround states events (List.all_eq_true.mp touches s hs) θ key h matched
  have member : c ∈ outputs pick ex.seq[n-1].1 := by rw [atStep]; exact List.mem_filter.mpr ⟨hc,picked⟩
  rw [gap (n-1) (by omega) (by omega)] at member
  contradiction

end Tamarin.Semantics
