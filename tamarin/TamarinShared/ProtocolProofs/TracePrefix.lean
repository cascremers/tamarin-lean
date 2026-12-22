import Tamarin.Semantics.Restrictions

namespace Tamarin.Semantics

variable {F P : Type} [PubConst P] {E : List Equation}

private theorem follows_take {sig : Signature} {rules : List Rule} {s : State F P E}
    {steps : StepSequence F P E} (h : followsSteps sig rules s steps) (n : Nat) :
    followsSteps sig rules s (steps.take n) := by
  induction n generalizing s steps with
  | zero => trivial
  | succ n ih =>
    cases steps with
    | nil => trivial
    | cons hd tail => exact ⟨h.1, ih h.2⟩

/-- The actual prefix of a chosen execution retains its step indices and substitutions. -/
def Execution.take (ex : Execution F P E) (n : Nat) : Execution F P E := ⟨ex.init,ex.seq.take n⟩

theorem Execution.valid_take {sig : Signature} {rules : List Rule} {ex : Execution F P E}
    (valid : ex.Valid sig rules) (n : Nat) : (ex.take n).Valid sig rules := by
  obtain ⟨init,steps,fresh⟩ := valid
  refine ⟨init,follows_take steps n,?_⟩
  intro i j v hi hj
  apply fresh i j v
  · by_cases bound : i < n
    · simpa [Execution.take,List.getElem?_take,bound] using hi
    · simp [Execution.take,List.getElem?_take,bound] at hi
  · by_cases bound : j < n
    · simpa [Execution.take,List.getElem?_take,bound] using hj
    · simp [Execution.take,List.getElem?_take,bound] at hj

theorem Execution.trace_take (ex : Execution F P E) (n : Nat) :
    (ex.take n).trace = ex.trace.take n := by simp [Execution.take,Execution.trace,traceOf,List.map_take]

theorem IsTrace.take {sig : Signature} {rules : List Rule} {tr : Trace F P E}
    (h : IsTrace sig rules tr) (n : Nat) : IsTrace sig rules (tr.take n) := by
  obtain ⟨ex,valid,rfl⟩ := h
  exact ⟨ex.take n,ex.valid_take valid n,ex.trace_take n⟩

omit [PubConst P] in
private theorem occurs_of_take {tr : Trace F P E} {n t f}
    (h : Trace.actionOccursAt (tr.take n) f t) : tr.actionOccursAt f t := by
  obtain ⟨k,rfl,⟨pos,len⟩,seen⟩ := h
  rw [List.length_take] at len
  have inside : k - 1 < n := by omega
  exact ⟨k,rfl,⟨pos,by omega⟩,by simpa [Trace.at,List.getElem?_take,inside] using seen⟩

/-- Check the polarity of action atoms. A negative formula persists when
action occurrences are removed. A positive formula persists when they are added. -/
def Formula.actionPolarity (positive : Bool) : Formula → Bool
  | .action _ _ => positive
  | .not g => g.actionPolarity !positive
  | .imp g h => g.actionPolarity !positive && h.actionPolarity positive
  | .and g h | .or g h => g.actionPolarity positive && h.actionPolarity positive
  | .all _ g | .ex _ g => g.actionPolarity positive
  | .iff _ _ => false
  | _ => true

private theorem sat_of_polarity (sig : Signature) (f : Formula)
    {small large : Trace F P sig.equations} (incl : ∀ {a t}, small.actionOccursAt a t → large.actionOccursAt a t)
    (θ : Valuation F P) (pol : Bool) (check : f.actionPolarity pol = true) :
    Sat sig (if pol then small else large) θ f → Sat sig (if pol then large else small) θ f := by
  induction f generalizing θ pol with
  | action => cases pol <;> simp_all [Formula.actionPolarity,Sat]
  | tless | teq | eq | subterm | true | false => exact id
  | not g ih =>
    intro h hg
    apply h
    cases pol <;> exact ih θ _ check hg
  | imp g h ig ih =>
    obtain ⟨cg,ch⟩ := Bool.and_eq_true_iff.mp check
    intro imp hg
    apply ih θ pol ch
    apply imp
    cases pol <;> exact ig θ _ cg hg
  | and g h ig ih =>
    obtain ⟨cg,ch⟩ := Bool.and_eq_true_iff.mp check
    exact fun ⟨a,b⟩ => ⟨ig θ pol cg a,ih θ pol ch b⟩
  | or g h ig ih =>
    obtain ⟨cg,ch⟩ := Bool.and_eq_true_iff.mp check
    exact Or.imp (ig θ pol cg) (ih θ pol ch)
  | iff => contradiction
  | all x g ih =>
    cases x with
    | msg => exact fun fact u hu => ih _ pol check (fact u hu)
    | time => exact fun fact q => ih _ pol check (fact q)
  | ex x g ih =>
    cases x with
    | msg => exact fun ⟨u,hu,fact⟩ => ⟨u,hu,ih _ pol check fact⟩
    | time => exact fun ⟨q,fact⟩ => ⟨q,ih _ pol check fact⟩

theorem Theory.admissible_take {T : Theory} {tr : Trace F P T.sig.equations}
    (valid : T.IsAdmissibleTrace tr) (closed : T.restrictions.all (·.actionPolarity false) = true)
    (n : Nat) : T.IsAdmissibleTrace (tr.take n) := by
  refine ⟨valid.1.take n, ?_⟩
  intro r hr θ sorted
  exact sat_of_polarity T.sig r (small := tr.take n) (large := tr)
    (fun h => occurs_of_take h) θ false (List.all_eq_true.mp closed r hr) (valid.2 r hr θ sorted)

end Tamarin.Semantics
