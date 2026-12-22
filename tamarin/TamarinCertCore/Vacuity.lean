import TamarinCertCore.TraceResult
import TamarinShared.NoTrace

/-! Discharge claims by absence of an action in the embedded theory.
The exporter proposes the claim. The check includes protocol, deduction
and fresh rules and uses the active declarations after preprocessing.

Only a lemma of the theory qualifies (`mem`). No rule of the semantics logs
Tamarin's knowledge facts `KU` and `KD`, so a claim about them would count as absent
here while Tamarin decides it on its annotated graphs. The reader keeps such lemmas
outside the theory's lemmas (`Tamarin/DSL/DataOnly.lean`), and the check refuses a
formula that names them. -/
namespace Tamarin.Cert.Vacuity
open Tamarin.Semantics

/-- A missing action makes a conjunction and its existential closure impossible. -/
private def impossible (T : Theory) : Formula → Bool
  | .action a _ => (T.protocolAndDeductionRules ++ [freshRule]).all fun r =>
      r.actions.all (·.name != a.name)
  | .and p q => impossible T p || impossible T q
  | .ex _ p => impossible T p
  | _ => false

/-- Universal implications hold if a necessary premise is impossible. -/
private def forced (T : Theory) : Formula → Bool
  | .all _ p => forced T p
  | .imp p q => impossible T p || forced T q
  | .not p => impossible T p
  | _ => false

/-- What `holds` asks of a universal lemma's formula. -/
def holdsCheck (T : Theory) (f : Formula) : Bool := traceActions f && forced T f

/-- What `noTrace` asks of an existential lemma's formula. -/
def noTraceCheck (T : Theory) (f : Formula) : Bool := traceActions f && impossible T f

variable {T : Theory} {tr : Trace FV PV T.sig.equations}

private theorem absent {a : GFact FV PV T.sig.equations}
    (h : (T.protocolAndDeductionRules ++ [freshRule]).all
      (fun r => r.actions.all (·.name != a.name)) = true)
    {s : State FV PV T.sig.equations} {seq : StepSequence FV PV T.sig.equations}
    (steps : followsSteps T.sig T.protocolAndDeductionRules s seq) (i : Nat)
    (seen : ((traceOf seq)[i]?).getD (fun _ => False) a) : False := by
  induction seq generalizing s i with
  | nil => exact seen
  | cons step seq ih =>
    obtain ⟨g, next⟩ := step
    cases i with
    | succ i => exact ih steps.2 i seen
    | zero =>
      change a ∈ g.actions at seen
      obtain ⟨r, hr, σ, _, rfl⟩ := steps.1.1
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp seen
      exact (bne_iff_ne.mp (List.all_eq_true.mp (List.all_eq_true.mp h r hr) p hp)) rfl

private theorem impossible_sound (valid : IsTrace T.sig T.protocolAndDeductionRules tr)
    (p : Formula) (h : impossible T p = true) (v : Valuation FV PV) : ¬ Sat T.sig tr v p := by
  induction p generalizing v with
  | action a t =>
    obtain ⟨ex, hv, rfl⟩ := valid
    rintro ⟨k, _, _, seen⟩
    exact absent (T := T) (a := a.inst _ v.msg) h hv.2.1 (k-1) seen
  | and p q hp hq =>
    rintro ⟨sp, sq⟩
    exact (Bool.or_eq_true_iff.mp h).elim (fun c => hp c v sp) (fun c => hq c v sq)
  | ex x p ih =>
    cases x with
    | msg x => rintro ⟨b, _, hb⟩; exact ih h _ hb
    | time i => rintro ⟨q, hq⟩; exact ih h _ hq
  | _ => cases h

private theorem forced_sound (valid : IsTrace T.sig T.protocolAndDeductionRules tr)
    (p : Formula) (h : forced T p = true) (v : Valuation FV PV) : Sat T.sig tr v p := by
  induction p generalizing v with
  | all x p ih =>
    cases x with
    | msg x => exact fun b _ => ih h (v.updMsg x b)
    | time i => exact fun q => ih h (v.updTime i q)
  | imp p q _ ih =>
    intro sp
    exact (Bool.or_eq_true_iff.mp h).elim
      (fun c => (impossible_sound valid p c v sp).elim) (fun c => ih c v)
  | «not» p => exact impossible_sound valid p h v
  | _ => cases h

/-- A universal formula whose guard requires an absent action holds on every admissible trace. -/
theorem holds (T : Theory) (L : Lemma) (_mem : L ∈ T.lemmas)
    (q : L.traceQuantifier = .allTraces) (h : holdsCheck T L.formula = true) : Holds FV PV T L := by
  unfold Holds
  rw [q]
  exact fun _ ht v _ => forced_sound ht.1 L.formula (Bool.and_eq_true_iff.mp h).2 v

/-- No witness exists when the formula requires an absent action. -/
theorem noTrace (T : Theory) (L : Lemma) (_mem : L ∈ T.lemmas)
    (q : L.traceQuantifier = .existsTrace) (h : noTraceCheck T L.formula = true) : ¬ Holds FV PV T L :=
  noTrace_of_negation q (by
    unfold Holds
    exact fun _ ht v _ => impossible_sound ht.1 L.formula (Bool.and_eq_true_iff.mp h).2 v)

end Tamarin.Cert.Vacuity
