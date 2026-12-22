import TamarinShared.ProtocolProofs.GroundExecution

namespace Tamarin.Semantics.GroundExecution

variable {T : Theory}

/-- A ground application can equal a Fresh instance only when both inputs and
actions are empty and it produces precisely one linear Fr fact. -/
def Application.freshShape (a : Application T) : Bool :=
  a.rule.premises.isEmpty && a.rule.actions.isEmpty &&
    (a.rule.conclusions.map fun f => (f.name, f.persistent, f.args.length)) == [("Fr", false, 1)]

def Application.generated (a : Application T) : Option Nat :=
  match a.conclusions with
  | [⟨"Fr", false, [.fresh n]⟩] => some n
  | _ => none

def freshCheck (as : List (Application T)) : Prop :=
  as.all (fun a => !a.freshShape || a.generated.isSome) = true ∧
  as.Pairwise (fun a b => (a.generated.isNone || a.generated != b.generated) = true)

instance (as : List (Application T)) : Decidable (freshCheck as) :=
  inferInstanceAs (Decidable (_ ∧ _))

private theorem shape_of_fresh {a : Application T} {v} (he : a.ground = freshInst v) :
    a.freshShape = true := by
  have hp := congrArg GroundRuleInstance.premises he
  have ha := congrArg GroundRuleInstance.actions he
  have hc := congrArg (fun g : GroundRuleInstance FV PV T.sig.equations =>
    g.conclusions.map fun f => (f.name, f.persistent, f.args.length)) he
  simp [Application.ground, Rule.inst, freshInst] at hp ha
  simp [Application.ground, Rule.inst, freshInst, Fact.inst, List.map_map,
    Function.comp_def] at hc
  simp [Application.freshShape, hp, ha, hc]

private theorem value_of_generated {a : Application T} {v n} (he : a.ground = freshInst v)
    (hn : a.generated = some n) : Msg.cls T.sig.equations (.fresh n : Message) = v := by
  have hc := congrArg GroundRuleInstance.conclusions he
  have heq : a.conclusions.map (quotientFact T.sig.equations) = [⟨"Fr", false, [v]⟩] := by
    simpa [Application.ground, Rule.inst, Application.conclusions, freshInst, List.map_map,
      Function.comp_def, quotient_instantiate] using hc
  unfold Application.generated at hn
  split at hn
  · rename_i k eq
    obtain rfl := Option.some.inj hn
    rw [eq] at heq
    simpa [quotientFact] using heq
  · contradiction

/-- Distinct fresh labels in the certificate imply E3 when distinct fresh values
are distinct modulo the theory's equations. The checked rule applications establish E1 and E2. -/
theorem isTraceWith_distinctFresh {rep : Representatives T.sig.equations} {as : List (Application T)} (run : executableWith rep [] as = true)
    (checked : freshCheck as)
    (inj : ∀ {i j : Nat}, Msg.cls T.sig.equations (.fresh i : Message) =
      Msg.cls T.sig.equations (.fresh j : Message) → i = j) :
    IsTrace T.sig T.protocolAndDeductionRules (actionsTrace as) := by
  apply isTraceWith run
  intro i j v hi hj
  rw [Option.map_eq_some_iff] at hi hj
  obtain ⟨a, ha, ea⟩ := hi
  obtain ⟨b, hb, eb⟩ := hj
  have label : ∀ a ∈ as, a.ground = freshInst v → ∃ n, a.generated = some n := by
    intro c hc he
    have := List.all_eq_true.mp checked.1 c hc
    simpa [shape_of_fresh he, Option.isSome_iff_exists] using this
  obtain ⟨n, hn⟩ := label a (List.mem_of_getElem? ha) ea
  obtain ⟨m, hm⟩ := label b (List.mem_of_getElem? hb) eb
  obtain rfl := inj ((value_of_generated ea hn).trans (value_of_generated eb hm).symm)
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp ha
  obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.mp hb
  have pw := List.pairwise_iff_getElem.mp checked.2
  rcases Nat.lt_trichotomy i j with hij | hij | hij
  · have := pw i j hi hj hij
    simp [hn, hm] at this
  · exact hij
  · have := pw j i hj hi hij
    simp [hn, hm] at this

theorem isTrace_distinctFresh {as : List (Application T)} (run : executable [] as = true)
    (checked : freshCheck as)
    (inj : ∀ {i j : Nat}, Msg.cls T.sig.equations (.fresh i : Message) =
      Msg.cls T.sig.equations (.fresh j : Message) → i = j) :
    IsTrace T.sig T.protocolAndDeductionRules (actionsTrace as) := by
  exact isTraceWith_distinctFresh run checked inj

end Tamarin.Semantics.GroundExecution
