import TamarinDyLean.DyLeanProof
import TamarinDyLean.Cert.ActionOrigin
import TamarinShared.Axioms

open Tamarin.DSL

-- Both actions are logged by the same rule instance, at the same timepoint.
theory PairedEvents begin
rule Record: [ ] --[ Tick(), Tock() ]-> [ ]

lemma paired: "All #i. Tick() @ i ==> Tock() @ i"
end
#end_spthy

#tamarin_dylean PairedEvents.deep as PairedEvents.Model

namespace PairedEvents.Model
#tamarin_model_correspondence
#tamarin_model_lemmas PairedEvents.deep

-- Every Tick on a reachable trace comes from a rule. The origin lemma gives
-- us all the actions of that instance, including the Tock we need.
theorem pairedInModel : Holds PairedEvents.paired.deep := by
  intro tr reachable _ _ i tick
  apply Classical.byContradiction
  intro absent
  apply Tamarin.Cert.OriginCheck.origin (T := theoryData) trace_disjoint reachable tick
  intro r mem σ b env actions _ _ _ _
  have rules : theoryData.rules = [PairedEvents.Record.deep] := rfl
  rw [rules, List.mem_singleton] at mem
  subst r
  apply absent
  exact actions _ (by decide)

end PairedEvents.Model

-- Transfer the model proof back to the original trace semantics.
theorem PairedEvents.pairedProof : PairedEvents.paired :=
  PairedEvents.paired.semantics_iff_dsl.mpr PairedEvents.Model.pairedInModel

#tamarin_check_axioms PairedEvents.pairedProof
