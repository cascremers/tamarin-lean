import TamarinShared.ProtocolProofs.GroundRows
import TamarinShared.ProtocolProofs.GroundReduction

namespace Tamarin.Semantics.GroundExecution

variable {T : Theory}

/-- Compare the rows of an observed label to one proposed time and argument
list, modulo certified representatives of the source equations. -/
def singleRow (rep : Representatives T.sig.equations) (as : List (Application T)) (name : String)
    (time : Nat) (args : List Message) : Bool :=
  ((rows as name).map fun (t,xs) => (t,xs.map rep.repr)) == [(time,args.map rep.repr)]

theorem singleRow_of_occurs {rep : Representatives T.sig.equations} {as : List (Application T)}
    {name : String} {time : Nat} {args : List Message}
    (checked : singleRow rep as name time args = true) {q : Rat} {xs : List (MsgE FV PV T.sig.equations)}
    (seen : (actionsTrace as).actionOccursAt ⟨name, false, xs⟩ q) :
    q = (time : Rat) ∧ xs = args.map (Msg.cls _) := by
  obtain ⟨⟨t,raw⟩, hr, hq, ha⟩ := row_of_occurs seen
  have listed : (t, raw.map rep.repr) ∈ [(time, args.map rep.repr)] := by
    rw [← show _ = [(time,args.map rep.repr)] from eq_of_beq checked]
    exact List.mem_map_of_mem (f := fun (t,x) => (t,x.map rep.repr)) hr
  obtain ⟨rfl, mapped⟩ := Prod.ext_iff.mp (List.mem_singleton.mp listed)
  exact ⟨hq, ha.symm.trans (rep.classes_eq mapped)⟩

def hasAction (rep : Representatives T.sig.equations) (as : List (Application T)) (i : Nat)
    (name : String) (args : List Message) : Bool :=
  as[i]?.any fun a => a.actions.any fun p =>
    p.name == name && !p.persistent && p.args.map rep.repr == args.map rep.repr

theorem hasAction_sound {rep : Representatives T.sig.equations} {as : List (Application T)}
    {i : Nat} {name : String} {args : List Message} (h : hasAction rep as i name args = true) :
    (actionsTrace as).actionOccursAt ⟨name, false, args.map (Msg.cls _)⟩ ((i+1 : Nat) : Rat) := by
  cases hi : as[i]? with
  | none => simp [hasAction, hi] at h
  | some a =>
    simp only [hasAction, hi, Option.any_some, List.any_eq_true, Bool.and_eq_true, beq_iff_eq,
      Bool.not_eq_true'] at h
    obtain ⟨p, hp, ⟨hn, hlin⟩, argsEq⟩ := h
    obtain ⟨raw, hraw, rfl⟩ := List.mem_map.mp hp
    have facts : raw.inst T.sig.equations a.subst = ⟨name,false,args.map (Msg.cls _)⟩ := by
      rw [← quotient_instantiate]
      exact (Fact.mk.injEq ..).mpr ⟨hn, hlin, rep.classes_eq argsEq⟩
    have bound := (List.getElem?_eq_some_iff.mp hi).1
    refine ⟨i+1, rfl, ⟨by omega, ?_⟩, ?_⟩
    · simpa [actionsTrace] using (show i+1 ≤ as.length by omega)
    · rw [← facts]
      simpa only [Trace.at, actionsTrace, Nat.add_sub_cancel, List.getElem?_map, hi, Option.map_some, Option.getD_some] using
        (show raw.inst T.sig.equations a.subst ∈ a.ground.actions from List.mem_map_of_mem hraw)

end Tamarin.Semantics.GroundExecution
