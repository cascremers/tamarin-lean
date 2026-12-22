import TamarinDyLean.ProtocolProofs.GroundExclusion
import TamarinDyLean.ProtocolProofs.GroundSingle

namespace Tamarin.Semantics.GroundExecution

def pick {α : Type _} (indices : List Nat) (args : List α) := indices.filterMap (fun i => args[i]?)

theorem pick_map {α : Type _} {β : Type _} (indices : List Nat) (f : α → β) (args : List α) :
    pick indices (args.map f) = (pick indices args).map f := by
  simp [pick,List.map_filterMap,List.getElem?_map,Function.comp_def]

/-- When two rows can agree on the key, check their selected result fields
and optionally their timepoints. Each comparison is interpreted modulo E. -/
def dependency {T : Theory} (rep : Representatives T.sig.equations) (steps : List (Application T))
    (name : String) (key result : List Nat) (sameTime : Bool) : Bool :=
  let rs := rows steps name
  rs.all fun a => rs.all fun b =>
    separatedArgs T.sig (pick key a.2) (pick key b.2) ||
      ((!sameTime || a.1 == b.1) && (pick result a.2).map rep.repr == (pick result b.2).map rep.repr)

open DY
variable [Bytes.Def] [Bytes.Has AppF]
  [Bytes.Has Literal.BytesPart.Functor] [Bytes.Has Random.BytesPart.Functor]

theorem dependency_sound {T : Theory} (sigOK : TamarinDyLean.SigOK T.sig) (hn : T.sig.nat = false)
    (rep : Representatives T.sig.equations) (steps : List (Application T)) (name : String)
    (key result : List Nat) (sameTime : Bool) (check : dependency rep steps name key result sameTime = true)
    {i j : Rat} {a b : List (MsgE FV PV T.sig.equations)}
    (first : (actionsTrace steps).actionOccursAt ⟨name,false,a⟩ i)
    (second : (actionsTrace steps).actionOccursAt ⟨name,false,b⟩ j) (same : pick key a = pick key b) :
    (sameTime = true → i = j) ∧ pick result a = pick result b := by
  obtain ⟨x,hx,rfl,rfl⟩ := row_of_occurs first
  obtain ⟨y,hy,rfl,rfl⟩ := row_of_occurs second
  have pairCheck := List.all_eq_true.mp (List.all_eq_true.mp check x hx) y hy
  rw [pick_map,pick_map] at same ⊢
  rcases Bool.or_eq_true_iff.mp pairCheck with apart | agree
  · exact False.elim (separatedArgs_sound sigOK hn _ _ apart same)
  · obtain ⟨whenEq,argsEq⟩ := Bool.and_eq_true_iff.mp agree
    refine ⟨?_,rep.classes_eq (eq_of_beq argsEq)⟩
    rintro rfl
    exact congrArg Nat.cast (beq_iff_eq.mp (by simpa using whenEq))

end Tamarin.Semantics.GroundExecution
