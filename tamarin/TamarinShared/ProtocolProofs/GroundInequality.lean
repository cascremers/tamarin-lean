import TamarinShared.ProtocolProofs.GroundEquality

namespace Tamarin.Semantics.GroundExecution

variable {T : Theory}

/-- Each two-argument row reduces to one of the proposed pairs. The caller
proves that the two entries of each pair are distinct modulo the equations. -/
theorem inequality_of_rows (rep : Representatives T.sig.equations) (steps : List (Application T))
    (name : String) (pairs : List (Message × Message))
    (check : (rows steps name).all (fun row =>
      (pairs.map (fun (a,b) => [a,b])).contains (row.2.map rep.repr)) = true)
    (apart : ∀ a b, (a,b) ∈ pairs → Msg.cls T.sig.equations a ≠ Msg.cls T.sig.equations b)
    {x y : Message} {t : Rat}
    (seen : (actionsTrace steps).actionOccursAt ⟨name,false,[Msg.cls _ x,Msg.cls _ y]⟩ t) :
    ¬ EqE T.sig.equations x y := by
  obtain ⟨row,hr,_,fields⟩ := row_of_occurs seen
  have mem := List.contains_iff_mem.mp (List.all_eq_true.mp check row hr)
  obtain ⟨⟨a,b⟩,hp,eq⟩ := List.mem_map.mp mem
  have mapped := congrArg (List.map (Msg.cls T.sig.equations)) eq
  have preserve : (row.2.map rep.repr).map (Msg.cls _) = row.2.map (Msg.cls T.sig.equations) := by
    rw [List.map_map]
    exact List.map_congr_left (fun u _ => rep.sound u)
  rw [preserve, fields] at mapped
  change [Msg.cls _ a,Msg.cls _ b] = [Msg.cls _ x,Msg.cls _ y] at mapped
  simp only [List.cons.injEq,and_true] at mapped
  exact fun eq => apart a b hp (mapped.1.trans ((Msg.cls_eq_iff.mpr eq).trans mapped.2.symm))

end Tamarin.Semantics.GroundExecution
