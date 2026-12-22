import TamarinShared.ProtocolProofs.GroundExecution
import TamarinShared.ProtocolProofs.QuotientApplication

namespace Tamarin.Semantics.GroundExecution

/-- A rewrite at the root of an application, with its justification in the source theory. -/
structure RootReducer (E : List Equation) where
  reduce : String → List Message → Message
  sound : ∀ f xs, Msg.cls E (reduce f xs) = Msg.cls E (.app f xs : Message)

namespace RootReducer
variable {E : List Equation} (r : RootReducer E)

mutual
  def normalize (r : RootReducer E) : Message → Message
    | .fresh k => .fresh k
    | .pub p => .pub p
    | .var v => nomatch v
    | .app f xs => r.reduce f (r.normalizeList xs)
  def normalizeList (r : RootReducer E) : List Message → List Message
    | [] => []
    | x :: xs => r.normalize x :: r.normalizeList xs
end

mutual
  theorem normalize_sound (r : RootReducer E) : ∀ m : Message, Msg.cls E (r.normalize m) = Msg.cls E m
    | .fresh _ | .pub _ => rfl
    | .var v => nomatch v
    | .app f xs => by
      change Msg.cls E (r.reduce f (r.normalizeList xs)) = _
      rw [r.sound, Msg.cls_app, Msg.cls_app f xs, r.normalizeList_sound]
  theorem normalizeList_sound (r : RootReducer E) : ∀ xs : List Message,
      (r.normalizeList xs).map (Msg.cls E) = xs.map (Msg.cls E)
    | [] => rfl
    | x :: xs => by
      simp only [normalizeList, List.map_cons, r.normalize_sound x, r.normalizeList_sound xs]
end

def representatives : Representatives E := ⟨r.normalize, r.normalize_sound⟩

/-- Reduce standard pair projections using the two equations supplied by the source signature. -/
def project : String → List Message → Message
  | "fst", [.app "pair" [x, _]] => x
  | "snd", [.app "pair" [_, y]] => y
  | f, xs => .app f xs

def pairing (fstEq : Signature.pairing.rules[0] ∈ E)
    (sndEq : Signature.pairing.rules[1] ∈ E) : RootReducer E where
  reduce := project
  sound := by
    intro f xs
    unfold project
    split
    · rename_i x y
      apply Msg.cls_eq_iff.mpr
      exact (EqE.inst fstEq (fun i => if i = 0 then x else y)).symm
    · rename_i x y
      apply Msg.cls_eq_iff.mpr
      exact (EqE.inst sndEq (fun i => if i = 0 then x else y)).symm
    · rfl

end RootReducer
end Tamarin.Semantics.GroundExecution

namespace Tamarin.Semantics.GroundExecution.Representatives

theorem classes_eq {E : List Equation} (r : Representatives E) {a b : List Message}
    (same : a.map r.repr = b.map r.repr) : a.map (Msg.cls E) = b.map (Msg.cls E) := by
  have h := congrArg (List.map (Msg.cls E)) same
  simpa only [List.map_map, Function.comp_def, r.sound] using h

end Tamarin.Semantics.GroundExecution.Representatives
