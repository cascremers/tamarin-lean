import TamarinShared.ProtocolProofs.GroundReduction

namespace Tamarin.Semantics.GroundExecution

namespace GroundAC

mutual
  /-- A structural key for sorting ground factors. Length prefixes also distinguish
  nested argument lists and literal byte sequences. -/
  def sortKey : Message → List Nat
    | .fresh n => [0, n]
    | .pub p => 1 :: p.size :: (p.data.toList.map UInt8.toNat)
    | .var v => nomatch v
    | .app f xs =>
      let name := f.text.toUTF8
      2 :: name.size :: (name.data.toList.map UInt8.toNat ++ xs.length :: sortKeys xs)
  def sortKeys : List Message → List Nat
    | [] => []
    | x :: xs => sortKey x ++ sortKeys xs
end

def ordered (x y : Message) : Bool := compare (sortKey x) (sortKey y) != .gt

private def bin (f : String) (x y : Message) : Message := .app f [x, y]

/-- Insert one factor into a right-associated expression. The depth limit only
affects how much rearrangement is attempted. -/
def insert (f : String) (le : Message → Message → Bool) : Nat → Message → Message → Message
  | 0, x, y => bin f x y
  | k + 1, x, y =>
    match y with
    | .app g [z, w] =>
      if g = f then
        if le x z then bin f x y else bin f z (insert f le k x w)
      else if le x y then bin f x y else bin f y x
    | _ => if le x y then bin f x y else bin f y x

def merge (f : String) (le : Message → Message → Bool) (depth : Nat) :
    Nat → Message → Message → Message
  | 0, x, y => bin f x y
  | k + 1, x, y =>
    match x with
    | .app g [z, w] =>
      if g = f then insert f le depth z (merge f le depth k w y)
      else insert f le depth x y
    | _ => insert f le depth x y

variable {E : List Equation} {f : String}

private def assocEq (f : String) := (acEqs f)[0]'(by simp [acEqs])
private def commEq (f : String) := (acEqs f)[1]'(by simp [acEqs])

private theorem comm (h : commEq f ∈ E) (x y : Message) :
    EqE E (bin f x y) (bin f y x) :=
  EqE.inst h (fun i => if i = 0 then x else y)

private theorem assoc (h : assocEq f ∈ E) (x y z : Message) :
    EqE E (bin f x (bin f y z)) (bin f (bin f x y) z) :=
  EqE.inst h (fun i => if i = 0 then x else if i = 1 then y else z)

private theorem left_congr (z : Message) {x y : Message} (h : EqE E x y) :
    EqE E (bin f z x) (bin f z y) :=
  EqE.cong f [z] [] h

private theorem right_congr (z : Message) {x y : Message} (h : EqE E x y) :
    EqE E (bin f x z) (bin f y z) :=
  EqE.cong f [] [z] h

private theorem insert_sound (ha : assocEq f ∈ E) (hc : commEq f ∈ E)
    (le : Message → Message → Bool) : ∀ k x y, EqE E (insert f le k x y) (bin f x y)
  | 0, x, y => .refl _
  | k + 1, x, y => by
    unfold insert
    split
    · rename_i g z w
      split
      · subst g
        split
        · exact .refl _
        · exact (left_congr z (insert_sound ha hc le k x w)).trans
            ((assoc ha z x w).trans ((right_congr w (comm hc z x)).trans (assoc ha x z w).symm))
      · split
        · exact .refl _
        · exact comm hc _ _
    · split
      · exact .refl _
      · exact comm hc _ _

private theorem merge_sound (ha : assocEq f ∈ E) (hc : commEq f ∈ E)
    (le : Message → Message → Bool) (depth : Nat) :
    ∀ k x y, EqE E (merge f le depth k x y) (bin f x y)
  | 0, _, _ => .refl _
  | k + 1, x, y => by
    unfold merge
    split
    · rename_i g z w
      split
      · subst g
        exact (insert_sound ha hc le depth _ _).trans
          ((left_congr z (merge_sound ha hc le depth k w y)).trans (assoc ha z w y))
      · exact insert_sound ha hc le depth _ _
    · exact insert_sound ha hc le depth _ _

/-- Add rearrangement for a declared AC symbol to an existing root reducer. -/
def extend (base : RootReducer E) (f : String) (ha : assocEq f ∈ E)
    (hc : commEq f ∈ E) (depth : Nat) (le : Message → Message → Bool) : RootReducer E where
  reduce g xs :=
    match xs with
    | [a, b] => if g = f then merge f le depth depth a b else base.reduce g xs
    | _ => base.reduce g xs
  sound := by
    intro g xs
    split
    · split
      · subst g
        exact Msg.cls_eq_iff.mpr (merge_sound ha hc le depth depth _ _)
      · exact base.sound _ _
    · exact base.sound _ _

end GroundAC
end Tamarin.Semantics.GroundExecution
