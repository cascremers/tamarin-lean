/-! # Multisets

Multisets are a basic building block in Tamarin's semantics.
-/

namespace Tamarin.Semantics

/-- A multiset over `α`, as the function that counts the occurrences of each element. Two
multisets are equal when their counts are, and the type does not ask that the support is
finite. -/
def Multiset (α : Type) := α → Nat

namespace Multiset

variable {α : Type}

/-- The empty multiset `[ ]`, the initial state of an execution. -/
def empty : Multiset α := fun _ => 0

/-- The multiset of the elements of a list. It counts with classical equality, so that it
needs no decidable equality on `α`: states hold facts whose arguments are messages modulo E. -/
noncomputable def ofList (l : List α) : Multiset α :=
  open Classical in fun a => l.count a

/-- The book’s `S ∖♯ T`. Where `T` has more occurrences than `S`, the count is zero. -/
def diff (S T : Multiset α) : Multiset α := fun a => S a - T a

/-- The book’s `S ∪♯ T`, which adds multiplicities. -/
def union (S T : Multiset α) : Multiset α := fun a => S a + T a

/-- The book’s `S ⊆♯ T`: every element occurs in `T` at least as often as in `S`. This is
inclusion of multisets, and not the subterm relation `Subterm` of `Subterm.lean`. -/
def Sub (S T : Multiset α) : Prop := ∀ a, S a ≤ T a

/-- The book’s `set(S)`: the elements that occur at least once. -/
def toSet (S : Multiset α) (a : α) : Prop := 0 < S a

end Multiset

end Tamarin.Semantics
