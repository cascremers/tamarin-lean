import Tamarin.Semantics.Terms

/-! # The fresh values and public constants of the DSL

The semantics leaves the two countably infinite sets of fresh values and public constants
open (`Tamarin/Semantics/Terms.lean`). A statement about a theory needs one choice of them: the
DSL states a lemma `L` of a theory `T` as `Holds FV PV T L` (`TheoryCommand.lean`).

We choose them for the DyLean interpretation, which proves that statement equivalent to its own
(`semantics_iff_dsl`, in TamarinDyLean): natural numbers for the fresh values, which correspond one to
one to DyLean's random values, and byte arrays, DyLean's literals, for the public constants. A
quoted constant `'c'` is the UTF-8 encoding of `c`. Strings would not do: some byte arrays are
not UTF-8, and a public variable `$x` must range over the same values as in DyLean.
-/

namespace Tamarin.Semantics

/-- Natural numbers provide a countably infinite supply of distinct fresh values. -/
abbrev FV := Nat

/-- The public constants are byte arrays, DyLean's literals. -/
abbrev PV := ByteArray

/-- A quoted constant `'c'` denotes the UTF-8 encoding of `c`. -/
instance : PubConst PV := ⟨String.toUTF8⟩

end Tamarin.Semantics
