import TamarinShared.Equations.Identities
/-
  Ground Tamarin terms as data, their values in `Bytes`, and a printer for values.

  Used to test the normaliser against Maude (`spthy2lean normtest`), and by the theory of
  the normaliser (`TamarinDyLean/Equations/Normalise.lean`).
-/
import Tamarin.Semantics.FormulaSyntax
import Tamarin.Semantics.Substitutions
import Tamarin.Semantics.TermEquality
import TamarinDyLean.Semantics.Term

namespace Tamarin

open Semantics

open DY


section Values

variable [Bytes.Def] [Bytes.Has AppF]
variable [Bytes.Has Literal.BytesPart.Functor] [Bytes.Has Random.BytesPart.Functor]

/-- The value of a ground term, built bottom-up with the normalising constructor `app`. -/
def GTerm.eval (sig : Signature) : GTerm → Bytes
  | .pub s => Tamarin.pub s
  | .fresh n => freshValue n
  | .app f args => Tamarin.app sig f (args.map fun a => GTerm.eval sig a)

/-- Field notation for `GTerm`: `(t : GTerm).eval sig` (the type of `t` is
    `Semantics.Msg Nat String`, which is `Semantics.Term Nat String Empty`, so field notation looks in
    `Semantics.Term`). -/
abbrev Semantics.Term.eval (sig : Signature) (t : Semantics.Msg Nat String) : Bytes := GTerm.eval sig t

/-- A value in Tamarin syntax: `'s'`, `~n3` (the fresh value of trace index 3), `f(…)`.
    Anything else (not produced by `GTerm.eval`) prints as `?`. -/
partial def spthyOf (b : Bytes) : String :=
  match b.view? AppF with
  | some x =>
    if x.args.isEmpty then x.sym
    else
      let parts := x.args.map spthyOf
      -- The elements of a multiset union, a Diffie-Hellman product or an exclusive or
      -- (associative and commutative), and the two arguments of the pairing `em` of bilinear
      -- pairing (commutative), are printed sorted, as text. (A user symbol `em/2` of a theory
      -- without bilinear pairing is printed so too; the replay's printer does the same.)
      let parts := if x.sym = "union" || x.sym = "mult" || x.sym = "xor" ||
          (x.sym = "em" && x.args.length == 2) then
          parts.mergeSort (fun a b => decide (a ≤ b))
        else parts
      x.sym ++ "(" ++ ", ".intercalate parts ++ ")"
  | none =>
    match (Literal.bytesToLiteral b : Option ByteArray) with
    | some l => "'" ++ String.fromUTF8! l ++ "'"
    | none =>
      match b.view? Random.BytesPart.Functor with
      | some r => s!"~n{r.timestamp}"
      | none => "?"

end Values

end Tamarin
