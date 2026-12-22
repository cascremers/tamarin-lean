import Tamarin.Semantics.Signature

/-! # Tools for signatures

The signature of a theory is part of the semantics
(`Tamarin/Semantics/Signature.lean`). This file holds what the DSL needs
besides: the table of the supported built-ins with their spellings, and the
printing of a signature in Tamarin's syntax. The printing functions extend types
of the semantics, so that `sig.spthy` can be written; their names are therefore
in `Tamarin.Semantics`.
-/

namespace Tamarin

open Semantics

namespace Signature

open Semantics.Signature

/-- A supported Tamarin built-in and the signature declaration emitted for it by the DSL. -/
structure Builtin where
  /-- The name of the builtin after `builtins:`, such as `symmetric-encryption`. -/
  spelling : String
  /-- The symbols, equations and flags that the builtin adds to a theory's signature. -/
  signature : Signature
  /-- The name of the Lean constant that holds `signature`, for generated code that refers to
      it. -/
  declaration : Lean.Name

/-- Supported built-ins in the order used to enumerate their symbols and equations. -/
def builtins : List Builtin :=
  [ ⟨"hashing", hashing, ``hashing⟩,
    ⟨"symmetric-encryption", symmetricEncryption, ``symmetricEncryption⟩,
    ⟨"asymmetric-encryption", asymmetricEncryption, ``asymmetricEncryption⟩,
    ⟨"signing", signing, ``signing⟩,
    ⟨"revealing-signing", revealingSigning, ``revealingSigning⟩,
    ⟨"multiset", multisets, ``multisets⟩,
    ⟨"diffie-hellman", diffieHellman, ``diffieHellman⟩,
    ⟨"xor", exclusiveOr, ``exclusiveOr⟩,
    ⟨"natural-numbers", naturalNumbers, ``naturalNumbers⟩,
    ⟨"bilinear-pairing", bilinearPairing, ``bilinearPairing⟩,
    ⟨"dest-pairing", destPairing, ``destPairing⟩,
    ⟨"dest-symmetric-encryption", destSymmetricEncryption, ``destSymmetricEncryption⟩,
    ⟨"dest-asymmetric-encryption", destAsymmetricEncryption, ``destAsymmetricEncryption⟩,
    ⟨"dest-signing", destSigning, ``destSigning⟩ ]

/-- The supported builtin with this spelling, if there is one. -/
def builtinEntry? (spelling : String) : Option Builtin :=
  builtins.find? (·.spelling == spelling)

/-- The signature of the built-in with this spelling. -/
def builtin? (spelling : String) : Option Signature :=
  (builtinEntry? spelling).map (·.signature)

/-- The spellings of the supported built-ins. -/
def builtinNames : List String := builtins.map (·.spelling)

end Signature

end Tamarin

namespace Tamarin.Semantics

/-- The equations of a user-defined AC symbol, as `ACSym` records them, in Tamarin syntax. -/
def ACSym.equations (s : ACSym) : List String :=
  (match s.unit with
   | some e => [s!"{s.name}({s.name}(x0, x1), x0) = x1", s!"{s.name}(x0, x0) = {e}",
                s!"{s.name}(x0, {e}) = x0"]
   | none => []) ++
  (match s.elem with
   | some d => [s!"{d}({s.name}(x0, x1)) = x0"]
   | none => [])

/-! ## Displaying signatures and equations -/

/-- An equation term in Tamarin syntax, with variables `x0`, `x1`, …. -/
partial def EquationTerm.spthy : EquationTerm → String
  | .var n => s!"x{n}"
  | .app f [] => f.text
  | .app f args => f.text ++ "(" ++ ", ".intercalate (args.map EquationTerm.spthy) ++ ")"

namespace Signature

/-- The signature in Tamarin syntax (`builtins:`, `functions:` and `equations:`), printed from
    the data itself; derived rules are not printed. Consumers can compare it with Tamarin's own
    output for the theory. -/
def spthy (sig : Signature) : String :=
  (if sig.multiset then "builtins: multiset\n" else "") ++
  (if sig.dh then "builtins: diffie-hellman\n" else "") ++
  (if sig.xor then "builtins: xor\n" else "") ++
  (if sig.nat then "builtins: natural-numbers\n" else "") ++
  (if sig.bp then "builtins: bilinear-pairing\n" else "") ++
  "functions: " ++ ", ".intercalate ((sig.funs.filter fun f =>
      !(sig.multiset && f.name == ("union" : FunctionSymbolName)) && !(sig.dh && dhSyms.contains f.name) &&
      !(sig.xor && xorSyms.contains f.name) && !(sig.bp && bpSyms.contains f.name)).map fun f =>
      s!"{f.name}/{f.arity}" ++ (match f.priv, sig.destructors.contains f.name, sig.ac.any (·.name == f.name) with
        | true, true, true => "[private,destructor,AC]" | false, true, true => "[destructor,AC]"
        | true, true, _ => "[private,destructor]" | true, false, true => "[private,AC]"
        | true, false, false => "[private]" | false, true, _ => "[destructor]"
        | false, false, true => "[AC]" | false, false, false => "")) ++ "\n" ++
  (if sig.convergent then "equations [convergent]: " else "equations: ") ++
  ", ".intercalate (((sig.rules.filter fun r => !sig.derived.any fun d =>
      d.lhs.spthy == r.lhs.spthy && d.rhs.spthy == r.rhs.spthy).map fun r =>
    r.lhs.spthy ++ " = " ++ r.rhs.spthy) ++ sig.ac.flatMap ACSym.equations)

end Signature

end Tamarin.Semantics
