import Tamarin.Semantics.Terms

/-! # Signatures

A theory declares its function symbols and its equations, and names the
built-ins that it uses. The signature holds this data. It describes function
symbols and equations before a representation of messages is chosen.

Printing a signature in Tamarin's syntax and the table of the built-ins'
spellings are tools for the DSL, in `Tamarin/Signature.lean`.
-/

namespace Tamarin.Semantics

/-- A pair of terms generating symmetric message equality. Normalization uses the written order. -/
structure Equation where
  /-- The left-hand side. -/
  lhs : EquationTerm
  /-- The right-hand side. -/
  rhs : EquationTerm
  deriving Inhabited, DecidableEq

/-- A function symbol `f/n`, or `f/n [private]`: the attacker may not apply a private symbol
    (`Signature.isPublic`, and `messageDeductionRules` in
    `Tamarin/Semantics/MessageDeduction.lean`). -/
structure FunSym where
  /-- The name `f`. -/
  name : FunctionSymbolName
  /-- The number `n` of arguments. A message over the signature applies `f` to exactly `n`
      messages (`Msg.Built`, `Tamarin/Semantics/Substitutions.lean`). -/
  arity : Nat
  /-- The symbol is declared `[private]`: protocol rules apply it, and the attacker has no
      rule that does. -/
  priv : Bool := false
  deriving Repr, Inhabited, DecidableEq

/-- A user-defined associative and commutative function symbol (Tamarin's `f/2 [AC]`) -/
structure ACSym where
  /-- The AC symbol `f`. -/
  name : FunctionSymbolName
  /-- The unit `e` of `f`, a constant, if `f` has the equations of an exclusive or. -/
  unit : Option FunctionSymbolName := none
  /-- The element destructor `d` of `f`, if it has one. -/
  elem : Option FunctionSymbolName := none
  deriving Repr, Inhabited, DecidableEq

/-- A theory's signature and equational theory, as data. The semantics reads it in three
    places. The equational theory E is `Signature.equations`
    (`Tamarin/Semantics/TermEquality.lean` and `BuiltinEquationalTheories.lean`): the equations
    of `rules` that are not in `derived`, and the equations of the builtins that the flags
    `multiset`, `xor`, `dh`, `bp` and `nat` and the list `ac` select. The messages over the
    signature are built from the symbols of `funs`, and under `nat` from the numbers
    (`Msg.Built`, `Tamarin/Semantics/Substitutions.lean`). The attacker's rules are
    `messageDeductionRules` (`Tamarin/Semantics/MessageDeduction.lean`), which read `funs`,
    `destructors`, `rules`, `multiset`, `ac` and `nat`. -/
structure Signature where
  funs : List FunSym := []
  rules : List Equation := []
  multiset : Bool := false
  dh : Bool := false
  xor : Bool := false
  nat : Bool := false
  bp : Bool := false
  destructors : List FunctionSymbolName := []
  /-- Tamarin's `equations [convergent]:` -/
  convergent : Bool := false
  /-- Rules derived from equations that are not subterm-convergent -/
  derived : List Equation := []
  /-- User-defined AC symbols (`f/2 [AC]`), with their recognised equations (`ACSym`). -/
  ac : List ACSym := []
  deriving Inhabited

namespace Signature

/-- The signature of a theory with both `s` and `t` (a theory's builtins and its own
    `functions:` and `equations:`): the symbols and destructors of `t` that `s` does not have
    are added, the equations of `t` follow those of `s`. -/
def merge (s t : Signature) : Signature :=
  { funs := s.funs ++ t.funs.filter (fun f => !(s.funs.any (·.name == f.name))),
    rules := s.rules ++ t.rules,
    multiset := s.multiset || t.multiset,
    dh := s.dh || t.dh,
    xor := s.xor || t.xor,
    nat := s.nat || t.nat,
    bp := s.bp || t.bp,
    destructors := s.destructors ++ t.destructors.filter (fun f => !s.destructors.contains f),
    convergent := s.convergent || t.convergent,
    derived := s.derived ++ t.derived,
    ac := s.ac ++ t.ac }

/-- The user-defined AC symbol `f`, if it is one. -/
@[simp] def acSym? (sig : Signature) (f : FunctionSymbolName) : Option ACSym := sig.ac.find? (·.name == f)

/-- `f/n` is a function symbol of the theory. -/
def hasSym (sig : Signature) (f : FunctionSymbolName) (n : Nat) : Bool :=
  sig.funs.any (fun s => s.name == f && s.arity == n)

/-- `f/n` is a function symbol of the theory that is not `[private]`. -/
def isPublic (sig : Signature) (f : FunctionSymbolName) (n : Nat) : Bool :=
  sig.funs.any (fun s => s.name == f && s.arity == n && !s.priv)

-- Shorthands for the equations of the builtins below.
private def v (n : Nat) : EquationTerm := .var n
private def a (f : FunctionSymbolName) (args : List EquationTerm) : EquationTerm := .app f args

/-- Pairing is always present (`<x, y>`, `fst`, `snd`). -/
def pairing : Signature where
  funs := [⟨"pair", 2, false⟩, ⟨"fst", 1, false⟩, ⟨"snd", 1, false⟩]
  rules := [⟨a "fst" [a "pair" [v 0, v 1]], v 0⟩, ⟨a "snd" [a "pair" [v 0, v 1]], v 1⟩]

/-- `hashing`: `h/1`, without equations. -/
def hashing : Signature where
  funs := [⟨"h", 1, false⟩]

/-- `symmetric-encryption`: `sdec(senc(m, k), k) = m`. -/
def symmetricEncryption : Signature where
  funs := [⟨"senc", 2, false⟩, ⟨"sdec", 2, false⟩]
  rules := [⟨a "sdec" [a "senc" [v 0, v 1], v 1], v 0⟩]

/-- `asymmetric-encryption`: `adec(aenc(m, pk(k)), k) = m`. -/
def asymmetricEncryption : Signature where
  funs := [⟨"aenc", 2, false⟩, ⟨"adec", 2, false⟩, ⟨"pk", 1, false⟩]
  rules := [⟨a "adec" [a "aenc" [v 0, a "pk" [v 1]], v 1], v 0⟩]

/-- `signing`: `verify(sign(m, k), m, pk(k)) = true`. -/
def signing : Signature where
  funs := [⟨"sign", 2, false⟩, ⟨"verify", 3, false⟩, ⟨"pk", 1, false⟩, ⟨BuiltinConstant.signTrue, 0, false⟩]
  rules := [⟨a "verify" [a "sign" [v 0, v 1], v 0, a "pk" [v 1]], .const BuiltinConstant.signTrue⟩]

/-- `revealing-signing`: `revealVerify(revealSign(m, k), m, pk(k)) = true` and
    `getMessage(revealSign(m, k)) = m`. -/
def revealingSigning : Signature where
  funs := [⟨"revealSign", 2, false⟩, ⟨"revealVerify", 3, false⟩, ⟨"getMessage", 1, false⟩,
           ⟨"pk", 1, false⟩, ⟨BuiltinConstant.signTrue, 0, false⟩]
  rules := [⟨a "revealVerify" [a "revealSign" [v 0, v 1], v 0, a "pk" [v 1]], .const BuiltinConstant.signTrue⟩,
            ⟨a "getMessage" [a "revealSign" [v 0, v 1]], v 0⟩]

/-- Multisets: the associative and commutative union `a ++ b`. -/
def multisets : Signature where
  funs := [⟨"union", 2, false⟩]
  multiset := true

/-- Diffie-Hellman (Tamarin's builtin `diffie-hellman`). -/
def diffieHellman : Signature where
  funs := [⟨"exp", 2, false⟩, ⟨"mult", 2, false⟩, ⟨"inv", 1, false⟩, ⟨BuiltinConstant.dhOne, 0, false⟩,
           ⟨BuiltinConstant.dhNeutral, 0, false⟩]
  dh := true

/-- The function symbols of Diffie-Hellman. -/
def dhSyms : List FunctionSymbolName := ["exp", "mult", "inv", BuiltinConstant.dhOne, BuiltinConstant.dhNeutral]

/-- Exclusive or (Tamarin's builtin `xor`). -/
def exclusiveOr : Signature where
  funs := [⟨"xor", 2, false⟩, ⟨BuiltinConstant.xorZero, 0, false⟩]
  xor := true

/-- The function symbols of exclusive or. -/
def xorSyms : List FunctionSymbolName := ["xor", BuiltinConstant.xorZero]

/-- Natural numbers (Tamarin's builtin `natural-numbers`): no function symbols in `funs`. The
    numbers are the messages built from `%1` and `%+` (`Msg.IsNat`,
    `Tamarin/Semantics/Terms.lean`), and the flag `nat` makes them messages over the signature
    (`Msg.Built`). -/
def naturalNumbers : Signature where
  nat := true

/-- Bilinear pairing (Tamarin's builtin `bilinear-pairing`): Diffie-Hellman,
      point multiplication `pmult(s, P)` (the scalar `s` times the point `P`)
      and the pairing `em(P, Q)`. -/
def bilinearPairing : Signature where
  funs := diffieHellman.funs ++ [⟨"pmult", 2, false⟩, ⟨"em", 2, false⟩]
  dh := true
  bp := true

/-- The function symbols that bilinear pairing adds to Diffie-Hellman. -/
def bpSyms : List FunctionSymbolName := ["pmult", "em"]

/-! The builtins `dest-…` (Tamarin's `Term/Builtin/Signature.hs`, `Term/Builtin/Rules.hs`):
  the same symbols and equations as their counterparts, with the decryption or verification
  symbol (for `dest-pairing`: `fst` and `snd`) a destructor. -/

/-- `dest-pairing`: `fst` and `snd` are destructors (pairing itself is always present). -/
def destPairing : Signature where
  destructors := ["fst", "snd"]

/-- `dest-symmetric-encryption`: `sdec` is a destructor. -/
def destSymmetricEncryption : Signature :=
  { symmetricEncryption with destructors := ["sdec"] }

/-- `dest-asymmetric-encryption`: `adec` is a destructor. -/
def destAsymmetricEncryption : Signature :=
  { asymmetricEncryption with destructors := ["adec"] }

/-- `dest-signing`: `verify` is a destructor. -/
def destSigning : Signature :=
  { signing with destructors := ["verify"] }

end Signature

end Tamarin.Semantics
