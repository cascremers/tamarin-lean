/-
  The realisation of `NDSpec.dh` uses two results about normal products and powers.
  This module states their interfaces. `NormalProd` and `Cover` prove them, and
  `Realisation` supplies both proofs to the normal-form argument.

  * `GraphDH`: the fragment, `GraphSig` with Diffie-Hellman, stated equations free of its symbols.
  * `prodM`, `mkProd`: Tamarin's normal shape of a product, `P * inv(Q)` (Lankford's rules
    put the inverses together, `inv(x) * inv(y) → inv(x * y)`), canonical modulo AC.
  * `Basic`: a canonical normal message that is no product, no inverse and not `one`.
  * `NormalProdFacts`: the normal forms of products, inverses and powers (module `NormalProd`).
  * `CoverFact`: the 45 `d_exp` rows of Tamarin's table give every normal power of a power
    (module `Cover`).
-/
import TamarinCertCore.NormalForm.Canon
import TamarinCertCore.AC.Fragment
import TamarinCertCore.DH.Spec

set_option autoImplicit false

namespace Tamarin.Cert.DH

open Tamarin.Semantics Tamarin.Cert Tamarin.Cert.NormalForm

variable {FN PN : Type} [PubConst PN] [DecidableEq FN] [DecidableEq PN]

/-- Only dispatch to the pairing rules when the builtin is active. -/
def active (sig : Signature) :=
  Signature.dhSyms ++ if sig.bp then Signature.bpSyms else []

/-- Pairing normalization constructs products and powers, even when the
    original term contains only points. -/
def bpOk (sig : Signature) : Bool :=
  !sig.bp || (soleArity sig "pmult" 2 && soleArity sig "em" 2 &&
    canApply sig "pmult" 2 && canApply sig "em" 2 && canApply sig "exp" 2)

/-- **The fragment with Diffie-Hellman**: without Diffie-Hellman the signature is in `GraphSig`,
    the stated equations use none of its symbols, no declared AC symbol has one of its names,
    the product and the inverse are constructor-only (declared once, with their arity), and
    `exp`, `one` and `DH_neutral` are declared with their arity only, and `one` is declared and
    public. -/
structure GraphDH (sig : Signature) : Prop where
  dh : sig.dh = true
  bpOk : bpOk sig = true
  derived : sig.derived = []
  base : GraphSig { sig with dh := false, bp := false }
  /-- DH uses the subterm destruction rules without constructor-result reductions. -/
  sc : ∀ r ∈ sig.rules, r.subtermConvergent sig.rules = true
  avoid : ∀ r ∈ sig.rules, avoidsSyms (active sig) r.lhs = true ∧ avoidsSyms (active sig) r.rhs = true
  ctor : dhCtorOnly sig = ["mult", "inv"]
  acAvoid : ∀ s ∈ sig.ac, s.name ∉ active sig
  arity : soleArity sig "exp" 2 = true ∧ soleArity sig BuiltinConstant.dhOne 0 = true ∧
    soleArity sig BuiltinConstant.dhNeutral 0 = true
  /-- `one` is declared (a product whose factors cancel is `one`). -/
  one : sig.hasSym BuiltinConstant.dhOne 0 = true
  /-- `one` is public and no destructor: the attacker constructs it (a product whose factors
      cancel). -/
  onePub : canApply sig BuiltinConstant.dhOne 0 = true

/-- The right-nested product of a list (`one` for none). -/
def prodM : List (Msg FN PN) → Msg FN PN
  | [] => .app BuiltinConstant.dhOne []
  | [a] => a
  | a :: r => .app "mult" [a, prodM r]

/-- The product with the factors `P` and the inverses of the factors `Q`, in Tamarin's normal
    shape `P * inv(Q)`, as its canonical representative modulo AC. -/
noncomputable def mkProd (S : ACSyms) (P Q : List (Msg FN PN)) : Msg FN PN :=
  cn S (match P, Q with
    | [], [] => .app BuiltinConstant.dhOne []
    | P, [] => prodM P
    | [], Q => .app "inv" [prodM Q]
    | P, Q => .app "mult" [prodM P, .app "inv" [prodM Q]])

/-- A canonical normal form over the signature (built, normal, canonical modulo AC) that is no
    product, no inverse and not `one`: a factor. -/
def Basic (sig : Signature) (t : Msg FN PN) : Prop :=
  NFm sig t ∧
    ∀ args, t ≠ .app "mult" args ∧ t ≠ .app "inv" args ∧ t ≠ .app BuiltinConstant.dhOne args

/-- Factor lists: basic and without a factor in both. -/
def FactorPair (sig : Signature) (P Q : List (Msg FN PN)) : Prop :=
  (∀ t ∈ P ++ Q, Basic sig t) ∧ ∀ t ∈ P, t ∉ Q

/-- The multiset difference of two lists: `l` with one occurrence removed for each element
    of `r`. -/
def mdiff (l r : List (Msg FN PN)) : List (Msg FN PN) := r.foldl List.erase l

/-- A message whose root is a product, an inverse or `one`. -/
def ProdRoot (m : Msg FN PN) : Prop :=
  ∃ args, m = .app "mult" args ∨ m = .app "inv" args ∨ m = .app BuiltinConstant.dhOne args

/-- **The normal forms of Diffie-Hellman's products, inverses and powers** (module
    `Cert/DH/NormalProd.lean`), for a signature of the fragment:
    1. `P * inv(Q)` is normal for factor lists;
    2. every normal message with a product, inverse or `one` at its root has that shape;
    3. a product's normal form cancels factors against inverses (`mdiff`);
    4. an inverse's normal form swaps the lists;
    5. a power `c ^ d` of canonical normal forms is normal iff `c` is no power and not
       `DH_neutral`, and `d` is not `one`.
    Factors, and messages taken apart, are canonical normal forms over the signature (`NFm`,
    built with the declared arities). -/
structure NormalProdFacts (sig : Signature) (hE : EqFacts FN PN sig) : Prop where
  normal : ∀ P Q : List (Msg FN PN), FactorPair sig P Q → IrrM sig (mkProd (sigSyms sig) P Q)
  shape : ∀ m : Msg FN PN, NFm sig m → ProdRoot m →
    ∃ P Q, FactorPair sig P Q ∧ m = mkProd (sigSyms sig) P Q
  mult : ∀ P1 Q1 P2 Q2 : List (Msg FN PN), FactorPair sig P1 Q1 → FactorPair sig P2 Q2 →
    nfc hE (.app "mult" [mkProd (sigSyms sig) P1 Q1, mkProd (sigSyms sig) P2 Q2]) =
      mkProd (sigSyms sig) (mdiff (P1 ++ P2) (Q1 ++ Q2)) (mdiff (Q1 ++ Q2) (P1 ++ P2))
  inv : ∀ P Q : List (Msg FN PN), FactorPair sig P Q →
    nfc hE (.app "inv" [mkProd (sigSyms sig) P Q]) = mkProd (sigSyms sig) Q P
  exp : ∀ c d : Msg FN PN, NFm sig c → NFm sig d →
    (IrrM sig (.app "exp" [c, d]) ↔
      (∀ args, c ≠ .app "exp" args) ∧ c ≠ .app BuiltinConstant.dhNeutral [] ∧
        d ≠ .app BuiltinConstant.dhOne [])

/-- The node of a `d_exp` rule that takes `KD(c ^ d)` and `KU(e)` and concludes `KD(n)`. -/
def dexpNode (c d e n : Msg FN PN) : GInst FN PN :=
  ⟨.destr "_exp", [⟨"KD", true, [.app "exp" [c, d]]⟩, ⟨"KU", true, [e]⟩], [],
    [⟨"KD", true, [n]⟩]⟩

/-- **The table covers every normal power of a power** (module `Cert/DH/Cover.lean`): for a
    canonical normal power `c ^ d` and a canonical normal exponent `e` other than `one`, an instance of
    one of the 45 `d_exp` rows takes `KD(c ^ d)` and `KU(e)` and concludes the normal form of
    `(c ^ d) ^ e`, which is `c ^ (d * e)` or, if the product is `one`, `c`. Given a valuation
    that respects the sorts (with no fresh names, none does), the witness is one. -/
def CoverFact (sig : Signature) (hE : EqFacts FN PN sig) : Prop :=
  ∀ {θ0 : Semantics.GSubst FN PN}, θ0.RespectsSorts sig → ∀ c d e : Msg FN PN, NFm sig (.app "exp" [c, d]) → NFm sig e → e ≠ .app BuiltinConstant.dhOne [] →
    ∃ r ∈ dhRules sig, ∃ θ : Semantics.GSubst FN PN, θ.RespectsSorts sig ∧
      r.instC (sigSyms sig) θ = dexpNode c d e (nfc hE (.app "exp" [.app "exp" [c, d], e]))

/-- **The check of the fragment `GraphDH`** (`GraphDH.of_check`). The reader does not guarantee the
    fields about Diffie-Hellman's symbols (no AC symbol with their names, their sole arities,
    `one` declared and public), so the generated certificate checks them. -/
def graphDHB (sig : Signature) : Bool :=
  sig.dh && (bpOk sig && sig.derived.isEmpty && graphSigOk { sig with dh := false, bp := false }) && sig.subtermConvergent &&
    sig.rules.all (fun r => avoidsSyms (active sig) r.lhs && avoidsSyms (active sig) r.rhs) &&
    decide (dhCtorOnly sig = ["mult", "inv"]) &&
    sig.ac.all (fun s => !(active sig).contains s.name) &&
    soleArity sig "exp" 2 && soleArity sig BuiltinConstant.dhOne 0 &&
    soleArity sig BuiltinConstant.dhNeutral 0 &&
    sig.hasSym BuiltinConstant.dhOne 0 && canApply sig BuiltinConstant.dhOne 0

/-- `graphDHB` gives `GraphDH`. -/
theorem GraphDH.of_check {sig : Signature} (h : graphDHB sig = true) : GraphDH sig := by
  simp only [graphDHB, List.isEmpty_iff, Signature.subtermConvergent, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
    Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hdh, ⟨hbp, hder⟩, hb⟩, hsc⟩, hav⟩, hctor⟩, hac⟩, he⟩, ho⟩, hn⟩, hos⟩, hop⟩ := h
  exact ⟨hdh, hbp, hder, graphSig_of_ok hb, hsc, hav, hctor,
    fun s hs hm => by have := hac s hs; simp [hm] at this, ⟨he, ho, hn⟩, hos, hop⟩

/-- The DH algebra encoder is subject to the same sort restriction as the AC encoder. -/
def sigDHB (sig : Signature) : Bool := !sig.nat && graphDHB sig

structure SigDH (sig : Signature) : Prop extends GraphDH sig where
  nat : sig.nat = false

theorem SigDH.of_check {sig : Signature} (h : sigDHB sig = true) : SigDH sig := by
  simp only [sigDHB, Bool.and_eq_true, Bool.not_eq_true'] at h
  exact ⟨GraphDH.of_check h.2, h.1⟩

end Tamarin.Cert.DH
