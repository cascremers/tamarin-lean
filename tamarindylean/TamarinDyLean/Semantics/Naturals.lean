/-
  Natural numbers: Tamarin's builtin `natural-numbers` (design document §14, item 32).

  Tamarin's theory has the constant `%1` (also written `1:nat`), the associative and commutative
  addition `%+`, and the sort `nat` of the variables `%x` (also `x:nat`), below the top sort `msg`. `%+` only takes terms of sort `nat`
  (Tamarin's well-formedness check "Nat Sorts"), and only `%1` and `%+` make them, so a ground
  term of sort `nat` is a sum of `%1`s: modulo associativity and commutativity, the number of
  its `%1`s, a positive integer (the manual, "Cryptographic Messages": "any term of sort `nat`
  is essentially a sum of `%1`"). There is no zero. All numbers are public: the attacker knows
  every number without deriving it (Tamarin never opens a goal `KU(t)` for `t` of sort `nat`,
  `openGoals` in `Theory/Constraint/Solver/Goals.hs`).

  Here the number `n ≥ 1` is an atom, `natVal n`: the DyLean literal whose bytes
  are a quote followed by `n` ones (decision D125). So
  * equal numbers are equal values, and different ones different (`natVal_inj`): this is the
    normal form of sums of `%1` modulo associativity and commutativity;
  * the attacker knows every number, as it knows every public constant (`natVal_attackerKnows`),
    and nothing else becomes known: `%+` is not a function application the attacker could apply
    to other messages, but `natPlus`, addition of numbers (`natPlus_natVal`), which the DSL uses
    for `%+` in rules and formulas, where Tamarin's sort check guarantees numbers as arguments;
  * a message variable ranges over the numbers too (they are literals, so `IsNormal`);
  * no public constant `'c'` of Tamarin is a number, since its quoted text cannot contain a quote.
    A public variable `$x` of a theory with natural numbers ranges over the literals that
    do not encode numbers (`isPubName`), a variable `%x` over the numbers (`isNat`).

  Tamarin's subterm relation orders the numbers: `x << x %+ y` (Cremers, Jacomme and Lukert,
  CSF 2023; `S_nat` in `Theory/Tools/SubtermStore.hs`). `StrictSubtermN` is `StrictSubterm`
  (`Semantics/Term.lean`) with this order; theories with natural numbers use it for `<<`.

  What the file defines, in reading order: `natBytes` and `natVal n` (the number `n`), `natOne`
  (`%1`), `natOf?` and `isNat` (the values of a variable `%x`), `isPubName` (the values of `$x`
  in a theory with numbers), `natPlus` (`%+`), and `StrictSubtermN`, `StrictSubtermNAC` (`<<`).
  The lemmas under "Sanity lemmas" prove what this header says about them.

  Where the evidence is that Tamarin agrees: `spthy2lean normtest` gives Maude each sum of
  `%1`s as a term of `%+` modulo AC and compares its normal form with the number of `%1`s
  that the converter counts (`natPlus` itself is not run there), and the replay (`Replay/`) rebuilds Tamarin's traces of theories with numbers. The
  replay's Boolean check of `<<` with numbers (`strictSubtermNB`) is in `Replay/Checks.lean`.
-/
import TamarinDyLean.Semantics.Term

namespace Tamarin

open Semantics

open DY

/-! ## Encoding numbers as literals -/

/-- The bytes of the number `n`: a quote (`'`, byte 39) followed by `n` ones (`1`, byte 49).
    Tamarin's public constants never contain a quote. -/
def natBytes (n : Nat) : ByteArray := ⟨#[39] ++ Array.replicate n 49⟩

section Values

variable [Bytes.Def] [Bytes.Has AppF]
variable [Bytes.Has Literal.BytesPart.Functor] [Bytes.Has Random.BytesPart.Functor]

/-- The natural number `n` (for `n ≥ 1`): encoded as a DyLean literal. -/
def natVal (n : Nat) : Bytes := Literal.literalToBytes (natBytes n)

/-- Tamarin's `%1`. -/
def natOne : Bytes := natVal 1

/-- The number that `b` is, if it is one. -/
def natOf? (b : Bytes) : Option Nat :=
  match (Literal.bytesToLiteral b : Option ByteArray) with
  | some l => if 2 ≤ l.size ∧ l.data = (natBytes (l.size - 1)).data then some (l.size - 1) else none
  | none => none

/-- `b` is a natural number: the values of a variable `%x`. -/
def isNat (b : Bytes) : Bool := (natOf? b).isSome

/-- `b` is a literal that does not encode a number: the values of a variable `$x` in a theory with
    natural numbers. -/
def isPubName (b : Bytes) : Bool := isPub b && !isNat b

/-- Tamarin's `a %+ b` on numbers. Tamarin's sort check ("Nat Sorts") only admits numbers as
    arguments, and so does the DSL; for other arguments the value is an application of
    Tamarin's symbol `%+`, which the DSL's rules and formulas never apply to them. -/
def natPlus (a b : Bytes) : Bytes :=
  match natOf? a, natOf? b with
  | some m, some n => natVal (m + n)
  | _, _ => node BuiltinConstant.natPlus.text [a, b]

end Values

/-! ## The subterm relation with numbers -/

section Subterms

variable [Bytes.Def] [Bytes.Has AppF] [Bytes.Has Literal.BytesPart.Functor]

/-- `x << y` in a theory with natural numbers: `StrictSubterm` (an argument of an application,
    transitively, and a sub-multiset of a multiset union), and a smaller number below a larger
    one (Tamarin's `x << x %+ y`, CR-rule `S_nat`). As in Tamarin, only a number is below a
    number (`S_invalid`). -/
inductive StrictSubtermN : Bytes → Bytes → Prop where
  | arg {x y : Bytes} {f : String} {args : List Bytes} :
      y.view? AppF = some ⟨f, args⟩ → x ∈ args → StrictSubtermN x y
  | union {xs args : List Bytes} {y : Bytes} :
      y.view? AppF = some ⟨"union", args⟩ → 2 ≤ xs.length → xs.length < args.length →
      List.Sublist xs args → StrictSubtermN (node "union" xs) y
  | nat {x y : Bytes} {m n : Nat} : natOf? x = some m → natOf? y = some n → m < n →
      StrictSubtermN x y
  | trans {x y z : Bytes} : StrictSubtermN x y → StrictSubtermN y z → StrictSubtermN x z

/-- `x << y` in a theory with natural numbers and AC symbols `acs`: `StrictSubtermAC acs`
    together with the order on natural numbers. -/
inductive StrictSubtermNAC (acs : List String) : Bytes → Bytes → Prop where
  | arg {x y : Bytes} {f : String} {args : List Bytes} :
      y.view? AppF = some ⟨f, args⟩ → x ∈ args → StrictSubtermNAC acs x y
  | sum {f : String} {xs args : List Bytes} {y : Bytes} : f ∈ acs →
      y.view? AppF = some ⟨f, args⟩ → 2 ≤ xs.length → xs.length < args.length →
      List.Sublist xs args → StrictSubtermNAC acs (node f xs) y
  | nat {x y : Bytes} {m n : Nat} : natOf? x = some m → natOf? y = some n → m < n →
      StrictSubtermNAC acs x y
  | trans {x y z : Bytes} : StrictSubtermNAC acs x y → StrictSubtermNAC acs y z →
      StrictSubtermNAC acs x z

end Subterms

/-! ## Sanity lemmas

  What the header claims about the definitions above, proven: different numbers are different
  values (`natVal_inj`); the numbers are exactly the values `natVal n` with `n ≥ 1` (`isNat_iff`);
  `%+` is addition on them and gives a number (`natPlus_natVal`, `isNat_natPlus`), commutative and associative (`natPlus_comm`,
  `natPlus_assoc`: Tamarin's equations for `%+`); a number is a literal, though not one that `$x` takes,
  and a normal form (`isPub_natVal`, `isPubName_natVal`, `isNormal_natVal`), and the attacker
  knows it (`natVal_attackerKnows`); the
  subterm relations with numbers extend those without (`StrictSubterm.toN`,
  `StrictSubtermN.toNAC`, `StrictSubtermAC.toNAC`), and order the numbers
  (`natVal_strictSubtermN`). No definition uses them. -/

theorem natBytes_size (n : Nat) : (natBytes n).size = n + 1 := by
  simp [natBytes, ByteArray.size, Nat.add_comm]

theorem natBytes_inj {m n : Nat} (h : natBytes m = natBytes n) : m = n := by
  have := congrArg ByteArray.size h
  rw [natBytes_size, natBytes_size] at this
  omega

section Values

variable [Bytes.Def] [Bytes.Has AppF]
variable [Bytes.Has Literal.BytesPart.Functor] [Bytes.Has Random.BytesPart.Functor]

omit [Bytes.Has AppF] [Bytes.Has Random.BytesPart.Functor] in
theorem natOf?_natVal {n : Nat} (h : 1 ≤ n) : natOf? (natVal n) = some n := by
  simp only [natOf?, natVal, Literal.bytesToLiteral_literalToBytes, natBytes_size,
    Nat.add_sub_cancel]
  simp [show 2 ≤ n + 1 by omega]

omit [Bytes.Has AppF] [Bytes.Has Random.BytesPart.Functor] in
theorem natVal_inj {m n : Nat} (h : natVal m = natVal n) : m = n := by
  have := congrArg (fun b : Bytes => (Literal.bytesToLiteral b : Option ByteArray)) h
  simp only [natVal, Literal.bytesToLiteral_literalToBytes, Option.some.injEq] at this
  exact natBytes_inj this

omit [Bytes.Has AppF] [Bytes.Has Random.BytesPart.Functor] in
theorem eq_natVal_of_natOf? {b : Bytes} {n : Nat} (h : natOf? b = some n) :
    1 ≤ n ∧ b = natVal n := by
  have hb := Literal.literalToBytes_bytesToLiteral b
  unfold natOf? at h
  split at h
  · next l hl =>
    rw [hl] at hb
    split at h
    · next hc =>
      cases h
      refine ⟨by omega, ?_⟩
      rw [hb, natVal]
      congr 1
      cases l
      exact congrArg ByteArray.mk hc.2
    · cases h
  · cases h

omit [Bytes.Has AppF] [Bytes.Has Random.BytesPart.Functor] in
/-- **The natural numbers are the values `natVal n`, `n ≥ 1`.** -/
theorem isNat_iff {b : Bytes} : isNat b = true ↔ ∃ n, 1 ≤ n ∧ b = natVal n := by
  constructor
  · intro h
    obtain ⟨n, hn⟩ := Option.isSome_iff_exists.1 h
    exact ⟨n, eq_natVal_of_natOf? hn⟩
  · rintro ⟨n, hn, rfl⟩
    simp [isNat, natOf?_natVal hn]

omit [Bytes.Has AppF] [Bytes.Has Random.BytesPart.Functor] in
theorem isNat_natVal {n : Nat} (h : 1 ≤ n) : isNat (natVal n) = true := isNat_iff.2 ⟨n, h, rfl⟩

omit [Bytes.Has Random.BytesPart.Functor] in
/-- **`%+` is addition**: `m %+ n` is the number `m + n`. -/
theorem natPlus_natVal {m n : Nat} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    natPlus (natVal m) (natVal n) = natVal (m + n) := by
  simp [natPlus, natOf?_natVal hm, natOf?_natVal hn]

omit [Bytes.Has Random.BytesPart.Functor] in
theorem isNat_natPlus {a b : Bytes} (ha : isNat a = true) (hb : isNat b = true) :
    isNat (natPlus a b) = true := by
  obtain ⟨m, hm, rfl⟩ := isNat_iff.1 ha
  obtain ⟨n, hn, rfl⟩ := isNat_iff.1 hb
  rw [natPlus_natVal hm hn]
  exact isNat_natVal (by omega)

omit [Bytes.Has Random.BytesPart.Functor] in
/-- Tamarin's equations for `%+` hold on numbers: it is commutative ... -/
theorem natPlus_comm {a b : Bytes} (ha : isNat a = true) (hb : isNat b = true) :
    natPlus a b = natPlus b a := by
  obtain ⟨m, hm, rfl⟩ := isNat_iff.1 ha
  obtain ⟨n, hn, rfl⟩ := isNat_iff.1 hb
  rw [natPlus_natVal hm hn, natPlus_natVal hn hm, Nat.add_comm]

omit [Bytes.Has Random.BytesPart.Functor] in
/-- ... and associative. -/
theorem natPlus_assoc {a b c : Bytes} (ha : isNat a = true) (hb : isNat b = true)
    (hc : isNat c = true) : natPlus (natPlus a b) c = natPlus a (natPlus b c) := by
  obtain ⟨m, hm, rfl⟩ := isNat_iff.1 ha
  obtain ⟨n, hn, rfl⟩ := isNat_iff.1 hb
  obtain ⟨k, hk, rfl⟩ := isNat_iff.1 hc
  rw [natPlus_natVal hm hn, natPlus_natVal (by omega) hk, natPlus_natVal hn hk,
    natPlus_natVal hm (by omega), Nat.add_assoc]

omit [Bytes.Has AppF] [Bytes.Has Random.BytesPart.Functor] in
/-- A number is represented by a literal ... -/
theorem isPub_natVal (n : Nat) : isPub (natVal n) = true := by
  simp [isPub, natVal, Literal.bytesToLiteral_literalToBytes]

omit [Bytes.Has AppF] [Bytes.Has Random.BytesPart.Functor] in
/-- ... but not one that a variable `$x` of a theory with natural numbers takes. -/
theorem isPubName_natVal {n : Nat} (h : 1 ≤ n) : isPubName (natVal n) = false := by
  simp [isPubName, isNat_natVal h]

/-- A number is a normal form: message variables range over the numbers. -/
theorem isNormal_natVal (sig : Signature) (n : Nat) : IsNormal sig (natVal n) :=
  .pub _ (isPub_natVal n)

end Values

section Attacker

variable [Bytes.Def] [Bytes.Has Literal.BytesPart.Functor]
variable [ExecTrace.Def] [Trace.BaseAttackerKnows.Def]
variable [Bytes.AttackerKnows.Def] [Bytes.AttackerKnows.Has Literal.attackerKnows]

/-- **The attacker knows every number** (Tamarin: `KU(x:nat)` for every number `x`). -/
theorem natVal_attackerKnows (n : Nat) (tr : ExecTrace) : (natVal n : Bytes).AttackerKnows tr :=
  Literal.attackerKnows_literalToBytes _ tr

end Attacker

section Subterms

variable [Bytes.Def] [Bytes.Has AppF] [Bytes.Has Literal.BytesPart.Functor]

/-- `StrictSubtermN` extends `StrictSubterm`. -/
theorem StrictSubterm.toN {x y : Bytes} (h : StrictSubterm x y) : StrictSubtermN x y := by
  induction h with
  | arg hv hx => exact .arg hv hx
  | union hv h2 hl hs => exact .union hv h2 hl hs
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2

/-- `StrictSubtermNAC` extends `StrictSubtermN` whenever `"union" ∈ acs`, and extends `StrictSubtermAC`. -/
theorem StrictSubtermN.toNAC {acs : List String} (hu : "union" ∈ acs) {x y : Bytes} (h : StrictSubtermN x y) :
    StrictSubtermNAC acs x y := by
  induction h with
  | arg hv hx => exact .arg hv hx
  | union hv h2 hl hs => exact .sum hu hv h2 hl hs
  | nat hm hn hlt => exact .nat hm hn hlt
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2

theorem StrictSubtermAC.toNAC {acs : List String} {x y : Bytes} (h : StrictSubtermAC acs x y) :
    StrictSubtermNAC acs x y := by
  induction h with
  | arg hv hx => exact .arg hv hx
  | sum hf hv h2 hl hs => exact .sum hf hv h2 hl hs
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2

theorem strictSubtermNAC_union {x y : Bytes} : StrictSubtermNAC ["union"] x y ↔ StrictSubtermN x y := by
  refine ⟨fun h => ?_, StrictSubtermN.toNAC (by simp)⟩
  induction h with
  | arg hv hx => exact .arg hv hx
  | sum hf hv h2 hl hs =>
    simp only [List.mem_singleton] at hf; subst hf
    exact .union hv h2 hl hs
  | nat hm hn hlt => exact .nat hm hn hlt
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2

/-- A smaller number is below a larger one. -/
theorem natVal_strictSubtermN {m n : Nat} (hm : 1 ≤ m) (h : m < n) :
    StrictSubtermN (natVal m) (natVal n) :=
  .nat (natOf?_natVal hm) (natOf?_natVal (by omega)) h

end Subterms

end Tamarin
