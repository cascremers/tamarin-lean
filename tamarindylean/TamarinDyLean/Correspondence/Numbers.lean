/-
  Proof of design document §15.5, for the built-in `natural-numbers`: the values of messages
  with numbers.

  In the semantics a number is a message built from `%1` with `%+`, modulo associativity and
  commutativity. In the DSL's model the number `n` is an atom, `natVal n`: the DyLean literal
  whose bytes are a quote followed by `n` ones (`Semantics/Naturals.lean`). The file defines
  what the proof needs to relate the two.

  * The value of a message (`Term.valN`) is built as `Term.val` builds it, except that in a
    theory with the built-in `%1` has the value `natVal 1` and `a %+ b` the sum of the values
    of `a` and `b` (`natAdd`). The book's messages also contain sums of messages that are no
    numbers, such as `~n %+ 'c'`, which no rule and no formula of a theory can write; they
    all have one value, which is not a number. So `natAdd` is associative and commutative on
    all values, and the value respects the equations of `%+` on all messages.
  * The book's public constants are DyLean's literals. Those that spell a number are the
    model's numbers, and a public variable `$x` of the model does not range over them. So in
    a theory with the built-in the value of the public constant `l` is the literal `encLit l`,
    for a re-encoding `encLit` of the literals that is injective and reaches exactly the
    literals that spell no number. It leaves a literal without a quote as it is, and Tamarin's
    constants contain no quote. The theorem is thereby stated up to a renaming of the public
    constants, as it is up to a renaming of the fresh values.
-/
import TamarinDyLean.Semantics.Naturals
import TamarinDyLean.Equations.Normalise
import TamarinDyLean.Correspondence.Fragment

set_option linter.unusedSectionVars false

namespace TamarinDyLean
open Tamarin Tamarin.Semantics

open DY

/-! ## Literals that spell a number, and the re-encoding of the literals

  The literals that spell a number are `'1`, `'11`, `'111`, … (a quote and one or more ones).
  The re-encoding puts a zero byte in front of each literal that consists of zero bytes
  followed by a number, and leaves every other literal as it is. -/

/-- The bytes spell a number: a quote (byte 39) followed by one or more ones (byte 49). -/
def numL : List UInt8 → Bool
  | b :: c :: r => b == 39 && c == 49 && r.all (· == 49)
  | _ => false

/-- The bytes are zero bytes followed by a number. -/
def famL : List UInt8 → Bool
  | [] => false
  | b :: r => if b = 0 then famL r else numL (b :: r)

/-- The re-encoding, on lists of bytes. -/
def encL (l : List UInt8) : List UInt8 := if famL l then 0 :: l else l

/-- The inverse of the re-encoding. -/
def decL : List UInt8 → List UInt8
  | [] => []
  | b :: r => if b = 0 ∧ famL r then r else b :: r

theorem numL_cons_ne {b : UInt8} (h : b ≠ 39) (r : List UInt8) : numL (b :: r) = false := by
  cases r <;> simp [numL, h]

theorem numL_iff {l : List UInt8} :
    numL l = true ↔ ∃ n, 1 ≤ n ∧ l = 39 :: List.replicate n 49 := by
  constructor
  · intro h
    match l, h with
    | [], h => simp [numL] at h
    | [_], h => simp [numL] at h
    | b :: c :: r, h =>
      simp only [numL, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
      obtain ⟨⟨rfl, rfl⟩, hr⟩ := h
      refine ⟨r.length + 1, by omega, ?_⟩
      rw [List.replicate_succ]
      congr 2
      exact List.eq_replicate_iff.2 ⟨rfl, fun x hx => hr x hx⟩
  · rintro ⟨n, hn, rfl⟩
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    simp [numL, List.replicate_succ]

theorem numL_famL {l : List UInt8} (h : numL l = true) : famL l = true := by
  cases l with
  | nil => simp [numL] at h
  | cons b r =>
    have hb : b ≠ 0 := by
      intro hb; subst hb; rw [numL_cons_ne (by decide)] at h; cases h
    simp [famL, hb, h]

theorem decL_encL (l : List UInt8) : decL (encL l) = l := by
  unfold encL
  split
  · next h => simp [decL, h]
  · next h =>
    cases l with
    | nil => rfl
    | cons b r =>
      simp only [decL]
      split
      · next h' => exact absurd (by simp [famL, h'.1, h'.2]) h
      · rfl

/-- No re-encoded literal spells a number. -/
theorem numL_encL (l : List UInt8) : numL (encL l) = false := by
  unfold encL
  split
  · exact numL_cons_ne (by decide) l
  · next h =>
    cases hn : numL l with
    | false => rfl
    | true => exact absurd (numL_famL hn) h

/-- Every literal that spells no number is a re-encoded literal. -/
theorem encL_decL {q : List UInt8} (h : numL q = false) : encL (decL q) = q := by
  cases q with
  | nil => simp [decL, encL, famL]
  | cons b r =>
    simp only [decL]
    split
    · next hb => obtain ⟨rfl, hr⟩ := hb; simp [encL, hr]
    · next hb =>
      have hf : famL (b :: r) = false := by
        by_cases h0 : b = 0
        · subst h0
          simp only [famL, ↓reduceIte]
          cases hr : famL r with
          | false => rfl
          | true => exact absurd ⟨rfl, hr⟩ hb
        · simp [famL, h0, h]
      simp [encL, hf]

theorem famL_quote : ∀ {l : List UInt8}, famL l = true → (39 : UInt8) ∈ l
  | [], h => by simp [famL] at h
  | b :: r, h => by
    simp only [famL] at h
    split at h
    · exact List.mem_cons_of_mem _ (famL_quote h)
    · obtain ⟨n, -, hn⟩ := numL_iff.1 h
      rw [hn]; exact List.mem_cons_self ..

/-- The re-encoding leaves a literal without a quote as it is. -/
theorem encL_of_noQuote {l : List UInt8} (h : ∀ b ∈ l, b ≠ 39) : encL l = l := by
  unfold encL
  split
  · next hf => exact absurd rfl (h _ (famL_quote hf))
  · rfl

/-- The literal spells a number. -/
def isNumLit (l : ByteArray) : Bool := numL l.data.toList

/-- **The re-encoding of the literals**: injective (`decLit_encLit`), onto the literals that
    spell no number (`isNumLit_encLit`, `encLit_decLit`), and the identity on the literals
    without a quote (`encLit_of_noQuote`). -/
def encLit (l : ByteArray) : ByteArray := ⟨(encL l.data.toList).toArray⟩

/-- The inverse of the re-encoding. -/
def decLit (l : ByteArray) : ByteArray := ⟨(decL l.data.toList).toArray⟩

theorem byteArray_ext {a b : ByteArray} (h : a.data.toList = b.data.toList) : a = b := by
  cases a; cases b
  congr 1
  exact Array.toList_inj.1 h

theorem decLit_encLit (l : ByteArray) : decLit (encLit l) = l :=
  byteArray_ext (by simp [decLit, encLit, decL_encL])

theorem isNumLit_encLit (l : ByteArray) : isNumLit (encLit l) = false := by
  simp [isNumLit, encLit, numL_encL]

theorem encLit_decLit {q : ByteArray} (h : isNumLit q = false) : encLit (decLit q) = q :=
  byteArray_ext (by simp [decLit, encLit, encL_decL (by simpa [isNumLit] using h)])

theorem encLit_inj {a b : ByteArray} (h : encLit a = encLit b) : a = b := by
  rw [← decLit_encLit a, ← decLit_encLit b, h]

/-- The re-encoding leaves a constant without a quote (`noQuote`, `Correspondence/Fragment.lean`) as
    it is. -/
theorem encLit_of_noQuote {s : String} (h : noQuote s = true) : encLit s.toUTF8 = s.toUTF8 := by
  have h' : ∀ b ∈ s.toUTF8.data.toList, b ≠ 39 := by
    simpa only [noQuote, List.all_eq_true, bne_iff_ne, ne_eq] using h
  exact byteArray_ext (encL_of_noQuote h')

theorem natBytes_toList (n : Nat) : (natBytes n).data.toList = 39 :: List.replicate n 49 := by
  simp [natBytes]

/-- The literals that spell a number are the bytes of the numbers. -/
theorem isNumLit_iff {l : ByteArray} : isNumLit l = true ↔ ∃ n, 1 ≤ n ∧ l = natBytes n := by
  simp only [isNumLit, numL_iff]
  constructor
  · rintro ⟨n, hn, h⟩
    exact ⟨n, hn, byteArray_ext (by rw [h, natBytes_toList])⟩
  · rintro ⟨n, hn, rfl⟩
    exact ⟨n, hn, natBytes_toList n⟩

section Values

variable [Bytes.Def] [Bytes.Has AppF]
variable [Bytes.Has Literal.BytesPart.Functor] [Bytes.Has Random.BytesPart.Functor]

omit [Bytes.Has AppF] [Bytes.Has Random.BytesPart.Functor] in
/-- A literal is a number of the model iff it spells one. -/
theorem isNat_literal (l : ByteArray) : isNat (Literal.literalToBytes l : Bytes) = isNumLit l := by
  rw [Bool.eq_iff_iff, isNat_iff, isNumLit_iff]
  constructor
  · rintro ⟨n, hn, h⟩
    refine ⟨n, hn, ?_⟩
    have := congrArg (fun b : Bytes => (Literal.bytesToLiteral b : Option ByteArray)) h
    simpa [natVal, Literal.bytesToLiteral_literalToBytes] using this
  · rintro ⟨n, hn, rfl⟩
    exact ⟨n, hn, rfl⟩

/-! ## Addition on all values -/

/-- The value of a sum whose arguments are not both numbers: the empty literal, which is no
    number. -/
def natJunk : Bytes := Literal.literalToBytes ByteArray.empty

/-- `a %+ b` on all values: the sum of two numbers, and `natJunk` otherwise. On numbers it
    is the model's `natPlus`. -/
def natAdd (a b : Bytes) : Bytes :=
  match natOf? a, natOf? b with
  | some m, some n => natVal (m + n)
  | _, _ => natJunk

omit [Bytes.Has AppF] [Bytes.Has Random.BytesPart.Functor] in
theorem natOf?_natJunk : natOf? (natJunk : Bytes) = none := by
  simp only [natOf?, natJunk, Literal.bytesToLiteral_literalToBytes]
  split
  · next h => simp [ByteArray.size] at h
  · rfl

omit [Bytes.Has AppF] [Bytes.Has Random.BytesPart.Functor] in
theorem natOf?_natAdd (a b : Bytes) : natOf? (natAdd a b) =
    match natOf? a, natOf? b with
    | some m, some n => some (m + n)
    | _, _ => none := by
  unfold natAdd
  split
  · next m n hm hn =>
    have := (eq_natVal_of_natOf? hm).1
    exact natOf?_natVal (by omega)
  · rw [natOf?_natJunk]

omit [Bytes.Has AppF] [Bytes.Has Random.BytesPart.Functor] in
/-- `%+` is commutative on all values ... -/
theorem natAdd_comm (a b : Bytes) : natAdd a b = natAdd b a := by
  unfold natAdd
  cases natOf? a <;> cases natOf? b <;> simp [Nat.add_comm]

omit [Bytes.Has AppF] [Bytes.Has Random.BytesPart.Functor] in
/-- ... and associative. -/
theorem natAdd_assoc (a b c : Bytes) : natAdd a (natAdd b c) = natAdd (natAdd a b) c := by
  have h1 := natOf?_natAdd b c
  have h2 := natOf?_natAdd a b
  rw [natAdd, h1, natAdd, h2]
  cases natOf? a <;> cases natOf? b <;> cases natOf? c <;> simp [Nat.add_assoc]

omit [Bytes.Has AppF] [Bytes.Has Random.BytesPart.Functor] in
theorem natAdd_natVal {m n : Nat} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    natAdd (natVal m) (natVal n) = (natVal (m + n) : Bytes) := by
  simp [natAdd, natOf?_natVal hm, natOf?_natVal hn]

omit [Bytes.Has Random.BytesPart.Functor] in
/-- On numbers, `natAdd` is the model's addition. -/
theorem natAdd_eq_natPlus {a b : Bytes} (ha : isNat a = true) (hb : isNat b = true) :
    natAdd a b = natPlus a b := by
  obtain ⟨m, hm, rfl⟩ := isNat_iff.1 ha
  obtain ⟨n, hn, rfl⟩ := isNat_iff.1 hb
  rw [natAdd_natVal hm hn, natPlus_natVal hm hn]

/-! ## The value of a message -/

/-- The value of the application `f(args)` of a message: as the model's `appN`
    (`Semantics/ModelOfData.lean`), with `natAdd` for `%+`. -/
def appV (sig : Signature) (f : String) (args : List Bytes) : Bytes :=
  match sig.nat, f == BuiltinConstant.natOne.text, f == BuiltinConstant.natPlus.text, args with
  | true, true, _, [] => natOne
  | true, _, true, [a, b] => natAdd a b
  | _, _, _, _ => Tamarin.app sig f args

theorem appV_of_not_nat {sig : Signature} (h : sig.nat = false) (f : String) (args : List Bytes) :
    appV sig f args = Tamarin.app sig f args := by
  simp [appV, h]

theorem appV_of_ne {sig : Signature} {f : String} (h1 : f ≠ "%1") (h2 : f ≠ "%+")
    (args : List Bytes) : appV sig f args = Tamarin.app sig f args := by
  unfold appV
  split <;> simp_all

theorem appV_natOne {sig : Signature} (h : sig.nat = true) : appV sig "%1" [] = natOne := by
  simp [appV, h]

theorem appV_tplus {sig : Signature} (h : sig.nat = true) (a b : Bytes) :
    appV sig "%+" [a, b] = natAdd a b := by
  simp [appV, h]

variable {FN PN : Type} [DecidableEq FN] [DecidableEq PN]

open Tamarin.Semantics.Term in
/-- **The value of a message**, built bottom-up: with the normalising constructor `app` and,
    in a theory with the built-in `natural-numbers`, with the numbers of the model for `%1`
    and `%+` (`appV`). Without the built-in it is `Term.val` (`valN_of_not_nat`). -/
def _root_.Tamarin.Semantics.Term.valN (sig : Signature) (fv : FN → Bytes) (pv : PN → Bytes) : Msg FN PN → Bytes
  | .fresh n => fv n
  | .pub p => pv p
  | .app f args => appV sig f (args.map (fun a => a.valN sig fv pv))

theorem valN_of_not_nat {sig : Signature} (h : sig.nat = false) (fv : FN → Bytes) (pv : PN → Bytes) :
    ∀ m : Msg FN PN, m.valN sig fv pv = m.val sig fv pv := by
  intro m
  induction m using Msg.ind with
  | hpub p => simp [Term.valN, Term.val]
  | hfresh n => simp [Term.valN, Term.val]
  | happ f args ih =>
    simp only [Term.valN, Term.val, appV_of_not_nat h]
    congr 1
    exact List.map_congr_left (fun a ha => ih a ha)

theorem valN_mapAtoms {FN' PN' : Type} (sig : Signature) (f : FN → FN') (g : PN → PN')
    (fv' : FN' → Bytes) (pv' : PN' → Bytes) : ∀ m : Msg FN PN,
    (m.mapAtoms f g).valN sig fv' pv' = m.valN sig (fun n => fv' (f n)) (fun p => pv' (g p)) := by
  intro m
  induction m using Msg.ind with
  | hpub p => simp [Term.mapAtoms, Term.valN]
  | hfresh n => simp [Term.mapAtoms, Term.valN]
  | happ h args ih =>
    simp only [Term.mapAtoms, Term.valN, List.map_map]
    congr 1
    exact List.map_congr_left (fun a ha => ih a ha)

/-- The number `n + 1` as a message: `%1 %+ … %+ %1`. -/
def numS : Nat → Msg FN PN
  | 0 => .app "%1" []
  | n + 1 => .app "%+" [.app "%1" [], numS n]

theorem numS_isNat : ∀ n : Nat, (numS n : Msg FN PN).IsNat
  | 0 => .one
  | n + 1 => .plus .one (numS_isNat n)

theorem mapAtoms_numS {FN' PN' : Type} (f : FN → FN') (g : PN → PN') :
    ∀ n : Nat, (numS n : Msg FN PN).mapAtoms f g = numS n
  | 0 => by simp [numS, Term.mapAtoms]
  | n + 1 => by simp [numS, Term.mapAtoms, mapAtoms_numS f g n]

/-- The value of the message `n + 1` is the number `n + 1` of the model. -/
theorem valN_numS {sig : Signature} (h : sig.nat = true) (fv : FN → Bytes) (pv : PN → Bytes) :
    ∀ n : Nat, (numS n : Msg FN PN).valN sig fv pv = natVal (n + 1)
  | 0 => by simp [numS, Term.valN, appV_natOne h, natOne]
  | n + 1 => by
    simp only [numS, Term.valN, List.map_cons, List.map_nil, appV_natOne h, appV_tplus h]
    have ih := valN_numS h fv pv n
    rw [ih, natOne, natAdd_natVal (by omega) (by omega), Nat.add_comm]

open Tamarin.Semantics.Msg.IsNat in
/-- The value of a number of the semantics is a number of the model. -/
theorem _root_.Tamarin.Semantics.Msg.IsNat.valN {sig : Signature} (h : sig.nat = true) (fv : FN → Bytes) (pv : PN → Bytes)
    {m : Msg FN PN} (hm : m.IsNat) : ∃ k, 1 ≤ k ∧ m.valN sig fv pv = natVal k := by
  induction hm with
  | one => exact ⟨1, by omega, by simp [Term.valN, appV_natOne h, natOne]⟩
  | plus _ _ iha ihb =>
    obtain ⟨ka, hka, ea⟩ := iha
    obtain ⟨kb, hkb, eb⟩ := ihb
    refine ⟨ka + kb, by omega, ?_⟩
    simp only [Term.valN, List.map_cons, List.map_nil, appV_tplus h, ea, eb]
    exact natAdd_natVal hka hkb

end Values

end TamarinDyLean
