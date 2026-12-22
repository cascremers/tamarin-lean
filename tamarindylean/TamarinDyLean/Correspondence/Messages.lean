import TamarinShared.Sorted
import TamarinShared.Message
/-
  Proof of design document §15.5, item 1: messages.

  The book's messages modulo `E` correspond to DyLean's normal forms:
  * the book's equational theory (the congruence closure of the equations, `Semantics.EqE`) is
    the normaliser's (the equivalence closure of rewriting, `Tamarin.EqE`);
  * `fv` maps semantics fresh names bijectively to DyLean random values (trace index and size).
    `pv` maps public constants to DyLean literals, encoding a quoted constant as UTF-8;
  * the value of a message (`mval`) decides equality modulo `E`, and every normal form
    (`IsNormal`) is the value of a message;
  * in a theory with the built-in `natural-numbers` the value of a number is the model's
    number, and the public constants take the literals that spell no number (`pvOf`;
    `Numbers.lean`).
-/
import TamarinDyLean.Semantics.ModelOfData
import TamarinDyLean.Correspondence.ModelLemmas
import Tamarin.DSL.Values
import TamarinDyLean.Equations.Normalise
import TamarinDyLean.Correspondence.Numbers

set_option linter.unusedSectionVars false

namespace TamarinDyLean
open Tamarin Tamarin.Semantics

open DY


/-! ## DyLean's random values and literals as fresh values and public constants -/

/-- Encode a DyLean generation index and byte size as a semantics fresh name.
    Even names represent size zero. Each low-order one bit adds one byte. -/
def freshName (time : Nat) : Nat → Nat
  | 0 => 2 * time
  | size + 1 => 2 * freshName time size + 1

/-- Recover the index and size of the DyLean random value assigned to a semantics name. -/
def randomOfName (n : Nat) : Nat × Nat :=
  if h : n % 2 = 0 then (n / 2, 0)
  else
    let (time, size) := randomOfName (n / 2)
    (time, size + 1)
termination_by n
decreasing_by omega

@[simp] theorem randomOfName_freshName (t s : Nat) : randomOfName (freshName t s) = (t, s) := by
  induction s with
  | zero => rw [freshName, randomOfName]; simp
  | succ s ih =>
    rw [freshName, randomOfName]
    simp [ih, show (2 * freshName t s + 1) / 2 = freshName t s by omega]

theorem freshName_randomOfName (n : Nat) :
    freshName (randomOfName n).1 (randomOfName n).2 = n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [randomOfName]
    split
    · simp only [freshName]; omega
    · have h := ih (n / 2) (by omega)
      simp only [freshName]
      omega

@[simp] theorem freshName_inj {t s t' s' : Nat} :
    freshName t s = freshName t' s' ↔ t = t' ∧ s = s' := by
  constructor
  · intro h
    simpa using congrArg randomOfName h
  · rintro ⟨rfl, rfl⟩; rfl


section Values

variable [Bytes.Def] [Bytes.Has AppF]
variable [Bytes.Has Literal.BytesPart.Functor] [Bytes.Has Random.BytesPart.Functor]

/-- The DyLean random value representing a fresh value. -/
def fv (n : FV) : Bytes := freshValue (randomOfName n).1 (randomOfName n).2

/-- The DyLean literal representing a public constant. -/
def pv (l : PV) : Bytes := Literal.literalToBytes l

omit [Bytes.Has AppF] [Bytes.Has Literal.BytesPart.Functor] in
theorem fv_inj {a b : FV} (h : fv a = fv b) : a = b := by
  have := congrArg (fun b => b.view? Random.BytesPart.Functor) h
  simp only [fv, freshValue, BytesView.view?_pack, Option.some.injEq,
    Random.BytesPart.Functor.mk.injEq] at this
  have eq : randomOfName a = randomOfName b := Prod.ext this.1 this.2
  simpa only [freshName_randomOfName] using congrArg (fun p : Nat × Nat => freshName p.1 p.2) eq

omit [Bytes.Has AppF] [Bytes.Has Random.BytesPart.Functor] in
theorem pv_inj {a b : PV} (h : pv a = pv b) : a = b := by
  have := congrArg (fun b => (Literal.bytesToLiteral b : Option ByteArray)) h
  simpa [pv, Literal.bytesToLiteral_literalToBytes] using this

theorem _root_.Tamarin.BytesDisjoint.embedding (hd : BytesDisjoint) : AtomEmbedding fv pv where
  fv_app n := hd.app_rnd _ _
  pv_app := hd.app_lit
  fv_inj _ _ h := fv_inj h
  pv_inj _ _ h := pv_inj h
  fv_pv n l h := by
    have := congrArg (fun b => (Literal.bytesToLiteral b : Option ByteArray)) h
    simp [fv, pv, Literal.bytesToLiteral_literalToBytes, hd.lit_rnd] at this

omit [Bytes.Has AppF] [Bytes.Has Random.BytesPart.Functor] in
theorem pv_const (s : String) : pv (PubConst.const s) = Tamarin.pub s := rfl

/-- The value of a public constant in a theory with the signature `sig`. With the built-in
    `natural-numbers` the literals that spell a number are the model's numbers, and the public
    constants take the other literals (`encLit`, `Numbers.lean`). (A case distinction and not an
    `if`, as in `isPubOf`.) -/
def pvOf (sig : Signature) (l : PV) : Bytes :=
  match sig.nat with
  | true => pv (encLit l)
  | false => pv l

/-- The value of a message, with the normalising constructor, and with the model's numbers
    in a theory with the built-in `natural-numbers` (`Term.valN`). -/
abbrev mval (sig : Signature) (m : M) : Bytes := m.valN sig fv (pvOf sig)

omit [Bytes.Has AppF] [Bytes.Has Random.BytesPart.Functor] in
theorem pvOf_of_not_nat {sig : Signature} (h : sig.nat = false) : pvOf sig = pv := by
  funext l; simp [pvOf, h]

omit [Bytes.Has AppF] [Bytes.Has Random.BytesPart.Functor] in
theorem pvOf_of_nat {sig : Signature} (h : sig.nat = true) (l : PV) : pvOf sig l = pv (encLit l) := by
  simp [pvOf, h]

/-- Without the built-in `natural-numbers`, the value of a message is `Term.val`. -/
theorem mval_of_not_nat {sig : Signature} (h : sig.nat = false) (m : M) :
    mval sig m = m.val sig fv pv := by
  rw [mval, pvOf_of_not_nat h, valN_of_not_nat h]

theorem mval_fresh {sig : Signature} (n : FV) : mval sig (.fresh n) = fv n := by simp [mval, Term.valN]

theorem mval_pub {sig : Signature} (l : PV) : mval sig (.pub l) = pvOf sig l := by simp [mval, Term.valN]

omit [Bytes.Has AppF] [Bytes.Has Random.BytesPart.Functor] in
theorem pvOf_inj {sig : Signature} {a b : PV} (h : pvOf sig a = pvOf sig b) : a = b := by
  cases hnat : sig.nat with
  | true => rw [pvOf_of_nat hnat, pvOf_of_nat hnat] at h; exact encLit_inj (pv_inj h)
  | false => rw [pvOf_of_not_nat hnat] at h; exact pv_inj h

omit [Bytes.Has AppF] [Bytes.Has Random.BytesPart.Functor] in
/-- The value of a public constant is a value of a public variable `$x` of the model. -/
theorem isPubOf_pvOf (sig : Signature) (l : PV) : isPubOf sig (pvOf sig l) = true := by
  cases hnat : sig.nat with
  | true =>
    simp [isPubOf, hnat, pvOf_of_nat hnat, isPubName, isPub, pv, Literal.bytesToLiteral_literalToBytes,
      isNat_literal, isNumLit_encLit]
  | false => simp [isPubOf, hnat, pvOf_of_not_nat hnat, isPub, pv, Literal.bytesToLiteral_literalToBytes]

/-- A declared function symbol is applied with the normalising constructor `app`. -/
theorem NatSyms.appV {sig : Signature} (hn : NatSyms sig) {f : String} {n : Nat}
    (hf : sig.hasSym f n = true) (args : List Bytes) : appV sig f args = Tamarin.app sig f args := by
  cases hnat : sig.nat with
  | false => exact appV_of_not_nat hnat f args
  | true =>
    refine appV_of_ne ?_ ?_ args
    · rintro rfl; rw [(hn hnat n).1] at hf; cases hf
    · rintro rfl; rw [(hn hnat n).2] at hf; cases hf

theorem hasSym_of_isPublic {sig : Signature} {f : String} {n : Nat} (h : sig.isPublic f n = true) :
    sig.hasSym f n = true := by
  simp only [Signature.isPublic, Signature.hasSym, List.any_eq_true, Bool.and_eq_true] at h ⊢
  obtain ⟨fs, hfs, h1, -⟩ := h
  exact ⟨fs, hfs, h1⟩

omit [Bytes.Has AppF] [Bytes.Has Random.BytesPart.Functor] in
/-- The value of a public constant is a literal. -/
theorem pvOf_lit (sig : Signature) (l : PV) : ∃ q : ByteArray, pvOf sig l = Literal.literalToBytes q := by
  cases hnat : sig.nat with
  | true => exact ⟨encLit l, pvOf_of_nat hnat l⟩
  | false => exact ⟨l, by rw [pvOf_of_not_nat hnat]; rfl⟩

/-- In a rule or a formula too, a declared function symbol is applied with `app`. -/
theorem NatSyms.appN {sig : Signature} (hn : NatSyms sig) {f : String} {n : Nat}
    (hf : sig.hasSym f n = true) (args : List Bytes) : appN sig f args = Tamarin.app sig f args := by
  cases hnat : sig.nat with
  | false => exact appN_of_not_nat hnat f args
  | true =>
    have h1 : f ≠ "%1" := by rintro rfl; rw [(hn hnat n).1] at hf; cases hf
    have h2 : f ≠ "%+" := by rintro rfl; rw [(hn hnat n).2] at hf; cases hf
    unfold TamarinDyLean.appN
    split <;> simp_all

theorem appN_natOne {sig : Signature} (h : sig.nat = true) : appN sig "%1" [] = natOne := by
  simp [appN, h]

theorem appN_tplus {sig : Signature} (h : sig.nat = true) (a b : Bytes) :
    appN sig "%+" [a, b] = natPlus a b := by
  simp [appN, h]

theorem mval_app {sig : Signature} (hn : NatSyms sig) {f : String} {us : List M}
    (hf : sig.hasSym f us.length = true) :
    mval sig (.app f us) = Tamarin.app sig f (us.map (mval sig)) := by
  simp only [mval, Term.valN]
  exact hn.appV (n := us.length) hf _

/-- The value of the message `n + 1` is the number `n + 1` of the model. -/
theorem mval_numS {sig : Signature} (h : sig.nat = true) (n : Nat) : mval sig (numS n) = natVal (n + 1) :=
  valN_numS h _ _ n

open Tamarin.Semantics.Msg.IsNat in
/-- The value of a number of the semantics is a number of the model. -/
theorem _root_.Tamarin.Semantics.Msg.IsNat.mval {sig : Signature} (h : sig.nat = true) {m : M} (hm : m.IsNat) :
    isNat (mval sig m) = true := by
  obtain ⟨k, hk, e⟩ := hm.valN h fv (pvOf sig)
  rw [TamarinDyLean.mval, e]; exact isNat_natVal hk

/-- **Values decide equality modulo `E`.** -/
theorem mval_eq_iff (hd : BytesDisjoint) {sig : Signature} (hnat : sig.nat = false) (hms : sig.multiset = false)
    (hdh : sig.dh = false) (hxor : sig.xor = false) (hac : sig.ac = []) (hsc : sig.subtermConvergent = true)
    (hc : Confluent FV PV sig.rules) (a b : M) :
    mval sig a = mval sig b ↔ a.cls sig.rules = b.cls sig.rules := by
  rw [mval_of_not_nat hnat, mval_of_not_nat hnat, val_eq_iff_eqE hd.embedding hms hdh hxor hac hsc hc, ← eqE_iff]
  exact ⟨fun h => Quotient.sound h, fun h => Quotient.exact h⟩

omit [Bytes.Has AppF] [Bytes.Has Random.BytesPart.Functor] in
theorem eq_pv_of_isPub {b : Bytes} (h : isPub b = true) : ∃ l, b = pv l := by
  simp only [isPub, Option.isSome_iff_exists] at h
  obtain ⟨l, hl⟩ := h
  have := Literal.literalToBytes_bytesToLiteral b
  rw [hl] at this
  exact ⟨l, this⟩

omit [Bytes.Has AppF] [Bytes.Has Random.BytesPart.Functor] in
/-- A value of a public variable `$x` of the model is the value of a public constant. -/
theorem eq_pvOf_of_isPubOf {sig : Signature} {b : Bytes} (h : isPubOf sig b = true) : ∃ l, b = pvOf sig l := by
  cases hnat : sig.nat with
  | true =>
    simp only [isPubOf, hnat, isPubName, Bool.and_eq_true, Bool.not_eq_true'] at h
    obtain ⟨l, rfl⟩ := eq_pv_of_isPub h.1
    refine ⟨decLit l, ?_⟩
    rw [pvOf_of_nat hnat, encLit_decLit]
    rw [← isNat_literal]; exact h.2
  | false =>
    rw [pvOf_of_not_nat hnat]
    exact eq_pv_of_isPub (by simpa [isPubOf, hnat] using h)

omit [Bytes.Has AppF] [Bytes.Has Literal.BytesPart.Functor] in
theorem eq_fv_of_isFresh {b : Bytes} (h : isFresh b = true) : ∃ n, b = fv n := by
  simp only [isFresh, Option.isSome_iff_exists] at h
  obtain ⟨r, hr⟩ := h
  have := Bytes.pack_view? Random.BytesPart.Functor b
  rw [hr] at this
  refine ⟨freshName r.timestamp r.size, ?_⟩
  rw [← this]
  simp [fv, freshValue]

/-- A number of the model is the value of a number of the semantics. -/
theorem exists_mval_of_isNat {sig : Signature} (hnat : sig.nat = true) {b : Bytes} (h : isNat b = true) :
    ∃ m : M, mval sig m = b ∧ m.IsNat := by
  obtain ⟨n, hn, rfl⟩ := isNat_iff.1 h
  refine ⟨numS (n - 1), ?_, numS_isNat _⟩
  rw [mval_numS hnat, show n - 1 + 1 = n by omega]

/-- **Every normal form is the value of a message**, built from the signature. In a theory
    with the built-in `natural-numbers` each DyLean literal represents either a number of the semantics
    or a public constant. -/
theorem exists_mval_of_isNormal {sig : Signature} (hn : NatSyms sig) {b : Bytes} (h : IsNormal sig b) :
    ∃ m : M, mval sig m = b ∧ m.Built sig := by
  induction h with
  | pub b hb =>
    cases hnat : sig.nat with
    | false =>
      obtain ⟨l, rfl⟩ := eq_pv_of_isPub hb
      exact ⟨.pub l, by rw [mval_pub, pvOf_of_not_nat hnat], .pub _⟩
    | true =>
      cases hb' : isNat b with
      | true =>
        obtain ⟨m, hm, hmn⟩ := exists_mval_of_isNat hnat hb'
        exact ⟨m, hm, .nat _ hnat hmn⟩
      | false =>
        obtain ⟨l, rfl⟩ := eq_pvOf_of_isPubOf (sig := sig) (b := b) (by simp [isPubOf, hnat, isPubName, hb, hb'])
        exact ⟨.pub l, mval_pub l, .pub _⟩
  | fresh b hb =>
    obtain ⟨n, rfl⟩ := eq_fv_of_isFresh hb
    exact ⟨.fresh n, mval_fresh n, .fresh _⟩
  | app f args hf _ ih =>
    obtain ⟨ms, hms, hb⟩ := exists_list (mval sig) (Msg.Built sig) args ih
    rw [← hms, List.length_map] at hf
    exact ⟨.app f ms, by rw [mval_app hn hf, hms], .app f ms hf hb⟩
where
  exists_list {α β : Type} (g : α → β) (P : α → Prop) : ∀ l : List β, (∀ x ∈ l, ∃ a, g a = x ∧ P a) →
      ∃ as : List α, as.map g = l ∧ ∀ a ∈ as, P a
    | [], _ => ⟨[], rfl, by simp⟩
    | x :: l, h => by
      obtain ⟨a, ha, hpa⟩ := h x (by simp)
      obtain ⟨as, has, hpas⟩ := exists_list g P l (fun y hy => h y (by simp [hy]))
      refine ⟨a :: as, by simp [ha, has], ?_⟩
      intro b hb
      rcases List.mem_cons.1 hb with rfl | hb
      · exact hpa
      · exact hpas b hb

end Values

end TamarinDyLean
