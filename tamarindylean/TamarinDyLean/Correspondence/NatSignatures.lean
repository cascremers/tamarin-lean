/-
  Proof of design document §15.5, for the built-in `natural-numbers`: the messages of a
  signature with numbers have the properties that the simulations need (`SigOK`).

  `Signatures.lean` proves the properties for a signature without numbers, from the theorem
  that the normaliser decides the equational theory. A signature with numbers is reduced to
  the same signature without the built-in (`Signature.noNat`), where a number is a public
  constant, as the DSL represents it by a literal:

  * `numOut` replaces each number of a message by the public constant that spells it, and
    each public constant `l` by `encLit l`, which spells no number (`Numbers.lean`). A message
    built from the signature becomes one built from the signature without numbers, with the
    same value (`numOut_built`, `vl_numOut`).
  * `numIn` replaces the public constants back: the one that spells `n` by `%1 %+ … %+ %1`.
    It maps messages built from the signature without numbers to messages built from the
    signature, with the same value (`numIn_spec`), preserves equality modulo `E`
    (`eqE_numIn`), and `numIn (numOut m)` equals `m` modulo `E`: a number equals the sum of
    its `%1`s by associativity (`numIn_numOut`).

  So values decide `E` with numbers because they do without, and likewise for the other
  properties. That values respect `E` is proven for all messages, also those with sums of
  messages that are no numbers: the value (`Term.valN`) is built bottom-up, `natAdd` is
  associative and commutative on all values, and no other equation mentions `%1` or `%+`,
  so its instances are instances over messages without them (`exists_val`, `valN_inst`).
-/
import TamarinDyLean.Correspondence.Signatures

set_option linter.unusedSectionVars false

namespace TamarinDyLean
open Tamarin Tamarin.Semantics

open DY

/-- The signature without the built-in `natural-numbers`. -/
def _root_.Tamarin.Semantics.Signature.noNat (sig : Signature) : Signature := { sig with nat := false }

section Translation

variable [Bytes.Def] [Bytes.Has AppF]
variable [Bytes.Has Literal.BytesPart.Functor] [Bytes.Has Random.BytesPart.Functor]
variable {sig : Signature}

/-! ## The signature without numbers -/

theorem app_noNat (f : String) (args : List Bytes) :
    Tamarin.app sig.noNat f args = Tamarin.app sig f args := rfl

theorem val_noNat {FN PN : Type} [DecidableEq FN] [DecidableEq PN] (fv' : FN → Bytes) (pv' : PN → Bytes) :
    ∀ m : Msg FN PN, m.val sig.noNat fv' pv' = m.val sig fv' pv' := by
  intro m
  induction m using Msg.ind with
  | hpub p => simp [Term.val]
  | hfresh n => simp [Term.val]
  | happ f args ih =>
    simp only [Term.val, app_noNat]
    congr 1
    exact List.map_congr_left ih

theorem mval_noNat (m : M) : mval sig.noNat m = m.val sig fv pv := by
  rw [mval_of_not_nat rfl, val_noNat]

theorem vl_noNat (ν : FV → FV) (m : M) : vl sig.noNat ν m = m.val sig (fun n => fv (ν n)) pv := by
  rw [vl_eq_val rfl, val_noNat]

theorem vl_nat (ν : FV → FV) (m : M) : vl sig ν m = m.valN sig (fun n => fv (ν n)) (pvOf sig) := by
  simp only [vl, mval, ren, valN_mapAtoms, id]

theorem isNormal_noNat {b : Bytes} (h : IsNormal sig b) : IsNormal sig.noNat b := by
  induction h with
  | pub b hb => exact .pub b hb
  | fresh b hb => exact .fresh b hb
  | app f args hf _ ih => exact .app f args hf ih

/-! The fragment's conditions on the equations do not depend on the built-in. -/

theorem declaredB_noNat : ∀ p : EquationTerm, EquationTerm.declaredB sig.noNat p = EquationTerm.declaredB sig p := by
  intro p
  induction p using EquationTerm.ind with
  | hvar n => simp [EquationTerm.declaredB]
  | happ f ps ih =>
    have hl : EquationTerm.declaredListB sig.noNat ps = EquationTerm.declaredListB sig ps := by
      rw [Bool.eq_iff_iff, EquationTerm.declaredListB_iff, EquationTerm.declaredListB_iff]
      exact ⟨fun h p hp => (ih p hp) ▸ h p hp, fun h p hp => (ih p hp).symm ▸ h p hp⟩
    simp only [EquationTerm.declaredB, hl]; rfl

theorem irreducibleB_noNat : ∀ p : EquationTerm, EquationTerm.irreducibleB sig.noNat p = EquationTerm.irreducibleB sig p := by
  intro p
  induction p using EquationTerm.ind with
  | hvar n => simp [EquationTerm.irreducibleB]
  | happ f ps ih =>
    have hl : EquationTerm.irreducibleListB sig.noNat ps = EquationTerm.irreducibleListB sig ps := by
      rw [Bool.eq_iff_iff, EquationTerm.irreducibleListB_iff, EquationTerm.irreducibleListB_iff]
      exact ⟨fun h p hp => (ih p hp) ▸ h p hp, fun h p hp => (ih p hp).symm ▸ h p hp⟩
    simp only [EquationTerm.irreducibleB, hl]; rfl

theorem irreducibleListB_noNat (ps : List EquationTerm) :
    EquationTerm.irreducibleListB sig.noNat ps = EquationTerm.irreducibleListB sig ps := by
  rw [Bool.eq_iff_iff, EquationTerm.irreducibleListB_iff, EquationTerm.irreducibleListB_iff]
  simp only [irreducibleB_noNat]

theorem rhsDeclared_noNat : rhsDeclared sig.noNat = rhsDeclared sig := by
  unfold rhsDeclared
  simp only [declaredB_noNat]
  rfl

theorem destrInFragment_noNat : destrInFragment sig.noNat = destrInFragment sig := by
  unfold destrInFragment
  simp only [declaredB_noNat, irreducibleListB_noNat]
  rfl

theorem mem_equations_of_noNat {e : Equation} (h : e ∈ sig.noNat.equations) : e ∈ sig.equations := by
  simp only [Signature.equations, Signature.noNat, Signature.stated, List.mem_append] at h ⊢
  grind

theorem mem_equations_nat (hnat : sig.nat = true) {e : Equation} (h : e ∈ sig.equations) :
    e ∈ natEqs ∨ e ∈ sig.noNat.equations := by
  simp only [Signature.equations, Signature.noNat, Signature.stated, List.mem_append, hnat] at h ⊢
  grind

theorem natEqs_sub (hnat : sig.nat = true) {e : Equation} (h : e ∈ natEqs) : e ∈ sig.equations := by
  simp [Signature.equations, hnat, h]

theorem natEqs_eq : natEqs =
    [⟨.app "%+" [.var 0, .app "%+" [.var 1, .var 2]],
      .app "%+" [.app "%+" [.var 0, .var 1], .var 2]⟩,
     ⟨.app "%+" [.var 0, .var 1], .app "%+" [.var 1, .var 0]⟩] := rfl

/-! ## Numbers as public constants -/

open Tamarin.Semantics.Term in
/-- The number of `%1`s of a message: the number that a number is. -/
def _root_.Tamarin.Semantics.Term.ones : M → Nat
  | .app f args => if f = "%1" then 1 else (args.map (fun a => a.ones)).sum
  | _ => 0

open Tamarin.Semantics.Msg.IsNat in
theorem _root_.Tamarin.Semantics.Msg.IsNat.ones_pos {m : M} (h : m.IsNat) : 1 ≤ m.ones := by
  induction h with
  | one => simp [Term.ones]
  | plus _ _ iha _ => simp [Term.ones]; omega

open Tamarin.Semantics.Msg.IsNat in
/-- The value of a number of the semantics is the number of its `%1`s. -/
theorem _root_.Tamarin.Semantics.Msg.IsNat.valN_ones (hnat : sig.nat = true) (fv' : FV → Bytes) (pv' : PV → Bytes) {m : M}
    (h : m.IsNat) : m.valN sig fv' pv' = natVal m.ones := by
  induction h with
  | one => simp [Term.valN, appV_natOne hnat, natOne, Term.ones]
  | plus ha hb iha ihb =>
    simp only [Term.valN, List.map_cons, List.map_nil, appV_tplus hnat, iha, ihb]
    rw [natAdd_natVal ha.ones_pos hb.ones_pos]
    simp [Term.ones]

/-- A message with a declared function symbol at its root is no number. -/
theorem not_isNat_app (hnat : sig.nat = true) (hn : NatSyms sig) {f : String} {args : List M}
    (hf : sig.hasSym f args.length = true) : ¬ Msg.IsNat (.app f args : M) := by
  intro h
  cases h with
  | one => rw [(hn hnat _).1] at hf; cases hf
  | plus _ _ => rw [(hn hnat _).2] at hf; cases hf

open Classical in
/-- **Numbers as public constants**: the message with each number `n` replaced by the public
    constant that spells it (`natBytes n`), and each public constant `l` by `encLit l`. -/
noncomputable def numOut : M → M
  | .fresh n => .fresh n
  | .pub p => .pub (encLit p)
  | .app f args =>
    if Msg.IsNat (.app f args : M) then .pub (natBytes (Term.app f args : M).ones)
    else .app f (args.map (fun a => numOut a))

theorem numOut_of_isNat {t : M} (ht : t.IsNat) : numOut t = .pub (natBytes t.ones) := by
  cases ht with
  | one => rw [numOut, if_pos .one]
  | plus ha hb => rw [numOut, if_pos (.plus ha hb)]

theorem numOut_app (hnat : sig.nat = true) (hn : NatSyms sig) {f : String} {args : List M}
    (hf : sig.hasSym f args.length = true) :
    numOut (.app f args) = .app f (args.map numOut) := by
  rw [numOut, if_neg (not_isNat_app hnat hn hf)]

/-- A message built from the signature becomes one built from the signature without numbers. -/
theorem numOut_built (hnat : sig.nat = true) (hn : NatSyms sig) {m : M} (h : m.Built sig) :
    (numOut m).Built sig.noNat := by
  induction h with
  | fresh n => simp only [numOut]; exact .fresh _
  | pub p => simp only [numOut]; exact .pub _
  | app f args hf _ ih =>
    rw [numOut_app hnat hn hf]
    refine .app f _ (by rw [List.length_map]; exact hf) ?_
    intro a ha
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha
    exact ih b hb
  | nat t _ ht => rw [numOut_of_isNat ht]; exact .pub _

/-- ... with the same value. -/
theorem valN_numOut (hnat : sig.nat = true) (hn : NatSyms sig) (fv' : FV → Bytes) {m : M}
    (h : m.Built sig) : m.valN sig fv' (pvOf sig) = (numOut m).val sig fv' pv := by
  induction h with
  | fresh n => simp [numOut, Term.valN, Term.val]
  | pub p => simp [numOut, Term.valN, Term.val, pvOf_of_nat hnat]
  | app f args hf _ ih =>
    rw [numOut_app hnat hn hf]
    simp only [Term.valN, Term.val, List.map_map]
    rw [hn.appV hf]
    congr 1
    exact List.map_congr_left fun a ha => ih a ha
  | nat t _ ht =>
    rw [numOut_of_isNat ht, ht.valN_ones hnat]
    simp [Term.val, natVal, pv]

theorem vl_numOut (hnat : sig.nat = true) (hn : NatSyms sig) {ν : FV → FV} {m : M} (h : m.Built sig) :
    vl sig ν m = vl sig.noNat ν (numOut m) := by
  rw [vl_nat, vl_noNat, valN_numOut hnat hn _ h]

theorem mval_numOut (hnat : sig.nat = true) (hn : NatSyms sig) {m : M} (h : m.Built sig) :
    mval sig m = mval sig.noNat (numOut m) := by
  rw [mval_noNat, ← valN_numOut hnat hn _ h]

/-! ## Public constants as numbers -/

/-- **Public constants as numbers**: the message with the public constant that spells the
    number `n` replaced by `%1 %+ … %+ %1`, and every other public constant `q` by `decLit q`. -/
def numIn : M → M
  | .fresh n => .fresh n
  | .pub p => if isNumLit p then numS (p.size - 2) else .pub (decLit p)
  | .app f args => .app f (args.map (fun a => numIn a))

theorem numIn_num {q : PV} (hq : isNumLit q = true) : numIn (.pub q) = numS (q.size - 2) := by
  simp [numIn, hq]

theorem numIn_pub {q : PV} (hq : isNumLit q = false) : numIn (.pub q) = .pub (decLit q) := by
  simp [numIn, hq]

theorem numIn_app (f : String) (args : List M) : numIn (.app f args) = .app f (args.map numIn) := by
  simp only [numIn]

/-- A message built from the signature without numbers becomes one built from the signature,
    with the same value. -/
theorem numIn_spec (hnat : sig.nat = true) (hn : NatSyms sig) (fv' : FV → Bytes) {x : M}
    (h : x.Built sig.noNat) :
    (numIn x).Built sig ∧ (numIn x).valN sig fv' (pvOf sig) = x.val sig fv' pv := by
  induction h with
  | fresh n => simp only [numIn]; exact ⟨.fresh _, by simp [Term.valN, Term.val]⟩
  | pub q =>
    cases hq : isNumLit q with
    | true =>
      obtain ⟨n, hn1, rfl⟩ := isNumLit_iff.1 hq
      rw [numIn_num hq, natBytes_size]
      refine ⟨.nat _ hnat (numS_isNat _), ?_⟩
      rw [valN_numS hnat, show n + 1 - 2 + 1 = n by omega]
      simp [Term.val, natVal, pv]
    | false =>
      rw [numIn_pub hq]
      exact ⟨.pub _, by simp [Term.valN, Term.val, pvOf_of_nat hnat, encLit_decLit hq]⟩
  | app f args hf _ ih =>
    have hf' : sig.hasSym f args.length = true := hf
    rw [numIn_app]
    refine ⟨.app f _ (by rw [List.length_map]; exact hf') (fun a ha => by
      obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha; exact (ih b hb).1), ?_⟩
    simp only [Term.valN, Term.val, List.map_map]
    rw [hn.appV hf']
    congr 1
    exact List.map_congr_left fun a ha => (ih a ha).2
  | nat t h _ => exact absurd h (by simp [Signature.noNat])

theorem vl_numIn (hnat : sig.nat = true) (hn : NatSyms sig) {ν : FV → FV} {x : M} (h : x.Built sig.noNat) :
    vl sig ν (numIn x) = vl sig.noNat ν x := by
  rw [vl_nat, vl_noNat]; exact (numIn_spec hnat hn _ h).2

theorem numIn_msg (θ : Nat → M) : ∀ p : EquationTerm, numIn (p.inst θ) = p.inst (fun n => numIn (θ n)) := by
  intro p
  induction p using EquationTerm.ind with
  | hvar n => simp [EquationTerm.inst_var]
  | happ f ps ih =>
    simp only [EquationTerm.inst_app, numIn_app, List.map_map]
    congr 1
    exact List.map_congr_left fun p hp => by simpa using ih p hp

/-- `numIn` preserves equality modulo `E`: it substitutes messages for public constants. -/
theorem eqE_numIn {E : List Equation} {a b : M} (h : Semantics.EqE E a b) : Semantics.EqE E (numIn a) (numIn b) := by
  induction h with
  | refl => exact .refl _
  | symm _ ih => exact .symm ih
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2
  | cong f pre post _ ih =>
    simp only [numIn_app, List.map_append, List.map_cons]
    exact .cong f _ _ ih
  | inst he θ => rw [numIn_msg, numIn_msg]; exact .inst he _

theorem eqE_mono {E E' : List Equation} (hE : ∀ e ∈ E, e ∈ E') {a b : M} (h : Semantics.EqE E a b) :
    Semantics.EqE E' a b := by
  induction h with
  | refl => exact .refl _
  | symm _ ih => exact .symm ih
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2
  | cong f pre post _ ih => exact .cong f pre post ih
  | inst he θ => exact .inst (hE _ he) θ

/-! ### A number equals the sum of its `%1`s -/

theorem tplus_assoc {E : List Equation} (hE : ∀ e ∈ natEqs, e ∈ E) (a b c : M) :
    Semantics.EqE E (.app "%+" [a, .app "%+" [b, c]]) (.app "%+" [.app "%+" [a, b], c]) := by
  simpa [EquationTerm.inst_var, EquationTerm.inst_app] using
    Semantics.EqE.inst (E := E) (e := ⟨.app "%+" [.var 0, .app "%+" [.var 1, .var 2]],
      .app "%+" [.app "%+" [.var 0, .var 1], .var 2]⟩) (hE _ (by simp [natEqs_eq]))
      (fun n => if n = 0 then a else if n = 1 then b else c)

/-- `(i + 1) %+ (j + 1)` equals `i + j + 2`, by associativity. -/
theorem numS_add {E : List Equation} (hE : ∀ e ∈ natEqs, e ∈ E) : ∀ i j : Nat,
    Semantics.EqE E (.app "%+" [numS i, numS j] : M) (numS (i + j + 1))
  | 0, j => by rw [Nat.zero_add]; exact .refl _
  | i + 1, j => by
    have h1 : Semantics.EqE E (.app "%+" [numS (i + 1), numS j] : M)
        (.app "%+" [.app "%1" [], .app "%+" [numS i, numS j]]) :=
      (tplus_assoc hE _ _ _).symm
    have h2 : Semantics.EqE E (.app "%+" [.app "%1" [], .app "%+" [numS i, numS j]] : M)
        (.app "%+" [.app "%1" [], numS (i + j + 1)]) :=
      .cong "%+" [.app "%1" []] [] (numS_add hE i j)
    rw [show i + 1 + j + 1 = (i + j + 1) + 1 by omega]
    exact h1.trans h2

theorem isNat_eqE {E : List Equation} (hE : ∀ e ∈ natEqs, e ∈ E) {t : M} (ht : t.IsNat) :
    Semantics.EqE E t (numS (t.ones - 1)) := by
  induction ht with
  | one =>
    have e : (Term.app "%1" [] : M).ones - 1 = 0 := by simp [Term.ones]
    rw [e]; exact .refl _
  | @plus a b ha hb iha ihb =>
    have h1 : Semantics.EqE E (.app "%+" [a, b] : M) (.app "%+" [numS (a.ones - 1), b]) :=
      .cong "%+" [] [b] iha
    have h2 : Semantics.EqE E (.app "%+" [numS (a.ones - 1), b] : M)
        (.app "%+" [numS (a.ones - 1), numS (b.ones - 1)]) :=
      .cong "%+" [numS (a.ones - 1)] [] ihb
    have e : (Term.app "%+" [a, b] : M).ones - 1 = (a.ones - 1) + (b.ones - 1) + 1 := by
      have := ha.ones_pos
      have := hb.ones_pos
      simp [Term.ones]; omega
    rw [e]
    exact (h1.trans h2).trans (numS_add hE _ _)

/-- **`numIn (numOut m)` equals `m`** modulo equations that have those of `%+`, for a
    message built from the signature. -/
theorem numIn_numOut_of {E : List Equation} (hE : ∀ e ∈ natEqs, e ∈ E) (hnat : sig.nat = true)
    (hn : NatSyms sig) {m : M} (h : m.Built sig) : Semantics.EqE E (numIn (numOut m)) m := by
  induction h with
  | fresh n => simp only [numOut, numIn]; exact .refl _
  | pub p =>
    have e : numOut (Term.pub p : M) = .pub (encLit p) := by simp only [numOut]
    rw [e, numIn_pub (isNumLit_encLit p), decLit_encLit]; exact .refl _
  | app f args hf _ ih =>
    rw [numOut_app hnat hn hf, numIn_app]
    refine Quotient.exact (cls_app_congr (E := E) f [] _ args ?_)
    rw [List.map_map, List.map_map]
    exact List.map_congr_left fun a ha => Quotient.sound (ih a ha)
  | nat t _ ht =>
    rw [numOut_of_isNat ht, numIn_num (isNumLit_iff.2 ⟨_, ht.ones_pos, rfl⟩), natBytes_size,
      show t.ones + 1 - 2 = t.ones - 1 by omega]
    exact (isNat_eqE hE ht).symm

/-- **`numIn (numOut m)` equals `m` modulo `E`**, for a message built from the signature. -/
theorem numIn_numOut (hnat : sig.nat = true) (hn : NatSyms sig) {m : M} (h : m.Built sig) :
    Semantics.EqE sig.equations (numIn (numOut m)) m :=
  numIn_numOut_of (fun _ he => natEqs_sub hnat he) hnat hn h

/-- Equality modulo the equations without `%+`, moved to the signature with numbers. -/
theorem eqE_numIn_nat {x y : M} (h : Semantics.EqE sig.noNat.equations x y) :
    Semantics.EqE sig.equations (numIn x) (numIn y) :=
  eqE_numIn (eqE_mono (fun _ he => mem_equations_of_noNat he) h)

theorem map_cls_numIn : ∀ (as bs : List M),
    as.map (Msg.cls sig.noNat.equations) = bs.map (Msg.cls sig.noNat.equations) →
    (as.map numIn).map (Msg.cls sig.equations) = (bs.map numIn).map (Msg.cls sig.equations)
  | [], [], _ => rfl
  | a :: as, b :: bs, h => by
    simp only [List.map_cons, List.cons.injEq] at h ⊢
    exact ⟨Quotient.sound (eqE_numIn_nat (Quotient.exact h.1)), map_cls_numIn as bs h.2⟩
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

/-! ## Values respect `E` on all messages -/

omit [Bytes.Has AppF] [Bytes.Has Random.BytesPart.Functor] in
theorem natAdd_lit (a b : Bytes) : ∃ l : PV, natAdd a b = pv l := by
  unfold natAdd
  split
  · exact ⟨_, rfl⟩
  · exact ⟨ByteArray.empty, rfl⟩

/-- Every value of a message is the value of a message without `%1` and `%+`. -/
theorem exists_val (hnat : sig.nat = true) (fv' : FV → Bytes) :
    ∀ m : M, ∃ m' : M, m.valN sig fv' (pvOf sig) = m'.val sig fv' pv := by
  intro m
  induction m using Msg.ind with
  | hpub p => exact ⟨.pub (encLit p), by simp [Term.valN, Term.val, pvOf_of_nat hnat]⟩
  | hfresh n => exact ⟨.fresh n, by simp [Term.valN, Term.val]⟩
  | happ f args ih =>
    obtain ⟨ms, hms, -⟩ := exists_mval_of_isNormal.exists_list (fun m' : M => m'.val sig fv' pv)
      (fun _ => True) (args.map (fun a => a.valN sig fv' (pvOf sig))) (by
        intro x hx
        obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
        obtain ⟨m', hm'⟩ := ih a ha
        exact ⟨m', hm'.symm, trivial⟩)
    simp only [Term.valN]
    rw [← hms]
    unfold appV
    split
    · exact ⟨.pub (natBytes 1), by simp [Term.val, natOne, natVal, pv]⟩
    · rename_i a b _ _ _
      obtain ⟨l, hl⟩ := natAdd_lit a b
      exact ⟨.pub l, by simp [Term.val, hl]⟩
    · exact ⟨.app f ms, by simp [Term.val]⟩

/-- The value of an instance of a side of an equation that does not mention `%1` or `%+`. -/
theorem valN_inst (fv' : FV → Bytes) {θ θ' : Nat → M}
    (hθ : ∀ n, (θ n).valN sig fv' (pvOf sig) = (θ' n).val sig fv' pv) :
    ∀ p : EquationTerm, EquationTerm.avoidsB "%1" p = true → EquationTerm.avoidsB "%+" p = true →
      (p.inst θ).valN sig fv' (pvOf sig) = (p.inst θ').val sig fv' pv := by
  intro p
  induction p using EquationTerm.ind with
  | hvar n => intro _ _; simpa [EquationTerm.inst_var, EquationTerm.inst_app] using hθ n
  | happ g ps ih =>
    intro h1 h2
    simp only [EquationTerm.avoidsB, Bool.and_eq_true, bne_iff_ne, ne_eq] at h1 h2
    rw [EquationTerm.inst_app, EquationTerm.inst_app]
    simp only [Term.valN, Term.val, List.map_map]
    rw [appV_of_ne h1.1 h2.1]
    congr 1
    exact List.map_congr_left fun p hp =>
      ih p hp (EquationTerm.avoidsListB_spec h1.2 p hp) (EquationTerm.avoidsListB_spec h2.2 p hp)

/-- **Values respect `E`**, with numbers: on all messages. -/
theorem respects_nat (hnat : sig.nat = true) (heqs : ∀ e ∈ sig.noNat.equations, noNumEq e = true)
    (hs₀ : SigOK sig.noNat) {ν : FV → FV} (hν : Inj ν) {a b : M} (h : Semantics.EqE sig.equations a b) :
    vl sig ν a = vl sig ν b := by
  rw [vl_nat, vl_nat]
  induction h with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | cong f pre post _ ih => simp only [Term.valN, List.map_append, List.map_cons, ih]
  | @inst e he θ =>
    rcases mem_equations_nat hnat he with he | he
    · -- associativity and commutativity of `%+`
      simp only [natEqs_eq, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · simp only [EquationTerm.inst_var, EquationTerm.inst_app, List.map_cons, List.map_nil, Term.valN, appV_tplus hnat]
        exact natAdd_assoc _ _ _
      · simp only [EquationTerm.inst_var, EquationTerm.inst_app, List.map_cons, List.map_nil, Term.valN, appV_tplus hnat]
        exact natAdd_comm _ _
    · -- an equation without `%1` and `%+`: an instance over messages without them
      have hav := heqs e he
      simp only [noNumEq, Bool.and_eq_true] at hav
      let θ' : Nat → M := fun n => (exists_val hnat (fun n => fv (ν n)) (θ n)).choose
      have hθ' : ∀ n, (θ n).valN sig (fun n => fv (ν n)) (pvOf sig) = (θ' n).val sig (fun n => fv (ν n)) pv :=
        fun n => (exists_val hnat (fun n => fv (ν n)) (θ n)).choose_spec
      rw [valN_inst _ hθ' _ hav.1.1.1 hav.1.2,
        valN_inst _ hθ' _ hav.1.1.2 hav.2]
      have := hs₀.respects hν
        (Quotient.sound (Semantics.EqE.inst he θ') :
          (e.lhs.inst θ').cls sig.noNat.equations = (e.rhs.inst θ').cls sig.noNat.equations)
      rw [vl_noNat, vl_noNat] at this
      exact this

theorem numIn_inst (θ : Nat → M) (p : EquationTerm) : numIn (p.inst θ) = p.inst (fun n => numIn (θ n)) := by
  rw [numIn_msg]

/-! ## The properties, with numbers -/

/-- **A signature with numbers has the properties that the simulations need**, if it has
    them without the built-in, `%1` and `%+` are not declared function symbols, and no
    equation but those of `%+` and no rule of the signature mentions them. The agreement of
    the two subterm relations is a hypothesis here; `NatSubterm.lean` proves it
    (`subterm_nat`). -/
theorem SigOK.ofNoNat (hnat : sig.nat = true) (hn : NatSyms sig)
    (hrules : ∀ e ∈ sig.rules, noNumEq e = true)
    (heqs : ∀ e ∈ sig.noNat.equations, noNumEq e = true) (hs₀ : SigOK sig.noNat)
    (hsubterm : subtermInFragment sig = true → ∀ {ν : FV → FV}, Inj ν → ∀ {a b : M},
      a.Built sig → b.Built sig →
      (subtermOf sig (vl sig ν a) (vl sig ν b) ↔ Subterm sig a b)) :
    SigOK sig where
  bytes := hs₀.bytes
  natsyms := hn
  sum := by
    intro f hnf hirr
    by_cases hf : f = "%+"
    · exact .inr fun n h => by rw [hf, (hn hnat n).2] at h; cases h
    · have hnf' : nfSym sig.noNat f = true := by
        unfold nfSym at hnf ⊢
        rw [Bool.or_eq_true] at hnf
        rcases hnf with h | h
        · rw [Bool.or_eq_true]; exact .inl h
        · simp [hf] at h
      rcases hs₀.sum hnf' hirr with hU | hc
      · refine .inl ⟨hU.arity, ?_⟩
        intro ν hν b1 b2 m hb1 hb2 hm h
        rw [vl_numOut hnat hn hm] at h
        obtain ⟨u1, u2, h1, h2, e1, e2⟩ :=
          hU.parts hν (isNormal_noNat hb1) (isNormal_noNat hb2) (numOut_built hnat hn hm) h
        exact ⟨numIn u1, numIn u2, (numIn_spec hnat hn fv h1).1, (numIn_spec hnat hn fv h2).1,
          (vl_numIn hnat hn h1).trans e1, (vl_numIn hnat hn h2).trans e2⟩
      · exact .inr hc
  elem := by
    intro f hf
    have h₀ := hs₀.elem (f := f) hf
    have hsym : sig.hasSym f 2 = true := hasSym_of_isPublic h₀.pub
    refine ⟨h₀.pub, h₀.nodestr, ?_, ?_⟩
    · intro m args x hm hv hx
      rw [mval_numOut hnat hn hm] at hv
      obtain ⟨w, y, hw, hy, hwx, hc⟩ := h₀.elem (numOut_built hnat hn hm) hv hx
      refine ⟨numIn w, numIn y, (numIn_spec hnat hn fv hw).1, (numIn_spec hnat hn fv hy).1, ?_, ?_⟩
      · rw [← hwx, mval_noNat]; exact (numIn_spec hnat hn fv hw).2
      · have h1 := eqE_numIn_nat (Quotient.exact hc)
        rw [numIn_app] at h1
        exact Quotient.sound (h1.trans (numIn_numOut hnat hn hm))
    · intro ν hν a b ha hb K hK1 hK2 h
      rw [vl_numOut hnat hn ha]
      refine h₀.knows hν (numOut_built hnat hn ha) (numOut_built hnat hn hb) K hK1 hK2 ?_
      rw [vl_app hn (by exact hsym)] at h
      simp only [List.map_cons, List.map_nil] at h
      rw [vl_numOut hnat hn ha, vl_numOut hnat hn hb] at h
      rw [vl_app (NatSyms.of_not_nat rfl) (by exact hsym)]
      simp only [List.map_cons, List.map_nil]
      exact h
  respects := by
    intro ν hν a b h
    exact respects_nat hnat heqs hs₀ hν (Quotient.exact h)
  rule_eq := by
    intro e he θ
    exact eqE_mono (fun _ h => mem_equations_of_noNat h) (hs₀.rule_eq he θ)
  decides := by
    intro ν hν a b ha hb h
    rw [vl_numOut hnat hn ha, vl_numOut hnat hn hb] at h
    have h1 := eqE_numIn_nat (Quotient.exact
      (hs₀.decides hν (numOut_built hnat hn ha) (numOut_built hnat hn hb) h))
    exact Quotient.sound (((numIn_numOut hnat hn ha).symm.trans h1).trans (numIn_numOut hnat hn hb))
  inv_app := by
    intro ν hν f hf hnf bs m hm h
    rw [vl_numOut hnat hn hm] at h
    have hnf' : nfSym sig.noNat f = false := by
      unfold nfSym at hnf ⊢
      rw [Bool.or_eq_false_iff] at hnf ⊢
      exact ⟨hnf.1, rfl⟩
    obtain ⟨ms, hms, hbs⟩ := hs₀.inv_app hν hf hnf' bs (numOut_built hnat hn hm) h
    refine ⟨ms.map numIn, ?_, ?_⟩
    · intro a ha
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ha
      exact (numIn_spec hnat hn fv (hms x hx)).1
    · rw [hbs, List.map_map]
      exact List.map_congr_left fun x hx => (vl_numIn hnat hn (hms x hx)).symm
  fresh := by
    intro ν hν m hm h
    rw [vl_numOut hnat hn hm] at h ⊢
    exact hs₀.fresh hν (numOut_built hnat hn hm) h
  destr_match := by
    intro f us hdf hus hred
    have e : us.map (mval sig) = (us.map numOut).map (mval sig.noNat) := by
      rw [List.map_map]
      exact List.map_congr_left fun u hu => mval_numOut hnat hn (hus u hu)
    rw [e] at hred
    obtain ⟨r, hr, ps, hl, θ₀, hθ₀, hcls⟩ := hs₀.destr_match (us := us.map numOut) hdf
      (fun u hu => by obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hu; exact numOut_built hnat hn (hus x hx)) hred
    refine ⟨r, hr, ps, hl, fun n => numIn (θ₀ n), fun n => (numIn_spec hnat hn fv (hθ₀ n)).1, ?_⟩
    have hcls' : (ps.map (fun p => p.inst θ₀)).map (Msg.cls sig.noNat.equations) =
        (us.map numOut).map (Msg.cls sig.noNat.equations) := by
      rw [List.map_map]; exact hcls
    have h1 := map_cls_numIn (sig := sig) _ _ hcls'
    have e1 : ps.map (fun p => (p.inst (fun n => numIn (θ₀ n))).cls sig.equations) =
        ((ps.map (fun p => p.inst θ₀)).map numIn).map (Msg.cls sig.equations) := by
      rw [List.map_map, List.map_map]
      exact List.map_congr_left fun p _ => by simp [numIn_inst]
    have e2 : ((us.map numOut).map numIn).map (Msg.cls sig.equations) =
        us.map (fun u => u.cls sig.equations) := by
      rw [List.map_map, List.map_map]
      exact List.map_congr_left fun u hu => Quotient.sound (numIn_numOut hnat hn (hus u hu))
    rw [e1, h1, e2]
  destr_reduces := by
    intro ν hν e he f ps hl hdf θ
    have hav := hrules e he
    simp only [noNumEq, Bool.and_eq_true, hl, EquationTerm.avoidsB] at hav
    let θ' : Nat → M := fun n => (exists_val hnat (fun n => fv (ν n)) (θ n)).choose
    have hθ' : ∀ n, (θ n).valN sig (fun n => fv (ν n)) (pvOf sig) = (θ' n).val sig (fun n => fv (ν n)) pv :=
      fun n => (exists_val hnat (fun n => fv (ν n)) (θ n)).choose_spec
    have e1 : ps.map (fun p => vl sig ν (p.inst θ)) = ps.map (fun p => vl sig.noNat ν (p.inst θ')) :=
      List.map_congr_left fun p hp => by
        rw [vl_nat, vl_noNat]
        exact valN_inst _ hθ' p (EquationTerm.avoidsListB_spec hav.1.1.1.2 p hp) (EquationTerm.avoidsListB_spec hav.1.2.2 p hp)
    rw [e1]
    exact hs₀.destr_reduces hν he hl hdf θ'
  subterm := hsubterm

/-- The equations of the built-ins do not mention `%1` or `%+`. -/
theorem builtinEqs_noNum : (multisetEqs ++ (acEqs "xor" ++ xorRewriteRules) ++
    dhBasis ++ ([emCommutativity] ++ bpRewriteRules)).all noNumEq = true := by
  decide

/-- With numbers in the fragment, no rule of the signature mentions `%1` or `%+`: neither an
    equation that the theory states, nor a derived rule. -/
theorem rules_noNum (h : natInFragment sig = true) (hnat : sig.nat = true) :
    ∀ e ∈ sig.rules, noNumEq e = true := by
  simp only [natInFragment, hnat, Bool.not_true, Bool.false_or, Bool.and_eq_true, List.all_eq_true,
    List.mem_append] at h
  exact fun e he => h.2 e (.inl he)

/-- What the fragment says about a signature with numbers, in the form the proof uses. -/
theorem nat_of_fragment (h : natInFragment sig = true) (hnat : sig.nat = true) :
    NatSyms sig ∧ ∀ e ∈ sig.noNat.equations, noNumEq e = true := by
  simp only [natInFragment, hnat, Bool.not_true, Bool.false_or, Bool.and_eq_true, List.all_eq_true,
    bne_iff_ne, ne_eq, List.mem_append] at h
  have hb := builtinEqs_noNum
  simp only [List.all_eq_true, List.mem_append] at hb
  refine ⟨fun _ n => ?_, fun e he => ?_⟩
  · constructor
    · cases hc : sig.hasSym "%1" n with
      | false => rfl
      | true =>
        simp only [Signature.hasSym, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hc
        obtain ⟨s, hs, hname, -⟩ := hc
        exact absurd hname (h.1 s hs).1
    · cases hc : sig.hasSym "%+" n with
      | false => rfl
      | true =>
        simp only [Signature.hasSym, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hc
        obtain ⟨s, hs, hname, -⟩ := hc
        exact absurd hname (h.1 s hs).2
  · rcases mem_equations.mp he with he | ⟨_, he⟩ | ⟨_, he⟩ | ⟨_, he⟩ |
        ⟨_, _, he⟩ | ⟨hn, _⟩ | ⟨s, hs, he⟩
    · exact h.2 e (.inl (Signature.stated_sub he))
    · exact hb e (by simp [he])
    · exact hb e (by simp only [List.mem_append] at he; grind)
    · exact hb e (by simp [he])
    · exact hb e (by simp only [List.mem_append] at he; grind)
    · cases hn
    · exact h.2 e (.inr (List.mem_flatMap.2 ⟨s, hs, he⟩))

end Translation

end TamarinDyLean
