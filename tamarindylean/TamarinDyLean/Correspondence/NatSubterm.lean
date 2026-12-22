/-
  The subterm relation `<<` in a theory with the built-in `natural-numbers`: the DSL's
  relation on values is the relation of the semantics.

  With numbers the DSL's relation orders the numbers, `x << x %+ y` (`StrictSubtermN`,
  `Semantics/Naturals.lean`), and the book's relation `Subterm` is taken modulo the associativity
  and commutativity of `%+` too (`Signature.acEquations`). On numbers both are the less-than
  relation: `%1 %+ %1` equals no message that has `%1 %+ %1 %+ %1` as a subterm, and
  `%1 %+ %1 %+ %1` equals `(%1 %+ %1) %+ %1`. This file proves that the two agree on the
  messages built from the signature (`subterm_nat`), from their agreement for the signature
  without the built-in (`Signature.noNat`, `NatSignatures.lean`), where a number is a public
  constant and has no subterm. The steps are the following.

  1. In the DSL, a value is below a value in a theory with numbers iff it is below it without
     the numbers, or it is a number `m`, and a larger number `n` is the value or is below it
     without the numbers (`subtermOf_nat`). The order of the numbers is used at most once,
     and first: only a number is below a number.
  2. In the semantics, a message that equals a message built from the signature modulo
     associativity and commutativity has `%1` and `%+` in numbers only (`NumOK`), and `numOut`
     maps the two messages to messages that are equal modulo these equations without `%+`
     (`ac_inv`). A subterm of such a message is a subterm after `numOut`, or it is a number
     inside a larger number that is a subterm after `numOut` or the message itself
     (`subSynt_numOut`). In the other direction `numIn` substitutes numbers for public
     constants, so it preserves equality and subterms (`eqE_numIn`, `subSynt_numIn`).
  3. Normal forms correspond: `numOut` maps a normal form with numbers to one without, and
     `numIn` maps one without to one with (`normalForm_numOut`, `normalForm_numIn`). A number
     is in normal form (`normalForm_isNat`): no equation but those of `%+` mentions `%1` or
     `%+`. Without numbers, the normal form of a public constant is the constant
     (`SigFragment.normalForm_pub`, `Signatures.lean`).

  The theorem combines the three: `a << b` holds in the semantics iff the normal form of `a` is a
  subterm of that of `b` without the numbers, or the normal form of `a` is a number below a
  number that is the normal form of `b` or a subterm of it.
-/
import TamarinDyLean.Correspondence.NatSignatures

set_option linter.unusedSectionVars false

namespace TamarinDyLean
open Tamarin Tamarin.Semantics

open DY

/-! ## The DSL's relation with numbers -/

section Model

variable [Bytes.Def] [Bytes.Has AppF]
variable [Bytes.Has Literal.BytesPart.Functor] [Bytes.Has Random.BytesPart.Functor]

/-- A value that has a value below it is an application. -/
theorem _root_.Tamarin.StrictSubtermAC.view {acs : List String} {x y : Bytes} (h : StrictSubtermAC acs x y) :
    ∃ f args, y.view? AppF = some ⟨f, args⟩ := by
  induction h with
  | arg hv _ => exact ⟨_, _, hv⟩
  | sum _ hv _ _ _ => exact ⟨_, _, hv⟩
  | trans _ _ _ ih => exact ih

/-- A value that is the number `n` is `natVal n`, and `n` is at least one. -/
theorem eq_natVal_of_natOf? {b : Bytes} {n : Nat} (h : natOf? b = some n) : 1 ≤ n ∧ b = natVal n := by
  obtain ⟨k, hk, rfl⟩ := isNat_iff.1 (by simp [isNat, h] : isNat b = true)
  rw [natOf?_natVal hk] at h
  cases h
  exact ⟨hk, rfl⟩

/-- **The DSL's relation with numbers, from the relation without**: `x << y` holds with
    numbers iff it holds without, or `x` is a number `m`, and a larger number `n` is `y` or is
    below `y` without the numbers. -/
theorem strictSubtermNAC_iff (hd : BytesDisjoint) {acs : List String} {x y : Bytes} :
    StrictSubtermNAC acs x y ↔ StrictSubtermAC acs x y ∨
      ∃ m n, natOf? x = some m ∧ m < n ∧ (y = natVal n ∨ StrictSubtermAC acs (natVal n) y) := by
  constructor
  · intro h
    induction h with
    | arg hv hx => exact .inl (.arg hv hx)
    | sum hf hv h2 hl hs => exact .inl (.sum hf hv h2 hl hs)
    | nat hm hn hlt => exact .inr ⟨_, _, hm, hlt, .inl (eq_natVal_of_natOf? hn).2⟩
    | trans _ _ ih1 ih2 =>
      rcases ih1 with h1 | ⟨m, n, hm, hlt, h1⟩
      · rcases ih2 with h2 | ⟨m', n', hm', -, -⟩
        · exact .inl (.trans h1 h2)
        · -- nothing is below a number
          obtain ⟨f, args, hv⟩ := h1.view
          rw [(eq_natVal_of_natOf? hm').2, natVal, hd.app_lit] at hv
          cases hv
      · rcases ih2 with h2 | ⟨m', n', hm', hlt', h2⟩
        · rcases h1 with rfl | h1
          · exact .inr ⟨m, n, hm, hlt, .inr h2⟩
          · exact .inr ⟨m, n, hm, hlt, .inr (.trans h1 h2)⟩
        · rcases h1 with rfl | h1
          · rw [natOf?_natVal (by omega)] at hm'
            cases hm'
            exact .inr ⟨m, n', hm, by omega, h2⟩
          · obtain ⟨f, args, hv⟩ := h1.view
            rw [(eq_natVal_of_natOf? hm').2, natVal, hd.app_lit] at hv
            cases hv
  · rintro (h | ⟨m, n, hm, hlt, h⟩)
    · exact h.toNAC
    · have h1 : StrictSubtermNAC acs x (natVal n) := .nat hm (natOf?_natVal (by omega)) hlt
      rcases h with rfl | h
      · exact h1
      · exact .trans h1 h.toNAC

/-- **`<<` on values with numbers, from `<<` without.** -/
theorem subtermOf_nat (hd : BytesDisjoint) {sig : Signature} (hnat : sig.nat = true) (x y : Bytes) :
    subtermOf sig x y ↔ subtermOf sig.noNat x y ∨
      ∃ m n, natOf? x = some m ∧ m < n ∧ (y = natVal n ∨ subtermOf sig.noNat (natVal n) y) := by
  have hno : sig.noNat.nat = false := rfl
  have hnames : subtermACNames sig.noNat = subtermACNames sig := rfl
  by_cases huse : (hasFreeUnionGt2 sig || sig.xor || sig.dh || !sig.ac.isEmpty) = true
  · have e1 : ∀ a b : Bytes, subtermOf sig a b ↔ StrictSubtermNAC (subtermACNames sig) a b := fun a b => by
      unfold subtermOf; simp only [hnat, huse, ↓reduceIte]
    have e2 : ∀ a b : Bytes, subtermOf sig.noNat a b ↔ StrictSubtermAC (subtermACNames sig) a b := fun a b => by
      have huse' : (hasFreeUnionGt2 sig.noNat || sig.noNat.xor || sig.noNat.dh || !sig.noNat.ac.isEmpty) = true := huse
      unfold subtermOf; simp only [hno, huse', hnames, Bool.false_eq_true, ↓reduceIte]
    simp only [e1, e2]
    exact strictSubtermNAC_iff hd
  · have huseF : (hasFreeUnionGt2 sig || sig.xor || sig.dh || !sig.ac.isEmpty) = false := Bool.eq_false_iff.2 huse
    have e1 : ∀ a b : Bytes, subtermOf sig a b ↔ StrictSubtermNAC ["union"] a b := fun a b => by
      unfold subtermOf; simp only [hnat, huseF, Bool.false_eq_true, ↓reduceIte]
      exact strictSubtermNAC_union.symm
    have e2 : ∀ a b : Bytes, subtermOf sig.noNat a b ↔ StrictSubtermAC ["union"] a b := fun a b => by
      have huse' : (hasFreeUnionGt2 sig.noNat || sig.noNat.xor || sig.noNat.dh || !sig.noNat.ac.isEmpty) = false := huseF
      unfold subtermOf; simp only [hno, huse', Bool.false_eq_true, ↓reduceIte]
      exact strictSubtermAC_union.symm
    simp only [e1, e2]
    exact strictSubtermNAC_iff hd

end Model

/-! ## Messages with `%1` and `%+` in numbers only -/

section Numbers

variable [Bytes.Def] [Bytes.Has AppF]
variable [Bytes.Has Literal.BytesPart.Functor] [Bytes.Has Random.BytesPart.Functor]
variable {sig : Signature}

theorem isNat_app_iff {f : String} {l : List M} : Msg.IsNat (.app f l : M) ↔
    (f = "%1" ∧ l = []) ∨ (f = "%+" ∧ ∃ x y, l = [x, y] ∧ x.IsNat ∧ y.IsNat) := by
  constructor
  · intro h
    cases h with
    | one => exact .inl ⟨rfl, rfl⟩
    | plus ha hb => exact .inr ⟨rfl, _, _, rfl, ha, hb⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, x, y, rfl, hx, hy⟩)
    · exact .one
    · exact .plus hx hy

theorem isNat_plus_iff {x y : M} : Msg.IsNat (.app "%+" [x, y] : M) ↔ x.IsNat ∧ y.IsNat := by
  rw [isNat_app_iff]
  constructor
  · rintro (⟨h, -⟩ | ⟨-, a, b, hl, ha, hb⟩)
    · exact absurd h (by decide)
    · simp only [List.cons.injEq, and_true] at hl
      obtain ⟨rfl, rfl⟩ := hl
      exact ⟨ha, hb⟩
  · rintro ⟨hx, hy⟩
    exact .inr ⟨rfl, x, y, rfl, hx, hy⟩

theorem not_isNat_of_ne {f : String} (h1 : f ≠ "%1") (h2 : f ≠ "%+") (l : List M) :
    ¬ Msg.IsNat (.app f l : M) := by
  rw [isNat_app_iff]
  rintro (⟨rfl, -⟩ | ⟨rfl, -⟩)
  · exact h1 rfl
  · exact h2 rfl

theorem ones_numS : ∀ n : Nat, (numS n : M).ones = n + 1
  | 0 => by simp [numS, Term.ones]
  | n + 1 => by simp [numS, Term.ones, ones_numS n]; omega

theorem numOut_app' {f : String} (h1 : f ≠ "%1") (h2 : f ≠ "%+") (args : List M) :
    numOut (.app f args) = .app f (args.map numOut) := by
  simp only [numOut, not_isNat_of_ne h1 h2 args, ↓reduceIte]

/-- The value of a number of the semantics is the number of its `%1`s. -/
theorem vl_isNat (hnat : sig.nat = true) {ν : FV → FV} {t : M} (ht : t.IsNat) :
    vl sig ν t = natVal t.ones := by
  rw [vl_nat]; exact ht.valN_ones hnat _ _

/-- `%1` and `%+` occur in numbers only: every application of `%1` or `%+` in the message is a
    number. A message built from the signature is such a message. -/
inductive NumOK : M → Prop
  | fresh (n : FV) : NumOK (.fresh n)
  | pub (p : PV) : NumOK (.pub p)
  | num {t : M} : t.IsNat → NumOK t
  | app (f : String) (args : List M) : f ≠ "%1" → f ≠ "%+" → (∀ a ∈ args, NumOK a) →
      NumOK (.app f args)

theorem NumOK.of_built (hnat : sig.nat = true) (hn : NatSyms sig) {m : M} (h : m.Built sig) : NumOK m := by
  induction h with
  | fresh n => exact .fresh n
  | pub p => exact .pub p
  | app f args hf _ ih =>
    refine .app f args (fun e => ?_) (fun e => ?_) ih
    · rw [e, (hn hnat _).1] at hf; cases hf
    · rw [e, (hn hnat _).2] at hf; cases hf
  | nat t _ ht => exact .num ht

theorem numOK_app_iff {f : String} (h1 : f ≠ "%1") (h2 : f ≠ "%+") {args : List M} :
    NumOK (.app f args) ↔ ∀ a ∈ args, NumOK a := by
  constructor
  · intro h
    cases h with
    | num hn => exact absurd hn (not_isNat_of_ne h1 h2 args)
    | app _ _ _ _ hall => exact hall
  · exact .app f args h1 h2

theorem numOK_tplus_iff {l : List M} : NumOK (.app "%+" l) ↔ Msg.IsNat (.app "%+" l : M) := by
  constructor
  · intro h
    cases h with
    | num hn => exact hn
    | app _ _ _ h2 _ => exact absurd rfl h2
  · exact .num

/-- `numOut` on an instance of a pattern without `%1` and `%+`. -/
theorem numOut_msg (θ : Nat → M) : ∀ p : EquationTerm, EquationTerm.avoidsB "%1" p = true → EquationTerm.avoidsB "%+" p = true →
    numOut (p.inst θ) = p.inst (fun n => numOut (θ n)) := by
  intro p
  induction p using EquationTerm.ind with
  | hvar n => intro _ _; simp [EquationTerm.inst_var]
  | happ f ps ih =>
    intro h1 h2
    simp only [EquationTerm.avoidsB, Bool.and_eq_true, bne_iff_ne, ne_eq] at h1 h2
    simp only [EquationTerm.inst_app]
    rw [numOut_app' h1.1 h2.1, List.map_map]
    congr 1
    exact List.map_congr_left fun p hp => by
      simpa using ih p hp (EquationTerm.avoidsListB_spec h1.2 p hp) (EquationTerm.avoidsListB_spec h2.2 p hp)

/-- `numOut` after `numIn` gives the message back. -/
theorem numOut_numIn (hnat : sig.nat = true) (hn : NatSyms sig) {x : M} (h : x.Built sig.noNat) :
    numOut (numIn x) = x := by
  induction h with
  | fresh n => simp only [numIn, numOut]
  | pub q =>
    cases hq : isNumLit q with
    | true =>
      obtain ⟨n, hn1, rfl⟩ := isNumLit_iff.1 hq
      rw [numIn_num hq, natBytes_size, numOut_of_isNat (numS_isNat _), ones_numS,
        show n + 1 - 2 + 1 = n by omega]
    | false =>
      rw [numIn_pub hq]
      simp only [numOut]
      rw [encLit_decLit hq]
  | app f args hf _ ih =>
    have hf' : sig.hasSym f args.length = true := hf
    rw [numIn_app, numOut_app hnat hn (by rw [List.length_map]; exact hf'), List.map_map]
    congr 1
    conv => rhs; rw [← List.map_id args]
    exact List.map_congr_left fun a ha => ih a ha
  | nat t h _ => exact absurd h (by simp [Signature.noNat])

end Numbers

/-! ## The equations of associativity and commutativity -/

section AC

variable [Bytes.Def] [Bytes.Has AppF]
variable [Bytes.Has Literal.BytesPart.Functor] [Bytes.Has Random.BytesPart.Functor]
variable {sig : Signature}

theorem acEqs_eq (g : String) : acEqs g =
    [⟨.app g [.var 0, .app g [.var 1, .var 2]], .app g [.app g [.var 0, .var 1], .var 2]⟩,
     ⟨.app g [.var 0, .var 1], .app g [.var 1, .var 0]⟩] := rfl

/-- The two instances of the equations of an associative-commutative symbol. -/
theorem acEqs_cases {g : String} {e : Equation} (he : e ∈ acEqs g) :
    (∀ θ : Nat → M, e.lhs.inst θ = .app g [θ 0, .app g [θ 1, θ 2]] ∧
        e.rhs.inst θ = .app g [.app g [θ 0, θ 1], θ 2]) ∨
      (∀ θ : Nat → M, e.lhs.inst θ = .app g [θ 0, θ 1] ∧ e.rhs.inst θ = .app g [θ 1, θ 0]) := by
  rw [acEqs_eq] at he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact .inl fun θ => ⟨by simp [EquationTerm.inst_var, EquationTerm.inst_app], by simp [EquationTerm.inst_var, EquationTerm.inst_app]⟩
  · exact .inr fun θ => ⟨by simp [EquationTerm.inst_var, EquationTerm.inst_app], by simp [EquationTerm.inst_var, EquationTerm.inst_app]⟩

/-- An equation of a symbol that mentions neither `%1` nor `%+` is not one of these symbols. -/
theorem acEqs_ne {g : String} {e : Equation} (he : e ∈ acEqs g) (h : noNumEq e = true) :
    g ≠ "%1" ∧ g ≠ "%+" := by
  rw [acEqs_eq] at he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  refine ⟨fun hg => ?_, fun hg => ?_⟩ <;> subst hg <;> rcases he with rfl | rfl <;>
    simp [noNumEq, EquationTerm.avoidsB, EquationTerm.avoidsListB] at h

theorem mem_acEquations_of_noNat {e : Equation} (h : e ∈ sig.noNat.acEquations) : e ∈ sig.acEquations := by
  rcases mem_acEquations.1 h with h | h | h | h | ⟨hn, -⟩ | h
  · exact mem_acEquations.2 (.inl h)
  · exact mem_acEquations.2 (.inr (.inl h))
  · exact mem_acEquations.2 (.inr (.inr (.inl h)))
  · exact mem_acEquations.2 (.inr (.inr (.inr (.inl h))))
  · exact absurd hn (by simp [Signature.noNat])
  · exact mem_acEquations.2 (.inr (.inr (.inr (.inr (.inr h)))))

/-- An equation of associativity or commutativity is one of `%+`, an AC equation of the
    signature without numbers, or commutativity of `em`. -/
theorem acEquations_cases {e : Equation} (he : e ∈ sig.acEquations) :
    (sig.nat = true ∧ e ∈ acEqs "%+") ∨
    (e ∈ sig.noNat.acEquations ∧ ∃ g, e ∈ acEqs g) ∨
    (e ∈ sig.noNat.acEquations ∧ e = emCommutativity) := by
  rcases mem_acEquations.1 he with ⟨hm, h⟩ | ⟨hx, h⟩ | ⟨hdh, h⟩ | ⟨hdh, hbp, h⟩ | ⟨hn, h⟩ | ⟨s, hs, h⟩
  · exact .inr (.inl ⟨mem_acEquations.2 (.inl ⟨hm, h⟩), "union", h⟩)
  · exact .inr (.inl ⟨mem_acEquations.2 (.inr (.inl ⟨hx, h⟩)), "xor", h⟩)
  · exact .inr (.inl ⟨mem_acEquations.2 (.inr (.inr (.inl ⟨hdh, h⟩))), "mult", h⟩)
  · exact .inr (.inr ⟨mem_acEquations.2 (.inr (.inr (.inr (.inl ⟨hdh, hbp, h⟩)))), List.mem_singleton.mp h⟩)
  · exact .inl ⟨hn, h⟩
  · exact .inr (.inl ⟨mem_acEquations.2 (.inr (.inr (.inr (.inr (.inr ⟨s, hs, h⟩))))), s.name, h⟩)

/-- Both sides of an instance of an equation of associativity or commutativity are
    applications. -/
theorem acEquations_app :
    ∀ e ∈ sig.acEquations, ∀ θ : Nat → M,
      (∃ f l, e.lhs.inst θ = .app f l) ∧ ∃ f l, e.rhs.inst θ = .app f l := by
  intro e he θ
  rcases acEquations_cases he with ⟨-, h⟩ | ⟨-, g, h⟩ | ⟨-, rfl⟩
  · rcases acEqs_cases h with h' | h' <;> exact ⟨⟨_, _, (h' θ).1⟩, _, _, (h' θ).2⟩
  · rcases acEqs_cases h with h' | h' <;> exact ⟨⟨_, _, (h' θ).1⟩, _, _, (h' θ).2⟩
  · have hem : emCommutativity = ⟨.app "em" [.var 3, .var 4], .app "em" [.var 4, .var 3]⟩ := rfl
    rw [hem]
    exact ⟨⟨"em", [θ 3, θ 4], by simp [EquationTerm.inst_var, EquationTerm.inst_app]⟩,
      ⟨"em", [θ 4, θ 3], by simp [EquationTerm.inst_var, EquationTerm.inst_app]⟩⟩

/-- A message that equals a public constant, modulo equations whose instances are
    applications, is the constant. -/
theorem eqE_pub {E : List Equation}
    (hE : ∀ e ∈ E, ∀ θ : Nat → M, (∃ f l, e.lhs.inst θ = .app f l) ∧ ∃ f l, e.rhs.inst θ = .app f l)
    {a b : M} (h : Semantics.EqE E a b) (p : PV) : a = .pub p ↔ b = .pub p := by
  induction h with
  | refl => exact Iff.rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | cong f pre post _ _ => constructor <;> intro h <;> cases h
  | inst he θ =>
    obtain ⟨⟨f, l, e1⟩, g, l', e2⟩ := hE _ he θ
    rw [e1, e2]
    constructor <;> intro h <;> cases h

theorem isNat_cong {f : String} {pre post : List M} {a b : M} (h : a.IsNat → b.IsNat)
    (ha : Msg.IsNat (.app f (pre ++ a :: post) : M)) : Msg.IsNat (.app f (pre ++ b :: post) : M) := by
  rcases isNat_app_iff.1 ha with ⟨-, hl⟩ | ⟨rfl, x, y, hl, hx, hy⟩
  · simp at hl
  · rcases pre with _ | ⟨p, pre⟩
    · simp only [List.nil_append, List.cons.injEq] at hl
      obtain ⟨rfl, rfl⟩ := hl
      exact .plus (h hx) hy
    · rcases pre with _ | ⟨q, pre⟩
      · simp only [List.cons_append, List.nil_append, List.cons.injEq] at hl
        obtain ⟨rfl, rfl, rfl⟩ := hl
        exact .plus hx (h hy)
      · simp at hl

theorem numOK_cong {f : String} {pre post : List M} {a b : M} (hi : a.IsNat → b.IsNat)
    (hk : NumOK a → NumOK b) (ha : NumOK (.app f (pre ++ a :: post))) :
    NumOK (.app f (pre ++ b :: post)) := by
  cases ha with
  | num hn => exact .num (isNat_cong hi hn)
  | app _ _ h1 h2 hall =>
    refine .app _ _ h1 h2 fun c hc => ?_
    rcases List.mem_append.1 hc with hc | hc
    · exact hall c (List.mem_append_left _ hc)
    · rcases List.mem_cons.1 hc with rfl | hc
      · exact hk (hall a (by simp))
      · exact hall c (by simp [hc])

/-- **Equality modulo associativity and commutativity, with and without numbers.** Messages
    that are equal modulo these equations are both numbers or both not, have the same number
    of `%1`s, and have `%1` and `%+` in numbers only if one of them has; then `numOut` maps
    them to messages that are equal modulo the equations without those of `%+`. -/
theorem ac_inv (heqs : ∀ e ∈ sig.noNat.equations, noNumEq e = true) {a b : M}
    (h : Semantics.EqE sig.acEquations a b) :
    (a.IsNat ↔ b.IsNat) ∧ a.ones = b.ones ∧ (NumOK a ↔ NumOK b) ∧
      (NumOK a → Semantics.EqE sig.noNat.acEquations (numOut a) (numOut b)) := by
  induction h with
  | refl t => exact ⟨Iff.rfl, rfl, Iff.rfl, fun _ => .refl _⟩
  | symm _ ih =>
    exact ⟨ih.1.symm, ih.2.1.symm, ih.2.2.1.symm, fun hb => (ih.2.2.2 (ih.2.2.1.2 hb)).symm⟩
  | trans _ _ ih1 ih2 =>
    exact ⟨ih1.1.trans ih2.1, ih1.2.1.trans ih2.2.1, ih1.2.2.1.trans ih2.2.2.1,
      fun ha => (ih1.2.2.2 ha).trans (ih2.2.2.2 (ih1.2.2.1.1 ha))⟩
  | @cong f pre post a b _ ih =>
    have hi : Msg.IsNat (.app f (pre ++ a :: post) : M) ↔ Msg.IsNat (.app f (pre ++ b :: post) : M) :=
      ⟨isNat_cong ih.1.1, isNat_cong ih.1.2⟩
    have ho : (Term.app f (pre ++ a :: post) : M).ones = (Term.app f (pre ++ b :: post) : M).ones := by
      simp only [Term.ones, List.map_append, List.map_cons, List.sum_append, List.sum_cons, ih.2.1]
    refine ⟨hi, ho, ⟨numOK_cong ih.1.1 ih.2.2.1.1, numOK_cong ih.1.2 ih.2.2.1.2⟩, fun hk => ?_⟩
    cases hk with
    | num hn => rw [numOut_of_isNat hn, numOut_of_isNat (hi.1 hn), ho]; exact .refl _
    | app _ _ h1 h2 hall =>
      rw [numOut_app' h1 h2, numOut_app' h1 h2, List.map_append, List.map_append, List.map_cons,
        List.map_cons]
      exact .cong f _ _ (ih.2.2.2 (hall a (by simp)))
  | @inst e he θ =>
    rcases acEquations_cases he with ⟨-, he'⟩ | ⟨he₀, g, he'⟩ | ⟨he₀, rfl⟩
    · -- an equation of `%+`: both sides are numbers, or neither is
      have key : ∀ {l r : List M}, ((Msg.IsNat (.app "%+" l : M)) ↔ Msg.IsNat (.app "%+" r : M)) →
          (Term.app "%+" l : M).ones = (Term.app "%+" r : M).ones →
          ((Msg.IsNat (.app "%+" l : M)) ↔ Msg.IsNat (.app "%+" r : M)) ∧
            (Term.app "%+" l : M).ones = (Term.app "%+" r : M).ones ∧
            (NumOK (.app "%+" l) ↔ NumOK (.app "%+" r)) ∧
            (NumOK (.app "%+" l) →
              Semantics.EqE sig.noNat.acEquations (numOut (.app "%+" l)) (numOut (.app "%+" r))) := by
        intro l r hi ho
        refine ⟨hi, ho, by rw [numOK_tplus_iff, numOK_tplus_iff]; exact hi, fun hk => ?_⟩
        have hn := numOK_tplus_iff.1 hk
        rw [numOut_of_isNat hn, numOut_of_isNat (hi.1 hn), ho]
        exact .refl _
      rcases acEqs_cases he' with hsh | hsh
      · rw [(hsh θ).1, (hsh θ).2]
        exact key (by simp only [isNat_plus_iff, and_assoc]) (by simp [Term.ones, Nat.add_assoc])
      · rw [(hsh θ).1, (hsh θ).2]
        exact key (by simp only [isNat_plus_iff, and_comm]) (by simp [Term.ones, Nat.add_comm])
    · -- an equation of another AC symbol: an instance of it without numbers
      obtain ⟨hg1, hg2⟩ := acEqs_ne he'
        (heqs e (Signature.acEquations_sub he₀))
      have hinst : Semantics.EqE sig.noNat.acEquations (e.lhs.inst fun n => numOut (θ n))
          (e.rhs.inst fun n => numOut (θ n)) := .inst he₀ _
      rcases acEqs_cases he' with hsh | hsh
      · rw [(hsh _).1, (hsh _).2] at hinst
        rw [(hsh θ).1, (hsh θ).2]
        refine ⟨by simp [not_isNat_of_ne hg1 hg2], by simp [Term.ones, hg1, Nat.add_assoc],
          by simp [numOK_app_iff hg1 hg2, and_assoc], fun _ => ?_⟩
        simpa [numOut_app' hg1 hg2] using hinst
      · rw [(hsh _).1, (hsh _).2] at hinst
        rw [(hsh θ).1, (hsh θ).2]
        refine ⟨by simp [not_isNat_of_ne hg1 hg2], by simp [Term.ones, hg1, Nat.add_comm],
          by simp [numOK_app_iff hg1 hg2, and_comm], fun _ => ?_⟩
        simpa [numOut_app' hg1 hg2] using hinst
    · -- `emCommutativity`: `em(p, q) = em(q, p)`
      have h1 : "em" ≠ "%1" := by decide
      have h2 : "em" ≠ "%+" := by decide
      have hem : emCommutativity = ⟨.app "em" [.var 3, .var 4], .app "em" [.var 4, .var 3]⟩ := rfl
      have hinst : Semantics.EqE sig.noNat.acEquations (emCommutativity.lhs.inst fun n => numOut (θ n))
          (emCommutativity.rhs.inst fun n => numOut (θ n)) := .inst he₀ _
      rw [hem] at hinst ⊢
      simp only [EquationTerm.inst_var, EquationTerm.inst_app, List.map_cons, List.map_nil] at hinst ⊢
      refine ⟨by simp [not_isNat_of_ne h1 h2], by simp [Term.ones, h1, Nat.add_comm],
        by simp [numOK_app_iff h1 h2, and_comm], fun _ => ?_⟩
      simpa [numOut_app' h1 h2] using hinst

end AC

/-! ## Subterms, with and without numbers -/

section Subterms

variable [Bytes.Def] [Bytes.Has AppF]
variable [Bytes.Has Literal.BytesPart.Functor] [Bytes.Has Random.BytesPart.Functor]
variable {sig : Signature}

open Tamarin.Semantics.SubSynt in
/-- A message that has a subterm is an application. -/
theorem _root_.Tamarin.Semantics.SubSynt.isApp {u t : M} (h : SubSynt u t) : ∃ f args, t = .app f args := by
  induction h with
  | arg _ => exact ⟨_, _, rfl⟩
  | trans _ _ _ ih => exact ih

/-- `numIn` preserves subterms: it substitutes messages for public constants. -/
theorem subSynt_numIn {u t : M} (h : SubSynt u t) : SubSynt (numIn u) (numIn t) := by
  induction h with
  | arg ha => rw [numIn_app]; exact .arg (List.mem_map_of_mem ha)
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2

theorem subAC_numIn {s t : M} (h : SubAC sig.noNat.acEquations s t) :
    SubAC sig.acEquations (numIn s) (numIn t) := by
  obtain ⟨s1, t1, hs, ht, hst⟩ := h
  exact ⟨numIn s1, numIn t1, eqE_numIn (eqE_mono (fun _ he => mem_acEquations_of_noNat he) hs),
    eqE_numIn (eqE_mono (fun _ he => mem_acEquations_of_noNat he) ht), subSynt_numIn hst⟩

theorem natEqs_sub_ac (hnat : sig.nat = true) : ∀ e ∈ natEqs, e ∈ sig.acEquations :=
  fun _ he => mem_acEquations.2 (.inr (.inr (.inr (.inr (.inl ⟨hnat, he⟩)))))

/-- A smaller number is a subterm of a larger one, modulo the equations of `%+`: the number
    `j + 1` equals `(i + 1) %+ (j - i)`. -/
theorem subAC_numS {E : List Equation} (hE : ∀ e ∈ natEqs, e ∈ E) {i j : Nat} (h : i < j) :
    SubAC E (numS i : M) (numS j) := by
  refine ⟨numS i, .app "%+" [numS i, numS (j - i - 1)], .refl _, ?_, .arg (by simp)⟩
  have := numS_add (E := E) hE i (j - i - 1)
  rwa [show i + (j - i - 1) + 1 = j by omega] at this

/-- **A subterm, after `numOut`.** Let `t` have `%1` and `%+` in numbers only. A subterm `u`
    of `t` is a subterm after `numOut`, or `u` is a number, and a larger number `k` is `t` or
    a subterm of `t` after `numOut`. -/
theorem subSynt_numOut {u t : M} (h : SubSynt u t) : NumOK t →
    NumOK u ∧ (SubSynt (numOut u) (numOut t) ∨
      (u.IsNat ∧ ∃ k, u.ones < k ∧
        (numOut t = .pub (natBytes k) ∨ SubSynt (.pub (natBytes k)) (numOut t)))) := by
  induction h with
  | @arg f args u hu =>
    intro ht
    cases ht with
    | num hn =>
      rcases isNat_app_iff.1 hn with ⟨rfl, rfl⟩ | ⟨rfl, x, y, rfl, hx, hy⟩
      · cases hu
      · have hu' : u.IsNat ∧ u.ones < (Term.app "%+" [x, y] : M).ones := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
          have := hx.ones_pos
          have := hy.ones_pos
          rcases hu with rfl | rfl
          · exact ⟨hx, by simp [Term.ones]; omega⟩
          · exact ⟨hy, by simp [Term.ones]; omega⟩
        exact ⟨.num hu'.1, .inr ⟨hu'.1, _, hu'.2, .inl (numOut_of_isNat hn)⟩⟩
    | app _ _ h1 h2 hall =>
      refine ⟨hall u hu, .inl ?_⟩
      rw [numOut_app' h1 h2]
      exact .arg (List.mem_map_of_mem hu)
  | @trans a b c _ _ ih1 ih2 =>
    intro ht
    obtain ⟨hb, h2⟩ := ih2 ht
    obtain ⟨ha, h1⟩ := ih1 hb
    refine ⟨ha, ?_⟩
    rcases h1 with h1 | ⟨hia, k1, hk1, h1⟩
    · rcases h2 with h2 | ⟨hib, k2, hk2, h2⟩
      · exact .inl (.trans h1 h2)
      · -- a number has no subterm after `numOut`
        rw [numOut_of_isNat hib] at h1
        obtain ⟨f, args, e⟩ := h1.isApp
        cases e
    · rcases h2 with h2 | ⟨hib, k2, hk2, h2⟩
      · rcases h1 with h1 | h1
        · rw [h1] at h2
          exact .inr ⟨hia, k1, hk1, .inr h2⟩
        · exact .inr ⟨hia, k1, hk1, .inr (.trans h1 h2)⟩
      · rw [numOut_of_isNat hib] at h1
        rcases h1 with h1 | h1
        · have e : b.ones = k1 := natBytes_inj (Term.pub.inj h1)
          exact .inr ⟨hia, k2, by omega, h2⟩
        · obtain ⟨f, args, e⟩ := h1.isApp
          cases e

end Subterms

/-! ## Normal forms, with and without numbers -/

section NormalForms

variable [Bytes.Def] [Bytes.Has AppF]
variable [Bytes.Has Literal.BytesPart.Functor] [Bytes.Has Random.BytesPart.Functor]
variable {sig : Signature}

/-- If some message is in normal form, the left-hand side of every rewriting rule is an
    application: a rule with a variable on the left rewrites every message. -/
theorem lhs_app_of_normalForm {x : M} (h : NormalForm sig x) {e : Equation}
    (he : e ∈ sig.rewriteRules) : ∃ f ps, e.lhs = .app f ps := by
  cases hl : e.lhs using EquationTerm.cases with
  | var n => exact absurd (by simp [hl, EquationTerm.inst_var]) (normalForm_iff_rules.mp h x (.refl _) x (.inl rfl) e he (fun _ => x))
  | app f ps => exact ⟨f, ps, rfl⟩

/-- The left-hand side of a rewriting rule mentions neither `%1` nor `%+`. -/
theorem lhs_noNum (heqs : ∀ e ∈ sig.noNat.equations, noNumEq e = true) {e : Equation}
    (he : e ∈ sig.noNat.rewriteRules) :
    EquationTerm.avoidsB "%1" e.lhs = true ∧ EquationTerm.avoidsB "%+" e.lhs = true := by
  have hav : noNumEq e = true := by
    rcases Signature.mem_completed_iff.mp (List.mem_append_left sig.noNat.acEquations he) with
      publicEq | ⟨_, completion⟩
    · exact heqs e publicEq
    · exact List.all_eq_true.mp (by decide : dhCompletionRules.all noNumEq = true) e completion
  simp only [noNumEq, Bool.and_eq_true] at hav
  exact ⟨hav.1.1.1, hav.1.2⟩

/-- An instance of the left-hand side of a rewriting rule is no number. -/
theorem lhs_not_isNat (heqs : ∀ e ∈ sig.noNat.equations, noNumEq e = true) {e : Equation}
    (he : e ∈ sig.noNat.rewriteRules) {f : String} {ps : List EquationTerm} (hl : e.lhs = .app f ps)
    (θ : Nat → M) : ¬ (e.lhs.inst θ).IsNat := by
  obtain ⟨h1, h2⟩ := lhs_noNum heqs he
  rw [hl] at h1 h2 ⊢
  simp only [EquationTerm.avoidsB, Bool.and_eq_true, bne_iff_ne, ne_eq] at h1 h2
  simp only [EquationTerm.inst_app]
  exact not_isNat_of_ne h1.1 h2.1 _

/-- **A normal form with numbers is one without**, after `numOut`. -/
theorem normalForm_numOut (hnat : sig.nat = true) (hn : NatSyms sig) {n : M} (hb : n.Built sig)
    (h : NormalForm sig n) :
    NormalForm sig.noNat (numOut n) := by
  intro m' hm u hu e he θ hue
  have h1 : Semantics.EqE sig.acEquations n (numIn m') :=
    (numIn_numOut_of (natEqs_sub_ac hnat) hnat hn hb).symm.trans
      (eqE_numIn (eqE_mono (fun _ he => mem_acEquations_of_noNat he) hm))
  have h2 : numIn u = numIn m' ∨ SubSynt (numIn u) (numIn m') :=
    hu.imp (congrArg numIn) subSynt_numIn
  exact h (numIn m') h1 (numIn u) h2 e he (fun n => numIn (θ n)) (by rw [hue, numIn_msg])

/-- **A normal form without numbers is one with numbers**, after `numIn`. -/
theorem normalForm_numIn (hnat : sig.nat = true) (hn : NatSyms sig)
    (heqs : ∀ e ∈ sig.noNat.equations, noNumEq e = true) {n : M}
    (hb : n.Built sig.noNat) (h : NormalForm sig.noNat n) :
    NormalForm sig (numIn n) := by
  rw [normalForm_iff_rules]
  intro m' hm u hu e he θ hue
  obtain ⟨f, ps, hl⟩ := lhs_app_of_normalForm h he
  have hN : NumOK (numIn n) := NumOK.of_built hnat hn (numIn_spec hnat hn fv hb).1
  have inv := ac_inv heqs hm
  have hm' : NumOK m' := inv.2.2.1.1 hN
  have e1 : Semantics.EqE sig.noNat.acEquations n (numOut m') := by
    have := inv.2.2.2 hN
    rwa [numOut_numIn hnat hn hb] at this
  have hU : numOut u = numOut m' ∨ SubSynt (numOut u) (numOut m') := by
    rcases hu with rfl | hu
    · exact .inl rfl
    · rcases (subSynt_numOut hu hm').2 with h' | ⟨hi, -⟩
      · exact .inr h'
      · exact absurd (hue ▸ hi) (lhs_not_isNat heqs he hl θ)
  obtain ⟨a1, a2⟩ := lhs_noNum heqs he
  exact normalForm_iff_rules.mp h (numOut m') e1 (numOut u) hU e he (fun n => numOut (θ n)) (by rw [hue, numOut_msg _ _ a1 a2])

/-- **A number is in normal form**: a message that equals it modulo associativity and
    commutativity is a number, its subterms are numbers, and no left-hand side of a
    rewriting rule mentions `%1` or `%+`. -/
theorem normalForm_isNat (heqs : ∀ e ∈ sig.noNat.equations, noNumEq e = true)
    (hlhs : ∀ e ∈ sig.rewriteRules, ∃ f ps, e.lhs = .app f ps) {t : M} (ht : t.IsNat) :
    NormalForm sig t := by
  rw [normalForm_iff_rules]
  intro m' hm u hu e he θ hue
  obtain ⟨f, ps, hl⟩ := hlhs e he
  have hm' : m'.IsNat := (ac_inv heqs hm).1.1 ht
  have hui : u.IsNat := by
    rcases hu with rfl | hu
    · exact hm'
    · rcases (subSynt_numOut hu (.num hm')).2 with h' | ⟨hi, -⟩
      · rw [numOut_of_isNat hm'] at h'
        obtain ⟨_, _, e'⟩ := h'.isApp
        cases e'
      · exact hi
  exact lhs_not_isNat heqs he hl θ (hue ▸ hui)

/-- Every rewriting rule of a signature with `RootStable sig.rules` has an application on the left. -/
theorem lhs_app_of_rewriteRules (hst : RootStable sig.rules) :
    ∀ e ∈ sig.rewriteRules, ∃ f ps, e.lhs = .app f ps := by
  intro e he
  rcases mem_rewriteRules.1 he with h | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, -, h⟩ | ⟨s, -, h⟩
  · exact hst.lhs e (Signature.stated_sub h)
  · rw [xorRewriteRules_eq] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> exact ⟨_, _, rfl⟩
  · rw [dhRewriteRules_eq] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨_, _, rfl⟩
  · rw [bpRewriteRules_eq] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl <;> exact ⟨_, _, rfl⟩
  · cases hu : s.unit with
    | none => simp [acSymRewriteRules, hu] at h
    | some _ =>
      rw [acSymRewriteRules_some hu] at h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl <;> exact ⟨_, _, rfl⟩

/-- Messages built from the signature that are equal modulo `E` are equal modulo `E` without
    the numbers, after `numOut`. -/
theorem eqE_numOut (hnat : sig.nat = true) (hn : NatSyms sig)
    (heqs : ∀ e ∈ sig.noNat.equations, noNumEq e = true) (hs₀ : SigOK sig.noNat) {a b : M}
    (ha : a.Built sig) (hb : b.Built sig) (h : Semantics.EqE sig.equations a b) :
    Semantics.EqE sig.noNat.equations (numOut a) (numOut b) := by
  have hv := respects_nat hnat heqs hs₀ inj_id h
  rw [vl_numOut hnat hn ha, vl_numOut hnat hn hb] at hv
  exact Quotient.exact (hs₀.decides inj_id (numOut_built hnat hn ha) (numOut_built hnat hn hb) hv)

/-- Messages built from the signature with the same value are equal modulo `E`. -/
theorem eqE_of_vl (hnat : sig.nat = true) (hn : NatSyms sig) (hs₀ : SigOK sig.noNat)
    {ν : FV → FV} (hν : Inj ν) {a b : M} (ha : a.Built sig) (hb : b.Built sig)
    (h : vl sig ν a = vl sig ν b) : Semantics.EqE sig.equations a b := by
  rw [vl_numOut hnat hn ha, vl_numOut hnat hn hb] at h
  have h1 := eqE_numIn_nat (Quotient.exact
    (hs₀.decides hν (numOut_built hnat hn ha) (numOut_built hnat hn hb) h))
  exact ((numIn_numOut hnat hn ha).symm.trans h1).trans (numIn_numOut hnat hn hb)

end NormalForms

/-! ## The theorem -/

section Main

variable [Bytes.Def] [Bytes.Has AppF]
variable [Bytes.Has Literal.BytesPart.Functor] [Bytes.Has Random.BytesPart.Functor]
variable {sig : Signature}

/-- **The DSL's subterm relation is the book's, with numbers.** Let the signature have the
    built-in `natural-numbers`, and let the signature without it be one of the fragment on
    which `<<` is in the fragment. For messages `a` and `b` built from the signature, the
    value of `a` is below the value of `b` in the DSL's relation, which orders the numbers,
    iff `a << b` in the semantics, where the normal forms are subterms modulo
    associativity and commutativity, also of `%+`. -/
theorem subterm_nat (hnat : sig.nat = true) (hn : NatSyms sig)
    (heqs : ∀ e ∈ sig.noNat.equations, noNumEq e = true) (hf : SigFragment sig.noNat)
    (hsub : subtermInFragment sig.noNat = true) {ν : FV → FV} (hν : Inj ν) {a b : M}
    (ha : a.Built sig) (hb : b.Built sig) :
    subtermOf sig (vl sig ν a) (vl sig ν b) ↔ Subterm sig a b := by
  have hs₀ : SigOK sig.noNat := hf.ok
  have hAC₀ := acEquations_app (sig := sig.noNat)
  have hlhs : ∀ e ∈ sig.rewriteRules, ∃ f ps, e.lhs = .app f ps := lhs_app_of_rewriteRules hf.stable
  have hE := natEqs_sub_ac hnat
  have hA := numOut_built hnat hn ha
  have hB := numOut_built hnat hn hb
  have key : ∀ {x y : M}, x.Built sig.noNat → y.Built sig.noNat →
      (subtermOf sig.noNat (vl sig.noNat ν x) (vl sig.noNat ν y) ↔
        Subterm sig.noNat x y) :=
    fun hx' hy' => hs₀.subterm hsub hν hx' hy'
  have hP : ∀ k, vl sig.noNat ν (.pub (natBytes k)) = natVal k := fun k => by
    rw [vl_pub, pvOf_of_not_nat rfl]; rfl
  -- a normal form without numbers gives one with numbers, and conversely
  have nf_in : ∀ {c : M}, c.Built sig → ∀ {c' : M},
      IsNormalFormOf sig.noNat (numOut c) c' →
      IsNormalFormOf sig c (numIn c') := fun hc _ h =>
    ⟨(numIn_spec hnat hn fv h.1).1,
      (numIn_numOut hnat hn hc).symm.trans (eqE_numIn_nat h.2.1),
      normalForm_numIn hnat hn heqs h.1 h.2.2⟩
  have nf_out : ∀ {c c' : M}, c.Built sig →
      IsNormalFormOf sig c c' →
      IsNormalFormOf sig.noNat (numOut c) (numOut c') :=
    fun hc h => ⟨numOut_built hnat hn h.1,
      eqE_numOut hnat hn heqs hs₀ hc h.1 h.2.1,
      normalForm_numOut hnat hn h.1 h.2.2⟩
  rw [subtermOf_nat hs₀.bytes hnat, vl_numOut hnat hn ha, vl_numOut hnat hn hb]
  constructor
  · rintro (h | ⟨m, n, hm, hlt, h⟩)
    · -- below without the numbers
      obtain ⟨a', b', ha', hb', hab⟩ := (key hA hB).1 h
      exact ⟨numIn a', numIn b', nf_in ha ha', nf_in hb hb', subAC_numIn hab⟩
    · -- the value of `a` is the number `m`: its normal form is `m`
      obtain ⟨hm1, hxm⟩ := eq_natVal_of_natOf? hm
      have num : ∀ {c : M}, c.Built sig → ∀ {k : Nat}, 1 ≤ k → vl sig.noNat ν (numOut c) = natVal k →
          IsNormalFormOf sig c (numS (k - 1)) := by
        intro c hc k hk hv
        refine ⟨.nat _ hnat (numS_isNat _), ?_,
          normalForm_isNat heqs hlhs (numS_isNat _)⟩
        refine eqE_of_vl hnat hn hs₀ hν hc (.nat _ hnat (numS_isNat _)) ?_
        rw [vl_numOut hnat hn hc, hv, vl_isNat hnat (numS_isNat _), ones_numS,
          show k - 1 + 1 = k by omega]
      have nfa := num ha hm1 hxm
      rcases h with hy | h
      · -- the value of `b` is the number `n`
        exact ⟨_, _, nfa, num hb (by omega) hy, subAC_numS hE (by omega)⟩
      · -- the number `n` is below `b` without the numbers; its normal form there is itself
        rw [← hP n] at h
        obtain ⟨p', b', hp, hb', hsubAC⟩ := (key (.pub _) hB).1 h
        have ep : p' = .pub (natBytes n) := (eqE_pub hAC₀ (hf.normalForm_pub hsub hp) _).2 rfl
        subst ep
        have h2 := subAC_numIn hsubAC
        rw [numIn_num (isNumLit_iff.2 ⟨n, by omega, rfl⟩), natBytes_size,
          show n + 1 - 2 = n - 1 by omega] at h2
        exact ⟨_, _, nfa, nf_in hb hb', (subAC_numS hE (by omega)).trans h2⟩
  · rintro ⟨a', b', hna, hnb, s1, t1, hs1, ht1, hst⟩
    have invs := ac_inv heqs hs1
    have invt := ac_inv heqs ht1
    have hNt : NumOK t1 := invt.2.2.1.2 (NumOK.of_built hnat hn hnb.1)
    obtain ⟨hNs, hcase⟩ := subSynt_numOut hst hNt
    have es := invs.2.2.2 hNs
    have et := invt.2.2.2 hNt
    have nA := nf_out ha hna
    have nB := nf_out hb hnb
    rcases hcase with hsy | ⟨hi, k, hk, hcase⟩
    · exact .inl ((key hA hB).2 ⟨_, _, nA, nB, _, _, es, et, hsy⟩)
    · -- the normal form of `a` is a number
      right
      have hia : a'.IsNat := invs.1.1 hi
      have hva : vl sig.noNat ν (numOut a) = natVal a'.ones := by
        rw [← vl_numOut hnat hn ha, respects_nat hnat heqs hs₀ hν hna.2.1,
          vl_isNat hnat hia]
      have ho := invs.2.1
      refine ⟨a'.ones, k, by rw [hva]; exact natOf?_natVal hia.ones_pos, by omega, ?_⟩
      rcases hcase with hc | hc
      · -- the normal form of `b` is the number `k`
        left
        rw [hc] at et
        have eb := (eqE_pub hAC₀ et _).1 rfl
        rw [← vl_numOut hnat hn hb, respects_nat hnat heqs hs₀ hν hnb.2.1,
          vl_numOut hnat hn hnb.1, eb, hP]
      · -- the number `k` is a subterm of the normal form of `b`, and is in normal form
        right
        have nP : IsNormalFormOf sig.noNat
            (.pub (natBytes k) : M) (.pub (natBytes k)) := by
          refine ⟨.pub _, .refl _, ?_⟩
          intro m' hm u hu e he θ hue
          have em : m' = .pub (natBytes k) := (eqE_pub hAC₀ hm _).1 rfl
          subst em
          have eu : u = .pub (natBytes k) := by
            rcases hu with rfl | hu
            · rfl
            · obtain ⟨_, _, e'⟩ := hu.isApp
              cases e'
          subst eu
          exact nB.2.2 _ et.symm _ (.inr hc) e he θ hue
        rw [← hP k]
        exact (key (.pub _) hB).2 ⟨_, _, nP, nB, _, _, .refl _, et, hc⟩

end Main

end TamarinDyLean
