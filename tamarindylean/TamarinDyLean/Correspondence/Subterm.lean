/-
  The subterm relation `<<`: the DSL's relation on values is the relation of the semantics.

  The semantics gives `s << t` the meaning of the paper that introduced the relation
  (`Subterm`, `Tamarin/Semantics/Subterm.lean`): the normal form of `s` is a subterm of the normal
  form of `t`, modulo associativity and commutativity (and commutativity of `em` with bilinear
  pairing). The DSL's model gives it a meaning on values (`subtermOf`,
  `Semantics/ModelOfData.lean`): an argument of an application, transitively, and for every AC
  symbol of the signature (`subtermACNames`: `+` with `multiset`, `XOR` with `xor`, `*` with
  `diffie-hellman`, and all user-defined `[AC]` symbols) also a sum of a part of the elements.

  This file proves that the two agree on the messages built from the signature
  (`strictSubtermAC_iff_sub`), for every signature without natural numbers whose derived rules
  follow from the stated equations and add no new normal-form redexes
  (`Signature.derivedRedexOfStated`, `subtermInFragment`). `Signatures.lean` instantiates the
  theorem for `SigFragment`, and `NatSubterm.lean` lifts it to signatures with `natural-numbers`.
-/
import TamarinDyLean.Correspondence.BuiltValues
import Tamarin.Proofs.DiffieHellman

set_option linter.unusedSectionVars false

namespace TamarinDyLean
open Tamarin Tamarin.Semantics

open DY

/-! ## The two parts of the equations of a signature -/

section Parts

variable {sig : Signature}

theorem xorRewriteRules_eq : xorRewriteRules =
    [⟨.app "xor" [.var 0, .app "zero" []], .var 0⟩,
     ⟨.app "xor" [.var 0, .var 0], .app "zero" []⟩] := rfl

theorem dhRewriteRules_eq : dhRewriteRules =
    [⟨.app "exp" [.app "exp" [.var 0, .var 1], .var 2], .app "exp" [.var 0, .app "mult" [.var 1, .var 2]]⟩,
     ⟨.app "exp" [.var 0, .app "one" []], .var 0⟩,
     ⟨.app "mult" [.var 0, .app "one" []], .var 0⟩,
     ⟨.app "mult" [.var 0, .app "inv" [.var 0]], .app "one" []⟩,
     ⟨.app "exp" [.app "DH_neutral" [], .var 0], .app "DH_neutral" []⟩,
     ⟨.app "inv" [.app "inv" [.var 0]], .var 0⟩,
     ⟨.app "inv" [.app "one" []], .app "one" []⟩,
     ⟨.app "mult" [.app "inv" [.var 0], .app "inv" [.var 1]], .app "inv" [.app "mult" [.var 0, .var 1]]⟩,
     ⟨.app "mult" [.app "inv" [.app "mult" [.var 0, .var 1]], .var 1], .app "inv" [.var 0]⟩,
     ⟨.app "inv" [.app "mult" [.app "inv" [.var 0], .var 1]], .app "mult" [.var 0, .app "inv" [.var 1]]⟩,
     ⟨.app "mult" [.var 0, .app "mult" [.app "inv" [.var 0], .var 1]], .var 1⟩,
     ⟨.app "mult" [.app "inv" [.var 0], .app "mult" [.app "inv" [.var 1], .var 2]],
      .app "mult" [.app "inv" [.app "mult" [.var 0, .var 1]], .var 2]⟩,
     ⟨.app "mult" [.app "inv" [.app "mult" [.var 0, .var 1]], .app "mult" [.var 1, .var 2]],
      .app "mult" [.app "inv" [.var 0], .var 2]⟩] := rfl

theorem bpRewriteRules_eq : bpRewriteRules =
    [⟨.app "pmult" [.app "one" [], .var 3], .var 3⟩,
     ⟨.app "pmult" [.var 0, .app "pmult" [.var 1, .var 3]], .app "pmult" [.app "mult" [.var 0, .var 1], .var 3]⟩,
     ⟨.app "em" [.app "pmult" [.var 0, .var 3], .var 4], .app "exp" [.app "em" [.var 3, .var 4], .var 0]⟩] := rfl

theorem acSymRewriteRules_some {s : ACSym} {e : String} (hu : s.unit = some e) :
    acSymRewriteRules s =
      [⟨.app s.name [.var 0, .app e []], .var 0⟩,
       ⟨.app s.name [.var 0, .var 0], .app e []⟩,
       ⟨.app s.name [.app s.name [.var 0, .var 1], .var 0], .var 1⟩] := by
  unfold acSymRewriteRules; rw [hu]; rfl

theorem mem_acEquations {r : Equation} : r ∈ sig.acEquations ↔
    (sig.multiset = true ∧ r ∈ multisetEqs) ∨ (sig.xor = true ∧ r ∈ acEqs "xor") ∨
      (sig.dh = true ∧ r ∈ acEqs "mult") ∨ (sig.dh = true ∧ sig.bp = true ∧ r ∈ [emCommutativity]) ∨
      (sig.nat = true ∧ r ∈ natEqs) ∨ ∃ s ∈ sig.ac, r ∈ acEqs s.name := by
  unfold Signature.acEquations
  cases sig.multiset <;> cases sig.xor <;> cases sig.dh <;> cases sig.bp <;> cases sig.nat <;>
    simp [List.mem_flatMap]

theorem mem_rewriteRules {r : Equation} : r ∈ sig.rewriteRules ↔
    r ∈ sig.stated ∨ (sig.xor = true ∧ r ∈ xorRewriteRules) ∨ (sig.dh = true ∧ r ∈ dhRewriteRules) ∨
      (sig.dh = true ∧ sig.bp = true ∧ r ∈ bpRewriteRules) ∨
      ∃ s ∈ sig.ac, r ∈ acSymRewriteRules s := by
  unfold Signature.rewriteRules
  cases sig.xor <;> cases sig.dh <;> cases sig.bp <;> simp [List.mem_flatMap]

variable {FN PN : Type}

/-- **The equational theory of a signature is that of its two parts**: the rewriting rules
    together with the equations of associativity and commutativity define the equational
    theory `E` of the signature. -/
theorem eqE_parts {a b : Msg FN PN} :
    Semantics.EqE sig.equations a b ↔ Semantics.EqE (sig.rewriteRules ++ sig.acEquations) a b :=
  Signature.eqE_iff_completed

/-- Equations whose instances hold in an equational theory give a smaller theory. -/
theorem eqE_of_derivable {FN PN : Type} [DecidableEq FN] [DecidableEq PN] {R R' : List Equation}
    (h : ∀ r ∈ R, ∀ θ : Nat → Msg FN PN, Tamarin.EqE R' (r.lhs.inst θ) (r.rhs.inst θ))
    {a b : Msg FN PN} (he : Tamarin.EqE R a b) : Tamarin.EqE R' a b := Tamarin.EqE.of_rules h he

/-- The equations of a user-defined AC symbol are those of the normaliser theorem and, for a
    symbol with a neutral element, the equation `f(f(x, y), x) = y`. -/
theorem acSymEqs_eq (s : ACSym) : acEqs s.name ++ acSymRewriteRules s = s.eqs ++
    match s.unit with
    | some _ => [⟨.app s.name [.app s.name [.var 0, .var 1], .var 0], .var 1⟩]
    | none => [] := by
  unfold acSymRewriteRules ACSym.eqs
  cases s.unit <;> rfl

theorem mem_equations {r : Equation} : r ∈ sig.equations ↔
    r ∈ sig.stated ∨ (sig.multiset = true ∧ r ∈ multisetEqs) ∨
      (sig.xor = true ∧ r ∈ acEqs "xor" ++ xorRewriteRules) ∨
      (sig.dh = true ∧ r ∈ dhBasis) ∨
      (sig.dh = true ∧ sig.bp = true ∧ r ∈ [emCommutativity] ++ bpRewriteRules) ∨
      (sig.nat = true ∧ r ∈ natEqs) ∨ ∃ s ∈ sig.ac, r ∈ acEqs s.name ++ acSymRewriteRules s := by
  unfold Signature.equations
  cases sig.multiset <;> cases sig.xor <;> cases sig.dh <;> cases sig.bp <;> cases sig.nat <;>
    simp [List.mem_flatMap] <;> grind

/-- **The equations of a signature without natural numbers and those of the normaliser
    theorem define the same equational theory**, if the derived rules follow from the
    equations that the theory states. -/
theorem eqE_all (hnat : sig.nat = false) (hder : sig.derivedFollow = true) {FN PN : Type}
    [DecidableEq FN] [DecidableEq PN] {a b : Msg FN PN} :
    Tamarin.EqE sig.equations a b ↔ Tamarin.EqE sig.allEquations a b := by
  have hfam : ∀ r, r ∈ sig.famEquations → r ∈ sig.allEquations :=
    fun _ => List.mem_append_right sig.rules
  constructor
  · refine eqE_of_derivable fun r hr θ => ?_
    rcases mem_equations.1 hr with h | ⟨hms, h⟩ | ⟨hx, h⟩ | ⟨hdh, h⟩ | ⟨hdh, hbp, h⟩ | ⟨hn, -⟩ |
      ⟨s, hsac, h⟩
    · have hr' : r ∈ sig.allEquations := by
        rw [sig.allEquations_eq]; exact List.mem_append_left _ (Signature.stated_sub h)
      exact .step (.root hr' θ)
    · exact .step (.root (hfam r (Signature.mem_famEquations.2
        (.inl ⟨hms, by rw [unionSym_eqs]; exact h⟩))) θ)
    · exact .step (.root (hfam r (Signature.mem_famEquations.2
        (.inr (.inl ⟨hx, by rw [xorSym_eqs]; exact h⟩)))) θ)
    · exact .step (.root (hfam r (Signature.mem_famEquations.2
        (.inr (.inr (.inl ⟨hdh, by rw [← dhEqs_eq]; exact h⟩))))) θ)
    · exact .step (.root (hfam r (Signature.mem_famEquations.2
        (.inr (.inr (.inr (.inl ⟨hdh, hbp, by rw [← bpEqs_eq]; exact h⟩)))))) θ)
    · rw [hnat] at hn; cases hn
    · have hE : ∀ r ∈ s.eqs, r ∈ sig.allEquations := fun r hr =>
        hfam r (Signature.mem_famEquations.2 (.inr (.inr (.inr (.inr ⟨s, hsac, hr⟩)))))
      rw [acSymEqs_eq] at h
      rcases List.mem_append.1 h with h | h
      · exact .step (.root (hE r h) θ)
      · cases hu : s.unit with
        | none => simp [hu] at h
        | some e =>
          simp only [hu, List.mem_singleton] at h
          subst h
          -- `f(f(x, y), x) = f(x, f(x, y)) = f(f(x, x), y) = f(e, y) = f(y, e) = y`
          have key : Tamarin.EqE sig.allEquations
              (.app s.name [.app s.name [θ 0, θ 1], θ 0]) (θ 1) :=
            (Tamarin.EqE.sum_comm hE _ _).trans ((Tamarin.EqE.sum_assoc hE _ _ _).trans
              ((Tamarin.EqE.sum2 s.name (Tamarin.EqE.sum_self hE hu _) (.refl _)).trans
                ((Tamarin.EqE.sum_comm hE _ _).trans (Tamarin.EqE.sum_unit hE hu _))))
          simpa [EquationTerm.inst_var, EquationTerm.inst_app] using key
  · refine eqE_of_derivable fun r hr θ => ?_
    refine (List.mem_append.1 (sig.allEquations_eq ▸ hr)).elim
      (fun h => sig.eqE_rule hder (fun _ h' => mem_equations.2 (.inl h')) h θ)
      (fun h => .step (.root ?_ θ))
    · rcases Signature.mem_famEquations.1 h with ⟨hms, h⟩ | ⟨hx, h⟩ | ⟨hdh, h⟩ | ⟨hdh, hbp, h⟩ | ⟨s, hsac, h⟩
      · exact mem_equations.2 (.inr (.inl ⟨hms, by rw [← unionSym_eqs]; exact h⟩))
      · exact mem_equations.2 (.inr (.inr (.inl ⟨hx, by rw [← xorSym_eqs]; exact h⟩)))
      · exact mem_equations.2 (.inr (.inr (.inr (.inl ⟨hdh, by rw [dhEqs_eq]; exact h⟩))))
      · exact mem_equations.2 (.inr (.inr (.inr (.inr (.inl ⟨hdh, hbp, by rw [bpEqs_eq]; exact h⟩)))))
      · exact mem_equations.2 (.inr (.inr (.inr (.inr (.inr (.inr ⟨s, hsac, by
          rw [acSymEqs_eq]; exact List.mem_append_left _ h⟩))))))

end Parts

/-! ## The syntactic subterm relation -/

section Syntactic

variable {FN PN : Type} [DecidableEq FN] [DecidableEq PN]

theorem _root_.Tamarin.Sub.trans {a b c : Msg FN PN} (h1 : Tamarin.Sub a b) (h2 : Tamarin.Sub b c) :
    Tamarin.Sub a c := by
  induction h2 with
  | refl => exact h1
  | arg ha _ ih => exact .arg ha ih

/-- The relation `Tamarin.Sub` of the normaliser theorem is the book's syntactic subterm
    relation, or equality. -/
theorem sub_iff {u t : Msg FN PN} : Tamarin.Sub u t ↔ u = t ∨ SubSynt u t := by
  constructor
  · intro h
    induction h with
    | refl => exact .inl rfl
    | arg ha _ ih =>
      rcases ih with rfl | ih
      · exact .inr (.arg ha)
      · exact .inr (.trans ih (.arg ha))
  · rintro (rfl | h)
    · exact .refl _
    · induction h with
      | arg ha => exact .arg ha (.refl _)
      | trans _ _ ih1 ih2 => exact ih1.trans ih2

open Tamarin.Semantics.SubSynt in
theorem _root_.Tamarin.Semantics.SubSynt.sub {u t : Msg FN PN} (h : SubSynt u t) : Tamarin.Sub u t := sub_iff.2 (.inr h)

open Tamarin.Semantics.SubSynt in
/-- A message that equals a subterm modulo `AC` can take its place: the larger message then
    changes modulo `AC` only. -/
theorem _root_.Tamarin.Semantics.SubSynt.exchange {AC : List Equation} {u t : Msg FN PN} (h : SubSynt u t) :
    ∀ u' : Msg FN PN, Semantics.EqE AC u u' → ∃ t', Semantics.EqE AC t t' ∧ SubSynt u' t' := by
  induction h with
  | @arg f args u ha =>
    intro u' hu
    obtain ⟨pre, post, rfl⟩ := List.append_of_mem ha
    exact ⟨.app f (pre ++ u' :: post), .cong f pre post hu, .arg (by simp)⟩
  | trans _ _ ih1 ih2 =>
    intro u' hu
    obtain ⟨m', hm, h1⟩ := ih1 u' hu
    obtain ⟨t', ht, h2⟩ := ih2 m' hm
    exact ⟨t', ht, .trans h1 h2⟩

/-- Exchange a subterm (at the root or below) with an AC-equivalent one. -/
theorem sub_exchange {AC : List Equation} {u t : Msg FN PN} (h : Tamarin.Sub u t)
    {u' : Msg FN PN} (hu : Semantics.EqE AC u u') :
    ∃ t', Semantics.EqE AC t t' ∧ Tamarin.Sub u' t' := by
  rcases sub_iff.1 h with rfl | hss
  · exact ⟨u', hu, .refl _⟩
  · obtain ⟨t', ht', hss'⟩ := hss.exchange u' hu
    exact ⟨t', ht', hss'.sub⟩

/-- Test the redex patterns of the semantics using the corresponding rewrite rules. -/
theorem normalForm_iff_rules {sig : Signature} {m : Msg FN PN} :
    NormalForm sig m ↔ ∀ m', Semantics.EqE sig.acEquations m m' →
      ∀ u, (u = m' ∨ SubSynt u m') → ∀ e ∈ sig.rewriteRules,
      ∀ θ : Nat → Msg FN PN, u ≠ e.lhs.inst θ := by
  simp [NormalForm, Signature.redexPatterns]

/-- A subterm of a normal form is itself a normal form. -/
theorem NormalForm.sub {sig : Signature} {u t : Msg FN PN} (hsub : Tamarin.Sub u t)
    (hnf : NormalForm sig t) : NormalForm sig u := by
  intro u' hu' v hv e he θ hv'
  obtain ⟨t', ht', hsub'⟩ := sub_exchange hsub hu'
  exact hnf t' ht' v (sub_iff.1 ((sub_iff.2 hv).trans hsub')) e he θ hv'

/-- The subterm relation modulo `AC` is transitive. -/
theorem _root_.Tamarin.Semantics.SubAC.trans {AC : List Equation} {a b c : Msg FN PN} (h1 : SubAC AC a b) (h2 : SubAC AC b c) :
    SubAC AC a c := by
  obtain ⟨a', b', ha, hb, hab⟩ := h1
  obtain ⟨b'', c', hb', hc, hbc⟩ := h2
  obtain ⟨c'', hc', hbc'⟩ := hbc.exchange b' (hb'.trans hb.symm)
  exact ⟨a', c'', ha, hc'.symm.trans hc, .trans hab hbc'⟩

/-- The subterm relation modulo `AC` does not distinguish messages that are equal modulo
    `AC`. -/
theorem _root_.Tamarin.Semantics.SubAC.congr {AC : List Equation} {s s' t t' : Msg FN PN} (hs : Semantics.EqE AC s s') (ht : Semantics.EqE AC t t')
    (h : SubAC AC s t) : SubAC AC s' t' := by
  obtain ⟨a, b, ha, hb, hab⟩ := h
  exact ⟨a, b, ha.trans hs, hb.trans ht, hab⟩

/-- A message that an equation rewrites has a subterm that is an instance of a left-hand
    side. -/
theorem redex_of_step {R : List Equation} {t t' : Msg FN PN} (h : Step R t t') :
    ∃ u, Tamarin.Sub u t ∧ ∃ r ∈ R, ∃ θ : Nat → Msg FN PN, u = r.lhs.inst θ := by
  induction h with
  | @root r hr θ => exact ⟨_, .refl _, r, hr, θ, rfl⟩
  | arg f pre post _ ih =>
    obtain ⟨u, hu, hred⟩ := ih
    exact ⟨u, .arg (by simp) hu, hred⟩

theorem not_step_nil {a b : Msg FN PN} : ¬ Step [] a b := by
  intro h
  induction h with
  | root hr => cases hr
  | arg _ _ _ _ ih => exact ih

theorem irreducible_nil (m : Msg FN PN) : Irreducible [] m := fun _ h => not_step_nil h

/-- Without equations, rewriting is confluent. -/
theorem confluent_nil : Confluent FN PN [] := by
  intro a b c h1 h2
  rw [h1.eq_of_irreducible (irreducible_nil a), h2.eq_of_irreducible (irreducible_nil a)]
  exact ⟨a, .refl _, .refl _⟩

theorem sumBinary_app_iff {S : List ACSym} {f : String} {args : List (Msg FN PN)} :
    (Term.app f args).SumBinary S ↔
      (∀ s ∈ S, s.name = f → args.length = 2) ∧ ∀ a ∈ args, a.SumBinary S :=
  ⟨fun h => by cases h with | app _ _ h1 h2 => exact ⟨h1, h2⟩, fun ⟨h1, h2⟩ => .app _ _ h1 h2⟩

end Syntactic

/-! ## The signatures of the theorem and pure AC+C(`em`) normalisation -/

/-- Strip units and element destructors from an AC symbol, keeping only its name (pure AC). -/
def pureAC (s : ACSym) : ACSym := { name := s.name }

/-- The flat AC symbols of `sig`, stripped of units so they only flatten and sort without
    cancelling or dropping neutral elements. -/
def _root_.Tamarin.Semantics.Signature.flatPure (sig : Signature) : List ACSym :=
  sig.flat.map pureAC

/-- **The signatures of the theorem**: a signature of the normaliser theorem (`NormSig`)
    without natural numbers, whose derived rules follow from the stated equations and add no
    new normal-form redexes (`subtermInFragment`), and whose flat AC symbols have arity 2. -/
structure SubtermSig (sig : Signature) : Prop where
  norm : NormSig sig
  derived : sig.derivedFollow = true
  cond : subtermInFragment sig = true
  nonat : sig.nat = false
  flatArity : ∀ s ∈ sig.flat, ∀ n, sig.hasSym s.name n = true → n = 2

section Sig

variable [Bytes.Def] [Bytes.Has AppF]
variable [Bytes.Has Literal.BytesPart.Functor] [Bytes.Has Random.BytesPart.Functor]
variable {sig : Signature}

namespace SubtermSig

variable (h : SubtermSig sig)
include h

theorem nat : sig.nat = false := h.nonat
theorem redex : sig.derivedRedexOfStated = true := h.cond

theorem acEqs_sub_acEquations {s : ACSym} (hs : s ∈ sig.flat) :
    ∀ r ∈ acEqs s.name, r ∈ sig.acEquations := by
  intro r hr
  rcases Signature.mem_flat.1 hs with hs | ⟨hdh, rfl⟩
  · rcases List.mem_append.1 hs with hs | hs
    · rcases Signature.mem_sums hs with ⟨rfl, hms⟩ | ⟨rfl, hx⟩
      · exact mem_acEquations.2 (.inl ⟨hms, hr⟩)
      · exact mem_acEquations.2 (.inr (.inl ⟨hx, hr⟩))
    · exact mem_acEquations.2 (.inr (.inr (.inr (.inr (.inr ⟨s, hs, hr⟩)))))
  · exact mem_acEquations.2 (.inr (.inr (.inl ⟨hdh, hr⟩)))

theorem emComm_mem_acEquations (hdh : sig.dh = true) (hbp : sig.bp = true) :
    emCommutativity ∈ sig.acEquations :=
  mem_acEquations.2 (.inr (.inr (.inr (.inl ⟨hdh, hbp, by simp⟩))))

theorem mem_subtermACNames_iff {f : String} :
    f ∈ subtermACNames sig ↔ ∃ s ∈ sig.flat, s.name = f := by
  simp only [subtermACNames, Signature.flat, Signature.sums, List.mem_append, List.mem_map]
  cases sig.multiset <;> cases sig.xor <;> cases sig.dh <;>
    simp [unionSym, xorSym, multSym, or_left_comm, or_comm, or_assoc] <;> grind

theorem flatPure_syms : SumSyms sig.flatPure where
  name_inj := by
    intro s hs s' hs' he
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hs
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hs'
    simp only [pureAC] at he ⊢
    rw [he]
  unit_ne := by
    intro s hs s' _
    obtain ⟨a, -, rfl⟩ := List.mem_map.1 hs
    simp [pureAC]
  bot_ne := by
    intro s hs
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hs
    exact h.norm.syms.bot_ne a ha

theorem sumOf_flatPure_iff {f : String} :
    (sumOf sig.flatPure f).isSome ↔ (sumOf sig.flat f).isSome := by
  cases h1 : sumOf sig.flatPure f with
  | none =>
    have hn : sumOf sig.flat f = none := sumOf_none.2 fun s hs he =>
      sumOf_none.1 h1 (pureAC s) (List.mem_map_of_mem hs) he
    simp [hn]
  | some sp =>
    obtain ⟨hsp, rfl⟩ := sumOf_some h1
    obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hsp
    simp [h.norm.syms.sumOf_name hs, pureAC]

theorem sumOf_flatPure_none_iff {f : String} :
    sumOf sig.flatPure f = none ↔ sumOf sig.flat f = none := by
  have := h.sumOf_flatPure_iff (f := f)
  cases h1 : sumOf sig.flatPure f <;> cases h2 : sumOf sig.flat f <;> simp [h1, h2] at this ⊢

theorem sumOf_flatPure_of_flat {s : ACSym} (hs : s ∈ sig.flat) :
    sumOf sig.flatPure s.name = some (pureAC s) :=
  h.flatPure_syms.sumOf_name (List.mem_map_of_mem hs)

theorem sumOf_flat_of_flatPure {sp : ACSym} (hsp : sp ∈ sig.flatPure) :
    ∃ s ∈ sig.flat, sp = pureAC s := by
  obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hsp
  exact ⟨s, hs, rfl⟩

theorem flat_unit_not_flat {s : ACSym} (hs : s ∈ sig.flat) {un : String} (hu : s.unit = some un) :
    sumOf sig.flatPure un = none := by
  rw [h.sumOf_flatPure_none_iff]
  exact sumOf_none.2 fun s' hs' he => h.norm.syms.unit_ne s hs s' hs' (he ▸ hu)

theorem flat_unit_ne_em {s : ACSym} (hs : s ∈ sig.flat) {un : String} (hu : s.unit = some un)
    (hdh : sig.dh = true) (hbp : sig.bp = true) : un ≠ "em" := by
  rcases Signature.mem_flat.1 hs with hs' | ⟨-, rfl⟩
  · exact fun he => (h.norm.apart s hs').2 un hu
      (he ▸ Signature.mem_builtinSyms.2 (.inr ⟨hdh, hbp, by simp [Signature.bpSyms]⟩))
  · simp [multSym] at hu

theorem em_not_flat (hdh : sig.dh = true) (hbp : sig.bp = true) : sumOf sig.flatPure "em" = none := by
  rw [h.sumOf_flatPure_none_iff]
  refine sumOf_none.2 fun s hs hn => ?_
  rcases Signature.mem_flat.1 hs with hs | ⟨-, rfl⟩
  · exact (h.norm.apart s hs).1 (hn ▸ Signature.mem_builtinSyms.2 (.inr ⟨hdh, hbp, by simp [Signature.bpSyms]⟩))
  · simp [multSym] at hn

theorem dh_nonFlat_not_flat (hdh : sig.dh = true) {f : String} (hf : f ∈ ["exp", "inv", "one", "DH_neutral"]) :
    sumOf sig.flatPure f = none := by
  rw [h.sumOf_flatPure_none_iff]
  refine sumOf_none.2 fun s hs hn => ?_
  rcases Signature.mem_flat.1 hs with hs | ⟨-, rfl⟩
  · have : f ∈ Signature.dhSyms := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl <;> decide
    exact (h.norm.apart s hs).1 (hn ▸ Signature.mem_builtinSyms.2 (.inl ⟨hdh, this⟩))
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl <;> simp [multSym] at hn

theorem pmult_not_flat (hdh : sig.dh = true) (hbp : sig.bp = true) : sumOf sig.flatPure "pmult" = none := by
  rw [h.sumOf_flatPure_none_iff]
  refine sumOf_none.2 fun s hs hn => ?_
  rcases Signature.mem_flat.1 hs with hs | ⟨-, rfl⟩
  · exact (h.norm.apart s hs).1 (hn ▸ Signature.mem_builtinSyms.2 (.inr ⟨hdh, hbp, by simp [Signature.bpSyms]⟩))
  · simp [multSym] at hn

theorem not_normSym_not_flat {f : String} (hf : f ∉ sig.normSyms) : sumOf sig.flatPure f = none := by
  rw [h.sumOf_flatPure_none_iff]
  refine sumOf_none.2 fun s hs hn => hf ?_
  rcases Signature.mem_flat.1 hs with hs' | ⟨hdh, rfl⟩
  · exact List.mem_append_left _ (List.mem_map.2 ⟨s, hs', hn⟩)
  · exact List.mem_append_right _ (Signature.mem_builtinSyms.2 (.inl ⟨hdh, by rw [← hn]; decide⟩))

theorem not_normSym_ne_em {f : String} (hf : f ∉ sig.normSyms) (hdh : sig.dh = true) (hbp : sig.bp = true) :
    f ≠ "em" := fun he =>
  hf (List.mem_append_right _ (Signature.mem_builtinSyms.2 (.inr ⟨hdh, hbp, by rw [he]; simp [Signature.bpSyms]⟩)))

theorem eqAll {FN PN : Type} [DecidableEq FN] [DecidableEq PN] {a b : Msg FN PN} :
    Semantics.EqE sig.equations a b ↔ Tamarin.EqE sig.allEquations a b :=
  (eqE_iff _).trans (eqE_all h.nat h.derived)

theorem eqAll_of_eqAC {FN PN : Type} [DecidableEq FN] [DecidableEq PN] {a b : Msg FN PN}
    (he : Semantics.EqE sig.acEquations a b) : Tamarin.EqE sig.allEquations a b :=
  h.eqAll.1 (EqE.mono (fun _ => Signature.acEquations_sub) he)

theorem sumBinary {FN PN : Type} {t : Msg FN PN} (ht : t.Built sig) : t.SumBinary sig.flat := by
  induction ht with
  | fresh n => exact .fresh n
  | pub p => exact .pub p
  | app f args hf _ ih =>
    exact .app f args (fun s hs hn => h.flatArity s hs _ (by rw [hn]; exact hf)) ih
  | nat t hn _ => rw [h.nat] at hn; cases hn

theorem sumBinary_pure_iff {FN PN : Type} [DecidableEq FN] [DecidableEq PN] {t : Msg FN PN} :
    t.SumBinary sig.flatPure ↔ t.SumBinary sig.flat := by
  induction t using Msg.ind with
  | hfresh _ => exact ⟨fun _ => .fresh _, fun _ => .fresh _⟩
  | hpub _ => exact ⟨fun _ => .pub _, fun _ => .pub _⟩
  | happ f args ih =>
    simp only [sumBinary_app_iff]
    refine and_congr ⟨fun h1 s hs hn => h1 (pureAC s) (List.mem_map_of_mem hs) hn,
      fun h1 sp hsp hn => by obtain ⟨s, hs, rfl⟩ := h.sumOf_flat_of_flatPure hsp; exact h1 s hs hn⟩
      ⟨fun h2 a ha => (ih a ha).1 (h2 a ha), fun h2 a ha => (ih a ha).2 (h2 a ha)⟩

theorem sumBinary_iff {FN PN : Type} [DecidableEq FN] [DecidableEq PN] {a b : Msg FN PN}
    (he : Semantics.EqE sig.acEquations a b) :
    a.SumBinary sig.flat ↔ b.SumBinary sig.flat := by
  induction he with
  | refl => exact Iff.rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | cong f pre post _ ih =>
    simp only [sumBinary_app_iff, List.length_append, List.length_cons]
    refine and_congr Iff.rfl ⟨fun hall x hx => ?_, fun hall x hx => ?_⟩
    · rcases List.mem_append.1 hx with hx | hx
      · exact hall x (by simp [hx])
      · rcases List.mem_cons.1 hx with rfl | hx
        · exact ih.1 (hall _ (by simp))
        · exact hall x (by simp [hx])
    · rcases List.mem_append.1 hx with hx | hx
      · exact hall x (by simp [hx])
      · rcases List.mem_cons.1 hx with rfl | hx
        · exact ih.2 (hall _ (by simp))
        · exact hall x (by simp [hx])
  | @inst e he θ =>
    have hac : ∀ f : String, e ∈ acEqs f → ((e.lhs.inst θ).SumBinary sig.flat ↔ (e.rhs.inst θ).SumBinary sig.flat) := by
      intro f hfe
      have e' : acEqs f = [⟨.app f [.var 0, .app f [.var 1, .var 2]], .app f [.app f [.var 0, .var 1], .var 2]⟩,
          ⟨.app f [.var 0, .var 1], .app f [.var 1, .var 0]⟩] := rfl
      rw [e'] at hfe
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hfe
      rcases hfe with rfl | rfl
      · simp only [EquationTerm.inst_var, EquationTerm.inst_app, List.map_cons, List.map_nil,
          sumBinary_app_iff, List.length_cons, List.length_nil, List.mem_cons, List.not_mem_nil,
          or_false, forall_eq_or_imp, forall_eq]
        grind
      · simp only [EquationTerm.inst_var, EquationTerm.inst_app, List.map_cons, List.map_nil,
          sumBinary_app_iff, List.length_cons, List.length_nil, List.mem_cons, List.not_mem_nil,
          or_false, forall_eq_or_imp, forall_eq]
        grind
    rcases TamarinDyLean.mem_acEquations.1 he with ⟨-, hfe⟩ | ⟨-, hfe⟩ | ⟨-, hfe⟩ | ⟨-, -, hfe⟩ | ⟨hn, -⟩ | ⟨s, -, hfe⟩
    · exact hac "union" hfe
    · exact hac "xor" hfe
    · exact hac "mult" hfe
    · obtain rfl := List.mem_singleton.mp hfe
      change (EquationTerm.inst θ (.app "em" [.var 3, .var 4])).SumBinary sig.flat ↔
        (EquationTerm.inst θ (.app "em" [.var 4, .var 3])).SumBinary sig.flat
      simp only [EquationTerm.inst_var, EquationTerm.inst_app, List.map_cons, List.map_nil,
        sumBinary_app_iff, List.length_cons, List.length_nil, List.mem_cons, List.not_mem_nil,
        or_false, forall_eq_or_imp, forall_eq]
      grind
    · rw [h.nat] at hn; cases hn
    · exact hac s.name hfe

end SubtermSig

end Sig

/-! ## Pure AC+C(`em`) values and canonical representatives -/

section Values

variable {FN PN : Type} [DecidableEq FN] [DecidableEq PN]
variable [Bytes.Def] [Bytes.Has AppF]
variable [Bytes.Has Literal.BytesPart.Functor] [Bytes.Has Random.BytesPart.Functor]
variable {sig : Signature} {fv' : FN → Bytes} {pv' : PN → Bytes}

theorem pureAC_norm (s : ACSym) (l : List Bytes) : (pureAC s).norm l = l.mergeSort ule := rfl

private theorem ule_refl (a : Bytes) : ule a a = true := by
  have h : compare a a = .eq := Std.ReflCmp.compare_self
  simp [ule, h]

private theorem ule_other {a b : Bytes} (h : ¬ ule a b = true) : ule b a = true := by
  have ht := ule_total a b
  have hf : ule a b = false := Bool.eq_false_iff.2 h
  rw [hf, Bool.false_or] at ht
  exact ht

/-- Two sorted permutations under `ule` are equal. -/
theorem eq_of_sorted_perm : ∀ {l1 l2 : List Bytes},
    l1.Pairwise (fun a b => ule a b = true) →
    l2.Pairwise (fun a b => ule a b = true) → l1.Perm l2 → l1 = l2
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, _, hp => nomatch (List.perm_nil.1 hp.symm)
  | _ :: _, [], _, _, hp => nomatch (List.perm_nil.1 hp)
  | a :: l1, b :: l2, h1, h2, hp => by
    have hab : a = b := by
      by_cases h : a = b
      · exact h
      · have ha : a ∈ b :: l2 := hp.mem_iff.1 (by simp)
        have hb : b ∈ a :: l1 := hp.mem_iff.2 (by simp)
        rcases List.mem_cons.1 ha with rfl | ha'
        · exact absurd rfl h
        · rcases List.mem_cons.1 hb with rfl | hb'
          · exact absurd rfl h
          · exact ule_antisymm a b ((List.pairwise_cons.1 h1).1 b hb') ((List.pairwise_cons.1 h2).1 a ha')
    subst hab
    rw [eq_of_sorted_perm (List.pairwise_cons.1 h1).2 (List.pairwise_cons.1 h2).2 hp.cons_inv]

/-- A sorted list is a sublist of the sorted list of its elements and others. -/
theorem sublist_of_sorted_perm : ∀ {L A B : List Bytes}, L.Pairwise (fun a b => ule a b = true) →
    A.Pairwise (fun a b => ule a b = true) → L.Perm (A ++ B) → A.Sublist L
  | [], A, B, _, _, hp => by
    have hnil : A ++ B = [] := List.perm_nil.1 hp.symm
    rw [(List.append_eq_nil_iff.1 hnil).1]
    exact List.Sublist.refl _
  | _ :: _, [], _, _, _, _ => List.nil_sublist _
  | l :: L, a :: A, B, hL, hA, hp => by
    by_cases hal : a = l
    · subst hal
      exact (sublist_of_sorted_perm (List.pairwise_cons.1 hL).2 (List.pairwise_cons.1 hA).2
        (List.Perm.cons_inv hp)).cons_cons a
    · have hl : l ∈ B := by
        have hmem : l ∈ a :: A ++ B := hp.mem_iff.1 (by simp)
        rcases List.mem_append.1 hmem with hm | hm
        · exfalso
          rcases List.mem_cons.1 hm with rfl | hm
          · exact hal rfl
          · have h1 : ule a l = true := (List.pairwise_cons.1 hA).1 l hm
            have ha : a ∈ l :: L := hp.mem_iff.2 (by simp)
            rcases List.mem_cons.1 ha with rfl | ha
            · exact hal rfl
            · exact hal (ule_antisymm a l h1 ((List.pairwise_cons.1 hL).1 a ha))
        · exact hm
      obtain ⟨B1, B2, rfl⟩ := List.append_of_mem hl
      have hp' : (l :: L).Perm (l :: (a :: A ++ (B1 ++ B2))) := by
        refine hp.trans ?_
        rw [← List.append_assoc]
        exact List.perm_middle.trans (by rw [List.append_assoc])
      exact (sublist_of_sorted_perm (List.pairwise_cons.1 hL).2 hA hp'.cons_inv).cons l

/-- The pure AC+C(`em`) value of a message: flattens and sorts every AC symbol in `sig.flat`
    (without cancelling or dropping units) and sorts the two arguments of `em` (when
    `sig.dh && sig.bp`), without applying any rewrite rules. -/
def acVal (sig : Signature) (fv' : FN → Bytes) (pv' : PN → Bytes) : Msg FN PN → Bytes
  | .fresh n => fv' n
  | .pub p => pv' p
  | .app f args =>
    let bs := args.map (acVal sig fv' pv')
    match sumOf sig.flatPure f with
    | some s => mkAC s bs
    | none =>
      if sig.dh && sig.bp && f == "em" then
        match bs with
        | [a, b] => if ule a b then node "em" [a, b] else node "em" [b, a]
        | _ => node f bs
      else node f bs

/-- Every `em(p, q)` subterm of a message has its arguments sorted by `ule` (when `sig.dh && sig.bp`). -/
inductive EmSorted (sig : Signature) (S : List ACSym) (fv' : FN → Bytes) (pv' : PN → Bytes) : Msg FN PN → Prop
  | fresh (n : FN) : EmSorted sig S fv' pv' (.fresh n)
  | pub (p : PN) : EmSorted sig S fv' pv' (.pub p)
  | app (f : String) (args : List (Msg FN PN)) :
      (∀ p q, sig.dh = true → sig.bp = true → f = "em" → args = [p, q] →
        ule (p.embedS S fv' pv') (q.embedS S fv' pv') = true) →
      (∀ a ∈ args, EmSorted sig S fv' pv' a) → EmSorted sig S fv' pv' (.app f args)

theorem EmSorted.sub {S : List ACSym} {u t : Msg FN PN} (hsub : Tamarin.Sub u t)
    (he : EmSorted sig S fv' pv' t) : EmSorted sig S fv' pv' u := by
  induction hsub with
  | refl => exact he
  | arg ha _ ih =>
    cases he with
    | app _ _ _ hall => exact ih (hall _ ha)

theorem EmSorted.nest {S : List ACSym} {s : ACSym} (hne : sig.dh = true → sig.bp = true → s.name ≠ "em")
    (hu : ∀ e, s.unit = some e → sig.dh = true → sig.bp = true → e ≠ "em") :
    ∀ {L : List (Msg FN PN)}, (∀ x ∈ L, EmSorted sig S fv' pv' x) → EmSorted sig S fv' pv' (Tamarin.nest s L)
  | [], _ => by
    unfold Tamarin.nest
    cases hsu : s.unit with
    | none => exact .app s.name [] (fun _ _ _ _ _ he => by simp at he) (by simp)
    | some e => exact .app e [] (fun _ _ _ _ _ he => by simp at he) (by simp)
  | [x], hL => hL x (by simp)
  | x :: y :: r, hL =>
    .app s.name [x, Tamarin.nest s (y :: r)]
      (fun _ _ hdh hbp hf _ => absurd hf (hne hdh hbp))
      (fun a ha => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl
        · exact hL a (by simp)
        · exact EmSorted.nest hne hu (fun z hz => hL z (by simp [hz])))

theorem acVal_app_sum (h : SubtermSig sig) {s : ACSym} (hs : s ∈ sig.flat) (args : List (Msg FN PN)) :
    acVal sig fv' pv' (.app s.name args) = mkAC (pureAC s) (args.map (acVal sig fv' pv')) := by
  simp only [acVal, h.sumOf_flatPure_of_flat hs]

theorem acVal_app_em (h : SubtermSig sig) (hdh : sig.dh = true) (hbp : sig.bp = true) (a b : Msg FN PN) :
    acVal sig fv' pv' (.app "em" [a, b]) =
      if ule (acVal sig fv' pv' a) (acVal sig fv' pv' b) then
        node "em" [acVal sig fv' pv' a, acVal sig fv' pv' b]
      else node "em" [acVal sig fv' pv' b, acVal sig fv' pv' a] := by
  simp only [acVal, h.em_not_flat hdh hbp, hdh, hbp, Bool.true_and, beq_self_eq_true, ↓reduceIte,
    List.map_cons, List.map_nil]

theorem acVal_app_other (h : SubtermSig sig) {f : String} (hf : sumOf sig.flat f = none)
    (hem : sig.dh = true → sig.bp = true → f ≠ "em") (args : List (Msg FN PN)) :
    acVal sig fv' pv' (.app f args) = node f (args.map (acVal sig fv' pv')) := by
  have hfp := h.sumOf_flatPure_none_iff.2 hf
  simp only [acVal, hfp]
  cases hdh : sig.dh <;> cases hbp : sig.bp <;> simp
  exact fun he => absurd he (hem hdh hbp)

/-- `nest (pureAC s) L = nest s L` for any nonempty list `L`. -/
theorem nest_pureAC_eq {s : ACSym} : ∀ {L : List (Msg FN PN)}, L ≠ [] → nest (pureAC s) L = nest s L
  | [], h => absurd rfl h
  | [_], _ => rfl
  | x :: y :: r, _ => by
    simp only [nest]
    rw [nest_pureAC_eq (L := y :: r) (by simp)]
    rfl

/-- On a message canonical for `sig.flat`, `embedS` agrees for `sig.flatPure` and `sig.flat`,
    and the message is also canonical for `sig.flatPure`. -/
theorem canonical_to_flatPure (hd : AtomEmbedding fv' pv') (h : SubtermSig sig) :
    ∀ {c : Msg FN PN}, Canonical sig.flat fv' pv' c →
      Canonical sig.flatPure fv' pv' c ∧
      c.embedS sig.flatPure fv' pv' = c.embedS sig.flat fv' pv' := by
  intro c hc
  induction hc with
  | fresh n => exact ⟨.fresh n, by simp [Term.embedS]⟩
  | pub p => exact ⟨.pub p, by simp [Term.embedS]⟩
  | app f args hf hargs ih =>
    have hfp := h.sumOf_flatPure_none_iff.2 hf
    have heq : args.map (Term.embedS sig.flatPure fv' pv') = args.map (Term.embedS sig.flat fv' pv') :=
      List.map_congr_left fun a ha => (ih a ha).2
    refine ⟨.app f args hfp (fun a ha => (ih a ha).1), ?_⟩
    rw [embedS_app hfp, embedS_app hf, heq]
  | sum s L hs hl hne hcL heL hoL ih =>
    have hsp : pureAC s ∈ sig.flatPure := List.mem_map_of_mem hs
    have heqL : L.map (Term.embedS sig.flatPure fv' pv') = L.map (Term.embedS sig.flat fv' pv') :=
      List.map_congr_left fun x hx => (ih x hx).2
    have hord : (pureAC s).Ordered (L.map (Term.embedS sig.flatPure fv' pv')) := by
      rw [heqL]
      unfold ACSym.Ordered at hoL ⊢
      simp only [pureAC, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
      by_cases hu : s.unit.isSome = true
      · simp only [hu, ↓reduceIte] at hoL
        exact hoL.imp fun hlt => by simp [ule, hlt]
      · simp only [hu, Bool.false_eq_true, ↓reduceIte] at hoL
        exact hoL
    rcases L with _ | ⟨x, _ | ⟨y, r⟩⟩
    · have hu : s.unit = none := by
        cases hsu : s.unit with
        | none => rfl
        | some e => exact absurd rfl (hne (by simp [hsu]))
      have hnest : (nest s [] : Msg FN PN) = nest (pureAC s) [] := by simp [nest, hu, pureAC]
      rw [hnest]
      refine ⟨.sum (pureAC s) [] hsp (by simp) (by simp [pureAC]) (by simp) (by simp) (by simp [ACSym.Ordered, pureAC]), ?_⟩
      rw [← hnest]
      rw [embedS_nest_node hd h.norm.syms hs heL hl hne]
      rw [hnest, embedS_nest_node hd h.flatPure_syms hsp (by simp) (by simp) (by simp [pureAC])]
      simp [pureAC]
    · exact absurd rfl hl
    · have hnest : nest s (x :: y :: r) = nest (pureAC s) (x :: y :: r) := (nest_pureAC_eq (by simp)).symm
      have heLP : ∀ a ∈ x :: y :: r, a.IsElem (pureAC s) := fun a ha =>
        ⟨(heL a ha).1, by cases a with | app _ args' => cases args' <;> simp [Term.isUnit, pureAC] | _ => simp [Term.isUnit, pureAC]⟩
      rw [hnest]
      refine ⟨.sum (pureAC s) (x :: y :: r) hsp hl (by simp [pureAC]) (fun a ha => (ih a ha).1) heLP hord, ?_⟩
      rw [embedS_nest_node hd h.flatPure_syms hsp heLP hl (by simp [pureAC]), ← hnest,
        embedS_nest_node hd h.norm.syms hs heL hl hne, heqL]
      rfl

/-- `BPC` implies `EmSorted` on canonical messages. -/
theorem emSorted_of_nf (hd : AtomEmbedding fv' pv') (h : SubtermSig sig) :
    ∀ {c : Msg FN PN}, Canonical sig.flat fv' pv' c → NF sig (c.embedS sig.flat fv' pv') →
      EmSorted sig sig.flat fv' pv' c := by
  intro c hc
  induction hc with
  | fresh n => intro _; exact .fresh n
  | pub p => intro _; exact .pub p
  | app f args hf hargs ih =>
    intro hnf
    rw [embedS_app hf] at hnf
    refine .app f args (fun p q hdh hbp hfem hargs_eq => ?_) (fun a ha => ?_)
    · subst hfem hargs_eq
      have hb := (BPC_node_iff.1 (hnf.2 hdh hbp)).1.2 _ _ rfl rfl
      exact hb.2.2
    · exact ih a ha ⟨fun hdh => (DHC_node_iff.1 (hnf.1 hdh)).2 _ (List.mem_map_of_mem ha),
        fun hdh hbp => (BPC_node_iff.1 (hnf.2 hdh hbp)).2 _ (List.mem_map_of_mem ha)⟩
  | sum s L hs hl hne hcL heL hoL ih =>
    intro hnf
    rw [embedS_nest_node hd h.norm.syms hs heL hl hne] at hnf
    refine EmSorted.nest ?_ ?_ fun a ha => ih a ha
      ⟨fun hdh => (DHC_node_iff.1 (hnf.1 hdh)).2 _ (List.mem_map_of_mem ha),
       fun hdh hbp => (BPC_node_iff.1 (hnf.2 hdh hbp)).2 _ (List.mem_map_of_mem ha)⟩
    · intro hdh hbp he
      exact sumOf_none.1 (h.em_not_flat hdh hbp) (pureAC s) (List.mem_map_of_mem hs) he
    · intro e hue hdh hbp he
      exact h.flat_unit_ne_em hs hue hdh hbp he

/-- Every `EmSorted` message for `sig.flat` is `EmSorted` for `sig.flatPure` when `Canonical sig.flat`. -/
theorem emSorted_to_flatPure (hd : AtomEmbedding fv' pv') (h : SubtermSig sig)
    {c : Msg FN PN} (hc : Canonical sig.flat fv' pv' c) (he : EmSorted sig sig.flat fv' pv' c) :
    EmSorted sig sig.flatPure fv' pv' c := by
  induction he with
  | fresh n => exact .fresh n
  | pub p => exact .pub p
  | app f args hem hall ih =>
    refine .app f args (fun p q hdh hbp hfem hargs_eq => ?_) (fun a ha => ?_)
    · subst hfem hargs_eq
      have hsubp : Canonical sig.flat fv' pv' p := hc.sub (.arg (by simp) (.refl _))
      have hsubq : Canonical sig.flat fv' pv' q := hc.sub (.arg (by simp) (.refl _))
      rw [(canonical_to_flatPure hd h hsubp).2, (canonical_to_flatPure hd h hsubq).2]
      exact hem p q hdh hbp rfl rfl
    · exact ih a ha (hc.sub (.arg ha (.refl _)))

/-- On a message canonical for `sig.flatPure` and `EmSorted`, `acVal` equals `embedS`. -/
theorem acVal_canonicalPure (hd : AtomEmbedding fv' pv') (h : SubtermSig sig) :
    ∀ {c : Msg FN PN}, Canonical sig.flatPure fv' pv' c → EmSorted sig sig.flatPure fv' pv' c →
      acVal sig fv' pv' c = c.embedS sig.flatPure fv' pv' := by
  intro c hc
  induction hc with
  | fresh n => intro _; simp [acVal, Term.embedS]
  | pub p => intro _; simp [acVal, Term.embedS]
  | app f args hf hargs ih =>
    intro hem
    have hemArgs : ∀ a ∈ args, EmSorted sig sig.flatPure fv' pv' a := by
      cases hem with | app _ _ _ ha => exact ha
    have hmap : args.map (acVal sig fv' pv') = args.map (Term.embedS sig.flatPure fv' pv') :=
      List.map_congr_left fun a ha => ih a ha (hemArgs a ha)
    rw [embedS_app hf]
    by_cases hbe : sig.dh = true ∧ sig.bp = true ∧ f = "em"
    · obtain ⟨hdh, hbp, rfl⟩ := hbe
      cases args with
      | nil => simp [acVal, hf, hdh, hbp]
      | cons p r =>
        cases r with
        | nil => simp [acVal, hf, hdh, hbp, hmap]
        | cons q r' =>
          cases r' with
          | nil =>
            rw [acVal_app_em h hdh hbp]
            have hp := ih p (by simp) (hemArgs p (by simp))
            have hq := ih q (by simp) (hemArgs q (by simp))
            rw [hp, hq]
            cases hem with
            | app _ _ hle _ =>
              rw [hle p q hdh hbp rfl rfl]
              simp
          | cons _ _ => simp [acVal, hf, hdh, hbp, hmap]
    · have hem' : sig.dh = true → sig.bp = true → f ≠ "em" := fun hdh hbp he => hbe ⟨hdh, hbp, he⟩
      rw [acVal_app_other h (h.sumOf_flatPure_none_iff.1 hf) hem', hmap]
  | sum sp L hsp hl hne hcL heL hoL ih =>
    intro hem
    obtain ⟨s, hs, rfl⟩ := h.sumOf_flat_of_flatPure hsp
    have hspS := h.flatPure_syms
    have hord : (L.map (Term.embedS sig.flatPure fv' pv')).Pairwise (fun a b => ule a b = true) := by
      simpa [ACSym.Ordered, pureAC] using hoL
    have hrec : ∀ {K : List (Msg FN PN)}, K.length ≠ 1 →
        (∀ a ∈ K, Canonical sig.flatPure fv' pv' a) →
        (∀ a ∈ K, a.IsElem (pureAC s)) →
        (∀ a ∈ K, acVal sig fv' pv' a = a.embedS sig.flatPure fv' pv') →
        (K.map (Term.embedS sig.flatPure fv' pv')).Pairwise (fun a b => ule a b = true) →
        acVal sig fv' pv' (nest (pureAC s) K) = node s.name (K.map (Term.embedS sig.flatPure fv' pv')) := by
      intro K
      induction K with
      | nil =>
        intro _ _ _ _ _
        simp [nest, pureAC, acVal, h.sumOf_flatPure_of_flat hs, mkAC_eq_ofElems, ACSym.norm, ACSym.ofElems]
      | cons a K ihK =>
        intro hlen hcK heK hvK hoK
        rcases K with _ | ⟨b, K'⟩
        · exact absurd rfl hlen
        · have hne' : (b :: K') ≠ [] := by simp
          rw [nest_cons (pureAC s) hne', show (pureAC s).name = s.name from rfl, acVal_app_sum h hs]
          simp only [List.map_cons, List.map_nil]
          have hva : acVal sig fv' pv' a = a.embedS sig.flatPure fv' pv' := hvK a (by simp)
          have hvb : acArgs (pureAC s) (acVal sig fv' pv' (nest (pureAC s) (b :: K'))) =
              (b :: K').map (Term.embedS sig.flatPure fv' pv') := by
            rcases K' with _ | ⟨c, K''⟩
            · simp only [nest, List.map_cons, List.map_nil]
              rw [hvK b (by simp)]
              exact acArgs_embedS_of_isElem hd hspS hsp (heK b (by simp))
            · rw [ihK (by simp) (fun z hz => hcK z (by simp [hz])) (fun z hz => heK z (by simp [hz]))
                (fun z hz => hvK z (by simp [hz])) (List.pairwise_cons.1 hoK).2]
              exact acArgs_sum (pureAC s) _
          rw [mkAC_eq_ofElems]
          simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, hva,
            acArgs_embedS_of_isElem hd hspS hsp (heK a (by simp)), hvb, List.singleton_append]
          rw [← List.map_cons (f := Term.embedS sig.flatPure fv' pv')]
          have hnorm : (pureAC s).norm ((a :: b :: K').map (Term.embedS sig.flatPure fv' pv')) =
              ((a :: b :: K').map (Term.embedS sig.flatPure fv' pv')).mergeSort ule := rfl
          rw [hnorm]
          have hsort : ((a :: b :: K').map (Term.embedS sig.flatPure fv' pv')).mergeSort ule =
              (a :: b :: K').map (Term.embedS sig.flatPure fv' pv') :=
            eq_of_sorted_perm (List.pairwise_mergeSort ule_trans ule_total _) hoK (List.mergeSort_perm _ _)
          rw [hsort]
          exact ACSym.ofElems_cons_cons ..
    have hvL : ∀ a ∈ L, acVal sig fv' pv' a = a.embedS sig.flatPure fv' pv' := fun a ha =>
      ih a ha (hem.sub (sub_of_mem_nestElems (s := pureAC s) (by rw [nestElems_nest heL]; exact ha)))
    rw [embedS_nest_node hd hspS hsp heL hl hne]
    exact hrec hl hcL heL hvL hord

/-- The AC-value of a canonical message for `sig.flat` with `NF sig` is its value. -/
theorem acVal_canonical (hd : AtomEmbedding fv' pv') (h : SubtermSig sig) {c : Msg FN PN}
    (hc : Canonical sig.flat fv' pv' c) (hnf : NF sig (c.embedS sig.flat fv' pv')) :
    acVal sig fv' pv' c = c.embedS sig.flat fv' pv' := by
  have ⟨hcp, heq⟩ := canonical_to_flatPure hd h hc
  have hem := emSorted_to_flatPure hd h hc (emSorted_of_nf hd h hc hnf)
  rw [acVal_canonicalPure hd h hcp hem, heq]

/-- Every message has an AC+C(`em`)-canonical representative with the same `acVal`; if it is
    `SumBinary`, the representative is `SumBinary` and equal modulo `sig.acEquations`. -/
theorem exists_acCanonical (hd : AtomEmbedding fv' pv') (h : SubtermSig sig) (t : Msg FN PN) :
    ∃ c, Canonical sig.flatPure fv' pv' c ∧ EmSorted sig sig.flatPure fv' pv' c ∧
      acVal sig fv' pv' t = c.embedS sig.flatPure fv' pv' ∧
      (t.SumBinary sig.flat → c.SumBinary sig.flat ∧ Semantics.EqE sig.acEquations t c) := by
  classical
  have hS := h.flatPure_syms
  induction t using Msg.ind with
  | hfresh n => exact ⟨.fresh n, .fresh n, .fresh n, by simp [acVal, Term.embedS], fun _ => ⟨.fresh n, .refl _⟩⟩
  | hpub p => exact ⟨.pub p, .pub p, .pub p, by simp [acVal, Term.embedS], fun _ => ⟨.pub p, .refl _⟩⟩
  | happ f args ih =>
    let ca : Msg FN PN → Msg FN PN := fun a =>
      if ha : a ∈ args then (ih a ha).choose else a
    have hca : ∀ a (ha : a ∈ args),
        Canonical sig.flatPure fv' pv' (ca a) ∧
        EmSorted sig sig.flatPure fv' pv' (ca a) ∧
        acVal sig fv' pv' a = (ca a).embedS sig.flatPure fv' pv' ∧
        (a.SumBinary sig.flat → (ca a).SumBinary sig.flat ∧ Semantics.EqE sig.acEquations a (ca a)) := by
      intro a ha
      simpa only [ca, dif_pos ha] using (ih a ha).choose_spec
    cases hfp : sumOf sig.flatPure f with
    | some sp =>
      obtain ⟨s, hs, rfl⟩ := h.sumOf_flat_of_flatPure (sumOf_some hfp).1
      obtain rfl : s.name = f := (sumOf_some hfp).2
      let L0 : List (Msg FN PN) := (args.map ca).flatMap (nestElems (pureAC s))
      let leM : Msg FN PN → Msg FN PN → Bool := fun x y =>
        ule (x.embedS sig.flatPure fv' pv') (y.embedS sig.flatPure fv' pv')
      let L : List (Msg FN PN) := L0.mergeSort leM
      have hpL : L.Perm L0 := List.mergeSort_perm L0 leM
      have hspecL0 : ∀ x ∈ L0, Canonical sig.flatPure fv' pv' x ∧
          EmSorted sig sig.flatPure fv' pv' x ∧ x.IsElem (pureAC s) := by
        intro x hx
        obtain ⟨y, hy, hxy⟩ := List.mem_flatMap.1 hx
        obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hy
        obtain ⟨hc', he', -, -⟩ := hca a ha
        have hns := hc'.nestElems_spec hS (List.mem_map_of_mem hs)
        exact ⟨hns.1 x hxy, he'.sub (sub_of_mem_nestElems hxy), hns.2.1 x hxy⟩
      have hspecL : ∀ x ∈ L, Canonical sig.flatPure fv' pv' x ∧
          EmSorted sig sig.flatPure fv' pv' x ∧ x.IsElem (pureAC s) :=
        fun x hx => hspecL0 x (hpL.mem_iff.1 hx)
      have hordL : (L.map (Term.embedS sig.flatPure fv' pv')).Pairwise (fun a b => ule a b = true) := by
        have hpw : L.Pairwise (fun x y => leM x y = true) :=
          List.pairwise_mergeSort (le := leM) (fun a b c h1 h2 => ule_trans _ _ _ h1 h2)
            (fun a b => ule_total _ _) L0
        exact List.pairwise_map.2 hpw
      have hcan : Canonical sig.flatPure fv' pv' (nest (pureAC s) L) := by
        rcases hL : L with _ | ⟨x, _ | ⟨y, r⟩⟩
        · exact .sum (pureAC s) [] (List.mem_map_of_mem hs) (by simp) (by simp [pureAC])
            (by simp) (by simp) (by simp [ACSym.Ordered, pureAC])
        · exact (hspecL x (by rw [hL]; simp)).1
        · exact .sum (pureAC s) (x :: y :: r) (List.mem_map_of_mem hs) (by simp) (by simp [pureAC])
            (fun a ha => (hspecL a (by rw [hL]; exact ha)).1)
            (fun a ha => (hspecL a (by rw [hL]; exact ha)).2.2)
            (by rw [← hL]; simpa [ACSym.Ordered, pureAC] using hordL)
      have hem : EmSorted sig sig.flatPure fv' pv' (nest (pureAC s) L) :=
        EmSorted.nest (fun hdh hbp he => sumOf_none.1 (h.em_not_flat hdh hbp) (pureAC s) (List.mem_map_of_mem hs) he)
          (by simp [pureAC]) (fun x hx => (hspecL x hx).2.1)
      have hval : acVal sig fv' pv' (.app s.name args) = (nest (pureAC s) L).embedS sig.flatPure fv' pv' := by
        rw [acVal_app_sum h hs, mkAC_eq_ofElems]
        have hflat_eq : (args.map (acVal sig fv' pv')).flatMap (acArgs (pureAC s)) =
            L0.map (Term.embedS sig.flatPure fv' pv') := by
          simp only [L0, List.map_flatMap, List.flatMap_map]
          have hmap : args.map (fun a => acArgs (pureAC s) (acVal sig fv' pv' a)) =
              args.map (fun a => (nestElems (pureAC s) (ca a)).map (Term.embedS sig.flatPure fv' pv')) :=
            List.map_congr_left fun a ha => by
              rw [(hca a ha).2.2.1, (hca a ha).1.acArgs_embedS hd hS (List.mem_map_of_mem hs)]
          change (args.map (fun a => acArgs (pureAC s) (acVal sig fv' pv' a))).flatten =
            (args.map (fun a => (nestElems (pureAC s) (ca a)).map (Term.embedS sig.flatPure fv' pv'))).flatten
          rw [hmap]
        rw [hflat_eq]
        have hnorm : (pureAC s).norm (L0.map (Term.embedS sig.flatPure fv' pv')) =
            (L0.map (Term.embedS sig.flatPure fv' pv')).mergeSort ule := rfl
        rw [hnorm]
        have hsort : (L0.map (Term.embedS sig.flatPure fv' pv')).mergeSort ule =
            L.map (Term.embedS sig.flatPure fv' pv') :=
          eq_of_sorted_perm (List.pairwise_mergeSort ule_trans ule_total _) hordL
            ((List.mergeSort_perm _ _).trans (hpL.symm.map _))
        rw [hsort]
        exact (embedS_nest hd hS (List.mem_map_of_mem hs) (fun x hx => (hspecL x hx).2.2)).symm
      refine ⟨nest (pureAC s) L, hcan, hem, hval, fun hbin => ?_⟩
      obtain ⟨hlen, hargs⟩ := sumBinary_app_iff.1 hbin
      obtain ⟨a, b, rfl⟩ : ∃ a b, args = [a, b] := by
        match args, hlen s hs rfl with
        | [a, b], _ => exact ⟨a, b, rfl⟩
      obtain ⟨hba, hea⟩ := (hca a (by simp)).2.2.2 (hargs a (by simp))
      obtain ⟨hbb, heb⟩ := (hca b (by simp)).2.2.2 (hargs b (by simp))
      have hL0_eq : L0 = nestElems (pureAC s) (ca a) ++ nestElems (pureAC s) (ca b) := by
        simp [L0]
      have hnea : nestElems (pureAC s) (ca a) ≠ [] :=
        (h.sumBinary_pure_iff.2 hba).nestElems_ne_nil (List.mem_map_of_mem hs) rfl
      have hneb : nestElems (pureAC s) (ca b) ≠ [] :=
        (h.sumBinary_pure_iff.2 hbb).nestElems_ne_nil (List.mem_map_of_mem hs) rfl
      have hLne : L ≠ [] := fun he => by
        have hlen1 := hpL.length_eq
        rw [he, hL0_eq, List.length_append] at hlen1
        have hpos := List.length_pos_iff.2 hnea
        simp only [List.length_nil] at hlen1
        omega
      have hbinL : (nest (pureAC s) L).SumBinary sig.flat := by
        have hbinElems : ∀ x ∈ L, x.SumBinary sig.flat := fun x hx => by
          have hx0 := hpL.mem_iff.1 hx
          rw [hL0_eq] at hx0
          rcases List.mem_append.1 hx0 with h1 | h1
          · exact Term.SumBinary.sub (sub_of_mem_nestElems h1) hba
          · exact Term.SumBinary.sub (sub_of_mem_nestElems h1) hbb
        have go : ∀ {K : List (Msg FN PN)}, K ≠ [] → (∀ x ∈ K, x.SumBinary sig.flat) →
            (nest (pureAC s) K).SumBinary sig.flat := by
          intro K
          induction K with
          | nil => intro hne; exact absurd rfl hne
          | cons x K' ihK =>
            intro _ hK'
            rcases K' with _ | ⟨y, r⟩
            · exact hK' x (by simp)
            · rw [nest_cons (pureAC s) (by simp)]
              exact .app s.name [x, nest (pureAC s) (y :: r)] (fun _ _ _ => rfl) fun z hz => by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
                rcases hz with rfl | rfl
                · exact hK' z (by simp)
                · exact ihK (by simp) (fun w hw => hK' w (by simp [hw]))
        exact go hLne hbinElems
      have hseq : ∀ r ∈ (pureAC s).eqs, r ∈ sig.acEquations := by
        intro r hr
        rw [ACSym.eqs_eq] at hr
        simp only [pureAC, List.append_nil] at hr
        exact h.acEqs_sub_acEquations hs r hr
      have heq_ab : Semantics.EqE sig.acEquations (.app s.name [a, b]) (.app s.name [ca a, ca b]) :=
        (Semantics.EqE.cong s.name [] [b] hea).trans (Semantics.EqE.cong s.name [ca a] [] heb)
      have ha_nest : ca a = nest (pureAC s) (nestElems (pureAC s) (ca a)) :=
        ((hca a (by simp)).1.nestElems_spec hS (List.mem_map_of_mem hs)).2.2.1.symm
      have hb_nest : ca b = nest (pureAC s) (nestElems (pureAC s) (ca b)) :=
        ((hca b (by simp)).1.nestElems_spec hS (List.mem_map_of_mem hs)).2.2.1.symm
      have heq_app : Semantics.EqE sig.acEquations (.app s.name [ca a, ca b]) (nest (pureAC s) L0) := by
        rw [hL0_eq]
        conv => lhs; rw [ha_nest, hb_nest]
        exact (eqE_iff _).2 (Tamarin.EqE.nest_append hseq (fun _ => ⟨hnea, hneb⟩))
      have heq_perm : Semantics.EqE sig.acEquations (nest (pureAC s) L0) (nest (pureAC s) L) :=
        (eqE_iff _).2 (Tamarin.EqE.nest_perm hseq hpL.symm)
      exact ⟨hbinL, (heq_ab.trans heq_app).trans heq_perm⟩
    | none =>
      by_cases hbe : sig.dh = true ∧ sig.bp = true ∧ f = "em"
      · obtain ⟨hdh, hbp, rfl⟩ := hbe
        cases args with
        | nil =>
          exact ⟨.app "em" [], .app "em" [] hfp (by simp),
            .app "em" [] (fun _ _ _ _ _ he => by simp at he) (by simp),
            by simp [acVal, hfp, hdh, hbp, embedS_app hfp], fun hb => ⟨hb, .refl _⟩⟩
        | cons a r =>
          cases r with
          | nil =>
            obtain ⟨hca1, hea1, hva1, hba1⟩ := hca a (by simp)
            refine ⟨.app "em" [ca a], .app "em" [ca a] hfp (by simp [hca1]),
              .app "em" [ca a] (fun _ _ _ _ _ he => by simp at he) (by simp [hea1]),
              by simp [acVal, hfp, hdh, hbp, embedS_app hfp, hva1], fun hb => ?_⟩
            obtain ⟨hlen, hargs⟩ := sumBinary_app_iff.1 hb
            obtain ⟨hb1, he1⟩ := hba1 (hargs a (by simp))
            exact ⟨.app "em" [ca a] hlen (by simp [hb1]), .cong "em" [] [] he1⟩
          | cons b r' =>
            cases r' with
            | nil =>
              obtain ⟨hca1, hea1, hva1, hba1⟩ := hca a (by simp)
              obtain ⟨hcb1, heb1, hvb1, hbb1⟩ := hca b (by simp)
              by_cases hle : ule ((ca a).embedS sig.flatPure fv' pv') ((ca b).embedS sig.flatPure fv' pv') = true
              · refine ⟨.app "em" [ca a, ca b], .app "em" [ca a, ca b] hfp (by simp [hca1, hcb1]),
                  .app "em" [ca a, ca b] (fun p q _ _ _ he => by
                    simp only [List.cons.injEq, and_true] at he
                    obtain ⟨rfl, rfl⟩ := he; exact hle) (by simp [hea1, heb1]), ?_, fun hb => ?_⟩
                · rw [acVal_app_em h hdh hbp, hva1, hvb1, if_pos hle, embedS_app hfp]; rfl
                · obtain ⟨hlen, hargs⟩ := sumBinary_app_iff.1 hb
                  obtain ⟨hb1, he1⟩ := hba1 (hargs a (by simp))
                  obtain ⟨hb2, he2⟩ := hbb1 (hargs b (by simp))
                  exact ⟨.app "em" [ca a, ca b] hlen (by simp [hb1, hb2]),
                    (Semantics.EqE.cong "em" [] [b] he1).trans (Semantics.EqE.cong "em" [ca a] [] he2)⟩
              · have hle' : ule ((ca b).embedS sig.flatPure fv' pv') ((ca a).embedS sig.flatPure fv' pv') = true :=
                  ule_other hle
                refine ⟨.app "em" [ca b, ca a], .app "em" [ca b, ca a] hfp (by simp [hca1, hcb1]),
                  .app "em" [ca b, ca a] (fun p q _ _ _ he => by
                    simp only [List.cons.injEq, and_true] at he
                    obtain ⟨rfl, rfl⟩ := he; exact hle') (by simp [hea1, heb1]), ?_, fun hb => ?_⟩
                · rw [acVal_app_em h hdh hbp, hva1, hvb1, if_neg hle, embedS_app hfp]; rfl
                · obtain ⟨hlen, hargs⟩ := sumBinary_app_iff.1 hb
                  obtain ⟨hb1, he1⟩ := hba1 (hargs a (by simp))
                  obtain ⟨hb2, he2⟩ := hbb1 (hargs b (by simp))
                  have hcomm : Semantics.EqE sig.acEquations (.app "em" [ca a, ca b]) (.app "em" [ca b, ca a]) :=
                    Semantics.EqE.inst (h.emComm_mem_acEquations hdh hbp) (fun | 3 => ca a | _ => ca b)
                  exact ⟨.app "em" [ca b, ca a] (fun s hs hn => by simp [hlen s hs hn]) (by simp [hb1, hb2]),
                    ((Semantics.EqE.cong "em" [] [b] he1).trans (Semantics.EqE.cong "em" [ca a] [] he2)).trans hcomm⟩
            | cons c r'' =>
              let cargs := (a :: b :: c :: r'').map ca
              have hmap_val : (a :: b :: c :: r'').map (acVal sig fv' pv') =
                  cargs.map (Term.embedS sig.flatPure fv' pv') := by
                simp only [cargs, List.map_map]
                exact List.map_congr_left fun x hx => (hca x hx).2.2.1
              refine ⟨.app "em" cargs,
                .app "em" cargs hfp (fun x hx => by obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx; exact (hca y hy).1),
                .app "em" cargs (fun _ _ _ _ _ he => by simp [cargs] at he)
                  (fun x hx => by obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx; exact (hca y hy).2.1),
                ?_, fun hb => ?_⟩
              · simp only [acVal, hfp, hdh, hbp, Bool.true_and, beq_self_eq_true, ↓reduceIte,
                  List.map_cons, embedS_app hfp, cargs]
                rw [← List.map_cons (f := acVal sig fv' pv'), ← List.map_cons (f := acVal sig fv' pv'),
                  ← List.map_cons (f := acVal sig fv' pv'), hmap_val]
                simp [cargs]
              · obtain ⟨hlen, hargs⟩ := sumBinary_app_iff.1 hb
                have hbin' : (Term.app "em" cargs).SumBinary sig.flat :=
                  .app "em" cargs (fun s hs hn => by simpa [cargs] using hlen s hs hn)
                    (fun x hx => by obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx; exact ((hca y hy).2.2.2 (hargs y hy)).1)
                have heq : Semantics.EqE sig.acEquations (.app "em" (a :: b :: c :: r'')) (.app "em" cargs) := by
                  have hcong : ∀ (pre : List (Msg FN PN)) (ms : List (Msg FN PN)),
                      (∀ x ∈ ms, Semantics.EqE sig.acEquations x (ca x)) →
                      Semantics.EqE sig.acEquations (.app "em" (pre ++ ms)) (.app "em" (pre ++ ms.map ca)) := by
                    intro pre ms
                    induction ms generalizing pre with
                    | nil => intro _; exact .refl _
                    | cons m ms ihms =>
                      intro hms
                      have h1 : Semantics.EqE sig.acEquations (.app "em" (pre ++ m :: ms))
                          (.app "em" (pre ++ ca m :: ms)) := .cong "em" pre ms (hms m (by simp))
                      have h2 := ihms (pre ++ [ca m]) (fun x hx => hms x (by simp [hx]))
                      simp only [List.append_assoc, List.cons_append, List.nil_append] at h2
                      exact h1.trans h2
                  exact hcong [] (a :: b :: c :: r'') (fun x hx => ((hca x hx).2.2.2 (hargs x hx)).2)
                exact ⟨hbin', heq⟩
      · have hem' : sig.dh = true → sig.bp = true → f ≠ "em" := fun hdh hbp he => hbe ⟨hdh, hbp, he⟩
        let cargs := args.map ca
        refine ⟨.app f cargs,
          .app f cargs hfp (fun x hx => by obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx; exact (hca y hy).1),
          .app f cargs (fun _ _ hdh hbp hf _ => absurd hf (hem' hdh hbp))
            (fun x hx => by obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx; exact (hca y hy).2.1),
          ?_, fun hb => ?_⟩
        · rw [acVal_app_other h (h.sumOf_flatPure_none_iff.1 hfp) hem', embedS_app hfp, List.map_map]
          congr 1
          exact List.map_congr_left fun y hy => (hca y hy).2.2.1
        · obtain ⟨hlen, hargs⟩ := sumBinary_app_iff.1 hb
          have hbin' : (Term.app f cargs).SumBinary sig.flat :=
            .app f cargs (fun s hs hn => by simpa [cargs] using hlen s hs hn)
              (fun x hx => by obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx; exact ((hca y hy).2.2.2 (hargs y hy)).1)
          have hcong : ∀ (pre : List (Msg FN PN)) (ms : List (Msg FN PN)),
              (∀ x ∈ ms, Semantics.EqE sig.acEquations x (ca x)) →
              Semantics.EqE sig.acEquations (.app f (pre ++ ms)) (.app f (pre ++ ms.map ca)) := by
            intro pre ms
            induction ms generalizing pre with
            | nil => intro _; exact .refl _
            | cons m ms ihms =>
              intro hms
              have h1 : Semantics.EqE sig.acEquations (.app f (pre ++ m :: ms))
                  (.app f (pre ++ ca m :: ms)) := .cong f pre ms (hms m (by simp))
              have h2 := ihms (pre ++ [ca m]) (fun x hx => hms x (by simp [hx]))
              simp only [List.append_assoc, List.cons_append, List.nil_append] at h2
              exact h1.trans h2
          exact ⟨hbin', hcong [] args (fun x hx => ((hca x hx).2.2.2 (hargs x hx)).2)⟩

/-- The elements of an AC-value for a flat symbol `s` (pure AC, no cancellation). -/
theorem acVal_elems (hd : AtomEmbedding fv' pv') (h : SubtermSig sig) {s : ACSym} (hs : s ∈ sig.flat) (t : Msg FN PN) :
    (∀ y ∈ acArgs (pureAC s) (acVal sig fv' pv' t), acArgs (pureAC s) y = [y]) ∧
    (acArgs (pureAC s) (acVal sig fv' pv' t)).Pairwise (fun a b => ule a b = true) ∧
    (pureAC s).ofElems (acArgs (pureAC s) (acVal sig fv' pv' t)) = acVal sig fv' pv' t ∧
    (t.SumBinary sig.flat → acArgs (pureAC s) (acVal sig fv' pv' t) ≠ []) := by
  obtain ⟨c, hc, -, hv, hb⟩ := exists_acCanonical hd h t
  have hsp : pureAC s ∈ sig.flatPure := List.mem_map_of_mem hs
  have hnf := hc.sumNF hd h.flatPure_syms hsp
  rw [hv]
  refine ⟨hnf.flat, ?_, hnf.sum, fun ht => ?_⟩
  · simpa [ACSym.Ordered, pureAC] using hnf.ordered
  · rw [hc.acArgs_embedS hd h.flatPure_syms hsp]
    intro hnil
    exact (h.sumBinary_pure_iff.2 (hb ht).1).nestElems_ne_nil hsp rfl (List.map_eq_nil_iff.1 hnil)

/-- For a `SumBinary` message `t` that is not an `s`-sum, `acArgs (pureAC s) (acVal t) = [acVal t]`. -/
theorem acArgs_acVal_of_not_sum (hd : AtomEmbedding fv' pv') (h : SubtermSig sig) {s : ACSym}
    (hs : s ∈ sig.flat) {t : Msg FN PN} (ht : t.SumBinary sig.flat) (hns : t.isSum s = false) :
    acArgs (pureAC s) (acVal sig fv' pv' t) = [acVal sig fv' pv' t] := by
  cases t using Msg.cases with
  | fresh n => simp [acVal, acArgs, hd.fv_app]
  | pub p => simp [acVal, acArgs, hd.pv_app]
  | app f args =>
    have hne : f ≠ s.name := by simpa [Term.isSum] using hns
    cases hfp : sumOf sig.flatPure f with
    | none =>
      by_cases hbe : sig.dh = true ∧ sig.bp = true ∧ f = "em"
      · obtain ⟨hdh, hbp, rfl⟩ := hbe
        cases args with
        | nil => simp [acVal, hfp, hdh, hbp, acArgs, node_view, pureAC, hne]
        | cons a r =>
          cases r with
          | nil => simp [acVal, hfp, hdh, hbp, acArgs, node_view, pureAC, hne]
          | cons b r' =>
            cases r' with
            | nil =>
              rw [acVal_app_em h hdh hbp]
              split <;> simp [acArgs, node_view, pureAC, hne]
            | cons c r'' => simp [acVal, hfp, hdh, hbp, acArgs, node_view, pureAC, hne]
      · have hem : sig.dh = true → sig.bp = true → f ≠ "em" := fun hdh hbp he => hbe ⟨hdh, hbp, he⟩
        rw [acVal_app_other h (h.sumOf_flatPure_none_iff.1 hfp) hem]
        simp [acArgs, node_view, pureAC, hne]
    | some sp =>
      obtain ⟨s', hs', rfl⟩ := h.sumOf_flat_of_flatPure (sumOf_some hfp).1
      obtain rfl : s'.name = f := (sumOf_some hfp).2
      obtain ⟨hlen, hargs⟩ := sumBinary_app_iff.1 ht
      obtain ⟨a, b, rfl⟩ : ∃ a b, args = [a, b] := by
        match args, hlen s' hs' rfl with
        | [a, b], _ => exact ⟨a, b, rfl⟩
      have hna := (acVal_elems hd h hs' a).2.2.2 (hargs a (by simp))
      have hnb := (acVal_elems hd h hs' b).2.2.2 (hargs b (by simp))
      rw [acVal_app_sum h hs', mkAC_eq_ofElems]
      simp only [List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      have hnorm : ∀ l : List Bytes, (pureAC s').norm l = l.mergeSort ule := fun _ => rfl
      rw [hnorm]
      generalize hL : (acArgs (pureAC s') (acVal sig fv' pv' a) ++ acArgs (pureAC s') (acVal sig fv' pv' b)).mergeSort ule = L
      have hlenL : 2 ≤ L.length := by
        rw [← hL, List.length_mergeSort, List.length_append]
        have := List.length_pos_iff.2 hna
        have := List.length_pos_iff.2 hnb
        omega
      rcases L with _ | ⟨x, _ | ⟨y, r⟩⟩
      · simp at hlenL
      · simp at hlenL
      · rw [ACSym.ofElems_cons_cons]
        simp [acArgs, node_view, pureAC, hne]

/-- Messages that are equal modulo `sig.acEquations` have the same `acVal`. -/
theorem acVal_respects (hd : AtomEmbedding fv' pv') (h : SubtermSig sig) {a b : Msg FN PN}
    (he : Semantics.EqE sig.acEquations a b) :
    acVal sig fv' pv' a = acVal sig fv' pv' b := by
  induction he with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | @cong f pre post a' b' _ ih =>
    have hmap : (pre ++ a' :: post).map (acVal sig fv' pv') = (pre ++ b' :: post).map (acVal sig fv' pv') := by
      simp [List.map_append, ih]
    simp only [acVal, hmap]
  | @inst e he θ =>
    have hac : ∀ s ∈ sig.flat, e ∈ acEqs s.name → acVal sig fv' pv' (e.lhs.inst θ) = acVal sig fv' pv' (e.rhs.inst θ) := by
      intro s hs hfe
      have e' : acEqs s.name = [⟨.app s.name [.var 0, .app s.name [.var 1, .var 2]],
            .app s.name [.app s.name [.var 0, .var 1], .var 2]⟩,
          ⟨.app s.name [.var 0, .var 1], .app s.name [.var 1, .var 0]⟩] := rfl
      rw [e'] at hfe
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hfe
      rcases hfe with rfl | rfl
      · simp only [EquationTerm.inst_var, EquationTerm.inst_app, List.map_cons, List.map_nil]
        rw [acVal_app_sum h hs, acVal_app_sum h hs, List.map_cons, List.map_cons, List.map_nil,
          List.map_cons, List.map_cons, List.map_nil, acVal_app_sum h hs, acVal_app_sum h hs,
          List.map_cons, List.map_cons, List.map_nil, List.map_cons, List.map_cons, List.map_nil]
        exact mkAC_assoc (s := pureAC s) (acVal_elems hd h hs (θ 0)).1 (acVal_elems hd h hs (θ 1)).1 (acVal_elems hd h hs (θ 2)).1
      · simp only [EquationTerm.inst_var, EquationTerm.inst_app, List.map_cons, List.map_nil]
        rw [acVal_app_sum h hs, acVal_app_sum h hs, List.map_cons, List.map_cons, List.map_nil,
          List.map_cons, List.map_cons, List.map_nil]
        exact mkAC_comm (pureAC s) _ _
    rcases mem_acEquations.1 he with ⟨hm, hfe⟩ | ⟨hx, hfe⟩ | ⟨hdh, hfe⟩ | ⟨hdh, hbp, hfe⟩ | ⟨hn, -⟩ | ⟨s, hs, hfe⟩
    · exact hac unionSym (Signature.mem_flat.2 (.inl (List.mem_append_left _ (by simp [Signature.sums, hm])))) hfe
    · exact hac xorSym (Signature.mem_flat.2 (.inl (List.mem_append_left _ (by simp [Signature.sums, hx])))) hfe
    · exact hac multSym (Signature.mem_flat.2 (.inr ⟨hdh, rfl⟩)) hfe
    · obtain rfl := List.mem_singleton.mp hfe
      change acVal sig fv' pv' (EquationTerm.inst θ (.app "em" [.var 3, .var 4])) =
        acVal sig fv' pv' (EquationTerm.inst θ (.app "em" [.var 4, .var 3]))
      simp only [EquationTerm.inst_var, EquationTerm.inst_app, List.map_cons, List.map_nil]
      rw [acVal_app_em h hdh hbp, acVal_app_em h hdh hbp]
      by_cases h1 : ule (acVal sig fv' pv' (θ 3)) (acVal sig fv' pv' (θ 4)) = true
      · by_cases h2 : ule (acVal sig fv' pv' (θ 4)) (acVal sig fv' pv' (θ 3)) = true
        · have heq := ule_antisymm _ _ h1 h2
          simp [heq]
        · simp [h1, h2]
      · have h2 : ule (acVal sig fv' pv' (θ 4)) (acVal sig fv' pv' (θ 3)) = true := ule_other h1
        simp [h1, h2]
    · rw [h.nat] at hn; cases hn
    · exact hac s (Signature.mem_flat.2 (.inl (List.mem_append_right _ hs))) hfe

end Values

/-! ## From the semantics to the DSL -/

section ToModel

variable {FN PN : Type} [DecidableEq FN] [DecidableEq PN]
variable [Bytes.Def] [Bytes.Has AppF]
variable [Bytes.Has Literal.BytesPart.Functor] [Bytes.Has Random.BytesPart.Functor]
variable {sig : Signature} {fv' : FN → Bytes} {pv' : PN → Bytes}

/-- The sum of a part `A` of the sorted elements `L` of a sum is below the sum in the DSL's
    relation: it is an element if `A` has one element, and a sub-sum otherwise. -/
theorem strictSubterm_part (h : SubtermSig sig) {s : ACSym} (hs : s ∈ sig.flat)
    {A L rest : List Bytes} (hA : A ≠ []) (hsA : A.Pairwise (fun a b => ule a b = true))
    (hsL : L.Pairwise (fun a b => ule a b = true)) (hp : L.Perm (A ++ rest)) (hrest : rest ≠ []) :
    StrictSubtermAC (subtermACNames sig) ((pureAC s).ofElems A) (node s.name L) := by
  have hsub := sublist_of_sorted_perm hsL hsA hp
  have hlen : L.length = A.length + rest.length := by rw [hp.length_eq, List.length_append]
  have hrl : 0 < rest.length := List.length_pos_iff.2 hrest
  rcases A with _ | ⟨a1, _ | ⟨a2, r⟩⟩
  · exact absurd rfl hA
  · rw [ACSym.ofElems_single]
    exact .arg (node_view _ _) (hsub.subset (by simp))
  · rw [ACSym.ofElems_cons_cons]
    have h2 : 2 ≤ (a1 :: a2 :: r).length := by simp
    have hlt : (a1 :: a2 :: r).length < L.length := by omega
    exact .sum (h.mem_subtermACNames_iff.2 ⟨s, hs, rfl⟩) (node_view _ _) h2 hlt hsub

/-- **From the semantics to the DSL**: if `u` is a syntactic subterm of `t`, and the flat sums
    of `t` have two arguments, the AC-value of `u` is below the AC-value of `t` in the DSL's
    relation. -/
theorem strictSubterm_of_subSynt (hd : AtomEmbedding fv' pv') (h : SubtermSig sig) {u t : Msg FN PN}
    (hsub : SubSynt u t) : t.SumBinary sig.flat →
    StrictSubtermAC (subtermACNames sig) (acVal sig fv' pv' u) (acVal sig fv' pv' t) := by
  induction hsub with
  | @arg f args u hmem =>
    intro ht
    cases hfp : sumOf sig.flatPure f with
    | none =>
      by_cases hbe : sig.dh = true ∧ sig.bp = true ∧ f = "em"
      · obtain ⟨hdh, hbp, rfl⟩ := hbe
        cases args with
        | nil => simp at hmem
        | cons x r =>
          cases r with
          | nil =>
            simp only [List.mem_singleton] at hmem; subst hmem
            simp only [acVal, hfp, hdh, hbp, Bool.true_and, beq_self_eq_true, ↓reduceIte,
              List.map_cons, List.map_nil]
            exact .arg (node_view _ _) (by simp)
          | cons y r' =>
            cases r' with
            | nil =>
              rw [acVal_app_em h hdh hbp]
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
              split <;> rcases hmem with rfl | rfl <;> exact .arg (node_view _ _) (by simp)
            | cons z r'' =>
              simp only [acVal, hfp, hdh, hbp, Bool.true_and, beq_self_eq_true, ↓reduceIte,
                List.map_cons]
              exact .arg (node_view _ _) (by
                have := List.mem_map_of_mem (f := acVal sig fv' pv') hmem
                simpa using this)
      · have hem : sig.dh = true → sig.bp = true → f ≠ "em" := fun hdh hbp he => hbe ⟨hdh, hbp, he⟩
        rw [acVal_app_other h (h.sumOf_flatPure_none_iff.1 hfp) hem]
        exact .arg (node_view _ _) (List.mem_map_of_mem hmem)
    | some sp =>
      obtain ⟨s, hs, rfl⟩ := h.sumOf_flat_of_flatPure (sumOf_some hfp).1
      obtain rfl : s.name = f := (sumOf_some hfp).2
      obtain ⟨hlen, hargs⟩ := sumBinary_app_iff.1 ht
      obtain ⟨x, y, rfl⟩ : ∃ x y, args = [x, y] := by
        match args, hlen s hs rfl with
        | [x, y], _ => exact ⟨x, y, rfl⟩
      obtain ⟨-, hox, hsx, hnx⟩ := acVal_elems hd h hs x
      obtain ⟨-, hoy, hsy, hny⟩ := acVal_elems hd h hs y
      have hnx := hnx (hargs x (by simp))
      have hny := hny (hargs y (by simp))
      have hsL := List.pairwise_mergeSort ule_trans ule_total
        (acArgs (pureAC s) (acVal sig fv' pv' x) ++ acArgs (pureAC s) (acVal sig fv' pv' y))
      have hpL := List.mergeSort_perm
        (acArgs (pureAC s) (acVal sig fv' pv' x) ++ acArgs (pureAC s) (acVal sig fv' pv' y)) ule
      have hval : acVal sig fv' pv' (.app s.name [x, y]) = node s.name
          ((acArgs (pureAC s) (acVal sig fv' pv' x) ++ acArgs (pureAC s) (acVal sig fv' pv' y)).mergeSort ule) := by
        rw [acVal_app_sum h hs, mkAC_eq_ofElems]
        simp only [List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil]
        have hnorm : ∀ l : List Bytes, (pureAC s).norm l = l.mergeSort ule := fun _ => rfl
        rw [hnorm]
        generalize (acArgs (pureAC s) (acVal sig fv' pv' x) ++ acArgs (pureAC s) (acVal sig fv' pv' y)).mergeSort ule = L
          at hpL ⊢
        have hl := hpL.length_eq
        rw [List.length_append] at hl
        have h1 := List.length_pos_iff.2 hnx
        have h2 := List.length_pos_iff.2 hny
        rcases L with _ | ⟨z1, _ | ⟨z2, r⟩⟩
        · simp only [List.length_nil] at hl; omega
        · simp only [List.length_cons, List.length_nil] at hl; omega
        · exact ACSym.ofElems_cons_cons ..
      rw [hval]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl
      · have key := strictSubterm_part h hs hnx hox hsL hpL hny
        rw [hsx] at key
        exact key
      · have key := strictSubterm_part h hs hny hoy hsL (hpL.trans List.perm_append_comm) hnx
        rw [hsy] at key
        exact key
  | trans _ hbc ih1 ih2 =>
    intro ht
    exact .trans (ih1 (Term.SumBinary.sub hbc.sub ht)) (ih2 ht)

end ToModel

/-! ## From the DSL to the semantics -/

section ToSemantics

variable {FN PN : Type} [DecidableEq FN] [DecidableEq PN]
variable [Bytes.Def] [Bytes.Has AppF]
variable [Bytes.Has Literal.BytesPart.Functor] [Bytes.Has Random.BytesPart.Functor]
variable {sig : Signature} {fv' : FN → Bytes} {pv' : PN → Bytes}

/-- A part of a list in the order of a sum is in that order. -/
theorem _root_.Tamarin.Semantics.ACSym.Ordered.sublist {s : ACSym} {l l' : List Bytes} (ho : s.Ordered l)
    (hs : l'.Sublist l) : s.Ordered l' := by
  unfold ACSym.Ordered at ho ⊢
  by_cases hc : s.unit.isSome = true
  · simp only [hc] at ho ⊢; exact ho.sublist hs
  · simp only [hc] at ho ⊢; exact ho.sublist hs

/-- **A sum of a part of the elements of a chain**: if `xs` are at least two, and not all, of
    the values of the elements of a canonical chain `L`, in their order, then the sum of `xs` is
    the value of a canonical chain `L'`, and `L'` is a subterm of `L` modulo AC. -/
theorem subAC_nest (hd : AtomEmbedding fv' pv') (h : SubtermSig sig) {s : ACSym}
    (hs : s ∈ sig.flat) {L : List (Msg FN PN)}
    (hc : ∀ x ∈ L, Canonical sig.flat fv' pv' x) (he : ∀ x ∈ L, x.IsElem s)
    (ho : s.Ordered (L.map (Term.embedS sig.flat fv' pv'))) (hb : (nest s L).Built sig)
    {xs : List Bytes} (h2 : 2 ≤ xs.length)
    (hlt : xs.length < (L.map (Term.embedS sig.flat fv' pv')).length)
    (hsl : xs.Sublist (L.map (Term.embedS sig.flat fv' pv'))) :
    ∃ cx : Msg FN PN, Canonical sig.flat fv' pv' cx ∧ cx.Built sig ∧
      cx.embedS sig.flat fv' pv' = node s.name xs ∧ SubAC sig.acEquations cx (nest s L) := by
  obtain ⟨L', hL', rfl⟩ := List.sublist_map_iff.1 hsl
  simp only [List.length_map] at h2 hlt
  have hLlen : 2 ≤ L.length := by omega
  have hsym : sig.hasSym s.name 2 = true := by
    rcases L with _ | ⟨x, _ | ⟨y, r⟩⟩
    · simp at hLlen
    · simp at hLlen
    · cases hb with
      | app _ _ hf _ => exact hf
      | nat _ hn _ => rw [h.nat] at hn; cases hn
  have hbL : ∀ x ∈ L, x.Built sig := fun x hx =>
    Msg.Built.sub (sub_of_mem_nestElems (s := s) (by rw [nestElems_nest he]; exact hx)) hb
  have hl1 : L'.length ≠ 1 := by omega
  have hL'ne : L' ≠ [] := fun e => by rw [e] at h2; simp at h2
  have hne : s.unit.isSome = true → L' ≠ [] := fun _ => hL'ne
  have he' : ∀ x ∈ L', x.IsElem s := fun x hx => he x (hL'.subset hx)
  obtain ⟨R, hR⟩ := hL'.exists_perm_append
  have hRne : R ≠ [] := by
    intro e
    have := hR.length_eq
    rw [e, List.append_nil] at this
    omega
  have hbuiltL' : (nest s L').Built sig := by
    have go : ∀ {K : List (Msg FN PN)}, K ≠ [] → (∀ x ∈ K, x.Built sig) → (nest s K).Built sig := by
      intro K
      induction K with
      | nil => intro hne; exact absurd rfl hne
      | cons x K' ihK =>
        intro _ hK'
        rcases K' with _ | ⟨y, r⟩
        · exact hK' x (by simp)
        · rw [nest_cons s (by simp)]
          exact .app s.name [x, nest s (y :: r)] hsym fun z hz => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
            rcases hz with rfl | rfl
            · exact hK' z (by simp)
            · exact ihK (by simp) (fun w hw => hK' w (by simp [hw]))
    exact go hL'ne (fun x hx => hbL x (hL'.subset hx))
  have hseq : ∀ r ∈ (pureAC s).eqs, r ∈ sig.acEquations := by
    intro r hr
    rw [ACSym.eqs_eq] at hr
    simp only [pureAC, List.append_nil] at hr
    exact h.acEqs_sub_acEquations hs r hr
  refine ⟨nest s L', .sum s L' hs hl1 hne (fun x hx => hc x (hL'.subset hx)) he'
      (ho.sublist (hL'.map _)), hbuiltL',
    embedS_nest_node hd h.norm.syms hs he' hl1 hne, ?_⟩
  refine ⟨nest s L', .app s.name [nest s L', nest s R], .refl _, ?_, .arg (by simp)⟩
  have hLne : L ≠ [] := fun e => by rw [e] at hLlen; simp at hLlen
  rw [← nest_pureAC_eq hL'ne, ← nest_pureAC_eq hRne, ← nest_pureAC_eq hLne]
  exact (eqE_iff _).2 ((Tamarin.EqE.nest_append hseq (fun _ => ⟨hL'ne, hRne⟩)).trans
    (Tamarin.EqE.nest_perm hseq hR.symm))

/-- **From the DSL to the semantics**: a value below the value of a canonical message `cy` built
    from the signature is the value of such a message, which is a subterm of `cy` modulo AC. -/
theorem subAC_of_strictSubterm (hd : AtomEmbedding fv' pv') (h : SubtermSig sig) {X Y : Bytes}
    (hXY : StrictSubtermAC (subtermACNames sig) X Y) :
    ∀ cy : Msg FN PN, Canonical sig.flat fv' pv' cy → cy.Built sig →
      cy.embedS sig.flat fv' pv' = Y →
      ∃ cx : Msg FN PN, Canonical sig.flat fv' pv' cx ∧ cx.Built sig ∧
        cx.embedS sig.flat fv' pv' = X ∧ SubAC sig.acEquations cx cy := by
  have hS := h.norm.syms
  have hbL : ∀ {s : ACSym} {L : List (Msg FN PN)}, (∀ x ∈ L, x.IsElem s) → (nest s L).Built sig →
      ∀ x ∈ L, x.Built sig := fun {s L} heL hb x hx =>
    Msg.Built.sub (sub_of_mem_nestElems (s := s) (by rw [nestElems_nest heL]; exact hx)) hb
  induction hXY with
  | @arg x y f args hview hx =>
    intro cy hc hb he
    subst he
    cases hc with
    | fresh n => simp [Term.embedS, hd.fv_app] at hview
    | pub p => simp [Term.embedS, hd.pv_app] at hview
    | app g margs hg hargs =>
      rw [view_embedS_app hg] at hview
      simp only [Option.some.injEq, AppF.mk.injEq] at hview
      obtain ⟨rfl, rfl⟩ := hview
      obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hx
      exact ⟨m, hargs m hm, Msg.Built.sub (.arg hm (.refl _)) hb, rfl, m, _, .refl _, .refl _, .arg hm⟩
    | sum s L hs hl hne hcL heL hoL =>
      rw [view_embedS_nest hd hS hs heL hl hne] at hview
      simp only [Option.some.injEq, AppF.mk.injEq] at hview
      obtain ⟨rfl, rfl⟩ := hview
      obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hx
      have hsub : Tamarin.Sub m (nest s L) :=
        sub_of_mem_nestElems (s := s) (by rw [nestElems_nest heL]; exact hm)
      refine ⟨m, hcL m hm, hbL heL hb m hm, rfl, m, _, .refl _, .refl _, ?_⟩
      rcases sub_iff.1 hsub with e | hss
      · exfalso
        obtain ⟨args, hsh, -⟩ := nest_shape hl hne
        have hnot := (heL m hm).1
        rw [e, hsh] at hnot
        simp [Term.isSum] at hnot
      · exact hss
  | @sum f xs args y hf hview h2 hlt hsl =>
    intro cy hc hb he
    subst he
    cases hc with
    | fresh n => simp [Term.embedS, hd.fv_app] at hview
    | pub p => simp [Term.embedS, hd.pv_app] at hview
    | app g margs hg hargs =>
      exfalso
      rw [view_embedS_app hg] at hview
      simp only [Option.some.injEq, AppF.mk.injEq] at hview
      obtain ⟨rfl, -⟩ := hview
      obtain ⟨s, hs, rfl⟩ := h.mem_subtermACNames_iff.1 hf
      exact sumOf_none.1 hg s hs rfl
    | sum s L hs hl hne hcL heL hoL =>
      rw [view_embedS_nest hd hS hs heL hl hne] at hview
      simp only [Option.some.injEq, AppF.mk.injEq] at hview
      obtain ⟨hname, rfl⟩ := hview
      rw [← hname]
      exact subAC_nest hd h hs hcL heL hoL hb h2 hlt hsl
  | trans _ _ ih1 ih2 =>
    intro cy hc hb he
    obtain ⟨cz, hcz, hbz, hez, hsz⟩ := ih2 cy hc hb he
    obtain ⟨cx, hcx, hbx, hex, hsx⟩ := ih1 cz hcz hbz hez
    exact ⟨cx, hcx, hbx, hex, hsx.trans hsz⟩

end ToSemantics

/-! ## Diffie-Hellman normal-form helpers -/

section DHHelpers

variable [Bytes.Def] [Bytes.Has AppF]
variable [Bytes.Has Literal.BytesPart.Functor] [Bytes.Has Random.BytesPart.Functor]

/-- Whether a `Bytes` value is a DH atom (not `mult`, `inv [_]`, or `one []`). -/
def IsDHAtom (b : Bytes) : Prop := dhFactors b = [(b, 1)]

/-- No factor produced by `dhFactors` is `inv [_]`, `mult _`, or `one []`. -/
theorem dhFactors_not_dhNode : ∀ (b : Bytes), ∀ p ∈ dhFactors b,
    (∀ x, p.1 ≠ node "inv" [x]) ∧ (∀ L, p.1 ≠ node "mult" L) ∧ p.1 ≠ node "one" [] := by
  apply app_induction (fun b => ∀ p ∈ dhFactors b,
    (∀ x, p.1 ≠ node "inv" [x]) ∧ (∀ L, p.1 ≠ node "mult" L) ∧ p.1 ≠ node "one" [])
  · intro b hv p hp
    rw [dhFactors_of_none hv] at hp
    simp only [List.mem_singleton] at hp
    subst hp
    refine ⟨fun x he => ?_, fun L he => ?_, fun he => ?_⟩ <;>
      · simp only at he; rw [he, view_node] at hv; cases hv
  · intro v ih p hp
    have hn : BytesView.pack v = node v.sym v.args := rfl
    rw [hn, dhFactors_node] at hp
    unfold dhBody at hp
    split at hp
    · simp at hp
    · split at hp
      · obtain ⟨a, ha, hpa⟩ := List.mem_flatMap.1 hp
        exact ih a ha p hpa
      · split at hp
        · rename_i h1 h2 h3
          split at hp
          · rename_i x hargs
            obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
            exact ih x (by rw [hargs]; simp) q hq
          · rename_i hne1
            simp only [List.mem_singleton] at hp; subst hp
            refine ⟨fun x he => ?_, fun L he => ?_, fun he => ?_⟩
            · obtain ⟨hs, ha⟩ := node_inj he
              exact hne1 x ha
            · exact h2 (node_inj he).1
            · obtain ⟨hs, ha⟩ := node_inj he; exact h1 ⟨hs, ha⟩
        · rename_i h1 h2 h3
          simp only [List.mem_singleton] at hp; subst hp
          refine ⟨fun x he => h3 (node_inj he).1, fun L he => h2 (node_inj he).1,
            fun he => h1 (node_inj he)⟩

theorem isDHAtom_of_none {b : Bytes} (h : b.view? AppF = none) : IsDHAtom b :=
  dhFactors_of_none h

theorem isDHAtom_of_not_dhNode {b : Bytes} (h1 : ∀ x, b ≠ node "inv" [x])
    (h2 : ∀ L, b ≠ node "mult" L) (h3 : b ≠ node "one" []) : IsDHAtom b := by
  cases hv : b.view? AppF with
  | none => exact dhFactors_of_none hv
  | some v =>
    have hb := eq_node_of_view' hv
    unfold IsDHAtom
    rw [hb, dhFactors_node]
    unfold dhBody
    have hn1 : ¬ (v.sym = "one" ∧ v.args = []) := fun ⟨hs, ha⟩ => h3 (by rw [hb, hs, ha])
    have hn2 : v.sym ≠ "mult" := fun hs => h2 v.args (by rw [hb, hs])
    simp only [hn1, hn2, ↓reduceIte]
    split
    · rename_i hinv
      split
      · rename_i x ha
        exact absurd (by rw [hb, hinv, ha]) (h1 x)
      · rfl
    · rfl

theorem isDHAtom_not_one {b : Bytes} (h : IsDHAtom b) : b ≠ node "one" [] :=
  (dhFactors_not_dhNode b (b, 1) (by rw [h]; simp)).2.2

theorem isDHAtom_not_inv {b x : Bytes} (h : IsDHAtom b) : b ≠ node "inv" [x] :=
  (dhFactors_not_dhNode b (b, 1) (by rw [h]; simp)).1 x

theorem isDHAtom_not_mult {b : Bytes} {L : List Bytes} (h : IsDHAtom b) : b ≠ node "mult" L :=
  (dhFactors_not_dhNode b (b, 1) (by rw [h]; simp)).2.1 L

/-- Every `a` appearing in `expand cs q` appears in `cs`. -/
theorem mem_expand_iff {cs : List (Bytes × Int)} {q : (Bytes × Int) → Bool} {x : Bytes} :
    x ∈ expand cs q ↔ ∃ p ∈ cs, q p = true ∧ p.1 = x ∧ 0 < p.2.natAbs := by
  simp only [expand, List.mem_flatMap, List.mem_filter, List.mem_replicate]
  constructor
  · rintro ⟨p, ⟨hp, hq⟩, hne, rfl⟩; exact ⟨p, hp, hq, rfl, Nat.pos_of_ne_zero hne⟩
  · rintro ⟨p, hp, hq, rfl, hpos⟩; exact ⟨p, ⟨hp, hq⟩, Nat.ne_of_gt hpos, rfl⟩

/-- `expand cs (·.2 > 0)` and `expand cs (·.2 < 0)` are disjoint when `cs` is `DCanon`. -/
theorem expand_disjoint {cs : List (Bytes × Int)} (hc : DCanon cs) {a : Bytes}
    (hp : a ∈ expand cs (·.2 > 0)) (hn : a ∈ expand cs (·.2 < 0)) : False := by
  obtain ⟨p, hp1, hp2, rfl, -⟩ := mem_expand_iff.1 hp
  obtain ⟨q, hq1, hq2, heq, -⟩ := mem_expand_iff.1 hn
  have hnd : (cs.map Prod.fst).Nodup := by
    refine List.pairwise_map.2 (hc.1.imp ?_)
    intro u v hlt he
    have hself : compare v.1 v.1 = .eq := Std.ReflCmp.compare_self
    rw [he, hself] at hlt; cases hlt
  have go : ∀ {l : List (Bytes × Int)}, (l.map Prod.fst).Nodup →
      ∀ p q, p ∈ l → q ∈ l → p.1 = q.1 → p = q := by
    intro l
    induction l with
    | nil => intro _ _ _ hp; simp at hp
    | cons r rs ihr =>
      intro hnd' p q hp' hq' he'
      rw [List.map_cons, List.nodup_cons] at hnd'
      rcases List.mem_cons.1 hp' with rfl | hp1' <;> rcases List.mem_cons.1 hq' with rfl | hq1'
      · rfl
      · exact absurd (he' ▸ List.mem_map_of_mem (f := Prod.fst) hq1') hnd'.1
      · exact absurd (he'.symm ▸ List.mem_map_of_mem (f := Prod.fst) hp1') hnd'.1
      · exact ihr hnd'.2 p q hp1' hq1' he'
  have hpq := go hnd p q hp1 hq1 heq.symm
  subst hpq
  simp only [decide_eq_true_eq] at hp2 hq2
  omega

/-- Structure of a `DHC` inverse node `node "inv" [x]`: `x = prodOf ns` with `ns ≠ []` all atomic. -/
theorem dhc_inv_shape {x : Bytes} (h : DHC (node "inv" [x])) :
    ∃ ns : List Bytes, ns ≠ [] ∧ (∀ a ∈ ns, IsDHAtom a) ∧ x = prodOf ns := by
  have hm : mkMult [node "inv" [x]] = node "inv" [x] := (DHC_node_iff.1 h).1.1 (.inr (.inl rfl))
  unfold mkMult at hm
  have hat : ∀ p ∈ dhCollect ([node "inv" [x]].flatMap dhFactors), IsDHAtom p.1 := collect_mult_atomic
  rw [dhOfFactors_eq] at hm
  generalize hcs_eq : dhCollect ([node "inv" [x]].flatMap dhFactors) = cs at hm hat
  generalize hps : expand cs (·.2 > 0) = ps at hm
  generalize hns : expand cs (·.2 < 0) = ns at hm
  rcases ps with _ | ⟨p0, ps'⟩ <;> rcases ns with _ | ⟨n0, ns'⟩
  · have := (node_inj hm).1; simp at this
  · obtain ⟨-, hm⟩ := node_inj hm
    simp only [List.cons.injEq, and_true] at hm
    refine ⟨n0 :: ns', by simp, fun a ha => ?_, hm.symm⟩
    obtain ⟨p, hp, -, rfl, -⟩ := mem_expand_iff.1 (hns ▸ ha)
    exact hat p hp
  · rcases ps' with _ | ⟨p1, ps''⟩
    · have : IsDHAtom p0 := by
        obtain ⟨p, hp, -, rfl, -⟩ := mem_expand_iff.1 (hps ▸ List.mem_cons_self)
        exact hat p hp
      exact absurd hm (isDHAtom_not_inv this)
    · have := (node_inj hm).1; simp at this
  · have := (node_inj hm).1; simp at this

/-- Structure of a `DHC` product node `node "mult" L`: either all elements of `L` are atomic,
    or `L` is a permutation of `ps ++ [node "inv" [prodOf ns]]` with `ps, ns` nonempty, atomic,
    and disjoint. -/
theorem dhc_mult_shape {L : List Bytes} (h : DHC (node "mult" L)) :
    (∀ a ∈ L, IsDHAtom a) ∨
    ∃ ps ns : List Bytes, ps ≠ [] ∧ ns ≠ [] ∧
      (∀ a ∈ ps, IsDHAtom a) ∧ (∀ a ∈ ns, IsDHAtom a) ∧
      (∀ a ∈ ps, a ∉ ns) ∧ L.Perm (ps ++ [node "inv" [prodOf ns]]) := by
  have hm : mkMult [node "mult" L] = node "mult" L := (DHC_node_iff.1 h).1.1 (.inl rfl)
  unfold mkMult at hm
  have hcs := dhCollect_canon ([node "mult" L].flatMap dhFactors)
  have hat : ∀ p ∈ dhCollect ([node "mult" L].flatMap dhFactors), IsDHAtom p.1 := collect_mult_atomic
  rw [dhOfFactors_eq] at hm
  generalize hcs_eq : dhCollect ([node "mult" L].flatMap dhFactors) = cs at hm hcs hat
  generalize hps : expand cs (·.2 > 0) = ps at hm
  generalize hns : expand cs (·.2 < 0) = ns at hm
  rcases ps with _ | ⟨p0, ps'⟩ <;> rcases ns with _ | ⟨n0, ns'⟩
  · have := (node_inj hm).1; simp at this
  · have := (node_inj hm).1; simp at this
  · rcases ps' with _ | ⟨p1, ps''⟩
    · have ha : IsDHAtom p0 := by
        obtain ⟨p, hp, -, rfl, -⟩ := mem_expand_iff.1 (hps ▸ List.mem_cons_self)
        exact hat p hp
      exact absurd hm (isDHAtom_not_mult ha)
    · obtain ⟨-, hm⟩ := node_inj hm
      left
      intro a ha
      rw [← hm] at ha
      obtain ⟨p, hp, -, rfl, -⟩ := mem_expand_iff.1 (hps ▸ ha)
      exact hat p hp
  · obtain ⟨-, hm⟩ := node_inj hm
    right
    refine ⟨p0 :: ps', n0 :: ns', by simp, by simp, ?_, ?_, ?_, ?_⟩
    · intro a ha; obtain ⟨p, hp, -, rfl, -⟩ := mem_expand_iff.1 (hps ▸ ha); exact hat p hp
    · intro a ha; obtain ⟨p, hp, -, rfl, -⟩ := mem_expand_iff.1 (hns ▸ ha); exact hat p hp
    · intro a hap han; exact expand_disjoint hcs (hps ▸ hap) (hns ▸ han)
    · rw [← hm]; exact List.mergeSort_perm _ _

/-- `expand cs q` is sorted under `ule` when `cs` is `DCanon`. -/
theorem expand_pairwise_ule {cs : List (Bytes × Int)} (hc : DCanon cs) (q : (Bytes × Int) → Bool) :
    (expand cs q).Pairwise (fun a b => ule a b = true) := by
  have h1 : (cs.filter q).Pairwise (fun p r => compare p.1 r.1 = .lt) := hc.1.sublist List.filter_sublist
  unfold expand
  generalize hfl : cs.filter q = fl at h1 ⊢
  clear hfl
  induction fl with
  | nil => simp
  | cons p rs ih =>
    rw [List.pairwise_cons] at h1
    rw [List.flatMap_cons, List.pairwise_append]
    refine ⟨?_, ih h1.2, ?_⟩
    · exact List.pairwise_replicate.2 (.inr (ule_refl _))
    · intro a ha b hb
      rw [List.eq_of_mem_replicate ha]
      obtain ⟨r, hr, hbr⟩ := List.mem_flatMap.1 hb
      rw [List.eq_of_mem_replicate hbr]
      simp [ule, h1.1 r hr]

theorem fw_eq_zero_of_not_mem {cs : List (Bytes × Int)} {a : Bytes} (h : ∀ p ∈ cs, p.1 ≠ a) :
    fw cs a = 0 := by
  induction cs with
  | nil => rfl
  | cons p rs ih =>
    rw [fw_cons, if_neg (h p (by simp)), Int.zero_add]
    exact ih (fun r hr => h r (by simp [hr]))

theorem count_expand_eq_zero_of_not_mem {cs : List (Bytes × Int)} {q : (Bytes × Int) → Bool} {a : Bytes}
    (h : ∀ p ∈ cs, p.1 ≠ a) : (expand cs q).count a = 0 := by
  refine List.count_eq_zero.2 fun ha => ?_
  obtain ⟨p, hp, -, rfl, -⟩ := mem_expand_iff.1 ha
  exact h p hp rfl

theorem count_expand_pos {cs : List (Bytes × Int)} (hc : DCanon cs) (a : Bytes) :
    ((expand cs (·.2 > 0)).count a : Int) = if fw cs a > 0 then fw cs a else 0 := by
  induction cs with
  | nil => simp [expand, fw]
  | cons p rs ih =>
    have hpw := List.pairwise_cons.1 hc.1
    have hrc : DCanon rs := ⟨hpw.2, fun r hr => hc.2 r (by simp [hr])⟩
    have hne : ∀ r ∈ rs, r.1 ≠ p.1 := fun r hr he => by
      have hlt := hpw.1 r hr
      have hself : compare p.1 p.1 = .eq := Std.ReflCmp.compare_self
      rw [he, hself] at hlt; cases hlt
    by_cases hap : p.1 = a
    · subst hap
      have hfw : fw (p :: rs) p.1 = p.2 := by
        rw [fw_cons, if_pos rfl, fw_eq_zero_of_not_mem hne, Int.add_zero]
      rw [hfw]
      simp only [expand, List.filter_cons]
      split
      · rename_i hpos
        simp only [List.flatMap_cons, List.count_append, List.count_replicate_self]
        rw [show (List.flatMap (fun p => List.replicate p.2.natAbs p.1) (List.filter (fun x => decide (x.2 > 0)) rs)) =
            expand rs (·.2 > 0) from rfl, count_expand_eq_zero_of_not_mem hne, Nat.add_zero]
        simp only [decide_eq_true_eq] at hpos
        rw [if_pos hpos]; omega
      · rename_i hnpos
        rw [show (List.flatMap (fun p => List.replicate p.2.natAbs p.1) (List.filter (fun x => decide (x.2 > 0)) rs)) =
            expand rs (·.2 > 0) from rfl, count_expand_eq_zero_of_not_mem hne]
        simp only [decide_eq_true_eq] at hnpos
        rw [if_neg hnpos]; rfl
    · rw [fw_cons, if_neg hap, Int.zero_add]
      have hrep : (List.replicate p.2.natAbs p.1).count a = 0 :=
        List.count_eq_zero.2 fun ha => hap (List.eq_of_mem_replicate ha).symm
      simp only [expand, List.filter_cons]
      split
      · simp only [List.flatMap_cons, List.count_append, hrep, Nat.zero_add]
        exact ih hrc
      · exact ih hrc

theorem count_expand_neg {cs : List (Bytes × Int)} (hc : DCanon cs) (a : Bytes) :
    ((expand cs (·.2 < 0)).count a : Int) = if fw cs a < 0 then - fw cs a else 0 := by
  induction cs with
  | nil => simp [expand, fw]
  | cons p rs ih =>
    have hpw := List.pairwise_cons.1 hc.1
    have hrc : DCanon rs := ⟨hpw.2, fun r hr => hc.2 r (by simp [hr])⟩
    have hne : ∀ r ∈ rs, r.1 ≠ p.1 := fun r hr he => by
      have hlt := hpw.1 r hr
      have hself : compare p.1 p.1 = .eq := Std.ReflCmp.compare_self
      rw [he, hself] at hlt; cases hlt
    by_cases hap : p.1 = a
    · subst hap
      have hfw : fw (p :: rs) p.1 = p.2 := by
        rw [fw_cons, if_pos rfl, fw_eq_zero_of_not_mem hne, Int.add_zero]
      rw [hfw]
      simp only [expand, List.filter_cons]
      split
      · rename_i hneg
        simp only [List.flatMap_cons, List.count_append, List.count_replicate_self]
        rw [show (List.flatMap (fun p => List.replicate p.2.natAbs p.1) (List.filter (fun x => decide (x.2 < 0)) rs)) =
            expand rs (·.2 < 0) from rfl, count_expand_eq_zero_of_not_mem hne, Nat.add_zero]
        simp only [decide_eq_true_eq] at hneg
        rw [if_pos hneg]; omega
      · rename_i hnneg
        rw [show (List.flatMap (fun p => List.replicate p.2.natAbs p.1) (List.filter (fun x => decide (x.2 < 0)) rs)) =
            expand rs (·.2 < 0) from rfl, count_expand_eq_zero_of_not_mem hne]
        simp only [decide_eq_true_eq] at hnneg
        rw [if_neg hnneg]; rfl
    · rw [fw_cons, if_neg hap, Int.zero_add]
      have hrep : (List.replicate p.2.natAbs p.1).count a = 0 :=
        List.count_eq_zero.2 fun ha => hap (List.eq_of_mem_replicate ha).symm
      simp only [expand, List.filter_cons]
      split
      · simp only [List.flatMap_cons, List.count_append, hrep, Nat.zero_add]
        exact ih hrc
      · exact ih hrc

theorem fw_prodOf_atomic {ns : List Bytes} (hne : ns ≠ []) (hat : ∀ a ∈ ns, IsDHAtom a) (a : Bytes) :
    fw (dhFactors (prodOf ns)) a = (ns.count a : Int) := by
  rcases ns with _ | ⟨x, _ | ⟨y, r⟩⟩
  · exact absurd rfl hne
  · simp only [prodOf, fw_atomic (hat x (by simp)), List.count_cons, List.count_nil, beq_iff_eq]
    by_cases h : x = a <;> simp [h]
  · simp only [prodOf, dhFactors_mult]
    exact fw_flatMap_atomic hat a

theorem mkMult_inv_prodOf {ns : List Bytes} (hne : ns ≠ []) (hat : ∀ a ∈ ns, IsDHAtom a)
    (hs : ns.Pairwise (fun a b => ule a b = true)) :
    mkMult [node "inv" [prodOf ns]] = node "inv" [prodOf ns] := by
  unfold mkMult
  rw [dhOfFactors_eq]
  have hcs := dhCollect_canon ([node "inv" [prodOf ns]].flatMap dhFactors)
  have hfw : ∀ a, fw (dhCollect ([node "inv" [prodOf ns]].flatMap dhFactors)) a = -(ns.count a : Int) := by
    intro a
    rw [fw_dhCollect]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, dhFactors_inv1, fw_map_neg,
      fw_prodOf_atomic hne hat]
  have hpos : expand (dhCollect ([node "inv" [prodOf ns]].flatMap dhFactors)) (·.2 > 0) = [] := by
    refine List.eq_nil_iff_forall_not_mem.2 fun a ha => ?_
    have hc := count_expand_pos hcs a
    rw [hfw a] at hc
    have : 0 < (expand (dhCollect ([node "inv" [prodOf ns]].flatMap dhFactors)) (·.2 > 0)).count a :=
      List.count_pos_iff.2 ha
    split at hc <;> omega
  have hneg_perm : (expand (dhCollect ([node "inv" [prodOf ns]].flatMap dhFactors)) (·.2 < 0)).Perm ns := by
    refine List.perm_iff_count.2 fun a => ?_
    have hc := count_expand_neg hcs a
    rw [hfw a] at hc
    split at hc <;> omega
  have hneg : expand (dhCollect ([node "inv" [prodOf ns]].flatMap dhFactors)) (·.2 < 0) = ns :=
    eq_of_sorted_perm (expand_pairwise_ule hcs _) hs hneg_perm
  rw [hpos, hneg]
  rcases ns with _ | ⟨x, r⟩
  · exact absurd rfl hne
  · rfl

theorem mkMult_atoms {L : List Bytes} (hlen : 2 ≤ L.length) (hat : ∀ a ∈ L, IsDHAtom a)
    (hs : L.Pairwise (fun a b => ule a b = true)) :
    mkMult [node "mult" L] = node "mult" L := by
  unfold mkMult
  rw [dhOfFactors_eq]
  have hcs := dhCollect_canon ([node "mult" L].flatMap dhFactors)
  have hfw : ∀ a, fw (dhCollect ([node "mult" L].flatMap dhFactors)) a = (L.count a : Int) := by
    intro a
    rw [fw_dhCollect]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, dhFactors_mult]
    exact fw_flatMap_atomic hat a
  have hneg : expand (dhCollect ([node "mult" L].flatMap dhFactors)) (·.2 < 0) = [] := by
    refine List.eq_nil_iff_forall_not_mem.2 fun a ha => ?_
    have hc := count_expand_neg hcs a
    rw [hfw a] at hc
    have : 0 < (expand (dhCollect ([node "mult" L].flatMap dhFactors)) (·.2 < 0)).count a :=
      List.count_pos_iff.2 ha
    split at hc <;> omega
  have hpos_perm : (expand (dhCollect ([node "mult" L].flatMap dhFactors)) (·.2 > 0)).Perm L := by
    refine List.perm_iff_count.2 fun a => ?_
    have hc := count_expand_pos hcs a
    rw [hfw a] at hc
    split at hc <;> omega
  have hpos : expand (dhCollect ([node "mult" L].flatMap dhFactors)) (·.2 > 0) = L :=
    eq_of_sorted_perm (expand_pairwise_ule hcs _) hs hpos_perm
  rw [hpos, hneg]
  rcases L with _ | ⟨x, _ | ⟨y, r⟩⟩
  · simp at hlen
  · simp at hlen
  · rfl

theorem mkMult_atoms_inv {L ps ns : List Bytes} (hps : ps ≠ []) (hns : ns ≠ [])
    (hatp : ∀ a ∈ ps, IsDHAtom a) (hatn : ∀ a ∈ ns, IsDHAtom a) (hdisj : ∀ a ∈ ps, a ∉ ns)
    (hsp : ps.Pairwise (fun a b => ule a b = true)) (hsn : ns.Pairwise (fun a b => ule a b = true))
    (hsL : L.Pairwise (fun a b => ule a b = true)) (hpL : L.Perm (ps ++ [node "inv" [prodOf ns]])) :
    mkMult [node "mult" L] = node "mult" L := by
  unfold mkMult
  rw [dhOfFactors_eq]
  have hcs := dhCollect_canon ([node "mult" L].flatMap dhFactors)
  have hfw : ∀ a, fw (dhCollect ([node "mult" L].flatMap dhFactors)) a = (ps.count a : Int) - (ns.count a : Int) := by
    intro a
    rw [fw_dhCollect]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, dhFactors_mult]
    have hperm_flat : (L.flatMap dhFactors).Perm ((ps ++ [node "inv" [prodOf ns]]).flatMap dhFactors) := by
      have go : ∀ {l1 l2 : List Bytes}, l1.Perm l2 → (l1.flatMap dhFactors).Perm (l2.flatMap dhFactors) := by
        intro l1 l2 hp
        induction hp with
        | nil => exact .refl _
        | cons x _ ih => simp only [List.flatMap_cons]; exact ih.append_left _
        | swap x y l =>
          simp only [List.flatMap_cons, ← List.append_assoc]
          exact List.perm_append_comm.append_right _
        | trans _ _ ih1 ih2 => exact ih1.trans ih2
      exact go hpL
    rw [fw_perm hperm_flat, List.flatMap_append, fw_append, fw_flatMap_atomic hatp a]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, dhFactors_inv1, fw_map_neg,
      fw_prodOf_atomic hns hatn]
    omega
  have hpos_perm : (expand (dhCollect ([node "mult" L].flatMap dhFactors)) (·.2 > 0)).Perm ps := by
    refine List.perm_iff_count.2 fun a => ?_
    have hc := count_expand_pos hcs a
    rw [hfw a] at hc
    by_cases hap : a ∈ ps
    · have han : ns.count a = 0 := List.count_eq_zero.2 (hdisj a hap)
      rw [han] at hc
      split at hc <;> omega
    · have hc0 : ps.count a = 0 := List.count_eq_zero.2 hap
      rw [hc0] at hc
      split at hc <;> omega
  have hneg_perm : (expand (dhCollect ([node "mult" L].flatMap dhFactors)) (·.2 < 0)).Perm ns := by
    refine List.perm_iff_count.2 fun a => ?_
    have hc := count_expand_neg hcs a
    rw [hfw a] at hc
    by_cases han : a ∈ ns
    · have hap : ps.count a = 0 := List.count_eq_zero.2 fun h => hdisj a h han
      rw [hap] at hc
      split at hc <;> omega
    · have hc0 : ns.count a = 0 := List.count_eq_zero.2 han
      rw [hc0] at hc
      split at hc <;> omega
  have hpos : expand (dhCollect ([node "mult" L].flatMap dhFactors)) (·.2 > 0) = ps :=
    eq_of_sorted_perm (expand_pairwise_ule hcs _) hsp hpos_perm
  have hneg : expand (dhCollect ([node "mult" L].flatMap dhFactors)) (·.2 < 0) = ns :=
    eq_of_sorted_perm (expand_pairwise_ule hcs _) hsn hneg_perm
  rw [hpos, hneg]
  rcases ps with _ | ⟨p0, ps'⟩
  · exact absurd rfl hps
  · rcases ns with _ | ⟨n0, ns'⟩
    · exact absurd rfl hns
    · simp only
      congr 1
      exact eq_of_sorted_perm (List.pairwise_mergeSort ule_trans ule_total _) hsL
        ((List.mergeSort_perm _ _).trans hpL.symm)

end DHHelpers

/-! ## Normal forms -/

section NormalForms

variable {FN PN : Type} [DecidableEq FN] [DecidableEq PN]
variable [Bytes.Def] [Bytes.Has AppF]
variable [Bytes.Has Literal.BytesPart.Functor] [Bytes.Has Random.BytesPart.Functor]
variable {sig : Signature} {fv' : FN → Bytes} {pv' : PN → Bytes}

/-- Permuting the elements of a pure AC chain preserves equality modulo `sig.acEquations`. -/
theorem eqAC_nest_perm (h : SubtermSig sig) {s : ACSym} (hs : s ∈ sig.flat)
    {L1 L2 : List (Msg FN PN)} (hp : L1.Perm L2) :
    Semantics.EqE sig.acEquations (nest (pureAC s) L1) (nest (pureAC s) L2) := by
  have hseq : ∀ r ∈ (pureAC s).eqs, r ∈ sig.acEquations := by
    intro r hr; rw [ACSym.eqs_eq] at hr; simp only [pureAC, List.append_nil] at hr
    exact h.acEqs_sub_acEquations hs r hr
  exact (eqE_iff _).2 (Tamarin.EqE.nest_perm hseq hp)

/-- Joining two nonempty pure AC chains equals applying `s.name` modulo `sig.acEquations`. -/
theorem eqAC_nest_append (h : SubtermSig sig) {s : ACSym} (hs : s ∈ sig.flat)
    {L1 L2 : List (Msg FN PN)} (h1 : L1 ≠ []) (h2 : L2 ≠ []) :
    Semantics.EqE sig.acEquations (.app s.name [nest (pureAC s) L1, nest (pureAC s) L2])
      (nest (pureAC s) (L1 ++ L2)) := by
  have hseq : ∀ r ∈ (pureAC s).eqs, r ∈ sig.acEquations := by
    intro r hr; rw [ACSym.eqs_eq] at hr; simp only [pureAC, List.append_nil] at hr
    exact h.acEqs_sub_acEquations hs r hr
  exact (eqE_iff _).2 (Tamarin.EqE.nest_append hseq (fun _ => ⟨h1, h2⟩))

/-- Every subterm of a message AC-equivalent to `c` is covered by a canonical `NF` subterm of `c`:
    non-flat subterms match a subterm `w` of `c` directly, and `s`-flat subterms match a maximal
    `s`-chain subterm `w = nest s L` of `c` whose elements contain the subterm's `s`-arguments. -/
def CoveredBy (sig : Signature) (fv' : FN → Bytes) (pv' : PN → Bytes) (c t : Msg FN PN) : Prop :=
  ((∀ s ∈ sig.flat, t.isSum s = false) →
    ∃ w, Tamarin.Sub w c ∧ Canonical sig.flat fv' pv' w ∧ NF sig (w.embedS sig.flat fv' pv') ∧
      w.embedS sig.flat fv' pv' = acVal sig fv' pv' t) ∧
  (∀ s ∈ sig.flat, t.isSum s = true →
    ∃ w L, Tamarin.Sub w c ∧ w = nest s L ∧ Canonical sig.flat fv' pv' w ∧
      NF sig (w.embedS sig.flat fv' pv') ∧ L.length ≠ 1 ∧ (s.unit.isSome = true → L ≠ []) ∧
      (∀ x ∈ L, Canonical sig.flat fv' pv' x) ∧ (∀ x ∈ L, x.IsElem s) ∧
      s.Ordered (L.map (Term.embedS sig.flat fv' pv')) ∧
      ∃ rest, (L.map (Term.embedS sig.flat fv' pv')).Perm (acArgs (pureAC s) (acVal sig fv' pv' t) ++ rest))

/-- A subterm `w` of `c` with `w.embedS = acVal t` witnesses `CoveredBy c t`. -/
theorem coveredBy_of_sub (hd : AtomEmbedding fv' pv') (h : SubtermSig sig) {c w t : Msg FN PN}
    (hw : Tamarin.Sub w c) (hcw : Canonical sig.flat fv' pv' w) (hnfw : NF sig (w.embedS sig.flat fv' pv'))
    (htbin : t.SumBinary sig.flat) (heq : w.embedS sig.flat fv' pv' = acVal sig fv' pv' t) :
    CoveredBy sig fv' pv' c t := by
  refine ⟨fun _ => ⟨w, hw, hcw, hnfw, heq⟩, fun s hs hts => ?_⟩
  have hS := h.norm.syms
  -- Since `t.isSum s = true` and `t.SumBinary sig.flat`, `acVal t = node s.name K` with `K.length ≥ 2`.
  cases t using Msg.cases with
  | fresh n => simp [Term.isSum] at hts
  | pub p => simp [Term.isSum] at hts
  | app f args =>
    obtain rfl : f = s.name := by simpa [Term.isSum] using hts
    obtain ⟨hlen, hargs⟩ := sumBinary_app_iff.1 htbin
    obtain ⟨a, b, rfl⟩ : ∃ a b, args = [a, b] := by
      match args, hlen s hs rfl with
      | [a, b], _ => exact ⟨a, b, rfl⟩
    have hna := (acVal_elems hd h hs a).2.2.2 (hargs a (by simp))
    have hnb := (acVal_elems hd h hs b).2.2.2 (hargs b (by simp))
    have hnode : ∃ K, acVal sig fv' pv' (.app s.name [a, b]) = node s.name K := by
      rw [acVal_app_sum h hs, mkAC_eq_ofElems]
      simp only [List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      have hnorm : ∀ l : List Bytes, (pureAC s).norm l = l.mergeSort ule := fun _ => rfl
      rw [hnorm]
      generalize hL : (acArgs (pureAC s) (acVal sig fv' pv' a) ++ acArgs (pureAC s) (acVal sig fv' pv' b)).mergeSort ule = L
      have hlenL : 2 ≤ L.length := by
        rw [← hL, List.length_mergeSort, List.length_append]
        have := List.length_pos_iff.2 hna
        have := List.length_pos_iff.2 hnb
        omega
      rcases L with _ | ⟨x, _ | ⟨y, r⟩⟩
      · simp at hlenL
      · simp at hlenL
      · exact ⟨x :: y :: r, ACSym.ofElems_cons_cons ..⟩
    obtain ⟨K, hK⟩ := hnode
    rw [hK] at heq
    cases hcw with
    | fresh n =>
      have := congrArg (fun b => b.view? AppF) heq
      simp [Term.embedS, hd.fv_app, node_view] at this
    | pub p =>
      have := congrArg (fun b => b.view? AppF) heq
      simp [Term.embedS, hd.pv_app, node_view] at this
    | app g gargs hg _ =>
      rw [embedS_app hg] at heq
      exact absurd (node_inj heq).1 (fun e => sumOf_none.1 hg s hs e.symm)
    | sum s' L hs' hl hne hcL heL hoL =>
      rw [embedS_nest_node hd hS hs' heL hl hne] at heq
      obtain ⟨hname, hLK⟩ := node_inj heq
      have hs_eq : s' = s := hS.name_inj s' hs' s hs hname
      subst hs_eq
      refine ⟨nest s' L, L, hw, rfl, .sum s' L hs' hl hne hcL heL hoL, hnfw, hl, hne, hcL, heL, hoL, [], ?_⟩
      rw [List.append_nil, hK, show s'.name = (pureAC s').name from rfl, acArgs_sum (pureAC s'), hLK]

/-- `CoveredBy c t` passes from an application `.app f args` to every argument `a ∈ args`. -/
theorem coveredBy_arg (hd : AtomEmbedding fv' pv') (h : SubtermSig sig) {c : Msg FN PN}
    {f : String} {args : List (Msg FN PN)} {a : Msg FN PN} (ha : a ∈ args)
    (hbin : (Term.app f args : Msg FN PN).SumBinary sig.flat)
    (hcov : CoveredBy sig fv' pv' c (.app f args)) : CoveredBy sig fv' pv' c a := by
  have hS := h.norm.syms
  have habin : a.SumBinary sig.flat := (sumBinary_app_iff.1 hbin).2 a ha
  cases hsf : sumOf sig.flat f with
  | none =>
    have hnf : ∀ s ∈ sig.flat, (Term.app f args : Msg FN PN).isSum s = false := fun s hs => by
      simp only [Term.isSum, beq_eq_false_iff_ne, ne_eq]
      exact fun e => sumOf_none.1 hsf s hs e.symm
    obtain ⟨w, hw, hcw, hnfw, heq⟩ := hcov.1 hnf
    have hnode : ∃ bs, acVal sig fv' pv' (.app f args) = node f bs := by
      by_cases hbe : sig.dh = true ∧ sig.bp = true ∧ f = "em"
      · obtain ⟨hdh, hbp, rfl⟩ := hbe
        cases args with
        | nil => exact ⟨[], by simp [acVal, h.sumOf_flatPure_none_iff.2 hsf, hdh, hbp]⟩
        | cons x r =>
          cases r with
          | nil => exact ⟨[acVal sig fv' pv' x], by simp [acVal, h.sumOf_flatPure_none_iff.2 hsf, hdh, hbp]⟩
          | cons y r' =>
            cases r' with
            | nil => rw [acVal_app_em h hdh hbp]; split <;> exact ⟨_, rfl⟩
            | cons z r'' =>
              exact ⟨acVal sig fv' pv' x :: acVal sig fv' pv' y :: acVal sig fv' pv' z :: r''.map (acVal sig fv' pv'),
                by simp only [acVal, h.sumOf_flatPure_none_iff.2 hsf, hdh, hbp, Bool.true_and, beq_self_eq_true, ↓reduceIte, List.map_cons]⟩
      · exact ⟨_, acVal_app_other h hsf (fun hdh hbp he => hbe ⟨hdh, hbp, he⟩) args⟩
    have hw_app : ∃ wargs, w = .app f wargs ∧
        (∀ x ∈ wargs, Canonical sig.flat fv' pv' x) ∧
        (∀ x ∈ wargs, NF sig (x.embedS sig.flat fv' pv')) ∧
        w.embedS sig.flat fv' pv' = node f (wargs.map (Term.embedS sig.flat fv' pv')) := by
      cases hcw with
      | fresh n =>
        exfalso
        obtain ⟨bs, hbs⟩ := hnode
        rw [hbs] at heq
        have := congrArg (fun b => b.view? AppF) heq
        simp [Term.embedS, hd.fv_app, node_view] at this
      | pub p =>
        exfalso
        obtain ⟨bs, hbs⟩ := hnode
        rw [hbs] at heq
        have := congrArg (fun b => b.view? AppF) heq
        simp [Term.embedS, hd.pv_app, node_view] at this
      | app g wargs hg hcwa =>
        obtain ⟨bs, hbs⟩ := hnode
        rw [embedS_app hg, hbs] at heq
        obtain rfl : g = f := (node_inj heq).1
        rw [embedS_app hg] at hnfw
        refine ⟨wargs, rfl, hcwa, fun x hx =>
          ⟨fun hdh => (DHC_node_iff.1 (hnfw.1 hdh)).2 _ (List.mem_map_of_mem hx),
           fun hdh hbp => (BPC_node_iff.1 (hnfw.2 hdh hbp)).2 _ (List.mem_map_of_mem hx)⟩, embedS_app hg wargs⟩
      | sum s L hs hl hne _ heL _ =>
        exfalso
        obtain ⟨bs, hbs⟩ := hnode
        rw [embedS_nest_node hd hS hs heL hl hne, hbs] at heq
        exact sumOf_none.1 hsf s hs (node_inj heq).1
    obtain ⟨wargs, rfl, hcwa, hnfwa, hwemb⟩ := hw_app
    rw [hwemb] at heq
    have hmem : acVal sig fv' pv' a ∈ wargs.map (Term.embedS sig.flat fv' pv') := by
      by_cases hbe : sig.dh = true ∧ sig.bp = true ∧ f = "em"
      · obtain ⟨hdh, hbp, rfl⟩ := hbe
        cases args with
        | nil => cases ha
        | cons x r =>
          cases r with
          | nil =>
            simp only [acVal, h.sumOf_flatPure_none_iff.2 hsf, hdh, hbp, Bool.true_and,
              beq_self_eq_true, ↓reduceIte, List.map_cons, List.map_nil] at heq
            rw [(node_inj heq).2]
            simp only [List.mem_singleton] at ha; subst ha; simp
          | cons y r' =>
            cases r' with
            | nil =>
              rw [acVal_app_em h hdh hbp] at heq
              simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
              split at heq <;> · rw [(node_inj heq).2]; rcases ha with rfl | rfl <;> simp
            | cons z r'' =>
              simp only [acVal, h.sumOf_flatPure_none_iff.2 hsf, hdh, hbp, Bool.true_and,
                beq_self_eq_true, ↓reduceIte, List.map_cons] at heq
              rw [(node_inj heq).2]
              have := List.mem_map_of_mem (f := acVal sig fv' pv') ha
              simpa using this
      · rw [acVal_app_other h hsf (fun hdh hbp he => hbe ⟨hdh, hbp, he⟩)] at heq
        rw [(node_inj heq).2]
        exact List.mem_map_of_mem ha
    obtain ⟨wa, hwa, hwa_eq⟩ := List.mem_map.1 hmem
    exact coveredBy_of_sub hd h ((Tamarin.Sub.arg hwa (.refl _)).trans hw) (hcwa wa hwa) (hnfwa wa hwa) habin hwa_eq
  | some s =>
    obtain ⟨hs, rfl⟩ := sumOf_some hsf
    obtain ⟨w, L, hw, rfl, hcw, hnfw, hl, hne, hcL, heL, hoL, rest, hperm⟩ :=
      hcov.2 s hs (by simp [Term.isSum])
    -- `acArgs (pureAC s) (acVal (.app s.name args))` is a permutation of `(args.map acVal).flatMap (acArgs (pureAC s))`.
    have hperm_app : (acArgs (pureAC s) (acVal sig fv' pv' (.app s.name args))).Perm
        ((args.map (acVal sig fv' pv')).flatMap (acArgs (pureAC s))) := by
      rw [acVal_app_sum h hs, acArgs_mkAC, pureAC_norm]
      · exact List.mergeSort_perm _ _
      · intro b hb
        obtain ⟨x, -, rfl⟩ := List.mem_map.1 hb
        exact (acVal_elems hd h hs x).1
    obtain ⟨pre, post, rfl⟩ := List.append_of_mem ha
    have hperm_a : ((pre ++ a :: post).map (acVal sig fv' pv')).flatMap (acArgs (pureAC s))
        |>.Perm (acArgs (pureAC s) (acVal sig fv' pv' a) ++
          ((pre ++ post).map (acVal sig fv' pv')).flatMap (acArgs (pureAC s))) := by
      simp only [List.map_append, List.map_cons, List.flatMap_append, List.flatMap_cons]
      refine (List.perm_append_comm.trans ?_)
      simp only [List.append_assoc]
      exact List.Perm.append_left _ List.perm_append_comm
    have hpermL : (L.map (Term.embedS sig.flat fv' pv')).Perm
        (acArgs (pureAC s) (acVal sig fv' pv' a) ++
          (((pre ++ post).map (Term.embedS sig.flat fv' pv')).flatMap (acArgs (pureAC s)) |> fun _ =>
            ((pre ++ post).map (acVal sig fv' pv')).flatMap (acArgs (pureAC s)) ++ rest)) := by
      refine hperm.trans ?_
      rw [← List.append_assoc]
      exact (hperm_app.trans hperm_a).append_right rest
    by_cases has : a.isSum s = true
    · refine ⟨fun hno => absurd has (by simp [hno s hs]), fun s' hs' has' => ?_⟩
      have heqs : s' = s := by
        cases a using Msg.cases with
        | fresh _ => simp [Term.isSum] at has
        | pub _ => simp [Term.isSum] at has
        | app g _ =>
          simp only [Term.isSum, beq_iff_eq] at has has'
          exact hS.name_inj s' hs' s hs (has'.symm.trans has)
      subst heqs
      exact ⟨nest s' L, L, hw, rfl, hcw, hnfw, hl, hne, hcL, heL, hoL, _, hpermL⟩
    · have has_false : a.isSum s = false := Bool.eq_false_iff.2 has
      rw [acArgs_acVal_of_not_sum hd h hs habin has_false] at hpermL
      have hmem : acVal sig fv' pv' a ∈ L.map (Term.embedS sig.flat fv' pv') :=
        hpermL.mem_iff.2 (by simp)
      obtain ⟨x, hxL, hx_eq⟩ := List.mem_map.1 hmem
      have hxsub : Tamarin.Sub x (nest s L) :=
        sub_of_mem_nestElems (s := s) (by rw [nestElems_nest heL]; exact hxL)
      rw [embedS_nest_node hd hS hs heL hl hne] at hnfw
      have hnfx : NF sig (x.embedS sig.flat fv' pv') :=
        ⟨fun hdh => (DHC_node_iff.1 (hnfw.1 hdh)).2 _ (List.mem_map_of_mem hxL),
         fun hdh hbp => (BPC_node_iff.1 (hnfw.2 hdh hbp)).2 _ (List.mem_map_of_mem hxL)⟩
      exact coveredBy_of_sub hd h (hxsub.trans hw) (hcL x hxL) hnfx habin hx_eq

/-- `CoveredBy c t` descends to every subterm of `t`. -/
theorem coveredBy_sub (hd : AtomEmbedding fv' pv') (h : SubtermSig sig) {c u t : Msg FN PN}
    (hsub : Tamarin.Sub u t) (htbin : t.SumBinary sig.flat) (hcov : CoveredBy sig fv' pv' c t) :
    CoveredBy sig fv' pv' c u := by
  induction hsub with
  | refl => exact hcov
  | arg ha _ ih =>
    exact ih ((sumBinary_app_iff.1 htbin).2 _ ha) (coveredBy_arg hd h ha htbin hcov)

/-- Helper: a list with at least two occurrences of the same value cannot be strictly ordered. -/
theorem not_pairwise_lt_of_perm_dup {L rest : List Bytes} {b : Bytes}
    (hord : L.Pairwise (fun x y => compare x y = .lt)) (hp : L.Perm (b :: b :: rest)) : False := by
  have hnd : L.Nodup := hord.imp fun {x y} hlt he => by
    have hself : compare y y = .eq := Std.ReflCmp.compare_self
    rw [he, hself] at hlt; cases hlt
  have hnd' : (b :: b :: rest).Nodup := (List.Perm.nodup_iff hp).1 hnd
  rw [List.nodup_cons] at hnd'
  exact hnd'.1 (by simp)

/-- Helper: for a `DHC` product `M`, `M` cannot contain `node "one" []`, cannot contain two
    `node "inv" [_]` elements, and cannot contain both `node "inv" [prodOf ns]` and any element of `ns`. -/
theorem dhc_mult_no_one {M : List Bytes} (hdhc : DHC (node "mult" M)) (hmem : node "one" [] ∈ M) : False := by
  rcases dhc_mult_shape hdhc with hat | ⟨ps, ns, -, -, hatp, -, -, hp⟩
  · exact isDHAtom_not_one (hat _ hmem) rfl
  · rcases List.mem_append.1 (hp.mem_iff.1 hmem) with h1 | h1
    · exact isDHAtom_not_one (hatp _ h1) rfl
    · simp only [List.mem_singleton] at h1
      exact absurd (node_inj h1).1 (by decide)

theorem dhc_mult_no_two_inv {M rest : List Bytes} {x y : Bytes} (hdhc : DHC (node "mult" M))
    (hp : M.Perm (node "inv" [x] :: node "inv" [y] :: rest)) : False := by
  rcases dhc_mult_shape hdhc with hat | ⟨ps, ns, -, -, hatp, -, -, hp2⟩
  · exact isDHAtom_not_inv (x := x) (hat _ (hp.mem_iff.2 (by simp))) rfl
  · have hperm : (ps ++ [node "inv" [prodOf ns]]).Perm (node "inv" [x] :: node "inv" [y] :: rest) :=
      hp2.symm.trans hp
    have h1 : node "inv" [x] ∈ ps ++ [node "inv" [prodOf ns]] := hperm.mem_iff.2 (by simp)
    rcases List.mem_append.1 h1 with hm | hm
    · exact isDHAtom_not_inv (x := x) (hatp _ hm) rfl
    · simp only [List.mem_singleton] at hm
      rw [hm] at hperm
      have hperm' : (node "inv" [prodOf ns] :: ps).Perm (node "inv" [prodOf ns] :: node "inv" [y] :: rest) :=
        List.perm_append_comm.trans hperm
      exact isDHAtom_not_inv (x := y) (hatp _ (hperm'.cons_inv.mem_iff.2 (by simp))) rfl

theorem dhc_mult_inv_disjoint {M rest : List Bytes} {x a : Bytes} (hdhc : DHC (node "mult" M))
    (hp : M.Perm (node "inv" [x] :: a :: rest)) :
    ∃ ns, ns ≠ [] ∧ (∀ z ∈ ns, IsDHAtom z) ∧ x = prodOf ns ∧ a ∉ ns := by
  rcases dhc_mult_shape hdhc with hat | ⟨ps, ns, -, hns, hatp, hatn, hdisj, hp2⟩
  · exact absurd rfl (isDHAtom_not_inv (x := x) (hat _ (hp.mem_iff.2 (by simp))))
  · have hperm : (ps ++ [node "inv" [prodOf ns]]).Perm (node "inv" [x] :: a :: rest) :=
      hp2.symm.trans hp
    have h1 : node "inv" [x] ∈ ps ++ [node "inv" [prodOf ns]] := hperm.mem_iff.2 (by simp)
    rcases List.mem_append.1 h1 with hm | hm
    · exact absurd rfl (isDHAtom_not_inv (x := x) (hatp _ hm))
    · simp only [List.mem_singleton] at hm
      obtain ⟨-, hxs⟩ := node_inj hm
      simp only [List.cons.injEq, and_true] at hxs
      rw [hm] at hperm
      have hperm' : (node "inv" [prodOf ns] :: ps).Perm (node "inv" [prodOf ns] :: a :: rest) :=
        List.perm_append_comm.trans hperm
      exact ⟨ns, hns, hatn, hxs, hdisj a (hperm'.cons_inv.mem_iff.2 (by simp))⟩

theorem mem_ns_of_mem_acArgs_prodOf {ns : List Bytes} (hns : ns ≠ []) (hatn : ∀ z ∈ ns, IsDHAtom z)
    {a : Bytes} (h1 : a ∈ acArgs (pureAC multSym) (prodOf ns)) : a ∈ ns := by
  rcases ns with _ | ⟨n0, _ | ⟨n1, r⟩⟩
  · exact absurd rfl hns
  · simp only [prodOf] at h1
    have ha0 : acArgs (pureAC multSym) n0 = [n0] := by
      cases hv : n0.view? AppF with
      | none => simp [acArgs, hv]
      | some v =>
        have hne : v.sym ≠ "mult" := fun he => by
          have := eq_node_of_view' hv; rw [he] at this
          exact isDHAtom_not_mult (hatn n0 (by simp)) this
        simp [acArgs, hv, pureAC, multSym, hne]
    rw [ha0, List.mem_singleton] at h1; simp [h1]
  · simp only [prodOf] at h1
    rw [show ("mult" : String) = (pureAC multSym).name from rfl, acArgs_sum (pureAC multSym)] at h1
    exact h1

/-- **A canonical irreducible message with `NF` and `SumBinary` is in normal form**: no message
    equal to it modulo `sig.acEquations` contains an instance of a left-hand side of
    `sig.rewriteRules`. -/
theorem normalForm_of_canonical (hd : AtomEmbedding fv' pv') (h : SubtermSig sig) {c : Msg FN PN}
    (hc : Canonical sig.flat fv' pv' c) (hirr : Irreducible sig.rules c)
    (hnf : NF sig (c.embedS sig.flat fv' pv')) (hbin : c.SumBinary sig.flat) :
    NormalForm sig c := by
  classical
  rw [normalForm_iff_rules]
  intro m' hm' u hu e he θ heq
  have hS := h.norm.syms
  have hm'bin : m'.SumBinary sig.flat := (h.sumBinary_iff hm').1 hbin
  have hubin : u.SumBinary sig.flat := Term.SumBinary.sub (sub_iff.2 hu) hm'bin
  have hval : acVal sig fv' pv' m' = c.embedS sig.flat fv' pv' := by
    rw [← acVal_respects hd h hm', acVal_canonical hd h hc hnf]
  have hcov_m' : CoveredBy sig fv' pv' c m' :=
    coveredBy_of_sub hd h (.refl _) hc hnf hm'bin hval.symm
  have hcov : CoveredBy sig fv' pv' c u :=
    coveredBy_sub hd h (sub_iff.2 hu) hm'bin hcov_m'
  -- Helper for XOR / user-AC-with-unit rules (identical shape for both)
  have hunit_rules : ∀ {s : ACSym} {un : String}, s ∈ sig.flat → s.unit = some un →
      (e = ⟨.app s.name [.var 0, .app un []], .var 0⟩ ∨
       e = ⟨.app s.name [.var 0, .var 0], .app un []⟩ ∨
       e = ⟨.app s.name [.app s.name [.var 0, .var 1], .var 0], .var 1⟩) → False := by
    intro s un hs hsu hcase
    have hsp : pureAC s ∈ sig.flatPure := List.mem_map_of_mem hs
    have hord_lt : ∀ {L : List Bytes}, s.Ordered L → L.Pairwise (fun a b => compare a b = .lt) := by
      intro L ho; simpa [ACSym.Ordered, hsu] using ho
    rcases hcase with rfl | rfl | rfl
    · -- `s(x, un) -> x`
      simp only [EquationTerm.inst_var, EquationTerm.inst_app, List.map_cons, List.map_nil] at heq
      subst heq
      obtain ⟨w, L, -, -, -, -, -, -, -, heL, -, rest, hp⟩ := hcov.2 s hs (by simp [Term.isSum])
      have hperm_app : (acArgs (pureAC s) (acVal sig fv' pv' (.app s.name [θ 0, .app un []]))).Perm
          (acArgs (pureAC s) (acVal sig fv' pv' (θ 0)) ++ acArgs (pureAC s) (acVal sig fv' pv' (.app un []))) := by
        rw [acVal_app_sum h hs, acArgs_mkAC, pureAC_norm]
        · simpa using List.mergeSort_perm _ _
        · intro b hb
          simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hb
          rcases hb with rfl | rfl <;> exact (acVal_elems hd h hs _).1
      have hun_val : acVal sig fv' pv' (.app un []) = node un [] :=
        acVal_app_other h (h.sumOf_flatPure_none_iff.1 (h.flat_unit_not_flat hs hsu))
          (h.flat_unit_ne_em hs hsu) []
      have hun_args : acArgs (pureAC s) (node un []) = [node un []] := by
        have hne : un ≠ s.name := fun he => sumOf_none.1 (h.flat_unit_not_flat hs hsu) (pureAC s) hsp he.symm
        simp [acArgs, node_view, pureAC, hne]
      have hmem : node un [] ∈ L.map (Term.embedS sig.flat fv' pv') := by
        refine (hp.trans (hperm_app.append_right rest)).mem_iff.2 ?_
        rw [hun_val, hun_args]; simp
      obtain ⟨x, hxL, hx_eq⟩ := List.mem_map.1 hmem
      have hnotu := (heL x hxL).2
      cases x using Msg.cases with
      | fresh n =>
        have := congrArg (fun b => b.view? AppF) hx_eq
        simp [Term.embedS, hd.fv_app, node_view] at this
      | pub p =>
        have := congrArg (fun b => b.view? AppF) hx_eq
        simp [Term.embedS, hd.pv_app, node_view] at this
      | app g gargs =>
        have hnf_g : sumOf sig.flat g = none := by
          cases hsg : sumOf sig.flat g with
          | none => rfl
          | some s' =>
            exfalso
            obtain ⟨hs', rfl⟩ := sumOf_some hsg
            simp only [Term.embedS, hsg] at hx_eq
            have hgn : s'.name = un := (node_inj hx_eq).1
            exact sumOf_none.1 (h.flat_unit_not_flat hs hsu) (pureAC s') (List.mem_map_of_mem hs') hgn
        rw [embedS_app hnf_g] at hx_eq
        obtain ⟨rfl, hnil⟩ := node_inj hx_eq
        have : gargs = [] := List.map_eq_nil_iff.1 hnil
        subst this
        simp [Term.isUnit, hsu] at hnotu
    · -- `s(x, x) -> un`
      simp only [EquationTerm.inst_var, EquationTerm.inst_app, List.map_cons, List.map_nil] at heq
      subst heq
      obtain ⟨-, L, -, -, -, -, -, -, -, -, hoL, rest, hp⟩ := hcov.2 s hs (by simp [Term.isSum])
      have h0bin : (θ 0).SumBinary sig.flat := (sumBinary_app_iff.1 hubin).2 (θ 0) (by simp)
      have hne0 := (acVal_elems hd h hs (θ 0)).2.2.2 h0bin
      obtain ⟨b, A', hA⟩ := List.exists_cons_of_ne_nil hne0
      have hperm_app : (acArgs (pureAC s) (acVal sig fv' pv' (.app s.name [θ 0, θ 0]))).Perm
          (acArgs (pureAC s) (acVal sig fv' pv' (θ 0)) ++ acArgs (pureAC s) (acVal sig fv' pv' (θ 0))) := by
        rw [acVal_app_sum h hs, acArgs_mkAC, pureAC_norm]
        · simpa using List.mergeSort_perm _ _
        · intro x hx
          simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl <;> exact (acVal_elems hd h hs _).1
      have hdup : (L.map (Term.embedS sig.flat fv' pv')).Perm (b :: b :: (A' ++ A' ++ rest)) := by
        refine hp.trans ((hperm_app.append_right rest).trans ?_)
        rw [hA]
        simp only [List.cons_append, List.append_assoc]
        exact List.Perm.cons b (List.perm_middle.trans (by simp [List.append_assoc]))
      exact not_pairwise_lt_of_perm_dup (hord_lt hoL) hdup
    · -- `s(s(x, y), x) -> y`
      simp only [EquationTerm.inst_var, EquationTerm.inst_app, List.map_cons, List.map_nil] at heq
      subst heq
      obtain ⟨-, L, -, -, -, -, -, -, -, -, hoL, rest, hp⟩ := hcov.2 s hs (by simp [Term.isSum])
      have h0bin : (θ 0).SumBinary sig.flat :=
        (sumBinary_app_iff.1 hubin).2 (θ 0) (by simp)
      have hne0 := (acVal_elems hd h hs (θ 0)).2.2.2 h0bin
      obtain ⟨b, A', hA⟩ := List.exists_cons_of_ne_nil hne0
      have hperm_inner : (acArgs (pureAC s) (acVal sig fv' pv' (.app s.name [θ 0, θ 1]))).Perm
          (acArgs (pureAC s) (acVal sig fv' pv' (θ 0)) ++ acArgs (pureAC s) (acVal sig fv' pv' (θ 1))) := by
        rw [acVal_app_sum h hs, acArgs_mkAC, pureAC_norm]
        · simpa using List.mergeSort_perm _ _
        · intro x hx
          simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl <;> exact (acVal_elems hd h hs _).1
      have hperm_outer : (acArgs (pureAC s) (acVal sig fv' pv' (.app s.name [.app s.name [θ 0, θ 1], θ 0]))).Perm
          (acArgs (pureAC s) (acVal sig fv' pv' (.app s.name [θ 0, θ 1])) ++ acArgs (pureAC s) (acVal sig fv' pv' (θ 0))) := by
        rw [acVal_app_sum h hs, acArgs_mkAC, pureAC_norm]
        · simpa using List.mergeSort_perm _ _
        · intro x hx
          simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl <;> exact (acVal_elems hd h hs _).1
      have hdup : (L.map (Term.embedS sig.flat fv' pv')).Perm
          (b :: b :: (A' ++ acArgs (pureAC s) (acVal sig fv' pv' (θ 1)) ++ A' ++ rest)) := by
        refine hp.trans (((hperm_outer.trans (hperm_inner.append_right _)).append_right rest).trans ?_)
        rw [hA]
        simp only [List.cons_append, List.append_assoc]
        refine List.Perm.cons b ?_
        rw [← List.append_assoc A']
        exact List.perm_middle.trans (by simp [List.append_assoc])
      exact not_pairwise_lt_of_perm_dup (hord_lt hoL) hdup
  -- Split on the 5 sources of `e ∈ sig.rewriteRules`
  rcases mem_rewriteRules.1 he with hst | ⟨hx, hxr⟩ | ⟨hdh, hdhr⟩ | ⟨hdh, hbp, hbpr⟩ | ⟨s, hsac, hacr⟩
  · -- 1. `e ∈ sig.stated`
    have her : e ∈ sig.rules := Signature.stated_sub hst
    obtain ⟨g, ps, hl, hg⟩ := h.norm.normRules.lhsNot e her
    have hav := (h.norm.free e her).1
    rw [hl] at heq hav
    have hroot : ∀ s ∈ sig.flat, u.isSum s = false := by
      intro s hs
      rw [heq, EquationTerm.inst_app]
      simp only [Term.isSum, beq_eq_false_iff_ne, ne_eq]
      intro hgs
      exact sumOf_none.1 (h.not_normSym_not_flat hg) (pureAC s) (List.mem_map_of_mem hs) hgs.symm
    obtain ⟨w, hw, hcw, -, hew⟩ := hcov.1 hroot
    have ⟨hcwp, hweqp⟩ := canonical_to_flatPure hd h hcw
    have hex := fun n => exists_acCanonical hd h (θ n)
    let θc : Nat → Msg FN PN := fun n => Classical.choose (hex n)
    have hθc : ∀ n, Canonical sig.flatPure fv' pv' (θc n) ∧
        acVal sig fv' pv' (θ n) = (θc n).embedS sig.flatPure fv' pv' :=
      fun n => ⟨(Classical.choose_spec (hex n)).1, (Classical.choose_spec (hex n)).2.2.1⟩
    have hclosed : Flat.AppClosed sig.normSyms (Canonical sig.flatPure fv' pv') :=
      { app := fun f' args' hf' ha' => .app f' args' (h.not_normSym_not_flat hf') ha'
        args := fun f' args' hf' hc' => hc'.app_args h.flatPure_syms rfl (h.not_normSym_not_flat hf') }
    have hcan : ∀ p : EquationTerm, p.avoids sig.normSyms = true → Canonical sig.flatPure fv' pv' (p.inst θc) :=
      fun p hp => Flat.inst_pres hclosed θc (fun n => (hθc n).1) p hp
    have key : ∀ p : EquationTerm, p.avoids sig.normSyms = true →
        acVal sig fv' pv' (p.inst θ) = (p.inst θc).embedS sig.flatPure fv' pv' := by
      intro p
      induction p using EquationTerm.ind with
      | hvar n => intro _; simp only [EquationTerm.inst_var]; exact (hθc n).2
      | happ f' qs ih =>
        intro ha
        obtain ⟨hf'N, hqa⟩ := EquationTerm.avoids_app ha
        have hfp := h.not_normSym_not_flat hf'N
        rw [EquationTerm.inst_app, EquationTerm.inst_app,
          acVal_app_other h (h.sumOf_flatPure_none_iff.1 hfp) (h.not_normSym_ne_em hf'N),
          embedS_app hfp, List.map_map, List.map_map]
        congr 1
        exact List.map_congr_left fun q hq => ih q hq (hqa q hq)
    have hwi : w = EquationTerm.inst θc (.app g ps) :=
      hcwp.embedS_inj hd h.flatPure_syms (hcan _ hav) (by rw [hweqp, hew, heq, key _ hav])
    have hstep : Step sig.rules w (e.rhs.inst θc) := by
      rw [hwi, ← hl]; exact .root her θc
    obtain ⟨t', ht'⟩ := hw.step hstep
    exact hirr t' ht'
  · -- 2. `sig.xor = true ∧ e ∈ xorRewriteRules`
    have hxs : xorSym ∈ sig.flat := Signature.mem_flat.2 (.inl (List.mem_append_left _ (by simp [Signature.sums, hx])))
    rw [xorRewriteRules_eq] at hxr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hxr
    exact hunit_rules hxs rfl (hxr.imp id .inl)
  · -- 3. `sig.dh = true ∧ e ∈ dhRewriteRules`
    have hms : multSym ∈ sig.flat := Signature.mem_flat.2 (.inr ⟨hdh, rfl⟩)
    -- Helper for `mult`-rooted DH rules: `acArgs` of a `mult` application contains its factors' `acArgs`
    have hmult_args : ∀ a b : Msg FN PN,
        (acArgs (pureAC multSym) (acVal sig fv' pv' (.app "mult" [a, b]))).Perm
          (acArgs (pureAC multSym) (acVal sig fv' pv' a) ++ acArgs (pureAC multSym) (acVal sig fv' pv' b)) := by
      intro a b
      rw [show ("mult" : String) = multSym.name from rfl, acVal_app_sum h hms, acArgs_mkAC, pureAC_norm]
      · simpa using List.mergeSort_perm _ _
      · intro x hx
        simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl <;> exact (acVal_elems hd h hms _).1
    have hdh_nonflat : ∀ {f : String}, f ∈ ["exp", "inv", "one", "DH_neutral"] →
        ∀ args, acVal sig fv' pv' (.app f args) = node f (args.map (acVal sig fv' pv')) := by
      intro f hf args
      have hne_em : sig.dh = true → sig.bp = true → f ≠ "em" := fun _ _ he => by
        subst he; simp at hf
      exact acVal_app_other h (h.sumOf_flatPure_none_iff.1 (h.dh_nonFlat_not_flat hdh hf)) hne_em args
    have hdh_notsum : ∀ {f : String}, f ∈ ["exp", "inv", "one", "DH_neutral"] →
        ∀ args, ∀ s ∈ sig.flat, (Term.app f args : Msg FN PN).isSum s = false := by
      intro f hf args s hs
      simp only [Term.isSum, beq_eq_false_iff_ne, ne_eq]
      exact fun he => sumOf_none.1 (h.dh_nonFlat_not_flat hdh hf) (pureAC s) (List.mem_map_of_mem hs) he.symm
    have hinv_acArgs : ∀ a : Msg FN PN,
        acArgs (pureAC multSym) (node "inv" [acVal sig fv' pv' a]) = [node "inv" [acVal sig fv' pv' a]] := by
      intro a; simp [acArgs, node_view, pureAC, multSym]
    have hone_acArgs : acArgs (pureAC multSym) (node "one" []) = [node "one" []] := by
      simp [acArgs, node_view, pureAC, multSym]
    rw [dhRewriteRules_eq] at hdhr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hdhr
    rcases hdhr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · -- DH 1: `exp(exp(x, y), z) -> exp(x, mult(y, z))`
      simp only [EquationTerm.inst_var, EquationTerm.inst_app, List.map_cons, List.map_nil] at heq; subst heq
      obtain ⟨w, -, -, hnfw, hew⟩ := hcov.1 (hdh_notsum (by simp) _)
      have hdhc := hnfw.1 hdh
      rw [hew, hdh_nonflat (by simp), List.map_cons, List.map_cons, List.map_nil, hdh_nonflat (by simp)] at hdhc
      exact ((DHC_node_iff.1 hdhc).1.2 _ _ rfl rfl).1 _ _ (node_view _ _)
    · -- DH 2: `exp(x, one) -> x`
      simp only [EquationTerm.inst_var, EquationTerm.inst_app, List.map_cons, List.map_nil] at heq; subst heq
      obtain ⟨w, -, -, hnfw, hew⟩ := hcov.1 (hdh_notsum (by simp) _)
      have hdhc := hnfw.1 hdh
      rw [hew, hdh_nonflat (by simp), List.map_cons, List.map_cons, List.map_nil, hdh_nonflat (by simp)] at hdhc
      exact ((DHC_node_iff.1 hdhc).1.2 _ _ rfl rfl).2.2 rfl
    · -- DH 3: `mult(x, one) -> x`
      simp only [EquationTerm.inst_var, EquationTerm.inst_app, List.map_cons, List.map_nil] at heq; subst heq
      obtain ⟨w, L, -, rfl, -, hnfw, hl, hne, -, heL, -, rest, hp⟩ := hcov.2 multSym hms (by simp [Term.isSum, multSym])
      have hdhc := hnfw.1 hdh
      rw [embedS_nest_node hd hS hms heL hl hne] at hdhc
      have hmem : node "one" [] ∈ L.map (Term.embedS sig.flat fv' pv') := by
        refine (hp.trans ((hmult_args _ _).append_right rest)).mem_iff.2 ?_
        rw [hdh_nonflat (by simp), List.map_nil, hone_acArgs]; simp
      exact dhc_mult_no_one hdhc hmem
    · -- DH 4: `mult(x, inv(x)) -> one`
      simp only [EquationTerm.inst_var, EquationTerm.inst_app, List.map_cons, List.map_nil] at heq; subst heq
      obtain ⟨w, L, -, rfl, -, hnfw, hl, hne, -, heL, -, rest, hp⟩ := hcov.2 multSym hms (by simp [Term.isSum, multSym])
      have hdhc := hnfw.1 hdh
      rw [embedS_nest_node hd hS hms heL hl hne] at hdhc
      have h0bin : (θ 0).SumBinary sig.flat := (sumBinary_app_iff.1 hubin).2 (θ 0) (by simp)
      have hne0 := (acVal_elems hd h hms (θ 0)).2.2.2 h0bin
      obtain ⟨a, A', hA⟩ := List.exists_cons_of_ne_nil hne0
      have hperm : (L.map (Term.embedS sig.flat fv' pv')).Perm
          (node "inv" [acVal sig fv' pv' (θ 0)] :: a :: (A' ++ rest)) := by
        refine hp.trans (((hmult_args _ _).append_right rest).trans ?_)
        rw [hdh_nonflat (by simp), List.map_cons, List.map_nil, hinv_acArgs, hA]
        simp only [List.cons_append, List.nil_append, List.append_assoc]
        exact List.Perm.trans (List.Perm.cons a List.perm_middle) (List.Perm.swap _ _ _)
      obtain ⟨ns, hns, hatn, hxeq, han⟩ := dhc_mult_inv_disjoint hdhc hperm
      exact han (mem_ns_of_mem_acArgs_prodOf hns hatn (by rw [← hxeq, hA]; simp))
    · -- DH 5: `exp(DH_neutral, x) -> DH_neutral`
      simp only [EquationTerm.inst_var, EquationTerm.inst_app, List.map_cons, List.map_nil] at heq; subst heq
      obtain ⟨w, -, -, hnfw, hew⟩ := hcov.1 (hdh_notsum (by simp) _)
      have hdhc := hnfw.1 hdh
      rw [hew, hdh_nonflat (by simp), List.map_cons, List.map_cons, List.map_nil, hdh_nonflat (by simp)] at hdhc
      exact ((DHC_node_iff.1 hdhc).1.2 _ _ rfl rfl).2.1 (node_view _ _)
    · -- DH 6: `inv(inv(x)) -> x`
      simp only [EquationTerm.inst_var, EquationTerm.inst_app, List.map_cons, List.map_nil] at heq; subst heq
      obtain ⟨w, -, -, hnfw, hew⟩ := hcov.1 (hdh_notsum (by simp) _)
      have hdhc := hnfw.1 hdh
      rw [hew, hdh_nonflat (by simp), List.map_cons, List.map_nil, hdh_nonflat (by simp)] at hdhc
      obtain ⟨ns, hns, hatn, hprod⟩ := dhc_inv_shape hdhc
      rcases ns with _ | ⟨n0, _ | ⟨n1, r⟩⟩
      · exact absurd rfl hns
      · exact isDHAtom_not_inv (hatn n0 (by simp)) hprod.symm
      · exact absurd (node_inj hprod).1 (by decide)
    · -- DH 7: `inv(one) -> one`
      simp only [EquationTerm.inst_var, EquationTerm.inst_app, List.map_cons, List.map_nil] at heq; subst heq
      obtain ⟨w, -, -, hnfw, hew⟩ := hcov.1 (hdh_notsum (by simp) _)
      have hdhc := hnfw.1 hdh
      rw [hew, hdh_nonflat (by simp), List.map_cons, List.map_nil, hdh_nonflat (by simp)] at hdhc
      obtain ⟨ns, hns, hatn, hprod⟩ := dhc_inv_shape hdhc
      rcases ns with _ | ⟨n0, _ | ⟨n1, r⟩⟩
      · exact absurd rfl hns
      · exact isDHAtom_not_one (hatn n0 (by simp)) hprod.symm
      · exact absurd (node_inj hprod).1 (by decide)
    · -- DH 8: `mult(inv(x), inv(y)) -> inv(mult(x, y))`
      simp only [EquationTerm.inst_var, EquationTerm.inst_app, List.map_cons, List.map_nil] at heq; subst heq
      obtain ⟨w, L, -, rfl, -, hnfw, hl, hne, -, heL, -, rest, hp⟩ := hcov.2 multSym hms (by simp [Term.isSum, multSym])
      have hdhc := hnfw.1 hdh
      rw [embedS_nest_node hd hS hms heL hl hne] at hdhc
      have hperm : (L.map (Term.embedS sig.flat fv' pv')).Perm
          (node "inv" [acVal sig fv' pv' (θ 0)] :: node "inv" [acVal sig fv' pv' (θ 1)] :: rest) := by
        refine hp.trans (((hmult_args _ _).append_right rest).trans ?_)
        rw [hdh_nonflat (by simp), hdh_nonflat (by simp), List.map_cons, List.map_nil,
          List.map_cons, List.map_nil, hinv_acArgs, hinv_acArgs]
        rfl
      exact dhc_mult_no_two_inv hdhc hperm
    · -- DH 9: `mult(inv(mult(x, y)), y) -> inv(x)`
      simp only [EquationTerm.inst_var, EquationTerm.inst_app, List.map_cons, List.map_nil] at heq; subst heq
      obtain ⟨w, L, -, rfl, -, hnfw, hl, hne, -, heL, -, rest, hp⟩ := hcov.2 multSym hms (by simp [Term.isSum, multSym])
      have hdhc := hnfw.1 hdh
      rw [embedS_nest_node hd hS hms heL hl hne] at hdhc
      have h1bin : (θ 1).SumBinary sig.flat := (sumBinary_app_iff.1 hubin).2 (θ 1) (by simp)
      have hne1 := (acVal_elems hd h hms (θ 1)).2.2.2 h1bin
      obtain ⟨a, A', hA⟩ := List.exists_cons_of_ne_nil hne1
      have hperm : (L.map (Term.embedS sig.flat fv' pv')).Perm
          (node "inv" [acVal sig fv' pv' (.app "mult" [θ 0, θ 1])] :: a :: (A' ++ rest)) := by
        refine hp.trans (((hmult_args _ _).append_right rest).trans ?_)
        rw [hdh_nonflat (by simp), List.map_cons, List.map_nil, hinv_acArgs, hA]
        rfl
      obtain ⟨ns, hns, hatn, hxeq, han⟩ := dhc_mult_inv_disjoint hdhc hperm
      have hmem_m : a ∈ acArgs (pureAC multSym) (acVal sig fv' pv' (.app "mult" [θ 0, θ 1])) :=
        (hmult_args (θ 0) (θ 1)).mem_iff.2 (by rw [hA]; simp)
      rw [hxeq] at hmem_m
      exact han (mem_ns_of_mem_acArgs_prodOf hns hatn hmem_m)
    · -- DH 10: `inv(mult(inv(x), y)) -> mult(x, inv(y))`
      simp only [EquationTerm.inst_var, EquationTerm.inst_app, List.map_cons, List.map_nil] at heq; subst heq
      obtain ⟨w, -, -, hnfw, hew⟩ := hcov.1 (hdh_notsum (by simp) _)
      have hdhc := hnfw.1 hdh
      rw [hew, hdh_nonflat (by simp), List.map_cons, List.map_nil] at hdhc
      obtain ⟨ns, hns, hatn, hprod⟩ := dhc_inv_shape hdhc
      have hmem_m : node "inv" [acVal sig fv' pv' (θ 0)] ∈
          acArgs (pureAC multSym) (acVal sig fv' pv' (.app "mult" [.app "inv" [θ 0], θ 1])) := by
        refine (hmult_args _ _).mem_iff.2 ?_
        rw [hdh_nonflat (by simp), List.map_cons, List.map_nil, hinv_acArgs]; simp
      rw [hprod] at hmem_m
      exact isDHAtom_not_inv (x := acVal sig fv' pv' (θ 0)) (hatn _ (mem_ns_of_mem_acArgs_prodOf hns hatn hmem_m)) rfl
    · -- DH 11: `mult(x, mult(inv(x), y)) -> y`
      simp only [EquationTerm.inst_var, EquationTerm.inst_app, List.map_cons, List.map_nil] at heq; subst heq
      obtain ⟨w, L, -, rfl, -, hnfw, hl, hne, -, heL, -, rest, hp⟩ := hcov.2 multSym hms (by simp [Term.isSum, multSym])
      have hdhc := hnfw.1 hdh
      rw [embedS_nest_node hd hS hms heL hl hne] at hdhc
      have h0bin : (θ 0).SumBinary sig.flat := (sumBinary_app_iff.1 hubin).2 (θ 0) (by simp)
      have hne0 := (acVal_elems hd h hms (θ 0)).2.2.2 h0bin
      obtain ⟨a, A', hA⟩ := List.exists_cons_of_ne_nil hne0
      have hperm : (L.map (Term.embedS sig.flat fv' pv')).Perm
          (node "inv" [acVal sig fv' pv' (θ 0)] :: a ::
            (A' ++ acArgs (pureAC multSym) (acVal sig fv' pv' (θ 1)) ++ rest)) := by
        refine hp.trans ((((hmult_args _ _).trans ((hmult_args _ _).append_left _)).append_right rest).trans ?_)
        rw [hdh_nonflat (by simp), List.map_cons, List.map_nil, hinv_acArgs, hA]
        simp only [List.cons_append, List.nil_append, List.append_assoc]
        exact List.Perm.trans (List.Perm.cons a List.perm_middle) (List.Perm.swap _ _ _)
      obtain ⟨ns, hns, hatn, hxeq, han⟩ := dhc_mult_inv_disjoint hdhc hperm
      exact han (mem_ns_of_mem_acArgs_prodOf hns hatn (by rw [← hxeq, hA]; simp))
    · -- DH 12: `mult(inv(x), mult(inv(y), z)) -> mult(inv(mult(x, y)), z)`
      simp only [EquationTerm.inst_var, EquationTerm.inst_app, List.map_cons, List.map_nil] at heq; subst heq
      obtain ⟨w, L, -, rfl, -, hnfw, hl, hne, -, heL, -, rest, hp⟩ := hcov.2 multSym hms (by simp [Term.isSum, multSym])
      have hdhc := hnfw.1 hdh
      rw [embedS_nest_node hd hS hms heL hl hne] at hdhc
      have hperm : (L.map (Term.embedS sig.flat fv' pv')).Perm
          (node "inv" [acVal sig fv' pv' (θ 0)] :: node "inv" [acVal sig fv' pv' (θ 1)] ::
            (acArgs (pureAC multSym) (acVal sig fv' pv' (θ 2)) ++ rest)) := by
        refine hp.trans ((((hmult_args _ _).trans ((hmult_args _ _).append_left _)).append_right rest).trans ?_)
        rw [hdh_nonflat (by simp), hdh_nonflat (by simp), List.map_cons, List.map_nil,
          List.map_cons, List.map_nil, hinv_acArgs, hinv_acArgs]
        simp [List.append_assoc]
      exact dhc_mult_no_two_inv hdhc hperm
    · -- DH 13: `mult(inv(mult(x, y)), mult(y, z)) -> mult(inv(x), z)`
      simp only [EquationTerm.inst_var, EquationTerm.inst_app, List.map_cons, List.map_nil] at heq; subst heq
      obtain ⟨w, L, -, rfl, -, hnfw, hl, hne, -, heL, -, rest, hp⟩ := hcov.2 multSym hms (by simp [Term.isSum, multSym])
      have hdhc := hnfw.1 hdh
      rw [embedS_nest_node hd hS hms heL hl hne] at hdhc
      have h1bin : (θ 1).SumBinary sig.flat :=
        (sumBinary_app_iff.1 ((sumBinary_app_iff.1 hubin).2 (.app "mult" [θ 1, θ 2]) (by simp))).2 (θ 1) (by simp)
      have hne1 := (acVal_elems hd h hms (θ 1)).2.2.2 h1bin
      obtain ⟨a, A', hA⟩ := List.exists_cons_of_ne_nil hne1
      have hperm : (L.map (Term.embedS sig.flat fv' pv')).Perm
          (node "inv" [acVal sig fv' pv' (.app "mult" [θ 0, θ 1])] :: a ::
            (A' ++ acArgs (pureAC multSym) (acVal sig fv' pv' (θ 2)) ++ rest)) := by
        refine hp.trans ((((hmult_args _ _).trans ((hmult_args _ _).append_left _)).append_right rest).trans ?_)
        rw [hdh_nonflat (by simp), List.map_cons, List.map_nil, hinv_acArgs, hA]
        simp [List.append_assoc]
      obtain ⟨ns, hns, hatn, hxeq, han⟩ := dhc_mult_inv_disjoint hdhc hperm
      have hmem_m : a ∈ acArgs (pureAC multSym) (acVal sig fv' pv' (.app "mult" [θ 0, θ 1])) :=
        (hmult_args (θ 0) (θ 1)).mem_iff.2 (by rw [hA]; simp)
      rw [hxeq] at hmem_m
      exact han (mem_ns_of_mem_acArgs_prodOf hns hatn hmem_m)
  · -- 4. `sig.dh = true ∧ sig.bp = true ∧ e ∈ bpRewriteRules`
    have hpmult_val : ∀ args, acVal sig fv' pv' (.app "pmult" args) = node "pmult" (args.map (acVal sig fv' pv')) :=
      fun args => acVal_app_other h (h.sumOf_flatPure_none_iff.1 (h.pmult_not_flat hdh hbp)) (fun _ _ => by decide) args
    have hone_val : acVal sig fv' pv' (.app "one" []) = node "one" [] :=
      acVal_app_other h (h.sumOf_flatPure_none_iff.1 (h.dh_nonFlat_not_flat hdh (by simp))) (fun _ _ => by decide) []
    have hpmult_notsum : ∀ args, ∀ s ∈ sig.flat, (Term.app "pmult" args : Msg FN PN).isSum s = false := fun args s hs => by
      simp only [Term.isSum, beq_eq_false_iff_ne, ne_eq]
      exact fun he => sumOf_none.1 (h.pmult_not_flat hdh hbp) (pureAC s) (List.mem_map_of_mem hs) he.symm
    have hem_notsum : ∀ args, ∀ s ∈ sig.flat, (Term.app "em" args : Msg FN PN).isSum s = false := fun args s hs => by
      simp only [Term.isSum, beq_eq_false_iff_ne, ne_eq]
      exact fun he => sumOf_none.1 (h.em_not_flat hdh hbp) (pureAC s) (List.mem_map_of_mem hs) he.symm
    rw [bpRewriteRules_eq] at hbpr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hbpr
    rcases hbpr with rfl | rfl | rfl
    · -- BP 1: `pmult(one, p) -> p`
      simp only [EquationTerm.inst_var, EquationTerm.inst_app, List.map_cons, List.map_nil] at heq; subst heq
      obtain ⟨w, -, -, hnfw, hew⟩ := hcov.1 (hpmult_notsum _)
      have hbpc := hnfw.2 hdh hbp
      rw [hew, hpmult_val, List.map_cons, List.map_cons, List.map_nil, hone_val] at hbpc
      exact ((BPC_node_iff.1 hbpc).1.1 _ _ rfl rfl).2 rfl
    · -- BP 2: `pmult(x, pmult(y, p)) -> pmult(mult(x, y), p)`
      simp only [EquationTerm.inst_var, EquationTerm.inst_app, List.map_cons, List.map_nil] at heq; subst heq
      obtain ⟨w, -, -, hnfw, hew⟩ := hcov.1 (hpmult_notsum _)
      have hbpc := hnfw.2 hdh hbp
      rw [hew, hpmult_val, List.map_cons, List.map_cons, List.map_nil, hpmult_val] at hbpc
      exact ((BPC_node_iff.1 hbpc).1.1 _ _ rfl rfl).1 _ _ (node_view _ _)
    · -- BP 3: `em(pmult(x, p), q) -> exp(em(p, q), x)`
      simp only [EquationTerm.inst_var, EquationTerm.inst_app, List.map_cons, List.map_nil] at heq; subst heq
      obtain ⟨w, -, -, hnfw, hew⟩ := hcov.1 (hem_notsum _)
      have hbpc := hnfw.2 hdh hbp
      rw [hew, acVal_app_em h hdh hbp, hpmult_val] at hbpc
      split at hbpc
      · exact ((BPC_node_iff.1 hbpc).1.2 _ _ rfl rfl).1 _ _ (node_view _ _)
      · exact ((BPC_node_iff.1 hbpc).1.2 _ _ rfl rfl).2.1 _ _ (node_view _ _)
  · -- 5. `∃ s ∈ sig.ac, e ∈ acSymRewriteRules s`
    have hsf : s ∈ sig.flat := Signature.mem_flat.2 (.inl (List.mem_append_right _ hsac))
    cases hsu : s.unit with
    | none => simp [acSymRewriteRules, hsu] at hacr
    | some un =>
      rw [acSymRewriteRules_some hsu] at hacr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hacr
      exact hunit_rules hsf hsu hacr

/-- If a canonical message embeds to `node f bs` for a non-flat symbol `f`, it is `.app f margs`
    whose arguments embed to `bs`. -/
theorem canonical_eq_app_of_embedS_node (hd : AtomEmbedding fv' pv') {S : List ACSym} (hS : SumSyms S)
    {m : Msg FN PN} (hm : Canonical S fv' pv' m) {f : String} {bs : List Bytes} (hf : sumOf S f = none)
    (he : m.embedS S fv' pv' = node f bs) :
    ∃ margs, m = .app f margs ∧ margs.map (Term.embedS S fv' pv') = bs := by
  cases hm with
  | fresh n =>
    have := congrArg (fun b => b.view? AppF) he; simp [Term.embedS, hd.fv_app, node_view] at this
  | pub p =>
    have := congrArg (fun b => b.view? AppF) he; simp [Term.embedS, hd.pv_app, node_view] at this
  | app g margs hg _ =>
    rw [embedS_app hg] at he
    obtain ⟨rfl, rfl⟩ := node_inj he
    exact ⟨margs, rfl, rfl⟩
  | sum s L hs hl hne _ heL _ =>
    rw [embedS_nest_node hd hS hs heL hl hne] at he
    exact absurd (node_inj he).1 (fun e => sumOf_none.1 hf s hs e)

/-- If a canonical message for `sig.flatPure` embeds to `node s.name bs` for a flat symbol `s`,
    it is a chain `nest (pureAC s) L` whose elements are canonical, `IsElem (pureAC s)`,
    ordered by `ule`, and embed to `bs`. -/
theorem canonical_eq_nest_of_embedS_node (hd : AtomEmbedding fv' pv') (h : SubtermSig sig)
    {m : Msg FN PN} (hm : Canonical sig.flatPure fv' pv' m) {s : ACSym} (hs : s ∈ sig.flat)
    {bs : List Bytes} (he : m.embedS sig.flatPure fv' pv' = node s.name bs) :
    ∃ L, m = nest (pureAC s) L ∧ L.length ≠ 1 ∧
      (∀ x ∈ L, Canonical sig.flatPure fv' pv' x) ∧ (∀ x ∈ L, x.IsElem (pureAC s)) ∧
      (L.map (Term.embedS sig.flatPure fv' pv')).Pairwise (fun a b => ule a b = true) ∧
      L.map (Term.embedS sig.flatPure fv' pv') = bs := by
  have hsp : pureAC s ∈ sig.flatPure := List.mem_map_of_mem hs
  cases hm with
  | fresh n =>
    have := congrArg (fun b => b.view? AppF) he; simp [Term.embedS, hd.fv_app, node_view] at this
  | pub p =>
    have := congrArg (fun b => b.view? AppF) he; simp [Term.embedS, hd.pv_app, node_view] at this
  | app g margs hg _ =>
    rw [embedS_app hg] at he
    exact absurd (node_inj he).1 (fun e => sumOf_none.1 hg (pureAC s) hsp e.symm)
  | sum sp' L hsp' hl hne hcL heL hoL =>
    rw [embedS_nest_node hd h.flatPure_syms hsp' heL hl hne] at he
    obtain ⟨hname, hlbs⟩ := node_inj he
    obtain rfl : sp' = pureAC s := h.flatPure_syms.name_inj sp' hsp' (pureAC s) hsp hname
    exact ⟨L, rfl, hl, hcL, heL, by simpa [ACSym.Ordered, pureAC] using hoL, hlbs⟩

/-- Every `NormalForm` message is irreducible for `sig.rules` when `sig.derivedRedexOfStated = true`. -/
theorem irreducible_of_normalForm (h : SubtermSig sig) {m : Msg FN PN}
    (hnf : NormalForm sig m) : Irreducible sig.rules m := by
  intro x hstep
  obtain ⟨u, hu, r, hr, θ, rfl⟩ := redex_of_step hstep
  obtain ⟨u', hu', e, he, σ, rfl⟩ := sig.redex_stated_of_rule h.redex hr θ
  exact normalForm_iff_rules.mp hnf m (.refl _) _ (sub_iff.1 (hu'.trans hu)) e (mem_rewriteRules.2 (.inl he)) σ rfl

/-- Helper: if `s ∈ sig.flat` has `s.unit = some un`, the unit and self-cancellation rules for
    `s` are in `sig.rewriteRules`. -/
theorem unit_rules_mem_rewriteRules {s : ACSym} {un : String} (hs : s ∈ sig.flat) (hsu : s.unit = some un) :
    (⟨.app s.name [.var 0, .app un []], .var 0⟩ : Equation) ∈ sig.rewriteRules ∧
    (⟨.app s.name [.var 0, .var 0], .app un []⟩ : Equation) ∈ sig.rewriteRules := by
  rcases Signature.mem_flat.1 hs with hs' | ⟨-, rfl⟩
  · rcases List.mem_append.1 hs' with hs'' | hsac
    · rcases Signature.mem_sums hs'' with ⟨rfl, -⟩ | ⟨rfl, hx⟩
      · simp [unionSym] at hsu
      · simp only [xorSym, Option.some.injEq] at hsu; subst hsu
        refine ⟨mem_rewriteRules.2 (.inr (.inl ⟨hx, by rw [xorRewriteRules_eq]; simp [xorSym]⟩)),
          mem_rewriteRules.2 (.inr (.inl ⟨hx, by rw [xorRewriteRules_eq]; simp [xorSym]⟩))⟩
    · refine ⟨mem_rewriteRules.2 (.inr (.inr (.inr (.inr ⟨s, hsac, by rw [acSymRewriteRules_some hsu]; simp⟩)))),
        mem_rewriteRules.2 (.inr (.inr (.inr (.inr ⟨s, hsac, by rw [acSymRewriteRules_some hsu]; simp⟩))))⟩
  · simp [multSym] at hsu

/-- A `Canonical sig.flatPure` message that is `SumBinary` and `NormalForm` is also `Canonical sig.flat`. -/
theorem canonical_of_normalForm (hd : AtomEmbedding fv' pv') (h : SubtermSig sig) :
    ∀ {m : Msg FN PN}, Canonical sig.flatPure fv' pv' m → m.SumBinary sig.flat →
      NormalForm sig m → Canonical sig.flat fv' pv' m := by
  intro m hm
  induction hm with
  | fresh n => intro _ _; exact .fresh n
  | pub p => intro _ _; exact .pub p
  | app f args hf hargs ih =>
    intro hbin hnf
    refine .app f args (h.sumOf_flatPure_none_iff.1 hf) fun a ha =>
      ih a ha ((sumBinary_app_iff.1 hbin).2 a ha) (NormalForm.sub (.arg ha (.refl _)) hnf)
  | sum sp L hsp hl _ hcL heL hoL ih =>
    intro hbin hnf
    have excludes := normalForm_iff_rules.mp hnf
    obtain ⟨s, hs, rfl⟩ := h.sumOf_flat_of_flatPure hsp
    have hLne : L ≠ [] := by
      intro hnil; subst hnil
      simp only [nest, pureAC] at hbin
      have := (sumBinary_app_iff.1 hbin).1 s hs rfl
      simp at this
    have hLlen : 2 ≤ L.length := by
      rcases L with _ | ⟨x, _ | ⟨y, r⟩⟩
      · exact absurd rfl hLne
      · exact absurd rfl hl
      · simp
    have hsubL : ∀ x ∈ L, Tamarin.Sub x (nest (pureAC s) L) := fun x hx =>
      sub_of_mem_nestElems (s := pureAC s) (by rw [nestElems_nest heL]; exact hx)
    have hcLf : ∀ x ∈ L, Canonical sig.flat fv' pv' x := fun x hx =>
      ih x hx (Term.SumBinary.sub (hsubL x hx) hbin) (NormalForm.sub (hsubL x hx) hnf)
    have heqL : L.map (Term.embedS sig.flat fv' pv') = L.map (Term.embedS sig.flatPure fv' pv') :=
      List.map_congr_left fun x hx => (canonical_to_flatPure hd h (hcLf x hx)).2.symm
    have hord_ule : (L.map (Term.embedS sig.flatPure fv' pv')).Pairwise (fun a b => ule a b = true) := by
      simpa [ACSym.Ordered, pureAC] using hoL
    rw [nest_pureAC_eq hLne]
    cases hsu : s.unit with
    | none =>
      refine .sum s L hs hl (by simp [hsu]) hcLf
        (fun x hx => ⟨(heL x hx).1, by cases x with | app _ args' => cases args' <;> simp [Term.isUnit, hsu] | _ => simp [Term.isUnit, hsu]⟩) ?_
      rw [heqL]; simpa [ACSym.Ordered, hsu] using hord_ule
    | some un =>
      obtain ⟨hr1, hr2⟩ := unit_rules_mem_rewriteRules hs hsu
      have hnotu : ∀ x ∈ L, x.isUnit s = false := by
        intro x hx
        cases hxu : x.isUnit s with
        | false => rfl
        | true =>
          exfalso
          have hxeq : x = .app un [] := by
            cases x using Msg.cases with
            | fresh _ => simp [Term.isUnit] at hxu
            | pub _ => simp [Term.isUnit] at hxu
            | app g gargs =>
              rcases gargs with _ | ⟨_, _⟩
              · simp only [Term.isUnit, hsu, decide_eq_true_eq, Option.some.injEq] at hxu
                rw [hxu]
              · simp [Term.isUnit] at hxu
          obtain ⟨L1, L2, hL⟩ := List.append_of_mem hx
          have hRne : L1 ++ L2 ≠ [] := by
            intro hnil
            have := congrArg List.length hL
            rw [List.length_append, List.length_cons] at this
            have := List.length_eq_zero_iff.2 hnil
            rw [List.length_append] at this
            omega
          have hp : L.Perm ((L1 ++ L2) ++ [x]) := by
            rw [hL]
            exact List.perm_middle.trans (List.perm_append_comm (l₁ := [x]) (l₂ := L1 ++ L2))
          have heq_ac : Semantics.EqE sig.acEquations (nest (pureAC s) L)
              (.app s.name [nest (pureAC s) (L1 ++ L2), .app un []]) := by
            refine (eqAC_nest_perm h hs hp).trans ?_
            have := (eqAC_nest_append h hs hRne (L2 := [x]) (by simp)).symm
            simpa [nest, hxeq] using this
          exact excludes _ heq_ac _ (.inl rfl) _ hr1 (fun _ => nest (pureAC s) (L1 ++ L2))
            (by simp [EquationTerm.inst_var, EquationTerm.inst_app])
      have hord_lt : (L.map (Term.embedS sig.flatPure fv' pv')).Pairwise (fun a b => compare a b = .lt) := by
        -- Prove no two distinct positions in `L` have the same `embedS`
        have hnd : (L.map (Term.embedS sig.flatPure fv' pv')).Nodup := by
          unfold List.Nodup
          rw [List.pairwise_map]
          have hndL : L.Nodup := by
            refine List.pairwise_iff_getElem.2 fun i j hi hj hij heq => ?_
            -- `L[i] = L[j]` for `i < j`, so `L.Perm (L[i] :: L[i] :: R)`
            have hmem_j : L[j] ∈ L.drop (i + 1) := by
              have hidx : j - (i + 1) < (L.drop (i + 1)).length := by simp; omega
              have := List.getElem_mem hidx
              simpa [show i + 1 + (j - (i + 1)) = j by omega] using this
            obtain ⟨A, B, hdrop⟩ := List.append_of_mem hmem_j
            have hLsplit : L = L.take i ++ L[i] :: (A ++ L[j] :: B) := by
              conv => lhs; rw [← List.take_append_drop i L]
              rw [List.drop_eq_getElem_cons hi, hdrop]
            rw [← heq] at hLsplit
            let R := L.take i ++ A ++ B
            have hp : L.Perm (L[i] :: L[i] :: R) := by
              conv => lhs; rw [hLsplit]
              refine List.perm_middle.trans (List.Perm.cons L[i] ?_)
              rw [← List.append_assoc]
              exact List.perm_middle
            rcases hR : R with _ | ⟨r0, rs⟩
            · rw [hR] at hp
              have heq_ac : Semantics.EqE sig.acEquations (nest (pureAC s) L) (.app s.name [L[i], L[i]]) := by
                simpa [nest, pureAC] using eqAC_nest_perm h hs hp
              exact excludes _ heq_ac _ (.inl rfl) _ hr2 (fun _ => L[i])
                (by simp [EquationTerm.inst_var, EquationTerm.inst_app])
            · rw [hR] at hp
              have heq_ac : Semantics.EqE sig.acEquations (nest (pureAC s) L)
                  (.app s.name [.app s.name [L[i], L[i]], nest (pureAC s) (r0 :: rs)]) := by
                refine (eqAC_nest_perm h hs hp).trans ?_
                have h1 := (eqAC_nest_append h hs (L1 := [L[i], L[i]]) (L2 := r0 :: rs) (by simp) (by simp)).symm
                simpa [nest, pureAC] using h1
              exact excludes _ heq_ac (.app s.name [L[i], L[i]]) (.inr (.arg (by simp))) _ hr2 (fun _ => L[i])
                (by simp [EquationTerm.inst_var, EquationTerm.inst_app])
          -- Lift `L.Nodup` to `(L.map embedS).Nodup` using injectivity on `Canonical`
          have hpair : ∀ {K : List (Msg FN PN)}, K.Nodup → (∀ x ∈ K, Canonical sig.flatPure fv' pv' x) →
              K.Pairwise (fun a b => a.embedS sig.flatPure fv' pv' ≠ b.embedS sig.flatPure fv' pv') := by
            intro K
            induction K with
            | nil => intro _ _; simp
            | cons x xs ihk =>
              intro hnd' hc'
              rw [List.nodup_cons] at hnd'
              rw [List.pairwise_cons]
              refine ⟨fun y hy he => hnd'.1 ?_, ihk hnd'.2 (fun z hz => hc' z (by simp [hz]))⟩
              have := (hc' x (by simp)).embedS_inj hd h.flatPure_syms (hc' y (by simp [hy])) he
              rwa [this]
          exact hpair hndL hcL
        -- Combine `Pairwise (ule · · = true)` and `Nodup` into `Pairwise (compare · · = .lt)`
        have hlt_of_ule_ne : ∀ {K : List Bytes}, K.Pairwise (fun a b => ule a b = true) → K.Nodup →
            K.Pairwise (fun a b => compare a b = .lt) := by
          intro K
          induction K with
          | nil => intro _ _; simp
          | cons a as ihk =>
            intro hpw hnd'
            rw [List.pairwise_cons] at hpw ⊢
            rw [List.nodup_cons] at hnd'
            refine ⟨fun b hb => ?_, ihk hpw.2 hnd'.2⟩
            have hle := hpw.1 b hb
            have hne : a ≠ b := fun e => hnd'.1 (e ▸ hb)
            unfold ule at hle
            cases hcmp : compare a b with
            | lt => rfl
            | eq => exact absurd (Std.LawfulEqCmp.eq_of_compare hcmp) hne
            | gt => simp [hcmp] at hle
        exact hlt_of_ule_ne hord_ule hnd
      refine .sum s L hs hl (fun _ => hLne) hcLf (fun x hx => ⟨(heL x hx).1, hnotu x hx⟩) ?_
      rw [heqL]; simpa [ACSym.Ordered, hsu] using hord_lt

/-- When `sig.dh = true`, a `Canonical sig.flatPure`, `SumBinary`, `NormalForm` message has
    `DHC (m.embedS sig.flatPure fv' pv')`. -/
theorem dhc_of_normalForm (hd : AtomEmbedding fv' pv') (h : SubtermSig sig) (hdh : sig.dh = true) :
    ∀ {m : Msg FN PN}, Canonical sig.flatPure fv' pv' m → m.SumBinary sig.flat →
      NormalForm sig m → DHC (m.embedS sig.flatPure fv' pv') := by
  have hS := h.flatPure_syms
  have hms : multSym ∈ sig.flat := Signature.mem_flat.2 (.inr ⟨hdh, rfl⟩)
  have hdh_mem : ∀ r ∈
      [⟨.app "exp" [.app "exp" [.var 0, .var 1], .var 2], .app "exp" [.var 0, .app "mult" [.var 1, .var 2]]⟩,
       ⟨.app "exp" [.var 0, .app "one" []], .var 0⟩,
       ⟨.app "mult" [.var 0, .app "one" []], .var 0⟩,
       ⟨.app "mult" [.var 0, .app "inv" [.var 0]], .app "one" []⟩,
       ⟨.app "exp" [.app "DH_neutral" [], .var 0], .app "DH_neutral" []⟩,
       ⟨.app "inv" [.app "inv" [.var 0]], .var 0⟩,
       ⟨.app "inv" [.app "one" []], .app "one" []⟩,
       ⟨.app "mult" [.app "inv" [.var 0], .app "inv" [.var 1]], .app "inv" [.app "mult" [.var 0, .var 1]]⟩,
       ⟨.app "mult" [.app "inv" [.app "mult" [.var 0, .var 1]], .var 1], .app "inv" [.var 0]⟩,
       ⟨.app "inv" [.app "mult" [.app "inv" [.var 0], .var 1]], .app "mult" [.var 0, .app "inv" [.var 1]]⟩,
       ⟨.app "mult" [.var 0, .app "mult" [.app "inv" [.var 0], .var 1]], .var 1⟩,
       ⟨.app "mult" [.app "inv" [.var 0], .app "mult" [.app "inv" [.var 1], .var 2]],
        .app "mult" [.app "inv" [.app "mult" [.var 0, .var 1]], .var 2]⟩,
       ⟨.app "mult" [.app "inv" [.app "mult" [.var 0, .var 1]], .app "mult" [.var 1, .var 2]],
        .app "mult" [.app "inv" [.var 0], .var 2]⟩], r ∈ sig.rewriteRules := fun r hr =>
    mem_rewriteRules.2 (.inr (.inr (.inl ⟨hdh, by rw [dhRewriteRules_eq]; exact hr⟩)))
  have hdh1 : (⟨.app "exp" [.app "exp" [.var 0, .var 1], .var 2], .app "exp" [.var 0, .app "mult" [.var 1, .var 2]]⟩ : Equation) ∈ sig.rewriteRules := hdh_mem _ (by simp)
  have hdh2 : (⟨.app "exp" [.var 0, .app "one" []], .var 0⟩ : Equation) ∈ sig.rewriteRules := hdh_mem _ (by simp)
  have hdh3 : (⟨.app "mult" [.var 0, .app "one" []], .var 0⟩ : Equation) ∈ sig.rewriteRules := hdh_mem _ (by simp)
  have hdh4 : (⟨.app "mult" [.var 0, .app "inv" [.var 0]], .app "one" []⟩ : Equation) ∈ sig.rewriteRules := hdh_mem _ (by simp)
  have hdh5 : (⟨.app "exp" [.app "DH_neutral" [], .var 0], .app "DH_neutral" []⟩ : Equation) ∈ sig.rewriteRules := hdh_mem _ (by simp)
  have hdh6 : (⟨.app "inv" [.app "inv" [.var 0]], .var 0⟩ : Equation) ∈ sig.rewriteRules := hdh_mem _ (by simp)
  have hdh7 : (⟨.app "inv" [.app "one" []], .app "one" []⟩ : Equation) ∈ sig.rewriteRules := hdh_mem _ (by simp)
  have hdh8 : (⟨.app "mult" [.app "inv" [.var 0], .app "inv" [.var 1]], .app "inv" [.app "mult" [.var 0, .var 1]]⟩ : Equation) ∈ sig.rewriteRules := hdh_mem _ (by simp)
  have hdh9 : (⟨.app "mult" [.app "inv" [.app "mult" [.var 0, .var 1]], .var 1], .app "inv" [.var 0]⟩ : Equation) ∈ sig.rewriteRules := hdh_mem _ (by simp)
  have hdh10 : (⟨.app "inv" [.app "mult" [.app "inv" [.var 0], .var 1]], .app "mult" [.var 0, .app "inv" [.var 1]]⟩ : Equation) ∈ sig.rewriteRules := hdh_mem _ (by simp)
  have hdh11 : (⟨.app "mult" [.var 0, .app "mult" [.app "inv" [.var 0], .var 1]], .var 1⟩ : Equation) ∈ sig.rewriteRules := hdh_mem _ (by simp)
  have hdh12 : (⟨.app "mult" [.app "inv" [.var 0], .app "mult" [.app "inv" [.var 1], .var 2]], .app "mult" [.app "inv" [.app "mult" [.var 0, .var 1]], .var 2]⟩ : Equation) ∈ sig.rewriteRules := hdh_mem _ (by simp)
  have hdh13 : (⟨.app "mult" [.app "inv" [.app "mult" [.var 0, .var 1]], .app "mult" [.var 1, .var 2]], .app "mult" [.app "inv" [.var 0], .var 2]⟩ : Equation) ∈ sig.rewriteRules := hdh_mem _ (by simp)
  intro m hm
  induction hm with
  | fresh n => intro _ _; simp only [Term.embedS]; exact DHC.leaf _ (hd.fv_app n)
  | pub p => intro _ _; simp only [Term.embedS]; exact DHC.leaf _ (hd.pv_app p)
  | app f args hf hargs ih =>
    intro hbin hnf
    have excludes := normalForm_iff_rules.mp hnf
    rw [embedS_app hf]
    have ha_dhc : ∀ a ∈ args, DHC (a.embedS sig.flatPure fv' pv') := fun a ha =>
      ih a ha ((sumBinary_app_iff.1 hbin).2 a ha) (NormalForm.sub (.arg ha (.refl _)) hnf)
    have hchildren : ∀ b ∈ args.map (Term.embedS sig.flatPure fv' pv'), DHC b := fun b hb => by
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hb; exact ha_dhc a ha
    refine DHC.node f (args.map (Term.embedS sig.flatPure fv' pv')) ⟨fun hfm => ?_, fun b e hbe hfe => ?_⟩ hchildren
    · rcases hfm with rfl | rfl | rfl
      · exact absurd rfl (sumOf_none.1 hf (pureAC multSym) (List.mem_map_of_mem hms))
      · -- `f = "inv"`
        rcases args with _ | ⟨x, _ | ⟨y, r⟩⟩
        · exact (rootOK_of_fallthrough (by decide) (fun _ h => by simp at h) (fun _ _ h => by simp at h)).1 (.inr (.inl rfl))
        · simp only [List.map_cons, List.map_nil]
          have hcx := hargs x (by simp)
          have hxbin : x.SumBinary sig.flat := (sumBinary_app_iff.1 hbin).2 x (by simp)
          have hxnf := NormalForm.sub (u := x) (.arg (by simp) (.refl _)) hnf
          -- `x` cannot be `one []` (DH rule 7)
          have hnot_one : x.embedS sig.flatPure fv' pv' ≠ node "one" [] := by
            intro he
            obtain ⟨margs, rfl, hnil⟩ := canonical_eq_app_of_embedS_node hd hS hcx
              (h.dh_nonFlat_not_flat hdh (by simp)) he
            have : margs = [] := List.map_eq_nil_iff.1 hnil; subst this
            exact excludes _ (.refl _) _ (.inl rfl) _ hdh7 (fun _ => .app "one" [])
              (by simp [EquationTerm.inst_app])
          -- `x` cannot be `inv [y]` (DH rule 6)
          have hnot_inv : ∀ y, x.embedS sig.flatPure fv' pv' ≠ node "inv" [y] := by
            intro y he
            obtain ⟨margs, rfl, hmy⟩ := canonical_eq_app_of_embedS_node hd hS hcx
              (h.dh_nonFlat_not_flat hdh (by simp)) he
            rcases margs with _ | ⟨my, _ | _⟩ <;> simp at hmy
            exact excludes _ (.refl _) _ (.inl rfl) _ hdh6 (fun _ => my)
              (by simp [EquationTerm.inst_var, EquationTerm.inst_app])
          by_cases hmult : ∃ L, x.embedS sig.flatPure fv' pv' = node "mult" L
          · obtain ⟨L_b, hLb⟩ := hmult
            obtain ⟨L, rfl, hlL, hcL, heL, hordL, hmapL⟩ :=
              canonical_eq_nest_of_embedS_node hd h hcx hms hLb
            have hLne : L ≠ [] := by
              intro hnil; subst hnil; simp only [nest, pureAC] at hxbin
              have := (sumBinary_app_iff.1 hxbin).1 multSym hms rfl; simp at this
            have hLlen : 2 ≤ L.length := by
              rcases L with _ | ⟨a, _ | ⟨b, r⟩⟩
              · exact absurd rfl hLne
              · exact absurd rfl hlL
              · simp
            have hatL : ∀ a ∈ L, IsDHAtom (a.embedS sig.flatPure fv' pv') := by
              intro a haL
              have hca := hcL a haL
              refine isDHAtom_of_not_dhNode ?_ ?_ ?_
              · -- `a` cannot be `inv [y]` (DH rule 10)
                intro y hae
                obtain ⟨margs, rfl, hmy⟩ := canonical_eq_app_of_embedS_node hd hS hca
                  (h.dh_nonFlat_not_flat hdh (by simp)) hae
                rcases margs with _ | ⟨my, _ | _⟩ <;> simp at hmy
                obtain ⟨L1, L2, hL⟩ := List.append_of_mem haL
                have hRne : L1 ++ L2 ≠ [] := by
                  intro hnil
                  have h1 := congrArg List.length hL
                  have h2 := List.length_eq_zero_iff.2 hnil
                  rw [List.length_append, List.length_cons] at h1
                  rw [List.length_append] at h2; omega
                have hp : L.Perm (.app "inv" [my] :: (L1 ++ L2)) := by
                  rw [hL]; exact List.perm_middle
                have heq_x : Semantics.EqE sig.acEquations (nest (pureAC multSym) L)
                    (.app "mult" [.app "inv" [my], nest (pureAC multSym) (L1 ++ L2)]) := by
                  refine (eqAC_nest_perm h hms hp).trans ?_
                  simpa [nest, multSym] using (eqAC_nest_append h hms (L1 := [.app "inv" [my]]) (L2 := L1 ++ L2) (by simp) hRne).symm
                exact excludes _ (.cong "inv" [] [] heq_x) _ (.inl rfl) _ hdh10
                  (fun | 0 => my | _ => nest (pureAC multSym) (L1 ++ L2))
                  (by simp [EquationTerm.inst_var, EquationTerm.inst_app])
              · -- `a` cannot be `mult _` since `a.IsElem (pureAC multSym)`
                intro K hae
                have hnot := (heL a haL).1
                obtain ⟨_, rfl, hlK, _, _, _, _⟩ := canonical_eq_nest_of_embedS_node hd h hca hms hae
                obtain ⟨args', hsh, -⟩ := nest_shape (s := pureAC multSym) hlK (by simp [pureAC])
                rw [hsh] at hnot; simp [Term.isSum, pureAC] at hnot
              · -- `a` cannot be `one []` (DH rule 3 on subterm `x`)
                intro hae
                obtain ⟨margs, rfl, hnil⟩ := canonical_eq_app_of_embedS_node hd hS hca
                  (h.dh_nonFlat_not_flat hdh (by simp)) hae
                have : margs = [] := List.map_eq_nil_iff.1 hnil; subst this
                obtain ⟨L1, L2, hL⟩ := List.append_of_mem haL
                have hRne : L1 ++ L2 ≠ [] := by
                  intro hnil
                  have h1 := congrArg List.length hL
                  have h2 := List.length_eq_zero_iff.2 hnil
                  rw [List.length_append, List.length_cons] at h1
                  rw [List.length_append] at h2; omega
                have hp : L.Perm ((L1 ++ L2) ++ [.app "one" []]) := by
                  rw [hL]
                  exact List.perm_middle.trans (by simpa using List.perm_append_comm (l₁ := [.app "one" []]) (l₂ := L1 ++ L2))
                have heq_x : Semantics.EqE sig.acEquations (nest (pureAC multSym) L)
                    (.app "mult" [nest (pureAC multSym) (L1 ++ L2), .app "one" []]) := by
                  refine (eqAC_nest_perm h hms hp).trans ?_
                  simpa [nest, multSym] using (eqAC_nest_append h hms hRne (L2 := [.app "one" []]) (by simp)).symm
                exact normalForm_iff_rules.mp hxnf _ heq_x _ (.inl rfl) _ hdh3
                  (fun _ => nest (pureAC multSym) (L1 ++ L2))
                  (by simp [EquationTerm.inst_var, EquationTerm.inst_app])
            have hprod : (nest (pureAC multSym) L).embedS sig.flatPure fv' pv' =
                prodOf (L.map (Term.embedS sig.flatPure fv' pv')) := by
              rw [hLb, ← hmapL]
              rcases L with _ | ⟨a, _ | ⟨b, r⟩⟩
              · simp at hLlen
              · simp at hLlen
              · rfl
            rw [hprod]
            exact mkMult_inv_prodOf (by simp [hLne]) (fun z hz => by
              obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hz; exact hatL a ha) hordL
          · have hnot_mult : ∀ L, x.embedS sig.flatPure fv' pv' ≠ node "mult" L := fun L he => hmult ⟨L, he⟩
            have hatx : IsDHAtom (x.embedS sig.flatPure fv' pv') :=
              isDHAtom_of_not_dhNode hnot_inv hnot_mult hnot_one
            have hprod : x.embedS sig.flatPure fv' pv' = prodOf [x.embedS sig.flatPure fv' pv'] := rfl
            rw [hprod]
            exact mkMult_inv_prodOf (by simp) (by simp [hatx]) (by simp)
        · exact (rootOK_of_fallthrough (by decide) (fun _ h => by simp at h) (fun _ _ h => by simp at h)).1 (.inr (.inl rfl))
      · -- `f = "one"`
        exact (rootOK_of_fallthrough (by decide) (fun _ h => by simp at h) (fun _ _ h => by simp at h)).1 (.inr (.inr rfl))
    · -- `f = "exp"`, `args.map embedS = [b, e]`
      subst hfe
      rcases args with _ | ⟨mb, _ | ⟨me, _ | _⟩⟩ <;> simp at hbe
      obtain ⟨rfl, rfl⟩ := hbe
      have hcmb := hargs mb (by simp)
      have hcme := hargs me (by simp)
      refine ⟨fun c e1 hv => ?_, fun hv => ?_, fun he1 => ?_⟩
      · have hbe' := eq_node_of_view' hv
        obtain ⟨margs, rfl, hmap⟩ := canonical_eq_app_of_embedS_node hd hS hcmb
          (h.dh_nonFlat_not_flat hdh (by simp)) hbe'
        rcases margs with _ | ⟨mc, _ | ⟨me1, _ | _⟩⟩ <;> simp at hmap
        exact excludes _ (.refl _) _ (.inl rfl) _ hdh1
          (fun | 0 => mc | 1 => me1 | _ => me)
          (by simp [EquationTerm.inst_var, EquationTerm.inst_app])
      · have hbe' := eq_node_of_view' hv
        obtain ⟨margs, rfl, hmap⟩ := canonical_eq_app_of_embedS_node hd hS hcmb
          (h.dh_nonFlat_not_flat hdh (by simp)) hbe'
        have : margs = [] := List.map_eq_nil_iff.1 hmap; subst this
        exact excludes _ (.refl _) _ (.inl rfl) _ hdh5 (fun _ => me)
          (by simp [EquationTerm.inst_var, EquationTerm.inst_app])
      · obtain ⟨margs, rfl, hmap⟩ := canonical_eq_app_of_embedS_node hd hS hcme
          (h.dh_nonFlat_not_flat hdh (by simp)) he1
        have : margs = [] := List.map_eq_nil_iff.1 hmap; subst this
        exact excludes _ (.refl _) _ (.inl rfl) _ hdh2 (fun _ => mb)
          (by simp [EquationTerm.inst_var, EquationTerm.inst_app])
  | sum sp L hsp hl hne hcL heL hoL ih =>
    intro hbin hnf
    have excludes := normalForm_iff_rules.mp hnf
    obtain ⟨s, hs, rfl⟩ := h.sumOf_flat_of_flatPure hsp
    have hsubL : ∀ x ∈ L, Tamarin.Sub x (nest (pureAC s) L) := fun x hx =>
      sub_of_mem_nestElems (s := pureAC s) (by rw [nestElems_nest heL]; exact hx)
    have hdhcL : ∀ x ∈ L, DHC (x.embedS sig.flatPure fv' pv') := fun x hx =>
      ih x hx (Term.SumBinary.sub (hsubL x hx) hbin) (NormalForm.sub (hsubL x hx) hnf)
    rw [embedS_nest_node hd hS hsp heL hl hne]
    refine DHC.node s.name (L.map (Term.embedS sig.flatPure fv' pv')) ⟨fun hfm => ?_, fun _ _ _ hfe => ?_⟩
      (fun b hb => by obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hb; exact hdhcL x hx)
    · rcases hfm with hname | hname | hname
      · -- `s.name = "mult"`, so `s = multSym`
        obtain rfl : s = multSym := h.norm.syms.name_inj s hs multSym hms hname
        have hLne : L ≠ [] := by
          intro hnil; subst hnil; simp only [nest, pureAC] at hbin
          have := (sumBinary_app_iff.1 hbin).1 multSym hms rfl; simp at this
        have hLlen : 2 ≤ L.length := by
          rcases L with _ | ⟨a, _ | ⟨b, r⟩⟩
          · exact absurd rfl hLne
          · exact absurd rfl hl
          · simp
        have hordL : (L.map (Term.embedS sig.flatPure fv' pv')).Pairwise (fun a b => ule a b = true) := by
          simpa [ACSym.Ordered, pureAC] using hoL
        -- No element of `L` is `one []` (DH rule 3)
        have hno_one : ∀ a ∈ L, a.embedS sig.flatPure fv' pv' ≠ node "one" [] := by
          intro a haL hae
          obtain ⟨margs, rfl, hnil⟩ := canonical_eq_app_of_embedS_node hd hS (hcL a haL)
            (h.dh_nonFlat_not_flat hdh (by simp)) hae
          have : margs = [] := List.map_eq_nil_iff.1 hnil; subst this
          obtain ⟨L1, L2, hL⟩ := List.append_of_mem haL
          have hRne : L1 ++ L2 ≠ [] := by
            intro hnil
            have h1 := congrArg List.length hL
            have h2 := List.length_eq_zero_iff.2 hnil
            rw [List.length_append, List.length_cons] at h1
            rw [List.length_append] at h2; omega
          have hp : L.Perm ((L1 ++ L2) ++ [.app "one" []]) := by
            rw [hL]
            exact List.perm_middle.trans (by simpa using List.perm_append_comm (l₁ := [.app "one" []]) (l₂ := L1 ++ L2))
          have heq_ac : Semantics.EqE sig.acEquations (nest (pureAC multSym) L)
              (.app "mult" [nest (pureAC multSym) (L1 ++ L2), .app "one" []]) := by
            refine (eqAC_nest_perm h hms hp).trans ?_
            simpa [nest, multSym] using (eqAC_nest_append h hms hRne (L2 := [.app "one" []]) (by simp)).symm
          exact excludes _ heq_ac _ (.inl rfl) _ hdh3
            (fun _ => nest (pureAC multSym) (L1 ++ L2))
            (by simp [EquationTerm.inst_var, EquationTerm.inst_app])
        -- No element of `L` is `mult _`
        have hno_mult : ∀ a ∈ L, ∀ K, a.embedS sig.flatPure fv' pv' ≠ node "mult" K := by
          intro a haL K hae
          have hnot := (heL a haL).1
          obtain ⟨_, rfl, hlK, _, _, _, _⟩ := canonical_eq_nest_of_embedS_node hd h (hcL a haL) hms hae
          obtain ⟨args', hsh, -⟩ := nest_shape (s := pureAC multSym) hlK (by simp [pureAC])
          rw [hsh] at hnot; simp [Term.isSum, pureAC] at hnot
        -- Partition `L` into `inv [_]` elements and atomic elements
        let isInv : Msg FN PN → Bool := fun x => match x with | .app "inv" [_] => true | _ => false
        let invs := L.filter isInv
        let pos := L.filter (fun x => !isInv x)
        have hperm_part : L.Perm (pos ++ invs) := by
          have hpart : ∀ K : List (Msg FN PN), K.Perm (K.filter (fun x => !isInv x) ++ K.filter isInv) := by
            intro K
            induction K with
            | nil => simp
            | cons x xs ihk =>
              cases hx : isInv x
              · simp only [List.filter_cons, hx, Bool.not_false, ↓reduceIte, Bool.false_eq_true, List.cons_append]
                exact ihk.cons x
              · simp only [List.filter_cons, hx, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                exact (ihk.cons x).trans List.perm_middle.symm
          exact hpart L
        have hpos_sub : pos.Sublist L := List.filter_sublist
        have hpos_at : ∀ a ∈ pos, IsDHAtom (a.embedS sig.flatPure fv' pv') := by
          intro a ha
          have haL := hpos_sub.subset ha
          have hni : isInv a = false := by simpa [pos] using (List.mem_filter.1 ha).2
          refine isDHAtom_of_not_dhNode (fun y hy => ?_) (hno_mult a haL) (hno_one a haL)
          obtain ⟨margs, rfl, hmy⟩ := canonical_eq_app_of_embedS_node hd hS (hcL a haL)
            (h.dh_nonFlat_not_flat hdh (by simp)) hy
          rcases margs with _ | ⟨my, _ | _⟩ <;> simp at hmy
          simp [isInv] at hni
        rcases hinvs : invs with _ | ⟨i1, _ | ⟨i2, irest⟩⟩
        · -- Zero `inv` elements: all elements of `L` are atomic
          have hatL : ∀ b ∈ L.map (Term.embedS sig.flatPure fv' pv'), IsDHAtom b := by
            intro b hb
            obtain ⟨a, haL, rfl⟩ := List.mem_map.1 hb
            have ha_pos : a ∈ pos := by
              have := hperm_part.mem_iff.1 haL
              rw [hinvs, List.append_nil] at this; exact this
            exact hpos_at a ha_pos
          exact mkMult_atoms (by simpa using hLlen) hatL hordL
        · -- Exactly one `inv` element `i1`
          have hi1_mem : i1 ∈ invs := by rw [hinvs]; simp
          have hi1_inv : isInv i1 = true := (List.mem_filter.1 hi1_mem).2
          have extract_inv : ∀ u : Msg FN PN, isInv u = true → ∃ y, u = .app "inv" [y] := fun u hu => by
            dsimp only [isInv] at hu
            split at hu
            · exact ⟨_, rfl⟩
            · cases hu
          obtain ⟨y, rfl⟩ := extract_inv i1 hi1_inv
          have hi1L : Term.app "inv" [y] ∈ L := (List.mem_filter.1 hi1_mem).1
          have hpos_ne : pos ≠ [] := by
            intro hnil
            have := hperm_part.length_eq
            rw [hnil, hinvs] at this; simp at this; omega
          -- From `DHC` of `i1.embedS = node "inv" [y.embedS]`, get `ns` with `y.embedS = prodOf ns`
          have hdhc_i1 : DHC (node "inv" [y.embedS sig.flatPure fv' pv']) := by
            have h1 := hdhcL _ hi1L
            rwa [embedS_app (h.dh_nonFlat_not_flat hdh (by simp)), List.map_cons, List.map_nil] at h1
          obtain ⟨ns, hns_ne, hatn, hy_prod⟩ := dhc_inv_shape hdhc_i1
          have hcy : Canonical sig.flatPure fv' pv' y :=
            (hcL _ hi1L).app_args hS rfl (h.dh_nonFlat_not_flat hdh (by simp)) y (by simp)
          have hord_ns : ns.Pairwise (fun a b => ule a b = true) := by
            rcases ns with _ | ⟨n0, _ | ⟨n1, r⟩⟩
            · exact absurd rfl hns_ne
            · simp
            · obtain ⟨Q, -, -, -, -, hordQ, hmapQ⟩ :=
                canonical_eq_nest_of_embedS_node hd h hcy hms hy_prod
              rwa [← hmapQ]
          -- Show `pos.map embedS` is disjoint from `ns`
          have hdisj : ∀ b ∈ pos.map (Term.embedS sig.flatPure fv' pv'), b ∉ ns := by
            intro b hb hbns
            obtain ⟨p, hp_pos, rfl⟩ := List.mem_map.1 hb
            obtain ⟨p1, p2, hpos_eq⟩ := List.append_of_mem hp_pos
            have hLperm : L.Perm (.app "inv" [y] :: p :: (p1 ++ p2)) := by
              refine hperm_part.trans ?_
              rw [hinvs, hpos_eq]
              refine List.perm_append_comm.trans (List.Perm.cons _ ?_)
              exact List.perm_middle
            rcases ns with _ | ⟨n0, _ | ⟨n1, r⟩⟩
            · exact absurd rfl hns_ne
            · -- `y.embedS = n0 = p.embedS`, so `y = p` (DH rule 4 or 11)
              simp only [List.mem_singleton] at hbns
              simp only [prodOf] at hy_prod
              have hyp : y = p := hcy.embedS_inj hd hS (hcL p (hpos_sub.subset hp_pos)) (hy_prod.trans hbns.symm)
              subst hyp
              rcases hp12 : p1 ++ p2 with _ | ⟨r0, rs⟩
              · rw [hp12] at hLperm
                have hp2 : L.Perm [y, .app "inv" [y]] := hLperm.trans (List.Perm.swap _ _ _)
                have heq_ac : Semantics.EqE sig.acEquations (nest (pureAC multSym) L)
                    (.app "mult" [y, .app "inv" [y]]) := by
                  simpa [nest, pureAC, multSym] using eqAC_nest_perm h hms hp2
                exact excludes _ heq_ac _ (.inl rfl) _ hdh4 (fun _ => y)
                  (by simp [EquationTerm.inst_var, EquationTerm.inst_app])
              · rw [hp12] at hLperm
                have hp2 : L.Perm (y :: .app "inv" [y] :: (r0 :: rs)) := hLperm.trans (List.Perm.swap _ _ _)
                have heq_ac : Semantics.EqE sig.acEquations (nest (pureAC multSym) L)
                    (.app "mult" [y, .app "mult" [.app "inv" [y], nest (pureAC multSym) (r0 :: rs)]]) := by
                  refine (eqAC_nest_perm h hms hp2).trans ?_
                  have h1 := (eqAC_nest_append h hms (L1 := [y]) (L2 := .app "inv" [y] :: r0 :: rs) (by simp) (by simp)).symm
                  have h2 := (eqAC_nest_append h hms (L1 := [.app "inv" [y]]) (L2 := r0 :: rs) (by simp) (by simp)).symm
                  simp only [nest, multSym, List.cons_append, List.nil_append] at h1 h2
                  exact h1.trans (Semantics.EqE.cong "mult" [y] [] h2)
                exact excludes _ heq_ac _ (.inl rfl) _ hdh11
                  (fun | 0 => y | _ => nest (pureAC multSym) (r0 :: rs))
                  (by simp [EquationTerm.inst_var, EquationTerm.inst_app])
            · -- `y = nest multPure Q`, `p ∈ Q` (DH rule 9 or 13)
              obtain ⟨Q, rfl, hlQ, hcQ, -, -, hmapQ⟩ :=
                canonical_eq_nest_of_embedS_node hd h hcy hms hy_prod
              have hpQ_mem : p.embedS sig.flatPure fv' pv' ∈ Q.map (Term.embedS sig.flatPure fv' pv') := by
                rw [hmapQ]; exact hbns
              obtain ⟨q, hqQ, hqp_emb⟩ := List.mem_map.1 hpQ_mem
              have hqp : q = p := (hcQ q hqQ).embedS_inj hd hS (hcL p (hpos_sub.subset hp_pos)) hqp_emb
              subst hqp
              obtain ⟨Q1, Q2, hQeq⟩ := List.append_of_mem hqQ
              have hQ'ne : Q1 ++ Q2 ≠ [] := by
                intro hnil
                have hlenQ : Q.length = (n0 :: n1 :: r).length := by rw [← hmapQ, List.length_map]
                have h1 := congrArg List.length hQeq
                have h2 := List.length_eq_zero_iff.2 hnil
                rw [List.length_append, List.length_cons] at h1
                rw [List.length_append] at h2; simp at hlenQ; omega
              have hQperm : Q.Perm ((Q1 ++ Q2) ++ [q]) := by
                rw [hQeq]; exact List.perm_middle.trans (List.perm_append_comm (l₁ := [q]) (l₂ := Q1 ++ Q2))
              have heq_y : Semantics.EqE sig.acEquations (nest (pureAC multSym) Q)
                  (.app "mult" [nest (pureAC multSym) (Q1 ++ Q2), q]) := by
                refine (eqAC_nest_perm h hms hQperm).trans ?_
                simpa [nest, multSym] using (eqAC_nest_append h hms hQ'ne (L2 := [q]) (by simp)).symm
              rcases hp12 : p1 ++ p2 with _ | ⟨r0, rs⟩
              · rw [hp12] at hLperm
                have heq_ac : Semantics.EqE sig.acEquations (nest (pureAC multSym) L)
                    (.app "mult" [.app "inv" [.app "mult" [nest (pureAC multSym) (Q1 ++ Q2), q]], q]) := by
                  have h1 : Semantics.EqE sig.acEquations (nest (pureAC multSym) L)
                      (.app "mult" [.app "inv" [nest (pureAC multSym) Q], q]) := by
                    simpa [nest, pureAC, multSym] using eqAC_nest_perm h hms hLperm
                  exact h1.trans (Semantics.EqE.cong "mult" [] [q] (Semantics.EqE.cong "inv" [] [] heq_y))
                exact excludes _ heq_ac _ (.inl rfl) _ hdh9
                  (fun | 0 => nest (pureAC multSym) (Q1 ++ Q2) | _ => q)
                  (by simp [EquationTerm.inst_var, EquationTerm.inst_app])
              · rw [hp12] at hLperm
                have heq_ac : Semantics.EqE sig.acEquations (nest (pureAC multSym) L)
                    (.app "mult" [.app "inv" [.app "mult" [nest (pureAC multSym) (Q1 ++ Q2), q]],
                      .app "mult" [q, nest (pureAC multSym) (r0 :: rs)]]) := by
                  have h1 := (eqAC_nest_append h hms (L1 := [.app "inv" [nest (pureAC multSym) Q]]) (L2 := q :: r0 :: rs) (by simp) (by simp)).symm
                  have h2 := (eqAC_nest_append h hms (L1 := [q]) (L2 := r0 :: rs) (by simp) (by simp)).symm
                  simp only [nest, multSym, List.cons_append, List.nil_append] at h1 h2
                  exact ((eqAC_nest_perm h hms hLperm).trans h1).trans
                    ((Semantics.EqE.cong "mult" [] [nest (pureAC multSym) (q :: r0 :: rs)] (Semantics.EqE.cong "inv" [] [] heq_y)).trans
                      (Semantics.EqE.cong "mult" [.app "inv" [.app "mult" [nest (pureAC multSym) (Q1 ++ Q2), q]]] [] h2))
                exact excludes _ heq_ac _ (.inl rfl) _ hdh13
                  (fun | 0 => nest (pureAC multSym) (Q1 ++ Q2) | 1 => q | _ => nest (pureAC multSym) (r0 :: rs))
                  (by simp [EquationTerm.inst_var, EquationTerm.inst_app])
          have hp_emb : (L.map (Term.embedS sig.flatPure fv' pv')).Perm
              (pos.map (Term.embedS sig.flatPure fv' pv') ++ [node "inv" [prodOf ns]]) := by
            have := hperm_part.map (Term.embedS sig.flatPure fv' pv')
            rw [hinvs, List.map_append] at this
            simpa [embedS_app (h.dh_nonFlat_not_flat hdh (f := "inv") (by simp)), hy_prod] using this
          exact mkMult_atoms_inv (by simp [hpos_ne]) hns_ne
            (fun b hb => by obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hb; exact hpos_at a ha)
            hatn hdisj (hordL.sublist (hpos_sub.map _)) hord_ns hordL hp_emb
        · -- Two or more `inv` elements `i1, i2`: DH rule 8 or 12!
          exfalso
          have hi1_inv : isInv i1 = true := (List.mem_filter.1 (show i1 ∈ invs by rw [hinvs]; simp)).2
          have hi2_inv : isInv i2 = true := (List.mem_filter.1 (show i2 ∈ invs by rw [hinvs]; simp)).2
          have extract_inv : ∀ u : Msg FN PN, isInv u = true → ∃ y, u = .app "inv" [y] := fun u hu => by
            dsimp only [isInv] at hu
            split at hu
            · exact ⟨_, rfl⟩
            · cases hu
          obtain ⟨y1, rfl⟩ := extract_inv i1 hi1_inv
          obtain ⟨y2, rfl⟩ := extract_inv i2 hi2_inv
          have hLperm : L.Perm (.app "inv" [y1] :: .app "inv" [y2] :: (pos ++ irest)) := by
            refine hperm_part.trans ?_
            rw [hinvs]
            exact List.perm_append_comm.trans (by simp only [List.cons_append]; exact List.Perm.cons _ (List.Perm.cons _ List.perm_append_comm))
          rcases hrest : pos ++ irest with _ | ⟨r0, rs⟩
          · rw [hrest] at hLperm
            have heq_ac : Semantics.EqE sig.acEquations (nest (pureAC multSym) L)
                (.app "mult" [.app "inv" [y1], .app "inv" [y2]]) := by
              simpa [nest, pureAC, multSym] using eqAC_nest_perm h hms hLperm
            exact excludes _ heq_ac _ (.inl rfl) _ hdh8
              (fun | 0 => y1 | _ => y2) (by simp [EquationTerm.inst_var, EquationTerm.inst_app])
          · rw [hrest] at hLperm
            have heq_ac : Semantics.EqE sig.acEquations (nest (pureAC multSym) L)
                (.app "mult" [.app "inv" [y1], .app "mult" [.app "inv" [y2], nest (pureAC multSym) (r0 :: rs)]]) := by
              refine (eqAC_nest_perm h hms hLperm).trans ?_
              have h1 := (eqAC_nest_append h hms (L1 := [.app "inv" [y1]]) (L2 := .app "inv" [y2] :: r0 :: rs) (by simp) (by simp)).symm
              have h2 := (eqAC_nest_append h hms (L1 := [.app "inv" [y2]]) (L2 := r0 :: rs) (by simp) (by simp)).symm
              simp only [nest, multSym, List.cons_append, List.nil_append] at h1 h2
              exact h1.trans (Semantics.EqE.cong "mult" [.app "inv" [y1]] [] h2)
            exact excludes _ heq_ac _ (.inl rfl) _ hdh12
              (fun | 0 => y1 | 1 => y2 | _ => nest (pureAC multSym) (r0 :: rs))
              (by simp [EquationTerm.inst_var, EquationTerm.inst_app])
      · exact absurd hname (fun he => sumOf_none.1 (h.dh_nonFlat_not_flat hdh (by simp)) (pureAC s) hsp he)
      · exact absurd hname (fun he => sumOf_none.1 (h.dh_nonFlat_not_flat hdh (by simp)) (pureAC s) hsp he)
    · exact absurd hfe (fun he => sumOf_none.1 (h.dh_nonFlat_not_flat hdh (by simp)) (pureAC s) hsp he)

/-- When `sig.dh = true ∧ sig.bp = true`, a `Canonical sig.flatPure`, `EmSorted`, `NormalForm`
    message has `BPC (m.embedS sig.flatPure fv' pv')`. -/
theorem bpc_of_normalForm (hd : AtomEmbedding fv' pv') (h : SubtermSig sig)
    (hdh : sig.dh = true) (hbp : sig.bp = true) :
    ∀ {m : Msg FN PN}, Canonical sig.flatPure fv' pv' m → EmSorted sig sig.flatPure fv' pv' m →
      NormalForm sig m → BPC (m.embedS sig.flatPure fv' pv') := by
  have hS := h.flatPure_syms
  have hbp_mem : ∀ r ∈
      [⟨.app "pmult" [.app "one" [], .var 3], .var 3⟩,
       ⟨.app "pmult" [.var 0, .app "pmult" [.var 1, .var 3]], .app "pmult" [.app "mult" [.var 0, .var 1], .var 3]⟩,
       ⟨.app "em" [.app "pmult" [.var 0, .var 3], .var 4], .app "exp" [.app "em" [.var 3, .var 4], .var 0]⟩],
      r ∈ sig.rewriteRules := fun r hr =>
    mem_rewriteRules.2 (.inr (.inr (.inr (.inl ⟨hdh, hbp, by rw [bpRewriteRules_eq]; exact hr⟩))))
  have hbp1 : (⟨.app "pmult" [.app "one" [], .var 3], .var 3⟩ : Equation) ∈ sig.rewriteRules := hbp_mem _ (by simp)
  have hbp2 : (⟨.app "pmult" [.var 0, .app "pmult" [.var 1, .var 3]], .app "pmult" [.app "mult" [.var 0, .var 1], .var 3]⟩ : Equation) ∈ sig.rewriteRules := hbp_mem _ (by simp)
  have hbp3 : (⟨.app "em" [.app "pmult" [.var 0, .var 3], .var 4], .app "exp" [.app "em" [.var 3, .var 4], .var 0]⟩ : Equation) ∈ sig.rewriteRules := hbp_mem _ (by simp)
  intro m hm
  induction hm with
  | fresh n => intro _ _; simp only [Term.embedS]; exact BPC.leaf _ (hd.fv_app n)
  | pub p => intro _ _; simp only [Term.embedS]; exact BPC.leaf _ (hd.pv_app p)
  | app f args hf hargs ih =>
    intro hem hnf
    have excludes := normalForm_iff_rules.mp hnf
    rw [embedS_app hf]
    have hemArgs : ∀ a ∈ args, EmSorted sig sig.flatPure fv' pv' a := by
      cases hem with | app _ _ _ ha => exact ha
    have hchildren : ∀ b ∈ args.map (Term.embedS sig.flatPure fv' pv'), BPC b := fun b hb => by
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hb
      exact ih a ha (hemArgs a ha) (NormalForm.sub (.arg ha (.refl _)) hnf)
    refine BPC.node f (args.map (Term.embedS sig.flatPure fv' pv')) ⟨fun s p hfp hsp => ?_, fun p q hfe hpq => ?_⟩ hchildren
    · -- `f = "pmult"`, `args = [ms, mp]`
      subst hfp
      rcases args with _ | ⟨ms, _ | ⟨mp, _ | _⟩⟩ <;> simp at hsp
      obtain ⟨rfl, rfl⟩ := hsp
      refine ⟨fun t q hv => ?_, fun hs1 => ?_⟩
      · have hpe := eq_node_of_view' hv
        obtain ⟨margs, rfl, hmap⟩ := canonical_eq_app_of_embedS_node hd hS (hargs mp (by simp))
          (h.pmult_not_flat hdh hbp) hpe
        rcases margs with _ | ⟨mt, _ | ⟨mq, _ | _⟩⟩ <;> simp at hmap
        exact excludes _ (.refl _) _ (.inl rfl) _ hbp2
          (fun | 0 => ms | 1 => mt | _ => mq)
          (by simp [EquationTerm.inst_var, EquationTerm.inst_app])
      · obtain ⟨margs, rfl, hmap⟩ := canonical_eq_app_of_embedS_node hd hS (hargs ms (by simp))
          (h.dh_nonFlat_not_flat hdh (by simp)) hs1
        have : margs = [] := List.map_eq_nil_iff.1 hmap; subst this
        exact excludes _ (.refl _) _ (.inl rfl) _ hbp1 (fun _ => mp)
          (by simp [EquationTerm.inst_var, EquationTerm.inst_app])
    · -- `f = "em"`, `args = [mp, mq]`
      subst hfe
      rcases args with _ | ⟨mp, _ | ⟨mq, _ | _⟩⟩ <;> simp at hpq
      obtain ⟨rfl, rfl⟩ := hpq
      refine ⟨fun t r hv => ?_, fun t r hv => ?_, ?_⟩
      · have hpe := eq_node_of_view' hv
        obtain ⟨margs, rfl, hmap⟩ := canonical_eq_app_of_embedS_node hd hS (hargs mp (by simp))
          (h.pmult_not_flat hdh hbp) hpe
        rcases margs with _ | ⟨mt, _ | ⟨mr, _ | _⟩⟩ <;> simp at hmap
        exact excludes _ (.refl _) _ (.inl rfl) _ hbp3
          (fun | 0 => mt | 3 => mr | _ => mq)
          (by simp [EquationTerm.inst_var, EquationTerm.inst_app])
      · have hqe := eq_node_of_view' hv
        obtain ⟨margs, rfl, hmap⟩ := canonical_eq_app_of_embedS_node hd hS (hargs mq (by simp))
          (h.pmult_not_flat hdh hbp) hqe
        rcases margs with _ | ⟨mt, _ | ⟨mr, _ | _⟩⟩ <;> simp at hmap
        have hcomm : Semantics.EqE sig.acEquations (.app "em" [mp, .app "pmult" [mt, mr]])
            (.app "em" [.app "pmult" [mt, mr], mp]) :=
          Semantics.EqE.inst (h.emComm_mem_acEquations hdh hbp) (fun | 3 => mp | _ => .app "pmult" [mt, mr])
        exact excludes _ hcomm _ (.inl rfl) _ hbp3
          (fun | 0 => mt | 3 => mr | _ => mp)
          (by simp [EquationTerm.inst_var, EquationTerm.inst_app])
      · cases hem with
        | app _ _ hle _ => exact hle mp mq hdh hbp rfl rfl
  | sum sp L hsp hl hne hcL heL hoL ih =>
    intro hem hnf
    obtain ⟨s, hs, rfl⟩ := h.sumOf_flat_of_flatPure hsp
    have hsubL : ∀ x ∈ L, Tamarin.Sub x (nest (pureAC s) L) := fun x hx =>
      sub_of_mem_nestElems (s := pureAC s) (by rw [nestElems_nest heL]; exact hx)
    rw [embedS_nest_node hd hS hsp heL hl hne]
    refine BPC_node_of_ne
      (fun he => sumOf_none.1 (h.pmult_not_flat hdh hbp) (pureAC s) hsp he)
      (fun he => sumOf_none.1 (h.em_not_flat hdh hbp) (pureAC s) hsp he) fun b hb => ?_
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hb
    exact ih x hx (hem.sub (hsubL x hx)) (NormalForm.sub (hsubL x hx) hnf)

/-- **Normal forms are unique modulo `sig.acEquations`.** Any normal form `n` of a message `a`
    equals the canonical normal form `c` with the value of `a`. -/
theorem eqAC_canonical_of_normalForm (hd : AtomEmbedding fv' pv') (h : SubtermSig sig)
    (hconf : Confluent FN PN sig.rules) {a n c : Msg FN PN}
    (hn : IsNormalFormOf sig a n)
    (hc : Canonical sig.flat fv' pv' c) (hv : a.val sig fv' pv' = c.embedS sig.flat fv' pv') :
    Semantics.EqE sig.acEquations n c := by
  obtain ⟨hb, heq, hnf⟩ := hn
  have hS := h.norm.syms
  obtain ⟨c', hc'p, hem', -, hbin⟩ := exists_acCanonical hd h n
  obtain ⟨hbin', heq'⟩ := hbin (h.sumBinary hb)
  have hnf' : NormalForm sig c' := fun m' hm' => hnf m' (heq'.trans hm')
  have hirr : Irreducible sig.rules c' := irreducible_of_normalForm h hnf'
  have hc' : Canonical sig.flat fv' pv' c' := canonical_of_normalForm hd h hc'p hbin' hnf'
  have heq_emb : c'.embedS sig.flatPure fv' pv' = c'.embedS sig.flat fv' pv' :=
    (canonical_to_flatPure hd h hc').2
  have hI' : NF sig (c'.embedS sig.flat fv' pv') :=
    ⟨fun hdh => heq_emb ▸ dhc_of_normalForm hd h hdh hc'p hbin' hnf',
     fun hdh hbp => heq_emb ▸ bpc_of_normalForm hd h hdh hbp hc'p hem' hnf'⟩
  have h1 : c'.val sig fv' pv' = c'.embedS sig.flat fv' pv' :=
    selfValued_all hd h.norm c' hc' hirr hI'
  have h2 : n.val sig fv' pv' = c'.val sig fv' pv' :=
    val_respects_all hd h.norm hconf (h.eqAll_of_eqAC heq')
  have h3 : a.val sig fv' pv' = n.val sig fv' pv' :=
    val_respects_all hd h.norm hconf (h.eqAll.1 heq)
  have hcc : c' = c := hc'.embedS_inj hd hS hc (by rw [← h1, ← h2, ← h3, hv])
  rw [← hcc]
  exact heq'

end NormalForms

/-! ## The theorem -/

section Main

variable {FN PN : Type} [DecidableEq FN] [DecidableEq PN]
variable [Bytes.Def] [Bytes.Has AppF]
variable [Bytes.Has Literal.BytesPart.Functor] [Bytes.Has Random.BytesPart.Functor]
variable {sig : Signature} {fv' : FN → Bytes} {pv' : PN → Bytes}

/-- Every `union` node reachable in `y` has at most 2 arguments. -/
inductive NoUnionGt2 : Bytes → Prop
  | leaf (b : Bytes) : b.view? AppF = none → NoUnionGt2 b
  | node (f : String) (args : List Bytes) :
      (f = "union" → args.length ≤ 2) → (∀ a ∈ args, NoUnionGt2 a) → NoUnionGt2 (node f args)

theorem NoUnionGt2.arg {f : String} {args : List Bytes} {x : Bytes} {y : Bytes}
    (h : NoUnionGt2 y) (hv : y.view? AppF = some ⟨f, args⟩) (hx : x ∈ args) : NoUnionGt2 x := by
  cases h with
  | leaf _ hnone => rw [hnone] at hv; cases hv
  | node f' args' _ hall =>
    rw [node_view] at hv
    simp only [Option.some.injEq, AppF.mk.injEq] at hv
    obtain ⟨rfl, rfl⟩ := hv
    exact hall x hx

theorem NoUnionGt2.union_le {args : List Bytes} {y : Bytes}
    (h : NoUnionGt2 y) (hv : y.view? AppF = some ⟨"union", args⟩) : args.length ≤ 2 := by
  cases h with
  | leaf _ hnone => rw [hnone] at hv; cases hv
  | node f' args' hle _ =>
    rw [node_view] at hv
    simp only [Option.some.injEq, AppF.mk.injEq] at hv
    obtain ⟨rfl, rfl⟩ := hv
    exact hle rfl

theorem strictSubterm_to_nil_of_noUnionGt2 {x y : Bytes} (h : StrictSubterm x y) (hy : NoUnionGt2 y) :
    StrictSubtermAC [] x y ∧ NoUnionGt2 x := by
  induction h with
  | arg hv hx => exact ⟨.arg hv hx, hy.arg hv hx⟩
  | union hv h2 hlt _ =>
    have := hy.union_le hv
    omega
  | trans _ _ ih1 ih2 =>
    obtain ⟨h2, hz⟩ := ih2 hy
    obtain ⟨h1, hx⟩ := ih1 hz
    exact ⟨.trans h1 h2, hx⟩

theorem noUnionGt2_embedS (hd : AtomEmbedding fv' pv') (hnat : sig.nat = false)
    (hfu : hasFreeUnionGt2 sig = false) (hflat : sig.flat = []) :
    ∀ {m : Msg FN PN}, m.Built sig → NoUnionGt2 (m.embedS sig.flat fv' pv') := by
  intro m hm
  induction hm with
  | fresh n => simp only [Term.embedS]; exact .leaf _ (hd.fv_app n)
  | pub p => simp only [Term.embedS]; exact .leaf _ (hd.pv_app p)
  | app f args hf _ ih =>
    have hsum : sumOf sig.flat f = none := by rw [hflat]; rfl
    rw [embedS_app hsum]
    refine .node f (args.map (Term.embedS sig.flat fv' pv')) (fun hfu' => ?_) fun b hb => by
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hb; exact ih a ha
    rw [List.length_map]
    subst hfu'
    simp only [Signature.hasSym, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hf
    obtain ⟨s, hs, hname, harity⟩ := hf
    have hms : sig.multiset = false := by
      cases h : sig.multiset with
      | false => rfl
      | true => simp [Signature.flat, Signature.sums, h] at hflat
    unfold hasFreeUnionGt2 at hfu
    simp only [hms, Bool.not_false, Bool.true_and, List.any_eq_false, Bool.and_eq_true,
      beq_iff_eq, decide_eq_true_eq, not_and] at hfu
    have := hfu s hs hname
    omega
  | nat _ hn _ => rw [hnat] at hn; cases hn

/-- With these signatures, on any value of a built message, `subtermOf sig` agrees with
    `StrictSubtermAC (subtermACNames sig)`. -/
theorem SubtermSig.subtermOf_iff (hd : AtomEmbedding fv' pv') (h : SubtermSig sig)
    {cb : Msg FN PN} (hbb : cb.Built sig) (x : Bytes) :
    subtermOf sig x (cb.embedS sig.flat fv' pv') ↔
      StrictSubtermAC (subtermACNames sig) x (cb.embedS sig.flat fv' pv') := by
  unfold subtermOf
  rw [h.nat]
  simp only [Bool.false_eq_true, ↓reduceIte]
  split
  · exact Iff.rfl
  · rename_i hno
    simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_true] at hno
    obtain ⟨⟨⟨hfu, hx⟩, hdh⟩, hac_ne⟩ := hno
    have hac : sig.ac = [] := List.isEmpty_iff.1 (by cases h : sig.ac.isEmpty <;> simp_all)
    cases hms : sig.multiset with
    | true =>
      have hnames : subtermACNames sig = ["union"] := by simp [subtermACNames, hms, hx, hdh, hac]
      rw [hnames]
      exact strictSubtermAC_union.symm
    | false =>
      have hnames : subtermACNames sig = [] := by simp [subtermACNames, hms, hx, hdh, hac]
      have hflat : sig.flat = [] := by simp [Signature.flat, Signature.sums, hms, hx, hdh, hac]
      rw [hnames]
      exact ⟨fun hlt => (strictSubterm_to_nil_of_noUnionGt2 hlt (noUnionGt2_embedS hd h.nat hfu hflat hbb)).1,
        StrictSubtermAC.toStrictSubterm_nil⟩

/-- **The DSL's subterm relation is the book's.** Let `a` and `b` be messages with the
    canonical normal forms `ca` and `cb`, built from the signature. The value of `a` is below
    the value of `b` in the DSL's relation iff `a << b` in the semantics: the normal
    form of `a` is a subterm of the normal form of `b`, modulo associativity and
    commutativity (and commutativity of `em` with bilinear pairing). -/
theorem strictSubtermAC_iff_sub (hd : AtomEmbedding fv' pv') (h : SubtermSig sig)
    (hconf : Confluent FN PN sig.rules) {a b ca cb : Msg FN PN}
    (hca : Canonical sig.flat fv' pv' ca) (hia : Irreducible sig.rules ca)
    (hNFa : NF sig (ca.embedS sig.flat fv' pv')) (hba : ca.Built sig)
    (hva : a.val sig fv' pv' = ca.embedS sig.flat fv' pv') (hea : Tamarin.EqE sig.allEquations a ca)
    (hcb : Canonical sig.flat fv' pv' cb) (hib : Irreducible sig.rules cb)
    (hNFb : NF sig (cb.embedS sig.flat fv' pv')) (hbb : cb.Built sig)
    (hvb : b.val sig fv' pv' = cb.embedS sig.flat fv' pv') (heb : Tamarin.EqE sig.allEquations b cb) :
    StrictSubtermAC (subtermACNames sig) (a.val sig fv' pv') (b.val sig fv' pv') ↔
      Subterm sig a b := by
  have hS := h.norm.syms
  constructor
  · intro hlt
    rw [hva, hvb] at hlt
    obtain ⟨cx, hcx, -, hex, hsub⟩ := subAC_of_strictSubterm hd h hlt cb hcb hbb rfl
    have hxa : cx = ca := hcx.embedS_inj hd hS hca hex
    rw [hxa] at hsub
    exact ⟨ca, cb, ⟨hba, h.eqAll.2 hea, normalForm_of_canonical hd h hca hia hNFa (h.sumBinary hba)⟩,
      ⟨hbb, h.eqAll.2 heb, normalForm_of_canonical hd h hcb hib hNFb (h.sumBinary hbb)⟩, hsub⟩
  · rintro ⟨s', t', hs', ht', hsub⟩
    have e1 := eqAC_canonical_of_normalForm hd h hconf hs' hca hva
    have e2 := eqAC_canonical_of_normalForm hd h hconf ht' hcb hvb
    obtain ⟨x, y, hx, hy, hxy⟩ := hsub.congr e1 e2
    have hybin : y.SumBinary sig.flat := (h.sumBinary_iff hy).2 (h.sumBinary hbb)
    have key := strictSubterm_of_subSynt hd h hxy hybin
    rw [acVal_respects hd h hx, acVal_respects hd h hy,
      acVal_canonical hd h hca hNFa, acVal_canonical hd h hcb hNFb] at key
    rw [hva, hvb]
    exact key

end Main

/-! ## The relation is strict

  The paper asks that a subterm relation is "a strict partial order". The relation modulo
  associativity and commutativity is transitive (`SubAC.trans`), and no message is below
  itself: the equations of associativity and commutativity keep the number of function
  applications of a message, and a syntactic subterm has fewer. -/

section Strict

variable {FN PN : Type}

open Tamarin.Semantics.Term in
/-- The number of atoms and function applications of a message. -/
def _root_.Tamarin.Semantics.Term.nodes : Msg FN PN → Nat
  | .fresh _ => 1
  | .pub _ => 1
  | .app _ args => 1 + (args.map (fun (a : Msg FN PN) => a.nodes)).sum

theorem nodes_le_sum {l : List (Msg FN PN)} {a : Msg FN PN} (ha : a ∈ l) :
    a.nodes ≤ (l.map (fun a => a.nodes)).sum := by
  induction l with
  | nil => simp at ha
  | cons b t ih =>
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.1 ha with rfl | h
    · omega
    · have := ih h; omega

open Tamarin.Semantics.SubSynt in
theorem _root_.Tamarin.Semantics.SubSynt.nodes_lt {u t : Msg FN PN} (h : SubSynt u t) : u.nodes < t.nodes := by
  induction h with
  | arg ha => simp only [Term.nodes]; have := nodes_le_sum ha; omega
  | trans _ _ ih1 ih2 => omega

open Tamarin.Semantics.EqE in
theorem _root_.Tamarin.Semantics.EqE.nodes_eq {E : List Equation}
    (hE : ∀ e ∈ E, ∀ θ : Nat → Msg FN PN, (e.lhs.inst θ).nodes = (e.rhs.inst θ).nodes)
    {a b : Msg FN PN} (h : Semantics.EqE E a b) : a.nodes = b.nodes := by
  induction h with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | cong f pre post _ ih =>
    simp only [Term.nodes, List.map_append, List.map_cons, List.sum_append, List.sum_cons, ih]
  | inst he θ => exact hE _ he θ

/-- The two sides of an equation of associativity or commutativity have the same number of
    function applications. -/
theorem acEquations_nodes (sig : Signature) :
    ∀ e ∈ sig.acEquations, ∀ θ : Nat → Msg FN PN, (e.lhs.inst θ).nodes = (e.rhs.inst θ).nodes := by
  have hac : ∀ f : String, ∀ e ∈ acEqs f, ∀ θ : Nat → Msg FN PN,
      (e.lhs.inst θ).nodes = (e.rhs.inst θ).nodes := by
    intro f e he θ
    have e' : acEqs f = [⟨.app f [.var 0, .app f [.var 1, .var 2]], .app f [.app f [.var 0, .var 1], .var 2]⟩,
        ⟨.app f [.var 0, .var 1], .app f [.var 1, .var 0]⟩] := rfl
    rw [e'] at he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl <;> simp [EquationTerm.inst_var, EquationTerm.inst_app, Term.nodes] <;> omega
  intro e he θ
  rcases mem_acEquations.1 he with ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, -, h⟩ | ⟨-, h⟩ | ⟨s, -, h⟩
  · exact hac "union" e h θ
  · exact hac _ e h θ
  · exact hac _ e h θ
  · obtain rfl := List.mem_singleton.mp h
    change (EquationTerm.inst θ (.app "em" [.var 3, .var 4])).nodes =
      (EquationTerm.inst θ (.app "em" [.var 4, .var 3])).nodes
    simp [EquationTerm.inst_var, EquationTerm.inst_app, Term.nodes]
    omega
  · exact hac "%+" e h θ
  · exact hac _ e h θ

/-- **No message is a subterm of itself modulo associativity and commutativity**, for the
    equations of every signature. -/
theorem subAC_irrefl (sig : Signature) (m : Msg FN PN) : ¬ SubAC sig.acEquations m m := by
  rintro ⟨a, b, ha, hb, hab⟩
  have h1 := EqE.nodes_eq (acEquations_nodes sig) ha
  have h2 := EqE.nodes_eq (acEquations_nodes sig) hb
  have := hab.nodes_lt
  omega

variable [DecidableEq FN] [DecidableEq PN]
variable [Bytes.Def] [Bytes.Has AppF]
variable [Bytes.Has Literal.BytesPart.Functor] [Bytes.Has Random.BytesPart.Functor]
variable {sig : Signature} {fv' : FN → Bytes} {pv' : PN → Bytes}

/-- **No message is below itself**, for the signatures of the theorem: its normal forms are
    equal modulo associativity and commutativity. -/
theorem sub_irrefl (hd : AtomEmbedding fv' pv') (h : SubtermSig sig) (hconf : Confluent FN PN sig.rules)
    (a : Msg FN PN) : ¬ Subterm sig a a := by
  rintro ⟨s', t', hs', ht', hsub⟩
  obtain ⟨c, hc, -, hv, -⟩ := exists_canon_val_all hd h.norm a
  exact subAC_irrefl sig c (hsub.congr (eqAC_canonical_of_normalForm hd h hconf hs' hc hv)
    (eqAC_canonical_of_normalForm hd h hconf ht' hc hv))

end Strict

/-! ## Signatures without associative-commutative symbols

  Without such symbols the relation needs no values: a message has one normal form, which the
  normaliser on messages computes (`nf`, `Equations/Normalise.lean`), and `s << t` holds iff
  the normal form of `s` is a syntactic subterm of the normal form of `t`. -/

section NoAC

variable {FN PN : Type} [DecidableEq FN] [DecidableEq PN]

/-- Without equations, equal messages are the same message. -/
theorem eqE_nil {a b : Msg FN PN} (h : Semantics.EqE [] a b) : a = b := by
  induction h with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | cong f pre post _ ih => rw [ih]
  | inst he => cases he

/-- **Without AC symbols, `s << t` is the syntactic relation between normal forms.** The
    signature has no equations of associativity and commutativity, and its rewriting rules are
    the theory's equations, which are subterm-convergent and confluent. -/
theorem sub_iff_nf {sig : Signature} (hAC : sig.acEquations = []) (hR : sig.rewriteRules = sig.rules)
    (hsc : sig.subtermConvergent = true) (hconf : Confluent FN PN sig.rules) {a b : Msg FN PN}
    (ha : (nf sig.rules a).Built sig) (hb : (nf sig.rules b).Built sig) :
    Subterm sig a b ↔ SubSynt (nf sig.rules a) (nf sig.rules b) := by
  have hsc' : ∀ r ∈ sig.rules, r.subtermConvergent sig.rules = true := by
    simpa [Signature.subtermConvergent] using hsc
  have eqRules {s t : Msg FN PN} : Semantics.EqE sig.equations s t ↔ Semantics.EqE sig.rules s t := by
    rw [eqE_parts, hR, hAC, List.append_nil]
  -- a normal form of a message is the one that the normaliser computes
  have hnf : ∀ {m n : Msg FN PN}, IsNormalFormOf sig m n → n = nf sig.rules m := by
    rintro m n ⟨-, heq, hn⟩
    have hn := normalForm_iff_rules.mp hn
    rw [hR] at hn
    have hirr : Irreducible sig.rules n := by
      intro x hstep
      obtain ⟨u, hu, r, hr, θ, rfl⟩ := redex_of_step hstep
      exact hn n (.refl _) _ (sub_iff.1 hu) r hr θ rfl
    rw [(eqE_iff_nf hsc' hconf).1 ((eqE_iff _).1 (eqRules.mp heq)), nf_self_of_irreducible hirr]
  have hself : ∀ m : Msg FN PN, (nf sig.rules m).Built sig →
      IsNormalFormOf sig m (nf sig.rules m) := by
    intro m hm
    refine ⟨hm, ?_, ?_⟩
    · exact eqRules.mpr ((eqE_iff _).2 (Tamarin.EqE.of_steps (nf_steps sig.rules m)))
    · rw [normalForm_iff_rules, hAC, hR]
      intro m' hm' u hu e he θ heq
      obtain rfl := eqE_nil hm'
      have hstep : Step sig.rules u (e.rhs.inst θ) := by
        rw [heq]; exact .root he θ
      obtain ⟨t', ht'⟩ := (sub_iff.2 hu).step hstep
      exact nf_irreducible hsc' m t' ht'
  constructor
  · rintro ⟨s', t', hs', ht', x, y, hx, hy, hxy⟩
    rw [hAC] at hx hy
    obtain rfl := eqE_nil hx
    obtain rfl := eqE_nil hy
    rw [← hnf hs', ← hnf ht']
    exact hxy
  · intro hsub
    exact ⟨_, _, hself a ha, hself b hb, _, _, .refl _, .refl _, hsub⟩

end NoAC

end TamarinDyLean
