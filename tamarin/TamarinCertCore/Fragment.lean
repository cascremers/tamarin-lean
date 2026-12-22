/-
  The fragment without AC and commutative symbols, stated once.

  For theories whose equational theory has no AC part and whose equations are
  subterm-convergent, the terms of a normal dependency graph are in normal form,
  unification is syntactic (`Cert/Unify.lean`), and two normal forms that are equal modulo
  the equations are equal (`eq_of_eqE` in `Cert/Free.lean`, with confluence as a
  hypothesis). The checker itself is stated modulo the axioms of AC and commutative symbols
  (`Cert/Check.lean`); the larger fragment with such symbols is `SigCertB`
  (`Cert/AC/Fragment.lean`).

  `sigCertOk` is that condition on a signature, in terms of the semantics' `Signature`:
  * no algorithmic built-in (`multiset`, `dh`, `xor`, `bp`, `nat`), no AC symbol, no derived
    rule, no destructor;
  * the equations are subterm-convergent, their right-hand sides are declared,
    and no equation rewrites a number (`noNumHead`).
  `certFragment` is the condition on a theory: `sigCertOk` and `Theory.inFragment`.

  Everything that the proofs of `Cert/` need of the fragment is derived here from `SigCert`,
  the propositional form of `sigCertOk` (`sigCert_of_ok`, `SigCert.of_theory`):
  * the equations `E` of the theory (`Signature.equations`) are its stated equations
    `Signature.rules` (`SigCert.equations_eq`);
  * they are subterm-convergent, so `nf` gives normal forms (`SigCert.hsc`);
  * the attacker's rules (`messageDeductionRules`) are the book's: no destructor, element or
    number rules (`SigCertB.messageDeductionRules_eq`, `Cert/NormalForm/Attacker.lean`);
  * an instance of a declared term by a valuation that respects sorts is a message over the
    signature (`declared_inst_built`), normalising such a message gives one
    (`SigCert.nf_built`), and numbers are irreducible (`SigCert.isNat_irreducible`; the
    semantics gives a number to every variable of sort *nat*, also without the built-in).

  The condition says nothing about reducible function symbols in protocol rules: the rules
  of the dependency graphs are a set of variants of the protocol rules, and what is needed
  of it is `VariantsComplete` (`Cert/Variants.lean`), a hypothesis of the theorems of
  `Cert/NormalForm/Main.lean`. `Theory.inFragment` is asked of the rules as written, not of
  their variants.
-/
import TamarinShared.Common
import Tamarin.Semantics

namespace Tamarin.Cert

open Tamarin.Semantics

/-- No equation rewrites a number: no left-hand side is an application of `%1` or `%+`. -/
def noNumHead (sig : Signature) : Bool :=
  sig.rules.all fun e => match e.lhs with
    | .app f _ => f != BuiltinConstant.natOne && f != BuiltinConstant.natPlus
    | .var _ => true

/-- **The checker's fragment of signatures.** No algorithmic built-in (multisets, exclusive or,
    Diffie-Hellman, bilinear pairing, natural numbers), no user-defined AC symbol, no derived
    rule, no destructor; the equations are subterm-convergent, their right-hand sides use
    declared symbols, and none rewrites a number. -/
def sigCertOk (sig : Signature) : Bool :=
  !sig.multiset && !sig.dh && !sig.xor && !sig.bp && !sig.nat && sig.ac.isEmpty &&
  sig.derived.isEmpty && sig.destructors.isEmpty &&
  sig.subtermConvergent && rhsDeclared sig && noNumHead sig

/-- **The checker's fragment of theories**: the checker's fragment of signatures, and the
    fragment of `semantics_iff_dsl` (`Theory.inFragment`: well-formed rules, closed and guarded
    restrictions and lemmas over declared irreducible symbols, without the reserved actions). -/
def certFragment (T : Theory) : Bool :=
  sigCertOk T.sig && T.inFragment

/-- What `sigCertOk` says, as propositions. -/
structure SigCert (sig : Signature) : Prop where
  multiset : sig.multiset = false
  dh : sig.dh = false
  xor : sig.xor = false
  bp : sig.bp = false
  nat : sig.nat = false
  ac : sig.ac = []
  derived : sig.derived = []
  destructors : sig.destructors = []
  sc : ∀ r ∈ sig.rules, r.subtermConvergent sig.rules = true
  rhs : ∀ r ∈ sig.rules, EquationTerm.declaredB sig r.rhs = true
  numHead : ∀ r ∈ sig.rules, ∀ f ps, r.lhs = .app f ps →
    f ≠ BuiltinConstant.natOne ∧ f ≠ BuiltinConstant.natPlus

theorem sigCert_of_ok {sig : Signature} (h : sigCertOk sig = true) : SigCert sig := by
  simp only [sigCertOk, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_iff,
    Signature.subtermConvergent, rhsDeclared, noNumHead, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hms, hdh⟩, hxor⟩, hbp⟩, hnat⟩, hac⟩, hder⟩, hdes⟩, hsc⟩, hrd⟩, hnn⟩ := h
  refine ⟨hms, hdh, hxor, hbp, hnat, hac, hder, hdes, hsc, hrd, ?_⟩
  · intro r hr f ps hl
    have := hnn r hr
    rw [hl] at this
    simpa using this

theorem SigCert.of_theory {T : Theory} (h : certFragment T = true) : SigCert T.sig := by
  simp only [certFragment, Bool.and_eq_true] at h
  exact sigCert_of_ok h.1

theorem inFragment_of_cert {T : Theory} (h : certFragment T = true) : T.inFragment = true := by
  simp only [certFragment, Bool.and_eq_true] at h
  exact h.2

namespace SigCert

variable {sig : Signature}

/-- No AC axioms. -/
theorem acEquations_eq (h : SigCert sig) : sig.acEquations = [] := by
  simp [Signature.acEquations, h.multiset, h.xor, h.dh, h.nat, h.ac]

/-- The rewrite rules are the stated equations. -/
theorem rewriteRules_eq (h : SigCert sig) : sig.rewriteRules = sig.rules := by
  simp [Signature.rewriteRules, Signature.stated, h.xor, h.dh, h.ac, h.derived]

/-- **The equations of the theory are its stated equations**: equality modulo `E`, and the
    traces modulo `E`, are those of the rewrite rules `sig.rules`. -/
theorem equations_eq (h : SigCert sig) : sig.equations = sig.rules := by
  simp [Signature.equations, Signature.stated, h.multiset, h.xor, h.dh, h.nat, h.ac, h.derived]

/-- The equations are subterm-convergent. -/
theorem hsc (h : SigCert sig) : ∀ r ∈ sig.equations, r.subtermConvergent sig.equations = true := by
  rw [h.equations_eq]; exact h.sc

/-- Every left-hand side is an application. -/
theorem hl (h : SigCert sig) : ∀ r ∈ sig.equations, ∃ g ps, r.lhs = .app g ps :=
  fun r hr => (Equation.subtermConvergent_spec (h.hsc r hr)).1

/-- A function symbol is reducible iff it is at the root of a stated equation. -/
theorem isReducible_iff (h : SigCert sig) (f : FunctionSymbolName) :
    isReducible sig f = true ↔ ∃ r ∈ sig.rules, ∃ ps, r.lhs = .app f ps := by
  simp only [isReducible, h.xor, h.dh, h.ac, Bool.false_and, Bool.or_false, List.any_nil,
    List.any_eq_true]
  constructor
  · rintro ⟨r, hr, hm⟩
    refine ⟨r, hr, ?_⟩
    cases hl : r.lhs using EquationTerm.cases with
    | var n => simp [hl] at hm
    | app g ps => simp [hl] at hm; exact ⟨ps, by rw [hm]⟩
  · rintro ⟨r, hr, ps, hl⟩
    exact ⟨r, hr, by simp [hl]⟩

end SigCert

/-! ## Messages over the signature and normal forms -/

section Built

variable {FN PN : Type} {sig : Signature}

theorem declaredListB_iff (sig : Signature) : ∀ ps : List EquationTerm,
    EquationTerm.declaredListB sig ps = true ↔ ∀ p ∈ ps, EquationTerm.declaredB sig p = true
  | [] => by simp [EquationTerm.declaredListB]
  | p :: ps => by simp [EquationTerm.declaredListB, declaredListB_iff sig ps]

/-- The instance of a declared side of an equation, with messages over the signature for its
    variables, is a message over the signature. -/
theorem declaredB_inst_built (θ : Nat → Msg FN PN) : ∀ p : EquationTerm,
    EquationTerm.declaredB sig p = true → (∀ n ∈ p.vars, (θ n).Built sig) →
      (p.inst θ).Built sig := by
  intro p
  induction p using EquationTerm.ind with
  | hvar n =>
    intro _ hv
    rw [EquationTerm.inst_var]
    exact hv n (by simp [Semantics.Term.vars_var])
  | happ f ps ih =>
    intro hd hv
    simp only [EquationTerm.declaredB, Bool.and_eq_true, declaredListB_iff] at hd
    rw [EquationTerm.inst_app]
    refine .app f _ (by simpa using hd.1) ?_
    intro a ha
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 ha
    refine ih p hp (hd.2 p hp) (fun n hn => hv n ?_)
    simp only [Semantics.Term.vars_app, List.mem_flatMap]
    exact ⟨p, hp, hn⟩

/-- The arguments of a message over the signature are messages over it. -/
theorem built_app_args {f : FunctionSymbolName} {args : List (Msg FN PN)}
    (hb : Msg.Built sig (.app f args)) : ∀ a ∈ args, a.Built sig := by
  cases hb with
  | app _ _ _ hargs => exact hargs
  | nat _ hn ht =>
    intro a ha
    cases ht with
    | one => cases ha
    | plus h1 h2 =>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl
      · exact .nat _ hn h1
      · exact .nat _ hn h2

theorem declaredList_iff (sig : Signature) : ∀ ts : List TheoryTerm,
    Term.declaredList sig ts = true ↔ ∀ t ∈ ts, Term.declared sig t = true
  | [] => by simp [Term.declaredList]
  | t :: ts => by simp [Term.declaredList, declaredList_iff sig ts]

/-- The value of a declared term, under a valuation that respects sorts, is a message over the
    signature (a declared term has no variable of sort *nat*, the built-in being absent: `hnat`). -/
theorem declared_inst_built [PubConst PN] (hnat : sig.nat = false) {θ : GSubst FN PN}
    (hθ : θ.RespectsSorts sig) : ∀ t : TheoryTerm, Term.declared sig t = true →
      (t.inst θ).Built sig := by
  intro t
  induction t using Term.ind' with
  | hvar x =>
    intro hd
    simp only [Term.declared, hnat, Bool.or_false, bne_iff_ne, ne_eq] at hd
    rw [Term.inst_var]
    exact (hθ x).built (fun e => absurd e hd)
  | hconst c => intro _; rw [Term.inst_pub]; exact .pub _
  | happ f args ih =>
    intro hd
    simp only [Term.declared, hnat, Bool.false_and, Bool.or_false, Bool.and_eq_true,
      declaredList_iff] at hd
    rw [Term.inst_app]
    refine .app f _ (by simpa using hd.1) ?_
    intro a ha
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 ha
    exact ih t ht (hd.2 t ht)

variable [DecidableEq FN] [DecidableEq PN]

/-- **Normalising a message over the signature gives a message over the signature.** -/
theorem SigCert.nf_built (h : SigCert sig) :
    ∀ m : Msg FN PN, m.Built sig → (nf sig.rules m).Built sig := by
  intro m
  induction m using Semantics.Msg.ind with
  | hpub s => intro hb; simpa [nf] using hb
  | hfresh n => intro hb; simpa [nf] using hb
  | happ f args ih =>
    intro hb
    cases hb with
    | nat _ hn _ => rw [h.nat] at hn; cases hn
    | app _ _ hsym hargs =>
      rw [nf_app]
      have hargs' : ∀ a ∈ args.map (nf sig.rules), Msg.Built sig a := by
        intro a ha
        obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha
        exact ih b hb (hargs b hb)
      unfold rootNf
      split
      · next t ht =>
        obtain ⟨r, hr, hrw⟩ := List.exists_of_findSome?_eq_some ht
        obtain ⟨g, ps, s, hlr, hs, rfl, hi⟩ := Equation.grewrite?_some hrw
        rcases (Equation.subtermConvergent_spec (h.sc r hr)).2 with ⟨n, hn, hv⟩ | ⟨hv, _⟩ |
            ⟨g', ps', hlr', p, hp, hocc⟩
        · rw [hn]
          simp only [EquationTerm.inst_var]
          rw [hlr] at hv
          simp only [Semantics.Term.vars_app, List.mem_flatMap] at hv
          obtain ⟨p, hp, hnp⟩ := hv
          have hsub := EquationTerm.sub_inst s.fn p n hnp
          rw [hlr, EquationTerm.inst_app] at hi
          simp only [Semantics.Term.app.injEq] at hi
          have hmem : EquationTerm.inst s.fn p ∈ args.map (nf sig.rules) := by
            rw [← hi.2]; exact List.mem_map_of_mem hp
          exact Msg.Built.sub hsub (hargs' _ hmem)
        · exact declaredB_inst_built s.fn r.rhs (h.rhs r hr) (by simp [hv])
        · rw [hlr] at hlr'
          simp only [Semantics.Term.app.injEq] at hlr'
          obtain ⟨rfl, rfl⟩ := hlr'
          rw [hlr, EquationTerm.inst_app] at hi
          simp only [Semantics.Term.app.injEq] at hi
          have hmem : EquationTerm.inst s.fn p ∈ args.map (nf sig.rules) := by
            rw [← hi.2]; exact List.mem_map_of_mem hp
          exact Msg.Built.sub (EquationTerm.sub_inst_of_occursIn s.fn r.rhs p hocc) (hargs' _ hmem)
      · exact .app f _ (by simpa using hsym) hargs'

omit [DecidableEq FN] [DecidableEq PN] in
/-- **Numbers are irreducible**: no equation rewrites `%1` or `%+`. -/
theorem SigCert.isNat_irreducible (h : SigCert sig) {m : Msg FN PN} (hm : m.IsNat) :
    Irreducible sig.rules m := by
  classical
  have hl : ∀ r ∈ sig.rules, ∃ g ps, r.lhs = .app g ps :=
    fun r hr => (Equation.subtermConvergent_spec (h.sc r hr)).1
  have hroot : ∀ (f : FunctionSymbolName) (args : List (Msg FN PN)),
      (f = BuiltinConstant.natOne ∨ f = BuiltinConstant.natPlus) →
      ∀ r ∈ sig.rules, r.grewrite? f args = none := by
    intro f args hf r hr
    obtain ⟨g, ps, hg⟩ := hl r hr
    have := h.numHead r hr g ps hg
    unfold Equation.grewrite?
    rw [hg]
    have hne : g ≠ f := by rcases hf with rfl | rfl; exact this.1; exact this.2
    simp [hne]
  induction hm with
  | one => exact irreducible_app hl (hroot _ _ (.inl rfl)) (by simp)
  | plus _ _ iha ihb =>
    refine irreducible_app hl (hroot _ _ (.inr rfl)) ?_
    intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl <;> assumption

end Built

end Tamarin.Cert
