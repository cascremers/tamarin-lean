/-
  The properties that the simulations need of messages (`SigOK`, `Values.lean`), for the
  signatures of the fragment: with any of the algorithmic built-ins `multiset`, `xor`,
  `diffie-hellman` and `bilinear-pairing`, with user-defined AC symbols, or with none of them.

  A signature of the fragment (`SigFragment`) has subterm-convergent and confluent equations
  whose right-hand sides use declared function symbols, and destructors, the built-ins and the
  user-defined AC symbols are as the fragment allows them (`destrInFragment`,
  `multisetInFragment`, `xorInFragment`, `dhInFragment`, `acInFragment`). We prove `SigOK` for
  such a signature (`SigFragment.ok`), once for all cases, from the normaliser theorem for all
  built-ins (`Equations/NormaliseAll.lean`). The symbols whose applications the model keeps
  flat are `+` with the built-in `multiset`, `XOR` with the built-in `xor`, the user-defined AC
  symbols, and the product `*` with `diffie-hellman` (`Signature.flat`); without them there are
  none, and the theorem is the one for subterm-convergent equations. The fragment's conditions
  give these symbols names of their own and keep them out of the theory's other equations
  (`SigFragment.norm`).

  The normaliser theorem gives every message a canonical normal form with the same value
  (`exists_canon_val_all`): a message that no equation rewrites and whose sums and products
  are sorted chains. Values respect the equations, and a message whose sums and products have
  two arguments equals its canonical form modulo the equations. A canonical form is
  determined by its value (`Canonical.embedS_inj`). For a renaming `ν` of the fresh values we
  use these theorems with the fresh value `n` embedded as the value of `ν n` (`vl_eq_val`). The
  theorem is stated for the equations as it needs them (`Signature.allEquations`). The
  equations of the signature differ in two points. They have the equations that the theory
  states, without the derived rules that the model normalises with; the derived rules follow
  from them, which the fragment checks (`Signature.derivedFollow`, `Signature.eqE_rule`,
  `Equations/DerivedRules.lean`). They have one more equation for a user-defined AC symbol `f`
  with a neutral element, `f(f(x, y), x) = y`, which follows from the others. So both lists
  define the same equational theory (`eqE_all`).

  What the file adds is that the canonical form of a message built from the signature is
  built from the signature (`SigFragment.canonical_built`). The simulations need this because
  the book's quantifiers and ground instances range over such messages: where a value is
  taken apart, the parts must be values of such messages again. With Diffie-Hellman the
  canonical form of `f(t1, …, tn)` is not made of parts of the canonical forms of
  `t1, …, tn` only: the product of `inv(a)` and `inv(b)` is `inv(a * b)`. We therefore show the
  property for values first (`builtVal_val`): the value of a message built from the signature
  is built from it (`BuiltVal`, `BuiltValues.lean`), because the normal forms of sums, of
  Diffie-Hellman and of bilinear pairing keep the property, and so do the normal forms for the
  theory's equations, since their right-hand sides use declared symbols (`nf_built`). A
  canonical message with such a value is built from the signature (`built_of_builtVal`).

  The properties of `SigOK` follow. Values respect and decide `E` by the normaliser theorem.
  An application of an irreducible symbol that the model does not normalise is the value of a
  canonical form `f(m1, …, mn)`, and the `mi` are built from the signature
  (`SigFragment.inv_app`). For a destructor, the model's match of an equation against values
  is a match against canonical forms (`SigFragment.destr_match`, `SigFragment.destr_reduces`).
  For a sum symbol without a unit, `+` or a user-defined AC symbol without a neutral element,
  the elements of a sum value are the values of the elements of the canonical form
  (`SigFragment.sum_elem`, `SigFragment.sum_knows`, `SigFragment.sum_parts`); this gives `SumOK`
  for the sum symbols that formulas may use, and `ElemOK` for those whose sums the adversary
  can take apart. The other symbols that the model normalises need no property of their own.
  `XOR`, a user-defined AC symbol with a neutral element, `^`, `*`, `inv`, `pmult` and `em` are
  reducible, so they do not occur in formulas, and the adversary applies them as any other
  function symbol. The constants `1` and `DH_neutral` have no arguments.
-/
import TamarinDyLean.Correspondence.Destructors
import TamarinDyLean.Correspondence.BuiltValues
import TamarinDyLean.Correspondence.Subterm

set_option linter.unusedSectionVars false

namespace TamarinDyLean
open Tamarin Tamarin.Semantics

open DY

section Rename

variable {FN PN FN' PN' : Type} [DecidableEq FN] [DecidableEq PN] [DecidableEq FN'] [DecidableEq PN']
variable [Bytes.Def] [Bytes.Has AppF]

/-- The value of a renamed message is the value with renamed atoms. -/
theorem val_mapAtoms (sig : Signature) (f : FN → FN') (g : PN → PN') (fv' : FN' → Bytes)
    (pv' : PN' → Bytes) : ∀ m : Msg FN PN,
    (m.mapAtoms f g).val sig fv' pv' = m.val sig (fun n => fv' (f n)) (fun p => pv' (g p)) := by
  intro m
  induction m using Msg.ind with
  | hpub p => simp [Term.mapAtoms, Term.val]
  | hfresh n => simp [Term.mapAtoms, Term.val]
  | happ h args ih =>
    simp only [Term.mapAtoms, Term.val, List.map_map]
    congr 1
    exact List.map_congr_left (fun a ha => ih a ha)

/-- An embedding of the atoms stays one after an injective renaming of the fresh values. -/
theorem _root_.Tamarin.AtomEmbedding.comp {fv : FN → Bytes} {pv : PN → Bytes} (hd : AtomEmbedding fv pv)
    {ν : FN' → FN} (hν : Inj ν) : AtomEmbedding (fun n => fv (ν n)) pv where
  fv_app n := hd.fv_app (ν n)
  pv_app := hd.pv_app
  fv_inj a b h := hν a b (hd.fv_inj _ _ h)
  pv_inj := hd.pv_inj
  fv_pv a b := hd.fv_pv (ν a) b

end Rename

/-- A signature of the fragment (`sigInFragment`, `Correspondence/Fragment.lean`), with confluence and
    the disjointness of DyLean's parts. -/
structure SigFragment [Bytes.Def] [Bytes.Has AppF] [Bytes.Has Literal.BytesPart.Functor]
    [Bytes.Has Random.BytesPart.Functor] (sig : Signature) : Prop where
  bytes : BytesDisjoint
  /-- The theory has no natural numbers. -/
  nat : sig.nat = false
  /-- Root rewriting with the equations gives normal forms: they are subterm-convergent, or
      pass the check for other equations (`rulesStable`, `Equations/ConvergentCheck.lean`). -/
  stable : RootStable sig.rules
  conf : Confluent FV PV sig.rules
  /-- The derived rules follow from the equations that the theory states
      (`Signature.derivedFollow`, `Equations/DerivedRules.lean`). -/
  derived : sig.derivedFollow = true
  /-- The right-hand sides of the equations use declared function symbols (`rhsDeclared`). -/
  decl : rhsDeclared sig = true
  /-- Destructors as the fragment allows them (`destrInFragment`). -/
  destr : destrInFragment sig = true
  /-- The built-in `multiset` as the fragment allows it (`multisetInFragment`). -/
  ms : multisetInFragment sig = true
  /-- The built-in `xor` as the fragment allows it (`xorInFragment`). -/
  xor : xorInFragment sig = true
  /-- The built-ins `diffie-hellman` and `bilinear-pairing` as the fragment allows them
      (`dhInFragment`). -/
  dh : dhInFragment sig = true
  /-- The user-defined AC symbols as the fragment allows them (`acInFragment`). -/
  acs : acInFragment sig = true

/-! ## The fragment's conditions on the built-ins -/

section Conditions

theorem EquationTerm.avoidsListB_spec {f : String} : ∀ {ps : List EquationTerm}, EquationTerm.avoidsListB f ps = true →
    ∀ p ∈ ps, EquationTerm.avoidsB f p = true
  | [], _ => by simp
  | q :: qs, h => by
    simp only [EquationTerm.avoidsListB, Bool.and_eq_true] at h
    intro p hp
    rcases List.mem_cons.1 hp with rfl | hp
    · exact h.1
    · exact EquationTerm.avoidsListB_spec h.2 p hp

theorem EquationTerm.avoidsList_of_all {N : List String} : ∀ {ps : List EquationTerm}, (∀ p ∈ ps, p.avoids N = true) →
    EquationTerm.avoidsList N ps = true
  | [], _ => rfl
  | q :: qs, h => by
    simp only [EquationTerm.avoidsList, Bool.and_eq_true]
    exact ⟨h q (by simp), EquationTerm.avoidsList_of_all (fun p hp => h p (by simp [hp]))⟩

/-- A side of an equation that mentions none of the symbols of `N`, one by one, avoids `N`. -/
theorem EquationTerm.avoids_of_avoidsB {N : List String} :
    ∀ p : EquationTerm, (∀ f ∈ N, EquationTerm.avoidsB f p = true) → p.avoids N = true := by
  intro p
  induction p using EquationTerm.ind with
  | hvar n => intro _; rfl
  | happ g ps ih =>
    intro h
    simp only [EquationTerm.avoids, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem,
      decide_eq_false_iff_not]
    refine ⟨fun hg => ?_, EquationTerm.avoidsList_of_all fun p hp => ih p hp fun f hf => ?_⟩
    · have := h g hg
      simp [EquationTerm.avoidsB] at this
    · have := h f hf
      simp only [EquationTerm.avoidsB, Bool.and_eq_true] at this
      exact EquationTerm.avoidsListB_spec this.2 p hp

variable {sig : Signature}

/-- A symbol that is declared with `k` arguments only. -/
theorem arity_of_decl {f : String} {k : Nat}
    (h : sig.funs.all (fun s => s.name != f || s.arity == k) = true) (n : Nat)
    (hn : sig.hasSym f n = true) : n = k := by
  simp only [Signature.hasSym, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hn
  obtain ⟨s, hs, hname, harity⟩ := hn
  have := List.all_eq_true.1 h s hs
  simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at this
  rcases this with h1 | h1
  · exact absurd hname h1
  · omega

/-- What `multisetInFragment` says with the built-in `multiset`. -/
theorem union_of_fragment (h : multisetInFragment sig = true) (hms : sig.multiset = true) :
    sig.isPublic "union" 2 = true ∧ (∀ n, sig.hasSym "union" n = true → n = 2) ∧
      sig.destructors.contains "union" = false ∧
      ∀ e ∈ sig.rules, EquationTerm.avoidsB "union" e.lhs = true ∧ EquationTerm.avoidsB "union" e.rhs = true := by
  simp only [multisetInFragment, hms, Bool.not_true, Bool.false_or, Bool.and_eq_true,
    Bool.not_eq_true'] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  refine ⟨h1, arity_of_decl h2, h3, fun e he => ?_⟩
  simpa using List.all_eq_true.1 h4 e he

/-- What `xorInFragment` says with the built-in `xor`. -/
theorem xor_of_fragment (h : xorInFragment sig = true) (hx : sig.xor = true) :
    sig.hasSym "zero" 0 = true ∧ (∀ n, sig.hasSym "xor" n = true → n = 2) ∧
      ∀ e ∈ sig.rules, EquationTerm.avoidsB "xor" e.lhs = true ∧ EquationTerm.avoidsB "xor" e.rhs = true ∧
        ∀ g ps, e.lhs = .app g ps → g ≠ "zero" := by
  simp only [xorInFragment, hx, Bool.not_true, Bool.false_or, Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨h1, arity_of_decl h2, fun e he => ?_⟩
  have := List.all_eq_true.1 h3 e he
  simp only [Bool.and_eq_true] at this
  refine ⟨this.1.1, this.1.2, fun g ps hl => ?_⟩
  have h4 := this.2
  rw [hl] at h4
  simpa using h4

/-- What `acInFragment` says of a user-defined AC symbol `s`. -/
structure ACOK (sig : Signature) (s : ACSym) : Prop where
  decl : sig.hasSym s.name 2 = true
  arity : ∀ n, sig.hasSym s.name n = true → n = 2
  bot : s.name ≠ "⊥"
  union : sig.multiset = true → s.name ≠ "union"
  xor : sig.xor = true → s.name ≠ "xor" ∧ s.name ≠ "zero"
  inj : ∀ s' ∈ sig.ac, s'.name = s.name → s' = s
  free : ∀ e ∈ sig.rules, EquationTerm.avoidsB s.name e.lhs = true ∧ EquationTerm.avoidsB s.name e.rhs = true
  unit : ∀ e, s.unit = some e → sig.hasSym e 0 = true ∧ (sig.multiset = true → e ≠ "union") ∧
    (sig.xor = true → e ≠ "xor") ∧ (∀ s' ∈ sig.ac, s'.name ≠ e) ∧ s.elem = none ∧
    ∀ r ∈ sig.rules, ∀ g ps, r.lhs = .app g ps → g ≠ e
  elem : s.elem.isSome = true → sig.isPublic s.name 2 = true ∧ sig.destructors.contains s.name = false

theorem ac_of_fragment (h : acInFragment sig = true) {s : ACSym} (hs : s ∈ sig.ac) : ACOK sig s := by
  have h0 := List.all_eq_true.1 h s hs
  simp only [Bool.and_eq_true] at h0
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩ := h0
  refine ⟨h1, arity_of_decl h2, by simpa using h3, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hms hn; simp [hms, hn] at h4
  · intro hx
    refine ⟨fun hn => ?_, fun hn => ?_⟩ <;> simp [hx, hn] at h5
  · intro s' hs' hn
    have := List.all_eq_true.1 h6 s' hs'
    simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at this
    rcases this with h | h
    · exact absurd hn h
    · exact h
  · intro e he
    have := List.all_eq_true.1 h7 e he
    simpa using this
  · intro e he
    rw [he] at h8
    simp only [Bool.and_eq_true] at h8
    obtain ⟨⟨⟨⟨⟨u1, u2⟩, u3⟩, u4⟩, u5⟩, u6⟩ := h8
    refine ⟨u1, fun hms hn => by simp [hms, hn] at u2, fun hx hn => by simp [hx, hn] at u3, ?_,
      Option.isNone_iff_eq_none.1 u5, ?_⟩
    · intro s' hs' hn
      have := List.all_eq_true.1 u4 s' hs'
      simp [hn] at this
    · intro r hr g ps hl hn
      have := List.all_eq_true.1 u6 r hr
      rw [hl] at this
      simp [hn] at this
  · intro hel
    simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at h9
    rcases h9 with h | h
    · cases hse : s.elem <;> simp [hse] at h hel
    · exact h


/-- What `dhInFragment` says with the built-in `diffie-hellman`. -/
theorem dh_of_fragment (h : dhInFragment sig = true) (hdh : sig.dh = true) :
    (∀ d ∈ dhSymbols sig, sig.isPublic d.1 d.2 = true ∧ (∀ n, sig.hasSym d.1 n = true → n = d.2) ∧
        ∀ s ∈ sig.ac, s.name ≠ d.1 ∧ s.unit ≠ some d.1) ∧
      ∀ e ∈ sig.rules, ∀ d ∈ dhSymbols sig,
        EquationTerm.avoidsB d.1 e.lhs = true ∧ EquationTerm.avoidsB d.1 e.rhs = true := by
  simp only [dhInFragment, hdh, Bool.not_true, Bool.false_or, Bool.and_eq_true] at h
  obtain ⟨hsyms, hrules⟩ := h
  refine ⟨fun d hd => ?_, fun e he d hd => ?_⟩
  · have := List.all_eq_true.1 hsyms d hd
    simp only [Bool.and_eq_true] at this
    refine ⟨this.1.1.1, arity_of_decl this.1.2, fun s hs => ?_⟩
    have := List.all_eq_true.1 this.2 s hs
    simpa using this
  · simpa using List.all_eq_true.1 (List.all_eq_true.1 hrules e he) d hd

/-- The names of the symbols of `diffie-hellman` and `bilinear-pairing`. -/
theorem dhSymbols_name {d : String × Nat} (hd : d ∈ dhSymbols sig) :
    d.1 ∈ ["exp", "mult", "inv", "one", "DH_neutral", "pmult", "em"] := by
  unfold dhSymbols at hd
  rcases List.mem_append.1 hd with h | h
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl <;> simp
  · split at h
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl <;> simp
    · simp at h

/-- A symbol of Diffie-Hellman is one of `dhSymbols`, and so is a symbol of bilinear pairing
    with that built-in. -/
theorem mem_dhSymbols_of_dh {f : String} (h : f ∈ Signature.dhSyms) : ∃ n, (f, n) ∈ dhSymbols sig := by
  simp only [Signature.dhSyms, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact ⟨2, by simp [dhSymbols]⟩
  · exact ⟨2, by simp [dhSymbols]⟩
  · exact ⟨1, by simp [dhSymbols]⟩
  · exact ⟨0, by simp [dhSymbols]⟩
  · exact ⟨0, by simp [dhSymbols]⟩

theorem mem_dhSymbols_of_bp (hbp : sig.bp = true) {f : String} (h : f ∈ Signature.bpSyms) :
    (f, 2) ∈ dhSymbols sig := by
  simp only [Signature.bpSyms, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl <;> simp [dhSymbols, hbp]

/-- A symbol of an enabled built-in `diffie-hellman` or `bilinear-pairing` is one of
    `dhSymbols`. -/
theorem mem_dhSymbols_of_builtin {f : String} (h : f ∈ sig.builtinSyms) :
    sig.dh = true ∧ ∃ n, (f, n) ∈ dhSymbols sig := by
  rcases Signature.mem_builtinSyms.1 h with ⟨hdh, hfd⟩ | ⟨hdh, hbp, hfb⟩
  · exact ⟨hdh, mem_dhSymbols_of_dh hfd⟩
  · exact ⟨hdh, 2, mem_dhSymbols_of_bp hbp hfb⟩

end Conditions

/-! ## A signature of the fragment -/

section Sig

variable [Bytes.Def] [Bytes.Has AppF]
variable [Bytes.Has Literal.BytesPart.Functor] [Bytes.Has Random.BytesPart.Functor]
variable {sig : Signature}

/-- A sum symbol of a signature is `+` with the built-in `multiset`, `XOR` with the built-in
    `xor`, or a user-defined AC symbol. -/
theorem mem_sums_ac {s : ACSym} (h : s ∈ sig.sums ++ sig.ac) :
    (s = unionSym ∧ sig.multiset = true) ∨ (s = xorSym ∧ sig.xor = true) ∨ s ∈ sig.ac := by
  rcases List.mem_append.1 h with h | h
  · rcases Signature.mem_sums h with h | h
    · exact .inl h
    · exact .inr (.inl h)
  · exact .inr (.inr h)

theorem unionSym_mem (hms : sig.multiset = true) : unionSym ∈ sig.sums ++ sig.ac :=
  List.mem_append_left _ (by simp [Signature.sums, hms])

theorem xorSym_mem (hx : sig.xor = true) : xorSym ∈ sig.sums ++ sig.ac :=
  List.mem_append_left _ (by simp [Signature.sums, hx])

/-- The sum symbols of a signature of the fragment have names of their own. -/
theorem SigFragment.sumSyms (hs : SigFragment sig) : SumSyms (sig.sums ++ sig.ac) where
  name_inj := by
    intro s hs1 s' hs2 h
    rcases mem_sums_ac hs1 with ⟨rfl, hms⟩ | ⟨rfl, hx⟩ | hac <;>
      rcases mem_sums_ac hs2 with ⟨rfl, hms'⟩ | ⟨rfl, hx'⟩ | hac'
    · rfl
    · simp [unionSym, xorSym] at h
    · exact absurd h.symm ((ac_of_fragment hs.acs hac').union hms)
    · simp [unionSym, xorSym] at h
    · rfl
    · exact absurd h.symm ((ac_of_fragment hs.acs hac').xor hx).1
    · exact absurd h ((ac_of_fragment hs.acs hac).union hms')
    · exact absurd h ((ac_of_fragment hs.acs hac).xor hx').1
    · exact (ac_of_fragment hs.acs hac').inj s hac h
  unit_ne := by
    intro s hs1 s' hs2 h
    rcases mem_sums_ac hs1 with ⟨rfl, hms⟩ | ⟨rfl, hx⟩ | hac
    · simp [unionSym] at h
    · simp only [xorSym, Option.some.injEq] at h
      rcases mem_sums_ac hs2 with ⟨rfl, -⟩ | ⟨rfl, -⟩ | hac'
      · simp [unionSym] at h
      · simp [xorSym] at h
      · exact ((ac_of_fragment hs.acs hac').xor hx).2 h.symm
    · have U := (ac_of_fragment hs.acs hac).unit _ h
      rcases mem_sums_ac hs2 with ⟨rfl, hms'⟩ | ⟨rfl, hx'⟩ | hac'
      · exact U.2.1 hms' rfl
      · exact U.2.2.1 hx' rfl
      · exact U.2.2.2.1 s' hac' rfl
  bot_ne := by
    intro s hs1
    rcases mem_sums_ac hs1 with ⟨rfl, -⟩ | ⟨rfl, -⟩ | hac
    · simp [unionSym]
    · simp [xorSym]
    · exact (ac_of_fragment hs.acs hac).bot

theorem SigFragment.hdecl (hs : SigFragment sig) : ∀ r ∈ sig.rules, EquationTerm.declaredB sig r.rhs = true := by
  have := hs.decl; simpa [rhsDeclared] using this

/-- With the built-in `diffie-hellman`, no sum symbol and no unit of one has the name of a
    symbol of the built-in. -/
theorem SigFragment.sum_ne_dh (hs : SigFragment sig) (hdh : sig.dh = true) {s : ACSym}
    (h : s ∈ sig.sums ++ sig.ac) {d : String × Nat} (hd : d ∈ dhSymbols sig) :
    s.name ≠ d.1 ∧ s.unit ≠ some d.1 := by
  have hn := dhSymbols_name hd
  rcases mem_sums_ac h with ⟨rfl, -⟩ | ⟨rfl, -⟩ | hac
  · refine ⟨fun e => ?_, by simp [unionSym]⟩
    rw [← e] at hn
    simp [unionSym] at hn
  · refine ⟨fun e => ?_, fun e => ?_⟩
    · rw [← e] at hn
      simp [xorSym] at hn
    · simp only [xorSym, Option.some.injEq] at e
      rw [← e] at hn
      simp at hn
  · exact ((dh_of_fragment hs.dh hdh).1 d hd).2.2 s hac

/-- The symbols whose applications the model keeps flat have names of their own. -/
theorem SigFragment.syms (hs : SigFragment sig) : SumSyms sig.flat where
  name_inj := by
    intro s h1 s' h2 e
    rcases Signature.mem_flat.1 h1 with h1 | ⟨hdh, rfl⟩ <;>
      rcases Signature.mem_flat.1 h2 with h2 | ⟨hdh', rfl⟩
    · exact hs.sumSyms.name_inj s h1 s' h2 e
    · exact absurd e (hs.sum_ne_dh hdh' h1 (d := ("mult", 2)) (by simp [dhSymbols])).1
    · exact absurd e.symm (hs.sum_ne_dh hdh h2 (d := ("mult", 2)) (by simp [dhSymbols])).1
    · rfl
  unit_ne := by
    intro s h1 s' h2 e
    rcases Signature.mem_flat.1 h1 with h1 | ⟨-, rfl⟩
    · rcases Signature.mem_flat.1 h2 with h2 | ⟨hdh', rfl⟩
      · exact hs.sumSyms.unit_ne s h1 s' h2 e
      · exact (hs.sum_ne_dh hdh' h1 (d := ("mult", 2)) (by simp [dhSymbols])).2 e
    · simp [multSym] at e
  bot_ne := by
    intro s h1
    rcases Signature.mem_flat.1 h1 with h1 | ⟨-, rfl⟩
    · exact hs.sumSyms.bot_ne s h1
    · simp [multSym]

/-- **A signature of the fragment is one of the normaliser theorem.** The symbols that the
    model normalises are apart, no equation of the theory mentions one of them, and no
    equation rewrites the unit of a sum symbol. -/
theorem SigFragment.norm (hs : SigFragment sig) : NormSig sig where
  syms := hs.syms
  apart := by
    intro s hmem
    refine ⟨fun h => ?_, fun e he h => ?_⟩
    · obtain ⟨hdh, n, hn⟩ := mem_dhSymbols_of_builtin h
      exact (hs.sum_ne_dh hdh hmem hn).1 rfl
    · obtain ⟨hdh, n, hn⟩ := mem_dhSymbols_of_builtin h
      exact (hs.sum_ne_dh hdh hmem hn).2 he
  stable := hs.stable
  free := by
    intro r hr
    have key : ∀ f ∈ sig.normSyms, EquationTerm.avoidsB f r.lhs = true ∧ EquationTerm.avoidsB f r.rhs = true := by
      intro f hf
      rcases List.mem_append.1 hf with hf | hf
      · obtain ⟨s, hs', rfl⟩ := List.mem_map.1 hf
        rcases mem_sums_ac hs' with ⟨rfl, hms⟩ | ⟨rfl, hx⟩ | hac
        · exact (union_of_fragment hs.ms hms).2.2.2 r hr
        · exact ⟨((xor_of_fragment hs.xor hx).2.2 r hr).1, ((xor_of_fragment hs.xor hx).2.2 r hr).2.1⟩
        · exact (ac_of_fragment hs.acs hac).free r hr
      · obtain ⟨hdh, n, hn⟩ := mem_dhSymbols_of_builtin hf
        exact (dh_of_fragment hs.dh hdh).2 r hr _ hn
    exact ⟨EquationTerm.avoids_of_avoidsB _ fun f hf => (key f hf).1, EquationTerm.avoids_of_avoidsB _ fun f hf => (key f hf).2⟩
  unit := by
    intro r hr g ps hl hg
    obtain ⟨s, hs', hu⟩ := List.mem_filterMap.1 hg
    rcases mem_sums_ac hs' with ⟨rfl, -⟩ | ⟨rfl, hx⟩ | hac
    · simp [unionSym] at hu
    · simp only [xorSym, Option.some.injEq] at hu
      exact ((xor_of_fragment hs.xor hx).2.2 r hr).2.2 g ps hl hu.symm
    · exact ((ac_of_fragment hs.acs hac).unit g hu).2.2.2.2.2 r hr g ps hl rfl

/-- The sum symbols are declared with two arguments only. -/
theorem SigFragment.sum_arity (hs : SigFragment sig) {s : ACSym} (hs' : s ∈ sig.sums ++ sig.ac) (n : Nat)
    (h : sig.hasSym s.name n = true) : n = 2 := by
  rcases mem_sums_ac hs' with ⟨rfl, hms⟩ | ⟨rfl, hx⟩ | hac
  · exact (union_of_fragment hs.ms hms).2.1 n h
  · exact (xor_of_fragment hs.xor hx).2.1 n h
  · exact (ac_of_fragment hs.acs hac).arity n h

/-- The sums and the product are declared with two arguments only. -/
theorem SigFragment.flat_arity (hs : SigFragment sig) :
    ∀ s ∈ sig.flat, ∀ n, sig.hasSym s.name n = true → n = 2 := by
  intro s hs' n hn
  rcases Signature.mem_flat.1 hs' with hmem | ⟨hdh, rfl⟩
  · exact hs.sum_arity hmem n hn
  · exact ((dh_of_fragment hs.dh hdh).1 ("mult", 2) (by simp [dhSymbols])).2.1 n hn

/-- The unit of a sum symbol is a declared constant. -/
theorem SigFragment.flat_unit (hs : SigFragment sig) :
    ∀ s ∈ sig.flat, ∀ e, s.unit = some e → sig.hasSym e 0 = true := by
  intro s hs' e he
  rcases Signature.mem_flat.1 hs' with hmem | ⟨-, rfl⟩
  · rcases mem_sums_ac hmem with ⟨rfl, -⟩ | ⟨rfl, hx⟩ | hac
    · simp [unionSym] at he
    · simp only [xorSym, Option.some.injEq] at he
      rw [← he]; exact (xor_of_fragment hs.xor hx).1
    · exact ((ac_of_fragment hs.acs hac).unit e he).1
  · simp [multSym] at he

/-- A sum symbol without a unit is declared with two arguments. -/
theorem SigFragment.sum_decl (hs : SigFragment sig) {s : ACSym} (hs' : s ∈ sig.sums ++ sig.ac)
    (hu : s.unit = none) : sig.hasSym s.name 2 = true := by
  rcases mem_sums_ac hs' with ⟨rfl, hms⟩ | ⟨rfl, -⟩ | hac
  · exact hasSym_of_isPublic (union_of_fragment hs.ms hms).1
  · simp [xorSym] at hu
  · exact (ac_of_fragment hs.acs hac).decl

/-- With `diffie-hellman`, its symbols are declared as the built-in declares them. -/
theorem SigFragment.dhDecl (hs : SigFragment sig) (hdh : sig.dh = true) : DHDecl sig sig.flat := by
  have hsym := fun d hd => ((dh_of_fragment hs.dh hdh).1 d hd).1
  exact ⟨Signature.mem_flat.2 (.inr ⟨hdh, rfl⟩),
    hasSym_of_isPublic (hsym ("mult", 2) (by simp [dhSymbols])),
    hasSym_of_isPublic (hsym ("inv", 1) (by simp [dhSymbols])),
    hasSym_of_isPublic (hsym ("one", 0) (by simp [dhSymbols])),
    hasSym_of_isPublic (hsym ("exp", 2) (by simp [dhSymbols]))⟩

/-- With `bilinear-pairing`, its symbols are declared as the built-in declares them. -/
theorem SigFragment.bpDecl (hs : SigFragment sig) (hdh : sig.dh = true) (hbp : sig.bp = true) :
    BPDecl sig := by
  have hsym := fun d hd => ((dh_of_fragment hs.dh hdh).1 d hd).1
  exact ⟨hasSym_of_isPublic (hsym ("pmult", 2) (by simp [dhSymbols, hbp])),
    hasSym_of_isPublic (hsym ("em", 2) (by simp [dhSymbols, hbp]))⟩

/-- In a message built from the signature, every sum and every product has two arguments. -/
theorem SigFragment.sumBinary (hs : SigFragment sig) {t : M} (h : t.Built sig) : t.SumBinary sig.flat := by
  induction h with
  | nat t h _ => rw [hs.nat] at h; cases h
  | fresh n => exact .fresh n
  | pub p => exact .pub p
  | app f args hf _ ih =>
    exact .app f args (fun s hs' hn => hs.flat_arity s hs' _ (by rw [hn]; exact hf)) ih

/-- A symbol that the model does not normalise itself (`nfSym`) is none of `sig.normSyms`. -/
theorem not_normSym {f : String} (hnf : nfSym sig f = false) : f ∉ sig.normSyms := by
  intro hf
  rcases List.mem_append.1 hf with hf | hf
  · obtain ⟨s, hs', rfl⟩ := List.mem_map.1 hf
    rcases mem_sums_ac hs' with ⟨rfl, hms⟩ | ⟨rfl, hx⟩ | hac
    · simp [nfSym, hms, unionSym] at hnf
    · simp [nfSym, hx, xorSym] at hnf
    · have : sig.ac.any (fun s' => s'.name == s.name) = true := List.any_eq_true.2 ⟨s, hac, by simp⟩
      simp [nfSym, this] at hnf
  · rcases Signature.mem_builtinSyms.1 hf with ⟨hdh, hfd⟩ | ⟨hdh, hbp, hfb⟩
    · simp [nfSym, hdh, hfd] at hnf
    · simp only [Signature.bpSyms, List.mem_cons, List.not_mem_nil, or_false] at hfb
      rcases hfb with rfl | rfl <;> simp [nfSym, hdh, hbp] at hnf

end Sig

/-! ## Canonical forms of messages built from the signature -/

section Canonical

variable [Bytes.Def] [Bytes.Has AppF]
variable [Bytes.Has Literal.BytesPart.Functor] [Bytes.Has Random.BytesPart.Functor]
variable {sig : Signature} {fv' : FV → Bytes}

/-- **The value of a message built from the signature is built from it.** For a symbol that the
    model normalises itself, the normal form keeps the property. For another symbol, the value
    is that of the normal form of `f` applied to the canonical forms of the arguments, which is
    built from the signature because the right-hand sides of the equations are declared. -/
theorem builtVal_val (hs : SigFragment sig) (hd : AtomEmbedding fv' pv) {t : M} (ht : t.Built sig) :
    BuiltVal sig sig.flat (t.val sig fv' pv) := by
  classical
  have hns := hs.norm
  have hM := hns.normModel
  have hR := hns.normRules
  have hS := hns.syms
  induction ht with
  | nat t h _ => rw [hs.nat] at h; cases h
  | fresh n => simp only [Term.val]; exact .atom _ (hd.fv_app n)
  | pub p => simp only [Term.val]; exact .atom _ (hd.pv_app p)
  | app f args hf hargs ih =>
    have hbs : ∀ b ∈ args.map (fun a => a.val sig fv' pv), BuiltVal sig sig.flat b := by
      intro b hb
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hb
      exact ih a ha
    have hlen : sig.hasSym f (args.map (fun a => a.val sig fv' pv)).length = true := by simpa using hf
    simp only [Term.val]
    by_cases hN : f ∈ sig.normSyms
    · rcases List.mem_append.1 hN with hN' | hN'
      · -- a sum
        obtain ⟨s, hmem, rfl⟩ := List.mem_map.1 hN'
        have hsf := hns.sums_mem hmem
        rw [hns.app_sum hmem]
        exact builtVal_mkAC hsf (hs.flat_arity s hsf) (hs.flat_unit s hsf) hlen hbs
      · rcases Signature.mem_builtinSyms.1 hN' with ⟨hdh, hfd⟩ | ⟨hdh, hbp, hfb⟩
        · -- a symbol of Diffie-Hellman
          rw [app_dh_all hdh hfd]
          exact builtVal_dhApp (hs.dhDecl hdh) hlen hbs
        · -- a symbol of bilinear pairing
          rw [app_bp_all hdh hbp hfb]
          exact builtVal_bpApp (hs.dhDecl hdh) (hs.bpDecl hdh hbp) hlen hbs
    · -- a symbol that the theory's equations rewrite
      have hex := fun a : M => exists_canon_val_all hd hns a
      let g : M → M := fun a => Classical.choose (hex a)
      have hg : ∀ a, Canonical sig.flat fv' pv (g a) ∧ Irreducible sig.rules (g a) ∧
          a.val sig fv' pv = (g a).embedS sig.flat fv' pv := fun a =>
        ⟨(Classical.choose_spec (hex a)).1, (Classical.choose_spec (hex a)).2.1,
          (Classical.choose_spec (hex a)).2.2.1⟩
      have hcanon : ∀ c ∈ args.map g, Canonical sig.flat fv' pv c := by
        intro c hc; obtain ⟨a, -, rfl⟩ := List.mem_map.1 hc; exact (hg a).1
      have hirr : ∀ c ∈ args.map g, Irreducible sig.rules c := by
        intro c hc; obtain ⟨a, -, rfl⟩ := List.mem_map.1 hc; exact (hg a).2.1
      have hbuilt : ∀ c ∈ args.map g, c.Built sig := by
        intro c hc
        obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hc
        refine built_of_builtVal hd hS hs.flat_arity hs.flat_unit (hg a).1 ?_
        rw [← (hg a).2.2]
        exact ih a ha
      have hval : args.map (fun a => a.val sig fv' pv) =
          (args.map g).map (Term.embedS sig.flat fv' pv) := by
        rw [List.map_map]
        exact List.map_congr_left (fun a _ => (hg a).2.2)
      have hnf : nf sig.rules (.app f (args.map g)) = rootNf sig.rules f (args.map g) := by
        rw [nf_app]
        congr 1
        conv => rhs; rw [← List.map_id (args.map g)]
        exact List.map_congr_left (fun c hc => nf_self_of_irreducible (hirr c hc))
      rw [hval, app_embedS_norm hd hM hR hN hcanon, ← hnf]
      refine builtVal_embedS hs.nat hd hS hs.flat_arity ?_
        (nf_built hs.nat hR.stable hs.hdecl _ (.app f _ (by simpa using hf) hbuilt))
      rw [hnf]
      exact Flat.rootNf_pres (canonical_appClosed_norm hM) (Canonical.bot hS) hR.free hN hcanon

/-- **The canonical normal form of a message built from the signature is built from it.** -/
theorem SigFragment.canonical_built (hs : SigFragment sig) (hd : AtomEmbedding fv' pv) {t : M} (ht : t.Built sig)
    {m : M} (hm : Canonical sig.flat fv' pv m) (h : t.val sig fv' pv = m.embedS sig.flat fv' pv) :
    m.Built sig :=
  built_of_builtVal hd hs.norm.syms hs.flat_arity hs.flat_unit hm (h ▸ builtVal_val hs hd ht)

/-- **Canonical normal forms of messages built from the signature**: every such message `t`
    has a canonical irreducible message `c` with the same value, which is its own value, is
    built from the signature, and equals `t` modulo the equations. The value satisfies the
    invariant of values (`NF`), so the parts of `c` are their own values too. -/
theorem SigFragment.exists_canonical_built (hs : SigFragment sig) (hd : AtomEmbedding fv' pv) {t : M}
    (ht : t.Built sig) :
    ∃ c : M, Canonical sig.flat fv' pv c ∧ Irreducible sig.rules c ∧ NF sig (c.embedS sig.flat fv' pv) ∧
      t.val sig fv' pv = c.embedS sig.flat fv' pv ∧ c.val sig fv' pv = c.embedS sig.flat fv' pv ∧
      c.SumBinary sig.flat ∧ Tamarin.EqE sig.allEquations t c ∧ c.Built sig := by
  obtain ⟨c, hc, hirr, hI, hv, hb⟩ := hasCanonical_all (fv := fv') (pv := pv) hd hs.norm t
  obtain ⟨hcb, heq⟩ := hb (hs.sumBinary ht)
  exact ⟨c, hc, hirr, hI, hv, selfValued_all hd hs.norm c hc hirr hI, hcb, heq,
    hs.canonical_built hd ht hc hv⟩

/-- A value built from the signature that is the value of a message is the value of a message
    built from the signature: the canonical form. -/
theorem SigFragment.exists_built (hs : SigFragment sig) (hd : AtomEmbedding fv' pv) (u : M)
    (h : BuiltVal sig sig.flat (u.val sig fv' pv)) :
    ∃ c : M, c.val sig fv' pv = u.val sig fv' pv ∧ c.Built sig := by
  obtain ⟨c, hc, -, hv, hcv, -⟩ := exists_canon_val_all hd hs.norm u
  exact ⟨c, hcv.trans hv.symm,
    built_of_builtVal hd hs.norm.syms hs.flat_arity hs.flat_unit hc (hv ▸ h)⟩

end Canonical

/-! ## Values respect and decide `E`, and applications can be taken apart -/

section Fields

variable [Bytes.Def] [Bytes.Has AppF]
variable [Bytes.Has Literal.BytesPart.Functor] [Bytes.Has Random.BytesPart.Functor]
variable {sig : Signature} {ν : FV → FV}

/-- The value of a message under a renaming of the fresh values is its value for the renamed
    embedding of the fresh values. -/
theorem vl_eq_val (hnat : sig.nat = false) (ν : FV → FV) (m : M) :
    vl sig ν m = m.val sig (fun n => fv (ν n)) pv := by
  rw [vl, mval_of_not_nat hnat]
  simp only [ren, val_mapAtoms, id]


theorem SigFragment.respects (hs : SigFragment sig) (hν : Inj ν) {a b : M}
    (h : a.cls sig.equations = b.cls sig.equations) : vl sig ν a = vl sig ν b := by
  rw [vl_eq_val hs.nat, vl_eq_val hs.nat]
  have h1 := (eqE_all hs.nat hs.derived).1 ((eqE_iff sig.equations).1 (Quotient.exact h))
  exact val_respects_all (hs.bytes.embedding.comp hν) hs.norm hs.conf h1

theorem SigFragment.decides (hs : SigFragment sig) (hν : Inj ν) {a b : M} (ha : a.Built sig) (hb : b.Built sig)
    (h : vl sig ν a = vl sig ν b) : a.cls sig.equations = b.cls sig.equations := by
  rw [vl_eq_val hs.nat, vl_eq_val hs.nat] at h
  have h1 := eqE_of_val_eq_all (hs.bytes.embedding.comp hν) hs.norm (hs.sumBinary ha)
    (hs.sumBinary hb) h
  exact Quotient.sound ((eqE_iff _).2 ((eqE_all hs.nat hs.derived).2 h1))

/-- **Taking an application apart.** If an application of an irreducible symbol that `app`
    does not normalise itself is the value of a message built from the signature, its
    arguments are values of such messages: the value is built from the signature, so its
    arguments are, and they are the values of their canonical forms. -/
theorem SigFragment.inv_app (hs : SigFragment sig) (hν : Inj ν) {f : String} (hf : isReducible sig f = false)
    (hnf : nfSym sig f = false) (bs : List Bytes) {m : M} (hm : m.Built sig)
    (h : Tamarin.app sig f bs = vl sig ν m) :
    ∃ ms : List M, (∀ a ∈ ms, a.Built sig) ∧ bs = ms.map (vl sig ν) := by
  have hd := hs.bytes.embedding.comp hν
  have hns := hs.norm
  have hN := not_normSym hnf
  -- the application is a node
  have hnone : sig.rules.findSome? (fun r => r.rewrite? f bs) = none := by
    rw [List.findSome?_eq_none_iff]
    intro r hr
    unfold Equation.rewrite?
    cases hl : r.lhs using EquationTerm.cases with
    | var n => rfl
    | app g ps =>
      have : g ≠ f := by
        intro e
        simp only [isReducible, Bool.or_eq_false_iff, List.any_eq_false] at hf
        have := hf.1.1 r hr
        rw [hl] at this
        simp [e] at this
      simp [this]
  rw [hns.normModel.other f hN, hnone, vl_eq_val hs.nat] at h
  have hbv := builtVal_val hs hd hm
  rw [← h] at hbv
  obtain ⟨us, rfl, -, -⟩ := val_node_inv_all hd hns (hns.normModel.sumOf_eq_none hN) h.symm
  obtain ⟨ms, hms, hmsb⟩ := exists_mval_of_isNormal.exists_list
    (Term.val sig (fun n => fv (ν n)) pv) (Msg.Built sig) (us.map (Term.val sig (fun n => fv (ν n)) pv))
    (by
      intro x hx
      obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hx
      exact hs.exists_built hd u ((builtVal_node hbv).1 _ (List.mem_map_of_mem hu)))
  refine ⟨ms, hmsb, ?_⟩
  rw [← hms]
  exact List.map_congr_left fun a _ => (vl_eq_val hs.nat ν a).symm

/-- If a message evaluates to a DyLean random value, that value represents some fresh
    value after applying the renaming `ν`. -/
theorem SigFragment.fresh (hs : SigFragment sig) (hν : Inj ν) {m : M} (h : isFresh (vl sig ν m) = true) :
    ∃ n, vl sig ν m = fv (ν n) := by
  have hd := hs.bytes.embedding.comp hν
  have hS := hs.norm.syms
  obtain ⟨c, hc, -, hv, -⟩ := exists_canon_val_all hd hs.norm m
  rw [vl_eq_val hs.nat, hv] at h ⊢
  cases hc with
  | fresh n => exact ⟨n, by simp [Term.embedS]⟩
  | pub p => simp [Term.embedS, pv, isFresh, hs.bytes.rnd_lit] at h
  | app g args hg _ => rw [embedS_app hg] at h; simp [isFresh, hs.bytes.rnd_node] at h
  | sum s L hs' hl hne _ he _ =>
    rw [embedS_nest_node hd hS hs' he hl hne] at h; simp [isFresh, hs.bytes.rnd_node] at h

/-- A signature of the fragment without numbers on which `<<` is in the fragment is one of the
    theorem of `Subterm.lean`. -/
theorem SigFragment.subtermSig (hs : SigFragment sig) (hsub : subtermInFragment sig = true) :
    SubtermSig sig :=
  ⟨hs.norm, hs.derived, hsub, hs.nat, fun _ hs' => hs.flat_arity _ hs'⟩

/-- **The DSL's subterm relation is the book's**, for a signature on which `<<` is in the
    fragment (`subtermInFragment`): the theorem of `Subterm.lean`, with the canonical normal
    forms of the two messages. -/
theorem SigFragment.subterm (hs : SigFragment sig) (hsub : subtermInFragment sig = true) (hν : Inj ν)
    {a b : M} (ha : a.Built sig) (hb : b.Built sig) :
    subtermOf sig (vl sig ν a) (vl sig ν b) ↔ Subterm sig a b := by
  have hd := hs.bytes.embedding.comp hν
  have h := hs.subtermSig hsub
  obtain ⟨ca, hca, hia, hNFa, hva, -, -, hea, hba⟩ := hs.exists_canonical_built hd ha
  obtain ⟨cb, hcb, hib, hNFb, hvb, -, -, heb, hbb⟩ := hs.exists_canonical_built hd hb
  rw [vl_eq_val hs.nat, vl_eq_val hs.nat, hvb, h.subtermOf_iff hd hbb, ← hvb]
  exact strictSubtermAC_iff_sub hd h hs.conf hca hia hNFa hba hva hea hcb hib hNFb hbb hvb heb

/-- **A normal form of a public constant equals the constant** modulo associativity and
    commutativity: the constant is its own canonical normal form. -/
theorem SigFragment.normalForm_pub (hs : SigFragment sig) (hsub : subtermInFragment sig = true)
    {p : PV} {n : M} (h : IsNormalFormOf sig (.pub p) n) :
    Semantics.EqE sig.acEquations n (.pub p) := by
  exact eqAC_canonical_of_normalForm hs.bytes.embedding (hs.subtermSig hsub) hs.conf h (.pub p)
    (by simp [Term.val, Term.embedS])

end Fields

/-! ## Destructors -/

section Destr

variable [Bytes.Def] [Bytes.Has AppF]
variable [Bytes.Has Literal.BytesPart.Functor] [Bytes.Has Random.BytesPart.Functor]
variable {sig : Signature} {ν : FV → FV} {fv' : FV → Bytes}

/-- Canonical forms of a list of messages built from the signature. -/
theorem SigFragment.exists_canonical_list (hs : SigFragment sig) (hd : AtomEmbedding fv' pv) :
    ∀ us : List M, (∀ u ∈ us, u.Built sig) →
    ∃ cs : List M, us.map (Term.val sig fv' pv) = cs.map (Term.embedS sig.flat fv' pv) ∧
      (∀ c ∈ cs, Canonical sig.flat fv' pv c ∧ c.Built sig) ∧
      cs.map (Msg.cls sig.equations) = us.map (Msg.cls sig.equations)
  | [], _ => ⟨[], rfl, by simp, rfl⟩
  | u :: us, h => by
    obtain ⟨c, hc, -, -, hv, -, -, heq, hb⟩ := hs.exists_canonical_built hd (h u (by simp))
    obtain ⟨cs, h1, h2, h3⟩ := SigFragment.exists_canonical_list hs hd us (fun x hx => h x (by simp [hx]))
    refine ⟨c :: cs, by simp [hv, h1], ?_, ?_⟩
    · intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · exact ⟨hc, hb⟩
      · exact h2 x hx
    · simp only [List.map_cons, h3]
      congr 1
      exact Quotient.sound ((eqE_iff _).2 ((eqE_all hs.nat hs.derived).2 heq.symm))

/-- **A destructor that the DSL's attacker applies matches an equation modulo `E`** (D238).
    The DSL applies a destructor `f` to values where an equation `f(p1, …, pn) = r` rewrites
    at the root. The values are those of the canonical forms of the messages, so the
    canonical forms are instances of `p1, …, pn`, by a substitution of messages built from the
    signature. -/
theorem SigFragment.destr_match (hs : SigFragment sig) {f : String} {us : List M}
    (hdf : sig.destructors.contains f = true)
    (hus : ∀ u ∈ us, u.Built sig) (hred : sig.reduces f (us.map (mval sig)) = true) :
    ∃ e ∈ sig.stated, ∃ ps : List EquationTerm, e.lhs = .app f ps ∧ ∃ θ : Nat → M, (∀ n, (θ n).Built sig) ∧
      ps.map (fun p => (p.inst θ).cls sig.equations) = us.map (fun u => u.cls sig.equations) := by
  classical
  have hd := hs.bytes.embedding
  have hM := hs.norm.normModel
  have hR := hs.norm.normRules
  obtain ⟨cs, hvals, hcs, hcls⟩ := hs.exists_canonical_list hd us hus
  -- the equation that rewrites
  obtain ⟨b, hb⟩ : ∃ b, sig.rules.findSome? (fun r => r.rewrite? f (us.map (mval sig))) = some b := by
    unfold Signature.reduces at hred
    exact Option.isSome_iff_exists.1 hred
  obtain ⟨e, he, hrw⟩ := List.exists_of_findSome?_eq_some hb
  have hvals' : us.map (mval sig) = cs.map (Term.embedS sig.flat fv pv) := by
    rw [← hvals]; exact List.map_congr_left fun u _ => mval_of_not_nat hs.nat u
  rw [hvals', rewrite?_embedS hd hM.syms (hR.sumFree hM e he) f (fun c hc => (hcs c hc).1)] at hrw
  obtain ⟨t, ht, -⟩ := Option.map_eq_some_iff.1 hrw
  obtain ⟨g, ps, s, hl, -, -, hi⟩ := Equation.grewrite?_some ht
  rw [hl, EquationTerm.inst_app] at hi
  simp only [Term.app.injEq] at hi
  obtain ⟨hgf, hps⟩ := hi
  rw [hgf] at hl
  -- the substitution: the match on the variables of the arguments
  let vs := ps.flatMap Semantics.Term.vars
  let θ' : Nat → M := fun n => if n ∈ vs then s.fn n else .pub ByteArray.empty
  have hθ'b : ∀ n, (θ' n).Built sig := by
    intro n
    by_cases hn : n ∈ vs
    · simp only [θ', hn, ↓reduceIte]
      obtain ⟨p, hp, hnp⟩ := List.mem_flatMap.1 hn
      have hmem : EquationTerm.inst s.fn p ∈ cs := by rw [← hps]; exact List.mem_map_of_mem hp
      exact Msg.Built.sub (EquationTerm.sub_inst s.fn p n hnp) (hcs _ hmem).2
    · simp only [θ', hn, ↓reduceIte]; exact .pub _
  have hps' : ps.map (fun p => EquationTerm.inst θ' p) = cs := by
    rw [← hps]
    apply List.map_congr_left
    intro p hp
    apply EquationTerm.inst_congr
    intro n hn
    have : n ∈ vs := List.mem_flatMap.2 ⟨p, hp, hn⟩
    simp [θ', this]
  refine ⟨e, destr_stated hs.destr he hl hdf, ps, hl, θ', hθ'b, ?_⟩
  have e1 : ps.map (fun p => (EquationTerm.inst θ' p).cls sig.equations) =
      (ps.map (fun p => EquationTerm.inst θ' p)).map (Msg.cls sig.equations) := by
    rw [List.map_map]; rfl
  rw [e1, hps', hcls]

/-- **The book's deconstruction step is one of the DSL's attacker.** The values of instances
    of the arguments of an equation's left-hand side, built from irreducible symbols, are
    the instances with canonical forms, and the equation rewrites them. -/
theorem SigFragment.destr_reduces (hs : SigFragment sig) (hν : Inj ν) {e : Equation} (he : e ∈ sig.rules)
    {f : String} {ps : List EquationTerm} (hl : e.lhs = .app f ps) (hdf : sig.destructors.contains f = true)
    (θ : Nat → M) : sig.reduces f (ps.map (fun p => vl sig ν (p.inst θ))) = true := by
  classical
  have hd := hs.bytes.embedding.comp hν
  have hns := hs.norm
  have hM := hns.normModel
  have hR := hns.normRules
  have hS := hM.syms
  have hex := fun n => exists_canon_val_all hd hns (θ n)
  let θc : Nat → M := fun n => Classical.choose (hex n)
  have hθc : ∀ n, Canonical sig.flat (fun n => fv (ν n)) pv (θc n) ∧
      (θ n).val sig (fun n => fv (ν n)) pv = (θc n).embedS sig.flat (fun n => fv (ν n)) pv :=
    fun n => ⟨(Classical.choose_spec (hex n)).1, (Classical.choose_spec (hex n)).2.2.1⟩
  have hirr := destr_args hs.destr he hl hdf
  have hav : ∀ p ∈ ps, p.avoids sig.normSyms = true := by
    have := (hR.free e he).1
    rw [hl] at this
    exact (EquationTerm.avoids_app this).2
  have hcan : ∀ p : EquationTerm, p.avoids sig.normSyms = true →
      Canonical sig.flat (fun n => fv (ν n)) pv (p.inst θc) :=
    fun p hp => Flat.inst_pres (canonical_appClosed_norm hM) θc (fun n => (hθc n).1) p hp
  have key : ∀ p : EquationTerm, EquationTerm.irreducibleB sig p = true → p.avoids sig.normSyms = true →
      (p.inst θ).val sig (fun n => fv (ν n)) pv =
        (p.inst θc).embedS sig.flat (fun n => fv (ν n)) pv := by
    intro p
    induction p using EquationTerm.ind with
    | hvar n => intro _ _; simp only [EquationTerm.inst_var]; exact (hθc n).2
    | happ g qs ih =>
      intro hi ha
      simp only [EquationTerm.irreducibleB, Bool.and_eq_true, Bool.not_eq_true'] at hi
      have hqi := (EquationTerm.irreducibleListB_iff qs).1 hi.2
      obtain ⟨hg, hqa⟩ := EquationTerm.avoids_app ha
      rw [EquationTerm.inst_app, EquationTerm.inst_app]
      simp only [Term.val, List.map_map]
      have hv : qs.map ((fun a => a.val sig (fun n => fv (ν n)) pv) ∘ fun p => p.inst θ) =
          (qs.map (fun p => p.inst θc)).map (Term.embedS sig.flat (fun n => fv (ν n)) pv) := by
        rw [List.map_map]
        exact List.map_congr_left (fun p hp => ih p hp (hqi p hp) (hqa p hp))
      rw [hv, app_embedS_norm hd hM hR hg (fun a ha' => by
        obtain ⟨p, hp, rfl⟩ := List.mem_map.1 ha'; exact hcan p (hqa p hp)), rootNf_irreducible hi.1]
  have hvals : ps.map (fun p => vl sig ν (p.inst θ)) =
      (ps.map (fun p => p.inst θc)).map (Term.embedS sig.flat (fun n => fv (ν n)) pv) := by
    rw [List.map_map]
    apply List.map_congr_left
    intro p hp
    simp only [Function.comp, vl_eq_val hs.nat]
    exact key p (hirr p hp) (hav p hp)
  obtain ⟨s, hs', -⟩ := gmatchs_complete θc ps [] (fun _ _ h => by simp at h)
  have hg : e.grewrite? f (ps.map (fun p => p.inst θc)) = some (e.rhs.inst s.fn) := by
    simp [Equation.grewrite?, hl, hs']
  have hrw := rewrite?_embedS hd hS (hR.sumFree hM e he) f (args := ps.map (fun p => p.inst θc))
    (fun a ha' => by obtain ⟨p, hp, rfl⟩ := List.mem_map.1 ha'; exact hcan p (hav p hp))
  rw [hg, ← hvals] at hrw
  exact reduces_of_rewrite he hrw

end Destr

/-! ## Sums without a unit: elements and parts

  The lemmas of this section are about a sum symbol `s` without a unit: `+` of the built-in
  `multiset`, or a user-defined AC symbol without a neutral element. The value of a sum of `s`
  is then the application of `s` to the sorted elements, and nothing cancels. -/

section Union

variable [Bytes.Def] [Bytes.Has AppF]
variable [Bytes.Has Literal.BytesPart.Functor] [Bytes.Has Random.BytesPart.Functor]
variable {sig : Signature} {ν : FV → FV} {fv' : FV → Bytes}

/-- Without a unit, the elements of a sum in normal form are the sorted elements. -/
theorem norm_of_unit_none {s : ACSym} (hu : s.unit = none) (l : List Bytes) :
    s.norm l = l.mergeSort ule := by
  simp [ACSym.norm, hu]

theorem mem_norm_of_unit_none {s : ACSym} (hu : s.unit = none) {l : List Bytes} {x : Bytes} :
    x ∈ s.norm l ↔ x ∈ l := by
  rw [norm_of_unit_none hu]; exact (List.mergeSort_perm l ule).mem_iff

/-- A message whose value is an application of `s` is an application of `s`. -/
theorem isSum_of_embedS_node {S : List ACSym} (hd : AtomEmbedding fv' pv) {s : ACSym} {m : M}
    {bs : List Bytes} (h : m.embedS S fv' pv = node s.name bs) : m.isSum s = true := by
  cases m using Semantics.Msg.cases with
  | fresh n =>
    have := congrArg (fun b => b.view? AppF) h
    simp [Term.embedS, hd.fv_app, node_view] at this
  | pub p =>
    have := congrArg (fun b => b.view? AppF) h
    simp [Term.embedS, hd.pv_app, node_view] at this
  | app g as =>
    simp only [Term.embedS] at h
    have : g = s.name := by split at h <;> exact (node_inj h).1
    simp [Term.isSum, this]

/-- The elements of a canonical irreducible message are their own values. -/
theorem SigFragment.elems_val (hs : SigFragment sig) (hd : AtomEmbedding fv' pv) {s : ACSym} (hs' : s ∈ sig.flat)
    {c : M} (hc : Canonical sig.flat fv' pv c) (hirr : Irreducible sig.rules c)
    (hI : NF sig (c.embedS sig.flat fv' pv)) :
    ∀ e ∈ nestElems s c, e.val sig fv' pv = e.embedS sig.flat fv' pv := by
  intro e he
  have hS := hs.norm.syms
  refine selfValued_all hd hs.norm e ((hc.nestElems_spec hS hs').1 e he)
    (hirr.sub (sub_of_mem_nestElems he)) ?_
  refine inv_acArgs (valueInv_nf sig) s hI _ ?_
  rw [hc.acArgs_embedS hd hS hs']
  exact List.mem_map_of_mem he

theorem exists_pairs {α β : Type} (R : α → β → Prop) : ∀ l : List α, (∀ a ∈ l, ∃ b, R a b) →
    ∃ ps : List (α × β), ps.map Prod.fst = l ∧ ∀ p ∈ ps, R p.1 p.2
  | [], _ => ⟨[], rfl, by simp⟩
  | a :: l, h => by
    obtain ⟨b, hb⟩ := h a (by simp)
    obtain ⟨ps, h1, h2⟩ := exists_pairs R l (fun x hx => h x (by simp [hx]))
    refine ⟨(a, b) :: ps, by simp [h1], ?_⟩
    intro p hp
    rcases List.mem_cons.1 hp with rfl | hp
    · exact hb
    · exact h2 p hp

/-- Chains of elements with the same values, one by one, have the same value. -/
theorem val_nest_pairs {fv1 fv2 : FV → Bytes} (s : ACSym) : ∀ L : List (M × M),
    (∀ p ∈ L, p.1.val sig fv1 pv = p.2.val sig fv2 pv) →
    (nest s (L.map Prod.fst)).val sig fv1 pv = (nest s (L.map Prod.snd)).val sig fv2 pv
  | [], _ => by
    simp only [List.map_nil, nest]
    cases s.unit <;> simp [Term.val]
  | [p], h => by simpa [nest] using h p (by simp)
  | p :: q :: r, h => by
    have ih := val_nest_pairs s (q :: r) (fun x hx => h x (List.mem_cons_of_mem _ hx))
    simp only [List.map_cons] at ih ⊢
    simp only [nest, Term.val, List.map_cons, List.map_nil]
    rw [h p (by simp), ih]

/-- A set of values that is closed under the sum symbol `s` contains the value of a chain of
    elements whose values it contains. -/
theorem knows_nest {K : Bytes → Prop} (s : ACSym)
    (happ : ∀ x y : Bytes, K x → K y → K (Tamarin.app sig s.name [x, y])) :
    ∀ L : List M, L ≠ [] → (∀ x ∈ L, K (x.val sig fv' pv)) → K ((nest s L).val sig fv' pv)
  | [], h, _ => absurd rfl h
  | [x], _, h => h x (by simp)
  | x :: y :: r, _, h => by
    have ih := knows_nest s happ (y :: r) (by simp) (fun z hz => h z (List.mem_cons_of_mem _ hz))
    simp only [nest, Term.val, List.map_cons, List.map_nil]
    exact happ _ _ (h x (by simp)) ih

/-- The equations of a sum symbol are among those of the normaliser theorem. -/
theorem sum_eqs {s : ACSym} (hs' : s ∈ sig.sums ++ sig.ac) : ∀ r ∈ s.eqs, r ∈ sig.allEquations := by
  intro r hr
  refine Signature.mem_allEquations_of_fam (Signature.mem_famEquations.2 ?_)
  rcases mem_sums_ac hs' with ⟨rfl, hms⟩ | ⟨rfl, hx⟩ | hac
  · exact .inl ⟨hms, hr⟩
  · exact .inr (.inl ⟨hx, hr⟩)
  · exact .inr (.inr (.inr (.inr ⟨s, hac, hr⟩)))

/-- **An element of a sum, from the DSL to the semantics.** If the value of a message `m` built
    from the signature is a sum of `s`, its elements are the values of the elements of the
    canonical form of `m`, and `m` equals the sum of the element `w` and the chain of the
    others. -/
theorem SigFragment.sum_elem (hs : SigFragment sig) {s : ACSym} (hs' : s ∈ sig.sums ++ sig.ac)
    (hu : s.unit = none) {m : M} {args : List Bytes}
    {x : Bytes} (hm : m.Built sig) (hv : (mval sig m).view? AppF = some ⟨s.name, args⟩) (hx : x ∈ args) :
    ∃ w y : M, w.Built sig ∧ y.Built sig ∧ mval sig w = x ∧
      (Msg.cls sig.equations (.app s.name [w, y] : M)) = m.cls sig.equations := by
  have hd := hs.bytes.embedding
  have hS := hs.norm.syms
  have hsf := hs.norm.sums_mem hs'
  have hdecl := hs.sum_decl hs' hu
  obtain ⟨c, hc, hirr, hI, hval, -, -, heq, hcb⟩ := hs.exists_canonical_built hd hm
  have hnode : c.embedS sig.flat fv pv = node s.name args := by
    rw [← hval]
    rw [mval_of_not_nat hs.nat] at hv
    have := Bytes.pack_view? AppF (m.val sig fv pv)
    rw [hv] at this
    exact this.symm
  obtain ⟨-, h2, h3, -⟩ := hc.nestElems_spec hS hsf
  have hargs : args = (nestElems s c).map (Term.embedS sig.flat fv pv) := by
    rw [← hc.acArgs_embedS hd hS hsf, hnode]; exact (acArgs_sum s args).symm
  rw [hargs] at hx
  obtain ⟨e0, he0, rfl⟩ := List.mem_map.1 hx
  obtain ⟨l1, l2, hL⟩ := List.append_of_mem he0
  -- the sum has another element
  have hrest : l1 ++ l2 ≠ [] := by
    intro hnil
    have h12 := List.append_eq_nil_iff.1 hnil
    rw [h12.1, h12.2] at hL
    have hce : c = e0 := by rw [← h3, hL]; rfl
    have := isSum_of_embedS_node hd (s := s) hnode
    rw [hce, (h2 e0 he0).1] at this
    cases this
  have hsub : ∀ z ∈ l1 ++ e0 :: l2, z.Built sig := fun z hz =>
    Msg.Built.sub (sub_of_mem_nestElems (s := s) (by rw [hL]; exact hz)) hcb
  refine ⟨e0, nest s (l1 ++ l2), hsub e0 (by simp),
    built_chain hdecl (fun e he => by rw [hu] at he; cases he) _ (fun _ => hrest)
      (fun z hz => hsub z (by
        rcases List.mem_append.1 hz with hz | hz
        · exact List.mem_append_left _ hz
        · exact List.mem_append_right _ (List.mem_cons_of_mem _ hz))),
    (mval_of_not_nat hs.nat e0).trans (hs.elems_val hd hsf hc hirr hI e0 he0), ?_⟩
  have e1 : Tamarin.EqE sig.allEquations c (nest s (e0 :: (l1 ++ l2))) := by
    rw [← h3, hL]; exact Tamarin.EqE.nest_perm (sum_eqs hs') List.perm_middle
  rw [nest_cons s hrest] at e1
  exact Quotient.sound ((eqE_iff _).2 ((eqE_all hs.nat hs.derived).2 (heq.trans e1).symm))

/-- **An element of a sum, from the semantics to the DSL.** The value of `s(a, b)` is the sum of
    the elements of the canonical forms of `a` and `b`. A set of values that is closed under
    taking elements contains the elements of `a`, and if it is closed under `s` it contains
    their chain, which has the value of `a`. -/
theorem SigFragment.sum_knows (hs : SigFragment sig) {s : ACSym} (hs' : s ∈ sig.sums ++ sig.ac)
    (hu : s.unit = none) (hν : Inj ν) {a b : M}
    (ha : a.Built sig) (hb : b.Built sig) (K : Bytes → Prop)
    (hel : ∀ (m : Bytes) (args : List Bytes) (x : Bytes), K m → m.view? AppF = some ⟨s.name, args⟩ →
      x ∈ args → K x)
    (happ : ∀ x y : Bytes, K x → K y → K (Tamarin.app sig s.name [x, y]))
    (h : K (vl sig ν (.app s.name [a, b]))) : K (vl sig ν a) := by
  have hd := hs.bytes.embedding.comp hν
  have hns := hs.norm
  have hS := hns.syms
  have hsf := hns.sums_mem hs'
  obtain ⟨ca, hca, hia, hIa, hva, hvca, hba, -, -⟩ := hs.exists_canonical_built hd ha
  obtain ⟨cb, hcb, -, -, hvb, -, hbb, -, -⟩ := hs.exists_canonical_built hd hb
  obtain ⟨-, -, h3, -⟩ := hca.nestElems_spec hS hsf
  have hne_a := hba.nestElems_ne_nil hsf hu
  have hne_b := hbb.nestElems_ne_nil hsf hu
  -- the value of `s(a, b)` is the sum of the elements of both
  have hmk : Tamarin.app sig s.name [ca.embedS sig.flat (fun n => fv (ν n)) pv,
      cb.embedS sig.flat (fun n => fv (ν n)) pv] = mkAC s _ := hns.app_sum hs' _
  have hsum : vl sig ν (.app s.name [a, b]) = s.ofElems (s.norm
      ((nestElems s ca).map (Term.embedS sig.flat (fun n => fv (ν n)) pv) ++
        (nestElems s cb).map (Term.embedS sig.flat (fun n => fv (ν n)) pv))) := by
    rw [vl_eq_val hs.nat]
    simp only [Term.val, List.map_cons, List.map_nil]
    rw [hva, hvb, hmk, mkAC_eq_ofElems]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, hca.acArgs_embedS hd hS hsf,
      hcb.acArgs_embedS hd hS hsf]
  rw [hsum] at h
  generalize hX : s.norm ((nestElems s ca).map (Term.embedS sig.flat (fun n => fv (ν n)) pv) ++
    (nestElems s cb).map (Term.embedS sig.flat (fun n => fv (ν n)) pv)) = X at h
  have hlen : 2 ≤ X.length := by
    rw [← hX, norm_of_unit_none hu, List.length_mergeSort, List.length_append, List.length_map,
      List.length_map]
    have h1 : (nestElems s ca).length ≠ 0 := fun e => hne_a (List.length_eq_zero_iff.1 e)
    have h2 : (nestElems s cb).length ≠ 0 := fun e => hne_b (List.length_eq_zero_iff.1 e)
    omega
  obtain ⟨x, y, r, rfl⟩ : ∃ x y r, X = x :: y :: r := by
    match X, hlen with
    | x :: y :: r, _ => exact ⟨x, y, r, rfl⟩
  rw [ACSym.ofElems_cons_cons] at h
  have hKa : ∀ e ∈ nestElems s ca, K (e.val sig (fun n => fv (ν n)) pv) := by
    intro e he
    rw [hs.elems_val hd hsf hca hia hIa e he]
    refine hel _ _ _ h (node_view _ _) ?_
    rw [← hX]
    exact (mem_norm_of_unit_none hu).2 (List.mem_append_left _ (List.mem_map_of_mem he))
  have := knows_nest s happ (nestElems s ca) hne_a hKa
  rw [h3, hvca, ← hva, ← vl_eq_val hs.nat] at this
  exact this

/-- **The parts of a sum.** If `s(b1, b2)`, for two normal forms `b1` and `b2`, has the value
    of a message `m` built from the signature under the renaming, the elements of `b1` and of
    `b2` are values of elements of the canonical form of `m`, and the chains of these elements
    have the values `b1` and `b2`. -/
theorem SigFragment.sum_parts (hs : SigFragment sig) {s : ACSym} (hs' : s ∈ sig.sums ++ sig.ac)
    (hu : s.unit = none) (hν : Inj ν)
    {b1 b2 : Bytes} {m : M} (hn1 : IsNormal sig b1) (hn2 : IsNormal sig b2) (hm : m.Built sig)
    (h : Tamarin.app sig s.name [b1, b2] = vl sig ν m) :
    ∃ u1 u2 : M, u1.Built sig ∧ u2.Built sig ∧ vl sig ν u1 = b1 ∧ vl sig ν u2 = b2 := by
  have hd := hs.bytes.embedding
  have hdν := hd.comp hν
  have hns := hs.norm
  have hS := hns.syms
  have hsf := hns.sums_mem hs'
  have hdecl := hs.sum_decl hs' hu
  obtain ⟨w1, hw1, hw1b⟩ := exists_mval_of_isNormal (NatSyms.of_not_nat hs.nat) hn1
  obtain ⟨w2, hw2, hw2b⟩ := exists_mval_of_isNormal (NatSyms.of_not_nat hs.nat) hn2
  obtain ⟨c1, hc1, hi1, hI1, hv1, hvc1, hb1, -, -⟩ := hs.exists_canonical_built hd hw1b
  obtain ⟨c2, hc2, hi2, hI2, hv2, hvc2, hb2, -, -⟩ := hs.exists_canonical_built hd hw2b
  obtain ⟨c, hc, hi, hI, hv, -, -, -, hcb⟩ := hs.exists_canonical_built hdν hm
  obtain rfl : b1 = c1.embedS sig.flat fv pv := by rw [← hw1, mval_of_not_nat hs.nat]; exact hv1
  obtain rfl : b2 = c2.embedS sig.flat fv pv := by rw [← hw2, mval_of_not_nat hs.nat]; exact hv2
  -- the elements of `m` are those of `b1` and `b2`, sorted
  have hmk : Tamarin.app sig s.name [c1.embedS sig.flat fv pv, c2.embedS sig.flat fv pv] =
      mkAC s _ := hns.app_sum hs' _
  have helems : (nestElems s c).map (Term.embedS sig.flat (fun n => fv (ν n)) pv) =
      s.norm ((nestElems s c1).map (Term.embedS sig.flat fv pv) ++
        (nestElems s c2).map (Term.embedS sig.flat fv pv)) := by
    rw [← hc.acArgs_embedS hdν hS hsf, ← hv, ← vl_eq_val hs.nat, ← h, hmk, acArgs_mkAC]
    · simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, hc1.acArgs_embedS hd hS hsf,
        hc2.acArgs_embedS hd hS hsf]
    · intro v hv'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv'
      rcases hv' with rfl | rfl
      · exact (hc1.sumNF hd hS hsf).flat
      · exact (hc2.sumNF hd hS hsf).flat
  -- a chain of elements of `m` with the value of a canonical message whose elements are among them
  have side : ∀ ci : M, Canonical sig.flat fv pv ci → Irreducible sig.rules ci →
      NF sig (ci.embedS sig.flat fv pv) → ci.SumBinary sig.flat →
      (∀ e ∈ nestElems s ci, e.embedS sig.flat fv pv ∈
        (nestElems s c).map (Term.embedS sig.flat (fun n => fv (ν n)) pv)) →
      ∃ u : M, u.Built sig ∧ vl sig ν u = ci.val sig fv pv := by
    intro ci hci hii hIi hbi hmem
    obtain ⟨-, -, h3i, -⟩ := hci.nestElems_spec hS hsf
    obtain ⟨P, hP1, hP2⟩ := exists_pairs (fun (e e' : M) => e' ∈ nestElems s c ∧
        e'.embedS sig.flat (fun n => fv (ν n)) pv = e.embedS sig.flat fv pv) (nestElems s ci)
      (fun e he => by
        obtain ⟨e', he', heq⟩ := List.mem_map.1 (hmem e he)
        exact ⟨e', he', heq⟩)
    refine ⟨nest s (P.map Prod.snd),
      built_chain hdecl (fun e he => by rw [hu] at he; cases he) _ (fun _ hnil => ?_)
        (fun z hz => ?_), ?_⟩
    · have hne := hbi.nestElems_ne_nil hsf hu
      rw [← hP1] at hne
      simp only [List.map_eq_nil_iff] at hnil
      rw [hnil] at hne
      exact hne rfl
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hz
      exact Msg.Built.sub (sub_of_mem_nestElems (hP2 p hp).1) hcb
    · rw [vl_eq_val hs.nat, ← h3i, ← hP1]
      refine (val_nest_pairs s P (fun p hp => ?_)).symm
      have hp1 : p.1 ∈ nestElems s ci := by rw [← hP1]; exact List.mem_map_of_mem hp
      rw [hs.elems_val hd hsf hci hii hIi p.1 hp1, hs.elems_val hdν hsf hc hi hI p.2 (hP2 p hp).1]
      exact (hP2 p hp).2.symm
  obtain ⟨u1, hu1, e1⟩ := side c1 hc1 hi1 hI1 hb1 (fun e he => by
    rw [helems]; exact (mem_norm_of_unit_none hu).2 (List.mem_append_left _ (List.mem_map_of_mem he)))
  obtain ⟨u2, hu2, e2⟩ := side c2 hc2 hi2 hI2 hb2 (fun e he => by
    rw [helems]; exact (mem_norm_of_unit_none hu).2 (List.mem_append_right _ (List.mem_map_of_mem he)))
  exact ⟨u1, u2, hu1, hu2, e1.trans hvc1, e2.trans hvc2⟩

/-- An irreducible symbol that `app` normalises itself is a sum symbol without a unit, `+`
    with the built-in `multiset` or a user-defined AC symbol without a neutral element, or it
    is declared as a constant only: `1` and `DH_neutral` of the built-in `diffie-hellman`. -/
theorem SigFragment.sum_of_nfSym (hs : SigFragment sig) {f : String} (hnf : nfSym sig f = true)
    (hirr : isReducible sig f = false) :
    (∃ s ∈ sig.sums ++ sig.ac, s.unit = none ∧ s.name = f) ∨ ∀ n, sig.hasSym f n = true → n = 0 := by
  simp only [isReducible, Bool.or_eq_false_iff] at hirr
  obtain ⟨⟨-, hx, hdhr⟩, hred⟩ := hirr
  simp only [nfSym, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, List.any_eq_true] at hnf
  rcases hnf with ((((⟨hms, rfl⟩ | ⟨hdh, hfd⟩) | ⟨hxor, rfl⟩) | ⟨⟨hdh, hbp⟩, hfb⟩) | ⟨s, hsac, rfl⟩) |
    ⟨hnat, -⟩
  · exact .inl ⟨unionSym, unionSym_mem hms, rfl, rfl⟩
  · -- of the symbols of Diffie-Hellman, the constants are irreducible
    refine .inr ?_
    have hsym := (dh_of_fragment hs.dh hdh).1
    simp only [hdh, Bool.true_and, Bool.or_eq_false_iff] at hdhr
    simp only [Signature.dhSyms, List.contains_cons, List.contains_nil, Bool.or_false, Bool.or_eq_true,
      beq_iff_eq] at hfd
    rcases hfd with rfl | rfl | rfl | rfl | rfl
    · simp at hdhr
    · simp at hdhr
    · simp at hdhr
    · exact (hsym ("one", 0) (by simp [dhSymbols])).2.1
    · exact (hsym ("DH_neutral", 0) (by simp [dhSymbols])).2.1
  · simp [hxor] at hx
  · simp only [hdh, hbp, Bool.true_and, Bool.or_eq_false_iff] at hdhr
    simp only [Signature.bpSyms, List.contains_cons, List.contains_nil, Bool.or_false, Bool.or_eq_true,
      beq_iff_eq] at hfb
    rcases hfb with rfl | rfl <;> simp at hdhr
  · refine .inl ⟨s, List.mem_append_right _ hsac, ?_, rfl⟩
    cases hu : s.unit with
    | none => rfl
    | some e =>
      have : sig.ac.any (fun s' => s'.name == s.name && s'.unit.isSome) = true :=
        List.any_eq_true.2 ⟨s, hsac, by simp [hu]⟩
      rw [this] at hred
      cases hred
  · simp [hs.nat] at hnat

/-- A symbol whose sums the adversary can take apart is a sum symbol without a unit that is
    public and not a destructor. -/
theorem SigFragment.sum_of_hasElem (hs : SigFragment sig) {f : String} (hf : sig.hasElem f = true) :
    ∃ s ∈ sig.sums ++ sig.ac, s.unit = none ∧ s.name = f ∧ sig.isPublic f 2 = true ∧
      sig.destructors.contains f = false := by
  simp only [Signature.hasElem, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, List.any_eq_true] at hf
  rcases hf with ⟨hms, rfl⟩ | ⟨s, hsac, rfl, hel⟩
  · obtain ⟨hpub, -, hnd, -⟩ := union_of_fragment hs.ms hms
    exact ⟨unionSym, unionSym_mem hms, rfl, rfl, hpub, hnd⟩
  · have A := ac_of_fragment hs.acs hsac
    refine ⟨s, List.mem_append_right _ hsac, ?_, rfl, (A.elem hel).1, (A.elem hel).2⟩
    cases hu : s.unit with
    | none => rfl
    | some e =>
      have := (A.unit e hu).2.2.2.2.1
      rw [this] at hel
      cases hel

end Union

/-! ## The properties, collected -/

section Main

variable [Bytes.Def] [Bytes.Has AppF]
variable [Bytes.Has Literal.BytesPart.Functor] [Bytes.Has Random.BytesPart.Functor]
variable {sig : Signature}

/-- **A signature of the fragment has the properties that the simulations need**: with any of
    the built-ins `multiset`, `xor`, `diffie-hellman` and `bilinear-pairing`, and with
    user-defined AC symbols. -/
theorem SigFragment.ok (hs : SigFragment sig) : SigOK sig where
  bytes := hs.bytes
  natsyms := NatSyms.of_not_nat hs.nat
  sum := by
    intro f hnf hirr
    rcases hs.sum_of_nfSym hnf hirr with ⟨s, hs', hu, rfl⟩ | hconst
    · exact .inl ⟨hs.sum_arity hs', fun hν _ _ _ hn1 hn2 hm h => hs.sum_parts hs' hu hν hn1 hn2 hm h⟩
    · exact .inr hconst
  elem := by
    intro f hf
    obtain ⟨s, hs', hu, rfl, hpub, hnd⟩ := hs.sum_of_hasElem hf
    exact ⟨hpub, hnd, fun hm hv hx => hs.sum_elem hs' hu hm hv hx,
      fun hν _ _ ha hb K hel happ h => hs.sum_knows hs' hu hν ha hb K hel happ h⟩
  respects := by
    intro ν hν a b h
    exact hs.respects hν h
  rule_eq := by
    intro e he θ
    rw [eqE_iff]
    exact sig.eqE_rule hs.derived (fun _ h => Signature.stated_sub_equations h) he θ
  decides := by
    intro ν hν a b ha hb h
    exact hs.decides hν ha hb h
  inv_app := by
    intro ν hν f hf hnf bs m hm h
    exact hs.inv_app hν hf hnf bs hm h
  fresh := by
    intro ν hν m _ h
    exact hs.fresh hν h
  destr_match := by
    intro f us hdf hus hred
    exact hs.destr_match hdf hus hred
  destr_reduces := by
    intro ν hν e he f ps hl hdf θ
    exact hs.destr_reduces hν he hl hdf θ
  subterm := by
    intro hsub ν hν a b ha hb
    exact hs.subterm hsub hν ha hb

end Main

end TamarinDyLean
