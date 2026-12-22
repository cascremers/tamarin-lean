/-
  The encoding of a theory in `tamarin-algebra`, and the checks
  under which the encoded signature is the local one.

  The encoding is that of the replay (`Replay/AlgebraEncoding.lean`: `Encoding.ofSignature`,
  `Encoding.theory`, `Encoding.symbols`). This file gives what the transfers of
  `Cert/Algebra/Modulo.lean` need of it, from a Boolean check and from a numbering of names.
  The signature of the library's theory is read through the library's interface only: the
  symbols of the interface that write its free, commutative and AC symbols
  (`Theory.freeSym`, `Theory.cSym`, `Theory.acSym`, listed by `Theory.freeSymbols`,
  `Theory.cSymbols`, `Theory.acSymbols`; `Api.sig_symbols`, `Api.sig_injective`,
  `Api.sig_sorts`), and the identifier and sort of a name (`Theory.name`, `Theory.nameOf`;
  `Api.sig_names`).

  * `symbolChecks` (`SymOk`): the encoded signature is valid and without natural numbers
    (so all its symbols and arguments have sort *msg*); its free, commutative and AC symbols
    are read as declared function symbols with their arities, under different names, and
    every declared function symbol is one of them; the commutative and the AC symbols are
    read as binary symbols, those of the symbols `S` (for a signature, `sigSyms`,
    `Cert/AC/Canon.lean`), and each symbol of `S` is the reading of one. Then the
    reading of the symbols is injective (`SymOk.symbolsInjective`), the local axioms are
    those of the library's C and AC symbols (`SymOk.axiomsExact`), the sorts agree
    (`SymOk.typed`), a live term has sort *msg* (`SymOk.live_msg`), and every declared
    function symbol is a symbol of the encoded signature (`SymOk.symbol`). A signature
    without C and AC symbols is the case of free symbols only;
  * the library's names are numbered within each sort, and the semantics has arbitrary types
    of fresh values and public constants: for the finitely many names in the values of a
    valuation, `atomMsg L k0 P p0` reads the fresh name `i` as the `i`-th entry of the list
    `L` and the public name `i` as the `i`-th entry of `P`; a name is live (`liveAtom`) if
    its entry is the first occurrence, so live names are read injectively (`atomsInjective`).
-/
import TamarinCert.Algebra.Modulo
import TamarinBridge.AlgebraEncoding

namespace Tamarin.Cert.Algebra

open Tamarin.Semantics Tamarin.Replay.Algebra
open TamarinAlgebra (HasSort EquivB Variable Substitution Subsort SortId)

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

variable {FN PN : Type} [DecidableEq FN] [DecidableEq PN]

/-! ## The symbols -/

/-- The symbols of the interface that write the symbols of the theory: free, commutative and
    AC. -/
def theorySymbols (T : TamarinAlgebra.Api.Theory) : List TamarinAlgebra.Api.Symbol :=
  T.freeSymbols.map (·.1) ++ T.cSymbols ++ T.acSymbols

/-- The encoded signature and the local signature have the same symbols: the encoded
    signature is valid and has no natural numbers, each of its symbols is a declared function
    symbol with its arity, different symbols have different names, and every function symbol
    is encoded. The commutative and AC symbols are binary symbols among the symbols `S`, and
    every symbol of `S` is one of them. A function symbol's name determines its arity. -/
def symbolChecks (e : Encoding) (T : TamarinAlgebra.Api.Theory) (sig : Signature) (S : ACSyms) : Bool :=
  T.signature.valid && !T.signature.nat &&
  T.freeSymbols.all (fun p => sig.hasSym (e.symbolName p.1) p.2) &&
  T.cSymbols.all (fun g => decide (e.symbolName g ∈ S.c) && sig.hasSym (e.symbolName g) 2) &&
  T.acSymbols.all (fun g => decide (e.symbolName g ∈ S.ac) && sig.hasSym (e.symbolName g) 2) &&
  (theorySymbols T).all (fun g => (theorySymbols T).all fun g' =>
    e.symbolName g != e.symbolName g' || g == g') &&
  sig.funs.all (fun f => (theorySymbols T).any fun g => e.symbolName g == f.name) &&
  sig.funs.all (fun f => sig.funs.all fun g => f.name != g.name || f.arity == g.arity) &&
  S.c.all (fun g => T.cSymbols.any fun d => e.symbolName d == g) &&
  S.ac.all (fun g => T.acSymbols.any fun d => e.symbolName d == g)

/-- What `symbolChecks` says, as propositions. -/
structure SymOk (e : Encoding) (T : TamarinAlgebra.Api.Theory) (sig : Signature) (S : ACSyms) : Prop where
  valid : T.signature.valid = true
  nat : T.signature.nat = false
  free : ∀ p ∈ T.freeSymbols, sig.hasSym (e.symbolName p.1) p.2 = true
  comm : ∀ g ∈ T.cSymbols, e.symbolName g ∈ S.c ∧ sig.hasSym (e.symbolName g) 2 = true
  ac : ∀ g ∈ T.acSymbols, e.symbolName g ∈ S.ac ∧ sig.hasSym (e.symbolName g) 2 = true
  inj : ∀ g ∈ theorySymbols T, ∀ g' ∈ theorySymbols T, e.symbolName g = e.symbolName g' → g = g'
  surj : ∀ f ∈ sig.funs, ∃ g ∈ theorySymbols T, e.symbolName g = f.name
  arity : ∀ f ∈ sig.funs, ∀ g ∈ sig.funs, f.name = g.name → f.arity = g.arity
  isC : ∀ g ∈ S.c, ∃ d ∈ T.cSymbols, e.symbolName d = g
  isAC : ∀ g ∈ S.ac, ∃ d ∈ T.acSymbols, e.symbolName d = g

theorem symOk_of_checks {e : Encoding} {T : TamarinAlgebra.Api.Theory} {sig : Signature} {S : ACSyms}
    (h : symbolChecks e T sig S = true) : SymOk e T sig S := by
  simp only [symbolChecks, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, beq_iff_eq,
    Bool.or_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩ := h
  refine ⟨h1, h2, h3, h4, h5, fun g hg g' hg' he => ?_, h7, fun f hf g hg he => ?_, h9, h10⟩
  · rcases h6 g hg g' hg' with h | h
    · exact absurd he h
    · exact h
  · rcases h8 f hf g hg with h | h
    · exact absurd he h
    · exact h

section Symbols

variable {e : Encoding} {T : TamarinAlgebra.Api.Theory} {sig : Signature} {S : ACSyms}
  (ok : SymOk e T sig S)
include ok

theorem SymOk.mem_free (f : T.Sig.FreeSym) : T.freeSym f ∈ theorySymbols T :=
  List.mem_append_left _ (List.mem_append_left _
    (List.mem_map.2 ⟨_, (TamarinAlgebra.Api.sig_symbols ok.valid).1 f, rfl⟩))

theorem SymOk.mem_comm (f : T.Sig.CSym) : T.cSym f ∈ theorySymbols T :=
  List.mem_append_left _ (List.mem_append_right _ ((TamarinAlgebra.Api.sig_symbols ok.valid).2.1 f))

theorem SymOk.mem_ac (f : T.Sig.ACSym) : T.acSym f ∈ theorySymbols T :=
  List.mem_append_right _ ((TamarinAlgebra.Api.sig_symbols ok.valid).2.2.1 f)

theorem SymOk.symbolsInjective : SymbolsInjective (e.symbols T) where
  free f g h :=
    (TamarinAlgebra.Api.sig_injective ok.valid).1 f g (ok.inj _ (ok.mem_free f) _ (ok.mem_free g) h)
  comm f g h :=
    (TamarinAlgebra.Api.sig_injective ok.valid).2.1 f g (ok.inj _ (ok.mem_comm f) _ (ok.mem_comm g) h)
  ac f g h :=
    (TamarinAlgebra.Api.sig_injective ok.valid).2.2.1 f g (ok.inj _ (ok.mem_ac f) _ (ok.mem_ac g) h)
  free_comm f g h :=
    (TamarinAlgebra.Api.sig_injective ok.valid).2.2.2.1 f g
      (ok.inj _ (ok.mem_free f) _ (ok.mem_comm g) h)
  free_ac f g h :=
    (TamarinAlgebra.Api.sig_injective ok.valid).2.2.2.2.1 f g
      (ok.inj _ (ok.mem_free f) _ (ok.mem_ac g) h)
  comm_ac f g h :=
    (TamarinAlgebra.Api.sig_injective ok.valid).2.2.2.2.2 f g
      (ok.inj _ (ok.mem_comm f) _ (ok.mem_ac g) h)

/-- **The local axioms are the axioms of the library's C and AC symbols.** -/
theorem SymOk.axiomsExact {AC : List Equation} (hax : ACAxioms S AC) :
    AxiomsExact (e.symbols T) S AC where
  ax := hax
  comm f := .inr (ok.comm _ ((TamarinAlgebra.Api.sig_symbols ok.valid).2.1 f)).1
  ac f := (ok.ac _ ((TamarinAlgebra.Api.sig_symbols ok.valid).2.2.1 f)).1
  isC g hg := by
    obtain ⟨d, hd, hn⟩ := ok.isC g hg
    obtain ⟨f, hf⟩ := (TamarinAlgebra.Api.sig_symbols ok.valid).2.2.2.2.1 d hd
    refine ⟨f, ?_⟩
    show e.symbolName (T.cSym f) = g
    rw [hf, hn]
  isAC g hg := by
    obtain ⟨d, hd, hn⟩ := ok.isAC g hg
    obtain ⟨f, hf⟩ := (TamarinAlgebra.Api.sig_symbols ok.valid).2.2.2.2.2 d hd
    refine ⟨f, ?_⟩
    show e.symbolName (T.acSym f) = g
    rw [hf, hn]

theorem SymOk.outputSort (f : T.Sig.FreeSym) : T.Sig.outputSort f = .msg :=
  ((TamarinAlgebra.Api.sig_sorts ok.nat).1 f).1

theorem SymOk.inputSort (f : T.Sig.FreeSym) (i : Fin (T.Sig.arity f)) : T.Sig.inputSort f i = .msg :=
  ((TamarinAlgebra.Api.sig_sorts ok.nat).1 f).2 i

theorem SymOk.cSort (f : T.Sig.CSym) : T.Sig.cSort f = .msg :=
  (TamarinAlgebra.Api.sig_sorts ok.nat).2.1 f

theorem SymOk.acSort (f : T.Sig.ACSym) : T.Sig.acSort f = .msg :=
  (TamarinAlgebra.Api.sig_sorts ok.nat).2.2 f

theorem SymOk.hasSym (f : T.Sig.FreeSym) : sig.hasSym ((e.symbols T).free f) (T.Sig.arity f) = true :=
  ok.free _ ((TamarinAlgebra.Api.sig_symbols ok.valid).1 f)

theorem SymOk.hasSymC (f : T.Sig.CSym) : sig.hasSym ((e.symbols T).comm f) 2 = true :=
  (ok.comm _ ((TamarinAlgebra.Api.sig_symbols ok.valid).2.1 f)).2

theorem SymOk.hasSymAC (f : T.Sig.ACSym) : sig.hasSym ((e.symbols T).ac f) 2 = true :=
  (ok.ac _ ((TamarinAlgebra.Api.sig_symbols ok.valid).2.2.1 f)).2

/-- A function symbol is declared with one arity. -/
theorem SymOk.arity_unique {f : FunctionSymbolName} {k k' : Nat} (h : sig.hasSym f k = true)
    (h' : sig.hasSym f k' = true) : k = k' := by
  simp only [Signature.hasSym, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at h h'
  obtain ⟨fs, hfs, hn, ha⟩ := h
  obtain ⟨fs', hfs', hn', ha'⟩ := h'
  rw [← ha, ← ha']
  exact ok.arity _ hfs _ hfs' (hn.trans hn'.symm)

/-- Every declared function symbol is a symbol of the encoded signature, with its arity. -/
theorem SymOk.symbol {f : FunctionSymbolName} {k : Nat} (h : sig.hasSym f k = true) :
    (∃ g : T.Sig.FreeSym, (e.symbols T).free g = f ∧ T.Sig.arity g = k) ∨
    (∃ g : T.Sig.CSym, (e.symbols T).comm g = f ∧ k = 2) ∨
    (∃ g : T.Sig.ACSym, (e.symbols T).ac g = f ∧ k = 2) := by
  have h' := h
  simp only [Signature.hasSym, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at h'
  obtain ⟨fs, hfs, hn, -⟩ := h'
  obtain ⟨g, hg, hgn⟩ := ok.surj fs hfs
  have hgf : e.symbolName g = f := hgn.trans hn
  obtain ⟨-, -, -, hF, hC, hA⟩ := TamarinAlgebra.Api.sig_symbols ok.valid
  simp only [theorySymbols, List.mem_append, List.mem_map] at hg
  rcases hg with (⟨p, hp, rfl⟩ | hg) | hg
  · obtain ⟨g', hg', har⟩ := hF p.1 p.2 hp
    have hdec := ok.free p hp
    rw [hgf] at hdec
    refine .inl ⟨g', ?_, ?_⟩
    · show e.symbolName (T.freeSym g') = f
      rw [hg', hgf]
    · rw [har]
      exact ok.arity_unique hdec h
  · obtain ⟨g', hg'⟩ := hC g hg
    have hdec := (ok.comm g hg).2
    rw [hgf] at hdec
    refine .inr (.inl ⟨g', ?_, ok.arity_unique h hdec⟩)
    show e.symbolName (T.cSym g') = f
    rw [hg', hgf]
  · obtain ⟨g', hg'⟩ := hA g hg
    have hdec := (ok.ac g hg).2
    rw [hgf] at hdec
    refine .inr (.inr ⟨g', ?_, ok.arity_unique h hdec⟩)
    show e.symbolName (T.acSym g') = f
    rw [hg', hgf]

/-- A ground term over names of the sorts *fresh* and *pub* has sort *msg*. -/
theorem SymOk.live_msg {A : T.Sig.Atom → Prop} (hA : ∀ a, A a → Subsort (T.Sig.atomSort a) .msg) :
    ∀ a : TamarinAlgebra.Term T.Sig, Live A a → HasSort a .msg := by
  intro a
  induction a with
  | var v => exact fun h => h.elim
  | atom a => exact fun h => .widen (.atom a) (hA a h)
  | free f args ih =>
    intro h
    have := HasSort.free f args (fun i => (ok.inputSort f i).symm ▸ ih i (h i))
    exact ok.outputSort f ▸ this
  | comm f a b ia ib =>
    intro h
    have := HasSort.comm f a b ((ok.cSort f).symm ▸ ia h.1) ((ok.cSort f).symm ▸ ib h.2)
    exact ok.cSort f ▸ this
  | ac f a b ia ib =>
    intro h
    have := HasSort.ac f a b ((ok.acSort f).symm ▸ ia h.1) ((ok.acSort f).symm ▸ ib h.2)
    exact ok.acSort f ▸ this

end Symbols

/-! ## The names -/

/-- The sort of a name of the theory is the sort that `Theory.nameOf` gives. -/
theorem atomSort_nameOf (T : TamarinAlgebra.Api.Theory) (a : T.Sig.Atom) :
    T.Sig.atomSort a = (T.nameOf a).2 := by
  obtain ⟨h1, -, h3, -⟩ := TamarinAlgebra.Api.sig_names T
  have := h3 (T.nameOf a).1 (T.nameOf a).2
  rwa [h1 a] at this

/-- Names with the same identifier and sort are the same name. -/
theorem nameOf_inj (T : TamarinAlgebra.Api.Theory) {a b : T.Sig.Atom} (h : T.nameOf a = T.nameOf b) :
    a = b := by
  obtain ⟨h1, -⟩ := TamarinAlgebra.Api.sig_names T
  rw [← h1 a, ← h1 b, h]

/-- The reading of the library's names, from the identifier and the sort of a name: the fresh
    name `i` is the `i`-th entry of `L`, the public name `i` the `i`-th entry of `P`; other
    names have the default values. -/
def atomMsg (L : List FN) (k0 : FN) (P : List PN) (p0 : PN) : Nat × SortId → Msg FN PN
  | (i, .fresh) => .fresh (L[i]?.getD k0)
  | (i, .pub) => .pub (P[i]?.getD p0)
  | _ => .pub p0

/-- The reading of the encoded signature with the names `atom`, of the identifier and sort of
    a name (`Theory.nameOf`). -/
def names (e : Encoding) (T : TamarinAlgebra.Api.Theory) (atom : Nat × SortId → Msg FN PN) :
    Names FN PN T.Sig where
  toSymbols := e.symbols T
  atom a := atom (T.nameOf a)

/-- The live names, by identifier and sort: the entry of the name's number is its first
    occurrence in the list. -/
def liveName (L : List FN) (P : List PN) : Nat × SortId → Prop
  | (i, .fresh) => ∃ h : i < L.length, L.idxOf L[i] = i
  | (i, .pub) => ∃ h : i < P.length, P.idxOf P[i] = i
  | _ => False

/-- The live names of a theory. -/
def liveAtom {T : TamarinAlgebra.Api.Theory} (L : List FN) (P : List PN) (a : T.Sig.Atom) : Prop :=
  liveName L P (T.nameOf a)

theorem atomsInjective (e : Encoding) (T : TamarinAlgebra.Api.Theory) (L : List FN) (k0 : FN)
    (P : List PN) (p0 : PN) : AtomsInjective (names e T (atomMsg L k0 P p0)) (liveAtom L P) where
  inj a b ha hb h := by
    apply nameOf_inj
    have h' : atomMsg L k0 P p0 (T.nameOf a) = atomMsg L k0 P p0 (T.nameOf b) := h
    have ha' : liveName L P (T.nameOf a) := ha
    have hb' : liveName L P (T.nameOf b) := hb
    revert h' ha' hb'
    generalize T.nameOf a = x
    generalize T.nameOf b = y
    intro h ha hb
    rcases x with ⟨i, _ | _ | _ | _ | _⟩ <;> rcases y with ⟨j, _ | _ | _ | _ | _⟩ <;>
      first
        | exact ha.elim
        | exact hb.elim
        | skip
    · obtain ⟨hi, ei⟩ := ha
      obtain ⟨hj, ej⟩ := hb
      simp only [atomMsg, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj,
        Option.getD_some, Semantics.Term.pub.injEq] at h
      rw [← ei, ← ej, h]
    · simp [atomMsg] at h
    · simp [atomMsg] at h
    · obtain ⟨hi, ei⟩ := ha
      obtain ⟨hj, ej⟩ := hb
      simp only [atomMsg, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj,
        Option.getD_some, Semantics.Term.fresh.injEq] at h
      rw [← ei, ← ej, h]
  notApp a ha f args := by
    have ha' : liveName L P (T.nameOf a) := ha
    show atomMsg L k0 P p0 (T.nameOf a) ≠ _
    revert ha'
    generalize T.nameOf a = x
    intro ha
    rcases x with ⟨i, _ | _ | _ | _ | _⟩ <;> first | exact ha.elim | simp [atomMsg]

theorem liveAtom_sort {T : TamarinAlgebra.Api.Theory} (L : List FN) (P : List PN)
    (a : T.Sig.Atom) (ha : liveAtom L P a) : Subsort (T.Sig.atomSort a) .msg := by
  rw [atomSort_nameOf]
  have ha' : liveName L P (T.nameOf a) := ha
  revert ha'
  generalize T.nameOf a = x
  intro ha
  rcases x with ⟨i, _ | _ | _ | _ | _⟩ <;> first | exact ha.elim | exact .pub_msg | exact .fresh_msg

theorem SymOk.typed {e : Encoding} {T : TamarinAlgebra.Api.Theory} {sig : Signature} {S : ACSyms}
    (ok : SymOk e T sig S) (L : List FN) (k0 : FN) (P : List PN) (p0 : PN) :
    Typed (names e T (atomMsg L k0 P p0)) sig where
  atomFresh a h := by
    rw [atomSort_nameOf] at h
    show ∃ k, atomMsg L k0 P p0 (T.nameOf a) = .fresh k
    revert h
    generalize T.nameOf a = x
    intro h
    rcases x with ⟨i, _ | _ | _ | _ | _⟩ <;> first | exact ⟨_, rfl⟩ | cases h
  atomPub a h := by
    rw [atomSort_nameOf] at h
    show ∃ p, atomMsg L k0 P p0 (T.nameOf a) = .pub p
    revert h
    generalize T.nameOf a = x
    intro h
    rcases x with ⟨i, _ | _ | _ | _ | _⟩ <;> first | exact ⟨_, rfl⟩ | cases h
  atomBuilt a := by
    show (atomMsg L k0 P p0 (T.nameOf a)).Built sig
    generalize T.nameOf a = x
    rcases x with ⟨i, _ | _ | _ | _ | _⟩ <;> first | exact .pub _ | exact .fresh _
  free := ok.hasSym
  out := ok.outputSort
  comm := ok.hasSymC
  ac := ok.hasSymAC
  cOut := ok.cSort
  acOut := ok.acSort

end Tamarin.Cert.Algebra
