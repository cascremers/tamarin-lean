/-
  Exclusive or as a user-defined AC symbol (design document §14 item 38, D206).

  A user-defined AC symbol with a unit (`xorr/2 [AC]` with the equations of an exclusive or and the
  unit `zeroo`; `Tamarin.Semantics.ACSym` with `unit = some z`) is normalised by `mkAC` exactly as the builtin
  exclusive or is by `mkXor`: nested sums flattened, elements sorted, pairs cancelled, the unit
  dropped. This module has two parts:

  * For any such symbol `s` with unit `z`: `acArgs s` and `mkAC s` are `xorArgsN s.name z` and
    `mkXorN s.name z` of `SumNormal.lean` (`acArgs_eq_xorN`, `mkAC_eq_xorN`), `app sig s.name` is
    `mkXorN s.name z` (`app_acXorN`), and normal values are good (`isNormal_xgoodN`), for a
    signature whose only AC symbol is `s` (without the builtin exclusive or, multisets and
    Diffie-Hellman). The lemmas of `SumNormal.lean` about `mkXorN` and `XGoodN` then apply.
  * For the symbol `xorr` with unit `zeroo`, the names that every `csf26-ac` copy uses: the names of
    `XorNormal.lean` with the suffix `U` (`xorArgsU`, `mkXorU`, `XGoodU`, `isNormal_xgoodU`,
    `count_xor2U`, …), each the lemma of `SumNormal.lean` for `op = "xorr"` and `z = "zeroo"`, with
    the statement written out as proofs use it. `xorArgsU` and `mkXorU` are `acArgs` and `mkAC` of
    the theory's `ACSym` (`acArgs_xorr`, `mkAC_xorr`).

  The lemmas that do not depend on the symbol (`xle`, `xorCancel_spec`, `eq_of_strict_count`,
  `count_le_one_of_strict`, …) are in `SumNormal.lean`. The label lemmas of a user exclusive or
  (`mkAC_Invariant`, `mkAC_publishable`) are in `ACLabels.lean`.
-/
import TamarinDyLean.ProtocolProofs.XorNormal
import TamarinDyLean.ProtocolProofs.ACMultiset

namespace Tamarin

open Semantics

open DY

/-! ## A user-defined AC symbol with a unit -/

section ACUnit

variable [Bytes.Def] [Bytes.Has AppF]
variable [Bytes.Has Literal.BytesPart.Functor] [Bytes.Has Random.BytesPart.Functor]

omit [Bytes.Has Literal.BytesPart.Functor] [Bytes.Has Random.BytesPart.Functor] in
/-- A user-defined AC symbol with unit `z` takes the elements of its sums as `xorArgsN`. -/
theorem acArgs_eq_xorN {s : ACSym} {z : String} (hu : s.unit = some z) : acArgs s = xorArgsN s.name z := by
  funext b
  unfold acArgs xorArgsN
  cases b.view? AppF with
  | none => rfl
  | some x => simp [hu, eq_comm]

omit [Bytes.Has Literal.BytesPart.Functor] [Bytes.Has Random.BytesPart.Functor] in
/-- **A user-defined AC symbol with unit `z` is normalised as `mkXorN`**: as the builtin exclusive
    or, with the symbol's name for `xor` and `z` for `zero`. -/
theorem mkAC_eq_xorN {s : ACSym} {z : String} (hu : s.unit = some z) : mkAC s = mkXorN s.name z := by
  funext args
  unfold mkAC mkXorN
  rw [acArgs_eq_xorN hu]
  simp only [hu, Option.isSome_some, ↓reduceIte]
  generalize xorCancel ((args.flatMap (xorArgsN s.name z)).mergeSort (fun a b => compare a b != .gt)) = l
  rcases l with _ | ⟨x, _ | ⟨y, l⟩⟩ <;> rfl

/-- **`app` of a user exclusive or is `mkXorN`**, for a signature whose only AC symbol is `s` (with
    unit `z`), without the builtin exclusive or, multisets and Diffie-Hellman, and with `s` at no
    equation's root (`app_acN` for a symbol with unit). -/
theorem app_acXorN {sig : Signature} {s : ACSym} {z : String} (hms : sig.multiset = false) (hdh : sig.dh = false)
    (hxor : sig.xor = false) (hac : sig.ac = [s]) (hu : s.unit = some z)
    (hroot : (sig.rules.filterMap Equation.root?).contains s.name = false) (args : List Bytes) :
    Tamarin.app sig s.name args = mkXorN s.name z args := by
  unfold Tamarin.app
  simp only [hms, hdh, hxor, Bool.false_and, Bool.false_eq_true, ↓reduceIte, findSome?_rewrite_eq_none hroot,
    Signature.acSym?, hac, List.find?_cons, beq_self_eq_true]
  rw [mkAC_eq_xorN hu]

/-- **Normal values are good** (`isNormal_xgood` for a user exclusive or `s` with unit `z`), for a
    signature whose only AC symbol is `s`, without the builtin exclusive or, multisets and
    Diffie-Hellman, whose `z` is a constant and whose equations have variables or other constants as
    right-hand sides and not `s` at the root. -/
theorem isNormal_xgoodN (hd : BytesDisjoint) {sig : Signature} {s : ACSym} {z : String} (hms : sig.multiset = false)
    (hdh : sig.dh = false) (hxor : sig.xor = false) (hac : sig.ac = [s]) (hu : s.unit = some z)
    (hroot : (sig.rules.filterMap Equation.root?).contains s.name = false)
    (hZ : ∀ n, sig.hasSym z n = true → n = 0)
    (hrhs : sig.rules.all (fun r => rhsSimpleXN s.name z r.rhs) = true)
    (hbot : s.name ≠ "⊥") (hbotz : z ≠ "⊥")
    {b : Bytes} (h : IsNormal sig b) : XGoodN s.name z b := by
  induction h with
  | pub b hb => exact .atom b (view_none_of_pub hd hb)
  | fresh b hb => exact .atom b (view_none_of_fresh hd hb)
  | app f args hs _ ih =>
    by_cases hf : f = s.name
    · subst hf
      rw [app_acXorN hms hdh hxor hac hu hroot]
      exact mkXor_goodN ih
    rw [app_ne_acN hms hdh hxor hac hf]
    cases hfs : sig.rules.findSome? (fun r => r.rewrite? f args) with
    | none =>
      by_cases hz : f = z
      · subst hz
        have := hZ _ hs
        rw [List.length_eq_zero_iff] at this
        subst this
        exact .zero
      · exact .app f args hf hz ih
    | some b0 =>
      simp only
      obtain ⟨r, hr, hrw⟩ := List.exists_of_findSome?_eq_some hfs
      exact XGoodN.rewrite hbot hbotz (List.all_eq_true.1 hrhs r hr) hrw ih

end ACUnit

/-! ## The symbol `xorr` with unit `zeroo` -/

-- The statements below keep the instance arguments that proofs give them (`acArgs_xorr` and
-- `mkAC_xorr` take the instances for literals and random values, which they do not use).
set_option linter.unusedSectionVars false

section Defs

variable [Bytes.Def] [Bytes.Has AppF] [Bytes.Has Literal.BytesPart.Functor] [Bytes.Has Random.BytesPart.Functor]

/-- The user exclusive or of the `csf26-ac` copies. -/
def xorrSym : ACSym := { name := "xorr", unit := some "zeroo" }

/-- The elements of an `xorr`-sum (`xorArgs` for `xorr`, `zeroo`). -/
def xorArgsU (b : Bytes) : List Bytes :=
  match b.view? AppF with
  | some x => if x.sym = "xorr" then x.args else if x.sym = "zeroo" ∧ x.args = [] then [] else [b]
  | none => [b]

/-- An `xorr`-sum in normal form (`mkXor` for `xorr`, `zeroo`). -/
def mkXorU (args : List Bytes) : Bytes :=
  match xorCancel ((args.flatMap xorArgsU).mergeSort (fun a b => compare a b != .gt)) with
  | [] => node "zeroo" []
  | [x] => x
  | xs => node "xorr" xs

theorem acArgs_xorr : acArgs xorrSym = xorArgsU :=
  acArgs_eq_xorN (s := xorrSym) rfl

theorem mkAC_xorr : mkAC xorrSym = mkXorU :=
  mkAC_eq_xorN (s := xorrSym) rfl

/-- **`app` of `xorr` is `mkXorU`**, for a signature whose only AC symbol is `xorr`, without the builtin
    exclusive or, multisets and Diffie-Hellman, and with `xorr` at no equation's root. -/
theorem app_xorU {sig : Signature} (hms : sig.multiset = false) (hdh : sig.dh = false)
    (hxor : sig.xor = false) (hac : sig.ac = [xorrSym])
    (hroot : (sig.rules.filterMap Equation.root?).contains "xorr" = false) (args : List Bytes) :
    Tamarin.app sig "xorr" args = mkXorU args :=
  app_acXorN hms hdh hxor hac rfl hroot args

end Defs

section Parity

variable [Bytes.Def] [Bytes.Has AppF]

/-- The canonical list of an exclusive or: the flattened, sorted elements, pairs cancelled. -/
def xorListU (args : List Bytes) : List Bytes :=
  xorCancel ((args.flatMap xorArgsU).mergeSort (fun a b => compare a b != .gt))

theorem xorList_specU (args : List Bytes) :
    (xorListU args).Pairwise (fun a b => compare a b = .lt) ∧
      ∀ x, (xorListU args).count x = (args.flatMap xorArgsU).count x % 2 :=
  xorList_specN (op := "xorr") (z := "zeroo") args

/-- An exclusive or from its canonical list. -/
def ofXorListU : List Bytes → Bytes
  | [] => node "zeroo" []
  | [x] => x
  | xs => node "xorr" xs

theorem mkXor_eq_ofXorListU (args : List Bytes) : mkXorU args = ofXorListU (xorListU args) :=
  mkXor_eq_ofXorListN (op := "xorr") (z := "zeroo") args

/-- **An exclusive or depends only on how often each element occurs, modulo 2.** -/
theorem mkXor_eq_of_parityU {l l' : List Bytes}
    (h : ∀ x, (l.flatMap xorArgsU).count x % 2 = (l'.flatMap xorArgsU).count x % 2) : mkXorU l = mkXorU l' :=
  mkXor_eq_of_parityN (op := "xorr") (z := "zeroo") h

end Parity

/-! ## Normal forms with exclusive or

  `XGoodU b`: every exclusive or in `b` is a flat, strictly sorted sum of at least two elements that
  are neither sums nor `zero`, and `zero` has no arguments. Normal values are good
  (`isNormal_xgoodU`), and for good values a sum's elements are its canonical list
  (`xorArgs_mkXorU`), so equalities of sums follow from counting elements modulo 2. -/

section Good

variable [Bytes.Def] [Bytes.Has AppF]
variable [Bytes.Has Literal.BytesPart.Functor] [Bytes.Has Random.BytesPart.Functor]

/-- A value that is neither a sum nor `zero`: its own only element. -/
def XAtomU (b : Bytes) : Prop := xorArgsU b = [b]

inductive XGoodU : Bytes → Prop
  | atom (b : Bytes) : b.view? AppF = none → XGoodU b
  | app (f : String) (args : List Bytes) : f ≠ "xorr" → f ≠ "zeroo" → (∀ a ∈ args, XGoodU a) → XGoodU (node f args)
  | zero : XGoodU (node "zeroo" [])
  | xor (xs : List Bytes) : 2 ≤ xs.length → xs.Pairwise (fun a b => compare a b = .lt) →
      (∀ a ∈ xs, XGoodU a) → (∀ a ∈ xs, XAtomU a) → XGoodU (node "xorr" xs)

omit [Bytes.Has Literal.BytesPart.Functor] [Bytes.Has Random.BytesPart.Functor] in
/-- **`XGoodU` is `XGoodN` for the symbol `xorr` with unit `zeroo`.** `XGoodU` stays an inductive
    predicate of its own (proofs use its constructors and `cases`); the lemmas about it below are
    those of `XGoodN`. -/
theorem xgoodU_iff {b : Bytes} : XGoodU b ↔ XGoodN "xorr" "zeroo" b := by
  constructor
  · intro h
    induction h with
    | atom b hv => exact .atom b hv
    | app f args hf hz _ ih => exact .app f args hf hz ih
    | zero => exact .zero
    | xor xs hl hs _ hx ih => exact .xor xs hl hs ih hx
  · intro h
    induction h with
    | atom b hv => exact .atom b hv
    | app f args hf hz _ ih => exact .app f args hf hz ih
    | zero => exact .zero
    | xor xs hl hs _ hx ih => exact .xor xs hl hs ih hx

omit [Bytes.Has Literal.BytesPart.Functor] [Bytes.Has Random.BytesPart.Functor] in
/-- `xgoodU_iff` as an equation of predicates, for `rw`. -/
theorem xgoodU_eq : (XGoodU : Bytes → Prop) = XGoodN "xorr" "zeroo" := funext fun _ => propext xgoodU_iff

theorem xorArgs_of_noneU {b : Bytes} (h : b.view? AppF = none) : xorArgsU b = [b] :=
  xorArgs_of_noneN (op := "xorr") (z := "zeroo") h

theorem xorArgs_nodeU {f : String} {args : List Bytes} (hf : f ≠ "xorr") (hz : f ≠ "zeroo") :
    xorArgsU (node f args) = [node f args] :=
  xorArgs_nodeN hf hz

theorem xorArgs_zeroU : xorArgsU (node "zeroo" []) = [] :=
  xorArgs_zeroN (op := "xorr") (z := "zeroo")

theorem xorArgs_xorU (xs : List Bytes) : xorArgsU (node "xorr" xs) = xs :=
  xorArgs_xorN (op := "xorr") (z := "zeroo") xs

theorem XGoodU.args {g : String} {xs : List Bytes} (h : XGoodU (node g xs)) : ∀ a ∈ xs, XGoodU a := by
  rw [xgoodU_eq] at h ⊢
  exact h.args

/-- The elements of a good value are good and not sums. -/
theorem XGoodU.elems {b : Bytes} (h : XGoodU b) : ∀ a ∈ xorArgsU b, XGoodU a ∧ XAtomU a := by
  rw [xgoodU_eq] at h ⊢
  exact h.elems

/-- The elements of a good value are strictly sorted. -/
theorem XGoodU.strict {b : Bytes} (h : XGoodU b) : (xorArgsU b).Pairwise (fun a b => compare a b = .lt) :=
  (xgoodU_iff.1 h).strict

/-- A good value is the sum of its elements. -/
theorem XGoodU.ofXorList {b : Bytes} (h : XGoodU b) : ofXorListU (xorArgsU b) = b :=
  (xgoodU_iff.1 h).ofXorList

theorem xorArgs_ofXorListU {C : List Bytes} (h : ∀ a ∈ C, XAtomU a) : xorArgsU (ofXorListU C) = C :=
  xorArgs_ofXorListN (op := "xorr") (z := "zeroo") h

/-- **The elements of a sum of good values are its canonical list.** -/
theorem xorArgs_mkXorU {l : List Bytes} (h : ∀ a ∈ l, XGoodU a) : xorArgsU (mkXorU l) = xorListU l := by
  rw [xgoodU_eq] at h
  exact xorArgs_mkXorN h

theorem count_xorArgs_mkXorU {l : List Bytes} (h : ∀ a ∈ l, XGoodU a) (x : Bytes) :
    (xorArgsU (mkXorU l)).count x = (l.flatMap xorArgsU).count x % 2 := by
  rw [xgoodU_eq] at h
  exact count_xorArgs_mkXorN h x

/-- A sum of good values is good. -/
theorem mkXor_goodU {l : List Bytes} (h : ∀ a ∈ l, XGoodU a) : XGoodU (mkXorU l) := by
  rw [xgoodU_eq] at h ⊢
  exact mkXor_goodN h

/-- **Two good values are equal iff their elements occur equally often modulo 2.** -/
theorem XGoodU.eq_of_parity {u v : Bytes} (hu : XGoodU u) (hv : XGoodU v)
    (h : ∀ x, (xorArgsU u).count x % 2 = (xorArgsU v).count x % 2) : u = v :=
  (xgoodU_iff.1 hu).eq_of_parity (xgoodU_iff.1 hv) h

/-! ### Normal values are good -/

/-- The right-hand side of an equation is a variable or a constant other than `zero`. -/
def rhsSimpleXU : EquationTerm → Bool
  | .var _ => true
  | .app g [] => g != "xorr" && g != "zeroo"
  | _ => false

theorem matchEquationTerms_xgood_auxU : ∀ (ps : List EquationTerm),
    (∀ p ∈ ps, ∀ {b : Bytes} {s s' : Subst}, matchEquationTerm p b s = some s' → XGoodU b → (∀ q ∈ s, XGoodU q.2) →
      ∀ q ∈ s', XGoodU q.2) →
    ∀ (xs : List Bytes), (∀ x ∈ xs, XGoodU x) → ∀ {s s' : Subst}, matchEquationTerms ps xs s = some s' →
      (∀ q ∈ s, XGoodU q.2) → ∀ q ∈ s', XGoodU q.2 :=
  matchEquationTerms_closed_aux

/-- Matching a pattern against a good value binds good values. -/
theorem matchEquationTerm_xgoodU : ∀ (p : EquationTerm) {b : Bytes} {s s' : Subst}, matchEquationTerm p b s = some s' → XGoodU b →
    (∀ q ∈ s, XGoodU q.2) → ∀ q ∈ s', XGoodU q.2 :=
  matchEquationTerm_closed XGoodU.args

/-- **Normal values are good** (`isNormal_xgood` for `xorr`), for a signature whose only AC symbol is `xorr`,
    without the builtin exclusive or, multisets and Diffie-Hellman, whose `zeroo` is a constant and whose
    equations have variables or other constants as right-hand sides and not `xorr` at the root. -/
theorem isNormal_xgoodU (hd : BytesDisjoint) {sig : Signature} (hms : sig.multiset = false) (hdh : sig.dh = false)
    (hxor : sig.xor = false) (hac : sig.ac = [xorrSym])
    (hroot : (sig.rules.filterMap Equation.root?).contains "xorr" = false)
    (hZ : ∀ n, sig.hasSym "zeroo" n = true → n = 0)
    (hrhs : sig.rules.all (fun r => rhsSimpleXU r.rhs) = true)
    {b : Bytes} (h : IsNormal sig b) : XGoodU b :=
  xgoodU_iff.2 (isNormal_xgoodN hd hms hdh hxor hac (s := xorrSym) rfl hroot hZ hrhs (by decide) (by decide) h)

end Good


/-! ## Sums in proofs

  Lemmas for protocol proofs (design document §14, item 28): a sum is the normalising constructor
  `mkXorU`; counting the elements of a sum modulo 2 shows which values are among them. -/

section Proofs

variable [Bytes.Def] [Bytes.Has AppF]
variable [Bytes.Has Literal.BytesPart.Functor] [Bytes.Has Random.BytesPart.Functor]

/-- The elements of a value that is not an application: itself, once. -/
theorem count_atomU {b : Bytes} (hv : b.view? AppF = none) (x : Bytes) :
    (xorArgsU b).count x = if b = x then 1 else 0 :=
  count_atomN (op := "xorr") (z := "zeroo") hv x

/-- The elements of a sum of two good values. -/
theorem count_xor2U {a b : Bytes} (ha : XGoodU a) (hb : XGoodU b) (x : Bytes) :
    (xorArgsU (mkXorU [a, b])).count x = ((xorArgsU a).count x + (xorArgsU b).count x) % 2 :=
  count_xor2N (xgoodU_iff.1 ha) (xgoodU_iff.1 hb) x

/-- The elements of a sum of two atoms. -/
theorem count_xor2_atomsU {a b : Bytes} (ha : a.view? AppF = none) (hb : b.view? AppF = none) (x : Bytes) :
    (xorArgsU (mkXorU [a, b])).count x = ((if a = x then 1 else 0) + (if b = x then 1 else 0)) % 2 :=
  count_xor2_atomsN (op := "xorr") (z := "zeroo") ha hb x

/-- A sum of two atoms is not an atom. -/
theorem xor2_ne_atomU {a b y : Bytes} (ha : a.view? AppF = none) (hb : b.view? AppF = none)
    (hy : y.view? AppF = none) : mkXorU [a, b] ≠ y :=
  xor2_ne_atomN (op := "xorr") (z := "zeroo") ha hb hy

/-- Sums of two atoms are equal only with the same elements (when one has distinct elements). -/
theorem xor2_eq_xor2U {a b c d : Bytes} (ha : a.view? AppF = none) (hb : b.view? AppF = none)
    (hc : c.view? AppF = none) (hd : d.view? AppF = none) (hcd : c ≠ d)
    (h : mkXorU [a, b] = mkXorU [c, d]) : (a = c ∧ b = d) ∨ (a = d ∧ b = c) :=
  xor2_eq_xor2N (op := "xorr") (z := "zeroo") ha hb hc hd hcd h

/-- The elements of a value that is its own only element (an atom, or an application of a
    symbol other than `xor` and `zero`). -/
theorem count_xatomU {b : Bytes} (h : XAtomU b) (x : Bytes) :
    (xorArgsU b).count x = if b = x then 1 else 0 :=
  count_xatomN (op := "xorr") (z := "zeroo") h x

/-- The elements of a sum of two good values that are their own only elements. -/
theorem count_xor2_xU {a b : Bytes} (ga : XGoodU a) (gb : XGoodU b) (xa : XAtomU a) (xb : XAtomU b) (x : Bytes) :
    (xorArgsU (mkXorU [a, b])).count x = ((if a = x then 1 else 0) + (if b = x then 1 else 0)) % 2 :=
  count_xor2_xN (xgoodU_iff.1 ga) (xgoodU_iff.1 gb) xa xb x

/-- `xor2_eq_xor2U` for good values that are their own only elements. -/
theorem xor2_eq_xor2_xU {a b c d : Bytes} (ga : XGoodU a) (gb : XGoodU b) (gc : XGoodU c) (gd : XGoodU d)
    (xa : XAtomU a) (xb : XAtomU b) (xc : XAtomU c) (xd : XAtomU d) (hcd : c ≠ d)
    (h : mkXorU [a, b] = mkXorU [c, d]) : (a = c ∧ b = d) ∨ (a = d ∧ b = c) :=
  xor2_eq_xor2_xN (xgoodU_iff.1 ga) (xgoodU_iff.1 gb) (xgoodU_iff.1 gc) (xgoodU_iff.1 gd) xa xb xc xd hcd h

/-- `(a ⊕ b) ⊕ c = (b ⊕ c) ⊕ a`, for good values. -/
theorem xor3_permU {a b c : Bytes} (ga : XGoodU a) (gb : XGoodU b) (gc : XGoodU c) :
    mkXorU [mkXorU [a, b], c] = mkXorU [mkXorU [b, c], a] :=
  xor3_permN (xgoodU_iff.1 ga) (xgoodU_iff.1 gb) (xgoodU_iff.1 gc)

/-- `b = (a ⊕ b) ⊕ a`, for good values. -/
theorem xor_cancelU {a b : Bytes} (ga : XGoodU a) (gb : XGoodU b) : b = mkXorU [mkXorU [a, b], a] :=
  xor_cancelN (xgoodU_iff.1 ga) (xgoodU_iff.1 gb)

end Proofs

end Tamarin
