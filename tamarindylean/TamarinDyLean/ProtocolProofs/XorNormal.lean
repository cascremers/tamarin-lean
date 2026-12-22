/-
  Exclusive or on normal forms (design document §14, items 27 and 28), for proofs of xor theories.

  `mkXor` (`Term.lean`) flattens its arguments one level (`xorArgs`), sorts the elements and
  cancels equal neighbours in pairs (`xorCancel`). The result depends only on how often each
  element occurs, modulo 2 (`mkXor_eq_of_parity`): two strictly sorted lists with the same members
  are equal, as for Diffie-Hellman products (`canon_eq`).

  These lemmas do not depend on the names `xor` and `zero`: they are proved in `SumNormal.lean` for
  a symbol `op` with unit `z` (`mkXorN op z`, `XGoodN op z`), and `mkXor` is `mkXorN "xor" "zero"`
  by definition (`mkXor_eq_mkXorN`). Each lemma here, up to `xor_cancel`, is the lemma of
  `SumNormal.lean` with the suffix `N` for these symbols, with the statement written out as proofs
  use it; `ACXorNormal.lean` has the same for a user-defined exclusive or. What is specific to the
  builtin is proved here: `app_xor`, `isNormal_xgood` (how `app` treats `xor`) and the lemmas about
  invariants, publishability and pads (D87) at the end.
-/
import TamarinDyLean.ProtocolProofs.Multiset
import TamarinDyLean.ProtocolProofs.Labels

namespace Tamarin

open Semantics

open DY

section Parity

variable [Bytes.Def] [Bytes.Has AppF]

/-- `xorArgs` is `xorArgsN` for the symbol `xor` with unit `zero`, by definition. -/
theorem xorArgs_eq (b : Bytes) : xorArgs b = xorArgsN "xor" "zero" b := rfl

/-- **`mkXor` is `mkXorN` for the symbol `xor` with unit `zero`**, by definition: the lemmas below are
    those of `SumNormal.lean` for these symbols. -/
theorem mkXor_eq_mkXorN (args : List Bytes) : mkXor args = mkXorN "xor" "zero" args := rfl

/-- The canonical list of an exclusive or: the flattened, sorted elements, pairs cancelled. -/
def xorList (args : List Bytes) : List Bytes :=
  xorCancel ((args.flatMap xorArgs).mergeSort (fun a b => compare a b != .gt))

theorem xorList_spec (args : List Bytes) :
    (xorList args).Pairwise (fun a b => compare a b = .lt) ∧
      ∀ x, (xorList args).count x = (args.flatMap xorArgs).count x % 2 :=
  xorList_specN (op := "xor") (z := "zero") args

/-- An exclusive or from its canonical list. -/
def ofXorList : List Bytes → Bytes
  | [] => node "zero" []
  | [x] => x
  | xs => node "xor" xs

theorem mkXor_eq_ofXorList (args : List Bytes) : mkXor args = ofXorList (xorList args) :=
  mkXor_eq_ofXorListN (op := "xor") (z := "zero") args

/-- **An exclusive or depends only on how often each element occurs, modulo 2.** -/
theorem mkXor_eq_of_parity {l l' : List Bytes}
    (h : ∀ x, (l.flatMap xorArgs).count x % 2 = (l'.flatMap xorArgs).count x % 2) : mkXor l = mkXor l' :=
  mkXor_eq_of_parityN (op := "xor") (z := "zero") h

end Parity

/-! ## Normal forms with exclusive or

  `XGood b`: every exclusive or in `b` is a flat, strictly sorted sum of at least two elements that
  are neither sums nor `zero`, and `zero` has no arguments. Normal values are good
  (`isNormal_xgood`), and for good values a sum's elements are its canonical list
  (`xorArgs_mkXor`), so equalities of sums follow from counting elements modulo 2. -/

section Good

variable [Bytes.Def] [Bytes.Has AppF]
variable [Bytes.Has Literal.BytesPart.Functor] [Bytes.Has Random.BytesPart.Functor]

/-- A value that is neither a sum nor `zero`: its own only element. -/
def XAtom (b : Bytes) : Prop := xorArgs b = [b]

inductive XGood : Bytes → Prop
  | atom (b : Bytes) : b.view? AppF = none → XGood b
  | app (f : String) (args : List Bytes) : f ≠ "xor" → f ≠ "zero" → (∀ a ∈ args, XGood a) → XGood (node f args)
  | zero : XGood (node "zero" [])
  | xor (xs : List Bytes) : 2 ≤ xs.length → xs.Pairwise (fun a b => compare a b = .lt) →
      (∀ a ∈ xs, XGood a) → (∀ a ∈ xs, XAtom a) → XGood (node "xor" xs)

omit [Bytes.Has Literal.BytesPart.Functor] [Bytes.Has Random.BytesPart.Functor] in
/-- **`XGood` is `XGoodN` for the symbol `xor` with unit `zero`.** `XGood` stays an inductive
    predicate of its own (proofs use its constructors and `cases`); the lemmas about it below are
    those of `XGoodN`. -/
theorem xgood_iff {b : Bytes} : XGood b ↔ XGoodN "xor" "zero" b := by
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
/-- `xgood_iff` as an equation of predicates, for `rw`. -/
theorem xgood_eq : (XGood : Bytes → Prop) = XGoodN "xor" "zero" := funext fun _ => propext xgood_iff

theorem xorArgs_of_none {b : Bytes} (h : b.view? AppF = none) : xorArgs b = [b] :=
  xorArgs_of_noneN (op := "xor") (z := "zero") h

theorem xorArgs_node {f : String} {args : List Bytes} (hf : f ≠ "xor") (hz : f ≠ "zero") :
    xorArgs (node f args) = [node f args] :=
  xorArgs_nodeN hf hz

theorem xorArgs_zero : xorArgs (node "zero" []) = [] :=
  xorArgs_zeroN (op := "xor") (z := "zero")

theorem xorArgs_xor (xs : List Bytes) : xorArgs (node "xor" xs) = xs :=
  xorArgs_xorN (op := "xor") (z := "zero") xs

theorem XGood.args {g : String} {xs : List Bytes} (h : XGood (node g xs)) : ∀ a ∈ xs, XGood a := by
  rw [xgood_eq] at h ⊢
  exact h.args

/-- The elements of a good value are good and not sums. -/
theorem XGood.elems {b : Bytes} (h : XGood b) : ∀ a ∈ xorArgs b, XGood a ∧ XAtom a := by
  rw [xgood_eq] at h ⊢
  exact h.elems

/-- The elements of a good value are strictly sorted. -/
theorem XGood.strict {b : Bytes} (h : XGood b) : (xorArgs b).Pairwise (fun a b => compare a b = .lt) :=
  (xgood_iff.1 h).strict

/-- A good value is the sum of its elements. -/
theorem XGood.ofXorList {b : Bytes} (h : XGood b) : ofXorList (xorArgs b) = b :=
  (xgood_iff.1 h).ofXorList

theorem xorArgs_ofXorList {C : List Bytes} (h : ∀ a ∈ C, XAtom a) : xorArgs (ofXorList C) = C :=
  xorArgs_ofXorListN (op := "xor") (z := "zero") h

/-- **The elements of a sum of good values are its canonical list.** -/
theorem xorArgs_mkXor {l : List Bytes} (h : ∀ a ∈ l, XGood a) : xorArgs (mkXor l) = xorList l := by
  rw [xgood_eq] at h
  exact xorArgs_mkXorN h

theorem count_xorArgs_mkXor {l : List Bytes} (h : ∀ a ∈ l, XGood a) (x : Bytes) :
    (xorArgs (mkXor l)).count x = (l.flatMap xorArgs).count x % 2 := by
  rw [xgood_eq] at h
  exact count_xorArgs_mkXorN h x

/-- A sum of good values is good. -/
theorem mkXor_good {l : List Bytes} (h : ∀ a ∈ l, XGood a) : XGood (mkXor l) := by
  rw [xgood_eq] at h ⊢
  exact mkXor_goodN h

/-- **Two good values are equal iff their elements occur equally often modulo 2.** -/
theorem XGood.eq_of_parity {u v : Bytes} (hu : XGood u) (hv : XGood v)
    (h : ∀ x, (xorArgs u).count x % 2 = (xorArgs v).count x % 2) : u = v :=
  (xgood_iff.1 hu).eq_of_parity (xgood_iff.1 hv) h

/-! ### Normal values are good -/

/-- The right-hand side of an equation is a variable or a constant other than `zero`. -/
def rhsSimpleX : EquationTerm → Bool
  | .var _ => true
  | .app g [] => g != "xor" && g != "zero"
  | _ => false

theorem matchEquationTerms_xgood_aux : ∀ (ps : List EquationTerm),
    (∀ p ∈ ps, ∀ {b : Bytes} {s s' : Subst}, matchEquationTerm p b s = some s' → XGood b → (∀ q ∈ s, XGood q.2) →
      ∀ q ∈ s', XGood q.2) →
    ∀ (xs : List Bytes), (∀ x ∈ xs, XGood x) → ∀ {s s' : Subst}, matchEquationTerms ps xs s = some s' →
      (∀ q ∈ s, XGood q.2) → ∀ q ∈ s', XGood q.2 :=
  matchEquationTerms_closed_aux

/-- Matching a pattern against a good value binds good values. -/
theorem matchEquationTerm_xgood : ∀ (p : EquationTerm) {b : Bytes} {s s' : Subst}, matchEquationTerm p b s = some s' → XGood b →
    (∀ q ∈ s, XGood q.2) → ∀ q ∈ s', XGood q.2 :=
  matchEquationTerm_closed XGood.args

/-- **Normal values are good**, for a signature with exclusive or, without multisets and
    Diffie-Hellman, whose `zero` is a constant and whose equations have variables or other
    constants as right-hand sides. -/
theorem isNormal_xgood (hd : BytesDisjoint) {sig : Signature} (hms : sig.multiset = false) (hdh : sig.dh = false)
    (hxor : sig.xor = true) (hZ : ∀ n, sig.hasSym "zero" n = true → n = 0)
    (hrhs : sig.rules.all (fun r => rhsSimpleX r.rhs) = true)
    {b : Bytes} (h : IsNormal sig b) (hac : sig.ac = [] := by rfl) : XGood b := by
  rw [xgood_eq]
  induction h with
  | pub b hb => exact .atom b (view_none_of_pub hd hb)
  | fresh b hb => exact .atom b (view_none_of_fresh hd hb)
  | app f args hs _ ih =>
    unfold Tamarin.app
    simp only [hms, hdh, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    by_cases hf : f = "xor"
    · subst hf
      simp only [hxor, decide_true, Bool.and_self, ↓reduceIte]
      exact mkXor_goodN ih
    simp only [hf, decide_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    cases hfs : sig.rules.findSome? (fun r => r.rewrite? f args) with
    | none =>
      simp only [Signature.acSym?, hac, List.find?_nil]
      by_cases hz : f = "zero"
      · subst hz
        have := hZ _ hs
        rw [List.length_eq_zero_iff] at this
        subst this
        exact .zero
      · exact .app f args hf hz ih
    | some b0 =>
      simp only
      obtain ⟨r, hr, hrw⟩ := List.exists_of_findSome?_eq_some hfs
      exact XGoodN.rewrite (by decide) (by decide) (List.all_eq_true.1 hrhs r hr) hrw ih

end Good


/-! ## Sums in proofs

  Lemmas for protocol proofs (design document §14, item 28): a sum is the normalising constructor
  `mkXor`; its invariant and publishability come from its elements'; counting the elements of a
  sum modulo 2 shows which values are among them. -/

section Proofs

variable [Bytes.Def] [Bytes.Has AppF]
variable [Bytes.Has Literal.BytesPart.Functor] [Bytes.Has Random.BytesPart.Functor]

/-- `xor(args)` is `mkXor args` in a signature with exclusive or. -/
theorem app_xor {sig : Signature} (hxor : sig.xor = true) (args : List Bytes) :
    Tamarin.app sig "xor" args = mkXor args := by
  unfold Tamarin.app
  simp [hxor, Signature.dhSyms]

/-- The elements of a value that is not an application: itself, once. -/
theorem count_atom {b : Bytes} (hv : b.view? AppF = none) (x : Bytes) :
    (xorArgs b).count x = if b = x then 1 else 0 :=
  count_atomN (op := "xor") (z := "zero") hv x

/-- The elements of a sum of two good values. -/
theorem count_xor2 {a b : Bytes} (ha : XGood a) (hb : XGood b) (x : Bytes) :
    (xorArgs (mkXor [a, b])).count x = ((xorArgs a).count x + (xorArgs b).count x) % 2 :=
  count_xor2N (xgood_iff.1 ha) (xgood_iff.1 hb) x

/-- The elements of a sum of two atoms. -/
theorem count_xor2_atoms {a b : Bytes} (ha : a.view? AppF = none) (hb : b.view? AppF = none) (x : Bytes) :
    (xorArgs (mkXor [a, b])).count x = ((if a = x then 1 else 0) + (if b = x then 1 else 0)) % 2 :=
  count_xor2_atomsN (op := "xor") (z := "zero") ha hb x

/-- A sum of two atoms is not an atom. -/
theorem xor2_ne_atom {a b y : Bytes} (ha : a.view? AppF = none) (hb : b.view? AppF = none)
    (hy : y.view? AppF = none) : mkXor [a, b] ≠ y :=
  xor2_ne_atomN (op := "xor") (z := "zero") ha hb hy

/-- Sums of two atoms are equal only with the same elements (when one has distinct elements). -/
theorem xor2_eq_xor2 {a b c d : Bytes} (ha : a.view? AppF = none) (hb : b.view? AppF = none)
    (hc : c.view? AppF = none) (hd : d.view? AppF = none) (hcd : c ≠ d)
    (h : mkXor [a, b] = mkXor [c, d]) : (a = c ∧ b = d) ∨ (a = d ∧ b = c) :=
  xor2_eq_xor2N (op := "xor") (z := "zero") ha hb hc hd hcd h

/-- The elements of a value that is its own only element (an atom, or an application of a
    symbol other than `xor` and `zero`). -/
theorem count_xatom {b : Bytes} (h : XAtom b) (x : Bytes) :
    (xorArgs b).count x = if b = x then 1 else 0 :=
  count_xatomN (op := "xor") (z := "zero") h x

/-- The elements of a sum of two good values that are their own only elements. -/
theorem count_xor2_x {a b : Bytes} (ga : XGood a) (gb : XGood b) (xa : XAtom a) (xb : XAtom b) (x : Bytes) :
    (xorArgs (mkXor [a, b])).count x = ((if a = x then 1 else 0) + (if b = x then 1 else 0)) % 2 :=
  count_xor2_xN (xgood_iff.1 ga) (xgood_iff.1 gb) xa xb x

/-- `xor2_eq_xor2` for good values that are their own only elements. -/
theorem xor2_eq_xor2_x {a b c d : Bytes} (ga : XGood a) (gb : XGood b) (gc : XGood c) (gd : XGood d)
    (xa : XAtom a) (xb : XAtom b) (xc : XAtom c) (xd : XAtom d) (hcd : c ≠ d)
    (h : mkXor [a, b] = mkXor [c, d]) : (a = c ∧ b = d) ∨ (a = d ∧ b = c) :=
  xor2_eq_xor2_xN (xgood_iff.1 ga) (xgood_iff.1 gb) (xgood_iff.1 gc) (xgood_iff.1 gd) xa xb xc xd hcd h

/-- `(a ⊕ b) ⊕ c = (b ⊕ c) ⊕ a`, for good values. -/
theorem xor3_perm {a b c : Bytes} (ga : XGood a) (gb : XGood b) (gc : XGood c) :
    mkXor [mkXor [a, b], c] = mkXor [mkXor [b, c], a] :=
  xor3_permN (xgood_iff.1 ga) (xgood_iff.1 gb) (xgood_iff.1 gc)

/-- `b = (a ⊕ b) ⊕ a`, for good values. -/
theorem xor_cancel {a b : Bytes} (ga : XGood a) (gb : XGood b) : b = mkXor [mkXor [a, b], a] :=
  xor_cancelN (xgood_iff.1 ga) (xgood_iff.1 gb)

variable [ExecTrace.Def] [ProofTrace.Def] [AppPreds] [AppRoles]
variable [Bytes.Invariants.Def] [Bytes.Invariants.Has App.invariants] [Bytes.Invariants.Lawful]

/-- The elements of a value with the invariant, read as an exclusive or, have it
    (`xorArgs_Invariant'` of `Labels.lean`). -/
theorem xorArgs_Invariant {tr : ProofTrace} {b : Bytes} (h : b.Invariant tr) :
    ∀ a ∈ xorArgs b, a.Invariant tr :=
  xorArgs_Invariant' h

/-- **A sum of values with the invariant has the invariant.** -/
theorem PadSumLaws.invariant {op z : String} (spec : PadSumLaws op z) {tr : ProofTrace} {args : List Bytes} (h : ∀ a ∈ args, a.Invariant tr) :
    (mkXorN op z args).Invariant tr := by
  have hel : ∀ a ∈ xorCancel ((args.flatMap (xorArgsN op z)).mergeSort (fun a b => compare a b != .gt)),
      a.Invariant tr := by
    intro a ha
    have ha := mem_of_mem_xorCancel ha
    rw [List.mem_mergeSort] at ha
    obtain ⟨b, hb, hab⟩ := List.mem_flatMap.1 ha
    exact spec.componentInvariant (h b hb) a hab
  unfold mkXorN
  generalize xorCancel ((args.flatMap (xorArgsN op z)).mergeSort (fun a b => compare a b != .gt)) = l at hel ⊢
  match l, hel with
  | [], _ => exact (node_publishable (by simp) spec.unitPublic).1
  | [x], hel => exact hel x (by simp)
  | x :: y :: t, hel => exact (spec.nodeInvariant _ _).2 hel

theorem mkXor_Invariant {tr : ProofTrace} {args : List Bytes} (h : ∀ a ∈ args, a.Invariant tr) :
    (mkXor args).Invariant tr :=
  builtinPadSum.invariant h

/-- An element that occurs an odd number of times in a publishable sum is publishable, when no usage is a
    pad's (the default; design document §16, D87). -/
theorem pub_of_count {tr : ProofTrace} {v x : Bytes} (hv : v.Publishable tr)
    (h : (xorArgs v).count x % 2 = 1) (hnp : ∀ u, AppPreds.padOf u = none := by intro _; rfl) :
    x.Publishable tr :=
  xorArgs_publishable hv x (List.count_pos_iff.1 (by omega)) hnp

/-- An element that is not a pad and occurs in a publishable sum is publishable (D87). -/
theorem pub_of_count_np {tr : ProofTrace} {v x : Bytes} (hv : v.Publishable tr)
    (h : (xorArgs v).count x % 2 = 1) (hnp : ∀ grp, ¬ padIn tr (·.label tr) grp x) : x.Publishable tr :=
  xorArgs_publishable_np hv x (List.count_pos_iff.1 (by omega)) hnp

/-- The parity of a group's pads in a sum of good values is their parity in the arguments' elements
    (D87). -/
theorem padCount_mkXor {tr : ProofTrace} {g : Bytes → Label} {grp : Bytes} {l : List Bytes}
    (h : ∀ a ∈ l, XGood a) :
    padCount tr g grp (xorArgs (mkXor l)) % 2 = padCount tr g grp (l.flatMap xorArgs) % 2 := by
  unfold padCount
  rw [xorArgs_mkXor h, xorList, countP_xorCancel, (List.mergeSort_perm _ _).countP_eq]

/-- **A sum with an odd number of pads of a group, when the group's label is never corrupt, is not
    publishable** (D87). -/
theorem not_pub_of_padCount {tr : ProofTrace} {v grp : Bytes}
    (h : padCount tr (·.label tr) grp (xorArgs v) % 2 = 1)
    (hs : ¬ (AppPreds.padLabel grp).IsCorrupt tr.erase) : ¬ v.Publishable tr :=
  fun hv => hs (pad_odd_corrupt hv h tr.erase (Trace.le_refl _))

end Proofs

end Tamarin
