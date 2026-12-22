/-
  User-defined multisets in normal form (design document §14 item 38, D204).

  A user-defined AC symbol without unit (`add/2 [AC]`, possibly with an element destructor
  `unionUD(add(x, y)) = x`; `Tamarin.Semantics.ACSym` with `unit = none`) is normalised by `mkAC` exactly as
  the builtin multiset union is by `mkUnion`: nested sums flattened, elements sorted.
  `TamarinDyLean/ProtocolProofs/SumNormal.lean` has the results of `Multiset.lean` (D71) for a symbol `u`:
  `unionArgsN u` and `mkUnionN u` are `unionArgs` and `mkUnion` with `u` in place of `union`. This
  module ties them to `ACSym`: `acArgs s` and `mkAC s` are `unionArgsN s.name` and `mkUnionN s.name`
  (`acArgs_eq`, `mkAC_eq`). So the proofs of a theory that uses the builtin multiset port to its
  copy with a user multiset: `app sig "add" args` is `mkUnionN "add" args` (`app_acN`), normal forms
  are good (`normal_ugoodN`), and a sum of two normal forms that equals a sum of two non-sums has
  the same elements (`union2_eqN`, in `SumNormal.lean`).
-/
import TamarinDyLean.ProtocolProofs.Multiset
import TamarinDyLean.ProtocolProofs.Labels

namespace Tamarin

open Semantics

open DY

set_option linter.unusedSectionVars false

section UnionN

variable [Bytes.Def] [Bytes.Has AppF]
variable [Bytes.Has Literal.BytesPart.Functor] [Bytes.Has Random.BytesPart.Functor]

/-- A user-defined AC symbol without unit takes the elements of its sums as `unionArgsN`. -/
theorem acArgs_eq {s : ACSym} (hu : s.unit = none) : acArgs s = unionArgsN s.name := by
  funext b
  unfold acArgs unionArgsN
  cases b.view? AppF with
  | none => rfl
  | some x => simp [hu]

/-- **A user-defined AC symbol without unit is normalised as `mkUnionN`.** -/
theorem mkAC_eq {s : ACSym} (hu : s.unit = none) : mkAC s = mkUnionN s.name := by
  funext args
  unfold mkAC mkUnionN
  rw [acArgs_eq hu]
  simp only [hu, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
  generalize (args.flatMap (unionArgsN s.name)).mergeSort (fun a b => compare a b != .gt) = l
  rcases l with _ | ⟨x, _ | ⟨y, l⟩⟩ <;> rfl

/-- No equation rewrites at a symbol that is at no equation's root. -/
theorem findSome?_rewrite_eq_none {sig : Signature} {f : String}
    (hroot : (sig.rules.filterMap Equation.root?).contains f = false) (args : List Bytes) :
    sig.rules.findSome? (fun r => r.rewrite? f args) = none := by
  apply List.findSome?_eq_none_iff.2
  intro r hr
  cases hrw : r.rewrite? f args with
  | none => rfl
  | some b =>
    exfalso
    have := List.mem_filterMap.2 ⟨r, hr, Equation.root?_of_rewrite hrw⟩
    simp only [List.contains_eq_mem, decide_eq_false_iff_not] at hroot
    exact hroot this

/-- **`app` of the user multiset symbol is `mkUnionN`**, for a signature whose only user AC symbol
    is `s` (without unit), without the builtin multiset, Diffie-Hellman and exclusive or, and whose
    equations do not have `s` at the root (the element destructor's equation is not among them). -/
theorem app_acN {sig : Signature} {s : ACSym} (hms : sig.multiset = false) (hdh : sig.dh = false)
    (hxor : sig.xor = false) (hac : sig.ac = [s]) (hu : s.unit = none)
    (hroot : (sig.rules.filterMap Equation.root?).contains s.name = false) (args : List Bytes) :
    Tamarin.app sig s.name args = mkUnionN s.name args := by
  unfold Tamarin.app
  have hfs := findSome?_rewrite_eq_none hroot args
  simp only [hms, hdh, hxor, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hfs, Signature.acSym?, hac,
    List.find?_cons, beq_self_eq_true]
  rw [mkAC_eq hu]

/-- **`app` of the user multiset symbol is `mkUnionN`**, also with exclusive or, Diffie-Hellman or
    bilinear pairing: `s` is none of their symbols. -/
theorem app_acN' {sig : Signature} {s : ACSym} (hms : sig.multiset = false)
    (hdh : Signature.dhSyms.contains s.name = false) (hbp : Signature.bpSyms.contains s.name = false)
    (hx : s.name ≠ "xor") (hac : sig.ac = [s]) (hu : s.unit = none)
    (hroot : (sig.rules.filterMap Equation.root?).contains s.name = false) (args : List Bytes) :
    Tamarin.app sig s.name args = mkUnionN s.name args := by
  unfold Tamarin.app
  have hfs := findSome?_rewrite_eq_none hroot args
  simp only [hms, hdh, hbp, hx, Bool.false_and, Bool.and_false, Bool.false_eq_true, ↓reduceIte, hfs,
    Signature.acSym?, hac, List.find?_cons, beq_self_eq_true, decide_false]
  rw [mkAC_eq hu]

/-- Another symbol than the user multiset's is not an AC symbol of the signature. -/
theorem acSym?_ne {sig : Signature} {s : ACSym} (hac : sig.ac = [s]) {f : String} (hf : f ≠ s.name) :
    sig.acSym? f = none := by
  have hne : (s.name == f) = false := by simp [Ne.symm hf]
  simp only [Signature.acSym?, hac, List.find?_cons, hne, List.find?_nil]

/-- `app` of another symbol than the user multiset's is a rewrite or a node. -/
theorem app_ne_acN {sig : Signature} {s : ACSym} (hms : sig.multiset = false) (hdh : sig.dh = false)
    (hxor : sig.xor = false) (hac : sig.ac = [s]) {f : String} (hf : f ≠ s.name) (args : List Bytes) :
    Tamarin.app sig f args =
      match sig.rules.findSome? (fun r => r.rewrite? f args) with
      | some b => b
      | none => node f args := by
  unfold Tamarin.app
  have hne : (s.name == f) = false := by simp [Ne.symm hf]
  simp only [hms, hdh, hxor, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Signature.acSym?, hac,
    List.find?_cons, hne, List.find?_nil]
  cases sig.rules.findSome? (fun r => r.rewrite? f args) <;> rfl

/-- **Normal forms are good** (`normal_ugood` for a user multiset `s`): their `s`-sums are
    flattened, with at least two elements, for a signature whose only user AC symbol is `s`
    (without unit, of arity at least 2), without the builtin multiset, Diffie-Hellman and exclusive
    or, whose equations have variables or constants as right-hand sides and not `s` at the root. -/
theorem normal_ugoodN (hd : BytesDisjoint) {sig : Signature} {s : ACSym} (hms : sig.multiset = false)
    (hdh : sig.dh = false) (hxor : sig.xor = false) (hac : sig.ac = [s]) (hu : s.unit = none)
    (hroot : (sig.rules.filterMap Equation.root?).contains s.name = false)
    (hU : ∀ n, sig.hasSym s.name n = true → 2 ≤ n)
    (hrhs : sig.rules.all (fun r => rhsSimpleN s.name r.rhs) = true) (hbot : s.name ≠ "⊥")
    {b : Bytes} (h : IsNormal sig b) : UGoodN s.name b := by
  induction h with
  | pub b hb => exact .atom b (view_none_of_pub hd hb)
  | fresh b hb => exact .atom b (view_none_of_fresh hd hb)
  | app f args hs _ ih =>
    by_cases hf : f = s.name
    · subst hf
      rw [app_acN hms hdh hxor hac hu hroot]
      exact mkUnionN_good ih (hU _ hs)
    · rw [app_ne_acN hms hdh hxor hac hf]
      cases hfs : sig.rules.findSome? (fun r => r.rewrite? f args) with
      | none => exact .app f args hf ih
      | some b0 =>
        simp only
        obtain ⟨r, hr, hrw⟩ := List.exists_of_findSome?_eq_some hfs
        exact UGoodN.rewrite hbot (List.all_eq_true.1 hrhs r hr) hrw ih

end UnionN

end Tamarin
