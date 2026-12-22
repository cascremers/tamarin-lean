import TamarinShared.Axioms
/-
  Side conditions of a replay checked by Lean's kernel (design decision D245), instead of by
  `native_decide`, which trusts Lean's compiler besides the kernel (D227).

  `decide +kernel` makes the kernel evaluate a Boolean check. In this Lean version
  (v4.37.0-rc1) the kernel cannot evaluate a function defined by well-founded recursion:
  `WellFounded.fix` is defined with `Classical.choice` (`Init/WF.lean`), so such a function
  never unfolds in the kernel. The checks of a replay meet three such functions:

  * `GTerm.eval` and `GTerm.wellSorted` (recursion through `List.map` and `List.all`);
  * DyLean's equality, order and recursion on `Bytes` (`BareContainer.decEq`,
    `BareContainer.compare`, `Container.rec`, all `termination_by`), which the trace's premise
    checks (`checkPrems`), the normaliser `app`, `Deriv.value` and `TamarinDyLean.ev` use;
  * `List.mergeSort` (the normal forms of multisets, exclusive or and AC symbols).

  This module proves structural implementations of ground-term evaluation, sort
  checking, byte equality and sorting. For trace obligations, `tamarin_trace_check`
  tries kernel decision and then proof-producing reduction. Its reduction rules
  reuse the structural implementations of evaluation, sort checking and byte equality.
  The replay generator audits the resulting theorems with `#tamarin_check_axioms`.
-/
import Lean.Util.CollectAxioms
import TamarinDyLean.Replay.Checks
import TamarinDyLean.Semantics.Naturals
import TamarinDyLean.ProtocolProofs.Multiset

namespace Tamarin

open Semantics

open DY

mutual
/-- `GTerm.wellSorted` by structural recursion, which the kernel evaluates (`decide +kernel`). -/
def GTerm.wellSortedK (sig : Signature) : GTerm → Bool
  | .app f args => sig.hasSym f args.length && GTerm.wellSortedKs sig args
  | .pub _ => true
  | .fresh _ => true
/-- `GTerm.wellSortedK` for all terms of a list. -/
def GTerm.wellSortedKs (sig : Signature) : List GTerm → Bool
  | [] => true
  | a :: as => GTerm.wellSortedK sig a && GTerm.wellSortedKs sig as
end

mutual
theorem GTerm.wellSortedK_eq (sig : Signature) : ∀ t : GTerm, t.wellSortedK sig = t.wellSorted sig
  | .app f args => by
    rw [GTerm.wellSortedK, GTerm.wellSorted, GTerm.wellSortedKs_eq sig args]
  | .pub _ => by simp [GTerm.wellSortedK, GTerm.wellSorted]
  | .fresh _ => by simp [GTerm.wellSortedK, GTerm.wellSorted]
theorem GTerm.wellSortedKs_eq (sig : Signature) :
    ∀ ts : List GTerm, GTerm.wellSortedKs sig ts = ts.all (fun a => GTerm.wellSorted sig a)
  | [] => by simp [GTerm.wellSortedKs]
  | a :: as => by
    rw [GTerm.wellSortedKs, GTerm.wellSortedK_eq sig a, GTerm.wellSortedKs_eq sig as, List.all_cons]
end

section Values

variable [Bytes.Def] [Bytes.Has AppF]
variable [Bytes.Has Literal.BytesPart.Functor] [Bytes.Has Random.BytesPart.Functor]

/-- The value of a well-sorted ground term is a normal form, from the kernel's check of
    `wellSortedK` (`GTerm.isNormal_eval` takes `wellSorted`). -/
theorem GTerm.isNormal_evalK (sig : Signature) (t : GTerm) (h : t.wellSortedK sig = true) :
    IsNormal sig (t.eval sig) :=
  GTerm.isNormal_eval sig t (by rw [← GTerm.wellSortedK_eq]; exact h)

theorem GTerm.eval_pub (sig : Signature) (s : String) :
    (Semantics.Term.pub s : GTerm).eval sig = Tamarin.pub s := by
  simp [Semantics.Term.eval, GTerm.eval]

theorem GTerm.eval_fresh (sig : Signature) (n : Nat) :
    (Semantics.Term.fresh n : GTerm).eval sig = freshValue n := by
  simp [Semantics.Term.eval, GTerm.eval]

/-- The sort of a public variable's value `'s'`. -/
theorem GTerm.isPub_eval_pub (sig : Signature) (s : String) :
    isPub ((Semantics.Term.pub s : GTerm).eval sig) = true := by
  rw [GTerm.eval_pub]; exact isPub_pub s

/-- The sort of a fresh variable's value `~n`. -/
theorem GTerm.isFresh_eval_fresh (sig : Signature) (n : Nat) :
    isFresh ((Semantics.Term.fresh n : GTerm).eval sig) = true := by
  rw [GTerm.eval_fresh]; exact isFresh_freshValue n

/-- With natural numbers, the sort of a public variable's value `'s'`, from the kernel's check
    that `'s'` is not a number (`isPubName (pub s)`, which needs no `GTerm.eval`). -/
theorem GTerm.isPubName_eval_pub (sig : Signature) (s : String) (h : isPubName (Tamarin.pub s) = true) :
    isPubName ((Semantics.Term.pub s : GTerm).eval sig) = true := by
  rw [GTerm.eval_pub]; exact h

/-- The sort of a number variable's value, from the kernel's check of `isNat (pub s)`. -/
theorem GTerm.isNat_eval_pub (sig : Signature) (s : String) (h : isNat (Tamarin.pub s) = true) :
    isNat ((Semantics.Term.pub s : GTerm).eval sig) = true := by
  rw [GTerm.eval_pub]; exact h

end Values

/-! ## An equality of `Bytes` that the kernel evaluates (D246)

  DyLean decides the equality of its containers (`DecidableEq Bytes`) by well-founded recursion
  (`BareContainer.decEq`), which the kernel does not unfold. `bcBeq` is the same
  comparison by structural recursion over the nested inductive `BareContainer` (through `Array`
  and `List`). Measured in a replay module: 3–300 ms in the kernel for messages of a few dozen
  symbols, mostly spent on the public names' strings. -/

namespace KernelBytes

open DY.ALaCarte

variable {CtorId : Type} {ctors : Ctors CtorId} [DecidableEq CtorId] [∀ id, DecidableEq (ctors id).Data]

mutual
/-- Equality of DyLean's bare containers, by structural recursion. -/
def bcBeq : BareContainer ctors → BareContainer ctors → Bool
  | ⟨id1, d1, as1⟩, ⟨id2, d2, as2⟩ =>
    if h : id1 = id2 then decide (h ▸ d1 = d2) && bcBeqA as1 as2 else false
termination_by structural x => x
/-- `bcBeq` on arrays. -/
def bcBeqA : Array (BareContainer ctors) → Array (BareContainer ctors) → Bool
  | ⟨l1⟩, ⟨l2⟩ => bcBeqL l1 l2
termination_by structural x => x
/-- `bcBeq` on lists. -/
def bcBeqL : List (BareContainer ctors) → List (BareContainer ctors) → Bool
  | [], [] => true
  | a :: as, b :: bs => bcBeq a b && bcBeqL as bs
  | _, _ => false
termination_by structural x => x
end

mutual
theorem bcBeq_iff : ∀ a b : BareContainer ctors, bcBeq a b = true ↔ a = b
  | ⟨id1, d1, as1⟩, ⟨id2, d2, as2⟩ => by
    by_cases h : id1 = id2
    · subst h
      have := bcBeqA_iff as1 as2
      simp only [bcBeq, dite_true, Bool.and_eq_true, decide_eq_true_eq, this, BareContainer.mk.injEq,
        heq_eq_eq, true_and]
    · simp only [bcBeq, h, dite_false, Bool.false_eq_true, false_iff]
      intro e; cases e; exact h rfl
termination_by structural a => a
theorem bcBeqA_iff : ∀ a b : Array (BareContainer ctors), bcBeqA a b = true ↔ a = b
  | ⟨l1⟩, ⟨l2⟩ => by
    have := bcBeqL_iff l1 l2
    simp only [bcBeqA, this, Array.mk.injEq]
termination_by structural a => a
theorem bcBeqL_iff : ∀ a b : List (BareContainer ctors), bcBeqL a b = true ↔ a = b
  | [], [] => by simp [bcBeqL]
  | a :: as, b :: bs => by
    have h1 := bcBeq_iff a b
    have h2 := bcBeqL_iff as bs
    simp only [bcBeqL, Bool.and_eq_true, h1, h2, List.cons.injEq]
  | [], _ :: _ => by simp [bcBeqL]
  | _ :: _, [] => by simp [bcBeqL]
termination_by structural a => a
end

end KernelBytes

open KernelBytes DY.ALaCarte in
attribute [local semireducible] DY.Bytes in
/-- Equality of `Bytes` that the kernel evaluates (`Bytes` are DyLean's containers). -/
def Bytes.beqK [Bytes.Def] (a b : Bytes) : Bool :=
  have := RepresentableDecidableEq.ctorIdDecEq (f := Bytes.Functor)
  have := RepresentableDecidableEq.ctorDataDecEq (f := Bytes.Functor)
  bcBeq (a : ContainerFor Bytes.Functor).val (b : ContainerFor Bytes.Functor).val

open KernelBytes DY.ALaCarte in
attribute [local semireducible] DY.Bytes in
theorem Bytes.beqK_iff [Bytes.Def] (a b : Bytes) : Bytes.beqK a b = true ↔ a = b :=
  (@bcBeq_iff _ _ (RepresentableDecidableEq.ctorIdDecEq (f := Bytes.Functor))
    (RepresentableDecidableEq.ctorDataDecEq (f := Bytes.Functor))
    (a : ContainerFor Bytes.Functor).val (b : ContainerFor Bytes.Functor).val).trans Subtype.ext_iff.symm

/-! ## A sort that the kernel evaluates (D246)

  The normal forms of multisets, exclusive or and AC symbols sort their elements with
  `List.mergeSort`, defined by well-founded recursion. `sortK` sorts by insertion, by structural
  recursion, and is proven equal (`sortK_eq`); with DyLean's order evaluable by the kernel
  (D246) it lets the kernel compute these normal forms. -/

section SortK

set_option linter.unusedSectionVars false

variable [Bytes.Def] [Bytes.Has AppF]
variable [Bytes.Has Literal.BytesPart.Functor] [Bytes.Has Random.BytesPart.Functor]

/-- Insertion of `a` into a list sorted by `ule`, by structural recursion. -/
def insK (a : Bytes) : List Bytes → List Bytes
  | [] => [a]
  | b :: l => if ule a b then a :: b :: l else b :: insK a l

/-- Insertion sort by `ule`, by structural recursion, which the kernel evaluates (`List.mergeSort`
    is defined by well-founded recursion). Equal to `mergeSort` (`sortK_eq`). -/
def sortK : List Bytes → List Bytes
  | [] => []
  | a :: l => insK a (sortK l)

theorem insK_perm (a : Bytes) : ∀ l : List Bytes, (insK a l).Perm (a :: l)
  | [] => by simp [insK]
  | b :: l => by
    unfold insK
    split
    · exact List.Perm.refl _
    · exact ((insK_perm a l).cons b).trans (List.Perm.swap a b l)

theorem sortK_perm : ∀ l : List Bytes, (sortK l).Perm l
  | [] => by simp [sortK]
  | a :: l => by
    simp only [sortK]
    exact (insK_perm a _).trans ((sortK_perm l).cons a)

theorem insK_pairwise (a : Bytes) : ∀ l : List Bytes, l.Pairwise (fun x y => ule x y = true) →
    (insK a l).Pairwise (fun x y => ule x y = true)
  | [], _ => by simp [insK]
  | b :: l, h => by
    have hl := List.pairwise_cons.1 h
    unfold insK
    split
    · next hab =>
      refine List.Pairwise.cons ?_ h
      intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · exact hab
      · exact ule_trans _ _ _ hab (hl.1 x hx)
    · next hab =>
      refine List.Pairwise.cons ?_ (insK_pairwise a l hl.2)
      intro x hx
      rcases List.mem_cons.1 ((insK_perm a l).subset hx) with rfl | hx
      · have := ule_total x b
        simp_all
      · exact hl.1 x hx

theorem sortK_pairwise : ∀ l : List Bytes, (sortK l).Pairwise (fun x y => ule x y = true)
  | [] => by simp [sortK]
  | a :: l => insK_pairwise a _ (sortK_pairwise l)

/-- The insertion sort is `mergeSort` (both sort a permutation by a total order). -/
theorem sortK_eq (l : List Bytes) : sortK l = l.mergeSort ule :=
  eq_of_perm_of_pairwise (r := fun a b => ule a b = true) ule_antisymm
    ((sortK_perm l).trans (List.mergeSort_perm l ule).symm) (sortK_pairwise l)
    (List.pairwise_mergeSort ule_trans ule_total l)

end SortK

/-! ## `GTerm.eval` by structural recursion (D246)

  `GTerm.eval` recurses through `List.map`, so Lean defines it by well-founded recursion, which
  the kernel does not unfold. `GTerm.evalK` is the same function by structural recursion
  (`GTerm.evalK_eq`): a replay can give its values with it, so that the kernel computes them
  once `app` is evaluable (D246). -/

section EvalK

variable [Bytes.Def] [Bytes.Has AppF]
variable [Bytes.Has Literal.BytesPart.Functor] [Bytes.Has Random.BytesPart.Functor]

mutual
/-- `GTerm.eval` by structural recursion. -/
def GTerm.evalK (sig : Signature) : GTerm → Bytes
  | .pub s => Tamarin.pub s
  | .fresh n => freshValue n
  | .app f args => Tamarin.app sig f (GTerm.evalKs sig args)
/-- `GTerm.evalK` on a list. -/
def GTerm.evalKs (sig : Signature) : List GTerm → List Bytes
  | [] => []
  | a :: as => GTerm.evalK sig a :: GTerm.evalKs sig as
end

/-- Field notation for `GTerm.evalK`, as `Semantics.Term.eval` for `GTerm.eval`. -/
abbrev Semantics.Term.evalK (sig : Signature) (t : Semantics.Msg Nat String) : Bytes := GTerm.evalK sig t

mutual
theorem GTerm.evalK_eq (sig : Signature) : ∀ t : GTerm, GTerm.evalK sig t = GTerm.eval sig t
  | .pub s => by simp [GTerm.evalK, GTerm.eval]
  | .fresh n => by simp [GTerm.evalK, GTerm.eval]
  | .app f args => by rw [GTerm.evalK, GTerm.eval, GTerm.evalKs_eq sig args]
theorem GTerm.evalKs_eq (sig : Signature) :
    ∀ ts : List GTerm, GTerm.evalKs sig ts = ts.map (GTerm.eval sig)
  | [] => by simp [GTerm.evalKs]
  | a :: as => by rw [GTerm.evalKs, GTerm.evalK_eq sig a, GTerm.evalKs_eq sig as, List.map_cons]
end

end EvalK

/-- Let proof-producing reduction use structural container equality when evaluating
    the original trace checks, including comparisons nested in a formula. -/
@[cbv_eval] theorem KernelBytes.beq_eq {ι : Type} {cs : DY.ALaCarte.Ctors ι}
    [DecidableEq ι] [∀ i, DecidableEq (cs i).Data] (a b : DY.ALaCarte.BareContainer cs) :
    DY.ALaCarte.BareContainer.beq a b = bcBeq a b :=
  Bool.eq_iff_iff.mpr ((DY.ALaCarte.BareContainer.beq_iff a b).trans (bcBeq_iff a b).symm)

attribute [cbv_eval ←] GTerm.evalK_eq GTerm.wellSortedK_eq

/-- Close a decidable trace obligation with a kernel-checked computation. -/
macro "tamarin_trace_check" : tactic =>
  `(tactic| first | decide +kernel | (apply of_decide_eq_true; cbv; done) | (cbv; done))

end Tamarin
