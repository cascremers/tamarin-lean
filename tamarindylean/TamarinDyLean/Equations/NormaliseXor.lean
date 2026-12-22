import TamarinShared.EquationList
/-
  The normaliser decides the equational theory of the built-in `xor`, alone or together with
  the built-in `multiset`.

  Tamarin's built-in `xor` adds the function symbol `XOR` (`xor`, also written `⊕`) and the
  constant `zero`. Its equations, as the book states them (`Semantics.xorEqs`,
  `Tamarin/Semantics/BuiltinEquationalTheories.lean`), are associativity and commutativity of `XOR` and

    `xor(x, zero) = x`,   `xor(x, x) = zero`.

  `app` (`Semantics/Term.lean`) normalises an exclusive-or with `mkXor`: nested sums are
  flattened, `zero` contributes no element, the elements are sorted, and equal elements cancel
  in pairs; no element left gives `zero`, and one element gives the element itself. This file
  proves (`val_eq_iff_eqE_xor`, and `eval_eq_iff_eqE_xor` for `GTerm`)

    `t.val sig fv pv = u.val sig fv pv ↔ EqE sig.equations t u`

  for messages `t`, `u` whose sums have two arguments (`Semantics.Term.SumBinary`; every message built
  from the signature is one, `Semantics.Msg.Built.sumBinary`). Here `sig.equations` are the equations
  of the signature as the book states them: the theory's own equations, those of `xor` and, with
  the built-in `multiset`, associativity and commutativity of `union`. The hypotheses are those
  of `val_eq_iff_eqE_ms` (`NormaliseMultiset.lean`): no Diffie-Hellman and no user-defined AC
  symbols; subterm-convergent equations that are confluent as rewriting on terms; and, in place
  of `Signature.unionFree`, the equations mention none of `union`, `xor` and `zero`
  (`Signature.xorFree`, decidable). The direction from right to left holds for all messages
  (`val_respects_xor`).
  The model normalises with the rules of the signature, which may include derived rules, and
  `sig.equations` has the theory's equations without them. The theorem therefore asks that the
  derived rules follow from the equations (`Signature.derivedFollow`,
  `Equations/DerivedRules.lean`), which holds by evaluation for a signature without derived
  rules.

  Sum symbols. The proof does not depend on the names `xor` and `zero`. We call a function
  symbol a *sum symbol* when the model keeps its applications flattened and sorted; a sum symbol
  may have a unit, and then equal elements cancel. The model has one normal form for all of
  them: `mkAC`, of which `mkUnion` (no unit) and `mkXor` (unit `zero`) are instances. We prove
  the theorem for a list `S` of sum symbols (`val_eq_iff_eqE_sums`), given that `app` normalises
  them as sums and treats every other symbol by rewriting at the root (`SumModel`), and
  instantiate it with `XOR` and, with multisets, `+` (`Signature.sums`). A sum may have sums of
  another symbol as elements, as in `(a XOR b) + c`. The user-defined AC symbols of a signature
  are sum symbols too, and the theorem holds with them (`val_eq_iff_eqE_ac`).

  The proof follows `NormaliseMultiset.lean`.
  1. Canonical messages (`Canonical`): every sum is a right-nested chain `f(x1, f(x2, …))`
     (`nest`) of at least two elements, none of which is a sum of `f` or its unit, and the
     values of the elements increase, strictly if `f` has a unit (so the elements are pairwise
     distinct). `embedS` is the value of a message without normalisation, except that sums
     are flattened. On canonical messages `embedS` is injective (`Canonical.embedS_inj`).
  2. Every message `t` has a canonical, irreducible message `m` with `t.val = m.embedS`; if `t`
     is binary, `m` is binary and `t` equals `m` modulo the equations (`exists_canonical`). For
     a sum, the elements of the arguments are sorted by their values (by associativity and
     commutativity) and, with a unit `e`, equal neighbours are cancelled (by `f(x, x) = e` and
     `f(x, e) = x`); the rest is the normaliser `nf` of `Normalise.lean`. So equal values give
     equal `m`, and equal messages modulo the equations.
  3. Each instance of an equation has equal values on both sides (`val_respects_sums`): for the
     equations of a sum symbol by the algebra of `mkAC` on sums in normal form (`mkAC_assoc`,
     `mkAC_comm`, `mkAC_unit`, `mkAC_self`); for an equation of the theory by confluence, as in
     `NormaliseMultiset.lean`.
  4. A canonical irreducible message is its own value (`Canonical.val_eq`). Hence a value that
     is an application can be taken apart: its arguments are values of messages
     (`val_node_inv`, `val_sum_inv`).
-/
import TamarinDyLean.Equations.NormaliseMultiset
import TamarinDyLean.Equations.DerivedRules

set_option linter.unusedSectionVars false

namespace Tamarin

open Semantics

open DY

variable {FN PN : Type} [DecidableEq FN] [DecidableEq PN]

/-! ## Sum symbols and their equations

  A *sum symbol* is a function symbol that the model keeps in normal form by flattening and
  sorting: the multiset union `+`, exclusive-or `XOR`, and the user-defined symbols with the
  attribute `[AC]`. We describe a sum symbol by the data that the model uses for user-defined
  symbols (`ACSym`): its name and, if it has one, its unit. A sum symbol with a unit has the
  equations of an exclusive-or. -/

/-- The multiset union `+` (`union`), a sum symbol without a unit. -/
def unionSym : ACSym := { name := "union" }

/-- Exclusive-or `XOR` (`xor`), a sum symbol with the unit `zero`. -/
def xorSym : ACSym := { name := "xor", unit := some "zero" }

/-- The sum symbols of the algorithmic built-ins `multiset` and `xor` of a signature. -/
def Semantics.Signature.sums (sig : Signature) : List ACSym :=
  (if sig.multiset then [unionSym] else []) ++ (if sig.xor then [xorSym] else [])


theorem xorSym_eqs : xorSym.eqs = Semantics.acEqs "xor" ++ Semantics.xorRewriteRules := rfl

theorem unionSym_eqs : unionSym.eqs = Semantics.multisetEqs := rfl

/-- The sum symbol with the name `f`, if there is one. -/
def sumOf (S : List ACSym) (f : String) : Option ACSym := S.find? (·.name == f)

theorem sumOf_some {S : List ACSym} {f : String} {s : ACSym} (h : sumOf S f = some s) :
    s ∈ S ∧ s.name = f := by
  unfold sumOf at h
  exact ⟨List.mem_of_find?_eq_some h, by simpa using List.find?_some h⟩

theorem sumOf_none {S : List ACSym} {f : String} : sumOf S f = none ↔ ∀ s ∈ S, s.name ≠ f := by
  unfold sumOf
  simp [List.find?_eq_none]

/-- The sum symbols have distinct names, and no unit is the name of a sum symbol. (Neither is
    `⊥`, which stands for an unbound variable of an equation in the model, `instEquationTerm`.) -/
structure SumSyms (S : List ACSym) : Prop where
  name_inj : ∀ s ∈ S, ∀ s' ∈ S, s.name = s'.name → s = s'
  unit_ne : ∀ s ∈ S, ∀ s' ∈ S, s.unit ≠ some s'.name
  bot_ne : ∀ s ∈ S, s.name ≠ "⊥"

theorem SumSyms.sumOf_name {S : List ACSym} (hS : SumSyms S) {s : ACSym} (hs : s ∈ S) :
    sumOf S s.name = some s := by
  cases h : sumOf S s.name with
  | none => exact absurd rfl (sumOf_none.1 h s hs)
  | some s' =>
    obtain ⟨hs', hn⟩ := sumOf_some h
    rw [hS.name_inj s' hs' s hs hn]

theorem SumSyms.sumOf_unit {S : List ACSym} (hS : SumSyms S) {s : ACSym} (hs : s ∈ S) {e : String}
    (he : s.unit = some e) : sumOf S e = none :=
  sumOf_none.2 fun s' hs' h => hS.unit_ne s hs s' hs' (by rw [he, h])

/-! ## Equations that do not mention given symbols -/

mutual
/-- The term mentions none of the function symbols `N`. -/
def Semantics.EquationTerm.avoids (N : List String) : EquationTerm → Bool
  | .var _ => true
  | .app g ps => !N.contains g && EquationTerm.avoidsList N ps
/-- The terms mention none of the function symbols `N`. -/
def Semantics.EquationTerm.avoidsList (N : List String) : List EquationTerm → Bool
  | [] => true
  | p :: ps => p.avoids N && EquationTerm.avoidsList N ps
end

theorem Semantics.EquationTerm.avoidsList_spec {N : List String} {ps : List EquationTerm} (h : EquationTerm.avoidsList N ps = true) :
    ∀ p ∈ ps, p.avoids N = true := by
  induction ps with
  | nil => simp
  | cons q qs ih =>
    simp only [EquationTerm.avoidsList, Bool.and_eq_true] at h
    intro p hp
    rcases List.mem_cons.1 hp with rfl | hp
    · exact h.1
    · exact ih h.2 p hp

theorem Semantics.EquationTerm.avoids_app {N : List String} {g : String} {ps : List EquationTerm}
    (h : EquationTerm.avoids N (.app g ps) = true) : g ∉ N ∧ ∀ p ∈ ps, p.avoids N = true := by
  simp only [EquationTerm.avoids, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem,
    decide_eq_false_iff_not] at h
  exact ⟨h.1, EquationTerm.avoidsList_spec h.2⟩

mutual
theorem Semantics.EquationTerm.avoids_mono {N N' : List String} (hN : ∀ f ∈ N', f ∈ N) :
    ∀ p : EquationTerm, p.avoids N = true → p.avoids N' = true
  | .var _, _ => rfl
  | .app g ps, h => by
    simp only [EquationTerm.avoids, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem,
      decide_eq_false_iff_not] at h ⊢
    exact ⟨fun hg => h.1 (hN g hg), EquationTerm.avoidsList_mono hN ps h.2⟩
theorem Semantics.EquationTerm.avoidsList_mono {N N' : List String} (hN : ∀ f ∈ N', f ∈ N) :
    ∀ ps : List EquationTerm, EquationTerm.avoidsList N ps = true → EquationTerm.avoidsList N' ps = true
  | [], _ => rfl
  | p :: ps, h => by
    simp only [EquationTerm.avoidsList, Bool.and_eq_true] at h ⊢
    exact ⟨EquationTerm.avoids_mono hN p h.1, EquationTerm.avoidsList_mono hN ps h.2⟩
end

/-- The names of the sum symbols. -/
def sumNames (S : List ACSym) : List String := S.map (·.name)

theorem sumOf_none_of_not_mem {S : List ACSym} {f : String} (h : f ∉ sumNames S) : sumOf S f = none :=
  sumOf_none.2 fun s hs hf => h (List.mem_map.2 ⟨s, hs, hf⟩)

/-! ## Messages: sums with two arguments, chains of elements -/

/-- The message is an application of the sum symbol `s`. -/
def Semantics.Term.isSum (s : ACSym) : Semantics.Msg FN PN → Bool
  | .app f _ => f == s.name
  | _ => false

/-- The message is the unit of the sum symbol `s`. -/
def Semantics.Term.isUnit (s : ACSym) : Semantics.Msg FN PN → Bool
  | .app f [] => decide (s.unit = some f)
  | _ => false

/-- The message can be an element of an `s`-sum in normal form: it is neither an `s`-sum nor
    the unit of `s`. -/
def Semantics.Term.IsElem (s : ACSym) (m : Semantics.Msg FN PN) : Prop := m.isSum s = false ∧ m.isUnit s = false

/-- Every application of a sum symbol has two arguments, as the sums that Tamarin writes
    (`a + b`, `a XOR b`). -/
inductive Semantics.Term.SumBinary (S : List ACSym) : Semantics.Msg FN PN → Prop
  | fresh (n : FN) : SumBinary S (.fresh n)
  | pub (p : PN) : SumBinary S (.pub p)
  | app (f : String) (args : List (Semantics.Msg FN PN)) : (∀ s ∈ S, s.name = f → args.length = 2) →
      (∀ a ∈ args, SumBinary S a) → SumBinary S (.app f args)

/-- The `s`-sum of a list, nested to the right: `f(x1, f(x2, … xn))`. The sum of one element is
    the element. The sum of no element is the unit of `s`; if `s` has no unit, it is the
    application `f()`, which no binary message contains. -/
def nest (s : ACSym) : List (Semantics.Msg FN PN) → Semantics.Msg FN PN
  | [] => match s.unit with
    | some e => .app e []
    | none => .app s.name []
  | [x] => x
  | x :: y :: r => .app s.name [x, nest s (y :: r)]

/-- The elements of a right-nested `s`-sum (the inverse of `nest s` on lists of elements). -/
def nestElems (s : ACSym) : Semantics.Msg FN PN → List (Semantics.Msg FN PN)
  | .app f [x, y] => if f = s.name then x :: nestElems s y else [.app f [x, y]]
  | .app f [] => if f = s.name ∨ s.unit = some f then [] else [.app f []]
  | m => [m]

theorem nest_cons (s : ACSym) {x : Semantics.Msg FN PN} {l : List (Semantics.Msg FN PN)} (h : l ≠ []) :
    nest s (x :: l) = .app s.name [x, nest s l] := by
  rcases l with _ | ⟨y, r⟩
  · exact absurd rfl h
  · rfl

theorem nestElems_of_isElem {s : ACSym} {m : Semantics.Msg FN PN} (h : m.IsElem s) : nestElems s m = [m] := by
  obtain ⟨h1, h2⟩ := h
  match m with
  | .fresh _ => rfl
  | .pub _ => rfl
  | .app f [] =>
    simp only [Semantics.Term.isSum, beq_eq_false_iff_ne] at h1
    simp only [Semantics.Term.isUnit, decide_eq_false_iff_not] at h2
    simp [nestElems, h1, h2]
  | .app f [x, y] =>
    simp only [Semantics.Term.isSum, beq_eq_false_iff_ne] at h1
    simp [nestElems, h1]
  | .app f [x] => simp [nestElems]
  | .app f (x :: y :: z :: r) => simp [nestElems]

theorem nestElems_nest {s : ACSym} : ∀ {L : List (Semantics.Msg FN PN)}, (∀ x ∈ L, x.IsElem s) →
    nestElems s (nest s L) = L
  | [], _ => by
    cases hu : s.unit <;> simp [nest, nestElems, hu]
  | [x], h => by simp only [nest]; exact nestElems_of_isElem (h x (by simp))
  | x :: y :: r, h => by
    simp only [nest, nestElems, ite_true]
    rw [nestElems_nest (L := y :: r) (fun z hz => h z (List.mem_cons_of_mem _ hz))]

theorem sub_of_mem_nestElems {s : ACSym} : ∀ {m x : Semantics.Msg FN PN}, x ∈ nestElems s m → Sub x m
  | .fresh n, x, h => by simp [nestElems] at h; subst h; exact .refl _
  | .pub p, x, h => by simp [nestElems] at h; subst h; exact .refl _
  | .app f [], x, h => by
    by_cases hf : f = s.name ∨ s.unit = some f
    · simp [nestElems, hf] at h
    · simp [nestElems, hf] at h; subst h; exact .refl _
  | .app f [a, y], x, h => by
    by_cases hf : f = s.name
    · simp only [nestElems, hf, ite_true, List.mem_cons] at h
      rcases h with rfl | h
      · exact .arg (by simp) (.refl _)
      · exact .arg (by simp) (sub_of_mem_nestElems h)
    · simp [nestElems, hf] at h; subst h; exact .refl _
  | .app f [a], x, h => by simp [nestElems] at h; subst h; exact .refl _
  | .app f (a :: b :: c :: r), x, h => by simp [nestElems] at h; subst h; exact .refl _

theorem Semantics.Term.SumBinary.sub {S : List ACSym} {u t : Semantics.Msg FN PN} (hs : Sub u t)
    (h : t.SumBinary S) : u.SumBinary S := by
  induction hs with
  | refl => exact h
  | arg ha _ ih =>
    cases h with
    | app _ _ _ hargs => exact ih (hargs _ ha)

/-- A binary message has an element, as far as a sum symbol without a unit is concerned. -/
theorem Semantics.Term.SumBinary.nestElems_ne_nil {S : List ACSym} {s : ACSym} (hs : s ∈ S) (hu : s.unit = none)
    {m : Semantics.Msg FN PN} (h : m.SumBinary S) : nestElems s m ≠ [] := by
  match m, h with
  | .fresh _, _ => simp [nestElems]
  | .pub _, _ => simp [nestElems]
  | .app f [], .app _ _ hl _ =>
    by_cases hf : f = s.name
    · have := hl s hs hf.symm
      simp at this
    · simp [nestElems, hf, hu]
  | .app f [x, y], _ => by_cases hf : f = s.name <;> simp [nestElems, hf]
  | .app f [x], _ => simp [nestElems]
  | .app f (x :: y :: z :: r), _ => simp [nestElems]

/-- The sum of binary messages is binary. -/
theorem sumBinary_nest {S : List ACSym} (hS : SumSyms S) {s : ACSym} (hs : s ∈ S) :
    ∀ {L : List (Semantics.Msg FN PN)}, (s.unit = none → L ≠ []) → (∀ x ∈ L, x.SumBinary S) →
      (nest s L).SumBinary S
  | [], h, _ => by
    cases hu : s.unit with
    | none => exact absurd rfl (h hu)
    | some e =>
      simp only [nest, hu]
      exact .app _ _ (fun s' hs' hn => absurd (by rw [hu, hn]) (hS.unit_ne s hs s' hs')) (by simp)
  | [x], _, h => h x (by simp)
  | x :: y :: r, _, h => by
    simp only [nest]
    refine .app _ _ (fun _ _ _ => rfl) ?_
    intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · exact h a (by simp)
    · exact sumBinary_nest hS hs (by simp) (fun z hz => h z (List.mem_cons_of_mem _ hz))

/-! ## Sums of values

  The model computes the normal form of a sum with `mkAC` (`mkUnion` and `mkXor` are instances):
  the elements of the arguments are collected (`acArgs`), sorted and, if the sum symbol has a
  unit, cancelled in pairs (`ACSym.norm`); the result is the sum of the remaining elements
  (`ACSym.ofElems`). -/

section Algebra

variable [Bytes.Def] [Bytes.Has AppF]
variable [Bytes.Has Literal.BytesPart.Functor] [Bytes.Has Random.BytesPart.Functor]

/-- The order of the elements of an `s`-sum in normal form: increasing, and strictly increasing
    if `s` has a unit, since equal elements then cancel. -/
def Semantics.ACSym.Ordered (s : ACSym) (l : List Bytes) : Prop :=
  if s.unit.isSome then l.Pairwise (fun a b => compare a b = .lt)
  else l.Pairwise (fun a b => ule a b = true)

/-- The elements of an `s`-sum in normal form, from any list of its elements: sorted and, if
    `s` has a unit, equal elements cancelled in pairs. -/
def Semantics.ACSym.norm (s : ACSym) (l : List Bytes) : List Bytes :=
  if s.unit.isSome then xorCancel (l.mergeSort ule) else l.mergeSort ule

/-- The `s`-sum of a list of elements: the unit for no element (if `s` has one), the element
    for one, and the application of `s` otherwise. -/
def Semantics.ACSym.ofElems (s : ACSym) (l : List Bytes) : Bytes :=
  match l, s.unit with
  | [], some e => node e []
  | [x], _ => x
  | xs, _ => node s.name xs

/-- The normal form of a sum is the sum of the normalised elements of its arguments. -/
theorem mkAC_eq_ofElems (s : ACSym) (args : List Bytes) :
    mkAC s args = s.ofElems (s.norm (args.flatMap (acArgs s))) := rfl

theorem Semantics.ACSym.mem_norm {s : ACSym} {l : List Bytes} {x : Bytes} (h : x ∈ s.norm l) : x ∈ l := by
  unfold ACSym.norm at h
  split at h
  · exact List.mem_mergeSort.1 (mem_of_mem_xorCancel h)
  · exact List.mem_mergeSort.1 h

theorem Semantics.ACSym.norm_ordered (s : ACSym) (l : List Bytes) : s.Ordered (s.norm l) := by
  unfold ACSym.Ordered ACSym.norm
  split
  · exact (xorCancel_spec (pairwise_xle_mergeSort l)).1
  · exact List.pairwise_mergeSort ule_trans ule_total l

theorem pairwise_ule_of_lt {l : List Bytes} (h : l.Pairwise (fun a b => compare a b = .lt)) :
    l.Pairwise (fun a b => ule a b = true) :=
  h.imp (fun hab => by simp [ule, hab])

/-- Sorting a sorted list does not change it. -/
theorem mergeSort_of_pairwise_ule {l : List Bytes} (h : l.Pairwise (fun a b => ule a b = true)) :
    l.mergeSort ule = l :=
  eq_of_perm_of_pairwise (r := fun a b => ule a b = true) ule_antisymm (List.mergeSort_perm l ule)
    (List.pairwise_mergeSort ule_trans ule_total l) h

/-- A strictly increasing list has no pair to cancel. -/
theorem xorCancel_of_pairwise_lt {l : List Bytes} (h : l.Pairwise (fun a b => compare a b = .lt)) :
    xorCancel l = l := by
  obtain ⟨h1, h2⟩ := xorCancel_spec (pairwise_ule_of_lt h)
  refine eq_of_strict_count h1 h fun x => ?_
  have := count_le_one_of_strict h x
  rw [h2]; omega

theorem Semantics.ACSym.norm_of_ordered {s : ACSym} {l : List Bytes} (h : s.Ordered l) : s.norm l = l := by
  by_cases hu : s.unit.isSome = true
  · simp only [ACSym.Ordered, hu, ↓reduceIte] at h
    simp only [ACSym.norm, hu, ↓reduceIte]
    rw [mergeSort_of_pairwise_ule (pairwise_ule_of_lt h), xorCancel_of_pairwise_lt h]
  · simp only [ACSym.Ordered, hu, Bool.false_eq_true, ↓reduceIte] at h
    simp only [ACSym.norm, hu, Bool.false_eq_true, ↓reduceIte]
    exact mergeSort_of_pairwise_ule h

/-- Cancelling the pairs of a sorted list depends only on how often each element occurs,
    modulo 2. -/
theorem xorCancel_sort_congr {l l' : List Bytes} (h : ∀ x, l.count x % 2 = l'.count x % 2) :
    xorCancel (l.mergeSort ule) = xorCancel (l'.mergeSort ule) := by
  obtain ⟨h1, h2⟩ := xorCancel_spec (pairwise_xle_mergeSort l)
  obtain ⟨h1', h2'⟩ := xorCancel_spec (pairwise_xle_mergeSort l')
  refine eq_of_strict_count h1 h1' fun x => ?_
  rw [h2, h2', (List.mergeSort_perm l _).count_eq, (List.mergeSort_perm l' _).count_eq, h]

theorem Semantics.ACSym.norm_perm {s : ACSym} {l l' : List Bytes} (h : l.Perm l') : s.norm l = s.norm l' := by
  unfold ACSym.norm
  rw [mergeSort_perm_eq h]

theorem Semantics.ACSym.norm_append_norm (s : ACSym) (A B : List Bytes) :
    s.norm (A ++ s.norm B) = s.norm (A ++ B) := by
  by_cases hu : s.unit.isSome = true
  · simp only [ACSym.norm, hu, ↓reduceIte]
    refine xorCancel_sort_congr fun x => ?_
    rw [List.count_append, List.count_append, (xorCancel_spec (pairwise_xle_mergeSort B)).2,
      (List.mergeSort_perm B _).count_eq]
    omega
  · simp only [ACSym.norm, hu, Bool.false_eq_true, ↓reduceIte]
    exact mergeSort_perm_eq ((List.mergeSort_perm B ule).append_left A)

theorem Semantics.ACSym.norm_norm_append (s : ACSym) (A B : List Bytes) :
    s.norm (s.norm A ++ B) = s.norm (A ++ B) := by
  rw [ACSym.norm_perm List.perm_append_comm, ACSym.norm_append_norm, ACSym.norm_perm List.perm_append_comm]

theorem acArgs_of_none {s : ACSym} {b : Bytes} (h : b.view? AppF = none) : acArgs s b = [b] := by
  simp [acArgs, h]

theorem acArgs_node {s : ACSym} {f : String} {args : List Bytes} (hf : f ≠ s.name)
    (hu : ¬ (s.unit = some f ∧ args = [])) : acArgs s (node f args) = [node f args] := by
  simp only [acArgs, view_node, hf, ↓reduceIte, hu]

theorem acArgs_sum (s : ACSym) (args : List Bytes) : acArgs s (node s.name args) = args := by
  simp [acArgs, view_node]

theorem acArgs_unit {s : ACSym} {e : String} (hu : s.unit = some e) : acArgs s (node e []) = [] := by
  simp [acArgs, view_node, hu]

theorem Semantics.ACSym.ofElems_nil_unit {s : ACSym} {e : String} (hu : s.unit = some e) :
    s.ofElems [] = node e [] := by
  simp [ACSym.ofElems, hu]

theorem Semantics.ACSym.ofElems_nil_none {s : ACSym} (hu : s.unit = none) : s.ofElems [] = node s.name [] := by
  simp [ACSym.ofElems, hu]

theorem Semantics.ACSym.ofElems_single (s : ACSym) (x : Bytes) : s.ofElems [x] = x := by
  cases hu : s.unit <;> simp [ACSym.ofElems]

theorem Semantics.ACSym.ofElems_cons_cons (s : ACSym) (x y : Bytes) (r : List Bytes) :
    s.ofElems (x :: y :: r) = node s.name (x :: y :: r) := by
  cases hu : s.unit <;> simp [ACSym.ofElems]

/-- The elements of a sum of elements. -/
theorem acArgs_ofElems {s : ACSym} {K : List Bytes} (h : ∀ y ∈ K, acArgs s y = [y]) :
    acArgs s (s.ofElems K) = K := by
  match K, h with
  | [], _ =>
    cases hu : s.unit with
    | none => rw [ACSym.ofElems_nil_none hu]; exact acArgs_sum s []
    | some e => rw [ACSym.ofElems_nil_unit hu]; exact acArgs_unit hu
  | [x], h => rw [ACSym.ofElems_single]; exact h x (by simp)
  | x :: y :: r, _ => rw [ACSym.ofElems_cons_cons]; exact acArgs_sum s _

/-- The value is an `s`-sum in normal form, as far as its root is concerned: its elements are
    not `s`-sums, they are in order, and the value is their sum. (A value that is not an `s`-sum
    is its own only element.) -/
structure SumNF (s : ACSym) (b : Bytes) : Prop where
  flat : ∀ y ∈ acArgs s b, acArgs s y = [y]
  ordered : s.Ordered (acArgs s b)
  sum : s.ofElems (acArgs s b) = b

theorem mkAC_perm {s : ACSym} {l l' : List Bytes} (h : l.Perm l') : mkAC s l = mkAC s l' := by
  rw [mkAC_eq_ofElems, mkAC_eq_ofElems, ACSym.norm_perm (h.flatMap_right (acArgs s))]

/-- Commutativity. -/
theorem mkAC_comm (s : ACSym) (a b : Bytes) : mkAC s [a, b] = mkAC s [b, a] :=
  mkAC_perm (List.Perm.swap b a [])

/-- The elements of a sum of values whose elements are not sums. -/
theorem acArgs_mkAC {s : ACSym} {l : List Bytes} (h : ∀ v ∈ l, ∀ y ∈ acArgs s v, acArgs s y = [y]) :
    acArgs s (mkAC s l) = s.norm (l.flatMap (acArgs s)) := by
  rw [mkAC_eq_ofElems]
  refine acArgs_ofElems fun y hy => ?_
  obtain ⟨v, hv, hyv⟩ := List.mem_flatMap.1 (ACSym.mem_norm hy)
  exact h v hv y hyv

/-- Associativity, for values whose elements are not sums. -/
theorem mkAC_assoc {s : ACSym} {a b c : Bytes} (ha : ∀ y ∈ acArgs s a, acArgs s y = [y])
    (hb : ∀ y ∈ acArgs s b, acArgs s y = [y]) (hc : ∀ y ∈ acArgs s c, acArgs s y = [y]) :
    mkAC s [a, mkAC s [b, c]] = mkAC s [mkAC s [a, b], c] := by
  have hbc := acArgs_mkAC (s := s) (l := [b, c]) (by
    intro v hv; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl <;> assumption)
  have hab := acArgs_mkAC (s := s) (l := [a, b]) (by
    intro v hv; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl <;> assumption)
  rw [mkAC_eq_ofElems s [a, mkAC s [b, c]], mkAC_eq_ofElems s [mkAC s [a, b], c]]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil] at hbc hab ⊢
  rw [hbc, hab, ACSym.norm_append_norm, ACSym.norm_norm_append, List.append_assoc]

/-- The unit is neutral, for a sum in normal form. -/
theorem mkAC_unit {s : ACSym} {e : String} (hu : s.unit = some e) {a : Bytes} (h : SumNF s a) :
    mkAC s [a, node e []] = a := by
  rw [mkAC_eq_ofElems]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, acArgs_unit hu]
  rw [ACSym.norm_of_ordered h.ordered, h.sum]

/-- A value cancels itself. -/
theorem mkAC_self {s : ACSym} {e : String} (hu : s.unit = some e) (a : Bytes) :
    mkAC s [a, a] = node e [] := by
  rw [mkAC_eq_ofElems]
  have hn : s.norm ([a, a].flatMap (acArgs s)) = [] := by
    simp only [ACSym.norm, hu, Option.isSome_some, ↓reduceIte, List.flatMap_cons, List.flatMap_nil,
      List.append_nil]
    apply List.eq_nil_iff_forall_not_mem.2
    intro x hx
    have h2 := (xorCancel_spec (pairwise_xle_mergeSort (acArgs s a ++ acArgs s a))).2 x
    rw [(List.mergeSort_perm _ _).count_eq, List.count_append] at h2
    have e : ∀ n : Nat, (n + n) % 2 = 0 := fun n => by omega
    rw [e] at h2
    have h3 : List.count x (xorCancel ((acArgs s a ++ acArgs s a).mergeSort ule)) = 0 := h2
    have := List.count_pos_iff.2 hx
    omega
  rw [hn, ACSym.ofElems_nil_unit hu]

end Algebra

/-! ## Canonical messages and their values -/

section Values

variable [Bytes.Def] [Bytes.Has AppF]
variable [Bytes.Has Literal.BytesPart.Functor] [Bytes.Has Random.BytesPart.Functor]
variable {fv : FN → Bytes} {pv : PN → Bytes} {S : List ACSym}

/-- The value of a message without normalisation, except that sums are flattened (their
    elements are neither sorted nor cancelled): on a canonical message, the value it has as a
    normal form. -/
def Semantics.Term.embedS (S : List ACSym) (fv : FN → Bytes) (pv : PN → Bytes) : Semantics.Msg FN PN → Bytes
  | .fresh n => fv n
  | .pub p => pv p
  | .app f args =>
    match sumOf S f with
    | some s => node f ((args.map (fun a => a.embedS S fv pv)).flatMap (acArgs s))
    | none => node f (args.map (fun a => a.embedS S fv pv))

theorem embedS_app {f : String} (hf : sumOf S f = none) (args : List (Semantics.Msg FN PN)) :
    (Semantics.Term.app f args).embedS S fv pv = node f (args.map (Semantics.Term.embedS S fv pv)) := by
  simp [Semantics.Term.embedS, hf]

theorem embedS_sum (hS : SumSyms S) {s : ACSym} (hs : s ∈ S) (args : List (Semantics.Msg FN PN)) :
    (Semantics.Term.app s.name args).embedS S fv pv =
      node s.name ((args.map (Semantics.Term.embedS S fv pv)).flatMap (acArgs s)) := by
  simp [Semantics.Term.embedS, hS.sumOf_name hs]

theorem Semantics.Term.isUnit_app {s : ACSym} {f : String} {args : List (Semantics.Msg FN PN)} :
    (Semantics.Term.app f args).isUnit s = true ↔ args = [] ∧ s.unit = some f := by
  cases args with
  | nil => simp [Semantics.Term.isUnit]
  | cons a r => simp [Semantics.Term.isUnit]

/-- The value of an element is its own only element. -/
theorem acArgs_embedS_of_isElem (hd : AtomEmbedding fv pv) (hS : SumSyms S) {s : ACSym} (hs : s ∈ S)
    {m : Semantics.Msg FN PN} (h : m.IsElem s) : acArgs s (m.embedS S fv pv) = [m.embedS S fv pv] := by
  cases m using Semantics.Msg.cases with
  | fresh n => simp only [Semantics.Term.embedS]; exact acArgs_of_none (hd.fv_app n)
  | pub p => simp only [Semantics.Term.embedS]; exact acArgs_of_none (hd.pv_app p)
  | app f args =>
    obtain ⟨h1, h2⟩ := h
    simp only [Semantics.Term.isSum, beq_eq_false_iff_ne] at h1
    cases hf : sumOf S f with
    | none =>
      rw [embedS_app hf]
      refine acArgs_node h1 ?_
      rintro ⟨hu, hnil⟩
      have hargs : args = [] := by simpa using hnil
      have := Semantics.Term.isUnit_app.2 ⟨hargs, hu⟩
      rw [h2] at this
      cases this
    | some s' =>
      obtain ⟨hs', hn⟩ := sumOf_some hf
      simp only [Semantics.Term.embedS, hf]
      exact acArgs_node h1 (fun ⟨hu, _⟩ => hS.unit_ne s hs s' hs' (by rw [hu, hn]))

/-- The elements of the value of a chain are the values of its elements. -/
theorem acArgs_embedS_nest (hd : AtomEmbedding fv pv) (hS : SumSyms S) {s : ACSym} (hs : s ∈ S) :
    ∀ {L : List (Semantics.Msg FN PN)}, (∀ x ∈ L, x.IsElem s) →
      acArgs s ((nest s L).embedS S fv pv) = L.map (Semantics.Term.embedS S fv pv)
  | [], _ => by
    cases hu : s.unit with
    | none =>
      simp only [nest, hu]
      rw [embedS_sum hS hs, acArgs_sum]
      rfl
    | some e =>
      simp only [nest, hu]
      rw [embedS_app (hS.sumOf_unit hs hu)]
      exact acArgs_unit hu
  | [x], h => by simp only [nest]; rw [acArgs_embedS_of_isElem hd hS hs (h x (by simp))]; rfl
  | x :: y :: r, h => by
    simp only [nest]
    rw [embedS_sum hS hs, acArgs_sum]
    simp only [List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [acArgs_embedS_of_isElem hd hS hs (h x (by simp)),
      acArgs_embedS_nest hd hS hs (L := y :: r) (fun z hz => h z (List.mem_cons_of_mem _ hz))]
    rfl

/-- The value of a chain of elements is the sum of their values. -/
theorem embedS_nest (hd : AtomEmbedding fv pv) (hS : SumSyms S) {s : ACSym} (hs : s ∈ S)
    {L : List (Semantics.Msg FN PN)} (hL : ∀ x ∈ L, x.IsElem s) :
    (nest s L).embedS S fv pv = s.ofElems (L.map (Semantics.Term.embedS S fv pv)) := by
  match L, hL with
  | [], _ =>
    cases hu : s.unit with
    | none =>
      simp only [nest, hu, List.map_nil]
      rw [embedS_sum hS hs, ACSym.ofElems_nil_none hu]
      rfl
    | some e =>
      simp only [nest, hu, List.map_nil]
      rw [embedS_app (hS.sumOf_unit hs hu), ACSym.ofElems_nil_unit hu]
      rfl
  | [x], _ => simp only [nest, List.map_cons, List.map_nil]; rw [ACSym.ofElems_single]
  | x :: y :: r, hL =>
    have := acArgs_embedS_nest hd hS hs hL
    simp only [nest] at this ⊢
    rw [embedS_sum hS hs, acArgs_sum] at this
    rw [embedS_sum hS hs, this]
    simp only [List.map_cons]
    rw [ACSym.ofElems_cons_cons]

/-- A chain that is not a single element, and not the unit, is an application of the sum
    symbol. -/
theorem nest_shape {s : ACSym} {L : List (Semantics.Msg FN PN)} (h1 : L.length ≠ 1)
    (h2 : s.unit.isSome = true → L ≠ []) : ∃ args, nest s L = .app s.name args ∧ (args = [] → L = []) := by
  match L, h1, h2 with
  | [], _, h2 =>
    cases hu : s.unit with
    | none => exact ⟨[], by simp [nest, hu], fun _ => rfl⟩
    | some e => exact absurd rfl (h2 (by simp [hu]))
  | [x], h1, _ => simp at h1
  | x :: y :: r, _, _ => exact ⟨_, rfl, by simp⟩

theorem embedS_nest_node (hd : AtomEmbedding fv pv) (hS : SumSyms S) {s : ACSym} (hs : s ∈ S)
    {L : List (Semantics.Msg FN PN)} (hL : ∀ x ∈ L, x.IsElem s) (h1 : L.length ≠ 1)
    (h2 : s.unit.isSome = true → L ≠ []) :
    (nest s L).embedS S fv pv = node s.name (L.map (Semantics.Term.embedS S fv pv)) := by
  rw [embedS_nest hd hS hs hL]
  match L, h1, h2 with
  | [], _, h2 =>
    cases hu : s.unit with
    | none => exact ACSym.ofElems_nil_none hu
    | some e => exact absurd rfl (h2 (by simp [hu]))
  | [x], h1, _ => simp at h1
  | x :: y :: r, _, _ => exact ACSym.ofElems_cons_cons ..

theorem view_embedS_app {f : String} (hf : sumOf S f = none) (args : List (Semantics.Msg FN PN)) :
    ((Semantics.Term.app f args).embedS S fv pv).view? AppF = some ⟨f, args.map (Semantics.Term.embedS S fv pv)⟩ := by
  rw [embedS_app hf]; exact node_view _ _

theorem view_embedS_nest (hd : AtomEmbedding fv pv) (hS : SumSyms S) {s : ACSym} (hs : s ∈ S)
    {L : List (Semantics.Msg FN PN)} (hL : ∀ x ∈ L, x.IsElem s) (h1 : L.length ≠ 1)
    (h2 : s.unit.isSome = true → L ≠ []) :
    ((nest s L).embedS S fv pv).view? AppF = some ⟨s.name, L.map (Semantics.Term.embedS S fv pv)⟩ := by
  rw [embedS_nest_node hd hS hs hL h1 h2]; exact node_view _ _

/-- **Canonical messages.** Every sum is a right-nested chain (`nest`) of at least two elements,
    none of which is a sum of the same symbol or its unit, and the values of the elements are in
    the order of the model's normal form (`ACSym.Ordered`): increasing, and strictly increasing
    for a sum symbol with a unit, so that the elements are pairwise distinct. (For a sum symbol
    without a unit, the application to no argument is canonical too; no binary message
    contains it.) -/
inductive Canonical (S : List ACSym) (fv : FN → Bytes) (pv : PN → Bytes) : Semantics.Msg FN PN → Prop
  | fresh (n : FN) : Canonical S fv pv (.fresh n)
  | pub (p : PN) : Canonical S fv pv (.pub p)
  | app (f : String) (args : List (Semantics.Msg FN PN)) : sumOf S f = none →
      (∀ a ∈ args, Canonical S fv pv a) → Canonical S fv pv (.app f args)
  | sum (s : ACSym) (L : List (Semantics.Msg FN PN)) : s ∈ S → L.length ≠ 1 →
      (s.unit.isSome = true → L ≠ []) → (∀ x ∈ L, Canonical S fv pv x) → (∀ x ∈ L, x.IsElem s) →
      s.Ordered (L.map (Semantics.Term.embedS S fv pv)) → Canonical S fv pv (nest s L)

theorem Semantics.ACSym.ordered_nil (s : ACSym) : s.Ordered [] := by
  unfold ACSym.Ordered; split <;> exact List.Pairwise.nil

theorem Semantics.ACSym.ordered_single (s : ACSym) (x : Bytes) : s.Ordered [x] := by
  unfold ACSym.Ordered; split <;> exact List.pairwise_singleton _ _

/-- A canonical message is the chain of its elements, for each sum symbol; the elements are
    canonical, and their values are in order. -/
theorem Canonical.nestElems_spec (hS : SumSyms S) {m : Semantics.Msg FN PN} (h : Canonical S fv pv m)
    {s : ACSym} (hs : s ∈ S) :
    (∀ x ∈ nestElems s m, Canonical S fv pv x) ∧ (∀ x ∈ nestElems s m, x.IsElem s) ∧ nest s (nestElems s m) = m ∧
      s.Ordered ((nestElems s m).map (Semantics.Term.embedS S fv pv)) := by
  have self : ∀ {m : Semantics.Msg FN PN}, Canonical S fv pv m → m.IsElem s →
      (∀ x ∈ nestElems s m, Canonical S fv pv x) ∧ (∀ x ∈ nestElems s m, x.IsElem s) ∧ nest s (nestElems s m) = m ∧
        s.Ordered ((nestElems s m).map (Semantics.Term.embedS S fv pv)) := by
    intro m hm he
    rw [nestElems_of_isElem he]
    exact ⟨by simpa using hm, by simpa using he, rfl, s.ordered_single _⟩
  cases h with
  | fresh n => exact self (.fresh n) ⟨rfl, rfl⟩
  | pub p => exact self (.pub p) ⟨rfl, rfl⟩
  | app f args hf ha =>
    have hfs : f ≠ s.name := fun e => sumOf_none.1 hf s hs e.symm
    by_cases hu : args = [] ∧ s.unit = some f
    · obtain ⟨rfl, hu⟩ := hu
      have he : nestElems s (Semantics.Term.app f [] : Semantics.Msg FN PN) = [] := by simp [nestElems, hu]
      rw [he]
      exact ⟨by simp, by simp, by simp [nest, hu], s.ordered_nil⟩
    · refine self (.app f args hf ha) ⟨by simp [Semantics.Term.isSum, hfs], ?_⟩
      cases hi : (Semantics.Term.app f args).isUnit s with
      | false => rfl
      | true => exact absurd (Semantics.Term.isUnit_app.1 hi) hu
  | sum s' L hs' hl hne hc he ho =>
    by_cases hss : s'.name = s.name
    · obtain rfl := hS.name_inj s' hs' s hs hss
      rw [nestElems_nest he]
      exact ⟨hc, he, rfl, ho⟩
    · obtain ⟨args, hsh, -⟩ := nest_shape hl hne
      refine self (.sum s' L hs' hl hne hc he ho) ?_
      rw [hsh]
      refine ⟨by simp [Semantics.Term.isSum, hss], ?_⟩
      cases hi : (Semantics.Term.app s'.name args).isUnit s with
      | false => rfl
      | true => exact absurd (Semantics.Term.isUnit_app.1 hi).2 (hS.unit_ne s hs s' hs')

/-- The elements of a canonical message's value are the values of its elements. -/
theorem Canonical.acArgs_embedS (hd : AtomEmbedding fv pv) (hS : SumSyms S) {m : Semantics.Msg FN PN}
    (h : Canonical S fv pv m) {s : ACSym} (hs : s ∈ S) :
    acArgs s (m.embedS S fv pv) = (nestElems s m).map (Semantics.Term.embedS S fv pv) := by
  obtain ⟨-, h2, h3, -⟩ := h.nestElems_spec hS hs
  conv => lhs; rw [← h3]
  exact acArgs_embedS_nest hd hS hs h2

/-- The value of a canonical message is a sum in normal form, for each sum symbol. -/
theorem Canonical.sumNF (hd : AtomEmbedding fv pv) (hS : SumSyms S) {m : Semantics.Msg FN PN}
    (h : Canonical S fv pv m) {s : ACSym} (hs : s ∈ S) : SumNF s (m.embedS S fv pv) := by
  obtain ⟨-, h2, h3, h4⟩ := h.nestElems_spec hS hs
  have ha := h.acArgs_embedS hd hS hs
  refine ⟨?_, ?_, ?_⟩
  · rw [ha]
    intro y hy
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
    exact acArgs_embedS_of_isElem hd hS hs (h2 x hx)
  · rw [ha]; exact h4
  · rw [ha, ← embedS_nest hd hS hs h2, h3]

/-- Inversion: the arguments of a canonical application of a symbol that is not a sum symbol
    are canonical. -/
theorem Canonical.app_args (hS : SumSyms S) {m : Semantics.Msg FN PN} (h : Canonical S fv pv m) {f : String}
    {args : List (Semantics.Msg FN PN)} (hm : m = .app f args) (hf : sumOf S f = none) :
    ∀ a ∈ args, Canonical S fv pv a := by
  cases h with
  | fresh => cases hm
  | pub => cases hm
  | app g as hg ha => cases hm; exact ha
  | sum s L hs hl hne _ _ _ =>
    obtain ⟨args', hsh, -⟩ := nest_shape hl hne
    rw [hsh] at hm
    cases hm
    rw [hS.sumOf_name hs] at hf
    cases hf

theorem Canonical.bot (hS : SumSyms S) : Canonical S fv pv (bot : Semantics.Msg FN PN) :=
  .app "⊥" [] (sumOf_none.2 hS.bot_ne) (by simp)

/-- **On canonical messages, `embedS` is injective.** -/
theorem Canonical.embedS_inj (hd : AtomEmbedding fv pv) (hS : SumSyms S) {a : Semantics.Msg FN PN}
    (ha : Canonical S fv pv a) :
    ∀ {b : Semantics.Msg FN PN}, Canonical S fv pv b → a.embedS S fv pv = b.embedS S fv pv → a = b := by
  induction ha with
  | fresh n =>
    intro b hb h
    cases hb with
    | fresh m => simp only [Semantics.Term.embedS] at h; rw [hd.fv_inj _ _ h]
    | pub p => simp only [Semantics.Term.embedS] at h; exact absurd h (hd.fv_pv n p)
    | app g args hg _ =>
      have := congrArg (fun b => b.view? AppF) h
      simp only [view_embedS_app hg] at this; simp [Semantics.Term.embedS, hd.fv_app] at this
    | sum s L hs hl hne _ he _ =>
      have := congrArg (fun b => b.view? AppF) h
      simp only [view_embedS_nest hd hS hs he hl hne] at this; simp [Semantics.Term.embedS, hd.fv_app] at this
  | pub p =>
    intro b hb h
    cases hb with
    | fresh m => simp only [Semantics.Term.embedS] at h; exact absurd h.symm (hd.fv_pv m p)
    | pub q => simp only [Semantics.Term.embedS] at h; rw [hd.pv_inj _ _ h]
    | app g args hg _ =>
      have := congrArg (fun b => b.view? AppF) h
      simp only [view_embedS_app hg] at this; simp [Semantics.Term.embedS, hd.pv_app] at this
    | sum s L hs hl hne _ he _ =>
      have := congrArg (fun b => b.view? AppF) h
      simp only [view_embedS_nest hd hS hs he hl hne] at this; simp [Semantics.Term.embedS, hd.pv_app] at this
  | app f args hf _ ih =>
    intro b hb h
    have h' := congrArg (fun b => b.view? AppF) h
    simp only [view_embedS_app hf] at h'
    cases hb with
    | fresh m => simp [Semantics.Term.embedS, hd.fv_app] at h'
    | pub q => simp [Semantics.Term.embedS, hd.pv_app] at h'
    | app g args' hg hargs' =>
      simp only [view_embedS_app hg, Option.some.injEq, AppF.mk.injEq] at h'
      obtain ⟨rfl, hm⟩ := h'
      rw [map_inj_of_mem (fun x hx y hy e => ih x hx hy e) hargs' hm]
    | sum s L hs hl hne _ he _ =>
      simp only [view_embedS_nest hd hS hs he hl hne, Option.some.injEq, AppF.mk.injEq] at h'
      rw [h'.1, hS.sumOf_name hs] at hf
      cases hf
  | sum s L hs hl hne _ he _ ih =>
    intro b hb h
    have h' := congrArg (fun b => b.view? AppF) h
    simp only [view_embedS_nest hd hS hs he hl hne] at h'
    cases hb with
    | fresh m => simp [Semantics.Term.embedS, hd.fv_app] at h'
    | pub q => simp [Semantics.Term.embedS, hd.pv_app] at h'
    | app g args' hg _ =>
      simp only [view_embedS_app hg, Option.some.injEq, AppF.mk.injEq] at h'
      rw [← h'.1, hS.sumOf_name hs] at hg
      cases hg
    | sum s' L' hs' hl' hne' hc' he' _ =>
      simp only [view_embedS_nest hd hS hs' he' hl' hne', Option.some.injEq, AppF.mk.injEq] at h'
      obtain rfl := hS.name_inj s hs s' hs' h'.1
      rw [map_inj_of_mem (fun x hx y hy e => ih x hx hy e) hc' h'.2]

end Values

/-! ## Properties preserved by matching, instantiation and root rewriting

  A property `P` of messages that holds of an application of a symbol that is not a sum symbol
  iff it holds of its arguments (both `Canonical` and `SumBinary` do) is preserved by matching
  and instantiating terms that mention no sum symbol, and so by root rewriting with equations
  that mention none. -/

section Preserve

variable {S : List ACSym} {P : Semantics.Msg FN PN → Prop}

/-- `P` holds of an application of a symbol that is not a sum symbol iff it holds of its
    arguments. -/
structure AppClosedS (S : List ACSym) (P : Semantics.Msg FN PN → Prop) : Prop where
  app : ∀ f args, sumOf S f = none → (∀ a ∈ args, P a) → P (.app f args)
  args : ∀ f args, sumOf S f = none → P (.app f args) → ∀ a ∈ args, P a

mutual
theorem gmatch_presS (hP : AppClosedS S P) : ∀ (p : EquationTerm) (t : Semantics.Msg FN PN) (σ σ' : MatchSubst FN PN),
    p.avoids (sumNames S) = true → gmatch p t σ = some σ' → P t → (∀ q ∈ σ, P q.2) → ∀ q ∈ σ', P q.2
  | .var n, t, σ, σ', _, h, ht, hσ => by
    simp only [gmatch] at h
    split at h
    · split at h
      · cases h; exact hσ
      · cases h
    · cases h
      intro q hq
      rcases List.mem_cons.1 hq with rfl | hq
      · exact ht
      · exact hσ q hq
  | .app g ps, .app f ts, σ, σ', hu, h, ht, hσ => by
    simp only [gmatch] at h
    split at h
    · next hgf =>
      subst hgf
      have hu' := hu
      simp only [EquationTerm.avoids, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem,
        decide_eq_false_iff_not] at hu'
      exact gmatchs_presS hP ps ts σ σ' hu'.2 h (hP.args _ _ (sumOf_none_of_not_mem hu'.1) ht) hσ
    · cases h
  | .app _ _, .fresh _, _, _, _, h, _, _ => by simp [gmatch] at h
  | .app _ _, .pub _, _, _, _, h, _, _ => by simp [gmatch] at h
theorem gmatchs_presS (hP : AppClosedS S P) :
    ∀ (ps : List EquationTerm) (ts : List (Semantics.Msg FN PN)) (σ σ' : MatchSubst FN PN),
    EquationTerm.avoidsList (sumNames S) ps = true → gmatchs ps ts σ = some σ' → (∀ t ∈ ts, P t) →
      (∀ q ∈ σ, P q.2) → ∀ q ∈ σ', P q.2
  | [], [], σ, σ', _, h, _, hσ => by simp only [gmatchs, Option.some.injEq] at h; subst h; exact hσ
  | p :: ps, t :: ts, σ, σ', hu, h, ht, hσ => by
    simp only [EquationTerm.avoidsList, Bool.and_eq_true] at hu
    simp only [gmatchs] at h
    cases h1 : gmatch p t σ with
    | none => rw [h1] at h; cases h
    | some σ1 =>
      rw [h1] at h
      exact gmatchs_presS hP ps ts σ1 σ' hu.2 h (fun x hx => ht x (List.mem_cons_of_mem _ hx))
        (gmatch_presS hP p t σ σ1 hu.1 h1 (ht t (by simp)) hσ)
  | [], _ :: _, _, _, _, h, _, _ => by simp [gmatchs] at h
  | _ :: _, [], _, _, _, h, _, _ => by simp [gmatchs] at h
end

theorem inst_presS (hP : AppClosedS S P) (θ : Nat → Semantics.Msg FN PN) (hθ : ∀ n, P (θ n)) :
    ∀ p : EquationTerm, p.avoids (sumNames S) = true → P (p.inst θ) := by
  intro p
  induction p using EquationTerm.ind with
  | hvar n => intro _; simp only [EquationTerm.inst_var]; exact hθ n
  | happ g ps ih =>
    intro hu
    obtain ⟨hg, hps⟩ := EquationTerm.avoids_app hu
    rw [EquationTerm.inst_app]
    refine hP.app _ _ (sumOf_none_of_not_mem hg) ?_
    intro a ha
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 ha
    exact ih p hp (hps p hp)

theorem rootNf_presS (hP : AppClosedS S P) (hbot : P bot) {R : List Equation}
    (hR : ∀ r ∈ R, r.lhs.avoids (sumNames S) = true ∧ r.rhs.avoids (sumNames S) = true) {f : String}
    {args : List (Semantics.Msg FN PN)} (hf : sumOf S f = none) (hargs : ∀ a ∈ args, P a) :
    P (rootNf R f args) := by
  unfold rootNf
  split
  · next t ht =>
    obtain ⟨r, hr, hrw⟩ := List.exists_of_findSome?_eq_some ht
    obtain ⟨g, ps, σ, hlr, hσ, rfl, -⟩ := Equation.grewrite?_some hrw
    have hlu := (hR r hr).1
    rw [hlr] at hlu
    simp only [EquationTerm.avoids, Bool.and_eq_true] at hlu
    have hσP : ∀ q ∈ σ, P q.2 := gmatchs_presS hP ps args [] σ hlu.2 hσ hargs (by simp)
    refine inst_presS hP σ.fn ?_ r.rhs (hR r hr).2
    intro n
    unfold MatchSubst.fn
    cases hl : σ.lookup n with
    | none => exact hbot
    | some v => exact hσP _ (lookup_mem_gen hl)
  · exact hP.app _ _ hf hargs

theorem sumBinary_appClosed : AppClosedS S (Semantics.Term.SumBinary S (FN := FN) (PN := PN)) where
  app f args hf h := .app f args (fun s hs hn => absurd hn (sumOf_none.1 hf s hs)) h
  args f args _ h := by cases h with | app _ _ _ ha => exact ha

theorem Semantics.Term.SumBinary.bot (hS : SumSyms S) : (bot : Semantics.Msg FN PN).SumBinary S :=
  .app _ _ (fun s hs hn => absurd hn (hS.bot_ne s hs)) (by simp)

end Preserve

/-! ## Equality modulo the equations of a sum symbol -/

section SumEq

variable {E : List Equation} {s : ACSym}

variable (hE : ∀ r ∈ s.eqs, r ∈ E)
include hE

/-- The sum of an element and a chain is the chain with the element in front. -/
theorem EqE.nest_cons (x : Semantics.Msg FN PN) : ∀ l : List (Semantics.Msg FN PN), (s.unit = none → l ≠ []) →
    EqE E (.app s.name [x, nest s l]) (nest s (x :: l))
  | [], h => by
    cases hu : s.unit with
    | none => exact absurd rfl (h hu)
    | some e => simp only [nest, hu]; exact EqE.sum_unit hE hu x
  | _ :: _, _ => .refl _

/-- The sum of two chains is the chain of their elements. -/
theorem EqE.nest_append : ∀ {L1 L2 : List (Semantics.Msg FN PN)}, (s.unit = none → L1 ≠ [] ∧ L2 ≠ []) →
    EqE E (.app s.name [nest s L1, nest s L2]) (nest s (L1 ++ L2))
  | [], L2, h => by
    cases hu : s.unit with
    | none => exact absurd rfl (h hu).1
    | some e =>
      simp only [nest, hu, List.nil_append]
      exact (EqE.sum_comm hE _ _).trans (EqE.sum_unit hE hu _)
  | [x], L2, h => by
    simp only [nest, List.singleton_append]
    exact EqE.nest_cons hE x L2 (fun hu => (h hu).2)
  | x :: y :: r, L2, h => by
    have ih := EqE.nest_append (L1 := y :: r) (L2 := L2) (fun hu => ⟨by simp, (h hu).2⟩)
    simp only [List.cons_append] at ih ⊢
    simp only [nest]
    exact (EqE.sum_assoc hE _ _ _).symm.trans (EqE.sum2 _ (.refl _) ih)

/-- Chains of the same elements are equal. -/
theorem EqE.nest_perm {L1 L2 : List (Semantics.Msg FN PN)} (h : L1.Perm L2) : EqE E (nest s L1) (nest s L2) := by
  induction h with
  | nil => exact .refl _
  | cons x h ih =>
    rename_i l l'
    rcases l with _ | ⟨y, r⟩
    · rw [List.nil_perm.1 h]; exact .refl _
    · have hl' : l' ≠ [] := fun e => by rw [e] at h; simpa using h.length_eq
      rw [Tamarin.nest_cons s (by simp), Tamarin.nest_cons s hl']
      exact EqE.sum2 _ (.refl _) ih
  | swap x y l =>
    rcases l with _ | ⟨z, r⟩
    · exact EqE.sum_comm hE _ _
    · simp only [nest]
      exact (EqE.sum_assoc hE _ _ _).trans ((EqE.sum2 _ (EqE.sum_comm hE _ _) (.refl _)).trans
        (EqE.sum_assoc hE _ _ _).symm)
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

/-- Two equal elements at the front of a chain cancel. -/
theorem EqE.nest_cancel_pair {e : String} (hu : s.unit = some e) (a : Semantics.Msg FN PN)
    (rest : List (Semantics.Msg FN PN)) : EqE E (nest s (a :: a :: rest)) (nest s rest) := by
  have hne : s.unit = none → rest ≠ [] := fun h => by rw [hu] at h; cases h
  have h1 : EqE E (nest s (a :: a :: rest)) (.app s.name [a, .app s.name [a, nest s rest]]) :=
    EqE.sum2 _ (.refl _) (EqE.nest_cons hE a rest hne).symm
  refine h1.trans ((EqE.sum_assoc hE _ _ _).trans ?_)
  refine (EqE.sum2 _ (EqE.sum_self hE hu a) (.refl _)).trans ?_
  exact (EqE.sum_comm hE _ _).trans (EqE.sum_unit hE hu _)

end SumEq

/-! ## Sorting and cancelling messages by their values -/

section Keys

variable [Bytes.Def] [Bytes.Has AppF]
variable {α : Type}

/-- One step of `cancelBy`: `a` cancels the first kept element if they have the same value. -/
def cancelStep (k : α → Bytes) (a : α) : List α → List α
  | b :: rest => if compare (k a) (k b) == .eq then rest else a :: b :: rest
  | [] => [a]

/-- `xorCancel` on a list with values `k`: neighbours with equal values cancel in pairs. -/
def cancelBy (k : α → Bytes) (l : List α) : List α := l.foldr (cancelStep k) []

theorem map_cancelBy (k : α → Bytes) (l : List α) : (cancelBy k l).map k = xorCancel (l.map k) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have e1 : cancelBy k (a :: l) = cancelStep k a (cancelBy k l) := rfl
    have e2 : xorCancel ((a :: l).map k) = xorStep (k a) (xorCancel (l.map k)) := rfl
    rw [e1, e2, ← ih]
    cases cancelBy k l with
    | nil => rfl
    | cons b rest =>
      simp only [cancelStep, List.map_cons, xorStep]
      split <;> rfl

theorem mem_cancelBy {k : α → Bytes} {l : List α} {x : α} (h : x ∈ cancelBy k l) : x ∈ l := by
  induction l with
  | nil => simp [cancelBy] at h
  | cons a l ih =>
    have e1 : cancelBy k (a :: l) = cancelStep k a (cancelBy k l) := rfl
    rw [e1] at h
    cases hc : cancelBy k l with
    | nil =>
      rw [hc] at h
      simp only [cancelStep, List.mem_singleton] at h
      exact h ▸ List.mem_cons_self
    | cons b rest =>
      rw [hc] at h ih
      simp only [cancelStep] at h
      split at h
      · exact List.mem_cons_of_mem _ (ih (List.mem_cons_of_mem _ h))
      · rcases List.mem_cons.1 h with rfl | h
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (ih h)

/-- `ACSym.norm` on a list with values `k`: sorted by value and, if `s` has a unit, elements with
    equal values cancelled in pairs. -/
def normBy (s : ACSym) (k : α → Bytes) (l : List α) : List α :=
  if s.unit.isSome then cancelBy k (l.mergeSort (fun a b => ule (k a) (k b)))
  else l.mergeSort (fun a b => ule (k a) (k b))

theorem map_normBy (s : ACSym) (k : α → Bytes) (l : List α) : (normBy s k l).map k = s.norm (l.map k) := by
  have hs : (l.map k).mergeSort ule = (l.mergeSort (fun a b => ule (k a) (k b))).map k :=
    (List.map_mergeSort (f := k) (l := l) (s := ule) (fun _ _ _ _ => rfl)).symm
  unfold normBy ACSym.norm
  split
  · rw [map_cancelBy, hs]
  · rw [hs]

theorem mem_normBy {s : ACSym} {k : α → Bytes} {l : List α} {x : α} (h : x ∈ normBy s k l) : x ∈ l := by
  unfold normBy at h
  split at h
  · exact List.mem_mergeSort.1 (mem_cancelBy h)
  · exact List.mem_mergeSort.1 h

theorem normBy_ne_nil {s : ACSym} (hu : s.unit = none) {k : α → Bytes} {l : List α} (h : l ≠ []) :
    normBy s k l ≠ [] := by
  intro he
  have := congrArg List.length he
  simp only [normBy, hu, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, List.length_mergeSort,
    List.length_nil] at this
  exact h (List.length_eq_zero_iff.1 this)

variable {E : List Equation} {s : ACSym} (hE : ∀ r ∈ s.eqs, r ∈ E)
include hE

/-- A chain equals the chain in which neighbours with equal values are cancelled, if elements
    with equal values are equal. -/
theorem EqE.nest_cancelBy {e : String} (hu : s.unit = some e) (k : Semantics.Msg FN PN → Bytes) :
    ∀ l : List (Semantics.Msg FN PN), (∀ a ∈ l, ∀ b ∈ l, k a = k b → a = b) →
      EqE E (nest s l) (nest s (cancelBy k l))
  | [], _ => .refl _
  | a :: l, hinj => by
    have ih := EqE.nest_cancelBy hu k l
      (fun x hx y hy => hinj x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy))
    have hne : ∀ l' : List (Semantics.Msg FN PN), s.unit = none → l' ≠ [] :=
      fun _ h => by rw [hu] at h; cases h
    have e1 : EqE E (nest s (a :: l)) (nest s (a :: cancelBy k l)) :=
      (EqE.nest_cons hE a l (hne l)).symm.trans
        ((EqE.sum2 _ (.refl _) ih).trans (EqE.nest_cons hE a _ (hne _)))
    have e0 : cancelBy k (a :: l) = cancelStep k a (cancelBy k l) := rfl
    rw [e0]
    cases hc : cancelBy k l with
    | nil => rw [hc] at e1; exact e1
    | cons b rest =>
      rw [hc] at e1
      simp only [cancelStep]
      split
      · next heq =>
        have hb : b ∈ l := mem_cancelBy (by rw [hc]; exact List.mem_cons_self)
        have hab : a = b :=
          hinj a List.mem_cons_self b (List.mem_cons_of_mem _ hb) (compare_eq_iff.1 (beq_iff_eq.1 heq))
        subst hab
        exact e1.trans (EqE.nest_cancel_pair hE hu a rest)
      · exact e1

/-- A chain equals the chain of its normalised elements, if elements with equal values are
    equal. -/
theorem EqE.nest_normBy (k : Semantics.Msg FN PN → Bytes) (l : List (Semantics.Msg FN PN))
    (hinj : ∀ a ∈ l, ∀ b ∈ l, k a = k b → a = b) : EqE E (nest s l) (nest s (normBy s k l)) := by
  have hp : (l.mergeSort (fun a b => ule (k a) (k b))).Perm l := List.mergeSort_perm l _
  have e1 : EqE E (nest s l) (nest s (l.mergeSort (fun a b => ule (k a) (k b)))) :=
    EqE.nest_perm hE hp.symm
  by_cases hu : s.unit.isSome = true
  · obtain ⟨e, he⟩ := Option.isSome_iff_exists.1 hu
    simp only [normBy, hu, ↓reduceIte]
    exact e1.trans (EqE.nest_cancelBy hE he k _ (fun a ha b hb => hinj a (hp.subset ha) b (hp.subset hb)))
  · simp only [normBy, hu, Bool.false_eq_true, ↓reduceIte]
    exact e1

end Keys

/-! ## The normaliser on canonical messages -/

section Normaliser

variable [Bytes.Def] [Bytes.Has AppF]
variable [Bytes.Has Literal.BytesPart.Functor] [Bytes.Has Random.BytesPart.Functor]
variable {fv : FN → Bytes} {pv : PN → Bytes} {S : List ACSym}

theorem canonical_appClosed (hS : SumSyms S) : AppClosedS S (Canonical S fv pv) where
  app _ _ hf h := .app _ _ hf h
  args _ _ hf h := h.app_args hS rfl hf

theorem embedS_bot (hS : SumSyms S) : (bot : Semantics.Msg FN PN).embedS S fv pv = node "⊥" [] := by
  rw [bot, embedS_app (sumOf_none.2 hS.bot_ne)]
  rfl

/-! ### Matching canonical messages through `embedS` -/

/-- A substitution of messages as one of values, through `embedS`. -/
def smapS (S : List ACSym) (fv : FN → Bytes) (pv : PN → Bytes) (σ : MatchSubst FN PN) : Subst :=
  σ.map (fun p => (p.1, p.2.embedS S fv pv))

theorem lookup_smapS (σ : MatchSubst FN PN) (n : Nat) :
    (smapS S fv pv σ).lookup n = (σ.lookup n).map (Semantics.Term.embedS S fv pv) :=
  lookup_map_snd _ σ n

mutual
theorem matchEquationTerm_embedS (hd : AtomEmbedding fv pv) (hS : SumSyms S) :
    ∀ (p : EquationTerm) (t : Semantics.Msg FN PN) (σ : MatchSubst FN PN),
    p.avoids (sumNames S) = true → Canonical S fv pv t → (∀ q ∈ σ, Canonical S fv pv q.2) →
    matchEquationTerm p (t.embedS S fv pv) (smapS S fv pv σ) = (gmatch p t σ).map (smapS S fv pv)
  | .var n, t, σ, _, ht, hσ => by
    simp only [matchEquationTerm, gmatch, lookup_smapS]
    cases hl : σ.lookup n with
    | none => simp [smapS]
    | some v =>
      have hv : Canonical S fv pv v := hσ _ (lookup_mem_gen hl)
      by_cases h : v = t
      · subst h; simp
      · have : v.embedS S fv pv ≠ t.embedS S fv pv := fun e => h (hv.embedS_inj hd hS ht e)
        simp [h, this]
  | .app g ps, t, σ, hu, ht, hσ => by
    have hu' := hu
    simp only [EquationTerm.avoids, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem,
      decide_eq_false_iff_not] at hu'
    have hgS : sumOf S g = none := sumOf_none_of_not_mem hu'.1
    cases t using Semantics.Msg.cases with
    | pub p => simp [matchEquationTerm, gmatch, Semantics.Term.embedS, hd.pv_app]
    | fresh n => simp [matchEquationTerm, gmatch, Semantics.Term.embedS, hd.fv_app]
    | app f ts =>
      cases hf : sumOf S f with
      | some s' =>
        have h1 : f ≠ g := fun e => by rw [e, hgS] at hf; cases hf
        have h2 : g ≠ f := fun e => h1 e.symm
        simp only [matchEquationTerm, gmatch, Semantics.Term.embedS, hf, node_view, h1, h2, ↓reduceIte, Option.map_none]
      | none =>
        simp only [matchEquationTerm, gmatch, embedS_app hf, node_view]
        by_cases h : g = f
        · subst h
          simp [matchEquationTerms_embedS hd hS ps ts σ hu'.2 (ht.app_args hS rfl hf) hσ]
        · have : f ≠ g := fun e => h e.symm
          simp [h, this]
theorem matchEquationTerms_embedS (hd : AtomEmbedding fv pv) (hS : SumSyms S) :
    ∀ (ps : List EquationTerm) (ts : List (Semantics.Msg FN PN)) (σ : MatchSubst FN PN),
    EquationTerm.avoidsList (sumNames S) ps = true → (∀ t ∈ ts, Canonical S fv pv t) →
    (∀ q ∈ σ, Canonical S fv pv q.2) →
    matchEquationTerms ps (ts.map (Semantics.Term.embedS S fv pv)) (smapS S fv pv σ) =
      (gmatchs ps ts σ).map (smapS S fv pv)
  | [], [], σ, _, _, _ => by simp [matchEquationTerms, gmatchs]
  | p :: ps, t :: ts, σ, hu, ht, hσ => by
    simp only [EquationTerm.avoidsList, Bool.and_eq_true] at hu
    simp only [matchEquationTerms, gmatchs, List.map_cons, matchEquationTerm_embedS hd hS p t σ hu.1 (ht t (by simp)) hσ]
    cases h1 : gmatch p t σ with
    | none => simp
    | some σ1 =>
      have hσ1 := gmatch_presS (canonical_appClosed hS) p t σ σ1 hu.1 h1 (ht t (by simp)) hσ
      simp [matchEquationTerms_embedS hd hS ps ts σ1 hu.2 (fun x hx => ht x (by simp [hx])) hσ1]
  | [], _ :: _, _, _, _, _ => by simp [matchEquationTerms, gmatchs]
  | _ :: _, [], _, _, _, _ => by simp [matchEquationTerms, gmatchs]
end

mutual
theorem instEquationTerm_embedS (hS : SumSyms S) : ∀ (σ : MatchSubst FN PN) (p : EquationTerm),
    p.avoids (sumNames S) = true → instEquationTerm (smapS S fv pv σ) p = (p.inst σ.fn).embedS S fv pv
  | σ, .var n, _ => by
    simp only [instEquationTerm, EquationTerm.inst_var, lookup_smapS, MatchSubst.fn]
    cases σ.lookup n with
    | none => simp [embedS_bot hS]
    | some v => simp
  | σ, .app g ps, hu => by
    have hu' := hu
    simp only [EquationTerm.avoids, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem,
      decide_eq_false_iff_not] at hu'
    simp only [instEquationTerm, EquationTerm.inst_app, embedS_app (sumOf_none_of_not_mem hu'.1),
      instEquationTerms_embedS hS σ ps hu'.2, List.map_map]
    rfl
theorem instEquationTerms_embedS (hS : SumSyms S) : ∀ (σ : MatchSubst FN PN) (ps : List EquationTerm),
    EquationTerm.avoidsList (sumNames S) ps = true →
    instEquationTerms (smapS S fv pv σ) ps = ps.map (fun p => (p.inst σ.fn).embedS S fv pv)
  | σ, [], _ => by simp [instEquationTerms]
  | σ, p :: ps, hu => by
    simp only [EquationTerm.avoidsList, Bool.and_eq_true] at hu
    simp [instEquationTerms, instEquationTerm_embedS hS σ p hu.1, instEquationTerms_embedS hS σ ps hu.2]
end

theorem rewrite?_embedS (hd : AtomEmbedding fv pv) (hS : SumSyms S) {r : Equation}
    (hr : r.lhs.avoids (sumNames S) = true ∧ r.rhs.avoids (sumNames S) = true) (f : String)
    {args : List (Semantics.Msg FN PN)} (hargs : ∀ a ∈ args, Canonical S fv pv a) :
    r.rewrite? f (args.map (Semantics.Term.embedS S fv pv)) =
      (r.grewrite? f args).map (Semantics.Term.embedS S fv pv) := by
  unfold Equation.rewrite? Equation.grewrite?
  have hl := hr.1
  cases h : r.lhs using EquationTerm.cases with
  | var n => rfl
  | app g ps =>
    rw [h] at hl
    simp only [EquationTerm.avoids, Bool.and_eq_true] at hl
    by_cases hg : g = f
    · have := matchEquationTerms_embedS hd hS ps args [] hl.2 hargs (by simp)
      simp only [smapS, List.map_nil] at this
      simp only [hg, ↓reduceIte, this]
      cases gmatchs ps args [] with
      | none => rfl
      | some σ => exact congrArg some (instEquationTerm_embedS hS σ r.rhs hr.2)
    · simp [hg]

/-! ### The model and the equations of the theorem -/

/-- How the normalising constructor `app` treats the symbols, for the sum symbols `S`: a sum
    symbol is normalised as a sum (`mkAC`; `mkUnion` and `mkXor` are instances), and any other
    symbol is rewritten at the root with the first equation that matches. -/
structure SumModel (sig : Signature) (S : List ACSym) : Prop where
  syms : SumSyms S
  sum : ∀ s ∈ S, ∀ args : List Bytes, app sig s.name args = mkAC s args
  other : ∀ f, sumOf S f = none → ∀ args : List Bytes, app sig f args =
    match sig.rules.findSome? (fun r => r.rewrite? f args) with
    | some b => b
    | none => node f args

/-- The equations of the theorem's hypotheses: subterm-convergent, they mention no sum symbol,
    and no left-hand side is the unit of a sum symbol. -/
structure SumRules (S : List ACSym) (R : List Equation) : Prop where
  sc : ∀ r ∈ R, r.subtermConvergent R = true
  free : ∀ r ∈ R, r.lhs.avoids (sumNames S) = true ∧ r.rhs.avoids (sumNames S) = true
  unit : ∀ r ∈ R, ∀ g ps, r.lhs = .app g ps → ∀ s ∈ S, s.unit ≠ some g

variable {R : List Equation} {sig : Signature}

theorem SumRules.lhsApp (h : SumRules S R) : ∀ r ∈ R, ∃ g ps, r.lhs = .app g ps :=
  fun r hr => (Equation.subtermConvergent_spec (h.sc r hr)).1

/-- No equation rewrites a sum at the root. -/
theorem SumRules.grewrite?_sum (h : SumRules S R) {s : ACSym} (hs : s ∈ S)
    (args : List (Semantics.Msg FN PN)) : ∀ r ∈ R, r.grewrite? s.name args = none := by
  intro r hr
  obtain ⟨g, ps, hl⟩ := h.lhsApp r hr
  have hg := (h.free r hr).1
  rw [hl] at hg
  have hne : g ≠ s.name := fun e => (EquationTerm.avoids_app hg).1 (e ▸ List.mem_map_of_mem (f := (·.name)) hs)
  unfold Equation.grewrite?
  rw [hl]
  simp [hne]

/-- No equation rewrites a unit. -/
theorem SumRules.grewrite?_unit (h : SumRules S R) {s : ACSym} (hs : s ∈ S) {e : String}
    (hu : s.unit = some e) : ∀ r ∈ R, r.grewrite? e ([] : List (Semantics.Msg FN PN)) = none := by
  intro r hr
  obtain ⟨g, ps, hl⟩ := h.lhsApp r hr
  have hne : g ≠ e := fun e' => h.unit r hr g ps hl s hs (by rw [hu, e'])
  unfold Equation.grewrite?
  rw [hl]
  simp [hne]

theorem irreducible_nest (hR : SumRules S R) {s : ACSym} (hs : s ∈ S) :
    ∀ {L : List (Semantics.Msg FN PN)}, (∀ x ∈ L, Irreducible R x) → Irreducible R (nest s L)
  | [], _ => by
    cases hu : s.unit with
    | none => simp only [nest, hu]; exact irreducible_app hR.lhsApp (hR.grewrite?_sum hs []) (by simp)
    | some e => simp only [nest, hu]; exact irreducible_app hR.lhsApp (hR.grewrite?_unit hs hu) (by simp)
  | [x], h => h x (by simp)
  | x :: y :: r, h => by
    simp only [nest]
    refine irreducible_app hR.lhsApp (hR.grewrite?_sum hs _) ?_
    intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · exact h a (by simp)
    · exact irreducible_nest hR hs (fun z hz => h z (List.mem_cons_of_mem _ hz))

/-- `app` on the values of canonical messages, for a symbol that is not a sum symbol. -/
theorem app_embedS (hd : AtomEmbedding fv pv) (hM : SumModel sig S)
    (hfree : ∀ r ∈ sig.rules, r.lhs.avoids (sumNames S) = true ∧ r.rhs.avoids (sumNames S) = true)
    {f : String} (hf : sumOf S f = none) {args : List (Semantics.Msg FN PN)}
    (hargs : ∀ a ∈ args, Canonical S fv pv a) :
    app sig f (args.map (Semantics.Term.embedS S fv pv)) = (rootNf sig.rules f args).embedS S fv pv := by
  rw [hM.other f hf]
  unfold rootNf
  rw [findSome?_congr_map (fun r hr => rewrite?_embedS hd hM.syms (hfree r hr) f hargs)]
  cases sig.rules.findSome? (fun r => r.grewrite? f args) with
  | some t => rfl
  | none => simp [embedS_app hf]

/-- The value of a unit is the unit. -/
theorem val_unit (hd : AtomEmbedding fv pv) (hM : SumModel sig S) (hR : SumRules S sig.rules)
    {s : ACSym} (hs : s ∈ S) {e : String} (hu : s.unit = some e) :
    (Semantics.Term.app e [] : Semantics.Msg FN PN).val sig fv pv = node e [] := by
  have hf := hM.syms.sumOf_unit hs hu
  have h := app_embedS (fv := fv) (pv := pv) hd hM hR.free hf (args := []) (by simp)
  have hroot : rootNf sig.rules e ([] : List (Semantics.Msg FN PN)) = .app e [] := by
    unfold rootNf
    rw [List.findSome?_eq_none_iff.2 (fun r hr => hR.grewrite?_unit hs hu r hr)]
  simp only [Semantics.Term.val, List.map_nil] at h ⊢
  rw [h, hroot, embedS_app hf]
  rfl

/-! ### Every message has a canonical normal form -/

/-- **Every message's value is the value of a canonical normal form** (`embedS`), and a binary
    message equals that normal form modulo the equations. -/
theorem exists_canonical (hd : AtomEmbedding fv pv) (hM : SumModel sig S) (hR : SumRules S sig.rules) :
    ∀ t : Semantics.Msg FN PN, ∃ m, Canonical S fv pv m ∧ Irreducible sig.rules m ∧
      t.val sig fv pv = m.embedS S fv pv ∧
      (t.SumBinary S → m.SumBinary S ∧ EqE (sig.rules ++ sumEqs S) t m) := by
  have hS := hM.syms
  have hl := hR.lhsApp
  intro t
  induction t using Semantics.Msg.ind with
  | hpub p =>
    exact ⟨.pub p, .pub p, irreducible_atom hl (by simp), by simp [Semantics.Term.val, Semantics.Term.embedS],
      fun _ => ⟨.pub p, .refl _⟩⟩
  | hfresh n =>
    exact ⟨.fresh n, .fresh n, irreducible_atom hl (by simp), by simp [Semantics.Term.val, Semantics.Term.embedS],
      fun _ => ⟨.fresh n, .refl _⟩⟩
  | happ f args ih =>
    classical
    let g : Semantics.Msg FN PN → Semantics.Msg FN PN := fun a => if h : a ∈ args then Classical.choose (ih a h) else a
    have hg : ∀ a ∈ args, Canonical S fv pv (g a) ∧ Irreducible sig.rules (g a) ∧
        a.val sig fv pv = (g a).embedS S fv pv ∧
        (a.SumBinary S → (g a).SumBinary S ∧ EqE (sig.rules ++ sumEqs S) a (g a)) := by
      intro a ha
      simp only [g, ha, dite_true]
      exact Classical.choose_spec (ih a ha)
    have hcanon : ∀ m ∈ args.map g, Canonical S fv pv m := by
      intro m hm; obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hm; exact (hg a ha).1
    have hirr : ∀ m ∈ args.map g, Irreducible sig.rules m := by
      intro m hm; obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hm; exact (hg a ha).2.1
    have hval : (Semantics.Term.app f args).val sig fv pv =
        app sig f ((args.map g).map (Semantics.Term.embedS S fv pv)) := by
      simp only [Semantics.Term.val, List.map_map]
      congr 1
      exact List.map_congr_left (fun a ha => (hg a ha).2.2.1)
    cases hf : sumOf S f with
    | some s =>
      obtain ⟨hs, rfl⟩ := sumOf_some hf
      have hE : ∀ r ∈ s.eqs, r ∈ sig.rules ++ sumEqs S :=
        fun r hr => List.mem_append_right _ (List.mem_flatMap.2 ⟨s, hs, hr⟩)
      -- the elements of the arguments, sorted by their values, equal ones cancelled
      let k := Semantics.Term.embedS S fv pv
      let F := (args.map g).flatMap (nestElems s)
      have hF : ((args.map g).map k).flatMap (acArgs s) = F.map k := by
        rw [List.flatMap_map, List.map_flatMap]
        exact flatMap_congr' (fun m hm => (hcanon m hm).acArgs_embedS hd hS hs)
      have hFel : ∀ x ∈ F, Canonical S fv pv x ∧ x.IsElem s ∧ ∃ m ∈ args.map g, Sub x m := by
        intro x hx
        obtain ⟨m, hm, hxm⟩ := List.mem_flatMap.1 hx
        obtain ⟨h1, h2, -, -⟩ := (hcanon m hm).nestElems_spec hS hs
        exact ⟨h1 x hxm, h2 x hxm, m, hm, sub_of_mem_nestElems hxm⟩
      let K := normBy s k F
      have hKel : ∀ x ∈ K, Canonical S fv pv x ∧ x.IsElem s ∧ ∃ m ∈ args.map g, Sub x m :=
        fun x hx => hFel x (mem_normBy hx)
      have hKmap : K.map k = s.norm (F.map k) := map_normBy s k F
      have hvalK : (Semantics.Term.app s.name args).val sig fv pv = (nest s K).embedS S fv pv := by
        rw [hval, hM.sum s hs, mkAC_eq_ofElems, hF, ← hKmap,
          embedS_nest hd hS hs (fun x hx => (hKel x hx).2.1)]
      have hinj : ∀ a ∈ F, ∀ b ∈ F, k a = k b → a = b :=
        fun a ha b hb e => (hFel a ha).1.embedS_inj hd hS (hFel b hb).1 e
      refine ⟨nest s K, ?_, ?_, hvalK, ?_⟩
      · by_cases hlen : K.length = 1
        · obtain ⟨x, hx⟩ := List.length_eq_one_iff.1 hlen
          have := (hKel x (by simp [hx])).1
          rw [hx]; exact this
        · by_cases hne : s.unit.isSome = true ∧ K = []
          · obtain ⟨e, he⟩ := Option.isSome_iff_exists.1 hne.1
            rw [hne.2]
            simp only [nest, he]
            exact .app e [] (hS.sumOf_unit hs he) (by simp)
          · refine .sum s K hs hlen (fun h1 h2 => hne ⟨h1, h2⟩) (fun x hx => (hKel x hx).1)
              (fun x hx => (hKel x hx).2.1) ?_
            rw [hKmap]
            exact s.norm_ordered _
      · refine irreducible_nest hR hs (fun x hx => ?_)
        obtain ⟨-, -, m, hm, hsub⟩ := hKel x hx
        exact (hirr m hm).sub hsub
      · intro hb
        cases hb with
        | app _ _ hlen hargs =>
          have h2 := hlen s hs rfl
          obtain ⟨a, b, hab⟩ : ∃ a b, args = [a, b] := by
            match args, h2 with
            | [a, b], _ => exact ⟨a, b, rfl⟩
          have ha' : a ∈ args := by simp [hab]
          have hb' : b ∈ args := by simp [hab]
          have ha := (hg a ha').2.2.2 (hargs a ha')
          have hb := (hg b hb').2.2.2 (hargs b hb')
          have hFab : F = nestElems s (g a) ++ nestElems s (g b) := by simp [F, hab]
          refine ⟨sumBinary_nest hS hs ?_ ?_, ?_⟩
          · intro hu
            refine normBy_ne_nil hu ?_
            rw [hFab]
            have := ha.1.nestElems_ne_nil hs hu
            simp [this]
          · intro x hx
            obtain ⟨-, -, m, hm, hsub⟩ := hKel x hx
            simp only [hab, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hm
            rcases hm with rfl | rfl
            · exact ha.1.sub hsub
            · exact hb.1.sub hsub
          · have e1 : EqE (sig.rules ++ sumEqs S) (.app s.name [a, b]) (.app s.name [g a, g b]) :=
              EqE.sum2 _ ha.2 hb.2
            rw [← ((hg a ha').1.nestElems_spec hS hs).2.2.1, ← ((hg b hb').1.nestElems_spec hS hs).2.2.1] at e1
            rw [hab]
            refine e1.trans ((EqE.nest_append hE
              (fun hu => ⟨ha.1.nestElems_ne_nil hs hu, hb.1.nestElems_ne_nil hs hu⟩)).trans ?_)
            rw [← hFab]
            exact EqE.nest_normBy hE k F hinj
    | none =>
      have happ := app_embedS hd hM hR.free hf hcanon
      have hnf : nf sig.rules (.app f (args.map g)) = rootNf sig.rules f (args.map g) := by
        rw [nf_app]
        congr 1
        conv => rhs; rw [← List.map_id (args.map g)]
        exact List.map_congr_left (fun m hm => nf_self_of_irreducible (hirr m hm))
      refine ⟨nf sig.rules (.app f (args.map g)), ?_, nf_irreducible hR.sc _, ?_, ?_⟩
      · rw [hnf]; exact rootNf_presS (canonical_appClosed hS) (Canonical.bot hS) hR.free hf hcanon
      · rw [hval, happ, hnf]
      · intro hb
        have hargsb := sumBinary_appClosed.args f args hf hb
        refine ⟨?_, ?_⟩
        · rw [hnf]
          refine rootNf_presS sumBinary_appClosed (Semantics.Term.SumBinary.bot hS) hR.free hf ?_
          intro m hm
          obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hm
          exact ((hg a ha).2.2.2 (hargsb a ha)).1
        · have h1 := EqE.congr_args (E := sig.rules ++ sumEqs S) f g [] args
            (fun a ha => ((hg a ha).2.2.2 (hargsb a ha)).2)
          simp only [List.nil_append] at h1
          exact h1.trans ((EqE.of_steps (nf_steps sig.rules _)).mono (fun _ h => List.mem_append_left _ h))

end Normaliser

/-! ## Each equation holds of the values -/

section Respects

variable [Bytes.Def] [Bytes.Has AppF]
variable [Bytes.Has Literal.BytesPart.Functor] [Bytes.Has Random.BytesPart.Functor]
variable {fv : FN → Bytes} {pv : PN → Bytes} {S : List ACSym} {sig : Signature}

/-- **Each instance of an equation of the theory has equal values on both sides**: both are
    the value of the normal form (`nf`) of the instance with canonical messages, and these are
    equal by confluence. -/
theorem val_rule_sums (hd : AtomEmbedding fv pv) (hM : SumModel sig S) (hR : SumRules S sig.rules)
    (hc : Confluent FN PN sig.rules) {r : Equation} (hr : r ∈ sig.rules) (θ : Nat → Semantics.Msg FN PN) :
    (r.lhs.inst θ).val sig fv pv = (r.rhs.inst θ).val sig fv pv := by
  classical
  have hS := hM.syms
  have hex := fun n => exists_canonical hd hM hR (θ n)
  let m : Nat → Semantics.Msg FN PN := fun n => Classical.choose (hex n)
  have hm : ∀ n, Canonical S fv pv (m n) ∧ Irreducible sig.rules (m n) ∧
      (θ n).val sig fv pv = (m n).embedS S fv pv :=
    fun n => let h := Classical.choose_spec (hex n); ⟨h.1, h.2.1, h.2.2.1⟩
  have key : ∀ p : EquationTerm, p.avoids (sumNames S) = true →
      (p.inst θ).val sig fv pv = (nf sig.rules (p.inst m)).embedS S fv pv ∧
        Canonical S fv pv (nf sig.rules (p.inst m)) := by
    intro p
    induction p using EquationTerm.ind with
    | hvar n =>
      intro _
      simp only [EquationTerm.inst_var]
      rw [nf_self_of_irreducible (hm n).2.1]
      exact ⟨(hm n).2.2, (hm n).1⟩
    | happ g ps ih =>
      intro hu
      obtain ⟨hg, hps⟩ := EquationTerm.avoids_app hu
      have hgS := sumOf_none_of_not_mem hg
      have hcan : ∀ a ∈ ps.map (fun p => nf sig.rules (p.inst m)), Canonical S fv pv a := by
        intro a ha
        obtain ⟨p, hp, rfl⟩ := List.mem_map.1 ha
        exact (ih p hp (hps p hp)).2
      rw [EquationTerm.inst_app, EquationTerm.inst_app, nf_app, List.map_map]
      refine ⟨?_, rootNf_presS (canonical_appClosed hS) (Canonical.bot hS) hR.free hgS hcan⟩
      simp only [Semantics.Term.val, List.map_map]
      have hv : ps.map ((fun a => a.val sig fv pv) ∘ fun p => p.inst θ) =
          (ps.map (fun p => nf sig.rules (p.inst m))).map (Semantics.Term.embedS S fv pv) := by
        rw [List.map_map]
        exact List.map_congr_left (fun p hp => (ih p hp (hps p hp)).1)
      rw [hv, app_embedS hd hM hR.free hgS hcan]
      rfl
  rw [(key r.lhs (hR.free r hr).1).1, (key r.rhs (hR.free r hr).2).1,
    (eqE_iff_nf hR.sc hc).1 (.step (.root hr m))]

/-- The value of a message is a sum in normal form, for each sum symbol. -/
theorem val_sumNF (hd : AtomEmbedding fv pv) (hM : SumModel sig S) (hR : SumRules S sig.rules)
    {s : ACSym} (hs : s ∈ S) (t : Semantics.Msg FN PN) : SumNF s (t.val sig fv pv) := by
  obtain ⟨m, hm, -, hv, -⟩ := exists_canonical hd hM hR t
  rw [hv]
  exact hm.sumNF hd hM.syms hs

theorem Semantics.ACSym.eqs_eq (s : ACSym) : s.eqs =
    [⟨.app s.name [.var 0, .app s.name [.var 1, .var 2]], .app s.name [.app s.name [.var 0, .var 1], .var 2]⟩,
     ⟨.app s.name [.var 0, .var 1], .app s.name [.var 1, .var 0]⟩] ++
    match s.unit with
    | some e => [⟨.app s.name [.var 0, .app e []], .var 0⟩, ⟨.app s.name [.var 0, .var 0], .app e []⟩]
    | none => [] := rfl

/-- **Each instance of an equation of a sum symbol has equal values on both sides**: the model's
    normal form of a sum does not depend on the order and the nesting of the elements, the unit
    contributes no element, and equal elements cancel. -/
theorem val_sumEq (hd : AtomEmbedding fv pv) (hM : SumModel sig S) (hR : SumRules S sig.rules)
    {s : ACSym} (hs : s ∈ S) {r : Equation} (hr : r ∈ s.eqs) (θ : Nat → Semantics.Msg FN PN) :
    (r.lhs.inst θ).val sig fv pv = (r.rhs.inst θ).val sig fv pv := by
  have hnf := val_sumNF (fv := fv) (pv := pv) hd hM hR hs
  have hsum : ∀ args : List (Semantics.Msg FN PN), (Semantics.Term.app s.name args).val sig fv pv =
      mkAC s (args.map (Semantics.Term.val sig fv pv)) := by
    intro args
    simp only [Semantics.Term.val]
    exact hM.sum s hs _
  rw [ACSym.eqs_eq] at hr
  rcases List.mem_append.1 hr with hr | hr
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · simp only [EquationTerm.inst_var, EquationTerm.inst_app, List.map_cons, List.map_nil, hsum]
      exact mkAC_assoc (hnf _).flat (hnf _).flat (hnf _).flat
    · simp only [EquationTerm.inst_var, EquationTerm.inst_app, List.map_cons, List.map_nil, hsum]
      exact mkAC_comm s _ _
  · cases hu : s.unit with
    | none => rw [hu] at hr; simp at hr
    | some e =>
      rw [hu] at hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      have hunit := val_unit (fv := fv) (pv := pv) hd hM hR hs hu
      rcases hr with rfl | rfl
      · simp only [EquationTerm.inst_var, EquationTerm.inst_app, List.map_cons, List.map_nil, hsum, hunit]
        exact mkAC_unit hu (hnf _)
      · simp only [EquationTerm.inst_var, EquationTerm.inst_app, List.map_cons, List.map_nil, hsum, hunit]
        exact mkAC_self hu _

/-- **The values respect the equations** (all messages, not only binary ones). -/
theorem val_respects_sums (hd : AtomEmbedding fv pv) (hM : SumModel sig S) (hR : SumRules S sig.rules)
    (hc : Confluent FN PN sig.rules) {t u : Semantics.Msg FN PN} (h : EqE (sig.rules ++ sumEqs S) t u) :
    t.val sig fv pv = u.val sig fv pv := by
  induction h with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | step hs =>
    induction hs with
    | arg f pre post _ ih => simp only [Semantics.Term.val, List.map_append, List.map_cons, ih]
    | root hr θ =>
      rcases List.mem_append.1 hr with hr | hr
      · exact val_rule_sums hd hM hR hc hr θ
      · obtain ⟨s, hs, hrs⟩ := List.mem_flatMap.1 hr
        exact val_sumEq hd hM hR hs hrs θ

/-- **The values decide the equations**, for binary messages. -/
theorem eqE_of_val_eq_sums (hd : AtomEmbedding fv pv) (hM : SumModel sig S) (hR : SumRules S sig.rules)
    {t u : Semantics.Msg FN PN} (ht : t.SumBinary S) (hu : u.SumBinary S)
    (h : t.val sig fv pv = u.val sig fv pv) : EqE (sig.rules ++ sumEqs S) t u := by
  obtain ⟨mt, hmt, -, hvt, hbt⟩ := exists_canonical hd hM hR t
  obtain ⟨mu, hmu, -, hvu, hbu⟩ := exists_canonical hd hM hR u
  have he : mt = mu := hmt.embedS_inj hd hM.syms hmu (hvt.symm.trans (h.trans hvu))
  subst he
  exact (hbt ht).2.trans (hbu hu).2.symm

/-- **The normaliser decides the equational theory of sums.** For sum symbols `S` that the model
    normalises as sums (`SumModel`), and subterm-convergent, confluent equations that mention no
    sum symbol and do not rewrite a unit (`SumRules`), two messages whose sums have two arguments
    have the same value iff they are equal modulo the equations of the theory and those of the
    sum symbols. -/
theorem val_eq_iff_eqE_sums (hd : AtomEmbedding fv pv) (hM : SumModel sig S) (hR : SumRules S sig.rules)
    (hc : Confluent FN PN sig.rules) {t u : Semantics.Msg FN PN} (ht : t.SumBinary S) (hu : u.SumBinary S) :
    t.val sig fv pv = u.val sig fv pv ↔ EqE (sig.rules ++ sumEqs S) t u :=
  ⟨eqE_of_val_eq_sums hd hM hR ht hu, val_respects_sums hd hM hR hc⟩

/-! ### Canonical normal forms are their own values, and values can be taken apart -/

theorem Semantics.ACSym.Ordered.tail {s : ACSym} {a : Bytes} {l : List Bytes} (h : s.Ordered (a :: l)) :
    s.Ordered l := by
  unfold ACSym.Ordered at h ⊢
  split at h
  · rename_i hu; simp only [hu, ↓reduceIte]; exact (List.pairwise_cons.1 h).2
  · rename_i hu; simp only [hu]; exact (List.pairwise_cons.1 h).2

/-- The value of a chain of elements that are their own values, in order, is the chain. -/
theorem val_nest (hd : AtomEmbedding fv pv) (hM : SumModel sig S) (hR : SumRules S sig.rules)
    {s : ACSym} (hs : s ∈ S) : ∀ {L : List (Semantics.Msg FN PN)}, (∀ x ∈ L, x.IsElem s) →
      (∀ x ∈ L, x.val sig fv pv = x.embedS S fv pv) → s.Ordered (L.map (Semantics.Term.embedS S fv pv)) →
      (nest s L).val sig fv pv = (nest s L).embedS S fv pv
  | [], _, _, _ => by
    cases hu : s.unit with
    | none =>
      simp only [nest, hu]
      rw [embedS_sum hM.syms hs]
      simp only [Semantics.Term.val, List.map_nil, List.flatMap_nil]
      rw [hM.sum s hs, mkAC_eq_ofElems]
      simp only [List.flatMap_nil]
      rw [ACSym.norm_of_ordered s.ordered_nil, ACSym.ofElems_nil_none hu]
    | some e =>
      simp only [nest, hu]
      rw [val_unit hd hM hR hs hu, embedS_app (hM.syms.sumOf_unit hs hu)]
      rfl
  | [x], _, hv, _ => by simp only [nest]; exact hv x (by simp)
  | x :: y :: r, he, hv, ho => by
    have ih := val_nest hd hM hR hs (L := y :: r) (fun z hz => he z (List.mem_cons_of_mem _ hz))
      (fun z hz => hv z (List.mem_cons_of_mem _ hz)) (ACSym.Ordered.tail ho)
    rw [embedS_nest hd hM.syms hs he]
    have hval : (nest s (x :: y :: r)).val sig fv pv =
        mkAC s [x.val sig fv pv, (nest s (y :: r)).val sig fv pv] := by
      simp only [nest, Semantics.Term.val, List.map_cons, List.map_nil]
      exact hM.sum s hs _
    rw [hval, hv x (by simp), ih, mkAC_eq_ofElems]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [acArgs_embedS_of_isElem hd hM.syms hs (he x (by simp)),
      acArgs_embedS_nest hd hM.syms hs (L := y :: r) (fun z hz => he z (List.mem_cons_of_mem _ hz))]
    have e : [x.embedS S fv pv] ++ (y :: r).map (Semantics.Term.embedS S fv pv) =
        (x :: y :: r).map (Semantics.Term.embedS S fv pv) := rfl
    rw [e, ACSym.norm_of_ordered ho]

/-- **The value of a canonical irreducible message is its embedding**: the canonical irreducible
    messages are the normal forms of the model. -/
theorem Canonical.val_eq (hd : AtomEmbedding fv pv) (hM : SumModel sig S) (hR : SumRules S sig.rules)
    {m : Semantics.Msg FN PN} (h : Canonical S fv pv m) :
    Irreducible sig.rules m → m.val sig fv pv = m.embedS S fv pv := by
  induction h with
  | fresh n => intro _; simp [Semantics.Term.val, Semantics.Term.embedS]
  | pub p => intro _; simp [Semantics.Term.val, Semantics.Term.embedS]
  | app f args hf ha ih =>
    intro hirr
    have hargs : args.map (fun a => a.val sig fv pv) = args.map (Semantics.Term.embedS S fv pv) :=
      List.map_congr_left (fun a ha' => ih a ha' (hirr.sub (.arg ha' (.refl _))))
    have hroot : rootNf sig.rules f args = .app f args := by
      unfold rootNf
      split
      · next t ht =>
        obtain ⟨r, hr, hrw⟩ := List.exists_of_findSome?_eq_some ht
        obtain ⟨_, _, σ, _, _, rfl, hi⟩ := Equation.grewrite?_some hrw
        have hstep : Step sig.rules (.app f args) (r.rhs.inst σ.fn) := by
          rw [← hi]; exact .root hr σ.fn
        exact absurd hstep (hirr _)
      · rfl
    simp only [Semantics.Term.val]
    rw [hargs, app_embedS hd hM hR.free hf ha, hroot]
  | sum s L hs hl hne hc he ho ih =>
    intro hirr
    refine val_nest hd hM hR hs he (fun x hx => ih x hx (hirr.sub ?_)) ho
    exact sub_of_mem_nestElems (s := s) (by rw [nestElems_nest he]; exact hx)

/-- **Taking an application apart.** If an application `f(bs)` of a symbol that is not a sum
    symbol is the value of a message `t`, the arguments `bs` are the values of messages `ms`.
    These are canonical normal forms, and if `t` is binary, they are binary and `t` equals
    `f(ms)` modulo the equations. -/
theorem val_node_inv (hd : AtomEmbedding fv pv) (hM : SumModel sig S) (hR : SumRules S sig.rules)
    {f : String} (hf : sumOf S f = none) {bs : List Bytes} {t : Semantics.Msg FN PN}
    (h : t.val sig fv pv = node f bs) :
    ∃ ms : List (Semantics.Msg FN PN), bs = ms.map (Semantics.Term.val sig fv pv) ∧
      (∀ m ∈ ms, Canonical S fv pv m ∧ Irreducible sig.rules m) ∧
      (t.SumBinary S → (∀ m ∈ ms, m.SumBinary S) ∧ EqE (sig.rules ++ sumEqs S) t (.app f ms)) := by
  have hS := hM.syms
  obtain ⟨m, hm, hirr, hv, hb⟩ := exists_canonical hd hM hR t
  rw [hv] at h
  cases hm with
  | fresh n =>
    have := congrArg (fun b => b.view? AppF) h
    simp [Semantics.Term.embedS, hd.fv_app, node_view] at this
  | pub p =>
    have := congrArg (fun b => b.view? AppF) h
    simp [Semantics.Term.embedS, hd.pv_app, node_view] at this
  | app g args hg ha =>
    rw [embedS_app hg] at h
    obtain ⟨rfl, rfl⟩ := node_inj h
    have hirr' : ∀ a ∈ args, Irreducible sig.rules a := fun a ha' => hirr.sub (.arg ha' (.refl _))
    refine ⟨args, ?_, fun a ha' => ⟨ha a ha', hirr' a ha'⟩, fun ht => ?_⟩
    · exact (List.map_congr_left (fun a ha' => (ha a ha').val_eq hd hM hR (hirr' a ha'))).symm
    · exact ⟨fun a ha' => (hb ht).1.sub (.arg ha' (.refl _)), (hb ht).2⟩
  | sum s L hs hl hne _ he _ =>
    rw [embedS_nest_node hd hS hs he hl hne] at h
    obtain ⟨rfl, -⟩ := node_inj h
    rw [hS.sumOf_name hs] at hf
    cases hf

/-- **Taking a sum apart.** If a sum `f(bs)` of a sum symbol is the value of a message `t`, its
    elements `bs` are the values of messages `ms`. These are canonical normal forms, none is a
    sum of the same symbol or its unit, and if `t` is binary, they are binary and `t` equals the
    chain of `ms` modulo the equations. -/
theorem val_sum_inv (hd : AtomEmbedding fv pv) (hM : SumModel sig S) (hR : SumRules S sig.rules)
    {s : ACSym} (hs : s ∈ S) {bs : List Bytes} {t : Semantics.Msg FN PN}
    (h : t.val sig fv pv = node s.name bs) :
    ∃ ms : List (Semantics.Msg FN PN), bs = ms.map (Semantics.Term.val sig fv pv) ∧
      (∀ m ∈ ms, Canonical S fv pv m ∧ Irreducible sig.rules m ∧ m.IsElem s) ∧
      (t.SumBinary S → (∀ m ∈ ms, m.SumBinary S) ∧ EqE (sig.rules ++ sumEqs S) t (nest s ms)) := by
  have hS := hM.syms
  obtain ⟨m, hm, hirr, hv, hb⟩ := exists_canonical hd hM hR t
  obtain ⟨h1, h2, h3, -⟩ := hm.nestElems_spec hS hs
  have hirr' : ∀ x ∈ nestElems s m, Irreducible sig.rules x := fun x hx => hirr.sub (sub_of_mem_nestElems hx)
  have hargs := hm.acArgs_embedS hd hS hs
  rw [← hv, h, acArgs_sum] at hargs
  refine ⟨nestElems s m, ?_, fun x hx => ⟨h1 x hx, hirr' x hx, h2 x hx⟩, fun ht => ?_⟩
  · rw [hargs]
    exact (List.map_congr_left (fun x hx => (h1 x hx).val_eq hd hM hR (hirr' x hx))).symm
  · refine ⟨fun x hx => (hb ht).1.sub (sub_of_mem_nestElems hx), ?_⟩
    rw [h3]
    exact (hb ht).2

end Respects

/-! ## The built-ins `xor` and `multiset`

  We instantiate the theorem for the sum symbols of the built-ins of a signature
  (`Signature.sums`): `XOR` with the unit `zero` and, with the built-in `multiset`, `+`. The
  equations are then the equations of the signature as the book states them
  (`Signature.equations`). -/

section Xor

variable [Bytes.Def] [Bytes.Has AppF]
variable [Bytes.Has Literal.BytesPart.Functor] [Bytes.Has Random.BytesPart.Functor]
variable {fv : FN → Bytes} {pv : PN → Bytes} {sig : Signature}

/-- The model's normal form of a multiset union is that of the sum symbol `+`. -/
theorem mkAC_unionSym : mkAC unionSym = mkUnion := by
  funext args
  have hargs : acArgs unionSym = unionArgs := by
    funext b
    unfold acArgs unionArgs
    cases b.view? AppF with
    | none => rfl
    | some x => simp [unionSym]
  unfold mkAC mkUnion
  rw [hargs]
  simp only [unionSym, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
  generalize (args.flatMap unionArgs).mergeSort (fun a b => compare a b != .gt) = l
  rcases l with _ | ⟨x, _ | ⟨y, l⟩⟩ <;> rfl

/-- The model's normal form of an exclusive-or is that of the sum symbol `XOR` with the unit
    `zero`. -/
theorem mkAC_xorSym : mkAC xorSym = mkXor := by
  funext args
  have hargs : acArgs xorSym = xorArgs := by
    funext b
    unfold acArgs xorArgs
    cases b.view? AppF with
    | none => rfl
    | some x => simp [xorSym, eq_comm]
  unfold mkAC mkXor
  rw [hargs]
  simp only [xorSym, Option.isSome_some, ↓reduceIte]
  generalize xorCancel ((args.flatMap xorArgs).mergeSort (fun a b => compare a b != .gt)) = l
  rcases l with _ | ⟨x, _ | ⟨y, l⟩⟩ <;> rfl

theorem Semantics.Signature.mem_sums {sig : Signature} {s : ACSym} (h : s ∈ sig.sums) :
    (s = unionSym ∧ sig.multiset = true) ∨ (s = xorSym ∧ sig.xor = true) := by
  unfold Signature.sums at h
  rcases List.mem_append.1 h with h | h
  · cases hms : sig.multiset with
    | false => simp [hms] at h
    | true => simp [hms] at h; exact .inl ⟨h, rfl⟩
  · cases hx : sig.xor with
    | false => simp [hx] at h
    | true => simp [hx] at h; exact .inr ⟨h, rfl⟩

/-- A symbol other than `union` and `xor` is not a sum symbol of the built-ins. -/
theorem Semantics.Signature.sumOf_sums_none (sig : Signature) {f : String} (h1 : f ≠ "union") (h2 : f ≠ "xor") :
    sumOf sig.sums f = none := by
  refine sumOf_none.2 fun s hs hn => ?_
  rcases Signature.mem_sums hs with ⟨rfl, -⟩ | ⟨rfl, -⟩
  · exact h1 hn.symm
  · exact h2 hn.symm

theorem Semantics.Signature.sumSyms_sums (sig : Signature) : SumSyms sig.sums where
  name_inj := by
    intro s hs s' hs' h
    rcases Signature.mem_sums hs with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;>
      rcases Signature.mem_sums hs' with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> first | rfl | (simp [unionSym, xorSym] at h)
  unit_ne := by
    intro s hs s' hs'
    rcases Signature.mem_sums hs with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;>
      rcases Signature.mem_sums hs' with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp [unionSym, xorSym]
  bot_ne := by
    intro s hs
    rcases Signature.mem_sums hs with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp [unionSym, xorSym]

/-- **The model normalises the sum symbols of the built-ins as sums**, for a signature without
    Diffie-Hellman and without user-defined AC symbols. -/
theorem Semantics.Signature.sumModel (hdh : sig.dh = false) (hac : sig.ac = []) : SumModel sig sig.sums where
  syms := sig.sumSyms_sums
  sum := by
    intro s hs args
    rcases Signature.mem_sums hs with ⟨rfl, hms⟩ | ⟨rfl, hx⟩
    · rw [mkAC_unionSym]
      simp [app, hms, unionSym]
    · rw [mkAC_xorSym]
      simp [app, hx, hdh, xorSym]
  other := by
    intro f hf args
    have hne := sumOf_none.1 hf
    have h1 : (sig.multiset && decide (f = "union")) = false := by
      cases hms : sig.multiset with
      | false => rfl
      | true =>
        have : unionSym.name ≠ f := hne unionSym (by simp [Signature.sums, hms])
        simpa [unionSym, eq_comm] using this
    have h2 : (sig.xor && decide (f = "xor")) = false := by
      cases hx : sig.xor with
      | false => rfl
      | true =>
        have : xorSym.name ≠ f := hne xorSym (by simp [Signature.sums, hx])
        simpa [xorSym, eq_comm] using this
    unfold app
    simp only [h1, h2, hdh, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Signature.acSym?, hac,
      List.find?_nil]
    cases sig.rules.findSome? (fun r => r.rewrite? f args) <;> rfl

/-- No equation mentions `union`, `xor` or `zero` (decidable, e.g. by `decide`). -/
def Semantics.Signature.xorFree (sig : Signature) : Bool :=
  sig.rules.all fun r => r.lhs.avoids ["union", "xor", "zero"] && r.rhs.avoids ["union", "xor", "zero"]

/-- Subterm-convergent equations that mention none of `union`, `xor` and `zero` are equations of
    the theorem's hypotheses. -/
theorem Semantics.Signature.sumRules (hsc : sig.subtermConvergent = true) (hxf : sig.xorFree = true) :
    SumRules sig.sums sig.rules where
  sc := by simpa [Signature.subtermConvergent] using hsc
  free := by
    intro r hr
    have h := List.all_eq_true.1 hxf r hr
    simp only [Bool.and_eq_true] at h
    have hN : ∀ f ∈ sumNames sig.sums, f ∈ ["union", "xor", "zero"] := by
      intro f hf
      obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hf
      rcases Signature.mem_sums hs with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp [unionSym, xorSym]
    exact ⟨EquationTerm.avoids_mono hN _ h.1, EquationTerm.avoids_mono hN _ h.2⟩
  unit := by
    intro r hr g ps hl s hs
    have h := List.all_eq_true.1 hxf r hr
    simp only [Bool.and_eq_true] at h
    rw [hl] at h
    have hg := (EquationTerm.avoids_app h.1).1
    rcases Signature.mem_sums hs with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · simp [unionSym]
    · intro e
      simp only [xorSym, Option.some.injEq] at e
      exact hg (by simp [← e])

/-- The equations of a signature without Diffie-Hellman, user-defined AC symbols and natural
    numbers are the equations that the theory states and those of the sum symbols of its
    built-ins. -/
theorem Semantics.Signature.equations_eq_sums (hdh : sig.dh = false) (hac : sig.ac = [])
    (hnat : sig.nat = false) (r : Equation) : r ∈ sig.equations ↔ r ∈ sig.stated ++ sumEqs sig.sums := by
  unfold Signature.equations Signature.sums sumEqs
  cases sig.multiset <;> cases sig.xor <;> simp [hdh, hac, hnat, xorSym_eqs, unionSym_eqs] <;> grind

/-- They generate the same equational theory as the rules of the signature with the equations
    of the sum symbols, if the derived rules follow (`Signature.derivedFollow`,
    `Equations/DerivedRules.lean`). -/
theorem Semantics.Signature.eqE_equations_sums (hder : sig.derivedFollow = true) (hdh : sig.dh = false)
    (hac : sig.ac = []) (hnat : sig.nat = false) {a b : Semantics.Msg FN PN} :
    Tamarin.EqE sig.equations a b ↔ Tamarin.EqE (sig.rules ++ sumEqs sig.sums) a b :=
  Signature.eqE_equations hder (Signature.equations_eq_sums hdh hac hnat)

/-- **The values respect the equations** of the built-ins `xor` and `multiset`, for all
    messages: messages that are equal modulo the equations of the signature have the same
    value. -/
theorem val_respects_xor (hd : AtomEmbedding fv pv) (hdh : sig.dh = false) (hac : sig.ac = [])
    (hnat : sig.nat = false)
    (hder : sig.derivedFollow = true)
    (hsc : sig.subtermConvergent = true) (hxf : sig.xorFree = true) (hc : Confluent FN PN sig.rules)
    {t u : Semantics.Msg FN PN} (h : EqE sig.equations t u) : t.val sig fv pv = u.val sig fv pv := by
  rw [Signature.eqE_equations_sums hder hdh hac hnat] at h
  exact val_respects_sums hd (Signature.sumModel hdh hac) (Signature.sumRules hsc hxf) hc h

/-- **The values decide the equations** of the built-ins `xor` and `multiset`, for messages whose
    sums have two arguments: such messages with the same value are equal modulo the equations of
    the signature. -/
theorem eqE_of_val_eq_xor (hd : AtomEmbedding fv pv) (hdh : sig.dh = false) (hac : sig.ac = [])
    (hnat : sig.nat = false)
    (hder : sig.derivedFollow = true)
    (hsc : sig.subtermConvergent = true) (hxf : sig.xorFree = true) {t u : Semantics.Msg FN PN}
    (ht : t.SumBinary sig.sums) (hu : u.SumBinary sig.sums) (h : t.val sig fv pv = u.val sig fv pv) :
    EqE sig.equations t u := by
  rw [Signature.eqE_equations_sums hder hdh hac hnat]
  exact eqE_of_val_eq_sums hd (Signature.sumModel hdh hac) (Signature.sumRules hsc hxf) ht hu h

/-- **The normaliser decides the equational theory of exclusive-or**, alone or together with
    the multiset union. For subterm-convergent, confluent equations that mention none of `union`,
    `xor` and `zero`, two messages whose sums have two arguments have the same value iff they are
    equal modulo the equations of the signature: its own equations, associativity and
    commutativity of `XOR`, `x XOR zero = x`, `x XOR x = zero` and, with the built-in `multiset`,
    associativity and commutativity of `+`. -/
theorem val_eq_iff_eqE_xor (hd : AtomEmbedding fv pv) (hdh : sig.dh = false) (hac : sig.ac = [])
    (hnat : sig.nat = false)
    (hder : sig.derivedFollow = true)
    (hsc : sig.subtermConvergent = true) (hxf : sig.xorFree = true) (hc : Confluent FN PN sig.rules)
    {t u : Semantics.Msg FN PN} (ht : t.SumBinary sig.sums) (hu : u.SumBinary sig.sums) :
    t.val sig fv pv = u.val sig fv pv ↔ EqE sig.equations t u :=
  ⟨eqE_of_val_eq_xor hd hdh hac hnat hder hsc hxf ht hu, val_respects_xor hd hdh hac hnat hder hsc hxf hc⟩

/-- **Canonical forms** for the built-ins `xor` and `multiset`: every message has a canonical
    normal form with the same value, and a message whose sums have two arguments equals it
    modulo the equations of the signature. (`Canonical.embedS_inj`: canonical messages with the
    same value are equal.) -/
theorem exists_canonical_xor (hd : AtomEmbedding fv pv) (hdh : sig.dh = false) (hac : sig.ac = [])
    (hnat : sig.nat = false) (hder : sig.derivedFollow = true)
    (hsc : sig.subtermConvergent = true) (hxf : sig.xorFree = true) (t : Semantics.Msg FN PN) :
    ∃ m, Canonical sig.sums fv pv m ∧ Irreducible sig.rules m ∧
      t.val sig fv pv = m.embedS sig.sums fv pv ∧ m.val sig fv pv = m.embedS sig.sums fv pv ∧
      (t.SumBinary sig.sums → m.SumBinary sig.sums ∧ EqE sig.equations t m) := by
  have hM := Signature.sumModel hdh hac
  have hR := Signature.sumRules hsc hxf
  obtain ⟨m, hm, hirr, hv, hb⟩ := exists_canonical hd hM hR t
  simp only [Signature.eqE_equations_sums hder hdh hac hnat]
  exact ⟨m, hm, hirr, hv, hm.val_eq hd hM hR hirr, hb⟩

/-- **Taking an application apart**, for the built-ins `xor` and `multiset`: if `f(bs)`, for a
    symbol `f` other than `xor` (and `union`, with the built-in `multiset`), is the value of a
    message `t`, then `bs` are the values of messages `ms`; if the sums in `t` have two
    arguments, so have those in `ms`, and `t` equals `f(ms)` modulo the equations of the
    signature. -/
theorem val_node_inv_xor (hd : AtomEmbedding fv pv) (hdh : sig.dh = false) (hac : sig.ac = [])
    (hnat : sig.nat = false) (hder : sig.derivedFollow = true)
    (hsc : sig.subtermConvergent = true) (hxf : sig.xorFree = true) {f : String}
    (hf : sumOf sig.sums f = none) {bs : List Bytes} {t : Semantics.Msg FN PN}
    (h : t.val sig fv pv = node f bs) :
    ∃ ms : List (Semantics.Msg FN PN), bs = ms.map (Semantics.Term.val sig fv pv) ∧
      (t.SumBinary sig.sums → (∀ m ∈ ms, m.SumBinary sig.sums) ∧ EqE sig.equations t (.app f ms)) := by
  obtain ⟨ms, h1, -, h3⟩ :=
    val_node_inv hd (Signature.sumModel hdh hac) (Signature.sumRules hsc hxf) hf h
  simp only [Signature.eqE_equations_sums hder hdh hac hnat]
  exact ⟨ms, h1, h3⟩

/-- For a symbol that is not a sum symbol and not at the root of an equation, `app` builds the
    application as it is. -/
theorem app_eq_node_of_sums (hdh : sig.dh = false) (hac : sig.ac = []) {f : String}
    (hf : sumOf sig.sums f = none) (hroot : ∀ r ∈ sig.rules, ∀ g ps, r.lhs = .app g ps → g ≠ f)
    (bs : List Bytes) : app sig f bs = node f bs := by
  rw [(Signature.sumModel hdh hac).other f hf]
  have : sig.rules.findSome? (fun r => r.rewrite? f bs) = none := by
    apply List.findSome?_eq_none_iff.2
    intro r hr
    unfold Equation.rewrite?
    cases hl : r.lhs using EquationTerm.cases with
    | var n => rfl
    | app g ps => simp [hroot r hr g ps hl]
  rw [this]

end Xor

/-! ## User-defined AC symbols

  A function symbol that a theory declares with the attribute `[AC]` (`sig.ac`) is a sum symbol
  too: `app` normalises it with `mkAC`, as a multiset union if it has no unit and as an
  exclusive-or if it has one. So the theorem holds for the sum symbols of the built-ins together
  with the user-defined ones, with the equations `ACSym.eqs` of each. (For a user-defined AC
  symbol with an element destructor, `ACSym.elem`, the model has no equation, and neither have
  the equations here.) -/

section UserAC

variable [Bytes.Def] [Bytes.Has AppF]
variable [Bytes.Has Literal.BytesPart.Functor] [Bytes.Has Random.BytesPart.Functor]
variable {fv : FN → Bytes} {pv : PN → Bytes} {sig : Signature}

/-- **The model normalises the sum symbols of the built-ins and the user-defined AC symbols as
    sums**, for a signature without Diffie-Hellman whose equations do not have a user-defined AC
    symbol at the root of a left-hand side. -/
theorem Semantics.Signature.sumModel_ac (hdh : sig.dh = false) (hS : SumSyms (sig.sums ++ sig.ac))
    (hroot : ∀ r ∈ sig.rules, ∀ g ps, r.lhs = .app g ps → ∀ s ∈ sig.ac, s.name ≠ g) :
    SumModel sig (sig.sums ++ sig.ac) where
  syms := hS
  sum := by
    intro s hs args
    by_cases hb : s ∈ sig.sums
    · rcases Signature.mem_sums hb with ⟨rfl, hms⟩ | ⟨rfl, hx⟩
      · rw [mkAC_unionSym]
        simp [app, hms, unionSym]
      · rw [mkAC_xorSym]
        simp [app, hx, hdh, xorSym]
    · have hsac : s ∈ sig.ac := (List.mem_append.1 hs).resolve_left hb
      have h1 : (sig.multiset && decide (s.name = "union")) = false := by
        cases hms : sig.multiset with
        | false => rfl
        | true =>
          have hu : unionSym ∈ sig.sums := by simp [Signature.sums, hms]
          have : s.name ≠ "union" := fun e =>
            hb (by rw [hS.name_inj s hs unionSym (List.mem_append_left _ hu) e]; exact hu)
          simpa using this
      have h2 : (sig.xor && decide (s.name = "xor")) = false := by
        cases hx : sig.xor with
        | false => rfl
        | true =>
          have hu : xorSym ∈ sig.sums := by simp [Signature.sums, hx]
          have : s.name ≠ "xor" := fun e =>
            hb (by rw [hS.name_inj s hs xorSym (List.mem_append_left _ hu) e]; exact hu)
          simpa using this
      have h3 : sig.rules.findSome? (fun r => r.rewrite? s.name args) = none := by
        apply List.findSome?_eq_none_iff.2
        intro r hr
        unfold Equation.rewrite?
        cases hl : r.lhs using EquationTerm.cases with
        | var n => rfl
        | app g ps => simp [Ne.symm (hroot r hr g ps hl s hsac)]
      have h4 : sig.acSym? s.name = some s := by
        show sumOf sig.ac s.name = some s
        cases h : sumOf sig.ac s.name with
        | none => exact absurd rfl (sumOf_none.1 h s hsac)
        | some s' =>
          obtain ⟨hs', hn⟩ := sumOf_some h
          rw [hS.name_inj s' (List.mem_append_right _ hs') s hs hn]
      unfold app
      simp only [h1, h2, hdh, Bool.false_and, Bool.false_eq_true, ↓reduceIte, h3, h4]
  other := by
    intro f hf args
    have hne := sumOf_none.1 hf
    have h1 : (sig.multiset && decide (f = "union")) = false := by
      cases hms : sig.multiset with
      | false => rfl
      | true =>
        have : unionSym.name ≠ f := hne unionSym (List.mem_append_left _ (by simp [Signature.sums, hms]))
        simpa [unionSym, eq_comm] using this
    have h2 : (sig.xor && decide (f = "xor")) = false := by
      cases hx : sig.xor with
      | false => rfl
      | true =>
        have : xorSym.name ≠ f := hne xorSym (List.mem_append_left _ (by simp [Signature.sums, hx]))
        simpa [xorSym, eq_comm] using this
    have h5 : sig.acSym? f = none :=
      sumOf_none.2 fun s hs => hne s (List.mem_append_right _ hs)
    unfold app
    simp only [h1, h2, hdh, Bool.false_and, Bool.false_eq_true, ↓reduceIte, h5]
    cases sig.rules.findSome? (fun r => r.rewrite? f args) <;> rfl

/-- **The normaliser decides the equational theory of the sum symbols of a signature**: those of
    the built-ins `xor` and `multiset` and the user-defined AC symbols. The hypotheses on the
    equations are `SumRules`: subterm-convergent, they mention no sum symbol, and no left-hand
    side is a unit. -/
theorem val_eq_iff_eqE_ac (hd : AtomEmbedding fv pv) (hdh : sig.dh = false)
    (hS : SumSyms (sig.sums ++ sig.ac)) (hR : SumRules (sig.sums ++ sig.ac) sig.rules)
    (hc : Confluent FN PN sig.rules) {t u : Semantics.Msg FN PN} (ht : t.SumBinary (sig.sums ++ sig.ac))
    (hu : u.SumBinary (sig.sums ++ sig.ac)) :
    t.val sig fv pv = u.val sig fv pv ↔ EqE (sig.rules ++ sumEqs (sig.sums ++ sig.ac)) t u := by
  refine val_eq_iff_eqE_sums hd (Signature.sumModel_ac hdh hS ?_) hR hc ht hu
  intro r hr g ps hl s hs e
  have h := (hR.free r hr).1
  rw [hl] at h
  exact (EquationTerm.avoids_app h).1 (e ▸ List.mem_map_of_mem (f := (·.name)) (List.mem_append_right _ hs))

end UserAC

/-! ## Messages built from the signature are binary -/

/-- Every declared sum symbol of the built-ins has two arguments (as the built-ins declare them;
    decidable, e.g. by `decide`). -/
def Semantics.Signature.sumsBinary (sig : Signature) : Bool :=
  sig.funs.all fun f => sig.sums.all fun s => s.name != f.name || f.arity == 2

/-- In a message built from a signature whose sum symbols have two arguments, every sum has two
    arguments. -/
theorem Semantics.Msg.Built.sumBinary {sig : Signature} (h2 : sig.sumsBinary = true)
    {t : Semantics.Msg FN PN} (h : Semantics.Msg.Built sig t) : t.SumBinary sig.sums := by
  induction h with
  | fresh n => exact .fresh n
  | pub p => exact .pub p
  | app f args hs _ ih =>
    refine .app f args (fun s hsS hn => ?_) ih
    simp only [Signature.hasSym, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hs
    obtain ⟨sym, hsym, hname, harity⟩ := hs
    have := List.all_eq_true.1 (List.all_eq_true.1 h2 sym hsym) s hsS
    simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at this
    rcases this with h1 | h1
    · exact absurd (hn.trans hname.symm) h1
    · omega
  | nat t _ hn =>
    -- a number has no sum of `+` or `XOR`
    induction hn with
    | one =>
      refine .app _ _ (fun s hsS hn => ?_) (by simp)
      have hs' : s = unionSym ∨ s = xorSym := by
        simp only [Signature.sums, List.mem_append] at hsS
        rcases hsS with h | h <;> split at h <;> simp at h <;> simp [h]
      rcases hs' with rfl | rfl <;> simp [unionSym, xorSym] at hn
    | plus _ _ iha ihb =>
      exact .app _ _ (fun _ _ _ => rfl) (fun x hx => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl <;> assumption)

/-- With the multiset union as the only sum symbol, the messages whose sums have two arguments
    are the binary messages of `NormaliseMultiset.lean`. -/
theorem Semantics.Term.sumBinary_union_iff {t : Semantics.Msg FN PN} : t.SumBinary [unionSym] ↔ t.Binary := by
  constructor
  · intro h
    induction h with
    | fresh n => exact .fresh n
    | pub p => exact .pub p
    | app f args hl _ ih => exact .app f args (fun hf => hl unionSym (by simp) hf.symm) ih
  · intro h
    induction h with
    | fresh n => exact .fresh n
    | pub p => exact .pub p
    | app f args hl _ ih =>
      refine .app f args (fun s hs hn => ?_) ih
      simp only [List.mem_singleton] at hs
      subst hs
      exact hl hn.symm

/-! ## Ground terms with numbers and strings (`GTerm`) -/

section GTermValues

variable [Bytes.Def] [Bytes.Has AppF]
variable [Bytes.Has Literal.BytesPart.Functor] [Bytes.Has Random.BytesPart.Functor]

/-- **The normaliser decides the equational theory of exclusive-or** (for `GTerm`, the terms of
    the replay and of `normtest`). -/
theorem eval_eq_iff_eqE_xor (hd : AtomsDisjoint) {sig : Signature} (hdh : sig.dh = false)
    (hac : sig.ac = []) (hnat : sig.nat = false) (hder : sig.derivedFollow = true)
    (hsc : sig.subtermConvergent = true) (hxf : sig.xorFree = true)
    (hc : Confluent Nat String sig.rules) {t u : GTerm} (ht : t.SumBinary sig.sums)
    (hu : u.SumBinary sig.sums) : t.eval sig = u.eval sig ↔ EqE sig.equations t u := by
  rw [GTerm.eval_eq_val, GTerm.eval_eq_val]
  exact val_eq_iff_eqE_xor hd.embedding hdh hac hnat hder hsc hxf hc ht hu

end GTermValues

/-! ## Example: the hypotheses on the signature are decided per theory

  For a theory with the built-ins `xor`, `multiset`, `symmetric-encryption` and `hashing`, the
  hypotheses on the signature that are new in this file hold by `decide`. (Subterm convergence
  and confluence are the hypotheses of `val_eq_iff_eqE` too, design document §15.8.) -/

section Example

/-- The signature of `builtins: xor, multiset, symmetric-encryption, hashing`. -/
private def exampleSigXor : Signature :=
  Signature.exclusiveOr.merge
    (Signature.multisets.merge (Signature.pairing.merge (Signature.symmetricEncryption.merge Signature.hashing)))

example : exampleSigXor.xor = true ∧ exampleSigXor.multiset = true ∧ exampleSigXor.dh = false ∧
    exampleSigXor.ac = [] ∧ exampleSigXor.xorFree = true ∧ exampleSigXor.sumsBinary = true := by
  decide

end Example

end Tamarin
