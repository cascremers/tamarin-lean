/-
  Sums in normal form, for a symbol given as a parameter (design document §14 items 27, 28 and
  38, §16; D71, D204, D206).

  Tamarin treats three kinds of function symbols modulo associativity and commutativity that the
  library keeps in normal form by sorting their elements (`Semantics/Term.lean`): the builtin
  multiset union (`mkUnion`), the builtin exclusive or (`mkXor`), and user-defined AC symbols
  (`f/2 [AC]`, `mkAC`), which are normalised as the union (without a unit) or as the exclusive or
  (with the equations of an exclusive or and a unit). The lemmas about these normal forms do not
  depend on the name of the symbol. This module proves them once:

  * **Sums without unit** (multisets), for a symbol `u`: `unionArgsN u` and `mkUnionN u` are
    `unionArgs` and `mkUnion` with `u` in place of `union`. `mkUnionN u` does not depend on the
    order of its arguments (`mkUnionN_perm`); `UGoodN u b` says that the `u`-sums in `b` are
    flattened and have at least two elements; a sum of two good values that equals a sum of two
    non-sums has the same elements (`union2_eqN`).
  * **Sums with a unit** (exclusive or), for a symbol `op` with unit `z`: `xorArgsN op z` and
    `mkXorN op z` are `xorArgs` and `mkXor` with `op` and `z` in place of `xor` and `zero`. A sum
    depends only on how often each element occurs, modulo 2 (`mkXor_eq_of_parityN`);
    `XGoodN op z b` says that the `op`-sums in `b` are flat and strictly sorted, with at least two
    elements; two good values are equal iff their elements occur equally often modulo 2
    (`XGoodN.eq_of_parity`), from which the lemmas for proofs follow (`count_xor2N`,
    `xor2_eq_xor2N`, `xor3_permN`, `xor_cancelN`).

  The names that proofs use are instances of these, with the statements written out:
  `Multiset.lean` (the builtin union: `u = "union"`), `ACMultiset.lean` (a user symbol without
  unit: `mkAC s = mkUnionN s.name`), `XorNormal.lean` (the builtin exclusive or: `op = "xor"`,
  `z = "zero"`) and `ACXorNormal.lean` (a user symbol with unit: `mkAC s = mkXorN s.name z`, and
  the names with the suffix `U` for `xorr` with unit `zeroo`). The builtin normalisers are the
  general ones by definition (`mkUnion_eq_mkUnionN`, `mkXor_eq_mkXorN`: both hold by `rfl`).

  The suffix `N` reads "for a named symbol". Also here, because all four need them: the order of
  the sort (`ule`, `xle`), `xorCancel` on sorted lists (`xorCancel_spec`), and what matching and
  rewriting with an equation keep (`matchEquationTerm_closed`, `rewrite_closed`).
-/
import TamarinDyLean.ProtocolProofs.Secrecy

namespace Tamarin

open Semantics

open DY

section Sorting

variable {α : Type}

/-- Two lists sorted by an antisymmetric relation that are permutations of each other are equal. -/
theorem eq_of_perm_of_pairwise {r : α → α → Prop} (hanti : ∀ a b, r a b → r b a → a = b) :
    ∀ {l1 l2 : List α}, l1.Perm l2 → l1.Pairwise r → l2.Pairwise r → l1 = l2
  | [], [], _, _, _ => rfl
  | [], _ :: _, h, _, _ => absurd h.length_eq (by simp)
  | _ :: _, [], h, _, _ => absurd h.length_eq (by simp)
  | a :: l1, b :: l2, h, h1, h2 => by
    have hb : b ∈ a :: l1 := h.symm.subset (List.mem_cons_self ..)
    have ha : a ∈ b :: l2 := h.subset (List.mem_cons_self ..)
    have hab : a = b := by
      rcases List.mem_cons.1 ha with rfl | ha'
      · rfl
      rcases List.mem_cons.1 hb with rfl | hb'
      · rfl
      exact hanti a b ((List.pairwise_cons.1 h1).1 b hb') ((List.pairwise_cons.1 h2).1 a ha')
    subst hab
    rw [eq_of_perm_of_pairwise hanti ((List.perm_cons a).1 h) (List.pairwise_cons.1 h1).2
      (List.pairwise_cons.1 h2).2]

end Sorting

set_option linter.unusedSectionVars false

/-! ## The order of the sorted sums, and matching -/

section Order

variable [Bytes.Def] [Bytes.Has AppF]
variable [Bytes.Has Literal.BytesPart.Functor] [Bytes.Has Random.BytesPart.Functor]

/-- The order of `mkUnion`. -/
abbrev ule (a b : Bytes) : Bool := compare a b != .gt

omit [Bytes.Has AppF] [Bytes.Has Literal.BytesPart.Functor] [Bytes.Has Random.BytesPart.Functor] in
theorem ule_trans (a b c : Bytes) (h1 : ule a b = true) (h2 : ule b c = true) : ule a c = true := by
  simp only [ule, bne_iff_ne, ne_eq] at *
  have := Std.TransCmp.isLE_trans (cmp := (compare : Bytes → Bytes → Ordering))
    (a := a) (b := b) (c := c) (by cases h : compare a b <;> simp_all) (by cases h : compare b c <;> simp_all)
  cases h : compare a c <;> simp_all

omit [Bytes.Has AppF] [Bytes.Has Literal.BytesPart.Functor] [Bytes.Has Random.BytesPart.Functor] in
theorem ule_total (a b : Bytes) : (ule a b || ule b a) = true := by
  have hs : compare b a = (compare a b).swap := Std.OrientedCmp.eq_swap
  cases hc : compare a b <;> simp_all [ule, Ordering.swap]

theorem ule_antisymm (a b : Bytes) (h1 : ule a b = true) (h2 : ule b a = true) : a = b := by
  simp only [ule, bne_iff_ne, ne_eq] at h1 h2
  have hs := Std.OrientedCmp.eq_swap (cmp := (compare : Bytes → Bytes → Ordering)) (a := b) (b := a)
  cases h : compare a b with
  | lt => rw [h] at hs; exact absurd hs h2
  | eq => exact Std.LawfulEqOrd.eq_of_compare h
  | gt => exact absurd h h1

/-- Sorting permutations gives the same list. -/
theorem mergeSort_perm_eq {l1 l2 : List Bytes} (h : l1.Perm l2) : l1.mergeSort ule = l2.mergeSort ule := by
  refine eq_of_perm_of_pairwise (r := fun a b => ule a b = true) ule_antisymm ?_
    (List.pairwise_mergeSort ule_trans ule_total l1) (List.pairwise_mergeSort ule_trans ule_total l2)
  exact (List.mergeSort_perm l1 ule).trans (h.trans (List.mergeSort_perm l2 ule).symm)

theorem lookup_mem {s : Subst} {n : Nat} {v : Bytes} (h : s.lookup n = some v) : (n, v) ∈ s := by
  induction s with
  | nil => simp [List.lookup] at h
  | cons q s ih =>
    obtain ⟨m, w⟩ := q
    by_cases hnm : n = m
    · subst hnm; simp [List.lookup] at h; subst h; simp
    · have hb : (n == m) = false := by simp [hnm]
      simp only [List.lookup, hb] at h
      exact List.mem_cons_of_mem _ (ih h)

/-- `matchEquationTerm_closed` for the arguments of an application, given it for each pattern. -/
theorem matchEquationTerms_closed_aux {G : Bytes → Prop} : ∀ (ps : List EquationTerm),
    (∀ p ∈ ps, ∀ {b : Bytes} {s s' : Subst}, matchEquationTerm p b s = some s' → G b → (∀ q ∈ s, G q.2) →
      ∀ q ∈ s', G q.2) →
    ∀ (xs : List Bytes), (∀ x ∈ xs, G x) → ∀ {s s' : Subst}, matchEquationTerms ps xs s = some s' →
      (∀ q ∈ s, G q.2) → ∀ q ∈ s', G q.2
  | [], _, [], _, _, _, h, hs => by rw [matchEquationTerms_nil h]; exact hs
  | [], _, _ :: _, _, _, _, h, _ => by simp [matchEquationTerms] at h
  | _ :: _, _, [], _, _, _, h, _ => by simp [matchEquationTerms] at h
  | p :: ps, ih, x :: xs, hx, _, _, h, hs => by
    obtain ⟨s1, h1, h2⟩ := matchEquationTerms_cons h
    exact matchEquationTerms_closed_aux ps (fun p hp => ih p (List.mem_cons_of_mem _ hp)) xs
      (fun y hy => hx y (List.mem_cons_of_mem _ hy)) h2
      (ih p (List.mem_cons_self ..) h1 (hx x (List.mem_cons_self ..)) hs)

/-- **Matching binds subterms.** For a property `G` of values that the arguments of an application
    inherit (`hargs`), matching a pattern against a value with `G` binds values with `G`: the
    variables of an equation's left-hand side are instantiated with subterms of the term it
    rewrites. The normal-form predicates (`UGoodN`, `XGoodN`, and `UGood`, `XGood`, `XGoodU`) are such
    properties. -/
theorem matchEquationTerm_closed {G : Bytes → Prop}
    (hargs : ∀ {g : String} {xs : List Bytes}, G (node g xs) → ∀ a ∈ xs, G a) :
    ∀ (p : EquationTerm) {b : Bytes} {s s' : Subst}, matchEquationTerm p b s = some s' → G b →
      (∀ q ∈ s, G q.2) → ∀ q ∈ s', G q.2 := by
  intro p
  induction p using EquationTerm.ind with
  | hvar n =>
    intro b s s' h hb hs
    rcases matchEquationTerm_var h with ⟨-, rfl⟩ | ⟨-, rfl⟩
    · exact hs
    · intro q hq
      rcases List.mem_cons.1 hq with rfl | hq
      · exact hb
      · exact hs q hq
  | happ g ps ih =>
    intro b s s' h hb hs
    obtain ⟨xs, rfl, hxs⟩ := matchEquationTerm_app h
    exact matchEquationTerms_closed_aux ps (fun p hp => ih p hp) xs (hargs hb) hxs hs

theorem length_flatMap_ge {l : List Bytes} {f : Bytes → List Bytes} (h : ∀ a ∈ l, 1 ≤ (f a).length) :
    l.length ≤ (l.flatMap f).length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    have h1 := h a (List.mem_cons_self ..)
    have h2 := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
    omega

theorem view_none_of_pub (hd : BytesDisjoint) {b : Bytes} (h : isPub b = true) : b.view? AppF = none := by
  cases hv : b.view? AppF with
  | none => rfl
  | some x => rw [eq_node_of_view hv] at h; simp [isPub, hd.lit_node] at h

theorem view_none_of_fresh (hd : BytesDisjoint) {b : Bytes} (h : isFresh b = true) : b.view? AppF = none := by
  cases hv : b.view? AppF with
  | none => rfl
  | some x => rw [eq_node_of_view hv] at h; simp [isFresh, hd.rnd_node] at h

/-- **A rewrite step keeps a property of values that subterms inherit.** If the arguments of
    `f(args)` have `G` and the equation `r` applies at the root (`r.rewrite? f args = some b`), the
    result `b` has `G`, when the right-hand side of `r` is a variable (the result is then a subterm
    of an argument: `matchEquationTerm_closed`) or a constant with `G`. The value `⊥` is what `instEquationTerm`
    gives for a variable that the left-hand side does not bind. The theorems "normal forms are
    good" (`normal_ugood`, `normal_ugoodN`, `isNormal_xgood`, `isNormal_xgoodN`) use this for
    their predicates. -/
theorem rewrite_closed {G : Bytes → Prop}
    (hargs : ∀ {g : String} {xs : List Bytes}, G (node g xs) → ∀ a ∈ xs, G a)
    (hbot : G (node "⊥" [])) {r : Equation}
    (hrhs : (∃ n, r.rhs = .var n) ∨ ∃ g, r.rhs = .app g [] ∧ G (node g []))
    {f : String} {args : List Bytes} {b : Bytes} (hrw : r.rewrite? f args = some b)
    (hG : ∀ a ∈ args, G a) : G b := by
  unfold Equation.rewrite? at hrw
  split at hrw
  · next g ps hlhs =>
    split at hrw
    · obtain ⟨sb, hm, rfl⟩ := Option.map_eq_some_iff.1 hrw
      have hgood := matchEquationTerms_closed_aux ps (fun p _ => matchEquationTerm_closed @hargs p) args hG hm (by simp)
      rcases hrhs with ⟨n, hn⟩ | ⟨g', hg', hG'⟩
      · rw [hn]
        simp only [instEquationTerm]
        cases hl : sb.lookup n with
        | none => exact hbot
        | some v => exact hgood (n, v) (lookup_mem hl)
      · rw [hg']
        simp only [instEquationTerm, instEquationTerms]
        exact hG'
    · cases hrw
  · cases hrw

end Order

/-! ## Sums without unit: multisets

  For a symbol `u` without equations other than associativity and commutativity: the builtin
  `union`, or a user-defined AC symbol without unit. -/

section UnionN

variable [Bytes.Def] [Bytes.Has AppF]
variable [Bytes.Has Literal.BytesPart.Functor] [Bytes.Has Random.BytesPart.Functor]

variable (u : String)

/-- The elements of a `u`-sum: its arguments, the value itself otherwise (`unionArgs` for `u`). -/
def unionArgsN (b : Bytes) : List Bytes :=
  match b.view? AppF with
  | some x => if x.sym = u then x.args else [b]
  | none => [b]

/-- A `u`-sum in normal form: nested sums flattened, elements sorted (`mkUnion` for `u`). -/
def mkUnionN (args : List Bytes) : Bytes :=
  match (args.flatMap (unionArgsN u)).mergeSort ule with
  | [x] => x
  | xs => node u xs

variable {u}

/-- **`mkUnionN` does not depend on the order of its arguments.** -/
theorem mkUnionN_perm {l1 l2 : List Bytes} (h : l1.Perm l2) : mkUnionN u l1 = mkUnionN u l2 := by
  unfold mkUnionN
  rw [mergeSort_perm_eq (h.flatMap_right (unionArgsN u))]

theorem mkUnionN_comm (a b : Bytes) : mkUnionN u [a, b] = mkUnionN u [b, a] :=
  mkUnionN_perm (List.Perm.swap b a [])

theorem unionArgsN_of_none {b : Bytes} (h : b.view? AppF = none) : unionArgsN u b = [b] := by
  simp [unionArgsN, h]

theorem unionArgsN_node {f : String} {args : List Bytes} (hf : f ≠ u) :
    unionArgsN u (node f args) = [node f args] := by
  simp [unionArgsN, view_node, hf]

theorem unionArgsN_self (args : List Bytes) : unionArgsN u (node u args) = args := by
  simp [unionArgsN, view_node]

variable (u) in
/-- Values whose `u`-sums are flattened and have at least two elements (`UGood` for `u`). -/
inductive UGoodN : Bytes → Prop
  | atom (b : Bytes) : b.view? AppF = none → UGoodN b
  | app (f : String) (args : List Bytes) : f ≠ u → (∀ a ∈ args, UGoodN a) → UGoodN (node f args)
  | union (args : List Bytes) : 2 ≤ args.length → (∀ a ∈ args, UGoodN a) →
      (∀ a ∈ args, unionArgsN u a = [a]) → UGoodN (node u args)

theorem UGoodN.args {g : String} {xs : List Bytes} (h : UGoodN u (node g xs)) : ∀ a ∈ xs, UGoodN u a := by
  generalize hb : node g xs = b at h
  cases h with
  | atom b' hv => rw [← hb] at hv; simp [view_node] at hv
  | app f args hf ha => obtain ⟨-, rfl⟩ := node_inj hb; exact ha
  | union args hl ha hu => obtain ⟨-, rfl⟩ := node_inj hb; exact ha

/-- The elements of a good value: itself, or (a sum) at least two good non-sums. -/
theorem UGoodN.unionArgs_cases {b : Bytes} (h : UGoodN u b) :
    unionArgsN u b = [b] ∨
      (2 ≤ (unionArgsN u b).length ∧ ∀ y ∈ unionArgsN u b, UGoodN u y ∧ unionArgsN u y = [y]) := by
  cases h with
  | atom _ hv => exact .inl (unionArgsN_of_none hv)
  | app f args hf _ => exact .inl (unionArgsN_node hf)
  | union args hl ha hu => rw [unionArgsN_self]; exact .inr ⟨hl, fun y hy => ⟨ha y hy, hu y hy⟩⟩

theorem UGoodN.unionArgs_elems {b : Bytes} (h : UGoodN u b) :
    ∀ y ∈ unionArgsN u b, UGoodN u y ∧ unionArgsN u y = [y] := by
  rcases h.unionArgs_cases with he | ⟨-, ha⟩
  · rw [he]
    intro y hy
    simp only [List.mem_singleton] at hy
    subst hy
    exact ⟨h, he⟩
  · exact ha

/-- **Two sums of two elements are equal only if their elements are, up to order**, for good
    elements on the left and non-sums on the right (`union2_eq` for `u`). -/
theorem union2_eqN {a b p q : Bytes} (ha : UGoodN u a) (hb : UGoodN u b) (hp : unionArgsN u p = [p])
    (hq : unionArgsN u q = [q]) (h : mkUnionN u [a, b] = mkUnionN u [p, q]) :
    (a = p ∧ b = q) ∨ (a = q ∧ b = p) := by
  have hpq : ([p, q].flatMap (unionArgsN u)) = [p, q] := by simp [hp, hq]
  have hR : mkUnionN u [p, q] = node u ([p, q].flatMap (unionArgsN u) |>.mergeSort ule) := by
    unfold mkUnionN
    split
    · next x hx =>
      have := congrArg List.length hx
      rw [List.length_mergeSort, hpq] at this
      simp at this
    · rfl
  have hna : 1 ≤ (unionArgsN u a).length := by
    rcases ha.unionArgs_cases with he | ⟨hl, -⟩
    · rw [he]; simp
    · omega
  have hnb : 1 ≤ (unionArgsN u b).length := by
    rcases hb.unionArgs_cases with he | ⟨hl, -⟩
    · rw [he]; simp
    · omega
  have hL : mkUnionN u [a, b] = node u ([a, b].flatMap (unionArgsN u) |>.mergeSort ule) := by
    unfold mkUnionN
    split
    · next x hx =>
      exfalso
      have hlen := congrArg List.length hx
      simp only [List.length_mergeSort, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_append,
        List.length_cons, List.length_nil] at hlen
      omega
    · rfl
  rw [hL, hR] at h
  have hs := (node_inj h).2
  have hperm : ([a, b].flatMap (unionArgsN u)).Perm [p, q] := by
    have h1 := List.mergeSort_perm ([a, b].flatMap (unionArgsN u)) ule
    have h2 := List.mergeSort_perm ([p, q].flatMap (unionArgsN u)) ule
    rw [hs] at h1
    rw [← hpq]
    exact h1.symm.trans h2
  have hl := hperm.length_eq
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_append, List.length_cons,
    List.length_nil] at hl
  have ha1 : unionArgsN u a = [a] := by
    rcases ha.unionArgs_cases with he | ⟨hl2, -⟩
    · exact he
    · omega
  have hb1 : unionArgsN u b = [b] := by
    rcases hb.unionArgs_cases with he | ⟨hl2, -⟩
    · exact he
    · omega
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, ha1, hb1, List.singleton_append] at hperm
  have hmem : a ∈ [p, q] := hperm.subset (by simp)
  rcases List.mem_cons.1 hmem with rfl | hq'
  · exact .inl ⟨rfl, by simpa using (List.perm_cons a).1 hperm⟩
  · simp only [List.mem_singleton] at hq'
    subst hq'
    refine .inr ⟨rfl, ?_⟩
    have hp' : p ∈ [a, b] := hperm.symm.subset (by simp)
    rcases List.mem_cons.1 hp' with rfl | hb'
    · simpa using (List.perm_cons p).1 hperm
    · simp only [List.mem_singleton] at hb'
      exact hb'.symm

/-! ### Sums of non-sums -/

/-- The elements of a list of non-sums are the list itself. -/
theorem flatMap_unionArgsN_flat {L : List Bytes} (hL : ∀ a ∈ L, unionArgsN u a = [a]) :
    L.flatMap (unionArgsN u) = L := by
  induction L with
  | nil => rfl
  | cons a l ih =>
    rw [List.flatMap_cons, hL a (by simp), ih (fun b hb => hL b (by simp [hb]))]
    rfl

/-- A sum of at least two non-sums is the `u`-node of its sorted elements. -/
theorem mkUnionN_flat {L : List Bytes} (hL : ∀ a ∈ L, unionArgsN u a = [a]) (h2 : 2 ≤ L.length) :
    mkUnionN u L = node u (L.mergeSort ule) := by
  unfold mkUnionN
  rw [flatMap_unionArgsN_flat hL]
  split
  · next x hx =>
    have := congrArg List.length hx
    rw [List.length_mergeSort] at this
    simp at this; omega
  · rfl

/-- Sums with the same elements are equal. -/
theorem mkUnionN_eq_of_flat_perm {L M : List Bytes}
    (h : (L.flatMap (unionArgsN u)).Perm (M.flatMap (unionArgsN u))) : mkUnionN u L = mkUnionN u M := by
  unfold mkUnionN
  rw [mergeSort_perm_eq h]

/-- A nested sum of three non-sums is their sum. -/
theorem mkUnionN3 {a b c : Bytes} (ha : unionArgsN u a = [a]) (hb : unionArgsN u b = [b])
    (hc : unionArgsN u c = [c]) : mkUnionN u [mkUnionN u [a, b], c] = mkUnionN u [a, b, c] := by
  apply mkUnionN_eq_of_flat_perm
  rw [List.flatMap_cons, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    mkUnionN_flat (L := [a, b]) (by simp [ha, hb]) (by simp), unionArgsN_self,
    flatMap_unionArgsN_flat (L := [a, b, c]) (by simp [ha, hb, hc]), hc]
  exact (List.mergeSort_perm [a, b] ule).append_right [c]

/-- Two sums of at least two non-sums are equal only with the same elements. -/
theorem mkUnionN_flat_inj {L M : List Bytes} (hL : ∀ a ∈ L, unionArgsN u a = [a])
    (hM : ∀ a ∈ M, unionArgsN u a = [a]) (hl : 2 ≤ L.length) (hm : 2 ≤ M.length)
    (h : mkUnionN u L = mkUnionN u M) : L.Perm M := by
  rw [mkUnionN_flat hL hl, mkUnionN_flat hM hm] at h
  have h' := (node_inj h).2
  exact (List.mergeSort_perm L ule).symm.trans (h' ▸ List.mergeSort_perm M ule)

/-- **The elements of `m` in a sum `m + rest` that is the `u`-node of `S` are in `S`**, for `m`
    whose elements are not sums. -/
theorem mem_of_mkUnionN_eq {m rest : Bytes} {S : List Bytes} (hm : ∀ e ∈ unionArgsN u m, ∀ xs, e ≠ node u xs)
    (h : mkUnionN u [m, rest] = node u S) : ∀ e ∈ unionArgsN u m, e ∈ S := by
  intro e he
  have hmem : e ∈ ([m, rest].flatMap (unionArgsN u)).mergeSort ule :=
    (List.mergeSort_perm _ ule).symm.subset (List.mem_flatMap.2 ⟨m, by simp, he⟩)
  unfold mkUnionN at h
  split at h
  · next x hx =>
    have hx' : ([m, rest].flatMap (unionArgsN u)).mergeSort ule = [x] := hx
    rw [hx'] at hmem
    simp only [List.mem_singleton] at hmem
    subst hmem
    exact absurd h (hm _ he S)
  · have h' := (node_inj h).2
    rw [← h']
    exact hmem

/-! ### Normal forms are good -/

variable (u) in
/-- A right-hand side of an equation that is a variable or a constant other than `u`. -/
def rhsSimpleN : EquationTerm → Bool
  | .var _ => true
  | .app g [] => g != u
  | _ => false

theorem matchEquationTerms_goodN_aux : ∀ (ps : List EquationTerm),
    (∀ p ∈ ps, ∀ {b : Bytes} {s s' : Subst}, matchEquationTerm p b s = some s' → UGoodN u b →
      (∀ q ∈ s, UGoodN u q.2) → ∀ q ∈ s', UGoodN u q.2) →
    ∀ (xs : List Bytes), (∀ x ∈ xs, UGoodN u x) → ∀ {s s' : Subst}, matchEquationTerms ps xs s = some s' →
      (∀ q ∈ s, UGoodN u q.2) → ∀ q ∈ s', UGoodN u q.2 :=
  matchEquationTerms_closed_aux

/-- Matching a pattern against a good value binds good values. -/
theorem matchEquationTerm_goodN : ∀ (p : EquationTerm) {b : Bytes} {s s' : Subst}, matchEquationTerm p b s = some s' → UGoodN u b →
    (∀ q ∈ s, UGoodN u q.2) → ∀ q ∈ s', UGoodN u q.2 :=
  matchEquationTerm_closed UGoodN.args

/-- A sum of at least two good values is good. -/
theorem mkUnionN_good {args : List Bytes} (h : ∀ a ∈ args, UGoodN u a) (h2 : 2 ≤ args.length) :
    UGoodN u (mkUnionN u args) := by
  have hflat : ∀ y ∈ args.flatMap (unionArgsN u), UGoodN u y ∧ unionArgsN u y = [y] := by
    intro y hy
    obtain ⟨a, ha, hya⟩ := List.mem_flatMap.1 hy
    exact (h a ha).unionArgs_elems y hya
  have hlen : 2 ≤ (args.flatMap (unionArgsN u)).length := by
    refine Nat.le_trans h2 (length_flatMap_ge fun a ha => ?_)
    rcases (h a ha).unionArgs_cases with he | ⟨hl, -⟩
    · rw [he]; simp
    · omega
  unfold mkUnionN
  split
  · next x hx =>
    have := congrArg List.length hx
    rw [List.length_mergeSort, List.length_singleton] at this
    omega
  · next xs hxs =>
    refine .union _ (by rw [List.length_mergeSort]; exact hlen) (fun a ha => ?_) (fun a ha => ?_)
    · exact (hflat a ((List.mergeSort_perm _ _).subset ha)).1
    · exact (hflat a ((List.mergeSort_perm _ _).subset ha)).2

theorem rhsSimpleN_cases {p : EquationTerm} (h : rhsSimpleN u p = true) :
    (∃ n, p = .var n) ∨ ∃ g, p = .app g [] ∧ g ≠ u := by
  unfold rhsSimpleN at h
  split at h
  · next n => exact .inl ⟨n, rfl⟩
  · next g => exact .inr ⟨g, rfl, by simpa using h⟩
  · cases h

/-- A rewrite step of good arguments with an equation whose right-hand side is a variable or a
    constant other than `u` gives a good value (`rewrite_closed`). -/
theorem UGoodN.rewrite (hbot : u ≠ "⊥") {r : Equation} (hrhs : rhsSimpleN u r.rhs = true) {f : String}
    {args : List Bytes} {b : Bytes} (hrw : r.rewrite? f args = some b) (hG : ∀ a ∈ args, UGoodN u a) :
    UGoodN u b :=
  rewrite_closed UGoodN.args (.app "⊥" [] (Ne.symm hbot) (by simp))
    ((rhsSimpleN_cases hrhs).imp_right fun ⟨g, hg, hne⟩ => ⟨g, hg, .app g [] hne (by simp)⟩) hrw hG

end UnionN

/-! ## Sums with a unit: exclusive or

  For a symbol `op` with unit `z` and the equations of an exclusive or (`op(x, x) = z`,
  `op(x, z) = x`): the builtin `xor` with `zero`, or a user-defined AC symbol with a unit. -/

section Parity

variable [Bytes.Def] [Bytes.Has AppF]

/-- The order of `mkXor`'s sort (that of `mkUnion`'s, `ule`). -/
abbrev xle (a b : Bytes) : Bool := compare a b != .gt

theorem xle_trans (a b c : Bytes) (hab : xle a b = true) (hbc : xle b c = true) : xle a c = true :=
  ule_trans a b c hab hbc

theorem xle_total (a b : Bytes) : (xle a b || xle b a) = true := ule_total a b

theorem pairwise_xle_mergeSort (l : List Bytes) : (l.mergeSort xle).Pairwise (fun a b => xle a b = true) :=
  List.pairwise_mergeSort (le := xle) xle_trans xle_total l

theorem compare_eq_iff {a b : Bytes} : compare a b = .eq ↔ a = b := Std.LawfulEqCmp.compare_eq_iff_eq

theorem lt_irrefl' (a : Bytes) : ¬ compare a a = .lt := by
  rw [compare_eq_iff.2 rfl]; simp

theorem lt_of_xle_ne {a b : Bytes} (h : xle a b = true) (hne : a ≠ b) : compare a b = .lt := by
  simp only [xle, bne_iff_ne, ne_eq] at h
  cases hc : compare a b with
  | lt => rfl
  | eq => exact absurd (compare_eq_iff.1 hc) hne
  | gt => exact absurd hc h

theorem count_cons' (x a : Bytes) (l : List Bytes) :
    (a :: l).count x = l.count x + (if a = x then 1 else 0) := by
  simp [List.count_cons]

/-- **`xorCancel` on a sorted list**: the result is strictly sorted and has each value as often as
    the list, modulo 2. -/
theorem xorCancel_spec : ∀ {S : List Bytes}, S.Pairwise (fun a b => xle a b = true) →
    (xorCancel S).Pairwise (fun a b => compare a b = .lt) ∧
      ∀ x, (xorCancel S).count x = S.count x % 2
  | [], _ => by simp [xorCancel]
  | a :: S', hS => by
    obtain ⟨ha, hS'⟩ := List.pairwise_cons.1 hS
    obtain ⟨hC, hcnt⟩ := xorCancel_spec hS'
    have hge : ∀ c ∈ xorCancel S', xle a c = true := fun c hc => ha c (mem_of_mem_xorCancel hc)
    have hx : xorCancel (a :: S') = xorStep a (xorCancel S') := by simp [xorCancel]
    rw [hx]
    generalize hCdef : xorCancel S' = C at hC hcnt hge
    match C, hC, hcnt, hge with
    | [], _, hcnt, _ =>
      refine ⟨List.pairwise_singleton _ _, fun x => ?_⟩
      have := hcnt x
      simp only [List.count_nil] at this
      simp only [xorStep, count_cons', List.count_nil]
      by_cases hxa : a = x <;> simp [hxa] <;> omega
    | b :: rest, hC, hcnt, hge =>
      obtain ⟨hb, hrest⟩ := List.pairwise_cons.1 hC
      simp only [xorStep]
      by_cases hab : compare a b = .eq
      · have hab' := compare_eq_iff.1 hab
        subst hab'
        simp only [hab, beq_self_eq_true, ↓reduceIte]
        refine ⟨hrest, fun x => ?_⟩
        have hnot : a ∉ rest := fun h => lt_irrefl' a (hb a h)
        have h1 := hcnt x
        rw [count_cons' x a rest] at h1
        rw [count_cons' x a S']
        by_cases hxa : a = x
        · subst hxa
          have h0 : rest.count a = 0 := List.count_eq_zero.2 hnot
          simp only [↓reduceIte] at h1 ⊢
          omega
        · simp only [hxa, ↓reduceIte] at h1 ⊢
          omega
      · have hlt : compare a b = .lt := lt_of_xle_ne (hge b List.mem_cons_self) (fun h => hab (compare_eq_iff.2 h))
        have hne : (compare a b == .eq) = false := by simp [hab]
        simp only [hne, Bool.false_eq_true, ↓reduceIte]
        have hall : ∀ c ∈ b :: rest, compare a c = .lt := by
          intro c hc
          rcases List.mem_cons.1 hc with rfl | hc
          · exact hlt
          · exact Std.TransCmp.lt_trans hlt (hb c hc)
        refine ⟨List.pairwise_cons.2 ⟨hall, hC⟩, fun x => ?_⟩
        have hnot : a ∉ b :: rest := fun h => lt_irrefl' a (hall a h)
        have h1 := hcnt x
        rw [count_cons' x a (b :: rest), count_cons' x a S']
        by_cases hxa : a = x
        · subst hxa
          have h0 : (b :: rest).count a = 0 := List.count_eq_zero.2 hnot
          simp only [↓reduceIte]
          omega
        · simp only [hxa, ↓reduceIte]; omega
termination_by S => S.length

/-- Strictly sorted lists with the same members are equal. -/
theorem eq_of_strict_count {C D : List Bytes} (hC : C.Pairwise (fun a b => compare a b = .lt))
    (hD : D.Pairwise (fun a b => compare a b = .lt)) (h : ∀ x, C.count x = D.count x) : C = D :=
  eq_of_pairwise_asymm (R := fun a b => compare a b = .lt)
    (fun x y hxy hyx => by
      have := Std.OrientedCmp.gt_iff_lt.2 hxy; rw [hyx] at this; cases this)
    hC hD (fun x => by rw [← List.count_pos_iff, ← List.count_pos_iff, h])

variable {op z : String}

variable (op z) in
/-- The elements of an `op`-sum with unit `z`: its arguments, none for `z`, the value itself
    otherwise (`xorArgs` for `op` and `z`). -/
def xorArgsN (b : Bytes) : List Bytes :=
  match b.view? AppF with
  | some x => if x.sym = op then x.args else if x.sym = z ∧ x.args = [] then [] else [b]
  | none => [b]

variable (op z) in
/-- An `op`-sum with unit `z` in normal form: flattened, sorted, pairs cancelled, `z` if empty
    (`mkXor` for `op` and `z`). -/
def mkXorN (args : List Bytes) : Bytes :=
  match xorCancel ((args.flatMap (xorArgsN op z)).mergeSort (fun a b => compare a b != .gt)) with
  | [] => node z []
  | [x] => x
  | xs => node op xs

variable (op z) in
/-- The canonical list of an exclusive or: the flattened, sorted elements, pairs cancelled. -/
def xorListN (args : List Bytes) : List Bytes :=
  xorCancel ((args.flatMap (xorArgsN op z)).mergeSort (fun a b => compare a b != .gt))

theorem xorList_specN (args : List Bytes) :
    (xorListN op z args).Pairwise (fun a b => compare a b = .lt) ∧
      ∀ x, (xorListN op z args).count x = (args.flatMap (xorArgsN op z)).count x % 2 := by
  obtain ⟨h1, h2⟩ := xorCancel_spec (pairwise_xle_mergeSort (args.flatMap (xorArgsN op z)))
  refine ⟨h1, fun x => ?_⟩
  rw [xorListN, h2, (List.mergeSort_perm _ _).count_eq]

variable (op z) in
/-- An exclusive or from its canonical list. -/
def ofXorListN : List Bytes → Bytes
  | [] => node z []
  | [x] => x
  | xs => node op xs

theorem mkXor_eq_ofXorListN (args : List Bytes) : mkXorN op z args = ofXorListN op z (xorListN op z args) := by
  unfold mkXorN ofXorListN xorListN
  rfl

/-- **An exclusive or depends only on how often each element occurs, modulo 2.** -/
theorem mkXor_eq_of_parityN {l l' : List Bytes}
    (h : ∀ x, (l.flatMap (xorArgsN op z)).count x % 2 = (l'.flatMap (xorArgsN op z)).count x % 2) :
    mkXorN op z l = mkXorN op z l' := by
  rw [mkXor_eq_ofXorListN, mkXor_eq_ofXorListN]
  congr 1
  obtain ⟨h1, h2⟩ := xorList_specN l
  obtain ⟨h1', h2'⟩ := xorList_specN l'
  exact eq_of_strict_count h1 h1' (fun x => by rw [h2, h2', h])

end Parity

/-! ### Normal forms with exclusive or

  `XGoodN op z b`: every `op`-sum in `b` is a flat, strictly sorted sum of at least two elements that
  are neither sums nor `z`, and `z` has no arguments. Normal values are good (`isNormal_xgood` for
  the builtin, `isNormal_xgoodN` for a user-defined symbol), and for good values a sum's elements
  are its canonical list (`xorArgs_mkXorN`), so equalities of sums follow from counting elements
  modulo 2. -/

section Good

variable [Bytes.Def] [Bytes.Has AppF]
variable [Bytes.Has Literal.BytesPart.Functor] [Bytes.Has Random.BytesPart.Functor]
variable {op z : String}

variable (op z) in
/-- A value that is neither a sum nor `z`: its own only element. -/
def XAtomN (b : Bytes) : Prop := xorArgsN op z b = [b]

variable (op z) in
/-- Values whose `op`-sums are flat, strictly sorted sums of at least two elements that are neither
    sums nor `z`, and whose `z` has no arguments (`XGood` for `op` and `z`). -/
inductive XGoodN : Bytes → Prop
  | atom (b : Bytes) : b.view? AppF = none → XGoodN b
  | app (f : String) (args : List Bytes) : f ≠ op → f ≠ z → (∀ a ∈ args, XGoodN a) → XGoodN (node f args)
  | zero : XGoodN (node z [])
  | xor (xs : List Bytes) : 2 ≤ xs.length → xs.Pairwise (fun a b => compare a b = .lt) →
      (∀ a ∈ xs, XGoodN a) → (∀ a ∈ xs, XAtomN op z a) → XGoodN (node op xs)

theorem xorArgs_of_noneN {b : Bytes} (h : b.view? AppF = none) : xorArgsN op z b = [b] := by
  simp [xorArgsN, h]

theorem xorArgs_nodeN {f : String} {args : List Bytes} (hf : f ≠ op) (hz : f ≠ z) :
    xorArgsN op z (node f args) = [node f args] := by
  simp [xorArgsN, view_node, hf, hz]

theorem xorArgs_zeroN : xorArgsN op z (node z []) = [] := by
  simp [xorArgsN, view_node]

theorem xorArgs_xorN (xs : List Bytes) : xorArgsN op z (node op xs) = xs := by
  simp [xorArgsN, view_node]

theorem XGoodN.args {g : String} {xs : List Bytes} (h : XGoodN op z (node g xs)) : ∀ a ∈ xs, XGoodN op z a := by
  generalize hb : node g xs = b at h
  cases h with
  | atom b' hv => rw [← hb] at hv; simp [view_node] at hv
  | app f args _ _ ha => obtain ⟨-, rfl⟩ := node_inj hb; exact ha
  | zero => obtain ⟨-, rfl⟩ := node_inj hb; simp
  | xor ys _ _ ha _ => obtain ⟨-, rfl⟩ := node_inj hb; exact ha

/-- The elements of a good value are good and not sums. -/
theorem XGoodN.elems {b : Bytes} (h : XGoodN op z b) : ∀ a ∈ xorArgsN op z b, XGoodN op z a ∧ XAtomN op z a := by
  cases h with
  | atom _ hv =>
    rw [xorArgs_of_noneN hv]; intro a ha; simp only [List.mem_singleton] at ha; subst ha
    exact ⟨.atom _ hv, xorArgs_of_noneN hv⟩
  | app f args hf hz ha =>
    rw [xorArgs_nodeN hf hz]; intro a hm; simp only [List.mem_singleton] at hm; subst hm
    exact ⟨.app f args hf hz ha, xorArgs_nodeN hf hz⟩
  | zero => rw [xorArgs_zeroN]; simp
  | xor xs _ _ ha hx => rw [xorArgs_xorN]; exact fun a h => ⟨ha a h, hx a h⟩

/-- The elements of a good value are strictly sorted. -/
theorem XGoodN.strict {b : Bytes} (h : XGoodN op z b) : (xorArgsN op z b).Pairwise (fun a b => compare a b = .lt) := by
  cases h with
  | atom _ hv => rw [xorArgs_of_noneN hv]; exact List.pairwise_singleton _ _
  | app f args hf hz _ => rw [xorArgs_nodeN hf hz]; exact List.pairwise_singleton _ _
  | zero => rw [xorArgs_zeroN]; exact List.Pairwise.nil
  | xor xs _ hs _ _ => rw [xorArgs_xorN]; exact hs

/-- A good value is the sum of its elements. -/
theorem XGoodN.ofXorList {b : Bytes} (h : XGoodN op z b) : ofXorListN op z (xorArgsN op z b) = b := by
  cases h with
  | atom _ hv => rw [xorArgs_of_noneN hv]; rfl
  | app f args hf hz _ => rw [xorArgs_nodeN hf hz]; rfl
  | zero => rw [xorArgs_zeroN]; rfl
  | xor xs hl _ _ _ =>
    rw [xorArgs_xorN]
    match xs, hl with
    | _ :: _ :: _, _ => rfl

theorem xorArgs_ofXorListN {C : List Bytes} (h : ∀ a ∈ C, XAtomN op z a) : xorArgsN op z (ofXorListN op z C) = C := by
  match C, h with
  | [], _ => exact xorArgs_zeroN
  | [x], h => exact h x (by simp)
  | _ :: _ :: _, _ => exact xorArgs_xorN _

/-- **The elements of a sum of good values are its canonical list.** -/
theorem xorArgs_mkXorN {l : List Bytes} (h : ∀ a ∈ l, XGoodN op z a) :
    xorArgsN op z (mkXorN op z l) = xorListN op z l := by
  rw [mkXor_eq_ofXorListN]
  refine xorArgs_ofXorListN fun a ha => ?_
  have ha := mem_of_mem_xorCancel ha
  rw [List.mem_mergeSort] at ha
  obtain ⟨b, hb, hab⟩ := List.mem_flatMap.1 ha
  exact ((h b hb).elems a hab).2

theorem count_xorArgs_mkXorN {l : List Bytes} (h : ∀ a ∈ l, XGoodN op z a) (x : Bytes) :
    (xorArgsN op z (mkXorN op z l)).count x = (l.flatMap (xorArgsN op z)).count x % 2 := by
  rw [xorArgs_mkXorN h, (xorList_specN l).2]

/-- A sum of good values is good. -/
theorem mkXor_goodN {l : List Bytes} (h : ∀ a ∈ l, XGoodN op z a) : XGoodN op z (mkXorN op z l) := by
  have hel : ∀ a ∈ xorListN op z l, XGoodN op z a ∧ XAtomN op z a := by
    intro a ha
    have ha := mem_of_mem_xorCancel ha
    rw [List.mem_mergeSort] at ha
    obtain ⟨b, hb, hab⟩ := List.mem_flatMap.1 ha
    exact (h b hb).elems a hab
  have hs := (xorList_specN (op := op) (z := z) l).1
  rw [mkXor_eq_ofXorListN]
  generalize xorListN op z l = C at hel hs
  match C, hel, hs with
  | [], _, _ => exact .zero
  | [x], hel, _ => exact (hel x (by simp)).1
  | x :: y :: t, hel, hs => exact .xor _ (by simp) hs (fun a h => (hel a h).1) (fun a h => (hel a h).2)

theorem count_le_one_of_strict : ∀ {C : List Bytes}, C.Pairwise (fun a b => compare a b = .lt) →
    ∀ x, C.count x ≤ 1
  | [], _, _ => by simp
  | a :: t, h, x => by
    obtain ⟨ha, ht⟩ := List.pairwise_cons.1 h
    rw [count_cons']
    by_cases hax : a = x
    · subst hax
      have : t.count a = 0 := List.count_eq_zero.2 fun hm => lt_irrefl' a (ha a hm)
      simp [this]
    · simp only [hax, ↓reduceIte, Nat.add_zero]
      exact count_le_one_of_strict ht x

/-- **Two good values are equal iff their elements occur equally often modulo 2.** -/
theorem XGoodN.eq_of_parity {u v : Bytes} (hu : XGoodN op z u) (hv : XGoodN op z v)
    (h : ∀ x, (xorArgsN op z u).count x % 2 = (xorArgsN op z v).count x % 2) : u = v := by
  have hu1 := count_le_one_of_strict hu.strict
  have hv1 := count_le_one_of_strict hv.strict
  rw [← hu.ofXorList, ← hv.ofXorList]
  congr 1
  exact eq_of_strict_count hu.strict hv.strict fun x => by
    have := h x; have := hu1 x; have := hv1 x; omega

/-! ### Normal values are good -/

variable (op z) in
/-- The right-hand side of an equation is a variable or a constant other than `op` and `z`. -/
def rhsSimpleXN : EquationTerm → Bool
  | .var _ => true
  | .app g [] => g != op && g != z
  | _ => false

theorem rhsSimpleXN_cases {p : EquationTerm} (h : rhsSimpleXN op z p = true) :
    (∃ n, p = .var n) ∨ ∃ g, p = .app g [] ∧ g ≠ op ∧ g ≠ z := by
  unfold rhsSimpleXN at h
  split at h
  · next n => exact .inl ⟨n, rfl⟩
  · next g => exact .inr ⟨g, rfl, by simpa using h⟩
  · cases h

/-- A rewrite step of good arguments with an equation whose right-hand side is a variable or a
    constant other than `op` and `z` gives a good value (`rewrite_closed`). -/
theorem XGoodN.rewrite (hop : op ≠ "⊥") (hz : z ≠ "⊥") {r : Equation} (hrhs : rhsSimpleXN op z r.rhs = true)
    {f : String} {args : List Bytes} {b : Bytes} (hrw : r.rewrite? f args = some b)
    (hG : ∀ a ∈ args, XGoodN op z a) : XGoodN op z b :=
  rewrite_closed XGoodN.args (.app "⊥" [] (Ne.symm hop) (Ne.symm hz) (by simp))
    ((rhsSimpleXN_cases hrhs).imp_right fun ⟨g, hg, h1, h2⟩ => ⟨g, hg, .app g [] h1 h2 (by simp)⟩) hrw hG

end Good

/-! ### Sums in proofs

  Lemmas for protocol proofs (design document §14, item 28): a sum is the normalising constructor
  `mkXorN op z`; counting the elements of a sum modulo 2 shows which values are among them. -/

section Proofs

variable [Bytes.Def] [Bytes.Has AppF]
variable [Bytes.Has Literal.BytesPart.Functor] [Bytes.Has Random.BytesPart.Functor]
variable {op z : String}

/-- The elements of a value that is not an application: itself, once. -/
theorem count_atomN {b : Bytes} (hv : b.view? AppF = none) (x : Bytes) :
    (xorArgsN op z b).count x = if b = x then 1 else 0 := by
  rw [xorArgs_of_noneN hv]
  simp [List.count_cons]

/-- The elements of a sum of two good values. -/
theorem count_xor2N {a b : Bytes} (ha : XGoodN op z a) (hb : XGoodN op z b) (x : Bytes) :
    (xorArgsN op z (mkXorN op z [a, b])).count x = ((xorArgsN op z a).count x + (xorArgsN op z b).count x) % 2 := by
  rw [count_xorArgs_mkXorN (by
    simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro y (rfl | rfl) <;> assumption)]
  simp [List.count_append]

/-- The elements of a sum of two atoms. -/
theorem count_xor2_atomsN {a b : Bytes} (ha : a.view? AppF = none) (hb : b.view? AppF = none) (x : Bytes) :
    (xorArgsN op z (mkXorN op z [a, b])).count x = ((if a = x then 1 else 0) + (if b = x then 1 else 0)) % 2 := by
  rw [count_xor2N (.atom a ha) (.atom b hb), count_atomN ha, count_atomN hb]

/-- A sum of two atoms is not an atom. -/
theorem xor2_ne_atomN {a b y : Bytes} (ha : a.view? AppF = none) (hb : b.view? AppF = none)
    (hy : y.view? AppF = none) : mkXorN op z [a, b] ≠ y := by
  intro h
  have hc : ∀ x, ((if a = x then 1 else 0) + (if b = x then 1 else 0)) % 2 = if y = x then 1 else 0 := by
    intro x; rw [← count_xor2_atomsN ha hb x, h, count_atomN hy]
  by_cases hay : a = y
  · by_cases hba : b = y
    · have := hc a; simp [hay, hba] at this
    · have := hc b; simp [hay, Ne.symm hba] at this
  · by_cases hby : b = y
    · have := hc a; simp [hby, Ne.symm hay] at this
    · have := hc y; simp [hay, hby] at this

/-- Sums of two atoms are equal only with the same elements (when one has distinct elements). -/
theorem xor2_eq_xor2N {a b c d : Bytes} (ha : a.view? AppF = none) (hb : b.view? AppF = none)
    (hc : c.view? AppF = none) (hd : d.view? AppF = none) (hcd : c ≠ d)
    (h : mkXorN op z [a, b] = mkXorN op z [c, d]) : (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  have e : ∀ x, ((if a = x then 1 else 0) + (if b = x then 1 else 0)) % 2 =
      ((if c = x then 1 else 0) + (if d = x then 1 else 0)) % 2 := by
    intro x; rw [← count_xor2_atomsN ha hb x, ← count_xor2_atomsN hc hd x, h]
  have e1 := e c
  have e2 := e d
  by_cases hac : a = c
  · left
    refine ⟨hac, Classical.byContradiction fun hbd => ?_⟩
    simp [hac, hcd, hbd] at e2
  · right
    have hbc : b = c := Classical.byContradiction fun hbc => by simp [hac, hbc, Ne.symm hcd] at e1
    refine ⟨Classical.byContradiction fun had => ?_, hbc⟩
    simp [had, hbc, hcd] at e2

/-- The elements of a value that is its own only element (an atom, or an application of a
    symbol other than `op` and `z`). -/
theorem count_xatomN {b : Bytes} (h : XAtomN op z b) (x : Bytes) :
    (xorArgsN op z b).count x = if b = x then 1 else 0 := by
  rw [h]; simp [List.count_cons]

/-- The elements of a sum of two good values that are their own only elements. -/
theorem count_xor2_xN {a b : Bytes} (ga : XGoodN op z a) (gb : XGoodN op z b) (xa : XAtomN op z a)
    (xb : XAtomN op z b) (x : Bytes) :
    (xorArgsN op z (mkXorN op z [a, b])).count x = ((if a = x then 1 else 0) + (if b = x then 1 else 0)) % 2 := by
  rw [count_xor2N ga gb, count_xatomN xa, count_xatomN xb]

/-- `xor2_eq_xor2N` for good values that are their own only elements. -/
theorem xor2_eq_xor2_xN {a b c d : Bytes} (ga : XGoodN op z a) (gb : XGoodN op z b) (gc : XGoodN op z c)
    (gd : XGoodN op z d)
    (xa : XAtomN op z a) (xb : XAtomN op z b) (xc : XAtomN op z c) (xd : XAtomN op z d) (hcd : c ≠ d)
    (h : mkXorN op z [a, b] = mkXorN op z [c, d]) : (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  have e : ∀ x, ((if a = x then 1 else 0) + (if b = x then 1 else 0)) % 2 =
      ((if c = x then 1 else 0) + (if d = x then 1 else 0)) % 2 := by
    intro x; rw [← count_xor2_xN ga gb xa xb x, ← count_xor2_xN gc gd xc xd x, h]
  have e1 := e c
  have e2 := e d
  by_cases hac : a = c
  · left
    refine ⟨hac, Classical.byContradiction fun hbd => ?_⟩
    simp [hac, hcd, hbd] at e2
  · right
    have hbc : b = c := Classical.byContradiction fun hbc => by simp [hac, hbc, Ne.symm hcd] at e1
    refine ⟨Classical.byContradiction fun had => ?_, hbc⟩
    simp [had, hbc, hcd] at e2

/-- `(a ⊕ b) ⊕ c = (b ⊕ c) ⊕ a`, for good values. -/
theorem xor3_permN {a b c : Bytes} (ga : XGoodN op z a) (gb : XGoodN op z b) (gc : XGoodN op z c) :
    mkXorN op z [mkXorN op z [a, b], c] = mkXorN op z [mkXorN op z [b, c], a] := by
  have gab := mkXor_goodN (l := [a, b]) (by
    simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro y (rfl | rfl) <;> assumption)
  have gbc := mkXor_goodN (l := [b, c]) (by
    simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro y (rfl | rfl) <;> assumption)
  have g1 : XGoodN op z (mkXorN op z [mkXorN op z [a, b], c]) := mkXor_goodN (l := [mkXorN op z [a, b], c]) (by
    intro y hy; simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with h | h
    · rw [h]; exact gab
    · rw [h]; exact gc)
  have g2 : XGoodN op z (mkXorN op z [mkXorN op z [b, c], a]) := mkXor_goodN (l := [mkXorN op z [b, c], a]) (by
    intro y hy; simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with h | h
    · rw [h]; exact gbc
    · rw [h]; exact ga)
  refine XGoodN.eq_of_parity g1 g2 fun x => ?_
  rw [count_xor2N gab gc, count_xor2N gbc ga, count_xor2N ga gb, count_xor2N gb gc]
  omega

/-- `b = (a ⊕ b) ⊕ a`, for good values. -/
theorem xor_cancelN {a b : Bytes} (ga : XGoodN op z a) (gb : XGoodN op z b) :
    b = mkXorN op z [mkXorN op z [a, b], a] := by
  have g1 := mkXor_goodN (l := [a, b]) (by
    simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro y (rfl | rfl) <;> assumption)
  refine gb.eq_of_parity (mkXor_goodN (by
    simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro y (rfl | rfl) <;> assumption)) fun x => ?_
  rw [count_xorArgs_mkXorN (by
    simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro y (rfl | rfl) <;> assumption)]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.count_append]
  rw [count_xorArgs_mkXorN (by
    simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro y (rfl | rfl) <;> assumption)]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.count_append]
  omega

end Proofs

end Tamarin
