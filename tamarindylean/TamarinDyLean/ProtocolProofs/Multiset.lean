/-
  Multiset unions in normal form (design document §16, D71): `mkUnion` does not depend on the
  order of its arguments, the normal forms' unions are flattened with at least two elements
  (`UGood`, for signatures whose equations do not produce unions and without Diffie-Hellman),
  and a union of two normal forms that equals a union of two non-unions has the same elements.

  These lemmas do not depend on the name `union`: they are proved in `SumNormal.lean` for a symbol
  `u` (`mkUnionN u`, `UGoodN u`), and `mkUnion` is `mkUnionN "union"` by definition
  (`mkUnion_eq_mkUnionN`). Each lemma here, up to `mem_of_mkUnion_eq`, is the lemma of
  `SumNormal.lean` with the suffix `N` for this symbol, with the statement written out as proofs
  use it; `ACMultiset.lean` has the bridge for a user-defined multiset. What is specific to the
  builtin is proved here: `normal_ugood` (how `app` treats `union`), and that the values below a
  normal form are normal (`normal_reach`, `normal_args`).
-/
import TamarinDyLean.ProtocolProofs.SumNormal

namespace Tamarin

open Semantics

open DY

set_option linter.unusedSectionVars false

section Union

variable [Bytes.Def] [Bytes.Has AppF]
variable [Bytes.Has Literal.BytesPart.Functor] [Bytes.Has Random.BytesPart.Functor]

/-- `unionArgs` is `unionArgsN` for the symbol `union`, by definition. -/
theorem unionArgs_eq (b : Bytes) : unionArgs b = unionArgsN "union" b := rfl

/-- **`mkUnion` is `mkUnionN` for the symbol `union`**, by definition: the lemmas below are those of
    `SumNormal.lean` for this symbol. -/
theorem mkUnion_eq_mkUnionN (args : List Bytes) : mkUnion args = mkUnionN "union" args := rfl

/-- **`mkUnion` does not depend on the order of its arguments.** -/
theorem mkUnion_perm {l1 l2 : List Bytes} (h : l1.Perm l2) : mkUnion l1 = mkUnion l2 :=
  mkUnionN_perm (u := "union") h

theorem mkUnion_comm (a b : Bytes) : mkUnion [a, b] = mkUnion [b, a] := mkUnion_perm (List.Perm.swap b a [])

theorem unionArgs_of_none {b : Bytes} (h : b.view? AppF = none) : unionArgs b = [b] :=
  unionArgsN_of_none (u := "union") h

theorem unionArgs_node {f : String} {args : List Bytes} (hf : f ≠ "union") :
    unionArgs (node f args) = [node f args] :=
  unionArgsN_node hf

theorem unionArgs_union (args : List Bytes) : unionArgs (node "union" args) = args :=
  unionArgsN_self (u := "union") args

/-- Values whose union nodes are flattened and have at least two elements. -/
inductive UGood : Bytes → Prop
  | atom (b : Bytes) : b.view? AppF = none → UGood b
  | app (f : String) (args : List Bytes) : f ≠ "union" → (∀ a ∈ args, UGood a) → UGood (node f args)
  | union (args : List Bytes) : 2 ≤ args.length → (∀ a ∈ args, UGood a) →
      (∀ a ∈ args, unionArgs a = [a]) → UGood (node "union" args)

/-- **`UGood` is `UGoodN` for the symbol `union`.** `UGood` stays an inductive predicate of its own
    (proofs use its constructors and `cases`); the lemmas about it below are those of `UGoodN`. -/
theorem ugood_iff {b : Bytes} : UGood b ↔ UGoodN "union" b := by
  constructor
  · intro h
    induction h with
    | atom b hv => exact .atom b hv
    | app f args hf _ ih => exact .app f args hf ih
    | union args hl _ hu ih => exact .union args hl ih hu
  · intro h
    induction h with
    | atom b hv => exact .atom b hv
    | app f args hf _ ih => exact .app f args hf ih
    | union args hl _ hu ih => exact .union args hl ih hu

/-- `ugood_iff` as an equation of predicates, for `rw`. -/
theorem ugood_eq : (UGood : Bytes → Prop) = UGoodN "union" := funext fun _ => propext ugood_iff

theorem UGood.args {g : String} {xs : List Bytes} (h : UGood (node g xs)) : ∀ a ∈ xs, UGood a := by
  rw [ugood_eq] at h ⊢
  exact h.args

/-- The elements of a good value: itself, or (a union) at least two good non-unions. -/
theorem UGood.unionArgs_cases {b : Bytes} (h : UGood b) :
    unionArgs b = [b] ∨ (2 ≤ (unionArgs b).length ∧ ∀ y ∈ unionArgs b, UGood y ∧ unionArgs y = [y]) := by
  rw [ugood_eq] at h ⊢
  exact h.unionArgs_cases

theorem UGood.unionArgs_elems {b : Bytes} (h : UGood b) : ∀ y ∈ unionArgs b, UGood y ∧ unionArgs y = [y] := by
  rw [ugood_eq] at h ⊢
  exact h.unionArgs_elems

/-- **Two unions of two elements are equal only if their elements are, up to order**, for good
    elements on the left and non-unions on the right. -/
theorem union2_eq {a b p q : Bytes} (ha : UGood a) (hb : UGood b) (hp : unionArgs p = [p])
    (hq : unionArgs q = [q]) (h : mkUnion [a, b] = mkUnion [p, q]) : (a = p ∧ b = q) ∨ (a = q ∧ b = p) :=
  union2_eqN (ugood_iff.1 ha) (ugood_iff.1 hb) hp hq h

/-! ### Unions of non-unions (design document §16, D95)

  The session identifiers of the NAXOS and UM models are unions of tagged pairs: their elements are
  not unions, so a union is the union node of its sorted elements, and a union `m + rest` that
  equals one has `m`'s elements among its own. -/

/-- The elements of a list of non-unions are the list itself. -/
theorem flatMap_unionArgs_flat {L : List Bytes} (hL : ∀ a ∈ L, unionArgs a = [a]) : L.flatMap unionArgs = L :=
  flatMap_unionArgsN_flat (u := "union") hL

/-- A union of at least two non-unions is the union node of its sorted elements. -/
theorem mkUnion_flat {L : List Bytes} (hL : ∀ a ∈ L, unionArgs a = [a]) (h2 : 2 ≤ L.length) :
    mkUnion L = node "union" (L.mergeSort ule) :=
  mkUnionN_flat (u := "union") hL h2

/-- Unions with the same elements are equal. -/
theorem mkUnion_eq_of_flat_perm {L M : List Bytes} (h : (L.flatMap unionArgs).Perm (M.flatMap unionArgs)) :
    mkUnion L = mkUnion M :=
  mkUnionN_eq_of_flat_perm (u := "union") h

/-- A nested union of three non-unions is their union. -/
theorem mkUnion3 {a b c : Bytes} (ha : unionArgs a = [a]) (hb : unionArgs b = [b]) (hc : unionArgs c = [c]) :
    mkUnion [mkUnion [a, b], c] = mkUnion [a, b, c] :=
  mkUnionN3 (u := "union") ha hb hc

/-- Two unions of at least two non-unions are equal only with the same elements. -/
theorem mkUnion_flat_inj {L M : List Bytes} (hL : ∀ a ∈ L, unionArgs a = [a]) (hM : ∀ a ∈ M, unionArgs a = [a])
    (hl : 2 ≤ L.length) (hm : 2 ≤ M.length) (h : mkUnion L = mkUnion M) : L.Perm M :=
  mkUnionN_flat_inj (u := "union") hL hM hl hm h

/-- **The elements of `m` in a union `m + rest` that is the union node of `S` are in `S`**, for `m`
    whose elements are not unions. -/
theorem mem_of_mkUnion_eq {m rest : Bytes} {S : List Bytes} (hm : ∀ e ∈ unionArgs m, ∀ xs, e ≠ node "union" xs)
    (h : mkUnion [m, rest] = node "union" S) : ∀ e ∈ unionArgs m, e ∈ S :=
  mem_of_mkUnionN_eq (u := "union") hm h

/-! ### Normal forms are good -/

/-- A right-hand side of an equation that is a variable or a constant other than the union. -/
def rhsSimple : EquationTerm → Bool
  | .var _ => true
  | .app g [] => g != "union"
  | _ => false

theorem matchEquationTerms_good_aux : ∀ (ps : List EquationTerm),
    (∀ p ∈ ps, ∀ {b : Bytes} {s s' : Subst}, matchEquationTerm p b s = some s' → UGood b → (∀ q ∈ s, UGood q.2) →
      ∀ q ∈ s', UGood q.2) →
    ∀ (xs : List Bytes), (∀ x ∈ xs, UGood x) → ∀ {s s' : Subst}, matchEquationTerms ps xs s = some s' →
      (∀ q ∈ s, UGood q.2) → ∀ q ∈ s', UGood q.2 :=
  matchEquationTerms_closed_aux

/-- Matching a pattern against a good value binds good values. -/
theorem matchEquationTerm_good : ∀ (p : EquationTerm) {b : Bytes} {s s' : Subst}, matchEquationTerm p b s = some s' → UGood b →
    (∀ q ∈ s, UGood q.2) → ∀ q ∈ s', UGood q.2 :=
  matchEquationTerm_closed UGood.args

/-- **Normal forms are good**: their unions are flattened, with at least two elements, for a
    signature with the multiset union of arity 2, without Diffie-Hellman, whose equations have
    variables or constants as right-hand sides. -/
theorem normal_ugood (hd : BytesDisjoint) {sig : Signature} (hms : sig.multiset = true) (hdh : sig.dh = false)
    (hxor : sig.xor = false)
    (hU : ∀ n, sig.hasSym "union" n = true → 2 ≤ n) (hrhs : sig.rules.all (fun r => rhsSimple r.rhs) = true)
    {b : Bytes} (h : IsNormal sig b) (hac : sig.ac = [] := by rfl) : UGood b := by
  rw [ugood_eq]
  induction h with
  | pub b hb => exact .atom b (view_none_of_pub hd hb)
  | fresh b hb => exact .atom b (view_none_of_fresh hd hb)
  | app f args hs _ ih =>
    unfold Tamarin.app
    by_cases hu : f = "union"
    · subst hu
      simp only [hms, decide_true, Bool.and_self, ↓reduceIte]
      exact mkUnionN_good ih (hU _ hs)
    · simp only [hms, hdh, hxor, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hu, decide_false, Bool.and_false]
      cases hfs : sig.rules.findSome? (fun r => r.rewrite? f args) with
      | none => simp only [Signature.acSym?, hac, List.find?_nil]; exact .app f args hu ih
      | some b0 =>
        simp only
        obtain ⟨r, hr, hrw⟩ := List.exists_of_findSome?_eq_some hfs
        exact UGoodN.rewrite (by decide) (List.all_eq_true.1 hrhs r hr) hrw ih

/-! ### Values below a normal form are normal -/

/-- `v` is reached from `b` through nodes other than the multiset union. -/
inductive Reach : Bytes → Bytes → Prop
  | refl (b : Bytes) : Reach b b
  | step {f : String} {args : List Bytes} {a v : Bytes} : f ≠ "union" → a ∈ args → Reach a v → Reach (node f args) v

theorem Reach.trans {a b c : Bytes} (h1 : Reach a b) (h2 : Reach b c) : Reach a c := by
  induction h1 with
  | refl => exact h2
  | step hf ha _ ih => exact .step hf ha (ih h2)

theorem Reach.of_none {b v : Bytes} (hb : b.view? AppF = none) (h : Reach b v) : v = b := by
  cases h with
  | refl => rfl
  | step => simp [view_node] at hb

theorem Reach.node_inv {f : String} {args : List Bytes} {v : Bytes} (h : Reach (node f args) v) :
    v = node f args ∨ (f ≠ "union" ∧ ∃ a ∈ args, Reach a v) := by
  generalize hb : node f args = b at h
  cases h with
  | refl => exact .inl rfl
  | step hf ha hr =>
    obtain ⟨rfl, rfl⟩ := node_inj hb
    exact .inr ⟨hf, _, ha, hr⟩

mutual
/-- The pattern mentions the multiset union. -/
def Semantics.EquationTerm.hasUnion : EquationTerm → Bool
  | .var _ => false
  | .app g ps => g == "union" || EquationTerm.hasUnionList ps
def Semantics.EquationTerm.hasUnionList : List EquationTerm → Bool
  | [] => false
  | p :: ps => p.hasUnion || EquationTerm.hasUnionList ps
end

/-- Matching a pattern without the union binds values reached from the matched value. -/
theorem matchEquationTerms_reach_aux (G : Bytes → Prop)
    (hG : ∀ f xs, f ≠ "union" → G (node f xs) → ∀ x ∈ xs, G x) : ∀ (ps : List EquationTerm),
    (∀ p ∈ ps, p.hasUnion = false → ∀ {b : Bytes} {s s' : Subst}, matchEquationTerm p b s = some s' → G b →
      (∀ q ∈ s, G q.2) → ∀ q ∈ s', G q.2) →
    EquationTerm.hasUnionList ps = false →
    ∀ (xs : List Bytes), (∀ x ∈ xs, G x) → ∀ {s s' : Subst}, matchEquationTerms ps xs s = some s' →
      (∀ q ∈ s, G q.2) → ∀ q ∈ s', G q.2
  | [], _, _, [], _, _, _, h, hs => by rw [matchEquationTerms_nil h]; exact hs
  | [], _, _, _ :: _, _, _, _, h, _ => by simp [matchEquationTerms] at h
  | _ :: _, _, _, [], _, _, _, h, _ => by simp [matchEquationTerms] at h
  | p :: ps, ih, hu, x :: xs, hx, _, _, h, hs => by
    obtain ⟨s1, h1, h2⟩ := matchEquationTerms_cons h
    simp only [EquationTerm.hasUnionList, Bool.or_eq_false_iff] at hu
    exact matchEquationTerms_reach_aux G hG ps (fun p hp => ih p (List.mem_cons_of_mem _ hp)) hu.2 xs
      (fun y hy => hx y (List.mem_cons_of_mem _ hy)) h2
      (ih p (List.mem_cons_self ..) hu.1 h1 (hx x (List.mem_cons_self ..)) hs)

theorem matchEquationTerm_reach (G : Bytes → Prop) (hG : ∀ f xs, f ≠ "union" → G (node f xs) → ∀ x ∈ xs, G x) :
    ∀ (p : EquationTerm), p.hasUnion = false → ∀ {b : Bytes} {s s' : Subst}, matchEquationTerm p b s = some s' → G b →
      (∀ q ∈ s, G q.2) → ∀ q ∈ s', G q.2 := by
  intro p
  induction p using EquationTerm.ind with
  | hvar n =>
    intro _ b s s' h hb hs
    rcases matchEquationTerm_var h with ⟨-, rfl⟩ | ⟨-, rfl⟩
    · exact hs
    · intro q hq
      rcases List.mem_cons.1 hq with rfl | hq
      · exact hb
      · exact hs q hq
  | happ g ps ih =>
    intro hu b s s' h hb hs
    simp only [EquationTerm.hasUnion, Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq] at hu
    obtain ⟨xs, rfl, hxs⟩ := matchEquationTerm_app h
    exact matchEquationTerms_reach_aux G hG ps (fun p hp => ih p hp) hu.2 xs (hG g xs hu.1 hb) hxs hs

/-- **Every value reached from a normal form through nodes other than the union is normal**, for
    the signatures of `normal_ugood` whose equations' left-hand sides do not mention the union. -/
theorem normal_reach (hd : BytesDisjoint) {sig : Signature} (hms : sig.multiset = true) (hdh : sig.dh = false)
    (hxor : sig.xor = false)
    (hU : ∀ n, sig.hasSym "union" n = true → 2 ≤ n) (hrhs : sig.rules.all (fun r => rhsSimple r.rhs) = true)
    (hlhs : sig.rules.all (fun r => !r.lhs.hasUnion) = true)
    {b : Bytes} (h : IsNormal sig b) (hac : sig.ac = [] := by rfl) : ∀ v, Reach b v → IsNormal sig v := by
  induction h with
  | pub b hb => intro v hv; rw [hv.of_none (view_none_of_pub hd hb)]; exact .pub b hb
  | fresh b hb => intro v hv; rw [hv.of_none (view_none_of_fresh hd hb)]; exact .fresh b hb
  | app f args hs hargs ih =>
    intro v hv
    have hb : IsNormal sig (Tamarin.app sig f args) := .app f args hs hargs
    revert hv hb
    unfold Tamarin.app
    by_cases hu : f = "union"
    · subst hu
      simp only [hms, decide_true, Bool.and_self, ↓reduceIte]
      intro hv hb
      have hgood : ∀ a ∈ args, UGood a := fun a ha => normal_ugood hd hms hdh hxor hU hrhs (hargs a ha) hac
      have h2 := hU _ hs
      have hlen : 2 ≤ (args.flatMap unionArgs).length := by
        refine Nat.le_trans h2 (length_flatMap_ge fun a ha => ?_)
        rcases (hgood a ha).unionArgs_cases with he | ⟨hl, -⟩
        · rw [he]; simp
        · omega
      revert hv hb
      unfold mkUnion
      split
      · next x hx =>
        have := congrArg List.length hx
        rw [List.length_mergeSort, List.length_singleton] at this
        omega
      · next xs hxs =>
        intro hv hb
        rcases hv.node_inv with rfl | ⟨hf, -⟩
        · exact hb
        · exact absurd rfl hf
    · simp only [hms, hdh, hxor, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hu, decide_false, Bool.and_false]
      cases hfs : sig.rules.findSome? (fun r => r.rewrite? f args) with
      | none =>
        simp only [Signature.acSym?, hac, List.find?_nil]
        intro hv hb
        rcases hv.node_inv with rfl | ⟨-, a, ha, hr⟩
        · exact hb
        · exact ih a ha v hr
      | some b0 =>
        simp only
        intro hv hb
        obtain ⟨r, hr, hrw⟩ := List.exists_of_findSome?_eq_some hfs
        have hsimple : rhsSimple r.rhs = true := List.all_eq_true.1 hrhs r hr
        have hnu : r.lhs.hasUnion = false := by simpa using List.all_eq_true.1 hlhs r hr
        unfold Equation.rewrite? at hrw
        split at hrw
        · next g ps hl =>
          split at hrw
          · obtain ⟨sb, hm, rfl⟩ := Option.map_eq_some_iff.1 hrw
            rw [hl] at hnu
            simp only [EquationTerm.hasUnion, Bool.or_eq_false_iff] at hnu
            have hreach := matchEquationTerms_reach_aux (fun w => ∃ a ∈ args, Reach a w)
              (fun f xs hf ⟨a, ha, hr⟩ x hx => ⟨a, ha, hr.trans (.step hf hx (.refl x))⟩) ps
              (fun p _ => matchEquationTerm_reach _ (fun f xs hf ⟨a, ha, hr⟩ x hx => ⟨a, ha, hr.trans (.step hf hx (.refl x))⟩) p)
              hnu.2 args (fun a ha => ⟨a, ha, .refl a⟩) hm (by simp)
            unfold rhsSimple at hsimple
            split at hsimple
            · next n hrhs' =>
              rw [hrhs'] at hv hb
              simp only [instEquationTerm] at hv hb
              cases hl' : sb.lookup n with
              | none =>
                rw [hl'] at hv hb
                simp only [Option.getD_none] at hv hb
                rcases hv.node_inv with rfl | ⟨-, a, ha, -⟩
                · exact hb
                · simp at ha
              | some w =>
                rw [hl'] at hv
                simp only [Option.getD_some] at hv
                obtain ⟨a, ha, haw⟩ := hreach (n, w) (lookup_mem hl')
                exact ih a ha v (haw.trans hv)
            · next g' hrhs' =>
              rw [hrhs'] at hv hb
              simp only [instEquationTerm, instEquationTerms] at hv hb
              rcases hv.node_inv with rfl | ⟨-, a, ha, -⟩
              · exact hb
              · simp at ha
            · cases hsimple
          · cases hrw
        · cases hrw

/-- **The arguments of a normal node other than the union are normal.** -/
theorem normal_args (hd : BytesDisjoint) {sig : Signature} (hms : sig.multiset = true) (hdh : sig.dh = false)
    (hxor : sig.xor = false)
    (hU : ∀ n, sig.hasSym "union" n = true → 2 ≤ n) (hrhs : sig.rules.all (fun r => rhsSimple r.rhs) = true)
    (hlhs : sig.rules.all (fun r => !r.lhs.hasUnion) = true)
    {f : String} {args : List Bytes} (h : IsNormal sig (node f args)) (hf : f ≠ "union")
    (a : Bytes) (ha : a ∈ args) (hac : sig.ac = [] := by rfl) : IsNormal sig a :=
  normal_reach hd hms hdh hxor hU hrhs hlhs h (hac := hac) a (.step hf ha (.refl a))

end Union

end Tamarin
