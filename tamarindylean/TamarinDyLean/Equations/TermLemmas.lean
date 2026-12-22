/-
  Lemmas about the constructors of `Semantics/Term.lean`: none of them is needed to say what
  a translated theory means; they are what proofs about messages use.

  * `mem_of_mem_xorCancel`: cancelling pairs in an exclusive or keeps a subset of the elements.
  * The equations of `dhFactors` (`dhFactors_of_none`, `dhFactors_of_some`, `dhFactors_node`),
    which is defined with DyLean's well-founded recursor on `Bytes`.
  * `app_induction`: structural induction on application nodes.
  * `Signature.isPublic_of_canApply`, `Signature.canApply_of_nil`: the attacker's function
    applications.
  * The atoms of a Diffie-Hellman exponent (`dhAtoms`, for the label theory of design document
    §16), the cases of `mkExp`, and the canonical forms of products (`fw`, `DCanon`,
    `canon_eq`): `mkMult` depends only on the exponents of its factors, so it is commutative
    and cancels common factors (`mkMult_eq_of_fw`, `mkMult_comm`, `mkMult_cancel`).
  * `app_exp`: `app sig "exp" [x, e]` is `mkExp x e` (the `theory` command's proofs cite it).
  * `StrictSubtermAC` extends `StrictSubterm` and coincides with it without AC symbols.

  The sections repeat those of `Semantics/Term.lean`, so that each lemma has the instance
  arguments it had there.
-/
import TamarinDyLean.Semantics.Term

namespace Tamarin

open Semantics

open DY

section Constructors

variable [Bytes.Def] [Bytes.Has AppF]
variable [Bytes.Has Literal.BytesPart.Functor] [Bytes.Has Random.BytesPart.Functor]

/-! ### Exclusive or -/

omit [Bytes.Has Literal.BytesPart.Functor] [Bytes.Has Random.BytesPart.Functor] in
/-- Cancelling pairs keeps a subset of the elements. -/
theorem mem_of_mem_xorCancel {l : List Bytes} {x : Bytes} (h : x ∈ xorCancel l) : x ∈ l := by
  have hstep : ∀ (a : Bytes) (acc : List Bytes) (y : Bytes), y ∈ xorStep a acc → y = a ∨ y ∈ acc := by
    intro a acc y hy
    match acc, hy with
    | [], hy => simp only [xorStep, List.mem_singleton] at hy; exact .inl hy
    | b :: rest, hy =>
      simp only [xorStep] at hy
      split at hy
      · exact .inr (List.mem_cons_of_mem _ hy)
      · rcases List.mem_cons.1 hy with hy | hy
        · exact .inl hy
        · exact .inr hy
  induction l generalizing x with
  | nil => simp [xorCancel] at h
  | cons a t ih =>
    simp only [xorCancel, List.foldr_cons] at h
    rcases hstep a _ x h with rfl | h
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih h)

/-! ### The equations of `dhFactors` -/

omit [Bytes.Has AppF] [Bytes.Has Literal.BytesPart.Functor] [Bytes.Has Random.BytesPart.Functor] in
theorem dhBody_attach {α : Type} (b : Bytes) (sym : String) (args : List α)
    (r : α → List (Bytes × Int)) :
    dhBody b sym args.attach (fun y => r y.1) = dhBody b sym args r := by
  unfold dhBody
  rcases args with _ | ⟨y, _ | ⟨z, t⟩⟩ <;> simp [List.flatMap]

omit [Bytes.Has Literal.BytesPart.Functor] [Bytes.Has Random.BytesPart.Functor] in
theorem dhFactors_of_none {b : Bytes} (h : b.view? AppF = none) : dhFactors b = [(b, 1)] := by
  simp [dhFactors, h]

omit [Bytes.Has Literal.BytesPart.Functor] [Bytes.Has Random.BytesPart.Functor] in
theorem dhFactors_of_some {b : Bytes} {x : AppF Bytes} (h : b.view? AppF = some x) :
    dhFactors b = dhBody b x.sym x.args dhFactors := by
  have hb : BytesView.pack x = b := by
    have := Bytes.pack_view? AppF b
    rw [h] at this
    exact this
  have hrec := Bytes.rec_pack dhStepApp dhStep x
  rw [hb] at hrec
  simp only [dhFactors, h]
  rw [hrec]
  simp only [dhStepApp, dhStep]
  split
  · rename_i hx; rw [ALaCarte.SubFunctorTC.proj_inj_eq] at hx; cases hx
  · rename_i v hx
    rw [ALaCarte.SubFunctorTC.proj_inj_eq] at hx
    cases hx
    rw [hb, ← dhBody_attach b x.sym x.args dhFactors]
    congr

omit [Bytes.Has Literal.BytesPart.Functor] [Bytes.Has Random.BytesPart.Functor] in
theorem dhFactors_node (f : String) (args : List Bytes) :
    dhFactors (node f args) = dhBody (node f args) f args dhFactors :=
  dhFactors_of_some (BytesView.view?_pack _)

/-! ### Induction on application nodes

  DyLean's induction principle `Bytes.Proof1.apply` concludes a property of the values of a
  recursive function, not of the bytes themselves. With the function `appInd Q`, whose value
  on a node is `Q` of the node and the values on its arguments, it gives structural induction
  on application nodes: other values (names, fresh values) are leaves. -/

section Induction

variable (Q : Bytes → Prop)

/-- `Q` of every application node, recursively through the arguments. -/
def appInd : Bytes.Function Prop := fun x rec =>
  match hx : ALaCarte.SubFunctorTC.proj (f := AppF) x with
  | none => True
  | some v => Q (BytesView.pack v) ∧ ∀ y (hy : y ∈ v.args), rec y (dh_sizeOf_arg hx hy)

def appIndApp : Bytes.Function.Part AppF Prop := fun v rec =>
  appInd Q (ALaCarte.SubFunctorTC.inj v) fun y h =>
    rec y (by rw [ALaCarte.SubFunctorTC.sizeOf_commutes] at h; exact h)

instance : Bytes.Function.Has (appIndApp Q) (appInd Q) where
  toALaCarte := by with_unfolding_all exact ⟨fun _ _ => rfl⟩

omit [Bytes.Has Literal.BytesPart.Functor] [Bytes.Has Random.BytesPart.Functor] in
theorem appInd_pack (v : AppF Bytes) :
    (BytesView.pack v).rec (appInd Q) ↔ Q (BytesView.pack v) ∧ ∀ y ∈ v.args, y.rec (appInd Q) := by
  rw [Bytes.rec_pack (appIndApp Q) (appInd Q) v]
  simp only [appIndApp, appInd]
  split
  · rename_i hx; rw [ALaCarte.SubFunctorTC.proj_inj_eq] at hx; cases hx
  · rename_i w hx
    rw [ALaCarte.SubFunctorTC.proj_inj_eq] at hx
    cases hx
    exact Iff.rfl

omit [Bytes.Has Literal.BytesPart.Functor] [Bytes.Has Random.BytesPart.Functor] in
/-- Structural induction on application nodes: `Q` holds of every value if it holds of the
    values that are not applications, and of a node whenever it holds of its arguments. -/
theorem app_induction
    (hleaf : ∀ b, b.view? AppF = none → Q b)
    (hnode : ∀ v : AppF Bytes, (∀ y ∈ v.args, Q y) → Q (BytesView.pack v)) (b : Bytes) : Q b := by
  have hQ : ∀ y : Bytes, y.rec (appInd Q) → Q y := by
    intro y hy
    cases hv : y.view? AppF with
    | none => exact hleaf y hv
    | some v =>
      have hp : BytesView.pack v = y := by
        have := Bytes.pack_view? AppF y
        rw [hv] at this
        exact this
      rw [← hp] at hy ⊢
      exact ((appInd_pack Q v).1 hy).1
  have hall : ∀ y : Bytes, y.rec (appInd Q) := by
    apply Bytes.Proof1.apply (p := id)
    intro x ih
    show appInd Q x (fun y _ => y.rec (appInd Q))
    simp only [appInd]
    split
    · trivial
    · rename_i v hx
      exact ⟨hnode v fun y hy => hQ y (ih y (dh_sizeOf_arg hx hy)), fun y hy => ih y (dh_sizeOf_arg hx hy)⟩
  exact hQ b (hall b)

end Induction

/-! ### The attacker's function applications -/

theorem Semantics.Signature.isPublic_of_canApply {sig : Signature} {f : String} {args : List Bytes}
    (h : sig.canApply f args = true) : sig.isPublic f args.length = true := by
  simp only [Signature.canApply, Bool.and_eq_true] at h
  exact h.1

/-- Without destructors, the attacker may apply exactly the public symbols. -/
theorem Semantics.Signature.canApply_of_nil {sig : Signature} (h : sig.destructors = []) (f : String)
    (args : List Bytes) : sig.canApply f args = sig.isPublic f args.length := by
  simp [Signature.canApply, h]

end Constructors

/-! ### Atoms of group elements (for the label theory of Diffie-Hellman, design document §16) -/

section Atoms

variable [Bytes.Def] [Bytes.Has AppF]

/-- The atoms of a group element, with repetitions. -/
def dhAtoms (b : Bytes) : List Bytes := (dhFactors b).map Prod.fst

theorem view_node (f : String) (args : List Bytes) : (node f args).view? AppF = some ⟨f, args⟩ :=
  BytesView.view?_pack _

theorem eq_node_of_view' {b : Bytes} {x : AppF Bytes} (h : b.view? AppF = some x) : b = node x.sym x.args := by
  have := Bytes.pack_view? AppF b
  rw [h] at this
  exact this.symm

omit [Bytes.Has AppF] in
theorem dhBody_cases {α : Type} (b : Bytes) (sym : String) (args : List α) (r : α → List (Bytes × Int)) :
    dhBody b sym args r = [] ∨
    ((sym = "mult" ∨ sym = "inv") ∧ ∀ p ∈ dhBody b sym args r, ∃ a ∈ args, ∃ q ∈ r a, q.1 = p.1) ∨
    dhBody b sym args r = [(b, 1)] := by
  unfold dhBody
  by_cases h1 : sym = "one" ∧ args = []
  · exact .inl (if_pos h1)
  rw [if_neg h1]
  by_cases h2 : sym = "mult"
  · rw [if_pos h2]
    exact .inr (.inl ⟨.inl h2, fun p hp => by
      obtain ⟨a, ha, hp⟩ := List.mem_flatMap.1 hp
      exact ⟨a, ha, p, hp, rfl⟩⟩)
  rw [if_neg h2]
  by_cases h3 : sym = "inv"
  · rw [if_pos h3]
    rcases args with _ | ⟨y, _ | ⟨z, t⟩⟩
    · exact .inr (.inr rfl)
    · refine .inr (.inl ⟨.inr h3, fun p hp => ?_⟩)
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
      exact ⟨y, by simp, q, hq, rfl⟩
    · exact .inr (.inr rfl)
  · rw [if_neg h3]
    exact .inr (.inr rfl)

omit [Bytes.Has AppF] in
theorem mem_dhBody {α : Type} {b : Bytes} {sym : String} {args : List α} {r : α → List (Bytes × Int)}
    {p : Bytes × Int} (h : p ∈ dhBody b sym args r) :
    (dhBody b sym args r = [(b, 1)] ∧ p = (b, 1)) ∨
      ((sym = "mult" ∨ sym = "inv") ∧ ∃ a ∈ args, ∃ q ∈ r a, q.1 = p.1) := by
  rcases dhBody_cases b sym args r with he | ⟨hs, hall⟩ | he
  · rw [he] at h; cases h
  · exact .inr ⟨hs, hall p h⟩
  · rw [he] at h; simp only [List.mem_singleton] at h; exact .inl ⟨he, h⟩

theorem dhAtoms_of_none {b : Bytes} (h : b.view? AppF = none) : dhAtoms b = [b] := by
  simp [dhAtoms, dhFactors_of_none h]

/-- An atom of `f(args)` is the node itself, or (for `mult` and `inv`) an atom of an argument. -/
theorem mem_dhAtoms_node {f : String} {args : List Bytes} {y : Bytes} (h : y ∈ dhAtoms (node f args)) :
    y = node f args ∨ ((f = "mult" ∨ f = "inv") ∧ ∃ a ∈ args, y ∈ dhAtoms a) := by
  simp only [dhAtoms, dhFactors_node, List.mem_map] at h
  obtain ⟨p, hp, rfl⟩ := h
  rcases mem_dhBody hp with ⟨-, rfl⟩ | ⟨hs, a, ha, q, hq, he⟩
  · exact .inl rfl
  · exact .inr ⟨hs, a, ha, List.mem_map.2 ⟨q, hq, he⟩⟩

theorem mem_dhAtoms {b y : Bytes} (h : y ∈ dhAtoms b) :
    y = b ∨ ∃ f args, b = node f args ∧ (f = "mult" ∨ f = "inv") ∧ ∃ a ∈ args, y ∈ dhAtoms a := by
  cases hv : b.view? AppF with
  | none => rw [dhAtoms_of_none hv] at h; simp only [List.mem_singleton] at h; exact .inl h
  | some x =>
    have hb := eq_node_of_view' hv
    rw [hb] at h ⊢
    rcases mem_dhAtoms_node h with h | h
    · exact .inl h
    · exact .inr ⟨_, _, rfl, h⟩

theorem sizeOf_arg_le_node {f : String} {args : List Bytes} {a : Bytes} (ha : a ∈ args) :
    sizeOf a ≤ sizeOf (node f args) := by
  have h1 := Bytes.sizeOf_view?_le_sizeOf AppF (node f args)
  rw [view_node] at h1
  exact Nat.le_trans (sizeOf_le_sum ha) h1

/-- The atoms of a value are no larger than it (DyLean's label recursion may read them). -/
theorem dhAtoms_size : ∀ (b : Bytes), ∀ y ∈ dhAtoms b, sizeOf y ≤ sizeOf b := by
  apply app_induction (fun b => ∀ y ∈ dhAtoms b, sizeOf y ≤ sizeOf b)
  · intro b hv y hy
    rw [dhAtoms_of_none hv] at hy
    simp only [List.mem_singleton] at hy; subst hy; exact Nat.le_refl _
  · intro v ih y hy
    have hn : BytesView.pack v = node v.sym v.args := rfl
    rw [hn] at hy ⊢
    rcases mem_dhAtoms_node hy with rfl | ⟨-, a, ha, hya⟩
    · exact Nat.le_refl _
    · exact Nat.le_trans (ih a ha y hya) (sizeOf_arg_le_node ha)

/-- The atoms that `dhFactors` returns are atomic. -/
theorem dhFactors_atomic : ∀ (b : Bytes), ∀ p ∈ dhFactors b, dhFactors p.1 = [(p.1, 1)] := by
  apply app_induction (fun b => ∀ p ∈ dhFactors b, dhFactors p.1 = [(p.1, 1)])
  · intro b hv p hp
    rw [dhFactors_of_none hv] at hp
    simp only [List.mem_singleton] at hp; subst hp; exact dhFactors_of_none hv
  · intro v ih p hp
    have hn : BytesView.pack v = node v.sym v.args := rfl
    rw [hn] at hp
    have hp' := hp
    rw [dhFactors_node] at hp'
    rcases mem_dhBody hp' with ⟨hb, rfl⟩ | ⟨-, a, ha, q, hq, he⟩
    · rw [dhFactors_node]; exact hb
    · rw [← he]; exact ih a ha q hq

omit [Bytes.Has AppF] in
/-- Elements of `dhCollect fs` are atoms of `fs`. -/
theorem mem_dhCollect {fs : List (Bytes × Int)} {p : Bytes × Int} (h : p ∈ dhCollect fs) :
    p.1 ∈ fs.map Prod.fst := by
  unfold dhCollect at h
  simp only [List.mem_filter] at h
  have key : ∀ (l : List (Bytes × Int)), ∀ q ∈ l.foldr (fun (a, k) acc => match acc with
      | (b, l) :: rest => if compare a b == .eq then (a, k + l) :: rest else (a, k) :: acc
      | [] => [(a, k)]) [], q.1 ∈ l.map Prod.fst := by
    intro l
    induction l with
    | nil => simp
    | cons x xs ih =>
      intro q hq
      simp only [List.foldr_cons] at hq
      split at hq
      · rename_i b l' rest heq
        split at hq
        · simp only [List.mem_cons] at hq
          rcases hq with rfl | hq
          · simp
          · exact List.mem_cons_of_mem _ (ih q (by rw [heq]; exact List.mem_cons_of_mem _ hq))
        · simp only [List.mem_cons] at hq
          rcases hq with rfl | hq
          · simp
          · exact List.mem_cons_of_mem _ (ih q hq)
      · simp only [List.mem_singleton] at hq; subst hq; simp
  have := key _ p h.1
  simp only [List.mem_map] at this ⊢
  obtain ⟨q, hq, he⟩ := this
  exact ⟨q, (List.mem_mergeSort).1 hq, he⟩

/-- An induction principle for `dhOfFactors`: its value is built from the atoms of `fs` with
    `one`, `mult` and `inv`. -/
theorem dhOfFactors_ind (P : Bytes → Prop) {fs : List (Bytes × Int)} (hat : ∀ p ∈ fs, P p.1)
    (hone : P (node "one" [])) (hmult : ∀ xs, (∀ x ∈ xs, P x) → P (node "mult" xs))
    (hinv : ∀ x, P x → P (node "inv" [x])) : P (dhOfFactors fs) := by
  have hrep : ∀ (g : (Bytes × Int) → Prop) [DecidablePred g],
      ∀ x ∈ (fs.filter g).flatMap (fun p => List.replicate p.2.natAbs p.1), P x := by
    intro g _ x hx
    obtain ⟨p, hp, hx⟩ := List.mem_flatMap.1 hx
    rw [List.eq_of_mem_replicate hx]
    exact hat p (List.mem_filter.1 hp).1
  have hprod : ∀ xs : List Bytes, (∀ x ∈ xs, P x) →
      P (match xs with | [x] => x | xs => node "mult" xs) := by
    intro xs h
    split
    · exact h _ (by simp)
    · exact hmult _ h
  unfold dhOfFactors
  simp only
  split
  · exact hone
  · exact hprod _ (hrep _)
  · exact hinv _ (hprod _ (hrep _))
  · apply hmult
    intro x hx
    rw [List.mem_mergeSort] at hx
    rcases List.mem_append.1 hx with hx | hx
    · exact hrep _ x hx
    · simp only [List.mem_singleton] at hx; subst hx; exact hinv _ (hprod _ (hrep _))

theorem dhAtoms_mult (xs : List Bytes) : dhAtoms (node "mult" xs) = xs.flatMap dhAtoms := by
  simp [dhAtoms, dhFactors_node, dhBody, List.map_flatMap]
  rfl

theorem dhAtoms_inv (x : Bytes) : dhAtoms (node "inv" [x]) = dhAtoms x := by
  simp [dhAtoms, dhFactors_node, dhBody]

theorem dhAtoms_one : dhAtoms (node "one" []) = [] := by
  simp [dhAtoms, dhFactors_node, dhBody]

theorem dhAtoms_atomic {b : Bytes} (h : dhFactors b = [(b, 1)]) : dhAtoms b = [b] := by
  simp [dhAtoms, h]

/-- An atom collected from the factors of `args` is an atom of one of them. -/
theorem mem_collect_mult {args : List Bytes} {p : Bytes × Int}
    (hp : p ∈ dhCollect (args.flatMap dhFactors)) : ∃ a ∈ args, p.1 ∈ dhAtoms a ∧ dhFactors p.1 = [(p.1, 1)] := by
  obtain ⟨q, hq, he⟩ := List.mem_map.1 (mem_dhCollect hp)
  obtain ⟨a, ha, hqa⟩ := List.mem_flatMap.1 hq
  exact ⟨a, ha, he ▸ List.mem_map_of_mem hqa, he ▸ dhFactors_atomic a q hqa⟩

theorem mem_collect_inv {x : Bytes} {p : Bytes × Int}
    (hp : p ∈ dhCollect ((dhFactors x).map fun (a, k) => (a, -k))) :
    p.1 ∈ dhAtoms x ∧ dhFactors p.1 = [(p.1, 1)] := by
  obtain ⟨q, hq, he⟩ := List.mem_map.1 (mem_dhCollect hp)
  obtain ⟨r, hr, hrq⟩ := List.mem_map.1 hq
  have h1 : q.1 = r.1 := by rw [← hrq]
  refine ⟨?_, ?_⟩
  · rw [← he, h1]; exact List.mem_map_of_mem hr
  · rw [← he, h1]; exact dhFactors_atomic x r hr

/-! ### Counting atoms (the label of `exp` counts them with multiplicity) -/

/-- Each atom repeated as often as the absolute value of its exponent. -/
def dhExpand (fs : List (Bytes × Int)) : List Bytes := fs.flatMap fun p => List.replicate p.2.natAbs p.1

omit [Bytes.Has AppF] in
theorem dhBody_unit {α : Type} (b : Bytes) (sym : String) (args : List α) (r : α → List (Bytes × Int))
    (hr : ∀ y ∈ args, ∀ q ∈ r y, q.2.natAbs = 1) : ∀ p ∈ dhBody b sym args r, p.2.natAbs = 1 := by
  unfold dhBody
  by_cases h1 : sym = "one" ∧ args = []
  · simp [h1]
  simp only [h1, ↓reduceIte]
  by_cases h2 : sym = "mult"
  · simp only [h2, ↓reduceIte, List.mem_flatMap]
    rintro p ⟨y, hy, hp⟩; exact hr y hy p hp
  simp only [h2, ↓reduceIte]
  by_cases h3 : sym = "inv"
  · simp only [h3, ↓reduceIte]
    split
    · rename_i y
      intro p hp
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
      have := hr y (by simp) q hq
      simpa using this
    · simp
  · simp [h3]

/-- The exponents of `dhFactors` are `1` and `-1`: each occurrence of an atom separately. -/
theorem dhFactors_unit : ∀ (b : Bytes), ∀ p ∈ dhFactors b, p.2.natAbs = 1 := by
  apply app_induction (fun b => ∀ p ∈ dhFactors b, p.2.natAbs = 1)
  · intro b hv p hp
    rw [dhFactors_of_none hv, List.mem_singleton] at hp
    subst hp; rfl
  · intro v ih p hp
    have hn : BytesView.pack v = node v.sym v.args := rfl
    rw [hn, dhFactors_node] at hp
    exact dhBody_unit _ _ _ _ ih p hp

theorem dhExpand_unit {fs : List (Bytes × Int)} (h : ∀ p ∈ fs, p.2.natAbs = 1) : dhExpand fs = fs.map Prod.fst := by
  induction fs with
  | nil => rfl
  | cons p ps ih =>
    simp only [dhExpand, List.flatMap_cons, List.map_cons] at ih ⊢
    rw [h p (by simp), ih (fun q hq => h q (List.mem_cons_of_mem _ hq))]
    rfl

theorem dhAtoms_eq_expand (b : Bytes) : dhAtoms b = dhExpand (dhFactors b) :=
  (dhExpand_unit (dhFactors_unit b)).symm

omit [Bytes.Has AppF] in
theorem dhExpand_perm {fs gs : List (Bytes × Int)} (h : fs.Perm gs) (a : Bytes) :
    (dhExpand fs).count a = (dhExpand gs).count a :=
  (h.flatMap_right _).count_eq a

omit [Bytes.Has AppF] in
theorem dhExpand_filter_le (q : (Bytes × Int) → Bool) (fs : List (Bytes × Int)) (a : Bytes) :
    (dhExpand (fs.filter q)).count a ≤ (dhExpand fs).count a := by
  induction fs with
  | nil => simp [dhExpand]
  | cons p ps ih =>
    simp only [dhExpand] at ih ⊢
    rw [List.filter_cons]
    split <;> simp only [List.flatMap_cons, List.count_append] <;> omega

omit [Bytes.Has AppF] in
/-- Merging equal atoms adds their exponents, which does not increase the count. -/
theorem dhCollect_count_le (fs : List (Bytes × Int)) (a : Bytes) :
    (dhExpand (dhCollect fs)).count a ≤ (dhExpand fs).count a := by
  unfold dhCollect
  simp only
  refine Nat.le_trans (dhExpand_filter_le _ _ a) ?_
  rw [← dhExpand_perm (List.mergeSort_perm fs _) a]
  generalize fs.mergeSort _ = l
  induction l with
  | nil => simp [dhExpand]
  | cons x xs ih =>
    simp only [List.foldr_cons]
    revert ih
    generalize hm : List.foldr _ [] xs = m
    intro ih
    rcases m with _ | ⟨⟨b, l'⟩, rest⟩
    · simp only [dhExpand, List.flatMap_cons, List.flatMap_nil, List.count_append] at ih ⊢
      omega
    · simp only
      split
      · rename_i hbe
        have hxb : x.1 = b := Std.LawfulEqOrd.eq_of_compare (by simpa using hbe)
        simp only [dhExpand, List.flatMap_cons, List.count_append, List.count_replicate] at ih ⊢
        subst hxb
        have := Int.natAbs_add_le x.2 l'
        split <;> split at ih <;> omega
      · simp only [dhExpand, List.flatMap_cons, List.count_append] at ih ⊢
        omega

omit [Bytes.Has AppF] in
theorem dhExpand_split (fs : List (Bytes × Int)) (a : Bytes) :
    (dhExpand (fs.filter (·.2 > 0))).count a + (dhExpand (fs.filter (·.2 < 0))).count a ≤
      (dhExpand fs).count a := by
  induction fs with
  | nil => simp [dhExpand]
  | cons p ps ih =>
    simp only [dhExpand] at ih ⊢
    rw [List.filter_cons, List.filter_cons]
    by_cases hp : p.2 > 0
    · have hn : ¬ p.2 < 0 := by omega
      simp only [hp, hn, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte, List.flatMap_cons,
        List.count_append]
      omega
    · by_cases hn : p.2 < 0
      · simp only [hp, hn, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte, List.flatMap_cons,
          List.count_append]
        omega
      · simp only [hp, hn, decide_false, Bool.false_eq_true, ↓reduceIte, List.flatMap_cons, List.count_append]
        omega

theorem dhAtoms_prod (xs : List Bytes) :
    dhAtoms (match xs with | [x] => x | xs => node "mult" xs) = xs.flatMap dhAtoms := by
  split
  · simp
  · exact dhAtoms_mult _

theorem flatMap_atomic {xs : List Bytes} (h : ∀ x ∈ xs, dhAtoms x = [x]) : xs.flatMap dhAtoms = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.flatMap_cons, h x (by simp), ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]
    rfl

/-- The atoms of `dhOfFactors fs`, for atomic `fs`, counted: at most `|k|` copies of an atom of
    exponent `k`. -/
theorem dhOfFactors_count {fs : List (Bytes × Int)} (hat : ∀ p ∈ fs, dhFactors p.1 = [(p.1, 1)]) (a : Bytes) :
    (dhAtoms (dhOfFactors fs)).count a ≤ (dhExpand fs).count a := by
  have hsplit := dhExpand_split fs a
  have hatom : ∀ (q : (Bytes × Int) → Bool),
      ∀ x ∈ (fs.filter q).flatMap (fun p => List.replicate p.2.natAbs p.1), dhAtoms x = [x] := by
    intro q x hx
    obtain ⟨p, hp, hx⟩ := List.mem_flatMap.1 hx
    rw [List.eq_of_mem_replicate hx]
    exact dhAtoms_atomic (hat p (List.mem_filter.1 hp).1)
  unfold dhOfFactors
  simp only
  split
  · rw [dhAtoms_one]; simp
  · erw [dhAtoms_prod]
    rw [flatMap_atomic (hatom _)]
    simp only [dhExpand] at hsplit ⊢
    omega
  · rw [dhAtoms_inv]
    erw [dhAtoms_prod]
    rw [flatMap_atomic (hatom _)]
    simp only [dhExpand] at hsplit ⊢
    omega
  · rw [dhAtoms_mult, ((List.mergeSort_perm _ _).flatMap_right _).count_eq a, List.flatMap_append,
      List.count_append, flatMap_atomic (hatom _)]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, dhAtoms_inv]
    erw [dhAtoms_prod]
    rw [flatMap_atomic (hatom _)]
    simp only [dhExpand] at hsplit ⊢
    omega

/-- **A product has no more occurrences of an atom than its factors together.** -/
theorem dhAtoms_count_mkMult (args : List Bytes) (a : Bytes) :
    (dhAtoms (mkMult args)).count a ≤ (args.flatMap dhAtoms).count a := by
  unfold mkMult
  refine Nat.le_trans (dhOfFactors_count (fun p hp => by
    obtain ⟨_, _, _, h⟩ := mem_collect_mult hp; exact h) a) ?_
  refine Nat.le_trans (dhCollect_count_le _ a) (Nat.le_of_eq ?_)
  have : dhExpand (args.flatMap dhFactors) = args.flatMap dhAtoms := by
    simp only [dhExpand, List.flatMap_assoc]
    congr 1
    funext x
    rw [dhAtoms_eq_expand]
    rfl
  rw [this]

/-- The cases of `mkExp`: the base, a folded exponent, or the node `exp(x, e)`. -/
theorem mkExp_cases (x e : Bytes) :
    mkExp x e = x ∨
    (∃ b e0, x = node "exp" [b, e0] ∧ (mkExp x e = b ∨ mkExp x e = node "exp" [b, mkMult [e0, e]])) ∨
    mkExp x e = node "exp" [x, e] := by
  unfold mkExp
  split
  · exact .inl rfl
  split
  · rename_i v hv
    split
    · exact .inl rfl
    · rename_i b e0 hsym hargs
      have hx := eq_node_of_view' hv
      rw [hsym, hargs] at hx
      refine .inr (.inl ⟨b, e0, hx, ?_⟩)
      simp only []
      split
      · exact .inl rfl
      · exact .inr rfl
    · exact .inr (.inr rfl)
  · exact .inr (.inr rfl)

/-! ### Computing two-party Diffie-Hellman values -/

theorem node_ne_one_of {f : String} {args : List Bytes} (h : f ≠ "one") : node f args ≠ node "one" [] := by
  intro he
  have := congrArg (fun b => b.view? AppF) he
  simp only [view_node, Option.some.injEq, AppF.mk.injEq] at this
  exact h this.1

theorem ne_one_of_view {e : Bytes} (h : e.view? AppF = none) : e ≠ node "one" [] := by
  intro he; rw [he, view_node] at h; cases h

/-- `x^e` for a base that is not an application (a public name) and an exponent other than
    `one` is the node `exp(x, e)`. -/
theorem mkExp_atom {x e : Bytes} (hx : x.view? AppF = none) (he : e ≠ node "one" []) :
    mkExp x e = node "exp" [x, e] := by
  unfold mkExp
  simp only [he, ↓reduceIte, hx]

/-- `(b^e0)^e = b^(e0*e)` unless the exponents cancel. -/
theorem mkExp_exp {b e0 e : Bytes} (h1 : e ≠ node "one" []) (h2 : mkMult [e0, e] ≠ node "one" []) :
    mkExp (node "exp" [b, e0]) e = node "exp" [b, mkMult [e0, e]] := by
  unfold mkExp
  simp only [h1, ↓reduceIte, view_node, h2]

/-- The product of two different atoms is the product node of both (in the order of `compare`). -/
theorem mkMult_two {x y : Bytes} (hx : x.view? AppF = none) (hy : y.view? AppF = none) (hne : y ≠ x) :
    ∃ a b, mkMult [y, x] = node "mult" [a, b] ∧ ((a = y ∧ b = x) ∨ (a = x ∧ b = y)) := by
  unfold mkMult
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, dhFactors_of_none hx, dhFactors_of_none hy,
    List.singleton_append]
  unfold dhCollect
  simp only
  have hperm := List.mergeSort_perm [(y, (1 : Int)), (x, 1)] (fun a b => compare a.1 b.1 != .gt)
  have hlen : ([(y, (1 : Int)), (x, 1)].mergeSort (fun a b => compare a.1 b.1 != .gt)).length = 2 := by
    rw [hperm.length_eq]; rfl
  have hnd : ([(y, (1 : Int)), (x, 1)].mergeSort (fun a b => compare a.1 b.1 != .gt)).Nodup :=
    hperm.nodup_iff.2 (by simp [hne])
  generalize hs : [(y, (1 : Int)), (x, 1)].mergeSort (fun a b => compare a.1 b.1 != .gt) = s at hperm hlen hnd
  match s, hlen with
  | [p, q], _ =>
    have hp : p ∈ [(y, (1 : Int)), (x, 1)] := hperm.subset (by simp)
    have hq : q ∈ [(y, (1 : Int)), (x, 1)] := hperm.subset (by simp)
    have hpq : p ≠ q := by simp at hnd; exact hnd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp hq
    rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
    · exact absurd rfl hpq
    · refine ⟨y, x, ?_, .inl ⟨rfl, rfl⟩⟩
      simp [hne, dhOfFactors]
    · refine ⟨x, y, ?_, .inr ⟨rfl, rfl⟩⟩
      simp [Ne.symm hne, dhOfFactors]
    · exact absurd rfl hpq

/-- `b^e` for a base node other than `exp` and `DH_neutral` (a public constant `g`). -/
theorem mkExp_node {f : String} {args : List Bytes} {e : Bytes} (hf : f ≠ "exp") (hn : f ≠ "DH_neutral")
    (he : e ≠ node "one" []) : mkExp (node f args) e = node "exp" [node f args, e] := by
  unfold mkExp
  simp only [he, ↓reduceIte, view_node]
  split
  · exact absurd rfl hn
  · exact absurd rfl hf
  · rfl

/-- The square of an atom is the product node of two copies. -/
theorem mkMult_same {x : Bytes} (hx : x.view? AppF = none) : mkMult [x, x] = node "mult" [x, x] := by
  unfold mkMult
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, dhFactors_of_none hx, List.singleton_append]
  unfold dhCollect
  simp only
  have hperm := List.mergeSort_perm [(x, (1 : Int)), (x, 1)] (fun a b => compare a.1 b.1 != .gt)
  have hlen : ([(x, (1 : Int)), (x, 1)].mergeSort (fun a b => compare a.1 b.1 != .gt)).length = 2 := by
    rw [hperm.length_eq]; rfl
  generalize [(x, (1 : Int)), (x, 1)].mergeSort (fun a b => compare a.1 b.1 != .gt) = s at hperm hlen
  match s, hlen with
  | [p, q], _ =>
    have hp : p ∈ [(x, (1 : Int)), (x, 1)] := hperm.subset (by simp)
    have hq : q ∈ [(x, (1 : Int)), (x, 1)] := hperm.subset (by simp)
    simp only [List.mem_cons, List.not_mem_nil, or_false, or_self] at hp hq
    subst hp hq
    simp [dhOfFactors]

/-- `mkMult_two` for Diffie-Hellman atoms (D68). -/
theorem mkMult_two' {x y : Bytes} (hx : dhFactors x = [(x, 1)]) (hy : dhFactors y = [(y, 1)]) (hne : y ≠ x) :
    ∃ a b, mkMult [y, x] = node "mult" [a, b] ∧ ((a = y ∧ b = x) ∨ (a = x ∧ b = y)) := by
  unfold mkMult
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, hx, hy,
    List.singleton_append]
  unfold dhCollect
  simp only
  have hperm := List.mergeSort_perm [(y, (1 : Int)), (x, 1)] (fun a b => compare a.1 b.1 != .gt)
  have hlen : ([(y, (1 : Int)), (x, 1)].mergeSort (fun a b => compare a.1 b.1 != .gt)).length = 2 := by
    rw [hperm.length_eq]; rfl
  have hnd : ([(y, (1 : Int)), (x, 1)].mergeSort (fun a b => compare a.1 b.1 != .gt)).Nodup :=
    hperm.nodup_iff.2 (by simp [hne])
  generalize hs : [(y, (1 : Int)), (x, 1)].mergeSort (fun a b => compare a.1 b.1 != .gt) = s at hperm hlen hnd
  match s, hlen with
  | [p, q], _ =>
    have hp : p ∈ [(y, (1 : Int)), (x, 1)] := hperm.subset (by simp)
    have hq : q ∈ [(y, (1 : Int)), (x, 1)] := hperm.subset (by simp)
    have hpq : p ≠ q := by simp at hnd; exact hnd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp hq
    rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
    · exact absurd rfl hpq
    · refine ⟨y, x, ?_, .inl ⟨rfl, rfl⟩⟩
      simp [hne, dhOfFactors]
    · refine ⟨x, y, ?_, .inr ⟨rfl, rfl⟩⟩
      simp [Ne.symm hne, dhOfFactors]
    · exact absurd rfl hpq

/-- `mkMult_same` for a Diffie-Hellman atom (D68). -/
theorem mkMult_same' {x : Bytes} (hx : dhFactors x = [(x, 1)]) : mkMult [x, x] = node "mult" [x, x] := by
  unfold mkMult
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, hx, List.singleton_append]
  unfold dhCollect
  simp only
  have hperm := List.mergeSort_perm [(x, (1 : Int)), (x, 1)] (fun a b => compare a.1 b.1 != .gt)
  have hlen : ([(x, (1 : Int)), (x, 1)].mergeSort (fun a b => compare a.1 b.1 != .gt)).length = 2 := by
    rw [hperm.length_eq]; rfl
  generalize [(x, (1 : Int)), (x, 1)].mergeSort (fun a b => compare a.1 b.1 != .gt) = s at hperm hlen
  match s, hlen with
  | [p, q], _ =>
    have hp : p ∈ [(x, (1 : Int)), (x, 1)] := hperm.subset (by simp)
    have hq : q ∈ [(x, (1 : Int)), (x, 1)] := hperm.subset (by simp)
    simp only [List.mem_cons, List.not_mem_nil, or_false, or_self] at hp hq
    subst hp hq
    simp [dhOfFactors]

/-! ### Canonical forms of products: the normal form is unique

  `fw fs a` is the exponent of the atom `a` in the factors `fs`. `dhCollect` keeps it, and returns
  the factors strictly sorted by atom with nonzero exponents; two such lists with the same exponents
  are equal. So `mkMult` depends only on the exponents of its factors: it is idempotent and cancels
  common factors, which gives the uniqueness of normal forms used for comparing half-keys. -/

/-- The exponent of the atom `a` in a list of factors. -/
def fw (fs : List (Bytes × Int)) (a : Bytes) : Int := (fs.map fun p => if p.1 = a then p.2 else 0).sum

omit [Bytes.Has AppF] in
theorem fw_cons (p : Bytes × Int) (fs : List (Bytes × Int)) (a : Bytes) :
    fw (p :: fs) a = (if p.1 = a then p.2 else 0) + fw fs a := by simp [fw]

omit [Bytes.Has AppF] in
theorem fw_append (fs gs : List (Bytes × Int)) (a : Bytes) : fw (fs ++ gs) a = fw fs a + fw gs a := by
  simp [fw, List.sum_append]

omit [Bytes.Has AppF] in
theorem fw_perm {fs gs : List (Bytes × Int)} (h : fs.Perm gs) (a : Bytes) : fw fs a = fw gs a := by
  induction h with
  | nil => rfl
  | cons x _ ih => rw [fw_cons, fw_cons, ih]
  | swap x y l => rw [fw_cons, fw_cons, fw_cons, fw_cons]; omega
  | trans _ _ ih1 ih2 => rw [ih1, ih2]

/-- `dhCollect` before dropping zero exponents: merge adjacent equal atoms. -/
def dhMerge (l : List (Bytes × Int)) : List (Bytes × Int) :=
  l.foldr (fun (a, k) acc => match acc with
    | (b, l) :: rest => if compare a b == .eq then (a, k + l) :: rest else (a, k) :: acc
    | [] => [(a, k)]) []

omit [Bytes.Has AppF] in
theorem dhCollect_eq (fs : List (Bytes × Int)) :
    dhCollect fs = (dhMerge (fs.mergeSort (fun a b => compare a.1 b.1 != .gt))).filter (·.2 != 0) := rfl

omit [Bytes.Has AppF] in
theorem fw_dhMerge (l : List (Bytes × Int)) (a : Bytes) : fw (dhMerge l) a = fw l a := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [dhMerge, List.foldr_cons] at ih ⊢
    revert ih
    generalize List.foldr _ [] xs = m
    intro ih
    rcases m with _ | ⟨⟨b, l'⟩, rest⟩
    · simp only [fw_cons] at ih ⊢; omega
    · simp only
      split
      · rename_i hbe
        have hxb : x.1 = b := Std.LawfulEqOrd.eq_of_compare (by simpa using hbe)
        subst hxb
        simp only [fw_cons] at ih ⊢
        by_cases hxa : x.1 = a <;> simp only [hxa, ↓reduceIte] at ih ⊢ <;> omega
      · simp only [fw_cons] at ih ⊢
        omega

omit [Bytes.Has AppF] in
theorem fw_filter_ne (l : List (Bytes × Int)) (a : Bytes) : fw (l.filter (·.2 != 0)) a = fw l a := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    rw [List.filter_cons]
    split
    · rw [fw_cons, fw_cons, ih]
    · rename_i h
      simp only [bne_iff_ne, ne_eq, Decidable.not_not] at h
      rw [fw_cons, ih, h]; simp

omit [Bytes.Has AppF] in
/-- **`dhCollect` keeps the exponents.** -/
theorem fw_dhCollect (fs : List (Bytes × Int)) (a : Bytes) : fw (dhCollect fs) a = fw fs a := by
  rw [dhCollect_eq, fw_filter_ne, fw_dhMerge, fw_perm (List.mergeSort_perm _ _)]

/-- A canonical list of factors: strictly sorted by atom, nonzero exponents. -/
def DCanon (cs : List (Bytes × Int)) : Prop :=
  cs.Pairwise (fun p q => compare p.1 q.1 = .lt) ∧ ∀ p ∈ cs, p.2 ≠ 0

omit [Bytes.Has AppF] in
theorem dhMerge_cons (x : Bytes × Int) (xs : List (Bytes × Int)) :
    dhMerge (x :: xs) = match dhMerge xs with
      | (b, l) :: rest => if compare x.1 b == Ordering.eq then (x.1, x.2 + l) :: rest else (x.1, x.2) :: dhMerge xs
      | [] => [(x.1, x.2)] := rfl

omit [Bytes.Has AppF] in
theorem dhMerge_sorted : ∀ {l : List (Bytes × Int)},
    l.Pairwise (fun p q => (compare p.1 q.1 != .gt) = true) →
    (dhMerge l).Pairwise (fun p q => compare p.1 q.1 = .lt) ∧ ∀ q ∈ dhMerge l, ∃ p ∈ l, p.1 = q.1
  | [], _ => ⟨List.Pairwise.nil, by simp [dhMerge]⟩
  | x :: xs, h => by
    obtain ⟨hx, hxs⟩ := List.pairwise_cons.1 h
    obtain ⟨ih1, ih2⟩ := dhMerge_sorted hxs
    have hle : ∀ q ∈ dhMerge xs, compare x.1 q.1 ≠ .gt := by
      intro q hq
      obtain ⟨p, hp, hpq⟩ := ih2 q hq
      have := hx p hp
      rw [← hpq]; simpa using this
    rw [dhMerge_cons]
    revert ih1 ih2 hle
    generalize dhMerge xs = m
    intro ih1 ih2 hle
    rcases m with _ | ⟨⟨b, l'⟩, rest⟩
    · simp
    · simp only
      have hrest := List.pairwise_cons.1 ih1
      split
      · rename_i hbe
        have hxb : x.1 = b := Std.LawfulEqOrd.eq_of_compare (by simpa using hbe)
        refine ⟨List.pairwise_cons.2 ⟨fun q hq => by rw [hxb]; exact hrest.1 q hq, hrest.2⟩, ?_⟩
        intro q hq
        rcases List.mem_cons.1 hq with rfl | hq
        · exact ⟨x, List.mem_cons_self, rfl⟩
        · obtain ⟨p, hp, hpq⟩ := ih2 q (List.mem_cons_of_mem _ hq)
          exact ⟨p, List.mem_cons_of_mem _ hp, hpq⟩
      · rename_i hbe
        have hlt : compare x.1 b = .lt := by
          have h1 := hle (b, l') List.mem_cons_self
          simp only [beq_iff_eq] at hbe
          cases hc : compare x.1 b <;> simp_all
        refine ⟨List.pairwise_cons.2 ⟨fun q hq => ?_, ih1⟩, ?_⟩
        · rcases List.mem_cons.1 hq with rfl | hq
          · exact hlt
          · exact Std.TransCmp.lt_trans hlt (hrest.1 q hq)
        · intro q hq
          rcases List.mem_cons.1 hq with rfl | hq
          · exact ⟨x, List.mem_cons_self, rfl⟩
          · obtain ⟨p, hp, hpq⟩ := ih2 q hq
            exact ⟨p, List.mem_cons_of_mem _ hp, hpq⟩

omit [Bytes.Has AppF] in
/-- **`dhCollect` returns a canonical list.** -/
theorem dhCollect_canon (fs : List (Bytes × Int)) : DCanon (dhCollect fs) := by
  rw [dhCollect_eq]
  have hs := List.pairwise_mergeSort (le := fun a b : Bytes × Int => compare a.1 b.1 != .gt)
    (fun a b c hab hbc => by
      simp only [bne_iff_ne, ne_eq] at hab hbc ⊢
      have h1 : (compare a.1 b.1).isLE = true := by cases h : compare a.1 b.1 <;> simp_all
      have h2 : (compare b.1 c.1).isLE = true := by cases h : compare b.1 c.1 <;> simp_all
      have := Std.TransCmp.isLE_trans h1 h2
      cases h : compare a.1 c.1 <;> simp_all)
    (fun a b => by
      simp only [Bool.or_eq_true, bne_iff_ne, ne_eq]
      by_cases h : compare a.1 b.1 = .gt
      · right; rw [Std.OrientedCmp.gt_iff_lt] at h; rw [h]; simp
      · left; exact h) fs
  refine ⟨(dhMerge_sorted hs).1.sublist List.filter_sublist, fun p hp => ?_⟩
  have := (List.mem_filter.1 hp).2
  simpa using this

omit [Bytes.Has AppF] in
theorem fw_canon_mem {cs : List (Bytes × Int)} (h : DCanon cs) {p : Bytes × Int} (hp : p ∈ cs) : fw cs p.1 = p.2 := by
  obtain ⟨hs, -⟩ := h
  revert hs hp
  induction cs with
  | nil => intro hp _; cases hp
  | cons q rest ih =>
    intro hp hs
    obtain ⟨hq, hrest⟩ := List.pairwise_cons.1 hs
    have hz : ∀ r ∈ rest, r.1 ≠ q.1 := fun r hr he => by
      have h1 := hq r hr
      have h2 : compare q.1 q.1 = Ordering.eq := Std.LawfulEqCmp.compare_eq_iff_eq.2 rfl
      rw [he, h2] at h1; cases h1
    rcases List.mem_cons.1 hp with rfl | hp
    · rw [fw_cons, if_pos rfl]
      suffices fw rest p.1 = 0 by omega
      clear ih hp hq hrest hs
      induction rest with
      | nil => rfl
      | cons r rs ih' =>
        rw [fw_cons, if_neg (hz r List.mem_cons_self), ih' (fun r' hr' => hz r' (List.mem_cons_of_mem _ hr'))]
        simp
    · have hne : q.1 ≠ p.1 := fun he => hz p hp he.symm
      rw [fw_cons, if_neg hne, ih hp hrest]; simp

omit [Bytes.Has AppF] in
theorem fw_zero_of_not_mem {cs : List (Bytes × Int)} {a : Bytes} (h : ∀ p ∈ cs, p.1 ≠ a) : fw cs a = 0 := by
  induction cs with
  | nil => rfl
  | cons q rest ih =>
    rw [fw_cons, if_neg (h q List.mem_cons_self), ih (fun p hp => h p (List.mem_cons_of_mem _ hp))]; simp

/-- An atom with a nonzero exponent is an atom of the value (D61). -/
theorem mem_dhAtoms_of_fw {e a : Bytes} (h : fw (dhFactors e) a ≠ 0) : a ∈ dhAtoms e := by
  by_cases hn : a ∈ dhAtoms e
  · exact hn
  · exact absurd (fw_zero_of_not_mem fun p hp hpa => hn (List.mem_map.2 ⟨p, hp, hpa⟩)) h

omit [Bytes.Has AppF] in
/-- Keeping the factors of some atoms keeps their exponents (D69). -/
theorem fw_filter_fst (q : Bytes → Bool) (l : List (Bytes × Int)) (a : Bytes) :
    fw (l.filter (fun p => q p.1)) a = if q a then fw l a else 0 := by
  induction l with
  | nil => simp [fw]
  | cons x xs ih =>
    rw [List.filter_cons]
    by_cases hx : q x.1 = true
    · simp only [hx, ↓reduceIte, fw_cons, ih]
      by_cases hxa : x.1 = a
      · subst hxa; simp [hx]
      · simp only [hxa, ↓reduceIte, Int.zero_add]
    · simp only [hx, Bool.false_eq_true, ↓reduceIte, ih, fw_cons]
      by_cases hxa : x.1 = a
      · subst hxa; simp [hx]
      · simp [hxa]

omit [Bytes.Has AppF] in
theorem mem_canon_iff {cs : List (Bytes × Int)} (h : DCanon cs) (p : Bytes × Int) :
    p ∈ cs ↔ p.2 ≠ 0 ∧ fw cs p.1 = p.2 := by
  refine ⟨fun hp => ⟨h.2 p hp, fw_canon_mem h hp⟩, fun ⟨hne, hfw⟩ => ?_⟩
  by_cases hex : ∃ q ∈ cs, q.1 = p.1
  · obtain ⟨q, hq, hqp⟩ := hex
    have := fw_canon_mem h hq
    rw [hqp, hfw] at this
    have : q = p := Prod.ext hqp this.symm
    rw [← this]; exact hq
  · simp only [not_exists, not_and] at hex
    rw [fw_zero_of_not_mem hex] at hfw
    exact absurd hfw.symm hne

omit [Bytes.Def] [Bytes.Has AppF] in
theorem eq_of_pairwise_asymm {α : Type} {R : α → α → Prop} (hR : ∀ x y, R x y → ¬ R y x) :
    ∀ {l1 l2 : List α}, l1.Pairwise R → l2.Pairwise R → (∀ x, x ∈ l1 ↔ x ∈ l2) → l1 = l2
  | [], [], _, _, _ => rfl
  | [], b :: _, _, _, hm => absurd ((hm b).2 List.mem_cons_self) (by simp)
  | a :: _, [], _, _, hm => absurd ((hm a).1 List.mem_cons_self) (by simp)
  | a :: t1, b :: t2, h1, h2, hm => by
    obtain ⟨ha, ht1⟩ := List.pairwise_cons.1 h1
    obtain ⟨hb, ht2⟩ := List.pairwise_cons.1 h2
    have hab : a = b := by
      rcases List.mem_cons.1 ((hm a).1 List.mem_cons_self) with h | h
      · exact h
      · rcases List.mem_cons.1 ((hm b).2 List.mem_cons_self) with h' | h'
        · exact h'.symm
        · exact absurd (hb a h) (hR _ _ (ha b h'))
    subst hab
    have hirr : ∀ x, ¬ R x x := fun x hx => hR x x hx hx
    have ha1 : a ∉ t1 := fun h => hirr a (ha a h)
    have ha2 : a ∉ t2 := fun h => hirr a (hb a h)
    rw [eq_of_pairwise_asymm hR ht1 ht2 (fun x => ⟨fun hx => ?_, fun hx => ?_⟩)]
    · rcases List.mem_cons.1 ((hm x).1 (List.mem_cons_of_mem _ hx)) with rfl | h
      · exact absurd hx ha1
      · exact h
    · rcases List.mem_cons.1 ((hm x).2 (List.mem_cons_of_mem _ hx)) with rfl | h
      · exact absurd hx ha2
      · exact h

omit [Bytes.Has AppF] in
/-- **Canonical lists with the same exponents are equal.** -/
theorem canon_eq {cs ds : List (Bytes × Int)} (hc : DCanon cs) (hd : DCanon ds) (h : ∀ a, fw cs a = fw ds a) :
    cs = ds :=
  eq_of_pairwise_asymm (R := fun p q => compare p.1 q.1 = .lt)
    (fun x y hxy hyx => by
      have := Std.OrientedCmp.gt_iff_lt.2 hxy; rw [hyx] at this; cases this)
    hc.1 hd.1 (fun p => by rw [mem_canon_iff hc, mem_canon_iff hd, h])

theorem dhFactors_prod (xs : List Bytes) :
    dhFactors (match xs with | [x] => x | xs => node "mult" xs) = xs.flatMap dhFactors := by
  split
  · simp
  · rw [dhFactors_node]; simp [dhBody]

theorem dhFactors_mult (xs : List Bytes) : dhFactors (node "mult" xs) = xs.flatMap dhFactors := by
  rw [dhFactors_node]; simp [dhBody]

theorem dhFactors_inv1 (x : Bytes) : dhFactors (node "inv" [x]) = (dhFactors x).map fun (a, k) => (a, -k) := by
  rw [dhFactors_node]; simp [dhBody]

theorem dhFactors_one : dhFactors (node "one" []) = [] := by
  rw [dhFactors_node]; simp [dhBody]

omit [Bytes.Has AppF] in
theorem fw_map_neg (fs : List (Bytes × Int)) (a : Bytes) : fw (fs.map fun (b, k) => (b, -k)) a = - fw fs a := by
  induction fs with
  | nil => rfl
  | cons p ps ih =>
    rcases p with ⟨b, k⟩
    simp only [List.map_cons, fw_cons, ih]
    split <;> omega

theorem fw_flatMap_atomic {xs : List Bytes} (h : ∀ x ∈ xs, dhFactors x = [(x, 1)]) (a : Bytes) :
    fw (xs.flatMap dhFactors) a = (xs.count a : Int) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.flatMap_cons, fw_append, h x List.mem_cons_self, ih (fun y hy => h y (List.mem_cons_of_mem _ hy)),
      List.count_cons, fw_cons]
    by_cases hx : x = a <;> simp [hx, fw] <;> omega

omit [Bytes.Has AppF] in
theorem fw_split (cs : List (Bytes × Int)) (a : Bytes) :
    fw cs a = (((cs.filter (·.2 > 0)).flatMap fun p => List.replicate p.2.natAbs p.1).count a : Int) -
      (((cs.filter (·.2 < 0)).flatMap fun p => List.replicate p.2.natAbs p.1).count a : Int) := by
  induction cs with
  | nil => simp [fw]
  | cons p ps ih =>
    rw [fw_cons, ih, List.filter_cons, List.filter_cons]
    by_cases hp : p.2 > 0
    · have hn : ¬ p.2 < 0 := by omega
      simp only [hp, hn, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte, List.flatMap_cons,
        List.count_append, List.count_replicate]
      by_cases hx : p.1 = a
      · simp only [hx, beq_self_eq_true, ↓reduceIte]; push_cast; omega
      · simp only [hx, ↓reduceIte, beq_iff_eq, Bool.false_eq_true]; push_cast; omega
    · by_cases hn : p.2 < 0
      · simp only [hp, hn, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte, List.flatMap_cons,
          List.count_append, List.count_replicate]
        by_cases hx : p.1 = a
        · simp only [hx, beq_self_eq_true, ↓reduceIte]; push_cast; omega
        · simp only [hx, ↓reduceIte, beq_iff_eq, Bool.false_eq_true]; push_cast; omega
      · have h0 : p.2 = 0 := by omega
        simp only [hp, hn, decide_false, Bool.false_eq_true, ↓reduceIte, h0]
        split <;> simp

/-- **The factors of `dhOfFactors cs` have the exponents of `cs`** (for atomic `cs`). -/
theorem fw_dhOfFactors {cs : List (Bytes × Int)} (hat : ∀ p ∈ cs, dhFactors p.1 = [(p.1, 1)]) (a : Bytes) :
    fw (dhFactors (dhOfFactors cs)) a = fw cs a := by
  have hatom : ∀ (q : (Bytes × Int) → Bool),
      ∀ x ∈ (cs.filter q).flatMap (fun p => List.replicate p.2.natAbs p.1), dhFactors x = [(x, 1)] := by
    intro q x hx
    obtain ⟨p, hp, hx⟩ := List.mem_flatMap.1 hx
    rw [List.eq_of_mem_replicate hx]
    exact hat p (List.mem_filter.1 hp).1
  rw [fw_split cs a]
  unfold dhOfFactors
  simp only
  split
  · next h1 h2 =>
    rw [dhFactors_one, h1, h2]; simp [fw]
  · next _ _ h2 _ =>
    erw [dhFactors_prod]
    rw [fw_flatMap_atomic (hatom _), h2]; simp
  · next _ _ h1 _ =>
    rw [dhFactors_inv1, fw_map_neg]
    erw [dhFactors_prod]
    rw [fw_flatMap_atomic (hatom _), h1]; simp
  · rw [dhFactors_mult]
    rw [fw_perm ((List.mergeSort_perm _ _).flatMap_right _), List.flatMap_append, fw_append,
      fw_flatMap_atomic (hatom _)]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, dhFactors_inv1, fw_map_neg]
    erw [dhFactors_prod]
    rw [fw_flatMap_atomic (hatom _)]
    omega

theorem collect_mult_atomic {args : List Bytes} :
    ∀ p ∈ dhCollect (args.flatMap dhFactors), dhFactors p.1 = [(p.1, 1)] := fun p hp => by
  obtain ⟨_, _, _, h⟩ := mem_collect_mult hp; exact h

theorem fw_mkMult (xs : List Bytes) (a : Bytes) : fw (dhFactors (mkMult xs)) a = fw (xs.flatMap dhFactors) a := by
  unfold mkMult; rw [fw_dhOfFactors collect_mult_atomic, fw_dhCollect]

theorem fw_mkInv (x : Bytes) (a : Bytes) : fw (dhFactors (mkInv x)) a = - fw (dhFactors x) a := by
  unfold mkInv; rw [fw_dhOfFactors (fun p hp => (mem_collect_inv hp).2), fw_dhCollect, fw_map_neg]

/-- **A product depends only on the exponents of its factors.** -/
theorem mkMult_eq_of_fw {xs ys : List Bytes} (h : ∀ a, fw (xs.flatMap dhFactors) a = fw (ys.flatMap dhFactors) a) :
    mkMult xs = mkMult ys := by
  have hc : dhCollect (xs.flatMap dhFactors) = dhCollect (ys.flatMap dhFactors) :=
    canon_eq (dhCollect_canon _) (dhCollect_canon _) (fun a => by rw [fw_dhCollect, fw_dhCollect, h])
  unfold mkMult
  rw [hc]

theorem mkMult_comm (x y : Bytes) : mkMult [x, y] = mkMult [y, x] :=
  mkMult_eq_of_fw fun a => by simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, fw_append]; omega

/-- **Cancellation**: `x*l = y*l` gives `x = y` for canonical `x` and `y`. -/
theorem mkMult_cancel {x y l : Bytes} (h : mkMult [x, l] = mkMult [y, l]) : mkMult [x] = mkMult [y] :=
  mkMult_eq_of_fw fun a => by
    have := congrArg (fun r => fw (dhFactors r) a) h
    simp only [fw_mkMult, List.flatMap_cons, List.flatMap_nil, List.append_nil, fw_append] at this ⊢
    omega

theorem mkMult_atom {x : Bytes} (h : dhFactors x = [(x, 1)]) : mkMult [x] = x := by
  have hc : dhCollect [(x, 1)] = [(x, 1)] :=
    canon_eq (dhCollect_canon _) ⟨List.pairwise_singleton _ _, by simp⟩ (fun a => by rw [fw_dhCollect])
  unfold mkMult
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, h, hc]
  simp [dhOfFactors]

end Atoms

theorem app_exp {sig : Signature} [Bytes.Def] [Bytes.Has AppF] (hdh : sig.dh = true) (x e : Bytes) :
    app sig "exp" [x, e] = mkExp x e := by
  unfold app
  simp [hdh, Signature.dhSyms, dhApp]

/-! ## The subterm relation `<<` -/

section Subterms

variable [Bytes.Def] [Bytes.Has AppF]

/-- `StrictSubtermAC` is monotone in the list of AC symbols. -/
theorem StrictSubtermAC.mono {acs acs' : List String} (hsub : ∀ f ∈ acs, f ∈ acs') {x y : Bytes}
    (h : StrictSubtermAC acs x y) : StrictSubtermAC acs' x y := by
  induction h with
  | arg hv hx => exact .arg hv hx
  | sum hf hv h2 hl hs => exact .sum (hsub _ hf) hv h2 hl hs
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2

/-- `StrictSubtermAC` extends `StrictSubterm` whenever `"union" ∈ acs`. -/
theorem StrictSubterm.toAC {acs : List String} (hu : "union" ∈ acs) {x y : Bytes} (h : StrictSubterm x y) :
    StrictSubtermAC acs x y := by
  induction h with
  | arg hv hx => exact .arg hv hx
  | union hv h2 hl hs => exact .sum hu hv h2 hl hs
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2

/-- `StrictSubtermAC ["union"]` is `StrictSubterm`. -/
theorem strictSubtermAC_union {x y : Bytes} : StrictSubtermAC ["union"] x y ↔ StrictSubterm x y := by
  refine ⟨fun h => ?_, StrictSubterm.toAC (by simp)⟩
  induction h with
  | arg hv hx => exact .arg hv hx
  | sum hf hv h2 hl hs =>
    simp only [List.mem_singleton] at hf; subst hf
    exact .union hv h2 hl hs
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2

/-- `StrictSubtermAC []` implies `StrictSubterm`. -/
theorem StrictSubtermAC.toStrictSubterm_nil {x y : Bytes} (h : StrictSubtermAC [] x y) :
    StrictSubterm x y := by
  induction h with
  | arg hv hx => exact .arg hv hx
  | sum hf => cases hf
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2

end Subterms

end Tamarin
