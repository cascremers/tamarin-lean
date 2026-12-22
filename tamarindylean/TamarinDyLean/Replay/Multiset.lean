/- Inverting builtin multiset union on normal values in a trace guard. -/
import TamarinDyLean.ProtocolProofs.Multiset

namespace TamarinDyLean.Replay.Multiset
open DY Tamarin Tamarin.Semantics

theorem erase_perm {α : Type} [BEq α] [LawfulBEq α] {xs ys zs : List α}
    (hp : xs.Perm (ys ++ zs)) :
    (ys.foldl List.erase xs).Perm zs := by
  induction ys generalizing xs with
  | nil => simpa using hp
  | cons y ys ih =>
    apply ih
    simpa using hp.erase y

variable [Bytes.Def] [Bytes.Has AppF]

/-- Reassemble an already flattened list, in any order. -/
def assemble (xs : List Bytes) : Bytes :=
  match xs.mergeSort ule with
  | [v] => v
  | ys => node "union" ys

/-- Every union in the value, including a subterm returned by a rewrite,
    is a nonempty sorted list with at least two entries. -/
private inductive Canonical : Bytes → Prop
  | atom (b : Bytes) : b.view? AppF = none → Canonical b
  | app (f : String) (xs : List Bytes) : f ≠ "union" → (∀ x ∈ xs, Canonical x) → Canonical (node f xs)
  | union (xs : List Bytes) : 2 ≤ xs.length → xs.mergeSort ule = xs →
      (∀ x ∈ xs, Canonical x) → Canonical (node "union" xs)

private theorem Canonical.args {g : String} {xs : List Bytes} (h : Canonical (node g xs)) :
    ∀ x ∈ xs, Canonical x := by
  generalize he : node g xs = b at h
  cases h with
  | atom _ hv => rw [← he] at hv; simp [view_node] at hv
  | app _ _ _ ha | union _ _ _ ha => obtain ⟨-, rfl⟩ := node_inj he; exact ha

variable [Bytes.Has Literal.BytesPart.Functor] [Bytes.Has Random.BytesPart.Functor]

private theorem Canonical.parts {b : Bytes} (h : Canonical b) :
    1 ≤ (unionArgs b).length ∧ (∀ x ∈ unionArgs b, Canonical x) ∧ assemble (unionArgs b) = b := by
  cases h with
  | atom b hv =>
    rw [unionArgs_of_none hv]
    exact ⟨by simp, by simpa using Canonical.atom b hv, by simp [assemble]⟩
  | app f xs hf ha =>
    rw [unionArgs_node hf]
    exact ⟨by simp, by simpa using Canonical.app f xs hf ha, by simp [assemble]⟩
  | union xs hl hs ha =>
    rw [unionArgs_union]
    refine ⟨by omega, ha, ?_⟩
    unfold assemble
    rw [hs]
    split
    · simp at hl
    · rfl

private theorem Canonical.sum {args : List Bytes} (ha : ∀ a ∈ args, Canonical a)
    (hn : 2 ≤ args.length) : Canonical (mkUnion args) := by
  let xs := args.flatMap unionArgs
  have hl : 2 ≤ xs.length :=
    Nat.le_trans hn (length_flatMap_ge fun a h => (ha a h).parts.1)
  have hp := List.mergeSort_perm xs ule
  have hn' : 2 ≤ (xs.mergeSort ule).length := hp.length_eq.symm ▸ hl
  change Canonical (assemble xs)
  unfold assemble
  split
  · next h => rw [h] at hn'; simp at hn'
  · refine .union _ hn' (mergeSort_perm_eq hp) ?_
    intro x hx
    obtain ⟨a, h, hm⟩ := List.mem_flatMap.mp (hp.subset hx)
    exact (ha a h).parts.2.1 x hm

/-- Only use a remainder to exhaust a quantifier when normal values
    can be recovered exactly from their multiset elements. -/
def canInvert (sig : Signature) : Bool :=
  sig.multiset && !sig.dh && !sig.xor && sig.ac.isEmpty &&
  !sig.hasSym "union" 0 && !sig.hasSym "union" 1 &&
  sig.rules.all (fun r => rhsSimpleN "union" r.rhs)

variable {sig : Signature}

private theorem canonical (hd : BytesDisjoint) (hs : canInvert sig)
    {b : Bytes} (hn : IsNormal sig b) : Canonical b := by
  simp only [canInvert, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_iff, and_assoc] at hs
  obtain ⟨hm, hdh, hx, hac, h0, h1, hr⟩ := hs
  induction hn with
  | pub b hb => exact .atom b (view_none_of_pub hd hb)
  | fresh b hb => exact .atom b (view_none_of_fresh hd hb)
  | app f args h _ ih =>
    unfold Tamarin.app
    by_cases hu : f = "union"
    · subst f
      simp only [hm, decide_true, Bool.and_self, ↓reduceIte]
      apply Canonical.sum ih
      by_cases hlt : 2 ≤ args.length
      · exact hlt
      rcases (by omega : args.length = 0 ∨ args.length = 1) with he | he <;> simp [he, h0, h1] at h
    · simp only [hm, hdh, hx, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hu, decide_false, Bool.and_false]
      cases hfs : sig.rules.findSome? (fun r => r.rewrite? f args) with
      | none => simp only [Signature.acSym?, hac, List.find?_nil]; exact .app f args hu ih
      | some b =>
        obtain ⟨r, hr', hrw⟩ := List.exists_of_findSome?_eq_some hfs
        exact rewrite_closed Canonical.args (.app "⊥" [] (by decide) (by simp))
          ((rhsSimpleN_cases (List.all_eq_true.mp hr r hr')).imp_right fun ⟨g, hg, hne⟩ =>
            ⟨g, hg, .app g [] hne (by simp)⟩) hrw ih

/-- A constructor element survives flattening, including the singleton case. -/
theorem element {args : List Bytes} {v : Bytes} (ha : v ∈ args.flatMap unionArgs) (hv : unionArgs v = [v]) :
    v ∈ unionArgs (mkUnion args) := by
  have hm := (List.mergeSort_perm (args.flatMap unionArgs) ule).symm.subset ha
  change v ∈ unionArgs (assemble _)
  unfold assemble
  split
  · next he => rw [he] at hm; obtain rfl := List.mem_singleton.mp hm; simp [hv]
  · rw [unionArgs_union]; exact hm

/-- Two nonempty summands contribute their elements with multiplicity. -/
theorem pair_parts {a b : Bytes} (ha : unionArgs a ≠ []) (hb : unionArgs b ≠ []) :
    (unionArgs (mkUnion [a,b])).Perm (unionArgs a ++ unionArgs b) := by
  have hp : (([a,b].flatMap unionArgs).mergeSort ule).Perm (unionArgs a ++ unionArgs b) := by
    simpa using List.mergeSort_perm ([a,b].flatMap unionArgs) ule
  have hn := hp.length_eq
  rw [List.length_append] at hn
  have := List.length_pos_iff.mpr ha
  have := List.length_pos_iff.mpr hb
  change (unionArgs (assemble _)).Perm _
  unfold assemble
  split
  · next he => rw [he] at hn; simp at hn; omega
  · rw [unionArgs_union]; exact hp

theorem normal_parts (hd : BytesDisjoint) (hs : canInvert sig) {b : Bytes}
    (hb : IsNormal sig b) : unionArgs b ≠ [] :=
  List.length_pos_iff.mp (canonical hd hs hb).parts.1

/-- Removing any list of summands, with multiplicities, recovers the normal
    remainder regardless of their ordering or grouping. -/
theorem remainder (hd : BytesDisjoint) (hs : canInvert sig) {b : Bytes} {xs ys : List Bytes}
    (hb : IsNormal sig b) (hp : xs.Perm (ys ++ unionArgs b)) :
    ys.length < xs.length ∧ assemble (ys.foldl List.erase xs) = b := by
  obtain ⟨hl, -, hr⟩ := (canonical hd hs hb).parts
  refine ⟨?_, ?_⟩
  · rw [hp.length_eq, List.length_append]; omega
  · unfold assemble at hr ⊢
    rw [mergeSort_perm_eq (erase_perm hp)]
    exact hr

end TamarinDyLean.Replay.Multiset
