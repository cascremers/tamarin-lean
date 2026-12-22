/-
  The normaliser decides the equational theory of the built-in `bilinear-pairing`.

  Tamarin's built-in `bilinear-pairing` "includes all of the previous `diffie-hellman` theory"
  and adds point multiplication `pmult(x, p)`, of the scalar `x` with the point `p`, and the
  bilinear map `em(p, q)` of two points. The Tamarin book states its equations (`Semantics.bpEqs`,
  `Tamarin/Semantics/BuiltinEquationalTheories.lean`):

    `em(p, q) = em(q, p)`                       `pmult(1, p) = p`
    `pmult(x, pmult(y, p)) = pmult(x*y, p)`     `em(pmult(x, p), q) = em(p, q)^x`

  The model computes with normal forms (`bpApp`, `Semantics/Term.lean`): a point is a base point
  `p` that is not a point multiplication, or `pmult(s, p)` with a scalar `s` other than `1`; a
  pairing is `em(p, q)` of two base points in order, raised to the product of their scalars. This
  file proves that these normal forms decide the equations (`val_eq_iff_eqE_bp`, and
  `eval_eq_iff_eqE_bp` for `GTerm`):

    `t.val sig fv pv = u.val sig fv pv ↔ EqE sig.equations t u`

  for a signature with the built-ins `diffie-hellman` and `bilinear-pairing` (and none of
  `multiset`, `xor` or user-defined AC symbols), whose own equations are subterm-convergent,
  confluent as rewriting on terms, and mention none of the seven symbols `exp`, `mult`, `inv`,
  `one`, `DH_neutral`, `pmult` and `em` (`Signature.bpFree`, decidable), and for messages `t`,
  `u` whose products have two arguments (`Semantics.Term.DHBinary`, as for Diffie-Hellman). Here
  `sig.equations` are the theory's equations, the seven of Diffie-Hellman and the four above.
  An application of `pmult` or `em` to another number of arguments has no equation, and the
  model keeps it as a node. The direction from right to left holds for all messages
  (`val_respects_bp`), and the direction from left to right does not need confluence
  (`eqE_of_val_eq_bp`).
  The model normalises with the rules of the signature, which may include derived rules, and
  `sig.equations` has the theory's equations without them. The theorem therefore asks that the
  derived rules follow from the equations (`Signature.derivedFollow`,
  `Equations/DerivedRules.lean`), which holds by evaluation for a signature without derived
  rules.

  Bilinear pairing is a family of normalised symbols in the sense of `NormaliseFamilies.lean`,
  next to Diffie-Hellman.

  Part 1 is about values. A value is in the normal form of bilinear pairing at every node
  (`BPC`) when the point of each `pmult` is not a `pmult` and its scalar is not `1`, and the
  arguments of each `em` are not `pmult`s and are in order. On such values the four equations
  hold (`mkEm_comm`, `mkPMult_one`, `mkPMult_mkPMult`, `mkEm_mkPMult`), `bpApp` and `dhApp` keep
  the normal form (`BPC_bpApp`, `BPC_dhApp`), and an application in normal form at its root is
  its own value (`bpApp_of_bpc`).

  Part 2 states the four equations as lemmas about `EqE`.

  Part 3 is the family. For canonical arguments, a point multiplication and a pairing have a
  canonical message whose value is the one that `bpApp` computes, and which equals the
  application modulo the equations (`canon_pmult_c`, `canon_em_c`, from `canon_mult_c` and
  `canon_exp_c` for the scalars and the power). So the two symbols are normalised on canonical
  arguments (`bp_normalisesOn`).

  Part 4 instantiates the theorems of `NormaliseFamilies.lean` with the two families
  Diffie-Hellman and bilinear pairing: canonical normal forms (`hasCanonical_bp`,
  `exists_canon_val_bp`), the theorem, and taking a value apart (`val_node_args_bp`).
-/
import TamarinDyLean.Equations.NormaliseFamilies

set_option linter.unusedSectionVars false

namespace Tamarin

open Semantics

open DY

variable {FN PN : Type} [DecidableEq FN] [DecidableEq PN]

/-- The product `a*b`, the inverse `inv(a)`, the unit `1` and the power `a^b`, as messages. -/
local notation:70 a:70 " ⋆ " b:71 => Semantics.Term.app "mult" [a, b]
local notation:max a:max "⁻¹" => Semantics.Term.app "inv" [a]
local notation "𝟙" => Semantics.Term.app "one" []
local notation:75 a:76 " ^^ " b:75 => Semantics.Term.app "exp" [a, b]

/-! # Part 1: the normal forms of bilinear pairing, on values -/

section BPValues

variable [Bytes.Def] [Bytes.Has AppF]
variable [Bytes.Has Literal.BytesPart.Functor] [Bytes.Has Random.BytesPart.Functor]

/-- The value is not a point multiplication `pmult(t, q)`. -/
def NotPMult (p : Bytes) : Prop := ∀ t q, p.view? AppF ≠ some ⟨"pmult", [t, q]⟩

theorem bpSplit_node (s q : Bytes) : bpSplit (node "pmult" [s, q]) = (s, q) := by
  unfold bpSplit
  rw [view_node]
  rfl

theorem bpSplit_of_notPMult {p : Bytes} (h : NotPMult p) : bpSplit p = (node "one" [], p) := by
  unfold bpSplit
  split
  · rename_i v hv
    split
    · rename_i s q hsym hargs
      exact absurd (by rw [hv]; cases v; simp_all) (h s q)
    · rfl
  · rfl

theorem pmult_or_notPMult (p : Bytes) : (∃ s q, p = node "pmult" [s, q]) ∨ NotPMult p := by
  by_cases h : ∃ s q, p.view? AppF = some ⟨"pmult", [s, q]⟩
  · obtain ⟨s, q, h⟩ := h
    exact .inl ⟨s, q, by simpa using eq_node_of_view' h⟩
  · exact .inr (fun t q hv => h ⟨t, q, hv⟩)

theorem notPMult_node {f : String} {args : List Bytes} (h : ∀ t q, ¬ (f = "pmult" ∧ args = [t, q])) :
    NotPMult (node f args) := by
  intro t q hv
  rw [view_node] at hv
  simp only [Option.some.injEq, AppF.mk.injEq] at hv
  exact h t q hv

/-- `pmult(s, p)`: the scalars are multiplied, and the scalar `1` leaves the point. -/
theorem mkPMult_eq (s p : Bytes) :
    mkPMult s p = if mkMult [s, (bpSplit p).1] = node "one" [] then (bpSplit p).2
      else node "pmult" [mkMult [s, (bpSplit p).1], (bpSplit p).2] := by
  unfold mkPMult
  rcases bpSplit p with ⟨t, q⟩
  rfl

/-- `em(p, q)`: the pairing of the base points, in order, raised to the product of the scalars. -/
theorem mkEm_eq (p q : Bytes) :
    mkEm p q = mkExp (if ule (bpSplit p).2 (bpSplit q).2 = true then node "em" [(bpSplit p).2, (bpSplit q).2]
      else node "em" [(bpSplit q).2, (bpSplit p).2]) (mkMult [(bpSplit p).1, (bpSplit q).1]) := by
  unfold mkEm
  rcases bpSplit p with ⟨s, p0⟩
  rcases bpSplit q with ⟨t, q0⟩
  rfl

theorem bpApp_other {f : String} {args : List Bytes} (hp : ∀ s p, ¬ (f = "pmult" ∧ args = [s, p]))
    (he : ∀ p q, ¬ (f = "em" ∧ args = [p, q])) : bpApp f args = node f args := by
  unfold bpApp
  split
  · exact absurd ⟨rfl, rfl⟩ (hp _ _)
  · exact absurd ⟨rfl, rfl⟩ (he _ _)
  · rfl

/-- A node in the normal form of bilinear pairing at its root: the point of a point
    multiplication is not a point multiplication and its scalar is not `1`; the arguments of a
    pairing are not point multiplications, and they are in order. -/
def bpRootOK (f : String) (args : List Bytes) : Prop :=
  (∀ s p, f = "pmult" → args = [s, p] → NotPMult p ∧ s ≠ node "one" []) ∧
  (∀ p q, f = "em" → args = [p, q] → NotPMult p ∧ NotPMult q ∧ ule p q = true)

/-- Every node of the value is in the normal form of bilinear pairing at its root. -/
inductive BPC : Bytes → Prop
  | leaf (b : Bytes) : b.view? AppF = none → BPC b
  | node (f : String) (args : List Bytes) : bpRootOK f args → (∀ a ∈ args, BPC a) → BPC (node f args)

theorem BPC_node_iff {f : String} {args : List Bytes} :
    BPC (node f args) ↔ bpRootOK f args ∧ ∀ a ∈ args, BPC a := by
  constructor
  · intro h
    generalize hx : node f args = x at h
    cases h with
    | leaf b hv => rw [← hx, view_node] at hv; cases hv
    | node f' args' hr ha =>
      obtain ⟨rfl, rfl⟩ := node_inj hx
      exact ⟨hr, ha⟩
  · rintro ⟨hr, ha⟩; exact BPC.node f args hr ha

/-- A symbol other than `pmult` and `em` has no condition at the root. -/
theorem bpRootOK_of_ne {f : String} (h1 : f ≠ "pmult") (h2 : f ≠ "em") (args : List Bytes) : bpRootOK f args :=
  ⟨fun _ _ hf => absurd hf h1, fun _ _ hf => absurd hf h2⟩

theorem BPC_node_of_ne {f : String} (h1 : f ≠ "pmult") (h2 : f ≠ "em") {args : List Bytes}
    (h : ∀ a ∈ args, BPC a) : BPC (node f args) :=
  .node f args (bpRootOK_of_ne h1 h2 args) h

theorem BPC_one : BPC (node "one" []) := BPC_node_of_ne (by decide) (by decide) (by simp)

theorem DHC_one : DHC (node "one" []) :=
  .node "one" [] ⟨fun _ => mkMult_one, fun _ _ h => by simp at h⟩ (by simp)

/-- A value in normal form is a base point that is not a point multiplication, with a scalar:
    either it is the point multiplication of the two, and the scalar is not `1`, or it is the
    base point, and the scalar is `1`. -/
theorem bpc_split {p : Bytes} (h : BPC p) :
    NotPMult (bpSplit p).2 ∧ BPC (bpSplit p).1 ∧ BPC (bpSplit p).2 ∧
      ((p = node "pmult" [(bpSplit p).1, (bpSplit p).2] ∧ (bpSplit p).1 ≠ node "one" []) ∨
        bpSplit p = (node "one" [], p)) := by
  rcases pmult_or_notPMult p with ⟨s, q, rfl⟩ | hnp
  · rw [bpSplit_node]
    obtain ⟨hr, ha⟩ := BPC_node_iff.1 h
    obtain ⟨h1, h2⟩ := hr.1 s q rfl rfl
    exact ⟨h1, ha s (by simp), ha q (by simp), .inl ⟨rfl, h2⟩⟩
  · rw [bpSplit_of_notPMult hnp]
    exact ⟨hnp, BPC_one, h, .inr rfl⟩

theorem dhc_split {p : Bytes} (h : DHC p) : DHC (bpSplit p).1 ∧ DHC (bpSplit p).2 := by
  rcases pmult_or_notPMult p with ⟨s, q, rfl⟩ | hnp
  · rw [bpSplit_node]
    obtain ⟨-, ha⟩ := DHC_node_iff.1 h
    exact ⟨ha s (by simp), ha q (by simp)⟩
  · rw [bpSplit_of_notPMult hnp]
    exact ⟨DHC_one, h⟩

/-- The scalar and the base point of a point multiplication of a value in normal form. -/
theorem bpSplit_mkPMult {p : Bytes} (hnp : NotPMult (bpSplit p).2) (y : Bytes) :
    bpSplit (mkPMult y p) = (mkMult [y, (bpSplit p).1], (bpSplit p).2) := by
  rw [mkPMult_eq]
  split
  · rename_i h
    rw [bpSplit_of_notPMult hnp, h]
  · rw [bpSplit_node]

/-! ## The equations of bilinear pairing, on values in normal form -/

/-- `pmult(x, pmult(y, p)) = pmult(x*y, p)`. -/
theorem mkPMult_mkPMult {p : Bytes} (hp : BPC p) (x y : Bytes) :
    mkPMult x (mkPMult y p) = mkPMult (mkMult [x, y]) p := by
  rw [mkPMult_eq x, bpSplit_mkPMult (bpc_split hp).1, mkPMult_eq (mkMult [x, y]) p, mkMult_assoc]

/-- `pmult(1, p) = p`. -/
theorem mkPMult_one {p : Bytes} (hp : BPC p) (hd : DHC p) : mkPMult (node "one" []) p = p := by
  obtain ⟨-, -, -, h⟩ := bpc_split hp
  rw [mkPMult_eq, mkMult_one_left (dhc_split hd).1]
  rcases h with ⟨h1, h2⟩ | h
  · simp only [h2, ↓reduceIte]
    exact h1.symm
  · rw [h]
    simp

/-- `em(p, q) = em(q, p)`. -/
theorem mkEm_comm (p q : Bytes) : mkEm p q = mkEm q p := by
  rw [mkEm_eq, mkEm_eq, mkMult_comm]
  congr 1
  by_cases h1 : ule (bpSplit p).2 (bpSplit q).2 = true <;> by_cases h2 : ule (bpSplit q).2 (bpSplit p).2 = true
  · rw [ule_antisymm _ _ h1 h2]
  · simp [h1, h2]
  · simp [h1, h2]
  · have := ule_total (bpSplit p).2 (bpSplit q).2
    simp only [Bool.or_eq_true] at this
    rcases this with h | h
    · exact absurd h h1
    · exact absurd h h2

theorem DHC_emBase {a b : Bytes} (ha : DHC a) (hb : DHC b) :
    DHC (if ule a b = true then node "em" [a, b] else node "em" [b, a]) := by
  split
  · exact .node "em" _ ⟨fun h => by simp at h, fun _ _ _ h => by simp at h⟩ (by simpa using ⟨ha, hb⟩)
  · exact .node "em" _ ⟨fun h => by simp at h, fun _ _ _ h => by simp at h⟩ (by simpa using ⟨hb, ha⟩)

/-- `em(pmult(x, p), q) = em(p, q)^x`. -/
theorem mkEm_mkPMult {p q x : Bytes} (hp : BPC p) (hpd : DHC p) (hqd : DHC q) (hx : DHC x) :
    mkEm (mkPMult x p) q = mkExp (mkEm p q) x := by
  rw [mkEm_eq, bpSplit_mkPMult (bpc_split hp).1, mkEm_eq p q,
    mkExp_mkExp (DHC_emBase (dhc_split hpd).2 (dhc_split hqd).2)
      (DHC_mkMult (by simpa using ⟨(dhc_split hpd).1, (dhc_split hqd).1⟩)) hx]
  congr 1
  exact mkMult_eq_of_fw (fun a => by
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, fw_append, fw_mkMult]; omega)

/-! ## The normal forms are kept -/

theorem DHC_node_of_bp {f : String} (hf : f ∈ Signature.bpSyms) {args : List Bytes}
    (h : ∀ a ∈ args, DHC a) : DHC (node f args) := by
  refine .node f args ⟨fun h' => ?_, fun _ _ _ h' => ?_⟩ h
  · simp only [Signature.bpSyms, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl <;> simp at h'
  · subst h'; simp [Signature.bpSyms] at hf

/-- `dhApp` builds normal forms of Diffie-Hellman. -/
theorem DHC_dhApp {f : String} {bs : List Bytes} (h : ∀ b ∈ bs, DHC b) : DHC (dhApp f bs) := by
  by_cases hm : f = "mult"
  · subst hm; exact DHC_mkMult h
  by_cases hi : ∃ x, f = "inv" ∧ bs = [x]
  · obtain ⟨x, rfl, rfl⟩ := hi; exact DHC_mkInv (h _ (by simp))
  by_cases he : ∃ x e, f = "exp" ∧ bs = [x, e]
  · obtain ⟨x, e, rfl, rfl⟩ := he; exact DHC_mkExp (h _ (by simp)) (h _ (by simp))
  · have hi' : ∀ x, ¬ (f = "inv" ∧ bs = [x]) := fun x hx => hi ⟨x, hx⟩
    have he' : ∀ x e, ¬ (f = "exp" ∧ bs = [x, e]) := fun x e hx => he ⟨x, e, hx⟩
    rw [dhApp_other hm hi' he']
    exact .node f bs (rootOK_of_fallthrough hm hi' he') h

/-- `bpApp` keeps the normal form of Diffie-Hellman. -/
theorem DHC_bpApp {f : String} (hf : f ∈ Signature.bpSyms) {bs : List Bytes} (h : ∀ b ∈ bs, DHC b) :
    DHC (bpApp f bs) := by
  by_cases hp : ∃ s p, f = "pmult" ∧ bs = [s, p]
  · obtain ⟨s, p, rfl, rfl⟩ := hp
    show DHC (mkPMult s p)
    have hs := h s (by simp)
    have hpd := dhc_split (h p (by simp))
    rw [mkPMult_eq]
    split
    · exact hpd.2
    · exact DHC_node_of_bp hf (by simpa using ⟨DHC_mkMult (by simpa using ⟨hs, hpd.1⟩), hpd.2⟩)
  by_cases he : ∃ p q, f = "em" ∧ bs = [p, q]
  · obtain ⟨p, q, rfl, rfl⟩ := he
    show DHC (mkEm p q)
    have hpd := dhc_split (h p (by simp))
    have hqd := dhc_split (h q (by simp))
    rw [mkEm_eq]
    exact DHC_mkExp (DHC_emBase hpd.2 hqd.2) (DHC_mkMult (by simpa using ⟨hpd.1, hqd.1⟩))
  · rw [bpApp_other (fun s p hx => hp ⟨s, p, hx⟩) (fun p q hx => he ⟨p, q, hx⟩)]
    exact DHC_node_of_bp hf h

theorem BPC_atoms {a : Bytes} (h : BPC a) : ∀ y ∈ dhAtoms a, BPC y := by
  induction h with
  | leaf b hv => intro y hy; rw [dhAtoms_of_none hv, List.mem_singleton] at hy; subst hy; exact .leaf _ hv
  | node f args hr ha ih =>
    intro y hy
    rcases mem_dhAtoms_node hy with rfl | ⟨-, a, haa, hya⟩
    · exact .node f args hr ha
    · exact ih a haa y hya

theorem BPC_dhOfFactors {fs : List (Bytes × Int)} (h : ∀ p ∈ fs, BPC p.1) : BPC (dhOfFactors fs) :=
  dhOfFactors_ind BPC h BPC_one (fun _ hx => BPC_node_of_ne (by decide) (by decide) hx)
    (fun _ hx => BPC_node_of_ne (by decide) (by decide) (by simpa using hx))

theorem BPC_mkMult {args : List Bytes} (h : ∀ a ∈ args, BPC a) : BPC (mkMult args) := by
  unfold mkMult
  refine BPC_dhOfFactors (fun p hp => ?_)
  obtain ⟨a, ha, hpa, -⟩ := mem_collect_mult hp
  exact BPC_atoms (h a ha) _ hpa

theorem BPC_mkInv {x : Bytes} (h : BPC x) : BPC (mkInv x) := by
  unfold mkInv
  exact BPC_dhOfFactors (fun p hp => BPC_atoms h _ (mem_collect_inv hp).1)

theorem BPC_mkExp {x e : Bytes} (hx : BPC x) (he : BPC e) : BPC (mkExp x e) := by
  rcases mkExp_cases x e with h | ⟨b, e0, rfl, h | h⟩ | h
  · rw [h]; exact hx
  · rw [h]; exact (BPC_node_iff.1 hx).2 b (by simp)
  · rw [h]
    obtain ⟨-, ha⟩ := BPC_node_iff.1 hx
    exact BPC_node_of_ne (by decide) (by decide)
      (by simpa using ⟨ha b (by simp), BPC_mkMult (by simpa using ⟨ha e0 (by simp), he⟩)⟩)
  · rw [h]; exact BPC_node_of_ne (by decide) (by decide) (by simpa using ⟨hx, he⟩)

/-- `dhApp` keeps the normal form of bilinear pairing. -/
theorem BPC_dhApp {f : String} (hf : f ∈ Signature.dhSyms) {bs : List Bytes} (h : ∀ b ∈ bs, BPC b) :
    BPC (dhApp f bs) := by
  have h1 : f ≠ "pmult" := by rintro rfl; simp [Signature.dhSyms] at hf
  have h2 : f ≠ "em" := by rintro rfl; simp [Signature.dhSyms] at hf
  by_cases hm : f = "mult"
  · subst hm; exact BPC_mkMult h
  by_cases hi : ∃ x, f = "inv" ∧ bs = [x]
  · obtain ⟨x, rfl, rfl⟩ := hi; exact BPC_mkInv (h _ (by simp))
  by_cases he : ∃ x e, f = "exp" ∧ bs = [x, e]
  · obtain ⟨x, e, rfl, rfl⟩ := he; exact BPC_mkExp (h _ (by simp)) (h _ (by simp))
  · rw [dhApp_other hm (fun x hx => hi ⟨x, hx⟩) (fun x e hx => he ⟨x, e, hx⟩)]
    exact BPC_node_of_ne h1 h2 h

/-- `bpApp` builds normal forms of bilinear pairing. -/
theorem BPC_bpApp (f : String) {bs : List Bytes} (h : ∀ b ∈ bs, BPC b) : BPC (bpApp f bs) := by
  by_cases hp : ∃ s p, f = "pmult" ∧ bs = [s, p]
  · obtain ⟨s, p, rfl, rfl⟩ := hp
    show BPC (mkPMult s p)
    obtain ⟨hnp, hb1, hb2, -⟩ := bpc_split (h p (by simp))
    rw [mkPMult_eq]
    split
    · exact hb2
    · rename_i hne
      refine .node "pmult" _ ⟨fun s' p' _ ha => ?_, fun _ _ hf => by simp at hf⟩
        (by simpa using ⟨BPC_mkMult (by simpa using ⟨h s (by simp), hb1⟩), hb2⟩)
      simp only [List.cons.injEq, and_true] at ha
      obtain ⟨rfl, rfl⟩ := ha
      exact ⟨hnp, hne⟩
  by_cases he : ∃ p q, f = "em" ∧ bs = [p, q]
  · obtain ⟨p, q, rfl, rfl⟩ := he
    show BPC (mkEm p q)
    obtain ⟨hnp, hp1, hp2, -⟩ := bpc_split (h p (by simp))
    obtain ⟨hnq, hq1, hq2, -⟩ := bpc_split (h q (by simp))
    rw [mkEm_eq]
    refine BPC_mkExp ?_ (BPC_mkMult (by simpa using ⟨hp1, hq1⟩))
    split
    · rename_i hle
      refine .node "em" _ ⟨fun _ _ hf => by simp at hf, fun p' q' _ ha => ?_⟩ (by simpa using ⟨hp2, hq2⟩)
      simp only [List.cons.injEq, and_true] at ha
      obtain ⟨rfl, rfl⟩ := ha
      exact ⟨hnp, hnq, hle⟩
    · rename_i hle
      refine .node "em" _ ⟨fun _ _ hf => by simp at hf, fun p' q' _ ha => ?_⟩ (by simpa using ⟨hq2, hp2⟩)
      simp only [List.cons.injEq, and_true] at ha
      obtain ⟨rfl, rfl⟩ := ha
      have := ule_total (bpSplit p).2 (bpSplit q).2
      simp only [Bool.or_eq_true] at this
      exact ⟨hnq, hnp, this.resolve_left hle⟩
  · rw [bpApp_other (fun s p hx => hp ⟨s, p, hx⟩) (fun p q hx => he ⟨p, q, hx⟩)]
    exact .node f bs ⟨fun s p hf hb => absurd ⟨hf, hb⟩ (fun hx => hp ⟨s, p, hx⟩),
      fun p q hf hb => absurd ⟨hf, hb⟩ (fun hx => he ⟨p, q, hx⟩)⟩ h

/-- An application of a symbol of bilinear pairing that is in normal form at its root is its
    own value. -/
theorem bpApp_of_bpc {f : String} {bs : List Bytes} (h : BPC (node f bs)) (hd : DHC (node f bs)) :
    bpApp f bs = node f bs := by
  obtain ⟨hroot, -⟩ := BPC_node_iff.1 h
  obtain ⟨-, hda⟩ := DHC_node_iff.1 hd
  by_cases hp : ∃ s p, f = "pmult" ∧ bs = [s, p]
  · obtain ⟨s, p, rfl, rfl⟩ := hp
    show mkPMult s p = _
    obtain ⟨h1, h2⟩ := hroot.1 s p rfl rfl
    rw [mkPMult_eq, bpSplit_of_notPMult h1, mkMult_one_right (hda s (by simp))]
    simp only [h2, ↓reduceIte]
  by_cases he : ∃ p q, f = "em" ∧ bs = [p, q]
  · obtain ⟨p, q, rfl, rfl⟩ := he
    show mkEm p q = _
    obtain ⟨h1, h2, h3⟩ := hroot.2 p q rfl rfl
    rw [mkEm_eq, bpSplit_of_notPMult h1, bpSplit_of_notPMult h2, mkMult_one_left DHC_one, mkExp_one]
    simp only [h3, ↓reduceIte]
  · exact bpApp_other (fun s p hx => hp ⟨s, p, hx⟩) (fun p q hx => he ⟨p, q, hx⟩)

end BPValues


/-! # Part 3: point multiplications and pairings of canonical messages -/

/-- The scalar and the base point of a message, as `bpSplit` gives them for a value:
    `pmult(s, q)` has the scalar `s` and the base point `q`, and any other message `m` the
    scalar `1` and the base point `m`. -/
def Semantics.Term.bpSplitM : Semantics.Msg FN PN → Semantics.Msg FN PN × Semantics.Msg FN PN
  | .app f [s, q] => if f = "pmult" then (s, q) else (𝟙, .app f [s, q])
  | m => (𝟙, m)

theorem bpSplitM_pmult (s q : Semantics.Msg FN PN) : (Semantics.Term.app "pmult" [s, q]).bpSplitM = (s, q) := by
  simp [Semantics.Term.bpSplitM]

theorem bpSplitM_other {m : Semantics.Msg FN PN} (h : ∀ s q, m ≠ .app "pmult" [s, q]) : m.bpSplitM = (𝟙, m) := by
  unfold Semantics.Term.bpSplitM
  split
  · rename_i f s q
    split
    · rename_i hf; subst hf; exact absurd rfl (h s q)
    · rfl
  · rfl

section BPFamily

variable [Bytes.Def] [Bytes.Has AppF]
variable [Bytes.Has Literal.BytesPart.Functor] [Bytes.Has Random.BytesPart.Functor]
variable {fv : FN → Bytes} {pv : PN → Bytes}
variable {sig : Signature} {S : List ACSym} {N : List String} {R : List Equation}
variable {I : Bytes → Prop} {E : List Equation}

/-- How `app` treats the symbols of bilinear pairing, in a setting with the flat symbols `S`: it
    normalises them with `bpApp`, and they are not flat. -/
structure BPModel (sig : Signature) (S : List ACSym) : Prop where
  bp : ∀ f ∈ Signature.bpSyms, ∀ args : List Bytes, app sig f args = bpApp f args
  free : ∀ f ∈ Signature.bpSyms, sumOf S f = none

/-- The scalar and the base point of a canonical message are canonical, their values are the
    scalar and the base point of its value, and the message is their point multiplication modulo
    the equations. -/
theorem bpSplitM_spec (hd : AtomEmbedding fv pv) (hS : SumSyms S) (hDH : DHModel sig S) (hBP : BPModel sig S)
    (hl : Flat.LhsNot Signature.dhSyms R) {m : Semantics.Msg FN PN} (hm : Canonical S fv pv m)
    (im : Irreducible R m) :
    Canonical S fv pv m.bpSplitM.1 ∧ Canonical S fv pv m.bpSplitM.2 ∧
    Irreducible R m.bpSplitM.1 ∧ Irreducible R m.bpSplitM.2 ∧
    bpSplit (m.embedS S fv pv) = (m.bpSplitM.1.embedS S fv pv, m.bpSplitM.2.embedS S fv pv) ∧
    (m.SumBinary S → m.bpSplitM.1.SumBinary S ∧ m.bpSplitM.2.SumBinary S) ∧
    (∀ E : List Equation, (∀ r ∈ bpEquations, r ∈ E) → EqE E m (.app "pmult" [m.bpSplitM.1, m.bpSplitM.2])) := by
  have hpm := hBP.free "pmult" (by simp)
  have hone := hDH.free "one" (by simp)
  by_cases h : ∃ s q, m = .app "pmult" [s, q]
  · obtain ⟨s, q, rfl⟩ := h
    rw [bpSplitM_pmult]
    have hargs := hm.app_args hS rfl hpm
    refine ⟨hargs s (by simp), hargs q (by simp), im.sub (.arg (by simp) (.refl _)),
      im.sub (.arg (by simp) (.refl _)), ?_,
      fun hb => ⟨hb.sub (.arg (by simp) (.refl _)), hb.sub (.arg (by simp) (.refl _))⟩, fun E _ => .refl _⟩
    rw [embedS_app hpm]
    exact bpSplit_node _ _
  · have hne : ∀ s q, m ≠ .app "pmult" [s, q] := fun s q e => h ⟨s, q, e⟩
    rw [bpSplitM_other hne]
    refine ⟨.app "one" [] hone (by simp), hm, Flat.irreducible_sym hl (by decide) (by simp), im, ?_,
      fun hb => ⟨.app _ _ (fun s hs hn => absurd hn (sumOf_none.1 hone s hs)) (by simp), hb⟩,
      fun E hE => (EqE.bp_one hE m).symm⟩
    rw [embedS_app hone]
    refine bpSplit_of_notPMult (fun t q hv => ?_)
    obtain ⟨args, rfl, hbs, -⟩ := hm.of_embedS_node hd hS hpm (by simpa using eq_node_of_view' hv)
    match args, hbs with
    | [s', q'], _ => exact hne s' q' rfl

/-- **A point multiplication of canonical messages** has a canonical message whose value is
    `mkPMult` of their values, and the point multiplication equals it modulo the equations. -/
theorem canon_pmult_c (hd : AtomEmbedding fv pv) (hS : SumSyms S) (hDH : DHModel sig S) (hBP : BPModel sig S)
    (hl : Flat.LhsNot Signature.dhSyms R) (hlb : Flat.LhsNot Signature.bpSyms R)
    {s p : Semantics.Msg FN PN} (hs : Canonical S fv pv s) (is : Irreducible R s) (hp : Canonical S fv pv p)
    (ip : Irreducible R p) :
    ∃ m, Canonical S fv pv m ∧ Irreducible R m ∧
      m.embedS S fv pv = mkPMult (s.embedS S fv pv) (p.embedS S fv pv) ∧
      (s.SumBinary S → p.SumBinary S → m.SumBinary S ∧
        ∀ E : List Equation, (∀ r ∈ dhEquations, r ∈ E) → (∀ r ∈ bpEquations, r ∈ E) →
          EqE E (.app "pmult" [s, p]) m) := by
  obtain ⟨ht, hq, it, iq, hsplit, hbin, heqp⟩ := bpSplitM_spec hd hS hDH hBP hl hp ip
  obtain ⟨mst, hc, hi, hf, h2⟩ := canon_mult_c (fv := fv) (pv := pv) hd hS hDH hl [s, p.bpSplitM.1]
    (by simpa using ⟨⟨hs, is⟩, ht, it⟩)
  simp only [List.map_cons, List.map_nil] at hf
  have hpm := hBP.free "pmult" (by simp)
  rw [mkPMult_eq, hsplit]
  simp only []
  rw [← hf]
  by_cases h1 : mst.embedS S fv pv = node "one" []
  · have := hc.eq_one_c hd hS hDH h1
    subst this
    refine ⟨p.bpSplitM.2, hq, iq, by simp only [h1, ↓reduceIte], fun bs bp => ?_⟩
    obtain ⟨-, heq⟩ := h2 s _ rfl bs (hbin bp).1
    exact ⟨(hbin bp).2, fun E hD hB => (EqE.pmult2 (.refl s) (heqp E hB)).trans
      ((EqE.bp_pmult hB s _ _).trans ((EqE.pmult2 (heq E hD) (.refl _)).trans (EqE.bp_one hB _)))⟩
  · refine ⟨.app "pmult" [mst, p.bpSplitM.2], .app "pmult" _ hpm (by simpa using ⟨hc, hq⟩),
      Flat.irreducible_sym hlb (by simp) (by simpa using ⟨hi, iq⟩),
      by simp only [h1, ↓reduceIte]; rw [embedS_app hpm]; rfl, fun bs bp => ?_⟩
    obtain ⟨hbm, heq⟩ := h2 s _ rfl bs (hbin bp).1
    exact ⟨.app _ _ (fun s' hs' hn => absurd hn (sumOf_none.1 hpm s' hs')) (by simpa using ⟨hbm, (hbin bp).2⟩),
      fun E hD hB => (EqE.pmult2 (.refl s) (heqp E hB)).trans
        ((EqE.bp_pmult hB s _ _).trans (EqE.pmult2 (heq E hD) (.refl _)))⟩

/-- **A pairing of canonical messages** has a canonical message whose value is `mkEm` of their
    values, and the pairing equals it modulo the equations. -/
theorem canon_em_c (hd : AtomEmbedding fv pv) (hS : SumSyms S) (hDH : DHModel sig S) (hBP : BPModel sig S)
    (hl : Flat.LhsNot Signature.dhSyms R) (hlb : Flat.LhsNot Signature.bpSyms R)
    {p q : Semantics.Msg FN PN} (hp : Canonical S fv pv p) (ip : Irreducible R p) (hq : Canonical S fv pv q)
    (iq : Irreducible R q) :
    ∃ m, Canonical S fv pv m ∧ Irreducible R m ∧
      m.embedS S fv pv = mkEm (p.embedS S fv pv) (q.embedS S fv pv) ∧
      (p.SumBinary S → q.SumBinary S → m.SumBinary S ∧
        ∀ E : List Equation, (∀ r ∈ dhEquations, r ∈ E) → (∀ r ∈ bpEquations, r ∈ E) →
          EqE E (.app "em" [p, q]) m) := by
  obtain ⟨hs, hp0, is, ip0, hsp, hbp, heqp⟩ := bpSplitM_spec hd hS hDH hBP hl hp ip
  obtain ⟨ht, hq0, it, iq0, hsq, hbq, heqq⟩ := bpSplitM_spec hd hS hDH hBP hl hq iq
  obtain ⟨mE, hcE, hiE, hfE, hE2⟩ := canon_mult_c (fv := fv) (pv := pv) hd hS hDH hl
    [p.bpSplitM.1, q.bpSplitM.1] (by simpa using ⟨⟨hs, is⟩, ht, it⟩)
  simp only [List.map_cons, List.map_nil] at hfE
  have hem := hBP.free "em" (by simp)
  have hnone : ∀ s' ∈ S, s'.name ≠ "em" := sumOf_none.1 hem
  -- the pairing of the base points, in the order of their values
  obtain ⟨base, hcb, hib, hfb, hbb, heqb⟩ : ∃ base : Semantics.Msg FN PN, Canonical S fv pv base ∧
      Irreducible R base ∧
      base.embedS S fv pv =
        (if ule (p.bpSplitM.2.embedS S fv pv) (q.bpSplitM.2.embedS S fv pv) = true
          then node "em" [p.bpSplitM.2.embedS S fv pv, q.bpSplitM.2.embedS S fv pv]
          else node "em" [q.bpSplitM.2.embedS S fv pv, p.bpSplitM.2.embedS S fv pv]) ∧
      (p.bpSplitM.2.SumBinary S → q.bpSplitM.2.SumBinary S → base.SumBinary S) ∧
      (∀ E : List Equation, (∀ r ∈ bpEquations, r ∈ E) → EqE E (.app "em" [p.bpSplitM.2, q.bpSplitM.2]) base) := by
    by_cases hle : ule (p.bpSplitM.2.embedS S fv pv) (q.bpSplitM.2.embedS S fv pv) = true
    · exact ⟨.app "em" [p.bpSplitM.2, q.bpSplitM.2], .app "em" _ hem (by simpa using ⟨hp0, hq0⟩),
        Flat.irreducible_sym hlb (by simp) (by simpa using ⟨ip0, iq0⟩),
        by simp only [hle, ↓reduceIte]; rw [embedS_app hem]; rfl,
        fun b1 b2 => .app _ _ (fun s' hs' hn => absurd hn (hnone s' hs')) (by simpa using ⟨b1, b2⟩),
        fun E _ => .refl _⟩
    · exact ⟨.app "em" [q.bpSplitM.2, p.bpSplitM.2], .app "em" _ hem (by simpa using ⟨hq0, hp0⟩),
        Flat.irreducible_sym hlb (by simp) (by simpa using ⟨iq0, ip0⟩),
        by simp only [hle]; rw [embedS_app hem]; rfl,
        fun b1 b2 => .app _ _ (fun s' hs' hn => absurd hn (hnone s' hs')) (by simpa using ⟨b2, b1⟩),
        fun E hB => EqE.bp_comm hB _ _⟩
  obtain ⟨m, hc, hi, hf, h2⟩ := canon_exp_c (fv := fv) (pv := pv) hd hS hDH hl hcb hib hcE hiE
  refine ⟨m, hc, hi, ?_, fun b1 b2 => ?_⟩
  · rw [hf, mkEm_eq, hsp, hsq, hfb, hfE]
  · obtain ⟨hbE, heqE⟩ := hE2 _ _ rfl (hbp b1).1 (hbq b2).1
    obtain ⟨hbm, heqm⟩ := h2 (hbb (hbp b1).2 (hbq b2).2) hbE
    exact ⟨hbm, fun E hD hB => (EqE.em2 (heqp E hB) (heqq E hB)).trans
      ((EqE.bp_em2 hB hD _ _ _ _).trans ((EqE.exp2 (heqb E hB) (heqE E hD)).trans (heqm E hD)))⟩

/-- **The symbols of bilinear pairing are normalised on canonical arguments**, if `bpApp` keeps
    the invariant of values. -/
theorem bp_normalisesOn (hd : AtomEmbedding fv pv) (hM : NormModel sig S N) (hR : NormRules S N sig.rules)
    (hDH : DHModel sig S) (hBP : BPModel sig S) (hNd : ∀ f ∈ Signature.dhSyms, f ∈ N)
    (hNb : ∀ f ∈ Signature.bpSyms, f ∈ N)
    (hIbp : ∀ f ∈ Signature.bpSyms, ∀ bs : List Bytes, (∀ b ∈ bs, I b) → I (bpApp f bs))
    (hED : ∀ r ∈ dhEquations, r ∈ E) (hEB : ∀ r ∈ bpEquations, r ∈ E) {f : String}
    (hf : f ∈ Signature.bpSyms) : NormalisesOn sig S fv pv I E f := by
  have hS := hM.syms
  have hl : Flat.LhsNot Signature.dhSyms sig.rules := by
    intro r hr
    obtain ⟨g, ps, h, hg⟩ := hR.lhsNot r hr
    exact ⟨g, ps, h, fun hgd => hg (hNd g hgd)⟩
  have hlb : Flat.LhsNot Signature.bpSyms sig.rules := by
    intro r hr
    obtain ⟨g, ps, h, hg⟩ := hR.lhsNot r hr
    exact ⟨g, ps, h, fun hgd => hg (hNb g hgd)⟩
  intro ms hms
  have hIms : ∀ b ∈ ms.map (Semantics.Term.embedS S fv pv), I b := by
    intro b hb; obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hb; exact (hms m hm).2.2
  have hIapp := hIbp f hf _ hIms
  rw [hBP.bp f hf]
  by_cases hp : ∃ s p, f = "pmult" ∧ ms = [s, p]
  · obtain ⟨s, p, rfl, rfl⟩ := hp
    obtain ⟨m, hc, hi, hfl, h2⟩ := canon_pmult_c (fv := fv) (pv := pv) hd hS hDH hBP hl hlb
      (hms s (by simp)).1 (hms s (by simp)).2.1 (hms p (by simp)).1 (hms p (by simp)).2.1
    refine ⟨m, hc, hi, by rw [hfl]; exact hIapp, hfl, fun hb => ?_⟩
    obtain ⟨hbin, heq⟩ := h2 (hb.sub (.arg (by simp) (.refl _))) (hb.sub (.arg (by simp) (.refl _)))
    exact ⟨hbin, heq E hED hEB⟩
  by_cases he : ∃ p q, f = "em" ∧ ms = [p, q]
  · obtain ⟨p, q, rfl, rfl⟩ := he
    obtain ⟨m, hc, hi, hfl, h2⟩ := canon_em_c (fv := fv) (pv := pv) hd hS hDH hBP hl hlb
      (hms p (by simp)).1 (hms p (by simp)).2.1 (hms q (by simp)).1 (hms q (by simp)).2.1
    refine ⟨m, hc, hi, by rw [hfl]; exact hIapp, hfl, fun hb => ?_⟩
    obtain ⟨hbin, heq⟩ := h2 (hb.sub (.arg (by simp) (.refl _))) (hb.sub (.arg (by simp) (.refl _)))
    exact ⟨hbin, heq E hED hEB⟩
  · -- Any other application of a symbol of bilinear pairing is a node.
    have hp' : ∀ s p, ¬ (f = "pmult" ∧ ms.map (Semantics.Term.embedS S fv pv) = [s, p]) := by
      rintro s p ⟨rfl, hx⟩
      have := congrArg List.length hx
      simp only [List.length_map, List.length_cons, List.length_nil] at this
      match ms, this with
      | [y, z], _ => exact hp ⟨y, z, rfl, rfl⟩
    have he' : ∀ p q, ¬ (f = "em" ∧ ms.map (Semantics.Term.embedS S fv pv) = [p, q]) := by
      rintro p q ⟨rfl, hx⟩
      have := congrArg List.length hx
      simp only [List.length_map, List.length_cons, List.length_nil] at this
      match ms, this with
      | [y, z], _ => exact he ⟨y, z, rfl, rfl⟩
    have hfree := hBP.free f hf
    rw [bpApp_other hp' he'] at hIapp ⊢
    refine ⟨.app f ms, .app f ms hfree (fun a ha => (hms a ha).1),
      Flat.irreducible_sym hlb hf (fun a ha => (hms a ha).2.1), ?_, embedS_app hfree ms,
      fun hb => ⟨hb, .refl _⟩⟩
    rw [embedS_app hfree]
    exact hIapp

/-- **Each instance of an equation of bilinear pairing has equal values on both sides**, if
    every value is in normal form at every node. -/
theorem val_bpEquations_norm (hDH : DHModel sig S) (hBP : BPModel sig S)
    (hdhc : ∀ t : Semantics.Msg FN PN, DHC (t.val sig fv pv)) (hbpc : ∀ t : Semantics.Msg FN PN, BPC (t.val sig fv pv))
    {r : Equation} (hr : r ∈ bpEquations) (θ : Nat → Semantics.Msg FN PN) :
    (r.lhs.inst θ).val sig fv pv = (r.rhs.inst θ).val sig fv pv := by
  have hpm : ∀ s p : Semantics.Msg FN PN, (Semantics.Term.app "pmult" [s, p]).val sig fv pv =
      mkPMult (s.val sig fv pv) (p.val sig fv pv) := by
    intro s p; simp only [Semantics.Term.val]; rw [hBP.bp _ (by simp)]; rfl
  have hem : ∀ p q : Semantics.Msg FN PN, (Semantics.Term.app "em" [p, q]).val sig fv pv =
      mkEm (p.val sig fv pv) (q.val sig fv pv) := by
    intro p q; simp only [Semantics.Term.val]; rw [hBP.bp _ (by simp)]; rfl
  have hmult : ∀ a b : Semantics.Msg FN PN, (a ⋆ b).val sig fv pv = mkMult [a.val sig fv pv, b.val sig fv pv] := by
    intro a b; simp only [Semantics.Term.val]; rw [hDH.dh _ (by decide)]; rfl
  have hexp : ∀ a e : Semantics.Msg FN PN, (a ^^ e).val sig fv pv = mkExp (a.val sig fv pv) (e.val sig fv pv) := by
    intro a e; simp only [Semantics.Term.val]; rw [hDH.dh _ (by decide)]; rfl
  have hone : (𝟙 : Semantics.Msg FN PN).val sig fv pv = node "one" [] := by
    simp only [Semantics.Term.val]; rw [hDH.dh _ (by decide)]; rfl
  simp only [bpEquations, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl <;>
    simp only [EquationTerm.inst_var, EquationTerm.inst_app, List.map_cons, List.map_nil, hpm, hem, hmult, hexp, hone]
  · exact mkEm_comm _ _
  · exact mkPMult_one (hbpc _) (hdhc _)
  · exact mkPMult_mkPMult (hbpc _) _ _
  · exact mkEm_mkPMult (hbpc _) (hdhc _) (hdhc _) (hdhc _)

end BPFamily

/-! # Part 4: the normaliser decides the equations, with bilinear pairing -/

/-- No equation of the theory mentions a symbol of Diffie-Hellman or of bilinear pairing: `exp`,
    `mult`, `inv`, `one`, `DH_neutral`, `pmult` or `em` (decidable, e.g. by `decide`). -/
def Semantics.Signature.bpFree (sig : Signature) : Bool :=
  sig.rules.all fun r => r.lhs.avoids (Signature.dhSyms ++ Signature.bpSyms) &&
    r.rhs.avoids (Signature.dhSyms ++ Signature.bpSyms)

/-- The signatures of the theorem: the built-ins `diffie-hellman` and `bilinear-pairing`,
    without `multiset`, `xor` and user-defined AC symbols, with subterm-convergent equations
    that mention no symbol of the two built-ins. -/
structure BPSig (sig : Signature) : Prop where
  dh : sig.dh = true
  bp : sig.bp = true
  ms : sig.multiset = false
  xor : sig.xor = false
  ac : sig.ac = []
  nat : sig.nat = false
  sc : ∀ r ∈ sig.rules, r.subtermConvergent sig.rules = true
  free : ∀ r ∈ sig.rules, r.lhs.avoids (Signature.dhSyms ++ Signature.bpSyms) = true ∧
    r.rhs.avoids (Signature.dhSyms ++ Signature.bpSyms) = true

theorem Semantics.Signature.bpSig {sig : Signature} (hdh : sig.dh = true) (hbp : sig.bp = true)
    (hms : sig.multiset = false) (hxor : sig.xor = false) (hac : sig.ac = [])
    (hnat : sig.nat = false)
    (hsc : sig.subtermConvergent = true) (hfree : sig.bpFree = true) : BPSig sig where
  dh := hdh
  bp := hbp
  ms := hms
  xor := hxor
  ac := hac
  nat := hnat
  sc := by simpa [Signature.subtermConvergent] using hsc
  free := fun r hr => by simpa [Signature.bpFree] using List.all_eq_true.1 hfree r hr

/-- With the two built-ins alone, the equations of the signature are those that the theory
    states, those of Diffie-Hellman and those of bilinear pairing. -/
theorem BPSig.equations {sig : Signature} (hs : BPSig sig) (r : Equation) :
    r ∈ sig.equations ↔ r ∈ sig.stated ++ (dhEquations ++ bpEquations) := by
  simp [Signature.equations, hs.dh, hs.bp, hs.ms,
    hs.xor, hs.ac, hs.nat, ← dhEqs_eq, ← bpEqs_eq] <;> grind

/-- They generate the same equational theory as the rules of the signature with the equations
    of the two built-ins, if the derived rules follow (`Signature.derivedFollow`,
    `Equations/DerivedRules.lean`). -/
theorem BPSig.eqE_equations {sig : Signature} (hs : BPSig sig) (hder : sig.derivedFollow = true)
    {a b : Semantics.Msg FN PN} :
    EqE sig.equations a b ↔ EqE (sig.rules ++ (dhEquations ++ bpEquations)) a b :=
  Signature.eqE_equations hder hs.equations

theorem sumSyms_multSym : SumSyms [multSym] where
  name_inj := by
    intro s hs s' hs' _
    simp only [List.mem_singleton] at hs hs'
    rw [hs, hs']
  unit_ne := by
    intro s hs s' hs'
    simp only [List.mem_singleton] at hs
    subst hs
    simp [multSym]
  bot_ne := by
    intro s hs
    simp only [List.mem_singleton] at hs
    subst hs
    simp [multSym]

/-- With the product as the only flat symbol, the messages whose sums and products have two
    arguments are those whose products have two arguments. -/
theorem sumBinary_multSym {t : Semantics.Msg FN PN} : t.SumBinary [multSym] ↔ t.DHBinary := by
  refine ⟨fun h => h.dhBinary (by simp), fun h => ?_⟩
  induction h with
  | fresh n => exact .fresh n
  | pub p => exact .pub p
  | app f args hlen _ ih =>
    refine .app f args (fun s hs hn => ?_) ih
    simp only [List.mem_singleton] at hs
    subst hs
    exact hlen hn.symm

section BPTheorem

variable [Bytes.Def] [Bytes.Has AppF]
variable [Bytes.Has Literal.BytesPart.Functor] [Bytes.Has Random.BytesPart.Functor]
variable {fv : FN → Bytes} {pv : PN → Bytes} {sig : Signature} {N : List String}

/-- The invariant of values with the two built-ins: every node is in the normal form of
    Diffie-Hellman and of bilinear pairing at its root. -/
def NFBP (b : Bytes) : Prop := DHC b ∧ BPC b

theorem valueInv_nfbp (hN : ∀ f ∈ Signature.dhSyms ++ Signature.bpSyms, f ∈ N) : ValueInv N NFBP where
  atom b h := ⟨.leaf b h, .leaf b h⟩
  app f bs hf h := by
    have hne : ∀ g ∈ Signature.dhSyms ++ Signature.bpSyms, f ≠ g := fun g hg e => hf (e ▸ hN g hg)
    refine ⟨.node f bs ⟨fun hf' => ?_, fun _ _ _ hf' => absurd hf' (hne "exp" (by decide))⟩ (fun b hb => (h b hb).1),
      BPC_node_of_ne (hne "pmult" (by decide)) (hne "em" (by decide)) (fun b hb => (h b hb).2)⟩
    rcases hf' with hf' | hf' | hf'
    · exact absurd hf' (hne "mult" (by decide))
    · exact absurd hf' (hne "inv" (by decide))
    · exact absurd hf' (hne "one" (by decide))
  args f bs h b hb := ⟨(DHC_node_iff.1 h.1).2 b hb, (BPC_node_iff.1 h.2).2 b hb⟩

theorem nfbp_dhApp {f : String} (hf : f ∈ Signature.dhSyms) {bs : List Bytes} (h : ∀ b ∈ bs, NFBP b) :
    NFBP (dhApp f bs) :=
  ⟨DHC_dhApp (fun b hb => (h b hb).1), BPC_dhApp hf (fun b hb => (h b hb).2)⟩

theorem nfbp_bpApp {f : String} (hf : f ∈ Signature.bpSyms) {bs : List Bytes} (h : ∀ b ∈ bs, NFBP b) :
    NFBP (bpApp f bs) :=
  ⟨DHC_bpApp hf (fun b hb => (h b hb).1), BPC_bpApp f (fun b hb => (h b hb).2)⟩

theorem BPSig.normModel (hs : BPSig sig) : NormModel sig [multSym] (Signature.dhSyms ++ Signature.bpSyms) where
  syms := sumSyms_multSym
  names := by
    intro s h
    simp only [List.mem_singleton] at h
    subst h
    decide
  units := by
    intro s h e he
    simp only [List.mem_singleton] at h
    subst h
    simp [multSym] at he
  bot := by decide
  other := by
    intro f hf args
    have e1 : (sig.multiset && decide (f = "union")) = false := by simp [hs.ms]
    have e2 : (sig.dh && Signature.dhSyms.contains f) = false := by
      simpa using fun _ h => hf (List.mem_append_left _ h)
    have hnb : f ∉ Signature.bpSyms := fun h => hf (List.mem_append_right _ h)
    have e3 : (sig.dh && sig.bp && Signature.bpSyms.contains f) = false := by
      rw [List.contains_eq_mem, decide_eq_false hnb, Bool.and_false]
    have e4 : (sig.xor && decide (f = "xor")) = false := by simp [hs.xor]
    unfold app
    simp only [e1, e2, e3, e4, Bool.false_eq_true, ↓reduceIte, Signature.acSym?, hs.ac, List.find?_nil]
    cases sig.rules.findSome? (fun r => r.rewrite? f args) <;> rfl

theorem BPSig.normRules (hs : BPSig sig) :
    NormRules [multSym] (Signature.dhSyms ++ Signature.bpSyms) sig.rules where
  stable := rootStable_of_subtermConvergent hs.sc
  free := hs.free
  unit := by
    intro r hr g ps hl s h
    simp only [List.mem_singleton] at h
    subst h
    simp [multSym]

theorem BPSig.dhModel (hs : BPSig sig) : DHModel sig [multSym] where
  mult := by simp
  dh := by
    intro f hf args
    have e1 : (sig.multiset && decide (f = "union")) = false := by simp [hs.ms]
    have e2 : (sig.dh && Signature.dhSyms.contains f) = true := by simp [hs.dh, hf]
    unfold app
    simp only [e1, e2, Bool.false_eq_true, ↓reduceIte]
  free := by
    intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl <;> simp [sumOf, multSym]

theorem BPSig.bpModel (hs : BPSig sig) : BPModel sig [multSym] where
  bp := by
    intro f hf args
    have hnd : f ∉ Signature.dhSyms := by
      simp only [Signature.bpSyms, List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl <;> decide
    have e1 : (sig.multiset && decide (f = "union")) = false := by simp [hs.ms]
    have e2 : (sig.dh && Signature.dhSyms.contains f) = false := by simp [hnd]
    have e3 : (sig.dh && sig.bp && Signature.bpSyms.contains f) = true := by
      simpa [hs.dh, hs.bp] using hf
    unfold app
    simp only [e1, e2, e3, Bool.false_eq_true, ↓reduceIte]
  free := by
    intro f hf
    simp only [Signature.bpSyms, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl <;> simp [sumOf, multSym]

/-- **Every message has a canonical normal form with the same value**, with bilinear pairing. -/
theorem hasCanonical_bp (hd : AtomEmbedding fv pv) (hs : BPSig sig) :
    HasCanonical sig [multSym] fv pv NFBP (sig.rules ++ (dhEquations ++ bpEquations)) := by
  have hE : ∀ F : List Equation, (∀ r ∈ F, r ∈ sig.rules ++ (dhEquations ++ bpEquations)) →
      ∀ r ∈ F, r ∈ sig.rules ++ (dhEquations ++ bpEquations) := fun F h r hr => h r hr
  have hED := hE dhEquations (fun r hr => List.mem_append_right _ (List.mem_append_left _ hr))
  have hEB := hE bpEquations (fun r hr => List.mem_append_right _ (List.mem_append_right _ hr))
  refine exists_canonical_norm hd hs.normModel hs.normRules (valueInv_nfbp (fun _ h => h))
    (hE sig.rules (fun r hr => List.mem_append_left _ hr)) ?_
  intro f hf
  rcases List.mem_append.1 hf with hf | hf
  · exact dh_normalisesOn hd hs.normModel hs.normRules hs.dhModel (fun _ h => List.mem_append_left _ h)
      (fun f hf bs h => nfbp_dhApp hf h) hED hf
  · exact bp_normalisesOn hd hs.normModel hs.normRules hs.dhModel hs.bpModel
      (fun _ h => List.mem_append_left _ h) (fun _ h => List.mem_append_right _ h)
      (fun f hf bs h => nfbp_bpApp hf h) hED hEB hf

/-- **A canonical normal form is its own value**, with bilinear pairing. -/
theorem selfValued_bp (hd : AtomEmbedding fv pv) (hs : BPSig sig) : SelfValued sig [multSym] fv pv NFBP := by
  refine selfValued_norm hd hs.normModel hs.normRules (valueInv_nfbp (fun _ h => h)) ?_ ?_
  · intro f hf hsum bs hi
    rcases List.mem_append.1 hf with hf | hf
    · rw [hs.dhModel.dh f hf]
      exact dhApp_of_dhc (fun e => by subst e; simp [sumOf, multSym] at hsum) hi.1
    · rw [hs.bpModel.bp f hf]
      exact bpApp_of_bpc hi.2 hi.1
  · intro s hsS L hl hne he hv ho hi
    simp only [List.mem_singleton] at hsS
    subst hsS
    exact val_chain_mult hd sumSyms_multSym hs.dhModel hl he hv hi.1

/-- The values respect the equations, for a signature as `BPSig` says. -/
theorem val_respects_bpSig (hd : AtomEmbedding fv pv) (hs : BPSig sig)
    (hder : sig.derivedFollow = true) (hc : Confluent FN PN sig.rules)
    {t u : Semantics.Msg FN PN} (h : EqE sig.equations t u) : t.val sig fv pv = u.val sig fv pv := by
  have hex := hasCanonical_bp (fv := fv) (pv := pv) hd hs
  have hnf : ∀ t : Semantics.Msg FN PN, NFBP (t.val sig fv pv) := fun t => by
    obtain ⟨m, -, -, hi, hv, -⟩ := hex t
    rw [hv]; exact hi
  rw [hs.eqE_equations hder] at h
  refine val_respects_norm hd hs.normModel hs.normRules hex hc ?_ h
  intro r hr θ
  rcases List.mem_append.1 hr with hr | hr
  · exact val_dhEquations_norm hs.dhModel (fun t => (hnf t).1) hr θ
  · exact val_bpEquations_norm hs.dhModel hs.bpModel (fun t => (hnf t).1) (fun t => (hnf t).2) hr θ

/-- The values decide the equations, for a signature as `BPSig` says. -/
theorem eqE_of_val_eq_bpSig (hd : AtomEmbedding fv pv) (hs : BPSig sig)
    (hder : sig.derivedFollow = true) {t u : Semantics.Msg FN PN}
    (ht : t.DHBinary) (hu : u.DHBinary) (h : t.val sig fv pv = u.val sig fv pv) : EqE sig.equations t u :=
  (hs.eqE_equations hder).2 (eqE_of_val_eq_norm hd sumSyms_multSym (hasCanonical_bp hd hs)
    (sumBinary_multSym.2 ht) (sumBinary_multSym.2 hu) h)

/-- **Canonical normal forms.** Every message `t` has a canonical message `m` that is
    irreducible for the theory's equations, whose `embedS` is the value of `t` and of `m`, and
    which equals `t` modulo the equations if the products of `t` have two arguments. On
    canonical messages `embedS` is injective (`Canonical.embedS_inj`). -/
theorem exists_canon_val_bp (hd : AtomEmbedding fv pv) (hs : BPSig sig)
    (hder : sig.derivedFollow = true) (t : Semantics.Msg FN PN) :
    ∃ m, Canonical [multSym] fv pv m ∧ Irreducible sig.rules m ∧
      t.val sig fv pv = m.embedS [multSym] fv pv ∧ m.val sig fv pv = m.embedS [multSym] fv pv ∧
      (t.DHBinary → m.DHBinary ∧ EqE sig.equations t m) := by
  obtain ⟨m, hc, hi, hI, hv, hb⟩ := hasCanonical_bp (fv := fv) (pv := pv) hd hs t
  exact ⟨m, hc, hi, hv, selfValued_bp hd hs m hc hi hI,
    fun ht => ⟨sumBinary_multSym.1 (hb (sumBinary_multSym.2 ht)).1,
      (hs.eqE_equations hder).2 (hb (sumBinary_multSym.2 ht)).2⟩⟩

/-- **Taking a value apart.** If a node is the value of a message, its arguments are values
    of messages, whose products have two arguments if those of the message have. -/
theorem val_node_args_bp (hd : AtomEmbedding fv pv) (hs : BPSig sig) {f : String} {bs : List Bytes}
    {t : Semantics.Msg FN PN} (h : t.val sig fv pv = node f bs) :
    ∃ ms : List (Semantics.Msg FN PN), bs = ms.map (Semantics.Term.val sig fv pv) ∧
      (t.DHBinary → ∀ m ∈ ms, m.DHBinary) := by
  have hex := hasCanonical_bp (fv := fv) (pv := pv) hd hs
  have hself := selfValued_bp (fv := fv) (pv := pv) hd hs
  have hI : ValueInv (Signature.dhSyms ++ Signature.bpSyms) NFBP := valueInv_nfbp (fun _ h => h)
  by_cases hf : f = "mult"
  · subst hf
    obtain ⟨ms, h1, -, h3⟩ := val_sum_inv_norm hd sumSyms_multSym hI hex hself (s := multSym) (by simp) h
    exact ⟨ms, h1, fun ht m hm => sumBinary_multSym.1 ((h3 (sumBinary_multSym.2 ht)).1 m hm)⟩
  · have hsum : sumOf [multSym] f = none := sumOf_none.2 (fun s hs' e => by
      simp only [List.mem_singleton] at hs'
      subst hs'
      exact hf e.symm)
    obtain ⟨ms, h1, -, h3⟩ := val_node_inv_norm hd sumSyms_multSym hI hex hself hsum h
    exact ⟨ms, h1, fun ht m hm => sumBinary_multSym.1 ((h3 (sumBinary_multSym.2 ht)).1 m hm)⟩

/-- **The values respect the equations**, for all messages: messages that are equal modulo the
    theory's equations and the equations of the built-ins `diffie-hellman` and
    `bilinear-pairing` have the same value. -/
theorem val_respects_bp (hd : AtomEmbedding fv pv) (hdh : sig.dh = true) (hbp : sig.bp = true)
    (hms : sig.multiset = false) (hxor : sig.xor = false) (hac : sig.ac = [])
    (hnat : sig.nat = false)
    (hder : sig.derivedFollow = true)
    (hsc : sig.subtermConvergent = true) (hfree : sig.bpFree = true) (hc : Confluent FN PN sig.rules)
    {t u : Semantics.Msg FN PN} (h : EqE sig.equations t u) : t.val sig fv pv = u.val sig fv pv :=
  val_respects_bpSig hd (Signature.bpSig hdh hbp hms hxor hac hnat hsc hfree) hder hc h

/-- **The values decide the equations**, for messages whose products have two arguments:
    messages with the same value are equal modulo the equations. (This direction does not need
    confluence.) -/
theorem eqE_of_val_eq_bp (hd : AtomEmbedding fv pv) (hdh : sig.dh = true) (hbp : sig.bp = true)
    (hms : sig.multiset = false) (hxor : sig.xor = false) (hac : sig.ac = [])
    (hnat : sig.nat = false)
    (hder : sig.derivedFollow = true)
    (hsc : sig.subtermConvergent = true) (hfree : sig.bpFree = true) {t u : Semantics.Msg FN PN}
    (ht : t.DHBinary) (hu : u.DHBinary) (h : t.val sig fv pv = u.val sig fv pv) :
    EqE sig.equations t u :=
  eqE_of_val_eq_bpSig hd (Signature.bpSig hdh hbp hms hxor hac hnat hsc hfree) hder ht hu h

/-- **The normaliser decides the equational theory of bilinear pairing.** For subterm-convergent,
    confluent equations that do not mention the symbols of Diffie-Hellman and of bilinear
    pairing, two messages whose products have two arguments have the same value iff they are
    equal modulo the theory's equations and the equations of the built-ins `diffie-hellman` and
    `bilinear-pairing`. -/
theorem val_eq_iff_eqE_bp (hd : AtomEmbedding fv pv) (hdh : sig.dh = true) (hbp : sig.bp = true)
    (hms : sig.multiset = false) (hxor : sig.xor = false) (hac : sig.ac = [])
    (hnat : sig.nat = false)
    (hder : sig.derivedFollow = true)
    (hsc : sig.subtermConvergent = true) (hfree : sig.bpFree = true) (hc : Confluent FN PN sig.rules)
    {t u : Semantics.Msg FN PN} (ht : t.DHBinary) (hu : u.DHBinary) :
    t.val sig fv pv = u.val sig fv pv ↔ EqE sig.equations t u :=
  ⟨eqE_of_val_eq_bp hd hdh hbp hms hxor hac hnat hder hsc hfree ht hu,
    val_respects_bp hd hdh hbp hms hxor hac hnat hder hsc hfree hc⟩

end BPTheorem

/-! ## Ground terms with numbers and strings (`GTerm`) -/

section GTermValues

variable [Bytes.Def] [Bytes.Has AppF]
variable [Bytes.Has Literal.BytesPart.Functor] [Bytes.Has Random.BytesPart.Functor]

/-- **The normaliser decides the equational theory of bilinear pairing** (for `GTerm`, the terms
    of the replay and of `normtest`). -/
theorem eval_eq_iff_eqE_bp (hd : AtomsDisjoint) {sig : Signature} (hdh : sig.dh = true)
    (hbp : sig.bp = true) (hms : sig.multiset = false) (hxor : sig.xor = false) (hac : sig.ac = [])
    (hnat : sig.nat = false) (hder : sig.derivedFollow = true)
    (hsc : sig.subtermConvergent = true) (hfree : sig.bpFree = true)
    (hc : Confluent Nat String sig.rules) {t u : GTerm} (ht : t.DHBinary) (hu : u.DHBinary) :
    t.eval sig = u.eval sig ↔ EqE sig.equations t u := by
  rw [GTerm.eval_eq_val, GTerm.eval_eq_val]
  exact val_eq_iff_eqE_bp hd.embedding hdh hbp hms hxor hac hnat hder hsc hfree hc ht hu

end GTermValues

/-! ## Example: the hypotheses on the signature are decided per theory

  For a theory with the built-ins `bilinear-pairing`, `symmetric-encryption` and `hashing`, the
  hypotheses on the signature that are new with bilinear pairing hold by `decide`. A message
  built from the signature has products with two arguments (`Semantics.Msg.Built.dhBinary`,
  `NormaliseDH.lean`). -/

section Example

/-- The signature of `builtins: bilinear-pairing, symmetric-encryption, hashing`. -/
private def exampleSigBP : Signature :=
  Signature.bilinearPairing.merge (Signature.pairing.merge (Signature.symmetricEncryption.merge Signature.hashing))

example : exampleSigBP.dh = true ∧ exampleSigBP.bp = true ∧ exampleSigBP.multiset = false ∧
    exampleSigBP.xor = false ∧ exampleSigBP.ac = [] ∧ exampleSigBP.bpFree = true ∧
    exampleSigBP.multBinary = true := by
  decide

/-- The key of a three-party key exchange with a pairing: the book's equations derive
    `em(pmult(a, P), pmult(b, P))^c = em(pmult(b, P), pmult(c, P))^a`. -/
example {E : List Equation} (hD : ∀ r ∈ dhEquations, r ∈ E) (hB : ∀ r ∈ bpEquations, r ∈ E)
    (a b c P : Semantics.Msg FN PN) :
    EqE E (Semantics.Term.app "em" [.app "pmult" [a, P], .app "pmult" [b, P]] ^^ c)
      (Semantics.Term.app "em" [.app "pmult" [b, P], .app "pmult" [c, P]] ^^ a) := by
  have h1 := (EqE.exp2 (EqE.bp_em2 hB hD a b P P) (.refl c)).trans (EqE.dh_exp hD _ (a ⋆ b) c)
  have h2 := (EqE.exp2 (EqE.bp_em2 hB hD b c P P) (.refl a)).trans (EqE.dh_exp hD _ (b ⋆ c) a)
  refine h1.trans ((EqE.exp2 (.refl _) ?_).trans h2.symm)
  exact (EqE.dh_assoc hD a b c).symm.trans (EqE.dh_comm hD a (b ⋆ c))

end Example

end Tamarin
