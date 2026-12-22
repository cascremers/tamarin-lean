/-
  The accessible factors (`afactors`, `Cert/DH/Factor.lean`) of messages and of their canonical
  representatives modulo AC.

  * `factors_app`, `afactors_app`: the equations of `factors` and `afactors` at an application.
  * `factors_cn`, `afactors_cn`: the factors and the accessible factors of the canonical
    representative `cn S m` are the canonical representatives of those of `m`, if `exp` and
    `inv` are neither AC nor commutative and the product is not commutative only (the
    representative reorders the arguments of AC and commutative symbols and regroups those of
    AC symbols; a product's factors do not depend on its grouping).
  * `FactorRestricted.instC`: in the instance of a factor-restricted rule with canonical
    representatives (the nodes of a dependency graph modulo AC), every accessible factor of a
    conclusion is one of a premise.
-/
import TamarinCertCore.DH.Factor
import TamarinCertCore.AC.Canon
import TamarinCertCore.DGraph

set_option autoImplicit false

namespace Tamarin.Cert.DH

open Tamarin.Semantics Tamarin.Cert

/-! ## The equations of `factors` and `afactors` -/

section Eqns

variable {F P W : Type}

theorem factors_app (f : FunctionSymbolName) (args : List (Term F P W)) :
    factors (.app f args) = if f = "mult" ∨ f = "inv" then args.flatMap factors else [.app f args] := by
  rw [factors.eq_def]
  dsimp only
  split
  · conv => rhs; rw [← List.attach_map_subtype_val args, List.flatMap_map]
  · rfl

theorem factors_mult (args : List (Term F P W)) : factors (.app "mult" args) = args.flatMap factors := by
  rw [factors_app]; simp

theorem factors_inv (args : List (Term F P W)) : factors (.app "inv" args) = args.flatMap factors := by
  rw [factors_app]; simp

theorem factors_other {f : FunctionSymbolName} (h1 : f ≠ "mult") (h2 : f ≠ "inv")
    (args : List (Term F P W)) : factors (.app f args) = [.app f args] := by
  rw [factors_app]; simp [h1, h2]

theorem factors_fresh (n : F) : factors (.fresh n : Term F P W) = [.fresh n] := by
  rw [factors.eq_def]

theorem factors_pub (p : P) : factors (.pub p : Term F P W) = [.pub p] := by
  rw [factors.eq_def]

variable {bp : Bool}

theorem afactors_app (f : FunctionSymbolName) (args : List (Term F P W)) :
    afactors bp (.app f args) =
      (if f = "mult" then args.flatMap factors else []) ++ (accArgs bp f args).flatMap (afactors bp) := by
  unfold afactors
  rw [accSubs_app, List.flatMap_cons, List.flatMap_assoc]
  congr 1
  by_cases h : f = "mult"
  · subst h; simp [isMult, factors_mult]
  · simp [isMult, h]

theorem afactors_fresh (n : F) : afactors bp (.fresh n : Term F P W) = [] := by
  simp [afactors, accSubs_fresh, isMult]

theorem afactors_pub (p : P) : afactors bp (.pub p : Term F P W) = [] := by
  simp [afactors, accSubs_pub, isMult]

/-- The accessible factors met at an argument of an application of `g`: its factors if `g` is
    the product, and its own accessible factors. -/
def gf (bp : Bool) (g : FunctionSymbolName) (a : Term F P W) : List (Term F P W) :=
  (if g = "mult" then factors a else []) ++ afactors bp a

/-- The accessible factors of an application, argument by argument. -/
theorem mem_afactors_app {g : FunctionSymbolName} {args : List (Term F P W)} {z : Term F P W} :
    z ∈ afactors bp (.app g args) ↔ ∃ x ∈ accArgs bp g args, z ∈ gf bp g x := by
  rw [afactors_app]
  by_cases hm : g = "mult"
  · subst hm
    rw [accArgs_of_ne (by cases bp <;> decide)]
    simp only [gf, List.mem_append, List.mem_flatMap, ite_true]
    constructor
    · rintro (⟨x, hx, h⟩ | ⟨x, hx, h⟩)
      · exact ⟨x, hx, .inl h⟩
      · exact ⟨x, hx, .inr h⟩
    · rintro ⟨x, hx, h | h⟩
      · exact .inl ⟨x, hx, h⟩
      · exact .inr ⟨x, hx, h⟩
  · simp [gf, hm]

/-- The accessible factors met at a binary application of `g` itself. -/
theorem mem_gf_bin {g : FunctionSymbolName} (hg : g ∉ (hiddenScalars bp)) {a b z : Term F P W} :
    z ∈ gf bp g (.app g [a, b]) ↔ z ∈ gf bp g a ∨ z ∈ gf bp g b := by
  have ha : z ∈ afactors bp (.app g [a, b]) ↔ z ∈ gf bp g a ∨ z ∈ gf bp g b := by
    rw [mem_afactors_app, accArgs_of_ne hg]; simp
  unfold gf at ha ⊢
  by_cases hm : g = "mult"
  · subst hm
    simp only [ite_true, List.mem_append, factors_mult, List.flatMap_cons, List.flatMap_nil,
      List.append_nil] at ha ⊢
    rw [ha]
    constructor
    · rintro ((h | h) | h)
      · exact .inl (.inl h)
      · exact .inr (.inl h)
      · exact h
    · rintro h; exact .inr h
  · simp only [hm, ↓reduceIte, List.nil_append] at ha ⊢
    exact ha

end Eqns

/-! ## Products modulo AC -/

section AC

variable {FN PN : Type} {bp : Bool}

/-- The factors of a product folded from a list are those of the list's elements. -/
theorem factors_foldAC_mult : ∀ {l : List (Msg FN PN)}, l ≠ [] →
    factors (foldAC "mult" l) = l.flatMap factors
  | [], h => absurd rfl h
  | [x], _ => by simp [foldAC]
  | x :: y :: r, _ => by
    rw [foldAC_two, factors_mult]
    have := factors_foldAC_mult (l := y :: r) (by simp)
    simp [this]

/-- The factors of a message are those of its flattening as a product. -/
theorem factors_unfoldAC_mult : ∀ m : Msg FN PN,
    factors m = (unfoldAC "mult" m).flatMap factors := by
  intro m
  induction m using msg_ind with
  | hpub p => simp [unfoldAC]
  | hfresh n => simp [unfoldAC]
  | happ g args ih =>
    by_cases hc : g = "mult" ∧ args.length = 2
    · obtain ⟨rfl, hl⟩ := hc
      match args, hl, ih with
      | [a, b], _, ih =>
        rw [unfoldAC_bin, List.flatMap_append, ← ih a (by simp), ← ih b (by simp), factors_mult]
        simp
    · have hu : unfoldAC "mult" (.app g args : Msg FN PN) = [.app g args] := by simp [unfoldAC, hc]
      rw [hu]; simp

theorem mem_gf_foldAC {g : FunctionSymbolName} (hg : g ∉ (hiddenScalars bp)) {z : Msg FN PN} :
    ∀ {l : List (Msg FN PN)}, l ≠ [] → (z ∈ gf bp g (foldAC g l) ↔ ∃ x ∈ l, z ∈ gf bp g x)
  | [], h => absurd rfl h
  | [x], _ => by simp [foldAC]
  | x :: y :: r, _ => by
    rw [foldAC_two, mem_gf_bin hg, mem_gf_foldAC hg (l := y :: r) (by simp)]
    simp

/-- The accessible factors of a fold of at least two messages under a symbol other than `exp`. -/
theorem mem_afactors_foldAC {g : FunctionSymbolName} (hg : g ∉ (hiddenScalars bp)) {z : Msg FN PN} :
    ∀ {l : List (Msg FN PN)}, 2 ≤ l.length → (z ∈ afactors bp (foldAC g l) ↔ ∃ x ∈ l, z ∈ gf bp g x)
  | [], h | [_], h => by simp at h
  | x :: y :: r, _ => by
    rw [foldAC_two, mem_afactors_app, accArgs_of_ne hg]
    have ih := mem_gf_foldAC hg (z := z) (l := y :: r) (by simp)
    simp only [List.mem_cons, List.mem_nil_iff, or_false, exists_eq_or_imp, exists_eq_left] at ih ⊢
    rw [ih]

/-- The accessible factors met at a message, by its flattening under `g`. -/
theorem mem_gf_unfoldAC {g : FunctionSymbolName} (hg : g ∉ (hiddenScalars bp)) (z : Msg FN PN) :
    ∀ m : Msg FN PN, (∃ x ∈ unfoldAC g m, z ∈ gf bp g x) ↔ z ∈ gf bp g m := by
  intro m
  induction m using msg_ind with
  | hpub p => simp [unfoldAC]
  | hfresh n => simp [unfoldAC]
  | happ g' args ih =>
    by_cases hc : g' = g ∧ args.length = 2
    · obtain ⟨rfl, hl⟩ := hc
      match args, hl, ih with
      | [a, b], _, ih =>
        rw [unfoldAC_bin, mem_gf_bin hg, ← ih a (by simp), ← ih b (by simp)]
        simp only [List.mem_append]
        constructor
        · rintro ⟨x, hx | hx, h⟩
          · exact .inl ⟨x, hx, h⟩
          · exact .inr ⟨x, hx, h⟩
        · rintro (⟨x, hx, h⟩ | ⟨x, hx, h⟩)
          · exact ⟨x, .inl hx, h⟩
          · exact ⟨x, .inr hx, h⟩
    · have hu : unfoldAC g (.app g' args : Msg FN PN) = [.app g' args] := by simp [unfoldAC, hc]
      rw [hu]; simp

theorem two_le_pickPerm_unfold (f : FunctionSymbolName) (a b : Msg FN PN) :
    2 ≤ (pickPerm (unfoldAC f a ++ unfoldAC f b)).length := by
  rw [(pickPerm_perm _).length_eq, List.length_append]
  have ha := List.length_pos_iff.2 (unfoldAC_ne_nil f a)
  have hb := List.length_pos_iff.2 (unfoldAC_ne_nil f b)
  omega

theorem exists_mem_congr {α : Type} {l : List α} {p q : α → Prop} (h : ∀ x ∈ l, (p x ↔ q x)) :
    (∃ x ∈ l, p x) ↔ ∃ x ∈ l, q x :=
  ⟨fun ⟨x, hx, h'⟩ => ⟨x, hx, (h x hx).1 h'⟩, fun ⟨x, hx, h'⟩ => ⟨x, hx, (h x hx).2 h'⟩⟩

theorem exists_mem_two {α : Type} {a b : α} {p : α → Prop} :
    (∃ x ∈ [a, b], p x) ↔ p a ∨ p b := by simp

theorem exists_mem_append {α : Type} {l l' : List α} {p : α → Prop} :
    (∃ x ∈ l ++ l', p x) ↔ (∃ x ∈ l, p x) ∨ ∃ x ∈ l', p x := by
  constructor
  · rintro ⟨x, hx, h⟩
    rcases List.mem_append.1 hx with hx | hx
    · exact .inl ⟨x, hx, h⟩
    · exact .inr ⟨x, hx, h⟩
  · rintro (⟨x, hx, h⟩ | ⟨x, hx, h⟩)
    · exact ⟨x, List.mem_append_left _ hx, h⟩
    · exact ⟨x, List.mem_append_right _ hx, h⟩

theorem exists_mem_perm {α : Type} {l l' : List α} (hp : l.Perm l') {p : α → Prop} :
    (∃ x ∈ l, p x) ↔ ∃ x ∈ l', p x :=
  ⟨fun ⟨x, hx, h⟩ => ⟨x, hp.mem_iff.1 hx, h⟩, fun ⟨x, hx, h⟩ => ⟨x, hp.mem_iff.2 hx, h⟩⟩

/-- The accessible factors of the canonical application `cnApp`, argument by argument, if `exp`
    is neither AC nor commutative. -/
theorem mem_afactors_cnApp (S : ACSyms) {g : FunctionSymbolName}
    (hg : g ∈ (hiddenScalars bp) → g ∉ S.ac ∧ g ∉ S.c) (l : List (Msg FN PN)) (z : Msg FN PN) :
    z ∈ afactors bp (cnApp S g l) ↔ ∃ x ∈ accArgs bp g l, z ∈ gf bp g x := by
  classical
  unfold cnApp
  split
  · rename_i a b
    split
    · rename_i hac
      have hne : g ∉ (hiddenScalars bp) := fun h => (hg h).1 hac
      rw [mem_afactors_foldAC hne (two_le_pickPerm_unfold g a b), accArgs_of_ne hne,
        exists_mem_perm (pickPerm_perm _), exists_mem_append, exists_mem_two,
        mem_gf_unfoldAC hne, mem_gf_unfoldAC hne]
    · split
      · rename_i hac hc
        have hne : g ∉ (hiddenScalars bp) := fun h => (hg h).2 hc
        rw [mem_afactors_app, accArgs_of_ne hne, accArgs_of_ne hne,
          exists_mem_perm (pickPerm_perm _)]
      · exact mem_afactors_app
  · exact mem_afactors_app

/-- The factors of the canonical application of the product, argument by argument. -/
theorem mem_factors_cnApp_mult (S : ACSyms) (l : List (Msg FN PN)) (z : Msg FN PN) :
    z ∈ factors (cnApp S "mult" l) ↔ ∃ x ∈ l, z ∈ factors x := by
  classical
  unfold cnApp
  split
  · rename_i a b
    split
    · have hne : pickPerm (unfoldAC "mult" a ++ unfoldAC "mult" b) ≠ [] := by
        have := two_le_pickPerm_unfold "mult" a b
        intro h; rw [h] at this; simp at this
      rw [factors_foldAC_mult hne, List.mem_flatMap, exists_mem_perm (pickPerm_perm _),
        exists_mem_append, exists_mem_two, factors_unfoldAC_mult a, factors_unfoldAC_mult b,
        List.mem_flatMap, List.mem_flatMap]
    · split
      · rw [factors_mult, List.mem_flatMap, exists_mem_perm (pickPerm_perm _)]
      · rw [factors_mult, List.mem_flatMap]
  · rw [factors_mult, List.mem_flatMap]

/-- The factors of the canonical application of the inverse, argument by argument, if the
    inverse is not AC. -/
theorem mem_factors_cnApp_inv (S : ACSyms) (hinv : "inv" ∉ S.ac) (l : List (Msg FN PN))
    (z : Msg FN PN) : z ∈ factors (cnApp S "inv" l) ↔ ∃ x ∈ l, z ∈ factors x := by
  classical
  unfold cnApp
  split
  · rw [ite_eq_right hinv]
    split
    · rw [factors_inv, List.mem_flatMap, exists_mem_perm (pickPerm_perm _)]
    · rw [factors_inv, List.mem_flatMap]
  · rw [factors_inv, List.mem_flatMap]

/-- The canonical application of a symbol other than the product and the inverse is its own
    only factor. -/
theorem factors_cnApp_other (S : ACSyms) {g : FunctionSymbolName} (h1 : g ≠ "mult")
    (h2 : g ≠ "inv") (l : List (Msg FN PN)) : factors (cnApp S g l) = [cnApp S g l] := by
  obtain ⟨l', e, -⟩ := cnApp_root S g l
  rw [e, factors_other h1 h2]

end AC

/-! ## Factors of canonical representatives -/

section CN

variable {FN PN : Type} {bp : Bool}

theorem mem_map_flatMap {α β : Type} {l : List α} {h : α → List β} {k : β → β} {z : β} :
    z ∈ (l.flatMap h).map k ↔ ∃ x ∈ l, z ∈ (h x).map k := by
  rw [List.map_flatMap, List.mem_flatMap]

theorem exists_mem_map {α : Type} {l : List α} {k : α → α} {p : α → Prop} :
    (∃ x ∈ l.map k, p x) ↔ ∃ x ∈ l, p (k x) := by
  constructor
  · rintro ⟨x, hx, h⟩
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    exact ⟨y, hy, h⟩
  · rintro ⟨x, hx, h⟩
    exact ⟨k x, List.mem_map_of_mem hx, h⟩

/-- **The factors of the canonical representative are the representatives of the factors**, if
    the inverse is not AC. -/
theorem mem_factors_cn (S : ACSyms) (hinv : "inv" ∉ S.ac) :
    ∀ m z : Msg FN PN, z ∈ factors (cn S m) ↔ z ∈ (factors m).map (cn S) := by
  intro m
  induction m using msg_ind with
  | hpub p => intro z; rw [cn_pub, factors_pub]; simp
  | hfresh n => intro z; rw [cn_fresh, factors_fresh]; simp
  | happ g args ih =>
    intro z
    rw [cn_app]
    by_cases hm : g = "mult"
    · subst hm
      rw [mem_factors_cnApp_mult, factors_mult, mem_map_flatMap, exists_mem_map]
      exact exists_mem_congr fun x hx => ih x hx z
    by_cases hi : g = "inv"
    · subst hi
      rw [mem_factors_cnApp_inv S hinv, factors_inv, mem_map_flatMap, exists_mem_map]
      exact exists_mem_congr fun x hx => ih x hx z
    rw [factors_cnApp_other S hm hi, factors_other hm hi]
    simp [cn_app]

/-- **The accessible factors of the canonical representative are the representatives of the
    accessible factors**, if `exp` is neither AC nor commutative and the inverse is not AC. -/
theorem mem_afactors_cn (S : ACSyms) (hexp : ∀ f ∈ (hiddenScalars bp), f ∉ S.ac ∧ f ∉ S.c) (hinv : "inv" ∉ S.ac) :
    ∀ m z : Msg FN PN, z ∈ afactors bp (cn S m) ↔ z ∈ (afactors bp m).map (cn S) := by
  intro m
  induction m using msg_ind with
  | hpub p => intro z; rw [cn_pub, afactors_pub]; simp
  | hfresh n => intro z; rw [cn_fresh, afactors_fresh]; simp
  | happ g args ih =>
    intro z
    rw [cn_app, mem_afactors_cnApp S (hexp g), accArgs_map, exists_mem_map]
    have hr : z ∈ (afactors bp (.app g args)).map (cn S) ↔
        ∃ x ∈ accArgs bp g args, z ∈ (gf bp g x).map (cn S) := by
      simp only [List.mem_map, mem_afactors_app]
      constructor
      · rintro ⟨y, ⟨x, hx, hy⟩, rfl⟩
        exact ⟨x, hx, y, hy, rfl⟩
      · rintro ⟨x, hx, y, hy, rfl⟩
        exact ⟨y, ⟨x, hx, hy⟩, rfl⟩
    rw [hr]
    refine exists_mem_congr fun x hx => ?_
    have ihx := ih x (mem_of_mem_accArgs hx) z
    unfold gf
    by_cases hm : g = "mult"
    · simp only [hm, ↓reduceIte, List.mem_append, List.map_append, mem_factors_cn S hinv, ihx]
    · simp only [hm, ↓reduceIte, List.nil_append, ihx]

end CN

/-! ## Instances of factor-restricted rules -/

variable {FN PN : Type} [PubConst PN]

/-- **In the instance of a factor-restricted rule with canonical representatives, every
    accessible factor of a conclusion is one of a premise** (thesis Lemma A.4 for the nodes of
    dependency graphs modulo AC). -/
theorem _root_.Tamarin.Semantics.Rule.FactorRestricted.instC {sig : Signature} {S : ACSyms}
    (hexp : ∀ f ∈ (hiddenScalars sig.bp), f ∉ S.ac ∧ f ∉ S.c) (hinv : "inv" ∉ S.ac) {r : Semantics.Rule}
    (hr : r.FactorRestricted FN PN sig) {θ : GSubst FN PN} (hθ : θ.RespectsSorts sig) :
    ∀ fa ∈ r.conclusions, ∀ m ∈ (fa.instC S θ).args, ∀ z ∈ afactors sig.bp m,
      ∃ fa' ∈ r.premises, ∃ m' ∈ (fa'.instC S θ).args, z ∈ afactors sig.bp m' := by
  intro fa hfa m hm z hz
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hm
  obtain ⟨z', hz', rfl⟩ := List.mem_map.1 ((mem_afactors_cn S hexp hinv _ z).1 hz)
  obtain ⟨fa', hfa', t', ht', hz''⟩ := hr θ hθ fa hfa t ht z' hz'
  exact ⟨fa', hfa', cn S (t'.inst θ), List.mem_map_of_mem ht',
    (mem_afactors_cn S hexp hinv _ _).2 (List.mem_map_of_mem hz'')⟩

end Tamarin.Cert.DH
