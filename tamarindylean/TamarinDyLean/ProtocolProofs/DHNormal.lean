/-
  Diffie-Hellman normal forms of the values in a trace (design document §16, D59).

  The rules receive only normal values (`IsNormal`, part of a rule's well-formedness): values built
  from names with the normalising constructor `app`. Every Diffie-Hellman node of a normal value is
  in normal form at its root (`DHC`): a product, inverse or `one` is its own normal form
  (`mkMult [y] = y`), and a power `exp(b, e)` is `mkExp b e`. With the canonicity of products
  (`Term.lean`), a received half-key `X` with `X^l = g^(e*l)` is `g^e`: the comparison of half-keys
  in the key-exchange models.
-/
import TamarinDyLean.ProtocolProofs.Labels

namespace Tamarin

open Semantics

open DY

section DHC

variable [Bytes.Def] [Bytes.Has AppF]

/-- A node in Diffie-Hellman normal form at its root: a product, inverse or `one` is its own
    normal form; a power has a base that is not a power or `DH_neutral`, and an exponent other
    than `one` (so `mkExp b e` is the node itself). -/
def rootOK (f : String) (args : List Bytes) : Prop :=
  ((f = "mult" ∨ f = "inv" ∨ f = "one") → mkMult [node f args] = node f args) ∧
  (∀ b e, args = [b, e] → f = "exp" →
    (∀ c e1, b.view? AppF ≠ some ⟨"exp", [c, e1]⟩) ∧ b.view? AppF ≠ some ⟨"DH_neutral", []⟩ ∧ e ≠ node "one" [])

/-- Every node of the value is in Diffie-Hellman normal form at its root. -/
inductive DHC : Bytes → Prop
  | leaf (b : Bytes) : b.view? AppF = none → DHC b
  | node (f : String) (args : List Bytes) : rootOK f args → (∀ a ∈ args, DHC a) → DHC (node f args)

theorem DHC_node_iff {f : String} {args : List Bytes} :
    DHC (node f args) ↔ rootOK f args ∧ ∀ a ∈ args, DHC a := by
  constructor
  · intro h
    generalize hx : node f args = x at h
    cases h with
    | leaf b hv => rw [← hx, view_node] at hv; cases hv
    | node f' args' hr ha =>
      obtain ⟨rfl, rfl⟩ := node_inj hx
      exact ⟨hr, ha⟩
  · rintro ⟨hr, ha⟩; exact DHC.node f args hr ha

theorem dhFactors_atom_of_not_dh {f : String} {args : List Bytes} (h : ¬ (f = "mult" ∨ f = "inv" ∨ f = "one")) :
    dhFactors (node f args) = [(node f args, 1)] := by
  rw [dhFactors_node]
  unfold dhBody
  have h1 : ¬ (f = "one" ∧ args = []) := fun h' => h (.inr (.inr h'.1))
  have h2 : ¬ f = "mult" := fun h' => h (.inl h')
  have h3 : ¬ f = "inv" := fun h' => h (.inr (.inl h'))
  simp only [h1, h2, h3, ↓reduceIte]

/-- A value in normal form is its own normal form as a product. -/
theorem DHC.mcanon {y : Bytes} (h : DHC y) : mkMult [y] = y := by
  cases h with
  | leaf b hv => exact mkMult_atom (dhFactors_of_none hv)
  | node f args hr _ =>
    by_cases hf : f = "mult" ∨ f = "inv" ∨ f = "one"
    · exact hr.1 hf
    · exact mkMult_atom (dhFactors_atom_of_not_dh hf)

theorem DHC_atoms {a : Bytes} (h : DHC a) : ∀ y ∈ dhAtoms a, DHC y := by
  induction h with
  | leaf b hv => intro y hy; rw [dhAtoms_of_none hv, List.mem_singleton] at hy; subst hy; exact DHC.leaf _ hv
  | node f args hr ha ih =>
    intro y hy
    rcases mem_dhAtoms_node hy with rfl | ⟨-, a, haa, hya⟩
    · exact DHC.node f args hr ha
    · exact ih a haa y hya

/-! ### The normal forms of products are in normal form -/

/-- `dhOfFactors cs` is its own normal form, for a canonical atomic `cs`. -/
theorem mcanon_dhOfFactors {cs : List (Bytes × Int)} (hc : DCanon cs) (hat : ∀ p ∈ cs, dhFactors p.1 = [(p.1, 1)]) :
    mkMult [dhOfFactors cs] = dhOfFactors cs := by
  have h : dhCollect ([dhOfFactors cs].flatMap dhFactors) = cs :=
    canon_eq (dhCollect_canon _) hc (fun a => by
      rw [fw_dhCollect]; simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]; exact fw_dhOfFactors hat a)
  unfold mkMult
  rw [h]

theorem DCanon.filter {cs : List (Bytes × Int)} (h : DCanon cs) (q : (Bytes × Int) → Bool) : DCanon (cs.filter q) :=
  ⟨h.1.sublist List.filter_sublist, fun p hp => h.2 p (List.mem_filter.1 hp).1⟩

theorem DCanon.neg {cs : List (Bytes × Int)} (h : DCanon cs) : DCanon (cs.map fun p => (p.1, -p.2)) := by
  refine ⟨?_, fun p hp => ?_⟩
  · rw [List.pairwise_map]; exact h.1
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
    have := h.2 q hq
    simp only [ne_eq, Int.neg_eq_zero]; exact this

/-- The expansion of the factors of `cs` with exponents of sign `q`. -/
abbrev expand (cs : List (Bytes × Int)) (q : (Bytes × Int) → Bool) : List Bytes :=
  (cs.filter q).flatMap fun p => List.replicate p.2.natAbs p.1

/-- The product of a list, as `dhOfFactors` writes it. -/
abbrev prodOf (xs : List Bytes) : Bytes := match xs with | [x] => x | xs => node "mult" xs

theorem dhOfFactors_eq (cs : List (Bytes × Int)) :
    dhOfFactors cs = match expand cs (·.2 > 0), expand cs (·.2 < 0) with
      | [], [] => node "one" []
      | ps, [] => prodOf ps
      | [], ns => node "inv" [prodOf ns]
      | ps, ns => node "mult" ((ps ++ [node "inv" [prodOf ns]]).mergeSort fun a b => compare a b != .gt) := rfl

theorem expand_filter_neg (cs : List (Bytes × Int)) :
    expand (cs.filter (·.2 < 0)) (·.2 < 0) = expand cs (·.2 < 0) := by
  simp only [expand, List.filter_filter, Bool.and_self]

theorem expand_filter_neg_pos (cs : List (Bytes × Int)) : expand (cs.filter (·.2 < 0)) (·.2 > 0) = [] := by
  simp only [expand, List.filter_filter]
  rw [List.filter_eq_nil_iff.2 (fun p _ => by simp only [Bool.and_eq_true, decide_eq_true_eq, not_and]; omega)]
  rfl

theorem expand_neg_pos (cs : List (Bytes × Int)) :
    expand ((cs.filter (·.2 < 0)).map fun p => (p.1, -p.2)) (·.2 > 0) = expand cs (·.2 < 0) := by
  unfold expand
  induction cs with
  | nil => rfl
  | cons p ps ih =>
    by_cases hp : p.2 < 0
    · have hn : 0 < -p.2 := by omega
      simp only [List.filter_cons, hp, decide_true, ↓reduceIte, List.map_cons, gt_iff_lt, hn,
        List.flatMap_cons, Int.natAbs_neg]
      simp only [gt_iff_lt] at ih
      rw [ih]
    · simp only [List.filter_cons, hp, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact ih

theorem expand_neg_neg (cs : List (Bytes × Int)) :
    expand ((cs.filter (·.2 < 0)).map fun p => (p.1, -p.2)) (·.2 < 0) = [] := by
  unfold expand
  induction cs with
  | nil => rfl
  | cons p ps ih =>
    by_cases hp : p.2 < 0
    · have hn : ¬ (-p.2 < 0) := by omega
      simp only [List.filter_cons, hp, decide_true, ↓reduceIte, List.map_cons, hn, decide_false,
        Bool.false_eq_true]
      exact ih
    · simp only [List.filter_cons, hp, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact ih

theorem dhOfFactors_negPart {cs : List (Bytes × Int)} (hns : expand cs (·.2 < 0) ≠ []) :
    dhOfFactors (cs.filter (·.2 < 0)) = node "inv" [prodOf (expand cs (·.2 < 0))] := by
  rw [dhOfFactors_eq, expand_filter_neg_pos, expand_filter_neg]
  revert hns
  generalize expand cs (·.2 < 0) = ns
  intro hns
  rcases ns with _ | ⟨x, xs⟩
  · exact absurd rfl hns
  · rfl

theorem dhOfFactors_negProd {cs : List (Bytes × Int)} (hns : expand cs (·.2 < 0) ≠ []) :
    dhOfFactors ((cs.filter (·.2 < 0)).map fun p => (p.1, -p.2)) = prodOf (expand cs (·.2 < 0)) := by
  rw [dhOfFactors_eq, expand_neg_pos, expand_neg_neg]
  revert hns
  generalize expand cs (·.2 < 0) = ns
  intro hns
  rcases ns with _ | ⟨x, xs⟩
  · exact absurd rfl hns
  · rfl

theorem DHC_prodOf {xs : List Bytes} (hne : xs ≠ []) (hx : ∀ x ∈ xs, DHC x)
    (hc : mkMult [prodOf xs] = prodOf xs) : DHC (prodOf xs) := by
  rcases xs with _ | ⟨x, _ | ⟨y, ys⟩⟩
  · exact absurd rfl hne
  · exact hx x (by simp)
  · exact DHC.node "mult" _ ⟨fun _ => hc, fun _ _ _ hf => absurd hf (by decide)⟩ hx

/-- **A product in normal form is in normal form at every node.** -/
theorem DHC_dhOfFactors {cs : List (Bytes × Int)} (hc : DCanon cs) (hat : ∀ p ∈ cs, dhFactors p.1 = [(p.1, 1)])
    (hd : ∀ p ∈ cs, DHC p.1) : DHC (dhOfFactors cs) := by
  have hmc := mcanon_dhOfFactors hc hat
  have hxs : ∀ q : (Bytes × Int) → Bool, ∀ x ∈ expand cs q, DHC x := by
    intro q x hx
    obtain ⟨p, hp, hx⟩ := List.mem_flatMap.1 hx
    rw [List.eq_of_mem_replicate hx]
    exact hd p (List.mem_filter.1 hp).1
  have hatF : ∀ q : (Bytes × Int) → Bool, ∀ p ∈ cs.filter q, dhFactors p.1 = [(p.1, 1)] :=
    fun q p hp => hat p (List.mem_filter.1 hp).1
  have hinv : expand cs (·.2 < 0) ≠ [] → DHC (node "inv" [prodOf (expand cs (·.2 < 0))]) := by
    intro hns
    refine DHC.node "inv" _ ⟨fun _ => ?_, fun _ _ h => by simp at h⟩ ?_
    · rw [← dhOfFactors_negPart hns]; exact mcanon_dhOfFactors (hc.filter _) (hatF _)
    · intro a ha
      simp only [List.mem_singleton] at ha
      subst ha
      refine DHC_prodOf hns (hxs _) ?_
      rw [← dhOfFactors_negProd hns]
      refine mcanon_dhOfFactors (hc.filter _).neg ?_
      intro p hp
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
      exact hatF _ q hq
  rw [dhOfFactors_eq] at hmc ⊢
  revert hmc hinv
  have hps := hxs (·.2 > 0)
  revert hps
  generalize expand cs (·.2 > 0) = ps
  generalize expand cs (·.2 < 0) = ns
  intro hps hmc hinv
  rcases ps with _ | ⟨x, xs⟩ <;> rcases ns with _ | ⟨y, ys⟩
  · exact DHC.node "one" [] ⟨fun _ => hmc, fun _ _ h => by simp at h⟩ (by simp)
  · exact hinv (by simp)
  · exact DHC_prodOf (by simp) hps hmc
  · refine DHC.node "mult" _ ⟨fun _ => hmc, fun _ _ _ hf => absurd hf (by decide)⟩ ?_
    intro a ha
    rw [List.mem_mergeSort] at ha
    rcases List.mem_append.1 ha with ha | ha
    · exact hps a ha
    · simp only [List.mem_singleton] at ha; subst ha; exact hinv (by simp)

/-! ### Closure: the normalising constructor builds normal forms -/

theorem DHC_mkMult {args : List Bytes} (h : ∀ a ∈ args, DHC a) : DHC (mkMult args) := by
  unfold mkMult
  exact DHC_dhOfFactors (dhCollect_canon _) collect_mult_atomic (fun p hp => by
    obtain ⟨a, ha, hpa, -⟩ := mem_collect_mult hp
    exact DHC_atoms (h a ha) _ hpa)

theorem DHC_mkInv {x : Bytes} (h : DHC x) : DHC (mkInv x) := by
  unfold mkInv
  exact DHC_dhOfFactors (dhCollect_canon _) (fun p hp => (mem_collect_inv hp).2)
    (fun p hp => DHC_atoms h _ (mem_collect_inv hp).1)

theorem DHC_mkExp {x e : Bytes} (hx : DHC x) (he : DHC e) : DHC (mkExp x e) := by
  unfold mkExp
  split
  · exact hx
  · rename_i hne
    split
    · rename_i v hv
      have hxv := eq_node_of_view' hv
      split
      · exact hx
      · rename_i b e0 hsym hargs
        rw [hxv, hsym, hargs] at hx
        obtain ⟨hr, ha⟩ := DHC_node_iff.1 hx
        obtain ⟨hb1, hb2, -⟩ := hr.2 b e0 rfl rfl
        have hb : DHC b := ha b (by simp)
        have he0 : DHC e0 := ha e0 (by simp)
        simp only []
        split
        · exact hb
        · rename_i hne'
          refine DHC.node "exp" _ ⟨fun h => by simp at h, fun b' e' h _ => ?_⟩ ?_
          · simp only [List.cons.injEq, and_true] at h
            obtain ⟨rfl, rfl⟩ := h
            exact ⟨hb1, hb2, hne'⟩
          · intro a ha'
            simp only [List.mem_cons, List.not_mem_nil, or_false] at ha'
            rcases ha' with rfl | rfl
            · exact hb
            · exact DHC_mkMult (fun c hc => by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
                rcases hc with rfl | rfl
                · exact he0
                · exact he)
      · rename_i h1 h2
        refine DHC.node "exp" _ ⟨fun h => by simp at h, fun b' e' h _ => ?_⟩ ?_
        · simp only [List.cons.injEq, and_true] at h
          obtain ⟨rfl, rfl⟩ := h
          refine ⟨fun c e1 hc => ?_, fun hc => ?_, hne⟩
          · rw [hv] at hc; simp only [Option.some.injEq] at hc; subst hc; exact h2 c e1 rfl rfl
          · rw [hv] at hc; simp only [Option.some.injEq] at hc; subst hc; exact h1 rfl rfl
        · intro a ha'
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ha'
          rcases ha' with rfl | rfl
          · exact hx
          · exact he
    · rename_i hv
      refine DHC.node "exp" _ ⟨fun h => by simp at h, fun b' e' h _ => ?_⟩ ?_
      · simp only [List.cons.injEq, and_true] at h
        obtain ⟨rfl, rfl⟩ := h
        refine ⟨fun c e1 hc => ?_, fun hc => ?_, hne⟩
        · rw [hv] at hc; cases hc
        · rw [hv] at hc; cases hc
      · intro a ha'
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha'
        rcases ha' with rfl | rfl
        · exact hx
        · exact he

theorem mkMult_one : mkMult [node "one" []] = node "one" [] := by
  unfold mkMult
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, dhFactors_one]
  simp [dhCollect, dhOfFactors]

theorem dhApp_other {f : String} {args : List Bytes} (hm : f ≠ "mult")
    (hi : ∀ x, ¬ (f = "inv" ∧ args = [x])) (he : ∀ x e, ¬ (f = "exp" ∧ args = [x, e])) :
    dhApp f args = node f args := by
  unfold dhApp
  split
  · exact absurd rfl hm
  · exact absurd ⟨rfl, rfl⟩ (hi _)
  · exact absurd ⟨rfl, rfl⟩ (he _ _)
  · rfl

/-- A Diffie-Hellman symbol applied as the normaliser leaves it (wrong arity, `one`). -/
theorem rootOK_of_fallthrough {f : String} {args : List Bytes} (hm : f ≠ "mult")
    (hi : ∀ x, ¬ (f = "inv" ∧ args = [x])) (he : ∀ x e, ¬ (f = "exp" ∧ args = [x, e])) : rootOK f args := by
  refine ⟨fun hf => ?_, fun b e hbe hf => absurd ⟨hf, hbe⟩ (he b e)⟩
  rcases hf with h | h | h
  · exact absurd h hm
  · subst h
    apply mkMult_atom
    rw [dhFactors_node]
    unfold dhBody
    simp only [show ¬ ("inv" = "one" ∧ args = []) by simp, show ¬ ("inv" = "mult") by decide, ↓reduceIte]
    split
    · rename_i y; exact absurd ⟨rfl, rfl⟩ (hi y)
    · rfl
  · subst h
    by_cases ha : args = []
    · subst ha; exact mkMult_one
    · apply mkMult_atom
      rw [dhFactors_node]
      unfold dhBody
      simp only [ha, and_false, ↓reduceIte, show ¬ ("one" = "mult") by decide, show ¬ ("one" = "inv") by decide]

end DHC

section Closure

variable [Bytes.Def] [Bytes.Has AppF] [Bytes.Has Literal.BytesPart.Functor] [Bytes.Has Random.BytesPart.Functor]
variable [AppRoles]

/-- A multiset union of normal forms is in normal form (its elements are those of its arguments,
    or the arguments themselves). -/
theorem DHC_mkUnion {args : List Bytes} (h : ∀ a ∈ args, DHC a) : DHC (mkUnion args) := by
  have he : ∀ y ∈ args.flatMap unionArgs, DHC y := by
    intro y hy
    obtain ⟨a, ha, hya⟩ := List.mem_flatMap.1 hy
    have hda := h a ha
    unfold unionArgs at hya
    cases hv : a.view? AppF with
    | none => simp only [hv, List.mem_singleton] at hya; subst hya; exact hda
    | some x =>
      simp only [hv] at hya
      split at hya
      · rw [eq_node_of_view' hv] at hda
        exact (DHC_node_iff.1 hda).2 y hya
      · simp only [List.mem_singleton] at hya; subst hya; exact hda
  have hp := List.mergeSort_perm (args.flatMap unionArgs) (fun a b => compare a b != .gt)
  unfold mkUnion
  split
  · next x hx => exact he x (hp.subset (by rw [hx]; simp))
  · exact DHC.node _ _ ⟨fun hf => by simp at hf, fun _ _ _ hf => by simp at hf⟩
      (fun y hy => he y (hp.subset hy))

/-- **The normalising constructor builds normal forms** (with Diffie-Hellman and multisets, without
    exclusive or and bilinear pairing, for the equations the label theory knows). -/
theorem app_dhc' {sig : Signature} (hk : KnownEqs sig) (hdh : sig.dh = true)
    (hxor : sig.xor = false) (hbp : sig.bp = false) (f : String) (args : List Bytes)
    (h : ∀ a ∈ args, DHC a) :
    DHC (Tamarin.app sig f args) := by
  by_cases hu : (sig.multiset && decide (f = "union")) = true
  · unfold Tamarin.app; simp only [hu, ↓reduceIte]; exact DHC_mkUnion h
  have hsub : ∀ c bs, node c bs ∈ args → ∀ x ∈ bs, DHC x := fun c bs hm x hx => (DHC_node_iff.1 (h _ hm)).2 x hx
  unfold Tamarin.app
  simp only [hu, hxor, hbp, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hdh, Bool.true_and]
  by_cases hd : Signature.dhSyms.contains f = true
  · simp only [hd, ↓reduceIte]
    by_cases hm : f = "mult"
    · subst hm; exact DHC_mkMult h
    by_cases hi : ∃ x, f = "inv" ∧ args = [x]
    · obtain ⟨x, rfl, rfl⟩ := hi; exact DHC_mkInv (h _ (by simp))
    by_cases he : ∃ x e, f = "exp" ∧ args = [x, e]
    · obtain ⟨x, e, rfl, rfl⟩ := he; exact DHC_mkExp (h _ (by simp)) (h _ (by simp))
    have hi' : ∀ x, ¬ (f = "inv" ∧ args = [x]) := fun x hx => hi ⟨x, hx⟩
    have he' : ∀ x e, ¬ (f = "exp" ∧ args = [x, e]) := fun x e hx => he ⟨x, e, hx⟩
    rw [dhApp_other hm hi' he']
    exact DHC.node _ _ (rootOK_of_fallthrough hm hi' he') h
  · simp only [hd, Bool.false_eq_true, ↓reduceIte]
    cases hfs : sig.rules.findSome? (fun r => r.rewrite? f args) with
    | none =>
      simp only [Signature.acSym?, hk.noAC, List.find?_nil]
      refine DHC.node f args ⟨fun hf => ?_, fun b e _ hf => ?_⟩ h
      · exfalso; rcases hf with rfl | rfl | rfl <;> simp [Signature.dhSyms] at hd
      · exfalso; subst hf; simp [Signature.dhSyms] at hd
    | some b =>
      simp only
      obtain ⟨r, hr, hrw⟩ := List.exists_of_findSome?_eq_some hfs
      rcases hk.rules r hr with hbr | ⟨c, d, ρ, hu, -, -, -⟩ | ⟨d', ps', rfl, -⟩
      rotate_right
      · rw [rewrite_true hrw]
        exact DHC.node _ _ ⟨fun hf => by simp at hf, fun _ _ h _ => by simp at h⟩ (by simp)
      rotate_left
      · rcases Equation.userRoles_mem hu with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨P, M, Q, rfl, rfl⟩ |
          ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
          ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨F, S, rfl, rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · obtain ⟨m, k, rfl, rfl⟩ := rewrite_recSig hrw; exact hsub c [b, k] (by simp) b (by simp)
        · obtain ⟨m, k, rfl, rfl⟩ := rewrite_penc2 hrw; exact hsub c [b, node "pk" [k]] (by simp) b (by simp)
        · obtain ⟨m, r', k, rfl, rfl⟩ := rewrite_penc3 hrw
          exact hsub c [b, r', node "pk" [k]] (by simp) b (by simp)
        · obtain ⟨m, rfl, rfl⟩ := rewrite_transp hrw; exact hsub c [b] (by simp) b (by simp)
        · obtain ⟨m, a, k, rfl, rfl⟩ := rewrite_ibe hrw
          exact hsub c [b, node P [a, node M [k]]] (by simp) b (by simp)
        · obtain ⟨k, n, a, m, rfl, rfl⟩ := rewrite_aead hrw
          exact hsub c [k, n, a, b] (by simp) b (by simp)
        · obtain ⟨k, m, a, rfl, rfl⟩ := rewrite_aead3 hrw
          exact hsub c [k, b, a] (by simp) b (by simp)
        · obtain ⟨x, y, rfl, rfl⟩ := rewrite_xenc1 hrw; exact hsub c [x, b] (by simp) b (by simp)
        · obtain ⟨x, y, rfl, rfl⟩ := rewrite_xenc2 hrw; exact hsub c [b, y] (by simp) b (by simp)
        · obtain ⟨x, y, rfl, rfl⟩ := rewrite_proj1 hrw; exact hsub c [b, y] (by simp) b (by simp)
        · obtain ⟨x, rfl, rfl⟩ := rewrite_proj2 hrw; exact hsub c [b, b] (by simp) b (by simp)
        · obtain ⟨m, y, rfl, rfl⟩ := rewrite_transp2 hrw; exact hsub c [b, y] (by simp) b (by simp)
        · obtain ⟨m, y, rfl, rfl⟩ := rewrite_transp2k hrw; exact hsub c [b, y] (by simp) b (by simp)
        · obtain ⟨m, rfl, rfl⟩ := rewrite_eta hrw
          exact hsub F [b] (by simp) b (by simp)
        · obtain ⟨k, n, a, m, rfl, rfl⟩ := rewrite_aead4 hrw
          exact hsub c [k, n, a, b] (by simp) b (by simp)
        all_goals
          obtain ⟨k, n, a, m, rfl, hbm⟩ := rewrite_proj4 hrw (by decide)
          rcases hbm with rfl | rfl
          · exact hsub c [k, b, a, m] (by simp) b (by simp)
          · exact hsub c [k, n, b, m] (by simp) b (by simp)
      have htrue : DHC (node "true" []) := DHC.node _ _ ⟨fun hf => by simp at hf, fun _ _ h _ => by simp at h⟩ (by simp)
      rcases mem_builtinRules hbr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · obtain ⟨x, y, rfl, hb'⟩ := rewrite_proj (.inl rfl) hrw
        rcases hb' with rfl | rfl
        · exact hsub "pair" [b, y] (by simp) b (by simp)
        · exact hsub "pair" [x, b] (by simp) b (by simp)
      · obtain ⟨x, y, rfl, hb'⟩ := rewrite_proj (.inr rfl) hrw
        rcases hb' with rfl | rfl
        · exact hsub "pair" [b, y] (by simp) b (by simp)
        · exact hsub "pair" [x, b] (by simp) b (by simp)
      · obtain ⟨m, k, rfl, rfl⟩ := rewrite_sdec hrw; exact hsub "senc" [b, k] (by simp) b (by simp)
      · obtain ⟨m, k, rfl, rfl⟩ := rewrite_adec hrw
        exact hsub "aenc" [b, node "pk" [k]] (by simp) b (by simp)
      · rw [rewrite_true hrw]; exact htrue
      · rw [rewrite_true hrw]; exact htrue
      · obtain ⟨m, k, rfl, rfl⟩ := rewrite_getMessage hrw; exact hsub "revealSign" [b, k] (by simp) b (by simp)

/-- **The normalising constructor builds normal forms** (with Diffie-Hellman, without multisets,
    exclusive or and bilinear pairing, for the equations the label theory knows). -/
theorem app_dhc {sig : Signature} (hk : KnownEqs sig) (_hms : sig.multiset = false) (hdh : sig.dh = true)
    (hxor : sig.xor = false) (hbp : sig.bp = false) (f : String) (args : List Bytes)
    (h : ∀ a ∈ args, DHC a) :
    DHC (Tamarin.app sig f args) :=
  app_dhc' hk hdh hxor hbp f args h

/-- **Normal values are in normal form at every node** (with Diffie-Hellman, with or without
    multisets). -/
theorem isNormal_dhc' (hbd : BytesDisjoint) {sig : Signature} (hk : KnownEqs sig)
    (hdh : sig.dh = true) {x : Bytes} (h : IsNormal sig x) (hxor : sig.xor = false := by rfl)
    (hbp : sig.bp = false := by rfl) : DHC x := by
  induction h with
  | pub b hb =>
    apply DHC.leaf
    simp only [isPub, Option.isSome_iff_exists] at hb
    obtain ⟨l, hl⟩ := hb
    have := Literal.literalToBytes_bytesToLiteral b
    rw [hl] at this
    simp only at this
    rw [this]
    exact hbd.app_lit l
  | fresh b hb =>
    apply DHC.leaf
    cases hv : b.view? AppF with
    | none => rfl
    | some v =>
      exfalso
      rw [eq_node_of_view' hv] at hb
      simp [isFresh, hbd.rnd_node] at hb
  | app f args _ _ ih => exact app_dhc' hk hdh hxor hbp f args ih

/-- **Normal values are in normal form at every node.** -/
theorem isNormal_dhc (hbd : BytesDisjoint) {sig : Signature} (hk : KnownEqs sig) (_hms : sig.multiset = false)
    (hdh : sig.dh = true) {x : Bytes} (h : IsNormal sig x) (hxor : sig.xor = false := by rfl)
    (hbp : sig.bp = false := by rfl) : DHC x :=
  isNormal_dhc' hbd hk hdh h hxor hbp

/-! ### Comparing half-keys -/

theorem mult_node_of_atoms {l e : Bytes} (hl : l.view? AppF = none) (he : e.view? AppF = none) :
    ∃ a b, mkMult [l, e] = node "mult" [a, b] := by
  by_cases hle : l = e
  · subst hle; exact ⟨l, l, mkMult_same hl⟩
  · obtain ⟨a, b, h, -⟩ := mkMult_two he hl hle
    exact ⟨a, b, h⟩

/-- **A normal half-key `X` with `X^l = g^(l*e)` is `g^e`**, for atoms `g`, `l` and `e`. -/
theorem exp_half_key {X l e g : Bytes} (hX : DHC X) (hl : l.view? AppF = none) (he : e.view? AppF = none)
    (h : mkExp X l = node "exp" [g, mkMult [l, e]]) : X = node "exp" [g, e] := by
  obtain ⟨a, b, hM⟩ := mult_node_of_atoms hl he
  have hlM : l ≠ mkMult [l, e] := fun hle => by rw [hM] at hle; rw [hle, view_node] at hl; cases hl
  unfold mkExp at h
  rw [if_neg (ne_one_of_view hl)] at h
  split at h
  · rename_i v hv
    have hxv := eq_node_of_view' hv
    split at h
    · rename_i hsym hargs
      rw [h, view_node] at hv
      simp only [Option.some.injEq] at hv
      rw [← hv] at hsym
      simp at hsym
    · rename_i b0 e0 hsym hargs
      rw [hxv, hsym, hargs] at hX ⊢
      obtain ⟨hr, ha⟩ := DHC_node_iff.1 hX
      obtain ⟨hb1, -, -⟩ := hr.2 b0 e0 rfl rfl
      have he0 : DHC e0 := ha e0 (by simp)
      simp only [] at h
      split at h
      · exfalso
        rw [h] at hb1
        exact hb1 g (mkMult [l, e]) (view_node _ _)
      · have h1 := node_inj h
        simp only [List.cons.injEq, and_true, true_and] at h1
        obtain ⟨rfl, h2⟩ := h1
        rw [mkMult_comm l e] at h2
        have h3 := mkMult_cancel h2
        rw [he0.mcanon, mkMult_atom (dhFactors_of_none he)] at h3
        rw [h3]
    · have h1 := (node_inj h).2
      simp only [List.cons.injEq, and_true] at h1
      exact absurd h1.2 hlM
  · have h1 := (node_inj h).2
    simp only [List.cons.injEq, and_true] at h1
    exact absurd h1.2 hlM

/-- **Solving `X^l = g^M`** for a normal `X` and an atom `l` other than `M`: `X = g^e0` with
    `e0*l = M` (D61). -/
theorem exp_solve' {X l M g : Bytes} (hX : DHC X) (hl : l ≠ node "one" []) (hlM : l ≠ M)
    (h : mkExp X l = node "exp" [g, M]) : ∃ e0, X = node "exp" [g, e0] ∧ mkMult [e0, l] = M ∧ DHC e0 := by
  unfold mkExp at h
  rw [if_neg hl] at h
  split at h
  · rename_i v hv
    have hxv := eq_node_of_view' hv
    split at h
    · rename_i hsym hargs
      rw [h, view_node] at hv
      simp only [Option.some.injEq] at hv
      rw [← hv] at hsym
      simp at hsym
    · rename_i b0 e0 hsym hargs
      rw [hxv, hsym, hargs] at hX ⊢
      obtain ⟨hr, ha⟩ := DHC_node_iff.1 hX
      obtain ⟨hb1, -, -⟩ := hr.2 b0 e0 rfl rfl
      have he0 : DHC e0 := ha e0 (by simp)
      simp only [] at h
      split at h
      · exfalso
        rw [h] at hb1
        exact hb1 g M (view_node _ _)
      · have h1 := node_inj h
        simp only [List.cons.injEq, and_true, true_and] at h1
        obtain ⟨rfl, h2⟩ := h1
        exact ⟨e0, rfl, h2, he0⟩
    · have h1 := (node_inj h).2
      simp only [List.cons.injEq, and_true] at h1
      exact absurd h1.2 hlM
  · have h1 := (node_inj h).2
    simp only [List.cons.injEq, and_true] at h1
    exact absurd h1.2 hlM

/-- `exp_solve` for an atom `l`. -/
theorem exp_solve {X l M g : Bytes} (hX : DHC X) (hl : l.view? AppF = none) (hlM : l ≠ M)
    (h : mkExp X l = node "exp" [g, M]) : ∃ e0, X = node "exp" [g, e0] ∧ mkMult [e0, l] = M ∧ DHC e0 :=
  exp_solve' hX (ne_one_of_view hl) hlM h

end Closure

/-- The exponent of `a` in a value that is a Diffie-Hellman atom (a name, a fresh value, or an
    application of another symbol, D68). -/
theorem fw_atomic [Bytes.Def] [Bytes.Has AppF] {x : Bytes} (hx : dhFactors x = [(x, 1)]) (a : Bytes) :
    fw (dhFactors x) a = if x = a then 1 else 0 := by
  rw [hx, fw_cons]; simp [fw]

/-- A product with an atom of nonzero exponent is not `one` (D68). -/
theorem ne_one_of_fw [Bytes.Def] [Bytes.Has AppF] {M a : Bytes} (h : fw (dhFactors M) a ≠ 0) :
    M ≠ node "one" [] := by
  rintro rfl
  rw [dhFactors_one] at h
  exact h rfl

/-- Values with different exponents of an atom differ (D68). -/
theorem ne_of_fw [Bytes.Def] [Bytes.Has AppF] {x y a : Bytes} (h : fw (dhFactors x) a ≠ fw (dhFactors y) a) :
    x ≠ y := fun e => h (by rw [e])

/-- The exponent of `a` in an atom `x`. -/
theorem fw_atom [Bytes.Def] [Bytes.Has AppF] {x : Bytes} (hx : x.view? AppF = none) (a : Bytes) :
    fw (dhFactors x) a = if x = a then 1 else 0 := by
  rw [dhFactors_of_none hx, fw_cons]; simp [fw]


/-! ### The default public powers (design document §16, D69)

Without a `dhPub` declaration, `g^f` is public for every product `f` with at most one atom, of
exponent `1` or `-1`. A power `b^e` is then corrupt if `b` is, and all atoms of `e` but at most one
of exponent `±1` are. The lemmas take the default as a last, automatic argument. -/

section DefaultPub

variable [Bytes.Def] [Bytes.Has AppF] [ExecTrace.Def] [ProofTrace.Def] [AppPreds]

/-- The protocol keeps the default public powers. -/
def DefaultDHPub : Prop := ∀ f, AppPreds.dhPub f = Label.ofProp (DefaultPub f)

/-- The protocol keeps the default public powers at the base `b` (D210; with the default `dhPubB`, at
    every base iff `DefaultDHPub`). -/
def DefaultDHPubAt (b : Bytes) : Prop := ∀ f, AppPreds.dhPubB b f = Label.ofProp (DefaultPub f)

/-- The part of an atom `x` is public: `b^x` is a public power. -/
theorem dhPart_atom_default {b : Bytes} (g : Bytes → Label) {x : Bytes} (hx : dhFactors x = [(x, 1)]) (tr : ExecTrace)
    (hdef : DefaultDHPubAt b := by exact fun _ => rfl) : (Label.dhPartB b g x).CanFlow Label.pub tr := by
  intro trL _ _
  refine ⟨x, fun a ha => mem_dhAtoms_of_fw ha, .inr ?_, fun a _ hne => absurd rfl hne⟩
  rw [hdef]
  show DefaultPub x
  refine ⟨x, fun a ha => ?_⟩
  rw [fw_atomic hx] at ha ⊢
  by_cases h : x = a
  · subst h; simp
  · simp [h] at ha

theorem defaultPub_of_corrupt (hdef : DefaultDHPub) {f : Bytes} {trL : ExecTrace}
    (h : (AppPreds.dhPub f).IsCorrupt trL) : DefaultPub f := by
  rw [hdef] at h; exact h

theorem defaultPubAt_of_corrupt {b : Bytes} (hdef : DefaultDHPubAt b) {f : Bytes} {trL : ExecTrace}
    (h : (AppPreds.dhPubB b f).IsCorrupt trL) : DefaultPub f := by
  rw [hdef] at h; exact h

/-- **Two atoms of a corrupt part**: one of them is corrupt. -/
theorem dhPart_corrupt_two {b : Bytes} {g : Bytes → Label} {e : Bytes} {trL : ExecTrace}
    (h : (Label.dhPartB b g e).IsCorrupt trL) {a c : Bytes} (hac : a ≠ c)
    (ha : fw (dhFactors e) a ≠ 0) (hc : fw (dhFactors e) c ≠ 0) (hdef : DefaultDHPubAt b := by exact fun _ => rfl) :
    (g a).IsCorrupt trL ∨ (g c).IsCorrupt trL := by
  obtain ⟨f, -, hfp, hfr⟩ := h
  rcases hfp with hz | hp
  · exact .inl (hfr a (mem_dhAtoms_of_fw ha) (by rw [hz a]; exact ha))
  · obtain ⟨z, hz⟩ := defaultPubAt_of_corrupt hdef hp
    by_cases haz : a = z
    · refine .inr (hfr c (mem_dhAtoms_of_fw hc) fun heq => ?_)
      have hfc : fw (dhFactors f) c ≠ 0 := by rw [← heq]; exact hc
      exact hac (haz.trans (hz c hfc).1.symm)
    · refine .inl (hfr a (mem_dhAtoms_of_fw ha) fun heq => ?_)
      have hfa : fw (dhFactors f) a ≠ 0 := by rw [← heq]; exact ha
      exact haz (hz a hfa).1

/-- **An atom of a corrupt part with an exponent other than `±1`** is corrupt. -/
theorem dhPart_corrupt_pow {b : Bytes} {g : Bytes → Label} {e : Bytes} {trL : ExecTrace}
    (h : (Label.dhPartB b g e).IsCorrupt trL) {a : Bytes} (ha : fw (dhFactors e) a ≠ 0)
    (h1 : fw (dhFactors e) a ≠ 1) (hm1 : fw (dhFactors e) a ≠ -1) (hdef : DefaultDHPubAt b := by exact fun _ => rfl) :
    (g a).IsCorrupt trL := by
  obtain ⟨f, -, hfp, hfr⟩ := h
  refine hfr a (mem_dhAtoms_of_fw ha) fun heq => ?_
  rcases hfp with hz | hp
  · exact ha (by rw [heq, hz a])
  · obtain ⟨z, hz⟩ := defaultPubAt_of_corrupt hdef hp
    have hfa : fw (dhFactors f) a ≠ 0 := by rw [← heq]; exact ha
    rcases (hz a hfa).2 with h' | h'
    · exact h1 (heq.trans h')
    · exact hm1 (heq.trans h')

/-- The exponents of a product `y*x`, as a normal form or as a node. -/
theorem fw_mkMult2 (y x a : Bytes) : fw (dhFactors (mkMult [y, x])) a = fw (dhFactors y) a + fw (dhFactors x) a := by
  simp only [fw_mkMult, List.flatMap_cons, List.flatMap_nil, List.append_nil, fw_append]

theorem fw_multNode2 (y x a : Bytes) :
    fw (dhFactors (node "mult" [y, x])) a = fw (dhFactors y) a + fw (dhFactors x) a := by
  simp only [dhFactors_mult, List.flatMap_cons, List.flatMap_nil, List.append_nil, fw_append]

/-- **A corrupt part of a product `M = y*x` of two atoms**: one of them is corrupt (also when
    `x = y`). -/
theorem dhPart_corrupt_mult {b : Bytes} {g : Bytes → Label} {M x y : Bytes} {trL : ExecTrace}
    (hM : ∀ a, fw (dhFactors M) a = fw (dhFactors y) a + fw (dhFactors x) a)
    (hx : dhFactors x = [(x, 1)]) (hy : dhFactors y = [(y, 1)])
    (h : (Label.dhPartB b g M).IsCorrupt trL) (hdef : DefaultDHPubAt b := by exact fun _ => rfl) :
    (g x).IsCorrupt trL ∨ (g y).IsCorrupt trL := by
  have hm : ∀ a, fw (dhFactors M) a = (if y = a then 1 else 0) + (if x = a then 1 else 0) :=
    fun a => by rw [hM, fw_atomic hx, fw_atomic hy]
  by_cases hxy : x = y
  · subst hxy
    exact .inl (dhPart_corrupt_pow h (a := x) (by rw [hm]; simp) (by rw [hm]; simp) (by rw [hm]; simp) hdef)
  · exact dhPart_corrupt_two h hxy (by rw [hm]; simp [hxy, Ne.symm hxy]) (by rw [hm]; simp [hxy, Ne.symm hxy]) hdef

theorem mkMult_atoms_ne_one {x y : Bytes} (hx : dhFactors x = [(x, 1)]) (hy : dhFactors y = [(y, 1)]) :
    mkMult [y, x] ≠ node "one" [] := by
  apply ne_one_of_fw (a := x)
  rw [fw_mkMult2, fw_atomic hx, fw_atomic hy]
  split <;> simp

end DefaultPub

section DefaultPubLabels

variable [Bytes.Def] [Bytes.Has AppF] [Bytes.Has Literal.BytesPart.Functor] [Bytes.Has Random.BytesPart.Functor]
variable [ExecTrace.Def] [ProofTrace.Def] [AppPreds] [AppRoles]
variable [Bytes.Invariants.Def] [Bytes.Invariants.Has App.invariants] [Bytes.Invariants.Lawful]

/-- The label of a power `b^e` is corrupt iff `b`'s and `e`'s part are. -/
theorem exp_corrupt_iff {tr : ProofTrace} {trL : ExecTrace} {b e : Bytes} :
    ((node "exp" [b, e]).label tr).IsCorrupt trL ↔
      (b.label tr).IsCorrupt trL ∧ (Label.dhPartB b (·.label tr) e).IsCorrupt trL := by
  rw [node_label, labelRule_exp, Label.isCorrupt_meet]

/-- **A power `b^x` of a publishable `b` and an atom `x` is publishable**, by the default public
    powers. -/
theorem exp_atom_publishable {tr : ProofTrace} {b x : Bytes} (hb : b.Publishable tr) (hxi : x.Invariant tr)
    (hx : dhFactors x = [(x, 1)]) (hdef : DefaultDHPubAt b := by exact fun _ => rfl) :
    (node "exp" [b, x]).Publishable tr :=
  ⟨exp_Invariant.2 ⟨hb.1, hxi⟩, exp_label_pub.2 ⟨hb.2, dhPart_atom_default _ hx _ hdef⟩⟩

/-- **A corrupt power `b^(y*x)` of two atoms**: one of them is corrupt. -/
theorem exp_mult_corrupt {tr : ProofTrace} {trL : ExecTrace} {b x y : Bytes} (hx : dhFactors x = [(x, 1)])
    (hy : dhFactors y = [(y, 1)]) (h : ((node "exp" [b, mkMult [y, x]]).label tr).IsCorrupt trL)
    (hdef : DefaultDHPubAt b := by exact fun _ => rfl) :
    (x.label tr).IsCorrupt trL ∨ (y.label tr).IsCorrupt trL :=
  dhPart_corrupt_mult (fw_mkMult2 y x) hx hy (exp_corrupt_iff.1 h).2 hdef

/-- **A power `b^(y*x)` (`M` a product of the atoms `y` and `x`) of two secret atoms is secret.** -/
theorem exp_mult_secret {tr : ProofTrace} {b M x y : Bytes}
    (hM : ∀ a, fw (dhFactors M) a = fw (dhFactors y) a + fw (dhFactors x) a)
    (hy : dhFactors y = [(y, 1)]) (hx : dhFactors x = [(x, 1)])
    (hsy : y.label tr = Label.secret) (hsx : x.label tr = Label.secret)
    (hdef : DefaultDHPubAt b := by exact fun _ => rfl) : (node "exp" [b, M]).label tr = Label.secret := by
  apply Label.ext
  intro trL
  apply propext
  refine ⟨fun h => ?_, fun h => (Label.not_isCorrupt_secret _ h).elim⟩
  rcases dhPart_corrupt_mult hM hx hy (exp_corrupt_iff.1 h).2 hdef with h' | h'
  · change (x.label tr).IsCorrupt trL at h'
    rw [hsx] at h'; exact h'
  · change (y.label tr).IsCorrupt trL at h'
    rw [hsy] at h'; exact h'

end DefaultPubLabels

section ExpCancel

variable [Bytes.Def] [Bytes.Has AppF]

/-- The three shapes of `X^l` for a normal `X` and an atom `l`. -/
theorem mkExp_atom_cases {X l : Bytes} (hX : DHC X) (hl : l.view? AppF = none) :
    (∃ b e0, X = node "exp" [b, e0] ∧ DHC e0 ∧ (∀ c e1, b.view? AppF ≠ some ⟨"exp", [c, e1]⟩) ∧
      b.view? AppF ≠ some ⟨"DH_neutral", []⟩ ∧ e0 ≠ node "one" [] ∧
      mkExp X l = (if mkMult [e0, l] = node "one" [] then b else node "exp" [b, mkMult [e0, l]])) ∨
    (X = node "DH_neutral" [] ∧ mkExp X l = X) ∨
    ((∀ c e1, X.view? AppF ≠ some ⟨"exp", [c, e1]⟩) ∧ X.view? AppF ≠ some ⟨"DH_neutral", []⟩ ∧
      mkExp X l = node "exp" [X, l]) := by
  unfold mkExp
  rw [if_neg (ne_one_of_view hl)]
  split
  · rename_i v hv
    have hxv := eq_node_of_view' hv
    split
    · rename_i hsym hargs
      right; left
      refine ⟨?_, rfl⟩
      rw [hxv, hsym, hargs]
    · rename_i b0 e0 hsym hargs
      left
      rw [hxv, hsym, hargs] at hX
      obtain ⟨hr, ha⟩ := DHC_node_iff.1 hX
      obtain ⟨hb1, hb2, he1⟩ := hr.2 b0 e0 rfl rfl
      exact ⟨b0, e0, by rw [hxv, hsym, hargs], ha e0 (by simp), hb1, hb2, he1, rfl⟩
    · rename_i hn1 hn2
      right; right
      refine ⟨fun c e1 h => ?_, fun h => ?_, rfl⟩
      · rw [hv] at h; cases h; exact hn2 c e1 rfl rfl
      · rw [hv] at h; cases h; exact hn1 rfl rfl
  · rename_i hv
    right; right
    exact ⟨fun c e1 h => (by rw [hv] at h; cases h), fun h => (by rw [hv] at h; cases h), rfl⟩

/-- `e0*l = l` gives `e0 = one`, for a normal `e0`. -/
theorem mult_eq_right {e0 l : Bytes} (he : DHC e0) (hl : l.view? AppF = none) (h : mkMult [e0, l] = l) :
    e0 = node "one" [] := by
  rw [← he.mcanon, ← mkMult_one]
  apply mkMult_eq_of_fw
  intro a
  have := congrArg (fun r => fw (dhFactors r) a) h
  simp only [fw_mkMult, List.flatMap_cons, List.flatMap_nil, List.append_nil, fw_append, fw_atom hl] at this ⊢
  rw [dhFactors_one]
  simp [fw] at this ⊢
  omega

/-- **Exponentiation by an atom is injective** on normal values: `X^l = Y^l` gives `X = Y`. -/
theorem mkExp_right_cancel {X Y l : Bytes} (hX : DHC X) (hY : DHC Y) (hl : l.view? AppF = none)
    (h : mkExp X l = mkExp Y l) : X = Y := by
  rcases mkExp_atom_cases hX hl with ⟨b, e0, rfl, he, hb1, hb2, hne, hx⟩ | ⟨rfl, hx⟩ | ⟨hx1, hx2, hx⟩ <;>
  rcases mkExp_atom_cases hY hl with ⟨b', e0', rfl, he', hb1', hb2', hne', hy⟩ | ⟨rfl, hy⟩ | ⟨hy1, hy2, hy⟩ <;>
  try rw [hx, hy] at h
  · by_cases c1 : mkMult [e0, l] = node "one" [] <;> by_cases c2 : mkMult [e0', l] = node "one" [] <;>
      simp only [c1, c2, ↓reduceIte] at h
    · subst h
      have := mkMult_cancel (c1.trans c2.symm)
      rw [he.mcanon, he'.mcanon] at this
      rw [this]
    · exact absurd (by rw [h, view_node]) (hb1 b' (mkMult [e0', l]))
    · exact absurd (by rw [← h, view_node]) (hb1' b (mkMult [e0, l]))
    · have h2 := (node_inj h).2
      simp only [List.cons.injEq, and_true] at h2
      obtain ⟨rfl, h2⟩ := h2
      have := mkMult_cancel h2
      rw [he.mcanon, he'.mcanon] at this
      rw [this]
  · by_cases c1 : mkMult [e0, l] = node "one" [] <;> simp only [c1, ↓reduceIte] at h
    · exact absurd (by rw [h, view_node]) hb2
    · exact absurd (node_inj h).1 (by decide)
  · by_cases c1 : mkMult [e0, l] = node "one" [] <;> simp only [c1, ↓reduceIte] at h
    · exact absurd (by rw [h, view_node]) (hb1 Y l)
    · have h2 := (node_inj h).2
      simp only [List.cons.injEq, and_true] at h2
      exact absurd (mult_eq_right he hl h2.2) hne
  · by_cases c2 : mkMult [e0', l] = node "one" [] <;> simp only [c2, ↓reduceIte] at h
    · exact absurd (by rw [← h, view_node]) hb2'
    · exact absurd (node_inj h).1 (by decide)
  · rfl
  · exact absurd (node_inj h).1 (by decide)
  · by_cases c2 : mkMult [e0', l] = node "one" [] <;> simp only [c2, ↓reduceIte] at h
    · exact absurd (by rw [← h, view_node]) (hb1' X l)
    · have h2 := (node_inj h).2
      simp only [List.cons.injEq, and_true] at h2
      exact absurd (mult_eq_right he' hl h2.2.symm) hne'
  · exact absurd (node_inj h).1 (by decide)
  · have h2 := (node_inj h).2
    simp only [List.cons.injEq, and_true] at h2
    exact h2

end ExpCancel

/-! ### Two exponents of atoms (D82)

  The Diffie-Hellman lemmas that the noise and WireGuard proofs used to copy: `(g^b)^a` for an
  atom base `g` (a public name) and atom exponents (fresh values), its equations and its label. -/

section DHAtoms

variable [Bytes.Def] [Bytes.Has AppF]

/-- A Diffie-Hellman atom: its own only factor, and not `one` (a fresh value, `DHAtom.of_view`). -/
def DHAtom (x : Bytes) : Prop := dhFactors x = [(x, 1)] ∧ x ≠ node "one" []

theorem DHAtom.of_view {x : Bytes} (h : x.view? AppF = none) : DHAtom x :=
  ⟨dhFactors_of_none h, ne_one_of_view h⟩

/-- `(g^b)^a = exp(g, b*a)` for an atom base and atom exponents. -/
theorem mkExp_mkExp_atoms {g a b : Bytes} (hg : g.view? AppF = none) (ha : DHAtom a) (hb : DHAtom b) :
    mkExp (mkExp g b) a = node "exp" [g, mkMult [b, a]] := by
  have hne : mkMult [b, a] ≠ node "one" [] := ne_one_of_fw (a := a) (by
    simp only [fw_mkMult, List.flatMap_cons, List.flatMap_nil, List.append_nil, fw_append, fw_atomic ha.1,
      fw_atomic hb.1]
    by_cases e : b = a <;> simp [e])
  rw [mkExp_atom hg hb.2, mkExp_exp ha.2 hne]

/-- `g^x = g^y` for an atom base and an atom `y`: `x = y`. -/
theorem mkExp_atom_inj {g x y : Bytes} (hg : g.view? AppF = none) (hy : DHAtom y) (h : mkExp g x = mkExp g y) :
    x = y := by
  rw [mkExp_atom hg hy.2] at h
  by_cases hx : x = node "one" []
  · subst hx
    unfold mkExp at h
    rw [if_pos rfl] at h
    rw [h, view_node] at hg
    cases hg
  · rw [mkExp_atom hg hx] at h
    have := (node_inj h).2
    simp only [List.cons.injEq, true_and, and_true] at this
    exact this

/-- **Two key materials of atoms are equal only with the same exponents**: `(g^a)^b = (g^c)^d`
    gives `{a, b} = {c, d}`. -/
theorem mkExp_mkExp_inj {g a b c d : Bytes} (hg : g.view? AppF = none) (ha : DHAtom a) (hb : DHAtom b)
    (hc : DHAtom c) (hd : DHAtom d) (h : mkExp (mkExp g a) b = mkExp (mkExp g c) d) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  rw [mkExp_mkExp_atoms hg hb ha, mkExp_mkExp_atoms hg hd hc] at h
  have hM := (node_inj h).2
  simp only [List.cons.injEq, true_and, and_true] at hM
  have fw2 : ∀ {p q : Bytes}, DHAtom p → DHAtom q → ∀ z,
      fw (dhFactors (mkMult [p, q])) z = (if p = z then 1 else 0) + (if q = z then 1 else 0) :=
    fun hp hq z => by
      simp only [fw_mkMult, List.flatMap_cons, List.flatMap_nil, List.append_nil, fw_append, fw_atomic hp.1,
        fw_atomic hq.1]
  have hf := congrArg (fun r => fw (dhFactors r) a) hM
  simp only [fw2 ha hb, fw2 hc hd] at hf
  have cancel : ∀ {p q : Bytes}, DHAtom p → DHAtom q → mkMult [p] = mkMult [q] → p = q :=
    fun hp hq h' => by rwa [mkMult_atom hp.1, mkMult_atom hq.1] at h'
  by_cases hac : c = a
  · subst hac
    rw [mkMult_comm c b, mkMult_comm c d] at hM
    exact .inl ⟨rfl, cancel hb hd (mkMult_cancel hM)⟩
  · by_cases had : d = a
    · subst had
      rw [mkMult_comm d b] at hM
      exact .inr ⟨rfl, cancel hb hc (mkMult_cancel hM)⟩
    · exfalso; revert hf; by_cases e1 : b = a <;> simp [hac, had, e1]

end DHAtoms

section DHAtomLabels

variable [Bytes.Def] [Bytes.Has AppF] [Bytes.Has Literal.BytesPart.Functor] [Bytes.Has Random.BytesPart.Functor]
variable [ExecTrace.Def] [ProofTrace.Def] [AppPreds] [AppRoles]
variable [Bytes.Invariants.Def] [Bytes.Invariants.Has App.invariants] [Bytes.Invariants.Lawful]

/-- **`(g^b)^a` is corrupt only if `a` or `b` is**, for an atom base and atom exponents, by the
    default public powers (D82). -/
theorem exp_exp_corrupt {tr : ProofTrace} {trL : ExecTrace} {g a b : Bytes} (hg : g.view? AppF = none)
    (ha : DHAtom a) (hb : DHAtom b) (h : ((mkExp (mkExp g b) a).label tr).IsCorrupt trL)
    (hdef : DefaultDHPubAt g := by exact fun _ => rfl) :
    (a.label tr).IsCorrupt trL ∨ (b.label tr).IsCorrupt trL := by
  rw [mkExp_mkExp_atoms hg ha hb] at h
  exact exp_mult_corrupt ha.1 hb.1 h hdef

/-- **`(g^b)^a` is corrupt once `a` or `b` is** (the converse of `exp_exp_corrupt`), for a corrupt
    base, by the default public powers (D82). -/
theorem exp_exp_corrupt_of {tr : ProofTrace} {trL : ExecTrace} {g a b : Bytes} (hg : g.view? AppF = none)
    (hgc : (g.label tr).IsCorrupt trL) (ha : DHAtom a) (hb : DHAtom b)
    (h : (a.label tr).IsCorrupt trL ∨ (b.label tr).IsCorrupt trL)
    (hdef : DefaultDHPubAt g := by exact fun _ => rfl) : ((mkExp (mkExp g b) a).label tr).IsCorrupt trL := by
  rw [mkExp_mkExp_atoms hg ha hb, exp_corrupt_iff]
  refine ⟨hgc, ?_⟩
  have hfw : ∀ z, fw (dhFactors (mkMult [b, a])) z = (if b = z then 1 else 0) + (if a = z then 1 else 0) :=
    fun z => by
      simp only [fw_mkMult, List.flatMap_cons, List.flatMap_nil, List.append_nil, fw_append, fw_atomic hb.1,
        fw_atomic ha.1]
  have pubAtom : ∀ {c : Bytes}, dhFactors c = [(c, 1)] → (AppPreds.dhPubB g c).IsCorrupt trL := fun {c} hc => by
    rw [hdef]
    show DefaultPub c
    refine ⟨c, fun z hz => ?_⟩
    rw [fw_atomic hc] at hz ⊢
    by_cases e : c = z
    · subst e; simp
    · simp [e] at hz
  rcases h with h | h
  · refine ⟨b, fun z hz => mem_dhAtoms_of_fw ?_, .inr (pubAtom hb.1), fun z _ hne => ?_⟩
    · rw [fw_atomic hb.1] at hz
      rw [hfw]
      by_cases e : b = z
      · subst e; by_cases e' : a = b <;> simp [e']
      · simp [e] at hz
    · rw [hfw, fw_atomic hb.1] at hne
      by_cases e : a = z
      · subst e; exact h
      · simp [e] at hne
  · refine ⟨a, fun z hz => mem_dhAtoms_of_fw ?_, .inr (pubAtom ha.1), fun z _ hne => ?_⟩
    · rw [fw_atomic ha.1] at hz
      rw [hfw]
      by_cases e : a = z
      · subst e; by_cases e' : b = a <;> simp [e']
      · simp [e] at hz
    · rw [hfw, fw_atomic ha.1] at hne
      by_cases e : b = z
      · subst e; exact h
      · simp [e] at hne

end DHAtomLabels

end Tamarin
