/-
  Bilinear pairing in proofs (design document §14 item 33, step 4; D153).

  The label rule of points is in `Labels.lean` (`AppPreds.ptPub`, `Label.ptPart`, `BPDropAt`): a
  protocol that declares public scalars gives a point `pmult(s, Q)` the label of `Q` and the part of
  `s` (corrupt iff, for a public scalar `f` of `Q`, the atoms in which `s` and `f` differ are), as a
  power `b^e` has `b`'s label and the part of `e` (D69). A pairing `em(P, Q)^e` is a power, with the
  protocol's public powers (`dhPub`).

  This module has what proofs of bilinear lemmas use:
  * the default choice for points on public base points (`DefaultPub`: one atom of exponent `±1`, as
    when every point `pmult(~x, 'P')` is sent) and for pairings (`DefaultPub2`: a product of two such
    scalars, the pairing of two public points), with their closures (`DHDrop`, `BPDrop`);
  * a pairing power of three secret atoms is secret (`dhPart_corrupt_three`, Joux's key
    `em(pmult(~b, 'P'), pmult(~c, 'P'))^~a`);
  * values of `pmult` and `em`, and their invariants;
  * multiset unions of normal forms in signatures with Diffie-Hellman and bilinear pairing are good
    (`normal_ugood_bp`, as `normal_ugood` without Diffie-Hellman), for lemmas that bind variables
    below a union (`SessionKey(A, B + C, k)`).
-/
import TamarinDyLean.ProtocolProofs.DHNormal
import TamarinDyLean.ProtocolProofs.Multiset

namespace Tamarin

open Semantics

open DY

/-! ## Unions of normal forms with Diffie-Hellman and bilinear pairing -/

section Good

variable [Bytes.Def] [Bytes.Has AppF] [Bytes.Has Literal.BytesPart.Functor] [Bytes.Has Random.BytesPart.Functor]

/-- The atoms of a good value are good (they are below products and inverses). -/
theorem UGood.atoms : ∀ (b : Bytes), UGood b → ∀ y ∈ dhAtoms b, UGood y := by
  apply app_induction (fun b => UGood b → ∀ y ∈ dhAtoms b, UGood y)
  · intro b hv hb y hy
    rw [dhAtoms_of_none hv, List.mem_singleton] at hy
    subst hy; exact hb
  · intro v ih hb y hy
    have hn : BytesView.pack v = node v.sym v.args := rfl
    rw [hn] at hb hy
    rcases mem_dhAtoms_node hy with h | ⟨-, a, ha, hya⟩
    · rw [h]; exact hb
    · exact ih a ha (hb.args a ha) y hya

theorem UGood.one : UGood (node "one" []) := .app "one" [] (by decide) (by simp)

theorem UGood.dhOfFactors {fs : List (Bytes × Int)} (h : ∀ p ∈ fs, UGood p.1) : UGood (Tamarin.dhOfFactors fs) :=
  dhOfFactors_ind UGood h UGood.one (fun xs hx => .app "mult" xs (by decide) hx)
    (fun x hx => .app "inv" [x] (by decide) (by simpa using hx))

theorem UGood.mkMult {args : List Bytes} (h : ∀ a ∈ args, UGood a) : UGood (Tamarin.mkMult args) := by
  unfold Tamarin.mkMult
  exact UGood.dhOfFactors fun p hp => by
    obtain ⟨a, ha, hpa, -⟩ := mem_collect_mult hp
    exact UGood.atoms a (h a ha) _ hpa

theorem UGood.mkInv {x : Bytes} (h : UGood x) : UGood (Tamarin.mkInv x) := by
  unfold Tamarin.mkInv
  exact UGood.dhOfFactors fun p hp => UGood.atoms x h _ (mem_collect_inv hp).1

theorem UGood.mkExp {x e : Bytes} (hx : UGood x) (he : UGood e) : UGood (Tamarin.mkExp x e) := by
  rcases mkExp_cases x e with h | ⟨b, e0, rfl, h | h⟩ | h
  · rw [h]; exact hx
  · rw [h]; exact hx.args b (by simp)
  · rw [h]
    refine .app "exp" _ (by decide) fun a ha => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · exact hx.args a (by simp)
    · exact UGood.mkMult fun c hc => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl
        · exact hx.args c (by simp)
        · exact he
  · rw [h]
    refine .app "exp" _ (by decide) fun a ha => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · exact hx
    · exact he

theorem UGood.bpSplit {p : Bytes} (h : UGood p) : UGood (Tamarin.bpSplit p).1 ∧ UGood (Tamarin.bpSplit p).2 := by
  unfold Tamarin.bpSplit
  split
  · next v hv =>
    split
    · next s q hs ha =>
      have hb := eq_node_of_view hv
      rw [hs, ha] at hb
      rw [hb] at h
      exact ⟨h.args s (by simp), h.args q (by simp)⟩
    · exact ⟨UGood.one, h⟩
  · exact ⟨UGood.one, h⟩

theorem UGood.mkPMult {s p : Bytes} (hs : UGood s) (hp : UGood p) : UGood (Tamarin.mkPMult s p) := by
  have h := UGood.bpSplit hp
  unfold Tamarin.mkPMult
  rcases hsp : Tamarin.bpSplit p with ⟨t, q⟩
  rw [hsp] at h
  simp only
  have hst : UGood (Tamarin.mkMult [s, t]) := UGood.mkMult fun a ha => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · exact hs
    · exact h.1
  split
  · exact h.2
  · refine .app "pmult" _ (by decide) fun a ha => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · exact hst
    · exact h.2

theorem UGood.mkEm {p q : Bytes} (hp : UGood p) (hq : UGood q) : UGood (Tamarin.mkEm p q) := by
  have h1 := UGood.bpSplit hp
  have h2 := UGood.bpSplit hq
  unfold Tamarin.mkEm
  rcases e1 : Tamarin.bpSplit p with ⟨s, p0⟩
  rcases e2 : Tamarin.bpSplit q with ⟨t, q0⟩
  rw [e1] at h1
  rw [e2] at h2
  simp only
  apply UGood.mkExp
  · split
    · exact .app "em" _ (by decide) fun a ha => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl
        · exact h1.2
        · exact h2.2
    · exact .app "em" _ (by decide) fun a ha => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl
        · exact h2.2
        · exact h1.2
  · exact UGood.mkMult fun a ha => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl
      · exact h1.1
      · exact h2.1

/-- **Normal forms are good** (`normal_ugood`) also with Diffie-Hellman and bilinear pairing: products,
    inverses, powers, points and pairings are built from (parts of) good values and are not unions. -/
theorem normal_ugood_bp (hd : BytesDisjoint) {sig : Signature} (hms : sig.multiset = true)
    (hxor : sig.xor = false)
    (hU : ∀ n, sig.hasSym "union" n = true → 2 ≤ n) (hrhs : sig.rules.all (fun r => rhsSimple r.rhs) = true)
    {b : Bytes} (h : IsNormal sig b) (hac : sig.ac = [] := by rfl) : UGood b := by
  induction h with
  | pub b hb => exact .atom b (view_none_of_pub hd hb)
  | fresh b hb => exact .atom b (view_none_of_fresh hd hb)
  | app f args hs _ ih =>
    unfold Tamarin.app
    by_cases hu : f = "union"
    · subst hu
      simp only [hms, decide_true, Bool.and_self, ↓reduceIte]
      have h2 := hU _ hs
      have hflat : ∀ y ∈ args.flatMap unionArgs, UGood y ∧ unionArgs y = [y] := by
        intro y hy
        obtain ⟨a, ha, hya⟩ := List.mem_flatMap.1 hy
        exact (ih a ha).unionArgs_elems y hya
      have hlen : 2 ≤ (args.flatMap unionArgs).length := by
        refine Nat.le_trans h2 (length_flatMap_ge fun a ha => ?_)
        rcases (ih a ha).unionArgs_cases with he | ⟨hl, -⟩
        · rw [he]; simp
        · omega
      unfold mkUnion
      split
      · next x hx =>
        have := congrArg List.length hx
        rw [List.length_mergeSort, List.length_singleton] at this
        omega
      · next xs hxs =>
        refine .union _ (by rw [List.length_mergeSort]; exact hlen) (fun a ha => ?_) (fun a ha => ?_)
        · exact (hflat a ((List.mergeSort_perm _ _).subset ha)).1
        · exact (hflat a ((List.mergeSort_perm _ _).subset ha)).2
    · have hu' : (sig.multiset && decide (f = "union")) = false := by simp [hu]
      simp only [hu', Bool.false_eq_true, ↓reduceIte]
      by_cases hdh : (sig.dh && Signature.dhSyms.contains f) = true
      · simp only [hdh, ↓reduceIte]
        unfold dhApp
        split
        · exact UGood.mkMult ih
        · exact UGood.mkInv (ih _ (by simp))
        · exact UGood.mkExp (ih _ (by simp)) (ih _ (by simp))
        · exact .app _ _ hu ih
      simp only [hdh, Bool.false_eq_true, ↓reduceIte]
      by_cases hbp : (sig.dh && sig.bp && Signature.bpSyms.contains f) = true
      · simp only [hbp, ↓reduceIte]
        unfold bpApp
        split
        · exact UGood.mkPMult (ih _ (by simp)) (ih _ (by simp))
        · exact UGood.mkEm (ih _ (by simp)) (ih _ (by simp))
        · exact .app _ _ hu ih
      simp only [hbp, Bool.false_eq_true, ↓reduceIte, hxor, Bool.false_and]
      cases hfs : sig.rules.findSome? (fun r => r.rewrite? f args) with
      | none => simp only [Signature.acSym?, hac, List.find?_nil]; exact .app f args hu ih
      | some b0 =>
        simp only
        obtain ⟨r, hr, hrw⟩ := List.exists_of_findSome?_eq_some hfs
        have hsimple : rhsSimple r.rhs = true := List.all_eq_true.1 hrhs r hr
        unfold Equation.rewrite? at hrw
        split at hrw
        · next g ps hlhs =>
          split at hrw
          · obtain ⟨sb, hm, rfl⟩ := Option.map_eq_some_iff.1 hrw
            have hgood := matchEquationTerms_good_aux ps (fun p _ => matchEquationTerm_good p) args ih hm (by simp)
            unfold rhsSimple at hsimple
            split at hsimple
            · next n hrhs' =>
              rw [hrhs']
              simp only [instEquationTerm]
              cases hl : sb.lookup n with
              | none => exact .app "⊥" [] (by decide) (by simp)
              | some v => exact hgood (n, v) (lookup_mem hl)
            · next g' hrhs' =>
              rw [hrhs']
              simp only [instEquationTerm, instEquationTerms]
              exact .app g' [] (by simpa using hsimple) (by simp)
            · cases hsimple
          · cases hrw
        · cases hrw

end Good

/-! ## Default public scalars and powers of bilinear pairing -/

section Default

variable [Bytes.Def] [Bytes.Has AppF]

/-- The products of two default public scalars (D153): at most two atoms, each of exponent `±1`
    (counted with multiplicity), as the pairing `em(pmult(x, P), pmult(y, Q)) = em(P, Q)^(x*y)` of two
    public points. -/
def DefaultPub2 (f : Bytes) : Prop :=
  ∃ f1 f2, DefaultPub f1 ∧ DefaultPub f2 ∧ ∀ a, fw (dhFactors f) a = fw (dhFactors f1) a + fw (dhFactors f2) a

theorem defaultPub_trivial {f : Bytes} (h : ∀ a, fw (dhFactors f) a = 0) : DefaultPub f :=
  ⟨f, fun a ha => absurd (h a) ha⟩

/-- Dropping atoms from a default public scalar keeps it public. -/
theorem defaultPub_drop {f f' : Bytes} (hf : DefaultPub f)
    (hd : ∀ a, fw (dhFactors f') a ≠ fw (dhFactors f) a → fw (dhFactors f') a = 0) : DefaultPub f' := by
  obtain ⟨z, hz⟩ := hf
  refine ⟨z, fun a ha => ?_⟩
  by_cases he : fw (dhFactors f') a = fw (dhFactors f) a
  · rw [he] at ha ⊢; exact hz a ha
  · exact absurd (hd a he) ha

/-- Dropping atoms from a product of two default public scalars keeps it one. -/
theorem defaultPub2_drop {f f' : Bytes} (hf : DefaultPub2 f)
    (hd : ∀ a, fw (dhFactors f') a ≠ fw (dhFactors f) a → fw (dhFactors f') a = 0) : DefaultPub2 f' := by
  obtain ⟨f1, f2, h1, h2, hs⟩ := hf
  -- keep the atoms of `f'`
  let q : Bytes → Bool := fun a => fw (dhFactors f') a != 0
  let g1 := dhOfFactors ((dhFactors f1).filter (fun p => q p.1))
  let g2 := dhOfFactors ((dhFactors f2).filter (fun p => q p.1))
  have hg1 : ∀ a, fw (dhFactors g1) a = if q a then fw (dhFactors f1) a else 0 := fun a => by
    rw [fw_dhOfFactors (fun p hp => dhFactors_atomic _ p (List.mem_filter.1 hp).1), fw_filter_fst]
  have hg2 : ∀ a, fw (dhFactors g2) a = if q a then fw (dhFactors f2) a else 0 := fun a => by
    rw [fw_dhOfFactors (fun p hp => dhFactors_atomic _ p (List.mem_filter.1 hp).1), fw_filter_fst]
  refine ⟨g1, g2, defaultPub_drop h1 fun a ha => ?_, defaultPub_drop h2 fun a ha => ?_, fun a => ?_⟩
  · rw [hg1] at ha ⊢; split at ha <;> simp_all
  · rw [hg2] at ha ⊢; split at ha <;> simp_all
  · rw [hg1, hg2]
    by_cases hqa : q a = true
    · rw [if_pos hqa, if_pos hqa]
      have : fw (dhFactors f') a ≠ 0 := by simpa [q] using hqa
      have he : fw (dhFactors f') a = fw (dhFactors f) a :=
        Classical.byContradiction fun hne => this (hd a hne)
      rw [he, hs]
    · rw [if_neg hqa, if_neg hqa]
      simpa [q] using hqa

/-- The product of two default public scalars (or of known ones) is a product of two. -/
theorem defaultPub2_mul {f1 f2 : Bytes} (h1 : (∀ a, fw (dhFactors f1) a = 0) ∨ DefaultPub f1)
    (h2 : (∀ a, fw (dhFactors f2) a = 0) ∨ DefaultPub f2) : DefaultPub2 (mkMult [f1, f2]) :=
  ⟨f1, f2, h1.elim defaultPub_trivial id, h2.elim defaultPub_trivial id, fun a => by
    simp only [fw_mkMult, List.flatMap_cons, List.flatMap_nil, List.append_nil, fw_append]⟩

/-- A default public scalar is a product of two (the second without atoms). -/
theorem defaultPub2_of_defaultPub {f : Bytes} (h : DefaultPub f) : DefaultPub2 f :=
  ⟨f, node "one" [], h, defaultPub_trivial fun a => by rw [dhFactors_one]; rfl,
    fun a => by rw [dhFactors_one]; simp [fw]⟩

/-- **The exponents of a product of two default public scalars at three atoms**: at an atom of
    exponent `n`, the exponents add up to at most `2`, and an atom of nonzero exponent is one of the
    two atoms `z1`, `z2`. -/
theorem defaultPub2_bound {f : Bytes} (h : DefaultPub2 f) :
    ∃ z1 z2, ∀ a, fw (dhFactors f) a ≤ 2 ∧ (fw (dhFactors f) a ≠ 0 → a = z1 ∨ a = z2) ∧
      (fw (dhFactors f) a = 2 → a = z1 ∧ a = z2) := by
  obtain ⟨f1, f2, ⟨z1, hz1⟩, ⟨z2, hz2⟩, hs⟩ := h
  refine ⟨z1, z2, fun a => ?_⟩
  rw [hs]
  have b1 : fw (dhFactors f1) a = 0 ∨ (a = z1 ∧ (fw (dhFactors f1) a = 1 ∨ fw (dhFactors f1) a = -1)) := by
    by_cases h : fw (dhFactors f1) a = 0
    · exact .inl h
    · exact .inr (hz1 a h)
  have b2 : fw (dhFactors f2) a = 0 ∨ (a = z2 ∧ (fw (dhFactors f2) a = 1 ∨ fw (dhFactors f2) a = -1)) := by
    by_cases h : fw (dhFactors f2) a = 0
    · exact .inl h
    · exact .inr (hz2 a h)
  refine ⟨?_, fun hne => ?_, fun h2 => ?_⟩
  · rcases b1 with h1 | ⟨-, h1 | h1⟩ <;> rcases b2 with h2 | ⟨-, h2 | h2⟩ <;> omega
  · rcases b1 with h1 | ⟨e1, -⟩
    · rcases b2 with h2 | ⟨e2, -⟩
      · exact absurd (by omega) hne
      · exact .inr e2
    · exact .inl e1
  · rcases b1 with h1 | ⟨e1, h1 | h1⟩ <;> rcases b2 with h2 | ⟨e2, h2 | h2⟩
    all_goals first | omega | exact ⟨e1, e2⟩

end Default

section DefaultLabels

variable [Bytes.Def] [Bytes.Has AppF] [Bytes.Has Literal.BytesPart.Functor] [Bytes.Has Random.BytesPart.Functor]
variable [ExecTrace.Def] [ProofTrace.Def] [AppPreds] [AppRoles]
variable [Bytes.Invariants.Def] [Bytes.Invariants.Has App.invariants] [Bytes.Invariants.Lawful]

/-- The protocol's public powers are the products of two default public scalars (D153). -/
def DefaultBPDHPub : Prop := ∀ f, AppPreds.dhPub f = Label.ofProp (DefaultPub2 f)

/-- The protocol's public scalars are the default ones, for every base point (D153). -/
def DefaultBPPtPub : Prop := AppPreds.ptPub = some (fun _ f => Label.ofProp (DefaultPub f))

/-- The products of two default public scalars are closed under dropping atoms (`DHDrop`). -/
theorem dhDropAt_default2 (hdef : DefaultBPDHPub) (tr : ProofTrace)
    (hB : DHBaseUnaware := by exact fun _ _ => rfl) : DHDropAt tr := by
  intro b f f' hf hd
  right
  rw [hB, hdef] at hf ⊢
  exact defaultPub2_drop hf fun a ha => (hd a ha).1

/-- The default public scalars and their products are closed (`BPDrop`). -/
theorem bpDropAt_default (hpt : DefaultBPPtPub) (hdef : DefaultBPDHPub) (tr : ProofTrace)
    (hB : DHBaseUnaware := by exact fun _ _ => rfl) : BPDropAt tr := by
  intro P hP
  rw [hpt] at hP
  cases hP
  refine ⟨fun q f f' hf hd => .inr (defaultPub_drop hf fun a ha => (hd a ha).1), fun p q f1 f2 h1 h2 => .inr ?_⟩
  rw [hB, hdef]
  exact defaultPub2_mul h1 h2

/-- **A power of three secret atoms is secret** for the public powers `DefaultPub2`: if the part of `e`
    (with `e = x*y*z`) is corrupt, so is one of the atoms. Joux's key
    `em(pmult(~b, 'P'), pmult(~c, 'P'))^~a = em('P', 'P')^(~a*~b*~c)`: the attacker pairs two public
    points, and needs the third scalar. -/
theorem dhPart_corrupt_three (hdef : DefaultBPDHPub) {b : Bytes} {g : Bytes → Label} {e x y z : Bytes}
    {trL : ExecTrace}
    (he : ∀ a, fw (dhFactors e) a = fw (dhFactors x) a + fw (dhFactors y) a + fw (dhFactors z) a)
    (hx : dhFactors x = [(x, 1)]) (hy : dhFactors y = [(y, 1)]) (hz : dhFactors z = [(z, 1)])
    (h : (Label.dhPartB b g e).IsCorrupt trL) (hB : DHBaseUnaware := by exact fun _ _ => rfl) :
    (g x).IsCorrupt trL ∨ (g y).IsCorrupt trL ∨ (g z).IsCorrupt trL := by
  obtain ⟨f, -, hfp, hfr⟩ := h
  have hE : ∀ a, fw (dhFactors e) a = (if x = a then 1 else 0) + (if y = a then 1 else 0) + (if z = a then 1 else 0) :=
    fun a => by rw [he, fw_atomic hx, fw_atomic hy, fw_atomic hz]
  -- unless one of the atoms is corrupt, `f` has the exponents of `e` at the three atoms
  refine Classical.byContradiction fun hno => ?_
  simp only [not_or] at hno
  obtain ⟨nx, ny, nz⟩ := hno
  have hpos : ∀ a, a = x ∨ a = y ∨ a = z → fw (dhFactors e) a ≠ 0 := by
    intro a ha
    rw [hE]
    by_cases h1 : x = a <;> by_cases h2 : y = a <;> by_cases h3 : z = a <;>
      simp only [h1, h2, h3, ↓reduceIte] <;> first | omega | (rcases ha with rfl | rfl | rfl <;> simp_all)
  have heq : ∀ a, a = x ∨ a = y ∨ a = z → fw (dhFactors f) a = fw (dhFactors e) a := by
    intro a ha
    have hne := hpos a ha
    refine Classical.byContradiction fun hd => ?_
    have hc := hfr a (mem_dhAtoms_of_fw hne) (Ne.symm hd)
    rcases ha with rfl | rfl | rfl
    · exact nx hc
    · exact ny hc
    · exact nz hc
  rcases hfp with ht | hp
  · exact hpos x (.inl rfl) (by rw [← heq x (.inl rfl), ht])
  · rw [hB, hdef] at hp
    obtain ⟨z1, z2, hb⟩ := defaultPub2_bound hp
    have fx := heq x (.inl rfl)
    have fy := heq y (.inr (.inl rfl))
    have fz := heq z (.inr (.inr rfl))
    rw [hE] at fx fy fz
    obtain ⟨bx2, bx, bx'⟩ := hb x
    obtain ⟨by2, by', by''⟩ := hb y
    obtain ⟨bz2, bz, bz'⟩ := hb z
    by_cases hxy : x = y
    · subst hxy
      by_cases hxz : x = z
      · subst hxz; simp only [eq_self_iff_true, ↓reduceIte] at fx; omega
      · simp only [eq_self_iff_true, ↓reduceIte, hxz, Ne.symm hxz] at fx fz
        obtain ⟨e1, e2⟩ := bx' (by omega)
        rcases bz (by omega) with h | h
        · exact hxz (e1.trans h.symm)
        · exact hxz (e2.trans h.symm)
    · by_cases hxz : x = z
      · subst hxz
        simp only [eq_self_iff_true, ↓reduceIte, hxy, Ne.symm hxy] at fx fy
        obtain ⟨e1, e2⟩ := bx' (by omega)
        rcases by' (by omega) with h | h
        · exact hxy (e1.trans h.symm)
        · exact hxy (e2.trans h.symm)
      · by_cases hyz : y = z
        · subst hyz
          simp only [eq_self_iff_true, ↓reduceIte, hxy, Ne.symm hxy] at fx fy
          obtain ⟨e1, e2⟩ := by'' (by omega)
          rcases bx (by omega) with h | h
          · exact hxy (h.trans e1.symm)
          · exact hxy (h.trans e2.symm)
        · simp only [eq_self_iff_true, ↓reduceIte, hxy, hxz, hyz, Ne.symm hxy, Ne.symm hxz, Ne.symm hyz] at fx fy fz
          rcases bx (by omega) with h1 | h1 <;> rcases by' (by omega) with h2 | h2 <;>
            rcases bz (by omega) with h3 | h3
          all_goals first
            | exact hxy (h1.trans h2.symm)
            | exact hxz (h1.trans h3.symm)
            | exact hyz (h2.trans h3.symm)

/-- A pairing power `em(P, Q)^(x*y*z)` of three secret atoms, with public base points, is secret. -/
theorem exp_three_secret (hdef : DefaultBPDHPub) {tr : ProofTrace} {b M x y z : Bytes}
    (hM : ∀ a, fw (dhFactors M) a = fw (dhFactors x) a + fw (dhFactors y) a + fw (dhFactors z) a)
    (hx : dhFactors x = [(x, 1)]) (hy : dhFactors y = [(y, 1)]) (hz : dhFactors z = [(z, 1)])
    (hsx : x.label tr = Label.secret) (hsy : y.label tr = Label.secret) (hsz : z.label tr = Label.secret)
    (hB : DHBaseUnaware := by exact fun _ _ => rfl) :
    (node "exp" [b, M]).label tr = Label.secret := by
  apply Label.ext
  intro trL
  apply propext
  refine ⟨fun h => ?_, fun h => (Label.not_isCorrupt_secret _ h).elim⟩
  rcases dhPart_corrupt_three hdef hM hx hy hz (exp_corrupt_iff.1 h).2 hB with h' | h' | h'
  · change (x.label tr).IsCorrupt trL at h'
    rw [hsx] at h'; exact h'
  · change (y.label tr).IsCorrupt trL at h'
    rw [hsy] at h'; exact h'
  · change (z.label tr).IsCorrupt trL at h'
    rw [hsz] at h'; exact h'

/-- **A multiple of an atom of a publishable base point is publishable**, with the default public
    scalars: `pmult(~x, 'P')`. -/
theorem pmult_atom_publishable (hpt : DefaultBPPtPub) {tr : ProofTrace} {x q : Bytes} (hq : q.Publishable tr)
    (hxi : x.Invariant tr) (hx : dhFactors x = [(x, 1)]) : (node "pmult" [x, q]).Publishable tr := by
  refine ⟨pmult_Invariant.2 ⟨hxi, hq.1⟩, ?_⟩
  rw [pmult_label, pmultLabel_some hpt, Label.meet_canFlow]
  refine ⟨hq.2, fun trL _ _ => ⟨x, fun a ha => mem_dhAtoms_of_fw ha, .inr ?_, fun a _ hne => absurd rfl hne⟩⟩
  show DefaultPub x
  refine ⟨x, fun a ha => ?_⟩
  rw [fw_atomic hx] at ha ⊢
  by_cases h : x = a
  · subst h; simp
  · simp [h] at ha

/-- The parts of a point have the invariant. -/
theorem bpSplit_Invariant {tr : ProofTrace} {p : Bytes} (h : p.Invariant tr) :
    (bpSplit p).1.Invariant tr ∧ (bpSplit p).2.Invariant tr := by
  have honei : (node "one" []).Invariant tr := (node_publishable (f := "one") (args := []) (by simp)).1
  unfold bpSplit
  split
  · next v hv =>
    split
    · next s q hs ha =>
      have hb := eq_node_of_view hv
      rw [hs, ha] at hb
      rw [hb] at h
      exact pmult_Invariant.1 h
    · exact ⟨honei, h⟩
  · exact ⟨honei, h⟩

/-- A pairing of values with the invariant has it. -/
theorem mkEm_Invariant {tr : ProofTrace} {p q : Bytes} (hp : p.Invariant tr) (hq : q.Invariant tr) :
    (mkEm p q).Invariant tr := by
  have h1 := bpSplit_Invariant hp
  have h2 := bpSplit_Invariant hq
  unfold mkEm
  rcases e1 : bpSplit p with ⟨s, p0⟩
  rcases e2 : bpSplit q with ⟨t, q0⟩
  rw [e1] at h1
  rw [e2] at h2
  simp only
  apply mkExp_Invariant
  · split
    · exact (node_Invariant _ _ _).2 ⟨fun a ha => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl
        · exact h1.2
        · exact h2.2, by rw [shape_em]; trivial⟩
    · exact (node_Invariant _ _ _).2 ⟨fun a ha => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl
        · exact h2.2
        · exact h1.2, by rw [shape_em]; trivial⟩
  · exact mkMult_Invariant fun a ha => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl
      · exact h1.1
      · exact h2.1

end DefaultLabels

/-! ## Base-aware public powers of pairings (D210)

  The label of a power `b^e` reads the public powers of its base (`AppPreds.dhPubB b`). For a pairing
  base `em(p, q)`, the attacker knows the powers `em(p, q)^(f1*f2)` for public scalars `f1` of `p`
  and `f2` of `q` (it pairs `pmult(f1, p)` with `pmult(f2, q)`), and what it gets from them by known
  scalars. `bpPowB P D` gives a pairing base these products (`prodPub`) and every other base `b` the
  powers `D b`. Its closures `DHDropAt` and `BPDropAt` hold when the public scalars `P` are closed
  under dropping atoms (`PDown`; true of single atoms, `condPub`) and `D` under dropping known atoms.
  Then `em(hp(A), hp(B))^msk` is corrupt only if `msk` is or a public scalar of `hp(A)` or `hp(B)` has
  atoms (`dhPartB_em_atom`), while `em(hp(C), hp(D))^msk` is public once `pmult(msk, hp(D))` is. -/

section BasePowers

variable [Bytes.Def] [Bytes.Has AppF] [ExecTrace.Def]

/-- The base points of a pairing base `em(p, q)`. -/
def emArgs? (b : Bytes) : Option (Bytes × Bytes) :=
  match b.view? AppF with
  | some ⟨"em", [p, q]⟩ => some (p, q)
  | _ => none

theorem emArgs?_node (p q : Bytes) : emArgs? (node "em" [p, q]) = some (p, q) := by
  simp [emArgs?, node_view]

/-- The products `f = f1*f2` of a public scalar `f1` of `p` and a public scalar `f2` of `q` (or
    scalars without atoms). -/
def prodPub (P : Bytes → Bytes → Label) (p q f : Bytes) : Label where
  IsCorrupt tr := ∃ f1 f2, ((∀ a, fw (dhFactors f1) a = 0) ∨ (P p f1).IsCorrupt tr) ∧
    ((∀ a, fw (dhFactors f2) a = 0) ∨ (P q f2).IsCorrupt tr) ∧
    ∀ a, fw (dhFactors f) a = fw (dhFactors f1) a + fw (dhFactors f2) a
  isCorrupt_mono t1 t2 hle := fun ⟨f1, f2, h1, h2, h⟩ =>
    ⟨f1, f2, h1.imp id ((P p f1).isCorrupt_mono t1 t2 hle), h2.imp id ((P q f2).isCorrupt_mono t1 t2 hle), h⟩

/-- **Base-aware public powers for bilinear pairing** (D210): a pairing base `em(p, q)` has the
    products of public scalars of `p` and of `q` (`prodPub P`, with `P` the protocol's `ptPub`); every
    other base `b` has `D b`. A protocol declares `dhPubB := bpPowB P D`, or joins its own powers. -/
def bpPowB (P : Bytes → Bytes → Label) (D : Bytes → Bytes → Label) (b f : Bytes) : Label :=
  match emArgs? b with
  | some (p, q) => prodPub P p q f
  | none => D b f

theorem bpPowB_of_some {P D : Bytes → Bytes → Label} {b p q : Bytes} (h : emArgs? b = some (p, q)) (f : Bytes) :
    bpPowB P D b f = prodPub P p q f := by
  unfold bpPowB; rw [h]

theorem bpPowB_of_none {P D : Bytes → Bytes → Label} {b : Bytes} (h : emArgs? b = none) (f : Bytes) :
    bpPowB P D b f = D b f := by
  unfold bpPowB; rw [h]

theorem bpPowB_em (P D : Bytes → Bytes → Label) (p q f : Bytes) :
    bpPowB P D (node "em" [p, q]) f = prodPub P p q f :=
  bpPowB_of_some (emArgs?_node p q) f

/-- Public scalars closed under dropping atoms: true of single atoms (`condPub`). -/
def PDown (P : Bytes → Bytes → Label) : Prop :=
  ∀ p f f' (tr : ExecTrace), (P p f).IsCorrupt tr →
    (∀ a, fw (dhFactors f') a ≠ fw (dhFactors f) a → fw (dhFactors f') a = 0) →
    (∀ a, fw (dhFactors f') a = 0) ∨ (P p f').IsCorrupt tr

/-- The public scalars of one atom of exponent `±1` (`DefaultPub`) of a base point `q` once `C q` is
    corrupt: e.g. `C 'P'` always (every party sends `pmult(~x, 'P')`), `C (hp(A))` once `LtkRev(A)` is
    logged (the key `pmult(msk, hp(A))` was revealed). -/
def condPub (C : Bytes → Label) (q f : Bytes) : Label where
  IsCorrupt tr := DefaultPub f ∧ (C q).IsCorrupt tr
  isCorrupt_mono t1 t2 hle := fun ⟨hf, hc⟩ => ⟨hf, (C q).isCorrupt_mono t1 t2 hle hc⟩

theorem condPub_down (C : Bytes → Label) : PDown (condPub C) :=
  fun _ _ _ _ ⟨hf, hc⟩ hd => .inr ⟨defaultPub_drop hf hd, hc⟩

/-- Dropping atoms from a product of public scalars leaves one. -/
theorem prodPub_drop {P : Bytes → Bytes → Label} (hP : PDown P) {p q f f' : Bytes} {tr : ExecTrace}
    (hf : (prodPub P p q f).IsCorrupt tr)
    (hd : ∀ a, fw (dhFactors f') a ≠ fw (dhFactors f) a → fw (dhFactors f') a = 0) :
    (prodPub P p q f').IsCorrupt tr := by
  obtain ⟨f1, f2, h1, h2, hs⟩ := hf
  let qq : Bytes → Bool := fun a => fw (dhFactors f') a != 0
  let g1 := dhOfFactors ((dhFactors f1).filter (fun c => qq c.1))
  let g2 := dhOfFactors ((dhFactors f2).filter (fun c => qq c.1))
  have hg1 : ∀ a, fw (dhFactors g1) a = if qq a then fw (dhFactors f1) a else 0 := fun a => by
    rw [fw_dhOfFactors (fun c hc => dhFactors_atomic _ c (List.mem_filter.1 hc).1), fw_filter_fst]
  have hg2 : ∀ a, fw (dhFactors g2) a = if qq a then fw (dhFactors f2) a else 0 := fun a => by
    rw [fw_dhOfFactors (fun c hc => dhFactors_atomic _ c (List.mem_filter.1 hc).1), fw_filter_fst]
  refine ⟨g1, g2, ?_, ?_, fun a => ?_⟩
  · rcases h1 with hz | hp
    · left; intro a; rw [hg1, hz]; split <;> rfl
    · exact hP p f1 g1 tr hp fun a ha => by rw [hg1] at ha ⊢; split at ha <;> simp_all
  · rcases h2 with hz | hp
    · left; intro a; rw [hg2, hz]; split <;> rfl
    · exact hP q f2 g2 tr hp fun a ha => by rw [hg2] at ha ⊢; split at ha <;> simp_all
  · rw [hg1, hg2]
    by_cases hqa : qq a = true
    · rw [if_pos hqa, if_pos hqa]
      have : fw (dhFactors f') a ≠ 0 := by simpa [qq] using hqa
      have he : fw (dhFactors f') a = fw (dhFactors f) a :=
        Classical.byContradiction fun hne => this (hd a hne)
      rw [he, hs]
    · rw [if_neg hqa, if_neg hqa]
      simpa [qq] using hqa

/-- An exponent of two atom occurrences `x*y` is no default public scalar (one atom of exponent `±1`). -/
theorem not_defaultPub_two {f M x y : Bytes}
    (hM : ∀ a, fw (dhFactors M) a = fw (dhFactors x) a + fw (dhFactors y) a)
    (hx : dhFactors x = [(x, 1)]) (hy : dhFactors y = [(y, 1)])
    (h1 : fw (dhFactors f) x = fw (dhFactors M) x) (h2 : fw (dhFactors f) y = fw (dhFactors M) y) :
    ¬ DefaultPub f := by
  rintro ⟨z, hz⟩
  have hm : ∀ a, fw (dhFactors M) a = (if x = a then 1 else 0) + (if y = a then 1 else 0) :=
    fun a => by rw [hM, fw_atomic hx, fw_atomic hy]
  by_cases hxy : x = y
  · subst hxy
    have h2' : fw (dhFactors f) x = 2 := by rw [h1, hm]; simp
    rcases (hz x (by omega)).2 with h | h <;> omega
  · have hfx : fw (dhFactors f) x = 1 := by rw [h1, hm]; simp [Ne.symm hxy]
    have hfy : fw (dhFactors f) y = 1 := by rw [h2, hm]; simp [hxy]
    exact hxy ((hz x (by omega)).1.trans (hz y (by omega)).1.symm)

theorem fw_two_pos {M x y : Bytes} (hM : ∀ a, fw (dhFactors M) a = fw (dhFactors x) a + fw (dhFactors y) a)
    (hx : dhFactors x = [(x, 1)]) (hy : dhFactors y = [(y, 1)]) {a : Bytes} (ha : a = x ∨ a = y) :
    fw (dhFactors M) a ≠ 0 := by
  have nx : ∀ c, 0 ≤ fw (dhFactors x) c := fun c => by rw [fw_atomic hx]; split <;> omega
  have ny : ∀ c, 0 ≤ fw (dhFactors y) c := fun c => by rw [fw_atomic hy]; split <;> omega
  rw [hM]
  rcases ha with rfl | rfl
  · have : fw (dhFactors a) a = 1 := by rw [fw_atomic hx]; simp
    have := ny a; omega
  · have : fw (dhFactors a) a = 1 := by rw [fw_atomic hy]; simp
    have := nx a; omega

/-- **A scalar of two atom occurrences** (`M = x*y`) has a corrupt part, for public scalars of one atom
    (`DefaultPub`), only if `x` or `y` is corrupt: Chen–Kudla's `pmult(~ex*~ey, 'P')`. -/
theorem ptPart_corrupt_two {Q g : Bytes → Label} {M x y : Bytes} {trL : ExecTrace}
    (hQ : ∀ f, (Q f).IsCorrupt trL → DefaultPub f)
    (hM : ∀ a, fw (dhFactors M) a = fw (dhFactors x) a + fw (dhFactors y) a)
    (hx : dhFactors x = [(x, 1)]) (hy : dhFactors y = [(y, 1)])
    (h : (Label.ptPart Q g M).IsCorrupt trL) : (g x).IsCorrupt trL ∨ (g y).IsCorrupt trL := by
  obtain ⟨f, -, hfp, hfr⟩ := h
  refine Classical.byContradiction fun hno => ?_
  simp only [not_or] at hno
  have hagree : ∀ a, (a = x ∨ a = y) → fw (dhFactors f) a = fw (dhFactors M) a := fun a ha =>
    Classical.byContradiction fun hd => by
      have hc := hfr a (mem_dhAtoms_of_fw (fw_two_pos hM hx hy ha)) (Ne.symm hd)
      rcases ha with rfl | rfl
      · exact hno.1 hc
      · exact hno.2 hc
  rcases hfp with hz | hp
  · exact fw_two_pos hM hx hy (.inl rfl) (by rw [← hagree x (.inl rfl), hz])
  · exact not_defaultPub_two hM hx hy (hagree x (.inl rfl)) (hagree y (.inr rfl)) (hQ f hp)

end BasePowers

section BasePowersLabels

variable [Bytes.Def] [Bytes.Has AppF] [Bytes.Has Literal.BytesPart.Functor] [Bytes.Has Random.BytesPart.Functor]
variable [ExecTrace.Def] [ProofTrace.Def] [AppPreds] [AppRoles]
variable [Bytes.Invariants.Def] [Bytes.Invariants.Has App.invariants] [Bytes.Invariants.Lawful]

/-- **The closure of `bpPowB`** (`DHDropAt`): from downward closed public scalars and powers `D` of the
    other bases closed under dropping known atoms. -/
theorem dhDropAt_bpPowB {P D : Bytes → Bytes → Label} (hB : ∀ b f, AppPreds.dhPubB b f = bpPowB P D b f)
    (hP : PDown P) {tr : ProofTrace}
    (hD : ∀ b f f', (D b f).IsCorrupt tr.erase →
      (∀ a, fw (dhFactors f') a ≠ fw (dhFactors f) a → fw (dhFactors f') a = 0 ∧ (a.label tr).IsCorrupt tr.erase) →
      (∀ a, fw (dhFactors f') a = 0) ∨ (D b f').IsCorrupt tr.erase) : DHDropAt tr := by
  intro b f f' hf hd
  rw [hB] at hf ⊢
  cases he : emArgs? b with
  | none =>
    rw [bpPowB_of_none he] at hf ⊢
    exact hD b f f' hf hd
  | some pq =>
    rw [bpPowB_of_some he] at hf ⊢
    exact .inr (prodPub_drop hP hf fun a ha => (hd a ha).1)

/-- **The closure of the public scalars and of their pairings** (`BPDropAt`) for `bpPowB`. -/
theorem bpDropAt_bpPowB {P D : Bytes → Bytes → Label} (hpt : AppPreds.ptPub = some P)
    (hB : ∀ b f, AppPreds.dhPubB b f = bpPowB P D b f) (hP : PDown P) (tr : ProofTrace) : BPDropAt tr := by
  intro P' hP'
  rw [hpt] at hP'
  cases hP'
  refine ⟨fun q f f' hf hd => hP q f f' _ hf (fun a ha => (hd a ha).1), fun p q f1 f2 h1 h2 => .inr ?_⟩
  rw [hB, bpPowB_em]
  exact ⟨f1, f2, h1, h2, fw_mult2 f1 f2⟩

/-- **A pairing power of one atom** (D210): `em(p, q)^x` has a corrupt part only if `x` is corrupt or a
    public scalar of `p` or of `q` has atoms (RYY's `em(hp(A), hp(B))^msk`: `pmult(msk, hp(A))` or
    `pmult(msk, hp(B))` was revealed). -/
theorem dhPartB_em_atom {P D : Bytes → Bytes → Label} (hB : ∀ b f, AppPreds.dhPubB b f = bpPowB P D b f)
    {p q x : Bytes} {g : Bytes → Label} {trL : ExecTrace}
    (hx : dhFactors x = [(x, 1)]) (h : (Label.dhPartB (node "em" [p, q]) g x).IsCorrupt trL) :
    (g x).IsCorrupt trL ∨ (∃ f, ¬ (∀ a, fw (dhFactors f) a = 0) ∧ (P p f).IsCorrupt trL) ∨
      (∃ f, ¬ (∀ a, fw (dhFactors f) a = 0) ∧ (P q f).IsCorrupt trL) := by
  obtain ⟨f, -, hfp, hfr⟩ := h
  have hxx : fw (dhFactors x) x = 1 := by rw [fw_atomic hx]; simp
  by_cases hfx : fw (dhFactors x) x = fw (dhFactors f) x
  · have hnt : ¬ ∀ a, fw (dhFactors f) a = 0 := fun hz => by rw [hz x] at hfx; omega
    rcases hfp with hz | hp
    · exact absurd hz hnt
    · rw [hB, bpPowB_em] at hp
      obtain ⟨f1, f2, h1, h2, hs12⟩ := hp
      by_cases hz1 : ∀ a, fw (dhFactors f1) a = 0
      · have hnt2 : ¬ ∀ a, fw (dhFactors f2) a = 0 := fun hz2 => hnt fun a => by
          rw [hs12, hz1 a, hz2 a]; rfl
        exact .inr (.inr ⟨f2, hnt2, h2.resolve_left hnt2⟩)
      · exact .inr (.inl ⟨f1, hz1, h1.resolve_left hz1⟩)
  · exact .inl (hfr x (mem_dhAtoms_of_fw (by omega)) hfx)

/-- **A pairing power of two atom occurrences** (`M = x*y`, D210): for public scalars of one atom
    (`DefaultPub`), `em(p, q)^M` has a corrupt part only if `x` or `y` is corrupt, or both base points
    have public scalars with atoms (Chen–Kudla's `em(hp(B), 'P')^(msk*ex)`: then `pmult(msk, hp(B))` was
    revealed). -/
theorem dhPartB_em_two {P D : Bytes → Bytes → Label} (hB : ∀ b f, AppPreds.dhPubB b f = bpPowB P D b f)
    {p q M x y : Bytes} {g : Bytes → Label} {trL : ExecTrace}
    (hPd : ∀ r f, (P r f).IsCorrupt trL → DefaultPub f)
    (hM : ∀ a, fw (dhFactors M) a = fw (dhFactors x) a + fw (dhFactors y) a)
    (hx : dhFactors x = [(x, 1)]) (hy : dhFactors y = [(y, 1)])
    (h : (Label.dhPartB (node "em" [p, q]) g M).IsCorrupt trL) :
    (g x).IsCorrupt trL ∨ (g y).IsCorrupt trL ∨
      ((∃ f, ¬ (∀ a, fw (dhFactors f) a = 0) ∧ (P p f).IsCorrupt trL) ∧
        (∃ f, ¬ (∀ a, fw (dhFactors f) a = 0) ∧ (P q f).IsCorrupt trL)) := by
  obtain ⟨f, -, hfp, hfr⟩ := h
  refine Classical.byContradiction fun hno => ?_
  simp only [not_or] at hno
  obtain ⟨nx, ny, nb⟩ := hno
  have hagree : ∀ a, (a = x ∨ a = y) → fw (dhFactors f) a = fw (dhFactors M) a := fun a ha =>
    Classical.byContradiction fun hd => by
      have hc := hfr a (mem_dhAtoms_of_fw (fw_two_pos hM hx hy ha)) (Ne.symm hd)
      rcases ha with rfl | rfl
      · exact nx hc
      · exact ny hc
  rcases hfp with hz | hp
  · exact fw_two_pos hM hx hy (.inl rfl) (by rw [← hagree x (.inl rfl), hz])
  · rw [hB, bpPowB_em] at hp
    obtain ⟨f1, f2, h1, h2, hs12⟩ := hp
    by_cases hz1 : ∀ a, fw (dhFactors f1) a = 0
    · rcases h2 with hz2 | h2
      · exact fw_two_pos hM hx hy (.inl rfl) (by rw [← hagree x (.inl rfl), hs12, hz1, hz2]; rfl)
      · refine not_defaultPub_two hM hx hy ?_ ?_ (hPd q f2 h2)
        · rw [← hagree x (.inl rfl), hs12, hz1]; omega
        · rw [← hagree y (.inr rfl), hs12, hz1]; omega
    · by_cases hz2 : ∀ a, fw (dhFactors f2) a = 0
      · refine not_defaultPub_two hM hx hy ?_ ?_ (hPd p f1 (h1.resolve_left hz1))
        · rw [← hagree x (.inl rfl), hs12, hz2]; omega
        · rw [← hagree y (.inr rfl), hs12, hz2]; omega
      · exact nb ⟨⟨f1, hz1, h1.resolve_left hz1⟩, ⟨f2, hz2, h2.resolve_left hz2⟩⟩

end BasePowersLabels

/-! ## Values of points and pairings -/

section Values

variable [Bytes.Def] [Bytes.Has AppF]

theorem app_pmult {sig : Signature} (hdh : sig.dh = true) (hbp : sig.bp = true) (s p : Bytes) :
    app sig "pmult" [s, p] = mkPMult s p := by
  unfold app
  simp [hdh, hbp, Signature.dhSyms, Signature.bpSyms, bpApp]

theorem app_em {sig : Signature} (hdh : sig.dh = true) (hbp : sig.bp = true) (p q : Bytes) :
    app sig "em" [p, q] = mkEm p q := by
  unfold app
  simp [hdh, hbp, Signature.dhSyms, Signature.bpSyms, bpApp]

theorem bpSplit_of_none {p : Bytes} (h : p.view? AppF = none) : bpSplit p = (node "one" [], p) := by
  unfold bpSplit; rw [h]

theorem bpSplit_pmult (s q : Bytes) : bpSplit (node "pmult" [s, q]) = (s, q) := by
  simp [bpSplit, view_node]

/-- `pmult(x, P)` of an atom `x` and a base point that is not an application (a public name). -/
theorem mkPMult_atom {x p : Bytes} (hx : dhFactors x = [(x, 1)]) (hxo : x ≠ node "one" [])
    (hp : p.view? AppF = none) : mkPMult x p = node "pmult" [x, p] := by
  have hm : mkMult [x, node "one" []] = x := by
    have : mkMult [x, node "one" []] = mkMult [x] := mkMult_eq_of_fw fun a => by
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, dhFactors_one]
    rw [this, mkMult_atom hx]
  unfold mkPMult
  rw [bpSplit_of_none hp]
  simp only [hm, hxo, ↓reduceIte]

/-- The pairing of two points on the same base `P`: `em(P, P)^(s*t)`. -/
theorem mkEm_same {s t p : Bytes} (hst : mkMult [s, t] ≠ node "one" []) :
    mkEm (node "pmult" [s, p]) (node "pmult" [t, p]) = node "exp" [node "em" [p, p], mkMult [s, t]] := by
  unfold mkEm
  rw [bpSplit_pmult, bpSplit_pmult]
  have hc : (compare p p != .gt) = true := by
    simp [Std.ReflCmp.compare_self]
  simp only [hc, ↓reduceIte]
  unfold mkExp
  simp only [hst, ↓reduceIte, view_node]
  rfl

end Values

end Tamarin
