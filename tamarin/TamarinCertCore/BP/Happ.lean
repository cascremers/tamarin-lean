/-
  Realize every public application of pmult and em. A known scaled point
  was obtained by construction (both arguments are available) or by
  coercion from a KD node. In the former case use the scalar in a DH
  product or exponent. In the latter case apply the checked BP rows.
-/
import TamarinCertCore.BP.Nodes

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace Tamarin.Cert.BP
open Tamarin.Semantics Tamarin.Cert Tamarin.Cert.DH Tamarin.Cert.NormalForm

variable {F Pn : Type} [PubConst Pn] [DecidableEq F] [DecidableEq Pn]
variable {T : Theory} {hE : EqFacts F Pn T.sig} {X D : List FunctionSymbolName}
variable (hx : StdExt NDSpec.dh X D T (InvDH hE)) {θ0 : GSubst F Pn}
  (h0 : θ0.RespectsSorts T.sig) (hpair : pairingOk T.sig = true) (h : Sig T.sig)
  {dg : DGraph F Pn} {pool : List (Nat × Nat)}

def Gain (T : Theory) (he : EqFacts F Pn T.sig) (dg : DGraph F Pn) (pool : List (Nat × Nat))
    (a : Msg F Pn) : Prop :=
  ∃ dg', GainsX NDSpec.dh T (InvDH he) dg dg' pool pool ∧ HasKU dg' (nfc he a)

include h

theorem scale_origin (hi : AInvX NDSpec.dh T (InvDH hE) dg pool)
    {s p : Msg F Pn} (hk : HasKU dg (scale s p)) :
    HasKD dg (scale s p) ∨ HasKU dg s ∧ HasKU dg p := by
  obtain ⟨j, hj⟩ := hk
  rcases hi.shape j _ hj with ha | ⟨_, he⟩ | ⟨f, args, hf, -, hs⟩ | ⟨hkd, -⟩
  · rcases ha.app with h | ⟨_,h⟩
    · cases h
    · exact absurd h (by decide)
  · cases he
  · have hf' := hf
    rw [cn_app] at hf'
    obtain ⟨l, hl, -⟩ := cnApp_root (sigSyms T.sig) f (args.map (cn (sigSyms T.sig)))
    rw [hl] at hf'
    injection hf' with hfe _
    subst hfe
    rw [cn_app_free h.scale_free.1 h.scale_free.2] at hf
    injection hf with _ hargs
    have hm : args.map (cn (sigSyms T.sig)) = args := by
      conv => rhs; rw [← List.map_id args]
      exact List.map_congr_left fun x hx => by
        obtain ⟨i, hi'⟩ := hs x hx
        exact cn_of_kuConc hi.normal hi'
    rw [hm] at hargs
    subst hargs
    exact .inr ⟨hs _ (by simp), hs _ (by simp)⟩
  · exact .inl hkd

include hx h0 hpair

theorem known_scale (hi : AInvX NDSpec.dh T (InvDH hE) dg pool) {s p : Msg F Pn}
    (hs : NFm T.sig s) (hp : NFm T.sig p) (hp0 : Plain p)
    (hks : HasKU dg s) (hkp : HasKU dg p) : Gain T hE dg pool (scale s p) := by
  unfold Gain
  rw [nfc_scale h hE hs hp hp0]
  split
  · exact ⟨_, GainsX.refl hi, hkp⟩
  · rename_i hs1
    have hn := normal_scale h hs hp hs1 hp0
    rw [← hn.2.2]
    exact ku_constr hx h0 hE hpair hi h.fields.2.2.1 (forall_mem_pair ⟨hks,hkp⟩) hn.2.1

/-- Either an unscaled known point or the acquired point at the start
    of a sequence of scalings with known scalars. -/
def Core (dg : DGraph F Pn) (p : Msg F Pn) : Prop :=
  (Plain p ∧ HasKU dg p) ∨ ∃ s a, p = scale s a ∧ PointSrc dg p

omit hx h0 hpair h in
theorem Core.ext {dg' : DGraph F Pn} {p : Msg F Pn} (hc : Core dg p)
    (he : AExt dg dg' pool pool) : Core dg' p := by
  rcases hc with ⟨hp,hk⟩ | ⟨s,a,rfl,hd⟩
  · exact .inl ⟨hp,he.hasKU hk⟩
  · obtain ⟨ns, hn⟩ := he.nodes
    exact .inr ⟨s,a,rfl,hd.prefix hn.1⟩

/-- Separate any already-applied public multiplier. The original point
    and the multiplier remain available even after product cancellation. -/
theorem split_point (hi : AInvX NDSpec.dh T (InvDH hE) dg pool) {a : Msg F Pn}
    (ha : NFm T.sig a) (hk : HasKU dg a) : Core dg a ∨
    ∃ s p, Semantics.EqE T.sig.equations a (scale s p) ∧
      NFm T.sig s ∧ NFm T.sig p ∧ HasKU dg s ∧ Core dg p := by
  by_cases hp : Plain a
  · exact .inl (.inl ⟨hp,hk⟩)
  simp only [Plain, Classical.not_forall, ne_eq, Classical.not_not] at hp
  obtain ⟨s,p,rfl⟩ := hp
  rcases scale_origin h hi hk with ⟨j,hkd⟩ | ⟨hs,hp⟩
  · obtain ⟨g,hg,hc⟩ := hkd
    cases hd : g.ref.isDScale with
    | false =>
      refine .inl (.inr ⟨s,p,rfl,j,⟨g,hg,hc⟩,?_⟩)
      intro g' hg'
      rw [hg] at hg'; cases hg'; exact hd
    | true =>
      obtain ⟨t,u,q,hg',ht,hq⟩ := hi.inv.scaled _ (List.mem_of_getElem? hg) hd
      have he : scale s p = nfc hE (scale t (scale u q)) := by
        rw [hc] at hg'
        simpa [scale] using hg'
      obtain ⟨i,hi',hni⟩ := hq
      exact .inr ⟨t,scale u q, by rw [he]; exact (nfc_eqE hE _).symm,
        nfm_of_hasKU hx h0 hpair h.toGraphDH hi ht, nfm_of_kdConc hx h0 hpair h.toGraphDH hi hi',
        ht, .inr ⟨u,q,rfl,i,hi',hni⟩⟩
  · obtain ⟨hs',hp',_,hp0⟩ := scale_args h ha
    exact .inr ⟨s,p,.refl _,hs',hp',hs,.inl ⟨hp0,hp⟩⟩

theorem scale_core (hi : AInvX NDSpec.dh T (InvDH hE) dg pool) {t a : Msg F Pn}
    (ht : NFm T.sig t) (ha : NFm T.sig a)
    (hkt : HasKU dg t) (hc : Core dg a) : Gain T hE dg pool (scale t a) := by
  rcases hc with ⟨hp,hk⟩ | ⟨s,p,rfl,hd⟩
  · exact known_scale hx h0 hpair h hi ht ha hp hkt hk
  by_cases ht1 : t = oneM
  · subst ht1
    unfold Gain
    rw [nfc_congr hE (eq_scale_one h _), nfc_of_nfm hE ha]
    obtain ⟨j,hj,-⟩ := hd
    exact ku_kd hx h0 hE hpair _ dg pool hi ⟨j,hj⟩
  · exact kd_scale hx h0 hpair h hi ha ht ht1 hd hkt

theorem happ_scale (hi : AInvX NDSpec.dh T (InvDH hE) dg pool) {t a : Msg F Pn}
    (ht : NFm T.sig t) (ha : NFm T.sig a)
    (hkt : HasKU dg t) (hka : HasKU dg a) : Gain T hE dg pool (scale t a) := by
  rcases split_point hx h0 hpair h hi ha hka with hc | ⟨s,p,he,hs,hp,hks,hcp⟩
  · exact scale_core hx h0 hpair h hi ht ha hkt hc
  obtain ⟨dg1,hg1,hk1⟩ := happ_prod hx h0 hpair h.toGraphDH (f := "mult") (args := [t,s])
    (by decide) (by decide) h.mul (forall_mem_pair ⟨ht,hs⟩) hi (forall_mem_pair ⟨hkt,hks⟩)
  obtain ⟨dg2,hg2,hk2⟩ := scale_core hx h0 hpair h hg1.1 (nfm_mul h hE ht hs) hp hk1
    (hcp.ext hg1.2)
  refine ⟨dg2, hg1.trans hg2, ?_⟩
  rwa [nfc_congr hE ((eqE_bin "pmult" (.refl t) he).trans ((eq_scale_scale h t s p).trans
    (eqE_bin "pmult" (nfc_eqE hE _) (.refl p))))]

theorem pair_core (hi : AInvX NDSpec.dh T (InvDH hE) dg pool) {a b : Msg F Pn}
    (ha : NFm T.sig a) (hb : NFm T.sig b)
    (hca : Core dg a) (hcb : Core dg b) : Gain T hE dg pool (em a b) := by
  rcases hca with ⟨hp,hka⟩ | ⟨s,p,rfl,hd⟩ <;> rcases hcb with ⟨hq,hkb⟩ | ⟨t,q,rfl,hd'⟩
  · have hn := normal_em h ha hb hp hq
    have hbld : (em a b).Built T.sig :=
      .app _ _ (hasSym_of_canApply h.fields.2.2.2.1) (forall_mem_pair ⟨ha.1,hb.1⟩)
    unfold Gain
    rw [nfc_of_irr hE hbld hn]
    exact ku_constr hx h0 hE hpair hi h.fields.2.2.2.1 (forall_mem_pair ⟨hka,hkb⟩) hn
  · unfold Gain
    rw [nfc_congr hE (eq_em_comm h a _)]
    exact kd_mixed hx h0 hpair h hi hb ha hp hd' hka
  · exact kd_mixed hx h0 hpair h hi ha hb hq hd hkb
  · exact kd_pair hx h0 hpair h hi ha hb hd hd'

/-- Move a constructible scalar out of the first point and exponentiate. -/
theorem pair_scaled {s p q : Msg F Pn} (hs : NFm T.sig s) (hks : HasKU dg s)
    (base : Gain T hE dg pool (em p q)) : Gain T hE dg pool (em (scale s p) q) := by
  obtain ⟨dg1, hg1, hk1⟩ := base
  have hn := nfm_of_hasKU hx h0 hpair h.toGraphDH hg1.1 hk1
  obtain ⟨dg2, hg2, hk2⟩ := happ_exp hx h0 hpair h.toGraphDH (coverFact h.toGraphDH hE)
    (args := [nfc hE (em p q), s]) h.fields.2.2.2.2 (forall_mem_pair ⟨hn,hs⟩) hg1.1
    (forall_mem_pair ⟨hk1,hg1.2.hasKU hks⟩)
  refine ⟨dg2, hg1.trans hg2, ?_⟩
  rwa [nfc_congr hE ((eq_em_scale h s p q).trans (eqE_bin "exp" (nfc_eqE hE _) (.refl _)))]

theorem pair_right_core (hi : AInvX NDSpec.dh T (InvDH hE) dg pool) {a b : Msg F Pn}
    (ha : NFm T.sig a) (hb : NFm T.sig b) (hka : HasKU dg a) (hcb : Core dg b) :
    Gain T hE dg pool (em a b) := by
  rcases split_point hx h0 hpair h hi ha hka with hc | ⟨s,p,he,hs,hp,hks,hcp⟩
  · exact pair_core hx h0 hpair h hi ha hb hc hcb
  · unfold Gain
    rw [nfc_congr hE (eqE_bin "em" he (.refl b))]
    exact pair_scaled hx h0 hpair h hs hks (pair_core hx h0 hpair h hi hp hb hcp hcb)

theorem happ_em (hi : AInvX NDSpec.dh T (InvDH hE) dg pool) {a b : Msg F Pn}
    (ha : NFm T.sig a) (hb : NFm T.sig b) (hka : HasKU dg a) (hkb : HasKU dg b) :
    Gain T hE dg pool (em a b) := by
  rcases split_point hx h0 hpair h hi hb hkb with hc | ⟨s,p,he,hs,hp,hks,hcp⟩
  · exact pair_right_core hx h0 hpair h hi ha hb hka hc
  · have hbase := pair_right_core hx h0 hpair h hi ha hp hka hcp
    unfold Gain at hbase ⊢
    rw [nfc_congr hE (eq_em_comm h a p)] at hbase
    rw [nfc_congr hE ((eq_em_comm h a b).trans (eqE_bin "em" he (.refl a)))]
    exact pair_scaled hx h0 hpair h hs hks hbase

omit h in
/-- Public applications of every symbol enabled by a DH signature. -/
theorem happ_active (hD : GraphDH T.sig) :
    ∀ f ∈ active T.sig, ∀ args : List (Msg F Pn), canApply T.sig f args.length = true →
      (∀ a ∈ args, NFm T.sig a) → ∀ (dg : DGraph F Pn) (pool : List (Nat × Nat)),
      AInvX NDSpec.dh T (InvDH hE) dg pool → (∀ a ∈ args, HasKU dg a) →
      ∃ dg', GainsX NDSpec.dh T (InvDH hE) dg dg' pool pool ∧ HasKU dg' (nfc hE (.app f args)) := by
  intro f hf args hcan hn dg pool hi hk
  rcases List.mem_append.1 hf with hf | hf
  · exact happ_dh hx h0 hpair hD (coverFact hD hE) f hf args hcan hn dg pool hi hk
  split at hf
  · rename_i hbp
    have hS : Sig T.sig := ⟨hD,hbp⟩
    simp only [Signature.bpSyms, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · match args, eq_of_soleArity hS.fields.1 (hasSym_of_canApply hcan), hn, hk with
      | [a,b], _, hn, hk =>
        exact happ_scale hx h0 hpair hS hi (hn a (by simp)) (hn b (by simp))
          (hk a (by simp)) (hk b (by simp))
    · match args, eq_of_soleArity hS.fields.2.1 (hasSym_of_canApply hcan), hn, hk with
      | [a,b], _, hn, hk =>
        exact happ_em hx h0 hpair hS hi (hn a (by simp)) (hn b (by simp))
          (hk a (by simp)) (hk b (by simp))
  · cases hf

end Tamarin.Cert.BP
