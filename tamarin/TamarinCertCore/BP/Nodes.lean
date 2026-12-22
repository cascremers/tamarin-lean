/-
  The additional attacker nodes for bilinear pairing. Every row has two
  persistent sources, no action, and a single KD conclusion.
-/
import TamarinCertCore.BP.Cover

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace Tamarin.Cert.BP
open Tamarin.Semantics Tamarin.Cert Tamarin.Cert.DH Tamarin.Cert.NormalForm

variable {F Pn : Type} [PubConst Pn] [DecidableEq F] [DecidableEq Pn]
variable {T : Theory} {hE : EqFacts F Pn T.sig} {X D : List FunctionSymbolName}

def node (name k : String) (a b c : Msg F Pn) : GInst F Pn :=
  ⟨.destr name, [⟨"KD", true, [a]⟩, ⟨k, true, [b]⟩], [], [⟨"KD", true, [c]⟩]⟩

/-- A KU source cannot be a scaling eliminator, which concludes KD. -/
theorem ku_not_dscale {dg : DGraph F Pn} (hi : InvDH hE dg) {j : Nat} {m : Msg F Pn}
    (hk : dg.kuConc j m) (g : GInst F Pn) (hg : dg.nodes[j]? = some g) :
    g.ref.isDScale = false := by
  cases hs : g.ref.isDScale with
  | false => rfl
  | true =>
    obtain ⟨g',hg',hc⟩ := hk
    rw [hg] at hg'; cases hg'
    obtain ⟨_,_,_,he,_⟩ := hi.scaled _ (List.mem_of_getElem? hg) hs
    rw [hc] at he; simp at he

variable (hx : StdExt NDSpec.dh X D T (InvDH hE)) {θ0 : GSubst F Pn}
  (h0 : θ0.RespectsSorts T.sig) (hpair : pairingOk T.sig = true) (h : Sig T.sig)
include hx h0 hpair h

/-- Add a destruction node only when needed. The result could already be
    known or be constructible without any secrets. -/
theorem use_row {dg : DGraph F Pn} {pool : List (Nat × Nat)}
    (hi : AInvX NDSpec.dh T (InvDH hE) dg pool)
    {name k : String} (hn : name = "_pmult" ∨ name = "_em") (hk : k = "KU" ∨ k = "KD")
    {a b c : Msg F Pn} (ha : PointSrc dg a)
    (hb : ∃ j, dg.conc (j, 0) = some ⟨k, true, [b]⟩ ∧
      ∀ g : GInst F Pn, dg.nodes[j]? = some g → g.ref.isDScale = false) (hc : NFm T.sig c)
    (hu : k = "KU" → HasKU dg b)
    (hs : name = "_pmult" → Scaled hE dg (node name k a b c))
    {r : NRule} (hr : r ∈ rules T.sig) {θ : GSubst F Pn} (hθ : θ.RespectsSorts T.sig)
    (hg : r.instC (sigSyms T.sig) θ = node name k a b c) :
    ∃ dg', GainsX NDSpec.dh T (InvDH hE) dg dg' pool pool ∧ HasKU dg' c := by
  by_cases hnf : dg.ForbiddenBP T.sig dg.nodes.length (node name k a b c)
  · obtain ⟨_,a',b',p,d,hprem,hfac,hcase⟩ := hnf
    rcases hcase with ⟨_,hconc,hfp⟩ | ⟨href,_⟩
    · simp only [node, List.cons.injEq, Fact.mk.injEq, true_and, and_true] at hprem hconc
      obtain ⟨-,rfl,rfl⟩ := hprem
      subst c
      obtain ⟨hd,hp,-⟩ := scale_args h hc
      obtain ⟨dg1,hg1,hkp⟩ := ku_new hx h0 hpair hi hp (fun _ _ hf => absurd hf hfp)
      have hku : HasKU dg b := hu rfl
      obtain ⟨dg2,hg2,hkd⟩ := ku_of_factors_of hx h0 hpair h.toGraphDH hg1.1 (args := [b])
        (fun a ha => by simp only [List.mem_singleton] at ha; subst a; exact hg1.2.hasKU hku)
        hd (fun z hz => .inl ⟨b, List.mem_singleton_self _, hfac z hz⟩)
      obtain ⟨dg3,hg3,hc'⟩ := ku_constr hx h0 hE hpair hg2.1 h.fields.2.2.1
        (forall_mem_pair ⟨hkd,hg2.2.hasKU hkp⟩) hc.2.1
      rw [hc.2.2] at hc'
      exact ⟨dg3,(hg1.trans hg2).trans hg3,hc'⟩
    · rcases hn with rfl | rfl <;> simp [node] at href
  refine ku_new hx h0 hpair hi hc (fun hku hkd hfp => ?_)
  obtain ⟨i, hi', hni⟩ := ha
  obtain ⟨j, hj, hnj⟩ := hb
  let g := node name k a b c
  let src : List (Nat × Nat) := [(i,0), (j,0)]
  have hsrc : ∀ (v : Nat) z, src[v]? = some z → dg.conc z = g.premises[v]? ∧
      ∃ f, dg.conc z = some f ∧ f.persistent = true ∧ f.name ≠ "Fr" := by
    intro v z hv
    match v, hv with
    | 0, hv =>
      simp [src] at hv; subst hv
      exact ⟨conc_of_kdConc hi', _, conc_of_kdConc hi', rfl, by simp⟩
    | 1, hv =>
      simp [src] at hv; subst hv
      exact ⟨hj, _, hj, rfl, by change k ≠ "Fr"; rcases hk with rfl | rfl <;> decide⟩
    | _ + 2, hv => simp [src] at hv
  have hrs : r ∈ dgRules NDSpec.dh T :=
    nd_mem (ND := NDSpec.dh) (List.mem_append_right _ (List.mem_append_right _ hr))
  have ok : NodeOk NDSpec.dh T dg g src := by
    refine ⟨⟨r, hrs, θ, hθ, hg.symm⟩, ?_, rfl, fun v z hv => (hsrc v z hv).1, ?_, ?_, ?_, ?_, ?_⟩
    · intro f hf m hm
      simp only [g, node, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with (rfl | rfl) | rfl
      · exact irr_of_conc hi.normal (conc_of_kdConc hi') hm
      · exact irr_of_conc hi.normal hj hm
      · simp at hm; subst hm; exact hc.2.1
    · rintro v z hv ⟨f, hf, hp⟩
      obtain ⟨_, f', hf', hp', _⟩ := hsrc v z hv
      rw [hf'] at hf; cases hf; rw [hp'] at hp; cases hp
    · intro eq; cases eq
    · intro m hm; simp [g, node] at hm
    · intro m hm; simp [g, node] at hm; subst hm
      exact ⟨fun i hi => hkd ⟨i, hi⟩, fun j hj => hku ⟨j, hj⟩, hfp⟩
    · intro m hm; simp [g, node] at hm
  have nd : g.ref.isDExp = false := by rcases hn with rfl | rfl <;> rfl
  have hI : InvDH hE (addNode dg g src) := by
    refine hi.inv.add (fun e he => ?_) (fun v z hv => conc_lt (hsrc v z hv).2.choose_spec.1)
      (fun h => by rw [nd] at h; cases h)
      (avail_of_fr h.scalar_free h.inv_free.1 hi.inv.avail ok hθ hg.symm (FRAll.fr (frAll_bp hr)))
      (fun h => by rw [nd] at h; cases h) (.inr ⟨?_, fun hd => hs (beq_iff_eq.1 hd)⟩) hnf
    · obtain ⟨_, f, hc, hp⟩ := hi.normal.dg1 e he
      exact ⟨conc_lt hc, prem_lt hp⟩
    · intro v z hv
      match v, hv with
      | 0, hv => simp [src] at hv; subst hv; exact hni
      | 1, hv => simp [src] at hv; subst hv; exact hnj
      | _ + 2, hv => simp [src] at hv
  obtain ⟨hi2, hext⟩ := aInvX_add hi ok trivial (by simp [g,node])
    (fun v z hv => by obtain ⟨_, f, hf, hp, _⟩ := hsrc v z hv; exact .inl ⟨f, hf, hp⟩)
    (by intro m hm; simp [g, node] at hm)
    (by intro m hm; simp [g, node] at hm; subst hm; exact hc.1)
    (by intro _ he; rcases hn with rfl | rfl <;> simp [g, node] at he)
    hI
  rw [pool_filter_eq hi.toAInv (by
    intro z hz
    obtain ⟨v, hv⟩ := List.mem_iff_getElem?.1 hz
    obtain ⟨_, f, hf, _, hn⟩ := hsrc v z hv
    exact ⟨f, hf, hn⟩)] at hi2 hext
  exact ⟨_, ⟨hi2, hext⟩, dg.nodes.length, g, addNode_node_len dg g src, rfl⟩

/-- Scaling an acquired point by a known scalar, including cancellation. -/
theorem kd_scale {dg : DGraph F Pn} {pool : List (Nat × Nat)}
    (hi : AInvX NDSpec.dh T (InvDH hE) dg pool)
    {s t p : Msg F Pn} (hn : NFm T.sig (scale s p)) (ht : NFm T.sig t) (ht1 : t ≠ oneM)
    (hkd : PointSrc dg (scale s p)) (hku : HasKU dg t) :
    ∃ dg', GainsX NDSpec.dh T (InvDH hE) dg dg' pool pool ∧
      HasKU dg' (nfc hE (scale t (scale s p))) := by
  obtain ⟨hs, hp, hs1, hp0⟩ := scale_args h hn
  obtain ⟨a,b,c,hr,θ,hθ,hP,_,ha,hb,hc⟩ := scalars_cover h hE h0 hs ht hs1 ht1 hp.1 hp.1
  have hres := nfm_mul h hE hs ht
  have heq := nfc_congr hE ((eq_scale_scale h t s p).trans
    (eqE_bin "pmult" ((eq_mul_comm h t s).trans (nfc_eqE hE _)) (.refl p)))
  rw [heq]
  have hbld : (scale (nfc hE (mulM s t)) p).Built T.sig :=
    .app _ _ (hasSym_of_canApply h.fields.2.2.1) (forall_mem_pair ⟨hres.1, hp.1⟩)
  obtain ⟨j, hj⟩ := hku
  refine use_row hx h0 hpair h hi (.inl rfl) (.inl rfl) hkd
    ⟨j, conc_of_kuConc hj, ku_not_dscale hi.inv hj⟩ (nfc_nfm_built hE hbld)
    (fun _ => ⟨j,hj⟩) (fun _ => ⟨t,s,p,by rw [← heq]; rfl,⟨j,hj⟩,hkd⟩) (r := scaleRow ⟨a,b,c⟩) ?_ hθ ?_
  · simp only [rules, h.dh, h.bp, Bool.and_self, ↓reduceIte]
    exact List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map_of_mem hr))
  rw [nfc_scale h hE hres hp hp0]
  cases c <;> simp only at hc
  · simp [node, scaleRow, row, kd, ku, kdFact, kuFact, point, NRule.instC, Fact.instC, scale,
      Term.inst_var, Term.inst_app, cn_app_free h.scale_free.1 h.scale_free.2, ha, hb, hP, hp.2.2, hc]
  · simp [node, scaleRow, row, kd, ku, kdFact, kuFact, point, NRule.instC, Fact.instC, scale,
      Term.inst_var, Term.inst_app, cn_app_free h.scale_free.1 h.scale_free.2, ha, hb, hP, hp.2.2, hc.1, hc.2]

/-- Pairing two acquired points using a chosen representative. -/
theorem kd_pair_oriented {dg : DGraph F Pn} {pool : List (Nat × Nat)}
    (hi : AInvX NDSpec.dh T (InvDH hE) dg pool)
    {s t p q : Msg F Pn} (ha : NFm T.sig (scale s p)) (hb : NFm T.sig (scale t q))
    (hka : PointSrc dg (scale s p)) (hkb : PointSrc dg (scale t q))
    (hc : PairCover T.sig s t p q (nfc hE (mulM s t))) :
    ∃ dg', GainsX NDSpec.dh T (InvDH hE) dg dg' pool pool ∧
      HasKU dg' (nfc hE (em (scale s p) (scale t q))) := by
  obtain ⟨hs, hp, hs1, hp0⟩ := scale_args h ha
  obtain ⟨ht, hq, ht1, hq0⟩ := scale_args h hb
  obtain ⟨⟨a,b,c⟩,hr,θ,hθ,hP,hQ,h1,h2,hc⟩ := hc
  obtain ⟨j,hj,hnj⟩ := hkb
  have hbl : (em (scale s p) (scale t q)).Built T.sig :=
    .app _ _ (hasSym_of_canApply h.fields.2.2.2.1) (forall_mem_pair ⟨ha.1, hb.1⟩)
  refine use_row hx h0 hpair h hi (.inr rfl) (.inr rfl) hka ⟨j, conc_of_kdConc hj, hnj⟩
    (nfc_nfm_built hE hbl) (fun he => by simp at he) (fun he => by simp at he) (r := pairRow ⟨a,b,c⟩) ?_ hθ ?_
  · simp only [rules, h.dh, h.bp, Bool.and_self, ↓reduceIte]
    exact List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_map_of_mem hr))
  rw [nfc_congr hE ((eq_em_both h s t p q).trans (eqE_bin "exp" (.refl _) (nfc_eqE hE _))),
    nfc_em_power h hE hp hq hp0 hq0 (nfm_mul h hE hs ht)]
  cases c <;> simp only at hc
  · simp [node, pairRow, row, kd, kdFact, point, pairing, NRule.instC, Fact.instC, scale, em,
      Term.inst_var, Term.inst_app, cn_app_free h.scale_free.1 h.scale_free.2, h1, h2, hP, hQ,
      hp.2.2, hq.2.2, hc]
  · simp [node, pairRow, row, kd, kdFact, point, pairing, ex, NRule.instC, Fact.instC, scale, em, powM,
      Term.inst_var, Term.inst_app, cn_app_free h.scale_free.1 h.scale_free.2,
      cn_app_free h.exp_free.1 h.exp_free.2, h1, h2, hP, hQ, hp.2.2, hq.2.2, hc.1, hc.2]

/-- Pairing two acquired points. -/
theorem kd_pair {dg : DGraph F Pn} {pool : List (Nat × Nat)}
    (hi : AInvX NDSpec.dh T (InvDH hE) dg pool)
    {s t p q : Msg F Pn} (ha : NFm T.sig (scale s p)) (hb : NFm T.sig (scale t q))
    (hka : PointSrc dg (scale s p)) (hkb : PointSrc dg (scale t q)) :
    ∃ dg', GainsX NDSpec.dh T (InvDH hE) dg dg' pool pool ∧
      HasKU dg' (nfc hE (em (scale s p) (scale t q))) := by
  obtain ⟨hs, hp, hs1, hp0⟩ := scale_args h ha
  obtain ⟨ht, hq, ht1, hq0⟩ := scale_args h hb
  obtain ⟨a,b,c,hr,θ,hθ,hP,hQ,h1,h2,hc⟩ := scalars_cover h hE h0 hs ht hs1 ht1 hp.1 hq.1
  rcases pair_cover h hr hθ (s := s) (t := t) (p := p) (q := q)
      (r := nfc hE (mulM s t)) ⟨hP,hQ,h1,h2,hc⟩ with hdir | hrev
  · exact kd_pair_oriented hx h0 hpair h hi ha hb hka hkb hdir
  · rw [nfc_congr hE (eq_mul_comm h s t)] at hrev
    rw [nfc_congr hE (eq_em_comm h (scale s p) (scale t q))]
    exact kd_pair_oriented hx h0 hpair h hi hb ha hkb hka hrev

/-- Pairing an acquired point with an unscaled point. -/
theorem kd_mixed {dg : DGraph F Pn} {pool : List (Nat × Nat)}
    (hi : AInvX NDSpec.dh T (InvDH hE) dg pool)
    {s p q : Msg F Pn} (ha : NFm T.sig (scale s p)) (hq : NFm T.sig q) (hq0 : Plain q)
    (hka : PointSrc dg (scale s p)) (hkq : HasKU dg q) :
    ∃ dg', GainsX NDSpec.dh T (InvDH hE) dg dg' pool pool ∧
      HasKU dg' (nfc hE (em (scale s p) q)) := by
  obtain ⟨hs, hp, hs1, hp0⟩ := scale_args h ha
  let θ1 : GSubst F Pn := fun w => if w = ⟨"x", .msg⟩ then s else θ0 w
  have hθ1 : θ1.RespectsSorts T.sig := by
    intro w
    unfold θ1
    split
    · rename_i hw; subst hw; exact hs.1
    · exact h0 w
  let θ := bindPQ θ1 p q
  have hθ : θ.RespectsSorts T.sig := bindPQ_respects hθ1 hp.1 hq.1
  have hP : θ P = p := by simp [θ, bindPQ]
  have hQ : θ Q = q := by simp [θ, bindPQ, P, Q]
  have hx0 : (v 0).inst θ = s := by simp [θ, bindPQ, θ1, v, Term.inst_var, P, Q]
  obtain ⟨j,hj⟩ := hkq
  have hbl : (em (scale s p) q).Built T.sig :=
    .app _ _ (hasSym_of_canApply h.fields.2.2.2.1) (forall_mem_pair ⟨ha.1, hq.1⟩)
  refine use_row hx h0 hpair h hi (.inr rfl) (.inl rfl) hka
    ⟨j, conc_of_kuConc hj, ku_not_dscale hi.inv hj⟩ (nfc_nfm_built hE hbl) (fun _ => ⟨j,hj⟩) (fun he => by simp at he) (r := mixedRow) ?_ hθ ?_
  · simp [rules, h.dh, h.bp]
  rw [nfc_congr hE ((eq_em_scale h s p q).trans (eqE_bin "exp" (eq_em_comm h p q) (.refl _))),
    nfc_em_power h hE hq hp hq0 hp0 hs]
  simp [node, mixedRow, row, kd, ku, kdFact, kuFact, point, pairing, ex, NRule.instC, Fact.instC,
    scale, em, powM, Term.inst_var, Term.inst_app, cn_app_free h.scale_free.1 h.scale_free.2,
    cn_app_free h.exp_free.1 h.exp_free.2, hx0, hP, hQ, hp.2.2, hq.2.2, hs.2.2, hs1]

end Tamarin.Cert.BP
