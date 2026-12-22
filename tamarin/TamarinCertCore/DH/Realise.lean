/-
  The realisation lemmas of Diffie-Hellman, for the deduction `NDSpec.dh` with the invariant
  `InvDH` and the standard part (`StdExt`, `Cert/NormalForm/Ext.lean`).

  * `ku_new`: a `KU` node of a canonical normal form, from one of its `KU` or `KD` nodes or by
    construction if it has no fresh names and private symbols, or else by a given way of
    adding its `KD` node.
  * `ku_dexp`: a `KU` node of the normal form of `(c ^ d) ^ e`, from a conclusion `KD(c ^ d)`
    of a node that is no `d_exp` node and a `KU(e)` node: a `d_exp` node of the table
    (`CoverFact`, `dexp_node`).
-/
import TamarinCertCore.DH.StdKeep
import TamarinCertCore.NormalForm.Realize
import TamarinCertCore.DH.NormalProd

set_option autoImplicit false

namespace Tamarin.Cert.DH

set_option linter.unusedSectionVars false

open Tamarin.Semantics Tamarin.Cert Tamarin.Cert.NormalForm

variable {FN PN : Type} [PubConst PN] [DecidableEq FN] [DecidableEq PN]

/-- The arguments of a conclusion of a graph modulo the axioms are canonical. -/
theorem cn_of_conc {ND : NDSpec} {T : Theory} {dg : DGraph FN PN} (hn : dg.IsDGMod ND T)
    {c : Nat × Nat} {f : SFact FN PN} (h : dg.conc c = some f) {m : Msg FN PN} (hm : m ∈ f.args) :
    cn (sigSyms T.sig) m = m := by
  simp only [DGraph.conc, Option.bind_eq_some_iff] at h
  obtain ⟨g, hg, hf⟩ := h
  exact cn_of_node hn (List.mem_of_getElem? hg) (List.mem_append_right _ (List.mem_of_getElem? hf)) hm

/-- **A part of the flattening of a normal message is normal**: for an AC symbol `f`, the
    canonical form of a non-empty part of the flattening of an irreducible message is
    irreducible (it is a subterm of a message equal modulo AC). -/
theorem irrM_part {sig : Signature} {f : FunctionSymbolName} (hf : f ∈ (sigSyms sig).ac)
    {m : Msg FN PN} (h : IrrM sig m) {E' R : List (Msg FN PN)} (hE' : E' ≠ [])
    (hp : (E' ++ R).Perm (unfoldAC f m)) : IrrM sig (cn (sigSyms sig) (foldAC f E')) := by
  have hax := sigAxioms sig
  have h1 : IrrM sig (foldAC f E') := by
    by_cases hR : R = []
    · subst hR
      rw [List.append_nil] at hp
      exact h.congr (.symm (.trans (foldAC_perm hax hf hp) (foldAC_unfoldAC hax hf m)))
    · have e : Semantics.EqE sig.acEquations (.app f [foldAC f E', foldAC f R]) m :=
        .trans (.symm (foldAC_append hax hf hE' hR))
          (.trans (foldAC_perm hax hf hp) (foldAC_unfoldAC hax hf m))
      exact IrreducibleMod.sub (h.congr (.symm e)) (.arg (by simp) (.refl _))
  exact h1.congr (eqE_cn hax _)

/-- A factor of a message is a subterm of it. -/
theorem sub_of_mem_factors : ∀ (m : Msg FN PN), ∀ z ∈ factors m, Tamarin.Sub z m := by
  intro m
  induction m using msg_ind with
  | hpub p => intro z hz; simp [factors_pub] at hz; subst hz; exact .refl _
  | hfresh n => intro z hz; simp [factors_fresh] at hz; subst hz; exact .refl _
  | happ f args ih =>
    intro z hz
    by_cases h : f = "mult" ∨ f = "inv"
    · have hz' : z ∈ args.flatMap factors := by
        rcases h with rfl | rfl
        · simpa [factors_mult] using hz
        · simpa [factors_inv] using hz
      obtain ⟨a, ha, hza⟩ := List.mem_flatMap.1 hz'
      exact .arg ha (ih a ha z hza)
    · rw [not_or] at h
      rw [factors_other h.1 h.2] at hz
      simp at hz; subst hz; exact .refl _

section Ctor

variable {ND : NDSpec} {X D : List FunctionSymbolName} {T : Theory} {I : DGraph FN PN → Prop}

/-- **Constructing with an AC symbol of `X`** (`StdExt.constrX` for `mult`): the elements of the
    flattenings of the arguments have `KU` nodes (`closed_of_kuCtor`), every part of them is
    normal (`irrM_part`), so `ku_union` gives a `KU` node of the whole. -/
theorem constrX_ac (hb : StdBase ND X T I) {θ0 : Semantics.GSubst FN PN}
    (h0 : θ0.RespectsSorts T.sig) (hE : EqFacts FN PN T.sig) {f : FunctionSymbolName}
    (hfX : f ∈ X) (hfac : f ∈ (sigSyms T.sig).ac) (hpub : canApply T.sig f 2 = true)
    {dg : DGraph FN PN} {pool : List (Nat × Nat)} (hi : AInvX ND T I dg pool) {a b : Msg FN PN}
    (ha : HasKU dg a) (hb' : HasKU dg b) (hirr : IrrM T.sig (.app f [a, b])) :
    ∃ dg', GainsX ND T I dg dg' pool pool ∧ HasKU dg' (cn (sigSyms T.sig) (.app f [a, b])) := by
  have hax := sigAxioms T.sig
  have hfc : f ∈ ND.ctorOnly T.sig := by rw [hb.ext.ctor]; exact List.mem_append_right _ hfX
  let L := unfoldAC f a ++ unfoldAC f b
  have hL : unfoldAC f (.app f [a, b]) = L := by
    simp [unfoldAC, unfoldList, L]
  have elem : ∀ {m : Msg FN PN}, HasKU dg m → ∀ z ∈ unfoldAC f m, HasKU dg z ∧ NotBin f z := by
    intro m hm z hz
    refine ⟨?_, unfoldAC_notBin f m z hz⟩
    have hk := closed_of_kuCtor hi.normal hfc hfac hm (E' := [z]) (R := (unfoldAC f m).erase z)
      (by simp) (List.perm_cons_erase hz).symm
    obtain ⟨j, hj⟩ := hm
    have hcm : cn (sigSyms T.sig) m = m := cn_of_kuConc hi.normal hj
    have hcz : cn (sigSyms T.sig) z = z := by
      have := cn_unfoldAC hax hfac m z (by rw [hcm]; exact hz)
      exact this
    simpa [foldAC, hcz] using hk
  obtain ⟨dg', hg, hall⟩ := ku_union hb h0 hE hfac hpub L
    (fun E' R hE' hp => irrM_part hfac hirr hE' (hL ▸ hp)) dg pool hi
    (fun z hz => by
      rcases List.mem_append.1 hz with hz | hz
      · exact elem ha z hz
      · exact elem hb' z hz)
  refine ⟨dg', hg, ?_⟩
  have hne : L ≠ [] := by simp [L, unfoldAC_ne_nil]
  have hk := hall L [] hne (by simp)
  rwa [show cn (sigSyms T.sig) (foldAC f L) = cn (sigSyms T.sig) (.app f [a, b]) from
    cn_foldAC_perm hax hfac (by rw [hL])] at hk

/-- **Constructing with a free symbol** (`StdExt.constrX` for `inv`): a constructor node
    (`add_constr`); a message equal modulo AC to the canonical application is an application of
    the same symbol to arguments with the same canonical forms. -/
theorem constrX_free (hb : StdBase ND X T I) {θ0 : Semantics.GSubst FN PN}
    (h0 : θ0.RespectsSorts T.sig) (hE : EqFacts FN PN T.sig) {dg : DGraph FN PN} {pool : List (Nat × Nat)}
    (hi : AInvX ND T I dg pool) {f : FunctionSymbolName} (hac : f ∉ (sigSyms T.sig).ac)
    (hc : f ∉ (sigSyms T.sig).c) {args : List (Msg FN PN)}
    (hcan : canApply T.sig f args.length = true) (hargs : ∀ a ∈ args, HasKU dg a)
    (hirr : IrrM T.sig (.app f args)) :
    ∃ dg', GainsX ND T I dg dg' pool pool ∧ HasKU dg' (cn (sigSyms T.sig) (.app f args)) := by
  have hax := sigAxioms T.sig
  by_cases hnot : HasKU dg (cn (sigSyms T.sig) (.app f args))
  · exact ⟨dg, GainsX.refl hi, hnot⟩
  refine add_constr hb h0 hE hi hcan hargs hirr hnot (fun f' _ args' he a ha => ?_)
  obtain ⟨args'', he', hmap⟩ := eqE_app_free hax hac hc (.trans (eqE_cn hax _) he)
  cases he'
  have : cn (sigSyms T.sig) a ∈ args.map (cn (sigSyms T.sig)) := by
    rw [← hmap]; exact List.mem_map_of_mem ha
  obtain ⟨b, hb, hba⟩ := List.mem_map.1 this
  obtain ⟨j, hj⟩ := hargs b hb
  rw [← hba, cn_of_kuConc hi.normal hj]
  exact ⟨j, hj⟩

end Ctor

section Factors

variable {X : List FunctionSymbolName} {T : Theory} {hE : EqFacts FN PN T.sig}

/-- **A product from its factors**: a canonical normal message whose factors have `KU` nodes
    gets one, by constructing its inverses (`constrX_free`) and the products of the elements of
    its flattenings (`ku_union`); induction on the subterms. -/
theorem ku_of_factors (hb : StdBase NDSpec.dh X T (InvDH hE)) {θ0 : Semantics.GSubst FN PN}
    (h0 : θ0.RespectsSorts T.sig) (hD : GraphDH T.sig) :
    ∀ s0 t : Msg FN PN, Tamarin.Sub t s0 → NFm T.sig t →
      ∀ (dg : DGraph FN PN) (pool : List (Nat × Nat)), AInvX NDSpec.dh T (InvDH hE) dg pool →
      (∀ z ∈ factors t, HasKU dg z) →
      ∃ dg', GainsX NDSpec.dh T (InvDH hE) dg dg' pool pool ∧ HasKU dg' t := by
  have hax := sigAxioms T.sig
  have hmac := hD.mult_ac
  have ⟨hiac, hic⟩ := hD.inv_free
  have hcM : canApply T.sig "mult" 2 = true := by
    have := hD.ctorConds.1; simp only [Bool.and_eq_true] at this; exact this.1.2
  intro s0
  induction s0 using msg_ind with
  | hpub p =>
    intro t hs _ dg pool hi hk
    cases hs
    exact ⟨dg, GainsX.refl hi, hk _ (by simp [factors_pub])⟩
  | hfresh n =>
    intro t hs _ dg pool hi hk
    cases hs
    exact ⟨dg, GainsX.refl hi, hk _ (by simp [factors_fresh])⟩
  | happ f args ih =>
    intro t hs ht dg pool hi hk
    rcases (sub_app_iff.1 hs).symm with ⟨a, ha, hsa⟩ | rfl
    · exact ih a ha t hsa ht dg pool hi hk
    by_cases hfm : f = "mult"
    · subst hfm
      match args, args_length hD.arity_mult ht.1, ih with
      | [x, y], _, ih =>
        let F := unfoldAC "mult" (.app "mult" [x, y] : Msg FN PN)
        have hFxy : F = unfoldAC "mult" x ++ unfoldAC "mult" y := by
          simp [F, unfoldAC, unfoldList]
        have hFc : ∀ z ∈ F, cn (sigSyms T.sig) z = z := fun z hz =>
          cn_unfoldAC hax hmac _ z (by rw [ht.2.2]; exact hz)
        obtain ⟨dg1, hg1, hk1⟩ := realize_list_q
          (fun dg => ∀ z ∈ factors (.app "mult" [x, y] : Msg FN PN), HasKU dg z)
          (fun _ _ _ hq hg z hz => hg.2.hasKU (hq z hz)) F
          (fun z hz dg pool hi hq => by
            have hzs : Tamarin.Sub z (.app "mult" [x, y]) := unfoldAC_sub _ _ z hz
            have hzn : NFm T.sig z := NFm.sub ht hzs (hFc z hz)
            have hfz : ∀ w ∈ factors z, HasKU dg w := fun w hw => hq w (by
              rw [factors_unfoldAC_mult]; exact List.mem_flatMap.2 ⟨z, hz, hw⟩)
            rw [hFxy] at hz
            rcases List.mem_append.1 hz with hz | hz
            · exact ih x (by simp) z (unfoldAC_sub _ _ z hz) hzn dg pool hi hfz
            · exact ih y (by simp) z (unfoldAC_sub _ _ z hz) hzn dg pool hi hfz)
          dg pool hi hk
        obtain ⟨dg2, hg2, hall⟩ := ku_union hb h0 hE hmac hcM F
          (fun E' R hE' hp => irrM_part hmac ht.2.1 hE' hp) dg1 pool hg1.1
          (fun z hz => ⟨hk1 z hz, unfoldAC_notBin _ _ z hz⟩)
        refine ⟨dg2, hg1.trans hg2, ?_⟩
        have hk := hall F [] (unfoldAC_ne_nil _ _) (by simp)
        rwa [cn_foldAC_perm hax hmac (List.Perm.refl _), ht.2.2] at hk
    by_cases hfi : f = "inv"
    · subst hfi
      match args, args_length hD.arity_inv ht.1, ih with
      | [w], _, ih =>
        have hcw : cn (sigSyms T.sig) w = w := by
          have := ht.2.2
          rw [cn_app_free hiac hic] at this
          simpa using this
        have hwn : NFm T.sig w := NFm.sub ht (.arg (by simp) (.refl _)) hcw
        obtain ⟨dg1, hg1, hk1⟩ := ih w (by simp) w (.refl _) hwn dg pool hi
          (fun z hz => hk z (by simpa [factors_inv] using hz))
        obtain ⟨dg2, hg2, hk2⟩ := constrX_free hb h0 hE hg1.1 hiac hic
          (hD.ctorConds.2 |> fun h => by simp only [Bool.and_eq_true] at h; exact h.1.2)
          (fun a ha => by simp at ha; subst ha; exact hk1) ht.2.1
        refine ⟨dg2, hg1.trans hg2, ?_⟩
        rwa [ht.2.2] at hk2
    · exact ⟨dg, GainsX.refl hi, hk _ (by simp [factors_other hfm hfi])⟩

/-- **A `d_inv` node**: from a `KD(inv(u))` node, a `KD(u)` node, if `u` is new and has fresh
    names or private symbols. -/
theorem kd_dinv {θ0 : Semantics.GSubst FN PN}
    (h0 : θ0.RespectsSorts T.sig) (hD : GraphDH T.sig)
    {dg : DGraph FN PN} {pool : List (Nat × Nat)} (hi : AInvX NDSpec.dh T (InvDH hE) dg pool)
    {u : Msg FN PN} {i0 : Nat} (hkd : dg.kdConc i0 (.app "inv" [u]))
    (hfp : u.HasFreshPriv T.sig) (hnkd : ¬ HasKD dg u) (hnku : ¬ HasKU dg u) :
    ∃ dg', GainsX NDSpec.dh T (InvDH hE) dg dg' pool pool ∧ HasKD dg' u := by
  have hax := sigAxioms T.sig
  have ⟨hiac, hic⟩ := hD.inv_free
  have hmn : NFm T.sig (.app "inv" [u]) :=
    ⟨hi.built i0 _ (.inr hkd), irr_of_kdConc hi.normal hkd, cn_of_kdConc hi.normal hkd⟩
  have hcu : cn (sigSyms T.sig) u = u := by
    have := hmn.2.2
    rw [cn_app_free hiac hic] at this
    simpa using this
  have hun : NFm T.sig u := NFm.sub hmn (.arg (by simp) (.refl _)) hcu
  let θ : Semantics.GSubst FN PN := fun w => if Term.var w = DH.v 1 then u else θ0 w
  have hθ1 : (DH.v 1).inst θ = u := by simp [DH.v, Term.inst_var, θ]
  let r := dinvRow
  have hr : r ∈ dhRules T.sig := by
    simp only [dhRules, hD.dh, ↓reduceIte]
    exact (by decide : dinvRow ∈ DH.dhTable.filter NRule.isDestr)
  let g := r.instC (sigSyms T.sig) θ
  have hprems : g.premises = [⟨"KD", true, [.app "inv" [u]]⟩] := by
    simp [g, r, dinvRow, DH.row, DH.kd, DH.iv, NRule.instC, Semantics.Fact.instC, kdFact,
      Term.inst_app, hθ1, cn_app_free hiac hic, hcu]
  have hconcs : g.conclusions = [⟨"KD", true, [u]⟩] := by
    simp [g, r, dinvRow, DH.row, DH.kd, NRule.instC, Semantics.Fact.instC, kdFact, hθ1, hcu]
  have hacts : g.actions = [] := by simp [g, r, dinvRow, DH.row, NRule.instC]
  have href' : g.ref = .destr "_inv" := rfl
  let src : List (Nat × Nat) := [(i0, 0)]
  have hsrcF : ∀ (v : Nat) (c : Nat × Nat), src[v]? = some c →
      dg.conc c = g.premises[v]? ∧ ∃ f, dg.conc c = some f ∧ f.persistent = true := by
    intro v c hv
    rw [hprems]
    match v, hv with
    | 0, hv =>
      simp only [src, List.getElem?_cons_zero, Option.some.injEq] at hv; subst hv
      exact ⟨by simpa using conc_of_kdConc hkd, _, conc_of_kdConc hkd, rfl⟩
    | _ + 1, hv => simp [src] at hv
  have hvars : ∀ w ∈ ruleVars r, Term.var w = DH.v 1 := by
    intro w hw
    simp [ruleVars, r, dinvRow, DH.row, DH.kd, DH.iv, DH.v, kdFact, Term.vars_app,
      Term.vars_var] at hw
    subst hw; rfl
  have hrnd : r ∈ dgRules NDSpec.dh T :=
    nd_mem (ND := NDSpec.dh) (by rw [NDSpec.dh_rules]; exact List.mem_append_right _ (List.mem_append_left _ hr))
  have ok : NodeOk NDSpec.dh T dg g src := by
    refine ⟨?_, ?_, by simp [src, hprems], fun v c hv => (hsrcF v c hv).1, ?_, ?_, ?_, ?_, ?_⟩
    · exact inst_of_vars_msg (T := T) hrnd (θ := θ) h0
        (fun w hw => by have := hvars w hw; simp [DH.v] at this; rw [this])
        (fun w hw => by
          have := hvars w hw
          have hθw : θ w = u := by simp [θ, this]
          rw [hθw]; exact hun.1)
    · intro fa hfa m hm
      rw [hprems, hacts, hconcs] at hfa
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hfa
      rcases hfa with rfl | rfl
      · simp at hm; subst hm; exact hmn.2.1
      · simp at hm; subst hm; exact hun.2.1
    · intro v c hv hlin
      obtain ⟨_, f, hf, hpf⟩ := hsrcF v c hv
      obtain ⟨f', hf', hp'⟩ := hlin
      rw [hf] at hf'; cases hf'; rw [hpf] at hp'; cases hp'
    · intro h; rw [href'] at h; cases h
    · intro m hm; rw [hconcs] at hm; simp at hm
    · intro m hm; rw [hconcs] at hm; simp at hm; subst hm
      exact ⟨fun i h => hnkd ⟨i, h⟩, fun i h => hnku ⟨i, h⟩, hfp⟩
    · intro m hm; rw [hconcs] at hm; simp at hm
  have hI' : InvDH hE (addNode dg g src) := by
    refine hi.inv.add (fun e he => ?_) (fun v c hv => conc_lt (hsrcF v c hv).2.choose_spec.1)
      (fun h => by rw [href'] at h; cases h) ?_ (fun h => by rw [href'] at h; cases h)
      (.inl (by rw [href']; rfl)) (not_forbiddenBP (by rw [href']; rfl) (by rw [href']; rfl))
    · obtain ⟨_, f, hc, hp⟩ := hi.normal.dg1 e he
      exact ⟨conc_lt hc, prem_lt hp⟩
    · intro fa hfa m hm z hz
      rw [hconcs] at hfa
      simp only [List.mem_singleton] at hfa
      subst hfa
      simp only [List.mem_singleton] at hm
      subst hm
      have hz' : z ∈ afactors T.sig.bp (.app "inv" [m] : Msg FN PN) :=
        afactors_arg (by cases T.sig.bp <;> decide) (List.mem_singleton_self _) hz
      exact (hi.inv.avail (i0, 0) _ (conc_of_kdConc hkd) _ (List.mem_singleton_self _) z hz').add
  obtain ⟨hinv, hext⟩ := aInvX_add hi ok (by rw [href']; trivial) (by rw [hacts]; simp)
    (fun v c hv => .inl (hsrcF v c hv).2)
    (by intro m hm; rw [hconcs] at hm; simp at hm)
    (by intro m hm; rw [hconcs] at hm; simp at hm; subst hm; exact hun.1)
    (by intro _ h; rw [href'] at h; exact absurd h (by simp))
    hI'
  rw [pool_filter_eq hi.toAInv (by
    intro c hc
    simp only [src, List.mem_cons, List.not_mem_nil, or_false] at hc
    subst hc
    exact ⟨_, conc_of_kdConc hkd, by simp⟩)] at hinv hext
  exact ⟨_, ⟨hinv, hext⟩, dg.nodes.length, g, addNode_node_len dg g src, hconcs⟩

/-- **`StdExt.kdX` for Diffie-Hellman** (`X = [mult, inv]`): a `KD` node of a product or an
    inverse gives a `KU` node. A product: its factors are known (`FactorAvail`), get `KU`
    nodes (the recursion), and `ku_of_factors` builds it. An inverse `inv(u)`: `u` gets a `KU`
    node (already there, the recursion on a `KD` node, construction without fresh names and
    private symbols, or a `d_inv` node), then a constructor node. -/
theorem kdX_dh (hb : StdBase NDSpec.dh X T (InvDH hE)) {θ0 : Semantics.GSubst FN PN}
    (h0 : θ0.RespectsSorts T.sig) (hD : GraphDH T.sig) (hX : X = ["mult", "inv"])
    (g : FunctionSymbolName) (args : List (Msg FN PN))
    (hXc : ∃ f ∈ X, ∃ bs, Semantics.EqE T.sig.acEquations (.app g args) (.app f bs))
    (ih : ∀ a ∈ args, ∀ m, Tamarin.Sub m a → ∀ (dg : DGraph FN PN) (pool : List (Nat × Nat)),
      AInvX NDSpec.dh T (InvDH hE) dg pool → HasKD dg m →
        ∃ dg', GainsX NDSpec.dh T (InvDH hE) dg dg' pool pool ∧ HasKU dg' m)
    (hnoFP : ∀ m : Msg FN PN, ¬ m.HasFreshPriv T.sig → IrrM T.sig m → m.Built T.sig →
      ∀ (dg : DGraph FN PN) (pool : List (Nat × Nat)), AInvX NDSpec.dh T (InvDH hE) dg pool →
      ∃ dg', GainsX NDSpec.dh T (InvDH hE) dg dg' pool pool ∧ HasKU dg' (cn (sigSyms T.sig) m))
    (dg : DGraph FN PN) (pool : List (Nat × Nat)) (hi : AInvX NDSpec.dh T (InvDH hE) dg pool)
    (hkd : HasKD dg (.app g args)) :
    ∃ dg', GainsX NDSpec.dh T (InvDH hE) dg dg' pool pool ∧ HasKU dg' (.app g args) := by
  have hax := sigAxioms T.sig
  have hmac := hD.mult_ac
  have ⟨hiac, hic⟩ := hD.inv_free
  by_cases hku : HasKU dg (.app g args)
  · exact ⟨dg, GainsX.refl hi, hku⟩
  obtain ⟨i, hkdi⟩ := hkd
  have hmn : NFm T.sig (.app g args) :=
    ⟨hi.built i _ (.inr hkdi), irr_of_kdConc hi.normal hkdi, cn_of_kdConc hi.normal hkdi⟩
  obtain ⟨f, hf, bs, he⟩ := hXc
  have e := cn_eq_of_eqE hax he
  rw [hmn.2.2, cn_app] at e
  rw [hX] at hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl
  · -- a product
    obtain ⟨args', he', -⟩ := cnApp_root (sigSyms T.sig) "mult" (bs.map (cn (sigSyms T.sig)))
    rw [he'] at e
    injection e with hg ha
    subst hg ha
    have hav : ∀ z ∈ factors (.app "mult" args : Msg FN PN), Known dg z := fun z hz =>
      hi.inv.avail (i, 0) _ (conc_of_kdConc hkdi) _ (List.mem_singleton_self _) z
        (by rw [afactors_app]; simp only [↓reduceIte]; exact List.mem_append_left _
              (by simpa [factors_mult] using hz))
    obtain ⟨dg1, hg1, hk1⟩ := realize_list_q
      (fun dg => ∀ z ∈ factors (.app "mult" args : Msg FN PN), Known dg z)
      (fun _ _ _ hq hg z hz => (hq z hz).ext hg.2) (factors (.app "mult" args))
      (fun z hz dg pool hi hq => by
        rcases hq z hz with hk | hk
        · exact ⟨dg, GainsX.refl hi, hk⟩
        · have hz' : z ∈ args.flatMap factors := by simpa [factors_mult] using hz
          obtain ⟨a, ha, hza⟩ := List.mem_flatMap.1 hz'
          exact ih a ha z (sub_of_mem_factors a z hza) dg pool hi hk)
      dg pool hi hav
    obtain ⟨dg2, hg2, hk2⟩ := ku_of_factors hb h0 hD _ _ (.refl _) hmn dg1 pool hg1.1 hk1
    exact ⟨dg2, hg1.trans hg2, hk2⟩
  · -- an inverse
    rw [cnApp_free hiac hic] at e
    injection e with hg ha
    subst hg
    match args, args_length hD.arity_inv hmn.1, ih with
    | [u], _, ih =>
      have hcu : cn (sigSyms T.sig) u = u := by
        have := hmn.2.2
        rw [cn_app_free hiac hic] at this
        simpa using this
      have hun : NFm T.sig u := NFm.sub hmn (.arg (by simp) (.refl _)) hcu
      have hku_u : ∃ dg', GainsX NDSpec.dh T (InvDH hE) dg dg' pool pool ∧ HasKU dg' u := by
        by_cases h1 : HasKU dg u
        · exact ⟨dg, GainsX.refl hi, h1⟩
        by_cases h2 : HasKD dg u
        · exact ih u (by simp) u (.refl _) dg pool hi h2
        by_cases h3 : u.HasFreshPriv T.sig
        · obtain ⟨dg1, hg1, hk1⟩ := kd_dinv h0 hD hi hkdi h3 h2 h1
          obtain ⟨dg2, hg2, hk2⟩ := ih u (by simp) u (.refl _) dg1 pool hg1.1 hk1
          exact ⟨dg2, hg1.trans hg2, hk2⟩
        · obtain ⟨dg1, hg1, hk1⟩ := hnoFP u h3 hun.2.1 hun.1 dg pool hi
          rw [hcu] at hk1
          exact ⟨dg1, hg1, hk1⟩
      obtain ⟨dg1, hg1, hk1⟩ := hku_u
      obtain ⟨dg2, hg2, hk2⟩ := constrX_free hb h0 hE hg1.1 hiac hic
        (hD.ctorConds.2 |> fun h => by simp only [Bool.and_eq_true] at h; exact h.1.2)
        (fun a ha => by simp at ha; subst ha; exact hk1) hmn.2.1
      refine ⟨dg2, hg1.trans hg2, ?_⟩
      rwa [hmn.2.2] at hk2

end Factors

variable {X D : List FunctionSymbolName} {T : Theory} {hE : EqFacts FN PN T.sig}
  (hx : StdExt NDSpec.dh X D T (InvDH hE))
  {θ0 : Semantics.GSubst FN PN} (h0 : θ0.RespectsSorts T.sig) (hpair : pairingOk T.sig = true)

include hx h0 hpair

/-- **A `KU` node of a canonical normal form**: it has one; or a `KD` node (`ku_kd`); or it has
    no fresh names and private symbols (`ku_noFP`); or else a `KD` node can be added (`hadd`,
    given that it is new and has fresh names or private symbols). -/
theorem ku_new {dg : DGraph FN PN} {pool : List (Nat × Nat)}
    (hi : AInvX NDSpec.dh T (InvDH hE) dg pool) {n : Msg FN PN} (hn : NFm T.sig n)
    (hadd : ¬ HasKU dg n → ¬ HasKD dg n → n.HasFreshPriv T.sig →
      ∃ dg', GainsX NDSpec.dh T (InvDH hE) dg dg' pool pool ∧ HasKD dg' n) :
    ∃ dg', GainsX NDSpec.dh T (InvDH hE) dg dg' pool pool ∧ HasKU dg' n := by
  by_cases hku : HasKU dg n
  · exact ⟨dg, GainsX.refl hi, hku⟩
  by_cases hkd : HasKD dg n
  · exact ku_kd hx h0 hE hpair n dg pool hi hkd
  by_cases hfp : n.HasFreshPriv T.sig
  · obtain ⟨dg1, hg1, hkd1⟩ := hadd hku hkd hfp
    obtain ⟨dg2, hg2, hku2⟩ := ku_kd hx h0 hE hpair n dg1 pool hg1.1 hkd1
    exact ⟨dg2, hg1.trans hg2, hku2⟩
  · obtain ⟨dg1, hg1, hku1⟩ := ku_noFP hx h0 hE hpair n hfp hn.2.1 hn.1 dg pool hi
    rw [hn.2.2] at hku1
    exact ⟨dg1, hg1, hku1⟩

/-- **A `d_exp` node of the table**: from a `KD(c ^ d)` node that is no `d_exp`
    node and a `KU(e)` node, `e` not `one`, a `KU` node of the normal form of `(c ^ d) ^ e`, if
    the node is no forbidden exponentiation (else `ku_dexpF`, `Cert/DH/Happ.lean`). -/
theorem ku_dexp (hC : CoverFact T.sig hE)
    (hexp : "exp" ∉ (sigSyms T.sig).ac ∧ "exp" ∉ (sigSyms T.sig).c)
    {dg : DGraph FN PN} {pool : List (Nat × Nat)} (hi : AInvX NDSpec.dh T (InvDH hE) dg pool)
    {c d e : Msg FN PN} {i0 : Nat} (hkd : dg.kdConc i0 (.app "exp" [c, d]))
    (hnd : ∀ g0 : GInst FN PN, dg.nodes[i0]? = some g0 → g0.ref.isDExp = false)
    (hku : HasKU dg e) (he1 : e ≠ .app BuiltinConstant.dhOne [])
    (hb : Msg.Built T.sig (.app "exp" [.app "exp" [c, d], e] : Msg FN PN))
    (hnf : ¬ (dexpNode c d e (nfc hE (.app "exp" [.app "exp" [c, d], e]))).ForbiddenExp T.sig)
    (hnp : ¬ dg.ForbiddenBP T.sig dg.nodes.length
      (dexpNode c d e (nfc hE (.app "exp" [.app "exp" [c, d], e])))) :
    ∃ dg', GainsX NDSpec.dh T (InvDH hE) dg dg' pool pool ∧
      HasKU dg' (nfc hE (.app "exp" [.app "exp" [c, d], e])) := by
  have hbcd : Msg.Built T.sig (.app "exp" [c, d] : Msg FN PN) := by
    exact Msg.Built.sub (.arg (by simp) (.refl _)) hb
  have hnf_cd : NFm T.sig (.app "exp" [c, d]) :=
    ⟨hbcd, irr_of_kdConc hi.normal hkd, cn_of_kdConc hi.normal hkd⟩
  obtain ⟨j, hj⟩ := hku
  have hnf_e : NFm T.sig e :=
    ⟨hi.built j e (.inl hj), irr_of_kuConc hi.normal hj, cn_of_kuConc hi.normal hj⟩
  have hn : NFm T.sig (nfc hE (.app "exp" [.app "exp" [c, d], e])) := nfc_nfm_built hE hb
  refine ku_new hx h0 hpair hi hn (fun hnku hnkd hfp => ?_)
  obtain ⟨r, hr, θ, hθ, hg⟩ := hC h0 c d e hnf_cd hnf_e he1
  obtain ⟨ok, -, -, hI'⟩ := dexp_node hexp hi.toAInv hi.inv hkd hnd ⟨j, hj⟩ hr hθ hg rfl
    hn.2.1 hn.1 hfp hnkd hnku hnf hnp
  obtain ⟨hinv, hext⟩ := aInvX_add hi ok trivial (by simp [dexpNode])
    (by
      intro v cc hv
      match v, hv with
      | 0, hv =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hv; subst hv
        exact .inl ⟨_, conc_of_kdConc hkd, rfl⟩
      | 1, hv =>
        simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hv
        subst hv
        exact .inl ⟨_, kuSrc_spec ⟨j, hj⟩, rfl⟩
      | _ + 2, hv => simp at hv)
    (by intro m hm; simp [dexpNode] at hm)
    (by
      intro m hm
      simp only [dexpNode, List.cons.injEq, Semantics.Fact.mk.injEq, and_true] at hm
      rcases hm with hm | hm
      · exact absurd hm.1 (by decide)
      · rw [← hm.2.2]; exact hn.1)
    (by intro _ h; simp [dexpNode] at h)
    hI'
  rw [pool_filter_eq hi.toAInv (by
    intro cc hc
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hc
    rcases hc with rfl | rfl
    · exact ⟨_, conc_of_kdConc hkd, by simp⟩
    · exact ⟨_, kuSrc_spec ⟨j, hj⟩, by simp⟩)] at hinv hext
  exact ⟨_, ⟨hinv, hext⟩, dg.nodes.length, _, addNode_node_len _ _ _, rfl⟩

end Tamarin.Cert.DH
