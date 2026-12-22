/-
  Realising the attacker's knowledge as nodes.

  Lemmas, for a deduction `ND` and signature with `StdExt` (`Cert/NormalForm/Ext.lean`; the
  fragment `GraphSig` with `NDSpec.std` is one, `GraphSig.stdExt`), that extend a graph with
  `AInvX` by attacker nodes until a message has a `KU` node; the symbols of `X` and `D` are
  `ND`'s own cases (`StdExt.constrX`, `StdExt.kdX`, `happ` of `bk_realizeX`).
  The nodes hold canonical representatives modulo the axioms of AC and commutative symbols
  (`cn`); the left-hand sides of the stated equations have no such symbol (`StdExt.avoid`),
  so their instances by canonical values are canonical (`cn_inst_tavoid`).
  * `ku_noFP`: a message without fresh names and private symbols, by constructions;
  * `ku_kd`: a message with a `KD` node, by coercion; pairs are split with `d_0_fst` and
    `d_0_snd` and unions into their elements, and constructed again (`kuCtor`);
  * `ku_part`: any part of the flattening of an application of an element symbol with a `KU`
    node: from parts of the arguments of a construction, or by the element rule (`elemRule`)
    from the `KD` node it is coerced from;
  * `walk_dg`: at a root redex, the non-ground right-hand side, walking down the
    left-hand side through the graph: a constructed message gives its arguments, a coerced
    one is deconstructed by the destruction rule at that depth (the hard case,
    where a message that already has `KU` must not get `KD`, is the first of these).
  The pool of fresh names stays as it is in all of them.
  * `bk_realize`: every message the attacker knows (`BK`) gets a `KU` node of the canonical
    normal form of its class (`nfc`), given the resources `ResO` and `ResF`.
-/
import TamarinCertCore.NormalForm.Ctor
import TamarinShared.Equations.ConvergentCheck
import TamarinShared.Equations.NormaliseMultiset

namespace Tamarin.Cert.NormalForm

open Tamarin.Semantics Tamarin.Cert

set_option linter.unusedSimpArgs false

variable {FN PN : Type} [PubConst PN] [DecidableEq FN] [DecidableEq PN] {ND : NDSpec}
  {X D : List FunctionSymbolName} {I : DGraph FN PN → Prop}

/-! ## Messages built from the signature -/

omit [DecidableEq FN] [DecidableEq PN] in
theorem sub_inst_var (θ : Semantics.GSubst FN PN) :
    ∀ (t : TheoryTerm) (v : Var), v ∈ t.vars → Sub (θ v) (t.inst θ) := by
  intro t
  induction t using Term.ind' with
  | hvar x => intro v hv; simp [Term.vars_var, Term.vars_pub, Term.vars_app] at hv; subst hv; simp only [Term.inst_var, Term.inst_pub, Term.inst_app]; exact .refl _
  | hconst c => intro v hv; simp [Term.vars_var, Term.vars_pub, Term.vars_app] at hv
  | happ f args ih =>
    intro v hv
    simp only [Term.vars_var, Term.vars_pub, Term.vars_app, List.mem_flatMap] at hv
    obtain ⟨a, ha, hva⟩ := hv
    simp only [Term.inst_var, Term.inst_pub, Term.inst_app]
    exact .arg (List.mem_map_of_mem ha) (ih a ha v hva)

omit [PubConst PN] [DecidableEq FN] [DecidableEq PN] in
/-- The canonical representative of an application is that of the application of the
    canonical representatives. -/
theorem cn_app_cn {S : ACSyms} {AC : List Equation} (h : ACAxioms S AC) (f : FunctionSymbolName)
    (args : List (Msg FN PN)) : cn S (.app f (args.map (cn S))) = cn S (.app f args) := by
  rw [cn_app, cn_app, List.map_map]
  congr 1
  exact List.map_congr_left (fun a _ => cn_idem h a)

omit [PubConst PN] [DecidableEq FN] [DecidableEq PN] in
/-- A message with a symbol without axioms at its root that is the canonical representative
    of an application of canonical messages is that application. -/
theorem shape_free {S : ACSyms} {g g' : FunctionSymbolName} {xs args' : List (Msg FN PN)}
    (hg1 : g ∉ S.ac) (hg2 : g ∉ S.c) (he : Semantics.Term.app g xs = cn S (.app g' args'))
    (hc : ∀ a ∈ args', cn S a = a) : g = g' ∧ xs = args' := by
  have he' := he
  rw [cn_app] at he
  obtain ⟨as, h1, _⟩ := cnApp_root S g' (args'.map (cn S))
  rw [h1] at he
  simp only [Semantics.Term.app.injEq] at he
  obtain ⟨rfl, -⟩ := he
  rw [cn_app_free hg1 hg2] at he'
  simp only [Semantics.Term.app.injEq, true_and] at he'
  refine ⟨rfl, ?_⟩
  rw [he']
  conv => rhs; rw [← List.map_id args']
  exact List.map_congr_left (fun a ha => hc a ha)

/-! ## Realising lists -/

omit [DecidableEq FN] [DecidableEq PN] in
/-- Realise `KU` nodes for every message of a list, one after the other, for graphs with a
    property that later nodes keep. -/
theorem realize_list_q {T : Theory} (Q : DGraph FN PN → Prop)
    (hQ : ∀ (dg dg' : DGraph FN PN) (p : List (Nat × Nat)), Q dg → GainsX ND T I dg dg' p p → Q dg')
    (l : List (Msg FN PN))
    (h : ∀ a ∈ l, ∀ (dg : DGraph FN PN) (pool : List (Nat × Nat)), AInvX ND T I dg pool → Q dg →
      ∃ dg', GainsX ND T I dg dg' pool pool ∧ HasKU dg' a) :
    ∀ (dg : DGraph FN PN) (pool : List (Nat × Nat)), AInvX ND T I dg pool → Q dg →
      ∃ dg', GainsX ND T I dg dg' pool pool ∧ ∀ a ∈ l, HasKU dg' a := by
  induction l with
  | nil => intro dg pool hi _; exact ⟨dg, GainsX.refl hi, by simp⟩
  | cons a l ih =>
    intro dg pool hi hq
    obtain ⟨dg1, hg1, hk1⟩ := h a (by simp) dg pool hi hq
    obtain ⟨dg2, hg2, hk2⟩ := ih (fun b hb => h b (List.mem_cons_of_mem _ hb)) dg1 pool hg1.1
      (hQ dg dg1 pool hq hg1)
    refine ⟨dg2, hg1.trans hg2, ?_⟩
    intro b hb
    rcases List.mem_cons.1 hb with rfl | hb
    · exact hg2.2.hasKU hk1
    · exact hk2 b hb

omit [DecidableEq FN] [DecidableEq PN] in
/-- Realise `KU` nodes for every message of a list, one after the other. -/
theorem realize_list {T : Theory} (l : List (Msg FN PN))
    (h : ∀ a ∈ l, ∀ (dg : DGraph FN PN) (pool : List (Nat × Nat)), AInvX ND T I dg pool →
      ∃ dg', GainsX ND T I dg dg' pool pool ∧ HasKU dg' a) :
    ∀ (dg : DGraph FN PN) (pool : List (Nat × Nat)), AInvX ND T I dg pool →
      ∃ dg', GainsX ND T I dg dg' pool pool ∧ ∀ a ∈ l, HasKU dg' a :=
  fun dg pool hi => realize_list_q (fun _ => True) (fun _ _ _ _ _ => trivial) l
    (fun a ha dg pool hi _ => h a ha dg pool hi) dg pool hi trivial

section

variable {T : Theory} (hx : StdExt ND X D T I)
  {θ0 : Semantics.GSubst FN PN} (h0 : θ0.RespectsSorts T.sig)

include hx h0

/-- Numeric knowledge is public independently of constructor declarations. -/
theorem ku_number {dg : DGraph FN PN} {pool : List (Nat × Nat)}
    (hi : AInvX ND T I dg pool) {a : Msg FN PN} (hn : T.sig.nat) (ha : a.IsNat) :
    ∃ dg', GainsX ND T I dg dg' pool pool ∧ HasKU dg' (cn (sigSyms T.sig) a) := by
  by_cases hk : HasKU dg (cn (sigSyms T.sig) a)
  · exact ⟨dg, GainsX.refl hi, hk⟩
  have hnum := (isNat_of_eqE (sigAxioms T.sig) (eqE_cn (sigAxioms T.sig) a)).mp ha
  obtain ⟨dg', hg, g, hnodes, _, hc⟩ := add_public_node hx.toStdBase h0 hi
    (.inr ⟨hn,hnum⟩) (cn_idem (sigAxioms T.sig) _) hk
  exact ⟨dg', hg, dg.nodes.length, g, by rw [hnodes]; simp, hc⟩

/-- **Constructing** a message without fresh names and private symbols: a `KU` node of its
    canonical representative. -/
theorem ku_noFP (hE : EqFacts FN PN T.sig) (hpair : pairingOk T.sig = true) : ∀ m : Msg FN PN, ¬ m.HasFreshPriv T.sig →
    IrrM T.sig m → m.Built T.sig → ∀ (dg : DGraph FN PN) (pool : List (Nat × Nat)), AInvX ND T I dg pool →
      ∃ dg', GainsX ND T I dg dg' pool pool ∧ HasKU dg' (cn (sigSyms T.sig) m) := by
  intro m
  induction m using Semantics.Msg.ind with
  | hpub p =>
    intro _ _ _ dg pool hi
    rw [cn_pub]
    by_cases hk : HasKU dg (.pub p)
    · exact ⟨dg, GainsX.refl hi, hk⟩
    · exact add_pub hx.toStdBase h0 hi p hk
  | hfresh n => intro h; exact absurd (.fresh n) h
  | happ f args ih =>
    intro h hirr hb dg pool hi
    by_cases num : T.sig.nat = true ∧ Msg.IsNat (.app f args)
    · exact ku_number hx h0 hi num.1 num.2
    have hpub : canApply T.sig f args.length = true := by
      cases hp : canApply T.sig f args.length
      · exact absurd (.priv f args hp num) h
      · rfl
    have hab : ∀ a ∈ args, a.Built T.sig := built_app_args hb
    obtain ⟨dg1, hg1, hk1⟩ := realize_list (args.map (cn (sigSyms T.sig))) (fun a' ha' dg pool hi => by
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 ha'
      exact ih a ha (fun hfa => h (.arg f args a ha hfa)) (hirr.sub (.arg ha (.refl a))) (hab a ha)
        dg pool hi) dg pool hi
    rw [← cn_app_cn (sigAxioms T.sig)]
    obtain ⟨dg2, hg2, hk2⟩ := ku_constr hx h0 hE hpair hg1.1 (by simpa using hpub) hk1
      (hirr.congr (eqE_app_congr f (cn (sigSyms T.sig)) [] args
        (fun a _ => eqE_cn (sigAxioms T.sig) a)))
    exact ⟨dg2, hg1.trans hg2, hk2⟩

omit hx h0 [PubConst PN] [DecidableEq FN] [DecidableEq PN] in
/-- The variables of `d_0_fst` and `d_0_snd`. -/
theorem ruleVars_d0 {r : NRule} (hr : r = d0fst ∨ r = d0snd) {v : Var} (hv : v ∈ ruleVars r) :
    v = ⟨"x.0", .msg⟩ ∨ v = ⟨"x.1", .msg⟩ := by
  rcases hr with rfl | rfl <;>
    simp [ruleVars, d0fst, d0snd, kdFact, x0, x1, Term.vars_var, Term.vars_pub, Term.vars_app] at hv <;>
    first
      | exact .inl hv
      | exact .inr hv
      | (rcases hv with h | h <;> simp [h])
      | (rcases hv with h | h | h <;> simp [h])

/-- `ku_kd` for the subterms of a message (the induction is on the message; the elements of
    a union are not its arguments). -/
theorem ku_kd_sub (hE : EqFacts FN PN T.sig) (hpair : pairingOk T.sig = true) : ∀ m0 : Msg FN PN,
    ∀ m : Msg FN PN, Sub m m0 →
    ∀ (dg : DGraph FN PN) (pool : List (Nat × Nat)), AInvX ND T I dg pool → HasKD dg m →
      ∃ dg', GainsX ND T I dg dg' pool pool ∧ HasKU dg' m := by
  have hax := sigAxioms T.sig
  intro m0
  induction m0 using Semantics.Msg.ind with
  | hpub p =>
    intro m hs dg pool hi ⟨i, hkd⟩
    cases hs
    by_cases hk : HasKU dg (.pub p)
    · exact ⟨dg, GainsX.refl hi, hk⟩
    · exact add_coerce hx.toStdBase h0 hi hkd (fun f _ args he => by cases eqE_pub hax he) hk
  | hfresh n =>
    intro m hs dg pool hi ⟨i, hkd⟩
    cases hs
    by_cases hk : HasKU dg (.fresh n)
    · exact ⟨dg, GainsX.refl hi, hk⟩
    · exact add_coerce hx.toStdBase h0 hi hkd (fun f _ args he => by cases eqE_fresh hax he) hk
  | happ f args ih =>
    intro m hs
    by_cases hsm : m ≠ .app f args
    · rcases sub_app_iff.1 hs with h | ⟨a', ha', hsa⟩
      · exact absurd h hsm
      · exact ih a' ha' m hsa
    have hsm := Classical.not_not.1 hsm
    subst hsm
    intro dg pool hi ⟨i, hkd⟩
    by_cases hk : HasKU dg (.app f args)
    · exact ⟨dg, GainsX.refl hi, hk⟩
    have hirr := irr_of_kdConc hi.normal hkd
    have hb := hi.built i _ (.inr hkd)
    have hcnp := cn_of_kdConc hi.normal hkd
    by_cases hXc : ∃ f' ∈ X, ∃ bs,
        Semantics.EqE T.sig.acEquations (Semantics.Term.app f args : Msg FN PN) (.app f' bs)
    · -- an application of a symbol of `X`: the deduction's own case
      exact hx.kdX h0 f args hXc ih (ku_noFP hx h0 hE hpair) dg pool hi ⟨i, hkd⟩
    by_cases hct : ¬ ∃ f' ∈ ctorOnly T.sig, ∃ x y,
        Semantics.EqE T.sig.acEquations (Semantics.Term.app f args : Msg FN PN) (.app f' [x, y])
    · -- not an application of a symbol of `ND.ctorOnly`: coerced
      refine add_coerce hx.toStdBase h0 hi hkd (fun f' hf' bs he => ?_) hk
      rcases hx.ext.ctor_cases hf' with hf' | hf'
      · have h2 := ctorOnly_two hf' hb he
        match bs, h2, he with
        | [x, y], _, he => exact hct ⟨f', hf', x, y, he⟩
      · exact hXc ⟨f', hf', bs, he⟩
    obtain ⟨f', hf', x, y, he⟩ := Classical.not_not.1 hct
    obtain ⟨a, b, hab⟩ := eqE_canon_bin hax hcnp he
    simp only [Semantics.Term.app.injEq] at hab
    obtain ⟨rfl, rfl⟩ := hab
    clear he x y
    rcases ctorOnly_cases hf' with rfl | ⟨rfl, hms, hpu⟩
    · -- a pair: the components, then the pair constructor
      have hirr := irr_of_kdConc hi.normal hkd
      have hb := hi.built i _ (.inr hkd)
      have hcnp := cn_of_kdConc hi.normal hkd
      have hcnab : cn (sigSyms T.sig) a = a ∧ cn (sigSyms T.sig) b = b := by
        have := hcnp
        rw [cn_app_free (pair_free hx.avoid hpair).1 (pair_free hx.avoid hpair).2] at this
        simpa using this
      -- `KU` of a component, from the `KD` node of the pair
      have comp : ∀ (r : NRule) (nm : String) (t1 : TheoryTerm), r ∈ ndRules T.sig → r.ref = .destr nm →
          r.rule.premises = [kdFact (.app "pair" [x0, x1])] → r.rule.actions = [] →
          r.rule.conclusions = [kdFact t1] → (r = d0fst ∨ r = d0snd) →
          (t1.inst (pairVal a b) = a ∨ t1.inst (pairVal a b) = b) →
          ∀ (dg' : DGraph FN PN), AInvX ND T I dg' pool → HasKD dg' (.app "pair" [a, b]) →
            ∃ dg'', GainsX ND T I dg' dg'' pool pool ∧ HasKU dg'' (t1.inst (pairVal a b)) := by
        intro r nm t1 hr href hp ha hc hd ht1 dg' hi' ⟨j, hkd'⟩
        have hcm : t1.inst (pairVal a b) ∈ [a, b] := by rcases ht1 with h | h <;> simp [h]
        have hsub : Sub (t1.inst (pairVal a b)) (.app "pair" [a, b]) := .arg hcm (.refl _)
        have hci : IrrM T.sig (t1.inst (pairVal a b)) := hirr.sub hsub
        have hcc : cn (sigSyms T.sig) (t1.inst (pairVal a b)) = t1.inst (pairVal a b) := by
          rcases ht1 with h | h <;> rw [h]
          · exact hcnab.1
          · exact hcnab.2
        have hcb : (t1.inst (pairVal a b)).Built T.sig := Msg.Built.sub hsub hb
        by_cases hk1 : HasKU dg' (t1.inst (pairVal a b))
        · exact ⟨dg', GainsX.refl hi', hk1⟩
        by_cases hk2 : HasKD dg' (t1.inst (pairVal a b))
        · exact ih _ hcm _ (.refl _) dg' pool hi' hk2
        by_cases hfp : ¬ (t1.inst (pairVal a b)).HasFreshPriv T.sig
        · obtain ⟨dg'', hg'', hk''⟩ := ku_noFP hx h0 hE hpair _ hfp hci hcb dg' pool hi'
          rw [hcc] at hk''
          exact ⟨dg'', hg'', hk''⟩
        have hfp := Classical.not_not.1 hfp
        have hkd0 : dg'.kdConc j (cn (sigSyms T.sig) ((Term.app "pair" [x0, x1]).inst (pairVal a b))) := by
          simpa [Term.inst_var, Term.inst_pub, Term.inst_app, pairVal, x0, x1, hcnp] using hkd'
        obtain ⟨dg3, hg3, hk3⟩ := add_destr hx.toStdBase h0 hi' (.inl hr) href (kus := []) (by simpa using hp) ha hc
          (fun v hv => by rcases ruleVars_d0 hd hv with rfl | rfl <;> rfl) (pairVal a b)
          (fun v hv => by
            rcases ruleVars_d0 hd hv with rfl | rfl
            · simpa [pairVal] using Msg.Built.sub (.arg (by simp) (.refl a)) hb
            · simpa [pairVal] using Msg.Built.sub (.arg (by simp) (.refl b)) hb)
          hkd0 (by simp) (by rw [hcc]; exact hfp) (by rw [hcc]; exact hci) (by rw [hcc]; exact hcb)
          (by rw [hcc]; exact hk2) (by rw [hcc]; exact hk1)
          (fun _ h => by subst h; rcases hd with rfl | rfl <;> simp [d0fst, d0snd] at href)
        rw [hcc] at hk3
        obtain ⟨dg4, hg4, hk4⟩ := ih _ hcm _ (.refl _) dg3 pool hg3.1 hk3
        exact ⟨dg4, hg3.trans hg4, hk4⟩
      obtain ⟨dga, hga, hka⟩ := comp d0fst "_0_fst" x0 (d0fst_mem hpair) rfl rfl rfl rfl (.inl rfl)
        (.inl (by simp [Term.inst_var, Term.inst_pub, Term.inst_app, pairVal, x0])) dg hi ⟨i, hkd⟩
      obtain ⟨dgb, hgb, hkb⟩ := comp d0snd "_0_snd" x1 (d0snd_mem hpair) rfl rfl rfl rfl (.inr rfl)
        (.inr (by simp [Term.inst_var, Term.inst_pub, Term.inst_app, pairVal, x1])) dga hga.1 (hga.2.hasKD ⟨i, hkd⟩)
      have hka' : HasKU dgb a := by
        have := hgb.2.hasKU hka; simpa [Term.inst_var, Term.inst_pub, Term.inst_app, pairVal, x0] using this
      have hkb' : HasKU dgb b := by simpa [Term.inst_var, Term.inst_pub, Term.inst_app, pairVal, x1] using hkb
      have hpp : canApply T.sig "pair" [a, b].length = true := pair_canApply hx.destrAvoid hpair
      obtain ⟨dgc, hgc, hkc⟩ := ku_constr hx h0 hE hpair hgb.1 hpp
        (by intro c hc; simp at hc; rcases hc with rfl | rfl <;> assumption) hirr
      rw [hcnp] at hkc
      exact ⟨dgc, (hga.trans hgb).trans hgc, hkc⟩
    · -- a union: its elements by the element rule, then every part of it by construction
      have hfac := union_ac hms
      have hun : unfoldAC "union" (Semantics.Term.app "union" [a, b] : Msg FN PN) =
          unfoldAC "union" a ++ unfoldAC "union" b := unfoldAC_bin _ a b
      have hLlen : 2 ≤ (unfoldAC "union" (Semantics.Term.app "union" [a, b] : Msg FN PN)).length := by
        rw [hun, List.length_append]
        have h1 := List.length_pos_iff.2 (unfoldAC_ne_nil "union" a)
        have h2 := List.length_pos_iff.2 (unfoldAC_ne_nil "union" b)
        omega
      have hsym : T.sig.hasSym "union" 2 = true := hasSym_of_isPublic (isPublic_of_canApply hpu)
      -- `KU` of an element, from the `KD` node of the union
      have elem : ∀ z ∈ unfoldAC "union" (Semantics.Term.app "union" [a, b] : Msg FN PN),
          ∀ (dg' : DGraph FN PN) (pool : List (Nat × Nat)), AInvX ND T I dg' pool →
          HasKD dg' (.app "union" [a, b]) →
          ∃ dg'', GainsX ND T I dg' dg'' pool pool ∧ HasKU dg'' z := by
        intro z hz dg' pool hi' ⟨j, hkd'⟩
        have hzsub : Sub z (.app "union" [a, b]) := unfoldAC_sub "union" _ z hz
        have hzarg : ∃ c ∈ [a, b], Sub z c := by
          rw [hun] at hz
          rcases List.mem_append.1 hz with h | h
          · exact ⟨a, by simp, unfoldAC_sub "union" a z h⟩
          · exact ⟨b, by simp, unfoldAC_sub "union" b z h⟩
        obtain ⟨c, hc, hzc⟩ := hzarg
        have hcz : cn (sigSyms T.sig) z = z := by
          refine cn_unfoldAC hax hfac (.app "union" [a, b]) z ?_
          rw [hcnp]; exact hz
        have hzi : IrrM T.sig z := hirr.sub hzsub
        have hzb : z.Built T.sig := Msg.Built.sub hzsub hb
        by_cases h1 : HasKU dg' z
        · exact ⟨dg', GainsX.refl hi', h1⟩
        by_cases h2 : HasKD dg' z
        · exact ih c hc z hzc dg' pool hi' h2
        by_cases hfp : ¬ z.HasFreshPriv T.sig
        · obtain ⟨dg'', hg'', hk''⟩ := ku_noFP hx h0 hE hpair _ hfp hzi hzb dg' pool hi'
          rw [hcz] at hk''
          exact ⟨dg'', hg'', hk''⟩
        have hfp := Classical.not_not.1 hfp
        obtain ⟨p, q, hpq⟩ := List.append_of_mem hz
        have hR : p ++ q ≠ [] := by
          intro h
          have := congrArg List.length hpq
          rw [List.length_append, List.length_cons] at this
          have h3 := congrArg List.length h
          simp only [List.length_append, List.length_nil] at h3
          omega
        let θ : Semantics.GSubst FN PN := fun v => if v = ⟨"x", .msg⟩ then z else foldAC "union" (p ++ q)
        have ht0 : cn (sigSyms T.sig) ((Term.app "union" [vx, vy] : TheoryTerm).inst θ) =
            .app "union" [a, b] := by
          have e0 : (Term.app "union" [vx, vy] : TheoryTerm).inst θ =
              .app "union" [z, foldAC "union" (p ++ q)] := by
            simp [vx, vy, Term.inst_app, Term.inst_var, θ]
          rw [e0, ← hcnp]
          exact cn_eq_of_eqE hax (.trans (.symm (foldAC_append hax hfac (l1 := [z]) (by simp) hR))
            (.trans (foldAC_perm hax hfac (by rw [hpq]; show (z :: (p ++ q)).Perm (p ++ z :: q); exact List.perm_middle.symm))
              (foldAC_unfoldAC hax hfac _)))
        have ht1 : (vx : TheoryTerm).inst θ = z := by simp [vx, Term.inst_var, θ]
        have hbR : (foldAC "union" (p ++ q)).Built T.sig := built_foldAC hsym _ hR (fun w hw =>
          Msg.Built.sub (unfoldAC_sub "union" _ w (by
            rw [hpq]
            rcases List.mem_append.1 hw with h | h
            · exact List.mem_append_left _ h
            · exact List.mem_append_right _ (List.mem_cons_of_mem _ h))) hb)
        obtain ⟨dg1, hg1, hk1⟩ := add_destr hx.toStdBase h0 hi' (r := elemRule "_union" "union")
          (.inl (List.mem_append_right _ (List.mem_append_left _ (by simp [hms]))))
          (nm := "_union") rfl
          (t0 := .app "union" [vx, vy]) (t1 := vx) (kus := []) rfl rfl rfl
          (fun v hv => by
            simp [ruleVars, elemRule, kdFact, vx, vy, Term.vars_var, Term.vars_app] at hv
            rcases hv with rfl | rfl | rfl <;> rfl)
          θ
          (fun v _ => by
            simp only [θ]
            split
            · exact hzb
            · exact hbR)
          (i := j) (by rw [ht0]; exact hkd') (by simp)
          (by rw [ht1, hcz]; exact hfp) (by rw [ht1, hcz]; exact hzi) (by rw [ht1, hcz]; exact hzb)
          (by rw [ht1, hcz]; exact h2) (by rw [ht1, hcz]; exact h1)
          (fun _ _ x y => by
            rw [ht1, hcz]
            exact not_eqE_bin_of_notBin hax hfac hcz (unfoldAC_notBin _ _ z hz) x y)
        rw [ht1, hcz] at hk1
        obtain ⟨dg2, hg2, hk2⟩ := ih c hc z hzc dg1 pool hg1.1 hk1
        exact ⟨dg2, hg1.trans hg2, hk2⟩
      obtain ⟨dg1, hg1, hk1⟩ := realize_list_q (fun d => HasKD d (.app "union" [a, b]))
        (fun d d' p hq hg => hg.2.hasKD hq) _ elem dg pool hi ⟨i, hkd⟩
      obtain ⟨dg2, hg2, hk2⟩ := ku_union_of_irr hx.toStdBase h0 hE
        (hx.elemIrr "union" (by simp [elemSyms, hms])) hfac hpu _ dg1 pool hg1.1
        (fun z hz => ⟨hk1 z hz, unfoldAC_notBin "union" _ z hz⟩)
      have := hk2 _ [] (unfoldAC_ne_nil "union" _) (by rw [List.append_nil])
      rw [cn_foldAC_perm hax hfac (.refl _), hcnp] at this
      exact ⟨dg2, hg1.trans hg2, this⟩

/-- **Coercing** a message with a `KD` node. A pair is split with `d_0_fst` and `d_0_snd` and
    constructed from its components; a multiset union (if it is a public symbol) is split
    into its elements with the element rule and constructed from them, with all its parts
    (`ku_union`): applications of the symbols of `ctorOnly` are not coerced. -/
theorem ku_kd (hE : EqFacts FN PN T.sig) (hpair : pairingOk T.sig = true) : ∀ m : Msg FN PN,
    ∀ (dg : DGraph FN PN) (pool : List (Nat × Nat)), AInvX ND T I dg pool → HasKD dg m →
      ∃ dg', GainsX ND T I dg dg' pool pool ∧ HasKU dg' m :=
  fun m => ku_kd_sub hx h0 hE hpair m m (.refl m)

/-- **Parts of an application of an element symbol.** From a `KU` node of a message, a `KU`
    node of the canonical nested application of any non-empty part of its flattening: by
    construction from parts of the arguments if the node is a construction, by the element
    rule if it is coerced from a `KD` node. -/
theorem ku_part (hE : EqFacts FN PN T.sig) (hpair : pairingOk T.sig = true)
    {f : FunctionSymbolName} (hf : f ∈ elemSyms T.sig) (hsym : T.sig.hasSym f 2 = true) :
    ∀ (n : Nat) (m : Msg FN PN) (dg : DGraph FN PN) (pool : List (Nat × Nat)), AInvX ND T I dg pool →
      HasKU dg m → (unfoldAC f m).length ≤ n →
      ∀ E' R : List (Msg FN PN), E' ≠ [] → (E' ++ R).Perm (unfoldAC f m) →
      ∃ dg', GainsX ND T I dg dg' pool pool ∧ HasKU dg' (cn (sigSyms T.sig) (foldAC f E')) := by
  have hfac := elemSyms_ac hf
  have hax := sigAxioms T.sig
  by_cases hfc : f ∈ ND.ctorOnly T.sig
  · -- a symbol of `ND.ctorOnly`: the parts have `KU` nodes (`kuCtor`)
    intro n m dg pool hi hku _ E' R hE' hp
    exact ⟨dg, GainsX.refl hi, closed_of_kuCtor hi.normal hfc hfac hku hE' hp⟩
  intro n
  induction n with
  | zero =>
    intro m dg pool _ _ hlen
    exact absurd (List.length_eq_zero_iff.1 (Nat.le_zero.1 hlen)) (unfoldAC_ne_nil f m)
  | succ n ih =>
    intro m dg pool hi hku hlen E' R hE' hp
    obtain ⟨k, hk⟩ := hku
    have hcnm := cn_of_kuConc hi.normal hk
    have hirrm := irr_of_kuConc hi.normal hk
    have hbm := hi.built k m (.inl hk)
    by_cases hR : R = []
    · subst hR
      rw [List.append_nil] at hp
      rw [cn_foldAC_perm hax hfac hp, hcnm]
      exact ⟨dg, GainsX.refl hi, k, hk⟩
    have hlen2 : 2 ≤ (unfoldAC f m).length := by
      rw [← hp.length_eq, List.length_append]
      have h1 := List.length_pos_iff.2 hE'
      have h2 := List.length_pos_iff.2 hR
      omega
    obtain ⟨x, y, rfl⟩ := unfoldAC_long hlen2
    have part_irr : ∀ l : List (Msg FN PN), l ≠ [] → (∀ z ∈ l, z ∈ E' ++ R) →
        IrrM T.sig (cn (sigSyms T.sig) (foldAC f l)) := fun l hl' hs =>
      (irrM_foldAC_of (hx.elemIrr f hf) l hl' (fun z hz =>
        hirrm.sub (unfoldAC_sub f _ z (hp.subset (hs z hz))))).cn hax
    have part_b : ∀ l : List (Msg FN PN), l ≠ [] → (∀ z ∈ l, z ∈ E' ++ R) →
        (cn (sigSyms T.sig) (foldAC f l)).Built T.sig := fun l hl' hs =>
      hE.cnBuilt _ (built_foldAC hsym l hl' (fun z hz =>
        Msg.Built.sub (unfoldAC_sub f _ z (hp.subset (hs z hz))) hbm))
    rcases hi.shape k _ hk with hatom | ⟨_, he⟩ | ⟨g, args, he, hpub, hargs⟩ | ⟨⟨i0, hkd0⟩, _⟩
    · rcases hatom.app with h | ⟨hn,rfl⟩
      · cases h
      · exact absurd hf (hx.noNatElem hn)
    · cases he
    · -- a construction: parts of the arguments
      have hargc : ∀ a ∈ args, cn (sigSyms T.sig) a = a := fun a ha => by
        obtain ⟨ia, hia⟩ := hargs a ha; exact cn_of_kuConc hi.normal hia
      have hmap : args.map (cn (sigSyms T.sig)) = args := by
        conv => rhs; rw [← List.map_id args]
        exact List.map_congr_left hargc
      rw [cn_app, hmap] at he
      obtain ⟨as, h1, h1l⟩ := cnApp_root (sigSyms T.sig) g args
      have hgf : g = f := by
        have := he.trans h1
        simp only [Semantics.Term.app.injEq] at this
        exact this.1.symm
      subst hgf
      have hal : args.length = 2 := by
        have := he.trans h1
        simp only [Semantics.Term.app.injEq, true_and] at this
        rw [← h1l, ← this]; rfl
      match args, hal, he, hpub, hargs with
      | [c, d], _, he, hpub, hargs =>
        have hun : unfoldAC g (.app g [x, y]) = pickPerm (unfoldAC g c ++ unfoldAC g d) := by
          rw [he]; exact unfoldAC_cnApp_ac hfac c d
        have hp' : (E' ++ R).Perm (unfoldAC g c ++ unfoldAC g d) :=
          hp.trans (hun ▸ pickPerm_perm _)
        obtain ⟨a1, a2, b1, b2, h1, h2, h3, h4⟩ := perm_append_split E' R _ _ hp'
        have hlsum : (unfoldAC g (.app g [x, y])).length =
            (unfoldAC g c).length + (unfoldAC g d).length := by
          rw [hun, (pickPerm_perm _).length_eq, List.length_append]
        have hlc := List.length_pos_iff.2 (unfoldAC_ne_nil g c)
        have hld := List.length_pos_iff.2 (unfoldAC_ne_nil g d)
        have hkc : HasKU dg c := hargs c (by simp)
        have hkd : HasKU dg d := hargs d (by simp)
        have htgt : cn (sigSyms T.sig) (foldAC g E') = cn (sigSyms T.sig) (foldAC g (a1 ++ b1)) :=
          cn_eq_of_eqE hax (foldAC_perm hax hfac h3)
        rw [htgt]
        by_cases ha1 : a1 = []
        · subst ha1
          have hb1 : b1 ≠ [] := by
            rintro rfl
            exact hE' (List.perm_nil.1 h3)
          exact ih d dg pool hi hkd (by omega) b1 b2 hb1 h2.symm
        by_cases hb1 : b1 = []
        · subst hb1
          rw [List.append_nil]
          exact ih c dg pool hi hkc (by omega) a1 a2 ha1 h1.symm
        obtain ⟨dg1, hg1, hk1⟩ := ih c dg pool hi hkc (by omega) a1 a2 ha1 h1.symm
        obtain ⟨dg2, hg2, hk2⟩ := ih d dg1 pool hg1.1 (hg1.2.hasKU hkd) (by omega) b1 b2 hb1 h2.symm
        have hsub1 : ∀ z ∈ a1, z ∈ E' ++ R := fun z hz =>
          List.mem_append_left _ (h3.symm.subset (List.mem_append_left _ hz))
        have hsub2 : ∀ z ∈ b1, z ∈ E' ++ R := fun z hz =>
          List.mem_append_left _ (h3.symm.subset (List.mem_append_right _ hz))
        have hcomb : cn (sigSyms T.sig) (.app g [cn (sigSyms T.sig) (foldAC g a1),
            cn (sigSyms T.sig) (foldAC g b1)]) = cn (sigSyms T.sig) (foldAC g (a1 ++ b1)) :=
          cn_eq_of_eqE hax (.trans (eqE_bin g (.symm (eqE_cn hax _)) (.symm (eqE_cn hax _)))
            (.symm (foldAC_append hax hfac ha1 hb1)))
        rw [← hcomb]
        by_cases hex : HasKU dg2 (cn (sigSyms T.sig) (.app g [cn (sigSyms T.sig) (foldAC g a1),
            cn (sigSyms T.sig) (foldAC g b1)]))
        · exact ⟨dg2, hg1.trans hg2, hex⟩
        · obtain ⟨dg3, hg3, hk3⟩ := add_constr hx.toStdBase h0 hE hg2.1 (f := g)
            (args := [cn (sigSyms T.sig) (foldAC g a1), cn (sigSyms T.sig) (foldAC g b1)])
            (by simpa using hpub)
            (by
              intro a ha
              simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
              rcases ha with rfl | rfl
              · exact hg2.2.hasKU hk1
              · exact hk2)
            (hx.elemIrr _ hf _ (by
              intro a ha
              simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
              rcases ha with rfl | rfl
              · exact part_irr a1 ha1 hsub1
              · exact part_irr b1 hb1 hsub2)) hex
            (fun f' hf' args' he => absurd ((eqE_cn_root hax he).1 ▸ hf') hfc)
          exact ⟨dg3, (hg1.trans hg2).trans hg3, hk3⟩
    · -- coerced from a `KD` node: the element rule
      have hsubE : ∀ z ∈ E', z ∈ E' ++ R := fun z hz => List.mem_append_left _ hz
      have hAirr := part_irr E' hE' hsubE
      have hAb := part_b E' hE' hsubE
      by_cases h1 : HasKU dg (cn (sigSyms T.sig) (foldAC f E'))
      · exact ⟨dg, GainsX.refl hi, h1⟩
      by_cases hfp : ¬ (cn (sigSyms T.sig) (foldAC f E')).HasFreshPriv T.sig
      · obtain ⟨dg', hg', hk'⟩ := ku_noFP hx h0 hE hpair _ hfp hAirr hAb dg pool hi
        rw [cn_idem hax] at hk'
        exact ⟨dg', hg', hk'⟩
      have hfp := Classical.not_not.1 hfp
      by_cases h2 : HasKD dg (cn (sigSyms T.sig) (foldAC f E'))
      · exact ku_kd hx h0 hE hpair _ dg pool hi h2
      let θ : Semantics.GSubst FN PN := fun v => if v = ⟨"x", .msg⟩ then foldAC f E' else foldAC f R
      have ht0 : cn (sigSyms T.sig) ((Term.app f [vx, vy] : TheoryTerm).inst θ) = .app f [x, y] := by
        have e0 : (Term.app f [vx, vy] : TheoryTerm).inst θ = .app f [foldAC f E', foldAC f R] := by
          simp [vx, vy, Term.inst_app, Term.inst_var, θ]
        rw [e0, ← hcnm]
        exact cn_eq_of_eqE hax (.trans (.symm (foldAC_append hax hfac hE' hR))
          (.trans (foldAC_perm hax hfac hp) (foldAC_unfoldAC hax hfac _)))
      have ht1 : (vx : TheoryTerm).inst θ = foldAC f E' := by simp [vx, Term.inst_var, θ]
      have hbE : (foldAC f E').Built T.sig := built_foldAC hsym E' hE' (fun z hz =>
        Msg.Built.sub (unfoldAC_sub f _ z (hp.subset (hsubE z hz))) hbm)
      have hbR : (foldAC f R).Built T.sig := built_foldAC hsym R hR (fun z hz =>
        Msg.Built.sub (unfoldAC_sub f _ z (hp.subset (List.mem_append_right _ hz))) hbm)
      obtain ⟨nm, hnm⟩ := elemRule_mem hf
      obtain ⟨dg1, hg1, hk1⟩ := add_destr hx.toStdBase h0 hi (r := elemRule nm f)
        (.inl (List.mem_append_right _ hnm)) (nm := nm) rfl
        (t0 := .app f [vx, vy]) (t1 := vx) (kus := []) rfl rfl rfl
        (fun v hv => by
          simp [ruleVars, elemRule, kdFact, vx, vy, Term.vars_var, Term.vars_app] at hv
          rcases hv with rfl | rfl | rfl <;> rfl)
        θ
        (fun v _ => by
          simp only [θ]
          split
          · exact hbE
          · exact hbR)
        (i := i0) (by rw [ht0]; exact hkd0) (by simp)
        (by rw [ht1]; exact hfp) (by rw [ht1]; exact hAirr) (by rw [ht1]; exact hAb)
        (by rw [ht1]; exact h2) (by rw [ht1]; exact h1)
        (fun hu hn => absurd (hx.ext.ctor_mem (elemRule_union_of_mem hnm hn ▸ hu)) hfc)
      rw [ht1] at hk1
      obtain ⟨dg2, hg2, hk2⟩ := ku_kd hx h0 hE hpair _ dg1 pool hg1.1 hk1
      exact ⟨dg2, hg1.trans hg2, hk2⟩

omit hx h0 [PubConst PN] [DecidableEq FN] [DecidableEq PN] in
/-- The variables of a destruction rule `[ !KD(t0), !KU(u…) ] --> [ !KD(t1) ]`. -/
theorem ruleVars_destr {nm nm' : String} {t0 t1 : TheoryTerm} {up : List TheoryTerm} {v : Var}
    (hv : v ∈ ruleVars ⟨.destr nm, ⟨nm', kdFact t0 :: up.map kuFact, [], [kdFact t1]⟩⟩) :
    v ∈ t0.vars ∨ (∃ u ∈ up, v ∈ u.vars) ∨ v ∈ t1.vars := by
  simp only [ruleVars, List.mem_flatMap, List.mem_append, List.mem_cons, List.mem_map,
    List.not_mem_nil, or_false] at hv
  obtain ⟨fa, hfa, t, ht, hvt⟩ := hv
  rcases hfa with (rfl | ⟨u, hu, rfl⟩) | rfl
  · simp [kdFact] at ht; rw [ht] at hvt; exact .inl hvt
  · simp [kuFact] at ht; rw [ht] at hvt; exact .inr (.inl ⟨u, hu, hvt⟩)
  · simp [kdFact] at ht; rw [ht] at hvt; exact .inr (.inr hvt)

omit hx h0 [PubConst PN] [DecidableEq FN] [DecidableEq PN] in
/-- The variables at a position are variables of the term. -/
theorem atPos_vars : ∀ (p : List Nat) (t r : TheoryTerm), t.atPos p = some r → ∀ v ∈ r.vars, v ∈ t.vars := by
  intro p
  induction p with
  | nil => intro t r h v hv; simp [Term.atPos] at h; subst h; exact hv
  | cons i p ih =>
    intro t r h v hv
    match t, h with
    | .app f as, h =>
      simp only [Term.atPos] at h
      cases hi : as[i]? with
      | none => simp [hi] at h
      | some a =>
        simp only [hi, Option.bind_some] at h
        simp only [Term.vars_var, Term.vars_pub, Term.vars_app, List.mem_flatMap]
        exact ⟨a, List.mem_of_getElem? hi, ih a r h v hv⟩

/-- When an operand is coerced, use its destruction rule with all other inputs known. -/
theorem finish_coerced (hE : EqFacts FN PN T.sig) (hpair : pairingOk T.sig = true)
    {dg : DGraph FN PN} {pool : List (Nat × Nat)} (hi : AInvX ND T I dg pool)
    (θ : Semantics.GSubst FN PN) (hθc : ∀ v, cn (sigSyms T.sig) (θ v) = θ v)
    {r t : TheoryTerm} {up : List TheoryTerm} {nm : String}
    (hsortR : ∀ w ∈ r.vars, w.sort = .msg) (hsortT : ∀ w ∈ t.vars, w.sort = .msg)
    (hsortUp : ∀ u ∈ up, ∀ w ∈ u.vars, w.sort = .msg)
    (havR : TAvoid ((sigSyms T.sig).ac ++ (sigSyms T.sig).c) r)
    (havT : TAvoid ((sigSyms T.sig).ac ++ (sigSyms T.sig).c) t)
    (havUp : ∀ u ∈ up, TAvoid ((sigSyms T.sig).ac ++ (sigSyms T.sig).c) u)
    (hc_b : (r.inst θ).Built T.sig) (hc_irr : IrrM T.sig (r.inst θ))
    (hkdu : HasKD dg (t.inst θ)) (hupK : ∀ u ∈ up, HasKU dg (u.inst θ))
    (hmem : let d : NRule := ⟨.destr nm, ⟨"d" ++ nm, kdFact t :: up.map kuFact, [], [kdFact r]⟩⟩
            d ∈ ndRules T.sig ∨ (ND = .std ∧ I = OverwriteInv T.sig) ∧ d ∈ resultRules T.sig)
    (hne : nm ≠ "_union") :
    ∃ dg', GainsX ND T I dg dg' pool pool ∧ HasKU dg' (r.inst θ) := by
  have hcnT : ∀ t : TheoryTerm, TAvoid ((sigSyms T.sig).ac ++ (sigSyms T.sig).c) t →
      cn (sigSyms T.sig) (t.inst θ) = t.inst θ := fun t ht => cn_inst_tavoid _ hθc ht
  have hcx := hcnT _ havR
  obtain ⟨k', hkd⟩ := hkdu
  have hu_b := hi.built k' _ (.inr hkd)
  by_cases hku1 : HasKU dg (r.inst θ)
  · exact ⟨dg, GainsX.refl hi, hku1⟩
  by_cases hkd1 : HasKD dg (r.inst θ)
  · exact ku_kd hx h0 hE hpair _ dg pool hi hkd1
  by_cases hfp : ¬ (r.inst θ).HasFreshPriv T.sig
  · obtain ⟨dg', hg', hk'⟩ := ku_noFP hx h0 hE hpair _ hfp hc_irr hc_b dg pool hi
    rw [hcx] at hk'
    exact ⟨dg', hg', hk'⟩
  have hfp := Classical.not_not.1 hfp
  obtain ⟨dg1, hg1, hk1⟩ := add_destr hx.toStdBase h0 hi hmem rfl (kus := up) rfl rfl rfl
    (fun v hv => by
      rcases ruleVars_destr hv with hv | ⟨u, hu, hv⟩ | hv
      · exact hsortT v hv
      · exact hsortUp u hu v hv
      · exact hsortR v hv)
    θ
    (fun v hv => by
      rcases ruleVars_destr hv with hv | ⟨u, hu, hv⟩ | hv
      · exact Msg.Built.sub (sub_inst_var θ _ v hv) hu_b
      · obtain ⟨k2, hk2⟩ := hupK u hu
        exact Msg.Built.sub (sub_inst_var θ _ v hv) (hi.built k2 _ (.inl hk2))
      · exact Msg.Built.sub (sub_inst_var θ _ v hv) hc_b)
    (by rw [hcnT _ havT]; exact hkd) (fun u hu => by rw [hcnT u (havUp u hu)]; exact hupK u hu)
    (by rw [hcx]; exact hfp) (by rw [hcx]; exact hc_irr) (by rw [hcx]; exact hc_b)
    (by rw [hcx]; exact hkd1) (by rw [hcx]; exact hku1)
    (fun _ h => (hne h).elim)
  rw [hcx] at hk1
  obtain ⟨dg2, hg2, hk2⟩ := ku_kd hx h0 hE hpair _ dg1 pool hg1.1 hk1
  exact ⟨dg2, hg1.trans hg2, hk2⟩

/-- With two operands, a coercion on either side supplies the result by destruction.
    Otherwise both were constructed, so their arguments are available to rebuild it. -/
theorem joint_dg (hE : EqFacts FN PN T.sig) (hpair : pairingOk T.sig = true)
    {dg : DGraph FN PN} {pool : List (Nat × Nat)} (hi : AInvX ND T I dg pool)
    (θ : Semantics.GSubst FN PN) (hθc : ∀ v, cn (sigSyms T.sig) (θ v) = θ v)
    {r t : TheoryTerm}
    (hsortR : ∀ w ∈ r.vars, w.sort = .msg) (hsortT : ∀ w ∈ t.vars, w.sort = .msg)
    (havR : TAvoid ((sigSyms T.sig).ac ++ (sigSyms T.sig).c) r)
    (havT : TAvoid ((sigSyms T.sig).ac ++ (sigSyms T.sig).c) t)
    (hc_b : (r.inst θ).Built T.sig) (hc_irr : IrrM T.sig (r.inst θ))
    (hj : jointResult T.sig t r = true)
    (hmem : ∀ d ∈ jointRules t r, (ND = .std ∧ I = OverwriteInv T.sig) ∧ d ∈ resultRules T.sig)
    (has : ∃ f as, t = .app f as ∧ T.sig.isPublic f as.length = true ∧ ∀ a ∈ as, HasKU dg (a.inst θ)) :
    ∃ dg', GainsX ND T I dg dg' pool pool ∧ HasKU dg' (r.inst θ) := by
  unfold jointResult at hj
  split at hj
  case h_2 => cases hj
  rename_i f p as q bs d x g cs
  obtain ⟨f', as', he, -, hk⟩ := has
  obtain ⟨rfl, rfl⟩ := Semantics.Term.app.inj he
  have harg : ∀ a ∈ [Term.app p as, Term.app q bs], ∀ w ∈ a.vars, w.sort = .msg :=
    fun a ha w hw => hsortT w (by rw [Term.vars_app]; exact List.mem_flatMap.2 ⟨a, ha, hw⟩)
  have hleft := hk (.app p as) (by simp)
  have hright := hk (.app q bs) (by simp)
  have hshape : ∀ z zs, TAvoid ((sigSyms T.sig).ac ++ (sigSyms T.sig).c) (.app z zs) →
      HasKU dg ((Term.app z zs).inst θ) →
      HasKD dg ((Term.app z zs).inst θ) ∨ ∀ b ∈ zs, HasKU dg (b.inst θ) := by
    intro z zs hav ⟨k, hku⟩
    rcases hi.shape k _ hku with hatom | ⟨_, he⟩ | ⟨g', args', he, _, hargs'⟩ | ⟨hkdu, _⟩
    · rw [Term.inst_app] at hatom
      rcases hatom.app with h | ⟨hn,rfl⟩
      · simp at h
        simp [h]
      · exact absurd (by simp [sigSyms,acNames,hn]) hav.args.1
    · simp [Term.inst_app] at he
    · simp only [Term.inst_app] at he
      obtain ⟨rfl, rfl⟩ := shape_free (fun h1 => hav.args.1 (List.mem_append_left _ h1))
        (fun h2 => hav.args.1 (List.mem_append_right _ h2)) he
        (fun a ha => by obtain ⟨ia, hia⟩ := hargs' a ha; exact cn_of_kuConc hi.normal hia)
      exact .inr fun b hb => hargs' _ (List.mem_map_of_mem hb)
    · exact .inl hkdu
  rcases hshape _ _ (havT.args.2 _ (List.mem_cons_self ..)) hleft with hl | hl
  · refine finish_coerced hx h0 hE hpair hi θ hθc (up := [.app q bs]) (nm := "_0_" ++ f.text)
      hsortR (harg _ (by simp)) ?_ havR (havT.args.2 _ (by simp)) ?_ hc_b hc_irr hl ?_ (.inr (hmem _ ?_)) ?_
    · simpa using harg (.app q bs) (by simp)
    · simpa using havT.args.2 (.app q bs) (by simp)
    · simpa using hright
    · exact List.mem_cons_self ..
    · exact destrName_ne_union 0 ("_" ++ f.text)
  rcases hshape _ _ (havT.args.2 (.app q bs) (by simp)) hright with hr | hr
  · refine finish_coerced hx h0 hE hpair hi θ hθc (up := [.app p as]) (nm := "_1_" ++ f.text)
      hsortR (harg _ (by simp)) ?_ havR (havT.args.2 _ (by simp)) ?_ hc_b hc_irr hr ?_ (.inr (hmem _ ?_)) ?_
    · simpa using harg (.app p as) (by simp)
    · simpa using havT.args.2 (.app p as) (by simp)
    · simpa using hleft
    · exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
    · exact destrName_ne_union 1 ("_" ++ f.text)
  simp only [Bool.and_eq_true, List.contains_iff_mem, List.all_eq_true] at hj
  obtain ⟨⟨⟨hd, hg⟩, hx'⟩, hcs⟩ := hj
  have hknown : ∀ a ∈ as ++ bs, HasKU dg (a.inst θ) :=
    fun a ha => (List.mem_append.1 ha).elim (hl a) (hr a)
  have hcn := cn_inst_tavoid _ hθc (havR.args.2 (.app g cs) (by simp))
  have hcx := cn_inst_tavoid _ hθc havR
  simp only [Term.inst_app, List.map_cons, List.map_nil] at hc_irr hcn hcx ⊢
  have hgIrr := hc_irr.sub (Sub.arg (List.mem_cons_of_mem _ (List.mem_cons_self ..)) (Sub.refl _))
  obtain ⟨dg1, hg1, hk1⟩ := ku_constr hx h0 hE hpair hi (by simpa using hg) (by
    intro a ha
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha
    exact hknown b (hcs b hb)) hgIrr
  rw [hcn] at hk1
  obtain ⟨dg2, hg2, hk2⟩ := ku_constr hx h0 hE hpair hg1.1 hd
    (forall_mem_pair ⟨hg1.2.hasKU (hknown _ hx'), hk1⟩) hc_irr
  rw [hcx] at hk2
  exact ⟨dg2, hg1.trans hg2, hk2⟩

/-- **The walk through the graph.** Below a public symbol whose arguments have `KU` nodes,
    the non-ground result gets a `KU` node. At a construction we descend, keeping the
    siblings available. At a coercion we use the destruction rule at that position.
    At the end the result is an argument or is constructed from known arguments. -/
theorem walk_dg (hE : EqFacts FN PN T.sig) (hpair : pairingOk T.sig = true) {r : TheoryTerm}
    (hrv : r.vars ≠ []) (havR : TAvoid ((sigSyms T.sig).ac ++ (sigSyms T.sig).c) r)
    (θ : Semantics.GSubst FN PN) (hθc : ∀ v, cn (sigSyms T.sig) (θ v) = θ v)
    (hsortR : ∀ w ∈ r.vars, w.sort = .msg) (hc_b : (r.inst θ).Built T.sig) (hc_irr : IrrM T.sig (r.inst θ)) :
    ∀ (pos : List Nat) (t : TheoryTerm) (uprems : List TheoryTerm) (pd : String) (fs : List String),
      pos ≠ [] → (t.atPos pos = some r ∨ rebuildAt T.sig r uprems t pos = true) →
      (∀ d ∈ destrRulesAt T.sig r uprems t pos pd fs, d ∈ ndRules T.sig ∨
        (ND = .std ∧ I = OverwriteInv T.sig) ∧ d ∈ resultRules T.sig) →
      (∀ w ∈ t.vars, w.sort = .msg) → (∀ u ∈ uprems, ∀ w ∈ u.vars, w.sort = .msg) →
      TAvoid ((sigSyms T.sig).ac ++ (sigSyms T.sig).c) t →
      (∀ u ∈ uprems, TAvoid ((sigSyms T.sig).ac ++ (sigSyms T.sig).c) u) →
      ∀ (dg : DGraph FN PN) (pool : List (Nat × Nat)), AInvX ND T I dg pool →
      (∀ v ∈ uprems, HasKU dg (v.inst θ)) →
      (∃ f as, t = .app f as ∧ T.sig.isPublic f as.length = true ∧ ∀ a ∈ as, HasKU dg (a.inst θ)) →
      ∃ dg', GainsX ND T I dg dg' pool pool ∧ HasKU dg' (r.inst θ) := by
  intro pos
  induction pos with
  | nil => intro _ _ _ _ h; exact absurd rfl h
  | cons i p ih =>
    intro t uprems pd fs _ hat hsub hsort hsortU hav havU dg pool hi hup ⟨f, as, ht, hpub, has⟩
    subst ht
    have hcnT : ∀ t : TheoryTerm, TAvoid ((sigSyms T.sig).ac ++ (sigSyms T.sig).c) t →
        cn (sigSyms T.sig) (t.inst θ) = t.inst θ := fun t ht => cn_inst_tavoid _ hθc ht
    simp only [Term.atPos, rebuildAt] at hat
    cases hi' : as[i]? with
    | none => simp [hi'] at hat
    | some t' =>
      simp only [hi', Option.bind_some] at hat
      have ht'mem : t' ∈ as := List.mem_of_getElem? hi'
      have hk := has t' ht'mem
      cases p with
      | nil =>
        simp only [Term.atPos, Option.some.injEq, List.isEmpty_nil, ↓reduceIte,
          hpub, Bool.not_true, Bool.false_or] at hat
        rcases hat with rfl | hready
        · exact ⟨dg, GainsX.refl hi, hk⟩
        unfold finishResult at hready
        split at hready
        · rename_i g bs hr
          simp only [Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at hready
          rw [← hcnT _ havR, Term.inst_app]
          rw [Term.inst_app] at hc_irr
          refine ku_constr hx h0 hE hpair hi (by simpa using hready.1) ?_ hc_irr
          intro a ha
          obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha
          exact (List.mem_append.1 (hready.2 b hb)).elim (hup b) (has b)
        · cases hready
      | cons j p'' =>
        simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte] at hat
        obtain ⟨g, bs, rfl⟩ : ∃ g bs, t' = .app g bs := by
          match t' with
          | .app g bs => exact ⟨g, bs, rfl⟩
          | .var _ => simp [Term.atPos, rebuildAt] at hat
          | .pub _ => simp [Term.atPos, rebuildAt] at hat
        let up := uprems ++ (as.zipIdx.filter (fun q => q.2 != i)).map (·.1)
        have hsib : ∀ q ∈ (as.zipIdx.filter (fun q => q.2 != i)).map (·.1), q ∈ as := by
          intro q hq
          simp only [List.mem_map, List.mem_filter] at hq
          obtain ⟨q', ⟨hq', _⟩, rfl⟩ := hq
          exact List.fst_mem_of_mem_zipIdx hq'
        have hupK : ∀ v ∈ up, HasKU dg (v.inst θ) := by
          intro v hv
          rcases List.mem_append.1 hv with hv | hv
          · exact hup v hv
          · exact has v (hsib v hv)
        have hvars_as : ∀ a ∈ as, ∀ w ∈ a.vars, w ∈ (Term.app f as).vars := by
          intro a ha w hw
          simp only [Term.vars_var, Term.vars_pub, Term.vars_app, List.mem_flatMap]
          exact ⟨a, ha, hw⟩
        have hsortUp : ∀ u ∈ up, ∀ w ∈ u.vars, w.sort = .msg := by
          intro u hu w hw
          rcases List.mem_append.1 hu with hu | hu
          · exact hsortU u hu w hw
          · exact hsort w (hvars_as u (hsib u hu) w hw)
        have hsortT' : ∀ w ∈ (Term.app g bs).vars, w.sort = .msg :=
          fun w hw => hsort w (hvars_as _ ht'mem w hw)
        have havT' : TAvoid ((sigSyms T.sig).ac ++ (sigSyms T.sig).c) (Term.app g bs) :=
          hav.args.2 _ ht'mem
        have havUp : ∀ u ∈ up, TAvoid ((sigSyms T.sig).ac ++ (sigSyms T.sig).c) u := by
          intro u hu
          rcases List.mem_append.1 hu with hu | hu
          · exact havU u hu
          · exact hav.args.2 u (hsib u hu)
        have hcx : cn (sigSyms T.sig) (r.inst θ) = r.inst θ := hcnT _ havR
        rw [destrRulesAt_cons hrv (by simp) hi' hpub] at hsub
        by_cases heq : Term.app g bs = r
        · exact ⟨dg, GainsX.refl hi, heq ▸ hk⟩
        obtain ⟨k, hku⟩ := hk
        rcases hi.shape k _ hku with hatom | ⟨_, he⟩ | ⟨g', args', he, hpub', hargs'⟩ | ⟨hkdu, _⟩
        · rw [Term.inst_app] at hatom
          rcases hatom.app with h | ⟨hn,rfl⟩
          · simp at h
            simp [h,Term.atPos,rebuildAt] at hat
          · exact absurd (by simp [sigSyms,acNames,hn]) havT'.args.1
        · simp [Term.inst_var, Term.inst_pub, Term.inst_app] at he
        · -- constructed: go down
          simp only [Term.inst_var, Term.inst_pub, Term.inst_app] at he
          obtain ⟨rfl, rfl⟩ := shape_free (fun h1 => havT'.args.1 (List.mem_append_left _ h1))
            (fun h2 => havT'.args.1 (List.mem_append_right _ h2)) he
            (fun a ha => by obtain ⟨ia, hia⟩ := hargs' a ha; exact cn_of_kuConc hi.normal hia)
          exact ih (.app g bs) up _ _ (by simp) hat
            (fun d hd => hsub d (List.mem_append_right _ hd)) hsortT' hsortUp havT' havUp dg pool hi hupK
            ⟨g, bs, rfl, by simpa using isPublic_of_canApply hpub', fun b hb => hargs' _ (List.mem_map_of_mem hb)⟩
        · -- coerced: the destruction rule at this level
          by_cases hc : up.contains r = true
          · exact ⟨dg, GainsX.refl hi, hupK _ (by simpa using hc)⟩
          have hne : ((Term.app g bs) != r) = true := by simpa using heq
          have hcond : ((Term.app g bs != r) &&
              !(uprems ++ (as.zipIdx.filter (fun q => q.2 != i)).map (·.1)).contains r)
              = true := by
            have h2 : (uprems ++ (as.zipIdx.filter (fun q => q.2 != i)).map (·.1)).contains
                r = false := Bool.eq_false_iff.2 hc
            rw [h2, hne]; rfl
          have hmem := hsub _ (List.mem_append_left _ (by
            rw [ite_eq_left_of_eq_true _ _ (eq_true hcond)]; exact List.mem_singleton_self _))
          exact finish_coerced hx h0 hE hpair hi θ hθc hsortR hsortT' hsortUp havR havT' havUp
            hc_b hc_irr hkdu hupK hmem (fun h => destrName_ne_union i _ (String.append_assoc.symm.trans h))

end

/-! ## Realising what the book's attacker knows -/

omit [DecidableEq FN] [DecidableEq PN] in
theorem toTerm_vars_msg : ∀ (p : EquationTerm) (w : Var), w ∈ p.toTerm.vars → w.sort = .msg := by
  intro p
  induction p using EquationTerm.ind with
  | hvar n => intro w hw; simp [EquationTerm.toTerm_var, EquationTerm.toTerm_app, Term.vars_var, Term.vars_pub, Term.vars_app] at hw; subst hw; rfl
  | happ f ps ih =>
    intro w hw
    simp only [EquationTerm.toTerm_var, EquationTerm.toTerm_app, Term.vars_var, Term.vars_pub, Term.vars_app, List.mem_flatMap, List.mem_map] at hw
    obtain ⟨_, ⟨q, hq, rfl⟩, hw⟩ := hw
    exact ih q hq w hw

/-! ## A rebuilt result of a public reduction -/

omit [PubConst PN] in
/-- A result headed by a reducible symbol can still be normal for all
    normal inputs. Check root stability with this equation first so the
    property applies to every instance, including overlaps. Duplicating
    an existing equation does not change the reduction relation. -/
theorem result_normal_of_stable {R : List Equation} {e : Equation}
    (he : e ∈ R) (hst : rulesStable (e :: R) = true)
    {f : FunctionSymbolName} {ps : List EquationTerm} (hl : e.lhs = .app f ps)
    (s : Nat → Msg FN PN) (hp : ∀ p ∈ ps, Irreducible R (p.inst s)) :
    Irreducible R (e.rhs.inst s) := by
  let args := ps.map (fun p => p.inst s)
  have hi : e.lhs.inst s = .app f args := by rw [hl, EquationTerm.inst_app]
  have hs := rootStable_of_check hst
  have hn : Irreducible (e :: R) (rootNf (e :: R) f args) := by
    apply hs.root
    intro a ha u hu
    obtain ⟨p, hmem, rfl⟩ := List.mem_map.1 ha
    exact hp p hmem u (Tamarin.Step.mono (by
      intro r hr
      rcases List.mem_cons.1 hr with rfl | hr
      · exact he
      · exact hr) hu)
  have hres : rootNf (e :: R) f args = e.rhs.inst s := by
    cases hr : e.grewrite? f args with
    | none => exact absurd hi (Equation.grewrite?_none hr ⟨_, _, hl⟩ s)
    | some t =>
      obtain ⟨_, _, t', _, _, rfl, heq⟩ := Equation.grewrite?_some hr
      simp only [rootNf, List.findSome?_cons, hr]
      apply EquationTerm.inst_congr
      intro n hmem
      exact EquationTerm.inst_eq_vars e.lhs (heq.trans hi.symm) n
        (hs.vars e (List.mem_cons_self ..) n hmem)
  rw [hres] at hn
  exact fun u hu => hn u (Tamarin.Step.mono (fun r hr => List.mem_cons_of_mem _ hr) hu)


/-- Each variable used to build the result receives a normal value from some
    normal argument. Substituting an arbitrary public constant for unused
    variables therefore gives an everywhere-normal substitution agreeing on
    the result. -/
theorem rebuiltResult_normal {sig : Signature} (ha : RewriteRoots sig)
    {e : Equation} {f : FunctionSymbolName} {ps : List EquationTerm} (hl : e.lhs = .app f ps)
    (hc : rebuiltResult sig e = true) (hd : EquationTerm.declaredB sig e.rhs = true)
    (s : Nat → Msg FN PN) (hp : ∀ p ∈ ps, NFm sig (p.inst s))
    (hordered : orderedResults sig = true → IrrM sig (e.rhs.inst s)) :
    (e.rhs.inst s).Built sig ∧ IrrM sig (e.rhs.inst s) := by
  obtain ⟨_, _, _, hv, _, hi⟩ := rebuiltResult_spec hc
  have harg : ∀ n ∈ e.rhs.vars, (s n).Built sig ∧ IrrM sig (s n) := by
    intro n hn
    have hn' := hv n hn
    rw [hl, Term.vars_app] at hn'
    obtain ⟨p, hmem, hn''⟩ := List.mem_flatMap.1 hn'
    have hs := EquationTerm.sub_inst s p n hn''
    exact ⟨Msg.Built.sub hs (hp p hmem).1, (hp p hmem).2.1.sub hs⟩
  refine ⟨declaredB_inst_built s e.rhs hd (fun n hn => (harg n hn).1), ?_⟩
  rcases hi with hi | ho
  case inr => exact hordered ho
  rcases hi with hi | ⟨⟨hac, he⟩, hst⟩
  case inr =>
    unfold IrrM
    rw [hac, irreducibleMod_nil]
    exact result_normal_of_stable he hst hl s (fun p hmem => (hp p hmem).2.1.irreducible)
  let t : Nat → Msg FN PN := fun n => if n ∈ e.rhs.vars then s n else .pub (PubConst.const "")
  have hnt : ∀ n, IrrM sig (t n) := by
    intro n
    unfold t
    split
    · exact (harg n (by assumption)).2
    · exact irrM_pub ha _
  rw [EquationTerm.inst_congr s t e.rhs (fun n hn => by simp [t, hn]), ← toTerm_inst]
  apply ha.instNormal _ _ _ hi
  intro x
  unfold xval
  split
  · exact hnt _
  · exact irrM_pub ha _

omit [PubConst PN] [DecidableEq FN] [DecidableEq PN] in
theorem built_ground {sig : Signature} (s : Nat → Msg FN PN) :
    ∀ p : EquationTerm, patPubSyms sig p = true → p.vars = [] → (p.inst s).Built sig := by
  intro p
  induction p using EquationTerm.ind with
  | hvar n => intro _ h; simp [Term.vars_var, Term.vars_app] at h
  | happ f ps ih =>
    intro hp hv
    simp only [patPubSyms, Bool.and_eq_true, List.all_eq_true] at hp
    simp only [Term.vars_var, Term.vars_app, List.flatMap_eq_nil_iff] at hv
    simp only [EquationTerm.inst_var, EquationTerm.inst_app]
    refine .app f _ ?_ ?_
    · have := hp.1
      simp only [Signature.isPublic, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at this
      simp only [Signature.hasSym, List.any_eq_true, Bool.and_eq_true, beq_iff_eq, List.length_map]
      obtain ⟨fs, hfs, ⟨h1, h2⟩, _⟩ := this
      exact ⟨fs, hfs, h1, h2⟩
    · intro a ha
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 ha
      exact ih q hq (hp.2 ⟨q, hq⟩ (List.mem_attach _ _)) (hv q hq)

section

variable {T : Theory} (hx : StdExt ND X D T I)
  {θ0 : Semantics.GSubst FN PN} (h0 : θ0.RespectsSorts T.sig)

include hx h0

omit hx h0 [DecidableEq FN] [DecidableEq PN] in
/-- Realise `KU` nodes of the normal forms of a list, one after the other, with the pool. -/
theorem realize_list_res (hE : EqFacts FN PN T.sig) {O : Msg FN PN → Prop} {F : FN → Prop}
    (l : List (Msg FN PN))
    (h : ∀ a ∈ l, ∀ (dg : DGraph FN PN) (pool : List (Nat × Nat)), AInvX ND T I dg pool → ResO T dg O →
      ResF dg pool F → ∃ dg' pool', GainsX ND T I dg dg' pool pool' ∧ ResF dg' pool' F ∧
        HasKU dg' (nfc hE a)) :
    ∀ (dg : DGraph FN PN) (pool : List (Nat × Nat)), AInvX ND T I dg pool → ResO T dg O →
      ResF dg pool F → ∃ dg' pool', GainsX ND T I dg dg' pool pool' ∧ ResF dg' pool' F ∧
        ∀ a ∈ l, HasKU dg' (nfc hE a) := by
  induction l with
  | nil => intro dg pool hi _ hf; exact ⟨dg, pool, GainsX.refl hi, hf, by simp⟩
  | cons a l ih =>
    intro dg pool hi ho hf
    obtain ⟨dg1, p1, hg1, hf1, hk1⟩ := h a (by simp) dg pool hi ho hf
    obtain ⟨dg2, p2, hg2, hf2, hk2⟩ := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
      dg1 p1 hg1.1 (ho.mono hg1.2) hf1
    refine ⟨dg2, p2, hg1.trans hg2, hf2, ?_⟩
    intro b hb
    rcases List.mem_cons.1 hb with rfl | hb
    · exact hg2.2.hasKU hk1
    · exact hk2 b hb

omit hx h0 [DecidableEq FN] [DecidableEq PN] in
/-- The values `x.k` of canonical values are canonical. -/
theorem xval_cn {S : ACSyms} {AC : List Equation} (hax : ACAxioms S AC) (s : Nat → Msg FN PN)
    (v : Var) : cn S (xval (fun n => cn S (s n)) v) = xval (fun n => cn S (s n)) v := by
  unfold xval
  split
  · exact cn_idem hax _
  · exact cn_pub _ _

/-- **Realising what the book's attacker knows.** Every message of `BK` gets a `KU` node of the
    canonical normal form of its class, by attacker nodes, given the resources for the messages
    sent and the fresh names generated. The applications of the symbols of `D` are the
    deduction's own case (`happ`). -/
theorem bk_realizeX (hE : EqFacts FN PN T.sig) (hpair : pairingOk T.sig = true)
    (hgr : groundRhsOk T.sig = true) (helem : ∀ f ∈ elemSyms T.sig, T.sig.hasSym f 2 = true)
    (happ : ∀ f ∈ D, ∀ args : List (Msg FN PN), canApply T.sig f args.length = true →
      (∀ a ∈ args, NFm T.sig a) → ∀ (dg : DGraph FN PN) (pool : List (Nat × Nat)),
      AInvX ND T I dg pool → (∀ a ∈ args, HasKU dg a) →
      ∃ dg', GainsX ND T I dg dg' pool pool ∧ HasKU dg' (nfc hE (.app f args)))
    {O : Msg FN PN → Prop} {F : FN → Prop} {m : Msg FN PN}
    (h : BK T.sig O F m) :
    ∀ (dg : DGraph FN PN) (pool : List (Nat × Nat)), AInvX ND T I dg pool → ResO T dg O →
      ResF dg pool F → ∃ dg' pool', GainsX ND T I dg dg' pool pool' ∧ ResF dg' pool' F ∧
        HasKU dg' (nfc hE m) := by
  induction h with
  | @out o ho =>
    intro dg pool hi hro hrf
    obtain ⟨h1, hn⟩ := hro.nfc hE ho
    rcases h1 with h1 | h1 | h1
    · obtain ⟨dg', hg, hk⟩ := ku_kd hx h0 hE hpair _ dg pool hi h1
      exact ⟨dg', pool, hg, hrf.mono hg.2, hk⟩
    · exact ⟨dg, pool, GainsX.refl hi, hrf, h1⟩
    · obtain ⟨dg', hg, hk⟩ := ku_noFP hx h0 hE hpair _ h1 hn.2.1 hn.1 dg pool hi
      rw [hn.2.2] at hk
      exact ⟨dg', pool, hg, hrf.mono hg.2, hk⟩
  | pub p =>
    intro dg pool hi _ hrf
    rw [nfc_pub hE hx.alg]
    by_cases hk : HasKU dg (.pub p)
    · exact ⟨dg, pool, GainsX.refl hi, hrf, hk⟩
    · obtain ⟨dg', hg, hk'⟩ := add_pub hx.toStdBase h0 hi p hk
      exact ⟨dg', pool, hg, hrf.mono hg.2, hk'⟩
  | @number a hn ha =>
    intro dg pool hi _ hrf
    have hi' : IrrM T.sig a := hx.alg.irreducibleMod_domain (k := .nat) (by decide) ha
    rw [nfc_of_irr hE (.nat a hn ha) hi']
    obtain ⟨dg',hg,hk⟩ := ku_number hx h0 hi hn ha
    exact ⟨dg', pool, hg, hrf.mono hg.2, hk⟩
  | @fresh n hn =>
    intro dg pool hi _ hrf
    rw [nfc_fresh hE hx.alg]
    by_cases hk : HasKU dg (.fresh n)
    · exact ⟨dg, pool, GainsX.refl hi, hrf, hk⟩
    rcases hrf n hn with h1 | ⟨sl, hsl, hc⟩
    · exact absurd h1 hk
    obtain ⟨dg', hg, hk'⟩ := add_fresh hx.toStdBase h0 hi hsl hc hk
    refine ⟨dg', _, hg, ?_, hk'⟩
    intro n' hn'
    rcases hrf n' hn' with h2 | ⟨s', hs', hc'⟩
    · exact .inl (hg.2.hasKU h2)
    · by_cases hss : s' = sl
      · subst hss
        rw [hc] at hc'
        simp only [Option.some.injEq, Semantics.Fact.mk.injEq, List.cons.injEq, Semantics.Term.fresh.injEq,
          and_true, true_and] at hc'
        subst hc'
        exact .inl hk'
      · obtain ⟨⟨ns, hns, _⟩, _, _⟩ := hg.2
        refine .inr ⟨s', ?_, conc_prefix hns hc'⟩
        simp [hs', hss]
  | @eqv m m' _ he ih =>
    intro dg pool hi hro hrf
    rw [← nfc_congr hE he]
    exact ih dg pool hi hro hrf
  | @elem f a b hf ha hb _ ih =>
    intro dg pool hi hro hrf
    obtain ⟨dg1, p1, hg1, hf1, hk1⟩ := ih dg pool hi hro hrf
    have hfac := elemSyms_ac hf
    have hax := sigAxioms T.sig
    have hna := nfc_nfm_built hE ha
    have hnb := nfc_nfm_built hE hb
    have hb' : Msg.Built T.sig (Semantics.Term.app f [nfc hE a, nfc hE b] : Msg FN PN) :=
      .app f _ (helem f hf) (by
        intro c hc
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl
        · exact hna.1
        · exact hnb.1)
    have hirr' : IrrM T.sig (Semantics.Term.app f [nfc hE a, nfc hE b] : Msg FN PN) :=
      hx.elemIrr f hf _ (by
        intro c hc
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl
        · exact hna.2.1
        · exact hnb.2.1)
    have hm0 : nfc hE (Semantics.Term.app f [a, b] : Msg FN PN) =
        cnApp (sigSyms T.sig) f [nfc hE a, nfc hE b] := by
      rw [nfc_congr hE (eqE_bin f (nfc_eqE hE a) (nfc_eqE hE b)), nfc_of_irr hE hb' hirr', cn_app]
      simp only [List.map_cons, List.map_nil, hna.2.2, hnb.2.2]
    rw [hm0] at hk1
    have hun := unfoldAC_cnApp_ac (S := sigSyms T.sig) hfac (nfc hE a) (nfc hE b)
    obtain ⟨dg2, hg2, hk2⟩ := ku_part hx h0 hE hpair hf (helem f hf) _ _ dg1 p1 hg1.1 hk1 (Nat.le_refl _)
      (unfoldAC f (nfc hE a)) (unfoldAC f (nfc hE b)) (unfoldAC_ne_nil f _)
      (hun ▸ (pickPerm_perm _).symm)
    rw [cn_foldAC_perm hax hfac (.refl _), hna.2.2] at hk2
    exact ⟨dg2, p1, hg1.trans hg2, hf1.mono hg2.2, hk2⟩
  | @app f args hpub hbk ih =>
    intro dg pool hi hro hrf
    obtain ⟨dg1, p1, hg1, hf1, hk1⟩ := realize_list_res hE args ih dg pool hi hro hrf
    -- the arguments in normal form
    have hnf : ∀ a ∈ args, NFm T.sig (nfc hE a) := fun a ha =>
      nfc_nfm hE (bk_built hE (fun o ho => hro.hasBuilt ho) (hbk a ha))
    have hargs : ∀ a ∈ args.map (nfc hE), HasKU dg1 a := by
      intro a ha
      obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha
      exact hk1 b hb
    have hargsN : ∀ a ∈ args.map (nfc hE), NFm T.sig a := by
      intro a ha
      obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha
      exact hnf b hb
    have hpub' : canApply T.sig f (args.map (nfc hE)).length = true := by simpa using hpub
    have hb' : Msg.Built T.sig (Semantics.Term.app f (args.map (nfc hE)) : Msg FN PN) :=
      .app f _ (hasSym_of_isPublic (isPublic_of_canApply hpub')) (fun a ha => (hargsN a ha).1)
    have hcg : Semantics.EqE T.sig.equations (Semantics.Term.app f args : Msg FN PN)
        (.app f (args.map (nfc hE))) := eqE_app_congr f (nfc hE) [] args (fun a _ => nfc_eqE hE a)
    rw [nfc_congr hE hcg]
    by_cases hD : f ∈ D
    · -- the deduction's own case
      obtain ⟨dg2, hg2, hk2⟩ := happ f hD _ hpub' hargsN dg1 p1 hg1.1 hargs
      exact ⟨dg2, p1, hg1.trans hg2, hf1.mono hg2.2, hk2⟩
    by_cases hirr : IrrM T.sig (Semantics.Term.app f (args.map (nfc hE)) : Msg FN PN)
    · -- no redex at the root: a construction
      rw [nfc_of_irr hE hb' hirr]
      obtain ⟨dg2, hg2, hk2⟩ := ku_constr hx h0 hE hpair hg1.1 hpub' hargs hirr
      exact ⟨dg2, p1, hg1.trans hg2, hf1.mono hg2.2, hk2⟩
    · -- a redex at the root, an instance of a checked equation under canonical values
      obtain ⟨e, he', ps, s0, hlhs, hfa, hfc, hps0, hordered⟩ :=
        hx.rootRedex f _ hD (fun a ha => (hargsN a ha).2.1) hirr
      have hav := hx.avoid e he'
      have havl : ∀ p ∈ ps, avoidsSyms (acNames T.sig ++ cNames T.sig) p = true := by
        have := hav.1
        rw [hlhs] at this
        simp only [avoidsSyms, Bool.and_eq_true] at this
        exact (avoidsSymsList_iff _ ps).1 this.2
      have hsid : (fun n => cn (sigSyms T.sig) (cn (sigSyms T.sig) (s0 n))) =
          (fun n => cn (sigSyms T.sig) (s0 n)) := funext fun n => cn_idem (sigAxioms T.sig) _
      have hps : ps.map (fun p => p.inst (fun n => cn (sigSyms T.sig) (s0 n))) = args.map (nfc hE) := by
        have h1 : ps.map (fun p => p.inst (fun n => cn (sigSyms T.sig) (s0 n))) =
            (ps.map (fun p => p.inst s0)).map (cn (sigSyms T.sig)) := by
          rw [List.map_map]
          exact List.map_congr_left (fun p hp => (cn_inst_avoid (sigSyms T.sig) s0 p (havl p hp)).symm)
        rw [h1, hps0]
        conv => rhs; rw [← List.map_id (args.map (nfc hE))]
        exact List.map_congr_left (fun a ha => (hargsN a ha).2.2)
      have hlen : ps.length = args.length := by
        have := congrArg List.length hps; simpa using this
      have heq : nfc hE (Semantics.Term.app f (args.map (nfc hE)) : Msg FN PN) =
          nfc hE (e.rhs.inst (fun n => cn (sigSyms T.sig) (s0 n))) := by
        refine nfc_congr hE ?_
        have := hx.stated e he'
          (fun n => cn (sigSyms T.sig) (s0 n))
        rwa [hlhs, EquationTerm.inst_app, hps] at this
      rw [heq]
      have hcn0 : cn (sigSyms T.sig) (e.rhs.inst (fun n => cn (sigSyms T.sig) (s0 n))) =
          e.rhs.inst (fun n => cn (sigSyms T.sig) (s0 n)) := by
        rw [cn_inst_avoid (sigSyms T.sig) _ e.rhs hav.2, hsid]
      by_cases hv : e.rhs.vars ≠ []
      · -- Prove normality and obtain the destructors for a walk or a joint reduction.
        let s := fun n => cn (sigSyms T.sig) (s0 n)
        have hrv := toTerm_vars_ne_nil e.rhs hv
        have hresult : (e.rhs.inst s).Built T.sig ∧ IrrM T.sig (e.rhs.inst s) ∧
            ((∃ pos : List Nat, pos ≠ [] ∧
              (e.lhs.toTerm.atPos pos = some e.rhs.toTerm ∨
                rebuildAt T.sig e.rhs.toTerm [] e.lhs.toTerm pos = true) ∧
              ∀ d ∈ destrRulesAt T.sig e.rhs.toTerm [] e.lhs.toTerm pos "" [], d ∈ ndRules T.sig ∨
                (ND = .std ∧ I = OverwriteInv T.sig) ∧ d ∈ resultRules T.sig) ∨
              (jointResult T.sig e.lhs.toTerm e.rhs.toTerm = true ∧
               ∀ d ∈ jointRules e.lhs.toTerm e.rhs.toTerm,
                (ND = .std ∧ I = OverwriteInv T.sig) ∧ d ∈ resultRules T.sig)) := by
          rcases hx.sc e he' with hsc | ⟨hc, hd, hstd, hI⟩
          · obtain ⟨q, hq, hocc⟩ := rhs_occurs hsc hlhs hv
            have hsub := EquationTerm.sub_inst_of_occursIn s e.rhs q hocc
            have hmem : q.inst s ∈ args.map (nfc hE) := by
              rw [← hps]; exact List.mem_map_of_mem hq
            obtain ⟨_, hp, ha⟩ := exists_pos e.rhs q hocc
            obtain ⟨pos, hne, hpos, hat⟩ := arg_pos f hq hp ha
            rw [hlhs]
            refine ⟨Msg.Built.sub hsub (hargsN _ hmem).1, (hargsN _ hmem).2.1.sub hsub,
              .inl ⟨pos, hne, .inl hat, fun d hd => .inl (destr_mem he' ?_)⟩⟩
            have hrv' : e.rhs.toTerm.vars.isEmpty = false := by simpa using hrv
            simp only [destrRules, hlhs, EquationTerm.toTerm_app, hrv', Bool.false_eq_true,
              ↓reduceIte, List.mem_flatMap]
            refine ⟨pos, ?_, by simpa only [EquationTerm.toTerm_app] using hd⟩
            simp only [occurrences, List.mem_filter, beq_iff_eq]
            simpa only [EquationTerm.toTerm_app] using And.intro hpos hat
          · obtain ⟨hb, hn⟩ := rebuiltResult_normal hx.alg hlhs hc hd s
              (fun p hp => hargsN _ (by rw [← hps]; exact List.mem_map_of_mem hp))
              (fun h => by
                unfold s
                rw [← cn_inst_avoid (sigSyms T.sig) s0 _ hav.2]
                exact IrreducibleMod.congr (eqE_cn (sigAxioms T.sig) _) (hordered h))
            obtain ⟨_, _, ho, _, hpath, _⟩ := rebuiltResult_spec hc
            cases hpos : resultPath T.sig e with
            | none =>
              have hj := hpath.resolve_left (by simp [hpos])
              refine ⟨hb, hn, .inr ⟨hj, fun d hd => ⟨⟨hstd, hI⟩, ?_⟩⟩⟩
              refine List.mem_flatMap.2 ⟨e, he', ?_⟩
              simpa only [show e.rhs.vars.isEmpty = false from by simpa using hv, ho,
                Bool.not_false, Bool.and_self, ↓reduceIte, hpos, hj] using hd
            | some pos =>
              have hat := List.find?_some hpos
              have hne : pos ≠ [] := by
                intro h
                simp [h, hlhs, EquationTerm.toTerm_app, rebuildAt] at hat
              refine ⟨hb, hn, .inl ⟨pos, hne, .inr hat, fun d hd => .inr ⟨⟨hstd, hI⟩, ?_⟩⟩⟩
              refine List.mem_flatMap.2 ⟨e, he', ?_⟩
              simpa only [show e.rhs.vars.isEmpty = false from by simpa using hv, ho,
                Bool.not_false, Bool.and_self, ↓reduceIte, hpos] using hd
        obtain ⟨hb, hn, hwalk⟩ := hresult
        rw [nfc_of_nfm hE ⟨hb, hn, hcn0⟩]
        have has : ∃ f as, e.lhs.toTerm = .app f as ∧ T.sig.isPublic f as.length = true ∧
            ∀ a ∈ as, HasKU dg1 (a.inst (xval s)) :=
          ⟨f, ps.map EquationTerm.toTerm, by rw [hlhs, EquationTerm.toTerm_app], by simpa [hlen] using isPublic_of_canApply hpub, by
            intro a ha
            obtain ⟨q, hq, rfl⟩ := List.mem_map.1 ha
            rw [toTerm_inst]
            apply hargs
            rw [← hps]
            exact List.mem_map_of_mem hq⟩
        obtain ⟨dg2, hg2, hk2⟩ : ∃ dg2, GainsX ND T I dg1 dg2 p1 p1 ∧
            HasKU dg2 (e.rhs.toTerm.inst (xval s)) := by
          rcases hwalk with ⟨pos, hne, hat, hmem⟩ | ⟨hj, hmem⟩
          · exact walk_dg hx h0 hE hpair hrv (toTerm_tavoid _ _ hav.2)
              (xval s) (xval_cn (sigAxioms T.sig) s0) (toTerm_vars_msg _)
              (by rwa [toTerm_inst]) (by rwa [toTerm_inst])
              pos e.lhs.toTerm [] "" [] hne hat hmem
              (toTerm_vars_msg _) (by simp)
              (toTerm_tavoid _ _ hav.1) (by simp) dg1 p1 hg1.1 (by simp) has
          · exact joint_dg hx h0 hE hpair hg1.1 (xval s) (xval_cn (sigAxioms T.sig) s0)
              (toTerm_vars_msg _) (toTerm_vars_msg _) (toTerm_tavoid _ _ hav.2) (toTerm_tavoid _ _ hav.1)
              (by rwa [toTerm_inst]) (by rwa [toTerm_inst]) hj hmem has
        refine ⟨dg2, p1, hg1.trans hg2, hf1.mono hg2.2, ?_⟩
        rwa [toTerm_inst] at hk2
      · -- a ground right-hand side: constructed
        have hv := Classical.not_not.1 hv
        have hpp : patPubSyms T.sig e.rhs = true := by
          unfold groundRhsOk at hgr
          have h1 := List.all_eq_true.1 hgr e he'
          simp only [hv, List.isEmpty_nil, Bool.not_true, Bool.false_or] at h1
          exact h1
        have hb0 := built_ground (fun n => cn (sigSyms T.sig) (s0 n)) e.rhs hpp hv
        have hirr0 : IrrM T.sig (e.rhs.inst (fun n => cn (sigSyms T.sig) (s0 n))) :=
          hx.groundIrr e he' f ps hlhs hv _ (fun q hq => (hargsN _ (by
            rw [← hps]; exact List.mem_map_of_mem hq)).2.1)
        rw [nfc_of_nfm hE ⟨hb0, hirr0, hcn0⟩]
        obtain ⟨dg2, hg2, hk2⟩ := ku_noFP hx h0 hE hpair _
          (noFP_ground (fun n => cn (sigSyms T.sig) (s0 n)) e.rhs hpp (hx.destrAvoid e he').2 hv) hirr0 hb0 dg1 p1 hg1.1
        rw [hcn0] at hk2
        exact ⟨dg2, p1, hg1.trans hg2, hf1.mono hg2.2, hk2⟩

end

/-- `bk_realizeX` for the fragment `GraphSig` and the standard deduction rules. -/
theorem bk_realize {T : Theory} (hl : GraphSig T.sig) {θ0 : Semantics.GSubst FN PN}
    (h0 : θ0.RespectsSorts T.sig) (hE : EqFacts FN PN T.sig) (hpair : pairingOk T.sig = true)
    (hgr : groundRhsOk T.sig = true) (helem : ∀ f ∈ elemSyms T.sig, T.sig.hasSym f 2 = true)
    {O : Msg FN PN → Prop} {F : FN → Prop} {m : Msg FN PN}
    (h : BK T.sig O F m) :
    ∀ (dg : DGraph FN PN) (pool : List (Nat × Nat)), AInvS T dg pool → ResO T dg O →
      ResF dg pool F → ∃ dg' pool', Gains T dg dg' pool pool' ∧ ResF dg' pool' F ∧
        HasKU dg' (nfc hE m) :=
  bk_realizeX hl.stdExt h0 hE hpair hgr helem (fun _ hf => by simp at hf) h

end Tamarin.Cert.NormalForm
