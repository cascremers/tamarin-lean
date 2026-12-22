/-
  The hypothesis `happ` of `bk_realizeX` for the Diffie-Hellman symbols, a `KU` node of the
  normal form of an application of `exp`, `mult`, `inv`, `one` or `DH_neutral` to normal
  messages with `KU` nodes (Schmidt's Lemma A.12).

  * Products and inverses: the factors of the normal form are factors of the arguments or
    `one` (`NormalProdFacts`), so they get `KU` nodes, and `ku_of_factors` builds it.
  * Powers `a ^ b`: if the normal form is not `a` or `DH_neutral` and `a` is no power, a
    constructor node. If `a = c ^ d`, its `KU` node was constructed (then `c`, `d` have `KU`
    nodes and `c ^ (d * b)` is constructed) or coerced from a `KD` node: one that is no `d_exp`
    node gives a `d_exp` node (`ku_dexp`); a `d_exp` node on `KD(c0 ^ d0)` and `KU(f)` gives one
    on `KD(c0 ^ d0)` and `KU(f * b)`.
-/
import TamarinCertCore.DH.Realise

set_option autoImplicit false

namespace Tamarin.Cert.DH

set_option linter.unusedSectionVars false

open Tamarin.Semantics Tamarin.Cert Tamarin.Cert.NormalForm

variable {FN PN : Type} [PubConst PN] [DecidableEq FN] [DecidableEq PN]

/-! ## The factors of normal products -/

section Algebra

variable {sig : Signature}

/-- A basic factor is its only factor. -/
theorem factors_basic {z : Msg FN PN} (h : Basic sig z) : factors z = [z] := by
  match z with
  | .pub p => exact factors_pub p
  | .fresh n => exact factors_fresh n
  | .app f args =>
    have h1 : f ≠ "mult" := fun e => (h.2 args).1 (by rw [e])
    have h2 : f ≠ "inv" := fun e => (h.2 args).2.1 (by rw [e])
    exact factors_other h1 h2 args

/-- The factors of a product of basic factors are its factors. -/
theorem mem_factors_prodM {l : List (Msg FN PN)} (hl : l ≠ []) (hb : ∀ t ∈ l, Basic sig t)
    (z : Msg FN PN) : z ∈ factors (prodM l) ↔ z ∈ l := by
  rw [prodM_eq_foldAC hl, factors_foldAC_mult hl, List.mem_flatMap]
  constructor
  · rintro ⟨t, ht, hz⟩
    rw [factors_basic (hb t ht), List.mem_singleton] at hz
    exact hz ▸ ht
  · intro hz
    exact ⟨z, hz, by rw [factors_basic (hb z hz)]; exact List.mem_singleton_self _⟩

variable (hD : GraphDH sig)
include hD

/-- **The factors of `P * inv(Q)`** are those of `P` and `Q`, and `one` if both are empty. -/
theorem mem_factors_mkProd {P Q : List (Msg FN PN)} (h : FactorPair sig P Q) (z : Msg FN PN) :
    z ∈ factors (mkProd (sigSyms sig) P Q) ↔
      z ∈ P ∨ z ∈ Q ∨ (P = [] ∧ Q = [] ∧ z = .app BuiltinConstant.dhOne []) := by
  have ⟨hiac, _⟩ := hD.inv_free
  have ⟨ho, hoc⟩ := hD.one_free
  have hbP : ∀ t ∈ P, Basic sig t := fun t ht => h.1 t (List.mem_append_left _ ht)
  have hbQ : ∀ t ∈ Q, Basic sig t := fun t ht => h.1 t (List.mem_append_right _ ht)
  -- the canonical forms of the factors of the product before `cn`
  have key : ∀ (L : List (Msg FN PN)), (∀ t ∈ L, Basic sig t) →
      ∀ y, (y ∈ L ∧ cn (sigSyms sig) y = z) ↔ (y ∈ L ∧ y = z) := by
    intro L hL y
    constructor
    · rintro ⟨hy, e⟩; exact ⟨hy, by rw [← e, (hL y hy).1.2.2]⟩
    · rintro ⟨hy, e⟩; exact ⟨hy, by rw [(hL y hy).1.2.2, e]⟩
  unfold mkProd
  rw [mem_factors_cn _ hiac, List.mem_map]
  match P, Q, hbP, hbQ with
  | [], [], _, _ =>
    rw [factors_other (by decide) (by decide)]
    simp only [List.mem_singleton, List.not_mem_nil, true_and, false_or]
    constructor
    · rintro ⟨y, rfl, rfl⟩; rw [cn_app_free ho hoc]; rfl
    · rintro rfl; exact ⟨_, rfl, by rw [cn_app_free ho hoc]; rfl⟩
  | a :: P, [], hbP, _ =>
    simp only [List.not_mem_nil, reduceCtorEq, false_and, or_false]
    constructor
    · rintro ⟨y, hy, e⟩
      rw [mem_factors_prodM (List.cons_ne_nil _ _) hbP] at hy
      exact ((key _ hbP y).1 ⟨hy, e⟩).2 ▸ ((key _ hbP y).1 ⟨hy, e⟩).1
    · intro hz
      exact ⟨z, (mem_factors_prodM (List.cons_ne_nil _ _) hbP z).2 hz, (hbP z hz).1.2.2⟩
  | [], b :: Q, _, hbQ =>
    simp only [List.not_mem_nil, reduceCtorEq, false_and, false_or, factors_inv,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, and_false, or_false]
    constructor
    · rintro ⟨y, hy, e⟩
      rw [mem_factors_prodM (List.cons_ne_nil _ _) hbQ] at hy
      exact ((key _ hbQ y).1 ⟨hy, e⟩).2 ▸ ((key _ hbQ y).1 ⟨hy, e⟩).1
    · intro hz
      exact ⟨z, (mem_factors_prodM (List.cons_ne_nil _ _) hbQ z).2 hz, (hbQ z hz).1.2.2⟩
  | a :: P, b :: Q, hbP, hbQ =>
    simp only [reduceCtorEq, false_and, or_false, factors_mult, factors_inv,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append]
    constructor
    · rintro ⟨y, hy | hy, e⟩
      · rw [mem_factors_prodM (List.cons_ne_nil _ _) hbP] at hy
        exact .inl (((key _ hbP y).1 ⟨hy, e⟩).2 ▸ hy)
      · rw [mem_factors_prodM (List.cons_ne_nil _ _) hbQ] at hy
        exact .inr (((key _ hbQ y).1 ⟨hy, e⟩).2 ▸ hy)
    · rintro (hz | hz)
      · exact ⟨z, .inl ((mem_factors_prodM (List.cons_ne_nil _ _) hbP z).2 hz), (hbP z hz).1.2.2⟩
      · exact ⟨z, .inr ((mem_factors_prodM (List.cons_ne_nil _ _) hbQ z).2 hz), (hbQ z hz).1.2.2⟩

/-- **A normal message is a normal product**: `P * inv(Q)` (`NormalProdFacts.shape`), or a basic
    factor (`P = [a]`). -/
theorem nfm_prod (hE : EqFacts FN PN sig) {a : Msg FN PN} (ha : NFm sig a) :
    ∃ P Q, FactorPair sig P Q ∧ a = mkProd (sigSyms sig) P Q := by
  by_cases hr : ProdRoot a
  · exact (normalProdFacts hD hE).shape a ha hr
  · have hb : Basic sig a := ⟨ha, fun args => ⟨fun e => hr ⟨args, .inl e⟩,
      fun e => hr ⟨args, .inr (.inl e)⟩, fun e => hr ⟨args, .inr (.inr e)⟩⟩⟩
    refine ⟨[a], [], ⟨fun t ht => by simp at ht; subst ht; exact hb, by simp⟩, ?_⟩
    rw [mkProd_cons_nil]
    exact ha.2.2.symm

/-- **The factors of the normal form of a product** are factors of its arguments or `one`. -/
theorem factors_nfc_mult (hE : EqFacts FN PN sig) {a b : Msg FN PN} (ha : NFm sig a)
    (hb : NFm sig b) {z : Msg FN PN} (hz : z ∈ factors (nfc hE (.app "mult" [a, b]))) :
    z ∈ factors a ∨ z ∈ factors b ∨ z = .app BuiltinConstant.dhOne [] := by
  obtain ⟨P1, Q1, h1, rfl⟩ := nfm_prod hD hE ha
  obtain ⟨P2, Q2, h2, rfl⟩ := nfm_prod hD hE hb
  rw [(normalProdFacts hD hE).mult _ _ _ _ h1 h2] at hz
  have hb12 : ∀ t ∈ (P1 ++ P2) ++ (Q1 ++ Q2), Basic sig t := by
    intro t ht
    simp only [List.mem_append] at ht
    rcases ht with (ht | ht) | (ht | ht)
    · exact h1.1 t (List.mem_append_left _ ht)
    · exact h2.1 t (List.mem_append_left _ ht)
    · exact h1.1 t (List.mem_append_right _ ht)
    · exact h2.1 t (List.mem_append_right _ ht)
  have hfp : FactorPair sig (mdiff (P1 ++ P2) (Q1 ++ Q2)) (mdiff (Q1 ++ Q2) (P1 ++ P2)) := by
    refine ⟨fun t ht => ?_, fun t ht ht' => disjoint_mdiff ht ht'⟩
    rcases List.mem_append.1 ht with ht | ht
    · exact hb12 t (List.mem_append_left _ (mem_mdiff ht))
    · exact hb12 t (List.mem_append_right _ (mem_mdiff ht))
  rcases (mem_factors_mkProd hD hfp z).1 hz with hz | hz | ⟨-, -, hz⟩
  · rcases List.mem_append.1 (mem_mdiff hz) with hz | hz
    · exact .inl ((mem_factors_mkProd hD h1 z).2 (.inl hz))
    · exact .inr (.inl ((mem_factors_mkProd hD h2 z).2 (.inl hz)))
  · rcases List.mem_append.1 (mem_mdiff hz) with hz | hz
    · exact .inl ((mem_factors_mkProd hD h1 z).2 (.inr (.inl hz)))
    · exact .inr (.inl ((mem_factors_mkProd hD h2 z).2 (.inr (.inl hz))))
  · exact .inr (.inr hz)

/-- **The factors of the normal form of an inverse** are factors of its argument or `one`. -/
theorem factors_nfc_inv (hE : EqFacts FN PN sig) {a : Msg FN PN} (ha : NFm sig a)
    {z : Msg FN PN} (hz : z ∈ factors (nfc hE (.app "inv" [a]))) :
    z ∈ factors a ∨ z = .app BuiltinConstant.dhOne [] := by
  obtain ⟨P, Q, h, rfl⟩ := nfm_prod hD hE ha
  rw [(normalProdFacts hD hE).inv _ _ h] at hz
  have h' : FactorPair sig Q P := ⟨fun t ht => h.1 t (List.mem_append.2 (List.mem_append.1 ht).symm),
    fun t ht ht' => h.2 t ht' ht⟩
  rcases (mem_factors_mkProd hD h' z).1 hz with hz | hz | ⟨-, -, hz⟩
  · exact .inl ((mem_factors_mkProd hD h z).2 (.inr (.inl hz)))
  · exact .inl ((mem_factors_mkProd hD h z).2 (.inl hz))
  · exact .inr hz

/-- `DH_neutral` is normal. -/
theorem irrM_neutral : IrrM sig (.app BuiltinConstant.dhNeutral [] : Msg FN PN) := by
  intro m' he
  obtain ⟨bs, rfl, hl⟩ := eqE_app_shape (sigAxioms sig) (.symm he)
  simp only [List.length_nil, List.length_eq_zero_iff] at hl
  subst hl
  refine irr_app (fun x hx => by simp at hx) (fun e he θ h => ?_)
  rcases hD.rootCases he θ with ⟨g, args, h', hg⟩ | ⟨_, _, _, h'⟩ | ⟨_, h'⟩ | ⟨_, h'⟩ |
      ⟨_, h'⟩ | ⟨_, h'⟩ | ⟨_, _, h'⟩ | ⟨_, _, h'⟩ | ⟨_, _, h'⟩ | ⟨_, _, _, h'⟩ |
      ⟨_, _, _, h'⟩ | ⟨_, h'⟩ | h' | ⟨_, _, h'⟩ <;> rw [← h] at h' <;>
    simp only [Semantics.Term.app.injEq] at h'
  all_goals first | exact absurd h'.1 (by decide) | skip
  exact hg (h'.1 ▸ by simp [Signature.dhSyms, BuiltinConstant.dhNeutral])

/-- `(x ^ y) ^ z = x ^ (y * z)`. -/
theorem eqS_pow (x y z : Msg FN PN) :
    Semantics.EqE sig.equations (.app "exp" [.app "exp" [x, y], z]) (.app "exp" [x, .app "mult" [y, z]]) :=
  Signature.eqE_iff_completed.2 (by
    simpa [dhRewriteRules_eq, EquationTerm.inst_app, EquationTerm.inst_var] using
      eqD_rule hD 0 (by decide) (fun n => if n = 0 then x else if n = 1 then y else z))

/-- `x ^ one = x`. -/
theorem eqS_one (x : Msg FN PN) :
    Semantics.EqE sig.equations (.app "exp" [x, .app BuiltinConstant.dhOne []]) x :=
  Signature.eqE_iff_completed.2 (by
    simpa [dhRewriteRules_eq, EquationTerm.inst_app, EquationTerm.inst_var] using
      eqD_rule hD 1 (by decide) (fun _ => x))

/-- `DH_neutral ^ x = DH_neutral`. -/
theorem eqS_neutral (x : Msg FN PN) :
    Semantics.EqE sig.equations (.app "exp" [.app BuiltinConstant.dhNeutral [], x])
      (.app BuiltinConstant.dhNeutral []) :=
  Signature.eqE_iff_completed.2 (by
    simpa [dhRewriteRules_eq, EquationTerm.inst_app, EquationTerm.inst_var] using
      eqD_rule hD 4 (by decide) (fun _ => x))

end Algebra

theorem KDSrc.ext {dg dg' : DGraph FN PN} {p p' : List (Nat × Nat)} (h : AExt dg dg' p p')
    {m : Msg FN PN} (hk : KDSrc dg m) : KDSrc dg' m := by
  obtain ⟨⟨ns, hn, _⟩, _, _⟩ := h
  exact hk.prefix hn

/-! ## Realising products, inverses and constants -/

section Realise

variable {X D : List FunctionSymbolName} {T : Theory} {hE : EqFacts FN PN T.sig}
  (hx : StdExt NDSpec.dh X D T (InvDH hE))
  {θ0 : Semantics.GSubst FN PN} (h0 : θ0.RespectsSorts T.sig) (hpair : pairingOk T.sig = true)
  (hD : GraphDH T.sig)

include hx h0 hpair hD

/-- **A factor of a message with a `KU` node** gets one: it is known (`factors_known`), and a
    `KD` node gives a `KU` node (`ku_kd`). -/
theorem ku_factor {dg : DGraph FN PN} {pool : List (Nat × Nat)}
    (hi : AInvX NDSpec.dh T (InvDH hE) dg pool) {a : Msg FN PN} (ha : HasKU dg a)
    {z : Msg FN PN} (hz : z ∈ factors a) :
    ∃ dg', GainsX NDSpec.dh T (InvDH hE) dg dg' pool pool ∧ HasKU dg' z := by
  have hinvC : "inv" ∈ NDSpec.dh.ctorOnly T.sig := by
    rw [NDSpec.dh_ctorOnly, hD.ctor]; simp
  rcases factors_known hi.normal hi.inv.avail hinvC hD.inv_free a ha z hz with h | h
  · exact ⟨dg, GainsX.refl hi, h⟩
  · exact ku_kd hx h0 hE hpair z dg pool hi h

/-- **A normal application of a free symbol**: a constructor node of its normal form. -/
theorem ku_nfc_free {dg : DGraph FN PN} {pool : List (Nat × Nat)}
    (hi : AInvX NDSpec.dh T (InvDH hE) dg pool) {f : FunctionSymbolName}
    (hac : f ∉ (sigSyms T.sig).ac) (hc : f ∉ (sigSyms T.sig).c) {args : List (Msg FN PN)}
    (hcan : canApply T.sig f args.length = true) (hargs : ∀ a ∈ args, HasKU dg a)
    (hb : Msg.Built T.sig (.app f args : Msg FN PN)) (hirr : IrrM T.sig (.app f args)) :
    ∃ dg', GainsX NDSpec.dh T (InvDH hE) dg dg' pool pool ∧ HasKU dg' (nfc hE (.app f args)) := by
  rw [nfc_of_irr hE hb hirr]
  exact constrX_free hx.toStdBase h0 hE hi hac hc hcan hargs hirr

/-- **`one`**: a constructor node. -/
theorem ku_one {dg : DGraph FN PN} {pool : List (Nat × Nat)}
    (hi : AInvX NDSpec.dh T (InvDH hE) dg pool) :
    ∃ dg', GainsX NDSpec.dh T (InvDH hE) dg dg' pool pool ∧
      HasKU dg' (.app BuiltinConstant.dhOne [] : Msg FN PN) := by
  have ⟨ho, hoc⟩ := hD.one_free
  obtain ⟨dg', hg, hk⟩ := constrX_free hx.toStdBase h0 hE hi ho hoc (args := []) hD.onePub
    (by simp) (irrM_one hD)
  rw [cn_app_free ho hoc] at hk
  exact ⟨dg', hg, by simpa using hk⟩

/-- **A normal message whose factors are factors of messages with `KU` nodes, or `one`**, gets
    a `KU` node (`ku_of_factors`). -/
theorem ku_of_factors_of {dg : DGraph FN PN} {pool : List (Nat × Nat)}
    (hi : AInvX NDSpec.dh T (InvDH hE) dg pool) {args : List (Msg FN PN)}
    (hargs : ∀ a ∈ args, HasKU dg a) {t : Msg FN PN} (ht : NFm T.sig t)
    (hf : ∀ z ∈ factors t, (∃ a ∈ args, z ∈ factors a) ∨ z = .app BuiltinConstant.dhOne []) :
    ∃ dg', GainsX NDSpec.dh T (InvDH hE) dg dg' pool pool ∧ HasKU dg' t := by
  obtain ⟨dg1, hg1, hk1⟩ := realize_list_q (fun dg => ∀ a ∈ args, HasKU dg a)
    (fun _ _ _ hq hg a ha => hg.2.hasKU (hq a ha)) (factors t)
    (fun z hz dg pool hi hq => by
      rcases hf z hz with ⟨a, ha, hza⟩ | rfl
      · exact ku_factor hx h0 hpair hD hi (hq a ha) hza
      · exact ku_one hx h0 hpair hD hi)
    dg pool hi hargs
  obtain ⟨dg2, hg2, hk2⟩ := ku_of_factors hx.toStdBase h0 hD t t (.refl _) ht dg1 pool hg1.1 hk1
  exact ⟨dg2, hg1.trans hg2, hk2⟩

/-- **`happ` for `mult`, `inv`, `one` and `DH_neutral`.** -/
theorem happ_prod {f : FunctionSymbolName} (hf : f ≠ "exp") (hfD : f ∈ Signature.dhSyms)
    {args : List (Msg FN PN)} (hcan : canApply T.sig f args.length = true)
    (hargsN : ∀ a ∈ args, NFm T.sig a) {dg : DGraph FN PN} {pool : List (Nat × Nat)}
    (hi : AInvX NDSpec.dh T (InvDH hE) dg pool) (hargs : ∀ a ∈ args, HasKU dg a) :
    ∃ dg', GainsX NDSpec.dh T (InvDH hE) dg dg' pool pool ∧ HasKU dg' (nfc hE (.app f args)) := by
  have hsym := hasSym_of_canApply hcan
  have hb : Msg.Built T.sig (.app f args : Msg FN PN) := .app f args hsym (fun a ha => (hargsN a ha).1)
  have htn : NFm T.sig (nfc hE (.app f args)) := nfc_nfm_built hE hb
  simp only [Signature.dhSyms, List.mem_cons, List.not_mem_nil, or_false] at hfD
  rcases hfD with rfl | rfl | rfl | rfl | rfl
  · exact absurd rfl hf
  · -- a product
    match args, eq_of_soleArity hD.arity_mult hsym with
    | [a, b], _ =>
      refine ku_of_factors_of hx h0 hpair hD hi hargs htn (fun z hz => ?_)
      rcases factors_nfc_mult hD hE (hargsN a (by simp)) (hargsN b (by simp)) hz with h | h | h
      · exact .inl ⟨a, by simp, h⟩
      · exact .inl ⟨b, by simp, h⟩
      · exact .inr h
  · -- an inverse
    match args, eq_of_soleArity hD.arity_inv hsym with
    | [a], _ =>
      refine ku_of_factors_of hx h0 hpair hD hi hargs htn (fun z hz => ?_)
      rcases factors_nfc_inv hD hE (hargsN a (by simp)) hz with h | h
      · exact .inl ⟨a, by simp, h⟩
      · exact .inr h
  · -- `one`
    match args, eq_of_soleArity hD.arity.2.1 hsym with
    | [], _ =>
      exact ku_nfc_free hx h0 hpair hD hi hD.one_free.1 hD.one_free.2 hcan hargs hb (irrM_one hD)
  · -- `DH_neutral`
    match args, eq_of_soleArity hD.arity.2.2 hsym with
    | [], _ =>
      exact ku_nfc_free hx h0 hpair hD hi hD.neutral_free.1 hD.neutral_free.2 hcan hargs hb
        (irrM_neutral hD)

/-- A message with a `KU` node is normal. -/
theorem nfm_of_hasKU {dg : DGraph FN PN} {pool : List (Nat × Nat)}
    (hi : AInvX NDSpec.dh T (InvDH hE) dg pool) {m : Msg FN PN} (h : HasKU dg m) : NFm T.sig m := by
  obtain ⟨j, hj⟩ := h
  exact ⟨hi.built j m (.inl hj), irr_of_kuConc hi.normal hj, cn_of_kuConc hi.normal hj⟩

/-- A message with a `KD` node is normal. -/
theorem nfm_of_kdConc {dg : DGraph FN PN} {pool : List (Nat × Nat)}
    (hi : AInvX NDSpec.dh T (InvDH hE) dg pool) {i : Nat} {m : Msg FN PN} (h : dg.kdConc i m) :
    NFm T.sig m :=
  ⟨hi.built i m (.inr h), irr_of_kdConc hi.normal h, cn_of_kdConc hi.normal h⟩

/-- **A power of a base that is no power and not `DH_neutral`**: its normal form is the base
    (exponent `one`) or the power itself, a constructor node. -/
theorem ku_pow {dg : DGraph FN PN} {pool : List (Nat × Nat)}
    (hi : AInvX NDSpec.dh T (InvDH hE) dg pool) (hcan : canApply T.sig "exp" 2 = true)
    {c e : Msg FN PN} (hc : NFm T.sig c) (he : NFm T.sig e) (hcp : ∀ args, c ≠ .app "exp" args)
    (hc0 : c ≠ .app BuiltinConstant.dhNeutral []) (hkc : HasKU dg c) (hke : HasKU dg e) :
    ∃ dg', GainsX NDSpec.dh T (InvDH hE) dg dg' pool pool ∧
      HasKU dg' (nfc hE (.app "exp" [c, e])) := by
  by_cases he1 : e = .app BuiltinConstant.dhOne []
  · subst he1
    rw [nfc_congr hE (eqS_one hD c), nfc_of_nfm hE hc]
    exact ⟨dg, GainsX.refl hi, hkc⟩
  · have hirr := (irrM_exp_iff hD c e hc he).2 ⟨hcp, hc0, he1⟩
    have hb : Msg.Built T.sig (.app "exp" [c, e] : Msg FN PN) :=
      .app _ _ (hasSym_of_canApply hcan) (fun x hx => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl
        · exact hc.1
        · exact he.1)
    exact ku_nfc_free hx h0 hpair hD hi hD.exp_free.1 hD.exp_free.2 hcan
      (fun x hx => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl
        · exact hkc
        · exact hke) hb hirr

omit hD hx h0 hpair in
/-- Public terms contain only declared, applicable symbols. -/
theorem built_of_public {sig : Signature} (x : Msg FN PN) (h : ¬ x.HasFreshPriv sig) :
    x.Built sig := by
  induction x using Semantics.Msg.ind with
  | hpub p => exact .pub p
  | hfresh n => exact absurd (.fresh n) h
  | happ f args ih =>
    by_cases num : sig.nat = true ∧ Msg.IsNat (.app f args)
    · exact .nat _ num.1 num.2
    have hpub : canApply sig f args.length = true := by
      cases hp : canApply sig f args.length
      · exact absurd (.priv f args hp num) h
      · rfl
    exact .app _ _ (hasSym_of_canApply hpub)
      (fun a ha => ih a ha (fun hf => h (.arg f args a ha hf)))

omit hD in
theorem ku_available {dg : DGraph FN PN} {pool : List (Nat × Nat)}
    (hi : AInvX NDSpec.dh T (InvDH hE) dg pool) {x : Msg FN PN} (hirr : IrrM T.sig x)
    (hx0 : (¬ x.HasFreshPriv T.sig ∧ cn (sigSyms T.sig) x = x) ∨ HasKU dg x) :
    ∃ dg', GainsX NDSpec.dh T (InvDH hE) dg dg' pool pool ∧ HasKU dg' x := by
  rcases hx0 with ⟨hf,hx'⟩ | hk
  · obtain ⟨dg',hg,hk⟩ := ku_noFP hx h0 hE hpair x hf hirr (built_of_public x hf) dg pool hi
    exact ⟨dg',hg,hx' ▸ hk⟩
  · exact ⟨dg, GainsX.refl hi, hk⟩

omit hD in
/-- Pairing two points available before this node constructs its base.
    Irreducibility follows from that of the canonical base. -/
theorem ku_knownPair {dg : DGraph FN PN} {pool : List (Nat × Nat)}
    (hi : AInvX NDSpec.dh T (InvDH hE) dg pool) {c : Msg FN PN} (hc : NFm T.sig c)
    (hpk : dg.KnownPair T.sig dg.nodes.length c) :
    ∃ dg', GainsX NDSpec.dh T (InvDH hE) dg dg' pool pool ∧ HasKU dg' c := by
  obtain ⟨hem,p,q,he,hp,hq⟩ := hpk
  have hirr : IrrM T.sig (.app "em" [p,q]) := by
    intro b hb
    exact hc.2.1 b (((cn_eq_iff (sigAxioms T.sig)).1 (hc.2.2.trans he)).trans hb)
  obtain ⟨dg1,hg1,hp'⟩ := ku_available hx h0 hpair hi (hirr.sub (.arg (by simp) (.refl p)))
    (hp.imp_right (fun ⟨j,_,hj⟩ => ⟨j,hj⟩))
  obtain ⟨dg2,hg2,hq'⟩ := ku_available hx h0 hpair hg1.1 (hirr.sub (.arg (by simp) (.refl q)))
    (hq.imp_right (fun ⟨j,_,hj⟩ => hg1.2.hasKU ⟨j,hj⟩))
  obtain ⟨dg3,hg3,hk⟩ := ku_constr hx h0 hE hpair hg2.1 hem (fun a ha => by
    simp at ha
    rcases ha with rfl | rfl
    · exact hg2.2.hasKU hp'
    · exact hq') hirr
  exact ⟨dg3, (hg1.trans hg2).trans hg3, he.symm ▸ hk⟩

/-- **A power of a power from a `KD` node of the first power** (`ku_dexp`), also where the
    `d_exp` node would be a forbidden exponentiation (`GInst.ForbiddenExp`, the thesis's N6):
    then the normal form `c' ^ d'` is constructed (`ku_pow`) from `KU(c')`, which has no fresh
    names and private symbols (`ku_new`), and `KU(d')`, whose factors are factors of `e`
    (`ku_of_factors_of`). -/
theorem ku_dexpF (hC : CoverFact T.sig hE)
    (hexp : "exp" ∉ (sigSyms T.sig).ac ∧ "exp" ∉ (sigSyms T.sig).c)
    (hcan : canApply T.sig "exp" 2 = true)
    {dg : DGraph FN PN} {pool : List (Nat × Nat)} (hi : AInvX NDSpec.dh T (InvDH hE) dg pool)
    {c d e : Msg FN PN} {i0 : Nat} (hkd : dg.kdConc i0 (.app "exp" [c, d]))
    (hnd : ∀ g0 : GInst FN PN, dg.nodes[i0]? = some g0 → g0.ref.isDExp = false)
    (hku : HasKU dg e) (he1 : e ≠ .app BuiltinConstant.dhOne [])
    (hb : Msg.Built T.sig (.app "exp" [.app "exp" [c, d], e] : Msg FN PN)) :
    ∃ dg', GainsX NDSpec.dh T (InvDH hE) dg dg' pool pool ∧
      HasKU dg' (nfc hE (.app "exp" [.app "exp" [c, d], e])) := by
  let g := dexpNode c d e (nfc hE (.app "exp" [.app "exp" [c, d], e]))
  by_cases hF : g.ForbiddenExp T.sig ∨ dg.ForbiddenBP T.sig dg.nodes.length g
  · obtain ⟨a,b,c',d',hp,hcs,hfp,hfac⟩ :
        ∃ a b c' d' : Msg FN PN,
          g.premises = [⟨"KD", true, [a]⟩, ⟨"KU", true, [b]⟩] ∧
          g.conclusions = [⟨"KD", true, [.app "exp" [c',d']]⟩] ∧
          (¬ c'.HasFreshPriv T.sig ∨ dg.KnownPair T.sig dg.nodes.length c') ∧
          ∀ z ∈ factors d', z ∈ factors b := by
      rcases hF with ⟨-,a,b,c',d',hp,hcs,hfp,hfac⟩ | ⟨-,a,b,c',d',hp,hfac,hh⟩
      · exact ⟨a,b,c',d',hp,hcs,.inl hfp,hfac⟩
      · rcases hh with ⟨hr,_⟩ | ⟨-,hc,hq⟩
        · simp [g,dexpNode] at hr
        · exact ⟨a,b,c',d',hp,hc,.inr hq,hfac⟩
    unfold g at hp hcs
    simp only [dexpNode, List.cons.injEq, Semantics.Fact.mk.injEq, true_and, and_true] at hp hcs
    obtain ⟨-, rfl⟩ := hp
    have hn : NFm T.sig (.app "exp" [c', d']) := hcs ▸ nfc_nfm_built hE hb
    rw [hcs]
    have hcd : cn (sigSyms T.sig) c' = c' ∧ cn (sigSyms T.sig) d' = d' := by
      have := hn.2.2
      rw [cn_app_free hexp.1 hexp.2] at this
      simp only [List.map_cons, List.map_nil, Semantics.Term.app.injEq, List.cons.injEq,
        and_true, true_and] at this
      exact this
    have hc' : NFm T.sig c' := NFm.sub hn (.arg (by simp) (.refl _)) hcd.1
    have hd' : NFm T.sig d' := NFm.sub hn (.arg (by simp) (.refl _)) hcd.2
    obtain ⟨hcp, hc0, -⟩ := (irrM_exp_iff hD c' d' hc' hd').1 hn.2.1
    obtain ⟨dg1, hg1, hk1⟩ := hfp.elim
      (fun h => ku_new hx h0 hpair hi hc' (fun _ _ hf => absurd hf h))
      (ku_knownPair hx h0 hpair hi hc')
    obtain ⟨dg2, hg2, hk2⟩ := ku_of_factors_of hx h0 hpair hD hg1.1 (args := [e])
      (fun a ha => by
        simp only [List.mem_singleton] at ha
        subst ha
        exact hg1.2.hasKU hku) hd' (fun z hz => .inl ⟨e, List.mem_singleton_self _, hfac z hz⟩)
    obtain ⟨dg3, hg3, hk3⟩ := ku_pow hx h0 hpair hD hg2.1 hcan hc' hd' hcp hc0 (hg2.2.hasKU hk1) hk2
    rw [nfc_of_nfm hE hn] at hk3
    exact ⟨dg3, (hg1.trans hg2).trans hg3, hk3⟩
  · exact ku_dexp hx h0 hpair hC hexp hi hkd hnd hku he1 hb
      (fun h => hF (.inl h)) (fun h => hF (.inr h))

/-- **`happ` for `exp`** (Schmidt's Lemma A.12 with A.17, A.18): see the module comment. -/
theorem happ_exp (hC : CoverFact T.sig hE) {args : List (Msg FN PN)}
    (hcan : canApply T.sig "exp" args.length = true)
    (hargsN : ∀ a ∈ args, NFm T.sig a) {dg : DGraph FN PN} {pool : List (Nat × Nat)}
    (hi : AInvX NDSpec.dh T (InvDH hE) dg pool) (hargs : ∀ a ∈ args, HasKU dg a) :
    ∃ dg', GainsX NDSpec.dh T (InvDH hE) dg dg' pool pool ∧
      HasKU dg' (nfc hE (.app "exp" args)) := by
  have hexp := hD.exp_free
  have hsym := hasSym_of_canApply hcan
  have hcM : canApply T.sig "mult" 2 = true := by
    have := hD.ctorConds.1; simp only [Bool.and_eq_true] at this; exact this.1.2
  match args, eq_of_soleArity hD.arity.1 hsym, hcan with
  | [a, b], _, hcan =>
  have ha := hargsN a (by simp)
  have hbn := hargsN b (by simp)
  have hka := hargs a (by simp)
  have hkb := hargs b (by simp)
  have hbuilt : Msg.Built T.sig (.app "exp" [a, b] : Msg FN PN) :=
    .app _ _ hsym (fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact ha.1
      · exact hbn.1)
  -- the product of an exponent with `b`
  have hmul : ∀ (d : Msg FN PN) (dg : DGraph FN PN), AInvX NDSpec.dh T (InvDH hE) dg pool →
      NFm T.sig d → HasKU dg d → HasKU dg b →
      ∃ dg', GainsX NDSpec.dh T (InvDH hE) dg dg' pool pool ∧
        HasKU dg' (nfc hE (.app "mult" [d, b])) := fun d dg hi hd hkd hkb =>
    happ_prod hx h0 hpair hD (f := "mult") (args := [d, b]) (by decide) (by simp [Signature.dhSyms]) hcM
      (fun x hx => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl
        · exact hd
        · exact hbn) hi
      (fun x hx => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl
        · exact hkd
        · exact hkb)
  by_cases hb1 : b = .app BuiltinConstant.dhOne []
  · subst hb1
    rw [nfc_congr hE (eqS_one hD a), nfc_of_nfm hE ha]
    exact ⟨dg, GainsX.refl hi, hka⟩
  by_cases ha0 : a = .app BuiltinConstant.dhNeutral []
  · subst ha0
    rw [nfc_congr hE (eqS_neutral hD b), nfc_of_nfm hE ha]
    exact ⟨dg, GainsX.refl hi, hka⟩
  by_cases hirr : IrrM T.sig (.app "exp" [a, b])
  · exact ku_nfc_free hx h0 hpair hD hi hexp.1 hexp.2 hcan hargs hbuilt hirr
  have hpw : ∃ cd, a = .app "exp" cd := by
    refine Classical.byContradiction (fun hpw => ?_)
    exact hirr ((irrM_exp_iff hD a b ha hbn).2 ⟨fun cd e => hpw ⟨cd, e⟩, ha0, hb1⟩)
  obtain ⟨cd, rfl⟩ := hpw
  match cd, args_length hD.arity.1 ha.1 with
  | [c, d], _ =>
  have hcd : cn (sigSyms T.sig) c = c ∧ cn (sigSyms T.sig) d = d := by
    have := ha.2.2
    rw [cn_app_free hexp.1 hexp.2] at this
    simp only [List.map_cons, List.map_nil, Semantics.Term.app.injEq, List.cons.injEq,
      and_true, true_and] at this
    exact this
  have hc : NFm T.sig c := NFm.sub ha (.arg (by simp) (.refl _)) hcd.1
  have hd : NFm T.sig d := NFm.sub ha (.arg (by simp) (.refl _)) hcd.2
  obtain ⟨hcp, hc0, -⟩ := (irrM_exp_iff hD c d hc hd).1 ha.2.1
  obtain ⟨j, hj⟩ := hka
  rcases hi.shape j _ hj with ha | ⟨n, hn⟩ | ⟨f, args', hf, -, hargs'⟩ | ⟨⟨i, hkdi⟩, -⟩
  · rcases ha.app with h | ⟨_,h⟩
    · cases h
    · exact absurd h (by decide)
  · cases hn
  · -- constructed: `c` and `d` have `KU` nodes, and `c ^ (d * b)` is constructed
    have hf' := hf
    rw [cn_app] at hf'
    obtain ⟨l', hl', -⟩ := cnApp_root (sigSyms T.sig) f (args'.map (cn (sigSyms T.sig)))
    rw [hl'] at hf'
    injection hf' with hfe _
    subst hfe
    rw [cn_app_free hexp.1 hexp.2] at hf
    injection hf with _ hl
    have hcanon : args'.map (cn (sigSyms T.sig)) = args' := by
      conv => rhs; rw [← List.map_id args']
      exact List.map_congr_left (fun x hx => by
        obtain ⟨k, hk⟩ := hargs' x hx
        exact cn_of_kuConc hi.normal hk)
    rw [hcanon] at hl
    subst hl
    have hkc : HasKU dg c := hargs' c (by simp)
    have hkd : HasKU dg d := hargs' d (by simp)
    obtain ⟨dg1, hg1, hk1⟩ := hmul d dg hi hd hkd hkb
    obtain ⟨dg2, hg2, hk2⟩ := ku_pow hx h0 hpair hD hg1.1 (by simpa using hcan) hc
      (nfc_nfm_built hE (.app _ _ (hasSym_of_canApply hcM) (fun x hx => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl
        · exact hd.1
        · exact hbn.1)))
      hcp hc0 (hg1.2.hasKU hkc) hk1
    refine ⟨dg2, hg1.trans hg2, ?_⟩
    rwa [nfc_congr hE ((eqS_pow hD c d b).trans (eqE_bin "exp" (.refl c) (nfc_eqE hE _)))]
  · -- coerced from a `KD` node
    obtain ⟨g, hg, hgc⟩ := hkdi
    cases hdx : g.ref.isDExp
    · exact ku_dexpF hx h0 hpair hD hC hexp (by simpa using hcan) hi ⟨g, hg, hgc⟩
        (fun g0 hg0 => by rw [hg] at hg0; cases hg0; exact hdx) hkb hb1 hbuilt
    · -- a `d_exp` node on `KD(c0 ^ d0)` and `KU(f)`
      obtain ⟨c0, d0, f, rfl, hkf, ⟨i0, hkd0, hnd0⟩, -⟩ := hi.inv.dexp g (List.mem_of_getElem? hg) hdx
      simp only [dexpNode, List.cons.injEq, Semantics.Fact.mk.injEq, true_and, and_true] at hgc
      -- `c ^ d` is the normal form of `(c0 ^ d0) ^ f`
      have hn0 : NFm T.sig (.app "exp" [c0, d0]) := nfm_of_kdConc hx h0 hpair hD hi hkd0
      obtain ⟨dg1, hg1, hk1⟩ := hmul f dg hi (nfm_of_hasKU hx h0 hpair hD hi hkf) hkf hkb
      have heq : Semantics.EqE T.sig.equations (.app "exp" [.app "exp" [c, d], b])
          (.app "exp" [.app "exp" [c0, d0], nfc hE (.app "mult" [f, b])]) := by
        rw [← hgc]
        exact (eqE_bin "exp" (nfc_eqE hE _).symm (.refl b)).trans
          ((eqS_pow hD _ f b).trans (eqE_bin "exp" (.refl _) (nfc_eqE hE _)))
      rw [nfc_congr hE heq]
      by_cases he1 : nfc hE (.app "mult" [f, b]) = .app BuiltinConstant.dhOne []
      · rw [he1, nfc_congr hE (eqS_one hD _), nfc_of_nfm hE hn0]
        obtain ⟨dg2, hg2, hk2⟩ := ku_kd hx h0 hE hpair _ dg1 pool hg1.1 (hg1.2.hasKD ⟨i0, hkd0⟩)
        exact ⟨dg2, hg1.trans hg2, hk2⟩
      · obtain ⟨i1, hkd1, hnd1⟩ := KDSrc.ext hg1.2 ⟨i0, hkd0, hnd0⟩
        suffices h : ∃ dg', GainsX NDSpec.dh T (InvDH hE) dg1 dg' pool pool ∧ HasKU dg'
            (nfc hE (.app "exp" [.app "exp" [c0, d0], nfc hE (.app "mult" [f, b])])) by
          obtain ⟨dg2, hg2, hk2⟩ := h
          exact ⟨dg2, hg1.trans hg2, hk2⟩
        refine ku_dexpF hx h0 hpair hD hC hexp (by simpa using hcan) hg1.1 hkd1 hnd1 hk1 he1 ?_
        refine .app _ _ hsym (fun x hx => ?_)
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl
        · exact hn0.1
        · exact (nfm_of_hasKU hx h0 hpair hD hg1.1 hk1).1

/-- **`happ` of `bk_realizeX` for the Diffie-Hellman symbols.** -/
theorem happ_dh (hC : CoverFact T.sig hE) :
    ∀ f ∈ Signature.dhSyms, ∀ args : List (Msg FN PN), canApply T.sig f args.length = true →
      (∀ a ∈ args, NFm T.sig a) → ∀ (dg : DGraph FN PN) (pool : List (Nat × Nat)),
      AInvX NDSpec.dh T (InvDH hE) dg pool → (∀ a ∈ args, HasKU dg a) →
      ∃ dg', GainsX NDSpec.dh T (InvDH hE) dg dg' pool pool ∧ HasKU dg' (nfc hE (.app f args)) := by
  intro f hf args hcan hargsN dg pool hi hargs
  by_cases he : f = "exp"
  · subst he
    exact happ_exp hx h0 hpair hD hC hcan hargsN hi hargs
  · exact happ_prod hx h0 hpair hD he hf hcan hargsN hi hargs

end Realise

end Tamarin.Cert.DH
