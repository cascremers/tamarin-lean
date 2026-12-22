/-
  The nodes of the standard attacker rules (`ndRules`) keep `InvDH`.

  * `FRAll`: factor restriction under every valuation (not only those that respect sorts);
    `FRAll.instC` for the nodes with canonical representatives.
  * The rules of `ndRules` other than the product's construction and public atoms are `FRAll`:
    copies (`coerce`, `FreshConstr`, `isend`, `irecv`), the constructions of symbols other than
    the product (`frAll_constr`), the element rules (`frAll_elem`) and the destruction rules of
    equations whose left-hand sides apply no `exp` (`destrRules_frAll`, the right-hand side is
    at an accessible position of the destructed term: `afactors_atPos`).
  * `factors_known`: the factors of a message with a `KU` node are known (products by
    `FactorAvail`, inverses by `kuCtor`): the product's construction keeps `FactorAvail`.
  * `ndRules_not_dexp`: no rule of `ndRules` is a `d_exp` rule.
  * `invDH_std`: every node of a rule of `ndRules` keeps `InvDH`.
-/
import TamarinCertCore.DH.DExp
import TamarinCertCore.NormalForm.Deduce

set_option autoImplicit false

namespace Tamarin.Cert.DH

set_option linter.unusedSectionVars false

open Tamarin.Semantics Tamarin.Cert Tamarin.Cert.NormalForm

variable {FN PN : Type} [PubConst PN] [DecidableEq FN] [DecidableEq PN]

/-! ## Factor restriction under every valuation -/

variable {bp : Bool}

variable (FN PN) in
/-- Every accessible factor of an instance of a conclusion is one of an instance of a premise,
    under every valuation. -/
def FRAll (bp : Bool) (r : Semantics.Rule) : Prop :=
  ∀ θ : GSubst FN PN, ∀ fa ∈ r.conclusions, ∀ t ∈ fa.args, ∀ z ∈ afactors bp (t.inst θ),
    ∃ fa' ∈ r.premises, ∃ t' ∈ fa'.args, z ∈ afactors bp (t'.inst θ)

theorem FRAll.instC {S : ACSyms} (hexp : ∀ f ∈ hiddenScalars bp, f ∉ S.ac ∧ f ∉ S.c) (hinv : "inv" ∉ S.ac)
    {r : Semantics.Rule} (hr : FRAll FN PN bp r) (θ : GSubst FN PN) :
    ∀ fa ∈ r.conclusions, ∀ m ∈ (fa.instC S θ).args, ∀ z ∈ afactors bp m,
      ∃ fa' ∈ r.premises, ∃ m' ∈ (fa'.instC S θ).args, z ∈ afactors bp m' := by
  intro fa hfa m hm z hz
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hm
  obtain ⟨z', hz', rfl⟩ := List.mem_map.1 ((mem_afactors_cn S hexp hinv _ z).1 hz)
  obtain ⟨fa', hfa', t', ht', hz''⟩ := hr θ fa hfa t ht z' hz'
  exact ⟨fa', hfa', cn S (t'.inst θ), List.mem_map_of_mem ht',
    (mem_afactors_cn S hexp hinv _ _).2 (List.mem_map_of_mem hz'')⟩

theorem frAll_copy {r : Semantics.Rule}
    (h : ∀ fa ∈ r.conclusions, ∀ t ∈ fa.args, ∃ fa' ∈ r.premises, t ∈ fa'.args) : FRAll FN PN bp r := by
  intro θ fa hfa t ht z hz
  obtain ⟨fa', hfa', ht'⟩ := h fa hfa t ht
  exact ⟨fa', hfa', t, ht', hz⟩

/-- At an argument of a symbol other than `exp`, the accessible factors of the argument are
    accessible factors of the application. -/
theorem afactors_arg {g : FunctionSymbolName} (hg : g ∉ hiddenScalars bp) {args : List (Msg FN PN)}
    {a z : Msg FN PN} (ha : a ∈ args) (hz : z ∈ afactors bp a) : z ∈ afactors bp (.app g args) := by
  rw [mem_afactors_app, accArgs_of_ne hg]
  refine ⟨a, ha, ?_⟩
  unfold gf
  exact List.mem_append_right _ hz

/-- **Along a path that meets no `exp`, the accessible factors of an instance of the subterm
    are accessible factors of the instance of the term.** -/
theorem afactors_atPos {N : List FunctionSymbolName} (hN : ∀ f ∈ hiddenScalars bp, f ∈ N) (θ : GSubst FN PN) :
    ∀ (p : List Nat) (t r : TheoryTerm), TAvoid N t → t.atPos p = some r →
      ∀ z ∈ afactors bp (r.inst θ), z ∈ afactors bp (t.inst θ) := by
  intro p
  induction p with
  | nil => intro t r _ h z hz; simp [Term.atPos] at h; subst h; exact hz
  | cons i p ih =>
    intro t r hav h z hz
    match t, h, hav with
    | .app f as, h, hav =>
      simp only [Term.atPos] at h
      cases hi : as[i]? with
      | none => simp [hi] at h
      | some a =>
        simp only [hi, Option.bind_some] at h
        have ha : a ∈ as := List.mem_of_getElem? hi
        obtain ⟨hf, hargs⟩ := hav.args
        rw [Term.inst_app]
        exact afactors_arg (fun he => hf (hN _ he)) (List.mem_map_of_mem ha)
          (ih a r (hargs a ha) h z hz)

/-! ## The rules of `ndRules` -/

/-- The construction of a symbol other than the product. -/
theorem frAll_constr (fs : FunSym) (hm : fs.name ≠ "mult") : FRAll FN PN bp (constrRule fs).rule := by
  intro θ fa hfa t ht z hz
  simp only [constrRule, List.mem_singleton] at hfa
  subst hfa
  simp only [kuFact, List.mem_singleton] at ht
  subst ht
  rw [Term.inst_app, mem_afactors_app] at hz
  obtain ⟨a, ha, hz⟩ := hz
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 (mem_of_mem_accArgs ha)
  unfold gf at hz
  simp only [hm, ↓reduceIte, List.nil_append] at hz
  exact ⟨kuFact x, List.mem_map_of_mem hx, x, by simp [kuFact], hz⟩

/-- An element rule, of a symbol other than `exp`. -/
theorem frAll_elem (nm : String) {f : FunctionSymbolName} (hf : f ∉ hiddenScalars bp) :
    FRAll FN PN bp (elemRule nm f).rule := by
  intro θ fa hfa t ht z hz
  simp only [elemRule, List.mem_singleton] at hfa
  subst hfa
  simp only [kdFact, List.mem_singleton] at ht
  subst ht
  refine ⟨kdFact (.app f [vx, vy]), by simp [elemRule], .app f [vx, vy], by simp [kdFact], ?_⟩
  rw [Term.inst_app]
  exact afactors_arg hf (by simp) hz

/-- The destruction rules along a path to the right-hand side, in a term that applies no
    `exp`. -/
theorem destrRulesAt_frAll (sig : Signature) {N : List FunctionSymbolName} (hN : ∀ f ∈ hiddenScalars bp, f ∈ N)
    (r : TheoryTerm) :
    ∀ (pos : List Nat) (uprems : List TheoryTerm) (t : TheoryTerm) (pd : String) (fs : List String),
      TAvoid N t → t.atPos pos = some r →
      ∀ d ∈ destrRulesAt sig r uprems t pos pd fs, FRAll FN PN bp d.rule := by
  intro pos
  induction pos with
  | nil => intro uprems t pd fs _ _ d hd; simp [destrRulesAt] at hd
  | cons i p ih =>
    intro uprems t pd fs hav hpos d hd
    cases t with
    | app f as =>
      simp only [Term.atPos] at hpos
      cases hi : as[i]? with
      | none => simp [hi] at hpos
      | some a =>
        simp only [hi, Option.bind_some] at hpos
        have ha : a ∈ as := List.mem_of_getElem? hi
        have hava := hav.args.2 a ha
        simp only [destrRulesAt, hi, Option.getD_some] at hd
        split at hd
        · cases hd
        split at hd
        · cases hd
        rcases List.mem_append.1 hd with h | h
        · split at h
          · rw [List.mem_singleton.1 h]
            intro θ fa hfa t ht z hz
            simp only [kdFact, List.mem_singleton] at hfa
            subst hfa
            simp only [List.mem_singleton] at ht
            subst ht
            exact ⟨kdFact a, by simp, a, by simp [kdFact], afactors_atPos hN θ p a t hava hpos z hz⟩
          · cases h
        · exact ih _ a _ _ hava hpos d h
    | var _ => simp [Term.atPos] at hpos
    | pub _ => simp [Term.atPos] at hpos
    | fresh e => exact e.elim

/-- The destruction rules of an equation whose left-hand side applies no `exp`. -/
theorem destrRules_frAll (sig : Signature) {N : List FunctionSymbolName} (hN : ∀ f ∈ hiddenScalars bp, f ∈ N)
    {e : Equation} (he : TAvoid N e.lhs.toTerm) : ∀ d ∈ destrRules sig e, FRAll FN PN bp d.rule := by
  intro d hd
  unfold destrRules at hd
  dsimp only at hd
  split at hd
  · rename_i f args hl
    split at hd
    · cases hd
    · obtain ⟨pos, hpos, hd⟩ := List.mem_flatMap.1 hd
      have hat : e.lhs.toTerm.atPos pos = some e.rhs.toTerm := by
        have := (List.mem_filter.1 hpos).2
        simpa using this
      exact destrRulesAt_frAll sig hN _ pos [] _ "" [] he hat d hd
  · cases hd

/-- The rules of `ndRules`: special, constructions, destructions of equations, element
    rules. -/
theorem ndRules_cases {sig : Signature} {r : NRule} (hr : r ∈ ndRules sig) :
    (r ∈ specialRules ∨ r = natRule) ∨ (∃ fs : FunSym, r = constrRule fs) ∨ (∃ e ∈ sig.rules, r ∈ destrRules sig e) ∨
      ∃ nm f, r = elemRule nm f ∧ f ∈ elemSyms sig ∧ (nm = "_union" ∨ ∃ d, nm = "_0_" ++ d) := by
  unfold ndRules at hr
  simp only [List.mem_append] at hr
  rcases hr with ((hr | (hr | hr)) | hr) | hr
  · exact .inl (.inl hr)
  · obtain ⟨f, _, rfl⟩ := List.mem_map.1 hr
    exact .inr (.inl ⟨f, rfl⟩)
  · split at hr
    · exact .inl (.inr (List.mem_singleton.mp hr))
    · cases hr
  · obtain ⟨e, he, hd⟩ := List.mem_flatMap.1 hr
    exact .inr (.inr (.inl ⟨e, he, hd⟩))
  · unfold elemRules at hr
    simp only [List.mem_append, List.mem_filterMap] at hr
    rcases hr with hr | ⟨s, hs, hs'⟩
    · split at hr
      · rename_i hm
        exact .inr (.inr (.inr ⟨_, _, List.mem_singleton.1 hr, by simp [elemSyms, hm], .inl rfl⟩))
      · cases hr
    · obtain ⟨d, hd, rfl⟩ := Option.map_eq_some_iff.1 hs'
      refine .inr (.inr (.inr ⟨_, _, rfl, ?_, .inr ⟨d, rfl⟩⟩))
      simp only [elemSyms, List.mem_append, List.mem_map, List.mem_filter]
      exact .inr ⟨s, ⟨hs, by simp [hd]⟩, rfl⟩

/-! ## No rule of `ndRules` is a `d_exp` rule -/

theorem destrName_digit (i : Nat) (s : String) :
    (("_" ++ toString i ++ s).toList[1]?).map Char.isDigit = some true := by
  obtain ⟨c,l,hl⟩ := List.exists_cons_of_ne_nil (Nat.toDigits_ne_nil (n := i) (b := 10))
  have hc : c.isDigit = true :=
    Nat.isDigit_of_mem_toDigits (by decide) (by decide) (hl ▸ List.mem_cons_self ..)
  simp [hl,hc]

theorem destrRulesAt_name (sig : Signature) (r : TheoryTerm) :
    ∀ (pos : List Nat) (uprems : List TheoryTerm) (t : TheoryTerm) (pd : String) (fs : List String),
      ∀ d ∈ destrRulesAt sig r uprems t pos pd fs, ∃ (i : Nat) (s : String), d.ref = .destr ("_" ++ toString i ++ s) := by
  intro pos
  induction pos with
  | nil => intro uprems t pd fs d hd; simp [destrRulesAt] at hd
  | cons i p ih =>
    intro uprems t pd fs d hd
    cases t with
    | app f as =>
      simp only [destrRulesAt] at hd
      split at hd
      · cases hd
      split at hd
      · cases hd
      rcases List.mem_append.1 hd with h | h
      · split at h
        · rw [List.mem_singleton.1 h]
          exact ⟨i, pd ++ String.join ((fs ++ [f]).map ("_" ++ ·)), by simp [String.append_assoc]⟩
        · cases h
      · exact ih _ _ _ _ d h
    | var _ => simp [destrRulesAt] at hd
    | pub _ => simp [destrRulesAt] at hd
    | fresh _ => simp [destrRulesAt] at hd

/-- Standard destructors have a digit after the initial underscore.
    No rule of `ndRules` uses a reserved DH or pairing destructor name. -/
theorem ndRules_not_dexp {sig : Signature} {r : NRule} (hr : r ∈ ndRules sig) :
    (r.ref.isDExp || r.ref.isDBP) = false := by
  rcases ndRules_cases hr with (hr | rfl) | ⟨fs, rfl⟩ | ⟨e, _, hd⟩ | ⟨nm, f, rfl, hf⟩
  · simp only [specialRules, List.mem_cons, List.mem_nil_iff, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> rfl
  · rfl
  · rfl
  · unfold destrRules at hd
    dsimp only at hd
    split at hd
    · split at hd
      · cases hd
      · obtain ⟨pos, _, hd⟩ := List.mem_flatMap.1 hd
        obtain ⟨i, s, h⟩ := destrRulesAt_name sig _ pos [] _ "" [] r hd
        rw [h]
        have h := destrName_digit i s
        simp only [RuleRef.isDExp, RuleRef.isDBP, Bool.or_eq_false_iff, beq_eq_false_iff_ne]
        refine ⟨?_, ?_, ?_⟩ <;> intro h' <;> rw [h'] at h <;> contradiction
    · cases hd
  · obtain ⟨-, hn⟩ := hf
    show ((nm == "_exp") || ((nm == "_pmult") || (nm == "_em"))) = false
    rcases hn with rfl | ⟨d, rfl⟩
    · decide
    · simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]
      refine ⟨?_, ?_, ?_⟩ <;> intro h <;>
        have := congrArg (fun t => t.toList[1]?) h <;> simp at this

/-! ## The other destruction rule of the table -/

/-- The table's `d_inv`. -/
def dinvRow : NRule := DH.row (.destr "_inv") "d_inv" [DH.kd (DH.iv (DH.v 1))] [] [DH.kd (DH.v 1)]

theorem dhTable_other :
    ∀ r ∈ DH.dhTable.filter NRule.isDestr, r.ref = .destr "_exp" ∨ r = dinvRow := by
  decide

theorem frAll_dinv : FRAll FN PN bp dinvRow.rule := by
  intro θ fa hfa t ht z hz
  simp only [dinvRow, DH.row, DH.kd, List.mem_singleton] at hfa
  subst hfa
  simp only [kdFact, List.mem_singleton] at ht
  subst ht
  refine ⟨kdFact (DH.iv (DH.v 1)), by simp [dinvRow, DH.row, DH.kd], DH.iv (DH.v 1), by simp [kdFact], ?_⟩
  simp only [DH.iv, Term.inst_app, List.map_cons, List.map_nil]
  exact afactors_arg (by cases bp <;> decide) (List.mem_singleton_self _) hz

/-! ## The factors of a message with a `KU` node are known -/

theorem eq_of_map_eq_self {α : Type} {f : α → α} : ∀ {l : List α}, l.map f = l → ∀ a ∈ l, f a = a
  | [], _, _, ha => absurd ha List.not_mem_nil
  | _ :: _, h, a, ha => by
    simp only [List.map_cons, List.cons.injEq] at h
    rcases List.mem_cons.1 ha with rfl | ha
    · exact h.1
    · exact eq_of_map_eq_self h.2 a ha

/-- **The factors of a message with a `KU` node are known**: those of a product are accessible
    factors (`FactorAvail`), the arguments of an inverse have `KU` nodes (`kuCtor`). -/
theorem factors_known {T : Theory} {dg : DGraph FN PN} (hn : dg.NormalCore NDSpec.dh T)
    (hA : FactorAvail T.sig.bp dg) (hinvC : "inv" ∈ NDSpec.dh.ctorOnly T.sig)
    (hinv : "inv" ∉ (sigSyms T.sig).ac ∧ "inv" ∉ (sigSyms T.sig).c) :
    ∀ m : Msg FN PN, HasKU dg m → ∀ z ∈ factors m, Known dg z := by
  intro m
  induction m using msg_ind with
  | hpub p => intro h z hz; rw [factors_pub, List.mem_singleton] at hz; subst hz; exact .inl h
  | hfresh n => intro h z hz; rw [factors_fresh, List.mem_singleton] at hz; subst hz; exact .inl h
  | happ g args ih =>
    intro hk z hz
    obtain ⟨j, hj⟩ := hk
    by_cases hm : g = "mult"
    · subst hm
      refine hA (j, 0) _ (conc_of_kuConc hj) _ (List.mem_singleton_self _) z ?_
      rw [afactors_app]
      simp only [↓reduceIte]
      exact List.mem_append_left _ (by rwa [factors_mult] at hz)
    by_cases hi : g = "inv"
    · subst hi
      rw [factors_inv, List.mem_flatMap] at hz
      obtain ⟨a, ha, hz⟩ := hz
      have hcn := cn_of_kuConc hn hj
      rw [cn_app_free hinv.1 hinv.2] at hcn
      simp only [Term.app.injEq, true_and] at hcn
      have hca : cn (sigSyms T.sig) a = a := eq_of_map_eq_self hcn a ha
      obtain ⟨i, _, hi'⟩ := (hn.kuCtor j _ hj "inv" hinvC args (.refl _)).2 a ha
      rw [hca] at hi'
      exact ih a ha ⟨i, hi'⟩ z hz
    · rw [factors_other hm hi, List.mem_singleton] at hz; subst hz; exact .inl ⟨j, hj⟩

/-- Scaling preserves the accessible factors of the point. Pairing keeps
    the factors of both points and hides the scalar in the exponent. -/
theorem frAll_bp {sig : Signature} {r : NRule} (hr : r ∈ BP.rules sig) :
    FRAll FN PN sig.bp r.rule := by
  have hp : sig.bp = true := by
    cases hn : sig.bp
    · simp [BP.rules,hn] at hr
    · rfl
  rw [hp]
  rcases BP.mem_rules hr with rfl | ⟨⟨a,b,c⟩, _, rfl⟩ | ⟨⟨a,b,c⟩, _, rfl⟩ <;>
      (try cases c) <;>
      simp [FRAll, BP.mixedRow, BP.scaleRow, BP.pairRow, BP.point, BP.pairing,
        row, kd, ku, ex, kdFact, kuFact, Term.inst_app, afactors_app, accArgs] <;>
      (intro _ _ h; first | exact h.symm | exact .inl h)

/-! ## The nodes of `ndRules` keep `InvDH` -/

/-- The accessible factors of the conclusions of a node of a factor-restricted rule are known,
    if those of the graph's conclusions are. -/
theorem avail_of_fr {ND : NDSpec} {T : Theory}
    (hexp : ∀ f ∈ hiddenScalars T.sig.bp, f ∉ (sigSyms T.sig).ac ∧ f ∉ (sigSyms T.sig).c)
    (hinv : "inv" ∉ (sigSyms T.sig).ac) {dg : DGraph FN PN} (hA : FactorAvail T.sig.bp dg)
    {g : GInst FN PN} {src : List (Nat × Nat)} (ok : NodeOk ND T dg g src) {r : NRule}
    {θ : GSubst FN PN} (hθ : θ.RespectsSorts T.sig) (hg : g = r.instC (sigSyms T.sig) θ)
    (hFR : r.rule.FactorRestricted FN PN T.sig) :
    ∀ fa ∈ g.conclusions, ∀ m ∈ fa.args, ∀ z ∈ afactors T.sig.bp m, Known (addNode dg g src) z := by
  subst hg
  intro fa hfa m hm z hz
  obtain ⟨fa0, hfa0, rfl⟩ := List.mem_map.1 hfa
  obtain ⟨fa', hfa', m', hm', hz'⟩ := hFR.instC hexp hinv hθ fa0 hfa0 m hm z hz
  have hmem : fa'.instC (sigSyms T.sig) θ ∈ (r.instC (sigSyms T.sig) θ).premises :=
    List.mem_map_of_mem hfa'
  obtain ⟨v, hv, hve⟩ := List.getElem_of_mem hmem
  have hvs : v < src.length := by rw [ok.len]; exact hv
  have hc : dg.conc src[v] = (r.instC (sigSyms T.sig) θ).premises[v]? :=
    ok.srcFact v _ (List.getElem?_eq_getElem hvs)
  rw [List.getElem?_eq_getElem hv, hve] at hc
  exact (hA _ _ hc m' hm' z hz').add

theorem FRAll.fr {r : Semantics.Rule} {sig : Signature} (h : FRAll FN PN sig.bp r) :
    r.FactorRestricted FN PN sig := fun θ _ => h θ

/-- **The product's construction keeps `FactorAvail`**: the factors of its arguments are known
    (`factors_known`, the arguments have `KU` nodes by `kuCtor`), and so are their accessible
    factors. -/
theorem avail_constr_mult {T : Theory} {hE : EqFacts FN PN T.sig}
    (hexp : ∀ f ∈ hiddenScalars T.sig.bp, f ∉ (sigSyms T.sig).ac ∧ f ∉ (sigSyms T.sig).c)
    (hinv : "inv" ∉ (sigSyms T.sig).ac ∧ "inv" ∉ (sigSyms T.sig).c)
    (hmultC : "mult" ∈ NDSpec.dh.ctorOnly T.sig) (hinvC : "inv" ∈ NDSpec.dh.ctorOnly T.sig)
    {dg : DGraph FN PN} {pool : List (Nat × Nat)} {g : GInst FN PN} {src : List (Nat × Nat)}
    (hi : AInv NDSpec.dh T dg pool) (hI : InvDH hE dg) (ok : NodeOk NDSpec.dh T dg g src)
    {fs : FunSym} {θ : GSubst FN PN} (hg : g = (constrRule fs).instC (sigSyms T.sig) θ)
    (hm : fs.name = "mult") :
    ∀ fa ∈ g.conclusions, ∀ m ∈ fa.args, ∀ z ∈ afactors T.sig.bp m, Known (addNode dg g src) z := by
  intro fa hfa m hm' z hz
  have hgc : g.conclusions = [⟨"KU", true, [cn (sigSyms T.sig)
      (.app "mult" (((List.range fs.arity).map cvar).map (·.inst θ)))]⟩] := by
    rw [hg]; simp [NRule.instC, constrRule, Semantics.Fact.instC, kuFact, Term.inst_app, hm]
  rw [hgc] at hfa
  simp only [List.mem_singleton] at hfa
  subst hfa
  simp only [List.mem_singleton] at hm'
  subst hm'
  have hctor := (ok.ctor _ hgc "mult" hmultC _ (eqE_cn (sigAxioms T.sig) _).symm).2
  obtain ⟨z', hz', rfl⟩ := List.mem_map.1 ((mem_afactors_cn _ hexp hinv.1 _ z).1 hz)
  rw [mem_afactors_app, accArgs_of_ne (by cases T.sig.bp <;> decide)] at hz'
  obtain ⟨a, ha, hz'⟩ := hz'
  obtain ⟨i, hi'⟩ := hctor a ha
  unfold gf at hz'
  simp only [↓reduceIte, List.mem_append] at hz'
  rcases hz' with h | h
  · exact (factors_known hi.normal hI.avail hinvC hinv _ ⟨i, hi'⟩ _
      ((mem_factors_cn _ hinv.1 a _).2 (List.mem_map_of_mem h))).add
  · exact (hI.avail (i, 0) _ (conc_of_kuConc hi') _ (List.mem_singleton_self _) _
      ((mem_afactors_cn _ hexp hinv.1 a _).2 (List.mem_map_of_mem h))).add

/-- A sorted numeral contains no exponent or scalar factors. -/
theorem afactors_nat {bp : Bool} {m : Msg FN PN} (hn : m.IsNat) : afactors bp m = [] := by
  unfold afactors
  exact List.flatMap_eq_nil_iff.mpr fun s hs => by
    rw [not_isMult_of_isNat hn s hs]
    rfl

/-- **Every node of a rule of `ndRules` keeps `InvDH`.** -/
theorem invDH_std {T : Theory} {hE : EqFacts FN PN T.sig}
    (hexp : ∀ f ∈ hiddenScalars T.sig.bp, f ∉ (sigSyms T.sig).ac ∧ f ∉ (sigSyms T.sig).c)
    (hinv : "inv" ∉ (sigSyms T.sig).ac ∧ "inv" ∉ (sigSyms T.sig).c)
    (hmultC : "mult" ∈ NDSpec.dh.ctorOnly T.sig) (hinvC : "inv" ∈ NDSpec.dh.ctorOnly T.sig)
    (havoid : ∀ e ∈ T.sig.rules, TAvoid (active T.sig) e.lhs.toTerm)
    (helem : ∀ f ∈ elemSyms T.sig, f ∉ hiddenScalars T.sig.bp)
    {dg : DGraph FN PN} {pool : List (Nat × Nat)} {g : GInst FN PN} {src : List (Nat × Nat)}
    (hi : AInv NDSpec.dh T dg pool) (hI : InvDH hE dg) (ok : NodeOk NDSpec.dh T dg g src)
    (hatt : AttRef g.ref)
    (hnd : ∃ r ∈ ndRules T.sig, ∃ θ : GSubst FN PN, g = r.instC (sigSyms T.sig) θ) :
    InvDH hE (addNode dg g src) := by
  obtain ⟨hgd,hbp⟩ : g.ref.isDExp = false ∧ g.ref.isDBP = false := by
    obtain ⟨r, hr, θ, rfl⟩ := hnd
    exact Bool.or_eq_false_iff.1 (ndRules_not_dexp hr)
  have hsrc : ∀ (v : Nat) (c : Nat × Nat), src[v]? = some c → c.1 < dg.nodes.length := by
    intro v c h
    have hv : v < g.premises.length := by rw [← ok.len]; exact (List.getElem?_eq_some_iff.1 h).1
    have := ok.srcFact v c h
    rw [List.getElem?_eq_getElem hv] at this
    exact conc_lt this
  refine hI.add (fun e he => ?_) hsrc (fun h => by rw [hgd] at h; cases h) ?_
    (fun h => by rw [hgd] at h; cases h) (.inl hbp) (not_forbiddenBP hgd hbp)
  · obtain ⟨_, f, hc, hp⟩ := hi.normal.dg1 e he
    exact ⟨conc_lt hc, prem_lt hp⟩
  obtain ⟨r, hr, θ, hθ, hg⟩ := ok.inst
  have href : g.ref = r.ref := by rw [hg]; rfl
  have fr := fun (h : r.rule.FactorRestricted FN PN T.sig) =>
    avail_of_fr (ND := NDSpec.dh) hexp hinv.1 hI.avail ok hθ hg h
  unfold dgRules at hr
  simp only [List.mem_append, List.mem_map, List.mem_singleton] at hr
  rcases hr with (⟨r0, _, rfl⟩ | rfl) | hr
  · rw [href] at hatt; exact absurd hatt id
  · rw [href] at hatt; exact absurd hatt id
  rw [NDSpec.dh_rules] at hr
  rcases List.mem_append.1 hr with hr | hr
  · rcases ndRules_cases hr with (hr | rfl) | ⟨fs, rfl⟩ | ⟨e, he, hd⟩ | ⟨nm, f, rfl, hf, -⟩
    · simp only [specialRules, List.mem_cons, List.mem_nil_iff, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl
      · exact fr (FRAll.fr (frAll_copy (by simp [coerceRule, kuFact, kdFact])))
      · -- `PubConstr`: a public name has no factors
        refine fr (fun θ' hθ' fa hfa t ht z hz => ?_)
        simp only [pubRule, kuFact, List.mem_singleton] at hfa
        subst hfa
        simp only [List.mem_singleton] at ht
        subst ht
        obtain ⟨p, hp⟩ := hθ' ⟨"x", .pub⟩
        rw [vxPub, Term.inst_var, hp, afactors_pub] at hz
        cases hz
      · exact fr (FRAll.fr (frAll_copy (by simp [freshCRule, kuFact, frFact])))
      · exact fr (FRAll.fr (frAll_copy (by simp [isendRule, inFact, kuFact])))
      · exact fr (FRAll.fr (frAll_copy (by simp [irecvRule, outFact, kdFact])))
    · refine fr (fun θ' hθ' fa hfa t ht z hz => ?_)
      simp only [natRule, kuFact, List.mem_singleton] at hfa
      subst hfa
      simp only [List.mem_singleton] at ht
      subst ht
      rw [Term.inst_var, afactors_nat (hθ' ⟨"x", .nat⟩)] at hz
      cases hz
    · by_cases hm : fs.name = "mult"
      · exact avail_constr_mult hexp hinv hmultC hinvC hi hI ok hg hm
      · exact fr (FRAll.fr (frAll_constr fs hm))
    · exact fr (FRAll.fr (destrRules_frAll T.sig (N := active T.sig)
        (by intro f hf; cases h : T.sig.bp <;> simp [active,hiddenScalars,h,Signature.dhSyms] at hf ⊢ <;> grind) (havoid e he) r hd))
    · exact fr (FRAll.fr (frAll_elem nm (helem f hf)))
  rcases List.mem_append.1 hr with hr | hr
  · unfold dhRules at hr
    split at hr
    · rcases dhTable_other r hr with h | rfl
      · rw [href, h] at hgd; cases hgd
      · exact fr (FRAll.fr frAll_dinv)
    · cases hr
  · exact fr (FRAll.fr (frAll_bp hr))

end Tamarin.Cert.DH
