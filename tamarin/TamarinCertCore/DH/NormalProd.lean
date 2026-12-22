/-
  The normal forms of products, inverses and powers, `normalProdFacts : NormalProdFacts sig hE`
  (`Cert/DH/Interfaces.lean`).

  * The rewrite rules of a signature of the fragment are its stated equations, whose left-hand
    sides are applications of symbols other than Diffie-Hellman's, and Lankford's thirteen rules
    (`GraphDH.rule_cases`); `rootRedex` lists the instances of their left-hand sides by root.
  * `flatC t`: the factors of the canonical representative of `t` (`unfoldAC "mult"`), the same
    for messages equal modulo the axioms.
  * `irr_of_flat`: a message whose factors, modulo the axioms, are among basic factors `B` and at
    most one inverse `inv X` of a product of basic factors `Q` that share none with `B`, has no
    redex. Hence `normal`.
  * `shape`: the factors of a normal product are basic but for one inverse at most, whose
    argument's factors are basic and disjoint from the others; a redex modulo the axioms
    otherwise.
  * `mult`, `inv`: the products are equal modulo the equations (a word of signed factors,
    `sval`), and the result is a canonical normal form.
  * `exp`: the three rules with `exp` at the root.
-/
import TamarinCertCore.DH.Interfaces
import TamarinCertCore.NormalForm.Ctor

namespace Tamarin.Cert.DH

open Tamarin.Semantics Tamarin.Cert Tamarin.Cert.NormalForm

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

variable {FN PN : Type} [PubConst PN] [DecidableEq FN] [DecidableEq PN] {sig : Signature}

/-! ## The rules -/

/-- Lankford's thirteen rules, written out (`dhRewriteRules`). -/
theorem dhRewriteRules_eq : dhRewriteRules =
    [ ⟨.app "exp" [.app "exp" [.var 0, .var 1], .var 2], .app "exp" [.var 0, .app "mult" [.var 1, .var 2]]⟩,
      ⟨.app "exp" [.var 0, .app "one" []], .var 0⟩,
      ⟨.app "mult" [.var 0, .app "one" []], .var 0⟩,
      ⟨.app "mult" [.var 0, .app "inv" [.var 0]], .app "one" []⟩,
      ⟨.app "exp" [.app "DH_neutral" [], .var 0], .app "DH_neutral" []⟩,
      ⟨.app "inv" [.app "inv" [.var 0]], .var 0⟩,
      ⟨.app "inv" [.app "one" []], .app "one" []⟩,
      ⟨.app "mult" [.app "inv" [.var 0], .app "inv" [.var 1]], .app "inv" [.app "mult" [.var 0, .var 1]]⟩,
      ⟨.app "mult" [.app "inv" [.app "mult" [.var 0, .var 1]], .var 1], .app "inv" [.var 0]⟩,
      ⟨.app "inv" [.app "mult" [.app "inv" [.var 0], .var 1]], .app "mult" [.var 0, .app "inv" [.var 1]]⟩,
      ⟨.app "mult" [.var 0, .app "mult" [.app "inv" [.var 0], .var 1]], .var 1⟩,
      ⟨.app "mult" [.app "inv" [.var 0], .app "mult" [.app "inv" [.var 1], .var 2]],
        .app "mult" [.app "inv" [.app "mult" [.var 0, .var 1]], .var 2]⟩,
      ⟨.app "mult" [.app "inv" [.app "mult" [.var 0, .var 1]], .app "mult" [.var 1, .var 2]],
        .app "mult" [.app "inv" [.var 0], .var 2]⟩ ] := rfl

/-- The point scaling and pairing rules, in the orientation used by the checker. -/
theorem bpRewriteRules_eq : bpRewriteRules =
    [⟨.app "pmult" [.app "one" [], .var 3], .var 3⟩,
     ⟨.app "pmult" [.var 0, .app "pmult" [.var 1, .var 3]], .app "pmult" [.app "mult" [.var 0, .var 1], .var 3]⟩,
     ⟨.app "em" [.app "pmult" [.var 0, .var 3], .var 4], .app "exp" [.app "em" [.var 3, .var 4], .var 0]⟩] := rfl

theorem bp_lhs_root {e : Equation} (he : e ∈ bpRewriteRules) :
    ∃ g ps, e.lhs = .app g ps ∧ g ∈ Signature.bpSyms := by
  rw [bpRewriteRules_eq] at he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl <;> exact ⟨_, _, rfl, by decide⟩

theorem GraphDH.mem_rewriteRules (hD : GraphDH sig) {e : Equation} (he : e ∈ sig.rewriteRules) :
    e ∈ sig.rules ∨ e ∈ dhRewriteRules ∨ sig.bp = true ∧ e ∈ bpRewriteRules := by
  have hb := hD.base
  have hxor : sig.xor = false := hb.xor
  have hu : sig.ac.flatMap acSymRewriteRules = [] := by
    rw [List.flatMap_eq_nil_iff]
    intro s hs
    simp [acSymRewriteRules, hb.acUnit s hs]
  cases hbp : sig.bp <;>
    simp [Signature.rewriteRules, hxor, hbp, hD.dh, hu, Signature.stated] at he ⊢ <;> exact he.imp_left And.left

/-- A stated equation has an application of a symbol other than Diffie-Hellman's at the root. -/
theorem GraphDH.stated_root (hD : GraphDH sig) {e : Equation} (he : e ∈ sig.rules) :
    ∃ g ps, e.lhs = .app g ps ∧ g ∉ active sig := by
  have hr : e ∈ ({ sig with dh := false, bp := false } : Signature).rewriteRules := by
    rw [hD.base.rewriteRules_eq]
    exact (show e ∈ sig.stated by rwa [Signature.stated_of_derived_nil hD.derived])
  obtain ⟨g, ps, hl, -⟩ := hD.base.roots e hr
  have hav : avoidsSyms (active sig) e.lhs = true := (hD.avoid e he).1
  rw [hl] at hav
  simp only [avoidsSyms, Bool.and_eq_true, Bool.not_eq_true'] at hav
  exact ⟨g, ps, hl, fun hm => by rw [List.contains_iff_mem.2 hm] at hav; cases hav.1⟩

/-- **The redexes at the root**, by the root of the left-hand side. -/
theorem GraphDH.rootCases (hD : GraphDH sig) {e : Equation} (he : e ∈ sig.rewriteRules)
    (θ : Nat → Msg FN PN) :
    (∃ g args, e.lhs.inst θ = .app g args ∧ g ∉ Signature.dhSyms) ∨
    (∃ a b c, e.lhs.inst θ = .app "exp" [.app "exp" [a, b], c]) ∨
    (∃ a, e.lhs.inst θ = .app "exp" [a, .app "one" []]) ∨
    (∃ a, e.lhs.inst θ = .app "exp" [.app "DH_neutral" [], a]) ∨
    (∃ a, e.lhs.inst θ = .app "mult" [a, .app "one" []]) ∨
    (∃ a, e.lhs.inst θ = .app "mult" [a, .app "inv" [a]]) ∨
    (∃ a b, e.lhs.inst θ = .app "mult" [.app "inv" [a], .app "inv" [b]]) ∨
    (∃ a b, e.lhs.inst θ = .app "mult" [.app "inv" [.app "mult" [a, b]], b]) ∨
    (∃ a b, e.lhs.inst θ = .app "mult" [a, .app "mult" [.app "inv" [a], b]]) ∨
    (∃ a b c, e.lhs.inst θ = .app "mult" [.app "inv" [a], .app "mult" [.app "inv" [b], c]]) ∨
    (∃ a b c, e.lhs.inst θ = .app "mult" [.app "inv" [.app "mult" [a, b]], .app "mult" [b, c]]) ∨
    (∃ a, e.lhs.inst θ = .app "inv" [.app "inv" [a]]) ∨
    (e.lhs.inst θ = .app "inv" [.app "one" []]) ∨
    (∃ a b, e.lhs.inst θ = .app "inv" [.app "mult" [.app "inv" [a], b]]) := by
  rcases hD.mem_rewriteRules he with h | h | ⟨_, h⟩
  · obtain ⟨g, ps, hl, hg⟩ := hD.stated_root h
    exact .inl ⟨g, _, by rw [hl, EquationTerm.inst_app], fun hm => hg (List.mem_append_left _ hm)⟩
  · rw [dhRewriteRules_eq] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [EquationTerm.inst_app, EquationTerm.inst_var, List.map_cons, List.map_nil] <;>
      simp

  · obtain ⟨g, ps, hl, hg⟩ := bp_lhs_root h
    refine .inl ⟨g, _, by rw [hl, EquationTerm.inst_app], ?_⟩
    simp only [Signature.bpSyms, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl <;> decide

/-! ## The symbols of Diffie-Hellman modulo the axioms -/

theorem GraphDH.mult_ac (hD : GraphDH sig) : "mult" ∈ (sigSyms sig).ac := by
  simp [sigSyms, acNames, hD.dh]

/-- Diffie-Hellman's symbols other than the product are neither AC nor commutative. -/
theorem GraphDH.free (hD : GraphDH sig) {g : FunctionSymbolName} (hg : g ∈ Signature.dhSyms)
    (hm : g ≠ "mult") : g ∉ (sigSyms sig).ac ∧ g ∉ (sigSyms sig).c := by
  have hav : ∀ s ∈ sig.ac, s.name ∉ active sig := hD.acAvoid
  have hxor : sig.xor = false := hD.base.xor
  simp only [Signature.dhSyms, List.mem_cons, List.not_mem_nil, or_false] at hg
  refine ⟨?_, ?_⟩
  case refine_2 =>
    rcases hg with rfl | rfl | rfl | rfl | rfl <;>
      simp [sigSyms, cNames, BuiltinConstant.dhOne, BuiltinConstant.dhNeutral]
  simp only [sigSyms, acNames, hxor, hD.dh, List.mem_append, List.mem_map]
  rintro ((((h | h) | h) | h) | ⟨s, hs, rfl⟩)
  · split at h <;> simp at h; rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp_all
  · simp at h
  · simp at h; exact hm h
  · split at h <;> simp at h
    subst g
    simp [BuiltinConstant.natPlus,BuiltinConstant.dhOne,BuiltinConstant.dhNeutral] at hg
  · exact hav s hs (List.mem_append_left _ (by simp [Signature.dhSyms]; exact hg))

theorem GraphDH.inv_free (hD : GraphDH sig) : "inv" ∉ (sigSyms sig).ac ∧ "inv" ∉ (sigSyms sig).c :=
  hD.free (by simp [Signature.dhSyms]) (by decide)

theorem GraphDH.exp_free (hD : GraphDH sig) : "exp" ∉ (sigSyms sig).ac ∧ "exp" ∉ (sigSyms sig).c :=
  hD.free (by simp [Signature.dhSyms]) (by decide)

theorem GraphDH.one_free (hD : GraphDH sig) : "one" ∉ (sigSyms sig).ac ∧ "one" ∉ (sigSyms sig).c :=
  hD.free (by simp [Signature.dhSyms]) (by decide)

theorem GraphDH.neutral_free (hD : GraphDH sig) :
    "DH_neutral" ∉ (sigSyms sig).ac ∧ "DH_neutral" ∉ (sigSyms sig).c :=
  hD.free (by simp [Signature.dhSyms]) (by decide)

/-! ## Factors -/

/-- The factors of the canonical representative. -/
noncomputable def flatC (S : ACSyms) (t : Msg FN PN) : List (Msg FN PN) := unfoldAC "mult" (cn S t)

theorem flatC_congr {S : ACSyms} {AC : List Equation} (hax : ACAxioms S AC) {a b : Msg FN PN}
    (h : Semantics.EqE AC a b) : flatC S a = flatC S b := by
  simp only [flatC, cn_eq_of_eqE hax h]

theorem flatC_bin {S : ACSyms} (hm : "mult" ∈ S.ac) (a b : Msg FN PN) :
    (flatC S (.app "mult" [a, b])).Perm (flatC S a ++ flatC S b) := by
  simp only [flatC, cn_app, List.map_cons, List.map_nil]
  rw [unfoldAC_cnApp_ac hm]
  exact pickPerm_perm _

theorem notBin_cn {S : ACSyms} {t : Msg FN PN} (h : NotBin "mult" t) : NotBin "mult" (cn S t) := by
  intro a b he
  cases t with
  | fresh n => simp at he
  | pub p => simp at he
  | var x => exact x.elim
  | app g args =>
    rw [cn_app] at he
    obtain ⟨as, h1, h1l⟩ := cnApp_root S g (args.map (cn S))
    rw [h1] at he
    simp only [Semantics.Term.app.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    simp only [List.length_map, List.length_cons, List.length_nil] at h1l
    match args, h1l with
    | [x, y], _ => exact h x y rfl

theorem flatC_notBin {S : ACSyms} {t : Msg FN PN} (h : NotBin "mult" t) : flatC S t = [cn S t] :=
  unfoldAC_of_notBin (notBin_cn h)

theorem mem_flatC_left {S : ACSyms} (hm : "mult" ∈ S.ac) {a b z : Msg FN PN} (hz : z ∈ flatC S a) :
    z ∈ flatC S (.app "mult" [a, b]) :=
  (flatC_bin hm a b).mem_iff.2 (List.mem_append_left _ hz)

theorem mem_flatC_right {S : ACSyms} (hm : "mult" ∈ S.ac) {a b z : Msg FN PN} (hz : z ∈ flatC S b) :
    z ∈ flatC S (.app "mult" [a, b]) :=
  (flatC_bin hm a b).mem_iff.2 (List.mem_append_right _ hz)

theorem flatC_ne_nil (S : ACSyms) (t : Msg FN PN) : flatC S t ≠ [] := unfoldAC_ne_nil _ _

/-- An inverse (one argument) is its own factor. -/
theorem flatC_inv {S : ACSyms} (hi : "inv" ∉ S.ac) (hic : "inv" ∉ S.c) (a : Msg FN PN) :
    flatC S (.app "inv" [a]) = [.app "inv" [cn S a]] := by
  rw [flatC_notBin (fun x y h => by simp at h), cn_app_free hi hic]; rfl

theorem flatC_one {S : ACSyms} (hi : "one" ∉ S.ac) (hic : "one" ∉ S.c) :
    flatC S (.app "one" [] : Msg FN PN) = [.app "one" []] := by
  rw [flatC_notBin (fun x y h => by simp at h), cn_app_free hi hic]; rfl

/-- An inverse application. -/
def isInvB : Msg FN PN → Bool
  | .app "inv" [_] => true
  | _ => false

theorem isInvB_inv (u : Msg FN PN) : isInvB (.app "inv" [u]) = true := rfl

theorem Basic.not_inv {t : Msg FN PN} (h : Basic sig t) : isInvB t = false := by
  unfold isInvB
  split
  · exact absurd rfl (h.2 _).2.1
  · rfl

/-! ## Messages with admissible factors have no redex -/

/-- Admissible factors: basic ones and inverses `inv X`, whose argument is canonical and has
    basic factors that are not among the admissible ones. -/
def Adm (sig : Signature) (A : List (Msg FN PN)) : Prop :=
  ∀ z ∈ A, Basic sig z ∨ ∃ X, z = .app "inv" [X] ∧ cn (sigSyms sig) X = X ∧
    ∀ q ∈ unfoldAC "mult" X, Basic sig q ∧ q ∉ A

theorem two_inv_absurd {F : List (Msg FN PN)} (hF : F.countP isInvB ≤ 1)
    {a b : Msg FN PN} {r : List (Msg FN PN)} (hp : F.Perm (.app "inv" [a] :: .app "inv" [b] :: r)) :
    False := by
  rw [hp.countP_eq] at hF
  simp only [List.countP_cons, isInvB_inv, ↓reduceIte] at hF
  omega

theorem countP_le_of_perm_append {F F1 F2 : List (Msg FN PN)} (hp : F.Perm (F1 ++ F2)) :
    F1.countP isInvB ≤ F.countP isInvB ∧ F2.countP isInvB ≤ F.countP isInvB := by
  rw [hp.countP_eq, List.countP_append]; omega

/-- A step of an application rewrites it at the root or rewrites an argument. -/
theorem step_cases {R : List Equation} {g : FunctionSymbolName} {args : List (Msg FN PN)} {u : Msg FN PN}
    (h : Tamarin.Step R (.app g args) u) :
    (∃ e ∈ R, ∃ θ : Nat → Msg FN PN, .app g args = e.lhs.inst θ) ∨
      ∃ x ∈ args, ¬ Irreducible R x := by
  obtain ⟨v, hv, e, he, θ, rfl⟩ := redex_of_step h
  rcases hv with hv | hv
  · exact .inl ⟨e, he, θ, hv.symm⟩
  · rcases sub_app_iff.1 (sub_of_subSynt hv) with hv | ⟨x, hx, hs⟩
    · exact .inl ⟨e, he, θ, hv.symm⟩
    · exact .inr ⟨x, hx, fun hi => by
        obtain ⟨x', hx'⟩ := hs.step (Tamarin.Step.root he θ)
        exact hi x' hx'⟩

/-- An application without a redex at the root, with arguments without one, has none. -/
theorem irr_app {R : List Equation} {g : FunctionSymbolName} {args : List (Msg FN PN)}
    (hargs : ∀ x ∈ args, Irreducible R x)
    (hroot : ∀ e ∈ R, ∀ θ : Nat → Msg FN PN, .app g args ≠ e.lhs.inst θ) :
    Irreducible R (.app g args) := by
  intro u h
  rcases step_cases h with ⟨e, he, θ, h⟩ | ⟨x, hx, hi⟩
  · exact hroot e he θ h
  · exact hi (hargs x hx)

theorem countP_basic {l : List (Msg FN PN)} (h : ∀ z ∈ l, Basic sig z) : l.countP isInvB = 0 :=
  List.countP_eq_zero.2 fun z hz => by simp [(h z hz).not_inv]

/-- A factor that is also among the factors of the argument of an admissible inverse. -/
theorem adm_inv_absurd {A : List (Msg FN PN)} (hA : Adm sig A) {s q : Msg FN PN}
    (hinv : .app "inv" [cn (sigSyms sig) s] ∈ A) (hq : q ∈ flatC (sigSyms sig) s) (hqA : q ∈ A) :
    False := by
  rcases hA _ hinv with hb | ⟨X, hX, -, hq'⟩
  · exact (hb.2 _).2.1 rfl
  · simp only [Semantics.Term.app.injEq, List.cons.injEq, and_true, true_and] at hX
    exact (hq' q (by rw [← hX]; exact hq)).2 hqA

theorem adm_one_absurd {A : List (Msg FN PN)} (hA : Adm sig A) (h1 : (.app "one" [] : Msg FN PN) ∈ A) :
    False := by
  rcases hA _ h1 with hb | ⟨X, hX, -⟩
  · exact (hb.2 _).2.2 rfl
  · simp at hX

theorem exists_mem_flatC (S : ACSyms) (t : Msg FN PN) : ∃ q, q ∈ flatC S t := by
  cases h : flatC S t with
  | nil => exact absurd h (flatC_ne_nil S t)
  | cons q _ => exact ⟨q, List.mem_cons_self ..⟩

theorem redex_absurd {R : List Equation} {t : Msg FN PN} (hI : Irreducible R t) {e : Equation}
    (he : e ∈ R) (θ : Nat → Msg FN PN) (h : t = e.lhs.inst θ) : False :=
  hI _ (h ▸ Tamarin.Step.root he θ)

theorem prodM_eq_foldAC : ∀ {l : List (Msg FN PN)}, l ≠ [] → prodM l = foldAC "mult" l
  | [], h => absurd rfl h
  | [_], _ => rfl
  | a :: b :: r, _ => by
    rw [foldAC_two, ← prodM_eq_foldAC (l := b :: r) (by simp)]; rfl

theorem Basic.notBin {t : Msg FN PN} (h : Basic sig t) : NotBin "mult" t :=
  fun a b he => (h.2 [a, b]).1 he

theorem flatC_cn (S : ACSyms) {AC : List Equation} (hax : ACAxioms S AC) (t : Msg FN PN) :
    flatC S (cn S t) = flatC S t := by
  simp only [flatC, cn_idem hax]

theorem GraphDH.mem_dh (hD : GraphDH sig) {e : Equation} (he : e ∈ dhRewriteRules) :
    e ∈ sig.rewriteRules := by
  simp [Signature.rewriteRules, hD.dh, he]

theorem GraphDH.ctorConds (hD : GraphDH sig) :
    (sig.dh && canApply sig "mult" 2 && soleArity sig "mult" 2) = true ∧
      (sig.dh && canApply sig "inv" 1 && soleArity sig "inv" 1) = true := by
  have h := hD.ctor
  unfold dhCtorOnly at h
  split at h <;> split at h <;> simp_all

theorem GraphDH.arity_mult (hD : GraphDH sig) : soleArity sig "mult" 2 = true := by
  have := hD.ctorConds.1; simp only [Bool.and_eq_true] at this; exact this.2

theorem GraphDH.arity_inv (hD : GraphDH sig) : soleArity sig "inv" 1 = true := by
  have := hD.ctorConds.2; simp only [Bool.and_eq_true] at this; exact this.2

theorem NFm.sub {u m : Msg FN PN} (hm : NFm sig m) (hs : Tamarin.Sub u m)
    (hc : cn (sigSyms sig) u = u) : NFm sig u :=
  ⟨Msg.Built.sub hs hm.1, hm.2.1.sub hs, hc⟩

/-- Ordinary heads must be declared even when the signature has a
separate sort for numerals. -/
theorem built_head {f : FunctionSymbolName} {args : List (Msg FN PN)}
    (hb : Msg.Built sig (.app f args))
    (hf : f ≠ BuiltinConstant.natOne ∧ f ≠ BuiltinConstant.natPlus := by decide) :
    sig.hasSym f args.length = true := by
  refine (built_app_cases.mp hb).1.resolve_right ?_
  rintro ⟨_,num⟩
  cases num with
  | one => exact hf.1 rfl
  | plus => exact hf.2 rfl

theorem args_length {f : FunctionSymbolName} {n : Nat}
    (ha : soleArity sig f n = true) {args : List (Msg FN PN)} (hb : Msg.Built sig (.app f args))
    (hf : f ≠ BuiltinConstant.natOne ∧ f ≠ BuiltinConstant.natPlus := by decide) :
    args.length = n :=
  eq_of_soleArity ha (built_head hb hf)

theorem isInvB_true {z : Msg FN PN} (h : isInvB z = true) : ∃ w, z = .app "inv" [w] := by
  unfold isInvB at h
  split at h
  · exact ⟨_, rfl⟩
  · cases h

theorem mkProd_nil_nil (S : ACSyms) : mkProd S ([] : List (Msg FN PN)) [] = cn S (.app "one" []) := rfl
theorem mkProd_cons_nil (S : ACSyms) (a : Msg FN PN) (P : List (Msg FN PN)) :
    mkProd S (a :: P) [] = cn S (prodM (a :: P)) := rfl
theorem mkProd_nil_cons (S : ACSyms) (b : Msg FN PN) (Q : List (Msg FN PN)) :
    mkProd S [] (b :: Q) = cn S (.app "inv" [prodM (b :: Q)]) := rfl
theorem mkProd_cons_cons (S : ACSyms) (a b : Msg FN PN) (P Q : List (Msg FN PN)) :
    mkProd S (a :: P) (b :: Q) = cn S (.app "mult" [prodM (a :: P), .app "inv" [prodM (b :: Q)]]) := rfl

theorem exists_cons_of_ne_nil {α : Type} {l : List α} (h : l ≠ []) : ∃ a r, l = a :: r := by
  cases l with
  | nil => exact absurd rfl h
  | cons a r => exact ⟨a, r, rfl⟩

/-- A message is, modulo the axioms, the product of any ordering of its factors. -/
theorem ac_rearr {S : ACSyms} {AC : List Equation} (hax : ACAxioms S AC) (hm : "mult" ∈ S.ac)
    {m : Msg FN PN} {l : List (Msg FN PN)} (hp : (unfoldAC "mult" m).Perm l) :
    Semantics.EqE AC m (foldAC "mult" l) :=
  (foldAC_unfoldAC hax hm m).symm.trans (foldAC_perm hax hm hp)

/-- A factor of a message is the message, or the message is, modulo the axioms, its product
    with at least one other factor. -/
theorem split_mem {S : ACSyms} {AC : List Equation} (hax : ACAxioms S AC) (hm : "mult" ∈ S.ac)
    {u q : Msg FN PN} (hq : q ∈ unfoldAC "mult" u) :
    u = q ∨ ∃ y r, Semantics.EqE AC u (.app "mult" [q, foldAC "mult" (y :: r)]) ∧
      (unfoldAC "mult" u).Perm (q :: y :: r) := by
  have hp := List.perm_cons_erase hq
  cases h : (unfoldAC "mult" u).erase q with
  | nil =>
    rw [h] at hp
    left
    by_cases hb : ∃ a b, u = .app "mult" [a, b]
    · obtain ⟨a, b, rfl⟩ := hb
      have hl := hp.length_eq
      rw [unfoldAC_bin, List.length_append] at hl
      have h1 := Nat.pos_of_ne_zero (fun h => unfoldAC_ne_nil "mult" a (List.length_eq_zero_iff.1 h))
      have h2 := Nat.pos_of_ne_zero (fun h => unfoldAC_ne_nil "mult" b (List.length_eq_zero_iff.1 h))
      simp only [List.length_cons, List.length_nil] at hl; omega
    · rw [unfoldAC_of_notBin (fun a b he => hb ⟨a, b, he⟩)] at hp
      exact List.singleton_perm_singleton.1 hp
  | cons y r =>
    rw [h] at hp
    exact .inr ⟨y, r, ac_rearr hax hm hp, hp⟩

/-! ## Multiset differences -/

theorem count_mdiff (a : Msg FN PN) : ∀ (l r : List (Msg FN PN)),
    (mdiff l r).count a = l.count a - r.count a
  | l, [] => by simp [mdiff]
  | l, x :: r => by
    have e : mdiff l (x :: r) = mdiff (l.erase x) r := rfl
    rw [e, count_mdiff a (l.erase x) r, List.count_erase, List.count_cons]
    split <;> omega

theorem mem_mdiff : ∀ {l r : List (Msg FN PN)} {z : Msg FN PN}, z ∈ mdiff l r → z ∈ l
  | _, [], _, h => h
  | l, x :: r, _, h => List.mem_of_mem_erase (mem_mdiff (l := l.erase x) (r := r) h)

/-- The two lists are a common part and their differences. -/
theorem common_mdiff (L R : List (Msg FN PN)) :
    ∃ C, L.Perm (C ++ mdiff L R) ∧ R.Perm (C ++ mdiff R L) := by
  refine ⟨mdiff L (mdiff L R), List.perm_iff_count.2 fun a => ?_, List.perm_iff_count.2 fun a => ?_⟩ <;>
    simp only [List.count_append, count_mdiff] <;> omega

theorem disjoint_mdiff {L R : List (Msg FN PN)} {t : Msg FN PN} (h1 : t ∈ mdiff L R) (h2 : t ∈ mdiff R L) :
    False := by
  have a := List.count_pos_iff.2 h1
  have b := List.count_pos_iff.2 h2
  rw [count_mdiff] at a b
  omega

theorem hasSym_of_canApply {f : FunctionSymbolName} {n : Nat} (h : canApply sig f n = true) :
    sig.hasSym f n = true := by
  have hp := isPublic_of_canApply h
  simp only [Signature.isPublic, Signature.hasSym, List.any_eq_true, Bool.and_eq_true] at hp ⊢
  obtain ⟨s, hs, ⟨h1, h2⟩, -⟩ := hp
  exact ⟨s, hs, h1, h2⟩

variable (hD : GraphDH sig)
include hD

/-- No redex at the root of a product whose factors are admissible, with one inverse at most. -/
theorem mult_root {A : List (Msg FN PN)} (hA : Adm sig A) {a b : Msg FN PN}
    (hF : ∀ z ∈ flatC (sigSyms sig) (.app "mult" [a, b]), z ∈ A)
    (hc : (flatC (sigSyms sig) (.app "mult" [a, b])).countP isInvB ≤ 1)
    {e : Equation} (he : e ∈ sig.rewriteRules) (θ : Nat → Msg FN PN)
    (h : (.app "mult" [a, b] : Msg FN PN) = e.lhs.inst θ) : False := by
  have hm := hD.mult_ac
  have ⟨hi, hic⟩ := hD.inv_free
  have ⟨ho, hoc⟩ := hD.one_free
  have L := fun {x y z : Msg FN PN} (hz : z ∈ flatC (sigSyms sig) x) => mem_flatC_left (b := y) hm hz
  have Rr := fun {x y z : Msg FN PN} (hz : z ∈ flatC (sigSyms sig) y) => mem_flatC_right (a := x) hm hz
  rcases hD.rootCases he θ with ⟨g, args, h', hg⟩ | ⟨_, _, _, h'⟩ | ⟨_, h'⟩ | ⟨_, h'⟩ | ⟨a1, h'⟩ |
      ⟨a1, h'⟩ | ⟨a1, b1, h'⟩ | ⟨a1, b1, h'⟩ | ⟨a1, b1, h'⟩ | ⟨a1, b1, c1, h'⟩ | ⟨a1, b1, c1, h'⟩ |
      ⟨_, h'⟩ | h' | ⟨_, _, h'⟩ <;> rw [← h] at h' <;>
    simp only [Semantics.Term.app.injEq, List.cons.injEq, and_true, true_and] at h'
  all_goals first | exact absurd h'.1 (by decide) | skip
  · exact hg (h'.1 ▸ by simp [Signature.dhSyms])
  · obtain ⟨rfl, rfl⟩ := h'
    exact adm_one_absurd hA (hF _ (Rr (by rw [flatC_one ho hoc]; simp)))
  · obtain ⟨rfl, rfl⟩ := h'
    obtain ⟨q, hq⟩ := exists_mem_flatC (sigSyms sig) a
    exact adm_inv_absurd hA (hF _ (Rr (by rw [flatC_inv hi hic]; simp))) hq (hF _ (L hq))
  · obtain ⟨rfl, rfl⟩ := h'
    exact two_inv_absurd hc (r := [])
      ((flatC_bin hm _ _).trans (by rw [flatC_inv hi hic, flatC_inv hi hic]; exact List.Perm.refl _))
  · obtain ⟨rfl, rfl⟩ := h'
    obtain ⟨q, hq⟩ := exists_mem_flatC (sigSyms sig) b
    exact adm_inv_absurd hA (hF _ (L (by rw [flatC_inv hi hic]; simp))) (Rr (x := a1) hq) (hF _ (Rr hq))
  · obtain ⟨rfl, rfl⟩ := h'
    obtain ⟨q, hq⟩ := exists_mem_flatC (sigSyms sig) a
    exact adm_inv_absurd hA (hF _ (Rr (L (by rw [flatC_inv hi hic]; simp)))) hq (hF _ (L hq))
  · obtain ⟨rfl, rfl⟩ := h'
    exact two_inv_absurd hc (r := flatC (sigSyms sig) c1)
      ((flatC_bin hm _ _).trans (by
        rw [flatC_inv hi hic]
        exact ((flatC_bin hm _ _).trans (by rw [flatC_inv hi hic]; exact List.Perm.refl _)).cons _))
  · obtain ⟨rfl, rfl⟩ := h'
    obtain ⟨q, hq⟩ := exists_mem_flatC (sigSyms sig) b1
    exact adm_inv_absurd hA (hF _ (L (by rw [flatC_inv hi hic]; simp))) (Rr (x := a1) hq) (hF _ (Rr (L hq)))

/-- **A message whose factors are admissible, with at most one inverse, has no redex.** -/
theorem irr_of_flat {A : List (Msg FN PN)} (hA : Adm sig A) :
    ∀ t : Msg FN PN, (∀ z ∈ flatC (sigSyms sig) t, z ∈ A) →
      (flatC (sigSyms sig) t).countP isInvB ≤ 1 → Irreducible sig.rewriteRules t := by
  have hax := sigAxioms sig
  have hm := hD.mult_ac
  have ⟨hi, hic⟩ := hD.inv_free
  have ⟨ho, hoc⟩ := hD.one_free
  intro t
  induction t using msg_ind generalizing A with
  | hpub s =>
    intro hF _
    rcases hA _ (hF (.pub s) (by simp [flatC, unfoldAC])) with hb | ⟨X, hX, -⟩
    · exact hb.1.2.1 _ (.refl _)
    · simp at hX
  | hfresh n =>
    intro hF _
    rcases hA _ (hF (.fresh n) (by simp [flatC, unfoldAC])) with hb | ⟨X, hX, -⟩
    · exact hb.1.2.1 _ (.refl _)
    · simp at hX
  | happ g args ih =>
    intro hF hc
    by_cases hbin : ∃ a b, g = "mult" ∧ args = [a, b]
    · obtain ⟨a, b, rfl, rfl⟩ := hbin
      have hcc := countP_le_of_perm_append (flatC_bin hm a b)
      refine irr_app (fun x hx => ?_) (fun e he θ h => mult_root hD hA hF hc he θ h)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact ih x (by simp) hA (fun z hz => hF z (mem_flatC_left hm hz)) (Nat.le_trans hcc.1 hc)
      · exact ih x (by simp) hA (fun z hz => hF z (mem_flatC_right hm hz)) (Nat.le_trans hcc.2 hc)
    · have hnb : NotBin "mult" (.app g args : Msg FN PN) := fun a b h => hbin ⟨a, b, by
        simp only [Semantics.Term.app.injEq] at h; exact h⟩
      have hz := hF _ (by rw [flatC_notBin hnb]; exact List.mem_singleton_self _)
      rcases hA _ hz with hb | ⟨X, hX, hXc, hXq⟩
      · exact hb.1.2.1 _ (.symm (eqE_cn hax _))
      · rw [cn_app] at hX
        obtain ⟨as, h1, h1l⟩ := cnApp_root (sigSyms sig) g (args.map (cn (sigSyms sig)))
        rw [h1] at hX
        simp only [Semantics.Term.app.injEq] at hX
        obtain ⟨rfl, rfl⟩ := hX
        simp only [List.length_map, List.length_cons, List.length_nil] at h1l
        obtain ⟨t1, rfl⟩ : ∃ t1, args = [t1] := by
          match args, h1l with
          | [t1], _ => exact ⟨t1, rfl⟩
        rw [cnApp_free hi hic] at h1
        simp only [List.map_cons, List.map_nil, Semantics.Term.app.injEq, List.cons.injEq, and_true,
          true_and] at h1
        have hQ : ∀ z ∈ flatC (sigSyms sig) t1, Basic sig z := fun z hz =>
          (hXq z (by simp only [flatC] at hz; rw [← h1]; exact hz)).1
        refine irr_app (fun x hx => ?_) (fun e he θ h => ?_)
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          subst hx
          exact ih x (by simp) (fun z hz => .inl (hQ z hz)) (fun z hz => hz)
            (by rw [countP_basic hQ]; omega)
        · have ⟨ho, hoc⟩ := hD.one_free
          rcases hD.rootCases he θ with ⟨g, args, h', hg⟩ | ⟨_, _, _, h'⟩ | ⟨_, h'⟩ | ⟨_, h'⟩ |
              ⟨_, h'⟩ | ⟨_, h'⟩ | ⟨_, _, h'⟩ | ⟨_, _, h'⟩ | ⟨_, _, h'⟩ | ⟨_, _, _, h'⟩ |
              ⟨_, _, _, h'⟩ | ⟨a1, h'⟩ | h' | ⟨a1, b1, h'⟩ <;> rw [← h] at h' <;>
            simp only [Semantics.Term.app.injEq, List.cons.injEq, and_true, true_and] at h'
          all_goals first | exact absurd h'.1 (by decide) | skip
          · exact hg (h'.1 ▸ by simp [Signature.dhSyms])
          · subst h'
            exact ((hQ _ (by rw [flatC_inv hi hic]; simp)).2 [cn (sigSyms sig) a1]).2.1 rfl
          · subst h'
            exact ((hQ _ (by rw [flatC_one ho hoc]; simp)).2 []).2.2 rfl
          · subst h'
            exact ((hQ _ (mem_flatC_left hm (by rw [flatC_inv hi hic]; simp))).2
              [cn (sigSyms sig) a1]).2.1 rfl

/-- A normal form modulo the axioms from admissible factors. -/
theorem irrM_of_flat {A : List (Msg FN PN)} (hA : Adm sig A) {m : Msg FN PN}
    (hF : ∀ z ∈ flatC (sigSyms sig) m, z ∈ A) (hc : (flatC (sigSyms sig) m).countP isInvB ≤ 1) :
    IrrM sig m := fun m' he => by
  have e := flatC_congr (sigAxioms sig) he
  exact irr_of_flat hD hA m' (e ▸ hF) (e ▸ hc)

/-- `one`, and what equals it modulo the axioms, has no redex. -/
theorem irrM_one : IrrM sig (.app "one" [] : Msg FN PN) := by
  intro m' he
  obtain ⟨bs, rfl, hl⟩ := eqE_app_shape (sigAxioms sig) (.symm he)
  simp only [List.length_nil, List.length_eq_zero_iff] at hl
  subst hl
  refine irr_app (fun x hx => by simp at hx) (fun e he θ h => ?_)
  rcases hD.rootCases he θ with ⟨g, args, h', hg⟩ | ⟨_, _, _, h'⟩ | ⟨_, h'⟩ | ⟨_, h'⟩ |
      ⟨_, h'⟩ | ⟨_, h'⟩ | ⟨_, _, h'⟩ | ⟨_, _, h'⟩ | ⟨_, _, h'⟩ | ⟨_, _, _, h'⟩ |
      ⟨_, _, _, h'⟩ | ⟨_, h'⟩ | h' | ⟨_, _, h'⟩ <;> rw [← h] at h' <;>
    simp only [Semantics.Term.app.injEq, List.cons.injEq, and_true, true_and] at h'
  all_goals first | exact absurd h'.1 (by decide) | skip
  exact hg (h'.1 ▸ by simp [Signature.dhSyms])

/-! ## Normal products -/

/-- The factors of the product of basic factors are the factors. -/
theorem flatC_prodM {l : List (Msg FN PN)} (hl : l ≠ []) (hb : ∀ z ∈ l, Basic sig z) :
    (flatC (sigSyms sig) (prodM l)).Perm l := by
  rw [prodM_eq_foldAC hl]
  exact unfoldAC_cn_foldAC (sigAxioms sig) hD.mult_ac l hl fun z hz => ⟨(hb z hz).1.2.2, (hb z hz).notBin⟩

/-- **1. `P * inv(Q)` is normal for factor lists.** -/
theorem normal_mkProd (P Q : List (Msg FN PN)) (h : FactorPair sig P Q) :
    IrrM sig (mkProd (sigSyms sig) P Q) := by
  have hax := sigAxioms sig
  have hm := hD.mult_ac
  have ⟨hi, hic⟩ := hD.inv_free
  have ⟨ho, hoc⟩ := hD.one_free
  have hbP : ∀ z ∈ P, Basic sig z := fun z hz => h.1 z (List.mem_append_left _ hz)
  have hbQ : ∀ z ∈ Q, Basic sig z := fun z hz => h.1 z (List.mem_append_right _ hz)
  have hnotQ : ∀ q ∈ Q, ∀ X, q ≠ .app "inv" [X] := fun q hq X he => ((hbQ q hq).2 [X]).2.1 he
  unfold mkProd
  rw [show ∀ m : Msg FN PN, IrrM sig (cn (sigSyms sig) m) ↔ IrrM sig m from fun m =>
    ⟨fun h' => h'.congr (.symm (eqE_cn hax m)), fun h' => h'.cn hax⟩]
  match P, Q, hbP, hbQ, h, hnotQ with
  | [], [], _, _, _, _ => exact irrM_one hD
  | a :: P, [], hbP, _, _, _ =>
    have hp := flatC_prodM hD (List.cons_ne_nil a P) hbP
    exact irrM_of_flat hD (A := a :: P) (fun z hz => .inl (hbP z hz)) (fun z hz => hp.mem_iff.1 hz)
      (by simp [hp.countP_eq, countP_basic hbP])
  | [], b :: Q, _, hbQ, _, hnotQ =>
    have hq := flatC_prodM hD (List.cons_ne_nil b Q) hbQ
    refine irrM_of_flat hD (A := [.app "inv" [cn (sigSyms sig) (prodM (b :: Q))]]) ?_
      (by rw [flatC_inv hi hic]; exact fun z hz => hz) (by rw [flatC_inv hi hic]; simp [isInvB_inv])
    intro z hz
    simp only [List.mem_singleton] at hz
    refine .inr ⟨_, hz, cn_idem hax _, fun q hq' => ?_⟩
    have hq'' := hq.mem_iff.1 hq'
    exact ⟨hbQ q hq'', by simp only [List.mem_singleton]; exact hnotQ q hq'' _⟩
  | a :: P, b :: Q, hbP, hbQ, h, hnotQ =>
    have hp := flatC_prodM hD (List.cons_ne_nil a P) hbP
    have hq := flatC_prodM hD (List.cons_ne_nil b Q) hbQ
    have hf : (flatC (sigSyms sig) (.app "mult" [prodM (a :: P), .app "inv" [prodM (b :: Q)]])).Perm
        ((a :: P) ++ [.app "inv" [cn (sigSyms sig) (prodM (b :: Q))]]) :=
      (flatC_bin hm (prodM (a :: P)) (.app "inv" [prodM (b :: Q)])).trans
        (by rw [flatC_inv hi hic]; exact hp.append_right _)
    refine irrM_of_flat hD (A := (a :: P) ++ [.app "inv" [cn (sigSyms sig) (prodM (b :: Q))]]) ?_
      (fun z hz => hf.mem_iff.1 hz)
      (by rw [hf.countP_eq, List.countP_append, countP_basic hbP]; simp [isInvB_inv])
    intro z hz
    rcases List.mem_append.1 hz with hz | hz
    · exact .inl (hbP z hz)
    · simp only [List.mem_singleton] at hz
      refine .inr ⟨_, hz, cn_idem hax _, fun q hq' => ?_⟩
      have hq'' := hq.mem_iff.1 hq'
      refine ⟨hbQ q hq'', fun hm' => ?_⟩
      rcases List.mem_append.1 hm' with hm' | hm'
      · exact h.2 q hm' hq''
      · simp only [List.mem_singleton] at hm'; exact hnotQ q hq'' _ hm'

/-! ## Powers -/

/-- **5. A power of canonical normal forms is normal iff its base is no power and not
    `DH_neutral` and its exponent is not `one`.** -/
theorem irrM_exp_iff (c d : Msg FN PN) (hc : NFm sig c) (hd : NFm sig d) :
    IrrM sig (.app "exp" [c, d]) ↔
      (∀ args, c ≠ .app "exp" args) ∧ c ≠ .app BuiltinConstant.dhNeutral [] ∧
        d ≠ .app BuiltinConstant.dhOne [] := by
  have hax := sigAxioms sig
  have ⟨he1, he2⟩ := hD.exp_free
  have ⟨ho, hoc⟩ := hD.one_free
  have ⟨hn, hnc⟩ := hD.neutral_free
  have hmem : ∀ k, (hk : k < 13) → dhRewriteRules[k] ∈ sig.rewriteRules :=
    fun k hk => hD.mem_dh (List.getElem_mem _)
  constructor
  · intro hI
    have hI0 := hI _ (.refl _)
    refine ⟨fun args he => ?_, fun he => ?_, fun he => ?_⟩
    · subst he
      have h2 := args_length hD.arity.1 hc.1
      match args, h2 with
      | [c1, c2], _ =>
        exact redex_absurd hI0 (hmem 0 (by decide)) (fun n => if n = 0 then c1 else if n = 1 then c2 else d)
          (by simp [dhRewriteRules_eq, EquationTerm.inst_app, EquationTerm.inst_var])
    · subst he
      exact redex_absurd hI0 (hmem 4 (by decide)) (fun _ => d)
        (by simp [dhRewriteRules_eq, EquationTerm.inst_app, EquationTerm.inst_var])
    · subst he
      exact redex_absurd hI0 (hmem 1 (by decide)) (fun _ => c)
        (by simp [dhRewriteRules_eq, EquationTerm.inst_app, EquationTerm.inst_var])
  · rintro ⟨hce, hcn, hdo⟩ m' hm'
    obtain ⟨args', rfl, hargs⟩ := eqE_app_free hax he1 he2 hm'
    rw [List.map_cons, List.map_cons, List.map_nil, hc.2.2, hd.2.2] at hargs
    obtain ⟨c', d', rfl⟩ : ∃ c' d', args' = [c', d'] := by
      match args', hargs with
      | [c', d'], _ => exact ⟨c', d', rfl⟩
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hargs
    obtain ⟨hc', hd'⟩ := hargs
    refine irr_app (fun x hx => ?_) (fun e he θ h => ?_)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact hc.2.1 _ ((cn_eq_iff hax).1 (hc'.trans hc.2.2.symm)).symm
      · exact hd.2.1 _ ((cn_eq_iff hax).1 (hd'.trans hd.2.2.symm)).symm
    · rcases hD.rootCases he θ with ⟨g, args, h', hg⟩ | ⟨a1, b1, _, h'⟩ | ⟨_, h'⟩ | ⟨_, h'⟩ |
          ⟨_, h'⟩ | ⟨_, h'⟩ | ⟨_, _, h'⟩ | ⟨_, _, h'⟩ | ⟨_, _, h'⟩ | ⟨_, _, _, h'⟩ |
          ⟨_, _, _, h'⟩ | ⟨_, h'⟩ | h' | ⟨_, _, h'⟩ <;> rw [← h] at h' <;>
        simp only [Semantics.Term.app.injEq, List.cons.injEq, and_true, true_and] at h'
      all_goals first | exact absurd h'.1 (by decide) | skip
      · exact hg (h'.1 ▸ by simp [Signature.dhSyms])
      · obtain ⟨rfl, -⟩ := h'
        rw [cn_app_free he1 he2] at hc'
        exact hce _ hc'.symm
      · obtain ⟨-, rfl⟩ := h'
        rw [cn_app_free ho hoc] at hd'
        exact hdo hd'.symm
      · obtain ⟨rfl, -⟩ := h'
        rw [cn_app_free hn hnc] at hc'
        exact hcn hc'.symm

/-! ## The shape of normal products -/

theorem redexAt (k : Nat) (hk : k < dhRewriteRules.length) (θ : Nat → Msg FN PN) {m m' : Msg FN PN}
    (hI : IrrM sig m) (he : Semantics.EqE sig.acEquations m m') (h : m' = (dhRewriteRules[k]).lhs.inst θ) :
    False :=
  redex_absurd (hI m' he) (hD.mem_dh (List.getElem_mem hk)) θ h

/-- The argument of a normal inverse is canonical and has basic factors. -/
theorem inv_shape {u : Msg FN PN} (hm : NFm sig (.app "inv" [u])) :
    (∀ q ∈ unfoldAC "mult" u, Basic sig q) ∧ cn (sigSyms sig) u = u := by
  have hax := sigAxioms sig
  have hmu := hD.mult_ac
  have ⟨hi, hic⟩ := hD.inv_free
  have hcu : cn (sigSyms sig) u = u := by
    have := hm.2.2
    rw [cn_app_free hi hic] at this
    simpa using this
  have hu : NFm sig u := NFm.sub hm (.arg (by simp) (.refl _)) hcu
  refine ⟨fun q hq => ?_, hcu⟩
  have hqn : NFm sig q := NFm.sub hu (unfoldAC_sub _ u q hq)
    (cn_unfoldAC hax hmu u q (by rw [hcu]; exact hq))
  refine ⟨hqn, fun args => ⟨fun he => ?_, fun he => ?_, fun he => ?_⟩⟩
  · subst he
    match args, args_length hD.arity_mult hqn.1 with
    | [a, b], _ => exact unfoldAC_notBin _ u _ hq a b rfl
  · subst he
    match args, args_length hD.arity_inv hqn.1 with
    | [w], _ =>
      rcases split_mem hax hmu hq with rfl | ⟨y, r, he, -⟩
      · exact redexAt hD 5 (by decide) (fun _ => w) hm.2.1 (.refl _)
          (by simp [dhRewriteRules_eq, EquationTerm.inst_app, EquationTerm.inst_var])
      · exact redexAt hD 9 (by decide) (fun n => if n = 0 then w else foldAC "mult" (y :: r)) hm.2.1
          (.cong "inv" [] [] he) (by simp [dhRewriteRules_eq, EquationTerm.inst_app, EquationTerm.inst_var])
  · subst he
    match args, args_length hD.arity.2.1 hqn.1 with
    | [], _ =>
      rcases split_mem hax hmu hq with rfl | ⟨y, r, he, -⟩
      · exact redexAt hD 6 (by decide) (fun _ => .app "one" []) hm.2.1 (.refl _)
          (by simp [dhRewriteRules_eq, EquationTerm.inst_app, EquationTerm.inst_var])
      · exact redexAt hD 2 (by decide) (fun _ => foldAC "mult" (y :: r)) hu.2.1
          (he.trans (hax.eqE_comm (.inl hmu) _ _))
          (by simp [dhRewriteRules_eq, EquationTerm.inst_app, EquationTerm.inst_var])

/-- **2. A canonical normal form with a product, an inverse or `one` at the root is some
    `P * inv(Q)`.** -/
theorem shape_of (m : Msg FN PN) (hm : NFm sig m) (hr : ProdRoot m) :
    ∃ P Q, FactorPair sig P Q ∧ m = mkProd (sigSyms sig) P Q := by
  have hax := sigAxioms sig
  have hmu := hD.mult_ac
  have ⟨hi, hic⟩ := hD.inv_free
  have ⟨ho, hoc⟩ := hD.one_free
  obtain ⟨args, h | h | h⟩ := hr <;> subst h
  · -- a product
    obtain ⟨a, b, rfl⟩ : ∃ a b, args = [a, b] := by
      match args, args_length hD.arity_mult hm.1 with
      | [a, b], _ => exact ⟨a, b, rfl⟩
    have hcm : cn (sigSyms sig) (.app "mult" [a, b]) = .app "mult" [a, b] := hm.2.2
    have hI := hm.2.1
    -- the factors
    have hL : ∀ z ∈ unfoldAC "mult" (.app "mult" [a, b] : Msg FN PN), NFm sig z ∧ NotBin "mult" z :=
      fun z hz => ⟨NFm.sub hm (unfoldAC_sub _ _ z hz)
        (cn_unfoldAC hax hmu _ z (by rw [hcm]; exact hz)), unfoldAC_notBin _ _ z hz⟩
    have hlen : 2 ≤ (unfoldAC "mult" (.app "mult" [a, b] : Msg FN PN)).length := by
      rw [unfoldAC_bin, List.length_append]
      have h1 := Nat.pos_of_ne_zero (fun h => unfoldAC_ne_nil "mult" a (List.length_eq_zero_iff.1 h))
      have h2 := Nat.pos_of_ne_zero (fun h => unfoldAC_ne_nil "mult" b (List.length_eq_zero_iff.1 h))
      omega
    -- a factor and the others: at least one other
    have hsplit : ∀ z ∈ unfoldAC "mult" (.app "mult" [a, b] : Msg FN PN),
        ∃ y r, (unfoldAC "mult" (.app "mult" [a, b] : Msg FN PN)).Perm (z :: y :: r) := by
      intro z hz
      have hp := List.perm_cons_erase hz
      cases h : (unfoldAC "mult" (.app "mult" [a, b] : Msg FN PN)).erase z with
      | nil => rw [h] at hp; have := hp.length_eq; simp only [List.length_cons, List.length_nil] at this; omega
      | cons y r => rw [h] at hp; exact ⟨y, r, hp⟩
    have hno : ∀ z ∈ unfoldAC "mult" (.app "mult" [a, b] : Msg FN PN), z ≠ .app "one" [] := by
      intro z hz he
      subst he
      obtain ⟨y, r, hp⟩ := hsplit _ hz
      exact redexAt hD 2 (by decide) (fun _ => foldAC "mult" (y :: r)) hI
        ((ac_rearr hax hmu hp).trans (hax.eqE_comm (.inl hmu) _ _))
        (by simp [dhRewriteRules_eq, EquationTerm.inst_app, EquationTerm.inst_var])
    have hbasic : ∀ z ∈ unfoldAC "mult" (.app "mult" [a, b] : Msg FN PN), isInvB z = false → Basic sig z := by
      intro z hz hzi
      refine ⟨(hL z hz).1, fun args => ⟨fun he => ?_, fun he => ?_, fun he => ?_⟩⟩
      · subst he
        match args, args_length hD.arity_mult (hL _ hz).1.1 with
        | [x, y], _ => exact (hL _ hz).2 x y rfl
      · subst he
        match args, args_length hD.arity_inv (hL _ hz).1.1 with
        | [w], _ => exact absurd (isInvB_inv w) (by rw [hzi]; decide)
      · subst he
        match args, args_length hD.arity.2.1 (hL _ hz).1.1 with
        | [], _ => exact hno _ hz rfl
    by_cases hinv : ∃ u, (.app "inv" [u] : Msg FN PN) ∈ unfoldAC "mult" (.app "mult" [a, b] : Msg FN PN)
    · obtain ⟨u, hu⟩ := hinv
      have hp := List.perm_cons_erase hu
      generalize hPdef : (unfoldAC "mult" (.app "mult" [a, b] : Msg FN PN)).erase (.app "inv" [u]) = P at hp
      have hPsub : ∀ z ∈ P, z ∈ unfoldAC "mult" (.app "mult" [a, b] : Msg FN PN) :=
        fun z hz => hp.mem_iff.2 (List.mem_cons_of_mem _ hz)
      have hPne : P ≠ [] := by
        intro h; subst h; have := hp.length_eq; simp only [List.length_cons, List.length_nil] at this; omega
      -- no second inverse
      have hPinv : ∀ z ∈ P, isInvB z = false := by
        intro z hz
        cases hzi : isInvB z with
        | false => rfl
        | true =>
          exfalso
          obtain ⟨w, rfl⟩ := isInvB_true hzi
          have hq := List.perm_cons_erase hz
          cases h : P.erase (.app "inv" [w]) with
          | nil =>
            rw [h] at hq
            exact redexAt hD 7 (by decide) (fun n => if n = 0 then u else w) hI
              (ac_rearr hax hmu (hp.trans (hq.cons _)))
              (by simp [dhRewriteRules_eq, EquationTerm.inst_app, EquationTerm.inst_var, foldAC])
          | cons y r =>
            rw [h] at hq
            exact redexAt hD 11 (by decide)
              (fun n => if n = 0 then u else if n = 1 then w else foldAC "mult" (y :: r)) hI
              (ac_rearr hax hmu (hp.trans (hq.cons _)))
              (by simp [dhRewriteRules_eq, EquationTerm.inst_app, EquationTerm.inst_var, foldAC])
      have hPb : ∀ z ∈ P, Basic sig z := fun z hz => hbasic z (hPsub z hz) (hPinv z hz)
      have ⟨hQ, hcu⟩ := inv_shape hD (hL _ hu).1
      have hQne := unfoldAC_ne_nil "mult" u
      -- no factor of `P` is a factor of `Q`
      have hdis : ∀ t ∈ P, t ∉ unfoldAC "mult" u := by
        intro t ht htQ
        have hq := List.perm_cons_erase ht
        have hL' := hp.trans (hq.cons _)
        rcases split_mem hax hmu htQ with rfl | ⟨y, r, he, -⟩
        · cases h : P.erase u with
          | nil =>
            rw [h] at hL'
            exact redexAt hD 3 (by decide) (fun _ => u) hI
              ((ac_rearr hax hmu (hL'.trans (.swap _ _ _))))
              (by simp [dhRewriteRules_eq, EquationTerm.inst_app, EquationTerm.inst_var, foldAC])
          | cons y r =>
            rw [h] at hL'
            exact redexAt hD 10 (by decide) (fun n => if n = 0 then u else foldAC "mult" (y :: r)) hI
              ((ac_rearr hax hmu (hL'.trans (.swap _ _ _))))
              (by simp [dhRewriteRules_eq, EquationTerm.inst_app, EquationTerm.inst_var, foldAC])
        · have he' : Semantics.EqE sig.acEquations (.app "inv" [u] : Msg FN PN)
              (.app "inv" [.app "mult" [foldAC "mult" (y :: r), t]]) :=
            .cong "inv" [] [] (he.trans (hax.eqE_comm (.inl hmu) _ _))
          cases h : P.erase t with
          | nil =>
            rw [h] at hL'
            exact redexAt hD 8 (by decide) (fun n => if n = 0 then foldAC "mult" (y :: r) else t) hI
              ((ac_rearr hax hmu hL').trans (eqE_bin "mult" he' (.refl _)))
              (by simp [dhRewriteRules_eq, EquationTerm.inst_app, EquationTerm.inst_var, foldAC])
          | cons y' r' =>
            rw [h] at hL'
            exact redexAt hD 12 (by decide)
              (fun n => if n = 0 then foldAC "mult" (y :: r) else if n = 1 then t
                else foldAC "mult" (y' :: r')) hI
              ((ac_rearr hax hmu hL').trans (eqE_bin "mult" he' (.refl _)))
              (by simp [dhRewriteRules_eq, EquationTerm.inst_app, EquationTerm.inst_var, foldAC])
      refine ⟨P, unfoldAC "mult" u, ⟨fun t ht => ?_, hdis⟩, ?_⟩
      · rcases List.mem_append.1 ht with ht | ht
        · exact hPb t ht
        · exact hQ t ht
      · obtain ⟨p0, P', rfl⟩ := exists_cons_of_ne_nil hPne
        obtain ⟨q0, Q', hQe⟩ := exists_cons_of_ne_nil hQne
        rw [hQe, mkProd_cons_cons, ← hcm]
        apply cn_eq_of_eqE hax
        refine (ac_rearr hax hmu (hp.trans (List.perm_append_singleton _ _).symm)).trans ?_
        refine (foldAC_append hax hmu (List.cons_ne_nil _ _) (List.cons_ne_nil _ _)).trans ?_
        rw [← prodM_eq_foldAC (List.cons_ne_nil _ _), ← prodM_eq_foldAC (List.cons_ne_nil _ _), ← hQe]
        exact eqE_bin "mult" (.refl _) (.cong "inv" [] [] (by
          rw [prodM_eq_foldAC (unfoldAC_ne_nil _ u)]; exact (foldAC_unfoldAC hax hmu u).symm))
    · -- no inverse: all factors are basic
      have hb : ∀ z ∈ unfoldAC "mult" (.app "mult" [a, b] : Msg FN PN), Basic sig z := by
        intro z hz
        refine hbasic z hz ?_
        cases hzi : isInvB z with
        | false => rfl
        | true => obtain ⟨w, rfl⟩ := isInvB_true hzi; exact absurd ⟨w, hz⟩ hinv
      refine ⟨unfoldAC "mult" (.app "mult" [a, b]), [], ⟨fun t ht => hb t (by simpa using ht),
        fun _ _ h => by simp at h⟩, ?_⟩
      obtain ⟨p0, P', hPe⟩ := exists_cons_of_ne_nil (unfoldAC_ne_nil "mult" (.app "mult" [a, b] : Msg FN PN))
      rw [hPe, mkProd_cons_nil, prodM_eq_foldAC (List.cons_ne_nil _ _), ← hPe,
        cn_foldAC_perm hax hmu (.refl _), hcm]
  · -- an inverse
    obtain ⟨u, rfl⟩ : ∃ u, args = [u] := by
      match args, args_length hD.arity_inv hm.1 with
      | [u], _ => exact ⟨u, rfl⟩
    have ⟨hQ, hcu⟩ := inv_shape hD hm
    refine ⟨[], unfoldAC "mult" u, ⟨fun t ht => hQ t (by simpa using ht), fun _ h => by simp at h⟩, ?_⟩
    obtain ⟨q0, Q', hQe⟩ := exists_cons_of_ne_nil (unfoldAC_ne_nil "mult" u)
    rw [hQe, mkProd_nil_cons, cn_app_free hi hic, prodM_eq_foldAC (List.cons_ne_nil _ _), ← hQe]
    simp only [List.map_cons, List.map_nil]
    rw [cn_foldAC_perm hax hmu (.refl _), hcu]
  · -- `one`
    obtain rfl : args = [] := by
      match args, args_length hD.arity.2.1 hm.1 with
      | [], _ => rfl
    refine ⟨[], [], ⟨fun t ht => by simp at ht, fun _ h => by simp at h⟩, ?_⟩
    rw [mkProd_nil_nil, cn_app_free ho hoc]
    rfl

/-! ## Products and inverses modulo the equations -/

/-- Equality modulo the rewrite rules and the axioms, which generate the equations
    (`Signature.eqE_iff_completed`). -/
abbrev EqD (sig : Signature) (a b : Msg FN PN) : Prop :=
  Semantics.EqE (sig.rewriteRules ++ sig.acEquations) a b

omit hD in
theorem eqD_ac {a b : Msg FN PN} (h : Semantics.EqE sig.acEquations a b) : EqD sig a b :=
  Semantics.EqE.mono (fun _ he => List.mem_append_right _ he) h

theorem eqD_rule (k : Nat) (hk : k < dhRewriteRules.length) (θ : Nat → Msg FN PN) :
    EqD sig ((dhRewriteRules[k]).lhs.inst θ) ((dhRewriteRules[k]).rhs.inst θ) :=
  .inst (List.mem_append_left _ (hD.mem_dh (List.getElem_mem hk))) θ

theorem eqD_mul_one (x : Msg FN PN) : EqD sig (.app "mult" [x, .app "one" []]) x := by
  simpa [dhRewriteRules_eq, EquationTerm.inst_app, EquationTerm.inst_var] using
    eqD_rule hD 2 (by decide) (fun _ => x)

theorem eqD_one_mul (x : Msg FN PN) : EqD sig (.app "mult" [.app "one" [], x]) x :=
  (eqD_ac ((sigAxioms sig).eqE_comm (.inl hD.mult_ac) _ _)).trans (eqD_mul_one hD x)

theorem eqD_mul_inv (x : Msg FN PN) : EqD sig (.app "mult" [x, .app "inv" [x]]) (.app "one" []) := by
  simpa [dhRewriteRules_eq, EquationTerm.inst_app, EquationTerm.inst_var] using
    eqD_rule hD 3 (by decide) (fun _ => x)

theorem eqD_inv_inv (x : Msg FN PN) : EqD sig (.app "inv" [.app "inv" [x]]) x := by
  simpa [dhRewriteRules_eq, EquationTerm.inst_app, EquationTerm.inst_var] using
    eqD_rule hD 5 (by decide) (fun _ => x)

theorem eqD_inv_one : EqD sig (.app "inv" [.app "one" []] : Msg FN PN) (.app "one" []) := by
  simpa [dhRewriteRules_eq, EquationTerm.inst_app, EquationTerm.inst_var] using
    eqD_rule hD 6 (by decide) (fun _ => (.app "one" [] : Msg FN PN))

theorem eqD_inv_mul (x y : Msg FN PN) :
    EqD sig (.app "mult" [.app "inv" [x], .app "inv" [y]]) (.app "inv" [.app "mult" [x, y]]) := by
  simpa [dhRewriteRules_eq, EquationTerm.inst_app, EquationTerm.inst_var] using
    eqD_rule hD 7 (by decide) (fun n => if n = 0 then x else y)

theorem eqD_inv_inv_mul (x y : Msg FN PN) :
    EqD sig (.app "inv" [.app "mult" [.app "inv" [x], y]]) (.app "mult" [x, .app "inv" [y]]) := by
  simpa [dhRewriteRules_eq, EquationTerm.inst_app, EquationTerm.inst_var] using
    eqD_rule hD 9 (by decide) (fun n => if n = 0 then x else y)

/-- The product of a list, `one` for none. -/
def gfold : List (Msg FN PN) → Msg FN PN
  | [] => .app "one" []
  | a :: l => foldAC "mult" (a :: l)

def invM (x : Msg FN PN) : Msg FN PN := .app "inv" [x]

theorem gfold_perm {l l' : List (Msg FN PN)} (hp : l.Perm l') : EqD sig (gfold l) (gfold l') := by
  match l, l', hp with
  | [], [], _ => exact .refl _
  | [], _ :: _, hp => exact absurd hp.length_eq (by simp)
  | _ :: _, [], hp => exact absurd hp.length_eq (by simp)
  | _ :: _, _ :: _, hp => exact eqD_ac (foldAC_perm (sigAxioms sig) hD.mult_ac hp)

theorem gfold_append (l1 l2 : List (Msg FN PN)) :
    EqD sig (gfold (l1 ++ l2)) (.app "mult" [gfold l1, gfold l2]) := by
  match l1, l2 with
  | [], l2 => exact (eqD_one_mul hD _).symm
  | a :: l1, [] => rw [List.append_nil]; exact (eqD_mul_one hD _).symm
  | a :: l1, b :: l2 =>
    exact eqD_ac (foldAC_append (sigAxioms sig) hD.mult_ac (l1 := a :: l1) (l2 := b :: l2)
      (List.cons_ne_nil _ _) (List.cons_ne_nil _ _))

theorem inv_prodM : ∀ (Q : List (Msg FN PN)), Q ≠ [] →
    EqD sig (.app "inv" [prodM Q]) (gfold (Q.map invM))
  | [], h => absurd rfl h
  | [q], _ => .refl _
  | q :: q' :: r, _ => by
    have ih := inv_prodM (q' :: r) (List.cons_ne_nil _ _)
    show EqD sig (.app "inv" [.app "mult" [q, prodM (q' :: r)]])
      (.app "mult" [invM q, foldAC "mult" ((q' :: r).map invM)])
    exact (eqD_inv_mul hD q _).symm.trans (eqE_bin "mult" (.refl _) ih)

theorem mkProd_gfold (P Q : List (Msg FN PN)) :
    EqD sig (mkProd (sigSyms sig) P Q) (gfold (P ++ Q.map invM)) := by
  have hax := sigAxioms sig
  match P, Q with
  | [], [] => exact eqD_ac (eqE_cn hax _).symm
  | a :: P, [] =>
    rw [mkProd_cons_nil, List.map_nil, List.append_nil]
    refine (eqD_ac (eqE_cn hax _).symm).trans ?_
    rw [prodM_eq_foldAC (List.cons_ne_nil _ _)]; exact .refl _
  | [], b :: Q =>
    rw [mkProd_nil_cons, List.nil_append]
    exact (eqD_ac (eqE_cn hax _).symm).trans (inv_prodM hD _ (List.cons_ne_nil _ _))
  | a :: P, b :: Q =>
    rw [mkProd_cons_cons]
    refine (eqD_ac (eqE_cn hax _).symm).trans ?_
    refine .trans ?_ (gfold_append hD _ _).symm
    rw [prodM_eq_foldAC (List.cons_ne_nil a P)]
    exact eqE_bin "mult" (.refl _) (inv_prodM hD _ (List.cons_ne_nil _ _))

theorem gfold_cancel (C X Y : List (Msg FN PN)) :
    EqD sig (gfold ((C ++ X) ++ (C ++ Y).map invM)) (gfold (X ++ Y.map invM)) := by
  induction C with
  | nil => exact .refl _
  | cons c C ih =>
    have hp : ((c :: C ++ X) ++ (c :: C ++ Y).map invM).Perm
        ([c, invM c] ++ ((C ++ X) ++ (C ++ Y).map invM)) := by
      simp only [List.cons_append, List.map_cons, List.singleton_append]
      exact .cons c (List.perm_middle)
    refine (gfold_perm hD hp).trans ((gfold_append hD _ _).trans ?_)
    exact .trans (eqE_bin "mult" (eqD_mul_inv hD c) ih) (eqD_one_mul hD _)

theorem built_prodM (hm2 : sig.hasSym "mult" 2 = true) :
    ∀ (l : List (Msg FN PN)), l ≠ [] → (∀ z ∈ l, Msg.Built sig z) → Msg.Built sig (prodM l)
  | [], h, _ => absurd rfl h
  | [a], _, hb => hb a (by simp)
  | a :: b :: r, _, hb =>
    Msg.Built.app "mult" [a,prodM (b :: r)] hm2 (fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact hb x (by simp)
      · exact built_prodM hm2 (b :: r) (List.cons_ne_nil _ _) fun z hz => hb z (List.mem_cons_of_mem _ hz))

/-- The product in Tamarin's shape of canonical normal factors is a canonical normal form. -/
theorem nfm_mkProd (hE : EqFacts FN PN sig)
    (P Q : List (Msg FN PN)) (h : FactorPair sig P Q) : NFm sig (mkProd (sigSyms sig) P Q) := by
  have hm2 : sig.hasSym "mult" 2 = true := by
    have := hD.ctorConds.1; simp only [Bool.and_eq_true] at this; exact hasSym_of_canApply this.1.2
  have hi1 : sig.hasSym "inv" 1 = true := by
    have := hD.ctorConds.2; simp only [Bool.and_eq_true] at this; exact hasSym_of_canApply this.1.2
  have hbP : ∀ z ∈ P, Msg.Built sig z := fun z hz => (h.1 z (List.mem_append_left _ hz)).1.1
  have hbQ : ∀ z ∈ Q, Msg.Built sig z := fun z hz => (h.1 z (List.mem_append_right _ hz)).1.1
  refine ⟨?_, normal_mkProd hD P Q h, cn_idem (sigAxioms sig) _⟩
  apply hE.cnBuilt
  match P, Q, hbP, hbQ with
  | [], [], _, _ => exact .app _ _ hD.one (by simp)
  | a :: P, [], hbP, _ => exact built_prodM hD hm2 _ (List.cons_ne_nil _ _) hbP
  | [], b :: Q, _, hbQ =>
    exact .app _ _ hi1 (by
      simp only [List.mem_singleton]; rintro x rfl
      exact built_prodM hD hm2 _ (List.cons_ne_nil _ _) hbQ)
  | a :: P, b :: Q, hbP, hbQ =>
    refine .app _ _ hm2 ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro x (rfl | rfl)
    · exact built_prodM hD hm2 _ (List.cons_ne_nil _ _) hbP
    · exact .app _ _ hi1 (by
        simp only [List.mem_singleton]; rintro x rfl
        exact built_prodM hD hm2 _ (List.cons_ne_nil _ _) hbQ)

/-- **3. A product's normal form cancels factors against inverses.** -/
theorem nfc_mult (hE : EqFacts FN PN sig)
    (P1 Q1 P2 Q2 : List (Msg FN PN)) (h1 : FactorPair sig P1 Q1) (h2 : FactorPair sig P2 Q2) :
    nfc hE (.app "mult" [mkProd (sigSyms sig) P1 Q1, mkProd (sigSyms sig) P2 Q2]) =
      mkProd (sigSyms sig) (mdiff (P1 ++ P2) (Q1 ++ Q2)) (mdiff (Q1 ++ Q2) (P1 ++ P2)) := by
  have hb : ∀ t ∈ (P1 ++ P2) ++ (Q1 ++ Q2), Basic sig t := by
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
    · exact hb t (List.mem_append_left _ (mem_mdiff ht))
    · exact hb t (List.mem_append_right _ (mem_mdiff ht))
  rw [nfc_congr hE (Signature.eqE_iff_completed.2 ?_), nfc_of_nfm hE (nfm_mkProd hD hE _ _ hfp)]
  obtain ⟨C, hL, hR⟩ := common_mdiff (P1 ++ P2) (Q1 ++ Q2)
  refine (eqE_bin "mult" (mkProd_gfold hD P1 Q1) (mkProd_gfold hD P2 Q2)).trans ?_
  refine (gfold_append hD _ _).symm.trans ?_
  refine .trans (gfold_perm hD ?_) ((gfold_cancel hD C _ _).trans (mkProd_gfold hD _ _).symm)
  refine List.Perm.trans ?_ (hL.append (hR.map invM))
  simp only [List.map_append, List.append_assoc]
  refine List.Perm.append_left P1 ?_
  rw [← List.append_assoc, ← List.append_assoc]
  exact List.perm_append_comm.append_right _

/-- **4. An inverse's normal form swaps the lists.** -/
theorem nfc_inv (hE : EqFacts FN PN sig)
    (P Q : List (Msg FN PN)) (h : FactorPair sig P Q) :
    nfc hE (.app "inv" [mkProd (sigSyms sig) P Q]) = mkProd (sigSyms sig) Q P := by
  have hax := sigAxioms sig
  have hfp : FactorPair sig Q P := ⟨fun t ht => h.1 t (List.mem_append.2 (List.mem_append.1 ht).symm),
    fun t ht ht' => h.2 t ht' ht⟩
  rw [nfc_congr hE (Signature.eqE_iff_completed.2 ?_), nfc_of_nfm hE (nfm_mkProd hD hE _ _ hfp)]
  have hinvc : ∀ m : Msg FN PN, EqD sig (.app "inv" [cn (sigSyms sig) m]) (.app "inv" [m]) :=
    fun m => eqD_ac (.cong "inv" [] [] (eqE_cn hax m).symm)
  match P, Q with
  | [], [] => exact (hinvc _).trans ((eqD_inv_one hD).trans (eqD_ac (eqE_cn hax _)))
  | a :: P, [] => exact .refl _
  | [], b :: Q => exact (hinvc _).trans ((eqD_inv_inv hD _).trans (eqD_ac (eqE_cn hax _)))
  | a :: P, b :: Q =>
    refine (hinvc _).trans (.trans ?_ (eqD_ac (eqE_cn hax _)))
    exact (eqD_ac (.cong "inv" [] [] (hax.eqE_comm (.inl hD.mult_ac) _ _))).trans (eqD_inv_inv_mul hD _ _)

/-- **The normal forms of Diffie-Hellman's products, inverses and powers**. -/
theorem normalProdFacts (hE : EqFacts FN PN sig) :
    NormalProdFacts sig hE where
  normal := normal_mkProd hD
  shape := shape_of hD
  mult := nfc_mult hD hE
  inv := nfc_inv hD hE
  exp := irrM_exp_iff hD

end Tamarin.Cert.DH
