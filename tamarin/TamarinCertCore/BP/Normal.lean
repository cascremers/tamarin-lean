/-
  Normal forms for scaling and bilinear pairing in the certificate deduction.
  Scalars are normal DH products. A point is unscaled or has one non-unit
  scalar. The pairing of unscaled points is an unordered pair under em.
-/
import TamarinCertCore.DH.Happ
import TamarinCertCore.DH.NonDHRoot

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace Tamarin.Cert.BP
open Tamarin.Semantics Tamarin.Cert Tamarin.Cert.DH Tamarin.Cert.NormalForm

variable {sig : Signature} {F Pn : Type} [PubConst Pn] [DecidableEq F] [DecidableEq Pn]
abbrev oneM : Msg F Pn := .app "one" []
abbrev scale (s p : Msg F Pn) : Msg F Pn := .app "pmult" [s, p]
abbrev em (p q : Msg F Pn) : Msg F Pn := .app "em" [p, q]
abbrev powM (p s : Msg F Pn) : Msg F Pn := .app "exp" [p, s]
abbrev mulM (a b : Msg F Pn) : Msg F Pn := .app "mult" [a, b]

/-- The active point fragment over DH. -/
structure Sig (sig : Signature) : Prop extends GraphDH sig where
  bp : sig.bp = true

variable (h : Sig sig)
include h

theorem Sig.fields : soleArity sig "pmult" 2 = true ∧ soleArity sig "em" 2 = true ∧
    canApply sig "pmult" 2 = true ∧ canApply sig "em" 2 = true ∧ canApply sig "exp" 2 = true := by
  simpa only [bpOk, h.bp, Bool.not_true, Bool.false_or, Bool.and_eq_true, and_assoc] using h.bpOk

theorem Sig.mul : canApply sig "mult" 2 = true :=
  ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp h.ctorConds.1).1).2

theorem Sig.scale_free : "pmult" ∉ (sigSyms sig).ac ∧ "pmult" ∉ (sigSyms sig).c :=
  h.scalar_free _ (by rw [h.bp]; decide)

theorem Sig.pair_c : "em" ∈ (sigSyms sig).c := by simp [sigSyms, cNames, h.dh, h.bp]

theorem Sig.pair_not_ac : "em" ∉ (sigSyms sig).ac := by
  simp [sigSyms, acNames]
  intro s hs he
  exact h.acAvoid s hs (by rw [he]; simp [active,h.bp])

theorem Sig.rule (k : Nat) (hk : k < bpRewriteRules.length) :
    bpRewriteRules[k] ∈ sig.rewriteRules := by
  simp [Signature.rewriteRules, h.dh, h.bp]

theorem eq_scale_one (p : Msg F Pn) : Semantics.EqE sig.equations (scale oneM p) p :=
  Signature.eqE_iff_completed.2 (.inst (List.mem_append_left _ (h.rule 0 (by decide))) (fun _ => p))

theorem eq_scale_scale (s t p : Msg F Pn) :
    Semantics.EqE sig.equations (scale s (scale t p)) (scale (mulM s t) p) :=
  Signature.eqE_iff_completed.2 (.inst (List.mem_append_left _ (h.rule 1 (by decide)))
    (fun n => if n = 0 then s else if n = 1 then t else p))

theorem eq_em_scale (s p q : Msg F Pn) :
    Semantics.EqE sig.equations (em (scale s p) q) (powM (em p q) s) :=
  Signature.eqE_iff_completed.2 (.inst (List.mem_append_left _ (h.rule 2 (by decide)))
    (fun n => if n = 0 then s else if n = 3 then p else q))

theorem eq_em_comm (p q : Msg F Pn) : Semantics.EqE sig.equations (em p q) (em q p) :=
  Signature.eqE_iff_completed.2 (eqD_ac ((sigAxioms sig).eqE_comm (.inr h.pair_c) _ _))

theorem eq_mul_comm (s t : Msg F Pn) : Semantics.EqE sig.equations (mulM s t) (mulM t s) :=
  Signature.eqE_iff_completed.2 (eqD_ac ((sigAxioms sig).eqE_comm (.inl h.mult_ac) _ _))

/-- If both points are scaled, the exponent is the product of their scalars. -/
theorem eq_em_both (s t p q : Msg F Pn) :
    Semantics.EqE sig.equations (em (scale s p) (scale t q)) (powM (em p q) (mulM s t)) :=
  (eq_em_comm h _ _).trans ((eq_em_scale h _ _ _).trans
    ((eqE_bin "exp" ((eq_em_comm h _ _).trans (eq_em_scale h _ _ _)) (.refl _)).trans
      (eqS_pow h.toGraphDH _ _ _)))

/-- Unscaled point. We only need to exclude well-formed binary applications. -/
def Plain (p : Msg F Pn) : Prop := ∀ a b, p ≠ scale a b

theorem point_redex {f : FunctionSymbolName} (hf : f ∈ Signature.bpSyms)
    {e : Equation} (he : e ∈ sig.rewriteRules) (θ : Nat → Msg F Pn) {args : List (Msg F Pn)}
    (heq : .app f args = e.lhs.inst θ) : e ∈ bpRewriteRules := by
  rcases h.mem_rewriteRules he with h' | h' | ⟨_, h'⟩
  · obtain ⟨g, ps, hl, hg⟩ := h.stated_root h'
    rw [hl, EquationTerm.inst_app] at heq
    injection heq with heq _
    subst heq
    exact absurd (List.mem_append_right _ (by rw [ite_eq_left h.bp]; exact hf)) hg
  · obtain ⟨g, ps, hl, hg⟩ := dh_lhs_root h'
    rw [hl, EquationTerm.inst_app] at heq
    injection heq with heq _
    subst heq
    simp only [Signature.bpSyms, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl <;> exact absurd hg (by decide)
  · exact h'

theorem scale_args {s p : Msg F Pn} (hn : NFm sig (scale s p)) :
    NFm sig s ∧ NFm sig p ∧ s ≠ oneM ∧ Plain p := by
  have hc := hn.2.2
  rw [scale, cn_app_free h.scale_free.1 h.scale_free.2] at hc
  simp only [List.map_cons, List.map_nil, Term.app.injEq, List.cons.injEq, and_true, true_and] at hc
  refine ⟨NFm.sub hn (.arg (by simp) (.refl _)) hc.1,
    NFm.sub hn (.arg (by simp) (.refl _)) hc.2, ?_, ?_⟩
  · rintro rfl
    exact redex_absurd hn.2.1.irreducible (h.rule 0 (by decide)) (fun _ => p) rfl
  · rintro a b rfl
    exact redex_absurd hn.2.1.irreducible (h.rule 1 (by decide))
      (fun n => if n = 0 then s else if n = 1 then a else b) rfl

omit h in
theorem irr_arg {a b : Msg F Pn} (ha : NFm sig a) (hb : cn (sigSyms sig) b = a) :
    Irreducible sig.rewriteRules b :=
  ha.2.1 _ ((cn_eq_iff (sigAxioms sig)).1 (hb.trans ha.2.2.symm)).symm

theorem normal_scale {s p : Msg F Pn} (hs : NFm sig s) (hp : NFm sig p)
    (hs1 : s ≠ oneM) (hpl : Plain p) : NFm sig (scale s p) := by
  obtain ⟨hac, hc⟩ := h.scale_free
  refine ⟨.app _ _ (hasSym_of_canApply h.fields.2.2.1) (forall_mem_pair ⟨hs.1, hp.1⟩), ?_,
    by simp [scale, cn_app_free hac hc, hs.2.2, hp.2.2]⟩
  intro m hm0
  obtain ⟨args, rfl, hm⟩ := eqE_app_free (sigAxioms sig) hac hc hm0
  rw [List.map_cons, List.map_cons, List.map_nil, hs.2.2, hp.2.2] at hm
  match args, hm with
  | [s', p'], hm =>
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hm
    refine irr_app (forall_mem_pair ⟨irr_arg hs hm.1, irr_arg hp hm.2⟩) (fun e he θ eq => ?_)
    have hb := point_redex h (by decide) he θ eq
    rw [bpRewriteRules_eq] at hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl <;>
      simp [EquationTerm.inst_app, EquationTerm.inst_var] at eq
    · rw [eq.1, cn_app_free h.one_free.1 h.one_free.2] at hm
      exact hs1 hm.1.symm
    · rw [eq.2, cn_app_free hac hc] at hm
      exact hpl _ _ hm.2.symm

theorem normal_em {p q : Msg F Pn} (hp : NFm sig p) (hq : NFm sig q)
    (hp0 : Plain p) (hq0 : Plain q) : IrrM sig (em p q) := by
  intro m hm0
  obtain ⟨args, rfl, hl⟩ := eqE_app_shape (sigAxioms sig) hm0.symm
  match args, hl with
  | [a, b], _ =>
    have he := cn_eq_of_eqE (sigAxioms sig) hm0
    simp only [em, cn_app, List.map_cons, List.map_nil, hp.2.2, hq.2.2,
      cnApp, h.pair_not_ac, h.pair_c, ↓reduceIte, Term.app.injEq, true_and] at he
    have hp' := pickPerm_perm [p, q]
    rw [he] at hp'
    have perm := (pickPerm_perm _).symm.trans hp'
    rcases perm_pair perm p q rfl with hpq | hpq <;> simp only [List.cons.injEq, and_true] at hpq
    all_goals
      refine irr_app (forall_mem_pair ⟨irr_arg ?_ hpq.1, irr_arg ?_ hpq.2⟩) (fun e he θ eq => ?_)
      all_goals first | assumption | skip
      have hb := point_redex h (by decide) he θ eq
      rw [bpRewriteRules_eq] at hb
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl | rfl <;> simp [EquationTerm.inst_app, EquationTerm.inst_var] at eq
      rw [eq.1, cn_app_free h.scale_free.1 h.scale_free.2] at hpq
      first | exact hp0 _ _ hpq.1.symm | exact hq0 _ _ hpq.1.symm

variable (hE : EqFacts F Pn sig)

theorem nfm_mul {a b : Msg F Pn} (ha : NFm sig a) (hb : NFm sig b) :
    NFm sig (nfc hE (mulM a b)) :=
  nfc_nfm_built hE (.app _ _ (hasSym_of_canApply h.mul) (forall_mem_pair ⟨ha.1, hb.1⟩))

theorem nfc_scale {a p : Msg F Pn} (ha : NFm sig a) (hp : NFm sig p) (hpl : Plain p) :
    nfc hE (scale a p) = if a = oneM then p else scale a p := by
  split
  · rename_i he; subst he
    rw [nfc_congr hE (eq_scale_one h _), nfc_of_nfm hE hp]
  · rename_i he; exact nfc_of_nfm hE (normal_scale h ha hp he hpl)

theorem nfc_power {a p : Msg F Pn} (ha : NFm sig a) (hp : NFm sig p)
    (hp0 : ∀ args, p ≠ .app "exp" args) (hpn : p ≠ .app BuiltinConstant.dhNeutral []) :
    nfc hE (powM p a) = if a = oneM then p else powM p a := by
  split
  · rename_i he; subst he
    rw [nfc_congr hE (eqS_one h.toGraphDH _), nfc_of_nfm hE hp]
  · rename_i he
    refine nfc_of_nfm hE ⟨.app _ _ (hasSym_of_canApply h.fields.2.2.2.2)
      (forall_mem_pair ⟨hp.1, ha.1⟩), (irrM_exp_iff h.toGraphDH p a hp ha).2 ⟨hp0,hpn,he⟩, ?_⟩
    simp [powM, cn_app_free h.exp_free.1 h.exp_free.2, hp.2.2, ha.2.2]

theorem nfc_em_power {p q a : Msg F Pn} (hp : NFm sig p) (hq : NFm sig q)
    (hp0 : Plain p) (hq0 : Plain q) (ha : NFm sig a) :
    nfc hE (powM (em p q) a) =
      if a = oneM then cn (sigSyms sig) (em p q) else powM (cn (sigSyms sig) (em p q)) a := by
  have hpq : NFm sig (cn (sigSyms sig) (em p q)) :=
    ⟨hE.cnBuilt _ (.app _ _ (hasSym_of_canApply h.fields.2.2.2.1)
      (forall_mem_pair ⟨hp.1, hq.1⟩)), (normal_em h hp hq hp0 hq0).cn (sigAxioms sig),
      cn_idem (sigAxioms sig) _⟩
  rw [nfc_congr hE (eqE_bin "exp" (eqE_cn_sig sig (em p q)) (.refl a))]
  apply nfc_power h hE ha hpq
  · intro args
    simp [em, cn_app, cnApp, h.pair_c, h.pair_not_ac]
  · simp [em, cn_app, cnApp, h.pair_c, h.pair_not_ac, BuiltinConstant.dhNeutral]

end Tamarin.Cert.BP
