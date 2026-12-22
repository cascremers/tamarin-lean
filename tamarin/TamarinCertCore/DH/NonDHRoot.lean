/-
  The facts of `StdExt` (`Cert/NormalForm/Ext.lean`) about normal forms at an application of a
  symbol other than Diffie-Hellman's, for a signature of the fragment `GraphDH` with `D :=
  Signature.dhSyms`.

  Every left-hand side of Diffie-Hellman's rewrite rules has one of its symbols at the root, and
  an application `f(args)` of another symbol to normal forms is, modulo the axioms, an
  application of `f` whose subterms with another root lie in the arguments modulo the axioms
  (`sub_of_eqE`). So it has no redex of those rules (`dh_redex_absurd`), and a redex of a stated
  equation sits at its root. The proofs are those of the standard fragment (`irrM_app_ac`,
  `root_redex`, `GraphSig.stdExt`) with this case added; they cannot be reused through
  `GraphDH.base` directly, since normality there is modulo fewer axioms (no `mult`) and fewer
  rules.
-/
import TamarinCertCore.DH.NormalProd
import TamarinCertCore.NormalForm.Ext

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace Tamarin.Cert.DH

open Tamarin.Semantics Tamarin.Cert Tamarin.Cert.NormalForm

variable {FN PN : Type} [PubConst PN] [DecidableEq FN] [DecidableEq PN] {sig : Signature}

/-- Diffie-Hellman's rewrite rules have one of its symbols at the root. -/
theorem dh_lhs_root {e : Equation} (he : e ∈ dhRewriteRules) :
    ∃ g ps, e.lhs = .app g ps ∧ g ∈ Signature.dhSyms := by
  rw [dhRewriteRules_eq] at he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨_, _, rfl, by simp [Signature.dhSyms]⟩

/-- The stated equations are rewrite rules. -/
theorem GraphDH.stated_mem (hD : GraphDH sig) {e : Equation} (he : e ∈ sig.rules) :
    e ∈ sig.rewriteRules := by
  have hs : e ∈ ({ sig with dh := false, bp := false } : Signature).rewriteRules := by
    rw [hD.base.rewriteRules_eq]
    exact (show e ∈ sig.stated by rwa [Signature.stated_of_derived_nil hD.derived])
  simp only [Signature.rewriteRules, Signature.stated, List.mem_append, List.mem_filter] at hs ⊢
  rcases hs with (((h | h) | h) | h) | h
  · exact .inl (.inl (.inl (.inl h)))
  · exact .inl (.inl (.inl (.inr h)))
  · simp at h
  · simp at h
  · exact .inr h

/-- A stated equation's left-hand side has a symbol without axioms at the root. -/
theorem GraphDH.stated_free (hD : GraphDH sig) {e : Equation} (he : e ∈ sig.rules) :
    ∃ g ps, e.lhs = .app g ps ∧ g ∉ (sigSyms sig).ac ∧ g ∉ (sigSyms sig).c ∧
      g ∉ active sig := by
  have hr : e ∈ ({ sig with dh := false, bp := false } : Signature).rewriteRules := by
    rw [hD.base.rewriteRules_eq]
    exact (show e ∈ sig.stated by rwa [Signature.stated_of_derived_nil hD.derived])
  obtain ⟨g, ps, hl, hg1, -⟩ := hD.base.roots e hr
  obtain ⟨g', ps', hl', hgd⟩ := hD.stated_root he
  rw [hl] at hl'
  simp only [Semantics.Term.app.injEq] at hl'
  obtain ⟨rfl, rfl⟩ := hl'
  have hem : g ∉ (sigSyms sig).c := by
    cases hp : sig.bp
    · simp [sigSyms,cNames,hp]
    · simp [sigSyms,cNames,hp,hD.dh]
      exact fun h => hgd (by rw [h]; simp [active,hp])
  refine ⟨g, ps, hl, fun h => hg1 ?_, hem, hgd⟩
  have hm : g ≠ "mult" := fun h' => hgd (List.mem_append_left _ (h' ▸ by decide))
  simp only [sigSyms, acNames, List.mem_append, hD.dh] at h ⊢
  simp_all

/-- **No redex of Diffie-Hellman's rules** in a message equal modulo the axioms to an
    application of normal forms of a symbol other than Diffie-Hellman's. -/
theorem dh_redex_absurd {f : FunctionSymbolName} {args : List (Msg FN PN)}
    (hargs : ∀ a ∈ args, IrrM sig a) (hf : f ∉ active sig) {m' : Msg FN PN}
    (he : Semantics.EqE sig.acEquations (.app f args) m') {e : Equation} (hr : e ∈ sig.rewriteRules)
    (hd : e ∈ dhRewriteRules ∨ sig.bp = true ∧ e ∈ bpRewriteRules)
    (θ : Nat → Msg FN PN) (hvs : Tamarin.Sub (e.lhs.inst θ) m') : False := by
  obtain ⟨g, ps, hl, hg⟩ : ∃ g ps, e.lhs = .app g ps ∧ g ∈ active sig := by
    rcases hd with hd | ⟨hp, hb⟩
    · obtain ⟨g, ps, hl, hg⟩ := dh_lhs_root hd
      exact ⟨g, ps, hl, List.mem_append_left _ hg⟩
    · obtain ⟨g, ps, hl, hg⟩ := bp_lhs_root hb
      exact ⟨g, ps, hl, by simp only [active, hp, ite_true]; exact List.mem_append_right _ hg⟩
  rw [hl, EquationTerm.inst_app] at hvs
  obtain ⟨vs0, w, hs0, he0, hsw⟩ := (sub_of_eqE (sigAxioms sig) he g).1 _ hvs
  rcases sub_app_iff.1 hs0 with heq | ⟨a, ha, hsa⟩
  · simp only [Semantics.Term.app.injEq] at heq
    exact hf (heq.1 ▸ hg)
  · have hirr : Irreducible sig.rewriteRules _ := (((hargs a ha).sub hsa) w he0).sub hsw
    have hroot := Tamarin.Step.root (FN := FN) (PN := PN) hr θ
    rw [hl, EquationTerm.inst_app] at hroot
    exact hirr _ hroot

/-- A step of a message equal modulo the axioms to an application of normal forms of a symbol
    other than Diffie-Hellman's is a step of a stated equation. -/
theorem GraphDH.stated_of_step (hD : GraphDH sig) {f : FunctionSymbolName} {args : List (Msg FN PN)}
    (hargs : ∀ a ∈ args, IrrM sig a) (hf : f ∉ active sig) {m' u : Msg FN PN}
    (he : Semantics.EqE sig.acEquations (.app f args) m') (hstep : Tamarin.Step sig.rewriteRules m' u) :
    ∃ e ∈ sig.rules, ∃ (g : FunctionSymbolName) (ps : List EquationTerm) (θ : Nat → Msg FN PN),
      e.lhs = .app g ps ∧ g ∉ (sigSyms sig).ac ∧ g ∉ (sigSyms sig).c ∧
      Tamarin.Sub (.app g (ps.map (fun p => p.inst θ))) m' := by
  obtain ⟨v, hv, e, her, θ, hve⟩ := redex_of_step hstep
  have hvs : Tamarin.Sub v m' := by
    rcases hv with rfl | hv
    · exact .refl _
    · exact sub_of_subSynt hv
  rw [hve] at hvs
  rcases hD.mem_rewriteRules her with hs | hd
  · obtain ⟨g, ps, hl, hg1, hg2, -⟩ := hD.stated_free hs
    rw [hl, EquationTerm.inst_app] at hvs
    exact ⟨e, hs, g, ps, θ, hl, hg1, hg2, hvs⟩
  · exact (dh_redex_absurd hargs hf he her hd θ hvs).elim

/-- The stated equations' redexes in such a message are at its root. -/
theorem GraphDH.stated_root_redex (hD : GraphDH sig) {f : FunctionSymbolName} {args : List (Msg FN PN)}
    (hargs : ∀ a ∈ args, IrrM sig a) {m' : Msg FN PN}
    (he : Semantics.EqE sig.acEquations (.app f args) m') {e : Equation} (hs : e ∈ sig.rules)
    {g : FunctionSymbolName} {ps : List EquationTerm} {θ : Nat → Msg FN PN} (hl : e.lhs = .app g ps)
    (hg1 : g ∉ (sigSyms sig).ac) (hg2 : g ∉ (sigSyms sig).c)
    (hvs : Tamarin.Sub (.app g (ps.map (fun p => p.inst θ))) m') :
    g = f ∧ Semantics.EqE sig.acEquations (.app f args) (.app g (ps.map (fun p => p.inst θ))) := by
  obtain ⟨vs0, hs0, he0⟩ := (free_sub_of_eqE (sigAxioms sig) he g hg1 hg2).1 _ hvs
  rcases sub_app_iff.1 hs0 with heq | ⟨a, ha, hsa⟩
  · simp only [Semantics.Term.app.injEq] at heq
    obtain ⟨rfl, rfl⟩ := heq
    exact ⟨rfl, he0⟩
  · exfalso
    have hirr : IrrM sig (Semantics.Term.app g vs0 : Msg FN PN) := (hargs a ha).sub hsa
    refine hirr _ he0 (e.rhs.inst θ) ?_
    have := Tamarin.Step.root (FN := FN) (PN := PN)
      (show e ∈ sig.rewriteRules from hD.stated_mem hs) θ
    rwa [hl, EquationTerm.inst_app] at this

/-- **`StdExt.elemIrr`**: an application of an element symbol to normal forms is one. -/
theorem GraphDH.elemIrr (hD : GraphDH sig) : ∀ f ∈ elemSyms sig, ∀ args : List (Msg FN PN),
    (∀ a ∈ args, IrrM sig a) → IrrM sig (.app f args) := by
  intro f hf args hargs m' he u hstep
  have hfd : f ∉ active sig := by
    have hav := hD.acAvoid
    simp only [elemSyms, List.mem_append, List.mem_map, List.mem_filter] at hf
    rcases hf with h | ⟨s, ⟨hs, -⟩, rfl⟩
    · split at h <;> simp at h; subst h; cases hp : sig.bp <;> simp [active, hp, Signature.dhSyms]
    · exact hav s hs
  obtain ⟨e, hs, g, ps, θ, hl, hg1, hg2, hvs⟩ := hD.stated_of_step hargs hfd he hstep
  obtain ⟨rfl, -⟩ := hD.stated_root_redex hargs he hs hl hg1 hg2 hvs
  exact hg1 (elemSyms_ac hf)

/-- **`StdExt.rootRedex`** with `D := Signature.dhSyms`: an application of normal forms of a
    symbol other than Diffie-Hellman's that is not one has a stated equation's redex at its
    root. -/
theorem GraphDH.rootRedex (hD : GraphDH sig) : ∀ (f : FunctionSymbolName) (args : List (Msg FN PN)),
    f ∉ active sig → (∀ a ∈ args, IrrM sig a) → ¬ IrrM sig (.app f args) →
    ∃ e ∈ sig.rules, ∃ (ps : List EquationTerm) (s : Nat → Msg FN PN), e.lhs = .app f ps ∧
      f ∉ (sigSyms sig).ac ∧ f ∉ (sigSyms sig).c ∧
      (ps.map (fun p => p.inst s)).map (cn (sigSyms sig)) = args.map (cn (sigSyms sig)) := by
  classical
  intro f args hfd hargs h
  simp only [IrrM, IrreducibleMod, Classical.not_forall] at h
  obtain ⟨m', he, hred⟩ := h
  simp only [Irreducible, Classical.not_forall, Classical.not_not] at hred
  obtain ⟨u, hstep⟩ := hred
  obtain ⟨e, hs, g, ps, θ, hl, hg1, hg2, hvs⟩ := hD.stated_of_step hargs hfd he hstep
  obtain ⟨rfl, he0⟩ := hD.stated_root_redex hargs he hs hl hg1 hg2 hvs
  obtain ⟨args', hm, hcn⟩ := eqE_app_free (sigAxioms sig) hg1 hg2 he0
  simp only [Semantics.Term.app.injEq, true_and] at hm
  exact ⟨e, hs, ps, θ, hl, hg1, hg2, by rw [hm]; exact hcn⟩

/-! ## Ground right-hand sides -/

omit [PubConst PN] [DecidableEq FN] [DecidableEq PN] in
theorem avoidsSyms_of_two {N N1 N2 : List FunctionSymbolName} (hN : ∀ g ∈ N, g ∈ N1 ∨ g ∈ N2) :
    ∀ p : EquationTerm, avoidsSyms N1 p = true → avoidsSyms N2 p = true → avoidsSyms N p = true := by
  intro p
  induction p using EquationTerm.ind with
  | hvar n => intro _ _; rfl
  | happ f ps ih =>
    intro h1 h2
    simp only [avoidsSyms, Bool.and_eq_true, Bool.not_eq_true'] at h1 h2 ⊢
    refine ⟨?_, (avoidsSymsList_iff N ps).2 fun p hp =>
      ih p hp ((avoidsSymsList_iff N1 ps).1 h1.2 p hp) ((avoidsSymsList_iff N2 ps).1 h2.2 p hp)⟩
    cases hc : N.contains f with
    | false => rfl
    | true =>
      rcases hN f (List.contains_iff_mem.1 hc) with h | h
      · rw [List.contains_iff_mem.2 h] at h1; cases h1.1
      · rw [List.contains_iff_mem.2 h] at h2; cases h2.1

omit [PubConst PN] [DecidableEq FN] [DecidableEq PN] in
/-- The subterms of a ground instance of a pattern avoiding symbols avoid them at the root. -/
theorem sub_ground_root {N : List FunctionSymbolName} (s : Nat → Msg FN PN) :
    ∀ p : EquationTerm, avoidsSyms N p = true → p.vars = [] →
      ∀ g vs, Tamarin.Sub (.app g vs) (p.inst s) → g ∉ N := by
  intro p
  induction p using EquationTerm.ind with
  | hvar n => intro _ h; simp [Term.vars_var] at h
  | happ f ps ih =>
    intro h hv g vs hsub
    simp only [avoidsSyms, Bool.and_eq_true, Bool.not_eq_true'] at h
    have hps := (avoidsSymsList_iff _ ps).1 h.2
    simp only [Term.vars_app, List.flatMap_eq_nil_iff] at hv
    rw [EquationTerm.inst_app] at hsub
    rcases sub_app_iff.1 hsub with heq | ⟨a, ha, hsa⟩
    · simp only [Semantics.Term.app.injEq] at heq
      obtain ⟨rfl, -⟩ := heq
      intro hm; rw [List.contains_iff_mem.2 hm] at h; cases h.1
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 ha
      exact ih q hq (hps q hq) (hv q hq) g vs hsa

/-- **`StdExt.groundIrr`**: a ground right-hand side of a stated equation is a normal form
    modulo the axioms when the arguments of the left-hand side's instance are. -/
theorem GraphDH.groundIrr (hD : GraphDH sig) : ∀ e ∈ sig.rules, ∀ (f : FunctionSymbolName)
    (ps : List EquationTerm), e.lhs = .app f ps → e.rhs.vars = [] → ∀ s : Nat → Msg FN PN,
    (∀ q ∈ ps, IrrM sig (q.inst s)) → IrrM sig (e.rhs.inst s) := by
  intro e he' f ps hlhs hv s hq
  have hB := hD.base
  have havB := hB.avoid e he'
  have havD : avoidsSyms (active sig) e.rhs = true := (hD.avoid e he').2
  have hav : avoidsSyms ((sigSyms sig).ac ++ (sigSyms sig).c) e.rhs = true := by
    refine avoidsSyms_of_two (fun g hg => ?_) e.rhs havB.2 havD
    simp only [sigSyms, acNames, cNames, hD.dh, List.mem_append] at hg ⊢
    rcases hg with (((((h | h) | h) | h) | h) | h)
    · exact .inl (.inl (.inl (.inl (.inl (.inl h)))))
    · exact .inl (.inl (.inl (.inl (.inl (.inr h)))))
    · exact .inr (List.mem_append_left _ (by simp at h; rw [h]; decide))
    · exact .inl (.inl (.inl (.inr h)))
    · exact .inl (.inl (.inr h))
    · split at h
      · rename_i hp; simp at hp; simp at h; subst h; exact .inr (by simp [active,hp])
      · cases h
  have hsc := hD.sc e he'
  intro m' hm'
  rw [eqE_avoid_ground (sigAxioms sig) _ e.rhs hav hv m' hm']
  rcases (Equation.subtermConvergent_spec hsc).2 with ⟨n, hn, _⟩ | ⟨_, hno⟩ | ⟨g', ps', hlr', q, hq', hocc⟩
  · rw [hn] at hv; simp [Term.vars_var] at hv
  · have h1 : Irreducible sig.rules (e.rhs.inst s) :=
      irreducible_of_noRedex (fun r hr => (Equation.subtermConvergent_spec (hD.sc r hr)).1) _
        (ground_noRedex hv hno _)
    intro u hstep
    obtain ⟨v, hv', r, her, θ, hve⟩ := redex_of_step hstep
    have hvs : Tamarin.Sub v (e.rhs.inst s) := by
      rcases hv' with rfl | hv'
      · exact .refl _
      · exact sub_of_subSynt hv'
    rw [hve] at hvs
    rcases hD.mem_rewriteRules her with hs | hd
    · obtain ⟨t', ht'⟩ := hvs.step (Tamarin.Step.root (FN := FN) (PN := PN) hs θ)
      exact h1 t' ht'
    · rcases hd with hd | ⟨hp, hb⟩
      · obtain ⟨g, qs, hl, hg⟩ := dh_lhs_root hd
        rw [hl, EquationTerm.inst_app] at hvs
        exact sub_ground_root s e.rhs havD hv g _ hvs (List.mem_append_left _ hg)
      · obtain ⟨g, qs, hl, hg⟩ := bp_lhs_root hb
        rw [hl, EquationTerm.inst_app] at hvs
        exact sub_ground_root s e.rhs havD hv g _ hvs (List.mem_append_right _ (by rw [ite_eq_left hp]; exact hg))
  · rw [hlhs] at hlr'
    simp only [Semantics.Term.app.injEq] at hlr'
    obtain ⟨-, rfl⟩ := hlr'
    have hsub := EquationTerm.sub_inst_of_occursIn s e.rhs q hocc
    exact ((hq q hq').sub hsub).irreducible

end Tamarin.Cert.DH
