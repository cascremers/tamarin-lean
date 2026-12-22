/-
  Factoring what the alternatives of a pending disjunction share (Tamarin's simplification of
  its equation store: `simp_abstract_fun`, `simp_abstract_name`, `simp_abstract_sorted_var`,
  `simp_identify`).

  * `disjFactorStep`: every alternative binds the variable `x` to an instance of one term `t`
    over new variables `W` (the pair `(x, t[μ])`, `μ` the alternative's terms for `W`), or
    binds two variables to equal terms modulo the axioms. The step gives `W` to the
    system, each alternative the
    pairs `(w, μ w)` instead of `(x, t[μ])`, and unifies `x` with `t` (and the two variables)
    in the system.
  * `disjFactorStep_complete`: the alternative that holds gives the values of `W`; they are
    normal because each `w` occurs in a `t`, whose instance is equal to the value of `x`.
-/
import TamarinCertCore.Disj
import TamarinCertCore.NormalSteps
import TamarinCertCore.AC.Facts

namespace Tamarin.Cert

open Tamarin.Semantics

set_option linter.unusedSimpArgs false

/-- The alternative `A` equates a variable of the system (no local of its own) of sort `s`
    with the term `t`. -/
def Alt.sysVarOf (A : Alt) (s : MSort) (t : TheoryTerm) : Bool :=
  A.any fun p => match p.1 with
    | .var v => decide (v.sort = s) && decide (v ∉ A.locals) && decide (p.2 = t)
    | _ => false

/-- The alternative `A` after factoring: it has the pair `(x, t[μ])` for each binding
    `x ↦ t` of `σ` and binds each pair of variables in `ids` to terms equal modulo
    the axioms; the values
    `μ w` of the new variables have the sort of `w` (`sortOk`, or, for the sorts fresh and
    pub, `A` equates `μ w` with a system variable of that sort: a fresh or public name is
    equal only to itself modulo the equations, so the value of `μ w` is one). The pairs `(w, μ w)` replace the pairs `(x, t[μ])`. -/
def factorAlt (sig : Signature) (σ : Subst) (ids : List (Var × Var)) (W : List Var) (A : Alt)
    (μ : Subst) : Option Alt :=
  let removed := σ.map fun b => (Term.var b.1, b.2.substF μ.app)
  if (∀ p ∈ removed, p ∈ A) ∧
      (∀ p ∈ ids, ∃ q ∈ A, q.1 = Term.var p.1 ∧
        ∃ r ∈ A, r.1 = Term.var p.2 ∧ Term.eqv (sigSyms sig) q.2 r.2 = true) ∧
      (∀ w ∈ W, sortOk sig w.sort (μ.app w) = true ∨
        ((w.sort = .fresh ∨ w.sort = .pub) ∧ A.sysVarOf w.sort (μ.app w) = true)) then
    some (A.filter (fun p => !removed.contains p) ++
      W.map (fun w => (Term.var w, μ.app w)))
  else none

/-- The checker needs the resulting systems, while the builder also uses the
    unifiers to translate subsequent events. Both run the same factoring. -/
def disjFactorWith {α : Type} (emit : System → Subst → α) (U : Unifier) (T : Theory) (id : Nat) (σ : Subst) (ids : List (Var × Var))
    (W : List Var) (μs : List Subst) (Γ : System) : Option (List α) :=
  match Γ.disjs.find? (fun D => D.id == id) with
  | none => none
  | some D =>
    if W.Nodup ∧ (∀ w ∈ W, w ∉ Γ.varsM) ∧ (∀ b ∈ σ, ∀ v ∈ b.2.vars, v ∈ W) ∧
        (∀ w ∈ W, ∃ b ∈ σ, Term.isSub (.var w) b.2 = true) ∧ μs.length = D.alts.length then
      ((D.alts.zip μs).mapM (fun p => factorAlt T.sig σ ids W p.1 p.2)).bind (fun alts =>
        unifyInWith emit U ((Γ.eraseDisj D).addDisjs [⟨id, alts⟩])
          ⟨"=", false, σ.map (fun b => Term.var b.1) ++ ids.map (fun p => Term.var p.1)⟩
          ⟨"=", false, σ.map (fun b => b.2) ++ ids.map (fun p => Term.var p.2)⟩)
    else none

/-- Factor the disjunction with number `id`: `σ` binds variables to terms over the new
    variables `W`, each of which occurs in one of them; `μs` gives the terms for `W` in each
    alternative; `ids` are pairs of variables with equal images modulo the axioms in every alternative. -/
def disjFactorStep := disjFactorWith System.applySubst

variable {FN PN : Type}

theorem tsub_of_termSub {a b : Msg FN PN} (h : a.Sub b) : Tamarin.Sub a b := by
  induction h with
  | refl => exact .refl _
  | arg f hb _ ih => exact .arg hb ih

/-- A step in a subterm is a step of the term. -/
theorem tsub_step {R : List Equation} {a b : Msg FN PN} (h : Tamarin.Sub a b) {a' : Msg FN PN}
    (hs : Step R a a') : ∃ b', Step R b b' := by
  induction h with
  | refl => exact ⟨_, hs⟩
  | arg hb _ ih =>
    obtain ⟨b', hb'⟩ := ih
    obtain ⟨pre, post, rfl⟩ := List.append_of_mem hb
    exact ⟨_, .arg _ pre post hb'⟩

/-- A subterm of a normal form modulo the axioms is one. -/
theorem irreducibleMod_sub {AC R : List Equation} {u m : Msg FN PN} (h : IrreducibleMod AC R m)
    (hs : u.Sub m) : IrreducibleMod AC R u := by
  intro u' he v hv
  obtain ⟨m', hm', hs'⟩ := sub_congr (tsub_of_termSub hs) he
  obtain ⟨w, hw⟩ := tsub_step hs' hv
  exact h m' hm' w hw

variable [PubConst PN]

theorem disjFactorStep_complete {ND : NDSpec} {T : Theory} {U : Unifier} {id : Nat} {σ : Subst}
    {ids : List (Var × Var)} {W : List Var} {μs : List Subst} {Γ : System} {Γs : List System}
    (hfr : EqFacts FN PN T.sig) (hU : U.Sound FN PN T.sig)
    (h : disjFactorStep U T id σ ids W μs Γ = some Γs) : Complete FN PN ND T Γ Γs := by
  intro dg θ hM
  unfold disjFactorStep disjFactorWith at h
  split at h
  · cases h
  · rename_i D hfind
    have hD : D ∈ Γ.disjs := List.mem_of_find?_eq_some hfind
    split at h
    · rename_i hc
      obtain ⟨hnd, hfresh, hvars, hocc, hlen⟩ := hc
      simp only [Option.bind_eq_some_iff] at h
      obtain ⟨alts, halts, hun⟩ := h
      obtain ⟨A, hA, ρ, hρ, hnf, heq⟩ := hM.holds.disjs D hD
      obtain ⟨k, hk⟩ := index_of_mem hA
      have hkl : k < μs.length := by
        rw [hlen]; exact (List.getElem?_eq_some_iff.1 hk).1
      have hzip : (A, μs[k]) ∈ D.alts.zip μs := by
        refine List.mem_iff_getElem?.2 ⟨k, ?_⟩
        rw [List.getElem?_zip_eq_some]
        exact ⟨hk, List.getElem?_eq_getElem hkl⟩
      obtain ⟨A', hA', hfa⟩ := mapM_some_mem halts _ hzip
      generalize μs[k] = μ at hfa
      simp only [factorAlt] at hfa
      split at hfa
      · rename_i hc2
        obtain ⟨hremoved, hidA, hW⟩ := hc2
        have hσA : ∀ b ∈ σ, (Term.var b.1, b.2.substF μ.app) ∈ A :=
          fun b hb => hremoved _ (List.mem_map.mpr ⟨b, hb, rfl⟩)
        simp only [Option.some.injEq] at hfa
        -- the values of the bound variables
        have heqσ : ∀ b ∈ σ, Semantics.EqE T.sig.acEquations (θ.msg b.1)
            (b.2.inst (fun v => (μ.app v).inst ρ)) := by
          intro b hb
          have := heq _ (hσA b hb)
          simpa only [Term.inst_var, Term.inst_comp] using this
        -- the values of the new variables are normal: subterms of those
        have hnfW : ∀ y ∈ W, IrreducibleMod T.sig.acEquations T.sig.rewriteRules
            ((fun v => if v ∈ W then (μ.app v).inst ρ else ρ v) y) := by
          intro y hy
          obtain ⟨b, hb, hsub⟩ := hocc y hy
          have h1 := (hM.nf b.1).congr (heqσ b hb)
          have h2 := Term.isSub_inst (ρ := fun v => (μ.app v).inst ρ) b.2 hsub
          simp only [Term.inst_var] at h2
          simp only [ite_eq_left hy]
          exact irreducibleMod_sub h1 h2
        have hρ' : Semantics.GSubst.RespectsSorts
            (fun v => if v ∈ W then (μ.app v).inst ρ else ρ v : Semantics.GSubst FN PN) T.sig := by
          intro v
          show InDomain T.sig v.sort (if v ∈ W then (μ.app v).inst ρ else ρ v)
          split
          · rename_i hv
            rcases hW v hv with hs | ⟨hfp, hsv⟩
            · exact sortOk_sound hfr (fun x => indomain_of_gsubst hρ x) _ _ hs
            · -- the alternative equates `μ v` with a system variable `u` of the sort
              simp only [Alt.sysVarOf, List.any_eq_true] at hsv
              obtain ⟨p, hp, hpm⟩ := hsv
              obtain ⟨p1, p2⟩ := p
              cases p1 with
              | var u =>
                simp only [Bool.and_eq_true, decide_eq_true_eq] at hpm
                obtain ⟨⟨hus, -⟩, rfl⟩ := hpm
                have he := heq _ hp
                simp only [Term.inst_var] at he
                have hu := hM.sorts u
                rw [hus] at hu
                rcases hfp with hf | hf
                · rw [hf] at hu ⊢
                  obtain ⟨n, hn⟩ := hu
                  rw [hn] at he
                  exact ⟨n, eqE_fresh (sigAxioms T.sig) he⟩
                · rw [hf] at hu ⊢
                  obtain ⟨c, hc⟩ := hu
                  rw [hc] at he
                  exact ⟨c, eqE_pub (sigAxioms T.sig) he⟩
              | _ => simp at hpm
          · exact hρ v
        have hfst : (W.map (fun w => (w, w))).map Prod.fst = W := by
          simp [List.map_map, Function.comp_def]
        have hsnd : (W.map (fun w => (w, w))).map Prod.snd = W := by
          simp [List.map_map, Function.comp_def]
        have hren : RenOkV Γ W (W.map (fun w => (w, w))) := by
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
          · intro x hx; rw [hfst]; exact hx
          · intro p hp; obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hp; exact hw
          · rw [hfst]; exact hnd
          · rw [hsnd]; exact hnd
          · intro p hp; obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hp; rfl
          · intro p hp; obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hp; exact hfresh w hw
        obtain ⟨θ', hM', hold, hrv, hι⟩ := Model.addLocals hM hρ' hren hnfW
        have hW' : ∀ w ∈ W, θ'.msg w = (μ.app w).inst ρ := by
          intro w hw
          have := hrv w hw
          rw [renM_of_mem (ps := W.map (fun w => (w, w))) (x := w) (y := w)
            (by rw [hfst]; exact hnd) (List.mem_map.2 ⟨w, hw, rfl⟩)] at this
          simpa only [Term.inst_var, ite_eq_left hw] using this
        have hM1 : Model ND T ((Γ.eraseDisj D).addDisjs [⟨id, alts⟩]) dg θ' :=
          Model.addDisjs { hM' with holds := System.holds_eraseDisj hM'.holds } (fun d hd => by
            simp only [List.mem_singleton] at hd
            subst hd
            refine ⟨A', hA', ρ, hρ, ?_, ?_⟩
            · intro p hp y hy
              rw [← hfa] at hp
              rcases List.mem_append.1 hp with hp | hp
              · exact hnf p (List.mem_filter.1 hp).1 y hy
              · obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hp
                -- Normality of the image gives normality of every variable in it.
                have hn := hnfW w hw
                simp only [ite_eq_left hw] at hn
                exact Term.irreducibleMod_inst_var (μ.app w) hy hn
            · intro p hp
              rw [← hfa] at hp
              rcases List.mem_append.1 hp with hp | hp
              · have hpA := (List.mem_filter.1 hp).1
                rw [Term.inst_congr_vars p.1 (fun x hx =>
                  hold x (System.mem_varsM_disj hD hA hpA hx))]
                exact heq p hpA
              · obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hp
                simp only [Term.inst_var]
                rw [hW' w hw]
                exact .refl _)
        have hfe : (⟨"=", false, σ.map (fun b => Term.var b.1) ++ ids.map (fun p => Term.var p.1)⟩ :
              Semantics.Fact TheoryTerm).instC (sigSyms T.sig) θ'.msg =
            (⟨"=", false, σ.map (fun b => b.2) ++ ids.map (fun p => Term.var p.2)⟩ :
              Semantics.Fact TheoryTerm).instC (sigSyms T.sig) θ'.msg := by
          simp only [Semantics.Fact.instC, List.map_append, List.map_map]
          congr 1
          congr 1
          · refine List.map_congr_left (fun b hb => ?_)
            simp only [Function.comp_apply, Term.inst_var]
            refine cn_eq_of_eqE (sigAxioms T.sig) ?_
            rw [hold b.1 (System.mem_varsM_disj hD hA (hσA b hb) (by simp [Semantics.Term.vars_var])),
              Term.inst_congr_vars b.2 (fun v hv => hW' v (hvars b hb v hv))]
            exact heqσ b hb
          · refine List.map_congr_left (fun p hp => ?_)
            obtain ⟨q, hq, hq1, r, hr, hr1, he⟩ := hidA p hp
            simp only [Function.comp_apply, Term.inst_var]
            refine cn_eq_of_eqE (sigAxioms T.sig) ?_
            have e1 := heq q hq
            have e2 := heq r hr
            rw [hr1] at e2
            rw [hq1] at e1
            simp only [Term.inst_var] at e1 e2
            rw [hold p.1 (System.mem_varsM_disj hD hA hq (by rw [hq1]; simp [Semantics.Term.vars_var])),
              hold p.2 (System.mem_varsM_disj hD hA hr (by rw [hr1]; simp [Semantics.Term.vars_var]))]
            exact e1.trans ((Term.eqv_sound (sigAxioms T.sig) ρ he).trans e2.symm)
        obtain ⟨Γ', hres, θ'', hM'', -, hι'⟩ := unifyIn_sound hM1 hU hfe hun
        exact ⟨Γ', hres, θ'', hM'', hι'.trans hι⟩
      · cases hfa
    · cases h

end Tamarin.Cert
