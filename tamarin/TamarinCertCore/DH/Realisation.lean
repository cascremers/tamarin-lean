/-
  The realisation of the attacker's knowledge for a signature of the fragment `GraphDH`, with the
  deduction `NDSpec.dh`, and the normal-form theorem modulo Diffie-Hellman.

  * `GraphDH.rewriteRoots`, `GraphDH.stdBase`, `GraphDH.stdExt`: what the standard part of the realisation
    (`bk_realizeX`, `Cert/NormalForm/Realize.lean`) asks, with `X = [mult, inv]`,
    `D = active T.sig` and the invariant `InvDH`.
  * `GraphDH.realisation`: the invariant is the shape of the `KU` nodes, the union condition and
    `InvDH`; the other nodes keep it if the variants are factor-restricted
    (`GraphDH.keptByOther`); `bk_realizeX` with `BP.happ_active` realises what the attacker knows.
  * `normalFormHypMod_dh`: `NormalFormHypMod … NDSpec.dh` (the table covers every normal
    power of a power: `coverFact`, `Cert/DH/Cover.lean`).
-/
import TamarinCertCore.BP.Happ
import TamarinCertCore.DH.NonDHRoot
import TamarinCertCore.DH.Cover
import TamarinCertCore.NormalForm.Simulation
import TamarinCertCore.NormalForm.Instance

set_option autoImplicit false

namespace Tamarin.Cert.DH

set_option linter.unusedSectionVars false

open Tamarin.Semantics Tamarin.Cert Tamarin.Cert.NormalForm

variable {FN PN : Type} [PubConst PN] [DecidableEq FN] [DecidableEq PN]

/-- **The signature is one of the algebra side** (`SigAlg`): the rewrite rules are the stated
    ones (`GraphSig.rewriteRoots` of the signature without Diffie-Hellman) and Diffie-Hellman's, whose
    roots `exp`, `mult`, `inv` are reducible. -/
theorem GraphDH.rewriteRoots {sig : Signature} (hD : GraphDH sig) : RewriteRoots sig := by
  have hb := hD.base.rewriteRoots
  refine ⟨fun r hr => ?_⟩
  rcases hD.mem_rewriteRules hr with hr | hr | ⟨hp, hr⟩
  · have hr' : r ∈ ({ sig with dh := false, bp := false } : Signature).rewriteRules := by
      rw [hD.base.rewriteRules_eq]
      exact (show r ∈ sig.stated by rwa [Signature.stated_of_derived_nil hD.derived])
    obtain ⟨g, ps, hl, hg, h1, h2⟩ := hb.roots r hr'
    refine ⟨g, ps, hl, ?_, h1, h2⟩
    simp only [isReducible, Bool.or_eq_true] at hg ⊢
    rcases hg with (hg | hg) | hg
    · exact .inl (.inl hg)
    · refine .inl (.inr ?_)
      simp only [Bool.or_eq_true, Bool.and_eq_true] at hg ⊢
      rcases hg with hg | ⟨hd, -⟩
      · exact .inl hg
      · simp at hd
    · exact .inr hg
  · rw [dhRewriteRules_eq] at hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨_, _, rfl, by simp [isReducible, hD.dh], by decide, by decide⟩

  · rw [bpRewriteRules_eq] at hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;>
      exact ⟨_, _, rfl, by simp [isReducible, hD.dh, hp], by decide, by decide⟩

theorem SigDH.alg {sig : Signature} (h : SigDH sig) : SigAlg sig :=
  ⟨h.rewriteRoots, h.nat⟩

section Std

variable {T : Theory} (hD : GraphDH T.sig) (hE : EqFacts FN PN T.sig)

include hD

/-- **The standard part's base** (`StdBase`): `NDSpec.dh` extends the standard deduction rules with the
    constructor-only symbols `mult`, `inv`, and its nodes keep `InvDH` (`invDH_std`). -/
theorem GraphDH.stdBase : StdBase NDSpec.dh ["mult", "inv"] T (InvDH hE) where
  ext := ⟨fun r hr => by rw [NDSpec.dh_rules]; exact List.mem_append_left _ hr,
    by rw [NDSpec.dh_ctorOnly, hD.ctor]⟩
  alg := hD.rewriteRoots
  numeric _ f hf := by
    rw [NDSpec.dh_ctorOnly, hD.ctor, ctorOnly] at hf
    have : f = "pair" ∨ f = "union" ∨ f = "mult" ∨ f = "inv" := by
      split at hf <;> split at hf <;> simp at hf <;> grind
    rcases this with rfl | rfl | rfl | rfl <;> decide
  keep := by
    intro dg pool g src hi ok hatt hnd _
    have hinvC : "inv" ∈ NDSpec.dh.ctorOnly T.sig := by rw [NDSpec.dh_ctorOnly, hD.ctor]; simp
    have hmultC : "mult" ∈ NDSpec.dh.ctorOnly T.sig := by rw [NDSpec.dh_ctorOnly, hD.ctor]; simp
    refine invDH_std hD.scalar_free hD.inv_free hmultC hinvC
      (fun e he => toTerm_tavoid _ _ (hD.avoid e he).1) (fun f hf => ?_) hi.toAInv hi.inv ok hatt hnd
    simp only [elemSyms, List.mem_append, List.mem_map, List.mem_filter] at hf
    rcases hf with hf | ⟨s, ⟨hs, -⟩, rfl⟩
    · split at hf
      · simp at hf; rw [hf]; cases T.sig.bp <;> decide
      · simp at hf
    · intro he
      exact hD.acAvoid s hs (by cases hb : T.sig.bp <;> simp [active,hiddenScalars,hb,Signature.dhSyms] at he ⊢ <;> grind)

/-- **The standard part** (`StdExt`) for `NDSpec.dh`, `X = [mult, inv]`, `D = active T.sig`. -/
theorem GraphDH.stdExt : StdExt NDSpec.dh ["mult", "inv"] (active T.sig) T (InvDH hE) where
  toStdBase := GraphDH.stdBase hD hE
  noNatElem := hD.base.noNatElem
  elemIrr := hD.elemIrr
  avoid := by
    intro r hr
    have hN : ∀ g ∈ acNames T.sig ++ cNames T.sig,
        g ∈ acNames ({ T.sig with dh := false, bp := false } : Signature) ++
          cNames ({ T.sig with dh := false, bp := false } : Signature) ∨ g ∈ active T.sig := by
      intro g hg
      simp only [acNames, cNames, hD.dh, List.mem_append,
        Bool.false_eq_true, ↓reduceIte, List.not_mem_nil, or_false] at hg ⊢
      rcases hg with ((((hg | hg) | hg) | hg) | hg) | hg
      · exact .inl (.inl (.inl (.inl (.inl hg))))
      · exact .inl (.inl (.inl (.inl (.inr hg))))
      · simp only [List.mem_singleton] at hg; subst hg; exact .inr (List.mem_append_left _ (by decide))
      · exact .inl (.inl (.inl (.inr hg)))
      · exact .inl (.inl (.inr hg))
      · split at hg
        · rename_i hp; simp at hp; simp at hg; subst hg; exact .inr (by simp [active,hp])
        · cases hg
    have h1 := hD.base.avoid r hr
    have h2 := hD.avoid r hr
    exact ⟨avoidsSyms_of_two hN _ h1.1 h2.1, avoidsSyms_of_two hN _ h1.2 h2.2⟩
  destrAvoid := hD.base.destrAvoid
  sc := fun e he => .inl (hD.sc e he)
  stated e he s := by
    have hd : T.sig.derived = [] := hD.derived
    have hs : T.sig.stated = T.sig.rules := by simp [Signature.stated, hd]
    exact Semantics.EqE.inst (by simp [Signature.equations, hs, he]) s
  groundIrr := hD.groundIrr
  rootRedex f args hD₁ hargs h := by
    obtain ⟨e, he, ps, s, hl, hf, hc, ha⟩ := hD.rootRedex f args hD₁ hargs h
    refine ⟨e, he, ps, s, hl, hf, hc, ha, ?_⟩
    intro ho
    simp [orderedResults, Signature.acEquations, hD.dh, acEqs] at ho
  constrX := by
    intro θ0 h0 dg pool hi f hf args hcan hargs hirr
    have hb := GraphDH.stdBase hD hE
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · match args, eq_of_soleArity hD.arity_mult (hasSym_of_canApply hcan), hcan with
      | [a, b], _, hcan =>
        exact constrX_ac hb h0 hE (by simp) hD.mult_ac hcan hi (hargs a (by simp))
          (hargs b (by simp)) hirr
    · exact constrX_free hb h0 hE hi hD.inv_free.1 hD.inv_free.2 hcan hargs hirr
  kdX := by
    intro θ0 h0 g args hXc ih hnoFP dg pool hi hkd
    exact kdX_dh (GraphDH.stdBase hD hE) h0 hD rfl g args hXc ih hnoFP dg pool hi hkd

end Std

/-- **The realisation of the attacker's knowledge for Diffie-Hellman**, for a theory with
    factor-restricted variants `V`. -/
def GraphDH.realisation {T : Theory} {V : List Semantics.Rule} (hD : GraphDH T.sig)
    (hE : EqFacts FN PN T.sig) (hfac : factorRestricted V T.sig.bp = true)
    (hpair : pairingOk T.sig = true) (hgr : groundRhsOk T.sig = true)
    (helem : ∀ f ∈ elemSyms T.sig, T.sig.hasSym f 2 = true) :
    Realisation NDSpec.dh (T.withRules V) hE where
  inv dg := ShapeKUX NDSpec.dh T.sig dg ∧ ("union" ∈ ctorOnly T.sig → dg.UnionElem T.sig) ∧
    InvDH hE dg
  inv_empty := ⟨by intro i m h; simp [DGraph.kuConc] at h, fun _ g hg => by simp at hg,
    InvDH.empty hE⟩
  inv_other := fun dg pool g src hi hI ok hatt hnku hkd hsrc =>
    ⟨hI.1.add hnku, fun hu => (hI.2.1 hu).add (fun h => absurd (h ▸ trivial : AttRef _) hatt),
      GraphDH.keptByOther hD hE hfac dg pool g src hi hI.2.2 ok hatt hnku hkd hsrc⟩
  inv_cond := fun _ _ _ hI => ⟨hI.2.1, hI.2.2.noEdge, hI.2.2.noForbidden, hI.2.2.bp⟩
  realise := by
    intro θ0 h0 O F m hK dg pool hi hI hro hrf
    have hx := GraphDH.stdExt (T := T.withRules V) hD hE
    obtain ⟨dg', pool', ⟨hi', hext⟩, hrf', hku⟩ :=
      bk_realizeX hx h0 hE hpair hgr helem (BP.happ_active hx h0 hpair hD)
        (knows_bk_of_rules (sig := (T.withRules V).sig) (by exact hD.base.messageDeductionRules_eq) hK)
        dg pool ⟨hi, hI.1, hI.2.1, hI.2.2⟩ hro hrf
    exact ⟨dg', pool', hi'.toAInv, ⟨hi'.shape, hi'.union, hi'.inv⟩, hext, hrf', hku⟩

/-- **The normal-form theorem modulo Diffie-Hellman** (Schmidt's Lemma A.12 with A.14, A.17,
    A.18): a counterexample in the semantics gives a dependency graph, normal modulo the axioms
    for the deduction `NDSpec.dh`, over a complete and factor-restricted set of variants `V`,
    that is a counterexample too. -/
theorem normalFormHypMod_dh {T : Theory} {V : List Semantics.Rule} (hD : GraphDH T.sig)
    (hE : EqFacts FN PN T.sig)
    (hfrag : T.rules.all (Rule.inFragment T.sig) = true) (hvc : VariantsComplete FN PN T V)
    (hfac : factorRestricted V T.sig.bp = true)
    (hpair : pairingOk T.sig = true) (hgr : groundRhsOk T.sig = true)
    (helem : ∀ f ∈ elemSyms T.sig, T.sig.hasSym f 2 = true) {ψ : Formula} (hψ : noKU ψ = true)
    (hres : ∀ ρ ∈ T.restrictions, noKU ρ = true) : NormalFormHypMod FN PN T V ψ NDSpec.dh :=
  normalFormHypMod_of_realisation hD.rewriteRoots hE
    (GraphDH.realisation (T := T) hD hE hfac hpair hgr helem) hfrag hvc hψ hres

end Tamarin.Cert.DH
