/-
  Certificates of lemmas proven by induction.

  * `checkSI`: the checker of a lemma proven by Tamarin's `induction`: the base case is decided
    by `emptySat` (Tamarin's `empty_trace` case is the system `{⊥}`, closed from formulas),
    the step case (`non_empty_trace`) by a certificate of `LStep` with sources, checked from
    `stepSystem` in the models in which `ℓ` is the last node (`checkWith_soundM` for
    `ModelL`). The restrictions are split as Tamarin does (`splitRestrictions`,
    `formulaToSystem`): the safety restrictions must be pinned (they survive the prefixes of
    the minimal counterexample); the others, closed, are conjoined with the negated lemma into
    the inducted formula (Tamarin's `gf2`).
  * `noCounterexampleMod_of_certSI`, `holds_of_certSI`: the certificate theorem, with the
    hypotheses of `holds_of_certS` and that the deduction's own conditions survive the
    removal of the last node (`NDSpec.DropLastClosed`).
-/
import TamarinCertCore.LastSteps

namespace Tamarin.Cert

open Tamarin.Semantics

set_option linter.unusedSimpArgs false

/-- **Check a certificate of a lemma proven by induction**: `g` is the guarded negated lemma,
    `n` the fuel of the conversion of the restrictions, `sextra` the valid formulas of the
    sources' derivations, `srcs` their certificates, `t` the certificate of the step case,
    `extra` the valid formulas of the step case's system (restrictions and reused lemmas), `ℓ`
    the last variable. Omitting `ND` means `NDSpec.std`. -/
def checkSI (U : Unifier) (T : Theory) (n : Nat) (sextra : List GF) (srcs : List SrcCert)
    (t : LCert) (g : GF) (extra : List GF) (ℓ : TimepointVar) (ND : NDSpec := .std) : Bool :=
  let C := Tabs.of ND T
  rulesDeclared ND T &&
  match (T.restrictions.map (convert n false)).mapM id with
  | none => false
  | some rs =>
    let safe := (splitRestrictions rs).1
    let ns := (splitRestrictions rs).2
    let g2 := gconj (g :: ns)
    safe.all GF.pinned && ns.all (fun e => e.closedT && e.closedM) && g2.closedT &&
      emptySat g2 == some false && g2.pinned && g2.notBinds ℓ &&
      match buildTable U T C sextra srcs [] with
      | some tbl =>
        checkWith (LStep.applyU U T C tbl) (fun c _ => nomatch c) t (stepSystem g2 ℓ extra)
      | none => false

variable {FN PN : Type} [PubConst PN] {ND : NDSpec}

/-- **A checked certificate of a lemma proven by induction** shows that no admitted normal
    dependency graph modulo the axioms violates the lemma. -/
theorem noCounterexampleMod_of_certSI {U : Unifier} {T : Theory} {φ : Formula} {n : Nat} {g : GF}
    {sextra extra : List GF} {ℓ : TimepointVar}
    (hfr : EqFacts FN PN T.sig) (hU : U.Sound FN PN T.sig) (hND : ND.DropLastClosed FN PN T)
    (hconv : convert n true φ = some g) (hsextra : ∀ e ∈ sextra, ValidMod FN PN T e ND)
    (hextra : ∀ e ∈ extra, ValidMod FN PN T e ND) (srcs : List SrcCert) (t : LCert)
    (hcheck : checkSI U T n sextra srcs t g extra ℓ ND = true) :
    NoCounterexampleMod FN PN T (.not φ) ND := by
  simp only [checkSI, Bool.and_eq_true] at hcheck
  obtain ⟨hd, hc⟩ := hcheck
  split at hc
  · cases hc
  rename_i rs hrs
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨⟨hpinS, hcloN⟩, hclosed⟩, hbase⟩, hpin⟩, hℓ⟩, hc⟩ := hc
  have hmemS : ∀ e, e ∈ (splitRestrictions rs).1 ↔ e ∈ rs ∧ (e.closedT && e.safety) = true := by
    intro e; simp [splitRestrictions, List.partition_eq_filter_filter]
  have hmemN : ∀ e, e ∈ (splitRestrictions rs).2 ↔ e ∈ rs ∧ (e.closedT && e.safety) = false := by
    intro e
    simp only [splitRestrictions, List.partition_eq_filter_filter, List.mem_filter,
      Function.comp_apply, Bool.not_eq_true']
  split at hc
  · rename_i tbl htbl
    have htok := buildTable_ok hfr hU hsextra srcs [] tbl (fun _ h => nomatch h) htbl
    -- the restrictions and their converted forms
    have hrel := mapM_rel (R := fun ρ e => convert n false ρ = some e) (fun _ _ h => h) _ _ hrs
    have hres : ∀ (tr : Trace FN PN T.sig.equations) (ρ : Formula) (e : GF),
        convert n false ρ = some e → (Models T.sig tr e.toFormula ↔ Models T.sig tr ρ) := by
      intro tr ρ e h
      refine forall_congr' fun θ => imp_congr_right fun _ => ?_
      have := convert_sat (sig := T.sig) tr n false ρ e h θ
      simpa only [Bool.false_eq_true, ↓reduceIte] using this
    -- a restriction of the theory holds where the theory's restrictions do
    have hrs_models : ∀ (tr : Trace FN PN T.sig.equations), T.Admits tr →
        ∀ e ∈ rs, Models T.sig tr e.toFormula := by
      intro tr hadm e he
      obtain ⟨ρ, hρ, hc⟩ := hrel.1 e he
      exact (hres tr ρ e hc).2 (hadm ρ hρ)
    refine noCounterexampleMod_of_induction (safe := (splitRestrictions rs).1) hfr hd hND
      ?_ ?_ ?_ ?_ hclosed hbase hpin hℓ hextra ?_
    · intro tr θ hθ hadm hs
      rw [sat_gconj]
      intro g' hg'
      rcases List.mem_cons.1 hg' with rfl | hg'
      · have := convert_sat (sig := T.sig) tr n true φ g' hconv θ
        simp only [↓reduceIte] at this
        exact this.2 hs
      · exact hrs_models tr hadm g' ((hmemN g').1 hg').1 θ hθ
    · intro tr hadm e he
      exact hrs_models tr hadm e ((hmemS e).1 he).1
    · intro tr θ _ hs hg2 ρ hρ
      obtain ⟨e, he, hc⟩ := hrel.2 ρ hρ
      refine (hres tr ρ e hc).1 ?_
      cases hp : (e.closedT && e.safety)
      · -- conjoined to the inducted formula, closed: it holds under every valuation
        have hn := (hmemN e).2 ⟨he, hp⟩
        have hse : Sat T.sig tr θ e.toFormula := (sat_gconj (sig := T.sig) tr θ _).1 hg2 e (List.mem_cons_of_mem _ hn)
        have hcl := hcloN e hn
        simp only [Bool.and_eq_true, GF.closedM, List.isEmpty_iff] at hcl
        intro θ' _
        refine (Sat_congr_free tr e.toFormula θ θ' ?_ ?_).1 hse
        · intro x hx; rw [hcl.2] at hx; cases hx
        · intro i hi; exact absurd hi (GF.not_mem_freeT_of_closedT hcl.1 i)
      · exact hs e ((hmemS e).2 ⟨he, hp⟩)
    · intro e he
      have h := ((hmemS e).1 he).2
      simp only [Bool.and_eq_true] at h
      exact ⟨h.1, h.2, hpinS e he⟩
    · intro dg θ hm
      exact checkWith_soundM (LStep.applyU U T (Tabs.of ND T) tbl) (fun c _ => nomatch c)
        (M := ModelL ND T)
        (fun s Γ Γs hs dg θ hm => (LStep.complete hfr hU htok s Γ Γs hs dg θ hm).imp
          fun _ ⟨h1, θ', h2, _⟩ => ⟨h1, θ', h2⟩)
        (fun c => nomatch c) t _ hc dg θ hm
  · cases hc

/-- **The certificate theorem for a lemma proven by induction**: an all-traces lemma holds if
    the checker accepts, for its negation, the base case (`emptySat`) and a certificate of the
    step case with sources, for any deduction `ND` of the attacker whose own normal-form
    conditions survive the removal of the last node (`NDSpec.DropLastClosed`; `NDSpec.std`
    has none). The other hypotheses are those of `holds_of_certS`: the normal-form hypothesis
    modulo the axioms for `ND`, the facts about the equational theory, a sound unifier, and
    that the formulas of the sources' derivations and of the step case's initial system are
    valid. -/
theorem holds_of_certSI {ND : NDSpec} {U : Unifier} {T : Theory} {V : List Semantics.Rule}
    {L : Lemma} {n : Nat} {g : GF} {sextra extra : List GF} {ℓ : TimepointVar}
    (hL : L.traceQuantifier = .allTraces) (hNF : NormalFormHypMod FN PN T V (.not L.formula) ND)
    (hND : ND.DropLastClosed FN PN (T.withRules V))
    (hfr : EqFacts FN PN T.sig) (hU : U.Sound FN PN T.sig)
    (hconv : convert n true L.formula = some g)
    (hsextra : ∀ e ∈ sextra, ValidMod FN PN (T.withRules V) e ND)
    (hextra : ∀ e ∈ extra, ValidMod FN PN (T.withRules V) e ND)
    (srcs : List SrcCert) (t : LCert)
    (hcheck : checkSI U (T.withRules V) n sextra srcs t g extra ℓ ND = true) :
    Holds FN PN T L :=
  holds_of_no_counterexample_mod hL hNF
    (noCounterexampleMod_of_certSI (T := T.withRules V) hfr hU hND hconv hsextra hextra srcs t
      hcheck)

end Tamarin.Cert
