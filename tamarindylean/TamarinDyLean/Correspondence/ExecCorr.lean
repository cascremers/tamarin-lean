/-
  A rule derived from its data corresponds to the model's rule (improvements items 5 and 7,
  decisions D229, D251; design document §15.9).

  `RuleCorr` (`Correspondence/Transfer.lean`) is the hypothesis of `holdsE_iff`: a generated rule
  and the rule of the model agree, in both directions, for every instantiation that satisfies
  its precondition. Since D229, a generated rule is derived from its data,

      R := Tamarin.Semantics.Rule.exec sig R.deep R.Vars R.vals Fact.decode? Action.decode?

  and the `theory` command proves, by the kernel, `R.agrees` (`Rule.AgreesE`): written back with
  `Fact.toSemantics` and `Action.toSemantics`, its premises, actions and conclusions are the model's at the
  valuation of `σ` (`AgreesE.model`, `Correspondence/ExecLink.lean`). This file proves `RuleCorr` from that,
  for every rule (`Rule.ruleCorr_of_exec`), with two facts about the record `R.Vars` that the
  kernel checks for each rule (`#tamarin_semantics_iff`):
  * `R.vals σ` lists one value per variable (`hlen`);
  * every valuation of the model is, on the rule's variables, that of some `σ` (`sec`, `hsec`).
  The instantiations correspond as follows: `σ : R.Vars` gives the model's valuation
  `R.deep.valuation (R.vals σ)`; a valuation `ρ` of the model gives `sec ρ`, whose values are
  those of `ρ` on the rule's variables (the model's premises, actions, conclusions, outputs and
  precondition only read those: `model_congr`, `wf_congr`).

  An explicit variant (`normal ≠ []`) is not covered: its precondition also asks for normal
  forms, which the model of its data does not (such theories are outside the fragment).
-/
import TamarinDyLean.Correspondence.Transfer

set_option linter.unusedSectionVars false

namespace TamarinDyLean
open Tamarin Tamarin.Semantics

open DY

/-- `eraseDups` keeps one copy of each element. -/
theorem nodup_eraseDups {α : Type} [BEq α] [LawfulBEq α] : (l : List α) → l.eraseDups.Nodup
  | [] => List.nodup_nil
  | a :: as => by
    rw [List.eraseDups_cons, List.nodup_cons]
    refine ⟨?_, nodup_eraseDups _⟩
    rw [List.mem_eraseDups, List.mem_filter]
    simp
termination_by l => l.length
decreasing_by exact Nat.lt_succ_of_le (List.length_filter_le _ _)

section
open Tamarin.Semantics.Rule

/-- The variables of a rule's instantiation are distinct. -/
theorem _root_.Tamarin.Semantics.Rule.varsS_nodup (ru : Rule) : ru.varsS.Nodup :=
  List.Pairwise.filter _ (nodup_eraseDups _)

theorem _root_.Tamarin.Semantics.Rule.mem_allVars {ru : Rule} {f : Fact TheoryTerm} (hf : f ∈ ru.premises ∨ f ∈ ru.conclusions ∨ f ∈ ru.actions)
    {t : TheoryTerm} (ht : t ∈ f.args) {x : Var} (hx : x ∈ t.vars) : x ∈ ru.allVarsS := by
  rw [allVarsS_flat, List.mem_eraseDups, List.mem_flatMap]
  refine ⟨f, ?_, List.mem_flatMap.2 ⟨t, ht, hx⟩⟩
  simp only [List.mem_append]
  rcases hf with h | h | h
  · exact .inl (.inl h)
  · exact .inl (.inr h)
  · exact .inr h

section Congr

variable [Bytes.Def] [Bytes.Has AppF]
variable [Bytes.Has Literal.BytesPart.Functor] [Bytes.Has Random.BytesPart.Functor]

/-- The values of the variables of a rule's facts depend only on the instantiation's values of
    the rule's variables. -/
theorem _root_.Tamarin.Semantics.Rule.env_congr {ru : Rule} {σ₁ σ₂ : Var → Bytes} (h : ∀ v ∈ ru.varsS, σ₁ v = σ₂ v)
    (fr : Vector Bytes ru.frVars.length) {x : Var} (hx : x ∈ ru.allVarsS) :
    ru.env σ₁ fr x = ru.env σ₂ fr x := by
  unfold env
  split
  · rfl
  · next hn =>
    apply h
    unfold varsS
    rw [List.mem_filter]
    refine ⟨hx, ?_⟩
    rw [List.idxOf?_eq_none_iff] at hn
    simpa using hn

theorem _root_.Tamarin.Semantics.Rule.fact_congr (sig : Signature) {e₁ e₂ : Var → Bytes} (f : Fact TheoryTerm)
    (h : ∀ t ∈ f.args, ∀ x ∈ t.vars, e₁ x = e₂ x) : factE sig e₁ f = factE sig e₂ f := by
  rw [factE_map, factE_map]
  congr 1
  exact List.map_congr_left fun t ht => Term.ev_congr e₁ e₂ t (h t ht)

theorem _root_.Tamarin.Semantics.Rule.headD_congr (sig : Signature) {e₁ e₂ : Var → Bytes} (f : Fact TheoryTerm)
    (h : ∀ t ∈ f.args, ∀ x ∈ t.vars, e₁ x = e₂ x) :
    (f.args.headD (.pub "")).ev sig e₁ = (f.args.headD (.pub "")).ev sig e₂ := by
  apply Term.ev_congr
  cases hargs : f.args with
  | nil => simp [Term.vars_pub]
  | cons t ts =>
    intro x hx
    exact h t (by rw [hargs]; exact List.mem_cons_self) x (by simpa using hx)

theorem _root_.Tamarin.Semantics.Rule.prem_congr (sig : Signature) {e₁ e₂ : Var → Bytes} (f : Fact TheoryTerm)
    (h : ∀ t ∈ f.args, ∀ x ∈ t.vars, e₁ x = e₂ x) : premE sig e₁ f = premE sig e₂ f := by
  unfold premE
  rw [headD_congr sig f h, fact_congr sig f h]

/-- The model's premises, actions, conclusions and outputs depend only on the instantiation's
    values of the rule's variables. -/
theorem _root_.Tamarin.Semantics.Rule.model_congr (sig : Signature) (ru : Rule) {σ₁ σ₂ : Var → Bytes} (h : ∀ v ∈ ru.varsS, σ₁ v = σ₂ v)
    (fr : Vector Bytes ru.frVars.length) :
    (model sig ru).prems σ₁ fr = (model sig ru).prems σ₂ fr ∧
    (model sig ru).actions σ₁ fr = (model sig ru).actions σ₂ fr ∧
    (model sig ru).concs σ₁ fr = (model sig ru).concs σ₂ fr ∧
    (model sig ru).outs σ₁ fr = (model sig ru).outs σ₂ fr := by
  have he : ∀ f, (f ∈ ru.premises ∨ f ∈ ru.conclusions ∨ f ∈ ru.actions) → ∀ t ∈ f.args, ∀ x ∈ t.vars,
      ru.env σ₁ fr x = ru.env σ₂ fr x := fun f hf t ht x hx => env_congr h fr (Rule.mem_allVars hf ht hx)
  refine ⟨?_, ?_, ?_, ?_⟩
  · show List.map _ _ = List.map _ _
    exact List.map_congr_left fun f hf => prem_congr sig f (he f (.inl (List.mem_filter.1 hf).1))
  · show List.map _ _ = List.map _ _
    refine List.map_congr_left fun a ha => ?_
    rw [fact_congr sig a (he a (.inr (.inr ha)))]
  · show List.map _ _ = List.map _ _
    exact List.map_congr_left fun f hf => fact_congr sig f (he f (.inr (.inl (List.mem_filter.1 hf).1)))
  · show List.map _ _ = List.map _ _
    exact List.map_congr_left fun f hf => headD_congr sig f (he f (.inr (.inl (List.mem_filter.1 hf).1)))

/-- The model's precondition depends only on the instantiation's values of the rule's variables. -/
theorem _root_.Tamarin.Semantics.Rule.wf_congr (sig : Signature) (ru : Rule) {σ₁ σ₂ : Var → Bytes} (h : ∀ v ∈ ru.varsS, σ₁ v = σ₂ v) :
    ru.wf sig σ₁ ↔ ru.wf sig σ₂ := by
  unfold wf
  refine and_congr Iff.rfl ⟨fun h' v hv => ?_, fun h' v hv => ?_⟩
  · rw [← h v hv]; exact h' v hv
  · rw [h v hv]; exact h' v hv

/-- **A rule derived from its data corresponds to the model's rule** (`RuleCorr`), from the
    kernel's check `R.agrees` (`hag`) and two facts about the record of its variables: `vals`
    lists one value per variable (`hlen`), and `sec ρ` has the values of `ρ` (`hsec`). -/
theorem _root_.Tamarin.Semantics.Rule.ruleCorr_of_exec {F A : Type} [DecidableEq F] {eF : F → DFact} {eA : A → DFact}
    {sig : Signature} {ru : Rule} {V : Type} {vals : V → List Bytes}
    {dF : DFact → Option F} {dA : DFact → Option A}
    (hag : AgreesE eF eA sig ru V vals dF dA [])
    (hlen : ∀ σ, (vals σ).length = ru.varsS.length)
    (sec : (Var → Bytes) → V) (hsec : ∀ ρ, vals (sec ρ) = ru.varsS.map ρ) :
    RuleCorr eF eA (exec sig ru V vals dF dA []) (model sig ru) where
  name := rfl
  nFresh := rfl
  fwd σ hwf := by
    refine ⟨ru.valuation (vals σ),
      (exec_wf_iff sig ru V vals dF dA σ (varsS_nodup ru) (hlen σ).symm).1 hwf, fun b => ?_⟩
    obtain ⟨h1, h2, h3⟩ := hag.model σ (freshVec b ru.frVars.length)
    exact ⟨h1, h2, h3, exec_outs sig ru V vals dF dA [] σ _⟩
  bwd := by
    intro (σ' : Var → Bytes) (hwf : ru.wf sig σ')
    have hv : ∀ v ∈ ru.varsS, ru.valuation (vals (sec σ')) v = σ' v := by
      intro v hv
      rw [hsec, valuation_map ru (varsS_nodup ru) σ' hv]
    refine ⟨sec σ', (exec_wf_iff sig ru V vals dF dA _ (varsS_nodup ru) (hlen _).symm).2
      ((wf_congr sig ru hv).2 hwf), fun b => ?_⟩
    obtain ⟨h1, h2, h3⟩ := hag.model (sec σ') (freshVec b ru.frVars.length)
    obtain ⟨c1, c2, c3, c4⟩ := model_congr sig ru hv (freshVec b ru.frVars.length)
    exact ⟨h1.trans c1, h2.trans c2, h3.trans c3, (exec_outs sig ru V vals dF dA [] _ _).trans c4⟩

end Congr

end

/-! ## The rules of a theory, position by position -/

section List

variable [Bytes.Def] [Bytes.Has AppF]
variable [Bytes.Has Literal.BytesPart.Functor] [Bytes.Has Random.BytesPart.Functor]
variable {F A : Type} [DecidableEq F] (ef : F → DFact) (ea : A → DFact) (sig : Signature)

/-- Generated rules and rules as data correspond, position by position. -/
inductive CorrL : List (Tamarin.Rule F A) → List Rule → Prop
  | nil : CorrL [] []
  | cons {r : Tamarin.Rule F A} {d : Rule} {rs : List (Tamarin.Rule F A)} {ds : List Rule} :
      RuleCorr ef ea r (d.model sig) → CorrL rs ds → CorrL (r :: rs) (d :: ds)

variable {ef ea sig} in
/-- `CorrL` gives the hypothesis of `holdsE_iff` (`SemanticsIff.RulesCorr` of a theory). -/
theorem CorrL.get {rs : List (Tamarin.Rule F A)} {ds : List Rule} (h : CorrL ef ea sig rs ds) :
    ∀ (i : Nat) (h1 : i < rs.length) (h2 : i < ds.length), RuleCorr ef ea rs[i] (ds[i].model sig) := by
  induction h with
  | nil => intro i h1; simp at h1
  | cons hr _ ih =>
    intro i h1 h2
    cases i with
    | zero => exact hr
    | succ i => exact ih i (Nat.lt_of_succ_lt_succ h1) (Nat.lt_of_succ_lt_succ h2)

end List

end TamarinDyLean
