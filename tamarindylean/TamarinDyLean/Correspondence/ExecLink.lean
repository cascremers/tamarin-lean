/-
  The executable rule of a rule as data is the model's rule (decision D229, D240).

  `Rule.exec` (`Semantics/RuleOfData.lean`) is how the `theory` command defines a generated rule from its
  data; `Rule.model` (`Semantics/ModelOfData.lean`) is the rule of the model of design document §15.4, on
  which `semantics_iff_dsl` is stated. They differ only in two renamings:
  * facts and actions: `exec` reads the model's facts and actions with the theory's decoders
    (`Fact.decode?`, `Action.decode?`); written back with the encoders (`Fact.toSemantics`,
    `Action.toSemantics`), they are the model's, as far as the decoders read them;
  * the instantiation: `exec`'s `σ : V` lists the values of the rule's variables (`vals σ`, in
    the order of `varsS`); the model's is the valuation `valuation (vals σ)`.
  This file proves that, for every rule and every instantiation (no sample).
-/
import TamarinDyLean.Semantics.RuleOfData
import TamarinDyLean.Correspondence.ModelLemmas

set_option linter.unusedSectionVars false

namespace TamarinDyLean
open Tamarin Tamarin.Semantics

open DY

/-! ## Decoding and encoding back -/
/-- Decoding with a partial inverse of an encoding, then encoding back, keeps the elements
    that decode. -/
theorem filterMap_map_enc {α F : Type} {dF : α → Option F} {eF : F → α}
    (hF : ∀ f a, dF f = some a → eF a = f) :
    ∀ l : List α, (l.filterMap dF).map eF = l.filter (fun f => (dF f).isSome)
  | [] => rfl
  | f :: l => by
    cases h : dF f with
    | none => simp [h, filterMap_map_enc hF l]
    | some a => simp [h, hF f a h, filterMap_map_enc hF l]

/-- `filterMap_map_enc` after a map. -/
theorem filterMap_comp_map_enc {β α F : Type} (g : β → α) {dF : α → Option F} {eF : F → α}
    (hF : ∀ f a, dF f = some a → eF a = f) (l : List β) :
    (l.filterMap fun b => dF (g b)).map eF = (l.map g).filter (fun f => (dF f).isSome) := by
  rw [← filterMap_map_enc hF (l.map g), List.filterMap_map]
  rfl

section Link

variable [Bytes.Def] [Bytes.Has AppF]
variable [Bytes.Has Literal.BytesPart.Functor] [Bytes.Has Random.BytesPart.Functor]

section
open Tamarin.Semantics.Rule

variable {F A : Type} (sig : Signature) (ru : Rule) (V : Type) (vals : V → List Bytes)
  (dF : DFact → Option F) (dA : DFact → Option A) (normal : List TheoryTerm)

theorem _root_.Tamarin.Semantics.Rule.decPrem_enc {dF : DFact → Option F} {eF : F → DFact} (hF : ∀ f a, dF f = some a → eF a = f) :
    ∀ (p : Prem DFact) (q : Prem F), decPrem dF p = some q → q.map eF = p
  | .linear (.In m), q, h => by simp [decPrem] at h; subst h; rfl
  | .persistent (.In m), q, h => by simp [decPrem] at h; subst h; rfl
  | .linear (.user f), q, h => by
    simp only [decPrem, Option.map_eq_some_iff] at h
    obtain ⟨a, ha, rfl⟩ := h
    simp [Prem.map, LFact.map, hF f a ha]
  | .persistent (.user f), q, h => by
    simp only [decPrem, Option.map_eq_some_iff] at h
    obtain ⟨a, ha, rfl⟩ := h
    simp [Prem.map, LFact.map, hF f a ha]

theorem _root_.Tamarin.Semantics.Rule.exec_name : (exec sig ru V vals dF dA normal).name = (model sig ru).name := rfl

theorem _root_.Tamarin.Semantics.Rule.exec_nFresh : (exec sig ru V vals dF dA normal).nFresh = (model sig ru).nFresh := rfl

/-- The premises of the executable rule, written back as data, are the model's premises (at
    the valuation of `σ`) that the decoder reads. -/
theorem _root_.Tamarin.Semantics.Rule.exec_prems_map {eF : F → DFact} (hF : ∀ f a, dF f = some a → eF a = f) (σ : V)
    (fr : Vector Bytes ru.frVars.length) :
    ((exec sig ru V vals dF dA normal).prems σ fr).map (Prem.map eF) =
      ((model sig ru).prems (ru.valuation (vals σ)) fr).filter (fun p => (decPrem dF p).isSome) := by
  show ((ru.premises.filter (fun f => f.name ≠ "Fr")).filterMap
      fun f => decPrem dF (premE sig (ru.envE (vals σ) fr) f)).map (Prem.map eF) = _
  simp only [model, envE_eq]
  exact filterMap_comp_map_enc _ (decPrem_enc hF) _

/-- The actions of the executable rule, written back as data, are the model's actions that the
    decoder reads. -/
theorem _root_.Tamarin.Semantics.Rule.exec_actions_map {eA : A → DFact} (hA : ∀ f a, dA f = some a → eA a = f) (σ : V)
    (fr : Vector Bytes ru.frVars.length) :
    ((exec sig ru V vals dF dA normal).actions σ fr).map eA =
      ((model sig ru).actions (ru.valuation (vals σ)) fr).filter (fun f => (dA f).isSome) := by
  show (ru.actions.filterMap fun a => dA (factE sig (ru.envE (vals σ) fr) a)).map eA = _
  simp only [model, envE_eq]
  exact filterMap_comp_map_enc (factE sig (ru.env (ru.valuation (vals σ)) fr)) hA _

/-- The conclusions of the executable rule, written back as data, are the model's conclusions
    that the decoder reads. -/
theorem _root_.Tamarin.Semantics.Rule.exec_concs_map {eF : F → DFact} (hF : ∀ f a, dF f = some a → eF a = f) (σ : V)
    (fr : Vector Bytes ru.frVars.length) :
    ((exec sig ru V vals dF dA normal).concs σ fr).map eF =
      ((model sig ru).concs (ru.valuation (vals σ)) fr).filter (fun f => (dF f).isSome) := by
  show ((ru.conclusions.filter (fun f => f.name ≠ "Out")).filterMap
      fun f => dF (factE sig (ru.envE (vals σ) fr) f)).map eF = _
  simp only [model, envE_eq]
  exact filterMap_comp_map_enc _ hF _

/-- The outputs of the executable rule are the model's. -/
theorem _root_.Tamarin.Semantics.Rule.exec_outs (σ : V) (fr : Vector Bytes ru.frVars.length) :
    (exec sig ru V vals dF dA normal).outs σ fr = (model sig ru).outs (ru.valuation (vals σ)) fr := by
  show (ru.conclusions.filter (fun f => f.name = "Out")).map
      (fun f => Term.ev sig (ru.envE (vals σ) fr) (f.args.headD (.pub ""))) = _
  simp only [model, envE_eq]

end


/-- In a list of pairs whose keys are distinct, a pair's key looks up its value. -/
theorem lookup_zip_of_mem {α β : Type} [DecidableEq α] :
    ∀ {ks : List α} {vs : List β} {k : α} {b : β}, ks.Nodup → (k, b) ∈ ks.zip vs → (ks.zip vs).lookup k = some b
  | [], _, _, _, _, h => by simp at h
  | _ :: _, [], _, _, _, h => by simp at h
  | k' :: ks, v :: vs, k, b, hnd, h => by
    rw [List.nodup_cons] at hnd
    simp only [List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩ | h
    · simp
    · have hk : k ≠ k' := fun e => hnd.1 (e ▸ (List.of_mem_zip h).1)
      have hb : (k == k') = false := by simpa using hk
      simp only [List.zip_cons_cons, List.lookup_cons, hb]
      exact lookup_zip_of_mem hnd.2 h

/-- A key of a list of keys with as many values has a pair. -/
theorem exists_mem_zip {α β : Type} :
    ∀ {ks : List α} {vs : List β} {k : α}, k ∈ ks → ks.length = vs.length → ∃ b, (k, b) ∈ ks.zip vs
  | [], _, _, h, _ => by simp at h
  | _ :: _, [], _, _, hl => by simp at hl
  | k' :: ks, v :: vs, k, h, hl => by
    rcases List.mem_cons.1 h with rfl | h
    · exact ⟨v, by simp⟩
    · obtain ⟨b, hb⟩ := exists_mem_zip h (by simpa using hl)
      exact ⟨b, by simp [hb]⟩

theorem sortOK_iff (sig : Signature) (v : Var) (b : Bytes) :
    sortOK sig v.sort b ↔ (match v.sort with
      | .pub => isPubOf sig b = true
      | .fresh => isFresh b = true
      | .nat => isNat b = true
      | .msg => IsNormal sig b) := by
  cases v.sort <;> rfl

section
open Tamarin.Semantics.Rule

theorem _root_.Tamarin.Semantics.Rule.mem_zip_self {α : Type} : ∀ {l : List α} {a : α}, a ∈ l → (a, a) ∈ l.zip l
  | [], _, h => by simp at h
  | b :: l, a, h => by
    rcases List.mem_cons.1 h with rfl | h
    · simp
    · exact List.mem_cons_of_mem _ (mem_zip_self h)

/-- Every valuation of the model is, on the rule's variables, the valuation of some listed values:
    those it gives the variables (`varsS`, in order). With `R.vals`, which lists the fields of
    `R.Vars` in this order, every instantiation of the model has a counterpart in `R.Vars`. -/
theorem _root_.Tamarin.Semantics.Rule.valuation_map (ru : Rule) (hnd : ru.varsS.Nodup) (ρ : Var → Bytes) {v : Var} (hv : v ∈ ru.varsS) :
    ru.valuation (ru.varsS.map ρ) v = ρ v := by
  have hmem : (v, ρ v) ∈ ru.varsS.zip (ru.varsS.map ρ) := by
    rw [List.zip_map_right]
    exact List.mem_map.2 ⟨(v, v), mem_zip_self hv, rfl⟩
  simp [valuation, lookup_zip_of_mem hnd hmem]

/-- The precondition of the executable rule (not an explicit variant) is the model's, at the
    valuation of `σ`, if the rule's variables are distinct (`varsS` removes duplicates) and
    `vals σ` has one value per variable. -/
theorem _root_.Tamarin.Semantics.Rule.exec_wf_iff {F A : Type} (sig : Signature) (ru : Rule) (V : Type) (vals : V → List Bytes)
    (dF : DFact → Option F) (dA : DFact → Option A) (σ : V) (hnd : ru.varsS.Nodup)
    (hlen : ru.varsS.length = (vals σ).length) :
    (exec sig ru V vals dF dA []).wf σ ↔ (model sig ru).wf (ru.valuation (vals σ)) := by
  show conjL _ ↔ Rule.wf sig ru (ru.valuation (vals σ))
  unfold Semantics.Rule.wf
  by_cases hfr : ru.frVars.Nodup
  · simp only [hfr, ↓reduceIte, List.isEmpty_nil, List.append_nil, true_and, conjL_iff,
      List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
    constructor
    · intro h v hv
      obtain ⟨b, hb⟩ := exists_mem_zip hv hlen
      have e : ru.valuation (vals σ) v = b := by
        simp [valuation, lookup_zip_of_mem hnd hb]
      rw [e]
      exact (sortOK_iff sig v b).1 (h (v, b) hb)
    · intro h p hp
      have e : ru.valuation (vals σ) p.1 = p.2 := by
        simp [valuation, lookup_zip_of_mem hnd hp]
      have := h p.1 (List.of_mem_zip hp).1
      rw [e] at this
      exact (sortOK_iff sig p.1 p.2).2 this
  · simp only [hfr, ↓reduceIte, false_and, iff_false]
    exact id

end

section
open Tamarin.Semantics.Rule

theorem _root_.Tamarin.Semantics.Rule.premsE_eq (sig : Signature) (ru : Rule) (σ : Var → Bytes) (fr : Vector Bytes ru.frVars.length) :
    premsE sig ru (ru.env σ fr) = (model sig ru).prems σ fr := by
  rfl

theorem _root_.Tamarin.Semantics.Rule.actsE_eq (sig : Signature) (ru : Rule) (σ : Var → Bytes) (fr : Vector Bytes ru.frVars.length) :
    actsE sig ru (ru.env σ fr) = (model sig ru).actions σ fr := by
  rfl

theorem _root_.Tamarin.Semantics.Rule.concsE_eq (sig : Signature) (ru : Rule) (σ : Var → Bytes) (fr : Vector Bytes ru.frVars.length) :
    concsE sig ru (ru.env σ fr) = (model sig ru).concs σ fr := by
  rfl

/-- **A derived rule is the model's rule**, for every instantiation `σ` and fresh values `fr`:
    with `R.agrees`, which the `theory` command proves for each rule, its premises, actions and
    conclusions written back with `toSemantics` are the model's at the valuation of `σ`; its outputs
    are the model's (`exec_outs`), and so are its name and number of fresh values (`rfl`). -/
theorem _root_.Tamarin.Semantics.Rule.AgreesE.model {F A : Type} {eF : F → DFact} {eA : A → DFact} {sig : Signature} {ru : Rule}
    {V : Type} {vals : V → List Bytes} {dF : DFact → Option F} {dA : DFact → Option A} {normal : List TheoryTerm}
    (h : AgreesE eF eA sig ru V vals dF dA normal) (σ : V) (fr : Vector Bytes ru.frVars.length) :
    ((exec sig ru V vals dF dA normal).prems σ fr).map (Prem.map eF) =
        (Rule.model sig ru).prems (ru.valuation (vals σ)) fr ∧
      ((exec sig ru V vals dF dA normal).actions σ fr).map eA =
        (Rule.model sig ru).actions (ru.valuation (vals σ)) fr ∧
      ((exec sig ru V vals dF dA normal).concs σ fr).map eF =
        (Rule.model sig ru).concs (ru.valuation (vals σ)) fr := by
  obtain ⟨h1, h2, h3⟩ := h σ fr
  rw [envE_eq] at h1 h2 h3
  exact ⟨h1.trans (premsE_eq ..), h2.trans (actsE_eq ..), h3.trans (concsE_eq ..)⟩

end

end Link

end TamarinDyLean
