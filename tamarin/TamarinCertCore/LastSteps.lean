/-
  Checker steps for the induction case.

  The step case is checked in the models in which `ℓ` is the last node (`ModelL`,
  `Cert/Induction.lean`). Its steps (`LStep`) are complete for these models (`CompleteL`):
  * `base s`: a step of the checker (`Step`), complete for the models of the checker
    (`Step.complete`) and so for those in which the interface's variables are the last node,
    since a complete step keeps the values of the interface (`Complete.toL`, the lift lemma).
  * `evalL g vals`: Tamarin's evaluation of atoms (`evalStep`), with the values that the last
    node decides (`lastDecides`, Tamarin's R4 and R5: `lastBefore`, `lastNonUnifiable`,
    `isLast`, `after`, `lastAtomNonUnifiable`): no node of the trace is after the last one
    (`ModelL.le_len`).
  * `afterLast j`: Tamarin's contradiction `NodeAfterLast` (R3): a node `j` of the trace after
    the last node.
  * `injLast e j prem idx`: Tamarin's merge of injective facts with the last node (R6): a node
    `j` after the source of an injective fact's edge into the last node is the last node.
-/
import TamarinCertCore.Induction

namespace Tamarin.Cert

open Tamarin.Semantics

/-! ## The last node decides atoms -/

/-- **A node variable in the trace** (Tamarin's `isInTrace`): the variable of a node, of the
    interface (the last node), or the time of an action atom of the system's formulas. -/
def System.inTrace (Γ : System) (j : TimepointVar) : Bool :=
  Γ.nodes.any (·.id == j) || Γ.iface.tps.contains j ||
    Γ.formulas.any fun g => match g with | .ato (.action _ k) => k == j | _ => false

/-- **The values that the last node decides**: `lastDecides U T Γ a b` holds if the atom `a`
    has the value `b` in every model in which the interface's variables are the last node
    (`ModelL`), as no node of the trace is after it (Tamarin's R4, `Simplify.hs` `Less`, and
    R5, `Last`):
    * `i < j` is false if `i` is the last node and `j` is in the trace (`lastBefore`);
    * `i < j` is true if `j` is the last node, `i` is in the trace and `i = j` is refuted
      (`lastNonUnifiable`);
    * `i = j` is true if both are the last node (`isLast`);
    * `i = j` is false if one of them is the last node and a node of the trace is after the
      other (`after`).
    (Tamarin's `lastAtomNonUnifiable`, `last(i)` false for nodes that do not unify, is
    `refutes`.) -/
def lastDecides (U : Unifier) (T : Theory) (Γ : System) : GAtom → Bool → Bool
  | .less i j, false => Γ.iface.tps.contains i && Γ.inTrace j
  | .less i j, true => Γ.iface.tps.contains j && Γ.inTrace i && refutes U T Γ (.teq i j)
  | .teq i j, true => Γ.iface.tps.contains i && Γ.iface.tps.contains j
  | .teq i j, false => (Γ.iface.tps.contains j && (Γ.after i).any Γ.inTrace) ||
      (Γ.iface.tps.contains i && (Γ.after j).any Γ.inTrace)
  | _, _ => false

/-- An atom has the value `b` in every model in which the interface's variables are the last
    node: it is entailed or refuted (`evalStep`), or the last node decides it. -/
def decidesL (U : Unifier) (T : Theory) (Γ : System) (a : GAtom) (b : Bool) : Bool :=
  (if b then confirms T Γ a else refutes U T Γ a) || lastDecides U T Γ a b

/-- **Evaluate atoms of a formula** (`evalStep`), with the values that the last node decides. -/
def evalLStep (U : Unifier) (T : Theory) (g : GF) (vals : List (GAtom × Bool)) (Γ : System) :
    Option (List System) :=
  if g ∈ Γ.formulas ∧ (∀ p ∈ vals, decidesL U T Γ p.1 p.2 = true) then
    some [(Γ.eraseFormula g).addFormulas [evalGF (fun a => assoc a vals) g]]
  else none

/-- **A node of the trace after the last node** (Tamarin's contradiction `NodeAfterLast`,
    `Contradictions.hs` `nodesAfterLast`): `j` is in the trace and after a variable of the
    interface. The branch closes. -/
def afterLastStep (j : TimepointVar) (Γ : System) : Option (List System) :=
  if Γ.iface.tps.any (fun l => (Γ.after l).contains j) && Γ.inTrace j then some [] else none

/-- **An injective fact into the last node** (Tamarin's `mergeLastInjectiveFactNodes`): the
    edge `e` from `i` to `k`, an interface variable, carries an injective fact `F(t, …)`
    (`injEdgeFact`), and node `j`, after `i`, has a fact `F(t, …)`: add `j = k`. `fo` is
    `frOnly ND T`. -/
def injLastStep (rs : List NRule) (fo : Bool) (e : NodePos × NodePos) (j : TimepointVar)
    (prem : Bool) (idx : Nat) (Γ : System) : Option (List System) :=
  if injEdgeFact rs fo e j prem idx Γ && (Γ.after e.1.1).contains j &&
      Γ.iface.tps.contains e.2.1 then
    some [Γ.addFormulas [.ato (.teq j e.2.1)]]
  else none

/-- The steps of the induction's step case. -/
inductive LStep where
  /-- A step of the checker. -/
  | base (s : Step)
  /-- Evaluate atoms of a formula, with the values that the last node decides. -/
  | evalL (g : GF) (vals : List (GAtom × Bool))
  /-- Close the branch: a node of the trace is after the last node. -/
  | afterLast (j : TimepointVar)
  /-- A node with an injective fact of an edge into the last node is the last node. -/
  | injLast (e : NodePos × NodePos) (j : TimepointVar) (prem : Bool) (idx : Nat)

/-- Certificates of the induction's step case: trees of `LStep`. -/
abbrev LCert := CertTree LStep Empty

/-- Apply a step of the step case, with the unifier `U`, the theory's tables `C`
    (`Tabs.of ND T`) and the table `tbl` of sources. -/
def LStep.applyU (U : Unifier) (T : Theory) (C : Tabs) (tbl : List Source) :
    LStep → System → Option (List System)
  | .base s => s.applyU U T C tbl
  | .evalL g vals => evalLStep U T g vals
  | .afterLast j => afterLastStep j
  | .injLast e j prem idx => injLastStep C.rs C.frOnly e j prem idx

variable {FN PN : Type} [PubConst PN]

variable (FN PN) in
/-- A step from `Γ` to the cases `Γs` is complete for the models in which the interface's node
    variables are the last node (`ModelL`): as `Complete`, for these models. -/
def CompleteL (ND : NDSpec) (T : Theory) (Γ : System) (Γs : List System) : Prop :=
  ∀ (dg : DGraph FN PN) (θ : Valuation FN PN), ModelL ND T Γ dg θ →
    ∃ Γ' ∈ Γs, ∃ θ' : Valuation FN PN, ModelL ND T Γ' dg θ' ∧
      Γ'.iface.val (sigSyms T.sig) θ' = Γ.iface.val (sigSyms T.sig) θ

/-- **The lift lemma**: a complete step is complete for the models in which the interface's
    node variables are the last node, since it keeps the values of the interface. -/
theorem Complete.toL {ND : NDSpec} {T : Theory} {Γ : System} {Γs : List System}
    (h : Complete FN PN ND T Γ Γs) : CompleteL FN PN ND T Γ Γs := by
  intro dg θ hm
  obtain ⟨Γ', hΓ', θ', hm', hv⟩ := h dg θ hm.model
  refine ⟨Γ', hΓ', θ', ⟨hm', ?_⟩, hv⟩
  intro i hi
  have h2 : Γ'.iface.tps.map θ'.time = Γ.iface.tps.map θ.time := congrArg Prod.snd hv
  have : θ'.time i ∈ Γ.iface.tps.map θ.time := h2 ▸ List.mem_map_of_mem hi
  obtain ⟨j, hj, he⟩ := List.mem_map.1 this
  rw [← he]
  exact hm.last j hj

/-! ## Soundness of the last node's values -/

omit [PubConst PN] in
theorem natCast_succ_le {k n : Nat} (h : k < n) : (((k + 1 : Nat) : Rat)) ≤ ((n : Nat) : Rat) :=
  Rat.natCast_le_natCast.2 h

theorem rat_lt_of_lt_of_le {a b c : Rat} (h1 : a < b) (h2 : b ≤ c) : a < c :=
  Rat.not_le.1 (fun hca => Rat.not_le.2 h1 (Rat.le_trans h2 hca))

/-- **No node of the trace is after the last node**: a variable in the trace (`inTrace`) is at
    most the trace's length, the last node's time. -/
theorem ModelL.le_len {ND : NDSpec} {T : Theory} {Γ : System} {dg : DGraph FN PN}
    {θ : Valuation FN PN} (hm : ModelL ND T Γ dg θ) {j : TimepointVar}
    (h : Γ.inTrace j = true) : θ.time j ≤ ((dg.nodes.length : Nat) : Rat) := by
  simp only [System.inTrace, Bool.or_eq_true, List.any_eq_true, beq_iff_eq,
    List.contains_iff_mem] at h
  rcases h with (⟨n, hn, rfl⟩ | h) | ⟨g, hg, hga⟩
  · obtain ⟨k, hk, hgk⟩ := hm.model.holds.nodes n hn
    have hlt : k < dg.nodes.length := by
      rcases Nat.lt_or_ge k dg.nodes.length with h' | h'
      · exact h'
      · rw [List.getElem?_eq_none h'] at hgk; cases hgk
    rw [hk]
    exact natCast_succ_le hlt
  · rw [hm.last j h]; exact Rat.le_refl
  · match g, hga with
    | .ato (.action fa k), hga =>
      have hk : k = j := by simpa using hga
      subst hk
      have : Sat T.sig (dg.trace T.sig.equations) θ (.action fa k) := by
        simpa [GF.toFormula, GAtom.toFormula] using hm.model.holds.formulas _ hg
      obtain ⟨m, hm', ⟨_, h2⟩, _⟩ := this
      rw [hm']
      have : m ≤ dg.nodes.length := by simpa [DGraph.trace] using h2
      exact Rat.natCast_le_natCast.2 this

/-- **The values that the last node decides hold.** -/
theorem lastDecides_sound {ND : NDSpec} {T : Theory} {Γ : System} {dg : DGraph FN PN}
    {θ : Valuation FN PN} {U : Unifier} (hm : ModelL ND T Γ dg θ) (hfr : EqFacts FN PN T.sig)
    (hU : U.Sound FN PN T.sig) {a : GAtom} {b : Bool} (h : lastDecides U T Γ a b = true) :
    (Sat T.sig (dg.trace T.sig.equations) θ a.toFormula ↔ b = true) := by
  have hl : ∀ i, Γ.iface.tps.contains i = true → θ.time i = ((dg.nodes.length : Nat) : Rat) :=
    fun i hi => hm.last i (List.contains_iff_mem.1 hi)
  have hafter : ∀ i, (Γ.after i).any Γ.inTrace = true →
      θ.time i < ((dg.nodes.length : Nat) : Rat) := by
    intro i hi
    obtain ⟨k, hk, hkt⟩ := List.any_eq_true.1 hi
    exact rat_lt_of_lt_of_le (after_sound hm.model hk) (hm.le_len hkt)
  match a, b, h with
  | .less i j, false, h =>
    simp only [lastDecides, Bool.and_eq_true] at h
    simp only [GAtom.toFormula, Sat, Bool.false_eq_true, iff_false]
    rw [hl i h.1]
    exact Rat.not_lt.2 (hm.le_len h.2)
  | .less i j, true, h =>
    simp only [lastDecides, Bool.and_eq_true] at h
    obtain ⟨⟨hj, hi⟩, hr⟩ := h
    simp only [GAtom.toFormula, Sat, iff_true]
    refine Rat.lt_of_le_of_ne ?_ ?_
    · rw [hl j hj]; exact hm.le_len hi
    · exact refutes_sound hm.model hfr hU hr
  | .teq i j, true, h =>
    simp only [lastDecides, Bool.and_eq_true] at h
    simp only [GAtom.toFormula, Sat, iff_true]
    rw [hl i h.1, hl j h.2]
  | .teq i j, false, h =>
    simp only [lastDecides, Bool.and_eq_true, Bool.or_eq_true] at h
    simp only [GAtom.toFormula, Sat, Bool.false_eq_true, iff_false]
    rcases h with ⟨hj, hi⟩ | ⟨hi, hj⟩
    · rw [hl j hj]; exact fun he => Rat.lt_irrefl (he ▸ hafter i hi)
    · rw [hl i hi]; exact fun he => Rat.lt_irrefl (he ▸ hafter j hj)

/-- **Atoms that the step case decides have their values.** -/
theorem decidesL_sound {ND : NDSpec} {T : Theory} {Γ : System} {dg : DGraph FN PN}
    {θ : Valuation FN PN} {U : Unifier} (hm : ModelL ND T Γ dg θ) (hfr : EqFacts FN PN T.sig)
    (hU : U.Sound FN PN T.sig) {a : GAtom} {b : Bool} (h : decidesL U T Γ a b = true) :
    (Sat T.sig (dg.trace T.sig.equations) θ a.toFormula ↔ b = true) := by
  rcases Bool.or_eq_true_iff.1 h with h | h
  · cases b with
    | true => exact ⟨fun _ => rfl, fun _ => confirms_sound hm.model hfr h⟩
    | false => exact ⟨fun hs => absurd hs (refutes_sound hm.model hfr hU h), fun h => by cases h⟩
  · exact lastDecides_sound hm hfr hU h

/-- **`evalL` is complete** for the models in which the interface's variables are the last
    node. -/
theorem evalLStep_complete {ND : NDSpec} {T : Theory} {g : GF} {vals : List (GAtom × Bool)}
    {Γ : System} {Γs : List System} {U : Unifier} (hfr : EqFacts FN PN T.sig)
    (hU : U.Sound FN PN T.sig) (h : evalLStep U T g vals Γ = some Γs) :
    CompleteL FN PN ND T Γ Γs := by
  intro dg θ hm
  unfold evalLStep at h
  split at h
  · rename_i hc
    obtain ⟨hg, hv⟩ := hc
    cases h
    have hval : ∀ a b, assoc a vals = some b →
        (Sat T.sig (dg.trace T.sig.equations) θ a.toFormula ↔ b = true) :=
      fun a b hab => decidesL_sound hm hfr hU (hv (a, b) (assoc_mem hab))
    refine ⟨_, List.mem_singleton_self _, θ,
      ⟨{ hm.model with holds := System.holds_addFormulas (System.holds_eraseFormula hm.model.holds) ?_ },
        hm.last⟩, rfl⟩
    intro g' hg'
    simp only [List.mem_singleton] at hg'
    subst hg'
    exact (sat_evalGF _ θ _ hval g).2 (hm.model.holds.formulas g hg)
  · cases h

/-- **`afterLast` is complete**: no model in which the interface's variables are the last node
    has a node of the trace after the last node. -/
theorem afterLastStep_complete {ND : NDSpec} {T : Theory} {j : TimepointVar} {Γ : System}
    {Γs : List System} (h : afterLastStep j Γ = some Γs) : CompleteL FN PN ND T Γ Γs := by
  intro dg θ hm
  unfold afterLastStep at h
  split at h
  · rename_i hc
    simp only [Bool.and_eq_true, List.any_eq_true, List.contains_iff_mem] at hc
    obtain ⟨⟨l, hl, hj⟩, ht⟩ := hc
    have h1 := after_sound hm.model hj
    rw [hm.last l hl] at h1
    exact absurd (hm.le_len ht) (Rat.not_le.2 h1)
  · cases h

/-- **`injLast` is complete**: in a model in which the interface's variables are the last
    node, `j` is the last node `k`. -/
theorem injLastStep_complete {ND : NDSpec} {T : Theory} {e : NodePos × NodePos}
    {j : TimepointVar} {prem : Bool} {idx : Nat} {Γ : System} {Γs : List System}
    (h : injLastStep (dgRules ND T) (frOnly ND T) e j prem idx Γ = some Γs) :
    CompleteL FN PN ND T Γ Γs := by
  intro dg θ hm
  unfold injLastStep at h
  split at h
  · rename_i hc
    cases h
    simp only [Bool.and_eq_true, List.contains_iff_mem] at hc
    obtain ⟨⟨hf, hj⟩, hk⟩ := hc
    obtain ⟨ki, kk, kj, hki, hkk, hkj, hord⟩ := injEdgeFact_order hm.model hf
    have hij : ki < kj := lt_of_atNode hki hkj (after_sound hm.model hj)
    -- `k` is the last node, and `j`, a node, is not after it
    have hkl : kk + 1 = dg.nodes.length := by
      have := hm.last _ hk
      rw [hkk] at this
      exact Rat.natCast_inj.1 this
    have hjin : Γ.inTrace j = true := by
      unfold injEdgeFact at hf
      split at hf
      · rename_i ni nj _ hnj
        have hjid : nj.id = j := by simpa using List.find?_some hnj
        simp only [System.inTrace, Bool.or_eq_true, List.any_eq_true, beq_iff_eq]
        exact .inl (.inl ⟨nj, List.mem_of_find?_eq_some hnj, hjid⟩)
      · cases hf
    have hjl := hm.le_len hjin
    rw [hkj, Rat.natCast_le_natCast] at hjl
    have hjk : kj = kk := by
      rcases Nat.lt_or_ge kk kj with h1 | h1
      · omega
      · rcases Nat.lt_or_ge kj kk with h2 | h2
        · exact absurd (hord hij (by omega)) (by omega)
        · omega
    subst hjk
    refine ⟨_, List.mem_singleton_self _, θ,
      ⟨{ hm.model with holds := System.holds_addFormulas hm.model.holds ?_ }, hm.last⟩, rfl⟩
    intro g hg
    simp only [List.mem_singleton] at hg
    subst hg
    simp only [GF.toFormula, GAtom.toFormula, Sat]
    rw [hkj, hkk]
  · cases h

/-- **Every step of the step case is complete** for the models in which `ℓ` is the last node. -/
theorem LStep.complete {ND : NDSpec} {T : Theory} {U : Unifier} {tbl : List Source}
    (hfr : EqFacts FN PN T.sig) (hU : U.Sound FN PN T.sig) (htbl : ∀ s ∈ tbl, s.OK FN PN ND T) :
    ∀ (s : LStep) (Γ : System) (Γs : List System), s.applyU U T (Tabs.of ND T) tbl Γ = some Γs →
      CompleteL FN PN ND T Γ Γs
  | .base s, Γ, Γs, h => (Step.complete hfr hU htbl s Γ Γs h).toL
  | .evalL _ _, _, _, h => evalLStep_complete hfr hU h
  | .afterLast _, _, _, h => afterLastStep_complete h
  | .injLast _ _ _ _, _, _, h => injLastStep_complete h

end Tamarin.Cert
