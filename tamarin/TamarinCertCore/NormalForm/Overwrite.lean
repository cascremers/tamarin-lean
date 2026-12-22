/-
  Normal-form theorem for reductions overwriting an argument. Replacing
  the same argument twice needs only the first input and the final value.
  Keep a witness for that input when adding attacker nodes, so a fresh
  reduction never needs an edge from a previous overwrite of the same rule.
-/
import TamarinCertCore.NormalForm.Realisation

namespace Tamarin.Cert.NormalForm

open Tamarin.Semantics Tamarin.Cert

variable {FN PN : Type} [PubConst PN] {sig : Signature} {dg : DGraph FN PN}
  {g : GInst FN PN} {src : List (Nat × Nat)}

omit [PubConst PN] in
private theorem overwrite_std {r : NRule} (hr : r ∈ ndRules sig) :
    overwrite sig r.ref = none := by
  have hm : (ndRules sig).any (·.ref == r.ref) = true := List.any_eq_true.2 ⟨r, hr, by simp⟩
  unfold overwrite
  split <;> simp_all

omit [PubConst PN] in
theorem overwrite_other {ref : RuleRef} (ha : ¬ AttRef ref) : overwrite sig ref = none := by
  cases ref <;> simp_all [AttRef, overwrite]

/-- For an overwrite node, the original input is still available from
    a node of a different rule. Record a built term for its old value. -/
def HasOriginal (sig : Signature) (dg : DGraph FN PN) (g : GInst FN PN) : Prop :=
  ∀ f, overwrite sig g.ref = some f →
    ∃ x y z old, ∃ i : Nat, ∃ g₀ : GInst FN PN, g.conclusions = [⟨"KD", true, [.app f [x, y, z]]⟩] ∧
      (old : Msg FN PN).Built sig ∧ dg.nodes[i]? = some g₀ ∧ g₀.ref ≠ g.ref ∧
      g₀.conclusions = [⟨"KD", true, [.app f [x, cn (sigSyms sig) old, z]]⟩]

structure OverwriteInv (sig : Signature) (dg : DGraph FN PN) : Prop where
  noEdge : dg.NoEdge (overwriteEdge sig)
  original : ∀ g ∈ dg.nodes, HasOriginal sig dg g

omit [PubConst PN] in
theorem OverwriteInv.empty (sig : Signature) :
    OverwriteInv sig (⟨[], []⟩ : DGraph FN PN) :=
  ⟨fun e he => by simp at he, fun g hg => by simp at hg⟩

omit [PubConst PN] in
theorem HasOriginal.add (h : HasOriginal sig dg g) (g' : GInst FN PN) (src : List (Nat × Nat)) :
    HasOriginal sig (addNode dg g' src) g := by
  intro f hf
  obtain ⟨x, y, z, old, i, g₀, hc, hb, hi, hn, hd⟩ := h f hf
  exact ⟨x, y, z, old, i, g₀, hc, hb,
    (addNode_node_lt dg g' src (List.getElem?_eq_some_iff.1 hi).1).trans hi, hn, hd⟩

theorem OverwriteInv.add {ND : NDSpec} {T : Theory} (hi : OverwriteInv T.sig dg)
    (hn : dg.NormalCore ND T) (ok : NodeOk ND T dg g src)
    (hprev : HasOriginal T.sig dg g)
    (he : ∀ (v : Nat) (c : Nat × Nat), src[v]? = some c → ∀ (a : GInst FN PN), dg.nodes[c.1]? = some a →
      overwriteEdge T.sig a.ref g.ref = false) :
    OverwriteInv T.sig (addNode dg g src) := by
  constructor
  · intro e hed a b ha hb
    rcases mem_addNode_edges hed with h | ⟨v, hv, h2⟩
    · obtain ⟨_, f, hc, hp⟩ := hn.dg1 e h
      rw [addNode_node_lt dg g src (conc_lt hc)] at ha
      rw [addNode_node_lt dg g src (prem_lt hp)] at hb
      exact hi.noEdge e h a b ha hb
    · rw [h2, addNode_node_len] at hb
      cases hb
      have hl : v < g.premises.length := by rw [← ok.len]; exact (List.getElem?_eq_some_iff.1 hv).1
      have hs := ok.srcFact v e.1 hv
      rw [List.getElem?_eq_getElem hl] at hs
      rw [addNode_node_lt dg _ src (conc_lt hs)] at ha
      exact he v _ hv _ ha
  · intro a ha
    rcases List.mem_append.1 ha with h | h
    · exact (hi.original _ h).add _ _
    · rw [List.mem_singleton.1 h]
      exact hprev.add _ _

theorem OverwriteInv.add_other {ND : NDSpec} {T : Theory} (hi : OverwriteInv T.sig dg)
    (hn : dg.NormalCore ND T) (ok : NodeOk ND T dg g src)
    (ho : overwrite T.sig g.ref = none) : OverwriteInv T.sig (addNode dg g src) :=
  hi.add hn ok (fun f hf => by rw [ho] at hf; cases hf)
    (fun _ _ _ _ _ => by simp [overwriteEdge, ho])

theorem OverwriteInv.add_std {ND : NDSpec} {T : Theory} (hi : OverwriteInv T.sig dg)
    (hn : dg.NormalCore ND T) (ok : NodeOk ND T dg g src)
    {r : NRule} (hr : r ∈ ndRules T.sig) (he : g.ref = r.ref) :
    OverwriteInv T.sig (addNode dg g src) :=
  hi.add_other hn ok (by rw [he]; exact overwrite_std hr)

private theorem overwrite_rule {r : NRule} {f : FunctionSymbolName}
    (hr : r ∈ resultRules sig) (h : overwrite sig r.ref = some f) :
    overwriteHead sig r = some f := by
  have hm : r ∈ (resultRules sig).filter (·.ref == r.ref) := List.mem_filter.2 ⟨hr, by simp⟩
  unfold overwrite at h
  split at h
  · split at h
    · cases h
    · split at h
      · rename_i r' he
        rw [he] at hm
        rw [List.mem_singleton.1 hm]
        exact h
      · cases h
  · cases h

/-- An admissible input node and a witness for future overwrites. -/
def Prepared (sig : Signature) (dg : DGraph FN PN) (g : GInst FN PN) (i : Nat) : Prop :=
  HasOriginal sig dg g ∧ ∀ a : GInst FN PN, dg.nodes[i]? = some a →
    overwriteEdge sig a.ref g.ref = false

theorem OverwriteInv.prepare (hi : OverwriteInv sig dg)
    {r : NRule} (hr : r ∈ resultRules sig) {t₀ t₁ : TheoryTerm} {kus : List TheoryTerm}
    (hp : r.rule.premises = kdFact t₀ :: kus.map kuFact)
    (hc : r.rule.conclusions = [kdFact t₁])
    (θ : GSubst FN PN) (hb : ∀ v ∈ ruleVars r, (θ v).Built sig)
    {i : Nat} (hk : dg.kdConc i (cn (sigSyms sig) (t₀.inst θ))) :
    ∃ θ' : GSubst FN PN, ∃ i' : Nat,
      (∀ v ∈ ruleVars r, (θ' v).Built sig) ∧
      dg.kdConc i' (cn (sigSyms sig) (t₀.inst θ')) ∧
      (∀ u ∈ kus, u.inst θ' = u.inst θ) ∧ t₁.inst θ' = t₁.inst θ ∧
      Prepared sig dg (r.instC (sigSyms sig) θ') i' := by
  cases ho : overwrite sig r.ref with
  | none =>
    exact ⟨θ, i, hb, hk, fun _ _ => rfl, rfl, fun _ h => by simp [NRule.instC, ho] at h,
      fun _ _ => by simp [overwriteEdge, NRule.instC, ho]⟩
  | some f =>
    have hu := overwrite_rule hr ho
    unfold overwriteHead at hu
    split at hu
    · rename_i _ _ f' x y z _ _ w hpre
      split at hu
      · rename_i h
        obtain ⟨hyx, hyz, hyw, hac, hcomm, hres⟩ := h
        cases hu
        rw [hp] at hpre
        simp only [kdFact, List.cons.injEq, Semantics.Fact.mk.injEq, and_true] at hpre
        obtain ⟨⟨_, _, rfl⟩, hs⟩ := hpre
        obtain ⟨u, rfl, hku⟩ := List.map_eq_singleton_iff.1 hs
        simp only [kuFact, Semantics.Fact.mk.injEq, List.cons.injEq, and_true] at hku
        obtain ⟨_, _, rfl⟩ := hku
        rw [hc] at hres
        simp only [kdFact, List.cons.injEq, Semantics.Fact.mk.injEq, true_and, and_true] at hres
        subst t₁
        obtain ⟨g, hg, hkd⟩ := hk
        let c : Msg FN PN → Msg FN PN := cn (sigSyms sig)
        simp only [Term.inst_app, Term.inst_var, List.map_cons, List.map_nil,
          cn_app_free hac hcomm] at hkd
        have horig : ∃ old : Msg FN PN, ∃ j : Nat, ∃ a : GInst FN PN,
            old.Built sig ∧ dg.nodes[j]? = some a ∧ a.ref ≠ r.ref ∧
            a.conclusions = [⟨"KD", true, [.app f [c (θ x), c old, c (θ z)]]⟩] := by
          by_cases hre : g.ref = r.ref
          · obtain ⟨a, b, d, old, j, g₀, he, hb', hj, hne, hprev⟩ :=
              hi.original g (List.mem_of_getElem? hg) f (hre ▸ ho)
            rw [hre] at hne
            rw [hkd] at he
            simp only [List.cons.injEq, Semantics.Fact.mk.injEq, Term.app.injEq, true_and, and_true] at he
            obtain ⟨rfl, rfl, rfl⟩ := he
            exact ⟨old, j, g₀, hb', hj, hne, hprev⟩
          · exact ⟨θ y, i, g, hb y (by simp [ruleVars, hp, kdFact, Term.vars_app, Term.vars_var]), hg, hre, hkd⟩
        obtain ⟨old, j, a, hbo, hj, hne, hprev⟩ := horig
        let θ' : GSubst FN PN := fun v => if y = v then old else θ v
        have hx : θ' x = θ x := ite_eq_right hyx
        have hz : θ' z = θ z := ite_eq_right hyz
        have hw : θ' w = θ w := ite_eq_right hyw
        refine ⟨θ', j, ?_, ⟨a, hj, ?_⟩, ?_, ?_, ?_, ?_⟩
        · intro v hv
          unfold θ'
          split
          · exact hbo
          · exact hb v hv
        · simpa [Term.inst_app, Term.inst_var, cn_app_free hac hcomm, θ', c, hyx, hyz] using hprev
        · intro u hu
          cases List.mem_singleton.1 hu
          simp [Term.inst_var, hw]
        · simp [Term.inst_app, Term.inst_var, hx, hw, hz]
        · intro k hk
          change overwrite sig r.ref = some k at hk
          rw [ho] at hk; cases hk
          refine ⟨c (θ x), c (θ w), c (θ z), old, j, a, ?_, hbo, hj, hne, hprev⟩
          simp [NRule.instC, hc, kdFact, Semantics.Fact.instC, Term.inst_app, Term.inst_var,
            cn_app_free hac hcomm, c, hx, hw, hz]
        · intro b hbb
          rw [hj] at hbb
          cases hbb
          simp [overwriteEdge, NRule.instC, hne]
      · cases hu
    · cases hu

theorem OverwriteInv.add_destr {ND : NDSpec} {T : Theory} (hi : OverwriteInv T.sig dg)
    (hn : dg.NormalCore ND T) (ok : NodeOk ND T dg g src)
    {i : Nat} (hready : Prepared T.sig dg g i)
    (hsrc : src[0]? = some (i, 0))
    (hku : ∀ v, ∀ c : Nat × Nat, src[v+1]? = some c →
      ∃ m, dg.conc c = some ⟨"KU", true, [m]⟩) :
    OverwriteInv T.sig (addNode dg g src) := by
  apply hi.add hn ok hready.1
  intro v c h a ha
  cases v with
  | zero =>
    rw [hsrc] at h
    cases h
    exact hready.2 a ha
  | succ v =>
    by_cases he : a.ref = g.ref
    · cases ho : overwrite T.sig g.ref with
      | none => simp [overwriteEdge, ho]
      | some f =>
        obtain ⟨x, y, z, old, j, g₀, hc, _⟩ := hi.original a (List.mem_of_getElem? ha) f (he ▸ ho)
        obtain ⟨m, hm⟩ := hku v c h
        simp [DGraph.conc, ha, hc] at hm
        have hbad := List.mem_of_getElem? hm
        simp at hbad
    · simp [overwriteEdge, he]

end Tamarin.Cert.NormalForm
