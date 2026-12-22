import TamarinCertCore.NormalForm.Ctor

/-! Checking the order of KU conclusions in a proposed graph. Each node of
a flattened AC application needs at most one check per operand. Transitivity
then covers every proper regrouping, including repeated operands. -/
namespace Tamarin.Cert.NormalForm

open Tamarin.Semantics

variable {FN PN : Type} [DecidableEq FN] [DecidableEq PN]

/-- Remove one occurrence at a time. A single operand has no predecessor
    under this operation, even if it is a constructor of a different kind. -/
def acPredecessors (f : FunctionSymbolName) (m : Msg FN PN) : List (Msg FN PN) :=
  let xs := unfoldAC f m
  if xs.length < 2 then [] else xs.map fun x => foldAC f (xs.erase x)

omit [DecidableEq FN] [DecidableEq PN] in
private theorem regroup {S : ACSyms} {AC : List Equation} (h : ACAxioms S AC)
    {f : FunctionSymbolName} (hf : f ∈ S.ac) {m : Msg FN PN} {a b : List (Msg FN PN)}
    (ha : a ≠ []) (hb : b ≠ []) (hp : (a ++ b).Perm (unfoldAC f m)) :
    Semantics.EqE AC m (.app f [foldAC f a, foldAC f b]) :=
  .symm (.trans (.symm (foldAC_append h hf ha hb))
    (.trans (foldAC_perm h hf hp) (foldAC_unfoldAC h hf m)))

/-- For any graph of canonical messages, checking the immediate predecessors
    at every KU node is equivalent to enforcing the order for every binary
    decomposition modulo AC. No normality or uniqueness is assumed. -/
theorem earlier_ac_iff {S : ACSyms} {AC : List Equation} (h : ACAxioms S AC)
    {f : FunctionSymbolName} (hf : f ∈ S.ac) (ku : Nat → Msg FN PN → Prop)
    (hc : ∀ j m, ku j m → cn S m = m) :
    (∀ j m, ku j m → ∀ t ∈ acPredecessors f m, ∃ i, i < j ∧ ku i (cn S t)) ↔
    (∀ j m, ku j m → ∀ x y, Semantics.EqE AC m (.app f [x, y]) → ∃ i, i < j ∧ ku i (cn S x)) := by
  constructor
  · intro prior j
    induction j using Nat.strongRecOn with
    | ind j ih =>
      intro m hm x y he
      obtain ⟨a, b, ha, hb, hp, hx, _⟩ := split_flat h hf (hc j m hm) he
      cases b with
      | nil => contradiction
      | cons z r =>
        have hl := hp.length_eq
        have hpos := List.length_pos_iff.mpr ha
        simp only [List.length_append, List.length_cons] at hl
        have hz : z ∈ unfoldAC f m := hp.subset (by simp)
        have hperm : (a ++ r).Perm ((unfoldAC f m).erase z) :=
          (List.perm_middle.symm.trans (hp.trans (List.perm_cons_erase hz))).cons_inv
        have hmem : foldAC f ((unfoldAC f m).erase z) ∈ acPredecessors f m := by
          rw [acPredecessors, ite_eq_right (by omega)]
          exact List.mem_map.mpr ⟨z, hz, rfl⟩
        obtain ⟨i, hij, hi⟩ := prior j m hm _ hmem
        rw [← cn_eq_of_eqE h (foldAC_perm h hf hperm)] at hi
        rw [hx]
        by_cases hr : r = []
        · subst r
          rw [List.append_nil] at hi
          exact ⟨i, hij, hi⟩
        · have he' : Semantics.EqE AC (cn S (foldAC f (a ++ r))) (.app f [foldAC f a, foldAC f r]) :=
            .trans (.symm (eqE_cn h _)) (foldAC_append h hf ha hr)
          obtain ⟨k, hki, hk⟩ := ih i hij _ hi _ _ he'
          exact ⟨k, Nat.lt_trans hki hij, hk⟩
  · intro allParts j m hm t ht
    simp only [acPredecessors] at ht
    split at ht
    · contradiction
    · rename_i hlen
      obtain ⟨z, hz, rfl⟩ := List.mem_map.mp ht
      have hp : (((unfoldAC f m).erase z) ++ [z]).Perm (unfoldAC f m) :=
        List.perm_append_comm.trans (List.perm_cons_erase hz).symm
      have hn : (unfoldAC f m).erase z ≠ [] := by
        have := List.length_erase_of_mem hz
        exact List.length_pos_iff.mp (by omega)
      exact allParts j m hm _ _ (regroup h hf hn (by simp) hp)

/-- The index is an untrusted hint. Check both the suggested position
    and the actual conclusion there. Flattening preserves multiplicity. -/
def checkACOrder (f : FunctionSymbolName) (dg : DGraph FN PN)
    (index : Msg FN PN → Option Nat) : Bool :=
  let nodes := dg.nodes.toArray
  dg.nodes.zipIdx.all fun (g, j) =>
    match g.conclusions with
    | [⟨"KU", true, [m]⟩] =>
      (acPredecessors f m).all fun t => Id.run do
        let some i := index t | return false
        if i ≥ j then return false
        let some g' := nodes[i]? | return false
        let [⟨"KU", true, [u]⟩] := g'.conclusions | return false
        return decide ((unfoldAC f t).Perm (unfoldAC f u))
    | _ => true

/-- The order part of `kuCtor` for every binary AC split. The premise
    only requires a valid dependency graph, before imposing normal form. -/
theorem checkACOrder_sound [PubConst PN] {ND : NDSpec} {T : Theory}
    {dg : DGraph FN PN} (hd : dg.IsDGMod ND T) {f : FunctionSymbolName}
    (hf : f ∈ (sigSyms T.sig).ac) {index : Msg FN PN → Option Nat}
    (h : checkACOrder f dg index) :
    ∀ j m, dg.kuConc j m → ∀ x y, Semantics.EqE T.sig.acEquations m (.app f [x, y]) →
      ∀ a ∈ [x, y], ∃ i, i < j ∧ dg.kuConc i (cn (sigSyms T.sig) a) := by
  have hc : ∀ i t, dg.kuConc i t → cn (sigSyms T.sig) t = t := by
    rintro i t ⟨g, hg, he⟩
    exact cn_of_node hd (List.mem_of_getElem? hg) (fa := ⟨"KU", true, [t]⟩) (by simp [he]) (by simp)
  suffices prior : ∀ j m, dg.kuConc j m → ∀ t ∈ acPredecessors f m,
      ∃ i, i < j ∧ dg.kuConc i (cn (sigSyms T.sig) t) by
    have ax := sigAxioms T.sig
    have both := (earlier_ac_iff ax hf dg.kuConc hc).mp prior
    intro j m hm x y he a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · exact both j m hm _ _ he
    · exact both j m hm _ _ (.trans he (ax.eqE_comm (.inl hf) _ _))
  rintro j m ⟨g, hg, he⟩ t ht
  have hj := List.all_eq_true.mp h (g, j) (List.mem_zipIdx_iff_getElem?.mpr hg)
  simp only [he] at hj
  have hk := List.all_eq_true.mp hj t ht
  simp only [Id.run, pure, List.getElem?_toArray] at hk
  split at hk <;> try contradiction
  rename_i i _
  split at hk <;> try contradiction
  rename_i hij
  split at hk <;> try contradiction
  rename_i g' hg'
  split at hk <;> try contradiction
  rename_i u hu
  have hku : dg.kuConc i u := ⟨g', hg', hu⟩
  have hp := of_decide_eq_true hk
  have hax := sigAxioms T.sig
  refine ⟨i, by omega, ?_⟩
  rw [← cn_foldAC_perm hax hf (List.Perm.refl (unfoldAC f t)),
      cn_foldAC_perm hax hf hp, hc _ _ hku]
  exact hku

end Tamarin.Cert.NormalForm
