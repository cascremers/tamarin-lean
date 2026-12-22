/-
  The steps on the membership disjunction of a loose union hop (`unionLooseCase`,
  `Cert/UnionChain.lean`).

  The loose case of a message-variable component `z` of a union chain adds the node
  `j : KD(s) --> KD(e)` of `_union` and the disjunction `elemAltsT z e` ("`e` is an element of
  `z`"). Substitutions and renamings change the left sides of the disjunction and the node's
  conclusion alike, so the system keeps `j : … --> KD(u)` and `elemAltsT t u`.

  * `elemSplitStep` (Tamarin's second union step on a reopened chain, and the case where `t`
    became a term that is no union): `comps` is the flattening of `t` up to order; one case
    per component `ti`: for a message variable, the disjunction `elemAltsT ti u`; otherwise
    the unifiers of `u` with `ti`. Complete: `u`'s value is an element of `t`'s
    (`mem_of_elemAltsT`, with `DGraph.UnionElem` on the node `j`), so of a component's
    (`mem_unfoldAC_cn_foldAC`), which is that element if it is no message variable
    (`notBin_cn_inst`).
  * `elemKdKuOrderStep` (Tamarin's N6 on the hop): with the action `KU(t)` at `k`, the node
    `j` comes before `k`: `KD(u)` before `KU(u)` (`kdBeforeKu`), and `KU(u)` no later than
    `KU(t)` (`kuCtor`, for an element of a union).
-/
import TamarinCertCore.UnionChain

namespace Tamarin.Cert

open Tamarin.Semantics

set_option autoImplicit false
set_option linter.unusedSimpArgs false

/-! ## The steps -/

/-- The terms `(t, u)` of a membership disjunction `elemAltsT t u`. -/
def elemOf : List Alt → Option (TheoryTerm × TheoryTerm)
  | [[(t, _), (u, _)], _] => some (t, u)
  | _ => none

/-- The membership disjunction `id` of the hop `j`: the disjunction is `elemAltsT t u` and the
    system has the node `j` of `_union` with the conclusion `KD(u)`. -/
def elemDisj (Γ : System) (j : TimepointVar) (id : Nat) : Option (Disj × TheoryTerm × TheoryTerm) :=
  match Γ.disjs.find? (·.id == id) with
  | some D =>
    match elemOf D.alts with
    | some (t, u) =>
      if D.alts == elemAltsT t u && Γ.nodes.any (fun n => n.id == j &&
          n.ref == .destr "_union" && n.conclusions == [kdFact u]) then some (D, t, u) else none
    | none => none
  | none => none

/-- A component of an element split: no application of the union. -/
def elemCompOk : TheoryTerm → Bool
  | .app f _ => f != "union"
  | _ => true

/-- The case of the component `ti` of an element split: for a message variable, the
    membership in it; otherwise the unifiers of the element with it. -/
def elemSplitCase (U : Unifier) (Γ : System) (D : Disj) (id : Nat) (u : TheoryTerm) :
    TheoryTerm → Option (List System)
  | .var z =>
    if z.sort = .msg then some [(Γ.eraseDisj D).addDisjs [⟨id, elemAltsT (.var z) u⟩]]
    else unifyIn U (Γ.eraseDisj D) ⟨"=", false, [u]⟩ ⟨"=", false, [.var z]⟩
  | ti => unifyIn U (Γ.eraseDisj D) ⟨"=", false, [u]⟩ ⟨"=", false, [ti]⟩

/-- **Split the membership `u ∈ t` of the hop `j`** (disjunction `id`) over the components
    `comps` of `t` (its flattening up to order): one case per component (`elemSplitCase`).
    `co` is `ND.ctorOnly T.sig`, given by the step. -/
def elemSplitStep (U : Unifier) (T : Theory) (co : List FunctionSymbolName) (j : TimepointVar)
    (id : Nat) (comps : List TheoryTerm) (Γ : System) : Option (List System) :=
  match elemDisj Γ j id with
  | some (D, t, u) =>
    if "union" ∈ co ∧ "union" ∈ (sigSyms T.sig).ac ∧
        permBy (Term.eqv (sigSyms T.sig)) comps (Term.flatN "union" eqvDepth t) = true ∧
        (∀ ti ∈ comps, elemCompOk ti = true) then
      (comps.mapM (elemSplitCase U Γ D id u)).map List.flatten
    else none
  | none => none

/-- **The hop `j` comes before the action `KU(t)` at `k`**, for the membership `u ∈ t` of the
    hop (disjunction `id`): Tamarin's N6 on the hop. `ka` is `kuActsConcs ND T`, `co`
    `ND.ctorOnly T.sig`, given by the step. -/
def elemKdKuOrderStep (T : Theory) (ka : Bool) (co : List FunctionSymbolName) (j : TimepointVar)
    (id : Nat) (k : TimepointVar) (Γ : System) : Option (List System) :=
  match elemDisj Γ j id with
  | some (_, t, _) =>
    if "union" ∈ co ∧ "union" ∈ (sigSyms T.sig).ac ∧ ka = true ∧ normalTerm T Γ t = true ∧
        entails (sigSyms T.sig) Γ (.action (kuAct t) k) = true then
      some [Γ.addLess (j, k)]
    else none
  | none => none

/-! ## Completeness -/

variable {FN PN : Type} [PubConst PN] {ND : NDSpec}

/-- What a model gives of the membership disjunction of a hop: the disjunction, and the hop's
    node, which concludes `KD` of an element of the flattening of `t`'s value. -/
theorem elemDisj_sound {T : Theory} {Γ : System} {dg : DGraph FN PN} {θ : Valuation FN PN}
    {j : TimepointVar} {id : Nat} {D : Disj} {t u : TheoryTerm}
    (hM : Model ND T Γ dg θ) (hco : "union" ∈ ND.ctorOnly T.sig) (hac : "union" ∈ (sigSyms T.sig).ac)
    (h : elemDisj Γ j id = some (D, t, u)) :
    D ∈ Γ.disjs ∧ D.alts = elemAltsT t u ∧ ∃ kj, AtNode θ j kj ∧
      dg.kdConc kj (cn (sigSyms T.sig) (u.inst θ.msg)) ∧
      cn (sigSyms T.sig) (u.inst θ.msg) ∈ unfoldAC "union" (cn (sigSyms T.sig) (t.inst θ.msg)) := by
  have hax := sigAxioms T.sig
  unfold elemDisj at h
  split at h
  · rename_i D' hfind
    split at h
    · rename_i t' u' _
      split at h
      · rename_i hc
        cases h
        have hD : D ∈ Γ.disjs := List.mem_of_find?_eq_some hfind
        simp only [Bool.and_eq_true, beq_iff_eq, List.any_eq_true] at hc
        obtain ⟨halts, n, hn, ⟨hid, href⟩, hcs⟩ := hc
        obtain ⟨kj, hkj, hg⟩ := hM.holds.nodes n hn
        rw [hid] at hkj
        have hgc : (n.inst (sigSyms T.sig) θ.msg).conclusions =
            [⟨"KD", true, [cn (sigSyms T.sig) (u.inst θ.msg)]⟩] := by
          simp [Node.inst, hcs, kdFact, Semantics.Fact.instC]
        have hne := ND.unionElem T.sig dg hco hM.normal.cond _ (List.mem_of_getElem? hg)
          (by simpa [Node.inst] using href) _ hgc
        refine ⟨hD, halts, kj, hkj, ⟨_, hg, hgc⟩, mem_of_elemAltsT hac (fun x y he =>
          hne x y ((eqE_cn hax _).symm.trans he)) ?_⟩
        obtain ⟨A, hA, hh⟩ := hM.holds.disjs D hD
        exact ⟨A, halts ▸ hA, hh⟩
      · cases h
    · cases h
  · cases h

/-- **`KD` of an element of a union comes before `KU` of the union** in a normal graph
    (`kdBeforeKu`, and `kuCtor` for a union with more elements). -/
theorem kd_elem_before_ku {T : Theory} {dg : DGraph FN PN} (hN : dg.NormalMod ND T)
    (hco : "union" ∈ ND.ctorOnly T.sig) (hac : "union" ∈ (sigSyms T.sig).ac)
    {kj l : Nat} {X m : Msg FN PN} (hkd : dg.kdConc kj X) (hXc : cn (sigSyms T.sig) X = X)
    (hku : dg.kuConc l m) (hX : X ∈ unfoldAC "union" m) : kj < l := by
  have hax := sigAxioms T.sig
  by_cases hnb : NotBin "union" m
  · rw [unfoldAC_of_notBin hnb, List.mem_singleton] at hX
    subst hX
    exact hN.kdBeforeKu _ _ _ hkd hku
  obtain ⟨a, b, hab⟩ : ∃ a b, m = .app "union" [a, b] :=
    Classical.byContradiction fun hc => hnb (fun a b he => hc ⟨a, b, he⟩)
  have hlen : 2 ≤ (unfoldAC "union" m).length := by
    rw [hab, unfoldAC_bin, List.length_append]
    have := List.length_pos_iff.2 (unfoldAC_ne_nil "union" a)
    have := List.length_pos_iff.2 (unfoldAC_ne_nil "union" b)
    omega
  obtain ⟨l1, l2, hl12⟩ := List.append_of_mem hX
  have hperm : (unfoldAC "union" m).Perm (X :: (l1 ++ l2)) := hl12 ▸ List.perm_middle
  have hrest : l1 ++ l2 ≠ [] := by
    intro he
    have := hperm.length_eq
    rw [he] at this
    simp only [List.length_cons, List.length_nil] at this
    omega
  obtain ⟨y0, rest, hyr⟩ := List.exists_cons_of_ne_nil hrest
  have he : Semantics.EqE T.sig.acEquations m (.app "union" [X, foldAC "union" (y0 :: rest)]) := by
    refine .trans (.symm (foldAC_unfoldAC hax hac _)) ?_
    rw [← foldAC_two]
    exact foldAC_perm hax hac (hyr ▸ hperm)
  obtain ⟨i, hil, hi⟩ := (hN.kuCtor l _ hku "union" hco _ he).2 _ (List.mem_cons_self ..)
  rw [hXc] at hi
  have := hN.kdBeforeKu _ _ _ hkd hi
  omega

theorem elemSplitStep_complete {T : Theory} {U : Unifier} {co : List FunctionSymbolName}
    {j : TimepointVar} {id : Nat} {comps : List TheoryTerm} {Γ : System} {Γs : List System}
    (hfr : EqFacts FN PN T.sig) (hU : U.Sound FN PN T.sig) (hco : co = ND.ctorOnly T.sig)
    (h : elemSplitStep U T co j id comps Γ = some Γs) : Complete FN PN ND T Γ Γs := by
  subst hco
  intro dg θ hM
  have hax := sigAxioms T.sig
  unfold elemSplitStep at h
  split at h
  · rename_i D t u hed
    split at h
    · rename_i hc
      obtain ⟨hco, hac, hperm, hcomps⟩ := hc
      obtain ⟨hD, -, kj, -, -, hmem⟩ := elemDisj_sound hM hco hac hed
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨ls, hls, rfl⟩ := h
      have hM0 : Model ND T (Γ.eraseDisj D) dg θ :=
        { hM with holds := System.holds_eraseDisj hM.holds }
      -- the element is an element of a component
      have hcne : comps ≠ [] := by
        intro he; subst he
        have := permBy_length hperm
        exact Term.flatN_ne_nil _ _ _ (List.length_eq_zero_iff.1 this.symm)
      have hfold : Semantics.EqE T.sig.acEquations
          (foldAC "union" (comps.map (·.inst θ.msg))) (t.inst θ.msg) :=
        .trans (permBy_fold hax hac θ.msg (fun a b h => Term.eqv_sound hax θ.msg h) hperm)
          (Term.eqE_flatN hax hac θ.msg eqvDepth t)
      rw [← cn_eq_of_eqE hax hfold] at hmem
      obtain ⟨t', ht', hXt⟩ := mem_unfoldAC_cn_foldAC hac _ (by simpa using hcne) _ hmem
      obtain ⟨ti, hti, rfl⟩ := List.mem_map.1 ht'
      obtain ⟨cs, hcs, hcase⟩ := mapM_some_mem hls ti hti
      have hin : ∀ Γ' ∈ cs, Γ' ∈ ls.flatten := fun Γ' h' => List.mem_flatten.2 ⟨cs, hcs, h'⟩
      -- the case of a component that is no message variable
      have hexact : NotBin "union" (cn (sigSyms T.sig) (ti.inst θ.msg)) →
          unifyIn U (Γ.eraseDisj D) ⟨"=", false, [u]⟩ ⟨"=", false, [ti]⟩ = some cs →
          ∃ Γ' ∈ ls.flatten, ∃ θ' : Valuation FN PN, Model ND T Γ' dg θ' ∧
            Γ'.iface.val (sigSyms T.sig) θ' = Γ.iface.val (sigSyms T.sig) θ := by
        intro hnb hun
        rw [unfoldAC_of_notBin hnb, List.mem_singleton] at hXt
        have hfe : (⟨"=", false, [u]⟩ : Semantics.Fact TheoryTerm).instC (sigSyms T.sig) θ.msg =
            (⟨"=", false, [ti]⟩ : Semantics.Fact TheoryTerm).instC (sigSyms T.sig) θ.msg := by
          simp [Semantics.Fact.instC, hXt]
        obtain ⟨Γ', hΓ', θ', hM', -, hι⟩ := unifyIn_sound hM0 hU hfe hun
        exact ⟨Γ', hin Γ' hΓ', θ', hM', hι⟩
      have hcti := hcomps ti hti
      match ti, hcti, hcase, hXt, hexact with
      | .var z, _, hcase, hXt, hexact =>
        simp only [elemSplitCase] at hcase
        split at hcase
        · rename_i hzs
          cases hcase
          have hzb : (θ.msg z).Built T.sig := by
            have := hM.sorts z; rw [hzs] at this; exact this
          have hA := elemAltsT_holds (t := .var z) (u := u) hac hM.sorts (hM.nf z) (hfr.cnBuilt _ hzb) hXt
          exact ⟨_, hin _ (List.mem_singleton_self _), θ,
            Model.addDisjs hM0 (fun d hd => by rw [List.mem_singleton.1 hd]; exact hA), rfl⟩
        · rename_i hzs
          exact hexact (notBin_cn_inst hM.sorts (fun z' h' => by cases h'; exact hzs) (by simp))
            hcase
      | .app f args, hcti, hcase, _, hexact =>
        simp only [elemCompOk, bne_iff_ne, ne_eq] at hcti
        exact hexact (notBin_cn_inst hM.sorts (by simp) (fun f' a' h' => by cases h'; exact hcti))
          hcase
      | .pub q, _, hcase, _, hexact =>
        exact hexact (notBin_cn_inst hM.sorts (by simp) (by simp)) hcase
      | .fresh e, _, _, _, _ => exact e.elim
    · cases h
  · cases h

theorem elemKdKuOrderStep_complete {T : Theory} {ka : Bool} {co : List FunctionSymbolName}
    {j : TimepointVar} {id : Nat} {k : TimepointVar} {Γ : System} {Γs : List System}
    (hfr : EqFacts FN PN T.sig) (hka : ka = kuActsConcs ND T) (hco : co = ND.ctorOnly T.sig)
    (h : elemKdKuOrderStep T ka co j id k Γ = some Γs) : Complete FN PN ND T Γ Γs := by
  subst hka hco
  intro dg θ hM
  have hax := sigAxioms T.sig
  unfold elemKdKuOrderStep at h
  split at h
  · rename_i D t u hed
    split at h
    · rename_i hc
      obtain ⟨hco, hac, hka, htok, hent⟩ := hc
      cases h
      obtain ⟨-, -, kj, hkj, hkd, hmem⟩ := elemDisj_sound hM hco hac hed
      obtain ⟨l, hl, hku⟩ := ku_witness_sat hM hfr hka htok (entails_sound hM hent)
      have hlt := kd_elem_before_ku hM.normal hco hac hkd (cn_idem hax _) hku hmem
      exact ⟨_, List.mem_singleton_self _, θ,
        { hM with holds := System.holds_addLess hM.holds (atNode_lt hkj hl hlt) }, rfl⟩
    · cases h
  · cases h

end Tamarin.Cert
