/-
  Renaming and ordering atoms.

  * `renameStep`: rename variables of the whole system, as Tamarin does after every proof
    step (`renamePrecise` in `execProofMethod`). The renaming must be injective on the
    system's variables and capture no bound variable; the model's values move to the new
    names (`System.holds_renameSys`, the substitution lemma for whole systems).
  * `lessAtomStep`: an ordering atom `#i < #j` among the formulas becomes an ordering
    constraint, which paths of orderings use.
  * `neqSplitStep`: `¬(#i = #j)` becomes `#i < #j ∨ #j < #i` (Tamarin's `S_{¬,≐}` for
    timepoints); `negLessStep`: `¬(#i < #j)` becomes `#i = #j ∨ #j < #i`.
-/
import TamarinCertCore.FreshOrder
import Std.Data.HashSet.Lemmas

namespace Tamarin.Cert

open Tamarin.Semantics

set_option linter.unusedSimpArgs false

variable {FN PN : Type} [PubConst PN] {ND : NDSpec}

/-! ## Substitution in whole systems, semantically -/

theorem Node.inst_comp (S : ACSyms) (θ : Semantics.GSubst FN PN) (s : Var → TheoryTerm) (n : Node) :
    (n.substF s).inst S θ = n.inst S (fun z => (s z).inst θ) := by
  simp only [Node.substF, Node.inst, List.map_map]
  congr 1 <;> exact List.map_congr_left (fun fa _ => by simp [Fact.instC_comp])

theorem System.mem_varsM_of_node {Γ : System} {n : Node} (hn : n ∈ Γ.nodes) {z : Var}
    (hz : z ∈ n.varsM) : z ∈ Γ.varsM := by
  simp only [System.varsM, List.mem_append, List.mem_flatMap]
  exact .inl (.inl (.inl ⟨n, hn, hz⟩))

/-- A substitution restricted to the free variables of a formula. -/
def restrictM (s : Var → TheoryTerm) (φ : Formula) (z : Var) : TheoryTerm := if z ∈ φ.freeM then s z else .var z

/-- A renaming of timepoints restricted to the free ones of a formula. -/
def restrictT (r : TimepointVar → TimepointVar) (φ : Formula) (t : TimepointVar) : TimepointVar :=
  if t ∈ φ.freeT then r t else t

/-- Rename a system: nodes, edges, chains and orderings by `s` and `r`, each formula by
    their restriction to its free variables (so that the binders of a formula that does
    not contain a renamed variable do not matter). -/
def System.renameSys (s : Var → TheoryTerm) (r : TimepointVar → TimepointVar) (Γ : System) : System where
  nodes := Γ.nodes.map (fun n => Node.substT r (n.substF s))
  edges := Γ.edges.map (renPos r)
  chains := Γ.chains.map (renPos r)
  less := Γ.less.map (fun p => (r p.1, r p.2))
  formulas := Γ.formulas.map (fun g =>
    (g.substF (restrictM s g.toFormula)).substT (restrictT r g.toFormula))
  disjs := Γ.disjs.map (Disj.substL s)
  iface := (Γ.iface.substF s).substT r

theorem System.holds_renameSys {sig : Signature} {dg : DGraph FN PN} {θ θ' : Valuation FN PN}
    {s : Var → TheoryTerm} {r : TimepointVar → TimepointVar} {Γ : System}
    (hm : ∀ z ∈ Γ.varsM, (s z).inst θ'.msg = θ.msg z)
    (ht : ∀ t ∈ Γ.varsT, θ'.time (r t) = θ.time t)
    (hc : ∀ g ∈ Γ.formulas, NoCap (restrictM s g.toFormula) g.toFormula ∧
      NoCapT (restrictT r g.toFormula) g.toFormula)
    (hΓ : Γ.Holds dg sig θ) : (Γ.renameSys s r).Holds dg sig θ' := by
  refine { nodes := ?_, edges := ?_, chains := ?_, less := ?_, formulas := ?_, disjs := ?_ }
  rotate_right
  · intro D hD
    obtain ⟨D', hD', rfl⟩ := List.mem_map.1 hD
    refine Disj.holds_substL (fun A hA p hp => ?_) (hΓ.disjs D' hD')
    rw [Term.inst_comp]
    exact Term.inst_congr_vars p.1 (fun x hx => hm x (System.mem_varsM_disj hD' hA hp hx))
  · intro n hn
    simp only [System.renameSys, List.mem_map] at hn
    obtain ⟨n', hn', rfl⟩ := hn
    obtain ⟨k, hk, hg⟩ := hΓ.nodes n' hn'
    refine ⟨k, ?_, ?_⟩
    · simp only [Node.substT, Node.substF, AtNode] at hk ⊢
      rw [ht _ (System.mem_varsT_node hn')]; exact hk
    · rw [hg]
      congr 1
      show n'.inst (sigSyms sig) θ.msg = (n'.substF s).inst (sigSyms sig) θ'.msg
      rw [Node.inst_comp]
      exact (Node.inst_congr_vars n' (fun z hz => hm z (System.mem_varsM_of_node hn' hz))).symm
  · intro e he
    obtain ⟨e', he', rfl⟩ := List.mem_map.1 he
    obtain ⟨k, l, hk, hl, hd⟩ := hΓ.edges e' he'
    have hv := System.mem_varsT_edge (Γ := Γ) he'
    refine ⟨k, l, ?_, ?_, hd⟩
    · simp only [AtNode, renPos] at hk ⊢; rw [ht _ hv.1]; exact hk
    · simp only [AtNode, renPos] at hl ⊢; rw [ht _ hv.2]; exact hl
  · intro e he
    obtain ⟨e', he', rfl⟩ := List.mem_map.1 he
    obtain ⟨k, l, hk, hl, hd⟩ := hΓ.chains e' he'
    have hv := System.mem_varsT_chain (Γ := Γ) he'
    refine ⟨k, l, ?_, ?_, hd⟩
    · simp only [AtNode, renPos] at hk ⊢; rw [ht _ hv.1]; exact hk
    · simp only [AtNode, renPos] at hl ⊢; rw [ht _ hv.2]; exact hl
  · intro p hp
    obtain ⟨p', hp', rfl⟩ := List.mem_map.1 hp
    have hv := System.mem_varsT_less (Γ := Γ) hp'
    simp only
    rw [ht _ hv.1, ht _ hv.2]
    exact hΓ.less p' hp'
  · intro g hg
    simp only [System.renameSys, List.mem_map] at hg
    obtain ⟨g', hg', rfl⟩ := hg
    rw [GF.toFormula_substT, GF.toFormula_substF, Sat_comp2 _ _ _ _ _ (hc g' hg').1 (hc g' hg').2]
    refine (Sat_congr_free _ _ θ _ (fun z hz => ?_) (fun t ht' => ?_)).1 (hΓ.formulas g' hg')
    · show θ.msg z = (restrictM s g'.toFormula z).inst θ'.msg
      simp only [restrictM, hz, ↓reduceIte]
      exact (hm z (System.mem_varsM_formula hg' hz)).symm
    · show θ.time t = θ'.time (restrictT r g'.toFormula t)
      simp only [restrictT, ht', ↓reduceIte]
      exact (ht t (System.mem_varsT_formula hg' ht')).symm

/-! ## Renaming -/

-- Only a renaming to the binder can capture a variable. Test this
-- before computing the formula's free variables for a renaming pair.
/-- No formula's binder captures the new name of one of its free message variables. -/
def CapOkM (Γ : System) (pM : List (Var × Var)) : Prop :=
  ∀ g ∈ Γ.formulas, ∀ b ∈ g.toFormula.binders, ∀ p ∈ pM,
    (p.2 = b ∧ p.1 ∈ g.toFormula.freeM) → p.1 = b

/-- No formula's binder captures the new name of one of its free timepoint variables. -/
def CapOkT (Γ : System) (pT : List (TimepointVar × TimepointVar)) : Prop :=
  ∀ g ∈ Γ.formulas, ∀ b ∈ g.toFormula.tbinders, ∀ p ∈ pT,
    (p.2 = b ∧ p.1 ∈ g.toFormula.freeT) → p.1 = b

instance (Γ : System) (pM : List (Var × Var)) : Decidable (CapOkM Γ pM) := by
  unfold CapOkM; infer_instance

instance (Γ : System) (pT : List (TimepointVar × TimepointVar)) : Decidable (CapOkT Γ pT) := by
  unfold CapOkT; infer_instance

/-- The conditions for renaming: injective, keeping sorts, onto names not used otherwise,
    and capturing no free variable of a formula. -/
def RenameOk (Γ : System) (pM : List (Var × Var)) (pT : List (TimepointVar × TimepointVar)) : Prop :=
  (pM.map Prod.fst).Nodup ∧ (pM.map Prod.snd).Nodup ∧ (∀ p ∈ pM, p.1.sort = p.2.sort) ∧
  (pT.map Prod.fst).Nodup ∧ (pT.map Prod.snd).Nodup ∧
  (∀ z ∈ Γ.varsM, z ∉ pM.map Prod.fst → z ∉ pM.map Prod.snd) ∧
  (∀ t ∈ Γ.varsT, t ∉ pT.map Prod.fst → t ∉ pT.map Prod.snd) ∧
  CapOkM Γ pM ∧ CapOkT Γ pT

scoped instance : Hashable TimepointVar := ⟨fun i => hash i.name⟩

/-- Only targets outside the domain of a renaming have to be fresh. -/
private def freshTargets {α : Type} [BEq α] [Hashable α] (xs : List α) (ps : List (α × α)) : Bool :=
  let targets := Std.HashSet.ofList (ps.map Prod.snd) \ Std.HashSet.ofList (ps.map Prod.fst)
  xs.all fun x => !targets.contains x

private theorem freshTargets_iff {α : Type} [DecidableEq α] [Hashable α]
    (xs : List α) (ps : List (α × α)) :
    freshTargets xs ps = true ↔ ∀ z ∈ xs, z ∉ ps.map Prod.fst → z ∉ ps.map Prod.snd := by
  simp only [freshTargets, List.all_eq_true, Bool.not_eq_true', Std.HashSet.contains_eq_false_iff_not_mem,
    Std.HashSet.mem_diff_iff, Std.HashSet.mem_ofList, List.contains_iff_mem]
  grind

instance (Γ : System) (pM : List (Var × Var)) (pT : List (TimepointVar × TimepointVar)) :
    Decidable (RenameOk Γ pM pT) := by
  unfold RenameOk
  rw [← freshTargets_iff, ← freshTargets_iff]
  infer_instance

/-- Rename message variables (`pM`) and node variables (`pT`). -/
def renameStep (pM : List (Var × Var)) (pT : List (TimepointVar × TimepointVar)) (Γ : System) :
    Option (List System) :=
  if RenameOk Γ pM pT then some [Γ.renameSys (renM pM) (renT pT)] else none

/-- The valuation after renaming: new names take the old names' values. -/
def renVal (θ : Valuation FN PN) (pM : List (Var × Var)) (pT : List (TimepointVar × TimepointVar)) :
    Valuation FN PN :=
  ⟨fun y => match assoc y (pM.map Prod.swap) with
    | some x => θ.msg x
    | none => θ.msg y,
   fun t => match assoc t (pT.map Prod.swap) with
    | some u => θ.time u
    | none => θ.time t⟩

theorem renameStep_complete {T : Theory} {pM : List (Var × Var)} {pT : List (TimepointVar × TimepointVar)}
    {Γ : System} {Γs : List System} (h : renameStep pM pT Γ = some Γs) :
    Complete FN PN ND T Γ Γs := by
  intro dg θ hM
  unfold renameStep at h
  split at h
  · rename_i hc
    obtain ⟨hM1, hM2, hsort, hT1, hT2, hfM, hfT, hcM, hcT⟩ := hc
    cases h
    let θ' := renVal θ pM pT
    have hvM : ∀ x y, (x, y) ∈ pM → θ'.msg y = θ.msg x := by
      intro x y hxy
      show (match assoc y (pM.map Prod.swap) with | some x => θ.msg x | none => θ.msg y) = _
      rw [assoc_of_mem (by rw [map_swap_fst]; exact hM2) (mem_swap.2 hxy)]
    have hvM' : ∀ z, z ∉ pM.map Prod.snd → θ'.msg z = θ.msg z := by
      intro z hz
      show (match assoc z (pM.map Prod.swap) with | some x => θ.msg x | none => θ.msg z) = _
      rw [assoc_none_of_not_mem (by rw [map_swap_fst]; exact hz)]
    have hvT : ∀ t u, (t, u) ∈ pT → θ'.time u = θ.time t := by
      intro t u htu
      show (match assoc u (pT.map Prod.swap) with | some x => θ.time x | none => θ.time u) = _
      rw [assoc_of_mem (by rw [map_swap_fst]; exact hT2) (mem_swap.2 htu)]
    have hvT' : ∀ t, t ∉ pT.map Prod.snd → θ'.time t = θ.time t := by
      intro t ht
      show (match assoc t (pT.map Prod.swap) with | some x => θ.time x | none => θ.time t) = _
      rw [assoc_none_of_not_mem (by rw [map_swap_fst]; exact ht)]
    have hm : ∀ z ∈ Γ.varsM, (renM pM z).inst θ'.msg = θ.msg z := by
      intro z hz
      by_cases hzf : z ∈ pM.map Prod.fst
      · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hzf
        rw [renM_of_mem hM1 (show (p.1, p.2) ∈ pM from hp)]
        simp only [Term.inst_var, Term.inst_pub, Term.inst_app]
        exact hvM p.1 p.2 hp
      · rw [renM_of_not_mem hzf]
        simp only [Term.inst_var, Term.inst_pub, Term.inst_app]
        exact hvM' z (hfM z hz hzf)
    have ht : ∀ t ∈ Γ.varsT, θ'.time (renT pT t) = θ.time t := by
      intro t htΓ
      by_cases htf : t ∈ pT.map Prod.fst
      · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 htf
        rw [renT_of_mem hT1 (show (p.1, p.2) ∈ pT from hp)]
        exact hvT p.1 p.2 hp
      · rw [renT_of_not_mem htf]
        exact hvT' t (hfT t htΓ htf)
    have hc : ∀ g ∈ Γ.formulas, NoCap (restrictM (renM pM) g.toFormula) g.toFormula ∧
        NoCapT (restrictT (renT pT) g.toFormula) g.toFormula := by
      intro g hg
      refine ⟨fun b hb z hmz => ?_, fun b hb t e => ?_⟩
      · simp only [restrictM] at hmz
        split at hmz
        · rename_i hzf
          by_cases hz : z ∈ pM.map Prod.fst
          · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hz
            rw [renM_of_mem hM1 (show (p.1, p.2) ∈ pM from hp)] at hmz
            simp only [Term.vars_var, Term.vars_pub, Term.vars_app, List.mem_singleton] at hmz
            exact hcM g hg b hb p hp ⟨hmz.symm, hzf⟩
          · rw [renM_of_not_mem hz] at hmz
            simp only [Term.vars_var, Term.vars_pub, Term.vars_app, List.mem_singleton] at hmz
            exact hmz.symm
        · simp only [Term.vars_var, Term.vars_pub, Term.vars_app, List.mem_singleton] at hmz
          exact hmz.symm
      · simp only [restrictT] at e
        split at e
        · rename_i htf'
          by_cases htf : t ∈ pT.map Prod.fst
          · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 htf
            rw [renT_of_mem hT1 (show (p.1, p.2) ∈ pT from hp)] at e
            exact hcT g hg b hb p hp ⟨e, htf'⟩
          · rw [renT_of_not_mem htf] at e; exact e
        · exact e
    refine ⟨_, List.mem_singleton_self _, θ', ⟨hM.normal, hM.built, hM.admits, ?_, ?_,
      System.holds_renameSys hm ht hc hM.holds⟩,
      Iface.val_rename (fun x hx => hm x (System.mem_varsM_iface hx))
        (fun i hi => ht i (System.mem_varsT_iface hi))⟩
    · intro y
      show InDomain T.sig y.sort (match assoc y (pM.map Prod.swap) with | some x => θ.msg x | none => θ.msg y)
      split
      · rename_i x hx
        rw [← hsort _ (mem_swap.1 (assoc_mem hx))]
        exact hM.sorts x
      · exact hM.sorts y
    · intro y
      show IrreducibleMod _ _ (match assoc y (pM.map Prod.swap) with | some x => θ.msg x | none => θ.msg y)
      split
      · exact hM.nf _
      · exact hM.nf y
  · cases h

/-! ## Ordering atoms -/

/-- An ordering atom among the formulas becomes an ordering constraint. -/
def lessAtomStep (i j : TimepointVar) (Γ : System) : Option (List System) :=
  if GF.ato (.less i j) ∈ Γ.formulas then
    some [(Γ.eraseFormula (.ato (.less i j))).addLess (i, j)]
  else none

theorem lessAtomStep_complete {T : Theory} {i j : TimepointVar} {Γ : System} {Γs : List System}
    (h : lessAtomStep i j Γ = some Γs) : Complete FN PN ND T Γ Γs := by
  intro dg θ hM
  unfold lessAtomStep at h
  split at h
  · rename_i hm
    cases h
    have hs := hM.holds.formulas _ hm
    simp only [GF.toFormula, GAtom.toFormula, Sat] at hs
    exact ⟨_, List.mem_singleton_self _, θ,
      { hM with holds := System.holds_addLess (System.holds_eraseFormula hM.holds) hs }, rfl⟩
  · cases h

/-- `¬(#i = #j)` becomes `#i < #j ∨ #j < #i`. -/
def neqSplitStep (i j : TimepointVar) (Γ : System) : Option (List System) :=
  if gnotAtom (.teq i j) ∈ Γ.formulas then
    some [(Γ.eraseFormula (gnotAtom (.teq i j))).addFormulas
      [.disj [.ato (.less i j), .ato (.less j i)]]]
  else none

theorem neqSplitStep_complete {T : Theory} {i j : TimepointVar} {Γ : System} {Γs : List System}
    (h : neqSplitStep i j Γ = some Γs) : Complete FN PN ND T Γ Γs := by
  intro dg θ hM
  unfold neqSplitStep at h
  split at h
  · rename_i hm
    cases h
    have hs := (sat_gnotAtom _ θ _).1 (hM.holds.formulas _ hm)
    simp only [GAtom.toFormula, Sat] at hs
    refine ⟨_, List.mem_singleton_self _, θ,
      { hM with holds := System.holds_addFormulas (System.holds_eraseFormula hM.holds) ?_ }, rfl⟩
    intro g hg
    simp only [List.mem_singleton] at hg
    subst hg
    rw [sat_disj]
    by_cases hle : θ.time i ≤ θ.time j
    · exact ⟨.ato (.less i j), List.mem_cons_self, by
        simpa [GF.toFormula, GAtom.toFormula, Sat] using Rat.lt_of_le_of_ne hle hs⟩
    · exact ⟨.ato (.less j i), List.mem_cons_of_mem _ List.mem_cons_self, by
        simpa [GF.toFormula, GAtom.toFormula, Sat] using Rat.not_le.1 hle⟩
  · cases h

/-- `¬(#i < #j)` becomes `#i = #j ∨ #j < #i` (Tamarin's `S_{¬,⋖}`). -/
def negLessStep (i j : TimepointVar) (Γ : System) : Option (List System) :=
  if gnotAtom (.less i j) ∈ Γ.formulas then
    some [(Γ.eraseFormula (gnotAtom (.less i j))).addFormulas
      [.disj [.ato (.teq i j), .ato (.less j i)]]]
  else none

theorem negLessStep_complete {T : Theory} {i j : TimepointVar} {Γ : System} {Γs : List System}
    (h : negLessStep i j Γ = some Γs) : Complete FN PN ND T Γ Γs := by
  intro dg θ hM
  unfold negLessStep at h
  split at h
  · rename_i hm
    cases h
    have hs := (sat_gnotAtom _ θ _).1 (hM.holds.formulas _ hm)
    simp only [GAtom.toFormula, Sat] at hs
    refine ⟨_, List.mem_singleton_self _, θ,
      { hM with holds := System.holds_addFormulas (System.holds_eraseFormula hM.holds) ?_ }, rfl⟩
    intro g hg
    simp only [List.mem_singleton] at hg
    subst hg
    rw [sat_disj]
    have hle : θ.time j ≤ θ.time i := Rat.not_lt.1 hs
    by_cases heq : θ.time i = θ.time j
    · exact ⟨.ato (.teq i j), List.mem_cons_self, by
        simpa [GF.toFormula, GAtom.toFormula, Sat] using heq⟩
    · exact ⟨.ato (.less j i), List.mem_cons_of_mem _ List.mem_cons_self, by
        simpa [GF.toFormula, GAtom.toFormula, Sat] using
          Rat.lt_of_le_of_ne hle (fun e => heq e.symm)⟩
  · cases h

end Tamarin.Cert
