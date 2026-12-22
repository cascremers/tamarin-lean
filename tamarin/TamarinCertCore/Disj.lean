/-
  The steps for pending disjunctions of substitutions (`System.disjs`, `Alt.Holds`), which a
  system gets with a node that stands for several rules at once (`RuleCase.abs`,
  `Cert/NodeSteps.lean`).

  Tamarin's equation store keeps the variants of a rule instance as a disjunction of
  substitutions and simplifies it as the proof goes on: an alternative that no longer unifies
  is dropped, a sole alternative is applied.

  * `disjSplitStep`: the case split over a disjunction. Each picked alternative is unified
    with the system (its left sides with its right sides, under names for its variables) and
    gives the systems of the unifiers; the alternatives not picked stay pending, as the
    disjunction restricted to each of the given groups of them and, in one more case, to
    those in no group (a restriction without alternatives gives no case). Picking an
    alternative that does not unify drops it; picking the last one applies it; groups
    partition the disjunction without applying any alternative.
  * `disjExpandStep`: an alternative replaced by its unifiers (Tamarin's store keeps an
    alternative's equations solved, one alternative per unifier: `simp_apply`). The renamed
    equations of the alternative are unified, keeping the system variables of its left sides;
    each unifier `σ` gives the alternative of the pairs `(x, σ x)`, whose variables on the
    right are its locals. An empty answer drops the alternative; the unifier's `none` fails
    the step. The model's valuation stays (`disjExpandStep_complete`).
-/
import TamarinCertCore.NodeSteps

namespace Tamarin.Cert

open Tamarin.Semantics

set_option linter.unusedSimpArgs false

/-- An alternative picked by a split: its index and names for its variables. -/
structure AltPick where
  k : Nat
  ren : List (Var × Var)
  deriving Repr

/-- The variables of an alternative's right sides. -/
def Alt.locals (A : Alt) : List Var := A.flatMap (·.2.vars)

/-- Names for the variables `vs` of an alternative: exactly them, injectively, keeping
    sorts, to names fresh in the system. -/
def RenOkV (Γ : System) (vs : List Var) (ren : List (Var × Var)) : Prop :=
  (∀ x ∈ vs, x ∈ ren.map Prod.fst) ∧ (∀ p ∈ ren, p.1 ∈ vs) ∧
  (ren.map Prod.fst).Nodup ∧ (ren.map Prod.snd).Nodup ∧
  (∀ p ∈ ren, p.1.sort = p.2.sort) ∧ (∀ p ∈ ren, p.2 ∉ Γ.varsM)

instance (Γ : System) (vs : List Var) (ren : List (Var × Var)) : Decidable (RenOkV Γ vs ren) :=
  decidable_of_iff (RenOkIn Γ.varsM vs ren) Iff.rfl

def System.eraseDisj (Γ : System) (D : Disj) : System := { Γ with disjs := Γ.disjs.erase D }

/-- A disjunction found in the store often shares the entire list of alternatives
    with its entry. Distinct objects still require structural equality. -/
private def System.eraseShared (Γ : System) (D : Disj) : System :=
  { Γ with disjs := Γ.disjs.eraseP fun d =>
    withPtrEq d D (fun _ => d == D) (by intro h; simp [h]) }
@[csimp] private theorem System.eraseDisj_eq : System.eraseDisj = System.eraseShared := by
  funext Γ D
  simp only [System.eraseDisj, System.eraseShared, withPtrEq]
  rw [List.erase_eq_eraseP']

/-- Check the local names against the original system, then unify in the
system without the disjunction. Both inputs are shared across the split. -/
def unifyAltWith {α : Type} (emit : System → Subst → α) (U : Unifier)
    (vars : List Var) (rest : System) (A : Alt) (ren : List (Var × Var)) : Option (List α) :=
  if RenOkIn vars A.locals ren then
    unifyInWith emit U rest ⟨"=", false, A.map (·.1)⟩
      ⟨"=", false, A.map (fun p => p.2.substF (renM ren))⟩
  else none

def unifyAlt (U : Unifier) (Γ : System) (D : Disj) :=
  unifyAltWith System.applySubst U Γ.varsM (Γ.eraseDisj D)

/-- The alternatives not picked, as the restrictions of the disjunction that a split keeps:
    for each group of `groups` those whose index is in the group, then those whose index
    is in no group. -/
def restParts (alts : List Alt) (picks : List AltPick) (groups : List (List Nat)) : List (List Alt) :=
  let picked := Std.HashSet.ofList (picks.map AltPick.k)
  let rest := alts.zipIdx.filter (fun p => !picked.contains p.2)
  groups.map (fun g => (rest.filter (fun p => g.contains p.2)).map (·.1)) ++
    [(rest.filter (fun p => !(groups.any (fun g => g.contains p.2)))).map (·.1)]

/-- Split over the disjunction with number `id`: the systems of the picked alternatives, then
    for each restriction of the disjunction to alternatives not picked (`restParts`: the
    groups, and the alternatives in no group) that has an alternative, the system with that
    restriction as the disjunction. Without groups the alternatives not picked stay together
    as one disjunction. -/
def disjSplitStep (U : Unifier) (id : Nat) (picks : List AltPick) (groups : List (List Nat))
    (Γ : System) : Option (List System) :=
  match Γ.disjs.find? (fun D => D.id == id) with
  | none => none
  | some D =>
    let rest := Γ.eraseDisj D
    -- A pure grouping has no picks and needs no freshness check.
    let vars := Thunk.mk fun _ => Γ.varsM
    let alts := D.alts.toArray
    (picks.mapM (fun (pk : AltPick) =>
      match alts[pk.k]? with
      | none => none
      | some A => unifyAltWith System.applySubst U vars.get rest A pk.ren)).map (fun (ls : List (List System)) =>
        ls.flatten ++ ((restParts D.alts picks groups).filter (fun (r : List Alt) => !r.isEmpty)).map
          (fun (r : List Alt) => rest.addDisjs [⟨id, r⟩]))

variable {FN PN : Type} [PubConst PN] {ND : NDSpec}

theorem System.holds_eraseDisj {sig : Signature} {dg : DGraph FN PN} {θ : Valuation FN PN}
    {Γ : System} {D : Disj} (h : Γ.Holds dg sig θ) : (Γ.eraseDisj D).Holds dg sig θ :=
  { nodes := h.nodes, edges := h.edges, chains := h.chains, less := h.less, formulas := h.formulas
    disjs := fun d hd => h.disjs d (List.mem_of_mem_erase hd) }

/-- Give renamed locals their proposed values, preserving the valuation on
    `keep`. Only a caller changing the system valuation needs to keep all of
    its variables. -/
private theorem Model.localValuation {T : Theory} {Γ : System} {dg : DGraph FN PN}
    {θ : Valuation FN PN} (hM : Model ND T Γ dg θ) {ρ : Semantics.GSubst FN PN}
    (hρ : ρ.RespectsSorts T.sig) {keep vs : List Var} {ren : List (Var × Var)}
    (hren : RenOkIn keep vs ren)
    (hnf : ∀ y ∈ vs, IrreducibleMod T.sig.acEquations T.sig.rewriteRules (ρ y)) :
    ∃ θ' : Valuation FN PN, θ'.time = θ.time ∧ θ'.RespectsSorts T.sig ∧
      (∀ x, IrreducibleMod T.sig.acEquations T.sig.rewriteRules (θ'.msg x)) ∧
      (∀ x ∈ keep, θ'.msg x = θ.msg x) ∧ (∀ x ∈ vs, (renM ren x).inst θ'.msg = ρ x) := by
  obtain ⟨hcov, hsrc, hn1, hn2, hsort, hfresh⟩ := hren
  let θ' : Valuation FN PN :=
    ⟨fun z => match assoc z (ren.map Prod.swap) with
      | some x => ρ x
      | none => θ.msg z, θ.time⟩
  have hval : ∀ x y, (x, y) ∈ ren → θ'.msg y = ρ x := by
    intro x y hxy
    show (match assoc y (ren.map Prod.swap) with | some x => ρ x | none => θ.msg y) = _
    rw [assoc_of_mem (by rw [map_swap_fst]; exact hn2) (mem_swap.2 hxy)]
  have hold : ∀ z ∈ keep, θ'.msg z = θ.msg z := by
    intro z hz
    show (match assoc z (ren.map Prod.swap) with | some x => ρ x | none => θ.msg z) = _
    rw [assoc_none_of_not_mem (by
      rw [map_swap_fst]; intro hm
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hm
      exact hfresh p hp hz)]
  have hrv : ∀ x ∈ vs, (renM ren x).inst θ'.msg = ρ x := by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 (hcov x hx)
    rw [renM_of_mem hn1 (show (p.1, p.2) ∈ ren from hp)]
    simp only [Term.inst_var, Term.inst_pub, Term.inst_app]
    exact hval p.1 p.2 hp
  refine ⟨θ', rfl, ?_, ?_, hold, hrv⟩
  · intro z
    show InDomain T.sig z.sort (match assoc z (ren.map Prod.swap) with | some x => ρ x | none => θ.msg z)
    split
    · rename_i x hx
      have hxz := mem_swap.1 (assoc_mem hx)
      rw [← hsort _ hxz]
      exact indomain_of_gsubst hρ x
    · exact hM.sorts z
  · intro z
    show IrreducibleMod _ _ (match assoc z (ren.map Prod.swap) with | some x => ρ x | none => θ.msg z)
    split
    · rename_i x hx
      exact hnf x (hsrc _ (mem_swap.1 (assoc_mem hx)))
    · exact hM.nf z

/-- **Names for the variables of an alternative**: a model extends to them, with the values
    that make the alternative hold and the same value of the interface. -/
theorem Model.addLocals {T : Theory} {Γ : System} {dg : DGraph FN PN} {θ : Valuation FN PN}
    (hM : Model ND T Γ dg θ) {ρ : Semantics.GSubst FN PN} (hρ : ρ.RespectsSorts T.sig)
    {vs : List Var} {ren : List (Var × Var)} (hren : RenOkV Γ vs ren)
    (hnf : ∀ y ∈ vs, IrreducibleMod T.sig.acEquations T.sig.rewriteRules (ρ y)) :
    ∃ θ' : Valuation FN PN, Model ND T Γ dg θ' ∧ (∀ x ∈ Γ.varsM, θ'.msg x = θ.msg x) ∧
      (∀ x ∈ vs, (renM ren x).inst θ'.msg = ρ x) ∧
      Γ.iface.val (sigSyms T.sig) θ' = Γ.iface.val (sigSyms T.sig) θ := by
  obtain ⟨θ', ht, hs, hn, hold, hrv⟩ := hM.localValuation hρ (keep := Γ.varsM) hren hnf
  refine ⟨θ', ⟨hM.normal, hM.built, hM.admits, hs, hn, ?_⟩, hold, hrv,
    System.iface_val_congr hold (fun i _ => congrFun ht i)⟩
  exact System.holds_congr (θ := θ) (fun x hx => (hold x hx).symm)
    (fun i _ => (congrFun ht i).symm) hM.holds

/-- **Applying an alternative that holds keeps a model**, for one of the unifiers. -/
theorem unifyAlt_sound {T : Theory} {Γ : System} {dg : DGraph FN PN} {θ : Valuation FN PN}
    {U : Unifier} (hM : Model ND T Γ dg θ) (hU : U.Sound FN PN T.sig) {D : Disj} (hD : D ∈ Γ.disjs)
    {A : Alt} (hA : A ∈ D.alts) (hh : A.Holds T.sig θ.msg) {ren : List (Var × Var)} {res : List System} (h : unifyAlt U Γ D A ren = some res) :
    ∃ Γ' ∈ res, ∃ θ' : Valuation FN PN, Model ND T Γ' dg θ' ∧
      Γ'.iface.val (sigSyms T.sig) θ' = Γ.iface.val (sigSyms T.sig) θ := by
  unfold unifyAlt unifyAltWith at h
  split at h
  · rename_i hren
    obtain ⟨ρ, hρ, hnf, heq⟩ := hh
    obtain ⟨θ', hM', hold, hrv, hι⟩ := Model.addLocals hM hρ hren (fun y hy => by
      simp only [Alt.locals, List.mem_flatMap] at hy
      obtain ⟨p, hp, hy⟩ := hy
      exact hnf p hp y hy)
    have hM0 : Model ND T (Γ.eraseDisj D) dg θ' := { hM' with holds := System.holds_eraseDisj hM'.holds }
    have hfe : (⟨"=", false, A.map (·.1)⟩ : Semantics.Fact TheoryTerm).instC (sigSyms T.sig) θ'.msg =
        (⟨"=", false, A.map (fun p => p.2.substF (renM ren))⟩ : Semantics.Fact TheoryTerm).instC
          (sigSyms T.sig) θ'.msg := by
      simp only [Semantics.Fact.instC, List.map_map]
      congr 1
      refine List.map_congr_left (fun p hp => ?_)
      simp only [Function.comp_apply]
      refine cn_eq_of_eqE (sigAxioms T.sig) ?_
      have h1 : p.1.inst θ'.msg = p.1.inst θ.msg :=
        Term.inst_congr_vars p.1 (fun x hx => hold x (System.mem_varsM_disj hD hA hp hx))
      have h2 : (p.2.substF (renM ren)).inst θ'.msg = p.2.inst ρ := by
        rw [Term.inst_comp]
        exact Term.inst_congr_vars p.2 (fun y hy => hrv y (by
          simp only [Alt.locals, List.mem_flatMap]; exact ⟨p, hp, hy⟩))
      rw [h1, h2]
      exact heq p hp
    obtain ⟨Γ', hres, θ'', hM'', -, hι'⟩ := unifyIn_sound hM0 hU hfe h
    exact ⟨Γ', hres, θ'', hM'', hι'.trans hι⟩
  · cases h

theorem disjSplitStep_complete {T : Theory} {U : Unifier} {id : Nat} {picks : List AltPick}
    {groups : List (List Nat)} {Γ : System} {Γs : List System} (hU : U.Sound FN PN T.sig)
    (h : disjSplitStep U id picks groups Γ = some Γs) : Complete FN PN ND T Γ Γs := by
  intro dg θ hM
  unfold disjSplitStep at h
  split at h
  · cases h
  · rename_i D hfind
    have hD : D ∈ Γ.disjs := List.mem_of_find?_eq_some hfind
    simp only [Option.map_eq_some_iff] at h
    obtain ⟨ls, hls, rfl⟩ := h
    obtain ⟨A, hA, hh⟩ := hM.holds.disjs D hD
    obtain ⟨k, hk⟩ := index_of_mem hA
    by_cases hpk : ∃ pk ∈ picks, pk.k = k
    · obtain ⟨pk, hpk, rfl⟩ := hpk
      obtain ⟨bs, hbs, hf⟩ := mapM_some_mem hls pk hpk
      simp only [List.getElem?_toArray, hk] at hf
      obtain ⟨Γ', hΓ', θ', hM'⟩ := unifyAlt_sound hM hU hD hA hh hf
      exact ⟨Γ', List.mem_append_left _ (List.mem_flatten.2 ⟨bs, hbs, hΓ'⟩), θ', hM'⟩
    · have hrest : (A, k) ∈ D.alts.zipIdx.filter
          (fun p => !(Std.HashSet.ofList (picks.map AltPick.k)).contains p.2) := by
        refine List.mem_filter.2 ⟨List.mem_zipIdx_iff_getElem?.2 hk, ?_⟩
        simpa using hpk
      have hpart : ∃ r ∈ restParts D.alts picks groups, A ∈ r := by
        unfold restParts
        by_cases hg : ∃ g ∈ groups, g.contains k = true
        · obtain ⟨g, hg, hkg⟩ := hg
          exact ⟨_, List.mem_append_left _ (List.mem_map.2 ⟨g, hg, rfl⟩),
            List.mem_map.2 ⟨(A, k), List.mem_filter.2 ⟨hrest, hkg⟩, rfl⟩⟩
        · refine ⟨_, List.mem_append_right _ (List.mem_singleton.2 rfl),
            List.mem_map.2 ⟨(A, k), List.mem_filter.2 ⟨hrest, ?_⟩, rfl⟩⟩
          cases hany : groups.any (fun g => g.contains k) with
          | false => rfl
          | true =>
            obtain ⟨g, hg', hc⟩ := List.any_eq_true.1 hany
            exact absurd ⟨g, hg', hc⟩ hg
      obtain ⟨r, hr, hAr⟩ := hpart
      refine ⟨(Γ.eraseDisj D).addDisjs [⟨id, r⟩], List.mem_append_right _
        (List.mem_map.2 ⟨r, List.mem_filter.2 ⟨hr, ?_⟩, rfl⟩), θ, ?_⟩
      · cases r with
        | nil => cases hAr
        | cons _ _ => rfl
      · exact ⟨Model.addDisjs { hM with holds := System.holds_eraseDisj hM.holds } (fun d hd => by
          simp only [List.mem_singleton] at hd
          subst hd
          exact ⟨A, hAr, hh⟩), rfl⟩

/-! ## Expanding an alternative into its unifiers -/

set_option autoImplicit false

/-- The alternatives of the unifiers of the equations of `A` (its right sides renamed by
    `ren`, fresh names for its locals), one per unifier `σ`: the pairs `(x, σ x)` for the
    system variables `x` of its left sides, whose right sides' variables are its locals.
    The renamed locals need only avoid the left sides of this alternative:
    expansion changes no system valuation. -/
def expandAlt (U : Unifier) (A : Alt) (ren : List (Var × Var)) : Option (List Alt) :=
  let keep := (A.flatMap (·.1.vars)).eraseDups
  if RenOkIn keep A.locals ren then
    (U.run keep (A.map fun p => (p.1, p.2.substF (renM ren)))).map fun σs =>
      σs.map fun σ => keep.map fun x => (Term.var x, σ.app x)
  else none

/-- Replace the alternative `k` of the disjunction with number `id` by its unifiers
    (`expandAlt`), in its place: one system. -/
def disjExpandStep (U : Unifier) (id k : Nat) (ren : List (Var × Var)) (Γ : System) :
    Option (List System) :=
  match Γ.disjs.find? (fun D => D.id == id) with
  | none => none
  | some D =>
    match D.alts[k]? with
    | none => none
    | some A => (expandAlt U A ren).map fun As =>
        [(Γ.eraseDisj D).addDisjs [⟨id, D.alts.take k ++ As ++ D.alts.drop (k + 1)⟩]]

/-- **An alternative that holds has a unifier whose alternative holds**, under the same
    valuation of the system. -/
theorem expandAlt_sound {T : Theory} {Γ : System} {dg : DGraph FN PN} {θ : Valuation FN PN}
    {U : Unifier} (hM : Model ND T Γ dg θ) (hU : U.Sound FN PN T.sig)
    {A : Alt} (hh : A.Holds T.sig θ.msg) {ren : List (Var × Var)} {As : List Alt}
    (h : expandAlt U A ren = some As) : ∃ A' ∈ As, A'.Holds T.sig θ.msg := by
  simp only [expandAlt] at h
  split at h
  · rename_i hren
    simp only [Option.map_eq_some_iff] at h
    obtain ⟨σs, hrun, rfl⟩ := h
    obtain ⟨ρ, hρ, hnf, heq⟩ := hh
    obtain ⟨θ', -, hs, -, hold, hrv⟩ := Model.localValuation hM hρ hren (fun y hy => by
      simp only [Alt.locals, List.mem_flatMap] at hy
      obtain ⟨p, hp, hy⟩ := hy
      exact hnf p hp y hy)
    have hsat : SatEqsMod T.sig.acEquations θ'.msg (A.map fun p => (p.1, p.2.substF (renM ren))) := by
      intro e he
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 he
      have h1 : p.1.inst θ'.msg = p.1.inst θ.msg :=
        Term.inst_congr_vars p.1 (fun x hx => hold x (List.mem_eraseDups.2 (List.mem_flatMap.2 ⟨p, hp, hx⟩)))
      have h2 : (p.2.substF (renM ren)).inst θ'.msg = p.2.inst ρ := by
        rw [Term.inst_comp]
        exact Term.inst_congr_vars p.2 (fun y hy => hrv y (by
          simp only [Alt.locals, List.mem_flatMap]; exact ⟨p, hp, hy⟩))
      show Semantics.EqE _ (p.1.inst θ'.msg) ((p.2.substF (renM ren)).inst θ'.msg)
      rw [h1, h2]
      exact heq p hp
    obtain ⟨σ, hσ, θ0, hθ0, hagree⟩ := hU _ _ _ hrun θ'.msg hs hsat
    refine ⟨_, List.mem_map.2 ⟨σ, hσ, rfl⟩, θ0, hθ0, ?_, ?_⟩
    · intro p hp y hy
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hp
      refine Term.irreducibleMod_inst_var (σ.app x) hy ((hM.nf x).congr (.symm ?_))
      rw [← hold x hx]
      exact hagree x hx
    · intro p hp
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hp
      simp only [Term.inst_var]
      rw [← hold x hx]
      exact .symm (hagree x hx)
  · cases h

theorem disjExpandStep_complete {T : Theory} {U : Unifier} {id k : Nat} {ren : List (Var × Var)}
    {Γ : System} {Γs : List System} (hU : U.Sound FN PN T.sig)
    (h : disjExpandStep U id k ren Γ = some Γs) : Complete FN PN ND T Γ Γs := by
  intro dg θ hM
  unfold disjExpandStep at h
  split at h
  · cases h
  · rename_i D hfind
    have hD : D ∈ Γ.disjs := List.mem_of_find?_eq_some hfind
    split at h
    · cases h
    · rename_i A hk
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨As, hAs, rfl⟩ := h
      refine ⟨_, List.mem_singleton.2 rfl, θ, Model.addDisjs
        { hM with holds := System.holds_eraseDisj hM.holds } (fun d hd => ?_), rfl⟩
      simp only [List.mem_singleton] at hd
      subst hd
      obtain ⟨A', hA', hh⟩ := hM.holds.disjs D hD
      by_cases hAA : A' = A
      · subst hAA
        obtain ⟨A'', hA'', hh'⟩ := expandAlt_sound hM hU hh hAs
        exact ⟨A'', List.mem_append_left _ (List.mem_append_right _ hA''), hh'⟩
      · refine ⟨A', ?_, hh⟩
        have hlt : k < D.alts.length := (List.getElem?_eq_some_iff.1 hk).1
        have hsplit : D.alts = D.alts.take k ++ A :: D.alts.drop (k + 1) := by
          conv => lhs; rw [← List.take_append_drop k D.alts]
          rw [List.drop_eq_getElem_cons hlt, (List.getElem?_eq_some_iff.1 hk).2]
        rw [hsplit] at hA'
        simp only [List.mem_append, List.mem_cons] at hA' ⊢
        rcases hA' with h1 | h1 | h1
        · exact .inl (.inl h1)
        · exact absurd h1 hAA
        · exact .inr h1

end Tamarin.Cert
