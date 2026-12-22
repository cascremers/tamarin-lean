/-
  The steps on formulas, with their completeness.

  * `conjStep`: a conjunction is replaced by its conjuncts;
  * `disjStep`: a disjunction splits the system into one case per disjunct (Tamarin's
    `DisjG` goals; the empty disjunction, false, gives no case at all, which is Tamarin's
    contradiction "from formulas");
  * `normStep`: a formula is replaced by Tamarin's normal form of stored formulas (`GF.norm`);
  * `exStep`: an existential is opened with fresh names that the certificate supplies, as
    Tamarin opens it with fresh variables;
  * `allStep`: a universal is instantiated with terms and node variables that the
    certificate supplies, if its guards hold in the system (Tamarin's `S∀`). Guards are
    entailed by the formulas, by node actions, by syntactic equality, and, for orderings,
    by paths of orderings, edges and chains (`entails`).

  Opening an existential chooses witnesses, which need not be normal; the new valuation is
  normalised (`Model.extend`), which keeps everything it agrees on with the old one.
-/
import TamarinCertCore.AC.Equal

namespace Tamarin.Cert

open Tamarin.Semantics

set_option linter.unusedSimpArgs false

/-! ## Changing systems -/

def System.addFormulas (Γ : System) (gs : List GF) : System := { Γ with formulas := gs ++ Γ.formulas }
def System.eraseFormula (Γ : System) (g : GF) : System := { Γ with formulas := Γ.formulas.erase g }

variable {FN PN : Type} [PubConst PN] {ND : NDSpec}

theorem System.holds_eraseFormula {sig : Signature} {dg : DGraph FN PN} {θ : Valuation FN PN}
    {Γ : System} {g : GF} (h : Γ.Holds dg sig θ) : (Γ.eraseFormula g).Holds dg sig θ :=
  { nodes := h.nodes, edges := h.edges, chains := h.chains, less := h.less, disjs := h.disjs,
    formulas := fun g' hg' => h.formulas g' (List.mem_of_mem_erase hg') }

theorem System.holds_addFormulas {sig : Signature} {dg : DGraph FN PN} {θ : Valuation FN PN}
    {Γ : System} {gs : List GF} (h : Γ.Holds dg sig θ)
    (hgs : ∀ g ∈ gs, Sat sig (dg.trace sig.equations) θ g.toFormula) : (Γ.addFormulas gs).Holds dg sig θ :=
  { nodes := h.nodes, edges := h.edges, chains := h.chains, less := h.less, disjs := h.disjs,
    formulas := fun g' hg' => by
      rcases List.mem_append.1 hg' with h1 | h1
      · exact hgs g' h1
      · exact h.formulas g' h1 }

theorem System.varsM_eraseFormula {Γ : System} {g : GF} {x : Var}
    (h : x ∈ (Γ.eraseFormula g).varsM) : x ∈ Γ.varsM := by
  simp only [System.varsM, System.eraseFormula, List.mem_append, List.mem_flatMap] at h ⊢
  rcases h with ((h | ⟨g', hg', hx⟩) | h) | h
  · exact .inl (.inl (.inl h))
  · exact .inl (.inl (.inr ⟨g', List.mem_of_mem_erase hg', hx⟩))
  · exact .inl (.inr h)
  · exact .inr h

theorem System.varsT_eraseFormula {Γ : System} {g : GF} {i : TimepointVar}
    (h : i ∈ (Γ.eraseFormula g).varsT) : i ∈ Γ.varsT := by
  simp only [System.varsT, System.eraseFormula, List.mem_append, List.mem_flatMap] at h ⊢
  rcases h with (h | ⟨g', hg', hx⟩) | h
  · exact .inl (.inl h)
  · exact .inl (.inr ⟨g', List.mem_of_mem_erase hg', hx⟩)
  · exact .inr h

theorem System.mem_varsM_formula {Γ : System} {g : GF} (hg : g ∈ Γ.formulas) {x : Var}
    (hx : x ∈ g.toFormula.freeM) : x ∈ Γ.varsM := by
  simp only [System.varsM, List.mem_append, List.mem_flatMap]
  exact .inl (.inl (.inr ⟨g, hg, hx⟩))

theorem System.mem_varsT_formula {Γ : System} {g : GF} (hg : g ∈ Γ.formulas) {i : TimepointVar}
    (hi : i ∈ g.toFormula.freeT) : i ∈ Γ.varsT := by
  simp only [System.varsT, List.mem_append, List.mem_flatMap]
  exact .inl (.inr ⟨g, hg, hi⟩)

/-! ## New valuations -/

section Extend

/-- **Extending a model.** For a valuation that respects sorts and agrees with a model's
    valuation on the variables of a system `Γ0` that holds, there is a valuation with normal
    values that satisfies `Γ0` and every new formula that the given one satisfies, and gives
    the interface of `Γ0` the model's value: the model's values on the variables of `Γ0`,
    normal forms of the given values elsewhere. -/
theorem Model.extend {T : Theory} {Γ Γ0 : System} {dg : DGraph FN PN} {θ θ1 : Valuation FN PN}
    (hfr : EqFacts FN PN T.sig)
    (hM : Model ND T Γ dg θ) (h0 : Γ0.Holds dg T.sig θ) (hsorts : θ1.RespectsSorts T.sig)
    (hm : ∀ x ∈ Γ0.varsM, θ1.msg x = θ.msg x) (ht : ∀ i ∈ Γ0.varsT, θ1.time i = θ.time i)
    {gs : List GF} (hgs : ∀ g ∈ gs, Sat T.sig (dg.trace T.sig.equations) θ1 g.toFormula) :
    ∃ θ2 : Valuation FN PN, Model ND T (Γ0.addFormulas gs) dg θ2 ∧
      (Γ0.addFormulas gs).iface.val (sigSyms T.sig) θ2 = Γ0.iface.val (sigSyms T.sig) θ := by
  classical
  obtain ⟨θn, htn, hθn, heq, hnf⟩ := hfr.normalVal hsorts
  let θ2 : Valuation FN PN := ⟨fun x => if x ∈ Γ0.varsM then θ.msg x else θn.msg x, θ1.time⟩
  refine ⟨θ2, ⟨hM.normal, hM.built, hM.admits, ?_, ?_, System.holds_addFormulas ?_ ?_⟩,
    System.iface_val_congr (Γ := Γ0) (fun x hx => ?_) (fun i hi => ht i hi)⟩
  · intro x
    show InDomain T.sig x.sort (if x ∈ Γ0.varsM then θ.msg x else θn.msg x)
    split
    · exact hM.sorts x
    · exact hθn x
  · intro x
    show IrreducibleMod _ _ (if x ∈ Γ0.varsM then θ.msg x else θn.msg x)
    split
    · exact hM.nf x
    · exact hnf x
  · refine System.holds_congr (θ := θ) (fun x hx => ?_) (fun i hi => (ht i hi).symm) h0
    show θ.msg x = (if x ∈ Γ0.varsM then θ.msg x else θn.msg x)
    rw [ite_eq_left hx]
  · intro g hg
    refine (Sat_congr _ _ θ1 θ2 (fun x => ?_) rfl).1 (hgs g hg)
    show Semantics.EqE _ (θ1.msg x) (if x ∈ Γ0.varsM then θ.msg x else θn.msg x)
    split
    · rename_i hx; rw [hm x hx]; exact .refl _
    · exact heq x
  · show (if x ∈ Γ0.varsM then θ.msg x else θn.msg x) = θ.msg x
    rw [ite_eq_left hx]

end Extend

/-! ## Conjunctions and disjunctions -/

/-- Replace a conjunction by its conjuncts. -/
def conjStep (g : GF) (Γ : System) : Option (List System) :=
  match g with
  | .conj gs => if g ∈ Γ.formulas then some [(Γ.eraseFormula g).addFormulas gs] else none
  | _ => none

/-- Split a disjunction: one case per disjunct. -/
def disjStep (g : GF) (Γ : System) : Option (List System) :=
  match g with
  | .disj gs => if g ∈ Γ.formulas then some (gs.map (fun h => (Γ.eraseFormula g).addFormulas [h]))
    else none
  | _ => none

/-- The disjuncts of a disjunction; another formula is its own one disjunct. -/
def GF.disjuncts : GF → List GF
  | .disj ds => ds
  | g => [g]

/-- The members of a list of formulas with each disjunction replaced by its disjuncts (one
    level deep), without repetitions (the first occurrence kept): Tamarin's `normaliseDisj`. -/
def spliceDisj (gs : List GF) : List GF := (gs.flatMap GF.disjuncts).eraseDups

mutual
/-- **Tamarin's normal form of a stored formula** (`normaliseStoredFormula`, which rebuilds the
    formula bottom-up), in every subformula and below guards: a disjunction keeps its
    constructor, with its normalised disjuncts spliced by `spliceDisj` (a disjunct that is a
    disjunction gives its disjuncts; repeated disjuncts are dropped); a conjunction of the
    normalised conjuncts is rebuilt by `gconj` (nested conjunctions are flattened, which drops
    the `true` conjuncts, repeated conjuncts are dropped, a conjunction with the conjunct `false`
    is `false`, and one conjunct is itself); atoms, quantifiers, their variables and guards are
    kept. -/
def GF.norm : GF → GF
  | .ato a => .ato a
  | .disj gs => .disj (spliceDisj (GF.normL gs))
  | .conj gs => gconj (GF.normL gs)
  | .guarded q xs as b => .guarded q xs as (GF.norm b)

/-- `GF.norm` of each member. -/
def GF.normL : List GF → List GF
  | [] => []
  | g :: gs => GF.norm g :: GF.normL gs
end

/-- Replace a formula of the system by its normal form (`GF.norm`). -/
def normStep (g : GF) (Γ : System) : Option (List System) :=
  if g ∈ Γ.formulas then some [(Γ.eraseFormula g).addFormulas [g.norm]] else none

theorem GF.normL_eq : ∀ gs : List GF, GF.normL gs = gs.map GF.norm
  | [] => rfl
  | g :: gs => by simp only [GF.normL, List.map_cons, GF.normL_eq gs]

theorem sat_spliceDisj {sig : Signature} (tr : Trace FN PN sig.equations) (θ : Valuation FN PN) (gs : List GF) :
    (∃ g ∈ spliceDisj gs, Sat sig tr θ g.toFormula) ↔ ∃ g ∈ gs, Sat sig tr θ g.toFormula := by
  have one : ∀ h : GF, (∃ g ∈ h.disjuncts, Sat sig tr θ g.toFormula) ↔ Sat sig tr θ h.toFormula := by
    intro h
    cases h with
    | disj ds => exact (sat_disj tr θ ds).symm
    | ato a => simp [GF.disjuncts]
    | conj cs => simp [GF.disjuncts]
    | guarded q xs as b => simp [GF.disjuncts]
  simp only [spliceDisj, List.mem_eraseDups, List.mem_flatMap]
  constructor
  · rintro ⟨g', ⟨h, hh, hg'⟩, hs⟩; exact ⟨h, hh, (one h).1 ⟨g', hg', hs⟩⟩
  · rintro ⟨h, hh, hs⟩
    obtain ⟨g', hg', hs'⟩ := (one h).2 hs
    exact ⟨g', ⟨h, hh, hg'⟩, hs'⟩

/-- A formula and its normal form hold together, under every valuation. -/
theorem sat_norm {sig : Signature} (tr : Trace FN PN sig.equations) :
    ∀ (g : GF) (θ : Valuation FN PN), Sat sig tr θ g.norm.toFormula ↔ Sat sig tr θ g.toFormula := by
  intro g
  induction g using GF.ind' with
  | hato a => intro θ; simp only [GF.norm]
  | hdisj gs ih =>
    intro θ
    rw [GF.norm, GF.normL_eq, sat_disj, sat_spliceDisj, sat_disj]
    simp only [List.mem_map]
    constructor
    · rintro ⟨_, ⟨g, hg, rfl⟩, hs⟩; exact ⟨g, hg, (ih g hg θ).1 hs⟩
    · rintro ⟨g, hg, hs⟩; exact ⟨_, ⟨g, hg, rfl⟩, (ih g hg θ).2 hs⟩
  | hconj gs ih =>
    intro θ
    rw [GF.norm, GF.normL_eq, sat_gconj, sat_conj]
    simp only [List.forall_mem_map]
    exact forall_congr' fun g => imp_congr_right fun hg => ih g hg θ
  | hg q xs as b ih =>
    intro θ
    cases q with
    | all =>
      simp only [GF.norm, GF.toFormula, qPrefix]
      exact sat_foldr_all_congr tr (fun θ => by simp only [Sat]; exact imp_congr_right fun _ => ih θ) xs θ
    | ex =>
      simp only [GF.norm, GF.toFormula, qPrefix]
      exact sat_foldr_ex_congr tr (fun θ => by simp only [Sat]; exact and_congr_right fun _ => ih θ) xs θ

theorem conjStep_complete {T : Theory} {g : GF} {Γ : System} {Γs : List System}
    (h : conjStep g Γ = some Γs) : Complete FN PN ND T Γ Γs := by
  intro dg θ hM
  unfold conjStep at h
  split at h
  · rename_i gs
    split at h
    · rename_i hg
      cases h
      have hs := (sat_conj _ θ gs).1 (hM.holds.formulas _ hg)
      exact ⟨_, List.mem_singleton_self _, θ,
        { hM with holds := System.holds_addFormulas (System.holds_eraseFormula hM.holds) hs }, rfl⟩
    · cases h
  · cases h

theorem disjStep_complete {T : Theory} {g : GF} {Γ : System} {Γs : List System}
    (h : disjStep g Γ = some Γs) : Complete FN PN ND T Γ Γs := by
  intro dg θ hM
  unfold disjStep at h
  split at h
  · rename_i gs
    split at h
    · rename_i hg
      cases h
      obtain ⟨g', hg', hs⟩ := (sat_disj _ θ gs).1 (hM.holds.formulas _ hg)
      refine ⟨_, List.mem_map.2 ⟨g', hg', rfl⟩, θ,
        { hM with holds := System.holds_addFormulas (System.holds_eraseFormula hM.holds) ?_ }, rfl⟩
      intro g'' hg''
      simp only [List.mem_singleton] at hg''
      subst hg''; exact hs
    · cases h
  · cases h

theorem normStep_complete {T : Theory} {g : GF} {Γ : System} {Γs : List System}
    (h : normStep g Γ = some Γs) : Complete FN PN ND T Γ Γs := by
  intro dg θ hM
  unfold normStep at h
  split at h
  · rename_i hg
    cases h
    refine ⟨_, List.mem_singleton_self _, θ,
      { hM with holds := System.holds_addFormulas (System.holds_eraseFormula hM.holds) ?_ }, rfl⟩
    intro g' hg'
    simp only [List.mem_singleton] at hg'
    subst hg'
    exact (sat_norm _ g θ).2 (hM.holds.formulas _ hg)
  · cases h

/-! ## Association lists -/

def assoc {α β : Type} [DecidableEq α] (k : α) : List (α × β) → Option β
  | [] => none
  | (a, b) :: l => if a = k then some b else assoc k l

theorem assoc_mem {α β : Type} [DecidableEq α] {k : α} {b : β} :
    ∀ {l : List (α × β)}, assoc k l = some b → (k, b) ∈ l
  | [], h => by cases h
  | (a, b') :: l, h => by
    unfold assoc at h
    split at h
    · rename_i hak; cases h; subst hak; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (assoc_mem h)

theorem assoc_of_mem {α β : Type} [DecidableEq α] {k : α} {b : β} :
    ∀ {l : List (α × β)}, (l.map Prod.fst).Nodup → (k, b) ∈ l → assoc k l = some b
  | [], _, hm => by cases hm
  | (a, b') :: l, hn, hm => by
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hn
    unfold assoc
    rcases List.mem_cons.1 hm with e | e
    · cases e; simp
    · have hak : a ≠ k := fun hak => hn.1 ⟨(k, b), e, by simp [hak]⟩
      simp only [hak, ↓reduceIte]
      exact assoc_of_mem hn.2 e

theorem assoc_none_of_not_mem {α β : Type} [DecidableEq α] {k : α} :
    ∀ {l : List (α × β)}, k ∉ l.map Prod.fst → assoc k l = none
  | [], _ => rfl
  | (a, b') :: l, h => by
    simp only [List.map_cons, List.mem_cons, not_or] at h
    unfold assoc
    simp only [show a ≠ k from fun e => h.1 e.symm, ↓reduceIte]
    exact assoc_none_of_not_mem h.2

/-! ## Opening an existential -/

/-- The pairs of message variables in two lists of binders. -/
def pairsM : List QVar → List QVar → List (Var × Var)
  | .msg x :: xs, .msg y :: ys => (x, y) :: pairsM xs ys
  | _ :: xs, _ :: ys => pairsM xs ys
  | _, _ => []

/-- The pairs of timepoint variables in two lists of binders. -/
def pairsT : List QVar → List QVar → List (TimepointVar × TimepointVar)
  | .time i :: xs, .time j :: ys => (i, j) :: pairsT xs ys
  | _ :: xs, _ :: ys => pairsT xs ys
  | _, _ => []

/-- Two lists of binders of the same kinds and sorts. -/
def sameKinds : List QVar → List QVar → Bool
  | .msg x :: xs, .msg y :: ys => x.sort == y.sort && sameKinds xs ys
  | .time _ :: xs, .time _ :: ys => sameKinds xs ys
  | [], [] => true
  | _, _ => false

theorem pairsM_spec : ∀ {xs ys : List QVar}, sameKinds xs ys = true →
    (∀ x y, (x, y) ∈ pairsM xs ys → QVar.msg x ∈ xs ∧ x.sort = y.sort) ∧
    (∀ x, QVar.msg x ∈ xs → ∃ y, (x, y) ∈ pairsM xs ys)
  | [], [], _ => ⟨fun _ _ h => (by simp [pairsM] at h), fun _ h => (by cases h)⟩
  | .msg a :: xs, .msg b :: ys, h => by
    simp only [sameKinds, Bool.and_eq_true, beq_iff_eq] at h
    have ih := pairsM_spec h.2
    refine ⟨fun x y hm => ?_, fun x hx => ?_⟩
    · simp only [pairsM, List.mem_cons, Prod.mk.injEq] at hm
      rcases hm with ⟨rfl, rfl⟩ | hm
      · exact ⟨List.mem_cons_self, h.1⟩
      · exact ⟨List.mem_cons_of_mem _ (ih.1 x y hm).1, (ih.1 x y hm).2⟩
    · rcases List.mem_cons.1 hx with e | e
      · cases e; exact ⟨b, by simp [pairsM]⟩
      · obtain ⟨y, hy⟩ := ih.2 x e; exact ⟨y, by simp [pairsM, hy]⟩
  | .time a :: xs, .time b :: ys, h => by
    simp only [sameKinds] at h
    have ih := pairsM_spec h
    refine ⟨fun x y hm => ?_, fun x hx => ?_⟩
    · simp only [pairsM] at hm
      exact ⟨List.mem_cons_of_mem _ (ih.1 x y hm).1, (ih.1 x y hm).2⟩
    · rcases List.mem_cons.1 hx with e | e
      · cases e
      · obtain ⟨y, hy⟩ := ih.2 x e; exact ⟨y, by simp [pairsM, hy]⟩
  | [], _ :: _, h => by simp [sameKinds] at h
  | _ :: _, [], h => by simp [sameKinds] at h
  | .msg _ :: _, .time _ :: _, h => by simp [sameKinds] at h
  | .time _ :: _, .msg _ :: _, h => by simp [sameKinds] at h

theorem pairsT_spec : ∀ {xs ys : List QVar}, sameKinds xs ys = true →
    (∀ i j, (i, j) ∈ pairsT xs ys → QVar.time i ∈ xs) ∧
    (∀ i, QVar.time i ∈ xs → ∃ j, (i, j) ∈ pairsT xs ys)
  | [], [], _ => ⟨fun _ _ h => (by simp [pairsT] at h), fun _ h => (by cases h)⟩
  | .time a :: xs, .time b :: ys, h => by
    simp only [sameKinds] at h
    have ih := pairsT_spec h
    refine ⟨fun i j hm => ?_, fun i hi => ?_⟩
    · simp only [pairsT, List.mem_cons, Prod.mk.injEq] at hm
      rcases hm with ⟨rfl, rfl⟩ | hm
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih.1 i j hm)
    · rcases List.mem_cons.1 hi with e | e
      · cases e; exact ⟨b, by simp [pairsT]⟩
      · obtain ⟨j, hj⟩ := ih.2 i e; exact ⟨j, by simp [pairsT, hj]⟩
  | .msg a :: xs, .msg b :: ys, h => by
    simp only [sameKinds, Bool.and_eq_true] at h
    have ih := pairsT_spec h.2
    refine ⟨fun i j hm => ?_, fun i hi => ?_⟩
    · simp only [pairsT] at hm
      exact List.mem_cons_of_mem _ (ih.1 i j hm)
    · rcases List.mem_cons.1 hi with e | e
      · cases e
      · obtain ⟨j, hj⟩ := ih.2 i e; exact ⟨j, by simp [pairsT, hj]⟩
  | [], _ :: _, h => by simp [sameKinds] at h
  | _ :: _, [], h => by simp [sameKinds] at h
  | .msg _ :: _, .time _ :: _, h => by simp [sameKinds] at h
  | .time _ :: _, .msg _ :: _, h => by simp [sameKinds] at h

/-- The renaming of message variables given by pairs. -/
def renM (ps : List (Var × Var)) (z : Var) : TheoryTerm :=
  match assoc z ps with
  | some y => .var y
  | none => .var z

/-- The renaming of timepoint variables given by pairs. -/
def renT (ps : List (TimepointVar × TimepointVar)) (i : TimepointVar) : TimepointVar := (assoc i ps).getD i

/-- The renamed atoms and body of an existential. -/
def openBody (pM : List (Var × Var)) (pT : List (TimepointVar × TimepointVar)) (as : List GAtom) (body : GF) :
    List GF :=
  (as.map GF.ato ++ [body]).map (fun h => (h.substF (renM pM)).substT (renT pT))

/-- The conditions for opening `∃ xs. as ∧ body` with the names `ys`: same kinds and sorts,
    no name used twice, the new names fresh in the system, and no capture. -/
def ExOk (Γ : System) (xs ys : List QVar) (φ : Formula) : Prop :=
  sameKinds xs ys = true ∧
  ((pairsM xs ys).map Prod.fst).Nodup ∧ ((pairsM xs ys).map Prod.snd).Nodup ∧
  ((pairsT xs ys).map Prod.fst).Nodup ∧ ((pairsT xs ys).map Prod.snd).Nodup ∧
  (∀ p ∈ pairsM xs ys, p.2 ∉ Γ.varsM) ∧ (∀ p ∈ pairsT xs ys, p.2 ∉ Γ.varsT) ∧
  (∀ b ∈ φ.binders, ∀ p ∈ pairsM xs ys, p.2 = b → p.1 = b) ∧
  (∀ b ∈ φ.tbinders, ∀ p ∈ pairsT xs ys, p.2 = b → p.1 = b)

instance (Γ : System) (xs ys : List QVar) (φ : Formula) : Decidable (ExOk Γ xs ys φ) := by
  unfold ExOk; infer_instance

/-- Open an existential with the names `ys`. -/
def exStep (g : GF) (ys : List QVar) (Γ : System) : Option (List System) :=
  match g with
  | .guarded .ex xs as body =>
    if g ∈ Γ.formulas ∧
        ExOk Γ xs ys (.and (bigAnd (as.map GAtom.toFormula)) body.toFormula) then
      some [(Γ.eraseFormula g).addFormulas (openBody (pairsM xs ys) (pairsT xs ys) as body)]
    else none
  | _ => none

theorem renM_of_mem {ps : List (Var × Var)} (hn : (ps.map Prod.fst).Nodup) {x y : Var}
    (h : (x, y) ∈ ps) : renM ps x = .var y := by
  simp [renM, assoc_of_mem hn h]

theorem renM_of_not_mem {ps : List (Var × Var)} {x : Var} (h : x ∉ ps.map Prod.fst) :
    renM ps x = .var x := by
  simp [renM, assoc_none_of_not_mem h]

theorem renT_of_mem {ps : List (TimepointVar × TimepointVar)} (hn : (ps.map Prod.fst).Nodup) {i j : TimepointVar}
    (h : (i, j) ∈ ps) : renT ps i = j := by
  simp [renT, assoc_of_mem hn h]

theorem renT_of_not_mem {ps : List (TimepointVar × TimepointVar)} {i : TimepointVar} (h : i ∉ ps.map Prod.fst) :
    renT ps i = i := by
  simp [renT, assoc_none_of_not_mem h]

theorem map_swap_fst {α β : Type} (l : List (α × β)) : (l.map Prod.swap).map Prod.fst = l.map Prod.snd := by
  simp [List.map_map]

theorem mem_swap {α β : Type} {l : List (α × β)} {a : α} {b : β} : (b, a) ∈ l.map Prod.swap ↔ (a, b) ∈ l := by
  simp [List.mem_map, Prod.swap]
  constructor
  · rintro ⟨a', b', h, rfl, rfl⟩; exact h
  · intro h; exact ⟨a, b, h, rfl, rfl⟩

section Ex


/-- The valuation after opening: the new names take the witnesses' values. -/
def openVal (θ θw : Valuation FN PN) (pM : List (Var × Var)) (pT : List (TimepointVar × TimepointVar)) :
    Valuation FN PN :=
  ⟨fun z => match assoc z (pM.map Prod.swap) with
    | some x => θw.msg x
    | none => θ.msg z,
   fun i => match assoc i (pT.map Prod.swap) with
    | some k => θw.time k
    | none => θ.time i⟩

theorem exStep_complete {T : Theory} {g : GF} {ys : List QVar} {Γ : System} {Γs : List System}
    (hfr : EqFacts FN PN T.sig)
    (h : exStep g ys Γ = some Γs) : Complete FN PN ND T Γ Γs := by
  intro dg θ hM
  unfold exStep at h
  split at h
  · rename_i xs as body
    split at h
    · rename_i hc
      obtain ⟨hg, hk, hnM1, hnM2, hnT1, hnT2, hfM, hfT, hcM, hcT⟩ := hc
      cases h
      have hpM := pairsM_spec hk
      have hpT := pairsT_spec hk
      let pM := pairsM xs ys
      let pT := pairsT xs ys
      let φ : Formula := .and (bigAnd (as.map GAtom.toFormula)) body.toFormula
      have hφ : (GF.guarded .ex xs as body).toFormula = qPrefix .ex xs φ := by rw [GF.toFormula]
      have hsat : Sat T.sig (dg.trace T.sig.equations) θ (qPrefix .ex xs φ) := hφ ▸ hM.holds.formulas _ hg
      obtain ⟨θw, hw, hsw⟩ := sat_qPrefix_ex _ φ xs θ hsat
      let θ1 := openVal θ θw pM pT
      -- the new names take the witnesses' values; all other variables keep theirs
      have hv1 : ∀ x y, (x, y) ∈ pM → θ1.msg y = θw.msg x := by
        intro x y hxy
        show (match assoc y (pM.map Prod.swap) with | some x => θw.msg x | none => θ.msg y) = _
        rw [assoc_of_mem (by rw [map_swap_fst]; exact hnM2) (mem_swap.2 hxy)]
      have hv2 : ∀ z, z ∉ pM.map Prod.snd → θ1.msg z = θ.msg z := by
        intro z hz
        show (match assoc z (pM.map Prod.swap) with | some x => θw.msg x | none => θ.msg z) = _
        rw [assoc_none_of_not_mem (by rw [map_swap_fst]; exact hz)]
      have ht1 : ∀ i j, (i, j) ∈ pT → θ1.time j = θw.time i := by
        intro i j hij
        show (match assoc j (pT.map Prod.swap) with | some k => θw.time k | none => θ.time j) = _
        rw [assoc_of_mem (by rw [map_swap_fst]; exact hnT2) (mem_swap.2 hij)]
      have ht2 : ∀ i, i ∉ pT.map Prod.snd → θ1.time i = θ.time i := by
        intro i hi
        show (match assoc i (pT.map Prod.swap) with | some k => θw.time k | none => θ.time i) = _
        rw [assoc_none_of_not_mem (by rw [map_swap_fst]; exact hi)]
      have hfreshM : ∀ z ∈ Γ.varsM, z ∉ pM.map Prod.snd := by
        intro z hz hm
        obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hm
        exact hfM p hp hz
      have hfreshT : ∀ i ∈ Γ.varsT, i ∉ pT.map Prod.snd := by
        intro i hi hm
        obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hm
        exact hfT p hp hi
      -- the renamed body holds under the new valuation
      have hnc : NoCap (renM pM) φ := by
        intro b hb z hm
        by_cases hz : z ∈ pM.map Prod.fst
        · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hz
          rw [renM_of_mem hnM1 (show (p.1, p.2) ∈ pM from hp)] at hm
          simp only [Term.vars_var, Term.vars_pub, Term.vars_app, List.mem_singleton] at hm
          exact hcM b hb p hp hm.symm
        · rw [renM_of_not_mem hz] at hm
          simp only [Term.vars_var, Term.vars_pub, Term.vars_app, List.mem_singleton] at hm
          exact hm.symm
      have hncT : NoCapT (renT pT) φ := by
        intro b hb i e
        by_cases hi : i ∈ pT.map Prod.fst
        · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hi
          rw [renT_of_mem hnT1 (show (p.1, p.2) ∈ pT from hp)] at e
          exact hcT b hb p hp e
        · rw [renT_of_not_mem hi] at e; exact e
      have hren : Sat T.sig (dg.trace T.sig.equations) θ1 ((φ.substF (renM pM)).substT (renT pT)) := by
        rw [Sat_comp2 _ φ _ _ θ1 hnc hncT]
        refine (Sat_congr_free _ φ θw _ (fun z hz => ?_) (fun i hi => ?_)).1 hsw
        · show θw.msg z = (renM pM z).inst θ1.msg
          by_cases hzx : QVar.msg z ∈ xs
          · obtain ⟨y, hy⟩ := hpM.2 z hzx
            rw [renM_of_mem hnM1 hy]
            simp only [Term.inst_var, Term.inst_pub, Term.inst_app]
            exact (hv1 z y hy).symm
          · have hz' : z ∉ pM.map Prod.fst := by
              intro hm
              obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hm
              exact hzx (hpM.1 p.1 p.2 hp).1
            rw [renM_of_not_mem hz']
            simp only [Term.inst_var, Term.inst_pub, Term.inst_app]
            have hzΓ : z ∈ Γ.varsM := System.mem_varsM_formula hg (hφ ▸ mem_freeM_qPrefix .ex φ z hz xs hzx)
            rw [hv2 z (hfreshM z hzΓ), hw.1 z hzx]
        · show θw.time i = θ1.time (renT pT i)
          by_cases hix : QVar.time i ∈ xs
          · obtain ⟨j, hj⟩ := hpT.2 i hix
            rw [renT_of_mem hnT1 hj]
            exact (ht1 i j hj).symm
          · have hi' : i ∉ pT.map Prod.fst := by
              intro hm
              obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hm
              exact hix (hpT.1 p.1 p.2 hp)
            rw [renT_of_not_mem hi']
            have hiΓ : i ∈ Γ.varsT := System.mem_varsT_formula hg (hφ ▸ mem_freeT_qPrefix .ex φ i hi xs hix)
            rw [ht2 i (hfreshT i hiΓ), hw.2.1 i hix]
      -- each new formula holds
      have hnew : ∀ h ∈ openBody pM pT as body,
          Sat T.sig (dg.trace T.sig.equations) θ1 h.toFormula := by
        intro h hh
        simp only [openBody, List.mem_map, List.mem_append, List.mem_singleton] at hh
        obtain ⟨h0, hh0, rfl⟩ := hh
        rw [GF.toFormula_substT, GF.toFormula_substF]
        simp only [φ, Formula.substF, Formula.substT, Sat, bigAnd, foldr_and_substF,
          foldr_and_substT] at hren
        rcases hh0 with ⟨a, ha, rfl⟩ | rfl
        · simp only [GF.toFormula]
          exact (sat_foldr_and _ θ1 _).1 hren.1 _
            (List.mem_map.2 ⟨_, List.mem_map.2 ⟨a.toFormula, List.mem_map.2 ⟨a, ha, rfl⟩, rfl⟩, rfl⟩)
        · exact hren.2
      -- the model
      refine (Model.extend hfr hM (System.holds_eraseFormula hM.holds) (θ1 := θ1) ?_ ?_ ?_ hnew).elim
        (fun θ2 hM2 => ⟨_, List.mem_singleton_self _, θ2, hM2⟩)
      · intro z
        show InDomain T.sig z.sort (match assoc z (pM.map Prod.swap) with | some x => θw.msg x | none => θ.msg z)
        split
        · rename_i x hx
          have hxz := mem_swap.1 (assoc_mem hx)
          have := hpM.1 x z hxz
          rw [← this.2]
          exact hw.2.2 x this.1
        · exact hM.sorts z
      · intro x hx
        exact hv2 x (hfreshM x (System.varsM_eraseFormula hx))
      · intro i hi
        exact ht2 i (hfreshT i (System.varsT_eraseFormula hi))
    · cases h
  · cases h

end Ex

/-! ## Entailed atoms -/

/-- The orderings that a system states directly: its orderings, edges and chains. -/
def System.orderPairs (Γ : System) : List (TimepointVar × TimepointVar) :=
  Γ.less ++ Γ.edges.map (fun e => (e.1.1, e.2.1)) ++ Γ.chains.map (fun e => (e.1.1, e.2.1))

def succs (ps : List (TimepointVar × TimepointVar)) (v : TimepointVar) : List TimepointVar :=
  ps.filterMap (fun p => if p.1 = v then some p.2 else none)

/-- Breadth-first search along `ps`. -/
def reachFrom (ps : List (TimepointVar × TimepointVar)) : Nat → List TimepointVar → List TimepointVar → List TimepointVar
  | 0, _, seen => seen
  | _ + 1, [], seen => seen
  | n + 1, v :: todo, seen =>
    let new := ((succs ps v).filter (fun w => !seen.contains w)).eraseDups
    reachFrom ps n (todo ++ new) (seen ++ new)

/-- The node variables after `i`, along paths of orderings, edges and chains. -/
def System.after (Γ : System) (i : TimepointVar) : List TimepointVar :=
  let s0 := (succs Γ.orderPairs i).eraseDups
  reachFrom Γ.orderPairs (Γ.orderPairs.length + 1) s0 s0

/-- An atom is a formula of the system, up to the axioms of `S` in its terms. -/
def System.hasAtom (S : ACSyms) (Γ : System) (a : GAtom) : Bool :=
  Γ.formulas.any (fun g => match g with | .ato b => GAtom.eqv S b a | _ => false)

/-- An atom that holds in every model of the system: it is a formula of the system, an
    action of a node, a trivial equality, or an ordering along a path. Terms are compared
    modulo the axioms of `S` (`GAtom.eqv`). -/
def entails (S : ACSyms) (Γ : System) (a : GAtom) : Bool :=
  Γ.hasAtom S a ||
  match a with
  | .eq s t => Term.eqv S s t
  | .subterm .. => false
  | .teq i j => i == j
  | .action fa i => Γ.nodes.any (fun n => n.id == i && n.actions.any (fun fb => Fact.eqv S fb fa))
  | .less i j => (Γ.after i).contains j

theorem rat_lt_trans {a b c : Rat} (h1 : a < b) (h2 : b < c) : a < c :=
  Rat.not_le.1 (fun hca => Rat.not_le.2 h1 (Rat.le_trans (Rat.le_of_lt h2) hca))

theorem chain_lt {T : Theory} {dg : DGraph FN PN} (hdg : dg.IsDGMod ND T) {c p : Nat × Nat}
    (h : dg.Chain c p) : c.1 < p.1 := by
  induction h with
  | edge _ he => exact (hdg.dg1 _ he).1
  | step _ he _ ih => exact Nat.lt_trans (hdg.dg1 _ he).1 ih

omit [PubConst PN] in
theorem atNode_lt {θ : Valuation FN PN} {i j : TimepointVar} {k l : Nat} (hk : AtNode θ i k)
    (hl : AtNode θ j l) (h : k < l) : θ.time i < θ.time j := by
  simp only [AtNode] at hk hl
  rw [hk, hl]
  exact Rat.natCast_lt_natCast.2 (by omega)

theorem orderPairs_lt {T : Theory} {Γ : System} {dg : DGraph FN PN} {θ : Valuation FN PN}
    (hM : Model ND T Γ dg θ) : ∀ p ∈ Γ.orderPairs, θ.time p.1 < θ.time p.2 := by
  intro p hp
  simp only [System.orderPairs, List.mem_append, List.mem_map] at hp
  rcases hp with (hp | ⟨e, he, rfl⟩) | ⟨e, he, rfl⟩
  · exact hM.holds.less p hp
  · obtain ⟨k, l, hk, hl, hd⟩ := hM.holds.edges e he
    exact atNode_lt hk hl (hM.normal.dg1 _ hd).1
  · obtain ⟨k, l, hk, hl, hd⟩ := hM.holds.chains e he
    exact atNode_lt hk hl (chain_lt hM.normal.toIsDGMod hd)

theorem mem_succs {ps : List (TimepointVar × TimepointVar)} {v w : TimepointVar} (h : w ∈ succs ps v) :
    (v, w) ∈ ps := by
  simp only [succs, List.mem_filterMap] at h
  obtain ⟨p, hp, hpw⟩ := h
  split at hpw
  · rename_i hv; cases hpw; subst hv; exact hp
  · cases hpw

theorem reachFrom_sound (ps : List (TimepointVar × TimepointVar)) (P : TimepointVar → Prop)
    (hstep : ∀ v w, (v, w) ∈ ps → P v → P w) :
    ∀ n todo seen, (∀ v ∈ todo, P v) → (∀ v ∈ seen, P v) →
      ∀ v ∈ reachFrom ps n todo seen, P v := by
  intro n
  induction n with
  | zero => intro todo seen _ hs; simpa [reachFrom] using hs
  | succ n ih =>
    intro todo seen ht hs
    cases todo with
    | nil => simpa [reachFrom] using hs
    | cons v todo =>
      have hnew : ∀ w ∈ ((succs ps v).filter (fun w => !seen.contains w)).eraseDups, P w := by
        intro w hw
        rw [List.mem_eraseDups, List.mem_filter] at hw
        exact hstep v w (mem_succs hw.1) (ht v List.mem_cons_self)
      simp only [reachFrom]
      refine ih _ _ (fun w hw => ?_) (fun w hw => ?_)
      · rcases List.mem_append.1 hw with hw | hw
        · exact ht w (List.mem_cons_of_mem _ hw)
        · exact hnew w hw
      · rcases List.mem_append.1 hw with hw | hw
        · exact hs w hw
        · exact hnew w hw

theorem after_sound {T : Theory} {Γ : System} {dg : DGraph FN PN} {θ : Valuation FN PN}
    (hM : Model ND T Γ dg θ) {i j : TimepointVar} (h : j ∈ Γ.after i) : θ.time i < θ.time j := by
  have hstep : ∀ v w, (v, w) ∈ Γ.orderPairs → θ.time i < θ.time v → θ.time i < θ.time w :=
    fun v w hp hv => rat_lt_trans hv (orderPairs_lt hM (v, w) hp)
  have h0 : ∀ w ∈ (succs Γ.orderPairs i).eraseDups, θ.time i < θ.time w := by
    intro w hw
    rw [List.mem_eraseDups] at hw
    exact orderPairs_lt hM (i, w) (mem_succs hw)
  exact reachFrom_sound _ (fun w => θ.time i < θ.time w) hstep _ _ _ h0 h0 j h

theorem Fact.cls_instS {E : List Equation} (θ : Semantics.GSubst FN PN) (fa : Semantics.Fact TheoryTerm) :
    (fa.instS θ).cls E = fa.inst E θ := by
  simp [Semantics.Fact.cls, Semantics.Fact.instS, Semantics.Fact.inst, List.map_map]

/-- The class of a fact's instance with canonical representatives is the fact's instance in
    the semantics. -/
theorem Fact.cls_instC (sig : Signature) (θ : Semantics.GSubst FN PN) (fa : Semantics.Fact TheoryTerm) :
    (fa.instC (sigSyms sig) θ).cls sig.equations = fa.inst sig.equations θ := by
  simp [Semantics.Fact.cls, Semantics.Fact.instC, Semantics.Fact.inst, List.map_map, cls_cn_sig]

/-- The actions of a node hold at its timepoint. -/
theorem sat_node_action {sig : Signature} {dg : DGraph FN PN} {θ : Valuation FN PN} {Γ : System}
    (h : Γ.Holds dg sig θ) {n : Node} (hn : n ∈ Γ.nodes) {fa : Semantics.Fact TheoryTerm}
    (hfa : fa ∈ n.actions) : Sat sig (dg.trace sig.equations) θ (.action fa n.id) := by
  obtain ⟨k, hk, hg⟩ := h.nodes n hn
  have hlen : k < dg.nodes.length := by
    rcases Nat.lt_or_ge k dg.nodes.length with h' | h'
    · exact h'
    · rw [List.getElem?_eq_none h'] at hg; cases hg
  refine ⟨k + 1, hk, ⟨by omega, by simp [DGraph.trace]; omega⟩, ?_⟩
  simp only [Trace.at, DGraph.trace, Nat.add_sub_cancel, List.getElem?_map, hg, Option.map_some,
    Option.getD_some]
  simp only [Node.inst, List.map_map, List.mem_map]
  exact ⟨fa, hfa, by simp [Fact.cls_instC]⟩

/-- An atom of the system, up to the axioms, holds. -/
theorem hasAtom_sat {T : Theory} {Γ : System} {dg : DGraph FN PN} {θ : Valuation FN PN}
    (hM : Model ND T Γ dg θ) {a : GAtom} (h : Γ.hasAtom (sigSyms T.sig) a = true) :
    Sat T.sig (dg.trace T.sig.equations) θ a.toFormula := by
  obtain ⟨g, hg, hb⟩ := List.any_eq_true.1 h
  match g, hg, hb with
  | .ato b, hg, hb =>
    have := hM.holds.formulas _ hg
    exact GAtom.eqv_sat hb (by simpa [GF.toFormula] using this)

/-- **Entailed atoms hold.** -/
theorem entails_sound {T : Theory} {Γ : System} {dg : DGraph FN PN} {θ : Valuation FN PN}
    (hM : Model ND T Γ dg θ) {a : GAtom} (h : entails (sigSyms T.sig) Γ a = true) :
    Sat T.sig (dg.trace T.sig.equations) θ a.toFormula := by
  unfold entails at h
  rcases Bool.or_eq_true_iff.1 h with h | h
  · exact hasAtom_sat hM h
  · cases a with
    | eq s t => exact Term.eqv_sig T.sig θ.msg h
    | subterm _ _ => cases h
    | teq i j => simp only [beq_iff_eq] at h; subst h; simp [GAtom.toFormula, Sat]
    | action fa i =>
      simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨n, hn, rfl, fb, hfb, hfa⟩ := h
      exact GAtom.eqv_sat (a := .action fb n.id) (by simp [GAtom.eqv, hfa])
        (sat_node_action hM.holds hn hfb)
    | less i j => exact after_sound hM (List.contains_iff_mem.1 h)

/-! ## Instantiating a universal -/

/-- The instantiation of the binders `xs` given by pairs; other variables stay. -/
def instM (xs : List QVar) (ms : List (Var × TheoryTerm)) (z : Var) : TheoryTerm :=
  if QVar.msg z ∈ xs then (assoc z ms).getD (.var z) else .var z

def instT (xs : List QVar) (ts : List (TimepointVar × TimepointVar)) (i : TimepointVar) : TimepointVar :=
  if QVar.time i ∈ xs then (assoc i ts).getD i else i

/-- A term whose values have the sort, under valuations that respect sorts. For the sort
    *msg* the value must be a message over the signature (`InDomain`): the term is declared
    (`Term.declared`). -/
def sortOk (sig : Signature) : MSort → TheoryTerm → Bool
  | .msg, t => Term.declared sig t
  | .fresh, .var y => y.sort == .fresh
  | .pub, .var y => y.sort == .pub
  | .pub, .pub _ => true
  | .nat, t => numericTerm t
  | _, _ => false

theorem sortOk_sound {sig : Signature} (hfr : EqFacts FN PN sig) {θ : Semantics.GSubst FN PN}
    (hθ : ∀ x : Var, InDomain sig x.sort (θ x)) :
    ∀ (s : MSort) (t : TheoryTerm), sortOk sig s t = true → InDomain sig s (t.inst θ)
  | .msg, t, h => hfr.declaredBuilt θ hθ t (by simpa [sortOk] using h)
  | .fresh, .var y, h => by
    simp only [sortOk, beq_iff_eq] at h
    have := hθ y; rw [h] at this; simpa only [Term.inst_var, Term.inst_pub, Term.inst_app] using this
  | .pub, .var y, h => by
    simp only [sortOk, beq_iff_eq] at h
    have := hθ y; rw [h] at this; simpa only [Term.inst_var, Term.inst_pub, Term.inst_app] using this
  | .nat, t, h => numericTerm_sound (sig := sig) hθ t h
  | .pub, .pub c, _ => ⟨PubConst.const c, by simp [Term.inst_var, Term.inst_pub, Term.inst_app]⟩
  | .fresh, .pub _, h => by simp [sortOk] at h
  | .fresh, .app _ _, h => by simp [sortOk] at h
  | .pub, .app _ _, h => by simp [sortOk] at h

def qSortOk (sig : Signature) (xs : List QVar) (ms : List (Var × TheoryTerm)) : QVar → Bool
  | .msg x => sortOk sig x.sort (instM xs ms x)
  | .time _ => true

/-- The conditions for instantiating `∀ xs. as ⇒ body`: sorts, no capture, and the
    instantiated guards entailed. -/
def AllOk (sig : Signature) (Γ : System) (xs : List QVar) (ms : List (Var × TheoryTerm)) (ts : List (TimepointVar × TimepointVar))
    (as : List GAtom) (φ : Formula) : Prop :=
  (∀ q ∈ xs, qSortOk sig xs ms q = true) ∧
  (∀ b ∈ φ.binders, ∀ p ∈ ms, b ∉ p.2.vars) ∧
  (∀ b ∈ φ.tbinders, ∀ p ∈ ts, p.2 ≠ b) ∧
  (∀ a ∈ as, entails (sigSyms sig) Γ ((a.substF (instM xs ms)).substT (instT xs ts)) = true)

instance (sig : Signature) (Γ : System) (xs : List QVar) (ms : List (Var × TheoryTerm)) (ts : List (TimepointVar × TimepointVar))
    (as : List GAtom) (φ : Formula) : Decidable (AllOk sig Γ xs ms ts as φ) := by
  unfold AllOk; infer_instance

/-- Instantiate a universal (Tamarin's `S∀`). The universal stays. -/
def allStep (T : Theory) (g : GF) (ms : List (Var × TheoryTerm)) (ts : List (TimepointVar × TimepointVar)) (Γ : System) :
    Option (List System) :=
  match g with
  | .guarded .all xs as body =>
    if g ∈ Γ.formulas ∧
        AllOk T.sig Γ xs ms ts as (.imp (bigAnd (as.map GAtom.toFormula)) body.toFormula) then
      some [Γ.addFormulas [(body.substF (instM xs ms)).substT (instT xs ts)]]
    else none
  | _ => none

theorem allStep_complete {T : Theory} {g : GF} {ms : List (Var × TheoryTerm)}
    {ts : List (TimepointVar × TimepointVar)} {Γ : System} {Γs : List System}
    (hfr : EqFacts FN PN T.sig) (h : allStep T g ms ts Γ = some Γs) : Complete FN PN ND T Γ Γs := by
  intro dg θ hM
  unfold allStep at h
  split at h
  · rename_i xs as body
    split at h
    · rename_i hc
      obtain ⟨hg, hso, hcM, hcT, hent⟩ := hc
      cases h
      let s := instM xs ms
      let r := instT xs ts
      let φ : Formula := .imp (bigAnd (as.map GAtom.toFormula)) body.toFormula
      have hφ : (GF.guarded .all xs as body).toFormula = qPrefix .all xs φ := by rw [GF.toFormula]
      have hsat : Sat T.sig (dg.trace T.sig.equations) θ (qPrefix .all xs φ) := hφ ▸ hM.holds.formulas _ hg
      have hnc : NoCap s φ := by
        intro b hb z hm
        simp only [s, instM] at hm
        split at hm
        · cases ha : assoc z ms with
          | none =>
            rw [ha] at hm
            simp only [Option.getD_none, Term.vars_var, Term.vars_pub, Term.vars_app, List.mem_singleton] at hm
            exact hm.symm
          | some t =>
            rw [ha] at hm
            exact absurd hm (hcM b hb (z, t) (assoc_mem ha))
        · simp only [Term.vars_var, Term.vars_pub, Term.vars_app, List.mem_singleton] at hm; exact hm.symm
      have hncT : NoCapT r φ := by
        intro b hb i e
        simp only [r, instT] at e
        split at e
        · cases ha : assoc i ts with
          | none => rw [ha] at e; exact e
          | some j => rw [ha] at e; exact absurd e (hcT b hb (i, j) (assoc_mem ha))
        · exact e
      have hupd : UpdAt T.sig θ ((θ.compT r).comp s) xs := by
        refine ⟨fun y hy => ?_, fun i hi => ?_, fun x hx => ?_⟩
        · show (s y).inst θ.msg = θ.msg y
          simp [s, instM, hy, Term.inst_var, Term.inst_pub, Term.inst_app]
        · show θ.time (r i) = θ.time i
          simp [r, instT, hi]
        · show InDomain T.sig x.sort ((s x).inst θ.msg)
          exact sortOk_sound hfr hM.sorts _ _ (hso (.msg x) hx)
      have h1 := (Sat_comp2 _ φ s r θ hnc hncT).2 (sat_qPrefix_all _ φ xs θ _ hsat hupd)
      simp only [φ, Formula.substF, Formula.substT, Sat, bigAnd, foldr_and_substF,
        foldr_and_substT] at h1
      have hguards := h1 ((sat_foldr_and _ θ _).2 (by
        intro f hf
        simp only [List.mem_map] at hf
        obtain ⟨_, ⟨_, ⟨a, ha, rfl⟩, rfl⟩, rfl⟩ := hf
        have := entails_sound hM (hent a ha)
        rwa [GAtom.toFormula_substT, GAtom.toFormula_substF] at this))
      refine ⟨_, List.mem_singleton_self _, θ,
        { hM with holds := System.holds_addFormulas hM.holds ?_ }, rfl⟩
      intro g' hg'
      simp only [List.mem_singleton] at hg'
      subst hg'
      rw [GF.toFormula_substT, GF.toFormula_substF]
      exact hguards
    · cases h
  · cases h

end Tamarin.Cert
