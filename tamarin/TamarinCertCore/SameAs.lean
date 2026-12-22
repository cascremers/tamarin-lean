/-
# A case that is a sibling up to the names of its variables

Tamarin keeps one of the cases of a source that are equal up to the names of their new
variables (`removeRedundantCases`, in theories with multisets or bilinear pairings). The
checker's step has both cases. `sameAsStep` discharges a case `j` of a step by its sibling
`i`: after a renaming of variables (`renameStep`), the system of `j` is the system of `i`
modulo the axioms of the AC and commutative symbols (`System.eqv`: formulas as a set,
terms compared by `Term.eqv`). The certificate then has no subtree for `j`.

* `GF.eqv`, `GF.eqv_sat`: guarded formulas equal modulo the axioms hold together.
* `Alt.leBy`, `Alt.leBy_holds`: an alternative up to the names of its local variables and
  the order of its pairs.
* `System.eqv`, `System.eqv_model`: a model of a system is one of a system equal to it
  modulo the axioms (same graph, same valuation).
* `sameAsStep`, `sameAsStep_complete`.
-/
import TamarinCertCore.MoreSteps
import TamarinCertCore.AC.Equal

namespace Tamarin.Cert

open Tamarin.Semantics

set_option linter.unusedSimpArgs false

/-- Two lists related position by position. -/
def pairAll {α : Type} (p : α → α → Bool) : List α → List α → Bool
  | [], [] => true
  | a :: l, b :: l' => p a b && pairAll p l l'
  | _, _ => false

theorem pairAll_mem {α : Type} {p : α → α → Bool} :
    ∀ {l l' : List α}, pairAll p l l' = true → ∀ b ∈ l', ∃ a ∈ l, p a b = true
  | [], [], _, b, hb => by cases hb
  | a :: l, b' :: l', h, b, hb => by
    simp only [pairAll, Bool.and_eq_true] at h
    rcases List.mem_cons.1 hb with rfl | hb
    · exact ⟨a, List.mem_cons_self, h.1⟩
    · obtain ⟨a', ha', hp⟩ := pairAll_mem h.2 b hb
      exact ⟨a', List.mem_cons_of_mem _ ha', hp⟩
  | [], _ :: _, h, _, _ => by simp [pairAll] at h
  | _ :: _, [], h, _, _ => by simp [pairAll] at h

theorem pairAll_map_eq {α β : Type} {p : α → α → Bool} {f : α → β}
    (hp : ∀ a b, p a b = true → f a = f b) :
    ∀ {l l' : List α}, pairAll p l l' = true → l.map f = l'.map f
  | [], [], _ => rfl
  | a :: l, b :: l', h => by
    simp only [pairAll, Bool.and_eq_true] at h
    simp only [List.map_cons, hp a b h.1, pairAll_map_eq hp h.2]
  | [], _ :: _, h => by simp [pairAll] at h
  | _ :: _, [], h => by simp [pairAll] at h

/-! ## Guarded formulas modulo the axioms -/

mutual
/-- Guarded formulas equal modulo the axioms of `S`: the same formula with atoms that
    compare equal (`GAtom.eqv`). -/
def GF.eqv (S : ACSyms) : GF → GF → Bool
  | .ato a, .ato b => GAtom.eqv S a b
  | .disj gs, .disj hs => GF.eqvL S gs hs
  | .conj gs, .conj hs => GF.eqvL S gs hs
  | .guarded q xs as b, .guarded q' xs' as' b' =>
    decide (q = q') && decide (xs = xs') && pairAll (GAtom.eqv S) as as' && GF.eqv S b b'
  | _, _ => false

/-- Lists of guarded formulas equal modulo the axioms of `S`, position by position. -/
def GF.eqvL (S : ACSyms) : List GF → List GF → Bool
  | [], [] => true
  | g :: gs, h :: hs => GF.eqv S g h && GF.eqvL S gs hs
  | _, _ => false
end

variable {FN PN : Type} [PubConst PN] {ND : NDSpec}

/-- Atoms that compare equal modulo the axioms of a signature hold together. -/
theorem GAtom.eqv_sat_iff {sig : Signature} {tr : Trace FN PN sig.equations} {θ : Valuation FN PN}
    {a b : GAtom} (h : GAtom.eqv (sigSyms sig) a b = true) :
    Sat sig tr θ a.toFormula ↔ Sat sig tr θ b.toFormula := by
  cases a with
  | action fa i =>
    cases b with
    | action fb j =>
      simp only [GAtom.eqv, Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨rfl, hf⟩ := h
      simp only [GAtom.toFormula, Sat]
      rw [Fact.eqv_inst sig θ.msg hf]
    | _ => simp [GAtom.eqv] at h
  | eq s t =>
    cases b with
    | eq s' t' =>
      simp only [GAtom.eqv, Bool.and_eq_true] at h
      simp only [GAtom.toFormula, Sat]
      exact ⟨fun ha => .trans (.symm (Term.eqv_sig sig θ.msg h.1)) (.trans ha (Term.eqv_sig sig θ.msg h.2)),
        fun hb => .trans (Term.eqv_sig sig θ.msg h.1) (.trans hb (.symm (Term.eqv_sig sig θ.msg h.2)))⟩
    | _ => simp [GAtom.eqv] at h
  | less i j =>
    have : GAtom.less i j = b := by cases b <;> exact eq_of_beq h
    subst this; exact Iff.rfl
  | subterm s t =>
    have : GAtom.subterm s t = b := by cases b <;> exact eq_of_beq h
    subst this; exact Iff.rfl
  | teq i j =>
    have : GAtom.teq i j = b := by cases b <;> exact eq_of_beq h
    subst this; exact Iff.rfl

section Sat

variable {sig : Signature} {tr : Trace FN PN sig.equations}

theorem sat_bigAnd_atoms :
    ∀ {as bs : List GAtom}, pairAll (GAtom.eqv (sigSyms sig)) as bs = true → ∀ θ : Valuation FN PN,
      (Sat sig tr θ (bigAnd (as.map GAtom.toFormula)) ↔ Sat sig tr θ (bigAnd (bs.map GAtom.toFormula)))
  | [], [], _, _ => Iff.rfl
  | a :: as, b :: bs, h, θ => by
    simp only [pairAll, Bool.and_eq_true] at h
    simp only [bigAnd, List.map_cons, List.foldr_cons, Sat]
    exact and_congr (GAtom.eqv_sat_iff h.1) (sat_bigAnd_atoms h.2 θ)
  | [], _ :: _, h, _ => by simp [pairAll] at h
  | _ :: _, [], h, _ => by simp [pairAll] at h

theorem sat_qPrefix_congr (q : Quant) {φ ψ : Formula}
    (h : ∀ θ : Valuation FN PN, (Sat sig tr θ φ ↔ Sat sig tr θ ψ)) :
    ∀ (xs : List QVar) (θ : Valuation FN PN),
      (Sat sig tr θ (qPrefix q xs φ) ↔ Sat sig tr θ (qPrefix q xs ψ))
  | [], θ => by cases q <;> exact h θ
  | x :: xs, θ => by
    have ih := sat_qPrefix_congr q h xs
    cases q <;> cases x <;> simp only [qPrefix, List.foldr_cons, Sat]
    · exact forall_congr' fun u => imp_congr_right fun _ => ih _
    · exact forall_congr' fun r => ih _
    · exact exists_congr fun u => and_congr_right fun _ => ih _
    · exact exists_congr fun r => ih _

mutual
/-- **Guarded formulas that compare equal modulo the axioms of a signature hold together.** -/
theorem GF.eqv_sat : ∀ (g h : GF), GF.eqv (sigSyms sig) g h = true → ∀ θ : Valuation FN PN,
    (Sat sig tr θ g.toFormula ↔ Sat sig tr θ h.toFormula)
  | .ato a, .ato b, e, _ => by
    simp only [GF.eqv] at e
    simp only [GF.toFormula]
    exact GAtom.eqv_sat_iff e
  | .disj gs, .disj hs, e, θ => by
    simp only [GF.toFormula]
    exact (GF.eqvL_sat gs hs (by simpa [GF.eqv] using e) θ).1
  | .conj gs, .conj hs, e, θ => by
    simp only [GF.toFormula]
    exact (GF.eqvL_sat gs hs (by simpa [GF.eqv] using e) θ).2
  | .guarded q xs as b, .guarded q' xs' as' b', e, θ => by
    simp only [GF.eqv, Bool.and_eq_true, decide_eq_true_eq] at e
    obtain ⟨⟨⟨rfl, rfl⟩, has⟩, hb⟩ := e
    have ihb := GF.eqv_sat b b' hb
    cases q
    · simp only [GF.toFormula]
      exact sat_qPrefix_congr .all (fun θ' => by
        simp only [Sat]; exact imp_congr (sat_bigAnd_atoms has θ') (ihb θ')) xs θ
    · simp only [GF.toFormula]
      exact sat_qPrefix_congr .ex (fun θ' => by
        simp only [Sat]; exact and_congr (sat_bigAnd_atoms has θ') (ihb θ')) xs θ
  | .ato _, .disj _, e, _ | .ato _, .conj _, e, _ | .ato _, .guarded .., e, _
  | .disj _, .ato _, e, _ | .disj _, .conj _, e, _ | .disj _, .guarded .., e, _
  | .conj _, .ato _, e, _ | .conj _, .disj _, e, _ | .conj _, .guarded .., e, _
  | .guarded .., .ato _, e, _ | .guarded .., .disj _, e, _ | .guarded .., .conj _, e, _ => by
    simp [GF.eqv] at e

theorem GF.eqvL_sat : ∀ (gs hs : List GF), GF.eqvL (sigSyms sig) gs hs = true → ∀ θ : Valuation FN PN,
    (Sat sig tr θ (bigOr (gs.map (fun g => g.toFormula))) ↔
        Sat sig tr θ (bigOr (hs.map (fun g => g.toFormula)))) ∧
      (Sat sig tr θ (bigAnd (gs.map (fun g => g.toFormula))) ↔
        Sat sig tr θ (bigAnd (hs.map (fun g => g.toFormula))))
  | [], [], _, _ => ⟨Iff.rfl, Iff.rfl⟩
  | g :: gs, h :: hs, e, θ => by
    simp only [GF.eqvL, Bool.and_eq_true] at e
    have h1 := GF.eqv_sat g h e.1 θ
    have h2 := GF.eqvL_sat gs hs e.2 θ
    simp only [bigOr, bigAnd, List.map_cons, List.foldr_cons, Sat]
    exact ⟨or_congr h1 h2.1, and_congr h1 h2.2⟩
  | [], _ :: _, e, _ => by simp [GF.eqvL] at e
  | _ :: _, [], e, _ => by simp [GF.eqvL] at e
end

end Sat

/-! ## Systems modulo the axioms -/

/-- Nodes with the same variable and rule, and facts equal modulo the axioms of `S`. -/
def Node.eqv (S : ACSyms) (n n' : Node) : Bool :=
  decide (n.id = n'.id) && decide (n.ref = n'.ref) && Facts.eqv S n.premises n'.premises &&
    Facts.eqv S n.actions n'.actions && Facts.eqv S n.conclusions n'.conclusions

/-! ## Pending disjunctions up to the names of their local variables

The variables of the right sides of an alternative are local to it (`Alt.Holds` quantifies
them), and its pairs are a conjunction. Two alternatives that differ in the names of the
local variables, in the order of the pairs, and in left sides that are equal modulo the
axioms, hold together. -/

/-- A pair of `A` that the pair `q` is, up to the renaming `r` of the local variables: the
    sides equal modulo the axioms of `S`, and no variable in the renamed right side that the
    pair's own right side lacks. -/
def Alt.pairBy (S : ACSyms) (r : List (Var × Var)) (q p : TheoryTerm × TheoryTerm) : Bool :=
  Term.eqv S p.1 q.1 && Term.eqv S p.2 (q.2.substF (renM r)) &&
    (q.2.substF (renM r)).vars.all (fun v => decide (v ∈ p.2.vars))

/-- Every pair of `A'` is a pair of `A`, up to the renaming `r` of the local variables of
    `A'` (which keeps sorts) and with sides equal modulo the axioms of `S`. -/
def Alt.leBy (S : ACSyms) (r : List (Var × Var)) (A A' : Alt) : Bool :=
  r.all (fun p => decide (p.1.sort = p.2.sort)) &&
    A'.all (fun q => A.any (fun p => Alt.pairBy S r q p))

/-- A renaming for `Alt.leBy`, searched pair by pair: a pair of `A` with an equal left side
    whose right side is the renamed one (`Alt.pairBy`), the variables paired in their order. (Only an aid:
    `Alt.le` checks its answer with `Alt.leBy`.) -/
def Alt.search (S : ACSyms) (A : Alt) : Alt → List (Var × Var) → Option (List (Var × Var))
  | [], r => some r
  | q :: rest, r => A.findSome? fun p =>
      let r' := r ++ q.2.vars.zip p.2.vars
      if Alt.pairBy S r' q p then Alt.search S A rest r' else none

/-- `A'` is `A` without some of its pairs, up to the names of the local variables, the order
    of the pairs, and the axioms of `S` on the left sides. -/
def Alt.le (S : ACSyms) (A A' : Alt) : Bool :=
  -- (the pairs with a variable on the right first: they fix the renaming)
  let isVar : TheoryTerm × TheoryTerm → Bool := fun q => match q.2 with
    | .var _ => true
    | _ => false
  match Alt.search S A (A'.filter isVar ++ A'.filter (fun q => !isVar q)) [] with
  | some r => Alt.leBy S r A A'
  | none => false

/-- Pending disjunctions with the same number whose alternatives are the same up to
    `Alt.le`, each way and in any order. -/
def Disj.eqv (S : ACSyms) (D D' : Disj) : Bool :=
  decide (D.id = D'.id) && D.alts.all (fun A => D'.alts.any (fun A' => Alt.le S A A')) &&
    D'.alts.all (fun A' => D.alts.any (fun A => Alt.le S A' A))

/-- Interfaces equal modulo the axioms of `S`: terms that compare equal, position by
    position, and the same node variables. -/
def Iface.eqv (S : ACSyms) (ι ι' : Iface) : Bool :=
  pairAll (Term.eqv S) ι.tms ι'.tms && decide (ι.tps = ι'.tps)

/-- The prover keeps open formulas in a set. A renaming can exchange
    two members, for instance exclusions of a reveal for two principals.
    Try the common case of unchanged order before comparing as sets. -/
def GF.eqvSet (S : ACSyms) (gs hs : List GF) : Bool :=
  GF.eqvL S gs hs ||
    (hs.all (fun h => gs.any (fun g => GF.eqv S g h)) &&
     gs.all (fun g => hs.any (fun h => GF.eqv S g h)))

/-- **Systems equal modulo the axioms of `S`**: the same nodes position by
    position and the same set of formulas, with terms that compare equal; the same edges, chains and orderings; and the
    same pending disjunctions, position by position, up to the names of the local variables
    of their alternatives, the order of an alternative's pairs and of the alternatives, and
    the axioms on the left sides (`Disj.eqv`); and the same interface (`Iface.eqv`). -/
def System.eqv (S : ACSyms) (Γ Γ' : System) : Bool :=
  pairAll (Node.eqv S) Γ.nodes Γ'.nodes && decide (Γ.edges = Γ'.edges) &&
    decide (Γ.chains = Γ'.chains) && decide (Γ.less = Γ'.less) &&
    GF.eqvSet S Γ.formulas Γ'.formulas && pairAll (Disj.eqv S) Γ.disjs Γ'.disjs &&
    Iface.eqv S Γ.iface Γ'.iface

theorem GF.eqvL_mem {S : ACSyms} : ∀ {gs hs : List GF}, GF.eqvL S gs hs = true →
    ∀ h ∈ hs, ∃ g ∈ gs, GF.eqv S g h = true
  | [], [], _, h, hh => by cases hh
  | g :: gs, h' :: hs, e, h, hh => by
    simp only [GF.eqvL, Bool.and_eq_true] at e
    rcases List.mem_cons.1 hh with rfl | hh
    · exact ⟨g, List.mem_cons_self, e.1⟩
    · obtain ⟨g', hg', hp⟩ := GF.eqvL_mem e.2 h hh
      exact ⟨g', List.mem_cons_of_mem _ hg', hp⟩
  | [], _ :: _, e, _, _ => by simp [GF.eqvL] at e
  | _ :: _, [], e, _, _ => by simp [GF.eqvL] at e

theorem GF.eqvSet_mem {S : ACSyms} {gs hs : List GF} (e : GF.eqvSet S gs hs = true) :
    ∀ h ∈ hs, ∃ g ∈ gs, GF.eqv S g h = true := by
  simp only [GF.eqvSet, Bool.or_eq_true, Bool.and_eq_true, List.all_eq_true, List.any_eq_true] at e
  exact e.elim GF.eqvL_mem And.left

/-- A variable of an instance of a substitution, in a term where the substituted variable
    occurs. -/
theorem Term.mem_vars_substF {s : Var → TheoryTerm} {y z : Var} (hz : z ∈ (s y).vars) :
    ∀ t : TheoryTerm, y ∈ t.vars → z ∈ (t.substF s).vars := by
  intro t
  induction t using Term.ind' with
  | hvar x =>
    intro hy
    simp only [Term.vars_var, List.mem_singleton] at hy
    subst hy
    simpa [Term.substF] using hz
  | hconst c => intro hy; simp [Term.vars] at hy
  | happ f args ih =>
    intro hy
    simp only [Term.vars_app, List.mem_flatMap] at hy
    obtain ⟨a, ha, hya⟩ := hy
    simp only [Term.substF, Term.vars_app, List.mem_flatMap, List.mem_map]
    exact ⟨a.substF s, ⟨a, ha, rfl⟩, ih a ha hya⟩

/-- **The meaning of an alternative does not depend on the names of its local variables,
    on the order of its pairs, or on the form of its left sides modulo the axioms**: if
    every pair of `A'` is a pair of `A` up to these (`Alt.leBy`), then `A'` holds wherever
    `A` holds. -/
theorem Alt.leBy_holds {sig : Signature} {r : List (Var × Var)} {A A' : Alt}
    (h : Alt.leBy (sigSyms sig) r A A' = true) {θ : Semantics.GSubst FN PN}
    (hA : A.Holds sig θ) : A'.Holds sig θ := by
  simp only [Alt.leBy, Alt.pairBy, Bool.and_eq_true, List.all_eq_true, List.any_eq_true,
    decide_eq_true_eq] at h
  obtain ⟨hsort, hpairs⟩ := h
  obtain ⟨ρ, hρ, hirr, heq⟩ := hA
  -- the value of a renamed variable
  have hval : ∀ y : Var, ∃ y' : Var, renM r y = .var y' ∧ y'.sort = y.sort := by
    intro y
    unfold renM
    cases hy : assoc y r with
    | none => exact ⟨y, rfl, rfl⟩
    | some y' => exact ⟨y', rfl, (hsort (y, y') (assoc_mem hy)).symm⟩
  refine ⟨fun y => (renM r y).inst ρ, ?_, ?_, ?_⟩
  · intro y
    obtain ⟨y', hy', hs⟩ := hval y
    simp only [hy', Term.inst_var]
    exact hs ▸ hρ y'
  · intro q hq y hy
    obtain ⟨p, hp, _, hvars⟩ := hpairs q hq
    obtain ⟨y', hy', _⟩ := hval y
    simp only [hy', Term.inst_var]
    exact hirr p hp y' (hvars y' (Term.mem_vars_substF (by simp [hy', Term.vars_var]) q.2 hy))
  · intro q hq
    obtain ⟨p, hp, ⟨hp1, hp2⟩, _⟩ := hpairs q hq
    have h1 := Term.eqv_sound (sigAxioms sig) θ hp1
    have h3 := Term.eqv_sound (sigAxioms sig) ρ hp2
    rw [Term.inst_comp] at h3
    exact .trans (.symm h1) (.trans (heq p hp) h3)

theorem Alt.le_holds {sig : Signature} {A A' : Alt} (h : Alt.le (sigSyms sig) A A' = true)
    {θ : Semantics.GSubst FN PN} (hA : A.Holds sig θ) : A'.Holds sig θ := by
  unfold Alt.le at h
  dsimp only at h
  split at h
  · exact Alt.leBy_holds h hA
  · cases h

/-- **A model of a system is a model of a system equal to it modulo the axioms**, with the
    same graph and valuation. -/
theorem System.eqv_model {T : Theory} {Γ Γ' : System} {dg : DGraph FN PN} {θ : Valuation FN PN}
    (h : System.eqv (sigSyms T.sig) Γ Γ' = true) (hM : Model ND T Γ dg θ) : Model ND T Γ' dg θ := by
  simp only [System.eqv, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hn, he⟩, hc⟩, hl⟩, hf⟩, hd⟩, -⟩ := h
  refine { hM with holds := ?_ }
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n' hn'
    obtain ⟨n, hmem, hnn⟩ := pairAll_mem hn n' hn'
    simp only [Node.eqv, Bool.and_eq_true, decide_eq_true_eq] at hnn
    obtain ⟨⟨⟨⟨hid, href⟩, hp⟩, ha⟩, hcc⟩ := hnn
    obtain ⟨k, hk, hg⟩ := hM.holds.nodes n hmem
    refine ⟨k, hid ▸ hk, ?_⟩
    rw [hg]
    simp only [Node.inst, href, Facts.eqv_instC (sigAxioms T.sig) θ.msg hp,
      Facts.eqv_instC (sigAxioms T.sig) θ.msg ha, Facts.eqv_instC (sigAxioms T.sig) θ.msg hcc]
  · rw [← he]; exact hM.holds.edges
  · rw [← hc]; exact hM.holds.chains
  · rw [← hl]; exact hM.holds.less
  · intro g' hg'
    obtain ⟨g, hmem, hgg⟩ := GF.eqvSet_mem hf g' hg'
    exact (GF.eqv_sat g g' hgg θ).1 (hM.holds.formulas g hmem)
  · intro D' hD'
    obtain ⟨D, hmem, hDD⟩ := pairAll_mem hd D' hD'
    simp only [Disj.eqv, Bool.and_eq_true, List.all_eq_true, List.any_eq_true,
      decide_eq_true_eq] at hDD
    obtain ⟨A, hA, hH⟩ := hM.holds.disjs D hmem
    obtain ⟨A', hA', hle⟩ := hDD.1.2 A hA
    exact ⟨A', hA', Alt.le_holds hle hH⟩

/-- Systems that are equal modulo the axioms have one value of the interface. -/
theorem System.eqv_iface {T : Theory} {Γ Γ' : System} {θ : Valuation FN PN}
    (h : System.eqv (sigSyms T.sig) Γ Γ' = true) :
    Γ'.iface.val (sigSyms T.sig) θ = Γ.iface.val (sigSyms T.sig) θ := by
  simp only [System.eqv, Iface.eqv, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨-, htm, htp⟩ := h
  unfold Iface.val
  rw [htp, pairAll_map_eq (f := fun t => cn (sigSyms T.sig) (t.inst θ.msg))
    (fun a b hab => cn_eq_of_eqE (sigAxioms T.sig) (Term.eqv_sound (sigAxioms T.sig) θ.msg hab)) htm]

/-! ## The step -/

/-- **Discharge cases of a step by their siblings.** For each `(j, i, ρ)` in `refs`, the
    system of case `j`, with its message variables renamed by `ρ` (`renameStep`), is the
    system of case `i` modulo the axioms (`System.eqv`), and no reference discharges `i`.
    The cases that remain are those that no reference discharges, in their order. -/
def sameAsStep (S : ACSyms) (refs : List (Nat × Nat × List (Var × Var))) (Γs : List System) :
    Option (List System) :=
  if refs.all (fun r =>
      !(refs.any (fun r' => r'.1 == r.2.1)) &&
      match Γs[r.1]?, Γs[r.2.1]? with
      | some Γj, some Γi =>
        (match renameStep r.2.2 [] Γj with
          | some [Γ'] => System.eqv S Γ' Γi
          | _ => false)
      | _, _ => false) then
    some ((List.range Γs.length).filterMap fun k =>
      if refs.any (fun r => r.1 == k) then none else Γs[k]?)
  else none

theorem sameAsStep_complete {T : Theory} {refs : List (Nat × Nat × List (Var × Var))}
    {Γ : System} {Γs Γs' : List System} (hc : Complete FN PN ND T Γ Γs)
    (h : sameAsStep (sigSyms T.sig) refs Γs = some Γs') : Complete FN PN ND T Γ Γs' := by
  unfold sameAsStep at h
  split at h
  · rename_i hall
    cases h
    simp only [List.all_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at hall
    -- a case that no reference discharges remains
    have keep : ∀ k (Γk : System), Γs[k]? = some Γk → refs.any (fun r => r.1 == k) = false →
        Γk ∈ (List.range Γs.length).filterMap fun k =>
          if refs.any (fun r => r.1 == k) then none else Γs[k]? := by
      intro k Γk hk hno
      refine List.mem_filterMap.2 ⟨k, List.mem_range.2 ?_, by simp [hno, hk]⟩
      exact (List.getElem?_eq_some_iff.1 hk).1
    intro dg θ hM
    obtain ⟨Γ0, hΓ0, θ0, hM0, hι0⟩ := hc dg θ hM
    obtain ⟨k, hk⟩ := List.getElem?_of_mem hΓ0
    cases hany : refs.any (fun r => r.1 == k) with
    | false => exact ⟨Γ0, keep k Γ0 hk hany, θ0, hM0, hι0⟩
    | true =>
      obtain ⟨r, hr, hrk⟩ := List.any_eq_true.1 hany
      simp only [beq_iff_eq] at hrk
      obtain ⟨hno, hsys⟩ := hall r hr
      rw [hrk, hk] at hsys
      split at hsys
      · rename_i Γj Γi hj hi
        cases hj
        split at hsys
        · rename_i Γ' hren
          obtain ⟨Γ1, hΓ1, θ1, hM1, hι1⟩ :=
            renameStep_complete (FN := FN) (PN := PN) (T := T) hren dg θ0 hM0
          simp only [List.mem_singleton] at hΓ1
          subst hΓ1
          exact ⟨Γi, keep r.2.1 Γi hi hno, θ1, System.eqv_model hsys hM1,
            (System.eqv_iface hsys).trans (hι1.trans hι0)⟩
        · cases hsys
      · cases hsys
  · cases h

end Tamarin.Cert
