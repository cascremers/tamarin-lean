/-
  Substitution, semantically, and blocks of quantifiers.

  Tamarin renames variables all the time: it opens an existential with fresh names (`k.1`),
  instantiates a universal with terms and node variables of the system, and inserts rule
  instances with fresh variables. The steps of the checker do the same, with the names that
  the certificate supplies. Their completeness rests on three facts proven here:
  * the substitution lemma in its semantic form, for message variables (`Sat_comp`) and for
    timepoint variables (`Sat_compT`): `φσ` holds under `θ` iff `φ` holds under `θ ∘ σ`,
    if `σ` captures no bound variable;
  * a block of universal quantifiers holds for every valuation that changes only its
    variables (`sat_qPrefix_all`), and a block of existentials for some
    (`sat_qPrefix_ex`);
  * the free variables of a block of quantifiers (`mem_freeM_qPrefix`).
-/
import TamarinCertCore.Free

namespace Tamarin.Cert

open Tamarin.Semantics

set_option linter.unusedSimpArgs false

variable {FN PN : Type} [PubConst PN]

/-! ## Message variables -/

/-- `θ ∘ s`: the valuation of the instances of `s`. -/
def _root_.Tamarin.Semantics.Valuation.comp (θ : Valuation FN PN) (s : Var → TheoryTerm) : Valuation FN PN :=
  { θ with msg := fun y => (s y).inst θ.msg }

theorem Term.inst_comp (θ : Semantics.GSubst FN PN) (s : Var → TheoryTerm) :
    ∀ t : TheoryTerm, (t.substF s).inst θ = t.inst (fun y => (s y).inst θ) := by
  intro t
  induction t using Term.ind' with
  | hvar x => simp [Term.substF, Term.inst_var, Term.inst_pub, Term.inst_app]
  | hconst c => simp [Term.substF, Term.inst_var, Term.inst_pub, Term.inst_app]
  | happ f args ih =>
    simp only [Term.substF, Term.inst_var, Term.inst_pub, Term.inst_app, List.map_map]
    congr 1
    exact List.map_congr_left (fun a ha => by simpa using ih a ha)

/-- The value of a renamed interface. -/
theorem Iface.val_rename {S : ACSyms} {θ θ' : Valuation FN PN} {s : Var → TheoryTerm}
    {r : TimepointVar → TimepointVar} {ι : Iface}
    (hm : ∀ x ∈ ι.tms.flatMap Term.vars, (s x).inst θ'.msg = θ.msg x)
    (ht : ∀ i ∈ ι.tps, θ'.time (r i) = θ.time i) :
    ((ι.substF s).substT r).val S θ' = ι.val S θ := by
  unfold Iface.val Iface.substT Iface.substF
  simp only [List.map_map]
  congr 1
  · exact List.map_congr_left (fun t htm => by
      show cn S ((t.substF s).inst θ'.msg) = _
      rw [Term.inst_comp, Term.inst_congr_vars t (fun x hx => hm x (List.mem_flatMap.2 ⟨t, htm, hx⟩))])
  · exact List.map_congr_left ht

theorem Fact.inst_comp {E : List Equation} (θ : Semantics.GSubst FN PN) (s : Var → TheoryTerm)
    (fa : Semantics.Fact TheoryTerm) : (fa.substF s).inst E θ = fa.inst E (fun y => (s y).inst θ) := by
  simp only [Semantics.Fact.substF, Semantics.Fact.inst, List.map_map]
  congr 1
  exact List.map_congr_left (fun t _ => by simp [Term.inst_comp])

theorem Fact.instC_comp {S : ACSyms} (θ : Semantics.GSubst FN PN) (s : Var → TheoryTerm)
    (fa : Semantics.Fact TheoryTerm) : (fa.substF s).instC S θ = fa.instC S (fun y => (s y).inst θ) := by
  simp only [Semantics.Fact.substF, Semantics.Fact.instC, List.map_map]
  congr 1
  exact List.map_congr_left (fun t _ => by simp [Term.inst_comp])

omit [PubConst PN] in
theorem shadow_time (s : Var → TheoryTerm) (i : TimepointVar) : shadow s (.time i) = s := by
  funext y; rfl

theorem comp_shadow_msg (θ : Valuation FN PN) (s : Var → TheoryTerm) (x : Var) (u : Msg FN PN)
    (hx : ∀ y, x ∈ (s y).vars → y = x) :
    (θ.updMsg x u).comp (shadow s (.msg x)) = (θ.comp s).updMsg x u := by
  simp only [Valuation.comp, Valuation.updMsg]
  congr 1
  funext y
  by_cases hy : y = x
  · subst hy; simp [shadow, Term.inst_var, Term.inst_pub, Term.inst_app]
  · simp only [shadow, hy, ↓reduceIte]
    exact Term.inst_upd _ (fun hm => hy (hx y hm))

/-- **The substitution lemma, semantically**, for message variables. -/
theorem Sat_comp {sig : Signature} (tr : Trace FN PN sig.equations) :
    ∀ (φ : Formula) (s : Var → TheoryTerm) (θ : Valuation FN PN),
      NoCap s φ → (Sat sig tr θ (φ.substF s) ↔ Sat sig tr (θ.comp s) φ) := by
  intro φ
  induction φ with
  | action fa i => intro s θ _; simp only [Formula.substF, Sat, Fact.inst_comp]; rfl
  | eq a b => intro s θ _; simp only [Formula.substF, Sat, Term.inst_comp]; rfl
  | subterm a b => intro s θ _; simp only [Formula.substF, Sat, Term.inst_comp]; rfl
  | tless i j => intro _ _ _; simp [Formula.substF, Sat, Valuation.comp]
  | teq i j => intro _ _ _; simp [Formula.substF, Sat, Valuation.comp]
  | true => intro _ _ _; simp [Formula.substF, Sat]
  | false => intro _ _ _; simp [Formula.substF, Sat]
  | not f ih =>
    intro s θ hc
    simp only [Formula.substF, Sat, ih s θ (fun x hx => hc x (by simpa [Formula.binders] using hx))]
  | and f g ihf ihg =>
    intro s θ hc
    simp only [Formula.substF, Sat,
      ihf s θ (fun x hx => hc x (by simp [Formula.binders, hx])),
      ihg s θ (fun x hx => hc x (by simp [Formula.binders, hx]))]
  | or f g ihf ihg =>
    intro s θ hc
    simp only [Formula.substF, Sat,
      ihf s θ (fun x hx => hc x (by simp [Formula.binders, hx])),
      ihg s θ (fun x hx => hc x (by simp [Formula.binders, hx]))]
  | imp f g ihf ihg =>
    intro s θ hc
    simp only [Formula.substF, Sat,
      ihf s θ (fun x hx => hc x (by simp [Formula.binders, hx])),
      ihg s θ (fun x hx => hc x (by simp [Formula.binders, hx]))]
  | iff f g ihf ihg =>
    intro s θ hc
    simp only [Formula.substF, Sat,
      ihf s θ (fun x hx => hc x (by simp [Formula.binders, hx])),
      ihg s θ (fun x hx => hc x (by simp [Formula.binders, hx]))]
  | all q f ih =>
    intro s θ hc
    cases q with
    | msg x =>
      have hcx : ∀ y, x ∈ (s y).vars → y = x := fun y hm => hc x (by simp [Formula.binders]) y hm
      have hc' : NoCap (shadow s (.msg x)) f := by
        intro z hz y hm
        simp only [shadow] at hm
        by_cases hy : y = x
        · subst hy; exact (by simpa [Term.vars_var, Term.vars_pub, Term.vars_app] using hm : z = y).symm
        · simp only [hy, ↓reduceIte] at hm
          exact hc z (by simp [Formula.binders, hz]) y hm
      simp only [Formula.substF, Sat]
      refine forall_congr' (fun u => imp_congr_right (fun _ => ?_))
      rw [ih _ _ hc', comp_shadow_msg θ s x u hcx]
    | time i =>
      simp only [Formula.substF, Sat, shadow_time]
      refine forall_congr' (fun q => ?_)
      rw [ih _ _ (fun z hz y hm => hc z (by simpa [Formula.binders] using hz) y hm)]
      rfl
  | ex q f ih =>
    intro s θ hc
    cases q with
    | msg x =>
      have hcx : ∀ y, x ∈ (s y).vars → y = x := fun y hm => hc x (by simp [Formula.binders]) y hm
      have hc' : NoCap (shadow s (.msg x)) f := by
        intro z hz y hm
        simp only [shadow] at hm
        by_cases hy : y = x
        · subst hy; exact (by simpa [Term.vars_var, Term.vars_pub, Term.vars_app] using hm : z = y).symm
        · simp only [hy, ↓reduceIte] at hm
          exact hc z (by simp [Formula.binders, hz]) y hm
      simp only [Formula.substF, Sat]
      refine exists_congr (fun u => and_congr_right (fun _ => ?_))
      rw [ih _ _ hc', comp_shadow_msg θ s x u hcx]
    | time i =>
      simp only [Formula.substF, Sat, shadow_time]
      refine exists_congr (fun q => ?_)
      rw [ih _ _ (fun z hz y hm => hc z (by simpa [Formula.binders] using hz) y hm)]
      rfl

/-! ## Timepoint variables -/

/-- Below a binder, the bound timepoint variable is not renamed. -/
def shadowT (r : TimepointVar → TimepointVar) : QVar → TimepointVar → TimepointVar
  | .time i, j => if j = i then j else r j
  | .msg _, j => r j

theorem shadowT_msg (r : TimepointVar → TimepointVar) (x : Var) : shadowT r (.msg x) = r := by
  funext j; rfl

def shadowAllT (r : TimepointVar → TimepointVar) (xs : List QVar) : TimepointVar → TimepointVar := xs.foldl shadowT r

/-- Rename the free timepoint variables of a formula. -/
def _root_.Tamarin.Semantics.Formula.substT (r : TimepointVar → TimepointVar) : Formula → Formula
  | .action fa i => .action fa (r i)
  | .eq a b => .eq a b
  | .subterm a b => .subterm a b
  | .tless i j => .tless (r i) (r j)
  | .teq i j => .teq (r i) (r j)
  | .true => .true
  | .false => .false
  | .not f => .not (f.substT r)
  | .and f g => .and (f.substT r) (g.substT r)
  | .or f g => .or (f.substT r) (g.substT r)
  | .imp f g => .imp (f.substT r) (g.substT r)
  | .iff f g => .iff (f.substT r) (g.substT r)
  | .all x f => .all x (f.substT (shadowT r x))
  | .ex x f => .ex x (f.substT (shadowT r x))

/-- The timepoint variables bound in a formula. -/
def _root_.Tamarin.Semantics.Formula.tbinders : Formula → List TimepointVar
  | .not f => f.tbinders
  | .and f g | .or f g | .imp f g | .iff f g => f.tbinders ++ g.tbinders
  | .all (.time i) f | .ex (.time i) f => i :: f.tbinders
  | .all (.msg _) f | .ex (.msg _) f => f.tbinders
  | _ => []

/-- No timepoint variable bound in `φ` is the image of another one. -/
def NoCapT (r : TimepointVar → TimepointVar) (φ : Formula) : Prop :=
  ∀ j ∈ φ.tbinders, ∀ i, r i = j → i = j

/-- `θ ∘ r` on timepoint variables. -/
def _root_.Tamarin.Semantics.Valuation.compT (θ : Valuation FN PN) (r : TimepointVar → TimepointVar) :
    Valuation FN PN :=
  { θ with time := fun i => θ.time (r i) }

omit [PubConst PN] in
theorem compT_shadow_time (θ : Valuation FN PN) (r : TimepointVar → TimepointVar) (j : TimepointVar) (q : Rat)
    (hj : ∀ i, r i = j → i = j) :
    (θ.updTime j q).compT (shadowT r (.time j)) = (θ.compT r).updTime j q := by
  simp only [Valuation.compT, Valuation.updTime]
  congr 1
  funext i
  by_cases hi : i = j
  · subst hi; simp [shadowT]
  · simp only [shadowT, hi, ↓reduceIte]
    have : r i ≠ j := fun e => hi (hj i e)
    simp [this]

/-- **The substitution lemma, semantically**, for timepoint variables. -/
theorem Sat_compT {sig : Signature} (tr : Trace FN PN sig.equations) :
    ∀ (φ : Formula) (r : TimepointVar → TimepointVar) (θ : Valuation FN PN),
      NoCapT r φ → (Sat sig tr θ (φ.substT r) ↔ Sat sig tr (θ.compT r) φ) := by
  intro φ
  induction φ with
  | action fa i => intro r θ _; simp only [Formula.substT, Sat]; rfl
  | eq a b => intro r θ _; simp only [Formula.substT, Sat]; rfl
  | subterm a b => intro r θ _; simp only [Formula.substT, Sat]; rfl
  | tless i j => intro _ _ _; simp [Formula.substT, Sat, Valuation.compT]
  | teq i j => intro _ _ _; simp [Formula.substT, Sat, Valuation.compT]
  | true => intro _ _ _; simp [Formula.substT, Sat]
  | false => intro _ _ _; simp [Formula.substT, Sat]
  | not f ih =>
    intro r θ hc
    simp only [Formula.substT, Sat, ih r θ (fun x hx => hc x (by simpa [Formula.tbinders] using hx))]
  | and f g ihf ihg =>
    intro r θ hc
    simp only [Formula.substT, Sat,
      ihf r θ (fun x hx => hc x (by simp [Formula.tbinders, hx])),
      ihg r θ (fun x hx => hc x (by simp [Formula.tbinders, hx]))]
  | or f g ihf ihg =>
    intro r θ hc
    simp only [Formula.substT, Sat,
      ihf r θ (fun x hx => hc x (by simp [Formula.tbinders, hx])),
      ihg r θ (fun x hx => hc x (by simp [Formula.tbinders, hx]))]
  | imp f g ihf ihg =>
    intro r θ hc
    simp only [Formula.substT, Sat,
      ihf r θ (fun x hx => hc x (by simp [Formula.tbinders, hx])),
      ihg r θ (fun x hx => hc x (by simp [Formula.tbinders, hx]))]
  | iff f g ihf ihg =>
    intro r θ hc
    simp only [Formula.substT, Sat,
      ihf r θ (fun x hx => hc x (by simp [Formula.tbinders, hx])),
      ihg r θ (fun x hx => hc x (by simp [Formula.tbinders, hx]))]
  | all q f ih =>
    intro r θ hc
    cases q with
    | time j =>
      have hcj : ∀ i, r i = j → i = j := fun i e => hc j (by simp [Formula.tbinders]) i e
      have hc' : NoCapT (shadowT r (.time j)) f := by
        intro k hk i e
        by_cases hi : i = j
        · subst hi; simp only [shadowT, ↓reduceIte] at e; exact e
        · simp only [shadowT, hi, ↓reduceIte] at e
          exact hc k (by simp [Formula.tbinders, hk]) i e
      simp only [Formula.substT, Sat]
      refine forall_congr' (fun q => ?_)
      rw [ih _ _ hc', compT_shadow_time θ r j q hcj]
    | msg x =>
      simp only [Formula.substT, Sat, shadowT_msg]
      refine forall_congr' (fun u => imp_congr_right (fun _ => ?_))
      rw [ih _ _ (fun z hz i e => hc z (by simpa [Formula.tbinders] using hz) i e)]
      rfl
  | ex q f ih =>
    intro r θ hc
    cases q with
    | time j =>
      have hcj : ∀ i, r i = j → i = j := fun i e => hc j (by simp [Formula.tbinders]) i e
      have hc' : NoCapT (shadowT r (.time j)) f := by
        intro k hk i e
        by_cases hi : i = j
        · subst hi; simp only [shadowT, ↓reduceIte] at e; exact e
        · simp only [shadowT, hi, ↓reduceIte] at e
          exact hc k (by simp [Formula.tbinders, hk]) i e
      simp only [Formula.substT, Sat]
      refine exists_congr (fun q => ?_)
      rw [ih _ _ hc', compT_shadow_time θ r j q hcj]
    | msg x =>
      simp only [Formula.substT, Sat, shadowT_msg]
      refine exists_congr (fun u => and_congr_right (fun _ => ?_))
      rw [ih _ _ (fun z hz i e => hc z (by simpa [Formula.tbinders] using hz) i e)]
      rfl

/-! ## Timepoint substitution in guarded formulas -/

def GAtom.substT (r : TimepointVar → TimepointVar) : GAtom → GAtom
  | .action fa i => .action fa (r i)
  | .eq a b => .eq a b
  | .subterm a b => .subterm a b
  | .less i j => .less (r i) (r j)
  | .teq i j => .teq (r i) (r j)

def GF.substT (r : TimepointVar → TimepointVar) : GF → GF
  | .ato a => .ato (a.substT r)
  | .disj gs => .disj (gs.map (fun g => g.substT r))
  | .conj gs => .conj (gs.map (fun g => g.substT r))
  | .guarded q xs as b =>
    .guarded q xs (as.map (GAtom.substT (shadowAllT r xs))) (b.substT (shadowAllT r xs))

theorem GAtom.toFormula_substT (r : TimepointVar → TimepointVar) (a : GAtom) :
    (a.substT r).toFormula = a.toFormula.substT r := by
  cases a <;> rfl

theorem foldr_and_substT (r : TimepointVar → TimepointVar) (fs : List Formula) :
    (fs.foldr Formula.and Formula.true).substT r =
      (fs.map (·.substT r)).foldr Formula.and Formula.true := by
  induction fs with
  | nil => rfl
  | cons f fs ih => simp [Formula.substT, ih]

theorem foldr_or_substT (r : TimepointVar → TimepointVar) (fs : List Formula) :
    (fs.foldr Formula.or Formula.false).substT r =
      (fs.map (·.substT r)).foldr Formula.or Formula.false := by
  induction fs with
  | nil => rfl
  | cons f fs ih => simp [Formula.substT, ih]

theorem qPrefix_substT (q : Quant) (F : Formula) :
    ∀ (xs : List QVar) (r : TimepointVar → TimepointVar),
      (qPrefix q xs F).substT r = qPrefix q xs (F.substT (shadowAllT r xs)) := by
  intro xs
  induction xs with
  | nil => intro r; cases q <;> rfl
  | cons x xs ih =>
    intro r
    cases q
    · have := ih (shadowT r x)
      simp only [qPrefix] at this ⊢
      simp only [List.foldr_cons, Formula.substT, this, shadowAllT, List.foldl_cons]
    · have := ih (shadowT r x)
      simp only [qPrefix] at this ⊢
      simp only [List.foldr_cons, Formula.substT, this, shadowAllT, List.foldl_cons]

/-- Renaming in a guarded formula is renaming in its formula. -/
theorem GF.toFormula_substT (r : TimepointVar → TimepointVar) :
    ∀ g : GF, (g.substT r).toFormula = g.toFormula.substT r := by
  intro g
  induction g using GF.ind' generalizing r with
  | hato a => simp [GF.substT, GF.toFormula, GAtom.toFormula_substT]
  | hdisj gs ih =>
    simp only [GF.substT, GF.toFormula, bigOr, foldr_or_substT, List.map_map]
    congr 1
    exact List.map_congr_left (fun g hg => by simp [ih g hg])
  | hconj gs ih =>
    simp only [GF.substT, GF.toFormula, bigAnd, foldr_and_substT, List.map_map]
    congr 1
    exact List.map_congr_left (fun g hg => by simp [ih g hg])
  | hg q xs as b ih =>
    cases q
    · simp only [GF.substT, GF.toFormula, qPrefix_substT, Formula.substT, bigAnd,
        foldr_and_substT, List.map_map, ih]
      congr 3
      exact List.map_congr_left (fun a _ => by simp [GAtom.toFormula_substT])
    · simp only [GF.substT, GF.toFormula, qPrefix_substT, Formula.substT, bigAnd,
        foldr_and_substT, List.map_map, ih]
      congr 3
      exact List.map_congr_left (fun a _ => by simp [GAtom.toFormula_substT])

/-- Substituting message variables keeps the bound timepoint variables. -/
theorem tbinders_substF (s : Var → TheoryTerm) : ∀ φ : Formula, (φ.substF s).tbinders = φ.tbinders := by
  intro φ
  induction φ generalizing s with
  | not f ih => simp [Formula.substF, Formula.tbinders, ih]
  | and f g ihf ihg => simp [Formula.substF, Formula.tbinders, ihf, ihg]
  | or f g ihf ihg => simp [Formula.substF, Formula.tbinders, ihf, ihg]
  | imp f g ihf ihg => simp [Formula.substF, Formula.tbinders, ihf, ihg]
  | iff f g ihf ihg => simp [Formula.substF, Formula.tbinders, ihf, ihg]
  | all q f ih => cases q <;> simp [Formula.substF, Formula.tbinders, ih]
  | ex q f ih => cases q <;> simp [Formula.substF, Formula.tbinders, ih]
  | _ => rfl

/-- Both substitutions at once: `φσ` with `σ = (s, r)` holds under `θ` iff `φ` holds under
    `θ ∘ σ`. -/
theorem Sat_comp2 {sig : Signature} (tr : Trace FN PN sig.equations) (φ : Formula) (s : Var → TheoryTerm)
    (r : TimepointVar → TimepointVar) (θ : Valuation FN PN) (hc : NoCap s φ) (hcT : NoCapT r φ) :
    Sat sig tr θ ((φ.substF s).substT r) ↔ Sat sig tr ((θ.compT r).comp s) φ := by
  rw [Sat_compT tr _ r θ (by unfold NoCapT; rw [tbinders_substF]; exact hcT), Sat_comp tr φ s _ hc]

/-! ## Blocks of quantifiers -/

/-- `θw` differs from `θ` at most at the variables `xs`, where it respects sorts. -/
def UpdAt (sig : Signature) (θ θw : Valuation FN PN) (xs : List QVar) : Prop :=
  (∀ y, QVar.msg y ∉ xs → θw.msg y = θ.msg y) ∧ (∀ i, QVar.time i ∉ xs → θw.time i = θ.time i) ∧
  (∀ x, QVar.msg x ∈ xs → InDomain sig x.sort (θw.msg x))

omit [PubConst PN] in
theorem valuation_ext {θ θ' : Valuation FN PN} (hm : ∀ y, θ.msg y = θ'.msg y)
    (ht : ∀ i, θ.time i = θ'.time i) : θ = θ' := by
  cases θ; cases θ'
  simp only [Valuation.mk.injEq]
  exact ⟨funext hm, funext ht⟩

/-- A block of universal quantifiers holds for every valuation that changes only its
    variables. -/
theorem sat_qPrefix_all {sig : Signature} (tr : Trace FN PN sig.equations) (φ : Formula) :
    ∀ (xs : List QVar) (θ θw : Valuation FN PN), Sat sig tr θ (qPrefix .all xs φ) →
      UpdAt sig θ θw xs → Sat sig tr θw φ := by
  intro xs
  induction xs with
  | nil =>
    intro θ θw h hu
    have : θw = θ := valuation_ext (fun y => hu.1 y (by simp)) (fun i => hu.2.1 i (by simp))
    rw [this]; exact h
  | cons x xs ih =>
    intro θ θw h hu
    cases x with
    | msg v =>
      have h' : Sat sig tr (θ.updMsg v (θw.msg v)) (qPrefix .all xs φ) :=
        h (θw.msg v) (hu.2.2 v (by simp))
      refine ih _ θw h' ⟨?_, ?_, ?_⟩
      · intro y hy
        simp only [Valuation.updMsg]
        by_cases hyv : y = v
        · subst hyv; simp
        · simp only [hyv, ↓reduceIte]
          exact hu.1 y (by simp [hy, hyv])
      · intro i hi; exact hu.2.1 i (by simp [hi])
      · intro z hz; exact hu.2.2 z (by simp [hz])
    | time j =>
      have h' : Sat sig tr (θ.updTime j (θw.time j)) (qPrefix .all xs φ) := h (θw.time j)
      refine ih _ θw h' ⟨?_, ?_, ?_⟩
      · intro y hy; exact hu.1 y (by simp [hy])
      · intro i hi
        simp only [Valuation.updTime]
        by_cases hij : i = j
        · subst hij; simp
        · simp only [hij, ↓reduceIte]
          exact hu.2.1 i (by simp [hi, hij])
      · intro z hz; exact hu.2.2 z (by simp [hz])

/-- A block of existential quantifiers holds for some valuation that changes only its
    variables. -/
theorem sat_qPrefix_ex {sig : Signature} (tr : Trace FN PN sig.equations) (φ : Formula) :
    ∀ (xs : List QVar) (θ : Valuation FN PN), Sat sig tr θ (qPrefix .ex xs φ) →
      ∃ θw, UpdAt sig θ θw xs ∧ Sat sig tr θw φ := by
  intro xs
  induction xs with
  | nil =>
    intro θ h
    exact ⟨θ, ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ h => by cases h⟩, h⟩
  | cons x xs ih =>
    intro θ h
    cases x with
    | msg v =>
      obtain ⟨u, hu, h'⟩ := (h : ∃ u, InDomain sig v.sort u ∧ Sat sig tr (θ.updMsg v u) (qPrefix .ex xs φ))
      obtain ⟨θw, hw, hs⟩ := ih _ h'
      refine ⟨θw, ⟨?_, ?_, ?_⟩, hs⟩
      · intro y hy
        have hyv : y ≠ v := fun e => hy (by simp [e])
        rw [hw.1 y (fun m => hy (List.mem_cons_of_mem _ m))]
        simp [Valuation.updMsg, hyv]
      · intro i hi
        rw [hw.2.1 i (fun m => hi (List.mem_cons_of_mem _ m))]
        rfl
      · intro z hz
        by_cases hzx : QVar.msg z ∈ xs
        · exact hw.2.2 z hzx
        · have hzv : z = v := by
            rcases List.mem_cons.1 hz with e | e
            · exact QVar.msg.inj e
            · exact absurd e hzx
          subst hzv
          rw [hw.1 z hzx]
          simpa [Valuation.updMsg] using hu
    | time j =>
      obtain ⟨q, h'⟩ := (h : ∃ q, Sat sig tr (θ.updTime j q) (qPrefix .ex xs φ))
      obtain ⟨θw, hw, hs⟩ := ih _ h'
      refine ⟨θw, ⟨?_, ?_, ?_⟩, hs⟩
      · intro y hy
        rw [hw.1 y (fun m => hy (List.mem_cons_of_mem _ m))]
        rfl
      · intro i hi
        have hij : i ≠ j := fun e => hi (by simp [e])
        rw [hw.2.1 i (fun m => hi (List.mem_cons_of_mem _ m))]
        simp [Valuation.updTime, hij]
      · intro z hz
        have hz' : QVar.msg z ∈ xs := by
          rcases List.mem_cons.1 hz with e | e
          · cases e
          · exact e
        exact hw.2.2 z hz'

/-- The free variables of a block of quantifiers: those of its body, except its own. -/
theorem mem_freeM_qPrefix (q : Quant) (φ : Formula) (z : Var) (hz : z ∈ φ.freeM) :
    ∀ xs : List QVar, QVar.msg z ∉ xs → z ∈ (qPrefix q xs φ).freeM := by
  intro xs
  induction xs with
  | nil => intro _; cases q <;> exact hz
  | cons x xs ih =>
    intro hx
    have h := ih (fun m => hx (List.mem_cons_of_mem _ m))
    cases q <;> cases x with
    | msg v =>
      have hzv : z ≠ v := fun e => hx (by simp [e])
      simp only [qPrefix, List.foldr_cons, Formula.freeM, List.mem_filter] at h ⊢
      exact ⟨h, by simpa using hzv⟩
    | time j =>
      simp only [qPrefix, List.foldr_cons, Formula.freeM] at h ⊢
      exact h

theorem mem_freeT_qPrefix (q : Quant) (φ : Formula) (i : TimepointVar) (hi : i ∈ φ.freeT) :
    ∀ xs : List QVar, QVar.time i ∉ xs → i ∈ (qPrefix q xs φ).freeT := by
  intro xs
  induction xs with
  | nil => intro _; cases q <;> exact hi
  | cons x xs ih =>
    intro hx
    have h := ih (fun m => hx (List.mem_cons_of_mem _ m))
    cases q <;> cases x with
    | time j =>
      have hij : i ≠ j := fun e => hx (by simp [e])
      simp only [qPrefix, List.foldr_cons, Formula.freeT, List.mem_filter] at h ⊢
      exact ⟨h, by simpa using hij⟩
    | msg v =>
      simp only [qPrefix, List.foldr_cons, Formula.freeT] at h ⊢
      exact h

end Tamarin.Cert
