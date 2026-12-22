/-
  Free variables, and normal values.

  * A system's truth depends only on the values of the variables that occur in it
    (`System.holds_congr`). Steps that introduce fresh variables (opening an existential,
    inserting a renamed rule instance) are complete because of this: the model's valuation
    can be changed at the fresh variables without changing anything else.
  * Formulas compare messages modulo `E`, unification syntactically. For terms built from
    irreducible function symbols (`Term.irreducible`, as in the rules of the fragment), a
    normal valuation gives normal values (`Term.inst_irreducible`), and normal values that
    are equal modulo `E` are equal (`eq_of_eqE`), for subterm-convergent, confluent
    equations.
-/
import TamarinCertCore.Subst
import TamarinShared.Common

namespace Tamarin.Cert

open Tamarin.Semantics

set_option linter.unusedSimpArgs false

variable {FN PN : Type} [PubConst PN]

/-! ## Free variables of formulas -/

/-- The free message variables of a formula. -/
def _root_.Tamarin.Semantics.Formula.freeM : Formula → List Var
  | .action fa _ => fa.args.flatMap Term.vars
  | .eq a b => a.vars ++ b.vars
  | .subterm a b => a.vars ++ b.vars
  | .tless _ _ | .teq _ _ | .true | .false => []
  | .not f => f.freeM
  | .and f g | .or f g | .imp f g | .iff f g => f.freeM ++ g.freeM
  | .all (.msg x) f | .ex (.msg x) f => f.freeM.filter (· ≠ x)
  | .all (.time _) f | .ex (.time _) f => f.freeM

/-- The free timepoint variables of a formula. -/
def _root_.Tamarin.Semantics.Formula.freeT : Formula → List TimepointVar
  | .action _ i => [i]
  | .tless i j | .teq i j => [i, j]
  | .eq _ _ | .subterm _ _ | .true | .false => []
  | .not f => f.freeT
  | .and f g | .or f g | .imp f g | .iff f g => f.freeT ++ g.freeT
  | .all (.time i) f | .ex (.time i) f => f.freeT.filter (· ≠ i)
  | .all (.msg _) f | .ex (.msg _) f => f.freeT

theorem Term.inst_congr_vars {θ θ' : Semantics.GSubst FN PN} :
    ∀ t : TheoryTerm, (∀ x ∈ t.vars, θ x = θ' x) → t.inst θ = t.inst θ' := by
  intro t
  induction t using Term.ind' with
  | hvar x => intro h; simp [Term.inst_var, Term.inst_pub, Term.inst_app, h x (by simp [Term.vars_var, Term.vars_pub, Term.vars_app])]
  | hconst c => intro _; simp [Term.inst_var, Term.inst_pub, Term.inst_app]
  | happ f args ih =>
    intro h
    simp only [Term.inst_var, Term.inst_pub, Term.inst_app]
    congr 1
    exact List.map_congr_left (fun a ha => ih a ha (fun x hx => h x (by
      simp only [Term.vars_var, Term.vars_pub, Term.vars_app, List.mem_flatMap]; exact ⟨a, ha, hx⟩)))

theorem Fact.inst_congr_vars {E : List Equation} {θ θ' : Semantics.GSubst FN PN} (fa : Semantics.Fact TheoryTerm)
    (h : ∀ x ∈ fa.args.flatMap Term.vars, θ x = θ' x) : fa.inst E θ = fa.inst E θ' := by
  simp only [Semantics.Fact.inst]
  congr 1
  exact List.map_congr_left (fun t ht => by
    rw [Term.inst_congr_vars t (fun x hx => h x (by simp only [List.mem_flatMap]; exact ⟨t, ht, hx⟩))])

theorem Fact.instC_congr_vars {S : ACSyms} {θ θ' : Semantics.GSubst FN PN} (fa : Semantics.Fact TheoryTerm)
    (h : ∀ x ∈ fa.args.flatMap Term.vars, θ x = θ' x) : fa.instC S θ = fa.instC S θ' := by
  simp only [Semantics.Fact.instC]
  congr 1
  exact List.map_congr_left (fun t ht => by
    rw [Term.inst_congr_vars t (fun x hx => h x (by simp only [List.mem_flatMap]; exact ⟨t, ht, hx⟩))])

/-- Satisfaction depends only on the values of the free variables. -/
theorem Sat_congr_free {sig : Signature} (tr : Trace FN PN sig.equations) :
    ∀ (φ : Formula) (θ θ' : Valuation FN PN), (∀ x ∈ φ.freeM, θ.msg x = θ'.msg x) →
      (∀ i ∈ φ.freeT, θ.time i = θ'.time i) → (Sat sig tr θ φ ↔ Sat sig tr θ' φ) := by
  intro φ
  induction φ with
  | action fa i =>
    intro θ θ' hm ht
    simp only [Sat, Fact.inst_congr_vars fa (fun x hx => hm x (by simpa [Formula.freeM] using hx)),
      ht i (by simp [Formula.freeT])]
  | eq a b =>
    intro θ θ' hm _
    simp only [Sat]
    rw [Term.inst_congr_vars a (fun x hx => hm x (by simp [Formula.freeM, hx])),
      Term.inst_congr_vars b (fun x hx => hm x (by simp [Formula.freeM, hx]))]
  | subterm a b =>
    intro θ θ' hm _
    simp only [Sat]
    rw [Term.inst_congr_vars a (fun x hx => hm x (by simp [Formula.freeM, hx])),
      Term.inst_congr_vars b (fun x hx => hm x (by simp [Formula.freeM, hx]))]
  | tless i j =>
    intro θ θ' _ ht
    simp only [Sat, ht i (by simp [Formula.freeT]), ht j (by simp [Formula.freeT])]
  | teq i j =>
    intro θ θ' _ ht
    simp only [Sat, ht i (by simp [Formula.freeT]), ht j (by simp [Formula.freeT])]
  | true => intro _ _ _ _; simp [Sat]
  | false => intro _ _ _ _; simp [Sat]
  | not f ih =>
    intro θ θ' hm ht
    simp only [Sat, ih θ θ' (fun x hx => hm x (by simpa [Formula.freeM] using hx))
      (fun i hi => ht i (by simpa [Formula.freeT] using hi))]
  | and f g ihf ihg =>
    intro θ θ' hm ht
    simp only [Sat, ihf θ θ' (fun x hx => hm x (by simp [Formula.freeM, hx]))
      (fun i hi => ht i (by simp [Formula.freeT, hi])),
      ihg θ θ' (fun x hx => hm x (by simp [Formula.freeM, hx]))
      (fun i hi => ht i (by simp [Formula.freeT, hi]))]
  | or f g ihf ihg =>
    intro θ θ' hm ht
    simp only [Sat, ihf θ θ' (fun x hx => hm x (by simp [Formula.freeM, hx]))
      (fun i hi => ht i (by simp [Formula.freeT, hi])),
      ihg θ θ' (fun x hx => hm x (by simp [Formula.freeM, hx]))
      (fun i hi => ht i (by simp [Formula.freeT, hi]))]
  | imp f g ihf ihg =>
    intro θ θ' hm ht
    simp only [Sat, ihf θ θ' (fun x hx => hm x (by simp [Formula.freeM, hx]))
      (fun i hi => ht i (by simp [Formula.freeT, hi])),
      ihg θ θ' (fun x hx => hm x (by simp [Formula.freeM, hx]))
      (fun i hi => ht i (by simp [Formula.freeT, hi]))]
  | iff f g ihf ihg =>
    intro θ θ' hm ht
    simp only [Sat, ihf θ θ' (fun x hx => hm x (by simp [Formula.freeM, hx]))
      (fun i hi => ht i (by simp [Formula.freeT, hi])),
      ihg θ θ' (fun x hx => hm x (by simp [Formula.freeM, hx]))
      (fun i hi => ht i (by simp [Formula.freeT, hi]))]
  | all q f ih =>
    intro θ θ' hm ht
    cases q with
    | msg x =>
      simp only [Sat]
      refine forall_congr' (fun u => imp_congr_right (fun _ => ih _ _ ?_ ?_))
      · intro y hy
        simp only [Valuation.updMsg]
        by_cases hyx : y = x
        · simp [hyx]
        · simp only [hyx, ↓reduceIte]
          exact hm y (by simp [Formula.freeM, hy, hyx])
      · intro i hi; exact ht i (by simpa [Formula.freeT] using hi)
    | time j =>
      simp only [Sat]
      refine forall_congr' (fun q => ih _ _ ?_ ?_)
      · intro y hy; exact hm y (by simpa [Formula.freeM] using hy)
      · intro i hi
        simp only [Valuation.updTime]
        by_cases hij : i = j
        · simp [hij]
        · simp only [hij, ↓reduceIte]
          exact ht i (by simp [Formula.freeT, hi, hij])
  | ex q f ih =>
    intro θ θ' hm ht
    cases q with
    | msg x =>
      simp only [Sat]
      refine exists_congr (fun u => and_congr_right (fun _ => ih _ _ ?_ ?_))
      · intro y hy
        simp only [Valuation.updMsg]
        by_cases hyx : y = x
        · simp [hyx]
        · simp only [hyx, ↓reduceIte]
          exact hm y (by simp [Formula.freeM, hy, hyx])
      · intro i hi; exact ht i (by simpa [Formula.freeT] using hi)
    | time j =>
      simp only [Sat]
      refine exists_congr (fun q => ih _ _ ?_ ?_)
      · intro y hy; exact hm y (by simpa [Formula.freeM] using hy)
      · intro i hi
        simp only [Valuation.updTime]
        by_cases hij : i = j
        · simp [hij]
        · simp only [hij, ↓reduceIte]
          exact ht i (by simp [Formula.freeT, hi, hij])

/-! ## Variables of systems -/

def Node.varsM (n : Node) : List Var :=
  (n.premises ++ n.actions ++ n.conclusions).flatMap (fun fa => fa.args.flatMap Term.vars)

/-- The message variables of a system. -/
def System.varsM (Γ : System) : List Var :=
  Γ.nodes.flatMap Node.varsM ++ Γ.formulas.flatMap (fun g => g.toFormula.freeM) ++
    Γ.disjs.flatMap (fun D => D.alts.flatMap (fun A => A.flatMap (·.1.vars))) ++
    Γ.iface.tms.flatMap Term.vars

/-- Collect nested lists of variables directly onto the remaining
variables. Avoid materializing a list for every alternative and disjunction. -/
private def gather {α : Type} (f : α → List Var → List Var) (xs : List α) (tail : List Var) :=
  xs.foldr f tail

private theorem gather_eq {α : Type} {f : α → List Var → List Var} {g : α → List Var}
    (h : ∀ x acc, f x acc = g x ++ acc) (xs : List α) (tail : List Var) :
    gather f xs tail = xs.flatMap g ++ tail := by
  unfold gather
  induction xs with
  | nil => rfl
  | cons _ _ ih => rw [List.foldr_cons, h, ih, List.flatMap_cons, List.append_assoc]

private def factVarsOnto :=
  gather (fun (fa : Semantics.Fact TheoryTerm) acc => Term.varsList fa.args ++ acc)

private theorem factVarsOnto_eq (facts : List (Semantics.Fact TheoryTerm)) (tail : List Var) :
    factVarsOnto facts tail = facts.flatMap (fun fa => fa.args.flatMap Term.vars) ++ tail :=
  gather_eq (fun _ _ => by rw [Term.varsList_eq]) facts tail

private def nodeVarsOnto (n : Node) (tail : List Var) :=
  factVarsOnto n.premises (factVarsOnto n.actions (factVarsOnto n.conclusions tail))

private theorem nodeVarsOnto_eq (n : Node) (tail : List Var) :
    nodeVarsOnto n tail = n.varsM ++ tail := by
  simp only [nodeVarsOnto, factVarsOnto_eq, Node.varsM, List.flatMap_append, List.append_assoc]

private def collectVarsM (Γ : System) : List Var :=
  let alt := gather (fun (p : TheoryTerm × TheoryTerm) acc => p.1.vars ++ acc)
  let disj := gather (fun (D : Disj) => gather alt D.alts)
  let forms := gather (fun (g : GF) acc => g.toFormula.freeM ++ acc)
  gather nodeVarsOnto Γ.nodes (forms Γ.formulas (disj Γ.disjs (Term.varsList Γ.iface.tms)))

@[csimp] private theorem collectVarsM_eq : System.varsM = collectVarsM := by
  funext Γ
  simp only [collectVarsM, System.varsM, Term.varsList_eq, List.append_assoc]
  rw [gather_eq nodeVarsOnto_eq, gather_eq (g := fun g => g.toFormula.freeM) (by intros; rfl)]
  congr 2
  apply Eq.symm
  apply gather_eq
  intro D acc
  apply gather_eq
  intro A acc
  exact gather_eq (fun _ _ => rfl) A acc

/-- The timepoint variables of a system. -/
def System.varsT (Γ : System) : List TimepointVar :=
  Γ.nodes.map (·.id) ++ Γ.edges.flatMap (fun e => [e.1.1, e.2.1]) ++
    Γ.chains.flatMap (fun e => [e.1.1, e.2.1]) ++ Γ.less.flatMap (fun p => [p.1, p.2]) ++
    Γ.formulas.flatMap (fun g => g.toFormula.freeT) ++ Γ.iface.tps

/-- A single freshness query can stop at the first occurrence and need not
    assemble the list of all timepoints in the system. -/
def System.freshTime (Γ : System) (i : TimepointVar) : Bool :=
  !(Γ.nodes.any (fun n => n.id == i) ||
    Γ.edges.any (fun e => i == e.1.1 || i == e.2.1) ||
    Γ.chains.any (fun e => i == e.1.1 || i == e.2.1) ||
    Γ.less.any (fun p => i == p.1 || i == p.2) ||
    Γ.formulas.any (fun g => g.toFormula.freeT.contains i) ||
    Γ.iface.tps.contains i)

theorem System.freshTime_iff {Γ : System} {i : TimepointVar} :
    Γ.freshTime i = true ↔ i ∉ Γ.varsT := by
  simp only [System.freshTime, System.varsT, Bool.not_eq_true', ← Bool.not_eq_true,
    Bool.or_eq_true, List.any_eq_true, beq_iff_eq, List.contains_iff_mem, List.mem_append,
    List.mem_map, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]

/-! ## The value of an interface -/

/-- An interface's value depends only on its variables. -/
theorem Iface.val_congr {S : ACSyms} {θ θ' : Valuation FN PN} {ι : Iface}
    (hm : ∀ x ∈ ι.tms.flatMap Term.vars, θ.msg x = θ'.msg x)
    (ht : ∀ i ∈ ι.tps, θ.time i = θ'.time i) : ι.val S θ = ι.val S θ' := by
  unfold Iface.val
  congr 1
  · exact List.map_congr_left (fun t htm => by
      rw [Term.inst_congr_vars t (fun x hx => hm x (List.mem_flatMap.2 ⟨t, htm, hx⟩))])
  · exact List.map_congr_left ht

theorem System.mem_varsM_iface {Γ : System} {x : Var} (hx : x ∈ Γ.iface.tms.flatMap Term.vars) :
    x ∈ Γ.varsM := by
  simp only [System.varsM, List.mem_append]
  exact .inr hx

theorem System.mem_varsT_iface {Γ : System} {i : TimepointVar} (hi : i ∈ Γ.iface.tps) :
    i ∈ Γ.varsT := by
  simp only [System.varsT, List.mem_append]
  exact .inr hi

/-- Valuations that agree on a system's variables give its interface one value. -/
theorem System.iface_val_congr {S : ACSyms} {θ θ' : Valuation FN PN} {Γ : System}
    (hm : ∀ x ∈ Γ.varsM, θ.msg x = θ'.msg x) (ht : ∀ i ∈ Γ.varsT, θ.time i = θ'.time i) :
    Γ.iface.val S θ = Γ.iface.val S θ' :=
  Iface.val_congr (fun x hx => hm x (System.mem_varsM_iface hx))
    (fun i hi => ht i (System.mem_varsT_iface hi))

/-- A new timepoint for a node variable that is not the system's keeps the interface's value. -/
theorem System.iface_val_updTime {S : ACSyms} {θ : Valuation FN PN} {Γ : System} {j : TimepointVar}
    (hj : j ∉ Γ.varsT) (q : Rat) : Γ.iface.val S (θ.updTime j q) = Γ.iface.val S θ :=
  System.iface_val_congr (fun _ _ => rfl) (fun t ht => by
    show (if t = j then q else θ.time t) = θ.time t
    rw [ite_eq_right (fun e : t = j => hj (e ▸ ht))])

/-- The value of a substituted interface, when the substituted terms have the instances of
    the terms up to the axioms of `S`. -/
theorem Iface.val_substF {S : ACSyms} {AC : List Equation} (hax : ACAxioms S AC)
    {θ θ' : Valuation FN PN} {s : Var → TheoryTerm} {ι : Iface}
    (hm : ∀ t ∈ ι.tms, Semantics.EqE AC ((t.substF s).inst θ'.msg) (t.inst θ.msg))
    (ht : ∀ i ∈ ι.tps, θ'.time i = θ.time i) : (ι.substF s).val S θ' = ι.val S θ := by
  unfold Iface.val Iface.substF
  simp only [List.map_map]
  congr 1
  · exact List.map_congr_left (fun t htm => cn_eq_of_eqE hax (hm t htm))
  · exact List.map_congr_left ht

/-- The value of an interface with renamed node variables. -/
theorem Iface.val_substT {S : ACSyms} {θ θ' : Valuation FN PN} {r : TimepointVar → TimepointVar}
    {ι : Iface} (hm : ∀ x ∈ ι.tms.flatMap Term.vars, θ'.msg x = θ.msg x)
    (ht : ∀ i ∈ ι.tps, θ'.time (r i) = θ.time i) : (ι.substT r).val S θ' = ι.val S θ := by
  unfold Iface.val Iface.substT
  simp only [List.map_map]
  congr 1
  · exact List.map_congr_left (fun t htm => by
      rw [Term.inst_congr_vars t (fun x hx => hm x (List.mem_flatMap.2 ⟨t, htm, hx⟩))])
  · exact List.map_congr_left ht

theorem Node.inst_congr_vars {S : ACSyms} {θ θ' : Semantics.GSubst FN PN} (n : Node)
    (h : ∀ x ∈ n.varsM, θ x = θ' x) : n.inst S θ = n.inst S θ' := by
  simp only [Node.inst, Node.varsM, List.flatMap_append, List.mem_append] at h ⊢
  have hp := List.map_congr_left (l := n.premises) (f := (·.instC S θ)) (g := (·.instC S θ')) (fun fa hfa =>
    Fact.instC_congr_vars fa (fun x hx => h x (.inl (.inl (List.mem_flatMap.2 ⟨fa, hfa, hx⟩)))))
  have ha := List.map_congr_left (l := n.actions) (f := (·.instC S θ)) (g := (·.instC S θ')) (fun fa hfa =>
    Fact.instC_congr_vars fa (fun x hx => h x (.inl (.inr (List.mem_flatMap.2 ⟨fa, hfa, hx⟩)))))
  have hc := List.map_congr_left (l := n.conclusions) (f := (·.instC S θ)) (g := (·.instC S θ')) (fun fa hfa =>
    Fact.instC_congr_vars fa (fun x hx => h x (.inr (List.mem_flatMap.2 ⟨fa, hfa, hx⟩))))
  rw [hp, ha, hc]

theorem System.mem_varsT_node {Γ : System} {n : Node} (hn : n ∈ Γ.nodes) : n.id ∈ Γ.varsT := by
  simp only [System.varsT, List.mem_append]
  exact .inl (.inl (.inl (.inl (.inl (List.mem_map.2 ⟨n, hn, rfl⟩)))))

theorem System.mem_varsT_edge {Γ : System} {e : NodePos × NodePos} (he : e ∈ Γ.edges) :
    e.1.1 ∈ Γ.varsT ∧ e.2.1 ∈ Γ.varsT := by
  simp only [System.varsT, List.mem_append]
  exact ⟨.inl (.inl (.inl (.inl (.inr (List.mem_flatMap.2 ⟨e, he, by simp⟩))))),
    .inl (.inl (.inl (.inl (.inr (List.mem_flatMap.2 ⟨e, he, by simp⟩)))))⟩

theorem System.mem_varsT_chain {Γ : System} {e : NodePos × NodePos} (he : e ∈ Γ.chains) :
    e.1.1 ∈ Γ.varsT ∧ e.2.1 ∈ Γ.varsT := by
  simp only [System.varsT, List.mem_append]
  exact ⟨.inl (.inl (.inl (.inr (List.mem_flatMap.2 ⟨e, he, by simp⟩)))),
    .inl (.inl (.inl (.inr (List.mem_flatMap.2 ⟨e, he, by simp⟩))))⟩

theorem System.mem_varsT_less {Γ : System} {p : TimepointVar × TimepointVar} (hp : p ∈ Γ.less) :
    p.1 ∈ Γ.varsT ∧ p.2 ∈ Γ.varsT := by
  simp only [System.varsT, List.mem_append]
  exact ⟨.inl (.inl (.inr (List.mem_flatMap.2 ⟨p, hp, by simp⟩))),
    .inl (.inl (.inr (List.mem_flatMap.2 ⟨p, hp, by simp⟩)))⟩

theorem System.mem_varsM_disj {Γ : System} {D : Disj} (hD : D ∈ Γ.disjs) {A : Alt} (hA : A ∈ D.alts)
    {p : TheoryTerm × TheoryTerm} (hp : p ∈ A) {x : Var} (hx : x ∈ p.1.vars) : x ∈ Γ.varsM := by
  simp only [System.varsM, List.mem_append, List.mem_flatMap]
  exact .inl (.inr ⟨D, hD, A, hA, p, hp, hx⟩)

/-- **A system's truth depends only on its variables.** -/
theorem System.holds_congr {sig : Signature} {dg : DGraph FN PN} {θ θ' : Valuation FN PN}
    {Γ : System} (hm : ∀ x ∈ Γ.varsM, θ.msg x = θ'.msg x)
    (ht : ∀ i ∈ Γ.varsT, θ.time i = θ'.time i) (h : Γ.Holds dg sig θ) : Γ.Holds dg sig θ' := by
  have hT : ∀ i ∈ Γ.varsT, θ'.time i = θ.time i := fun i hi => (ht i hi).symm
  refine { nodes := ?_, edges := ?_, chains := ?_, less := ?_, formulas := ?_, disjs := ?_ }
  · intro n hn
    obtain ⟨k, hk, hg⟩ := h.nodes n hn
    refine ⟨k, ?_, ?_⟩
    · simp only [AtNode] at hk ⊢
      rw [← hk]; exact (ht n.id (System.mem_varsT_node hn)).symm
    · rw [hg, Node.inst_congr_vars n (fun x hx => hm x (by
        simp only [System.varsM, List.mem_append, List.mem_flatMap]; exact .inl (.inl (.inl ⟨n, hn, hx⟩))))]
  · intro e he
    obtain ⟨k, l, hk, hl, hd⟩ := h.edges e he
    refine ⟨k, l, ?_, ?_, hd⟩
    · simp only [AtNode] at hk ⊢
      rw [hT e.1.1 (System.mem_varsT_edge he).1]
      exact hk
    · simp only [AtNode] at hl ⊢
      rw [hT e.2.1 (System.mem_varsT_edge he).2]
      exact hl
  · intro e he
    obtain ⟨k, l, hk, hl, hd⟩ := h.chains e he
    refine ⟨k, l, ?_, ?_, hd⟩
    · simp only [AtNode] at hk ⊢
      rw [hT e.1.1 (System.mem_varsT_chain he).1]
      exact hk
    · simp only [AtNode] at hl ⊢
      rw [hT e.2.1 (System.mem_varsT_chain he).2]
      exact hl
  · intro p hp
    have := h.less p hp
    rw [hT p.1 (System.mem_varsT_less hp).1, hT p.2 (System.mem_varsT_less hp).2]
    exact this
  · intro g hg
    refine (Sat_congr_free _ _ θ θ' (fun x hx => hm x ?_) (fun i hi => ht i ?_)).1 (h.formulas g hg)
    · simp only [System.varsM, List.mem_append, List.mem_flatMap]; exact .inl (.inl (.inr ⟨g, hg, hx⟩))
    · simp only [System.varsT, List.mem_append, List.mem_flatMap]; exact .inl (.inr ⟨g, hg, hi⟩)
  · intro D hD
    refine Disj.holds_congr (fun A hA p hp => ?_) (h.disjs D hD)
    rw [Term.inst_congr_vars p.1 (fun x hx => hm x (System.mem_varsM_disj hD hA hp hx))]
    exact .refl _

/-! ## Normal values -/

section Normal

variable [DecidableEq FN] [DecidableEq PN]

/-- A term built from irreducible symbols has a normal value under a normal valuation. -/
theorem Term.inst_irreducible {sig : Signature} (hfr : SigCert sig)
    {θ : Semantics.GSubst FN PN} (hθ : ∀ x, Irreducible sig.equations (θ x)) :
    ∀ t : TheoryTerm, Term.irreducible sig t = true → Irreducible sig.equations (t.inst θ) := by
  have hl := hfr.hl
  rw [hfr.equations_eq] at hθ hl ⊢
  intro t
  induction t using Term.ind' with
  | hvar x => intro _; simp only [Term.inst_var, Term.inst_pub, Term.inst_app]; exact hθ x
  | hconst c => intro _; exact irreducible_atom hl (by simp [Term.inst_var, Term.inst_pub, Term.inst_app])
  | happ f args ih =>
    intro h
    simp only [Term.irreducible, Bool.and_eq_true, Bool.not_eq_true'] at h
    have hargs : ∀ a ∈ args, Term.irreducible sig a = true := by
      have key : ∀ l : List TheoryTerm, Term.irreducibleList sig l = true → ∀ a ∈ l, Term.irreducible sig a = true := by
        intro l
        induction l with
        | nil => intro _ a ha; cases ha
        | cons b l ihl =>
          intro hl a ha
          simp only [Term.irreducibleList, Bool.and_eq_true] at hl
          rcases List.mem_cons.1 ha with rfl | ha
          · exact hl.1
          · exact ihl hl.2 a ha
      exact key args h.2
    simp only [Term.inst_var, Term.inst_pub, Term.inst_app]
    refine irreducible_app hl (fun r hr => ?_) (fun m hm => ?_)
    · unfold Equation.grewrite?
      split
      · rename_i g ps he
        have hgf : g ≠ f := by
          intro hgf
          have hred : isReducible sig f = true :=
            (hfr.isReducible_iff f).2 ⟨r, hr, ps, by rw [he, hgf]⟩
          rw [hred] at h; cases h.1
        simp [hgf]
      · rfl
    · obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hm
      exact ih t ht (hargs t ht)

omit [PubConst PN] in
/-- Normal values that are equal modulo `E` are equal. -/
theorem eq_of_eqE {R : List Equation} (hsc : ∀ r ∈ R, r.subtermConvergent R = true)
    (hc : Confluent FN PN R) {a b : Msg FN PN} (ha : Irreducible R a) (hb : Irreducible R b)
    (h : Semantics.EqE R a b) : a = b := by
  have := (eqE_iff_nf hsc hc).1 ((TamarinDyLean.eqE_iff R).1 h)
  rw [← (nf_steps R a).eq_of_irreducible ha, ← (nf_steps R b).eq_of_irreducible hb]
  exact this

end Normal

end Tamarin.Cert
