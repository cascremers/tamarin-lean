/-
  Substitutions in formulas, guarded formulas and constraint systems.

  Many reduction steps apply a substitution to the whole system: a unifier (`S≈`), or the
  identification of two variables. Such a step is complete when every model is, modulo the
  axioms, an instance of the substitution, because a model of the substituted system is
  then at hand (`System.holds_substF_comp`, `Model.unify`, `Cert/AC/Unify.lean`). Formulas bind variables by name (`Cert/Guarded.lean`), so the
  substitution skips bound variables, and it must not capture: no variable bound in a
  formula may occur in the image of the substitution (`NoCap`, checked by `capFree`).
-/
import TamarinCertCore.System

namespace Tamarin.Cert

open Tamarin.Semantics

set_option linter.unusedSimpArgs false

/-! ## Substitutions as functions -/

def _root_.Tamarin.Semantics.Term.substF (s : Var → TheoryTerm) : TheoryTerm → TheoryTerm
  | .var x => s x
  | .pub c => .pub c
  | .app f args => .app f (args.map (fun a => a.substF s))

/- A substitution often changes very few variables in a large system. Return
   none for unchanged terms and argument lists so that their parents can
   reuse them. Borrow both inputs to avoid reference count updates while
   traversing unchanged subtrees. Only compare variables. -/
mutual
  private def substChange (s : @& (Var → TheoryTerm)) : @& TheoryTerm → Option TheoryTerm
    | .var x =>
      let t := s x
      match t with
      | .var y => if withPtrEq x y (fun _ => x == y) (by intro h; simp [h]) then none else some t
      | _ => some t
    | .pub _ => none
    | .app f ts => (substArgs s ts).map (.app f)
  private def substArgs (s : @& (Var → TheoryTerm)) : @& List TheoryTerm → Option (List TheoryTerm)
    | [] => none
    | t :: ts =>
      let u := substChange s t
      let us := substArgs s ts
      match u, us with
      | none, none => none
      | _, _ => some (u.getD t :: us.getD ts)
end

private def substShared (s : Var → TheoryTerm) (t : TheoryTerm) := (substChange s t).getD t

private theorem substArgs_eq (s : Var → TheoryTerm) (ts : List TheoryTerm) :
    (substArgs s ts).getD ts = ts.map (substShared s) := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    rw [List.map_cons, ← ih, substArgs, substShared]
    cases substChange s t <;> cases substArgs s ts <;> rfl

@[csimp] private theorem substShared_eq : Term.substF = substShared := by
  funext s t
  induction t using Term.ind' with
  | hvar x =>
    simp only [Term.substF, substShared, substChange, withPtrEq]
    cases s x <;> simp
    split <;> simp_all
  | hconst => simp [Term.substF, substShared, substChange]
  | happ f ts ih =>
    rw [Term.substF, List.map_congr_left ih, ← substArgs_eq, substShared, substChange]
    cases substArgs s ts <;> rfl

def _root_.Tamarin.Semantics.Fact.substF (s : Var → TheoryTerm) (fa : Semantics.Fact TheoryTerm) : Semantics.Fact TheoryTerm :=
  ⟨fa.name, fa.persistent, fa.args.map (·.substF s)⟩

private def substFactShared (s : Var → TheoryTerm) (fa : Semantics.Fact TheoryTerm) :
    Semantics.Fact TheoryTerm :=
  match substArgs s fa.args with
  | none => fa
  | some args => { fa with args }

@[csimp] private theorem substFactShared_eq : Semantics.Fact.substF = substFactShared := by
  funext s fa
  rw [Semantics.Fact.substF, substShared_eq, ← substArgs_eq, substFactShared]
  cases substArgs s fa.args <;> rfl

/-- Below a binder, the bound message variable is not substituted. -/
def shadow (s : Var → TheoryTerm) : QVar → Var → TheoryTerm
  | .msg x, y => if y = x then .var y else s y
  | .time _, y => s y

/-- Below a block of binders. -/
def shadowAll (s : Var → TheoryTerm) (xs : List QVar) : Var → TheoryTerm := xs.foldl shadow s

def _root_.Tamarin.Semantics.Formula.substF (s : Var → TheoryTerm) : Formula → Formula
  | .action fa i => .action (fa.substF s) i
  | .eq a b => .eq (a.substF s) (b.substF s)
  | .subterm a b => .subterm (a.substF s) (b.substF s)
  | .tless i j => .tless i j
  | .teq i j => .teq i j
  | .true => .true
  | .false => .false
  | .not f => .not (f.substF s)
  | .and f g => .and (f.substF s) (g.substF s)
  | .or f g => .or (f.substF s) (g.substF s)
  | .imp f g => .imp (f.substF s) (g.substF s)
  | .iff f g => .iff (f.substF s) (g.substF s)
  | .all x f => .all x (f.substF (shadow s x))
  | .ex x f => .ex x (f.substF (shadow s x))

/-- The message variables bound in a formula. -/
def _root_.Tamarin.Semantics.Formula.binders : Formula → List Var
  | .not f => f.binders
  | .and f g | .or f g | .imp f g | .iff f g => f.binders ++ g.binders
  | .all (.msg x) f | .ex (.msg x) f => x :: f.binders
  | .all (.time _) f | .ex (.time _) f => f.binders
  | _ => []

/-- No variable bound in `φ` occurs in an image of `s`, except as the image of itself. -/
def NoCap (s : Var → TheoryTerm) (φ : Formula) : Prop :=
  ∀ x ∈ φ.binders, ∀ y, x ∈ (s y).vars → y = x

variable {FN PN : Type} [PubConst PN]

/-- The value of a term does not depend on a variable that does not occur in it. -/
theorem Term.inst_upd {θ : Semantics.GSubst FN PN} {x : Var} {u : Msg FN PN} :
    ∀ t : TheoryTerm, x ∉ t.vars → t.inst (fun y => if y = x then u else θ y) = t.inst θ := by
  intro t
  induction t using Term.ind' with
  | hvar y =>
    intro h
    simp only [Term.vars_var, Term.vars_pub, Term.vars_app, List.mem_singleton] at h
    simp only [Term.inst_var, Term.inst_pub, Term.inst_app]
    simp only [show ¬ y = x from fun e => h e.symm, ↓reduceIte]
  | hconst c => intro _; simp [Term.inst_var, Term.inst_pub, Term.inst_app]
  | happ f args ih =>
    intro h
    simp only [Term.inst_var, Term.inst_pub, Term.inst_app]
    congr 1
    refine List.map_congr_left (fun a ha => ih a ha ?_)
    intro hx
    exact h (by simp only [Term.vars_var, Term.vars_pub, Term.vars_app, List.mem_flatMap]; exact ⟨a, ha, hx⟩)

/-! ## Guarded formulas -/

def GAtom.substF (s : Var → TheoryTerm) : GAtom → GAtom
  | .action fa i => .action (fa.substF s) i
  | .eq a b => .eq (a.substF s) (b.substF s)
  | .subterm a b => .subterm (a.substF s) (b.substF s)
  | .less i j => .less i j
  | .teq i j => .teq i j

def GF.substF (s : Var → TheoryTerm) : GF → GF
  | .ato a => .ato (a.substF s)
  | .disj gs => .disj (gs.map (fun g => g.substF s))
  | .conj gs => .conj (gs.map (fun g => g.substF s))
  | .guarded q xs as b =>
    .guarded q xs (as.map (GAtom.substF (shadowAll s xs))) (b.substF (shadowAll s xs))

theorem GAtom.toFormula_substF (s : Var → TheoryTerm) (a : GAtom) :
    (a.substF s).toFormula = a.toFormula.substF s := by
  cases a <;> rfl

theorem foldr_and_substF (s : Var → TheoryTerm) (fs : List Formula) :
    (fs.foldr Formula.and Formula.true).substF s =
      (fs.map (·.substF s)).foldr Formula.and Formula.true := by
  induction fs with
  | nil => rfl
  | cons f fs ih => simp [Formula.substF, ih]

theorem foldr_or_substF (s : Var → TheoryTerm) (fs : List Formula) :
    (fs.foldr Formula.or Formula.false).substF s =
      (fs.map (·.substF s)).foldr Formula.or Formula.false := by
  induction fs with
  | nil => rfl
  | cons f fs ih => simp [Formula.substF, ih]

theorem qPrefix_substF (q : Quant) (F : Formula) :
    ∀ (xs : List QVar) (s : Var → TheoryTerm),
      (qPrefix q xs F).substF s = qPrefix q xs (F.substF (shadowAll s xs)) := by
  intro xs
  induction xs with
  | nil => intro s; cases q <;> rfl
  | cons x xs ih =>
    intro s
    cases q
    · have := ih (shadow s x)
      simp only [qPrefix] at this ⊢
      simp only [List.foldr_cons, Formula.substF, this, shadowAll, List.foldl_cons]
    · have := ih (shadow s x)
      simp only [qPrefix] at this ⊢
      simp only [List.foldr_cons, Formula.substF, this, shadowAll, List.foldl_cons]

/-- Substituting in a guarded formula is substituting in its formula. -/
theorem GF.toFormula_substF (s : Var → TheoryTerm) :
    ∀ g : GF, (g.substF s).toFormula = g.toFormula.substF s := by
  intro g
  induction g using GF.ind' generalizing s with
  | hato a => simp [GF.substF, GF.toFormula, GAtom.toFormula_substF]
  | hdisj gs ih =>
    simp only [GF.substF, GF.toFormula, bigOr, foldr_or_substF, List.map_map]
    congr 1
    exact List.map_congr_left (fun g hg => by simp [ih g hg])
  | hconj gs ih =>
    simp only [GF.substF, GF.toFormula, bigAnd, foldr_and_substF, List.map_map]
    congr 1
    exact List.map_congr_left (fun g hg => by simp [ih g hg])
  | hg q xs as b ih =>
    cases q
    · simp only [GF.substF, GF.toFormula, qPrefix_substF, Formula.substF, bigAnd,
        foldr_and_substF, List.map_map, ih]
      congr 3
      exact List.map_congr_left (fun a _ => by simp [GAtom.toFormula_substF])
    · simp only [GF.substF, GF.toFormula, qPrefix_substF, Formula.substF, bigAnd,
        foldr_and_substF, List.map_map, ih]
      congr 3
      exact List.map_congr_left (fun a _ => by simp [GAtom.toFormula_substF])

/-! ## Constraint systems -/

def Node.substF (s : Var → TheoryTerm) (n : Node) : Node :=
  { n with premises := n.premises.map (·.substF s), actions := n.actions.map (·.substF s),
           conclusions := n.conclusions.map (·.substF s) }

/-- Apply a substitution to the left sides of a pending disjunction (the right sides are over
    the alternatives' own variables). -/
def Disj.substL (s : Var → TheoryTerm) (D : Disj) : Disj :=
  { D with alts := D.alts.map (fun A => A.map (fun p => (p.1.substF s, p.2))) }

/-- A disjunction's truth depends on the values of its left sides modulo the axioms only. -/
theorem Disj.holds_congr {sig : Signature} {θ θ' : Semantics.GSubst FN PN} {D : Disj}
    (h : ∀ A ∈ D.alts, ∀ p ∈ A, Semantics.EqE sig.acEquations (p.1.inst θ') (p.1.inst θ))
    (hD : ∃ A ∈ D.alts, A.Holds sig θ) : ∃ A ∈ D.alts, A.Holds sig θ' := by
  obtain ⟨A, hA, ρ, hρ, hn, hp⟩ := hD
  exact ⟨A, hA, ρ, hρ, hn, fun p hp' => (h A hA p hp').trans (hp p hp')⟩

theorem Disj.holds_substL {sig : Signature} {θ θ' : Semantics.GSubst FN PN} {s : Var → TheoryTerm}
    {D : Disj} (h : ∀ A ∈ D.alts, ∀ p ∈ A, (p.1.substF s).inst θ' = p.1.inst θ)
    (hD : ∃ A ∈ D.alts, A.Holds sig θ) : ∃ A ∈ (D.substL s).alts, A.Holds sig θ' := by
  obtain ⟨A, hA, ρ, hρ, hn, hp⟩ := hD
  refine ⟨A.map (fun p => (p.1.substF s, p.2)), List.mem_map.2 ⟨A, hA, rfl⟩, ρ, hρ, ?_, ?_⟩
  · intro p hp'
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp'
    exact hn q hq
  intro p hp'
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp'
  show Semantics.EqE _ ((q.1.substF s).inst θ') _
  rw [h A hA q hq]
  exact hp q hq

def Iface.substF (s : Var → TheoryTerm) (ι : Iface) : Iface :=
  { ι with tms := ι.tms.map (Term.substF s) }

def Iface.substT (r : TimepointVar → TimepointVar) (ι : Iface) : Iface :=
  { ι with tps := ι.tps.map r }

/-- Apply a substitution to the message variables of a system. -/
def System.substF (s : Var → TheoryTerm) (Γ : System) : System :=
  { Γ with nodes := Γ.nodes.map (Node.substF s), formulas := Γ.formulas.map (GF.substF s),
           disjs := Γ.disjs.map (Disj.substL s),
           iface := Γ.iface.substF s }

theorem System.substF_var (Γ : System) : Γ.substF Term.var = Γ := by
  have term : Term.substF Term.var = id := by
    funext t
    induction t using Term.ind' with
    | hvar | hconst => simp [Term.substF]
    | happ f ts ih => rw [Term.substF, List.map_congr_left ih, List.map_id]; rfl
  have fact : Semantics.Fact.substF Term.var = id := by
    funext fa
    simp [Semantics.Fact.substF, term]
  have atom : GAtom.substF Term.var = id := by
    funext a
    cases a <;> simp [GAtom.substF, fact, term]
  have shadowed (xs : List QVar) : shadowAll Term.var xs = Term.var := by
    unfold shadowAll
    induction xs with
    | nil => rfl
    | cons x _ ih =>
      have h : shadow Term.var x = Term.var := by funext y; cases x <;> simp [shadow]
      rw [List.foldl_cons, h, ih]
  have formula : GF.substF Term.var = id := by
    funext g
    induction g using GF.ind' with
    | hato a => simp [GF.substF, atom]
    | hdisj gs ih | hconj gs ih =>
      rw [GF.substF, List.map_congr_left ih, List.map_id]
      rfl
    | hg q xs as b ih => simp [GF.substF, shadowed, atom, ih]
  have node : Node.substF Term.var = id := by funext n; simp [Node.substF, fact]
  have disj : Disj.substL Term.var = id := by funext d; simp [Disj.substL, term]
  simp [System.substF, node, formula, disj, Iface.substF, term]

/-- Apply a concrete substitution to a system. Empty unifiers arise when
    the two facts already agree, so avoid traversing the system in that case. -/
def System.applySubst (Γ : System) (σ : Subst) := Γ.substF σ.app

private def applyNonempty (Γ : System) (σ : Subst) :=
  if σ.isEmpty then Γ else Γ.substF σ.app

@[csimp] private theorem applyNonempty_eq : System.applySubst = applyNonempty := by
  funext Γ σ
  cases σ with
  | nil => exact Γ.substF_var
  | cons => rfl

/-! ## A computable test for `NoCap` -/

/-- No variable bound in `φ` occurs in the right-hand side of a binding. -/
def capFree (σ : Subst) (φ : Formula) : Bool :=
  φ.binders.all (fun x => σ.all (fun b => !(b.2.vars.contains x)))

theorem noCap_of_capFree {σ : Subst} {φ : Formula} (h : capFree σ φ = true) :
    NoCap σ.app φ := by
  intro x hx y hm
  simp only [capFree, List.all_eq_true] at h
  have hx' := h x hx
  unfold Subst.app at hm
  split at hm
  · rename_i b hb
    have h1 := hx' b (List.mem_of_find?_eq_some hb)
    have h2 : b.2.vars.contains x = true := List.contains_iff_mem.2 hm
    rw [h2] at h1
    cases h1
  · simp only [Term.vars_var, Term.vars_pub, Term.vars_app, List.mem_singleton] at hm; exact hm.symm

end Tamarin.Cert
