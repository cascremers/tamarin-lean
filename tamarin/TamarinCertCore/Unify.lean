/-
  Terms with variables, substitutions, and sorted syntactic unification.

  Constraint systems contain terms with variables (the book's `TheoryTerm`), and Tamarin's
  constraint-reduction steps unify them ([Meier] Figure 8.3, rule `S≈`). This file is
  syntactic unification, which the checker uses for equations whose terms apply no AC or
  commutative symbol (`synUnifier`, `Cert/AC/Unify.lean`); the unifier for the others is in
  `Cert/Algebra/Unify.lean`.

  The guarantees are stated for ground valuations, which is what the completeness of a
  reduction step needs ([Meier] Appendix B: "there exists σ ∈ unify(t₁ ≈ t₂) and a
  valuation ξ such that …"):
  * `unify_ok`: if `unify` returns `σ`, every valuation that satisfies the equations agrees
    with `σ` (`(σ.app x).inst θ = θ x`), so it still satisfies a system after `σ` is applied
    (`Term.inst_subst`);
  * `unify_fail`: if `unify` fails, no valuation that respects the sorts *fresh*, *pub* and
    *nat* of the variables satisfies the equations, provided distinct public constants are
    distinct values.

  `unify` runs on fuel and may answer `unknown`, which a checker treats as a failed check.
  Nothing else about `σ` (that it is most general, or idempotent) is needed for soundness:
  a step loses no model as long as every model agrees with `σ`.
-/
import TamarinShared.Common
import Tamarin.Semantics
import TamarinCertCore.Fragment

namespace Tamarin.Cert

open Tamarin.Semantics

set_option linter.unusedSimpArgs false

/-! ## Terms -/

/-- `x` occurs in the term. -/
def _root_.Tamarin.Semantics.Term.occurs (x : Var) : TheoryTerm → Bool
  | .var y => decide (y = x)
  | .pub _ => false
  | .app _ args => args.attach.any (fun ⟨a, _⟩ => a.occurs x)

/-! ## Substitutions -/

/-- A substitution: a list of bindings; the first binding of a variable counts. -/
abbrev Subst := List (Var × TheoryTerm)

/-- The image of a variable. -/
def Subst.app (σ : Subst) (x : Var) : TheoryTerm :=
  match σ.find? (fun b => decide (b.1 = x)) with
  | some b => b.2
  | none => .var x

/-- Applying a substitution to a term. -/
def _root_.Tamarin.Semantics.Term.csubst (σ : Subst) : TheoryTerm → TheoryTerm
  | .var x => σ.app x
  | .pub s => .pub s
  | .app f args => .app f (args.map (fun a => a.csubst σ))

/-- Equations between terms. -/
abbrev Eqs := List (TheoryTerm × TheoryTerm)

/-! ## Unification -/

/-- Recognize numbers by their full syntax. The head symbol alone
    does not certify the argument sorts. -/
def numericTerm : TheoryTerm → Bool
  | .var x => x.sort == .nat
  | .app f [] => f == BuiltinConstant.natOne
  | .app f [a,b] => f == BuiltinConstant.natPlus && numericTerm a && numericTerm b
  | _ => false

theorem numericTerm_sound {FN PN : Type} [PubConst PN] {sig : Signature} {θ : Semantics.GSubst FN PN}
    (hs : θ.RespectsSorts sig) : ∀ t : TheoryTerm, numericTerm t = true → (t.inst θ).IsNat
  | .var x, h => by
    have hx := hs x
    rw [show x.sort = .nat from beq_iff_eq.mp h] at hx
    rw [Term.inst_var]
    exact hx
  | .pub _, h => by cases h
  | .app f [], h => by
    simp only [numericTerm, beq_iff_eq] at h
    subst f; simp only [Term.inst_app,List.map_nil]; exact .one
  | .app _ [_], h => by cases h
  | .app f [a,b], h => by
    simp only [numericTerm, Bool.and_eq_true, beq_iff_eq] at h
    rw [h.1.1]
    simp only [Term.inst_app,List.map_cons,List.map_nil]
    exact .plus (numericTerm_sound hs _ h.1.2) (numericTerm_sound hs _ h.2)
  | .app _ (_ :: _ :: _ :: _), h => by cases h

/-- A binding `x ↦ t` respects sorts if every value of `t` under a sort-respecting
    valuation is in the domain of `x`'s sort: fresh variables only take fresh variables,
    public variables public variables and constants, and counters only numeric terms. -/
def bindable (x : Var) (t : TheoryTerm) : Bool :=
  match x.sort, t with
  | .msg, _ => true
  | .fresh, .var y => decide (y.sort = .fresh)
  | .pub, .var y => decide (y.sort = .pub)
  | .pub, .pub _ => true
  | .nat, .var y => decide (y.sort = .nat)
  | .nat, .app f args => numericTerm (.app f args)
  | _, _ => false

/-- How to solve `x ≈ t` (for `t ≠ x`): bind a variable, or fail. -/
inductive Choice where
  | bind (y : Var) (u : TheoryTerm)
  | fail
  /-- No answer: an application may become a number after instantiation. -/
  | unknown

/-- Solve `x ≈ t` for `t ≠ x`: fail on the occurs check and on sorts; for two variables,
    bind the one of the more general sort. -/
def varChoice (x : Var) (t : TheoryTerm) : Choice :=
  if t.occurs x then .fail
  else if bindable x t then .bind x t
  else match t with
    | .var y => if bindable y (.var x) then .bind y (.var x) else .fail
    | .app f _ =>
      if x.sort = .nat ∧ (f = BuiltinConstant.natOne ∨ f = BuiltinConstant.natPlus) then
        .unknown
      else .fail
    | _ => .fail

/-- Bind `x ↦ t`: record the binding, and apply it to the other bindings and to the
    remaining equations. -/
def bindE (x : Var) (t : TheoryTerm) (σ : Subst) (E : Eqs) : Subst × Eqs :=
  ((x, t) :: σ.map (fun b => (b.1, b.2.csubst [(x, t)])),
   E.map (fun e => (e.1.csubst [(x, t)], e.2.csubst [(x, t)])))

/-- The result of unification. -/
inductive URes where
  | ok (σ : Subst)
  | fail
  | unknown
  deriving Inhabited

/-- Martelli-Montanari unification with fuel. The cases are spelled out, so that proofs
    need no fall-through hypotheses. -/
def unifyAux : Nat → Subst → Eqs → URes
  | 0, _, _ => .unknown
  | _ + 1, σ, [] => .ok σ
  | n + 1, σ, (s, t) :: E =>
    if s = t then unifyAux n σ E
    else match s, t with
      | .var x, t => match varChoice x t with
        | .bind y u => unifyAux n (bindE y u σ E).1 (bindE y u σ E).2
        | .fail => .fail
        | .unknown => .unknown
      | .pub a, .var y => match varChoice y (.pub a) with
        | .bind z u => unifyAux n (bindE z u σ E).1 (bindE z u σ E).2
        | .fail => .fail
        | .unknown => .unknown
      | .app f as, .var y => match varChoice y (.app f as) with
        | .bind z u => unifyAux n (bindE z u σ E).1 (bindE z u σ E).2
        | .fail => .fail
        | .unknown => .unknown
      | .app f as, .app g bs =>
        if f = g ∧ as.length = bs.length then unifyAux n σ (as.zip bs ++ E) else .fail
      | .pub _, .pub _ => .fail
      | .pub _, .app _ _ => .fail
      | .app _ _, .pub _ => .fail

/-- Unification of a list of equations. -/
def unify (E : Eqs) (fuel : Nat := 100000) : URes := unifyAux fuel [] E

/-! ## Correctness -/

variable {FN PN : Type} [PubConst PN]

/-- The equations hold for a valuation. -/
def SatEqs (θ : Semantics.GSubst FN PN) (E : Eqs) : Prop := ∀ e ∈ E, e.1.inst θ = e.2.inst θ

/-- A valuation agrees with the bindings. -/
def Agrees (θ : Semantics.GSubst FN PN) (σ : Subst) : Prop := ∀ b ∈ σ, θ b.1 = b.2.inst θ

/-- Applying a substitution that the valuation agrees with does not change values. -/
theorem Term.inst_subst {θ : Semantics.GSubst FN PN} {σ : Subst} (h : ∀ y, (σ.app y).inst θ = θ y) :
    ∀ s : TheoryTerm, (s.csubst σ).inst θ = s.inst θ := by
  intro s
  induction s using Term.ind' with
  | hvar x => simp [Term.csubst, Term.inst_var, Term.inst_pub, Term.inst_app, h]
  | hconst c => simp [Term.csubst, Term.inst_var, Term.inst_pub, Term.inst_app]
  | happ f args ih =>
    simp only [Term.csubst, Term.inst_var, Term.inst_pub, Term.inst_app, List.map_map]
    congr 1
    exact List.map_congr_left (fun a ha => by simpa using ih a ha)

theorem Subst.app_single_inst {θ : Semantics.GSubst FN PN} {x : Var} {t : TheoryTerm} (h : θ x = t.inst θ)
    (y : Var) : ((Subst.app [(x, t)] y)).inst θ = θ y := by
  by_cases hy : x = y
  · subst hy; simp [Subst.app, List.find?, h]
  · simp [Subst.app, List.find?, hy, Term.inst_var, Term.inst_pub, Term.inst_app]

/-- The bindings determine a valuation's value at every variable. -/
theorem Agrees.app {θ : Semantics.GSubst FN PN} {σ : Subst} (h : Agrees θ σ) (y : Var) :
    (σ.app y).inst θ = θ y := by
  unfold Subst.app
  split
  · rename_i b hb
    have hmem := List.mem_of_find?_eq_some hb
    have hy : b.1 = y := by simpa using List.find?_some hb
    rw [← hy]; exact (h b hmem).symm
  · simp [Term.inst_var, Term.inst_pub, Term.inst_app]

/-! ### Sizes and the occurs check -/

/-- The size of a message. -/
def _root_.Tamarin.Semantics.Term.size : Msg FN PN → Nat
  | .fresh _ => 1
  | .pub _ => 1
  | .app _ args => 1 + (args.map (fun a => a.size)).sum

omit [PubConst PN] in
theorem Msg.size_le_sum {a : Msg FN PN} :
    ∀ {l : List (Msg FN PN)}, a ∈ l → a.size ≤ (l.map (fun b => b.size)).sum
  | [], h => by cases h
  | b :: l, h => by
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.1 h with rfl | h
    · exact Nat.le_add_right _ _
    · have := Msg.size_le_sum h; omega

omit [PubConst PN] in
theorem Msg.size_lt_of_mem {a : Msg FN PN} {f : FunctionSymbolName} {args : List (Msg FN PN)}
    (h : a ∈ args) : a.size < (Term.app f args).size := by
  have := Msg.size_le_sum (a := a) h
  simp only [Term.size]
  exact Nat.lt_of_le_of_lt this (Nat.lt_add_of_pos_left (by decide))

theorem Term.size_le_of_occurs {θ : Semantics.GSubst FN PN} {x : Var} :
    ∀ t : TheoryTerm, t.occurs x = true → (θ x).size ≤ (t.inst θ).size := by
  intro t
  induction t using Term.ind' with
  | hvar y => intro h; simp [Term.occurs] at h; subst h; simp [Term.inst_var, Term.inst_pub, Term.inst_app]
  | hconst c => intro h; simp [Term.occurs] at h
  | happ f args ih =>
    intro h
    simp only [Term.occurs, List.any_eq_true] at h
    obtain ⟨⟨a, ha⟩, _, hocc⟩ := h
    have h1 := ih a ha hocc
    have h2 : (a.inst θ).size < (Term.app f (args.map (fun a => a.inst θ))).size :=
      Msg.size_lt_of_mem (List.mem_map_of_mem ha)
    simp only [Term.inst_var, Term.inst_pub, Term.inst_app]
    exact Nat.le_of_lt (Nat.lt_of_le_of_lt h1 h2)

theorem Term.size_lt_of_occurs {θ : Semantics.GSubst FN PN} {x : Var} {t : TheoryTerm}
    (h : t.occurs x = true) (hne : t ≠ .var x) : (θ x).size < (t.inst θ).size := by
  cases t with
  | var y => simp [Term.occurs] at h; subst h; exact absurd rfl hne
  | fresh e => exact e.elim
  | pub c => simp [Term.occurs] at h
  | app f args =>
    simp only [Term.occurs, List.any_eq_true] at h
    obtain ⟨⟨a, ha⟩, _, hocc⟩ := h
    have h1 := Term.size_le_of_occurs (θ := θ) a hocc
    have h2 : (a.inst θ).size < (Term.app f (args.map (fun a => a.inst θ))).size :=
      Msg.size_lt_of_mem (List.mem_map_of_mem ha)
    simp only [Term.inst_var, Term.inst_pub, Term.inst_app]
    exact Nat.lt_of_le_of_lt h1 h2

/-! ### The steps of unification -/

/-- Distinct public constants denote distinct values. -/
def ConstInj (PN : Type) [PubConst PN] : Prop :=
  ∀ a b : String, (PubConst.const a : PN) = PubConst.const b → a = b

theorem varChoice_bind {θ : Semantics.GSubst FN PN} {x y : Var} {t u : TheoryTerm}
    (hc : varChoice x t = .bind y u) (h : θ x = t.inst θ) : θ y = u.inst θ := by
  unfold varChoice at hc
  split at hc
  · cases hc
  · split at hc
    · cases hc; exact h
    · split at hc
      · rename_i z
        split at hc
        · cases hc; simp only [Term.inst_var, Term.inst_pub, Term.inst_app] at h ⊢; exact h.symm
        · cases hc
      · split at hc <;> cases hc
      · cases hc

theorem varChoice_fail {θ : Semantics.GSubst FN PN} {sig : Signature} (hθ : ∀ x : Var, x.sort ≠ .msg → InDomain sig x.sort (θ x)) {x : Var} {t : TheoryTerm}
    (hne : t ≠ .var x) (hc : varChoice x t = .fail) : θ x ≠ t.inst θ := by
  intro h
  unfold varChoice at hc
  split at hc
  · rename_i hocc
    have := Term.size_lt_of_occurs (θ := θ) hocc hne
    rw [h] at this; exact Nat.lt_irrefl _ this
  · split at hc
    · cases hc
    · rename_i hb
      -- `x ↦ t` does not respect sorts, and neither does the flipped binding
      have hx := hθ x
      cases hxs : x.sort with
      | msg => simp [bindable, hxs] at hb
      | fresh =>
        replace hx := hx (by simp [hxs])
        rw [hxs] at hx
        obtain ⟨n, hn⟩ := hx
        rw [hn] at h
        cases t with
        | fresh e => exact e.elim
        | var y =>
          simp only [Term.inst_var, Term.inst_pub, Term.inst_app] at h
          have hy := hθ y
          cases hys : y.sort with
          | fresh => simp [bindable, hxs, hys] at hb
          | msg =>
            simp only at hc
            simp [bindable, hys] at hc
          | pub => replace hy := hy (by simp [hys]); rw [hys] at hy; obtain ⟨p, hp⟩ := hy; rw [hp] at h; cases h
          | nat => replace hy := hy (by simp [hys]); rw [hys, ← h] at hy; cases hy
        | pub c => simp [Term.inst_var, Term.inst_pub, Term.inst_app] at h
        | app f as => simp [Term.inst_var, Term.inst_pub, Term.inst_app] at h
      | pub =>
        replace hx := hx (by simp [hxs])
        rw [hxs] at hx
        obtain ⟨p, hp⟩ := hx
        rw [hp] at h
        cases t with
        | fresh e => exact e.elim
        | var y =>
          simp only [Term.inst_var, Term.inst_pub, Term.inst_app] at h
          have hy := hθ y
          cases hys : y.sort with
          | pub => simp [bindable, hxs, hys] at hb
          | msg =>
            simp only at hc
            simp [bindable, hys] at hc
          | fresh => replace hy := hy (by simp [hys]); rw [hys] at hy; obtain ⟨m, hm⟩ := hy; rw [hm] at h; cases h
          | nat => replace hy := hy (by simp [hys]); rw [hys, ← h] at hy; cases hy
        | pub c => simp [bindable, hxs] at hb
        | app f as => simp [Term.inst_var, Term.inst_pub, Term.inst_app] at h
      | nat =>
        replace hx := hx (by simp [hxs])
        rw [hxs] at hx
        cases t with
        | fresh e => exact e.elim
        | var y =>
          simp only [Term.inst_var, Term.inst_pub, Term.inst_app] at h
          have hy := hθ y
          cases hys : y.sort with
          | nat => simp [bindable, hxs, hys] at hb
          | msg =>
            simp only at hc
            simp [bindable, hys] at hc
          | fresh => replace hy := hy (by simp [hys]); rw [hys] at hy; obtain ⟨m, hm⟩ := hy; rw [h, hm] at hx; cases hx
          | pub => replace hy := hy (by simp [hys]); rw [hys] at hy; obtain ⟨m, hm⟩ := hy; rw [h, hm] at hx; cases hx
        | pub c => rw [h] at hx; simp only [Term.inst_pub] at hx; cases hx
        | app f as =>
          rw [h, Term.inst_app] at hx
          have head {g : FunctionSymbolName} {args : List (Msg FN PN)}
              (hnum : Msg.IsNat (.app g args)) :
              g = BuiltinConstant.natOne ∨ g = BuiltinConstant.natPlus := by
            cases hnum <;> simp
          simp [hxs, head hx] at hc

theorem bindE_agrees {θ : Semantics.GSubst FN PN} {x : Var} {t : TheoryTerm} {σ : Subst} {E : Eqs}
    (hx : θ x = t.inst θ) (hσ : Agrees θ σ) (hE : SatEqs θ E) :
    Agrees θ (bindE x t σ E).1 ∧ SatEqs θ (bindE x t σ E).2 := by
  have key := Term.inst_subst (σ := [(x, t)]) (Subst.app_single_inst hx)
  constructor
  · intro b hb
    simp only [bindE, List.mem_cons, List.mem_map] at hb
    rcases hb with rfl | ⟨b', hb', rfl⟩
    · exact hx
    · rw [key]; exact hσ b' hb'
  · intro e he
    simp only [bindE, List.mem_map] at he
    obtain ⟨e', he', rfl⟩ := he
    simp only [key]; exact hE e' he'

theorem satEqs_zip {θ : Semantics.GSubst FN PN} {f : FunctionSymbolName} :
    ∀ {as bs : List TheoryTerm}, as.length = bs.length →
      (Term.app f as).inst θ = (Term.app f bs).inst θ → SatEqs θ (as.zip bs)
  | [], [], _, _ => by intro e he; simp at he
  | a :: as, b :: bs, hl, h => by
    simp only [Term.inst_var, Term.inst_pub, Term.inst_app, List.map_cons, Term.app.injEq, List.cons.injEq] at h
    intro e he
    simp only [List.zip_cons_cons, List.mem_cons] at he
    rcases he with rfl | he
    · exact h.2.1
    · have : (Term.app f as).inst θ = (Term.app f bs).inst θ := by
        simp only [Term.inst_var, Term.inst_pub, Term.inst_app, h.2.2]
      exact satEqs_zip (by simpa using hl) this e he
  | [], _ :: _, hl, _ => by simp at hl
  | _ :: _, [], hl, _ => by simp at hl

/-- If unification succeeds, every valuation that satisfies the equations (and agrees with
    the bindings so far) agrees with the result. -/
theorem unifyAux_ok {θ : Semantics.GSubst FN PN} :
    ∀ (n : Nat) (σ : Subst) (E : Eqs) (σ' : Subst), unifyAux n σ E = .ok σ' →
      Agrees θ σ → SatEqs θ E → Agrees θ σ' := by
  intro n
  induction n with
  | zero => intro σ E σ' h; simp [unifyAux] at h
  | succ n ih =>
    intro σ E σ' h hσ hE
    match E with
    | [] => simp [unifyAux] at h; subst h; exact hσ
    | (s, t) :: E =>
      have hst : s.inst θ = t.inst θ := hE (s, t) (by simp)
      have hE' : SatEqs θ E := fun e he => hE e (by simp [he])
      -- a step that binds a variable keeps the invariant
      have hbind : ∀ (x : Var) (w : TheoryTerm) (y : Var) (u : TheoryTerm), varChoice x w = .bind y u →
          θ x = w.inst θ → unifyAux n (bindE y u σ E).1 (bindE y u σ E).2 = .ok σ' →
          Agrees θ σ' := by
        intro x w y u hc hx h
        obtain ⟨h1, h2⟩ := bindE_agrees (σ := σ) (E := E) (varChoice_bind hc hx) hσ hE'
        exact ih _ _ σ' h h1 h2
      simp only [unifyAux] at h
      split at h
      · exact ih σ E σ' h hσ hE'
      · split at h
        · split at h
          · exact hbind _ _ _ _ ‹_› (by simpa [Term.inst_var, Term.inst_pub, Term.inst_app] using hst) h
          · cases h
          · cases h
        · split at h
          · exact hbind _ _ _ _ ‹_› (by simpa [Term.inst_var, Term.inst_pub, Term.inst_app] using hst.symm) h
          · cases h
          · cases h
        · split at h
          · exact hbind _ _ _ _ ‹_› (by simpa [Term.inst_var, Term.inst_pub, Term.inst_app] using hst.symm) h
          · cases h
          · cases h
        · split at h
          · rename_i hfg
            obtain ⟨rfl, hl⟩ := hfg
            refine ih σ _ σ' h hσ ?_
            intro e he
            rcases List.mem_append.1 he with he | he
            · exact satEqs_zip hl hst e he
            · exact hE' e he
          · cases h
        · cases h
        · cases h
        · cases h

/-- If unification fails, no sort-respecting valuation satisfies the equations together
    with the bindings so far. -/
theorem unifyAux_fail {θ : Semantics.GSubst FN PN} {sig : Signature} (hθ : ∀ x : Var, x.sort ≠ .msg → InDomain sig x.sort (θ x)) (hc : ConstInj PN) :
    ∀ (n : Nat) (σ : Subst) (E : Eqs), unifyAux n σ E = .fail →
      Agrees θ σ → ¬ SatEqs θ E := by
  intro n
  induction n with
  | zero => intro σ E h; simp [unifyAux] at h
  | succ n ih =>
    intro σ E h hσ hE
    match E with
    | [] => simp [unifyAux] at h
    | (s, t) :: E =>
      have hst : s.inst θ = t.inst θ := hE (s, t) (by simp)
      have hE' : SatEqs θ E := fun e he => hE e (by simp [he])
      have hbind : ∀ (x : Var) (w : TheoryTerm) (y : Var) (u : TheoryTerm), varChoice x w = .bind y u →
          θ x = w.inst θ → unifyAux n (bindE y u σ E).1 (bindE y u σ E).2 = .fail → False := by
        intro x w y u hcb hx h
        obtain ⟨h1, h2⟩ := bindE_agrees (σ := σ) (E := E) (varChoice_bind hcb hx) hσ hE'
        exact ih _ _ h h1 h2
      simp only [unifyAux] at h
      split at h
      · exact ih σ E h hσ hE'
      · rename_i hne
        split at h
        · split at h
          · exact hbind _ _ _ _ ‹_› (by simpa [Term.inst_var, Term.inst_pub, Term.inst_app] using hst) h
          · exact varChoice_fail hθ (Ne.symm hne) ‹_› (by simpa [Term.inst_var, Term.inst_pub, Term.inst_app] using hst)
          · cases h
        · split at h
          · exact hbind _ _ _ _ ‹_› (by simpa [Term.inst_var, Term.inst_pub, Term.inst_app] using hst.symm) h
          · rename_i hcf
            exact varChoice_fail hθ (by intro e; cases e) hcf (by simpa [Term.inst_var, Term.inst_pub, Term.inst_app] using hst.symm)
          · cases h
        · split at h
          · exact hbind _ _ _ _ ‹_› (by simpa [Term.inst_var, Term.inst_pub, Term.inst_app] using hst.symm) h
          · rename_i hcf
            exact varChoice_fail hθ (by intro e; cases e) hcf (by simpa [Term.inst_var, Term.inst_pub, Term.inst_app] using hst.symm)
          · cases h
        · split at h
          · rename_i hfg
            obtain ⟨rfl, hl⟩ := hfg
            refine ih σ _ h hσ ?_
            intro e he
            rcases List.mem_append.1 he with he | he
            · exact satEqs_zip hl hst e he
            · exact hE' e he
          · rename_i hfg
            simp only [Term.inst_var, Term.inst_pub, Term.inst_app, Term.app.injEq] at hst
            exact hfg ⟨hst.1, by simpa using congrArg List.length hst.2⟩
        · rename_i a b
          simp only [Term.inst_var, Term.inst_pub, Term.inst_app, Term.pub.injEq] at hst
          exact hne (by rw [hc a b hst])
        · simp [Term.inst_var, Term.inst_pub, Term.inst_app] at hst
        · simp [Term.inst_var, Term.inst_pub, Term.inst_app] at hst

/-- If `unify` returns `σ`, every valuation satisfying the equations agrees with `σ`. -/
theorem unify_ok {θ : Semantics.GSubst FN PN} {E : Eqs} {fuel : Nat} {σ : Subst}
    (h : unify E fuel = .ok σ) (hE : SatEqs θ E) : ∀ y, (σ.app y).inst θ = θ y :=
  Agrees.app (unifyAux_ok fuel [] E σ h (fun _ hb => by cases hb) hE)

/-- If `unify` fails, no sort-respecting valuation satisfies the equations. -/
theorem unify_fail {θ : Semantics.GSubst FN PN} {sig : Signature} (hθ : ∀ x : Var, x.sort ≠ .msg → InDomain sig x.sort (θ x)) (hc : ConstInj PN) {E : Eqs}
    {fuel : Nat} (h : unify E fuel = .fail) : ¬ SatEqs θ E :=
  unifyAux_fail hθ hc fuel [] E h (fun _ hb => by cases hb)

end Tamarin.Cert
