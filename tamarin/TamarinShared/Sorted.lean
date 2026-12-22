import TamarinShared.Common
namespace TamarinDyLean
open Tamarin Tamarin.Semantics
variable {sig : Signature}
/-- In a theory with the built-in `natural-numbers`, `%1` and `%+` (encoded as `%+`) are not
    among the function symbols that the signature declares: they are applied as their sorts
    say, to numbers only. -/
def NatSyms (sig : Signature) : Prop :=
  sig.nat = true → ∀ n, sig.hasSym "%1" n = false ∧ sig.hasSym "%+" n = false

theorem NatSyms.of_not_nat {sig : Signature} (h : sig.nat = false) : NatSyms sig :=
  fun h' => by rw [h] at h'; cases h'

open Tamarin.Semantics.Term in
theorem _root_.Tamarin.Semantics.Term.declaredList_mem {ts : List TheoryTerm} (h : Term.declaredList sig ts = true) {a : TheoryTerm}
    (ha : a ∈ ts) : Term.declared sig a = true := by
  induction ts with
  | nil => simp at ha
  | cons t ts ih =>
    simp only [Term.declaredList, Bool.and_eq_true] at h
    rcases List.mem_cons.1 ha with rfl | ha
    · exact h.1
    · exact ih h.2 ha

open Tamarin.Semantics.Term in
/-- An application in a declared term. -/
theorem _root_.Tamarin.Semantics.Term.declared_app {f : String} {args : List TheoryTerm}
    (h : Term.declared sig (.app f args) = true) :
    (sig.hasSym f args.length = true ∨ (sig.nat = true ∧ f = "%1" ∧ args = []) ∨
      (sig.nat = true ∧ f = "%+" ∧ ∃ a b, args = [a, b] ∧ a.isNum = true ∧ b.isNum = true)) ∧
    ∀ a ∈ args, Term.declared sig a = true := by
  simp only [Term.declared, Bool.and_eq_true, Bool.or_eq_true] at h
  refine ⟨?_, fun a ha => Term.declaredList_mem h.2 ha⟩
  rcases h.1 with hf | ⟨hnat, hna⟩
  · exact .inl hf
  · unfold natApp at hna
    split at hna
    · exact .inr (.inl ⟨hnat, by simpa using hna, rfl⟩)
    · next a b =>
      simp only [Bool.and_eq_true, beq_iff_eq] at hna
      exact .inr (.inr ⟨hnat, hna.1.1, a, b, rfl, hna.1.2, hna.2⟩)
    · cases hna

open Tamarin.Semantics.Term in
/-- A variable of sort `nat` occurs only in a theory with the built-in `natural-numbers`. -/
theorem _root_.Tamarin.Semantics.Term.declared_vars : ∀ t : TheoryTerm, Term.declared sig t = true →
    ∀ x ∈ t.vars, x.sort = .nat → sig.nat = true := by
  intro t
  induction t using Term.ind' with
  | hvar y =>
    intro h x hx hs
    simp only [Term.vars_var, List.mem_singleton] at hx; subst hx
    simpa [Term.declared, hs] using h
  | hconst s => intro _ x hx; simp [Term.vars_pub] at hx
  | happ f args ih =>
    intro h x hx
    simp only [Term.vars_app, List.mem_flatMap] at hx
    obtain ⟨a, ha, hxa⟩ := hx
    exact ih a ha ((Term.declared_app h).2 a ha) x hxa

open Tamarin.Semantics.Term in
/-- A declared application of sort `nat` is `%1` or a sum of two terms of sort `nat`. -/
theorem _root_.Tamarin.Semantics.Term.isNum_app (hn : NatSyms sig) (hnat : sig.nat = true) {f : String} {args : List TheoryTerm}
    (hd : Term.declared sig (.app f args) = true) (hnum : (Term.app f args).isNum = true) :
    (f = "%1" ∧ args = []) ∨
      (f = "%+" ∧ ∃ a b, args = [a, b] ∧ a.isNum = true ∧ b.isNum = true) := by
  rcases (Term.declared_app hd).1 with hf | ⟨-, h1, h2⟩ | ⟨-, h1, h2⟩
  · simp only [Term.isNum, Bool.or_eq_true, beq_iff_eq] at hnum
    rcases hnum with rfl | rfl
    · rw [(hn hnat _).1] at hf; cases hf
    · rw [(hn hnat _).2] at hf; cases hf
  · exact .inl ⟨h1, h2⟩
  · exact .inr ⟨h1, h2⟩

open Tamarin.Semantics.Term in
/-- The variables of a term of sort `nat` have the sort `nat`. -/
theorem _root_.Tamarin.Semantics.Term.isNum_vars (hn : NatSyms sig) (hnat : sig.nat = true) : ∀ t : TheoryTerm,
    Term.declared sig t = true → t.isNum = true → ∀ x ∈ t.vars, x.sort = .nat := by
  intro t
  induction t using Term.ind' with
  | hvar y =>
    intro _ h x hx
    simp only [Term.vars_var, List.mem_singleton] at hx; subst hx
    simpa [Term.isNum] using h
  | hconst s => intro _ h; simp [Term.isNum] at h
  | happ f args ih =>
    intro hd h x hx
    simp only [Term.vars_app, List.mem_flatMap] at hx
    obtain ⟨c, hc, hxc⟩ := hx
    rcases Term.isNum_app hn hnat hd h with ⟨-, rfl⟩ | ⟨-, a, b, rfl, ha, hb⟩
    · simp at hc
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · exact ih _ (by simp) ((Term.declared_app hd).2 _ (by simp)) ha x hxc
      · exact ih _ (by simp) ((Term.declared_app hd).2 _ (by simp)) hb x hxc

variable {FN PN : Type} [PubConst PN]

open Tamarin.Semantics.Term in
/-- The instance of a term of sort `nat` is a number, if the variables of sort `nat` are
    instantiated with numbers. -/
theorem _root_.Tamarin.Semantics.Term.inst_isNat (hn : NatSyms sig) (hnat : sig.nat = true) {θ : GSubst FN PN} : ∀ t : TheoryTerm,
    Term.declared sig t = true → t.isNum = true → (∀ x ∈ t.vars, x.sort = .nat → (θ x).IsNat) →
    (t.inst θ).IsNat := by
  intro t
  induction t using Term.ind' with
  | hvar y =>
    intro _ h hθ
    simp only [Term.inst_var]
    exact hθ y (by simp [Term.vars_var]) (by simpa [Term.isNum] using h)
  | hconst s => intro _ h; simp [Term.isNum] at h
  | happ f args ih =>
    intro hd h hθ
    rcases Term.isNum_app hn hnat hd h with ⟨rfl, rfl⟩ | ⟨rfl, a, b, rfl, ha, hb⟩
    · simp only [Term.inst_app, List.map_nil]; exact .one
    · simp only [Term.inst_app, List.map_cons, List.map_nil]
      exact .plus
        (ih a (by simp) ((Term.declared_app hd).2 a (by simp)) ha
          (fun x hx => hθ x (by simp [Term.vars_app, hx])))
        (ih b (by simp) ((Term.declared_app hd).2 b (by simp)) hb
          (fun x hx => hθ x (by simp [Term.vars_app, hx])))

open Tamarin.Semantics.Term in
/-- **A declared term, instantiated with messages built from the signature, is built from
    it.** A variable of sort `nat` is instantiated with a number, which is built from the
    signature of a theory with the built-in `natural-numbers`. -/
theorem _root_.Tamarin.Semantics.Term.inst_built_of_vars (hn : NatSyms sig) {θ : GSubst FN PN} : ∀ t : TheoryTerm,
    Term.declared sig t = true → (∀ x ∈ t.vars, x.sort ≠ .nat → (θ x).Built sig) →
    (∀ x ∈ t.vars, x.sort = .nat → (θ x).IsNat) → (t.inst θ).Built sig := by
  intro t
  induction t using Term.ind' with
  | hvar x =>
    intro hd hθ hθn
    simp only [Term.inst_var]
    by_cases hs : x.sort = .nat
    · exact .nat _ (Term.declared_vars _ hd x (by simp [Term.vars_var]) hs) (hθn x (by simp [Term.vars_var]) hs)
    · exact hθ x (by simp [Term.vars_var]) hs
  | hconst s => intro _ _ _; simp only [Term.inst_pub]; exact .pub _
  | happ f args ih =>
    intro hd hθ hθn
    rcases (Term.declared_app hd).1 with hf | ⟨hnat, rfl, rfl⟩ | ⟨hnat, rfl, a, b, rfl, ha, hb⟩
    · simp only [Term.inst_app]
      refine .app f _ (by simpa using hf) ?_
      intro a ha
      obtain ⟨t, ht, rfl⟩ := List.mem_map.1 ha
      have hsub : ∀ x ∈ t.vars, x ∈ (Term.app f args).vars := fun x hx => by
        simp only [Term.vars_app, List.mem_flatMap]; exact ⟨t, ht, hx⟩
      exact ih t ht ((Term.declared_app hd).2 t ht) (fun x hx => hθ x (hsub x hx))
        (fun x hx => hθn x (hsub x hx))
    · exact .nat _ hnat (Term.inst_isNat hn hnat _ hd (by simp [Term.isNum]) hθn)
    · exact .nat _ hnat (Term.inst_isNat hn hnat _ hd (by simp [Term.isNum]) hθn)

open Tamarin.Semantics.Term in
/-- `Term.inst_built_of_vars`, for a substitution that respects sorts. -/
theorem _root_.Tamarin.Semantics.Term.inst_built (hn : NatSyms sig) {θ : GSubst FN PN} (hθ : θ.RespectsSorts sig)
    (t : TheoryTerm) (hd : Term.declared sig t = true) : (t.inst θ).Built sig :=
  Term.inst_built_of_vars hn t hd
    (fun x hx _ => (hθ x).built (Term.declared_vars t hd x hx))
    (fun x _ hs => by simpa only [hs, InDomain] using hθ x)

end TamarinDyLean
