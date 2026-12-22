/-
  Lemmas about the functions of the model of a theory as data (`Semantics/ModelOfData.lean`)
  and of the rule that the data defines (`Semantics/RuleOfData.lean`).

  `Term.ev` recurses over a term together with its list of arguments (`Term.evs`), which
  Lean's kernel can evaluate. Proofs by induction on terms want the arguments under `List.map`
  instead:
  * `Term.evs_map`, `Term.ev_app`: the value of `f(args)` is `appN` of the values of `args`,
    which is `app` in a theory without natural numbers (`appN_of_not_nat`; likewise
    `isPubOf_of_not_nat` for the values of `$x`);
  * `Rule.factE_map`: the arguments of a fact's value are the values of its arguments.
  The variables of a term are the book's (`Term.vars`, `Tamarin/Semantics/Terms.lean`);
  `Rule.allVarsS_flat` gives the variables of a rule with them.

  For `Rule.exec`: `conjL_iff` (its precondition is the conjunction of its list) and
  `Rule.envE_eq` (the values of a generated rule's variables are those of the model's rule at
  the valuation of the listed values).
-/
import TamarinDyLean.Semantics.RuleOfData
import Tamarin.Semantics.Lemmas

set_option linter.unusedSectionVars false

namespace TamarinDyLean
open Tamarin Tamarin.Semantics

open DY

/-! ## The variables of a term -/

open Tamarin.Semantics.Rule in
/-- The variables of a rule, with the book's `Term.vars`. -/
theorem _root_.Tamarin.Semantics.Rule.allVarsS_flat (ru : Rule) :
    ru.allVarsS = ((ru.premises ++ ru.conclusions ++ ru.actions).flatMap fun f => f.args.flatMap Term.vars).eraseDups := by
  simp only [Rule.allVarsS, Term.varsList_eq]

/-! ## The value of a term -/

section Values

variable [Bytes.Def] [Bytes.Has AppF]
variable [Bytes.Has Literal.BytesPart.Functor] [Bytes.Has Random.BytesPart.Functor]

open Tamarin.Semantics.Term in
theorem _root_.Tamarin.Semantics.Term.evs_map (sig : Signature) (env : Var → Bytes) :
    ∀ args : List TheoryTerm, Term.evs sig env args = args.map (Term.ev sig env)
  | [] => rfl
  | t :: ts => by simp [Term.evs, Tamarin.Semantics.Term.evs_map sig env ts]

open Tamarin.Semantics.Term in
theorem _root_.Tamarin.Semantics.Term.ev_var (sig : Signature) (env : Var → Bytes) (x : Var) :
    Term.ev sig env (.var x) = env x := by simp [Term.ev]

open Tamarin.Semantics.Term in
theorem _root_.Tamarin.Semantics.Term.ev_const (sig : Signature) (env : Var → Bytes) (s : String) :
    Term.ev sig env (.pub s) = Tamarin.pub s := by simp [Term.ev]

open Tamarin.Semantics.Term in
theorem _root_.Tamarin.Semantics.Term.ev_app (sig : Signature) (env : Var → Bytes) (f : String) (args : List TheoryTerm) :
    Term.ev sig env (.app f args) = appN sig f (args.map (Term.ev sig env)) := by
  rw [Term.ev, Term.evs_map]

/-- In a theory without natural numbers, an application is built with `app`. -/
theorem appN_of_not_nat {sig : Signature} (h : sig.nat = false) (f : String) (args : List Bytes) :
    appN sig f args = Tamarin.app sig f args := by
  simp [appN, h]

/-- In a theory without natural numbers, the values of `$x` are the public constants. -/
theorem isPubOf_of_not_nat {sig : Signature} (h : sig.nat = false) (b : Bytes) :
    isPubOf sig b = isPub b := by
  simp [isPubOf, h]

/-- A value of a public variable is a public constant, with and without natural numbers. -/
theorem isPub_of_isPubOf {sig : Signature} {b : Bytes} (h : isPubOf sig b = true) : isPub b = true := by
  unfold isPubOf at h
  split at h
  · simp only [isPubName, Bool.and_eq_true] at h
    exact h.1
  · exact h

/-- A number is a message of every theory because its encoding is a literal. -/
theorem isNormal_of_isNat (sig : Signature) {b : Bytes} (h : isNat b = true) : IsNormal sig b := by
  obtain ⟨n, -, rfl⟩ := isNat_iff.1 h
  exact isNormal_natVal sig n

open Tamarin.Semantics.Rule in
/-- The value of a fact, with the values of its arguments under `List.map`. -/
theorem _root_.Tamarin.Semantics.Rule.factE_map (sig : Signature) (env : Var → Bytes) (f : Fact TheoryTerm) :
    Rule.factE sig env f =
      { name := f.name, persistent := f.persistent, args := f.args.map (Term.ev sig env) } := by
  rw [Rule.factE, Term.evs_map]

end Values

/-! ## The rule that the data defines -/

/-- `conjL` is the conjunction of the list. -/
theorem conjL_iff : ∀ ps : List Prop, conjL ps ↔ ∀ p ∈ ps, p
  | [] => by simp [conjL]
  | [p] => ⟨fun h q hq => by rw [List.mem_singleton] at hq; exact hq ▸ h, fun h => h p (by simp)⟩
  | p :: q :: ps => by
    show (p ∧ conjL (q :: ps)) ↔ _
    rw [conjL_iff (q :: ps)]
    constructor
    · rintro ⟨hp, hs⟩ r hr
      rcases List.mem_cons.1 hr with rfl | hr
      · exact hp
      · exact hs r hr
    · intro h
      exact ⟨h p (by simp), fun r hr => h r (List.mem_cons_of_mem _ hr)⟩

section Exec

variable [Bytes.Def] [Bytes.Has AppF]
variable [Bytes.Has Literal.BytesPart.Functor] [Bytes.Has Random.BytesPart.Functor]

open Tamarin.Semantics.Rule in
/-- The values of the generated rule's variables are those of the model's rule at the valuation
    of the listed values. -/
theorem _root_.Tamarin.Semantics.Rule.envE_eq (ru : Rule) (vs : List Bytes) (fr : Vector Bytes ru.frVars.length) :
    ru.envE vs fr = ru.env (ru.valuation vs) fr := rfl

end Exec

end TamarinDyLean
