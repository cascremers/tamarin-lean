import TamarinShared.Equations.NormaliseMultiset
import TamarinShared.Equations.DerivedRules
namespace Tamarin
open Semantics
set_option linter.unusedSectionVars false
variable {FN PN : Type} [DecidableEq FN] [DecidableEq PN]
abbrev GTerm := Semantics.Msg Nat String
/-- The equations of a sum symbol `f`: associativity and commutativity and, if `f` has the
    unit `e`, the two equations `f(x, e) = x` and `f(x, x) = e`. For `XOR` with `zero` these are
    the equations of the built-in `xor` (`Semantics.xorEqs`), for `+` those of the built-in
    `multiset` (`Semantics.multisetEqs`). -/
def Semantics.ACSym.eqs (s : ACSym) : List Equation :=
  Semantics.acEqs s.name ++
  match s.unit with
  | some e => [⟨.app s.name [.var 0, .app e []], .var 0⟩, ⟨.app s.name [.var 0, .var 0], .app e []⟩]
  | none => []

/-! ## Equality modulo the equations of a sum symbol -/

section SumEq

variable {E : List Equation} {s : ACSym}

theorem EqE.sum2 (f : String) {a a' b b' : Semantics.Msg FN PN} (ha : EqE E a a') (hb : EqE E b b') :
    EqE E (.app f [a, b]) (.app f [a', b']) :=
  (EqE.congr_arg f [] [b] ha).trans (EqE.congr_arg f [a'] [] hb)

theorem Semantics.ACSym.assoc_mem (s : ACSym) :
    (⟨.app s.name [.var 0, .app s.name [.var 1, .var 2]],
      .app s.name [.app s.name [.var 0, .var 1], .var 2]⟩ : Equation) ∈ s.eqs :=
  List.mem_append_left _ (List.mem_cons_self ..)

theorem Semantics.ACSym.comm_mem (s : ACSym) :
    (⟨.app s.name [.var 0, .var 1], .app s.name [.var 1, .var 0]⟩ : Equation) ∈ s.eqs :=
  List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))

theorem Semantics.ACSym.unit_mem {s : ACSym} {e : String} (hu : s.unit = some e) :
    (⟨.app s.name [.var 0, .app e []], .var 0⟩ : Equation) ∈ s.eqs := by
  unfold ACSym.eqs
  rw [hu]
  exact List.mem_append_right _ (List.mem_cons_self ..)

theorem Semantics.ACSym.self_mem {s : ACSym} {e : String} (hu : s.unit = some e) :
    (⟨.app s.name [.var 0, .var 0], .app e []⟩ : Equation) ∈ s.eqs := by
  unfold ACSym.eqs
  rw [hu]
  exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))

variable (hE : ∀ r ∈ s.eqs, r ∈ E)
include hE

theorem EqE.sum_assoc (a b c : Semantics.Msg FN PN) :
    EqE E (.app s.name [a, .app s.name [b, c]]) (.app s.name [.app s.name [a, b], c]) := by
  have := Step.root (R := E) (hE _ s.assoc_mem) (fun n => match n with | 0 => a | 1 => b | _ => c)
  exact .step (by simpa [EquationTerm.inst_var, EquationTerm.inst_app] using this)

theorem EqE.sum_comm (a b : Semantics.Msg FN PN) : EqE E (.app s.name [a, b]) (.app s.name [b, a]) := by
  have := Step.root (R := E) (hE _ s.comm_mem) (fun n => match n with | 0 => a | _ => b)
  exact .step (by simpa [EquationTerm.inst_var, EquationTerm.inst_app] using this)

theorem EqE.sum_unit {e : String} (hu : s.unit = some e) (a : Semantics.Msg FN PN) :
    EqE E (.app s.name [a, .app e []]) a := by
  have := Step.root (R := E) (hE _ (ACSym.unit_mem hu)) (fun _ => a)
  exact .step (by simpa [EquationTerm.inst_var, EquationTerm.inst_app] using this)

theorem EqE.sum_self {e : String} (hu : s.unit = some e) (a : Semantics.Msg FN PN) :
    EqE E (.app s.name [a, a]) (.app e []) := by
  have := Step.root (R := E) (hE _ (ACSym.self_mem hu)) (fun _ => a)
  exact .step (by simpa [EquationTerm.inst_var, EquationTerm.inst_app] using this)

end SumEq
/-! # Part 2: the identities of an abelian group, from the book's equations -/

/-- The seven generating equations, with variables and symbols written out. -/
def dhEquations : List Equation :=
  [⟨.app "mult" [.var 0, .app "mult" [.var 1, .var 2]], .app "mult" [.app "mult" [.var 0, .var 1], .var 2]⟩,
   ⟨.app "mult" [.var 0, .var 1], .app "mult" [.var 1, .var 0]⟩,
   ⟨.app "exp" [.app "exp" [.var 0, .var 1], .var 2], .app "exp" [.var 0, .app "mult" [.var 1, .var 2]]⟩,
   ⟨.app "exp" [.var 0, .app "one" []], .var 0⟩,
   ⟨.app "mult" [.var 0, .app "one" []], .var 0⟩,
   ⟨.app "mult" [.var 0, .app "inv" [.var 0]], .app "one" []⟩,
   ⟨.app "exp" [.app "DH_neutral" [], .var 0], .app "DH_neutral" []⟩]

theorem dhEqs_eq : Semantics.dhBasis = dhEquations := rfl

/-- The product `a*b`, the inverse `inv(a)`, the unit `1` and the power `a^b`, as messages. -/
local notation:70 a:70 " ⋆ " b:71 => Semantics.Term.app "mult" [a, b]
local notation:max a:max "⁻¹" => Semantics.Term.app "inv" [a]
local notation "𝟙" => Semantics.Term.app "one" []
local notation:75 a:76 " ^^ " b:75 => Semantics.Term.app "exp" [a, b]

/-- Every product has two arguments, as the products Tamarin writes (`a*b`). The other symbols
    of Diffie-Hellman need no such condition: an application of `exp`, `inv`, `one` or
    `DH_neutral` to another number of arguments has no equation, and the model keeps it as a
    node. A product of one argument `mult(a)`, however, has the value of `a` in the model
    (`mkMult [a]`), and no equation says so. -/
inductive Semantics.Term.DHBinary : Semantics.Msg FN PN → Prop
  | fresh (n : FN) : DHBinary (.fresh n)
  | pub (p : PN) : DHBinary (.pub p)
  | app (f : String) (args : List (Semantics.Msg FN PN)) : (f = "mult" → args.length = 2) →
      (∀ a ∈ args, DHBinary a) → DHBinary (.app f args)

theorem Semantics.Term.DHBinary.sub {u t : Semantics.Msg FN PN} (hs : Sub u t) (h : t.DHBinary) : u.DHBinary := by
  induction hs with
  | refl => exact h
  | arg ha _ ih =>
    cases h with
    | app _ _ _ hargs => exact ih (hargs _ ha)

section Group

variable {E : List Equation}

theorem EqE.mul2 {a a' b b' : Semantics.Msg FN PN} (ha : EqE E a a') (hb : EqE E b b') : EqE E (a ⋆ b) (a' ⋆ b') :=
  (EqE.congr_arg "mult" [] [b] ha).trans (EqE.congr_arg "mult" [a'] [] hb)

theorem EqE.inv1 {a a' : Semantics.Msg FN PN} (ha : EqE E a a') : EqE E a⁻¹ a'⁻¹ :=
  EqE.congr_arg "inv" [] [] ha

theorem EqE.exp2 {a a' b b' : Semantics.Msg FN PN} (ha : EqE E a a') (hb : EqE E b b') : EqE E (a ^^ b) (a' ^^ b') :=
  (EqE.congr_arg "exp" [] [b] ha).trans (EqE.congr_arg "exp" [a'] [] hb)

variable (hE : ∀ r ∈ dhEquations, r ∈ E)
include hE

/-- `x*(y*z) = (x*y)*z`. -/
theorem EqE.dh_assoc (a b c : Semantics.Msg FN PN) : EqE E (a ⋆ (b ⋆ c)) ((a ⋆ b) ⋆ c) := by
  have := Step.root (R := E) (hE _ (by simp [dhEquations]) : (dhEquations[0]'(by decide)) ∈ E)
    (fun n => match n with | 0 => a | 1 => b | _ => c)
  exact .step (by simpa [dhEquations, EquationTerm.inst_var, EquationTerm.inst_app] using this)

/-- `x*y = y*x`. -/
theorem EqE.dh_comm (a b : Semantics.Msg FN PN) : EqE E (a ⋆ b) (b ⋆ a) := by
  have := Step.root (R := E) (hE _ (by simp [dhEquations]) : (dhEquations[1]'(by decide)) ∈ E)
    (fun n => match n with | 0 => a | _ => b)
  exact .step (by simpa [dhEquations, EquationTerm.inst_var, EquationTerm.inst_app] using this)

/-- `(x^y)^z = x^(y*z)`. -/
theorem EqE.dh_exp (a b c : Semantics.Msg FN PN) : EqE E ((a ^^ b) ^^ c) (a ^^ (b ⋆ c)) := by
  have := Step.root (R := E) (hE _ (by simp [dhEquations]) : (dhEquations[2]'(by decide)) ∈ E)
    (fun n => match n with | 0 => a | 1 => b | _ => c)
  exact .step (by simpa [dhEquations, EquationTerm.inst_var, EquationTerm.inst_app] using this)

/-- `x^1 = x`. -/
theorem EqE.dh_exp_one (a : Semantics.Msg FN PN) : EqE E (a ^^ 𝟙) a := by
  have := Step.root (R := E) (hE _ (by simp [dhEquations]) : (dhEquations[3]'(by decide)) ∈ E) (fun _ => a)
  exact .step (by simpa [dhEquations, EquationTerm.inst_var, EquationTerm.inst_app] using this)

/-- `x*1 = x`. -/
theorem EqE.dh_one (a : Semantics.Msg FN PN) : EqE E (a ⋆ 𝟙) a := by
  have := Step.root (R := E) (hE _ (by simp [dhEquations]) : (dhEquations[4]'(by decide)) ∈ E) (fun _ => a)
  exact .step (by simpa [dhEquations, EquationTerm.inst_var, EquationTerm.inst_app] using this)

/-- `x*inv(x) = 1`. -/
theorem EqE.dh_inv (a : Semantics.Msg FN PN) : EqE E (a ⋆ a⁻¹) 𝟙 := by
  have := Step.root (R := E) (hE _ (by simp [dhEquations]) : (dhEquations[5]'(by decide)) ∈ E) (fun _ => a)
  exact .step (by simpa [dhEquations, EquationTerm.inst_var, EquationTerm.inst_app] using this)

/-- `DH_neutral^x = DH_neutral`. -/
theorem EqE.dh_neutral (a : Semantics.Msg FN PN) :
    EqE E (Semantics.Term.app "DH_neutral" [] ^^ a) (Semantics.Term.app "DH_neutral" []) := by
  have := Step.root (R := E) (hE _ (by simp [dhEquations]) : (dhEquations[6]'(by decide)) ∈ E) (fun _ => a)
  exact .step (by simpa [dhEquations, EquationTerm.inst_var, EquationTerm.inst_app] using this)

/-- `1*x = x`. -/
theorem EqE.one_mul (a : Semantics.Msg FN PN) : EqE E (𝟙 ⋆ a) a :=
  (EqE.dh_comm hE _ _).trans (EqE.dh_one hE a)

/-- `(a*b)*(c*d) = (a*c)*(b*d)`. -/
theorem EqE.mul4 (a b c d : Semantics.Msg FN PN) : EqE E ((a ⋆ b) ⋆ (c ⋆ d)) ((a ⋆ c) ⋆ (b ⋆ d)) := by
  have h1 : EqE E (b ⋆ (c ⋆ d)) (c ⋆ (b ⋆ d)) :=
    (EqE.dh_assoc hE b c d).trans ((EqE.mul2 (EqE.dh_comm hE b c) (.refl d)).trans (EqE.dh_assoc hE c b d).symm)
  exact (EqE.dh_assoc hE a b (c ⋆ d)).symm.trans ((EqE.mul2 (.refl a) h1).trans (EqE.dh_assoc hE a c (b ⋆ d)))

/-- The inverse is unique: `a*b = 1` gives `b = inv(a)`. -/
theorem EqE.inv_unique {a b : Semantics.Msg FN PN} (h : EqE E (a ⋆ b) 𝟙) : EqE E b a⁻¹ := by
  have h1 : EqE E b (b ⋆ (a ⋆ a⁻¹)) := ((EqE.mul2 (.refl b) (EqE.dh_inv hE a)).trans (EqE.dh_one hE b)).symm
  have h2 : EqE E (b ⋆ (a ⋆ a⁻¹)) ((a ⋆ b) ⋆ a⁻¹) :=
    (EqE.dh_assoc hE b a a⁻¹).trans (EqE.mul2 (EqE.dh_comm hE b a) (.refl _))
  exact h1.trans (h2.trans ((EqE.mul2 h (.refl _)).trans (EqE.one_mul hE _)))

/-- `inv(inv(x)) = x`. -/
theorem EqE.inv_inv (a : Semantics.Msg FN PN) : EqE E a⁻¹⁻¹ a :=
  (EqE.inv_unique hE ((EqE.dh_comm hE a⁻¹ a).trans (EqE.dh_inv hE a))).symm

/-- `inv(1) = 1`. -/
theorem EqE.inv_one : EqE E (𝟙⁻¹ : Semantics.Msg FN PN) 𝟙 :=
  (EqE.inv_unique hE (EqE.dh_one hE 𝟙)).symm

/-- `inv(x*y) = inv(x)*inv(y)`. -/
theorem EqE.inv_mul (a b : Semantics.Msg FN PN) : EqE E (a ⋆ b)⁻¹ (a⁻¹ ⋆ b⁻¹) := by
  refine (EqE.inv_unique hE ?_).symm
  exact (EqE.mul4 hE a b a⁻¹ b⁻¹).trans ((EqE.mul2 (EqE.dh_inv hE a) (EqE.dh_inv hE b)).trans (EqE.dh_one hE 𝟙))

/-- Cross-multiplication: `a*d = c*b` gives `a*inv(b) = c*inv(d)`. -/
theorem EqE.cross {a b c d : Semantics.Msg FN PN} (h : EqE E (a ⋆ d) (c ⋆ b)) : EqE E (a ⋆ b⁻¹) (c ⋆ d⁻¹) := by
  have h1 : EqE E (a ⋆ b⁻¹) ((a ⋆ b⁻¹) ⋆ (d ⋆ d⁻¹)) :=
    ((EqE.mul2 (.refl _) (EqE.dh_inv hE d)).trans (EqE.dh_one hE _)).symm
  have h2 : EqE E ((a ⋆ b⁻¹) ⋆ (d ⋆ d⁻¹)) ((c ⋆ b) ⋆ (d⁻¹ ⋆ b⁻¹)) :=
    (EqE.mul4 hE a b⁻¹ d d⁻¹).trans (EqE.mul2 h (EqE.dh_comm hE _ _))
  have h3 : EqE E ((c ⋆ b) ⋆ (d⁻¹ ⋆ b⁻¹)) (c ⋆ d⁻¹) :=
    (EqE.mul4 hE c b d⁻¹ b⁻¹).trans ((EqE.mul2 (.refl _) (EqE.dh_inv hE b)).trans (EqE.dh_one hE _))
  exact h1.trans (h2.trans h3)

/-! ## Products of lists and quotients of two products -/

omit hE in
/-- The product of a list: `x1*(x2*(… *1))`. -/
def prodL : List (Semantics.Msg FN PN) → Semantics.Msg FN PN
  | [] => 𝟙
  | x :: l => x ⋆ prodL l

theorem EqE.prodL_append : ∀ (l1 l2 : List (Semantics.Msg FN PN)),
    EqE E (prodL (l1 ++ l2)) (prodL l1 ⋆ prodL l2)
  | [], _ => (EqE.one_mul hE _).symm
  | x :: l, l2 => (EqE.mul2 (.refl x) (EqE.prodL_append l l2)).trans (EqE.dh_assoc hE _ _ _)

/-- Products of the same factors are equal. -/
theorem EqE.prodL_perm {l1 l2 : List (Semantics.Msg FN PN)} (h : l1.Perm l2) : EqE E (prodL l1) (prodL l2) := by
  induction h with
  | nil => exact .refl _
  | cons x _ ih => exact EqE.mul2 (.refl x) ih
  | swap x y l =>
    exact (EqE.dh_assoc hE _ _ _).trans ((EqE.mul2 (EqE.dh_comm hE _ _) (.refl _)).trans
      (EqE.dh_assoc hE _ _ _).symm)
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

omit hE in
/-- The quotient of two products: `(p1*…)*inv(n1*…)`. -/
def quot (P N : List (Semantics.Msg FN PN)) : Semantics.Msg FN PN := prodL P ⋆ (prodL N)⁻¹

/-- **Common factors cancel**: two quotients are equal if their cross products have the same
    factors. -/
theorem EqE.quot_perm {P N P' N' : List (Semantics.Msg FN PN)} (h : (P ++ N').Perm (P' ++ N)) :
    EqE E (quot P N) (quot P' N') :=
  EqE.cross hE ((EqE.prodL_append hE P N').symm.trans ((EqE.prodL_perm hE h).trans (EqE.prodL_append hE P' N)))

theorem EqE.quot_mul (P N P' N' : List (Semantics.Msg FN PN)) :
    EqE E (quot P N ⋆ quot P' N') (quot (P ++ P') (N ++ N')) :=
  (EqE.mul4 hE _ _ _ _).trans (EqE.mul2 (EqE.prodL_append hE P P').symm
    ((EqE.inv_mul hE _ _).symm.trans (EqE.inv1 (EqE.prodL_append hE N N').symm)))

theorem EqE.quot_inv (P N : List (Semantics.Msg FN PN)) : EqE E (quot P N)⁻¹ (quot N P) :=
  (EqE.inv_mul hE _ _).trans ((EqE.mul2 (.refl _) (EqE.inv_inv hE _)).trans (EqE.dh_comm hE _ _))

theorem EqE.quot_one : EqE E (𝟙 : Semantics.Msg FN PN) (quot [] []) := (EqE.dh_inv hE 𝟙).symm

theorem EqE.quot_atom (a : Semantics.Msg FN PN) : EqE E a (quot [a] []) :=
  ((EqE.mul2 (EqE.dh_one hE a) (EqE.inv_one hE)).trans (EqE.dh_one hE a)).symm

end Group

/-! # Part 3: products, inverses and powers of canonical messages -/

/-! ## The atoms of a message as an element of the group -/

/-- The atoms of a message as an element of the group of exponents, as `dhFactors` computes
    them for a value: the atoms that occur as factors, and those that occur as factors under
    an inverse. A product collects the atoms of its factors, an inverse exchanges the two
    lists, `1` has no atoms, and every other message is an atom. For example, the atoms of
    `a*inv(b*a)` are `[a]` and `[b, a]`. -/
def Semantics.Term.dhPN : Semantics.Msg FN PN → List (Semantics.Msg FN PN) × List (Semantics.Msg FN PN)
  | .app f args =>
    if f = "mult" then (args.flatMap fun a => a.dhPN.1, args.flatMap fun a => a.dhPN.2)
    else if f = "inv" ∧ args.length = 1 then (args.flatMap fun a => a.dhPN.2, args.flatMap fun a => a.dhPN.1)
    else if f = "one" ∧ args.length = 0 then ([], [])
    else ([.app f args], [])
  | m => ([m], [])

theorem dhPN_mult (args : List (Semantics.Msg FN PN)) :
    (Semantics.Term.app "mult" args).dhPN = (args.flatMap fun a => a.dhPN.1, args.flatMap fun a => a.dhPN.2) := by
  simp [Semantics.Term.dhPN]

theorem dhPN_inv (y : Semantics.Msg FN PN) : y⁻¹.dhPN = (y.dhPN.2, y.dhPN.1) := by
  simp [Semantics.Term.dhPN]

theorem dhPN_one : (𝟙 : Semantics.Msg FN PN).dhPN = ([], []) := by
  simp [Semantics.Term.dhPN]

theorem dhPN_atom {f : String} {args : List (Semantics.Msg FN PN)} (h1 : f ≠ "mult")
    (h2 : ¬ (f = "inv" ∧ args.length = 1)) (h3 : ¬ (f = "one" ∧ args.length = 0)) :
    (Semantics.Term.app f args).dhPN = ([.app f args], []) := by
  have h3' : ¬ (f = "one" ∧ args = []) := fun h => h3 ⟨h.1, by simp [h.2]⟩
  simp [Semantics.Term.dhPN, h1, h2, h3']

section GroupPN

variable {E : List Equation} (hE : ∀ r ∈ dhEquations, r ∈ E)
include hE

/-- **A message is the quotient of its atoms**, if its products have two arguments. -/
theorem EqE.dhPN : ∀ {m : Semantics.Msg FN PN}, m.DHBinary → EqE E m (quot m.dhPN.1 m.dhPN.2) := by
  intro m
  induction m using Semantics.Msg.ind with
  | hpub p => intro _; simp only [Semantics.Term.dhPN]; exact EqE.quot_atom hE _
  | hfresh n => intro _; simp only [Semantics.Term.dhPN]; exact EqE.quot_atom hE _
  | happ f args ih =>
    intro hb
    cases hb with
    | app _ _ hlen hargs =>
      by_cases h1 : f = "mult"
      · subst h1
        obtain ⟨a, b, rfl⟩ : ∃ a b, args = [a, b] := by
          match args, hlen rfl with
          | [a, b], _ => exact ⟨a, b, rfl⟩
        rw [dhPN_mult]
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
        exact (EqE.mul2 (ih a (by simp) (hargs a (by simp))) (ih b (by simp) (hargs b (by simp)))).trans
          (EqE.quot_mul hE _ _ _ _)
      by_cases h2 : f = "inv" ∧ args.length = 1
      · obtain ⟨rfl, hlen'⟩ := h2
        obtain ⟨y, rfl⟩ := List.length_eq_one_iff.1 hlen'
        rw [dhPN_inv]
        exact (EqE.inv1 (ih y (by simp) (hargs y (by simp)))).trans (EqE.quot_inv hE _ _)
      by_cases h3 : f = "one" ∧ args.length = 0
      · obtain ⟨rfl, hlen'⟩ := h3
        obtain rfl := List.length_eq_zero_iff.1 hlen'
        rw [dhPN_one]
        exact EqE.quot_one hE
      · rw [dhPN_atom h1 h2 h3]
        exact EqE.quot_atom hE _

end GroupPN
/-! # Part 2: the equations of bilinear pairing -/

/-- The equations of bilinear pairing (`Semantics.emCommutativity` and
    `Semantics.bpRewriteRules`), with the variables `x0`, `x1`, `x3`, `x4` and the function
    symbols written out. -/
def bpEquations : List Equation :=
  [⟨.app "em" [.var 3, .var 4], .app "em" [.var 4, .var 3]⟩,
   ⟨.app "pmult" [.app "one" [], .var 3], .var 3⟩,
   ⟨.app "pmult" [.var 0, .app "pmult" [.var 1, .var 3]], .app "pmult" [.app "mult" [.var 0, .var 1], .var 3]⟩,
   ⟨.app "em" [.app "pmult" [.var 0, .var 3], .var 4], .app "exp" [.app "em" [.var 3, .var 4], .var 0]⟩]

theorem bpEqs_eq : [Semantics.emCommutativity] ++ Semantics.bpRewriteRules = bpEquations := rfl

section BPEq

variable {E : List Equation} (hE : ∀ r ∈ bpEquations, r ∈ E)
include hE

/-- `em(p, q) = em(q, p)`. -/
theorem EqE.bp_comm (p q : Semantics.Msg FN PN) : EqE E (.app "em" [p, q]) (.app "em" [q, p]) := by
  have := Step.root (R := E) (hE _ (by simp [bpEquations]) : (bpEquations[0]'(by decide)) ∈ E)
    (fun n => match n with | 3 => p | _ => q)
  exact .step (by simpa [bpEquations, EquationTerm.inst_var, EquationTerm.inst_app] using this)

/-- `pmult(1, p) = p`. -/
theorem EqE.bp_one (p : Semantics.Msg FN PN) : EqE E (.app "pmult" [𝟙, p]) p := by
  have := Step.root (R := E) (hE _ (by simp [bpEquations]) : (bpEquations[1]'(by decide)) ∈ E) (fun _ => p)
  exact .step (by simpa [bpEquations, EquationTerm.inst_var, EquationTerm.inst_app] using this)

/-- `pmult(x, pmult(y, p)) = pmult(x*y, p)`. -/
theorem EqE.bp_pmult (x y p : Semantics.Msg FN PN) :
    EqE E (.app "pmult" [x, .app "pmult" [y, p]]) (.app "pmult" [x ⋆ y, p]) := by
  have := Step.root (R := E) (hE _ (by simp [bpEquations]) : (bpEquations[2]'(by decide)) ∈ E)
    (fun n => match n with | 0 => x | 1 => y | _ => p)
  exact .step (by simpa [bpEquations, EquationTerm.inst_var, EquationTerm.inst_app] using this)

/-- `em(pmult(x, p), q) = em(p, q)^x`. -/
theorem EqE.bp_em (x p q : Semantics.Msg FN PN) :
    EqE E (.app "em" [.app "pmult" [x, p], q]) (Semantics.Term.app "em" [p, q] ^^ x) := by
  have := Step.root (R := E) (hE _ (by simp [bpEquations]) : (bpEquations[3]'(by decide)) ∈ E)
    (fun n => match n with | 0 => x | 3 => p | _ => q)
  exact .step (by simpa [bpEquations, EquationTerm.inst_var, EquationTerm.inst_app] using this)

omit hE in
theorem EqE.pmult2 {a a' b b' : Semantics.Msg FN PN} (ha : EqE E a a') (hb : EqE E b b') :
    EqE E (.app "pmult" [a, b]) (.app "pmult" [a', b']) :=
  (EqE.congr_arg "pmult" [] [b] ha).trans (EqE.congr_arg "pmult" [a'] [] hb)

omit hE in
theorem EqE.em2 {a a' b b' : Semantics.Msg FN PN} (ha : EqE E a a') (hb : EqE E b b') :
    EqE E (.app "em" [a, b]) (.app "em" [a', b']) :=
  (EqE.congr_arg "em" [] [b] ha).trans (EqE.congr_arg "em" [a'] [] hb)

/-- `em(pmult(s, p), pmult(t, q)) = em(p, q)^(s*t)`. -/
theorem EqE.bp_em2 (hD : ∀ r ∈ dhEquations, r ∈ E) (s t p q : Semantics.Msg FN PN) :
    EqE E (.app "em" [.app "pmult" [s, p], .app "pmult" [t, q]]) (Semantics.Term.app "em" [p, q] ^^ (s ⋆ t)) := by
  have h1 : EqE E (.app "em" [p, .app "pmult" [t, q]]) (Semantics.Term.app "em" [p, q] ^^ t) :=
    (EqE.bp_comm hE _ _).trans ((EqE.bp_em hE t q p).trans (EqE.exp2 (EqE.bp_comm hE q p) (.refl t)))
  exact (EqE.bp_em hE s p _).trans ((EqE.exp2 h1 (.refl s)).trans
    ((EqE.dh_exp hD _ t s).trans (EqE.exp2 (.refl _) (EqE.dh_comm hD t s))))

end BPEq

end Tamarin
