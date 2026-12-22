/-
  The factor restriction of a theory's rules, as a check.

  Schmidt's thesis restricts protocol rules so that they create no products the attacker
  could take apart (Definition 3.4, P5 and P6): a rule is *factor-restricted* if the accessible
  factors of its conclusions are among those of its premises (Definition A.3, Lemma A.4). A
  position is *accessible* if it is not at or below the exponent of an exponentiation
  (Definition A.1). Bilinear pairing similarly hides the scalar of a scaled point.
  The *accessible factors* of a term are the factors of its products at
  accessible positions (Definition A.2). The realisation of Diffie-Hellman needs this of the
  protocol nodes (Lemma A.14: every accessible factor of a conclusion was deduced before).
  Tamarin does not enforce the restriction: it only warns (`multRestrictedReport`,
  `Theory/Tools/Wellformedness.hs`), and its constraint solving relies on it (the
  `illegalCoerce` of products, `Goals.hs`, "unnecessary, since the protocol is
  *-restricted"). So the checker checks it, on the rules the dependency graphs are made of
  (the variants `V`).

  * `accArgs`, `accSubs`: the arguments at accessible positions, the subterms at accessible
    positions; `factors` (the thesis's `factors`, up to inverses: a factor `t` stands for `t`
    and `t⁻¹`), `afactors`, `accMult`, `accVars`.
  * The check `Rule.factorRestrictedB`: in every conclusion no product at an accessible
    position, and every message variable at an accessible position of a conclusion occurs at
    an accessible position of a premise. `factorRestricted V` checks every rule.
  * The property `Rule.FactorRestricted`: for every valuation that respects sorts, every
    accessible factor of an instance of a conclusion's term is an accessible factor of the
    instance of a premise's term. `Rule.factorRestricted_of_check`, `factorRestricted_sound`:
    the check gives it.

  The property is about the syntactic instances `t.inst θ`, not their normal forms: a node of
  a normal dependency graph carries the canonical representatives of instances that are in
  normal form already (N1), so no normalisation intervenes. The lemma `mem_afactors_cn` in
  `FactorsM.lean` handles the change of representative when `cn` reorders and re-nests products.
-/
import TamarinCertCore.DGraph

set_option autoImplicit false

namespace Tamarin.Cert.DH

open Tamarin.Semantics

set_option linter.unusedSimpArgs false

variable {F P W : Type}

variable {bp : Bool}

/-- The functions that hide a scalar for factor availability. -/
def hiddenScalars (bp : Bool) : List FunctionSymbolName :=
  if bp then ["exp", "pmult"] else ["exp"]

/-! ## Accessible positions -/

/-- The arguments of an application of `f` at accessible positions: all but the exponent (the
    second argument) of `exp` and the scalar (first argument) of `pmult`. -/
def accArgs (bp : Bool) {α : Type} (f : FunctionSymbolName) (args : List α) : List α :=
  if f = "exp" then args.take 1 ++ args.drop 2 else if bp = true ∧ f = "pmult" then args.drop 1 else args

theorem mem_of_mem_accArgs {α : Type} {f : FunctionSymbolName} {args : List α} {a : α}
    (h : a ∈ accArgs bp f args) : a ∈ args := by
  unfold accArgs at h
  split at h
  · rcases List.mem_append.1 h with h | h
    · exact List.mem_of_mem_take h
    · exact List.mem_of_mem_drop h
  · split at h
    · exact List.mem_of_mem_drop h
    · exact h

theorem accArgs_map {α β : Type} (g : α → β) (f : FunctionSymbolName) (args : List α) :
    accArgs bp f (args.map g) = (accArgs bp f args).map g := by
  unfold accArgs
  split
  · rw [List.map_append, List.map_take, List.map_drop]
  · split
    · rw [List.map_drop]
    · rfl

theorem accArgs_of_ne {α : Type} {f : FunctionSymbolName} (h : f ∉ (hiddenScalars bp)) (args : List α) :
    accArgs bp f args = args := by
  cases bp <;> simp [hiddenScalars] at h
  · simp [accArgs, h]
  · simp [accArgs, h.1, h.2]

/-- The subterms at accessible positions, the term itself first. -/
def accSubs (bp : Bool) : Term F P W → List (Term F P W)
  | .app f args => .app f args :: (accArgs bp f args.attach).flatMap (fun ⟨a, _⟩ => accSubs bp a)
  | t => [t]
termination_by t => sizeOf t
decreasing_by
  rename_i h
  have := List.sizeOf_lt_of_mem h
  simp_wf
  omega

theorem accSubs_app (f : FunctionSymbolName) (args : List (Term F P W)) :
    accSubs bp (.app f args) = .app f args :: (accArgs bp f args).flatMap (accSubs bp) := by
  rw [accSubs.eq_def]
  dsimp only
  congr 1
  conv => rhs; rw [← List.attach_map_subtype_val args, accArgs_map, List.flatMap_map]

theorem accSubs_var (v : W) : accSubs bp (.var v : Term F P W) = [.var v] := by
  rw [accSubs.eq_def]

theorem accSubs_pub (p : P) : accSubs bp (.pub p : Term F P W) = [.pub p] := by
  rw [accSubs.eq_def]

theorem accSubs_fresh (n : F) : accSubs bp (.fresh n : Term F P W) = [.fresh n] := by
  rw [accSubs.eq_def]

theorem self_mem_accSubs (t : Term F P W) : t ∈ accSubs bp t := by
  cases t <;> simp [accSubs_app, accSubs_var, accSubs_pub, accSubs_fresh]

/-- The accessible subterms of an accessible argument are accessible subterms. -/
theorem accSubs_sub_of_accArg {f : FunctionSymbolName} {args : List (Term F P W)} {a : Term F P W}
    (ha : a ∈ accArgs bp f args) : ∀ s ∈ accSubs bp a, s ∈ accSubs bp (.app f args) := by
  intro s hs
  rw [accSubs_app]
  exact List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨a, ha, hs⟩)

/-! ## Factors -/

/-- A product: an application of `mult`. -/
def isMult : Term F P W → Bool
  | .app f _ => f == "mult"
  | _ => false

-- `factors` (the factors of a term up to inverses) is defined in `Cert/DGraph.lean`, where the
-- condition `GInst.ForbiddenExp` of the deductions uses it.

/-- **The accessible factors** of a term: the factors of its products at accessible positions
    (thesis Definition A.2). -/
def afactors (bp : Bool) (t : Term F P W) : List (Term F P W) :=
  (accSubs bp t).flatMap (fun s => if isMult s then factors s else [])

/-- A product at an accessible position. -/
def accMult (bp : Bool) (t : Term F P W) : Bool := (accSubs bp t).any isMult

/-- The variables at accessible positions. -/
def accVars (bp : Bool) (t : Term F P W) : List W :=
  (accSubs bp t).filterMap (fun | .var v => some v | _ => none)

theorem mem_accVars {t : Term F P W} {v : W} : v ∈ accVars bp t ↔ .var v ∈ accSubs bp t := by
  unfold accVars
  simp only [List.mem_filterMap]
  constructor
  · rintro ⟨s, hs, he⟩
    cases s <;> simp at he
    subst he; exact hs
  · intro h; exact ⟨_, h, rfl⟩

/-! ## The check -/

/-- The variables at accessible positions of the premises of a rule. -/
def premAccVars (bp : Bool) (r : Semantics.Rule) : List Var :=
  r.premises.flatMap (fun fa => fa.args.flatMap (accVars bp))

/-- **The factor restriction of a rule, as a check**: no conclusion has a product at an
    accessible position, and every message variable at an accessible position of a conclusion
    is at an accessible position of a premise. -/
def _root_.Tamarin.Semantics.Rule.factorRestrictedB (r : Semantics.Rule) (bp := false) : Bool :=
  r.conclusions.all fun fa => fa.args.all fun t =>
    !accMult bp t && (accVars bp t).all fun v => v.sort != .msg || (premAccVars bp r).contains v

/-- The check for every rule of a list (the variants of a theory's rules). -/
def factorRestricted (V : List Semantics.Rule) (bp := false) : Bool := V.all (·.factorRestrictedB bp)

/-! ## The property -/

variable (FN PN) in
/-- **A factor-restricted rule** (thesis Definition A.3, for the syntactic instances): under a
    valuation that respects sorts, every accessible factor of the instance of a conclusion's
    term is an accessible factor of the instance of a premise's term. -/
def _root_.Tamarin.Semantics.Rule.FactorRestricted [PubConst PN] (sig : Signature)
    (r : Semantics.Rule) : Prop :=
  ∀ θ : GSubst FN PN, θ.RespectsSorts sig →
    ∀ fa ∈ r.conclusions, ∀ t ∈ fa.args, ∀ z ∈ afactors sig.bp (t.inst θ),
      ∃ fa' ∈ r.premises, ∃ t' ∈ fa'.args, z ∈ afactors sig.bp (t'.inst θ)

variable {FN PN : Type} [PubConst PN]

/-- The accessible subterms of an instance: instances of accessible subterms of the pattern
    that are no variables, or accessible subterms of the value of a variable at an accessible
    position. -/
theorem accSubs_inst (θ : GSubst FN PN) :
    ∀ (t : TheoryTerm), ∀ z ∈ accSubs bp (t.inst θ),
      (∃ s ∈ accSubs bp t, (∀ v, s ≠ .var v) ∧ z = s.inst θ) ∨
      (∃ v ∈ accVars bp t, z ∈ accSubs bp (θ v))
  | .var v, z, hz => by
    rw [Term.inst_var] at hz
    exact .inr ⟨v, mem_accVars.2 (by rw [accSubs_var]; simp), hz⟩
  | .pub p, z, hz => by
    rw [Term.inst_pub, accSubs_pub, List.mem_singleton] at hz
    refine .inl ⟨.pub p, self_mem_accSubs _, ?_, ?_⟩
    · intro v h; cases h
    · rw [hz, Term.inst_pub]
  | .fresh e, _, _ => e.elim
  | .app f args, z, hz => by
    rw [Term.inst_app, accSubs_app, accArgs_map, List.flatMap_map] at hz
    rcases List.mem_cons.1 hz with rfl | hz
    · refine .inl ⟨.app f args, self_mem_accSubs _, ?_, (Term.inst_app θ f args).symm⟩
      intro v h; cases h
    · obtain ⟨a, ha, hza⟩ := List.mem_flatMap.1 hz
      have := List.sizeOf_lt_of_mem (mem_of_mem_accArgs ha)
      rcases accSubs_inst θ a z hza with ⟨s, hs, hnv, rfl⟩ | ⟨v, hv, hzv⟩
      · exact .inl ⟨s, accSubs_sub_of_accArg ha s hs, hnv, rfl⟩
      · exact .inr ⟨v, mem_accVars.2 (accSubs_sub_of_accArg ha _ (mem_accVars.1 hv)), hzv⟩
termination_by t => sizeOf t
decreasing_by all_goals (simp_wf; omega)

/-- The accessible subterms of the value of a variable at an accessible position are accessible
    subterms of the instance. -/
theorem accSubs_val_sub (θ : GSubst FN PN) :
    ∀ (t : TheoryTerm) (v : Var), v ∈ accVars bp t → ∀ z ∈ accSubs bp (θ v), z ∈ accSubs bp (t.inst θ)
  | .var w, v, hv, z, hz => by
    rw [mem_accVars, accSubs_var, List.mem_singleton] at hv
    cases hv
    rwa [Term.inst_var]
  | .pub p, v, hv, _, _ => by
    rw [mem_accVars, accSubs_pub, List.mem_singleton] at hv; cases hv
  | .fresh e, _, _, _, _ => e.elim
  | .app f args, v, hv, z, hz => by
    rw [mem_accVars, accSubs_app] at hv
    rcases List.mem_cons.1 hv with h | hv
    · cases h
    · obtain ⟨a, ha, hva⟩ := List.mem_flatMap.1 hv
      have := List.sizeOf_lt_of_mem (mem_of_mem_accArgs ha)
      have ih := accSubs_val_sub θ a v (mem_accVars.2 hva) z hz
      rw [Term.inst_app]
      exact accSubs_sub_of_accArg (by rw [accArgs_map]; exact List.mem_map_of_mem ha) z ih
termination_by t => sizeOf t
decreasing_by all_goals (simp_wf; omega)

/-- An instance of a pattern that is no variable is a product only if the pattern is one. -/
theorem isMult_inst (θ : GSubst FN PN) {s : TheoryTerm} (hs : ∀ v, s ≠ .var v) :
    isMult (s.inst θ) = isMult s := by
  cases s with
  | var v => exact absurd rfl (hs v)
  | pub p => rw [Term.inst_pub]; rfl
  | fresh e => exact e.elim
  | app f args => rw [Term.inst_app]; rfl

omit [PubConst PN] in
/-- A number has no product. -/
theorem not_isMult_of_isNat {m : Msg FN PN} (h : m.IsNat) : ∀ s ∈ accSubs bp m, isMult s = false := by
  induction h with
  | one =>
    intro s hs
    rw [accSubs_app, accArgs_of_ne (by cases bp <;> decide)] at hs
    simp only [List.flatMap_nil, List.mem_singleton] at hs
    subst hs; rfl
  | plus _ _ iha ihb =>
    intro s hs
    rw [accSubs_app, accArgs_of_ne (by cases bp <;> decide)] at hs
    simp only [List.mem_cons, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.mem_append] at hs
    rcases hs with rfl | hs | hs
    · rfl
    · exact iha s hs
    · exact ihb s hs

omit [PubConst PN] in
/-- The value of a variable of another sort than *msg* has no product. -/
theorem not_isMult_val {sig : Signature} {θ : GSubst FN PN} (hθ : θ.RespectsSorts sig) {v : Var}
    (hv : v.sort ≠ .msg) : ∀ s ∈ accSubs bp (θ v), isMult s = false := by
  have hd := hθ v
  revert hd
  cases hs : v.sort with
  | msg => exact absurd hs hv
  | fresh => intro ⟨n, hn⟩; rw [hn, accSubs_fresh]; simp [isMult]
  | pub => intro ⟨p, hp⟩; rw [hp, accSubs_pub]; simp [isMult]
  | nat => intro hn; exact not_isMult_of_isNat hn

/-- **The check gives the factor restriction.** -/
theorem _root_.Tamarin.Semantics.Rule.factorRestricted_of_check {sig : Signature}
    {r : Semantics.Rule} (h : r.factorRestrictedB sig.bp = true) : r.FactorRestricted FN PN sig := by
  intro θ hθ fa hfa t ht z hz
  have hc := List.all_eq_true.1 (List.all_eq_true.1 h fa hfa) t ht
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true, Bool.or_eq_true,
    bne_iff_ne, ne_eq] at hc
  obtain ⟨hnm, hvars⟩ := hc
  obtain ⟨s, hs, hz⟩ := List.mem_flatMap.1 hz
  have hms : isMult s = true := by
    cases h' : isMult s
    · rw [h'] at hz; simp at hz
    · rfl
  simp only [hms, ite_true] at hz
  rcases accSubs_inst θ t s hs with ⟨s0, hs0, hnv, rfl⟩ | ⟨v, hv, hsv⟩
  · -- a product of the pattern at an accessible position: excluded by the check
    rw [isMult_inst θ hnv] at hms
    have : accMult sig.bp t = true := List.any_eq_true.2 ⟨s0, hs0, hms⟩
    rw [this] at hnm; cases hnm
  · rcases hvars v hv with hsort | hprem
    · rw [not_isMult_val hθ hsort s hsv] at hms; cases hms
    · obtain ⟨fa', hfa', t', ht', hv'⟩ := by
        simpa only [premAccVars, List.contains_iff_mem, List.mem_flatMap] using hprem
      refine ⟨fa', hfa', t', ht', List.mem_flatMap.2 ⟨s, accSubs_val_sub θ t' v hv' s hsv, ?_⟩⟩
      simp only [hms, ite_true]; exact hz

/-- **A theory's rules that pass the check are factor-restricted.** -/
theorem factorRestricted_sound {sig : Signature} {V : List Semantics.Rule}
    (h : factorRestricted V sig.bp = true) : ∀ r ∈ V, r.FactorRestricted FN PN sig :=
  fun r hr => Rule.factorRestricted_of_check (List.all_eq_true.1 h r hr)

end Tamarin.Cert.DH
