import TamarinCert.Algebra.Main
import TamarinShared.Sorted

/-!
# Numeric signatures in the graph checker

The algebra library treats addition as an ordinary AC symbol. Work in a larger
message domain with that interpretation, keeping the source equations. For
normalization we prove that every reduction stays in the original domain.
For variants we only need coverage of source instances. Widening a numeric
variable to a message variable permits extra instances. Uniqueness of normal
forms lets us recover a sorted valuation for each required instance.
-/

namespace Tamarin.Cert.Algebra

open Tamarin.Semantics Tamarin.Replay.Algebra
open TamarinAlgebra (Variable EquivB)
open TamarinAlgebra.Rewriting (ruleRoot Reduces)

/-- An unsorted presentation used only for algebra queries. -/
def numericalEnvelope (sig : Signature) : Signature :=
  { sig with nat := false
             funs := ⟨"%1",0,false⟩ :: ⟨"%+",2,false⟩ :: sig.funs
             ac := ⟨"%+",none,none⟩ :: sig.ac }

section Normalization

variable {FN PN : Type}
  {sig : Signature}

private def Preserves (sig : Signature) (x y : Msg FN PN) : Prop :=
  (x.Built sig → y.Built sig) ∧ (x.IsNat → y.IsNat)

private theorem Preserves.trans {x y z : Msg FN PN} (h : Preserves sig x y)
    (k : Preserves sig y z) : Preserves sig x z :=
  ⟨k.1 ∘ h.1, k.2 ∘ h.2⟩

private theorem Preserves.app {f : FunctionSymbolName} {xs ys : List (Msg FN PN)}
    (len : xs.length = ys.length)
    (args : ∀ y ∈ ys, ∃ x ∈ xs, Preserves sig x y) :
    Preserves sig (.app f xs) (.app f ys) := by
  have num : Msg.IsNat (.app f xs) → Msg.IsNat (.app f ys) := by
    intro hn
    cases hn with
    | one =>
      have : ys = [] := List.length_eq_zero_iff.mp len.symm
      subst ys; exact .one
    | @plus a b ha hb =>
      have all : ∀ y ∈ ys, y.IsNat := by
        intro y hy
        obtain ⟨x,hx,h⟩ := args y hy
        apply h.2
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
        rcases hx with rfl | rfl <;> assumption
      match ys, len, all with
      | [u,v], _, h => exact .plus (h u (by simp)) (h v (by simp))
  refine ⟨fun h => built_app_cases.mpr ⟨?_,?_⟩,num⟩
  · rcases (built_app_cases.mp h).1 with hs | ⟨hn,ht⟩
    · exact .inl (len ▸ hs)
    · exact .inr ⟨hn,num ht⟩
  · intro y hy
    obtain ⟨x,hx,pr⟩ := args y hy
    exact pr.1 (built_app_args h x hx)

/-- Every right-hand side is well sorted and its variables occur on the left. -/
def sortedRules (sig : Signature) : Bool :=
  sig.rewriteRules.all fun e =>
    EquationTerm.declaredB sig e.rhs && e.rhs.vars.all e.lhs.vars.contains

variable [DecidableEq FN] [DecidableEq PN] [PubConst PN]

private theorem step_preserves (roots : RewriteRoots sig) (rules : sortedRules sig)
    {x y : Msg FN PN} (step : Tamarin.Step sig.rewriteRules x y) : Preserves sig x y := by
  induction step with
  | @root e he θ =>
    have h := List.all_eq_true.mp rules e he
    simp only [Bool.and_eq_true,List.all_eq_true,List.contains_iff_mem] at h
    refine ⟨fun hb => declaredB_inst_built θ _ h.1 fun n hn =>
      Msg.Built.sub (EquationTerm.sub_inst θ _ n (h.2 n hn)) hb, fun hn => ?_⟩
    exact False.elim (roots.irreducibleMod_domain (k := .nat) (by decide) hn _
      (.refl _) _ (.root he θ))
  | @arg a b f pre post _ ih =>
    apply Preserves.app (by simp)
    intro y hy
    simp only [List.mem_append,List.mem_cons] at hy
    rcases hy with hy | rfl | hy
    · exact ⟨y, by simp [hy], id, id⟩
    · exact ⟨a, by simp, ih⟩
    · exact ⟨y, by simp [hy], id, id⟩

private theorem reduces_preserves {s : TamarinAlgebra.Signature}
    {n : Names FN PN s} {S : ACSyms} {R : TamarinAlgebra.Problem s}
    (roots : RewriteRoots sig) (rules : sortedRules sig)
    (hx : AxiomsExact n.toSymbols S sig.acEquations) (hin : RulesIn n.toSymbols sig.rewriteRules R)
    (ρ : Variable → Msg FN PN) {a b : TamarinAlgebra.Term s} (h : Reduces (ruleRoot R) a b) :
    Preserves sig (n.term ρ a) (n.term ρ b) := by
  have basis : ∀ {a b : TamarinAlgebra.Term s}, EquivB a b →
      Preserves sig (n.term ρ a) (n.term ρ b) := by
    intro a b he
    have eq := equivB_lower hx ρ he
    exact ⟨(built_of_eqE (sigAxioms sig) eq).mp,(isNat_of_eqE (sigAxioms sig) eq).mp⟩
  induction h with
  | basis h => exact basis h
  | step h =>
    obtain ⟨a,b,h₁,st,h₂⟩ := h
    exact (basis h₁).trans ((step_preserves roots rules (step_lower hin ρ st)).trans (basis h₂))
  | trans _ _ ih jh => exact ih.trans jh
  | free f a b _ ih =>
    apply Preserves.app (by simp)
    intro y hy
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hy
    exact ⟨_,List.mem_ofFn.mpr ⟨i,rfl⟩, ih i⟩
  | comm f _ _ ih jh | ac f _ _ ih jh =>
    apply Preserves.app (by simp)
    intro y hy
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl | rfl
    · exact ⟨_,List.mem_cons_self ..,ih⟩
    · exact ⟨_,List.mem_cons_of_mem _ (List.mem_singleton_self _),jh⟩

@[simp] theorem numericalEnvelope_rewriteRules (sig : Signature) :
    (numericalEnvelope sig).rewriteRules = sig.rewriteRules := by
  simp [numericalEnvelope,Signature.rewriteRules,Signature.stated,acSymRewriteRules]
  rfl

theorem numericalEnvelope_ac (hn : sig.nat) :
    (numericalEnvelope sig).acEquations = sig.acEquations := by
  simp [numericalEnvelope,Signature.acEquations,hn,natEqs,BuiltinConstant.natPlus]
  rfl

omit [DecidableEq FN] [DecidableEq PN] [PubConst PN] in
theorem built_envelope {x : Msg FN PN} (h : x.Built sig) : x.Built (numericalEnvelope sig) := by
  induction h with
  | pub p => exact .pub p
  | fresh n => exact .fresh n
  | app f args hs _ ih =>
    exact .app f _ (by simp [numericalEnvelope, Signature.hasSym] at hs ⊢; simp [hs]) ih
  | nat t _ ht =>
    induction ht with
    | one => exact .app _ _ (by simp [numericalEnvelope,Signature.hasSym,BuiltinConstant.natOne]) (by simp)
    | plus _ _ ih jh =>
      exact .app _ _ (by simp [numericalEnvelope,Signature.hasSym,BuiltinConstant.natPlus])
        (by simpa using And.intro ih jh)

/-- With the same axioms and the same rewrite rules, normalization in a larger
    message domain also produces a representative in the source domain. -/
theorem facts_of_extension [Nonempty FN]
    {ext : Signature} {budget : Nat}
    (roots : RewriteRoots sig) (rules : sortedRules sig)
    (hdecl : ∀ θ : GSubst FN PN, θ.RespectsSorts sig →
      ∀ t : TheoryTerm, Term.declared sig t = true → (t.inst θ).Built sig)
    (hsub : ∀ m : Msg FN PN, m.Built sig → m.Built ext)
    (hac : ext.acEquations = sig.acEquations)
    (hr : ext.rewriteRules = sig.rewriteRules)
    (hnat : ext.nat = false) (hc : sigChecks ext budget) : EqFacts FN PN sig := by
  let k0 : FN := Classical.choice inferInstance
  let p0 : PN := PubConst.const ""
  unfold sigChecks at hc
  split at hc
  · cases hc
  rename_i T ht
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨hcert,hsym⟩,hrules⟩ := hc
  obtain ⟨R, P, _, hex, hb, hcp, _, decl⟩ := rules_of_checks hcert hrules
  have ok := symOk_of_checks hsym
  have hax := sigAxioms ext
  rw [hac] at hax
  rw [hr] at hex decl
  refine ⟨?_,?_,roots.instNormal,hdecl,fun m hm =>
    (built_of_eqE (sig := sig) (sigAxioms sig) (eqE_cn (sigAxioms sig) m)).mp hm⟩
  · intro a b ha hb' hna hnb he
    exact uniqueNF_built ok hax hex hb hcp hnat k0 p0 decl (hsub a ha) (hsub b hb') hna hnb he
  intro x m hm
  by_cases hk : x.sort = .msg
  · rw [hk] at hm ⊢
    let L := msgFresh m
    let Q := msgPub m
    let ρ : Variable → Msg FN PN := fun _ => .pub p0
    obtain ⟨t, hl, he, -⟩ := ok.rep_built hnat L k0 Q p0 m (hsub m hm) (fun _ h => h) (fun _ h => h)
    obtain ⟨w, hred, hn, -⟩ := exists_normalForm hcp t
    let n := names (Encoding.ofSignature ext []) T (atomMsg L k0 Q p0)
    have hw := live_reducesG (n := n) hex hb hred hl
    have ax := ok.axiomsExact hax
    have norm := irreducibleMod_of_normal (n := n) ok.symbolsInjective (atomsInjective _ T L k0 Q p0) ax ρ
      hex hb (ok.live_msg (liveAtom_sort L Q)) hw hn
    have keep := reduces_preserves (n := n) roots rules ax hex.sound ρ hred
    have eq := eqE_of_reducesMod (n := n) ax hex.sound ρ hred
    rw [he ρ] at keep eq
    exact ⟨_,keep.1 hm, Signature.eqE_iff_completed.mpr eq, norm⟩
  · exact ⟨m,hm,.refl _,roots.irreducibleMod_domain hk hm⟩

/-- Normalization and uniqueness on the original sorted message domain. -/
theorem numericFacts [Nonempty FN] {budget : Nat} (hn : sig.nat)
    (roots : RewriteRoots sig) (rules : sortedRules sig)
    (safe : TamarinDyLean.NatSyms sig)
    (hc : sigChecks (numericalEnvelope sig) budget) : EqFacts FN PN sig :=
  facts_of_extension roots rules (fun _ h => Term.inst_built safe h) (fun _ => built_envelope)
    (numericalEnvelope_ac hn) (numericalEnvelope_rewriteRules sig) rfl hc

end Normalization

section Variants

/-- Tag both sets of names so equally named message and numeric variables stay distinct. -/
def widenedVar (x : Var) : Var :=
  if x.sort = .nat then ⟨"n" ++ x.name, .msg⟩
  else ⟨"v" ++ x.name, x.sort⟩

def widenTerm (t : TheoryTerm) := t.substF (fun x => .var (widenedVar x))

/-- Ask for the images of numeric variables along with the rule. Even a
    counter that only occurs inside a reducible term has a sorted image. -/
private def countersOf (ru : Semantics.Rule) : List TheoryTerm :=
  (((ruleTerms ru).flatMap Term.vars).filter (·.sort == .nat)).eraseDups.map Term.var

private def variantQuery (ru : Semantics.Rule) := countersOf ru ++ ruleTerms ru

private def restoreVar (xs : Std.HashSet Var) (x : Var) : Var :=
  match x.sort with
  | .msg => if x ∈ xs then ⟨"m" ++ x.name,.nat⟩ else x
  | .nat => ⟨"n" ++ x.name,.nat⟩
  | _ => x

private def restoreTerm (xs : Std.HashSet Var) (t : TheoryTerm) :=
  t.substF fun x => .var (restoreVar xs x)

private def restoreRule (ru : Semantics.Rule) (row : List TheoryTerm) : Semantics.Rule :=
  let n := (countersOf ru).length
  let xs := Std.HashSet.ofList ((row.take n).flatMap Term.vars)
  variantRule ru ((row.drop n).map (restoreTerm xs))

def numericRuleVariants (sig : Signature) (fuel : Nat) (ru : Semantics.Rule) :=
  (termVariants (numericalEnvelope sig) fuel ((variantQuery ru).map widenTerm)).map
    fun rows => rows.map (restoreRule ru)

/-- Compute rule variants in the larger domain. Any unanswered query fails the batch. -/
def numericVariants (T : Theory) (fuel : Nat) :=
  collectVariants T.rules (numericRuleVariants T.sig fuel)

open TamarinAlgebra.Rewriting (Aligned)

variable {sig : Signature} {FN PN : Type} [PubConst PN]

private theorem widenedVar_inj {x y : Var} (h : widenedVar x = widenedVar y) : x = y := by
  obtain ⟨x,k⟩ := x
  obtain ⟨y,j⟩ := y
  cases k <;> cases j <;> simp [widenedVar] at h ⊢ <;> try exact h
  all_goals have := congrArg String.toList h; simp at this

private theorem widenValuation (hn : sig.nat) {θ : GSubst FN PN}
    (hs : θ.RespectsSorts sig) :
    ∃ ρ : GSubst FN PN, ρ.RespectsSorts (numericalEnvelope sig) ∧
      (∀ y, ∃ x, ρ y = θ x) ∧
      ∀ t : TheoryTerm, (widenTerm t).inst ρ = t.inst θ := by
  classical
  let ρ : GSubst FN PN := fun y => if h : ∃ x, widenedVar x = y then θ h.choose else θ y
  have atVar (x : Var) : ρ (widenedVar x) = θ x := by
    have h : ∃ z, widenedVar z = widenedVar x := ⟨x,rfl⟩
    exact (dite_eq_left h).trans (congrArg θ (widenedVar_inj h.choose_spec))
  refine ⟨ρ, ?_, ?_, ?_⟩
  · intro y
    by_cases h : ∃ x, widenedVar x = y
    · obtain ⟨x,rfl⟩ := h
      rw [atVar]
      have hx := hs x
      obtain ⟨x,k⟩ := x
      cases k <;> simp [widenedVar, InDomain] at hx ⊢
      all_goals first | exact hx | exact built_envelope hx | exact built_envelope (.nat _ hn hx)
    · simp only [ρ,dite_eq_right h]
      have hy := hs y
      cases he : y.sort <;> rw [he] at hy <;> first | exact hy | exact built_envelope hy
  · intro y
    unfold ρ
    split <;> exact ⟨_,rfl⟩
  · intro t
    rw [widenTerm,Term.inst_comp]
    exact Term.inst_congr_vars _ fun x _ => by simp [Term.inst_var,atVar]


private theorem envelopeAlg (roots : RewriteRoots sig) : SigAlg (numericalEnvelope sig) := by
  refine ⟨⟨fun r hr => ?_⟩, rfl⟩
  rw [numericalEnvelope_rewriteRules] at hr
  obtain ⟨f,ts,hf,hr,h1,h2⟩ := roots.roots r hr
  refine ⟨f,ts,hf,?_,h1,h2⟩
  simpa [isReducible,numericalEnvelope] using hr

private theorem envelope_eq (hn : sig.nat) :
    (numericalEnvelope sig).equations = sig.equations := by
  simp [numericalEnvelope,Signature.equations,Signature.stated,hn,natEqs,acSymRewriteRules,BuiltinConstant.natPlus]
  rfl

variable [DecidableEq FN] [DecidableEq PN]

private theorem normal_built (hn : sig.nat)
    (src : EqFacts FN PN sig) (ext : EqFacts FN PN (numericalEnvelope sig))
    {x y : Msg FN PN} (hx : x.Built sig) (hy : y.Built (numericalEnvelope sig))
    (irr : IrreducibleMod sig.acEquations sig.rewriteRules y)
    (eq : Semantics.EqE sig.equations x y) : y.Built sig := by
  have norm := NormalForm.nfc_nfm_built src hx
  have uniq := ext.uniqueNF _ _ (built_envelope norm.1) hy
  rw [numericalEnvelope_ac hn,numericalEnvelope_rewriteRules] at uniq
  exact (built_of_eqE (sig := sig) (sigAxioms sig)
    (uniq norm.2.1 irr (Signature.eqE_iff_completed.mp
      ((NormalForm.nfc_eqE src x).symm.trans eq)))).mp norm.1

private theorem restrictValuation {σ θ : GSubst FN PN} (hs : σ.RespectsSorts (numericalEnvelope sig))
    (ht : θ.RespectsSorts sig) :
    ∃ τ : GSubst FN PN, τ.RespectsSorts sig ∧
      ∀ t : TheoryTerm, (t.inst σ).Built sig → t.inst τ = t.inst σ := by
  classical
  let τ : GSubst FN PN := fun x => if InDomain sig x.sort (σ x) then σ x else θ x
  refine ⟨τ, fun x => ?_, fun t hb => Term.inst_congr_vars _ ?_⟩
  · unfold τ
    split
    · assumption
    · exact ht x
  · intro v hv
    apply ite_eq_left
    have hx := hs v
    cases he : v.sort <;> rw [he] at hx
    all_goals first | exact hx | exact Msg.Built.sub (NormalForm.sub_inst_var σ t v hv) hb

private theorem restrictRows (hn : sig.nat)
    (src : EqFacts FN PN sig) (ext : EqFacts FN PN (numericalEnvelope sig))
    {θ ρ σ τ : GSubst FN PN} (hθ : θ.RespectsSorts sig)
    (hρ : ∀ t, (widenTerm t).inst ρ = t.inst θ)
    (hτ : ∀ t : TheoryTerm, (t.inst σ).Built sig → t.inst τ = t.inst σ) :
    ∀ (vals ts : List TheoryTerm), (∀ t ∈ ts, Term.declared sig t = true) →
      Aligned (fun tv tr => (tv.inst σ).Built (numericalEnvelope sig) ∧
        IrreducibleMod (numericalEnvelope sig).acEquations (numericalEnvelope sig).rewriteRules (tv.inst σ) ∧
        Semantics.EqE (numericalEnvelope sig).equations (tr.inst ρ) (tv.inst σ)) vals (ts.map widenTerm) →
      Aligned (fun tv tr => (tv.inst τ).Built sig ∧
        IrreducibleMod sig.acEquations sig.rewriteRules (tv.inst τ) ∧
        Semantics.EqE sig.equations (tr.inst θ) (tv.inst τ)) vals ts
  | [], [], _, _ => trivial
  | [], _ :: _, _, h => h.elim
  | _ :: _, [], _, h => h.elim
  | v :: vs, t :: ts, hd, h => by
    refine ⟨?_, restrictRows hn src ext hθ hρ hτ vs ts
      (fun x hx => hd x (List.mem_cons_of_mem _ hx)) h.2⟩
    obtain ⟨hb,hi,he⟩ := h.1
    rw [numericalEnvelope_ac hn,numericalEnvelope_rewriteRules] at hi
    rw [hρ,envelope_eq hn] at he
    have built := normal_built hn src ext (src.declaredBuilt _ hθ _ (hd t (by simp))) hb hi he
    rw [hτ v built]
    exact ⟨built,hi,he⟩

private theorem restoreVar_inj {xs : Std.HashSet Var} {x y : Var}
    (h : restoreVar xs x = restoreVar xs y) : x = y := by
  obtain ⟨a,k⟩ := x
  obtain ⟨b,l⟩ := y
  cases k <;> cases l <;> simp [restoreVar] at h ⊢
  all_goals try split at h
  all_goals try split at h
  all_goals simp_all
  all_goals have := congrArg String.toList h; simp at this

omit [DecidableEq FN] [DecidableEq PN] in
private theorem restoreValuation {σ : GSubst FN PN} (hs : σ.RespectsSorts sig)
    (xs : Std.HashSet Var) (hx : ∀ x ∈ xs, (σ x).IsNat) :
    ∃ τ : GSubst FN PN, τ.RespectsSorts sig ∧
      ∀ t : TheoryTerm, (restoreTerm xs t).inst τ = t.inst σ := by
  classical
  let τ : GSubst FN PN := fun y => if h : ∃ x, restoreVar xs x = y then σ h.choose else σ y
  have atVar (x : Var) : τ (restoreVar xs x) = σ x := by
    have h : ∃ z, restoreVar xs z = restoreVar xs x := ⟨x,rfl⟩
    exact (dite_eq_left h).trans (congrArg σ (restoreVar_inj h.choose_spec))
  refine ⟨τ, ?_, fun t => ?_⟩
  · intro y
    by_cases h : ∃ x, restoreVar xs x = y
    · obtain ⟨x,rfl⟩ := h
      rw [atVar]
      have hx' := hs x
      obtain ⟨a,k⟩ := x
      cases k <;> simp only [restoreVar] <;> try exact hx'
      split
      · exact hx _ ‹_›
      · exact hx'
    · simp only [τ,dite_eq_right h]; exact hs y
  · rw [restoreTerm,Term.inst_comp]
    exact Term.inst_congr_vars _ fun x _ => by simp [Term.inst_var,atVar]

omit [PubConst PN] [DecidableEq FN] [DecidableEq PN] in
private theorem numericSub {m n : Msg FN PN} (hm : m.IsNat) (hs : Tamarin.Sub n m) : n.IsNat := by
  induction hm with
  | one =>
    rcases sub_app_iff.mp hs with rfl | ⟨a,h,_⟩
    · exact .one
    · cases h
  | plus h k ih jh =>
    rcases sub_app_iff.mp hs with rfl | ⟨a,h',ha⟩
    · exact .plus h k
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at h'
      rcases h' with rfl | rfl
      · exact ih ha
      · exact jh ha

private theorem counter_mem {ru : Semantics.Rule} {t : TheoryTerm} (h : t ∈ countersOf ru) :
    ∃ x : Var, t = .var x ∧ x.sort = .nat := by
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp h
  exact ⟨x,rfl,beq_iff_eq.mp (List.mem_filter.mp (List.mem_eraseDups.mp hx)).2⟩

omit [DecidableEq FN] [DecidableEq PN] in
private theorem restoreAligned {xs : Std.HashSet Var} {σ τ θ : GSubst FN PN}
    (h : ∀ t, (restoreTerm xs t).inst τ = t.inst σ) :
    ∀ vs ts : List TheoryTerm,
      Aligned (fun tv tr => (tv.inst σ).Built sig ∧
        IrreducibleMod sig.acEquations sig.rewriteRules (tv.inst σ) ∧
        Semantics.EqE sig.equations (tr.inst θ) (tv.inst σ)) vs ts →
      Aligned (fun tv tr => (tv.inst τ).Built sig ∧
        IrreducibleMod sig.acEquations sig.rewriteRules (tv.inst τ) ∧
        Semantics.EqE sig.equations (tr.inst θ) (tv.inst τ)) (vs.map (restoreTerm xs)) ts
  | [], [], _ => trivial
  | [], _ :: _, ha => ha.elim
  | _ :: _, [], ha => ha.elim
  | v :: vs, _ :: ts, ha => by
    refine ⟨?_, restoreAligned h vs ts ha.2⟩
    simp only [h v]
    exact ha.1

/-- Each normalized source instance has a representative under a source-sorted valuation. -/
theorem variantsComplete_of_numericVariants [Nonempty FN]
    {T : Theory} {budget fuel : Nat} {V : List Semantics.Rule}
    (hn : T.sig.nat) (roots : RewriteRoots T.sig) (src : EqFacts FN PN T.sig)
    (hc : sigChecks (numericalEnvelope T.sig) budget) (ci : ConstInj PN)
    (frag : T.rules.all (Semantics.Rule.inFragment T.sig))
    (h : numericVariants T fuel = some V) : VariantsComplete FN PN T V := by
  intro ru hru θ hθ hirr
  obtain ⟨ρ,hs,range,he⟩ := widenValuation hn hθ
  have hi : ∀ y, IrreducibleMod (numericalEnvelope T.sig).acEquations
      (numericalEnvelope T.sig).rewriteRules (ρ y) := by
    intro y
    obtain ⟨x,hx⟩ := range y
    rw [numericalEnvelope_ac hn,numericalEnvelope_rewriteRules,hx]
    exact hirr x
  have decl : ∀ t ∈ ruleTerms ru, Term.declared T.sig t = true := by
    rw [show ruleTerms ru = factTerms (ru.premises ++ ru.actions ++ ru.conclusions) by
      simp [ruleTerms,factTerms]]
    intro t ht
    obtain ⟨f,hf,ht⟩ := List.mem_flatMap.mp ht
    exact (NormalForm.frag_rule (List.all_eq_true.mp frag ru hru)).1 f hf t ht
  cases hm : T.rules.mapM (numericRuleVariants T.sig fuel) with
  | none => simp [numericVariants,collectVariants,hm] at h
  | some Vs =>
    have hV : V = Vs.flatten := by simpa [numericVariants,collectVariants,hm] using h.symm
    obtain ⟨Vr,hVr,hrv⟩ := (Aligned.of_mapM hm).mem_right ru hru
    cases ht : termVariants (numericalEnvelope T.sig) fuel ((variantQuery ru).map widenTerm) with
    | none => simp [numericRuleVariants,ht] at hrv
    | some rows =>
      have hVr' : Vr = rows.map (restoreRule ru) := by simpa [numericRuleVariants,ht] using hrv.symm
      obtain ⟨vals,hvals,σ,hσ,hal⟩ := termVariants_complete hc rfl ci ht ρ hs hi
      obtain ⟨τ,hτ,hval⟩ := restrictValuation hσ hθ
      have hd : ∀ t ∈ variantQuery ru, Term.declared T.sig t = true := by
        intro t ht
        rcases List.mem_append.mp ht with h | h
        · obtain ⟨x,rfl,hx⟩ := counter_mem h
          simp [Term.declared,hx,hn]
        · exact decl t h
      have norm := restrictRows hn src (EqFacts.of_sigAlg (envelopeAlg roots) hc)
        hθ he hval vals _ hd hal
      unfold variantQuery at norm
      obtain ⟨tags,terms⟩ := Aligned.split _ norm
      let xs := Std.HashSet.ofList ((vals.take (countersOf ru).length).flatMap Term.vars)
      have hx : ∀ x ∈ xs, (τ x).IsNat := by
        intro x hm
        obtain ⟨v,hv,hm⟩ := List.mem_flatMap.mp (List.contains_iff_mem.mp (Std.HashSet.mem_ofList.mp hm))
        obtain ⟨t,ht,hb,hi,he⟩ := tags.mem_right v hv
        obtain ⟨y,rfl,hy⟩ := counter_mem ht
        rw [Term.inst_var] at he
        have eq := src.uniqueNF _ _ ((hθ y).built (fun _ => hn)) hb (hirr y) hi
          (Signature.eqE_iff_completed.mp he)
        have num := hθ y
        rw [hy] at num
        exact numericSub ((isNat_of_eqE (sigAxioms T.sig) eq).mp num) (NormalForm.sub_inst_var τ v x hm)
      obtain ⟨ν,hν,restore⟩ := restoreValuation hτ xs hx
      refine ⟨restoreRule ru vals, ?_, ν,hν, ?_⟩
      · rw [hV]
        exact List.mem_flatten.mpr ⟨Vr,hVr,by rw [hVr']; exact List.mem_map_of_mem hvals⟩
      · apply variantRule_nf
        exact restoreAligned restore _ _ terms

end Variants


section Unification

/-- Collect first occurrences in order. The domain can contain every
variable occurrence in the whole proof state. -/
private def uniqueVars (xs : List Var) : List Var :=
  go {} [] xs
where
  go (seen : Std.HashSet Var) (acc : List Var) : List Var → List Var
    | [] => acc.reverse
    | x :: xs =>
      if seen.contains x then go seen acc xs else go (seen.insert x) (x :: acc) xs

private theorem uniqueVars_eq (xs : List Var) : uniqueVars xs = xs.eraseDups := by
  have go (s : Std.HashSet Var) (acc : List Var) :
      uniqueVars.go s acc xs = acc.reverse ++ (xs.filter fun x => !s.contains x).eraseDups := by
    induction xs generalizing s acc with
    | nil => simp [uniqueVars.go]
    | cons x xs ih =>
      by_cases h : s.contains x
      · simp [uniqueVars.go, h, ih]
      simp only [uniqueVars.go, h, Bool.false_eq_true, ↓reduceIte, List.filter_cons,
        Bool.not_false, List.eraseDups_cons, ih, List.filter_filter]
      have comm (a b : Var) : (a == b) = (b == a) := by rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq, eq_comm]
      simp [Std.HashSet.contains_insert, comm x]
  unfold uniqueVars
  rw [go, List.filter_eq_self.mpr (by simp)]
  rfl

private def counterImages (keep : List Var) (σ : Subst) : Std.HashSet Var :=
  Std.HashSet.ofList ((keep.filter (·.sort == .nat)).flatMap fun x => (σ.app (widenedVar x)).vars)

/-- A substitution on a finite domain, presented as a list of bindings. -/
private theorem app_map (keep : List Var) (f : Var → TheoryTerm) (x : Var) (hx : x ∈ keep) :
    Subst.app (keep.map fun y => (y,f y)) x = f x := by
  induction keep with
  | nil => cases hx
  | cons y ys ih =>
    by_cases he : y = x
    · subst y; simp [Subst.app]
    · have hmem := (List.mem_cons.mp hx).resolve_left (Ne.symm he)
      simpa [Subst.app,he] using ih hmem

/-- Restore the sorts of the answer before applying it to other constraints.
    Every variable occurring in the image of a counter is itself numeric. -/
private def projectAnswer (keep : List Var) (σ : Subst) : Subst :=
  let xs := counterImages keep σ
  keep.map fun x => (x, restoreTerm xs (σ.app (widenedVar x)))

private def widenEqs (E : Eqs) : Eqs :=
  E.map fun p => (widenTerm p.1, widenTerm p.2)

/-- An equation may be erased before unification. Its variables still
identify the proof branches, even if absent from the remaining system. -/
private def queryVars (keep : List Var) (E : Eqs) :=
  uniqueVars (keep ++ E.flatMap fun p => p.1.vars ++ p.2.vars)

private def numericLib (sig : Signature) : Unifier :=
  let lib := libUnifier (numericalEnvelope sig)
  ⟨fun keep E =>
    let domain := Thunk.mk fun _ => queryVars keep.get E
    (lib.run (domain.get.map widenedVar) (widenEqs E)).map (List.map fun σ => projectAnswer domain.get σ)⟩

/-- Use the numeric presentation only for residual AC queries. -/
def numericUnifier (sig : Signature) : Unifier :=
  ⟨hybridRun ((sigSyms sig).ac ++ (sigSyms sig).c) (numericLib sig)⟩

variable {FN PN : Type} [PubConst PN] [DecidableEq FN] [DecidableEq PN]

/-- Every sorted solution factors through a projected answer. Variables in
    that answer are subterms of a built message modulo the source axioms,
    so a single sorted valuation suffices for all retained variables. -/
theorem numericUnifier_sound {sig : Signature} (hn : sig.nat) (ci : ConstInj PN) :
    (numericUnifier sig).Sound FN PN sig := by
  apply hybridRun_sound sig ci
  intro keep E answers h θ hs sat
  simp only [numericLib, Option.map_eq_some_iff] at h
  obtain ⟨rows,hr,rfl⟩ := h
  obtain ⟨ρ,hρ,_,he⟩ := widenValuation hn hs
  have sat' : SatEqsMod (numericalEnvelope sig).acEquations ρ (widenEqs E) := by
    intro e hm
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hm
    simpa only [numericalEnvelope_ac hn, he] using sat p hp
  let domain := queryVars keep E
  obtain ⟨σ,hσ,ν,hν,agrees⟩ := libUnifier_sound (numericalEnvelope sig) ci
    (domain.map widenedVar) (widenEqs E) rows hr ρ hρ sat'
  obtain ⟨τ,hτ,hval⟩ := restrictValuation hν hs
  have images : ∀ x ∈ domain, Semantics.EqE sig.acEquations ((σ.app (widenedVar x)).inst τ) (θ x) := by
    intro x hx
    have ha := agrees (widenedVar x) (List.mem_map_of_mem hx)
    have atVar : ρ (widenedVar x) = θ x := by
      simpa [widenTerm,Term.substF,Term.inst_var] using he (.var x)
    rw [numericalEnvelope_ac hn,atVar] at ha
    have hb := (built_of_eqE (sig := sig) (sigAxioms sig) ha).mpr ((hs x).built (fun _ => hn))
    rw [hval _ hb]
    exact ha
  have numeric : ∀ y ∈ counterImages domain σ, (τ y).IsNat := by
    intro y hy
    obtain ⟨x,hx,hv⟩ := List.mem_flatMap.mp (List.contains_iff_mem.mp (Std.HashSet.mem_ofList.mp hy))
    obtain ⟨hx,hnat⟩ := List.mem_filter.mp hx
    have num := hs x
    rw [beq_iff_eq.mp hnat] at num
    exact numericSub ((isNat_of_eqE (sigAxioms sig) (images x hx)).mpr num)
      (NormalForm.sub_inst_var τ _ _ hv)
  obtain ⟨υ,hυ,restore⟩ := restoreValuation hτ _ numeric
  refine ⟨projectAnswer domain σ, List.mem_map_of_mem hσ, υ,hυ, ?_⟩
  intro x hx
  have hdom : x ∈ domain := by
    simp only [domain, queryVars, uniqueVars_eq]
    exact List.mem_eraseDups.mpr (List.mem_append_left _ hx)
  simp only [projectAnswer,app_map domain (fun y => restoreTerm (counterImages domain σ)
    (σ.app (widenedVar y))) x hdom, restore]
  exact images x hdom

end Unification

section Evidence

open NormalForm

variable {T : Theory} {budget fuel : Nat}
variable {FN PN : Type} [PubConst PN] [DecidableEq FN] [DecidableEq PN] [Nonempty FN]

/-- Check generation and the factor condition together, so a graph proof
    computes the variants only once. A failed query cannot pass this check. -/
def numericDHCheck (T : Theory) (fuel : Nat) : Bool :=
  (numericVariants T fuel).any fun rows => DH.factorRestricted rows T.sig.bp

/-- The typed graph interface for protocols using counters with DH. -/
theorem Evidence.of_numericDH
    (graph : DH.GraphDH T.sig) (hn : T.sig.nat) (rules : sortedRules T.sig)
    (safe : TamarinDyLean.NatSyms T.sig) (hc : sigChecks (numericalEnvelope T.sig) budget)
    (frag : T.rules.all (Rule.inFragment T.sig)) (res : T.restrictions.all noKU)
    (pair : pairingOk T.sig) (gr : groundRhsOk T.sig)
    (elem : ∀ f ∈ elemSyms T.sig, T.sig.hasSym f 2 = true)
    (h : numericDHCheck T fuel) (ci : ConstInj PN) :
    Evidence FN PN T ((numericVariants T fuel).getD []) (numericUnifier T.sig) NDSpec.dh := by
  have eq : EqFacts FN PN T.sig := numericFacts hn graph.rewriteRoots rules safe hc
  unfold numericDHCheck at h
  cases hv : numericVariants T fuel with
  | none => simp [hv] at h
  | some rows =>
    have fac : DH.factorRestricted rows T.sig.bp := by simpa [hv] using h
    have vc := variantsComplete_of_numericVariants hn graph.rewriteRoots eq hc ci frag hv
    exact ⟨eq, numericUnifier_sound hn ci,
      traceCoverage_of_realisation graph.rewriteRoots eq
        (DH.GraphDH.realisation (T := T) graph eq fac pair gr elem)
        frag vc (List.all_eq_true.mp res), NDSpec.dh_dropLastClosed _⟩

/-- The typed graph interface for protocols using counters with ordinary deduction. -/
theorem Evidence.of_numeric
    (graph : GraphSig T.sig) (hn : T.sig.nat) (rules : sortedRules T.sig)
    (safe : TamarinDyLean.NatSyms T.sig) (hc : sigChecks (numericalEnvelope T.sig) budget)
    (frag : T.rules.all (Rule.inFragment T.sig)) (res : T.restrictions.all noKU)
    (pair : pairingOk T.sig) (gr : groundRhsOk T.sig)
    (elem : ∀ f ∈ elemSyms T.sig, T.sig.hasSym f 2 = true)
    (h : (numericVariants T fuel).isSome) (ci : ConstInj PN) :
    Evidence FN PN T ((numericVariants T fuel).getD []) (numericUnifier T.sig) := by
  have eq : EqFacts FN PN T.sig := numericFacts hn graph.rewriteRoots rules safe hc
  cases hv : numericVariants T fuel with
  | none => simp [hv] at h
  | some rows =>
    have vc := variantsComplete_of_numericVariants hn graph.rewriteRoots eq hc ci frag hv
    exact ⟨eq, numericUnifier_sound hn ci,
      traceCoverage_of_realisation graph.rewriteRoots eq
        (GraphSig.realisation (T := T.withRules rows) graph eq pair gr elem)
        frag vc (List.all_eq_true.mp res), NDSpec.std_dropLastClosed _⟩

end Evidence

end Tamarin.Cert.Algebra
