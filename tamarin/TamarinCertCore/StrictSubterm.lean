import TamarinCertCore.MoreSteps
import TamarinCertCore.AC.Facts

/-! # Strict subterms of normal messages

A syntactic occurrence witnesses the semantic relation only when both
operands are normal. The occurrence may be equal modulo the signature's
axioms, even when canonicalization has regrouped the enclosing term. -/

namespace Tamarin.Cert
open Tamarin.Semantics
variable {FN PN : Type} [PubConst PN] {ND : NDSpec}

/-- Charge each operand for one binary application. A nonempty tree has
    one fewer binary application than operands. Each binary node adds four
    constructors to `sizeOf` (the application and its three list constructors). -/
private noncomputable def cost (x : Msg FN PN) := sizeOf x + 4

omit [PubConst PN] in
private theorem cost_fold (f : FunctionSymbolName) :
    ∀ l : List (Msg FN PN), l ≠ [] → cost (foldAC f l) = (l.map cost).sum
  | [], h => absurd rfl h
  | [_], _ => by simp [foldAC]
  | x :: y :: r, _ => by
    rw [foldAC_two, List.map_cons, List.sum_cons, ← cost_fold f (y :: r) (by simp)]
    simp [cost]
    <;> omega

omit [PubConst PN] in
private theorem cost_unfold (f : FunctionSymbolName) (x : Msg FN PN) :
    ((unfoldAC f x).map cost).sum = cost x := by
  induction x using msg_ind with
  | hpub _ | hfresh _ => simp [unfoldAC]
  | happ g args ih =>
    by_cases h : g = f ∧ args.length = 2
    · obtain ⟨rfl, hl⟩ := h
      match args, hl, ih with
      | [a,b], _, ih =>
        rw [unfoldAC_bin, List.map_append, List.sum_append, ih a (by simp), ih b (by simp)]
        simp [cost]
        <;> omega
    · simp [unfoldAC, h]

omit [PubConst PN] in
private theorem size_cnApp (S : ACSyms) (f : FunctionSymbolName) (xs : List (Msg FN PN)) :
    sizeOf (cnApp S f xs) = sizeOf (Term.app f xs : Msg FN PN) := by
  unfold cnApp
  split
  · rename_i a b
    split
    · have hp := pickPerm_perm (unfoldAC f a ++ unfoldAC f b)
      have hn : pickPerm (unfoldAC f a ++ unfoldAC f b) ≠ [] := by
        intro he
        rw [he] at hp
        exact unfoldAC_ne_nil f a (List.append_eq_nil_iff.mp (List.nil_perm.mp hp)).1
      have h := cost_fold f _ hn
      rw [(hp.map cost).sum_nat, List.map_append, List.sum_append, cost_unfold, cost_unfold] at h
      simp [cost] at h ⊢
      omega
    · split
      · rcases perm_pair (pickPerm_perm [a,b]) a b rfl with h|h <;> rw [h] <;> simp <;> omega
      · rfl
  · rfl

omit [PubConst PN] in
/-- A strict occurrence still decreases size when the two terms are
    canonicalized separately, even if AC regrouping hides the occurrence. -/
theorem subSynt_size_cn (S : ACSyms) {x y : Msg FN PN} (h : SubSynt x y) :
    sizeOf (cn S x) < sizeOf (cn S y) := by
  induction h with
  | arg ha =>
    have lt := List.sizeOf_lt_of_mem (List.mem_map_of_mem (f := cn S) ha)
    rw [cn_app, size_cnApp, Term.app.sizeOf_spec]
    omega
  | trans _ _ ih₁ ih₂ => exact Nat.lt_trans ih₁ ih₂


/-- Strict occurrence up to the signature's AC equations, before choosing normal forms. -/
def Smaller (sig : Signature) (a b : Msg FN PN) : Prop :=
  ∃ x y, Semantics.EqE sig.acEquations x a ∧ Semantics.EqE sig.acEquations y b ∧ SubSynt x y

omit [PubConst PN] in
theorem Smaller.irrefl {sig : Signature} {a : Msg FN PN} (h : Smaller sig a a) : False := by
  obtain ⟨x,y,hx,hy,xy⟩ := h
  have eq := cn_eq_of_eqE (sigAxioms sig) (hx.trans hy.symm)
  exact (Nat.ne_of_lt (subSynt_size_cn (sigSyms sig) xy)) (congrArg sizeOf eq)

omit [PubConst PN] in
theorem Smaller.trans {sig : Signature} {a b c : Msg FN PN}
    (h : Smaller sig a b) (k : Smaller sig b c) : Smaller sig a c := by
  obtain ⟨x,y,hx,hy,hxy⟩ := h
  obtain ⟨u,v,hu,hv,huv⟩ := k
  obtain ⟨w,hw,hs⟩ := sub_congr (sub_of_subSynt huv) (hu.trans hy.symm)
  refine ⟨x,w,hx,hw.symm.trans hv,?_⟩
  clear hw
  induction hs with
  | refl => exact hxy
  | arg ha _ ih => exact .trans ih (.arg ha)

omit [PubConst PN] in
theorem IrreducibleMod.normal {sig : Signature} {m : Msg FN PN}
    (h : IrreducibleMod sig.acEquations sig.rewriteRules m) :
    Semantics.NormalForm sig m := by
  classical
  intro m' he u hu p hp δ heq
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hp
  have hs : Tamarin.Sub u m' := hu.elim (fun h => h ▸ .refl _) sub_of_subSynt
  subst u
  exact (h m' he).sub hs _ (.root hr δ)

private theorem Term.subEqv_inst {sig : Signature} (ρ : Semantics.GSubst FN PN) {s t : TheoryTerm}
    (h : Term.subEqv (sigSyms sig) s t = true) :
    ∃ u, Semantics.EqE sig.acEquations u (s.inst ρ) ∧ (u = t.inst ρ ∨ SubSynt u (t.inst ρ)) := by
  induction t using Term.ind' with
  | hvar x =>
    simp only [Term.subEqv] at h
    exact ⟨_, Term.eqv_sound (sigAxioms sig) ρ h, .inl rfl⟩
  | hconst c =>
    simp only [Term.subEqv] at h
    exact ⟨_, Term.eqv_sound (sigAxioms sig) ρ h, .inl rfl⟩
  | happ f args ih =>
    simp only [Term.subEqv, Bool.or_eq_true, List.any_eq_true] at h
    rcases h with h | ⟨⟨a, ha⟩, _, hs⟩
    · exact ⟨_, Term.eqv_sound (sigAxioms sig) ρ h, .inl rfl⟩
    obtain ⟨u, hu, hsub⟩ := ih a ha hs
    have harg : SubSynt (a.inst ρ) ((Term.app f args).inst ρ) := by
      rw [Term.inst_app]
      exact .arg (List.mem_map_of_mem ha)
    exact ⟨u, hu, .inr (hsub.elim (fun he => he ▸ harg) (fun h => .trans h harg))⟩

/-- Remove an occurrence of each term of the first list from the second. -/
def removeAllBy (eq : TheoryTerm → TheoryTerm → Bool) : List TheoryTerm → List TheoryTerm → Option (List TheoryTerm)
  | [], l => some l
  | x :: xs, l => match removeBy eq x l with
    | some r => removeAllBy eq xs r
    | none => none

/-- The nested application of `f` to the terms of a non-empty list. -/
def foldT (f : FunctionSymbolName) : List TheoryTerm → Option TheoryTerm
  | [] => none
  | [x] => some x
  | x :: y :: r => (foldT f (y :: r)).map fun u => .app f [x, u]

/-- Propose a nonempty remainder after removing the factors of a part.
The caller checks the regrouped term modulo the signature axioms. -/
def acComplement (S : ACSyms) (f : FunctionSymbolName) (s t : TheoryTerm) :=
  (removeAllBy (Term.eqv S) (Term.flatN f eqvDepth s) (Term.flatN f eqvDepth t)).bind (foldT f)

def strictSubterm (T : Theory) (Γ : System) (s t : TheoryTerm) : Bool :=
  match t with
  | .app f args =>
    let S := sigSyms T.sig
    (args.any (Term.subEqv S s) ||
      (S.ac.contains f && (acComplement S f s t).any fun u => Term.eqv S (.app f [s,u]) t)) &&
      normalTerm T Γ s && normalTerm T Γ t
  | _ => false

theorem strictSubterm_sound {T : Theory} {Γ : System} {dg : DGraph FN PN} {θ : Valuation FN PN}
    (hM : Model ND T Γ dg θ) (hfr : EqFacts FN PN T.sig) {s t : TheoryTerm}
    (h : strictSubterm T Γ s t = true) :
    Subterm T.sig (s.inst θ.msg) (t.inst θ.msg) := by
  cases t with
  | var | pub | fresh => cases h
  | app f args =>
    simp only [strictSubterm, Bool.and_eq_true, Bool.or_eq_true, List.any_eq_true,
      Option.any_eq_true] at h
    obtain ⟨⟨occurs, h₁⟩, h₂⟩ := h
    obtain ⟨bs, is'⟩ := normalTerm_sound hM hfr h₁
    obtain ⟨bt, it⟩ := normalTerm_sound hM hfr h₂
    refine ⟨_, _, ⟨bs, eqE_cn_sig T.sig _, is'.normal⟩, ⟨bt, eqE_cn_sig T.sig _, it.normal⟩, ?_⟩
    rcases occurs with ⟨a, ha, hs⟩ | ⟨_, u, _, he⟩
    · obtain ⟨v, hv, hsub⟩ := Term.subEqv_inst θ.msg hs
      have harg : SubSynt (a.inst θ.msg) ((Term.app f args).inst θ.msg) := by
        rw [Term.inst_app]
        exact .arg (List.mem_map_of_mem ha)
      exact ⟨v, _, hv.trans (eqE_cn (sigAxioms T.sig) _), eqE_cn (sigAxioms T.sig) _,
        hsub.elim (fun h => h ▸ harg) (fun h => .trans h harg)⟩
    · refine ⟨_, _, eqE_cn (sigAxioms T.sig) _,
        (Term.eqv_sound (sigAxioms T.sig) θ.msg he).trans (eqE_cn (sigAxioms T.sig) _), ?_⟩
      rw [Term.inst_app]
      exact .arg (by simp)

omit [PubConst PN] in
theorem irr_of_normal {sig : Signature} {m : Msg FN PN} (h : Semantics.NormalForm sig m) :
    IrreducibleMod sig.acEquations sig.rewriteRules m := by
  intro m' he u step
  obtain ⟨v, hv, e, her, σ, hve⟩ := redex_of_step step
  exact h m' he v hv _ (List.mem_map_of_mem her) σ hve

/-- Reconcile the middle normal forms modulo AC, then replace the occurrence
    in the larger message by the representative used in the first witness. -/
theorem subterm_trans {sig : Signature} (e : EqFacts FN PN sig) {a b c : Msg FN PN}
    (h₁ : Subterm sig a b) (h₂ : Subterm sig b c) : Subterm sig a c := by
  classical
  obtain ⟨x,y,hx,⟨by₁, ey, ny⟩, u,v,hu,hv,uv⟩ := h₁
  obtain ⟨y',z,⟨by₂, ey', ny'⟩,hz, v',w,hv',hw,vw⟩ := h₂
  have he := e.uniqueNF_eqs _ _ by₁ by₂ (irr_of_normal ny) (irr_of_normal ny') (ey.symm.trans ey')
  exact ⟨x,z,hx,hz,Smaller.trans (sig := sig) (b := y) ⟨u,v,hu,hv,uv⟩ ⟨v',w,hv'.trans he.symm,hw,vw⟩⟩

/-- The store can use a positive subterm assumption even when its
    arguments are still variables. Its upper bound may itself be a strict
    part of the requested term. -/
def knownSubterm (T : Theory) (Γ : System) (s t : TheoryTerm) : Bool :=
  entails (sigSyms T.sig) Γ (.subterm s t) || strictSubterm T Γ s t ||
    Γ.formulas.any fun
      | .ato (.subterm x u) => x == s && strictSubterm T Γ u t
      | _ => false

theorem knownSubterm_sound {T : Theory} {Γ : System} {dg : DGraph FN PN} {θ : Valuation FN PN}
    (hM : Model ND T Γ dg θ) (hfr : EqFacts FN PN T.sig) {s t : TheoryTerm}
    (h : knownSubterm T Γ s t = true) :
    Subterm T.sig (s.inst θ.msg) (t.inst θ.msg) := by
  simp only [knownSubterm, Bool.or_eq_true, List.any_eq_true] at h
  rcases h with (ha | hs) | ⟨g,hg,he⟩
  · exact entails_sound hM ha
  · exact strictSubterm_sound hM hfr hs
  split at he
  · simp only [Bool.and_eq_true, beq_iff_eq] at he
    obtain ⟨rfl, ht⟩ := he
    have hs := hM.holds.formulas _ hg
    simp only [GF.toFormula, GAtom.toFormula, Sat] at hs
    exact subterm_trans hfr hs (strictSubterm_sound hM hfr ht)
  · cases he

/-- If s does not occur strictly below t, it differs from any proper part u of t.
    The case u = s closes the branch. -/
def excludeSubtermStep (T : Theory) (s t u : TheoryTerm) (Γ : System) : Option (List System) :=
  if gnotAtom (.subterm s t) ∈ Γ.formulas ∧ knownSubterm T Γ u t = true then
    if s = u then some [] else some [Γ.addFormulas [gnotAtom (.eq s u)]]
  else none

theorem excludeSubtermStep_complete {T : Theory} {s t u : TheoryTerm} {Γ : System} {Γs : List System}
    (hfr : EqFacts FN PN T.sig)
    (h : excludeSubtermStep T s t u Γ = some Γs) : Complete FN PN ND T Γ Γs := by
  intro dg θ hM
  unfold excludeSubtermStep at h
  split at h
  · rename_i hm
    have hs := (sat_gnotAtom _ θ _).1 (hM.holds.formulas _ hm.1)
    have hu := knownSubterm_sound hM hfr hm.2
    split at h
    · subst u
      exact False.elim (hs hu)
    cases h
    refine ⟨_, List.mem_singleton_self _, θ,
      { hM with holds := System.holds_addFormulas hM.holds ?_ }, rfl⟩
    intro g hg
    obtain rfl := List.mem_singleton.mp hg
    apply (sat_gnotAtom _ θ _).2
    intro he
    exact hs ((subterm_congr (sig := T.sig) he (.refl _)).2 hu)
  · cases h

/-- Equivalent messages cannot stand in the strict subterm relation.
    Their normal representatives agree modulo the signature axioms. -/
theorem not_subterm_of_eq {sig : Signature} (e : EqFacts FN PN sig) {a b : Msg FN PN}
    (he : Semantics.EqE sig.equations a b) : ¬ Subterm sig a b := by
  classical
  rintro ⟨x,y,⟨bx,ex,nx⟩,⟨by',ey,ny⟩,u,v,hu,hv,h⟩
  have eq := e.uniqueNF_eqs _ _ bx by' (irr_of_normal nx) (irr_of_normal ny)
    (ex.symm.trans (he.trans ey))
  have same := (cn_eq_iff (sigAxioms sig)).mpr (hu.trans (eq.trans hv.symm))
  have lt := subSynt_size_cn (sigSyms sig) h
  rw [same] at lt
  exact Nat.lt_irrefl _ lt

def excludesPart (T : Theory) (Γ : System) (s u : TheoryTerm) : Bool :=
  entails (sigSyms T.sig) Γ (.eq s u) || strictSubterm T Γ u s || Γ.formulas.any fun
    | .guarded .all [] [.subterm x t] (.disj []) => x == s && (t == u || knownSubterm T Γ u t)
    | _ => false

theorem excludesPart_sound {T : Theory} {Γ : System} {dg : DGraph FN PN} {θ : Valuation FN PN}
    (hM : Model ND T Γ dg θ) (hfr : EqFacts FN PN T.sig) {s u : TheoryTerm}
    (h : excludesPart T Γ s u = true) :
    ¬ Subterm T.sig (s.inst θ.msg) (u.inst θ.msg) := by
  simp only [excludesPart, Bool.or_eq_true] at h
  rcases h with (he | hr) | h
  · exact not_subterm_of_eq hfr (entails_sound hM he)
  · exact fun hu => not_subterm_of_eq hfr (.refl _) (subterm_trans hfr hu (strictSubterm_sound hM hfr hr))
  obtain ⟨g,hg,he⟩ := List.any_eq_true.mp h
  split at he
  · rename_i x t
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at he
    obtain ⟨rfl, ht⟩ := he
    have hs := (sat_gnotAtom _ θ _).1 (hM.holds.formulas _ hg)
    rcases ht with rfl | ht
    · exact hs
    exact fun hu => hs (subterm_trans hfr hu (knownSubterm_sound hM hfr ht))
  · cases he

omit [PubConst PN] in
private theorem belowArg {x : Msg FN PN} {f args} (h : SubSynt x (.app f args)) :
    ∃ a ∈ args, x = a ∨ SubSynt x a := by
  generalize eq : (Term.app f args : Msg FN PN) = m at h
  induction h generalizing f args with
  | arg mem => cases eq; exact ⟨_, mem, .inl rfl⟩
  | trans low _ _ ih =>
    obtain ⟨a,ha,same | sub⟩ := ih eq
    · exact ⟨a,ha,.inr (same ▸ low)⟩
    · exact ⟨a,ha,.inr (.trans low sub)⟩

/-- The symbol has no root axioms, and all its arguments are normal.
    The strict subterm cannot be below any argument or equal to any
    argument other than u. -/
def onlyPart (T : Theory) (Γ : System) (s u : TheoryTerm) (f : String) (args : List TheoryTerm) : Bool :=
  let S := sigSyms T.sig
  decide (f ∉ S.ac ∧ f ∉ S.c) && normalTerm T Γ (.app f args) &&
    args.all (fun a => normalTerm T Γ a && excludesPart T Γ s a &&
      (a == u || Γ.formulas.contains (gnotAtom (.eq s a))))

/-- Under a free head, a strict occurrence either coincides with a
direct argument or occurs strictly inside one. -/
private theorem partCases {T : Theory} {Γ : System} {dg : DGraph FN PN} {θ : Valuation FN PN}
    (hM : Model ND T Γ dg θ) (hfr : EqFacts FN PN T.sig) {s : TheoryTerm} {f args}
    (hac : f ∉ (sigSyms T.sig).ac) (hc : f ∉ (sigSyms T.sig).c)
    (hn : normalTerm T Γ (.app f args)) (ha' : ∀ a ∈ args, normalTerm T Γ a = true)
    (hs : Subterm T.sig (s.inst θ.msg) ((Term.app f args).inst θ.msg)) :
    ∃ a ∈ args, Semantics.EqE T.sig.equations (s.inst θ.msg) (a.inst θ.msg) ∨
      Subterm T.sig (s.inst θ.msg) (a.inst θ.msg) := by
  classical
  obtain ⟨bt, it⟩ := normalTerm_sound hM hfr hn
  obtain ⟨x,y,hx,⟨by',ey,ny⟩,v,w,hv,hw,vw⟩ := hs
  have e := hfr.uniqueNF_eqs _ _ bt by' it (irr_of_normal ny)
    ((eqE_cn_sig T.sig _).symm.trans ey)
  have ew := (eqE_cn (sigAxioms T.sig) _).trans (e.trans hw.symm)
  rw [Term.inst_app] at ew
  obtain ⟨bs, rfl, hb⟩ := eqE_app_free (sigAxioms T.sig) hac hc ew
  obtain ⟨b,hm,hb'⟩ := belowArg vw
  have hm' : cn (sigSyms T.sig) b ∈ bs.map (cn (sigSyms T.sig)) := List.mem_map_of_mem hm
  rw [hb] at hm'
  obtain ⟨_,ha₀,heq⟩ := List.mem_map.mp hm'
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp ha₀
  refine ⟨a, ha, ?_⟩
  have eb := (cn_eq_iff (sigAxioms T.sig)).mp heq
  rcases hb' with rfl | hvb
  · exact .inl (hx.2.1.trans (eqE_mono (acEquations_sub T.sig) (eb.trans hv).symm))
  · obtain ⟨ba,ia⟩ := normalTerm_sound hM hfr (ha' a ha)
    exact .inr ⟨x,_,hx,⟨ba,eqE_cn_sig T.sig _,ia.normal⟩,v,b,hv,
        eb.symm.trans (eqE_cn (sigAxioms T.sig) _),hvb⟩

theorem onlyPart_sound {T : Theory} {Γ : System} {dg : DGraph FN PN} {θ : Valuation FN PN}
    (hM : Model ND T Γ dg θ) (hfr : EqFacts FN PN T.sig) {s u : TheoryTerm} {f args}
    (h : onlyPart T Γ s u f args = true)
    (hs : Subterm T.sig (s.inst θ.msg) ((Term.app f args).inst θ.msg)) :
    Semantics.EqE T.sig.equations (s.inst θ.msg) (u.inst θ.msg) := by
  classical
  simp only [onlyPart, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true] at h
  obtain ⟨⟨⟨hac,hc⟩, hn⟩, he⟩ := h
  obtain ⟨a,ha,equal | part⟩ := partCases hM hfr hac hc hn (fun a h => (he a h).1.1) hs
  · have last := (he a ha).2
    simp only [Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem] at last
    rcases last with rfl | hl
    · exact equal
    exact False.elim ((sat_gnotAtom _ θ _).1 (hM.holds.formulas _ hl) equal)
  · exact False.elim (excludesPart_sound hM hfr (he a ha).1.2 part)

/-- The log supplies the branch order. Each argument must occur in both
the strict and the equality branches, including after substitutions. -/
def partSplitStep (T : Theory) (s t : TheoryTerm) (xs : List TheoryTerm) (Γ : System) :
    Option (List System) :=
  match t with
  | .app f args =>
    if f ∉ (sigSyms T.sig).ac ∧ f ∉ (sigSyms T.sig).c ∧
       normalTerm T Γ t = true ∧ knownSubterm T Γ s t = true ∧
       args.all (fun a => xs.contains a && normalTerm T Γ a) = true then
      some (xs.map (fun a => Γ.addFormulas [.ato (.subterm s a)]) ++
            xs.map (fun a => Γ.addFormulas [.ato (.eq s a)]))
    else none
  | _ => none

theorem partSplitStep_complete {T : Theory} {Γ : System} {Γs : List System}
    {s t : TheoryTerm} {xs : List TheoryTerm}
    (hfr : EqFacts FN PN T.sig) (h : partSplitStep T s t xs Γ = some Γs) :
    Complete FN PN ND T Γ Γs := by
  intro dg θ hM
  cases t with
  | var | pub | fresh => cases h
  | app f args =>
    simp only [partSplitStep] at h
    split at h
    · rename_i hc
      simp only [List.all_eq_true, Bool.and_eq_true, List.contains_iff_mem] at hc
      obtain ⟨ha,hc,hn,hst,he⟩ := hc
      cases h
      obtain ⟨a,hm,eq | sub⟩ := partCases hM hfr ha hc hn
        (fun a hit => (he a hit).2) (knownSubterm_sound hM hfr hst)
      · refine ⟨_, List.mem_append_right _ (List.mem_map_of_mem (he a hm).1), θ,
          { hM with holds := System.holds_addFormulas hM.holds ?_ }, rfl⟩
        intro g hg
        cases List.mem_singleton.mp hg
        simpa only [GF.toFormula, GAtom.toFormula, Sat] using eq
      · refine ⟨_, List.mem_append_left _ (List.mem_map_of_mem (he a hm).1), θ,
          { hM with holds := System.holds_addFormulas hM.holds ?_ }, rfl⟩
        intro g hg
        cases List.mem_singleton.mp hg
        simpa only [GF.toFormula, GAtom.toFormula, Sat] using sub
    · cases h

/-- If only one argument can account for a strict occurrence, force
    equality with that argument. The argument is a hint from the prover. -/
def forcePartStep (T : Theory) (s u : TheoryTerm) (Γ : System) : Option (List System) :=
  if Γ.formulas.any (fun
    | .ato (.subterm x (.app f args)) => x == s && onlyPart T Γ s u f args
    | _ => false) then
    some [Γ.addFormulas [.ato (.eq s u)]]
  else none

theorem forcePartStep_complete {T : Theory} {s u : TheoryTerm} {Γ : System} {Γs : List System}
    (hfr : EqFacts FN PN T.sig) (h : forcePartStep T s u Γ = some Γs) :
    Complete FN PN ND T Γ Γs := by
  intro dg θ hM
  unfold forcePartStep at h
  split at h
  · rename_i hm
    obtain ⟨g,hg,he⟩ := List.any_eq_true.mp hm
    split at he
    · rename_i x f args
      simp only [Bool.and_eq_true, beq_iff_eq] at he
      obtain ⟨rfl, ht⟩ := he
      cases h
      refine ⟨_, List.mem_singleton_self _, θ,
        { hM with holds := System.holds_addFormulas hM.holds ?_ }, rfl⟩
      intro g hg'
      obtain rfl := List.mem_singleton.mp hg'
      have hs := hM.holds.formulas _ hg
      simp only [GF.toFormula, GAtom.toFormula, Sat] at hs ⊢
      exact onlyPart_sound hM hfr ht hs
    · cases he
  · cases h
end Tamarin.Cert
