import TamarinCertCore.DH.Spec
import TamarinCertCore.DisjFactor
import TamarinCertCore.NormalSteps

namespace Tamarin.Cert

open Tamarin.Semantics
namespace AutoSources

abbrev Action := Semantics.Fact TheoryTerm
abbrev Names := List String

def visible (T : Theory) (ψ : Formula) : Names :=
  (ψ.actions ++ T.restrictions.flatMap Formula.actions).map (·.name)

def augments (ns : Names) (r w : Semantics.Rule) : Bool :=
  decide (r.name = w.name ∧ r.premises = w.premises ∧ r.conclusions = w.conclusions) &&
  r.actions.all (w.actions.contains ·) &&
  w.actions.all fun a =>
    r.actions.contains a ||
      (!ns.contains a.name && a.args.all fun u =>
        (r.premises ++ r.actions ++ r.conclusions).any fun b => b.args.any (Term.isSub u))

def check (ns : Names) : List Semantics.Rule → List Semantics.Rule → Bool
  | [], [] => true
  | r :: rs, w :: ws => augments ns r w && check ns rs ws
  | _, _ => false

end AutoSources

/-- Additional actions may only reference subterms already present in the variant.
    They must be invisible to the goal and every restriction. -/
def autoSourcesOk (T : Theory) (V W : List Semantics.Rule) (ψ : Formula) : Bool :=
  AutoSources.check (AutoSources.visible T ψ) V W

/-- The action names of the rules of the dependency graphs over `V`, the attacker's
    included, and of the restrictions. -/
def AutoSources.used (ND : NDSpec) (T : Theory) (V : List Semantics.Rule) : AutoSources.Names :=
  ((dgRules ND (T.withRules V)).flatMap (·.rule.actions) ++
    T.restrictions.flatMap Formula.actions).map (·.name)

/-- `W` is `V` with source labels: further actions, over subterms of their rule, whose
    names no rule of the dependency graphs over `V` and no restriction uses. -/
def sourceLabelsOk (ND : NDSpec) (T : Theory) (V W : List Semantics.Rule) : Bool :=
  AutoSources.check (AutoSources.used ND T V) V W

namespace AutoSources

variable {FN PN : Type} [PubConst PN] {T : Theory} {V W : List Semantics.Rule} {ns : Names}

private theorem from_check (hc : check ns V W) {r : Semantics.Rule} (hr : r ∈ V) :
    ∃ w ∈ W, augments ns r w = true := by
  induction V generalizing W with
  | nil => contradiction
  | cons v vs ih =>
    cases W with
    | nil => contradiction
    | cons w ws =>
      rw [check, Bool.and_eq_true] at hc
      rcases List.mem_cons.mp hr with h | h
      · exact ⟨w, List.mem_cons_self, h.symm ▸ hc.1⟩
      · obtain ⟨w', hw', ha⟩ := ih hc.2 h
        exact ⟨w', List.mem_cons_of_mem _ hw', ha⟩

variable {ND : NDSpec}

private theorem findRule (hc : check ns V W) {r : NRule}
    (hr : r ∈ dgRules ND (T.withRules V)) :
    ∃ w ∈ dgRules ND (T.withRules W), r.ref = w.ref ∧ augments ns r.rule w.rule = true := by
  simp only [dgRules, Theory.withRules, List.mem_append] at hr ⊢
  rcases hr with (h | h) | h
  · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp h
    obtain ⟨w, hw, ha⟩ := from_check hc hv
    have he : v.name = w.name :=
      (of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ha).1).1).1
    exact ⟨⟨.proto w.name, w⟩, .inl (.inl (List.mem_map.mpr ⟨_, hw, rfl⟩)), congrArg RuleRef.proto he, ha⟩
  · exact ⟨r, .inl (.inr h), rfl, by simp [augments]; exact fun _ ha => .inl ha⟩
  · exact ⟨r, .inr h, rfl, by simp [augments]; exact fun _ ha => .inl ha⟩

private def Normal (sig : Signature) (g : GInst FN PN) : Prop :=
  ∀ a ∈ g.premises ++ g.actions ++ g.conclusions, ∀ u ∈ a.args,
    IrreducibleMod sig.acEquations sig.rewriteRules u

/-- `h` is `g` with further actions, none with a name in `ns`. -/
structure Extension (ns : Names) (g h : GInst FN PN) : Prop where
  ref : h.ref = g.ref
  pre : h.premises = g.premises
  post : h.conclusions = g.conclusions
  old : ∀ a ∈ g.actions, a ∈ h.actions
  new : ∀ a ∈ h.actions, a.name ∈ ns → a ∈ g.actions

private theorem extend {r w : NRule} (ha : augments ns r.rule w.rule)
    (he : r.ref = w.ref) {θ : Semantics.GSubst FN PN} {sig : Signature}
    (hn : Normal sig (r.instC (sigSyms sig) θ)) :
    Extension ns (r.instC (sigSyms sig) θ) (w.instC (sigSyms sig) θ) ∧
      Normal sig (w.instC (sigSyms sig) θ) := by
  simp only [augments, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.contains_iff_mem] at ha
  obtain ⟨⟨⟨_, hp, hc⟩, ho⟩, hw⟩ := ha
  let I := fun a : Action => a.instC (sigSyms sig) θ
  have pre : (w.instC (sigSyms sig) θ).premises = (r.instC (sigSyms sig) θ).premises :=
    congrArg (List.map I) hp.symm
  have post : (w.instC (sigSyms sig) θ).conclusions = (r.instC (sigSyms sig) θ).conclusions :=
    congrArg (List.map I) hc.symm
  refine ⟨⟨he.symm, pre, post, ?_, ?_⟩, ?_⟩
  · intro a h
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp h
    exact List.mem_map.mpr ⟨_, ho f hf, rfl⟩
  · intro a h hname
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp h
    have hh := hw f hf
    change f.name ∈ ns at hname
    simp [hname] at hh
    exact List.mem_map.mpr ⟨_, hh, rfl⟩
  intro a h u hu
  rw [pre, post] at h
  rcases List.mem_append.mp h with h | h
  · rcases List.mem_append.mp h with h | h
    · exact hn _ (List.mem_append_left _ (List.mem_append_left _ h)) _ hu
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp h
    rcases Bool.or_eq_true_iff.mp (hw f hf) with h | h
    · exact hn _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr
        ⟨f, List.contains_iff_mem.mp h, rfl⟩))) _ hu
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hu
    obtain ⟨b, hb, hb'⟩ := List.any_eq_true.mp (List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).2 t ht)
    obtain ⟨s, hs, hsub⟩ := List.any_eq_true.mp hb'
    have hbI : I b ∈ (r.instC (sigSyms sig) θ).premises ++
        (r.instC (sigSyms sig) θ).actions ++ (r.instC (sigSyms sig) θ).conclusions := by
      simp only [NRule.instC, ← List.map_append]
      exact List.mem_map.mpr ⟨_, hb, rfl⟩
    have hbN := hn _ hbI _ (List.mem_map.mpr ⟨s, hs, rfl⟩)
    exact (irreducibleMod_sub (hbN.congr (.symm (eqE_cn (sigAxioms sig) _)))
      (Term.isSub_inst s hsub)).congr (eqE_cn (sigAxioms sig) _)
  · exact hn _ (List.mem_append_right _ h) _ hu

variable {dg : DGraph FN PN} {f : GInst FN PN → GInst FN PN}

private def InstanceOf (ND : NDSpec) (T : Theory) (g : GInst FN PN) : Prop :=
  ∃ r ∈ dgRules ND T, ∃ θ : Semantics.GSubst FN PN,
    θ.RespectsSorts T.sig ∧ g = r.instC (sigSyms T.sig) θ

private theorem chooseMap (hc : check ns V W) (hd : dg.NormalMod ND (T.withRules V)) :
    ∃ f : GInst FN PN → GInst FN PN, (∀ g, Extension ns g (f g)) ∧
      ∀ g ∈ dg.nodes, InstanceOf ND (T.withRules W) (f g) ∧ Normal T.sig (f g) := by
  classical
  have go (g : GInst FN PN) : ∃ g', Extension ns g g' ∧
      (g ∈ dg.nodes → InstanceOf ND (T.withRules W) g' ∧ Normal T.sig g') := by
    by_cases hg : g ∈ dg.nodes
    · have hn := hd.n1 g hg
      obtain ⟨r, hr, θ, hθ, rfl⟩ := hd.inst g hg
      obtain ⟨w, hw, he, ha⟩ := findRule hc hr
      obtain ⟨hex, hn'⟩ := extend ha he (sig := T.sig) (θ := θ) hn
      exact ⟨_, hex, fun _ => ⟨⟨w, hw, θ, hθ, rfl⟩, hn'⟩⟩
    · exact ⟨g, ⟨rfl, rfl, rfl, fun _ h => h, fun _ h _ => h⟩, fun h => absurd h hg⟩
  exact ⟨fun g => (go g).choose, fun g => (go g).choose_spec.1,
    fun g h => (go g).choose_spec.2 h⟩

private def relabel (dg : DGraph FN PN) (f : GInst FN PN → GInst FN PN) : DGraph FN PN :=
  { dg with nodes := dg.nodes.map f }

/-- `dg'` is `dg` with further actions at its nodes, none with a name in `ns`. -/
def Labels (ns : Names) (dg dg' : DGraph FN PN) : Prop :=
  dg'.edges = dg.edges ∧ dg'.nodes.length = dg.nodes.length ∧
    ∀ (i : Nat) g h, dg.nodes[i]? = some g → dg'.nodes[i]? = some h → Extension ns g h

omit [PubConst PN] in
private theorem labels_relabel (he : ∀ g, Extension ns g (f g)) : Labels ns dg (relabel dg f) :=
  ⟨rfl, List.length_map f, fun i g h hg hh => by
    simp only [relabel, List.getElem?_map, hg, Option.map_some, Option.some.injEq] at hh
    exact hh ▸ he g⟩

omit [PubConst PN] in
private theorem atNode {i : Nat} {g : GInst FN PN}
    (h : (relabel dg f).nodes[i]? = some g) : ∃ a, dg.nodes[i]? = some a ∧ f a = g := by
  simpa [relabel] using h

private theorem normal (hs : ND = .std ∨ ND = .dh) (hd : dg.NormalMod ND (T.withRules V))
    (he : ∀ g, Extension ns g (f g))
    (hf : ∀ g ∈ dg.nodes, InstanceOf ND (T.withRules W) (f g) ∧ Normal T.sig (f g)) :
    (relabel dg f).NormalMod ND (T.withRules W) := by
  have pre (p) : (relabel dg f).prem p = dg.prem p := by
    simp only [DGraph.prem, relabel, List.getElem?_map]
    cases dg.nodes[p.1]? with
    | none => rfl
    | some g => simp [(he g).pre]
  have post (p) : (relabel dg f).conc p = dg.conc p := by
    simp only [DGraph.conc, relabel, List.getElem?_map]
    cases dg.nodes[p.1]? with
    | none => rfl
    | some g => simp [(he g).post]
  have ku (i m) : (relabel dg f).kuConc i m ↔ dg.kuConc i m := by
    constructor
    · rintro ⟨g, hg, hm⟩
      obtain ⟨a, ha, rfl⟩ := atNode hg
      exact ⟨_, ha, (he _).post.symm.trans hm⟩
    · rintro ⟨g, hg, hm⟩
      exact ⟨f g, by simp [relabel, hg], (he _).post.trans hm⟩
  have kd (i m) : (relabel dg f).kdConc i m ↔ dg.kdConc i m := by
    constructor
    · rintro ⟨g, hg, hm⟩
      obtain ⟨a, ha, rfl⟩ := atNode hg
      exact ⟨_, ha, (he _).post.symm.trans hm⟩
    · rintro ⟨g, hg, hm⟩
      exact ⟨f g, by simp [relabel, hg], (he _).post.trans hm⟩
  refine {
    inst := ?_
    dg1 := ?_
    dg2 := ?_
    dg2u := hd.dg2u
    dg3 := ?_
    dg4 := ?_
    n1 := ?_
    kuUnique := fun i j m hi hj => hd.kuUnique i j m ((ku i m).mp hi) ((ku j m).mp hj)
    kdUnique := fun i j m hi hj => hd.kdUnique i j m ((kd i m).mp hi) ((kd j m).mp hj)
    kdBeforeKu := fun i j m hi hj => hd.kdBeforeKu i j m ((kd i m).mp hi) ((ku j m).mp hj)
    forbiddenKD := fun i m hi => hd.forbiddenKD i m ((kd i m).mp hi)
    kuCtor := ?_
    cond := ?_ }
  · intro g hg
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hg
    exact (hf _ ha).1
  · intro e h
    simp only [pre, post]
    exact hd.dg1 e h
  · intro p a hp
    rw [pre] at hp
    exact hd.dg2 p a hp
  · intro e h e' h' heq hlin
    rw [post] at hlin
    exact hd.dg3 _ h _ h' heq hlin
  · intro i j g g' hi hj
    obtain ⟨a, ha, rfl⟩ := atNode hi
    obtain ⟨b, hb, rfl⟩ := atNode hj
    rw [(he a).ref, (he b).ref, (he a).post, (he b).post]
    exact hd.dg4 i j a b ha hb
  · intro g hg
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hg
    exact (hf _ ha).2
  · intro j m hj u hu args h
    obtain ⟨hco, hargs⟩ := hd.kuCtor j m ((ku _ _).mp hj) u hu args h
    refine ⟨?_, ?_⟩
    · intro g hg
      obtain ⟨a, ha, rfl⟩ := atNode hg
      rw [(he a).ref]
      exact hco _ ha
    · intro a ha
      obtain ⟨i, hi, hk⟩ := hargs a ha
      exact ⟨_, hi, (ku _ _).mpr hk⟩
  · -- Relabelling changes only actions. Both deductions inspect rule
    -- references, premises, conclusions and edges here.
    have union (hu : unionCond T.sig dg) : unionCond T.sig (relabel dg f) := by
      intro h g hg
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hg
      rw [(he _).ref, (he _).post]
      exact hu h a ha
    have edges {forbid} (hne : dg.NoEdge forbid) : (relabel dg f).NoEdge forbid := by
      intro e h g g' hi hj
      obtain ⟨a, ha, rfl⟩ := atNode hi
      obtain ⟨b, hb, rfl⟩ := atNode hj
      rw [(he a).ref, (he b).ref]
      exact hne _ h _ _ ha hb
    rcases hs with rfl | rfl
    · exact ⟨union hd.cond.1, edges hd.cond.2⟩
    · obtain ⟨hu, hne, hexp, hbp⟩ := hd.cond
      refine ⟨union hu, edges hne, ?_, ?_⟩
      · intro g hg
        obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hg
        simpa only [Theory.withRules, GInst.ForbiddenExp, (he a).ref, (he a).pre, (he a).post] using hexp a ha
      · intro i g hg hbad
        obtain ⟨a, ha, rfl⟩ := atNode hg
        apply hbp i a ha
        have h := hbad.mono (dg' := dg) (fun j _ m => (ku j m).mp)
        simpa only [Theory.withRules, DGraph.ForbiddenBP, (he a).ref, (he a).pre, (he a).post] using h

omit [PubConst PN] in
private theorem atFact {dg' : DGraph FN PN} (hl : Labels ns dg dg') {E : List Equation}
    {a : GFact FN PN E} (ha : a.name ∈ ns) (k : Nat) :
    (dg.trace E).at k a ↔ (dg'.trace E).at k a := by
  simp only [Trace.at, DGraph.trace, List.getElem?_map]
  cases hg : dg.nodes[k - 1]? with
  | none =>
    have hn : dg'.nodes[k - 1]? = none :=
      List.getElem?_eq_none (hl.2.1 ▸ List.getElem?_eq_none_iff.mp hg)
    simp [hn]
  | some g =>
    obtain ⟨h, hh⟩ : ∃ h, dg'.nodes[k - 1]? = some h :=
      ⟨_, List.getElem?_eq_getElem (hl.2.1 ▸ (List.getElem?_eq_some_iff.mp hg).1)⟩
    have he := hl.2.2 _ g h hg hh
    simp only [hh, Option.map_some, Option.getD_some, List.mem_map]
    constructor
    · rintro ⟨b, hb, heq⟩
      exact ⟨b, he.old _ hb, heq⟩
    · rintro ⟨b, hb, rfl⟩
      exact ⟨b, he.new _ hb ha, rfl⟩

/-- Formulas over the names in `ns` do not see the further actions. -/
theorem Labels.sat {dg' : DGraph FN PN} (hl : Labels ns dg dg') (sig : Signature) (p : Formula)
    (hp : ∀ a ∈ p.actions, a.name ∈ ns) (θ : Valuation FN PN) :
    Sat sig (dg.trace sig.equations) θ p ↔ Sat sig (dg'.trace sig.equations) θ p := by
  induction p generalizing θ with
  | action a i =>
    have ha := hp a (by simp [Formula.actions])
    simp only [Sat, Trace.actionOccursAt]
    refine exists_congr fun k => and_congr_right fun _ => and_congr ?_ (atFact hl ha k)
    simp [idx, DGraph.trace, hl.2.1]
  | not p ih => exact not_congr (ih hp θ)
  | and p q ih jh | or p q ih jh | imp p q ih jh | iff p q ih jh =>
    have h₁ := ih (fun a h => hp a (List.mem_append_left _ h)) θ
    have h₂ := jh (fun a h => hp a (List.mem_append_right _ h)) θ
    simp only [Sat, h₁, h₂]
  | all x p ih | ex x p ih =>
    cases x <;> simp only [Sat, ih hp]
  | _ => exact Iff.rfl

/-- A normal graph over `V` has the source labels of `W`. The labelled graph is normal,
    and admitted if the restrictions do not see the labels. -/
theorem labelled (hc : check ns V W) (hs : ND = .std ∨ ND = .dh)
    (hr : ∀ ρ ∈ T.restrictions, ∀ a ∈ ρ.actions, a.name ∈ ns)
    (hd : dg.NormalMod ND (T.withRules V)) (ha : T.Admits (dg.trace T.sig.equations)) :
    ∃ dg', Labels ns dg dg' ∧ dg'.NormalMod ND (T.withRules W) ∧
      T.Admits (dg'.trace T.sig.equations) := by
  obtain ⟨f, he, hf⟩ := chooseMap hc hd
  exact ⟨_, labels_relabel he, normal hs hd he hf, fun ρ hρ η hη =>
    ((labels_relabel he).sat T.sig ρ (hr ρ hρ) η).mp (ha ρ hρ η hη)⟩

end AutoSources

open AutoSources in
/-- Lift any counterexample on the original variants to the same graph
    with the additional actions generated by Tamarin for source analysis. -/
theorem noCounterexample_of_autoSources {FN PN : Type} [PubConst PN] {T : Theory}
    {V W : List Semantics.Rule} {ψ : Formula}
    (h : autoSourcesOk T V W ψ = true)
    {ND : NDSpec} (hno : NoCounterexampleMod FN PN (T.withRules W) ψ ND)
    (hs : ND = .std ∨ ND = .dh := by first | exact .inl rfl | exact .inr rfl) :
    NoCounterexampleMod FN PN (T.withRules V) ψ ND := by
  intro dg hd ha θ hθ hp
  obtain ⟨f, he, hf⟩ := chooseMap (ns := visible T ψ) h hd
  have hl := labels_relabel (dg := dg) he
  refine hno (relabel dg f) (normal hs hd he hf) ?_ θ hθ ((hl.sat T.sig ψ ?_ θ).mp hp)
  · intro ρ hρ η hη
    have hv : ∀ a ∈ ρ.actions, a.name ∈ visible T ψ := fun a h =>
      List.mem_map.mpr ⟨a, List.mem_append_right _ (List.mem_flatMap.mpr ⟨ρ, hρ, h⟩), rfl⟩
    exact (hl.sat T.sig ρ hv η).mp (ha ρ hρ η hη)
  · intro a h
    exact List.mem_map.mpr ⟨a, List.mem_append_left _ h, rfl⟩

end Tamarin.Cert
