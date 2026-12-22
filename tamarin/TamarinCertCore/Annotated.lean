import TamarinCertCore.TraceResult
import TamarinCertCore.Evidence

namespace Tamarin.Cert.NormalForm

open Tamarin.Semantics

variable {FN PN : Type} [PubConst PN] {T : Theory} {ND : NDSpec} {dg : DGraph FN PN}

private def required {α : Type} (a : Semantics.Fact α) : Semantics.Fact α :=
  ⟨"KU", true, a.args⟩

private def annotation {α : Type} (a : Semantics.Fact α) : Semantics.Fact α :=
  ⟨"KU", false, a.args⟩

/-- Each send action needs a corresponding knowledge premise. Each such
    premise is supplied by a node with a matching knowledge annotation. -/
def annotatedKnowledge (ND : NDSpec) (T : Theory) : Bool :=
  (dgRules ND T).all fun r =>
    (r.rule.actions.all fun a => a.name != "K" || r.rule.premises.contains (required a)) &&
    (r.rule.conclusions.all fun c => c.name != "KU" || r.rule.actions.contains (annotation c))

private theorem supplied (hd : dg.IsDGMod ND T) (hs : annotatedKnowledge ND T)
    {k : Nat} {g : GInst FN PN} (hg : dg.nodes[k]? = some g)
    {a : SFact FN PN} (ha : a ∈ g.actions) (hn : a.name = "K") :
    ∃ (j : Nat) (g' : GInst FN PN), dg.nodes[j]? = some g' ∧ annotation a ∈ g'.actions := by
  have pre : required a ∈ g.premises := by
    obtain ⟨r, hr, θ, _, rfl⟩ := hd.inst g (List.mem_of_getElem? hg)
    obtain ⟨fa, hfa, rfl⟩ := List.mem_map.mp ha
    have h := List.all_eq_true.mp (Bool.and_eq_true_iff.mp (List.all_eq_true.mp hs r hr)).1 fa hfa
    change fa.name = "K" at hn
    simp [hn] at h
    exact List.mem_map.mpr ⟨_, h, rfl⟩
  obtain ⟨v, hv⟩ := List.mem_iff_getElem?.mp pre
  have hp : dg.prem (k,v) = some (required a) := by simp [DGraph.prem, hg, hv]
  obtain ⟨⟨⟨j,u⟩,p⟩, he, rfl⟩ := hd.dg2 _ _ hp
  obtain ⟨_, f, hf, hf'⟩ := hd.dg1 _ he
  rw [hp] at hf'
  cases hf'
  simp only [DGraph.conc, Option.bind_eq_some_iff] at hf
  obtain ⟨g', hg', hc⟩ := hf
  refine ⟨j, g', hg', ?_⟩
  obtain ⟨r, hr, θ, _, rfl⟩ := hd.inst g' (List.mem_of_getElem? hg')
  obtain ⟨c, hc, hc'⟩ := List.mem_map.mp (List.mem_of_getElem? hc)
  have hn' : c.name = "KU" := congrArg Semantics.Fact.name hc'
  have h := List.all_eq_true.mp (Bool.and_eq_true_iff.mp (List.all_eq_true.mp hs r hr)).2 c hc
  simp [hn'] at h
  exact List.mem_map.mpr ⟨_, h, congrArg annotation hc'⟩

private theorem atKU (hd : dg.IsDGMod ND T) (hs : annotatedKnowledge ND T)
    {θ : Valuation FN PN} {i : TimepointVar} {t : TheoryTerm}
    (ha : Sat T.sig (dg.trace T.sig.equations) θ (.action (kAct t) i)) :
    ∃ q, Sat T.sig (dg.trace T.sig.equations) (θ.updTime i q) (.action (kuAct t) i) := by
  obtain ⟨k, _, _, h⟩ := ha
  simp only [Trace.at, DGraph.trace, List.getElem?_map] at h
  cases hg : dg.nodes[k - 1]? with
  | none => simp [hg] at h
  | some g =>
    simp only [hg, Option.map_some, Option.getD_some, List.mem_map] at h
    obtain ⟨a, ha, he⟩ := h
    have hn : a.name = "K" := congrArg Semantics.Fact.name he
    obtain ⟨j, g', hg', hj⟩ := supplied hd hs hg ha hn
    have hj' : j < dg.nodes.length := (List.getElem?_eq_some_iff.mp hg').1
    refine ⟨↑(j+1), j+1, by simp [Valuation.updTime], ⟨by omega, by simp [DGraph.trace]; omega⟩, ?_⟩
    simp only [Trace.at, DGraph.trace, Nat.add_sub_cancel, List.getElem?_map, hg',
      Option.map_some, Option.getD_some, List.mem_map]
    exact ⟨_, hj, congrArg annotation he⟩


/-- Witness search can use an ordinary send for a knowledge action in a
    positive existential conjunction. Only `witnessPattern` below licenses
    transferring a checked witness back to the original statement. -/
def asSend : Formula → Formula
  | .action a i => .action (if a.name = "KU" then { a with name := "K" } else a) i
  | .and p q => .and (asSend p) (asSend q)
  | .ex x p => .ex x (asSend p)
  | p => p

private theorem asSend_eq {p : Formula} (h : noKU p) : asSend p = p := by
  induction p with
  | action a i =>
    have hn : a.name ≠ "KU" := by simpa [noKU, Formula.actions] using h
    simp [asSend, hn]
  | and p q hp hq =>
    simp only [noKU, Formula.actions, List.all_append, Bool.and_eq_true] at h
    rw [asSend, hp h.1, hq h.2]
  | ex x p hp => rw [asSend, hp (show noKU p from h)]
  | _ => rfl

/-- Exactly one knowledge conjunct uses the distinguished time. The
    time cannot be constrained elsewhere or shadowed on the path to it. -/
private def movable (i : TimepointVar) : Formula → Bool
  | .action a j => match a.args with
    | [_] => a.name == "KU" && !a.persistent && j == i
    | _ => false
  | .and p q =>
    (movable i p && noKU q && !q.freeT.contains i) ||
    (movable i q && noKU p && !p.freeT.contains i)
  | .ex (.msg _) p => movable i p
  | .ex (.time j) p => j != i && movable i p
  | _ => false

/-- The timestamp of the knowledge conjunct is existentially bound. -/
def witnessPattern : Formula → Bool
  | .ex (.msg _) p => witnessPattern p
  | .ex (.time i) p => movable i p || witnessPattern p
  | _ => false

private theorem preserve {p : Formula} {i : TimepointVar} {θ : Valuation FN PN}
    (h : noKU p) (hi : i ∉ p.freeT) (ha : Sat T.sig (dg.trace T.sig.equations) θ (asSend p))
    (q : Rat) : Sat T.sig (dg.trace T.sig.equations) (θ.updTime i q) p := by
  rw [asSend_eq h] at ha
  refine (Sat_congr_free _ p θ (θ.updTime i q) (fun _ _ => rfl) ?_).mp ha
  intro j hj
  have hn : j ≠ i := fun he => hi (he ▸ hj)
  simp [Valuation.updTime, hn]

private theorem move (hd : dg.IsDGMod ND T) (hs : annotatedKnowledge ND T)
    {i : TimepointVar} {p : Formula} (hm : movable i p)
    {θ : Valuation FN PN} (ha : Sat T.sig (dg.trace T.sig.equations) θ (asSend p)) :
    ∃ q, Sat T.sig (dg.trace T.sig.equations) (θ.updTime i q) p := by
  induction p generalizing θ with
  | action a j =>
    obtain ⟨n, b, ts⟩ := a
    cases ts with
    | nil => contradiction
    | cons t ts =>
      cases ts with
      | cons _ _ => contradiction
      | nil =>
        simp [movable] at hm
        obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hm
        exact atKU hd hs (t := t) (by simpa [asSend, kAct] using ha)
  | and p r hp hr =>
    simp only [asSend, Sat] at ha
    simp [movable] at hm
    rcases hm with ⟨⟨hm, hn⟩, hi⟩ | ⟨⟨hm, hn⟩, hi⟩
    · obtain ⟨q, hq⟩ := hp hm ha.1
      exact ⟨q, hq, preserve hn hi ha.2 q⟩
    · obtain ⟨q, hq⟩ := hr hm ha.2
      exact ⟨q, preserve hn hi ha.1 q, hq⟩
  | ex x p ih =>
    cases x with
    | msg x =>
      obtain ⟨u, hu, h⟩ := ha
      obtain ⟨q, hq⟩ := ih hm h
      exact ⟨q, u, hu, hq⟩
    | time j =>
      simp [movable] at hm
      obtain ⟨r, h⟩ := ha
      obtain ⟨q, hq⟩ := ih hm.2 h
      refine ⟨q, r, ?_⟩
      have he : (θ.updTime i q).updTime j r = (θ.updTime j r).updTime i q := by
        simp only [Valuation.updTime, Valuation.mk.injEq, true_and]
        funext k
        split <;> split <;> first | rfl | grind
      rw [he]
      exact hq
  | _ => contradiction

private theorem restore (hd : dg.IsDGMod ND T) (hs : annotatedKnowledge ND T)
    {p : Formula} (hp : witnessPattern p)
    {θ : Valuation FN PN} (ha : Sat T.sig (dg.trace T.sig.equations) θ (asSend p)) :
    Sat T.sig (dg.trace T.sig.equations) θ p := by
  induction p generalizing θ with
  | ex x p ih =>
    cases x with
    | msg x =>
      obtain ⟨u, hu, h⟩ := ha
      exact ⟨u, hu, ih hp h⟩
    | time i =>
      obtain ⟨r, h⟩ := ha
      rw [witnessPattern, Bool.or_eq_true] at hp
      rcases hp with hm | hp
      · obtain ⟨q, hq⟩ := move hd hs hm h
        refine ⟨q, ?_⟩
        have he : (θ.updTime i r).updTime i q = θ.updTime i q := by
          simp only [Valuation.updTime, Valuation.mk.injEq, true_and]
          funext k
          split <;> simp_all
        rw [he] at hq
        exact hq
      · exact ⟨r, ih hp h⟩
  | _ => contradiction

variable (FN PN) in
/-- Some admissible ordinary trace admits a normal graph whose internal
    knowledge annotations witness this existential claim. -/
def WitnessOnAnnotations (T : Theory) (V : List Semantics.Rule) (ND : NDSpec) (L : Lemma) : Prop :=
  L.traceQuantifier = .existsTrace ∧
    ∃ tr : Trace FN PN T.sig.equations, T.IsAdmissibleTrace tr ∧
      ∃ dg, Represents T V ND tr dg ∧ Models T.sig (dg.trace T.sig.equations) L.formula

/-- A concrete send gives a witness for a single positive knowledge action.
    The send need not occur at the same time as the knowledge annotation. -/
theorem TraceCoverage.witness {V : List Semantics.Rule} {L : Lemma}
    (hc : TraceCoverage FN PN T V ND)
    (ha : annotatedKnowledge ND (T.withRules V))
    (hq : L.traceQuantifier = .existsTrace)
    (hw : witnessPattern L.formula)
    (hn : noKU (asSend L.formula))
    (h : Holds FN PN T {L with formula := asSend L.formula}) :
    WitnessOnAnnotations FN PN T V ND L := by
  simp only [Holds, hq] at h
  obtain ⟨tr, ht, h⟩ := h
  obtain ⟨dg, hd⟩ := hc tr ht
  refine ⟨hq, tr, ht, dg, hd, ?_⟩
  obtain ⟨φ, hφ⟩ := hd.2.2
  intro θ hθ
  exact restore hd.1.toIsDGMod ha hw ((models_corr hφ hn).mp h θ hθ)

end Tamarin.Cert.NormalForm

namespace Tamarin.Cert
open Tamarin.Semantics NormalForm

variable {T : Theory} {V : List Semantics.Rule} {ND : NDSpec} {L : Lemma}

private theorem noKU_of_traceActions (h : traceActions L.formula = true) :
    noKU L.formula = true :=
  List.all_eq_true.mpr fun _ ha => (Bool.and_eq_true_iff.mp (List.all_eq_true.mp h _ ha)).1

/-- A trace verdict's formula has the same meaning on every representation of
    the trace, independently of the proof path and the choice of graph. -/
theorem TraceResult.models_iff {v} (r : TraceResult T L v)
    {tr : Trace FV PV T.sig.equations} {dg : DGraph FV PV}
    (h : Represents T V ND tr dg) :
    Models T.sig tr L.formula ↔ Models T.sig (dg.trace T.sig.equations) L.formula := by
  obtain ⟨_, hc⟩ := h.2.2
  exact models_corr hc (noKU_of_traceActions r.actions)

/-- Where every admissible trace has a representation, ordinary formulas agree
    with the corresponding graph statement for either trace quantifier. -/
theorem trace_iff_annotations (coverage : TraceCoverage FV PV T V ND)
    (h : traceActions L.formula = true) :
    Holds FV PV T L ↔
      match L.traceQuantifier with
      | .allTraces => HoldsOnAnnotations FV PV T V ND L
      | .existsTrace => WitnessOnAnnotations FV PV T V ND L := by
  have hf := noKU_of_traceActions h
  cases q : L.traceQuantifier with
  | allTraces => exact (coverage.iff_holds q hf).symm
  | existsTrace =>
    simp only [Holds, q, WitnessOnAnnotations, true_and]
    constructor
    · rintro ⟨tr, ht, hm⟩
      obtain ⟨dg, hd⟩ := coverage tr ht
      obtain ⟨_, hc⟩ := hd.2.2
      exact ⟨tr, ht, dg, hd, (models_corr hc hf).mp hm⟩
    · rintro ⟨tr, ht, dg, hd, hm⟩
      obtain ⟨_, hc⟩ := hd.2.2
      exact ⟨tr, ht, (models_corr hc hf).mpr hm⟩

end Tamarin.Cert
