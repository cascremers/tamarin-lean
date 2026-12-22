/-
  From the DSL's model of a theory's data to the generated theory (design document §15.9,
  decision D251).

  `semantics_iff_dsl` relates the semantics to `DSL.Holds T L`: the lemma in the DSL's model of
  the theory as data, whose DyLean traces store facts and log actions as data (`TamarinDyLean.DFact`). A
  generated file states its lemmas over its own types `Fact` and `Action`, with its own rules (Lean
  text). This file transfers statements between the two, on lists of entries (`Runs.lean`,
  `Correspondence/Lists.lean`):

  * `RuleCorr ef ea r m`: a generated rule `r` and a rule of the model `m` agree: same name and
    number of fresh values, and for every instantiation of one that satisfies its precondition,
    one of the other with the same premises, actions, conclusions and outputs, as data
    (`ef : F → DFact`, `ea : A → DFact`);
  * `holdsE_iff`: if every generated rule corresponds to the rule of the data at its position, and
    `ef` is injective and `ea` has a decoder, the generated theory's statement on lists (`HoldsE`)
    is the model's (`HoldsL`);
  * `generated_iff`: a generated all-traces or exists-trace statement, whose formulas are those of
    the data (the generated `deep_iff` theorems), is `HoldsE`, given `TraceDisjoint` and
    `AttackerExact` for the theory's own instances.

  With `semantics_iff_dsl` and `dslHolds_iff`, `#tamarin_semantics_iff` composes these into
  `L.semantics_iff_of_rules : RulesCorr → (Semantics.Holds deep L.deep ↔ L)` for each lemma. The hypothesis
  is the agreement of the rules with the data for all instantiations (improvements item 5), which
  D229 makes hold by construction: `Correspondence/ExecCorr.lean` proves it from each derived rule's
  `R.agrees`, and `#tamarin_semantics_iff` then states `L.semantics_iff` without hypotheses (D264).
-/
import TamarinDyLean.Correspondence
import TamarinDyLean.Traces.Knows
import TamarinDyLean.Replay.Eval

set_option linter.unusedSectionVars false

namespace TamarinDyLean
open Tamarin Tamarin.Semantics

open DY

section Core

variable [Bytes.Def] [Bytes.Has AppF]
variable [Bytes.Has Literal.BytesPart.Functor] [Bytes.Has Random.BytesPart.Functor]
variable {F A : Type} [DecidableEq F] (ef : F → DFact) (ea : A → DFact)

/-- A rule instance of a generated theory, with its actions as data. -/
def RuleInstance.toSemantics (ri : RuleInstance A) : RuleInstance DFact :=
  { ri with actions := ri.actions.map (LAction.mapA ea) }

/-- An entry of a generated theory as an entry of the model: facts and actions as data. -/
def Entry.toSemantics : Tamarin.Entry F A → Entry
  | .net m => .net m
  | .rnd s => .rnd s
  | .st f => .st (f.map ef)
  | .ev e => .ev (RuleInstance.toSemantics ea e)

/-- A generated rule and a rule of the model agree on two instantiations: the same premises,
    actions, conclusions and outputs, as data, for every index of the step's fresh values. -/
def Agrees (r : Tamarin.Rule F A) (m : Tamarin.Rule DFact DFact) (σ : r.Vars) (σ' : m.Vars) : Prop :=
  ∀ b, (r.prems σ (freshVec b r.nFresh)).map (Prem.map ef) = m.prems σ' (freshVec b m.nFresh) ∧
    (r.actions σ (freshVec b r.nFresh)).map ea = m.actions σ' (freshVec b m.nFresh) ∧
    (r.concs σ (freshVec b r.nFresh)).map ef = m.concs σ' (freshVec b m.nFresh) ∧
    r.outs σ (freshVec b r.nFresh) = m.outs σ' (freshVec b m.nFresh)

/-- A generated rule corresponds to a rule of the model: same name and number of fresh values,
    and every instantiation of one that satisfies its precondition has one of the other that
    agrees with it. -/
structure RuleCorr (r : Tamarin.Rule F A) (m : Tamarin.Rule DFact DFact) : Prop where
  name : r.name = m.name
  nFresh : r.nFresh = m.nFresh
  fwd : ∀ σ, r.wf σ → ∃ σ', m.wf σ' ∧ Agrees ef ea r m σ σ'
  bwd : ∀ σ', m.wf σ' → ∃ σ, r.wf σ ∧ Agrees ef ea r m σ σ'

theorem Prem.fact_map (p : Prem F) : (Prem.map ef p).fact = p.fact.map ef := by
  cases p <;> rfl

theorem Prem.isLinear_map (p : Prem F) : (Prem.map ef p).isLinear = p.isLinear := by
  cases p <;> rfl

variable {ef} in
theorem LFact.map_inj (hinj : ∀ a b, ef a = ef b → a = b) {f g : LFact F} (h : f.map ef = g.map ef) : f = g := by
  cases f <;> cases g <;> simp_all [LFact.map]
  exact hinj _ _ h

theorem getElem?_map_st (es : List (Tamarin.Entry F A)) (h : Nat) :
    ((es.map (Entry.toSemantics ef ea))[h]?).bind Tamarin.Entry.st? = (es[h]?.bind Tamarin.Entry.st?).map (LFact.map ef) := by
  rw [List.getElem?_map]
  cases es[h]? with
  | none => rfl
  | some e => cases e <;> rfl

variable {ef} in
theorem checkOK_map (hinj : ∀ a b, ef a = ef b → a = b) (es : List (Tamarin.Entry F A)) (ps : List (Prem F)) (hs : List Nat) :
    checkOK (es.map (Entry.toSemantics ef ea)) ((ps.map (Prem.map ef)).zip hs) = checkOK es (ps.zip hs) := by
  unfold checkOK
  rw [List.zip_map_left, List.all_map]
  congr 1
  funext ⟨p, h⟩
  simp only [Function.comp, Prod.map, id, getElem?_map_st, Prem.fact_map]
  cases e : es[h]?.bind Tamarin.Entry.st? with
  | none => rfl
  | some f =>
    simp only [Option.map_some]
    by_cases hf : f = p.fact
    · subst hf; simp
    · have : f.map ef ≠ p.fact.map ef := fun h => hf (LFact.map_inj hinj h)
      rw [beq_eq_false_iff_ne.2 (fun h => this (Option.some.inj h)),
        beq_eq_false_iff_ne.2 (fun h => hf (Option.some.inj h))]

theorem mkInstance_map (name : String) (acts : List A) (ps : List (Prem F)) (hs : List Nat) :
    mkInstance name (acts.map ea) (ps.map (Prem.map ef)) hs =
      RuleInstance.toSemantics ea (mkInstance name acts ps hs) := by
  simp [mkInstance, RuleInstance.toSemantics, List.zip_map_left, List.filter_map, Function.comp_def,
    Prem.isLinear_map, LAction.mapA]

variable {ef} in
/-- The entries of corresponding steps correspond. -/
theorem stepEntries_map (hinj : ∀ a b, ef a = ef b → a = b) {r : Tamarin.Rule F A}
    {m : Tamarin.Rule DFact DFact} (hc : RuleCorr ef ea r m) {σ : r.Vars} {σ' : m.Vars}
    (ha : Agrees ef ea r m σ σ') (hs : List Nat) (es : List (Tamarin.Entry F A)) :
    (stepEntries r σ hs es).map (Entry.toSemantics ef ea) = stepEntries m σ' hs (es.map (Entry.toSemantics ef ea)) := by
  obtain ⟨hp, hac, hco, hou⟩ := ha es.length
  unfold stepEntries
  simp only [List.length_map]
  rw [← hp, ← hac, ← hco, ← hou, ← hc.name, ← hc.nFresh, List.length_map]
  have hbase : (List.replicate r.nFresh (Tamarin.Entry.rnd 32 : Tamarin.Entry F A)).map (Entry.toSemantics ef ea) =
      List.replicate r.nFresh (Tamarin.Entry.rnd 32) := by simp [List.map_replicate, Entry.toSemantics]
  rw [← hbase, ← List.map_append, checkOK_map ea hinj]
  split
  · simp only [List.map_append, List.map_cons, List.map_nil, List.map_map, hbase]
    rw [mkInstance_map]
    rfl
  · rfl

/-! ## Reachability, on lists of entries -/

/-- `ReachableE` (`Runs.lean`) with the attacker's knowledge on the list of entries (`KnowsE`). -/
inductive ReachableK (sig : Signature) (rules : List (Tamarin.Rule F A)) : List (Tamarin.Entry F A) → Prop
  | nil : ReachableK sig rules []
  | rand (es : List (Tamarin.Entry F A)) (s : Nat) : ReachableK sig rules es →
      ReachableK sig rules (es ++ [.rnd s, .net (freshValue es.length s)])
  | isend (es : List (Tamarin.Entry F A)) (m : Bytes) : KnowsE sig es m → ReachableK sig rules es →
      ReachableK sig rules (es ++ [.ev (isendInst m), .st (.In m)])
  | rule (es : List (Tamarin.Entry F A)) (j : Fin rules.length) (σ : (rules.get j).Vars) (hs : List Nat) :
      (rules.get j).wf σ → ReachableK sig rules es →
      ReachableK sig rules (es ++ stepEntries (rules.get j) σ hs es)

theorem Entry.toSemantics_eq_net {e : Tamarin.Entry F A} {m : Bytes} (h : Entry.toSemantics ef ea e = .net m) :
    e = .net m := by
  cases e <;> simp_all [Entry.toSemantics]

/-- The attacker's knowledge does not look at facts and actions. -/
theorem knows_map (sig : Signature) (es : List (Tamarin.Entry F A)) (m : Bytes) :
    KnowsE sig es m ↔ KnowsL sig (es.map (Entry.toSemantics ef ea)) m := by
  constructor
  · intro h
    induction h with
    | sent hi => exact .sent (by rw [List.getElem?_map, hi]; rfl)
    | lit l => exact .lit l
    | app f args hc _ ih => exact .app f args hc ih
    | elem hms _ hv hx ih => exact .elem hms ih hv hx
    | acElem hs hel _ hv hx ih => exact .acElem hs hel ih hv hx
  · intro h
    induction h with
    | @sent i _ hi =>
      rw [List.getElem?_map] at hi
      cases he : es[i]? with
      | none => rw [he] at hi; cases hi
      | some e =>
        rw [he] at hi
        exact .sent (by rw [he, Entry.toSemantics_eq_net ef ea (Option.some.inj hi)])
    | lit l => exact .lit l
    | app f args hc _ ih => exact .app f args hc ih
    | elem hms _ hv hx ih => exact .elem hms ih hv hx
    | acElem hs hel _ hv hx ih => exact .acElem hs hel ih hv hx

theorem isendInst_toSemantics (m : Bytes) : RuleInstance.toSemantics ea (isendInst m : RuleInstance A) = isendInst m := rfl

variable {ef ea} in
/-- **The transfer of reachability**: for rules that correspond to the theory's rules as data,
    the reachable lists of the generated theory are, entry by entry, those of the model. -/
theorem reachable_map {T : Theory} {rules : List (Tamarin.Rule F A)} (hinj : ∀ a b, ef a = ef b → a = b)
    (hlen : rules.length = T.rules.length)
    (hcorr : ∀ (i : Nat) (h1 : i < rules.length) (h2 : i < T.rules.length),
      RuleCorr ef ea rules[i] (T.rules[i].model T.sig)) {es : List (Tamarin.Entry F A)}
    (h : ReachableK T.sig rules es) : ReachableL T (es.map (Entry.toSemantics ef ea)) := by
  induction h with
  | nil => exact .nil
  | rand es s _ ih =>
    have := ReachableL.rand _ s ih
    simpa [List.map_append, Entry.toSemantics] using this
  | isend es m hk _ ih =>
    have := ReachableL.isend _ m ((knows_map ef ea _ es m).1 hk) ih
    simpa [List.map_append, Entry.toSemantics, LFact.map, isendInst_toSemantics] using this
  | rule es j σ hs hwf _ ih =>
    have hj : j.val < T.rules.length := hlen ▸ j.isLt
    have hc : RuleCorr ef ea (rules.get j) (T.rules[j.val].model T.sig) := hcorr j.val j.isLt hj
    obtain ⟨σ', hwf', ha⟩ := hc.fwd σ hwf
    have := ReachableL.rule _ (T.rules[j.val]) (List.getElem_mem hj) σ' hs hwf' ih
    rw [List.map_append, stepEntries_map ea hinj hc ha]
    exact this

variable {ef ea} in
/-- The converse: every reachable list of the model is the image of one of the generated theory. -/
theorem reachable_of_map {T : Theory} {rules : List (Tamarin.Rule F A)} (hinj : ∀ a b, ef a = ef b → a = b)
    (hlen : rules.length = T.rules.length)
    (hcorr : ∀ (i : Nat) (h1 : i < rules.length) (h2 : i < T.rules.length),
      RuleCorr ef ea rules[i] (T.rules[i].model T.sig)) {es' : List Entry}
    (h : ReachableL T es') : ∃ es, es' = es.map (Entry.toSemantics ef ea) ∧ ReachableK T.sig rules es := by
  induction h with
  | nil => exact ⟨[], rfl, .nil⟩
  | rand es' s _ ih =>
    obtain ⟨es, rfl, hes⟩ := ih
    refine ⟨_, ?_, .rand es s hes⟩
    simp [List.map_append, Entry.toSemantics]
  | isend es' m hk _ ih =>
    obtain ⟨es, rfl, hes⟩ := ih
    refine ⟨_, ?_, .isend es m ((knows_map ef ea _ es m).2 hk) hes⟩
    simp [List.map_append, Entry.toSemantics, LFact.map, isendInst_toSemantics]
  | rule es' ru hru σ' hs hwf _ ih =>
    obtain ⟨es, rfl, hes⟩ := ih
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hru
    have hi' : i < rules.length := hlen ▸ hi
    let j : Fin rules.length := ⟨i, hi'⟩
    have hc : RuleCorr ef ea (rules.get j) (T.rules[i].model T.sig) := hcorr i hi' hi
    obtain ⟨σ, hwfσ, ha⟩ := hc.bwd σ' hwf
    refine ⟨es ++ stepEntries (rules.get j) σ hs es, ?_, .rule es j σ hs hwfσ hes⟩
    rw [List.map_append, stepEntries_map ea hinj hc ha]

/-- A conjunction over a list (to read a generated `Restrictions` as the data's list). -/
theorem forall_mem_iff_conj {α : Type} (P : α → Prop) :
    ∀ l : List α, (∀ x ∈ l, P x) ↔ l.foldr (fun x acc => P x ∧ acc) True
  | [] => by simp
  | x :: l => by simp [forall_mem_iff_conj P l]

/-! ## Actions and linearity, on lists of entries -/

/-- An action of a generated theory at index `i` of a list of entries. -/
def ActionAtE (es : List (Tamarin.Entry F A)) (i : Nat) (a : LAction A) : Prop :=
  ∃ ri, es[i]? = some (.ev ri) ∧ a ∈ ri.actions

/-- `actAtVia` (`DSL/DataLink.lean`) on a list of entries. -/
def actViaE (ofSemantics? : DFact → Option A) (es : List (Tamarin.Entry F A)) (i : Nat) : LAction DFact → Prop
  | .K m => ActionAtE es i (.K m)
  | .user f => match ofSemantics? f with
    | some a => ActionAtE es i (.user a)
    | none => False

theorem getElem?_map_ev (es : List (Tamarin.Entry F A)) (i : Nat) (ri' : RuleInstance DFact) :
    (es.map (Entry.toSemantics ef ea))[i]? = some (.ev ri') ↔
      ∃ ri, es[i]? = some (.ev ri) ∧ ri' = RuleInstance.toSemantics ea ri := by
  rw [List.getElem?_map]
  cases es[i]? with
  | none => simp
  | some e => cases e <;> simp [Entry.toSemantics, eq_comm]

variable {ea} in
/-- Through a decoder that inverts `ea`, the actions as data are the actions. -/
theorem actViaE_iff {ofSemantics? : DFact → Option A} (h1 : ∀ a, ofSemantics? (ea a) = some a)
    (h2 : ∀ f a, ofSemantics? f = some a → ea a = f) (es : List (Tamarin.Entry F A)) (i : Nat) (x : LAction DFact) :
    actViaE ofSemantics? es i x ↔ ActionAtL (es.map (Entry.toSemantics ef ea)) i x := by
  simp only [ActionAtL, getElem?_map_ev]
  constructor
  · intro h
    cases x with
    | K m =>
      obtain ⟨ri, hri, hm⟩ := h
      exact ⟨_, ⟨ri, hri, rfl⟩, List.mem_map.2 ⟨_, hm, rfl⟩⟩
    | user f =>
      simp only [actViaE] at h
      split at h
      · next a ha =>
        obtain ⟨ri, hri, hm⟩ := h
        exact ⟨_, ⟨ri, hri, rfl⟩, List.mem_map.2 ⟨_, hm, by simp [LAction.mapA, h2 f a ha]⟩⟩
      · exact h.elim
  · rintro ⟨_, ⟨ri, hri, rfl⟩, hm⟩
    obtain ⟨y, hy, hyx⟩ := List.mem_map.1 hm
    cases y with
    | K m =>
      cases hyx
      exact ⟨ri, hri, hy⟩
    | user a =>
      cases hyx
      show actViaE ofSemantics? es i (.user (ea a))
      have e : actViaE ofSemantics? es i (.user (ea a)) = match ofSemantics? (ea a) with
          | some a => ActionAtE es i (LAction.user a)
          | none => False := rfl
      rw [e, h1 a]
      exact ⟨ri, hri, hy⟩

/-- `Linear` on a list of entries of a generated theory. -/
def LinearE (es : List (Tamarin.Entry F A)) : Prop :=
  ∀ (i₁ i₂ k₁ k₂ h : Nat) (r₁ r₂ : RuleInstance A),
    es[i₁]? = some (.ev r₁) → es[i₂]? = some (.ev r₂) →
    r₁.linear[k₁]? = some h → r₂.linear[k₂]? = some h → i₁ = i₂ ∧ k₁ = k₂

theorem linearE_iff (es : List (Tamarin.Entry F A)) : LinearE es ↔ LinearL (es.map (Entry.toSemantics ef ea)) := by
  simp only [LinearE, LinearL, getElem?_map_ev]
  constructor
  · rintro h i₁ i₂ k₁ k₂ x r₁' r₂' ⟨r₁, h₁, rfl⟩ ⟨r₂, h₂, rfl⟩ hk₁ hk₂
    exact h i₁ i₂ k₁ k₂ x r₁ r₂ h₁ h₂ hk₁ hk₂
  · intro h i₁ i₂ k₁ k₂ x r₁ r₂ h₁ h₂ hk₁ hk₂
    exact h i₁ i₂ k₁ k₂ x _ _ ⟨r₁, h₁, rfl⟩ ⟨r₂, h₂, rfl⟩ hk₁ hk₂

/-! ## The statements, on lists of entries -/

/-- A generated theory's statement of a lemma, on lists of entries, with the formulas read
    through the decoder of its actions. -/
def HoldsE (sig : Signature) (rules : List (Tamarin.Rule F A)) (ofSemantics? : DFact → Option A)
    (restrictions : List Formula) (L : Lemma) : Prop :=
  let fm := fun (φ : Formula) (es : List (Tamarin.Entry F A)) =>
    φ.dsl sig (actViaE ofSemantics? es) (fun _ => dflt) (fun _ => 0)
  match L.traceQuantifier with
  | .existsTrace =>
    ∃ es, ReachableK sig rules es ∧ LinearE es ∧ (∀ ρ ∈ restrictions, fm ρ es) ∧ fm L.formula es
  | .allTraces =>
    ∀ es, ReachableK sig rules es → LinearE es → (∀ ρ ∈ restrictions, fm ρ es) → fm L.formula es

variable {ef ea} in
/-- **The transfer of a lemma**: for rules that correspond to the theory's rules as data, the
    generated theory's statement on lists is the model's (`HoldsL`, `Correspondence/Lists.lean`). -/
theorem holdsE_iff {T : Theory} {rules : List (Tamarin.Rule F A)} (hinj : ∀ a b, ef a = ef b → a = b)
    (hlen : rules.length = T.rules.length)
    (hcorr : ∀ (i : Nat) (h1 : i < rules.length) (h2 : i < T.rules.length),
      RuleCorr ef ea rules[i] (T.rules[i].model T.sig))
    {ofSemantics? : DFact → Option A} (h1 : ∀ a, ofSemantics? (ea a) = some a) (h2 : ∀ f a, ofSemantics? f = some a → ea a = f)
    (L : Lemma) : HoldsE T.sig rules ofSemantics? T.restrictions L ↔ HoldsL T L := by
  have hact : ∀ es : List (Tamarin.Entry F A), actViaE ofSemantics? es = ActionAtL (es.map (Entry.toSemantics ef ea)) := by
    intro es; funext i x; exact propext (actViaE_iff ef h1 h2 es i x)
  have hfm : ∀ (φ : Formula) (es : List (Tamarin.Entry F A)),
      φ.dsl T.sig (actViaE ofSemantics? es) (fun _ => dflt) (fun _ => 0) ↔ T.formulaL φ (es.map (Entry.toSemantics ef ea)) := by
    intro φ es; rw [hact]; rfl
  unfold HoldsE HoldsL
  dsimp only
  cases L.traceQuantifier
  case existsTrace =>
    constructor
    · rintro ⟨es, hr, hl, hres, hφ⟩
      exact ⟨_, reachable_map hinj hlen hcorr hr, (linearE_iff ef ea es).1 hl,
        fun ρ hρ => (hfm ρ es).1 (hres ρ hρ), (hfm _ es).1 hφ⟩
    · rintro ⟨es', hr, hl, hres, hφ⟩
      obtain ⟨es, rfl, hes⟩ := reachable_of_map hinj hlen hcorr hr
      exact ⟨es, hes, (linearE_iff ef ea es).2 hl, fun ρ hρ => (hfm ρ es).2 (hres ρ hρ), (hfm _ es).2 hφ⟩
  case allTraces =>
    constructor
    · intro h es' hr hl hres
      obtain ⟨es, rfl, hes⟩ := reachable_of_map hinj hlen hcorr hr
      exact (hfm _ es).1 (h es hes ((linearE_iff ef ea es).2 hl) (fun ρ hρ => (hfm ρ es).2 (hres ρ hρ)))
    · intro h es hr hl hres
      exact (hfm _ es).2 (h _ (reachable_map hinj hlen hcorr hr) ((linearE_iff ef ea es).1 hl)
        (fun ρ hρ => (hfm ρ es).1 (hres ρ hρ)))

end Core

/-! ## A generated theory's statement is a statement on lists

  With the theory's own DyLean traces (its `Fact` and `Action` types), under the facts about them
  that `#tamarin_disjointness` and D148's unfolding prove (`TraceDisjoint`, `AttackerExact`). -/

section Generated

variable [Bytes.Def] [Bytes.Has AppF]
variable [Bytes.Has Literal.BytesPart.Functor] [Bytes.Has Random.BytesPart.Functor]
variable {F A : Type} [DecidableEq F]
variable [ExecTrace.Def]
variable [ExecTrace.Has Network.TracePart.Exec] [ExecTrace.Has Random.TracePart.Exec]
variable [ExecTrace.Has (PersistentGlobalState.State.TracePart.Exec (LFact F))]
variable [ExecTrace.Has (ProtocolEvent.TracePart.Exec (RuleInstance A))]
variable [Trace.BaseAttackerKnows.Def] [Bytes.AttackerKnows.Def]
variable {sig : Signature} (hd : Tamarin.TraceDisjoint F A) (ha : AttackerExact sig)

include hd ha in
theorem reachableE_iff {rules : List (Tamarin.Rule F A)} {es : List (Tamarin.Entry F A)} :
    ReachableE rules es ↔ ReachableK sig rules es := by
  constructor
  · intro h
    induction h with
    | nil => exact .nil
    | rand es s _ ih => exact .rand es s ih
    | isend es m hk _ ih => exact .isend es m ((attackerKnows_buildE hd ha es m).1 hk) ih
    | rule es j σ hs hwf _ ih => exact .rule es j σ hs hwf ih
  · intro h
    induction h with
    | nil => exact .nil
    | rand es s _ ih => exact .rand es s ih
    | isend es m hk _ ih => exact .isend es m ((attackerKnows_buildE hd ha es m).2 hk) ih
    | rule es j σ hs hwf _ ih => exact .rule es j σ hs hwf ih

include hd in
theorem actionAt_buildE (es : List (Tamarin.Entry F A)) (i : Nat) (a : LAction A) :
    ActionAt (build es) i a ↔ ActionAtE es i a := by
  simp only [ActionAt, ActionAtE, Tamarin.eventLoggedAt_build hd]

include hd in
theorem actAtVia_build (ofSemantics? : DFact → Option A) (es : List (Tamarin.Entry F A)) :
    actAtVia ofSemantics? (build es) = actViaE ofSemantics? es := by
  funext i x
  cases x with
  | K m => exact propext (actionAt_buildE hd es i _)
  | user f =>
    show (match ofSemantics? f with | some a => ActionAt (build es) i (.user a) | none => False) =
      (match ofSemantics? f with | some a => ActionAtE es i (.user a) | none => False)
    cases ofSemantics? f with
    | none => rfl
    | some a => exact propext (actionAt_buildE hd es i _)

include hd in
theorem linear_buildE (es : List (Tamarin.Entry F A)) : Linear A (build es) ↔ LinearE es := by
  simp only [Linear, LinearE, Tamarin.eventLoggedAt_build hd]

include hd ha in
/-- **A generated lemma on lists.** A generated all-traces or exists-trace statement, whose
    restrictions and formula are those of the data through the decoder of its actions (the
    generated `deep_iff` theorems), is `HoldsE`. -/
theorem generated_iff (rules : List (Tamarin.Rule F A)) (ofSemantics? : DFact → Option A)
    (restrictions : List Formula) (L : Lemma) (R : ExecTrace → Prop)
    (hR : ∀ tr, R tr ↔ ∀ ρ ∈ restrictions, ρ.dsl sig (actAtVia ofSemantics? tr) (fun _ => dflt) (fun _ => 0))
    (body : ExecTrace → Prop)
    (hb : ∀ tr, body tr ↔ L.formula.dsl sig (actAtVia ofSemantics? tr) (fun _ => dflt) (fun _ => 0)) :
    (match L.traceQuantifier with
     | .existsTrace => ExistsTrace A (theoryTransition rules) R body
     | .allTraces => AllTraces A (theoryTransition rules) R body) ↔ HoldsE sig rules ofSemantics? restrictions L := by
  unfold HoldsE AllTraces ExistsTrace
  dsimp only
  simp only [hR, hb]
  cases L.traceQuantifier
  case existsTrace =>
    constructor
    · rintro ⟨tr, hr, hl, hres, hφ⟩
      obtain ⟨es, rfl, hes⟩ := Tamarin.build_of_reachable hd hr
      rw [actAtVia_build hd] at hres hφ
      exact ⟨es, (reachableE_iff hd ha).1 hes, (linear_buildE hd es).1 hl, hres, hφ⟩
    · rintro ⟨es, hr, hl, hres, hφ⟩
      refine ⟨build es, Tamarin.reachable_of_reachableE hd ((reachableE_iff hd ha).2 hr), (linear_buildE hd es).2 hl, ?_, ?_⟩
      · rw [actAtVia_build hd]; exact hres
      · rw [actAtVia_build hd]; exact hφ
  case allTraces =>
    constructor
    · intro h es hr hl hres
      have := h (build es) (Tamarin.reachable_of_reachableE hd ((reachableE_iff hd ha).2 hr)) ((linear_buildE hd es).2 hl)
      rw [actAtVia_build hd] at this
      exact this hres
    · intro h tr hr hl hres
      obtain ⟨es, rfl, hes⟩ := Tamarin.build_of_reachable hd hr
      rw [actAtVia_build hd] at hres ⊢
      exact h es ((reachableE_iff hd ha).1 hes) ((linear_buildE hd es).1 hl) hres

end Generated

end TamarinDyLean
