import TamarinDyLean.Cert.Construction
import TamarinDyLean.Correspondence.ToSemantics

/-! Replay the recipe as an ordinary execution, relate its visible actions
to the normal graph, and check the restrictions and lemma on that graph. -/
namespace Tamarin.Cert.NormalForm.Replay
open Tamarin.Semantics
set_option autoImplicit false

def visible (sig : Signature) (rows : List Event) : Trace FV PV sig.equations :=
  rows.map fun e f => e.isSend = true ∧ f = action sig e

def key (sig : Signature) (m : Msg FV PV) : GFact FV PV sig.equations :=
  kFactG (m.cls sig.equations)

def Run (T : Theory) (rows : List Event) :=
  ∃ seq : StepSequence FV PV T.sig.equations, ∃ fs : List (GFact FV PV T.sig.equations),
    ChainTo T.sig T.protocolAndDeductionRules Multiset.empty seq (Multiset.ofList fs) ∧
    (∀ p ∈ seq, ∀ n, p.1 ≠ freshInst n) ∧ traceOf seq = visible T.sig rows ∧
    ∀ e ∈ rows, e.isSend = false → key T.sig (val e.term) ∈ fs

variable {T : Theory} {past : List Event} {U : Unifier}

theorem extendRun
    (hs : SigCertB T.sig) (he : EqFacts FV PV T.sig) (hr : Run T past)
    (e : Event) (h : step T.sig U past e) : Run T (past ++ [e]) := by
  obtain ⟨seq, fs, ch, nf, ht, keys⟩ := hr
  have mem : ∀ t, known T.sig past t → key T.sig (val t) ∈ fs := by
    intro t ht
    obtain ⟨e, hp, hw⟩ := List.any_eq_true.mp ht
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hw
    have hcls := congrArg (Msg.cls T.sig.equations) (same hw.2)
    simp only [canon, cls_cn_sig] at hcls
    simpa only [key, hcls] using keys e hp hw.1
  suffices ∃ g : GroundRuleInstance FV PV T.sig.equations,
      IsGroundInstance T.sig (T.protocolAndDeductionRules ++ [freshRule]) g ∧
      (∀ f ∈ g.premises, f.persistent = true ∧ f ∈ fs) ∧ (∀ n, g ≠ freshInst n) ∧
      g.actions = (if e.isSend then [action T.sig e] else []) ∧
      (e.isSend = false → key T.sig (val e.term) ∈ g.conclusions) by
    obtain ⟨g, hg, hp, hn, ha, hc⟩ := this
    have hp' : g.premises.filter (fun f => !f.persistent) = [] :=
      List.filter_eq_nil_iff.mpr fun f hf => by simp [(hp f hf).1]
    have hstep := steps_of_perm _ g hg fs fs (by rw [hp']; exact .refl _) (fun f hf _ => (hp f hf).2)
    refine ⟨_, _, ch.append (.single hstep), ?_, ?_, ?_⟩
    · intro p hmem n
      rcases List.mem_append.mp hmem with hm | hm
      · exact nf p hm n
      · rw [List.mem_singleton.mp hm]; exact hn n
    · unfold traceOf at *
      unfold visible at *
      cases hsend : e.isSend <;> simp [ht, ha, hsend]
    · intro x hx hx'
      rcases List.mem_append.mp hx with hm | hm
      · exact List.mem_append_left _ (keys x hm hx')
      · have := List.mem_singleton.mp hm
        subst x
        exact List.mem_append_right _ (hc hx')
  obtain ⟨s, t⟩ := e
  cases s <;> simp only [step, Bool.and_eq_true, Bool.false_eq_true, ↓reduceIte] at h
  case true =>
    exact ⟨_, TamarinDyLean.in_inst T _ (valid hs he h.1).1,
      by simp only [List.mem_singleton]; rintro _ rfl; exact ⟨rfl, mem t h.2⟩,
      by simp [freshInst], rfl, by simp⟩
  have hb := (valid hs he h.1).1
  cases t <;> simp only [Bool.and_eq_true] at h
  case fresh n => cases n
  case var => exact False.elim (Bool.false_ne_true h.2.2)
  case pub s =>
    refine ⟨_, TamarinDyLean.pubK_inst T (PubConst.const s), by simp, ?_, rfl, ?_⟩
    · simp [freshInst, TamarinDyLean.kFact]
    · simp [val, Semantics.Term.inst_pub, key, kFactG, TamarinDyLean.kFact]
  case app f ts =>
    have hcan := h.2.2.1.1
    obtain ⟨fsym, hm, hpub⟩ := List.any_eq_true.mp (isPublic_of_canApply hcan)
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hpub
    obtain ⟨⟨rfl, har⟩, hpriv⟩ := hpub
    have hv : val (.app fsym.name ts) = .app fsym.name (ts.map val) := Semantics.Term.inst_app _ _ _
    rw [hv] at hb
    refine ⟨_, TamarinDyLean.appK_inst T fsym hm hpriv (not_destr_of_canApply hcan)
      (ts.map val) (by simp [har]) (built_app_args hb), ?_, ?_, rfl, ?_⟩
    · intro f hf
      obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hf
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hm
      exact ⟨rfl, mem u (List.all_eq_true.mp h.2.2.1.2 u hu)⟩
    · simp [freshInst, TamarinDyLean.kFact]
    · simp [hv, key, kFactG, TamarinDyLean.kFact]

theorem correspondence (sig : Signature) (rows : List Event) :
    Corr (visible sig rows) (annotated sig rows) id := by
  refine ⟨fun _ _ h => h, fun y => ⟨y, rfl⟩, ?_⟩
  intro q F hf
  apply exists_congr
  intro k
  simp only [id, idx, visible, annotated, List.length_map, Trace.at, List.getElem?_map]
  cases h : rows[k-1]? with
  | none => simp
  | some e =>
    cases hs : e.isSend
    · have hne : F ≠ action sig e := by
        intro he
        apply hf
        rw [he]
        simp [action, hs]
      simp [hne]
    · simp [hs]

/-- The same sequence must admit both the ordinary and graph interpretations. -/
def steps (sig : Signature) (U : Unifier) : List Event → List Event → Bool
  | _, [] => true
  | past, e :: es => step sig U past e && steps sig U (past ++ [e]) es

theorem replay (hs : SigCertB T.sig) (he : EqFacts FV PV T.sig)
    (hu : U.Sound FV PV T.sig) (pair : pairingOk T.sig)
    (V : List Semantics.Rule) {rows : List Event} (h : steps T.sig U [] rows) : Graph (T.withRules V) rows ∧ Run T rows := by
  have go : ∀ es past, steps T.sig U past es → Graph (T.withRules V) past → Run T past →
      Graph (T.withRules V) (past ++ es) ∧ Run T (past ++ es) := by
    intro es
    induction es with
    | nil => exact fun _ _ hg hr => by simpa using And.intro hg hr
    | cons e es ih =>
      intro past h hg hr
      simp only [steps, Bool.and_eq_true] at h
      simpa using ih _ h.2 (extendGraph (T := T.withRules V) hs he hu pair hg e h.1) (extendRun hs he hr e h.1)
  apply go rows [] h
  · refine ⟨⟨[], []⟩, ⟨aInv_empty _, ?_, ?_, OverwriteInv.empty _⟩, ?_, rfl⟩
    · simp [ShapeKUX, DGraph.kuConc]
    · simp [DGraph.UnionElem]
    · simp [Records, HasKU, DGraph.kuConc]
  · exact ⟨[], [], by simp [ChainTo, Multiset.ofList_nil], by simp, rfl, by simp⟩

/-- A bound time denotes a row, or the single class of all rationals outside the trace.
    An unbound time gives no information. -/
abbrev Env := TimepointVar → Option Nat

def RepresentsTime (n i : Nat) (q : Rat) :=
  ∀ j < n, q = ↑(j+1 : Nat) ↔ i = j

def Related (n : Nat) (env : Env) (θ : Valuation FV PV) :=
  ∀ x i, env x = some i → RepresentsTime n i (θ.time x)

def bind (env : Env) (x : TimepointVar) (i : Nat) : Env :=
  fun y => if y = x then some i else env y

theorem cover (n : Nat) (q : Rat) : ∃ i ∈ List.range (n+1), RepresentsTime n i q := by
  by_cases h : ∃ i < n, q = ↑(i+1 : Nat)
  · obtain ⟨i, hi, rfl⟩ := h
    exact ⟨i, List.mem_range.mpr (by omega), fun j _ => by simp only [Rat.natCast_inj, Nat.add_right_cancel_iff]⟩
  · exact ⟨n, List.mem_range.mpr (by omega), fun j hj =>
      iff_of_false (fun he => h ⟨j, hj, he⟩) (by omega)⟩

theorem point (n i : Nat) : RepresentsTime n i (↑(i+1 : Nat)) :=
  fun j _ => by simp only [Rat.natCast_inj, Nat.add_right_cancel_iff]

variable {sig : Signature} {U : Unifier} {rows : List Event} {env : Env}
  {θ : Valuation FV PV} {n i : Nat} {q : Rat}

theorem Related.bindTime (hr : Related n env θ) (x : TimepointVar) (hi : RepresentsTime n i q) :
    Related n (bind env x i) (θ.updTime x q) := by
  intro y j h
  by_cases hy : y = x
  · subst y
    simp [bind] at h
    subst j
    simpa [Valuation.updTime]
  · simp [bind, hy] at h
    simpa [Valuation.updTime, hy] using hr y j h

def proves (b : Bool) (P : Prop) := if b then P else ¬P

def compareTerms (sig : Signature) (U : Unifier) (s t : TheoryTerm) (b : Bool) :=
  good sig s && good sig t && (if b then Term.eqv (sigSyms sig) s t else apart U s t)

theorem comparison (hs : SigCertB sig) (he : EqFacts FV PV sig) (hu : U.Sound FV PV sig)
    {s t : TheoryTerm} {b : Bool} (h : compareTerms sig U s t b) :
    good sig s ∧ good sig t ∧ proves b ((val s).cls sig.equations = (val t).cls sig.equations) := by
  simp only [compareTerms, Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h⟩ := h
  refine ⟨h1, h2, ?_⟩
  cases b <;> simp only [proves, Bool.false_eq_true, ↓reduceIte] at *
  · intro hc
    obtain ⟨bs, is⟩ := valid hs he h1
    obtain ⟨bt, it⟩ := valid hs he h2
    exact diff hu h (cn_eq_of_eqE (sigAxioms sig) (he.uniqueNF_eqs _ _ bs bt is it (Msg.cls_eq_iff.mp hc)))
  · simpa only [canon, cls_cn_sig] using congrArg (Msg.cls sig.equations) (same h)

def matchesFact (sig : Signature) (U : Unifier) (fa : Fact TheoryTerm) (e : Event) (b : Bool) :=
  if fa.name = (if e.isSend then "K" else "KU") ∧ fa.persistent = false then
    match fa.args with
    | [s] => compareTerms sig U s e.term b
    | _ => !b
  else !b

theorem fact (hs : SigCertB sig) (he : EqFacts FV PV sig) (hu : U.Sound FV PV sig)
    {fa : Fact TheoryTerm} {e : Event} {b : Bool} (h : matchesFact sig U fa e b) :
    proves b (fa.inst sig.equations θ.msg = action sig e) := by
  simp only [matchesFact] at h
  simp only [Fact.inst, action, Fact.mk.injEq]
  by_cases hh : fa.name = (if e.isSend then "K" else "KU") ∧ fa.persistent = false
  · rw [ite_eq_left hh] at h
    simp only [hh.1, hh.2, true_and]
    split at h
    · rename_i s ha
      obtain ⟨hg, _, hp⟩ := comparison hs he hu h
      simpa only [ha, List.map_cons, List.map_nil, ground hg, List.cons.injEq, and_true] using hp
    · rename_i _ hn
      simp at h
      subst b
      simp only [proves, Bool.false_eq_true, ↓reduceIte]
      cases ha : fa.args with
      | nil => simp
      | cons a as => cases as <;> simp_all
  · rw [ite_eq_right hh] at h
    simp at h
    subst b
    exact fun hx => hh ⟨hx.1, hx.2.1⟩

theorem occurs {f : GFact FV PV sig.equations} (hi : RepresentsTime rows.length i q) :
    (annotated sig rows).actionOccursAt f q ↔ ∃ e, rows[i]? = some e ∧ f = action sig e := by
  constructor
  · rintro ⟨k, hq, ⟨hk, hl⟩, ht⟩
    cases k with
    | zero => omega
    | succ k =>
      simp only [annotated, List.length_map] at hl
      have hlt : k < rows.length := by omega
      obtain rfl := (hi k hlt).mp hq
      exact ⟨rows[i], List.getElem?_eq_getElem hlt, by
        simpa [Trace.at, annotated, List.getElem?_eq_getElem hlt] using ht⟩
  · rintro ⟨e, hg, rfl⟩
    have hlt : i < rows.length := (List.getElem?_eq_some_iff.mp hg).choose
    exact ⟨i+1, (hi i hlt).mpr rfl, by simp [idx, annotated]; omega, by simp [Trace.at, annotated, hg]⟩

def quantify (n : Nat) (all : Bool) (p : Nat → Bool) : Bool :=
  if all then (List.range (n+1)).all p else (List.range (n+1)).any p

def compareTime (n : Nat) (x y : Option Nat) (b : Bool) (p : Nat → Nat → Prop) [DecidableRel p] :=
  match x, y with
  | some i, some j => decide (i < n ∧ j < n ∧ (decide (p i j) = b))
  | _, _ => false

/-- Check the requested polarity. Short-circuiting lets a failed action guard
    settle a formula even when the order of off-trace times is unknown. -/
def eval (sig : Signature) (U : Unifier) (rows : List Event) (ρ : Env) (b : Bool) :
    Formula → Bool
  | .true => b
  | .false => !b
  | .action fa x =>
    match ρ x with
    | none => false
    | some i => match rows[i]? with
      | none => !b
      | some e => matchesFact sig U fa e b
  | .tless x y => compareTime rows.length (ρ x) (ρ y) b (· < ·)
  | .teq x y => compareTime rows.length (ρ x) (ρ y) b (· = ·)
  | .eq s t => compareTerms sig U s t b
  | .not p => eval sig U rows ρ (!b) p
  | .and p q => if b then eval sig U rows ρ b p && eval sig U rows ρ b q
                else eval sig U rows ρ b p || eval sig U rows ρ b q
  | .or p q => if b then eval sig U rows ρ b p || eval sig U rows ρ b q
               else eval sig U rows ρ b p && eval sig U rows ρ b q
  | .imp p q => if b then eval sig U rows ρ (!b) p || eval sig U rows ρ b q
                else eval sig U rows ρ (!b) p && eval sig U rows ρ b q
  | .iff p q => (eval sig U rows ρ true p && eval sig U rows ρ b q) ||
                 (eval sig U rows ρ false p && eval sig U rows ρ (!b) q)
  | .all (.time x) p => quantify rows.length b fun i => eval sig U rows (bind ρ x i) b p
  | .ex (.time x) p => quantify rows.length (!b) fun i => eval sig U rows (bind ρ x i) b p
  | _ => false

theorem eval_sound (hs : SigCertB sig) (he : EqFacts FV PV sig) (hu : U.Sound FV PV sig)
    {f : Formula} {b : Bool} (hr : Related rows.length env θ) (h : eval sig U rows env b f) :
    proves b (Sat sig (annotated sig rows) θ f) := by
  induction f generalizing θ env b with
  | action fa x =>
    rw [eval] at h
    split at h <;> try contradiction
    rename_i i hi
    rw [Sat, occurs (hr x i hi)]
    split at h
    · rename_i hn
      simp at h
      simp [proves, h, hn]
    · rename_i e he'
      simpa only [he', Option.some.injEq, exists_eq_left', exists_eq_left] using
        (fact (θ := θ) hs he hu h)
  | tless x y | teq x y =>
    simp only [eval, compareTime] at h
    split at h <;> try contradiction
    rename_i i j hi hj
    simp only [decide_eq_true_eq] at h
    rw [Sat, (hr x i hi i h.1).mpr rfl, (hr y j hj j h.2.1).mpr rfl]
    cases b <;> simp only [proves, Bool.false_eq_true, ↓reduceIte, Rat.natCast_inj, Rat.natCast_lt_natCast,
      Nat.add_right_cancel_iff, Nat.add_lt_add_iff_right] <;> simpa using h.2.2
  | eq s t =>
    obtain ⟨h1, h2, hp⟩ := comparison hs he hu (by simpa only [eval] using h :
      compareTerms sig U s t b)
    rw [Sat, ground h1, ground h2, ← Msg.cls_eq_iff]
    exact hp
  | all x f ih | ex x f ih =>
    cases x with
    | msg => simp [eval] at h
    | time x =>
      cases b <;> simp only [eval, quantify, Bool.not_true, Bool.not_false, Bool.false_eq_true,
        ↓reduceIte, List.all_eq_true, List.any_eq_true, proves, Sat] at h ⊢
      all_goals first
        | (obtain ⟨i, _, hi⟩ := h
           first
             | exact ⟨_, ih (hr.bindTime x (point _ i)) hi⟩
             | exact fun hall => ih (hr.bindTime x (point _ i)) hi (hall _))
        | (intro q
           obtain ⟨i, hi, hr'⟩ := cover rows.length q
           exact ih (hr.bindTime x hr') (h i hi))
        | (rintro ⟨q, hq⟩
           obtain ⟨i, hi, hr'⟩ := cover rows.length q
           exact ih (hr.bindTime x hr') (h i hi) hq)
  | and p q ip iq | or p q ip iq | imp p q ip iq | iff p q ip iq =>
    have p1 := @ip env θ true hr
    have p0 := @ip env θ false hr
    have q1 := @iq env θ true hr
    have q0 := @iq env θ false hr
    cases b <;> simp only [eval, proves, Sat, Bool.and_eq_true, Bool.or_eq_true, Bool.not_true,
      Bool.not_false, Bool.false_eq_true, ↓reduceIte] at p1 p0 q1 q0 h ⊢ <;> grind
  | not p ip =>
    rw [eval] at h
    have hh := ip hr h
    cases b <;> simp [proves, Sat] at hh ⊢ <;> grind
  | _ => cases b <;> simp [eval, proves, Sat] at h ⊢

def check (T : Theory) (U : Unifier) (rows : List Event) (L : Lemma) (b : Bool) :=
  steps T.sig U [] rows &&
  T.restrictions.all (eval T.sig U rows (fun _ => none) true) &&
  eval T.sig U rows (fun _ => none) b L.formula

/-- A positive certificate exhibits a representation. A negative certificate
    contradicts the universal claim with that very same representation. -/
theorem sound
    {T : Theory} {V : List Semantics.Rule} {U : Unifier} {L : Lemma} {b : Bool}
    {rows : List Event} (hs : SigCertB T.sig) (he : EqFacts FV PV T.sig)
    (hu : U.Sound FV PV T.sig) (pair : pairingOk T.sig)
    (hq : L.traceQuantifier = if b then .existsTrace else .allTraces)
    (h : check T U rows L b) :
    proves b (HoldsOnRestrictedAnnotations FV PV T V .std L) := by
  simp only [check, Bool.and_eq_true] at h
  obtain ⟨⟨dg, hi, _, ht⟩, seq, fs, ch, nf, htr, _⟩ :=
    replay (T := T) hs he hu pair V h.1.1
  change dg.trace T.sig.equations = annotated T.sig rows at ht
  have hn : dg.NormalMod .std (T.withRules V) := ⟨hi.normal, hi.union, hi.inv.noEdge⟩
  have hadm : T.Admits (annotated T.sig rows) :=
    fun f hf _ _ => eval_sound hs he hu (by simp [Related]) (List.all_eq_true.mp h.1.2 f hf)
  have hc := correspondence T.sig rows
  have hr : Represents T V .std (visible T.sig rows) dg :=
    ⟨hn, by rw [ht]; exact hadm, id, by rw [ht]; exact hc⟩
  have hx : T.bookRestrictions.IsAdmissibleTrace (visible T.sig rows) := by
    refine ⟨?_, fun f hf => (models_corr hc (List.mem_filter.mp hf).2).mpr
      (hadm _ (List.mem_filter.mp hf).1)⟩
    refine ⟨⟨Multiset.empty, seq⟩, ⟨rfl, ch.chain, ?_⟩, htr⟩
    intro i _ n hi _
    obtain ⟨p, hp, hn⟩ := Option.map_eq_some_iff.mp hi
    exact False.elim (nf p (List.mem_of_getElem? hp) n hn)
  have hl (θ : Valuation FV PV) := eval_sound (θ := θ) hs he hu (by simp [Related]) h.2
  rw [HoldsOnRestrictedAnnotations, hq]
  cases b
  · intro hall
    have hm := hall.2 _ hx dg hr ⟨atomVal 0, fun _ => 0⟩ (atomVal_respects 0)
    rw [ht] at hm
    exact hl _ hm
  · exact ⟨_, hx, dg, hr, by rw [ht]; exact fun θ _ => hl θ⟩

end Tamarin.Cert.NormalForm.Replay
