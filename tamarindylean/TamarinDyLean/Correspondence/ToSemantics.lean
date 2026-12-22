/-
  Proof of design document §15.5, item 3: from the DSL's traces to semantics executions.

  For every list of entries of `ReachableL` with `LinearL`, there is a semantics execution
  whose trace corresponds to it (`toSemantics`). The execution is built step by step:
  * the attacker's random value: a Fresh instance and `[Fr(~x)] --> [!K(~x)]`;
  * `isend m`: the deduction steps that derive `!K(m)`, then `[!K(x)] --[K(x)]-> [In(x)]`.
    Where the attacker takes an element of a sum, the deduction step is an instance of
    `[!K(f(x, y))] --> [!K(x)]`;
  * a rule step whose premises check: one Fresh instance per fresh value, the rule
    instance, and `[Out(x)] --> [!K(x)]` for each output;
  * a rule step whose premises do not check: nothing.

  The invariant: the semantics state consists of the facts of the live handles of the list
  (stored facts that no event consumed) and of `!K` facts, among which those of all sent
  messages. Fresh values are DyLean's random values, unrenamed.
-/
import TamarinDyLean.Correspondence.Formulas
import Tamarin.Semantics.Lemmas
import TamarinDyLean.Correspondence.Destructors

set_option linter.unusedSectionVars false

namespace TamarinDyLean
open Tamarin Tamarin.Semantics

open DY

section Defs

variable [Bytes.Def] [Bytes.Has AppF]
variable [Bytes.Has Literal.BytesPart.Functor] [Bytes.Has Random.BytesPart.Functor]

/-- The class of a value: of a message built from the signature with that value (any, if
    there is none). -/
noncomputable def clsOf (sig : Signature) (b : Bytes) : MsgE FV PV sig.equations :=
  open Classical in
  if h : ∃ m : M, m.Built sig ∧ mval sig m = b then h.choose.cls sig.equations
  else (Msg.cls sig.equations (.pub ByteArray.empty : M))

theorem clsOf_mval {sig : Signature} (hs : SigOK sig) {m : M} (hm : m.Built sig) :
    clsOf sig (mval sig m) = m.cls sig.equations := by
  have h : ∃ u : M, u.Built sig ∧ mval sig u = mval sig m := ⟨m, hm, rfl⟩
  simp only [clsOf, dif_pos h]
  have e : vl sig id h.choose = vl sig id m := by rw [vl_id, vl_id]; exact h.choose_spec.2
  exact (vl_eq_iff hs inj_id h.choose_spec.1 hm).1 e

/-- The semantics fact of a stored fact. -/
noncomputable def semanticsFact (sig : Signature) : LFact DFact → GFact FV PV sig.equations
  | .In m => ⟨"In", false, [clsOf sig m]⟩
  | .user f => ⟨f.name, f.persistent, f.args.map (clsOf sig)⟩

/-- `!K(c)`. -/
def kFact {sig : Signature} (c : MsgE FV PV sig.equations) : GFact FV PV sig.equations := ⟨"K", true, [c]⟩

/-- Handle `h` is consumed by an event of the list. -/
def Consumed (es : List Entry) (h : Nat) : Prop :=
  ∃ (i : Nat) (ri : RuleInstance DFact), es[i]? = some (.ev ri) ∧ h ∈ ri.linear

/-- Handle `h` holds a stored fact that no event consumed. -/
def Live (es : List Entry) (h : Nat) : Prop :=
  (∃ f, es[h]? = some (Entry.st f)) ∧ ¬ Consumed es h

/-- The live handles, in order. -/
noncomputable def liveHandles (es : List Entry) : List Nat :=
  open Classical in (List.range es.length).filter (fun h => decide (Live es h))

/-- The semantics fact stored at a handle. -/
noncomputable def factAt (sig : Signature) (es : List Entry) (h : Nat) : Option (GFact FV PV sig.equations) :=
  (es[h]?.bind Entry.st?).map (semanticsFact sig)

/-- The semantics facts of the live handles. -/
noncomputable def liveFacts (sig : Signature) (es : List Entry) : List (GFact FV PV sig.equations) :=
  (liveHandles es).filterMap (factAt sig es)

theorem mem_liveHandles {es : List Entry} {h : Nat} : h ∈ liveHandles es ↔ Live es h := by
  classical
  simp only [liveHandles, List.mem_filter, List.mem_range, decide_eq_true_eq]
  constructor
  · exact fun h => h.2
  · intro hl
    refine ⟨?_, hl⟩
    obtain ⟨f, hf⟩ := hl.1
    exact (List.getElem?_eq_some_iff.1 hf).1

theorem nodup_liveHandles (es : List Entry) : (liveHandles es).Nodup := by
  classical
  exact List.nodup_range.filter _

end Defs

/-! ## Live handles after appending entries -/

section Live

variable [Bytes.Def] [Bytes.Has AppF]
variable [Bytes.Has Literal.BytesPart.Functor] [Bytes.Has Random.BytesPart.Functor]

/-- Handle `h` is consumed by an event of `new`. -/
def ConsumedBy (new : List Entry) (h : Nat) : Prop :=
  ∃ (j : Nat) (ri : RuleInstance DFact), new[j]? = some (.ev ri) ∧ h ∈ ri.linear

/-- The events of a list consume only earlier handles. -/
def ConsumesEarlier (es : List Entry) : Prop :=
  ∀ (i : Nat) (ri : RuleInstance DFact), es[i]? = some (.ev ri) → ∀ h ∈ ri.linear, h < i

theorem consumed_append {es new : List Entry} {h : Nat} :
    Consumed (es ++ new) h ↔ Consumed es h ∨ ConsumedBy new h := by
  constructor
  · rintro ⟨i, ri, hi, hh⟩
    rcases Nat.lt_or_ge i es.length with hl | hl
    · rw [List.getElem?_append_left hl] at hi; exact .inl ⟨i, ri, hi, hh⟩
    · rw [List.getElem?_append_right hl] at hi; exact .inr ⟨_, ri, hi, hh⟩
  · rintro (⟨i, ri, hi, hh⟩ | ⟨j, ri, hj, hh⟩)
    · exact ⟨i, ri, by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 hi).1]; exact hi, hh⟩
    · exact ⟨es.length + j, ri, by rw [List.getElem?_append_right (by omega)]; simpa using hj, hh⟩

theorem not_consumed_of_ge {es : List Entry} (hce : ConsumesEarlier es) {h : Nat} (hh : es.length ≤ h) :
    ¬ Consumed es h := by
  rintro ⟨i, ri, hi, hm⟩
  have := hce i ri hi h hm
  have := (List.getElem?_eq_some_iff.1 hi).1
  omega

/-- The live handles after appending entries whose events consume only old handles. -/
theorem liveHandles_append (es new : List Entry) (hce : ConsumesEarlier es)
    (hnew : ∀ h, ConsumedBy new h → h < es.length) :
    liveHandles (es ++ new) =
      (liveHandles es).filter (fun h => open Classical in decide (¬ ConsumedBy new h)) ++
      ((List.range new.length).filter (fun j => open Classical in decide (∃ f, new[j]? = some (Entry.st f)))).map
        (es.length + ·) := by
  classical
  simp only [liveHandles, List.length_append, List.range_add, List.filter_append, List.filter_filter]
  congr 1
  · apply List.filter_congr
    intro h hh
    have hlt : h < es.length := List.mem_range.1 hh
    apply Bool.eq_iff_iff.2
    simp only [Bool.and_eq_true, decide_eq_true_iff]
    simp only [Live, consumed_append, List.getElem?_append_left hlt, not_or]
    exact ⟨fun h => ⟨h.2.2, h.1, h.2.1⟩, fun h => ⟨h.2.1, h.2.2, h.1⟩⟩
  · rw [List.filter_map]
    congr 1
    apply List.filter_congr
    intro j hj
    apply Bool.eq_iff_iff.2
    simp only [Function.comp, decide_eq_true_iff]
    simp only [Live, consumed_append, List.getElem?_append_right (Nat.le_add_right _ _),
      Nat.add_sub_cancel_left, not_or]
    constructor
    · rintro ⟨hf, -, -⟩; exact hf
    · intro hf
      refine ⟨hf, not_consumed_of_ge hce (Nat.le_add_right _ _), fun hc => ?_⟩
      have := hnew _ hc; omega

/-- The stored fact at an old handle does not change. -/
theorem factAt_append_left (sig : Signature) {es : List Entry} (new : List Entry) {h : Nat}
    (hh : h < es.length) : factAt sig (es ++ new) h = factAt sig es h := by
  simp [factAt, List.getElem?_append_left hh]

theorem factAt_append_right (sig : Signature) (es new : List Entry) (j : Nat) :
    factAt sig (es ++ new) (es.length + j) = factAt sig new j := by
  simp [factAt, List.getElem?_append_right (Nat.le_add_right _ _)]

/-- Splitting a list of handles into a nodup sublist and the rest, up to permutation. -/
theorem perm_split {H C : List Nat} (hH : H.Nodup) (hC : C.Nodup) (hsub : ∀ h ∈ C, h ∈ H) :
    H.Perm (C ++ H.filter (fun h => !C.contains h)) := by
  have hmem : ∀ h, h ∈ H.filter (fun h => !C.contains h) ↔ h ∈ H ∧ h ∉ C := by
    intro h; simp [List.mem_filter]
  apply (List.perm_ext_iff_of_nodup hH ?_).2
  · intro h
    rw [List.mem_append, hmem]
    constructor
    · intro hh
      by_cases hc : h ∈ C
      · exact .inl hc
      · exact .inr ⟨hh, hc⟩
    · rintro (hc | ⟨hh, -⟩)
      · exact hsub h hc
      · exact hh
  · refine List.nodup_append.2 ⟨hC, hH.filter _, ?_⟩
    intro a ha b hb hab
    subst hab
    exact ((hmem a).1 hb).2 ha

end Live

/-! ## The invariant -/

section Inv

variable [Bytes.Def] [Bytes.Has AppF]
variable [Bytes.Has Literal.BytesPart.Functor] [Bytes.Has Random.BytesPart.Functor]

open Tamarin.Semantics.Theory in
/-- The actions of a theory: those of its rules, restrictions and lemmas. -/
def _root_.Tamarin.Semantics.Theory.actionFacts (T : Theory) : List (Fact TheoryTerm) :=
  T.rules.flatMap (·.actions) ++ (T.restrictions ++ T.lemmas.map (·.formula)).flatMap Formula.actions

open Tamarin.Semantics.Theory in
/-- The multiplicity of an action name in the theory: whether some action with that name
    is persistent (the fragment asks that all agree). -/
def _root_.Tamarin.Semantics.Theory.actMult (T : Theory) (n : String) : Bool :=
  T.actionFacts.any (fun a => a.name == n && a.persistent)

abbrev BStep (T : Theory) := GroundRuleInstance FV PV T.sig.equations × State FV PV T.sig.equations

/-- Stored facts that a linear premise may consume. -/
def _root_.Tamarin.LFact.linear : LFact DFact → Bool
  | .In _ => true
  | .user u => !u.persistent

/-- The invariant of the simulation, for a list of entries `es`, the steps `seq` of a semantics
    execution, the `!K` facts `Ks` in its state, and the positions `pos` of the events. -/
structure InvA (T : Theory) (es : List Entry) (seq : List (BStep T)) (Ks : List (GFact FV PV T.sig.equations))
    (pos : Nat → Nat) : Prop where
  chain : ChainTo T.sig T.protocolAndDeductionRules Multiset.empty seq (Multiset.ofList (liveFacts T.sig es ++ Ks))
  e3 : freshValuesUnique seq
  fresh : ∀ n, FreshOf seq n → ∃ t s, n = Msg.cls T.sig.equations (.fresh (freshName t s) : M) ∧ t < es.length
  ks : ∀ f ∈ Ks, ∃ c, f = kFact c
  sent : ∀ (i : Nat) (m : Bytes), es[i]? = some (.net m) →
    (∃ u, mval T.sig u = m ∧ u.Built T.sig) ∧ kFact (clsOf T.sig m) ∈ Ks
  corr : CorrAt T.sig id es (traceOf seq) pos
  ce : ConsumesEarlier es
  linFacts : ∀ (i : Nat) (ri : RuleInstance DFact), es[i]? = some (.ev ri) → ∀ h ∈ ri.linear,
    ∃ f, es[h]? = some (.st f) ∧ f.linear = true

/-- Appending entries that are not events, and semantics steps without actions, keeps the
    correspondence. -/
theorem CorrAt.extend_quiet {sig : Signature} {ν : FV → FV} {es new : List Entry}
    {seq ext : List (GroundRuleInstance FV PV sig.equations × State FV PV sig.equations)} {pos : Nat → Nat}
    (hc : CorrAt sig ν es (traceOf seq) pos)
    (hnew : ∀ (j : Nat) (ri : RuleInstance DFact), new[j]? ≠ some (.ev ri))
    (hext : ∀ p ∈ ext, p.1.actions = []) :
    CorrAt sig ν (es ++ new) (traceOf (seq ++ ext)) pos := by
  have hev : ∀ i, IsEv (es ++ new) i ↔ IsEv es i := by
    intro i
    simp only [IsEv]
    rcases Nat.lt_or_ge i es.length with h | h
    · rw [List.getElem?_append_left h]
    · rw [List.getElem?_append_right h]
      constructor
      · rintro ⟨ri, hri⟩; exact absurd hri (hnew _ ri)
      · rintro ⟨ri, hri⟩; exact absurd (List.getElem?_eq_some_iff.1 hri).1 (by omega)
  have hevi : ∀ (i : Nat) (ri : RuleInstance DFact), (es ++ new)[i]? = some (Entry.ev ri) → es[i]? = some (Entry.ev ri) := by
    intro i ri hri
    rcases Nat.lt_or_ge i es.length with h | h
    · rwa [List.getElem?_append_left h] at hri
    · rw [List.getElem?_append_right h] at hri; exact absurd hri (hnew _ ri)
  have hidx : ∀ i, IsEv es i → 1 ≤ pos i ∧ pos i ≤ (traceOf seq).length := fun i hi => hc.idx i hi
  have hat : ∀ i, IsEv es i → (traceOf (seq ++ ext)).at (pos i) = (traceOf seq).at (pos i) := by
    intro i hi
    rw [traceOf_append]
    exact Trace.at_append_left _ _ (hidx i hi).1 (hidx i hi).2
  refine ⟨fun i j hi hj => hc.mono i j ((hev i).1 hi) ((hev j).1 hj), fun i hi => ?_, ?_, ?_, ?_, ?_⟩
  · have := hidx i ((hev i).1 hi)
    exact ⟨this.1, by rw [traceOf_append, List.length_append]; omega⟩
  · intro i ri hri f
    have hri' := hevi i ri hri
    rw [hat i ⟨ri, hri'⟩]
    exact hc.acts i ri hri' f
  · intro i ri hri a ha
    exact hc.total i ri (hevi i ri hri) a ha
  · intro k f hk hat'
    rw [traceOf_append] at hat' hk
    rcases Nat.lt_or_ge (traceOf seq).length k with hlt | hge
    · rw [Trace.at_append_right _ _ hlt, traceOf_length] at hat'
      simp only [Semantics.Trace.at, traceOf, List.getElem?_map] at hat'
      cases he : ext[k - seq.length - 1]? with
      | none => simp [he] at hat'
      | some p =>
        simp only [he, Option.map_some, Option.getD_some] at hat'
        rw [hext p (List.mem_of_getElem? he)] at hat'
        simp at hat'
    · rw [Trace.at_append_left _ _ hk.1 hge] at hat'
      obtain ⟨i, hi, hpos⟩ := hc.onto k f ⟨hk.1, hge⟩ hat'
      exact ⟨i, (hev i).2 hi, hpos⟩
  · intro i ri hri u hu
    exact hc.plain i ri (hevi i ri hri) u hu

end Inv

/-! ## Semantics steps of the message deduction rules -/

section MD

/-- A substitution that maps each sort to one value. -/
def sortSubst (fr : FV) (p : PV) (m : M) : GSubst FV PV := fun x =>
  match x.sort with
  | .fresh => .fresh fr
  | .pub => .pub p
  | .nat => .app "%1" []
  | .msg => m

theorem sortSubst_sorts {sig : Signature} (fr : FV) (p : PV) {m : M} (hm : m.Built sig) :
    (sortSubst fr p m).RespectsSorts sig := by
  intro x
  cases h : x.sort <;> simp [InDomain, sortSubst, h, hm, Msg.IsNat.one]

theorem mdRules_mem (T : Theory) {ru : Rule} (h : ru ∈ messageDeductionRules T.sig) : ru ∈ T.protocolAndDeductionRules ++ [freshRule] := by
  simp [Theory.protocolAndDeductionRules, h]

theorem freshK_inst (T : Theory) (n : FV) :
    IsGroundInstance T.sig (T.protocolAndDeductionRules ++ [freshRule])
      ({ premises := [⟨"Fr", false, [Msg.cls T.sig.equations (.fresh n : M)]⟩], actions := [],
         conclusions := [kFact (Msg.cls T.sig.equations (.fresh n : M))] } : GroundRuleInstance FV PV T.sig.equations) :=
  ⟨freshKRule, mdRules_mem T (by simp [messageDeductionRules]), sortSubst n ByteArray.empty (.fresh n),
    sortSubst_sorts _ _ (.fresh _), by simp [freshKRule, Rule.inst, Fact.inst, Term.inst_var, sortSubst, kFact]⟩

theorem out_inst (T : Theory) (m : M) (hm : m.Built T.sig) :
    IsGroundInstance T.sig (T.protocolAndDeductionRules ++ [freshRule])
      ({ premises := [⟨"Out", false, [m.cls T.sig.equations]⟩], actions := [], conclusions := [kFact (m.cls T.sig.equations)] } :
        GroundRuleInstance FV PV T.sig.equations) :=
  ⟨outRule, mdRules_mem T (by simp [messageDeductionRules]), sortSubst 0 ByteArray.empty m,
    sortSubst_sorts _ _ hm, by simp [outRule, Rule.inst, Fact.inst, Term.inst_var, sortSubst, kFact, deductionVarX]⟩

theorem in_inst (T : Theory) (m : M) (hm : m.Built T.sig) :
    IsGroundInstance T.sig (T.protocolAndDeductionRules ++ [freshRule])
      ({ premises := [kFact (m.cls T.sig.equations)], actions := [⟨"K", false, [m.cls T.sig.equations]⟩],
         conclusions := [⟨"In", false, [m.cls T.sig.equations]⟩] } : GroundRuleInstance FV PV T.sig.equations) :=
  ⟨inRule, mdRules_mem T (by simp [messageDeductionRules]), sortSubst 0 ByteArray.empty m,
    sortSubst_sorts _ _ hm, by simp [inRule, Rule.inst, Fact.inst, Term.inst_var, sortSubst, kFact, deductionVarX]⟩

theorem pubK_inst (T : Theory) (l : PV) :
    IsGroundInstance T.sig (T.protocolAndDeductionRules ++ [freshRule])
      ({ premises := [], actions := [], conclusions := [kFact (Msg.cls T.sig.equations (.pub l : M))] } : GroundRuleInstance FV PV T.sig.equations) :=
  ⟨pubKRule, mdRules_mem T (by simp [messageDeductionRules]), sortSubst 0 l (.pub l),
    sortSubst_sorts _ _ (.pub _), by simp [pubKRule, Rule.inst, Fact.inst, Term.inst_var, sortSubst, kFact]⟩

/-- An instance of `[ ]-->[ !K(%x) ]`: the adversary knows the number `m`. -/
theorem natK_inst (T : Theory) (hnat : T.sig.nat = true) {m : M} (hm : m.IsNat) :
    IsGroundInstance T.sig (T.protocolAndDeductionRules ++ [freshRule])
      ({ premises := [], actions := [], conclusions := [kFact (m.cls T.sig.equations)] } : GroundRuleInstance FV PV T.sig.equations) := by
  let θ : GSubst FV PV := fun x => match x.sort with
    | .fresh => .fresh 0
    | .nat => m
    | _ => .pub ByteArray.empty
  refine ⟨natKRule, mdRules_mem T (by simp [messageDeductionRules, hnat]), θ, ?_,
    by simp [natKRule, Rule.inst, Fact.inst, Term.inst_var, θ, kFact]⟩
  intro x
  cases h : x.sort <;> simp [θ, h, InDomain, hm, Msg.Built.pub]

/-- The rule `[ !K(f(x, y)) ]-->[ !K(x) ]` is a deduction rule of the signature for every
    symbol `f` whose sums the adversary can take apart. -/
theorem elemKRule_mem {sig : Signature} {f : String} (hf : sig.hasElem f = true) :
    elemKRule f ∈ messageDeductionRules sig := by
  simp only [Signature.hasElem, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, List.any_eq_true] at hf
  simp only [messageDeductionRules, List.mem_append, List.mem_map, List.mem_filter]
  rcases hf with ⟨hms, rfl⟩ | ⟨s, hs, rfl, hel⟩
  · exact .inl (.inl (.inr (by simp [hms, unionKRule])))
  · exact .inl (.inr ⟨s, ⟨hs, hel⟩, rfl⟩)

/-- An instance of `[ !K(f(x, y)) ]-->[ !K(x) ]`, the rule that takes an element of a sum. -/
theorem elem_inst (T : Theory) {f : String} (hf : T.sig.hasElem f = true) (a b : M) (ha : a.Built T.sig)
    (hb : b.Built T.sig) :
    IsGroundInstance T.sig (T.protocolAndDeductionRules ++ [freshRule])
      ({ premises := [kFact (Msg.cls T.sig.equations (.app f [a, b] : M))], actions := [],
         conclusions := [kFact (a.cls T.sig.equations)] } : GroundRuleInstance FV PV T.sig.equations) := by
  let θ : GSubst FV PV := fun v =>
    if v = ⟨"y", .msg⟩ then b else sortSubst 0 ByteArray.empty a v
  have hsorts : θ.RespectsSorts T.sig := by
    intro x
    by_cases h : x = ⟨"y", .msg⟩
    · subst x; simpa [θ, InDomain] using hb
    · simp only [θ, if_neg h]; exact sortSubst_sorts _ _ ha x
  exact ⟨elemKRule f, mdRules_mem T (elemKRule_mem hf), θ, hsorts, by
    simp [elemKRule, Rule.inst, Fact.inst, Term.inst_var, Term.inst_app, θ, sortSubst, kFact, deductionVarX, deductionVarY]⟩

end MD

/-! ## Steps without events: the attacker's random values and failed rule steps -/

section Quiet

variable [Bytes.Def] [Bytes.Has AppF]
variable [Bytes.Has Literal.BytesPart.Functor] [Bytes.Has Random.BytesPart.Functor]

/-- Entries that are neither events nor stored facts. -/
def Quiet (new : List Entry) : Prop :=
  (∀ (j : Nat) (ri : RuleInstance DFact), new[j]? ≠ some (.ev ri)) ∧
  (∀ (j : Nat) (f : LFact DFact), new[j]? ≠ some (.st f))

theorem liveHandles_quiet {es new : List Entry} (hce : ConsumesEarlier es) (hq : Quiet new) :
    liveHandles (es ++ new) = liveHandles es := by
  classical
  have hnc : ∀ h, ¬ ConsumedBy new h := fun h ⟨j, ri, hj, _⟩ => hq.1 j ri hj
  rw [liveHandles_append es new hce (fun h hc => absurd hc (hnc h))]
  have h1 : (liveHandles es).filter (fun h => decide (¬ ConsumedBy new h)) = liveHandles es := by
    apply List.filter_eq_self.2
    intro h _; simp [hnc h]
  have h2 : (List.range new.length).filter (fun j => decide (∃ f, new[j]? = some (Entry.st f))) = [] := by
    apply List.filter_eq_nil_iff.2
    intro j _; simp only [decide_eq_true_eq, not_exists]; exact fun f => hq.2 j f
  rw [h1, h2]; simp

theorem filterMap_congr_mem {α β : Type} {f g : α → Option β} : ∀ {l : List α},
    (∀ x ∈ l, f x = g x) → l.filterMap f = l.filterMap g
  | [], _ => rfl
  | x :: l, h => by
    simp only [List.filterMap_cons, h x (by simp), filterMap_congr_mem (l := l) (fun y hy => h y (by simp [hy]))]

theorem liveFacts_quiet (sig : Signature) {es new : List Entry} (hce : ConsumesEarlier es) (hq : Quiet new) :
    liveFacts sig (es ++ new) = liveFacts sig es := by
  simp only [liveFacts, liveHandles_quiet hce hq]
  apply filterMap_congr_mem
  intro h hh
  have := (mem_liveHandles.1 hh).1
  obtain ⟨f, hf⟩ := this
  exact factAt_append_left sig new (List.getElem?_eq_some_iff.1 hf).1

theorem ce_quiet {es new : List Entry} (hce : ConsumesEarlier es) (hq : Quiet new) :
    ConsumesEarlier (es ++ new) := by
  intro i ri hi h hh
  rcases Nat.lt_or_ge i es.length with hl | hl
  · rw [List.getElem?_append_left hl] at hi; exact hce i ri hi h hh
  · rw [List.getElem?_append_right hl] at hi; exact absurd hi (hq.1 _ ri)

theorem fresh_cls_inj {sig : Signature} (hs : SigOK sig) {a b : FV}
    (h : Msg.cls sig.equations (.fresh a : M) = Msg.cls sig.equations (.fresh b : M)) : a = b := by
  have := hs.respects inj_id h
  simp only [vl_fresh] at this
  exact fv_inj this



variable {T : Theory} (hs : SigOK T.sig)
include hs

/-- Old entries of a list with appended entries. -/
theorem getElem?_old {es new : List Entry} {i : Nat} (h : i < es.length) : (es ++ new)[i]? = es[i]? :=
  List.getElem?_append_left h

/-- A failed rule step: its fresh values only. -/
theorem InvA.quiet {es : List Entry} {seq : List (BStep T)} {Ks : List (GFact FV PV T.sig.equations)}
    {pos : Nat → Nat} (h : InvA T es seq Ks pos) (new : List Entry) (hq : Quiet new)
    (hnet : ∀ (j : Nat) (m : Bytes), new[j]? ≠ some (.net m)) :
    InvA T (es ++ new) seq Ks pos := by
  refine ⟨?_, h.e3, ?_, h.ks, ?_, ?_, ce_quiet h.ce hq, ?_⟩
  · rw [liveFacts_quiet T.sig h.ce hq]; exact h.chain
  · intro n hn
    obtain ⟨t, s, hn, ht⟩ := h.fresh n hn
    exact ⟨t, s, hn, by simp; omega⟩
  · intro i m hi
    rcases Nat.lt_or_ge i es.length with hl | hl
    · rw [getElem?_old hs hl] at hi; exact h.sent i m hi
    · rw [List.getElem?_append_right hl] at hi; exact absurd hi (hnet _ m)
  · simpa using h.corr.extend_quiet (ext := []) hq.1 (by simp)
  · intro i ri hi hh hm
    rcases Nat.lt_or_ge i es.length with hl | hl
    · rw [getElem?_old hs hl] at hi
      obtain ⟨f, hf, hlin⟩ := h.linFacts i ri hi hh hm
      exact ⟨f, by rw [getElem?_old hs (List.getElem?_eq_some_iff.1 hf).1]; exact hf, hlin⟩
    · rw [List.getElem?_append_right hl] at hi; exact absurd hi (hq.1 _ ri)

/-- The attacker's random value of size `sz`: a Fresh instance and `[Fr(~x)] --> [!K(~x)]`. -/
theorem InvA.rand {es : List Entry} {seq : List (BStep T)} {Ks : List (GFact FV PV T.sig.equations)}
    {pos : Nat → Nat} (h : InvA T es seq Ks pos) (sz : Nat) :
    ∃ seq' Ks', InvA T (es ++ [.rnd sz, .net (freshValue es.length sz)]) (seq ++ seq') (Ks ++ Ks') pos := by
  let n : M := .fresh (freshName es.length sz)
  let L := liveFacts T.sig es ++ Ks
  let frF : GFact FV PV T.sig.equations := ⟨"Fr", false, [n.cls T.sig.equations]⟩
  let g1 : GroundRuleInstance FV PV T.sig.equations := freshInst (n.cls T.sig.equations)
  let g2 : GroundRuleInstance FV PV T.sig.equations := { premises := [frF], actions := [], conclusions := [kFact (n.cls T.sig.equations)] }
  have hq : Quiet [Entry.rnd sz, .net (freshValue es.length sz)] := by
    constructor <;> intro j x hj <;> match j with | 0 | 1 | _ + 2 => simp at hj
  have s1 : Steps T.sig T.protocolAndDeductionRules (Multiset.ofList L) g1 (Multiset.ofList (L ++ [frF])) :=
    steps_fresh' T.protocolAndDeductionRules n ⟨_, rfl⟩ L
  have s2 : Steps T.sig T.protocolAndDeductionRules (Multiset.ofList (L ++ [frF])) g2 (Multiset.ofList (L ++ [kFact (n.cls T.sig.equations)])) :=
    steps_of_perm T.protocolAndDeductionRules g2 (freshK_inst T _) L (L ++ [frF]) (by simp [g2, frF])
      (by simp [g2, frF])
  refine ⟨[(g1, Multiset.ofList (L ++ [frF])), (g2, Multiset.ofList (L ++ [kFact (n.cls T.sig.equations)]))],
    [kFact (n.cls T.sig.equations)], ?_, ?_, ?_, ?_, ?_, ?_, ce_quiet h.ce hq, ?_⟩
  · rw [liveFacts_quiet T.sig h.ce hq, ← List.append_assoc]
    exact h.chain.append ⟨s1, s2, rfl⟩
  · refine freshValuesUnique.append h.e3 ?_ ?_
    · intro i j m hi hj
      match i, j with
      | 0, 0 | 1, 1 => rfl
      | 1, _ | _, 1 => simp [g2, freshInst] at hi hj
      | i + 2, _ | _, j + 2 => simp at hi hj
    · intro m hold hnew
      obtain ⟨t, s, hm, ht⟩ := h.fresh m hold
      obtain ⟨k, hk⟩ := hnew
      match k with
      | 0 =>
        simp only [List.getElem?_cons_zero, Option.map_some, Option.some.injEq, g1] at hk
        have := congrArg (fun g => g.conclusions) hk
        simp [freshInst] at this
        rw [hm] at this
        have := fresh_cls_inj hs this
        simp [n] at this; omega
      | 1 => simp [g2, freshInst] at hk
      | k + 2 => simp at hk
  · intro m hm
    rcases FreshOf.append hm with hold | ⟨k, hk⟩
    · obtain ⟨t, s, hm, ht⟩ := h.fresh m hold
      exact ⟨t, s, hm, by simp; omega⟩
    · match k with
      | 0 =>
        simp only [List.getElem?_cons_zero, Option.map_some, Option.some.injEq, g1] at hk
        have := congrArg (fun g => g.conclusions) hk
        simp [freshInst] at this
        exact ⟨es.length, sz, this.symm, by simp⟩
      | 1 => simp [g2, freshInst] at hk
      | k + 2 => simp at hk
  · intro f hf
    rcases List.mem_append.1 hf with hf | hf
    · exact h.ks f hf
    · simp at hf; exact ⟨_, hf⟩
  · intro i m hi
    rcases Nat.lt_or_ge i es.length with hl | hl
    · rw [getElem?_old hs hl] at hi
      obtain ⟨himg, hk⟩ := h.sent i m hi
      exact ⟨himg, List.mem_append_left _ hk⟩
    · rw [List.getElem?_append_right hl] at hi
      match hk : i - es.length with
      | 0 => rw [hk] at hi; simp at hi
      | 1 =>
        rw [hk] at hi
        simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
          Entry.net.injEq] at hi
        subst hi
        refine ⟨⟨n, by simp [n, mval_fresh, fv], .fresh _⟩, List.mem_append_right _ ?_⟩
        have : freshValue es.length sz = mval T.sig n := by simp [n, mval_fresh, fv]
        rw [this, clsOf_mval hs (.fresh _)]; simp [n]
      | k + 2 => rw [hk] at hi; simp at hi
  · exact h.corr.extend_quiet hq.1 (by simp [g1, g2, freshInst])
  · intro i ri hi hh hm
    rcases Nat.lt_or_ge i es.length with hl | hl
    · rw [getElem?_old hs hl] at hi
      obtain ⟨f, hf, hlin⟩ := h.linFacts i ri hi hh hm
      exact ⟨f, by rw [getElem?_old hs (List.getElem?_eq_some_iff.1 hf).1]; exact hf, hlin⟩
    · rw [List.getElem?_append_right hl] at hi; exact absurd hi (hq.1 _ ri)

end Quiet

/-! ## Appending one event -/

section OneEvent

variable [Bytes.Def] [Bytes.Has AppF]
variable [Bytes.Has Literal.BytesPart.Functor] [Bytes.Has Random.BytesPart.Functor]

/-- Appending entries with one event at `j₀`, and semantics steps whose only actions are those of
    the step at `k₀`, which correspond to the event's. -/
theorem CorrAt.extend_event {sig : Signature} {ν : FV → FV} {es new : List Entry}
    {seq ext : List (GroundRuleInstance FV PV sig.equations × State FV PV sig.equations)} {pos : Nat → Nat}
    (hc : CorrAt sig ν es (traceOf seq) pos) (j₀ : Nat) (ri₀ : RuleInstance DFact)
    (hj₀ : new[j₀]? = some (.ev ri₀))
    (hnew : ∀ (j : Nat) (ri : RuleInstance DFact), j ≠ j₀ → new[j]? ≠ some (.ev ri))
    (k₀ : Nat) (hk₀ : k₀ < ext.length)
    (hext : ∀ k (hk : k < ext.length), k ≠ k₀ → ext[k].1.actions = [])
    (hacts : ∀ f, f ∈ (ext[k₀]'hk₀).1.actions ↔ ∃ a ∈ ri₀.actions, ActRel sig ν a f)
    (htotal : ∀ a ∈ ri₀.actions, ∃ f, ActRel sig ν a f)
    (hplain : ∀ (u : DFact), LAction.user u ∈ ri₀.actions → u.name ≠ "K") :
    CorrAt sig ν (es ++ new) (traceOf (seq ++ ext))
      (fun i => if i = es.length + j₀ then seq.length + k₀ + 1 else pos i) := by
  have hj₀lt : j₀ < new.length := (List.getElem?_eq_some_iff.1 hj₀).1
  have hidx : ∀ i, IsEv es i → 1 ≤ pos i ∧ pos i ≤ seq.length := fun i hi => by
    have := hc.idx i hi; simp only [Semantics.idx, traceOf_length] at this; exact this
  have hlenT : (traceOf (seq ++ ext)).length = seq.length + ext.length := by
    simp [traceOf_length]
  -- events of the extended list
  have hev : ∀ (i : Nat) (ri : RuleInstance DFact), (es ++ new)[i]? = some (.ev ri) →
      (i < es.length ∧ es[i]? = some (.ev ri)) ∨ (i = es.length + j₀ ∧ ri = ri₀) := by
    intro i ri hi
    rcases Nat.lt_or_ge i es.length with h | h
    · exact .inl ⟨h, by rwa [List.getElem?_append_left h] at hi⟩
    · rw [List.getElem?_append_right h] at hi
      by_cases hj : i - es.length = j₀
      · rw [hj, hj₀] at hi; cases hi; exact .inr ⟨by omega, rfl⟩
      · exact absurd hi (hnew _ ri hj)
  have hnewEv : (es ++ new)[es.length + j₀]? = some (.ev ri₀) := by
    rw [List.getElem?_append_right (by omega)]; simpa using hj₀
  have hIsEv : ∀ i, IsEv (es ++ new) i → (i < es.length ∧ IsEv es i) ∨ i = es.length + j₀ := by
    rintro i ⟨ri, hri⟩
    rcases hev i ri hri with ⟨h, h'⟩ | ⟨h, -⟩
    · exact .inl ⟨h, ri, h'⟩
    · exact .inr h
  have hat_old : ∀ i, IsEv es i → (traceOf (seq ++ ext)).at (pos i) = (traceOf seq).at (pos i) := by
    intro i hi
    rw [traceOf_append]
    exact Trace.at_append_left _ _ (hidx i hi).1 (by rw [traceOf_length]; exact (hidx i hi).2)
  have hat_new : ∀ f, (traceOf (seq ++ ext)).at (seq.length + k₀ + 1) f ↔ f ∈ (ext[k₀]'hk₀).1.actions := by
    intro f
    rw [traceOf_append, Trace.at_append_right _ _ (by rw [traceOf_length]; omega), traceOf_length]
    rw [traceOf_at ext (by omega) (by omega)]
    simp only [show seq.length + k₀ + 1 - seq.length - 1 = k₀ by omega]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j hi hj hij
    rcases hIsEv i hi with ⟨hil, hi'⟩ | rfl <;> rcases hIsEv j hj with ⟨hjl, hj'⟩ | rfl
    · simp only [show i ≠ es.length + j₀ by omega, show j ≠ es.length + j₀ by omega, ↓reduceIte]
      exact hc.mono i j hi' hj' hij
    · simp only [show i ≠ es.length + j₀ by omega, ↓reduceIte]
      have := hidx i hi'; omega
    · omega
    · omega
  · intro i hi
    rcases hIsEv i hi with ⟨hil, hi'⟩ | rfl
    · simp only [show i ≠ es.length + j₀ by omega, ↓reduceIte, Semantics.idx, hlenT]
      have := hidx i hi'; omega
    · simp only [↓reduceIte, Semantics.idx, hlenT]; omega
  · intro i ri hri f
    rcases hev i ri hri with ⟨hil, hri'⟩ | ⟨rfl, rfl⟩
    · simp only [show i ≠ es.length + j₀ by omega, ↓reduceIte]
      rw [hat_old i ⟨ri, hri'⟩]
      exact hc.acts i ri hri' f
    · simp only [↓reduceIte]
      rw [hat_new]
      exact hacts f
  · intro i ri hri a ha
    rcases hev i ri hri with ⟨hil, hri'⟩ | ⟨rfl, rfl⟩
    · exact hc.total i ri hri' a ha
    · exact htotal a ha
  · intro k f hk hat
    rw [traceOf_append] at hat
    rcases Nat.lt_or_ge seq.length k with hlt | hge
    · rw [Trace.at_append_right _ _ (by rw [traceOf_length]; exact hlt), traceOf_length] at hat
      simp only [Semantics.Trace.at, traceOf, List.getElem?_map] at hat
      by_cases hkk : k - seq.length - 1 = k₀
      · exact ⟨es.length + j₀, ⟨ri₀, hnewEv⟩, by simp; omega⟩
      · cases he : ext[k - seq.length - 1]? with
        | none => simp [he] at hat
        | some p =>
          simp only [he, Option.map_some, Option.getD_some] at hat
          obtain ⟨hlt', hp⟩ := List.getElem?_eq_some_iff.1 he
          rw [← hp, hext _ hlt' hkk] at hat
          simp at hat
    · rw [Trace.at_append_left _ _ hk.1 (by rw [traceOf_length]; exact hge)] at hat
      obtain ⟨i, hi, hpos⟩ := hc.onto k f ⟨hk.1, by rw [traceOf_length]; exact hge⟩ hat
      refine ⟨i, ?_, ?_⟩
      · obtain ⟨ri, hri⟩ := hi
        exact ⟨ri, by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 hri).1]; exact hri⟩
      · have : i ≠ es.length + j₀ := by
          obtain ⟨ri, hri⟩ := hi; have := (List.getElem?_eq_some_iff.1 hri).1; omega
        simp only [this, ↓reduceIte]; exact hpos
  · intro i ri hri u hu
    rcases hev i ri hri with ⟨hil, hri'⟩ | ⟨rfl, rfl⟩
    · exact hc.plain i ri hri' u hu
    · exact hplain u hu

end OneEvent

/-! ## The attacker's derivations as deduction steps -/

section Derive

theorem mdXi_inj {i j : Nat} (h : deductionArgVar i = deductionArgVar j) : i = j := by
  simp only [deductionArgVar, Var.mk.injEq, and_true] at h
  have h' : toString (i + 1) = toString (j + 1) := (String.append_right_inj _).1 h
  have := Nat.repr_injective h'
  omega

theorem appK_inst (T : Theory) (fs : FunSym) (hfs : fs ∈ T.sig.funs) (hpriv : fs.priv = false)
    (hnd : T.sig.destructors.contains fs.name = false)
    (ms : List M) (hlen : ms.length = fs.arity) (hms : ∀ m ∈ ms, m.Built T.sig) :
    IsGroundInstance T.sig (T.protocolAndDeductionRules ++ [freshRule])
      ({ premises := ms.map (fun m => kFact (m.cls T.sig.equations)), actions := [],
         conclusions := [kFact (Msg.cls T.sig.equations (.app fs.name ms : M))] } : GroundRuleInstance FV PV T.sig.equations) := by
  classical
  let θ : GSubst FV PV := fun v =>
    if h : ∃ i, i < ms.length ∧ v = deductionArgVar i then ms[h.choose]'h.choose_spec.1
    else sortSubst 0 ByteArray.empty (.pub ByteArray.empty) v
  have hθ : ∀ i (hi : i < ms.length), θ (deductionArgVar i) = ms[i] := by
    intro i hi
    have h : ∃ k, k < ms.length ∧ deductionArgVar i = deductionArgVar k := ⟨i, hi, rfl⟩
    simp only [θ, dif_pos h]
    have := mdXi_inj h.choose_spec.2
    simp only [← this]
  have hsorts : θ.RespectsSorts T.sig := by
    intro x
    by_cases h : ∃ i, i < ms.length ∧ x = deductionArgVar i
    · obtain ⟨i, hi, rfl⟩ := h
      rw [hθ i hi]; exact hms _ (List.getElem_mem _)
    · simp only [θ, dif_neg h]; exact sortSubst_sorts _ _ (.pub _) x
  have hmem : appKRule fs ∈ messageDeductionRules T.sig := by
    simp only [messageDeductionRules, List.mem_append, List.mem_map, List.mem_filter]
    exact .inl (.inl (.inl (.inl (.inr ⟨fs, ⟨hfs, by rw [hpriv, hnd]; rfl⟩, rfl⟩))))
  refine ⟨appKRule fs, mdRules_mem T hmem, θ, hsorts, ?_⟩
  have hxs : ((List.range fs.arity).map (fun i => (Term.var (deductionArgVar i)))).map (Term.inst θ) = ms := by
    apply List.ext_getElem (by simp [hlen])
    intro i h1 h2
    simp [Term.inst_var, hθ i h2]
  have hl : ((appKRule fs).inst T.sig.equations θ).premises = ms.map (fun m => kFact (m.cls T.sig.equations)) := by
    simp only [appKRule, Rule.inst, List.map_map]
    apply List.ext_getElem (by simp [hlen])
    intro i h1 h2
    have hi : i < ms.length := by simpa using h2
    simp [Fact.inst, Term.inst_var, kFact, hθ i hi]
  have hr : ((appKRule fs).inst T.sig.equations θ).conclusions = [kFact (Msg.cls T.sig.equations (.app fs.name ms : M))] := by
    simp only [appKRule, Rule.inst, List.map_cons, List.map_nil, Fact.inst, kFact, List.cons.injEq,
      and_true, Fact.mk.injEq, true_and]
    simp only [Term.inst_app]
    rw [hxs]
  have ha : ((appKRule fs).inst T.sig.equations θ).actions = [] := by simp [appKRule, Rule.inst]
  cases hg : (appKRule fs).inst T.sig.equations θ
  rw [hg] at hl hr ha
  simp only at hl hr ha
  rw [hl, hr, ha]

variable [Bytes.Def] [Bytes.Has AppF]
variable [Bytes.Has Literal.BytesPart.Functor] [Bytes.Has Random.BytesPart.Functor]

/-- **A destructor that the DSL's attacker applies is a deconstruction step of the semantics**
    (D238). The DSL applies a destructor `f` to values where an equation `f(p1, …, pn) = r`
    rewrites at the root; the semantics applies the deconstruction rule of that equation
    (`destKRules`): the messages are instances of `p1, …, pn` modulo `E` (`SigOK.destr_match`).
    The derived message is `f` applied to the messages, which is the instance of `r`
    modulo `E`. -/
theorem destK_inst (T : Theory) (hs : SigOK T.sig) {f : String}
    (hdf : T.sig.destructors.contains f = true) {us : List M} (hus : ∀ u ∈ us, u.Built T.sig)
    (hpub : T.sig.isPublic f us.length = true)
    (hred : T.sig.reduces f (us.map (mval T.sig)) = true) :
    ∃ w : M, w.Built T.sig ∧ mval T.sig w = Tamarin.app T.sig f (us.map (mval T.sig)) ∧
      IsGroundInstance T.sig (T.protocolAndDeductionRules ++ [freshRule])
        ({ premises := us.map (fun u => kFact (u.cls T.sig.equations)), actions := [],
           conclusions := [kFact (w.cls T.sig.equations)] } : GroundRuleInstance FV PV T.sig.equations) := by
  classical
  -- the equation, and the substitution that makes the messages instances of its arguments
  obtain ⟨e, he, ps, hl, θ', hθ'b, hcls⟩ := hs.destr_match hdf hus hred
  have hlen : ps.length = us.length := by
    have := congrArg List.length hcls; simpa using this
  let θ : GSubst FV PV := fun v =>
    if h : ∃ n, v = equationVar n then θ' h.choose
    else sortSubst 0 ByteArray.empty (.pub ByteArray.empty) v
  have hθ : ∀ n, θ (equationVar n) = θ' n := by
    intro n
    have h : ∃ k, equationVar n = equationVar k := ⟨n, rfl⟩
    simp only [θ, dif_pos h]
    rw [← eqVar_inj h.choose_spec]
  have hsorts : θ.RespectsSorts T.sig := by
    intro x
    by_cases h : ∃ n, x = equationVar n
    · obtain ⟨n, rfl⟩ := h; rw [hθ]; exact hθ'b n
    · simp only [θ, dif_neg h]; exact sortSubst_sorts _ _ (.pub _) x
  have hinst : ∀ p : EquationTerm, p.term.inst θ = p.inst θ' := by
    intro p; rw [EquationTerm.term_inst]; congr 1; funext n; exact hθ n
  have hmem : destKRule f ps e.rhs ∈ messageDeductionRules T.sig := by
    simp only [messageDeductionRules, List.mem_append]
    refine .inl (.inl (.inl (.inr (List.mem_filterMap.2 ⟨e, he, ?_⟩))))
    have hdf' : f ∈ T.sig.destructors := by simpa using hdf
    simp [hl, hdf', hlen, hpub]
  -- the derived message: `f` applied to the messages
  let w : M := .app f us
  have hsym : T.sig.hasSym f us.length = true := by
    simp only [Signature.isPublic, Signature.hasSym, List.any_eq_true, Bool.and_eq_true] at hpub ⊢
    obtain ⟨fs, hfs, ⟨h1, h2⟩, -⟩ := hpub
    exact ⟨fs, hfs, h1, h2⟩
  have hwb : w.Built T.sig := .app f us hsym hus
  refine ⟨w, hwb, mval_app hs.natsyms hsym, destKRule f ps e.rhs, mdRules_mem T hmem, θ, hsorts, ?_⟩
  have hl' : ((destKRule f ps e.rhs).inst T.sig.equations θ).premises =
      us.map (fun u => kFact (u.cls T.sig.equations)) := by
    have e1 : ((destKRule f ps e.rhs).inst T.sig.equations θ).premises =
        (ps.map (fun p => (p.inst θ').cls T.sig.equations)).map kFact := by
      simp only [destKRule, Rule.inst, List.map_map]
      apply List.map_congr_left
      intro p _
      simp [Fact.inst, kFact, hinst p]
    rw [e1, hcls, List.map_map]; rfl
  have hr' : ((destKRule f ps e.rhs).inst T.sig.equations θ).conclusions = [kFact (w.cls T.sig.equations)] := by
    simp only [destKRule, Rule.inst, List.map_cons, List.map_nil, Fact.inst, kFact, List.cons.injEq,
      and_true, Fact.mk.injEq, true_and]
    rw [hinst]
    have heq := hs.rule_eq (Signature.stated_sub he) θ'
    rw [hl, EquationTerm.inst_app] at heq
    have hcong : Msg.cls T.sig.equations (.app f (ps.map (fun p => p.inst θ')) : M) =
        w.cls T.sig.equations := by
      have := cls_app_congr (E := T.sig.equations) f [] (ps.map (fun p => p.inst θ')) us
        (by rw [List.map_map]; exact hcls)
      simpa using this
    exact (Quotient.sound heq).symm.trans hcong
  have ha' : ((destKRule f ps e.rhs).inst T.sig.equations θ).actions = [] := by simp [destKRule, Rule.inst]
  cases hg : (destKRule f ps e.rhs).inst T.sig.equations θ
  rw [hg] at hl' hr' ha'
  simp only at hl' hr' ha'
  rw [hl', hr', ha']

end Derive

/-! ## `isend`: deduction steps, then `In` -/

section Isend

variable [Bytes.Def] [Bytes.Has AppF]
variable [Bytes.Has Literal.BytesPart.Functor] [Bytes.Has Random.BytesPart.Functor]
theorem exists_mvals {sig : Signature} : ∀ l : List Bytes, (∀ x ∈ l, ∃ u : M, mval sig u = x ∧ u.Built sig) →
    ∃ us : List M, us.map (mval sig) = l ∧ ∀ u ∈ us, u.Built sig
  | [], _ => ⟨[], rfl, by simp⟩
  | x :: l, h => by
    obtain ⟨u, hu, hub⟩ := h x (by simp)
    obtain ⟨us, hus, hb⟩ := exists_mvals l (fun y hy => h y (by simp [hy]))
    refine ⟨u :: us, by simp [hu, hus], ?_⟩
    intro w hw
    rcases List.mem_cons.1 hw with rfl | hw
    · exact hub
    · exact hb w hw


variable {T : Theory} (hs : SigOK T.sig)
include hs

/-- A step that only adds `!K(c)`. -/
theorem InvA.addK {es : List Entry} {seq : List (BStep T)} {Ks : List (GFact FV PV T.sig.equations)}
    {pos : Nat → Nat} (h : InvA T es seq Ks pos) (g : GroundRuleInstance FV PV T.sig.equations)
    (hg : IsGroundInstance T.sig (T.protocolAndDeductionRules ++ [freshRule]) g) (hl : ∀ f ∈ g.premises, f.persistent = true)
    (hpers : ∀ f ∈ g.premises, f ∈ liveFacts T.sig es ++ Ks) (ha : g.actions = []) (c : MsgE FV PV T.sig.equations)
    (hr : g.conclusions = [kFact c]) (hfr : g.premises ≠ [] ∨ g.conclusions.length ≠ 1 ∨ ∀ n, g ≠ freshInst n) :
    InvA T es (seq ++ [(g, Multiset.ofList (liveFacts T.sig es ++ Ks ++ [kFact c]))]) (Ks ++ [kFact c]) pos := by
  have hnf : ∀ n, g ≠ freshInst n := by
    intro n hn
    rcases hfr with h1 | h1 | h1
    · rw [hn] at h1; simp [freshInst] at h1
    · rw [hn] at h1; simp [freshInst] at h1
    · exact h1 n hn
  have hfl : g.premises.filter (fun f => !f.persistent) = [] := by
    apply List.filter_eq_nil_iff.2; intro f hf; simp [hl f hf]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, h.ce, h.linFacts⟩
  · rw [← List.append_assoc]
    refine h.chain.append (ChainTo.single ?_)
    have := steps_of_perm T.protocolAndDeductionRules g hg (liveFacts T.sig es ++ Ks) (liveFacts T.sig es ++ Ks)
      (by rw [hfl]; exact List.Perm.refl _) (fun f hf _ => hpers f hf)
    rwa [hr] at this
  · refine freshValuesUnique.append h.e3 ?_ ?_
    · intro i j n hi hj
      match i, j with
      | 0, 0 => rfl
      | 0, _ + 1 | _ + 1, _ => simp at hi hj
    · intro n _ ⟨k, hk⟩
      match k with
      | 0 => simp at hk; exact hnf n hk
      | k + 1 => simp at hk
  · intro n hn
    rcases FreshOf.append hn with hold | ⟨k, hk⟩
    · exact h.fresh n hold
    · match k with
      | 0 => simp at hk; exact absurd hk (hnf n)
      | k + 1 => simp at hk
  · intro f hf
    rcases List.mem_append.1 hf with hf | hf
    · exact h.ks f hf
    · simp at hf; exact ⟨c, hf⟩
  · intro i m hi
    obtain ⟨himg, hk⟩ := h.sent i m hi
    exact ⟨himg, List.mem_append_left _ hk⟩
  · simpa using h.corr.extend_quiet (new := []) (ext := [(g, _)]) (by simp) (by simp [ha])

/-- An element of a known sum: `[ !K(f(x, y)) ]-->[ !K(x) ]`. If the derivations of a value
    `b` are deduction steps, and `b` is a sum of a symbol `f` whose sums the adversary can
    take apart, the derivations of an element `x` of `b` are deduction steps too. -/
theorem InvA.derive_elem {es : List Entry} {f : String} (hf : T.sig.hasElem f = true) {b x : Bytes}
    {args : List Bytes} (hv : b.view? AppF = some ⟨f, args⟩) (hx : x ∈ args)
    (ih : ∀ (seq : List (BStep T)) (Ks : List (GFact FV PV T.sig.equations)) (pos : Nat → Nat),
      InvA T es seq Ks pos → (∃ u, mval T.sig u = b ∧ u.Built T.sig) ∧
        ∃ seq' Ks', InvA T es (seq ++ seq') (Ks ++ Ks') pos ∧ kFact (clsOf T.sig b) ∈ Ks ++ Ks') :
    ∀ (seq : List (BStep T)) (Ks : List (GFact FV PV T.sig.equations)) (pos : Nat → Nat),
    InvA T es seq Ks pos → (∃ u, mval T.sig u = x ∧ u.Built T.sig) ∧
      ∃ seq' Ks', InvA T es (seq ++ seq') (Ks ++ Ks') pos ∧ kFact (clsOf T.sig x) ∈ Ks ++ Ks' := by
  intro seq Ks pos h
  obtain ⟨⟨u, hu, hub⟩, seq1, Ks1, h1, hk1⟩ := ih seq Ks pos h
  rw [← hu] at hv
  obtain ⟨w, y, hwb, hyb, hwx, hcls⟩ := (hs.elem hf).elem hub hv hx
  have hk1' : kFact (Msg.cls T.sig.equations (.app f [w, y] : M)) ∈ Ks ++ Ks1 := by
    rw [hcls, ← clsOf_mval hs hub, hu]; exact hk1
  have h2 := h1.addK hs _ (elem_inst T hf w y hwb hyb) (by simp [kFact])
    (by
      intro g hg
      simp only [List.mem_singleton] at hg; subst hg
      exact List.mem_append_right _ hk1')
    rfl _ rfl (.inl (by simp))
  refine ⟨⟨w, hwx, hwb⟩, seq1 ++ _, Ks1 ++ _, by simpa [List.append_assoc] using h2, ?_⟩
  rw [← hwx, clsOf_mval hs hwb]; simp

/-- **The attacker's derivations.** What the attacker knows is the value of a message, and
    deduction steps add its `!K` fact. -/
theorem InvA.derive {es : List Entry} {b : Bytes} (hk : KnowsL T.sig es b) :
    ∀ (seq : List (BStep T)) (Ks : List (GFact FV PV T.sig.equations)) (pos : Nat → Nat),
    InvA T es seq Ks pos → (∃ u, mval T.sig u = b ∧ u.Built T.sig) ∧
      ∃ seq' Ks', InvA T es (seq ++ seq') (Ks ++ Ks') pos ∧ kFact (clsOf T.sig b) ∈ Ks ++ Ks' := by
  induction hk with
  | sent hi =>
    intro seq Ks pos h
    obtain ⟨himg, hK⟩ := h.sent _ _ hi
    exact ⟨himg, [], [], by simpa using h, by simpa using hK⟩
  | lit l =>
    intro seq Ks pos h
    -- a literal is the value of a public constant or, in a theory with numbers, of a number
    obtain ⟨u, hu, hub, hg⟩ : ∃ u : M, mval T.sig u = Literal.literalToBytes l ∧ u.Built T.sig ∧
        IsGroundInstance T.sig (T.protocolAndDeductionRules ++ [freshRule])
          ({ premises := [], actions := [], conclusions := [kFact (u.cls T.sig.equations)] } : GroundRuleInstance FV PV T.sig.equations) := by
      cases hnat : T.sig.nat with
      | false => exact ⟨.pub l, by rw [mval_pub, pvOf_of_not_nat hnat]; rfl, .pub _, pubK_inst T l⟩
      | true =>
        cases hl : isNat (Literal.literalToBytes l : Bytes) with
        | true =>
          obtain ⟨m, hm, hmn⟩ := exists_mval_of_isNat hnat hl
          exact ⟨m, hm, .nat _ hnat hmn, natK_inst T hnat hmn⟩
        | false =>
          have hq : isNumLit l = false := by rw [← isNat_literal]; exact hl
          exact ⟨.pub (decLit l), by rw [mval_pub, pvOf_of_nat hnat, encLit_decLit hq]; rfl, .pub _,
            pubK_inst T (decLit l)⟩
    refine ⟨⟨u, hu, hub⟩, _, _, h.addK hs _ hg (by simp) (by simp) rfl _ rfl
      (.inr (.inr fun n hn => by simp [freshInst, kFact] at hn)), ?_⟩
    rw [← hu, clsOf_mval hs hub]; simp
  | app f args hpub _ ih =>
    intro seq Ks pos h
    -- derive every argument, one after the other
    have hall : ∀ xs : List Bytes, (∀ x ∈ xs, x ∈ args) →
        ∀ (seq : List (BStep T)) (Ks : List (GFact FV PV T.sig.equations)), InvA T es seq Ks pos →
        (∀ x ∈ xs, ∃ u, mval T.sig u = x ∧ u.Built T.sig) ∧ ∃ seq' Ks', InvA T es (seq ++ seq') (Ks ++ Ks') pos ∧
          ∀ x ∈ xs, kFact (clsOf T.sig x) ∈ Ks ++ Ks' := by
      intro xs
      induction xs with
      | nil => intro _ seq Ks h; exact ⟨by simp, [], [], by simpa using h, by simp⟩
      | cons x xs ihx =>
        intro hsub seq Ks h
        obtain ⟨himg, seq1, Ks1, h1, hk1⟩ := ih x (hsub x (by simp)) seq Ks pos h
        obtain ⟨himgs, seq2, Ks2, h2, hk2⟩ := ihx (fun y hy => hsub y (by simp [hy])) _ _ h1
        refine ⟨?_, seq1 ++ seq2, Ks1 ++ Ks2, by simpa [List.append_assoc] using h2, ?_⟩
        · intro y hy; rcases List.mem_cons.1 hy with rfl | hy
          · exact himg
          · exact himgs y hy
        · intro y hy
          rcases List.mem_cons.1 hy with rfl | hy
          · simp only [← List.append_assoc]; exact List.mem_append_left _ hk1
          · simpa [List.append_assoc] using hk2 y hy
    obtain ⟨himgs, seq1, Ks1, h1, hk1⟩ := hall args (fun _ h => h) seq Ks h
    obtain ⟨us, hus, husb⟩ := exists_mvals args himgs
    -- the arguments' `!K` facts are in the state
    have hpers : ∀ fa ∈ us.map (fun u => kFact (u.cls T.sig.equations)), fa ∈ liveFacts T.sig es ++ (Ks ++ Ks1) := by
      intro fa hfa
      simp only [List.mem_map] at hfa
      obtain ⟨u, hu, rfl⟩ := hfa
      have hx : mval T.sig u ∈ args := by rw [← hus]; exact List.mem_map_of_mem hu
      have := hk1 _ hx
      rw [clsOf_mval hs (husb u hu)] at this
      exact List.mem_append_right _ this
    cases hdf : T.sig.destructors.contains f with
    | true =>
      -- a destructor: the deconstruction rule of the equation that rewrites (D238)
      have hred : T.sig.reduces f args = true := by
        simp only [Signature.canApply, hdf, Bool.not_true, Bool.false_or, Bool.and_eq_true] at hpub
        exact hpub.2
      have hpub' := Signature.isPublic_of_canApply hpub
      rw [← hus] at hpub' hred
      obtain ⟨w, hwb, hwv, hg⟩ := destK_inst T hs hdf husb (by simpa using hpub') hred
      have h2 := h1.addK hs _ hg (by simp [kFact]) hpers rfl _ rfl
        (.inr (.inr fun n hn => by simp [freshInst, kFact] at hn))
      have hval : Tamarin.app T.sig f args = mval T.sig w := by rw [hwv, hus]
      refine ⟨⟨w, hval.symm, hwb⟩, seq1 ++ _, Ks1 ++ _, by simpa [List.append_assoc] using h2, ?_⟩
      rw [hval, clsOf_mval hs hwb]; simp
    | false =>
    obtain ⟨fs, hfs, hfsp⟩ := List.any_eq_true.1 (Signature.isPublic_of_canApply hpub)
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hfsp
    obtain ⟨⟨hname, harity⟩, hpriv⟩ := hfsp
    have hlen : us.length = fs.arity := by rw [harity, ← hus]; simp
    have hsym : T.sig.hasSym fs.name us.length = true := by
      simp only [Signature.hasSym, List.any_eq_true, Bool.and_eq_true, beq_iff_eq]
      exact ⟨fs, hfs, rfl, hlen.symm⟩
    have hval : Tamarin.app T.sig f args = mval T.sig (.app fs.name us) := by
      rw [mval_app hs.natsyms hsym, hus, hname]
    have hcls : ∀ x ∈ args, ∃ u ∈ us, clsOf T.sig x = u.cls T.sig.equations := by
      intro x hx
      rw [← hus] at hx
      obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hx
      exact ⟨u, hu, clsOf_mval hs (husb u hu)⟩
    have h2 := h1.addK hs _ (appK_inst T fs hfs hpriv (by rw [hname]; exact hdf) us hlen husb) (by simp [kFact])
      (by
        intro f hf
        simp only [List.mem_map] at hf
        obtain ⟨u, hu, rfl⟩ := hf
        have hx : mval T.sig u ∈ args := by rw [← hus]; exact List.mem_map_of_mem hu
        have := hk1 _ hx
        rw [clsOf_mval hs (husb u hu)] at this
        exact List.mem_append_right _ this)
      rfl _ rfl (.inr (.inr fun n hn => by simp [freshInst, kFact] at hn))
    have hb : Msg.Built T.sig (.app fs.name us : M) := .app _ _ hsym husb
    refine ⟨⟨_, hval.symm, hb⟩, seq1 ++ _, Ks1 ++ _, by simpa [List.append_assoc] using h2, ?_⟩
    rw [hval, clsOf_mval hs hb]; simp
  | elem hms _ hv hx ih =>
    exact InvA.derive_elem hs (by simp [Signature.hasElem, hms]) hv hx ih
  | @acElem s _ _ _ hsac hel _ hv hx ih =>
    refine InvA.derive_elem hs ?_ hv hx ih
    simp only [Signature.hasElem, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, beq_iff_eq]
    exact .inr ⟨s, hsac, rfl, hel⟩

/-- `isend m`: the deduction steps for `m`, then `[!K(x)] --[K(x)]-> [In(x)]`. -/
theorem InvA.isend {es : List Entry} {seq : List (BStep T)} {Ks : List (GFact FV PV T.sig.equations)}
    {pos : Nat → Nat} (h : InvA T es seq Ks pos) (m : Bytes) (hk : KnowsL T.sig es m) :
    ∃ seq' Ks' pos', InvA T (es ++ [.ev (isendInst m), .st (.In m)]) (seq ++ seq') (Ks ++ Ks') pos' := by
  classical
  obtain ⟨⟨u, hu, hub⟩, seq1, Ks1, h1, hk1⟩ := InvA.derive hs hk seq Ks pos h
  have hc : clsOf T.sig m = u.cls T.sig.equations := by rw [← hu]; exact clsOf_mval hs hub
  rw [hc] at hk1
  let c := u.cls T.sig.equations
  let gin : GroundRuleInstance FV PV T.sig.equations :=
    { premises := [kFact c], actions := [⟨"K", false, [c]⟩], conclusions := [⟨"In", false, [c]⟩] }
  let L1 := liveFacts T.sig es ++ (Ks ++ Ks1)
  have hstep : Steps T.sig T.protocolAndDeductionRules (Multiset.ofList L1) gin (Multiset.ofList (L1 ++ [⟨"In", false, [c]⟩])) :=
    steps_of_perm T.protocolAndDeductionRules gin (in_inst T u hub) L1 L1 (by simp [gin, kFact])
      (by intro f hf _; simp [gin] at hf; subst hf; exact List.mem_append_right _ hk1)
  let new : List Entry := [.ev (isendInst m), .st (.In m)]
  -- the live handles gain the stored `In(m)`
  have hlive : liveFacts T.sig (es ++ new) = liveFacts T.sig es ++ [⟨"In", false, [c]⟩] := by
    have hnc : ∀ h, ¬ ConsumedBy new h := by
      rintro h ⟨j, ri, hj, hm⟩
      match j with
      | 0 => simp [new] at hj; subst hj; simp [isendInst] at hm
      | 1 => simp [new] at hj
      | j + 2 => simp [new] at hj
    rw [liveFacts, liveHandles_append es new h1.ce (fun h hcb => absurd hcb (hnc h))]
    have e1 : (liveHandles es).filter (fun h => decide (¬ ConsumedBy new h)) = liveHandles es :=
      List.filter_eq_self.2 (fun h _ => by simp [hnc h])
    have e2 : ((List.range new.length).filter (fun j => decide (∃ f, new[j]? = some (Entry.st f)))) = [1] := by
      simp [new, List.range_succ]
    rw [e1, e2, List.filterMap_append]
    congr 1
    · apply filterMap_congr_mem
      intro h hh
      obtain ⟨f, hf⟩ := (mem_liveHandles.1 hh).1
      exact factAt_append_left _ new (List.getElem?_eq_some_iff.1 hf).1
    · simp only [List.map_cons, List.map_nil, List.filterMap_cons, List.filterMap_nil]
      rw [factAt_append_right]
      simp [factAt, new, Entry.st?, semanticsFact, hc, c]
  let S2 := Multiset.ofList (liveFacts T.sig es ++ [⟨"In", false, [c]⟩] ++ (Ks ++ Ks1))
  have hS2 : Multiset.ofList (L1 ++ [⟨"In", false, [c]⟩]) = S2 := by
    apply Multiset.ofList_perm
    simp only [L1, List.append_assoc]
    exact List.Perm.append_left _ (by rw [← List.append_assoc]; exact List.perm_append_comm)
  refine ⟨seq1 ++ [(gin, S2)], Ks1,
    fun i => if i = es.length + 0 then (seq ++ seq1).length + 0 + 1 else pos i, ?_, ?_, ?_, h1.ks, ?_, ?_, ?_, ?_⟩
  · rw [hlive, ← List.append_assoc seq]
    exact h1.chain.append (ChainTo.single (hS2 ▸ hstep))
  · rw [← List.append_assoc]
    refine freshValuesUnique.append h1.e3 ?_ ?_
    · intro i j n hi hj
      match i, j with
      | 0, 0 => rfl
      | 0, _ + 1 | _ + 1, _ => simp at hi hj
    · intro n _ ⟨k, hk⟩
      match k with
      | 0 => simp [gin, freshInst, kFact] at hk
      | k + 1 => simp at hk
  · intro n hn
    rw [← List.append_assoc] at hn
    rcases FreshOf.append hn with hold | ⟨k, hk⟩
    · obtain ⟨t, s, hn, ht⟩ := h1.fresh n hold
      exact ⟨t, s, hn, by simp; omega⟩
    · match k with
      | 0 => simp [gin, freshInst, kFact] at hk
      | k + 1 => simp at hk
  · intro i m' hi
    rcases Nat.lt_or_ge i es.length with hl | hl
    · rw [getElem?_old hs hl] at hi; exact h1.sent i m' hi
    · rw [List.getElem?_append_right hl] at hi
      match hk : i - es.length with
      | 0 => rw [hk] at hi; simp at hi
      | 1 => rw [hk] at hi; simp at hi
      | k + 2 => rw [hk] at hi; simp at hi
  · rw [← List.append_assoc]
    refine h1.corr.extend_event 0 (isendInst m) (by simp) ?_ 0 (by simp) ?_ ?_ ?_ ?_
    · intro j ri hj hne
      match j with
      | 0 => exact absurd rfl hj
      | 1 => simp at hne
      | j + 2 => simp at hne
    · intro k hk hne; simp at hk; omega
    · intro f
      simp only [List.getElem_cons_zero, gin, isendInst, List.mem_singleton, List.mem_cons,
        List.not_mem_nil, or_false, exists_eq_left, ActRel]
      constructor
      · rintro rfl; exact ⟨rfl, rfl, c, rfl, u, hub, rfl, by rw [vl_id]; exact hu⟩
      · rintro ⟨hname, hpers, c', hargs, u', hub', hc', hu'⟩
        have : c' = c := by
          rw [hc']; apply (vl_eq_iff hs inj_id hub' hub).1; rw [hu', vl_id, hu]
        cases f; simp only at hname hpers hargs; subst hname hpers hargs this; rfl
    · intro a ha
      simp [isendInst] at ha; subst ha
      exact ⟨⟨"K", false, [c]⟩, rfl, rfl, c, rfl, u, hub, rfl, by rw [vl_id]; exact hu⟩
    · intro u' hu'; simp [isendInst] at hu'
  · intro i ri hi h' hm
    rcases Nat.lt_or_ge i es.length with hl | hl
    · rw [getElem?_old hs hl] at hi; exact h1.ce i ri hi h' hm
    · rw [List.getElem?_append_right hl] at hi
      match hk : i - es.length with
      | 0 => rw [hk] at hi; simp at hi; subst hi; simp [isendInst] at hm
      | 1 => rw [hk] at hi; simp at hi
      | k + 2 => rw [hk] at hi; simp at hi
  · intro i ri hi h' hm
    rcases Nat.lt_or_ge i es.length with hl | hl
    · rw [getElem?_old hs hl] at hi
      obtain ⟨f, hf, hlin⟩ := h1.linFacts i ri hi h' hm
      exact ⟨f, by rw [getElem?_old hs (List.getElem?_eq_some_iff.1 hf).1]; exact hf, hlin⟩
    · rw [List.getElem?_append_right hl] at hi
      match hk : i - es.length with
      | 0 => rw [hk] at hi; simp at hi; subst hi; simp [isendInst] at hm
      | 1 => rw [hk] at hi; simp at hi
      | k + 2 => rw [hk] at hi; simp at hi

end Isend

/-! ## Chains of Fresh instances and of `Out` steps -/

section Chains

variable [Bytes.Def] [Bytes.Has AppF]
variable [Bytes.Has Literal.BytesPart.Functor] [Bytes.Has Random.BytesPart.Functor]
variable (T : Theory)

/-- `Fr(n)`. -/
def frFact {sig : Signature} (c : MsgE FV PV sig.equations) : GFact FV PV sig.equations := ⟨"Fr", false, [c]⟩

/-- `Out(c)`. -/
def outFact {sig : Signature} (c : MsgE FV PV sig.equations) : GFact FV PV sig.equations := ⟨"Out", false, [c]⟩

/-- Fresh instances for the fresh values `ts`, one after the other. -/
theorem fresh_chain (A : List (GFact FV PV T.sig.equations)) : ∀ ts : List FV,
    ∃ ext : List (BStep T), ChainTo T.sig T.protocolAndDeductionRules (Multiset.ofList A) ext
        (Multiset.ofList (A ++ ts.map (fun t => frFact (Msg.cls T.sig.equations (.fresh t : M))))) ∧
      ext.map Prod.fst = ts.map (fun t => freshInst (Msg.cls T.sig.equations (.fresh t : M)))
  | [] => ⟨[], by simp [ChainTo], rfl⟩
  | t :: ts => by
    have s1 := steps_fresh' (sig := T.sig) T.protocolAndDeductionRules (.fresh t : M) ⟨t, rfl⟩ A
    obtain ⟨ext, hch, hfst⟩ := fresh_chain (A ++ [frFact (Msg.cls T.sig.equations (.fresh t : M))]) ts
    refine ⟨(_, _) :: ext, ⟨s1, ?_⟩, by simp [hfst]⟩
    simpa [List.append_assoc, frFact] using hch

/-- `[Out(c)] --> [!K(c)]` for the outputs `cs`, one after the other. -/
theorem outs_chain : ∀ (cs : List M), (∀ c ∈ cs, c.Built T.sig) → ∀ (A : List (GFact FV PV T.sig.equations)),
    ∃ ext : List (BStep T), ChainTo T.sig T.protocolAndDeductionRules
        (Multiset.ofList (A ++ cs.map (fun c => outFact (c.cls T.sig.equations)))) ext
        (Multiset.ofList (A ++ cs.map (fun c => kFact (c.cls T.sig.equations)))) ∧
      (∀ p ∈ ext, p.1.actions = [] ∧ p.1.premises ≠ [])
  | [], _, A => ⟨[], by simp [ChainTo], by simp⟩
  | c :: cs, hb, A => by
    let g : GroundRuleInstance FV PV T.sig.equations :=
      { premises := [outFact (c.cls T.sig.equations)], actions := [], conclusions := [kFact (c.cls T.sig.equations)] }
    have s1 : Steps T.sig T.protocolAndDeductionRules
        (Multiset.ofList (A ++ (c :: cs).map (fun c => outFact (c.cls T.sig.equations)))) g
        (Multiset.ofList ((A ++ cs.map (fun c => outFact (c.cls T.sig.equations))) ++ [kFact (c.cls T.sig.equations)])) := by
      refine steps_of_perm T.protocolAndDeductionRules g (out_inst T c (hb c (by simp))) _ _ ?_ (by simp [g, outFact])
      simp only [g, outFact, List.map_cons, List.filter_cons, Bool.not_false, ↓reduceIte, List.filter_nil]
      exact List.perm_middle
    obtain ⟨ext, hch, hact⟩ := outs_chain cs (fun c' hc' => hb c' (by simp [hc'])) (A ++ [kFact (c.cls T.sig.equations)])
    refine ⟨(g, _) :: ext, ⟨s1, ?_⟩, ?_⟩
    · have e : Multiset.ofList ((A ++ cs.map (fun c => outFact (c.cls T.sig.equations))) ++ [kFact (c.cls T.sig.equations)]) =
          Multiset.ofList (A ++ [kFact (c.cls T.sig.equations)] ++ cs.map (fun c => outFact (c.cls T.sig.equations))) := by
        apply Multiset.ofList_perm
        simp only [List.append_assoc]
        exact List.Perm.append_left _ List.perm_append_comm
      rw [e]
      simpa [List.append_assoc] using hch
    · intro p hp
      rcases List.mem_cons.1 hp with rfl | hp
      · simp [g]
      · exact hact p hp

end Chains

/-! ## The semantics instance of a rule step -/

section RuleInst

variable [Bytes.Def] [Bytes.Has AppF]
variable [Bytes.Has Literal.BytesPart.Functor] [Bytes.Has Random.BytesPart.Functor]

/-- What the fragment says about one rule, in the form the proof uses. -/
structure RuleOK (sig : Signature) (ru : Rule) : Prop where
  decl : ∀ f ∈ ru.premises ++ ru.actions ++ ru.conclusions, Term.declaredList sig f.args = true
  fr : ∀ f ∈ ru.premises, f.name = "Fr" → f.persistent = false ∧
    ∃ v, f.args = [.var v] ∧ v.sort ≠ .pub ∧ v.sort ≠ .nat
  inP : ∀ f ∈ ru.premises, f.name = "In" → f.persistent = false ∧ f.args.length = 1
  outC : ∀ f ∈ ru.conclusions, f.name = "Out" → f.persistent = false ∧ f.args.length = 1
  acts : ∀ a ∈ ru.actions, a.name ≠ "K"
  concsFr : ∀ f ∈ ru.conclusions, f.name ≠ "Fr"
  premsRes : ∀ f ∈ ru.premises, f.name ≠ "Out" ∧ f.name ≠ "K"
  concsRes : ∀ f ∈ ru.conclusions, f.name ≠ "In" ∧ f.name ≠ "K"

/-- A term of a rule of the fragment is declared. -/
theorem RuleOK.declared {sig : Signature} {ru : Rule} (hok : RuleOK sig ru) {f : Fact TheoryTerm}
    (hf : f ∈ ru.premises ∨ f ∈ ru.conclusions ∨ f ∈ ru.actions) {t : TheoryTerm} (ht : t ∈ f.args) :
    Term.declared sig t = true := by
  refine Term.declaredList_mem (hok.decl f ?_) ht
  simp only [List.mem_append]
  rcases hf with hf | hf | hf
  · exact .inl (.inl hf)
  · exact .inr hf
  · exact .inl (.inr hf)

/-- A rule of the fragment with a variable of sort `nat`: the theory has the built-in
    `natural-numbers`. -/
theorem RuleOK.var_nat {sig : Signature} {ru : Rule} (hok : RuleOK sig ru) {v : Var}
    (hv : v ∈ ru.allVarsS) : v.sort = .nat → sig.nat = true := by
  simp only [Rule.allVarsS_flat, List.mem_eraseDups, List.mem_flatMap, List.mem_append] at hv
  obtain ⟨f, hf, t, ht, hx⟩ := hv
  refine Term.declared_vars t (hok.declared ?_ ht) v hx
  rcases hf with (hf | hf) | hf
  · exact .inl hf
  · exact .inr (.inl hf)
  · exact .inr (.inr hf)

/-- The instance of a term of a rule of the fragment, for a substitution of messages built
    from the signature that respects sorts, is built from it. -/
theorem RuleOK.inst_built {sig : Signature} {ru : Rule} (hok : RuleOK sig ru) (hn : NatSyms sig)
    {θ : GSubst FV PV} (hθ : θ.RespectsSorts sig) {f : Fact TheoryTerm}
    (hf : f ∈ ru.premises ∨ f ∈ ru.conclusions ∨ f ∈ ru.actions)
    {t : TheoryTerm} (ht : t ∈ f.args) : (t.inst θ).Built sig :=
  Term.inst_built hn hθ t (hok.declared hf ht)

theorem RuleOK.of_inFragment {sig : Signature} {ru : Rule} (h : ru.inFragment sig = true) : RuleOK sig ru := by
  simp only [Rule.inFragment, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨hdecl, hfr⟩, hin⟩, hout⟩, hprems⟩, hconcs⟩, hacts⟩ := h
  refine ⟨fun f hf => hdecl f hf, fun f hf hn => ?_, fun f hf hn => ?_,
    fun f hf hn => ?_, fun a ha => ?_, fun f hf hn => ?_,
    fun f hf => ?_, fun f hf => ?_⟩
  · have := hfr f hf
    simp only [hn, bne_self_eq_false, Bool.false_or, Bool.and_eq_true, Bool.not_eq_true'] at this
    obtain ⟨hp, hargs⟩ := this
    refine ⟨hp, ?_⟩
    match hm : f.args, hargs with
    | [.var v], hv => exact ⟨v, rfl, by simpa using hv⟩
  · have := hin f hf
    simp only [hn, bne_self_eq_false, Bool.false_or, Bool.and_eq_true, Bool.not_eq_true',
      beq_iff_eq] at this
    exact this
  · have := hout f hf
    simp only [hn, bne_self_eq_false, Bool.false_or, Bool.and_eq_true, Bool.not_eq_true',
      beq_iff_eq] at this
    exact this
  · have := hacts a ha
    simp only [reservedName, Bool.not_eq_true'] at this
    intro hk; simp [hk] at this
  · have := hconcs f hf
    simp [hn] at this
  · have := hprems f hf
    simp only [reservedName, Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true'] at this
    refine ⟨this.1, fun hk => ?_⟩
    simp [hk] at this
  · have := hconcs f hf
    simp only [reservedName, Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true'] at this
    refine ⟨this.1.2, fun hk => ?_⟩
    simp [hk] at this

/-- A message with the value `b` in the domain of the sort `s`, if there is one. -/
noncomputable def msgOf (sig : Signature) (s : MSort) (b : Bytes) : M :=
  open Classical in
  if h : ∃ u : M, mval sig u = b ∧ InDomain sig s u ∧ u.Built sig then h.choose
  else match s with
    | .fresh => .fresh 0
    | .nat => .app "%1" []
    | _ => .pub ByteArray.empty

theorem msgOf_dom (sig : Signature) (s : MSort) (b : Bytes) : InDomain sig s (msgOf sig s b) := by
  classical
  unfold msgOf
  split
  · next h => exact h.choose_spec.2.1
  · cases s <;> simp [InDomain, Msg.IsNat.one]
    exact .pub _

theorem msgOf_val {sig : Signature} {s : MSort} {b : Bytes}
    (h : ∃ u : M, mval sig u = b ∧ InDomain sig s u ∧ u.Built sig) :
    mval sig (msgOf sig s b) = b := by
  classical
  simp only [msgOf, dif_pos h]
  exact h.choose_spec.1

/-- The semantics substitution of a rule step: the `i`-th fresh value is the random value of
    index `n + i`, other variables are messages with the values of `σ`. -/
noncomputable def ruleSubst (sig : Signature) (ru : Rule) (σ : Var → Bytes) (n : Nat) : GSubst FV PV :=
  fun v => match ru.frVars.idxOf? v with
    | some i => .fresh (freshName (n + i) 32)
    | none => msgOf sig v.sort (σ v)

theorem frVars_mem {sig : Signature} {ru : Rule} (hok : RuleOK sig ru) {v : Var} (hv : v ∈ ru.frVars) : v.sort ≠ .pub := by
  simp only [Rule.frVars, List.mem_filterMap] at hv
  obtain ⟨f, hf, hfv⟩ := hv
  split at hfv
  · next hn =>
    obtain ⟨-, w, hw, hws, -⟩ := hok.fr f hf hn
    rw [hw] at hfv; simp at hfv; subst hfv; exact hws
  · cases hfv

theorem frVars_noNat {sig : Signature} {ru : Rule} (hok : RuleOK sig ru) {v : Var} (hv : v ∈ ru.frVars) :
    v.sort ≠ .nat := by
  simp only [Rule.frVars, List.mem_filterMap] at hv
  obtain ⟨f, hf, hfv⟩ := hv
  split at hfv
  · next hn =>
    obtain ⟨-, w, hw, -, hws⟩ := hok.fr f hf hn
    rw [hw] at hfv; simp at hfv; subst hfv; exact hws
  · cases hfv

theorem ruleSubst_sorts {sig : Signature} {ru : Rule} (hok : RuleOK sig ru) (σ : Var → Bytes) (n : Nat) :
    (ruleSubst sig ru σ n).RespectsSorts sig := by
  intro v
  simp only [ruleSubst]
  split
  · next i hi =>
    have hmem : v ∈ ru.frVars := by
      obtain ⟨hlt, heq, -⟩ := List.idxOf?_eq_some_iff.1 hi
      rw [← heq]; exact List.getElem_mem hlt
    have := frVars_mem hok hmem
    cases hs : v.sort with
    | pub => exact absurd hs this
    | fresh => exact ⟨_, rfl⟩
    | nat => exact absurd hs (frVars_noNat hok hmem)
    | msg => exact .fresh _
  · exact msgOf_dom sig v.sort (σ v)

theorem mval_freshValue {sig : Signature} (t : Nat) : freshValue t 32 = mval sig (.fresh (freshName t 32)) := by
  simp [mval_fresh, fv]

/-- The DSL's values of the rule's variables are the values of the semantics substitution. -/
theorem env_ruleSubst {sig : Signature} {ru : Rule} (hn : NatSyms sig) (hok : RuleOK sig ru) (σ : Var → Bytes) (n : Nat)
    (hwf : ru.wf sig σ) :
    ∀ v ∈ ru.allVarsS, ru.env σ (freshVec n ru.frVars.length) v = mval sig (ruleSubst sig ru σ n v) := by
  intro v hv
  cases hi : ru.frVars.idxOf? v with
  | some i =>
    obtain ⟨hlt, -, -⟩ := List.idxOf?_eq_some_iff.1 hi
    simp only [Rule.env, ruleSubst, hi, dif_pos hlt]
    rw [freshVec_get, mval_freshValue]
  | none =>
    have hnot : v ∉ ru.frVars := List.idxOf?_eq_none_iff.1 hi
    simp only [Rule.env, ruleSubst, hi]
    have hvars : v ∈ ru.varsS := by simp [Rule.varsS, hv, hnot]
    have hsort := hwf.2 v hvars
    have hex : ∃ u : M, mval sig u = σ v ∧ InDomain sig v.sort u ∧ u.Built sig := by
      cases hs : v.sort with
      | pub =>
        rw [hs] at hsort
        obtain ⟨l, hl⟩ := eq_pvOf_of_isPubOf hsort
        exact ⟨.pub l, by rw [hl, mval_pub], ⟨l, rfl⟩, .pub _⟩
      | fresh =>
        rw [hs] at hsort
        obtain ⟨k, hk⟩ := eq_fv_of_isFresh hsort
        exact ⟨.fresh k, by rw [hk, mval_fresh], ⟨k, rfl⟩, .fresh _⟩
      | nat =>
        rw [hs] at hsort
        obtain ⟨u, hu, hun⟩ := exists_mval_of_isNat (hok.var_nat hv hs) hsort
        exact ⟨u, hu, hun, .nat _ (hok.var_nat hv hs) hun⟩
      | msg =>
        rw [hs] at hsort
        obtain ⟨u, hu, hub⟩ := exists_mval_of_isNormal hn hsort
        exact ⟨u, hu, hub, hub⟩
    exact (msgOf_val hex).symm

/-- The values of the rule's terms are the values of their semantics instances. -/
theorem val_ruleSubst {sig : Signature} {ru : Rule} (hn : NatSyms sig) (hok : RuleOK sig ru)
    (σ : Var → Bytes) (n : Nat) (hwf : ru.wf sig σ)
    (t : TheoryTerm) (ht : ∀ x ∈ t.vars, x ∈ ru.allVarsS) (hd : Term.declared sig t = true) :
    t.ev sig (ru.env σ (freshVec n ru.frVars.length)) = mval sig (t.inst (ruleSubst sig ru σ n)) := by
  rw [Term.ev_congr _ (fun x => vl sig id (ruleSubst sig ru σ n x)) t
    (fun x hx => by rw [vl_id]; exact env_ruleSubst hn hok σ n hwf x (ht x hx))]
  rw [Term.vl_inst hn _ t hd (fun x _ hs => by simpa only [hs, InDomain] using ruleSubst_sorts hok σ n x), vl_id]

theorem mem_allVars {ru : Rule} {f : Fact TheoryTerm} (hf : f ∈ ru.premises ∨ f ∈ ru.conclusions ∨ f ∈ ru.actions)
    {t : TheoryTerm} (ht : t ∈ f.args) : ∀ x ∈ t.vars, x ∈ ru.allVarsS := by
  intro x hx
  simp only [Rule.allVarsS_flat, List.mem_eraseDups, List.mem_flatMap, List.mem_append]
  refine ⟨f, ?_, t, ht, hx⟩
  rcases hf with hf | hf | hf
  · exact .inl (.inl hf)
  · exact .inl (.inr hf)
  · exact .inr hf

end RuleInst

/-! ## The premises of a rule step -/

section Prems

variable [Bytes.Def] [Bytes.Has AppF]
variable [Bytes.Has Literal.BytesPart.Functor] [Bytes.Has Random.BytesPart.Functor]

theorem zip_filter_handles {α γ : Type} (P : α → Bool) (F : Nat → Option γ) (G : α → γ) :
    ∀ (as : List α) (bs : List Nat), as.length = bs.length →
      (∀ j (h1 : j < as.length) (h2 : j < bs.length), F bs[j] = some (G as[j])) →
      (((as.zip bs).filter (fun p => P p.1)).map Prod.snd).filterMap F = (as.filter P).map G
  | [], [], _, _ => rfl
  | a :: as, b :: bs, hl, h => by
    have h0 := h 0 (by simp) (by simp)
    have ih := zip_filter_handles P F G as bs (by simpa using hl)
      (fun j h1 h2 => by
        have := h (j + 1) (by simpa using h1) (by simpa using h2)
        simp only [List.getElem_cons_succ] at this
        exact this)
    simp only [List.getElem_cons_zero] at h0
    simp only [List.zip_cons_cons, List.filter_cons]
    by_cases hp : P a
    · simp [hp, h0, ih]
    · simp [hp, ih]
  | [], _ :: _, hl, _ => by simp at hl
  | _ :: _, [], hl, _ => by simp at hl

variable {sig : Signature} (hs : SigOK sig) {ru : Rule} (hok : RuleOK sig ru) {σ : Var → Bytes}
  (hwf : ru.wf sig σ) (n : Nat)
include hs hok hwf

/-- The DSL's premise fact is the book's premise instance. -/
theorem prem_fact (f : Fact TheoryTerm) (hf : f ∈ ru.premises) (hnf : f.name ≠ "Fr") :
    semanticsFact sig (Rule.premE sig (ru.env σ (freshVec n ru.frVars.length)) f).fact =
      Fact.inst sig.equations (ruleSubst sig ru σ n) f := by
  have hval := fun t ht => val_ruleSubst (sig := sig) hs.natsyms hok σ n hwf t (mem_allVars (.inl hf) ht) (hok.declared (.inl hf) ht)
  simp only [Rule.premE]
  split
  · next hin =>
    obtain ⟨hp, hlen⟩ := hok.inP f hf hin
    match hargs : f.args, hlen with
    | [t], _ =>
      simp only [Prem.fact, semanticsFact, Fact.inst, hargs, List.map_cons, List.map_nil, List.headD_cons,
        hin, hp, Fact.mk.injEq, true_and, List.cons.injEq, and_true]
      rw [hval t (by simp [hargs]),
        clsOf_mval hs (hok.inst_built hs.natsyms (ruleSubst_sorts hok _ _) (.inl hf) (by simp [hargs]))]
  · split
    · simp only [Prem.fact, semanticsFact, Fact.inst, Rule.factE_map, Fact.mk.injEq, true_and, List.map_map]
      apply List.map_congr_left
      intro t ht
      simp only [Function.comp]
      rw [hval t ht, clsOf_mval hs (hok.inst_built hs.natsyms (ruleSubst_sorts hok _ _) (.inl hf) ht)]
    · simp only [Prem.fact, semanticsFact, Fact.inst, Rule.factE_map, Fact.mk.injEq, true_and, List.map_map]
      apply List.map_congr_left
      intro t ht
      simp only [Function.comp]
      rw [hval t ht, clsOf_mval hs (hok.inst_built hs.natsyms (ruleSubst_sorts hok _ _) (.inl hf) ht)]

/-- A premise is linear iff its fact is not persistent. -/
theorem prem_isLinear (f : Fact TheoryTerm) (hf : f ∈ ru.premises) :
    (Rule.premE sig (ru.env σ (freshVec n ru.frVars.length)) f).isLinear = !f.persistent := by
  simp only [Rule.premE]
  split
  · next hin => simp [Prem.isLinear, (hok.inP f hf hin).1]
  · split
    · next hp => simp [Prem.isLinear, hp]
    · next hp => simp [Prem.isLinear]; simpa using hp

/-- The stored fact of a premise is linear iff the premise is. -/
theorem prem_fact_linear (f : Fact TheoryTerm) (hf : f ∈ ru.premises) :
    (Rule.premE sig (ru.env σ (freshVec n ru.frVars.length)) f).fact.linear = !f.persistent := by
  simp only [Rule.premE]
  split
  · next hin => simp [Prem.fact, LFact.linear, (hok.inP f hf hin).1]
  · split
    · next hp => simp [Prem.fact, LFact.linear, Rule.factE_map, hp]
    · next hp => simp [Prem.fact, LFact.linear, Rule.factE_map]

/-- The conclusion facts. -/
theorem conc_fact (f : Fact TheoryTerm) (hf : f ∈ ru.conclusions) :
    semanticsFact sig (.user (Rule.factE sig (ru.env σ (freshVec n ru.frVars.length)) f)) =
      Fact.inst sig.equations (ruleSubst sig ru σ n) f := by
  simp only [semanticsFact, Fact.inst, Rule.factE_map, Fact.mk.injEq, true_and, List.map_map]
  apply List.map_congr_left
  intro t ht
  simp only [Function.comp]
  rw [val_ruleSubst (sig := sig) hs.natsyms hok σ n hwf t (mem_allVars (.inr (.inl hf)) ht)
      (hok.declared (.inr (.inl hf)) ht),
    clsOf_mval hs (hok.inst_built hs.natsyms (ruleSubst_sorts hok _ _) (.inr (.inl hf)) ht)]

/-- The `Fr` premises, instantiated, are the fresh values of the step. -/
theorem frPrems_inst :
    (ru.premises.filter (fun f => decide (f.name = "Fr"))).map (Fact.inst sig.equations (ruleSubst sig ru σ n)) =
      ((List.range ru.frVars.length).map (fun i => freshName (n + i) 32)).map
        (fun t => frFact (Msg.cls sig.equations (.fresh t : M))) := by
  -- the `Fr` premises are `Fr(v)` for the variables `frVars`, in order
  have hshape : ∀ l : List (Fact TheoryTerm), (∀ f ∈ l, f.name = "Fr" →
      f.persistent = false ∧ ∃ v, f.args = [.var v] ∧ v.sort ≠ .pub) →
      (l.filter (fun f => decide (f.name = "Fr"))) =
        (l.filterMap fun f => if f.name = "Fr" then (match f.args with | [.var v] => some v | _ => none)
          else none).map (fun v => (⟨"Fr", false, [.var v]⟩ : Fact TheoryTerm)) := by
    intro l hl
    induction l with
    | nil => rfl
    | cons f l ih =>
      have ih' := ih (fun g hg => hl g (by simp [hg]))
      by_cases hn : f.name = "Fr"
      · obtain ⟨hp, v, hv, -⟩ := hl f (by simp) hn
        simp only [List.filter_cons, hn, decide_true, ↓reduceIte, List.filterMap_cons, hv, ih',
          List.map_cons, List.cons.injEq, and_true]
        cases f; simp_all
      · simp [List.filter_cons, hn, ih']
  have hfr : ru.premises.filter (fun f => decide (f.name = "Fr")) = ru.frVars.map
      (fun v => (⟨"Fr", false, [.var v]⟩ : Fact TheoryTerm)) := hshape ru.premises (fun f hf hn => by
    obtain ⟨h1, v, h2, h3, -⟩ := hok.fr f hf hn; exact ⟨h1, v, h2, h3⟩)
  rw [hfr, List.map_map]
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp only [List.getElem_map, Function.comp, List.getElem_range, frFact, Fact.inst, List.map_cons,
    List.map_nil, Term.inst_var, Fact.mk.injEq, true_and, List.cons.injEq, and_true]
  have hnd : ru.frVars.Nodup := hwf.1
  have hidx : ru.frVars.idxOf? (ru.frVars[i]'(by simpa using h1)) = some i := by
    apply List.idxOf?_eq_some_iff.2
    refine ⟨by simpa using h1, rfl, fun j hj hji => ?_⟩
    have := (List.Nodup.getElem_inj hnd).1 hji
    omega
  simp [ruleSubst, hidx]

end Prems

/-! ## The entries of a successful rule step -/


/-! ## A successful rule step -/

section RuleStep

variable [Bytes.Def] [Bytes.Has AppF]
variable [Bytes.Has Literal.BytesPart.Functor] [Bytes.Has Random.BytesPart.Functor]

/-- The actions of a rule instance correspond to the semantics instance's. -/
theorem acts_rel {T : Theory} (hs : SigOK T.sig) {ru : Rule} (hok : RuleOK T.sig ru) {σ : Var → Bytes}
    (hwf : ru.wf T.sig σ) (n : Nat)
    (ps : List (Prem DFact)) (hs' : List Nat) :
    let env := ru.env σ (freshVec n ru.frVars.length)
    let inst := mkInstance ru.name (ru.actions.map (Rule.factE T.sig env)) ps hs'
    (∀ f, f ∈ (ru.inst T.sig.equations (ruleSubst T.sig ru σ n)).actions ↔
      ∃ a ∈ inst.actions, ActRel T.sig id a f) ∧
    (∀ a ∈ inst.actions, ∃ f, ActRel T.sig id a f) ∧
    (∀ (u : DFact), LAction.user u ∈ inst.actions → u.name ≠ "K") := by
  intro env inst
  have hval := fun (a : Fact TheoryTerm) (ha : a ∈ ru.actions) (t : TheoryTerm) (ht : t ∈ a.args) =>
    val_ruleSubst (sig := T.sig) hs.natsyms hok σ n hwf t (mem_allVars (.inr (.inr ha)) ht)
      (hok.declared (.inr (.inr ha)) ht)
  -- the relation for one action
  have hrel : ∀ a₀ ∈ ru.actions, ActRel T.sig id
      (.user (Rule.factE T.sig env a₀)) (Fact.inst T.sig.equations (ruleSubst T.sig ru σ n) a₀) := by
    intro a₀ ha₀
    simp only [ActRel, Fact.inst, Rule.factE_map]
    refine ⟨trivial, trivial, ListRel.of_get (by simp) fun j h1 h2 => ?_⟩
    simp only [List.getElem_map]
    exact ⟨_, hok.inst_built hs.natsyms (ruleSubst_sorts hok _ _) (.inr (.inr ha₀)) (List.getElem_mem _), rfl,
      by rw [vl_id, hval a₀ ha₀ _ (List.getElem_mem _)]⟩
  have hacts : inst.actions = ru.actions.map (fun a => LAction.user (Rule.factE T.sig env a)) := by
    simp [inst, mkInstance]
  refine ⟨fun f => ⟨?_, ?_⟩, ?_, ?_⟩
  · intro hf
    simp only [Rule.inst, List.mem_map] at hf
    obtain ⟨a₀, ha₀, rfl⟩ := hf
    exact ⟨_, by rw [hacts]; exact List.mem_map_of_mem ha₀, hrel a₀ ha₀⟩
  · rintro ⟨a, ha, hr⟩
    rw [hacts] at ha
    obtain ⟨a₀, ha₀, rfl⟩ := List.mem_map.1 ha
    simp only [ActRel, Rule.factE_map] at hr
    obtain ⟨hname, hpers, hargs⟩ := hr
    have hf : f = Fact.inst T.sig.equations (ruleSubst T.sig ru σ n) a₀ := by
      cases f with
      | mk name pers args =>
        simp only at hname hpers hargs
        simp only [Fact.inst, Fact.mk.injEq]
        refine ⟨hname, hpers, ?_⟩
        have hlen := hargs.length_eq
        simp only [List.length_map] at hlen
        apply List.ext_getElem (by simpa using hlen)
        intro j h1 h2
        obtain ⟨m, hmb, hcm, hm⟩ := hargs.get j h1 (by simpa using h2)
        simp only [List.getElem_map] at hm ⊢
        rw [hcm]
        apply (vl_eq_iff hs inj_id hmb
          (hok.inst_built hs.natsyms (ruleSubst_sorts hok _ _) (.inr (.inr ha₀)) (List.getElem_mem _))).1
        rw [hm, vl_id, hval a₀ ha₀ _ (List.getElem_mem _)]
    rw [hf]
    simp only [Rule.inst]
    exact List.mem_map_of_mem ha₀
  · intro a ha
    rw [hacts] at ha
    obtain ⟨a₀, ha₀, rfl⟩ := List.mem_map.1 ha
    exact ⟨_, hrel a₀ ha₀⟩
  · intro u hu
    rw [hacts] at hu
    obtain ⟨a₀, ha₀, he⟩ := List.mem_map.1 hu
    simp only [LAction.user.injEq] at he
    subst he
    exact hok.acts a₀ ha₀

end RuleStep

section RuleStep2

variable [Bytes.Def] [Bytes.Has AppF]
variable [Bytes.Has Literal.BytesPart.Functor] [Bytes.Has Random.BytesPart.Functor]

/-- The non-`Fr` premises of a rule. -/
def nonFr (ru : Rule) : List (Fact TheoryTerm) := ru.premises.filter (fun f => decide (f.name ≠ "Fr"))

/-- The pieces of a rule step at index `n` (`stepEntries`). -/
abbrev stepEnv (ru : Rule) (σ : Var → Bytes) (n : Nat) : Var → Bytes := ru.env σ (freshVec n ru.frVars.length)
def stepPs (sig : Signature) (ru : Rule) (σ : Var → Bytes) (n : Nat) : List (Prem DFact) :=
  (nonFr ru).map (Rule.premE sig (stepEnv ru σ n))
def stepInst (sig : Signature) (ru : Rule) (σ : Var → Bytes) (n : Nat) (hs' : List Nat) : RuleInstance DFact :=
  mkInstance ru.name (ru.actions.map (Rule.factE sig (stepEnv ru σ n)))
    (stepPs sig ru σ n) hs'
def stepConcs (sig : Signature) (ru : Rule) (σ : Var → Bytes) (n : Nat) : List DFact :=
  (ru.conclusions.filter (fun f => decide (f.name ≠ "Out"))).map (Rule.factE sig (stepEnv ru σ n))
def stepOuts (sig : Signature) (ru : Rule) (σ : Var → Bytes) (n : Nat) : List Bytes :=
  (ru.conclusions.filter (fun f => decide (f.name = "Out"))).map fun f => (f.args.headD (.pub "")).ev sig (stepEnv ru σ n)

theorem stepEntries_model (sig : Signature) (ru : Rule) (σ : Var → Bytes) (hs' : List Nat) (es : List Entry) :
    stepEntries (ru.model sig) σ hs' es =
      if hs'.length = (stepPs sig ru σ es.length).length ∧
          checkOK (es ++ List.replicate ru.frVars.length (Entry.rnd 32)) ((stepPs sig ru σ es.length).zip hs') = true
      then okEntries ru.frVars.length (stepInst sig ru σ es.length hs') (stepConcs sig ru σ es.length)
        (stepOuts sig ru σ es.length)
      else List.replicate ru.frVars.length (Entry.rnd 32) := rfl

end RuleStep2

section RuleStep3

variable [Bytes.Def] [Bytes.Has AppF]
variable [Bytes.Has Literal.BytesPart.Functor] [Bytes.Has Random.BytesPart.Functor]
variable {T : Theory} (hs : SigOK T.sig) {ru : Rule} (hok : RuleOK T.sig ru) {σ : Var → Bytes}
  (hwf : ru.wf T.sig σ)
include hs hok hwf

/-- The premise check, handle by handle. -/
theorem check_at {es : List Entry} {hs' : List Nat}
    (hlen : hs'.length = (stepPs T.sig ru σ es.length).length)
    (hchk : checkOK (es ++ List.replicate ru.frVars.length (Entry.rnd 32))
      ((stepPs T.sig ru σ es.length).zip hs') = true) :
    ∀ j (hj : j < (nonFr ru).length), ∃ hjh : j < hs'.length, hs'[j] < es.length ∧
      es[hs'[j]]? = some (.st (Rule.premE T.sig (stepEnv ru σ es.length) ((nonFr ru)[j])).fact) ∧
      factAt T.sig es hs'[j] = some (Fact.inst T.sig.equations (ruleSubst T.sig ru σ es.length) (nonFr ru)[j]) := by
  intro j hj
  have hjps : j < (stepPs T.sig ru σ es.length).length := by simp [stepPs, hj]
  have hjh : j < hs'.length := by omega
  refine ⟨hjh, ?_⟩
  simp only [checkOK, List.all_eq_true] at hchk
  have hmem : ((stepPs T.sig ru σ es.length)[j], hs'[j]) ∈ (stepPs T.sig ru σ es.length).zip hs' :=
    List.mem_iff_getElem.2 ⟨j, by simp; omega, by simp [List.getElem_zip]⟩
  have h1 := hchk _ hmem
  simp only [beq_iff_eq] at h1
  have hlt : hs'[j] < es.length := by
    rcases Nat.lt_or_ge hs'[j] es.length with hlt | hge
    · exact hlt
    exfalso
    rw [List.getElem?_append_right hge] at h1
    cases hr : (List.replicate ru.frVars.length (Entry.rnd 32 : Entry))[hs'[j] - es.length]? with
    | none => simp [hr] at h1
    | some e =>
      have := List.mem_replicate.1 (List.mem_of_getElem? hr)
      rw [hr, this.2] at h1; simp [Entry.st?] at h1
  rw [List.getElem?_append_left hlt] at h1
  have hps : (stepPs T.sig ru σ es.length)[j] = Rule.premE T.sig (stepEnv ru σ es.length) ((nonFr ru)[j]) := by
    simp [stepPs]
  rw [hps] at h1
  have hes : es[hs'[j]]? = some (.st (Rule.premE T.sig (stepEnv ru σ es.length) ((nonFr ru)[j])).fact) := by
    cases he : es[hs'[j]]? with
    | none => rw [he] at h1; simp at h1
    | some e => rw [he] at h1; cases e <;> simp [Entry.st?] at h1; rw [h1]
  refine ⟨hlt, hes, ?_⟩
  have hmemP : (nonFr ru)[j] ∈ ru.premises := (List.mem_filter.1 (List.getElem_mem hj)).1
  have hnf : ((nonFr ru)[j]).name ≠ "Fr" := by
    have := (List.mem_filter.1 (List.getElem_mem hj)).2; simpa using this
  simp only [factAt, hes, Option.bind_some, Entry.st?, Option.map_some]
  exact congrArg some (prem_fact hs hok hwf es.length _ hmemP hnf)

/-- The linear handles of the step's event, as zipped premises and handles. -/
theorem stepInst_linear (es : List Entry) (hs' : List Nat) :
    (stepInst T.sig ru σ es.length hs').linear =
      (((nonFr ru).zip hs').filter (fun p => (Rule.premE T.sig (stepEnv ru σ es.length) p.1).isLinear)).map
        Prod.snd := by
  simp only [stepInst, mkInstance, stepPs, List.zip_map_left, List.filter_map, List.map_map]
  rfl

/-- The handles of the step's event are handles of non-`Fr` premises. -/
theorem stepInst_linear_mem {es : List Entry} {hs' : List Nat} {h : Nat}
    (hh : h ∈ (stepInst T.sig ru σ es.length hs').linear) :
    ∃ j, ∃ hj : j < (nonFr ru).length, ∃ hjh : j < hs'.length, h = hs'[j] ∧
      (Rule.premE T.sig (stepEnv ru σ es.length) ((nonFr ru)[j])).isLinear = true := by
  rw [stepInst_linear hs hok hwf] at hh
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hh
  obtain ⟨hpz, hpl⟩ := List.mem_filter.1 hp
  obtain ⟨j, hj, hpj⟩ := List.mem_iff_getElem.1 hpz
  simp only [List.length_zip, Nat.lt_min] at hj
  refine ⟨j, hj.1, hj.2, ?_, ?_⟩
  · rw [← hpj]; simp [List.getElem_zip]
  · rw [← hpj] at hpl; simpa [List.getElem_zip] using hpl

/-- The step's consumed facts are its linear non-`Fr` premises. -/
theorem consumed_facts {es : List Entry} {hs' : List Nat}
    (hlen : hs'.length = (stepPs T.sig ru σ es.length).length)
    (hchk : checkOK (es ++ List.replicate ru.frVars.length (Entry.rnd 32))
      ((stepPs T.sig ru σ es.length).zip hs') = true) :
    (stepInst T.sig ru σ es.length hs').linear.filterMap (factAt T.sig es) =
      ((nonFr ru).filter (fun f => !f.persistent)).map (Fact.inst T.sig.equations (ruleSubst T.sig ru σ es.length)) := by
  rw [stepInst_linear hs hok hwf]
  have hl : (nonFr ru).length = hs'.length := by rw [hlen]; simp [stepPs]
  rw [zip_filter_handles (fun f => (Rule.premE T.sig (stepEnv ru σ es.length) f).isLinear) (factAt T.sig es)
    (Fact.inst T.sig.equations (ruleSubst T.sig ru σ es.length)) _ _ hl
    (fun j h1 h2 => (check_at hs hok hwf hlen hchk j h1).2.2.2)]
  congr 1
  apply List.filter_congr
  intro f hf
  exact prem_isLinear hok es.length f (List.mem_filter.1 hf).1 (hwf := hwf) (hs := hs)

end RuleStep3

section RuleStepAux

variable [Bytes.Def] [Bytes.Has AppF]
variable [Bytes.Has Literal.BytesPart.Functor] [Bytes.Has Random.BytesPart.Functor]

theorem filterMap_some_eq_map {α β : Type} (G : α → β) : ∀ l : List α,
    l.filterMap (fun x => some (G x)) = l.map G
  | [] => rfl
  | x :: l => by simp [filterMap_some_eq_map G l]

theorem filterMap_filter_none {α β : Type} (p : α → Bool) (f : α → Option β) : ∀ l : List α,
    (∀ x ∈ l, p x = false → f x = none) → (l.filter p).filterMap f = l.filterMap f
  | [], _ => rfl
  | x :: l, h => by
    have ih := filterMap_filter_none p f l (fun y hy => h y (List.mem_cons_of_mem _ hy))
    by_cases hp : p x = true
    · simp only [List.filter_cons, hp, if_true, List.filterMap_cons, ih]
    · have hx := h x List.mem_cons_self (by simpa using hp)
      simp only [List.filter_cons, hp, List.filterMap_cons, hx]
      simpa using ih

theorem filterMap_range_getElem {α β : Type} (g : α → Option β) : ∀ l : List α,
    (List.range l.length).filterMap (fun j => l[j]?.bind g) = l.filterMap g
  | [] => rfl
  | a :: l => by
    have ih := filterMap_range_getElem g l
    rw [List.length_cons, List.range_succ_eq_map, List.filterMap_cons, List.filterMap_map]
    cases h : g a <;> simp [h, Function.comp_def, ih]

/-- The handles consumed by the event of a successful rule step. -/
theorem consumedBy_ok {k : Nat} {inst : RuleInstance DFact} {concs : List DFact} {outs : List Bytes} (hh : Nat) :
    ConsumedBy (okEntries k inst concs outs) hh ↔ hh ∈ inst.linear := by
  constructor
  · rintro ⟨j, ri, hj, hm⟩
    obtain ⟨-, rfl⟩ := (okEntries_ev j ri).1 hj
    exact hm
  · intro hm; exact ⟨k, inst, (okEntries_ev k inst).2 ⟨rfl, rfl⟩, hm⟩

/-- The stored facts of a successful rule step. -/
theorem okEntries_facts {k : Nat} {inst : RuleInstance DFact} {concs : List DFact} {outs : List Bytes}
    (sig : Signature) :
    (okEntries k inst concs outs).filterMap (fun e => (e.st?).map (semanticsFact sig)) =
      concs.map (fun f => semanticsFact sig (.user f)) := by
  simp only [okEntries, List.filterMap_append, List.filterMap_map]
  have h1 : (List.replicate k (Entry.rnd 32 : Entry)).filterMap (fun e => (e.st?).map (semanticsFact sig)) = [] := by
    rw [List.filterMap_eq_nil_iff]; intro e he; rw [(List.mem_replicate.1 he).2]; rfl
  have h3 : outs.filterMap ((fun e : Entry => (e.st?).map (semanticsFact sig)) ∘ Entry.net) = [] := by
    rw [List.filterMap_eq_nil_iff]; intro e _; rfl
  rw [h1, h3]
  simp [Entry.st?, Function.comp_def, filterMap_some_eq_map]

theorem freshInst_inj {FN PN : Type} {E : List Equation} {a b : MsgE FN PN E} (h : freshInst a = freshInst b) :
    a = b := by
  have := congrArg GroundRuleInstance.conclusions h
  simpa [freshInst] using this

end RuleStepAux

section RuleStep4

variable [Bytes.Def] [Bytes.Has AppF]
variable [Bytes.Has Literal.BytesPart.Functor] [Bytes.Has Random.BytesPart.Functor]
variable {T : Theory} (hs : SigOK T.sig) {ru : Rule} (hok : RuleOK T.sig ru) {σ : Var → Bytes}
  (hwf : ru.wf T.sig σ)
include hs hok hwf


/-- The live facts after a successful rule step: the old ones without the consumed handles,
    then the stored conclusions. -/
theorem liveFacts_after_ok {es : List Entry} (hs' : List Nat) (hce : ConsumesEarlier es)
    (hCold : ∀ hh ∈ (stepInst T.sig ru σ es.length hs').linear, hh < es.length) :
    liveFacts T.sig (es ++ okEntries ru.frVars.length (stepInst T.sig ru σ es.length hs')
        (stepConcs T.sig ru σ es.length) (stepOuts T.sig ru σ es.length)) =
      ((liveHandles es).filter (fun hh => !(stepInst T.sig ru σ es.length hs').linear.contains hh)).filterMap
          (factAt T.sig es) ++
        (ru.conclusions.filter (fun f => decide (f.name ≠ "Out"))).map
          (Fact.inst T.sig.equations (ruleSubst T.sig ru σ es.length)) := by
  classical
  have hcb := consumedBy_ok (k := ru.frVars.length) (inst := stepInst T.sig ru σ es.length hs')
    (concs := stepConcs T.sig ru σ es.length) (outs := stepOuts T.sig ru σ es.length)
  simp only [liveFacts]
  rw [liveHandles_append _ _ hce (fun hh hc => hCold hh ((hcb hh).1 hc)), List.filterMap_append]
  congr 1
  · rw [List.filterMap_filter, List.filterMap_filter]
    apply filterMap_congr_mem
    intro hh hmem
    have hlt : hh < es.length := by
      obtain ⟨f, hf⟩ := (mem_liveHandles.1 hmem).1
      exact (List.getElem?_eq_some_iff.1 hf).1
    simp only [hcb, factAt_append_left _ _ hlt]
    by_cases hc : hh ∈ (stepInst T.sig ru σ es.length hs').linear <;> simp [hc]
  · rw [List.filterMap_map]
    simp only [Function.comp_def, factAt_append_right]
    rw [filterMap_filter_none]
    · simp only [factAt, Option.map_bind]
      rw [filterMap_range_getElem (Option.map (semanticsFact T.sig) ∘ Entry.st?)]
      rw [show (Option.map (semanticsFact T.sig) ∘ Entry.st?) = (fun e : Entry => (e.st?).map (semanticsFact T.sig)) from rfl,
        okEntries_facts]
      simp only [stepConcs, List.map_map]
      apply List.map_congr_left
      intro f hf
      exact conc_fact hs hok hwf es.length f (List.mem_filter.1 hf).1
    · intro j _ hj
      simp only [decide_eq_false_iff_not, not_exists] at hj
      simp only [factAt]
      cases he : (okEntries ru.frVars.length (stepInst T.sig ru σ es.length hs')
          (stepConcs T.sig ru σ es.length) (stepOuts T.sig ru σ es.length))[j]? with
      | none => rfl
      | some e => cases e <;> simp_all [Entry.st?]

/-- The messages of the step's `Out` conclusions. -/
noncomputable def stepOutMsgs (sig : Signature) (ru : Rule) (σ : Var → Bytes) (n : Nat) : List M :=
  (ru.conclusions.filter (fun f => decide (f.name = "Out"))).map
    (fun f => (f.args.headD (.pub "")).inst (ruleSubst sig ru σ n))

/-- The messages of the step's outputs are built from the signature. -/
theorem stepOutMsgs_built (n : Nat) : ∀ c ∈ stepOutMsgs T.sig ru σ n, c.Built T.sig := by
  intro c hc
  simp only [stepOutMsgs, List.mem_map] at hc
  obtain ⟨f, hf, rfl⟩ := hc
  obtain ⟨hf, hn⟩ := List.mem_filter.1 hf
  have hn : f.name = "Out" := by simpa using hn
  obtain ⟨-, hl1⟩ := hok.outC f hf hn
  have hd := hok.decl f (by simp [hf])
  match ha : f.args, hl1 with
  | [t], _ =>
    rw [ha] at hd
    simp only [Term.declaredList, Bool.and_eq_true] at hd
    simp only [List.headD_cons]
    exact hok.inst_built hs.natsyms (ruleSubst_sorts hok _ _) (.inr (.inl hf)) (by rw [ha]; simp)

/-- The book's `Out` conclusions of the step. -/
theorem outConcs_inst {n : Nat} :
    (ru.conclusions.filter (fun f => decide (f.name = "Out"))).map (Fact.inst T.sig.equations (ruleSubst T.sig ru σ n)) =
      (stepOutMsgs T.sig ru σ n).map (fun u => outFact (u.cls T.sig.equations)) := by
  simp only [stepOutMsgs, List.map_map]
  apply List.map_congr_left
  intro f hf
  obtain ⟨hf, hn⟩ := List.mem_filter.1 hf
  have hn : f.name = "Out" := by simpa using hn
  obtain ⟨hp, hlen⟩ := hok.outC f hf hn
  simp only [Function.comp, Fact.inst, outFact, hn, hp]
  match ha : f.args, hlen with
  | [t], _ => simp

/-- The step's linear premises, instantiated: its fresh values and the consumed facts. -/
theorem linPrems_perm {es : List Entry} {hs' : List Nat}
    (hlen : hs'.length = (stepPs T.sig ru σ es.length).length)
    (hchk : checkOK (es ++ List.replicate ru.frVars.length (Entry.rnd 32))
      ((stepPs T.sig ru σ es.length).zip hs') = true) :
    ((ru.inst T.sig.equations (ruleSubst T.sig ru σ es.length)).premises.filter (fun f => !f.persistent)).Perm
      (((List.range ru.frVars.length).map (fun i => freshName (es.length + i) 32)).map
          (fun t => frFact (Msg.cls T.sig.equations (.fresh t : M))) ++
        (stepInst T.sig ru σ es.length hs').linear.filterMap (factAt T.sig es)) := by
  let θ := ruleSubst T.sig ru σ es.length
  have e1 : (ru.inst T.sig.equations θ).premises.filter (fun f => !f.persistent) =
      (ru.premises.filter (fun f => !f.persistent)).map (Fact.inst T.sig.equations θ) := by
    simp only [Rule.inst, List.filter_map]; rfl
  rw [e1, ← frPrems_inst hs hok hwf es.length, consumed_facts hs hok hwf hlen hchk, ← List.map_append]
  apply List.Perm.map
  let l' := ru.premises.filter (fun f => !f.persistent)
  have hp := List.filter_append_perm (fun f => decide (f.name = "Fr")) l'
  refine hp.symm.trans (List.Perm.of_eq ?_)
  congr 1
  · simp only [l', List.filter_filter]
    apply List.filter_congr
    intro f hf
    by_cases hn : f.name = "Fr"
    · simp [hn, (hok.fr f hf hn).1]
    · simp [hn]
  · simp only [l', nonFr, List.filter_filter]
    apply List.filter_congr
    intro f _
    simp [Bool.and_comm]

/-- The persistent premises of the step's instance are live facts. -/
theorem persPrems_live {es : List Entry} {hs' : List Nat}
    (hlinF : ∀ (i : Nat) (ri : RuleInstance DFact), es[i]? = some (.ev ri) → ∀ h ∈ ri.linear,
      ∃ f, es[h]? = some (.st f) ∧ f.linear = true)
    (hlen : hs'.length = (stepPs T.sig ru σ es.length).length)
    (hchk : checkOK (es ++ List.replicate ru.frVars.length (Entry.rnd 32))
      ((stepPs T.sig ru σ es.length).zip hs') = true) :
    ∀ f ∈ (ru.inst T.sig.equations (ruleSubst T.sig ru σ es.length)).premises, f.persistent = true →
      f ∈ liveFacts T.sig es := by
  intro f hf hpf
  simp only [Rule.inst, List.mem_map] at hf
  obtain ⟨p, hp, rfl⟩ := hf
  have hpp : p.persistent = true := hpf
  have hnf : p.name ≠ "Fr" := fun hn => by rw [(hok.fr p hp hn).1] at hpp; cases hpp
  have hpn : p ∈ nonFr ru := List.mem_filter.2 ⟨hp, by simpa using hnf⟩
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hpn
  obtain ⟨hjh, hlt, hes, hfa⟩ := check_at hs hok hwf hlen hchk j hj
  refine List.mem_filterMap.2 ⟨hs'[j], mem_liveHandles.2 ⟨⟨_, hes⟩, ?_⟩, hfa⟩
  rintro ⟨i, ri, hi, hm⟩
  obtain ⟨f', hf', hl'⟩ := hlinF i ri hi _ hm
  rw [hes] at hf'
  simp only [Option.some.injEq, Entry.st.injEq] at hf'
  rw [← hf', prem_fact_linear hs hok hwf es.length _ (List.mem_filter.1 (List.getElem_mem hj)).1] at hl'
  rw [hpp] at hl'
  cases hl'

/-- **The semantics steps of a successful rule step**: Fresh instances for its fresh values, the
    rule instance, and the `Out` steps of its outputs. -/
theorem rule_chain (hru : ru ∈ T.rules) {es : List Entry} (Ks : List (GFact FV PV T.sig.equations))
    {hs' : List Nat} (hce : ConsumesEarlier es)
    (hlinF : ∀ (i : Nat) (ri : RuleInstance DFact), es[i]? = some (.ev ri) → ∀ h ∈ ri.linear,
      ∃ f, es[h]? = some (.st f) ∧ f.linear = true)
    (hlen : hs'.length = (stepPs T.sig ru σ es.length).length)
    (hchk : checkOK (es ++ List.replicate ru.frVars.length (Entry.rnd 32))
      ((stepPs T.sig ru σ es.length).zip hs') = true)
    (hCold : ∀ hh ∈ (stepInst T.sig ru σ es.length hs').linear, hh < es.length)
    (hCnodup : (stepInst T.sig ru σ es.length hs').linear.Nodup)
    (hClive : ∀ hh ∈ (stepInst T.sig ru σ es.length hs').linear, hh ∈ liveHandles es) :
    ∃ (ext1 ext3 : List (BStep T)) (S2 : State FV PV T.sig.equations),
      ChainTo T.sig T.protocolAndDeductionRules (Multiset.ofList (liveFacts T.sig es ++ Ks))
        (ext1 ++ [(ru.inst T.sig.equations (ruleSubst T.sig ru σ es.length), S2)] ++ ext3)
        (Multiset.ofList (liveFacts T.sig (es ++ okEntries ru.frVars.length (stepInst T.sig ru σ es.length hs')
            (stepConcs T.sig ru σ es.length) (stepOuts T.sig ru σ es.length)) ++
          (Ks ++ (stepOutMsgs T.sig ru σ es.length).map (fun u => kFact (u.cls T.sig.equations))))) ∧
      ext1.map Prod.fst = ((List.range ru.frVars.length).map (fun i => freshName (es.length + i) 32)).map
        (fun t => freshInst (Msg.cls T.sig.equations (.fresh t : M))) ∧
      (∀ p ∈ ext3, p.1.actions = [] ∧ p.1.premises ≠ []) := by
  classical
  let n := es.length
  let θ := ruleSubst T.sig ru σ n
  let g := ru.inst T.sig.equations θ
  let C := (stepInst T.sig ru σ n hs').linear
  let ts := (List.range ru.frVars.length).map (fun i => freshName (n + i) 32)
  let frFs := ts.map (fun t => frFact (Msg.cls T.sig.equations (.fresh t : M)))
  let restH := (liveHandles es).filter (fun hh => !C.contains hh)
  let restF := restH.filterMap (factAt T.sig es)
  let CF := C.filterMap (factAt T.sig es)
  let M0 := restF ++ Ks
  let L := liveFacts T.sig es ++ Ks ++ frFs
  -- the Fresh instances
  obtain ⟨ext1, hch1, hfst1⟩ := fresh_chain T (liveFacts T.sig es ++ Ks) ts
  -- the rule instance
  have hg : IsGroundInstance T.sig (T.protocolAndDeductionRules ++ [freshRule]) g :=
    ⟨ru, by simp [Theory.protocolAndDeductionRules, hru], θ, ruleSubst_sorts hok σ n, rfl⟩
  have hlive : (liveFacts T.sig es).Perm (CF ++ restF) := by
    have := (perm_split (nodup_liveHandles es) hCnodup hClive).filterMap (factAt T.sig es)
    rwa [List.filterMap_append] at this
  have hL : L.Perm (g.premises.filter (fun f => !f.persistent) ++ M0) := by
    have h1 : L.Perm (frFs ++ (CF ++ M0)) := by
      refine List.perm_append_comm.trans (List.Perm.append_left _ ?_)
      have := hlive.append_right Ks
      simpa [M0, List.append_assoc] using this
    have h2 := (linPrems_perm hs hok hwf hlen hchk).append_right M0
    rw [List.append_assoc] at h2
    exact h1.trans h2.symm
  have hpers : ∀ f ∈ g.premises, f.persistent = true → f ∈ L := fun f hf hp =>
    List.mem_append_left _ (List.mem_append_left _ (persPrems_live hs hok hwf hlinF hlen hchk f hf hp))
  have hstep := steps_of_perm T.protocolAndDeductionRules g hg M0 L hL hpers
  -- the `Out` steps
  let nonOutF := (ru.conclusions.filter (fun f => decide (f.name ≠ "Out"))).map (Fact.inst T.sig.equations θ)
  let outMsgs := stepOutMsgs T.sig ru σ n
  obtain ⟨ext3, hch3, hact3⟩ := outs_chain T outMsgs (stepOutMsgs_built hs hok hwf n) (M0 ++ nonOutF)
  have hr : g.conclusions.Perm (nonOutF ++ outMsgs.map (fun u => outFact (u.cls T.sig.equations))) := by
    rw [← outConcs_inst hs hok hwf]
    simp only [g, Rule.inst, nonOutF]
    rw [← List.map_append]
    apply List.Perm.map
    refine (List.filter_append_perm (fun f => decide (f.name ≠ "Out")) ru.conclusions).symm.trans
      (List.Perm.of_eq ?_)
    congr 1
    apply List.filter_congr
    intro f _
    simp
  have hS2 : Multiset.ofList (M0 ++ g.conclusions) =
      Multiset.ofList (M0 ++ nonOutF ++ outMsgs.map (fun u => outFact (u.cls T.sig.equations))) := by
    apply Multiset.ofList_perm
    exact (hr.append_left M0).trans (List.Perm.of_eq (List.append_assoc _ _ _).symm)
  have hend : Multiset.ofList (M0 ++ nonOutF ++ outMsgs.map (fun u => kFact (u.cls T.sig.equations))) =
      Multiset.ofList (liveFacts T.sig (es ++ okEntries ru.frVars.length (stepInst T.sig ru σ n hs')
          (stepConcs T.sig ru σ n) (stepOuts T.sig ru σ n)) ++
        (Ks ++ outMsgs.map (fun u => kFact (u.cls T.sig.equations)))) := by
    rw [liveFacts_after_ok hs hok hwf hs' hce hCold]
    apply Multiset.ofList_perm
    simp only [M0, List.append_assoc]
    refine List.Perm.append_left _ ?_
    rw [← List.append_assoc, ← List.append_assoc]
    exact List.perm_append_comm.append_right _
  refine ⟨ext1, ext3, Multiset.ofList (M0 ++ g.conclusions), ?_, ?_, hact3⟩
  · rw [List.append_assoc, ← hend]
    refine hch1.append ((ChainTo.single hstep).append ?_)
    rw [hS2]; exact hch3
  · simpa [ts] using hfst1

/-- **A rule step whose premises check.** -/
theorem InvA.ruleOk (hru : ru ∈ T.rules)
    {es : List Entry} {seq : List (BStep T)} {Ks : List (GFact FV PV T.sig.equations)} {pos : Nat → Nat}
    (h : InvA T es seq Ks pos) (hs' : List Nat)
    (hlen : hs'.length = (stepPs T.sig ru σ es.length).length)
    (hchk : checkOK (es ++ List.replicate ru.frVars.length (Entry.rnd 32))
      ((stepPs T.sig ru σ es.length).zip hs') = true)
    (hlin : LinearL (es ++ okEntries ru.frVars.length (stepInst T.sig ru σ es.length hs')
      (stepConcs T.sig ru σ es.length) (stepOuts T.sig ru σ es.length))) :
    ∃ seq' Ks' pos', InvA T (es ++ okEntries ru.frVars.length (stepInst T.sig ru σ es.length hs')
      (stepConcs T.sig ru σ es.length) (stepOuts T.sig ru σ es.length)) (seq ++ seq') (Ks ++ Ks') pos' := by
  classical
  -- notation
  let n := es.length
  let k := ru.frVars.length
  let θ := ruleSubst T.sig ru σ n
  let inst := stepInst T.sig ru σ n hs'
  let concsD := stepConcs T.sig ru σ n
  let outsD := stepOuts T.sig ru σ n
  let new := okEntries k inst concsD outsD
  let C := inst.linear
  have hev : (es ++ new)[n + k]? = some (.ev inst) := by
    rw [List.getElem?_append_right (by omega), show n + k - es.length = k by omega]
    exact (okEntries_ev k (ri := inst)).2 ⟨rfl, rfl⟩
  -- the consumed handles: live and distinct
  have hCold : ∀ hh ∈ C, hh < n ∧ ∃ f, es[hh]? = some (Entry.st f) ∧ f.linear = true := by
    intro hh hmem
    obtain ⟨j, hj, hjh, rfl, hl⟩ := stepInst_linear_mem hs hok hwf hmem
    obtain ⟨hjh', hlt, hes, -⟩ := check_at hs hok hwf hlen hchk j hj
    refine ⟨hlt, _, hes, ?_⟩
    rw [prem_fact_linear hs hok hwf n _ (List.mem_filter.1 (List.getElem_mem hj)).1]
    rw [prem_isLinear hs hok hwf n _ (List.mem_filter.1 (List.getElem_mem hj)).1] at hl
    exact hl
  have hCnodup : C.Nodup := by
    apply List.nodup_iff_eq_of_getElem_eq.2
    intro a b ha hb hab
    exact (hlin (n + k) (n + k) a b C[a] inst inst hev hev (List.getElem?_eq_getElem ha)
      (by rw [List.getElem?_eq_getElem hb, hab])).2
  have hClive : ∀ hh ∈ C, hh ∈ liveHandles es := by
    intro hh hmem
    obtain ⟨hlt, f, hf, -⟩ := hCold hh hmem
    refine mem_liveHandles.2 ⟨⟨f, hf⟩, ?_⟩
    rintro ⟨i₁, r₁, hi₁, hm₁⟩
    obtain ⟨k₁, hk₁⟩ := List.mem_iff_getElem?.1 hm₁
    obtain ⟨k₂, hk₂⟩ := List.mem_iff_getElem?.1 hmem
    have hi₁' : (es ++ new)[i₁]? = some (.ev r₁) := by
      rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 hi₁).1]; exact hi₁
    have := (hlin i₁ (n + k) k₁ k₂ hh r₁ inst hi₁' hev hk₁ hk₂).1
    have := (List.getElem?_eq_some_iff.1 hi₁).1
    omega
  -- the semantics steps
  obtain ⟨ext1, ext3, S2, hch, hfst1, hact3⟩ := rule_chain hs hok hwf hru Ks h.ce h.linFacts hlen hchk
    (fun hh hm => (hCold hh hm).1) hCnodup hClive
  let g := ru.inst T.sig.equations θ
  let outMsgs := stepOutMsgs T.sig ru σ n
  let Ks' := outMsgs.map (fun u => kFact (u.cls T.sig.equations))
  let ext := ext1 ++ [(g, S2)] ++ ext3
  have hlen1 : ext1.length = k := by
    have := congrArg List.length hfst1; simpa using this
  have hcases : ∀ i p, ext[i]? = some p → (i < ext1.length ∧ ext1[i]? = some p) ∨
      (i = ext1.length ∧ p = (g, S2)) ∨ (ext1.length < i ∧ p ∈ ext3) := by
    intro i p hp
    simp only [ext, List.append_assoc] at hp
    rcases Nat.lt_trichotomy i ext1.length with hlt | heq | hgt
    · exact .inl ⟨hlt, by rwa [List.getElem?_append_left hlt] at hp⟩
    · subst heq
      rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at hp
      simp only [List.singleton_append, List.getElem?_cons_zero, Option.some.injEq] at hp
      exact .inr (.inl ⟨rfl, hp.symm⟩)
    · rw [List.getElem?_append_right (by omega), show i - ext1.length = (i - ext1.length - 1) + 1 by omega,
        List.singleton_append, List.getElem?_cons_succ] at hp
      exact .inr (.inr ⟨hgt, List.mem_of_getElem? hp⟩)
  have hfst : ∀ i (hi : i < ext1.length), (ext1[i]).1 =
      freshInst (Msg.cls T.sig.equations (.fresh (freshName (n + i) 32) : M)) := by
    intro i hi
    have := congrArg (fun l => l[i]?) hfst1
    simp only [List.getElem?_map, List.getElem?_eq_getElem hi, Option.map_some] at this
    rw [List.getElem?_range (by omega)] at this
    simpa using this
  have hfr : ∀ i c, (ext[i]?.map Prod.fst) = some (freshInst c) →
      i < k ∧ c = Msg.cls T.sig.equations (.fresh (freshName (n + i) 32) : M) := by
    intro i c hi
    cases hp : ext[i]? with
    | none => simp [hp] at hi
    | some p =>
      simp only [hp, Option.map_some, Option.some.injEq] at hi
      rcases hcases i p hp with ⟨hlt, h1⟩ | ⟨rfl, rfl⟩ | ⟨-, hm⟩
      · have hp1 : ext1[i] = p := by rw [List.getElem?_eq_getElem hlt] at h1; exact Option.some.inj h1
        refine ⟨by omega, ?_⟩
        rw [← hp1, hfst i hlt] at hi
        exact (freshInst_inj hi).symm
      · exfalso
        have hr := congrArg GroundRuleInstance.conclusions hi
        simp only [g, Rule.inst, freshInst] at hr
        cases hc : ru.conclusions with
        | nil => rw [hc] at hr; simp at hr
        | cons f fs =>
          rw [hc] at hr
          simp only [List.map_cons, List.cons.injEq, Fact.inst, Fact.mk.injEq] at hr
          exact hok.concsFr f (by simp [hc]) hr.1.1
      · exact absurd (by rw [hi]; rfl) (hact3 p hm).2
  have hnewFresh : ∀ c, FreshOf ext c → ∃ i, i < k ∧ c = Msg.cls T.sig.equations (.fresh (freshName (n + i) 32) : M) := by
    rintro c ⟨i, hi⟩
    exact ⟨i, hfr i c hi⟩
  have hk₀ : ext1.length < ext.length := by simp [ext]
  have hg₀ : ext[ext1.length]'hk₀ = (g, S2) := by
    apply Option.some.inj
    rw [← List.getElem?_eq_getElem hk₀]
    simp [ext, List.append_assoc]
  have hlenNew : (es ++ new).length = n + (k + 1 + concsD.length + outsD.length) := by
    simp only [List.length_append, new, okEntries_length]; rfl
  have hevNew : ∀ i ri, (es ++ new)[i]? = some (.ev ri) → n ≤ i → i = n + k ∧ ri = inst := by
    intro i ri hi hge
    rw [List.getElem?_append_right hge] at hi
    obtain ⟨h1, h2⟩ := (okEntries_ev _ ri).1 hi
    exact ⟨by omega, h2⟩
  refine ⟨ext, Ks', fun i => if i = es.length + k then seq.length + ext1.length + 1 else pos i,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- the chain
    exact h.chain.append hch
  · -- (E3)
    refine freshValuesUnique.append h.e3 ?_ ?_
    · intro i j c hi hj
      obtain ⟨hi1, rfl⟩ := hfr i c hi
      obtain ⟨hj1, hc⟩ := hfr j _ hj
      have := fresh_cls_inj hs hc
      simp only [freshName_inj] at this
      omega
    · intro c hold hnew'
      obtain ⟨t, s, rfl, ht⟩ := h.fresh c hold
      obtain ⟨i, -, hc⟩ := hnewFresh _ hnew'
      have := fresh_cls_inj hs hc
      simp only [freshName_inj] at this
      omega
  · -- fresh values
    intro c hc
    rcases FreshOf.append hc with hold | hnew'
    · obtain ⟨t, s, hc, ht⟩ := h.fresh c hold
      exact ⟨t, s, hc, by rw [hlenNew]; omega⟩
    · obtain ⟨i, hi, hc⟩ := hnewFresh c hnew'
      exact ⟨n + i, 32, hc, by rw [hlenNew]; omega⟩
  · -- `!K` facts
    intro f hf
    rcases List.mem_append.1 hf with hf | hf
    · exact h.ks f hf
    · obtain ⟨u, -, rfl⟩ := List.mem_map.1 hf
      exact ⟨_, rfl⟩
  · -- sent messages
    intro i m hi
    rcases Nat.lt_or_ge i es.length with hl | hl
    · rw [getElem?_old hs hl] at hi
      obtain ⟨h1, h2⟩ := h.sent i m hi
      exact ⟨h1, List.mem_append_left _ h2⟩
    · rw [List.getElem?_append_right hl] at hi
      have hm := okEntries_net hi
      simp only [stepOuts, List.mem_map] at hm
      obtain ⟨f, hf, rfl⟩ := hm
      obtain ⟨hf, hn⟩ := List.mem_filter.1 hf
      have hn : f.name = "Out" := by simpa using hn
      have hval := val_ruleSubst (sig := T.sig) hs.natsyms hok σ n hwf (f.args.headD (.pub "")) (by
        intro x hx
        obtain ⟨-, hl1⟩ := hok.outC f hf hn
        match ha : f.args, hl1 with
        | [t], _ =>
          simp only [ha, List.headD_cons] at hx
          exact mem_allVars (.inr (.inl hf)) (by rw [ha]; simp) x hx) (by
        obtain ⟨-, hl1⟩ := hok.outC f hf hn
        match ha : f.args, hl1 with
        | [t], _ =>
          simp only [List.headD_cons]
          exact hok.declared (.inr (.inl hf)) (by rw [ha]; simp))
      have hmem : (f.args.headD (.pub "")).inst θ ∈ stepOutMsgs T.sig ru σ n := by
        simp only [stepOutMsgs]
        exact List.mem_map.2 ⟨f, List.mem_filter.2 ⟨hf, by simp [hn]⟩, rfl⟩
      refine ⟨⟨_, hval.symm, stepOutMsgs_built hs hok hwf n _ hmem⟩, List.mem_append_right _ ?_⟩
      rw [hval, clsOf_mval hs (stepOutMsgs_built hs hok hwf n _ hmem)]
      exact List.mem_map.2 ⟨_, List.mem_map.2 ⟨f, List.mem_filter.2 ⟨hf, by simpa using hn⟩, rfl⟩, rfl⟩
  · -- the correspondence
    have hr := acts_rel hs hok hwf n (stepPs T.sig ru σ n) hs'
    refine h.corr.extend_event k inst ((okEntries_ev k inst).2 ⟨rfl, rfl⟩) ?_ ext1.length hk₀ ?_ ?_ hr.2.1 hr.2.2
    · intro j ri hj hne
      exact hj ((okEntries_ev j ri).1 hne).1
    · intro k' hk hne
      rcases hcases k' _ (List.getElem?_eq_getElem hk) with ⟨hlt, h1⟩ | ⟨heq, -⟩ | ⟨-, hm⟩
      · have hp1 : ext1[k'] = ext[k'] := by
          rw [List.getElem?_eq_getElem hlt] at h1; exact Option.some.inj h1
        rw [← hp1, hfst k' hlt]; rfl
      · exact absurd heq hne
      · exact (hact3 _ hm).1
    · intro f
      rw [hg₀]
      exact hr.1 f
  · -- events consume earlier handles
    intro i ri hi hh hm
    rcases Nat.lt_or_ge i es.length with hl | hl
    · rw [getElem?_old hs hl] at hi; exact h.ce i ri hi hh hm
    · obtain ⟨rfl, rfl⟩ := hevNew i ri hi hl
      have := (hCold hh hm).1
      omega
  · -- consumed handles store linear facts
    intro i ri hi hh hm
    rcases Nat.lt_or_ge i es.length with hl | hl
    · rw [getElem?_old hs hl] at hi
      obtain ⟨f, hf, hlf⟩ := h.linFacts i ri hi hh hm
      exact ⟨f, by rw [getElem?_old hs (List.getElem?_eq_some_iff.1 hf).1]; exact hf, hlf⟩
    · obtain ⟨rfl, rfl⟩ := hevNew i ri hi hl
      obtain ⟨hlt, f, hf, hlf⟩ := hCold hh hm
      exact ⟨f, by rw [getElem?_old hs hlt]; exact hf, hlf⟩

end RuleStep4

/-! ## The simulation -/

section Sim

variable [Bytes.Def] [Bytes.Has AppF]
variable [Bytes.Has Literal.BytesPart.Functor] [Bytes.Has Random.BytesPart.Functor]

/-- With consistent multiplicities, an action's multiplicity is the theory's. -/
theorem actMult_of_consistent {T : Theory} (h : consistentMultiplicity T.actionFacts = true) :
    ∀ a ∈ T.actionFacts, a.persistent = T.actMult a.name := by
  intro a haM
  simp only [consistentMultiplicity, List.all_eq_true] at h
  cases hp : a.persistent
  · symm
    simp only [Theory.actMult, List.any_eq_false]
    intro b hb hb'
    simp only [Bool.and_eq_true, beq_iff_eq] at hb'
    have := h a haM b hb
    simp [hb'.1, hp, hb'.2] at this
  · symm
    simp only [Theory.actMult, List.any_eq_true]
    exact ⟨a, haM, by simp [hp]⟩

theorem actMult_rules {T : Theory} (h : consistentMultiplicity T.actionFacts = true) :
    ∀ ru ∈ T.rules, ∀ a ∈ ru.actions, a.persistent = T.actMult a.name := fun ru hru a ha =>
  actMult_of_consistent h a (List.mem_append_left _ (List.mem_flatMap.2 ⟨ru, hru, ha⟩))

theorem LinearL.prefix {es new : List Entry} (h : LinearL (es ++ new)) : LinearL es := by
  intro i₁ i₂ k₁ k₂ hh r₁ r₂ h1 h2 hk1 hk2
  exact h i₁ i₂ k₁ k₂ hh r₁ r₂ (by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 h1).1]; exact h1)
    (by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 h2).1]; exact h2) hk1 hk2

/-- The invariant at the start. -/
theorem InvA.nil (T : Theory) : InvA T [] [] [] (fun _ => 0) := by
  refine ⟨?_, freshValuesUnique.nil, ?_, by simp, ?_, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · show Multiset.empty = Multiset.ofList (liveFacts T.sig [] ++ [])
    simp [liveFacts, liveHandles, Multiset.ofList_nil]
  · rintro n ⟨i, hi⟩; simp at hi
  · intro i m hi; simp at hi
  · rintro i j ⟨ri, hi⟩; simp at hi
  · rintro i ⟨ri, hi⟩; simp at hi
  · intro i ri hi; simp at hi
  · intro i ri hi; simp at hi
  · intro k f hk; simp [Semantics.idx, traceOf] at hk; omega
  · intro i ri hi; simp at hi
  · intro i ri hi; simp at hi
  · intro i ri hi; simp at hi

variable {T : Theory} (hs : SigOK T.sig)
include hs

/-- A rule step, whether or not its premises check. -/
theorem InvA.rule {ru : Rule} (hru : ru ∈ T.rules) (hok : RuleOK T.sig ru)
    {σ : Var → Bytes} (hwf : ru.wf T.sig σ)
    {es : List Entry} {seq : List (BStep T)} {Ks : List (GFact FV PV T.sig.equations)} {pos : Nat → Nat}
    (h : InvA T es seq Ks pos) (hs' : List Nat) (hlin : LinearL (es ++ stepEntries (ru.model T.sig) σ hs' es)) :
    ∃ seq' Ks' pos', InvA T (es ++ stepEntries (ru.model T.sig) σ hs' es) (seq ++ seq') (Ks ++ Ks') pos' := by
  rw [stepEntries_model] at hlin ⊢
  split
  · next hc =>
    rw [if_pos hc] at hlin
    exact InvA.ruleOk hs hok hwf hru h hs' hc.1 hc.2 hlin
  · next hc =>
    have hq : Quiet (List.replicate ru.frVars.length (Entry.rnd 32)) := by
      constructor
      · intro j ri hj
        have := (List.mem_replicate.1 (List.mem_of_getElem? hj)).2
        cases this
      · intro j f hj
        have := (List.mem_replicate.1 (List.mem_of_getElem? hj)).2
        cases this
    refine ⟨[], [], pos, ?_⟩
    simpa using InvA.quiet hs h _ hq (fun j m hj => by
      have := (List.mem_replicate.1 (List.mem_of_getElem? hj)).2
      cases this)

/-- **The invariant along the DSL's traces.** -/
theorem InvA.of_reachableL (hrules : ∀ ru ∈ T.rules, RuleOK T.sig ru)
    {es : List Entry}
    (hr : ReachableL T es) (hl : LinearL es) : ∃ seq Ks pos, InvA T es seq Ks pos := by
  induction hr with
  | nil => exact ⟨[], [], _, InvA.nil T⟩
  | rand es sz _ ih =>
    obtain ⟨seq, Ks, pos, h⟩ := ih hl.prefix
    obtain ⟨seq', Ks', h'⟩ := InvA.rand hs h sz
    exact ⟨_, _, _, h'⟩
  | isend es m hk _ ih =>
    obtain ⟨seq, Ks, pos, h⟩ := ih hl.prefix
    obtain ⟨seq', Ks', pos', h'⟩ := InvA.isend hs h m hk
    exact ⟨_, _, _, h'⟩
  | rule es ru hru σ hs' hwf _ ih =>
    obtain ⟨seq, Ks, pos, h⟩ := ih hl.prefix
    obtain ⟨seq', Ks', pos', h'⟩ := InvA.rule hs hru (hrules ru hru) hwf h hs' hl
    exact ⟨_, _, _, h'⟩

/-- **From the DSL's traces to semantics traces** (design document §15.5, item 3): every list of
    entries of the DSL's model, with `Linear`, corresponds to the trace of a semantics execution. -/
theorem toSemantics (hrules : ∀ ru ∈ T.rules, RuleOK T.sig ru)
    {es : List Entry}
    (hr : ReachableL T es) (hl : LinearL es) :
    ∃ (tr : Trace FV PV T.sig.equations) (pos : Nat → Nat),
      IsTrace T.sig T.protocolAndDeductionRules tr ∧ CorrAt T.sig id es tr pos := by
  obtain ⟨seq, Ks, pos, h⟩ := InvA.of_reachableL hs hrules hr hl
  exact ⟨traceOf seq, pos, ⟨⟨Multiset.empty, seq⟩, ⟨rfl, h.chain.chain, h.e3⟩, rfl⟩, h.corr⟩

end Sim

end TamarinDyLean
