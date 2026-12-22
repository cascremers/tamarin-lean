import TamarinShared.Correspondence.RuleSubset
import Tamarin.Semantics.Lemmas

namespace Tamarin.Semantics
namespace ReorderedSignature

variable {F P : Type}

/-- Reordering declarations preserves message domains, equality and strict subterms. -/
structure SameLanguage (a b : Signature) : Prop where
  functions : ∀ s, s ∈ a.funs ↔ s ∈ b.funs
  naturals : a.nat = b.nat
  equations : ∀ e, e ∈ a.equations ↔ e ∈ b.equations
  ac : a.acEquations = b.acEquations
  patterns : ∀ p, p ∈ a.redexPatterns ↔ p ∈ b.redexPatterns

private theorem builtOf {a b : Signature} (fs : ∀ s, s ∈ a.funs → s ∈ b.funs) (nat : a.nat = b.nat)
    {m : Msg F P} (h : m.Built a) : m.Built b := by
  induction h with
  | fresh => exact .fresh _
  | pub => exact .pub _
  | app f xs sym _ ih =>
    obtain ⟨s,mem,matchSym⟩ := List.any_eq_true.mp sym
    exact .app f xs (List.any_eq_true.mpr ⟨s,fs _ mem,matchSym⟩) ih
  | nat t hn valid => exact .nat t (nat ▸ hn) valid

private theorem built {a b : Signature} (same : SameLanguage a b) (m : Msg F P) :
    m.Built a ↔ m.Built b :=
  ⟨builtOf (fun s => (same.functions s).mp) same.naturals,builtOf (fun s => (same.functions s).mpr) same.naturals.symm⟩

private theorem domain {a b : Signature} (same : SameLanguage a b) (s : MSort) (m : Msg F P) :
    InDomain a s m ↔ InDomain b s m := by
  cases s <;> first | exact built same m | rfl

private theorem sorted {a b : Signature} (same : SameLanguage a b) (σ : GSubst F P) :
    σ.RespectsSorts a ↔ σ.RespectsSorts b :=
  forall_congr' (fun x => domain same x.sort (σ x))

private theorem equal {a b : Signature} (same : SameLanguage a b) (x y : Msg F P) :
    EqE a.equations x y ↔ EqE b.equations x y :=
  ⟨EqE.mono (fun e => (same.equations e).mp),EqE.mono (fun e => (same.equations e).mpr)⟩

private theorem subterms {a b : Signature} (same : SameLanguage a b) (x y : Msg F P) : Subterm a x y ↔ Subterm b x y := by
  have normal (m : Msg F P) : NormalForm a m ↔ NormalForm b m := by
    unfold NormalForm
    rw [same.ac]
    constructor <;> intro h q eq z sub p mem <;> first
      | exact h q eq z sub p ((same.patterns p).mpr mem)
      | exact h q eq z sub p ((same.patterns p).mp mem)
  simp only [Subterm,IsNormalFormOf,built same,equal same,normal,same.ac]

/-- Equality of the generated congruences gives literally the same quotient
carrier, with the same class for every ground term. -/
private theorem classes {a b : Signature} (same : SameLanguage a b) :
    Msg.setoid F P a.equations = Msg.setoid F P b.equations :=
by
  have ext {s t : Setoid (Msg F P)} (h : ∀ x y, s.r x y ↔ t.r x y) : s = t := by
    cases s with | mk sr se =>
      cases t with | mk tr te =>
        have e : sr = tr := funext fun x => funext fun y => propext (h x y)
        cases e
        rfl
  exact ext (equal same)

private def move {α β : Type} (eq : α = β) (f : Type → Type) (x : f α) : f β := eq ▸ x

private theorem moveClass {s t : Setoid (Msg F P)} (eq : s = t) (m : Msg F P) :
    move (congrArg Quotient eq) id (Quotient.mk s m) = Quotient.mk t m := by cases eq; rfl

private abbrev rows (α : Type) := List (Fact α)
private abbrev counts (α : Type) := Multiset (Fact α)
private abbrev observations (α : Type) := List (Fact α → Prop)

private theorem moveMap {α β γ : Type} (eq : α = β) (f : Type → Type) (φ : γ → f α) (xs : List γ) :
    move eq (fun q => List (f q)) (xs.map φ) = xs.map (fun x => move eq f (φ x)) := by cases eq; rfl

private theorem moveFact {α β : Type} (eq : α = β) (n : String) (pers : Bool) (args : List α) :
    move eq Fact ⟨n,pers,args⟩ = ⟨n,pers,move eq List args⟩ := by cases eq; rfl

variable {a b : Signature}
private abbrev carrier (same : SameLanguage a b) := congrArg Quotient (classes (F := F) (P := P) same)

private theorem instFact [PubConst P] (same : SameLanguage a b) (σ : GSubst F P) (p : Fact TheoryTerm) :
    move (carrier same) Fact (p.inst a.equations σ) = p.inst b.equations σ := by
  unfold Fact.inst
  rw [moveFact,show move (carrier same) List _ = _ from moveMap (carrier same) id _ _]
  congr 1
  apply List.map_congr_left
  intro t _
  exact moveClass (classes same) (t.inst σ)

private def instanceIn (same : SameLanguage a b) (g : GroundRuleInstance F P a.equations) : GroundRuleInstance F P b.equations :=
  ⟨move (carrier same) rows g.premises,move (carrier same) rows g.actions,move (carrier same) rows g.conclusions⟩

private theorem instRule [PubConst P] (same : SameLanguage a b) (σ : GSubst F P) (r : Rule) :
    instanceIn same (r.inst a.equations σ) = r.inst b.equations σ := by
  have mapRows (ps : List (Fact TheoryTerm)) :
      move (carrier same) rows (ps.map (Fact.inst a.equations σ)) = ps.map (Fact.inst b.equations σ) := by
    rw [show move (carrier same) rows _ = _ from moveMap (carrier same) Fact _ _]
    exact List.map_congr_left (fun x _ => instFact same σ x)
  simp only [Rule.inst,instanceIn,mapRows]

private def sequenceIn (same : SameLanguage a b) (seq : StepSequence F P a.equations) : StepSequence F P b.equations :=
  seq.map (fun st => (instanceIn same st.1,move (carrier same) counts st.2))

private theorem balance {α β : Type} (eq : α = β) (S S' : counts α) (ps cs : rows α)
    (update : S' = (S.diff (Multiset.ofList (ps.filter (fun f => !f.persistent)))).union (Multiset.ofList cs))
    (linear : (Multiset.ofList (ps.filter (fun f => !f.persistent))).Sub S)
    (pers : ∀ f, (Multiset.ofList (ps.filter (·.persistent))).toSet f → S.toSet f) :
    let s := move eq counts S
    let l := move eq rows ps
    move eq counts S' = (s.diff (Multiset.ofList (l.filter (fun f => !f.persistent)))).union (Multiset.ofList (move eq rows cs)) ∧
    (Multiset.ofList (l.filter (fun f => !f.persistent))).Sub s ∧
    (∀ f, (Multiset.ofList (l.filter (·.persistent))).toSet f → s.toSet f) := by
  cases eq
  exact ⟨update,linear,pers⟩

private theorem steps [PubConst P] (same : SameLanguage a b) {ra rb : List Rule} (rules : ra ⊆ rb)
    {st : State F P a.equations} {seq : StepSequence F P a.equations} (ok : followsSteps a ra st seq) :
    followsSteps b rb (move (carrier same) counts st) (sequenceIn same seq) := by
  induction seq generalizing st with
  | nil => trivial
  | cons h tail ih =>
    obtain ⟨⟨⟨r,mem,σ,srt,inst⟩,update,linear,pers⟩,later⟩ := ok
    have mem' : r ∈ rb ++ [freshRule] := List.mem_append.mpr ((List.mem_append.mp mem).imp (fun m => rules m) id)
    refine ⟨⟨⟨r,mem',σ,(sorted same σ).mp srt,?_⟩,?_⟩,ih later⟩
    · exact (congrArg (instanceIn same) inst).trans (instRule same σ r)
    · exact balance (carrier same) st h.2 h.1.premises h.1.conclusions update linear pers

private theorem moveBack {α β : Type} (eq : α = β) (f : Type → Type) (x : f α) :
    move eq.symm f (move eq f x) = x := by cases eq; rfl

private def restoreInstance (same : SameLanguage a b) (g : GroundRuleInstance F P b.equations) :
    GroundRuleInstance F P a.equations :=
  ⟨move (carrier same).symm rows g.premises, move (carrier same).symm rows g.actions,
    move (carrier same).symm rows g.conclusions⟩

private theorem restore (same : SameLanguage a b) (g : GroundRuleInstance F P a.equations) :
    restoreInstance same (instanceIn same g) = g := by
  have go (ps : rows (MsgE F P a.equations)) := moveBack (carrier same) rows ps
  simp only [restoreInstance, instanceIn, go]

private theorem freshRows {α β : Type} (eq : α = β) (n : α) :
    move eq rows [⟨"Fr", false, [n]⟩] = [⟨"Fr", false, [move eq id n]⟩] := by cases eq; rfl

private theorem emptyRows {α β : Type} (eq : α = β) : move eq rows [] = [] := by cases eq; rfl

private theorem emptyState {α β : Type} (eq : α = β) :
    move eq counts Multiset.empty = Multiset.empty := by cases eq; rfl

private theorem freshness (same : SameLanguage a b) (seq : StepSequence F P a.equations)
    (unique : freshValuesUnique seq) : freshValuesUnique (sequenceIn same seq) := by
  intro i j n hi hj
  have atIndex (k : Nat) (found : ((sequenceIn same seq)[k]?.map Prod.fst) = some (freshInst n)) :
      seq[k]?.map Prod.fst = some (freshInst (move (carrier same).symm id n)) := by
    cases hk : seq[k]? with
    | none => simp [sequenceIn,List.getElem?_map,hk] at found
    | some st =>
      simp only [sequenceIn, List.getElem?_map, hk, Option.map_some, Option.some.injEq] at found
      have back := congrArg (restoreInstance same) found
      rw [restore] at back
      simp only [restoreInstance, freshInst, emptyRows, freshRows] at back
      exact congrArg some back
  exact unique i j _ (atIndex i hi) (atIndex j hj)

private theorem moveActionSet {α β : Type} (eq : α = β) (ps : rows α) (rest : observations α) :
    move eq observations ((fun f => f ∈ ps) :: rest) =
    (fun f => f ∈ move eq rows ps) :: move eq observations rest := by cases eq; rfl

private theorem emptyTrace {α β : Type} (eq : α = β) : move eq observations [] = [] := by cases eq; rfl

private theorem traceIn (same : SameLanguage a b) (seq : StepSequence F P a.equations) :
    traceOf (sequenceIn same seq) = move (carrier same) observations (traceOf seq) := by
  induction seq with
  | nil => exact (emptyTrace _).symm
  | cons st rest ih =>
    change (fun f => f ∈ move (carrier same) rows st.1.actions) :: traceOf (sequenceIn same rest) =
      move (carrier same) observations ((fun f => f ∈ st.1.actions) :: traceOf rest)
    rw [moveActionSet, ih]

private def occurs {α : Type} (tr : observations α) (f : Fact α) (q : Rat) : Prop :=
  ∃ k : Nat, q = k ∧ (1 ≤ k ∧ k ≤ tr.length) ∧ (tr[k-1]?).getD (fun _ => False) f

private theorem moveOccurrence {α β : Type} (eq : α = β) (tr : observations α) (f : Fact α) (q : Rat) :
    occurs tr f q ↔ occurs (move eq observations tr) (move eq Fact f) q := by cases eq; rfl

private theorem satisfaction [PubConst P] (same : SameLanguage a b) (tr : Trace F P a.equations)
    (θ : Valuation F P) (φ : Formula) :
    Sat a tr θ φ ↔ Sat b (move (carrier same) observations tr) θ φ := by
  induction φ generalizing θ with
  | action f i =>
    simp only [Sat, ← instFact same θ.msg f]
    exact moveOccurrence _ tr _ _
  | eq => exact equal same _ _
  | subterm => exact subterms same _ _
  | all v f ih | ex v f ih => cases v <;> simp only [Sat, domain same, ih]
  | _ => first | rfl | simp_all only [Sat]

private theorem models [PubConst P] (same : SameLanguage a b) (tr : Trace F P a.equations) (φ : Formula) :
    Models a tr φ ↔ Models b (move (carrier same) observations tr) φ :=
  forall_congr' (fun θ => imp_congr (sorted same θ.msg) (satisfaction same tr θ φ))

/-- A universally quantified trace formula transfers along rule inclusion even
when declarations or equations were reordered in the two source files. -/
theorem of_rule_subset [PubConst P] {small large : Theory} {L : Lemma}
    (proof : Holds F P large L) (same : SameLanguage small.sig large.sig)
    (rules : small.protocolAndDeductionRules ⊆ large.protocolAndDeductionRules)
    (restrictions : large.restrictions ⊆ small.restrictions)
    (universal : L.traceQuantifier = .allTraces) : Holds F P small L := by
  simp only [Holds, universal] at proof ⊢
  rintro tr ⟨⟨ex, ⟨empty, valid, unique⟩, rfl⟩, admits⟩
  apply (models same ex.trace L.formula).mpr
  apply proof
  refine ⟨⟨⟨move (carrier same) counts ex.init, sequenceIn same ex.seq⟩,
    ⟨?_, steps same rules valid, freshness same ex.seq unique⟩, traceIn same ex.seq⟩,
    fun f hf => (models same ex.trace f).mp (admits f (restrictions hf))⟩
  change move (carrier same) counts ex.init = _
  rw [show ex.init = _ from empty, emptyState]

end ReorderedSignature
end Tamarin.Semantics
