import Tamarin.DSL.Values
import Tamarin.Semantics.Lemmas
import Tamarin.Semantics.Restrictions

/-! Check concrete executions on syntactic ground facts, then interpret them in the
book's semantics. Matching syntactically is sufficient for matching modulo equations.
Linear premises consume an occurrence each, while persistent premises may share one. -/

namespace Tamarin.Semantics.GroundExecution

abbrev Message := Msg FV PV
abbrev RawFact := Fact Message

def instantiate (θ : GSubst FV PV) (f : Fact TheoryTerm) : RawFact :=
  ⟨f.name, f.persistent, f.args.map (Term.inst θ)⟩

def quotientFact (E : List Equation) (f : RawFact) : GFact FV PV E :=
  ⟨f.name, f.persistent, f.args.map (Msg.cls E)⟩

theorem quotient_instantiate (E : List Equation) (θ : GSubst FV PV) (f : Fact TheoryTerm) :
    quotientFact E (instantiate θ f) = f.inst E θ := by
  simp [quotientFact, instantiate, Fact.inst, List.map_map, Function.comp_def]

/-- A rule application supplies its membership and a well-sorted ground substitution. -/
structure Application (T : Theory) where
  rule : Rule
  member : rule ∈ T.protocolAndDeductionRules ++ [freshRule]
  subst : GSubst FV PV
  sorted : subst.RespectsSorts T.sig

variable {T : Theory}

/-- Use a protocol rule by its position in the source theory. -/
def protocol (T : Theory) (k : Nat) (hk : k < T.rules.length)
    (θ : GSubst FV PV) (hθ : θ.RespectsSorts T.sig) : Application T :=
  ⟨T.rules[k], List.mem_append_left _ (List.mem_append_left _ (List.getElem_mem hk)), θ, hθ⟩

/-- Substitutions for executions that bind message variables to names. -/
inductive Atom where
  | fresh (n : Nat)
  | pub (s : String)

def Atom.message : Atom → Message
  | .fresh n => .fresh n
  | .pub s => .pub s.toUTF8

structure Names where
  messages : List (String × Atom) := []
  fresh : List (String × Nat) := []
  publicNames : List (String × String) := []

def Names.subst (b : Names) (x : Var) : Message :=
  match x.sort with
  | .msg => ((b.messages.lookup x.name).getD (.pub "")).message
  | .fresh => .fresh ((b.fresh.lookup x.name).getD 0)
  | .pub => .pub (((b.publicNames.lookup x.name).getD "").toUTF8)
  | .nat => .app BuiltinConstant.natOne []

theorem Names.sorted (b : Names) (sig : Signature) : GSubst.RespectsSorts b.subst sig := by
  intro x
  cases hs : x.sort <;> simp only [Names.subst, hs, InDomain]
  · cases (b.messages.lookup x.name).getD (.pub "") <;> constructor
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩
  · exact .one

def fresh (T : Theory) (n : Nat) : Application T :=
  let b : Names := { fresh := [("x", n)] }
  ⟨freshRule, List.mem_append_right _ (.head _), b.subst, b.sorted T.sig⟩

def Application.premises (a : Application T) := a.rule.premises.map (instantiate a.subst)
def Application.conclusions (a : Application T) := a.rule.conclusions.map (instantiate a.subst)
def Application.actions (a : Application T) := a.rule.actions.map (instantiate a.subst)
def Application.ground (a : Application T) := a.rule.inst T.sig.equations a.subst

def removeLinear (state : List RawFact) : List RawFact → Option (List RawFact)
  | [] => some state
  | f :: fs => if f ∈ state then removeLinear (state.erase f) fs else none

private theorem removeLinear_perm {state fs rest : List RawFact}
    (h : removeLinear state fs = some rest) : state.Perm (fs ++ rest) := by
  induction fs generalizing state with
  | nil => simp [removeLinear] at h; simp [h]
  | cons f fs ih =>
    simp only [removeLinear] at h
    split at h
    · exact (List.perm_cons_erase ‹_›).trans ((ih h).cons f)
    · contradiction

/-- A certificate may choose any syntactic representative of each message class
when matching premises against the current multiset. -/
structure Representatives (E : List Equation) where
  repr : Message → Message
  sound : ∀ t, Msg.cls E (repr t) = Msg.cls E t

def Representatives.identity (E : List Equation) : Representatives E := ⟨id, fun _ => rfl⟩

def Representatives.fact {E} (rep : Representatives E) (f : RawFact) : RawFact :=
  ⟨f.name, f.persistent, f.args.map rep.repr⟩

theorem Representatives.quotient_fact {E} (rep : Representatives E) (f : RawFact) :
    quotientFact E (rep.fact f) = quotientFact E f := by
  simp [quotientFact, Representatives.fact, List.map_map, Function.comp_def, rep.sound]

def Application.fireWith (a : Application T) (rep : Representatives T.sig.equations)
    (state : List RawFact) : Option (List RawFact) :=
  let premises := a.premises.map rep.fact
  if (premises.filter (·.persistent)).all (state.contains ·) then
    (removeLinear state (premises.filter (!·.persistent))).map (· ++ a.conclusions.map rep.fact)
  else none

abbrev Application.fire (a : Application T) := a.fireWith (.identity _)

noncomputable def stateOf (E : List Equation) (s : List RawFact) : State FV PV E :=
  Multiset.ofList (s.map (quotientFact E))

private theorem filter_quotient (E : List Equation) (s : List RawFact) (p : Bool → Bool) :
    (s.map (quotientFact E)).filter (fun f => p f.persistent) =
      (s.filter (fun f => p f.persistent)).map (quotientFact E) := by
  induction s with
  | nil => rfl
  | cons x xs ih => simp [List.filter_cons, quotientFact, ih]; split <;> rfl

theorem Application.fireWith_sound {rep : Representatives T.sig.equations} {a : Application T} {s s' : List RawFact}
    (h : a.fireWith rep s = some s') :
    Steps T.sig T.protocolAndDeductionRules (stateOf _ s) a.ground (stateOf _ s') := by
  let q := quotientFact T.sig.equations
  have hp : a.ground.premises = (a.premises.map rep.fact).map q := by
    simp [q, Application.ground, Application.premises, Rule.inst, List.map_map,
      Function.comp_def, rep.quotient_fact, quotient_instantiate]
  have hc : a.ground.conclusions = (a.conclusions.map rep.fact).map q := by
    simp [q, Application.ground, Application.conclusions, Rule.inst, List.map_map,
      Function.comp_def, rep.quotient_fact, quotient_instantiate]
  unfold Application.fireWith at h
  dsimp only at h
  split at h <;> try contradiction
  rename_i hall
  rw [Option.map_eq_some_iff] at h
  obtain ⟨rest, hr, rfl⟩ := h
  unfold stateOf
  rw [List.map_append, ← hc]
  apply steps_of_perm _ _ ⟨a.rule, a.member, a.subst, a.sorted, rfl⟩
  · change (s.map q).Perm (a.ground.premises.filter (!·.persistent) ++ rest.map q)
    rw [hp]
    dsimp only [q]
    rw [filter_quotient _ _ Bool.not]
    simpa [List.map_append] using (removeLinear_perm hr).map q
  · change ∀ f ∈ a.ground.premises, f.persistent = true → f ∈ s.map q
    rw [hp]
    intro f hf hpers
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hf
    apply List.mem_map_of_mem
    exact List.contains_iff_mem.mp ((List.all_eq_true.mp hall) g (List.mem_filter.mpr ⟨hg, hpers⟩))


/-- Check each step with the state left by its predecessor. -/
def executableWith (rep : Representatives T.sig.equations) (state : List RawFact) : List (Application T) → Bool
  | [] => true
  | a :: as => match a.fireWith rep state with
    | some next => executableWith rep next as
    | none => false

abbrev executable (state : List RawFact) (as : List (Application T)) :=
  executableWith (.identity _) state as

noncomputable def stepsWith (rep : Representatives T.sig.equations) (state : List RawFact) :
    List (Application T) → StepSequence FV PV T.sig.equations
  | [] => []
  | a :: as =>
    let next := (a.fireWith rep state).getD []
    (a.ground, stateOf _ next) :: stepsWith rep next as

def actionsTrace (as : List (Application T)) : Trace FV PV T.sig.equations :=
  as.map fun a f => f ∈ a.ground.actions

theorem stepsWith_trace (rep : Representatives T.sig.equations) (as : List (Application T)) (s : List RawFact) :
    traceOf (stepsWith rep s as) = actionsTrace as := by
  induction as generalizing s with
  | nil => rfl
  | cons a as ih => exact congrArg (_ :: ·) (ih _)

private theorem follows_of_executableWith {rep : Representatives T.sig.equations} {as : List (Application T)} {s : List RawFact}
    (h : executableWith rep s as = true) :
    followsSteps T.sig T.protocolAndDeductionRules (stateOf _ s) (stepsWith rep s as) := by
  induction as generalizing s with
  | nil => trivial
  | cons a as ih =>
    cases hg : a.fireWith rep s with
    | none => simp [executableWith, hg] at h
    | some next =>
      simp only [executableWith, hg] at h
      simpa only [stepsWith, hg, Option.getD_some, followsSteps] using
        And.intro (Application.fireWith_sound hg) (ih h)

private theorem stepsWith_ground (rep : Representatives T.sig.equations) (as : List (Application T)) (s : List RawFact) :
    (stepsWith rep s as).map Prod.fst = as.map Application.ground := by
  induction as generalizing s with
  | nil => rfl
  | cons a as ih => exact congrArg (_ :: ·) (ih _)

theorem isTraceWith {rep : Representatives T.sig.equations} {as : List (Application T)} (run : executableWith rep [] as = true)
    (fresh : ∀ (i j : Nat) (n : MsgE FV PV T.sig.equations), (as[i]?).map Application.ground = some (freshInst n) →
      (as[j]?).map Application.ground = some (freshInst n) → i = j) :
    IsTrace T.sig T.protocolAndDeductionRules (actionsTrace as) := by
  refine ⟨⟨stateOf _ [], stepsWith rep [] as⟩, ⟨Multiset.ofList_nil, follows_of_executableWith run, ?_⟩,
    stepsWith_trace rep as []⟩
  intro i j n hi hj
  apply fresh i j n
  all_goals rwa [← List.getElem?_map, ← stepsWith_ground rep as [], List.getElem?_map]

abbrev Application.fire_sound {a : Application T} {s s' : List RawFact}
    (h : a.fire s = some s') := Application.fireWith_sound h

noncomputable abbrev steps (state : List RawFact) (as : List (Application T)) :=
  stepsWith (.identity _) state as

theorem steps_trace (as : List (Application T)) (s : List RawFact) :
    traceOf (steps s as) = actionsTrace as := stepsWith_trace _ _ _

theorem isTrace {as : List (Application T)} (run : executable [] as = true)
    (fresh : ∀ (i j : Nat) (n : MsgE FV PV T.sig.equations), (as[i]?).map Application.ground = some (freshInst n) →
      (as[j]?).map Application.ground = some (freshInst n) → i = j) :
    IsTrace T.sig T.protocolAndDeductionRules (actionsTrace as) :=
  isTraceWith run fresh

/-- At most the first application can be a Fresh instance when every later rule
has a premise or an action. This needs no decision procedure for the equations. -/
theorem isTrace_singleFresh {a : Application T} {as : List (Application T)}
    (run : executable [] (a :: as) = true)
    (tail : as.all (fun b => !(b.rule.premises.isEmpty && b.rule.actions.isEmpty)) = true) :
    IsTrace T.sig T.protocolAndDeductionRules (actionsTrace (a :: as)) := by
  apply isTrace run
  have zero : ∀ (i : Nat) (n : MsgE FV PV T.sig.equations), ((a :: as)[i]?).map Application.ground = some (freshInst n) → i = 0 := by
    intro i n h
    cases i with
    | zero => rfl
    | succ k =>
      simp only [List.getElem?_cons_succ, Option.map_eq_some_iff] at h
      obtain ⟨b, hb, he⟩ := h
      have ok := List.all_eq_true.mp tail b (List.mem_of_getElem? hb)
      have hp := congrArg GroundRuleInstance.premises he
      have ha := congrArg GroundRuleInstance.actions he
      simp [Application.ground, Rule.inst, freshInst] at hp ha
      simp [hp, ha] at ok
  exact fun i j n hi hj => (zero i n hi).trans (zero j n hj).symm

end Tamarin.Semantics.GroundExecution
