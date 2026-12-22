import Tamarin.Semantics.MessageDeduction
import Tamarin.Semantics.ExecutionsAndTraces

/-! # Lemmas about the semantics

This file adds nothing to the book’s semantics: we're just proving things about
the rest.
-/

/-! ## Lemmas about terms
-/

namespace Tamarin.Semantics

/-! ### Terms (`Terms.lean`) -/

section Terms

variable {FreshValue PublicConstant Variable : Type}

/-- `Term.varsList` collects the variables of each term of the list, in order. -/
theorem Term.varsList_eq :
    ∀ ts : List (Term FreshValue PublicConstant Variable), Term.varsList ts = ts.flatMap Term.vars
  | [] => rfl
  | t :: ts => by rw [Term.varsList, Term.varsList_eq ts, List.flatMap_cons]

/-- A fresh value has no variables. -/
theorem Term.vars_fresh (n : FreshValue) :
    (Term.fresh n : Term FreshValue PublicConstant Variable).vars = [] := rfl

/-- A public constant has no variables. -/
theorem Term.vars_pub (p : PublicConstant) :
    (Term.pub p : Term FreshValue PublicConstant Variable).vars = [] := rfl

/-- The only variable of a variable is itself. -/
theorem Term.vars_var (x : Variable) :
    (Term.var x : Term FreshValue PublicConstant Variable).vars = [x] := rfl

/-- The variables of an application are those of its arguments, from left to right. -/
theorem Term.vars_app (f : FunctionSymbolName) (args : List (Term FreshValue PublicConstant Variable)) :
    (Term.app f args).vars = args.flatMap (fun a => a.vars) :=
  Term.varsList_eq args

end Terms

/-! ### Substitutions (`Substitutions.lean`) -/

section HomomorphicExtension

variable {FreshValue PublicConstant Variable FreshValue' PublicConstant' Variable' : Type}

/-- `Term.substList` applies `Term.subst` to each term of the list. The two are defined
together for the kernel, and this lemma lets proofs use `List.map` instead. -/
theorem Term.substList_eq (fr : FreshValue → Term FreshValue' PublicConstant' Variable')
    (pu : PublicConstant → Term FreshValue' PublicConstant' Variable')
    (σ : Variable → Term FreshValue' PublicConstant' Variable') :
    ∀ ts : List (Term FreshValue PublicConstant Variable),
      Term.substList fr pu σ ts = ts.map (Term.subst fr pu σ)
  | [] => rfl
  | t :: ts => congrArg (Term.subst fr pu σ t :: ·) (Term.substList_eq fr pu σ ts)

end HomomorphicExtension

section Instances

variable {FreshValue PublicConstant : Type}

/-- A value in the domain of a sort is a message over the signature. For the sort *nat* this
needs the built-in `natural-numbers`, since `InDomain` gives numbers to a *nat* variable in every
signature. -/
theorem InDomain.built {sig : Signature} {s : MSort} {m : Msg FreshValue PublicConstant}
    (h : InDomain sig s m) (enabled : s = .nat → sig.nat = true) : m.Built sig := by
  cases s with
  | msg => exact h
  | nat => exact .nat m (enabled rfl) h
  | fresh => obtain ⟨n, rfl⟩ := h; exact .fresh n
  | pub => obtain ⟨p, rfl⟩ := h; exact .pub p

variable [PubConst PublicConstant]

/-- Instantiating a variable gives its value under the substitution. -/
theorem Term.inst_var (θ : GSubst FreshValue PublicConstant) (x : Var) :
    (Term.var x : TheoryTerm).inst θ = θ x := rfl

/-- Instantiating a quoted constant gives the public constant that `PubConst.const` assigns
to its text. -/
theorem Term.inst_pub (θ : GSubst FreshValue PublicConstant) (s : String) :
    (Term.pub s : TheoryTerm).inst θ = .pub (PubConst.const s) := rfl

/-- Instantiation keeps the function symbol and instantiates the arguments. -/
theorem Term.inst_app (θ : GSubst FreshValue PublicConstant) (f : FunctionSymbolName)
    (args : List TheoryTerm) : (Term.app f args : TheoryTerm).inst θ = .app f (args.map (fun a => a.inst θ)) :=
  congrArg (Term.app f) (Term.substList_eq _ _ _ args)

end Instances

/-! ### Term equality (`TermEquality.lean`) -/

section Equality

variable {FreshValue PublicConstant : Type}

/-- The instance of the equation variable `xn` is `θ n`. -/
theorem EquationTerm.inst_var (θ : Nat → Msg FreshValue PublicConstant) (n : Nat) :
    EquationTerm.inst θ (.var n) = θ n := rfl

/-- The instance of an application in an equation keeps the symbol and instantiates the
arguments. -/
theorem EquationTerm.inst_app (θ : Nat → Msg FreshValue PublicConstant)
    (f : FunctionSymbolName) (ps : List EquationTerm) :
    EquationTerm.inst θ (.app f ps) = .app f (ps.map (fun p => EquationTerm.inst θ p)) :=
  congrArg (Term.app f) (Term.substList_eq _ _ _ ps)

/-- Two messages have the same class iff they are equal modulo E. This turns an equality of
ground facts into equalities modulo E of their arguments. -/
theorem Msg.cls_eq_iff {E : List Equation} {s t : Msg FreshValue PublicConstant} :
    s.cls E = t.cls E ↔ EqE E s t :=
  ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩

/-- Ground derivations for all generators of `E` transport its entire congruence to `F`. -/
theorem EqE.of_instances {E F : List Equation}
    (laws : ∀ e ∈ E, ∀ θ : Nat → Msg FreshValue PublicConstant, EqE F (e.lhs.inst θ) (e.rhs.inst θ))
    {a b : Msg FreshValue PublicConstant} (h : EqE E a b) : EqE F a b := by
  induction h with
  | refl => exact .refl _
  | symm _ ih => exact ih.symm
  | trans _ _ ih ih' => exact ih.trans ih'
  | cong f pre post _ ih => exact .cong f pre post ih
  | inst he θ => exact laws _ he θ

/-- Adding axioms preserves ground equality. -/
theorem EqE.mono {E F : List Equation} (inc : ∀ e ∈ E, e ∈ F)
    {a b : Msg FreshValue PublicConstant} (h : EqE E a b) : EqE F a b :=
  h.of_instances fun e he θ => .inst (inc e he) θ

/-! ### Equality without equations

“Without equational theories, we are simply specifying a free term algebra, which is where two
terms are equal if and only if they are syntactically identical.”
-/

/-- Without equations, equality modulo E is syntactic equality: the free term algebra of the
book’s §“Term equality and equational theories”. -/
theorem EqE.eq_of_nil {a b : Msg FreshValue PublicConstant} (h : EqE [] a b) : a = b := by
  induction h with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | cong f pre post _ ih => rw [ih]
  | inst he => cases he

/-- Without equations, messages with the same class are the same message. -/
theorem cls_nil_inj {a b : Msg FreshValue PublicConstant} (h : a.cls [] = b.cls []) : a = b :=
  EqE.eq_of_nil (Quotient.exact h)

/-- Without equations, the classes of two messages are equal iff the messages are. A `simp`
lemma for theories that have no equations. -/
@[simp] theorem cls_nil_eq_iff {a b : Msg FreshValue PublicConstant} : a.cls [] = b.cls [] ↔ a = b :=
  ⟨cls_nil_inj, fun h => h ▸ rfl⟩

end Equality

/-! ### Equation terms as terms of a theory (`MessageDeduction.lean`) -/

/-- As a term of a theory, the equation variable `xn` is the message variable `yn`
(`equationVar`). -/
theorem EquationTerm.term_var (n : Nat) :
    EquationTerm.term (.var n) = .var (equationVar n) := rfl

/-- As a term of a theory, an application in an equation keeps the symbol and translates the
arguments. -/
theorem EquationTerm.term_app (f : FunctionSymbolName) (ps : List EquationTerm) :
    EquationTerm.term (.app f ps) = .app f (ps.map (fun p => EquationTerm.term p)) :=
  congrArg (Term.app f) (Term.substList_eq _ _ _ ps)

end Tamarin.Semantics

/-! ## Lemmas about multisets

We prove facts about the multisets of `Multiset.lean` that proofs about states use: how `ofList`
treats the empty list, appending and permutations, how union, difference and inclusion behave
with the empty multiset and with each other, and that `toSet (ofList l)` is membership in `l`.
-/

namespace Tamarin.Semantics

namespace Multiset

variable {α : Type}

/-- The count of an element in `ofList l` is the number of its occurrences in `l`. -/
theorem ofList_apply (l : List α) (a : α) :
    ofList l a = (open Classical in l.count a) := rfl

/-- The multiset of the empty list is the empty multiset. -/
theorem ofList_nil : (ofList [] : Multiset α) = empty := by
  funext a; simp [ofList, empty]

/-- Appending lists is the union of their multisets. -/
theorem ofList_append (l m : List α) : ofList (l ++ m) = (ofList l).union (ofList m) := by
  funext a; simp [ofList, union, List.count_append]

open Classical in
/-- Lists that are permutations of each other give the same multiset, so the order in which a
state is written down does not matter. -/
theorem ofList_perm {l m : List α} (h : l.Perm m) : ofList l = ofList m := by
  funext a; simp only [ofList]; exact h.count_eq a

/-- The empty multiset is a right unit of union. -/
theorem union_empty (S : Multiset α) : S.union empty = S := by
  funext a; simp [union, empty]

/-- The empty multiset is a left unit of union. -/
theorem empty_union (S : Multiset α) : empty.union S = S := by
  funext a; simp [union, empty]

/-- Removing a multiset from itself leaves nothing. -/
theorem diff_self (S : Multiset α) : S.diff S = empty := by
  funext a; simp [diff, empty]

/-- Nothing can be removed from the empty multiset. -/
theorem empty_diff (S : Multiset α) : empty.diff S = empty := by
  funext a; simp [diff, empty]

/-- Every multiset is included in itself. -/
theorem sub_refl (S : Multiset α) : S.Sub S := fun _ => Nat.le_refl _

/-- Removing the empty multiset changes nothing. -/
theorem diff_empty (S : Multiset α) : S.diff empty = S := by
  funext a; simp [diff, empty]

/-- Removing `T` from `T ∪♯ S` leaves `S`: a step that consumes exactly the linear premises
it finds in front of the state leaves the rest. -/
theorem union_diff_cancel_left (S T : Multiset α) : (T.union S).diff T = S := by
  funext a; simp [union, diff]

/-- A multiset is included in its union with another multiset on the right. -/
theorem sub_union_left (S T : Multiset α) : T.Sub (T.union S) := by
  intro a; simp [union]

/-- Removing `T` from `S ∪♯ T` leaves `S`. -/
theorem union_diff_cancel_right (S T : Multiset α) : (S.union T).diff T = S := by
  funext a; simp [union, diff]

/-- A multiset is included in its union with another multiset on the left. -/
theorem sub_union_right (S T : Multiset α) : T.Sub (S.union T) := by
  intro a; simp [union]

/-- The empty multiset is included in every multiset, so a rule without linear premises can
always meet the third condition of `Steps`. -/
theorem empty_sub (S : Multiset α) : (empty : Multiset α).Sub S := by
  intro a; simp [empty]

/-- The set of `ofList l` is membership in `l`. It reduces the condition of `Steps` on
persistent premises to membership in a list. -/
theorem toSet_ofList {l : List α} {a : α} : (ofList l).toSet a ↔ a ∈ l := by
  simp [toSet, ofList, List.count_pos_iff]

/-- The empty multiset has no elements. -/
theorem not_toSet_empty (a : α) : ¬ (empty : Multiset α).toSet a := by
  simp [toSet, empty]

end Multiset

end Tamarin.Semantics

/-! ## Lemmas about executions

We prove facts about the steps and executions of `Transitions.lean` and
`ExecutionsAndTraces.lean` that proofs about executions use, with two auxiliary definitions:
`ChainTo sig R S seq S'` says that `seq` leads from `S` to `S'` (`followsSteps` with a final
state), and `FreshOf seq n` that a step of `seq` generates `n`. Two step sequences compose
(`ChainTo.append`), and two valid step sequences preserve freshness when their generated values
are disjoint (`freshValuesUnique.append`). A step is easiest to justify when the state is a list
of facts (`steps_of_perm`, `steps_fresh'`).
-/

set_option linter.unusedSectionVars false

namespace Tamarin.Semantics

section Runs

variable {FreshValue PublicConstant : Type} [PubConst PublicConstant] {E : List Equation} {sig : Signature}

/-- `ChainTo sig R S seq S'` states that the steps of `seq` lead from the state `S` to the
state `S'`. It is `followsSteps` with the final state named, which lets two sequences be
composed. It is not a notion of the book. -/
def ChainTo (sig : Signature) (R : List Rule) :
    State FreshValue PublicConstant E →
    StepSequence FreshValue PublicConstant E →
    State FreshValue PublicConstant E → Prop
  | S, [], S' => S = S'
  | S, (g, S1) :: rest, S' => Steps sig R S g S1 ∧ ChainTo sig R S1 rest S'

/-- A sequence that leads from `S` to `S1` and one that leads from `S1` to `S2` compose. -/
theorem ChainTo.append {R : List Rule} :
    ∀ {S S1 S2 : State FreshValue PublicConstant E}
    {a b : StepSequence FreshValue PublicConstant E},
    ChainTo sig R S a S1 → ChainTo sig R S1 b S2 → ChainTo sig R S (a ++ b) S2
  | _, _, _, [], _, h1, h2 => by simp only [ChainTo] at h1; subst h1; exact h2
  | _, _, _, (g, S') :: a, _, h1, h2 => ⟨h1.1, ChainTo.append h1.2 h2⟩

/-- A sequence that leads from `S` to some state satisfies condition (E2) from `S`. -/
theorem ChainTo.chain {R : List Rule} :
    ∀ {S S' : State FreshValue PublicConstant E}
    {seq : StepSequence FreshValue PublicConstant E},
    ChainTo sig R S seq S' → followsSteps sig R S seq
  | _, _, [], _ => trivial
  | _, _, (g, S1) :: rest, h => ⟨h.1, ChainTo.chain h.2⟩

/-- One step of `steps(R)` is a sequence of length one. -/
theorem ChainTo.single {R : List Rule} {S S' : State FreshValue PublicConstant E} {g : GroundRuleInstance FreshValue PublicConstant E}
    (h : Steps sig R S g S') : ChainTo sig R S [(g, S')] S' := ⟨h, rfl⟩

/-- `FreshOf seq n` states that some step of `seq` is the instance of the Fresh rule that
generates `n`. It is not a notion of the book; it states the side condition under which two
sequences can be appended without violating (E3). -/
def FreshOf (seq : StepSequence FreshValue PublicConstant E)
    (n : MsgE FreshValue PublicConstant E) : Prop :=
  ∃ i : Nat, (seq[i]?.map Prod.fst) = some (freshInst n)

/-- The empty sequence satisfies condition (E3). -/
theorem freshValuesUnique.nil :
    freshValuesUnique ([] : StepSequence FreshValue PublicConstant E) := by
  intro i j n hi; simp at hi

/-- Two sequences that each satisfy (E3) and generate no common fresh value satisfy (E3)
together. -/
theorem freshValuesUnique.append {a b : StepSequence FreshValue PublicConstant E}
    (ha : freshValuesUnique a) (hb : freshValuesUnique b)
    (hd : ∀ n, FreshOf a n → FreshOf b n → False) : freshValuesUnique (a ++ b) := by
  intro i j n hi hj
  have split : ∀ k, (((a ++ b)[k]?).map Prod.fst) = some (freshInst n) →
      (k < a.length ∧ ((a[k]?).map Prod.fst) = some (freshInst n)) ∨
      (a.length ≤ k ∧ ((b[k - a.length]?).map Prod.fst) = some (freshInst n)) := by
    intro k hk
    rcases Nat.lt_or_ge k a.length with h | h
    · exact .inl ⟨h, by rwa [List.getElem?_append_left h] at hk⟩
    · exact .inr ⟨h, by rwa [List.getElem?_append_right h] at hk⟩
  rcases split i hi with ⟨hi1, hi2⟩ | ⟨hi1, hi2⟩ <;> rcases split j hj with ⟨hj1, hj2⟩ | ⟨hj1, hj2⟩
  · exact ha i j n hi2 hj2
  · exact (hd n ⟨i, hi2⟩ ⟨_, hj2⟩).elim
  · exact (hd n ⟨j, hj2⟩ ⟨_, hi2⟩).elim
  · have := hb _ _ n hi2 hj2; omega

/-- A value that an appended sequence generates is generated by one of its two parts. -/
theorem FreshOf.append {a b : StepSequence FreshValue PublicConstant E}
    {n : MsgE FreshValue PublicConstant E}
    (h : FreshOf (a ++ b) n) : FreshOf a n ∨ FreshOf b n := by
  obtain ⟨k, hk⟩ := h
  rcases Nat.lt_or_ge k a.length with h | h
  · exact .inl ⟨k, by rwa [List.getElem?_append_left h] at hk⟩
  · exact .inr ⟨k - a.length, by rwa [List.getElem?_append_right h] at hk⟩

/-- The trace of an appended sequence is the two traces appended. -/
theorem traceOf_append (a b : StepSequence FreshValue PublicConstant E) :
    traceOf (a ++ b) = traceOf a ++ traceOf b := by simp [traceOf]

/-- A trace has one entry for each step, also for a step without actions. -/
theorem traceOf_length (a : StepSequence FreshValue PublicConstant E) :
    (traceOf a).length = a.length := by
  simp [traceOf]

/-- At a position of the first trace, an appended trace has the entry of the first trace. -/
theorem Trace.at_append_left (tr tr' : Trace FreshValue PublicConstant E) {k : Nat} (h1 : 1 ≤ k) (h2 : k ≤ tr.length) :
    (tr ++ tr').at k = tr.at k := by
  simp only [Trace.at]
  rw [List.getElem?_append_left (by omega)]

/-- Beyond the first trace, an appended trace has the entries of the second trace, with the
position shifted by the length of the first. -/
theorem Trace.at_append_right (tr tr' : Trace FreshValue PublicConstant E) {k : Nat} (h : tr.length < k) :
    (tr ++ tr').at k = tr'.at (k - tr.length) := by
  simp only [Trace.at]
  rw [List.getElem?_append_right (by omega)]
  congr 2; omega

/-- At a position `k` of the trace, counted from 1, the actions are those of the `k`-th rule
instance of the sequence. -/
theorem traceOf_at (seq : StepSequence FreshValue PublicConstant E)
    {k : Nat} (h1 : 1 ≤ k)
    (h2 : k ≤ seq.length) (f : GFact FreshValue PublicConstant E) :
    (traceOf seq).at k f ↔ f ∈ (seq[k - 1]'(by omega)).1.actions := by
  simp only [Trace.at, traceOf, List.getElem?_map, List.getElem?_eq_getElem (show k - 1 < seq.length by omega),
    Option.map_some, Option.getD_some]

/-- For a state presented as a list, a permutation can expose the linear premises up front.
The remaining facts carry over to the next state. -/
theorem steps_of_perm (R : List Rule) (g : GroundRuleInstance FreshValue PublicConstant E) (hg : IsGroundInstance sig (R ++ [freshRule]) g)
    (M L : List (GFact FreshValue PublicConstant E)) (hL : L.Perm (g.premises.filter (fun f => !f.persistent) ++ M))
    (hpers : ∀ f ∈ g.premises, f.persistent = true → f ∈ L) :
    Steps sig R (Multiset.ofList L) g (Multiset.ofList (M ++ g.conclusions)) := by
  have hS : Multiset.ofList L = (lfacts g.premises).union (Multiset.ofList M) := by
    rw [Multiset.ofList_perm hL, Multiset.ofList_append]; rfl
  refine ⟨hg, ?_, ?_, ?_⟩
  · rw [hS, Multiset.union_diff_cancel_left, Multiset.ofList_append]
  · rw [hS]; exact Multiset.sub_union_left _ _
  · intro f hf
    rw [Multiset.toSet_ofList]
    have : f ∈ g.premises.filter (fun f => f.persistent) := by
      simpa [pfacts, Multiset.toSet_ofList] using hf
    simp only [List.mem_filter] at this
    exact hpers f this.1 this.2

/-- The Fresh rule can fire in every state, for every fresh value: it adds `Fr(n)` to a state
presented as a list. Uniqueness of the generated values is condition (E3) and is not checked
here. -/
theorem steps_fresh' (R : List Rule) (n : Msg FreshValue PublicConstant) (hn : ∃ k, n = .fresh k) (L : List (GFact FreshValue PublicConstant E)) :
    Steps sig R (Multiset.ofList L) (freshInst (n.cls E)) (Multiset.ofList (L ++ [⟨"Fr", false, [n.cls E]⟩])) := by
  obtain ⟨k, rfl⟩ := hn
  refine steps_of_perm R _ ?_ L L (by simp [freshInst]) (by simp [freshInst])
  refine ⟨freshRule, by simp, fun x => match x.sort with
    | .fresh => .fresh k
    | .pub => (.pub (PubConst.const "") : Msg FreshValue PublicConstant)
    | .nat => .app BuiltinConstant.natOne []
    | .msg => .fresh k, ?_, ?_⟩
  · intro x
    cases h : x.sort <;> simp [h, InDomain, Msg.IsNat.one, Msg.Built.fresh]
  · simp [freshInst, freshRule, Rule.inst, Fact.inst, Term.inst_var]

end Runs

end Tamarin.Semantics
