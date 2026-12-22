/-
  Tests of the transcription of the book's semantics (`Tamarin/Semantics/`), on the
  book's own examples:
  * guardedness: examples from “Common Workflows”, §“Guardedness of lemmas”,
    and additional cases with equation guards;
  * executions EX1 and EX2 (§"Executions and traces"), and a sequence that violates (E3);
  * the example of §"Executions and traces" on actions and traces, with two formulas;
  * destructors, which the book does not have: the deduction rules with the destructor
    `sdec`, and a deconstruction step (design document D238);
  * the built-in `multiset`: its equations, and a step that takes an element of a multiset
    (design document D344);
  * the subterm relation `<<` on two examples without rewriting rules (more examples are in
    `TamarinTests/SemanticsSubtermTests.lean`).

  Fresh values are natural numbers (`n1` is `.fresh 1`) and public constants are strings.
-/
import Tamarin.Semantics
import Tamarin.Proofs.DiffieHellman

namespace Tamarin.Semantics.Tests

open Tamarin.Semantics

instance : PubConst String := ⟨id⟩

@[simp] theorem const_string (s : String) : (PubConst.const s : String) = s := rfl

set_option linter.unusedSimpArgs false

/-! ## Notation for the tests -/

abbrev M := Msg Nat String
abbrev GF := GFact Nat String []

def mv (n : String) : Var := ⟨n, .msg⟩
def v (n : String) : TheoryTerm := .var (mv n)
def fr (n : String) : TheoryTerm := .var ⟨n, .fresh⟩
def pv (n : String) : TheoryTerm := .var ⟨n, .pub⟩
def lf (name : String) (args : List TheoryTerm) : Fact TheoryTerm := ⟨name, false, args⟩
def pf (name : String) (args : List TheoryTerm) : Fact TheoryTerm := ⟨name, true, args⟩

/-- A ground fact without equations. -/
def gf (name : String) (persistent : Bool) (args : List M) : GF :=
  ⟨name, persistent, args.map (Msg.cls [])⟩

/-- A substitution that maps all variables of one sort to one value; a variable of sort
    `nat` has the value `%1`. -/
def θc (n : Nat) (p : String) (m : M) : GSubst Nat String := fun x =>
  match x.sort with
  | .fresh => .fresh n
  | .pub => .pub p
  | .nat => .app "%1" []
  | .msg => m

theorem θc_sorts {sig : Signature} (n : Nat) (p : String) {m : M} (hm : m.Built sig) :
    (θc n p m).RespectsSorts sig := by
  intro x
  cases hx : x.sort <;> simp [InDomain, θc, hx, hm, Msg.IsNat.one]

/-! ## Guardedness of lemmas -/

/-- `All x #i. Finished(x)@#i ==> Ex #j. Start(x)@#j` -/
def guardedLemma : Formula :=
  .all (.msg (mv "x")) (.all (.time ⟨"i"⟩)
    (.imp (.action (lf "Finished" [v "x"]) ⟨"i"⟩) (.ex (.time ⟨"j"⟩) (.action (lf "Start" [v "x"]) ⟨"j"⟩))))

/-- `All x y #i. Finished(x)@#i ==> Ex #j. Start(x)@#j`: `y` is unused. -/
def notGuardedUnusedVariable : Formula :=
  .all (.msg (mv "x")) (.all (.msg (mv "y")) (.all (.time ⟨"i"⟩)
    (.imp (.action (lf "Finished" [v "x"]) ⟨"i"⟩) (.ex (.time ⟨"j"⟩) (.action (lf "Start" [v "x"]) ⟨"j"⟩)))))

/-- `All x #i #j. Finished(x)@#i ==> Start(x)@#j`: `#j` is quantified in the wrong place. -/
def notGuardedQuantifiedInWrongPlace : Formula :=
  .all (.msg (mv "x")) (.all (.time ⟨"i"⟩) (.all (.time ⟨"j"⟩)
    (.imp (.action (lf "Finished" [v "x"]) ⟨"i"⟩) (.action (lf "Start" [v "x"]) ⟨"j"⟩))))

#guard guardedLemma.guarded
#guard !notGuardedUnusedVariable.guarded
#guard !notGuardedQuantifiedInWrongPlace.guarded

/-- `All x y #i. A(x)@#i & y = h(x) ==> B(y)@#i`: `y` is guarded by the equation. -/
def guardedByEquation : Formula :=
  .all (.msg (mv "x")) (.all (.msg (mv "y")) (.all (.time ⟨"i"⟩)
    (.imp (.and (.action (lf "A" [v "x"]) ⟨"i"⟩) (.eq (v "y") (.app "h" [v "x"])))
      (.action (lf "B" [v "y"]) ⟨"i"⟩))))

/-- `All y. y = 'c' ==> ⊤`: the equation's other side has no variables. -/
def guardedByConstant : Formula :=
  .all (.msg (mv "y")) (.imp (.eq (v "y") (.pub "c")) .true)

/-- `Ex x y. x = y & ⊤`: neither side of the equation is guarded. -/
def notGuardedEquation : Formula :=
  .ex (.msg (mv "x")) (.ex (.msg (mv "y")) (.and (.eq (v "x") (v "y")) .true))

/-- `All x. x = 'c' & ⊤`: a universal quantifier needs an implication. -/
def notGuardedNoImplication : Formula :=
  .all (.msg (mv "x")) (.and (.eq (v "x") (.pub "c")) .true)

/-- `not (Ex #i. A('c')@#i & not (Ex #j. #j < #i & B('c')@#j))`: nested, under negation. -/
def guardedNested : Formula :=
  .not (.ex (.time ⟨"i"⟩) (.and (.action (lf "A" [.pub "c"]) ⟨"i"⟩)
    (.not (.ex (.time ⟨"j"⟩) (.and (.tless ⟨"j"⟩ ⟨"i"⟩) (.action (lf "B" [.pub "c"]) ⟨"j"⟩))))))

/-- `Ex #i. #i < #i & ⊤`: an ordering is not a guard. -/
def notGuardedLess : Formula :=
  .ex (.time ⟨"i"⟩) (.and (.tless ⟨"i"⟩ ⟨"i"⟩) .true)

#guard guardedByEquation.guarded
#guard guardedByConstant.guarded
#guard !notGuardedEquation.guarded
#guard !notGuardedNoImplication.guarded
#guard guardedNested.guarded
#guard !notGuardedLess.guarded

/-! ## Executions EX1 and EX2 (§"Executions and traces")

    [ Fr(~x) ]  --[]-> [ S(~x,$A), !T(~x) ]
    [ S(x, $A) ] --[]-> [ ]
    [ !T(x) ]    --[]-> [ S(H(x), 'chain') ]                                          -/

/-- The signature of EX1 and EX2: the function symbol `H` of arity 1. -/
def exSig : Signature := { funs := [⟨"H", 1, false⟩] }

def exRules : List Rule :=
  [ { name := "R1", premises := [lf "Fr" [fr "x"]], actions := [],
      conclusions := [lf "S" [fr "x", pv "A"], pf "T" [fr "x"]] },
    { name := "R2", premises := [lf "S" [v "x", pv "A"]], actions := [], conclusions := [] },
    { name := "R3", premises := [pf "T" [v "x"]], actions := [],
      conclusions := [lf "S" [.app "H" [v "x"], .pub "chain"]] } ]

def n (k : Nat) : M := .fresh k

def frF (k : Nat) : GF := gf "Fr" false [n k]
def sF (a b : M) : GF := gf "S" false [a, b]
def tF (a : M) : GF := gf "T" true [a]

/-- EX1:
    [ [], []--[]->[Fr(n1)], [Fr(n1)], [Fr(n1)]--[]->[S(n1,'Alex'),!T(n1)],
      [S(n1,'Alex'),!T(n1)], [!T(n1)]--[]->[S(H(n1),'chain')],
      [S(n1,'Alex'),!T(n1),S(H(n1),'chain')] ]                                         -/
noncomputable def ex1 : Execution Nat String [] where
  init := Multiset.empty
  seq :=
    [ (freshInst ((n 1).cls []), Multiset.ofList [frF 1]),
      (⟨[frF 1], [], [sF (n 1) (.pub "Alex"), tF (n 1)]⟩,
        Multiset.ofList [sF (n 1) (.pub "Alex"), tF (n 1)]),
      (⟨[tF (n 1)], [], [sF (.app "H" [n 1]) (.pub "chain")]⟩,
        Multiset.ofList [sF (n 1) (.pub "Alex"), tF (n 1), sF (.app "H" [n 1]) (.pub "chain")]) ]

/-- A Fresh step from a state `S` to `S ∪# {Fr(n)}`. -/
theorem steps_fresh (sig : Signature) (R : List Rule) (k : Nat) (L : List GF) :
    Steps sig R (Multiset.ofList L) (freshInst ((n k).cls [])) (Multiset.ofList (L ++ [frF k])) := by
  refine ⟨⟨freshRule, by simp, θc k "" (n 0), θc_sorts _ _ (.fresh _), by simp [Rule.inst, Fact.inst, Term.inst_var, Term.inst_pub, Term.inst_app, θc, freshInst, freshRule, exRules, frF, sF, tF, gf, n, lf, pf, v, fr, pv, mv]⟩, ?_, ?_, ?_⟩
  · simp [freshInst, lfacts, Multiset.ofList_nil, Multiset.diff_empty, Multiset.ofList_append, frF, gf]
  · simp [freshInst, lfacts, Multiset.ofList_nil, Multiset.empty_sub]
  · intro f hf; simp [freshInst, pfacts, Multiset.ofList_nil, Multiset.not_toSet_empty] at hf

theorem ex1_valid : ex1.Valid exSig exRules := by
  refine ⟨rfl, ⟨?_, ?_, ?_, trivial⟩, ?_⟩
  · have h := steps_fresh exSig exRules 1 []
    simp only [Multiset.ofList_nil, List.nil_append] at h
    exact h
  · refine ⟨⟨exRules[0], by simp, θc 1 "Alex" (n 0), θc_sorts _ _ (.fresh _), by simp [Rule.inst, Fact.inst, Term.inst_var, Term.inst_pub, Term.inst_app, θc, freshInst, freshRule, exRules, frF, sF, tF, gf, n, lf, pf, v, fr, pv, mv]⟩, ?_, ?_, ?_⟩
    · simp [lfacts, frF, gf, Multiset.diff_self, Multiset.empty_union]
    · simp [lfacts, frF, gf, Multiset.sub_refl]
    · intro f hf; simp [pfacts, frF, gf, Multiset.ofList_nil, Multiset.not_toSet_empty] at hf
  · refine ⟨⟨exRules[2], by simp, θc 0 "" (n 1), θc_sorts _ _ (.fresh _), by simp [Rule.inst, Fact.inst, Term.inst_var, Term.inst_pub, Term.inst_app, θc, freshInst, freshRule, exRules, frF, sF, tF, gf, n, lf, pf, v, fr, pv, mv]⟩, ?_, ?_, ?_⟩
    · simp [lfacts, tF, gf, Multiset.ofList_nil, Multiset.diff_empty, ← Multiset.ofList_append]
    · simp [lfacts, tF, gf, Multiset.ofList_nil, Multiset.empty_sub]
    · intro f hf
      simp only [pfacts, tF, gf, List.filter, List.map, Multiset.toSet_ofList,
        List.mem_singleton] at hf ⊢
      simp [hf]
  · intro i j m hi hj
    match i, j with
    | 0, 0 => rfl
    | 0, 1 | 0, 2 | 1, _ | 2, _ => simp_all [ex1, freshInst]
    | 0, _ + 3 | _ + 3, _ => simp_all [ex1]

/-- EX2: two Fresh instances, of which only the second is consumed.
    [ [], []--[]->[Fr(n4)], [Fr(n4)], []--[]->[Fr(n5)], [Fr(n4),Fr(n5)],
      [Fr(n5)]--[]->[S(n5,'Blake'),!T(n5)], [Fr(n4),S(n5,'Blake'),!T(n5)] ]             -/
noncomputable def ex2 : Execution Nat String [] where
  init := Multiset.empty
  seq :=
    [ (freshInst ((n 4).cls []), Multiset.ofList [frF 4]),
      (freshInst ((n 5).cls []), Multiset.ofList [frF 4, frF 5]),
      (⟨[frF 5], [], [sF (n 5) (.pub "Blake"), tF (n 5)]⟩,
        Multiset.ofList [frF 4, sF (n 5) (.pub "Blake"), tF (n 5)]) ]

theorem ex2_valid : ex2.Valid exSig exRules := by
  refine ⟨rfl, ⟨?_, ?_, ?_, trivial⟩, ?_⟩
  · have h := steps_fresh exSig exRules 4 []
    simp only [Multiset.ofList_nil, List.nil_append] at h
    exact h
  · exact steps_fresh exSig exRules 5 [frF 4]
  · refine ⟨⟨exRules[0], by simp, θc 5 "Blake" (n 0), θc_sorts _ _ (.fresh _), by simp [Rule.inst, Fact.inst, Term.inst_var, Term.inst_pub, Term.inst_app, θc, exRules, frF, sF, tF, gf, n, lf, pf, v, fr, pv, mv]⟩, ?_, ?_, ?_⟩
    · have : lfacts [frF 5] = Multiset.ofList [frF 5] := by simp [lfacts, frF, gf]
      rw [this, show [frF 4, frF 5] = [frF 4] ++ [frF 5] from rfl, Multiset.ofList_append,
        Multiset.union_diff_cancel_right, ← Multiset.ofList_append]
      rfl
    · have : lfacts [frF 5] = Multiset.ofList [frF 5] := by simp [lfacts, frF, gf]
      rw [this, show [frF 4, frF 5] = [frF 4] ++ [frF 5] from rfl, Multiset.ofList_append]
      exact Multiset.sub_union_right _ _
    · intro f hf; simp [pfacts, frF, gf, Multiset.ofList_nil, Multiset.not_toSet_empty] at hf
  · intro i j m hi hj
    have key : ∀ k, (ex2.seq[k]?.map (·.1)) = some (freshInst m) →
        (k = 0 ∧ m = (n 4).cls []) ∨ (k = 1 ∧ m = (n 5).cls []) := by
      intro k hk
      match k with
      | 0 => simp [ex2, freshInst] at hk; exact Or.inl ⟨rfl, hk.symm⟩
      | 1 => simp [ex2, freshInst] at hk; exact Or.inr ⟨rfl, hk.symm⟩
      | 2 | _ + 3 => simp [ex2, freshInst] at hk
    rcases key i hi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases key j hj with ⟨rfl, h⟩ | ⟨rfl, h⟩ <;>
      simp_all [n]

/-- Two Fresh instances that produce the same `Fr(n1)` violate (E3), although each step is
    a valid step. -/
noncomputable def notE3 : Execution Nat String [] where
  init := Multiset.empty
  seq :=
    [ (freshInst ((n 1).cls []), Multiset.ofList [frF 1]),
      (freshInst ((n 1).cls []), Multiset.ofList [frF 1, frF 1]) ]

theorem notE3_chain : followsSteps exSig exRules notE3.init notE3.seq := by
  refine ⟨?_, steps_fresh exSig exRules 1 [frF 1], trivial⟩
  have h := steps_fresh exSig exRules 1 []
  simp only [Multiset.ofList_nil, List.nil_append] at h
  exact h

theorem notE3_invalid : ¬ notE3.Valid exSig exRules :=
  fun ⟨_, _, h3⟩ => absurd (h3 0 1 _ rfl rfl) (by decide)

/-! ## Actions and traces (§"Executions and traces")

    [ Fr(~x),Fr(~y) ]--[ Gen(~x),Gen(~y) ]->[ S(~x,~y) ]
    [ S(k,l)        ]--[ Flag(k)         ]->[ S(l,'')  ]                                  -/

def trRules : List Rule :=
  [ { name := "Gen", premises := [lf "Fr" [fr "x"], lf "Fr" [fr "y"]],
      actions := [lf "Gen" [fr "x"], lf "Gen" [fr "y"]], conclusions := [lf "S" [fr "x", fr "y"]] },
    { name := "Flag", premises := [lf "S" [v "k", v "l"]], actions := [lf "Flag" [v "k"]],
      conclusions := [lf "S" [v "l", .pub ""]] } ]

def genF (a : M) : GF := gf "Gen" false [a]
def flagF (a : M) : GF := gf "Flag" false [a]
def e : M := .pub ""

/-- The substitution of the rule instances below. -/
def θt (x y : Nat) (k l : M) : GSubst Nat String := fun w =>
  match w.sort with
  | .fresh => if w.name = "x" then .fresh x else .fresh y
  | .pub => .pub ""
  | .nat => .app "%1" []
  | .msg => if w.name = "k" then k else l

theorem θt_sorts {sig : Signature} (x y : Nat) {k l : M} (hk : k.Built sig) (hl : l.Built sig) :
    (θt x y k l).RespectsSorts sig := by
  intro w
  cases hw : w.sort <;> simp [InDomain, θt, hw, Msg.IsNat.one] <;> split <;> simp [hk, hl]

/-- The signature of the traces example: no function symbols. -/
def trSig : Signature := {}

/-- The book's execution, with the two Fresh instances that the book's listing leaves
    out: by definition, an execution consists of instances of `R ∪ {Fresh}`. -/
noncomputable def ex3 : Execution Nat String [] where
  init := Multiset.empty
  seq :=
    [ (freshInst ((n 9).cls []), Multiset.ofList [frF 9]),
      (freshInst ((n 7).cls []), Multiset.ofList [frF 9, frF 7]),
      (⟨[frF 9, frF 7], [genF (n 9), genF (n 7)], [sF (n 9) (n 7)]⟩, Multiset.ofList [sF (n 9) (n 7)]),
      (⟨[sF (n 9) (n 7)], [flagF (n 9)], [sF (n 7) e]⟩, Multiset.ofList [sF (n 7) e]),
      (⟨[sF (n 7) e], [flagF (n 7)], [sF e e]⟩, Multiset.ofList [sF e e]),
      (⟨[sF e e], [flagF e], [sF e e]⟩, Multiset.ofList [sF e e]) ]

/-- A step with one linear premise, which is consumed, and one conclusion. -/
theorem steps_swap (sig : Signature) (R : List Rule) (g : GroundRuleInstance Nat String []) (a b : GF)
    (hg : IsGroundInstance sig (R ++ [freshRule]) g) (hl : g.premises = [a]) (hr : g.conclusions = [b]) (ha : a.persistent = false) :
    Steps sig R (Multiset.ofList [a]) g (Multiset.ofList [b]) := by
  have hlf : lfacts g.premises = Multiset.ofList [a] := by simp [lfacts, hl, ha]
  refine ⟨hg, ?_, ?_, ?_⟩
  · rw [hlf, Multiset.diff_self, Multiset.empty_union, hr]
  · rw [hlf]; exact Multiset.sub_refl _
  · intro f hf; simp [pfacts, hl, ha, Multiset.ofList_nil, Multiset.not_toSet_empty] at hf

theorem ex3_valid : ex3.Valid trSig trRules := by
  refine ⟨rfl, ⟨?_, steps_fresh trSig trRules 7 [frF 9], ?_, ?_, ?_, ?_, trivial⟩, ?_⟩
  · have h := steps_fresh trSig trRules 9 []
    simp only [Multiset.ofList_nil, List.nil_append] at h
    exact h
  · refine ⟨⟨trRules[0], by simp, θt 9 7 e e, θt_sorts _ _ (.pub _) (.pub _), by simp [Rule.inst, Fact.inst, Term.inst_var, Term.inst_pub, Term.inst_app, θt, trRules, frF, sF, genF, gf, n, lf, v, fr, mv]⟩, ?_, ?_, ?_⟩
    · have : lfacts [frF 9, frF 7] = Multiset.ofList [frF 9, frF 7] := by simp [lfacts, frF, gf]
      rw [this, Multiset.diff_self, Multiset.empty_union]
    · have : lfacts [frF 9, frF 7] = Multiset.ofList [frF 9, frF 7] := by simp [lfacts, frF, gf]
      rw [this]; exact Multiset.sub_refl _
    · intro f hf; simp [pfacts, frF, gf, Multiset.ofList_nil, Multiset.not_toSet_empty] at hf
  · exact steps_swap _ _ _ _ _ ⟨trRules[1], by simp, θt 0 0 (n 9) (n 7), θt_sorts _ _ (.fresh _) (.fresh _), by simp [Rule.inst, Fact.inst, Term.inst_var, Term.inst_pub, Term.inst_app, θt, trRules, sF, flagF, gf, n, e, lf, v, mv]⟩ rfl rfl rfl
  · exact steps_swap _ _ _ _ _ ⟨trRules[1], by simp, θt 0 0 (n 7) e, θt_sorts _ _ (.fresh _) (.pub _), by simp [Rule.inst, Fact.inst, Term.inst_var, Term.inst_pub, Term.inst_app, θt, trRules, sF, flagF, gf, n, e, lf, v, mv]⟩ rfl rfl rfl
  · exact steps_swap _ _ _ _ _ ⟨trRules[1], by simp, θt 0 0 e e, θt_sorts _ _ (.pub _) (.pub _), by simp [Rule.inst, Fact.inst, Term.inst_var, Term.inst_pub, Term.inst_app, θt, trRules, sF, flagF, gf, n, e, lf, v, mv]⟩ rfl rfl rfl
  · intro i j m hi hj
    have key : ∀ k, (ex3.seq[k]?.map (·.1)) = some (freshInst m) →
        (k = 0 ∧ m = (n 9).cls []) ∨ (k = 1 ∧ m = (n 7).cls []) := by
      intro k hk
      match k with
      | 0 => simp [ex3, freshInst] at hk; exact Or.inl ⟨rfl, hk.symm⟩
      | 1 => simp [ex3, freshInst] at hk; exact Or.inr ⟨rfl, hk.symm⟩
      | 2 | 3 | 4 | 5 | _ + 6 => simp [ex3, freshInst] at hk
    rcases key i hi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases key j hj with ⟨rfl, h⟩ | ⟨rfl, h⟩ <;>
      simp_all [n]

/-! ### Formulas on this trace -/

/-- `Ex x #i. Flag(x) @ #i` -/
def someFlag : Formula :=
  .ex (.msg (mv "x")) (.ex (.time ⟨"i"⟩) (.action (lf "Flag" [v "x"]) ⟨"i"⟩))

theorem someFlag_holds : Models trSig ex3.trace someFlag := by
  intro θ _
  exact ⟨e, Msg.Built.pub _, ((6 : Nat) : Rat), 6, rfl, ⟨by decide, Nat.le_refl 6⟩, List.Mem.head _⟩

/-- `All x #i. Flag(x) @ #i ==> Ex #j. Gen(x) @ #j` -/
def flagAfterGen : Formula :=
  .all (.msg (mv "x")) (.all (.time ⟨"i"⟩) (.imp (.action (lf "Flag" [v "x"]) ⟨"i"⟩)
    (.ex (.time ⟨"j"⟩) (.action (lf "Gen" [v "x"]) ⟨"j"⟩))))

/-- Some valuation; a variable of sort `nat` has the value `%1`. -/
def θ0 : Valuation Nat String :=
  ⟨fun x => if x.sort = .nat then .app "%1" [] else θc 0 "" e x, fun _ => 0⟩

theorem θ0_sorts : θ0.RespectsSorts trSig := fun x => by
  cases h : x.sort <;> simp [θ0, θc, InDomain, h]
  · exact Msg.Built.pub _
  · exact .one

/-- `flagAfterGen` fails: `Flag('')` happens at position 6, and `Gen('')` never. -/
theorem flagAfterGen_fails : ¬ Models trSig ex3.trace flagAfterGen := by
  intro h
  have hflag : Sat trSig ex3.trace ((θ0.updMsg (mv "x") e).updTime ⟨"i"⟩ ((6 : Nat) : Rat))
      (.action (lf "Flag" [v "x"]) ⟨"i"⟩) := by
    exact ⟨6, rfl, ⟨by decide, Nat.le_refl 6⟩, List.Mem.head _⟩
  obtain ⟨q, k, _, ⟨hk1, hk2⟩, hat⟩ := h θ0 θ0_sorts e (Msg.Built.pub _) _ hflag
  change k ≤ 6 at hk2
  change ex3.trace.at k (genF e) at hat
  have : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [Trace.at, ex3, Execution.trace, traceOf, freshInst, genF, flagF, gf, e, n] at hat

/-- The trace as the book prints it, `[{Gen(n9),Gen(n7)}, {Flag(n9)}, {Flag(n7)},
    {Flag('')}]`, without the positions of the two Fresh instances. -/
def semanticsTrace : Trace Nat String [] :=
  [fun f => f ∈ [genF (n 9), genF (n 7)], fun f => f = flagF (n 9), fun f => f = flagF (n 7),
   fun f => f = flagF e]

/-- By the book's definitions, the printed trace is not a trace of these rules: the
    instance with the actions `Gen(n9), Gen(n7)` consumes two `Fr` facts, which must come
    from earlier Fresh instances, each with a position (and an empty set of actions) in
    the trace. Since guarded formulas cannot tell such positions apart, this does not
    affect any lemma (design document §15.5, item 5). -/
theorem semanticsTrace_not_trace : ¬ IsTrace trSig trRules semanticsTrace := by
  rintro ⟨ex, ⟨h1, h2, _⟩, htr⟩
  match hseq : ex.seq with
  | [] => simp [Execution.trace, traceOf, hseq, semanticsTrace] at htr
  | (g, S') :: rest =>
    simp only [Execution.trace, traceOf, hseq, List.map_cons, semanticsTrace, List.cons.injEq] at htr
    have hgen : genF (n 9) ∈ g.actions := by
      have := congrFun htr.1 (genF (n 9))
      simp only [List.mem_cons, true_or, eq_iff_iff, iff_true] at this
      exact this
    rw [hseq] at h2
    obtain ⟨⟨ru, hru, θ, -, -, rfl⟩, -, hsub, -⟩ := h2.1
    simp only [trRules, freshRule, List.cons_append, List.nil_append, List.mem_cons,
      List.not_mem_nil, or_false] at hru
    rcases hru with rfl | rfl | rfl
    · have := hsub (Fact.inst [] θ (lf "Fr" [fr "x"]))
      rw [h1] at this
      simp only [lfacts, Multiset.ofList, Multiset.empty, Rule.inst, lf, List.map,
        Fact.inst, List.filter, Bool.not_false] at this
      simp at this
    · simp [Rule.inst, Fact.inst, genF, gf, lf] at hgen
    · simp [Rule.inst] at hgen

/-! ## Destructors (design document D238)

  The book has no destructors. With `dest-symmetric-encryption`, the attacker has no
  construction rule for `sdec`, but the deconstruction rule of its equation
  `sdec(senc(x, k), k) = x`: `[ !K(senc(y0, y1)), !K(y1) ]-->[ !K(y0) ]`. -/

/-- Symmetric encryption with the destructor `sdec`. -/
def dsig : Signature := Signature.destSymmetricEncryption

example : dsig.equations = Signature.symmetricEncryption.equations := rfl
#guard (messageDeductionRules Signature.symmetricEncryption).map (·.name) =
  ["Out", "In", "FreshK", "PubK", "App_senc", "App_sdec"]
#guard (messageDeductionRules dsig).map (·.name) = ["Out", "In", "FreshK", "PubK", "App_senc", "Dest_sdec"]

/-- The substitution of the deconstruction step below: `y0 ↦ n1`, `y1 ↦ n2`. -/
def θd : GSubst Nat String := fun x =>
  if x = equationVar 0 then .fresh 1 else if x = equationVar 1 then .fresh 2
  else match x.sort with
    | .fresh => .fresh 0
    | .pub => .pub ""
    | .nat => .app "%1" []
    | .msg => .pub ""

/-- An attacker that knows `senc(n1, n2)` and `n2` learns `n1`, by the deconstruction rule. -/
theorem dest_sdec_step :
    IsGroundInstance (E := dsig.rules) dsig (messageDeductionRules dsig ++ [freshRule])
      { premises := [⟨"K", true, [Msg.cls dsig.rules (.app "senc" [.fresh 1, .fresh 2] : M)]⟩,
              ⟨"K", true, [Msg.cls dsig.rules (.fresh 2 : M)]⟩],
        actions := [], conclusions := [⟨"K", true, [Msg.cls dsig.rules (.fresh 1 : M)]⟩] } := by
  have h10 : (equationVar 1 = equationVar 0) = False := by simp only [eq_iff_iff, iff_false]; decide
  refine ⟨destKRule "sdec" [.app "senc" [.var 0, .var 1], .var 1] (.var 0), ?_, θd, ?_, ?_⟩
  · refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_right _ (List.mem_filterMap.2 ⟨_, List.mem_singleton_self _, ?_⟩)))))
    rfl
  · intro x
    unfold θd
    by_cases h0 : x = equationVar 0
    · subst x; simp [equationVar, InDomain, Msg.Built.fresh]
    · by_cases h1 : x = equationVar 1
      · subst x; simp only [h0, ite_false, ite_true]; exact Msg.Built.fresh _
      · simp only [h0, h1, ite_false]
        cases x.sort <;> simp [InDomain, Msg.IsNat.one, Msg.Built.pub]
  · simp [destKRule, Rule.inst, Fact.inst, EquationTerm.term_var, EquationTerm.term_app, Term.inst_var, Term.inst_pub, Term.inst_app, θd, h10]

/-! ## The built-in `multiset` (design document D344)

  With `builtins: multiset`, the equations of the signature are those of `+`, and the
  adversary has one more rule: `[ !K(x + y) ]-->[ !K(x) ]`. We check both on an example: an
  adversary that knows `'a' + 'b' + 'c'` learns `'b'`. -/

/-- The signature of a theory with `builtins: multiset`. -/
def msig : Signature := Signature.multisets

/-- The equations of `msig`: `x0 + (x1 + x2) = (x0 + x1) + x2` and `x0 + x1 = x1 + x0`. -/
theorem msig_equations : msig.equations =
    [⟨.app "union" [.var 0, .app "union" [.var 1, .var 2]],
      .app "union" [.app "union" [.var 0, .var 1], .var 2]⟩,
     ⟨.app "union" [.var 0, .var 1], .app "union" [.var 1, .var 0]⟩] := rfl

#guard (messageDeductionRules msig).map (·.name) = ["Out", "In", "FreshK", "PubK", "App_union", "Elem_union"]

/-! ### User-defined AC symbols

  A symbol `add/2 [AC]` with the element destructor `el` has the two equations of an
  associative-commutative symbol, and the adversary has the rule `[ !K(add(x, y)) ]-->[ !K(x) ]`
  and no rule for `el`. A symbol `xorr/2 [AC]` with the neutral element `zeroo` has the five
  equations of an exclusive-or, and no such rule. -/

/-- The signature of `functions: add/2 [AC], el/1 [destructor]` with `el(add(x, y)) = x`. -/
def addSig : Signature :=
  { funs := [⟨"add", 2, false⟩, ⟨"el", 1, false⟩], destructors := ["el"],
    ac := [{ name := "add", elem := some "el" }] }

/-- The signature of `functions: xorr/2 [AC], zeroo/0` with the equations of an exclusive-or. -/
def xorrSig : Signature :=
  { funs := [⟨"xorr", 2, false⟩, ⟨"zeroo", 0, false⟩], ac := [{ name := "xorr", unit := some "zeroo" }] }

/-- The expected associativity and commutativity axioms for a binary symbol. -/
private def expectedAC (op : EquationTerm → EquationTerm → EquationTerm) : List Equation :=
  [⟨op (.var 0) (op (.var 1) (.var 2)), op (op (.var 0) (.var 1)) (.var 2)⟩,
   ⟨op (.var 0) (.var 1), op (.var 1) (.var 0)⟩]

example : addSig.equations = expectedAC (fun x y => .app "add" [x, y]) := rfl
#guard (messageDeductionRules addSig).map (·.name) = ["Out", "In", "FreshK", "PubK", "App_add", "Elem_add"]

example :
    let op := fun (x y : EquationTerm) => Semantics.Term.app "xorr" [x, y]
    let zero := Semantics.Term.app "zeroo" []
    xorrSig.equations = expectedAC op ++
      [⟨op (.var 0) zero, .var 0⟩, ⟨op (.var 0) (.var 0), zero⟩,
       ⟨op (op (.var 0) (.var 1)) (.var 0), .var 1⟩] := rfl
#guard (messageDeductionRules xorrSig).map (·.name) = ["Out", "In", "FreshK", "PubK", "App_xorr", "App_zeroo"]

/-- `s + t`, for messages. -/
def plus (s t : M) : M := .app "union" [s, t]

/-- `'b' + ('a' + 'c')` equals `'a' + ('b' + 'c')` modulo the equations of `+`: by
    associativity it is `('b' + 'a') + 'c'`, by commutativity `('a' + 'b') + 'c'`, and by
    associativity again `'a' + ('b' + 'c')`. -/
theorem plus_left_comm (a b c : M) :
    EqE msig.equations (plus b (plus a c)) (plus a (plus b c)) := by
  have assoc : ∀ s t u : M, EqE msig.equations (plus s (plus t u)) (plus (plus s t) u) := by
    intro s t u
    simpa [EquationTerm.inst_var, EquationTerm.inst_app, plus] using
      EqE.inst (E := msig.equations) (e := ⟨.app "union" [.var 0, .app "union" [.var 1, .var 2]],
        .app "union" [.app "union" [.var 0, .var 1], .var 2]⟩) (by simp [msig_equations])
        (fun n => if n = 0 then s else if n = 1 then t else u)
  have comm : ∀ s t : M, EqE msig.equations (plus s t) (plus t s) := by
    intro s t
    simpa [EquationTerm.inst_var, EquationTerm.inst_app, plus] using
      EqE.inst (E := msig.equations) (e := ⟨.app "union" [.var 0, .var 1], .app "union" [.var 1, .var 0]⟩)
        (by simp [msig_equations]) (fun n => if n = 0 then s else t)
  exact ((assoc b a c).trans (EqE.cong "union" [] [c] (comm b a))).trans (assoc a b c).symm

/-- The substitution of the step below: `x ↦ 'b'`, `y ↦ 'a' + 'c'`. -/
def θm : GSubst Nat String := fun v =>
  if v = ⟨"x", .msg⟩ then .pub "b" else if v = ⟨"y", .msg⟩ then plus (.pub "a") (.pub "c")
  else match v.sort with
    | .fresh => .fresh 0
    | .pub => .pub ""
    | .nat => .app "%1" []
    | .msg => .pub ""

/-- An adversary that knows `'a' + 'b' + 'c'` learns `'b'`, by the rule for multisets. The
    rule's premise is `!K(x + y)`: here `x` is `'b'` and `y` is `'a' + 'c'`, since
    `'a' + 'b' + 'c'` equals `'b' + ('a' + 'c')` modulo `E`. -/
theorem elem_union_step :
    IsGroundInstance (E := msig.equations) msig (messageDeductionRules msig ++ [freshRule])
      { premises := [⟨"K", true, [(plus (.pub "a") (plus (.pub "b") (.pub "c"))).cls msig.equations]⟩],
        actions := [], conclusions := [⟨"K", true, [Msg.cls msig.equations (.pub "b" : M)]⟩] } := by
  refine ⟨unionKRule, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_right _ (List.mem_singleton_self _)))),
    θm, ?_, ?_⟩
  · intro v
    have hunion : ∀ s t : M, s.Built msig → t.Built msig → (plus s t).Built msig := fun s t hs ht =>
      .app "union" [s, t] rfl (by
        intro a ha
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl <;> assumption)
    unfold θm
    by_cases hx : v = ⟨"x", .msg⟩
    · subst v; exact Msg.Built.pub _
    · by_cases hy : v = ⟨"y", .msg⟩
      · subst v; exact hunion _ _ (.pub _) (.pub _)
      · simp only [hx, hy, ite_false]
        cases v.sort <;> simp [InDomain, Msg.IsNat.one, Msg.Built.pub]
  · have hxy : ((⟨"y", .msg⟩ : Var) = ⟨"x", .msg⟩) = False := by
      simp only [eq_iff_iff, iff_false]; decide
    simp only [unionKRule, elemKRule, Rule.inst, Fact.inst, Term.inst_var, Term.inst_pub, Term.inst_app, deductionVarX, deductionVarY, θm, hxy, List.map_cons,
      List.map_nil, ite_true, ite_false, GroundRuleInstance.mk.injEq, List.cons.injEq, Fact.mk.injEq, and_true,
      true_and]
    exact Quotient.sound (plus_left_comm (.pub "a") (.pub "b") (.pub "c")).symm

/-! ## The subterm relation `<<`

  The relation `s << t` holds when the normal form of `s` is a subterm of the normal form of
  `t`, modulo associativity and commutativity (`Subterm`, `Tamarin/Semantics/Subterm.lean`). We check it on two
  examples without rewriting rules, where every message built from the signature is its own
  normal form: `'a' << h('a')` with `builtins: hashing`, and the paper's example
  `'x' + 'y' << 'y' + ('z' + 'x')` with `builtins: multiset`. Examples with rewriting rules, and
  examples where the relation does not hold, are in `TamarinTests/SemanticsSubtermTests.lean`. -/

/-- A signature without rewriting rules: a message built from it is its own normal form. -/
theorem normalForm_self {sig : Signature} (hR : sig.redexPatterns = []) {m : M} (hm : m.Built sig) :
    IsNormalFormOf sig m m :=
  ⟨hm, .refl _, fun _ _ _ _ e he => by rw [hR] at he; cases he⟩

/-- The signature of a theory with `builtins: hashing`. -/
def hsig : Signature := Signature.hashing

/-- `'a' << h('a')`: a message is below every message that has it as an argument. -/
example : Subterm hsig (.pub "a" : M) (.app "h" [.pub "a"]) :=
  ⟨_, _, normalForm_self rfl (.pub _), normalForm_self rfl (.app "h" _ rfl (by simp; exact .pub _)),
    _, _, .refl _, .refl _, .arg (by simp)⟩

/-- The part `AC` of the equations of `msig` are its equations, and it has no rewriting
    rules. -/
theorem msig_parts : msig.acEquations = msig.equations ∧ msig.redexPatterns = [] := ⟨rfl, rfl⟩

/-- `('x' + 'y') + 'z'` equals `'y' + ('z' + 'x')` modulo the equations of `+`. -/
theorem plus_rotate (x y z : M) :
    EqE msig.acEquations (plus (plus x y) z) (plus y (plus z x)) := by
  rw [msig_parts.1]
  have comm : ∀ s t : M, EqE msig.equations (plus s t) (plus t s) := by
    intro s t
    simpa [EquationTerm.inst_var, EquationTerm.inst_app, plus] using
      EqE.inst (E := msig.equations) (e := ⟨.app "union" [.var 0, .var 1], .app "union" [.var 1, .var 0]⟩)
        (by simp [msig_equations]) (fun n => if n = 0 then s else t)
  -- `('x' + 'y') + 'z'` is `'z' + ('x' + 'y')`, which is `'y' + ('z' + 'x')`
  exact ((comm (plus x y) z).trans (EqE.cong "union" [z] [] (comm x y))).trans
    (plus_left_comm y z x)

/-- `'x' + 'y' << 'y' + ('z' + 'x')`: the first message is an argument of `('x' + 'y') + 'z'`,
    which equals the second modulo associativity and commutativity. Syntactically it is not a
    subterm of the second message. -/
example : Subterm msig
    (plus (.pub "x") (.pub "y") : M) (plus (.pub "y") (plus (.pub "z") (.pub "x"))) := by
  have hunion : ∀ s t : M, s.Built msig → t.Built msig → (plus s t).Built msig := fun s t hs ht =>
    .app "union" [s, t] rfl (by
      intro a ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl <;> assumption)
  exact ⟨_, _, normalForm_self msig_parts.2 (hunion _ _ (.pub _) (.pub _)),
    normalForm_self msig_parts.2 (hunion _ _ (.pub _) (hunion _ _ (.pub _) (.pub _))),
    _, plus (plus (.pub "x") (.pub "y")) (.pub "z"), .refl _, plus_rotate _ _ _, .arg (by simp)⟩

/-! ## The built-in `natural-numbers`

  With `builtins: natural-numbers`, the equations of the signature are those of `%+`, and the
  adversary has one more rule: `[ ]-->[ !K(%x) ]`. We check both on an example: the adversary
  knows `%1 %+ %1 %+ %1`. -/

/-- The signature of a theory with `builtins: natural-numbers`. -/
def nsig : Signature := { nat := true }

example : nsig.equations = expectedAC (fun x y => .app "%+" [x, y]) := rfl
#guard (messageDeductionRules nsig).map (·.name) = ["Out", "In", "FreshK", "PubK", "NatK"]

/-- `%1`, as a message. -/
def one : M := .app "%1" []

/-- `s %+ t`, for messages. -/
def nplus (s t : M) : M := .app "%+" [s, t]

/-- `%1 %+ %1 %+ %1` is a number. -/
theorem three_isNat : (nplus one (nplus one one)).IsNat := .plus .one (.plus .one .one)

/-- The substitution of the step below: `%x ↦ %1 %+ %1 %+ %1`. -/
def θn : GSubst Nat String := fun v =>
  match v.sort with
  | .fresh => .fresh 0
  | .pub => .pub ""
  | .nat => nplus one (nplus one one)
  | .msg => .pub ""

/-- The adversary knows `%1 %+ %1 %+ %1`, by the rule for numbers: no premise is needed. -/
theorem natK_step :
    IsGroundInstance (E := nsig.equations) nsig (messageDeductionRules nsig ++ [freshRule])
      { premises := [], actions := [], conclusions := [⟨"K", true, [(nplus one (nplus one one)).cls nsig.equations]⟩] } := by
  refine ⟨natKRule, List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton_self _)),
    θn, ?_, ?_⟩
  · intro v
    cases hv : v.sort <;> simp [InDomain, θn, hv, three_isNat, Msg.Built.pub]
  · simp [natKRule, Rule.inst, Fact.inst, Term.inst_var, Term.inst_pub, Term.inst_app, θn]

/-! ## Diffie-Hellman equality and normal forms -/

example : Signature.diffieHellman.equations = dhBasis := rfl
example : dhBasis.length = 7 := rfl
example : Signature.diffieHellman.rewriteRules.length = 13 := rfl

private def doubleInverse : Equation :=
  ⟨.app "inv" [.app "inv" [.var 0]], .var 0⟩

example : doubleInverse ∉ Signature.diffieHellman.equations := by decide

example (a : M) : EqE Signature.diffieHellman.equations (.app "inv" [.app "inv" [a]]) a :=
  DH.completion_sound (r := doubleInverse) (by decide) (fun _ => a)

example (a : M) : ¬ NormalForm Signature.diffieHellman (.app "inv" [.app "inv" [a]]) := by
  intro normal
  exact normal _ (.refl _) _ (.inl rfl) doubleInverse.lhs (by decide) (fun _ => a) rfl

end Tamarin.Semantics.Tests
