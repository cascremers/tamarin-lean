/-
  Support for replaying Tamarin traces in DyLean (design decision D28).

  A replay is a list of inputs of the theory's transition system, computed by
  `spthy2lean replay` from a trace that Tamarin found. Its reachability is proven by
  evaluation. Two kinds of side conditions occur:

  * the rule preconditions (`wf`): the values of the rule's variables are normal forms of
    the right sorts. Values are given as ground terms, and `GTerm.isNormal_eval` proves
    them normal from a Boolean check;
  * the attacker's knowledge of each message it sends (`isend`). Tamarin's derivation of
    the message becomes a certificate (`Deriv`), and `Deriv.sound` turns a successful
    check of the certificate into a proof of `AttackerKnows`.
-/
import TamarinDyLean.Semantics.Model
import TamarinDyLean.Semantics.Naturals
import TamarinDyLean.Traces.Events
import TamarinDyLean.Equations.GroundTerm

namespace Tamarin

open Semantics

open DY

section Values

variable [Bytes.Def] [Bytes.Has AppF]
variable [Bytes.Has Literal.BytesPart.Functor] [Bytes.Has Random.BytesPart.Functor]

omit [Bytes.Has AppF] [Bytes.Has Random.BytesPart.Functor] in
theorem isPub_pub (s : String) : isPub (Tamarin.pub s) = true := by
  simp [isPub, Tamarin.pub, Literal.bytesToLiteral_literalToBytes]

omit [Bytes.Has AppF] [Bytes.Has Literal.BytesPart.Functor] in
theorem isFresh_freshValue (n : Nat) : isFresh (freshValue n) = true := by
  simp [isFresh, freshValue, BytesView.view?_pack]

/-- All function symbols of the term belong to the signature, with their arities. -/
def GTerm.wellSorted (sig : Signature) : GTerm → Bool
  | .app f args => sig.hasSym f args.length && args.all (fun a => GTerm.wellSorted sig a)
  | _ => true

/-- The value of a well-sorted ground term is a normal form (`IsNormal`). -/
theorem GTerm.isNormal_eval (sig : Signature) :
    ∀ t : GTerm, t.wellSorted sig = true → IsNormal sig (t.eval sig)
  | .pub s, _ => IsNormal.pub _ (by simpa [GTerm.eval] using isPub_pub s)
  | .fresh n, _ => IsNormal.fresh _ (by simpa [GTerm.eval] using isFresh_freshValue n)
  | .app f args, h => by
    simp only [GTerm.wellSorted, Bool.and_eq_true, List.all_eq_true] at h
    simp only [GTerm.eval]
    refine .app f _ (by simpa using h.1) ?_
    intro x hx
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
    exact GTerm.isNormal_eval sig a (h.2 a ha)

end Values

/-! ## Steps -/

section Steps

variable [ExecTrace.Def]

/-- The trace after one step of a transition system, as `Trace.Reachable` takes it. -/
def runStep (ts : TransitionSystem) (tr : ExecTrace) (inp : ts.Input) : ExecTrace :=
  ((ts.step inp).2.run tr).2.val

/-- One step of a replay: one small theorem per step keeps Lean's unfolding local. -/
theorem reachable_step {ts : TransitionSystem} {tr : ExecTrace} (h : tr.Reachable ts)
    (inp : ts.Input) (hp : ts.PreCond inp tr) : (runStep ts tr inp).Reachable ts :=
  Trace.Reachable.step inp hp h

end Steps

/-! ## Certificates for the attacker's knowledge -/

/-- How the attacker obtains a value: a message sent on the network (by its trace index),
    a public name, or a public function applied to values it already has. Tamarin's
    deconstruction rules are applications of destructors such as `sdec`, which the
    normaliser then reduces. -/
inductive Deriv where
  | sent (i : Nat)
  | pub (s : String)
  | app (f : String) (args : List Deriv)
  /-- An element `x` of a multiset (Tamarin's `d_union`). -/
  | elem (d : Deriv) (x : GTerm)
  /-- An element `x` of a sum of a user-defined AC symbol with a destructor `d(f(x, y)) = x`
      (`ACSym.elem`; Tamarin's deconstruction rule for `d`). -/
  | acElem (d : Deriv) (x : GTerm)
  deriving Repr, Inhabited

section Knowledge

variable [Bytes.Def] [Bytes.Has AppF]
variable [Bytes.Has Literal.BytesPart.Functor] [Bytes.Has Random.BytesPart.Functor]
variable [ExecTrace.Def] [ExecTrace.Has Network.TracePart.Exec]

mutual
/-- The value that a certificate derives on a trace, if the certificate is valid. -/
def Deriv.value (sig : Signature) (tr : ExecTrace) : Deriv → Option Bytes
  | .sent i => tr.messageSentAt? i
  | .pub s => some (Tamarin.pub s)
  | .app f ds =>
    match Deriv.values sig tr ds with
    | some vs => if sig.canApply f vs then some (Tamarin.app sig f vs) else none
    | none => none
  | .elem d x =>
    match Deriv.value sig tr d with
    | some m =>
      match m.view? AppF with
      | some ⟨"union", args⟩ => if sig.multiset ∧ x.eval sig ∈ args then some (x.eval sig) else none
      | _ => none
    | none => none
  | .acElem d x =>
    match Deriv.value sig tr d with
    | some m =>
      match m.view? AppF with
      | some ⟨g, args⟩ =>
        if sig.ac.any (fun s => s.name == g && s.elem.isSome) ∧ x.eval sig ∈ args then some (x.eval sig)
        else none
      | none => none
    | none => none
def Deriv.values (sig : Signature) (tr : ExecTrace) : List Deriv → Option (List Bytes)
  | [] => some []
  | d :: ds =>
    match Deriv.value sig tr d, Deriv.values sig tr ds with
    | some v, some vs => some (v :: vs)
    | _, _ => none
end

variable [Trace.BaseAttackerKnows.Def] [Bytes.AttackerKnows.Def]
variable [Trace.BaseAttackerKnows.Has Network.TracePart.baseAttackerKnows]
variable [Bytes.AttackerKnows.Has Literal.attackerKnows]

mutual
/-- A valid certificate proves the attacker's knowledge. -/
theorem Deriv.sound (sig : Signature) [Bytes.AttackerKnows.Has (App.attackerKnows sig)]
    (tr : ExecTrace) : ∀ (d : Deriv) (b : Bytes), d.value sig tr = some b → b.AttackerKnows tr
  | .sent i, b, h => by
    apply Trace.attackerKnows_of_messageSentAt tr b i
    rw [Trace.messageSentAt_iff_messageSentAt?_eq_some]
    exact h
  | .pub s, b, h => by
    simp only [Deriv.value, Option.some.injEq] at h
    subst h
    exact Literal.attackerKnows_literalToBytes _ tr
  | .app f ds, b, h => by
    simp only [Deriv.value] at h
    split at h
    · next vs hvs =>
      split at h
      · next hp =>
        simp only [Option.some.injEq] at h
        subst h
        apply Bytes.AttackerKnows.of_operation (App.attackerKnows sig)
        exact .inl ⟨f, vs, hp, rfl, Deriv.sound_values sig tr ds vs hvs⟩
      · cases h
    · cases h
  | .elem d x, b, h => by
    simp only [Deriv.value] at h
    split at h
    · next m hm =>
      split at h
      · next args hv =>
        split at h
        · next hc =>
          simp only [Option.some.injEq] at h
          subst h
          apply Bytes.AttackerKnows.of_operation (App.attackerKnows sig)
          exact .inr (.inl ⟨hc.1, m, args, Deriv.sound sig tr d m hm, hv, hc.2⟩)
        · cases h
      · cases h
    · cases h
  | .acElem d x, b, h => by
    simp only [Deriv.value] at h
    split at h
    · next m hm =>
      split at h
      · next g args hv =>
        split at h
        · next hc =>
          simp only [Option.some.injEq] at h
          subst h
          obtain ⟨s, hs, hse⟩ := List.any_eq_true.1 hc.1
          simp only [Bool.and_eq_true, beq_iff_eq] at hse
          obtain ⟨rfl, hel⟩ := hse
          apply Bytes.AttackerKnows.of_operation (App.attackerKnows sig)
          exact .inr (.inr ⟨s, hs, hel, m, args, Deriv.sound sig tr d m hm, hv, hc.2⟩)
        · cases h
      · cases h
    · cases h
theorem Deriv.sound_values (sig : Signature) [Bytes.AttackerKnows.Has (App.attackerKnows sig)]
    (tr : ExecTrace) : ∀ (ds : List Deriv) (vs : List Bytes), Deriv.values sig tr ds = some vs →
      ∀ x ∈ vs, x.AttackerKnows tr
  | [], vs, h => by simp only [Deriv.values, Option.some.injEq] at h; subst h; simp
  | d :: ds, vs, h => by
    simp only [Deriv.values] at h
    split at h
    · next v vs' hv hvs =>
      simp only [Option.some.injEq] at h
      subst h
      intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · exact Deriv.sound sig tr d x hv
      · exact Deriv.sound_values sig tr ds vs' hvs x hx
    · cases h
end

end Knowledge

/-! ## Checking formulas on a concrete trace (a test, not a proof) -/

section Check

variable [Bytes.Def] [Bytes.Has AppF]
variable [ExecTrace.Def] {A : Type}
variable [ExecTrace.Has (ProtocolEvent.TracePart.Exec (RuleInstance A))]

/-- A value and all its sub-values (arguments of function applications). -/
partial def subvalues (b : Bytes) : List Bytes :=
  b :: match b.view? AppF with
    | some x => x.args.flatMap subvalues
    | none => []

/-- All sub-lists of a list. -/
def subLists {α : Type} : List α → List (List α)
  | [] => [[]]
  | x :: xs => let r := subLists xs; r.map (x :: ·) ++ r

/-- A value and its sub-values for matching modulo AC: as `subvalues`, and for a multiset
    union (and a sum of a user-defined AC symbol in `acs`) also its sub-multisets with at least
    two elements. These are unions in normal form, as the elements of a union in normal form
    are sorted. (A union with more than 12 elements contributes only its elements.) -/
partial def subvaluesAC (b : Bytes) (acs : List String := []) : List Bytes :=
  b :: match b.view? AppF with
    | some x =>
      let subs := if (x.sym = "union" || acs.contains x.sym) && x.args.length ≤ 12 then
          ((subLists x.args).filter fun l => 2 ≤ l.length && l.length < x.args.length).map (node x.sym)
        else []
      subs ++ x.args.flatMap (subvaluesAC · acs)
    | none => []

/-- The component of `b` at a path of pairs (`false` the first, `true` the second
    component), if `b` has that shape: the value of a variable at that path of a tuple
    pattern that `b` matches. -/
def pairAt (b : Bytes) : List Bool → List Bytes
  | [] => [b]
  | d :: ds =>
    match b.view? AppF with
    | some x =>
      match x.sym, x.args with
      | "pair", [l, r] => pairAt (if d then r else l) ds
      | _, _ => []
    | none => []

/-- The candidate values of a guarded message variable on a trace: the sub-values of all
    action arguments (`subvaluesAC`). A guarded variable occurs in an action atom, whose
    terms contain no reducible function symbols (Tamarin's well-formedness), so every
    satisfying value is among them. -/
def candidates (tr : ExecTrace) (args : A → List Bytes) (acs : List String := []) : List Bytes :=
  ((actionsOf (A := A) tr).flatMap fun (_, a) => match a with
    | .K m => [m]
    | .user u => args u).flatMap (subvaluesAC · acs)

/-- `last(#i)`, decided by evaluation (see `IsLast`). -/
def isLastB [DecidableEq A] (tr : ExecTrace) (i : Nat) : Bool :=
  let idx := (events (A := A) tr).map (·.1)
  idx.contains i && idx.all (· ≤ i)

/-- The elements of a multiset union (nothing for other values). -/
def unionElems (b : Bytes) : List Bytes :=
  match b.view? AppF with
  | some x => if x.sym = "union" then x.args else []
  | none => []

/-- The symbol and elements of a sum of an AC symbol in `acs` (nothing for other values). -/
def sumElems (acs : List String) (b : Bytes) : Option (String × List Bytes) :=
  match b.view? AppF with
  | some x => if acs.contains x.sym then some (x.sym, x.args) else none
  | none => none

/-- `x << y`, decided by evaluation (see `StrictSubterm` / `StrictSubtermAC`): `x` is below `y`,
    or a sub-sum of a sum of the same symbol in `acs` in `y`. -/
def strictSubtermB [DecidableEq Bytes] (x y : Bytes) (acs : List String := ["union"]) : Bool :=
  (subvalues y).tail.contains x ||
  (match sumElems acs x with
   | some (f, xs) => xs.length ≥ 2 && (subvalues y).any fun v =>
     match sumElems acs v with
     | some (g, ys) => f == g && xs.length < ys.length && xs.isSublist ys
     | none => false
   | none => false)

/-- `act` happens at index `i`, decided by evaluation. -/
def actionAtB [DecidableEq A] [DecidableEq Bytes] (tr : ExecTrace) (i : Nat) (act : LAction A) : Bool :=
  (actionsOf (A := A) tr).contains (i, act)

end Check

/-! ### With natural numbers (`TamarinDyLean/Semantics/Naturals.lean`) -/

section CheckNat

variable [Bytes.Def] [Bytes.Has AppF] [Bytes.Has Literal.BytesPart.Functor]
variable [ExecTrace.Def] {A : Type}
variable [ExecTrace.Has (ProtocolEvent.TracePart.Exec (RuleInstance A))]

/-- The numbers below `b`, if `b` is a number: `1, …, n - 1` for `n`. -/
def natsBelow (b : Bytes) : List Bytes :=
  match natOf? b with
  | some n => (List.range (n - 1)).map fun i => natVal (i + 1)
  | none => []

/-- `subvaluesAC` with the numbers below each number. -/
def subvaluesN (b : Bytes) : List Bytes := (subvaluesAC b).flatMap fun v => v :: natsBelow v

/-- `candidates` with the numbers below each number. -/
def candidatesN (tr : ExecTrace) (args : A → List Bytes) : List Bytes :=
  (candidates tr args).flatMap fun v => v :: natsBelow v

/-- `x << y` in a theory with natural numbers, decided by evaluation (see `StrictSubtermN`; with
    user-defined AC symbols `acs`, `StrictSubtermNAC`): `strictSubtermB`, or `x` is a number
    smaller than a number among the sub-values of `y`. -/
def strictSubtermNB [DecidableEq Bytes] (x y : Bytes) (acs : List String := ["union"]) : Bool :=
  strictSubtermB x y acs ||
  match natOf? x with
  | some m => (subvalues y).any fun v => match natOf? v with
    | some n => decide (m < n)
    | none => false
  | none => false

end CheckNat

end Tamarin
