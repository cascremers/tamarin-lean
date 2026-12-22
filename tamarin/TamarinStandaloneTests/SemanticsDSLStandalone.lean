import Tamarin.DSL

open Lean Elab Command in
run_cmd do
  for dep in (← getEnv).header.moduleNames do
    if [`Tamarin.Fragment, `Tamarin.Equations.Checks].contains dep then
      throwError "the trace DSL imported an optional correspondence check: {dep}"
    unless [`Init, `Std, `Lean, `Tamarin].contains dep.getRoot do
      throwError "unexpected dependency of the standalone semantics DSL: {dep}"

open Tamarin.DSL

namespace Standalone

theory Choice begin
rule Choose: [ In(x) ] --[ Choice(x), _restrict(x = 'yes') ]-> [ Out(x) ]
lemma Choice: "All x #i. Choice(x) @ i ==> x = 'yes'"
lemma Possible: exists-trace "Ex #i. Choice('yes') @ i"
end

open Tamarin.Semantics

example : Choice.Choice ↔ Holds Nat PV Choice.deep Choice.Choice.deep := Iff.rfl
example : Choice.Possible ↔ Holds FV PV Choice.deep Choice.Possible.deep := Iff.rfl
example : Choice.deep.lemmas.map (·.traceQuantifier) = [.allTraces, .existsTrace] := rfl
example : Choice.deep.restrictions.length = 1 := rfl

example : Choice.Choice ↔ ∀ tr : Trace FV PV Choice.deep.sig.equations,
    Choice.deep.IsAdmissibleTrace tr → Models Choice.deep.sig tr Choice.Choice.deep.formula := Iff.rfl

example : Choice.Possible ↔ ∃ tr : Trace FV PV Choice.deep.sig.equations,
    Choice.deep.IsAdmissibleTrace tr ∧ Models Choice.deep.sig tr Choice.Possible.deep.formula := Iff.rfl

theory SignatureNames begin
functions: fAC_SYMS/1, fUSER_RULES/1
equations: fUSER_RULES(x) = x
end

example : SignatureNames.sig.funs.map (·.name) =
    (["pair", "fst", "snd", "fAC_SYMS", "fUSER_RULES"] : List Tamarin.Semantics.FunctionSymbolName) := rfl
example : SignatureNames.sig.hasSym "fUSER_RULES" 1 && !SignatureNames.sig.hasSym "fUSER_RULES" 2 := by
  decide
example : SignatureNames.sig.rules.getLast?.map (·.lhs) =
    some (.app "fUSER_RULES" [.var 0]) := rfl

end Standalone

/-- error: lemma `Internal` uses KU(…) @ #i, which the semantics cannot express -/
#guard_msgs in
theory InternalKnowledge begin
lemma Internal: "All x #i. KU(x) @ i ==> F"
end

/-! Data-only lemmas (D15, amended; `Tamarin/DSL/DataOnly.lean`). With `tamarin.corpusLemmas`, an
lemma that uses `KU` (written `!KU` or `KU`) and neither `KD` nor `last` is emitted as
data only: `n.deep : Lemma`, not a lemma of `deep`, without the `Prop` `n`, and recorded in order
with its attributes. `KD` and `last` are omitted as before. -/

namespace Standalone

/--
warning: lemma 'typing' is data only (no statement): it uses the Tamarin-internal fact(s) KU(…) @ #j, which have no meaning on the traces of the semantics (design decision D15). `typing.deep` is emitted outside the theory's lemmas and without a `Holds` statement; a proof of it can be checked on Tamarin's normal dependency graphs and reused by the lemmas after it.
---
warning: lemma 'inv' is data only (no statement): it uses the Tamarin-internal fact(s) KU(…) @ #j, which have no meaning on the traces of the semantics (design decision D15). `inv.deep` is emitted outside the theory's lemmas and without a `Holds` statement; a proof of it can be checked on Tamarin's normal dependency graphs and reused by the lemmas after it.
---
warning: lemma 'sec' is data only (no statement): it uses the Tamarin-internal fact(s) KU(…) @ #i, which have no meaning on the traces of the semantics (design decision D15). `sec.deep` is emitted outside the theory's lemmas and without a `Holds` statement; a proof of it can be checked on Tamarin's normal dependency graphs and reused by the lemmas after it. It has neither [sources] nor [reuse], so it may be a main property: consider restating it with K.
---
warning: lemma 'kd' omitted: it uses the Tamarin-internal fact(s) KD(…) @ #i (design decision D15). It has neither [sources] nor [reuse], so it may be a main property: consider restating it with K. Note: no Tamarin rule logs a KD action, so a KD atom is always false.
---
warning: lemma 'witness' is data only (no statement): it uses the Tamarin-internal fact(s) KU(…) @ #i, which have no meaning on the traces of the semantics (design decision D15). `witness.deep` is emitted outside the theory's lemmas and without a `Holds` statement. A witness requires a normal graph with knowledge annotations. It has neither [sources] nor [reuse], so it may be a main property: consider restating it with K.
---
warning: lemma 'lastKU' omitted: it uses the Tamarin-internal fact(s) KU(…) @ #i (design decision D15) and last(#i), which is not supported (design decision D21). It has neither [sources] nor [reuse], so it may be a main property: consider restating it with K.
-/
#guard_msgs in
set_option tamarin.corpusLemmas true in
theory DataOnlyKU begin
rule Send: [ Fr(~k) ] --[ Sent(~k) ]-> [ Out(~k) ]
rule Recv: [ In(m) ] --[ Got(m) ]-> [ ]
lemma typing [sources]: "All m #i. Got(m) @ i ==> (Ex #j. !KU(m) @ j & j < i) | (Ex #j. Sent(m) @ j)"
lemma inv [reuse]: "All m #i #j. Got(m) @ i & KU(m) @ j ==> #j < #i | Ex #k. Sent(m) @ k"
lemma recv: "All m #i. Got(m) @ i ==> Ex #j. Got(m) @ j"
lemma sec: "All m #i. KU(m) @ i ==> F"
lemma kd: "All m #i. KD(m) @ i ==> F"
lemma witness: exists-trace "Ex m #i. KU(m) @ i"
lemma lastKU: "All m #i. KU(m) @ i & last(#i) ==> F"
end

namespace DataOnlyKU
open Tamarin.Semantics

-- the theory's lemmas are the kept ones only: `deep`, its statements and the fragment check
-- never see a data-only lemma
example : deep.lemmas.map (·.name) = ["recv"] := rfl
example : recv ↔ Holds FV PV deep recv.deep := Iff.rfl
-- `!KU(m)` is the checker's non-persistent action `KU(m)` (`parseFact`)
example : typing.deep =
    { name := "typing", traceQuantifier := .allTraces,
      formula := .all (.msg ⟨"m", .msg⟩) (.all (.time ⟨"i"⟩)
        (.imp (.action ⟨"Got", false, [.var ⟨"m", .msg⟩]⟩ ⟨"i"⟩)
          (.or (.ex (.time ⟨"j"⟩) (.and (.action ⟨"KU", false, [.var ⟨"m", .msg⟩]⟩ ⟨"j"⟩) (.tless ⟨"j"⟩ ⟨"i"⟩)))
               (.ex (.time ⟨"j"⟩) (.action ⟨"Sent", false, [.var ⟨"m", .msg⟩]⟩ ⟨"j"⟩))))) } := rfl
-- the data-only lemmas, in order, with their attributes
example : (data_only_lemmas% deep).map (·.name) = ["typing", "inv", "sec", "witness"] := rfl
example : witness.deep.traceQuantifier = .existsTrace := rfl

/--
info: Standalone.DataOnlyKU.typing.deep [sources]
Standalone.DataOnlyKU.inv.deep [reuse]
Standalone.DataOnlyKU.sec.deep []
Standalone.DataOnlyKU.witness.deep []
-/
#guard_msgs in
#tamarin_data_only_lemmas deep

end DataOnlyKU

-- no statement of a data-only lemma, and no data of an omitted one
open Lean in
run_cmd do
  for n in [`Standalone.DataOnlyKU.typing, `Standalone.DataOnlyKU.inv, `Standalone.DataOnlyKU.sec,
      `Standalone.DataOnlyKU.kd.deep, `Standalone.DataOnlyKU.witness, `Standalone.DataOnlyKU.lastKU.deep] do
    if (← getEnv).contains n then throwError "unexpected declaration {n}"

-- a theory without data-only lemmas records none
example : data_only_lemmas% Choice.deep = [] := rfl

end Standalone

/-- error: the semantics DSL requires a single trace theory; diff theories need equivalence semantics -/
#guard_msgs in
theory TwoSides begin
rule Side: [] --> [ Out(diff('left','right')) ]
end

theory Explicit begin
rule R: [ In(x) ] -> [ Out(fst(<x,x>)) ]
  variants rule R___VARIANT_1: [ In(y) ] --[ Added(y) ]-> [ Out(y) ]
end

example : Explicit.deep.rules = [Explicit.R___VARIANT_1.deep] := rfl
example : Explicit.R___VARIANT_1.deep.actions.map (·.name) = ["Added"] := rfl

/-- error: rule `R` has explicit variants, whose normal-form guards have no semantics representation -/
#guard_msgs in
theory Guarded begin
rule R: [ In(x) ] -> [ Out(fst(x)) ]
  variants rule R1: [ In(y) ] -> [ Out(fst(y)) ]
end

/-- error: rule `R` has explicit variants, whose normal-form guards have no semantics representation -/
#guard_msgs in
theory GuardedConstant begin
functions: ca/0, cb/0
equations: ca() = cb()
rule R: [] -> [ Out(ca()) ]
  variants rule R1: [] -> [ Out(ca()) ]
end

-- The two members agree on every cancelling instance of the generic one.
theory CoveredDecryption begin
builtins: symmetric-encryption
rule R: [In(x), !Key(k)] --> [Out(sdec(x,k))]
  variants
  rule Cancel: [In(senc(m,k)), !Key(k)] --[ Dec(m) ]-> [Out(m)],
  rule Generic: [In(x), !Key(k)] --[ Dec(sdec(x,k)) ]-> [Out(sdec(x,k))]
end

example : CoveredDecryption.deep.rules =
    [CoveredDecryption.Cancel.deep, CoveredDecryption.Generic.deep] := rfl

-- Distinct actions discriminate between the members. Dropping the guard
-- here would wrongly add an Unreduced(m) step for an honest ciphertext.
theory DistinctActions begin
builtins: symmetric-encryption
rule R: [In(x), !Key(k)] --> [Out(sdec(x,k))]
  variants
  rule Cancel: [In(senc(m,k)), !Key(k)] --[ Dec(m) ]-> [Out(m)],
  rule Generic: [In(x), !Key(k)] --[ Unreduced(sdec(x,k)) ]-> [Out(sdec(x,k))]
end

example : DistinctActions.deep.restrictions = [DistinctActions.Guard'cancel.deep] := rfl
example : DistinctActions.Generic.deep.actions.map (·.name) = ["Unreduced", "Guard'cancel"] := rfl
example : DistinctActions.Cancel.deep.actions.map (·.name) = ["Dec"] := rfl

/-- error: rule `R` has explicit variants, whose normal-form guards have no semantics representation -/
#guard_msgs in
theory DifferentKey begin
builtins: symmetric-encryption
rule R: [In(x), !Key(k)] --> [Out(sdec(x,k))]
  variants
  rule Generic: [In(x), !Key(k)] --[ Dec(sdec(x,k)) ]-> [Out(sdec(x,k))],
  rule Cancel: [In(senc(m,k)), !Key(m)] --[ Dec(m) ]-> [Out(m)]
end

-- The cancellation argument only applies to the fixed symmetric signature.
/-- error: rule `R` has explicit variants, whose normal-form guards have no semantics representation -/
#guard_msgs in
theory DecryptionWithAC begin
builtins: symmetric-encryption
functions: mix/2 [AC]
rule R: [In(x), !Key(k)] --> [Out(sdec(x,k))]
  variants
  rule Generic: [In(x), !Key(k)] --[ Dec(sdec(x,k)) ]-> [Out(sdec(x,k))],
  rule Cancel: [In(senc(m,k)), !Key(k)] --[ Dec(m) ]-> [Out(m)]
end

theory GroundDH begin
builtins: diffie-hellman
rule R: [] --[ Pow(('g'^'a')^'b') ]-> []
  variants rule R1: [] --[ Pow('g'^('a'*'b')), Product('a'*'b') ]-> []
end

example : GroundDH.deep.rules = [GroundDH.R1.deep] := rfl

/-- error: rule `R` has explicit variants, whose normal-form guards have no semantics representation -/
#guard_msgs in
theory ReducingDH begin
builtins: diffie-hellman
rule R: [] --[ Pow('g'^1) ]-> []
  variants rule R1: [] --[ Pow('g'^1) ]-> []
end

/-- error: rule `R` has explicit variants, whose normal-form guards have no semantics representation -/
#guard_msgs in
theory VariableDH begin
builtins: diffie-hellman
rule R: [In(y)] --[ Pow('g'^y) ]-> []
  variants rule R1: [In(y)] --[ Pow('g'^y) ]-> []
end

/-- error: fresh constants `~'n'` are not supported in v1 -/
#guard_msgs in
theory FreshLiteral begin
rule R: [] --> [ Out(~'n') ]
end

theory BuiltinNatOne begin
builtins: natural-numbers
rule Emit: [] --> [ Out(%1), Out('tone') ]
end

example : BuiltinNatOne.Emit.deep.conclusions.map (·.args) =
    [[.app "%1" []], [.pub "tone"]] := rfl

-- Tamarin graph spellings of numbers remain ordinary function names in the DSL.
theory NatSpellings begin
functions: tone/0, tplus/2
builtins: natural-numbers
rule Emit: [] --> [ Out(tplus(tone(), tone())), Out(%1 %+ %1) ]
end

example : NatSpellings.Emit.deep.conclusions.map (·.args) =
    [[.app "tplus" [.app "tone" [], .app "tone" []]], [.app "%+" [.app "%1" [], .app "%1" []]]] := rfl

theory UserTone begin
functions: tone/0
rule Emit: [] --> [ Out(tone()) ]
end

example : UserTone.Emit.deep.conclusions.map (·.args) = [[.app "tone" []]] := rfl

theory BuiltinNatPlus begin
builtins: natural-numbers
functions: tplus/1
rule Emit: [] --> [ Out(%1 %+ %1), Out(tplus('x')), Out('tplus') ]
end

example : BuiltinNatPlus.Emit.deep.conclusions.map (·.args) =
    [[.app "%+" [.app "%1" [], .app "%1" []]], [.app "tplus" [.pub "x"]], [.pub "tplus"]] := rfl

theory UserTplus begin
functions: tplus/2
rule Emit: [] --> [ Out(tplus('x', 'y')) ]
end

example : UserTplus.Emit.deep.conclusions.map (·.args) = [[.app "tplus" [.pub "x", .pub "y"]]] := rfl

namespace Standalone

/-! ## The trace semantics is independent of the DyLean correspondence checks. -/

theory UnguardedLemma begin
rule R: [ In(x) ] --[ A(x) ]-> [ ]
lemma Unguarded: "All x #i. T"
end

example : UnguardedLemma.Unguarded := by
  intro tr _ θ _
  simp [UnguardedLemma.Unguarded.deep, Tamarin.Semantics.Sat]

theory UnguardedRestriction begin
rule R: [ In(x) ] --[ A(x) ]-> [ ]
restriction UnguardedR: "All x #i. T"
end

theory MultInFormula begin
builtins: diffie-hellman
rule R: [ In(x), In(y) ] --[ A(x * y) ]-> [ ]
lemma UsesMult: "All x y #i. A(x * y) @ i ==> T"
end

theory NonConfluentEqs begin
functions: f/1, a/0, b/0, c/0
equations: f(c) = a, f(c) = b
rule R: [ In(x) ] --> [ Out(f(x)) ]
lemma Same: "a = b"
end

-- Both reductions are equations in the symmetric congruence, even without a unique normal form.
open Tamarin.Semantics in
example : NonConfluentEqs.Same := by
  intro tr _ θ _
  let σ : Nat → Msg FV PV := fun _ => .fresh 0
  have ha : (⟨.app "f" [.app "c" []], .app "a" []⟩ : Equation) ∈ NonConfluentEqs.sig.equations := by decide
  have hb : (⟨.app "f" [.app "c" []], .app "b" []⟩ : Equation) ∈ NonConfluentEqs.sig.equations := by decide
  exact EqE.trans (EqE.symm (EqE.inst ha σ)) (EqE.inst hb σ)

theory DestructorOverReducible begin
functions: d/1 [destructor], f/1, g/1
equations: f(g(x)) = x, d(f(x)) = x
rule R: [ In(x) ] --> [ Out(d(x)) ]
end

-- Conflicting declarations still cannot be represented by a single signature.
/--
error: function symbol `mult` is declared again, with and without `AC` (not supported)
-/
#guard_msgs in
theory DhAcClash begin
builtins: diffie-hellman
functions: mult/2 [AC]
rule R: [ In(x) ] --> [ Out(x) ]
end

/--
error: function symbol `union` is declared again, with and without `AC` (not supported)
-/
#guard_msgs in
theory MultisetAcClash begin
builtins: multiset
functions: union/2 [AC]
rule R: [ In(x) ] --> [ Out(x) ]
end

/--
error: builtin `multiset` declares union/2 (public, constructor), and the theory already has union/1 (public, constructor): Tamarin would have two symbols of one name
-/
#guard_msgs in
theory MultisetArityClash begin
functions: union/1
builtins: multiset
rule R: [ In(x) ] --> [ Out(union(x)) ]
end

-- Models quantifies over all valuations, including those of free timepoints.
theory OpenFormulas begin
restriction SameTime: "#i = #i"
lemma Reflexive: "x = x & #i = #i"
lemma FreeAction: "A(x) @ i ==> A(x) @ i"
end

open Tamarin.Semantics in
example : OpenFormulas.Reflexive := by
  intro tr _ θ _
  simp [OpenFormulas.Reflexive.deep, Sat, EqE.refl]

-- Predicate expansion may not silently turn a free variable into a bound one.
/-- error: predicate `P`: expansion would capture free variable `y` -/
#guard_msgs in
theory Captured begin
predicates: P(x) <=> x = y
lemma Changed: "Ex y. P(y)"
end

theory SpecialFacts begin
rule R: [ Out('a'), Fr($x), Fr('z') ] --[ K($x) ]-> [ In($x), Fr($x) ]
lemma OtherK: "All x #i. !K(x) @ i ==> F"
end

#guard SpecialFacts.R.deep.premises.map (·.name) = ["Out", "Fr", "Fr"]
#guard SpecialFacts.R.deep.actions.map (·.name) = ["K"]
#guard SpecialFacts.R.deep.conclusions.map (·.name) = ["In", "Fr"]

end Standalone
