import Tamarin.DSL

/-! Equations are generators of a symmetric congruence, independent of how a model
    computes normal forms. Check the actual data read by the trace semantics. -/

open Tamarin.DSL Tamarin.Semantics

namespace Standalone

theory GroundChain begin
functions: a/0, b/0, c/0
equations: a = b, b = c
lemma Chain: "a = c"
end

example : GroundChain.sig.stated.drop 2 =
    [⟨.app "a" [], .app "b" []⟩, ⟨.app "b" [], .app "c" []⟩] := by decide

example : GroundChain.Chain := by
  intro tr _ θ _
  let σ : Nat → Msg FV PV := fun _ => .fresh 0
  have ab : (⟨.app "a" [], .app "b" []⟩ : Equation) ∈ GroundChain.sig.equations := by decide
  have bc : (⟨.app "b" [], .app "c" []⟩ : Equation) ∈ GroundChain.sig.equations := by decide
  exact EqE.trans (EqE.inst ab σ) (EqE.inst bc σ)

theory WithBuiltinEquations begin
builtins: multiset, xor, natural-numbers, diffie-hellman
functions: f/1, g/1
equations [convergent]: f(x + y) = x, f(x XOR y) = y, f(x^y) = x,
  f(%1 %+ %1) = %1, g(x) = x + x
end

#guard (WithBuiltinEquations.sig.stated.drop 2).map (·.lhs.spthy) =
  ["f(union(x0, x1))", "f(xor(x0, x1))", "f(exp(x0, x1))", "f(%+(%1, %1))", "g(x0)"]
#guard WithBuiltinEquations.sig.stated.getLast?.map (·.rhs.spthy) = some "union(x0, x0)"

theory NestedDestructors begin
functions: d/1 [destructor], f/1
equations: f(d(x)) = d(x)
end

#guard (NestedDestructors.sig.stated.drop 2).map (·.rhs.spthy) = ["d(x0)"]

-- Narrowing does not terminate. The original equation is still present exactly once.
theory NoFiniteRefinement begin
functions: f/1, g/1
equations [convergent]: f(x) = g(f(x))
end

#guard NoFiniteRefinement.sig.derived.isEmpty
#guard (NoFiniteRefinement.sig.stated.drop 2).map (·.rhs.spthy) = ["g(f(x0))"]

-- Rewriting doubles the argument at each step. Refinement must also bound term growth.
theory GrowingPattern begin
functions: f/1, g/2
equations [convergent]: f(x) = f(g(x,x))
end

#guard GrowingPattern.sig.derived.isEmpty
#guard (GrowingPattern.sig.stated.drop 2).map (·.rhs.spthy) = ["f(g(x0, x0))"]

/-- error: equation variables of sort nat cannot be represented by unsorted equation variables -/
#guard_msgs in
theory SortedPattern begin
builtins: natural-numbers
functions: f/1
equations: f(%x) = %x
end

-- Incomplete XOR laws remain ordinary equations, alongside nested uses of the same symbol.
-- A different operator in the same theory retains its full XOR presentation.
theory CustomAC begin
functions: add/2 [AC], op/2 [AC], e/0, wrap/1, take/1 [destructor]
equations: add(x, e) = x, op(op(x, y), x) = y, op(x, x) = e, op(e, x) = x,
  wrap(add(x, y)) = y, take(add(x, y)) = x
end

example : CustomAC.sig.ac = [⟨"add", none, some "take"⟩, ⟨"op", some "e", none⟩] := by decide
#guard (CustomAC.sig.stated.drop 2).map (·.lhs.spthy) = ["add(x0, e)", "wrap(add(x0, x1))"]
#guard (messageDeductionRules CustomAC.sig).any (·.name == "Elem_add")
#guard CustomAC.sig.equations.length = 4 + 2 + 2 + 3

theory ACDestructor begin
functions: remove/2 [AC, destructor], neutral/0
equations: remove(x, neutral) = x
end

#guard (destKRules ACDestructor.sig).map (·.name) = ["Dest_remove"]
#guard ACDestructor.sig.ac.map (·.name.text) = ["remove"]

theory SharedElement begin
functions: f/2 [AC], g/2 [AC], take/1 [destructor]
equations: take(f(x,y)) = x, take(g(x,y)) = y, take(f(x,y)) = y
end

example : SharedElement.sig.ac =
    [⟨"f", none, some "take"⟩, ⟨"g", none, some "take"⟩] := by decide
#guard (messageDeductionRules SharedElement.sig).filterMap
    (fun r => if r.name.startsWith "Elem_" then some r.name else none) == ["Elem_f", "Elem_g"]
#guard (SharedElement.sig.stated.drop 2).isEmpty

end Standalone
