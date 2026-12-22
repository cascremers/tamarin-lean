import TamarinBridge.Algebra

namespace Tamarin.Replay.Algebra

open Tamarin.Semantics
open TamarinAlgebra.Api (Symbol)

/-- The name tables shared by the signature, its rules, and both endpoints of
a reduction. Public atoms and nullary functions use separate namespaces. -/
structure Encoding where
  builtins : List (FunctionSymbolName × Symbol)
  free : List FunSym
  ac : List ACSym
  publics : List String

def Encoding.ofSignature (sig : Signature) (publics : List String) : Encoding := Id.run do
  let builtins : List (FunctionSymbolName × Symbol) :=
    (if sig.dh then [("exp", .exp), ("mult", .mult), ("inv", .inv),
      (BuiltinConstant.dhOne, .one), (BuiltinConstant.dhNeutral, .dhNeutral)] else []) ++
    (if sig.xor then [("xor", .xor), (BuiltinConstant.xorZero, .zero)] else []) ++
    (if sig.bp then [("pmult", .pmult), ("em", .em)] else []) ++
    (if sig.multiset then [("union", .union)] else [])
  return ⟨builtins, sig.funs.filter (fun f =>
    !(builtins.any (·.1 == f.name) || sig.ac.any (·.name == f.name))), sig.ac, publics⟩

def Encoding.symbol (e : Encoding) (f : FunctionSymbolName) : Option Symbol :=
  e.builtins.lookup f <|> (e.ac.findIdx? (·.name == f)).map .userAC <|>
    (e.free.findIdx? (·.name == f)).map .user

def Encoding.symbolName (e : Encoding) : Symbol → FunctionSymbolName
  | .user i => (e.free[i]?.map (·.name)).getD ""
  | .userAC i => (e.ac[i]?.map (·.name)).getD ""
  | sym => ((e.builtins.find? (·.2 == sym)).map Prod.fst).getD ""

def Encoding.ground (e : Encoding) : GTerm → Option TamarinAlgebra.Api.Term
  | .fresh i => some (.name i .fresh)
  | .pub s => (e.publics.idxOf? s).map (.name · .pub)
  | .app f args => do return .app (← e.symbol f) (← args.mapM (Encoding.ground e))

mutual
/-- A side of an equation as a term of the library's interface. The recursion is structural,
    so that the kernel evaluates it (`decide +kernel`). -/
def Encoding.rhs (e : Encoding) : EquationTerm → Option TamarinAlgebra.Api.Term
  | .var i => some (.var i .msg)
  | .app f args =>
    match e.symbol f, Encoding.rhsList e args with
    | some g, some xs => some (.app g xs)
    | _, _ => none
  | .fresh n => nomatch n
  | .pub p => nomatch p
def Encoding.rhsList (e : Encoding) : List EquationTerm → Option (List TamarinAlgebra.Api.Term)
  | [] => some []
  | t :: ts =>
    match Encoding.rhs e t, Encoding.rhsList e ts with
    | some x, some xs => some (x :: xs)
    | _, _ => none
end

def Encoding.theory (e : Encoding) (sig : Signature) : Option TamarinAlgebra.Api.Theory := do
  guard (e.free.all (fun f => f.arity < UInt64.size) && e.ac.length < UInt64.size)
  -- The backend supplies the builtin rewrite tables. A user AC operator with
  -- cancellation has its own rewrite rules; its element destructor is a
  -- knowledge rule and does not contribute an equation.
  let rules := sig.rules ++ e.ac.flatMap (fun s =>
    if s.unit.isSome then s.eqs.drop 2 ++ [cancelRule s.name] else [])
  let rs ← rules.mapM (fun r => do return (← e.rhs r.lhs, ← e.rhs r.rhs))
  -- Replay has already evaluated natural arithmetic to public number literals.
  -- Signature.allEquations has no AC axiom for applications of %+ to GTerms.
  return { signature := { dh := sig.dh, bp := sig.bp, xor := sig.xor, nat := false,
                          mset := sig.multiset, free := (e.free.map (·.arity.toUInt64)).toArray,
                          ac := e.ac.length.toUInt64 }, rules := rs }

/-- A list of rewrite rules as rules of the library's interface: the argument of
`TamarinAlgebra.Api.Theory.rulesAgree`. -/
def Encoding.rules (e : Encoding) (rs : List Equation) :
    Option (List (TamarinAlgebra.Api.Term × TamarinAlgebra.Api.Term)) :=
  match rs with
  | [] => some []
  | r :: rs =>
    match e.rhs r.lhs, e.rhs r.rhs, Encoding.rules e rs with
    | some l, some u, some xs => some ((l, u) :: xs)
    | _, _, _ => none

/-- Only the decoded endpoints are ever used as local facts. The checks in
`of_reduce` reject a mismatched table, symbol, name or endpoint. A symbol of the
theory is read through the symbol of the interface that writes it
(`Theory.freeSym`, `Theory.cSym`, `Theory.acSym`). -/
def Encoding.symbols (e : Encoding) (T : TamarinAlgebra.Api.Theory) : Symbols T.Sig where
  free f := e.symbolName (T.freeSym f)
  comm f := e.symbolName (T.cSym f)
  ac f := e.symbolName (T.acSym f)

/-- The reading of a name of the replay, from its identifier and sort: a fresh name is its
number, a public name the entry of `publics`. -/
def Encoding.nameMsg (e : Encoding) : Nat × TamarinAlgebra.SortId → Msg Nat String
  | (i, .fresh) => .fresh i
  | (i, _) => .pub (e.publics[i]?.getD "")

/-- The names of the replay: a fresh name is its number, a public name the entry of
`publics`. -/
def Encoding.names (e : Encoding) (T : TamarinAlgebra.Api.Theory) : Names Nat String T.Sig where
  toSymbols := e.symbols T
  atom a := e.nameMsg (T.nameOf a)

private def swapRule (f : FunctionSymbolName) : Equation :=
  ⟨.app f [.var 3, .var 4], .app f [.var 4, .var 3]⟩

/-- The axioms of the commutative and AC symbols of the theory (`Theory.cSymbols`,
`Theory.acSymbols`) are local equations. -/
def Encoding.basisChecks (e : Encoding) (T : TamarinAlgebra.Api.Theory) (E : List Equation) : Bool :=
  T.cSymbols.all (fun g => E.contains (swapRule (e.symbolName g))) &&
  T.acSymbols.all (fun g => (Semantics.acEqs (e.symbolName g)).all E.contains)

theorem Encoding.laws {e : Encoding} {T : TamarinAlgebra.Api.Theory} {E : List Equation}
    {R : TamarinAlgebra.Problem T.Sig} (valid : T.signature.valid = true)
    (hb : e.basisChecks T E = true)
    (hr : R.all (ruleChecks (e.symbols T) E) = true) : Laws (e.names T) E R := by
  obtain ⟨-, hc, hac, -⟩ := TamarinAlgebra.Api.sig_symbols valid
  simp only [Encoding.basisChecks, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at hb
  exact {
    comm_swap := fun f a b => by
      have h := hb.1 _ (hc f)
      apply EqE.step
      change Step E (.app (e.symbolName (T.cSym f)) [a,b]) (.app (e.symbolName (T.cSym f)) [b,a])
      simpa [swapRule, EquationTerm.inst_var, EquationTerm.inst_app] using
        (Step.root h (fun i => if i = 3 then a else b))
    ac_swap := fun f a b => by
      let op : ACSym := { name := e.symbolName (T.acSym f) }
      apply EqE.sum_comm (s := op) _ a b
      intro r hr
      exact hb.2 _ (hac f) r (by simpa [ACSym.eqs, op] using hr)
    ac_assoc := fun f a b c => by
      let op : ACSym := { name := e.symbolName (T.acSym f) }
      apply EqE.symm
      apply EqE.sum_assoc (s := op) _ a b c
      intro r hr
      exact hb.2 _ (hac f) r (by simpa [ACSym.eqs, op] using hr)
    rule := rules_of_check _ hr }

end Tamarin.Replay.Algebra
