/-
  The `theory` command, part 7 of 13: the theory as data (`Tamarin.Semantics`, design document §15.4).

  What is here: the second form in which a theory is generated, as values of the syntax in
  `Tamarin/Semantics/` (`Tamarin.Semantics.TheoryTerm`, `Fact`, `Rule` and `Formula`, from `Terms.lean`,
  `FactsAndRules.lean` and `FormulaSyntax.lean`):
  the syntax of the semantics fragment, on which the semantics is defined
  (`Tamarin/Semantics/`) and from which the rules are derived (D229: `R := R.derive ()`,
  `Tamarin.Semantics.Rule.exec`, with the rule as written as its equation `R.eq_1`; `ruleCode` in
  `DSL/Emit.lean`).

  * `termSemantics`, `factSemantics`, `formSemantics`, `ruleSemantics`: a term, fact, formula, rule as data, or
    `none` where `Tamarin.Semantics` cannot express it (`last`).
  * `toSemanticsTexts`: `Fact.toSemantics` and `Action.toSemantics` (a fact or action of the theory as a
    `TamarinDyLean.DFact`); `factDecoderTexts`, `actionDecoderTexts`: `Fact.decode?`,
    `Action.decode?` and `Action.ofSemantics?` (back from data); `actionBridgeTexts`:
    `Action.ofSemantics_toSemantics`, `Action.toSemantics_ofSemantics`, `actAt_iff`.
  * `dslText`, `modelSimp`: the model's formula for a generated formula and the definitions
    that `simp` unfolds to show `L.deep_iff` (each lemma and restriction is its data's
    formula; decision D34).

  For a reader who checks the embedding: a lemma `L` and a restriction are the text of
  `DSL/Emit.lean`, and their data (`L.deep`) is a second form, proved equal (`L.deep_iff`). A
  rule `R` that is derived from its data is defined through this module: `R := R.derive ()`
  reads `R.deep` (`ruleSemantics`) with `Fact.decode?` and `Action.decode?`
  (`Tamarin.Semantics.Rule.exec`, `TamarinDyLean/Semantics/RuleOfData.lean`). The kernel checks that
  this is the record that `ruleCode` of `DSL/Emit.lean` writes (`R.eq_1`), so the record may be
  checked in its place, and that it agrees with the model of its data for all instantiations
  (`R.agrees`). The data form is the bridge to the semantics (`semantics_iff_dsl`,
  `Correspondence/Main.lean`; per theory `L.semantics_iff_dsl` and `L.semantics_iff`, `SemanticsIff.lean`). Compare `termSemantics` … `ruleSemantics` with
  `Tamarin/Semantics/Terms.lean`, `FactsAndRules.lean` and `FormulaSyntax.lean`.
-/
import Tamarin.DSL.EncodeTheoryData

open Lean Elab Command

namespace Tamarin.Elab

/-- The definitions that `simp` unfolds to show that a generated formula is the model's. -/
def modelSimp : String :=
  "Action.ofSemantics?, TamarinDyLean.guardBy, Tamarin.Semantics.Formula.dsl, TamarinDyLean.actAtVia, TamarinDyLean.updEnv, " ++
  "TamarinDyLean.updTime, Tamarin.Semantics.Term.ev, Tamarin.Semantics.Term.evs, Tamarin.tuple, " ++
  "Tamarin.Semantics.Formula.nfVars, Tamarin.Semantics.Formula.nfVarsRec, Tamarin.Semantics.Term.nfVars, Tamarin.Semantics.Term.vars, Tamarin.Semantics.Term.varsList, " ++
  "TamarinDyLean.nfSym, Tamarin.Semantics.Signature.dhSyms, Tamarin.Semantics.Signature.bpSyms, sig_multiset, sig_dh, sig_xor, sig_bp, sig_ac, " ++
  "TamarinDyLean.appN, TamarinDyLean.isPubOf, TamarinDyLean.subtermOf, TamarinDyLean.subtermACNames, sig_freeUnionGt2, sig_nat"

/-- The model's formula for a generated theory, with actions read through
    `Action.ofSemantics?` (the right-hand side of the tests of decision D34). -/
def dslText (deepFormula : String) : String :=
  "Tamarin.Semantics.Formula.dsl sig (TamarinDyLean.actAtVia Action.ofSemantics? tr) " ++
  "(fun _ => TamarinDyLean.dflt) (fun _ => 0) " ++ deepFormula

/-! ## Rules as data, and reading facts back from data (D229) -/

/-- The commands that define `Fact.decode?` (D229): the fact of the theory with the number of
    arguments, the name and the multiplicity of a `TamarinDyLean.DFact`, if any, as `Action.decode?`
    for actions (by arity, then in chains of at most 32 tests). With the multiplicity, a decoded
    fact is the `DFact` again under `Fact.toSemantics`. -/
def factDecoderTexts (ns : String) (facts : List (String × Nat)) (factPers : List (String × Bool)) :
    CommandElabM (List String) := do
  let chunkSize := 32
  let arities := (facts.map (·.2)).eraseDups.mergeSort (· ≤ ·)
  let mut out : List String := []
  let mut decCases : List String := []
  for n in arities do
    let bucket := facts.filter (·.2 == n)
    let xs := (List.range n).map (fun i => s!"x{i+1}")
    let params := String.join (xs.map fun x => s!" ({x} : DY.Bytes)")
    let args := String.join (xs.map (" " ++ ·))
    let nChunks := (bucket.length + chunkSize - 1) / chunkSize
    let decName := fun (j : Nat) => if j == 0 then s!"Fact.decode?{n}" else s!"Fact.decode?{n}_{j}"
    for j in (List.range nChunks).reverse do
      let tests ← ((bucket.drop (j * chunkSize)).take chunkSize).mapM fun (f, _) => do
        return s!"  if name = {f.quote} ∧ pers = {(factPers.lookup f).getD false} then some (.{← esc f}{args}) else\n"
      let rest := if j + 1 < nChunks then s!"  {decName (j + 1)} name pers{args}" else "  none"
      out := out ++ [s!"/-- The fact with {n} argument(s), the given name and multiplicity, if any (part {j + 1} of {nChunks}). -/\n" ++
        s!"def {decName j} (name : String) (pers : Bool){params} : Option _root_.{ns}.Fact :=\n" ++
        String.join tests ++ rest]
    decCases := decCases ++ [s!"  | {listPattern xs} => {decName 0} f.name f.persistent{args}\n"]
  return out ++ ["/-- The fact named by a `TamarinDyLean.DFact`, by its number of arguments, its name and its multiplicity (D229). -/\n" ++
    "def Fact.decode? (f : TamarinDyLean.DFact) : Option _root_." ++ ns ++ ".Fact :=\n" ++
    (if facts.isEmpty then "  none" else "  match f.args with\n" ++ String.join decCases ++ "  | _ => none")]

/-! ## Facts and actions as data, and actions read back from data -/

/-- The commands that define `Fact.toSemantics` and `Action.toSemantics`: a fact or an action as data
    (`TamarinDyLean.DFact`: name, multiplicity, arguments), for the tests of decision D34. -/
def toSemanticsTexts (ns : String) (facts : List (String × Nat)) (factPers : List (String × Bool))
    (actions : List (String × Nat)) : CommandElabM (List String) := do
  let factSemanticsCases ← facts.mapM fun (f, n) => do
    let c ← esc f
    let xs := (List.range n).map (fun i => s!"x{i+1}")
    return s!"  | .{c}{String.join (xs.map (" " ++ ·))} => ⟨{f.quote}, {(factPers.lookup f).getD false}, {bracketList xs}⟩\n"
  let actionSemanticsCases ← actions.mapM fun (a, n) => do
    let c ← esc a
    let xs := (List.range n).map (fun i => s!"x{i+1}")
    return s!"  | .{c}{String.join (xs.map (" " ++ ·))} => ⟨{(baseName a).quote}, {a.startsWith "!"}, {bracketList xs}⟩\n"
  return [
    ("/-- A fact as data (`TamarinDyLean.DFact`). -/\ndef Fact.toSemantics : _root_." ++ ns ++
    ".Fact → TamarinDyLean.DFact" ++
    (if facts.isEmpty then " := fun f => nomatch f" else "\n" ++ String.join factSemanticsCases)),
    ("/-- An action as data (`TamarinDyLean.DFact`, keeping its multiplicity `!`). -/\ndef Action.toSemantics : _root_." ++
    ns ++ ".Action → TamarinDyLean.DFact" ++
    (if actions.isEmpty then " := fun a => nomatch a" else "\n" ++ String.join actionSemanticsCases))]

/-- The commands that define `Action.decode?` and `Action.ofSemantics?`, and the names of the
    definitions that `simp` unfolds to evaluate them (D84, D223).

    `Action.decode?` reads an action back from a `TamarinDyLean.DFact`: it looks at the number of
    arguments first and then compares the name with the names of the actions of that arity only,
    in chains of at most 32 tests per definition (`Action.decode?<n>`, continued by
    `Action.decode?<n>_<j>`): a single chain of `k` nested `if`s needs a recursion depth linear in
    `k` (D160), and each proof of `actionBridgeTexts` compares a name only with the names of its
    arity. `Action.ofSemantics?` keeps the decoded action only if it encodes back to the fact
    (`TamarinDyLean.guardBy`), which makes `Action.toSemantics_ofSemantics` generic. The names contain `?`,
    which Tamarin names cannot, so they cannot clash with an action constructor. -/
def actionDecoderTexts (ns : String) (actions : List (String × Nat)) :
    CommandElabM (List String × List String) := do
  let chunkSize := 32
  let arities := (actions.map (·.2)).eraseDups.mergeSort (· ≤ ·)
  let mut out : List String := []
  let mut decNames : List String := []
  let mut decCases : List String := []
  for n in arities do
    let bucket := actions.filter (·.2 == n)
    let xs := (List.range n).map (fun i => s!"x{i+1}")
    let params := String.join (xs.map fun x => s!" ({x} : DY.Bytes)")
    let args := String.join (xs.map (" " ++ ·))
    let nChunks := (bucket.length + chunkSize - 1) / chunkSize
    let decName := fun (j : Nat) => if j == 0 then s!"Action.decode?{n}" else s!"Action.decode?{n}_{j}"
    -- The last chain first: each chain ends with a call of the next.
    for j in (List.range nChunks).reverse do
      let tests ← ((bucket.drop (j * chunkSize)).take chunkSize).mapM fun (a, _) => do
        return s!"  if name = {(baseName a).quote} ∧ pers = {a.startsWith "!"} then some (.{← esc a}{args}) else\n"
      let rest := if j + 1 < nChunks then s!"  {decName (j + 1)} name pers{args}" else "  none"
      out := out ++ [s!"/-- The action with {n} argument(s), the given name and multiplicity, if any (part {j + 1} of {nChunks}). -/\n" ++
        s!"def {decName j} (name : String) (pers : Bool){params} : Option _root_.{ns}.Action :=\n" ++
        String.join tests ++ rest]
      decNames := decNames ++ [decName j]
    decCases := decCases ++ [s!"  | {listPattern xs} => {decName 0} f.name f.persistent{args}\n"]
  return (out ++ [
    ("/-- The action named by a `TamarinDyLean.DFact`, by its number of arguments, its name and its multiplicity. -/\n" ++
    "def Action.decode? (f : TamarinDyLean.DFact) : Option _root_." ++ ns ++ ".Action :=\n" ++
    (if actions.isEmpty then "  none" else "  match f.args with\n" ++ String.join decCases ++ "  | _ => none")),
    ("/-- The action of a `TamarinDyLean.DFact`, if any: the decoded action, if it is the fact as data. -/\n" ++
    "def Action.ofSemantics? (f : TamarinDyLean.DFact) : Option _root_." ++ ns ++ ".Action :=\n" ++
    "  TamarinDyLean.guardBy Action.toSemantics Action.decode? f")], decNames)

/-- The commands that state `Action.ofSemantics_toSemantics`, `Action.toSemantics_ofSemantics` and `actAt_iff`: the
    model's action atoms on a trace are its actions as data (for proofs on concrete traces,
    `TamarinDyLean.ev`, design document §11 item 10). Only for a theory without an action name used
    with both multiplicities (there `Action.toSemantics`, without `!`, is not injective). `decSimp`
    lists the decoder's definitions (`actionDecoderTexts`).

    `ofSemantics_toSemantics`: for each action, `simp` evaluates the decoder on the action as data,
    comparing its name with the names of the same arity before it (the quadratic part that
    remains: the names of an arity must be distinct). `toSemantics_ofSemantics` holds by the guard.
    Lean's default limits suffice (150 one-argument actions: `tests/spthy/manyActions.spthy`);
    as a margin, the heartbeats grow quadratically with the largest arity's `b` actions
    above 55 (D84). -/
def actionBridgeTexts (ns : String) (actions : List (String × Nat)) (decSimp : String) :
    CommandElabM (List String) := do
  let arities := (actions.map (·.2)).eraseDups.mergeSort (· ≤ ·)
  let b := arities.foldl (fun m n => max m (actions.filter (·.2 == n)).length) 0
  let hb := maxHeartbeats.get (← getOptions)
  let limits := if hb != 0 && 64 * b * b > hb then s!"set_option maxHeartbeats {64 * b * b} in\n" else ""
  return [
    (limits ++ "/-- `Action.ofSemantics?` inverts `Action.toSemantics`. -/\n" ++
    "theorem Action.ofSemantics_toSemantics (a : _root_." ++ ns ++ ".Action) : Action.ofSemantics? a.toSemantics = some a :=\n" ++
    s!"  TamarinDyLean.guardBy_of_dec (by cases a <;> simp only [{decSimp}, String.reduceEq, Bool.false_eq_true, Bool.true_eq_false, and_self, and_false, false_and, and_true, true_and, ↓reduceIte])"),
    ("/-- `Action.ofSemantics?` only answers with a preimage under `Action.toSemantics`. -/\n" ++
    "theorem Action.toSemantics_ofSemantics {f : TamarinDyLean.DFact} {a : _root_." ++ ns ++ ".Action}\n" ++
    "    (h : Action.ofSemantics? f = some a) : a.toSemantics = f :=\n" ++
    "  TamarinDyLean.guardBy_enc h"),
    ("/-- The model's action atoms on a trace are its actions as data. -/\n" ++
    "theorem actAt_iff (tr : DY.ExecTrace) : ∀ n x, TamarinDyLean.actAtVia Action.ofSemantics? tr n x ↔\n" ++
    "    (n, x) ∈ TamarinDyLean.actsOf Action.toSemantics tr :=\n" ++
    "  TamarinDyLean.actAtVia_iff _ _ Action.ofSemantics_toSemantics (fun _ _ => Action.toSemantics_ofSemantics) tr")]

end Tamarin.Elab
