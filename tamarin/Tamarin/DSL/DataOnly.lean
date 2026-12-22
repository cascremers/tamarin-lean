import Lean

/-! # Data-only lemmas (design decision D15, amended)

A lemma whose formula uses Tamarin's solver-internal fact `KU` (typically a `[sources]` typing
lemma or a `[reuse]` invariant) has no meaning on the traces of the semantics: no rule of the
semantics logs `KU`. With `tamarin.corpusLemmas`, the `theory` command emits such a lemma
 as **data only**: `<theory>.<lemma>.deep : Tamarin.Semantics.Lemma`, which is not a member
of `<theory>.deep`'s lemmas and has no `Prop` (`Holds`) definition. A universal certificate can be
checked as validity on normal dependency graphs and reused. An existential witness needs a
normal graph representing an admissible trace. Neither states `KU` on ordinary traces.

This module records the data-only lemmas of each theory, in the theory's order and with their
attributes, so that tools can list them: `dataOnlyLemmas`, the term `data_only_lemmas% T.deep`
(their `Lemma` values) and the command `#tamarin_data_only_lemmas T.deep`. -/

open Lean Elab Command Term Meta

namespace Tamarin.Elab

/-- A data-only lemma of a theory: the theory's namespace, the lemma's name in the source, its
    declaration `<theory>.<lemma>.deep` and its attributes as written (`sources`, `reuse`, …). -/
structure DataOnlyLemma where
  theory : Name
  name : String
  decl : Name
  attrs : List String
  deriving Inhabited, Repr

/-- The data-only lemmas of the theories of the environment, imported ones included. -/
initialize dataOnlyExt : SimplePersistentEnvExtension DataOnlyLemma (Array DataOnlyLemma) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := Array.push
    addImportedFn := fun as => as.foldl (· ++ ·) #[] }

/-- The data-only lemmas of the theory with namespace `theory`, in the theory's order. -/
def dataOnlyLemmas (env : Environment) (theory : Name) : List DataOnlyLemma :=
  (dataOnlyExt.getState env).toList.filter (·.theory == theory)

/-- The theory namespace of `T.deep` (the theory's data, named by the user). -/
private def theoryOfDeep (stx : Syntax) : CoreM Name := do
  let c ← realizeGlobalConstNoOverloadWithInfo stx
  unless c.isStr && c.getString! == "deep" do
    throwErrorAt stx m!"expected the data `<theory>.deep` of a theory, got `{c}`"
  return c.getPrefix

/-- `data_only_lemmas% T.deep : List Tamarin.Semantics.Lemma`: the data-only lemmas of the theory
    `T`, in its order (`[]` if it has none). -/
elab "data_only_lemmas% " t:ident : term => do
  let ls := dataOnlyLemmas (← getEnv) (← theoryOfDeep t)
  mkListLit (mkConst `Tamarin.Semantics.Lemma) (ls.map (mkConst ·.decl))

/-- `#tamarin_data_only_lemmas T.deep`: one line per data-only lemma of the theory `T`, in its
    order: its declaration and its attributes. -/
elab "#tamarin_data_only_lemmas " t:ident : command => do
  let ls := dataOnlyLemmas (← getEnv) (← liftCoreM (theoryOfDeep t))
  logInfo (if ls.isEmpty then "no data-only lemmas" else
    "\n".intercalate (ls.map fun l => s!"{l.decl} [{", ".intercalate l.attrs}]"))

end Tamarin.Elab
