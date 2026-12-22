/-
  Explicit rule variants (design document §14, item 35).

  Tamarin prints a rule together with the variants that it computed for it
  (`variants rule (modulo AC) R___VARIANT_1: …`), and reads such a theory back: its solver then
  uses the given variants in place of the rule. Each variant is a rule modulo AC whose instances
  must be in normal form ("the solver discards every rule instance with a term that is not in
  normal form", `Theory/Tools/Wellformedness.hs`); Tamarin checks, as a fatal well-formedness
  check (`variantsCheck`), that the given variants are the computed ones up to the renaming of
  variables and added actions, and that an added action cannot leave normal form.

  The DSL makes each variant a rule of the theory (a variant with an `Fr` premise or an embedded
  restriction is rejected, D140), with a guard in its precondition: building
  each application in the variant's facts that could rewrite (a root of an equation's left-hand
  side, a Diffie-Hellman, bilinear-pairing or exclusive-or symbol) rewrites nothing. For
  arguments in normal form this says that the instance is in normal form: the normalising
  constructor `app` gives the term as written, modulo associativity and commutativity
  (`acNode`; also of user-defined AC symbols and of the commutative `em`, D293).

  What the file defines, in reading order: `flatArgs` and `acNode` (the term `f(args)` as
  written, modulo AC), `Signature.rootNormal` (building `f(args)` rewrites nothing at its root)
  and `Signature.normalApps`, the guard that `Rule.exec` (`Semantics/RuleOfData.lean`) puts into
  the precondition of a variant, for the applications that the `theory` command lists (the
  rule's `normal [ … ]`).

  Where the evidence is that this is Tamarin's "instance in normal form": the comparison with
  Maude (`spthy2lean normtest`, D300) checks, for generated applications `f(args)`, that
  `rootNormal` holds of the arguments' normal forms exactly when Maude's normal form of
  `f(args)` is `f` applied to the arguments' normal forms, modulo AC.
-/
import TamarinDyLean.Semantics.Term

namespace Tamarin

open Semantics

open DY

section Variants

variable [Bytes.Def] [Bytes.Has AppF]
variable [Bytes.Has Literal.BytesPart.Functor] [Bytes.Has Random.BytesPart.Functor]

/-- The arguments of an associative and commutative symbol `f`, with nested `f`-terms
    flattened. -/
def flatArgs (f : String) (args : List Bytes) : List Bytes :=
  args.flatMap fun b => match b.view? AppF with
    | some x => if x.sym = f then x.args else [b]
    | none => [b]

/-- `f(args)` as written, modulo associativity and commutativity: for the multiset union,
    exclusive or, the Diffie-Hellman product and every user-defined AC symbol (`sig.ac`), nested
    applications flattened and the elements sorted (as `mkUnion` and `mkAC` sort them), with
    nothing cancelled and no unit dropped, so that an application that `mkAC` or `mkXor` changes
    is not the term as written; for the commutative pairing `em` of bilinear pairing (which `app`
    uses with Diffie-Hellman, as `bpApp`), its two arguments sorted (as `mkEm` sorts them);
    otherwise the node itself (D293). -/
def acNode (sig : Signature) (f : String) (args : List Bytes) : Bytes :=
  if (sig.multiset && f == "union") || (sig.xor && f == "xor") || (sig.dh && f == "mult") ||
      (sig.acSym? f).isSome then
    node f ((flatArgs f args).mergeSort (fun a b => compare a b != .gt))
  else if sig.dh && sig.bp && f == "em" then
    match args with
    | [p, q] => if compare p q != .gt then node f [p, q] else node f [q, p]
    | _ => node f args
  else node f args

/-- `f(args)` is in normal form at its root: the normalising constructor gives the term as
    written, modulo AC. For arguments in normal form, this means that no equation (or
    Diffie-Hellman or exclusive-or rule) rewrites the term at its root: a rewrite changes a
    term modulo AC, since Tamarin's rewriting terminates modulo AC. -/
def Semantics.Signature.rootNormal (sig : Signature) (f : String) (args : List Bytes) : Bool :=
  decide (app sig f args = acNode sig f args)

/-- The guard of an explicit variant: each listed application `f(args)` is in normal form at
    its root (`rootNormal`). -/
def Semantics.Signature.normalApps (sig : Signature) (apps : List (String × List Bytes)) : Bool :=
  apps.all fun p => sig.rootNormal p.1 p.2

end Variants

end Tamarin
