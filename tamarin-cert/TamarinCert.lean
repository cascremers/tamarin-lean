/-
  Lean checker for Tamarin constraint-solving proofs. See
  `docs/certification-design.md` for the workflow and
  `docs/certificate-checker-review-guide.md` for the proof obligations.

  * `Cert/Unify.lean`: substitutions and sorted syntactic unification;
  * `Cert/Deduction.lean`: the attacker's rules `ND`, as Tamarin computes them;
  * `Cert/DGraph.lean`: dependency graphs, normal dependency graphs, the normal-form
    hypothesis, and the reduction of a lemma to the absence of counterexamples;
  * `Cert/Guarded.lean`, `Cert/GuardedSat.lean`: guarded formulas and Tamarin's conversion
    to them, proven correct (`convert_sat`);
  * `Cert/System.lean`: constraint systems with guarded formulas, their models, the generic
    checker and its soundness (`checkWith_sound`);
  * `Cert/Subst.lean`: substitutions in formulas and systems, without capture (`NoCap`);
  * `Cert/Free.lean`: free variables (a system's truth depends only on its variables), and
    normal values (terms of irreducible symbols have them; `E`-equal ones are equal);
  * `Cert/Rename.lean`: substitution of timepoint variables, the substitution lemmas in
    semantic form, and blocks of quantifiers;
  * `Cert/FormulaSteps.lean`: the steps on formulas (conjunctions, disjunctions, opening
    existentials, instantiating universals) and their completeness;
  * `Cert/NodeSem.lean`: the semantics behind adding nodes: witnesses of actions and
    premises, rule instances as nodes, and unifying facts in a system;
  * `Cert/NodeSteps.lean`: the steps that add nodes (action and premise goals, `KU`
    premises), solve equations and detect cycles, and their completeness;
  * `Cert/Merge.lean`: merging node variables (DG2, DG3, DG4, unique `KU` and `KD`),
    clashes, and unifying two node constraints for one variable;
  * `Cert/Chains.lean`: `KD` premises and deconstruction chains;
  * `Cert/NormalSteps.lean`: ForbiddenKD, `KD` before `KU`, and impossible chains;
  * `Cert/FreshOrder.lean`: the consumer of `Fr(~x)` before the other nodes with `~x`;
  * `Cert/MoreSteps.lean`: renaming whole systems, ordering atoms, `¬(#i = #j)`, `¬(#i < #j)`;
  * `Cert/EvalAtoms.lean`: evaluating atoms in formulas (`evalFormulaAtoms`);
  * `Cert/PairKU.lean`: the parts of a pair or a multiset union the attacker knows
    (`requiresKU`, for the symbols of `ctorOnly`, of any arity);
  * `Cert/SameAs.lean`: a case of a step that is a sibling case up to the names of its
    variables and modulo the axioms (`sameAsStep`, `System.eqv`);
  * `Cert/Injective.lean`: injective facts: equal terms at a constant position, and the
    order of a node relative to an edge that carries the fact;
  * `Cert/InjMono.lean`: monotone positions of injective facts: two premises with equal
    terms at a strictly monotone position are one node's, and a subterm orders the nodes;
  * `Cert/Source.lean`: sources (precomputed case distinctions) applied as one step
    (`applySource`), from what a certified source states (`Source.OK`);
  * `Cert/Check.lean`: the steps together (`Step`, `Step.applyU`), each complete (`Step.complete`);
  * `Cert/Reuse.lean`: restrictions and reused lemmas in the initial system;
  * `Cert/SourceCert.lean`: the certificates of sources, the table of certified sources, and
    the certificate theorem with sources (`holds_of_certS`);
  * `Cert/Induction.lean`: trace induction: prefixes of normal graphs, the empty trace
    (`emptySat`), the induction hypothesis (`toIH`), pinned safety formulas, and the
    induction principle (`noCounterexampleMod_of_induction`);
  * `Cert/LastSteps.lean`: the steps of the induction's step case (`LStep`), complete for the
    models in which `ℓ` is the last node (`CompleteL`);
  * `Cert/InductionCert.lean`: the certificate theorem for lemmas proven by induction
    (`checkSI`, `holds_of_certSI`);
  * `Cert/DH/Table.lean`, `Cert/DH/Spec.lean`, `Cert/DH/Factor.lean`: Diffie-Hellman's
    deduction `NDSpec.dh`, with Tamarin's cached intruder rules as data (`DH.dhTable`, checked
    against Tamarin's file by `scripts/dh_table.py --check`), and the factor-restriction check
    of a theory's rules.

  The model side is stated modulo the axioms of AC and commutative symbols
  (`Cert/AC/Canon.lean`, `Cert/AC/Normal.lean`), and the checker takes its unifier as a
  parameter (`Cert/AC/Unify.lean`): `holds_of_certS` is the general theorem, and
  `noCounterexample_of_certS` its instance without such symbols, with syntactic unification.
-/
import TamarinCertCore.Fragment
import TamarinCertCore.Unify
import TamarinCertCore.Deduction
import TamarinCertCore.DGraph
import TamarinCertCore.Guarded
import TamarinCertCore.GuardedSat
import TamarinCertCore.System
import TamarinCertCore.Subst
import TamarinCertCore.Free
import TamarinCertCore.Rename
import TamarinCertCore.FormulaSteps
import TamarinCertCore.NodeSem
import TamarinCertCore.NodeSteps
import TamarinCertCore.Merge
import TamarinCertCore.Chains
import TamarinCertCore.NormalSteps
import TamarinCertCore.FreshOrder
import TamarinCertCore.MoreSteps
import TamarinCertCore.EvalAtoms
import TamarinCertCore.PairKU
import TamarinCertCore.Injective
import TamarinCertCore.InjMono
import TamarinCertCore.Disj
import TamarinCertCore.DisjFactor
import TamarinCertCore.Check
import TamarinCertCore.Reuse
import TamarinCertCore.SourceCert
import TamarinCertCore.Induction
import TamarinCertCore.LastSteps
import TamarinCertCore.InductionCert
import TamarinCertCore.DH.Spec
import TamarinCertCore.DH.Factor
import TamarinCertCore.FreshSubterm
import TamarinCertCore.Vacuity
import TamarinCertCore.Redundant
import TamarinCertCore.Annotated
import TamarinCert.SourceLabels
import TamarinCert.Algebra.Main
