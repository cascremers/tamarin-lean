# Choosing a proof technique

## Prove a statement in the trace semantics

Start by printing `T.deep` and `T.L.deep` as described in the [DSL guide](../tamarin/README.md). Make sure the statement uses the intended flags, restrictions and quantifier. For example, the direct [Token proof](../tamarin/TamarinStandaloneTests/Proofs/Token.lean) rewrites a universal property with `holds_allTraces_iff`, extracts the two action occurrences and bounds the consumption count using freshness.

Import a helper from [TamarinShared.ProtocolProofs](../tamarin/TamarinShared/ProtocolProofs/) for a reusable argument. [ActionArguments](../tamarin/TamarinShared/ProtocolProofs/ActionArguments.lean) derives sorted representatives for event arguments from a rule occurrence. Its [sorted substitution lemmas](../tamarin/TamarinShared/Sorted.lean) quantify over semantic messages. A byte representation is unnecessary. The shared library also contains [rewriting](../tamarin/TamarinShared/Common.lean), [equation laws](../tamarin/TamarinShared/Equations/Identities.lean) and [the semantic negation lemma](../tamarin/TamarinShared/NoTrace.lean).

## Transfer a DyLean proof

Use the [model guide](../tamarin/README.md#dylean-proof-kit) to derive the transition system from the same input. Check the correspondence theorem for the specific lemma. An invariant argument proves the base case and preservation under each rule. A replay instead supplies a concrete reachable execution. In either case finish by transferring the result to the original trace statement. Review the [correspondence proof](../tamarindylean/TamarinDyLean/Correspondence/Main.lean) and [transfer conditions](../tamarindylean/TamarinDyLean/Correspondence/Transfer.lean) before relying on a generated equivalence.

[PairedEvents](../tamarindylean/DyLeanExamples/PairedEvents.lean) works through a correspondence proof. A single rule logs `Tick` and `Tock` together. The proof uses the origin of a `Tick` to recover the other action at the same timepoint and then transfers the result to the original trace semantics. In `tamarindylean/` run `lake build DyLeanExamples.PairedEvents`. The final command in the example checks the axioms of the transferred theorem.

The model package keeps the historical `TamarinDyLean.ProtocolProofs.*` import paths for shared rules. New direct proofs can import `TamarinShared.ProtocolProofs.*`. The general evaluator is now `Tamarin.Semantics.Term.evalIn`. The model's specialized `Term.eval` takes a signature and a ground message. The two libraries can be imported together.

## Check a certificate

Choose the replay method based on what you want to check.

- **Constraint proof logs.** The [certificate builder](../tamarin-cert/TamarinCert/Builder.lean) replays the steps in an exported proof. The `tamarin-cert` package and its `certnative` target build without DyLean.
- **Execution traces.** [Graph replay](../tamarindylean/TamarinDyLean/Cert/GraphReplay.lean) reconstructs an execution from a recipe and checks the restrictions and lemma on the graph. It and the [trace replay modules](../tamarindylean/TamarinDyLean/Replay/) require DyLean. Follow the [DyLean setup instructions](../tamarin/README.md#dylean-proof-kit) and run `lake build` in `tamarindylean/` to build the full package.

[The core checker](../tamarin/TamarinCertCore/Check.lean) verifies constraint-solving steps. [Evidence](../tamarin/TamarinCertCore/Evidence.lean) packages the theory hypotheses, obtains a graph result and turns it into a trace conclusion under the stated conditions. Review these hypotheses, including restrictions on knowledge actions and variant coverage, for each application. A positive diagnostic from the driver by itself establishes no theorem.

Use [the full checker](../tamarin-cert/TamarinCert/Algebra/Main.lean) for the algebra-backed evidence constructors and checked families of substitutions. Import `TamarinCert.Builder` to read an export and `TamarinCert.Report` for diagnostics.

To check a lemma with [Tamarin.Cert.Driver.run](../tamarin-cert/TamarinCert/Driver.lean), supply the following inputs.

- A Tamarin proof export in JSON [format version 8](../tamarin/TamarinCertCore/Builder/Export.lean). If present, `revision` must be `0`.
- The shared theory file named by `theoryFile`. The [export reader](../tamarin-cert/TamarinCert/Report.lean) resolves this path relative to the JSON file.
- A theory registry of type `List (String × Theory)` and a list of data-only lemmas by theory key of type `List (String × List Lemma)`.

This checkout omits the generated registry and the workflow scripts `scripts/certify.py` and `scripts/certify_corpus.py`. You can build `certnative` without them. That target compiles the checker for linking into a client. Running the executable alone prints an informational message.

Older `TamarinDyLean.Cert.*` imports now use `TamarinCertCore.*` for ordinary constraint rules and `TamarinCert.*` for the builder, reports and algebra. The semantic no-trace lemma is in `TamarinShared.NoTrace`. The model-specific `TamarinDyLean.Cert.ActionOrigin` and `NatOrder` still use DyLean.

### Check the Diffie–Hellman rule table

Lean uses the 51 rules in [Table.lean](../tamarin/TamarinCertCore/DH/Table.lean) directly. To check their transcription, run `python3 scripts/dh_table.py --check` from the repository root. This optional [script](../scripts/dh_table.py) compares every row in order against the [bundled rules](../data/intruder_variants_dh.spthy) using only the Python standard library.

Tamarin generates these rules and caches them for reuse. The bundled file matches the [upstream data](https://github.com/tamarin-prover/tamarin-prover/blob/011643205781a70c48ec6d3b7d99a5cbb935bcce/data/intruder_variants_dh.spthy) byte for byte. Tamarin itself is distributed under the [GNU GPL](https://github.com/tamarin-prover/tamarin-prover/blob/011643205781a70c48ec6d3b7d99a5cbb935bcce/LICENSE).

## Use algebra during replay

The external algebra contract is isolated in [TamarinBridge](../tamarin-algebra-bridge/TamarinBridge/). Its [ground checker](../tamarin-algebra-bridge/TamarinBridge/GroundCheck.lean) establishes equations. [The integration package](../integration/TamarinIntegration/AlgebraCheck.lean) adds the conversion to equality of model values and the `tamarin_algebra` tactic. This conversion requires the disjointness and normalization hypotheses. Import `TamarinIntegration.AlgebraCheck` in place of `TamarinDyLean.Replay.AlgebraCheck` for those operations.

## Check the result

Run `#print axioms result` on the exported theorem. For a proof expected to use only `propext`, `Classical.choice` and `Quot.sound`, import `TamarinShared.Axioms` and run `#tamarin_check_axioms result`. Record any use of native evaluation separately. The [joint test](../tests/MethodTests/Combined.lean) illustrates these checks on named soundness and correspondence theorems.
