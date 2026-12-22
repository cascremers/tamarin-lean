# Tamarin semantics and proof methods in Lean

If you use this software in your research, please cite our paper. See [`CITATION.cff`](CITATION.cff) for citation metadata.

> Cas Cremers, Kevin Milner, and Théophile Wallez. [Formal Semantics for the Tamarin Prover's Language in Lean, enabling Effective Proof Methods and Tamarin Proof Certification](https://eprint.iacr.org/2026/3385). Cryptology ePrint Archive, Paper 2026/3385.

This directory is a standalone project. The parser, trace semantics, direct proofs and certificate core need only [elan](https://github.com/leanprover/elan) and the pinned Lean toolchain. Install Git for the optional backends. Lake fetches their pinned dependencies on first use.

## Start with a direct proof

```sh
cd tamarin
lake build
lake env lean TamarinStandaloneTests/Proofs/Token.lean
```

[Read a theory and check its statement](tamarin/README.md). [Token](tamarin/TamarinStandaloneTests/Proofs/Token.lean) proves that a linear token can be used at most once. [The proof guide](AGENTS.md) describes the input, flags, conclusion and axiom checks to record.

## Read your own theory

The optional [converter](tools/convert.py) needs Python 3.10 or later and its standard library. Run it from this directory. Keep the output outside the checkout if the study project verifies this source tree.

```sh
python3 tools/convert.py /path/to/Model.spthy -o ../Work.lean
(cd tamarin && lake build && lake env lean ../../Work.lean)
```

Pass `-D FLAG` for each enabled flag. For a derived model, add `--dylean` and run the second command from `tamarindylean` in place of `tamarin`. The converter preserves the theory text and records the input directory for includes. Lean reads the theory when it checks the generated file. Check the statement and axioms separately.

## Choose a component

Run each command in its listed directory. None requires the case study repository.

| Directory | Build | Public imports | External Lean packages |
|---|---|---|---|
| [tamarin](tamarin/) | `lake build` | `Tamarin.DSL`, `Tamarin.Semantics`, `Tamarin.Proofs`, `TamarinShared` | None |
| [tamarin](tamarin/) | `lake build TamarinCertCore` | `TamarinCertCore` | None |
| [tamarindylean](tamarindylean/) | `lake build` | `TamarinDyLean.DyLeanProof` | DyLean |
| [tamarin-algebra-bridge](tamarin-algebra-bridge/) | `lake build` | `TamarinBridge` | tamarin-algebra |
| [tamarin-cert](tamarin-cert/) | `lake build TamarinCert certnative` | `TamarinCert`, `TamarinCert.Report`, `TamarinCert.Driver` | tamarin-algebra |
| [integration](integration/) | `lake build` | `TamarinIntegration.AlgebraCheck` | Both |
| [tests](tests/) | `lake build` | [Joint import and axiom checks](tests/MethodTests/Combined.lean) | Both |

The `tamarin-cert` package replays constraint proof logs without DyLean. To replay a concrete execution trace, use [`tamarindylean`](tamarin/README.md#dylean-proof-kit), which requires DyLean. See [Checking a certificate](docs/methods.md#check-a-certificate) for the inputs to each workflow.

See [Choosing a proof technique](docs/methods.md) for proof boundaries and migration details. Each component has its own Lake manifest. A downstream project can require the appropriate package by its directory, or use a Git dependency with that directory as `subDir`. Keep all components at one revision. For example, a sibling project can add the following to its `lakefile.toml`.

```toml
[[require]]
name = "tamarin"
path = "../tamarin-lean/tamarin"
```

The companion repository for the case studies and their statement index is [`cascremers/tamarin-lean-proofs`](https://github.com/cascremers/tamarin-lean-proofs). The two trees share no tracked source links.

Original contributions by Cas Cremers, Kevin Milner, and Théophile Wallez are under [CC BY 4.0](LICENSE).
