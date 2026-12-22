# Tamarin in Lean

We first show how to use your own spthy file in Lean, e.g., for inspection of the translation or to establish manual proofs. Afterwards, we give pointers on how you can check the semantics.

## How to use your own spthy file in Lean

[Install elan](https://github.com/leanprover/elan#installation) and run `lake build` here. Create `Work.lean` in this directory. Replace `T` and `L` with your theory and lemma names.

```lean
import Tamarin.DSL
import Tamarin.Proofs
open Tamarin.DSL

-- Paste the .spthy text here, including end.
#end_spthy

open Tamarin.Semantics
#print T.deep
#print T.L.deep
example : T.L = Holds FV PV T.deep T.L.deep := rfl
```

### Match the Tamarin configuration

We recommended to inline any included files. If you want to retain `#include` directives, keep the directory structure of the files they load. Lean resolves those paths relative to `Work.lean` by default. If the original theory is in a subdirectory called `models`, put `set_option tamarin.includeDir "models"` before the pasted theory so Lean can find the same files.

Flags select which `#ifdef` blocks Lean reads. A different selection can change the rules, restrictions or even the lemma you want to prove. If you run Tamarin with `-D A -D B`, put `set_option tamarin.flags "A,B"` before the theory. Omit this option if you use no flags.

### Check what Lean read

Run `lake env lean Work.lean` from this directory. Rerun it after editing an included file because `lake build` does not track those changes.

Read the warnings carefully. For example, a “data only” warning for `L` means Lean recorded the formula as `T.L.deep` but generated no proposition `T.L` to prove.

Compare the output with the parts of your source active under the chosen flags.

- `#print T.deep` lists the rules, restrictions and lemmas Lean included in the theory.
- `#print T.L.deep` shows the formula and whether it must hold for all traces or for at least one.
- To inspect each rule or restriction, add `#print T.R.deep` after `#end_spthy`, replacing `R` with its name, and rerun Lean. Rules determine which steps are possible. Restrictions determine which traces count when checking the lemma.

For a machine-readable account of the theory, import `TamarinShared.DSL.Inspect` and place `#tamarin_inspect_input` immediately before the theory.

## Develop a proof by hand

The `rfl` check above confirms that `T.L` is the proposition obtained by applying `Holds` to the theory and lemma you inspected. You still need to prove `T.L` or its negation `¬ T.L`.

### Direct proof

In `tamarin/Work.lean`, add `theorem result : T.L := by` or `theorem result : ¬ T.L := by` and supply the proof. The [Token example](TamarinStandaloneTests/Proofs/Token.lean) proves that a token can be used at most once. Each token has a fresh identifier, and using it consumes it. Run `lake env lean Work.lean` from `tamarin/` to check yours.

### DyLean proof kit

Use the DyLean proof kit when several lemmas rely on the same facts about what the adversary can learn. You state those facts as an invariant and prove that each protocol rule preserves it. [DyLean's invariant theorem](../tamarindylean/TamarinDyLean/ProtocolProofs/TraceInv.lean) then lets you reuse that argument across all reachable traces, even with unbounded sessions. For a simple property like the one in the Token example, a direct proof often takes less setup.

Install Git and make sure you can reach GitHub so Lake can fetch the [pinned DyLean revision](../tamarindylean/lakefile.toml) on the first build. Run these commands from the repository root.

```sh
cd tamarindylean
lake build TamarinDyLean.DyLeanProof
```

See [PairedEvents](../tamarindylean/DyLeanExamples/PairedEvents.lean) for a complete example. To try your own model, create `tamarindylean/Work.lean`. Match the [flags and includes](#match-the-tamarin-configuration) and replace `T` and `L` with your theory and lemma names.

```lean
import TamarinDyLean.DyLeanProof
open Tamarin.DSL

-- Paste the complete .spthy file here, including end.
#end_spthy

#tamarin_dylean T.deep as T.Model
namespace T.Model
#tamarin_model_correspondence
#tamarin_model_lemmas T.deep
end T.Model
#check T.L.semantics_iff_dsl
```

Run `lake env lean Work.lean` from `tamarindylean/`. If Lean establishes the equivalence, prove `T.Model.Holds T.L.deep` and apply `T.L.semantics_iff_dsl.mpr` to obtain `T.L`. You can reuse the [invariant library](../tamarindylean/TamarinDyLean/ProtocolProofs/).

## Check the semantics

Lean checks your proof against the definitions in this archive. To see whether the proof answers the question you asked in Tamarin, compare those definitions with the [Tamarin in Lean paper](https://eprint.iacr.org/2026/3385) or with the [Tamarin book](https://tamarin-prover.com/book/). The section numbers below refer to draft 0.9.5.

- *Which executions are possible?* In [`Execution.Valid` and `IsTrace`](Tamarin/Semantics/ExecutionsAndTraces.lean), check that an execution starts from an empty state, follows the rules and never generates the same fresh value twice. Each step contributes its actions to the trace (§3.2.2).
- *Which traces count?* In [`Holds` and `Theory.IsAdmissibleTrace`](Tamarin/Semantics/Restrictions.lean), check that both kinds of lemma consider only traces of valid executions that satisfy every restriction (§5.10.2). The formula must hold on every such trace for `all-traces` and on at least one such trace for `exists-trace`.
- *What makes the formula true?* In [`Models` and `Sat`](Tamarin/Semantics/FormulaSemantics.lean), follow the clauses your lemma uses (§5.2). For example, `Finished(x) @ i` requires that action at position `i`, and `j < i` requires a strictly earlier time.

Consider a lemma stating that every `Finished(x)` has an earlier `Start(x)`. If a restriction rules out every trace containing `Finished`, the lemma holds trivially. Proving a second lemma, `lemma can_finish: exists-trace "Ex x #i. Finished(x) @ i"`, shows that completion is possible under the same restrictions.

Running `lake build` checks [worked examples from the book and related tests](TamarinStandaloneTests/SemanticsTests.lean). For example, `notE3_invalid` shows that two individually valid steps can form an invalid execution if both generate the same fresh value. Passing these tests establishes agreement on specific cases only.
