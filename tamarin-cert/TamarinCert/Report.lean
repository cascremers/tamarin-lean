/-
  Diagnostics for certcheck and generated certificates. The reports show the
  theory checks, reconstruction result and first failing step. The theorem
  of_reportCheck extracts the checked Boolean from a successful report.
  Proofs use that Boolean, independently of the diagnostic text.

  * `theoryLine`: the hypotheses of `holds_of_certS_checked` and `holds_of_certS_ac_checked`
    (`Cert/Algebra/Main.lean`) that concern the theory alone, with the parts of `certFragment`
    and of `sigCertBOk` that fail (`fragmentFailures`, `sigCertBFailures`); `canonLine`:
    `sigChecks`.
  * `checkedVariants`, `variantsLine`: the rule variants of `checkVariants` on the families of
    the library's search (`variantFamilies`), or the numeric presentation for counters.
  * `lemmaLine`, `lemmaLineIn`: the builder and `checkS` on an export, with the restrictions and
    the given lemmas in the initial system (for a proof by induction `checkSI`, with them in the
    step case's system, and the note `induction=1`); for a rejected certificate `failAt` gives
    the path of the first step that does not apply (`siWhy`: the condition of `checkSI` that
    fails).
  * `renameExport`: the export with the function symbols that the reader renames.

  The attacker's deduction is the theory's (`Builder.ndOf`: `NDSpec.dh` with Diffie-Hellman,
  else `NDSpec.std`), as in the generated files. `theoryLine` also gives the hypotheses of
  `Evidence.of_dh` on the signature (`sigDHB`) and `factorRestricted` of the rules;
  `variantsLine` gives `factorRestricted` of the variants.
-/
import TamarinCert.Builder
import TamarinShared.NoTrace
import TamarinCertCore.Variants
import TamarinCertCore.TraceReuse
import TamarinCertCore.NormalForm.Deduce
import TamarinCert.Algebra.Variants
import TamarinCert.Algebra.Main
import TamarinShared.Equations.ConvergentCheck

namespace CertReport

open Tamarin.Semantics Tamarin.Cert Tamarin.Cert.Builder Tamarin.Cert.NormalForm

/-- The steps of a certificate. -/
partial def certSize {S : Type} : CertTree S Empty → Nat
  | .step _ cs => 1 + (cs.map certSize).foldl (· + ·) 0
  | .leaf c => nomatch c

/-- How many steps of the checker (`LStep.base`) in the certificate satisfy `p`. -/
partial def countSteps (p : Step → Bool) : LCert → Nat
  | .step s cs => (match s with | .base s => if p s then 1 else 0 | _ => 0) +
      (cs.map (countSteps p)).foldl (· + ·) 0
  | .leaf c => nomatch c

/-- How many steps of the certificate satisfy `p`. -/
partial def countLSteps (p : LStep → Bool) : LCert → Nat
  | .step s cs => (if p s then 1 else 0) + (cs.map (countLSteps p)).foldl (· + ·) 0
  | .leaf c => nomatch c

/-- A message on one line, shortened. -/
def oneLine (s : String) (n : Nat := 3000) : String :=
  String.ofList ((s.toList.map fun c => if c == '\n' || c == '\t' then ' ' else c).take n)

/-- A proof can use the source table of a later proof with the same assumptions.
    If that build failed, identify it before diagnosing the current proof. -/
def withSharedSources (result : Except String Built) (owner : String)
    (table : Except String Built) : Except String Built := do
  let built ← result
  let _ ← table.mapError (fun e => s!"shared source table from {owner} unavailable: {e}")
  return built

/-- Report the first failed entry of a short-circuiting batch. Only force
    the diagnostic on failure, so successful checks still run once. -/
def reportCheck (name : String) (result : Unit → Except String Built) (ok : Bool) : Bool :=
  if ok then true else
    let why := match result () with
      | .error e => s!"builder: {oneLine e}"
      | .ok _ => "proof checker rejected the reconstructed steps"
    dbgTrace s!"certificate for {name}: {why}" fun _ => false

theorem of_reportCheck {name result ok} (h : reportCheck name result ok = true) : ok = true := by
  cases ok <;> exact h

/-- Keep the diagnostic on the calling thread. Workers only compute the Boolean
    checks, so the first reported failure is independent of scheduling. -/
structure Pending where
  label : String
  diagnostic : Unit → Except String Built
  result : Task Bool

/-- Supply the function and its last argument separately. This evaluates the
    shared inputs before spawning the task, including any prepared source table. -/
def enqueue.{u} {α : Type u} (label : String) (diagnostic : Unit → Except String Built)
    (f : α → Bool) (x : α) : Pending :=
  ⟨label, diagnostic, Task.spawn fun _ => f x⟩

def checkBatch (cs : List Pending) : Bool :=
  cs.all fun c => reportCheck c.label c.diagnostic c.result.get

theorem head.{u} {α : Type u} {label diagnostic} {f : α → Bool} {x cs}
    (h : checkBatch (enqueue label diagnostic f x :: cs) = true) : f x = true :=
  of_reportCheck (Bool.and_eq_true_iff.1 h).1

theorem tail {c cs} (h : checkBatch (c :: cs) = true) : checkBatch cs = true :=
  (Bool.and_eq_true_iff.1 h).2

/-- The constructor of a step. -/
def stepKind (s : Step) : String :=
  let r := (toString (repr s)).trimAsciiStart.toString
  let w := ((r.splitOn " ").headD "").splitOn "\n" |>.headD ""
  (w.splitOn ".").getLastD w

/-- The constructor of a step of the step case. -/
def lstepKind : LStep → String
  | .base s => stepKind s
  | .evalL .. => "evalL"
  | .afterLast .. => "afterLast"
  | .injLast .. => "injLast"

/-- Count the steps satisfying `p` in a source tree, ignoring its open leaves. -/
partial def countSourceSteps {α : Type} (p : Step → Bool) : CertTree Step α → Nat
  | .step s cs => (if p s then 1 else 0) + (cs.map (countSourceSteps p)).foldl (· + ·) 0
  | .leaf _ => 0

/-- Count each induction application and every closed subtree alongside
    the original derivations. -/
def sourceSteps (p : Step → Bool) (d : SrcCert) : Nat :=
  let raw := d.trees.foldl (fun k t => k + countSourceSteps p t) 0
  d.cuts.foldl (fun k c =>
    let k := if p (.source c.app) then k + 1 else k
    c.closed.foldl (fun n t => n + countSourceSteps p t) k) raw

/-- Where a certificate fails, with the theory's tables and the table of its sources: the path
    of the first step that does not apply, or whose cases are not as many as the certificate's
    subtrees. `none` if the certificate checks. -/
partial def failAt (U : Unifier) (T : Theory) (C : Tabs) (tbl : List Source) (path : List Nat) :
    LCert → System → Option String
  | .leaf c, _ => nomatch c
  | .step s cs, Γ =>
    let here := "/".intercalate (path.reverse.map toString)
    match LStep.applyU U T C tbl s Γ with
    | none => some s!"{here}: step {lstepKind s} does not apply"
    | some Γs =>
      if Γs.length != cs.length then
        some s!"{here}: step {lstepKind s} gives {Γs.length} cases, the certificate has {cs.length}"
      else
        ((cs.zip Γs).zipIdx).findSome? fun ((c, Γ'), k) => failAt U T C tbl (k :: path) c Γ'

/-- The parts of `certFragment` that fail. -/
def fragmentFailures (T : Theory) : List String :=
  let sig := T.sig
  let badRules := (T.rules.filter fun ru => !ru.inFragment sig).map (·.name)
  let badLemmas := (T.lemmas.filter fun L => !L.formula.inFragment sig).map (·.name)
  let parts : List (String × Bool) :=
    [("builtin multiset", !sig.multiset), ("builtin dh", !sig.dh), ("builtin xor", !sig.xor),
     ("builtin bp", !sig.bp), ("builtin nat", !sig.nat), ("AC symbols", sig.ac.isEmpty),
     ("derived rules", sig.derived.isEmpty), ("destructors", sig.destructors.isEmpty),
     ("equations not subterm-convergent", sig.subtermConvergent),
     ("rhsDeclared", Tamarin.rhsDeclared sig), ("noNumHead", noNumHead sig),
     ("sigInFragment", Tamarin.sigInFragment sig),
     (s!"rules {", ".intercalate badRules}", badRules.isEmpty),
     ("restrictions", T.restrictions.all (Formula.inFragment sig)),
     (s!"lemmas {", ".intercalate badLemmas}", badLemmas.isEmpty)]
  (parts.filter (!·.2)).map (·.1)

/-- The conjuncts of `sigCertBOk` that fail. -/
def sigCertBFailures (sig : Signature) : List String :=
  let parts : List (String × Bool) :=
    [("builtin dh", !sig.dh), ("builtin xor", !sig.xor), ("builtin bp", !sig.bp),
     ("builtin nat", !sig.nat), ("AC symbols with a unit", sig.ac.all (fun s => s.unit.isNone)),
     ("rulesAvoid", rulesAvoid sig), ("derived rules", sig.derived.isEmpty || orderedResults sig),
     ("destructors other than element destructors, or in an equation", destructorsElem sig),
     ("unsupported equation results", certifiedResults sig),
     ("rhsDeclared", Tamarin.rhsDeclared sig), ("noNumHead", noNumHead sig)]
  (parts.filter (!·.2)).map (·.1)

/-- One line `theory`, then tab-separated `name=value`: the Boolean hypotheses of
    `holds_of_certS_checked` and of `holds_of_certS_ac_checked` that concern the theory alone
    (`sigChecks` is `canonLine`), with the parts that fail, and `kuLemmas`, the lemmas with a
    `KU` action, which the second theorem excludes. -/
def theoryLine (T : Theory) : String :=
  s!"theory\tcertFragment={certFragment T}\tfragmentFailures={oneLine ("; ".intercalate (fragmentFailures T))}" ++
  s!"\tpairingOk={pairingOk T.sig}\tgroundRhsOk={groundRhsOk T.sig}" ++
  s!"\tequationsCheckC={Tamarin.equationsCheckC T.sig.rules}" ++
  s!"\ttrivialVariants={trivialVariants T}\trules={T.rules.length}\tlemmas={T.lemmas.length}" ++
  -- the fragment with C and AC symbols (`holds_of_certS_ac_checked`, `…_trivial`)
  s!"\tsigCertBOk={sigCertBOk T.sig}\tsigCertBFailures={oneLine ("; ".intercalate (sigCertBFailures T.sig))}" ++
  s!"\trulesInFragment={T.rules.all (Rule.inFragment T.sig)}" ++
  s!"\trestrictionsNoKU={T.restrictions.all (fun r => noKU r)}" ++
  s!"\tkuLemmas={",".intercalate ((T.lemmas.filter fun L => !noKU L.formula).map (·.name))}" ++
  s!"\tacSymbols={!(sigSyms T.sig).ac.isEmpty || !(sigSyms T.sig).c.isEmpty}" ++
  -- Diffie-Hellman (`Evidence.of_dh`): the signature, and `factorRestricted` of the rules (of
  -- the variants: `variantsLine`)
  s!"\tdh={T.sig.dh}\tbp={T.sig.bp}\tsigDHB={DH.sigDHB T.sig}\tfactorRestrictedRules={DH.factorRestricted T.rules T.sig.bp}"

/-- `canon <sigChecks>`. -/
def canonLine (T : Theory) (budget : Nat) : String :=
  s!"canon\t{Algebra.sigChecks T.sig budget}"

/-- The rule variants of a theory by the checked path: the families of substitutions that the
    library's search gives (`variantFamilies`, not trusted), then `checkVariants` on them.
    For numeric signatures report the sizes of the computed rule families
    in the numeric presentation. The graph evidence checks their coverage. -/
def checkedVariants (T : Theory) (budget fuel : Nat) : Option (List Nat) × Option (List Rule) :=
  if T.sig.nat then
    match T.rules.mapM (Algebra.numericRuleVariants T.sig fuel) with
    | none => (none, none)
    | some rows =>
      let ok := Algebra.sigChecks (Algebra.numericalEnvelope T.sig) budget
      (some (rows.map (·.length)), if ok then some rows.flatten else none)
  else match Algebra.variantFamilies T fuel with
  | none => (none, none)
  | some fams => (some (fams.map (·.length)), Algebra.checkVariants T budget fuel fams)

def sizesText (ns : List Nat) : String := ",".intercalate (ns.map toString)

/-- `variants <n> families=<sizes>`, or `no-variants` (with the sizes if the search answered
    and the check did not). -/
def variantsLine (T : Theory) (budget fuel : Nat) : String :=
  match checkedVariants T budget fuel with
  | (some ns, some V) => s!"variants\t{V.length}\tfamilies={sizesText ns}\tfactorRestricted={DH.factorRestricted V T.sig.bp}"
  | (some ns, none) => s!"no-variants\tfamilies={sizesText ns}"
  | (none, _) => "no-variants"

/-- The export with function symbols renamed: in terms (`"f"`) and in the kinds of the
    attacker's rules for them (`"kind": "constr:f"`, and `"destr:0_f_g"`, Tamarin's name of the
    case without its `d`). -/
partial def renameJson (m : List (String × String)) : Lean.Json → Lean.Json
  | .obj kvs => .obj (kvs.foldl (init := {}) fun acc k v =>
      acc.insert k (match k, v with
        | "f", .str f => .str ((m.lookup f).getD f)
        | "kind", .str kind =>
          match kind.splitOn ":" with
          | ["constr", f] => .str ("constr:" ++ (m.lookup f).getD f)
          | ["destr", d] => .str ("destr:" ++ "_".intercalate ((d.splitOn "_").map fun w => (m.lookup w).getD w))
          | _ => v
        | _, _ => renameJson m v))
  | .arr a => .arr (a.map (renameJson m))
  | j => j

/-- The renaming `old=new,…` of the reader, as pairs. -/
def parseRenames (renames : String) : List (String × String) :=
  (renames.splitOn ",").filterMap fun p => match p.splitOn "=" with
    | [a, b] => some (a, b)
    | _ => none

/-- The export (JSON text) read with the reader's names of the function symbols. -/
def renameExport (m : List (String × String)) (json : String) : Except String String :=
  if m.isEmpty then pure json else
  match Lean.Json.parse json with
  | .ok j => pure (renameJson m j).compress
  | .error e => throw e

/-- `renameJson`, the identity for no renaming. -/
def renamer (m : List (String × String)) : Lean.Json → Lean.Json :=
  if m.isEmpty then id else renameJson m

/-- Read a lemma export and index its adjacent theory file. A diagnostic
    export without a proof need not name a theory file. -/
def readExportFile (path : String) : IO (Except String (Lean.Json × Option TheoryFile)) := do
  let text ← IO.FS.readFile path
  match Lean.Json.parse text with
  | .error e => return .error s!"the export is no JSON: {e}"
  | .ok j =>
    if let .error e := checkExportHeader j then return .error e
    match j.getObjValAs? String "theoryFile", j.getObjVal? "proof" with
    | .ok name, .ok _ =>
      let dir := (System.FilePath.mk path).parent.getD "."
      let bytes ← IO.FS.readBinFile (dir / name)
      return (TheoryFile.ofBytes bytes).map fun tf => (j, some tf)
    | _, _ => return .ok (j, none)

/-- Why `checkSI` is false outside the step case's certificate: the first of its conditions on
    the theory and the negated lemma `g` that fails. -/
def siWhy (T : Theory) (n : Nat) (g : GF) : String :=
  if !rulesDeclared (ndOf T) T then "checkSI: rulesDeclared is false" else
  match (T.restrictions.map (convert n false)).mapM id with
  | none => "checkSI: a restriction does not convert"
  | some rs =>
    let g2 := gconj (g :: (splitRestrictions rs).2)
    if !(splitRestrictions rs).1.all GF.pinned then
      "checkSI: a safety restriction is not pinned"
    else if !(splitRestrictions rs).2.all (fun e => e.closedT && e.closedM) then
      "checkSI: a restriction that is no safety formula is not closed"
    else if !g2.closedT then "checkSI: the inducted formula is not closed"
    else if emptySat g2 != some false then "checkSI: emptySat of the inducted formula is not false"
    else if !g2.pinned then "checkSI: the inducted formula is not pinned"
    else "checkSI: the inducted formula binds the last variable"

/-- The builder and the checker on Tamarin's export of a proof of `name`, with the theory's
    restrictions and the lemmas `deps` in the initial system and in the systems of the sources,
    over the theory `T` as given (its rules: as written or variants), with the unifier `U`.
    One line: `checked <steps> …`; `builder <message>`; `rejected <where>` (the first step, by
    its path in the certificate, that does not apply or whose number of cases differs from the
    certificate's); `no-lemma`; `no-dependency <names>`. The lemma and the lemmas `deps` are
    looked up among the theory's lemmas, then among `dataOnly`: the theory's data-only lemmas
    (`Tamarin/DSL/DataOnly.lean`, `data_only_lemmas%`), which have no statement but whose
    certificates are checked as those of the others. The times of the builder and of the
    check go to the standard error. Debug: with `CERTCHECK_SNAP=1`, the builder compares its
    systems with the export's snapshots (`snapDiff`): the classes are counted among the notes
    (`snap:<class>`), and the first difference of each class goes to the standard error. With
    `CERTCHECK_ADMIT=1`, the builder closes the branches that Tamarin closes by a contradiction
    the checker does not have by a step the checker rejects (notes `admitted:<kind>`) and goes
    on, which shows what else of the proof builds. The deduction is the theory's (`ndOf`). -/
def lemmaLine (U : Unifier) (T : Theory) (name : String) (j : Lean.Json) (tf : Option TheoryFile)
    (deps : List String) (renames : List (String × String)) (msgLen : Nat := 3000)
    (dataOnly : List Lemma := []) : IO String := do
  let find (n : String) : Option Lemma := (T.lemmas ++ dataOnly).find? (·.name == n)
  match find name with
  | none => return "no-lemma"
  | some L =>
    match deps.mapM find with
    | none => return s!"no-dependency\t{deps.filter (fun n => (find n).isNone)}"
    | some Ls =>
      let rename := renamer renames
      let extra := validExtra T Ls
      let t0 ← IO.monoMsNow
      let snap := (← IO.getEnv "CERTCHECK_SNAP") == some "1"
      let admit := (← IO.getEnv "CERTCHECK_ADMIT") == some "1"
      -- An exported existential tree closes the search for a witness.
      let target := match L.traceQuantifier with
        | .allTraces => L
        | .existsTrace => universalNegation L
      let built := buildNotedJ T target (rename j) tf rename extra snap admit
      let t1 ← IO.monoMsNow
      IO.eprintln s!"timing\tbuild {t1 - t0} ms"
      match built with
      | .error e => return s!"builder\t{oneLine e msgLen}"
      | .ok ((g, srcs, c, ind), notes) =>
        let (firsts, notes) := notes.partition (·.1.startsWith "snapAt:")
        for (k, _) in firsts do IO.eprintln s!"snapshot\t{k}"
        -- a proof by induction: the step case's system (`checkSI`)
        let Γ := match ind with
          | some ℓ => stepSystem (inducted T formulaFuel g) ℓ extra
          | none => System.ofGFs (g :: extra)
        let notes := notes ++ (if ind.isSome then [("induction", 1)] else [])
        -- the sources are derived over the formulas of the lemma's system
        let ok := match ind with
          | some ℓ => checkSI U T formulaFuel extra srcs c g extra ℓ (ndOf T)
          | none => match LCert.toCert c with
            | some c => checkS U T extra srcs c Γ (ndOf T)
            | none => false
        let t2 ← IO.monoMsNow
        IO.eprintln s!"timing\tcheck {t2 - t1} ms (answer {ok})"
        if ok then
          let n (p : Step → Bool) := countSteps p c
          let srcSteps := (srcs.map (sourceSteps fun _ => true)).sum
          let expands (s : Step) := s matches .disjExpand ..
          let srcExpands := (srcs.map (sourceSteps expands)).sum
          return (s!"checked\t{certSize c + srcSteps}\tdisjSplit={n (· matches .disjSplit ..)}" ++
            s!" disjExpand={n expands} sourceDisjExpand={srcExpands}" ++
            s!" disjFactor={n (· matches .disjFactor ..)} nonNormal={n (· matches .nonNormal ..)}" ++
            s!" sources={srcs.length} sourceSteps={srcSteps} applications={n (· matches .source ..)}" ++
            (let k := countLSteps (!· matches .base _) c; if k == 0 then "" else s!" lastSteps={k}") ++
            (let k := n (· matches .unionChain ..); if k == 0 then "" else s!" unionChain={k}") ++
            (let k := n (· matches .elemSplit ..); if k == 0 then "" else s!" elemSplit={k}") ++
            (let k := n (· matches .elemKdKuOrder ..); if k == 0 then "" else s!" elemKdKuOrder={k}") ++
            String.join (notes.map fun (k, m) => s!" {k}={m}"))
        else
          let C := Tabs.of (ndOf T) T
          let why := match buildTable U T C extra srcs [] with
            | some tbl => (failAt U T C tbl [] c Γ).getD
                (if ind.isSome then siWhy T formulaFuel g else "check is false")
            | none => "the table of sources does not build"
          return s!"rejected\t{oneLine why}"

/-- `lemmaLine` in a mode of the tools: the rules as written (`variants := none`) or the
    variants of `checkedVariants` (`some (budget, fuel)`; `no-variants` if it gives none), with
    syntactic unification or, with `hybrid`, the hybrid unifier of the theory's signature. -/
def lemmaLineIn (T : Theory) (name path : String) (deps : List String)
    (renames : List (String × String)) (variants : Option (Nat × Nat)) (hybrid : Bool)
    (msgLen : Nat := 3000) (dataOnly : List Lemma := []) : IO String := do
  -- the unifier is that of the signature, which the variants keep
  let U : Unifier := if hybrid then bU T else synUnifier
  let t0 ← IO.monoMsNow
  let read ← readExportFile path
  IO.eprintln s!"timing\tread {(← IO.monoMsNow) - t0} ms"
  match read with
  | .error e => return s!"builder\t{oneLine e}"
  | .ok (j, tf) =>
  match variants with
  | none => lemmaLine U T name j tf deps renames msgLen dataOnly
  | some (budget, fuel) =>
    match (checkedVariants T budget fuel).2 with
    | some V => lemmaLine U (T.withRules V) name j tf deps renames msgLen dataOnly
    | none => return "no-variants"

end CertReport
