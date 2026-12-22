/-
  The configuration of Bob DyLean's methodology for a generated theory (design document
  §16, D49), as three commands that a proof file invokes inside the theory's namespace:

    #tamarin_proof_traces       -- proof traces
    instance : AppPreds …       -- the predicates of the message algebra
    instance : AppPredsLater …
    #tamarin_proof_bytes        -- the label theory, and DyLean's bytes invariants
    instance : FactInv Fact …   -- the invariants of facts and actions
    instance : ActInv Action …
    #tamarin_proof_invariant    -- the trace invariant and the attacker's knowledge
                                -- (or #tamarin_proof_trace_invariant, an instance of
                                --  Tamarin.DHDrop, #tamarin_proof_attacker; D69)

  The protocol's declarations come between the commands: DyLean's bytes invariants need the
  predicates, and the trace invariant needs the invariants of facts and actions.
  `#tamarin_proof_invariant` proves `sig_known : KnownEqs sig` by `decide`: the theory's
  equations are the builtins' or user equations of the shapes that the label theory knows
  (`d(c(x, y), pk(y)) = x`, `d(c(x, pk(y)), y) = x`, `d(c(x, r, pk(y)), y) = x`, `d(c(x)) = x`, and the
  further shapes of `Equation.userRoles`, such as `d(c(x, y), x) = y` and `d(c(x, y)) = x`, D96); the
  multiset union and Diffie-Hellman are allowed (D53, D56). `#tamarin_proof_traces` declares the roles
  of the user constructors (`rolesOf sig`).

  What the protocol proof has to supply: the instances between the commands (the predicates, and
  the invariants of facts and actions), and afterwards one obligation per rule (`RuleInv` or one
  of its forms; the table at the top of `TraceInv.lean`). The commands themselves need no proof.

  After the setup, further commands declare lemmas in the theory's namespace:

    #tamarin_proof_kit          -- helpers on logged actions, known values, prefixes and tuples
    #tamarin_rule_kit           -- per rule and function symbol (D79), prepared by `theory`
    #tamarin_origin_kit         -- where stored facts come from (D82); needs no proof setup
    #tamarin_disjointness       -- `bytes_disjoint`, `trace_disjoint` (D70)
    #tamarin_attacker_cases     -- DyLean's attacker, unfolded (D148)

  Theories with equations that `KnownEqs` rejects have their own setup commands, which run the
  same steps with another theorem about the signature and another attacker-knowledge theorem
  (`proofInvariant` and `proofKit` below are the generators that all of them instantiate):

    #tamarin_proof_invariant_ac,   #tamarin_proof_kit_ac     -- user multisets (`ACProofSetup.lean`, D205)
    #tamarin_proof_invariant_dest, #tamarin_proof_kit_dest   -- builtins' destructors over user
                                                             -- constructors (`RenamedDest.lean`, D208)
    #tamarin_proof_invariant_kem                             -- KEM decapsulations (`KemEqs.lean`, D219)
-/
import TamarinDyLean.ProtocolProofs.TraceInv

namespace Tamarin

open Lean Elab Command

/-- `NoProj X Y` for a theory's combined trace, by unfolding DyLean's definitions: the entry
    appended last is the injection of `x`, whose projection to another part is `none` (design
    document §17, item 1; D70). -/
macro "tamarin_noproj" : tactic => `(tactic| (
    intro tr x
    have h1 := DY.Trace.at?_append_length tr x
    rw [DY.Trace.at?_eq_some_iff] at h1
    obtain ⟨hi, he⟩ := h1
    simp only [DY.Trace.at?, hi, dite_true, he]
    with_unfolding_all rfl))

/-- The syntax `stx` with every node at the position of `ref`. -/
private partial def atRef (ref : Syntax) : Syntax → Syntax
  | .node _ k args => .node (SourceInfo.fromRef ref) k (args.map (atRef ref))
  | .atom _ v => .atom (SourceInfo.fromRef ref) v
  | .ident _ raw n pre => .ident (SourceInfo.fromRef ref) raw n pre
  | .missing => .missing

/-- Lemmas about the theory's rules and function symbols (D79), which the `theory` command
    prepared (`ruleKit`). Call it in the theory's namespace after the proof setup
    (`#tamarin_proof_invariant`, or `#tamarin_proof_attacker`). Per rule `R`:
    * `R.prem_k h` from `h : ∀ p ∈ R.prems σ fr, GlobalStateInv.Invariant p.fact tr` (the premises'
      hypothesis of `RuleInv`): the invariant of premise `k`, as `FactInv.inv (Fact.F …) tr`
      (for `In(m)`: `m.Publishable tr`);
    * `R.act_k h` from `h : tr.EventLoggedAt (mkInstance R.name (R.actions σ fr) ps hs) i`: action `k`
      is at `i`;
    * for each fresh value `~x` (`R.x fr`): `R.fresh_x hfr` (its invariant, label and usage, from
      `RuleInv`'s hypothesis), `R.freshU_x hfr` (the same for `RuleInvU`) and `R.isFresh_x hfresh`
      (it is a fresh atom, from `RuleInvF`'s hypothesis).
    Per function symbol `f` without an equation at its root: `Sym.f : app sig "f" xs = node "f" xs`,
    `Sym.inj_f`, `Sym.ne_f_g`, `Sym.pub_ne_f`, `Sym.fresh_ne_f`; with Diffie-Hellman, `Sym.exp`. -/
elab "#tamarin_rule_kit" : command => do
  let ref ← getRef
  let env ← getEnv
  let cs := (← getCurrNamespace).components
  -- The theory's namespace, or a namespace inside it (such as `T.Proofs`).
  let some ci := (List.range cs.length).reverse.findSome? fun k =>
      env.find? ((cs.take (k + 1)).foldl (· ++ ·) .anonymous ++ `ruleKit)
    | throwError "`ruleKit` not found: call `#tamarin_rule_kit` in the namespace of a theory"
  let some (.lit (.strVal text)) := ci.value?
    | throwError "`ruleKit` is not a string literal"
  for c in text.splitOn "\n\n/- ruleKit -/\n\n" do
    if c.all Char.isWhitespace then continue
    match Parser.runParserCategory (← getEnv) `command ("open DY Tamarin in\n" ++ c) "<ruleKit>" with
    | .error e => throwError m!"ruleKit: {e}\n{c}"
    | .ok stx => withRef ref <| elabCommand (atRef ref stx)

set_option hygiene false in
/-- The conclusions of rule `R` in a rule obligation (D82): from the goal
    `∀ c ∈ R.concs σ fr, FactInv.inv c tr'`, one goal `FactInv.inv (Fact.F …) tr'` per conclusion.
    Not hygienic: in a hygienic macro, `rfl` in the `rcases` pattern would be renamed and bind an
    equation instead of substituting (found by the TLS13-EKU proofs, for rules with two or more
    conclusions). -/
macro "rule_concs " r:ident : tactic =>
  `(tactic| (intro c hc
             simp only [$r:ident, List.mem_cons, List.not_mem_nil, or_false, List.mem_singleton] at hc
             repeat' (first | (rcases hc with rfl | hc) | subst hc)))

set_option hygiene false in
/-- A rule obligation (`RuleInv`, `RuleInvF`, `RuleInvU` or `RuleInvP`, inside `⟨by …⟩`) whose
    actions, conclusions and outputs have trivial invariants (D82): what is left after
    `trivial` stays a goal. -/
macro "rule_triv " r:ident : tactic =>
  `(tactic| (intros
             refine ⟨by simp [Tamarin.eventInv_mkInstance, $r:ident, Tamarin.ActInv.inv],
               fun _ _ _ _ => ⟨?_, by simp [$r:ident]⟩⟩
             rule_concs $r
             all_goals try trivial))

set_option hygiene false in
/-- The hypotheses of a rule obligation (`RuleInv`, `RuleInvF`, `RuleInvU` or `RuleInvP`, inside
    `⟨by …⟩`), introduced with fixed names (D283): `σ` (the instantiation), `fr` (the fresh
    values), `tr`, `hwf` (the rule's precondition), `htr` (the invariant of `tr`), `hfr` (the fresh
    values' invariants), `hpos` (not for `RuleInv`: they are fresh atoms at their positions),
    `hlen`, `hprems` (the premises' invariants) and `hat` (`RuleInvP` only: where the premises
    are). Facts derived here, before `rule_split`, are available in all of its goals. -/
macro "rule_intro" : tactic =>
  `(tactic| (
    intro σ hs fr tr hwf htr hfr
    first
      | intro hpos hlen hprems hat
      | intro hpos hlen hprems
      | intro hlen hprems))

set_option hygiene false in
/-- A rule obligation split into one goal per action, conclusion and output of rule `R` (D283):
    the skeleton that proofs write by hand. It starts with `rule_intro` unless that was done, and
    names the later trace `tr'`, with `hle : tr ≤ tr'`, `htr'` (its invariant) and `hlog` (the
    rule's event is logged). What is left are the goals that `trivial` does not close, in this
    order: the actions' invariants (`ActInv.inv`), the conclusions' (`FactInv.inv`), the outputs'
    publishability, each with its action, fact or message substituted. -/
macro "rule_split " r:ident : tactic =>
  `(tactic| (
    first | rule_intro | skip
    refine ⟨?acts, fun tr' hle htr' hlog => ⟨?concs, ?outs⟩⟩
    case' outs =>
      first
        | (simp [$r:ident]; done)
        | (intro m hm
           simp only [$r:ident, List.mem_cons, List.not_mem_nil, or_false, List.mem_singleton] at hm
           repeat' (first | (rcases hm with rfl | hm) | subst hm))
    case' concs => rule_concs $r
    case' acts =>
      first
        | (simp [Tamarin.eventInv_mkInstance, $r:ident, Tamarin.ActInv.inv]; done)
        | (rw [Tamarin.eventInv_mkInstance]
           intro a ha
           simp only [$r:ident, List.mem_cons, List.not_mem_nil, or_false, List.mem_singleton] at ha
           repeat' (first | (rcases ha with rfl | ha) | subst ha))
    all_goals try trivial))

/-- The name that a command of the origin kit declares (`theorem X`, `def X`, `abbrev X`), as
    written in the kit's text. -/
def originKitDecl (c : String) : Option String :=
  (c.splitOn "\n").findSome? fun l =>
    ["theorem ", "def ", "abbrev "].findSome? fun kw =>
      if l.startsWith kw then some (String.ofList ((l.toList.drop kw.length).takeWhile (· != ' ')))
      else none

/-- A name as written in the kit's text (`R.«unique_x.1»`): its components, split at the dots
    outside `«…»`. -/
def originKitName (s : String) : Name := Id.run do
  let mut n : Name := .anonymous
  let mut cur : String := ""
  let mut inEsc := false
  for ch in s.toList do
    if ch == '«' then inEsc := true
    else if ch == '»' then inEsc := false
    else if ch == '.' && !inEsc then
      n := .str n cur
      cur := ""
    else cur := cur.push ch
  return .str n cur

/-- The identifiers of a command's text (to find the kit's lemmas that it uses). -/
def originKitTokens (c : String) : List String := Id.run do
  let mut out : Array String := #[]
  let mut cur : String := ""
  for ch in c.toList do
    if ch.isAlphanum || ch == '_' || ch == '.' || ch == '«' || ch == '»' || ch == '\'' then
      cur := cur.push ch
    else if !cur.isEmpty then
      out := out.push cur
      cur := ""
  if !cur.isEmpty then out := out.push cur
  return out.toList

/-- The commands of the origin kit that declare the lemmas `wanted`, and those of the lemmas they
    use, in the kit's order (D216). A lemma uses only lemmas declared before it, so one pass from
    the end collects them. -/
def originKitSelect (chunks : List String) (wanted : List Name) : CommandElabM (List String) := do
  let decls := chunks.map fun c => (originKitDecl c).map originKitName
  let declSet : Std.HashSet Name := decls.foldl (fun s d => match d with | some n => s.insert n | none => s) {}
  for w in wanted do
    unless declSet.contains w do
      throwError m!"#tamarin_origin_kit: the origin kit has no lemma `{w}`"
  let mut need : Std.HashSet Name := wanted.foldl (·.insert ·) {}
  for (c, d) in (chunks.zip decls).reverse do
    if let some n := d then
      if need.contains n then
        for t in originKitTokens c do
          let tn := originKitName t
          if tn != n && declSet.contains tn then need := need.insert tn
  return (chunks.zip decls).filterMap fun (c, d) => match d with
    | some n => if need.contains n then some c else none
    | none => none

/-- The origin and uniqueness lemmas of the theory's facts and rules (D82), which the `theory`
    command prepared (`originKit`). Call it in the theory's namespace (or one inside it); they need
    no proof setup. Per fact `F`:
    * `origin_F hes hu`: a stored `F(a…)` is a conclusion of a step of a rule that concludes `F`,
      at a known position, with the step's terms equal to `a…` (a disjunction over the rules);
    * `same_F_k hes hl hu hu'`, when `F` is unique by its argument `k`: two stored `F` with the same
      argument `k` are one entry. `F` is unique by `k` when one rule concludes it once, with `k` a
      fresh value of the step, or a variable at the key of a linear premise that is unique (a
      fixpoint: Tamarin's injective facts). Then also `R.unique_x hes hl h1 h2 hk`: two steps of `R`
      with the same key `x` are one step.
    Per rule `R`: `R.premAt_k h` (premise `k` of a step is stored before it) and `R.concAt_c h`
    (conclusion `c` and its position).
    The origin lemmas are proved once per rule (D215): `OriginKit.originOf es u f` is the
    conclusion of `origin_F` for a stored `f = F(a…)`, `OriginKit.rule_R` proves it for the
    conclusions of rule `R`, and `OriginKit.all hes hu` for every stored fact.
    `#tamarin_origin_kit n₁ n₂ …` elaborates only the lemmas named, and the kit's lemmas that they
    use (D216); a lemma that is already declared is skipped, so a later call can add more. -/
elab "#tamarin_origin_kit" names:(ppSpace ident)* : command => do
  let ref ← getRef
  let env ← getEnv
  let cs := (← getCurrNamespace).components
  let some ci := (List.range cs.length).reverse.findSome? fun k =>
      env.find? ((cs.take (k + 1)).foldl (· ++ ·) .anonymous ++ `originKit)
    | throwError "`originKit` not found: call `#tamarin_origin_kit` in the namespace of a theory"
  let some (.lit (.strVal text)) := ci.value?
    | throwError "`originKit` is not a string literal"
  let chunks := (text.splitOn "\n\n/- ruleKit -/\n\n").filter (!·.all Char.isWhitespace)
  let chunks ← if names.isEmpty then pure chunks else originKitSelect chunks (names.toList.map (·.getId))
  for c in chunks do
    if !names.isEmpty then
      if let some n := originKitDecl c then
        if (← getEnv).contains ((← getCurrNamespace) ++ originKitName n) then continue
    match Parser.runParserCategory (← getEnv) `command ("open DY Tamarin in\n" ++ c) "<originKit>" with
    | .error e => throwError m!"originKit: {e}\n{c}"
    | .ok stx => withRef ref <| elabCommand (atRef ref stx)

/-- What differs between the proof kits of the proof setups (`#tamarin_proof_kit`, `…_ac`, `…_dest`):
    where the lemmas on tuples come from, and which lemmas the kit declares. -/
structure ProofKit where
  /-- A proof of `tuple sig (x :: y :: rest) = node "pair" [x, tuple sig (y :: rest)]`: Tamarin's
      `<x, y, …>` is a right-nested pair, and `pair` builds a node. -/
  cons : Lean.Term
  /-- A proof that tuples of the same length are equal only if their components are. -/
  inj : Lean.Term
  /-- A proof that a tuple of publishable values is publishable. -/
  pub : Lean.Term
  /-- Declare `pair_free` first (`pair` is a free symbol), which the terms above use. -/
  pairFree : Bool := true
  /-- Declare the lemmas of the full kit: `view_of_usage`, `view_of_fresh`, `tuple_head`, `tuple_12`,
      `tuple_third`, `tuple_fourth_pair`, `tuple5_inj`, `tuple6_inj`. -/
  full : Bool := true
  /-- A proof that the components of a publishable tuple are publishable, to declare
      `tuple_args_pub`. -/
  args : Option Lean.Term := none

set_option hygiene false in
/-- **The generator of the proof kits**: helpers for the proofs of lemmas with Bob DyLean's
    methodology (design document §16), declared in the theory's namespace: logged actions and their
    invariants (`act_inv`), known values (`known_corrupt`), prefixes (`label_trP`,
    `prefix_erase_le`, `actionAt_le_length`), stored facts (`stored_inv`), and the tuples of the
    theory's signature (`tuple4_inj`, `tuple_pub`, …). The commands `#tamarin_proof_kit`,
    `#tamarin_proof_kit_ac` and `#tamarin_proof_kit_dest` are its instances; they differ in the
    proofs of the tuple lemmas (`ProofKit`), not in the statements. -/
def proofKit (k : ProofKit) : CommandElabM Unit := do
  if k.pairFree then
    elabCommand (← `(command|
      /-- `pair` builds a node (no equation has it at the root, and it is no AC symbol). -/
      theorem pair_free (args : List Bytes) : app sig "pair" args = node "pair" args :=
        TamarinDyLean.app_of_freeSym sig (by decide) args))
  elabCommand (← `(command|
    /-- The invariant of an action logged at `i`, with its siblings. -/
    theorem act_inv {trP : ProofTrace} (hinv : trP.Invariant) {i : Nat} {a : Action}
        (h : ActionAt trP.erase i (LAction.user a)) :
        ∃ ri : RuleInstance Action, trP.erase.EventLoggedAt ri i ∧ LAction.user a ∈ ri.actions ∧
          ActInv.inv a ri.actions (trP.prefix i) := by
      obtain ⟨ri, hri, hmem⟩ := h
      exact ⟨ri, hri, hmem, Trace.eventInv_of_eventLoggedAt ri i trP hinv hri _ hmem⟩))
  elabCommand (← `(command|
    /-- A value the attacker knows at `k`: publishable then, so its label is corrupt. -/
    theorem known_corrupt {trP : ProofTrace} (hinv : trP.Invariant) {k : Nat} {sk : Bytes}
        (hK : ActionAt trP.erase k (LAction.K sk : LAction Action)) :
        sk.Invariant (trP.prefix k) ∧ (sk.label (trP.prefix k)).IsCorrupt trP.erase := by
      obtain ⟨rk, hrk, hmk⟩ := hK
      have hkp : sk.Publishable (trP.prefix k) := Trace.eventInv_of_eventLoggedAt rk k trP hinv hrk _ hmk
      exact ⟨hkp.1, corrupt_of_canFlow (Label.CanFlow.mono _ _ _ _ (Trace.erase.mono _ _ (Trace.prefix_le trP k)) hkp.2)⟩))
  elabCommand (← `(command|
    /-- The label of a well-formed value on a prefix is its label on the trace. -/
    theorem label_trP {trP : ProofTrace} {j : Nat} {x : Bytes} (h : x.WellFormed (trP.prefix j)) :
        x.label (trP.prefix j) = x.label trP :=
      Bytes.label.mono _ _ _ (Trace.prefix_le trP j) h))
  elabCommand (← `(command|
    /-- A stored fact satisfies its invariant at its position (as `act_inv` for logged actions):
        the bridge from the entries of a trace (`build_of_reachable`) to its proof trace. -/
    theorem stored_inv {trP : ProofTrace} (hinv : trP.Invariant) {i : Nat} {f : LFact Fact}
        (h : (trP.erase.at? i : Option (StE Fact)) = some ⟨f⟩) :
        PersistentGlobalState.GlobalStateInv.Invariant f (trP.prefix i) := by
      have hi : i < trP.length := by
        have h' := h
        rw [Trace.at?_eq_some_iff] at h'
        obtain ⟨hlt, -⟩ := h'
        rwa [Trace.length_erase] at hlt
      have := Trace.invariant_at trP i hi hinv
      suffices Trace.Invariant.Part.Invariant (trP.prefix i) (PersistentGlobalState.State.TracePart.Exec.mk f) by
        simp_all [Trace.Invariant.Part.Invariant]
      rewrite [← Trace.Invariant.Has.invariant_commutes]
      simp [Trace.at?_eq_some_iff, Trace.at_erase, ProofTrace.Entry.erase_eq_inj_iff, ProofTrace.Part.erase] at h
      grind))
  elabCommand (← `(command|
    theorem prefix_erase_le (T : ProofTrace) (j : Nat) : (T.prefix j).erase ≤ T.erase :=
      Trace.erase.mono _ _ (Trace.prefix_le T j)))
  elabCommand (← `(command|
    theorem actionAt_le_length {T : ProofTrace} {j : Nat} {a : LAction Action} (h : ActionAt T.erase j a) :
        j ≤ T.length := by
      obtain ⟨r, hr, -⟩ := h
      have := Trace.lt_length_of_eventLoggedAt r j _ hr
      rw [Trace.length_erase] at this
      omega))
  if k.full then
    elabCommand (← `(command|
      theorem view_of_usage {x : Bytes} {u : Usage} {tr : ProofTrace} (hu : x.usage tr = u) (hn : u ≠ Usage.nothing) :
          x.view? AppF = none := by
        cases hv : x.view? AppF with
        | none => rfl
        | some v => exfalso; rw [eq_node_of_view' hv, node_usage] at hu; exact hn hu.symm))
    elabCommand (← `(command|
      theorem view_of_fresh (hbd : BytesDisjoint) {x : Bytes} (h : isFresh x = true) : x.view? AppF = none := by
        cases hv : x.view? AppF with
        | none => rfl
        | some v =>
          exfalso
          rw [eq_node_of_view' hv] at h
          simp [isFresh, hbd.rnd_node] at h))
  elabCommand (← `(command|
    theorem pub_ne {s t : String} (h : s ≠ t) : pub s ≠ pub t := fun e => h (pub_eq_pub.1 e)))
  if k.full then
    elabCommand (← `(command|
      /-- The tag of a tuple. -/
      theorem tuple_head {a b a' b' : Bytes} {r r' : List Bytes}
          (h : tuple sig (a :: b :: r) = tuple sig (a' :: b' :: r')) : a = a' := by
        rw [$(k.cons):term, $(k.cons):term] at h
        have := (node_inj h).2
        simp only [List.cons.injEq] at this
        exact this.1))
    elabCommand (← `(command|
      theorem tuple_12 {a b a' b' : Bytes} {r r' : List Bytes} (hr : r ≠ []) (hr' : r' ≠ [])
          (h : tuple sig (a :: b :: r) = tuple sig (a' :: b' :: r')) : a = a' ∧ b = b' := by
        obtain ⟨x, xs, rfl⟩ := List.exists_cons_of_ne_nil hr
        obtain ⟨y, ys, rfl⟩ := List.exists_cons_of_ne_nil hr'
        simp only [$(k.cons):term] at h
        have h1 := (node_inj h).2
        simp only [List.cons.injEq, and_true] at h1
        have h2 := (node_inj h1.2).2
        simp only [List.cons.injEq, and_true] at h2
        exact ⟨h1.1, h2.1⟩))
    elabCommand (← `(command|
      theorem tuple_third {a b c a' b' c' : Bytes} {r r' : List Bytes} (hr : r ≠ []) (hr' : r' ≠ [])
          (h : tuple sig (a :: b :: c :: r) = tuple sig (a' :: b' :: c' :: r')) : c = c' := by
        obtain ⟨x, xs, rfl⟩ := List.exists_cons_of_ne_nil hr
        obtain ⟨y, ys, rfl⟩ := List.exists_cons_of_ne_nil hr'
        simp only [$(k.cons):term] at h
        have h1 := (node_inj h).2
        simp only [List.cons.injEq, and_true] at h1
        have h2 := (node_inj h1.2).2
        simp only [List.cons.injEq, and_true] at h2
        have h3 := (node_inj h2.2).2
        simp only [List.cons.injEq, and_true] at h3
        exact h3.1))
    elabCommand (← `(command|
      /-- The fourth component of a 4-tuple that is a 5-tuple: a pair. -/
      theorem tuple_fourth_pair {a b c d a' b' c' d' e' : Bytes}
          (h : tuple sig [a, b, c, d] = tuple sig [a', b', c', d', e']) : d = node "pair" [d', e'] := by
        simp only [$(k.cons):term] at h
        have h1 := (node_inj h).2
        simp only [List.cons.injEq, and_true] at h1
        have h2 := (node_inj h1.2).2
        simp only [List.cons.injEq, and_true] at h2
        have h3 := (node_inj h2.2).2
        simp only [List.cons.injEq, and_true] at h3
        have h4 := h3.2
        simp only [tuple] at h4
        rw [h4]))
  elabCommand (← `(command|
    theorem tuple4_inj {a b c d a' b' c' d' : Bytes} (h : tuple sig [a, b, c, d] = tuple sig [a', b', c', d']) :
        a = a' ∧ b = b' ∧ c = c' ∧ d = d' := by
      have := $(k.inj) (by simp) h
      simpa using this))
  if k.full then
    elabCommand (← `(command|
      theorem tuple5_inj {a b c d e a' b' c' d' e' : Bytes}
          (h : tuple sig [a, b, c, d, e] = tuple sig [a', b', c', d', e']) :
          a = a' ∧ b = b' ∧ c = c' ∧ d = d' ∧ e = e' := by
        have := $(k.inj) (by simp) h
        simpa using this))
    elabCommand (← `(command|
      theorem tuple6_inj {a b c d e f a' b' c' d' e' f' : Bytes}
          (h : tuple sig [a, b, c, d, e, f] = tuple sig [a', b', c', d', e', f']) :
          a = a' ∧ b = b' ∧ c = c' ∧ d = d' ∧ e = e' ∧ f = f' := by
        have := $(k.inj) (by simp) h
        simpa using this))
  elabCommand (← `(command|
    /-- A tuple of publishable values. -/
    theorem tuple_pub {tr : ProofTrace} {xs : List Bytes} (hne : xs ≠ []) (h : ∀ a ∈ xs, a.Publishable tr) :
        (tuple sig xs).Publishable tr := $(k.pub) hne h))
  if let some args := k.args then
    elabCommand (← `(command|
      /-- The components of a publishable tuple. -/
      theorem tuple_args_pub {tr : ProofTrace} {xs : List Bytes} (h : (tuple sig xs).Publishable tr) (hne : xs ≠ []) :
          ∀ a ∈ xs, a.Publishable tr := $args h hne))

set_option hygiene false in
/-- Helpers for the proofs of lemmas with Bob DyLean's methodology (design document §16), for the
    theory: logged actions and their invariants, known values, prefixes, and the tuples of its
    signature (`proofKit` lists them). Call it after `#tamarin_proof_invariant` (or
    `#tamarin_proof_attacker`). Each proof file used to carry its own copies. The tuple lemmas
    follow from `sig_known : KnownEqs sig`. -/
elab "#tamarin_proof_kit" : command => do
  proofKit {
    cons := ← `(tuple_cons sig_known rfl)
    inj := ← `(tuple_inj sig_known rfl)
    pub := ← `(tuple_publishable sig_known rfl)
    pairFree := false }

set_option hygiene false in
/-- The disjointness of the theory's parts of values and of traces, proven for the theory by
    unfolding DyLean's definitions (design document §17, items 1 and 2): `bytes_disjoint` and
    `trace_disjoint`. A proof of a lemma may not assume them (D70); until Bob DyLean exports them,
    each proof file proves them with this command. -/
elab "#tamarin_disjointness" : command => do
  elabCommand (← `(command|
    /-- Public names, fresh values and applications are disjoint (design document §17, item 2). -/
    theorem bytes_disjoint : Tamarin.BytesDisjoint where
      app_lit := by intro l; with_unfolding_all rfl
      app_rnd := by intro t s; with_unfolding_all rfl
      lit_rnd := by intro t s; with_unfolding_all rfl
      lit_node := by intro f args; with_unfolding_all rfl
      rnd_lit := by intro l; with_unfolding_all rfl
      rnd_node := by intro f args; with_unfolding_all rfl))
  elabCommand (← `(command|
    /-- The kinds of trace entries are disjoint (design document §17, item 1). -/
    theorem trace_disjoint : Tamarin.TraceDisjoint Fact Action where
      net_rnd := by tamarin_noproj
      net_st := by tamarin_noproj
      net_ev := by tamarin_noproj
      rnd_net := by tamarin_noproj
      rnd_st := by tamarin_noproj
      rnd_ev := by tamarin_noproj
      st_net := by tamarin_noproj
      st_rnd := by tamarin_noproj
      st_ev := by tamarin_noproj
      ev_net := by tamarin_noproj
      ev_rnd := by tamarin_noproj
      ev_st := by tamarin_noproj))

/-- The constant of the instance that the class projection `proj` uses here: elaborated in the
    current scope, `proj`'s last argument is the instance of its class (such as
    `instDef_tamarinTests_1`, the instance that `#combine` declared for `Bytes.AttackerKnows.Def`). -/
def projInstName (proj : Name) : CommandElabM Name := liftTermElabM do
  let e ← Term.elabTerm (mkIdent proj) none
  Term.synthesizeSyntheticMVarsNoPostponing
  let e ← instantiateMVars e
  match e.getAppArgs.back?.map Expr.getAppFn with
  | some (.const n _) => return n
  | _ => throwError m!"`{proj}`: no instance constant in {e}"

/-- The D148 lemmas about DyLean's attacker, proven for the theory by unfolding the instances that
    `#tamarin_proof_traces` combined (design document D148, §16.y; improvements item 21):
    `whole_cases`, the attacker's rules are a literal, no random value, or an application by
    `App.attackerKnows sig`; `base_cases`, its base knowledge is a message on the network. With
    `Bytes.AttackerKnows.induction` they give the directions of `AttackerExact` that a
    least-fixpoint argument needs, without a hypothesis. Call it in the theory's namespace after
    `#tamarin_proof_invariant`. -/
elab "#tamarin_attacker_cases" : command => do
  let ref ← getRef
  let iw ← projInstName `DY.Bytes.AttackerKnows.Def.whole
  let ib ← projInstName `DY.Trace.BaseAttackerKnows.Def.whole
  let text := s!"/-- DyLean's attacker rules, as the theory combines them (`#combine`, unfolded): a literal, no
    random value (`Random.attackerKnows` is `False`), or an application by `App.attackerKnows sig`. -/
theorem whole_cases \{p : Bytes → Prop} \{b : Bytes} (h : Bytes.AttackerKnows.Def.whole.Pred p b) :
    (∃ l, b = Literal.literalToBytes l) ∨ (Tamarin.App.attackerKnows sig).Pred p b := by
  unfold Bytes.AttackerKnows.Def.whole {iw} attackerKnows at h
  unfold Bytes.AttackerKnows.combine DY.Fixpoint.combine at h
  obtain ⟨id, h⟩ := h
  match id with
  | 0 =>
    unfold attackerKnows.internal Literal.attackerKnows Bytes.AttackerKnows.merge DY.Fixpoint.combine at h
    obtain ⟨j, h⟩ := h
    match j with
    | 0 =>
      unfold Literal.attackerKnows.internal Literal.literalToBytes.attackerKnows at h
      exact .inl h
  | 1 =>
    unfold attackerKnows.internal Random.attackerKnows at h
    exact h.elim
  | 2 =>
    unfold attackerKnows.internal App.attackerKnows at h
    exact .inr h

/- ruleKit -/

/-- DyLean's base knowledge, as the theory combines it (`#combine`, unfolded): a message on the
    network (the other trace parts give none). -/
theorem base_cases \{tr : ExecTrace} \{b : Bytes} (h : tr.BaseAttackerKnows b) :
    ∃ i, (Trace.at? tr i : Option Network.TracePart.Exec) = some \{ msg := b } := by
  obtain ⟨i, hi, h⟩ := h
  unfold Trace.BaseAttackerKnows.Def.whole {ib} TracePart.baseAttackerKnows at h
  refine ⟨i, ?_⟩
  unfold Trace.at?
  simp only [hi, ↓reduceDIte]
  revert h
  generalize Trace.at tr i hi = e
  rcases e with ⟨id, entry⟩
  intro h
  match id with
  | 0 =>
    simp only [Trace.BaseAttackerKnows.combine, TracePart.baseAttackerKnows.internal,
      Network.TracePart.baseAttackerKnows] at h
    subst h
    with_unfolding_all rfl
  | 1 => simp only [Trace.BaseAttackerKnows.combine, TracePart.baseAttackerKnows.internal,
      Random.TracePart.baseAttackerKnows] at h
  | 2 => simp only [Trace.BaseAttackerKnows.combine, TracePart.baseAttackerKnows.internal,
      PersistentGlobalState.State.TracePart.baseAttackerKnows] at h
  | 3 => simp only [Trace.BaseAttackerKnows.combine, TracePart.baseAttackerKnows.internal,
      ProtocolEvent.TracePart.baseAttackerKnows] at h"
  for c in text.splitOn "\n\n/- ruleKit -/\n\n" do
    match Parser.runParserCategory (← getEnv) `command ("open DY Tamarin in\n" ++ c) "<attacker_cases>" with
    | .error e => throwError m!"#tamarin_attacker_cases: {e}\n{c}"
    | .ok stx => withRef ref <| elabCommand (atRef ref stx)

set_option hygiene false in
/-- Proof traces for the theory's trace parts, and the roles of its user constructors
    (design document §16). -/
elab "#tamarin_proof_traces" : command => do
  elabCommand (← `(command|
    #combine +toplevel into ProofTrace from
      DY.Network, DY.Random,
      DY.PersistentGlobalState.State (Tamarin.LFact Fact),
      DY.ProtocolEvent (Tamarin.RuleInstance Action)))
  elabCommand (← `(command|
    /-- The roles of the theory's user constructors, from its equations (design document §16, D54). -/
    instance : Tamarin.AppRoles := { role := Tamarin.rolesOf sig, priv := Tamarin.privOf sig }))

set_option hygiene false in
/-- `#tamarin_proof_traces`, with further roles for symbols without equations, such as
    `[("mac", .mac)]` (design document §16, D57); `KnownEqs` checks them against the theory's
    equations. -/
elab "#tamarin_proof_traces" " roles " extra:term : command => do
  elabCommand (← `(command|
    #combine +toplevel into ProofTrace from
      DY.Network, DY.Random,
      DY.PersistentGlobalState.State (Tamarin.LFact Fact),
      DY.ProtocolEvent (Tamarin.RuleInstance Action)))
  elabCommand (← `(command|
    /-- The roles of the theory's constructors: from its equations, and those declared here. -/
    instance : Tamarin.AppRoles := { role := Tamarin.rolesWith sig $extra, priv := Tamarin.privOf sig }))

set_option hygiene false in
/-- DyLean's bytes invariants, with the label theory of the generic nodes for the
    theory's predicates (design document §16). -/
elab "#tamarin_proof_bytes" : command => do
  elabCommand (← `(command|
    /-- DyLean's module name for the label theory of the generic nodes. -/
    abbrev App.BytesPart.invariants := Tamarin.App.invariants))
  elabCommand (← `(command|
    theorem App.BytesPart.invariantsLawful [DY.Bytes.Invariants.Def] :
        DY.Bytes.Invariants.Part.Lawful App.BytesPart.invariants := Tamarin.App.invariantsLawful))
  elabCommand (← `(command|
    #combine +toplevel into Bytes.Invariants, Bytes.Invariants.Lawful from DY.Literal, DY.Random, App))

/-! ## The trace invariant and the attacker's knowledge

  The proof setups (`#tamarin_proof_invariant`, `…_ac`, `…_dest`, `…_kem`) run the same steps and
  differ in two places: the theorem that the theory's equations are known to the label theory
  (`sig_known : KnownEqs sig`, or a variant for a reduced signature), and the attacker-knowledge
  theorem for the theory's applications that follows from it. The steps, as functions of these: -/

set_option hygiene false in
/-- The trace invariant of the theory's trace parts (DyLean's `#combine`), then `known`, the theorem
    that the theory's equations are known to the label theory. -/
def proofTraceInvariant (known : TSyntax `command) : CommandElabM Unit := do
  elabCommand (← `(command|
    #combine +toplevel into Trace.Invariant, Trace.publishable_of_baseAttackerKnows from
      DY.Network, DY.Random,
      DY.PersistentGlobalState.State (Tamarin.LFact Fact),
      DY.ProtocolEvent (Tamarin.RuleInstance Action)))
  elabCommand known

set_option hygiene false in
/-- The attacker-knowledge theorem (DyLean's `Bytes.publishable_of_attackerKnows`), from `part`,
    its proof for the theory's applications; given the closures of the public Diffie-Hellman powers
    (`Tamarin.DHDrop`, D69) and of the public scalars of points (`Tamarin.BPDrop`, D153). -/
def proofAttackerBP (part : Lean.Term) : CommandElabM Unit := do
  elabCommand (← `(command|
    instance : DY.Bytes.publishable_of_attackerKnows.Part App.attackerKnows := $part))
  elabCommand (← `(command|
    #combine +toplevel into Bytes.publishable_of_attackerKnows from DY.Literal, DY.Random, App))

set_option hygiene false in
/-- `proofAttackerBP`, with the default points of bilinear pairing (generic nodes, D132:
    `Tamarin.BPDrop` holds trivially). -/
def proofAttacker (part : Lean.Term) : CommandElabM Unit := do
  elabCommand (← `(command|
    /-- Points are generic nodes (D132): no public scalars to close. -/
    instance : Tamarin.BPDrop := ⟨fun _ _ => Or.inl rfl⟩))
  proofAttackerBP part

set_option hygiene false in
/-- The whole setup: `proofTraceInvariant`, the default public Diffie-Hellman powers (D69), and
    `proofAttacker`. -/
def proofInvariant (known : TSyntax `command) (part : Lean.Term) : CommandElabM Unit := do
  proofTraceInvariant known
  elabCommand (← `(command|
    /-- The default public powers are closed under dropping known atoms (design document §16, D69). -/
    instance : Tamarin.DHDrop := ⟨fun tr _ => Tamarin.dhDropAt_default (fun _ => rfl) tr⟩))
  proofAttacker part

set_option hygiene false in
/-- `sig_known : KnownEqs sig`, by `decide`. -/
def sigKnown : CommandElabM (TSyntax `command) :=
  `(command|
    /-- The theory's equations are known to the label theory: the builtins' and user
        equations of known shapes (design document §16, D54). -/
    theorem sig_known : Tamarin.KnownEqs sig :=
      Tamarin.KnownEqs.of_check (by decide) (fun _ => rfl) (by decide))

set_option hygiene false in
/-- The trace invariant, and that the theory's equations are known to the label theory (design
    document §16). The first half of `#tamarin_proof_invariant`, for a protocol that declares its
    own public Diffie-Hellman powers (`dhPub`, D69): it proves their closure, an instance of
    `Tamarin.DHDrop`, with the trace invariant, then calls `#tamarin_proof_attacker`. -/
elab "#tamarin_proof_trace_invariant" : command => do proofTraceInvariant (← sigKnown)

set_option hygiene false in
/-- The attacker-knowledge theorem, given the closures of the public Diffie-Hellman powers
    (`Tamarin.DHDrop`, D69) and of the public scalars of points (`Tamarin.BPDrop`, D153), which the
    proof declares before (for a protocol that declares `ptPub`). -/
elab "#tamarin_proof_attacker_bp" : command => do
  proofAttackerBP (← `(Tamarin.App.attackerPublishable sig_known))

set_option hygiene false in
/-- The attacker-knowledge theorem (design document §16), given the closure of the public
    Diffie-Hellman powers (`Tamarin.DHDrop`, D69), and the default points of bilinear pairing
    (generic nodes, D132: `Tamarin.BPDrop` holds trivially). The second half of
    `#tamarin_proof_invariant`. -/
elab "#tamarin_proof_attacker" : command => do
  proofAttacker (← `(Tamarin.App.attackerPublishable sig_known))

set_option hygiene false in
/-- The trace invariant, and the attacker-knowledge theorem (design document §16), with the
    default public Diffie-Hellman powers (D69). -/
elab "#tamarin_proof_invariant" : command => do
  proofInvariant (← sigKnown) (← `(Tamarin.App.attackerPublishable sig_known))

end Tamarin
