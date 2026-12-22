/-
  The untrusted builder turns a proof tree and its event logs into a candidate
  certificate. The checker verifies each step independently.

  The builder replays the logs of a proof step's cases in lockstep. Where they diverge (a
  rule chosen for a node, an action or conclusion index, a disjunct, a source case), it
  emits one case split of the checker whose cases are the groups of logs; the checker
  verifies that every rule left out fails to unify. Steps are computed with the checker's
  own step functions, so the builder knows each system exactly. Names are Tamarin's:
  `x.3` for Tamarin's variable `x` with index 3.

  The decoder (`Cert/Builder/Export.lean`) reads the rules and precomputed sources shared
  by the proofs of a theory. The builder replays each case on the source's goal to certify the
  source (`SrcCert`, `Cert/SourceCert.lean`: a tree whose open leaves are the cases), and
  where Tamarin applies a source, the lemma's tree has one step (`Step.source`): the events
  of the application say which unifier each branch takes.
-/
import TamarinCertCore.SourceCert
import TamarinCertCore.InductionCert
import TamarinCert.Algebra.Numeric
import TamarinCertCore.DH.Spec
import TamarinCertCore.Builder.Export

namespace Tamarin.Cert.Builder

open Tamarin.Semantics Tamarin.Cert

open Lean (Json toJson fromJson?)

/-! ## Names

The semantics keeps the names of timepoint variables and of function symbols apart from
strings; the builder reads both from JSON strings. -/

instance : Coe String TimepointVar := ⟨fun s => ⟨s⟩⟩
instance : Coe TimepointVar String := ⟨TimepointVar.name⟩
instance : ToString TimepointVar := ⟨TimepointVar.name⟩
instance : Coe FunctionSymbolName String := ⟨FunctionSymbolName.text⟩

/-! ## The builder monad -/

/-- What the builder computes once per build from the theory: the checker's tables (`Tabs`)
    and the unifier (`bU`). -/
structure BEnv where
  tabs : Tabs
  U : Unifier
  /-- Other deduction rules with the same effect and the same initial premises. -/
  extensions : List (Nat × List (NRule × Nat))
  /-- Debug: compare the checker's system with Tamarin's snapshots (`snapDiff`). -/
  snap : Bool := false
  /-- Debug: close a branch that Tamarin closes by a contradiction the checker does not have
      (the export's `unsupported`) by a step that the checker rejects, noted `admitted:<kind>`,
      and go on: what else of the proof builds. The certificate is then always rejected. -/
  admit : Bool := false

/-- The builder's state: a counter for new names and disjunction ids, and the notes of the
    build (`note`). -/
structure BState where
  next : Nat := 0
  /-- Most recent first. `buildFile` reports counts in order of first occurrence. -/
  notes : List String := []
  /-- Additional certified sources used to close a pruned branch of the current source. -/
  extraRefs : List Nat := []
  /-- Nonidentity action permutations observed when matching exported rules. -/
  actionOrders : List ((RuleRef × List String) × List Nat) := []
  /-- Debug (`BEnv.snap`): the first difference of each class, at its path. -/
  snapFirst : List (String × String) := []

/-- The builder's monad: the theory's tables and unifier (`BEnv`, computed once per build), its
    state (`BState`), and failure with a message. -/
abbrev BM := ReaderT BEnv (StateT BState (Except String))

/-- A number not used before in this build. -/
def nextNum : BM Nat := do
  let s ← get
  set { s with next := s.next + 1 }
  pure s.next

/-- Record that the build took a path the record does not state (`kind`, counted in the
    result of `buildNoted`). -/
def note (kind : String) : BM Unit :=
  modify fun s => { s with notes := kind :: s.notes }

def bfail {α : Type} (msg : String) : BM α := do
  -- (the first difference of a class that the correspondence does not expect: not `goalEdge`
  -- or `edgeLess`, see `snapDiff`)
  match (← get).snapFirst.find? (!["goalEdge", "edgeLess"].contains ·.1) with
  | some (k, d) =>
    let more := (← get).snapFirst.filter (·.1 != k) |>.map fun (k, d) => s!"{k} at {d.take 700}"
    throw s!"{msg} [first snapshot difference: {k} at {d}; first of the other classes: {more}]"
  | none => throw msg

/-- Try continuations for the same checker system. Each attempt starts with
    the same names and dependencies. Keep the first diagnostic if all fail. -/
def firstReplay {α β : Type} (choices : List α) (attempt : α → BM (Option β)) : BM (Option β) := do
  let start ← get
  let mut failure := none
  for choice in choices do
    set start
    match ← tryCatch (Except.ok <$> attempt choice) (fun e => pure (.error e)) with
    | .ok (some result) => return some result
    | .ok none => continue
    | .error err => if failure.isNone then failure := some err
  set start
  if let some err := failure then throw err
  return none

def liftB {α : Type} (x : Except String α) : BM α :=
  match x with
  | .ok a => pure a
  | .error e => throw e

/-- A name that Tamarin never uses. -/
def freshName (base : String) : BM String := do
  pure (base ++ "'" ++ toString (← nextNum))

/-! ## JSON -/

def jget (j : Json) (k : String) : BM Json := liftB (j.getObjVal? k)
def jstr (j : Json) (k : String) : BM String := liftB (j.getObjValAs? String k)
def jnat (j : Json) (k : String) : BM Nat := liftB (j.getObjValAs? Nat k)
def jarr (j : Json) : BM (List Json) := do
  let a ← liftB j.getArr?
  pure a.toList
def jarrK (j : Json) (k : String) : BM (List Json) := do jarr (← jget j k)

/-! ## Names, terms, facts -/

def decSort (s : String) : BM MSort :=
  match s with
  | "msg" => pure .msg
  | "fresh" => pure .fresh
  | "pub" => pure .pub
  | "nat" => pure .nat
  | _ => bfail s!"unsupported sort {s}"

def isNodeVar (v : Json) : Bool := ((v.getObjValAs? String "s").toOption) == some "node"

def decName (v : Json) : BM String := do pure (varName (← jstr v "n") (← jnat v "i"))

def decVar (v : Json) : BM Var := do pure ⟨← decName v, ← decSort (← jstr v "s")⟩

/-- A node variable as the checker names it. -/
def decNode (v : Json) : BM TimepointVar := do pure ⟨← decName v⟩

/-- The checker's side of one of Tamarin's variables: a term for a message variable, a node
    variable for a node variable. -/
inductive Img where
  | t (x : TheoryTerm)
  | n (i : TimepointVar)
  deriving BEq, Inhabited

/-- Tamarin's JSON variable as the checker's variable of the same name. -/
def imgOfVar (x : Json) : BM Img := do
  if isNodeVar x then pure (.n ⟨← decName x⟩) else pure (.t (.var (← decVar x)))

/-- How a decoder reads one of Tamarin's variables (a JSON variable): as the checker's
    variable of the same name (`imgOfVar`: the record's own names), or through the
    correspondence (`Corr.rd`). -/
abbrev Rd := Json → BM Img

/-- A node variable, read by `rd`. -/
def decNodeW (rd : Rd) (v : Json) : BM TimepointVar := do
  match ← rd v with
  | .n i => pure i
  | .t x => bfail s!"a node that is the checker's term {reprStr x}"

/-- The checker's name of a symbol of the export's kind `k` (`f` is the export's name): a
    built-in AC symbol (`ac-builtin`) is named by Tamarin's constructor (`Mult`, `Xor`,
    `NatPlus`), the checker's symbol by its signature (`mult`, `xor`, `%+`).
    The commutative pairing `EMap` is named `em`. -/
def symName (f k : String) : String :=
  if k == "c-builtin" && f == "EMap" then "em"
  else if k == "ac-builtin" then
    match f with
    | "Mult" => "mult"
    | "Xor" => "xor"
    | "NatPlus" => BuiltinConstant.natPlus
    | _ => f
  else f

/-- A term, its variables read by `rd`. -/
partial def decTermW (rd : Rd) (j : Json) : BM TheoryTerm := do
  if let some v := jfield? j "v" then
    if jhas v "b" then bfail "bound variable outside a formula"
    match ← rd v with
    | .t x => pure x
    | .n i => bfail s!"the node {i.name} in a term"
  else if let some c := jfield? j "c" then
    let tag ← jstr j "t"
    if tag != "pub" then bfail s!"constant of kind {tag}"
    pure (.pub (← liftB c.getStr?))
  else
    let k ← jstr j "k"
    let raw ← jstr j "f"
    let f := symName raw k
    let args ← (← jarrK j "a").mapM (decTermW rd)
    -- an AC application is flattened in Tamarin's records: the checker's symbol is binary
    if k == "ac" || k == "ac-union" || k == "ac-builtin" then
      match args.reverse with
      | last :: init => pure (init.foldl (fun acc a => .app f [a, acc]) last)
      | [] => bfail s!"AC application without arguments"
    else if k == "c-builtin" && raw == "EMap" && args.length == 2 then pure (.app f args)
    else if k != "free" then bfail s!"function symbol of kind {k}"
    else pure (.app f args)

def decTerm : Json → BM TheoryTerm := decTermW imgOfVar

/-- A message variable, read by `rd`. -/
def decVarW (rd : Rd) (v : Json) : BM Var := do
  match ← rd v with
  | .t (.var x) => pure x
  | _ => bfail s!"{v.compress} is no variable of the checker's"

/-- A timepoint term: a node variable. -/
def decTimeW (rd : Rd) (j : Json) : BM String := do
  let v ← jget j "v"
  if !isNodeVar v then bfail "timepoint that is not a node variable"
  decNodeW rd v

/-- A fact; in action position, Tamarin's `KU` is the checker's non-persistent action. -/
def decFactW (rd : Rd) (j : Json) (act : Bool := false) : BM (Semantics.Fact TheoryTerm) := do
  let n ← jstr j "n"
  let p ← liftB (j.getObjValAs? Bool "p")
  let args ← (← jarrK j "a").mapM (decTermW rd)
  pure ⟨n, if act && n == "KU" then false else p, args⟩
def decFact (j : Json) (act : Bool := false) := decFactW imgOfVar j act

structure TRule where
  name : String
  kind : String
  premises : List (Semantics.Fact TheoryTerm)
  actions : List (Semantics.Fact TheoryTerm)
  conclusions : List (Semantics.Fact TheoryTerm)
  /-- The rule's row in Tamarin's cached Diffie-Hellman table (`DH.dhTable`, the file order of
      `data/intruder_variants_dh.spthy`), for a rule of that table: its 45 rules `d_exp` share
      one name and one kind. -/
  row : Option Nat := none

def decRuleW (rd : Rd) (j : Json) : BM TRule := do
  pure { name := ← jstr j "name", kind := ← jstr j "kind", row := (j.getObjValAs? Nat "row").toOption
         premises := ← (← jarrK j "prems").mapM (decFactW rd)
         actions := ← (← jarrK j "acts").mapM (decFactW rd · true)
         conclusions := ← (← jarrK j "concs").mapM (decFactW rd) }
def decRule := decRuleW imgOfVar

/-- A node position `[node, index]`. -/
def decPosW (rd : Rd) (j : Json) : BM NodePos := do
  match ← jarr j with
  | [v, i] => pure (← decNodeW rd v, ← liftB (fromJson? i))
  | _ => bfail "malformed node position"
def decPos := decPosW imgOfVar

/-- Bindings of message variables in Tamarin's record. -/
def decBindingsW (rdV rdT : Rd) (j : Json) : BM Subst := do
  (← jarr j).filterMapM fun b => do
    let v ← jget b "v"
    if isNodeVar v then return none
    match ← rdV v with
    | .t (.var x) => pure (some (x, ← decTermW rdT (← jget b "t")))
    | _ => bfail s!"a binding of a term: {(v.compress.take 200)}"
def decBindings := decBindingsW imgOfVar imgOfVar

/-! ## Formulas, up to the names of bound variables -/

inductive NT where
  | fv (n : String)
  | bv (i : Nat)
  | c (s : String)
  | app (f : String) (args : List NT)
  deriving BEq, Repr, Inhabited

inductive NA where
  | action (n : String) (args : List NT) (pos : NT)
  | eq (a b : NT)
  | subterm (a b : NT)
  | less (a b : NT)
  | other
  deriving BEq, Repr, Inhabited

inductive NG where
  | ato (a : NA)
  | disj (gs : List NG)
  | conj (gs : List NG)
  | grd (q : Bool) (n : Nat) (gs : List NA) (body : NG)
  deriving BEq, Repr, Inhabited

/-- Compact text of nameless terms (diagnostics, and the order of AC arguments). -/
partial def ntStr : NT → String
  | .fv a => a
  | .bv k => s!"#{k}"
  | .c c => s!"'{c}'"
  | .app f as => s!"{f}({", ".intercalate (as.map ntStr)})"

/-- The arguments of nested applications of the AC symbol `f`. -/
partial def NT.flat (f : String) : NT → List NT
  | .app g as => if g == f && as.length ≥ 2 then as.flatMap (NT.flat f) else [.app g as]
  | t => [t]

/-- An AC application of sorted arguments, nested to the right. -/
def NT.acApp (f : String) (items : List NT) : NT :=
  match (items.mergeSort (fun a b => !(ntStr b < ntStr a))).reverse with
  | last :: init => init.foldl (fun acc a => .app f [a, acc]) last
  | [] => .app f []

/-- A nameless term modulo associativity and commutativity of the symbols `ac`: their
    applications flattened, the arguments in a fixed order, nested to the right. Tamarin
    keeps a term in its own order of arguments, the checker as its substitutions left it. -/
partial def NT.norm (ac : List String) : NT → NT
  | .app f as =>
    let as := as.map (NT.norm ac)
    if f == "em" && ac.contains f && as.length == 2 then NT.acApp f as
    else if ac.contains f && as.length ≥ 2 then NT.acApp f (as.flatMap (NT.flat f)) else .app f as
  | t => t

/-- The symbols whose arguments the builder may reorder. The only C symbol,
    `em`, permits a swap of two arguments but no reassociation. -/
def acOf (T : Theory) : List String :=
  let s := sigSyms T.sig
  (s.ac ++ s.c).map (·.text)

/-- The unifier that the builder's steps are applied with: the checker's for the theory. -/
def bU (T : Theory) : Unifier :=
  if T.sig.nat then Algebra.numericUnifier T.sig else Algebra.hybridUnifier T.sig

/-- The attacker's deduction that a theory's certificates are built and checked for: with
    Diffie-Hellman `NDSpec.dh` (Tamarin's cached rules, `mult` and `inv` constructor-only, no
    edge between two `d_exp` nodes), otherwise `NDSpec.std`. -/
def ndOf (T : Theory) : NDSpec := if T.sig.dh then NDSpec.dh else .std

def sortStr : MSort → String
  | .msg => "msg"
  | .fresh => "fresh"
  | .pub => "pub"
  | .nat => "nat"

partial def ntOfTermRaw (env : List QVar) : TheoryTerm → NT
  | .var x => match env.findIdx? (· == .msg x) with
    | some i => .bv i
    | none => .fv (x.name ++ ":" ++ sortStr x.sort)
  | .pub c => .c c
  | .app f args => .app f (args.map (ntOfTermRaw env))

def ntOfTerm (ac : List String) (env : List QVar) (t : TheoryTerm) : NT := (ntOfTermRaw env t).norm ac

def ntOfTime (env : List QVar) (i : String) : NT :=
  match env.findIdx? (· == .time i) with
  | some k => .bv k
  | none => .fv ("#" ++ i)

def naOfAtom (ac : List String) (env : List QVar) : GAtom → NA
  | .action fa i => .action fa.name (fa.args.map (ntOfTerm ac env)) (ntOfTime env i)
  | .eq s t => .eq (ntOfTerm ac env s) (ntOfTerm ac env t)
  | .subterm s t => .subterm (ntOfTerm ac env s) (ntOfTerm ac env t)
  | .less i j => .less (ntOfTime env i) (ntOfTime env j)
  | .teq i j => .eq (ntOfTime env i) (ntOfTime env j)

/-- A guarded formula of the checker without the names of its bound variables (Tamarin's
    de Bruijn indices: the last variable of the innermost block is `0`). -/
partial def ngOf (ac : List String) (env : List QVar) : GF → NG
  | .ato a => .ato (naOfAtom ac env a)
  | .disj gs => .disj (gs.map (ngOf ac env))
  | .conj gs => .conj (gs.map (ngOf ac env))
  | .guarded q xs as b =>
    let env' := xs.reverse ++ env
    .grd (q == .all) xs.length (as.map (naOfAtom ac env')) (ngOf ac env' b)

/-- A nameless term, its free variables read by `rd`. -/
partial def decNTRaw (rd : Rd) (j : Json) : BM NT := do
  if jhas j "v" then
    let v ← jget j "v"
    if jhas v "b" then pure (.bv (← jnat v "b"))
    else match ← rd v with
      | .n i => pure (.fv ("#" ++ i))
      | .t x => pure (ntOfTermRaw [] x)
  else if jhas j "c" then pure (.c (← jstr j "c"))
  else pure (.app (symName (← jstr j "f") ((j.getObjValAs? String "k").toOption.getD "free"))
    (← (← jarrK j "a").mapM (decNTRaw rd)))

def decNT (rd : Rd) (ac : List String) (j : Json) : BM NT := do pure ((← decNTRaw rd j).norm ac)

/-! ### The last node in the induction step

In the step case of a proof by induction the checker's system has the interface `[ℓ]`
(`stepSystem`): `ℓ` is the last node. Tamarin's atom `last(t)` is the checker's `t = L` and
`¬last(t)` its `¬(L = t)`, where `L` is the checker's variable of the interface at the event
(`ℓ`, or the node a merge put in its place). The correspondence holds `L` as the image of a
pseudo-variable of Tamarin's (`lastJ`, a name Tamarin never gives), which it keeps equal to the
interface (`Corr.take`); outside the step case it does not hold it. -/

/-- The checker's last variable of the step case (`ℓ`), a name Tamarin never gives. -/
def lastVar : TimepointVar := ⟨"ℓ"⟩

/-- Tamarin's last node as a variable of the correspondence (`varKeyJ`: `lastKey`). -/
def lastJ : Json := Json.mkObj [("n", toJson "!last"), ("i", toJson (0 : Nat)), ("s", toJson "node")]

/-- The key of `lastJ`. -/
def lastKey : String := "!last:node"

/-- An atom; `guard`: a guard of a block (Tamarin's `last` there is negated: `¬last(t)` is the
    block `∀. last(t) ⇒ ⊥`, the checker's `gnotAtom (.teq L t)`). -/
def decNA (rd : Rd) (ac : List String) (j : Json) (guard : Bool := false) : BM NA := do
  if jhas j "last" then
    let t ← decNT rd ac (← jget j "last")
    let l ← decNT rd ac (Json.mkObj [("v", lastJ)])
    pure (if guard then .eq l t else .eq t l)
  else if jhas j "action" then
    let fa ← jget j "action"
    pure (.action (← jstr fa "n") (← (← jarrK fa "a").mapM (decNT rd ac)) (← decNT rd ac (← jget j "at")))
  else if jhas j "eq" then
    match ← jarrK j "eq" with
    | [a, b] => pure (.eq (← decNT rd ac a) (← decNT rd ac b))
    | _ => bfail "malformed equation"
  else if jhas j "subterm" then
    match ← jarrK j "subterm" with
    | [a, b] => pure (.subterm (← decNT rd ac a) (← decNT rd ac b))
    | _ => bfail "malformed subterm atom"
  else if jhas j "less" then
    match ← jarrK j "less" with
    | [a, b] => pure (.less (← decNT rd ac a) (← decNT rd ac b))
    | _ => bfail "malformed ordering"
  else pure .other

/-- A formula up to the names of its bound variables, its free variables read by `rd`. -/
partial def decNG (rd : Rd) (ac : List String) (j : Json) : BM NG := do
  if jhas j "ato" then pure (.ato (← decNA rd ac (← jget j "ato")))
  else if jhas j "disj" then pure (.disj (← (← jarrK j "disj").mapM (decNG rd ac)))
  else if jhas j "conj" then pure (.conj (← (← jarrK j "conj").mapM (decNG rd ac)))
  else
    let q ← jstr j "q"
    let vars ← jarrK j "vars"
    pure (.grd (q == "all") vars.length (← (← jarrK j "guards").mapM (decNA rd ac · true)) (← decNG rd ac (← jget j "body")))

/-- Remove repeated members after applying the checker's substitution. As in `GF.norm`,
    keep disjunctions and unwrap singleton conjunctions. In an induction step `last(t)` and `t = k` with
    `k` the last node are distinct atoms. The checker represents both as equality with `ℓ`. -/
partial def NG.dedup : NG → NG
  | .disj gs => .disj (gs.map NG.dedup).eraseDups
  | .conj gs =>
    match (gs.map NG.dedup).eraseDups with
    | [g] => g
    | hs => .conj hs
  | .grd q n as b => .grd q n as b.dedup
  | g => g

/-- `evalGF` on nameless formulas (with `gconj`, `gdisj`, `gall` as the checker makes them):
    Tamarin's formula `g` evaluated by a valuation of its atoms. -/
partial def NG.evalBy (val : NA → Option Bool) : NG → NG
  | .ato a => match val a with
    | some true => .conj []
    | some false => .disj []
    | none => .ato a
  | .disj gs =>
    let fl := (gs.map (NG.evalBy val)).flatMap fun | .disj hs => hs | h => [h]
    match fl with
    | [h] => h
    | fl => if fl.contains (.conj []) then .conj [] else match fl.eraseDups with
      | [h] => h
      | hs => .disj hs
  | .conj gs =>
    let rec flat : NG → List NG
      | .conj hs => hs.flatMap flat
      | h => [h]
    match ((gs.map (NG.evalBy val)).flatMap flat).eraseDups with
    | [h] => h
    | hs => if hs.contains (.disj []) then .disj [] else .conj hs
  | .grd true 0 as b =>
    if as.any (val · == some false) then .conj [] else
    let as' := as.filter (val · == none)
    let b' := b.evalBy val
    if as'.isEmpty then b' else if b' == .conj [] then .conj [] else .grd true 0 as' b'
  | g => g

/-- The formula of the system that Tamarin's formula denotes (`dedup`: in the step case of an
    induction, `NG.dedup`). -/
def findFormula (rd : Rd) (ac : List String) (Γ : System) (j : Json) (dedup := false) : BM GF := do
  let ng ← decNG rd ac j
  let ng := if dedup then ng.dedup else ng
  match Γ.formulas.find? (fun g => (if dedup then (ngOf ac [] g).dedup else ngOf ac [] g) == ng) with
  | some g => pure g
  | none => bfail s!"formula not in the system: {(reprStr ng).take 3000}"

/-! ## Rules -/

/-- The rule of `dgRules T` that Tamarin's rule denotes, by its kind: the checker names a
    destruction rule as Tamarin names its case without the `d` (`_0_fst` for `destr:0_fst`). -/
def ruleRefOf (r : TRule) : BM RuleRef :=
  match r.kind with
  | "proto" => pure (.proto r.name)
  | "freshRule" => pure .fresh
  | "isend" => pure .isend
  | "irecv" => pure .irecv
  | "coerce" => pure .coerce
  | "pub" => pure .pubConstr
  | "nat" => pure .natConstr
  | "fresh" => pure .freshConstr
  | k =>
    match k.splitOn ":" with
    | ["constr", f] => pure (.constr f)
    | ["destr", f] => pure (.destr ("_" ++ f))
    | _ => bfail s!"unsupported rule kind {k}"

/-- The function symbols in the name of a destruction rule, without its positions (`decrypt`
    for `_2_decrypt` and for `_1_decrypt`). The positions are those of the right side in the
    left side of the equation, which Tamarin takes as its variants of the destructor's rule
    give it (`destructionRulesNoEq`, `decomposeNotSubterm`: the arguments after the first in
    reverse order) and the checker's `destrRules` as the equation gives it: the names of a
    destructor with three or more arguments differ, the rules do not. -/
def destrSyms (n : String) : String :=
  "_".intercalate ((n.splitOn "_").dropWhile fun w => w.all Char.isDigit)

/-- The checker's rule `a` may be the one that Tamarin names `b`: the same origin, or for a
    destruction rule the same function symbols (`destrSyms`; its facts tell them apart). -/
def _root_.Tamarin.Cert.RuleRef.mayBe : RuleRef → RuleRef → Bool
  | .destr a, .destr b => destrSyms a == destrSyms b
  | a, b => a == b

/-- The rule of the list with the origin, and its index. -/
def findRuleByRef (rs : List NRule) (ref : RuleRef) : Option (Nat × NRule) :=
  match rs.findIdx? (·.ref == ref) with
  | some i => (rs[i]?).map (fun nr => (i, nr))
  | none => none

/-- A term in Tamarin's syntax, for messages (`x.s`: variable `x` of sort `s`). -/
partial def termStr : TheoryTerm → String
  | .var x => s!"{x.name}.{sortStr x.sort}"
  | .pub p => s!"'{p}'"
  | .fresh e => nomatch e
  | .app f as => s!"{f}({", ".intercalate (as.map termStr)})"

/-- Match the checker's unifier images against Tamarin's by an injective,
    sort-preserving renaming. Fixed variables are constants on both sides.
    Carry the remaining pairs through each choice of argument order, since
    a later pair can disambiguate an earlier commutative application. -/
partial def imageMatch (ac : List String) (pairs : List (TheoryTerm × TheoryTerm)) (fixed : List Var := []) :
    Option (List (Var × Var)) :=
  go pairs []
where
  -- A residual AC application can have more than two arguments.
  flat (f : FunctionSymbolName) : TheoryTerm → List TheoryTerm
    | .app g as => if g == f && as.length ≥ 2 then as.flatMap (flat f) else [.app g as]
    | t => [t]
  go : List (TheoryTerm × TheoryTerm) → List (Var × Var) → Option (List (Var × Var))
    | [], ρ => some ρ
    | (p, t) :: rest, ρ => do
      match p, t with
      | .var x, .var y =>
        guard (x.sort == y.sort)
        if fixed.contains x || fixed.contains y then
          guard (x == y)
          go rest ρ
        else if let some z := ρ.lookup x then
          guard (z == y)
          go rest ρ
        else
          guard (!ρ.any (·.2 == y))
          go rest ((x, y) :: ρ)
      | .pub a, .pub b =>
        guard (a == b)
        go rest ρ
      | .app f as, .app g bs =>
        guard (f == g)
        if !ac.contains f || as.length < 2 then
          guard (as.length == bs.length)
          go (as.zip bs ++ rest) ρ
        else if f == "em" then
          let [a,b] := as | none
          let [c,d] := bs | none
          go ((a,c) :: (b,d) :: rest) ρ <|> go ((a,d) :: (b,c) :: rest) ρ
        else
          let a :: ps := flat f p | none
          let ts := flat f t
          guard (ps.length + 1 == ts.length)
          (List.range ts.length).findSome? fun i => do
            let b ← ts[i]?
            let tail := match ps, ts.eraseIdx i with
              | [x], [y] => (x, y)
              | xs, ys => (.app f xs, .app f ys)
            go ((a,b) :: tail :: rest) ρ
      | _, _ => none

/-- The renaming of the variables of the facts `fs` that gives the facts `gs`, modulo AC. -/
def matchFacts (ac : List String) (fs gs : List (Semantics.Fact TheoryTerm)) : Option (List (Var × Var)) :=
  if fs.length == gs.length && (fs.zip gs).all (fun p => p.1.name == p.2.name && p.1.args.length == p.2.args.length) then
    imageMatch ac ((fs.zip gs).flatMap fun p => p.1.args.zip p.2.args)
  else none

/-- One-way matching: the bindings of the variables of the first term that give the second. -/
partial def matchTermS (acc : List (Var × TheoryTerm)) :
    TheoryTerm → TheoryTerm → Option (List (Var × TheoryTerm))
  | .var x, t =>
    match acc.lookup x with
    | some t' => if t' == t then some acc else none
    | none => some ((x, t) :: acc)
  | .pub a, .pub b => if a == b then some acc else none
  | .app f as, .app g bs =>
    if f == g && as.length == bs.length then
      (as.zip bs).foldlM (fun acc p => matchTermS acc p.1 p.2) acc
    else none
  | _, _ => none

open Tamarin.Cert.Algebra Tamarin.Replay.Algebra in
/-- The matches of the pattern `l` on `t` modulo the axioms of the signature's AC and C
    symbols, by the library's `matchTerms` (the pattern's variables are renamed apart from
    `t`'s first, and the answers are given back on them). The checker tests what it is given
    (`nonNormalStep`, `Term.eqv`), so nothing here is trusted. -/
def libMatches (sig : Signature) (l t : TheoryTerm) : List Subst :=
  let ren : Var → Var := fun x => ⟨"§" ++ x.name, x.sort⟩
  let lv := Term.varsList [l]
  let l' := l.substF (fun x => .var (ren x))
  let e := Encoding.ofSignature sig []
  match e.theory sig with
  | none => []
  | some T =>
    let vars := Term.varsList [l', t]
    let consts := termConstsList [l', t]
    match encEqs e vars consts [(l', t)] with
    | none => []
    | some eqs =>
      match T.problem eqs with
      | none => []
      | some p =>
        let qv := problemVars p
        let bindable := qv.filter fun v => (queryName vars v).name.startsWith "§"
        match TamarinAlgebra.Api.matchTerms T eqs bindable with
        | .answer answers => answers.filterMap fun a =>
            (decodeUnifier e T [] vars consts qv a).bind fun σ =>
              lv.mapM fun x => (σ.find? (·.1 == ren x)).map fun b => (x, b.2)
        | _ => []

/-- A match of a rewriting rule's left side `l` on the term `t`: syntactic, and otherwise
    modulo the axioms if the signature has AC or C symbols (`libMatches`), one that the
    checker's test accepts. -/
def bMatch (sig : Signature) (l t : TheoryTerm) : Option Subst :=
  match matchTermS [] l t with
  | some σ => some σ
  | none =>
    -- Commutativity and associativity preserve the outer symbol. Avoid invoking
    -- the AC matcher on every unrelated subterm of a large node.
    if (match l, t with | .app f _, .app g _ => f != g | _, _ => false) then none else
    let S := sigSyms sig
    if S.ac.isEmpty && S.c.isEmpty then none
    else (libMatches sig l t).find? fun σ => Term.eqv S t (l.substF σ.app)

def matchFactsS (acc : List (Var × TheoryTerm)) (fs gs : List (Semantics.Fact TheoryTerm)) :
    Option (List (Var × TheoryTerm)) :=
  if fs.length != gs.length then none
  else (fs.zip gs).foldlM (fun acc p =>
    if p.1.name == p.2.name && p.1.args.length == p.2.args.length then
      (p.1.args.zip p.2.args).foldlM (fun acc q => matchTermS acc q.1 q.2) acc
    else none) acc

/-- The arguments of nested applications of the binary symbol `f`. -/
partial def flatT (f : String) : TheoryTerm → List TheoryTerm
  | .app g [x, y] => if g == f then flatT f x ++ flatT f y else [.app g [x, y]]
  | t => [t]

/-- The term `t` with the arguments of its nested applications of `f` (`flatT`) replaced, in
    order, by `xs`: the same nesting with other leaves. -/
partial def refill (f : String) : TheoryTerm → List TheoryTerm → Option (TheoryTerm × List TheoryTerm)
  | .app g [x, y], xs =>
    if g == f then do
      let (x', xs) ← refill f x xs
      let (y', xs) ← refill f y xs
      pure (.app g [x', y'], xs)
    else match xs with
      | z :: zs => some (z, zs)
      | [] => none
  | _, z :: zs => some (z, zs)
  | _, [] => none

mutual
/-- A syntactic match of the pattern `p` on `t`, where the arguments of an application of an AC
    symbol of `ac` may be taken in another order and nesting (as many as `t` has): the match
    and the pattern so arranged, whose instance is `t` syntactically. Tamarin's instance of a
    rule with variants orders the factors of a product as Tamarin does, the checker's variants
    as the library does. -/
partial def arrangeT (ac : List String) (acc : List (Var × TheoryTerm)) :
    TheoryTerm → TheoryTerm → Option (List (Var × TheoryTerm) × TheoryTerm)
  | .var x, t =>
    match acc.lookup x with
    | some t' => if t' == t then some (acc, .var x) else none
    | none => some ((x, t) :: acc, .var x)
  | .pub a, .pub b => if a == b then some (acc, .pub a) else none
  | .app f ps, .app g ts =>
    if f != g || ps.length != ts.length then none
    else if f == "em" && ac.contains f && ps.length == 2 then do
      let (acc, ps') ← arrangeL ac acc ps ts
      pure (acc, .app f ps')
    else if ac.contains f && ps.length == 2 then do
      let pl := flatT f (.app f ps)
      let tl := flatT f (.app g ts)
      if pl.length != tl.length then none
      let (acc, arranged) ← arrangeL ac acc pl tl
      let (p', _) ← refill f (.app g ts) arranged
      pure (acc, p')
    else do
      let (acc, ps') ← arrangeZ ac acc ps ts
      pure (acc, .app f ps')
  | _, _ => none

/-- `arrangeT` argument by argument. -/
partial def arrangeZ (ac : List String) (acc : List (Var × TheoryTerm)) :
    List TheoryTerm → List TheoryTerm → Option (List (Var × TheoryTerm) × List TheoryTerm)
  | [], [] => some (acc, [])
  | p :: ps, t :: ts => do
    let (acc, p') ← arrangeT ac acc p t
    let (acc, ps') ← arrangeZ ac acc ps ts
    pure (acc, p' :: ps')
  | _, _ => none

/-- The pattern arguments `ps` matched on the targets `ts` in some order (depth first): the
    match and the pattern arguments in the targets' order. -/
partial def arrangeL (ac : List String) (acc : List (Var × TheoryTerm)) :
    List TheoryTerm → List TheoryTerm → Option (List (Var × TheoryTerm) × List TheoryTerm)
  | [], [] => some (acc, [])
  | ps, t :: ts =>
    (List.range ps.length).findSome? fun k => do
      let p ← ps[k]?
      let (acc, p') ← arrangeT ac acc p t
      let (acc, rest) ← arrangeL ac acc (ps.eraseIdx k) ts
      pure (acc, p' :: rest)
  | _, [] => none
end

/-- Bindings forced by ordered argument positions throughout a rule. A later
    fact may distinguish the two variables of an earlier product. Collect these
    bindings before committing to an ordering in `arrangeL`. -/
partial def fixedBindings (ac : List String) (acc : Subst) :
    TheoryTerm → TheoryTerm → Option Subst
  | .var x, t => matchTermS acc (.var x) t
  | .app f ps, .app g ts =>
    if f != g || ps.length != ts.length then none
    else if ac.contains f then some acc
    else (ps.zip ts).foldlM (fun a (p, t) => fixedBindings ac a p t) acc
  | p, t => if p == t then some acc else none

/-- A pair of message variables may first occur under a commutative
    pairing. The next pairing can disambiguate their order. Carry the
    remaining constraints through each choice. -/
private partial def pairBindings (ac : List String) (acc : Subst) :
    List (TheoryTerm × TheoryTerm) → Option Subst
  | [] => some acc
  | (p,t) :: rest => do
    match p, t with
    | .app "em" [a,b], .app "em" [c,d] =>
      guard (ac.contains "em")
      let direct := pairBindings ac acc ((a,c)::(b,d)::rest)
      if a == b || c == d then direct
      else direct <|> pairBindings ac acc ((a,d)::(b,c)::rest)
    | .app f ps, .app g ts =>
      guard (f == g && ps.length == ts.length)
      if ac.contains f then pairBindings ac (← arrangeT ac acc p t).1 rest
      else pairBindings ac acc (ps.zip ts ++ rest)
    | _, _ => pairBindings ac (← matchTermS acc p t) rest

/-- Match facts together, reconsidering pairing choices if a later fact constrains them. -/
def arrangeFacts (ac : List String) (fs gs : List (Semantics.Fact TheoryTerm)) :
    Option (List (Var × TheoryTerm) × List (Semantics.Fact TheoryTerm)) := do
  guard (fs.length == gs.length)
  let seed ← (fs.zip gs).foldlM (fun a (f, g) => do
    guard (f.name == g.name && f.args.length == g.args.length)
    (f.args.zip g.args).foldlM (fun a (p, t) => fixedBindings ac a p t) a) []
  let run (s : Subst) := (fs.zip gs).foldlM (fun (acc, out) (f, g) => do
    let (acc, args) ← arrangeZ ac acc f.args g.args
    pure (acc, out ++ [{ f with args }])) (s, [])
  if let some r := run seed then return r
  guard (ac.contains "em")
  run (← pairBindings ac seed ((fs.zip gs).flatMap fun (f,g) => f.args.zip g.args))

/-- The action introduced by the reader for the kth embedded restriction
    of a rule (`Tamarin/DSL/Desugar.lean`). -/
def embeddedAction (rule name : String) : Bool :=
  let stem := s!"Restr_{rule}_"
  name.startsWith stem && (name.drop stem.length).toString.toNat?.any (· > 0)

/-- Tamarin moves embedded restriction actions to the end of the rule. The reader
    keeps them in source order. Match the actual names, retaining the order of
    repeated actions. Reader-generated actions may have no export index.
    An ordinary action may itself be named `Restr_R_1`. -/
def actionOrder (ours theirs : List String) : Option (List Nat) := do
  let mut remaining := ours.zipIdx
  let mut order := []
  for name in theirs do
    let some p := remaining.find? (·.1 == name) | none
    remaining := remaining.erase p
    order := p.2 :: order
  return order.reverse

def isNamedVariant (name base : String) : Bool :=
  let stem := base ++ "___VARIANT_"
  name.startsWith stem && (name.drop stem.length).toString.toNat?.any (· > 0)

/-- Tamarin can name the individual variants in an auto-sources export.
    A user-written name might also end in ___VARIANT_n. Use the original
    rule name only when the exported facts identify one unique origin. -/
private def protoOrigin (rs : List NRule) (r : TRule) : RuleRef :=
  let exact := RuleRef.proto r.name
  if !r.name.contains "___VARIANT_" then exact else
  let facts := r.premises ++ r.actions ++ r.conclusions
  let origins := rs.filterMap fun nr => do
    let .proto name := nr.ref | none
    guard (name == r.name || isNamedVariant r.name name)
    let v := nr.rule
    guard (matchFacts [] (v.premises ++ v.actions ++ v.conclusions) facts).isSome
    pure nr.ref
  match origins.eraseDups with
  | [ref] => ref
  | _ => exact

/-- Interpret a position using the same permutation as the rule match. -/
def actionIndex (ref : RuleRef) (fs : List (Semantics.Fact TheoryTerm)) (k : Nat) : BM Nat := do
  let orders := (← get).actionOrders
  if orders.isEmpty then return k
  let some order := orders.lookup (ref, fs.map (·.name)) | return k
  let some i := order[k]? | bfail s!"action index {k} outside the matched rule"
  return i

/-- The case of a node that Tamarin inserts by the rule instance `r`: the rule of `dgRules T`
    that the instance renames; or, for a rule with several variants (Tamarin's instance has
    variables in place of the subterms that the equations can rewrite, and the variants as a
    pending disjunction), the instance as a pattern with the variants it gives. Also the
    rule or pattern and the names of its variables. -/
def ruleCaseOf (T : Theory) (r : TRule) (idx : Nat) (id : TimepointVar) :
    BM (RuleCase × NRule) := do
  let rs := (← read).tabs.rs
  let ref0 ← if r.kind == "proto" then pure (protoOrigin rs r) else ruleRefOf r
  -- (the checker's origins that Tamarin's may be: its own first, then for a destruction rule
  -- the others of its function symbols, `RuleRef.mayBe`)
  let refs : List RuleRef := match ref0 with
    | .destr _ => ref0 :: ((rs.map (·.ref)).eraseDups.filter fun x => x != ref0 && x.mayBe ref0)
    | _ => [ref0]
  let facts (x : NRule) := x.rule.premises ++ x.rule.actions ++ x.rule.conclusions
  let mut actions := r.actions
  if let .proto _ := ref0 then
    let theirs := r.actions.map (·.name)
    unless rs.any (fun nr => nr.ref == ref0 && nr.rule.actions.map (·.name) == theirs) do
      let some (ours, order, aligned) := rs.findSome? fun nr => do
          guard (nr.ref == ref0)
          let ours := nr.rule.actions.map (·.name)
          let order ← actionOrder ours theirs
          if ours.length == theirs.length then
            return (ours, order, ((r.actions.zip order).mergeSort (fun a b => a.2 ≤ b.2)).map (·.1))
          -- A reader-generated action can be absent from the export. Recover
          -- the complete action list only under a renaming fixed by the
          -- exported facts. All subsequent checks use the full rule.
          let seen ← order.mapM fun k => nr.rule.actions[k]?
          let ρ ← matchFacts (acOf T) (nr.rule.premises ++ seen ++ nr.rule.conclusions)
            (r.premises ++ r.actions ++ r.conclusions)
          guard (nr.vars.all fun x => (ρ.lookup x).isSome)
          return (ours, order, nr.rule.actions.map (Semantics.Fact.substF (renM ρ)))
        | bfail s!"different actions for {r.name}"
      actions := aligned
      if ((← get).actionOrders.lookup (ref0, ours)).isNone then
        modify fun s => { s with actionOrders := ((ref0, ours), order) :: s.actionOrders }
  let a : NRule := ⟨ref0, ⟨r.name, r.premises, actions, r.conclusions⟩⟩
  -- (a theory run with the variants of its rules, `Theory.withRules`, has several rules of
  -- one name: the first of its origin whose facts the instance renames)
  -- a destruction rule of Tamarin's Diffie-Hellman table is the one of its row (the export's
  -- `row`; the table's constructions are `ndRules`' own, `NDSpec.dh`)
  let ofRow (nr : NRule) : Bool := match r.row, nr.ref with
    | none, _ | _, .proto _ | _, .fresh | _, .coerce | _, .pubConstr | _, .natConstr | _, .freshConstr | _, .isend
    | _, .irecv | _, .constr _ => true
    | some k, .destr _ => match DH.dhTable[k]? with
      | some d => d.rule.name == nr.rule.name && d.rule.premises == nr.rule.premises &&
          d.rule.actions == nr.rule.actions && d.rule.conclusions == nr.rule.conclusions
      | none => false
  match refs.findSome? fun ref => rs.zipIdx.findSome? fun (nr, i) => if nr.ref != ref || !ofRow nr then none else
      (matchFacts (acOf T) (facts nr) (facts a)).map fun ren => (i, nr, ren.reverse) with
  | some (ri, nr, ren) => pure ({ rule := ri, idx, node := id, ren }, nr)
  | none =>
    -- (the pattern has the origin of the rules it stands for)
    let patternOf (ref : RuleRef) : Option (NRule × List (Nat × Subst)) :=
      let a : NRule := { a with ref }
      let cands := rs.zipIdx.filter fun (v, _) => v.ref == ref && ofRow v
      let membersOf (a : NRule) : List (Nat × Subst) :=
        -- Pairings can face different ways in different variants of the
        -- same rule. Try the commutative match on each missed variant.
        cands.filterMap fun (v, i) => do
          let τ ← matchFactsS [] (facts a) (facts v) <|> do
            guard T.sig.bp
            pure (← arrangeFacts (acOf T) (facts a) (facts v)).1
          let member := (i, τ.reverse)
          guard (memberOk T rs a member)
          pure member
      -- otherwise the instance as a pattern whose products are ordered as those of the first
      -- variant that it matches so (`arrangeT`), so that the variants are its instances
      let (a, members) : NRule × List (Nat × Subst) := match membersOf a with
        | [] => match cands.findSome? (fun (v, _) => (arrangeFacts (acOf T) (facts a) (facts v)).map (·.2)) with
          | some fs =>
            let (np, na) := (a.rule.premises.length, a.rule.actions.length)
            let a' : NRule := ⟨a.ref, ⟨a.rule.name, fs.take np, (fs.drop np).take na, fs.drop (np + na)⟩⟩
            (a', membersOf a')
          | none => (a, [])
        | ms => (a, ms)
      if members.isEmpty then none else some (a, members)
    match refs.findSome? patternOf with
    | none =>
      let n := (rs.filter fun v => refs.contains v.ref).length
      bfail s!"no rule {r.name} ({r.kind}) of the theory has the instance's facts ({n} rules of its origin): {(reprStr (facts a)).take 4000}"
    | some (_, []) => bfail "a pattern without members"
    | some (a, members@((ri, _) :: _)) =>
      let ren := a.vars.eraseDups.map (fun x => (x, x))
      let n ← nextNum
      pure ({ rule := ri, idx, node := id, ren, abs := some (a, members), disj := n }, a)

/-- The key of a variable in the correspondence: its name and sort (`node` for a node). -/
def keyOf (v : Var) : String := v.name ++ ":" ++ sortStr v.sort
def keyNode (i : TimepointVar) : String := i.name ++ ":node"

/-- The image after a step of the checker's that substitutes `σ` and renames nodes by `ρ`. -/
def Img.sub (σ : Subst) (ρ : List (TimepointVar × TimepointVar)) : Img → Img
  | .t x => .t (x.substF σ.app)
  | .n i => .n ((ρ.lookup i).getD i)

/-- The key of an image that is a variable. -/
def Img.key : Img → Option String
  | .t (.var v) => some (keyOf v)
  | .n i => some (keyNode i)
  | _ => none

/-! ## Applying steps -/

/-- An earlier goal can still name a message variable that unification has
    eliminated. Require a unique instance among the current action atoms at
    the same timepoint. Variables still present in the system are fixed.
    The checker takes the actual atom and checks all cases of its step. -/
def actionInstance? (Γ : System) (i : TimepointVar) (fa : Semantics.Fact TheoryTerm) :
    Option (Semantics.Fact TheoryTerm) := do
  let candidates : List (Semantics.Fact TheoryTerm) := Γ.formulas.filterMap fun g => do
    let .ato (.action fb j) := g | none
    guard (i == j && fa.persistent == fb.persistent)
    let σ ← matchFactsS [] [fa] [fb]
    guard (σ.all fun (x, t) => t == .var x || (x.sort == .msg && !Γ.varsM.contains x))
    pure fb
  let [fb] := candidates.eraseDups | none
  pure fb

/-- The action fact of a goal as the system has it: Tamarin prints the arguments of an AC
    symbol in its own order, and the checker's step takes the atom of the system. -/
def goalAction (T : Theory) (Γ : System) (rd : Rd) (goal : Json) : BM (Semantics.Fact TheoryTerm) := do
  let fa ← decFactW rd (← jget goal "fact") true
  let i ← decNodeW rd (← jget goal "at")
  if GF.ato (.action fa i) ∈ Γ.formulas then pure fa else
    let some fb := Γ.formulas.findSome? (fun g => match g with
      | .ato (.action fb j) => if j == i && Fact.eqv (sigSyms T.sig) fa fb then some fb else none
      | _ => none) <|> actionInstance? Γ i fa | bfail s!"the goal's action {reprStr fa} at {i} is no atom of the system, whose actions at {i} are {(reprStr (Γ.formulas.filterMap fun g => match g with | .ato (.action fb j) => if j == i then some fb else none | _ => none)).take 2000}; its pending disjunctions on their variables {(reprStr (Γ.disjs.filter fun D => D.alts.any fun A => A.any fun (l, _) => match l with | .var x => (Γ.formulas.any fun g => match g with | .ato (.action fb j) => j == i && fb.args.any (·.vars.contains x) | _ => false) | _ => false)).take 2500}"
    pure fb

/-- The checker's step on `Γ`: its systems; a step that does not apply is an error naming it. -/
def applyStep (T : Theory) (Γ : System) (s : Step) : BM (List System) := do
  match s.applyU (← read).U T (← read).tabs [] Γ with
  | some Γs => pure Γs
  | none => bfail s!"the checker's step does not apply: {(reprStr s).take 2000}"

/-- An applicable step with at most one case. An empty list closes the branch. -/
private def singleCase (s : Step) (cases : List System) : BM (Option System) :=
  match cases with
  | [] => pure none
  | [Γ'] => pure (some Γ')
  | Γs => bfail s!"the checker's step has {Γs.length} cases where Tamarin's has one: {(reprStr s).take 300}"

def applyOpt (T : Theory) (Γ : System) (s : Step) : BM (Option System) := do
  singleCase s (← applyStep T Γ s)

/-- The checker's step of one case: its system. -/
def applyOne (T : Theory) (Γ : System) (s : Step) : BM System := do
  let some Γ' ← applyOpt T Γ s | bfail s!"the checker's step closes the branch, Tamarin's does not: {(reprStr s).take 300}"
  pure Γ'

/-- Continue from the result of a step, including one selected by trying it. -/
private def afterStep {α} (s : Step) (cases : List System) (k : System → BM (CertTree LStep α)) :
    BM (CertTree LStep α) := do
  match ← singleCase s cases with
  | none => pure (.step (.base s) [])
  | some Γ' => pure (.step (.base s) [← k Γ'])

def stepThen {α} (T : Theory) (Γ : System) (s : Step) (k : System → BM (CertTree LStep α)) :
    BM (CertTree LStep α) := do
  afterStep s (← applyStep T Γ s) k

/-- A step of the step case of an induction (`LStep`, named `what` in errors) of at most one
    case, and the tree `k` of its system. -/
def lstepThen {α} (T : Theory) (Γ : System) (s : LStep) (what : String)
    (k : System → BM (CertTree LStep α)) : BM (CertTree LStep α) := do
  match s.applyU (← read).U T (← read).tabs [] Γ with
  | some [] => pure (.step s [])
  | some [Γ'] => pure (.step s [← k Γ'])
  | some Γs => bfail s!"the step case's step {what} has {Γs.length} cases where Tamarin's has one"
  | none => bfail s!"the step case's step {what} does not apply"

/-! ## Proof trees -/

structure TNode where
  /-- The name of the case of the parent's step that the node continues. -/
  name : String := ""
  method : String
  /-- The goal of a solve step. -/
  goal : Option Json := none
  /-- The source that Tamarin solves the goal with, if it does. -/
  srcId : Option Nat := none
  log : List Json
  cases : List (String × TNode)
  /-- The branches of this node's proof step that Tamarin pruned: the entry (without its
      log) and the log. -/
  pruned : List (Json × List Json) := []
  /-- The entries of the export's `prunedOther` of the applications of the node's step
      (indices). -/
  prunedOther : List Nat := []
  /-- The node solves a premise goal of a rule instance that a merge of nodes removed
      (`staleGoal`). -/
  stale : Option Json := none
  /-- Debug: Tamarin's system at the node (`--cert-snapshots`). -/
  system : Option Json := none
  deriving Inhabited

/-- The builder's event that ends the log of a branch that Tamarin closes by a contradiction
    (a proof leaf, or a `pruned` entry with `why` = `"system"`): its `method`, `witness` and
    `unsupported`, renamed with the log's other events. -/
def contraEvent (j : Json) : Json :=
  Json.mkObj [("ev", toJson "contradiction"), ("method", (j.getObjVal? "method").toOption.getD .null),
    ("witness", (j.getObjVal? "witness").toOption.getD .null),
    ("unsupported", (j.getObjVal? "unsupported").toOption.getD .null)]

/-- The builder's event that ends the log of a branch that Tamarin drops because two edges
    clash on an index (`why` = `"edgeIndex"`): the entry's `witness`, the two edges. -/
def clashEvent (j : Json) : Json :=
  Json.mkObj [("ev", toJson "edgeClash"), ("witness", (j.getObjVal? "witness").toOption.getD .null)]

/-- Tamarin can eliminate a variable the checker keeps. Remove its renaming
    before following the log in the checker's names. -/
def dropEliminated (log : List Json) : List Json :=
  log.map fun e => Id.run do
    if evName e != "rename" then return e
    let .ok (.arr xs) := e.getObjVal? "eliminated" | return e
    if xs.isEmpty then return e
    let .ok (.arr ps) := e.getObjVal? "map" | return e
    let eliminated := Std.HashSet.ofArray xs
    return e.setObjVal! "map" (.arr (ps.filter fun
      | .arr #[a, _] => !eliminated.contains a
      | _ => true))

/-- A `pruned` entry: the entry, and its log, which ends with the builder's event for the
    contradiction (`contraEvent`) or the clash of edges (`clashEvent`) that the entry
    records. -/
def decPruned (j : Json) : BM (Json × List Json) := do
  let why ← jstr j "why"
  let log := dropEliminated (← jarrK j "log")
  pure (j.setObjVal! "log" .null, match why with
    | "system" => log ++ [contraEvent j]
    | "edgeIndex" => log ++ [clashEvent j]
    | _ => log)

partial def decTNode (j : Json) : BM TNode := do
  let cases ← (← jarrK j "cases").mapM fun c => do
    let name ← jstr c "name"
    pure (name, { (← decTNode (← jget c "proof")) with name })
  let pruned ← (← jarrK j "pruned").mapM decPruned
  let goal := match ← jget j "goal" with
    | .null => none
    | g => some g
  let method ← jstr j "method"
  -- (a leaf's contradiction ends its log)
  let log := (← jarrK j "log") ++ (if method.startsWith "contradiction" then [contraEvent j] else [])
  pure { method, goal, srcId := (j.getObjValAs? Nat "srcId").toOption,
         log := dropEliminated log, cases, pruned,
         stale := (j.getObjVal? "staleGoal").toOption.filter (!·.isNull),
         system := (j.getObjVal? "system").toOption,
         prunedOther := (j.getObjValAs? (List Nat) "prunedOther").toOption.getD [] }

/-- How a branch continues after its log: a proof node, Tamarin pruned it (why, and the
    entry: for `redundant` its `keep`, source case and `renaming`), or it is case `k` of a source,
    which ends there (`buildSource`). -/
inductive Cont where
  | node (n : TNode)
  | pruned (why : String) (entry : Json := .null)
  | caseEnd (k : Nat) (system : Option Json := none)
  deriving Inhabited

/-- The branch of a `pruned` entry (`decPruned`). -/
def Cont.ofPruned (x : Json) : Cont := .pruned ((x.getObjValAs? String "why").toOption.getD "?") x

/-- A branch at a unification (`fork`): the names of Tamarin's variables that a source's
    application declares (`applySrc`), the events before Tamarin's record of the unification,
    the record (`eqs`; none without one), the events after it, and how the branch goes on. -/
structure UBr where
  decl : Option (List (String × Img)) := none
  pre : List Json
  ev : Option Json
  post : List Json
  cont : Cont

def UBr.log (b : UBr) : List Json := b.pre ++ b.ev.toList ++ b.post

/-- The branch `before ++ log` at the unification at the head of `log`: its `eqs` event, after
    what the attacker must know first (a rule with `In` premises) and the store's listing of
    its pending disjunctions (`eqDisj`, written before an `eqs` when the store changed, e.g.
    after the `rename` of a source's application). The unification's own disjunction
    (`armDisj`) is new, so a listing before it is replayed after the checker's step, with the
    rest of `pre`. -/
def UBr.at (log : List Json) (cont : Cont) (before : List Json := []) : UBr :=
  let pre := log.takeWhile (fun e => evName e ∈ ["requiresKU", "less", "edges", "eqDisj"])
  match log.drop pre.length with
  | e :: post => if evName e == "eqs" then { pre := before ++ pre, ev := some e, post, cont }
      else { pre := before ++ log, ev := none, post := [], cont }
  | [] => { pre := before ++ log, ev := none, post := [], cont }

/-- A merge can solve the message equations of the two nodes before
    recording their timepoint equality. A timepoint-only substitution
    leaves unification of the rule instances to `nodeMerge`. -/
def mergeUnifies (x : Json) : Bool :=
  -- A selected unifier can itself refute a pending disjunction.
  evName x == "eqs" && !jhas x "later" && (!jhas x "dead" || jhas x "k") &&
    (jhas x "armDisj" || ((x.getObjValAs? (List Json) "free").toOption.getD []).any
      (fun b => (b.getObjVal? "v").toOption.any (!isNodeVar ·)))

/-! ## Tamarin's pending disjunctions in the checker's system

Every disjunction of Tamarin's equation store is announced with its id when the store gets
it (`node` with `variantsId`, `eqs` with `later` or `armDisj`, `split` with `armDisj`,
`disjImport`); the builder keeps, along each branch, what each one is in the checker's
system, and the `eqSimp`, `eqDisj` and `split` events that name it act on that. -/

/-- What a disjunction of Tamarin's store is in the checker's system. -/
inductive DRef where
  /-- The checker's pending disjunction with this number. -/
  | pending (id : Nat)
  /-- None: the checker's step applied it (the alternative of a fork or a split, a node
      whose rule is the variant). -/
  | applied
  deriving BEq, Inhabited, Repr

/-- A disjunction of Tamarin's store: its id, what it is in the checker's system, for each
    of Tamarin's alternatives (in the order of Tamarin's last listing of it: an `eqDisj`
    snapshot gives each alternative's place in the one before, `from`) the indices it can
    have in the checker's disjunction. Initially one per position. After `apply`, positions
    with the same origin share a group until a selection gives their bindings. A restriction
    of the checker to other alternatives can leave a position with no candidates. -/
structure DEntry where
  tid : Nat
  ref : DRef
  alts : List (List Nat) := []
  deriving Inhabited

/-! ## Trees with open leaves -/

/-- An open leaf of the derivation of a source: the cases of Tamarin's that end in its
    system, each with the checker's terms for the variables of the case's log (by the key
    of the variable, `Json.compress`), and Tamarin's disjunctions at the end of their logs. -/
structure Leaf where
  /-- The open system reached by replay. Only the builder uses this value.
      The checker derives the source again from the steps in the certificate. -/
  system : System
  cases : List Nat
  /-- All case ids at this leaf share the same correspondence. -/
  names : Std.HashMap String Img := {}
  /-- Source applications rename the same domain repeatedly. -/
  domain : Thunk (List Var × List TimepointVar) :=
    Thunk.mk fun _ => (system.varsM.eraseDups, system.varsT.eraseDups)
  disjs : List DEntry := []
  /-- This leaf still needs a checked induction on the source goal. -/
  cut : Bool := false

/-- A tree of steps as the builder makes it: with open leaves in the derivation of a source,
    without in the tree of a lemma. Its steps are those of the step case of an induction
    (`LStep`), of which a step of the checker is one (`LStep.base`); outside the step case only
    those occur. -/
abbrev BTree := CertTree LStep Leaf

instance : Coe Step LStep := ⟨.base⟩

instance : Inhabited (CertTree Step Unit) := ⟨.leaf ()⟩

/-- Attach a sequence of single-successor steps in replay order. -/
private def prependSteps (steps : Array Step) (tail : BTree) : BTree :=
  steps.foldr (fun s child => .step (.base s) [child]) tail

partial def BTree.leaves : BTree → List Leaf
  | .leaf l => [l]
  | .step _ cs => cs.flatMap BTree.leaves

/-- The tree of a source's derivation, whose steps are the checker's. -/
partial def BTree.open : BTree → Option (CertTree Step Unit)
  | .leaf _ => some (.leaf ())
  | .step (.base s) cs => (cs.mapM BTree.open).map (.step s)
  | .step _ _ => none

/-- The certificate of the step case of an induction, if the tree has no open leaf. -/
partial def BTree.closedL : BTree → Option LCert
  | .leaf _ => none
  | .step s cs => (cs.mapM BTree.closedL).map (.step s)

/-- The certificate of the checker's steps, if it has only those (no step of the step case of
    an induction). -/
partial def LCert.toCert : LCert → Option Cert
  | .step (.base s) cs => (cs.mapM LCert.toCert).map (.step s)
  | _ => none

/-- A source of the table as the builder uses it. A source for a premise goal is derived once
    and applies to a premise of any index. -/
structure SrcEntry where
  /-- Tamarin's number of the source. -/
  id : Nat
  /-- Its place in the table. -/
  idx : Nat
  src : Source
  /-- The open leaves, in the order of the cases of `src`. -/
  leaves : List Leaf

def Cont.key : Cont → String
  | .node n => "node:" ++ n.method ++ ":" ++ toString n.log.length
  | .pruned w _ => "pruned:" ++ w
  | .caseEnd k _ => s!"caseEnd:{k}"

/-! ## Substitutions of events -/

/-- The distinct variables of a list, in the order of their first occurrence. -/
def dedupVarsJ (l : List Json) : List Json :=
  (l.foldl (fun (acc : List Json × Std.HashSet String) v =>
    match varKeyJ v with
    | some k => if acc.2.contains k then acc else (v :: acc.1, acc.2.insert k)
    | none => if acc.1.contains v then acc else (v :: acc.1, acc.2)) ([], {})).1.reverse

/-- The pairs of a renaming. -/
def decRenaming (j : Json) : BM (List (Json × Json)) := do
  (← jarr j).mapM fun p => do
    match ← jarr p with
    | [a, b] => pure (a, b)
    | _ => bfail "malformed renaming"

/-- All variables (JSON objects with a name, an index and a sort) in a JSON value. -/
partial def varsJson (j : Json) : List Json :=
  match j with
  | .obj kvs =>
    if jhas j "n" && jhas j "i" && jhas j "s" then [j]
    else kvs.foldl (fun acc _ x => acc ++ varsJson x) []
  | .arr xs => xs.toList.flatMap varsJson
  | _ => []

/-! ## The correspondence of names

Along a branch, `Corr` maps Tamarin's variables (by `varKeyJ`) to the checker's terms and
nodes (`Img`): Tamarin's logs stay as recorded, and a handler decodes the fields of its event
that are in the system's names through the map at the event (`Corr.rd`; the others, in names
of the record's own, by the plain decoders). It holds every variable of Tamarin's system:
those of the goal of a source's derivation, and from there on those that events introduce
(`new`) or rename. A name it does not hold is an error. The checker's steps update it
(`Corr.comp`). -/

structure Corr where
  m : Std.HashMap String Img := {}
  /-- The names that the application of a source's case gives the variables its events
      introduce (its `inst`). -/
  decl : Std.HashMap String Img := {}
  /-- The event last taken (for error messages). -/
  ev : String := ""

/-- The message of names the map does not hold. -/
def missMsg (what : String) (x : Json) : String :=
  s!"{what} uses a variable the correspondence does not hold: {x.compress}"

/-- The image of Tamarin's variable `x` (strict: a name the map does not hold is an error). -/
def Corr.img (c : Corr) (what : String) (x : Json) : BM Img := do
  match (varKeyJ x).bind (c.m[·]?) with
  | some t => pure t
  | none =>
    -- (the map's names of the same base name, for diagnosis)
    let base := (x.getObjValAs? String "n").toOption.getD ""
    let near := c.m.toList.filter (fun (k, _) => k.startsWith (base ++ ".")) |>.map (·.1)
    bfail s!"{missMsg what x} (the map has {near.take 12} of its name, last event {c.ev})"

/-- The image of Tamarin's message variable `x` (a variable of its unifier, decoded). -/
def Corr.imgV (c : Corr) (what : String) (x : Var) : BM TheoryTerm := do
  match c.m[keyOf x]? with
  | some (.t t) => pure t
  | some (.n _) => bfail s!"{what}: {x.name} is a node of the checker's"
  | none => bfail s!"{what} uses a variable the correspondence does not hold: {x.name}"

/-- Tamarin's term `t` (in its names, decoded) in the checker's names. -/
def Corr.termOf (c : Corr) (what : String) (t : TheoryTerm) : BM TheoryTerm := do
  let ims : Subst ← t.vars.eraseDups.mapM fun v => do pure (v, ← c.imgV what v)
  pure (t.substF ims.app)

/-- The checker's step substitutes `σ` and renames nodes by `ρ`: Tamarin's variables stand
    for the images. -/
def Corr.comp (c : Corr) (σ : Subst) (ρ : List (TimepointVar × TimepointVar) := []) : Corr :=
  if σ.isEmpty && ρ.isEmpty then c else
  { c with m := c.m.fold (fun acc k v => acc.insert k (v.sub σ ρ)) c.m,
           decl := c.decl.fold (fun acc k v => acc.insert k (v.sub σ ρ)) c.decl }

/-- The variables an event introduces (`new`): from it on, a name there is a new variable of
    Tamarin's. -/
def newsOf (e : Json) : List Json :=
  match e.getObjVal? "new" with
  | .ok (.arr xs) => xs.toList
  | _ => []

/-- The keys of the variables of a field of an event. -/
def newsOfKey (e : Json) (field : String) : List String :=
  match e.getObjVal? field with
  | .ok (.arr xs) => xs.toList.filterMap varKeyJ
  | _ => []

/-- Tamarin's variable under a name that the checker does not use (`used`): its own, or its own
    marked. -/
def freshJ (used : String → Bool) (x : Json) : Json :=
  let n := (x.getObjValAs? String "n").toOption.getD ""
  let i := (x.getObjValAs? Nat "i").toOption.getD 0
  let rec go : Nat → String → String
    | 0, n => n
    | k + 1, n => if used (varName n i) then go k (n ++ "′") else n
  x.setObjVal! "n" (toJson (go 32 n))

/-- Names avoided by a fresh variable. A source application already has
    the distinct variables of the starting system for its freshness checks. -/
def usedNames (Γ : System) (ms : List Var := Γ.varsM) (ts : List TimepointVar := Γ.varsT) :
    Std.HashSet String :=
  let names := ms.foldl (fun (s : Std.HashSet String) x => s.insert x.name) {}
  let names := ts.foldl (fun s t => s.insert t.name) names
  Γ.formulas.foldl (fun s g =>
    let f := g.toFormula
    let s := f.binders.foldl (fun s x => s.insert x.name) s
    f.tbinders.foldl (fun s t => s.insert t.name) s) names

/-- Extend the system names with the current correspondence only when
    an event introduces an undeclared variable. -/
def Corr.occupied (c : Corr) (Γ : System)
    (base : Thunk (Std.HashSet String) := Thunk.mk fun _ => usedNames Γ) : Thunk (Std.HashSet String) :=
  Thunk.mk fun _ => c.m.fold (fun acc _ t => match t with
    | .t (.var v) => acc.insert v.name
    | .n i => acc.insert i.name
    | _ => acc) base.get

/-- Use a variable's declared image or a name fresh for the system and map. -/
def Corr.intro (c : Corr) (used : Thunk (Std.HashSet String)) (xs : List Json) : BM Corr := do
  xs.foldlM (fun c x => match varKeyJ x with
    | some k => do pure { c with m := c.m.insert k (← match c.decl[k]? with
      | some t => pure t
      | none => imgOfVar (freshJ used.get.contains x)) }
    | none => pure c) c

/-- The map at an event (before any step of its): with the variables it introduces. -/
def Corr.take0 (c : Corr) (used : Thunk (Std.HashSet String)) (e : Json) : BM Corr := do
  let c ← c.intro used (newsOf e)
  let c := { c with ev := evName e }
  if c.ev == "restrict" then
    -- (the variables that it drops are no longer the system's)
    return (newsOfKey e "dropped").foldl (fun (c : Corr) k => { c with m := c.m.erase k }) c
  if c.ev != "rename" then return c
  -- the renaming at the end of a proof step renames every variable of the system: the new
  -- names are what the old ones are
  let m ← (← decRenaming (← jget e "map")).foldlM (fun (m : Std.HashMap String Img) (a, b) =>
    match varKeyJ b with
    | some k => do pure (m.insert k (← c.img "a rename" a))
    | none => pure m) {}
  pure { m, ev := c.ev }

/-- The map at an event (`take0`); in the step case of an induction (the map holds the last
    node, `lastKey`), the last node is the checker's variable of the interface. -/
def Corr.take (c : Corr) (Γ : System) (e : Json)
    (used : Thunk (Std.HashSet String) := c.occupied Γ) : BM Corr := do
  let c' ← c.take0 used e
  if !c.m.contains lastKey then return c'
  match Γ.iface.tps with
  | [l] => pure { c' with m := c'.m.insert lastKey (.n l) }
  | tps => bfail s!"the step case's system has the interface {tps}, not one last node"

/-- Tamarin's variables through the correspondence (`rd`) in the decoders of the fields of an
    event that are in the system's names. -/
def Corr.rd (c : Corr) : Rd := c.img s!"the event `{c.ev}`"
/-- `rd`, a variable the map does not hold being a new one of the record's own. -/
def Corr.rdL (c : Corr) : Rd := fun x => match (varKeyJ x).bind (c.m[·]?) with
  | some t => pure t
  | none => imgOfVar x
def Corr.term (c : Corr) := decTermW c.rd
def Corr.fact (c : Corr) (j : Json) (act : Bool := false) := decFactW c.rd j act
def Corr.node (c : Corr) := decNodeW c.rd
def Corr.time (c : Corr) := decTimeW c.rd
def Corr.pos (c : Corr) := decPosW c.rd
def Corr.ng (c : Corr) (ac : List String) (j : Json) : BM NG := do
  let g ← decNG c.rd ac j
  pure (if c.m.contains lastKey then g.dedup else g)
/-- The checker's formula as `Corr.ng` reads Tamarin's: in the step case of an induction,
    without repeated members (`NG.dedup`). -/
def Corr.ngD (c : Corr) (g : NG) : NG := if c.m.contains lastKey then g.dedup else g
/-- The binder order in the exported clause. For an embedded restriction the reader
    quantifies the timepoint last, Tamarin among the messages. Use its position in
    the sole guard, checking the whole clause in that order. -/
def Corr.clauseOrder (c : Corr) (ac : List String) (ng : NG) (g : GF) : Option (List QVar) := do
  if c.ngD (ngOf ac [] g) == ng then
    return match g with | .guarded _ xs _ _ => xs | _ => []
  let .guarded .all xs [.action fa i] body := g | none
  let .grd true n [.action name _ (.bv k)] _ := ng | none
  guard (name == fa.name && k < n && n == xs.length && xs.contains (.time i))
  let ys := (xs.erase (.time i)).insertIdx (n - 1 - k) (.time i)
  guard (c.ngD (ngOf ac [] (.guarded .all ys [.action fa i] body)) == ng)
  return ys

def Corr.formula (c : Corr) (ac : List String) (Γ : System) (j : Json) : BM GF :=
  findFormula c.rd ac Γ j (c.m.contains lastKey)
/-- Bindings of the system's variables: to terms in its names (`binds`); to terms with new
    variables of a unifier's (`unifier`); an alternative of a disjunction (`listing`, Tamarin's
    substitution with variables of its own in its range: a bound variable whose image is no
    variable stays). -/
def Corr.binds (c : Corr) := decBindingsW c.rd c.rd
def Corr.unifier (c : Corr) := decBindingsW c.rd c.rdL
def Corr.listing (c : Corr) := decBindingsW (fun v => do
  match ← c.rd v with
  | .t (.var x) => pure (.t (.var x))
  | .t _ => imgOfVar v
  | i => pure i) imgOfVar
def Corr.var (c : Corr) := decVarW c.rd

/-- The names of Tamarin's variables in the events of a source's application. -/
def Corr.declare (c : Corr) (ps : List (String × Img)) : Corr :=
  ps.foldl (fun c (k, t) => { c with m := c.m.insert k t, decl := c.decl.insert k t }) c

/-- The map after the end of a source's application (`appEnd` with the application's `inst`
    pairs `back`): the map outside it (`out`), and the case's variables under the names that
    `inst` gives them. -/
def Corr.appEnd (c out : Corr) (back : List Json) : Corr :=
  back.foldl (fun co p => match p with
    | .arr #[b, f] => match varKeyJ f, varKeyJ b with
      | some kf, some kb => match c.m[kb]? with
        | some t => { co with m := co.m.insert kf t }
        | none => co
      | _, _ => co
    | _ => co) out

/-- The map at an event, after the events `pre` before it (which take no step yet). -/
def Corr.after (c : Corr) (Γ : System) (pre : List Json) : BM Corr :=
  pre.foldlM (fun c e => c.take Γ e) c

/-! ## Replaying logs -/

/-- A decision of a proof step: how a goal was solved. -/
inductive Decision where
  /-- A new node by a rule, unified through an action, a conclusion, or a chain. -/
  | node (kind : String) (rule : TRule) (id : String) (idx : Nat) (prem : Option NodePos) (ev : Json)
  | disj (i : Nat)
  | chainDirect
  | actAt (idx : Nat)
  /-- A case of a chain through a multiset union: the component `k` (`chainUnion`). -/
  | union (k : Nat) (ev : Json)
  deriving Inhabited

def Decision.key : Decision → String
  | .node k r _ i _ _ => s!"{k}/{r.kind}/{r.name}{(r.row.map (s!"#{·}")).getD ""}/{i}"
  | .disj i => s!"disj/{i}"
  | .chainDirect => "chainDirect"
  | .actAt i => s!"actAt/{i}"
  | .union k _ => s!"union/{k}"

/-- The events of the node's own premises, which Tamarin handles when it inserts a node. -/
def isNodeEvent (e : Json) : Bool :=
  evName e ∈ ["exploitIn", "exploitFr", "exploitKU", "requiresKU", "less", "eqs", "subst", "eqDisj", "eqSimp"]

/-- Decomposing a destruction equation can reverse the outer arguments
    after argument zero. If KD came from a later argument, the first KU
    stays fixed. Siblings deeper along the path keep their order. Prefer
    the given order and only change it for a match of the whole rule.
    A segment reversal is its own inverse on KU premise indices. -/
def alignDestructor (T : Theory) (r : TRule) (node : Json) (deferred : List Json) :
    BM (TRule × List Json) := do
  if !r.kind.startsWith "destr:" || r.row.isSome || r.premises.length < 3 ||
      r.premises.head?.map (·.name) != some "KD" ||
      !r.premises.tail.all (·.name == "KU") then return (r, deferred)
  let ref ← ruleRefOf r
  let candidates := (← read).tabs.rs.filter (·.ref.mayBe ref)
  let fits (ps : List (Semantics.Fact TheoryTerm)) := candidates.any fun nr =>
    (matchFacts (acOf T) (nr.rule.premises ++ nr.rule.actions ++ nr.rule.conclusions)
      (ps ++ r.actions ++ r.conclusions)).isSome
  if fits r.premises then return (r, deferred)
  let reversePart {α : Type} (start stop : Nat) (xs : List α) :=
    xs.take start ++ ((xs.take stop).drop start).reverse ++ xs.drop stop
  let n := r.premises.length
  let found := [2, 1].findSome? fun start =>
    (List.range (n - start - 1)).findSome? fun suffix =>
      let ps := reversePart start (n - suffix) r.premises
      if fits ps then some (ps, reversePart start (n - suffix) (List.range n)) else none
  let some (ps, order) := found | return (r, deferred)
  let deferred ← deferred.mapM fun e => do
    if evName e != "exploitKU" || (e.getObjVal? "id").toOption != some node then return e
    let k ← jnat e "prem"
    let some v := order[k]? | bfail s!"KU premise {k} outside {r.name}"
    return e.setObjVal! "prem" (toJson v)
  pure ({ r with premises := ps }, deferred)

/-- Tamarin's cached `c_pmult` takes the point before the scalar. The
    checker's generic constructor takes arguments in term order. Swap the
    KU premise indices on this node exactly when the rule uses the reverse
    order. The resulting rule still has to match the checker's whole rule. -/
def alignScale (T : Theory) (r : TRule) (node : Json) (deferred : List Json) :
    BM (TRule × List Json) := do
  if !T.sig.bp || r.kind != "constr:pmult" then return (r, deferred)
  let [⟨"KU", true, [p]⟩, ⟨"KU", true, [s]⟩] := r.premises | return (r, deferred)
  let [⟨"KU", true, [.app "pmult" [x, y]]⟩] := r.conclusions | return (r, deferred)
  if x != s || y != p || x == y then return (r, deferred)
  let deferred ← deferred.mapM fun e => do
    if evName e != "exploitKU" || (e.getObjVal? "id").toOption != some node then return e
    let k ← jnat e "prem"
    if k > 1 then bfail s!"KU premise {k} outside c_pmult"
    return e.setObjVal! "prem" (toJson (1 - k))
  return ({ r with premises := r.premises.reverse }, deferred)

/-- Parse the decision at the head of a log: the decision, the events to replay right
    after the step (the node's premises), and the rest. -/
def parseDecision (T : Theory) (c : Corr) (Γ : System) (used : Thunk (Std.HashSet String))
    (log : List Json) : BM (Decision × List Json × List Json) := do
  match log with
  | e :: rest =>
    -- (the node's instance and the decision's places are read through the map at the node's
    -- event, which introduces the node's variables)
    let c ← c.take Γ e used
    match c.ev with
    | "disjCase" => pure (.disj (← jnat e "i"), [], rest)
    | "chainDirect" => pure (.chainDirect, [], rest)
    | "actAtCase" => pure (.actAt (← jnat e "act"), [], rest)
    | "chainUnion" => pure (.union (← jnat e "k") e, [], rest)
    | "node" =>
      let r ← decRuleW c.rd (← jget e "inst")
      -- (the row of a rule of the Diffie-Hellman table is on the node's `rule`)
      let r := if r.row.isSome then r else
        { r with row := (e.getObjVal? "rule").toOption.bind (·.getObjValAs? Nat "row" |>.toOption) }
      let node ← jget e "id"
      let id ← c.node node
      let deferred := rest.takeWhile isNodeEvent
      let after := rest.drop deferred.length
      let (r, deferred) ← alignScale T r node deferred
      match after with
      | d :: rest' =>
        match evName d with
        | "actCase" => pure (.node "act" r id (← jnat d "act") none e, deferred, rest')
        | "premCase" =>
          let p ← c.pos (← jget d "c")
          pure (.node "prem" r id p.2 (some (← c.pos (← jget d "p"))) e, deferred, rest')
        | "chainExt" =>
          -- (the chain continues into the destructor's first premise, the one its candidate
          -- names: `prem` 0)
          let (r, deferred) ← alignDestructor T r node deferred
          pure (.node "chainExt" r id 0 none e, deferred, rest')
        | other => bfail s!"node without a decision: {other}"
      | [] => bfail "node at the end of a log"
    | other => bfail s!"no decision at a branching point: {other}"
  | [] => bfail "empty log at a branching point"

/-- Group items by key, keeping the order of first occurrence. -/
def groupBy {α κ : Type} [BEq κ] (key : α → κ) (xs : List α) : List (κ × List α) :=
  -- Accumulate each group backwards. Appending every branch would copy
  -- the entire prefix of its group on each insertion.
  let groups := xs.foldl (fun (acc : List (κ × List α)) x =>
    let k := key x
    match acc.find? (·.1 == k) with
    | some _ => acc.map (fun p => if p.1 == k then (p.1, x :: p.2) else p)
    | none => acc ++ [(k, [x])]) []
  groups.map fun p => (p.1, p.2.reverse)

/-- The rule of `dgRules T` (the tables' `rs`) with a given origin. -/
def ruleWithRef (ref : RuleRef) : BM (Nat × NRule) := do
  match findRuleByRef (← read).tabs.rs ref with
  | some r => pure r
  | none => bfail s!"no rule {reprStr ref}"

/-- A pending goal: the one Tamarin solves next, with the map at its `solveGoal`. -/
structure Ctx where
  /-- This branch has encountered an ambiguous grouping of two KU facts. -/
  regroupedKU : Bool := false
  goal : Option (Json × Corr) := none
  /-- The sources that are derived. -/
  tab : List SrcEntry := []
  /-- In the derivation of a source for a premise goal: the goal (node variable, index and
      fact), which is the premise of no node of the system. -/
  rootPrem : Option (TimepointVar × Nat × Semantics.Fact TheoryTerm) := none
  /-- Original goal of an action source, before substitutions in the current case. -/
  rootAction : Option (Semantics.Fact TheoryTerm) := none
  /-- The decisions so far (for error messages). -/
  path : List String := []
  /-- Tamarin's names to the checker's terms (`Corr`). -/
  corr : Corr := {}
  /-- In the events of the application of a source's case: the map of the system's names,
      back at the end of the application (`appEnd`). -/
  corrOut : Option Corr := none
  /-- Tamarin's pending disjunctions, by its ids. -/
  disjs : List DEntry := []
  /-- In the events of the application of a source's case (`app`), which name the case's
      disjunctions: the system's, back at the end of the application (`appEnd`). -/
  outer : Option (List DEntry) := none
  /-- After the end of an application: the case's disjunctions, for `disjImport`. -/
  imported : List DEntry := []
  /-- The cases of sources that did not fit the goal they were applied to (`prunedOther`
      in a proof, the entries naming a source and case in a source derivation). -/
  applyPruned : List Json := []
  /-- The failed source applications named by the current proof node (`prunedOther`). -/
  nodePruned : Option (List Json) := none
  /-- The `staleGoal` of the proof node whose step is replayed. -/
  stale : Option Json := none
  /-- Immediate children of this proof node. A redundant case can name one
      under a different unifier, outside the current fork. -/
  siblings : List TNode := []
  /-- Debug: the nodes of a deferred merge (`Step.nodeUnifyDefer`), whose instance is the
      checker's first and may be another than Tamarin's (equal modulo the merge's pending
      disjunction). -/
  merged : List TimepointVar := []

/-- The checker's step substitutes `m`. -/
def Ctx.comp (ctx : Ctx) (σ : Subst) (ρ : List (TimepointVar × TimepointVar) := []) : Ctx :=
  { ctx with corr := ctx.corr.comp σ ρ, corrOut := ctx.corrOut.map (·.comp σ ρ),
             merged := ctx.merged.map fun i => (ρ.lookup i).getD i }

/-- An event taken by its handler: the context at it. -/
def Ctx.take (ctx : Ctx) (Γ : System) (e : Json) : BM Ctx := do
  pure { ctx with corr := ← ctx.corr.take Γ e }

/-- Tamarin's variables of the event `raw` (in Tamarin's names) are the checker's variables:
    `ρ` pairs each checker variable with the image the map gives one of the variables the
    event introduces. -/
def Ctx.rebind (ctx : Ctx) (raw : Json) (ρ : List (Var × Var)) : BM Ctx := do
  let back : List (String × String) := (newsOf raw).filterMap fun x => (varKeyJ x).bind fun k =>
    ((ctx.corr.m[k]?).bind Img.key).map (·, k)
  pure { ctx with corr := ← ρ.foldlM (fun c (y, n) => do
      let some k := back.lookup (keyOf n)
        | bfail s!"the event `{evName raw}` introduces no variable that it names {n.name}, which is the checker's {y.name}"
      pure { c with m := c.m.insert k (.t (.var y)) }) ctx.corr }

def Ctx.findD (ctx : Ctx) (tid : Nat) : Option DEntry := ctx.disjs.find? (·.tid == tid)

/-- The context with the entry `d` for its id (replacing an earlier one). -/
def Ctx.setD (ctx : Ctx) (d : DEntry) : Ctx :=
  { ctx with disjs := d :: ctx.disjs.filter (·.tid != d.tid) }

def Ctx.dropD (ctx : Ctx) (tid : Nat) : Ctx :=
  { ctx with disjs := ctx.disjs.filter (·.tid != tid) }

/-- The entry of a disjunction that an event names. -/
def Ctx.needD (ctx : Ctx) (tid : Nat) (ev : String) : BM DEntry :=
  match ctx.findD tid with
  | some d => pure d
  | none => bfail s!"{ev} names the disjunction {tid}, which no event announced (announced: {ctx.disjs.map (·.tid)})"

/-- The premise of a goal: of a node of the system, or the goal of the source that is
    derived. -/
def premAt (root : Option (TimepointVar × Nat × Semantics.Fact TheoryTerm)) (Γ : System)
    (i : TimepointVar) (v : Nat) : Option (Semantics.Fact TheoryTerm) :=
  match Γ.nodes.find? (·.id == i) with
  | some n => n.premises[v]?
  | none => match root with
    | some (j, w, f) => if j == i && w == v then some f else none
    | none => none

/-- What links a case of a premise step to its premise (`premCases`): nothing for the goal of
    the source that is derived, whose node is not in the system (`none`; the application of
    the source adds the edge), the premise's index otherwise. -/
def premTgt (root : Option (TimepointVar × Nat × Semantics.Fact TheoryTerm)) (Γ : System)
    (i : TimepointVar) (v : Nat) : Option Nat :=
  match root with
  | some (j, w, _) => if j == i && w == v && !Γ.nodes.any (·.id == i) then none else some v
  | none => some v

partial def subtermsOf : TheoryTerm → List TheoryTerm
  | .app f as => .app f as :: as.flatMap subtermsOf
  | _ => []

/-- A node term with an instance of a rewriting rule's left side: the system has no normal
    solution. -/
def findRedexWith (lhs : List (TheoryTerm × Nat)) (Γ : System) : Option Step :=
  Γ.nodes.findSome? fun n =>
    (n.premises ++ n.actions ++ n.conclusions).findSome? fun f => f.args.findSome? fun a =>
      (subtermsOf a).findSome? fun t =>
        lhs.findSome? fun (l, k) =>
          (matchTermS [] l t).map fun σ => Step.nonNormal n.id t k σ

/-- The left sides of the rewriting rules, with their indices. -/
def redexLhs (T : Theory) : List (TheoryTerm × Nat) :=
  T.sig.rewriteRules.zipIdx.map fun (r, k) => (r.lhs.toTerm, k)

/-- Try reordering factors before the algebra matcher. In particular, a repeated
    factor of a product may have fresh sort. -/
private def redexAtWith (sig : Signature) (lhs : List (TheoryTerm × Nat)) (ac : List String)
    (i : TimepointVar) (t : TheoryTerm) : Option Step :=
  lhs.findSome? fun (l, k) =>
    let σ := ((arrangeT ac [] l t).map Prod.fst).orElse fun _ => bMatch sig l t
    σ.map fun σ => Step.nonNormal i t k σ

/-- Tamarin may extend a binary AC rule with an extra variable for
    all remaining factors. Recover the two-factor redex itself, even if
    it is not a syntactic subterm of the checker's nesting. The checker
    validates both the instance and its inclusion with `Term.acSub`. -/
private def redexPair (T : Theory) (i : TimepointVar) (t : TheoryTerm) : Option Step := do
  let .app f _ := t | none
  guard ((sigSyms T.sig).ac.contains f)
  let xs := flatT f t
  guard (xs.length > 2)
  let lhs := (redexLhs T).filter fun (l, _) => match l with
    | .app g _ => g == f && (flatT f l).length == 2
    | _ => false
  let ac := acOf T
  xs.zipIdx.findSome? fun (x, k) =>
    (xs.drop (k+1)).findSome? fun y =>
      let u : TheoryTerm := .app f [x,y]
      lhs.findSome? fun (l,j) => do
        let (σ,_) ← arrangeT ac [] l u
        return Step.nonNormal i u j σ

def redexAt (T : Theory) (i : TimepointVar) (t : TheoryTerm) : Option Step :=
  (redexAtWith T.sig (redexLhs T) (acOf T) i t).orElse fun _ => redexPair T i t

def findRedex (T : Theory) (Γ : System) : Option Step :=
  let lhs := redexLhs T
  (findRedexWith lhs Γ).orElse fun _ =>
    -- (modulo the axioms of AC symbols: a redex inside a product, e.g. `x * inv(x)` among
    -- more factors, is no syntactic subterm; `bMatch`, as for Tamarin's `non-normal terms`)
    let S := sigSyms T.sig
    if S.ac.isEmpty && S.c.isEmpty then none else
    let ac := acOf T
    Γ.nodes.findSome? fun n =>
      (n.premises ++ n.actions ++ n.conclusions).findSome? fun f => f.args.findSome? fun a =>
        (subtermsOf a).findSome? fun t =>
          (redexAtWith T.sig lhs ac n.id t).orElse fun _ => redexPair T n.id t

/-- A monotonicity witness of an injective fact (of a `less` atom or a formula): premise
    `prems[k]` of node `nodes[k]`, at argument `arg` of the fact (one of `width` leaves; the
    checker compares whole arguments), with the behaviour's strictness and direction. -/
structure MonoW where
  prems : List (TimepointVar × Nat)
  arg : Nat
  width : Nat
  strict : Bool
  dec : Bool

def decMonoW (rd : Rd) (w : Json) : BM MonoW := do
  let (strict, dec) ← match ← jstr w "behaviour" with
    | "Increasing" | "Constant" => pure (false, false)
    | "StrictlyIncreasing" => pure (true, false)
    | "Decreasing" => pure (false, true)
    | "StrictlyDecreasing" => pure (true, true)
    | b => bfail s!"monotonic behaviour {b}"
  let ns ← (← jarrK w "nodes").mapM (decNodeW rd)
  let ps ← (← jarrK w "prems").mapM fun p => liftB (fromJson? p : Except String Nat)
  pure { prems := ns.zip ps, arg := ← jnat w "arg", width := ← jnat w "width", strict, dec }

def MonoW.prem (m : MonoW) (x : TimepointVar) : BM Nat := match m.prems.lookup x with
  | some p => pure p
  | none => bfail s!"{x} is not among the monotonicity witness's nodes {m.prems.map (·.1)}"

/-- The numbers of the membership disjunctions of loose union hops start here (not Tamarin's:
    the snapshot comparison skips them). -/
def looseDisjBase : Nat := 1000000000

/-- The membership disjunction of the loose union hop `i` (`elemDisj`), if `i` is one. -/
def looseHop (Γ : System) (i : TimepointVar) : Option Nat :=
  (Γ.disjs.find? fun D => (elemDisj Γ i D.id).isSome).map (·.id)

/-- The checker's step for Tamarin's ordering `i < j`, from the event's witness (`less`), or
    the reason why the checker has no step for it (`.error`, a counted note). -/
def lessStep (T : Theory) (rd : Rd) (Γ : System) (i j : TimepointVar) (why : String) (w : Json) :
    BM (Except String Step) := do
  let node (x : TimepointVar) : BM Node := match Γ.nodes.find? (·.id == x) with
    | some n => pure n
    | none => bfail s!"less {i} < {j} ({why}): the checker's system has no node {x}"
  match why with
  | "fresh value" =>
    let sup ← decNodeW rd (← jget w "supplier")
    -- (the checker's step needs every fresh value to come from `Fresh`: `freshWF`)
    if !(← read).tabs.freshWF then return .error "freshWF"
    if jhas w "route" then
      -- the route from the supplier to `i`, and its fresh value (`fresh`, the supplier's `Fr`
      -- premise that `j` holds)
      let route ← (← jarrK w "route").mapM (decNodeW rd)
      if route.head? != some sup || route.getLast? != some i then
        bfail s!"less {i} < {j}: the route {route} does not go from the supplier {sup} to {i}"
      pure (.ok (.freshOrder sup j (← decVarW rd (← jget w "fresh")) route.tail))
    else
      let x ← decVarW rd (← jget w "fresh")
      match ← jget w "at" with
      | .null => pure (.error "freshNotHeld")
      | atJ =>
        -- `j` holds the fresh value itself, or a term that the subterm store says contains it
        if (← decTermW rd (← jget atJ "contains")) != .var x then pure (.error "freshInStore")
        else pure (.ok (.freshOrder sup j x []))
  | "normal form condition" =>
    let kd ← jarrK w "kd"
    let some kdN := kd.head? | bfail s!"less {i} < {j}: a KD place without a node"
    let (a, b, m) := (← decNodeW rd kdN, ← decNodeW rd (← jget w "ku"), ← decTermW rd (← jget w "term"))
    -- (N6 on the hop of a loose union component: the hop concludes an element of `m`)
    if let some id := looseHop Γ a then
      if (kdKuOrderStep T (← read).tabs.kuActsConcs a b m Γ).isNone then
        return .ok (.elemKdKuOrder a id b)
    pure (.ok (.kdKuOrder a b m))
  | "injective facts" =>
    match ← jstr w "case" with
    | "jk" | "ij" =>
      let jk := (← jstr w "case") == "jk"
      let edge ← jarrK w "edge"
      let [a, c, k] := edge | bfail s!"less {i} < {j}: malformed edge {(Json.arr edge.toArray).compress}"
      let a ← decNodeW rd a
      let .ok c := c.getNat? | bfail s!"less {i} < {j}: malformed edge"
      let e := ((a, c), (← decNodeW rd k, ← jnat w "edgePrem"))
      if !Γ.edges.contains e then
        -- (in a source's derivation the goal's node is no node of the system, and the edge
        -- into its premise is the application's: its `fromCase` witness orders it there)
        if Γ.nodes.any (·.id == e.2.1) then
          bfail s!"less {i} < {j}: the checker's system has no edge {e}"
        else return .error "goalEdge"
      let place ← jget w "place"
      let (prem, idx) ← if jhas place "prem" then pure (true, ← jnat place "prem")
        else pure (false, ← jnat place "conc")
      -- (the checker's steps need the fact to be injective by its own analysis: `injTag`)
      let some fi := (← node a).conclusions[c]? | bfail s!"less {i} < {j}: node {a} has no conclusion {c}"
      if !injTag (← read).tabs.rs (← read).tabs.frOnly fi.name fi.args.length then return .error "injTag"
      pure (.ok (.injOrder e (← decNodeW rd (← jget w "j")) prem idx (some jk)))
    | "smaller" | "notSmaller" =>
      let m ← decMonoW rd w
      if m.width != 1 then return .error "monoInPair"
      let pi ← m.prem i
      let pj ← m.prem j
      let some fi := (← node i).premises[pi]? | bfail s!"less {i} < {j}: node {i} has no premise {pi}"
      if !injTag (← read).tabs.rs (← read).tabs.frOnly fi.name fi.args.length then return .error "injTag"
      if (← jstr w "case") == "smaller" then pure (.ok (.injMono i pi j pj m.arg m.strict m.dec .less))
      else pure (.ok (.injMono j pj i pi m.arg m.strict m.dec .greater))
    | c => bfail s!"less {i} < {j}: injective facts, case {c}"
  | _ => bfail s!"less {i} < {j}: the reason {why} with a witness"


/-- Keep the original supplier as the representative of a repeated merge.
    Re-solving its premise must give a single system. The two edges into one
    premise identify the suppliers, so the checker can merge them. -/
def keepSupplier (T : Theory) (Γ : System) (i : TimepointVar) : BM (List Step × System) := do
  let env ← read
  let [_, old] := Γ.nodes.filter (·.id == i) | return ([], Γ)
  let some (r, nr) := findRuleByRef env.tabs.rs old.ref | return ([], Γ)
  let j : TimepointVar := ⟨← freshName "supplier"⟩
  for ((k, c), p) in Γ.edges do
    if k != i then continue
    let rc : RuleCase := { rule := r, idx := c, node := j, ren := autoRen nr }
    let st := Step.premise p.1 p.2 [rc]
    let some [Δ] := st.applyU env.U T env.tabs [] Γ | continue
    let merge := Step.merge (.edgeIn c p) i j
    let some [Θ] := merge.applyU env.U T env.tabs [] Δ | continue
    let some ρ := matchFacts (acOf T) (Θ.nodes.map nodeFact) ((old :: Γ.nodes).map nodeFact)
      | continue
    let rename := Step.rename (ρ.filter fun (x, y) => x != y) []
    let some [Ζ] := rename.applyU env.U T env.tabs [] Θ | continue
    if System.eqv (sigSyms T.sig) Ζ { Γ with nodes := old :: Γ.nodes, edges := ((i,c),p) :: Γ.edges } then
      return ([st, merge, rename], Ζ)
  return ([], Γ)

/-- The checked factoring, its renaming for later events, and the resulting system.
    An absent system means that the step closes the branch. -/
structure Factoring where
  step : Step
  bindings : Subst
  next : Option System

def Factoring.openCase (f : Factoring) : BM System := do
  let some Δ := f.next |
    bfail s!"the checker's factoring closes the branch, Tamarin's does not: {(reprStr f.step).take 300}"
  pure Δ

/-- Factor the bindings of an equation-store simplification in disjunction `d`. -/
def factorStep (T : Theory) (Γ : System) (d : Nat) (bs : Subst) : BM Factoring := do
  if bs.isEmpty then bfail "a factoring without bindings"
  let some D := Γ.disjs.find? (·.id == d) | bfail s!"the checker has no disjunction {d}"
  let vm := Thunk.mk fun _ => Std.HashSet.ofList Γ.varsM
  let (ids, σ) := bs.foldr (fun (x, t) (ids, σ) =>
    match t with
    | .var y => if vm.get.contains y then ((x, y) :: ids, σ) else (ids, (x, t) :: σ)
    | _ => (ids, (x, t) :: σ)) ([], [])
  -- The checker compares the equations of each alternative syntactically.
  -- If the original pattern does not match, try its AC arrangement on
  -- the first alternative. Keep it only if it fits every alternative.
  let ac := acOf T
  let σ : Subst := if ac.isEmpty then σ else σ.map fun (x, t) =>
    let fits (p : TheoryTerm) := D.alts.all fun A =>
      A.any fun q => q.1 == .var x && (matchTermS [] p q.2).isSome
    if fits t then (x, t) else
      let alt := D.alts.head?.bind fun A => A.findSome? fun q => do
        if q.1 != .var x then none else
          let (_, p) ← arrangeT ac [] t q.2
          if fits p then some p else none
      (x, alt.getD t)
  let W := (σ.flatMap (·.2.vars)).eraseDups
  let μs : List Subst := D.alts.map fun A =>
    σ.foldl (fun acc (x, t) =>
      match A.findSome? (fun p => if p.1 == .var x then matchTermS acc t p.2 else none) with
      | some acc' => acc'
      | none => acc) []
  let st := Step.disjFactor d σ ids W μs
  let some results := disjFactorWith (fun Δ τ => (Δ.applySubst τ, τ)) (← read).U T d σ ids W μs Γ
    | bfail s!"cannot factor {bs.map (·.1.name)} from disjunction {d} ({D.alts.length} alternatives)"
  if results.isEmpty then return ⟨st, [], none⟩
  let [(next, τ)] := results | bfail "factoring: expected a single unifier"
  let own := τ.filter (fun b => b.2 != .var b.1)
  pure ⟨st, own, some next⟩

/-- Orient shared AC terms before introducing the placeholders of `sharedFactors`.
    For example, if the first alternative sends x to f(b + a), v to a and
    w to b, the factor x := f(v + w) must use w first. Otherwise the later
    identifications of the placeholders with v and w fail. The first
    alternative only suggests the order. The checker tests both factorings
    against every alternative. -/
def orientShared (T : Theory) (D : Disj) (shared : Subst) : Subst := Id.run do
  let ac := acOf T
  if shared.isEmpty || ac.isEmpty then return shared
  let some A := D.alts.head? | return shared
  let fixed : Subst := A.filterMap fun
    | (.var x, t) => some (x, t)
    | _ => none
  return shared.map fun (x, t) =>
    let aligned : Option TheoryTerm := do
      let u ← fixed.lookup x
      guard (t.vars.all fun y => (fixed.lookup y).isSome)
      let (_, p) ← arrangeT ac fixed t u
      pure p
    (x, aligned.getD t)

/-- What the unifiers of a deferred merge share (the `free` of Tamarin's record), as
    factorings for `factorStep`. A shared binding `x := t` with variables of the system in
    `t` is no factoring as it stands (`Step.disjFactor` binds to terms over new variables):
    it is `x := t'` with a new variable for each of them, and then the identification of
    the new variables with the system's. -/
def sharedFactors (Γ : System) (shared : Subst) : BM (List Subst) := do
  let bs := shared.filter fun (x, t) => t != .var x
  let vm := Γ.varsM
  let mut tbl : List (Var × Var) := []
  let mut first : List (Var × TheoryTerm) := []
  for (x, t) in bs do
    match t with
    | .var _ => first := first ++ [(x, t)]
    | _ =>
      for z in t.vars.eraseDups do
        if vm.contains z && !tbl.any (·.1 == z) then
          tbl := tbl ++ [(z, (⟨← freshName z.name, z.sort⟩ : Var))]
      let tb := tbl
      first := first ++ [(x, t.substF (fun y => match tb.lookup y with
        | some w => .var w
        | none => .var y))]
  pure ((if first.isEmpty then [] else [first]) ++
    (if tbl.isEmpty then [] else [tbl.map fun (z, w) => (w, (.var z : TheoryTerm))]))

/-! ## Forks: several unifiers of one problem -/

/-- One step of a matching (augmenting paths): claim `u` takes one of its systems `adj[u]`,
    possibly moving the claim that holds it to another of that claim's systems. The state is the
    systems seen on this path and the matching (system, claim). -/
partial def augment (adj : Array (List Nat)) (u : Nat) : StateM (List Nat × List (Nat × Nat)) Bool := do
  for j in adj.getD u [] do
    if (← get).1.contains j then continue
    modify fun (s, m) => (j :: s, m)
    let ok ← match (← get).2.lookup j with
      | none => pure true
      | some u' => augment adj u'
    if ok then
      modify fun (s, m) => (s, (j, u) :: m.filter (·.1 != j))
      return true
  return false

/-- **A matching of claims to systems** (Kuhn's augmenting paths, polynomial): the claims of
    `order` in turn, each taking one of its systems `adj[u]` if any assignment of it and of the
    claims matched before exists; a later claim may move an earlier one to another of its
    systems, never unmatch it. `m` is the matching so far (system, claim). -/
def matchClaims (adj : Array (List Nat)) (order : List Nat) (m : List (Nat × Nat) := []) : List (Nat × Nat) :=
  order.foldl (fun m u => ((augment adj u).run ([], m)).2.2) m

/-- The system of claim `u` in the matching `m`. -/
def claimSys (m : List (Nat × Nat)) (u : Nat) : Option Nat := (m.find? (·.2 == u)).map (·.1)

/-- **The checker's alternative of each of Tamarin's alternatives of a new disjunction.** The
    checker computes the alternatives itself (its unifier on its own equations, its variants of
    the rule), in an order of its own: Tamarin's alternative `ts[k]` is the checker's that
    gives each variable it binds Tamarin's term (the variable itself where Tamarin has no
    binding, after `pre`, what Tamarin applied to the system with the disjunction), up to an
    injective renaming of the alternatives' own variables, modulo AC; distinct alternatives
    get distinct ones (`matchClaims`). A preceding split can specialize the
    checker system before a deferred merge, leaving fewer unifiers. An
    exported arm can then be empty only if every checker arm is matched. -/
def altCorr (ac : List String) (cs : List Alt) (pre : Subst) (ts : List Subst)
    (specialized := false) : BM (List (List Nat)) := do
  let rows := cs.map fun A => A.filterMap fun (l, r) => match l with
    | .var x => some (x, r)
    | _ => none
  -- AC rearrangement and renaming preserve variable counts. Index only
  -- shared bindings since an absent one imposes no equation. Build once
  -- outside the loop and preserve checker order inside each bucket.
  let shared := ((rows.headD []).map Prod.fst).filter fun x =>
    rows.all fun row => row.any (·.1 == x)
  let key (σ : Subst) := shared.map fun x => (σ.app x).vars.length
  let index := rows.zipIdx.foldr (fun row (m : Std.HashMap (List Nat) (List (Subst × Nat))) =>
    let k := key row.1
    m.insert k (row :: m.getD k [])) {}
  let adj := (ts.map fun (τ : Subst) =>
    let images : Subst := pre.map (fun (x,t) => (x, t.substF τ.app)) ++ τ
    (index.getD (key images) []).filterMap fun (row, c) => do
      guard (τ.all fun b => row.any (·.1 == b.1))
      guard (imageMatch ac (row.map fun (x,r) => (r, images.app x))).isSome
      return c).toArray
  let m := matchClaims adj (List.range ts.length)
  ts.zipIdx.mapM fun (τ, k) => match claimSys m k with
    | some c => pure [c]
    | none =>
      if specialized && m.length == cs.length then pure [] else
      bfail s!"Tamarin's alternative {k} of {ts.length} is none of the checker's {cs.length} that the others leave (its: {adj.getD k []}): {(reprStr τ).take 800}; the checker's: {(reprStr cs).take 1500}"

/-- When the log maps several variables to the same name, their images
    under the checker substitution must agree. Record the first image as
    that name's representative and the other images as required equalities.
    This handles variable identifications. Compound bindings need a separate
    correspondence. -/
private def mergeAliases (τ σ : Subst) : Option (Subst × List (Var × Var)) := do
  let mut names : Subst := []
  let mut ids := []
  for (x, t) in σ do
    let .var v := τ.app x | none
    let .var n := t | none
    if let some (.var w) := names.lookup n then
      if v != w then ids := (v, w) :: ids
    else
      names := (n, .var v) :: names
  return (names, ids.eraseDups)

/-- Names for the local variables of an alternative that are new in every system. -/
def freshLocals (A : Alt) : BM (List (Var × Var)) :=
  A.locals.eraseDups.mapM fun x => do pure (x, (⟨← freshName x.name, x.sort⟩ : Var))

/-- Close by a fresh value in a premise of the rule instance
    that consumes it, which Tamarin's rule variants leave out (`isFreshRedundant`,
    `RuleVariants.hs`): a node `j` before the consumer `i` of `Fr(~x)` holds `~x` (the node
    that supplies that premise), and the ordering of fresh values (`freshOrder`) puts `i`
    before `j`, a cycle (`cyclic`). If the premise has no supplier yet, the
    checker may already be able to rule out every conclusion for it. -/
def closeFreshAlt (T : Theory) (Γ : System) : BM (Option BTree) := do
  let benv ← read
  if !benv.tabs.freshWF then return none
  for ni in Γ.nodes do
    for p in ni.premises do
      if let ⟨"Fr", false, [.var x]⟩ := p then
        if x.sort == .fresh then
          if freshConflict ni.premises x then
            let st := Step.freshOrder ni.id ni.id x []
            if let some [] := st.applyU benv.U T benv.tabs [] Γ then return some (.step (.base st) [])
          for nj in Γ.nodes do
            if nj.id != ni.id && nj.ref != .fresh && nj.varsM.contains x && (Γ.after nj.id).contains ni.id then
              let st := Step.freshOrder ni.id nj.id x []
              if let some [Γ'] := st.applyU benv.U T benv.tabs [] Γ then
                if let some [] := (Step.cyclic ni.id).applyU benv.U T benv.tabs [] Γ' then
                  return some (.step (.base st) [.step (.base (Step.cyclic ni.id)) []])
          for (q, v) in ni.premises.zipIdx do
            if q != p && q.args.any (fun t => t.vars.contains x) then
              let st := Step.premise ni.id v []
              if let some [] := st.applyU benv.U T benv.tabs [] Γ then
                return some (.step (.base st) [])
  return none

/-- Try the freshness cycle before searching all subterms for a redex modulo AC.
    Both reasons require a proof for the system of the omitted alternative. -/
def closeAlt (T : Theory) (Γ : System) : BM (Option BTree) := do
  if let some proof ← closeFreshAlt T Γ then return some proof
  return (findRedex T Γ).map fun r => .step (.base r) []

/-- Replace index `c` by a group of `n` consecutive indices, shifting those after it. -/
def expandIndices (c n : Nat) (alts : List (List Nat)) : List (List Nat) :=
  alts.map fun group => group.flatMap fun i =>
    if i == c then (List.range n).map (c + ·) else [if i > c then i - 1 + n else i]

/-- An alternative with distinct variables on the left is already solved. -/
private def distinctLeftVars (A : Alt) : Bool := Id.run do
  let mut seen : Std.HashSet Var := {}
  for (t, _) in A do
    let .var x := t | return false
    if seen.contains x then return false
    seen := seen.insert x
  return true

/-- Solve the checker's alternatives when Tamarin's `apply` splits an origin or leaves
    compound or repeated left sides. Two equations for the same variable constrain
    their right sides even if both look like renamings. Work backwards so each index addresses
    the original alternative. A later `apply` can reorder an existing group without
    splitting any origin again. No post-firing listing is needed. -/
def expandAlts (T : Theory) (Γ : System) (d : Nat) (froms : List Nat)
    (alts : List (List Nat)) : BM (List Step × System × List (List Nat)) := do
  let some D := Γ.disjs.find? (·.id == d) | bfail s!"expand: no disjunction {d}"
  let counts := froms.foldl (fun (m : Std.HashMap Nat Nat) k => m.insert k (m.getD k 0 + 1)) ∅
  let split := Std.HashSet.ofList <| (froms.zip alts).flatMap fun (k, cs) =>
    if counts.getD k 0 > 1 then cs else []
  let active := Std.HashSet.ofList alts.flatten
  let mut alts := alts
  let mut Γ := Γ
  let mut steps := []
  let mut size := D.alts.length
  for (A, c) in D.alts.zipIdx.reverse do
    if !active.contains c then continue
    if !split.contains c && distinctLeftVars A then continue
    let st := Step.disjExpand d c (← freshLocals A)
    Γ ← applyOne T Γ st
    let some D' := Γ.disjs.find? (·.id == d) | bfail s!"expand: lost disjunction {d}"
    alts := expandIndices c (D'.alts.length + 1 - size) alts
    size := D'.alts.length
    steps := st :: steps
  pure (steps.reverse, Γ, alts)

/-- The bindings of the selected arm. `split.subst` can also include bindings from
    simplifying *other* pending disjunctions. When the next event applies the arm
    itself, its factor gives the bindings before those further simplifications. -/
def splitBindings (c : Corr) (Γ : System) (e : Json) (first : Option Json) : BM Subst := do
  if let (some a, some x) := ((e.getObjValAs? Nat "armDisj").toOption, first) then
    if evName x == "eqSimp" && (x.getObjValAs? Nat "id").toOption == some a &&
        (x.getObjValAs? String "rule").toOption == some "singleton" then
      return ← (← c.take Γ x).binds (← jget x "factor")
  -- Only variables of the system, excluding earlier eliminations.
  let bs := ((e.getObjValAs? (Array Json) "subst").toOption.getD #[]).filter fun b =>
    ((b.getObjVal? "v").toOption.bind varKeyJ).any c.m.contains
  c.unifier (.arr bs)

/-- A system produced by a split, with the selections its unifier can implement. -/
private structure AltCase where
  regroupedKU : Bool
  index : Nat
  system : System
  images : List (Nat × Subst × List (Var × Var))
  closer : Option BTree

/-- A split can distribute the factors of an AC product differently between
    variables introduced by earlier factorings. After aligning the names, try
    the logged grouping for the correspondence only. Every changed binding
    must occur outside the equation store, and the resulting nodes, formulas
    and interface must agree modulo AC. Other disjunctions can still constrain
    the individual factors. They remain exactly as the checker's split left
    them, and replay must justify their subsequent simplifications. -/
def regroupSelection (T : Theory) (Γ Γ' : System) (own τ : Subst)
    (pairs : List (TheoryTerm × TheoryTerm)) : Option (Subst × List (Var × Var)) := do
  guard (!(acOf T).isEmpty)
  let ρ ← imageMatch (acOf T) (pairs.filter fun (a, b) => a matches .var _ && b matches .var _)
  let back := renM (ρ.map Prod.swap)
  let S := sigSyms T.sig
  let changed := τ.filterMap fun (x, t) =>
    let u := t.substF back
    if Term.eqv S (own.app x) u then none else some (x, u)
  let Δ := { Γ with disjs := [] }
  let visible := Δ.varsM
  guard (changed.length ≥ 2 && changed.all fun (x, _) => visible.contains x)
  let m : Subst := changed ++ own.filter fun (x, _) => !changed.any (·.1 == x)
  guard (System.eqv S { Γ' with disjs := [] } (Δ.applySubst m))
  return (m, ρ)

/-- Match two factors supplied as separate KU actions by matching their union.
    This is only a correspondence for replay. Keep the actual checker system,
    including every action. A later decomposition or merge must still supply
    a witness in that system. -/
def regroupKU (T : Theory) (Γ Γ' : System) (own τ : Subst) : Option (Subst × List (Var × Var)) := do
  let S := sigSyms T.sig
  guard (S.ac.contains "union")
  let vs := Γ.formulas.filterMap fun g => match g with
    | .ato (.action ⟨"KU", false, [.var x]⟩ _) => some x
    | _ => none
  let vars := τ.filter (vs.contains ·.1)
  vars.findSome? fun (a, x) => vars.findSome? fun (b, y) => do
    guard (a != b)
    let other := τ.filter fun p => p.1 != a && p.1 != b
    let pairs := other.map fun (v, t) => (own.app v, t)
    let ρ ← imageMatch (acOf T) ((.app "union" [own.app a, own.app b], .app "union" [x, y]) :: pairs)
    let back := renM (ρ.map Prod.swap)
    let m : Subst := [(a, x.substF back), (b, y.substF back)] ++ own.filter fun p => p.1 != a && p.1 != b
    -- Compare all uses except the bare actions being regrouped. In particular,
    -- a compound KU term that observes one factor still has to agree.
    let bare := Γ.formulas.filterMap fun g => match g with
      | .ato (.action ⟨"KU", false, [.var v]⟩ j) => if v == a || v == b then some (j, v) else none
      | _ => none
    let visible (sys : System) (sub : Subst) : System :=
      { sys with disjs := [], formulas := sys.formulas.filter fun g => match g with
        | .ato (.action ⟨"KU", false, [u]⟩ i) => !bare.any (fun (j, v) => i == j && Term.eqv S u (sub.app v))
        | _ => true }
    guard (System.eqv S (visible Γ' own) (visible (Γ.applySubst m) m))
    return (m, ρ)

/-- Split a pending disjunction in order, keeping the checked substitution
    and original alternative index for each child. -/
def splitAll (Γ : System) (D : Disj) :
    BM (Except Nat (Step × List (System × Nat × Subst))) := do
  let U := (← read).U
  let vars := Γ.varsM
  let rest := Γ.eraseDisj D
  let mut groups := []
  for (A, c) in D.alts.zipIdx do
    let ren ← freshLocals A
    let some cases := unifyAltWith (fun Δ σ => (Δ.applySubst σ, c, σ)) U vars rest A ren
      | return .error c
    groups := (({ k := c, ren } : AltPick), cases) :: groups
  groups := groups.reverse
  return .ok (.disjSplit D.id (groups.map Prod.fst) [], groups.flatMap Prod.snd)

/-- A discarded selection may refute a different disjunction of the store.
    Try each pending disjunction, requiring a proof for all its alternatives. -/
def closePending (T : Theory) (Γ : System) : BM (Option BTree) := do
  let env ← read
  for D in Γ.disjs do
    let picks ← D.alts.zipIdx.mapM fun (A,k) => do
      pure ({ k, ren := ← freshLocals A } : AltPick)
    let st := Step.disjSplit D.id picks []
    let some systems := st.applyU env.U T env.tabs [] Γ | continue
    let mut proofs := []
    for Δ in systems do
      let some proof ← closeAlt T Δ | break
      proofs := proof :: proofs
    if proofs.length == systems.length then
      return some (.step (.base st) proofs.reverse)
  return none

/-- A singleton after a KU regrouping can name one component in several
    different groupings. Use its first image as a replay hint for the fresh
    name only. Reject conflicting ground observations. The actual split
    system and all later proof obligations are unchanged. -/
def singletonHints (T : Theory) (fresh : List Var) (pairs : List (TheoryTerm × TheoryTerm)) :
    Option Subst := do
  let mut hints : Subst := []
  let mut ground : Subst := []
  for (t, v) in pairs do
    if let .var n := v then
      guard (fresh.contains n)
      if t.vars.isEmpty then
        if let some u := ground.lookup n then guard (Term.eqv (sigSyms T.sig) t u)
        else ground := (n, t) :: ground
      if (hints.lookup n).isNone then hints := (n, t) :: hints
  guard (!hints.isEmpty)
  for (t, v) in pairs do
    if v.vars.isEmpty then guard (Term.eqv (sigSyms T.sig) t v)
    else guard (v.vars.all (hints.map Prod.fst).contains)
  return hints

/-- Split every alternative and use the bindings of each live selection (`splitBindings`
    or `singleton.factor`) to identify its system within its group. A checker's system
    can claim a selection if its unifier has the same images up to renaming, modulo AC.
    Match systems that cannot close first. Augmenting the matching for the others never
    displaces a matched system. Each unmatched system requires its own closing proof. -/
def selectAlts (T : Theory) (Γ : System) (d : Nat) (why : String)
    (live : List (List Nat × Subst))
    (resume : Nat → Subst → List (Var × Var) → Bool → System → BM BTree)
    (singletonNames : List Var := []) : BM BTree := do
  let some D := Γ.disjs.find? (·.id == d) | bfail s!"{why}: no disjunction {d}"
  let vm := Γ.varsM
  let (st, cases) ← liftB ((← splitAll Γ D).mapError fun c =>
    s!"{why}: cannot apply alternative {c} of {D.id}")
  -- An earlier specialization can make an exported live arm impossible.
  -- A split with no resulting systems is itself the closing proof.
  if cases.isEmpty then return .step (.base st) []
  let singleton := cases.length == 1 && live.length == 1
  let mut choices : List AltCase := []
  for (Γ', c, σ) in cases do
    let mut images := []
    let mut regroupedKU := false
    let own := σ.filter fun b => vm.contains b.1 && b.2 != .var b.1
    for ((cs, τ), k) in live.zipIdx do
      if !cs.contains c then continue
      let listed := τ.filter fun (x, _) => vm.contains x
      let pairs := listed.map fun (x, t) => (σ.app x, t)
      let image := match imageMatch (acOf T) pairs with
        | some ρ => some (own, ρ)
        | none => regroupSelection T Γ Γ' own listed pairs
      -- The same checker alternative may admit both a direct match and a
      -- regrouped match for different selections. Remember that ambiguity
      -- on this alternative alone, irrespective of which selection wins.
      let direct := image.isSome
      let image := image.orElse fun _ => regroupKU T Γ Γ' own listed
      if !direct && image.isSome then regroupedKU := true
      if let some (m, ρ) := image then
        images := images ++ [(k, m, ρ.filter fun (x, y) => x != y)]
      else if singleton && !singletonNames.isEmpty then
        if let some extra := singletonHints T singletonNames pairs then
          images := images ++ [(k, own ++ extra, [])]
    -- A sole matching system must resume the sole selection. Its closing proof
    -- cannot affect the matching order or be used for an unclaimed system.
    let closer ← if singleton && !images.isEmpty then pure none else closeAlt T Γ'
    choices := { regroupedKU, index := c, system := Γ', images, closer } :: choices
  choices := choices.reverse
  let (required, optional) := choices.zipIdx.partition (·.1.closer.isNone)
  let adj := (choices.map (·.images.map Prod.fst)).toArray
  let m := matchClaims adj ((required ++ optional).map Prod.snd)
  for ((cs, τ), k) in live.zipIdx do
    if (m.lookup k).isNone then
      bfail s!"{why}: no distinct system for selection {k} among alternatives {cs} of {d}: {(reprStr τ).take 600}"
  let subs ← choices.zipIdx.mapM fun (a, j) => do
    match claimSys m j with
    | some k =>
      let some (m, ρ) := a.images.lookup k | bfail s!"{why}: missing renaming"
      resume k m ρ a.regroupedKU a.system
    | none =>
      if let some proof := a.closer then return proof
      if let some proof ← closePending T a.system then return proof
      bfail s!"{why}: unclaimed alternative {a.index} of {d} does not close"
  pure (.step (.base st) subs)

/-- **Drop the alternatives `cs` of the checker's disjunction `d`**: alternatives that stand
    for no alternative of Tamarin's store any more (it refuted them: no unifier, a term out of
    normal form). The split picks them, and each of their systems closes. The step, the
    certificates of their systems (its first cases), and the system with the alternatives
    that are left (`none` if none is). -/
def dropAlts (T : Theory) (Γ : System) (d : Nat) (cs : List Nat) (why : String) :
    BM (Step × List BTree × Option System) := do
  let cs := cs.eraseDups
  let some D := Γ.disjs.find? (·.id == d) | bfail s!"{why}: the checker has no disjunction {d}"
  let alts := D.alts.toArray
  let picks ← cs.mapM fun c => do
    let some A := alts[c]? | bfail s!"{why}: the checker's disjunction {d} has no alternative {c}"
    pure ({ k := c, ren := ← freshLocals A } : AltPick)
  let st := Step.disjSplit d picks []
  let Γs ← applyStep T Γ st
  let left := cs.length < alts.size
  let closing := if left then Γs.dropLast else Γs
  let closers ← closing.mapM fun Γ' => do
    match ← closeAlt T Γ' with
    | some c => pure c
    | none => do
      if let some proof ← closePending T Γ' then return proof
      bfail s!"{why}: an alternative {cs} of the checker's disjunction {d} that Tamarin's store refuted does not close"
  pure (st, closers, if left then Γs.getLast? else none)

/-- Every alternative of the checker's disjunction `d` refuted: the step and its closed cases. -/
def closeDisj (T : Theory) (Γ : System) (d : Nat) (why : String) : BM BTree := do
  let some D := Γ.disjs.find? (·.id == d) | bfail s!"{why}: the checker has no disjunction {d}"
  let (st, closers, _) ← dropAlts T Γ d (List.range D.alts.length) why
  pure (.step st closers)

/-- The checker's alternative indices after the alternatives `gone` left its disjunction. -/
def shiftAlts (gone : List Nat) (alts : List (List Nat)) : List (List Nat) :=
  alts.map fun o => o.map fun c => c - (gone.filter (· < c)).length

/-- A common binding can fail on rule variants that Tamarin omitted. Try it first
    on the whole disjunction. If needed, split off the unlisted alternatives and
    prove every resulting system closed before factoring the remaining ones.
    Keep the replay of later events outside the attempted simplification. -/
def factorListed (T : Theory) (Γ : System) (D : Disj) (ent : DEntry) (bs : Subst) :
    BM (Factoring × DEntry × (BTree → BTree)) := do
  tryCatch (do
    pure (← factorStep T Γ D.id bs, ent, id)) fun err => do
      let listed := ent.alts.flatten
      let gone := (List.range D.alts.length).filter (!listed.contains ·)
      if gone.isEmpty || listed.isEmpty then bfail err
      let (split, closed, some Γ') ← dropAlts T Γ D.id gone "factoring"
        | bfail err
      pure (← factorStep T Γ' D.id bs, { ent with alts := shiftAlts gone ent.alts },
        fun tree => .step (.base split) (closed ++ [tree]))

/-- When a factoring introduces the two arguments of a commutative symbol, their
    order can differ between the checker and Tamarin. Try the next factorings of
    this disjunction in both orders. A sort alone need not distinguish the two
    arguments, but the subsequent identification with an existing name can.
    Only the correspondence changes. The preview consumes no events, and replay
    still has to justify each step on the actual system. -/
def orientFactor (T : Theory) (Γ : System) (ctx : Ctx) (d tid : Nat) (bs : Subst)
    (tail : List Json) : BM Ctx := do
  let [(_, .app f [.var a, .var b])] := bs | return ctx
  let S := sigSyms T.sig
  if !(S.ac.contains f || S.c.contains f) || a == b || a.sort != b.sort then return ctx
  let evs := (tail.takeWhile (evName · == "eqSimp")).filter fun e =>
    (e.getObjValAs? Nat "id").toOption == some tid &&
      (e.getObjValAs? (List Json) "factor").toOption.isSome
  let prefixLength (c : Corr) : BM Nat := do
    let mut c := c
    let mut Γ := Γ
    let mut n := 0
    for e in evs do
      let some (c', Γ') ← tryCatch (do
        let ec ← c.take Γ e
        let f ← factorStep T Γ d (← ec.binds (← jget e "factor"))
        pure (some (ec.comp f.bindings, ← f.openCase))) (fun _ => pure none)
        | break
      c := c'
      Γ := Γ'
      n := n + 1
    return n
  let n ← prefixLength ctx.corr
  if n == evs.length then return ctx
  let other := ctx.comp [(a, .var b), (b, .var a)]
  return if (← prefixLength other.corr) > n then other else ctx

/-- **Tamarin's contradiction `NonInjectiveFactInstance`** (`Contradictions.hs`
    `nonInjectiveFactInstances`): an edge from `i` to `k` carries an injective fact `F(t, …)`,
    and node `j`, after `i` and neither `i` nor `k`, has a fact `F(t, …)` (premise or
    conclusion). Either `j` is before `k` (`injOrder … none` closes the branch), or
    (`lastIncompatible`, R7) `k` is the last node and the rules of `j` and `k` do not unify:
    `j = k` (`injLast`), the merge of `k` into `j` and the unification of the two node
    constraints of `j`, which has no unifier, close it. The edge and the place of `j`'s fact
    are the witness's `edge` and `at` (as in `lastInjMerge`), or, without them, the first edge
    from `i` to `k` and place of `j` that the step accepts. -/
def nonInjective (T : Theory) (Γ : System) (rd : Rd) (w : Json) : BM BTree := do
  let i ← decNodeW rd (← jget w "i")
  let j ← decNodeW rd (← jget w "j")
  let k ← decNodeW rd (← jget w "k")
  let last := (w.getObjValAs? Bool "lastIncompatible").toOption == some true
  let some nj := Γ.nodes.find? (·.id == j) | bfail s!"non-injective facts: the checker has no node {j}"
  let places : List (Bool × Nat) ← if jhas w "at" then do
      let at_ ← jget w "at"
      if jhas at_ "prem" then pure [(true, ← jnat at_ "prem")] else pure [(false, ← jnat at_ "conc")]
    else pure ((List.range nj.premises.length).map (true, ·) ++ (List.range nj.conclusions.length).map (false, ·))
  let edges : List (NodePos × NodePos) ← if jhas w "edge" then do
      let [a, b] ← jarrK w "edge" | bfail "non-injective facts: malformed edge"
      pure [(← decPosW rd a, ← decPosW rd b)]
    else pure (Γ.edges.filter fun e => e.1.1 == i && e.2.1 == k)
  let C := (← read).tabs
  let U := (← read).U
  let cands := edges.flatMap fun e => places.map fun (prem, idx) => (e, prem, idx)
  if !last then
    let some (e, prem, idx) := cands.find? fun (e, prem, idx) =>
        match (Step.injOrder e j prem idx none).applyU U T C [] Γ with
        | some [] => true
        | _ => false
      | bfail s!"non-injective facts ({i}, {j}, {k}): no edge from {i} to {k} and fact of {j} close the checker's system by `injOrder` (edges {edges})"
    return .step (.base (.injOrder e j prem idx none)) []
  let some (e, prem, idx) := cands.find? fun (e, prem, idx) =>
      ((LStep.injLast e j prem idx).applyU U T C [] Γ).isSome
    | bfail s!"non-injective facts with the last node ({i}, {j}, {k}): no edge from {i} to {k} and fact of {j} that `injLast` takes (edges {edges})"
  lstepThen T Γ (.injLast e j prem idx) "injLast" fun Γ' =>
    stepThen T Γ' (.merge .teq j k) fun Γ'' =>
      stepThen T Γ'' (.nodeUnify j) fun _ =>
        bfail s!"non-injective facts with the last node: the node constraints of {j} and {k} unify in the checker's system"

/-- Tamarin can solve a node's Fr premises before unification. In the
    opposite order a variable may unify with a term no fresh rule can
    supply. Ask the checker to verify that the premise has zero cases. -/
def impossibleFreshPremise (T : Theory) (b : BEnv) (Γ : System) : Option BTree := do
  for n in Γ.nodes do
    for (p, k) in n.premises.zipIdx do
      if p.name != "Fr" || Γ.edges.any (·.2 == (n.id, k)) then continue
      let st := Step.premise n.id k []
      if let some [] := st.applyU b.U T b.tabs [] Γ then
        return .step (.base st) []
  none

/-- Refute an excluded equality. For a bound variable under an AC symbol,
    try one factor of the right side as its witness. The universal step
    checks the instantiated equation modulo the signature's axioms. -/
def closeExcludedEq (T : Theory) (b : BEnv) (Γ : System) : Option BTree :=
  Γ.formulas.findSome? fun g => do
    let .guarded .all xs [.eq l r] (.disj []) := g | none
    let ms ← match xs with
      | [] => pure []
      | [.msg x] => do
        let .app f _ := l | none
        let S := sigSyms T.sig
        guard (S.ac.contains f)
        let t ← (flatT f.text r).find? fun u => Term.eqv S (l.substF (instM xs [(x, u)])) r
        pure [(x, t)]
      | _ => none
    let a := Step.all g ms []
    let some [Δ] := a.applyU b.U T b.tabs [] Γ | none
    let some [] := (Step.disj gfalse).applyU b.U T b.tabs [] Δ | none
    pure (.step (.base a) [.step (.base (.disj gfalse)) []])

/-- Refute a formula by checked steps. A conjunction needs one impossible
    conjunct, while every branch of a disjunction has to close. -/
private partial def closeFormula (T : Theory) (b : BEnv) (Γ : System) (inStep : Bool) (p : GF) :
    Option BTree := do
  let solveEq (Δ : System) (s t : TheoryTerm) : Option BTree := do
    let st := Step.eq s t
    let cases ← st.applyU b.U T b.tabs [] Δ
    guard (cases.isEmpty || (inStep && cases.length <= 8))
    pure (.step (.base st) (← cases.mapM (closeExcludedEq T b)))
  match p with
    | .disj _ =>
      let st := Step.disj p
      let parts ← st.applyU b.U T b.tabs [] Γ
      let cs ← parts.mapM fun Δ => do
        closeFormula T b Δ inStep (← Δ.formulas.head?)
      return .step (.base st) cs
    | .conj gs =>
      let st := Step.conj p
      let some [Δ] := st.applyU b.U T b.tabs [] Γ | none
      let c ← gs.findSome? (closeFormula T b Δ inStep)
      return .step (.base st) [c]
    | .guarded .all [] _ (.disj []) =>
      let a := Step.all p [] []
      let some [Δ'] := a.applyU b.U T b.tabs [] Γ | none
      let some [] := (Step.disj gfalse).applyU b.U T b.tabs [] Δ' | none
      pure (.step (.base a) [.step (.base (.disj gfalse)) []] : BTree)
    | .ato a =>
      if inStep then
        if let .eq s t := a then return ← solveEq Γ s t
      let v : LStep := if inStep then .evalL p [(a, false)] else .base (.eval p [(a, false)])
      let some [Δ'] := v.applyU b.U T b.tabs [] Γ | none
      let some [] := (Step.disj gfalse).applyU b.U T b.tabs [] Δ' | none
      pure (.step v [.step (.base (.disj gfalse)) []] : BTree)
    | .guarded .ex [.msg x] [.eq ..] _ =>
      let e := Step.ex p [.msg ⟨x.name ++ "†", x.sort⟩]
      let some [Δ'] := e.applyU b.U T b.tabs [] Γ | none
      let some (.ato (.eq s t)) := Δ'.formulas.head? | none
      pure (.step (.base e) [← solveEq Δ' s t] : BTree)
    | _ => none

/-- Close the formula added by the preceding step. -/
def closeInstance (T : Theory) (b : BEnv) (Γ : System) (inStep := false) : Option BTree := do
  closeFormula T b Γ inStep (← Γ.formulas.head?)

abbrev TimedAction := TimepointVar × Semantics.Fact TheoryTerm

/-- Actions entailed directly by nodes or by atomic constraints. -/
def knownActions (Γ : System) : List TimedAction :=
  (Γ.nodes.flatMap fun n => n.actions.map (n.id, ·)) ++
  Γ.formulas.filterMap fun
    | .ato (.action a i) => some (i,a)
    | _ => none

section

private partial def hashActionTerm : TheoryTerm → UInt64
  | .var x => hash (keyOf x)
  | .pub p => mixHash 1 (hash p)
  | .fresh e => nomatch e
  | .app f as => as.foldl (fun h t => mixHash h (hashActionTerm t)) (mixHash 2 (hash f.text))

local instance : Hashable TheoryTerm := ⟨hashActionTerm⟩

private abbrev Times := List (TimepointVar × TimepointVar)
private abbrev ActionKey := List TheoryTerm × Option String

private structure ActionRow where
  size : Nat
  select : Subst → Times → List (Subst × Times)

/-- Match each action once. Index its bindings to variables from earlier
    guards, so extending a prefix visits only compatible matches. Within
    each bucket keep the first witness for each assignment visible to
    the other guards or body. -/
private def actionRow (sig : Signature) (xs : List QVar) (body : Formula)
    (before : List TimedAction) (others : List Formula) (pat : TimedAction)
    (actions : List TimedAction) : Option ActionRow := do
  let (i,a) := pat
  let bound := xs.contains (.time i)
  let sharedTime := bound && before.any (·.1 == i)
  let earlier := before.flatMap fun p => factVars p.2
  let vars := (factVars a).eraseDups
  let shared := vars.filter earlier.contains
  let visible := body.freeM ++ others.flatMap Formula.freeM
  let keep := vars.filter visible.contains
  let keepTime := body.freeT.contains i || others.any (·.freeT.contains i)
  -- A free pattern variable is not substituted by Step.all. Its match
  -- alone cannot witness the instantiated guard.
  let project := vars.all (fun v => xs.contains (.msg v)) &&
    (keep.length < vars.length || (bound && !keepTime))
  let binders := body.binders
  let tbinders := body.tbinders
  let mut size := 0
  let mut seen : Std.HashSet ActionKey := {}
  let mut matchesByKey : Std.HashMap ActionKey (List (Subst × Times)) := {}
  for (j,f) in actions do
    if a.name != f.name || a.persistent != f.persistent || a.args.length != f.args.length then continue
    size := size + 1
    if !bound && i != j then continue
    let some (ms : Subst) := matchFactsS [] [a] [f] | continue
    if project then
      -- Only a well-sorted, capture-free witness can stand in for another.
      if bound && tbinders.contains j then continue
      if ms.any (fun (v,t) => !sortOk sig v.sort t || t.vars.any binders.contains) then continue
      let key := (keep.map ms.app, if keepTime then some j.name else none)
      if seen.contains key then continue
      seen := seen.insert key
    let key := (shared.map ms.app, if sharedTime then some j.name else none)
    let extra := (ms.filter fun p => !earlier.contains p.1, if bound && !sharedTime then [(i,j)] else [])
    matchesByKey := matchesByKey.alter key fun xs => some (extra :: xs.getD [])
  guard (!matchesByKey.isEmpty)
  let index := matchesByKey.map fun _ bucket => bucket.reverse
  return ⟨size, fun ms ts =>
    let key := (shared.map ms.app, if sharedTime then (ts.lookup i).map (·.name) else none)
    index.getD key []⟩

/-- Match the action guards of a universal under a shared substitution.
    The checker tests all guards and the proof of the instantiated body.
    Budget for every pair, but bound longer Cartesian products. A caller
    with specific evidence can focus the first guards on it. -/
def closeActions (T : Theory) (b : BEnv) (Γ : System) (inStep := false)
    (actions := knownActions Γ) (focus : List (List TimedAction) := []) : Option BTree :=
  Γ.formulas.findSome? fun g => do
    let .guarded .all xs guards body := g | none
    let patterns := guards.filterMap fun
      | .action f i => some (i, f)
      | _ => none
    guard (!patterns.isEmpty)
    let other := guards.filter fun a => !(a matches .action ..)
    let φ := body.toFormula
    let rows ← patterns.zipIdx.mapM fun (pat,k) =>
      let others := (patterns.eraseIdx k).map fun (i,f) => (GAtom.action f i).toFormula
      actionRow T.sig xs φ (patterns.take k) (others ++ other.map GAtom.toFormula)
        pat (focus[k]?.getD actions)
    let first :: rest := rows | none
    let pairs := first.size * (1 + (rest.head?.map (·.size)).getD 0)
    (go g xs other body rows [] []).run' (max 1024 pairs)
where
  go (g : GF) (xs : List QVar) (other : List GAtom) (body : GF)
      (rows : List ActionRow) (ms : Subst) (ts : Times) : StateM Nat (Option BTree) := do
    match rows with
    | [] =>
      let ms := ms.filter fun p => xs.contains (.msg p.1)
      let sub := instM xs ms
      let time := instT xs ts
      if !other.all (fun a => entails (sigSyms T.sig) Γ ((a.substF sub).substT time)) then return none
      -- Avoid rescanning the system for the matched actions on failed bodies.
      let p := (body.substF sub).substT time
      let some c := closeFormula T b (Γ.addFormulas [p]) inStep p | return none
      let st := Step.all g ms ts
      let some [_] := st.applyU b.U T b.tabs [] Γ | return none
      return some (.step (.base st) [c])
    | row :: rest =>
      for (μ,ρ) in row.select ms ts do
        let left ← get
        if left == 0 then break
        set (left - 1)
        if let some c ← go g xs other body rest (μ ++ ms) (ρ ++ ts) then return some c
      return none

end

/-- Restrict matching to the two nodes whose order was just established. -/
def closeOrderedActions (T : Theory) (b : BEnv) (Γ : System) (i j : TimepointVar)
    (inStep := false) : Option BTree := do
  let ni ← Γ.nodes.find? (·.id == i)
  let nj ← Γ.nodes.find? (·.id == j)
  let left := ni.actions.map (i, ·)
  let right := nj.actions.map (j, ·)
  let search (focus : List (List TimedAction)) := closeActions T b Γ inStep (left ++ right) focus
  search [left, right] <|> search [right, left] <|> search []

/-- A loose union hop denotes one element. Splitting its membership can
    expose a forbidden term or an unreachable chain target. Each resulting
    system needs its own checked contradiction. -/
private def closeElement (T : Theory) (b : BEnv) (Γ : System)
    (contradiction : System → Option Step) : Option BTree :=
  Γ.disjs.findSome? fun d => do
    let (u, e) ← elemOf d.alts
    let n ← Γ.nodes.find? fun n => n.ref == .destr "_union" && n.conclusions == [kdFact e]
    let st := Step.elemSplit n.id d.id (Term.flatN "union" eqvDepth u)
    let parts ← st.applyU b.U T b.tabs [] Γ
    let cs ← parts.mapM fun g => do
      let leaf ← contradiction g
      let some [] := leaf.applyU b.U T b.tabs [] g | none
      pure (.step (.base leaf) [] : BTree)
    pure (.step (.base st) cs)

/-- One syntactic rewrite at a position. The proof records the equation, its
    substitution and every application between the redex and the root. -/
private partial def rewriteOnce (T : Theory) (t : TheoryTerm) : Option (TheoryTerm × EqUse) := do
  let .app f args := t | none
  for (e,k) in T.sig.equations.zipIdx do
    if let some σ := matchTermS [] e.lhs.toTerm t then
      return (e.rhs.toTerm.substF (Subst.app σ), k, σ, [])
  for (x,i) in args.zipIdx do
    if let some (y,k,σ,fs) := rewriteOnce T x then
      let pre := args.take i
      let post := args.drop (i+1)
      return (.app f (pre ++ y :: post), k, σ, fs ++ [(f,pre,post)])
  none

private def rewriteTo (T : Theory) (l r : TheoryTerm) : Option Step := do
  let mut uses := []
  let mut v := r
  for _ in [:6] do
    if l == v then return .guardEq l r uses
    let (u,w) ← rewriteOnce T v
    v := u
    uses := uses ++ [w]
  if l == v then some (.guardEq l r uses) else none

/-- A negated existential about earlier actions can rule out this branch
    without unifying a destructor term with an unconstrained argument. -/
private def closeGuardEq (T : Theory) (b : BEnv) (Γ : System) : Option BTree := do
  let acts := knownActions Γ
  Γ.formulas.findSome? fun g => do
    let .guarded .all xs as _ := g | none
    let some (.eq l r) := as.getLast? | none
    let tryArgs (ms : List (Var × TheoryTerm)) (ts : List (TimepointVar × TimepointVar)) : Option BTree := do
      let st := Step.all g ms ts
      let finish (Δ : System) : Option BTree := do
        let some [Ψ] := st.applyU b.U T b.tabs [] Δ | none
        let p ← Ψ.formulas.head?
        let a := Step.all p [] []
        let some [Φ] := a.applyU b.U T b.tabs [] Ψ | none
        let some [] := (Step.disj gfalse).applyU b.U T b.tabs [] Φ | none
        pure (.step (.base st) [.step (.base a) [.step (.base (.disj gfalse)) []]])
      if let some tree := finish Γ then return tree
      let rw ← rewriteTo T (l.substF (instM xs ms)) (r.substF (instM xs ms))
      let some [Δ] := rw.applyU b.U T b.tabs [] Γ | none
      pure (.step (.base rw) [← finish Δ])
    match as.dropLast with
    | [.action fa i, .action fb j] =>
      acts.findSome? fun (ti,a) => do
        let ms ← matchFactsS [] [fa] [a]
        acts.findSome? fun (tj,d) => do
          tryArgs (← matchFactsS ms [fb] [d]) [(i,ti),(j,tj)]
    | [.action fa i] =>
      acts.findSome? fun (ti,a) => do tryArgs (← matchFactsS [] [fa] [a]) [(i,ti)]
    | _ => none

/-- **The checker's step for Tamarin's contradiction** (`contraEvent`), from its kind
    (`method`) and what the solver's detector found (`witness`, in the names of the system). -/
def contradiction (T : Theory) (ctx : Ctx) (Γ : System) (e : Json) : BM BTree := do
  let method := ((e.getObjValAs? String "method").toOption.getD "")
  let kind := (method.replace "contradiction /* " "").replace " */" ""
  let w := (e.getObjVal? "witness").toOption.getD .null
  -- (the witness of `from formulas` is a copy of earlier events, in the names they had)
  let rd : Rd := if method.endsWith "from formulas */" then imgOfVar else ctx.corr.rd
  if kind == "contradictory subterm store" then
    for g in Γ.formulas do
      if let .guarded .all [] [.subterm s t] (.disj []) := g then
        if knownSubterm T Γ s t then return .step (.base (.excludeSubterm s t s)) []
      if let .ato (.subterm s t) := g then
        if excludesPart T Γ s t || excludesNumericPart T Γ s t then
          return .step (.base (.eval g [(.subterm s t, false)])) [.step (.base (.disj (.disj []))) []]
    if let some [] := counterStep T none Γ then
      return .step (.base (.counter none)) []
    bfail "subterm contradiction: no conflicting comparison or inconsistent counter bounds"
  if kind.startsWith "non-injective facts" then return ← nonInjective T Γ rd w
  if kind == "non-normal exponentiation rule instance" ||
      kind == "non-normal bilinear pairing rule instance" then
    -- The witness selects a node. Lean rechecks its shape, factors and any
    -- earlier KU actions using the actual proof state.
    let i ← decNodeW rd (← jget w "node")
    let some n := Γ.nodes.find? (·.id == i) | bfail s!"{kind}: the checker has no node {i}"
    let steps := match n.premises, n.conclusions with
      | [⟨"KD", true, [a]⟩, ⟨"KU", true, [b]⟩], [⟨"KD", true, [.app "exp" [c, d]]⟩] =>
        [Step.forbiddenExp i a b c d, Step.forbiddenBP i a b c d]
      | [⟨"KD", true, [a]⟩, ⟨"KU", true, [b]⟩], [⟨"KD", true, [.app "pmult" [d, c]]⟩] =>
        [Step.forbiddenBP i a b c d]
      | _, _ => []
    for st in steps do
      if let some [] := st.applyU (← read).U T (← read).tabs [] Γ then return .step st []
    bfail s!"{kind} at {i}: unable to establish redundancy of {(reprStr n).take 1300} from its multiplier and earlier KU actions; witness {w.compress.take 250}"
  if let .ok (.str u) := e.getObjVal? "unsupported" then
    if (← read).admit then
      note s!"admitted:{u}"
      return .step (Step.cyclic ⟨"!admitted"⟩) []
    bfail s!"Tamarin closes the branch by {u} (`{method}`), which the checker does not have"
  let close (st : Step) : BM BTree := do
    let b ← read
    match st.applyU b.U T b.tabs [] Γ with
    | some [] => pure (.step st [])
    | r =>
      if let .impossibleChain .. := st then
        if let some proof := closeElement T b Γ (fun _ => some st) then return proof
      bfail s!"Tamarin's contradiction `{kind}` is not the checker's: {(reprStr st).take 600} gives {r.map (·.length)} systems; witness {w.compress.take 1500}"
  -- R3: a node of the trace after the last node (`afterLast`), Tamarin's last node being the
  -- checker's variable of the interface
  if jhas w "last" && jhas w "after" then
    let l ← decNodeW rd (← jget w "last")
    let j ← decNodeW rd (← jget w "after")
    if !Γ.iface.tps.contains l then
      bfail s!"NodeAfterLast: Tamarin's last node {l} is not the checker's {Γ.iface.tps}"
    if !(Γ.after l).contains j then
      bfail s!"NodeAfterLast: the checker has no path from the last node {l} to {j}; Tamarin's {((w.getObjVal? "path").toOption.getD .null).compress.take 600}"
    if !Γ.inTrace j then
      bfail s!"NodeAfterLast: {j} is not in the checker's trace; Tamarin's reason {((w.getObjVal? "inTrace").toOption.getD .null).compress.take 600}"
    return ← lstepThen T Γ (.afterLast j) "afterLast" fun _ => bfail "afterLast: a case"
  match kind with
  | "from formulas" => close (.disj gfalse)
  | "cyclic" =>
    let steps ← jarrK w "cycle"
    let some s0 := steps.head? | bfail "a cycle without steps"
    close (.cyclic (← decNodeW rd (← jget s0 "from")))
  | "forbidden KD-fact" =>
    let i ← decNodeW rd (← jget w "node")
    let c ← jnat w "conc"
    let some (Semantics.Fact.mk _ _ [t]) := (Γ.nodes.find? (·.id == i)).bind (·.conclusions[c]?)
      | bfail s!"forbidden KD-fact: the checker's node {i} has no conclusion {c} with one term"
    if !neverFP T.sig t then
      let leaf (g : System) : Option Step := do
        let node ← g.nodes.find? (·.id == i)
        let some (Semantics.Fact.mk _ _ [t]) := node.conclusions[c]? | none
        pure (.forbiddenKD i t)
      if let some proof := closeElement T (← read) Γ leaf then return proof
    -- The chain may also be unable to reach its required end symbol.
    if !rigid ((sigSyms T.sig).ac ++ (sigSyms T.sig).c) t then
      for (start, stop) in Γ.chains do
        if start != (i, c) then continue
        let st := Step.impossibleChain start stop
        if let some [] := st.applyU (← read).U T (← read).tabs [] Γ then
          return .step st []
    close (.forbiddenKD i t)
  | "impossible chain" => close (.impossibleChain (← decPosW rd (← jget w "c")) (← decPosW rd (← jget w "p")))
  | "non-normal terms" =>
    -- the subterm, as the checker's node has it at the recorded place
    let i ← decNodeW rd (← jget w "node")
    let pl ← jget w "place"
    let some n := Γ.nodes.find? (·.id == i) | bfail s!"non-normal terms: the checker has no node {i}"
    let facts ← match (pl.getObjValAs? Nat "prem").toOption, (pl.getObjValAs? Nat "conc").toOption,
        (pl.getObjValAs? Nat "act").toOption with
      | some k, _, _ => pure n.premises[k]?
      | _, some k, _ => pure n.conclusions[k]?
      | _, _, some k => pure n.actions[← actionIndex n.ref n.actions k]?
      | _, _, _ => bfail s!"non-normal terms at a place the checker's node does not have: {pl.compress}"
    let some a := (facts.bind (fun f => f.args[(pl.getObjValAs? Nat "arg").toOption.getD 0]?))
      | bfail s!"non-normal terms: node {i} has no argument at {pl.compress}"
    let ac := acOf T
    let sub := ntOfTerm ac [] (← decTermW rd (← jget w "subterm"))
    let some st := (subtermsOf a).findSome? fun t =>
        if ntOfTerm ac [] t != sub then none else redexAt T i t
      | bfail s!"non-normal terms: the recorded subterm is no redex of the checker's term at {pl.compress} of {i}"
    close st
  | "incompatible equalities" =>
    -- Tamarin's empty disjunction: every alternative of the checker's is refuted
    let tid ← jnat w "disj"
    let ent ← ctx.needD tid "incompatible equalities"
    let .pending d := ent.ref | bfail s!"incompatible equalities of Tamarin's disjunction {tid}, which the checker has applied"
    closeDisj T Γ d s!"incompatible equalities of {tid}"
  | other => bfail s!"a contradiction of a kind the checker does not have: `{other}`"

/-- **Tamarin's variants of a node** (`node` with `variantsId`) in the checker's case of the
    node: the pending disjunction of the case's pattern (`RuleCase.abs`), or applied where the
    case's rule is the variant. -/
def variantEntry (T : Theory) (c : Corr) (ev : Json) (rc : RuleCase) : BM (Option DEntry) := do
  match (ev.getObjValAs? Nat "variantsId").toOption with
  | none => pure none
  | some tid =>
    let vs ← jarrK ev "variantSubsts"
    match rc.abs with
    | none => pure (some { tid, ref := .applied })
    | some (a, ms) =>
      let cs := ms.map (fun m => altOfMember a rc.ren m.2)
      let ts ← vs.mapM c.listing
      pure (some { tid, ref := .pending rc.disj, alts := ← altCorr (acOf T) cs [] ts })

/-- Keep the unifier that produced each system, omitting identity bindings
    only from the correspondence used to follow the exported branch. -/
private def recordBindings (result : System) (σ : Subst) : System × Subst :=
  (result, σ.filter (fun p => p.2 != .var p.1))

private def withBindings (Γ : System) (σ : Subst) : System × Subst :=
  recordBindings (Γ.applySubst σ) σ

/-- Markers at a chain goal. A single `deadChain` can stand for several
    failed unifications. The checker enumerates all omitted extensions
    and checks the direct edge itself in `chainStep`. -/
def droppedWhys : List String := ["forbiddenEdge", "illegalCoerce", "openChain", "deadChain"]

/-- A case of a goal's step: a rule's case (with the rule or pattern it instantiates), an
    action of the goal's node, or a chain's direct edge. -/
inductive GCase where
  | rule (rc : RuleCase) (nr : NRule)
  | act (ai : Nat)
  | direct
  /-- The component `k` of a chain through a multiset union. -/
  | union (k : Nat)

def GCase.rc? : GCase → Option RuleCase
  | .rule rc _ => some rc
  | _ => none

/-- A goal determines a step for its live cases. Each case gives its
    successors paired with their bindings, and the goal fact against which
    to check a stale-goal witness. -/
structure GoalStep where
  step : List GCase → Step
  run : GCase → Option (List (System × Subst))
  goal : GCase → Option (Semantics.Fact TheoryTerm)

/-- The step of the premise goal `(i, v)` (`root`: the goal of the source that is derived,
    whose node is not in the system). -/
def premGoal (T : Theory) (root : Option (TimepointVar × Nat × Semantics.Fact TheoryTerm))
    (Γ : System) (i : TimepointVar) (v : Nat) : BM GoalStep := do
  let rs := (← read).tabs.rs
  let U := (← read).U
  let goal := premAt root Γ i v
  let vm := Γ.varsM
  let vt := Γ.varsT
  pure { step := fun cs => .premise i v (cs.filterMap GCase.rc?)
         run := fun c => match c, goal with
           | .rule rc _, some f => premCasePWith withBindings U T rs Γ vm vt i (premTgt root Γ i v) f rc
           | _, _ => none
         goal := fun _ => goal }

/-- The step of a goal of Tamarin's (`solveGoal`'s `goal`); an action goal at a node of the
    system is solved by the node's actions. -/
def goalStepOf (T : Theory) (ctx : Ctx) (Γ : System) (g : Json × Corr) : BM GoalStep := do
  let rs := (← read).tabs.rs
  let U := (← read).U
  let (goal, c) := g
  match evName goal with
  | "action" =>
    let fa ← goalAction T Γ c.rd goal
    let i ← c.node (← jget goal "at")
    match Γ.nodes.find? (·.id == i) with
    | some n => pure {
        step := fun cs => .actionAt fa i (cs.filterMap fun | .act ai => some ai | _ => none)
        run := fun | .act ai => actAtCaseWith withBindings U Γ n fa ai | _ => none
        goal := fun _ => some fa }
    | none =>
      let vm := Γ.varsM
      pure {
        step := fun cs => .action fa i (cs.filterMap GCase.rc?)
        run := fun | .rule rc _ => actCasePWith withBindings U T rs Γ vm fa i rc | _ => none
        goal := fun _ => some fa }
  | "premise" =>
    let p ← c.pos (← jget goal "p")
    premGoal T ctx.rootPrem Γ p.1 p.2
  | "chain" =>
    let p ← c.pos (← jget goal "p")
    let c ← c.pos (← jget goal "c")
    let some fc := (Γ.nodes.find? (·.id == c.1)).bind (·.conclusions[c.2]?) | bfail "chain start fact"
    let some fp := (Γ.nodes.find? (·.id == p.1)).bind (·.premises[p.2]?) | bfail "chain end fact"
    let vm := Γ.varsM
    let vt := Γ.varsT
    pure {
      step := fun cs => .chain c p (cs.any (· matches .direct)) (cs.filterMap GCase.rc?)
      run := fun
        | .direct => chainDirectWith withBindings U Γ c p fc fp
        | .rule rc _ => chainExtPWith withBindings U T rs Γ vm vt c p fc rc
        | _ => none
      goal := fun | .direct => some fp | _ => some fc }
  | other => bfail s!"the step of a goal {other}"

/-- The step of a chain goal through a multiset union (`unionChainStep`), from Tamarin's
    `chainUnion` event `ev` of one of its cases (its components `args` and its node `j` are
    those of every case), read with the map `ce` at the event: the cases are the direct edge
    and the components. For each component that is a message variable, `known` is a node
    variable of the system with the action `KU` of it before the chain's start (the first
    that the checker's `entails` shows); without one the component is loose (`loose`: a new
    variable `e` for the element that the hop concludes, and a new disjunction number from
    `looseDisjBase` on, the same for every loose component). A chain from a loose hop
    (Tamarin's reopened chain) fails, with its own message. -/
def unionGoalStep (T : Theory) (Γ : System) (g : Json × Corr) (ce : Corr) (ev : Json) :
    BM GoalStep := do
  let (goal, gc) := g
  let p ← gc.pos (← jget goal "p")
  let c ← gc.pos (← jget goal "c")
  let j ← ce.node (← jget ev "j")
  let comps ← (← jarrK ev "args").mapM ce.term
  let some fc := (Γ.nodes.find? (·.id == c.1)).bind (·.conclusions[c.2]?) | bfail "chain start fact"
  let some fp := (Γ.nodes.find? (·.id == p.1)).bind (·.premises[p.2]?) | bfail "chain end fact"
  let some s := kdArg fc | bfail "union chain: the chain's start is no KD fact"
  let S := sigSyms T.sig
  if (looseHop Γ c.1).isSome then
    bfail s!"union chain from the hop of a variable component of a union (a reopened chain) at {c.1}"
  -- the node variables of the system with an action `KU(z)`, before the chain's start
  let tps := Γ.varsT.eraseDups
  let vm := Γ.varsM
  -- (one new variable and one number for every loose component: each is in its own case, and
  -- cases that Tamarin finds equal up to a renaming of the components stay so, `sameAs`)
  let id0 := Γ.disjs.foldl (fun a D => if D.id ≥ looseDisjBase then max a (D.id + 1) else a) looseDisjBase
  let e := ((List.range 100).map (fun k => ({ name := s!"union.el{k}", sort := .msg } : Var))).find?
    (!vm.contains ·) |>.getD { name := "union.el", sort := .msg }
  let mut known : List (Var × TimepointVar) := []
  let mut loose : List (Var × Var × Nat) := []
  for t in comps do
    match t with
    | .var z =>
      if z.sort == .msg && !(known.any (·.1 == z) || loose.any (·.1 == z)) then
        match tps.find? (fun i => entails S Γ (.action (kuAct t) i) && entails S Γ (.less i c.1)) with
        | some i => known := known ++ [(z, i)]
        | none => loose := loose ++ [(z, e, id0)]
    | _ => pure ()
  let U := (← read).U
  if !loose.isEmpty then note "unionLoose"
  pure {
    step := fun cs => .unionChain c p (cs.any (· matches .direct)) j comps known loose
    run := fun
      | .direct => chainDirectWith withBindings U Γ c p fc fp
      | .union k => (comps[k]?).map fun t => [(unionCase Γ c p j s loose t, [])]
      | _ => none
    goal := fun | .direct => some fp | _ => none }

/-- Fresh-redundant variants can differ in shape from every variant in the
    export. Replay them as separate cases, discharged by `freshOrder`. -/
private def freshRedundant (a : NRule) : Bool :=
  a.rule.premises.any fun p => match p with
    | ⟨"Fr", false, [.var x]⟩ => freshConflict a.rule.premises x
    | _ => false

/-- Sort the operands of abstract pairings independently for each variant.
    For a given set of bindings for the other variables, the export tells
    us which message each operand denotes. `memberOk` checks the whole
    resulting instance against the actual variant modulo the axioms. -/
private def alignPairings (T : Theory) (gc : Corr) (ev : Json) (rc : RuleCase) :
    BM RuleCase := do
  if !T.sig.bp then return rc
  let some (a, ms) := rc.abs | return rc
  let some vs := (ev.getObjValAs? (List Json) "variantSubsts").toOption | return rc
  let rs := (← read).tabs.rs
  let wf := (← read).tabs.freshWF
  let rest := ms.filter fun (k,_) => !wf || !(rs[k]?).any freshRedundant
  let ms := if rest.isEmpty then ms else rest
  let operands := ((a.rule.premises ++ a.rule.actions ++ a.rule.conclusions).flatMap
    (·.args) |>.flatMap subtermsOf).flatMap (fun
      | .app "em" [.var x, .var y] => [x,y]
      | _ => []) |>.eraseDups
  if operands.isEmpty then return { rc with abs := some (a,ms) }
  let ts ← vs.mapM gc.listing
  let ac := acOf T
  let members := ms.map fun (k,m) =>
    let fixed := m.filter fun (x,_) => !operands.contains x
    let alignment : Option Subst := ts.findSome? fun τ => do
      let ρ ← imageMatch ac (fixed.map fun (x,r) => (r, τ.app x))
      let back := renM (ρ.map Prod.swap)
      let σ := fixed ++ operands.map (fun x => (x, (τ.app x).substF back))
      guard (memberOk T rs a (k,σ))
      pure σ
    (k, alignment.getD m)
  return { rc with abs := some (a,members) }

/-- A rule's case of a `node` decision, and the context of its branches: Tamarin's names of
    the node's new variables, and the disjunction of a node with several variants. -/
def ruleCase (T : Theory) (ctx : Ctx) (used : Thunk (Std.HashSet String)) (r : TRule) (idx : Nat) (id : TimepointVar)
    (ev : Json) : BM (GCase × BM Ctx) := do
  let (rc, nr) ← ruleCaseOf T r idx id
  let gc ← ctx.corr.intro used (newsOf ev)
  let rc ← alignPairings T gc ev rc
  pure (.rule rc nr, do
    let ctx := { ctx with corr := gc }
    pure (match ← variantEntry T gc ev rc with
      | some x => ctx.setD x
      | none => ctx))

/-- A case without successors can be omitted only when the record also
    ends at the equation store. The checker independently tests coverage of
    all omitted cases. Require a `pruned` `eqStore` entry
    whose last event is a dead `eqs` without unifier, or whose equation clashes by its shape
    (`clash`: rules or facts of other shapes, no unification). -/
def deadCase (what : String) (brs : List UBr) (evaluated : Bool := true) : BM Unit := do
  for b in brs do
    let c := b.cont
    let ok := match c, b.log.getLast? with
      | .pruned "eqStore" x, last => jhas x "clash" || match last with
        | some e => evName e == "eqs" && (e.getObjValAs? Bool "dead").toOption == some true &&
            (e.getObjValAs? String "reason").toOption == some "noUnifier"
        | none => false
      | _, _ => false
    if !ok then
      let reason := if evaluated then "the checker found no unifier" else "the checker could not evaluate the case"
      bfail s!"{what}: {reason}, but the record has no equation-store refutation ({c.key})"

/-- **A goal for which no rule has a fact** (`noRule`): a premise goal (`among` =
    `"conclusions"`) or an action goal (`"actions"`, `"nodeActions"`: at a node of the system,
    the goal of the entry's `solveGoal`, `ctx.goal`) whose fact (`witness.fact`) no rule has,
    by name, persistence and arity. The record names no premise (the solver finds the
    premise of the `irecv` node of a `KD` premise without a goal): it is the open premise
    with that fact. The checker's step for it has no case. -/
def noRuleStep (T : Theory) (ctx : Ctx) (Γ : System) (x : Json) : BM BTree := do
  let w ← jget x "witness"
  let among ← jstr w "among"
  let f ← ctx.corr.fact (← jget w "fact") (among != "conclusions")
  match among, ctx.goal with
    | "conclusions", _ =>
      let open_ := Γ.nodes.flatMap fun n => n.premises.zipIdx.filterMap fun (q, k) =>
        if q == f && !Γ.edges.any (·.2 == (n.id, k)) then some (n.id, k) else none
      let some (i, k) := open_.head? | bfail s!"noRule: the system has no open premise {reprStr f}"
      pure (.step (.base (.premise i k [])) [])
    | "actions", some g | "nodeActions", some g => pure (.step ((← goalStepOf T ctx Γ g).step []) [])
    | _, _ => bfail s!"noRule among {among} without the goal's solveGoal"

/-- What the builder has for a case of a step: a certificate (with the names of Tamarin's
    cases that it continues), or a reference to a sibling case `i` (counted in the list the
    case is in) that it is equal to after the renaming `ρ` (`Step.sameAs`). -/
inductive Sub where
  | cert (c : BTree) (cases : List String)
  | same (i : Nat) (ρ : List (Var × Var))

/-- A reference to a sibling in a list that starts `n` places later. -/
def Sub.shift (n : Nat) : Sub → Sub
  | .cert c t => .cert c t
  | .same i ρ => .same (i + n) ρ

/-- The names of Tamarin's cases that branches continue. -/
def subTags (brs : List (List Json × Cont)) : List String :=
  brs.filterMap fun b => match b.2 with
    | .node n => some n.name
    | _ => none

/-- A redundant branch can name a proof node, a source case or a refined
    application. Only an application needs the branch's event log. -/
private def Cont.keptBy (cont : Cont) (entry : Json) (log : Thunk (List Json)) : Bool :=
  let keep := (entry.getObjVal? "keep").toOption.getD .null
  match keep, cont with
  | .str name, .node n => n.name == name
  | .num _, .caseEnd k _ => !jhas entry "caseId" && toJson k == keep
  | .num _, _ => jhas entry "caseId" && log.get.any fun e =>
      evName e == "appEnd" && (e.getObjVal? "refinedIdx").toOption == some keep
  | _, _ => false

/-- A sibling compared at the end of the proof step may close by contradiction.
    Borrow just that final hint. The dropped case must replay its own log and the
    checker must establish the contradiction in the resulting system. -/
def closingLog? (entry : Json) (dLog kLog : List Json) : Option (List Json) := do
  guard ((entry.getObjValAs? String "compared").toOption == some "stepEnd")
  let last ← kLog.getLast?
  guard (evName last == "contradiction")
  pure (dLog ++ [last])

/-- A comparison after simplification can instead point to a live subtree.
    Replay the dropped branch's own log, composing its last rename with
    the comparison map. Every step of the kept continuation must check
    again in the dropped system. -/
def redundantReplay? (entry : Json) (dLog : List Json) (kept : List Json × Cont) :
    Option (List Json × Cont) := do
  if let some log := closingLog? entry dLog kept.1 then
    -- A nested fork must not append the same closing hint a second time.
    return (log, .pruned "replayed" entry)
  guard ((entry.getObjValAs? String "compared").toOption == some "stepEnd")
  guard (kept.2 matches .node _)
  let ren ← (entry.getObjValAs? (List Json) "renaming").toOption
  if ren.isEmpty then return (dLog, kept.2)
  let last ← dLog.getLast?
  guard (evName last == "rename")
  let pairs ← (last.getObjValAs? (List Json) "map").toOption
  let renamed ← pairs.mapM fun p => do
    let .arr #[a, b] := p | none
    let target := ren.findSome? fun
      | .arr #[x, y] => if x == b then some y else none
      | _ => none
    pure (Json.arr #[a, target.getD b])
  return (dLog.dropLast ++ [last.setObjVal! "map" (.arr renamed.toArray)], kept.2)

/-- A named sibling of a redundant equation-store branch can supply a
    closing hint or continuation. Keep the dropped branch's own log.
    The split still checks the resulting proof in that branch's system. -/
def splitReplay? (brs : List (List Json × Cont)) (rest : List Json) (c : Cont) :
    Option (List Json × Cont) := do
  let .pruned "redundant" entry := c | none
  let name ← (entry.getObjValAs? String "keep").toOption
  brs.findSome? fun kept => do
    let .node n := kept.2 | none
    guard (n.name == name)
    redundantReplay? entry rest kept

/-- Where Tamarin compares a branch it drops as `redundant` with the one it keeps, for a branch
    of a fork with the map `c` at its head: Tamarin's variables there, and the map there in
    the names of the fork's system (`c` after the renamings of the branch's events up to that
    point; a variable that an event announces again is the fork's, which steps after the fork
    rename for the checker, and one that is new there is none of the fork's). At the end of a
    source's application (`atApp`: the entry's `compared` is `refineEnd`), the
    variables of the map there that its last `subst` does not eliminate; otherwise those that
    the branch's last `rename` gives, or without one every variable of the map that the
    store's substitution, the last `subst`, does not eliminate. -/
def cmpNames (Γ : System) (c : Corr) (out : Option Corr) (log : List Json) (atApp : Bool) : BM (List String × Corr) := do
  let renamed (l : List Json) : BM Corr := do
    pure (← l.foldlM (fun (c, out) e => match evName e, out with
      | "rename", _ => do pure (← c.take Γ e, out)
      | "appEnd", some o => pure (c.appEnd o ((e.getObjValAs? (List Json) "back").toOption.getD []), none)
      | _, _ =>
        -- (a variable that an event after the fork introduces is no variable of the fork's
        -- system: `†`; one that it announces again keeps its name)
        do pure (← (newsOf e).foldlM (fun (c : Corr) x => match varKeyJ x with
          | some k => if c.m.contains k then pure c else do
            pure { c with m := c.m.insert k (← imgOfVar (x.setObjVal! "n" (toJson ("†" ++ ((x.getObjValAs? String "n").toOption.getD ""))))) }
          | none => pure c) c, out)) (c, out)).1
  let elimIn (l : List Json) : List String :=
    (domOf l.toArray).toList.filterMap fun (_, v) => varKeyJ v
  if atApp then
    let app := log.takeWhile (evName · != "appEnd")
    let c' ← renamed app
    let elim := elimIn app
    pure ((c'.m.toList.map (·.1)).filter (!elim.contains ·), c')
  else
    let renames := log.filter (evName · == "rename")
    let elim := elimIn log
    let ws ← match renames.getLast? with
      | some e => do pure ((← decRenaming (← jget e "map")).filterMap (varKeyJ ·.2))
      | none => pure ((c.m.toList.map (·.1)).filter (!elim.contains ·))
    pure (ws, ← renamed log)

/-- A branch that Tamarin drops as `redundant` (`removeRedundantCases`), whose case it keeps
    is the branch `kept` of the same fork: the renaming of the checker's variables of the
    dropped branch's system onto those of the kept one's, from Tamarin's `renaming` (in the
    names where it compares the two systems, `cmpNames`, of each branch). -/
def redundantRen (entry : Json) (Γj Γi : System) (dLog : List Json) (dc : Ctx)
    (kLog : List Json) (kc : Ctx) : BM (List (Var × Var)) := do
  let atApp := (entry.getObjValAs? String "compared").toOption == some "refineEnd"
  let ren := (← decRenaming ((entry.getObjVal? "renaming").toOption.getD (Json.arr #[]))).filterMap
    fun (a, b) => do pure (← varKeyJ a, ← varKeyJ b)
  let (ws, dC) ← cmpNames Γj dc.corr dc.corrOut dLog atApp
  let (_, kC) ← cmpNames Γi kc.corr kc.corrOut kLog atApp
  let look (c : Corr) (what k : String) : BM Img := match c.m[k]? with
    | some t => pure t
    | none => bfail s!"{what} uses a variable the correspondence does not hold: {k}"
  let dN (k : String) := look dC "the dropped branch at the compare point" k
  let kN (k : String) := look kC "the kept branch at the compare point" k
  let vj := Γj.varsM
  let vi := Γi.varsM
  -- (every variable of the dropped system there, with its variable of the kept one: a
  -- bijection)
  let mut ρ : List (Var × Var) := []
  for w in ws ++ ren.map (·.1) do
    match ← dN w, ← kN ((ren.lookup w).getD w) with
    | .n _, _ => continue
    | .t (.var y), .t (.var z) =>
      if !vj.contains y || !vi.contains z then continue
      match ρ.lookup y, (ρ.find? (·.2 == z)).map (·.1) with
      | some z', _ => if z' != z then bfail s!"redundant: Tamarin's renaming gives {y.name} two names, {z'.name} and {z.name}"
      | none, some y' => bfail s!"redundant: Tamarin's renaming gives {y'.name} and {y.name} one name, {z.name}"
      | none, none => ρ := ρ ++ [(y, z)]
    | _, _ => pure ()
  ρ := ρ.filter fun p => p.1 != p.2
  pure ρ

/-- The names of the checker's case `Δ` of a source applied to a goal at `ia` of `Γ`. Tamarin
    renames the case twice: away from the variables of the goal (`R`, the first `rename` of
    its record of the application), and after the unification to new variables of the system
    (`inst`, its images read through the map). A variable of the checker's case gets the second name of the variable
    of Tamarin's record that it is (`leaf.names`: the case's terms of the record's variables), and
    its name in the application if Tamarin's unification eliminates it or the application
    has no `inst` (one without a branch), a name of the builder's if the record has none.
    Also the checker's terms of the names of `R`, in which the application's events are. -/
def caseNaming (used : Thunk (Std.HashSet String)) (leaf : Leaf) (ia : TimepointVar)
    (R : List (Json × Json)) (inst : List (Json × Img)) :
    BM (List (Var × Var) × List (TimepointVar × TimepointVar) × List (String × Img)) := do
  let (dM, dT) := leaf.domain.get
  let mut pM : List (Var × Var) := []
  let mut pT : List (TimepointVar × TimepointVar) := []
  -- (the variables of Tamarin's record that are no variable of the case, under `R`)
  let mut other : List (Json × Img) := []
  -- (the variables of Tamarin's record under `R`, with the variable of the case)
  let mut tailM : List (Json × Var) := []
  let mut tailT : List (Json × TimepointVar) := []
  for (a, b) in R do
    match leaf.names[(varKeyJ a).getD ""]? with
    | none => pure ()
    | some t =>
      match t with
      | .n x =>
          if !dT.contains x then other := other ++ [(b, t)] else
          tailT := tailT ++ [(b, x)]
          if leaf.system.iface.tps.head? == some x then
            if !pT.any (·.1 == x) then pT := pT ++ [(x, ia)]
          else if !pT.any (·.1 == x) then
            if let some (.n f) := inst.lookup b then pT := pT ++ [(x, f)]
      | .t (.var x) =>
          if !dM.contains x then other := other ++ [(b, t)] else
          tailM := tailM ++ [(b, x)]
          if !pM.any (·.1 == x) then
            if let some (.t (.var f)) := inst.lookup b then pM := pM ++ [(x, f)]
      | _ => other := other ++ [(b, t)]
  -- (a variable that Tamarin's unification eliminates: its name in the application, which
  -- the system does not use)
  let taken (n : String) := used.get.contains n ||
    pM.any (fun p => p.2.name == n) || pT.any (fun p => p.2.name == n)
  for x in dM do
    if !pM.any (·.1 == x) then
      let y : Var ← match tailM.find? (·.2 == x) with
        | some (b, _) => decVar (freshJ taken b)
        | none => pure ⟨← freshName x.name, x.sort⟩
      pM := pM ++ [(x, y)]
  for t in dT do
    if !pT.any (·.1 == t) then
      if leaf.system.iface.tps.head? == some t then pT := pT ++ [(t, ia)]
      else
        let y : TimepointVar ← match tailT.find? (·.2 == t) with
          | some (b, _) => decNode (freshJ taken b)
          | none => pure ⟨← freshName t.name⟩
        pT := pT ++ [(t, y)]
  -- the events of the application are in the names of `R`
  let key (b : Json) : String := (varKeyJ b).getD ""
  let mTail : List (String × Img) :=
    tailM.filterMap (fun (b, x) => (pM.lookup x).map fun y => (key b, .t (.var y))) ++
    tailT.filterMap (fun (b, x) => (pT.lookup x).map fun y => (key b, .n y)) ++
    other.map (fun (b, t) => (key b, t.sub (pM.map fun (x, y) => (x, .var y)) pT))
  pure (pM, pT, mTail)

/-- The step `s` on `Γ` with its cases: the certificates, and `Step.sameAs` for the
    references, which the checker's step must accept (`tbl`: the sources, for a step that
    applies one). -/
def stepOfM (T : Theory) (Γ : System) (s : Step) (subs : List Sub) (tbl : List Source := []) :
    BM BTree := do
  let refs : List (Nat × Nat × List (Var × Var)) := subs.zipIdx.filterMap fun
    | (.same i ρ, j) => some (j, i, ρ)
    | _ => none
  let certs : List BTree := subs.filterMap fun
    | .cert c _ => some c
    | .same _ _ => none
  if refs.isEmpty then return .step s certs
  let shown : List (Nat × Nat × List (String × String)) := refs.map fun r =>
    (r.1, r.2.1, r.2.2.map fun (p : Var × Var) => (p.1.name, p.2.name))
  let st := Step.sameAs s refs
  match st.applyU (← read).U T (← read).tabs tbl Γ with
  | some Γs =>
    if Γs.length == certs.length then pure (.step st certs)
    else bfail s!"sameAs {shown}: {Γs.length} cases for {certs.length} certificates"
  | none =>
    -- (the first field where a reference's two systems differ, for diagnosis)
    let diff : String := match s.applyU (← read).U T (← read).tabs tbl Γ, refs.head? with
      | some Γs, some (j, i, ρ) => match Γs[j]?.bind (renameStep ρ [] ·), Γs[i]? with
        | some [Γj], some Γi =>
          let S := sigSyms T.sig
          if !pairAll (Node.eqv S) Γj.nodes Γi.nodes then s!"nodes {(reprStr (Γj.nodes.zip Γi.nodes |>.filter (fun (a, b) => !Node.eqv S a b) |>.take 2)).take 1500}"
          else if Γj.edges != Γi.edges then s!"edges {reprStr Γj.edges} vs {reprStr Γi.edges}"
          else if Γj.chains != Γi.chains then s!"chains {reprStr Γj.chains} vs {reprStr Γi.chains}"
          else if Γj.less != Γi.less then s!"less {reprStr Γj.less} vs {reprStr Γi.less}"
          else if !GF.eqvSet S Γj.formulas Γi.formulas then s!"formulas {Γj.formulas.length} vs {Γi.formulas.length}"
          else if !pairAll (Disj.eqv S) Γj.disjs Γi.disjs then s!"disjs {(reprStr Γj.disjs).take 1200} vs {(reprStr Γi.disjs).take 1200}"
          else "iface"
        | _, _ => "no systems"
      | _, _ => "no step"
    bfail s!"the checker does not accept the cases (case, sibling, renaming) {shown} as their siblings renamed (sameAs): {diff}"

/-! ## Debug: the checker's system against Tamarin's (`--cert-snapshots`)

Not part of a certificate: with `BEnv.snap`, each proof node and each case of a source whose
export has `system` (Tamarin's system there, in its names) is compared with the checker's,
through the map. The differences are classed: `unmapped` (a name the map does not hold),
`node`/`extraNode`/`nodeTwice` (node ids), `prem`/`act`/`conc` (a rule instance's facts modulo
AC), `mergedInst` (those of a node of a deferred merge, whose instance is the checker's first
of the merged ones, equal to Tamarin's modulo the merge's disjunction), `edge`/`extraEdge`, `goalEdge` (Tamarin's edge into the goal's node of a source's
derivation, which the checker does not have), `less`/`extraLess`, `edgeLess` (the checker's
ordering of the ends of such an edge), `goalAct`/`extraAct` (action goals, solved or not,
against the checker's action atoms), `openPrem`/`closedPrem` (Tamarin's unsolved premise goals
that no edge reaches against the checker's premises without an edge, chain or `KU` fact),
`chain`/`extraChain` (unsolved chain goals), `formula`/`solvedFormula`/`lemma` (Tamarin's, by
its store, that the checker does not have) and
`extraFormula` (the checker's that are no action atoms), up to bound names and the split of
conjunctions, `false` (Tamarin's store is contradictory), `disj`/`disjApplied`/`disjGone`/`disjAlts`/`extraDisj` (the store's
disjunctions through the id map). -/

/-- The differences between the checker's system `Γ` (with Tamarin's disjunctions `ds`) and
    Tamarin's snapshot `s`, read through the map `c`: (class, what). -/
def snapDiff (T : Theory) (c : Corr) (ds : List DEntry) (merged : List TimepointVar) (Γ : System) (s : Json) :
    BM (List (String × String)) := do
  let ac := acOf T
  let nf (f : Semantics.Fact TheoryTerm) := (f.name, f.persistent, f.args.map (ntOfTerm ac []))
  let dec {α : Type} (x : BM α) : BM (Except String α) := tryCatch (.ok <$> x) (pure ∘ .error)
  let mut out : List (String × String) := []
  let mut ids : List TimepointVar := []
  for n in ← jarrK s "nodes" do
    match ← dec (do pure (← c.node (← jget n "id"), ← decRuleW c.rd (← jget n "rule"))) with
    | .error e => out := out ++ [("unmapped", e)]
    | .ok (i, r) =>
      ids := ids ++ [i]
      match Γ.nodes.filter (·.id == i) with
      | [] => out := out ++ [("node", s!"{i} ({r.name})")]
      | [m] =>
        for (k, a, b) in [("prem", r.premises, m.premises), ("act", r.actions, m.actions),
            ("conc", r.conclusions, m.conclusions)] do
          -- (the conclusion of a loose union hop is an element of Tamarin's, by design)
          if a.map nf != b.map nf && !(k == "conc" && (looseHop Γ i).isSome) then
            out := out ++ [(if merged.contains i then "mergedInst" else k, s!"{i} ({r.name}): Tamarin {reprStr a}, checker {reprStr b}")]
      | _ => out := out ++ [("nodeTwice", s!"{i}")]
  for m in Γ.nodes do
    if !ids.contains m.id then out := out ++ [("extraNode", s!"{m.id}")]
  let pairs {α : Type} [BEq α] [ToString α] (k : String) (ts cs : List α) : List (String × String) :=
    (ts.filter (!cs.contains ·)).map (k, toString ·) ++
      (cs.filter (!ts.contains ·)).map ("extra" ++ k.capitalize, toString ·)
  let pos2 (x : Json) : BM (NodePos × NodePos) := do
    let [a, b] ← jarr x | bfail "malformed edge"
    pure (← c.pos a, ← c.pos b)
  -- (an edge into a node the checker does not have: in a source's derivation the goal's
  -- node, whose premise is the source's goal, `goalEdge`; the checker orders the edge's ends
  -- instead, `edgeLess`)
  let es ← match ← dec ((← jarrK s "edges").mapM pos2) with
    | .ok es => pure es
    | .error e => do out := out ++ [("unmapped", e)]; pure []
  let (ge, es') := es.partition fun e => !Γ.nodes.any (·.id == e.2.1)
  out := out ++ ge.map (fun e => ("goalEdge", toString e)) ++ pairs "edge" es' Γ.edges
  match ← dec ((← jarrK s "less").mapM fun x => do pure (← c.node (← jget x "i"), ← c.node (← jget x "j"))) with
  | .ok ls =>
    let (el, more) := (Γ.less.filter (!ls.contains ·)).partition fun l => es.any (fun e => (e.1.1, e.2.1) == l)
    out := out ++ (ls.filter (!Γ.less.contains ·)).map (fun l => ("less", toString l)) ++
      el.map (fun l => ("edgeLess", toString l)) ++ more.map (fun l => ("extraLess", toString l))
  | .error e => out := out ++ [("unmapped", e)]
  -- goals: actions (solved or not), unsolved premises and chains
  let mut acts : List (Semantics.Fact TheoryTerm × TimepointVar) := []
  let mut prems : List NodePos := []
  let mut chains : List (NodePos × NodePos) := []
  for x in ← jarrK s "goals" do
    let g ← jget x "goal"
    let solved := (x.getObjValAs? Bool "solved").toOption == some true
    match ← dec (do match evName g with
      | "action" => pure (some (← c.fact (← jget g "fact") true, ← c.node (← jget g "at")), none, none)
      | "premise" =>
        -- (a premise goal that an edge reaches is solved, whatever its flag)
        let p ← c.pos (← jget g "p")
        if solved || es.any (·.2 == p) then pure (none, none, none) else pure (none, some p, none)
      | "chain" => if solved then pure (none, none, none) else pure (none, none, some (← c.pos (← jget g "c"), ← c.pos (← jget g "p")))
      | _ => pure (none, none, none)) with
    | .ok (a, p, ch) => acts := acts ++ a.toList; prems := prems ++ p.toList; chains := chains ++ ch.toList
    | .error e => out := out ++ [("unmapped", e)]
  let cActs := Γ.formulas.filterMap fun g => match g with
    | .ato (.action fa i) => some (nf fa, i)
    | _ => none
  let tActs := acts.map fun (f, i) => (nf f, i)
  out := out ++ (tActs.filter (!cActs.contains ·)).map (fun a => ("goalAct", reprStr a)) ++
    (cActs.filter (!tActs.contains ·)).map (fun a => ("extraAct", reprStr a))
  -- (a `KU` premise is solved by an action, `kuPremise`, not by an edge)
  let open_ := Γ.nodes.flatMap fun n => n.premises.zipIdx.filterMap fun (f, k) =>
    if f.name == "KU" || Γ.edges.any (·.2 == (n.id, k)) || Γ.chains.any (·.2 == (n.id, k)) then none
    else some (n.id, k)
  out := out ++ (prems.filter (!open_.contains ·)).map (fun p => ("closedPrem", toString p)) ++
    (open_.filter (!prems.contains ·)).map (fun p => ("openPrem", toString p))
  out := out ++ pairs "chain" chains Γ.chains
  -- formulas, up to bound names and the split of conjunctions; a missing one is classed by
  -- Tamarin's store (`formula`, `solvedFormula`, `lemma`)
  let rec conjs : NG → List NG
    | .conj gs => gs.flatMap conjs
    | g => [g]
  let cs := (Γ.formulas.filterMap fun g => match g with
    | .ato (.action ..) => none
    | g => some (ngOf ac [] g)).flatMap conjs
  let mut ts : List NG := []
  for (k, key) in [("formula", "formulas"), ("solvedFormula", "solvedFormulas"), ("lemma", "lemmas")] do
    match ← dec ((← jarrK s key).mapM (decNG c.rd ac)) with
    | .ok gs =>
      let gs := gs.flatMap conjs
      ts := ts ++ gs
      out := out ++ (gs.filter (!cs.contains ·)).map (fun g => (k, s!"{(reprStr g).take 400}"))
    | .error e => out := out ++ [("unmapped", e)]
  out := out ++ (cs.filter (!ts.contains ·)).map (fun g => ("extraFormula", s!"{(reprStr g).take 400}"))
  -- the equation store: its disjunctions through the id map
  let st ← jget s "eqStore"
  if (st.getObjValAs? Bool "false").toOption == some true then out := out ++ [("false", "")]
  let mut held : List Nat := []
  for x in ← jarrK st "disj" do
    let tid ← jnat x "id"
    let n := (← jarrK x "substs").length
    match ds.find? (·.tid == tid) with
    | none => out := out ++ [("disj", s!"{tid}")]
    | some { ref := .applied, .. } => out := out ++ [("disjApplied", s!"{tid}")]
    | some { ref := .pending d, alts, .. } =>
      held := held ++ [d]
      match Γ.disjs.find? (·.id == d) with
      | none => out := out ++ [("disjGone", s!"{tid} (checker {d})")]
      | some D => if alts.length != n || D.alts.length != n then
          out := out ++ [("disjAlts", s!"{tid}: Tamarin {n}, checker {D.alts.length} (map {alts.length})")]
  for D in Γ.disjs do
    if !held.contains D.id && D.id < looseDisjBase then
      out := out ++ [("extraDisj", s!"{D.id} ({D.alts.length} alternatives)")]
  pure out

/-- Debug (`BEnv.snap`): compare the checker's system at a proof node or the end of a source's
    case with Tamarin's snapshot there; each class is counted (`snap:<class>`) and the first
    of each kept with its path (`BState.snapFirst`). A map image that names a variable the
    checker's system does not have is an error. -/
def snapCheck (T : Theory) (ctx : Ctx) (Γ : System) (s : Json) : BM Unit := do
  if !(← read).snap then return
  -- the map's image of each variable of Tamarin's nodes, edges and orderings names variables
  -- of the checker's system: an image that names none of them is an error
  let (vm, vt) := (Γ.varsM, Γ.varsT)
  for x in ["nodes", "edges", "less"].flatMap (fun f => varsJson ((s.getObjVal? f).toOption.getD .null)) |>.eraseDups do
    let img? := (varKeyJ x).bind (ctx.corr.m[·]?)
    let bad := match img? with
      | some (.t t) => if t.vars.all vm.contains then none else some (reprStr t)
      | some (.n i) => if vt.contains i then none else some i.name
      | none => none
    if let some img := bad then
      bfail s!"snapshot at {ctx.path.reverse}: the map takes Tamarin's {x.compress} to {img}, which names a variable that the checker's system does not have"
  for (k, d) in ← snapDiff T ctx.corr ctx.disjs ctx.merged Γ s do
    note s!"snap:{k}"
    -- (one line, without the namespaces of the reprs)
    let d := " ".intercalate (((d.replace "Tamarin.Cert.Builder." "").replace "Tamarin.Semantics." "").splitOn "\n" |>.map (·.trimAscii.toString))
    modify fun st => if st.snapFirst.any (·.1 == k) then st else
      { st with snapFirst := st.snapFirst ++ [(k, s!"{ctx.path.reverse}: {d.take 1500}")] }

/-- A negated correspondence claim may require that no action matching
    `a` occurs before `i`. Use the first such clause as a search hint. -/
def excludedEarlier (Γ : System) : Option (GF × Semantics.Fact TheoryTerm × TimepointVar) :=
  Γ.formulas.findSome? fun g => do
    let .guarded .all _ [.action a t] (.guarded .all [] [.less u i] (.disj [])) := g | none
    guard (t == u)
    pure (g, a, i)

/-- An actual action contradicts the clause only when its strict order is
    entailed too. The two universal instantiations check these separately. -/
def closeEarlier (T : Theory) (b : BEnv) (Γ : System) : Option BTree := do
  let (g, a, i) ← excludedEarlier Γ
  let .guarded .all xs [.action _ t] _ := g | none
  Γ.nodes.findSome? fun n => n.actions.findSome? fun e => do
    guard (e.name == a.name)
    let μ ← matchFactsS [] [a] [e]
    let st := Step.all g (μ.filter (fun p => xs.contains (.msg p.1))) [(t, n.id)]
    let some [Δ] := st.applyU b.U T b.tabs [] Γ | none
    let q := Step.all (.guarded .all [] [.less n.id i] gfalse) [] []
    let some [Δ'] := q.applyU b.U T b.tabs [] Δ | none
    let some [] := (Step.disj gfalse).applyU b.U T b.tabs [] Δ' | none
    pure (.step (.base st) [.step (.base q) [.step (.base (.disj gfalse)) []]])

/-- Reject incompatible goals before allocating fresh names for all the cases. -/
private def sourceMatch (T : Theory) (pat f : Semantics.Fact TheoryTerm) : Option Subst := do
  guard (pat.persistent == f.persistent)
  let μ ← matchFactsS [] [pat] [f]
  guard (μ.all fun (x,u) => sortOk T.sig x.sort u)
  return μ.reverse

private def applyFresh (T : Theory) (ctx : Ctx) (Γ : System) (ent : SrcEntry) (i : TimepointVar)
    (k : Nat) (f : Semantics.Fact TheoryTerm) (μ : Subst) : BM (Option (SrcApp × List System)) := do
  let used := Thunk.mk fun _ => usedNames Γ
  let rens ← ent.src.cases.mapM fun (Δ, _) => do
    let (vars, nodes, _) ← caseNaming used {system := Δ, cases := []} i [] []
    pure ({ vars, nodes } : CaseNames)
  let app : SrcApp := { src := ent.idx, fact := f, node := i, prem := k, μ, rens }
  let b ← read
  let some systems := applySource b.U T (ctx.tab.map (·.src)) app Γ | return none
  return some (app, systems)

/-- Apply a previously checked source using fresh names throughout. -/
def freshSource (T : Theory) (ctx : Ctx) (Γ : System) (ent : SrcEntry) (i : TimepointVar)
    (k : Nat) (f : Semantics.Fact TheoryTerm) : BM (Option (SrcApp × List System)) := do
  let some μ := sourceMatch T ent.src.fact f | return none
  applyFresh T ctx Γ ent i k f μ

private structure SourceGoal where
  kind : GKind
  node : TimepointVar
  fact : Semantics.Fact TheoryTerm
  prem : Nat := 0
  /-- Position in the input formulas for an action goal. -/
  formulaIdx : Option Nat := none

private def actionGoals (Γ : System) (applied : Option TimedAction := none) : List SourceGoal :=
  Γ.formulas.zipIdx.filterMap fun (g, k) => do
    let .ato (.action f i) := g | none
    guard (applied != some (i, f))
    return { kind := .act, node := i, fact := f, formulaIdx := some k }

/-- Source application appends formulas and substitutes in place. Recover
    the action at its original position even when unification changed it. -/
private def SourceGoal.afterApply (g : SourceGoal) (Δ : System) : Option TimedAction := do
  let .ato (.action f i) ← Δ.formulas[← g.formulaIdx]? | none
  return (i, f)

/-- Try compatible sources in order of increasing case count. Bound
    matching work separately from the number of live systems to solve.
    Many cases of a broad source may have no unifier for this goal.
    A failed attempt must not consume names or record dependencies. -/
private def trySources (T : Theory) (ctx : Ctx) (Γ : System) (goals : List SourceGoal)
    (finish : SourceGoal → System → BM (Option BTree)) (single := false) : BM (Option BTree) := do
  if goals.isEmpty then return none
  let start ← get
  let mut matchesLeft := 1024
  let mut systemsLeft := 256
  let sources := ctx.tab.mergeSort fun a b =>
    if a.src.cases.length == b.src.cases.length then a.id ≤ b.id
    else a.src.cases.length < b.src.cases.length
  for g in goals do
    for ent in sources do
      if single && ent.src.cases.length > 1 then break
      if ent.src.kind != g.kind then continue
      let some μ := sourceMatch T ent.src.fact g.fact | continue
      let cost := 1 + ent.src.cases.length
      if cost > matchesLeft then continue
      matchesLeft := matchesLeft - cost
      set start
      let some (app, systems) ← applyFresh T ctx Γ ent g.node g.prem g.fact μ | continue
      if systems.length > systemsLeft then continue
      systemsLeft := systemsLeft - systems.length
      let mut trees := []
      for Δ in systems do
        let some tree ← finish g Δ | break
        trees := tree :: trees
      if trees.length == systems.length then
        modify fun s => { s with extraRefs := ent.id :: s.extraRefs }
        return some (.step (.base (.source app)) trees.reverse)
  set start
  return none

/-- Before branching on a premise, try the same source on a premise
    carrying a compound argument of the excluded action. Try just one
    candidate and require a closing proof for every resulting system. -/
def closeEarlierSource (T : Theory) (ctx : Ctx) (Γ : System) (srcId : Nat) : BM (Option BTree) := do
  let some (_, a, i) := excludedEarlier Γ | return none
  let some ent := ctx.tab.find? (·.id == srcId) | return none
  let .prem := ent.src.kind | return none
  let some n := Γ.nodes.find? (·.id == i) | return none
  let S := sigSyms T.sig
  let some (f, k) := n.premises.zipIdx.find? fun (f, _) =>
    f.name == ent.src.fact.name && f.args.any fun u =>
      (u matches .app ..) && a.args.any (Term.eqv S u)
    | return none
  let some (app, systems) ← freshSource T ctx Γ ent i k f | return none
  let b ← read
  let some trees := systems.mapM (closeEarlier T b) | return none
  return some (.step (.base (.source app)) trees)

/-- An excluded joint witness whose guards include an equation and multiple
    actions at the same time. Only try a small group of premises. -/
def excludedJoint (Γ : System) : Option (GF × List QVar × List GAtom) :=
  Γ.formulas.findSome? fun g => do
    let .guarded .all xs gs (.disj []) := g | none
    guard (gs.any (· matches .eq ..))
    let ts := gs.filterMap fun a => match a with | .action _ t => some t | _ => none
    guard (ts.length <= 3 && ts.eraseDups.length < ts.length)
    return (g, xs, gs)

/-- Two appearances of one action time can come from distinct source
    applications. Try to identify their predecessors by a time equality,
    then their consumers by linearity. Both reasons must check. -/
def joinActions (T : Theory) (b : BEnv) (Γ : System) (i j : TimepointVar) :
    Option (System × List Step) := do
  let ((u,c),(_,k)) ← Γ.edges.find? (·.2.1 == i)
  let ((v,_),_) ← Γ.edges.find? (fun ((_,c'),d) => c == c' && d == (j,k))
  Γ.formulas.findSome? fun q => do
    let .guarded .all _ _ (.ato (.teq p r)) := q | none
    let steps := [Step.all q [] [(p,u),(r,v)], .merge .teq u v, .merge (.linear (u,c) k) i j]
    let Δ ← steps.foldlM (fun sys st => do
      let some [next] := st.applyU b.U T b.tabs [] sys | none
      pure next) Γ
    return (Δ, steps)

/-- Pick witnesses fixed by ordered action arguments and one equation.
    The checker verifies all guards, including the remaining equations,
    modulo the theory's axioms. -/
def closeJoint (T : Theory) (b : BEnv) (Γ : System) : Option BTree := do
  let (g, xs, gs) ← excludedJoint Γ
  let S := sigSyms T.sig
  let mut ms : Subst := []
  let mut ts : List (TimepointVar × TimepointVar) := []
  let mut sys := Γ
  let mut steps : Array Step := #[]
  for atom in gs do
    let .action a t := atom | continue
    let (i, bs) ← sys.nodes.findSome? fun n => n.actions.findSome? fun e => do
      guard (a.name == e.name)
      let bs ← (a.args.zip e.args).foldlM (fun acc (p, u) => fixedBindings (acOf T) acc p u) ms
      guard (Fact.eqv S e (a.substF (instM xs bs)))
      return (n.id, bs)
    ms := bs
    if let some j := ts.lookup t then
      if i != j then
        let (Δ, joins) ← joinActions T b sys j i
        steps := steps ++ joins.toArray
        sys := Δ
    else ts := (t,i) :: ts
  gs.findSome? fun a => do
    let .eq l r := a | none
    let bs ← matchTermS ms r l
    let st := Step.all g (bs.filter (fun p => xs.contains (.msg p.1))) ts
    let some [Δ] := st.applyU b.U T b.tabs [] sys | none
    let some [] := (Step.disj gfalse).applyU b.U T b.tabs [] Δ | none
    return prependSteps (steps.push st) (.step (.base (.disj gfalse)) [])

/-- Follow a bounded list of premises, dividing the leaf budget among
    all alternatives and keeping a proof only if all of them close. -/
def tryJointSources (T : Theory) (ctx : Ctx) (Γ : System) (i : TimepointVar) (budget : Nat) :
    List (SrcEntry × Nat) → BM (Option BTree)
  | [] => do return closeJoint T (← read) Γ
  | (ent, k) :: rest => do
    let some n := Γ.nodes.find? (·.id == i) | return none
    let some f := n.premises[k]? | return none
    let some (app, systems) ← freshSource T ctx Γ ent i k f | return none
    if systems.length > budget then return none
    let mut trees := []
    for sys in systems do
      let some tree ← tryJointSources T ctx sys i (budget / systems.length) rest | return none
      trees := tree :: trees
    return some (.step (.base (.source app)) trees.reverse)

/-- At the sole consumer node, look for premises carrying the compound
    arguments of the excluded actions. Before a source has been selected,
    use the first such premise to choose one. A single case for the first
    premise can constrain shared variables before the other applications. -/
def closeJointSources (T : Theory) (ctx : Ctx) (Γ : System) (srcId : Option Nat) : BM (Option BTree) := do
  let [n] := Γ.nodes | return none
  let some (_, _, gs) := excludedJoint Γ | return none
  let S := sigSyms T.sig
  let carries (e f : Semantics.Fact TheoryTerm) := f.args.any fun u =>
    (u matches .app ..) && e.args.any (Term.eqv S u)
  let chosen : Option SrcEntry := match srcId with
    | some id => ctx.tab.find? (·.id == id)
    | none => do
      let .action e _ ← gs.find? (· matches .action ..) | none
      let f ← n.premises.find? (carries e)
      ctx.tab.find? fun s => (s.src.kind matches .prem) && s.src.fact.name == f.name
  let some ent := chosen | return none
  let .prem := ent.src.kind | return none
  let mut plan := []
  for a in gs do
    let .action e _ := a | continue
    let some (_,k) := n.premises.zipIdx.find? fun (f, _) =>
      f.name == ent.src.fact.name && carries e f
      | return none
    if !plan.any (fun x : SrcEntry × Nat => x.2 == k) then plan := plan ++ [(ent,k)]
  if let some f := n.premises.head? then
    if let some seed := ctx.tab.find? fun e =>
        (e.src.kind matches .prem) && e.src.fact.name == f.name && e.src.fact.name != ent.src.fact.name &&
        (e.src.cases matches [_]) then
      plan := (seed,0) :: plan
  tryJointSources T ctx Γ n.id 32 plan

/-- A pair of actions can be compared by induction on their predecessors.
    Use the same small certified source at two open premises. All resulting
    systems must contradict an excluded equality or the induction hypothesis. -/
def predecessorSources (T : Theory) (ctx : Ctx) (Γ : System) : BM (Option BTree) := do
  if !ctx.corr.m.contains lastKey then return none
  let needsWitness := Γ.formulas.any fun g => match g with
    | .guarded .all [.msg _] [.eq (.app f _) _] (.disj []) => (sigSyms T.sig).ac.contains f
    | _ => false
  if !needsWitness then return none
  let choose (ent : SrcEntry) := do
    guard ((ent.src.kind matches .prem) && ent.src.cases.length <= 4)
    let candidates := Γ.nodes.flatMap fun n => n.premises.zipIdx.filterMap fun (f, k) =>
      if f.name == ent.src.fact.name then some (n.id, k, f) else none
    let [(i, k, f), (j, m, _)] := candidates | none
    guard (i != j && !Γ.edges.any (fun e => e.2 == (i, k) || e.2 == (j, m)))
    return (ent, i, k, f, j, m)
  let some (ent, i, k, f, j, m) := ctx.tab.findSome? choose | return none
  let some (first, systems) ← freshSource T ctx Γ ent i k f | return none
  if systems.length > 4 then return none
  let b ← read
  let mut children := []
  for Δ in systems do
    let some d := premAt none Δ j m | return none
    let some (second, cases) ← freshSource T ctx Δ ent j m d | return none
    if cases.length > 4 then return none
    let close (sys : System) : Option BTree := do
      if let some tree := closeExcludedEq T b sys then return tree
      let (p, _) ← sys.edges.find? (·.2 == (i, k))
      let (q, _) ← sys.edges.find? (·.2 == (j, m))
      closeOrderedActions T b sys p.1 q.1 (inStep := true)
    let some branches := cases.mapM close | return none
    children := .step (.base (.source second)) branches :: children
  return some (.step (.base (.source first)) children.reverse)

/-- In an induction, Tamarin may use growth under an AC symbol to dismiss
    a pair of ordered consumers. Solve the later premise. For each
    supplier either freshness puts it before both consumers, contradicting
    injectivity, or the earlier consumer precedes the supplier and we can
    try the induction hypothesis on that pair. -/
def closeOrderedPremise (T : Theory) (b : BEnv) (Γ : System) : Option BTree := do
  let rs := b.tabs.rs
  let (i, j, k, name, x) ← Γ.less.findSome? fun (i, j) => do
    let ni ← Γ.nodes.find? (·.id == i)
    let nj ← Γ.nodes.find? (·.id == j)
    guard (ni.ref == nj.ref)
    nj.premises.zipIdx.findSome? fun (f, k) => do
      let .var x :: _ := f.args | none
      guard (!f.persistent && x.sort == .fresh)
      let d ← ni.premises[k]?
      guard (d.name == f.name && d.args.head? == some (.var x) &&
        injTag rs b.tabs.frOnly f.name f.args.length)
      return (i, j, k, f.name, x)
  let p : TimepointVar := ⟨"†" ++ j.name⟩
  let choices := rs.zipIdx.flatMap fun (nr, r) => nr.rule.conclusions.zipIdx.filterMap fun (d, c) =>
    if d.name == name then some ({ rule := r, idx := c, node := p, ren := autoRen nr } : RuleCase) else none
  guard (choices.length <= 4)
  let st := Step.premise j k choices
  let systems ← st.applyU b.U T b.tabs [] Γ
  guard (systems.length <= 8)
  let cs ← systems.mapM fun Δ => do
    let e ← Δ.edges.find? (fun e => e.1.1 == p && e.2 == (j, k))
    let fr := Step.freshOrder p i x []
    let clash := Step.injOrder e i true k none
    if let some [Θ] := fr.applyU b.U T b.tabs [] Δ then
      if let some [] := clash.applyU b.U T b.tabs [] Θ then
        return (.step (.base fr) [.step (.base clash) []] : BTree)
    let ord := Step.injOrder e i true k (some true)
    let some [Θ] := ord.applyU b.U T b.tabs [] Δ | none
    let tree ← closeOrderedActions T b Θ i p (inStep := true)
    pure (.step (.base ord) [tree] : BTree)
  pure (.step (.base st) cs)

/-- A source can postpone the equality of two fresh names until after
    application. If a time equality identifies the consumers of their Fr
    edges, unify those rule instances before replaying the fresh merge.
    Use a unique unifier so no case is left unexplained. -/
def unifyFreshSuppliers (T : Theory) (b : BEnv) (Γ : System) (i j : TimepointVar) :
    Option (System × List Step × Subst × TimepointVar × TimepointVar) := do
  let (_, (u,k)) ← Γ.edges.find? (·.1.1 == i)
  let (_, (v,_)) ← Γ.edges.find? (fun e => e.1.1 == j && e.2.2 == k)
  guard (u != v)
  Γ.formulas.findSome? fun g => do
    let .guarded .all _ [.action _ p, .action _ q] (.ato (.teq _ _)) := g | none
    let all := Step.all g [] [(p,u),(q,v)]
    let merge := Step.merge .teq u v
    let unif := Step.nodeUnify u
    let some [Δ] := all.applyU b.U T b.tabs [] Γ | none
    let some [Ω] := merge.applyU b.U T b.tabs [] Δ | none
    let [n,m] := Ω.nodes.filter (·.id == u) | none
    let some [(Ψ, τ)] := unifyNodesWith (fun Δ σ => (Δ.applySubst σ, σ)) b.U Ω n m | none
    guard (decide (Same.fresh.ok T b.tabs.kuActsConcs Ψ i j))
    return (Ψ,[all,merge,unif],τ,v,u)

/-- A source application may already identify the fresh values of two nodes.
    If their edges use different premise indices, merging the nodes gives a
    clash without replaying the intervening ordering and formula steps.
    At the same index, linearity identifies the consumers instead. Their
    instances may have no unifier. When a merge exposes a forbidden
    action, `finish` must close every unifier of their instances. -/
def closeFreshClash (T : Theory) (b : BEnv) (Γ : System)
    (finish : System → Option BTree := fun _ => none) : Option BTree := do
  let fresh := Γ.nodes.filter (·.ref == .fresh)
  for n in fresh do
    let some e := Γ.edges.find? (·.1.1 == n.id) | continue
    for m in fresh do
      if m.id == n.id || m.conclusions != n.conclusions then continue
      -- An existing index clash takes priority over merging two consumers.
      let some f := (Γ.edges.find? (fun f => f.1.1 == m.id && f.2.2 != e.2.2) <|>
        Γ.edges.find? (fun f => f.1.1 == m.id && f.2.1 != e.2.1)) | continue
      let merge := Step.merge .fresh n.id m.id
      let some [Δ] := merge.applyU b.U T b.tabs [] Γ | continue
      if e.2.2 != f.2.2 then
        let clash := Step.clashLin e (e.1, f.2)
        if let some [] := clash.applyU b.U T b.tabs [] Δ then
          return .step (.base merge) [.step (.base clash) []]
      else if e.2.1 != f.2.1 then
        let lin := Step.merge (.linear e.1 e.2.2) e.2.1 f.2.1
        let some [Ω] := lin.applyU b.U T b.tabs [] Δ | continue
        let u := Step.nodeUnify e.2.1
        let some systems := u.applyU b.U T b.tabs [] Ω | continue
        let some proofs := systems.mapM finish | continue
        return .step (.base merge) [.step (.base lin) [.step (.base u) proofs]]
  none

open DH in
/-- Group the scalar variants of the point and exponent eliminators by
    whether they cancel the scalar completely. These patterns suffice to
    track the base point and avoid splitting products along a dead chain.
    The checker verifies both the instances and coverage of all rules. -/
def pairExtensions (rs : List NRule) (Γ : System) (c : NodePos) (fc : Semantics.Fact TheoryTerm) :
    List RuleCase :=
  let x := v 0
  let y := v 1
  let a := v 2
  let b := v 3
  let d := v 4
  let point (p q : TheoryTerm) : TheoryTerm := .app "pmult" [p,q]
  let base : TheoryTerm := .app "em" [x,y]
  let patterns := match fc.args with
    | [.app "exp" _] =>
      [x, ex x d].map fun z => row (.destr "_exp") "d_exp" [kd (ex x a), ku b] [] [kd z]
    | [.app "pmult" _] =>
      ([x, point d x].map fun z => row (.destr "_pmult") "d_pmult" [kd (point a x), ku b] [] [kd z]) ++
      ([base, ex base d].map fun z => row (.destr "_em") "d_em" [kd (point a x), kd (point b y)] [] [kd z]) ++
      [row (.destr "_em") "d_em" [kd (point a x), ku y] [] [kd (ex (.app "em" [y,x]) a)]]
    | _ => []
  let node : TimepointVar := ⟨"‡" ++ c.1.name⟩
  let disj := Γ.disjs.foldl (fun n D => max n (D.id + 1)) 0
  patterns.filterMap fun t => do
    let ms := rs.zipIdx.filterMap fun (r,i) => do
      guard (r.ref == t.ref)
      let τ ← matchFactsS [] (t.rule.premises ++ t.rule.conclusions) (r.rule.premises ++ r.rule.conclusions)
      return (i,τ.reverse)
    let (r,_) ← ms.head?
    let ren := (autoRen t).map fun (u,w) => (u, {w with name := node.name ++ w.name})
    return ({ rule := r, idx := 0, node, ren, abs := some (t,ms), disj } : RuleCase)

/-- After a chain or a node merge has fixed the points and their scalars,
    try the same exponentiation test the checker uses for an ordinary
    pairing contradiction. -/
def closePairExp (T : Theory) (b : BEnv) (Γ : System) : Option BTree := do
  for n in Γ.nodes do
    if n.ref != .destr "_exp" then continue
    let [⟨"KD", true, [a]⟩, ⟨"KU", true, [m]⟩] := n.premises | continue
    let [⟨"KD", true, [.app "exp" [u,v]]⟩] := n.conclusions | continue
    let st := Step.forbiddenBP n.id a m u v
    if let some [] := st.applyU b.U T b.tabs [] Γ then return .step (.base st) []
  none

/-- A lemma can require two occurrences of a setup action to be the
    same node. Its time equality lets the checker unify their fresh
    scalars before trying the pairing contradiction again. -/
def closePairSetup (T : Theory) (b : BEnv) (Γ : System) : Option BTree := do
  Γ.formulas.findSome? fun g => do
    let .guarded .all _ [.action a i, .action d j] (.ato (.teq _ _)) := g | none
    Γ.nodes.findSome? fun n => do
      guard (n.actions.contains a)
      Γ.nodes.findSome? fun m => do
        guard (m.id != n.id && m.actions.contains d)
        let all := Step.all g [] [(i,n.id),(j,m.id)]
        let merge := Step.merge .teq n.id m.id
        let u := Step.nodeUnify n.id
        let some [Δ] := all.applyU b.U T b.tabs [] Γ | none
        let some [Ω] := merge.applyU b.U T b.tabs [] Δ | none
        let some Ψs := u.applyU b.U T b.tabs [] Ω | none
        let trees ← Ψs.mapM (closePairExp T b)
        return .step (.base all) [.step (.base merge) [.step (.base u) trees]]

/-- Keep the supplier's names apart from the automatic renamings the
    checker uses to rule out subsequent chain extensions. -/
def pairSuppliers (rs : List NRule) (name : String) (node : TimepointVar) : List RuleCase :=
  rs.zipIdx.flatMap fun (nr, r) => nr.rule.conclusions.zipIdx.filterMap fun (d, c) => do
    guard (d.name == name)
    let ren := (autoRen nr).map fun (u,w) => (u, {w with name := node.name ++ w.name})
    return { rule := r, idx := c, node, ren }

/-- A scalar supplied by a setup rule may initially have message sort.
    Instantiate all open Fr premises to expose its actual sort. A
    structured term that cannot be fresh closes the branch immediately. -/
def pairFresh (T : Theory) (b : BEnv) (Γ : System) (finish : System → Option BTree) : Option BTree := do
  let mut steps : Array Step := #[]
  let mut sys := Γ
  for n in Γ.nodes do
    for (f,k) in n.premises.zipIdx do
      if f.name != "Fr" || sys.edges.any (·.2 == (n.id,k)) then continue
      let node : TimepointVar := ⟨s!"‡F{n.id.name}-{k}"⟩
      let st := Step.premise n.id k (pairSuppliers b.tabs.rs f.name node)
      if let some [Δ] := st.applyU b.U T b.tabs [] sys then
        sys := Δ
        steps := steps.push st
      else
        let t ← impossibleFreshPremise T b sys
        return prependSteps steps t
  return prependSteps steps (← finish sys)

/-- The prover may order two pairing inputs by protocol rule tags.
    Retain the other orientation too. A direct edge fixes the interface.
    An intervening exponentiation introduces a KU premise, which an
    application may need to refute. Check all of its variants here. -/
def keepPairOrder (T : Theory) (b : BEnv) (Γ : System) (c p : NodePos) : Option BTree := do
  let nc ← Γ.nodes.find? (·.id == c.1)
  let fc ← nc.conclusions[c.2]?
  let rs := b.tabs.rs
  let rules := rs.toArray
  let vm := Γ.varsM
  let vt := Γ.varsT
  let node : TimepointVar := ⟨"‡E" ++ c.1.name⟩
  let cs := rs.zipIdx.filterMap fun (r,i) => do
    guard (r.ref == .destr "_exp" && !chainExtDead b.U rules vm vt Γ c p fc (i,0))
    let ren := (autoRen r).map fun (x,y) => (x,{y with name := node.name ++ y.name})
    return ({ rule := i, idx := 0, node, ren } : RuleCase)
  let st := Step.chain c p true cs
  let systems ← st.applyU b.U T b.tabs [] Γ
  let trees ← systems.mapM fun Δ => do
    let some (k,_) := Δ.chains.find? (·.2 == p) | pure (.leaf {system := Δ, cases := []} : BTree)
    if let some tree := closePairExp T b Δ then return tree
    let empty := Step.chain k p false []
    if let some [] := empty.applyU b.U T b.tabs [] Δ then return .step (.base empty) []
    let ku := Step.kuPremise k.1 1 ⟨"‡U" ++ k.1.name⟩
    let some [Ω] := ku.applyU b.U T b.tabs [] Δ | none
    let direct := Step.chain k p true []
    let some Ψs := direct.applyU b.U T b.tabs [] Ω | none
    return .step (.base ku) [.step (.base direct) (Ψs.map fun Δ => .leaf {system := Δ, cases := []})]
  return .step (.base st) trees

/-- The checker requires every live supplier, and rejects a listed case
    without a unifier. Omit only cases its own dead-premise test discharges. -/
private def pairPremise (b : BEnv) (Γ : System) (i : TimepointVar) (k : Nat)
    (f : Semantics.Fact TheoryTerm) (node : TimepointVar) : Step :=
  let rs := b.tabs.rs
  let rules := rs.toArray
  let vm := Γ.varsM
  let vt := Γ.varsT
  let cs := (pairSuppliers rs f.name node).filter fun c =>
    !premDead b.U rules vm vt Γ i (some k) f (c.rule,c.idx)
  .premise i k cs

/-- A retained case has no prover log. Each application of this source
    must supply a proof for every such leaf in the concrete system. -/
private def retainPair (T : Theory) (b : BEnv) (Γ : System) : Option BTree := do
  if Γ.chains.isEmpty then return .leaf {system := Γ, cases := []}
  Γ.chains.findSome? fun (c,p) => do
    guard (Γ.nodes.any fun n => n.id == p.1 && n.ref == .coerce)
    let n ← Γ.nodes.find? (·.id == c.1)
    if n.ref == .destr "_em" then return ← keepPairOrder T b Γ c p
    guard (n.ref == .destr "_exp")
    let st := Step.chain c p true []
    let systems ← st.applyU b.U T b.tabs [] Γ
    return .step (.base st) (systems.map fun Δ => .leaf {system := Δ, cases := []})

/-- Trace the scalars of the paired points back through protocol premises.
    A premise may carry a scalar directly or inside a larger term, at any
    argument position. Recompute the dependencies after each unification.
    Divide the remaining work among all live branches of a premise step. -/
def keepPairSetup (T : Theory) (b : BEnv) (Γ : System) : Option BTree := do
  guard (Γ.iface.tms matches [.app "exp" _])
  guard (Γ.nodes.any (·.ref == .destr "_em"))
  follow Γ 32
where
  follow (Γ : System) (fuel : Nat) : Option BTree := do
    let fuel + 1 := fuel | none
    let scalars := Γ.nodes.flatMap fun n =>
      let points := if n.ref == .destr "_em" then n.premises else n.conclusions.filter (·.name == "Out")
      points.filterMap fun f => do
        let [.app "pmult" [s,_]] := f.args | none
        return s
    let vars := scalars.flatMap Term.vars
    let mut linked := false
    for n in Γ.nodes do
      if !(n.ref matches .proto _) then continue
      for (f,k) in n.premises.zipIdx do
        if !(factVars f).any vars.contains then continue
        linked := true
        if f.name == "Fr" || Γ.edges.any (·.2 == (n.id,k)) then continue
        if !b.tabs.rs.any (fun r => (r.ref matches .proto _) &&
            r.rule.conclusions.any (·.name == f.name)) then continue
        let st := pairPremise b Γ n.id k f ⟨s!"‡M{n.id.name}-{k}"⟩
        let some systems := st.applyU b.U T b.tabs [] Γ | continue
        guard (systems.length <= fuel)
        let trees ← systems.mapM fun Δ => follow Δ (fuel / systems.length)
        return .step (.base st) trees
    guard linked
    if scalars.all (· matches .var ⟨_,.fresh⟩) then retainPair T b Γ
    else pairFresh T b Γ (retainPair T b)
  termination_by fuel
  decreasing_by exact Nat.lt_succ_of_le (Nat.div_le_self _ _)

/-- Solve the remaining input chain of a pairing. A direct edge may
    determine a public point. An indirect chain can add a pairing and an
    exponentiation. Each extension is checked, including failure of any
    continuation after those two steps. -/
def closePairChain (T : Theory) (b : BEnv) (Γ : System) (p : NodePos) (fuel : Nat) : Option BTree := do
  if let some tree := closePairExp T b Γ then return tree
  let some (c, _) := Γ.chains.find? (·.2 == p) | keepPairSetup T b Γ
  let empty := Step.chain c p false []
  if let some [] := empty.applyU b.U T b.tabs [] Γ then return .step (.base empty) []
  let nc ← Γ.nodes.find? (·.id == c.1)
  let np ← Γ.nodes.find? (·.id == p.1)
  let fc ← nc.conclusions[c.2]?
  let fuel + 1 := fuel | none
  let direct := !b.tabs.noEdge nc.ref np.ref && !isDead (chainDirect b.U Γ c p fc (← np.premises[p.2]?))
  let cs := pairExtensions b.tabs.rs Γ c fc
  let st := Step.chain c p direct cs
  let some systems := st.applyU b.U T b.tabs [] Γ | none
  let some trees := systems.mapM (fun Δ => closePairChain T b Δ p fuel) | none
  return .step (.base st) trees

/-- A protocol output with a variable value can become a bare fresh name
    when its fact premise is solved. A chain starting with that fresh value
    cannot produce a structured KD premise. A scaled point can supply
    the input of a pairing, in which case solve the input chain instead. -/
def closeOutputChains (T : Theory) (b : BEnv) (Γ : System) (pair : Bool) : Option BTree := do
  if Γ.chains.isEmpty then none
  for n in Γ.nodes do
    let some ⟨_,_,[.var x]⟩ := n.conclusions.find? (·.name == "Out") | continue
    for (f, k) in n.premises.zipIdx do
      if Γ.edges.any (·.2 == (n.id, k)) || !f.args.any (·.vars.contains x) then continue
      let p : TimepointVar := ⟨"†" ++ n.id.name⟩
      let st := pairPremise b Γ n.id k f p
      let some systems := st.applyU b.U T b.tabs [] Γ | continue
      let finish (Δ : System) := Δ.chains.findSome? fun (c,p) => do
        let s := Step.chain c p false []
        if let some [] := s.applyU b.U T b.tabs [] Δ then return (.step (.base s) [] : BTree)
        guard (pair && Δ.nodes.any (fun n => n.id == p.1 && n.ref == .destr "_em"))
        closePairChain T b Δ p 2
      let some trees := systems.mapM (fun Δ => if pair then pairFresh T b Δ finish else finish Δ) | continue
      return .step (.base st) trees
  none

/-- Try a previously checked source for knowledge of a fresh scalar. Every
    case must be refuted using the existing checker steps. -/
def closePairSources (T : Theory) (ctx : Ctx) (Γ : System)
    (finish : System → Option BTree := fun _ => none) (applied : Option TimedAction := none) :
    BM (Option BTree) := do
  let b ← read
  if let some t := closeOutputChains T b Γ false then return some t
  let goals := (actionGoals Γ applied).filter fun g =>
    g.fact.name == "KU" && (g.fact.args matches [.var ⟨_,.fresh⟩])
  if let some tree ← trySources T ctx Γ goals (fun _ Δ => pure (finish Δ <|> closeFreshClash T b Δ finish)) then
    return some tree
  -- Prefer the fully closed proofs above. A retained case creates an
  -- obligation at each application of this source to a concrete goal.
  if ctx.nodePruned.isNone && (Γ.iface.tms matches [.app "exp" _]) then
    if let some t := closeOutputChains T b Γ true then return some t
    return keepPairSetup T b Γ <|> retainPair T b Γ
  return none

private def closeRetained (T : Theory) (b : BEnv) (Γ : System) : Option BTree :=
  closeActions T b Γ <|> closeFreshClash T b Γ <|> closeEarlier T b Γ

def closeRetainedPair (T : Theory) (ctx : Ctx) (Γ : System)
    (applied : Option TimedAction := none) : BM (Option BTree) := do
  let b ← read
  if let some t := closePairExp T b Γ then return some t
  if let some t := closePairSetup T b Γ then return some t
  if let some t := closeRetained T b Γ then return some t
  if let some t ← closePairSources T ctx Γ (fun Ω => closeActions T b Ω) applied then return some t
  for g in Γ.formulas do
    let .ato (.action ⟨"KU", false, [m]⟩ i) := g | continue
    let .app "mult" _ := m | continue
    for t in flatT "mult" m do
      let .var x := t | continue
      if x.sort != .fresh then continue
      let st := Step.pairKU i ⟨"‡P" ++ i.name⟩ t
      let some [Δ] := st.applyU b.U T b.tabs [] Γ | continue
      if let some proof ← closePairSources T ctx Δ (fun Ω => closeActions T b Ω) applied then
        return some (.step (.base st) [proof])
  -- An action source can expose an earlier instance of the induction
  -- hypothesis. Reapplying a source to the same action would nest two
  -- alternative derivations of one goal. Let the outer search try its siblings.
  let goals := actionGoals Γ applied
  trySources T ctx Γ goals (single := true) fun _ Δ => do
    return closeActions T b Δ (ctx.corr.m.contains lastKey)

/-- A peer action may refute the original system even when replay of
    the selected source gets stuck. Its arguments need not have the same
    constructor, base or product shape as the selected goal. -/
def closePeerPower (T : Theory) (ctx : Ctx) (Γ : System)
    (f : Semantics.Fact TheoryTerm) : BM (Option BTree) := do
  let goals := (actionGoals Γ).filter (·.fact != f)
  let tree ← trySources T ctx Γ goals fun g Δ =>
    closeRetainedPair T ctx Δ (g.afterApply Δ)
  if tree.isSome then note "pairing:peer"
  return tree

/-- With no node witnesses, normalParts requires all function symbols
    of the term to be irreducible. -/
private def reducibleEq (T : Theory) : GAtom → Bool
  | .eq u v => !normalParts T {} u || !normalParts T {} v
  | _ => false

private partial def hasReducibleEq (T : Theory) : GF → Bool
  | .ato a => reducibleEq T a
  | .guarded _ _ gs body => gs.any (reducibleEq T) || hasReducibleEq T body
  | .conj gs | .disj gs => gs.any (hasReducibleEq T)

/-- An output chain with no legal continuation closes immediately. If a
    component of a known pair is used as a KD conclusion, its KU event
    may instead force a cycle by the normal graph ordering. -/
def closeEarlierChain (T : Theory) (b : BEnv) (Γ : System) : Option BTree := do
  Γ.chains.findSome? fun (c,p) => do
    let d := Step.chain c p false []
    if let some [] := d.applyU b.U T b.tabs [] Γ then return .step (.base d) []
    let n ← Γ.nodes.find? (·.id == c.1)
    let [⟨"KD",true,[u]⟩] := n.conclusions | none
    Γ.formulas.findSome? fun g => do
      let .ato (.action ⟨"KU",false,[.app _ _]⟩ i) := g | none
      let j : TimepointVar := ⟨"‡part" ++ i.name⟩
      let a := Step.pairKU i j u
      let o := Step.kdKuOrder c.1 j u
      let s := Step.cyclic c.1
      let some [Ω] := a.applyU b.U T b.tabs [] Γ | none
      let some [Φ] := o.applyU b.U T b.tabs [] Ω | none
      let some [] := s.applyU b.U T b.tabs [] Φ | none
      return .step (.base a) [.step (.base o) [.step (.base s) []]]

/-- If a fresh output can supply the goal directly, keep that application
    as an additional obligation for every use of the source. -/
def retainDirectChain (T : Theory) (b : BEnv) (Γ : System) : Option BTree := do
  let [.var x] := Γ.iface.tms | none
  guard (x.sort == .fresh)
  let [(c,p)] := Γ.chains | none
  let st := Step.chain c p true []
  let some systems := st.applyU b.U T b.tabs [] Γ | none
  return .step (.base st) (systems.map fun Δ => .leaf {system := Δ, cases := []})

/-- The source interface names the original goal. Only actions and open
    premises strictly before it can support induction. -/
private def earlierGoals (Γ : System) : List SourceGoal := Id.run do
  let some t := Γ.iface.tps.head? | return []
  let earlier (i : TimepointVar) := i != t && (Γ.after i).contains t
  let actions := (actionGoals Γ).filter (earlier ·.node)
  let premises := Γ.nodes.flatMap fun n =>
    if n.premises.isEmpty || !earlier n.id then [] else
    n.premises.zipIdx.filterMap fun (f,k) => do
      guard (!Γ.edges.any (·.2 == (n.id,k)))
      return ({ kind := .prem, node := n.id, prem := k, fact := f } : SourceGoal)
  return actions ++ premises

/-- Some source refinements rely on a possibly reducible equation.
    Try previously certified sources first. For a repeated instance of
    the current source, defer the leaf until all retained cases are known. -/
def earlierChain (T : Theory) (ctx : Ctx) (Γ : System) : BM (Option BTree) := do
  if Γ.chains.isEmpty || ctx.nodePruned.isSome then return none
  let goals := earlierGoals Γ
  let b ← read
  if let some tree ← trySources T ctx Γ goals (fun _ Δ =>
      pure (closeEarlierChain T b Δ <|> retainDirectChain T b Δ)) then
    note "source:earlier"
    return some tree
  for g in goals do
    let some root := (match g.kind with
      | .act => ctx.rootAction
      | .prem => ctx.rootPrem.map (·.2.2)) | continue
    if (sourceMatch T root g.fact).isSome && goalIn T Γ g.fact g.node g.prem g.kind then
      return some (.leaf {system := Γ, cases := [], cut := true})
  return none

/-- Apply the induction hypothesis to a strictly earlier instance of
    the source. Each alternative must be refuted without further sources. -/
def cutEarlierSource (T : Theory) (kept : Source) (Γ : System) (index : Nat) : BM SourceCut := do
  let ent : SrcEntry := ⟨0,0,kept,[]⟩
  let b ← read
  for g in earlierGoals Γ do
    if g.kind != kept.kind then continue
    let some (app, systems) ← freshSource T {tab := [ent]} Γ ent g.node g.prem g.fact | continue
    let some closed := systems.mapM (fun Δ => do
      let tree ← closeEarlierChain T b Δ
      LCert.toCert (← tree.closedL)) | continue
    note "source:induction"
    return {index, app, closed}
  bfail s!"could not close inductive source case {index}"

/-- An existential equation may just give fresh names to existing terms.
    When a single substitution witnesses it without constraining any old
    variable, keep the formula unopened and replay the continuation in
    the original system. Only the correspondence of names changes. -/
private def witnessAliases (T : Theory) (c : Corr) (ex atom eq simp : Json) : BM (Option Corr) := do
  unless evName atom == "fatom" && evName eq == "eqs" && evName simp == "eqSimp" &&
      (← jstr simp "rule") == "singleton" && (← jnat eq "armDisj") == (← jnat simp "id") &&
      (← jget eq "chosen") == (← jget simp "factor") do return none
  let f ← jget ex "opened"
  unless f == (← jget atom "f") do return none
  let [a,b] ← jarrK (← jget f "ato") "eq" | return none
  let fresh ← (newsOf ex).mapM decVar
  let names ← (newsOf simp).mapM decVar
  let bs ← decBindings (← jget simp "factor")
  -- Transfer existing terms to the new names before resolving the witnesses.
  let mut out := c
  for (x,t) in bs do
    if fresh.contains x then continue
    let .var y := t | return none
    unless names.contains y do return none
    let some u := c.m[keyOf x]? | return none
    out := { out with m := out.m.insert (keyOf y) u }
  for x in fresh do
    let some t := bs.lookup x | return none
    let u ← out.termOf "witness" t
    out := { out with m := out.m.insert (keyOf x) (.t u) }
  -- If two variables were identified, their original images must already agree.
  for (x,t) in bs do
    let before := if fresh.contains x then out else c
    unless Term.eqv (sigSyms T.sig) (← before.imgV "witness" x) (← out.termOf "witness" t) do return none
  unless Term.eqv (sigSyms T.sig) (← out.term a) (← out.term b) do return none
  return some out

mutual

/-- Replay the logs of the branches, each continuing with its proof node; errors name the
    path of the innermost replay. -/
partial def replay (T : Theory) (ctx : Ctx) (Γ : System) (brs : List (List Json × Cont)) :
    BM BTree :=
  tryCatch (replay0 T ctx Γ brs) fun e =>
    if (e.splitOn "; at path ").length > 1 then throw e
    else do
      if !brs.isEmpty && brs.all (fun b => b.2 matches .pruned ..) then
        -- A later pruning may be redundant. An order cycle in the
        -- current system already closes every continuation.
        let b ← read
        for n in Γ.nodes do
          let st := Step.cyclic n.id
          if let some [] := st.applyU b.U T b.tabs [] Γ then
            return .step (.base st) []
        if T.sig.bp then
          if let some t ← tryCatch (closePairSources T ctx Γ) (fun _ => pure none) then
            note "pairing:pruned"
            return t
      let ev := ((brs.head?.bind (·.1.head?)).map (fun j => String.ofList (j.compress.toList.take 600))).getD "-"
      let left := (brs.head?.map fun b => b.1.map evName).getD []
      throw s!"{e}; at path {ctx.path.reverse}; events left {left.length} {left.take 6}, branches {brs.length}; next event {ev}"

partial def replay0 (T : Theory) (ctx : Ctx) (Γ : System) (brs : List (List Json × Cont)) :
    BM BTree := do
  let benv ← read
  -- At a pruned source application the checker has already applied the
  -- unifier. If the store refutes that very arm there is no pending
  -- disjunction for it. Prove the resulting system closed directly.
  if let [(e :: rest, .pruned _ _)] := brs then
    if evName e == "eqs" && (e.getObjValAs? Bool "dead").toOption == some true then
      if let some a := (e.getObjValAs? Nat "armDisj").toOption then
        if (e.getObjValAs? Nat "disj").toOption == some a then
          if let some proof ← closeAlt T Γ then return proof
      -- A source application may fail because its substitution emptied an
      -- existing disjunction. The dead problem then has no disjunction of
      -- its own. Use the following simplifications as hints only. The split
      -- must close every alternative in the checker's disjunction.
      if !jhas e "disj" then
        for x in rest.takeWhile (evName · == "eqSimp") do
          if (x.getObjValAs? String "rule").toOption != some "apply" ||
              (x.getObjValAs? (List Nat) "from").toOption != some [] then continue
          let some tid := (x.getObjValAs? Nat "id").toOption | continue
          let some ent := ctx.disjs.find? (·.tid == tid) | continue
          let .pending d := ent.ref | continue
          let some proof ← tryCatch (some <$> closeDisj T Γ d "dead unification")
              (fun _ => pure none) | continue
          return proof
  -- the log of a branch refuted by the equation store ends with a dead `eqs` event and the
  -- `eqSimp` events of the refutation: those of a disjunction that lost its last alternative
  -- (`disj`) close the system; a problem without a unifier ends the branch here
  let brs := brs.map fun (log, c) =>
    match log with
    | e :: rest =>
      if evName e == "eqs" && (e.getObjValAs? Bool "dead").toOption == some true then
        (if jhas e "disj" then rest else [], c)
      else (log, c)
    | [] => (log, c)
  let isEnd (b : List Json × Cont) : Bool := match b.1 with
    | [x] => evName x == "contradiction" || evName x == "edgeClash"
    | _ => false
  match brs with
  | [] => bfail "no branch"
  | (log0, _) :: others =>
    -- Tamarin closes the system: by a contradiction it records, or by a clash of edges
    if let some (x :: _, _) := brs.find? isEnd then
      if !brs.all (fun b => isEnd b || b.1.isEmpty) then
        bfail s!"a branch ends with Tamarin's {evName x} where another goes on: {brs.map (·.2.key)}"
      let ctx ← ctx.take Γ x
      for b in brs do if let .node { system := some sys, .. } := b.2 then snapCheck T ctx Γ sys
      if evName x == "contradiction" then return ← contradiction T ctx Γ x
      -- (the two edges: from one conclusion, or into one premise)
      let (e1, e2) ← match ← jarrK x "witness" with
        | [a, b] => do
          let edge (e : Json) : BM (NodePos × NodePos) := do
            match ← jarr e with
            | [c, p] => pure (← ctx.corr.pos c, ← ctx.corr.pos p)
            | _ => bfail "malformed edge"
          pure (← edge a, ← edge b)
        | _ => bfail "an edgeIndex entry without its two edges"
      let st := if e1.1 == e2.1 then Step.clashLin e1 e2 else Step.clashIn e1 e2
      match st.applyU benv.U T benv.tabs [] Γ with
      | some [] => return .step st []
      | _ => bfail s!"Tamarin's clash of the edges {e1} and {e2} is no clash of the checker's edges {Γ.edges}"
    if brs.all (·.1.isEmpty) then
      -- the cases of a source end here: an open leaf of its derivation (with the checker's
      -- terms of Tamarin's variables there, by `varKeyJ`)
      let ks := brs.filterMap fun b => match b.2 with | .caseEnd k _ => some k | _ => none
      for b in brs do if let .caseEnd _ (some sys) := b.2 then snapCheck T ctx Γ sys
      if ks.length == brs.length then
        return .leaf { system := Γ, cases := ks, names := ctx.corr.m, disjs := ctx.disjs }
      if !ks.isEmpty then bfail "a case of a source ends where another branch goes on"
      match brs.find? (fun b => match b.2 with | .node _ => true | _ => false) with
      | some (_, Cont.node n) =>
        if brs.length == 1 then buildNode T ctx Γ n
        else bfail s!"{brs.length} branches end together"
      | _ =>
        let whys := (brs.filterMap fun b => match b.2 with
          | .pruned w _ => some w
          | _ => none).eraseDups
        if whys == ["noRule"] then
          let some (_, .pruned _ x) := brs.head? | bfail "no entry"
          return ← noRuleStep T ctx Γ x
        -- (a `redundant` branch is closed where it forks from the case Tamarin keeps, `fork`:
        -- here it shares its system with branches that go on; one that the equation store
        -- drops ends where the step that posed the problem is replayed)
        -- A timepoint equality can identify nodes with incompatible
        -- rules. The equation store may drop this branch before logging
        -- a separate node merge. Require a checked clash at that node.
        if whys == ["eqStore"] then
          for n in Γ.nodes do
            if let some [] := (Step.nodeUnify n.id).applyU benv.U T benv.tabs [] Γ then
              return .step (.base (.nodeUnify n.id)) []
          -- Regrouping a union can leave the two KD nodes distinct. Check
          -- for a cycle or a pair of incompatible edges in this very system.
          if Γ.disjs.any (fun d => (elemOf d.alts).isSome) then
            for n in Γ.nodes do
              if let some [] := (Step.cyclic n.id).applyU benv.U T benv.tabs [] Γ then
                return .step (.base (.cyclic n.id)) []
            for e₁ in Γ.edges do
              for e₂ in Γ.edges do
                if e₁ == e₂ || (e₁.1 != e₂.1 && e₁.2 != e₂.2) then continue
                let st := if e₁.1 == e₂.1 then Step.clashLin e₁ e₂ else Step.clashIn e₁ e₂
                if let some [] := st.applyU benv.U T benv.tabs [] Γ then return .step (.base st) []
        bfail s!"branches that Tamarin drops ({whys}) end without a contradiction"
    else
      let ended := brs.filter (·.1.isEmpty)
      if !ended.isEmpty then
        bfail s!"a branch ends before the others: {(ended.map (·.2.key))}"
      else
      match log0 with
      | [] => bfail "a log ends before the others"
      | e :: _ =>
        -- Tamarin applies a source
        if (brs.any fun b => (b.1.head?.map evName) == some "source") then
          return ← applySrc T ctx Γ (← jnat e "srcId") (((e.getObjVal? "goal").toOption).getD Json.null) brs
        let branching := ["node", "disjCase", "chainDirect", "actAtCase", "chainUnion"].contains (evName e)
        if !branching && others.all (fun b => b.1.head? == some e) then
          event T ctx Γ e (brs.map fun (l, n) => (l.tail, n))
        else
          split T ctx Γ brs

/-- **The one place where Tamarin's branches meet the checker's systems after a
    unification.** `Γs` are the systems given by the checker's unifiers `τs`, in order.
    The branches with Tamarin's record of the unification (`UBr.ev`)
    are grouped by the unifier that Tamarin chose. Each group goes with the system of the
    checker's whose unifier gives Tamarin's images up to a renaming of Tamarin's new
    variables, modulo AC (`sysCorr`); a group of a stale goal (`staleGoal`) goes with the
    part of the system that the alternatives its branches keep give. Refuted branches
    close by their logs, and permutations use `Step.sameAs`. An extra system matching
    exactly one live group gets a separate replay of that group in its own context.
    Branches without a record of a unification have one system. The certificates are
    in the order of `Γs`. -/
partial def fork (T : Theory) (ctx : Ctx) (Γ : System)
    (results : List (System × Subst)) (brs : List UBr)
    (goal : Option (Semantics.Fact TheoryTerm)) : BM (List Sub) := do
  let (Γs, τs) := results.unzip
  if let ([Δ], [br]) := (Γs, brs) then
    if br.cont matches .pruned "edgeIndex" _ then
      if let some proof := closeFreshClash T (← read) Δ then
        note "edgeIndex:fresh"
        return [.cert proof []]
  -- the unifier of a fork's branch is the disjunction of its own that Tamarin's store gets
  -- (`armDisj`, the same in every branch), which the checker's step has applied
  let ctx := match (brs.findSome? (·.ev)).bind (fun e => (e.getObjValAs? Nat "armDisj").toOption) with
    | some a => ctx.setD { tid := a, ref := .applied }
    | none => ctx
  -- the map at the unification of a group of branches: the names that they declare (one
  -- source's application), and Tamarin's names of the variables that the node's own
  -- premises bind to new variables (Tamarin solves them before the unification, the builder
  -- after it: the events before it)
  let start (items : List UBr) : BM Corr := do
    let ds := (items.map (·.decl)).eraseDups
    if ds.length > 1 then bfail "branches of one system of the checker's that name the variables of a source's case differently"
    let mut c := match ds.head? with
      | some (some ps) => ctx.corr.declare ps
      | _ => ctx.corr
    if let some b := items.find? (·.ev.isSome) then
      for d in b.pre do
        if evName d == "eqs" then
          for (x, t) in ← decBindings ((d.getObjVal? "chosen").toOption.getD (Json.arr #[])) do
            if let .var y := t then
              if y != x && !c.m.contains (keyOf y) then
                c := { c with m := c.m.insert (keyOf y) (.t (← c.imgV "a premise's equation" x)) }
    pure c
  -- the context of the branches of system `j` with the map `c`
  let sysCtx (c : Corr) (j : Nat) : Ctx :=
    let τ := (τs[j]?).getD []
    { ctx with corr := c, corrOut := ctx.corrOut.map (·.comp τ) }
  -- the map of the branches of Tamarin's unifier `σT` (its bindings, in its names) on the
  -- checker's system `j`: `c` after the checker's unifier, and each new variable of
  -- Tamarin's images the checker's variable that is there (`imageMatch`); none if
  -- Tamarin's images are not the checker's up to such a renaming
  -- (the variables of the unification problem, `posed`: a variable of Tamarin's images that
  -- is none of them is the unifier's own, new, even where a source's application has
  -- declared a name like it)
  let posedVars : Option (List String) := (brs.findSome? (·.ev)).bind fun e =>
    -- Standalone records supply the domain directly. In raw records,
    -- collect it from the equations after the store substitution.
    ((e.getObjValAs? (List Json) "posedVars").toOption <|>
      (e.getObjVal? "posed").toOption.map varsJson).map (·.filterMap varKeyJ)
  let sysPairs (c : Corr) (σT : Subst) (j : Nat) : BM (Corr × List (TheoryTerm × TheoryTerm)) := do
    let cj := c.comp ((τs[j]?).getD [])
    let known (v : Var) : Bool := let k := keyOf v
      match posedVars with
      | some ps => ps.contains k
      | none => c.m.contains k
    let mark (v : Var) : Var := ⟨"§" ++ v.name, v.sort⟩
    let mut pairs : List (TheoryTerm × TheoryTerm) := []
    for (x, t) in σT do
      let l ← cj.imgV s!"the binding of {x.name} of Tamarin's unifier" x
      let news := t.vars.eraseDups.filter (!known ·)
      let cm := news.foldl (fun (c : Corr) v => { c with m := c.m.insert (keyOf v) (.t (.var (mark v))) }) cj
      let r ← cm.termOf s!"the image of {x.name} in Tamarin's unifier" t
      pairs := pairs ++ [(l, r)]
    pure (cj, pairs)
  let sysCorr (c : Corr) (σT : Subst) (j : Nat) : BM (Option Corr) := do
    let (cj, pairs) ← sysPairs c σT j
    match imageMatch (acOf T) pairs ((pairs.flatMap (·.2.vars)).filter (!·.name.startsWith "§")) with
    | none => pure none
    | some ρ =>
      let mut c' := cj
      for (a, b) in ρ do
        if b.name.startsWith "§" then
          let k := keyOf ⟨(b.name.drop 1).toString, b.sort⟩
          c' := { c' with m := c'.m.insert k (.t (.var a)), decl := c'.decl.erase k }
        else if a != b then return none
      pure (some c')
  -- (the record of the unification, if any)
  let e0 : Json := (brs.findSome? (·.ev)).getD Json.null
  let unifiers : List Json := match e0.getObjVal? "unifiers" with
    | .ok (.arr us) => us.toList
    | _ => []
  -- unifier `k` of the record (in Tamarin's names): `free` followed by `unifiers[k]`, with
  -- the new variables that the `matcher` of a branch's event `e` renames under the names of
  -- the branch's log (not `chosen`, unifier `k` under `matcher`: a proper instance of it when
  -- the store folds another pending disjunction into its substitution, which the `eqSimp`
  -- events that follow apply)
  let unifierSubst (k : Nat) (e : Json := .null) : BM Subst := do
    let bindings (j : Json) : BM Subst := match j with
      | .arr bs => decBindings (.arr bs)
      | _ => pure []
    let fr ← bindings ((e0.getObjVal? "free").toOption.getD .null)
    let some u := unifiers[k]? | bfail s!"the record has no unifier {k} of {unifiers.length}"
    let uk ← decBindings u
    let ren : Subst := (← bindings ((e.getObjVal? "matcher").toOption.getD .null)).filter (·.2 matches .var _)
    let σ : Subst := (fr.map fun (v, t) => (v, t.substF uk.app)) ++ uk.filter (fun b => !fr.any (·.1 == b.1))
    pure (σ.map fun (v, t) => (v, t.substF ren.app))
  -- Lean can unify more than the log, for example an entire constant
  -- argument instead of a single projection. If there is exactly one arm
  -- and one system, replay that continuation under Lean's substitution.
  -- The proof still has to cover the whole system. A stale premise
  -- requires the separate disjunction correspondence below.
  let singleton (c : Corr) : Option Corr := do
    guard (Γs.length == 1 && unifiers.length == 1 && ctx.stale.isNone)
    return c.comp ((τs[0]?).getD [])
  let plain : BM (List Sub) :=
    match Γs with
    | [] => pure []
    | [Γ'] => do
      let c ← start brs
      let c ← match (e0.getObjValAs? Nat "k").toOption with
        | some k => do
          let σT ← unifierSubst k e0
          match ← sysCorr c σT 0 with
          | some c => pure c
          | none =>
            let some c := singleton c | bfail s!"Tamarin's unifier {k} is not the checker's up to its new variables"
            pure c
        | none => pure (c.comp ((τs[0]?).getD []))
      let flat := brs.map fun b => (b.log, b.cont)
      pure [.cert (← replay T (sysCtx c 0) Γ' flat) (subTags flat)]
    | _ => bfail s!"{Γs.length} systems of the checker where Tamarin's record has one unifier"
  -- without any record of a unification: one system, or (with AC symbols) the systems are
  -- told apart below
  if e0.isNull && (Γs.length ≤ 1 || (acOf T).isEmpty) then return (← plain)
  let ac := acOf T
  if ac.isEmpty then plain else
  -- the claims on the checker's systems, one per unifier `k` of the record: the branches of a
  -- live unifier, those of one that Tamarin's store refuted (`dead`), and the unifiers dropped
  -- as permutations of another (`permutes`, without branches). Each has the systems on which
  -- unifier `k` (`unifierSubst`, with a branch's `matcher`) is the checker's unifier. Every
  -- live and permuted claim gets a system of its own (a matching), the refuted ones where
  -- systems remain; a live claim without any system is that of a stale goal (below)
  -- (a refuted problem without unifiers has no `k`, and no claim)
  let keyOf (b : UBr) : BM (Option Nat × Bool) := do
    let some e := b.ev | bfail "a branch without the record of its unification where others have one"
    if jhas e "later" then bfail "a deferred unification (`later`) at a fork"
    let dead := (e.getObjValAs? Bool "dead").toOption == some true
    pure (← if dead then pure (e.getObjValAs? Nat "k").toOption else some <$> jnat e "k", dead)
  let groups := groupBy (fun (p : (Option Nat × Bool) × UBr) => s!"{p.1.1} {p.1.2}")
    ((← brs.mapM keyOf).zip brs)
  if Γs.isEmpty then
    deadCase "fork" brs
    return []
  let matchesOf (c : Corr) (k : Nat) (e : Json := .null) : BM (List (Nat × Corr)) := do
    let candidates (σT : Subst) := (List.range Γs.length).filterMapM fun j => do
      pure ((← sysCorr c σT j).map (j, ·))
    let selected ← candidates (← unifierSubst k e)
    -- The matcher can identify two distinct variables or bind one to an old
    -- name. That is a later simplification of the store, not a renaming.
    -- Match the original arm before its singleton introduces the branch names.
    -- Its subsequent identifications still need their own checker steps.
    if !selected.isEmpty then return selected
    if (e.getObjValAs? Nat "armDisj").toOption.isSome then
      let original ← candidates (← unifierSubst k)
      if !original.isEmpty then return original
    return (singleton c).toList.map (0, ·)
  -- (each claim with branches: its label, branches, unification event, map and systems)
  let claimsOf (dead : Bool) : BM (List (String × List (List Json × Cont) × Json × Corr × List (Nat × Corr))) :=
    (groups.filter (·.2.head?.map (·.1.2) == some dead)).filterMapM fun (_, items) => do
      let bs := items.map (·.2)
      let some k := items.head?.bind (·.1.1) | pure none
      let some e := bs.findSome? (·.ev) | bfail "no unification event"
      let c ← start bs
      -- (a live unifier is the checker's step: its branches go on after its event)
      let rest := bs.map fun b => (if dead then b.log else b.pre ++ b.post, b.cont)
      pure (some (s!"{if dead then "refuted " else ""}unifier {k} of {unifiers.length}", rest, e, c, ← matchesOf c k e))
  let lives ← claimsOf false
  let deads ← claimsOf true
  -- A split can identify variables still distinct in the log, so that
  -- several logged arms collapse to one checker answer. Replay one
  -- compatible arm in that whole system. If this identifies two fresh
  -- suppliers at incompatible positions, prove the clash directly.
  if let [Δ] := Γs then
    if ctx.stale.isNone && !lives.isEmpty && lives.all (·.2.2.2.2.isEmpty) then
      let τ := (τs[0]?).getD []
      let result ← firstReplay lives fun (label, rest, e, c, _) => do
        let .ok chosen := e.getObjVal? "chosen" | return none
        let σ ← c.unifier chosen
        let some (names, []) := mergeAliases τ σ | return none
        if (names.map Prod.snd).eraseDups.length == names.length then return none
        if let some proof := closeFreshClash T (← read) Δ then return some (Sub.cert proof [])
        if rest.all (fun (_, cont) => cont matches .pruned "redundant" _) then return none
        let next := sysCtx ((c.comp τ).comp names) 0
        let tree ← replay T {next with path := label :: ctx.path} Δ rest
        return some (.cert tree (subTags rest))
      if let some proof := result then return [proof]
  let c0 ← start (brs.take 1)
  let permutes ← match e0.getObjVal? "permutes" with
    | .ok (.arr ps) => pure ps.toList
    | _ => pure []
  let perms0 ← permutes.mapM fun p => do pure (p, ← matchesOf c0 (← jnat p "k"))
  let sysList (ms : List (Nat × Corr)) : List Nat := ms.map (·.1)
  let adj := (lives.map (sysList ·.2.2.2.2) ++ perms0.map (sysList ·.2) ++ deads.map (sysList ·.2.2.2.2)).toArray
  let nL := lives.length
  let nP := perms0.length
  let m := matchClaims adj ((List.range (nL + nP)).filter (fun u => !(adj.getD u []).isEmpty))
  for ((label, _, _, _, ms), u) in lives.zipIdx do
    if !ms.isEmpty && (claimSys m u).isNone then
      bfail s!"{label}: no assignment of the checker's {Γs.length} systems to Tamarin's unifiers gives it one of its systems {sysList ms}"
  let mut assigned : List (Nat × String × List (List Json × Cont) × Corr) := []
  -- the systems of the checker of which Tamarin's unifiers give parts (a stale goal): the
  -- system, the disjunction, the alternatives, what the unifier binds of the disjunction's
  -- own variables, and the branches
  let mut parts : List (Nat × Nat × List Nat × String × Subst × List (List Json × Cont) × Ctx) := []
  -- the same branches as `assigned` (for `redundant`)
  let mut raws : List (Nat × List (List Json × Cont) × Ctx) := []
  for ((label, rest, e, c, ms), u) in lives.zipIdx do
    if let some j := claimSys m u then
      let some (_, cj) := ms.find? (·.1 == j) | bfail "system index"
      assigned := assigned ++ [(j, label, rest, cj)]
      raws := raws ++ [(j, rest, sysCtx cj j)]
    else
      -- a premise goal of the rule instance that a merge removed (`staleGoal`): Tamarin's
      -- substitution binds variables of that instance, which the checker's system has only in
      -- the left sides of the merge's disjunction. Tamarin's system is the checker's restricted
      -- to the alternatives of that disjunction that its branches keep
      -- (several unifiers may be parts of one system, by alternatives of one disjunction)
      let free := (List.range Γs.length).filter (fun j => (m.lookup j).isNone)
      let some sg := ctx.stale
        | do
          -- (Tamarin's bindings against the checker's images, per system, for diagnosis)
          let σT ← unifierSubst (← jnat e "k") e
          let ps ← (List.range Γs.length).mapM fun j => do
            pure ((← sysPairs c σT j).2.map fun (l, r) => s!"{termStr l} = {termStr r}")
          bfail s!"{label} gives none of the checker's {Γs.length} systems; Tamarin's bindings {σT.map fun (x, t) => s!"{x.name} ↦ {termStr t}"}, against the checker's unifier per system (§: Tamarin's new variables) {ps}"
      -- (the checker's goal is the node's premise as the system holds it, the record's `nodeFact`)
      if let some f := goal then
        let nf ← ctx.corr.fact (← jget sg "nodeFact")
        if nf.name != f.name || nf.args.map (ntOfTerm (acOf T) []) != f.args.map (ntOfTerm (acOf T) []) then
          bfail s!"{label}: the stale goal's `nodeFact` is not the premise that the checker's step solves"
      let some mg := (sg.getObjVal? "merge").toOption.filter (!·.isNull)
        | bfail s!"{label}: a stale goal of a merge that the record does not name (made in a source's derivation)"
      if (mg.getObjValAs? Bool "pending").toOption != some true then
        bfail s!"{label}: a stale goal of a merge whose disjunction is no longer pending"
      let tid ← jnat mg "disj"
      -- (the disjunction is the system's: in a source's application, the one it is applied in)
      let ent ← ({ ctx with disjs := ctx.outer.getD ctx.disjs } : Ctx).needD tid "staleGoal"
      let .pending id := ent.ref | bfail s!"{label}: the stale goal's disjunction {tid} is one the checker has applied"
      -- (the alternatives that the first `eqSimp` of the disjunction in the branches keep)
      let first := rest.findSome? fun (l, _) => l.find? fun x =>
        evName x == "eqSimp" && (x.getObjValAs? Nat "id").toOption == some tid
      let kept ← match first with
        | some x =>
          if jhas x "kept" then (← jarrK x "kept").mapM fun k => liftB (fromJson? k : Except String Nat)
          else pure (List.range ent.alts.length)
        | none => pure (List.range ent.alts.length)
      -- `restParts` retains the checker's order within each part.
      let keptCs := (kept.filterMap fun k => ent.alts[k]?).flatten
      -- After splitting a stale premise, redundant arms need the kept
      -- sibling's continuation in their own restricted checker system.
      let rest := rest.map fun (log, cont) =>
        (splitReplay? (ctx.siblings.map fun n => (n.log, .node n)) log cont).getD (log, cont)
      -- A stale premise and the surviving premise can each admit several
      -- unifiers. A variable shared by two images in the log identifies
      -- their checker images within the corresponding part of the merge.
      -- Split on exactly the alternatives that justify these identifications.
      -- The disjFactor steps below establish them before replay.
      if free.length > 1 then
        let σ ← c.unifier ((e.getObjVal? "chosen").toOption.getD (Json.arr #[]))
        let mut found := false
        for j in free do
          let some Γj := Γs[j]? | bfail "system index"
          let some D := Γj.disjs.find? (·.id == id) | continue
          let τ := (τs[j]?).getD []
          let some (names, ids) := mergeAliases τ σ | continue
          let alts := D.alts.zipIdx.filterMap fun (a, i) =>
            if keptCs.contains i && (factorAlt T.sig [] ids [] a []).isSome then some i else none
          if alts.isEmpty then continue
          let binds := ids.map fun (x, y) => (x, Term.var y)
          let pc := (sysCtx (c.comp τ) j).comp names
          parts := parts ++ [(j, id, alts, label, binds, rest, pc)]
          found := true
        if !found then bfail s!"{label}: no matching part of the merge for a stale premise"
        continue
      let [j] := free | bfail s!"{label}: a stale goal with no systems left"
      let some Γj := Γs[j]? | bfail "system index"
      let some D := Γj.disjs.find? (·.id == id) | bfail s!"{label}: the checker's system has no disjunction {id}"
      let alts := (List.range D.alts.length).filter keptCs.contains
      let others := (Γj.eraseDisj D).varsM
      let own := Γj.varsM.eraseDups.filter (fun v => !others.contains v)
      -- Tamarin's names for the variables of the checker's system: where its unifier binds
      -- one of them to a new variable, that variable is the checker's, or what the checker's
      -- unifier binds it to (`m`)
      let vj := Γj.varsM
      let vm := Γ.varsM
      let σ := (← c.unifier ((e.getObjVal? "chosen").toOption.getD (Json.arr #[]))).filter fun (v, t) => t != .var v
      let mut names : Subst := []
      for (c, t) in σ do
        if let .var n := t then
          if !own.contains c && !vm.contains n && !names.any (·.1 == n) then
            if vj.contains c then names := names ++ [(n, .var c)]
            else if Γs.length == 1 then
              if let some tj := ((τs[0]?).getD []).lookup c then
                names := names ++ [(n, tj)]
      let nm := names
      let σ' : Subst := σ.map fun (v, t) => (v, t.substF nm.app)
      let ρm := nm ++ σ'.filter fun (v, t) => t != .var v
      parts := parts ++ [(j, id, alts, label, σ'.filter (fun b => own.contains b.1), rest, { ctx with corr := c }.comp ρm)]
  -- the refuted unifiers, on the systems that the others and the stale goals leave
  let partSys := parts.map (·.1)
  let adjD := adj.mapIdx fun u js => if u < nL + nP then js else js.filter (!partSys.contains ·)
  let m := matchClaims adjD ((List.range deads.length).map (nL + nP + ·)) m
  for ((label, rest, _, _, ms), u) in deads.zipIdx do
    if let some j := claimSys m (nL + nP + u) then
      let some (_, cj) := ms.find? (·.1 == j) | bfail "system index"
      assigned := assigned ++ [(j, label, rest, cj)]
  let swap ← match e0.getObjVal? "swap" with
    | .ok (.arr #[a, b]) => pure (some (← decVar a, ← decVar b))
    | _ => pure none
  -- (system, the unifier it is a permutation of, the swap in the checker's names, the map of
  -- its system, and the record's renaming of the unifier's variables onto those of `of`)
  let mut perms : List (Nat × Nat × List (Var × Var) × Corr × List (Json × Json)) := []
  for ((p, ms), u) in perms0.zipIdx do
    let k ← jnat p "k"
    let of ← jnat p "of"
    let by_ ← jstr p "by"
    let ren : List (Json × Json) ← if by_ == "swap" then pure [] else
      (← jarr (← jget p "renaming")).mapM fun b => do pure (← jget b "v", ← jget b "t")
    let some j := claimSys m (nL + u)
      | bfail s!"unifier {k}, dropped as a permutation of {of} `{by_}`, has none of the checker's {Γs.length} systems (its: {sysList ms})"
    let some (_, cj) := ms.find? (·.1 == j) | bfail "system index"
    -- the swap in the checker's names: the exchange of the images of the two premise
    -- variables where both are variables of the system. Where an image is no variable the
    -- exchange is no renaming of the system's variables (it exchanges terms): the renaming is
    -- the record's alone, and the checker compares the systems as they are
    let sw ← if by_ == "upToRenaming" then pure [] else do
      let some (x, y) := swap | bfail s!"unifier {k} is dropped as a swap without `swap`"
      let vj := (Γs[j]?.map (·.varsM)).getD []
      let img (v : Var) : BM (Option Var) := do
        match ← cj.imgV s!"the swap of unifier {k}" v with
        | .var w => pure (if vj.contains w then some w else none)
        | _ => pure none
      match ← img x, ← img y with
      | some x', some y' => pure ([(x', y'), (y', x')].filter fun (a, b) => a != b)
      | _, _ => pure []
    perms := perms ++ [(j, of, sw, cj, ren)]
  -- the system of unifier `k`: assigned to its branches, or to the unifier it permutes
  let sysOfK (k0 : Nat) : Option Nat := Id.run do
    let mut k := k0
    for _ in List.range (unifiers.length + 1) do
      if let some (j, _, _) := assigned.find? (·.2.1 == s!"unifier {k} of {unifiers.length}") then
        return some j
      match (permutes.find? (fun p => (p.getObjValAs? Nat "k").toOption == some k)).bind
          (fun p => (p.getObjValAs? Nat "of").toOption) with
      | some o => k := o
      | none => return none
    return none
  -- the renaming of each permutation: its swap, and the record's renaming of its unifier's
  -- variables onto those of unifier `of`, each in the names of its own system
  let permsR ← perms.mapM fun (j, of, sw, cj, ren) => do
    if ren.isEmpty then return (j, of, sw)
    let some (i, _, _, _) := assigned.find? (·.2.1 == s!"unifier {of} of {unifiers.length}")
      | bfail s!"system {j} of the checker's {Γs.length}: a permutation up to renaming of unifier {of}, which is no branch of its own"
    -- (the renaming's terms are in the names of `unifiers[of]`, not of the branch's `chosen`)
    let some ci ← sysCorr c0 (← unifierSubst of) i
      | bfail s!"system {i} of the checker's {Γs.length}: unifier {of} is not its unifier up to its new variables"
    let what := s!"the renaming of a permutation of unifier {of}"
    let chk (c : Corr) (x : Json) : BM Var := do
      let .t (.var v) ← c.img what x | bfail s!"{what}: {x.compress} is no variable of the checker's"
      pure v
    let ρ ← ren.mapM fun (a, t) => do
      let some b := (t.getObjVal? "v").toOption | bfail s!"{what} maps {a.compress} to the term {t.compress}"
      pure (← chk cj a, ← chk ci b)
    pure (j, of, sw ++ ρ.filter fun (a, b) => a != b && !sw.any (·.1 == a))
  -- the checker's verdict on each permutation, before any case is replayed
  for (j, of, sw) in permsR do
    let some i := sysOfK of
      | bfail s!"system {j} of the checker's {Γs.length}: the permutation of unifier {of}, which has no system"
    if (sameAsStep (sigSyms T.sig) [(j, i, sw)] Γs).isNone then
      bfail s!"system {j} of the checker's {Γs.length} (a permutation of unifier {of}, by the renaming {sw.map fun (a, b) => (a.name, b.name)}) is not system {i} renamed: the checker rejects sameAs"
  -- the systems whose branches Tamarin drops as `redundant` (`removeRedundantCases`): each is
  -- the system of the case it keeps, a sibling, renamed (`Step.sameAs` with Tamarin's
  -- renaming); a kept case that is itself dropped as redundant to a third is followed
  let isRed (b : List Json × Cont) : Bool := b.2 matches .pruned "redundant" _
  let mut proved : List (Nat × BTree) := []
  let mut reds0 : List (Nat × Nat × List (Var × Var)) := []
  for j in List.range Γs.length do
    let its := (raws.filter (·.1 == j)).flatMap (·.2.1)
    if its.isEmpty || !its.all isRed || parts.any (·.1 == j) then continue
    let some Γj := Γs[j]? | bfail "system index"
    let some (dLog, .pruned _ entry) := its.head? | bfail "system index"
    let keep := (entry.getObjVal? "keep").toOption.getD .null
    let isKept (b : List Json × Cont) := b.2.keptBy entry b.1
    let some (_, _, dc) := raws.find? (·.1 == j) | bfail "system index"
    let some (i, kb, kc) := raws.findSome? fun (i, bs, kc) => (bs.find? isKept).map (i, ·, kc)
      | do
        -- The kept continuation may be outside this fork. Replay it after
        -- the dropped branch's own log, in that branch's original system.
        if its.length == 1 then
          if let .str name := keep then
            if let some kept := ctx.siblings.find? (·.name == name) then
              if let some branch := redundantReplay? entry dLog (kept.log, .node kept) then
                let proof ← replay T dc Γj [branch]
                proved := (j, proof) :: proved
                continue
        bfail s!"system {j} of the checker's {Γs.length}: Tamarin drops it as redundant to {keep.compress}, which is no branch of this step (no sibling)"
    if i == j then bfail s!"system {j}: Tamarin keeps a branch of the system it drops as redundant"
    let some Γi := Γs[i]? | bfail "system index"
    let ρ ← redundantRen entry Γj Γi dLog dc kb.1 kc
    -- Systems that coincide after simplification may still differ here. If the
    -- sole dropped branch has a continuation, prove it separately at the fork.
    if its.length == 1 then
      if let some branch := redundantReplay? entry dLog kb then
        if (sameAsStep (sigSyms T.sig) [(j, i, ρ)] Γs).isNone then
          let proof ← replay T dc Γj [branch]
          proved := (j, proof) :: proved
          continue
    reds0 := reds0 ++ [(j, i, ρ)]
  let reds0' := reds0
  let reds ← reds0.mapM fun (j, i, ρ) => do
    let mut i := i
    let mut ρ := ρ
    for _ in reds0' do
      match reds0'.find? (·.1 == i) with
      | some (_, i2, ρ2) =>
        let vj := (Γs[j]?.map (·.varsM)).getD []
        ρ := ((ρ.map (·.1) ++ ρ2.map (·.1)).eraseDups.filter vj.contains).filterMap fun y =>
          let z := (ρ2.lookup ((ρ.lookup y).getD y)).getD ((ρ.lookup y).getD y)
          if z == y then none else some (y, z)
        i := i2
      | none => break
    if reds0'.any (·.1 == i) then bfail s!"system {j}: the cases Tamarin keeps for it are all dropped as redundant"
    pure (j, i, ρ)
  (List.range Γs.length).mapM fun j => do
    let some Γj := Γs[j]? | bfail "system index"
    let mine := assigned.filter (·.1 == j)
    let its := mine.flatMap (·.2.2.1)
    let ps := parts.filter (·.1 == j)
    if let (_, id, _) :: _ := ps then
      -- the system is split into the parts that Tamarin's unifiers give: the disjunction
      -- restricted to the alternatives of each, and then to those of none
      if ps.any (·.2.1 != id) then bfail s!"system {j} of the checker's {Γs.length}: Tamarin's unifiers are parts of it by different disjunctions"
      let sP := Step.disjSplit id [] (ps.map (·.2.2.1))
      let Γps ← applyStep T Γj sP
      if Γps.length < ps.length then bfail "a part of a disjunction without a system"
      let mut subs : List Sub := []
      for ((_, _, palts, label, τ, pits, pctx0), Γp) in ps.zip Γps do
        -- Tamarin's disjunction in the part: its alternatives outside the part have none of
        -- the checker's
        -- (in a source's application, the disjunction is that of the system it is applied in)
        let restrict (ds : List DEntry) : List DEntry := ds.map fun x =>
          if x.ref == DRef.pending id then { x with alts := x.alts.map (·.filterMap (fun c => palts.findIdx? (· == c))) }
          else x
        let gctx := pctx0
        let mut pctx := { gctx with path := label :: ctx.path, disjs := restrict ctx.disjs, outer := ctx.outer.map restrict }
        -- what the unifier binds of the disjunction's own variables is in every alternative
        -- of its part, and is factored out
        let mut Γc := Γp
        let mut sts : Array Step := #[]
        for (g, t) in τ do
          for fe in ← sharedFactors Γc [(g, t)] do
            let f ← factorStep T Γc id fe
            Γc ← f.openCase
            sts := sts.push f.step
            pctx := pctx.comp f.bindings
        let c ← replay T pctx Γc pits
        subs := subs ++ [.cert (prependSteps sts c) (subTags pits)]
      -- the alternatives that no branch of Tamarin's keeps: Tamarin's store refuted them
      for Γr in Γps.drop ps.length do
        let some Dr := Γr.disjs.find? (·.id == id) | bfail s!"the rest of the disjunction {id} is no disjunction"
        let (st, closers, left) ← dropAlts T Γr id (List.range Dr.alts.length) s!"system {j}: the alternatives of the disjunction {id} that no branch keeps"
        if left.isSome then bfail s!"system {j}: alternatives of the disjunction {id} that no branch keeps stay"
        subs := subs ++ [.cert (.step st closers) []]
      pure (.cert (← stepOfM T Γj sP subs) [])
    else if let some proof := proved.lookup j then
      pure (.cert proof [])
    else if let some (_, i, ρ) := reds.find? (·.1 == j) then
      pure (.same i ρ)
    else if !its.isEmpty then
      let label := match mine with
        | [(_, l, _)] => l
        | _ => s!"system {j} of {Γs.length}"
      let cs := mine.map (·.2.2.2)
      let some c := cs.head? | bfail "system index"
      let gctx := sysCtx c j
      pure (.cert (← replay T { gctx with path := label :: ctx.path } Γj its) (subTags its))
    else match permsR.find? (·.1 == j) with
      | some (_, of, sw) =>
        let some i := sysOfK of
          | bfail s!"system {j} of the checker's {Γs.length}: the permutation of unifier {of}, which has no system"
        pure (.same i sw)
      | none =>
        -- An AC problem can have several answers on the checker's variables that
        -- agree on the bindings in the record (e.g. exchanging factors of a product).
        -- Reuse only the log. The checker still needs a proof in each system.
        let compatible := lives.filterMap fun (label, rest, _, _, ms) =>
          (ms.lookup j).map fun cj => (label, rest, cj)
        if let [(label, rest, cj)] := compatible then
          note "replayedUnifier"
          let gctx := sysCtx cj j
          return .cert (← replay T { gctx with path := label :: ctx.path } Γj rest) (subTags rest)
        if unifiers.isEmpty then
          if let some proof := impossibleFreshPremise T (← read) Γj then
            return .cert proof []
        -- A source can omit answers that its refinements refute. Try
        -- establishing the contradiction in each actual checker system.
        if T.sig.bp || (unifiers.isEmpty && !Γj.disjs.isEmpty) then
          let b ← read
          if let some t ← closeAlt T Γj then return .cert t []
          if let some t ← closePending T Γj then return .cert t []
          if let some t := closeInstance T b Γj then return .cert t []
          for (c, p) in Γj.chains do
            let st := Step.impossibleChain c p
            if let some [] := st.applyU b.U T b.tabs [] Γj then
              return .cert (.step (.base st) []) []
        let permuted := ((e0.getObjVal? "permuted").toOption.map (·.compress)).getD "-"
        bfail s!"system {j} of the checker's {Γs.length} has no branch in Tamarin's record (unifiers {groups.map (·.1)} of {unifiers.length}, permuted {permuted})"

/-- One event, the same in all branches. -/
partial def event (T : Theory) (ctx : Ctx) (Γ : System) (e : Json)
    (brs : List (List Json × Cont)) : BM BTree := do
  let benv ← read
  let C := benv.tabs
  let ctx0 := ctx
  let ctx ← ctx.take Γ e
  -- (the event's fields in the system's names are read through the map at the event)
  let ec := ctx.corr
  let one (s : Step) : BM BTree := stepThen T Γ s (replay T ctx · brs)
  let skip : BM BTree := replay T ctx Γ brs
  -- When choosing a witness, keep the system that made the step applicable.
  let tryOne (s : Step) : Option (Step × System) := do
    let some [Δ] := s.applyU benv.U T C [] Γ | none
    return (s, Δ)
  match evName e with
  | "fex" =>
    let g ← ec.formula (acOf T) Γ (← jget e "f")
    if let [(atom :: eq :: simp :: rest, cont)] := brs then
      if let some aliases ← tryCatch (witnessAliases T ctx0.corr e atom eq simp) (fun _ => pure none) then
        return ← replay T {ctx with corr := aliases} Γ [(rest, cont)]
    let vars ← (← jarrK e "vars").mapM ec.rd
    let dec (vs : List Img) : BM (List QVar) := vs.mapM fun
      | .n i => pure (QVar.time i)
      | .t (.var x) => pure (QVar.msg x)
      | .t t => bfail s!"fex: a variable that is the checker's term {reprStr t}"
    -- Tamarin inserts the conjunction of the atoms and the body (`opened`) and splits it with
    -- the `fconj` that follows; the checker adds the atoms and the body, and splits the body
    -- if it is a conjunction
    let opened ← ec.ng (acOf T) (← jget e "opened")
    let isSplit (l : List Json) : Bool := match l.head? with
      | some x => evName x == "fconj" && (match (x.getObjVal? "f").toOption with
          | some f => (decNG imgOfVar (acOf T) f |>.run benv |>.run' {} |>.toOption) == some opened
          | none => false)
      | none => false
    let split := brs.all (isSplit ·.1)
    let brs := if split then brs.map fun (l, c) => (l.drop 1, c) else brs
    let (nAtoms, body) : Nat × Option GF := match g with
      | .guarded .ex _ as b => (as.length, some b)
      | _ => (0, none)
    let openWith (st : Step) (m : List (Img × Img)) : BM BTree := do
      let Γ' ← applyOne T Γ st
      let ctx := ctx.comp (m.filterMap fun | (.t (.var x), .t y) => some (x, y) | _ => none)
        (m.filterMap fun | (.n a, .n b) => some (a, b) | _ => none)
      -- the step adds the atoms and then the body, in front of the system's formulas
      match split, Γ'.formulas[nAtoms]?, body with
      | true, some (.conj gs), some (.conj _) =>
        pure (.step st [← stepThen T Γ' (.conj (.conj gs)) (replay T ctx · brs)])
      | _, _, _ => pure (.step st [← replay T ctx Γ' brs])
    -- Tamarin's formulas have no bound names, so a name it chooses may be one that the lemma
    -- binds further inside, where the checker's substitution would capture it: such a
    -- variable is opened under a new name, also in the events that follow
    let inner := g.toFormula.binders.map (·.name) ++ g.toFormula.tbinders.map (·.name)
    let m ← vars.filterMapM fun v => do
      match v with
      | .n i => if inner.contains i.name then pure (some (v, .n ⟨← freshName i.name⟩)) else pure none
      | .t (.var x) => if inner.contains x.name then pure (some (v, .t (.var ⟨← freshName x.name, x.sort⟩))) else pure none
      | _ => pure none
    openWith (.ex g (← dec (vars.map fun v => (m.lookup v).getD v))) m
  | "fconj" =>
    -- Preserve the outer conjunction, even if distinct exported conjuncts now coincide.
    let ac := acOf T
    let .conj gs ← decNG ec.rd ac (← jget e "f") | bfail "fconj of a formula that is no conjunction"
    let parts := gs.map ec.ngD
    if let some g := Γ.formulas.find? (fun g => ngOf ac [] g == .conj parts) then
      return ← one (.conj g)
    -- Tamarin's initial system has the conjunction (`gconj`, flattened) of the lemma's formula
    -- and the restrictions, the checker's the formulas themselves: the conjunction's parts are
    -- formulas of the system or conjuncts of its conjunctions, which are split
    let splits := Γ.formulas.filter fun g => match g with
      | .conj gs => gs.any (fun h => parts.contains (ngOf ac [] h))
      | _ => false
    let held := Γ.formulas.map (ngOf ac []) ++ splits.flatMap (fun g => match g with
      | .conj gs => gs.map (ngOf ac [])
      | _ => [])
    if !parts.all held.contains then
      bfail s!"fconj: a conjunct is no formula of the system: {(reprStr (parts.find? (!held.contains ·))).take 1500}"
    let mut Γ' := Γ
    for g in splits do Γ' ← applyOne T Γ' (.conj g)
    pure (splits.foldr (fun g t => .step (Step.conj g) [t]) (← replay T ctx Γ' brs))
  | "subtermInferences" =>
    let ac := acOf T
    let mut Δ := Γ
    let mut steps := []
    for pair in ← jarrK e "distinct" do
      let .arr #[x, y] := pair | bfail "malformed subterm exclusion"
      let lhs ← ec.term x
      let u ← ec.term y
      let target := ngOf ac [] (gnotAtom (.eq lhs u))
      if Δ.formulas.any (fun g => ngOf ac [] g == target) then continue
      let some (st, cases) := Δ.formulas.findSome? (fun g => do
        let .guarded .all [] [.subterm s t] (.disj []) := g | none
        guard (ngOf ac [] (gnotAtom (.eq s u)) == target)
        let cases ← excludeSubtermStep T s t u Δ
        return (Step.excludeSubterm s t u, cases))
        | do
          -- Transitive comparisons can already contradict the store.
          if let some [] := counterStep T none Δ then
            return steps.foldl (fun tree prev => .step (.base prev) [tree])
              (.step (.base (.counter none)) [] : BTree)
          if refutes benv.U T Δ (.eq lhs u) then continue
          bfail s!"subterm inference: no checked derivation for {(reprStr target).take 240}"
      let [next] := cases | return steps.foldl (fun tree prev => .step (.base prev) [tree]) (.step (.base st) [] : BTree)
      steps := st :: steps
      Δ := next
    for pair in ← jarrK e "equal" do
      let .arr #[x, y] := pair | bfail "malformed subterm equality"
      let s ← ec.term x
      let u ← ec.term y
      if Δ.formulas.contains (.ato (.eq s u)) then continue
      let goal := some (s,u)
      let some (st, [next]) :=
          ((forcePartStep T s u Δ).map (Step.forcePart s u, ·)).orElse fun _ =>
            (counterStep T goal Δ).map (Step.counter goal, ·)
        | bfail s!"subterm inference: no checked equality for {(reprStr (.eq s u : GAtom)).take 240}"
      steps := st :: steps
      Δ := next
    pure (steps.foldl (fun tree st => .step (.base st) [tree]) (← replay T ctx Δ brs))
  | "fatom" =>
    let f ← jget e "f"
    -- (the ground of a formula that the monotonicity of an injective fact implies)
    let inj := (e.getObjVal? "witness").toOption.filter (!·.isNull)
    let a ← jget f "ato"
    if jhas a "subterm" then
      -- Rust moves the atom into its subterm store. Keep it as a
      -- formula here, so a later use still requires a checked step.
      let ac := acOf T
      let goal ← ec.ng ac f
      unless Γ.formulas.any (fun g => ngOf ac [] g == goal) do
        bfail "fatom: no matching subterm formula"
      skip
    else if jhas a "less" then
      match ← jarrK a "less" with
      | [i, j] =>
        let i ← ec.time i
        let j ← ec.time j
        if Γ.formulas.contains (.ato (.less i j)) then one (.lessAtom i j)
        else if Γ.less.contains (i, j) then skip
        else
          -- A substitution can make the ordering impossible before
          -- the event reaches us. Require a checked contradiction.
          let b ← read
          if let some proof := Γ.formulas.findSome? (closeFormula T b Γ (ec.m.contains lastKey)) then
            return proof
          bfail s!"fatom: the ordering {i} < {j} is neither a formula nor an ordering of the checker's system"
      | _ => bfail "malformed ordering atom"
    else if jhas a "eq" then
      match ← jarrK a "eq" with
      | [s, t] =>
        -- a node equation has node variables on both sides; a message equation has terms
        let sv := (s.getObjVal? "v").toOption.getD Json.null
        if isNodeVar sv then
          -- the checker replaces `t` by `s`, also in the events that follow (Tamarin may have
          -- logged instances computed before its substitution)
          let i ← ec.time s
          let j ← ec.time t
          let st := Step.merge .teq i j
          -- an equation that the system does not have: of two nodes with instances of an
          -- injective fact that are equal at a strictly monotone position (`sameTerm`)
          let has := Γ.formulas.contains (.ato (.teq i j)) || Γ.formulas.contains (.ato (.teq j i))
          let mono : Option (Step × System) ← match inj with
            | some w => if has then pure none else do
              let m ← decMonoW ec.rd w
              let st := Step.injMono i (← m.prem i) j (← m.prem j) m.arg m.strict m.dec .eqNode
              pure (if m.width != 1 then none else tryOne st)
            | none => pure none
          -- When strict growth is outside injMono's fragment, an
          -- existing universal can contradict the order directly.
          if mono.isNone && inj.isSome && !has then
            if let some proof := closeOrderedActions T benv Γ i j then
              return proof
          let (wrap, Γ) : (BTree → BTree) × System := match mono with
            | some (m, Γm) => (fun c => .step m [c], Γm)
            | none => (id, Γ)
          pure (wrap (← stepThen T Γ st (replay T (ctx.comp [] [(j, i)]) · brs)))
        else
          -- the checker applies the equation's unifier, also to the events that follow
          -- (Tamarin may have logged instances computed before its substitution)
          let s' ← ec.term s
          let t' ← ec.term t
          -- the system's own equation: it may be the other way round, and its terms are as
          -- the checker's substitutions left them (Tamarin's are in its order modulo AC)
          let ac := acOf T
          let k1 := NA.eq (ntOfTerm ac [] s') (ntOfTerm ac [] t')
          let k2 := NA.eq (ntOfTerm ac [] t') (ntOfTerm ac [] s')
          let own (k : NA) : Option (TheoryTerm × TheoryTerm) := Γ.formulas.findSome? fun g =>
            match g with
            | .ato (.eq a b) => if naOfAtom ac [] (.eq a b) == k then some (a, b) else none
            | _ => none
          let owned := (own k1).orElse (fun _ => own k2)
          -- Distinct logged equations can coincide after substitution. Once an
          -- equation is solved, its repeated reflexive instance adds nothing.
          if owned.isNone && inj.isNone && s' == t' then return ← skip
          -- an equation that the system does not have: Tamarin's equation between the terms
          -- at a constant position of two instances of an injective fact (`constant`)
          -- A witness can describe one leaf of a pair. If the entire argument is
          -- constant, injConstStep justifies unifying all its components at once.
          let (s', t') := owned.getD (s', t')
          let (st, result, rhs) ← match inj, owned with
            | some w, none => do
              let m ← decMonoW ec.rd w
              let [(ni, pi), (nj, pj)] := m.prems | bfail "fatom: a witness without two premises"
              let rhs := (Γ.nodes.find? (·.id == nj)).bind fun n =>
                n.premises[pj]?.bind fun f => f.args[m.arg]?
              pure (Step.injConst ni pi nj pj m.arg,
                injConstStepWith withBindings benv.U C.rs C.frOnly ni pi nj pj m.arg Γ, rhs)
            | _, _ => pure (Step.eq s' t', eqStepWith withBindings benv.U T s' t' Γ, some t')
          let some results := result | do
            if let some t := closeGuardEq T benv Γ then return t
            if owned.isSome && reducibleEq T (.eq s' t') && !brs.isEmpty &&
                brs.all (fun b => b.2 matches .pruned ..) then
              if let some t ← earlierChain T ctx Γ then return t
            bfail s!"the checker's step does not apply: {(reprStr st).take 2000}"
          pure (← stepOfM T Γ st (← fork T ctx Γ results
            (brs.map fun (l, c) => UBr.at l c) (rhs.map fun t => ⟨"=", false, [t]⟩)))
      | _ => bfail "malformed equation atom"
    -- an action atom stays a formula of the system, the goal that an `action` step solves
    else if jhas a "action" then skip
    -- `last(t)` (the checker's `t = L`) stays a formula of the system: the `last` event that
    -- follows merges it
    else if jhas a "last" then skip
    else bfail s!"fatom: an atom that is no ordering, equation or action: {a.compress.take 300}"
  | "evalAtoms" =>
    let ac := acOf T
    let target ← ec.ng ac (← jget e "f2")
    let ng ← ec.ng ac (← jget e "f")
    let some g := Γ.formulas.find? (fun g => ec.ngD (ngOf ac [] g) == ng) |
      -- Substitution can reduce a formula to a tautology before the
      -- corresponding evaluation is logged. Verify the reduction here.
      let reflexive : NA → Option Bool
        | .eq a b => if a == b then some true else none
        | .less i j => if i == j then some false else none
        | _ => none
      if target == .conj [] && ng.evalBy reflexive == target then
        skip
      -- An earlier `fall` can fail to add an injective inequality when
      -- the checker cannot prove monotone growth. If such an absent
      -- inequality now simplifies to true on the checker's own grounds,
      -- there is no formula to replace and no constraint to add.
      else if target == .conj [] && (ng matches .grd true 0 [.eq ..] (.disj [])) then do
        let [guard] ← jarrK (← jget e "f") "guards" | bfail "missing inequality guard"
        let [left, right] ← jarrK guard "eq" | bfail "malformed inequality guard"
        let a := GAtom.eq (← ec.term left) (← ec.term right)
        if !refutes benv.U T Γ a then bfail s!"unrefuted missing inequality: {reprStr a}"
        note "evalAtoms:trivialAbsentNeq"
        skip
      else do
        if ec.m.contains lastKey && target == .disj [] then
          if let some tree := closeOrderedPremise T benv Γ then return tree
        bfail s!"formula not in the system (target {(reprStr target).take 220}): {(reprStr ng).take 1200}"
    -- the atoms that evaluation visits
    let rec atomsOf : GF → List GAtom
      | .ato a => [a]
      | .disj gs => gs.flatMap atomsOf
      | .conj gs => gs.flatMap atomsOf
      | .guarded .all [] as b => as ++ atomsOf b
      | _ => []
    let mine := (atomsOf g).eraseDups
    -- The export records whether the last node decided an atom. The checker
    -- decides each atom independently, using the last node only in an induction step.
    let byLast := (e.getObjValAs? Bool "byLast").toOption == some true
    let inStep := ec.m.contains lastKey
    let valueOf (x : GAtom) : Option Bool :=
      if confirms T Γ x then some true
      else if refutes benv.U T Γ x then some false
      else if byLast && inStep then
        if lastDecides benv.U T Γ x true then some true
        else if lastDecides benv.U T Γ x false then some false else none
      else none
    let decided := mine.filterMap fun x => (valueOf x).map (x, ·)
    let rec atomsNG : NG → List NA
      | .ato a => [a]
      | .disj gs => gs.flatMap atomsNG
      | .conj gs => gs.flatMap atomsNG
      | .grd _ _ as b => as ++ atomsNG b
    let left := atomsNG target
    -- Tamarin computes the changes of a pass against the system before it and applies them in
    -- order (`eval_formula_atoms_pass`, `applyChangeList`): an earlier change that substitutes
    -- (an equation it inserts) leaves the formula and result of a later one in the names
    -- before. Through the map they are the checker's, where atoms that were distinct may be
    -- one, which the valuation decides wherever it occurs: Tamarin's result, evaluated so too
    let resOf (vs : List (GAtom × Bool)) : NG := ec.ngD (ngOf ac [] (evalGF (fun a => assoc a vs) g))
    let fits (vs : List (GAtom × Bool)) : Bool :=
      let res := resOf vs
      -- A stronger valuation may close the branch before the recorded
      -- simplification. The continuation checks the actual empty disjunction.
      res == .disj [] || res == target || res == ec.ngD (target.evalBy fun a => (vs.find? (naOfAtom ac [] ·.1 == a)).map (·.2))
    let some vs := [decided.filter (fun (x, _) => !left.contains (naOfAtom ac [] x)), decided].find? fits
      | do
        -- After a merge a strict ordering can entail its own negation.
        -- Use the checker's cycle witness if evaluation disagrees.
        for x in mine do
          let .less i _ := x | continue
          if let some [] := (Step.cyclic i).applyU benv.U T C [] Γ then
            return .step (.base (.cyclic i)) []
        -- A substitution can identify a timepoint with the induction's last
        -- node after Tamarin evaluated the formula in the previous names.
        -- If the ordered trace then extends past that node, R3 closes the case.
        if inStep then
          for l in Γ.iface.tps do
            for j in Γ.after l do
              if let some [] := (LStep.afterLast j).applyU benv.U T C [] Γ then
                return .step (.afterLast j) []
        -- An earlier equation of this pass can already have identified
        -- two distinct rule instances. Only close on a checked clash.
        for x in mine do
          let .teq i j := x | continue
          if i == j then
            if let some [] := (Step.nodeUnify i).applyU benv.U T C [] Γ then
              return .step (.base (.nodeUnify i)) []
        if inStep && byLast then
          if let some tree := closeOrderedPremise T benv Γ then return tree
        bfail s!"evalAtoms: the checker's grounds decide {(reprStr decided).take 600}, which give {(reprStr (resOf decided)).take 600}, not Tamarin's formula {(reprStr target).take 600}"
    let res := resOf vs
    if res != target then note "evalAtoms:stale"
    -- Once evaluation proves false, later events can only give another
    -- reason to close this branch, possibly using nodes already merged.
    let cont (Γ' : System) : BM BTree :=
      if res == .disj [] then
        match (Step.disj gfalse).applyU benv.U T C [] Γ' with
        | some [] => pure (.step (.base (.disj gfalse)) [])
        | _ => bfail "evalAtoms: the checker's result ⊥ does not close the branch"
      else replay T ctx Γ' brs
    -- the grounds that use that a node is the last one (R4, R5): the checker's own grounds may
    -- decide the atom (after a merge with the last node); if they do not, the values are those
    -- that the last node decides (`evalL`, the step case of an induction)
    let st := Step.eval g vs
    if let some cases := st.applyU benv.U T C [] Γ then
      return ← afterStep st cases cont
    lstepThen T Γ (.evalL g vs) "evalL" cont
  | "formulaNorm" =>
    -- a solved formula (a disjunction that is split) is none of the checker's
    if (← jstr e "store") == "solvedFormulas" then return ← skip
    let g ← ec.formula (acOf T) Γ (← jget e "f")
    let ng2 ← ec.ng (acOf T) (← jget e "f2")
    if ec.ngD (ngOf (acOf T) [] g.norm) != ng2 then
      bfail s!"formulaNorm: the checker's normal form {(reprStr (ngOf (acOf T) [] g.norm)).take 1500} is not Tamarin's {(reprStr ng2).take 1500}"
    one (.norm g)
  | "fnegLess" =>
    let f ← jget e "f"
    match ← jarrK f "guards" with
    | [a] =>
      match ← jarrK a "less" with
      | [i, j] => one (.negLess (← ec.time i) (← ec.time j))
      | _ => bfail "malformed negated ordering"
    | _ => bfail "malformed negated ordering"
  | "fnegNodeEq" =>
    let f ← jget e "f"
    match ← jarrK f "guards" with
    | [a] =>
      match ← jarrK a "eq" with
      | [i, j] => one (.neqSplit (← ec.time i) (← ec.time j))
      | _ => bfail "malformed negated equation"
    | _ => bfail "malformed negated equation"
  -- (the induction's split: the builder checks its formulas at the root, `buildInduction`)
  | "induction" => skip
  | "last" =>
    -- R1: Tamarin inserts `last(node)`, the checker's atom `node = L`, which it merges
    -- (`L`, the checker's last variable, becomes `node`); with a last node `was` before, as
    -- Tamarin's node equation `node = was`, whose `eqs` follow
    let some (.n l) := ec.m[lastKey]? | bfail "last: an event of the last node outside the step case of an induction"
    let i ← ec.node (← jget e "node")
    let was ← jget e "was"
    if !was.isNull then
      let w ← ec.node was
      if w != l then bfail s!"last: Tamarin's last node {w} is not the checker's {l}"
    if i == l then return ← skip
    stepThen T Γ (.merge .teq i l) (replay T (ctx.comp [] [(l, i)]) · brs)
  | "fnegLast" =>
    -- R2: `¬last(i)`, the checker's `¬(L = i)`, is split into `L < i ∨ i < L`; Tamarin's last
    -- variable `last` is the checker's `L` (with `fresh`, a variable Tamarin draws for it)
    let some (.n l) := ec.m[lastKey]? | bfail "fnegLast: an event of the last node outside the step case of an induction"
    let lj ← jget e "last"
    let ctx ← if (e.getObjValAs? Bool "fresh").toOption == some true then
        match varKeyJ lj with
        | some k => pure { ctx with corr := { ctx.corr with m := ctx.corr.m.insert k (.n l) } }
        | none => bfail "fnegLast: a last variable that is no variable"
      else do
        let w ← ec.node lj
        if w != l then bfail s!"fnegLast: Tamarin's last node {w} is not the checker's {l}"
        pure ctx
    let f ← jget e "f"
    let [a] ← jarrK f "guards" | bfail "malformed negated last atom"
    let x ← ec.time (← jget a "last")
    stepThen T Γ (.neqSplit l ⟨x⟩) (replay T ctx · brs)
  | "lastInjMerge" =>
    -- R6 (`mergeLastInjectiveFactNodes`): each candidate is an edge from `i` into the last
    -- node `k` with an injective fact and a node `j` after `i` with that fact. With two of
    -- them ordered the branch closes: `j` after `k` (`afterLast`), or `i < j < k`
    -- (`injOrder … none`); otherwise each `j = k` (`injLast`) is merged, `k` into `j`, as the
    -- node equations whose `eqs` follow
    let some (.n _) := ec.m[lastKey]? | bfail "lastInjMerge: an event of the last node outside the step case of an induction"
    let cand (c : Json) : BM ((NodePos × NodePos) × TimepointVar × Bool × Nat) := do
      let [[a, ci], [k, pk]] ← (← jarrK c "edge").mapM jarr | bfail "lastInjMerge: malformed edge"
      let .ok ci := ci.getNat? | bfail "lastInjMerge: malformed edge"
      let .ok pk := pk.getNat? | bfail "lastInjMerge: malformed edge"
      let at_ ← jget c "at"
      let (prem, idx) ← if jhas at_ "prem" then pure (true, ← jnat at_ "prem")
        else pure (false, ← jnat at_ "conc")
      pure ((((← ec.node a), ci), ((← ec.node k), pk)), ← ec.node (← jget c "j"), prem, idx)
    let cs ← (← jarrK e "cands").mapM cand
    if !(← jget e "ordered").isNull then
      -- the first candidate whose `j` and `k` are ordered, as Tamarin takes it
      for (ed, j, prem, idx) in cs do
        let k := ed.2.1
        if (Γ.after k).contains j then
          return ← lstepThen T Γ (.afterLast j) "afterLast" fun _ => bfail "afterLast: a case"
        if (Γ.after j).contains k then
          let st := Step.injOrder ed j prem idx none
          if let some [] := st.applyU benv.U T C [] Γ then return .step (.base st) []
          let i := ed.1.1
          if let some proof := closeOrderedActions T benv Γ j i then return proof
          -- For i → k, j < k and distinct i, j, injectivity gives j < i.
          -- Try the induction hypothesis on that ordered pair of actions.
          let ord := Step.injOrder ed j prem idx (some true)
          if let some [Δ] := ord.applyU benv.U T C [] Γ then
            if let some proof := closeOrderedActions T benv Δ j i then return .step (.base ord) [proof]
          bfail "injOrder: no contradiction for these nodes"
      bfail "lastInjMerge: Tamarin orders a candidate's nodes, the checker none"
    let eqs ← jarrK e "eqs"
    let mut out : List ((NodePos × NodePos) × TimepointVar × Bool × Nat) := []
    for q in eqs do
      let [a, b] ← jarr q | bfail "lastInjMerge: malformed equation"
      let j ← ec.node a
      let k ← ec.node b
      let some c := cs.find? (fun (ed, j', _, _) => j' == j && ed.2.1 == k)
        | bfail s!"lastInjMerge: the equation {j} = {k} is no candidate's"
      out := out ++ [c]
    -- each `injLast` adds `j = k`, which the merge of `k` into `j` uses (the later candidates
    -- with `k` renamed)
    let rec go (Γ : System) (ctx : Ctx) : List ((NodePos × NodePos) × TimepointVar × Bool × Nat) → BM BTree
      | [] => replay T ctx Γ brs
      | (ed, j, prem, idx) :: rest => do
        let k := ed.2.1
        let r (x : TimepointVar) : TimepointVar := if x == k then j else x
        if j == k then go Γ ctx rest else
        lstepThen T Γ (.injLast ed j prem idx) "injLast" fun Γ' =>
          stepThen T Γ' (.merge .teq j k) fun Γ'' =>
            go Γ'' (ctx.comp [] [(k, j)])
              (rest.map fun (ed', j', p', i') => (((r ed'.1.1, ed'.1.2), (r ed'.2.1, ed'.2.2)), r j', p', i'))
    go Γ ctx out
  | "solveGoal" =>
    let goal ← jget e "goal"
    let ctx := { ctx with goal := some (goal, ec) }
    if evName goal != "chain" then return ← replay T ctx Γ brs
    -- Markers only describe omissions. No marker can close a branch.
    let isDrop (b : List Json × Cont) : Bool := b.1.isEmpty && match b.2 with
      | .pruned w _ => droppedWhys.contains w
      | _ => false
    let rest := brs.filter (!isDrop ·)
    if !rest.isEmpty then replay T ctx Γ rest else
    goalCases T Γ (← goalStepOf T ctx Γ (goal, ec)) []
  | "exploitIn" =>
    let i ← ec.node (← jget e "id")
    let j ← ec.node (← jget e "j")
    let (ri, nr) ← ruleWithRef .isend
    let ren ← nr.vars.eraseDups.mapM fun x => do pure (x, ⟨← freshName x.name, x.sort⟩)
    one (.premise i (← jnat e "prem") [{ rule := ri, idx := 0, node := j, ren }])
  | "exploitFr" =>
    let i ← ec.node (← jget e "id")
    let j ← ec.node (← jget e "j")
    let (ri, nr) ← ruleWithRef .fresh
    -- the fresh variable that Tamarin introduces (`new`), or, for a premise that is already a
    -- fresh variable, none: the rule's variable is a new name that the unification eliminates
    let fresh ← (← jarrK e "new").filterMapM fun v => do
      if (v.getObjValAs? String "s").toOption == some "fresh" then pure (some (← ec.var v)) else pure none
    let fv : Var ← match fresh with
      | [x] => pure x
      | [] => pure ⟨← freshName "n", .fresh⟩
      | _ => bfail s!"exploitFr introduces {fresh.length} fresh variables"
    let ren := nr.vars.eraseDups.map fun x => (x, fv)
    let v ← jnat e "prem"
    -- Unifying the goal first can specialize Fr(x) to a public name
    -- or a compound term. Ask the checker whether the premise is impossible.
    if let some ⟨"Fr", false, [t]⟩ := premAt none Γ i v then
      if !(t matches .var ⟨_, .msg⟩ | .var ⟨_, .fresh⟩) then
        if let some [] := (Step.premise i v []).applyU benv.U T C [] Γ then
          return .step (.base (.premise i v [])) []
    let st := Step.premise i v [{ rule := ri, idx := 0, node := j, ren }]
    -- Solving Fr(x) can replace a message variable by a fresh name.
    -- Events before the next subst still refer to x. Read its image
    -- from the premise in the system returned by the checker.
    stepThen T Γ st fun Γ' =>
      let ctx := match premAt none Γ i v, premAt none Γ' i v with
        | some ⟨"Fr", false, [.var x]⟩, some ⟨"Fr", false, [t]⟩ =>
          if t == .var x then ctx else ctx.comp [(x, t)]
        | _, _ => ctx
      replay T ctx Γ' brs
  | "allInst" =>
    -- Read the event's new variables once. Any checked rename or
    -- split changes the system, clause, instance and implied formula
    -- together, so re-read them under the composed correspondence.
    let resume (Δ : System) (σ : Subst) (ρ : List (TimepointVar × TimepointVar) := [])
        (splitId : Option Nat := none) :=
      -- Specializing a guard can split a disjunction before its logged
      -- simplification. Its alternatives are already separate proof branches.
      let ctx := match splitId with
        | none => ctx
        | some d => { ctx with disjs := ctx.disjs.map fun (entry : DEntry) =>
            if entry.ref == DRef.pending d then { entry with ref := DRef.applied, alts := [] } else entry }
      event T (ctx.comp σ ρ) Δ (e.setObjVal! "new" (.arr #[])) brs
    -- Prefer a split that resolves the clause or a missing guard in every
    -- live branch. Several independent bindings may be needed. In that
    -- case take a relevant single outcome without branching speculatively.
    let specialize (focus : Thunk (List Var)) (progress : System → Subst → BM Bool) :
        BM (Option BTree) := do
      let mut pending := none
      for D in Γ.disjs do
        let .ok (st, cases) ← splitAll Γ D | continue
        let mut ready := []
        for (Δ, _, σ) in cases do
          let closed ← closeAlt T Δ
          if closed.isNone && !(← progress Δ σ) then break
          ready := (Δ, σ, closed) :: ready
        if ready.length == cases.length then
          let children ← ready.reverse.mapM fun (Δ, σ, closed) => do
            if let some t := closed then return t
            resume Δ σ [] (some D.id)
          return some (.step (.base st) children)
        if let [(Δ, _, σ)] := cases then
          if pending.isNone && !Δ.disjs.isEmpty && σ.any (fun p => focus.get.contains p.1) then
            pending := some (st, D.id, Δ, σ)
      let some (st, d, Δ, σ) := pending | return none
      return some (.step (.base st) [← resume Δ σ [] (some d)])
    -- Instantiating reusable lemmas may introduce separate nodes for
    -- actions that must share one time. Try their common premises first.
    if (brs matches (_, .node _) :: _ :: _) && (Γ.nodes matches [_]) && Γ.disjs.isEmpty &&
        !ctx.tab.isEmpty &&
        (e.getObjValAs? String "store").toOption == some "lemmas" then
      if let .ok (some tree, s) := closeJointSources T ctx Γ none benv (← get) then
        set s
        return tree
    -- Tamarin holds a reused lemma by its conjuncts, the checker as one formula: a clause of
    -- the store of lemmas is split off it first
    let ngc ← ec.ng (acOf T) (← jget e "clause")
    let order := ec.clauseOrder (acOf T) ngc
    let some (g, xs) := Γ.formulas.findSome? (fun g => (order g).map (g, ·)) | do
      if (← jstr e "store") != "lemmas" then
        let found ← specialize (Γ.formulas.flatMap (·.toFormula.freeM)) fun Δ σ => do
          let c := ec.comp σ
          let q ← c.ng (acOf T) (← jget e "clause")
          return Δ.formulas.any fun h => (c.clauseOrder (acOf T) q h).isSome
        if let some t := found then return t
        bfail s!"formula not in the system: {(reprStr ngc).take 3000}"
      match Γ.formulas.find? (fun g => match g with
          | .conj gs => gs.any (fun h => (order h).isSome)
          | _ => false) with
      | some g =>
        let Γ' ← applyOne T Γ (.conj g)
        return .step (Step.conj g) [← replay T ctx0 Γ' (brs.map fun (l, c) => (e :: l, c))]
      | none => bfail s!"allInst: no reused lemma of the system has the clause {(reprStr ngc).take 1500}"
    match g with
    | .guarded .all _ as body =>
      -- the instance of each bound variable, in binder order
      let insts ← jarrK e "inst"
      if insts.length != xs.length then bfail s!"allInst: {insts.length} images for {xs.length} variables"
      let mut ms : List (Var × TheoryTerm) := []
      let mut ts : List (TimepointVar × TimepointVar) := []
      for (x, t) in xs.zip insts do
        match x with
        | .msg x => ms := ms ++ [(x, ← ec.term t)]
        | .time i => ts := ts ++ [(i, (⟨← ec.time t⟩ : TimepointVar))]
      -- a variable of the instance that a binder of the clause would capture: renamed in the
      -- system first (a checked rename step), and in the events that follow
      let inner := body.toFormula.tbinders ++ (as.map (fun a => a.toFormula)).flatMap (·.tbinders)
      let innerM := body.toFormula.binders ++ (as.map (fun a => a.toFormula)).flatMap (·.binders)
      let pairsT : List (TimepointVar × TimepointVar) ← ((ts.map (·.2)).eraseDups.filter inner.contains).mapM fun a => do
        pure (a, ⟨← freshName a.name⟩)
      let pairsM : List (Var × Var) ← ((ms.flatMap (·.2.vars)).eraseDups.filter innerM.contains).mapM fun v => do
        pure (v, ⟨← freshName v.name, v.sort⟩)
      if !pairsM.isEmpty || !pairsT.isEmpty then
        let rn := Step.rename pairsM pairsT
        let Δ ← applyOne T Γ rn
        let σ := pairsM.map fun (v, v') => (v, .var v')
        return .step rn [← resume Δ σ pairsT]
      let st := Step.all g ms ts
      let some [Γ1] := st.applyU benv.U T C [] Γ | do
        let guards := as.map fun a => (a.substF (instM xs ms)).substT (instT xs ts)
        let bad := guards.filter fun a => !entails (sigSyms T.sig) Γ a
        let found ← specialize (bad.flatMap (·.toFormula.freeM)) fun Δ σ =>
          pure (bad.any fun a => entails (sigSyms T.sig) Δ (a.substF σ.app))
        if let some t := found then return t
        bfail s!"S∀ does not apply: instance {ms.map (fun p => (p.1.name, reprStr p.2))} {ts}; guards not entailed: {bad.map reprStr}"
      let wrap (t : BTree) : BTree := .step st [t]
      -- Instantiating a prohibition can already give the empty disjunction.
      -- Close it before replaying any further merges or equation-store work.
      if body == gfalse then
        if let some [] := (Step.disj gfalse).applyU benv.U T C [] Γ1 then
          return wrap (.step (.base (.disj gfalse)) [])
      -- Tamarin stores the instance in its normal form (`implied`), and says so if that is
      -- not the instance itself (`instance`)
      if jhas e "instance" then
        let inst := (body.substF (instM xs ms)).substT (instT xs ts)
        let implied ← ec.ng (acOf T) (← jget e "implied")
        if ec.ngD (ngOf (acOf T) [] inst.norm) != implied then
          bfail s!"allInst: the checker's normal form of the instance {(reprStr (ngOf (acOf T) [] inst.norm)).take 1500} is not Tamarin's {(reprStr implied).take 1500}"
        let Γ2 ← applyOne T Γ1 (.norm inst)
        pure (wrap (.step (Step.norm inst) [← replay T ctx Γ2 brs]))
      else pure (wrap (← replay T ctx Γ1 brs))
    -- Tamarin instantiates `⊥` (a restriction `F`) as a clause without variables: the
    -- system has no model, by the empty disjunction
    | .disj [] => pure (.step (Step.disj g) [])
    | _ => bfail "S∀ on a formula that is not universal"
  | "kdPremise" =>
    let p ← ec.pos (← jget e "p")
    let vl ← ec.node (← jget e "vl")
    let t ← ec.term (← jget e "t")
    match t with
    | .var y => one (.kdPremise p.1 p.2 vl y)
    | _ => bfail "KD premise with a non-variable message"
  | "requiresKU" =>
    -- a part `t` of `KU(f(a, b)) @ id` for a symbol `f` of `ctorOnly`: a component of a pair,
    -- or an element of a multiset union (the step compares modulo the axioms)
    let i ← ec.node (← jget e "id")
    let name ← jget e "vk"
    let vk ← ec.node name
    let t ← ec.term (← jget e "t")
    -- A source application declares its names in advance. The source case may
    -- have already introduced this action, or may use the same name for a
    -- different node. In the latter case choose a fresh witness and change
    -- only the correspondence of the newly introduced name.
    let used := !Γ.freshTime vk
    if used && Γ.formulas.any (fun g =>
        GF.eqv (sigSyms T.sig) g (.ato (.action (kuAct t) vk))) then return ← skip
    let (vk, ctx) ← if used && (newsOf e).contains name then do
        let some k := varKeyJ name | bfail "requiresKU: expected a node variable"
        let j : TimepointVar := ⟨← freshName vk.name⟩
        pure (j, { ctx with corr := { ec with m := ec.m.insert k (.n j), decl := ec.decl.erase k } })
      else pure (vk, ctx)
    -- Regrouped unions can deliver the same part from a different
    -- action. Only the actual parent orders the new action.
    let part := (tryOne (.pairKU i vk t)).orElse fun _ =>
      Γ.formulas.findSome? fun g => do
        let .ato (.action ⟨"KU", false, [_]⟩ j) := g | none
        guard (j != i && isCtorKU T Γ C.ctorOnly j t g)
        tryOne (.pairKU j vk t)
    if let some (st, Δ) := part then return .step st [← replay T ctx Δ brs]
    let kus : List TheoryTerm := Γ.formulas.flatMap (fun g => match g with
      | .ato (.action fa j) => if j == i && fa.name == "KU" then fa.args else []
      | _ => [])
    bfail (s!"requiresKU {i} {vk} {reprStr t}: KU atoms at {i}: {kus.map reprStr}; " ++
      s!"constructor-only {C.ctorOnly}, {vk} used {!Γ.freshTime vk}, KU facts {C.kuActsConcs} {C.kuConcsActs}, " ++
      s!"normal values {kus.map (normalTerm T Γ)}; path {ctx.path.reverse}")
  | "exploitKU" =>
    one (.kuPremise (← ec.node (← jget e "id")) (← jnat e "prem") (← ec.node (← jget e "vk")))
  | "less" =>
    let i ← ec.node (← jget e "i")
    let j ← ec.node (← jget e "j")
    let why ← jstr e "why"
    if Γ.less.contains (i, j) then skip
    else match (e.getObjVal? "witness").toOption with
      | none | some .null =>
        -- A proper part already known at i needs no new node in the
        -- solver. Derive the order by introducing the constructor's
        -- earlier witness and identifying it with i by KU uniqueness.
        if why == "adversary" then
          for g in Γ.formulas do
            let .ato (.action ⟨"KU", false, [t]⟩ k) := g | continue
            if k != i then continue
            let vk : TimepointVar := ⟨← freshName "‡part"⟩
            let part := Step.pairKU j vk t
            let merge := Step.merge (.ku t) i vk
            let some [Δ] := part.applyU benv.U T C [] Γ | continue
            let some [Ω] := merge.applyU benv.U T C [] Δ | continue
            return .step (.base part) [.step (.base merge) [← replay T ctx Ω brs]]
        -- an ordering without a witness: of a source case (`fromCase`), which the case's own
        -- log derived (the checker's case lacks it where that log's ordering had no step; an
        -- ordering by injective facts has its witness at the application), or one that the
        -- event before it states (a formula's atom, the adversary's ordering)
        if (e.getObjValAs? Bool "fromCase").toOption == some true then note s!"less:fromCase:{why.replace " " "_"}"
        else note s!"less:unstated:{why.replace " " "_"}"
        skip
      | some w =>
        match ← lessStep T ec.rd Γ i j why w with
        | .ok st =>
          let some cases := st.applyU benv.U T C [] Γ | do
            -- (the witness's step does not apply to the checker's system, where a variable
            -- that Tamarin's substitution has bound is still a variable: counted)
            note s!"less:stepFails:{why.replace " " "_"}"
            skip
          afterStep st cases (replay T ctx · brs)
        -- (an ordering of a source's derivation by the edge into the goal's premise: the
        -- application orders it, by its `fromCase` witness)
        | .error "goalEdge" => skip
        | .error r =>
          -- grounds the checker has no step for
          note s!"less:noStep:{r}"
          skip
  | "merge" =>
    let keepJ ← jget e "keep"
    let keep ← ec.node keepJ
    let why ← jstr e "why"
    let removesJ ← jarrK e "remove"
    -- Several names can already denote the same node in the checker.
    let removes := (← removesJ.mapM ec.node).eraseDups
    let same ← match why with
      | "fresh" => pure Same.fresh
      | "kd" =>
        -- Equality of whole unions does not justify merging their elements.
        -- Keep both constraints when the checker cannot validate the merge.
        if (keep :: removes).any (looseHop Γ · |>.isSome) then
          if let some t ← closeAlt T Γ then return t
          if let some t ← closePending T Γ then return t
          if let some t := closeEarlier T benv Γ then return t
          if let some t := closeInstance T benv Γ then return t
          if removes.any (fun r => r != keep && !decide (Same.kd.ok T C.kuActsConcs Γ keep r)) then
            return ← skip
        pure Same.kd
      | "ku" => pure (Same.ku (← ec.term (← jget e "term")))
      | _ => bfail s!"merge for {why}"
    let mut steps : Array Step := #[]
    let mut Γ' := Γ
    let mut m : List (TimepointVar × TimepointVar) := []
    let mut ctx := ctx
    for r in removes do
      if r != keep then
        -- After regrouping a multiset, a different common action may justify
        -- this merge. Require the checker to validate that witness.
        let mut witness := same
        if let .ku _ := same then
          if !decide (same.ok T (← read).tabs.kuActsConcs Γ' keep r) then
            for g in Γ'.formulas do
              let .ato (.action ⟨"KU", false, [u]⟩ j) := g | continue
              if j != keep && j != r then continue
              if decide ((Same.ku u).ok T (← read).tabs.kuActsConcs Γ' keep r) then
                witness := .ku u
                break
        if T.sig.bp && (witness matches .fresh) &&
            !decide (witness.ok T C.kuActsConcs Γ' keep r) then
          if let some (Δ, before, τ, v, u) := unifyFreshSuppliers T benv Γ' keep r then
            Γ' := Δ
            steps := steps ++ before.toArray
            ctx := ctx.comp τ [(v,u)]
            note "pairing:setupMerge"
        let s := Step.merge witness keep r
        if let .ku t := witness then
          if !decide (witness.ok T (← read).tabs.kuActsConcs Γ' keep r) then
            -- A bare action can remain separate when the grouping changed.
            -- It stays in the checker system with all its constraints.
            if (acOf T).contains "union" && !Γ'.nodes.any (·.id == r) then continue
            let ac := sigSyms T.sig
            bfail s!"merge of {keep} and {r} by KU({reprStr t |>.take 300}): KU actions are conclusions {(← read).tabs.kuActsConcs}, normal {normalTerm T Γ' t}, KU action at {keep} {Γ'.hasAtom ac (.action (kuAct t) keep)}, at {r} {Γ'.hasAtom ac (.action (kuAct t) r)}; the term's variables in the system {t.vars.map fun v => (v.name, Γ'.varsM.contains v)}, Tamarin's names of them {ec.m.toList.filterMap fun (k, im) => match im with | .t (.var v) => if t.vars.contains v then some k else none | _ => none}; the checker's actions there {(reprStr (Γ'.formulas.filterMap fun g => match g with | .ato (.action fa i) => if i == keep || i == r then some fa.args else none | _ => none)).take 600}; its pending disjunctions on their variables {(reprStr (Γ'.disjs.filter fun D => D.alts.any fun A => A.any fun (l, _) => match l with | .var x => (Γ'.formulas.any fun g => match g with | .ato (.action fb j) => (j == keep || j == r) && fb.args.any (·.vars.contains x) | _ => false) | _ => false)).take 1500}"
        Γ' ← applyOne T Γ' s
        m := m ++ [(r, keep)]
        steps := steps.push s
    -- the unification of the merged instances that follows has no unifier (a dead `eqs`),
    -- or the instances clash by their shape (`clash`: the branch that the store drops ends
    -- with the merge): the checker's node constraints of the one node do not unify either
    let arms := brs.map fun (l, c) => UBr.at l c
    let deadNext := !arms.isEmpty && arms.all fun b => match b.ev, b.cont with
      | some x, _ => (x.getObjValAs? Bool "dead").toOption == some true && !jhas x "disj" && !jhas x "k"
      | none, .pruned "eqStore" x => b.pre.isEmpty && jhas x "clash"
      | none, _ => false
    if deadNext && !steps.isEmpty then
      let st := Step.nodeUnify keep
      match ← applyStep T Γ' st with
      | [] => return prependSteps steps (.step (.base st) [])
      | _ => bfail s!"the instances of the nodes merged into {keep} unify for the checker, not for Tamarin"
    -- Simplification can immediately use the bindings of this unification
    -- to rule out pending alternatives. Replay it at that point, accounting
    -- for every system the checker produces, as in `nodeMerge` below.
    if !steps.isEmpty && !arms.isEmpty && arms.all (fun b => b.ev.any mergeUnifies) then
      if let [a, b] := Γ'.nodes.filter (·.id == keep) then
        let st := Step.nodeUnify keep
        let some results := unifyNodesWith withBindings benv.U Γ' a b
          | bfail s!"cannot unify the merged nodes at {keep}"
        let cs ← fork T (ctx.comp [] m) Γ' results arms (some (nodeFact b))
        let tail ← stepOfM T Γ' st cs
        return prependSteps steps tail
    let tail ← replay T (ctx.comp [] m) Γ' brs
    pure (prependSteps steps tail)
  | "mergeEdges" =>
    -- a branch that Tamarin drops here because two edges clash (`edgeIndex`): the entry's
    -- witness is in the system before the merges, none of which is made
    if !brs.isEmpty && brs.all (fun b => b.1.map evName == ["edgeClash"]) then
      return ← replay T ctx Γ brs
    let pairs ← (← jarrK e "eqs").mapM fun p => do
      match ← jarr p with
      | [a, b] => pure (a, b)
      | _ => bfail "malformed edge merge"
    let edges ← jarrK e "edges"
    let mut steps : Array Step := #[]
    let mut Γ' := Γ
    -- the merges so far (each node to the one it merged into): a pair and its edges name the
    -- nodes as the event lists them, before any merge of the event
    let mut rep : List (Json × Json) := []
    for ((aJ0, bJ0), k) in pairs.zipIdx do
      let aJ := (rep.lookup aJ0).getD aJ0
      let bJ := (rep.lookup bJ0).getD bJ0
      let a ← ec.node aJ
      let b ← ec.node bJ
      if a != b && Γ'.nodes.any (·.id == b) then
        -- the two edges behind the pair: into one premise from conclusions of one index of
        -- the two nodes, or out of one linear conclusion into premises of one index of them
        let pos (x : Json) : BM NodePos := do
          let [n, i] ← jarr x | bfail "malformed edge end"
          ec.pos (Json.arr #[(rep.lookup n).getD n, i])
        let some ej := edges[k]? | bfail s!"mergeEdges: no edges for pair {k}"
        let [e1, e2] ← jarr ej | bfail "malformed mergeEdges edges"
        let ([c1, p1], [c2, p2]) := (← jarr e1, ← jarr e2) | bfail "malformed mergeEdges edge"
        let (c1, p1, c2, p2) := (← pos c1, ← pos p1, ← pos c2, ← pos p2)
        let w := if p1 == p2 then Same.edgeIn c1.2 p1 else Same.linear c1 p1.2
        let s := Step.merge w a b
        let some [Δ] := s.applyU benv.U T C [] Γ' |
          bfail s!"mergeEdges: the edges {(c1, p1)} and {(c2, p2)} make no merge of {a} and {b} for the checker (edges {Γ'.edges})"
        rep := (rep.map fun (x, y) => (x, if y == bJ then aJ else y)) ++ [(bJ, aJ)]
        Γ' := Δ
        steps := steps.push s
    let tail ← replay T (ctx.comp [] (← rep.mapM fun (b, a) => do pure (← ec.node b, ← ec.node a))) Γ' brs
    pure (prependSteps steps tail)
  | "nodeMerge" =>
    let rawIds ← jarrK e "ids"
    let ids ← rawIds.mapM ec.node
    let mut steps : Array Step := #[]
    let mut Γ' := Γ
    let mut brs := brs
    let mut ctx := ctx
    -- Tamarin's record keeps the unifiers of the event's nodes as a disjunction of its
    -- equation store (`later`): so does the checker, for all the nodes of the event at once
    -- (`Step.nodeUnifyDefer`), and the events that name Tamarin's disjunction act on the
    -- checker's
    let isLater : Json → Bool := fun x => evName x == "eqs" && jhas x "later"
    let laterAt : Option (List Json × Json) := brs.head?.bind fun b =>
      let win := b.1.takeWhile (fun x => !(evName x ∈ ["solveGoal", "node", "source", "step"]))
      (win.findIdx? (fun x => evName x == "eqs")).bind fun k =>
        (win[k]?).bind fun x => if isLater x then some (win.take k, x) else none
    if let some (pre, le) := laterAt then
      let lc ← ctx.corr.after Γ pre
      let dup := ids.filter fun i => (Γ'.nodes.filter (·.id == i)).length ≥ 2
      let d ← nextNum
      -- In the derivation of a premise source new suppliers go at the
      -- front of the checker’s list. A later source application can merge
      -- another instance against the one that Tamarin kept. If the equality
      -- stays pending, keep that original representative when possible.
      if ctx.rootPrem.isSome && (acOf T).contains "union" && (← jarrK le "unifiers").length > 1 then
        for i in dup do
          let (extra, Δ) ← keepSupplier T Γ' i
          Γ' := Δ
          steps := steps ++ extra.toArray
      let sd := Step.nodeUnifyDefer dup d
      match ← applyOpt T Γ' sd with
      | none => return prependSteps steps (.step sd [])
      | some Γ'' =>
        Γ' := Γ''; steps := steps.push sd
        ctx := { ctx with merged := ctx.merged ++ dup }
        brs := brs.map fun (l, c) => (l.eraseP isLater, c)
        let tid ← jnat le "later"
        let some D := Γ'.disjs.find? (·.id == d) | bfail "the deferring merge has no disjunction"
        let us ← jarrK le "unifiers"
        let free ← lc.binds (← jget le "free")
        -- When both stores have a single alternative, there is no
        -- permutation to recover. selectAlts still splits the actual store.
        let alts ← if D.alts.length == 1 && us.length == 1 && (acOf T).contains "union" then
            pure [[0]]
          else altCorr (acOf T) D.alts free (← us.mapM lc.listing) (specialized := true)
        ctx := ctx.setD { tid, ref := .pending d, alts }
        -- For unions, the logged chosen substitution can already include
        -- later eqSimp steps with a different grouping. Start with free
        -- and replay those steps when their fresh names are in scope.
        let shared ← if (acOf T).contains "union" then pure free
          else lc.unifier ((le.getObjVal? "chosen").toOption.getD (Json.arr #[]))
        -- An immediate singleton will apply the whole unifier to the
        -- system. If a shared AC term has a different syntactic grouping
        -- and cannot be factored, let that split apply it directly.
        let immediately := (acOf T).contains "union" && us.length == 1 && D.alts.length == 1 &&
          !brs.isEmpty && brs.all (fun (l, _) =>
          l.head?.any fun x => evName x == "eqSimp" &&
            (x.getObjValAs? Nat "id").toOption == some tid &&
            (x.getObjValAs? String "rule").toOption == some "singleton")
        for fe in ← sharedFactors Γ' (orientShared T D shared) do
          let some f ← tryCatch (some <$> factorStep T Γ' d fe)
              (fun err => if immediately then pure none else throw err) | break
          Γ' ← f.openCase
          steps := steps.push f.step
          ctx := ctx.comp f.bindings
    for i in ids do
      -- several nodes may carry the id (equations between three or more node variables):
      -- unify them two at a time
      for _ in [:Γ'.nodes.length] do
        let n1 :: n2 :: _ := Γ'.nodes.filter (·.id == i) | break
        let s := Step.nodeUnify i
        let some results := unifyNodesWith withBindings benv.U Γ' n1 n2
          | bfail s!"cannot unify the merged nodes at {i}"
        match results with
        | [] => return prependSteps steps (.step s [])
        | [(Δ, τ)] =>
          ctx := ctx.comp τ
          Γ' := Δ
          steps := steps.push s
        | _ =>
          let again := e.setObjVal! "ids" (Json.arr ((rawIds.zip ids).dropWhile (·.2 != i) |>.map (·.1)).toArray)
          let cs ← fork T ctx Γ' results (brs.map fun (l, c) => UBr.at l c [again]) (some (nodeFact n2))
          return prependSteps steps (← stepOfM T Γ' s cs)
    return prependSteps steps (← replay T ctx Γ' brs)
  | "rename" | "restrict" =>
    -- (the renaming and the restriction are the correspondence's, `Corr.take`)
    replay T ctx Γ brs
  -- Tamarin's simplification of its equation store, one firing on one disjunction
  | "eqSimp" =>
    let tid ← jnat e "id"
    let rule ← jstr e "rule"
    let ent ← ctx.needD tid s!"eqSimp {rule}"
    let pendingIn (what : String) : BM (Nat × Disj) := do
      match ent.ref with
      | .applied => bfail s!"eqSimp {rule} on Tamarin's disjunction {tid}, which the checker has applied ({what})"
      | .pending d =>
        match Γ.disjs.find? (·.id == d) with
        | some D => pure (d, D)
        | none => bfail s!"eqSimp {rule} on Tamarin's disjunction {tid}: the checker's system has no disjunction {d}"
    match rule with
    | "abstractFun" | "abstractName" | "abstractSortedVar" | "identify" =>
      let (_, D) ← pendingIn "a factoring"
      let ctx := ctx.setD ent
      -- the factoring in Tamarin's names: the variables it binds, to terms over the event's
      -- new variables, and their images before the event
      let fac ← decBindings (← jget e "factor")
      let news ← (newsOf e).mapM decVar
      let imgs ← fac.mapM fun (x, _) => ctx0.corr.imgV s!"eqSimp {rule} of {tid}" x
      -- (Tamarin factors its alternatives as `apply` left them, unified again under the
      -- store's substitution; the checker's are not, and may bind the variable to a more
      -- general term that the factoring does not fit: counted, `unfactored`)
      let step : BM BTree := do
        let some (bs, f, ent', wrap) ← tryCatch
            (do
              let bs ← ec.binds (← jget e "factor")
              pure (some (bs, ← factorListed T Γ D ent bs)))
            (fun _ => pure none)
          | do note "unfactored"; replay T ctx Γ brs
        let some Δ := f.next | return wrap (.step (.base f.step) [])
        let tail := (brs.head?.map Prod.fst).getD []
        let next ← orientFactor T Δ ((ctx.setD ent').comp f.bindings) D.id tid bs tail
        return wrap (.step (.base f.step) [← replay T next Δ brs])
      if imgs.any fun ix => D.alts.any (·.any (·.1 == ix)) then step else
      -- no alternative of the checker's binds the variables: the factoring may be true of its
      -- state already (an earlier step bound them, e.g. the `chosen` of a deferred merge). Then
      -- each image is an instance of the factoring's term, which gives the new variables
      -- theirs; the checker's own variables there match only themselves. An image that is a
      -- term and no such instance is an error
      let mark (v : Var) : Var := ⟨"§" ++ v.name, v.sort⟩
      let pats ← fac.mapM fun (_, t) => do
        let olds ← (t.vars.eraseDups.filter (!news.contains ·)).mapM fun v => do
          pure (v, ← ctx0.corr.imgV s!"eqSimp {rule} of {tid}" v)
        pure (t.substF fun v => if news.contains v then .var (mark v) else (olds.lookup v).getD (.var v))
      let matched : Option (List (Var × TheoryTerm)) :=
        ((pats.zip imgs).foldlM (fun acc (pat, ix) => matchTermS acc pat ix) []).filter
          (fun (acc : List (Var × TheoryTerm)) => acc.all fun (v, u) => v.name.startsWith "§" || u == Term.var v)
      match matched with
      | none =>
        if let some (ix, pat) := (imgs.zip pats).find? (fun (p : TheoryTerm × TheoryTerm) => !(p.1 matches .var _)) then
          bfail s!"eqSimp {rule} of {tid}: the checker's {reprStr ix} is no instance of the factoring's {reprStr pat}"
        step
      | some acc =>
        let mut c := ctx.corr
        for v in news do
          match acc.lookup (mark v) with
          | some u => c := { c with m := c.m.insert (keyOf v) (.t u) }
          | none => bfail s!"eqSimp {rule} of {tid}: the new variable {v.name} is in none of the factoring's terms"
        replay T { ctx with corr := c } Γ brs
    | "apply" | "minimize" | "removeRenamings" =>
      -- each alternative of the listing comes from one before (`from`); the checker's
      -- alternatives none of whose Tamarin alternatives is left are dropped where the store
      -- refuted them (no unifier, a term out of normal form), and stay otherwise (a
      -- repetition, or alternatives that an empty one makes void)
      let froms ← (← jarrK e "from").mapM fun j => liftB (fromJson? j : Except String Nat)
      let origins := ent.alts.toArray
      let alts ← match ent.ref with
        | .applied => pure []
        | .pending _ => froms.mapM fun k => match origins[k]? with
          | some o => pure o
          | none => bfail s!"eqSimp {rule} of {tid}: no alternative {k} among Tamarin's {ent.alts.length}"
      let ctx := ctx.setD { ent with alts }
      match ent.ref with
      | .applied => replay T ctx Γ brs
      | .pending d =>
        let refuted ← (← jarrK e "dropped").filterMapM fun x => do
          let why ← jstr x "why"
          if why == "noUnifier" || why == "nonNormal" then pure (some (← jnat x "k")) else pure none
        let kept := Std.HashSet.ofList alts.flatten
        let gone := (refuted.filterMap (fun k => origins[k]?)).flatten.eraseDups.filter
          (fun c => !kept.contains c)
        let continueWith (Γ : System) (alts : List (List Nat)) : BM BTree := do
          let (steps, Γ', alts) ← if rule == "apply" then expandAlts T Γ d froms alts else pure ([], Γ, alts)
          let tail ← replay T (ctx.setD { ent with alts }) Γ' brs
          pure (prependSteps steps.toArray tail)
        if gone.isEmpty then continueWith Γ alts else
        -- Tamarin may subsequently mark this disjunction as tautological. In
        -- that case the checker can retain the entire pending disjunction.
        let some (st, closers, rest) ← tryCatch
            (some <$> dropAlts T Γ d gone s!"eqSimp {rule} of {tid}") fun err => do
              if brs.all (fun (l,_) => (l.takeWhile (evName · == "eqSimp")).any fun x =>
                    (x.getObjValAs? Nat "id").toOption == some tid &&
                    (x.getObjValAs? String "rule").toOption == some "tautology") then
                return none
              throw err
          | return ← continueWith Γ alts
        match rest with
        | some Γ' => pure (.step st (closers ++ [← continueWith Γ' (shiftAlts gone alts)]))
        | none => pure (.step st closers)
    | "singleton" =>
      let ctx' := ctx.dropD tid
      match ent.ref with
      | .pending d =>
        let some cs := ent.alts.head? | bfail s!"singleton of {tid}: missing alternative"
        -- A variable can already stand for a term after regrouping a union.
        -- Carry that term to its fresh name before reading the remaining bindings.
        let introduced := if !ctx.regroupedKU then [] else
          (newsOf e).filterMap fun x => do
            let .t (.var n) ← (varKeyJ x).bind (ec.m[·]?) | none
            guard (!Γ.varsM.contains n)
            return n
        let mut known : Subst := []
        let mut rest := #[]
        for b in ← jarrK e "factor" do
          let v ← jget b "v"
          if !isNodeVar v then
            if let .t t ← ec.rd v then
              if !(t matches .var _) then
                -- A preceding unifier can already have applied this factor.
                -- Only the correspondence omits it. selectAlts still splits
                -- the actual disjunction and checks every resulting branch.
                let target ← ec.term (← jget b "t")
                if Term.eqv (sigSyms T.sig) t target then continue
                if let .var n := target then
                  if introduced.contains n then
                    if let some u := known.lookup n then
                      if !Term.eqv (sigSyms T.sig) u t then bfail s!"singleton of {tid}: incompatible images for {n.name}"
                      continue
                    known := (n, t) :: known
                    continue
          rest := rest.push b
        let ctx' := ctx'.comp known
        let sT ← (ec.comp known).binds (.arr rest)
        let names := introduced.filter fun n => (known.lookup n).isNone
        selectAlts T Γ d s!"singleton of {tid}" [(cs, sT)] (singletonNames := names) fun _ m ρ grouped Γ' => do
          let ctx' := { ctx' with regroupedKU := ctx'.regroupedKU || grouped }
          -- A declared source name may already be a system variable. When
          -- the split itself maps that name to the matched variable, comp
          -- has already updated the correspondence.
          let ρ := ρ.filter fun (x, y) => m.app y != .var x
          replay T (← (ctx'.comp m).rebind e ρ) Γ' brs
      | .applied =>
        -- the alternative is the checker's already: where Tamarin binds a variable of the
        -- system to a new variable, the checker renames it
      let vm := Γ.varsM
      -- (the bindings modulo AC: a variable inside a bound term is Tamarin's new one there)
      let eqs ← (← jarrK e "factor").filterMapM fun b => do
        let v ← jget b "v"
        if isNodeVar v then return none
        let .t l ← ec.rd v | bfail s!"singleton of {tid}: a binding of a node"
        pure (some (l, ← ec.term (← jget b "t")))
      let some ρ := imageMatch (acOf T) eqs
        | bfail s!"singleton of {tid}: Tamarin's factor renames none of the checker's variables"
      let ρ := ρ.filter fun (x, y) => x != y && vm.contains x && !vm.contains y
      replay T (← ctx'.rebind e ρ) Γ brs
    | "tautology" => replay T (ctx.dropD tid) Γ brs
    | "emptyDisj" =>
      -- Tamarin's disjunction has no alternative: none of the checker's holds
      closeDisj T Γ (← pendingIn "an empty disjunction").1 s!"emptyDisj of {tid}"
    | other => bfail s!"eqSimp rule {other}"
  -- a snapshot of the store's disjunctions: the order of each, which a `rename` may change
  | "eqDisj" =>
    -- (`from`: each alternative's place in the last listing)
    let mut ctx := ctx
    for x in ← jarrK e "conj" do
      let tid ← jnat x "id"
      let ent ← ctx.needD tid "eqDisj"
      match x.getObjVal? "from", ent.ref with
      | .ok fr, .pending _ =>
        let alts ← (← jarr fr).mapM fun i => do
          let some i := (i.getNat?).toOption | bfail s!"eqDisj of {tid}: an alternative that its last listing does not have"
          let some o := ent.alts[i]? | bfail s!"eqDisj of {tid}: no alternative {i}"
          pure o
        ctx := ctx.setD { ent with alts }
      | _, _ => pure ()
    replay T ctx Γ brs
  -- the case's pending disjunctions that the conjunction of a source's case adds, by new ids
  | "disjImport" =>
    let mut ctx := ctx
    for p in ← jarrK e "ids" do
      match ← jarr p with
      | [a, b] =>
        let cid ← liftB (fromJson? a : Except String Nat)
        let tid ← liftB (fromJson? b : Except String Nat)
        let some ent := ctx.imported.find? (·.tid == cid)
          | bfail s!"disjImport: the case has no disjunction {cid} (it has {ctx.imported.map (·.tid)})"
        ctx := ctx.setD { ent with tid }
      | _ => bfail "malformed disjImport"
    replay T ctx Γ brs
  -- (the builder's mark of the end of the events of a source's application)
  | "appEnd" =>
    let some o := ctx.outer | bfail "the end of a source's application outside one"
    let some co := ctx.corrOut | bfail "the end of a source's application outside one"
    -- the case's variables under the names that the application's `inst` gives them
    let co := ctx.corr.appEnd co (← jarrK e "back")
    replay T { ctx with disjs := o, outer := none, imported := ctx.disjs, corr := co, corrOut := none } Γ brs
  -- a unification whose step the checker has made (the step before it)
  | "eqs" =>
    if jhas e "later" then bfail "a deferred unification (`later`) without a merge of nodes"
    -- (several unifiers are a fork's, whose event `fork` takes)
    let n := ((e.getObjValAs? (List Json) "unifiers").toOption.map (·.length)).getD 0
    if n != 1 || jhas e "dead" || jhas e "armDisj" then
      bfail s!"a unification with {n} unifiers that is no fork's: {e.compress.take 300}"
    skip
  -- events with no step of their own: a disjunction (`fdisj`) or a universal formula (`fall`)
  -- inserted into the system stays a formula, as in the checker's system; `subst`, `edges`
  -- and `chain` state what the step of the event before them gives the system; `step` marks
  -- where a proof step's log starts
  | "fall" =>
    match (e.getObjVal? "witness").toOption with
    | none | some .null => skip
    | some w =>
      -- `¬(s = t)` of two ordered instances of an injective fact at a strictly monotone
      -- position (`comparable`): the checker's `injNeq`, with the nodes in the order that
      -- gives Tamarin's orientation of the equation
      let c ← jstr w "case"
      if c != "comparable" then bfail s!"fall: injective facts, case {c}"
      let m ← decMonoW ec.rd w
      let [(ni, pi), (nj, pj)] := m.prems | bfail "fall: a witness without two premises"
      if !m.strict then bfail "fall: `comparable` at a position that is not strictly monotone"
      if m.width != 1 then
        note "fall:noStep:monoInPair"
        return ← skip
      let ac := acOf T
      let ng ← ec.ng ac (← jget e "f")
      let cands := [Step.injNeq ni pi nj pj m.arg m.dec, Step.injNeq nj pj ni pi m.arg m.dec]
      let ok := cands.filterMap tryOne
      let matchesTarget (Δ : System) := ec.ngD (ngOf ac [] (Δ.formulas.headD gfalse)) == ng
      match ok.find? (matchesTarget ·.2) |>.orElse (fun _ => ok.head?) with
      | some (st, Δ) => pure (.step st [← replay T ctx Δ brs])
      | none =>
        note "fall:stepFails:comparable"
        skip
  | "fdisj" | "subst" | "edges" | "chain" | "step" => skip
  | other => bfail s!"unsupported event {other}"

/-- **A split of Tamarin's equation store** (`split`): the checker splits its disjunction
    of Tamarin's over all its alternatives. The branches of an alternative of Tamarin's continue
    in the systems of the checker's alternative, named as Tamarin's substitution names it; a
    refuted alternative's systems (a `pruned` entry), and those of alternatives that Tamarin's
    store does not have, close. -/
partial def splitDisj (T : Theory) (ctx : Ctx) (Γ : System) (brs : List (List Json × Cont)) :
    BM BTree := do
  let some e0 := brs.head?.bind (·.1.head?) | bfail "split: empty log"
  let tid ← jnat e0 "id"
  let ent ← ctx.needD tid "split"
  let .pending d := ent.ref | bfail s!"split of Tamarin's disjunction {tid}, which the checker has applied"
  -- Several logs can continue the same selection. It makes one claim on the checker.
  let mut groups : List (Nat × Json × List (List Json × Cont)) := []
  for (log, c) in brs do
    let e :: rest := log | bfail "split: empty log"
    if (e.getObjValAs? Nat "id").toOption != some tid then bfail "split: the branches split different disjunctions"
    let k ← jnat e "k"
    if k >= ent.alts.length then bfail s!"split of {tid}: no alternative {k}"
    if (e.getObjValAs? Bool "dead").toOption == some true then continue
    let (rest, c) := (splitReplay? brs rest c).getD (rest, c)
    if groups.any (·.1 == k) then
      groups := groups.map fun g => if g.1 == k then (k, g.2.1, g.2.2 ++ [(rest, c)]) else g
    else groups := groups ++ [(k, e, [(rest, c)])]
  let live ← groups.mapM fun (k, e, items) => do
    let c := (← ctx.take Γ e).corr
    pure (ent.alts.getD k [], ← splitBindings c Γ e (items.head?.bind (·.1.head?)))
  let ctx' := match (e0.getObjValAs? Nat "armDisj").toOption with
    | some a => (ctx.dropD tid).setD { tid := a, ref := .applied }
    | none => ctx.dropD tid
  -- The following `singleton` names the new variables.
  selectAlts T Γ d s!"split of {tid}" live fun i m _ grouped Γ' => do
    let ctx' := { ctx' with regroupedKU := ctx'.regroupedKU || grouped }
    let some (_, _, items) := groups[i]? | bfail "split: no such selection"
    replay T (ctx'.comp m) Γ' items

/-- **The cases of a goal's step**: Tamarin's branches of each case, with the case's context
    and its name in the path (`what`). A case that the checker finds live forks on its
    systems; one that it finds dead must be one that Tamarin's store refutes (`deadCase`). -/
partial def goalCases (T : Theory) (Γ : System) (g : GoalStep)
    (cases : List (GCase × String × BM Ctx × List UBr))
    (same : List (Nat × Nat × List (Var × Var)) := []) : BM BTree := do
  -- A proof record may omit a destructor if another produces the same
  -- result with fewer premises. Keep premise indices stable and replay
  -- the recorded continuation on each additional rule independently.
  let mut cases := cases
  let extensions := (← read).extensions
  if !extensions.isEmpty then
    let rules := (← read).tabs.rs.toArray
    for (c, what, ctx, brs) in cases do
      let .rule rc _ := c | continue
      if rc.abs.isSome then continue
      for (nr, i) in (extensions.lookup rc.rule).getD [] do
        -- Another case can already cover this extension at a different index.
        if cases.any (fun c => c.1.rc?.any (fun r => decide (r.covers rules (i, rc.idx)))) then continue
        let extra := nr.vars.eraseDups.filter fun x => (rc.ren.lookup x).isNone
        let ren ← extra.mapM fun x => do pure (x, (⟨← freshName x.name, x.sort⟩ : Var))
        cases := cases ++ [(.rule { rc with rule := i, ren := rc.ren ++ ren } nr, what, ctx, brs)]
  -- (`same`: a case `j` of `cases` with one system that is the system of case `i`, which has
  -- one too, renamed: `Sub.same` at the place of case `i`'s system among the step's systems)
  -- Only sibling references require offsets before replay. Force each case
  -- once, whether its size or its branches are requested first.
  let pending := cases.map fun x => (x, Thunk.mk fun _ => g.run x.1)
  let counts := if same.isEmpty then [] else
    pending.map fun (_, result) => (result.get.map List.length).getD 0
  let mut live := []
  let mut subs : List Sub := []
  for (((c, what, ctx, brs), result), idx) in pending.zipIdx do
    match liveSys result.get with
    | some results =>
      if let some (_, i, ρ) := same.find? (·.1 == idx) then
        if results.length != 1 || counts[i]? != some 1 then
          bfail s!"{what}: Tamarin drops it as redundant to case {i} of the step, but the two have {results.length} and {counts[i]?} systems"
        subs := subs ++ [.same ((counts.take i).sum) ρ]
      else
        let ctx ← ctx
        subs := subs ++ (← fork T { ctx with path := what :: ctx.path } Γ results brs
          (g.goal c)).map (Sub.shift subs.length)
      live := live ++ [c]
    | none => deadCase what brs result.get.isSome
  -- Extra variants can have a live unifier even when the recorded
  -- instance is dead. Each needs its own checked contradiction.
  let b ← read
  let pairing := T.sig.bp && b.tabs.freshWF
  let extended := (← get).actionOrders.filterMap fun ((ref, ours), order) =>
    if ours.length > order.length then some ref else none
  if pairing || !extended.isEmpty then
    for (c, _, _, _) in cases do
      let .rule rc nr := c | continue
      unless nr.ref matches .proto _ do continue
      let added := extended.contains nr.ref
      if !added && !pairing then continue
      for (v,k) in b.tabs.rs.zipIdx do
        if v.ref != nr.ref || !(added || (pairing && freshRedundant v)) then continue
        if live.any (fun a => a.rc?.any (fun r => r.idx == rc.idx && r.members.contains k)) then continue
        let next := GCase.rule { rule := k, idx := rc.idx, node := rc.node, ren := autoRen v } v
        let some systems := liveSys (g.run next) | continue
        for (Δ, _) in systems do
          let some proof := (← closeAlt T Δ) <|> closeActions T b Δ
            | bfail s!"unlisted variant {k} of {v.rule.name} does not close"
          subs := subs ++ [.cert proof []]
        live := live ++ [next]
  stepOfM T Γ (g.step live) subs

/-- A branching point: the branches solve the pending goal in different ways. -/
partial def split (T : Theory) (ctx : Ctx) (Γ : System) (brs : List (List Json × Cont)) :
    BM BTree := do
  if brs.all (fun b => b.1.head?.map evName == some "split") then
    return ← splitDisj T ctx Γ brs
  -- heads that are no decision: say how two of them differ
  let heads : List Json := brs.filterMap (fun (b : List Json × Cont) => b.1.head?)
  if let some h0 := heads.head? then
    if !["node", "disjCase", "chainDirect", "actAtCase", "chainUnion", "eqs"].contains (evName h0) then
      let other : Option Json := heads.find? (fun h => h != h0)
      bfail (α := Unit) s!"no decision at a branching point: {evName h0}; two of the {brs.length} heads: {(h0.compress.take 1800)} ### {((other.map (fun (h : Json) => h.compress.take 1800)).getD "-")}"
  let used := ctx.corr.occupied Γ
  let parsed ← brs.mapM fun (log, n) => do
    let (d, deferred, rest) ← parseDecision T ctx.corr Γ used log
    -- the unification of a case is the `eqs` event right after its decision (`fork`)
    pure (d, UBr.at rest n deferred)
  -- Distinct reductions at the same position can share a destructor name
  -- (e.g. the two unblind rules). Distinguish their instantiated rules.
  let groups := groupBy (fun (p : Decision × UBr) =>
    let inst := match p.1 with
      | .node _ r _ _ _ e =>
        if r.row.isNone && r.kind.startsWith "destr:" then (e.getObjVal? "inst").toOption else none
      | _ => none
    (p.1.key, inst)) parsed
  let some (_, (d0, _) :: _) := groups.head? | bfail "no group"
  match d0 with
  | .disj _ =>
    let some ev := (brs.head?.bind (·.1.head?)) | bfail "no event"
    let c ← ctx.take Γ ev
    let g ← c.corr.formula (acOf T) Γ (← jget ev "f")
    let s := Step.disj g
    let Γs ← applyStep T Γ s
    let subs ← (List.range Γs.length).mapM fun k => do
      let some Γk := Γs[k]? | bfail "case index"
      let mine := parsed.filter (fun p => match p.1 with | .disj i => i == k + 1 | _ => false)
      if mine.isEmpty then bfail s!"disjunct {k + 1} of the checker's {Γs.length} has no branch in Tamarin's record"
      else replay T ctx Γk (mine.map fun p => (p.2.log, p.2.cont))
    pure (.step s subs)
  | d0 =>
    -- (the branches of one group share their `node` event: their logs are equal up to the fork)
    let nodeOf (d : Decision) : Json := match d with
      | Decision.node _ _ _ _ _ ev => Json.arr #[(ev.getObjVal? "id").toOption.getD Json.null,
          (ev.getObjVal? "inst").toOption.getD Json.null]
      | _ => Json.null
    for (_, items) in groups do
      if let (d0, _) :: rest := items then
        if rest.any (nodeOf ·.1 != nodeOf d0) then
          bfail s!"branches of one case with different node events: {(nodeOf d0).compress.take 600}"
    -- (a chain through a multiset union: its `chainUnion` cases say so)
    let uev : Option Json := parsed.findSome? fun p => match p.1 with
      | .union _ ev => some ev
      | _ => none
    let g ← match uev, ctx.goal with
      | some ev, some (goal, gc) => do unionGoalStep T Γ (goal, gc) (← ctx.corr.take Γ ev) ev
      | _, _ => match d0, ctx.goal with
        | .node "prem" _ _ _ (some p) _, _ => do
          premGoal T ctx.rootPrem Γ p.1 p.2
        | .node "act" .., some goal | .actAt _, some goal | .chainDirect, some goal
        | .node "chainExt" .., some goal => goalStepOf T ctx Γ goal
        | .node other .., _ => bfail s!"unsupported decision {other}"
        | _, _ => bfail "a case without its goal's solveGoal"
    let cases ← groups.mapM fun (_, items) => do
      let brs := items.map (·.2)
      match items.head? with
      | some (.node kind r id idx _ ev, _) =>
        let (c, mk) ← ruleCase T ctx used r idx id ev
        let c ← match c with
          | .rule rc nr => do
            if kind == "act" then
              pure (GCase.rule { rc with idx := ← actionIndex nr.ref nr.rule.actions idx } nr)
            else pure c
          | _ => pure c
        pure (c, s!"{kind}:{r.name}/{idx}/{id}({items.length})", mk, brs)
      | some (.actAt ai, _) =>
        let some (goal, gc) := ctx.goal | bfail "actAt: no action goal"
        let i ← gc.node (← jget goal "at")
        let some n := Γ.nodes.find? (·.id == i) | bfail "actAt: missing node"
        let ai ← actionIndex n.ref n.actions ai
        pure (.act ai, s!"actAt:{ai}({items.length})", pure ctx, brs)
      | some (.chainDirect, _) => pure (.direct, s!"chainDirect({items.length})", pure ctx, brs)
      | some (.union k ev, _) =>
        let ce ← ctx.corr.take Γ ev
        pure (.union k, s!"chainUnion:{k}({items.length})", pure { ctx with corr := ce }, brs)
      | _ => bfail "mixed decisions"
    -- (the checker's chain step has the direct edge first; a union chain's components follow
    -- in Tamarin's order, each with its cases)
    let (direct, other) := cases.partition (·.1 matches .direct)
    if let some ev := uev then
      let n := (← jarrK ev "args").length
      let ks := other.filterMap fun c => match c.1 with | .union k => some k | _ => none
      if ks.length != other.length || (ks.mergeSort (· ≤ ·)) != List.range n then
        bfail s!"union chain: the cases {ks} are not one per component of {n}"
      let other := other.mergeSort fun a b => match a.1, b.1 with
        | .union i, .union j => i ≤ j
        | _, _ => true
      let all := direct ++ other
      -- a component whose branches Tamarin all drops as `redundant` to branches of another
      -- component (the cases of two variable components, equal up to exchanging them): its
      -- case is the other's renamed (`sameAs`), with Tamarin's renaming at the first
      let mut same : List (Nat × Nat × List (Var × Var)) := []
      for ((cj, what, mk, brs), j) in all.zipIdx do
        if !(cj matches .union _) || brs.isEmpty || !brs.all (·.cont matches .pruned "redundant" _) then continue
        let entries := brs.filterMap fun b => match b.cont with | .pruned _ x => some x | _ => none
        let kept (x : Json) (b : UBr) := b.cont.keptBy x b.log
        let targets := entries.map fun x => (all.zipIdx.find? fun ((_, _, _, bs), i) => i != j && bs.any (kept x)).map (·.2)
        let some (some i) := targets.head? | continue
        if !targets.all (· == some i) then continue
        let some x := entries.head? | continue
        let ce := (← mk).corr
        let ren ← decRenaming ((x.getObjVal? "renaming").toOption.getD (.arr #[]))
        let ρ ← ren.mapM fun (a, b) => do
          let .t (.var va) ← ce.img what a | bfail s!"{what}: the redundant case's renaming names {a.compress}, no variable of the checker's"
          let .t (.var vb) ← ce.img what b | bfail s!"{what}: the redundant case's renaming names {b.compress}, no variable of the checker's"
          pure (va, vb)
        note "unionRedundant"
        same := same ++ [(j, i, ρ.filter fun (a, b) => a != b)]
      return ← goalCases T Γ g all same
    goalCases T Γ g (direct ++ other)

/-- **A source applied to a goal** (`Step.source`). The branches start with the `source`
    events of the application, one for each case of the source that fits the goal and each
    of its unifiers. A case of the table gets the names that Tamarin's renaming of the case
    gives (the first event of `app`), the goal's node for the node of its interface, and the
    builder's names for the variables that Tamarin's record does not have; its systems are
    the unifiers of the case's goal with the actual goal, which `fork` matches with the
    branches by the unification event of `app`. The rest of `app`, Tamarin's renaming of the
    refined case (`inst`) and the events after the `source` event follow in each. A case
    without a branch has no unifier, or Tamarin's record of the application that does not fit
    the goal closes its systems. -/
partial def applySrc (T : Theory) (ctx : Ctx) (Γ : System) (srcId : Nat) (goal : Json)
    (brs : List (List Json × Cont)) : BM BTree := do
  let benv ← read
  for (l, _) in brs do
    match l.head? with
    | some e =>
      if evName e != "source" || (e.getObjValAs? Nat "srcId").toOption != some srcId
          || (e.getObjVal? "goal").toOption != some goal then
        bfail "the branches of a step apply different sources, or one of them applies none"
    | none => bfail "a branch ends where the others apply a source"
  let (fa, ia, v) ← match evName goal with
    | "action" => do pure (← goalAction T Γ ctx.corr.rd goal, ← ctx.corr.node (← jget goal "at"), 0)
    | "premise" => do
      let p ← ctx.corr.pos (← jget goal "p")
      let some f := premAt ctx.rootPrem Γ p.1 p.2 | bfail s!"the system has no premise {p.2} of {p.1}"
      pure (f, p.1, p.2)
    | other => bfail s!"a source applied to a goal {other}"
  let some ent := ctx.tab.find? (fun x => x.id == srcId)
    | bfail s!"source {srcId} is not in the table"
  let some μ := matchFactsS [] [ent.src.fact] [fa]
    | bfail s!"the goal of source {srcId} does not match the goal {reprStr fa}"
  let μ := μ.reverse
  -- Every case starts from the same system. Collect its forbidden names
  -- once, and only when a case needs a fresh name from the record.
  let vm := Std.HashSet.ofList Γ.varsM
  let vt := Std.HashSet.ofList Γ.varsT
  let used := Thunk.mk fun _ => usedNames Γ vm.toList vt.toList
  -- The proof node identifies dropped applications in `prunedOther`. In a source
  -- derivation the source and case alone cannot identify which application failed.
  let appEntries (ks : List Nat) : BM (List Json) := do
    let es := (ctx.nodePruned.getD ctx.applyPruned).filter fun x =>
      (x.getObjValAs? Nat "srcId").toOption == some srcId &&
      ((x.getObjValAs? Nat "caseId").toOption.map ks.contains).getD false
    if ctx.nodePruned.isNone && !es.isEmpty then
      bfail s!"{es.length} dropped cases of source {srcId} in a source derivation do not identify the application"
    pure es
  -- Case naming avoids the system's names. Reading a source event also
  -- avoids the names in the starting correspondence.
  let occupied := ctx.corr.occupied Γ used
  let instOf (e : Json) : BM (List (Json × Json) × List (Json × Img)) := do
    let c ← ctx.corr.take Γ e occupied
    let pairs ← decRenaming (← jget e "inst")
    pure (pairs, ← pairs.mapM fun (a, b) => do pure (a, ← c.rd b))
  -- the unifier of an application (`k` of its first `eqs` event)
  let unifierOf (app : List Json) : Option Nat :=
    (app.find? (evName · == "eqs")).bind fun q => (q.getObjValAs? Nat "k").toOption
  let mut rens : List CaseNames := []
  let mut subs : List Sub := []
  for (p, leaf) in ent.src.cases.zip ent.leaves do
    let Δ := p.1
    let ks := leaf.cases
    let mine := brs.filter fun b => match b.1.head?.bind (fun e => (e.getObjValAs? Nat "caseId").toOption) with
      | some k => ks.contains k
      | none => false
    -- Replay unifiers dropped as redundant as branches of the application.
    let entries ← appEntries ks
    -- Tamarin may drop every unifier of one case in favor of another.
    -- With no renaming at refineEnd, replay the kept continuation after
    -- the dropped case's own application. Each system still needs its proof.
    let resumeDropped (x : Json) : Option (List Json × Cont) := do
      guard ((x.getObjValAs? String "why").toOption == some "redundant" &&
        (x.getObjValAs? String "compared").toOption == some "refineEnd" &&
        (x.getObjValAs? (List Json) "renaming").toOption == some [])
      let k ← (x.getObjValAs? Nat "caseId").toOption
      let keep ← (x.getObjValAs? Nat "keep").toOption
      let app ← (x.getObjValAs? (List Json) "log").toOption
      let (e :: tail, c) ← brs.find? (fun b =>
        (b.1.head?.bind fun e => (e.getObjValAs? Nat "refinedIdx").toOption) == some keep) | none
      return ((e.setObjVal! "caseId" (toJson k) |>.setObjVal! "app" (toJson app)) :: tail, c)
    let mine := if mine.isEmpty then (entries.mapM resumeDropped).getD mine else mine
    let mine : List (List Json × Cont) := match mine.head?.bind (·.1.head?) with
      | none => mine
      | some e0 =>
        let live := mine.filterMap fun b => (b.1.head?.bind (fun e => (e.getObjValAs? (List Json) "app").toOption)).bind unifierOf
        let red := (entries.filter fun x => (x.getObjValAs? String "why").toOption == some "redundant").filterMap fun x =>
          let log := (x.getObjValAs? (List Json) "log").toOption.getD []
          match unifierOf log with
          | some k => if live.contains k then none else some (k, x, log)
          | none => none
        let red := red.foldl (fun acc r => if acc.any (·.1 == r.1) then acc else acc ++ [r]) []
        mine ++ red.map fun (_, x, log) =>
          ([Json.mkObj [("ev", toJson "source"), ("srcId", toJson srcId), ("caseId", e0.getObjVal? "caseId" |>.toOption.getD .null),
            ("goal", goal), ("app", .arr log.toArray), ("inst", Json.arr #[])]],
           Cont.ofPruned (x.setObjVal! "log" .null))
    let off := (← get).next
    modify fun s => { s with next := off + (Δ.disjs.foldl (fun n D => max n (D.id + 1)) 0) }
    -- the events of the application name the case's disjunctions, which are the case's
    -- system's with the numbers of the application (`off`)
    let caseDisjs := leaf.disjs.map fun x => match x.ref with
      | .pending i => { x with ref := .pending (i + off) }
      | .applied => x
    match mine.head?.bind (·.1.head?) with
    | none =>
      -- no branch: the case is named by Tamarin's record of its application that does not
      -- fit (the first entry), whose events are in the names of its renaming `R`
      let entry ← entries.head?.mapM decPruned
      let elog := (entry.map (·.2)).getD []
      let R ← match elog.find? (evName · == "rename") with
        | some rn => decRenaming (← jget rn "map")
        | none => pure []
      let (pM, pT, mTail) ← caseNaming used leaf ia R []
      let r : CaseNames := { vars := pM.filter (fun p => p.1 != p.2), nodes := pT.filter (fun p => p.1 != p.2), off := off }
      rens := rens ++ [r]
      match applyCaseWith recordBindings benv.U Γ vm vt fa ia ent.src.kind v p r with
      | none => bfail s!"case {ks} of source {srcId} does not apply to the goal"
      | some results =>
        -- A retained case has no logged continuation. Every
        -- unifier of its application must close in this system.
        if ks.isEmpty && !T.sig.bp then
          for (g, _) in results do
            let some tree := closeRetained T benv g
              | bfail s!"source {srcId}: could not close an additional source case"
            subs := subs ++ [Sub.cert tree []]
        else if ks.isEmpty && T.sig.bp then
          for (g, _) in results do
            let some tree ← closeRetainedPair T ctx g
              | do
                -- A peer proof starts at Γ and replaces this entire source application.
                if let some proof ← closePeerPower T ctx Γ fa then return proof
                bfail s!"source {srcId}: could not refute a retained pairing case at {fa.args.map termStr}"
            subs := subs ++ [Sub.cert tree []]
        else if !results.isEmpty then
          let some (x, _) := entry
            | bfail s!"case {ks} of source {srcId} fits the goal for the checker, and Tamarin's record has neither a branch for it nor an entry of the application that does not fit"
          let c := Cont.ofPruned x
          if c matches .pruned "redundant" _ then
            bfail s!"case {ks} of source {srcId}: every unifier of its application is dropped as redundant"
          let tail := match elog.findIdx? (evName · == "rename") with
            | some i => elog.drop (i + 1)
            | none => elog
          -- (the entry's events are the application's: they name the case's disjunctions)
          let pctx : Ctx := { ctx with path := s!"source:{srcId}/{ks}(0)" :: ctx.path, disjs := caseDisjs,
                                       outer := some ctx.disjs, corrOut := some ctx.corr }
          for (Γ', τ) in results do
            subs := subs ++ [Sub.cert (← replay T { pctx with corr := (ctx.corr.declare mTail).comp τ } Γ' [(tail, c)]) []]
    | some e0 =>
      let some k0 := (e0.getObjValAs? Nat "caseId").toOption | bfail "a source event without its case"
      if mine.any (fun b => (b.1.head?.bind (fun e => (e.getObjValAs? Nat "caseId").toOption)) != some k0) then
        bfail s!"the cases {ks} of source {srcId} are one system of the checker's and several of them fit the goal"
      let app0 := dropEliminated (← jarrK e0 "app")
      let some rn := app0.find? (evName · == "rename") | bfail "an application without its renaming"
      let R ← decRenaming (← jget rn "map")
      let first ← instOf e0
      let (pM, pT, mTail) ← caseNaming used leaf ia R first.2
      let r : CaseNames := { vars := pM.filter (fun p => p.1 != p.2), nodes := pT.filter (fun p => p.1 != p.2), off := off }
      rens := rens ++ [r]
      let some results := applyCaseWith recordBindings benv.U Γ vm vt fa ia ent.src.kind v p r
        | bfail s!"case {k0} of source {srcId} does not apply to the goal (names {r.vars.map (fun p => (p.1.name, p.2.name))}, nodes {r.nodes.map (fun p => (p.1.name, p.2.name))}; the system's {Γ.varsM.eraseDups.map (·.name)} {Γ.varsT.eraseDups.map (·.name)})"
      let mut its : List UBr := []
      for (l, c) in mine, i in [:mine.length] do
        match l with
        | e :: rest =>
          let app ← if i == 0 then pure app0 else pure (dropEliminated (← jarrK e "app"))
          let tail := (app.dropWhile (evName · != "rename")).drop 1
          -- the variables of `inst` have their names of `inst` at once (the names between
          -- Tamarin's two renamings are not names of the system); the events of the
          -- application announce the others (`new`)
          let (instR, instB) ← if i == 0 then pure first else instOf e
          -- the events after it are in the names of the branch's `inst` (those of the first
          -- branch are the case's): a name that is not the case's stands for what the case
          -- has
          let back ← jget e "inst"
          let key (b : Json) : String := (varKeyJ b).getD ""
          let mNew : List (String × Img) ← instB.filterMapM fun (b, f) => do
            if (mTail.lookup (key b)).isSome then return none
            -- The final name can still belong to a variable of the source
            -- before unification. Keep the new variable distinct until appEnd
            -- so the unifier of the earlier variable cannot capture it.
            if let .t (.var v) := f then
              if mTail.any (fun p => p.2 == f) then
                return some (key b, .t (.var ⟨← freshName v.name, v.sort⟩))
            return some (key b, f)
          -- (and the images of `inst`, under the names that the source event gives them)
          let mImg : List (String × Img) ← (instR.zip instB).filterMapM fun ((_, f), (_, f')) => do
            if (mTail.lookup (key f)).isNone && (mNew.lookup (key f)).isNone then pure (some (key f, f')) else pure none
          let b := UBr.at tail c
          let appEnd := Json.mkObj [("ev", toJson "appEnd"),
            ("refinedIdx", (e.getObjVal? "refinedIdx").toOption.getD .null), ("back", back)]
          its := its ++ [{ b with decl := some (mTail ++ mNew ++ mImg), post := b.post ++ appEnd :: rest }]
        | [] => pure ()
      let tag := s!"source:{srcId}/{k0}({mine.length})"
      let actx : Ctx := { ctx with path := tag :: ctx.path, disjs := caseDisjs, outer := some ctx.disjs }
      let actx := { actx with corrOut := some ctx.corr }
      subs := subs ++ (← fork T actx Γ results its (some fa)).map (Sub.shift subs.length)
  let a : SrcApp := { src := ent.idx, fact := fa, node := ia, prem := v, μ := μ, rens := rens }
  -- Each case has already been checked by `applyCaseWith` above. Check the
  -- goal here, leaving the independent replay of all cases to the checker.
  if !(a.fits T Γ ent.src) then
    bfail s!"the checker's source step does not apply: source {srcId}, goal {reprStr fa} at {ia}"
  stepOfM T Γ (.source a) subs (ctx.tab.map (·.src))

/-- A proof node: its method on the current system. -/
partial def buildNode (T : Theory) (ctx : Ctx) (Γ : System) (n : TNode) : BM BTree := do
  if let some sys := n.system then snapCheck T ctx Γ sys
  if Γ.disjs.isEmpty && n.goal.any (evName · == "disj") then
    if let .ok (some tree, s) := predecessorSources T ctx Γ (← read) (← get) then
      set s
      return tree
  if let some srcId := n.srcId then
    if Γ.disjs.isEmpty && (n.cases matches _ :: _ :: _) then
      -- A failed attempt must leave the name supply untouched.
      if let .ok (some tree, s) := closeEarlierSource T ctx Γ srcId (← read) (← get) then
        set s
        return tree
      if let .ok (some tree, s) := closeJointSources T ctx Γ (some srcId) (← read) (← get) then
        set s
        return tree
  let ctx := { ctx with goal := none, stale := n.stale, siblings := n.cases.map (·.2),
                        path := (if n.name.isEmpty then ctx.path else s!"«{n.name}»" :: ctx.path),
                        nodePruned := some (n.prunedOther.filterMap (ctx.applyPruned[·]?)) }
  if n.cases.isEmpty then
    let prunedBrs := n.pruned.map (fun (x, l) => (l, Cont.ofPruned x))
    -- Tamarin pruned every case: its record of them
    if !n.pruned.isEmpty then return ← replay T ctx Γ prunedBrs
    match n.goal with
    | some goal =>
      -- no case of the source fits the goal
      if let some srcId := n.srcId then return ← applySrc T ctx Γ srcId goal []
      -- a solve step without cases: every candidate is dead
      goalCases T Γ (← goalStepOf T ctx Γ (goal, ctx.corr)) []
    | none => bfail s!"proof node without cases: {n.method}"
  else
    let brs := n.cases.map (fun (_, c) => (c.log, Cont.node c)) ++
      n.pruned.map (fun (x, l) => (l, Cont.ofPruned x))
    if let some goal := n.goal then
      if evName goal == "subterm" then
        let s ← decTermW ctx.corr.rd (← jget goal "small")
        let t ← decTermW ctx.corr.rd (← jget goal "big")
        if jhas goal "arguments" then
          let xs ← (← jarrK goal "arguments").mapM (decTermW ctx.corr.rd)
          let some children := partSplitStep T s t xs Γ
            | bfail "subterm split must cover every argument of a normal free application"
          let trees ← children.zipIdx.mapM fun (Δ, k) => do
            let label := s!"SubtermSplit{k+1}"
            let some (_, child) := n.cases.find? (·.1 == label)
              | bfail s!"missing proof for {label}"
            replay T ctx Δ [(child.log, Cont.node child)]
          return .step (.base (.partSplit s t xs)) trees
        -- The solver splits the residual comparison after cancelling
        -- common summands. The checker proves that comparison anew.
        let f := BuiltinConstant.natPlus
        let a := Term.flatN f eqvDepth s
        let b := Term.flatN f eqvDepth t
        let s := (foldT f (b.foldl List.erase a)).getD s
        let t := (foldT f (a.foldl List.erase b)).getD t
        let x : Var := ⟨← freshName "small", .nat⟩
        let d : Var := ⟨← freshName "difference", .nat⟩
        let some [Δ] := natSplitStep T s t x d Γ
          | bfail "subterm split requires a known comparison with a normal natural number"
        return .step (.base (.natSplit s t x d)) [← replay T ctx Δ brs]
    replay T ctx Γ brs

end

/-- **The derivation of a source**: its certificate and its entry of the table. The logs of
    the cases and of the branches that the precomputation dropped are replayed on the system
    of the source's goal (`SrcCert.roots`; for a premise goal, the premise of Tamarin's goal,
    whose index the derivation does not depend on); each case ends in an open leaf. -/
def buildSource (T : Theory) (extra : List GF) (tab : List SrcEntry)
    (sj : Json) : BM (SrcCert × SrcEntry) := do
  let benv ← read
  let C := benv.tabs
  let id ← jnat sj "id"
  let goal ← jget sj "goal"
  let isAct := evName goal == "action"
  let fact ← decFact (← jget goal "fact") isAct
  -- (the goal's node, and for a premise goal the index of the premise in the logs)
  let (tp, v) ← (do
    if isAct then pure (← decNode (← jget goal "at"), 0)
    else decPos (← jget goal "p"))
  let kind : GKind := if isAct then .act else .prem
  let cases ← (← jarrK sj "cases").mapM fun c => do
    pure (← jnat c "id", dropEliminated (← jarrK c "log"), (c.getObjVal? "system").toOption)
  let (applyPruned, own) := (← jarrK sj "pruned").partition (jhas · "caseId")
  let pruned ← own.mapM decPruned
  let brs : List (List Json × Cont) :=
    cases.map (fun (k, log, sys) => (log, Cont.caseEnd k sys)) ++
    pruned.map (fun (x, l) => (l, Cont.ofPruned x))
  let Γ0 : System :=
    { formulas := (if isAct then [GF.ato (.action fact tp)] else []) ++ extra, iface := ⟨fact.args, [tp]⟩ }
  -- (the correspondence at the root: the goal's variables, which are Tamarin's)
  let goalVars := dedupVarsJ (varsJson goal)
  let m ← goalVars.foldlM (fun m x => match varKeyJ x with
    | some k => do pure (m.insert k (← imgOfVar x))
    | none => pure m) {}
  let ctx : Ctx := { tab := tab, rootPrem := if isAct then none else some (tp, v, fact),
                     rootAction := if isAct then some fact else none,
                     path := [s!"source {id}"], applyPruned, corr := { m } }
  let (rcs, trees) ← (do
    if brs.isEmpty then
      -- a source without cases: every case of its goal closes
      pure ([], [])
    else
      -- (the derivation starts from the cases of the goal, `SrcCert.roots`)
      match ← replay T ctx Γ0 brs with
      | .step (.base (.premise _ _ cs)) subs => if isAct then bfail s!"source {id}: an action goal with the cases of a premise" else pure (cs, subs)
      | .step (.base (.action _ _ cs)) subs => if isAct then pure (cs, subs) else bfail s!"source {id}: a premise goal with the cases of an action"
      | _ => bfail s!"source {id}: the derivation does not start with the cases of its goal")
  let groups := trees.map BTree.leaves
  let leaves := groups.flatten
  if T.sig.bp then
    for leaf in leaves do
      if leaf.cases.isEmpty then note "pairing:retained"
  let some trees := trees.mapM BTree.open
    | bfail "a source's derivation has a step of the step case of an induction"
  let d : SrcCert := { kind := kind, fact := fact, tp := tp, cases := rcs, trees := trees }
  -- Each root supplies the conclusion index for all leaves of that tree.
  -- Use the systems replay just reached instead of running every step twice.
  let some roots := d.roots benv.U T C extra | bfail s!"source {id}: invalid root cases"
  if roots.length != groups.length then
    bfail s!"source {id}: {roots.length} systems of the goal, {groups.length} trees"
  let cases := (groups.zip roots).flatMap fun (ls, _, k) => ls.map (·.system, k)
  let s : Source := ⟨kind, fact, tp, cases⟩
  if leaves.any (·.cut) then
    let pairs := s.cases.zip leaves
    let kept := {s with cases := (pairs.filter fun p => !p.2.cut).map Prod.fst}
    let cuts ← pairs.zipIdx.filterMapM fun ((p,l),k) =>
      if l.cut then some <$> cutEarlierSource T kept p.1 k else pure none
    let some refined := s.refine benv.U T C cuts | bfail s!"source {id}: invalid induction"
    return ({ d with cuts }, { id, idx := tab.length, src := refined, leaves := leaves.filter (!·.cut) })
  pure (d, { id := id, idx := tab.length, src := s, leaves := leaves })

/-! ## The sources a build makes, shared by lemmas -/

/-- The sources built so far for the formulas `extra` (`buildSource`), in the order they were
    built, each after those that its derivation applies: their certificates and table entries
    (the place of each in this order is its index, `SrcEntry.idx`, which the steps that apply it
    name), the sources each applies (Tamarin's numbers), the place of each source by number,
    those whose build failed, and the builder's counter after these builds. -/
structure SrcCache where
  ds : Array SrcCert := #[]
  ents : Array SrcEntry := #[]
  refs : Array (List Nat) := #[]
  pos : Std.HashMap Nat Nat := {}
  failed : Std.HashMap Nat String := {}
  next : Nat := 0
  /-- Nodes imported from a cached source can still be named by action position. -/
  actionOrders : List ((RuleRef × List String) × List Nat) := []

/-- Build the source number `id` into the cache, after the sources its derivation applies
    (`get` reads a source; `path`: those whose build waits for this one). The error, if the
    source or one it applies does not build (remembered, `failed`). -/
partial def SrcCache.ensure (T : Theory) (extra : List GF) (get : Nat → Except String Json)
    (path : List Nat) (c : SrcCache) (id : Nat) : BM (SrcCache × Option String) := do
  if c.pos.contains id then return (c, none)
  if let some e := c.failed[id]? then return (c, some e)
  let fail (c : SrcCache) (e : String) : BM (SrcCache × Option String) :=
    pure ({ c with failed := c.failed.insert id e }, some e)
  if path.contains id then return ← fail c "the sources refer to each other in a cycle"
  let sj ← match get id with
    | .ok sj => pure sj
    | .error e => return ← fail c e
  let refs := srcRefsOf sj
  let mut c := c
  for r in refs do
    let (c', err) ← c.ensure T extra get (id :: path) r
    c := c'
    if let some e := err then return ← fail c e
  let tab := c.ents.toList
  modify fun s => { s with extraRefs := [] }
  match ← tryCatch (Except.ok <$> buildSource T extra tab sj) (fun e => pure (.error e)) with
  | .ok (d, ent) =>
    let refs := (refs ++ (← getThe BState).extraRefs).eraseDups
    -- A previously unavailable source can now discharge an earlier goal.
    pure ({ c with ds := c.ds.push d, ents := c.ents.push ent, refs := c.refs.push refs,
                   pos := c.pos.insert id c.ents.size, failed := {} }, none)
  | .error e => fail c e

/-- A step with the sources it applies renumbered (`f`: an index of the cache's table to one of
    a lemma's). -/
partial def remapSrc (f : Nat → Nat) : Step → Step
  | .source a => .source { a with src := f a.src }
  | .sameAs s refs => .sameAs (remapSrc f s) refs
  | s => s

partial def remapTree (f : Nat → Nat) : CertTree Step Unit → CertTree Step Unit
  | .step s cs => .step (remapSrc f s) (cs.map (remapTree f))
  | .leaf u => .leaf u

/-- Select the sources needed by this proof in cache order. Replay uses dense local
    indices. Keep their cache positions so we can choose the certificate table after replay. -/
def SrcCache.tableFor (c : SrcCache) (roots : List Nat) : Except String (List SrcEntry × Array Nat) := do
  unless c.ds.size == c.ents.size && c.refs.size == c.ents.size do
    throw "inconsistent source cache"
  let mut seen : Std.HashSet Nat := {}
  -- Process one dependency level per round. Several sources can use the
  -- same earlier sources, so counting individual visits can exhaust the
  -- bound before all dependencies have been reached.
  let mut todo := roots
  for _ in [0:c.ents.size + 1] do
    if todo.isEmpty then break
    let level := todo
    todo := []
    for id in level do
      let some p := c.pos[id]? | throw s!"source {id} is not built"
      unless c.ents[p]?.map (·.id) == some id do throw s!"inconsistent cache position for source {id}"
      if !seen.contains p then
        seen := seen.insert p
        todo := (c.refs[p]?.getD []) ++ todo
  unless todo.isEmpty do throw "inconsistent source cache"
  let ps := (seen.toList.mergeSort (· ≤ ·)).toArray
  let tab := ps.toList.zipIdx.filterMap fun (p, i) => c.ents[p]?.map fun e => { e with idx := i }
  pure (tab, ps)

/-- Fuel shared by the builder and generated proofs for conversion to guarded form. -/
def formulaFuel : Nat := 100

/-- The inducted formula of `checkSI` (Tamarin's `gf2`): the negated lemma `g` and the
    restrictions that are no safety formulas (`splitRestrictions`). -/
def inducted (T : Theory) (n : Nat) (g : GF) : GF :=
  match (T.restrictions.map (convert n false)).mapM id with
  | some rs => gconj (g :: (splitRestrictions rs).2)
  | none => gconj [g]

/-- **The root of a proof by induction** (`checkSI`): its two cases' `induction` events are the
    checker's. Tamarin's split of the restrictions (the header's `restrictions`, `safety`) is
    the checker's (`splitRestrictions`), its safety restrictions pinned; the inducted
    formula `neg` is `g2` (`inducted`: the negated lemma `g` and the other restrictions); in
    `empty_trace`, `f` is false and so is `emptySat g2`; in `non_empty_trace`, `ih` is
    `toIH ℓ g2` and `f` the step case's formula `gconj [g2, toIH ℓ g2]` (`stepSystem`), Tamarin's
    `last(t)` being `t = ℓ`. The proof of `non_empty_trace`, which the step case's certificate
    follows (the branch of its log: a proof node, or an entry that Tamarin pruned). -/
def inductionRoot (T : Theory) (j proof : Json) (g : GF) : BM (List Json × Cont) := do
  let ac := acOf T
  let names (rs : List Json) : String := ", ".intercalate (rs.map fun r => (r.getObjValAs? String "name").toOption.getD "?")
  let rs ← jarrK j "restrictions"
  if rs.length != T.restrictions.length then
    bfail s!"induction: Tamarin's {rs.length} restrictions are not the theory's {T.restrictions.length}"
  -- The reader puts rules' embedded restrictions before the explicit restrictions
  -- (ReadTheory); Tamarin interleaves the two in source order.
  let (embedded, ordinary) := rs.partition fun h =>
    let name := (h.getObjValAs? String "name").toOption.getD ""
    T.rules.any fun r => embeddedAction r.name name && r.actions.any (·.name == name)
  let rs := embedded ++ ordinary
  -- Tamarin's split (`formulaToSystem`): the checker's (`splitRestrictions`) must agree
  let mut es : List GF := []
  for (r, ρ) in rs.zip T.restrictions do
    let some e := convert formulaFuel false ρ | bfail s!"induction: the restriction {names [r]} is not guarded"
    let theirs := (r.getObjValAs? Bool "safety").toOption == some true
    if theirs != (e.closedT && e.safety) then
      bfail s!"induction: the restriction {names [r]} is {if theirs then "" else "not "}a safety formula for Tamarin, but {if theirs then "not " else ""}for the checker"
    if theirs && !e.pinned then bfail s!"induction: the safety restriction {names [r]} is not pinned"
    if !theirs && !(e.closedT && e.closedM) then bfail s!"induction: the restriction {names [r]} is not closed"
    es := es ++ [e]
  let g2 := gconj (g :: (splitRestrictions es).2)
  if g2 != inducted T formulaFuel g then bfail "induction: the inducted formula is not checkSI's"
  if !g2.closedT then bfail "induction: the inducted formula is not closed"
  if !g2.pinned then bfail "induction: the inducted formula (the negated lemma and the restrictions that are no safety formulas) is not pinned"
  if !g2.notBinds lastVar then bfail s!"induction: the inducted formula binds {lastVar}"
  let ih := toIH lastVar g2
  let c : Corr := { m := ({} : Std.HashMap String Img).insert lastKey (.n lastVar) }
  let cases ← jarrK proof "cases"
  let pruned ← jarrK proof "pruned"
  let indEv (log : List Json) : Option Json := log.find? (evName · == "induction")
  -- a case: a proof node, or a branch that Tamarin pruned (its entry, whose log ends the case)
  let caseOf (name : String) : BM (Json × Bool × Json) := do
    let (x, node) ← match cases.find? (fun x => (x.getObjValAs? String "name").toOption == some name) with
      | some x => pure (← jget x "proof", true)
      | none =>
        match pruned.find? (fun x => match (x.getObjValAs? (List Json) "log").toOption.bind indEv with
            | some ev => (ev.getObjValAs? String "case").toOption == some name
            | none => false) with
        | some x => pure (x, false)
        | none => bfail s!"induction: no case {name}"
    let some ev := indEv (← jarrK x "log")
      | bfail s!"induction: the case {name} has no `induction` event"
    let theirs ← c.ng ac (← jget ev "neg")
    if theirs != ngOf ac [] g2 then
      bfail s!"induction: Tamarin's `neg` of {name} is not the checker's: {(reprStr theirs).take 1500} vs {(reprStr (ngOf ac [] g2)).take 1500}"
    pure (x, node, ev)
  let (_, _, ev0) ← caseOf "empty_trace"
  if (← c.ng ac (← jget ev0 "f")) != .disj [] then
    bfail "induction: Tamarin's empty trace satisfies the negated lemma"
  if emptySat g2 != some false then
    bfail s!"induction: the checker's `emptySat` of the negated lemma is {emptySat g2}, Tamarin's is false"
  let (p, node, ev) ← caseOf "non_empty_trace"
  for (field, mine) in [("ih", ih), ("f", gconj [g2, ih])] do
    let theirs ← c.ng ac (← jget ev field)
    if theirs != ngOf ac [] mine then
      bfail s!"induction: Tamarin's `{field}` of non_empty_trace is not the checker's: {(reprStr theirs).take 1500} vs {(reprStr (ngOf ac [] mine)).take 1500}"
  if node then
    let root ← decTNode p
    pure (root.log, .node root)
  else
    let (w, l) ← decPruned p
    pure (l, Cont.ofPruned w)

/-- A certificate of steps as one of the induction's step case (`LStep.base`). -/
def certToL : Cert → LCert
  | .step s cs => .step (.base s) (cs.attach.map fun ⟨c, _⟩ => certToL c)
  | .leaf c => nomatch c

/-- The guarded form of the lemma (its negation is the initial system's formula), after the
    checks of the lemma and of the formulas `extra`. -/
def lemmaGF (L : Lemma) (extra : List GF) : Except String GF := do
  let g ← match convert formulaFuel true L.formula with
    | some g => pure g
    | none => throw "the lemma is not guarded"
  -- Tamarin's `KU` (also written `!KU`) is the checker's non-persistent action, in the export
  -- (`decFactW`) as in the reader (`parseFact`). A persistent `KU` in the lemma or a
  -- reused lemma would match none of the export's `KU` atoms and fail only deep in the proof.
  let persKU (φ : Formula) : Bool := φ.actions.any (fun fa => fa.name == "KU" && fa.persistent)
  if persKU L.formula || extra.any (persKU ·.toFormula) then
    throw ("a formula of the lemma or of a reused lemma has the persistent action `!KU`: Tamarin's " ++
      "`KU` (also written `!KU`) is the checker's non-persistent action `KU`, as the reader writes it")
  pure g

/-- The proof of an export, or why Tamarin's exporter wrote none. -/
def exportProof (j : Json) : Except String Json :=
  match j.getObjVal? "proof" with
  | .ok p => pure p
  | .error _ =>
    let reason := match j.getObjValAs? (List String) "reasons", j.getObjVal? "error" with
      | .ok rs, _ => s!"outside Tamarin's exported fragment: {", ".intercalate rs}"
      | _, .ok (.str e) => s!"the exporter's error: {e}"
      | _, _ => "no reason given"
    throw s!"the export has no proof ({reason})"

/-- Replay the lemma's proof against the selected table entries. An induction
    returns its step case and last variable. -/
def buildProof (T : Theory) (g : GF) (j proof : Json) (extra : List GF) (tab : List SrcEntry) :
    BM (LCert × Option TimepointVar) := do
  let applyPruned ← jarrK j "prunedOther"
  -- a proof by induction: the step case (the base case is `emptySat`), one code path below
  let induct := (proof.getObjValAs? String "method").toOption == some "induction"
  let (br, Γ0, corr) ← if induct then do
      let br ← inductionRoot T j proof g
      pure (br, stepSystem (inducted T formulaFuel g) lastVar extra,
        ({ m := ({} : Std.HashMap String Img).insert lastKey (.n lastVar) } : Corr))
    else do
      let root ← decTNode proof
      pure ((root.log, Cont.node root), System.ofGFs (g :: extra), {})
  let t ← replay T { tab := tab, applyPruned, corr } Γ0 [br]
  match t.closedL with
  | some c =>
    if !induct && (LCert.toCert c).isNone then
      bfail "the lemma's tree has a step of the step case of an induction, but the proof is not by induction"
    pure (c, if induct then some lastVar else none)
  | none => bfail "the lemma's tree has an open leaf"

/-- What a build gives: the negated lemma, the certificates of the sources and of the lemma
    (for a proof by induction that of the step case, with the last variable), and the number of
    each kind of note (`note`). -/
abbrev Built := (GF × List SrcCert × LCert × Option TimepointVar) × List (String × Nat)

/-- The builder's environment for a theory. -/
def benvOf (T : Theory) (snap admit : Bool) : BEnv :=
  let tabs := Tabs.of (ndOf T) T
  let ds := tabs.rs.zipIdx.filter (fun p => p.1.ref matches .destr _)
  -- A single case covers equal rules at every index. Replaying the
  -- continuation for each duplicate multiplies the tree at every split.
  let extensions := ds.filterMap fun (r, i) =>
    let more := ds.filter fun (s, _) =>
      r.rule.conclusions == s.rule.conclusions && r.rule.actions == s.rule.actions &&
        r.rule.premises.isPrefixOf s.rule.premises && decide (r ≠ s)
    if more.isEmpty then none else some (i, more)
  { tabs, U := bU T, extensions, snap, admit }

/-- An induction may use the source of a message already required as
    input by a protocol rule. Try these sources before the other roots.
    This only orders certificates. Explicit dependencies still take
    precedence, and proof search and the export are unchanged. -/
def inputSourcesFirst (T : Theory) (extra : List GF) (proof : Json) (roots : List Nat) : List Nat := Id.run do
  if roots.length < 2 || !extra.any (hasReducibleEq T) then
    return roots
  let heads := T.rules.flatMap fun r => r.premises.filterMap fun f => do
    let ⟨"In",_,[.app op _]⟩ := f | none
    return op
  if heads.isEmpty then return roots
  let needed := srcRefs proof fun goal => Id.run do
    let .ok fact := goal.getObjVal? "fact" | return false
    let .ok "KU" := fact.getObjValAs? String "n" | return false
    let .ok [t] := fact.getObjValAs? (List Json) "a" | return false
    let .ok f := t.getObjValAs? String "f" | return false
    return heads.contains f
  let (early,rest) := roots.partition needed.contains
  return early ++ rest

/-- Reindex only the finished proof, preserving which sources replay can select. -/
def remapClosed (f : Nat → Nat) : LCert → LCert
  | .step s cs =>
    let s := match s with
      | .base a => LStep.base (remapSrc f a)
      | s => s
    .step s (cs.attach.map fun ⟨t, _⟩ => remapClosed f t)
  | .leaf x => nomatch x

/-- Use either the shared table with the proof's local indices translated back to cache
    positions, or just the selected sources with their dependencies renumbered locally.
    If the selection is a prefix, both index spaces already agree. -/
def SrcCache.certificates (c : SrcCache) (ps : Array Nat) (shared : Bool) (t : LCert) :
    List SrcCert × LCert := Id.run do
  let same := ps.zipIdx.all fun (p, i) => p == i
  if shared then
    return (c.ds.toList, if same then t else remapClosed (fun i => ps[i]?.getD i) t)
  let ds := ps.toList.filterMap fun p => c.ds[p]?
  if same then return (ds, t)
  let local_ : Std.HashMap Nat Nat := ps.zipIdx.foldl (fun m (p, i) => m.insert p i) {}
  let f (p : Nat) := local_.getD p p
  return (ds.map (fun d => { d with trees := d.trees.map (remapTree f) }), t)

/-- Resolve sources in file order for each set of assumptions. The returned function
    replays the proof with this snapshot of the sources and fresh names. Its result
    cannot affect later lemmas. -/
private def prepareRead (benv : BEnv) (T : Theory) (L : Lemma) (j : Json)
    (get : Nat → Except String Json) (extra : List GF) (c : SrcCache) (shared : Bool) :
    (Unit → Except String Built) × SrcCache :=
  match lemmaGF L extra, exportProof j with
  | .error e, _ => (fun _ => .error e, c)
  | _, .error e => (fun _ => .error e, c)
  | .ok g, .ok proof =>
    -- the sources that the proof applies, each after those that its derivation applies
    let roots := (srcRefs proof).eraseDups
    -- In export order a pairing source may also use an earlier KU(fresh)
    -- source. The dependency recursion above still orders explicit edges.
    let roots := if T.sig.bp then roots.mergeSort (· ≤ ·) else inputSourcesFirst T extra proof roots
    let ensure : BM (SrcCache × Option String) := roots.foldlM (init := (c, none)) fun (c, err) r =>
      if err.isSome then pure (c, err) else c.ensure T extra get [] r
    match ((ensure.run benv).run { next := c.next, actionOrders := c.actionOrders }) with
    | .error e => (fun _ => .error e, c)
    | .ok ((c, err), st) =>
      let c := { c with next := st.next, actionOrders := st.actionOrders }
      let replayProof : Unit → Except String Built := fun _ => do
        if let some e := err then throw e
        let (tab, ps) ← c.tableFor roots
        let ((t, last), st) ← ((buildProof T g j proof extra tab).run benv).run st
        let (ds, t) := c.certificates ps (shared && last.isNone) t
        let r := (g, ds, t, last)
        pure (r, st.notes.reverse.eraseDups.map (fun k => (k, st.notes.count k)) ++
          st.snapFirst.map fun ((k, d) : String × String) => (s!"snapAt:{k}: {d}", (1 : Nat)))
      (replayProof, c)

/-- Build a lemma from its read export `j` (`readExport`; `get` reads a source), its sources
    built into the cache `c` (for the formulas `extra`) unless they are there already; the
    cache after (with the sources this build made, also if the lemma's proof fails). -/
def buildRead (benv : BEnv) (T : Theory) (L : Lemma) (j : Json) (get : Nat → Except String Json)
    (extra : List GF) (c : SrcCache) (shared := false) : Except String Built × SrcCache :=
  let (replayProof, c) := prepareRead benv T L j get extra c shared
  (replayProof (), c)

/-- Build the certificates of the sources and the certificate of a lemma from Tamarin's
    export `j` and its theory file `tf` (optional for a diagnostic without a proof). `extra` are the formulas of the lemma's system and of the
    sources' derivations (restrictions and reused lemmas, `Cert/Reuse.lean`); with the number
    of each kind of note (`note`). For a proof by induction (`checkSI`), the certificate is
    that of the step case, from `stepSystem` with the last variable `lastVar` (the fourth
    component); `none` otherwise. -/
def buildNotedJ (T : Theory) (L : Lemma) (j : Json) (tf : Option TheoryFile := none)
    (rename : Json → Json := id) (extra : List GF := []) (snap := false) (admit := false) :
    Except String Built := do
  let (j, get) ← readExport j tf rename
  (buildRead (benvOf T snap admit) T L j get extra {}).1

/-- `buildNotedJ` on a lemma export and the text of its theory file. -/
def buildNotedI (T : Theory) (L : Lemma) (json : String) (extra : List GF := []) (snap := false)
    (admit := false) (theory : String := "") : Except String Built := do
  let tf ← if theory.isEmpty then pure none else some <$> TheoryFile.ofBytes theory.toUTF8
  buildNotedJ T L (← Json.parse json) tf id extra snap admit

/-- **The lemmas of a theory file** (format 8; `theory`: its text): each lemma's export (JSON
    text, renamed by `rename`) with the lemma and its formulas `extra`. The theory file is read
    once, and each source is built once for all lemmas with the same `extra` (a source that
    fails fails each lemma that applies it). With `shared`, ordinary proofs refer to the
    prefix of the batch table for their exact assumptions. Induction stays local. -/
def buildFile (T : Theory) (theory : String) (lemmas : List (Lemma × String × List GF))
    (rename : Json → Json := id) (snap := false) (admit := false)
    (shared := false) : List (Except String Built) :=
  match TheoryFile.ofBytes theory.toUTF8 with
  | .error e => lemmas.map fun _ => .error e
  | .ok tf => Id.run do
    let benv := benvOf T snap admit
    -- A decoded log can be much larger than its JSON. Limit the number of
    -- outstanding lemmas independently of the number of Lean workers.
    let maxPending := 4
    let mut caches : List (List GF × Task SrcCache) := []
    let mut jobs : Array (Task (Except String Built)) := #[]
    let mut done := #[]
    for (L, json, extra) in lemmas do
      -- Join in file order so the first failure is deterministic.
      if h : done.size + maxPending ≤ jobs.size then
        done := done.push jobs[done.size].get
      let prepare (c : SrcCache) : (Unit → Except String Built) × SrcCache :=
        match Json.parse json >>= fun j => readExport (rename j) (some tf) rename with
        | .error e => (fun _ => .error e, c)
        | .ok (j, get) => prepareRead benv T L j get extra c shared
      if lemmas.tail.isEmpty then return [(prepare {}).1 ()]
      -- Pass the cache on as soon as preparation finishes. Replay can then
      -- run alongside the next preparation, even with identical assumptions.
      let prev := (caches.lookup extra).getD (Task.pure {})
      let ready := prev.map prepare
      caches := (extra, ready.map Prod.snd (sync := true)) :: caches.filter (·.1 != extra)
      jobs := jobs.push (ready.map fun (replayProof, _) => replayProof ())
    return (jobs.foldl (fun acc job => acc.push job.get) done done.size).toList

/-- A prepared checker captures the computed source table in a closure.
    Wrapping it keeps code generation from moving that work under the last two arguments. -/
structure PreparedChecks where
  run : Cert → System → Bool

def prepareChecks (U : Unifier) (T : Theory) (sextra : List GF) (srcs : List SrcCert)
    (ND : NDSpec := .std) : PreparedChecks :=
  let C := Tabs.of ND T
  let ok := rulesDeclared ND T
  let table := buildTable U T C sextra srcs []
  ⟨fun t Γ => ok &&
    match table with
    | some tbl => checkWith (Step.applyU U T C tbl) (fun c _ => nomatch c) t Γ
    | none => false⟩

theorem prepareChecks_eq (U : Unifier) (T : Theory) (extra : List GF) (srcs : List SrcCert)
    (t : Cert) (Γ : System) (ND : NDSpec) :
    (prepareChecks U T extra srcs ND).run t Γ = checkS U T extra srcs t Γ ND := rfl

/-- A certificate of a proof not by induction from a build (`checkS`). -/
def Built.notInduction (r : Built) : Except String (GF × List SrcCert × Cert) := do
  let ((g, srcs, c, ind), _) := r
  if ind.isSome then throw "the proof is by induction (`buildI`, `checkSI`)"
  let some c := LCert.toCert c | throw "the lemma's tree has a step of the step case of an induction"
  pure (g, srcs, c)

/-- The certificates of a proof by induction from a build (`checkSI`). -/
def Built.induction (r : Built) : Except String (GF × List SrcCert × LCert × TimepointVar) := do
  let ((g, srcs, c, ind), _) := r
  match ind with
  | some ℓ => pure (g, srcs, c, ℓ)
  | none => throw "the proof is not by induction (`build`, `checkS`)"

/-- `buildNotedI` for a proof that is not by induction (`checkS`). -/
def buildNoted (T : Theory) (L : Lemma) (json theory : String) (extra : List GF := []) (snap := false) :
    Except String ((GF × List SrcCert × Cert) × List (String × Nat)) := do
  let r ← buildNotedI T L json extra snap (theory := theory)
  pure (← r.notInduction, r.2)

/-- `buildNoted` without its notes. -/
def build (T : Theory) (L : Lemma) (json theory : String) (extra : List GF := []) :
    Except String (GF × List SrcCert × Cert) :=
  (buildNoted T L json theory extra).map (·.1)

/-- The certificates of a proof by induction (`checkSI`): the negated lemma, the sources, the
    certificate of the step case and its last variable. -/
def buildI (T : Theory) (L : Lemma) (json theory : String) (extra : List GF := []) :
    Except String (GF × List SrcCert × LCert × TimepointVar) := do
  (← buildNotedI T L json extra (theory := theory)).induction

/-- A certificate of a proof by induction, or a trivial one if the builder fails (which the
    checker rejects). -/
def certOfI (r : Except String (GF × List SrcCert × LCert × TimepointVar)) :
    GF × List SrcCert × LCert × TimepointVar :=
  match r with
  | .ok p => p
  | .error _ => (gfalse, [], .step (.base (.cyclic ⟨""⟩)) [], lastVar)

/-- A certificate, or a trivial one if the builder fails (which the checker rejects). -/
def certOf (r : Except String (GF × List SrcCert × Cert)) : GF × List SrcCert × Cert :=
  match r with
  | .ok p => p
  | .error _ => (gfalse, [], .step (.cyclic ⟨""⟩) [])

end Tamarin.Cert.Builder
