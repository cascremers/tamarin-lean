import Lean.Data.Json

/-! # Reading the Rust proof export

The theory file holds rules and sources shared across lemmas. `TheoryFile`
indexes its records by digest and parses each source only when replay needs it.
`readExport` resolves local references and expands the log tables. It reconstructs
each substitution domain from the deltas along that log.

The decoder uses only the JSON representation. The proof builder interprets
the resulting events, and the Lean checker verifies the proposed steps.
-/

namespace Tamarin.Cert.Builder

open Lean (Json toJson)

/-- Read a JSON array directly. Decoding with the generic array instance
    traverses every element even when it is already a JSON value. -/
private def arrayField (j : Json) (key : String) : Except String (Array Json) :=
  (j.getObjValD key).getArr?

/-- Probe an optional field without creating a diagnostic when it is absent. -/
def jfield? (j : Json) (k : String) : Option Json :=
  match j with
  | .obj kvs => kvs.get? k
  | _ => none

def jhas (j : Json) (k : String) : Bool := (jfield? j k).isSome
def evName (e : Json) : String :=
  match jfield? e "ev" with
  | some (.str name) => name
  | _ => ""

/-- Omit a zero index only for undotted names. Otherwise the final dot
    always separates the base name from the index. -/
def varName (n : String) (i : Nat) : String :=
  if i == 0 && !n.contains '.' then n else n ++ "." ++ toString i

/-- The key (`keyOf`) of a JSON variable (an object with a name, an index and a sort, and
    nothing else). -/
def varKeyJ (j : Json) : Option String :=
  match j with
  | .obj kvs =>
    if kvs.size != 3 then none else
    match kvs.get? "n", kvs.get? "i", kvs.get? "s" with
    | some (.str n), some i, some (.str s) => do return varName n (← i.getNat?.toOption) ++ ":" ++ s
    | _, _, _ => none
  | _ => none

/-- The export format accepted by the builder and both Python drivers. -/
def exportVersion : Nat := 8

/-- Reject unsupported revisions before resolving external files or decoding events. -/
def checkExportHeader (j : Json) : Except String Unit := do
  let version := (j.getObjValAs? Nat "version").toOption
  if version != some exportVersion then
    throw s!"the export is of format version {version.map toString |>.getD "none"}, expected {exportVersion}"
  if jhas j "revision" && (j.getObjValAs? Nat "revision").toOption != some 0 then
    throw s!"unsupported format-{exportVersion} revision, expected revision 0"

/-- A theory file of format 8: its bytes, and for each record its digest, kind and the bytes
    of its value (`R` or `S`), unparsed; the records numbered in the order of their lines. The
    digests are not verified here (the scripts do; nothing the builder makes is trusted). -/
structure TheoryFile where
  bytes : ByteArray
  /-- By digest: the record's number, whether it is a source (or the rules), and the byte
      range of the whole record. -/
  recs : Std.HashMap String (Nat × Bool × Nat × Nat) := {}
  /-- The digests by number. -/
  digests : Array String := #[]

/-- The index of the first byte `c` at or after `i` (the size if there is none). -/
partial def findByte (b : ByteArray) (c : UInt8) (i : Nat) : Nat :=
  if i ≥ b.size then b.size else if b.get! i == c then i else findByte b c (i + 1)

/-- The text of the bytes `i` to `j` (exclusive). -/
def bytesText (b : ByteArray) (i j : Nat) : Except String String :=
  match String.fromUTF8? (b.extract i j) with
  | some s => pure s
  | none => throw "the theory file is not UTF-8"

/-- Index the common compact envelope without parsing its potentially large
    payload. Other JSON layouts use the ordinary parser. Keep the original
    bytes in either case and decode the requested payload on demand. -/
private def recordKey (b : ByteArray) (i e : Nat) : Except String (String × Bool) := do
  let pre := "{\"digest\":\"".toUTF8
  let pos := i + pre.size
  let stop := pos + 71
  if stop + 11 < e && b.extract i pos == pre && b.get! (e - 1) == 125 then
    for kind in ["rules", "source"] do
      let sep := ("\",\"" ++ kind ++ "\":").toUTF8
      if b.extract stop (stop + sep.size) == sep then
        return (← bytesText b pos stop, kind == "source")
  let j ← Json.parse (← bytesText b i e)
  if jhas j "source" == jhas j "rules" then
    throw s!"expected one rules or source record at byte {i}"
  return (← j.getObjValAs? String "digest", jhas j "source")

partial def TheoryFile.ofBytes (b : ByteArray) : Except String TheoryFile := do
  let e0 := findByte b 10 0
  checkExportHeader (← Json.parse (← bytesText b 0 e0))
  let rec go (i : Nat) (tf : TheoryFile) : Except String TheoryFile := do
    if i ≥ b.size then return tf
    let e := findByte b 10 i
    if e == i then return ← go (i + 1) tf
    let (digest, source) ← recordKey b i e
    unless digest.startsWith "sha256:" && digest.utf8ByteSize == 71 &&
        (digest.drop 7).all (fun c => c.isDigit || ('a' ≤ c && c ≤ 'f')) do
      throw s!"invalid theory record digest at byte {i}"
    if tf.recs.contains digest then throw s!"duplicate theory record {digest}"
    let n := tf.digests.size
    go (e + 1) { tf with recs := tf.recs.insert digest (n, source, i, e),
                         digests := tf.digests.push digest }
  go (e0 + 1) { bytes := b }

/-- The record of a digest, parsed (`rename`: the reader's names of function symbols): its
    number and value. -/
def TheoryFile.record (tf : TheoryFile) (rename : Json → Json) (d : String) (source : Bool) :
    Except String (Nat × Json) := do
  let some (n, src, i, j) := tf.recs[d]? | throw s!"the theory file has no record {d}"
  if src != source then throw s!"the record {d} is no {if source then "source" else "rules"}"
  let record ← Json.parse (← bytesText tf.bytes i j)
  let kind := if source then "source" else "rules"
  unless (← record.getObj?).size == 2 && (← record.getObjValAs? String "digest") == d do
    throw s!"malformed theory record {d}"
  pure (n, rename (← record.getObjVal? kind))

/-- What the references of a lemma file or of a source record resolve against: the rules
    record (`R`), and for each source reference of the file (an index into its `sources`, or
    into the record's `refs`) the number of the source in the theory file. -/
structure ExportDecoder where
  rules : Json
  srcs : Array Nat

/-- Each decoded substitution keeps its domain as a persistent JSON object.
    Keys include the complete variable, including sort. Prefixes can reuse the
    last domain directly, and a branch updates only its own map. -/
abbrev SubstDomain := Std.TreeMap.Raw String Json

def substDelta (dom : SubstDomain) (e : Json) : SubstDomain × Json :=
  let vs (k : String) : Array Json := (arrayField e k).toOption.getD #[]
  let dom := (vs "add").foldl (fun d v => d.insert v.compress v) dom
  let dom := (vs "del").foldl (fun d v => d.erase v.compress) dom
  (dom, Json.mkObj [("ev", .str "subst"), ("domain", .obj dom)])

def domOf (evs : Array Json) : SubstDomain :=
  match evs.findRev? (evName · == "subst") with
  | some e => (e.getObjValD "domain").getObj?.toOption.getD {}
  | none => {}

namespace ExportDecoder

def src (c : ExportDecoder) (k : Nat) : Except String Nat :=
  match c.srcs[k]? with
  | some n => pure n
  | none => throw s!"format 8: the source reference {k} is not in the list of {c.srcs.size}"

/-- A source reference of an object (`srcId`), as the source's number, if it has one. -/
def srcOf (c : ExportDecoder) (x : Json) : Except String Json :=
  match x.getObjValAs? Nat "srcId" with
  | .ok k => do pure (x.setObjVal! "srcId" (toJson (← c.src k)))
  | .error _ => pure x

/-- A node's rule: `[class, i]` is rule `i` of the class (`protocol`, `construct`,
    `destruct`) of the rules record, otherwise the rule is written out. -/
def rule (c : ExportDecoder) (r : Json) : Except String Json :=
  match r with
  | .arr #[.str cls, i] => do
    let some i := i.getNat?.toOption | throw s!"format 8: a rule reference {r.compress}"
    let some x := ((arrayField c.rules cls).toOption.getD #[])[i]?
      | throw s!"format 8: the rules record has no rule {i} of class {cls}"
    pure x
  | r => pure r

/-- Continue a decoded prefix. Apply each substitution delta in this
    log's domain, even when the encoded event is shared. -/
def seq (decode : Json → Except String Json) (pre evs : Array Json) :
    Except String (Array Json) := do
  if evs.isEmpty then return pre
  let mut dom := domOf pre
  let mut out := pre
  for item in evs do
    let e ← decode item
    if evName e == "subst" then
      let (d, e') := substDelta dom e
      dom := d
      out := out.push e'
    else out := out.push e
  pure out

/-- An event, its references resolved (a `source` event's `app`: its own `subst` domain). -/
partial def event (c : ExportDecoder) (e : Json) : Except String Json := do
  match evName e with
  | "node" =>
    match e.getObjVal? "rule" with
    | .ok r => pure (e.setObjVal! "rule" (← c.rule r))
    | .error _ => pure e
  | "source" =>
    let e ← c.srcOf e
    match arrayField e "app" with
    | .ok app => pure (e.setObjVal! "app" (.arr (← seq c.event #[] app)))
    | .error _ => pure e
  | _ => pure e

/-- Only a literal suffix of an earlier entry can supply indices. -/
private def earlierSuffix (tab : Array Json) (k i : Nat) : Except String (Array Json) := do
  unless i < k do throw s!"format 8: log {k} references a suffix at {i}, expected an earlier entry"
  let .arr xs ← tab[i]!.getObjVal? "ev"
    | throw s!"format 8: log {k} references a nonliteral suffix at {i}"
  pure xs

/-- An index stream may copy a run of literal indices from a previous row.
    Offsets refer to encoded items. Never expand a range recursively. -/
private def expandRuns (xs : Array Json) (earlier : Nat → Except String (Array Json)) :
    Except String (Array Json) := do
  unless xs.any (· matches .arr _) do return xs
  let mut out := #[]
  for x in xs do
    if let .arr #[b, start, len] := x then
      let src ← earlier (← b.getNat?)
      let off ← start.getNat?
      let n ← len.getNat?
      unless n > 0 && off + n ≤ src.size do throw "format 8: invalid index range"
      for i in [off : off + n] do
        let id := src[i]!
        unless id.getNat?.isOk do throw "format 8: expected literal indices in index range"
        out := out.push id
    else
      out := out.push x
  pure out

/-- A suffix may reuse an entire earlier suffix, or runs of literal indices
    inside earlier suffixes. Offsets count encoded items. Copy indices before
    applying substitution deltas in the receiving log's own domain. -/
private def logSuffix (tab : Array Json) (k : Nat) (lg : Json) : Except String (Array Json) := do
  let (row, xs) ← match ← lg.getObjVal? "ev" with
    | .arr xs => pure (k, xs)
    | ref => do
      let i ← ref.getNat?
      pure (i, ← earlierSuffix tab k i)
  expandRuns xs (earlierSuffix tab row)

/-- Renamings and source instantiations use the same stream of tagged variable indices. -/
private def mappingAt (tab : Array Json) (row i : Nat) : Except String (Array Json) := do
  unless i < row do throw s!"format 8: expected a mapping before event {row}"
  let some e := tab[i]? | throw s!"format 8: no event {i}"
  let e := match e with | .arr #[x] => x | _ => e
  match evName e with
  | "rename" => arrayField e "map"
  | "source" => arrayField e "inst"
  | _ => throw s!"format 8: no mapping at event {i}"

/-- A log extends the first `n` events of an earlier log, or starts empty. -/
def logs (decode : Json → Except String Json) (tab : Array Json) : Except String (Array (Array Json)) := do
  let mut out : Array (Array Json) := #[]
  for lg in tab do
    let k := out.size
    if jhas lg "from" then throw s!"format 8: log {k} cannot specify a prefix offset"
    let pre ← if jhas lg "base" then do
      let b ← lg.getObjValAs? Nat "base"
      let n ← lg.getObjValAs? Nat "n"
      let some base := out[b]? | throw s!"format 8: log {k} continues log {b}, which is not before it"
      unless 0 < n && n ≤ base.size do throw s!"format 8: invalid prefix length {n} of log {b}"
      pure (base.extract 0 n)
    else do
      if jhas lg "n" then throw s!"format 8: log {k} has a prefix length without a base"
      pure #[]
    out := out.push (← seq decode pre (← logSuffix tab k lg))
  pure out

/-- A compact family numbers the subterms of the substitutions in postorder.
    Resolve children only against earlier entries and retain the store's order. -/
private def unpackFamily (family : Json) : Except String Json := do
  let lookup (terms : Array Json) (ref : Json) : Except String Json := do
    let i ← ref.getNat?
    let some t := terms[i]? | throw s!"format 8: no substitution term {i} in {terms.size} entries"
    return t
  let mut terms := #[]
  for t in ← arrayField family "terms" do
    let term ← match t.getObjVal? "a" with
      | .ok args => do pure (t.setObjVal! "a" (.arr (← (← args.getArr?).mapM (lookup terms))))
      | .error _ => pure t
    terms := terms.push term
  let rows ← arrayField family "rows"
  return .arr (← rows.mapM fun row => do
    return .arr (← (← row.getArr?).mapM fun pair => do
      let .arr #[x, t] := pair | throw "format 8: expected a substitution binding"
      let v ← (← lookup terms x).getObjVal? "v"
      unless (varKeyJ v).isSome do throw "format 8: invalid binding variable"
      return Json.mkObj [("v", v), ("t", ← lookup terms t)]))

private def variableAt (vars : Array Json) (i : Nat) : Except String Json := do
  let some v := vars[i]? | throw s!"format 8: no variable {i} (the table has {vars.size})"
  pure v

/-- Restore variable lists, duplicate equations and shared unifier families
    before replay compares whole events. -/
private partial def unpackEvent (vars families clauses : Array Json)
    (expandMapping : Array Json → Except String (Array Json)) (e : Json) : Except String Json := do
  let resolve (ref : Json) : Except String Json := do
    -- An event too deep for field sharing keeps its original variables.
    if (varKeyJ ref).isSome then return ref
    unless ref matches .num _ do throw "format 8: expected a variable or index"
    variableAt vars (← ref.getNat?)
  let mut e := e
  match evName e with
  | "node" =>
    if let .ok family@(.obj _) := e.getObjVal? "variantSubsts" then
      e := e.setObjVal! "variantSubsts" (← unpackFamily family)
  | "rename" | "source" =>
    let (names, pairs) := if evName e == "rename" then ("eliminated", "map") else ("new", "inst")
    if let .ok xs := e.getObjVal? names then
      e := e.setObjVal! names (.arr (← (← xs.getArr?).mapM resolve))
    if let .ok ps := e.getObjVal? pairs then
      -- Even tags denote identities. Odd tags consume a target index.
      let ps ← expandMapping (← ps.getArr?)
      let mut out := #[]
      let mut i := 0
      while i < ps.size do
        let item := ps[i]!
        i := i + 1
        if let .arr #[x, y] := item then
          out := out.push (Json.arr #[← resolve x, ← resolve y])
        else
          let tag ← item.getNat?
          let x ← variableAt vars (tag / 2)
          let mut y := x
          if tag % 2 == 1 then
            let some ref := ps[i]? | throw "format 8: missing mapping target"
            y ← variableAt vars (← ref.getNat?)
            i := i + 1
          out := out.push (Json.arr #[x, y])
      e := e.setObjVal! pairs (.arr out)
    if evName e == "source" then
      if let .ok app := e.getObjVal? "app" then
        e := e.setObjVal! "app" (.arr (← (← app.getArr?).mapM (unpackEvent vars families clauses pure)))
  | "less" =>
    -- For a direct occurrence, the supplier is i and the term at j is
    -- the fresh variable itself. The checker verifies both on its nodes.
    if let .ok w := e.getObjVal? "witness" then
      if w.getNat?.isOk || (varKeyJ w).isSome then
        unless (e.getObjValAs? String "why").toOption == some "fresh value" do
          throw "format 8: variable witness requires a fresh ordering"
        let i ← resolve (← e.getObjVal? "i")
        let j ← resolve (← e.getObjVal? "j")
        let x ← resolve w
        let atJ := Json.mkObj [("contains", Json.mkObj [("v", x)])]
        e := ((e.setObjVal! "i" i).setObjVal! "j" j).setObjVal! "witness"
          (Json.mkObj [("supplier", i), ("fresh", x), ("at", atJ)])
  | "allInst" =>
    if let .ok ref := e.getObjVal? "clause" then
      unless ref matches .obj _ do
        let i ← ref.getNat?
        let some clause := clauses[i]? | throw s!"format 8: no clause {i} (the table has {clauses.size})"
        e := e.setObjVal! "clause" clause
  | "eqSimp" =>
    if (e.getObjVal? "kept").toOption == some (.num 0) then
      e := e.setObjVal! "kept" (.arr (← arrayField e "from"))
  | "eqs" =>
    if let .ok vs := e.getObjVal? "posedVars" then
      if jhas e "posed" || jhas e "eqs" then throw "format 8: conflicting equation representations"
      e := e.setObjVal! "posedVars" (.arr (← (← vs.getArr?).mapM resolve))
    if let .ok ref := e.getObjVal? "unifiers" then
      if ref matches .obj _ then
        e := e.setObjVal! "unifiers" (← unpackFamily ref)
      else if !(ref matches .arr _) then
        let k ← ref.getNat?
        let some us := families[k]? | throw s!"format 8: no unifier family {k} (the table has {families.size})"
        e := e.setObjVal! "unifiers" us
    for (key, other) in [("eqs", "posed"), ("chosen", "free")] do
      if let .ok v := e.getObjVal? key then
        if v == .num 0 then
          e := e.setObjVal! key (.arr (← (← e.getObjVal? other).getArr?))
        else unless v matches .arr _ do throw s!"format 8: expected an array or zero for {key}"
  | _ => pure ()
  pure e

/-- A singleton array around an event marks it as containing references to
    free variables at arbitrary depth. Expand them before interpreting field
    shorthand, including nested source applications. The table contains
    literal variables only, so references cannot nest or form cycles. -/
private partial def expandVars (vars : Array Json) (x : Json) : Except String Json := do
  match x with
  | .arr xs => return .arr (← xs.mapM (expandVars vars))
  | .obj m =>
    if let some ref := m.get? "$v" then
      unless m.size == 1 do throw "format 8: expected a single variable reference"
      return ← variableAt vars (← ref.getNat?)
    return .obj (← m.foldlM (init := m) fun out key v => do
      match v with
      | .arr _ | .obj _ => return out.insert key (← expandVars vars v)
      -- Terms and bindings already identify the variable by their `v` field.
      | .num _ => if key == "v" then return out.insert key (← variableAt vars (← v.getNat?)) else return out
      | _ => return out)
  | _ => return x

/-- Source applications start with an empty substitution domain. Their
    decoded logs, goals and lists of fresh variables can be shared across
    source events. Decode each literal only once, including its source IDs. -/
private def tableEvent (c : ExportDecoder) (vars families clauses raw earlier : Array Json)
    (e : Json) : Except String Json := do
  let kind ← e.getObjValAs? String "ev"
  let mut e := e
  let mut shared := []
  if kind == "source" then
    for key in ["new", "app", "goal"] do
      if let .ok i := e.getObjValAs? Nat key then
        let some prev := earlier[i]? | throw s!"format 8: no earlier event {i}"
        unless evName prev == "source" do throw s!"format 8: event {i} is not a source"
        let v ← prev.getObjVal? key
        unless (if key == "goal" then v matches .obj _ else v matches .arr _) do
          throw s!"format 8: invalid shared source field {key}"
        shared := (key, v) :: shared
        e := e.setObjVal! key (.arr #[])
  -- Nested applications have no row of their own and keep their literal mappings.
  let expand := fun xs => expandRuns xs (mappingAt raw earlier.size)
  let mut result ← c.event (← unpackEvent vars families clauses expand e)
  for (key, v) in shared do
    result := result.setObjVal! key v
  return result

/-- Resolve each unique event once, including the field references inside
    source applications. Each log applies its own substitution deltas. -/
def proofLogs (c : ExportDecoder) (j : Json) : Except String (Array (Array Json)) := do
  let vars ← arrayField j "vars"
  unless vars.all (varKeyJ · |>.isSome) do throw "format 8: invalid variable table"
  let families ← (← arrayField j "unifiers").mapM fun
    | f@(.arr _) => pure f
    | f@(.obj _) => unpackFamily f
    | _ => throw "format 8: invalid unifier table"
  let clauses ← if jhas j "clauses" then arrayField j "clauses" else pure #[]
  unless clauses.all (· matches .obj _) do throw "format 8: invalid clause table"
  let mut events := #[]
  let raw ← arrayField j "events"
  for e in raw do
    let e ← match e with
      | .arr #[e] => expandVars vars e
      | .arr #[.str "fresh", i, j, x] => do
        unless i.getNat?.isOk && j.getNat?.isOk && x.getNat?.isOk do
          throw "format 8: expected three fresh ordering indices"
        pure (Json.mkObj [("ev", .str "less"), ("why", .str "fresh value"),
          ("i", i), ("j", j), ("witness", x)])
      | _ => pure e
    let decoded ← c.tableEvent vars families clauses raw events e
    events := events.push decoded
  let resolve (ref : Json) : Except String Json := do
    let .ok i := ref.getNat? | throw "format 8: expected a natural number as event reference"
    let some e := events[i]? | throw s!"format 8: no event {i} (the table has {events.size})"
    pure e
  logs resolve (← arrayField j "entries")

/-- The log of an object (`log`: an index into the resolved table), written out. -/
def logOf (logs : Array (Array Json)) (x : Json) : Except String Json := do
  let k ← x.getObjValAs? Nat "log"
  let some l := logs[k]? | throw s!"format 8: no log {k} (the table has {logs.size})"
  pure (x.setObjVal! "log" (.arr l))

/-- A dropped source application identifies its source and case together.
    Other drops carry neither index. -/
def pruned (c : ExportDecoder) (logs : Array (Array Json)) (x : Json) : Except String Json := do
  let x ← logOf logs x
  if !jhas x "srcId" && !jhas x "caseId" then return x
  let src ← x.getObjValAs? Nat "srcId"
  let _ ← x.getObjValAs? Nat "caseId"
  return x.setObjVal! "srcId" (toJson (← c.src src))

/-- A proof node and those below it. -/
partial def node (c : ExportDecoder) (logs : Array (Array Json)) (n : Json) : Except String Json := do
  let mut n ← c.srcOf (← logOf logs n)
  if let .ok cs := arrayField n "cases" then
    n := n.setObjVal! "cases" (.arr (← cs.mapM fun x => do
      match x.getObjVal? "proof" with
      | .ok p => pure (x.setObjVal! "proof" (← c.node logs p))
      | .error _ => pure x))
  if let .ok ps := arrayField n "pruned" then
    n := n.setObjVal! "pruned" (.arr (← ps.mapM (c.pruned logs)))
  pure n

end ExportDecoder

/-- The number of the source record of a digest. -/
def TheoryFile.number (tf : TheoryFile) (d : String) : Except String Nat :=
  match tf.recs[d]? with
  | some (n, true, _) => pure n
  | _ => throw s!"the theory file has no source record {d}"

/-- Decode source record `n` for `buildSource` as `{id, goal, refined, cases: [{id, log}], pruned}`. -/
def decodeSourceRecord (tf : TheoryFile) (rules : Json) (n : Nat) (S : Json) : Except String Json := do
  let refs ← (← S.getObjValAs? (Array String) "refs").mapM tf.number
  let c : ExportDecoder := { rules, srcs := refs }
  let logs ← c.proofLogs (← S.getObjVal? "logs")
  let cases ← (← arrayField S "cases").mapIdxM fun i x => do
    let x ← ExportDecoder.logOf logs x
    pure (Json.mkObj [("id", toJson i), ("log", ← x.getObjVal? "log")])
  let pruned ← ((arrayField S "pruned").toOption.getD #[]).mapM (c.pruned logs)
  pure (Json.mkObj [("id", toJson n), ("goal", (S.getObjVal? "goal").toOption.getD .null),
    ("refined", (S.getObjVal? "refined").toOption.getD .null), ("cases", .arr cases),
    ("pruned", .arr pruned)])

/-- Expand the lemma's proof logs. Decode each referenced source from the
    shared theory file as needed, applying the reader's renaming throughout. -/
def readExport (j : Json) (tf : Option TheoryFile) (rename : Json → Json := id) :
    Except String (Json × (Nat → Except String Json)) := do
  checkExportHeader j
  -- (an export without a proof says why: read as it is)
  if !jhas j "proof" then return (j, fun id => throw s!"the export has no source {id}")
  let some tf := tf | throw s!"the export of format 8 needs its theory file {(j.getObjVal? "theoryFile").toOption.getD .null}"
  let (_, rules) ← tf.record rename (← j.getObjValAs? String "rules") false
  let srcs ← (← j.getObjValAs? (Array String) "sources").mapM tf.number
  let c : ExportDecoder := { rules, srcs }
  let logs ← c.proofLogs (← j.getObjVal? "logs")
  let proof ← c.node logs (← j.getObjVal? "proof")
  let other ← ((arrayField j "prunedOther").toOption.getD #[]).mapM (c.pruned logs)
  let j := ((j.setObjVal! "proof" proof).setObjVal! "prunedOther" (.arr other)).setObjVal! "logs" .null
  pure (j, fun n => do
    let some d := tf.digests[n]? | throw s!"the theory file has no record {n}"
    let (_, S) ← tf.record rename d true
    decodeSourceRecord tf rules n S)

/-- The applications of sources in a part of the export: Tamarin's numbers of the
    sources. An event is a leaf for this search. Its payload (including a source's
    own `app`) can be large and shared by many logs. -/
partial def srcRefs (j : Json) (accept : Json → Bool := fun _ => true) : List Nat :=
  match j with
  | .obj kvs =>
    let ev := kvs.get? "ev"
    let here := match kvs.get? "srcId", kvs.get? "goal" with
      | some id, some g =>
        if !g.isNull && accept g && (kvs.contains "method" || ev == some (.str "source")) then
          id.getNat?.toOption.toList
        else []
      | _, _ => []
    if let some (.str _) := ev then here else
    kvs.foldl (fun acc k x => if k == "app" || k == "goal" || k == "inst" then acc else acc ++ srcRefs x accept) here
  | .arr xs => xs.foldr (fun x acc => srcRefs x accept ++ acc) []
  | _ => []

/-- The sources used by a decoded source record. -/
def srcRefsOf (sj : Json) : List Nat :=
  (srcRefs ((sj.getObjVal? "cases").toOption.getD Json.null) ++
    srcRefs ((sj.getObjVal? "pruned").toOption.getD Json.null)).eraseDups

end Tamarin.Cert.Builder
