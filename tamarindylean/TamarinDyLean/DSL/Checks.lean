/-
  The `theory` command, part 10 of 13: Boolean checks of formulas on concrete traces. Test and
  replay support; not part of what a theory means.

  For each lemma and restriction `L` the `theory` command also defines `L.check : DY.ExecTrace →
  Bool` (`formBool`), which evaluates the formula on a concrete trace: the replay of Tamarin's
  traces uses it (`TamarinDyLean/Replay/`), and so do the tests. No generated lemma statement
  mentions `L.check`.

  * `formBool`: quantified variables are bound by their guards (an action atom ranges over the
    trace's actions, an equation binds a variable to a value), unguarded ones range over
    candidate values (`Tamarin.candidates`); the atoms are those of `formLean`
    (`DSL/Emit.lean`) in their Boolean versions (`Tamarin.actionAtB`, `Tamarin.strictSubtermB`).
  * `patternDomain`, `pairPath?`: the values that a variable inside a pattern can take.
  * `actionPrintTexts`: `Action.args` (the arguments of an action, from which the candidates
    come) and `Action.spthy` (an action in Tamarin's syntax, to compare a replayed trace with
    Tamarin's).
-/
import TamarinDyLean.DSL.Emit

open Lean Elab Command

namespace Tamarin.Elab

/-! ## The values that a quantified variable can take -/

/-- The path of pairs (`false` the first, `true` the second component) at which `v` occurs
    in a tuple pattern, if it occurs at one. A value that matches the pattern is a pair
    there (`pair` is a constructor), so the value of `v` is that component of it. -/
partial def pairPath? (v : TVar) : TTerm → Option (List Bool)
  | .var w => if w == v then some [] else none
  | .app "pair" [a, b] => (pairPath? v a).map (false :: ·) <|> (pairPath? v b).map (true :: ·)
  | .tuple [a] => pairPath? v a
  | .tuple (a :: rest@(_ :: _)) =>
    (pairPath? v a).map (false :: ·) <|> (pairPath? v (.tuple rest)).map (true :: ·)
  | _ => none

/-- The candidate values of a variable `v` of a pattern `p` that a value `val` must match:
    the component at `v`'s path of pairs, else all sub-values (formulas contain no
    reducible function symbols, Tamarin's well-formedness; for unions and the sums of the
    user-defined AC symbols `acs`, the sub-multisets; with natural numbers (`nat`), also the
    numbers below each number). -/
def patternDomain (v : TVar) (p : TTerm) (val : String) (nat : Bool := false) (acs : List String := []) :
    String :=
  let base := match pairPath? v p with
    | some path => s!"(Tamarin.pairAt ({val}) {path})"
    | none => if nat then s!"(Tamarin.subvaluesN ({val}))"
      else if acs.isEmpty then s!"(Tamarin.subvaluesAC ({val}))"
      else s!"(Tamarin.subvaluesAC ({val}) [{", ".intercalate (acs.map String.quote)}])"
  match sortGuard nat v.sort with
  | some g => s!"({base}.filter {g})"
  | none => base

/-! ## The Boolean check of a formula (`L.check`) -/

/-- A Boolean check of a formula on a concrete trace `tr`, for testing (replays). Quantified
    variables are bound by their guards: an action `F(…) @ #t` ranges over the trace's
    actions, an equation `x = t` binds `x` to the value of `t`, and atoms are checked as
    soon as their variables are bound. Unguarded timepoints range over the trace's indices,
    unguarded message variables over the sub-values of its action arguments. -/
partial def formBool (scope : List (TVar × String)) : TForm → CommandElabM String
  | .tru => return "true"
  | .fls => return "false"
  | .action f t => do
    let tv := (scope.lookup ⟨t, .time⟩).getD t
    let var := fun v => (scope.lookup v).getD v.name
    if f.name == "K" then
      let m := termLean var (f.args.headD (.ident "?"))
      return s!"Tamarin.actionAtB tr {tv} (Tamarin.LAction.K {m} : Tamarin.LAction Action)"
    return s!"Tamarin.actionAtB tr {tv} (Tamarin.LAction.user {← factCtor "Action" f var})"
  | .eq a b => do
    let var := fun v => (scope.lookup v).getD v.name
    return s!"decide ({termLean var a} = {termLean var b})"
  | .teq i j => return s!"decide ({(scope.lookup ⟨i, .time⟩).getD i} = {(scope.lookup ⟨j, .time⟩).getD j})"
  | .tless i j => return s!"decide ({(scope.lookup ⟨i, .time⟩).getD i} < {(scope.lookup ⟨j, .time⟩).getD j})"
  | .pred _ => return "false"
  | .last i => return s!"Tamarin.isLastB (A := Action) tr {(scope.lookup ⟨i, .time⟩).getD i}"
  | .subterm a b => do
    let var := fun v => (scope.lookup v).getD v.name
    let (useAC, acs) ← subtermInfoOfEnv
    return subtermLean (natScope? scope) true useAC acs (termLean var a) (termLean var b)
  | .not φ => return s!"!({← formBool scope φ})"
  | .and φ ψ => return s!"(({← formBool scope φ}) && ({← formBool scope ψ}))"
  | .or φ ψ => return s!"(({← formBool scope φ}) || ({← formBool scope ψ}))"
  | .imp φ ψ => return s!"(!({← formBool scope φ}) || ({← formBool scope ψ}))"
  | .iff φ ψ => return s!"(({← formBool scope φ}) == ({← formBool scope ψ}))"
  | .all vs φ => guarded "all" vs scope φ
  | .ex vs φ => guarded "any" vs scope φ
where
  /-- The conjuncts that can guard a quantifier: the body of `∃`, the antecedent of `∀`. -/
  guards (q : String) (φ : TForm) : List TForm :=
    let rec conj : TForm → List TForm
      | .and a b => conj a ++ conj b
      | a => [a]
    if q == "any" then conj φ else match φ with
      | .imp a _ => conj a
      | _ => []
  /-- The variables of an atom (none for other formulas). -/
  atomVars : TForm → List TVar
    | .action f t => f.args.flatMap termVars ++ [⟨t, .time⟩]
    | .eq a b => termVars a ++ termVars b
    | .teq i j | .tless i j => [⟨i, .time⟩, ⟨j, .time⟩]
    | _ => []
  /-- Check the atoms among the guards `gs` that the variables just bound (`now`) complete
      before binding the `rest`: this prunes the search, and changes nothing else because
      the body still contains the guards. -/
  prune (q : String) (gs : List TForm) (rest now : List TVar) (scope : List (TVar × String))
      (body : String) : CommandElabM String := do
    let ready := gs.filter fun g =>
      let fv := atomVars g
      fv.any (now.contains ·) && fv.all (!rest.contains ·)
    if ready.isEmpty then return body
    let pre ← ready.mapM (formBool scope)
    let c := " && ".intercalate (pre.map fun p => "(" ++ p ++ ")")
    return if q == "any" then s!"({c} && {body})" else s!"(!({c}) || {body})"
  /-- An equation guard `x = t` (or `t = x`) for a quantified message variable `x`, where
      `t` mentions none of the quantified variables. -/
  eqGuard (vs : List TVar) : TForm → Option (TVar × TTerm)
    | .eq a b =>
      let ok := fun (x : TTerm) (t : TTerm) => match x with
        | .var v => if vs.contains v && v.sort != VSort.time && (termVars t).all (!vs.contains ·)
            then some (v, t) else none
        | _ => none
      (ok a b).orElse fun _ => ok b a
    | _ => none
  /-- An equation guard `p = t` (or `t = p`) where `t` mentions none of the quantified
      variables and `p` is not a variable but mentions some. -/
  patGuard (vs : List TVar) : TForm → Option (TTerm × TTerm)
    | .eq a b =>
      let ok := fun (p : TTerm) (t : TTerm) =>
        let isVar := match p with | .var _ => true | _ => false
        if !isVar && (termVars p).any (fun v => vs.contains v && v.sort != VSort.time) &&
            (termVars t).all (!vs.contains ·) then some (p, t) else none
      (ok a b).orElse fun _ => ok b a
    | _ => none
  /-- Enumerate the trace's actions for a guard `F(…) @ #t` of the quantified variables,
      binding `#t` (or, if `#t` is bound outside, only the actions at `#t`) and the
      variables that are direct arguments (variables inside an argument range over the
      sub-values of its value), or bind a variable by an equation guard;
      continue with the remaining variables, then evaluate the body (which still contains
      the guards). Unguarded variables range over their domains. -/
  guarded (q : String) (vs : List TVar) (scope : List (TVar × String)) (φ : TForm) :
      CommandElabM String := do
    if vs.isEmpty then return ← formBool scope φ
    let gs := guards q φ
    let bindsVar := fun (a : TTerm) => match a with
      | .ident x => vs.contains ⟨x, .msg⟩
      | a => (termVars a).any (fun v => vs.contains v && v.sort != VSort.time)
    let pick := (gs.find? fun g => match g with
      | .action _ t => vs.contains ⟨t, .time⟩
      | _ => false).orElse fun _ => gs.find? fun g => match g with
      | .action f _ => f.args.any bindsVar
      | _ => false
    match pick with
    | some (.action f t) =>
      let own := vs.contains ⟨t, .time⟩
      let mut sc := scope
      let mut bound : List TVar := if own then [⟨t, .time⟩] else []
      -- `t'` and `a'` cannot clash with a Tamarin variable (Tamarin names have no `'`).
      let tn ← if own then binderName sc ⟨t, .time⟩ else pure "t'"
      let tv := (scope.lookup ⟨t, .time⟩).getD t
      if own then sc := (⟨t, .time⟩, tn) :: sc
      let mut pats : List String := []
      let mut nested : List (String × TTerm × List TVar) := []
      -- A `$x` or `~x` bound directly by an argument must still have its sort.
      let mut sortChecks : List String := []
      for a in f.args do
        match a with
        | .var v =>
          if vs.contains v && !bound.contains v && v.sort != .time then
            let n ← binderName sc v
            sc := (v, n) :: sc
            bound := bound ++ [v]
            pats := pats ++ [n]
            if let some g := sortGuard (natScope? sc) v.sort then sortChecks := sortChecks ++ [s!"{g} {n}"]
          else pats := pats ++ ["_"]
        | .ident x =>
          let v : TVar := ⟨x, .msg⟩
          if vs.contains v && !bound.contains v then
            let n ← binderName sc v
            sc := (v, n) :: sc
            bound := bound ++ [v]
            pats := pats ++ [n]
          else pats := pats ++ ["_"]
        | a =>
          -- Variables inside an argument range over the sub-values of its value: terms
          -- of formulas contain no reducible function symbols (Tamarin's well-formedness).
          let inner := (termVars a).filter (fun v => vs.contains v && v.sort != VSort.time)
          if inner.isEmpty then pats := pats ++ ["_"]
          else
            let pn := s!"x'{pats.length}"
            pats := pats ++ [pn]
            nested := nested ++ [(pn, a, inner)]
      let mut wraps : List (String × String) := []
      for (pn, a, inner) in nested do
        for v in inner do
          if !bound.contains v then
            let n ← binderName sc v
            sc := (v, n) :: sc
            bound := bound ++ [v]
            wraps := wraps ++ [(n, patternDomain v a pn (natScope? sc) (← acNamesOfEnv))]
      let rest := vs.filter (!bound.contains ·)
      let mut body ← prune q gs rest bound sc (← guarded q rest sc φ)
      for (n, dom) in wraps.reverse do
        body := s!"({dom}.{q} fun {n} => {body})"
      unless sortChecks.isEmpty do
        let c := " && ".intercalate sortChecks
        body := if q == "any" then s!"(({c}) && {body})" else s!"(!({c}) || {body})"
      let ctor ← if f.name == "K" then pure "Tamarin.LAction.K"
        else pure s!"Tamarin.LAction.user (Action.{← esc (actName f)}"
      let close := if f.name == "K" then "" else ")"
      let pat := ctor ++ String.join (pats.map (" " ++ ·)) ++ close
      let other := if q == "all" then "true" else "false"
      let test := s!"match a' with | {pat} => {body} | _ => {other}"
      let test := if own then test else s!"if {tn} = {tv} then ({test}) else {other}"
      return s!"((Tamarin.actionsOf (A := Action) tr).{q} fun ({tn}, a') => {test})"
    | _ =>
      match gs.findSome? (eqGuard vs) with
      | some (v, t) =>
        let val := termLean (fun w => (scope.lookup w).getD w.name) t
        let n ← binderName scope v
        let dom := match sortGuard (natScope? scope) v.sort with
          | some g => s!"([{val}].filter {g})"
          | none => s!"[{val}]"
        let rest := vs.filter (· != v)
        let sc := (v, n) :: scope
        return s!"({dom}.{q} fun {n} => {← prune q gs rest [v] sc (← guarded q rest sc φ)})"
      | none =>
        match gs.findSome? (patGuard vs) with
        | some (p, t) =>
          -- `p = t` with `t` known: the variables of `p` range over `patternDomain`.
          let val := termLean (fun w => (scope.lookup w).getD w.name) t
          let inner := dedup ((termVars p).filter (fun v => vs.contains v && v.sort != VSort.time))
          let mut sc := scope
          let mut wraps : List (String × String) := []
          for v in inner do
            let n ← binderName sc v
            sc := (v, n) :: sc
            wraps := wraps ++ [(n, patternDomain v p val (natScope? sc) (← acNamesOfEnv))]
          let rest := vs.filter (!inner.contains ·)
          let mut body ← prune q gs rest inner sc (← guarded q rest sc φ)
          for (n, dom) in wraps.reverse do
            body := s!"({dom}.{q} fun {n} => {body})"
          return body
        | none => quant q vs scope φ
  quant (q : String) (vs : List TVar) (scope : List (TVar × String)) (φ : TForm) :
      CommandElabM String := do
    match vs with
    | [] => formBool scope φ
    | v :: rest =>
      let n ← binderName scope v
      let acs ← acNamesOfEnv
      let cands := if natScope? scope then "Tamarin.candidatesN" else "Tamarin.candidates"
      -- The candidates with the sub-sums of user-defined AC symbols (`Tamarin.candidates … acs`).
      let candsOf := fun (c : String) => if acs.isEmpty || natScope? scope then s!"{c} tr Action.args"
        else s!"{c} tr Action.args {bracketList (acs.map String.quote)}"
      let dom := match v.sort, sortGuard (natScope? scope) v.sort with
        | .time, _ => "(List.range tr.length)"
        | _, some g => s!"(({candsOf cands}).filter {g})"
        | _, none => s!"({candsOf cands})"
      let sc := (v, n) :: scope
      return s!"({dom}.{q} fun {n} => {← prune q (guards q φ) rest [v] sc (← quant q rest sc φ)})"

/-! ## The arguments of an action, and an action in Tamarin syntax -/

/-- The commands that define `Action.args` (an action's arguments: the candidate values of the
    Boolean checks are sub-values of the arguments of a trace's actions) and `Action.spthy` (an
    action in Tamarin syntax, to compare replayed traces with Tamarin's). `ns` is the theory's
    Lean name. -/
def actionPrintTexts (ns : String) (actions : List (String × Nat)) : CommandElabM (List String) := do
  let actionCases ← actions.mapM fun (a, n) => do
    let c ← esc a
    let xs := (List.range n).map (fun i => s!"x{i+1}")
    return s!"  | .{c}{String.join (xs.map (" " ++ ·))} => {a.quote} ++ \"(\" ++ \", \".intercalate " ++
      bracketList (xs.map (s!"Tamarin.spthyOf " ++ ·)) ++ " ++ \")\"\n"
  let argCases ← actions.mapM fun (a, n) => do
    let c ← esc a
    let xs := (List.range n).map (fun i => s!"x{i+1}")
    return s!"  | .{c}{String.join (xs.map (" " ++ ·))} => {bracketList xs}\n"
  -- Inside `def Action.f`, `Action` would mean a user action named `Action`; hence `_root_`.
  return [
    ("/-- The arguments of an action. -/\ndef Action.args : _root_." ++ ns ++
    ".Action → List DY.Bytes" ++
    (if actions.isEmpty then " := fun a => nomatch a" else "\n" ++ String.join argCases)),
    ("/-- An action in Tamarin syntax. -/\ndef Action.spthy : _root_." ++ ns ++
    ".Action → String" ++
    (if actions.isEmpty then " := fun a => nomatch a" else "\n" ++ String.join actionCases))]

end Tamarin.Elab
