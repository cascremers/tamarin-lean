/-
  The `theory` command, part 11 of 13: lemmas for proofs (the "kits"). Proof support; not part
  of what a theory means.

  The `theory` command stores, as strings, the text of lemmas that proofs with Bob DyLean's
  methodology use: `T.ruleKit` (per rule: the invariant of each premise, the actions of a
  logged instance, the facts about each fresh value; per function symbol without equations:
  `app` builds a node, injectivity, disjointness; D79) and `T.originKit` (where a stored fact
  comes from, uniqueness of what a fresh value keys; D82, D215, D216). They are not elaborated
  with the theory: a proof file elaborates them on request with `#tamarin_rule_kit` and
  `#tamarin_origin_kit` (`TamarinDyLean/ProtocolProofs/ProofSetup.lean`), after its proof
  setup, since they mention the invariants of facts and proof traces. Every one of them is a
  theorem with a proof: none adds an assumption.

  * `ruleKitTexts`, `termKitTexts`: the texts of `ruleKit`.
  * `OriginInfo`, `originKitTexts`: the texts of `originKit`.
  * `kitSep`: the separator of the texts in the stored strings.
-/
import TamarinDyLean.DSL.Emit

open Lean Elab Command

namespace Tamarin.Elab

/-! ## Lemmas for proofs (D79)

  `#tamarin_rule_kit` (in `TamarinDyLean/ProtocolProofs/ProofSetup.lean`) elaborates these texts in a proof
  file, after the proof setup: they mention the invariants of facts (`FactInv`), proof traces
  and `sig_known`. The `theory` command stores them as `ruleKit`. -/

-- The literal text of this separator is repeated in
-- `TamarinDyLean/ProtocolProofs/ProofSetup.lean` (`text.splitOn "\n\n/- ruleKit -/\n\n"`, three
-- places, and once in an example in a comment): change both together.
/-- The separator of the commands in `ruleKit`. -/
def kitSep : String := "\n\n/- ruleKit -/\n\n"

/-- Per rule: what the invariant of all premises says about premise `k` (`R.prem_k`), the
    actions of a logged instance (`R.act_k`), and the facts about each fresh value `~x`
    (`R.fresh_x`, `R.freshU_x`, `R.isFresh_x`). -/
def ruleKitTexts (ro : RuleOut) (fields : List (TVar × String)) : CommandElabM (List String) := do
  let rn ← esc ro.rule.name
  let frNames ← freshNames ro
  let var := ruleVar rn frNames fields
  let binders := s!"\{σ : {rn}.Vars} \{fr : Vector DY.Bytes {rn}.nFresh}"
  let (cPrems, cActs, _) := ro.code
  let mut out : List String := []
  let mut k := 0
  for f in cPrems do
    if f.name == "Fr" then continue
    let (prem, concl) ← if f.name == "In" then do
        let m := termLean var (f.args.headD (.ident "?"))
        pure (s!"(Tamarin.Prem.linear (Tamarin.LFact.In {m}))", s!"({m}).Publishable tr")
      else do
        let c ← factCtor "Fact" f var
        pure (s!"({if f.persistent then "Tamarin.Prem.persistent" else "Tamarin.Prem.linear"} (Tamarin.LFact.user {c}))",
          s!"Tamarin.FactInv.inv {c} tr")
    out := out ++ [s!"/-- Premise {k} of rule `{ro.rule.name}`, `{factMsr f}`: its invariant (D79). -/\n" ++
      s!"theorem {rn}.prem_{k} {binders} \{tr : ProofTrace}\n" ++
      s!"    (h : ∀ p ∈ {rn}.prems σ fr, DY.PersistentGlobalState.GlobalStateInv.Invariant p.fact tr) :\n" ++
      s!"    {concl} :=\n  h {prem} (by simp [{rn}])"]
    k := k + 1
  let mut j := 0
  for f in cActs do
    let a ← factCtor "Action" f var
    out := out ++ [s!"/-- Action {j} of rule `{ro.rule.name}`, `{factMsr f}`, of a logged instance (D79). -/\n" ++
      s!"theorem {rn}.act_{j} {binders} \{ps : List (Tamarin.Prem Fact)} \{hs : List Nat} \{tr : DY.ExecTrace} \{i : Nat}\n" ++
      s!"    (h : tr.EventLoggedAt (Tamarin.mkInstance {rn}.name ({rn}.actions σ fr) ps hs) i) :\n" ++
      s!"    Tamarin.ActionAt tr i (Tamarin.LAction.user {a}) :=\n  Tamarin.actionAt_of_loggedAt h (by simp [{rn}])"]
    j := j + 1
  for (v, n) in frNames do
    let i := (indexOf? ro.fresh v).getD 0
    let fN ← esc ("fresh_" ++ v.name)
    let fU ← esc ("freshU_" ++ v.name)
    let fI ← esc ("isFresh_" ++ v.name)
    let x := s!"({rn}.{n} fr)"
    let hfr := fun (u : String) => s!"(hfr : ∀ i (hi : i < {rn}.nFresh), fr[i].Invariant tr ∧ " ++
      s!"fr[i].label tr = (L σ i).1 fr[i] ∧ fr[i].HasUsage {u} tr)"
    out := out ++ [s!"/-- The fresh value `{v.sort.pre}{v.name}` of rule `{ro.rule.name}`: its invariant, label and " ++
        s!"usage (`RuleInv`, `RuleInvF`; D79). -/\n" ++
      s!"theorem {rn}.{fN} {binders} \{tr : ProofTrace} \{L : Tamarin.Rule.Vars {rn} → Nat → (DY.Bytes → DY.Label) × DY.Usage}\n" ++
      s!"    {hfr "(L σ i).2"} :\n" ++
      s!"    {x}.Invariant tr ∧ {x}.label tr = (L σ {i}).1 {x} ∧ {x}.HasUsage (L σ {i}).2 tr :=\n" ++
      s!"  hfr {i} (by decide)",
      s!"/-- The fresh value `{v.sort.pre}{v.name}` of rule `{ro.rule.name}`, as `{rn}.{fN}` for `RuleInvU` (D79). -/\n" ++
      s!"theorem {rn}.{fU} {binders} \{tr : ProofTrace} \{L : Tamarin.Rule.Vars {rn} → Nat → (DY.Bytes → DY.Label) × (DY.Bytes → DY.Usage)}\n" ++
      s!"    {hfr "((L σ i).2 fr[i])"} :\n" ++
      s!"    {x}.Invariant tr ∧ {x}.label tr = (L σ {i}).1 {x} ∧ {x}.HasUsage ((L σ {i}).2 {x}) tr :=\n" ++
      s!"  hfr {i} (by decide)",
      s!"/-- The fresh value `{v.sort.pre}{v.name}` of rule `{ro.rule.name}` is the fresh atom of its position (D79). -/\n" ++
      s!"theorem {rn}.{fI} \{fr : Vector DY.Bytes {rn}.nFresh} \{tr : ProofTrace}\n" ++
      s!"    (hfresh : ∀ i (hi : i < {rn}.nFresh), Tamarin.isFresh fr[i] = true ∧ fr[i] = Tamarin.freshAt (tr.length - {rn}.nFresh + i)) :\n" ++
      s!"    Tamarin.isFresh {x} = true ∧ {x} = Tamarin.freshAt (tr.length - {rn}.nFresh + {i}) :=\n" ++
      s!"  hfresh {i} (by decide)"]
  return out

/-! ## Origin lemmas (D82)

  `#tamarin_origin_kit` (in `TamarinDyLean/ProtocolProofs/ProofSetup.lean`) elaborates these texts in a proof
  file, on request (all of them, or the lemmas named and those they use; D216): where a stored
  fact comes from (proved once per rule, D215), the entries of
  a step's premises and conclusions, and the uniqueness of the facts and steps that a fresh value
  keys through linear facts (Tamarin's injective facts, design document §16). The `theory` command
  stores them as `originKit`. -/

/-- A rule, as the origin lemmas see it. -/
structure OriginInfo where
  rn : String
  o : RuleOut
  fields : List (TVar × String)
  frNames : List (TVar × String)

/-- A term with the fresh vector written as `frT`. Natural numbers as in `termLean` (`%1` and
    `%+` are not function symbols of `sig`, `Naturals.lean`; D214). -/
partial def termLeanFr (var : TVar → String) (frT : String) : TTerm → String
  | .letRef r n => s!"({r}.{n} σ {frT})"
  | .app "%1" [] => "Tamarin.natOne"
  | .app "%+" [a, b] => s!"(Tamarin.natPlus {termLeanFr var frT a} {termLeanFr var frT b})"
  | .app f args => s!"(Tamarin.app sig {f.quote} {bracketList (args.map (termLeanFr var frT))})"
  | .tuple ts => s!"(Tamarin.tuple sig {bracketList (ts.map (termLeanFr var frT))})"
  | t => termLean var t

def OriginInfo.term (i : OriginInfo) (frT : String) (t : TTerm) : String :=
  termLeanFr (fun v => match i.frNames.lookup v with
    | some n => s!"({i.rn}.{n} {frT})"
    | none => s!"σ.{(i.fields.lookup v).getD v.name}") frT t

def OriginInfo.prems (i : OriginInfo) : List TFact := i.o.code.1.filter (·.name != "Fr")
def OriginInfo.concs (i : OriginInfo) : List TFact := i.o.code.2.2.filter (·.name != "Out")

def OriginInfo.factText (i : OriginInfo) (frT : String) (f : TFact) : CommandElabM String := do
  let args := f.args.map (i.term frT)
  let c := s!"Fact.{← esc f.name}"
  return if args.isEmpty then c else s!"({c} {" ".intercalate args})"

def OriginInfo.premText (i : OriginInfo) (frT : String) (f : TFact) : CommandElabM String := do
  if f.name == "In" then return s!"(Tamarin.LFact.In {i.term frT (f.args.headD (.ident "?"))})"
  return s!"(Tamarin.LFact.user {← i.factText frT f})"

/-- `h.2.2.1`: the projection of conjunct `k` of `n`. -/
def conjProj (h : String) (n k : Nat) : String :=
  if n ≤ 1 then h else h ++ String.join (List.replicate k ".2") ++ (if k + 1 < n then ".1" else "")

/-- `Or.inr (Or.inr (Or.inl x))`: injection `d` of `n` disjuncts (with `Or.`: the expected type is
    `OriginKit.originOf …`, a disjunction only after unfolding). -/
def disjInj (n d : Nat) (x : String) : String :=
  if n ≤ 1 then x else
  let inner := if d + 1 < n then s!"(Or.inl {x})" else x
  (List.range (min d (n - 1))).foldl (fun acc _ => s!"(Or.inr {acc})") inner

/-- The justification of a key: the step's fresh value `R.x` (index `j`), or a linear premise
    (index `gi`, linear index `li`) of a fact `G` unique by argument `k'`. -/
inductive KeyJust where
  | fresh (n : String) (j : Nat)
  | prem (gi li : Nat) (G : String) (k' : Nat)

def originKitTexts (infos : List OriginInfo) : CommandElabM (List String) := do
  let hdr := "set_option linter.unusedSimpArgs false in\nset_option linter.unusedVariables false in\n"
  let esT := "{es : List (Tamarin.Entry Fact Action)}"
  -- The facts, with their arities, in order of occurrence.
  let mut facts : List (String × Nat) := []
  for i in infos do
    for f in i.prems ++ i.concs do
      if f.name != "In" && !facts.any (·.1 == f.name) then facts := facts ++ [(f.name, f.args.length)]
  -- The producers of each fact: (rule index, conclusion index, fact).
  let producers := fun (F : String) => Id.run do
    let mut out : List (Nat × Nat × TFact × OriginInfo) := []
    let mut ri := 0
    for i in infos do
      let mut c := 0
      for f in i.concs do
        if f.name == F then out := out ++ [(ri, c, f, i)]
        c := c + 1
      ri := ri + 1
    return out
  let mut out : List String := []
  -- Origin lemmas (D82), with one case analysis per rule rather than one per fact and rule
  -- (D215): `OriginKit.originOf es u f` says where a stored `f` comes from, by its fact symbol
  -- (for `F(a…)`, the conclusion of `origin_F`); `OriginKit.rule_R` proves it for each conclusion of a
  -- step of rule `R` (by unfolding `R`, without `simp`: the disjunct of the conclusion holds by
  -- `rfl`); `OriginKit.all` combines the rules (`Tamarin.fact_origin_rules`), and `origin_F` is
  -- `OriginKit.all` at `F`.
  let mut concls : List (String × Nat × String × String × List (Nat × Nat)) := []
  for (F, n) in facts do
    let Fc ← esc F
    let as := (List.range n).map (s!"a{·}")
    let fa := if n == 0 then s!"Fact.{Fc}" else s!"(Fact.{Fc} {" ".intercalate as})"
    let ps := producers F
    let mut disj : List String := []
    for (_, c, f, i) in ps do
      let frT := s!"(Tamarin.freshVec p.length {i.rn}.nFresh)"
      let eqs := (f.args.zip as).map fun (t, a) => s!" ∧ {i.term frT t} = {a}"
      disj := disj ++ [s!"(∃ (p : List (Tamarin.Entry Fact Action)) (σ : {i.rn}.Vars) (hs : List Nat),\n" ++
        s!"      Tamarin.StepAt rules es p {i.rn} σ hs ∧ u = p.length + {i.rn}.nFresh + 1 + {c}{String.join eqs})"]
    let concl := if disj.isEmpty then "False" else " ∨\n    ".intercalate disj
    concls := concls ++ [(F, n, fa, concl, ps.map fun (ri, c, _) => (ri, c))]
  unless facts.isEmpty do
    let alts ← concls.mapM fun (F, n, _, concl, _) => do
      let Fc ← esc F
      let pat := if n == 0 then s!"Fact.{Fc}" else s!"Fact.{Fc} {" ".intercalate ((List.range n).map (s!"a{·}"))}"
      return s!"  | {pat} =>\n    {concl}"
    out := out ++ [hdr ++
      "/-- **Where a stored fact comes from** (D82, D215): for `F(a…)`, the conclusion of `origin_F`. -/\n" ++
      "def OriginKit.originOf (es : List (Tamarin.Entry Fact Action)) (u : Nat) : Fact → Prop\n" ++
      "\n".intercalate alts]
    let mut ruleLemmas : List String := []
    let mut ri := 0
    for i in infos do
      let rN := s!"OriginKit.{← esc ("rule_" ++ i.o.rule.name)}"
      ruleLemmas := ruleLemmas ++ [rN]
      let nc := i.concs.length
      let mut body := "  intro p σ hs c hc h\n"
      if nc == 0 then
        body := body ++ "  exact absurd (hc : c < 0) (Nat.not_lt_zero c)"
      else
        body := body ++ s!"  match c, (hc : c < {nc}) with"
        let mut c := 0
        for f in i.concs do
          let ps := ((concls.find? (·.1 == f.name)).map (·.2.2.2.2)).getD []
          let d := (ps.findIdx? (· == (ri, c))).getD 0
          let wit := "⟨p, σ, hs, h, rfl" ++ String.join (List.replicate f.args.length ", rfl") ++ "⟩"
          body := body ++ s!"\n  | {c}, _ => exact {disjInj ps.length d wit}"
          c := c + 1
      out := out ++ [hdr ++
        s!"/-- The conclusions of a step of rule `{i.o.rule.name}`: where they are stored, and their origin (D82, D215). -/\n" ++
        s!"theorem {rN} {esT} : Tamarin.ConcsOrigin rules es (OriginKit.originOf es) {i.rn} := by\n" ++ body]
      ri := ri + 1
    let allT := if ruleLemmas.isEmpty then "trivial" else s!"⟨{", ".intercalate ruleLemmas}, trivial⟩"
    -- One conjunct per rule, nested: Lean's default recursion depth (512) elaborates about 200.
    out := out ++ [hdr ++ s!"set_option maxRecDepth {512 + 8 * infos.length} in\n" ++
      "/-- **Where a stored fact comes from** (D82, D215): `OriginKit.originOf`, from the rules one by one. -/\n" ++
      s!"theorem OriginKit.all {esT} (hes : Tamarin.ReachableE rules es) \{u : Nat} \{f : Fact}\n" ++
      "    (hu : es[u]? = some (.st (.user f))) : OriginKit.originOf es u f :=\n" ++
      s!"  Tamarin.fact_origin_rules (rules := rules) (es := es) (O := OriginKit.originOf es)\n    {allT} hes hu"]
  for (F, n, fa, concl, _) in concls do
    let as := (List.range n).map (s!"a{·}")
    let binders := if n == 0 then "" else s!" \{{" ".intercalate as} : DY.Bytes}"
    out := out ++ [hdr ++
      s!"/-- **Where a stored `{F}` comes from** (D82): the step of a rule that concludes it. -/\n" ++
      s!"theorem {← esc ("origin_" ++ F)} {esT} (hes : Tamarin.ReachableE rules es) \{u : Nat}{binders}\n" ++
      s!"    (hu : es[u]? = some (.st (.user {fa}))) :\n    {concl} :=\n  OriginKit.all hes hu"]
  -- The entries of a step's premises and conclusions.
  for i in infos do
    let frT := s!"(Tamarin.freshVec p.length {i.rn}.nFresh)"
    let m := i.prems.length
    let us := ", ".intercalate ((List.range m).map (s!"u{·}"))
    let bnd := s!"{esT} \{p : List (Tamarin.Entry Fact Action)} \{σ : {i.rn}.Vars} \{hs : List Nat}\n" ++
      s!"    (h : Tamarin.StepAt rules es p {i.rn} σ hs)"
    let mut k := 0
    for f in i.prems do
      let prem := s!"({if f.persistent then "Tamarin.Prem.persistent" else "Tamarin.Prem.linear"} {← i.premText "fr" f})"
      out := out ++ [hdr ++
        s!"/-- Premise {k} of rule `{i.o.rule.name}`, `{factMsr f}`: where it is stored, from the hypotheses of\n" ++
        "    `RuleInvP` (pass `hst` for `tr.erase`; D81, D82). -/\n" ++
        s!"theorem {i.rn}.storedPrem_{k} \{σ : {i.rn}.Vars} \{fr : Vector DY.Bytes {i.rn}.nFresh} \{hs : List Nat} \{T : DY.ExecTrace}\n" ++
        s!"    (hlen : hs.length = ({i.rn}.prems σ fr).length)\n" ++
        s!"    (hst : ∀ q ∈ ({i.rn}.prems σ fr).zip hs, (T.at? q.2 : Option (Tamarin.StE Fact)) = some ⟨q.1.fact⟩) :\n" ++
        s!"    ∃ i, (T.at? i : Option (Tamarin.StE Fact)) = some ⟨{← i.premText "fr" f}⟩ := by\n" ++
        s!"  have hln : hs.length = {m} := by rw [hlen]; simp [{i.rn}]\n" ++
        s!"  match hs, hln, hlen, hst with\n  | [{us}], _, _, hst => exact ⟨u{k}, hst ({prem}, u{k}) (by simp [{i.rn}])⟩"]
      out := out ++ [hdr ++
        s!"/-- Premise {k} of a step of rule `{i.o.rule.name}`, `{factMsr f}`, is stored before it (D82). -/\n" ++
        s!"theorem {i.rn}.premAt_{k} {bnd} :\n    ∃ u, u < p.length ∧ es[u]? = some (.st {← i.premText frT f}) := by\n" ++
        s!"  have hln : hs.length = {m} := by have := h.checks.1; simpa [{i.rn}] using this\n" ++
        s!"  match hs, hln, h with\n  | [{us}], _, h =>\n" ++
        s!"    obtain ⟨h1, h2⟩ := h.prem _ (List.getElem_mem (n := {k}) (by simp [{i.rn}]))\n" ++
        s!"    simp only [{i.rn}, List.zip_cons_cons, List.zip_nil_right, List.getElem_cons_zero, List.getElem_cons_succ,\n" ++
        "      Tamarin.Prem.fact] at h1 h2\n    exact ⟨_, h1, h2⟩"]
      k := k + 1
    let mut c := 0
    for f in i.concs do
      out := out ++ [hdr ++
        s!"/-- Conclusion {c} of a step of rule `{i.o.rule.name}`, `{factMsr f}`, and its position (D82). -/\n" ++
        s!"theorem {i.rn}.concAt_{c} {bnd} :\n" ++
        s!"    es[p.length + {i.rn}.nFresh + 1 + {c}]? = some (.st (.user {← i.factText frT f})) := by\n" ++
        s!"  have := h.conc {c} (by simp [{i.rn}])\n" ++
        s!"  simp only [{i.rn}, List.getElem_cons_succ, List.getElem_cons_zero] at this\n  exact this"]
      c := c + 1
  -- Uniqueness (a fixpoint): `F` is unique by argument `k` if one conclusion of one rule
  -- concludes it, with `k` the rule's fresh value or a variable at the key of a linear premise
  -- that is unique.
  let mut uniq : List (String × Nat) := []
  let mut stepDone : List (Nat × String) := []
  let mut changed := true
  while changed do
    changed := false
    for (F, n) in facts do
      let ps := producers F
      unless ps.length == 1 do continue
      let some (ri, _, f, i) := ps.head? | continue
      for k in List.range n do
        if uniq.contains (F, k) then continue
        let some (.var v) := f.args[k]? | continue
        let just? : Option KeyJust := Id.run do
          if let some nm := i.frNames.lookup v then return some (.fresh nm ((indexOf? i.o.fresh v).getD 0))
          let mut gi := 0
          let mut li := 0
          for g in i.prems do
            if !g.persistent && g.name != "In" then
              let mut k' := 0
              for t in g.args do
                if let .var w := t then
                  if w == v && uniq.contains (g.name, k') then return some (.prem gi li g.name k')
                k' := k' + 1
            if !g.persistent then li := li + 1
            gi := gi + 1
          return none
        let some just := just? | continue
        let key := (match just with | .fresh nm _ => nm | .prem .. => (i.fields.lookup v).getD v.name)
        -- `key` may be escaped already (a SAPIC variable `«x.1»`): escape the name once.
        let uName ← esc ("unique_" ++ (key.replace "«" "").replace "»" "")
        unless stepDone.contains (ri, key) do
          stepDone := stepDone ++ [(ri, key)]
          let bnd := s!"{esT} (hes : Tamarin.ReachableE rules es) (hl : Tamarin.LinearE es)\n" ++
            s!"    \{p p' : List (Tamarin.Entry Fact Action)} \{σ σ' : {i.rn}.Vars} \{hs hs' : List Nat}\n" ++
            s!"    (h1 : Tamarin.StepAt rules es p {i.rn} σ hs) (h2 : Tamarin.StepAt rules es p' {i.rn} σ' hs')"
          match just with
          | .fresh nm j =>
            out := out ++ [hdr ++
              s!"/-- **Two steps of rule `{i.o.rule.name}` with the same fresh value `{v.sort.pre}{v.name}` are one step** (D82). -/\n" ++
              s!"theorem {i.rn}.{uName} {bnd}\n" ++
              s!"    (hk : {i.rn}.{nm} (Tamarin.freshVec p.length {i.rn}.nFresh) = {i.rn}.{nm} (Tamarin.freshVec p'.length {i.rn}.nFresh)) :\n" ++
              "    p.length = p'.length := by\n" ++
              s!"  have e1 := Tamarin.freshVec_get p.length {i.rn}.nFresh {j} (by decide)\n" ++
              s!"  have e2 := Tamarin.freshVec_get p'.length {i.rn}.nFresh {j} (by decide)\n" ++
              s!"  have hk' : Tamarin.freshValue (p.length + {j}) 32 = Tamarin.freshValue (p'.length + {j}) 32 := by\n" ++
              "    rw [← e1, ← e2]; exact hk\n" ++
              "  exact (h1.fresh_unique rule_names_nodup h2 (by decide) (by decide) hk').1"]
          | .prem gi li G k' =>
            let m := i.prems.length
            let us := ", ".intercalate ((List.range m).map (s!"u{·}"))
            let vs := ", ".intercalate ((List.range m).map (s!"v{·}"))
            let fv := (i.fields.lookup v).getD v.name
            out := out ++ [hdr ++
              s!"/-- **Two steps of rule `{i.o.rule.name}` with the same `{v.sort.pre}{v.name}` are one step** (D82): they consume\n" ++
              s!"    the same `{G}` (premise {gi}). -/\n" ++
              s!"theorem {i.rn}.{uName} {bnd}\n    (hk : σ.{fv} = σ'.{fv}) : p.length = p'.length := by\n" ++
              s!"  have hln : hs.length = {m} := by have := h1.checks.1; simpa [{i.rn}] using this\n" ++
              s!"  have hln' : hs'.length = {m} := by have := h2.checks.1; simpa [{i.rn}] using this\n" ++
              s!"  match hs, hln, hs', hln', h1, h2 with\n  | [{us}], _, [{vs}], _, h1, h2 =>\n" ++
              s!"    obtain ⟨-, hu⟩ := h1.prem _ (List.getElem_mem (n := {gi}) (by simp [{i.rn}]))\n" ++
              s!"    obtain ⟨-, hv⟩ := h2.prem _ (List.getElem_mem (n := {gi}) (by simp [{i.rn}]))\n" ++
              s!"    simp only [{i.rn}, List.zip_cons_cons, List.zip_nil_right, List.getElem_cons_zero, List.getElem_cons_succ,\n" ++
              "      Tamarin.Prem.fact] at hu hv\n" ++
              "    rw [← hk] at hv\n" ++
              s!"    have huv : u{gi} = v{gi} := {← esc s!"same_{G}_{k'}"} hes hl hu hv\n" ++
              "    subst huv\n" ++
              s!"    exact Tamarin.StepAt.same_of_linear hl h1 h2 (k := {li}) (u := u{gi})\n" ++
              s!"      (by simp [Tamarin.Rule.instAt, Tamarin.mkInstance, {i.rn}, Tamarin.Prem.isLinear])\n" ++
              s!"      (by simp [Tamarin.Rule.instAt, Tamarin.mkInstance, {i.rn}, Tamarin.Prem.isLinear])"]
        let Fc ← esc F
        let as := (List.range n).map (s!"a{·}")
        let bs := (List.range n).map (fun j => if j == k then s!"a{j}" else s!"b{j}")
        let bsB := (List.range n).filter (· != k) |>.map (s!"b{·}")
        let bindB := if bsB.isEmpty then "" else s!" \{{" ".intercalate bsB} : DY.Bytes}"
        out := out ++ [hdr ++
          s!"/-- **A stored `{F}` is unique by its argument {k}** (D82): one step of rule `{i.o.rule.name}` stores it. -/\n" ++
          s!"theorem {← esc s!"same_{F}_{k}"} {esT} (hes : Tamarin.ReachableE rules es) (hl : Tamarin.LinearE es)\n" ++
          s!"    \{u u' : Nat} \{{" ".intercalate as} : DY.Bytes}{bindB}\n" ++
          s!"    (hu : es[u]? = some (.st (.user (Fact.{Fc} {" ".intercalate as}))))\n" ++
          s!"    (hu' : es[u']? = some (.st (.user (Fact.{Fc} {" ".intercalate bs})))) : u = u' := by\n" ++
          s!"  obtain ⟨p, σ, hs, hst, rfl, hf⟩ := {← esc ("origin_" ++ F)} hes hu\n" ++
          s!"  obtain ⟨p', σ', hs', hst', rfl, hf'⟩ := {← esc ("origin_" ++ F)} hes hu'\n" ++
          s!"  have := {i.rn}.{uName} hes hl hst hst' (({conjProj "hf" n k}).trans ({conjProj "hf'" n k}).symm)\n" ++
          "  omega"]
        uniq := uniq ++ [(F, k)]
        changed := true
  return out

/-- Per theory: for each function symbol `f` that no equation has at its root (and that is not
    the multiset union or a Diffie-Hellman symbol), `app` builds a node (`Sym.f`), which is
    injective (`Sym.inj_f`), differs from other such symbols (`Sym.ne_f_g`), from public names
    (`Sym.pub_ne_f`) and from fresh values (`Sym.fresh_ne_f`); with Diffie-Hellman, `Sym.exp`. -/
def termKitTexts (ns : String) (syms : List String) (dh : Bool) : CommandElabM (List String) := do
  let mut out : List String := []
  let lean := fun (f : String) => s!"_root_.Tamarin.app _root_.{ns}.sig {f.quote}"
  for f in syms do
    let n ← esc f
    let (nI, nP, nF) := (← esc ("inj_" ++ f), ← esc ("pub_ne_" ++ f), ← esc ("fresh_ne_" ++ f))
    out := out ++ [
      s!"/-- No equation has `{f}` at its root: `app` builds a node (D79). -/\n" ++
      s!"theorem Sym.{n} (xs : _root_.List _root_.DY.Bytes) : {lean f} xs = _root_.Tamarin.node {f.quote} xs :=\n" ++
      s!"  _root_.Tamarin.app_free _root_.{ns}.sig_known _root_.rfl (by decide)",
      s!"theorem Sym.{nI} \{xs ys : _root_.List _root_.DY.Bytes} (e : {lean f} xs = {lean f} ys) : xs = ys := by\n" ++
      s!"  rw [Sym.{n}, Sym.{n}] at e; exact (_root_.Tamarin.node_inj e).2",
      s!"theorem Sym.{nP} (hbd : _root_.Tamarin.BytesDisjoint) (s : _root_.String) (xs : _root_.List _root_.DY.Bytes) : _root_.Tamarin.pub s ≠ {lean f} xs := by\n" ++
      s!"  rw [Sym.{n}]; intro e; have h := _root_.Tamarin.view_none_of_pub hbd (_root_.Tamarin.isPub_pub s); rw [e, _root_.Tamarin.node_view] at h; cases h",
      s!"theorem Sym.{nF} (hbd : _root_.Tamarin.BytesDisjoint) \{x : _root_.DY.Bytes} (hx : _root_.Tamarin.isFresh x = _root_.Bool.true) (xs : _root_.List _root_.DY.Bytes) :\n" ++
      s!"    x ≠ {lean f} xs := by\n" ++
      s!"  rw [Sym.{n}]; rintro rfl; simp [_root_.Tamarin.isFresh, hbd.rnd_node] at hx"]
  for (f, g) in syms.flatMap (fun f => (syms.dropWhile (· != f)).drop 1 |>.map (f, ·)) do
    out := out ++ [s!"theorem Sym.{← esc ("ne_" ++ f ++ "_" ++ g)} \{xs ys : _root_.List _root_.DY.Bytes} : {lean f} xs ≠ {lean g} ys := by\n" ++
      s!"  rw [Sym.{← esc f}, Sym.{← esc g}]; intro e; exact _root_.absurd (_root_.Tamarin.node_inj e).1 (by tamarin_string_ne)"]
  if dh then
    out := out ++ [s!"/-- Diffie-Hellman exponentiation is `mkExp` (D79). -/\n" ++
      s!"theorem Sym.exp (x e : _root_.DY.Bytes) : {lean "exp"} [x, e] = _root_.Tamarin.mkExp x e := _root_.Tamarin.app_exp _root_.rfl x e"]
  return out

end Tamarin.Elab
