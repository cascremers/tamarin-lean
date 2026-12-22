/-
  `KD` premises and deconstruction chains (Tamarin's `solvePremise` for `KD` facts and
  `solveChain` in `Goals.hs`; [Meier] §8.4.2, [CSF] §V-C).

  * `kdPremiseStep`: a `KD` premise `(i, v)` is reached by a chain from the `KD(t)`
    conclusion of a new `IRecv` node `vl` (premise `Out(t)`), for a fresh `t`. In a
    dependency graph, the `KD` conclusions come from `IRecv` and from rules whose first
    premise is `KD` (the destruction rules), which the theory's rules are checked to
    satisfy (`kdShape`); following first premises back must end at an `IRecv` node
    (`kd_chain`, by induction on node positions).
  * `chainStep`: a chain `c ⇝ p` is a direct edge (the conclusion unifies with the
    premise), or an edge from `c` into the first premise of a new node `j`, whose first conclusion
    continues the chain (`(j, 0) ⇝ p`); that conclusion must be a `KD` fact, as chains
    start at `KD` conclusions (so `Coerce` never extends a chain). As for premise goals, the certificate lists the
    cases it follows, and every other rule must fail to unify at its first premise. A chain that
    cannot reach the target by preservation of the head symbol closes directly.

  Unification is the checker's unifier: the direct edge and every extension give one system
  for each unifier of its answer.
-/
import TamarinCertCore.Merge

namespace Tamarin.Cert

open Tamarin.Semantics

set_option linter.unusedSimpArgs false

def System.addChain (Γ : System) (e : NodePos × NodePos) : System := { Γ with chains := e :: Γ.chains }
def System.eraseChain (Γ : System) (e : NodePos × NodePos) : System :=
  { Γ with chains := Γ.chains.erase e }

/-- The shape of `IRecv`: `[ Out(x) ] --> [ !KD(x) ]`. -/
def isIrecvShape (r : NRule) : Bool :=
  r.ref == .irecv && r.rule.premises == [outFact vx] && r.rule.actions == [] && r.rule.conclusions == [kdFact vx]

/-- The first premise is a `KD` fact. -/
def kdFirst (r : NRule) : Bool :=
  match r.rule.premises with
  | p :: _ => p.name == "KD" && p.persistent
  | [] => false

/-- Every `KD` conclusion is the only conclusion of its rule, persistent with one argument,
    and the rule is `IRecv` or has a `KD` first premise. -/
def kdShape (ND : NDSpec) (T : Theory) : Bool :=
  (dgRules ND T).all (fun r => r.rule.conclusions.all (fun c =>
    c.name != "KD" || (c.persistent && c.args.length == 1 && r.rule.conclusions.length == 1 &&
      (isIrecvShape r || kdFirst r))))

/-- The node `vl : IRecv` with message variable `y`. -/
def irecvNode (vl : TimepointVar) (y : Var) : Node :=
  ⟨vl, .irecv, [outFact (.var y)], [], [kdFact (.var y)]⟩

variable {FN PN : Type} [PubConst PN] {ND : NDSpec}

theorem System.holds_addChain {sig : Signature} {dg : DGraph FN PN} {θ : Valuation FN PN}
    {Γ : System} {e : NodePos × NodePos} (h : Γ.Holds dg sig θ)
    (he : ∃ k l, AtNode θ e.1.1 k ∧ AtNode θ e.2.1 l ∧ dg.Chain (k, e.1.2) (l, e.2.2)) :
    (Γ.addChain e).Holds dg sig θ :=
  { nodes := h.nodes, edges := h.edges, less := h.less, formulas := h.formulas
    disjs := h.disjs
    chains := fun e' he' => by
      rcases List.mem_cons.1 he' with rfl | he'
      · exact he
      · exact h.chains e' he' }

theorem System.holds_eraseChain {sig : Signature} {dg : DGraph FN PN} {θ : Valuation FN PN}
    {Γ : System} {e : NodePos × NodePos} (h : Γ.Holds dg sig θ) : (Γ.eraseChain e).Holds dg sig θ :=
  { nodes := h.nodes, edges := h.edges, less := h.less, formulas := h.formulas
    disjs := h.disjs
    chains := fun e' he' => h.chains e' (List.mem_of_mem_erase he') }

theorem System.varsT_eraseChain {Γ : System} {e : NodePos × NodePos} {t : TimepointVar}
    (h : t ∈ (Γ.eraseChain e).varsT) : t ∈ Γ.varsT := by
  simp only [System.varsT, System.eraseChain, List.mem_append, List.mem_map, List.mem_flatMap] at h ⊢
  rcases h with ((((h | h) | ⟨e', he', ht⟩) | h) | h) | h
  · exact .inl (.inl (.inl (.inl (.inl h))))
  · exact .inl (.inl (.inl (.inl (.inr h))))
  · exact .inl (.inl (.inl (.inr ⟨e', List.mem_of_mem_erase he', ht⟩)))
  · exact .inl (.inl (.inr h))
  · exact .inl (.inr h)
  · exact .inr h

/-! ## Chains in dependency graphs -/

omit [PubConst PN] in
/-- Chains start at `KD` conclusions. -/
theorem chain_conc {dg : DGraph FN PN} {c p : Nat × Nat} (h : dg.Chain c p) :
    ∃ m, dg.conc c = some ⟨"KD", true, [m]⟩ := by
  cases h with
  | edge hc _ => exact ⟨_, hc⟩
  | step hc _ _ => exact ⟨_, hc⟩

/-! ## A head symbol that cannot change along a chain

Some reductions can be repeated arbitrarily often, for example rerandomizing
a signature. If every possible extension preserves its head, the chain cannot
lead to a different head or a name. Check this against the whole rule table.
-/

namespace ChainHead

/-- The first argument starts with this symbol. -/
def starts (f : FunctionSymbolName) (q : Semantics.Fact TheoryTerm) : Bool :=
  match q.args with
  | .app g _ :: _ => g == f
  | _ => false

/-- No instance can be a KD fact with head symbol `f`. -/
def excludes (f : FunctionSymbolName) (q : Semantics.Fact TheoryTerm) : Bool :=
  q.name != "KD" || match q.args with
  | .app g _ :: _ => g != f
  | .var x :: _ => x.sort == .fresh || x.sort == .pub
  | .pub _ :: _ => true
  | _ => false

def closed (f : FunctionSymbolName) (rs : List NRule) : Bool :=
  rs.all fun r => r.rule.conclusions.all fun q =>
    q.name != "KD" || starts f q || r.rule.premises.all (excludes f)

def clash (rs : List NRule) (fc fp : Semantics.Fact TheoryTerm) : Bool :=
  match fc.args with
  | .app f _ :: _ => excludes f fp && closed f rs
  | _ => false

private def Has (f : FunctionSymbolName) (q : SFact FN PN) : Prop :=
  ∃ args tail, q.args = .app f args :: tail

private theorem starts_has {f : FunctionSymbolName} {q : Semantics.Fact TheoryTerm}
    (h : starts f q = true) (S : ACSyms) (θ : GSubst FN PN) : Has f (q.instC S θ) := by
  unfold starts at h
  split at h
  · rename_i g args tail he
    have hgf : g = f := by simpa using h
    subst hgf
    obtain ⟨as, ha, _⟩ := cnApp_root S g ((args.map (Term.inst θ)).map (cn S))
    exact ⟨as, tail.map (fun t => cn S (t.inst θ)), by
      simp only [Semantics.Fact.instC, he, List.map_cons, Term.inst_app, cn_app, ha]⟩
  · cases h

private theorem excludes_not {f : FunctionSymbolName} {q : Semantics.Fact TheoryTerm}
    {sig : Signature} {θ : GSubst FN PN} (hs : θ.RespectsSorts sig)
    (h : excludes f q = true) (hn : q.name = "KD") (S : ACSyms) :
    ¬ Has f (q.instC S θ) := by
  rintro ⟨as, tail, he⟩
  simp only [excludes, hn, bne_self_eq_false, Bool.false_or] at h
  split at h
  · rename_i g args t hq
    obtain ⟨as', ha, _⟩ := cnApp_root S g ((args.map (Term.inst θ)).map (cn S))
    simp only [Semantics.Fact.instC, hq, List.map_cons, Term.inst_app, cn_app, ha,
      List.cons.injEq, Term.app.injEq] at he
    exact (bne_iff_ne.1 h) he.1.1
  · rename_i x t hq
    have hx := hs x
    simp only [Bool.or_eq_true, beq_iff_eq] at h
    rcases h with h | h <;> rw [h] at hx <;> obtain ⟨n, hn⟩ := hx <;>
      simp [Semantics.Fact.instC, hq, Term.inst_var, hn, cn_pub, cn_fresh] at he
  · rename_i _ _ hq
    simp [Semantics.Fact.instC, hq, Term.inst_pub, cn_pub] at he
  · cases h

private theorem along {f : FunctionSymbolName} {T : Theory} {dg : DGraph FN PN}
    (hdg : dg.IsDGMod ND T) (hc : closed f (dgRules ND T) = true) {c p : Nat × Nat}
    (ch : dg.Chain c p) {a b : SFact FN PN} (ha : dg.conc c = some a)
    (hb : dg.prem p = some b) (hs : Has f a) : b.name = "KD" ∧ Has f b := by
  induction ch generalizing a with
  | edge h e =>
    obtain ⟨_, q, hq, hq'⟩ := hdg.dg1 _ e
    rw [ha] at h hq
    rw [hb] at hq'
    cases hq; cases hq'; cases h
    exact ⟨rfl, hs⟩
  | @step c p j m h e ch ih =>
    obtain ⟨_, q, hq, hq'⟩ := hdg.dg1 _ e
    rw [ha] at h hq
    cases hq; cases h
    obtain ⟨m', hm⟩ := chain_conc ch
    apply ih hm hb
    simp only [DGraph.prem, Option.bind_eq_some_iff] at hq'
    obtain ⟨g, hg, hpre⟩ := hq'
    obtain ⟨r, hr, θ, hθ, rfl⟩ := hdg.inst g (List.mem_of_getElem? hg)
    simp only [DGraph.conc, hg, Option.bind_some, NRule.instC, List.getElem?_map,
      Option.map_eq_some_iff] at hm hpre
    obtain ⟨pre, hp, hep⟩ := hpre
    obtain ⟨post, ho, heo⟩ := hm
    have H := List.all_eq_true.1 (List.all_eq_true.1 hc r hr) post (List.mem_of_getElem? ho)
    have hn : post.name = "KD" := congrArg Semantics.Fact.name heo
    simp only [hn, bne_self_eq_false, Bool.false_or, Bool.or_eq_true] at H
    rcases H with H | H
    · rw [← heo]; exact starts_has H _ _
    · rw [← hep] at hs
      exact (excludes_not hθ (List.all_eq_true.1 H pre (List.mem_of_getElem? hp))
        (congrArg Semantics.Fact.name hep) _ hs).elim

theorem clash_false {T : Theory} {dg : DGraph FN PN} {θ : GSubst FN PN}
    (hdg : dg.IsDGMod ND T) (hθ : θ.RespectsSorts T.sig) {c p : Nat × Nat}
    (ch : dg.Chain c p) {fc fp : Semantics.Fact TheoryTerm}
    (ha : dg.conc c = some (fc.instC (sigSyms T.sig) θ))
    (hb : dg.prem p = some (fp.instC (sigSyms T.sig) θ))
    (h : clash (dgRules ND T) fc fp = true) : False := by
  unfold clash at h
  split at h
  · rename_i f args tail he
    obtain ⟨hex, hc⟩ := (Bool.and_eq_true _ _).mp h
    have hs : starts f fc = true := by simp [starts, he]
    obtain ⟨hn, hb⟩ := along hdg hc ch ha hb (starts_has hs _ _)
    exact excludes_not hθ hex hn _ hb
  · cases h

end ChainHead

omit [PubConst PN] in
/-- A chain to the first premise of node `j` extends by an edge from the `KD` conclusion `(j, 0)`
    of that node. -/
theorem chain_append {dg : DGraph FN PN} {c q p : Nat × Nat} (h : dg.Chain c q)
    (hq0 : q.2 = 0) (hq : ∃ m, dg.conc (q.1, 0) = some ⟨"KD", true, [m]⟩)
    (he : ((q.1, 0), p) ∈ dg.edges) : dg.Chain c p := by
  induction h with
  | @edge c q m hc hcq =>
    obtain ⟨m', hm⟩ := hq
    have eq : q = (q.1,0) := Prod.ext rfl hq0
    exact .step hc (eq ▸ hcq) (.edge hm he)
  | step hc hcj _ ih => exact .step hc hcj (ih hq0 hq he)

/-- The source of the edge into a premise of the graph (DG1, DG2). -/
theorem prem_source {T : Theory} {dg : DGraph FN PN} (hdg : dg.IsDGMod ND T) {k v : Nat}
    {f : SFact FN PN} (hf : dg.prem (k, v) = some f) :
    ∃ k' u g, ((k', u), (k, v)) ∈ dg.edges ∧ k' < k ∧ dg.nodes[k']? = some g ∧
      ∃ r ∈ dgRules ND T, ∃ ρ : Semantics.GSubst FN PN, ρ.RespectsSorts T.sig ∧ g = r.instC (sigSyms T.sig) ρ ∧
      ∃ c, r.rule.conclusions[u]? = some c ∧ c.instC (sigSyms T.sig) ρ = f := by
  obtain ⟨e, he, he2⟩ := hdg.dg2 _ _ hf
  obtain ⟨hlt, f', hc, hp⟩ := hdg.dg1 e he
  rw [he2, hf] at hp
  cases hp
  obtain ⟨⟨k', u⟩, e2⟩ := e
  simp only at he2 hlt hc
  subst he2
  simp only [DGraph.conc, Option.bind_eq_some_iff] at hc
  obtain ⟨g, hg, hcu⟩ := hc
  obtain ⟨r, hr, ρ, hρ, hgr⟩ := hdg.inst _ (List.mem_of_getElem? hg)
  refine ⟨k', u, g, he, hlt, hg, r, hr, ρ, hρ, hgr, ?_⟩
  rw [hgr] at hcu
  simp only [NRule.instC, List.getElem?_map, Option.map_eq_some_iff] at hcu
  exact hcu

/-- **Every `KD` premise is reached by a chain from an `IRecv` node.** -/
theorem kd_chain {T : Theory} {dg : DGraph FN PN} (hdg : dg.IsDGMod ND T) (hshape : kdShape ND T = true) :
    ∀ k v (f : SFact FN PN), dg.prem (k, v) = some f → f.name = "KD" → f.persistent = true →
      ∃ l r ρ, r ∈ dgRules ND T ∧ isIrecvShape r = true ∧ (ρ : Semantics.GSubst FN PN).RespectsSorts T.sig ∧
        dg.nodes[l]? = some (r.instC (sigSyms T.sig) ρ) ∧ dg.Chain (l, 0) (k, v) := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
  intro v f hf hn hp
  obtain ⟨k', u, g, he, hlt, hg, r, hr, ρ, hρ, hgr, c, hc, hce⟩ := prem_source hdg hf
  have hcmem : c ∈ r.rule.conclusions := List.mem_of_getElem? hc
  have hsh := List.all_eq_true.1 (List.all_eq_true.1 hshape r hr) c hcmem
  have hcn : c.name = "KD" := by rw [← hn, ← hce]; rfl
  simp only [hcn, bne_self_eq_false, Bool.false_or, Bool.and_eq_true, beq_iff_eq,
    Bool.or_eq_true] at hsh
  obtain ⟨⟨⟨hcp, hca⟩, hlen⟩, hkind⟩ := hsh
  have hu : u = 0 := by
    have : u < r.rule.conclusions.length := by
      rcases Nat.lt_or_ge u r.rule.conclusions.length with h | h
      · exact h
      · rw [List.getElem?_eq_none h] at hc; cases hc
    omega
  subst hu
  -- the conclusion is `KD(m)` for one message `m`
  have hconc : ∃ m, dg.conc (k', 0) = some ⟨"KD", true, [m]⟩ := by
    obtain ⟨cn, cp, cargs⟩ := c
    simp only at hcn hcp hca
    subst hcn hcp
    match cargs, hca with
    | [t], _ =>
      refine ⟨cn (sigSyms T.sig) (t.inst ρ), ?_⟩
      simp only [DGraph.conc, hg, Option.bind_some, hgr, NRule.instC, List.getElem?_map, hc,
        Option.map_some, Semantics.Fact.instC, List.map_cons, List.map_nil]
  rcases hkind with hirecv | hfirst
  · exact ⟨k', r, ρ, hr, hirecv, hρ, hgr ▸ hg, by
      obtain ⟨m, hm⟩ := hconc
      exact .edge hm he⟩
  · -- a rule whose first premise is `KD`: follow it back
    unfold kdFirst at hfirst
    split at hfirst
    · rename_i p ps hps
      simp only [Bool.and_eq_true, beq_iff_eq] at hfirst
      have hprem : dg.prem (k', 0) = some (p.instC (sigSyms T.sig) ρ) := by
        simp [DGraph.prem, hg, hgr, NRule.instC, hps]
      obtain ⟨l, r', ρ', hr', hirr, hρ', hgl, hch⟩ :=
        ih k' hlt 0 _ hprem (by simp [Semantics.Fact.instC, hfirst.1]) (by simp [Semantics.Fact.instC, hfirst.2])
      exact ⟨l, r', ρ', hr', hirr, hρ', hgl, chain_append hch rfl hconc he⟩
    · cases hfirst

/-! ## `KD` premises -/

/-- A `KD` premise of node `i` (premise `v`): a new node `vl : IRecv` with message
    variable `y`, and the chain `(vl, 0) ⇝ (i, v)`. `ks` is `kdShape ND T`, computed once per
    check. -/
def kdPremiseStep (ks : Bool) (i : TimepointVar) (v : Nat) (vl : TimepointVar) (y : Var) (Γ : System) :
    Option (List System) :=
  match Γ.nodes.find? (·.id == i) with
  | none => none
  | some n =>
    match n.premises[v]? with
    | none => none
    | some f =>
      if ks = true ∧ f.name = "KD" ∧ f.persistent = true ∧ Γ.freshTime vl = true ∧
          y.sort = .msg ∧ y ∉ Γ.varsM then
        some [(Γ.addNode (irecvNode vl y)).addChain ((vl, 0), (i, v))]
      else none

theorem kdPremiseStep_complete {T : Theory} {ks : Bool} {i : TimepointVar} {v : Nat}
    {vl : TimepointVar} {y : Var} {Γ : System} {Γs : List System} (hks : ks = kdShape ND T)
    (h : kdPremiseStep ks i v vl y Γ = some Γs) : Complete FN PN ND T Γ Γs := by
  subst hks
  intro dg θ hM
  unfold kdPremiseStep at h
  split at h
  · cases h
  · rename_i n hn
    have hnmem : n ∈ Γ.nodes := List.mem_of_find?_eq_some hn
    have hnid : n.id = i := by simpa using List.find?_some hn
    split at h
    · cases h
    · rename_i f hf
      split at h
      · rename_i hc
        obtain ⟨hshape, hfn, hfp, hvl, hys, hyf⟩ := hc
        rw [System.freshTime_iff] at hvl
        cases h
        obtain ⟨k, hk, hgk⟩ := hM.holds.nodes n hnmem
        have hprem : dg.prem (k, v) = some (f.instC (sigSyms T.sig) θ.msg) := by
          simp [DGraph.prem, hgk, Node.inst, List.getElem?_map, hf]
        obtain ⟨l, r, ρ, hr, hirr, hρ, hgl, hch⟩ :=
          kd_chain hM.normal.toIsDGMod hshape k v _ hprem (by simp [Semantics.Fact.instC, hfn])
            (by simp [Semantics.Fact.instC, hfp])
        simp only [isIrecvShape, Bool.and_eq_true, beq_iff_eq] at hirr
        obtain ⟨⟨⟨href, hprems⟩, hacts⟩, hconcs⟩ := hirr
        let x : Var := ⟨"x", .msg⟩
        have hvars : r.vars = [x, x] := by
          simp [NRule.vars, hprems, hacts, hconcs, factVars, outFact, kdFact, vx, Term.vars_var, Term.vars_pub, Term.vars_app, x]
        have hren : RenOk Γ r [(x, y)] := by
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
          · intro z hz; rw [hvars] at hz; simp at hz; simp [hz]
          · intro p hp; simp at hp; subst hp; rw [hvars]; simp
          · simp
          · simp
          · intro p hp; simp at hp; subst hp; simp [x, hys]
          · intro p hp; simp at hp; subst hp; exact hyf
        obtain ⟨hM', _, _, hι⟩ := Model.addNode hM hgl hρ rfl hren (j := vl) (fun h => absurd h hvl)
        have hnode : Node.ofRule vl r [(x, y)] = irecvNode vl y := by
          simp [Node.ofRule, irecvNode, href, hprems, hacts, hconcs, outFact, kdFact, vx,
            Semantics.Fact.substF, Term.substF, renM, assoc, x]
        rw [hnode] at hM'
        let θ' := extVal θ ρ [(x, y)] vl ((l + 1 : Nat) : Rat)
        have hiΓ : i ∈ Γ.varsT := hnid ▸ System.mem_varsT_node hnmem
        have hk' : AtNode θ' i k := by
          show (if i = vl then ((l + 1 : Nat) : Rat) else θ.time i) = _
          simp only [show ¬ i = vl from fun e => hvl (e ▸ hiΓ), ↓reduceIte]
          rw [← hnid]; exact hk
        have hl' : AtNode θ' vl l := by
          show (if vl = vl then ((l + 1 : Nat) : Rat) else θ.time vl) = _
          simp
        exact ⟨_, List.mem_singleton_self _, θ',
          { hM' with holds := System.holds_addChain hM'.holds ⟨l, k, hl', hk', hch⟩ }, hι⟩
      · cases h

/-! ## Chain goals -/

/-- The direct case of a chain `c ⇝ p`: an edge, and the conclusion unifies with the
    premise. -/
def chainDirectWith {α : Type} (emit : System → Subst → α)
    (U : Unifier) (Γ : System) (c p : NodePos) (fc fp : Semantics.Fact TheoryTerm) : Option (List α) :=
  unifyInWith emit U ((Γ.eraseChain (c, p)).addEdge (c, p)) fc fp

def chainDirect := chainDirectWith System.applySubst

/-- An extension of a chain `c ⇝ p`: a new node `j`, an instance of rule `ri` whose premise
    `pu` receives an edge from `c` and unifies with it, and the chain `(j, 0) ⇝ p`. -/
def chainExtRW {α : Type} (emit : System → Subst → α)
    (U : Unifier) (Γ : System) (vm : List Var) (vt : List TimepointVar)
    (c p : NodePos) (fc : Semantics.Fact TheoryTerm)
    (r : NRule) (D : List Disj) (pu : Nat) (j : TimepointVar) (ren : List (Var × Var)) : Option (List α) :=
  match r.rule.premises[pu]? with
  | none => none
  | some q =>
    -- the chain continues from the first conclusion, which must be a `KD` fact
    if (r.rule.conclusions[0]?).any (fun f => f.name == "KD") = false then some []
    else if RenOkIn vm r.vars ren ∧ j ∉ vt then
      unifyInWith emit U (((((Γ.eraseChain (c, p)).addNode (Node.ofRule j r ren)).addEdge (c, (j, pu))).addChain
        ((j, 0), p)).addDisjs D) (q.substF (renM ren)) fc
    else none

/-- `chainExtRW` with the system's variables (a step that tries many cases computes them
    once and calls `chainExtRW`). -/
def chainExtR (U : Unifier) (Γ : System) (c p : NodePos) (fc : Semantics.Fact TheoryTerm)
    (r : NRule) (D : List Disj) (pu : Nat) (j : TimepointVar) (ren : List (Var × Var)) : Option (List System) :=
  chainExtRW System.applySubst U Γ Γ.varsM Γ.varsT c p fc r D pu j ren

/-- The extension of a certificate's case: the new node is an instance of the case's rule or
    pattern (`rs` is `dgRules ND T`, given by the step). -/
def chainExtPWith {α : Type} (emit : System → Subst → α)
    (U : Unifier) (T : Theory) (rs : List NRule) (Γ : System) (vm : List Var) (vt : List TimepointVar)
    (c p : NodePos) (fc : Semantics.Fact TheoryTerm) (d : RuleCase) : Option (List α) :=
  match d.pat T rs with
  | none => none
  | some (r, D) => chainExtRW emit U Γ vm vt c p fc r D d.idx d.node d.ren

def chainExtP := chainExtPWith System.applySubst

/-- A candidate (rule, premise) that gives no extension: its premise has another name, kind
    or arity than the chain's conclusion, or the extension with the checker's own names has
    no unifier. `rs` is `dgRules ND T`, `vm` and `vt` the system's variables, given by the
    step. -/
def chainExtDead (U : Unifier) (rs : Array NRule) (vm : List Var) (vt : List TimepointVar)
    (Γ : System) (c p : NodePos) (fc : Semantics.Fact TheoryTerm) (cand : Nat × Nat) : Bool :=
  match rs[cand.1]? with
  | some r =>
    (match r.rule.premises[cand.2]? with
      | some q => (factEqs q fc).isNone
      | none => false) ||
    isDead (chainExtRW System.applySubst U Γ vm vt c p fc r [] cand.2 ⟨"†"⟩ (autoRen r))
  | none => false

/-- A candidate (rule, premise) whose rule's nodes take no edge from the chain's start node,
    a node of the rule `cr` (`ne cr r`, with `ne` the deduction's `NDSpec.noEdge`: Tamarin's
    `forbiddenEdge` in `solveChain`). -/
def chainExtForbidden (rs : Array NRule) (ne : RuleRef → RuleRef → Bool) (cr : RuleRef)
    (cand : Nat × Nat) : Bool :=
  match rs[cand.1]? with
  | some r => ne cr r.ref
  | none => false

/-- The cases of a chain goal: the direct one, if the certificate follows it, then the
    extensions. -/
def chainCases (U : Unifier) (T : Theory) (rs : List NRule) (Γ : System)
    (vm : List Var) (vt : List TimepointVar) (c p : NodePos) (fc fp : Semantics.Fact TheoryTerm)
    (direct : Bool) (cases : List RuleCase) : Option (List System) :=
  let es := (cases.mapM (fun d =>
    liveSys (chainExtP U T rs Γ vm vt c p fc d))).map List.flatten
  if direct then
    match liveSys (chainDirect U Γ c p fc fp), es with
    | some Γd, some es => some (Γd ++ es)
    | _, _ => none
  else es

theorem chainCases_spec {U : Unifier} {T : Theory} {rs : List NRule} {Γ : System} {c p : NodePos}
    {fc fp : Semantics.Fact TheoryTerm}
    {direct : Bool} {cases : List RuleCase} {Γs : List System}
    (h : chainCases U T rs Γ Γ.varsM Γ.varsT c p fc fp direct cases = some Γs) :
    (direct = true →
      ∃ l, liveSys (chainDirect U Γ c p fc fp) = some l ∧ ∀ Γ' ∈ l, Γ' ∈ Γs) ∧
    (∀ d ∈ cases, ∃ l,
      liveSys (chainExtP U T rs Γ Γ.varsM Γ.varsT c p fc d) = some l ∧
        ∀ Γ' ∈ l, Γ' ∈ Γs) := by
  unfold chainCases at h
  cases direct with
  | false =>
    refine ⟨fun h' => (by cases h'), fun d hd => mapM_flatten_mem h hd⟩
  | true =>
    simp only [ite_true] at h
    split at h
    · rename_i Γd es hd hes
      cases h
      refine ⟨fun _ => ?_, fun d hdm => ?_⟩
      · exact ⟨Γd, hd, fun Γ' hΓ' => List.mem_append_left _ hΓ'⟩
      · obtain ⟨l, hf, hsub⟩ := mapM_flatten_mem hes hdm
        exact ⟨l, hf, fun Γ' hΓ' => List.mem_append_right _ (hsub Γ' hΓ')⟩
    · cases h

/-- Solve the chain goal `c ⇝ p`. `direct` says whether the certificate follows the
    direct case, which must fail otherwise or be an edge that the deduction forbids (`ne`,
    `NDSpec.noEdge`, between the rules of the two nodes); `cases` lists the extensions it
    follows. Every other candidate for the first premise gives no case or is forbidden. If this test fails,
    check for an impossible chain by preservation of its head symbol. -/
def chainStep (U : Unifier) (T : Theory) (rs : List NRule) (ne : RuleRef → RuleRef → Bool)
    (c p : NodePos) (direct : Bool)
    (cases : List RuleCase) (Γ : System) : Option (List System) :=
  match Γ.nodes.find? (·.id == c.1), Γ.nodes.find? (·.id == p.1) with
  | some nc, some np =>
    match nc.conclusions[c.2]?, np.premises[p.2]? with
    | some fc, some fp =>
      -- (the system's variables, computed once for all candidates; `rs` is `dgRules ND T`,
      -- computed once per check)
      let rules := rs.toArray
      let vm := Γ.varsM
      let vt := Γ.varsT
      if (c, p) ∈ Γ.chains ∧
          (direct = true ∨ ne nc.ref np.ref = true ∨ isDead (chainDirect U Γ c p fc fp) = true) ∧
          (∀ cand ∈ candidates rules (·.rule.premises), cand.2 = 0 →
            (∃ d ∈ cases, d.covers rules cand) ∨ chainExtForbidden rules ne nc.ref cand = true ∨
              chainExtDead U rules vm vt Γ c p fc cand = true) then
        chainCases U T rs Γ vm vt c p fc fp direct cases
      else if (c, p) ∈ Γ.chains ∧ ChainHead.clash rs fc fp = true then some []
      else none
    | _, _ => none
  | _, _ => none

/-- **An extension of a chain through a new node is sound**: in a model of the system with
    the chain `c ⇝ p` erased, whose graph has an edge from `c` into premise `u` of node `j`,
    an instance of `r`, and a chain from `(j, 0)` to `p`, the extension `chainExtR` by the
    rule's premise `q` has a case with a model. -/
theorem chainExtR_sound {T : Theory} {Γ : System} {c p : NodePos} {fc : Semantics.Fact TheoryTerm}
    {nc np : Node} {dg : DGraph FN PN} {θ : Valuation FN PN} {U : Unifier} (hU : U.Sound FN PN T.sig)
    (hM0 : Model ND T (Γ.eraseChain (c, p)) dg θ)
    (hncm : nc ∈ Γ.nodes) (hncid : nc.id = c.1) (hnpm : np ∈ Γ.nodes) (hnpid : np.id = p.1)
    (hfcv : ∀ x ∈ factVars fc, x ∈ Γ.varsM)
    {k l j u : Nat} {g : GInst FN PN} (hk : AtNode θ c.1 k) (hl : AtNode θ p.1 l)
    (hedge : ((k, c.2), (j, u)) ∈ dg.edges) (hg : dg.nodes[j]? = some g)
    (hrest : dg.Chain (j, 0) (l, p.2))
    {r : NRule} {ρ : Semantics.GSubst FN PN} {q : Semantics.Fact TheoryTerm}
    {D : List Disj} {jn : TimepointVar} {ren : List (Var × Var)} {res : List System}
    (hρ : ρ.RespectsSorts T.sig) (hgr : g = r.instC (sigSyms T.sig) ρ)
    (hq : r.rule.premises[u]? = some q)
    (hqe : q.instC (sigSyms T.sig) ρ = fc.instC (sigSyms T.sig) θ.msg)
    (hD : ∀ θ' : Semantics.GSubst FN PN, (∀ x, IrreducibleMod T.sig.acEquations T.sig.rewriteRules (θ' x)) →
      (∀ x ∈ r.vars, (renM ren x).inst θ' = ρ x) → ∀ E ∈ D, ∃ A ∈ E.alts, A.Holds T.sig θ')
    (hres : chainExtR U Γ c p fc r D u jn ren = some res) :
    ∃ Γ' ∈ res, ∃ θ' : Valuation FN PN, Model ND T Γ' dg θ' ∧
      Γ'.iface.val (sigSyms T.sig) θ' = Γ.iface.val (sigSyms T.sig) θ := by
  unfold chainExtR chainExtRW at hres
  simp only [hq] at hres
  have hkd0 : (r.rule.conclusions[0]?).any (fun f => f.name == "KD") = true := by
    obtain ⟨m', hm'⟩ := chain_conc hrest
    simp only [DGraph.conc, hg, Option.bind_some, hgr, NRule.instC,
      List.getElem?_map, Option.map_eq_some_iff] at hm'
    obtain ⟨f0, hf0, hf0e⟩ := hm'
    rw [hf0]
    have : f0.name = "KD" := by
      have := congrArg Semantics.Fact.name hf0e
      simpa [Semantics.Fact.instC] using this
    simp [this]
  rw [hkd0] at hres
  simp only [Bool.true_eq_false, ↓reduceIte] at hres
  split at hres
  · rename_i hok
    obtain ⟨hren, hjn⟩ := hok
    have hren0 : RenOk (Γ.eraseChain (c, p)) r ren := hren
    obtain ⟨hMn, hold, hrv, hι⟩ := Model.addNode hM0 hg hρ hgr hren0 (j := jn)
      (fun h => absurd (System.varsT_eraseChain h) hjn)
    let θ' := extVal θ ρ ren jn ((j + 1 : Nat) : Rat)
    have hcΓ : c.1 ∈ Γ.varsT := hncid ▸ System.mem_varsT_node hncm
    have hpΓ : p.1 ∈ Γ.varsT := hnpid ▸ System.mem_varsT_node hnpm
    have hkc' : AtNode θ' c.1 k := by
      show (if c.1 = jn then ((j + 1 : Nat) : Rat) else θ.time c.1) = _
      simp only [show ¬ c.1 = jn from fun e => hjn (e ▸ hcΓ), ↓reduceIte]; exact hk
    have hlp' : AtNode θ' p.1 l := by
      show (if p.1 = jn then ((j + 1 : Nat) : Rat) else θ.time p.1) = _
      simp only [show ¬ p.1 = jn from fun e => hjn (e ▸ hpΓ), ↓reduceIte]; exact hl
    have hj' : AtNode θ' jn j := by
      show (if jn = jn then ((j + 1 : Nat) : Rat) else θ.time jn) = _
      simp
    have hh2 : ((((Γ.eraseChain (c, p)).addNode (Node.ofRule jn r ren)).addEdge
        (c, (jn, u))).addChain ((jn, 0), p)).Holds dg T.sig θ' :=
      System.holds_addChain (System.holds_addEdge hMn.holds ⟨k, j, hkc', hj', hedge⟩)
        ⟨j, l, hj', hlp', hrest⟩
    have hM2 : Model ND T (((((Γ.eraseChain (c, p)).addNode (Node.ofRule jn r ren)).addEdge
        (c, (jn, u))).addChain ((jn, 0), p)).addDisjs D) dg θ' :=
      Model.addDisjs { hMn with holds := hh2 } (hD _ hMn.nf hrv)
    have hqm : q ∈ r.rule.premises := List.mem_of_getElem? hq
    have heq : (q.substF (renM ren)).instC (sigSyms T.sig) θ'.msg =
        fc.instC (sigSyms T.sig) θ'.msg := by
      rw [Fact.instC_ren q (fun x hx => hrv x (factVars_sub_rule (.inl hqm) hx)), hqe]
      exact Fact.instC_congr_vars fc (fun x hx => (hold x (hfcv x hx)).symm)
    obtain ⟨Γ', hres', θ'', hM', -, hι'⟩ := unifyIn_sound hM2 hU heq hres
    exact ⟨Γ', hres', θ'', hM', hι'.trans hι⟩
  · cases hres

theorem chainStep_complete {T : Theory} {rs : List NRule} {ne : RuleRef → RuleRef → Bool}
    {c p : NodePos} {direct : Bool}
    {cases : List RuleCase} {Γ : System} {Γs : List System} {U : Unifier}
    (hfr : EqFacts FN PN T.sig) (hU : U.Sound FN PN T.sig) (hrs : rs = dgRules ND T)
    (hne : ne = ND.noEdge T.sig) (h : chainStep U T rs ne c p direct cases Γ = some Γs) :
    Complete FN PN ND T Γ Γs := by
  subst hrs hne
  intro dg θ hM
  unfold chainStep at h
  split at h
  · rename_i nc np hnc hnp
    have hncm : nc ∈ Γ.nodes := List.mem_of_find?_eq_some hnc
    have hncid : nc.id = c.1 := by simpa using List.find?_some hnc
    have hnpm : np ∈ Γ.nodes := List.mem_of_find?_eq_some hnp
    have hnpid : np.id = p.1 := by simpa using List.find?_some hnp
    split at h
    · rename_i fc fp hfc hfp
      dsimp only at h
      split at h
      · rename_i hc
        obtain ⟨hcp, hdir, hcov⟩ := hc
        have hM0 : Model ND T (Γ.eraseChain (c, p)) dg θ :=
          { hM with holds := System.holds_eraseChain hM.holds }
        obtain ⟨k, l, hk, hl, hch⟩ := hM.holds.chains _ hcp
        obtain ⟨kc, hkc, hgc⟩ := hM.holds.nodes nc hncm
        obtain ⟨kp, hkp, hgp⟩ := hM.holds.nodes np hnpm
        rw [hncid] at hkc; rw [hnpid] at hkp
        have := atNode_inj hk hkc; subst this
        have := atNode_inj hl hkp; subst this
        have hnoe := ND.noEdge_of_cond T.sig dg hM.normal.cond
        have hconc : dg.conc (k, c.2) = some (fc.instC (sigSyms T.sig) θ.msg) := by
          simp [DGraph.conc, hgc, Node.inst, List.getElem?_map, hfc]
        have hfcv : ∀ x ∈ factVars fc, x ∈ Γ.varsM :=
          fun x hx => System.mem_varsM_node hncm (.inr (.inr (List.mem_of_getElem? hfc))) hx
        have hspec := chainCases_spec h
        cases hch with
        | edge _ hedge =>
          -- the direct case
          have hprem : dg.prem (l, p.2) = some (fp.instC (sigSyms T.sig) θ.msg) := by
            simp [DGraph.prem, hgp, Node.inst, List.getElem?_map, hfp]
          obtain ⟨_, f', hc1, hp1⟩ := hM.normal.dg1 _ hedge
          rw [hconc] at hc1; rw [hprem] at hp1
          have heq : fc.instC (sigSyms T.sig) θ.msg = fp.instC (sigSyms T.sig) θ.msg :=
            (Option.some.inj hc1).trans (Option.some.inj hp1).symm
          have hh1 : ((Γ.eraseChain (c, p)).addEdge (c, p)).Holds dg T.sig θ :=
            System.holds_addEdge hM0.holds ⟨k, l, hk, hl, hedge⟩
          have hM1 : Model ND T ((Γ.eraseChain (c, p)).addEdge (c, p)) dg θ := { hM0 with holds := hh1 }
          rcases hdir with hsome | hforb | hdead
          · obtain ⟨ld, hlive, hsub⟩ := hspec.1 hsome
            obtain ⟨Γ3, hΓ3, θ', hM', -, hι⟩ := unifyIn_sound hM1 hU heq (liveSys_eq hlive)
            exact ⟨Γ3, hsub Γ3 hΓ3, θ', hM', hι⟩
          · -- an edge that the deduction forbids
            have := hnoe _ hedge _ _ hgc hgp
            simp only [Node.inst] at this
            rw [this] at hforb; cases hforb
          · obtain ⟨Γ3, hΓ3, _⟩ := unifyIn_sound hM1 hU heq (isDead_eq hdead)
            cases hΓ3
        | @step _ _ j m _ hedge hrest =>
          -- an extension through a new node
          obtain ⟨_, f', hc1, hp1⟩ := hM.normal.dg1 _ hedge
          rw [hconc] at hc1
          cases hc1
          simp only at hp1
          simp only [DGraph.prem, Option.bind_eq_some_iff] at hp1
          obtain ⟨g, hg, hgu⟩ := hp1
          obtain ⟨r, hr, ρ, hρ, hgr⟩ := hM.normal.inst _ (List.mem_of_getElem? hg)
          obtain ⟨ri, hri⟩ := mem_dgRules_index hr
          have hgu' := hgu
          rw [hgr] at hgu'
          simp only [NRule.instC, List.getElem?_map, Option.map_eq_some_iff] at hgu'
          obtain ⟨q, hq, hqe⟩ := hgu'
          have hext := fun {r ρ q D jn ren res} =>
            chainExtR_sound (r := r) (ρ := ρ) (q := q) (D := D) (jn := jn) (ren := ren) (res := res)
              hU hM0 hncm hncid hnpm hnpid hfcv hk hl hedge hg hrest
          rcases hcov _ (mem_candidates (part := (·.rule.premises)) hri hq) rfl with
            ⟨d, hd, hdc⟩ | hforb | hdead
          · obtain ⟨le, hcase, hsub⟩ := hspec.2 d hd
            have hcase := liveSys_eq hcase
            unfold chainExtP chainExtPWith at hcase
            split at hcase
            · cases hcase
            · rename_i r' D hpat
              obtain ⟨ρ', hρ', hinst, hprems, -, -, hDs⟩ := RuleCase.pat_witness hfr hpat hdc hri hρ
              obtain ⟨q', hq', hq'eq⟩ := hprems 0 q hq
              rw [hdc.1] at hcase
              obtain ⟨Γ3, hΓ3, θ', hM'⟩ := hext hρ' (hgr.trans hinst) hq' (hq'eq.trans hqe) hDs hcase
              exact ⟨Γ3, hsub Γ3 hΓ3, θ', hM'⟩
          · -- a rule whose nodes take no edge from the start node
            unfold chainExtForbidden at hforb
            simp only [List.getElem?_toArray, hri] at hforb
            have := hnoe _ hedge _ _ hgc hg
            simp only [Node.inst, hgr, NRule.instC] at this
            rw [this] at hforb; cases hforb
          · unfold chainExtDead at hdead
            simp only [List.getElem?_toArray, hri, hq, Bool.or_eq_true] at hdead
            rcases hdead with hname | hdead
            · rw [factEqs_of_instC_eq hqe] at hname
              cases hname
            have hres : chainExtR U Γ c p fc r [] 0 ⟨"†"⟩ (autoRen r) = some [] := isDead_eq hdead
            obtain ⟨Γ3, hΓ3, _⟩ := hext hρ hgr hq hqe (fun _ _ _ E hE => by cases hE) hres
            cases hΓ3
      · split at h
        · rename_i hclash
          obtain ⟨k, l, hk, hl, hch⟩ := hM.holds.chains _ hclash.1
          obtain ⟨kc, hkc, hgc⟩ := hM.holds.nodes nc hncm
          obtain ⟨kp, hkp, hgp⟩ := hM.holds.nodes np hnpm
          rw [hncid] at hkc; rw [hnpid] at hkp
          have := atNode_inj hk hkc; subst this
          have := atNode_inj hl hkp; subst this
          exact (ChainHead.clash_false hM.normal.toIsDGMod hM.sorts hch
            (fc := fc) (fp := fp)
            (by simp [DGraph.conc, hgc, Node.inst, List.getElem?_map, hfc])
            (by simp [DGraph.prem, hgp, Node.inst, List.getElem?_map, hfp]) hclash.2).elim
        · cases h
    · cases h
  · cases h

end Tamarin.Cert
