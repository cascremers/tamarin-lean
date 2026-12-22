/-
  Chains through a multiset union (Tamarin's `solveChain`, `Goals.hs:306-321`).

  A chain `c ⇝ p` whose conclusion is `KD(t1 ++ … ++ tn)` (the union's arguments flattened,
  `viewTerm2 → FUnion`) is a direct edge, as for every chain, or continues through ONE new
  node `j` of the union's element rule `_union` (`KD(x ++ y) --> KD(x)`): one case per
  component `ti`, the node `KD(t1 ++ … ++ tn) --> KD(ti)` with the edge from `c` and the
  chain `(j, 0) ⇝ p`. No rule is unified: the node's premise is the chain's conclusion.

  `unionChainStep` is that step, with the condition that makes it complete
  (`unionChainStep_complete`): a node of `_union` concludes an element, no union
  (`DGraph.UnionElem`, a condition of the deduction where the union is constructor-only,
  `NDSpec.unionElem`), so it concludes an element of the flattening of some component
  (`mem_unfoldAC_cn_foldAC`); a component that is not a message variable has itself as the
  only element (`notBin_cn_inst`). A message variable `z` with a `KU(z)` action at a node
  before the chain's start (`known`) has the exact case: then `θ z` is no union in the graph,
  since its elements would have `KU` nodes before `KU(θ z)` (`kuCtor`) and after their `KD`
  node (`kdBeforeKu`), which comes after the chain's start (Tamarin's own
  `allMsgVarsKnownEarlier`). Any other message variable has the loose case (`loose`,
  `unionLooseCase`): the node concludes `KD(e)` for a new variable `e`, and the system gets the
  pending disjunction `elemAlts z e`, "`e` is an element of `z`" (`z = e` or `z = e ++ r`).
  Tamarin's own case (`KD(z)`) is not complete for a fixed graph; this weaker one is: `e` takes
  the hop's conclusion (`unionLooseCase_model`, `elemAltsT_holds`). The steps on that
  disjunction are in `Cert/UnionElem.lean`. Every other rule with a premise must give no
  extension (`chainExtDead`, as for `chainStep`).
-/
import TamarinCertCore.Injective
import TamarinCertCore.DisjFactor

namespace Tamarin.Cert

open Tamarin.Semantics

set_option linter.unusedSimpArgs false

/-! ## The step -/

/-- A binary application of the multiset union. -/
def isUnionApp : TheoryTerm → Bool
  | .app f [_, _] => f == "union"
  | _ => false

/-- The union's element rule `_union`: `[ !KD(x ++ y) ] --> [ !KD(x) ]`
    (`elemRule "_union" "union"`, Tamarin's `mkDUnionRule`), by its parts. -/
def isUnionElemRule (r : NRule) : Bool :=
  r.ref == .destr "_union" && r.rule.premises == [kdFact (.app "union" [vx, vy])] &&
    r.rule.actions == [] && r.rule.conclusions == [kdFact vx]

/-- A component of a union chain at `c`: an application of another symbol than the union, a
    name, a variable of a sort other than *msg*, or a message variable `z` with a pair
    `(z, i)` of `known`: the system has the action `KU(z)` at `i`, before `c`. -/
def unionCompOk (T : Theory) (Γ : System) (c : NodePos) (known : List (Var × TimepointVar)) :
    TheoryTerm → Bool
  | .var z => z.sort != .msg || known.any (fun e => e.1 == z && termOk T.sig (.var z) &&
      entails (sigSyms T.sig) Γ (.action (kuAct (.var z)) e.2) &&
      entails (sigSyms T.sig) Γ (.less e.2 c.1))
  | .app f _ => f != "union"
  | _ => true

/-- A candidate (rule, premise) of a union chain: the union's element rule, or a candidate
    that gives no extension (`chainExtDead`). A rule named `_union` must be the element rule. -/
def unionCandOk (U : Unifier) (rs : Array NRule) (vm : List Var) (vt : List TimepointVar)
    (Γ : System) (c p : NodePos) (fc : Semantics.Fact TheoryTerm) (cand : Nat × Nat) : Bool :=
  match rs[cand.1]? with
  | some r => if r.ref == .destr "_union" then isUnionElemRule r
      else chainExtDead U rs vm vt Γ c p fc cand
  | none => false

/-- The node of a union chain's case: `KD(s) --> KD(t)`, an instance of `_union`. -/
def unionNode (j : TimepointVar) (s t : TheoryTerm) : Node :=
  ⟨j, .destr "_union", [kdFact s], [], [kdFact t]⟩

/-- The case of the component `t`: the node `j : KD(s) --> KD(t)`, the edge from `c` to its
    premise, and the chain from its conclusion to `p`. -/
def unionChainCase (Γ : System) (c p : NodePos) (j : TimepointVar) (s t : TheoryTerm) : System :=
  (((Γ.eraseChain (c, p)).addNode (unionNode j s t)).addEdge (c, (j, 0))).addChain ((j, 0), p)

/-- The local variables of the membership disjunction `elemAltsT`. -/
def elemE : TheoryTerm := .var ⟨"e", .msg⟩
def elemR : TheoryTerm := .var ⟨"r", .msg⟩

/-- "`u` is an element of `t`" as a pending disjunction: `t = u`, or `t = u ++ r` for a local
    `r` (the right sides are over the locals `e`, `r`; `u` is `e` in both alternatives). -/
def elemAltsT (t u : TheoryTerm) : List Alt :=
  [[(t, elemE), (u, elemE)], [(t, .app "union" [elemE, elemR]), (u, elemE)]]

/-- "`e` is an element of `t`", for a message variable `e`. -/
abbrev elemAlts (t : TheoryTerm) (e : Var) : List Alt := elemAltsT t (.var e)

/-- The loose case of a message-variable component `t` (no earlier `KU`): the node concludes
    `KD(e)` for a new variable `e`, with `e` an element of `t` as the disjunction `id`. -/
def unionLooseCase (Γ : System) (c p : NodePos) (j : TimepointVar) (s t : TheoryTerm)
    (e : Var) (id : Nat) : System :=
  let Δ := unionChainCase Γ c p j s (.var e)
  { Δ with disjs := ⟨id, elemAlts t e⟩ :: Δ.disjs }

/-- The entry of `loose` for a message-variable component: its `e` and the disjunction's number. -/
def looseFor (loose : List (Var × Var × Nat)) : TheoryTerm → Option (Var × Nat)
  | .var z => (loose.find? (·.1 == z)).map (·.2)
  | _ => none

/-- A loose entry `(e, id)` for the component `t`: `t` a message variable, `e` a new message
    variable, `id` the number of no disjunction of the system. -/
def looseOk (Γ : System) (vm : List Var) (t : TheoryTerm) (e : Var) (id : Nat) : Bool :=
  match t with
  | .var z => decide (z.sort = .msg ∧ e.sort = .msg ∧ e ≠ z ∧ e ∉ vm ∧ ∀ D ∈ Γ.disjs, D.id ≠ id)
  | _ => false

/-- A component passes with a loose entry (`looseOk`) or, without one, as `unionCompOk`. -/
def unionCompOk' (T : Theory) (Γ : System) (vm : List Var) (c : NodePos)
    (known : List (Var × TimepointVar)) (loose : List (Var × Var × Nat)) (t : TheoryTerm) : Bool :=
  match looseFor loose t with
  | some (e, id) => looseOk Γ vm t e id
  | none => unionCompOk T Γ c known t

/-- The case of the component `t`: loose if it has a loose entry, exact otherwise. -/
def unionCase (Γ : System) (c p : NodePos) (j : TimepointVar) (s : TheoryTerm)
    (loose : List (Var × Var × Nat)) (t : TheoryTerm) : System :=
  match looseFor loose t with
  | some (e, id) => unionLooseCase Γ c p j s t e id
  | none => unionChainCase Γ c p j s t

/-- **Solve the chain goal `c ⇝ p` at a union `KD(s)`** (Tamarin's `solveChain` for
    `FUnion`): the direct case if `direct` (it must fail otherwise), and one case per
    component of `comps`, which is the flattening of `s` up to order (`permBy`), in Tamarin's
    order; `j` is the new node variable, shared by the cases; `known` gives the `KU` actions
    of message-variable components with an exact case (`unionCompOk`), `loose` the new
    variable `e` and disjunction number of the others (`unionLooseCase`: the node concludes an
    element `e` of the component). `rs` is `dgRules ND T`, `ka` `kuActsConcs ND T`, `co`
    `ND.ctorOnly T.sig`, given by the step. -/
def unionChainStep (U : Unifier) (T : Theory) (rs : List NRule) (ka : Bool)
    (co : List FunctionSymbolName) (c p : NodePos) (direct : Bool) (j : TimepointVar)
    (comps : List TheoryTerm) (known : List (Var × TimepointVar)) (loose : List (Var × Var × Nat))
    (Γ : System) : Option (List System) :=
  match Γ.nodes.find? (·.id == c.1), Γ.nodes.find? (·.id == p.1) with
  | some nc, some np =>
    match nc.conclusions[c.2]?, np.premises[p.2]? with
    | some fc, some fp =>
      match kdArg fc with
      | some s =>
        let rules := rs.toArray
        let vm := Γ.varsM
        let vt := Γ.varsT
        if (c, p) ∈ Γ.chains ∧ j ∉ vt ∧ ka = true ∧ "union" ∈ co ∧
            "union" ∈ (sigSyms T.sig).ac ∧ isUnionApp s = true ∧
            permBy (Term.eqv (sigSyms T.sig)) comps (Term.flatN "union" eqvDepth s) = true ∧
            (∀ t ∈ comps, unionCompOk' T Γ vm c known loose t = true) ∧
            (direct = true ∨ isDead (chainDirect U Γ c p fc fp) = true) ∧
            (∀ cand ∈ candidates rules (·.rule.premises), unionCandOk U rules vm vt Γ c p fc cand = true) then
          let us := comps.map (unionCase Γ c p j s loose)
          if direct then (liveSys (chainDirect U Γ c p fc fp)).map (· ++ us) else some us
        else none
      | none => none
    | _, _ => none
  | _, _ => none

/-! ## Flattenings -/

variable {FN PN : Type} [PubConst PN] {ND : NDSpec}

section Flat

variable {S : ACSyms} {AC : List Equation}

omit [PubConst PN] in
/-- **P1**: an element of the flattening of the canonical nested application of a list is an
    element of the flattening of the canonical representative of one of its members. -/
theorem mem_unfoldAC_cn_foldAC {f : FunctionSymbolName} (hf : f ∈ S.ac) :
    ∀ (l : List (Msg FN PN)), l ≠ [] → ∀ z ∈ unfoldAC f (cn S (foldAC f l)),
      ∃ t ∈ l, z ∈ unfoldAC f (cn S t)
  | [], h, _, _ => absurd rfl h
  | [x], _, z, hz => ⟨x, List.mem_singleton_self _, by simpa [foldAC] using hz⟩
  | x :: y :: r, _, z, hz => by
    rw [foldAC_two, cn_app] at hz
    simp only [List.map_cons, List.map_nil] at hz
    rw [unfoldAC_cnApp_ac hf] at hz
    rcases List.mem_append.1 ((pickPerm_perm _).mem_iff.1 hz) with h | h
    · exact ⟨x, List.mem_cons_self .., h⟩
    · obtain ⟨t, ht, htz⟩ := mem_unfoldAC_cn_foldAC hf (y :: r) (by simp) z h
      exact ⟨t, List.mem_cons_of_mem _ ht, htz⟩

omit [PubConst PN] in
/-- **P2**: the canonical representative of a binary application of an AC symbol has the
    first argument's elements among its own. -/
theorem mem_unfoldAC_cn_bin {f : FunctionSymbolName} (hf : f ∈ S.ac) {a b z : Msg FN PN}
    (hz : z ∈ unfoldAC f (cn S a)) : z ∈ unfoldAC f (cn S (.app f [a, b])) := by
  rw [cn_app]
  simp only [List.map_cons, List.map_nil]
  rw [unfoldAC_cnApp_ac hf]
  exact (pickPerm_perm _).mem_iff.2 (List.mem_append_left _ hz)

end Flat

/-- **P3**: the instance of a term that is no message variable and no application of the
    union, under a valuation that respects sorts, has a canonical representative that is no
    binary union: names and natural numbers are none. -/
theorem notBin_cn_inst {sig : Signature} {S : ACSyms} {θ : Semantics.GSubst FN PN}
    (hθ : θ.RespectsSorts sig) {t : TheoryTerm}
    (hv : ∀ z, t = .var z → z.sort ≠ .msg) (ha : ∀ f args, t = .app f args → f ≠ "union") :
    NotBin "union" (cn S (t.inst θ)) := by
  intro a b he
  have hr := cn_root S (t.inst θ)
  rw [he] at hr
  simp only [Msg.root] at hr
  match t, hv, ha, hr with
  | .app f args, _, ha, hr =>
    simp only [Term.inst_app, Msg.root, RootSym.fn.injEq] at hr
    exact ha f args rfl hr.symm
  | .pub q, _, _, hr => simp [Term.inst_pub, Msg.root] at hr
  | .fresh e, _, _, _ => exact e.elim
  | .var z, hv, _, hr =>
    have hz := hθ z
    simp only [Term.inst_var] at hr
    cases hs : z.sort with
    | msg => exact hv z rfl hs
    | fresh =>
      rw [hs] at hz; obtain ⟨n, hn⟩ := hz; rw [hn] at hr; simp [Msg.root] at hr
    | pub =>
      rw [hs] at hz; obtain ⟨q, hq⟩ := hz; rw [hq] at hr; simp [Msg.root] at hr
    | nat =>
      rw [hs] at hz
      generalize θ z = w at hz hr
      cases hz with
      | one => simp [Msg.root] at hr
      | plus _ _ => simp [Msg.root] at hr

/-! ## Membership -/

omit [PubConst PN] in
/-- A subterm of a normal form modulo the axioms is one. -/
theorem irreducibleMod_of_tsub {AC R : List Equation} {u m : Msg FN PN}
    (h : IrreducibleMod AC R m) (hs : Tamarin.Sub u m) : IrreducibleMod AC R u := by
  intro u' he v hv
  obtain ⟨m', hm', hs'⟩ := sub_congr hs he
  obtain ⟨w, hw⟩ := tsub_step hs' hv
  exact h m' hm' w hw

omit [PubConst PN] in
/-- A subterm of a message over the signature is one. -/
theorem built_of_tsub {sig : Signature} {a b : Msg FN PN} (h : Tamarin.Sub a b)
    (hb : b.Built sig) : a.Built sig := by
  induction h with
  | refl => exact hb
  | arg ha _ ih =>
    cases hb with
    | app _ _ _ hargs => exact ih (hargs _ ha)
    | nat _ hnat hn =>
      refine ih (.nat _ hnat ?_)
      cases hn with
      | one => simp at ha
      | plus h1 h2 =>
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl <;> assumption

omit [PubConst PN] in
/-- The nested application of a binary symbol of the signature to messages over it is one. -/
theorem foldAC_built {sig : Signature} {f : FunctionSymbolName} (h2 : sig.hasSym f 2 = true) :
    ∀ l : List (Msg FN PN), l ≠ [] → (∀ x ∈ l, x.Built sig) → (foldAC f l).Built sig
  | [], h, _ => absurd rfl h
  | [x], _, hl => hl x (by simp)
  | x :: y :: r, _, hl => by
    rw [foldAC_two]
    refine .app f _ h2 ?_
    intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · exact hl _ (by simp)
    · exact foldAC_built h2 (y :: r) (by simp) (fun z hz => hl z (List.mem_cons_of_mem _ hz))

/-- **An element of the flattening satisfies the membership disjunction**: the instance of
    `u` is, up to the axioms, an element of the canonical flattening of the instance of `t`, a
    normal form over the signature. -/
theorem elemAltsT_holds {sig : Signature} {θ : Semantics.GSubst FN PN} {t u : TheoryTerm}
    (hac : "union" ∈ (sigSyms sig).ac) (hθ : θ.RespectsSorts sig)
    (hnf : IrreducibleMod sig.acEquations sig.rewriteRules (t.inst θ))
    (hcb : (cn (sigSyms sig) (t.inst θ)).Built sig)
    (hmem : cn (sigSyms sig) (u.inst θ) ∈ unfoldAC "union" (cn (sigSyms sig) (t.inst θ))) :
    ∃ A ∈ elemAltsT t u, A.Holds sig θ := by
  have hax := sigAxioms sig
  generalize hC : cn (sigSyms sig) (t.inst θ) = C at hcb hmem
  generalize hX : cn (sigSyms sig) (u.inst θ) = X at hmem
  have hCt : Semantics.EqE sig.acEquations (t.inst θ) C := hC ▸ eqE_cn hax _
  have huX : Semantics.EqE sig.acEquations (u.inst θ) X := hX ▸ eqE_cn hax _
  have hCnf := hnf.congr hCt
  have hXsub : Tamarin.Sub X C := unfoldAC_tsub "union" C X hmem
  have hXnf := irreducibleMod_of_tsub hCnf hXsub
  have hXb : X.Built sig := built_of_tsub hXsub hcb
  obtain ⟨l1, l2, hl⟩ := List.append_of_mem hmem
  have hperm : (unfoldAC "union" C).Perm (X :: (l1 ++ l2)) := hl ▸ List.perm_middle
  have hfC : Semantics.EqE sig.acEquations C (foldAC "union" (unfoldAC "union" C)) :=
    .symm (foldAC_unfoldAC hax hac C)
  let ve : Var := ⟨"e", .msg⟩
  let vr : Var := ⟨"r", .msg⟩
  have hne : ve ≠ vr := by simp [ve, vr]
  cases hrest : l1 ++ l2 with
  | nil =>
    rw [hrest] at hperm
    have hCX : Semantics.EqE sig.acEquations C X := by
      rw [List.perm_singleton.1 hperm] at hfC; simpa [foldAC] using hfC
    refine ⟨_, List.mem_cons_self .., fun y => if y = ve then X else θ y, ?_, ?_, ?_⟩
    · intro y
      by_cases hy : y = ve
      · show InDomain sig y.sort (if y = ve then X else θ y)
        rw [ite_eq_left hy, hy]; exact hXb
      · show InDomain sig y.sort (if y = ve then X else θ y)
        rw [ite_eq_right hy]; exact hθ y
    · intro p hp y hy
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;>
      · simp only [elemE, Term.vars, List.mem_singleton] at hy
        subst hy; simpa [ve] using hXnf
    · intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · simpa [elemE, Term.inst_var, ve] using hCt.trans hCX
      · simpa [elemE, Term.inst_var, ve] using huX
  | cons y0 rest =>
    rw [hrest] at hperm
    let R := foldAC "union" (y0 :: rest)
    have hCU : Semantics.EqE sig.acEquations C (.app "union" [X, R]) := by
      refine hfC.trans ?_
      rw [← foldAC_two]
      exact foldAC_perm hax hac hperm
    have hUnf := hCnf.congr hCU
    have hRnf : IrreducibleMod sig.acEquations sig.rewriteRules R :=
      irreducibleMod_of_tsub hUnf (.arg (by simp) (.refl _))
    -- `C` is a binary union over the signature
    have hlen : 2 ≤ (unfoldAC "union" C).length := by
      rw [hperm.length_eq]; simp
    obtain ⟨a, b, hab⟩ : ∃ a b, C = .app "union" [a, b] := by
      refine Classical.byContradiction fun hc => ?_
      have hnb : NotBin "union" C := fun a b he => hc ⟨a, b, he⟩
      rw [unfoldAC_of_notBin hnb] at hlen
      simp at hlen
    have h2 : sig.hasSym "union" 2 = true := by
      have key : ∀ m : Msg FN PN, m.Built sig → m = .app "union" [a, b] →
          sig.hasSym "union" 2 = true := by
        intro m hm
        cases hm with
        | app f args hs _ =>
          intro h
          simp only [Semantics.Term.app.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          simpa using hs
        | nat _ _ hn =>
          intro h
          cases hn with
          | one => simp [BuiltinConstant.natOne] at h
          | plus _ _ => simp [BuiltinConstant.natPlus] at h
        | fresh => intro h; cases h
        | pub => intro h; cases h
      exact key C hcb hab
    have hRb : R.Built sig := foldAC_built h2 _ (by simp) (fun z hz =>
      built_of_tsub (unfoldAC_tsub "union" C z (hperm.mem_iff.2 (List.mem_cons_of_mem _ hz))) hcb)
    refine ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..),
      fun y => if y = ve then X else if y = vr then R else θ y, ?_, ?_, ?_⟩
    · intro y
      show InDomain sig y.sort (if y = ve then X else if y = vr then R else θ y)
      by_cases hy : y = ve
      · rw [ite_eq_left hy, hy]; exact hXb
      by_cases hy' : y = vr
      · rw [ite_eq_right hy, ite_eq_left hy', hy']; exact hRb
      · rw [ite_eq_right hy, ite_eq_right hy']; exact hθ y
    · intro p hp y hy
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · have hy' : y = ve ∨ y = vr := by
          simpa [elemE, elemR, Term.vars, Term.varsList, ve, vr] using hy
        show IrreducibleMod _ _ (if y = ve then X else if y = vr then R else θ y)
        rcases hy' with rfl | rfl
        · rw [ite_eq_left rfl]; exact hXnf
        · rw [ite_eq_right hne.symm, ite_eq_left rfl]; exact hRnf
      · simp only [elemE, Term.vars, List.mem_singleton] at hy
        subst hy; simpa [ve] using hXnf
    · intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · simpa [elemE, elemR, Term.inst_var, Term.inst_app, ve, vr, hne.symm] using hCt.trans hCU
      · simpa [elemE, Term.inst_var, ve] using huX

/-- **The membership disjunction gives an element**: if it holds and the instance of `u` is
    no union, then `u`'s instance is an element of the canonical flattening of `t`'s. -/
theorem mem_of_elemAltsT {sig : Signature} {θ : Semantics.GSubst FN PN} {t u : TheoryTerm}
    (hac : "union" ∈ (sigSyms sig).ac)
    (hne : ∀ x y, ¬ Semantics.EqE sig.acEquations (u.inst θ) (.app "union" [x, y]))
    (h : ∃ A ∈ elemAltsT t u, A.Holds sig θ) :
    cn (sigSyms sig) (u.inst θ) ∈ unfoldAC "union" (cn (sigSyms sig) (t.inst θ)) := by
  have hax := sigAxioms sig
  have hnb : NotBin "union" (cn (sigSyms sig) (u.inst θ)) := fun a b he =>
    hne a b (he ▸ eqE_cn hax _)
  obtain ⟨A, hA, ρ, -, -, heq⟩ := h
  simp only [elemAltsT, List.mem_cons, List.not_mem_nil, or_false] at hA
  rcases hA with rfl | rfl
  · have h1 := heq _ (List.mem_cons_self ..)
    have h2 := heq _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    simp only at h1 h2
    rw [cn_eq_of_eqE hax (h1.trans h2.symm), unfoldAC_of_notBin hnb]
    exact List.mem_singleton_self _
  · have h1 := heq _ (List.mem_cons_self ..)
    have h2 := heq _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    simp only [Term.inst_app, List.map_cons, List.map_nil] at h1 h2
    have h3 : Semantics.EqE sig.acEquations (t.inst θ) (.app "union" [u.inst θ, elemR.inst ρ]) :=
      h1.trans (eqE_bin _ h2.symm (.refl _))
    rw [cn_eq_of_eqE hax h3]
    refine mem_unfoldAC_cn_bin hac ?_
    rw [unfoldAC_of_notBin hnb]
    exact List.mem_singleton_self _

/-- **The loose case has every model whose first hop concludes an element of `θ t`**: the new
    variable `e` takes the hop's conclusion. -/
theorem unionLooseCase_model {T : Theory} {Γ : System} {dg : DGraph FN PN} {θ : Valuation FN PN}
    {c p : NodePos} {j : TimepointVar} {s t : TheoryTerm} {e : Var} {id : Nat}
    (hM : Model ND T Γ dg θ) (hac : "union" ∈ (sigSyms T.sig).ac)
    (he : e ∉ Γ.varsM) (hes : e.sort = .msg) (hj : j ∉ Γ.varsT)
    (hsv : ∀ x ∈ s.vars, x ∈ Γ.varsM) (het : e ∉ t.vars)
    (hnf : IrreducibleMod T.sig.acEquations T.sig.rewriteRules (t.inst θ.msg))
    (hcb : (cn (sigSyms T.sig) (t.inst θ.msg)).Built T.sig)
    {k j' l : Nat} {X : Msg FN PN}
    (hk : AtNode θ c.1 k) (hl : AtNode θ p.1 l) (hcΓ : c.1 ∈ Γ.varsT) (hpΓ : p.1 ∈ Γ.varsT)
    (hedge : ((k, c.2), (j', 0)) ∈ dg.edges)
    (hnode : dg.nodes[j']? = some ⟨.destr "_union",
      [⟨"KD", true, [cn (sigSyms T.sig) (s.inst θ.msg)]⟩], [], [⟨"KD", true, [X]⟩]⟩)
    (hXc : cn (sigSyms T.sig) X = X)
    (hch : dg.Chain (j', 0) (l, p.2))
    (hX : X ∈ unfoldAC "union" (cn (sigSyms T.sig) (t.inst θ.msg))) :
    ∃ θ' : Valuation FN PN, Model ND T (unionLooseCase Γ c p j s t e id) dg θ' ∧
      (unionLooseCase Γ c p j s t e id).iface.val (sigSyms T.sig) θ' =
        Γ.iface.val (sigSyms T.sig) θ := by
  let θ' : Valuation FN PN :=
    ⟨fun y => if y = e then X else θ.msg y, fun i => if i = j then ((j' + 1 : Nat) : Rat) else θ.time i⟩
  have hm : ∀ x ∈ Γ.varsM, θ.msg x = θ'.msg x := fun x hx => by
    show _ = if x = e then X else θ.msg x
    rw [ite_eq_right (show ¬ x = e from fun h => he (h ▸ hx))]
  have ht : ∀ i ∈ Γ.varsT, θ.time i = θ'.time i := fun i hi => by
    show _ = if i = j then _ else θ.time i
    rw [ite_eq_right (show ¬ i = j from fun h => hj (h ▸ hi))]
  have hXsub := unfoldAC_tsub "union" _ X hX
  have hXnf : IrreducibleMod T.sig.acEquations T.sig.rewriteRules X :=
    irreducibleMod_of_tsub (hnf.congr (eqE_cn (sigAxioms T.sig) _)) hXsub
  have hXb : X.Built T.sig := built_of_tsub hXsub hcb
  have hsθ : s.inst θ'.msg = s.inst θ.msg :=
    Term.inst_congr_vars s (fun x hx => (hm x (hsv x hx)).symm)
  have htθ : t.inst θ'.msg = t.inst θ.msg :=
    Term.inst_congr_vars t (fun x hx => by
      show (if x = e then X else θ.msg x) = _
      rw [ite_eq_right (show ¬ x = e from fun h => het (h ▸ hx))])
  have heθ : θ'.msg e = X := by show (if e = e then X else θ.msg e) = X; simp
  have hkc' : AtNode θ' c.1 k := by unfold AtNode at hk ⊢; rw [← ht _ hcΓ]; exact hk
  have hlp' : AtNode θ' p.1 l := by unfold AtNode at hl ⊢; rw [← ht _ hpΓ]; exact hl
  have hj' : AtNode θ' j j' := by show (if j = j then _ else θ.time j) = _; simp
  have hold : (Γ.eraseChain (c, p)).Holds dg T.sig θ' :=
    System.holds_congr (θ := θ) (θ' := θ') hm (fun t' ht' => ht t' (System.varsT_eraseChain ht'))
      (System.holds_eraseChain hM.holds)
  have hnode' : dg.nodes[j']? = some ((unionNode j s (.var e)).inst (sigSyms T.sig) θ'.msg) := by
    rw [hnode]
    simp only [Node.inst, unionNode, kdFact, List.map_cons, List.map_nil, Semantics.Fact.instC,
      hsθ, Term.inst_var, heθ, hXc]
  have hΔ : (unionChainCase Γ c p j s (.var e)).Holds dg T.sig θ' :=
    System.holds_addChain (System.holds_addEdge (System.holds_addNode hold ⟨j', hj', hnode'⟩)
      ⟨k, j', hkc', hj', hedge⟩) ⟨j', l, hj', hlp', hch⟩
  have hmem : cn (sigSyms T.sig) ((Term.var e).inst θ'.msg) ∈
      unfoldAC "union" (cn (sigSyms T.sig) (t.inst θ'.msg)) := by
    rw [Term.inst_var, heθ, hXc, htθ]; exact hX
  have hsorts : θ'.RespectsSorts T.sig := fun y => by
    show InDomain T.sig y.sort (if y = e then X else θ.msg y)
    split
    · rename_i hy; subst hy; rw [hes]; exact hXb
    · exact hM.sorts y
  have hnf' : ∀ x, IrreducibleMod T.sig.acEquations T.sig.rewriteRules (θ'.msg x) := fun y => by
    show IrreducibleMod _ _ (if y = e then X else θ.msg y)
    split
    · exact hXnf
    · exact hM.nf y
  have hD := elemAltsT_holds (u := .var e) hac hsorts (htθ ▸ hnf) (htθ ▸ hcb) hmem
  have hMΔ : Model ND T (unionChainCase Γ c p j s (.var e)) dg θ' :=
    ⟨hM.normal, hM.built, hM.admits, hsorts, hnf', hΔ⟩
  refine ⟨θ', Model.addDisjs (D := [⟨id, elemAlts t e⟩]) hMΔ (fun d hd => ?_),
    (System.iface_val_congr hm ht).symm⟩
  rw [List.mem_singleton.1 hd]; exact hD

/-! ## Completeness -/

theorem unionChainStep_spec {U : Unifier} {c p : NodePos} {direct : Bool}
    {comps : List TheoryTerm} {Γ : System} {F : TheoryTerm → System}
    {fc fp : Semantics.Fact TheoryTerm} {Γs : List System}
    (h : (if direct then (liveSys (chainDirect U Γ c p fc fp)).map (· ++ comps.map F)
      else some (comps.map F)) = some Γs) :
    (direct = true → ∃ l, liveSys (chainDirect U Γ c p fc fp) = some l ∧ ∀ Γ' ∈ l, Γ' ∈ Γs) ∧
    (∀ t ∈ comps, F t ∈ Γs) := by
  cases direct with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    cases h
    exact ⟨fun h => (by cases h), fun t ht => List.mem_map_of_mem ht⟩
  | true =>
    simp only [↓reduceIte] at h
    cases hlv : liveSys (chainDirect U Γ c p fc fp) with
    | none => rw [hlv] at h; cases h
    | some l =>
      rw [hlv] at h
      cases h
      exact ⟨fun _ => ⟨l, rfl, fun Γ' h' => List.mem_append_left _ h'⟩,
        fun t ht => List.mem_append_right _ (List.mem_map_of_mem ht)⟩

/-- **The union chain step is complete** (for the deduction `ND`, whose conditions include
    `DGraph.UnionElem` where the union is constructor-only, `NDSpec.unionElem`). -/
theorem unionChainStep_complete {T : Theory} {rs : List NRule} {ka : Bool}
    {co : List FunctionSymbolName} {c p : NodePos} {direct : Bool} {j : TimepointVar}
    {comps : List TheoryTerm} {known : List (Var × TimepointVar)} {loose : List (Var × Var × Nat)}
    {Γ : System} {Γs : List System} {U : Unifier}
    (hfr : EqFacts FN PN T.sig) (hU : U.Sound FN PN T.sig) (hrs : rs = dgRules ND T)
    (hka : ka = kuActsConcs ND T) (hco : co = ND.ctorOnly T.sig)
    (h : unionChainStep U T rs ka co c p direct j comps known loose Γ = some Γs) :
    Complete FN PN ND T Γ Γs := by
  subst hrs hka hco
  intro dg θ hM
  have hax := sigAxioms T.sig
  unfold unionChainStep at h
  split at h
  · rename_i nc np hnc hnp
    have hncm : nc ∈ Γ.nodes := List.mem_of_find?_eq_some hnc
    have hncid : nc.id = c.1 := by simpa using List.find?_some hnc
    have hnpm : np ∈ Γ.nodes := List.mem_of_find?_eq_some hnp
    have hnpid : np.id = p.1 := by simpa using List.find?_some hnp
    split at h
    · rename_i fc fp hfc hfp
      split at h
      · rename_i s hs
        have hfcs : fc = kdFact s := kdArg_spec hs
        dsimp only at h
        split at h
        · rename_i hc
          obtain ⟨hcp, hj, hka, hco, hac, -, hperm, hcomps, hdir, hcand⟩ := hc
          have hspec := unionChainStep_spec h
          have hM0 : Model ND T (Γ.eraseChain (c, p)) dg θ :=
            { hM with holds := System.holds_eraseChain hM.holds }
          obtain ⟨k, l, hk, hl, hch⟩ := hM.holds.chains _ hcp
          obtain ⟨kc, hkc, hgc⟩ := hM.holds.nodes nc hncm
          obtain ⟨kp, hkp, hgp⟩ := hM.holds.nodes np hnpm
          rw [hncid] at hkc; rw [hnpid] at hkp
          have := atNode_inj hk hkc; subst this
          have := atNode_inj hl hkp; subst this
          have hconc : dg.conc (k, c.2) = some (fc.instC (sigSyms T.sig) θ.msg) := by
            simp [DGraph.conc, hgc, Node.inst, List.getElem?_map, hfc]
          have hfcv : ∀ x ∈ factVars fc, x ∈ Γ.varsM :=
            fun x hx => System.mem_varsM_node hncm (.inr (.inr (List.mem_of_getElem? hfc))) hx
          cases hch with
          | edge _ hedge =>
            -- the direct case
            have hprem : dg.prem (l, p.2) = some (fp.instC (sigSyms T.sig) θ.msg) := by
              simp [DGraph.prem, hgp, Node.inst, List.getElem?_map, hfp]
            obtain ⟨_, f', hc1, hp1⟩ := hM.normal.dg1 _ hedge
            rw [hconc] at hc1; rw [hprem] at hp1
            have heq : fc.instC (sigSyms T.sig) θ.msg = fp.instC (sigSyms T.sig) θ.msg :=
              (Option.some.inj hc1).trans (Option.some.inj hp1).symm
            have hM1 : Model ND T ((Γ.eraseChain (c, p)).addEdge (c, p)) dg θ :=
              { hM0 with holds := System.holds_addEdge hM0.holds ⟨k, l, hk, hl, hedge⟩ }
            rcases hdir with hsome | hdead
            · obtain ⟨ld, hlive, hsub⟩ := hspec.1 hsome
              obtain ⟨Γ3, hΓ3, θ', hM', -, hι⟩ := unifyIn_sound hM1 hU heq (liveSys_eq hlive)
              exact ⟨Γ3, hsub Γ3 hΓ3, θ', hM', hι⟩
            · obtain ⟨Γ3, hΓ3, _⟩ := unifyIn_sound hM1 hU heq (isDead_eq hdead)
              cases hΓ3
          | @step _ _ j' m _ hedge hrest =>
            obtain ⟨hlt, f', hc1, hp1⟩ := hM.normal.dg1 _ hedge
            rw [hconc] at hc1
            cases hc1
            simp only at hp1 hlt
            simp only [DGraph.prem, Option.bind_eq_some_iff] at hp1
            obtain ⟨g, hg, hgu⟩ := hp1
            obtain ⟨r, hr, ρ, hρ, hgr⟩ := hM.normal.inst _ (List.mem_of_getElem? hg)
            obtain ⟨ri, hri⟩ := mem_dgRules_index hr
            have hgu' := hgu
            rw [hgr] at hgu'
            simp only [NRule.instC, List.getElem?_map, Option.map_eq_some_iff] at hgu'
            obtain ⟨q, hq, hqe⟩ := hgu'
            have hcd := hcand _ (mem_candidates (part := (·.rule.premises)) hri hq)
            unfold unionCandOk at hcd
            simp only [List.getElem?_toArray, hri] at hcd
            split at hcd
            · -- a node of the union's element rule
              rename_i href
              simp only [isUnionElemRule, Bool.and_eq_true, beq_iff_eq] at hcd href
              obtain ⟨⟨⟨-, hprems⟩, hacts⟩, hconcs⟩ := hcd
              rw [hprems] at hq
              simp only [List.getElem?_cons_zero, Option.some.injEq] at hq
              subst hq
              rw [hfcs] at hqe
              simp only [kdFact, Semantics.Fact.instC, List.map_cons, List.map_nil,
                Semantics.Fact.mk.injEq, List.cons.injEq, and_true, true_and] at hqe
              -- `hqe : cn (union(x, y)ρ) = cn (sθ)`
              let M := cn (sigSyms T.sig) (vx.inst ρ)
              have hgc' : g.conclusions = [⟨"KD", true, [M]⟩] := by
                rw [hgr]; simp [NRule.instC, hconcs, kdFact, Semantics.Fact.instC, M]
              have hgref : g.ref = .destr "_union" := by rw [hgr]; exact href
              have hne : ∀ x y, ¬ Semantics.EqE T.sig.acEquations M (.app "union" [x, y]) :=
                ND.unionElem T.sig dg hco hM.normal.cond g (List.mem_of_getElem? hg) hgref M hgc'
              have hMc : cn (sigSyms T.sig) M = M := cn_idem hax _
              have hMnb : NotBin "union" M := fun a b he => hne a b (he ▸ .refl _)
              -- `M` is an element of the flattening of `cn (sθ)` …
              have hMs : M ∈ unfoldAC "union" (cn (sigSyms T.sig) (s.inst θ.msg)) := by
                rw [← hqe]
                simp only [Term.inst_app, List.map_cons, List.map_nil]
                refine mem_unfoldAC_cn_bin hac ?_
                show M ∈ unfoldAC "union" (cn (sigSyms T.sig) (vx.inst ρ))
                rw [show cn (sigSyms T.sig) (vx.inst ρ) = M from rfl, unfoldAC_of_notBin hMnb]
                exact List.mem_singleton_self _
              -- … so of the flattening of a component's instance
              have hcne : comps ≠ [] := by
                intro he; subst he
                have := permBy_length hperm
                exact Term.flatN_ne_nil _ _ _ (List.length_eq_zero_iff.1 this.symm)
              have hfold : Semantics.EqE T.sig.acEquations
                  (foldAC "union" (comps.map (·.inst θ.msg))) (s.inst θ.msg) :=
                .trans (permBy_fold hax hac θ.msg (fun a b h => Term.eqv_sound hax θ.msg h) hperm)
                  (Term.eqE_flatN hax hac θ.msg eqvDepth s)
              rw [← cn_eq_of_eqE hax hfold] at hMs
              obtain ⟨t', ht', hMt⟩ := mem_unfoldAC_cn_foldAC hac _ (by simpa using hcne) M hMs
              obtain ⟨t, ht, rfl⟩ := List.mem_map.1 ht'
              have hcΓ : c.1 ∈ Γ.varsT := hncid ▸ System.mem_varsT_node hncm
              have hpΓ : p.1 ∈ Γ.varsT := hnpid ▸ System.mem_varsT_node hnpm
              have hct0 := hcomps t ht
              unfold unionCompOk' at hct0
              by_cases hlf' : ∃ e id, looseFor loose t = some (e, id)
              · -- a loose component: the case `unionLooseCase`
                obtain ⟨e, id, hlf⟩ := hlf'
                rw [hlf] at hct0
                have hmemΓs : unionLooseCase Γ c p j s t e id ∈ Γs := by
                  have := hspec.2 t ht; simpa only [unionCase, hlf] using this
                match t, hct0, hmemΓs, hMt with
                | .var z, hct0, hmemΓs, hMt =>
                  simp only [looseOk, decide_eq_true_eq] at hct0
                  obtain ⟨hzs, hes, hez, he, -⟩ := hct0
                  have hzb : (θ.msg z).Built T.sig := by
                    have := hM.sorts z; rw [hzs] at this; exact this
                  obtain ⟨θ', hM', hι⟩ := unionLooseCase_model (id := id) (s := s) (t := .var z) hM hac he hes hj
                    (fun x hx => hfcv x (by rw [hfcs]; simpa [factVars, kdFact] using hx))
                    (by simpa [Term.vars] using hez) (hM.nf z) (hfr.cnBuilt _ hzb) hk hl hcΓ hpΓ
                    hedge (by
                      rw [hg, hgr]
                      simp only [NRule.instC, hprems, hacts, hconcs, href, List.map_cons,
                        List.map_nil, kdFact, Semantics.Fact.instC, ← hqe]
                      rfl) hMc hrest hMt
                  exact ⟨_, hmemΓs, θ', hM', hι⟩
              have hlf : looseFor loose t = none := by
                cases h' : looseFor loose t with
                | none => rfl
                | some ei => exact absurd ⟨ei.1, ei.2, h'⟩ hlf'
              rw [hlf] at hct0
              have hmemΓs : unionChainCase Γ c p j s t ∈ Γs := by
                have := hspec.2 t ht; simpa only [unionCase, hlf] using this
              -- the component's instance is `M`
              have hMeq : M = cn (sigSyms T.sig) (t.inst θ.msg) := by
                by_cases hnb : NotBin "union" (cn (sigSyms T.sig) (t.inst θ.msg))
                · rw [unfoldAC_of_notBin hnb] at hMt
                  exact List.mem_singleton.1 hMt
                exfalso
                have hct := hct0
                match t, hct, hnb, hMt with
                | .app f args, hct, hnb, _ =>
                  simp only [unionCompOk, bne_iff_ne, ne_eq, decide_eq_true_eq] at hct
                  exact hnb (notBin_cn_inst hM.sorts (by simp) (fun f' a' h' => by
                    cases h'; exact hct))
                | .pub q, _, hnb, _ =>
                  exact hnb (notBin_cn_inst hM.sorts (by simp) (by simp))
                | .fresh e, _, _, _ => exact e.elim
                | .var z, hct, hnb, hMt =>
                  simp only [unionCompOk, Bool.or_eq_true, bne_iff_ne, ne_eq,
                    List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hct
                  rcases hct with hsz | ⟨⟨z', i⟩, -, ⟨⟨hz', htok⟩, hact⟩, hless⟩
                  · exact hnb (notBin_cn_inst hM.sorts (fun z' h' => by cases h'; exact hsz)
                      (by simp))
                  simp only at hz' hact hless
                  subst hz'
                  -- `KU(θ z)` before the chain's start …
                  obtain ⟨k', hk', hkuc⟩ := ku_witness_sat hM hfr hka (normalTerm_of_termOk htok) (entails_sound hM hact)
                  have hk'k : k' < k := lt_of_atNode hk' hk (entails_sound hM hless)
                  -- … is a union, with `M` among its elements
                  obtain ⟨a, b, hab⟩ : ∃ a b, cn (sigSyms T.sig) ((Term.var z').inst θ.msg) =
                      .app "union" [a, b] := by
                    exact Classical.byContradiction fun hc => hnb (fun a b he => hc ⟨a, b, he⟩)
                  have hlen : 2 ≤ (unfoldAC "union" (cn (sigSyms T.sig) ((Term.var z').inst θ.msg))).length := by
                    rw [hab, unfoldAC_bin, List.length_append]
                    have := List.length_pos_iff.2 (unfoldAC_ne_nil "union" a)
                    have := List.length_pos_iff.2 (unfoldAC_ne_nil "union" b)
                    omega
                  obtain ⟨l1, l2, hl12⟩ := List.append_of_mem hMt
                  have hperm' : (unfoldAC "union" (cn (sigSyms T.sig) ((Term.var z').inst θ.msg))).Perm
                      (M :: (l1 ++ l2)) := hl12 ▸ List.perm_middle
                  have hrest : l1 ++ l2 ≠ [] := by
                    intro he
                    have := hperm'.length_eq
                    rw [he] at this
                    simp only [List.length_cons, List.length_nil] at this
                    omega
                  obtain ⟨y0, rest, hyr⟩ := List.exists_cons_of_ne_nil hrest
                  have he : Semantics.EqE T.sig.acEquations
                      (cn (sigSyms T.sig) ((Term.var z').inst θ.msg))
                      (.app "union" [M, foldAC "union" (y0 :: rest)]) := by
                    refine .trans (.symm (foldAC_unfoldAC hax hac _)) ?_
                    rw [← foldAC_two]
                    exact foldAC_perm hax hac (hyr ▸ hperm')
                  -- its elements have earlier `KU` nodes (`kuCtor`) …
                  obtain ⟨i', hi'k, hi'⟩ := (hM.normal.kuCtor k' _ hkuc "union" hco _ he).2 _ (List.mem_cons_self ..)
                  rw [hMc] at hi'
                  -- … after the `KD` node of `M` (`kdBeforeKu`), after the chain's start
                  have hkd : dg.kdConc j' M := ⟨g, hg, hgc'⟩
                  have := hM.normal.kdBeforeKu _ _ _ hkd hi'
                  omega
              -- the case of the component `t`
              refine ⟨unionChainCase Γ c p j s t, hmemΓs, θ.updTime j ((j' + 1 : Nat) : Rat), ?_,
                System.iface_val_updTime hj _⟩
              let θ' : Valuation FN PN := θ.updTime j ((j' + 1 : Nat) : Rat)
              have hkc' : AtNode θ' c.1 k := by
                show (if c.1 = j then ((j' + 1 : Nat) : Rat) else θ.time c.1) = _
                simp only [show ¬ c.1 = j from fun e => hj (e ▸ hcΓ), ↓reduceIte]; exact hk
              have hlp' : AtNode θ' p.1 l := by
                show (if p.1 = j then ((j' + 1 : Nat) : Rat) else θ.time p.1) = _
                simp only [show ¬ p.1 = j from fun e => hj (e ▸ hpΓ), ↓reduceIte]; exact hl
              have hj' : AtNode θ' j j' := by
                show (if j = j then ((j' + 1 : Nat) : Rat) else θ.time j) = _
                simp
              have hold : (Γ.eraseChain (c, p)).Holds dg T.sig θ' :=
                System.holds_congr (θ := θ) (θ' := θ') (fun _ _ => rfl) (fun t' ht' => by
                  show θ.time t' = (if t' = j then ((j' + 1 : Nat) : Rat) else θ.time t')
                  simp only [show ¬ t' = j from fun e => hj (e ▸ System.varsT_eraseChain ht'),
                    ↓reduceIte]) hM0.holds
              have hnode : dg.nodes[j']? = some ((unionNode j s t).inst (sigSyms T.sig) θ'.msg) := by
                rw [hg, hgr]
                show some (r.instC (sigSyms T.sig) ρ) =
                  some ((unionNode j s t).inst (sigSyms T.sig) θ.msg)
                simp only [NRule.instC, Node.inst, unionNode, hprems, hacts, hconcs, List.map_cons,
                  List.map_nil, kdFact, Semantics.Fact.instC, ← hqe, href]
                rw [show cn (sigSyms T.sig) (vx.inst ρ) = cn (sigSyms T.sig) (t.inst θ.msg) from hMeq]
              exact ⟨hM.normal, hM.built, hM.admits, hM.sorts, hM.nf,
                System.holds_addChain (System.holds_addEdge (System.holds_addNode hold ⟨j', hj', hnode⟩)
                  ⟨k, j', hkc', hj', hedge⟩) ⟨j', l, hj', hlp', hrest⟩⟩
            · -- any other rule gives no extension
              have hdead : chainExtDead U (dgRules ND T).toArray Γ.varsM Γ.varsT Γ c p fc (ri, 0) = true := hcd
              unfold chainExtDead at hdead
              simp only [List.getElem?_toArray, hri, hq, Bool.or_eq_true] at hdead
              rcases hdead with hname | hdead
              · rw [factEqs_of_instC_eq hqe] at hname
                cases hname
              have hres : chainExtR U Γ c p fc r [] 0 ⟨"†"⟩ (autoRen r) = some [] := isDead_eq hdead
              obtain ⟨Γ3, hΓ3, _⟩ := chainExtR_sound hU hM0 hncm hncid hnpm hnpid hfcv hk hl hedge hg
                hrest hρ hgr hq hqe (fun _ _ _ E hE => by cases hE) hres
              cases hΓ3
        · cases h
      · cases h
    · cases h
  · cases h

end Tamarin.Cert
