/-
  Dependency graphs, normal dependency graphs, and the normal-form hypothesis.

  A dependency graph ([Meier] §8.1, [CSF] §V-A, [Schmidt] Definition 3.9) is a sequence of
  ground rule instances and edges from conclusions to premises (DG1–4). Its nodes are
  instances of the theory's rules (the checker is run on a theory whose rules are a complete
  set of variants, `VariantsComplete`), of the Fresh rule, and of the attacker's rules `ND` (`Cert/Deduction.lean`). As in
  [Schmidt]'s dependency graphs modulo AC, the instances are syntactic and their terms are
  in normal form (N1), so edges connect syntactically equal facts.

  A *normal* dependency graph satisfies, in addition, the normal-form conditions that
  Tamarin's constraint solving relies on. Only those that the checker uses are included,
  each with its source:
  * N1: the terms of every instance are in normal form, irreducible by the equations
    (`Irreducible` of `Normalise.lean`; [Meier] N1, [CSF] N1);
  * the conclusions `KU(m)` are unique, and so are the conclusions `KD(m)` ([Meier] N3,
    [CSF] N5, Tamarin's "unique K↑-facts (N5↑)" and "unique K↓-facts (N5↓)");
  * a conclusion `KD(m)` comes before a conclusion `KU(m)` ([Meier] N4, [CSF] N6,
    Tamarin's `exploitUniqueMsgOrder`);
  * ForbiddenKD: no conclusion `KD(m)` for an `m` without fresh names and without function
    symbols that the attacker does not apply (private symbols, and destructors:
    `Msg.HasFreshPriv`). This is Tamarin's own condition (`hasForbiddenKD`, "new normal form
    condition"), in none of [CSF], [Meier] and [Schmidt];
  * the applications of the deduction's constructor-only symbols (`NDSpec.ctorOnly`; for
    the standard fragment `ctorOnly`: pairs and multiset unions) are known by construction only
    (`kuCtor`): a node that concludes `KU` of one is not a `Coerce` node (Tamarin's
    `illegalCoerce`; [CSF] and [Meier] for pairs, inverses and products), and its parts have
    earlier `KU` nodes (Tamarin's `requiresKU`);
  * the theory's own conditions (`NDSpec.cond`; for the standard fragment `DGraph.UnionElem`: a
    node of the multiset union's element rule concludes an element, no union, where the
    attacker has unions by construction only).

  The attacker's deduction is a parameter (`NDSpec`): the constructor-only symbols and the
  theory's own conditions. The conditions before it are Tamarin's for every theory
  (`DGraph.NormalCore`); `DGraph.NormalMod` adds the theory's. The standard fragment is
  `NDSpec.std`, and the definitions that take the deduction as their last argument
  (`NormalFormHyp`, `NormalFormHypMod`, `NoCounterexample`, `NoCounterexampleMod`) mean it
  when it is omitted.

  The normal-form hypothesis (`NormalFormHyp`) says that a counterexample in the book's
  semantics yields a normal dependency graph whose trace is a counterexample too. It is
  the step from [CSF] Theorem 1, [Meier] Theorems 3, 9, 10 and [Schmidt] Theorem 3.27,
  for Tamarin's rules and conditions; it is proven in `Cert/NormalForm/Main.lean`
  (`normalFormHypMod_holds`). `holds_of_no_counterexample_mod` (`holds_of_no_counterexample`
  without AC and commutative symbols) reduces an all-traces lemma to the absence of normal
  dependency graphs that are counterexamples, which is what a checked proof establishes.

  **Modulo the axioms of AC and commutative symbols** (last section): the dependency graphs
  that the checker's models are made of. A node is the instance of a rule with every term
  replaced by its canonical representative modulo the axioms (`Fact.instC`, `NRule.instC`,
  with `cn` of `Cert/AC/Canon.lean`), so that facts that are equal modulo the axioms are the
  same fact and DG1, the uniqueness conditions and the conditions on the shape of a message
  read as before; N1 asks for normal forms modulo the axioms (`IrreducibleMod`,
  `Cert/AC/Normal.lean`). These are `DGraph.IsDGMod`, `DGraph.NormalMod`, `NormalFormHypMod`
  and `NoCounterexampleMod`. For a signature without AC and commutative symbols they are the
  definitions above (`DGraph.normalMod_iff`, `NormalFormHyp.toMod`, `NormalFormHypMod.toSyn`,
  `NoCounterexampleMod.toSyn`).
-/
import TamarinCertCore.Deduction
import TamarinCertCore.AC.Normal

namespace Tamarin.Cert

open Tamarin.Semantics

set_option linter.unusedSimpArgs false

variable {FN PN : Type} [PubConst PN]

/-! ## Ground instances -/

/-- A ground fact over syntactic messages. -/
abbrev SFact (FN PN : Type) := Semantics.Fact (Msg FN PN)

/-- The instance of a fact under a valuation. -/
def _root_.Tamarin.Semantics.Fact.instS (θ : Semantics.GSubst FN PN) (fa : Semantics.Fact TheoryTerm) : SFact FN PN :=
  ⟨fa.name, fa.persistent, fa.args.map (fun t => t.inst θ)⟩

/-- A fact's class modulo `E`, as the book's traces hold them. -/
def _root_.Tamarin.Semantics.Fact.cls (E : List Equation) (fa : SFact FN PN) : GFact FN PN E :=
  ⟨fa.name, fa.persistent, fa.args.map (fun m => m.cls E)⟩

/-- A ground rule instance, with the rule it instantiates. -/
structure GInst (FN PN : Type) where
  ref : RuleRef
  premises : List (SFact FN PN)
  actions : List (SFact FN PN)
  conclusions : List (SFact FN PN)

/-- The instance of a rule under a valuation. -/
def NRule.instS (θ : Semantics.GSubst FN PN) (r : NRule) : GInst FN PN :=
  ⟨r.ref, r.rule.premises.map (·.instS θ), r.rule.actions.map (·.instS θ), r.rule.conclusions.map (·.instS θ)⟩

/-! ## Dependency graphs -/

/-- A dependency graph: its nodes (counted from 0) and its edges from conclusion `(i, u)` to
    premise `(j, v)`. -/
structure DGraph (FN PN : Type) where
  nodes : List (GInst FN PN)
  edges : List ((Nat × Nat) × (Nat × Nat))

namespace DGraph

/-- The conclusion fact at `(i, u)`. -/
def conc (dg : DGraph FN PN) (c : Nat × Nat) : Option (SFact FN PN) :=
  (dg.nodes[c.1]?).bind (fun g => g.conclusions[c.2]?)

/-- The premise fact at `(j, v)`. -/
def prem (dg : DGraph FN PN) (p : Nat × Nat) : Option (SFact FN PN) :=
  (dg.nodes[p.1]?).bind (fun g => g.premises[p.2]?)

/-- The trace: the actions of each node, modulo `E`. Node `i` is at position `i + 1` of the
    trace (the book counts trace positions from 1). -/
def trace (dg : DGraph FN PN) (E : List Equation) : Trace FN PN E :=
  dg.nodes.map (fun g f => f ∈ g.actions.map (Fact.cls E))

/-- The single conclusion `KU(m)` of a node, if it has one. -/
def kuConc (dg : DGraph FN PN) (i : Nat) (m : Msg FN PN) : Prop :=
  ∃ g, dg.nodes[i]? = some g ∧ g.conclusions = [⟨"KU", true, [m]⟩]

/-- The single conclusion `KD(m)` of a node, if it has one. -/
def kdConc (dg : DGraph FN PN) (i : Nat) (m : Msg FN PN) : Prop :=
  ∃ g, dg.nodes[i]? = some g ∧ g.conclusions = [⟨"KD", true, [m]⟩]

end DGraph

/-- No edge goes from a node of a rule `r` to a node of a rule `r'` with `ne r r'`. -/
def DGraph.NoEdge {FN PN : Type} (ne : RuleRef → RuleRef → Bool) (dg : DGraph FN PN) : Prop :=
  ∀ e ∈ dg.edges, ∀ g g', dg.nodes[e.1.1]? = some g → dg.nodes[e.2.1]? = some g' →
    ne g.ref g'.ref = false

/-! ## The attacker's normal deduction as data -/

/-- **Destructing a multiset union gives an element**: a node of the union's element rule
    (`elemRule "_union" "union"`, Tamarin's `_union`: `KD(x ++ y) --> KD(x)`) concludes `KD(m)`
    with `m` no union modulo the axioms. Tamarin's chains through a union rest on it: the
    extension of a chain at `KD(t1 ++ … ++ tn)` has one case per component `ti`
    (`solveChain`, `Goals.hs:306-321`), each the node `KD(t1 ++ … ++ tn) --> KD(ti)`. -/
def DGraph.UnionElem {F P : Type} [PubConst P] (sig : Signature) (dg : DGraph F P) : Prop :=
  ∀ g ∈ dg.nodes, g.ref = .destr "_union" → ∀ m : Msg F P, g.conclusions = [⟨"KD", true, [m]⟩] →
    ∀ x y, ¬ Semantics.EqE sig.acEquations m (.app "union" [x, y])

end Tamarin.Cert

namespace Tamarin.Semantics

/-- A message has a fresh name or a symbol unavailable through public
    construction. A well-sorted number is supplied whole by the numeric
    deduction rule when the signature enables natural numbers. -/
inductive Msg.HasFreshPriv {FN PN : Type} (sig : Signature) : Msg FN PN → Prop
  | fresh (n : FN) : Msg.HasFreshPriv sig (.fresh n)
  | priv (f : FunctionSymbolName) (args : List (Msg FN PN)) :
      Tamarin.Cert.canApply sig f args.length = false →
      ¬ (sig.nat = true ∧ Msg.IsNat (.app f args)) → Msg.HasFreshPriv sig (.app f args)
  | arg (f : FunctionSymbolName) (args : List (Msg FN PN)) (a : Msg FN PN) : a ∈ args →
      Msg.HasFreshPriv sig a → Msg.HasFreshPriv sig (.app f args)

end Tamarin.Semantics

namespace Tamarin.Cert.DH

/-- The factors of a term, up to inverses: those of the arguments of a product, those of the
    argument of an inverse, otherwise the term (the thesis's `factors`, before Definition A.1,
    with `t` standing for `t` and `t⁻¹`; Tamarin's `niFactors`). -/
def factors {F P W : Type} : Semantics.Term F P W → List (Semantics.Term F P W)
  | .app f args =>
    if f = "mult" ∨ f = "inv" then args.attach.flatMap (fun ⟨a, _⟩ => factors a)
    else [.app f args]
  | t => [t]
termination_by t => sizeOf t
decreasing_by
  rename_i h
  have := List.sizeOf_lt_of_mem h
  simp_wf
  omega

end Tamarin.Cert.DH

namespace Tamarin.Cert

open Tamarin.Semantics

variable {FN PN : Type} [PubConst PN]

/-- **A forbidden exponentiation** (the thesis's N6, Tamarin's `hasForbiddenExp`): a `d_exp`
    node with the premises `KD(a)` and `KU(b)` that concludes `KD(c ^ d)`, where `c` has no
    fresh name and no symbol that the attacker does not apply, and every factor of `d` (up to
    inverses) is a factor of `b`. The attacker constructs `KU(c ^ d)` from `KU(c)` and the
    factors of `b` instead. -/
def GInst.ForbiddenExp {F P : Type} (sig : Signature) (g : GInst F P) : Prop :=
  g.ref = .destr "_exp" ∧ ∃ a b c d : Msg F P,
    g.premises = [⟨"KD", true, [a]⟩, ⟨"KU", true, [b]⟩] ∧
    g.conclusions = [⟨"KD", true, [.app "exp" [c, d]]⟩] ∧ ¬ c.HasFreshPriv sig ∧
    ∀ z ∈ DH.factors d, z ∈ DH.factors b

/-- An argument of a pairing is available before node `i`: a public
    term can be constructed and a prior KU conclusion is persistent. -/
def DGraph.KnownBefore {F P : Type} (dg : DGraph F P) (sig : Signature) (i : Nat) (m : Msg F P) : Prop :=
  (¬ m.HasFreshPriv sig ∧ cn (sigSyms sig) m = m) ∨ ∃ j < i, dg.kuConc j m

/-- A canonical pairing whose two points are available before `i`. -/
def DGraph.KnownPair {F P : Type} (dg : DGraph F P) (sig : Signature) (i : Nat) (m : Msg F P) : Prop :=
  canApply sig "em" 2 = true ∧ ∃ p q, m = cn (sigSyms sig) (.app "em" [p,q]) ∧
    dg.KnownBefore sig i p ∧ dg.KnownBefore sig i q

/-- Scaling a public point, or exponentiating a pairing of known points,
    when the resulting scalar is constructible from the KU multiplier.
    Neither elimination is necessary in a normal deduction. -/
def DGraph.ForbiddenBP {F P : Type} (dg : DGraph F P) (sig : Signature) (i : Nat)
    (g : GInst F P) : Prop :=
  sig.bp = true ∧ ∃ a b c d : Msg F P,
    g.premises = [⟨"KD", true, [a]⟩, ⟨"KU", true, [b]⟩] ∧
    (∀ z ∈ DH.factors d, z ∈ DH.factors b) ∧
    ((g.ref = .destr "_pmult" ∧
      g.conclusions = [⟨"KD", true, [.app "pmult" [d,c]]⟩] ∧ ¬ c.HasFreshPriv sig) ∨
     (g.ref = .destr "_exp" ∧
      g.conclusions = [⟨"KD", true, [.app "exp" [c,d]]⟩] ∧ dg.KnownPair sig i c))

def DGraph.NormalBP {F P : Type} (dg : DGraph F P) (sig : Signature) : Prop :=
  ∀ i g, dg.nodes[i]? = some g → ¬ dg.ForbiddenBP sig i g

theorem DGraph.ForbiddenBP.mono {F P : Type} {sig : Signature}
    {dg dg' : DGraph F P} {i : Nat} {g : GInst F P}
    (h : dg.ForbiddenBP sig i g)
    (hp : ∀ j < i, ∀ m, dg.kuConc j m → dg'.kuConc j m) : dg'.ForbiddenBP sig i g := by
  have lift : ∀ x, dg.KnownBefore sig i x → dg'.KnownBefore sig i x := by
    rintro x (h | ⟨j,hj,hx⟩)
    · exact .inl h
    · exact .inr ⟨j,hj,hp j hj x hx⟩
  obtain ⟨hb,a,b,c,d,hp,hf,hh⟩ := h
  refine ⟨hb,a,b,c,d,hp,hf,?_⟩
  rcases hh with hh | ⟨hr,hc,hem,p,q,he,hp,hq⟩
  · exact .inl hh
  · exact .inr ⟨hr,hc,hem,p,q,he,lift p hp,lift q hq⟩

/-- **The attacker's normal message deduction of a family of equational theories, as data**:
    what the dependency graphs and the checker take of a theory beyond its equations and
    rules ([Meier]'s `ND` with its normal-form conditions, assumption A7, as a parameter).
    * `rules sig`: the attacker's rules `ND` for the signature `sig`, the rules of the nodes
      of dependency graphs besides the theory's rules and Fresh (`dgRules`). They contain the
      special rules (`special`; the normal-form theorem's simulation uses `ISend` and
      `IRecv`). Nothing else is asked of them: the checker evaluates its conditions on the
      rules (`Tabs`), and a rule that the attacker could not apply only adds graphs for the
      checker to refute; that the rules suffice for what the attacker knows is the theory's
      realisation (`Cert/NormalForm/Realisation.lean`). A family of rules given as data
      (Tamarin's cached variants for Diffie-Hellman and bilinear pairing) is one more part
      of the list;
    * `ctorOnly sig`: the symbols whose applications the attacker has by construction
      only (`DGraph.NormalMod.kuCtor`: Tamarin's `illegalCoerce` and `requiresKU`), of any
      arity;
    * `cond sig dg`: the theory's further normal-form conditions on a graph (for the theories
      that have them, Tamarin's `ForbiddenExp`, `ForbiddenBP`, `ForbiddenACConstrChain`, …),
      a conjunction as one predicate. A step of the checker that uses one of them states it
      as a consequence of `cond`; the normal-form theorem has `cond` from the theory's
      realisation (`Cert/NormalForm/Realisation.lean`);
    * `noEdge sig r r'`: the pairs of rules whose nodes no edge connects in a graph with `cond`
      (`noEdge_of_cond`; Tamarin's `forbiddenEdge`), which the steps that add an edge use to
      drop a case. It is a consequence of `cond`, not a further condition;
    * `hidden`: argument positions `(f, i)` whose subterms the analysis of impossible chains
      skips (Tamarin's exponent of `exp` in `possibleRootSyms`). It is data, not a claim: the
      checker uses it only if each destruction rule passes `destrSub` with it;
    * `unionElem`: where the attacker has multiset unions by construction only (`union` in
      `ctorOnly`), the conditions include that destructing a union gives an element
      (`DGraph.UnionElem`): Tamarin's chain through a union (`solveChain`) holds for every
      theory.
    The conditions that Tamarin imposes for every theory (N1, unique `KU` and `KD`
    conclusions, `KD` before `KU`, ForbiddenKD) are not part of it: they are fields of
    `DGraph.NormalCore`. The standard fragment is `NDSpec.std`. -/
structure NDSpec where
  rules : Signature → List NRule
  special : ∀ sig, ∀ r ∈ specialRules, r ∈ rules sig
  ctorOnly : Signature → List FunctionSymbolName
  cond : ∀ {F P : Type} [PubConst P], Signature → DGraph F P → Prop
  noEdge : Signature → RuleRef → RuleRef → Bool
  hidden : List (FunctionSymbolName × Nat)
  noEdge_of_cond : ∀ {F P : Type} [PubConst P] (sig : Signature) (dg : DGraph F P),
    cond sig dg → dg.NoEdge (noEdge sig)
  unionElem : ∀ {F P : Type} [PubConst P] (sig : Signature) (dg : DGraph F P),
    "union" ∈ ctorOnly sig → cond sig dg → dg.UnionElem sig
  /-- The conditions forbid exponentiations (`GInst.ForbiddenExp`). -/
  forbidExp : Bool
  noForbidden : ∀ {F P : Type} [PubConst P] (sig : Signature) (dg : DGraph F P),
    forbidExp = true → cond sig dg → ∀ g ∈ dg.nodes, ¬ g.ForbiddenExp sig
  noForbiddenBP : ∀ {F P : Type} [PubConst P] (sig : Signature) (dg : DGraph F P),
    forbidExp = true → cond sig dg → dg.NormalBP sig

/-- A reduction `KD(f(x,y,z)), KU(w) → KD(f(x,w,z))` overwrites its
    middle argument. The old value must not be used anywhere else. The
    free head keeps its arguments in order under canonicalization. -/
def overwriteHead (sig : Signature) (r : NRule) : Option FunctionSymbolName :=
  match r.rule.premises with
  | [⟨_, _, [.app f [.var x, .var y, .var z]]⟩, ⟨_, _, [.var w]⟩] =>
    if y ≠ x ∧ y ≠ z ∧ y ≠ w ∧ f ∉ (sigSyms sig).ac ∧ f ∉ (sigSyms sig).c ∧
      r.rule.conclusions = [kdFact (.app f [.var x, .var w, .var z])] then some f
    else none
  | _ => none

/-- A destructor name identifies a single overwrite rule. A shared name
    does not justify pruning edges, even when one of the rules overwrites. -/
def overwrite (sig : Signature) (ref : RuleRef) : Option FunctionSymbolName :=
  match ref with
  | .destr _ =>
    if (ndRules sig).any (·.ref == ref) then none else
    match (resultRules sig).filter (·.ref == ref) with
    | [r] => overwriteHead sig r
    | _ => none
  | _ => none

def overwriteEdge (sig : Signature) (a b : RuleRef) : Bool :=
  a == b && (overwrite sig b).isSome

/-- The condition on union destructors, common to both deductions. -/
def unionCond {F P : Type} [PubConst P] (sig : Signature) (dg : DGraph F P) : Prop :=
  "union" ∈ Tamarin.Cert.ctorOnly sig → dg.UnionElem sig

/-- **The deduction of the standard fragment**: the rules `ndRules` and `resultRules`,
    `ctorOnly` (the pairing symbol and the multiset union), and the condition that destructing
    a multiset union gives an element (`DGraph.UnionElem`) where the attacker has unions by
    construction only (`ctorOnly`: the union is public, as Tamarin's always is). Two consecutive
    overwrites use only the original input, so their edge is excluded. -/
def NDSpec.std : NDSpec where
  rules sig := ndRules sig ++ resultRules sig
  special := fun _ _ h => List.mem_append_left _ <|
    List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ h))
  ctorOnly := Tamarin.Cert.ctorOnly
  cond := fun sig dg => unionCond sig dg ∧ dg.NoEdge (overwriteEdge sig)
  noEdge := overwriteEdge
  hidden := []
  noEdge_of_cond := fun _ _ h => h.2
  forbidExp := false
  noForbidden := fun _ _ h => nomatch h
  noForbiddenBP := fun _ _ h => nomatch h
  unionElem := fun _ _ hu h => h.1 hu

theorem NDSpec.std_noEdge : NDSpec.std.noEdge = overwriteEdge := rfl

theorem NDSpec.std_rules (sig : Signature) :
    NDSpec.std.rules sig = ndRules sig ++ resultRules sig := rfl

theorem NDSpec.std_ctorOnly : NDSpec.std.ctorOnly = Tamarin.Cert.ctorOnly := rfl

theorem NDSpec.std_cond {F P : Type} [PubConst P] (sig : Signature) (dg : DGraph F P) :
    NDSpec.std.cond sig dg = (unionCond sig dg ∧ dg.NoEdge (overwriteEdge sig)) := rfl

/-- The rules whose instances may label nodes: the theory's rules, Fresh, and the rules `ND`
    of the attacker's deduction. -/
def dgRules (ND : NDSpec) (T : Theory) : List NRule :=
  T.rules.map (fun r => ⟨.proto r.name, r⟩) ++ [⟨.fresh, freshRule⟩] ++ ND.rules T.sig

/-- For the standard fragment the rules are the theory's, Fresh and the standard deduction rules. -/
theorem dgRules_std (T : Theory) :
    dgRules .std T = T.rules.map (fun r => ⟨.proto r.name, r⟩) ++ [⟨.fresh, freshRule⟩] ++
      (ndRules T.sig ++ resultRules T.sig) := rfl

/-- The attacker's rules are rules of the dependency graphs. -/
theorem mem_dgRules_nd {ND : NDSpec} {T : Theory} {r : NRule} (h : r ∈ ND.rules T.sig) :
    r ∈ dgRules ND T := by
  simp only [dgRules, List.mem_append]; exact .inr h

/-- A dependency graph of the theory `T` for the deduction `ND`: conditions DG1–4. -/
structure DGraph.IsDG (ND : NDSpec) (T : Theory) (dg : DGraph FN PN) : Prop where
  /-- Every node is an instance of a rule, under a valuation that respects sorts and
      substitutes messages built from the signature. -/
  inst : ∀ g ∈ dg.nodes, ∃ r ∈ dgRules ND T, ∃ θ : Semantics.GSubst FN PN,
    θ.RespectsSorts T.sig ∧ g = r.instS θ
  /-- DG1: edges go forward and connect equal facts. -/
  dg1 : ∀ e ∈ dg.edges, e.1.1 < e.2.1 ∧ ∃ f, dg.conc e.1 = some f ∧ dg.prem e.2 = some f
  /-- DG2: every premise has an incoming edge … -/
  dg2 : ∀ p f, dg.prem p = some f → ∃ e ∈ dg.edges, e.2 = p
  /-- … and only one. -/
  dg2u : ∀ e ∈ dg.edges, ∀ e' ∈ dg.edges, e.2 = e'.2 → e.1 = e'.1
  /-- DG3: a linear conclusion has at most one outgoing edge. -/
  dg3 : ∀ e ∈ dg.edges, ∀ e' ∈ dg.edges, e.1 = e'.1 →
    (∃ f, dg.conc e.1 = some f ∧ f.persistent = false) → e.2 = e'.2
  /-- DG4: instances of the Fresh rule are unique. -/
  dg4 : ∀ (i j : Nat) (g g' : GInst FN PN), dg.nodes[i]? = some g → dg.nodes[j]? = some g' →
    g.ref = .fresh → g'.ref = .fresh → g.conclusions = g'.conclusions → i = j

/-! ## Normal forms -/


open Tamarin.Semantics

variable {FN PN : Type} [PubConst PN]

/-- A normal dependency graph of `T` for the deduction `ND` (see the module comment for the
    sources). -/
structure DGraph.Normal (ND : NDSpec) (T : Theory) (dg : DGraph FN PN) : Prop extends DGraph.IsDG ND T dg where
  /-- N1: all terms are in normal form. -/
  n1 : ∀ g ∈ dg.nodes, ∀ fa ∈ g.premises ++ g.actions ++ g.conclusions, ∀ m ∈ fa.args,
    Irreducible T.sig.equations m
  /-- Unique `KU` conclusions. -/
  kuUnique : ∀ i j m, dg.kuConc i m → dg.kuConc j m → i = j
  /-- Unique `KD` conclusions. -/
  kdUnique : ∀ i j m, dg.kdConc i m → dg.kdConc j m → i = j
  /-- `KD(m)` comes before `KU(m)`. -/
  kdBeforeKu : ∀ i j m, dg.kdConc i m → dg.kuConc j m → i < j
  /-- ForbiddenKD (Tamarin only): `KD(m)` only for messages with fresh names or function
      symbols that the attacker does not apply (private symbols and destructors). -/
  forbiddenKD : ∀ i m, dg.kdConc i m → m.HasFreshPriv T.sig
  /-- Applications of the symbols of `ctorOnly` are known by construction only: a node that
      concludes `KU(m)`, for `m` equal modulo the axioms to `f(a₁, …, aₙ)` with `f` in
      `ctorOnly`, is not a `Coerce` node (Tamarin's `illegalCoerce`; [CSF] and [Meier] N for
      pairs, inverses and products), and every `KU(aₖ)` is the conclusion of an earlier node
      (Tamarin's `requiresKU`). For an AC symbol (the union, the product) this holds for every
      way of writing `m` as an application: every part of a known multiset has an earlier `KU`
      node. -/
  kuCtor : ∀ j m, dg.kuConc j m → ∀ f ∈ ND.ctorOnly T.sig, ∀ args,
    Semantics.EqE T.sig.acEquations m (.app f args) →
    (∀ g, dg.nodes[j]? = some g → g.ref ≠ .coerce) ∧
    ∀ a ∈ args, ∃ i, i < j ∧ dg.kuConc i (cn (sigSyms T.sig) a)
  /-- The theory's further conditions. -/
  cond : ND.cond T.sig dg

/-! ## The normal-form hypothesis -/

/-- The theory with the rules `V` in place of its protocol rules: the theory whose dependency
    graphs have instances of `V` (the variants of the protocol rules) as protocol nodes.
    `T.withRules T.rules` is `T`. -/
def _root_.Tamarin.Semantics.Theory.withRules (T : Theory) (V : List Semantics.Rule) : Theory :=
  { T with rules := V }

variable (FN PN) in
/-- The normal-form hypothesis for a theory, rules `V` for the protocol nodes of dependency
    graphs (variants of the theory's rules; `T.rules` for the rules as written) and a closed
    formula `ψ` (the negation of a lemma): if a trace of `T` admitted by the restrictions
    satisfies `ψ`, so does the trace of an admitted normal dependency graph over `V` for the
    deduction `ND`. Omitting `ND` means `NDSpec.std`. -/
def NormalFormHyp (T : Theory) (V : List Semantics.Rule) (ψ : Formula) (ND : NDSpec := .std) : Prop :=
  ∀ tr : Trace FN PN T.sig.equations, IsTrace T.sig T.protocolAndDeductionRules tr → T.Admits tr →
    (∃ θ : Valuation FN PN, θ.RespectsSorts T.sig ∧ Sat T.sig tr θ ψ) →
    ∃ dg : DGraph FN PN, dg.Normal ND (T.withRules V) ∧ T.Admits (dg.trace T.sig.equations) ∧
      ∃ θ : Valuation FN PN, θ.RespectsSorts T.sig ∧ Sat T.sig (dg.trace T.sig.equations) θ ψ

variable (FN PN) in
/-- No admitted normal dependency graph for the deduction `ND` satisfies `ψ`: what a checked
    proof shows. Omitting `ND` means `NDSpec.std`. -/
def NoCounterexample (T : Theory) (ψ : Formula) (ND : NDSpec := .std) : Prop :=
  ∀ dg : DGraph FN PN, dg.Normal ND T → T.Admits (dg.trace T.sig.equations) →
    ∀ θ : Valuation FN PN, θ.RespectsSorts T.sig → ¬ Sat T.sig (dg.trace T.sig.equations) θ ψ

/-- An all-traces lemma holds if no normal dependency graph over `V` is a counterexample. -/
theorem holds_of_no_counterexample {ND : NDSpec} {T : Theory} {V : List Semantics.Rule} {L : Lemma}
    (hL : L.traceQuantifier = .allTraces)
    (hNF : NormalFormHyp FN PN T V (.not L.formula) ND)
    (hno : NoCounterexample FN PN (T.withRules V) (.not L.formula) ND) : Holds FN PN T L := by
  unfold Holds
  simp only [hL]
  intro tr ⟨htr, hadm⟩ θ hθ
  apply Classical.byContradiction
  intro hsat
  obtain ⟨dg, hdg, hadm', θ', hθ', hsat'⟩ := hNF tr htr hadm ⟨θ, hθ, hsat⟩
  exact hno dg hdg hadm' θ' hθ' hsat'

/-! ## Modulo the axioms of AC and commutative symbols -/

/-- The instance of a fact under a valuation, each argument replaced by its canonical
    representative modulo the axioms of the symbols `S`. -/
noncomputable def _root_.Tamarin.Semantics.Fact.instC (S : ACSyms) (θ : Semantics.GSubst FN PN)
    (fa : Semantics.Fact TheoryTerm) : SFact FN PN :=
  ⟨fa.name, fa.persistent, fa.args.map (fun t => cn S (t.inst θ))⟩

/-- The instance of a rule under a valuation, with canonical representatives. -/
noncomputable def NRule.instC (S : ACSyms) (θ : Semantics.GSubst FN PN) (r : NRule) : GInst FN PN :=
  ⟨r.ref, r.rule.premises.map (·.instC S θ), r.rule.actions.map (·.instC S θ),
    r.rule.conclusions.map (·.instC S θ)⟩

/-- A dependency graph of the theory `T` modulo the axioms: conditions DG1–4, the nodes being
    instances with canonical representatives. -/
structure DGraph.IsDGMod (ND : NDSpec) (T : Theory) (dg : DGraph FN PN) : Prop where
  /-- Every node is an instance of a rule, with canonical representatives, under a valuation
      that respects sorts. -/
  inst : ∀ g ∈ dg.nodes, ∃ r ∈ dgRules ND T, ∃ θ : Semantics.GSubst FN PN,
    θ.RespectsSorts T.sig ∧ g = r.instC (sigSyms T.sig) θ
  /-- DG1: edges go forward and connect equal facts. -/
  dg1 : ∀ e ∈ dg.edges, e.1.1 < e.2.1 ∧ ∃ f, dg.conc e.1 = some f ∧ dg.prem e.2 = some f
  /-- DG2: every premise has an incoming edge … -/
  dg2 : ∀ p f, dg.prem p = some f → ∃ e ∈ dg.edges, e.2 = p
  /-- … and only one. -/
  dg2u : ∀ e ∈ dg.edges, ∀ e' ∈ dg.edges, e.2 = e'.2 → e.1 = e'.1
  /-- DG3: a linear conclusion has at most one outgoing edge. -/
  dg3 : ∀ e ∈ dg.edges, ∀ e' ∈ dg.edges, e.1 = e'.1 →
    (∃ f, dg.conc e.1 = some f ∧ f.persistent = false) → e.2 = e'.2
  /-- DG4: instances of the Fresh rule are unique. -/
  dg4 : ∀ (i j : Nat) (g g' : GInst FN PN), dg.nodes[i]? = some g → dg.nodes[j]? = some g' →
    g.ref = .fresh → g'.ref = .fresh → g.conclusions = g'.conclusions → i = j

/-- The conditions of a normal dependency graph of `T` modulo the axioms that Tamarin imposes
    for every theory, with the constructor-only symbols of the deduction `ND`: as
    `DGraph.Normal`, with normal forms modulo the axioms in N1. -/
structure DGraph.NormalCore (ND : NDSpec) (T : Theory) (dg : DGraph FN PN) : Prop
    extends DGraph.IsDGMod ND T dg where
  /-- N1: all terms are in normal form modulo the axioms. -/
  n1 : ∀ g ∈ dg.nodes, ∀ fa ∈ g.premises ++ g.actions ++ g.conclusions, ∀ m ∈ fa.args,
    IrreducibleMod T.sig.acEquations T.sig.rewriteRules m
  /-- Unique `KU` conclusions. -/
  kuUnique : ∀ i j m, dg.kuConc i m → dg.kuConc j m → i = j
  /-- Unique `KD` conclusions. -/
  kdUnique : ∀ i j m, dg.kdConc i m → dg.kdConc j m → i = j
  /-- `KD(m)` comes before `KU(m)`. -/
  kdBeforeKu : ∀ i j m, dg.kdConc i m → dg.kuConc j m → i < j
  /-- ForbiddenKD (Tamarin only): `KD(m)` only for messages with fresh names or function
      symbols that the attacker does not apply (private symbols and destructors). -/
  forbiddenKD : ∀ i m, dg.kdConc i m → m.HasFreshPriv T.sig
  /-- Applications of the symbols of `ctorOnly` are known by construction only, from parts
      with earlier `KU` nodes (as in `DGraph.Normal`). -/
  kuCtor : ∀ j m, dg.kuConc j m → ∀ f ∈ ND.ctorOnly T.sig, ∀ args,
    Semantics.EqE T.sig.acEquations m (.app f args) →
    (∀ g, dg.nodes[j]? = some g → g.ref ≠ .coerce) ∧
    ∀ a ∈ args, ∃ i, i < j ∧ dg.kuConc i (cn (sigSyms T.sig) a)

/-- A normal dependency graph of `T` modulo the axioms for the deduction `ND`: the conditions
    for every theory (`DGraph.NormalCore`) and the theory's own (`NDSpec.cond`). -/
structure DGraph.NormalMod (ND : NDSpec) (T : Theory) (dg : DGraph FN PN) : Prop
    extends DGraph.NormalCore ND T dg where
  /-- The theory's further conditions. -/
  cond : ND.cond T.sig dg

/-- For the standard fragment a normal graph is one with the conditions for every theory, over
    `ctorOnly`, whose union destructions give elements (`DGraph.UnionElem`) if `ctorOnly` has
    the union, and with no edge between repeated overwrites of the same field. -/
theorem DGraph.normalMod_std_iff {T : Theory} {dg : DGraph FN PN} :
    dg.NormalMod .std T ↔ dg.NormalCore .std T ∧ unionCond T.sig dg ∧ dg.NoEdge (overwriteEdge T.sig) :=
  ⟨fun h => ⟨h.toNormalCore, h.cond⟩, fun h => ⟨h.1, h.2⟩⟩

/-- The messages of the graph's nodes are messages over the signature. -/
def DGraph.Built (sig : Signature) (dg : DGraph FN PN) : Prop :=
  ∀ g ∈ dg.nodes, ∀ fa ∈ g.premises ++ g.actions ++ g.conclusions, ∀ m ∈ fa.args, m.Built sig

variable (FN PN) in
/-- The normal-form hypothesis modulo the axioms: as `NormalFormHyp`, for normal dependency
    graphs modulo the axioms for the deduction `ND`. Omitting `ND` means `NDSpec.std`. -/
def NormalFormHypMod (T : Theory) (V : List Semantics.Rule) (ψ : Formula) (ND : NDSpec := .std) :
    Prop :=
  ∀ tr : Trace FN PN T.sig.equations, IsTrace T.sig T.protocolAndDeductionRules tr → T.Admits tr →
    (∃ θ : Valuation FN PN, θ.RespectsSorts T.sig ∧ Sat T.sig tr θ ψ) →
    ∃ dg : DGraph FN PN, dg.NormalMod ND (T.withRules V) ∧ T.Admits (dg.trace T.sig.equations) ∧
      ∃ θ : Valuation FN PN, θ.RespectsSorts T.sig ∧ Sat T.sig (dg.trace T.sig.equations) θ ψ

variable (FN PN) in
/-- No admitted normal dependency graph modulo the axioms satisfies `ψ`: what a checked proof
    shows. Omitting `ND` means `NDSpec.std`. -/
def NoCounterexampleMod (T : Theory) (ψ : Formula) (ND : NDSpec := .std) : Prop :=
  ∀ dg : DGraph FN PN, dg.NormalMod ND T → T.Admits (dg.trace T.sig.equations) →
    ∀ θ : Valuation FN PN, θ.RespectsSorts T.sig → ¬ Sat T.sig (dg.trace T.sig.equations) θ ψ

/-- An all-traces lemma holds if no normal dependency graph modulo the axioms over `V` is a
    counterexample. -/
theorem holds_of_no_counterexample_mod {ND : NDSpec} {T : Theory} {V : List Semantics.Rule} {L : Lemma}
    (hL : L.traceQuantifier = .allTraces)
    (hNF : NormalFormHypMod FN PN T V (.not L.formula) ND)
    (hno : NoCounterexampleMod FN PN (T.withRules V) (.not L.formula) ND) : Holds FN PN T L := by
  unfold Holds
  simp only [hL]
  intro tr ⟨htr, hadm⟩ θ hθ
  apply Classical.byContradiction
  intro hsat
  obtain ⟨dg, hdg, hadm', θ', hθ', hsat'⟩ := hNF tr htr hadm ⟨θ, hθ, hsat⟩
  exact hno dg hdg hadm' θ' hθ' hsat'

/-! ### Without AC and commutative symbols -/

theorem Fact.instC_eq_instS {S : ACSyms} (hac : S.ac = []) (hc : S.c = [])
    (θ : Semantics.GSubst FN PN) (fa : Semantics.Fact TheoryTerm) : fa.instC S θ = fa.instS θ := by
  simp only [Semantics.Fact.instC, Semantics.Fact.instS, cn_eq_self hac hc]

theorem NRule.instC_eq_instS {S : ACSyms} (hac : S.ac = []) (hc : S.c = [])
    (θ : Semantics.GSubst FN PN) (r : NRule) : r.instC S θ = r.instS θ := by
  simp only [NRule.instC, NRule.instS, Fact.instC_eq_instS hac hc]

/-- A signature without AC and commutative symbols: no symbol with axioms, and no axiom. -/
structure NoAxioms (sig : Signature) : Prop where
  ac : (sigSyms sig).ac = []
  c : (sigSyms sig).c = []
  eqs : sig.acEquations = []

/-- **Without AC and commutative symbols, the dependency graphs modulo the axioms are the
    dependency graphs.** -/
theorem DGraph.isDGMod_iff {ND : NDSpec} {T : Theory} (h : NoAxioms T.sig) (dg : DGraph FN PN) :
    dg.IsDGMod ND T ↔ dg.IsDG ND T := by
  constructor
  · intro hd
    refine ⟨?_, hd.dg1, hd.dg2, hd.dg2u, hd.dg3, hd.dg4⟩
    intro g hg
    obtain ⟨r, hr, θ, hθ, he⟩ := hd.inst g hg
    exact ⟨r, hr, θ, hθ, he.trans (NRule.instC_eq_instS h.ac h.c θ r)⟩
  · intro hd
    refine ⟨?_, hd.dg1, hd.dg2, hd.dg2u, hd.dg3, hd.dg4⟩
    intro g hg
    obtain ⟨r, hr, θ, hθ, he⟩ := hd.inst g hg
    exact ⟨r, hr, θ, hθ, he.trans (NRule.instC_eq_instS h.ac h.c θ r).symm⟩

/-- **… and the normal ones are the normal ones.** -/
theorem DGraph.normalMod_iff {ND : NDSpec} {T : Theory} (h : NoAxioms T.sig) (dg : DGraph FN PN) :
    dg.NormalMod ND T ↔ dg.Normal ND T := by
  have hE : T.sig.equations = T.sig.rewriteRules := by
    have he := h.eqs
    simp only [Signature.acEquations, List.append_eq_nil_iff, List.flatMap_eq_nil_iff] at he
    obtain ⟨⟨⟨⟨⟨hm, hx⟩, hd⟩, -⟩, hn⟩, ha⟩ := he
    have hac : T.sig.ac = [] := by
      cases hl : T.sig.ac with
      | nil => rfl
      | cons s _ => simpa [acEqs] using ha s (by simp [hl])
    have off : ∀ {b : Bool} {l : List Equation}, l ≠ [] → (if b = true then l else []) = [] →
        b = false := by
      intro b l hl hb; cases b <;> simp_all
    have hm := off (by simp [multisetEqs, acEqs]) hm
    have hx := off (by simp [acEqs]) hx
    have hd := off (by simp [acEqs]) hd
    have hn := off (by simp [natEqs, acEqs]) hn
    simp [Signature.equations, Signature.rewriteRules, hm, hx, hd, hn, hac]
  constructor
  · intro hd
    refine ⟨(DGraph.isDGMod_iff h dg).1 hd.toIsDGMod, ?_, hd.kuUnique, hd.kdUnique, hd.kdBeforeKu,
      hd.forbiddenKD, hd.kuCtor, hd.cond⟩
    intro g hg fa hfa m hm
    have := hd.n1 g hg fa hfa m hm
    rw [h.eqs, irreducibleMod_nil] at this
    rw [hE]; exact this
  · intro hd
    refine ⟨⟨(DGraph.isDGMod_iff h dg).2 hd.toIsDG, ?_, hd.kuUnique, hd.kdUnique, hd.kdBeforeKu,
      hd.forbiddenKD, hd.kuCtor⟩, hd.cond⟩
    intro g hg fa hfa m hm
    have := hd.n1 g hg fa hfa m hm
    rw [hE] at this
    rw [h.eqs, irreducibleMod_nil]; exact this

/-- The normal-form hypothesis gives the one modulo the axioms. -/
theorem NormalFormHyp.toMod {ND : NDSpec} {T : Theory} {V : List Semantics.Rule} {ψ : Formula}
    (h : NoAxioms T.sig) (hNF : NormalFormHyp FN PN T V ψ ND) : NormalFormHypMod FN PN T V ψ ND := by
  intro tr htr hadm hsat
  obtain ⟨dg, hdg, rest⟩ := hNF tr htr hadm hsat
  exact ⟨dg, (DGraph.normalMod_iff (T := T.withRules V) h dg).2 hdg, rest⟩

/-- The normal-form hypothesis modulo the axioms gives the syntactic one. -/
theorem NormalFormHypMod.toSyn {ND : NDSpec} {T : Theory} {V : List Semantics.Rule} {ψ : Formula}
    (h : NoAxioms T.sig) (hNF : NormalFormHypMod FN PN T V ψ ND) : NormalFormHyp FN PN T V ψ ND := by
  intro tr htr hadm hsat
  obtain ⟨dg, hdg, rest⟩ := hNF tr htr hadm hsat
  exact ⟨dg, (DGraph.normalMod_iff (T := T.withRules V) h dg).1 hdg, rest⟩

/-- No counterexample modulo the axioms gives no counterexample. -/
theorem NoCounterexampleMod.toSyn {ND : NDSpec} {T : Theory} {ψ : Formula} (h : NoAxioms T.sig)
    (hno : NoCounterexampleMod FN PN T ψ ND) : NoCounterexample FN PN T ψ ND :=
  fun dg hdg => hno dg ((DGraph.normalMod_iff h dg).2 hdg)

end Tamarin.Cert
