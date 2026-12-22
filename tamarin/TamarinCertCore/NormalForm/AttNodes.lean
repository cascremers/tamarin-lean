/-
  The attacker's nodes, one rule at a time.

  The invariant of the realisation, for a deduction `ND` that extends the standard one
  (`NDExt`: the rules of `ndRules`, and the constructor-only symbols of `ctorOnly` and `X`):
  `AInvX`, `AInv` with the shape of the `KU` nodes (`ShapeKUX`: each is a public or fresh name,
  a construction, the canonical representative of an application whose arguments have `KU`
  nodes, or a coerced `KD` node that is no application of a symbol of `ND.ctorOnly` modulo the
  axioms), the union condition and an invariant `I` of `ND`'s own; `aInvX_add` adds a node,
  and nodes without a `KU` conclusion keep the shape (`ShapeKUX.add`). The fragment's
  realisation (`GraphSig.realisation`) has `ND = .std` and `I = OverwriteInv T.sig` (`AInvS`, `Gains`).

  Each lemma adds one node of a rule of `ndRules`, under the conditions that keep `AInvX`
  (`StdBase`: `NDExt`, `RewriteRoots`, and `KeptByStd`, that such nodes keep `I`):
  `KU` of a public name (`pubConstr`), of a fresh name from a pool slot (`freshConstr`), a
  construction from `KU` nodes (`c_f`: its conclusion is the canonical representative of the
  application), a coercion of a `KD` node, and a destruction (a rule `d_…` of `ndRules`, as a
  canonical instance) whose conclusion `KD` is new. `θ0` is a valuation that respects sorts
  and is built from the signature (one of the book's steps gives it), for the variables
  outside the rule.
-/
import TamarinCertCore.NormalForm.Overwrite
import TamarinCertCore.NormalForm.Deduce

namespace Tamarin.Cert.NormalForm

open Tamarin.Semantics Tamarin.Cert

set_option linter.unusedSimpArgs false

variable {FN PN : Type} [PubConst PN] [DecidableEq FN] [DecidableEq PN]

omit [PubConst PN] [DecidableEq FN] [DecidableEq PN] in
/-- **The symbols of `ctorOnly` are binary on messages over the signature**: an application of
    one of them that equals such a message modulo the axioms has two arguments (they are
    declared with arity 2 only, `soleArity_of_ctorOnly`). -/
theorem ctorOnly_two {sig : Signature} {f : FunctionSymbolName}
    (hf : f ∈ ctorOnly sig) {m : Msg FN PN} (hb : m.Built sig) {args : List (Msg FN PN)}
    (he : Semantics.EqE sig.acEquations m (.app f args)) : args.length = 2 := by
  obtain ⟨bs, rfl, hlen⟩ := eqE_app_shape (sigAxioms sig) he
  cases hb with
  | app _ _ hs _ => rw [← hlen]; exact eq_of_soleArity (soleArity_of_ctorOnly hf) hs
  | nat _ _ hn =>
    have hf' : f = "pair" ∨ f = "union" := by
      simp only [ctorOnly, List.mem_append] at hf
      rcases hf with h | h <;> split at h <;> simp_all
    have hroot : ∀ {t : Msg FN PN}, t.IsNat → ∀ {g bs}, t = .app g bs → g = "%1" ∨ g = "%+" := by
      intro t ht g bs h
      cases ht with
      | one => simp only [Semantics.Term.app.injEq] at h; exact .inl h.1.symm
      | plus _ _ => simp only [Semantics.Term.app.injEq] at h; exact .inr h.1.symm
    rcases hroot hn rfl with h | h <;> rcases hf' with rfl | rfl <;> simp at h

/-! ## The invariant of the attacker's nodes -/

/-- **A deduction that extends the standard one** (`NDSpec.std`) for a signature: it has the
    rules of `ndRules`, and its constructor-only symbols are those of `ctorOnly` and `X`. -/
structure NDExt (ND : NDSpec) (sig : Signature) (X : List FunctionSymbolName) : Prop where
  rules : ∀ r ∈ ndRules sig, r ∈ ND.rules sig
  ctor : ND.ctorOnly sig = ctorOnly sig ++ X

theorem NDExt.std (sig : Signature) : NDExt .std sig [] :=
  ⟨fun _ h => List.mem_append_left _ h, (List.append_nil _).symm⟩

theorem NDExt.ctor_mem {ND : NDSpec} {sig : Signature} {X : List FunctionSymbolName}
    (h : NDExt ND sig X) {f : FunctionSymbolName} (hf : f ∈ ctorOnly sig) : f ∈ ND.ctorOnly sig := by
  rw [h.ctor]; exact List.mem_append_left _ hf

theorem NDExt.ctor_cases {ND : NDSpec} {sig : Signature} {X : List FunctionSymbolName}
    (h : NDExt ND sig X) {f : FunctionSymbolName} (hf : f ∈ ND.ctorOnly sig) :
    f ∈ ctorOnly sig ∨ f ∈ X := by
  rw [h.ctor] at hf; exact List.mem_append.1 hf

/-- A value that the deduction rules can supply without premises. -/
def PublicAtom (sig : Signature) (m : Msg FN PN) : Prop :=
  (∃ p, m = .pub p) ∨ (sig.nat = true ∧ m.IsNat)

omit [PubConst PN] [DecidableEq FN] [DecidableEq PN] in
theorem PublicAtom.app {sig : Signature} {f : FunctionSymbolName} {args : List (Msg FN PN)}
    (h : PublicAtom sig (.app f args)) :
    args = [] ∨ (sig.nat = true ∧ f = BuiltinConstant.natPlus) := by
  rcases h with ⟨_, he⟩ | ⟨hn, hm⟩
  · cases he
  cases hm with
  | one => exact .inl rfl
  | plus => exact .inr ⟨hn,rfl⟩

/-- How the `KU` nodes are made: public atoms, fresh names, constructions (the canonical
    representative of an application of a symbol that the attacker applies) whose arguments
    have `KU` nodes, and coercions of `KD` nodes that are not applications of a symbol of
    `ND.ctorOnly` modulo the axioms. -/
def ShapeKUX (ND : NDSpec) (sig : Signature) (dg : DGraph FN PN) : Prop :=
  ∀ i m, dg.kuConc i m →
    PublicAtom sig m ∨ (∃ n, m = .fresh n) ∨
    (∃ f args, m = cn (sigSyms sig) (.app f args) ∧ canApply sig f args.length = true ∧
      ∀ a ∈ args, HasKU dg a) ∨
    (HasKD dg m ∧ ∀ f ∈ ND.ctorOnly sig, ∀ args, ¬ Semantics.EqE sig.acEquations m (.app f args))

/-- `ShapeKUX` for the standard deduction rules. -/
abbrev ShapeKU (sig : Signature) (dg : DGraph FN PN) : Prop := ShapeKUX .std sig dg

/-- **The attacker's invariant** for a deduction `ND`: `AInv` with the shape of its `KU` nodes,
    that destructing a multiset union gives an element, and an invariant `I` of the
    deduction's own (`OverwriteInv T.sig` for `NDSpec.std`). -/
structure AInvX (ND : NDSpec) (T : Theory) (I : DGraph FN PN → Prop) (dg : DGraph FN PN)
    (pool : List (Nat × Nat)) : Prop extends AInv ND T dg pool where
  shape : ShapeKUX ND T.sig dg
  /-- Destructing a multiset union gives an element (`NDSpec.std`'s condition). -/
  union : "union" ∈ ctorOnly T.sig → dg.UnionElem T.sig
  inv : I dg

/-- The invariant of the realisation of the fragment (`GraphSig.realisation`). -/
abbrev AInvS (T : Theory) (dg : DGraph FN PN) (pool : List (Nat × Nat)) : Prop :=
  AInvX .std T (OverwriteInv T.sig) dg pool

omit [PubConst PN] [DecidableEq FN] [DecidableEq PN] in
/-- Nodes that conclude no `KU` keep the shape of the `KU` nodes. -/
theorem ShapeKUX.add {ND : NDSpec} {sig : Signature} {dg : DGraph FN PN} (h : ShapeKUX ND sig dg)
    {g : GInst FN PN} {src : List (Nat × Nat)} (hnku : ∀ m, g.conclusions ≠ [⟨"KU", true, [m]⟩]) :
    ShapeKUX ND sig (addNode dg g src) := by
  have hpre : (addNode dg g src).nodes = dg.nodes ++ [g] := rfl
  intro i m hk
  rcases addNode_kuConc dg g src hk with ⟨_, hk'⟩ | ⟨_, hc⟩
  · rcases h i m hk' with h | h | ⟨f, args, h1, h2, h3⟩ | ⟨⟨j, h1⟩, h2⟩
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl ⟨f, args, h1, h2, fun a ha => by
        obtain ⟨j, hj⟩ := h3 a ha; exact ⟨j, kuConc_prefix hpre hj⟩⟩))
    · exact .inr (.inr (.inr ⟨⟨j, kdConc_prefix hpre h1⟩, h2⟩))
  · exact absurd hc (hnku m)

omit [DecidableEq FN] [DecidableEq PN] in
/-- A node whose union destruction gives an element keeps `UnionElem`. -/
theorem _root_.Tamarin.Cert.DGraph.UnionElem.add {sig : Signature} {dg : DGraph FN PN}
    (h : dg.UnionElem sig) {g : GInst FN PN} {src : List (Nat × Nat)}
    (hg : g.ref = .destr "_union" → ∀ m, g.conclusions = [⟨"KD", true, [m]⟩] →
      ∀ x y, ¬ Semantics.EqE sig.acEquations m (.app "union" [x, y])) :
    (addNode dg g src).UnionElem sig := by
  intro g' hg'
  have hn : (addNode dg g src).nodes = dg.nodes ++ [g] := rfl
  rw [hn] at hg'
  rcases List.mem_append.1 hg' with h' | h'
  · exact h g' h'
  · rw [List.mem_singleton.1 h']; exact hg

omit [DecidableEq FN] [DecidableEq PN] in
/-- `aInv_add` with the shape of the `KU` nodes and the invariant `I`. -/
theorem aInvX_add {ND : NDSpec} {T : Theory} {I : DGraph FN PN → Prop} {dg : DGraph FN PN}
    {pool : List (Nat × Nat)} (hi : AInvX ND T I dg pool)
    {g : GInst FN PN} {src : List (Nat × Nat)} (ok : NodeOk ND T dg g src)
    (hatt : AttRef g.ref) (hacts : ∀ a ∈ g.actions, a.name = "KU")
    (hsrc : ∀ (v : Nat) (c : Nat × Nat), src[v]? = some c →
      (∃ f, dg.conc c = some f ∧ f.persistent = true) ∨ c ∈ pool)
    (hshape : ∀ m, g.conclusions = [⟨"KU", true, [m]⟩] →
      PublicAtom T.sig m ∨ (∃ n, m = .fresh n) ∨
      (∃ f args, m = cn (sigSyms T.sig) (.app f args) ∧ canApply T.sig f args.length = true ∧
        ∀ a ∈ args, HasKU dg a) ∨
      (HasKD dg m ∧ ∀ f ∈ ND.ctorOnly T.sig, ∀ args, ¬ Semantics.EqE T.sig.acEquations m (.app f args)))
    (hbuilt : ∀ m, (g.conclusions = [⟨"KU", true, [m]⟩] ∨ g.conclusions = [⟨"KD", true, [m]⟩]) → m.Built T.sig)
    (hunion : "union" ∈ ctorOnly T.sig → g.ref = .destr "_union" → ∀ m,
      g.conclusions = [⟨"KD", true, [m]⟩] → ∀ x y, ¬ Semantics.EqE T.sig.acEquations m (.app "union" [x, y]))
    (hI : I (addNode dg g src)) :
    AInvX ND T I (addNode dg g src) (pool.filter (fun s => decide (s ∉ src))) ∧
      AExt dg (addNode dg g src) pool (pool.filter (fun s => decide (s ∉ src))) := by
  obtain ⟨hinv, hext⟩ := aInv_add hi.toAInv ok hatt hacts hsrc hbuilt
  have hku_mono : ∀ a, HasKU dg a → HasKU (addNode dg g src) a := fun a h => hext.hasKU h
  have hkd_mono : ∀ a, HasKD dg a → HasKD (addNode dg g src) a := fun a h => hext.hasKD h
  refine ⟨⟨hinv, ?_, fun hu => (hi.union hu).add (hunion hu), hI⟩, hext⟩
  intro i m hk
  rcases addNode_kuConc dg g src hk with ⟨_, hk'⟩ | ⟨_, hc⟩
  · rcases hi.shape i m hk' with h | h | ⟨f, args, h1, h2, h3⟩ | ⟨h1, h2⟩
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl ⟨f, args, h1, h2, fun a ha => hku_mono a (h3 a ha)⟩))
    · exact .inr (.inr (.inr ⟨hkd_mono m h1, h2⟩))
  · rcases hshape m hc with h | h | ⟨f, args, h1, h2, h3⟩ | ⟨h1, h2⟩
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl ⟨f, args, h1, h2, fun a ha => hku_mono a (h3 a ha)⟩))
    · exact .inr (.inr (.inr ⟨hkd_mono m h1, h2⟩))

/-- What a graph gains with further attacker nodes. -/
def GainsX (ND : NDSpec) (T : Theory) (I : DGraph FN PN → Prop) (dg dg' : DGraph FN PN)
    (pool pool' : List (Nat × Nat)) : Prop :=
  AInvX ND T I dg' pool' ∧ AExt dg dg' pool pool'

/-- `GainsX` for the standard deduction rules. -/
abbrev Gains (T : Theory) (dg dg' : DGraph FN PN) (pool pool' : List (Nat × Nat)) : Prop :=
  GainsX .std T (OverwriteInv T.sig) dg dg' pool pool'

omit [DecidableEq FN] [DecidableEq PN] in
theorem GainsX.refl {ND : NDSpec} {T : Theory} {I : DGraph FN PN → Prop} {dg : DGraph FN PN}
    {pool : List (Nat × Nat)} (hi : AInvX ND T I dg pool) : GainsX ND T I dg dg pool pool :=
  ⟨hi, AExt.refl dg pool⟩

omit [DecidableEq FN] [DecidableEq PN] in
theorem GainsX.trans {ND : NDSpec} {T : Theory} {I : DGraph FN PN → Prop} {dg dg' dg'' : DGraph FN PN}
    {p p' p'' : List (Nat × Nat)} (h1 : GainsX ND T I dg dg' p p') (h2 : GainsX ND T I dg' dg'' p' p'') :
    GainsX ND T I dg dg'' p p'' :=
  ⟨h2.1, h1.2.trans h2.2⟩

/-- The invariant `I` is kept by every attacker node of a rule of `ndRules` that keeps the
    attacker's invariant (what the lemmas below add). -/
def KeptByStd (ND : NDSpec) (T : Theory) (I : DGraph FN PN → Prop) : Prop :=
  ∀ (dg : DGraph FN PN) (pool : List (Nat × Nat)) (g : GInst FN PN) (src : List (Nat × Nat)),
    AInvX ND T I dg pool → NodeOk ND T dg g src → AttRef g.ref →
    (∃ r ∈ ndRules T.sig, ∃ θ : Semantics.GSubst FN PN, g = r.instC (sigSyms T.sig) θ) →
    (∀ (v : Nat) (c : Nat × Nat), src[v]? = some c →
      (∃ f, dg.conc c = some f ∧ f.persistent = true) ∨ c ∈ pool) →
    I (addNode dg g src)

/-- **What the attacker's nodes of `ndRules` need of a deduction `ND`**: it extends the
    standard one (`NDExt`), the signature satisfies `RewriteRoots`, and the
    nodes keep `ND`'s own invariant `I` (`KeptByStd`). -/
structure StdBase (ND : NDSpec) (X : List FunctionSymbolName) (T : Theory)
    (I : DGraph FN PN → Prop) : Prop where
  ext : NDExt ND T.sig X
  alg : RewriteRoots T.sig
  numeric : T.sig.nat = true → ∀ f ∈ ND.ctorOnly T.sig,
    f ≠ BuiltinConstant.natOne ∧ f ≠ BuiltinConstant.natPlus
  keep : KeptByStd ND T I

omit [DecidableEq FN] [DecidableEq PN] in
/-- The standard deduction rules. -/
theorem StdBase.std {T : Theory} (hl : RewriteRoots T.sig) : StdBase (FN := FN) (PN := PN) .std [] T (OverwriteInv T.sig) :=
  ⟨NDExt.std T.sig, hl, by
    intro _ f hf
    rw [NDSpec.std_ctorOnly,ctorOnly] at hf
    have : f = "pair" ∨ f = "union" := by split at hf <;> split at hf <;> simp_all
    rcases this with rfl | rfl <;> decide, by
    rintro dg p g src hi ok _ ⟨r, hr, θ, rfl⟩ _
    exact hi.inv.add_std hi.normal ok hr rfl⟩

section

variable {ND : NDSpec} {X : List FunctionSymbolName} {T : Theory} {I : DGraph FN PN → Prop}
  (hb : StdBase ND X T I) {θ0 : Semantics.GSubst FN PN} (h0 : θ0.RespectsSorts T.sig)

include hb h0

/-- Public names and canonical numerals have the same premise-free graph step.
    The rule variable must belong to the corresponding sort. -/
theorem add_public_node {dg : DGraph FN PN} {pool : List (Nat × Nat)}
    (hi : AInvX ND T I dg pool) {m : Msg FN PN} (ha : PublicAtom T.sig m)
    (hcn : cn (sigSyms T.sig) m = m) (hnot : ¬ HasKU dg m) :
    ∃ dg', GainsX ND T I dg dg' pool pool ∧
      ∃ g, dg'.nodes = dg.nodes ++ [g] ∧
        g.actions = [⟨"KU", false, [m]⟩] ∧ g.conclusions = [⟨"KU", true, [m]⟩] := by
  obtain ⟨k, ref, nm, hr, hatt, hneq, hdes, hsort, hbuilt, hirr⟩ :
      ∃ k ref nm, (⟨ref, ⟨nm, [], [kuAct (.var ⟨"x", k⟩)], [kuFact (.var ⟨"x", k⟩)]⟩⟩ : NRule) ∈ ndRules T.sig ∧
        AttRef ref ∧ ref ≠ .fresh ∧ ref ≠ .destr "_union" ∧ InDomain T.sig k m ∧ m.Built T.sig ∧ IrrM T.sig m := by
    rcases ha with ⟨p,rfl⟩ | ⟨hn,hm⟩
    · refine ⟨.pub, .pubConstr, "pub", ?_, trivial, by decide, by decide, ⟨p,rfl⟩, .pub _, irrM_pub hb.alg p⟩
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))
    · refine ⟨.nat, .natConstr, "nat", ?_, trivial, by decide, by decide, hm, .nat _ hn hm,
        hb.alg.irreducibleMod_domain (k := .nat) (by decide) hm⟩
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_append_right _ (by simp [hn, natRule]))))
  let r : NRule := ⟨ref, ⟨nm, [], [kuAct (.var ⟨"x", k⟩)], [kuFact (.var ⟨"x", k⟩)]⟩⟩
  let θ : Semantics.GSubst FN PN := fun _ => m
  let g := r.instS θ
  have hg : g = ⟨ref, [], [⟨"KU", false, [m]⟩], [⟨"KU", true, [m]⟩]⟩ := by
    simp [g, r, NRule.instS, Semantics.Fact.instS, kuAct, kuFact, Term.inst_var, θ]
  have hcan : r.instC (sigSyms T.sig) θ = g :=
    instC_eq_instS_vars _ r θ (by simp [r, kuAct, kuFact]) (fun v _ => hcn)
  have att : AttRef g.ref := by rw [hg]; exact hatt
  have ok : NodeOk ND T dg g [] := by
    refine ⟨?_, ?_, by simp [hg], by simp, by simp, ?_, ?_, ?_, ?_⟩
    · obtain ⟨r', hr', θ', h1, he⟩ := inst_of_vars (T := T) (nd_mem (hb.ext.rules r hr)) (θ := θ) h0
        (fun v hv => by
          simp [ruleVars, r, kuAct, kuFact, Term.vars_var] at hv
          subst hv
          exact hsort)
      exact ⟨r', hr', θ', h1, hcan.symm.trans he⟩
    · rw [hg]; intro fa hfa u hu; simp at hfa; rcases hfa with rfl | rfl <;> simp at hu <;> subst hu <;> exact hirr
    · rw [hg]; simp [hneq]
    · rw [hg]; intro a hm i hk; simp at hm; subst hm; exact hnot ⟨i, hk⟩
    · rw [hg]; simp
    · rw [hg]; intro a hm f hf args he; simp at hm; subst hm
      rcases ha with ⟨p,rfl⟩ | ⟨hn,hnat⟩
      · cases eqE_pub (sigAxioms T.sig) he
      have hx := (isNat_of_eqE (sigAxioms T.sig) he).mp hnat
      exact False.elim ((isNat_sub hx (.refl _)).elim (hb.numeric hn f hf).1 (hb.numeric hn f hf).2)
  obtain ⟨hinv, hext⟩ := aInvX_add hi ok att (by rw [hg]; simp)
    (by simp) (by rw [hg]; intro a hm; simp at hm; subst hm; exact .inl ha)
    (by rw [hg]; intro a hm; simp at hm; subst hm; exact hbuilt)
    (by rw [hg]; intro _ h; exact False.elim (hdes h))
    (hb.keep _ _ _ _ hi ok att ⟨r, hr, θ, hcan.symm⟩ (by simp))
  rw [pool_filter_eq hi.toAInv (by simp)] at hinv hext
  exact ⟨_, ⟨hinv, hext⟩, g, rfl, by rw [hg], by rw [hg]⟩

theorem add_pub {dg : DGraph FN PN} {pool : List (Nat × Nat)} (hi : AInvX ND T I dg pool) (p : PN)
    (hnot : ¬ HasKU dg (.pub p)) :
    ∃ dg', GainsX ND T I dg dg' pool pool ∧ HasKU dg' (.pub p) := by
  obtain ⟨dg', h, g, hn, _, hc⟩ := add_public_node hb h0 hi (.inl ⟨p,rfl⟩) (cn_pub _ _) hnot
  exact ⟨dg', h, dg.nodes.length, g, by rw [hn]; simp, hc⟩

/-- `KU` of a fresh name, from a pool slot. -/
theorem add_fresh {dg : DGraph FN PN} {pool : List (Nat × Nat)} (hi : AInvX ND T I dg pool)
    {sl : Nat × Nat} (hsl : sl ∈ pool) {n : FN} (hc : dg.conc sl = some ⟨"Fr", false, [.fresh n]⟩)
    (hnot : ¬ HasKU dg (.fresh n)) :
    ∃ dg', GainsX ND T I dg dg' pool (pool.filter (fun s => decide (s ∉ [sl]))) ∧
      HasKU dg' (.fresh n) := by
  let r : NRule := ⟨.freshConstr, ⟨"fresh", [frFact vxFresh], [kuAct vxFresh], [kuFact vxFresh]⟩⟩
  have hr : r ∈ ndRules T.sig := List.mem_append_left _ <|
    List.mem_append_left _ (List.mem_append_left _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))
  let θ : Semantics.GSubst FN PN := fun _ => .fresh n
  let g := r.instS θ
  have hg : g = ⟨.freshConstr, [⟨"Fr", false, [.fresh n]⟩], [⟨"KU", false, [.fresh n]⟩],
      [⟨"KU", true, [.fresh n]⟩]⟩ := by
    simp [g, r, NRule.instS, Semantics.Fact.instS, kuAct, kuFact, frFact, vxFresh, Term.inst_var, Term.inst_pub, Term.inst_app, θ]
  have hirr : IrrM T.sig (Term.fresh n : Msg FN PN) := irrM_fresh hb.alg n
  have hcan : r.instC (sigSyms T.sig) θ = g :=
    instC_eq_instS_vars _ r θ (by simp [r, kuAct, kuFact, frFact, vxFresh]) (fun v _ => by simp [θ])
  have ok : NodeOk ND T dg g [sl] := by
    refine ⟨?_, ?_, by simp [hg], ?_, ?_, ?_, ?_, ?_, ?_⟩
    · obtain ⟨r', hr', θ', h1, he⟩ := inst_of_vars (T := T) (nd_mem (hb.ext.rules _ hr)) (θ := θ) h0
        (fun v hv => by
          simp [ruleVars, r, kuAct, kuFact, frFact, vxFresh, Term.vars_var, Term.vars_pub, Term.vars_app] at hv
          subst hv
          exact ⟨n, rfl⟩)
      exact ⟨r', hr', θ', h1, hcan.symm.trans he⟩
    · rw [hg]; intro fa hfa m hm
      simp at hfa; rcases hfa with rfl | rfl | rfl <;> simp at hm <;> subst hm <;> exact hirr
    · intro v c hv
      rw [hg]
      cases v with
      | zero => simp at hv; subst hv; simpa using hc
      | succ v => simp at hv
    · intro v c hv _
      cases v with
      | zero =>
        simp at hv; subst hv
        refine ⟨hi.poolUnused _ hsl, fun v' hv' => ?_⟩
        cases v' with
        | zero => rfl
        | succ _ => simp at hv'
      | succ v => simp at hv
    · rw [hg]; simp
    · rw [hg]; intro m hm i hk; simp at hm; subst hm; exact hnot ⟨i, hk⟩
    · rw [hg]; simp
    · rw [hg]; intro m hm f hf args he; simp at hm; subst hm
      cases eqE_fresh (sigAxioms T.sig) he
  have hsrc : ∀ (v : Nat) (c : Nat × Nat), [sl][v]? = some c →
      (∃ f, dg.conc c = some f ∧ f.persistent = true) ∨ c ∈ pool := fun v c hv => by
    cases v with
    | zero => simp at hv; subst hv; exact .inr hsl
    | succ v => simp at hv
  obtain ⟨hinv, hext⟩ := aInvX_add hi ok (by rw [hg]; trivial) (by rw [hg]; simp) hsrc
    (by rw [hg]; intro m hm; simp at hm; subst hm; exact .inr (.inl ⟨n, rfl⟩))
    (by rw [hg]; intro m hm; simp at hm; subst hm; exact .fresh n)
    (by rw [hg]; intro _ h; cases h)
    (hb.keep _ _ _ _ hi ok (by rw [hg]; trivial) ⟨r, hr, θ, hcan.symm⟩ hsrc)
  exact ⟨_, ⟨hinv, hext⟩, dg.nodes.length, g, addNode_node_len dg g [sl], by rw [hg]⟩

omit [DecidableEq FN] [DecidableEq PN] in
/-- `KU` of a message with a `KD` node, by coercion (not of an application of a symbol of
    `ND.ctorOnly`, modulo the axioms). -/
theorem add_coerce {dg : DGraph FN PN} {pool : List (Nat × Nat)} (hi : AInvX ND T I dg pool)
    {i : Nat} {m : Msg FN PN} (hkd : dg.kdConc i m)
    (hnc : ∀ f ∈ ND.ctorOnly T.sig, ∀ args, ¬ Semantics.EqE T.sig.acEquations m (.app f args))
    (hnot : ¬ HasKU dg m) :
    ∃ dg', GainsX ND T I dg dg' pool pool ∧ HasKU dg' m := by
  let r : NRule := ⟨.coerce, ⟨"coerce", [kdFact vx], [kuAct vx], [kuFact vx]⟩⟩
  have hr : r ∈ ndRules T.sig := List.mem_append_left _ <|
    List.mem_append_left _ (List.mem_append_left _ (List.mem_cons_self ..))
  let θ : Semantics.GSubst FN PN := fun _ => m
  let g := r.instS θ
  have hg : g = ⟨.coerce, [⟨"KD", true, [m]⟩], [⟨"KU", false, [m]⟩], [⟨"KU", true, [m]⟩]⟩ := by
    simp [g, r, NRule.instS, Semantics.Fact.instS, kuAct, kuFact, kdFact, vx, Term.inst_var, Term.inst_pub, Term.inst_app, θ]
  have hirr : IrrM T.sig m := irr_of_kdConc hi.normal hkd
  have hcan : r.instC (sigSyms T.sig) θ = g :=
    instC_eq_instS_vars _ r θ (by simp [r, kuAct, kuFact, kdFact, vx])
      (fun v _ => cn_of_kdConc hi.normal hkd)
  have hbm : m.Built T.sig := hi.built i m (.inr hkd)
  have ok : NodeOk ND T dg g [(i, 0)] := by
    refine ⟨?_, ?_, by simp [hg], ?_, ?_, ?_, ?_, ?_, ?_⟩
    · obtain ⟨r', hr', θ', h1, he⟩ := inst_of_vars (T := T) (nd_mem (hb.ext.rules _ hr)) (θ := θ) h0
        (fun v hv => by
          simp [ruleVars, r, kuAct, kuFact, kdFact, vx, Term.vars_var, Term.vars_pub, Term.vars_app] at hv
          subst hv
          exact hbm)
      exact ⟨r', hr', θ', h1, hcan.symm.trans he⟩
    · rw [hg]; intro fa hfa m' hm
      simp at hfa; rcases hfa with rfl | rfl | rfl <;> simp at hm <;> subst hm <;> exact hirr
    · intro v c hv
      rw [hg]
      cases v with
      | zero => simp at hv; subst hv; simpa using conc_of_kdConc hkd
      | succ v => simp at hv
    · intro v c hv hlin
      cases v with
      | zero =>
        simp at hv; subst hv
        obtain ⟨f, hf, hp⟩ := hlin
        rw [conc_of_kdConc hkd] at hf
        cases hf; cases hp
      | succ v => simp at hv
    · rw [hg]; simp
    · rw [hg]; intro m' hm i' hk; simp at hm; subst hm; exact hnot ⟨i', hk⟩
    · rw [hg]; simp
    · rw [hg]; intro m' hm f hf args he; simp at hm; subst hm
      exact absurd he (hnc f hf args)
  have hsrc : ∀ (v : Nat) (c : Nat × Nat), [(i, 0)][v]? = some c →
      (∃ f, dg.conc c = some f ∧ f.persistent = true) ∨ c ∈ pool := fun v c hv => by
    cases v with
    | zero => simp at hv; subst hv; exact .inl ⟨_, conc_of_kdConc hkd, rfl⟩
    | succ v => simp at hv
  obtain ⟨hinv, hext⟩ := aInvX_add hi ok (by rw [hg]; trivial) (by rw [hg]; simp) hsrc
    (by rw [hg]; intro m' hm; simp at hm; subst hm; exact .inr (.inr (.inr ⟨⟨i, hkd⟩, hnc⟩)))
    (by rw [hg]; intro m' hm; simp at hm; subst hm; exact hbm)
    (by rw [hg]; intro _ h; cases h)
    (hb.keep _ _ _ _ hi ok (by rw [hg]; trivial) ⟨r, hr, θ, hcan.symm⟩ hsrc)
  rw [pool_filter_eq hi.toAInv (by simp; exact ⟨_, conc_of_kdConc hkd, by simp⟩)] at hinv hext
  exact ⟨_, ⟨hinv, hext⟩, dg.nodes.length, g, addNode_node_len dg g _, by rw [hg]⟩

end

/-- The variables of a construction rule are `x.1`, …, `x.n`. -/
theorem ruleVars_constr (fs : FunSym) {v : Var} (h : v ∈ ruleVars (constrRule fs)) :
    ∃ i < fs.arity, v = ⟨s!"x.{i + 1}", .msg⟩ := by
  have hx : ∀ t ∈ (List.range fs.arity).map cvar, ∀ w ∈ t.vars,
      ∃ i < fs.arity, w = ⟨s!"x.{i + 1}", .msg⟩ := by
    intro t ht w hw
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 ht
    simp only [cvar, Term.vars_var, Term.vars_pub, Term.vars_app, List.mem_singleton] at hw
    exact ⟨i, List.mem_range.1 hi, hw⟩
  have hT : ∀ w ∈ (Term.app fs.name ((List.range fs.arity).map cvar)).vars,
      ∃ i < fs.arity, w = ⟨s!"x.{i + 1}", .msg⟩ := by
    intro w hw
    simp only [Term.vars_var, Term.vars_pub, Term.vars_app, List.mem_flatMap] at hw
    obtain ⟨t, ht, hw⟩ := hw
    exact hx t ht w hw
  simp only [ruleVars, constrRule, List.mem_flatMap] at h
  obtain ⟨fa, hfa, t, ht, hv⟩ := h
  simp only [List.mem_append, List.mem_map, List.mem_singleton] at hfa
  rcases hfa with (⟨x, hx', rfl⟩ | rfl) | rfl
  · simp only [kuFact, List.mem_singleton] at ht; rw [ht] at hv; exact hx x (List.mem_map.2 hx') v hv
  · simp only [kuAct, List.mem_singleton] at ht; rw [ht] at hv; exact hT v hv
  · simp only [kuFact, List.mem_singleton] at ht; rw [ht] at hv; exact hT v hv

section

variable {ND : NDSpec} {X : List FunctionSymbolName} {T : Theory} {I : DGraph FN PN → Prop}
  (hb : StdBase ND X T I) {θ0 : Semantics.GSubst FN PN} (h0 : θ0.RespectsSorts T.sig)

include hb h0

omit [DecidableEq FN] [DecidableEq PN] in
/-- A construction from `KU` nodes. If its conclusion is an application of a symbol of
    `ND.ctorOnly` modulo the axioms, the parts have `KU` nodes (`hctor`). -/
theorem add_constr_node (hE : EqFacts FN PN T.sig) {dg : DGraph FN PN} {pool : List (Nat × Nat)}
    (hi : AInvX ND T I dg pool)
    {f : FunctionSymbolName} {args : List (Msg FN PN)} (hcan : canApply T.sig f args.length = true)
    (hargs : ∀ a ∈ args, HasKU dg a) (hirr : IrrM T.sig (.app f args))
    (hnot : ¬ HasKU dg (cn (sigSyms T.sig) (.app f args)))
    (hctor : ∀ f' ∈ ND.ctorOnly T.sig, ∀ args',
      Semantics.EqE T.sig.acEquations (cn (sigSyms T.sig) (.app f args)) (.app f' args') →
      ∀ a ∈ args', HasKU dg (cn (sigSyms T.sig) a)) :
    ∃ dg', GainsX ND T I dg dg' pool pool ∧
      ∃ g, dg'.nodes = dg.nodes ++ [g] ∧
        g.actions = [⟨"KU", false, [(cn (sigSyms T.sig) (.app f args))]⟩] ∧
        g.conclusions = [⟨"KU", true, [(cn (sigSyms T.sig) (.app f args))]⟩] := by
  have hpub := isPublic_of_canApply hcan
  have hnd := not_destr_of_canApply hcan
  obtain ⟨fs, hfs, hfsp⟩ := List.any_eq_true.1 hpub
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hfsp
  obtain ⟨⟨hname, harity⟩, hpriv⟩ := hfsp
  let r := constrRule fs
  have hr : r ∈ ndRules T.sig := List.mem_append_left _ <|
    List.mem_append_left _ (List.mem_append_right _
      (List.mem_append_left _ (List.mem_map.2 ⟨fs, List.mem_filter.2 ⟨hfs, by rw [hpriv, hname, hnd]; rfl⟩, rfl⟩)))
  let θ : Semantics.GSubst FN PN := xval (fun k => (args[k - 1]?).getD (.pub (PubConst.const "")))
  have hvals : ((List.range fs.arity).map cvar).map (fun t => t.inst θ) = args := by
    apply List.ext_getElem
    · simp [harity]
    · intro i h1 h2
      simp only [List.getElem_map, List.getElem_range, cvar, Term.inst_var, Term.inst_pub, Term.inst_app, θ]
      rw [xval_x]
      simp [List.getElem?_eq_getElem h2]
  have hku_cn : ∀ a ∈ args, cn (sigSyms T.sig) a = a := by
    intro a ha
    obtain ⟨i, hk⟩ := hargs a ha
    exact cn_of_kuConc hi.normal hk
  have hvalsC : ((List.range fs.arity).map cvar).map (fun t => cn (sigSyms T.sig) (t.inst θ)) = args := by
    have : ((List.range fs.arity).map cvar).map (fun t => cn (sigSyms T.sig) (t.inst θ)) =
        (((List.range fs.arity).map cvar).map (fun t => t.inst θ)).map (cn (sigSyms T.sig)) := by
      simp [List.map_map, Function.comp_def]
    rw [this, hvals]
    conv => rhs; rw [← List.map_id args]
    exact List.map_congr_left (fun a ha => hku_cn a ha)
  have hku_irr : ∀ a ∈ args, IrrM T.sig a := by
    intro a ha
    obtain ⟨i, hk⟩ := hargs a ha
    exact irr_of_kuConc hi.normal hk
  have hku_built : ∀ a ∈ args, a.Built T.sig := by
    intro a ha
    obtain ⟨i, hk⟩ := hargs a ha
    exact hi.built i a (.inl hk)
  let g := r.instC (sigSyms T.sig) θ
  have hprems : g.premises = args.map (fun a => ⟨"KU", true, [a]⟩) := by
    rw [← hvalsC]
    simp [g, r, constrRule, NRule.instC, Semantics.Fact.instC, kuFact, List.map_map]
  have hconcs : g.conclusions = [⟨"KU", true, [cn (sigSyms T.sig) (.app f args)]⟩] := by
    simp only [g, r, constrRule, NRule.instC, Semantics.Fact.instC, kuFact, List.map_cons, List.map_nil,
      Term.inst_var, Term.inst_pub, Term.inst_app]
    rw [hvals, hname]
  have hacts : g.actions = [⟨"KU", false, [cn (sigSyms T.sig) (.app f args)]⟩] := by
    simp only [g, r, constrRule, NRule.instC, Semantics.Fact.instC, kuAct, List.map_cons, List.map_nil,
      Term.inst_var, Term.inst_pub, Term.inst_app]
    rw [hvals, hname]
  have hirrC : IrrM T.sig (cn (sigSyms T.sig) (.app f args)) := hirr.cn (sigAxioms T.sig)
  have href : g.ref = .constr fs.name := rfl
  let src := args.map (kuSrc dg)
  have hbuilt : Msg.Built T.sig (cn (sigSyms T.sig) (Term.app f args : Msg FN PN)) := by
    refine hE.cnBuilt _ (.app f args ?_ hku_built)
    simp only [Signature.hasSym, List.any_eq_true, Bool.and_eq_true, beq_iff_eq]
    exact ⟨fs, hfs, hname, harity⟩
  have ok : NodeOk ND T dg g src := by
    refine ⟨?_, ?_, by simp [src, hprems], ?_, ?_, ?_, ?_, ?_, ?_⟩
    · refine inst_of_vars_msg (T := T) (nd_mem (hb.ext.rules _ hr)) (θ := θ) h0 ?_ ?_
      · intro v hv
        obtain ⟨i, _, rfl⟩ := ruleVars_constr fs hv
        rfl
      · intro v hv
        obtain ⟨i, hi', rfl⟩ := ruleVars_constr fs hv
        simp only [θ]
        rw [xval_x]
        have hia : i < args.length := by omega
        simp only [Nat.add_sub_cancel, List.getElem?_eq_getElem hia, Option.getD_some]
        exact hku_built _ (List.getElem_mem hia)
    · intro fa hfa m hm
      rw [hprems, hacts, hconcs] at hfa
      simp only [List.mem_append, List.mem_map, List.mem_singleton] at hfa
      rcases hfa with (⟨a, ha, rfl⟩ | rfl) | rfl
      · simp at hm; rw [hm]; exact hku_irr a ha
      · simp at hm; rw [hm]; exact hirrC
      · simp at hm; rw [hm]; exact hirrC
    · intro v c hv
      simp only [src, List.getElem?_map, Option.map_eq_some_iff] at hv
      obtain ⟨a, ha, rfl⟩ := hv
      rw [hprems, List.getElem?_map, ha]
      simpa using kuSrc_spec (hargs a (List.mem_of_getElem? ha))
    · intro v c hv hlin
      simp only [src, List.getElem?_map, Option.map_eq_some_iff] at hv
      obtain ⟨a, ha, rfl⟩ := hv
      obtain ⟨f', hf', hp⟩ := hlin
      rw [kuSrc_spec (hargs a (List.mem_of_getElem? ha))] at hf'
      cases hf'; cases hp
    · intro h; rw [href] at h; cases h
    · intro m hm i hk; rw [hconcs] at hm; simp at hm; subst hm; exact hnot ⟨i, hk⟩
    · intro m hm; rw [hconcs] at hm; simp at hm
    · intro m hm f' hf' args' he; rw [hconcs] at hm; simp at hm; subst hm
      exact ⟨(by rw [href]; intro h; cases h), hctor f' hf' args' he⟩
  have hsrc : ∀ (v : Nat) (c : Nat × Nat), src[v]? = some c →
      (∃ f, dg.conc c = some f ∧ f.persistent = true) ∨ c ∈ pool := fun v c hv => by
    simp only [src, List.getElem?_map, Option.map_eq_some_iff] at hv
    obtain ⟨a, ha, rfl⟩ := hv
    exact .inl ⟨_, kuSrc_spec (hargs a (List.mem_of_getElem? ha)), rfl⟩
  obtain ⟨hinv, hext⟩ := aInvX_add hi ok (by rw [href]; trivial)
    (by rw [hacts]; simp) hsrc
    (by intro m hm; rw [hconcs] at hm; simp at hm; subst hm
        exact .inr (.inr (.inl ⟨f, args, rfl, hcan, hargs⟩)))
    (by intro m hm; rw [hconcs] at hm; simp at hm; subst hm; exact hbuilt)
    (by rw [href]; intro _ h; cases h)
    (hb.keep _ _ _ _ hi ok (by rw [href]; trivial) ⟨r, hr, θ, rfl⟩ hsrc)
  rw [pool_filter_eq hi.toAInv (by
    intro c hc
    simp only [src, List.mem_map] at hc
    obtain ⟨a, ha, rfl⟩ := hc
    exact ⟨_, kuSrc_spec (hargs a ha), by simp⟩)] at hinv hext
  exact ⟨_, ⟨hinv, hext⟩, g, rfl, hacts, hconcs⟩

omit [DecidableEq FN] [DecidableEq PN] in
theorem add_constr (hE : EqFacts FN PN T.sig) {dg : DGraph FN PN} {pool : List (Nat × Nat)}
    (hi : AInvX ND T I dg pool)
    {f : FunctionSymbolName} {args : List (Msg FN PN)} (hcan : canApply T.sig f args.length = true)
    (hargs : ∀ a ∈ args, HasKU dg a) (hirr : IrrM T.sig (.app f args))
    (hnot : ¬ HasKU dg (cn (sigSyms T.sig) (.app f args)))
    (hctor : ∀ f' ∈ ND.ctorOnly T.sig, ∀ args',
      Semantics.EqE T.sig.acEquations (cn (sigSyms T.sig) (.app f args)) (.app f' args') →
      ∀ a ∈ args', HasKU dg (cn (sigSyms T.sig) a)) :
    ∃ dg', GainsX ND T I dg dg' pool pool ∧ HasKU dg' (cn (sigSyms T.sig) (.app f args)) := by
  obtain ⟨dg', h, g, hn, _, hc⟩ := add_constr_node hb h0 hE hi hcan hargs hirr hnot hctor
  exact ⟨dg', h, dg.nodes.length, g, by rw [hn]; simp, hc⟩

omit [DecidableEq FN] [DecidableEq PN] in
/-- A destruction whose conclusion `KD` is new. The extra rebuilt-result
    rules are available in the standard deduction only. -/
theorem add_destr {dg : DGraph FN PN} {pool : List (Nat × Nat)} (hi : AInvX ND T I dg pool)
    {r : NRule} (hr : r ∈ ndRules T.sig ∨
      (ND = .std ∧ I = OverwriteInv T.sig) ∧ r ∈ resultRules T.sig) {nm : String} (href : r.ref = .destr nm)
    {t0 t1 : TheoryTerm} {kus : List TheoryTerm}
    (hp : r.rule.premises = kdFact t0 :: kus.map kuFact) (ha : r.rule.actions = [])
    (hc : r.rule.conclusions = [kdFact t1])
    (hsort : ∀ v ∈ ruleVars r, v.sort = .msg) (ρ : Semantics.GSubst FN PN)
    (hvρ : ∀ v ∈ ruleVars r, (ρ v).Built T.sig)
    {i : Nat} (hkρ : dg.kdConc i (cn (sigSyms T.sig) (t0.inst ρ))) (huρ : ∀ u ∈ kus, HasKU dg (cn (sigSyms T.sig) (u.inst ρ)))
    (hfp : (cn (sigSyms T.sig) (t1.inst ρ)).HasFreshPriv T.sig) (hirr : IrrM T.sig (cn (sigSyms T.sig) (t1.inst ρ)))
    (hb1 : (cn (sigSyms T.sig) (t1.inst ρ)).Built T.sig)
    (hnkd : ¬ HasKD dg (cn (sigSyms T.sig) (t1.inst ρ))) (hnku : ¬ HasKU dg (cn (sigSyms T.sig) (t1.inst ρ)))
    (hU : "union" ∈ ctorOnly T.sig → nm = "_union" → ∀ x y,
      ¬ Semantics.EqE T.sig.acEquations (cn (sigSyms T.sig) (t1.inst ρ)) (.app "union" [x, y])) :
    ∃ dg', GainsX ND T I dg dg' pool pool ∧ HasKD dg' (cn (sigSyms T.sig) (t1.inst ρ)) := by
  have hmem : r ∈ ND.rules T.sig := by
    rcases hr with hr | ⟨⟨hstd, _⟩, hr⟩
    · exact hb.ext.rules _ hr
    · rw [hstd, NDSpec.std_rules]; exact List.mem_append_right _ hr
  obtain ⟨θ, i0, hvb, hkd, hkus, heq, hprep⟩ :
      ∃ θ : GSubst FN PN, ∃ i0 : Nat,
        (∀ v ∈ ruleVars r, (θ v).Built T.sig) ∧
        dg.kdConc i0 (cn (sigSyms T.sig) (t0.inst θ)) ∧
        (∀ u ∈ kus, u.inst θ = u.inst ρ) ∧ t1.inst θ = t1.inst ρ ∧
        (r ∈ ndRules T.sig ∨ I = OverwriteInv T.sig ∧
          Prepared T.sig dg (r.instC (sigSyms T.sig) θ) i0) := by
    rcases hr with hr | ⟨⟨_, hI⟩, hr⟩
    · exact ⟨ρ, i, hvρ, hkρ, fun _ _ => rfl, rfl, .inl hr⟩
    · have hprev : OverwriteInv T.sig dg := hI ▸ hi.inv
      obtain ⟨θ, j, hb, hk, hku, hc, hp⟩ := hprev.prepare hr hp hc ρ hvρ hkρ
      exact ⟨θ, j, hb, hk, hku, hc, .inr ⟨hI, hp⟩⟩
  have hku : ∀ u ∈ kus, HasKU dg (cn (sigSyms T.sig) (u.inst θ)) := by
    intro u hu
    rw [hkus u hu]
    exact huρ u hu
  rw [← heq] at hfp hirr hb1 hnkd hnku hU ⊢
  let g := r.instC (sigSyms T.sig) θ
  have hprems : g.premises = ⟨"KD", true, [cn (sigSyms T.sig) (t0.inst θ)]⟩ :: kus.map (fun u => ⟨"KU", true, [cn (sigSyms T.sig) (u.inst θ)]⟩) := by
    simp [g, NRule.instC, hp, Semantics.Fact.instC, kdFact, kuFact, List.map_map]
  have hconcs : g.conclusions = [⟨"KD", true, [cn (sigSyms T.sig) (t1.inst θ)]⟩] := by
    simp [g, NRule.instC, hc, Semantics.Fact.instC, kdFact]
  have hacts : g.actions = [] := by simp [g, NRule.instC, ha]
  have href' : g.ref = .destr nm := href
  let src := (i0, 0) :: kus.map (fun u => kuSrc dg (cn (sigSyms T.sig) (u.inst θ)))
  have hsrcF : ∀ (v : Nat) (c : Nat × Nat), src[v]? = some c →
      dg.conc c = g.premises[v]? ∧ ∃ f, dg.conc c = some f ∧ f.persistent = true := by
    intro v c hv
    rw [hprems]
    cases v with
    | zero =>
      simp only [src, List.getElem?_cons_zero, Option.some.injEq] at hv; subst hv
      exact ⟨by simpa using conc_of_kdConc hkd, _, conc_of_kdConc hkd, rfl⟩
    | succ v =>
      simp only [src, List.getElem?_cons_succ, List.getElem?_map, Option.map_eq_some_iff] at hv
      obtain ⟨u, hu, rfl⟩ := hv
      have := kuSrc_spec (hku u (List.mem_of_getElem? hu))
      exact ⟨by simp [List.getElem?_map, hu, this], _, this, rfl⟩
  have ok : NodeOk ND T dg g src := by
    refine ⟨?_, ?_, by simp [src, hprems], fun v c hv => (hsrcF v c hv).1, ?_, ?_, ?_, ?_, ?_⟩
    · exact inst_of_vars_msg (T := T) (nd_mem hmem) (θ := θ) h0 hsort hvb
    · intro fa hfa m hm
      rw [hprems, hacts, hconcs] at hfa
      simp only [List.mem_append, List.mem_cons, List.mem_map, List.not_mem_nil, or_false] at hfa
      rcases hfa with (rfl | ⟨u, hu, rfl⟩) | rfl
      · simp at hm; subst hm; exact irr_of_kdConc hi.normal hkd
      · simp at hm; subst hm
        obtain ⟨j, hj⟩ := hku u hu
        exact irr_of_kuConc hi.normal hj
      · simp at hm; subst hm; exact hirr
    · intro v c hv hlin
      obtain ⟨_, f, hf, hpf⟩ := hsrcF v c hv
      obtain ⟨f', hf', hp'⟩ := hlin
      rw [hf] at hf'; cases hf'; rw [hpf] at hp'; cases hp'
    · intro h; rw [href'] at h; cases h
    · intro m hm; rw [hconcs] at hm; simp at hm
    · intro m hm; rw [hconcs] at hm; simp at hm; subst hm
      exact ⟨fun i h => hnkd ⟨i, h⟩, fun i h => hnku ⟨i, h⟩, hfp⟩
    · intro m hm; rw [hconcs] at hm; simp at hm
  obtain ⟨hinv, hext⟩ := aInvX_add hi ok (by rw [href']; trivial) (by rw [hacts]; simp)
    (fun v c hv => .inl (hsrcF v c hv).2)
    (by intro m hm; rw [hconcs] at hm; simp at hm)
    (by intro m hm; rw [hconcs] at hm; simp at hm; subst hm; exact hb1)
    (by intro hu h m hm; rw [href'] at h; cases h; rw [hconcs] at hm; simp at hm; subst hm; exact hU hu rfl)
    (by
      rcases hprep with hr | ⟨hI, hready⟩
      · exact hb.keep _ _ _ _ hi ok (by rw [href']; trivial) ⟨r, hr, θ, rfl⟩
          (fun v c hv => .inl (hsrcF v c hv).2)
      · have hprev : OverwriteInv T.sig dg := hI ▸ hi.inv
        rw [hI]
        apply hprev.add_destr hi.normal ok hready rfl
        intro v c hv
        simp only [src, List.getElem?_cons_succ, List.getElem?_map, Option.map_eq_some_iff] at hv
        obtain ⟨u, hu, rfl⟩ := hv
        exact ⟨_, kuSrc_spec (hku u (List.mem_of_getElem? hu))⟩)
  rw [pool_filter_eq hi.toAInv (by
    intro c hc
    simp only [src, List.mem_cons, List.mem_map] at hc
    rcases hc with rfl | ⟨u, hu, rfl⟩
    · exact ⟨_, conc_of_kdConc hkd, by simp⟩
    · exact ⟨_, kuSrc_spec (hku u hu), by simp⟩)] at hinv hext
  exact ⟨_, ⟨hinv, hext⟩, dg.nodes.length, g, addNode_node_len dg g src, hconcs⟩

end

end Tamarin.Cert.NormalForm
