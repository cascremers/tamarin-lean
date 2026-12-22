import TamarinShared.Equations.ConvergentCheck
/-
  What the realisation of the attacker's knowledge (`Cert/NormalForm/Ctor.lean`,
  `Cert/NormalForm/Realize.lean`) needs of a deduction `ND` and its signature.

  The lemmas that realise the standard part of the deduction are stated for every deduction
  `ND` that extends the standard one (`NDExt`: the rules of `ndRules`, and the
  constructor-only symbols of `ctorOnly` and `X`), with an invariant `I` of its own that the
  standard nodes keep (`StdBase`, `Cert/NormalForm/AttNodes.lean`). `StdExt` collects what
  else they ask of `ND` and the signature:
  * the facts of the fragment that they use (for `GraphSig`, its fields and `root_redex`,
    `irrM_app_ac`): applications of element symbols to normal forms are normal (`elemIrr`),
    the stated equations avoid the AC, commutative and destructor symbols and return
    subterms, ground terms or checked rebuilt results. Ground right-hand sides of
    normal instances are normal (`groundIrr`), and an application of normal forms of a symbol
    outside `D` that is not normal has a root redex. In a completed table the chosen redex
    has a normal result (`rootRedex`);
  * the cases of the symbols of `X`, which the standard rules do not cover: a construction
    (`constrX`), and a `KD` node of an application of such a symbol (`kdX`, given the `KU`
    nodes of the subterms that have `KD` nodes, and the constructions of `ku_noFP`, which
    precede it and do not use it).
  `D` is the set of symbols whose applications `bk_realizeX` leaves to the deduction (its
  hypothesis `happ`). For the standard deduction rules (`NDSpec.std`, `X = D = []`, `I = OverwriteInv T.sig`) the
  fragment `GraphSig` gives all of it (`GraphSig.stdExt`).
-/
import TamarinCertCore.NormalForm.AttNodes
import TamarinCertCore.NormalForm.Elem
import TamarinShared.Common
import TamarinShared.Equations.NormaliseMultiset

namespace Tamarin.Cert.NormalForm

open Tamarin.Semantics Tamarin.Cert

variable {FN PN : Type} [PubConst PN] [DecidableEq FN] [DecidableEq PN]

/-- **What the realisation of the standard part of the deduction asks of a deduction `ND`**,
    its constructor-only symbols `X` beyond `ctorOnly`, the symbols `D` whose applications it
    realises itself, and its invariant `I` (see the module comment). -/
structure StdExt (ND : NDSpec) (X D : List FunctionSymbolName) (T : Theory)
    (I : DGraph FN PN → Prop) : Prop extends StdBase ND X T I where
  noNatElem : T.sig.nat = true → BuiltinConstant.natPlus ∉ elemSyms T.sig
  elemIrr : ∀ f ∈ elemSyms T.sig, ∀ args : List (Msg FN PN), (∀ a ∈ args, IrrM T.sig a) →
    IrrM T.sig (.app f args)
  avoid : ∀ r ∈ T.sig.rules, avoidsSyms (acNames T.sig ++ cNames T.sig) r.lhs = true ∧
    avoidsSyms (acNames T.sig ++ cNames T.sig) r.rhs = true
  destrAvoid : ∀ r ∈ T.sig.rules, avoidsSyms T.sig.destructors r.lhs = true ∧
    avoidsSyms T.sig.destructors r.rhs = true
  sc : ∀ r ∈ T.sig.rules, r.subtermConvergent T.sig.rules = true ∨
    (rebuiltResult T.sig r = true ∧ EquationTerm.declaredB T.sig r.rhs = true ∧
      ND = .std ∧ I = OverwriteInv T.sig)
  /-- Every rule, including the derived rules, follows from the stated equations. -/
  stated : ∀ e ∈ T.sig.rules, ∀ s : Nat → Msg FN PN,
    Semantics.EqE T.sig.equations (e.lhs.inst s) (e.rhs.inst s)
  groundIrr : ∀ e ∈ T.sig.rules, ∀ (f : FunctionSymbolName) (ps : List EquationTerm),
    e.lhs = .app f ps → e.rhs.vars = [] → ∀ s : Nat → Msg FN PN,
    (∀ q ∈ ps, IrrM T.sig (q.inst s)) → IrrM T.sig (e.rhs.inst s)
  rootRedex : ∀ (f : FunctionSymbolName) (args : List (Msg FN PN)), f ∉ D →
    (∀ a ∈ args, IrrM T.sig a) → ¬ IrrM T.sig (.app f args) →
    ∃ e ∈ T.sig.rules, ∃ (ps : List EquationTerm) (s : Nat → Msg FN PN), e.lhs = .app f ps ∧
      f ∉ (sigSyms T.sig).ac ∧ f ∉ (sigSyms T.sig).c ∧
      (ps.map (fun p => p.inst s)).map (cn (sigSyms T.sig)) = args.map (cn (sigSyms T.sig)) ∧
      (orderedResults T.sig = true → IrrM T.sig (e.rhs.inst s))
  constrX : ∀ {θ0 : Semantics.GSubst FN PN}, θ0.RespectsSorts T.sig →
    ∀ (dg : DGraph FN PN) (pool : List (Nat × Nat)), AInvX ND T I dg pool →
    ∀ f ∈ X, ∀ args : List (Msg FN PN), canApply T.sig f args.length = true →
      (∀ a ∈ args, HasKU dg a) → IrrM T.sig (.app f args) →
      ∃ dg', GainsX ND T I dg dg' pool pool ∧ HasKU dg' (cn (sigSyms T.sig) (.app f args))
  kdX : ∀ {θ0 : Semantics.GSubst FN PN}, θ0.RespectsSorts T.sig →
    ∀ (g : FunctionSymbolName) (args : List (Msg FN PN)),
    (∃ f ∈ X, ∃ bs, Semantics.EqE T.sig.acEquations (.app g args) (.app f bs)) →
    (∀ a ∈ args, ∀ m, Sub m a → ∀ (dg : DGraph FN PN) (pool : List (Nat × Nat)),
      AInvX ND T I dg pool → HasKD dg m → ∃ dg', GainsX ND T I dg dg' pool pool ∧ HasKU dg' m) →
    (∀ m : Msg FN PN, ¬ m.HasFreshPriv T.sig → IrrM T.sig m → m.Built T.sig →
      ∀ (dg : DGraph FN PN) (pool : List (Nat × Nat)), AInvX ND T I dg pool →
      ∃ dg', GainsX ND T I dg dg' pool pool ∧ HasKU dg' (cn (sigSyms T.sig) m)) →
    ∀ (dg : DGraph FN PN) (pool : List (Nat × Nat)), AInvX ND T I dg pool →
      HasKD dg (.app g args) → ∃ dg', GainsX ND T I dg dg' pool pool ∧ HasKU dg' (.app g args)

/-- **The fragment** `GraphSig` gives `StdExt` for the standard deduction rules. -/
theorem _root_.Tamarin.Cert.GraphSig.stdExt {T : Theory} (hl : GraphSig T.sig) :
    StdExt (FN := FN) (PN := PN) .std [] [] T (OverwriteInv T.sig) where
  toStdBase := StdBase.std hl.rewriteRoots
  noNatElem := hl.noNatElem
  elemIrr _ hf _ h := irrM_app_ac hl (.inl (elemSyms_ac hf)) h
  avoid := hl.avoid
  destrAvoid := hl.destrAvoid
  sc e he := (hl.sc e he).imp_right fun hc => ⟨hc, hl.rhs e he, rfl, rfl⟩
  stated _ he s := by
    rw [TamarinDyLean.eqE_iff]
    exact T.sig.eqE_rule hl.follows (fun _ h => by rw [hl.equations_eq]; exact List.mem_append_left _ h) he s
  groundIrr e he' f ps hlhs hv s hq := by
    have hav := hl.avoid e he'
    have hsc := (hl.sc e he').resolve_right fun hc => (rebuiltResult_spec hc).2.1 hv
    intro m' hm'
    rw [eqE_avoid_ground (sigAxioms T.sig) _ e.rhs hav.2 hv m' hm']
    rcases (Equation.subtermConvergent_spec hsc).2 with ⟨n, hn, _⟩ | ⟨_, hno⟩ | ⟨g', ps', hlr', q, hq', hocc⟩
    · rw [hn] at hv; simp [Term.vars_var] at hv
    · exact fun _ h => irreducible_of_noRedex (fun r hr => hl.lhsApp hr) _
        (ground_noRedex hv hno _) _ (Tamarin.Step.mono (fun _ hr => hl.rewrite_sub hr) h)
    · rw [hlhs] at hlr'
      simp only [Semantics.Term.app.injEq] at hlr'
      obtain ⟨-, rfl⟩ := hlr'
      have hsub := EquationTerm.sub_inst_of_occursIn s e.rhs q hocc
      exact ((hq q hq').sub hsub).irreducible
  rootRedex f args _ hargs h := by
    obtain ⟨r, hr, ps, θ, hL, hfac, hfc, hcn⟩ := root_redex hl hargs h
    by_cases ho : orderedResults T.sig = true
    · -- A derived rule cannot turn a normal argument into a redex.
      simp only [orderedResults, List.isEmpty_iff, Bool.and_eq_true] at ho
      obtain ⟨⟨⟨⟨-, hac⟩, -⟩, hred⟩, hst⟩ := ho
      have hp : ∀ a ∈ args, Irreducible T.sig.rules a := by
        intro a ha u hu
        obtain ⟨v, hv, e, her, s, hve⟩ := redex_of_step hu
        have hv' : Sub v a := by
          rcases hv with rfl | hv
          · exact .refl _
          · exact sub_of_subSynt hv
        obtain ⟨w, hw, r, hr, t, hw'⟩ := T.sig.redex_stated_of_rule hred her s
        rw [hve] at hv'
        have hnormal := (((hargs a ha).sub hv').sub hw).irreducible
        rw [hw', hl.rewriteRules_eq] at hnormal
        exact hnormal _ (Tamarin.Step.root hr t)
      -- Prefer the first matching rule. A later rule may return a redex.
      cases hfind : T.sig.rules.findSome? (fun r => r.grewrite? f.text args) with
      | none =>
        apply False.elim
        apply h
        rw [IrrM, hac, irreducibleMod_nil]
        exact irreducible_app (fun _ hr => hl.lhsApp (hl.rewrite_sub hr))
          (fun _ hr => List.findSome?_eq_none_iff.1 hfind _ (hl.rewrite_sub hr))
          (fun _ ha => (hargs _ ha).irreducible)
      | some t =>
        obtain ⟨e, he, hm⟩ := List.exists_of_findSome?_eq_some hfind
        obtain ⟨g, ps, s, hlhs, _, rfl, hargsEq⟩ := Equation.grewrite?_some hm
        rw [hlhs, EquationTerm.inst_app] at hargsEq
        obtain ⟨rfl, heq⟩ := Semantics.Term.app.inj hargsEq
        refine ⟨e, he, ps, s.fn, hlhs, hfac, hfc, by rw [heq], ?_⟩
        intro _
        have hirr := (rootStable_of_check hst).root g.text args hp
        simp [rootNf, hfind] at hirr
        rw [IrrM, hac, irreducibleMod_nil]
        exact fun _ hv => hirr _ (Tamarin.Step.mono (fun _ hm => hl.rewrite_sub hm) hv)
    · exact ⟨r, hr, ps, θ, hL, hfac, hfc, hcn, fun h => (ho h).elim⟩
  constrX _ _ _ _ _ hf := by simp at hf
  kdX _ _ _ h := by obtain ⟨_, hf, _⟩ := h; simp at hf

/-- In the fragment with pairing, the pairing symbol has no axioms. -/
theorem pair_free {sig : Signature}
    (hav : ∀ r ∈ sig.rules, avoidsSyms (acNames sig ++ cNames sig) r.lhs = true ∧
      avoidsSyms (acNames sig ++ cNames sig) r.rhs = true) (hpair : pairingOk sig = true) :
    "pair" ∉ (sigSyms sig).ac ∧ "pair" ∉ (sigSyms sig).c := by
  simp only [pairingOk, Bool.and_eq_true, List.any_eq_true] at hpair
  obtain ⟨⟨_, ⟨e, he, hef⟩⟩, _⟩ := hpair
  have hav := (hav e he).1
  rw [isFstRule_eq hef] at hav
  simp only [avoidsSyms, avoidsSymsList, Bool.and_eq_true, Bool.not_eq_true', Bool.and_true] at hav
  have hn : "pair" ∉ acNames sig ++ cNames sig := fun hm => by
    rw [List.contains_iff_mem.2 hm] at hav; cases hav.2
  exact ⟨fun h => hn (List.mem_append_left _ h), fun h => hn (List.mem_append_right _ h)⟩

/-- In the fragment with pairing, the attacker applies the pairing symbol: it is public, and it
    is not a destructor, since a stated equation applies it. -/
theorem pair_canApply {sig : Signature}
    (hav : ∀ r ∈ sig.rules, avoidsSyms sig.destructors r.lhs = true ∧
      avoidsSyms sig.destructors r.rhs = true) (hpair : pairingOk sig = true) :
    canApply sig "pair" 2 = true := by
  simp only [pairingOk, Bool.and_eq_true, List.any_eq_true] at hpair
  obtain ⟨⟨⟨⟨hpp, _⟩, _⟩, ⟨e, he, hef⟩⟩, _⟩ := hpair
  have hav := (hav e he).1
  rw [isFstRule_eq hef] at hav
  simp only [avoidsSyms, avoidsSymsList, Bool.and_eq_true, Bool.not_eq_true', Bool.and_true] at hav
  exact canApply_mk hpp hav.2

omit [PubConst PN] [DecidableEq FN] [DecidableEq PN] in
/-- The canonical representative of an application that equals an application of `f` modulo
    the axioms is an application of `f`, with as many arguments. -/
theorem eqE_cn_root {S : ACSyms} {AC : List Equation} (hax : ACAxioms S AC)
    {g f : FunctionSymbolName} {args args' : List (Msg FN PN)}
    (he : Semantics.EqE AC (cn S (.app g args)) (.app f args')) : g = f ∧ args'.length = args.length := by
  have e := cn_eq_of_eqE hax he
  rw [cn_idem hax, cn_app, cn_app] at e
  obtain ⟨as, h1, h1l⟩ := cnApp_root S g (args.map (cn S))
  obtain ⟨bs, h2, h2l⟩ := cnApp_root S f (args'.map (cn S))
  rw [h1, h2] at e
  simp only [Semantics.Term.app.injEq] at e
  obtain ⟨rfl, rfl⟩ := e
  exact ⟨rfl, by simpa using h2l.symm.trans h1l⟩

theorem forall_mem_pair {α : Type} {P : α → Prop} {x y : α} (h : P x ∧ P y) : ∀ a ∈ [x, y], P a := by
  intro a ha
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl
  · exact h.1
  · exact h.2

end Tamarin.Cert.NormalForm
