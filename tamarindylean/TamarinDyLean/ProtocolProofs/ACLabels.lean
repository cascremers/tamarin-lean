/-
  The label theory for user-defined multisets (design document §14 item 38, D205).

  `KnownEqs` excludes user-defined AC symbols (`Signature.ac`). A user multiset (an AC symbol without
  unit, `ACSym.unit = none`, possibly with an element destructor) gets the treatment of the builtin
  union: its nodes are generic (the meet of their elements' labels; the shape `.other`, as `union`),
  `app` normalises it as `mkUnionN` (`TamarinDyLean/ProtocolProofs/ACMultiset.lean`), and the attacker may take an
  element of a sum it knows (`App.attackerKnows`' third clause, Tamarin's deconstruction rule for the
  element destructor), as `d_union` for the builtin. No change to `Labels.lean`: `KnownEqsAC sig` asks
  `KnownEqs` of the theory without its AC symbols (`Signature.noAC`; `app` agrees with it on every other
  symbol, `app_noAC`) and that each AC symbol is such a multiset (`ACSym.knownB`: not a builtin's
  symbol, no role, public, at the root of no equation). The same meet-label argument applies
  to a user-defined exclusive or with a public unit and no role. For pad-group parity labels,
  see `ACPadLabels.lean`.
-/
import TamarinDyLean.ProtocolProofs.ACMultiset
import TamarinDyLean.ProtocolProofs.Labels

namespace Tamarin

open Semantics

open DY

set_option linter.unusedSectionVars false

/-- The theory without its user-defined AC symbols. -/
def Semantics.Signature.noAC (sig : Signature) : Signature := { sig with ac := [] }

section Known

variable [AppRoles]

/-- A user-defined AC symbol that the label theory knows: a multiset, or an exclusive or with a unit `e`,
    whose symbol is not a builtin's, has no role, is public, and is at the root of no equation; its unit
    (if any) likewise is not a builtin's symbol, has no role and is public. -/
def Semantics.ACSym.knownB (sig : Signature) (s : ACSym) : Bool :=
  (match s.unit with
   | none => true
   | some e => !(reserved.contains e) && AppRoles.role e == none && AppRoles.priv e == false) &&
  !(reserved.contains s.name) && AppRoles.role s.name == none &&
    AppRoles.priv s.name == false && !((sig.rules.filterMap Equation.root?).contains s.name)

/-- **The theory's equations and AC symbols are known to the label theory** (D205): `KnownEqs` of the
    theory without its AC symbols, and every AC symbol a user multiset (`ACSym.knownB`). -/
structure KnownEqsAC (sig : Signature) : Prop where
  base : KnownEqs sig.noAC
  acOk : sig.ac.all (ACSym.knownB sig) = true

theorem KnownEqsAC.of_mem {sig : Signature} (hk : KnownEqsAC sig) {s : ACSym} (hs : s ∈ sig.ac) :
    (∀ e, s.unit = some e → e ∉ reserved ∧ AppRoles.role e = none ∧ AppRoles.priv e = false) ∧
      s.name ∉ reserved ∧ AppRoles.role s.name = none ∧ AppRoles.priv s.name = false ∧
      (sig.rules.filterMap Equation.root?).contains s.name = false := by
  have h := List.all_eq_true.1 hk.acOk s hs
  simp only [ACSym.knownB, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  refine ⟨fun e he => ?_, fun hm => ?_, h3, h4, h5⟩
  · rw [he] at h1
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at h1
    obtain ⟨⟨h1a, h1b⟩, h1c⟩ := h1
    exact ⟨fun hm => by simp [hm] at h1a, h1b, h1c⟩
  · simp [hm] at h2

end Known

section Attacker

variable [Bytes.Def] [Bytes.Has AppF] [Bytes.Has Literal.BytesPart.Functor] [Bytes.Has Random.BytesPart.Functor]

/-- `app` agrees with the theory without AC symbols on the symbols that are not AC symbols. -/
theorem app_noAC {sig : Signature} {f : String} (h : sig.acSym? f = none) (args : List Bytes) :
    Tamarin.app sig f args = Tamarin.app sig.noAC f args := by
  unfold Tamarin.app Signature.noAC
  simp only [Signature.acSym?, List.find?_nil] at h ⊢
  rw [h]

variable [ExecTrace.Def] [ProofTrace.Def] [AppPreds] [AppRoles]

/-- The symbol of a user multiset is not one of the builtins' that `app` normalises. -/
theorem app_acSym {sig : Signature} (hk : KnownEqsAC sig) {s : ACSym} {f : String} (hs : sig.acSym? f = some s)
    (args : List Bytes) : s.name = f ∧ Tamarin.app sig f args = mkAC s args := by
  have hmem : s ∈ sig.ac := List.mem_of_find?_eq_some hs
  have hname : s.name = f := by simpa using List.find?_some hs
  obtain ⟨-, hres, -, -, hroot⟩ := hk.of_mem hmem
  subst hname
  refine ⟨rfl, ?_⟩
  have hnu : s.name ≠ "union" := fun h => hres (by rw [h]; simp [reserved])
  have hnx : s.name ≠ "xor" := fun h => hres (by rw [h]; simp [reserved])
  have hdh : Signature.dhSyms.contains s.name = false := by
    rw [Bool.eq_false_iff]; intro h
    have hall : ∀ x ∈ Signature.dhSyms, x ∈ reserved := by decide
    exact hres (hall _ (by simpa using h))
  have hbp : Signature.bpSyms.contains s.name = false := by
    rw [Bool.eq_false_iff]; intro h
    have hall : ∀ x ∈ Signature.bpSyms, x ∈ reserved := by decide
    exact hres (hall _ (by simpa using h))
  have hfs : sig.rules.findSome? (fun r => r.rewrite? s.name args) = none := by
    apply List.findSome?_eq_none_iff.2
    intro r hr
    cases hrw : r.rewrite? s.name args with
    | none => rfl
    | some b =>
      exfalso
      have := List.mem_filterMap.2 ⟨r, hr, Equation.root?_of_rewrite hrw⟩
      simp only [List.contains_eq_mem, decide_eq_false_iff_not] at hroot
      exact hroot this
  unfold Tamarin.app
  simp only [hnu, hnx, hdh, hbp, decide_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte, hfs, hs]

variable [Bytes.Invariants.Def] [Bytes.Invariants.Has App.invariants] [Bytes.Invariants.Lawful]

/-- A user multiset's nodes are generic. -/
theorem shape_acSym {u : String} (hres : u ∉ reserved) (hrole : AppRoles.role u = none)
    (hpriv : AppRoles.priv u = false) (args : List Bytes) : shape u args = .other := by
  have hres' : u ∉ destructors ∧ u ∉ Signature.dhSyms ∧ u ∉ Signature.bpSyms ∧ u ≠ "senc" ∧ u ≠ "aenc" ∧
      u ≠ "sign" ∧ u ≠ "revealSign" ∧ u ≠ "h" ∧ u ≠ "xor" := by
    have h := hres
    simp only [reserved, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, not_or] at h
    obtain ⟨⟨⟨h1, -, -, h4, h5, h6, h7, h8, -, -, h11, -⟩, h13⟩, h14⟩ := h
    exact ⟨h1, h13, h14, h4, h5, h6, h7, h8, h11⟩
  have hdh : "exp" ∈ Signature.dhSyms := by decide
  have hbp : "pmult" ∈ Signature.bpSyms := by decide
  obtain ⟨-, -, hb, h4, h5, h6, h7, h8, h11⟩ := hres'
  simp only [Signature.bpSyms, List.mem_cons, List.not_mem_nil, or_false, not_or] at hb
  have hexp : u ≠ "exp" := fun h => hres (by rw [h]; simp [reserved, hdh])
  unfold shape
  split
  all_goals first
    | (exfalso; simp_all; done)
    | (simp only [hres, hrole, hpriv, ↓reduceIte]; rfl)

/-- The elements of a publishable value, read as a sum of the user multiset `u`, are publishable. -/
theorem unionArgsN_publishable {u : String} (hres : u ∉ reserved) (hrole : AppRoles.role u = none)
    (hpriv : AppRoles.priv u = false) {tr : ProofTrace} {b : Bytes} (h : b.Publishable tr) :
    ∀ a ∈ unionArgsN u b, a.Publishable tr := by
  intro a ha
  unfold unionArgsN at ha
  split at ha
  · next x hx =>
    split at ha
    · next hs =>
      have hb := eq_node_of_view hx
      rw [hs] at hb
      rw [hb] at h
      exact node_args_publishable (fun hd => hres (by simp [reserved, hd])) (shape_acSym hres hrole hpriv _)
        (fun hp => hres (by simp [reserved, hp])) h a ha
    · simp only [List.mem_singleton] at ha; subst ha; exact h
  · simp only [List.mem_singleton] at ha; subst ha; exact h

/-- **A sum of the user multiset `u` of publishable values is publishable.** -/
theorem mkUnionN_publishable {u : String} (hres : u ∉ reserved) (hrole : AppRoles.role u = none)
    (hpriv : AppRoles.priv u = false) {tr : ProofTrace} {args : List Bytes}
    (h : ∀ a ∈ args, a.Publishable tr) : (mkUnionN u args).Publishable tr := by
  have hel : ∀ a ∈ (args.flatMap (unionArgsN u)).mergeSort ule, a.Publishable tr := by
    intro a ha
    rw [List.mem_mergeSort] at ha
    obtain ⟨b, hb, hab⟩ := List.mem_flatMap.1 ha
    exact unionArgsN_publishable hres hrole hpriv (h b hb) a hab
  unfold mkUnionN
  split
  · next x hx => exact hel x (by rw [hx]; simp)
  · exact node_publishable hel (.inr hpriv)

/-- The elements of a publishable value, read as a sum of the user AC symbol `s`, are publishable. -/
theorem acArgs_publishable {s : ACSym} (hres : s.name ∉ reserved) (hrole : AppRoles.role s.name = none)
    (hpriv : AppRoles.priv s.name = false) {tr : ProofTrace} {b : Bytes} (h : b.Publishable tr) :
    ∀ a ∈ acArgs s b, a.Publishable tr := by
  intro a ha
  unfold acArgs at ha
  split at ha
  · next x hx =>
    split at ha
    · next hs =>
      have hb := eq_node_of_view hx
      rw [hs] at hb
      rw [hb] at h
      exact node_args_publishable (fun hd => hres (by simp [reserved, hd])) (shape_acSym hres hrole hpriv _)
        (fun hp => hres (by simp [reserved, hp])) h a ha
    · split at ha
      · simp at ha
      · simp only [List.mem_singleton] at ha; subst ha; exact h
  · simp only [List.mem_singleton] at ha; subst ha; exact h

/-- The elements of a value with the invariant, read as a sum of `s`, have the invariant. -/
theorem acArgs_Invariant {s : ACSym} {tr : ProofTrace} {b : Bytes} (h : b.Invariant tr) :
    ∀ a ∈ acArgs s b, a.Invariant tr := by
  intro a ha
  unfold acArgs at ha
  split at ha
  · next x hx =>
    split at ha
    · next hs =>
      have hb := eq_node_of_view hx
      rw [hs] at hb
      rw [hb] at h
      exact ((node_Invariant _ _ tr).1 h).1 a ha
    · split at ha
      · simp at ha
      · simp only [List.mem_singleton] at ha; subst ha; exact h
  · simp only [List.mem_singleton] at ha; subst ha; exact h

/-- **A sum of the user AC symbol `s` of publishable values is publishable** (a multiset, or an
    exclusive or: cancelling keeps some of the elements, and its unit is a public constant). -/
theorem mkAC_publishable {s : ACSym} (hres : s.name ∉ reserved) (hrole : AppRoles.role s.name = none)
    (hpriv : AppRoles.priv s.name = false)
    (hunit : ∀ e, s.unit = some e → e ∉ reserved ∧ AppRoles.role e = none ∧ AppRoles.priv e = false)
    {tr : ProofTrace} {args : List Bytes} (h : ∀ a ∈ args, a.Publishable tr) : (mkAC s args).Publishable tr := by
  have hel : ∀ a ∈ (args.flatMap (acArgs s)).mergeSort (fun a b => compare a b != .gt), a.Publishable tr := by
    intro a ha
    rw [List.mem_mergeSort] at ha
    obtain ⟨b, hb, hab⟩ := List.mem_flatMap.1 ha
    exact acArgs_publishable hres hrole hpriv (h b hb) a hab
  have hel' : ∀ a ∈ (if s.unit.isSome then xorCancel ((args.flatMap (acArgs s)).mergeSort
      (fun a b => compare a b != .gt)) else (args.flatMap (acArgs s)).mergeSort (fun a b => compare a b != .gt)),
      a.Publishable tr := by
    split
    · exact fun a ha => hel a (mem_of_mem_xorCancel ha)
    · exact hel
  unfold mkAC
  dsimp only
  generalize (if s.unit.isSome then xorCancel ((args.flatMap (acArgs s)).mergeSort
      (fun a b => compare a b != .gt)) else (args.flatMap (acArgs s)).mergeSort (fun a b => compare a b != .gt)) = l at hel'
  split
  · next _ e he => exact node_publishable (by simp) (.inr (hunit e he).2.2)
  · next _ _ x => exact hel' x (by simp)
  · exact node_publishable hel' (.inr hpriv)

/-- **A sum of the user AC symbol `s` of values with the invariant has the invariant.** -/
theorem mkAC_Invariant {s : ACSym} (hres : s.name ∉ reserved) (hrole : AppRoles.role s.name = none)
    (hpriv : AppRoles.priv s.name = false)
    (hunit : ∀ e, s.unit = some e → e ∉ reserved ∧ AppRoles.role e = none ∧ AppRoles.priv e = false)
    {tr : ProofTrace} {args : List Bytes} (h : ∀ a ∈ args, a.Invariant tr) : (mkAC s args).Invariant tr := by
  have hel : ∀ a ∈ (args.flatMap (acArgs s)).mergeSort (fun a b => compare a b != .gt), a.Invariant tr := by
    intro a ha
    rw [List.mem_mergeSort] at ha
    obtain ⟨b, hb, hab⟩ := List.mem_flatMap.1 ha
    exact acArgs_Invariant (h b hb) a hab
  have hel' : ∀ a ∈ (if s.unit.isSome then xorCancel ((args.flatMap (acArgs s)).mergeSort
      (fun a b => compare a b != .gt)) else (args.flatMap (acArgs s)).mergeSort (fun a b => compare a b != .gt)),
      a.Invariant tr := by
    split
    · exact fun a ha => hel a (mem_of_mem_xorCancel ha)
    · exact hel
  unfold mkAC
  dsimp only
  generalize (if s.unit.isSome then xorCancel ((args.flatMap (acArgs s)).mergeSort
      (fun a b => compare a b != .gt)) else (args.flatMap (acArgs s)).mergeSort (fun a b => compare a b != .gt)) = l at hel'
  split
  · next _ e he =>
    obtain ⟨h1, h2, h3⟩ := hunit e he
    exact node_Invariant_other (shape_acSym h1 h2 h3 _) (by simp)
  · next _ _ x => exact hel' x (by simp)
  · exact node_Invariant_other (shape_acSym hres hrole hpriv _) hel'

/-- **Applying a function symbol to publishable values gives a publishable value**, for a theory
    with user AC symbols (`app_publishable` of the theory without them, and the sums). -/
theorem app_publishableAC {sig : Signature} (hb : KnownEqsAC sig)
    {tr : ProofTrace} (f : String) (args : List Bytes) (h : ∀ a ∈ args, a.Publishable tr)
    (hpriv : f ∈ reserved ∨ AppRoles.priv f = false := by
      first | exact Or.inl (by decide) | exact Or.inr rfl | decide)
    (hdrop : sig.dh = false ∨ DHDropAt tr := by exact Or.inl rfl)
    (hpt : AppPreds.ptPub = none ∨ BPDropAt tr := by exact Or.inl rfl) :
    (Tamarin.app sig f args).Publishable tr := by
  cases hs : sig.acSym? f with
  | none =>
    rw [app_noAC hs]
    exact app_publishable hb.base f args h hpriv hdrop hpt
  | some s =>
    obtain ⟨rfl, he⟩ := app_acSym hb hs args
    rw [he]
    obtain ⟨hunit, hres, hrole, hp, -⟩ := hb.of_mem (List.mem_of_find?_eq_some hs)
    exact mkAC_publishable hres hrole hp hunit h

/-- **The attacker's applications keep publishability** (DyLean's attacker-knowledge theorem, for
    the generic nodes), for a theory with user multisets: applying a public symbol, taking an element
    of a builtin multiset union (`d_union`) or of a sum of a user multiset (its element destructor). -/
theorem App.attackerPublishableAC [Trace.Invariant.Def] [DHDrop] [BPDrop] {sig : Signature}
    (hb : KnownEqsAC sig) : Bytes.publishable_of_attackerKnows.Part (App.attackerKnows sig) where
  pf := by
    intro b tr hinv hp
    rcases hp with ⟨f, args, hpub, rfl, hargs⟩ | ⟨-, m, args, hm, hv, hmem⟩ | ⟨s, hs, -, m, args, hm, hv, hmem⟩
    · exact app_publishableAC hb f args hargs
        (.inr (hb.base.priv_of_public (Signature.isPublic_of_canApply (sig := sig.noAC) hpub)))
        (.inr (DHDrop.pf tr hinv)) (BPDrop.pf tr hinv)
    · have he := eq_node_of_view hv
      rw [he] at hm
      exact node_args_publishable (f := "union") (args := args) (by decide) (shape_union _) (by decide) hm b hmem
    · have he := eq_node_of_view hv
      rw [he] at hm
      obtain ⟨-, hres, hrole, hpriv, -⟩ := hb.of_mem hs
      exact node_args_publishable (fun hd => hres (by simp [reserved, hd])) (shape_acSym hres hrole hpriv _)
        (fun hpk => hres (by simp [reserved, hpk])) hm b hmem

/-- A builtin's symbol is not a user multiset's. -/
theorem KnownEqsAC.acSym?_reserved {sig : Signature} (hk : KnownEqsAC sig) {f : String} (hf : f ∈ reserved) :
    sig.acSym? f = none := by
  cases hs : sig.acSym? f with
  | none => rfl
  | some s =>
    have hname : s.name = f := by simpa using List.find?_some hs
    exact absurd (hname ▸ hf) (hk.of_mem (List.mem_of_find?_eq_some hs)).2.1

/-- Tuples are those of the theory without AC symbols (`pair` is a builtin's symbol). -/
theorem tuple_noAC {sig : Signature} (hk : KnownEqsAC sig) : ∀ xs : List Bytes, tuple sig xs = tuple sig.noAC xs
  | [] => rfl
  | [_] => rfl
  | x :: y :: rest => by
    simp only [tuple]
    rw [app_noAC (hk.acSym?_reserved (by decide)), tuple_noAC hk (y :: rest)]

variable [Bytes.Invariants.Has Literal.BytesPart.invariants]

/-- `tuple_Invariant` for a theory with user multisets. -/
theorem tuple_InvariantAC {sig : Signature} (hb : KnownEqsAC sig) (hms : (sig.multiset && "pair" == "union") = false)
    {tr : ProofTrace} {xs : List Bytes} (hne : xs ≠ []) (h : ∀ a ∈ xs, a.Invariant tr) :
    (tuple sig xs).Invariant tr := by
  rw [tuple_noAC hb]; exact tuple_Invariant hb.base hms hne h

/-- `tuple_publishable` for a theory with user multisets. -/
theorem tuple_publishableAC {sig : Signature} (hb : KnownEqsAC sig) (hms : (sig.multiset && "pair" == "union") = false)
    {tr : ProofTrace} {xs : List Bytes} (hne : xs ≠ []) (h : ∀ a ∈ xs, a.Publishable tr) :
    (tuple sig xs).Publishable tr := by
  rw [tuple_noAC hb]; exact tuple_publishable hb.base hms hne h

/-- `tuple_args_publishable` for a theory with user multisets. -/
theorem tuple_args_publishableAC {sig : Signature} (hb : KnownEqsAC sig)
    (hms : (sig.multiset && "pair" == "union") = false) {tr : ProofTrace} {xs : List Bytes}
    (h : (tuple sig xs).Publishable tr) (hne : xs ≠ []) : ∀ a ∈ xs, a.Publishable tr := by
  rw [tuple_noAC hb] at h; exact tuple_args_publishable hb.base hms h hne

/-- **The arguments of a publishable sum of the user multiset `u` are publishable**
    (`mkUnion_args_publishable` for `u`). -/
theorem mkUnionN_args_publishable {u : String} (hres : u ∉ reserved) (hrole : AppRoles.role u = none)
    (hpriv : AppRoles.priv u = false) {tr : ProofTrace} {args : List Bytes}
    (h : (mkUnionN u args).Publishable tr) : ∀ a ∈ args, a.Publishable tr := by
  have hel : ∀ x ∈ (args.flatMap (unionArgsN u)).mergeSort ule, x.Publishable tr := by
    unfold mkUnionN at h
    split at h
    · next y hy => intro x hx; rw [hy] at hx; simp only [List.mem_singleton] at hx; subst hx; exact h
    · exact node_args_publishable (fun hd => hres (by simp [reserved, hd])) (shape_acSym hres hrole hpriv _)
        (fun hp => hres (by simp [reserved, hp])) h
  intro a ha
  have hsub : ∀ x ∈ unionArgsN u a, x.Publishable tr := fun x hx =>
    hel x ((List.mem_mergeSort).2 (List.mem_flatMap.2 ⟨a, ha, hx⟩))
  unfold unionArgsN at hsub
  split at hsub
  · next v hv =>
    split at hsub
    · next hs =>
      have hb := eq_node_of_view hv
      rw [hs] at hb
      rw [hb]
      exact node_publishable hsub (.inr hpriv)
    · exact hsub a (by simp)
  · exact hsub a (by simp)

/-- `app_reserved` for a theory with user AC symbols. -/
theorem app_reservedAC {sig : Signature} (hk : KnownEqsAC sig) {f : String} {args : List Bytes}
    (hms : (sig.multiset && f == "union" || sig.dh && Signature.dhSyms.contains f ||
      sig.xor && f == "xor" || sig.dh && sig.bp && Signature.bpSyms.contains f) = false)
    (hf : f ∈ reserved) (hd : f ∉ destructors) : Tamarin.app sig f args = node f args := by
  rw [app_noAC (hk.acSym?_reserved hf)]; exact app_reserved hk.base hms hf hd

/-- A pair, for a theory with user AC symbols. -/
theorem pair_nodeAC {sig : Signature} (hk : KnownEqsAC sig) (hms : (sig.multiset && "pair" == "union") = false)
    (a b : Bytes) : tuple sig [a, b] = node "pair" [a, b] := by
  rw [tuple_noAC hk]; exact pair_node hk.base hms a b

/-- `tuple_args_Invariant` for a theory with user AC symbols. -/
theorem tuple_args_InvariantAC {sig : Signature} (hb : KnownEqsAC sig)
    (hms : (sig.multiset && "pair" == "union") = false) {tr : ProofTrace} {xs : List Bytes}
    (h : (tuple sig xs).Invariant tr) : ∀ a ∈ xs, a.Invariant tr := by
  rw [tuple_noAC hb] at h; exact tuple_args_Invariant hb.base hms h

/-- `tuple_corrupt` for a theory with user AC symbols. -/
theorem tuple_corruptAC {sig : Signature} (hb : KnownEqsAC sig) (hms : (sig.multiset && "pair" == "union") = false)
    {tr : ProofTrace} {trL : ExecTrace} {xs : List Bytes}
    (h : ((tuple sig xs).label tr).IsCorrupt trL) : ∀ a ∈ xs, (a.label tr).IsCorrupt trL := by
  rw [tuple_noAC hb] at h; exact tuple_corrupt hb.base hms h

/-- `tuple_canFlow` for a theory with user AC symbols. -/
theorem tuple_canFlowAC {sig : Signature} (hb : KnownEqsAC sig) (hms : (sig.multiset && "pair" == "union") = false)
    {tr : ProofTrace} {L : Label} {xs : List Bytes} (hne : xs ≠ [])
    (h : ∀ a ∈ xs, (a.label tr).CanFlow L tr.erase) : ((tuple sig xs).label tr).CanFlow L tr.erase := by
  rw [tuple_noAC hb]; exact tuple_canFlow hb.base hms hne h

end Attacker

end Tamarin
