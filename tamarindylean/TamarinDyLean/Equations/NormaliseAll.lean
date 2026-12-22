import TamarinShared.EquationList
/-
  The normaliser decides the equational theory, for every combination of the algorithmic
  built-ins and user-defined AC symbols.

  A theory may enable several of the built-ins `multiset`, `xor`, `diffie-hellman` and
  `bilinear-pairing` (which includes Diffie-Hellman), and declare function symbols with the
  attribute `[AC]`. The normalising constructor `app` (`Semantics/Term.lean`) then normalises
  several families of symbols itself: the sum symbols (`union`, `xor`, the user-defined AC
  symbols), the symbols of Diffie-Hellman, and those of bilinear pairing. This file proves, for
  every such signature (`val_eq_iff_eqE_all`, and `eval_eq_iff_eqE_all` for `GTerm`),

    `t.val sig fv pv = u.val sig fv pv ↔ EqE sig.allEquations t u`

  for messages `t`, `u` whose sums and products have two arguments (`SumBinary sig.flat`; every
  message built from the signature is one, `Semantics.Msg.Built.flatBinary`). Here `sig.allEquations`
  are the rules of the signature (`sig.rules`: the theory's own equations, and its derived
  rules), those of the built-ins that are enabled, as the book states them, and the equations of
  the user-defined AC symbols (`ACSym.eqs`). Without user-defined AC symbols, and if the derived
  rules follow from the theory's equations (`Signature.derivedFollow`,
  `Equations/DerivedRules.lean`), they generate the equational theory of the signature,
  `sig.equations` (`val_eq_iff_eqE_builtins`).

  The hypotheses (`NormSig`, from the decidable checks `Signature.flatOK` and
  `Signature.normFree`, `Signature.normSig`): the normalised symbols are apart, that is, sum
  symbols with the same name are the same, no unit is the name of a sum symbol, and no sum
  symbol or unit is a symbol of an enabled built-in; the theory's own equations are
  subterm-convergent, confluent as rewriting on terms, and mention no normalised symbol and no
  unit. (`NormSig` asks less of a unit than the check: no equation rewrites it. An equation
  such as `f(zero) = zero` is allowed.) The direction from right to left holds for all messages
  (`val_respects_all`), and the direction from left to right does not need confluence
  (`eqE_of_val_eq_all`).

  The proof instantiates `NormaliseFamilies.lean`. The flat symbols are the sum symbols and,
  with Diffie-Hellman, the product (`Signature.flat`); the invariant of values says, with
  Diffie-Hellman, that every node is in its normal form at the root, and with bilinear pairing
  also in the normal form of bilinear pairing (`NF`). Each family is normalised on canonical
  arguments: the sums (`sum_normalisesOn`), Diffie-Hellman (`dh_normalisesOn`) and bilinear
  pairing (`bp_normalisesOn`). A family that is not enabled has no symbols. The canonical
  normal forms (`exists_canon_val_all`) and the lemmas that take a value apart
  (`val_node_inv_all`, `val_sum_inv_all`) follow in the same way.
-/
import TamarinDyLean.Equations.NormaliseBP

set_option linter.unusedSectionVars false

namespace Tamarin

open Semantics

open DY

variable {FN PN : Type} [DecidableEq FN] [DecidableEq PN]

/-! ## The normalised symbols and the equations of a signature -/

/-- The symbols whose applications the model keeps flat: the sum symbols of the built-ins
    `multiset` and `xor`, the user-defined AC symbols and, with Diffie-Hellman, the product. -/
def Semantics.Signature.flat (sig : Signature) : List ACSym :=
  sig.sums ++ sig.ac ++ (if sig.dh then [multSym] else [])

/-- The symbols of Diffie-Hellman and of bilinear pairing that the model normalises: those of
    the built-ins that are enabled (bilinear pairing only with Diffie-Hellman). -/
def Semantics.Signature.builtinSyms (sig : Signature) : List String :=
  (if sig.dh then Signature.dhSyms else []) ++ (if sig.dh && sig.bp then Signature.bpSyms else [])

/-- The symbols that the model normalises itself: the sum symbols, and those of Diffie-Hellman
    and bilinear pairing. -/
def Semantics.Signature.normSyms (sig : Signature) : List String :=
  sumNames (sig.sums ++ sig.ac) ++ sig.builtinSyms

/-- The units of the sum symbols. -/
def Semantics.Signature.unitSyms (sig : Signature) : List String := (sig.sums ++ sig.ac).filterMap (·.unit)


theorem Semantics.Signature.mem_flat {sig : Signature} {s : ACSym} :
    s ∈ sig.flat ↔ s ∈ sig.sums ++ sig.ac ∨ (sig.dh = true ∧ s = multSym) := by
  unfold Signature.flat
  cases sig.dh <;> simp [or_assoc]

theorem Semantics.Signature.mem_builtinSyms {sig : Signature} {f : String} :
    f ∈ sig.builtinSyms ↔ (sig.dh = true ∧ f ∈ Signature.dhSyms) ∨
      (sig.dh = true ∧ sig.bp = true ∧ f ∈ Signature.bpSyms) := by
  unfold Signature.builtinSyms
  cases sig.dh <;> cases sig.bp <;> simp

theorem Semantics.Signature.mem_famEquations {sig : Signature} {r : Equation} :
    r ∈ sig.famEquations ↔ (sig.multiset = true ∧ r ∈ unionSym.eqs) ∨ (sig.xor = true ∧ r ∈ xorSym.eqs) ∨
      (sig.dh = true ∧ r ∈ dhEquations) ∨ (sig.dh = true ∧ sig.bp = true ∧ r ∈ bpEquations) ∨
      ∃ s ∈ sig.ac, r ∈ s.eqs := by
  unfold Signature.famEquations sumEqs
  rw [unionSym_eqs, xorSym_eqs, ← dhEqs_eq, ← bpEqs_eq]
  cases sig.multiset <;> cases sig.xor <;> cases sig.dh <;> cases sig.bp <;>
    simp [List.mem_flatMap, or_assoc]

/-- No equation of the theory mentions a normalised symbol or the unit of a sum symbol
    (decidable, e.g. by `decide`). -/
def Semantics.Signature.normFree (sig : Signature) : Bool :=
  sig.rules.all fun r => r.lhs.avoids (sig.normSyms ++ sig.unitSyms) && r.rhs.avoids (sig.normSyms ++ sig.unitSyms)

/-- The normalised symbols are apart (decidable, e.g. by `decide`): flat symbols with the same
    name are the same, no unit is the name of a flat symbol, none is named `⊥`, and no sum
    symbol or unit is a symbol of Diffie-Hellman or bilinear pairing. -/
def Semantics.Signature.flatOK (sig : Signature) : Bool :=
  (sig.flat.all fun s => sig.flat.all fun s' => s.name != s'.name || s == s') &&
  (sig.flat.all fun s => sig.flat.all fun s' => s.unit != some s'.name) &&
  (sig.flat.all fun s => s.name != "⊥") &&
  ((sig.sums ++ sig.ac).all fun s => !sig.builtinSyms.contains s.name &&
    match s.unit with
    | some e => !sig.builtinSyms.contains e
    | none => true)

/-- **The signatures of the theorem.** The normalised symbols are apart, root rewriting with
    the theory's own equations gives normal forms (`RootStable`; subterm-convergent equations
    are an instance, `Signature.normSig`), and these equations mention no normalised symbol and
    do not rewrite the unit of a sum symbol: no left-hand side is a unit. -/
structure NormSig (sig : Signature) : Prop where
  syms : SumSyms sig.flat
  apart : ∀ s ∈ sig.sums ++ sig.ac, s.name ∉ sig.builtinSyms ∧ ∀ e, s.unit = some e → e ∉ sig.builtinSyms
  stable : RootStable sig.rules
  free : ∀ r ∈ sig.rules, r.lhs.avoids sig.normSyms = true ∧ r.rhs.avoids sig.normSyms = true
  unit : ∀ r ∈ sig.rules, ∀ g ps, r.lhs = .app g ps → g ∉ sig.unitSyms

theorem Semantics.Signature.normSigOfStable {sig : Signature} (hok : sig.flatOK = true) (stable : RootStable sig.rules)
    (hfree : sig.normFree = true) : NormSig sig := by
  simp only [Signature.flatOK, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq,
    beq_iff_eq, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at hok
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hok
  have hfr : ∀ r ∈ sig.rules, r.lhs.avoids (sig.normSyms ++ sig.unitSyms) = true ∧
      r.rhs.avoids (sig.normSyms ++ sig.unitSyms) = true :=
    fun r hr => by simpa [Signature.normFree] using List.all_eq_true.1 hfree r hr
  refine ⟨⟨fun s hs s' hs' e => ?_, fun s hs s' hs' => h2 s hs s' hs', fun s hs => h3 s hs⟩, fun s hs => ?_,
    stable,
    fun r hr => ⟨EquationTerm.avoids_mono (fun _ h => List.mem_append_left _ h) _ (hfr r hr).1,
      EquationTerm.avoids_mono (fun _ h => List.mem_append_left _ h) _ (hfr r hr).2⟩,
    fun r hr g ps hl hg => ?_⟩
  · rcases h1 s hs s' hs' with h | h
    · exact absurd e h
    · exact h
  · obtain ⟨ha, hb⟩ := h4 s hs
    refine ⟨ha, fun e he => ?_⟩
    rw [he] at hb
    simpa using hb
  · have h := (hfr r hr).1
    rw [hl] at h
    exact (EquationTerm.avoids_app h).1 (List.mem_append_right _ hg)

theorem Semantics.Signature.normSig {sig : Signature} (hok : sig.flatOK = true) (hsc : sig.subtermConvergent = true)
    (hfree : sig.normFree = true) : NormSig sig :=
  Signature.normSigOfStable hok
    (rootStable_of_subtermConvergent (by simpa [Signature.subtermConvergent] using hsc)) hfree

section All

variable [Bytes.Def] [Bytes.Has AppF]
variable [Bytes.Has Literal.BytesPart.Functor] [Bytes.Has Random.BytesPart.Functor]
variable {fv : FN → Bytes} {pv : PN → Bytes} {sig : Signature}

/-! ## How `app` treats the symbols -/

theorem NormSig.sums_mem (_hs : NormSig sig) {s : ACSym} (h : s ∈ sig.sums ++ sig.ac) : s ∈ sig.flat :=
  Signature.mem_flat.2 (.inl h)

theorem NormSig.name_mem (_hs : NormSig sig) {s : ACSym} (h : s ∈ sig.sums ++ sig.ac) : s.name ∈ sig.normSyms :=
  List.mem_append_left _ (List.mem_map_of_mem (f := (·.name)) h)

/-- No left-hand side is an application of a normalised symbol, or a unit. -/
theorem NormSig.root_ne (hs : NormSig sig) {r : Equation} (hr : r ∈ sig.rules) {g : String} {ps : List EquationTerm}
    (hl : r.lhs = .app g ps) : g ∉ sig.normSyms ++ sig.unitSyms := by
  have h := (hs.free r hr).1
  rw [hl] at h
  intro hg
  rcases List.mem_append.1 hg with hg | hg
  · exact (EquationTerm.avoids_app h).1 hg
  · exact hs.unit r hr g ps hl hg

/-- A sum symbol is normalised with `mkAC`. -/
theorem NormSig.app_sum (hs : NormSig sig) {s : ACSym} (hmem : s ∈ sig.sums ++ sig.ac) (args : List Bytes) :
    app sig s.name args = mkAC s args := by
  have hnb := (hs.apart s hmem).1
  have e2 : (sig.dh && Signature.dhSyms.contains s.name) = false := by
    cases hdh : sig.dh with
    | false => rfl
    | true =>
      have : s.name ∉ Signature.dhSyms := fun h => hnb (Signature.mem_builtinSyms.2 (.inl ⟨hdh, h⟩))
      simp [this]
  have e3 : (sig.dh && sig.bp && Signature.bpSyms.contains s.name) = false := by
    cases hdh : sig.dh with
    | false => rfl
    | true =>
      cases hbp : sig.bp with
      | false => rfl
      | true =>
        have : s.name ∉ Signature.bpSyms := fun h => hnb (Signature.mem_builtinSyms.2 (.inr ⟨hdh, hbp, h⟩))
        rw [List.contains_eq_mem, decide_eq_false this]
        rfl
  by_cases hb : s ∈ sig.sums
  · rcases Signature.mem_sums hb with ⟨rfl, hms⟩ | ⟨rfl, hx⟩
    · rw [mkAC_unionSym]
      simp [app, hms, unionSym]
    · rw [mkAC_xorSym]
      have e1 : (sig.multiset && decide (xorSym.name = "union")) = false := by simp [xorSym]
      have e4 : (sig.xor && decide (xorSym.name = "xor")) = true := by simp [hx, xorSym]
      unfold app
      simp only [e1, e2, e3, e4, Bool.false_eq_true, ↓reduceIte]
  · have hsac : s ∈ sig.ac := (List.mem_append.1 hmem).resolve_left hb
    have hS := hs.syms
    have e1 : (sig.multiset && decide (s.name = "union")) = false := by
      cases hms : sig.multiset with
      | false => rfl
      | true =>
        have hu : unionSym ∈ sig.sums := by simp [Signature.sums, hms]
        have : s.name ≠ "union" := fun e =>
          hb (by rw [hS.name_inj s (hs.sums_mem hmem) unionSym (hs.sums_mem (List.mem_append_left _ hu)) e]; exact hu)
        simpa using this
    have e4 : (sig.xor && decide (s.name = "xor")) = false := by
      cases hx : sig.xor with
      | false => rfl
      | true =>
        have hu : xorSym ∈ sig.sums := by simp [Signature.sums, hx]
        have : s.name ≠ "xor" := fun e =>
          hb (by rw [hS.name_inj s (hs.sums_mem hmem) xorSym (hs.sums_mem (List.mem_append_left _ hu)) e]; exact hu)
        simpa using this
    have h3 : sig.rules.findSome? (fun r => r.rewrite? s.name args) = none := by
      apply List.findSome?_eq_none_iff.2
      intro r hr
      unfold Equation.rewrite?
      cases hl : r.lhs using EquationTerm.cases with
      | var n => rfl
      | app g ps =>
        have : g ≠ s.name := fun e => hs.root_ne hr hl (List.mem_append_left _ (e ▸ hs.name_mem hmem))
        simp [this]
    have h4 : sig.acSym? s.name = some s := by
      show sumOf sig.ac s.name = some s
      cases h : sumOf sig.ac s.name with
      | none => exact absurd rfl (sumOf_none.1 h s hsac)
      | some s' =>
        obtain ⟨hs', hn⟩ := sumOf_some h
        rw [hS.name_inj s' (hs.sums_mem (List.mem_append_right _ hs')) s (hs.sums_mem hmem) hn]
    unfold app
    simp only [e1, e2, e3, e4, Bool.false_eq_true, ↓reduceIte, h3, h4]

/-- A symbol of Diffie-Hellman is normalised with `dhApp`. -/
theorem app_dh_all (hdh : sig.dh = true) {f : String} (hf : f ∈ Signature.dhSyms) (args : List Bytes) :
    app sig f args = dhApp f args := by
  have e1 : (sig.multiset && decide (f = "union")) = false := by
    have : f ≠ "union" := by rintro rfl; simp [Signature.dhSyms] at hf
    simp [this]
  have e2 : (sig.dh && Signature.dhSyms.contains f) = true := by simp [hdh, hf]
  unfold app
  simp only [e1, e2, Bool.false_eq_true, ↓reduceIte]

/-- A symbol of bilinear pairing is normalised with `bpApp`. -/
theorem app_bp_all (hdh : sig.dh = true) (hbp : sig.bp = true) {f : String} (hf : f ∈ Signature.bpSyms)
    (args : List Bytes) : app sig f args = bpApp f args := by
  have hcases : f = "pmult" ∨ f = "em" := by simpa [Signature.bpSyms] using hf
  have e1 : (sig.multiset && decide (f = "union")) = false := by
    have : f ≠ "union" := by rcases hcases with rfl | rfl <;> decide
    simp [this]
  have e2 : (sig.dh && Signature.dhSyms.contains f) = false := by
    have : f ∉ Signature.dhSyms := by rcases hcases with rfl | rfl <;> decide
    simp [this]
  have e3 : (sig.dh && sig.bp && Signature.bpSyms.contains f) = true := by
    simpa [hdh, hbp] using hcases
  unfold app
  simp only [e1, e2, e3, Bool.false_eq_true, ↓reduceIte]

/-- **The setting of `NormaliseFamilies.lean`**, for a signature. -/
theorem NormSig.normModel (hs : NormSig sig) : NormModel sig sig.flat sig.normSyms where
  syms := hs.syms
  names := by
    intro s h
    rcases Signature.mem_flat.1 h with h | ⟨hdh, rfl⟩
    · exact hs.name_mem h
    · exact List.mem_append_right _ (Signature.mem_builtinSyms.2 (.inl ⟨hdh, by decide⟩))
  units := by
    intro s h e he hN
    rcases Signature.mem_flat.1 h with h' | ⟨-, rfl⟩
    · rcases List.mem_append.1 hN with hN | hN
      · obtain ⟨s', hs', hn⟩ := List.mem_map.1 hN
        exact hs.syms.unit_ne s h s' (hs.sums_mem hs') (by rw [he, hn])
      · exact (hs.apart s h').2 e he hN
    · simp [multSym] at he
  bot := by
    intro hN
    rcases List.mem_append.1 hN with hN | hN
    · obtain ⟨s', hs', hn⟩ := List.mem_map.1 hN
      exact hs.syms.bot_ne s' (hs.sums_mem hs') hn
    · rcases Signature.mem_builtinSyms.1 hN with ⟨-, h⟩ | ⟨-, -, h⟩
      · exact absurd h (by decide)
      · exact absurd h (by decide)
  other := by
    intro f hf args
    have hn1 : ∀ s ∈ sig.sums ++ sig.ac, s.name ≠ f := fun s h e => hf (e ▸ hs.name_mem h)
    have hn2 : f ∉ sig.builtinSyms := fun h => hf (List.mem_append_right _ h)
    have e1 : (sig.multiset && decide (f = "union")) = false := by
      cases hms : sig.multiset with
      | false => rfl
      | true =>
        have : unionSym.name ≠ f := hn1 unionSym (List.mem_append_left _ (by simp [Signature.sums, hms]))
        simpa [unionSym, eq_comm] using this
    have e2 : (sig.dh && Signature.dhSyms.contains f) = false := by
      cases hdh : sig.dh with
      | false => rfl
      | true =>
        have : f ∉ Signature.dhSyms := fun h => hn2 (Signature.mem_builtinSyms.2 (.inl ⟨hdh, h⟩))
        simp [this]
    have e3 : (sig.dh && sig.bp && Signature.bpSyms.contains f) = false := by
      cases hdh : sig.dh with
      | false => rfl
      | true =>
        cases hbp : sig.bp with
        | false => rfl
        | true =>
          have : f ∉ Signature.bpSyms := fun h => hn2 (Signature.mem_builtinSyms.2 (.inr ⟨hdh, hbp, h⟩))
          rw [List.contains_eq_mem, decide_eq_false this]
          rfl
    have e4 : (sig.xor && decide (f = "xor")) = false := by
      cases hx : sig.xor with
      | false => rfl
      | true =>
        have : xorSym.name ≠ f := hn1 xorSym (List.mem_append_left _ (by simp [Signature.sums, hx]))
        simpa [xorSym, eq_comm] using this
    have h5 : sig.acSym? f = none :=
      sumOf_none.2 fun s h => hn1 s (List.mem_append_right _ h)
    unfold app
    simp only [e1, e2, e3, e4, Bool.false_eq_true, ↓reduceIte, h5]
    cases sig.rules.findSome? (fun r => r.rewrite? f args) <;> rfl

theorem NormSig.normRules (hs : NormSig sig) : NormRules sig.flat sig.normSyms sig.rules where
  stable := hs.stable
  free := hs.free
  unit := by
    intro r hr g ps hl s h e
    rcases Signature.mem_flat.1 h with h' | ⟨-, rfl⟩
    · exact hs.root_ne hr hl (List.mem_append_right _ (List.mem_filterMap.2 ⟨s, h', e⟩))
    · simp [multSym] at e

theorem NormSig.dhModel (hs : NormSig sig) (hdh : sig.dh = true) : DHModel sig sig.flat where
  mult := Signature.mem_flat.2 (.inr ⟨hdh, rfl⟩)
  dh := fun f hf args => app_dh_all hdh hf args
  free := by
    intro f hf
    have hfd : f ∈ Signature.dhSyms := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl <;> decide
    have hfm : f ≠ "mult" := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl <;> decide
    refine sumOf_none.2 fun s h e => ?_
    rcases Signature.mem_flat.1 h with h' | ⟨-, rfl⟩
    · exact (hs.apart s h').1 (Signature.mem_builtinSyms.2 (.inl ⟨hdh, e ▸ hfd⟩))
    · exact hfm e.symm

theorem NormSig.bpModel (hs : NormSig sig) (hdh : sig.dh = true) (hbp : sig.bp = true) :
    BPModel sig sig.flat where
  bp := fun f hf args => app_bp_all hdh hbp hf args
  free := by
    intro f hf
    refine sumOf_none.2 fun s h e => ?_
    rcases Signature.mem_flat.1 h with h' | ⟨-, rfl⟩
    · exact (hs.apart s h').1 (Signature.mem_builtinSyms.2 (.inr ⟨hdh, hbp, e ▸ hf⟩))
    · rw [← e] at hf
      exact absurd hf (by decide)

/-! ## The invariant of values -/

/-- The invariant of values of a signature: with Diffie-Hellman every node is in its normal form
    at the root, and with bilinear pairing also in the normal form of bilinear pairing. -/
def NF (sig : Signature) (b : Bytes) : Prop :=
  (sig.dh = true → DHC b) ∧ (sig.dh = true → sig.bp = true → BPC b)

theorem valueInv_nf (sig : Signature) : ValueInv sig.normSyms (NF sig) where
  atom b h := ⟨fun _ => .leaf b h, fun _ _ => .leaf b h⟩
  app f bs hf h := by
    have hnb : f ∉ sig.builtinSyms := fun h' => hf (List.mem_append_right _ h')
    refine ⟨fun hdh => ?_, fun hdh hbp => ?_⟩
    · have hne : ∀ g ∈ Signature.dhSyms, f ≠ g := fun g hg e =>
        hnb (Signature.mem_builtinSyms.2 (.inl ⟨hdh, e ▸ hg⟩))
      refine .node f bs ⟨fun hf' => ?_, fun _ _ _ hf' => absurd hf' (hne "exp" (by decide))⟩
        (fun b hb => (h b hb).1 hdh)
      rcases hf' with hf' | hf' | hf'
      · exact absurd hf' (hne "mult" (by decide))
      · exact absurd hf' (hne "inv" (by decide))
      · exact absurd hf' (hne "one" (by decide))
    · have hne : ∀ g ∈ Signature.bpSyms, f ≠ g := fun g hg e =>
        hnb (Signature.mem_builtinSyms.2 (.inr ⟨hdh, hbp, e ▸ hg⟩))
      exact BPC_node_of_ne (hne "pmult" (by decide)) (hne "em" (by decide)) (fun b hb => (h b hb).2 hdh hbp)
  args f bs h b hb :=
    ⟨fun hdh => (DHC_node_iff.1 (h.1 hdh)).2 b hb, fun hdh hbp => (BPC_node_iff.1 (h.2 hdh hbp)).2 b hb⟩

/-- An application of a sum symbol to values that satisfy the invariant satisfies it. -/
theorem NormSig.nf_sum (hs : NormSig sig) {s : ACSym} (hmem : s ∈ sig.sums ++ sig.ac) {bs : List Bytes}
    (h : ∀ b ∈ bs, NF sig b) : NF sig (node s.name bs) := by
  have hnb := (hs.apart s hmem).1
  refine ⟨fun hdh => ?_, fun hdh hbp => ?_⟩
  · have hne : ∀ g ∈ Signature.dhSyms, s.name ≠ g := fun g hg e =>
      hnb (Signature.mem_builtinSyms.2 (.inl ⟨hdh, e ▸ hg⟩))
    refine .node _ bs ⟨fun hf' => ?_, fun _ _ _ hf' => absurd hf' (hne "exp" (by decide))⟩
      (fun b hb => (h b hb).1 hdh)
    rcases hf' with hf' | hf' | hf'
    · exact absurd hf' (hne "mult" (by decide))
    · exact absurd hf' (hne "inv" (by decide))
    · exact absurd hf' (hne "one" (by decide))
  · have hne : ∀ g ∈ Signature.bpSyms, s.name ≠ g := fun g hg e =>
      hnb (Signature.mem_builtinSyms.2 (.inr ⟨hdh, hbp, e ▸ hg⟩))
    exact BPC_node_of_ne (hne "pmult" (by decide)) (hne "em" (by decide)) (fun b hb => (h b hb).2 hdh hbp)

/-! ## The theorem -/

theorem Semantics.Signature.mem_allEquations_of_fam {sig : Signature} {r : Equation} (h : r ∈ sig.famEquations) :
    r ∈ sig.allEquations := by
  rw [sig.allEquations_eq]; exact List.mem_append_right _ h

/-- **Every message has a canonical normal form with the same value**, for every combination of
    the built-ins and user-defined AC symbols. -/
theorem hasCanonical_all (hd : AtomEmbedding fv pv) (hs : NormSig sig) :
    HasCanonical sig sig.flat fv pv (NF sig) sig.allEquations := by
  have hM := hs.normModel
  have hR := hs.normRules
  have hfamE : ∀ r ∈ sig.famEquations, r ∈ sig.allEquations := fun r h => Signature.mem_allEquations_of_fam h
  refine exists_canonical_norm hd hM hR (valueInv_nf sig)
    (fun r hr => by rw [sig.allEquations_eq]; exact List.mem_append_left _ hr) ?_
  intro f hf
  rcases List.mem_append.1 hf with hf | hf
  · -- a sum symbol
    obtain ⟨s, hmem, rfl⟩ := List.mem_map.1 hf
    refine sum_normalisesOn hd hM hR (valueInv_nf sig) (hs.sums_mem hmem) (hs.app_sum hmem)
      (fun bs h => hs.nf_sum hmem h) (fun r hr => hfamE r (Signature.mem_famEquations.2 ?_))
    rcases List.mem_append.1 hmem with hb | hb
    · rcases Signature.mem_sums hb with ⟨rfl, hms⟩ | ⟨rfl, hx⟩
      · exact .inl ⟨hms, hr⟩
      · exact .inr (.inl ⟨hx, hr⟩)
    · exact .inr (.inr (.inr (.inr ⟨s, hb, hr⟩)))
  · rcases Signature.mem_builtinSyms.1 hf with ⟨hdh, hfd⟩ | ⟨hdh, hbp, hfb⟩
    · -- a symbol of Diffie-Hellman
      refine dh_normalisesOn hd hM hR (hs.dhModel hdh)
        (fun g hg => List.mem_append_right _ (Signature.mem_builtinSyms.2 (.inl ⟨hdh, hg⟩)))
        (fun g hg bs h => ⟨fun _ => DHC_dhApp (fun b hb => (h b hb).1 hdh),
          fun _ hbp => BPC_dhApp hg (fun b hb => (h b hb).2 hdh hbp)⟩)
        (fun r hr => hfamE r (Signature.mem_famEquations.2 (.inr (.inr (.inl ⟨hdh, hr⟩))))) hfd
    · -- a symbol of bilinear pairing
      refine bp_normalisesOn hd hM hR (hs.dhModel hdh) (hs.bpModel hdh hbp)
        (fun g hg => List.mem_append_right _ (Signature.mem_builtinSyms.2 (.inl ⟨hdh, hg⟩)))
        (fun g hg => List.mem_append_right _ (Signature.mem_builtinSyms.2 (.inr ⟨hdh, hbp, hg⟩)))
        (fun g hg bs h => ⟨fun _ => DHC_bpApp hg (fun b hb => (h b hb).1 hdh),
          fun _ _ => BPC_bpApp g (fun b hb => (h b hb).2 hdh hbp)⟩)
        (fun r hr => hfamE r (Signature.mem_famEquations.2 (.inr (.inr (.inl ⟨hdh, hr⟩)))))
        (fun r hr => hfamE r (Signature.mem_famEquations.2 (.inr (.inr (.inr (.inl ⟨hdh, hbp, hr⟩)))))) hfb

/-- The value of every message satisfies the invariant. -/
theorem val_nf (hd : AtomEmbedding fv pv) (hs : NormSig sig) (t : Semantics.Msg FN PN) : NF sig (t.val sig fv pv) := by
  obtain ⟨m, -, -, hi, hv, -⟩ := hasCanonical_all (fv := fv) (pv := pv) hd hs t
  rw [hv]; exact hi

/-- **A canonical normal form is its own value.** -/
theorem selfValued_all (hd : AtomEmbedding fv pv) (hs : NormSig sig) :
    SelfValued sig sig.flat fv pv (NF sig) := by
  refine selfValued_norm hd hs.normModel hs.normRules (valueInv_nf sig) ?_ ?_
  · intro f hf hsum bs hi
    rcases List.mem_append.1 hf with hf | hf
    · obtain ⟨s, hmem, rfl⟩ := List.mem_map.1 hf
      rw [hs.syms.sumOf_name (hs.sums_mem hmem)] at hsum
      cases hsum
    · rcases Signature.mem_builtinSyms.1 hf with ⟨hdh, hfd⟩ | ⟨hdh, hbp, hfb⟩
      · rw [app_dh_all hdh hfd]
        refine dhApp_of_dhc (fun e => ?_) (hi.1 hdh)
        subst e
        have hm : sumOf sig.flat "mult" = some multSym :=
          hs.syms.sumOf_name (s := multSym) (Signature.mem_flat.2 (.inr ⟨hdh, rfl⟩))
        rw [hm] at hsum
        cases hsum
      · rw [app_bp_all hdh hbp hfb]
        exact bpApp_of_bpc (hi.2 hdh hbp) (hi.1 hdh)
  · intro s hsS L hl hne he hv ho hi
    rcases Signature.mem_flat.1 hsS with hmem | ⟨hdh, rfl⟩
    · exact val_nest_norm hd hs.syms hsS (hs.app_sum hmem) hne he hv ho
    · exact val_chain_mult hd hs.syms (hs.dhModel hdh) hl he hv (hi.1 hdh)

/-- **The values respect the equations**, for all messages: messages that are equal modulo the
    equations of the signature have the same value. -/
theorem val_respects_all (hd : AtomEmbedding fv pv) (hs : NormSig sig) (hc : Confluent FN PN sig.rules)
    {t u : Semantics.Msg FN PN} (h : EqE sig.allEquations t u) : t.val sig fv pv = u.val sig fv pv := by
  have hex := hasCanonical_all (fv := fv) (pv := pv) hd hs
  have hnf := val_nf (fv := fv) (pv := pv) hd hs
  rw [sig.allEquations_eq] at h
  refine val_respects_norm hd hs.normModel hs.normRules hex hc ?_ h
  intro r hr θ
  rcases Signature.mem_famEquations.1 hr with ⟨hms, hr⟩ | ⟨hx, hr⟩ | ⟨hdh, hr⟩ | ⟨hdh, hbp, hr⟩ | ⟨s, hsac, hr⟩
  · have hmem : unionSym ∈ sig.sums ++ sig.ac := List.mem_append_left _ (by simp [Signature.sums, hms])
    exact val_sumEq_norm hd hs.normModel hs.normRules hex (hs.sums_mem hmem) (hs.app_sum hmem) hr θ
  · have hmem : xorSym ∈ sig.sums ++ sig.ac := List.mem_append_left _ (by simp [Signature.sums, hx])
    exact val_sumEq_norm hd hs.normModel hs.normRules hex (hs.sums_mem hmem) (hs.app_sum hmem) hr θ
  · exact val_dhEquations_norm (hs.dhModel hdh) (fun t => (hnf t).1 hdh) hr θ
  · exact val_bpEquations_norm (hs.dhModel hdh) (hs.bpModel hdh hbp) (fun t => (hnf t).1 hdh)
      (fun t => (hnf t).2 hdh hbp) hr θ
  · have hmem : s ∈ sig.sums ++ sig.ac := List.mem_append_right _ hsac
    exact val_sumEq_norm hd hs.normModel hs.normRules hex (hs.sums_mem hmem) (hs.app_sum hmem) hr θ

/-- **The values decide the equations**, for messages whose sums and products have two
    arguments: messages with the same value are equal modulo the equations. (This direction
    does not need confluence.) -/
theorem eqE_of_val_eq_all (hd : AtomEmbedding fv pv) (hs : NormSig sig) {t u : Semantics.Msg FN PN}
    (ht : t.SumBinary sig.flat) (hu : u.SumBinary sig.flat) (h : t.val sig fv pv = u.val sig fv pv) :
    EqE sig.allEquations t u :=
  eqE_of_val_eq_norm hd hs.syms (hasCanonical_all hd hs) ht hu h

/-- **The normaliser decides the equational theory, for every combination of the algorithmic
    built-ins and user-defined AC symbols.** For a signature whose normalised symbols are apart
    and whose own equations are subterm-convergent, confluent and mention no normalised symbol
    (`NormSig`), two messages whose sums and products have two arguments have the same value iff
    they are equal modulo the equations of the signature: the theory's own, those of the
    built-ins `multiset`, `xor`, `diffie-hellman` and `bilinear-pairing` that are enabled, and
    those of the user-defined AC symbols. -/
theorem val_eq_iff_eqE_all (hd : AtomEmbedding fv pv) (hs : NormSig sig) (hc : Confluent FN PN sig.rules)
    {t u : Semantics.Msg FN PN} (ht : t.SumBinary sig.flat) (hu : u.SumBinary sig.flat) :
    t.val sig fv pv = u.val sig fv pv ↔ EqE sig.allEquations t u :=
  ⟨eqE_of_val_eq_all hd hs ht hu, val_respects_all hd hs hc⟩

/-- **Canonical normal forms.** Every message `t` has a canonical message `m` that is
    irreducible for the theory's equations, whose `embedS` is the value of `t` and of `m`, and
    which equals `t` modulo the equations if the sums and products of `t` have two arguments.
    On canonical messages `embedS` is injective (`Canonical.embedS_inj`). -/
theorem exists_canon_val_all (hd : AtomEmbedding fv pv) (hs : NormSig sig) (t : Semantics.Msg FN PN) :
    ∃ m, Canonical sig.flat fv pv m ∧ Irreducible sig.rules m ∧
      t.val sig fv pv = m.embedS sig.flat fv pv ∧ m.val sig fv pv = m.embedS sig.flat fv pv ∧
      (t.SumBinary sig.flat → m.SumBinary sig.flat ∧ EqE sig.allEquations t m) := by
  obtain ⟨m, hc, hi, hI, hv, hb⟩ := hasCanonical_all (fv := fv) (pv := pv) hd hs t
  exact ⟨m, hc, hi, hv, selfValued_all hd hs m hc hi hI, hb⟩

/-- **Taking an application apart.** If an application `f(bs)` of a symbol that is not flat is
    the value of a message `t`, the arguments `bs` are the values of messages `ms`, which are
    canonical normal forms; if the sums and products of `t` have two arguments, so have theirs,
    and `t` equals `f(ms)` modulo the equations. -/
theorem val_node_inv_all (hd : AtomEmbedding fv pv) (hs : NormSig sig) {f : String}
    (hf : sumOf sig.flat f = none) {bs : List Bytes} {t : Semantics.Msg FN PN}
    (h : t.val sig fv pv = node f bs) :
    ∃ ms : List (Semantics.Msg FN PN), bs = ms.map (Semantics.Term.val sig fv pv) ∧
      (∀ m ∈ ms, Canonical sig.flat fv pv m ∧ Irreducible sig.rules m) ∧
      (t.SumBinary sig.flat → (∀ m ∈ ms, m.SumBinary sig.flat) ∧ EqE sig.allEquations t (.app f ms)) :=
  val_node_inv_norm hd hs.syms (valueInv_nf sig) (hasCanonical_all hd hs) (selfValued_all hd hs) hf h

/-- **Taking a sum or a product apart.** If an application `f(bs)` of a flat symbol is the value
    of a message `t`, its elements `bs` are the values of messages `ms`, which are canonical
    normal forms and not applications of the same symbol or its unit; if the sums and products
    of `t` have two arguments, so have theirs, and `t` equals the chain of `ms` modulo the
    equations. -/
theorem val_sum_inv_all (hd : AtomEmbedding fv pv) (hs : NormSig sig) {s : ACSym} (hmem : s ∈ sig.flat)
    {bs : List Bytes} {t : Semantics.Msg FN PN} (h : t.val sig fv pv = node s.name bs) :
    ∃ ms : List (Semantics.Msg FN PN), bs = ms.map (Semantics.Term.val sig fv pv) ∧
      (∀ m ∈ ms, Canonical sig.flat fv pv m ∧ Irreducible sig.rules m ∧ m.IsElem s) ∧
      (t.SumBinary sig.flat → (∀ m ∈ ms, m.SumBinary sig.flat) ∧ EqE sig.allEquations t (nest s ms)) :=
  val_sum_inv_norm hd hs.syms (valueInv_nf sig) (hasCanonical_all hd hs) (selfValued_all hd hs) hmem h

end All

/-! ## Without user-defined AC symbols: the book's equations -/

section Builtins

variable [Bytes.Def] [Bytes.Has AppF]
variable [Bytes.Has Literal.BytesPart.Functor] [Bytes.Has Random.BytesPart.Functor]
variable {fv : FN → Bytes} {pv : PN → Bytes} {sig : Signature}

/-- Without user-defined AC symbols and natural numbers, the equations of the signature are
    those that the theory states and those that the book states for the built-ins. -/
theorem Semantics.Signature.equations_of_ac_nil {sig : Signature} (hac : sig.ac = [])
    (hnat : sig.nat = false) (r : Equation) : r ∈ sig.equations ↔ r ∈ sig.stated ++ sig.famEquations := by
  simp [Signature.famEquations, Signature.equations, Signature.rewriteRules, Signature.acEquations,
    sumEqs, hac, hnat] <;> grind

/-- **The normaliser decides the equational theory of the semantics**, for every combination of the
    algorithmic built-ins `multiset`, `xor`, `diffie-hellman` and `bilinear-pairing`, in a
    theory without user-defined AC symbols: two messages whose sums and products have two
    arguments have the same value iff they are equal modulo `sig.equations`. -/
theorem val_eq_iff_eqE_builtins (hd : AtomEmbedding fv pv) (hs : NormSig sig) (hac : sig.ac = [])
    (hnat : sig.nat = false) (hder : sig.derivedFollow = true)
    (hc : Confluent FN PN sig.rules) {t u : Semantics.Msg FN PN} (ht : t.SumBinary sig.flat)
    (hu : u.SumBinary sig.flat) : t.val sig fv pv = u.val sig fv pv ↔ EqE sig.equations t u := by
  rw [Signature.eqE_equations hder (Signature.equations_of_ac_nil hac hnat)]
  exact val_eq_iff_eqE_all hd hs hc ht hu

end Builtins

/-! ## Messages built from the signature -/

/-- Every declared flat symbol has two arguments (decidable, e.g. by `decide`). -/
def Semantics.Signature.flatBinary (sig : Signature) : Bool :=
  sig.funs.all fun f => sig.flat.all fun s => s.name != f.name || f.arity == 2

/-- In a message built from a signature whose flat symbols have two arguments, every sum and
    every product has two arguments. (Without the built-in `natural-numbers`, whose numbers
    are not applications of declared function symbols.) -/
theorem Semantics.Msg.Built.flatBinary {sig : Signature} (h2 : sig.flatBinary = true)
    (hnat : sig.nat = false) {t : Semantics.Msg FN PN} (h : Semantics.Msg.Built sig t) :
    t.SumBinary sig.flat := by
  induction h with
  | fresh n => exact .fresh n
  | pub p => exact .pub p
  | app f args hs _ ih =>
    refine .app f args (fun s hsS hn => ?_) ih
    simp only [Signature.hasSym, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hs
    obtain ⟨sym, hsym, hname, harity⟩ := hs
    have := List.all_eq_true.1 (List.all_eq_true.1 h2 sym hsym) s hsS
    simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at this
    rcases this with h1 | h1
    · exact absurd (hn.trans hname.symm) h1
    · omega
  | nat t h _ => rw [hnat] at h; cases h

/-! ## Ground terms with numbers and strings (`GTerm`) -/

section GTermValues

variable [Bytes.Def] [Bytes.Has AppF]
variable [Bytes.Has Literal.BytesPart.Functor] [Bytes.Has Random.BytesPart.Functor]

/-- **The normaliser decides the equational theory, for every combination of the built-ins and
    user-defined AC symbols** (for `GTerm`, the terms of the replay and of `normtest`). -/
theorem eval_eq_iff_eqE_all (hd : AtomsDisjoint) {sig : Signature} (hs : NormSig sig)
    (hc : Confluent Nat String sig.rules) {t u : GTerm} (ht : t.SumBinary sig.flat)
    (hu : u.SumBinary sig.flat) : t.eval sig = u.eval sig ↔ EqE sig.allEquations t u := by
  rw [GTerm.eval_eq_val, GTerm.eval_eq_val]
  exact val_eq_iff_eqE_all hd.embedding hs hc ht hu

end GTermValues

/-! ## Example: the hypotheses on the signature are decided per theory

  For a theory with the built-ins `bilinear-pairing`, `multiset`, `xor` and `hashing` and a
  user-defined AC symbol `plus`, the hypotheses on the signature other than subterm convergence
  and confluence hold by `decide`. (For these two see the example at the end of
  `NormaliseMultiset.lean`.) -/

section Example

/-- The signature of `builtins: bilinear-pairing, multiset, xor, hashing` and
    `functions: plus/2 [AC]`. -/
private def exampleSigAll : Signature :=
  Signature.bilinearPairing.merge (Signature.multisets.merge (Signature.exclusiveOr.merge
    (Signature.pairing.merge (Signature.hashing.merge
      { funs := [⟨"plus", 2, false⟩], ac := [{ name := "plus" }] }))))

example : exampleSigAll.flatOK = true ∧ exampleSigAll.normFree = true ∧
    exampleSigAll.flatBinary = true := by
  decide

end Example

end Tamarin
