/-
  Trace induction.

  Tamarin's `induction` (`Solver/ProofMethod.hs`, `ginduct` in
  `Theory/Constraint/System/Guarded.hs`) replaces the initial system's formula `g` (the negated
  lemma, conjoined with the restrictions that are not safety formulas) by `gtf (g on [])`
  (the base case, `emptySat`) and by `g ∧ IH(g)` (the step case, `toIH`), where `IH(g)` says
  that `g` is false on the trace without its last position. `last(#x)` is the atom `#x = ℓ`
  for a reserved timepoint variable `ℓ`, the last variable of the step case's interface:
  * `DGraph.take`, `DGraph.NormalCore.take`, `DGraph.NormalMod.take`: the prefixes of a normal
    dependency graph are normal, if the theory's own conditions (`NDSpec.cond`) are kept by
    removing the last node (`NDSpec.DropLastClosed`; `NDSpec.std` keeps them);
  * `emptySat`, `not_sat_nil_of_emptySat`: Tamarin's `satisfiedByEmptyTrace`;
  * `toIH`, `sat_toIH`: Tamarin's `toInductionHypothesis`; a formula false on the trace
    without its last position gives its induction hypothesis on the trace, with `ℓ` at the last
    position;
  * `GF.safety`, `GF.pinned`, `sat_take_of_safety`: a safety formula (no existential block)
    holds on the prefixes of a trace on which it holds;
  * `ModelL`: a model in which `ℓ` is the last node; `stepSystem`: the step case's system;
  * `noCounterexampleMod_of_induction`: the induction principle, by a minimal counterexample.

  **Pinning** (`GF.pinned`), a condition that Tamarin does not check: every timepoint variable
  of a universal block is tied, by the block's timepoint equalities, to the time of one of its
  action guards or to a variable that the block does not bind. A pinned block's values are
  positions of the trace (or values from outside), so the prefix argument and the induction
  hypothesis's witnesses need no order automorphism of the rationals.
-/
import TamarinCertCore.SourceCert

namespace Tamarin.Cert

open Tamarin.Semantics

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

/-! ## Prefixes of dependency graphs -/

/-- The prefix of a dependency graph with its first `k` nodes, and the edges into them. -/
def DGraph.take {FN PN : Type} (dg : DGraph FN PN) (k : Nat) : DGraph FN PN :=
  ⟨dg.nodes.take k, dg.edges.filter (fun e => decide (e.2.1 < k))⟩

variable {FN PN : Type} [PubConst PN]

namespace DGraph

theorem take_getElem? (dg : DGraph FN PN) (k i : Nat) :
    (dg.take k).nodes[i]? = if i < k then dg.nodes[i]? else none := by
  simp [DGraph.take, List.getElem?_take]

theorem take_length (dg : DGraph FN PN) (k : Nat) :
    (dg.take k).nodes.length = min k dg.nodes.length := by
  simp [DGraph.take]

/-- The trace of a prefix is the prefix of the trace. -/
theorem trace_take (dg : DGraph FN PN) (k : Nat) (E : List Equation) :
    (dg.take k).trace E = (dg.trace E).take k := by
  simp [DGraph.trace, DGraph.take, List.map_take]

theorem mem_edges_take {dg : DGraph FN PN} {k : Nat} {e : (Nat × Nat) × (Nat × Nat)}
    (h : e ∈ (dg.take k).edges) : e ∈ dg.edges ∧ e.2.1 < k := by
  simpa [DGraph.take] using h

theorem conc_take {dg : DGraph FN PN} {k : Nat} {c : Nat × Nat} {f : SFact FN PN}
    (h : (dg.take k).conc c = some f) : c.1 < k ∧ dg.conc c = some f := by
  unfold conc at *
  rw [take_getElem?] at h
  by_cases hc : c.1 < k
  · simp only [hc, ↓reduceIte] at h; exact ⟨hc, h⟩
  · simp [hc] at h

theorem conc_take_of {dg : DGraph FN PN} {k : Nat} {c : Nat × Nat} (hc : c.1 < k) :
    (dg.take k).conc c = dg.conc c := by
  unfold conc; simp [take_getElem?, hc]

theorem prem_take {dg : DGraph FN PN} {k : Nat} {p : Nat × Nat} {f : SFact FN PN}
    (h : (dg.take k).prem p = some f) : p.1 < k ∧ dg.prem p = some f := by
  unfold prem at *
  rw [take_getElem?] at h
  by_cases hc : p.1 < k
  · simp only [hc, ↓reduceIte] at h; exact ⟨hc, h⟩
  · simp [hc] at h

theorem prem_take_of {dg : DGraph FN PN} {k : Nat} {p : Nat × Nat} (hp : p.1 < k) :
    (dg.take k).prem p = dg.prem p := by
  unfold prem; simp [take_getElem?, hp]

theorem kuConc_take {dg : DGraph FN PN} {k i : Nat} {m : Msg FN PN} :
    (dg.take k).kuConc i m ↔ i < k ∧ dg.kuConc i m := by
  unfold kuConc; rw [take_getElem?]; by_cases hi : i < k <;> simp [hi]

theorem kdConc_take {dg : DGraph FN PN} {k i : Nat} {m : Msg FN PN} :
    (dg.take k).kdConc i m ↔ i < k ∧ dg.kdConc i m := by
  unfold kdConc; rw [take_getElem?]; by_cases hi : i < k <;> simp [hi]

theorem getElem?_take_some {dg : DGraph FN PN} {k i : Nat} {g : GInst FN PN}
    (h : (dg.take k).nodes[i]? = some g) : i < k ∧ dg.nodes[i]? = some g := by
  rw [take_getElem?] at h
  by_cases hi : i < k
  · simp only [hi, ↓reduceIte] at h; exact ⟨hi, h⟩
  · simp [hi] at h

/-- **The prefixes of a graph with the conditions for every theory have them**: they all look
    backwards (DG1–4, N1, unique `KU` and `KD` conclusions, `KD` before `KU`, ForbiddenKD,
    `kuCtor`). -/
theorem NormalCore.take {ND : NDSpec} {T : Theory} {dg : DGraph FN PN} (h : dg.NormalCore ND T)
    (k : Nat) : (dg.take k).NormalCore ND T where
  inst g hg := h.inst g (List.mem_of_mem_take hg)
  dg1 e he := by
    obtain ⟨he, hk⟩ := mem_edges_take he
    obtain ⟨hlt, f, hc, hp⟩ := h.dg1 e he
    exact ⟨hlt, f, by rw [conc_take_of (by omega)]; exact hc, by rw [prem_take_of hk]; exact hp⟩
  dg2 p f hp := by
    obtain ⟨hk, hp'⟩ := prem_take hp
    obtain ⟨e, he, rfl⟩ := h.dg2 p f hp'
    exact ⟨e, by simp [DGraph.take, he, hk], rfl⟩
  dg2u e he e' he' := h.dg2u e (mem_edges_take he).1 e' (mem_edges_take he').1
  dg3 e he e' he' heq hf := by
    obtain ⟨f, hf, hp⟩ := hf
    exact h.dg3 e (mem_edges_take he).1 e' (mem_edges_take he').1 heq ⟨f, (conc_take hf).2, hp⟩
  dg4 i j g g' hi hj := h.dg4 i j g g' (getElem?_take_some hi).2 (getElem?_take_some hj).2
  n1 g hg := h.n1 g (List.mem_of_mem_take hg)
  kuUnique i j m hi hj := h.kuUnique i j m (kuConc_take.1 hi).2 (kuConc_take.1 hj).2
  kdUnique i j m hi hj := h.kdUnique i j m (kdConc_take.1 hi).2 (kdConc_take.1 hj).2
  kdBeforeKu i j m hi hj := h.kdBeforeKu i j m (kdConc_take.1 hi).2 (kuConc_take.1 hj).2
  forbiddenKD i m hi := h.forbiddenKD i m (kdConc_take.1 hi).2
  kuCtor j m hj f hf args he := by
    obtain ⟨hjk, hj⟩ := kuConc_take.1 hj
    obtain ⟨h1, h2⟩ := h.kuCtor j m hj f hf args he
    refine ⟨fun g hg => h1 g (by simpa [take_getElem?, hjk] using hg), fun a ha => ?_⟩
    obtain ⟨i, hi, k⟩ := h2 a ha
    exact ⟨i, hi, kuConc_take.2 ⟨by omega, k⟩⟩

/-- **The prefixes of a normal graph are normal**, if they have the theory's own conditions. -/
theorem NormalMod.take {ND : NDSpec} {T : Theory} {dg : DGraph FN PN} (h : dg.NormalMod ND T)
    {k : Nat} (hc : ND.cond T.sig (dg.take k)) : (dg.take k).NormalMod ND T :=
  ⟨h.toNormalCore.take k, hc⟩

theorem Built.take {sig : Signature} {dg : DGraph FN PN} (h : dg.Built sig) (k : Nat) :
    (dg.take k).Built sig :=
  fun g hg => h g (List.mem_of_mem_take hg)

end DGraph

variable (FN PN) in
/-- **The theory's own normal-form conditions survive the removal of the last node** of a
    normal graph: what the induction asks of the deduction `ND` (the conditions for every
    theory survive it, `DGraph.NormalCore.take`). For all normal graphs this is equivalent to
    keeping the conditions on every prefix. -/
def NDSpec.DropLastClosed (ND : NDSpec) (T : Theory) : Prop :=
  ∀ dg : DGraph FN PN, dg.NormalMod ND T → ND.cond T.sig (dg.take (dg.nodes.length - 1))

/-- Removing the last node preserves the union condition and creates no new edge. -/
theorem NDSpec.std_dropLastClosed (T : Theory) : NDSpec.std.DropLastClosed FN PN T :=
  fun _ h => ⟨fun hu g hg => h.cond.1 hu g (List.mem_of_mem_take hg), by
    intro e he g g' hg hg'
    obtain ⟨he, -⟩ := DGraph.mem_edges_take he
    exact h.cond.2 e he g g' (DGraph.getElem?_take_some hg).2 (DGraph.getElem?_take_some hg').2⟩

/-! ## The induction's formulas -/

/-- An action atom. -/
def GAtom.isAction : GAtom → Bool
  | .action _ _ => true
  | _ => false

mutual
/-- **The value of a guarded formula on the empty trace** (Tamarin's `satisfiedByEmptyTrace`,
    `Theory/Constraint/System/Guarded.hs`): unknown (`none`) for an atom outside every block
    and for a block without an action guard; a block with an action guard is true if universal
    and false if existential, whatever its body; disjunctions and conjunctions evaluate every
    member. -/
def emptySat : GF → Option Bool
  | .ato _ => none
  | .disj gs => emptySatOr gs
  | .conj gs => emptySatAnd gs
  | .guarded q _ as _ => if as.any GAtom.isAction then some (q == .all) else none

/-- `emptySat` of a disjunction. -/
def emptySatOr : List GF → Option Bool
  | [] => some false
  | g :: gs =>
    match emptySat g, emptySatOr gs with
    | some a, some b => some (a || b)
    | _, _ => none

/-- `emptySat` of a conjunction. -/
def emptySatAnd : List GF → Option Bool
  | [] => some true
  | g :: gs =>
    match emptySat g, emptySatAnd gs with
    | some a, some b => some (a && b)
    | _, _ => none
end

/-- The timepoint variables of a block in the order of Tamarin's `last` atoms: those of
    `xs.reverse` (`lastAtos` in `toInductionHypothesis`: de Bruijn index `j` of
    `zip [0..] (reverse ss)`). -/
def lastVs (xs : List QVar) : List TimepointVar :=
  xs.reverse.filterMap fun | .time i => some i | .msg _ => none

/-- The induction hypothesis of an atom: the negated atom, with `¬(i < j)` as `i = j ∨ j < i`. -/
def toIHAtom : GAtom → GF
  | .less i j => gdisj [.ato (.teq i j), .ato (.less j i)]
  | .action fa i => gnotAtom (.action fa i)
  | .eq s t => gnotAtom (.eq s t)
  | .subterm s t => gnotAtom (.subterm s t)
  | .teq i j => gnotAtom (.teq i j)

mutual
/-- **The induction hypothesis of a formula** (Tamarin's `toInductionHypothesis`): its negation,
    with `last(#x)` as `#x = ℓ` and `¬last(#x)` as `¬(ℓ = #x)`. A universal block becomes an
    existential block whose timepoint variables are not last; an existential block becomes a
    universal one whose body holds unless one of its timepoint variables is last. -/
def toIH (ℓ : TimepointVar) : GF → GF
  | .ato a => toIHAtom a
  | .disj gs => gconj (toIHL ℓ gs)
  | .conj gs => gdisj (toIHL ℓ gs)
  | .guarded .all xs as b =>
    gex xs as (gconj ((lastVs xs).map (fun x => gnotAtom (.teq ℓ x)) ++ [toIH ℓ b]))
  | .guarded .ex xs as b =>
    gall xs as (gdisj ((lastVs xs).map (fun x => GF.ato (.teq x ℓ)) ++ [toIH ℓ b]))

/-- `toIH` of each formula of a list. -/
def toIHL (ℓ : TimepointVar) : List GF → List GF
  | [] => []
  | g :: gs => toIH ℓ g :: toIHL ℓ gs
end

mutual
/-- Every block of the formula satisfies `p` (of its quantifier, variables and guards). -/
def GF.allBlocks (p : Quant → List QVar → List GAtom → Bool) : GF → Bool
  | .ato _ => true
  | .disj gs => GF.allBlocksL p gs
  | .conj gs => GF.allBlocksL p gs
  | .guarded q xs as b => p q xs as && GF.allBlocks p b

/-- `GF.allBlocks` of each formula of a list. -/
def GF.allBlocksL (p : Quant → List QVar → List GAtom → Bool) : List GF → Bool
  | [] => true
  | g :: gs => GF.allBlocks p g && GF.allBlocksL p gs
end

/-- **A safety formula**: without existential blocks (Tamarin's `isSafetyFormula`, with the
    closedness asked separately, `GF.closedT`). -/
def GF.safety (g : GF) : Bool := g.allBlocks fun q _ _ => q == .all

/-- No block binds the timepoint variable `ℓ`. -/
def GF.notBinds (ℓ : TimepointVar) (g : GF) : Bool :=
  g.allBlocks fun _ xs _ => !xs.contains (.time ℓ)

/-- No free timepoint variable. -/
def GF.closedT (g : GF) : Bool := g.toFormula.freeT.isEmpty

/-- A formula without free message variables. -/
def GF.closedM (g : GF) : Bool := g.toFormula.freeM.isEmpty

/-- **Tamarin's split of the restrictions** (`formulaToSystem`, `isSafetyFormula`): the safety
    formulas (closed, without existential blocks), which survive the prefixes of a trace, and
    the others, which Tamarin conjoins to the inducted formula. -/
def splitRestrictions (rs : List GF) : List GF × List GF :=
  rs.partition fun e => e.closedT && e.safety

/-- One round of the pinning closure of a block: the timepoint variables equal, by a guard
    `i = j`, to a variable found so far or to a variable that the block does not bind. -/
def pinStep (xs : List QVar) (as : List GAtom) (A : List TimepointVar) : List TimepointVar :=
  A ++ as.flatMap fun
    | .teq i j => (if decide (i ∈ A) || !xs.contains (.time i) then [j] else []) ++
        (if decide (j ∈ A) || !xs.contains (.time j) then [i] else [])
    | _ => []

/-- `t` rounds of `pinStep`. -/
def pinClose (xs : List QVar) (as : List GAtom) : Nat → List TimepointVar → List TimepointVar
  | 0, A => A
  | t + 1, A => pinClose xs as t (pinStep xs as A)

/-- **A pinned block**: each of its timepoint variables is, through the block's guards `i = j`,
    equal to the time of one of its action guards or to a variable that it does not bind. -/
def blockPinned (xs : List QVar) (as : List GAtom) : Bool :=
  let A := pinClose xs as (2 * as.length + 1)
    (as.filterMap fun | .action _ i => some i | _ => none)
  (lastVs xs).all (fun x => decide (x ∈ A))

/-- **A pinned formula**: every universal block is pinned (`blockPinned`). -/
def GF.pinned (g : GF) : Bool := g.allBlocks fun q xs as => q != .all || blockPinned xs as

/-! ### Unfolding -/

theorem toIHL_eq (ℓ : TimepointVar) : ∀ gs : List GF, toIHL ℓ gs = gs.map (toIH ℓ)
  | [] => by simp [toIHL]
  | g :: gs => by simp [toIHL, toIHL_eq ℓ gs]

theorem allBlocksL_iff (p : Quant → List QVar → List GAtom → Bool) :
    ∀ gs : List GF, GF.allBlocksL p gs = true ↔ ∀ g ∈ gs, GF.allBlocks p g = true
  | [] => by simp [GF.allBlocksL]
  | g :: gs => by simp [GF.allBlocksL, allBlocksL_iff p gs]

theorem allBlocks_disj {p : Quant → List QVar → List GAtom → Bool} {gs : List GF}
    (h : GF.allBlocks p (.disj gs) = true) : ∀ g ∈ gs, GF.allBlocks p g = true := by
  simp only [GF.allBlocks] at h; exact (allBlocksL_iff p gs).1 h

theorem allBlocks_conj {p : Quant → List QVar → List GAtom → Bool} {gs : List GF}
    (h : GF.allBlocks p (.conj gs) = true) : ∀ g ∈ gs, GF.allBlocks p g = true := by
  simp only [GF.allBlocks] at h; exact (allBlocksL_iff p gs).1 h

theorem allBlocks_guarded {p : Quant → List QVar → List GAtom → Bool} {q : Quant} {xs : List QVar}
    {as : List GAtom} {b : GF} (h : GF.allBlocks p (.guarded q xs as b) = true) :
    p q xs as = true ∧ GF.allBlocks p b = true := by
  simpa [GF.allBlocks] using h

theorem mem_lastVs {xs : List QVar} {i : TimepointVar} : i ∈ lastVs xs ↔ QVar.time i ∈ xs := by
  simp only [lastVs, List.mem_filterMap, List.mem_reverse]
  constructor
  · rintro ⟨x, hx, he⟩
    cases x with
    | time j => simp at he; subst he; exact hx
    | msg _ => simp at he
  · intro h; exact ⟨_, h, rfl⟩

/-! ## Satisfaction on prefixes of traces -/

/-- `q` is one of the positions `k+1, …, n`: those that the prefix of length `k` of a trace of
    length `n` cuts. -/
def Cut (k n : Nat) (q : Rat) : Prop := ∃ m : Nat, k < m ∧ m ≤ n ∧ q = m

theorem cut_pred_iff {n : Nat} (hn : 0 < n) (q : Rat) : Cut (n - 1) n q ↔ q = n := by
  constructor
  · rintro ⟨m, h1, h2, rfl⟩
    have : m = n := by omega
    rw [this]
  · intro h; exact ⟨n, by omega, Nat.le_refl n, h⟩

section Prefix

variable {E : List Equation} {sig : Signature}

theorem actionOccursAt_of_take {tr : Trace FN PN E} {k : Nat} {fa : GFact FN PN E} {q : Rat}
    (h : Trace.actionOccursAt (tr.take k) fa q) : tr.actionOccursAt fa q := by
  obtain ⟨m, rfl, ⟨h1, h2⟩, hat⟩ := h
  simp only [List.length_take] at h2
  refine ⟨m, rfl, ⟨h1, by omega⟩, ?_⟩
  unfold Trace.at at hat ⊢
  rw [List.getElem?_take] at hat
  simpa [show m - 1 < k by omega] using hat

theorem actionOccursAt_take {tr : Trace FN PN E} {k : Nat} {fa : GFact FN PN E} {q : Rat}
    (h : tr.actionOccursAt fa q) (hc : ¬ Cut k tr.length q) : Trace.actionOccursAt (tr.take k) fa q := by
  obtain ⟨m, rfl, ⟨h1, h2⟩, hat⟩ := h
  have hmk : m ≤ k := by
    apply Classical.byContradiction; intro hm
    exact hc ⟨m, by omega, h2, rfl⟩
  refine ⟨m, rfl, ⟨h1, by simp only [List.length_take]; omega⟩, ?_⟩
  unfold Trace.at at hat ⊢
  rw [List.getElem?_take]
  simpa [show m - 1 < k by omega] using hat

theorem not_cut_of_actionOccursAt {trp : Trace FN PN E} {k n : Nat} (hk : trp.length ≤ k)
    {fa : GFact FN PN E} {q : Rat} (h : trp.actionOccursAt fa q) : ¬ Cut k n q := by
  obtain ⟨m, rfl, ⟨_, h2⟩, _⟩ := h
  rintro ⟨m', h1', _, he⟩
  have : m = m' := by exact_mod_cast he
  omega

theorem sat_atom_of_take {tr : Trace FN PN sig.equations} {k : Nat} {θ : Valuation FN PN} {a : GAtom}
    (h : Sat sig (tr.take k) θ a.toFormula) : Sat sig tr θ a.toFormula := by
  cases a with
  | action fa i => exact actionOccursAt_of_take h
  | eq s t | subterm s t => exact h
  | less i j => exact h
  | teq i j => exact h

theorem sat_atom_take {tr : Trace FN PN sig.equations} {k : Nat} {θ : Valuation FN PN} {a : GAtom}
    (h : Sat sig tr θ a.toFormula)
    (hc : ∀ i ∈ a.toFormula.freeT, ¬ Cut k tr.length (θ.time i)) :
    Sat sig (tr.take k) θ a.toFormula := by
  cases a with
  | action fa i =>
    exact actionOccursAt_take h (hc i (by simp [GAtom.toFormula, Formula.freeT]))
  | eq s t | subterm s t => exact h
  | less i j => exact h
  | teq i j => exact h

/-- The closure keeps the variables whose values the prefix does not cut. -/
theorem pinClose_sound {trp : Trace FN PN sig.equations} {k n : Nat} {θw : Valuation FN PN}
    {xs : List QVar} {as : List GAtom}
    (hg : ∀ a ∈ as, Sat sig trp θw a.toFormula)
    (hout : ∀ a ∈ as, ∀ i ∈ a.toFormula.freeT, QVar.time i ∉ xs → ¬ Cut k n (θw.time i)) :
    ∀ (t : Nat) (A : List TimepointVar), (∀ v ∈ A, ¬ Cut k n (θw.time v)) →
      ∀ v ∈ pinClose xs as t A, ¬ Cut k n (θw.time v) := by
  intro t
  induction t with
  | zero => intro A hA; exact hA
  | succ t ih =>
    intro A hA
    apply ih
    intro v hv
    simp only [pinStep, List.mem_append, List.mem_flatMap] at hv
    rcases hv with hv | ⟨a, ha, hv⟩
    · exact hA v hv
    · cases a with
      | teq i j =>
        have heq : θw.time i = θw.time j := hg _ ha
        have hi : ∀ w, w = i ∨ w = j → (decide (w ∈ A) || !xs.contains (.time w)) = true →
            ¬ Cut k n (θw.time w) := by
          intro w hw hw'
          simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hw'
          rcases hw' with hw' | hw'
          · exact hA w hw'
          · exact hout _ ha w (by rcases hw with rfl | rfl <;> simp [GAtom.toFormula, Formula.freeT])
              (fun hm => by rw [List.contains_iff_mem.2 hm] at hw'; cases hw')
        simp only [List.mem_append] at hv
        rcases hv with hv | hv
        · split at hv
          · rename_i hc
            simp only [List.mem_singleton] at hv; subst hv
            rw [← heq]; exact hi i (.inl rfl) hc
          · simp at hv
        · split at hv
          · rename_i hc
            simp only [List.mem_singleton] at hv; subst hv
            rw [heq]; exact hi j (.inr rfl) hc
          · simp at hv
      | action _ _ => simp at hv
      | eq _ _ | subterm _ _ => simp at hv
      | less _ _ => simp at hv

/-- **The values of a pinned block's timepoint variables are not cut**, when its guards hold on
    a trace no longer than the prefix and the variables it does not bind are not cut. -/
theorem blockPinned_sound {trp : Trace FN PN sig.equations} {k n : Nat} (hk : trp.length ≤ k)
    {θw : Valuation FN PN} {xs : List QVar} {as : List GAtom} (hp : blockPinned xs as = true)
    (hg : ∀ a ∈ as, Sat sig trp θw a.toFormula)
    (hout : ∀ a ∈ as, ∀ i ∈ a.toFormula.freeT, QVar.time i ∉ xs → ¬ Cut k n (θw.time i)) :
    ∀ i, QVar.time i ∈ xs → ¬ Cut k n (θw.time i) := by
  intro i hi
  simp only [blockPinned, List.all_eq_true, decide_eq_true_eq] at hp
  refine pinClose_sound hg hout _ _ ?_ i (hp i (mem_lastVs.2 hi))
  intro v hv
  simp only [List.mem_filterMap] at hv
  obtain ⟨a, ha, hv⟩ := hv
  cases a with
  | action fa j =>
    simp only [Option.some.injEq] at hv; subst hv
    exact not_cut_of_actionOccursAt hk (hg _ ha)
  | eq _ _ | subterm _ _ => simp at hv
  | less _ _ => simp at hv
  | teq _ _ => simp at hv

end Prefix

/-! ### Free timepoint variables of guarded formulas -/

theorem freeT_foldr_all {φ : Formula} {i : TimepointVar} (hi : i ∈ φ.freeT) :
    ∀ xs : List QVar, QVar.time i ∉ xs → i ∈ (xs.foldr .all φ).freeT
  | [], _ => hi
  | .msg _ :: xs, hx => by
    simp only [List.foldr_cons, Formula.freeT]
    exact freeT_foldr_all hi xs (fun h => hx (List.mem_cons_of_mem _ h))
  | .time j :: xs, hx => by
    simp only [List.foldr_cons, Formula.freeT, List.mem_filter, decide_eq_true_eq]
    refine ⟨freeT_foldr_all hi xs (fun h => hx (List.mem_cons_of_mem _ h)), fun h => hx ?_⟩
    rw [h]; exact List.mem_cons_self

theorem freeT_foldr_ex {φ : Formula} {i : TimepointVar} (hi : i ∈ φ.freeT) :
    ∀ xs : List QVar, QVar.time i ∉ xs → i ∈ (xs.foldr .ex φ).freeT
  | [], _ => hi
  | .msg _ :: xs, hx => by
    simp only [List.foldr_cons, Formula.freeT]
    exact freeT_foldr_ex hi xs (fun h => hx (List.mem_cons_of_mem _ h))
  | .time j :: xs, hx => by
    simp only [List.foldr_cons, Formula.freeT, List.mem_filter, decide_eq_true_eq]
    refine ⟨freeT_foldr_ex hi xs (fun h => hx (List.mem_cons_of_mem _ h)), fun h => hx ?_⟩
    rw [h]; exact List.mem_cons_self

theorem freeT_foldr_and {fs : List Formula} {f : Formula} (hf : f ∈ fs) {i : TimepointVar}
    (hi : i ∈ f.freeT) : i ∈ (fs.foldr Formula.and Formula.true).freeT := by
  induction fs with
  | nil => cases hf
  | cons f' fs ih =>
    simp only [List.foldr_cons, Formula.freeT, List.mem_append]
    rcases List.mem_cons.1 hf with rfl | hf
    · exact .inl hi
    · exact .inr (ih hf)

theorem freeT_foldr_or {fs : List Formula} {f : Formula} (hf : f ∈ fs) {i : TimepointVar}
    (hi : i ∈ f.freeT) : i ∈ (fs.foldr Formula.or Formula.false).freeT := by
  induction fs with
  | nil => cases hf
  | cons f' fs ih =>
    simp only [List.foldr_cons, Formula.freeT, List.mem_append]
    rcases List.mem_cons.1 hf with rfl | hf
    · exact .inl hi
    · exact .inr (ih hf)

theorem freeT_disj {gs : List GF} {g : GF} (hg : g ∈ gs) {i : TimepointVar}
    (hi : i ∈ g.toFormula.freeT) : i ∈ (GF.disj gs).toFormula.freeT := by
  simp only [GF.toFormula, bigOr]
  exact freeT_foldr_or (List.mem_map_of_mem (f := fun g => g.toFormula) hg) hi

theorem freeT_conj {gs : List GF} {g : GF} (hg : g ∈ gs) {i : TimepointVar}
    (hi : i ∈ g.toFormula.freeT) : i ∈ (GF.conj gs).toFormula.freeT := by
  simp only [GF.toFormula, bigAnd]
  exact freeT_foldr_and (List.mem_map_of_mem (f := fun g => g.toFormula) hg) hi

theorem freeT_guarded_body {q : Quant} {xs : List QVar} {as : List GAtom} {b : GF}
    {i : TimepointVar} (hi : i ∈ b.toFormula.freeT) (hx : QVar.time i ∉ xs) :
    i ∈ (GF.guarded q xs as b).toFormula.freeT := by
  cases q with
  | all =>
    simp only [GF.toFormula, qPrefix]
    exact freeT_foldr_all (by simp [Formula.freeT, hi]) xs hx
  | ex =>
    simp only [GF.toFormula, qPrefix]
    exact freeT_foldr_ex (by simp [Formula.freeT, hi]) xs hx

theorem freeT_guarded_guard {q : Quant} {xs : List QVar} {as : List GAtom} {b : GF} {a : GAtom}
    (ha : a ∈ as) {i : TimepointVar} (hi : i ∈ a.toFormula.freeT) (hx : QVar.time i ∉ xs) :
    i ∈ (GF.guarded q xs as b).toFormula.freeT := by
  have hg : i ∈ (bigAnd (as.map GAtom.toFormula)).freeT :=
    freeT_foldr_and (List.mem_map_of_mem ha) hi
  cases q with
  | all =>
    simp only [GF.toFormula, qPrefix]
    exact freeT_foldr_all (by simp only [Formula.freeT, List.mem_append]; exact .inl hg) xs hx
  | ex =>
    simp only [GF.toFormula, qPrefix]
    exact freeT_foldr_ex (by simp only [Formula.freeT, List.mem_append]; exact .inl hg) xs hx

/-! ### Blocks of quantifiers, converse directions -/

section Blocks

variable {sig : Signature} (tr : Trace FN PN sig.equations)

/-- A block of universal quantifiers holds if its body holds for every valuation that changes
    only its variables (the converse of `sat_qPrefix_all`). -/
theorem sat_qPrefix_all_of (φ : Formula) :
    ∀ (xs : List QVar) (θ : Valuation FN PN),
      (∀ θw, UpdAt sig θ θw xs → Sat sig tr θw φ) → Sat sig tr θ (qPrefix .all xs φ) := by
  intro xs
  induction xs with
  | nil => intro θ h; exact h θ ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ h => by simp at h⟩
  | cons x xs ih =>
    intro θ h
    cases x with
    | msg v =>
      intro u hu
      apply ih
      intro θw hw
      apply h θw
      refine ⟨?_, ?_, ?_⟩
      · intro y hy
        rw [hw.1 y (fun m => hy (List.mem_cons_of_mem _ m))]
        have : y ≠ v := fun e => hy (by simp [e])
        simp [Valuation.updMsg, this]
      · intro i hi
        rw [hw.2.1 i (fun m => hi (List.mem_cons_of_mem _ m))]
        rfl
      · intro z hz
        by_cases hzx : QVar.msg z ∈ xs
        · exact hw.2.2 z hzx
        · have hzv : z = v := by
            rcases List.mem_cons.1 hz with h | h
            · cases h; rfl
            · exact absurd h hzx
          subst hzv
          rw [hw.1 z hzx]
          simpa [Valuation.updMsg] using hu
    | time j =>
      intro q
      apply ih
      intro θw hw
      apply h θw
      refine ⟨?_, ?_, ?_⟩
      · intro y hy
        rw [hw.1 y (fun m => hy (List.mem_cons_of_mem _ m))]
        rfl
      · intro i hi
        rw [hw.2.1 i (fun m => hi (List.mem_cons_of_mem _ m))]
        have : i ≠ j := fun e => hi (by simp [e])
        simp [Valuation.updTime, this]
      · intro z hz
        exact hw.2.2 z (by
          rcases List.mem_cons.1 hz with h | h
          · cases h
          · exact h)

/-- A block of existential quantifiers holds if its body holds for a valuation that changes
    only its variables (the converse of `sat_qPrefix_ex`). -/
theorem sat_qPrefix_ex_of (φ : Formula) :
    ∀ (xs : List QVar) (θ θw : Valuation FN PN), UpdAt sig θ θw xs → Sat sig tr θw φ →
      Sat sig tr θ (qPrefix .ex xs φ) := by
  intro xs
  induction xs with
  | nil =>
    intro θ θw hw h
    have : θw = θ := valuation_ext (fun y => hw.1 y (by simp)) (fun i => hw.2.1 i (by simp))
    rw [← this]; exact h
  | cons x xs ih =>
    intro θ θw hw h
    cases x with
    | msg v =>
      refine ⟨θw.msg v, hw.2.2 v List.mem_cons_self, ih _ θw ⟨?_, ?_, ?_⟩ h⟩
      · intro y hy
        by_cases hyv : y = v
        · subst hyv; simp [Valuation.updMsg]
        · rw [hw.1 y (by simp [hy, hyv])]; simp [Valuation.updMsg, hyv]
      · intro i hi; rw [hw.2.1 i (by simp [hi])]; rfl
      · intro z hz; exact hw.2.2 z (List.mem_cons_of_mem _ hz)
    | time j =>
      refine ⟨θw.time j, ih _ θw ⟨?_, ?_, ?_⟩ h⟩
      · intro y hy; rw [hw.1 y (by simp [hy])]; rfl
      · intro i hi
        by_cases hij : i = j
        · subst hij; simp [Valuation.updTime]
        · rw [hw.2.1 i (by simp [hi, hij])]; simp [Valuation.updTime, hij]
      · intro z hz; exact hw.2.2 z (List.mem_cons_of_mem _ hz)

end Blocks

/-! ## The four lemmas -/

section Lemmas

variable {E : List Equation} {sig : Signature}

/-- **A safety formula holds on the prefixes of a trace on which it holds**, if it is pinned and
    the values of its free timepoint variables are not cut. -/
theorem sat_take_of_safety (tr : Trace FN PN sig.equations) (k : Nat) :
    ∀ g : GF, g.safety = true → g.pinned = true → ∀ θ : Valuation FN PN,
      (∀ i ∈ g.toFormula.freeT, ¬ Cut k tr.length (θ.time i)) →
      Sat sig tr θ g.toFormula → Sat sig (tr.take k) θ g.toFormula := by
  intro g
  induction g using GF.ind' with
  | hato a =>
    intro _ _ θ hc h
    simp only [GF.toFormula] at hc h ⊢
    exact sat_atom_take h hc
  | hdisj gs ih =>
    intro hs hp θ hc h
    rw [sat_disj] at h ⊢
    obtain ⟨g, hg, h⟩ := h
    exact ⟨g, hg, ih g hg (allBlocks_disj hs g hg) (allBlocks_disj hp g hg) θ
      (fun i hi => hc i (freeT_disj hg hi)) h⟩
  | hconj gs ih =>
    intro hs hp θ hc h
    rw [sat_conj] at h ⊢
    intro g hg
    exact ih g hg (allBlocks_conj hs g hg) (allBlocks_conj hp g hg) θ
      (fun i hi => hc i (freeT_conj hg hi)) (h g hg)
  | hg q xs as b ih =>
    intro hs hp θ hc h
    obtain ⟨hq, hsb⟩ := allBlocks_guarded hs
    obtain ⟨hpq, hpb⟩ := allBlocks_guarded hp
    cases q with
    | ex => simp at hq
    | all =>
      simp only [bne_self_eq_false, Bool.false_or] at hpq
      simp only [GF.toFormula] at h ⊢
      apply sat_qPrefix_all_of
      intro θw hw hga
      rw [sat_guardsF] at hga
      have hgtr : ∀ a ∈ as, Sat sig tr θw a.toFormula := fun a ha => sat_atom_of_take (hga a ha)
      have hb : Sat sig tr θw b.toFormula :=
        sat_qPrefix_all tr _ xs θ θw h hw ((sat_guardsF tr θw as).2 hgtr)
      have hout : ∀ a ∈ as, ∀ i ∈ a.toFormula.freeT, QVar.time i ∉ xs →
          ¬ Cut k tr.length (θw.time i) := by
        intro a ha i hi hx
        rw [hw.2.1 i hx]; exact hc i (freeT_guarded_guard ha hi hx)
      refine ih hsb hpb θw (fun i hi => ?_) hb
      by_cases hx : QVar.time i ∈ xs
      · exact blockPinned_sound (List.length_take_le _ _) hpq hga hout i hx
      · rw [hw.2.1 i hx]; exact hc i (freeT_guarded_body hi hx)

/-- **The induction hypothesis holds on a trace on whose prefix without the last position the
    formula is false**, with `ℓ` at the last position, if the formula is pinned, binds no `ℓ`,
    and the values of its free timepoint variables are not the last position. -/
theorem sat_toIH (tr : Trace FN PN sig.equations) (hne : 0 < tr.length) (ℓ : TimepointVar) :
    ∀ g : GF, g.pinned = true → g.notBinds ℓ = true → ∀ θ : Valuation FN PN,
      θ.time ℓ = tr.length → (∀ i ∈ g.toFormula.freeT, θ.time i ≠ tr.length) →
      ¬ Sat sig (tr.take (tr.length - 1)) θ g.toFormula → Sat sig tr θ (toIH ℓ g).toFormula := by
  have hcut : ∀ q : Rat, q ≠ tr.length → ¬ Cut (tr.length - 1) tr.length q :=
    fun q hq hc => hq ((cut_pred_iff hne q).1 hc)
  intro g
  induction g using GF.ind' with
  | hato a =>
    intro _ _ θ _ hc h
    simp only [GF.toFormula] at hc h
    have hnot : ¬ Sat sig tr θ a.toFormula := fun ht =>
      h (sat_atom_take ht (fun i hi => hcut _ (hc i hi)))
    cases a with
    | less i j =>
      simp only [toIH, toIHAtom, sat_gdisj, List.mem_cons, List.mem_singleton, List.not_mem_nil,
        or_false, exists_eq_or_imp, exists_eq_left]
      simp only [GF.toFormula, GAtom.toFormula, Sat] at hnot ⊢
      by_cases hl : θ.time j < θ.time i
      · exact .inr hl
      · exact .inl (Rat.le_antisymm (Rat.not_lt.1 hnot) (Rat.not_lt.1 hl)).symm
    | action fa i => simp only [toIH, toIHAtom, sat_gnotAtom]; exact hnot
    | eq s t | subterm s t => simp only [toIH, toIHAtom, sat_gnotAtom]; exact hnot
    | teq i j => simp only [toIH, toIHAtom, sat_gnotAtom]; exact hnot
  | hdisj gs ih =>
    intro hp hb θ hℓ hc h
    rw [sat_disj] at h
    simp only [toIH, toIHL_eq, sat_gconj, List.mem_map]
    rintro _ ⟨g, hg, rfl⟩
    exact ih g hg (allBlocks_disj hp g hg) (allBlocks_disj hb g hg) θ hℓ
      (fun i hi => hc i (freeT_disj hg hi)) (fun hs => h ⟨g, hg, hs⟩)
  | hconj gs ih =>
    intro hp hb θ hℓ hc h
    rw [sat_conj] at h
    simp only [toIH, toIHL_eq, sat_gdisj, List.mem_map]
    obtain ⟨g, hg⟩ := Classical.not_forall.1 h
    obtain ⟨hg, hs⟩ := Classical.not_imp.1 hg
    exact ⟨_, ⟨g, hg, rfl⟩, ih g hg (allBlocks_conj hp g hg) (allBlocks_conj hb g hg) θ hℓ
      (fun i hi => hc i (freeT_conj hg hi)) hs⟩
  | hg q xs as b ih =>
    intro hp hb θ hℓ hc h
    obtain ⟨hpq, hpb⟩ := allBlocks_guarded hp
    obtain ⟨hbq, hbb⟩ := allBlocks_guarded hb
    have hℓx : QVar.time ℓ ∉ xs := fun hm => by
      simp only [Bool.not_eq_true'] at hbq; rw [List.contains_iff_mem.2 hm] at hbq; cases hbq
    cases q with
    | all =>
      simp only [Bool.not_eq_true', bne_eq_false_iff_eq, Bool.true_or, Bool.or_eq_true,
        beq_self_eq_true, bne_self_eq_false, Bool.false_or] at hpq
      simp only [GF.toFormula] at h
      -- a valuation of the block that refutes the body on the prefix
      have : ∃ θw, UpdAt sig θ θw xs ∧
          ¬ Sat sig (tr.take (tr.length - 1)) θw (.imp (guardsF as) b.toFormula) := by
        apply Classical.byContradiction
        intro hn
        exact h (sat_qPrefix_all_of _ _ xs θ fun θw hw =>
          Classical.byContradiction fun hs => hn ⟨θw, hw, hs⟩)
      obtain ⟨θw, hw, hn⟩ := this
      simp only [Sat] at hn
      obtain ⟨hga, hnb⟩ := Classical.not_imp.1 hn
      rw [sat_guardsF] at hga
      have hout : ∀ a ∈ as, ∀ i ∈ a.toFormula.freeT, QVar.time i ∉ xs →
          ¬ Cut (tr.length - 1) tr.length (θw.time i) := by
        intro a ha i hi hx
        rw [hw.2.1 i hx]; exact hcut _ (hc i (freeT_guarded_guard ha hi hx))
      have hpin := blockPinned_sound (List.length_take_le _ _) hpq hga hout
      have hθwℓ : θw.time ℓ = tr.length := by rw [hw.2.1 ℓ hℓx]; exact hℓ
      have hne' : ∀ i, QVar.time i ∈ xs → θw.time i ≠ tr.length :=
        fun i hi he => hpin i hi ((cut_pred_iff hne _).2 he)
      simp only [toIH, sat_gex]
      apply sat_qPrefix_ex_of tr _ xs θ θw hw
      simp only [Sat]
      refine ⟨(sat_guardsF tr θw as).2 (fun a ha => sat_atom_of_take (hga a ha)), ?_⟩
      rw [sat_gconj]
      intro g' hg'
      rcases List.mem_append.1 hg' with hg' | hg'
      · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hg'
        rw [sat_gnotAtom]
        simp only [GAtom.toFormula, Sat]
        rw [hθwℓ]
        exact fun he => hne' x (mem_lastVs.1 hx) he.symm
      · rw [List.mem_singleton.1 hg']
        refine ih hpb hbb θw hθwℓ (fun i hi => ?_) hnb
        by_cases hx : QVar.time i ∈ xs
        · exact hne' i hx
        · rw [hw.2.1 i hx]; exact hc i (freeT_guarded_body hi hx)
    | ex =>
      simp only [GF.toFormula] at h
      simp only [toIH, sat_gall]
      show Sat sig tr θ (qPrefix .all xs (.imp (guardsF as) _))
      apply sat_qPrefix_all_of
      intro θw hw hga
      rw [sat_guardsF] at hga
      have hθwℓ : θw.time ℓ = tr.length := by rw [hw.2.1 ℓ hℓx]; exact hℓ
      rw [sat_gdisj]
      by_cases hl : ∃ x ∈ lastVs xs, θw.time x = tr.length
      · obtain ⟨x, hx, he⟩ := hl
        refine ⟨.ato (.teq x ℓ), List.mem_append_left _ (List.mem_map_of_mem hx), ?_⟩
        simp only [GF.toFormula, GAtom.toFormula, Sat]
        rw [he, hθwℓ]
      · have hne' : ∀ i, QVar.time i ∈ xs → θw.time i ≠ tr.length :=
          fun i hi he => hl ⟨i, mem_lastVs.2 hi, he⟩
        have hnc : ∀ i, (QVar.time i ∉ xs → i ∈ (GF.guarded .ex xs as b).toFormula.freeT) →
            θw.time i ≠ tr.length := by
          intro i hi
          by_cases hx : QVar.time i ∈ xs
          · exact hne' i hx
          · rw [hw.2.1 i hx]; exact hc i (hi hx)
        have hgp : ∀ a ∈ as, Sat sig (tr.take (tr.length - 1)) θw a.toFormula :=
          fun a ha => sat_atom_take (hga a ha)
            (fun i hi => hcut _ (hnc i (fun hx => freeT_guarded_guard ha hi hx)))
        have hnb : ¬ Sat sig (tr.take (tr.length - 1)) θw b.toFormula := fun hs =>
          h (sat_qPrefix_ex_of _ _ xs θ θw hw
            (show Sat sig _ θw (.and (guardsF as) b.toFormula) from
              ⟨(sat_guardsF _ θw as).2 hgp, hs⟩))
        exact ⟨toIH ℓ b, List.mem_append_right _ (List.mem_singleton_self _),
          ih hpb hbb θw hθwℓ (fun i hi => hnc i (fun hx => freeT_guarded_body hi hx)) hnb⟩

/-- No action guard holds on the empty trace. -/
theorem not_sat_nil_action {θ : Valuation FN PN} {as : List GAtom}
    (h : as.any GAtom.isAction = true) : ¬ ∀ a ∈ as, Sat sig ([] : Trace FN PN sig.equations) θ a.toFormula := by
  intro hs
  obtain ⟨a, ha, hact⟩ := List.any_eq_true.1 h
  cases a with
  | action fa i =>
    obtain ⟨m, _, ⟨h1, h2⟩, _⟩ := hs _ ha
    simp at h2; omega
  | eq _ _ | subterm _ _ => simp [GAtom.isAction] at hact
  | less _ _ => simp [GAtom.isAction] at hact
  | teq _ _ => simp [GAtom.isAction] at hact

mutual
/-- **`emptySat` is the value on the empty trace**, under every valuation. -/
theorem emptySat_sat (θ : Valuation FN PN) : ∀ (g : GF) (b : Bool), emptySat g = some b →
    (Sat sig ([] : Trace FN PN sig.equations) θ g.toFormula ↔ b = true)
  | .ato _, b, h => by simp [emptySat] at h
  | .disj gs, b, h => by
    rw [sat_disj]; exact emptySatOr_sat θ gs b (by simpa only [emptySat] using h)
  | .conj gs, b, h => by
    rw [sat_conj]; exact emptySatAnd_sat θ gs b (by simpa only [emptySat] using h)
  | .guarded q xs as body, b, h => by
    simp only [emptySat] at h
    split at h
    · rename_i hc
      simp only [Option.some.injEq] at h
      subst h
      cases q with
      | all =>
        simp only [beq_self_eq_true, iff_true, GF.toFormula]
        apply sat_qPrefix_all_of
        intro θw _ hg
        exact absurd ((sat_guardsF _ θw as).1 hg) (not_sat_nil_action hc)
      | ex =>
        simp only [reduceCtorEq, beq_iff_eq, iff_false, GF.toFormula]
        intro hs
        obtain ⟨θw, _, hg, _⟩ := sat_qPrefix_ex _ _ xs θ hs
        exact not_sat_nil_action hc ((sat_guardsF _ θw as).1 hg)
    · cases h

theorem emptySatOr_sat (θ : Valuation FN PN) : ∀ (gs : List GF) (b : Bool), emptySatOr gs = some b →
    ((∃ g ∈ gs, Sat sig ([] : Trace FN PN sig.equations) θ g.toFormula) ↔ b = true)
  | [], b, h => by simp only [emptySatOr, Option.some.injEq] at h; subst h; simp
  | g :: gs, b, h => by
    cases h1 : emptySat g with
    | none => simp [emptySatOr, h1] at h
    | some a =>
      cases h2 : emptySatOr gs with
      | none => simp [emptySatOr, h1, h2] at h
      | some c =>
        simp only [emptySatOr, h1, h2, Option.some.injEq] at h
        subst h
        have e1 := emptySat_sat θ g a h1
        have e2 := emptySatOr_sat θ gs c h2
        simp only [List.mem_cons, exists_eq_or_imp, Bool.or_eq_true]
        rw [e1, e2]

theorem emptySatAnd_sat (θ : Valuation FN PN) : ∀ (gs : List GF) (b : Bool), emptySatAnd gs = some b →
    ((∀ g ∈ gs, Sat sig ([] : Trace FN PN sig.equations) θ g.toFormula) ↔ b = true)
  | [], b, h => by simp only [emptySatAnd, Option.some.injEq] at h; subst h; simp
  | g :: gs, b, h => by
    cases h1 : emptySat g with
    | none => simp [emptySatAnd, h1] at h
    | some a =>
      cases h2 : emptySatAnd gs with
      | none => simp [emptySatAnd, h1, h2] at h
      | some c =>
        simp only [emptySatAnd, h1, h2, Option.some.injEq] at h
        subst h
        have e1 := emptySat_sat θ g a h1
        have e2 := emptySatAnd_sat θ gs c h2
        simp only [List.mem_cons, forall_eq_or_imp, Bool.and_eq_true]
        rw [e1, e2]
end

/-- **A formula false on the empty trace** (`emptySat`) has no model on the empty trace. -/
theorem not_sat_nil_of_emptySat {g : GF} (h : emptySat g = some false) (θ : Valuation FN PN) :
    ¬ Sat sig ([] : Trace FN PN sig.equations) θ g.toFormula := by
  intro hs
  cases (emptySat_sat θ g false h).1 hs

end Lemmas

/-! ## The induction principle -/

/-- **A model of the step case**: a model in which the node variables of the interface are at
    the last node (`dg.nodes.length`: node `k` is at position `k + 1`). For the step case's
    system the interface is `[ℓ]`, so `ℓ` is the last node, which `last(#x)`, encoded as
    `#x = ℓ`, means. -/
structure ModelL (ND : NDSpec) (T : Theory) (Γ : System) (dg : DGraph FN PN)
    (θ : Valuation FN PN) : Prop where
  model : Model ND T Γ dg θ
  last : ∀ i ∈ Γ.iface.tps, θ.time i = dg.nodes.length

/-- **The step case's system** (Tamarin's `non_empty_trace` case): the inducted formula `g2`
    with its induction hypothesis (`gconj [gf, gfIH]` of `ginduct`), the valid formulas `extra`,
    and `ℓ` as the interface. -/
def stepSystem (g2 : GF) (ℓ : TimepointVar) (extra : List GF) : System :=
  { formulas := gconj [g2, toIH ℓ g2] :: extra, iface := { tps := [ℓ] } }

theorem GF.not_mem_freeT_of_closedT {g : GF} (h : g.closedT = true) (i : TimepointVar) :
    i ∉ g.toFormula.freeT := by
  simp only [GF.closedT, List.isEmpty_iff] at h
  rw [h]; simp

/-- **The induction principle**, in the checker's vocabulary: no admitted normal dependency
    graph satisfies `ψ` if
    * `ψ` implies, on admitted traces, the inducted formula `g2` (Tamarin's `gf2`, the
      negated lemma conjoined with the restrictions that are not safety formulas);
    * the restrictions hold exactly when the formulas `safe` (pinned closed safety formulas,
      which survive prefixes) hold and `g2` holds;
    * `g2` is closed in its timepoint variables, false on the empty trace (the base case,
      `emptySat`), pinned, and binds no `ℓ`;
    * the step case has no model in which `ℓ` is the last node (`ModelL`), with valid
      formulas `extra`.
    The deduction's own conditions must survive the removal of the last node
    (`NDSpec.DropLastClosed`). The proof takes a counterexample with the fewest nodes: its
    prefix without the last node is normal and satisfies `safe`, so it does not satisfy `g2`,
    and the counterexample satisfies the induction hypothesis (`sat_toIH`). -/
theorem noCounterexampleMod_of_induction {ND : NDSpec} {T : Theory} {ψ : Formula} {g2 : GF}
    {safe extra : List GF} {ℓ : TimepointVar}
    (hfr : EqFacts FN PN T.sig) (hd : rulesDeclared ND T = true)
    (hND : ND.DropLastClosed FN PN T)
    (hg : ∀ (tr : Trace FN PN T.sig.equations) (θ : Valuation FN PN), θ.RespectsSorts T.sig →
      T.Admits tr → Sat T.sig tr θ ψ → Sat T.sig tr θ g2.toFormula)
    (hsafe : ∀ tr : Trace FN PN T.sig.equations, T.Admits tr →
      ∀ e ∈ safe, Models T.sig tr e.toFormula)
    (hadm : ∀ (tr : Trace FN PN T.sig.equations) (θ : Valuation FN PN), θ.RespectsSorts T.sig →
      (∀ e ∈ safe, Models T.sig tr e.toFormula) → Sat T.sig tr θ g2.toFormula → T.Admits tr)
    (hsafeOk : ∀ e ∈ safe, e.closedT = true ∧ e.safety = true ∧ e.pinned = true)
    (hclosed : g2.closedT = true) (hbase : emptySat g2 = some false) (hpin : g2.pinned = true)
    (hℓ : g2.notBinds ℓ = true)
    (hextra : ∀ e ∈ extra, ValidMod FN PN T e ND)
    (hstep : ∀ (dg : DGraph FN PN) (θ : Valuation FN PN),
      ¬ ModelL ND T (stepSystem g2 ℓ extra) dg θ) :
    NoCounterexampleMod FN PN T ψ ND := by
  intro dg0 hdg0 hadm0 θ0 hθ0 hsat0
  have key : ∀ k, ∀ dg : DGraph FN PN, dg.nodes.length = k → dg.NormalMod ND T →
      (∀ e ∈ safe, Models T.sig (dg.trace T.sig.equations) e.toFormula) →
      ∀ θ : Valuation FN PN, θ.RespectsSorts T.sig →
        ¬ Sat T.sig (dg.trace T.sig.equations) θ g2.toFormula := by
    intro k
    induction k using Nat.strongRecOn with
    | _ k ih =>
    intro dg hlen hdg hs θ hθ hsat
    cases k with
    | zero =>
      have : dg.trace T.sig.equations = [] := by
        simp only [DGraph.trace, List.map_eq_nil_iff]; exact List.eq_nil_of_length_eq_zero hlen
      rw [this] at hsat
      exact not_sat_nil_of_emptySat hbase θ hsat
    | succ m =>
      have htrlen : (dg.trace T.sig.equations).length = m + 1 := by simp [DGraph.trace, hlen]
      have hpre : (dg.trace T.sig.equations).take ((dg.trace T.sig.equations).length - 1) =
          (dg.take m).trace T.sig.equations := by
        rw [DGraph.trace_take, htrlen, Nat.add_sub_cancel]
      have hdp : (dg.take m).NormalMod ND T := by
        have := hND dg hdg
        rw [hlen, Nat.add_sub_cancel] at this
        exact hdg.take this
      have hsp : ∀ e ∈ safe, Models T.sig ((dg.take m).trace T.sig.equations) e.toFormula := by
        intro e he θ' hθ'
        obtain ⟨hcl, hsf, hpn⟩ := hsafeOk e he
        rw [DGraph.trace_take]
        exact sat_take_of_safety _ m e hsf hpn θ'
          (fun i hi => absurd hi (GF.not_mem_freeT_of_closedT hcl i)) (hs e he θ' hθ')
      -- the valuation with values in normal form and `ℓ` at the last position
      obtain ⟨θ', ht, hθ', heq, hnf⟩ := hfr.normalVal hθ
      let θ1 := θ'.updTime ℓ ((m + 1 : Nat) : Rat)
      have hθ1 : θ1.RespectsSorts T.sig := hθ'
      have hsat1 : Sat T.sig (dg.trace T.sig.equations) θ1 g2.toFormula :=
        (Sat_congr_free _ _ θ1 θ' (fun _ _ => rfl)
          (fun i hi => absurd hi (GF.not_mem_freeT_of_closedT hclosed i))).2
          ((Sat_congr _ _ θ θ' heq ht.symm).1 hsat)
      have hθ1ℓ : θ1.time ℓ = ((m + 1 : Nat) : Rat) := by simp [θ1, Valuation.updTime]
      have hno : ¬ Sat T.sig ((dg.trace T.sig.equations).take
          ((dg.trace T.sig.equations).length - 1)) θ1 g2.toFormula := by
        rw [hpre]
        exact ih m (Nat.lt_succ_self m) (dg.take m) (by simp [DGraph.take_length, hlen]) hdp hsp
          θ1 hθ1
      have hih := sat_toIH (dg.trace T.sig.equations) (by omega) ℓ g2 hpin hℓ θ1
        (by rw [hθ1ℓ, htrlen])
        (fun i hi => absurd hi (GF.not_mem_freeT_of_closedT hclosed i)) hno
      have hadm1 := hadm _ θ1 hθ1 hs hsat1
      refine hstep dg θ1 ⟨Model.ofFormulas hdg (DGraph.built_of_declared hfr hd hdg.toIsDGMod)
        hadm1 hθ1 hnf (fun g hg => ?_) _, ?_⟩
      · rcases List.mem_cons.1 hg with rfl | hg
        · rw [sat_gconj]
          intro g' hg'
          simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hg'
          rcases hg' with rfl | rfl
          · exact hsat1
          · exact hih
        · exact hextra g hg dg hdg hadm1 θ1 hθ1
      · intro i hi
        have hi : i = ℓ := by simpa [stepSystem] using hi
        subst hi
        rw [hθ1ℓ, hlen]
  exact key _ dg0 rfl hdg0 (hsafe _ hadm0) θ0 hθ0 (hg _ _ hθ0 hadm0 hsat0)

end Tamarin.Cert
