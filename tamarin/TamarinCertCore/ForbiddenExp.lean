/-
  The forbidden exponentiation (the thesis's N6, Tamarin's `hasForbiddenExp`,
  `Contradictions.hs`).

  A deduction that forbids exponentiations (`NDSpec.forbidExp`, `NDSpec.noForbidden`; for
  Diffie-Hellman `NDSpec.dh`) has no `d_exp` node with the premises `KD(a)`, `KU(b)` and the
  conclusion `KD(c ^ d)`, where `c` has no fresh name and no symbol that the attacker does not
  apply, and every factor of `d` is a factor of `b` (`GInst.ForbiddenExp`). The step closes a
  system with a node of that shape in every model: `c` never contains fresh names or such
  symbols and its instances are their own canonical representatives (`neverFP`, `rigid`, as
  for ForbiddenKD), and every factor of `d` is, modulo the axioms, a factor of `b`
  (`factorsIn`): the factors of an instance are those of the instances of the term's factors
  (`mem_factors_inst`), and of the canonical representative those of the message
  (`mem_factors_cn`). For bilinear pairings the corresponding step also covers
  scaling a public point and powers of a pairing of points known via earlier KU actions.
-/
import TamarinCertCore.NormalSteps
import TamarinCertCore.DH.FactorsM

set_option autoImplicit false

namespace Tamarin.Cert

open Tamarin.Semantics

variable {FN PN : Type} [PubConst PN] {ND : NDSpec}

/-! ## Factors of instances -/

/-- A factor of an instance is a factor of the instance of a factor. -/
theorem mem_factors_inst {θ : Semantics.GSubst FN PN} :
    ∀ (t : TheoryTerm) (z : Msg FN PN), z ∈ DH.factors (t.inst θ) →
      ∃ s ∈ DH.factors t, z ∈ DH.factors (s.inst θ) := by
  intro t
  induction t using Term.ind' with
  | hvar x => intro z hz; exact ⟨.var x, by rw [DH.factors.eq_def]; simp, hz⟩
  | hconst c => intro z hz; exact ⟨.pub c, by rw [DH.factors.eq_def]; simp, hz⟩
  | happ f args ih =>
    intro z hz
    simp only [Term.inst_app] at hz
    by_cases hf : f = "mult" ∨ f = "inv"
    · rw [DH.factors_app, ite_eq_left hf] at hz ⊢
      obtain ⟨m, hm, hzm⟩ := List.mem_flatMap.1 hz
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hm
      obtain ⟨s, hs, hzs⟩ := ih a ha z hzm
      exact ⟨s, List.mem_flatMap.2 ⟨a, ha, hs⟩, hzs⟩
    · refine ⟨.app f args, ?_, ?_⟩
      · rw [DH.factors_app, ite_eq_right hf]; exact List.mem_singleton_self _
      · simpa only [Term.inst_app] using hz

/-- The factors of the instance of a factor are factors of the instance. -/
theorem factors_inst_of_mem {θ : Semantics.GSubst FN PN} :
    ∀ (t s : TheoryTerm), s ∈ DH.factors t → ∀ z : Msg FN PN, z ∈ DH.factors (s.inst θ) →
      z ∈ DH.factors (t.inst θ) := by
  intro t
  induction t using Term.ind' with
  | hvar x =>
    intro s hs z hz
    rw [DH.factors.eq_def] at hs
    simp only [List.mem_singleton] at hs; subst hs; exact hz
  | hconst c =>
    intro s hs z hz
    rw [DH.factors.eq_def] at hs
    simp only [List.mem_singleton] at hs; subst hs; exact hz
  | happ f args ih =>
    intro s hs z hz
    simp only [Term.inst_app]
    by_cases hf : f = "mult" ∨ f = "inv"
    · rw [DH.factors_app, ite_eq_left hf] at hs ⊢
      obtain ⟨a, ha, hsa⟩ := List.mem_flatMap.1 hs
      exact List.mem_flatMap.2 ⟨a.inst θ, List.mem_map_of_mem ha, ih a ha s hsa z hz⟩
    · rw [DH.factors_app, ite_eq_right hf] at hs
      simp only [List.mem_singleton] at hs; subst hs
      simpa only [Term.inst_app] using hz

/-- Every factor of `d` is, modulo the axioms of `S`, a factor of `b`. -/
def factorsIn (S : ACSyms) (d b : TheoryTerm) : Bool :=
  (DH.factors d).all fun s => (DH.factors b).any (Term.eqv S s)

/-- **Factors of the canonical instances**: if every factor of `d` is, modulo the axioms, a
    factor of `b`, then every factor of the canonical representative of an instance of `d` is
    one of the canonical representative of the instance of `b`. -/
theorem factorsIn_sound {sig : Signature} (hinv : "inv" ∉ (sigSyms sig).ac) {d b : TheoryTerm}
    (h : factorsIn (sigSyms sig) d b = true) (θ : Semantics.GSubst FN PN) :
    ∀ z ∈ DH.factors (cn (sigSyms sig) (d.inst θ)), z ∈ DH.factors (cn (sigSyms sig) (b.inst θ)) := by
  have hax := sigAxioms sig
  intro z hz
  rw [DH.mem_factors_cn _ hinv] at hz ⊢
  obtain ⟨z1, hz1, rfl⟩ := List.mem_map.1 hz
  obtain ⟨s, hs, hzs⟩ := mem_factors_inst d z1 hz1
  simp only [factorsIn, List.all_eq_true, List.any_eq_true] at h
  obtain ⟨s', hs', heqv⟩ := h s hs
  have he : cn (sigSyms sig) (s.inst θ) = cn (sigSyms sig) (s'.inst θ) :=
    cn_eq_of_eqE hax (Term.eqv_sound hax θ heqv)
  have h1 : cn (sigSyms sig) z1 ∈ DH.factors (cn (sigSyms sig) (s'.inst θ)) := by
    rw [← he, DH.mem_factors_cn _ hinv]; exact List.mem_map_of_mem hzs
  rw [DH.mem_factors_cn _ hinv] at h1
  obtain ⟨y, hy, hye⟩ := List.mem_map.1 h1
  rw [← hye]
  exact List.mem_map_of_mem (factors_inst_of_mem b s' hs' y hy)

/-! ## The step -/

/-- The node `i` of the system has the premises `KD(a)`, `KU(b)` and the conclusion
    `KD(c ^ d)` of a forbidden exponentiation in every model, and the deduction forbids them
    (`fe` is `ND.forbidExp`): no case. -/
def forbiddenExpStep (T : Theory) (fe : Bool) (i : TimepointVar) (a b c d : TheoryTerm) (Γ : System) :
    Option (List System) :=
  if fe = true ∧ "inv" ∉ (sigSyms T.sig).ac ∧ "exp" ∉ (sigSyms T.sig).ac ∧ "exp" ∉ (sigSyms T.sig).c ∧
      (∃ n ∈ Γ.nodes, n.id = i ∧ n.ref = .destr "_exp" ∧
        n.premises = [⟨"KD", true, [a]⟩, ⟨"KU", true, [b]⟩] ∧
        n.conclusions = [⟨"KD", true, [.app "exp" [c, d]]⟩]) ∧
      neverFP T.sig c = true ∧ rigid ((sigSyms T.sig).ac ++ (sigSyms T.sig).c) c = true ∧
      factorsIn (sigSyms T.sig) d b = true then some []
  else none

theorem forbiddenExpStep_complete {T : Theory} {fe : Bool} {i : TimepointVar} {a b c d : TheoryTerm}
    {Γ : System} {Γs : List System} (hfe : fe = ND.forbidExp)
    (h : forbiddenExpStep T fe i a b c d Γ = some Γs) : Complete FN PN ND T Γ Γs := by
  subst hfe
  intro dg θ hM
  unfold forbiddenExpStep at h
  split at h
  · rename_i hc
    obtain ⟨hfe, hinv, hexpA, hexpC, ⟨n, hn, -, href, hps, hcs⟩, hnfp, hrig, hfac⟩ := hc
    obtain ⟨k, _, hg⟩ := hM.holds.nodes n hn
    refine absurd ⟨?_, cn (sigSyms T.sig) (a.inst θ.msg), cn (sigSyms T.sig) (b.inst θ.msg),
      c.inst θ.msg, cn (sigSyms T.sig) (d.inst θ.msg), ?_, ?_, not_hasFreshPriv hM.sorts c hnfp,
      factorsIn_sound hinv hfac θ.msg⟩
      (ND.noForbidden T.sig dg hfe hM.normal.cond _ (List.mem_of_getElem? hg))
    · simp [Node.inst, href]
    · simp [Node.inst, hps, Semantics.Fact.instC]
    · simp only [Node.inst, hcs, Semantics.Fact.instC, List.map_cons, List.map_nil, Term.inst_app,
        cn_app_free hexpA hexpC, cn_inst_rigid hM.sorts c hrig]
  · cases h


/-! ## Bilinear-pairing contradictions -/

/-- A point available before the reduction, either a public
    term or witnessed by a strictly earlier KU action. -/
def knownBeforeB (T : Theory) (Γ : System) (i : TimepointVar) (x : TheoryTerm) : Bool :=
  neverFP T.sig x || normalTerm T Γ x && Γ.varsT.any fun j =>
    (Γ.after j).contains i && Γ.hasAtom (sigSyms T.sig) (.action (kuAct x) j)

theorem knownBeforeB_sound {T : Theory} {Γ : System} {dg : DGraph FN PN}
    {θ : Valuation FN PN} {i : TimepointVar} {k : Nat} {x : TheoryTerm}
    (hM : Model ND T Γ dg θ) (hfr : EqFacts FN PN T.sig) (hka : kuActsConcs ND T = true)
    (hk : AtNode θ i k) (hx : knownBeforeB T Γ i x = true) :
    dg.KnownBefore T.sig k (cn (sigSyms T.sig) (x.inst θ.msg)) := by
  simp only [knownBeforeB, Bool.or_eq_true, Bool.and_eq_true, List.any_eq_true] at hx
  rcases hx with hx | ⟨hm, j, -, hj, ha⟩
  · exact .inl ⟨noFP_cn (sigAxioms T.sig) _ (not_hasFreshPriv hM.sorts x hx), cn_idem (sigAxioms T.sig) _⟩
  · obtain ⟨l, hl, hku⟩ := ku_witness hM hfr hka hm ha
    have hlt := after_sound hM (List.contains_iff_mem.1 hj)
    unfold AtNode at hk hl
    rw [hl,hk] at hlt
    exact .inr ⟨l, by have := Rat.natCast_lt_natCast.1 hlt; omega, hku⟩

/-- Both arguments of the pairing must be available. Reordering them during
    canonicalization does not affect the evidence. -/
def knownPairB (T : Theory) (Γ : System) (i : TimepointVar) : TheoryTerm → Bool
  | .app "em" [x,y] => canApply T.sig "em" 2 && knownBeforeB T Γ i x && knownBeforeB T Γ i y
  | _ => false

theorem knownPairB_sound {T : Theory} {Γ : System} {dg : DGraph FN PN}
    {θ : Valuation FN PN} {i : TimepointVar} {k : Nat} {c : TheoryTerm}
    (hM : Model ND T Γ dg θ) (hfr : EqFacts FN PN T.sig) (hka : kuActsConcs ND T = true)
    (hk : AtNode θ i k) (hc : knownPairB T Γ i c = true) :
    dg.KnownPair T.sig k (cn (sigSyms T.sig) (c.inst θ.msg)) := by
  unfold knownPairB at hc
  split at hc
  · rename_i x y
    simp only [Bool.and_eq_true] at hc
    refine ⟨hc.1.1, _, _, ?_, knownBeforeB_sound hM hfr hka hk hc.1.2,
      knownBeforeB_sound hM hfr hka hk hc.2⟩
    simp only [Term.inst_app, List.map_cons, List.map_nil, cn_app, cn_idem (sigAxioms T.sig)]
  · cases hc

set_option synthInstance.maxSize 256 in
/-- Closing a redundant scaling of a public point or an exponentiation of
    a pairing of known points. The result's scalar must be constructible
    from the second premise in either case. -/
def forbiddenBPStep (T : Theory) (fe ka : Bool) (i : TimepointVar) (a b c d : TheoryTerm)
    (Γ : System) : Option (List System) :=
  if fe = true ∧ T.sig.bp = true ∧ "inv" ∉ (sigSyms T.sig).ac ∧
      factorsIn (sigSyms T.sig) d b = true ∧
      (∃ n ∈ Γ.nodes, n.id = i ∧ n.premises = [kdFact a, kuFact b] ∧
       ((n.ref = .destr "_pmult" ∧ n.conclusions = [kdFact (.app "pmult" [d,c])] ∧
          "pmult" ∉ (sigSyms T.sig).ac ∧ "pmult" ∉ (sigSyms T.sig).c ∧
          neverFP T.sig c = true) ∨
        (n.ref = .destr "_exp" ∧ n.conclusions = [kdFact (.app "exp" [c,d])] ∧
          "exp" ∉ (sigSyms T.sig).ac ∧ "exp" ∉ (sigSyms T.sig).c ∧
          ka = true ∧ knownPairB T Γ i c = true))) then some []
  else none

theorem forbiddenBPStep_complete {T : Theory} {fe ka : Bool} {i : TimepointVar}
    {a b c d : TheoryTerm} {Γ : System} {Γs : List System}
    (hfr : EqFacts FN PN T.sig) (hfe : fe = ND.forbidExp) (hka : ka = kuActsConcs ND T)
    (h : forbiddenBPStep T fe ka i a b c d Γ = some Γs) : Complete FN PN ND T Γ Γs := by
  subst hfe hka
  intro dg θ hM
  unfold forbiddenBPStep at h
  split at h
  · rename_i hc
    obtain ⟨hfe, hbp, hinv, hfac, n, hn, hid, hps, hor⟩ := hc
    obtain ⟨k, hk, hg⟩ := hM.holds.nodes n hn
    rw [hid] at hk
    refine absurd ⟨hbp, cn (sigSyms T.sig) (a.inst θ.msg), cn (sigSyms T.sig) (b.inst θ.msg),
      cn (sigSyms T.sig) (c.inst θ.msg), cn (sigSyms T.sig) (d.inst θ.msg), ?_,
      factorsIn_sound hinv hfac θ.msg, ?_⟩ (ND.noForbiddenBP T.sig dg hfe hM.normal.cond k _ hg)
    · simp [Node.inst, hps, kdFact, kuFact, Semantics.Fact.instC]
    rcases hor with ⟨hr, hcs, hac, hcomm, hpub⟩ | ⟨hr, hcs, hac, hcomm, hku, hp⟩
    · refine .inl ⟨hr, ?_, noFP_cn (sigAxioms T.sig) _ (not_hasFreshPriv hM.sorts c hpub)⟩
      simp only [Node.inst, hcs, kdFact, Semantics.Fact.instC, List.map_cons, List.map_nil,
        Term.inst_app, cn_app_free hac hcomm]
    · refine .inr ⟨hr, ?_, knownPairB_sound hM hfr hku hk hp⟩
      simp only [Node.inst, hcs, kdFact, Semantics.Fact.instC, List.map_cons, List.map_nil,
        Term.inst_app, cn_app_free hac hcomm]
  · cases h

end Tamarin.Cert
