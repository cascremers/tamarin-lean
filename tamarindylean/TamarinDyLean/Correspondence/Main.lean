/-
  The theorem of design document §15.2: for a theory and a lemma of the fragment, the
  lemma holds in the semantics iff it holds in the DSL's model.

  It combines the pieces of §15.5:
  * `SigFragment.ok` (`Signatures.lean`): the messages of a signature of the fragment, also
    with the built-ins `multiset`, `xor`, `diffie-hellman` and `bilinear-pairing` and with
    user-defined AC symbols, have the properties that the simulations need (`SigOK`,
    `Values.lean`); `SigOK.ofNoNat` (`NatSignatures.lean`): so have those of a signature with
    the built-in `natural-numbers`, where the model encodes numbers as literals, and
    `subterm_nat` (`NatSubterm.lean`): the two subterm relations agree with numbers;
  * `dslHolds_iff` (`Lists.lean`): the DSL's statement is a statement on lists of entries;
  * `toSemantics` (`ToSemantics.lean`): every list of the DSL corresponds to a semantics trace;
  * `fromSemantics` (`FromSemantics.lean`): every semantics trace corresponds to a list of the DSL, under
    an injective renaming of fresh values;
  * `formula_iff` (`Formulas.lean`): corresponding lists and traces satisfy the same
    closed guarded formulas of the fragment.

  The correspondence maps the book's natural-number fresh names to DyLean random
  values and its public constants to literals (`fv`, `pv`). The hypotheses are those of decision D36 (`BytesDisjoint`, `Confluent`,
  `DyLeanFacts`), and that the theory and the lemma are in the fragment, as the converter
  reports it in the manifest (`semantics: in`).
-/
import TamarinDyLean.Correspondence.FromSemantics
import TamarinDyLean.Correspondence.Signatures
import TamarinDyLean.Correspondence.NatSignatures
import TamarinDyLean.Correspondence.NatSubterm

set_option linter.unusedSectionVars false

namespace TamarinDyLean
open Tamarin Tamarin.Semantics

open DY

/-! ## The fragment, as the report states it -/

section Report

theorem parts_of_report {T : Theory} (hT : T.fragmentReport.1 = []) :
    sigInFragment T.sig = true ∧ (∀ ru ∈ T.rules, ru.inFragment T.sig = true) ∧
      ∀ ρ ∈ T.restrictions, ρ.fragmentIssue T.sig = none := by
  simp only [Theory.fragmentReport, List.map_eq_nil_iff, List.filter_eq_nil_iff, List.mem_cons,
    List.not_mem_nil, or_false, Bool.not_eq_true', forall_eq_or_imp, forall_eq] at hT
  obtain ⟨h1, h2, h3⟩ := hT
  have h2' : ∀ ru ∈ T.rules, ru.inFragment T.sig = true := by
    intro ru hru
    have e : (T.rules.filter (fun ru => !Rule.inFragment T.sig ru)) = [] := by
      simpa [List.isEmpty_iff] using h2
    simpa using List.filter_eq_nil_iff.1 e ru hru
  have h3' : (T.restrictions.filterMap (Formula.fragmentIssue T.sig)) = [] := by
    simpa [List.isEmpty_iff] using h3
  refine ⟨by simpa using h1, h2', ?_⟩
  intro ρ hρ
  cases hi : ρ.fragmentIssue T.sig with
  | none => rfl
  | some r =>
    have : r ∈ T.restrictions.filterMap (Formula.fragmentIssue T.sig) := List.mem_filterMap.2 ⟨ρ, hρ, hi⟩
    rw [h3'] at this; simp at this

theorem of_fragmentIssue {sig : Signature} {φ : Formula} (h : φ.fragmentIssue sig = none) :
    φ.free = [] ∧ φ.guarded = true ∧ φ.inFragment sig = true := by
  simp only [Formula.fragmentIssue] at h
  split at h; · simp at h
  split at h; · simp at h
  split at h; · simp at h
  split at h; · simp at h
  split at h; · simp at h
  split at h; · simp at h
  rename_i _ h1 h2 _ _ h3
  refine ⟨by simpa using h1, by simpa using h2, by simpa using h3⟩

variable [Bytes.Def] [Bytes.Has AppF]
variable [Bytes.Has Literal.BytesPart.Functor] [Bytes.Has Random.BytesPart.Functor]

/-- A formula of the fragment satisfies the conditions of `formula_iff`. -/
theorem formOK_of {T : Theory} {φ : Formula} (h : φ.inFragment T.sig = true) :
    FormOK T.sig φ := by
  simp only [Formula.inFragment, Bool.and_eq_true, List.all_eq_true, bne_iff_ne, ne_eq,
    Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨hns, -⟩, -⟩, hterms⟩, hacts⟩ := h
  refine ⟨fun t ht => hterms t ht, fun fa hfa hk => ?_,
    fun hsub => hns.resolve_left (by simp [hsub])⟩
  obtain ⟨-, hk'⟩ := hacts fa hfa
  rcases hk' with hk' | ⟨hl, hp⟩
  · exact absurd hk hk'
  · exact ⟨hl, by simpa using hp⟩

end Report

/-! ## The theorem -/

section Main

variable [Bytes.Def] [Bytes.Has AppF]
variable [Bytes.Has Literal.BytesPart.Functor] [Bytes.Has Random.BytesPart.Functor]
variable [ExecTrace.Def]
variable [ExecTrace.Has Network.TracePart.Exec] [ExecTrace.Has Random.TracePart.Exec]
variable [ExecTrace.Has (PersistentGlobalState.State.TracePart.Exec (LFact DFact))]
variable [ExecTrace.Has (ProtocolEvent.TracePart.Exec (RuleInstance DFact))]
variable [Trace.BaseAttackerKnows.Def] [Bytes.AttackerKnows.Def]

/-- The algebraic properties of a signature accepted by the correspondence check. -/
theorem SigOK.of_fragment {sig : Signature} (hd : BytesDisjoint)
    (hconf : Confluent FV PV sig.rules) (hsig : sigInFragment sig = true) : SigOK sig := by
  simp only [sigInFragment, Bool.and_eq_true] at hsig
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hnatf, hdh⟩, hac⟩, hsc⟩, hder⟩, hdecl⟩, hdestr⟩, hms⟩, hxor⟩ := hsig
  have hst := rootStable_of_sc_or_check hsc
  cases hnat : sig.nat with
  | false =>
    exact SigFragment.ok ⟨hd, hnat, hst, hconf, hder, hdecl, hdestr, hms, hxor, hdh, hac⟩
  | true =>
    -- with numbers: from the signature without the built-in
    obtain ⟨hn, heqs⟩ := nat_of_fragment hnatf hnat
    have hf₀ : SigFragment sig.noNat :=
      ⟨hd, rfl, hst, hconf, hder, by rw [rhsDeclared_noNat]; exact hdecl,
        by rw [destrInFragment_noNat]; exact hdestr, hms, hxor, hdh, hac⟩
    exact SigOK.ofNoNat hnat hn (rules_noNum hnatf hnat) heqs hf₀.ok
      (fun hsub _ hν _ _ ha hb => subterm_nat hnat hn heqs hf₀ hsub hν ha hb)

/-- **The DSL agrees with the semantics** (design document §15.2). For a theory and a lemma of
    the fragment, the lemma holds in the semantics, with DyLean's random values and
    literals as fresh values and public constants, iff it holds in the DSL's model. -/
theorem semantics_iff_dsl (T : Theory) (hd : BytesDisjoint) (hconf : Confluent FV PV T.sig.rules)
    (hf : DyLeanFacts T.sig) (hT : T.fragmentReport.1 = []) (L : Lemma) (_hL : L ∈ T.lemmas)
    (hLin : L.formula.fragmentIssue T.sig = none) :
    Holds FV PV T L ↔ DSL.Holds T L := by
  obtain ⟨hsig, hrules, hrestr⟩ := parts_of_report hT
  have hs := SigOK.of_fragment hd hconf hsig
  have hok : ∀ ru ∈ T.rules, RuleOK T.sig ru := fun ru hru => RuleOK.of_inFragment (hrules ru hru)
  -- the formulas: restrictions and the lemma
  have hfor : ∀ φ, φ.fragmentIssue T.sig = none →
      ∀ {ν : FV → FV} {es : List Entry} {tr : Trace FV PV T.sig.equations} {pos : Nat → Nat}, Inj ν →
      CorrAt T.sig ν es tr pos → (T.formulaL φ es ↔ Models T.sig tr φ) := by
    intro φ hi ν es tr pos hν hc
    obtain ⟨hfree, hg, hin⟩ := of_fragmentIssue hi
    exact formula_iff hs hν hc φ hg (formOK_of hin) hfree
  have hres : ∀ {ν : FV → FV} {es : List Entry} {tr : Trace FV PV T.sig.equations} {pos : Nat → Nat}, Inj ν →
      CorrAt T.sig ν es tr pos →
      ((∀ ρ ∈ T.restrictions, T.formulaL ρ es) ↔ ∀ ρ ∈ T.restrictions, Models T.sig tr ρ) := by
    intro ν es tr pos hν hc
    constructor
    · intro h ρ hρ; exact (hfor ρ (hrestr ρ hρ) hν hc).1 (h ρ hρ)
    · intro h ρ hρ; exact (hfor ρ (hrestr ρ hρ) hν hc).2 (h ρ hρ)
  have hlem : ∀ {ν : FV → FV} {es : List Entry} {tr : Trace FV PV T.sig.equations} {pos : Nat → Nat}, Inj ν →
      CorrAt T.sig ν es tr pos → (T.formulaL L.formula es ↔ Models T.sig tr L.formula) :=
    fun hν hc => hfor L.formula hLin hν hc
  rw [dslHolds_iff hf L]
  cases hq : L.traceQuantifier <;> simp only [Holds, HoldsL, hq, Theory.IsAdmissibleTrace]
  · constructor
    · intro h es hreach hlin hρ
      obtain ⟨tr, pos, htr, hc⟩ := toSemantics hs hok hreach hlin
      exact (hlem inj_id hc).2 (h tr ⟨htr, (hres inj_id hc).1 hρ⟩)
    · rintro h tr ⟨htr, hadm⟩
      obtain ⟨es, pos, ν, hν, hreach, hlin, hc⟩ := fromSemantics hs hok htr
      exact (hlem hν hc).1 (h es hreach hlin ((hres hν hc).2 hadm))
  · constructor
    · rintro ⟨tr, ⟨htr, hadm⟩, hmod⟩
      obtain ⟨es, pos, ν, hν, hreach, hlin, hc⟩ := fromSemantics hs hok htr
      exact ⟨es, hreach, hlin, (hres hν hc).2 hadm, (hlem hν hc).2 hmod⟩
    · rintro ⟨es, hreach, hlin, hρ, hφ⟩
      obtain ⟨tr, pos, htr, hc⟩ := toSemantics hs hok hreach hlin
      exact ⟨tr, ⟨htr, (hres inj_id hc).1 hρ⟩, (hlem inj_id hc).1 hφ⟩

end Main

end TamarinDyLean
