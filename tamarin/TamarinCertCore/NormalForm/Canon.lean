/-
  Canonical forms.

  The book's states, rule instances and traces hold messages modulo the equations `E`;
  dependency graphs hold the canonical representatives (`cn`, `Cert/AC/Canon.lean`) of
  messages in normal form modulo the axioms of AC and commutative symbols (N1). Given the
  facts `EqFacts` about the equational theory (`Cert/System.lean`), every message over the
  signature has such a form (`nfm`: a normal form that `EqFacts.normalise` gives, then `cn`),
  and it is the same for all messages over the signature of a class (`nfm_eq`). `canon` is
  that form for a class with a member over the signature (`HasBuilt`), and `nfc m` the one of
  the class of `m`; `NFm` says that a message is such a form. `nfVal` is a valuation by
  normal forms.

  For every signature satisfying `RewriteRoots` (`Cert/AC/Rules.lean`): names are in
  normal form (`irrM_fresh`, `irrM_pub`), and subterms of normal forms are normal
  (`IrreducibleMod.sub`). (What holds in the fragment `GraphSig` only, redexes at the root
  (`root_redex`), is in `Cert/NormalForm/Deduce.lean`.)
  `map_instC_of_nfFacts`: facts of normal forms (`NfFacts`, `Cert/Variants.lean`) are, as
  canonical instances, the canonical forms of the rule's facts.
-/
import TamarinCertCore.Variants
import TamarinCertCore.DGraph
import TamarinCertCore.System
import TamarinCertCore.AC.Rules
import TamarinShared.Common

namespace Tamarin.Cert.NormalForm

open Tamarin.Semantics Tamarin.Cert

set_option linter.unusedSectionVars false

variable {FN PN : Type} [PubConst PN] [DecidableEq FN] [DecidableEq PN] {sig : Signature}

/-- In normal form modulo the axioms of the signature. -/
abbrev IrrM (sig : Signature) (m : Msg FN PN) : Prop :=
  IrreducibleMod sig.acEquations sig.rewriteRules m

/-- A canonical normal form over the signature: what the nodes of a dependency graph hold. -/
def NFm (sig : Signature) (m : Msg FN PN) : Prop :=
  m.Built sig ∧ IrrM sig m ∧ cn (sigSyms sig) m = m

/-! ## Normal forms modulo the axioms -/

omit [PubConst PN] in
/-- A subterm of a normal form modulo the axioms is one. -/
theorem _root_.Tamarin.Cert.IrreducibleMod.sub {AC R : List Equation} {u m : Msg FN PN}
    (h : IrreducibleMod AC R m) (hs : Sub u m) : IrreducibleMod AC R u := by
  intro u' he
  obtain ⟨m', hm', hs'⟩ := sub_congr hs he
  exact (h m' hm').sub hs'

theorem irrM_fresh (hB : RewriteRoots sig) (n : FN) : IrrM sig (.fresh n : Msg FN PN) :=
  hB.irreducibleMod_domain (k := .fresh) (by simp) ⟨n, rfl⟩

theorem irrM_pub (hB : RewriteRoots sig) (p : PN) : IrrM sig (.pub p : Msg FN PN) :=
  hB.irreducibleMod_domain (k := .pub) (by simp) ⟨p, rfl⟩

/-! ## The chosen normal form of a message over the signature -/

section

variable (hE : EqFacts FN PN sig)

/-- The canonical normal form of a message over the signature: the canonical representative of
    a normal form modulo the axioms (`EqFacts.normalise`). Other messages are left as they
    are. -/
noncomputable def nfm (m : Msg FN PN) : Msg FN PN :=
  open Classical in
  if h : m.Built sig then
    cn (sigSyms sig) (Classical.choose (hE.normalise ⟨"x", .msg⟩ m h))
  else m

theorem nfm_spec {m : Msg FN PN} (hb : m.Built sig) :
    NFm sig (nfm hE m) ∧ Semantics.EqE sig.equations m (nfm hE m) := by
  have hs := Classical.choose_spec (hE.normalise ⟨"x", .msg⟩ m hb)
  simp only [nfm, hb, ↓reduceDIte]
  exact ⟨⟨hE.cnBuilt _ hs.1, hs.2.2.cn (sigAxioms sig), cn_idem (sigAxioms sig) _⟩,
    .trans hs.2.1 (eqE_cn_sig sig _)⟩

include hE in
/-- Normal forms over the signature that are equal modulo the equations have the same
    canonical representative. -/
theorem cn_eq_of_normal {a b : Msg FN PN} (ha : a.Built sig) (hb : b.Built sig) (hia : IrrM sig a)
    (hib : IrrM sig b) (h : Semantics.EqE sig.equations a b) :
    cn (sigSyms sig) a = cn (sigSyms sig) b :=
  cn_eq_of_eqE (sigAxioms sig) (hE.uniqueNF_eqs a b ha hb hia hib h)

include hE in
/-- Canonical normal forms over the signature that are equal modulo the equations are equal. -/
theorem nfm_unique {a b : Msg FN PN} (ha : NFm sig a) (hb : NFm sig b)
    (h : Semantics.EqE sig.equations a b) : a = b := by
  rw [← ha.2.2, ← hb.2.2]
  exact cn_eq_of_normal hE ha.1 hb.1 ha.2.1 hb.2.1 h

/-- Messages over the signature that are equal modulo the equations have the same form. -/
theorem nfm_eq {a b : Msg FN PN} (ha : a.Built sig) (hb : b.Built sig)
    (h : Semantics.EqE sig.equations a b) : nfm hE a = nfm hE b :=
  nfm_unique hE (nfm_spec hE ha).1 (nfm_spec hE hb).1
    (.trans (.symm (nfm_spec hE ha).2) (.trans h (nfm_spec hE hb).2))

/-! ## The canonical representative of a class -/

/-- The class has a member that is a message over the signature. -/
def HasBuilt (sig : Signature) (c : MsgE FN PN sig.equations) : Prop :=
  ∃ m : Msg FN PN, m.cls sig.equations = c ∧ m.Built sig

/-- The canonical representative of a class modulo `E`: the canonical normal form of its
    members over the signature (some member, if it has none). -/
noncomputable def canon (c : MsgE FN PN sig.equations) : Msg FN PN :=
  open Classical in
  if h : HasBuilt sig c then nfm hE (Classical.choose h) else Classical.choose (Quotient.exists_rep c)

theorem canon_mk {m : Msg FN PN} (hb : m.Built sig) : canon hE (m.cls sig.equations) = nfm hE m := by
  have h : HasBuilt sig (m.cls sig.equations) := ⟨m, rfl, hb⟩
  simp only [canon, h, ↓reduceDIte]
  have hs := Classical.choose_spec h
  exact nfm_eq hE hs.2 hb (Quotient.exact hs.1)

theorem canon_cls (c : MsgE FN PN sig.equations) : (canon hE c).cls sig.equations = c := by
  classical
  by_cases h : HasBuilt sig c
  · simp only [canon, h, ↓reduceDIte]
    have hs := Classical.choose_spec h
    have e : (nfm hE (Classical.choose h)).cls sig.equations = (Classical.choose h).cls sig.equations :=
      Quotient.sound (Semantics.EqE.symm (nfm_spec hE hs.2).2)
    exact e.trans hs.1
  · simp only [canon, h, ↓reduceDIte]
    exact Classical.choose_spec (Quotient.exists_rep c)

theorem canon_nfm {c : MsgE FN PN sig.equations} (h : HasBuilt sig c) : NFm sig (canon hE c) := by
  simp only [canon, h, ↓reduceDIte]
  exact (nfm_spec hE (Classical.choose_spec h).2).1

/-- The class of a canonical normal form over the signature has it as its representative. -/
theorem canon_of_nfm {m : Msg FN PN} (h : NFm sig m) : canon hE (m.cls sig.equations) = m := by
  rw [canon_mk hE h.1]
  exact nfm_unique hE (nfm_spec hE h.1).1 h (.symm (nfm_spec hE h.1).2)

/-- The canonical normal form of the class of a message. -/
noncomputable def nfc (m : Msg FN PN) : Msg FN PN := canon hE (m.cls sig.equations)

theorem nfc_congr {a b : Msg FN PN} (h : Semantics.EqE sig.equations a b) : nfc hE a = nfc hE b :=
  congrArg (canon hE) (Quotient.sound h)

theorem nfc_cls (m : Msg FN PN) : (nfc hE m).cls sig.equations = m.cls sig.equations :=
  canon_cls hE _

theorem nfc_eqE (m : Msg FN PN) : Semantics.EqE sig.equations m (nfc hE m) :=
  Quotient.exact (nfc_cls hE m).symm

theorem nfc_nfm {m : Msg FN PN} (h : HasBuilt sig (m.cls sig.equations)) : NFm sig (nfc hE m) :=
  canon_nfm hE h

theorem nfc_nfm_built {m : Msg FN PN} (h : m.Built sig) : NFm sig (nfc hE m) :=
  canon_nfm hE ⟨m, rfl, h⟩

theorem nfc_of_nfm {m : Msg FN PN} (h : NFm sig m) : nfc hE m = m := canon_of_nfm hE h

/-- A normal form over the signature has its canonical representative as its form. -/
theorem nfc_of_irr {m : Msg FN PN} (hb : m.Built sig) (hi : IrrM sig m) :
    nfc hE m = cn (sigSyms sig) m := by
  rw [nfc_congr hE (eqE_cn_sig sig m)]
  exact nfc_of_nfm hE ⟨hE.cnBuilt _ hb, hi.cn (sigAxioms sig), cn_idem (sigAxioms sig) _⟩

theorem nfc_fresh (hB : RewriteRoots sig) (n : FN) : nfc hE (.fresh n : Msg FN PN) = .fresh n :=
  nfc_of_nfm hE ⟨.fresh n, irrM_fresh hB n, cn_fresh _ _⟩

theorem nfc_pub (hB : RewriteRoots sig) (p : PN) : nfc hE (.pub p : Msg FN PN) = .pub p :=
  nfc_of_nfm hE ⟨.pub p, irrM_pub hB p, cn_pub _ _⟩

include hE in
/-- Fresh names with the same class are the same. -/
theorem fresh_inj_cls (hB : RewriteRoots sig) {n n' : FN}
    (h : Msg.cls sig.equations (Term.fresh n' : Msg FN PN) = Msg.cls sig.equations (Term.fresh n)) :
    n' = n := by
  have := congrArg (canon hE) h
  have e : nfc hE (.fresh n' : Msg FN PN) = nfc hE (.fresh n) := this
  rw [nfc_fresh hE hB, nfc_fresh hE hB] at e
  exact Semantics.Term.fresh.inj e

/-- The canonical representative of a ground fact. -/
noncomputable def canonFact (F : GFact FN PN sig.equations) : SFact FN PN :=
  ⟨F.name, F.persistent, F.args.map (canon hE)⟩

theorem canonFact_cls (F : GFact FN PN sig.equations) : (canonFact hE F).cls sig.equations = F := by
  obtain ⟨n, p, args⟩ := F
  simp only [canonFact, Fact.cls, List.map_map]
  congr 1
  conv => rhs; rw [← List.map_id args]
  exact List.map_congr_left (fun c _ => canon_cls hE c)

/-- Syntactic facts whose arguments are canonical normal forms over the signature are the
    canonical representatives of their classes. -/
theorem canonFact_of_nfm {F : SFact FN PN} (h : ∀ m ∈ F.args, NFm sig m) :
    canonFact hE (F.cls sig.equations) = F := by
  obtain ⟨n, p, args⟩ := F
  simp only [canonFact, Fact.cls, List.map_map]
  congr 1
  conv => rhs; rw [← List.map_id args]
  exact List.map_congr_left (fun m hm => canon_of_nfm hE (h m hm))

/-! ## Protocol rule instances -/

/-- A valuation by normal forms modulo the axioms. -/
noncomputable def nfVal (θ : Semantics.GSubst FN PN) : Semantics.GSubst FN PN := fun x =>
  open Classical in
  if h : InDomain sig x.sort (θ x) then Classical.choose (hE.normalise x (θ x) h) else θ x

theorem nfVal_spec {θ : Semantics.GSubst FN PN} (h : θ.RespectsSorts sig) :
    (nfVal hE θ).RespectsSorts sig ∧ (∀ x, Semantics.EqE sig.equations (θ x) (nfVal hE θ x)) ∧
      ∀ x, IrrM sig (nfVal hE θ x) := by
  have hs : ∀ x, InDomain sig x.sort (nfVal hE θ x) ∧ Semantics.EqE sig.equations (θ x) (nfVal hE θ x) ∧
      IrrM sig (nfVal hE θ x) := by
    intro x
    simp only [nfVal, h x, ↓reduceDIte]
    exact Classical.choose_spec (hE.normalise x (θ x) (h x))
  exact ⟨fun x => (hs x).1, fun x => (hs x).2.1, fun x => (hs x).2.2⟩

/-- The canonical instances of terms that are normal forms of the terms of a rule under `θ`
    are their canonical normal forms. -/
theorem map_cn_of_nfTerms {σ θ : Semantics.GSubst FN PN} :
    ∀ (lv lr : List TheoryTerm), NfTerms sig σ θ lv lr → (∀ t ∈ lr, (t.inst θ).Built sig) →
      lv.map (fun t => cn (sigSyms sig) (t.inst σ)) = lr.map (fun t => nfc hE (t.inst θ))
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => h.elim
  | _ :: _, [], h, _ => h.elim
  | tv :: lv, tr :: lr, h, hb => by
    obtain ⟨⟨h1, h2, h3⟩, hrest⟩ := h
    have hbr := hb tr (List.mem_cons_self ..)
    simp only [List.map_cons]
    rw [map_cn_of_nfTerms lv lr hrest (fun t ht => hb t (List.mem_cons_of_mem _ ht)),
      nfc_congr hE h3, nfc_of_irr hE (h1 hbr) h2]

/-- **Facts of normal forms, as canonical instances, are the canonical forms of the rule's
    facts.** -/
theorem map_instC_of_nfFacts {σ θ : Semantics.GSubst FN PN} :
    ∀ (lv lr : List (Semantics.Fact TheoryTerm)), NfFacts sig σ θ lv lr →
      (∀ f ∈ lr, ∀ t ∈ f.args, (t.inst θ).Built sig) →
      lv.map (Fact.instC (sigSyms sig) σ) =
        lr.map (fun fa => ⟨fa.name, fa.persistent, fa.args.map fun t => nfc hE (t.inst θ)⟩)
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => h.elim
  | _ :: _, [], h, _ => h.elim
  | fv :: lv, fr :: lr, h, hb => by
    obtain ⟨h1, h2, h3, hrest⟩ := h
    simp only [List.map_cons, Semantics.Fact.instC]
    rw [map_instC_of_nfFacts lv lr hrest (fun f hf => hb f (List.mem_cons_of_mem _ hf)), h1, h2,
      map_cn_of_nfTerms hE _ _ h3 (hb fr (List.mem_cons_self ..))]

end

end Tamarin.Cert.NormalForm
