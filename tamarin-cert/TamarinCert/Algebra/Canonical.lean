/-
  Unique normal forms and the existence of normal forms modulo
  the axioms of C and AC symbols, from the canonical presentation that `tamarin-algebra`
  certifies (`TamarinAlgebra.Api.certify_sound`).

  The library's part (`CanonicalPresentation`: terminating, confluent): terms connected by
  reductions in both directions (`Conv`) have a common reduct (`conv_join`), and two normal
  terms with a common reduct are equal modulo `B` (the library's `normal_join_equiv`), so
  normal terms that are connected are equal modulo `B` (`conv_normal`). Every term has a normal form, and
  reductions keep live terms live (`exists_normalForm`, `live_reducesG`,
  `Cert/Algebra/Modulo.lean`).

  The bridge, for a reading of the library's signature under which the rule table is the
  local list of rules (`Exact`) and the local axioms are those of the library
  (`AxiomsExact`): a chain of local rewriting steps, in both directions, and of equalities
  modulo the axioms, between messages of live terms (`RChain` over `Rep`) is a `Conv` of
  the terms (`conv_of_rchain`). Hence two such messages in normal form modulo the axioms are
  equal modulo the axioms (`uniqueNF_of_rchain`), and the message of a live term has a
  normal form modulo the axioms that is the message of a live term (`normalForm_exists`).

  An equality modulo the equations between two messages passes through arbitrary messages:
  with undeclared symbols, wrong arities, other names. `collapse` maps a message to one over
  the signature and the names of two lists, replacing every other name and every
  application of an undeclared symbol by one constant. It is the identity on messages over
  the signature with these names (`collapse_good`), it commutes with instances of sides of
  equations whose symbols are declared (`collapse_inst`), and so it maps an equality modulo
  the equations to a chain between messages of live terms (`rchain_of_eqE`).

  For the encoding of a signature and a rule table that is a local list of rules over
  declared symbols (`Exact`), without natural numbers: `uniqueNF_built` — **two messages over the signature in normal
  form modulo the axioms that are equal modulo the equations are equal modulo the axioms** —
  and `normalise_built` — **every message over the signature has a normal form modulo the
  axioms over the signature**. `uniqueNF_built` is for messages over the signature (`Built`):
  the checker asks it of these only (`EqFacts.uniqueNF`, `Cert/System.lean`): the messages of
  a dependency graph are over the signature (`DGraph.built_of_declared`).

  `sigChecks` (`Cert/Algebra/Query.lean`) is the evaluated form of the checks (
  the library certifies the encoded theory, `symbolChecks`, and the rewrite rules of the
  signature agree with the rules of the encoded theory modulo the axioms, `ruleChecks`, by
  the library's `Api.Theory.rulesAgree`).
  `canon_facts` are the statements, for the rewrite rules of the signature with those of its
  built-in theories (exclusive or, Diffie-Hellman exponentiation, bilinear pairing, AC
  symbols with a unit), for a signature of the algebra side (`SigAlg`, `Cert/AC/Rules.lean`)
  that passes them, with: the canonical representative of a message over the signature is
  one. They are proved for the table that the library reads from the list of these rules,
  which has the reductions and normal forms of the rules of the theory
  (`rules_of_checks`, from `Api.rulesAgree_canonical`). `EqFacts.of_sigAlg` are the facts that the checker's proofs
  use (`EqFacts`), and `holds_of_certS_alg_of_nfHyp` the certificate theorem of the algebra
  side (`sigAlgOk`) for a sound unifier (`holds_of_certS`, `Cert/SourceCert.lean`) from the
  normal-form hypothesis `NormalFormHypMod`; `holds_of_certS_ac_of_nfHyp` is its instance for
  the fragment `sigCertBOk`, whose normal-form theorem discharges the hypothesis (the theorems
  of `Cert/Algebra/Main.lean`).
-/
import TamarinCert.Algebra.Unify
import TamarinCertCore.AC.Rules
import TamarinCertCore.SourceCert

namespace Tamarin.Cert.Algebra

open Tamarin.Semantics Tamarin.Replay.Algebra
open TamarinAlgebra (HasSort EquivB Variable Substitution Subsort SortId)
open TamarinAlgebra.Rewriting (ruleRoot Reduces Normal StepModulo Root)
open TamarinAlgebra.MaudeOperations (CanonicalPresentation)

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

local notation "AStep" => TamarinAlgebra.Rewriting.Step

variable {s : TamarinAlgebra.Signature}

/-! ## The library's part -/

section Library

variable {root : Root s}

/-- Terms connected by reductions, in both directions. -/
inductive Conv (root : Root s) : TamarinAlgebra.Term s → TamarinAlgebra.Term s → Prop
  | red {a b} : Reduces root a b → Conv root a b
  | symm {a b} : Conv root a b → Conv root b a
  | trans {a b c} : Conv root a b → Conv root b c → Conv root a c

/-- Connected terms have a common reduct, for a confluent presentation. -/
theorem conv_join (hc : CanonicalPresentation root) {a b : TamarinAlgebra.Term s} (h : Conv root a b) :
    ∃ w, Reduces root a w ∧ Reduces root b w := by
  induction h with
  | red h => exact ⟨_, h, .basis (.refl _)⟩
  | symm _ ih => obtain ⟨w, h1, h2⟩ := ih; exact ⟨w, h2, h1⟩
  | trans _ _ ih jh =>
    obtain ⟨w1, ha, hb1⟩ := ih
    obtain ⟨w2, hb2, hc2⟩ := jh
    obtain ⟨w, h1, h2⟩ := hc.confluent hb1 hb2
    exact ⟨w, .trans ha h1, .trans hc2 h2⟩

/-- **Connected normal terms are equal modulo `B`.** -/
theorem conv_normal (hc : CanonicalPresentation root) {a b : TamarinAlgebra.Term s}
    (ha : Normal root a) (hb : Normal root b) (h : Conv root a b) : EquivB a b := by
  obtain ⟨w, h1, h2⟩ := conv_join hc h
  exact TamarinAlgebra.Rewriting.normal_join_equiv ha hb h1 h2

end Library

/-! ## The bridge -/

variable {FN PN : Type} [DecidableEq FN] [DecidableEq PN]

section Bridge

variable {n : Names FN PN s} {A : s.Atom → Prop} {S : ACSyms} {AC E : List Equation}
  {R : TamarinAlgebra.Problem s}

/-- The message is that of a live term. -/
def Rep (n : Names FN PN s) (A : s.Atom → Prop) (ρ : Variable → Msg FN PN) (m : Msg FN PN) : Prop :=
  ∃ a : TamarinAlgebra.Term s, Live A a ∧ n.term ρ a = m

/-- A chain of rewriting steps with `E`, in both directions, and of equalities modulo `AC`,
    between messages that satisfy `P`. -/
inductive RChain (E AC : List Equation) (P : Msg FN PN → Prop) : Msg FN PN → Msg FN PN → Prop
  | refl (a) : P a → RChain E AC P a a
  | symm {a b} : RChain E AC P a b → RChain E AC P b a
  | trans {a b c} : RChain E AC P a b → RChain E AC P b c → RChain E AC P a c
  | stepR {a b} : P a → P b → Tamarin.Step E a b → RChain E AC P a b
  | eqAC {a b} : P a → P b → Semantics.EqE AC a b → RChain E AC P a b

theorem RChain.ends {P : Msg FN PN → Prop} {a b : Msg FN PN} (h : RChain E AC P a b) : P a ∧ P b := by
  induction h with
  | refl _ h => exact ⟨h, h⟩
  | symm _ ih => exact ⟨ih.2, ih.1⟩
  | trans _ _ ih jh => exact ⟨ih.1, jh.2⟩
  | stepR ha hb _ => exact ⟨ha, hb⟩
  | eqAC ha hb _ => exact ⟨ha, hb⟩

variable (hsym : SymbolsInjective n.toSymbols) (hat : AtomsInjective n A)
  (hx : AxiomsExact n.toSymbols S AC) (hex : Exact n.toSymbols E R)
  (hbound : TamarinAlgebra.ReferenceReduction.Bound R)
  (hlive : ∀ a : TamarinAlgebra.Term s, Live A a → HasSort a .msg)
include hsym hat hx hex hbound hlive

/-- **A chain between messages of live terms connects the terms.** -/
theorem conv_of_rchain (ρ : Variable → Msg FN PN) {a b : Msg FN PN}
    (h : RChain E AC (Rep n A ρ) a b) :
    ∀ ta, Live A ta → n.term ρ ta = a → ∀ tb, Live A tb → n.term ρ tb = b →
      Conv (ruleRoot R) ta tb := by
  induction h with
  | refl a _ =>
    intro ta hta ea tb htb eb
    obtain rfl := term_injective hsym hat ρ hta htb (ea.trans eb.symm)
    exact .red (.basis (.refl _))
  | symm _ ih => exact fun ta hta ea tb htb eb => .symm (ih tb htb eb ta hta ea)
  | trans h1 _ ih jh =>
    intro ta hta ea tb htb eb
    obtain ⟨tm, hm, em⟩ := h1.ends.2
    exact .trans (ih ta hta ea tm hm em) (jh tm hm em tb htb eb)
  | stepR _ _ hs =>
    intro ta hta ea tb htb eb
    obtain ⟨a', hstep, hl', hm'⟩ := step_lift hsym hat hex hbound hlive ρ hs ta hta ea
    obtain rfl := term_injective hsym hat ρ hl' htb (hm'.trans eb.symm)
    exact .red (.step (stepModulo_of_step hstep))
  | eqAC _ _ he =>
    intro ta hta ea tb htb eb
    obtain ⟨b', hb', hbm, hB⟩ := (eqE_lift hsym hat hx ρ he).1 ta hta ea
    obtain rfl := term_injective hsym hat ρ hb' htb (hbm.trans eb.symm)
    exact .red (.basis hB)

/-- **Two messages of live terms in normal form modulo the axioms that a chain connects are
    equal modulo the axioms.** -/
theorem uniqueNF_of_rchain (hc : CanonicalPresentation (ruleRoot R)) (ρ : Variable → Msg FN PN)
    {a b : Msg FN PN} (ha : IrreducibleMod AC E a) (hb : IrreducibleMod AC E b)
    (h : RChain E AC (Rep n A ρ) a b) : Semantics.EqE AC a b := by
  obtain ⟨⟨ta, hta, rfl⟩, ⟨tb, htb, rfl⟩⟩ := h.ends
  have hconv := conv_of_rchain hsym hat hx hex hbound hlive ρ h ta hta rfl tb htb rfl
  exact equivB_lower hx ρ (conv_normal hc (normal_of_irreducibleMod hx hex.sound ρ ha)
    (normal_of_irreducibleMod hx hex.sound ρ hb) hconv)

/-- **The message of a live term has a normal form modulo the axioms that is the message of a
    live term.** -/
theorem normalForm_exists (hc : CanonicalPresentation (ruleRoot R)) (ρ : Variable → Msg FN PN)
    {a : TamarinAlgebra.Term s} (ha : Live A a) :
    ∃ w, Live A w ∧ Semantics.EqE (E ++ AC) (n.term ρ a) (n.term ρ w) ∧
      IrreducibleMod AC E (n.term ρ w) := by
  obtain ⟨w, hred, hn, -⟩ := exists_normalForm hc a
  have hw := live_reducesG hex hbound hred ha
  exact ⟨w, hw, eqE_of_reducesMod hx hex.sound ρ hred,
    irreducibleMod_of_normal hsym hat hx ρ hex hbound hlive hw hn⟩

end Bridge

/-! ## Messages over the signature with listed names -/

section Collapse

variable (sig : Signature) (L : List FN) (P : List PN) (p0 : PN)

mutual
/-- The message with every name outside the lists and every application of an undeclared
    symbol replaced by the constant `p0`. -/
def collapse : Msg FN PN → Msg FN PN
  | .fresh k => if k ∈ L then .fresh k else .pub p0
  | .pub p => if p ∈ P then .pub p else .pub p0
  | .var x => nomatch x
  | .app f args => if sig.hasSym f args.length then .app f (collapseList args) else .pub p0
def collapseList : List (Msg FN PN) → List (Msg FN PN)
  | [] => []
  | a :: l => collapse a :: collapseList l
end

theorem collapseList_eq : ∀ l : List (Msg FN PN), collapseList sig L P p0 l = l.map (collapse sig L P p0)
  | [] => rfl
  | a :: l => by simp [collapseList, collapseList_eq l]

theorem collapse_app (f : FunctionSymbolName) (args : List (Msg FN PN)) :
    collapse sig L P p0 (.app f args) =
      if sig.hasSym f args.length then .app f (args.map (collapse sig L P p0)) else .pub p0 := by
  rw [collapse, collapseList_eq]

/-- A message over the signature with fresh names in `L` and public names in `P`. -/
def Good (m : Msg FN PN) : Prop :=
  m.Built sig ∧ (∀ k ∈ msgFresh m, k ∈ L) ∧ (∀ p ∈ msgPub m, p ∈ P)

variable {sig L P p0}

theorem mem_msgFreshs_inv {k : FN} : ∀ {args : List (Msg FN PN)}, k ∈ msgFreshs args →
    ∃ a ∈ args, k ∈ msgFresh a
  | [], h => by simp [msgFreshs] at h
  | b :: l, h => by
    simp only [msgFreshs, List.mem_append] at h
    rcases h with h | h
    · exact ⟨b, by simp, h⟩
    · obtain ⟨a, ha, hk⟩ := mem_msgFreshs_inv h
      exact ⟨a, by simp [ha], hk⟩

theorem mem_msgPubs_inv {p : PN} : ∀ {args : List (Msg FN PN)}, p ∈ msgPubs args →
    ∃ a ∈ args, p ∈ msgPub a
  | [], h => by simp [msgPubs] at h
  | b :: l, h => by
    simp only [msgPubs, List.mem_append] at h
    rcases h with h | h
    · exact ⟨b, by simp, h⟩
    · obtain ⟨a, ha, hk⟩ := mem_msgPubs_inv h
      exact ⟨a, by simp [ha], hk⟩

theorem good_app {f : FunctionSymbolName} {args : List (Msg FN PN)}
    (hf : sig.hasSym f args.length = true) (h : ∀ a ∈ args, Good sig L P a) :
    Good sig L P (.app f args) := by
  refine ⟨.app f args hf (fun a ha => (h a ha).1), fun k hk => ?_, fun p hp => ?_⟩
  · simp only [msgFresh] at hk
    obtain ⟨a, ha, hk⟩ := mem_msgFreshs_inv hk
    exact (h a ha).2.1 k hk
  · simp only [msgPub] at hp
    obtain ⟨a, ha, hp⟩ := mem_msgPubs_inv hp
    exact (h a ha).2.2 p hp

theorem good_pub {p : PN} (hp : p ∈ P) : Good sig L P (.pub p : Msg FN PN) :=
  ⟨.pub p, fun k hk => by simp [msgFresh] at hk, fun q hq => by
    simp only [msgPub, List.mem_singleton] at hq; exact hq ▸ hp⟩

theorem collapse_good (hp0 : p0 ∈ P) : ∀ m : Msg FN PN, Good sig L P (collapse sig L P p0 m) := by
  intro m
  induction m using Semantics.Msg.ind with
  | hpub p =>
    rw [collapse]
    split
    · exact good_pub ‹_›
    · exact good_pub hp0
  | hfresh k =>
    rw [collapse]
    split
    · exact ⟨.fresh k, fun k' hk => by
        simp only [msgFresh, List.mem_singleton] at hk; exact hk ▸ ‹_›, fun q hq => by
        simp [msgPub] at hq⟩
    · exact good_pub hp0
  | happ f args ih =>
    rw [collapse_app]
    split
    · rename_i hf
      refine good_app (by simpa using hf) ?_
      intro a ha
      obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha
      exact ih b hb
    · exact good_pub hp0

/-- A message over the signature with listed names is not changed. -/
theorem collapse_id (hnat : sig.nat = false) : ∀ m : Msg FN PN, Good sig L P m →
    collapse sig L P p0 m = m := by
  intro m
  induction m using Semantics.Msg.ind with
  | hpub p =>
    intro h
    rw [collapse, ite_eq_left (h.2.2 p (by simp [msgPub]))]
  | hfresh k =>
    intro h
    rw [collapse, ite_eq_left (h.2.1 k (by simp [msgFresh]))]
  | happ f args ih =>
    intro h
    have hb : sig.hasSym f args.length = true ∧ ∀ a ∈ args, Msg.Built sig a := by
      rcases h.1 with _ | _ | ⟨_, _, hf, ha⟩ | ⟨_, hn, _⟩
      · exact ⟨hf, ha⟩
      · rw [hnat] at hn; cases hn
    rw [collapse_app, ite_eq_left hb.1]
    congr 1
    refine (List.map_congr_left fun a ha => ?_).trans (List.map_id _)
    · exact ih a ha ⟨hb.2 a ha, fun k hk => h.2.1 k (by simpa [msgFresh] using mem_msgFreshs ha hk),
        fun p hp => h.2.2 p (by simpa [msgPub] using mem_msgPubs ha hp)⟩

/-- Collapsing commutes with instances of a side of an equation whose symbols are declared. -/
theorem collapse_inst (θ : Nat → Msg FN PN) : ∀ t : EquationTerm, EquationTerm.declaredB sig t = true →
    collapse sig L P p0 (t.inst θ) = t.inst (fun i => collapse sig L P p0 (θ i)) := by
  intro t
  induction t using EquationTerm.ind with
  | hvar i => intro _; rfl
  | happ f ps ih =>
    intro hd
    simp only [EquationTerm.declaredB, Bool.and_eq_true] at hd
    rw [EquationTerm.inst_app, EquationTerm.inst_app, collapse_app, List.length_map, ite_eq_left hd.1,
      List.map_map]
    congr 1
    refine List.map_congr_left fun p hp => ?_
    exact ih p hp ((Tamarin.Cert.declaredListB_iff sig ps).1 hd.2 p hp)

variable {E AC : List Equation}

theorem RChain.mono {P Q : Msg FN PN → Prop} (hPQ : ∀ m, P m → Q m) {a b : Msg FN PN}
    (h : RChain E AC P a b) : RChain E AC Q a b := by
  induction h with
  | refl a h => exact .refl a (hPQ a h)
  | symm _ ih => exact .symm ih
  | trans _ _ ih jh => exact .trans ih jh
  | stepR ha hb hs => exact .stepR (hPQ _ ha) (hPQ _ hb) hs
  | eqAC ha hb he => exact .eqAC (hPQ _ ha) (hPQ _ hb) he

theorem RChain.cong {f : FunctionSymbolName} {pre post : List (Msg FN PN)}
    (hf : sig.hasSym f (pre.length + (post.length + 1)) = true)
    (hpre : ∀ x ∈ pre, Good sig L P x) (hpost : ∀ x ∈ post, Good sig L P x) {a b : Msg FN PN}
    (h : RChain E AC (Good sig L P) a b) :
    RChain E AC (Good sig L P) (.app f (pre ++ a :: post)) (.app f (pre ++ b :: post)) := by
  have hg : ∀ x, Good sig L P x → Good sig L P (.app f (pre ++ x :: post)) := by
    intro x hx
    refine good_app (by simpa using hf) ?_
    intro y hy
    simp only [List.mem_append, List.mem_cons] at hy
    rcases hy with hy | rfl | hy
    · exact hpre y hy
    · exact hx
    · exact hpost y hy
  induction h with
  | refl a h => exact .refl _ (hg a h)
  | symm _ ih => exact .symm ih
  | trans _ _ ih jh => exact .trans ih jh
  | stepR ha hb hs => exact .stepR (hg _ ha) (hg _ hb) (.arg f pre post hs)
  | eqAC ha hb he => exact .eqAC (hg _ ha) (hg _ hb) (.cong f pre post he)

/-- **An equality modulo the equations gives a chain between the collapsed messages.** -/
theorem rchain_of_eqE (hp0 : p0 ∈ P)
    (hE : ∀ e ∈ E, EquationTerm.declaredB sig e.lhs = true ∧ EquationTerm.declaredB sig e.rhs = true)
    (hAC : ∀ e ∈ AC, EquationTerm.declaredB sig e.lhs = true ∧ EquationTerm.declaredB sig e.rhs = true)
    {a b : Msg FN PN} (h : Semantics.EqE (E ++ AC) a b) :
    RChain E AC (Good sig L P) (collapse sig L P p0 a) (collapse sig L P p0 b) := by
  induction h with
  | refl t => exact .refl _ (collapse_good hp0 t)
  | symm _ ih => exact .symm ih
  | trans _ _ ih jh => exact .trans ih jh
  | cong f pre post _ ih =>
    rw [collapse_app, collapse_app]
    simp only [List.length_append, List.length_cons, List.map_append, List.map_cons]
    split
    · rename_i hf
      refine RChain.cong (by simpa using hf) ?_ ?_ ih
      · intro x hx
        obtain ⟨y, _, rfl⟩ := List.mem_map.1 hx
        exact collapse_good hp0 y
      · intro x hx
        obtain ⟨y, _, rfl⟩ := List.mem_map.1 hx
        exact collapse_good hp0 y
    · exact .refl _ (good_pub hp0)
  | @inst e he θ =>
    rcases List.mem_append.1 he with he | he
    · rw [collapse_inst θ _ (hE e he).1, collapse_inst θ _ (hE e he).2]
      have h1 := collapse_good (sig := sig) (L := L) hp0 (e.lhs.inst θ)
      have h2 := collapse_good (sig := sig) (L := L) hp0 (e.rhs.inst θ)
      rw [collapse_inst θ _ (hE e he).1] at h1
      rw [collapse_inst θ _ (hE e he).2] at h2
      exact .stepR h1 h2 (.root he _)
    · rw [collapse_inst θ _ (hAC e he).1, collapse_inst θ _ (hAC e he).2]
      have h1 := collapse_good (sig := sig) (L := L) hp0 (e.lhs.inst θ)
      have h2 := collapse_good (sig := sig) (L := L) hp0 (e.rhs.inst θ)
      rw [collapse_inst θ _ (hAC e he).1] at h1
      rw [collapse_inst θ _ (hAC e he).2] at h2
      exact .eqAC h1 h2 (.inst he _)

end Collapse

/-! ## The encoding of a signature -/

section Encoded

variable {e : Encoding} {T : TamarinAlgebra.Api.Theory} {sig : Signature} {S : ACSyms}
  {AC E : List Equation} {R : TamarinAlgebra.Problem T.Sig}

/-- The encoded commutative and AC symbols are declared as binary symbols. -/
theorem SymOk.hasSym2 (ok : SymOk e T sig S) :
    ∀ g, g ∈ S.ac ∨ g ∈ S.c → sig.hasSym g 2 = true := by
    rintro g (hg | hg)
    · obtain ⟨d, hd, rfl⟩ := ok.isAC g hg
      exact (ok.ac d hd).2
    · obtain ⟨d, hd, rfl⟩ := ok.isC g hg
      exact (ok.comm d hd).2

/-- The axioms of the encoded commutative and AC symbols are between declared terms. -/
theorem SymOk.axioms_declared (ok : SymOk e T sig S) (hax : ACAxioms S AC) :
    ∀ r ∈ AC, EquationTerm.declaredB sig r.lhs = true ∧ EquationTerm.declaredB sig r.rhs = true := by
  have h2 := ok.hasSym2
  intro r hr
  rcases hax.sound r hr with ⟨f, i, j, hf, rfl⟩ | ⟨f, i, j, k, hf, rfl⟩
  · have := h2 f (hf.elim .inl .inr)
    simp [commEq, EquationTerm.declaredB, EquationTerm.declaredListB, this]
  · have := h2 f (.inl hf)
    simp [assocEq, EquationTerm.declaredB, EquationTerm.declaredListB, this]

variable (ok : SymOk e T sig S) (hax : ACAxioms S AC) (hex : Exact (e.symbols T) E R)
  (hbound : TamarinAlgebra.ReferenceReduction.Bound R) (hc : CanonicalPresentation (ruleRoot R))
  (hnat : sig.nat = false)
include ok hax hex hbound hc hnat

/-- **Two messages over the signature in normal form modulo the axioms that are equal modulo
    the equations are equal modulo the axioms.** -/
theorem uniqueNF_built (k0 : FN) (p0 : PN)
    (hE : ∀ r ∈ E, EquationTerm.declaredB sig r.lhs = true ∧ EquationTerm.declaredB sig r.rhs = true)
    {a b : Msg FN PN} (ha : a.Built sig) (hb : b.Built sig)
    (hna : IrreducibleMod AC E a) (hnb : IrreducibleMod AC E b)
    (h : Semantics.EqE (E ++ AC) a b) : Semantics.EqE AC a b := by
  let L := msgFresh a ++ msgFresh b
  let P := p0 :: (msgPub a ++ msgPub b)
  have hp0 : p0 ∈ P := List.mem_cons_self
  have hga : Good sig L P a := ⟨ha, fun k hk => List.mem_append_left _ hk,
    fun p hp => List.mem_cons_of_mem _ (List.mem_append_left _ hp)⟩
  have hgb : Good sig L P b := ⟨hb, fun k hk => List.mem_append_right _ hk,
    fun p hp => List.mem_cons_of_mem _ (List.mem_append_right _ hp)⟩
  have hch := rchain_of_eqE (sig := sig) (L := L) (P := P) hp0 hE (ok.axioms_declared hax) h
  rw [collapse_id hnat a hga, collapse_id hnat b hgb] at hch
  let ρ : Variable → Msg FN PN := fun _ => .pub p0
  have hrep : ∀ m, Good sig L P m → Rep (names e T (atomMsg L k0 P p0)) (liveAtom L P) ρ m := by
    intro m hm
    obtain ⟨t, hl, ht, -⟩ := ok.rep_built hnat L k0 P p0 m hm.1 hm.2.1 hm.2.2
    exact ⟨t, hl, ht ρ⟩
  exact uniqueNF_of_rchain ok.symbolsInjective (atomsInjective e T L k0 P p0) (ok.axiomsExact hax)
    hex hbound (ok.live_msg (liveAtom_sort L P)) hc ρ hna hnb (hch.mono hrep)

/-- **Every message over the signature has a normal form modulo the axioms over the
    signature.** -/
theorem normalise_built (k0 : FN) (p0 : PN) {m : Msg FN PN} (hm : m.Built sig) :
    ∃ m' : Msg FN PN, m'.Built sig ∧ Semantics.EqE (E ++ AC) m m' ∧ IrreducibleMod AC E m' := by
  let L := msgFresh m
  let P := msgPub m
  let ρ : Variable → Msg FN PN := fun _ => .pub p0
  obtain ⟨t, hl, ht, -⟩ := ok.rep_built hnat L k0 P p0 m hm (fun _ h => h) (fun _ h => h)
  obtain ⟨w, -, heq, hn⟩ := normalForm_exists ok.symbolsInjective (atomsInjective e T L k0 P p0)
    (ok.axiomsExact hax) hex hbound (ok.live_msg (liveAtom_sort L P)) hc ρ hl
  rw [ht ρ] at heq
  exact ⟨_, term_built (ok.typed L k0 P p0) (fun _ => .pub p0) w, heq, hn⟩

end Encoded

/-! ## The check -/

/-- **The facts about the equational theory, for a signature of the algebra side
    (`SigAlg`, `Cert/AC/Rules.lean`) that passes the checks**: unique normal forms modulo the
    axioms for messages over the signature, and normal forms modulo the axioms that keep the
    sort. The rewrite rules are those of the signature with those of its built-in theories
    (exclusive or, Diffie-Hellman exponentiation, bilinear pairing) and of its AC symbols
    with a unit. -/
theorem canon_facts [PubConst PN] {sig : Signature} {budget : Nat} (hsig : SigAlg sig)
    (hchk : sigChecks sig budget = true) (k0 : FN) (p0 : PN) :
    (∀ a b : Msg FN PN, a.Built sig → b.Built sig →
      IrreducibleMod sig.acEquations sig.rewriteRules a →
      IrreducibleMod sig.acEquations sig.rewriteRules b →
      Semantics.EqE sig.equations a b → Semantics.EqE sig.acEquations a b) ∧
    (∀ (k : MSort) (m : Msg FN PN), InDomain sig k m →
      ∃ m' : Msg FN PN, InDomain sig k m' ∧ Semantics.EqE sig.equations m m' ∧
        IrreducibleMod sig.acEquations sig.rewriteRules m') ∧
    (∀ m : Msg FN PN, m.Built sig → (cn (sigSyms sig) m).Built sig) := by
  simp only [sigChecks] at hchk
  split at hchk
  · cases hchk
  rename_i T hT
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨⟨hcert, hsym⟩, hrules⟩ := hchk
  obtain ⟨R, P, hR, hex, hb, hcp, -, hdecl⟩ := rules_of_checks hcert hrules
  have ok := symOk_of_checks hsym
  have hax := sigAxioms sig
  refine ⟨fun a b ha hb' hna hnb h =>
    uniqueNF_built ok hax hex hb hcp hsig.nat k0 p0 hdecl ha hb' hna hnb
      (Signature.eqE_iff_completed.1 h), ?_,
    fun m hm => (built_of_eqE (sig := sig) hax (eqE_cn hax m)).1 hm⟩
  intro k m hm
  by_cases hk : k = .msg
  · subst hk
    obtain ⟨m', hb', he, hn⟩ := normalise_built ok hax hex hb hcp hsig.nat k0 p0 hm
    exact ⟨m', hb', Signature.eqE_iff_completed.2 he, hn⟩
  · exact ⟨m, hm, .refl _, hsig.irreducibleMod_domain hk hm⟩

/-- **The facts about the equational theory that the checker's proofs use** (`EqFacts`,
    `Cert/System.lean`), for a signature of the algebra side that passes the checks, if there
    is a fresh value (the encoding's numbering of names has a default). -/
theorem EqFacts.of_sigAlg [PubConst PN] [Nonempty FN] {sig : Signature} {budget : Nat}
    (hsig : SigAlg sig) (hchk : sigChecks sig budget = true) : EqFacts FN PN sig :=
  have h := canon_facts hsig hchk (Classical.choice ‹Nonempty FN›) ((PubConst.const : String → PN) "")
  { uniqueNF := fun a b ha hb hia hib hab => h.1 a b ha hb hia hib (Signature.eqE_iff_completed.2 hab)
    normalise := fun x m hm => h.2.1 x.sort m hm
    instNormal := hsig.instNormal
    declaredBuilt := fun θ hθ => declared_inst_built hsig.nat hθ
    cnBuilt := h.2.2 }

/-- The AC and commutative symbols of a signature that passes the checks are binary symbols of
    it. -/
theorem hasSym2_of_sigChecks {sig : Signature} {budget : Nat}
    (hchk : sigChecks sig budget = true) :
    ∀ g, g ∈ (sigSyms sig).ac ∨ g ∈ (sigSyms sig).c → sig.hasSym g 2 = true := by
  simp only [sigChecks] at hchk
  split at hchk
  · cases hchk
  rename_i T hT
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  exact (symOk_of_checks hchk.1.2).hasSym2

/-- Without fresh values no valuation respects sorts, and every all-traces lemma holds. -/
theorem holds_of_not_nonempty [PubConst PN] {T : Theory} {L : Lemma}
    (hL : L.traceQuantifier = .allTraces) (hne : ¬ Nonempty FN) : Holds FN PN T L := by
  unfold Holds
  simp only [hL]
  intro tr _ θ hθ
  obtain ⟨k, -⟩ := hθ ⟨"", .fresh⟩
  exact absurd ⟨k⟩ hne

/-- **A certificate checked with a sound unifier proves the lemma**, for a theory whose
    signature is one of the algebra side (`sigAlgOk`: exclusive or, Diffie-Hellman, bilinear
    pairing and AC symbols with a unit are inside) and passes the checks, given the normal-form
    hypothesis `hNF` for a deduction `ND` of the attacker (`NDSpec`: its rules and normal-form
    conditions), which this theorem does not tie to a fragment. `sextra` are the valid formulas
    of the sources' derivations (`checkS`, `Cert/SourceCert.lean`), `extra` those of the
    lemma's initial system. Without fresh values no valuation respects sorts, and the lemma
    holds for that reason. Omitting `ND` in a statement of it gives `NDSpec.std`. -/
theorem holds_of_certS_alg_of_nfHyp [PubConst PN] {ND : NDSpec} {U : Unifier} {T : Theory}
    {V : List Semantics.Rule} {L : Lemma} {n : Nat} {g : GF} {sextra extra : List GF} {budget : Nat}
    (hL : L.traceQuantifier = .allTraces) (hsig : sigAlgOk T.sig = true)
    (hchk : sigChecks T.sig budget = true)
    (hNF : NormalFormHypMod FN PN T V (.not L.formula) ND)
    (hU : U.Sound FN PN T.sig)
    (hconv : convert n true L.formula = some g)
    (hsextra : ∀ e ∈ sextra, ValidMod FN PN (T.withRules V) e ND)
    (hextra : ∀ e ∈ extra, ValidMod FN PN (T.withRules V) e ND)
    (srcs : List SrcCert) (t : Cert)
    (hcheck : checkS U (T.withRules V) sextra srcs t (.ofGFs (g :: extra)) ND = true) :
    Holds FN PN T L := by
  by_cases hne : Nonempty FN
  · exact holds_of_certS hL hNF (EqFacts.of_sigAlg (sigAlg_of_ok hsig) hchk) hU hconv
      hsextra hextra srcs t hcheck
  · exact holds_of_not_nonempty hL hne

/-- `holds_of_certS_alg_of_nfHyp` for a signature in the fragment with C and AC symbols
    (`sigCertBOk`), which is inside the algebra side (`sigAlgOk_of_sigCertBOk`).
    Uses the default deduction rules (`NDSpec.std`). -/
theorem holds_of_certS_ac_of_nfHyp [PubConst PN] {U : Unifier} {T : Theory}
    {V : List Semantics.Rule} {L : Lemma} {n : Nat} {g : GF} {sextra extra : List GF} {budget : Nat}
    (hL : L.traceQuantifier = .allTraces) (hsig : sigCertBOk T.sig = true)
    (hchk : sigChecks T.sig budget = true)
    (hNF : NormalFormHypMod FN PN T V (.not L.formula))
    (hU : U.Sound FN PN T.sig)
    (hconv : convert n true L.formula = some g)
    (hsextra : ∀ e ∈ sextra, ValidMod FN PN (T.withRules V) e)
    (hextra : ∀ e ∈ extra, ValidMod FN PN (T.withRules V) e)
    (srcs : List SrcCert) (t : Cert)
    (hcheck : checkS U (T.withRules V) sextra srcs t (.ofGFs (g :: extra)) = true) :
    Holds FN PN T L :=
  holds_of_certS_alg_of_nfHyp hL (sigAlgOk_of_sigCertBOk hsig) hchk hNF hU hconv hsextra hextra
    srcs t hcheck

end Tamarin.Cert.Algebra
