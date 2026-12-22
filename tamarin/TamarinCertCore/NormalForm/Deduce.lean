import Lean
/-
  Normal message deduction ([CSF] Appendix C, Lemmas 19–21; [Meier] ch. 8), the definitions.

  The book's attacker knows the closure of the messages sent (`Out`), the fresh names it
  generated and the public names under the public function symbols, modulo the equations
  (`BK`); the class of each such message has a member over the signature (`bk_built`).
  Tamarin's attacker derives `KD` facts from messages sent, by destruction rules, and `KU`
  facts by construction rules, from public and fresh names, and by coercing `KD` facts (the
  rules of `ndRules`); `Cert/NormalForm/Realize.lean` builds these derivations as nodes of a
  graph.

  This file has what both need of the signature: the side conditions `pairingOk` (`KD` of a
  pair splits by `d_0_fst` and `d_0_snd`) and `groundRhsOk` (a ground right-hand side has only
  public symbols, and is constructed), the valuation `xval` of the variables `x.k` of the
  destruction rules, positions in a left-hand side (`exists_pos`, `atPos_sub`), the
  destruction rules at a level of the walk down a left-hand side (`destrRulesAt_cons`), and
  terms that apply none of a list of symbols (`TAvoid`): `cn` commutes with their instances
  (`cn_inst_tavoid`), and the terms of the stated equations are such terms for the AC and
  commutative symbols (`toTerm_tavoid`). In the fragment `GraphSig`, an application of normal
  forms that is not normal is, modulo the axioms, an instance of the left-hand side of a
  stated equation at its root (`root_redex`), and `cn` commutes with the instances of the
  equations' sides, which apply no AC symbol (`cn_inst_avoid`).
-/
import TamarinCertCore.NormalForm.Canon

namespace Tamarin.Cert.NormalForm

open Tamarin.Semantics Tamarin.Cert

set_option linter.unusedSimpArgs false

variable {FN PN : Type} [PubConst PN] [DecidableEq FN] [DecidableEq PN]

/-! ## Patterns without AC and commutative symbols, and redexes at the root -/

section

set_option linter.unusedSectionVars false

variable {sig : Signature}

omit [PubConst PN] in
theorem avoidsSymsList_iff (N : List FunctionSymbolName) : ∀ ps : List EquationTerm,
    avoidsSymsList N ps = true ↔ ∀ p ∈ ps, avoidsSyms N p = true
  | [] => by simp [avoidsSymsList]
  | p :: ps => by simp [avoidsSymsList, avoidsSymsList_iff N ps]

omit [PubConst PN] in
/-- `cn` commutes with the instances of a pattern that applies no AC or commutative symbol. -/
theorem cn_inst_avoid (S : ACSyms) (s : Nat → Msg FN PN) : ∀ p : EquationTerm,
    avoidsSyms (S.ac ++ S.c) p = true → cn S (p.inst s) = p.inst (fun n => cn S (s n)) := by
  intro p
  induction p using EquationTerm.ind with
  | hvar n => intro _; simp only [EquationTerm.inst_var]
  | happ f ps ih =>
    intro h
    simp only [avoidsSyms, Bool.and_eq_true, Bool.not_eq_true'] at h
    have hn : f ∉ S.ac ++ S.c := fun hm => by
      rw [List.contains_iff_mem.2 hm] at h; cases h.1
    have hps := (avoidsSymsList_iff _ ps).1 h.2
    simp only [EquationTerm.inst_app]
    rw [cn_app_free (fun h1 => hn (List.mem_append_left _ h1))
      (fun h2 => hn (List.mem_append_right _ h2)), List.map_map]
    congr 1
    exact List.map_congr_left (fun p hp => ih p hp (hps p hp))

omit [PubConst PN] in
/-- A ground instance of a pattern without AC and commutative symbols is alone in its class
    modulo the axioms. -/
theorem eqE_avoid_ground {S : ACSyms} {AC : List Equation} (hax : ACAxioms S AC)
    (s : Nat → Msg FN PN) : ∀ p : EquationTerm, avoidsSyms (S.ac ++ S.c) p = true → p.vars = [] →
      ∀ m' : Msg FN PN, Semantics.EqE AC (p.inst s) m' → m' = p.inst s := by
  intro p
  induction p using EquationTerm.ind with
  | hvar n => intro _ h; simp [Term.vars_var] at h
  | happ f ps ih =>
    intro h hv m' he
    simp only [avoidsSyms, Bool.and_eq_true, Bool.not_eq_true'] at h
    have hn : f ∉ S.ac ++ S.c := fun hm => by
      rw [List.contains_iff_mem.2 hm] at h; cases h.1
    have hps := (avoidsSymsList_iff _ ps).1 h.2
    simp only [Term.vars_app, List.flatMap_eq_nil_iff] at hv
    simp only [EquationTerm.inst_app] at he ⊢
    obtain ⟨args', rfl, hargs⟩ := eqE_app_free hax (fun h1 => hn (List.mem_append_left _ h1))
      (fun h2 => hn (List.mem_append_right _ h2)) he
    congr 1
    have hlen : args'.length = ps.length := by
      have := congrArg List.length hargs; simpa using this
    apply List.ext_getElem (by simpa using hlen)
    intro i h1 h2
    have hi : i < ps.length := by simpa using h2
    have hc : cn S args'[i] = cn S (ps[i].inst s) := by
      have := congrArg (fun l => l[i]?) hargs
      simpa [List.getElem?_map, List.getElem?_eq_getElem h1, List.getElem?_eq_getElem hi] using this
    simp only [List.getElem_map]
    exact ih ps[i] (List.getElem_mem hi) (hps _ (List.getElem_mem hi)) (hv _ (List.getElem_mem hi))
      _ ((cn_eq_iff hax).1 hc.symm)

omit [PubConst PN] in
/-- **A redex at the root.** An application of normal forms modulo the axioms that is not one
    is, modulo the axioms, an instance of the left-hand side of a stated equation: its symbol
    has no axioms, and the arguments are those of the instance modulo the axioms. -/
theorem root_redex (hB : GraphSig sig) {f : FunctionSymbolName} {args : List (Msg FN PN)}
    (hargs : ∀ a ∈ args, IrrM sig a) (h : ¬ IrrM sig (.app f args)) :
    ∃ e ∈ sig.rules, ∃ (ps : List EquationTerm) (s : Nat → Msg FN PN), e.lhs = .app f ps ∧
      f ∉ (sigSyms sig).ac ∧ f ∉ (sigSyms sig).c ∧
      (ps.map (fun p => p.inst s)).map (cn (sigSyms sig)) = args.map (cn (sigSyms sig)) := by
  classical
  simp only [IrrM, IrreducibleMod, Classical.not_forall] at h
  obtain ⟨m', he, hred⟩ := h
  simp only [Irreducible, Classical.not_forall, Classical.not_not] at hred
  obtain ⟨u, hstep⟩ := hred
  obtain ⟨v, hv, e, her, θ, hve⟩ := redex_of_step hstep
  obtain ⟨g, ps, hl, hg1, hg2, _⟩ := hB.roots e her
  have her' : e ∈ sig.rules := hB.rewrite_sub her
  have hvs : Sub v m' := by
    rcases hv with rfl | hv
    · exact .refl _
    · exact sub_of_subSynt hv
  rw [hve, hl, EquationTerm.inst_app] at hvs
  obtain ⟨vs0, hs0, he0⟩ := (free_sub_of_eqE (sigAxioms sig) he g hg1 hg2).1 _ hvs
  rcases sub_app_iff.1 hs0 with heq | ⟨a, ha, hsa⟩
  · simp only [Semantics.Term.app.injEq] at heq
    obtain ⟨rfl, rfl⟩ := heq
    obtain ⟨args', hm, hcn⟩ := eqE_app_free (sigAxioms sig) hg1 hg2 he0
    simp only [Semantics.Term.app.injEq, true_and] at hm
    exact ⟨e, her', ps, θ, hl, hg1, hg2, by rw [hm]; exact hcn⟩
  · exfalso
    have hirr : IrrM sig (Semantics.Term.app g vs0 : Msg FN PN) := (hargs a ha).sub hsa
    have := hirr _ he0
    refine this (e.rhs.inst θ) ?_
    have := Tamarin.Step.root (FN := FN) (PN := PN) her θ
    rwa [hl, EquationTerm.inst_app] at this

end

/-! ## Side conditions on the signature -/

def isFstRule : Equation → Bool
  | ⟨.app "fst" [.app "pair" [.var 0, .var 1]], .var 0⟩ => true
  | _ => false

def isSndRule : Equation → Bool
  | ⟨.app "snd" [.app "pair" [.var 0, .var 1]], .var 1⟩ => true
  | _ => false

/-- Pairing: `pair`, `fst` and `snd` are public, with the equations of projection. -/
def pairingOk (sig : Signature) : Bool :=
  sig.isPublic "pair" 2 && sig.isPublic "fst" 1 && sig.isPublic "snd" 1 &&
  sig.rules.any isFstRule && sig.rules.any isSndRule

/-- All function symbols of a pattern are public. -/
def patPubSyms (sig : Signature) : EquationTerm → Bool
  | .var _ => true
  | .app f ps => sig.isPublic f ps.length && ps.attach.all (fun ⟨p, _⟩ => patPubSyms sig p)

/-- Ground right-hand sides use only public function symbols. Otherwise the book's attacker
    derives a message (as `c` from `f(x) = c` with `c` private) that no rule of `ND` gives. -/
def groundRhsOk (sig : Signature) : Bool :=
  sig.rules.all (fun e => !e.rhs.vars.isEmpty || patPubSyms sig e.rhs)

/-! ## The book's attacker -/

variable (sig : Signature) (O : Msg FN PN → Prop) (F : FN → Prop)

/-- What the book's attacker knows: messages sent (`O`), fresh names it generated (`F`),
    public names, enabled numerals, public function symbols applied, the elements of an application of a symbol
    with an element rule (`elemSyms`), modulo the equations. -/
inductive BK : Msg FN PN → Prop
  | out {m : Msg FN PN} : O m → BK m
  | pub (p : PN) : BK (.pub p)
  | number {m : Msg FN PN} : sig.nat = true → m.IsNat → BK m
  | fresh {n : FN} : F n → BK (.fresh n)
  | app {f : FunctionSymbolName} {args : List (Msg FN PN)} : canApply sig f args.length = true →
      (∀ a ∈ args, BK a) → BK (.app f args)
  | elem {f : FunctionSymbolName} {a b : Msg FN PN} : f ∈ elemSyms sig → a.Built sig → b.Built sig →
      BK (.app f [a, b]) → BK a
  | eqv {m m' : Msg FN PN} : BK m → Semantics.EqE sig.equations m m' → BK m'

variable {sig O F}

omit [PubConst PN] [DecidableEq FN] [DecidableEq PN] in
/-- A public symbol that is not a destructor is one that the attacker applies. -/
theorem canApply_mk {sig : Signature} {f : FunctionSymbolName} {n : Nat}
    (hp : sig.isPublic f n = true) (hd : sig.destructors.contains f = false) :
    canApply sig f n = true := by
  rw [canApply, hp, hd]; rfl

/-! ### The union's element rule by name -/

/-- The names of the destruction rules of equations (`_i…`, `destrRulesAt`) are not the
    union's `_union`. -/
theorem destrName_ne_union (i : Nat) (s : String) : "_" ++ toString i ++ s ≠ "_union" := by
  intro h
  have h2 := congrArg String.toList h
  have hd : (toString i).toList = Nat.toDigits 10 i := by simp [toString, Nat.repr]
  simp only [String.toList_append, hd] at h2
  obtain ⟨c, l, hl⟩ := List.exists_cons_of_ne_nil (Nat.toDigits_ne_nil (n := i) (b := 10))
  have hc : c.isDigit = true :=
    Nat.isDigit_of_mem_toDigits (by decide) (by decide) (hl ▸ List.mem_cons_self ..)
  rw [hl] at h2
  have : c = 'u' := by
    have := congrArg (fun l => l[1]?) h2
    simpa using this
  subst this; simp [Char.isDigit] at hc

/-- Of the element rules only the union's is named `_union`. -/
theorem elemRule_union_of_mem {sig : Signature} {nm : String} {f : FunctionSymbolName}
    (h : elemRule nm f ∈ elemRules sig) (hn : nm = "_union") : f = "union" := by
  subst hn
  simp only [elemRules, List.mem_append, List.mem_filterMap] at h
  rcases h with h | ⟨s, _, hs⟩
  · split at h
    · simp only [List.mem_singleton, elemRule, NRule.mk.injEq, Semantics.Rule.mk.injEq] at h
      simpa [kdFact] using h.2.2.1
    · simp at h
  · obtain ⟨d, _, hd⟩ := Option.map_eq_some_iff.1 hs
    simp only [elemRule, NRule.mk.injEq, RuleRef.destr.injEq] at hd
    have := congrArg (fun t => t.toList[1]?) hd.1
    simp at this

/-! ### Pairs -/

def x0 : TheoryTerm := .var ⟨"x.0", .msg⟩
def x1 : TheoryTerm := .var ⟨"x.1", .msg⟩

/-- `d_0_fst`: `[ !KD(<x.0, x.1>) ] --> [ !KD(x.0) ]`. -/
def d0fst : NRule := ⟨.destr "_0_fst", ⟨"d_0_fst", [kdFact (.app "pair" [x0, x1])], [], [kdFact x0]⟩⟩
/-- `d_0_snd`: `[ !KD(<x.0, x.1>) ] --> [ !KD(x.1) ]`. -/
def d0snd : NRule := ⟨.destr "_0_snd", ⟨"d_0_snd", [kdFact (.app "pair" [x0, x1])], [], [kdFact x1]⟩⟩

theorem isFstRule_eq {e : Equation} (h : isFstRule e = true) :
    e = ⟨.app "fst" [.app "pair" [.var 0, .var 1]], .var 0⟩ := by
  unfold isFstRule at h
  split at h
  · rfl
  · cases h

theorem isSndRule_eq {e : Equation} (h : isSndRule e = true) :
    e = ⟨.app "snd" [.app "pair" [.var 0, .var 1]], .var 1⟩ := by
  unfold isSndRule at h
  split at h
  · rfl
  · cases h

theorem destr_mem {e : Equation} (he : e ∈ sig.rules) {d : NRule} (hd : d ∈ destrRules sig e) :
    d ∈ ndRules sig := by
  simp only [ndRules, List.mem_append, List.mem_flatMap]
  exact .inl (.inr ⟨e, he, hd⟩)

theorem d0fst_mem (hpair : pairingOk sig = true) : d0fst ∈ ndRules sig := by
  simp only [pairingOk, Bool.and_eq_true, List.any_eq_true] at hpair
  obtain ⟨⟨⟨⟨_, hfst⟩, _⟩, ⟨e, he, hef⟩⟩, _⟩ := hpair
  refine destr_mem he ?_
  rw [isFstRule_eq hef]
  simp [destrRules, occurrences, Term.positions, Term.atPos, destrRulesAt, EquationTerm.toTerm_var, EquationTerm.toTerm_app, hfst,
    d0fst, x0, x1, Term.vars_var, Term.vars_pub, Term.vars_app]
  decide

theorem d0snd_mem (hpair : pairingOk sig = true) : d0snd ∈ ndRules sig := by
  simp only [pairingOk, Bool.and_eq_true, List.any_eq_true] at hpair
  obtain ⟨⟨⟨⟨_, _⟩, hsnd⟩, _⟩, ⟨e, he, hes⟩⟩ := hpair
  refine destr_mem he ?_
  rw [isSndRule_eq hes]
  simp [destrRules, occurrences, Term.positions, Term.atPos, destrRulesAt, EquationTerm.toTerm_var, EquationTerm.toTerm_app, hsnd,
    d0snd, x0, x1, Term.vars_var, Term.vars_pub, Term.vars_app]
  decide

/-- The valuation of `x.0` and `x.1`. -/
def pairVal (a b : Msg FN PN) : Semantics.GSubst FN PN :=
  fun v => if v = ⟨"x.0", .msg⟩ then a else b

/-! ## Destruction rules: the variables `x.k` -/

theorem toString_inj {a b : Nat} (h : toString a = toString b) : a = b := by
  have ha := Nat.ofDigitChars_ten_toDigits (n := a)
  have hb := Nat.ofDigitChars_ten_toDigits (n := b)
  have : Nat.toDigits 10 a = Nat.toDigits 10 b := by
    rw [← Nat.toList_repr, ← Nat.toList_repr]
    exact congrArg String.toList h
  rw [← ha, ← hb, this]

theorem xname_inj {a b : Nat} (h : s!"x.{a}" = s!"x.{b}") : a = b := by
  apply toString_inj
  simpa using h

open Classical in
/-- The values of the variables `x.k` of the destruction rules, from a substitution of the
    numbered pattern variables. -/
noncomputable def xval (s : Nat → Msg FN PN) : Semantics.GSubst FN PN := fun v =>
  if h : ∃ k : Nat, v = ⟨s!"x.{k}", .msg⟩ then s (Classical.choose h) else .pub (PubConst.const "")

omit [DecidableEq FN] [DecidableEq PN] in
theorem xval_x (s : Nat → Msg FN PN) (k : Nat) : xval s ⟨s!"x.{k}", .msg⟩ = s k := by
  unfold xval
  split
  · next h =>
    have hc := congrArg Var.name (Classical.choose_spec h)
    exact congrArg s (xname_inj hc).symm
  · next h => exact absurd ⟨k, rfl⟩ h

omit [DecidableEq FN] [DecidableEq PN] in
theorem toTerm_inst (s : Nat → Msg FN PN) : ∀ p : EquationTerm, p.toTerm.inst (xval s) = p.inst s := by
  intro p
  induction p using EquationTerm.ind with
  | hvar n => simp only [EquationTerm.toTerm_var, EquationTerm.toTerm_app, Term.inst_var, Term.inst_pub, Term.inst_app, EquationTerm.inst_var, EquationTerm.inst_app]; exact xval_x s n
  | happ f ps ih =>
    simp only [EquationTerm.toTerm_var, EquationTerm.toTerm_app, Term.inst_var, Term.inst_pub, Term.inst_app, EquationTerm.inst_var, EquationTerm.inst_app, List.map_map, Semantics.Term.app.injEq, true_and]
    exact List.map_congr_left (fun p hp => ih p hp)

/-! ## Positions -/

omit [DecidableEq FN] [DecidableEq PN] in
theorem atPos_sub (θ : Semantics.GSubst FN PN) :
    ∀ (p : List Nat) (t r : TheoryTerm), t.atPos p = some r → Sub (r.inst θ) (t.inst θ) := by
  intro p
  induction p with
  | nil => intro t r h; simp [Term.atPos] at h; subst h; exact .refl _
  | cons i p ih =>
    intro t r h
    match t, h with
    | .app f as, h =>
      simp only [Term.atPos] at h
      cases hi : as[i]? with
      | none => simp [hi] at h
      | some a =>
        simp only [hi, Option.bind_some] at h
        have ha : a ∈ as := List.mem_of_getElem? hi
        simp only [Term.inst_var, Term.inst_pub, Term.inst_app]
        exact .arg (List.mem_map_of_mem ha) (ih a r h)

/-- A variable mentioned in a pattern occurs in it as a subpattern. -/
theorem var_occursIn (n : Nat) : ∀ p : EquationTerm, n ∈ p.vars →
    EquationTerm.occursIn (.var n) p = true := by
  intro p
  induction p using EquationTerm.ind with
  | hvar m => simp [Term.vars_var, EquationTerm.occursIn]
  | happ f ps ih =>
    intro hn
    simp only [Term.vars_app, List.mem_flatMap] at hn
    obtain ⟨q, hq, hnq⟩ := hn
    simp only [EquationTerm.occursIn, Bool.or_eq_true, List.any_eq_true]
    exact .inr ⟨q, hq, ih q hq hnq⟩

/-- A non-ground result of a subterm-convergent equation occurs within an argument. -/
theorem rhs_occurs {R : List Equation} {e : Equation} {f : FunctionSymbolName} {ps : List EquationTerm}
    (hsc : e.subtermConvergent R = true) (hl : e.lhs = .app f ps) (hv : e.rhs.vars ≠ []) :
    ∃ p ∈ ps, e.rhs.occursIn p = true := by
  rcases (Equation.subtermConvergent_spec hsc).2 with ⟨n, hn, hnv⟩ | ⟨h, _⟩ | ⟨g, qs, hg, h⟩
  · rw [hl] at hnv
    simp only [Term.vars_app, List.mem_flatMap] at hnv
    obtain ⟨p, hp, hnp⟩ := hnv
    exact ⟨p, hp, by rw [hn]; exact var_occursIn n p hnp⟩
  · exact absurd h hv
  · rw [hl] at hg
    cases hg
    exact h

/-- Conversion to a term preserves the presence of variables. -/
theorem toTerm_vars_ne_nil : ∀ p : EquationTerm, p.vars ≠ [] → p.toTerm.vars ≠ [] := by
  intro p
  induction p using EquationTerm.ind with
  | hvar n => simp [EquationTerm.toTerm_var, Term.vars_var]
  | happ f ps ih =>
    simp only [EquationTerm.toTerm_app, Term.vars_app]
    intro hv he
    apply hv
    apply List.flatMap_eq_nil_iff.mpr
    intro p hp
    exact Classical.byContradiction fun h =>
      ih p hp h (List.flatMap_eq_nil_iff.mp he _ (List.mem_map_of_mem hp))

/-- Lift a position in an argument to a proper position of the application. -/
theorem arg_pos (f : FunctionSymbolName) {ps : List EquationTerm} {q r : EquationTerm}
    (hq : q ∈ ps) {pos : List Nat} (hpos : pos ∈ q.toTerm.positions)
    (hat : q.toTerm.atPos pos = some r.toTerm) :
    ∃ p, p ≠ [] ∧ p ∈ (EquationTerm.toTerm (.app f ps)).positions ∧
      (EquationTerm.toTerm (.app f ps)).atPos p = some r.toTerm := by
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hq
  refine ⟨j :: pos, by simp, ?_, ?_⟩
  · simp only [EquationTerm.toTerm_app, Term.positions, List.mem_cons, List.mem_flatMap, List.mem_map]
    refine .inr ⟨⟨⟨ps[j].toTerm, ?_⟩, j⟩, ?_, pos, hpos, rfl⟩
    · exact List.mem_map_of_mem (List.getElem_mem hj)
    · simp only [List.mem_zipIdx_iff_getElem?, List.getElem?_attach, List.getElem?_map]
      simp [List.getElem?_eq_getElem hj]
  · simp [EquationTerm.toTerm_app, Term.atPos, List.getElem?_map, List.getElem?_eq_getElem hj, hat]

/-- A subpattern occurs at a position of the converted term. -/
theorem exists_pos (r : EquationTerm) : ∀ p : EquationTerm, r.occursIn p = true →
    ∃ pos, pos ∈ p.toTerm.positions ∧ p.toTerm.atPos pos = some r.toTerm := by
  intro p
  induction p using EquationTerm.ind with
  | hvar m =>
    intro h
    simp only [EquationTerm.occursIn, decide_eq_true_eq] at h
    subst r
    exact ⟨[], by simp [EquationTerm.toTerm_var, Term.positions], by simp [Term.atPos]⟩
  | happ f ps ih =>
    intro h
    simp only [EquationTerm.occursIn, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true] at h
    rcases h with h | ⟨q, hq, hocc⟩
    · subst r
      exact ⟨[], by simp [EquationTerm.toTerm_app, Term.positions], by simp [Term.atPos]⟩
    · obtain ⟨pos, hpos, hat⟩ := ih q hq hocc
      obtain ⟨p, _, hp, h⟩ := arg_pos f hq hpos hat
      exact ⟨p, hp, h⟩

/-- A subterm-convergent signature has the same deduction rules as before.
    A non-ground result has an occurrence at a proper position. -/
theorem _root_.Tamarin.Cert.resultRules_eq_nil {sig : Signature}
    (h : sig.subtermConvergent = true) : resultRules sig = [] := by
  simp only [Signature.subtermConvergent, List.all_eq_true] at h
  refine List.flatMap_eq_nil_iff.2 ?_
  intro e he
  have hsc := h e he
  obtain ⟨f, ps, hl⟩ := (Equation.subtermConvergent_spec hsc).1
  by_cases hv : e.rhs.vars = []
  · simp [hv]
  obtain ⟨q, hq, hocc⟩ := rhs_occurs hsc hl hv
  obtain ⟨_, hp, ha⟩ := exists_pos e.rhs q hocc
  obtain ⟨pos, _, hpos, hat⟩ := arg_pos f hq hp ha
  have hm : pos ∈ occurrences (EquationTerm.toTerm (.app f ps)) e.rhs.toTerm :=
    List.mem_filter.2 ⟨hpos, by simp [hat]⟩
  have ho : (occurrences (EquationTerm.toTerm (.app f ps)) e.rhs.toTerm).isEmpty = false := by
    simpa using List.ne_nil_of_mem hm
  simp [hl, ho]

/-! ## The walk down a left-hand side -/

/-- The destruction rules at a level of the walk: the rule that deconstructs the child, and
    those further down. -/
theorem destrRulesAt_cons {r : TheoryTerm} (hrv : r.vars ≠ []) {uprems : List TheoryTerm} {f : FunctionSymbolName}
    {as : List TheoryTerm} {i : Nat} {p : List Nat} (hp : p ≠ []) {pd : String} {fs : List String}
    {t' : TheoryTerm} (hi : as[i]? = some t') (hpub : sig.isPublic f as.length = true) :
    destrRulesAt sig r uprems (.app f as) (i :: p) pd fs =
      (if (t' != r && !(uprems ++ (as.zipIdx.filter (fun q => q.2 != i)).map (·.1)).contains r) = true then
        [⟨.destr ("_" ++ toString i ++ pd ++ String.join ((fs ++ [f]).map ("_" ++ ·))),
          ⟨"d" ++ ("_" ++ toString i ++ pd ++ String.join ((fs ++ [f]).map ("_" ++ ·))),
           kdFact t' :: (uprems ++ (as.zipIdx.filter (fun q => q.2 != i)).map (·.1)).map kuFact, [],
           [kdFact r]⟩⟩]
       else []) ++
      destrRulesAt sig r (uprems ++ (as.zipIdx.filter (fun q => q.2 != i)).map (·.1)) t' p
        ("_" ++ toString i ++ pd) (fs ++ [f]) := by
  have hgd : (as[i]?).getD r = t' := by rw [hi]; rfl
  match p, hp with
  | _ :: _, _ =>
    have hrv' : r.vars.isEmpty = false := by
      cases h : r.vars with
      | nil => exact absurd h hrv
      | cons _ _ => rfl
    simp only [destrRulesAt, List.isEmpty_cons, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
      hpub, Bool.not_true, hgd]

/-! ## Terms without AC and commutative symbols -/

/-- The term applies none of the function symbols `N`. -/
inductive TAvoid (N : List FunctionSymbolName) : TheoryTerm → Prop
  | var (x : Var) : TAvoid N (.var x)
  | pub (c : String) : TAvoid N (.pub c)
  | app (f : FunctionSymbolName) (as : List TheoryTerm) : f ∉ N → (∀ a ∈ as, TAvoid N a) →
      TAvoid N (.app f as)

omit [DecidableEq FN] [DecidableEq PN] in
/-- `cn` leaves the instance of such a term under canonical values as it is. -/
theorem cn_inst_tavoid (S : ACSyms) {θ : Semantics.GSubst FN PN} (hθ : ∀ x, cn S (θ x) = θ x)
    {t : TheoryTerm} (h : TAvoid (S.ac ++ S.c) t) : cn S (t.inst θ) = t.inst θ := by
  induction h with
  | var x => simpa [Term.inst_var] using hθ x
  | pub c => simp [Term.inst_pub]
  | app f as hf _ ih =>
    simp only [Term.inst_app]
    rw [cn_app_free (fun h1 => hf (List.mem_append_left _ h1))
      (fun h2 => hf (List.mem_append_right _ h2)), List.map_map]
    congr 1
    conv => rhs; rw [← List.map_id (as.map _)]
    rw [List.map_map]
    exact List.map_congr_left (fun a ha => ih a ha)

theorem TAvoid.args {N : List FunctionSymbolName} {f : FunctionSymbolName} {as : List TheoryTerm}
    (h : TAvoid N (.app f as)) : f ∉ N ∧ ∀ a ∈ as, TAvoid N a := by
  cases h with
  | app _ _ h1 h2 => exact ⟨h1, h2⟩

/-- The term of a pattern that applies none of the symbols `N`. -/
theorem toTerm_tavoid (N : List FunctionSymbolName) : ∀ p : EquationTerm,
    avoidsSyms N p = true → TAvoid N p.toTerm := by
  intro p
  induction p using EquationTerm.ind with
  | hvar n => intro _; rw [EquationTerm.toTerm_var]; exact .var _
  | happ f ps ih =>
    intro h
    simp only [avoidsSyms, Bool.and_eq_true, Bool.not_eq_true'] at h
    rw [EquationTerm.toTerm_app]
    refine .app f _ (fun hm => by rw [List.contains_iff_mem.2 hm] at h; cases h.1) ?_
    intro a ha
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 ha
    exact ih q hq ((avoidsSymsList_iff N ps).1 h.2 q hq)

/-! ## Classes with a member over the signature -/

omit [PubConst PN] [DecidableEq FN] [DecidableEq PN] in
theorem hasSym_of_isPublic {sig : Signature} {f : FunctionSymbolName} {n : Nat}
    (h : sig.isPublic f n = true) : sig.hasSym f n = true := by
  simp only [Signature.isPublic, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  simp only [Signature.hasSym, List.any_eq_true, Bool.and_eq_true, beq_iff_eq]
  obtain ⟨fs, hfs, ⟨h1, h2⟩, _⟩ := h
  exact ⟨fs, hfs, h1, h2⟩

/-- **The class of every message the book's attacker knows has a member over the signature**,
    if the classes of the messages sent have. -/
theorem bk_built {sig : Signature} (hE : EqFacts FN PN sig) {O : Msg FN PN → Prop} {F : FN → Prop}
    (hO : ∀ o, O o → HasBuilt sig (o.cls sig.equations)) {m : Msg FN PN} (h : BK sig O F m) :
    HasBuilt sig (m.cls sig.equations) := by
  induction h with
  | out ho => exact hO _ ho
  | pub p => exact ⟨_, rfl, .pub p⟩
  | number hn hm => exact ⟨_, rfl, .nat _ hn hm⟩
  | fresh _ => exact ⟨_, rfl, .fresh _⟩
  | @app f args hp _ ih =>
    refine ⟨.app f (args.map (nfc hE)), Quotient.sound (.symm ?_), .app f _ ?_ ?_⟩
    · exact eqE_app_congr f (nfc hE) [] args (fun a _ => nfc_eqE hE a)
    · rw [List.length_map]; exact hasSym_of_isPublic (isPublic_of_canApply hp)
    · intro a ha
      obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha
      exact (nfc_nfm hE (ih b hb)).1
  | elem _ ha _ _ _ => exact ⟨_, rfl, ha⟩
  | @eqv m1 m2 _ he ih =>
    have e : Msg.cls sig.equations m1 = Msg.cls sig.equations m2 := Quotient.sound he
    exact e ▸ ih

/-! ## Ground right-hand sides -/

omit [PubConst PN] [DecidableEq FN] [DecidableEq PN] in
theorem noFP_ground (s : Nat → Msg FN PN) :
    ∀ p : EquationTerm, patPubSyms sig p = true → avoidsSyms sig.destructors p = true → p.vars = [] →
      ¬ (p.inst s).HasFreshPriv sig := by
  intro p
  induction p using EquationTerm.ind with
  | hvar n => intro _ _ h; simp [Term.vars_var, Term.vars_app] at h
  | happ f ps ih =>
    intro hp hav hv hfp
    simp only [patPubSyms, Bool.and_eq_true, List.all_eq_true] at hp
    simp only [avoidsSyms, Bool.and_eq_true, Bool.not_eq_true'] at hav
    simp only [Term.vars_var, Term.vars_app, List.flatMap_eq_nil_iff] at hv
    simp only [EquationTerm.inst_var, EquationTerm.inst_app] at hfp
    cases hfp with
    | priv _ _ hpr _ => rw [List.length_map, canApply_mk hp.1 hav.1] at hpr; cases hpr
    | arg _ _ a ha hfa =>
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 ha
      exact ih q hq (hp.2 ⟨q, hq⟩ (List.mem_attach _ _)) ((avoidsSymsList_iff _ ps).1 hav.2 q hq)
        (hv q hq) hfa

end Tamarin.Cert.NormalForm
