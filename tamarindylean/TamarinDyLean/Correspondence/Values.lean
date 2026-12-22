/-
  Proof of design document §15.5, second layer: values of messages under a renaming of
  fresh values, and what the simulations need of them.

  DyLean's random values carry the trace index at which they are generated. A semantics
  execution names its fresh values freely, so the simulation from semantics executions to the
  DSL's traces renames them (`ren ν`). The value of a message under the renaming is
  `vl sig ν m`.

  The simulations (`ToSemantics.lean`, `FromSemantics.lean`) and the formula lemma (`Formulas.lean`)
  use the messages of a signature only through the structure `SigOK`, a list of properties
  of the values of messages with respect to the equations of the signature
  (`Signature.equations`): values respect and decide equality modulo `E`, an application of
  an irreducible symbol can be taken apart, the book's deconstruction rules apply where the
  DSL's attacker may apply a destructor, and the properties of sums (`SumOK`) and of their
  elements where the adversary can take them (`ElemOK`). `Signatures.lean` proves the structure
  for the signatures of the fragment. A further built-in has to prove the structure, and
  nothing else.

  The file also has the lemmas about the messages built from the signature (`Msg.Built`):
  these are the domain of the book's quantifiers and what ground instances substitute. The
  parts of the value of such a message are values of such messages (`nf_built`), since the
  right-hand sides of the equations use declared function symbols.
-/
import TamarinDyLean.Correspondence.Messages
import TamarinDyLean.Correspondence.Fragment
import Tamarin.Semantics.Subterm

set_option linter.unusedSectionVars false

namespace TamarinDyLean
open Tamarin Tamarin.Semantics

open DY

/-! ## Renaming commutes with normalisation -/

section Rename

variable {FN PN FN' PN' : Type} [DecidableEq FN] [DecidableEq PN] [DecidableEq FN'] [DecidableEq PN']
variable {f : FN → FN'} {g : PN → PN'}

theorem rootNf_mapAtoms (hf : ∀ a b, f a = f b → a = b) (hg : ∀ a b, g a = g b → a = b)
    (R : List Equation) (h : String) (args : List (Msg FN PN)) :
    rootNf R h (args.map (fun a => a.mapAtoms f g)) = (rootNf R h args).mapAtoms f g := by
  unfold rootNf
  simp only [grewrite?_mapAtoms hf hg, findSome?_map_comp]
  cases R.findSome? (fun r => r.grewrite? h args) <;> simp [Term.mapAtoms]

theorem nf_mapAtoms (hf : ∀ a b, f a = f b → a = b) (hg : ∀ a b, g a = g b → a = b)
    (R : List Equation) : ∀ t : Msg FN PN, nf R (t.mapAtoms f g) = (nf R t).mapAtoms f g := by
  intro t
  induction t using Msg.ind with
  | hpub p => simp [Term.mapAtoms, nf]
  | hfresh n => simp [Term.mapAtoms, nf]
  | happ h args ih =>
    simp only [Term.mapAtoms]
    rw [nf_app, nf_app, ← rootNf_mapAtoms hf hg, List.map_map, List.map_map]
    congr 1
    exact List.map_congr_left (fun a ha => by simpa using ih a ha)

theorem nf_of_irreducible {R : List Equation} {t : Msg FN PN} (h : Irreducible R t) : nf R t = t :=
  (nf_steps R t).eq_of_irreducible h

end Rename

/-! ## Messages built from the signature -/

section Built

theorem EquationTerm.declaredListB_iff {sig : Signature} :
    ∀ ps : List EquationTerm, EquationTerm.declaredListB sig ps = true ↔ ∀ p ∈ ps, EquationTerm.declaredB sig p = true
  | [] => by simp [EquationTerm.declaredListB]
  | p :: ps => by simp [EquationTerm.declaredListB, EquationTerm.declaredListB_iff ps]

theorem EquationTerm.irreducibleListB_iff {sig : Signature} :
    ∀ ps : List EquationTerm, EquationTerm.irreducibleListB sig ps = true ↔ ∀ p ∈ ps, EquationTerm.irreducibleB sig p = true
  | [] => by simp [EquationTerm.irreducibleListB]
  | p :: ps => by simp [EquationTerm.irreducibleListB, EquationTerm.irreducibleListB_iff ps]

variable {FN PN : Type} [DecidableEq FN] [DecidableEq PN]

/-- The instance of a declared pattern is built from the signature, if the values of its
    variables are. -/
theorem EquationTerm.inst_built {sig : Signature} (θ : Nat → Msg FN PN) :
    ∀ p : EquationTerm, EquationTerm.declaredB sig p = true → (∀ n ∈ p.vars, (θ n).Built sig) → (p.inst θ).Built sig := by
  intro p
  induction p using EquationTerm.ind with
  | hvar n => intro _ h; simpa [EquationTerm.inst_var, EquationTerm.inst_app] using h n (by simp [Semantics.Term.vars_var])
  | happ f ps ih =>
    intro hd hθ
    simp only [EquationTerm.declaredB, Bool.and_eq_true] at hd
    have hps := (EquationTerm.declaredListB_iff ps).1 hd.2
    rw [EquationTerm.inst_app]
    refine .app f _ (by simpa using hd.1) ?_
    intro a ha
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 ha
    exact ih p hp (hps p hp) (fun n hn => hθ n (by
      simp only [Semantics.Term.vars_app, List.mem_flatMap]; exact ⟨p, hp, hn⟩))

/-- **Normal forms stay built from the signature**, if the right-hand sides of the equations
    use declared function symbols. -/
theorem nf_built {sig : Signature} (hnat : sig.nat = false) (hst : RootStable sig.rules)
    (hdecl : ∀ r ∈ sig.rules, EquationTerm.declaredB sig r.rhs = true) :
    ∀ u : Msg FN PN, u.Built sig → (nf sig.rules u).Built sig := by
  intro u hu
  induction hu with
  | nat t h _ => rw [hnat] at h; cases h
  | fresh n => simp [nf]; exact .fresh n
  | pub p => simp [nf]; exact .pub p
  | app f args hf _ ih =>
    have hargs : ∀ a ∈ args.map (nf sig.rules), a.Built sig := by
      intro a ha
      obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha
      exact ih b hb
    rw [nf_app]
    unfold rootNf
    split
    · next t ht =>
      obtain ⟨r, hr, hrw⟩ := List.exists_of_findSome?_eq_some ht
      obtain ⟨g, ps, s, hlr, _, rfl, hi⟩ := Equation.grewrite?_some hrw
      rw [hlr, EquationTerm.inst_app] at hi
      simp only [Term.app.injEq] at hi
      -- The values of the right-hand side's variables are subterms of the arguments.
      refine EquationTerm.inst_built s.fn r.rhs (hdecl r hr) (fun n hn => ?_)
      have hv := hst.vars r hr n hn
      rw [hlr] at hv
      simp only [Semantics.Term.vars_app, List.mem_flatMap] at hv
      obtain ⟨p, hp, hnp⟩ := hv
      have hmem : EquationTerm.inst s.fn p ∈ args.map (nf sig.rules) := by
        rw [← hi.2]; exact List.mem_map_of_mem hp
      exact Msg.Built.sub (EquationTerm.sub_inst s.fn p n hnp) (hargs _ hmem)
    · exact .app f _ (by simpa using hf) hargs

end Built

/-! ## Values under a renaming -/

/-- Renaming the fresh values of a message. -/
abbrev ren (ν : FV → FV) (m : M) : M := m.mapAtoms ν id

theorem mapAtoms_id_id : ∀ m : M, m.mapAtoms id id = m := by
  intro m
  induction m using Msg.ind with
  | hpub p => simp [Term.mapAtoms]
  | hfresh n => simp [Term.mapAtoms]
  | happ h args ih =>
    simp only [Term.mapAtoms]
    congr 1
    conv => rhs; rw [← List.map_id args]
    exact List.map_congr_left (fun a ha => ih a ha)

/-- An injective function. -/
def Inj {α β : Type} (f : α → β) : Prop := ∀ a b, f a = f b → a = b

theorem inj_id {α : Type} : Inj (id : α → α) := fun _ _ h => h

section Values

variable [Bytes.Def] [Bytes.Has AppF]
variable [Bytes.Has Literal.BytesPart.Functor] [Bytes.Has Random.BytesPart.Functor]
variable {sig : Signature} {ν : FV → FV}

/-- The value of a message, with its fresh values renamed by `ν`. -/
abbrev vl (sig : Signature) (ν : FV → FV) (m : M) : Bytes := mval sig (ren ν m)

theorem vl_id (m : M) : vl sig id m = mval sig m := by
  simp [vl, ren, mapAtoms_id_id]

open Tamarin.Semantics.Msg.IsNat in
/-- Renaming the fresh values of a number leaves it a number. -/
theorem _root_.Tamarin.Semantics.Msg.IsNat.ren {ν : FV → FV} {m : M} (hn : m.IsNat) : (ren ν m).IsNat := by
  induction hn with
  | one => simp only [Term.mapAtoms, List.map_nil]; exact .one
  | plus _ _ iha ihb => simp only [Term.mapAtoms, List.map_cons, List.map_nil]; exact .plus iha ihb

open Tamarin.Semantics.Msg.Built in
/-- Renaming the fresh values of a message built from the signature. -/
theorem _root_.Tamarin.Semantics.Msg.Built.ren {sig : Signature} {ν : FV → FV} {m : M} (h : m.Built sig) : (ren ν m).Built sig := by
  induction h with
  | nat t hnat hn => exact .nat _ hnat hn.ren
  | fresh n => simp only [Term.mapAtoms]; exact .fresh _
  | pub p => simp only [Term.mapAtoms]; exact .pub _
  | app f args hf _ ih =>
    simp only [Term.mapAtoms]
    refine .app f _ (by simpa using hf) ?_
    intro a ha
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha
    exact ih b hb

/-- The value of a message built from the signature is a normal form (`IsNormal`). DyLean
    represents numbers as literals. -/
theorem isNormal_mval {sig : Signature} (hn : NatSyms sig) {m : M} (h : m.Built sig) :
    IsNormal sig (mval sig m) := by
  induction h with
  | nat t hnat ht =>
    obtain ⟨k, -, hk⟩ := ht.valN hnat fv (pvOf sig)
    rw [mval, hk]; exact isNormal_natVal sig k
  | fresh n => exact .fresh _ (by simp [mval_fresh, fv, isFresh, freshValue, BytesView.view?_pack])
  | pub p => rw [mval_pub]; exact .pub _ (isPub_of_isPubOf (isPubOf_pvOf sig p))
  | app f args hf _ ih =>
    rw [mval_app hn hf]
    exact .app f _ (by simpa using hf) (fun x hx => by
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx; exact ih a ha)

open Tamarin.Semantics.Term in
theorem _root_.Tamarin.Semantics.Term.inst_ren (θ : GSubst FV PV) :
    ∀ t : TheoryTerm, t.inst (fun x => ren ν (θ x)) = ren ν (t.inst θ) := by
  intro t
  induction t using Term.ind' with
  | hvar x => simp [Term.inst_var]
  | hconst s => simp [Term.inst_pub, Term.mapAtoms]
  | happ h args ih =>
    simp only [Term.inst_app, Term.mapAtoms, List.map_map]
    congr 1
    exact List.map_congr_left (fun a ha => by simpa using ih a ha)

/-! ### Declared terms

  A term of a rule or a formula of the fragment is declared (`Term.declared`,
  `Correspondence/Fragment.lean`): an application in it is that of a declared function symbol, the
  constant `%1`, or a sum `a %+ b` of two terms of sort `nat`. A term of sort `nat` is built
  from variables of sort `nat` and `%1` with `%+`, so its instance is a number and its value
  a number of the model. -/

open Tamarin.Semantics.Term in
/-- The value of a term of sort `nat` is a number, if the values of the variables of sort
    `nat` are numbers. -/
theorem _root_.Tamarin.Semantics.Term.isNat_ev (hn : NatSyms sig) (hnat : sig.nat = true) (ρ : Var → Bytes) : ∀ t : TheoryTerm,
    Term.declared sig t = true → t.isNum = true → (∀ x ∈ t.vars, x.sort = .nat → isNat (ρ x) = true) →
    isNat (t.ev sig ρ) = true := by
  intro t
  induction t using Term.ind' with
  | hvar y =>
    intro _ h hρ
    simp only [Term.ev]
    exact hρ y (by simp [Term.vars_var]) (by simpa [Term.isNum] using h)
  | hconst s => intro _ h; simp [Term.isNum] at h
  | happ f args ih =>
    intro hd h hρ
    rcases Term.isNum_app hn hnat hd h with ⟨rfl, rfl⟩ | ⟨rfl, a, b, rfl, ha, hb⟩
    · rw [Term.ev_app, List.map_nil, appN_natOne hnat]; exact isNat_natVal (Nat.le_refl 1)
    · rw [Term.ev_app, List.map_cons, List.map_cons, List.map_nil, appN_tplus hnat]
      exact isNat_natPlus
        (ih a (by simp) ((Term.declared_app hd).2 a (by simp)) ha
          (fun x hx => hρ x (by simp [Term.vars_app, hx])))
        (ih b (by simp) ((Term.declared_app hd).2 b (by simp)) hb
          (fun x hx => hρ x (by simp [Term.vars_app, hx])))

open Tamarin.Semantics.Term in
/-- **The value of a term is the value of its instance** (`Term.ev`, the DSL's values, against
    `Term.inst`, the book's instances), for a declared term and a substitution that
    instantiates the variables of sort `nat` with numbers. A quoted public constant `'c'` evaluates to `pub c`.
    Its text contains no quote, so the encoding for theories with numbers preserves it. A sum `a %+ b` is the model's sum of two numbers. -/
theorem _root_.Tamarin.Semantics.Term.ev_inst (hn : NatSyms sig) (θ : GSubst FV PV) : ∀ t : TheoryTerm, Term.declared sig t = true →
    (∀ x ∈ t.vars, x.sort = .nat → (θ x).IsNat) →
    t.ev sig (fun v => mval sig (θ v)) = mval sig (t.inst θ) := by
  intro t
  induction t using Term.ind' with
  | hvar x => intro _ _; simp [Term.ev, Term.inst_var]
  | hconst s =>
    intro hd _
    simp only [Term.ev, Term.inst_pub, mval_pub]
    cases hnat : sig.nat with
    | false => rw [pvOf_of_not_nat hnat]; rfl
    | true =>
      have hq : noQuote s = true := by simpa [Term.declared, hnat] using hd
      rw [pvOf_of_nat hnat]
      show Tamarin.pub s = pv (encLit s.toUTF8)
      rw [encLit_of_noQuote hq]; rfl
  | happ f args ih =>
    intro hd hθ
    have hargs : args.map (Term.ev sig (fun v => mval sig (θ v))) = (args.map (Term.inst θ)).map (mval sig) := by
      rw [List.map_map]
      exact List.map_congr_left fun a ha => ih a ha ((Term.declared_app hd).2 a ha)
        (fun x hx => hθ x (by simp only [Term.vars_app, List.mem_flatMap]; exact ⟨a, ha, hx⟩))
    rcases (Term.declared_app hd).1 with hf | ⟨hnat, rfl, rfl⟩ | ⟨hnat, rfl, a, b, rfl, ha, hb⟩
    · rw [Term.ev_app, hn.appN hf, Term.inst_app, mval_app hn (by simpa using hf), hargs]
    · simp [Term.ev_app, Term.inst_app, appN_natOne hnat, Term.valN, appV_natOne hnat]
    · have hda := (Term.declared_app hd).2 a (by simp)
      have hdb := (Term.declared_app hd).2 b (by simp)
      have hρ : ∀ x, x.sort = .nat → x ∈ (Term.app "%+" [a, b]).vars → isNat (mval sig (θ x)) = true :=
        fun x hs hx => (hθ x hx hs).mval hnat
      have hna := Term.isNat_ev hn hnat (fun v => mval sig (θ v)) a hda ha
        (fun x hx hs => hρ x hs (by simp [Term.vars_app, hx]))
      have hnb := Term.isNat_ev hn hnat (fun v => mval sig (θ v)) b hdb hb
        (fun x hx hs => hρ x hs (by simp [Term.vars_app, hx]))
      rw [Term.ev_app, List.map_cons, List.map_cons, List.map_nil, appN_tplus hnat,
        ← natAdd_eq_natPlus hna hnb]
      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hargs
      rw [hargs.1, hargs.2]
      simp [Term.inst_app, Term.valN, appV_tplus hnat]

open Tamarin.Semantics.Term in
/-- The values of a term under a valuation of its variables are the values of the
    instance (the renaming fixes public constants). -/
theorem _root_.Tamarin.Semantics.Term.vl_inst (hn : NatSyms sig) (θ : GSubst FV PV) (t : TheoryTerm) (hd : Term.declared sig t = true)
    (hθ : ∀ x ∈ t.vars, x.sort = .nat → (θ x).IsNat) :
    t.ev sig (fun x => vl sig ν (θ x)) = vl sig ν (t.inst θ) := by
  have h1 := Term.ev_inst hn (fun x => ren ν (θ x)) t hd (fun x hx hs => (hθ x hx hs).ren)
  simp only [vl]
  rw [← Term.inst_ren θ t]
  exact h1

open Tamarin.Semantics.Term in
/-- The variables below a normalised symbol in a term are variables of the term. -/
theorem _root_.Tamarin.Semantics.Term.nfVars_sub_vars {sig : Signature} : ∀ t : TheoryTerm, ∀ x ∈ t.nfVars sig, x ∈ t.vars := by
  intro t
  induction t using Term.ind' with
  | hvar y => intro x hx; simp [Term.nfVars] at hx
  | hconst c => intro x hx; simp [Term.nfVars] at hx
  | happ f args ih =>
    intro x hx
    simp only [Term.nfVars] at hx
    split at hx
    · rw [Term.varsList_eq] at hx; simpa [Term.vars_fresh, Term.vars_pub, Term.vars_var, Term.vars_app] using hx
    · simp only [List.mem_flatMap] at hx
      obtain ⟨a, ha, hxa⟩ := hx
      simp only [Term.vars_app, List.mem_flatMap]
      exact ⟨a, ha, ih a ha x hxa⟩

open Tamarin.Semantics.Term in
/-- The value of a declared term is a normal form (`IsNormal`), if the values of its variables
    are, and those of its variables of sort `nat` are numbers. -/
theorem _root_.Tamarin.Semantics.Term.isNormal_ev (hn : NatSyms sig) (ρ : Var → Bytes) : ∀ t : TheoryTerm, Term.declared sig t = true →
    (∀ x ∈ t.vars, IsNormal sig (ρ x)) → (∀ x ∈ t.vars, x.sort = .nat → isNat (ρ x) = true) →
    IsNormal sig (t.ev sig ρ) := by
  intro t
  induction t using Term.ind' with
  | hvar y => intro _ h _; simpa [Term.ev] using h y (by simp [Term.vars_var])
  | hconst c =>
    intro _ _ _
    simp only [Term.ev]
    exact .pub _ (by simp [isPub, Tamarin.pub, Literal.bytesToLiteral_literalToBytes])
  | happ f args ih =>
    intro hd h hρ
    rcases (Term.declared_app hd).1 with hf | ⟨hnat, rfl, rfl⟩ | ⟨hnat, rfl, a, b, rfl, ha, hb⟩
    · rw [Term.ev_app, hn.appN hf]
      refine .app f _ (by simpa using hf) ?_
      intro b hb
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hb
      have hsub : ∀ x ∈ a.vars, x ∈ (Term.app f args).vars := fun x hx => by
        simp only [Term.vars_app, List.mem_flatMap]; exact ⟨a, ha, hx⟩
      exact ih a ha ((Term.declared_app hd).2 a ha) (fun x hx => h x (hsub x hx))
        (fun x hx => hρ x (hsub x hx))
    · exact isNormal_of_isNat sig (Term.isNat_ev hn hnat ρ _ hd (by simp [Term.isNum]) hρ)
    · exact isNormal_of_isNat sig (Term.isNat_ev hn hnat ρ _ hd (by simp [Term.isNum]) hρ)

theorem vl_pub (l : PV) : vl sig ν (.pub l) = pvOf sig l := by simp [vl, ren, Term.mapAtoms, mval_pub]

theorem vl_fresh (n : FV) : vl sig ν (.fresh n) = fv (ν n) := by simp [vl, ren, Term.mapAtoms, mval_fresh]

/-- The value of a number of the semantics is a number of the model. -/
theorem isNat_vl (hnat : sig.nat = true) {m : M} (hm : m.IsNat) : isNat (vl sig ν m) = true :=
  hm.ren.mval hnat

/-- A number of the model is the value of a number of the semantics. -/
theorem exists_vl_of_isNat (hnat : sig.nat = true) {b : Bytes} (h : isNat b = true) :
    ∃ u : M, vl sig ν u = b ∧ u.IsNat := by
  obtain ⟨n, hn, rfl⟩ := isNat_iff.1 h
  refine ⟨numS (n - 1), ?_, numS_isNat _⟩
  rw [vl, ren, mapAtoms_numS, mval_numS hnat, show n - 1 + 1 = n by omega]

theorem vl_app (hn : NatSyms sig) {f : String} {us : List M} (hf : sig.hasSym f us.length = true) :
    vl sig ν (.app f us) = Tamarin.app sig f (us.map (vl sig ν)) := by
  simp only [vl, ren, Term.mapAtoms]
  rw [mval_app hn (by simpa using hf), List.map_map]
  rfl

end Values

/-! ## The equations of a signature -/


/-! ## What the simulations need of messages -/

/-- The symbols whose sums the adversary can take apart: `+` with the built-in `multiset`, and
    the user-defined AC symbols with an element destructor. For these the semantics has the rule
    `[ !K(f(x, y)) ]-->[ !K(x) ]` (`elemKRule`), and the DSL's attacker may take an element of
    a sum that it knows (`App.attackerKnows`). -/
def _root_.Tamarin.Semantics.Signature.hasElem (sig : Signature) (f : String) : Bool :=
  (sig.multiset && f == "union") || sig.ac.any (fun s => s.name == f && s.elem.isSome)

/-- **What the formula lemma needs of a sum symbol.** A *sum symbol* is a function symbol
    with arguments that `app` normalises itself (`nfSym`) and that is not reducible: `+` of
    the built-in `multiset` (`union` in a theory's data), and a user-defined AC symbol without
    a neutral element. In Tamarin's terms the fields say the following.
    * `arity`: the symbol is declared with two arguments only.
    * `parts`: if `f(b1, b2)`, for two messages `b1` and `b2` of the theory (`IsNormal`), has
      the value of a message built from the signature under the renaming, then so have `b1`
      and `b2`. A fact `A(x + y)` in a trace therefore determines the values of `x` and `y` as
      messages of the semantics, once the DSL's quantifier has restricted them to messages of the
      theory. -/
structure SumOK [Bytes.Def] [Bytes.Has AppF] [Bytes.Has Literal.BytesPart.Functor]
    [Bytes.Has Random.BytesPart.Functor] (sig : Signature) (f : String) : Prop where
  arity : ∀ n, sig.hasSym f n = true → n = 2
  parts : ∀ {ν : FV → FV}, Inj ν → ∀ {b1 b2 : Bytes} {m : M}, IsNormal sig b1 → IsNormal sig b2 →
    m.Built sig → Tamarin.app sig f [b1, b2] = vl sig ν m →
    ∃ u1 u2 : M, u1.Built sig ∧ u2.Built sig ∧ vl sig ν u1 = b1 ∧ vl sig ν u2 = b2

/-- **What the simulations need of a symbol whose sums the adversary can take apart**
    (`Signature.hasElem`): `+` of the built-in `multiset`, and a user-defined AC symbol with an
    element destructor. In Tamarin's terms the fields say the following.
    * `pub`, `nodestr`: the symbol is public and not a destructor, so the adversary can apply
      it.
    * `elem`: from the DSL to the semantics. If the value of a message `m` built from the
      signature is a sum of `f`, each of its elements is the value of such a message `w`, and
      `m` equals `f(w, y)` modulo `E` for such a message `y`. So where the DSL's attacker takes
      an element of a sum it knows, the rule `[ !K(f(x, y)) ]-->[ !K(x) ]` applies.
    * `knows`: from the semantics to the DSL. A set `K` of values that is closed under the two
      things the DSL's attacker can do with sums of `f` (take an element of a sum, apply `f`
      to two values) contains the value of `a` if it contains that of `f(a, b)`: the attacker
      takes the elements of `a` and, if there are several, applies `f` to them. -/
structure ElemOK [Bytes.Def] [Bytes.Has AppF] [Bytes.Has Literal.BytesPart.Functor]
    [Bytes.Has Random.BytesPart.Functor] (sig : Signature) (f : String) : Prop where
  pub : sig.isPublic f 2 = true
  nodestr : sig.destructors.contains f = false
  elem : ∀ {m : M} {args : List Bytes} {x : Bytes}, m.Built sig →
    (mval sig m).view? AppF = some ⟨f, args⟩ → x ∈ args →
    ∃ w y : M, w.Built sig ∧ y.Built sig ∧ mval sig w = x ∧
      (Msg.cls sig.equations (.app f [w, y] : M)) = m.cls sig.equations
  knows : ∀ {ν : FV → FV}, Inj ν → ∀ {a b : M}, a.Built sig → b.Built sig → ∀ K : Bytes → Prop,
    (∀ (m : Bytes) (args : List Bytes) (x : Bytes), K m → m.view? AppF = some ⟨f, args⟩ →
      x ∈ args → K x) →
    (∀ x y : Bytes, K x → K y → K (Tamarin.app sig f [x, y])) →
    K (vl sig ν (.app f [a, b])) → K (vl sig ν a)

/-- **What the simulations need of the messages of a signature.** The equational theory `E`
    is that of the signature's equations (`Signature.equations`), and `vl sig ν m` is the
    value that the DSL gives the message `m` when the fresh values are renamed by `ν`.

    In Tamarin's terms the fields say the following.
    * `respects`, `decides`: two messages built from the signature are equal modulo `E` iff
      they have the same value. So the DSL's `=` on values is Tamarin's equality.
    * `inv_app`: if `f(t1, …, tn)`, for a symbol `f` that no equation has at the root of its
      left-hand side, has the value of a message built from the signature, then so have
      `t1, …, tn`. A fact `A(h(x))` in a trace therefore determines `x` as a message.
    * `fresh`: a message that evaluates to a DyLean random value equals a fresh value modulo `E`.
    * `destr_match`, `destr_reduces`: the deconstruction rule `[ !K(p1), …, !K(pn) ]-->[ !K(r) ]`
      of an equation `f(p1, …, pn) = r` of a destructor `f` applies to messages modulo `E`
      exactly where an equation rewrites the application of `f` to their values, which is
      where the DSL's attacker may apply `f`.
    * `sum`: an irreducible symbol with arguments that `app` normalises itself (`+`, or a
      user-defined AC symbol without a neutral element) has the properties of `SumOK`.
    * `elem`: a symbol whose sums the adversary can take apart has the properties of
      `ElemOK`.
    * `subterm`: for a signature on which `<<` is in the fragment (`subtermInFragment`), the
      DSL's subterm relation on the values of two messages built from the signature is the
      book's relation `<<` between the messages (`Subterm`, `Tamarin/Semantics/Subterm.lean`). -/
structure SigOK [Bytes.Def] [Bytes.Has AppF] [Bytes.Has Literal.BytesPart.Functor]
    [Bytes.Has Random.BytesPart.Functor] (sig : Signature) : Prop where
  /-- DyLean's public constants, fresh values and function applications are distinct values. -/
  bytes : BytesDisjoint
  /-- With the built-in `natural-numbers`, `%1` and `%+` are not among the function symbols
      that the signature declares. -/
  natsyms : NatSyms sig
  /-- An irreducible symbol that `app` normalises itself (`nfSym`) is a sum symbol, or it is
      declared as a constant only: `one` and `DH_neutral` of the built-in `diffie-hellman`.
      (`xor` and a user-defined AC symbol with a neutral element are normalised too, and
      are reducible, and so are the other symbols of `diffie-hellman` and
      `bilinear-pairing`.) -/
  sum : ∀ {f : String}, nfSym sig f = true → isReducible sig f = false →
    SumOK sig f ∨ ∀ n, sig.hasSym f n = true → n = 0
  /-- A symbol whose sums the adversary can take apart. -/
  elem : ∀ {f : String}, sig.hasElem f = true → ElemOK sig f
  /-- Values respect `E`: messages that are equal modulo `E` have the same value. -/
  respects : ∀ {ν : FV → FV}, Inj ν → ∀ {a b : M},
    a.cls sig.equations = b.cls sig.equations → vl sig ν a = vl sig ν b
  /-- The rules of the signature hold modulo `E`: a rule is an equation that the theory states,
      or a derived rule, which follows from these equations. -/
  rule_eq : ∀ {e : Equation}, e ∈ sig.rules → ∀ θ : Nat → M, Semantics.EqE sig.equations (e.lhs.inst θ) (e.rhs.inst θ)
  /-- Values decide `E` on the messages built from the signature. -/
  decides : ∀ {ν : FV → FV}, Inj ν → ∀ {a b : M}, a.Built sig → b.Built sig →
    vl sig ν a = vl sig ν b → a.cls sig.equations = b.cls sig.equations
  /-- An application of a symbol that is neither reducible nor normalised by `app` can be
      taken apart: if it is the value of a message built from the signature, its arguments
      are values of such messages. -/
  inv_app : ∀ {ν : FV → FV}, Inj ν → ∀ {f : String}, isReducible sig f = false →
    nfSym sig f = false → ∀ (bs : List Bytes) {m : M}, m.Built sig →
    Tamarin.app sig f bs = vl sig ν m →
    ∃ ms : List M, (∀ a ∈ ms, a.Built sig) ∧ bs = ms.map (vl sig ν)
  /-- If a message built from the signature evaluates to a DyLean random value,
      that value represents a fresh value of the semantics under the renaming `ν`. -/
  fresh : ∀ {ν : FV → FV}, Inj ν → ∀ {m : M}, m.Built sig → isFresh (vl sig ν m) = true →
    ∃ n, vl sig ν m = fv (ν n)
  /-- From the DSL to the semantics: if an equation rewrites the application of a destructor `f`
      to the values of messages `u1, …, un` built from the signature, then for an equation
      `f(p1, …, pn) = r` the `ui` are, modulo `E`, instances of the `pi` for one substitution
      of messages built from the signature. -/
  destr_match : ∀ {f : String} {us : List M}, sig.destructors.contains f = true →
    (∀ u ∈ us, u.Built sig) → sig.reduces f (us.map (mval sig)) = true →
    ∃ e ∈ sig.stated, ∃ ps : List EquationTerm, e.lhs = .app f ps ∧ ∃ θ : Nat → M, (∀ n, (θ n).Built sig) ∧
      ps.map (fun p => (p.inst θ).cls sig.equations) = us.map (fun u => u.cls sig.equations)
  /-- From the semantics to the DSL: an equation `f(p1, …, pn) = r` of a destructor `f` rewrites
      the application of `f` to the values of instances of `p1, …, pn`. -/
  destr_reduces : ∀ {ν : FV → FV}, Inj ν → ∀ {e : Equation}, e ∈ sig.rules →
    ∀ {f : String} {ps : List EquationTerm}, e.lhs = .app f ps → sig.destructors.contains f = true →
    ∀ θ : Nat → M, sig.reduces f (ps.map (fun p => vl sig ν (p.inst θ))) = true
  /-- The DSL's subterm relation on values is the book's relation `<<`, for a signature on
      which `<<` is in the fragment. -/
  subterm : subtermInFragment sig = true → ∀ {ν : FV → FV}, Inj ν → ∀ {a b : M},
    a.Built sig → b.Built sig →
    (subtermOf sig (vl sig ν a) (vl sig ν b) ↔ Subterm sig a b)

section Consequences

variable [Bytes.Def] [Bytes.Has AppF]
variable [Bytes.Has Literal.BytesPart.Functor] [Bytes.Has Random.BytesPart.Functor]
variable {sig : Signature} {ν : FV → FV}

/-- Values decide equality modulo `E` on messages built from the signature, for an injective
    renaming. -/
theorem vl_eq_iff (hs : SigOK sig) (hν : Inj ν) {a b : M} (ha : a.Built sig) (hb : b.Built sig) :
    vl sig ν a = vl sig ν b ↔ a.cls sig.equations = b.cls sig.equations :=
  ⟨hs.decides hν ha hb, hs.respects hν⟩

open Tamarin.Semantics.Term in
/-- **The variables of a term with a value are values.** For a declared term built from
    irreducible symbols, if its value is the value of a message built from the signature, so
    is the value of each of its variables. The variables below a sum symbol must have normal forms
    as values (`IsNormal`), as the DSL's quantifiers ask of them (`Formula.nfVars`), and the
    variables of sort `nat` numbers. The variables of a sum `a %+ b` have the sort `nat`, so
    their values are numbers, whatever the value of the sum. -/
theorem _root_.Tamarin.Semantics.Term.vars_image (hs : SigOK sig) (hν : Inj ν) (ρ : Var → Bytes) :
    ∀ t : TheoryTerm, Term.declared sig t = true → Term.irreducible sig t = true →
      (∀ x ∈ t.nfVars sig, IsNormal sig (ρ x)) →
      (∀ x ∈ t.vars, x.sort = .nat → isNat (ρ x) = true) →
      (∃ m, m.Built sig ∧ t.ev sig ρ = vl sig ν m) →
      ∀ x ∈ t.vars, ∃ u, u.Built sig ∧ ρ x = vl sig ν u := by
  intro t
  induction t using Term.ind' with
  | hvar y =>
    intro _ _ _ _ ⟨m, hmb, hm⟩ x hx
    simp [Term.vars_var] at hx; subst hx
    exact ⟨m, hmb, by simpa [Term.ev] using hm⟩
  | hconst s => intro _ _ _ _ _ x hx; simp [Term.vars_pub] at hx
  | happ f args ih =>
    intro hd hirr hN hS ⟨m, hmb, hm⟩ x hx
    have hda := (Term.declared_app hd).2
    simp only [Term.irreducible, Bool.and_eq_true, Bool.not_eq_true'] at hirr
    rcases (Term.declared_app hd).1 with hf | ⟨hnat, rfl, rfl⟩ | ⟨hnat, rfl, a, b, rfl, ha, hb⟩
    case inr.inl => simp [Term.vars_app] at hx
    case inr.inr =>
      -- a sum of numbers: its variables have the sort `nat`, and their values are numbers
      have hxs := Term.isNum_vars hs.natsyms hnat _ hd (by simp [Term.isNum]) x hx
      obtain ⟨u, hu, hun⟩ := exists_vl_of_isNat (ν := ν) hnat (hS x hx hxs)
      exact ⟨u, .nat _ hnat hun, hu.symm⟩
    rw [Term.ev_app, hs.natsyms.appN hf] at hm
    -- the arguments have values of messages built from the signature
    have hargs : ∃ ms : List M, (∀ u ∈ ms, u.Built sig) ∧ args.map (Term.ev sig ρ) = ms.map (vl sig ν) ∧
        ∀ b ∈ args, ∀ y ∈ b.nfVars sig, IsNormal sig (ρ y) := by
      cases hnf : nfSym sig f with
      | false =>
        obtain ⟨ms, hmsb, hms⟩ := hs.inv_app hν hirr.1 hnf _ hmb hm
        refine ⟨ms, hmsb, hms, fun b hb y hy => hN y ?_⟩
        simp only [Term.nfVars, hnf, Bool.false_eq_true, ↓reduceIte, List.mem_flatMap]
        exact ⟨b, hb, hy⟩
      | true =>
        -- a constant has no arguments
        rcases hs.sum hnf hirr.1 with hU | hconst
        case inr =>
          have hnil : args = [] := List.length_eq_zero_iff.1 (hconst _ (by simpa using hf))
          subst hnil
          exact ⟨[], by simp, rfl, by simp⟩
        -- `f` is a sum symbol: its two arguments have normal forms as values, and are parts
        -- of the value
        have hall : ∀ b ∈ args, ∀ y ∈ b.vars, IsNormal sig (ρ y) := by
          intro b hb y hy
          refine hN y ?_
          simp only [Term.nfVars, hnf, ↓reduceIte, Term.varsList_eq, List.mem_flatMap]
          exact ⟨b, hb, hy⟩
        obtain ⟨a1, a2, rfl⟩ : ∃ a1 a2, args = [a1, a2] := by
          have hlen : args.length = 2 := hU.arity _ (by simpa using hf)
          match args, hlen with
          | [a1, a2], _ => exact ⟨a1, a2, rfl⟩
        have h1 := Term.isNormal_ev hs.natsyms ρ a1 (hda a1 (by simp)) (hall a1 (by simp))
          (fun y hy => hS y (by simp [Term.vars_app, hy]))
        have h2 := Term.isNormal_ev hs.natsyms ρ a2 (hda a2 (by simp)) (hall a2 (by simp))
          (fun y hy => hS y (by simp [Term.vars_app, hy]))
        obtain ⟨u1, u2, hu1, hu2, e1, e2⟩ := hU.parts hν h1 h2 hmb (by simpa using hm)
        refine ⟨[u1, u2], by simp [hu1, hu2], by simp [e1, e2], fun b hb y hy =>
          hall b hb y (Term.nfVars_sub_vars b y hy)⟩
    obtain ⟨ms, hmsb, hms, hNa⟩ := hargs
    simp only [Term.vars_app, List.mem_flatMap] at hx
    obtain ⟨a, ha, hxa⟩ := hx
    have hia : Term.irreducible sig a = true := irreducibleList_mem hirr.2 ha
    have hda : Term.declared sig a = true := hda a ha
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem ha
    have hlen : ms.length = args.length := by
      have := congrArg List.length hms; simpa using this.symm
    refine ih _ ha hda hia (hNa _ ha)
      (fun y hy => hS y (by simp only [Term.vars_app, List.mem_flatMap]; exact ⟨_, ha, hy⟩))
      ⟨ms[k]'(by omega), hmsb _ (List.getElem_mem _), ?_⟩ x hxa
    have := congrArg (fun l => l[k]?) hms
    simp only [List.getElem?_map, List.getElem?_eq_getElem hk,
      List.getElem?_eq_getElem (show k < ms.length by omega), Option.map_some, Option.some.injEq] at this
    exact this
where
  irreducibleList_mem {ts : List TheoryTerm} (h : Term.irreducibleList sig ts = true) {a : TheoryTerm}
      (ha : a ∈ ts) : Term.irreducible sig a = true := by
    induction ts with
    | nil => simp at ha
    | cons t ts ih =>
      simp only [Term.irreducibleList, Bool.and_eq_true] at h
      rcases List.mem_cons.1 ha with rfl | ha
      · exact h.1
      · exact ih h.2 ha

end Consequences

end TamarinDyLean
