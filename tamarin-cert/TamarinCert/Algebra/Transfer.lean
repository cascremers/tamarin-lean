/-
  Reading terms of `tamarin-algebra` as theory terms, for the
  transfer of the library's statements to the semantics (`variants_transfer`,
  `unify_transfer`, `Cert/Algebra/Modulo.lean`).

  `tterm` reads a term of the library as a term of a rule; the message of the term is the
  instance of its theory term (`tterm_inst`). `Typed`: the reading of names and symbols
  agrees with the sorts. `RowOk` is what the reading of the values of an answer needs. Lists
  in correspondence are the library's `Aligned`, with its lemmas (`Aligned.of_forall`,
  `Aligned.mono`, …); `aligned_comp` composes two correspondences under maps.
-/
import TamarinCert.Algebra.Steps
import Tamarin.Semantics.Lemmas

namespace Tamarin.Cert.Algebra

open Tamarin.Semantics Tamarin.Replay.Algebra
open TamarinAlgebra (HasSort EquivB Variable Substitution Subsort SortId)
open TamarinAlgebra.Rewriting (ruleRoot Reduces Normal NormalForm StepModulo Aligned Observed
  CompleteVariants Normalized)

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

variable {FN PN : Type} [DecidableEq FN] [DecidableEq PN]
variable {s : TamarinAlgebra.Signature}

/-! ## Reading a term as a theory term -/

/-- A term of the library as a term of a rule: `c` gives the text of a name (a quoted
    constant), `vn` the variable. -/
def tterm (n : Symbols s) (c : s.Atom → String) (vn : Variable → Var) : TamarinAlgebra.Term s → TheoryTerm
  | .var v => .var (vn v)
  | .atom a => .pub (c a)
  | .free f args => .app (n.free f) (List.ofFn fun i => tterm n c vn (args i))
  | .comm f a b => .app (n.comm f) [tterm n c vn a, tterm n c vn b]
  | .ac f a b => .app (n.ac f) [tterm n c vn a, tterm n c vn b]

/-- The message of a term is the instance of its theory term, if the names are read as the
    constants of their texts. -/
theorem tterm_inst [PubConst PN] (n : Names FN PN s) (c : s.Atom → String) (vn : Variable → Var)
    (ρ : Variable → Msg FN PN) (σ : GSubst FN PN) : ∀ {t : TamarinAlgebra.Term s},
    Atoms (fun a => n.atom a = .pub (PubConst.const (c a))) t → (∀ v, t.Occurs v → ρ v = σ (vn v)) →
    n.term ρ t = (tterm n.toSymbols c vn t).inst σ := by
  intro t
  induction t with
  | var v => exact fun _ h => h v rfl
  | atom a => exact fun h _ => h
  | free f args ih =>
    intro ha hv
    simp only [Names.term, tterm, Term.inst_app, List.map_ofFn, Function.comp_def]
    congr 2
    funext i
    exact ih i (ha i) (fun v hv' => hv v ⟨i, hv'⟩)
  | comm _ _ _ ia ib | ac _ _ _ ia ib =>
    intro ha hv
    simp only [Names.term, tterm, Term.inst_app, List.map_cons, List.map_nil]
    rw [ia ha.1 (fun v hv' => hv v (.inl hv')), ib ha.2 (fun v hv' => hv v (.inr hv'))]

/-! ## Sorts -/

/-- The reading of names and symbols agrees with the sorts: a name of sort *fresh* is a
    fresh value, a name of sort *pub* a public constant, every name is a message over the
    signature, every symbol is a declared symbol with a result of sort *msg*, and the C and
    AC symbols are binary. -/
structure Typed (n : Names FN PN s) (sig : Signature) : Prop where
  atomFresh : ∀ a, s.atomSort a = .fresh → ∃ k, n.atom a = .fresh k
  atomPub : ∀ a, s.atomSort a = .pub → ∃ p, n.atom a = .pub p
  atomBuilt : ∀ a, (n.atom a).Built sig
  free : ∀ f, sig.hasSym (n.free f) (s.arity f) = true
  out : ∀ f, s.outputSort f = .msg
  comm : ∀ f : s.CSym, sig.hasSym (n.comm f) 2 = true
  ac : ∀ f : s.ACSym, sig.hasSym (n.ac f) 2 = true
  cOut : ∀ f, s.cSort f = .msg
  acOut : ∀ f, s.acSort f = .msg

/-! ## Lists in correspondence -/

/-- Two correspondences through a middle list give one between the images of the outer
    lists. -/
theorem aligned_comp {α β γ δ ε : Type} {P : α → β → Prop} {Q : β → γ → Prop} {W : δ → ε → Prop}
    {f : γ → δ} {g : α → ε} :
    ∀ {l : List α} {us : List β} {vs : List γ}, Aligned P l us → Aligned Q us vs →
    (∀ a u v, a ∈ l → v ∈ vs → P a u → Q u v → W (f v) (g a)) → Aligned W (vs.map f) (l.map g)
  | [], [], [], _, _, _ => trivial
  | [], [], _ :: _, _, h, _ => h.elim
  | [], _ :: _, _, h, _, _ => h.elim
  | _ :: _, [], _, h, _, _ => h.elim
  | _ :: _, _ :: _, [], _, h, _ => h.elim
  | a :: l, u :: us, v :: vs, h1, h2, h =>
    ⟨h a u v (by simp) (by simp) h1.1 h2.1,
      aligned_comp h1.2 h2.2 (fun a u v ha hv => h a u v (by simp [ha]) (by simp [hv]))⟩

/-! ## The values of an answer -/

/-- The values of a row can be read as theory terms with the variable names `vn`: the names
    are quoted constants, different variables get different names, and a variable has the
    sort *msg*, *fresh* or *pub* of its name. -/
structure RowOk [PubConst PN] (n : Names FN PN s) (c : s.Atom → String) (vn : Variable → Var)
    (vals : List (TamarinAlgebra.Term s)) : Prop where
  atoms : ∀ t ∈ vals, Atoms (fun a => n.atom a = .pub (PubConst.const (c a))) t
  inj : ∀ t ∈ vals, ∀ t' ∈ vals, ∀ v w, t.Occurs v → t'.Occurs w → vn v = vn w → v = w
  sorts : ∀ t ∈ vals, ∀ v, t.Occurs v → (v.sort = .msg ∧ (vn v).sort = .msg) ∨
    (v.sort = .fresh ∧ (vn v).sort = .fresh) ∨ (v.sort = .pub ∧ (vn v).sort = .pub)

end Tamarin.Cert.Algebra
