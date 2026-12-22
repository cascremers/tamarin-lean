import TamarinShared.DHExtras
/-
  The normaliser decides the equational theory of the built-in `diffie-hellman`.

  Tamarin's built-in `diffie-hellman` adds exponentiation `x^y` and an abelian group of
  exponents with the product `x*y`, the inverse `inv(x)` and the unit `1`. The Tamarin book
  states its equations (`Semantics.dhEqs`, `Tamarin/Semantics/BuiltinEquationalTheories.lean`):

    `x*(y*z) = (x*y)*z`      `x*y = y*x`
    `(x^y)^z = x^(y*z)`      `x^1 = x`      `x*1 = x`      `x*inv(x) = 1`
    `DH_neutral^x = DH_neutral`

  In a theory's data `x^y` is `exp(x, y)`, `x*y` is `mult(x, y)` and `1` is `one`. The model
  computes with normal forms (`dhApp`, `Semantics/Term.lean`): an element of the group is the
  map from its atoms to their exponents, printed as `a*a*inv(b*c)` with sorted factors, and
  exponentiation is folded. This file proves that these normal forms decide the equations
  (`val_eq_iff_eqE_dh`, and `eval_eq_iff_eqE_dh` for `GTerm`):

    `t.val sig fv pv = u.val sig fv pv ↔ EqE sig.equations t u`

  for messages `t`, `u` whose products have two arguments (`Semantics.Term.DHBinary`; every message
  built from the signature is one, `Semantics.Msg.Built.dhBinary`). The hypotheses on the signature
  are those of `val_eq_iff_eqE_ms` (`NormaliseMultiset.lean`), with `diffie-hellman` in the
  place of `multiset`: the theory's own equations are subterm-convergent and confluent as
  rewriting on terms, and they mention none of the symbols `exp`, `mult`, `inv`, `one` and
  `DH_neutral` (`Signature.dhFree`, decidable). `DHSig sig` collects the hypotheses other than
  confluence (`Signature.dhSig`). The direction from right to left holds for all messages
  (`val_respects_dh`), and the direction from left to right does not need confluence
  (`eqE_of_val_eq_dh`).
  The model normalises with the rules of the signature, which may include derived rules, and
  `sig.equations` has the theory's equations without them. The theorem therefore asks that the
  derived rules follow from the equations (`Signature.derivedFollow`,
  `Equations/DerivedRules.lean`), which holds by evaluation for a signature without derived
  rules.

  The proof follows the one for multisets.

  Part 1 does not depend on Diffie-Hellman. It fixes a list `acs` of associative-commutative
  symbols whose applications the model keeps flat, here `mult`. A message is canonical
  (`Flat.Canon`) when each application of such a symbol `c` is a chain `c(x1, c(x2, …))` of
  at least two elements that are not applications of `c`. `Semantics.Term.flat` is the value of a
  message without normalisation, except that chains are flattened. It is injective on
  canonical messages (`Flat.Canon.flat_inj`), and the theory's equations match canonical
  messages through it as they match terms (`Flat.findSome?_flat`).

  Part 2 derives the identities of an abelian group from the book's equations, as lemmas
  about `EqE`: `inv(inv(x)) = x`, `inv(x*y) = inv(x)*inv(y)`, `inv(1) = 1`, and the
  cancellation of common factors in a quotient of two products (`EqE.quot_perm`).

  Part 3 is specific to Diffie-Hellman. For canonical arguments, a product, an inverse and a
  power have a canonical message whose `flat` is the value that `dhApp` computes, and which
  equals the application modulo the equations if all products have two arguments
  (`canon_mult`, `canon_inv`, `canon_exp`).

  Part 4 is the induction over messages (`exists_canon_dh`): every message `t` has a canonical
  message `m`, irreducible for the theory's equations, with `t.val = m.flat`, and `t` equals
  `m` modulo the equations if its products have two arguments. So equal values give equal
  canonical messages, and messages that are equal modulo the equations. Conversely, each
  instance of an equation has equal values on both sides: for the equations of Diffie-Hellman
  (`val_dhEquations`) because a value is in normal form at every node (`DHC`,
  `ProtocolProofs/DHNormal.lean`) and a product depends only on the exponents of its atoms
  (`mkMult_eq_of_fw`, `Equations/TermLemmas.lean`); for the theory's own equations
  (`val_rule_dh`) by confluence, as for multisets. A canonical message of a value is its own
  value (`val_eq_flat`), so a value that is a node can be taken apart: its arguments are
  values of messages (`val_node_args`, `inv_app_dh`).
-/
import TamarinDyLean.Equations.NormaliseXor
import TamarinDyLean.ProtocolProofs.DHNormal
import Tamarin.Semantics.BuiltinEquationalTheories

set_option linter.unusedSectionVars false

namespace Tamarin

open Semantics

open DY

variable {FN PN : Type} [DecidableEq FN] [DecidableEq PN]

/-! # Part 1: canonical messages for symbols that the model keeps flat -/

/-! ## Equations that do not mention given symbols

  `EquationTerm.avoids S p` says that the term `p` mentions none of the function symbols `S`
  (`NormaliseXor.lean`). -/

/-- An application avoids `S` when its symbol is not in `S` and its arguments avoid `S`. -/
theorem Semantics.EquationTerm.avoids_app' {S : List String} {g : String} {ps : List EquationTerm} (h : EquationTerm.avoids S (.app g ps) = true) :
    g ∉ S ∧ EquationTerm.avoidsList S ps = true := by
  simpa [EquationTerm.avoids] using h

namespace Flat

/-! ## Properties preserved by matching, instantiation and root rewriting

  A property `P` of messages that holds of an application of a symbol outside `S` iff it holds
  of its arguments is preserved by matching and instantiating patterns that avoid `S`, and so
  by root rewriting with equations that avoid `S`. -/

section Preserve

variable (S : List String) (P : Semantics.Msg FN PN → Prop)

/-- `P` holds of an application of a symbol outside `S` iff it holds of its arguments. -/
structure AppClosed : Prop where
  app : ∀ f args, f ∉ S → (∀ a ∈ args, P a) → P (.app f args)
  args : ∀ f args, f ∉ S → P (.app f args) → ∀ a ∈ args, P a

variable {S P}

mutual
theorem gmatch_pres (hP : AppClosed S P) : ∀ (p : EquationTerm) (t : Semantics.Msg FN PN) (s s' : MatchSubst FN PN),
    p.avoids S = true → gmatch p t s = some s' → P t → (∀ q ∈ s, P q.2) → ∀ q ∈ s', P q.2
  | .var n, t, s, s', _, h, ht, hs => by
    simp only [gmatch] at h
    split at h
    · split at h
      · cases h; exact hs
      · cases h
    · cases h
      intro q hq
      rcases List.mem_cons.1 hq with rfl | hq
      · exact ht
      · exact hs q hq
  | .app g ps, .app f ts, s, s', hu, h, ht, hs => by
    simp only [gmatch] at h
    split at h
    · next hgf =>
      subst hgf
      obtain ⟨hg, hps⟩ := EquationTerm.avoids_app' hu
      exact gmatchs_pres hP ps ts s s' hps h (hP.args _ _ hg ht) hs
    · cases h
  | .app _ _, .fresh _, _, _, _, h, _, _ => by simp [gmatch] at h
  | .app _ _, .pub _, _, _, _, h, _, _ => by simp [gmatch] at h
theorem gmatchs_pres (hP : AppClosed S P) : ∀ (ps : List EquationTerm) (ts : List (Semantics.Msg FN PN)) (s s' : MatchSubst FN PN),
    EquationTerm.avoidsList S ps = true → gmatchs ps ts s = some s' → (∀ t ∈ ts, P t) → (∀ q ∈ s, P q.2) →
      ∀ q ∈ s', P q.2
  | [], [], s, s', _, h, _, hs => by simp only [gmatchs, Option.some.injEq] at h; subst h; exact hs
  | p :: ps, t :: ts, s, s', hu, h, ht, hs => by
    simp only [EquationTerm.avoidsList, Bool.and_eq_true] at hu
    simp only [gmatchs] at h
    cases h1 : gmatch p t s with
    | none => rw [h1] at h; cases h
    | some s1 =>
      rw [h1] at h
      exact gmatchs_pres hP ps ts s1 s' hu.2 h (fun x hx => ht x (List.mem_cons_of_mem _ hx))
        (gmatch_pres hP p t s s1 hu.1 h1 (ht t (by simp)) hs)
  | [], _ :: _, _, _, _, h, _, _ => by simp [gmatchs] at h
  | _ :: _, [], _, _, _, h, _, _ => by simp [gmatchs] at h
end

theorem inst_pres (hP : AppClosed S P) (θ : Nat → Semantics.Msg FN PN) (hθ : ∀ n, P (θ n)) :
    ∀ p : EquationTerm, p.avoids S = true → P (p.inst θ) := by
  intro p
  induction p using EquationTerm.ind with
  | hvar n => intro _; simp only [EquationTerm.inst_var]; exact hθ n
  | happ g ps ih =>
    intro hu
    obtain ⟨hg, hps⟩ := EquationTerm.avoids_app' hu
    rw [EquationTerm.inst_app]
    refine hP.app _ _ hg ?_
    intro a ha
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 ha
    exact ih p hp (EquationTerm.avoidsList_spec hps p hp)

theorem rootNf_pres (hP : AppClosed S P) (hbot : P bot) {R : List Equation}
    (hR : ∀ r ∈ R, r.lhs.avoids S = true ∧ r.rhs.avoids S = true) {f : String}
    {args : List (Semantics.Msg FN PN)} (hf : f ∉ S) (hargs : ∀ a ∈ args, P a) :
    P (rootNf R f args) := by
  unfold rootNf
  split
  · next t ht =>
    obtain ⟨r, hr, hrw⟩ := List.exists_of_findSome?_eq_some ht
    obtain ⟨g, ps, s, hlr, hs, rfl, -⟩ := Equation.grewrite?_some hrw
    have hlu := (hR r hr).1
    rw [hlr] at hlu
    have hsP : ∀ q ∈ s, P q.2 :=
      gmatchs_pres hP ps args [] s (EquationTerm.avoids_app' hlu).2 hs hargs (by simp)
    refine inst_pres hP s.fn ?_ r.rhs (hR r hr).2
    intro n
    unfold MatchSubst.fn
    cases hl : s.lookup n with
    | none => exact hbot
    | some v => exact hsP _ (lookup_mem_gen hl)
  · exact hP.app _ _ hf hargs

end Preserve

/-! ## Chains and canonical messages -/

/-- The message is an application of the symbol `c`. -/
def _root_.Tamarin.Semantics.Term.isApp (c : String) : Semantics.Msg FN PN → Bool
  | .app f _ => f == c
  | _ => false


/-- Canonical messages for the symbols `acs`: every application of a symbol `c` of `acs` is a
    chain of elements that are not applications of `c`, of a length other than one. -/
inductive Canon (acs : List String) : Semantics.Msg FN PN → Prop
  | fresh (n : FN) : Canon acs (.fresh n)
  | pub (p : PN) : Canon acs (.pub p)
  | app (f : String) (args : List (Semantics.Msg FN PN)) : f ∉ acs → (∀ a ∈ args, Canon acs a) →
      Canon acs (.app f args)
  | ac (c : String) (L : List (Semantics.Msg FN PN)) : c ∈ acs → L.length ≠ 1 → (∀ x ∈ L, Canon acs x) →
      (∀ x ∈ L, x.isApp c = false) → Canon acs (chain c L)

variable {acs : List String} {c : String}

theorem chain_cons {x : Semantics.Msg FN PN} {l : List (Semantics.Msg FN PN)} (h : l ≠ []) :
    chain c (x :: l) = .app c [x, chain c l] := by
  rcases l with _ | ⟨y, r⟩
  · exact absurd rfl h
  · rfl

theorem chain_isApp {L : List (Semantics.Msg FN PN)} (h : L.length ≠ 1) : (chain c L).isApp c = true := by
  rcases L with _ | ⟨x, _ | ⟨y, r⟩⟩
  · simp [chain, Semantics.Term.isApp]
  · simp at h
  · simp [chain, Semantics.Term.isApp]

/-- A chain of canonical elements that are not applications of `c` is canonical, if it has an
    element. -/
theorem canon_chain (hc : c ∈ acs) {L : List (Semantics.Msg FN PN)} (hne : L ≠ []) (h1 : ∀ x ∈ L, Canon acs x)
    (h2 : ∀ x ∈ L, x.isApp c = false) : Canon acs (chain c L) := by
  by_cases hlen : L.length = 1
  · obtain ⟨x, hx⟩ := List.length_eq_one_iff.1 hlen
    subst hx
    exact h1 x (by simp)
  · exact .ac c L hc hlen h1 h2

/-- Inversion: the arguments of a canonical application of a symbol outside `acs` are
    canonical. -/
theorem Canon.app_args {m : Semantics.Msg FN PN} (h : Canon acs m) {f : String} {args : List (Semantics.Msg FN PN)}
    (hm : m = .app f args) (hf : f ∉ acs) : ∀ a ∈ args, Canon acs a := by
  cases h with
  | fresh => cases hm
  | pub => cases hm
  | app g as hg ha => cases hm; exact ha
  | ac c L hc hl h1 h2 =>
    have := chain_isApp (c := c) hl
    rw [hm] at this
    simp only [Semantics.Term.isApp, beq_iff_eq] at this
    subst this
    exact absurd hc hf

theorem canon_bot (h : "⊥" ∉ acs) : Canon acs (bot : Semantics.Msg FN PN) := .app "⊥" [] h (by simp)

/-- A subterm of a canonical message is canonical. -/
theorem Canon.sub {m : Semantics.Msg FN PN} (h : Canon acs m) : ∀ {s : Semantics.Msg FN PN}, Sub s m → Canon acs s := by
  induction h with
  | fresh n => intro s hs; cases hs; exact .fresh n
  | pub p => intro s hs; cases hs; exact .pub p
  | app f args hf ha ih =>
    intro s hs
    cases hs with
    | refl => exact .app f args hf ha
    | arg hmem hsub => exact ih _ hmem hsub
  | ac c L hc hl h1 h2 ih =>
    clear hl
    induction L with
    | nil =>
      intro s hs
      cases hs with
      | refl => exact .ac c [] hc (by simp) (by simp) (by simp)
      | arg hmem _ => simp at hmem
    | cons x l ihl =>
      rcases l with _ | ⟨y, r⟩
      · intro s hs
        exact ih x (by simp) hs
      · intro s hs
        simp only [chain] at hs
        cases hs with
        | refl => exact .ac c (x :: y :: r) hc (by simp) h1 h2
        | arg hmem hsub =>
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
          rcases hmem with rfl | rfl
          · exact ih _ (by simp) hsub
          · exact ihl (fun z hz => h1 z (List.mem_cons_of_mem _ hz)) (fun z hz => h2 z (List.mem_cons_of_mem _ hz))
              (fun z hz => ih z (List.mem_cons_of_mem _ hz)) hsub

/-- The elements of a chain are subterms of it. -/
theorem sub_chain : ∀ {L : List (Semantics.Msg FN PN)} {x : Semantics.Msg FN PN}, x ∈ L →
    Sub x (chain c L)
  | [y], x, h => by simp only [List.mem_singleton] at h; subst h; exact .refl _
  | y :: z :: r, x, h => by
    simp only [chain]
    rcases List.mem_cons.1 h with rfl | h
    · exact .arg (by simp) (.refl _)
    · exact .arg (a := chain c (z :: r)) (by simp) (sub_chain h)

/-! ## Irreducible chains -/

section Rules

variable {R : List Equation} {S : List String}

/-- The left-hand sides of the equations are applications of symbols outside `S`. -/
def LhsNot (S : List String) (R : List Equation) : Prop := ∀ r ∈ R, ∃ g ps, r.lhs = .app g ps ∧ g ∉ S

theorem LhsNot.app (hl : LhsNot S R) : ∀ r ∈ R, ∃ g ps, r.lhs = .app g ps := by
  intro r hr
  obtain ⟨g, ps, h, -⟩ := hl r hr
  exact ⟨g, ps, h⟩

/-- No equation rewrites an application of a symbol of `S` at the root. -/
theorem grewrite?_none (hl : LhsNot S R) {f : String} (hf : f ∈ S) (args : List (Semantics.Msg FN PN)) :
    ∀ r ∈ R, r.grewrite? f args = none := by
  intro r hr
  obtain ⟨g, ps, h, hg⟩ := hl r hr
  unfold Equation.grewrite?
  rw [h]
  have : g ≠ f := fun e => hg (e ▸ hf)
  simp [this]

/-- An application of a symbol of `S` to irreducible arguments is irreducible. -/
theorem irreducible_sym (hl : LhsNot S R) {f : String} (hf : f ∈ S) {args : List (Semantics.Msg FN PN)}
    (hargs : ∀ a ∈ args, Irreducible R a) : Irreducible R (.app f args) :=
  irreducible_app hl.app (grewrite?_none hl hf args) hargs

theorem irreducible_chain (hl : LhsNot S R) (hc : c ∈ S) :
    ∀ {L : List (Semantics.Msg FN PN)}, (∀ x ∈ L, Irreducible R x) → Irreducible R (chain c L)
  | [], _ => irreducible_sym hl hc (by simp)
  | [x], h => h x (by simp)
  | x :: y :: r, h => by
    simp only [chain]
    refine irreducible_sym hl hc ?_
    intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · exact h a (by simp)
    · exact irreducible_chain hl hc (fun z hz => h z (List.mem_cons_of_mem _ hz))

end Rules

/-! ## Values -/

section Values

variable [Bytes.Def] [Bytes.Has AppF]
variable [Bytes.Has Literal.BytesPart.Functor] [Bytes.Has Random.BytesPart.Functor]
variable {fv : FN → Bytes} {pv : PN → Bytes}

/-- The value of a message without normalisation, except that the applications of the symbols
    `acs` are flattened (their elements are not sorted): on a canonical message, the value it
    has as a normal form. (`unionArgsN f b` is the list of the arguments of `b` if `b` is an
    application of `f`, and `[b]` otherwise.) -/
def _root_.Tamarin.Semantics.Term.flat (acs : List String) (fv : FN → Bytes) (pv : PN → Bytes) :
    Semantics.Msg FN PN → Bytes
  | .fresh n => fv n
  | .pub p => pv p
  | .app f args =>
    if f ∈ acs then node f ((args.map (fun a => a.flat acs fv pv)).flatMap (unionArgsN f))
    else node f (args.map (fun a => a.flat acs fv pv))

theorem flat_app {f : String} (hf : f ∉ acs) (args : List (Semantics.Msg FN PN)) :
    (Semantics.Term.app f args).flat acs fv pv = node f (args.map (Semantics.Term.flat acs fv pv)) := by
  simp [Semantics.Term.flat, hf]

theorem flat_ac {f : String} (hf : f ∈ acs) (args : List (Semantics.Msg FN PN)) :
    (Semantics.Term.app f args).flat acs fv pv =
      node f ((args.map (Semantics.Term.flat acs fv pv)).flatMap (unionArgsN f)) := by
  simp [Semantics.Term.flat, hf]

theorem unionArgsN_flat_of_not_app (hd : AtomEmbedding fv pv) {m : Semantics.Msg FN PN}
    (h : m.isApp c = false) : unionArgsN c (m.flat acs fv pv) = [m.flat acs fv pv] := by
  cases m using Semantics.Msg.cases with
  | fresh n => simp only [Semantics.Term.flat]; exact unionArgsN_of_none (hd.fv_app n)
  | pub p => simp only [Semantics.Term.flat]; exact unionArgsN_of_none (hd.pv_app p)
  | app f args =>
    simp only [Semantics.Term.isApp, beq_eq_false_iff_ne] at h
    by_cases hf : f ∈ acs
    · rw [flat_ac hf]; exact unionArgsN_node h
    · rw [flat_app hf]; exact unionArgsN_node h

theorem unionArgsN_flat_chain (hd : AtomEmbedding fv pv) (hc : c ∈ acs) :
    ∀ {L : List (Semantics.Msg FN PN)}, (∀ x ∈ L, x.isApp c = false) →
      unionArgsN c ((chain c L).flat acs fv pv) = L.map (Semantics.Term.flat acs fv pv)
  | [], _ => by simp [chain, flat_ac hc, unionArgsN_self]
  | [x], h => by simp only [chain]; rw [unionArgsN_flat_of_not_app hd (h x (by simp))]; rfl
  | x :: y :: r, h => by
    simp only [chain]
    rw [flat_ac hc, unionArgsN_self]
    simp only [List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [unionArgsN_flat_of_not_app hd (h x (by simp)),
      unionArgsN_flat_chain hd hc (L := y :: r) (fun z hz => h z (List.mem_cons_of_mem _ hz))]
    rfl

/-- The value of a chain is the node of the values of its elements. -/
theorem flat_chain (hd : AtomEmbedding fv pv) (hc : c ∈ acs) {L : List (Semantics.Msg FN PN)}
    (hL : ∀ x ∈ L, x.isApp c = false) (hlen : L.length ≠ 1) :
    (chain c L).flat acs fv pv = node c (L.map (Semantics.Term.flat acs fv pv)) := by
  match L, hL, hlen with
  | [], _, _ => simp [chain, flat_ac hc]
  | [x], _, h => simp at h
  | x :: y :: r, hL, _ =>
    have := unionArgsN_flat_chain (acs := acs) hd hc hL
    simp only [chain] at this ⊢
    rw [flat_ac hc, unionArgsN_self] at this
    rw [flat_ac hc, this]

theorem view_flat_app {f : String} (hf : f ∉ acs) (args : List (Semantics.Msg FN PN)) :
    ((Semantics.Term.app f args).flat acs fv pv).view? AppF = some ⟨f, args.map (Semantics.Term.flat acs fv pv)⟩ := by
  rw [flat_app hf]; exact node_view _ _

theorem view_flat_chain (hd : AtomEmbedding fv pv) (hc : c ∈ acs) {L : List (Semantics.Msg FN PN)}
    (hL : ∀ x ∈ L, x.isApp c = false) (hlen : L.length ≠ 1) :
    ((chain c L).flat acs fv pv).view? AppF = some ⟨c, L.map (Semantics.Term.flat acs fv pv)⟩ := by
  rw [flat_chain hd hc hL hlen]; exact node_view _ _

/-- **On canonical messages, `flat` is injective.** -/
theorem Canon.flat_inj (hd : AtomEmbedding fv pv) {a : Semantics.Msg FN PN} (ha : Canon acs a) :
    ∀ {b : Semantics.Msg FN PN}, Canon acs b → a.flat acs fv pv = b.flat acs fv pv → a = b := by
  induction ha with
  | fresh n =>
    intro b hb h
    cases hb with
    | fresh m => simp only [Semantics.Term.flat] at h; rw [hd.fv_inj _ _ h]
    | pub p => simp only [Semantics.Term.flat] at h; exact absurd h (hd.fv_pv n p)
    | app g args hg _ =>
      have := congrArg (fun b => b.view? AppF) h
      simp only [view_flat_app hg] at this; simp [Semantics.Term.flat, hd.fv_app] at this
    | ac c L hc hl _ hu =>
      have := congrArg (fun b => b.view? AppF) h
      simp only [view_flat_chain hd hc hu hl] at this; simp [Semantics.Term.flat, hd.fv_app] at this
  | pub p =>
    intro b hb h
    cases hb with
    | fresh m => simp only [Semantics.Term.flat] at h; exact absurd h.symm (hd.fv_pv m p)
    | pub q => simp only [Semantics.Term.flat] at h; rw [hd.pv_inj _ _ h]
    | app g args hg _ =>
      have := congrArg (fun b => b.view? AppF) h
      simp only [view_flat_app hg] at this; simp [Semantics.Term.flat, hd.pv_app] at this
    | ac c L hc hl _ hu =>
      have := congrArg (fun b => b.view? AppF) h
      simp only [view_flat_chain hd hc hu hl] at this; simp [Semantics.Term.flat, hd.pv_app] at this
  | app f args hf _ ih =>
    intro b hb h
    have h' := congrArg (fun b => b.view? AppF) h
    simp only [view_flat_app hf] at h'
    cases hb with
    | fresh m => simp [Semantics.Term.flat, hd.fv_app] at h'
    | pub q => simp [Semantics.Term.flat, hd.pv_app] at h'
    | app g args' hg hargs' =>
      simp only [view_flat_app hg, Option.some.injEq, AppF.mk.injEq] at h'
      obtain ⟨rfl, hm⟩ := h'
      rw [map_inj_of_mem (fun x hx y hy e => ih x hx hy e) hargs' hm]
    | ac c L hc hl _ hu =>
      simp only [view_flat_chain hd hc hu hl, Option.some.injEq, AppF.mk.injEq] at h'
      exact absurd (h'.1 ▸ hc) hf
  | ac c L hc hl _ hu ih =>
    intro b hb h
    have h' := congrArg (fun b => b.view? AppF) h
    simp only [view_flat_chain hd hc hu hl] at h'
    cases hb with
    | fresh m => simp [Semantics.Term.flat, hd.fv_app] at h'
    | pub q => simp [Semantics.Term.flat, hd.pv_app] at h'
    | app g args' hg _ =>
      simp only [view_flat_app hg, Option.some.injEq, AppF.mk.injEq] at h'
      exact absurd (h'.1 ▸ hc) hg
    | ac c' L' hc' hl' hcan' hu' =>
      simp only [view_flat_chain hd hc' hu' hl', Option.some.injEq, AppF.mk.injEq] at h'
      obtain ⟨rfl, hm⟩ := h'
      rw [map_inj_of_mem (fun x hx y hy e => ih x hx hy e) hcan' hm]

/-- **Taking a value apart.** If the value of a canonical message is a node of a symbol
    outside `acs`, the message is an application of that symbol, and the arguments of the node
    are the values of its arguments. -/
theorem Canon.of_flat_node (hd : AtomEmbedding fv pv) {m : Semantics.Msg FN PN} (h : Canon acs m) {f : String}
    {bs : List Bytes} (hf : f ∉ acs) (hm : m.flat acs fv pv = node f bs) :
    ∃ args, m = .app f args ∧ bs = args.map (Semantics.Term.flat acs fv pv) ∧ ∀ a ∈ args, Canon acs a := by
  have h' := congrArg (fun b => b.view? AppF) hm
  simp only [node_view] at h'
  cases h with
  | fresh n => simp [Semantics.Term.flat, hd.fv_app] at h'
  | pub p => simp [Semantics.Term.flat, hd.pv_app] at h'
  | app g args hg ha =>
    simp only [view_flat_app hg, Option.some.injEq, AppF.mk.injEq] at h'
    obtain ⟨rfl, rfl⟩ := h'
    exact ⟨args, rfl, rfl, ha⟩
  | ac c L hc hl _ hu =>
    simp only [view_flat_chain hd hc hu hl, Option.some.injEq, AppF.mk.injEq] at h'
    exact absurd (h'.1 ▸ hc) hf

/-! ### Matching canonical messages through `flat` -/

/-- A substitution of messages as one of values, through `flat`. -/
def smapFlat (acs : List String) (fv : FN → Bytes) (pv : PN → Bytes) (s : MatchSubst FN PN) : Subst :=
  s.map (fun p => (p.1, p.2.flat acs fv pv))

theorem lookup_smapFlat (s : MatchSubst FN PN) (n : Nat) :
    (smapFlat acs fv pv s).lookup n = (s.lookup n).map (Semantics.Term.flat acs fv pv) :=
  lookup_map_snd _ s n

variable {S : List String}

theorem canon_appClosed (hS : ∀ c ∈ acs, c ∈ S) : AppClosed S (Canon (FN := FN) (PN := PN) acs) where
  app _ _ hf h := .app _ _ (fun hc => hf (hS _ hc)) h
  args _ _ hf h := h.app_args rfl (fun hc => hf (hS _ hc))

mutual
theorem matchEquationTerm_flat (hd : AtomEmbedding fv pv) (hS : ∀ c ∈ acs, c ∈ S) :
    ∀ (p : EquationTerm) (t : Semantics.Msg FN PN) (s : MatchSubst FN PN),
    p.avoids S = true → Canon acs t → (∀ q ∈ s, Canon acs q.2) →
    matchEquationTerm p (t.flat acs fv pv) (smapFlat acs fv pv s) = (gmatch p t s).map (smapFlat acs fv pv)
  | .var n, t, s, _, ht, hs => by
    simp only [matchEquationTerm, gmatch, lookup_smapFlat]
    cases hl : s.lookup n with
    | none => simp [smapFlat]
    | some v =>
      have hv : Canon acs v := hs _ (lookup_mem_gen hl)
      by_cases h : v = t
      · subst h; simp
      · have : v.flat acs fv pv ≠ t.flat acs fv pv := fun e => h (hv.flat_inj hd ht e)
        simp [h, this]
  | .app g ps, t, s, hu, ht, hs => by
    obtain ⟨hg, hps⟩ := EquationTerm.avoids_app' hu
    cases t using Semantics.Msg.cases with
    | pub p => simp [matchEquationTerm, gmatch, Semantics.Term.flat, hd.pv_app]
    | fresh n => simp [matchEquationTerm, gmatch, Semantics.Term.flat, hd.fv_app]
    | app f ts =>
      by_cases hf : f ∈ acs
      · have h1 : f ≠ g := fun e => hg (hS _ (e ▸ hf))
        have h2 : g ≠ f := fun e => h1 e.symm
        simp only [matchEquationTerm, gmatch, flat_ac hf, node_view, h1, h2, ↓reduceIte, Option.map_none]
      · simp only [matchEquationTerm, gmatch, flat_app hf, node_view]
        by_cases h : g = f
        · subst h
          simp [matchEquationTerms_flat hd hS ps ts s hps (ht.app_args rfl hf) hs]
        · have : f ≠ g := fun e => h e.symm
          simp [h, this]
theorem matchEquationTerms_flat (hd : AtomEmbedding fv pv) (hS : ∀ c ∈ acs, c ∈ S) :
    ∀ (ps : List EquationTerm) (ts : List (Semantics.Msg FN PN)) (s : MatchSubst FN PN),
    EquationTerm.avoidsList S ps = true → (∀ t ∈ ts, Canon acs t) → (∀ q ∈ s, Canon acs q.2) →
    matchEquationTerms ps (ts.map (Semantics.Term.flat acs fv pv)) (smapFlat acs fv pv s) =
      (gmatchs ps ts s).map (smapFlat acs fv pv)
  | [], [], s, _, _, _ => by simp [matchEquationTerms, gmatchs]
  | p :: ps, t :: ts, s, hu, ht, hs => by
    simp only [EquationTerm.avoidsList, Bool.and_eq_true] at hu
    simp only [matchEquationTerms, gmatchs, List.map_cons, matchEquationTerm_flat hd hS p t s hu.1 (ht t (by simp)) hs]
    cases h1 : gmatch p t s with
    | none => simp
    | some s1 =>
      have hs1 := gmatch_pres (canon_appClosed hS) p t s s1 hu.1 h1 (ht t (by simp)) hs
      simp [matchEquationTerms_flat hd hS ps ts s1 hu.2 (fun x hx => ht x (by simp [hx])) hs1]
  | [], _ :: _, _, _, _, _ => by simp [matchEquationTerms, gmatchs]
  | _ :: _, [], _, _, _, _ => by simp [matchEquationTerms, gmatchs]
end

mutual
theorem instEquationTerm_flat (hS : ∀ c ∈ acs, c ∈ S) : ∀ (s : MatchSubst FN PN) (p : EquationTerm), p.avoids S = true →
    instEquationTerm (smapFlat acs fv pv s) p = (p.inst s.fn).flat acs fv pv
  | s, .var n, _ => by
    simp only [instEquationTerm, EquationTerm.inst_var, lookup_smapFlat, MatchSubst.fn]
    cases s.lookup n <;> simp [bot, Semantics.Term.flat]
  | s, .app g ps, hu => by
    obtain ⟨hg, hps⟩ := EquationTerm.avoids_app' hu
    have hg' : g ∉ acs := fun hc => hg (hS _ hc)
    simp only [instEquationTerm, EquationTerm.inst_app, flat_app hg', instEquationTerms_flat hS s ps hps, List.map_map]
    rfl
theorem instEquationTerms_flat (hS : ∀ c ∈ acs, c ∈ S) : ∀ (s : MatchSubst FN PN) (ps : List EquationTerm),
    EquationTerm.avoidsList S ps = true →
    instEquationTerms (smapFlat acs fv pv s) ps = ps.map (fun p => (p.inst s.fn).flat acs fv pv)
  | s, [], _ => by simp [instEquationTerms]
  | s, p :: ps, hu => by
    simp only [EquationTerm.avoidsList, Bool.and_eq_true] at hu
    simp [instEquationTerms, instEquationTerm_flat hS s p hu.1, instEquationTerms_flat hS s ps hu.2]
end

theorem rewrite?_flat (hd : AtomEmbedding fv pv) (hS : ∀ c ∈ acs, c ∈ S) {r : Equation}
    (hr : r.lhs.avoids S = true ∧ r.rhs.avoids S = true) (f : String)
    {args : List (Semantics.Msg FN PN)} (hargs : ∀ a ∈ args, Canon acs a) :
    r.rewrite? f (args.map (Semantics.Term.flat acs fv pv)) =
      (r.grewrite? f args).map (Semantics.Term.flat acs fv pv) := by
  unfold Equation.rewrite? Equation.grewrite?
  have hl := hr.1
  cases h : r.lhs using EquationTerm.cases with
  | var n => rfl
  | app g ps =>
    rw [h] at hl
    by_cases hg : g = f
    · have := matchEquationTerms_flat hd hS ps args [] (EquationTerm.avoids_app' hl).2 hargs (by simp)
      simp only [smapFlat, List.map_nil] at this
      simp only [hg, ↓reduceIte, this]
      cases gmatchs ps args [] with
      | none => rfl
      | some s => exact congrArg some (instEquationTerm_flat hS s r.rhs hr.2)
    · simp [hg]

/-- **The equations rewrite canonical messages through `flat` as they rewrite terms**: the first
    equation that matches the values of canonical arguments at the root is the first that
    matches the arguments, with the value of its result. -/
theorem findSome?_flat (hd : AtomEmbedding fv pv) (hS : ∀ c ∈ acs, c ∈ S) {R : List Equation}
    (hR : ∀ r ∈ R, r.lhs.avoids S = true ∧ r.rhs.avoids S = true) (f : String)
    {args : List (Semantics.Msg FN PN)} (hargs : ∀ a ∈ args, Canon acs a) :
    R.findSome? (fun r => r.rewrite? f (args.map (Semantics.Term.flat acs fv pv))) =
      (R.findSome? (fun r => r.grewrite? f args)).map (Semantics.Term.flat acs fv pv) :=
  findSome?_congr_map (fun r hr => rewrite?_flat hd hS (hR r hr) f hargs)

end Values

end Flat

/-- The product `a*b`, the inverse `inv(a)`, the unit `1` and the power `a^b`, as messages. -/
local notation:70 a:70 " ⋆ " b:71 => Semantics.Term.app "mult" [a, b]
local notation:max a:max "⁻¹" => Semantics.Term.app "inv" [a]
local notation "𝟙" => Semantics.Term.app "one" []
local notation:75 a:76 " ^^ " b:75 => Semantics.Term.app "exp" [a, b]

/-- The atoms of a message are subterms of it, and not products. -/
theorem dhPN_spec : ∀ (m x : Semantics.Msg FN PN), x ∈ m.dhPN.1 ∨ x ∈ m.dhPN.2 →
    Sub x m ∧ x.isApp "mult" = false := by
  intro m
  induction m using Semantics.Msg.ind with
  | hpub p => intro x hx; simp [Semantics.Term.dhPN] at hx; subst hx; exact ⟨.refl _, rfl⟩
  | hfresh n => intro x hx; simp [Semantics.Term.dhPN] at hx; subst hx; exact ⟨.refl _, rfl⟩
  | happ f args ih =>
    intro x hx
    by_cases h1 : f = "mult"
    · subst h1
      rw [dhPN_mult] at hx
      simp only [List.mem_flatMap] at hx
      rcases hx with ⟨a, ha, hx⟩ | ⟨a, ha, hx⟩
      · exact ⟨.arg ha (ih a ha x (.inl hx)).1, (ih a ha x (.inl hx)).2⟩
      · exact ⟨.arg ha (ih a ha x (.inr hx)).1, (ih a ha x (.inr hx)).2⟩
    by_cases h2 : f = "inv" ∧ args.length = 1
    · obtain ⟨rfl, hlen⟩ := h2
      obtain ⟨y, rfl⟩ := List.length_eq_one_iff.1 hlen
      rw [dhPN_inv] at hx
      have := ih y (by simp) x hx.symm
      exact ⟨.arg (by simp) this.1, this.2⟩
    by_cases h3 : f = "one" ∧ args.length = 0
    · obtain ⟨rfl, hlen⟩ := h3
      obtain rfl := List.length_eq_zero_iff.1 hlen
      simp [dhPN_one] at hx
    · rw [dhPN_atom h1 h2 h3] at hx
      simp only [List.mem_singleton, List.not_mem_nil, or_false] at hx
      subst hx
      exact ⟨.refl _, by simp [Semantics.Term.isApp, h1]⟩


/-! ## Lists -/

theorem exists_map_of_forall {α β : Type} {f : α → β} {Q : α → Prop} :
    ∀ {ys : List β}, (∀ y ∈ ys, ∃ x, Q x ∧ f x = y) → ∃ xs : List α, xs.map f = ys ∧ ∀ x ∈ xs, Q x
  | [], _ => ⟨[], rfl, by simp⟩
  | y :: ys, h => by
    obtain ⟨x, hx, rfl⟩ := h y (by simp)
    obtain ⟨xs, rfl, hxs⟩ := exists_map_of_forall (ys := ys) (fun z hz => h z (List.mem_cons_of_mem _ hz))
    exact ⟨x :: xs, rfl, by simpa using ⟨hx, hxs⟩⟩

theorem count_map_of_inj {α β : Type} [DecidableEq α] [DecidableEq β] {f : α → β} {a : α} :
    ∀ {l : List α}, (∀ x ∈ l, f x = f a → x = a) → (l.map f).count (f a) = l.count a
  | [], _ => rfl
  | x :: l, h => by
    rw [List.map_cons, List.count_cons, List.count_cons,
      count_map_of_inj (l := l) (fun z hz => h z (List.mem_cons_of_mem _ hz))]
    by_cases hx : x = a
    · subst hx; simp
    · have : f x ≠ f a := fun e => hx (h x (by simp) e)
      simp [hx, this]

/-- Lists whose images under `f` are permutations of each other are permutations of each
    other, if `f` is injective on their elements. -/
theorem perm_of_map_perm {α β : Type} [DecidableEq α] [DecidableEq β] {f : α → β} {l1 l2 : List α}
    (hinj : ∀ x ∈ l1 ++ l2, ∀ y ∈ l1 ++ l2, f x = f y → x = y) (h : (l1.map f).Perm (l2.map f)) :
    l1.Perm l2 := by
  rw [List.perm_iff_count]
  intro a
  by_cases ha : a ∈ l1 ++ l2
  · rw [← count_map_of_inj (f := f) (l := l1) (fun x hx e => hinj x (by simp [hx]) a ha e),
      ← count_map_of_inj (f := f) (l := l2) (fun x hx e => hinj x (by simp [hx]) a ha e)]
    exact h.count_eq _
  · simp only [List.mem_append, not_or] at ha
    rw [List.count_eq_zero_of_not_mem ha.1, List.count_eq_zero_of_not_mem ha.2]

/-! ## The factors of the value of a message -/

section Factors

variable [Bytes.Def] [Bytes.Has AppF]
variable [Bytes.Has Literal.BytesPart.Functor] [Bytes.Has Random.BytesPart.Functor]
variable {fv : FN → Bytes} {pv : PN → Bytes} {acs : List String}

/-- What the Diffie-Hellman lemmas assume of the symbols `acs` that are kept flat: the
    product is one of them, and the other symbols of Diffie-Hellman are not. -/
structure DHFlat (acs : List String) : Prop where
  mult : "mult" ∈ acs
  inv : "inv" ∉ acs
  one : "one" ∉ acs
  exp : "exp" ∉ acs
  neutral : "DH_neutral" ∉ acs

theorem dhFlat_mult : DHFlat ["mult"] := by constructor <;> decide

/-- The exponent of an atom in a list of atoms with exponent `1` and a list of atoms with
    exponent `-1`. -/
theorem fw_signed (P N : List Bytes) (β : Bytes) :
    fw (P.map (fun a => (a, (1 : Int))) ++ N.map (fun a => (a, (-1 : Int)))) β =
      (P.count β : Int) - (N.count β : Int) := by
  rw [fw_append]
  have h1 : ∀ l : List Bytes, fw (l.map (fun a => (a, (1 : Int)))) β = (l.count β : Int) := by
    intro l
    induction l with
    | nil => simp [fw]
    | cons x l ih =>
      rw [List.map_cons, fw_cons, ih, List.count_cons]
      by_cases hx : x = β <;> simp [hx] <;> omega
  have h2 : ∀ l : List Bytes, fw (l.map (fun a => (a, (-1 : Int)))) β = - (l.count β : Int) := by
    intro l
    induction l with
    | nil => simp [fw]
    | cons x l ih =>
      rw [List.map_cons, fw_cons, ih, List.count_cons]
      by_cases hx : x = β <;> simp [hx] <;> omega
  rw [h1, h2]; omega

theorem dhFactors_inv_junk {xs : List Bytes} (h : xs.length ≠ 1) :
    dhFactors (node "inv" xs) = [(node "inv" xs, 1)] := by
  rw [dhFactors_node]
  unfold dhBody
  simp only [show ¬ ("inv" = "one" ∧ xs = []) by simp, show ¬ ("inv" = "mult") by decide, ↓reduceIte]
  split
  · simp at h
  · rfl

theorem dhFactors_one_junk {xs : List Bytes} (h : xs ≠ []) :
    dhFactors (node "one" xs) = [(node "one" xs, 1)] := by
  rw [dhFactors_node]
  unfold dhBody
  simp only [h, and_false, ↓reduceIte, show ¬ ("one" = "mult") by decide, show ¬ ("one" = "inv") by decide]

/-- The factors of the elements of a product are those of the product. -/
theorem flatMap_dhFactors_unionArgsN (l : List Bytes) :
    (l.flatMap (unionArgsN "mult")).flatMap dhFactors = l.flatMap dhFactors := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [List.flatMap_cons, List.flatMap_append, ih, List.flatMap_cons]
    congr 1
    unfold unionArgsN
    cases hv : x.view? AppF with
    | none => simp
    | some v =>
      simp only
      split
      · rename_i hs
        have hx := eq_node_of_view' hv
        rw [hs] at hx
        rw [hx, dhFactors_mult]
      · simp

/-- **The exponents of the value of a message are those of its atoms**: the exponent of an
    atom is the number of its occurrences as a factor, minus the number of its occurrences
    under an inverse. -/
theorem fw_flat (hd : AtomEmbedding fv pv) (hacs : DHFlat acs) : ∀ (m : Semantics.Msg FN PN) (β : Bytes),
    fw (dhFactors (m.flat acs fv pv)) β =
      ((m.dhPN.1.map (Semantics.Term.flat acs fv pv)).count β : Int) -
        ((m.dhPN.2.map (Semantics.Term.flat acs fv pv)).count β : Int) := by
  intro m
  induction m using Semantics.Msg.ind with
  | hpub p =>
    intro β
    simp only [Semantics.Term.dhPN, Semantics.Term.flat, dhFactors_of_none (hd.pv_app p), List.map_cons, List.map_nil,
      fw_cons, List.count_cons, List.count_nil]
    by_cases hx : pv p = β <;> simp [hx, fw]
  | hfresh n =>
    intro β
    simp only [Semantics.Term.dhPN, Semantics.Term.flat, dhFactors_of_none (hd.fv_app n), List.map_cons, List.map_nil,
      fw_cons, List.count_cons, List.count_nil]
    by_cases hx : fv n = β <;> simp [hx, fw]
  | happ f args ih =>
    intro β
    have hatom : ∀ x : Bytes, dhFactors x = [(x, 1)] →
        fw (dhFactors x) β = (([x] : List Bytes).count β : Int) - (([] : List Bytes).count β : Int) := by
      intro x hx
      rw [hx, fw_cons, List.count_cons]
      by_cases hxb : x = β <;> simp [hxb, fw]
    by_cases h1 : f = "mult"
    · subst h1
      rw [dhPN_mult, Flat.flat_ac hacs.mult, dhFactors_mult, flatMap_dhFactors_unionArgsN]
      have key : ∀ l : List (Semantics.Msg FN PN), (∀ a ∈ l, a ∈ args) →
          fw ((l.map (Semantics.Term.flat acs fv pv)).flatMap dhFactors) β =
            (((l.flatMap fun a => a.dhPN.1).map (Semantics.Term.flat acs fv pv)).count β : Int) -
              (((l.flatMap fun a => a.dhPN.2).map (Semantics.Term.flat acs fv pv)).count β : Int) := by
        intro l
        induction l with
        | nil => intro _; simp [fw]
        | cons a l ihl =>
          intro hl
          simp only [List.map_cons, List.flatMap_cons, fw_append, List.map_append, List.count_append]
          rw [ih a (hl a (by simp)) β, ihl (fun z hz => hl z (List.mem_cons_of_mem _ hz))]
          push_cast
          omega
      exact key args (fun _ h => h)
    by_cases h2 : f = "inv" ∧ args.length = 1
    · obtain ⟨rfl, hlen⟩ := h2
      obtain ⟨y, rfl⟩ := List.length_eq_one_iff.1 hlen
      rw [dhPN_inv, Flat.flat_app hacs.inv]
      simp only [List.map_cons, List.map_nil]
      rw [dhFactors_inv1, fw_map_neg, ih y (by simp) β]
      omega
    by_cases h3 : f = "one" ∧ args.length = 0
    · obtain ⟨rfl, hlen⟩ := h3
      obtain rfl := List.length_eq_zero_iff.1 hlen
      rw [dhPN_one, Flat.flat_app hacs.one]
      simp [dhFactors_one, fw]
    · rw [dhPN_atom h1 h2 h3]
      simp only [List.map_cons, List.map_nil]
      apply hatom
      by_cases hf : f ∈ acs
      · rw [Flat.flat_ac hf]
        exact dhFactors_atom_of_not_dh (fun h => by
          rcases h with h | h | h
          · exact h1 h
          · exact hacs.inv (h ▸ hf)
          · exact hacs.one (h ▸ hf))
      · rw [Flat.flat_app hf]
        by_cases hi : f = "inv"
        · subst hi
          exact dhFactors_inv_junk (by simpa using fun h => h2 ⟨rfl, h⟩)
        by_cases ho : f = "one"
        · subst ho
          exact dhFactors_one_junk (by simpa using fun h => h3 ⟨rfl, by simp [h]⟩)
        exact dhFactors_atom_of_not_dh (fun h => by
          rcases h with h | h | h
          · exact h1 h
          · exact hi h
          · exact ho h)

/-- The exponents of the factors of a list of values of messages. -/
theorem fw_flatMap_flat (hd : AtomEmbedding fv pv) (hacs : DHFlat acs) (L : List (Semantics.Msg FN PN)) (β : Bytes) :
    fw ((L.map (Semantics.Term.flat acs fv pv)).flatMap dhFactors) β =
      (((L.flatMap fun a => a.dhPN.1).map (Semantics.Term.flat acs fv pv)).count β : Int) -
        (((L.flatMap fun a => a.dhPN.2).map (Semantics.Term.flat acs fv pv)).count β : Int) := by
  induction L with
  | nil => simp [fw]
  | cons a l ih =>
    simp only [List.map_cons, List.flatMap_cons, fw_append, List.map_append, List.count_append]
    rw [fw_flat hd hacs a β, ih]
    push_cast
    omega

end Factors

/-! ## The normal form of an element of the group, as a message -/

section GroupMsg

theorem dhBinary_chain : ∀ {L : List (Semantics.Msg FN PN)}, L ≠ [] → (∀ x ∈ L, x.DHBinary) →
    (Flat.chain "mult" L).DHBinary
  | [], h, _ => absurd rfl h
  | [x], _, h => h x (by simp)
  | x :: y :: r, _, h => by
    simp only [Flat.chain]
    refine .app _ _ (fun _ => rfl) ?_
    intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · exact h a (by simp)
    · exact dhBinary_chain (by simp) (fun z hz => h z (List.mem_cons_of_mem _ hz))

/-- A property of the atoms that products and inverses keep holds of the normal form. -/
theorem groupMsg_ind (Q : Semantics.Msg FN PN → Prop) (le : Semantics.Msg FN PN → Semantics.Msg FN PN → Bool)
    {PS NS : List (Semantics.Msg FN PN)} (hat : ∀ x ∈ PS ++ NS, Q x ∧ x.isApp "mult" = false) (hone : Q 𝟙)
    (hchain : ∀ L : List (Semantics.Msg FN PN), L ≠ [] → (∀ x ∈ L, Q x ∧ x.isApp "mult" = false) →
      Q (Flat.chain "mult" L))
    (hinv : ∀ x, Q x → Q x⁻¹) : Q (groupMsg le PS NS) := by
  rcases PS with _ | ⟨x, l⟩ <;> rcases NS with _ | ⟨y, l'⟩
  · exact hone
  · show Q (Flat.chain "mult" (y :: l'))⁻¹
    exact hinv _ (hchain _ (by simp) (fun z hz => hat z (by simpa using hz)))
  · show Q (Flat.chain "mult" (x :: l))
    exact hchain _ (by simp) (fun z hz => hat z (by simpa using hz))
  · show Q (Flat.chain "mult" ((x :: l ++ [(Flat.chain "mult" (y :: l'))⁻¹]).mergeSort le))
    refine hchain _ (fun e => ?_) (fun z hz => ?_)
    · have := (List.mergeSort_perm (x :: l ++ [(Flat.chain "mult" (y :: l'))⁻¹]) le).length_eq
      rw [e] at this
      simp at this
    · rw [List.mem_mergeSort, List.mem_append] at hz
      rcases hz with hz | hz
      · exact hat z (List.mem_append_left _ hz)
      · simp only [List.mem_singleton] at hz
        subst hz
        exact ⟨hinv _ (hchain _ (by simp) (fun w hw => hat w (List.mem_append_right _ hw))), rfl⟩


variable [Bytes.Def] [Bytes.Has AppF]
variable [Bytes.Has Literal.BytesPart.Functor] [Bytes.Has Random.BytesPart.Functor]
variable {fv : FN → Bytes} {pv : PN → Bytes} {acs : List String}

/-- `dhOfFactors`, from the atoms with a positive and those with a negative exponent, each
    repeated as often as its exponent says. -/
def dhPrint (ps ns : List Bytes) : Bytes :=
  match ps, ns with
  | [], [] => node "one" []
  | ps, [] => prodOf ps
  | [], ns => node "inv" [prodOf ns]
  | ps, ns => node "mult" ((ps ++ [node "inv" [prodOf ns]]).mergeSort (fun a b => compare a b != .gt))

theorem dhOfFactors_eq_dhPrint (cs : List (Bytes × Int)) :
    dhOfFactors cs = dhPrint (expand cs (·.2 > 0)) (expand cs (·.2 < 0)) := rfl

theorem flat_chain_prodOf (hd : AtomEmbedding fv pv) (hacs : DHFlat acs) {L : List (Semantics.Msg FN PN)}
    (hne : L ≠ []) (hnm : ∀ x ∈ L, x.isApp "mult" = false) :
    (Flat.chain "mult" L).flat acs fv pv = prodOf (L.map (Semantics.Term.flat acs fv pv)) := by
  match L, hne, hnm with
  | [], h, _ => exact absurd rfl h
  | [x], _, _ => rfl
  | x :: y :: r, _, hnm => rw [Flat.flat_chain hd hacs.mult hnm (by simp)]; rfl

/-- **The value of the normal form** of two lists of atoms is what `dhOfFactors` prints for
    their values. -/
theorem flat_groupMsg (hd : AtomEmbedding fv pv) (hacs : DHFlat acs) {PS NS : List (Semantics.Msg FN PN)}
    (hnm : ∀ x ∈ PS ++ NS, x.isApp "mult" = false) :
    (groupMsg (fun a b => ule (a.flat acs fv pv) (b.flat acs fv pv)) PS NS).flat acs fv pv =
      dhPrint (PS.map (Semantics.Term.flat acs fv pv)) (NS.map (Semantics.Term.flat acs fv pv)) := by
  rcases PS with _ | ⟨x, l⟩ <;> rcases NS with _ | ⟨y, l'⟩
  · show (𝟙 : Semantics.Msg FN PN).flat acs fv pv = node "one" []
    rw [Flat.flat_app hacs.one]; rfl
  · show ((Flat.chain "mult" (y :: l'))⁻¹).flat acs fv pv =
      node "inv" [prodOf ((y :: l').map (Semantics.Term.flat acs fv pv))]
    rw [Flat.flat_app hacs.inv, List.map_cons, List.map_nil,
      flat_chain_prodOf hd hacs (by simp) (fun z hz => hnm z (by simpa using hz))]
  · show (Flat.chain "mult" (x :: l)).flat acs fv pv = prodOf ((x :: l).map (Semantics.Term.flat acs fv pv))
    exact flat_chain_prodOf hd hacs (by simp) (fun z hz => hnm z (by simpa using hz))
  · show (Flat.chain "mult" ((x :: l ++ [(Flat.chain "mult" (y :: l'))⁻¹]).mergeSort _)).flat acs fv pv =
      node "mult" (((x :: l).map (Semantics.Term.flat acs fv pv) ++
        [node "inv" [prodOf ((y :: l').map (Semantics.Term.flat acs fv pv))]]).mergeSort ule)
    have hmem : ∀ z ∈ (x :: l ++ [(Flat.chain "mult" (y :: l'))⁻¹]).mergeSort
        (fun a b => ule (a.flat acs fv pv) (b.flat acs fv pv)), z.isApp "mult" = false := by
      intro z hz
      rw [List.mem_mergeSort, List.mem_append] at hz
      rcases hz with hz | hz
      · exact hnm z (List.mem_append_left _ hz)
      · simp only [List.mem_singleton] at hz; subst hz; rfl
    rw [Flat.flat_chain hd hacs.mult hmem (by rw [List.length_mergeSort]; simp)]
    congr 1
    rw [List.map_mergeSort (f := Semantics.Term.flat acs fv pv) (s := ule) (fun _ _ _ _ => rfl)]
    congr 1
    simp only [List.map_append, List.map_cons, List.map_nil, Flat.flat_app hacs.inv]
    rw [flat_chain_prodOf hd hacs (by simp) (fun z hz => hnm z (List.mem_append_right _ hz))]
    rfl

end GroupMsg

/-! ## Products and inverses of canonical messages -/

section CanonDH

variable [Bytes.Def] [Bytes.Has AppF]
variable [Bytes.Has Literal.BytesPart.Functor] [Bytes.Has Random.BytesPart.Functor]
variable {fv : FN → Bytes} {pv : PN → Bytes} {acs : List String} {R : List Equation}

/-- **The quotient of two products of canonical atoms has a canonical normal form.** Its value
    is the normal form `dhOfFactors (dhCollect fs)` of every list of factors `fs` in which each
    atom has the exponent that it has in the quotient, and it equals the quotient modulo the
    equations. -/
theorem canon_quot (hd : AtomEmbedding fv pv) (hacs : DHFlat acs) (hl : Flat.LhsNot Signature.dhSyms R)
    {P N : List (Semantics.Msg FN PN)}
    (hPN : ∀ x ∈ P ++ N, Flat.Canon acs x ∧ Irreducible R x ∧ x.isApp "mult" = false) :
    ∃ m, Flat.Canon acs m ∧ Irreducible R m ∧
      (∀ fs : List (Bytes × Int),
        (∀ β, fw fs β = ((P.map (Semantics.Term.flat acs fv pv)).count β : Int) -
          ((N.map (Semantics.Term.flat acs fv pv)).count β : Int)) →
        m.flat acs fv pv = dhOfFactors (dhCollect fs)) ∧
      ((∀ x ∈ P ++ N, x.DHBinary) → m.DHBinary) ∧
      (∀ E : List Equation, (∀ r ∈ dhEquations, r ∈ E) → EqE E (quot P N) m) := by
  let F := Semantics.Term.flat acs fv pv
  let S : List (Bytes × Int) :=
    (P.map F).map (fun a => (a, (1 : Int))) ++ (N.map F).map (fun a => (a, (-1 : Int)))
  let C := dhCollect S
  have hS : ∀ β, fw S β = ((P.map F).count β : Int) - ((N.map F).count β : Int) := fw_signed _ _
  -- The atoms of the normal form are values of atoms of the quotient.
  have hatoms : ∀ q : (Bytes × Int) → Bool, ∀ y ∈ expand C q, ∃ x, x ∈ P ++ N ∧ F x = y := by
    intro q y hy
    obtain ⟨p, hp, hy⟩ := List.mem_flatMap.1 hy
    rw [List.eq_of_mem_replicate hy]
    have := mem_dhCollect (List.mem_filter.1 hp).1
    simp only [S, List.map_append, List.map_map, List.mem_append, List.mem_map, Function.comp] at this
    rcases this with ⟨x, hx, he⟩ | ⟨x, hx, he⟩
    · exact ⟨x, List.mem_append_left _ hx, he⟩
    · exact ⟨x, List.mem_append_right _ hx, he⟩
  obtain ⟨PS, hPS, hPSm⟩ := exists_map_of_forall (hatoms (·.2 > 0))
  obtain ⟨NS, hNS, hNSm⟩ := exists_map_of_forall (hatoms (·.2 < 0))
  have hall : ∀ x ∈ (P ++ NS) ++ (PS ++ N), x ∈ P ++ N := by
    intro x hx
    simp only [List.mem_append] at hx ⊢
    rcases hx with (hx | hx) | (hx | hx)
    · exact .inl hx
    · simpa using hNSm x hx
    · simpa using hPSm x hx
    · exact .inr hx
  -- The cross products have the same factors.
  have hperm : (P ++ NS).Perm (PS ++ N) := by
    apply perm_of_map_perm (f := F)
    · intro x hx y hy e
      exact (hPN x (hall x hx)).1.flat_inj hd (hPN y (hall y hy)).1 e
    · rw [List.map_append, List.map_append, List.perm_iff_count]
      intro β
      have h1 : fw C β = ((expand C (·.2 > 0)).count β : Int) - ((expand C (·.2 < 0)).count β : Int) :=
        fw_split C β
      have h2 : fw C β = fw S β := fw_dhCollect S β
      rw [hS] at h2
      rw [List.count_append, List.count_append, hPS, hNS]
      omega
  have hat : ∀ x ∈ PS ++ NS, x ∈ P ++ N := by
    intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · exact hPSm x hx
    · exact hNSm x hx
  have hnm : ∀ x ∈ PS ++ NS, x.isApp "mult" = false := fun x hx => (hPN x (hat x hx)).2.2
  refine ⟨groupMsg (fun a b => ule (F a) (F b)) PS NS, ?_, ?_, ?_, ?_, ?_⟩
  · exact groupMsg_ind (Flat.Canon acs) _ (fun x hx => ⟨(hPN x (hat x hx)).1, hnm x hx⟩)
      (.app "one" [] hacs.one (by simp))
      (fun L hne h => Flat.canon_chain hacs.mult hne (fun x hx => (h x hx).1) (fun x hx => (h x hx).2))
      (fun x hx => .app "inv" [x] hacs.inv (by simpa using hx))
  · exact groupMsg_ind (Irreducible R) _ (fun x hx => ⟨(hPN x (hat x hx)).2.1, hnm x hx⟩)
      (Flat.irreducible_sym hl (by decide) (by simp))
      (fun L _ h => Flat.irreducible_chain hl (by decide) (fun x hx => (h x hx).1))
      (fun x hx => Flat.irreducible_sym hl (by decide) (by simpa using hx))
  · intro fs hfs
    have hC : dhCollect fs = C :=
      canon_eq (dhCollect_canon _) (dhCollect_canon _) (fun β => by rw [fw_dhCollect, fw_dhCollect, hfs, hS])
    rw [hC, flat_groupMsg hd hacs hnm, hPS, hNS, dhOfFactors_eq_dhPrint]
  · intro hb
    exact groupMsg_ind Semantics.Term.DHBinary _ (fun x hx => ⟨hb x (hat x hx), hnm x hx⟩)
      (.app _ _ (fun h => absurd h (by decide)) (by simp))
      (fun L hne h => dhBinary_chain hne (fun x hx => (h x hx).1))
      (fun x hx => .app _ _ (fun h => absurd h (by decide)) (by simpa using hx))
  · intro E hE
    exact (EqE.quot_perm hE hperm).trans (EqE.quot_groupMsg hE _ PS NS)

/-- **A product of canonical messages** has a canonical message whose value is the one that
    `dhApp` computes, `mkMult`. A product of two messages equals it modulo the equations. -/
theorem canon_mult (hd : AtomEmbedding fv pv) (hacs : DHFlat acs) (hl : Flat.LhsNot Signature.dhSyms R)
    (L : List (Semantics.Msg FN PN)) (hL : ∀ a ∈ L, Flat.Canon acs a ∧ Irreducible R a) :
    ∃ m, Flat.Canon acs m ∧ Irreducible R m ∧
      m.flat acs fv pv = mkMult (L.map (Semantics.Term.flat acs fv pv)) ∧
      ∀ a b, L = [a, b] → a.DHBinary → b.DHBinary →
        m.DHBinary ∧ ∀ E : List Equation, (∀ r ∈ dhEquations, r ∈ E) → EqE E (a ⋆ b) m := by
  have hsub : ∀ x ∈ (L.flatMap fun a => a.dhPN.1) ++ (L.flatMap fun a => a.dhPN.2),
      ∃ a ∈ L, Sub x a ∧ x.isApp "mult" = false := by
    intro x hx
    simp only [List.mem_append, List.mem_flatMap] at hx
    rcases hx with ⟨a, ha, h⟩ | ⟨a, ha, h⟩
    · exact ⟨a, ha, dhPN_spec a x (.inl h)⟩
    · exact ⟨a, ha, dhPN_spec a x (.inr h)⟩
  obtain ⟨m, hc, hi, hflat, hbin, heq⟩ := canon_quot (fv := fv) (pv := pv) hd hacs hl
    (P := L.flatMap fun a => a.dhPN.1) (N := L.flatMap fun a => a.dhPN.2) (fun x hx => by
      obtain ⟨a, ha, hs, hnm⟩ := hsub x hx
      exact ⟨(hL a ha).1.sub hs, (hL a ha).2.sub hs, hnm⟩)
  refine ⟨m, hc, hi, ?_, ?_⟩
  · unfold mkMult
    exact hflat _ (fw_flatMap_flat hd hacs L)
  · rintro a b rfl ha hb
    refine ⟨hbin (fun x hx => ?_), fun E hE => ?_⟩
    · obtain ⟨c, hc', hs, -⟩ := hsub x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc'
      rcases hc' with rfl | rfl
      · exact ha.sub hs
      · exact hb.sub hs
    · have := heq E hE
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil] at this
      exact ((EqE.mul2 (EqE.dhPN hE ha) (EqE.dhPN hE hb)).trans (EqE.quot_mul hE _ _ _ _)).trans this

/-- **The inverse of a canonical message** has a canonical message whose value is the one that
    `dhApp` computes, `mkInv`, and the inverse equals it modulo the equations. -/
theorem canon_inv (hd : AtomEmbedding fv pv) (hacs : DHFlat acs) (hl : Flat.LhsNot Signature.dhSyms R)
    {a : Semantics.Msg FN PN} (ha : Flat.Canon acs a) (ia : Irreducible R a) :
    ∃ m, Flat.Canon acs m ∧ Irreducible R m ∧ m.flat acs fv pv = mkInv (a.flat acs fv pv) ∧
      (a.DHBinary → m.DHBinary ∧ ∀ E : List Equation, (∀ r ∈ dhEquations, r ∈ E) → EqE E a⁻¹ m) := by
  have hsub : ∀ x ∈ a.dhPN.2 ++ a.dhPN.1, Sub x a ∧ x.isApp "mult" = false := by
    intro x hx
    rcases List.mem_append.1 hx with h | h
    · exact dhPN_spec a x (.inr h)
    · exact dhPN_spec a x (.inl h)
  obtain ⟨m, hc, hi, hflat, hbin, heq⟩ := canon_quot (fv := fv) (pv := pv) hd hacs hl
    (P := a.dhPN.2) (N := a.dhPN.1) (fun x hx => ⟨ha.sub (hsub x hx).1, ia.sub (hsub x hx).1, (hsub x hx).2⟩)
  refine ⟨m, hc, hi, ?_, fun hb => ⟨hbin (fun x hx => hb.sub (hsub x hx).1), fun E hE => ?_⟩⟩
  · unfold mkInv
    exact hflat _ (fun β => by rw [fw_map_neg, fw_flat hd hacs a β]; omega)
  · exact ((EqE.inv1 (EqE.dhPN hE hb)).trans (EqE.quot_inv hE _ _)).trans (heq E hE)

/-! ## Powers of canonical messages -/

theorem mkExp_one (x : Bytes) : mkExp x (node "one" []) = x := by
  unfold mkExp; simp

theorem mkExp_neutral (e : Bytes) : mkExp (node "DH_neutral" []) e = node "DH_neutral" [] := by
  unfold mkExp
  split
  · rfl
  · simp only [view_node]

theorem mkExp_exp_node {b e0 e : Bytes} (he : e ≠ node "one" []) :
    mkExp (node "exp" [b, e0]) e =
      if mkMult [e0, e] = node "one" [] then b else node "exp" [b, mkMult [e0, e]] := by
  unfold mkExp
  simp only [he, ↓reduceIte, view_node]

/-- A power of a base that is neither a power nor `DH_neutral`, with an exponent other than
    `1`, is the node `exp(x, e)`. -/
theorem mkExp_other {x e : Bytes} (he : e ≠ node "one" [])
    (hx : ∀ c e1, x.view? AppF ≠ some ⟨"exp", [c, e1]⟩) (hn : x.view? AppF ≠ some ⟨"DH_neutral", []⟩) :
    mkExp x e = node "exp" [x, e] := by
  unfold mkExp
  simp only [he, ↓reduceIte]
  split
  · rename_i v hv
    split
    · rename_i hsym hargs
      exact absurd (by rw [hv]; cases v; simp_all) hn
    · rename_i b e0 hsym hargs
      exact absurd (by rw [hv]; cases v; simp_all) (hx b e0)
    · rfl
  · rfl

theorem Flat.Canon.eq_one (hd : AtomEmbedding fv pv) (hacs : DHFlat acs) {m : Semantics.Msg FN PN}
    (h : Flat.Canon acs m) (hm : m.flat acs fv pv = node "one" []) : m = 𝟙 := by
  obtain ⟨args, rfl, hbs, -⟩ := h.of_flat_node hd hacs.one hm
  cases args with
  | nil => rfl
  | cons _ _ => simp at hbs

theorem Flat.Canon.eq_neutral (hd : AtomEmbedding fv pv) (hacs : DHFlat acs) {m : Semantics.Msg FN PN}
    (h : Flat.Canon acs m) (hm : m.flat acs fv pv = node "DH_neutral" []) : m = .app "DH_neutral" [] := by
  obtain ⟨args, rfl, hbs, -⟩ := h.of_flat_node hd hacs.neutral hm
  cases args with
  | nil => rfl
  | cons _ _ => simp at hbs

theorem Flat.Canon.eq_exp (hd : AtomEmbedding fv pv) (hacs : DHFlat acs) {m : Semantics.Msg FN PN}
    (h : Flat.Canon acs m) {b e : Bytes} (hm : m.flat acs fv pv = node "exp" [b, e]) :
    ∃ mb me, m = mb ^^ me ∧ b = mb.flat acs fv pv ∧ e = me.flat acs fv pv ∧
      Flat.Canon acs mb ∧ Flat.Canon acs me := by
  obtain ⟨args, rfl, hbs, hc⟩ := h.of_flat_node hd hacs.exp hm
  match args, hbs, hc with
  | [mb, me], hbs, hc =>
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hbs
    exact ⟨mb, me, rfl, hbs.1, hbs.2, hc mb (by simp), hc me (by simp)⟩

/-- **A power of canonical messages** has a canonical message whose value is the one that
    `dhApp` computes, `mkExp`, and the power equals it modulo the equations. -/
theorem canon_exp (hd : AtomEmbedding fv pv) (hacs : DHFlat acs) (hl : Flat.LhsNot Signature.dhSyms R)
    {a e : Semantics.Msg FN PN} (ha : Flat.Canon acs a) (ia : Irreducible R a) (he : Flat.Canon acs e)
    (ie : Irreducible R e) :
    ∃ m, Flat.Canon acs m ∧ Irreducible R m ∧
      m.flat acs fv pv = mkExp (a.flat acs fv pv) (e.flat acs fv pv) ∧
      (a.DHBinary → e.DHBinary →
        m.DHBinary ∧ ∀ E : List Equation, (∀ r ∈ dhEquations, r ∈ E) → EqE E (a ^^ e) m) := by
  have hexp : ∀ x y : Semantics.Msg FN PN, Flat.Canon acs x → Irreducible R x → Flat.Canon acs y → Irreducible R y →
      Flat.Canon acs (x ^^ y) ∧ Irreducible R (x ^^ y) ∧
        (x ^^ y).flat acs fv pv = node "exp" [x.flat acs fv pv, y.flat acs fv pv] ∧
        (x.DHBinary → y.DHBinary → (x ^^ y).DHBinary) := by
    intro x y hx ix hy iy
    exact ⟨.app "exp" _ hacs.exp (by simpa using ⟨hx, hy⟩),
      Flat.irreducible_sym hl (by decide) (by simpa using ⟨ix, iy⟩),
      by rw [Flat.flat_app hacs.exp]; rfl,
      fun bx bye => .app _ _ (fun h => absurd h (by decide)) (by simpa using ⟨bx, bye⟩)⟩
  by_cases h1 : e.flat acs fv pv = node "one" []
  · have := he.eq_one hd hacs h1
    subst this
    exact ⟨a, ha, ia, by rw [h1, mkExp_one], fun hb _ => ⟨hb, fun E hE => EqE.dh_exp_one hE a⟩⟩
  by_cases hN : a.flat acs fv pv = node "DH_neutral" []
  · have := ha.eq_neutral hd hacs hN
    subst this
    exact ⟨_, ha, ia, by rw [hN, mkExp_neutral], fun hb _ => ⟨hb, fun E hE => EqE.dh_neutral hE e⟩⟩
  by_cases hX : ∃ b e0, a.flat acs fv pv = node "exp" [b, e0]
  · obtain ⟨b, e0, hX⟩ := hX
    obtain ⟨mb, me0, rfl, rfl, rfl, hmb, hme0⟩ := ha.eq_exp hd hacs hX
    have imb : Irreducible R mb := ia.sub (.arg (by simp) (.refl _))
    have ime0 : Irreducible R me0 := ia.sub (.arg (by simp) (.refl _))
    obtain ⟨mE, hcE, hiE, hfE, hE2⟩ := canon_mult (fv := fv) (pv := pv) hd hacs hl [me0, e]
      (by simpa using ⟨⟨hme0, ime0⟩, he, ie⟩)
    simp only [List.map_cons, List.map_nil] at hfE
    rw [hX, mkExp_exp_node h1, ← hfE]
    have hbin : (mb ^^ me0).DHBinary → mb.DHBinary ∧ me0.DHBinary := fun hb =>
      ⟨hb.sub (.arg (by simp) (.refl _)), hb.sub (.arg (by simp) (.refl _))⟩
    by_cases h2 : mE.flat acs fv pv = node "one" []
    · have := hcE.eq_one hd hacs h2
      subst this
      refine ⟨mb, hmb, imb, by simp only [h2, ↓reduceIte], fun hba hbe => ?_⟩
      obtain ⟨-, heq⟩ := hE2 me0 e rfl (hbin hba).2 hbe
      exact ⟨(hbin hba).1, fun E hE => (EqE.dh_exp hE mb me0 e).trans
        ((EqE.exp2 (.refl _) (heq E hE)).trans (EqE.dh_exp_one hE mb))⟩
    · obtain ⟨hc, hi, hf, hb⟩ := hexp mb mE hmb imb hcE hiE
      refine ⟨mb ^^ mE, hc, hi, by simp only [h2, ↓reduceIte]; exact hf, fun hba hbe => ?_⟩
      obtain ⟨hbE, heq⟩ := hE2 me0 e rfl (hbin hba).2 hbe
      exact ⟨hb (hbin hba).1 hbE, fun E hE => (EqE.dh_exp hE mb me0 e).trans (EqE.exp2 (.refl _) (heq E hE))⟩
  · obtain ⟨hc, hi, hf, hb⟩ := hexp a e ha ia he ie
    refine ⟨a ^^ e, hc, hi, ?_, fun hba hbe => ⟨hb hba hbe, fun E _ => .refl _⟩⟩
    rw [hf, mkExp_other h1]
    · intro c e1 hv
      exact hX ⟨c, e1, by simpa using eq_node_of_view' hv⟩
    · intro hv
      exact hN (by simpa using eq_node_of_view' hv)

end CanonDH

/-! # Part 4: the normaliser decides the equations -/

/-! ## The hypotheses on the signature -/

/-- No equation of the theory mentions a symbol of Diffie-Hellman: `exp`, `mult`, `inv`, `one`
    or `DH_neutral` (decidable, e.g. by `decide`). -/
def Semantics.Signature.dhFree (sig : Signature) : Bool :=
  sig.rules.all fun r => r.lhs.avoids Signature.dhSyms && r.rhs.avoids Signature.dhSyms

/-- The equations of the theorem's hypotheses: subterm-convergent, and without the symbols of
    Diffie-Hellman. -/
structure DHRules (R : List Equation) : Prop where
  sc : ∀ r ∈ R, r.subtermConvergent R = true
  free : ∀ r ∈ R, r.lhs.avoids Signature.dhSyms = true ∧ r.rhs.avoids Signature.dhSyms = true

theorem DHRules.lhsNot {R : List Equation} (h : DHRules R) : Flat.LhsNot Signature.dhSyms R := by
  intro r hr
  obtain ⟨g, ps, hl⟩ := (Equation.subtermConvergent_spec (h.sc r hr)).1
  have := (h.free r hr).1
  rw [hl] at this
  exact ⟨g, ps, hl, (EquationTerm.avoids_app this).1⟩

/-- The signatures of the theorem: the built-in `diffie-hellman`, without `bilinear-pairing`,
    `multiset`, `xor` and user-defined AC symbols, and with equations as `DHRules` says. -/
structure DHSig (sig : Signature) : Prop where
  dh : sig.dh = true
  bp : sig.bp = false
  ms : sig.multiset = false
  xor : sig.xor = false
  ac : sig.ac = []
  nat : sig.nat = false
  rules : DHRules sig.rules

theorem Semantics.Signature.dhSig {sig : Signature} (hdh : sig.dh = true) (hbp : sig.bp = false)
    (hms : sig.multiset = false) (hxor : sig.xor = false) (hac : sig.ac = [])
    (hnat : sig.nat = false)
    (hsc : sig.subtermConvergent = true) (hfree : sig.dhFree = true) : DHSig sig where
  dh := hdh
  bp := hbp
  ms := hms
  xor := hxor
  ac := hac
  nat := hnat
  rules :=
    { sc := by simpa [Signature.subtermConvergent] using hsc
      free := fun r hr => by simpa using List.all_eq_true.1 hfree r hr }

/-- With the built-in `diffie-hellman` alone, the equations of the signature are those that
    the theory states and those of Diffie-Hellman. -/
theorem DHSig.equations {sig : Signature} (hs : DHSig sig) (r : Equation) :
    r ∈ sig.equations ↔ r ∈ sig.stated ++ dhEquations := by
  simp [Signature.equations, hs.dh, hs.bp, hs.ms,
    hs.xor, hs.ac, hs.nat, ← dhEqs_eq] <;> grind

/-- They generate the same equational theory as the rules of the signature with the equations
    of Diffie-Hellman, if the derived rules follow (`Signature.derivedFollow`,
    `Equations/DerivedRules.lean`). -/
theorem DHSig.eqE_equations {sig : Signature} (hs : DHSig sig) (hder : sig.derivedFollow = true)
    {a b : Semantics.Msg FN PN} : EqE sig.equations a b ↔ EqE (sig.rules ++ dhEquations) a b :=
  Signature.eqE_equations hder hs.equations

/-! ## Values of applications -/

section ValuesDH

variable [Bytes.Def] [Bytes.Has AppF]
variable [Bytes.Has Literal.BytesPart.Functor] [Bytes.Has Random.BytesPart.Functor]
variable {fv : FN → Bytes} {pv : PN → Bytes} {sig : Signature}

theorem app_dhSym (hs : DHSig sig) {f : String} (hf : f ∈ Signature.dhSyms) (args : List Bytes) :
    app sig f args = dhApp f args := by
  unfold app
  simp [hs.ms, hs.dh, hf]

theorem val_mult (hs : DHSig sig) (args : List (Semantics.Msg FN PN)) :
    (Semantics.Term.app "mult" args).val sig fv pv = mkMult (args.map (Semantics.Term.val sig fv pv)) := by
  simp only [Semantics.Term.val]
  rw [app_dhSym hs (by decide)]
  rfl

theorem val_inv (hs : DHSig sig) (a : Semantics.Msg FN PN) : a⁻¹.val sig fv pv = mkInv (a.val sig fv pv) := by
  simp only [Semantics.Term.val]
  rw [app_dhSym hs (by decide)]
  rfl

theorem val_exp (hs : DHSig sig) (a e : Semantics.Msg FN PN) :
    (a ^^ e).val sig fv pv = mkExp (a.val sig fv pv) (e.val sig fv pv) := by
  simp only [Semantics.Term.val]
  rw [app_dhSym hs (by decide)]
  rfl

theorem val_one (hs : DHSig sig) : (𝟙 : Semantics.Msg FN PN).val sig fv pv = node "one" [] := by
  simp only [Semantics.Term.val]
  rw [app_dhSym hs (by decide)]
  rfl

theorem val_neutral (hs : DHSig sig) :
    (Semantics.Term.app "DH_neutral" [] : Semantics.Msg FN PN).val sig fv pv = node "DH_neutral" [] := by
  simp only [Semantics.Term.val]
  rw [app_dhSym hs (by decide)]
  rfl

/-- `app` on the values of canonical messages, for a symbol other than those of
    Diffie-Hellman: the value of the root normal form. -/
theorem app_flat_dh (hd : AtomEmbedding fv pv) (hs : DHSig sig) {f : String} (hf : f ∉ Signature.dhSyms)
    {args : List (Semantics.Msg FN PN)} (hargs : ∀ a ∈ args, Flat.Canon ["mult"] a) :
    app sig f (args.map (Semantics.Term.flat ["mult"] fv pv)) = (rootNf sig.rules f args).flat ["mult"] fv pv := by
  have hm : f ∉ ["mult"] := fun h => hf (by simp at h; subst h; decide)
  have hcf : Signature.dhSyms.contains f = false := by simpa using hf
  unfold app rootNf
  simp only [hs.ms, hs.bp, hs.xor, hcf, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  rw [Flat.findSome?_flat hd (S := Signature.dhSyms) (by decide) hs.rules.free f hargs]
  cases sig.rules.findSome? (fun r => r.grewrite? f args) with
  | some t => rfl
  | none => simp [hs.ac, Flat.flat_app hm]

theorem rootNf_of_irreducible {R : List Equation} {f : String} {args : List (Semantics.Msg FN PN)}
    (h : Irreducible R (.app f args)) : rootNf R f args = .app f args := by
  unfold rootNf
  split
  · next t ht =>
    obtain ⟨r, hr, hrw⟩ := List.exists_of_findSome?_eq_some ht
    obtain ⟨_, _, s, _, _, rfl, hi⟩ := Equation.grewrite?_some hrw
    exact absurd (hi ▸ Step.root hr s.fn) (h _)
  · rfl

/-! ## Normal forms at every node -/

theorem mkMult_nil : mkMult [] = node "one" [] := by
  simp [mkMult, dhCollect, dhOfFactors]

theorem mkMult_mult_node (xs : List Bytes) : mkMult [node "mult" xs] = mkMult xs := by
  unfold mkMult
  simp [dhFactors_mult]

theorem mkMult_inv_node (y : Bytes) : mkMult [node "inv" [y]] = mkInv y := by
  unfold mkMult mkInv
  simp [dhFactors_inv1]

theorem mkMult_mkInv (x : Bytes) : mkMult [mkInv x] = mkInv x := by
  have hc : dhCollect (dhFactors (mkInv x)) = dhCollect ((dhFactors x).map fun (b, k) => (b, -k)) :=
    canon_eq (dhCollect_canon _) (dhCollect_canon _) (fun a => by rw [fw_dhCollect, fw_dhCollect, fw_mkInv, fw_map_neg])
  change dhOfFactors (dhCollect ([mkInv x].flatMap dhFactors)) = _
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
  exact congrArg dhOfFactors hc

theorem mkMult_eq_mkInv {xs : List Bytes} {y : Bytes}
    (h : ∀ a, fw (xs.flatMap dhFactors) a = - fw (dhFactors y) a) : mkMult xs = mkInv y :=
  (mkMult_eq_of_fw (ys := [mkInv y]) fun a => by
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, fw_mkInv]; exact h a).trans
    (mkMult_mkInv y)

theorem mkMult_one_right {x : Bytes} (hx : DHC x) : mkMult [x, node "one" []] = x :=
  (mkMult_eq_of_fw (ys := [x]) (fun a => by simp [dhFactors_one])).trans hx.mcanon

theorem mkMult_one_left {x : Bytes} (hx : DHC x) : mkMult [node "one" [], x] = x :=
  (mkMult_eq_of_fw (ys := [x]) (fun a => by simp [dhFactors_one])).trans hx.mcanon

theorem mkMult_assoc (x y z : Bytes) : mkMult [mkMult [x, y], z] = mkMult [x, mkMult [y, z]] :=
  mkMult_eq_of_fw (fun a => by
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, fw_append, fw_mkMult]; omega)

/-- `(x^y)^z = x^(y*z)` on values in normal form. -/
theorem mkExp_mkExp {x y z : Bytes} (hx : DHC x) (hy : DHC y) (hz : DHC z) :
    mkExp (mkExp x y) z = mkExp x (mkMult [y, z]) := by
  by_cases hy1 : y = node "one" []
  · subst hy1
    rw [mkExp_one, mkMult_one_left hz]
  by_cases hN : x = node "DH_neutral" []
  · subst hN
    rw [mkExp_neutral, mkExp_neutral, mkExp_neutral]
  by_cases hX : ∃ b e0, x = node "exp" [b, e0]
  · obtain ⟨b, e0, rfl⟩ := hX
    obtain ⟨hr, ha⟩ := DHC_node_iff.1 hx
    obtain ⟨hb1, hb2, -⟩ := hr.2 b e0 rfl rfl
    have he0 : DHC e0 := ha e0 (by simp)
    rw [mkExp_exp_node hy1]
    have hassoc := mkMult_assoc e0 y z
    by_cases c1 : mkMult [e0, y] = node "one" []
    · simp only [c1, ↓reduceIte]
      have hz' : mkMult [e0, mkMult [y, z]] = z := by rw [← hassoc, c1, mkMult_one_left hz]
      by_cases hz1 : z = node "one" []
      · subst hz1
        rw [mkExp_one, mkMult_one_right hy, mkExp_exp_node hy1]
        simp only [c1, ↓reduceIte]
      · by_cases cw : mkMult [y, z] = node "one" []
        · rw [cw, mkExp_one, mkExp_other hz1 hb1 hb2]
          rw [cw, mkMult_one_right he0] at hz'
          rw [hz']
        · rw [mkExp_exp_node cw, hz']
          simp only [hz1, ↓reduceIte]
          exact mkExp_other hz1 hb1 hb2
    · simp only [c1, ↓reduceIte]
      by_cases hz1 : z = node "one" []
      · subst hz1
        rw [mkExp_one, mkMult_one_right hy, mkExp_exp_node hy1]
        simp only [c1, ↓reduceIte]
      · rw [mkExp_exp_node hz1, hassoc]
        by_cases cw : mkMult [y, z] = node "one" []
        · rw [cw, mkExp_one, mkMult_one_right he0]
          have : e0 ≠ node "one" [] := (hr.2 b e0 rfl rfl).2.2
          simp only [this, ↓reduceIte]
        · rw [mkExp_exp_node cw]
  · have hx1 : ∀ c e1, x.view? AppF ≠ some ⟨"exp", [c, e1]⟩ := fun c e1 hv =>
      hX ⟨c, e1, by simpa using eq_node_of_view' hv⟩
    have hx2 : x.view? AppF ≠ some ⟨"DH_neutral", []⟩ := fun hv => hN (by simpa using eq_node_of_view' hv)
    rw [mkExp_other hy1 hx1 hx2]
    by_cases hz1 : z = node "one" []
    · subst hz1
      rw [mkExp_one, mkMult_one_right hy, mkExp_other hy1 hx1 hx2]
    · rw [mkExp_exp_node hz1]
      by_cases cw : mkMult [y, z] = node "one" []
      · simp only [cw, ↓reduceIte]; rw [mkExp_one]
      · simp only [cw, ↓reduceIte]; rw [mkExp_other cw hx1 hx2]

theorem dhc_appClosed :
    Flat.AppClosed Signature.dhSyms (fun m : Semantics.Msg FN PN => DHC (m.flat ["mult"] fv pv)) where
  app f args hf h := by
    have hm : f ∉ ["mult"] := fun h => hf (by simp at h; subst h; decide)
    rw [Flat.flat_app hm]
    refine DHC.node f _ ⟨fun hf' => absurd ?_ hf, fun _ _ _ hf' => absurd ?_ hf⟩ ?_
    · rcases hf' with rfl | rfl | rfl <;> decide
    · subst hf'; decide
    · intro a ha
      obtain ⟨m, hm', rfl⟩ := List.mem_map.1 ha
      exact h m hm'
  args f args hf h := by
    have hm : f ∉ ["mult"] := fun h => hf (by simp at h; subst h; decide)
    rw [Flat.flat_app hm] at h
    exact fun a ha => (DHC_node_iff.1 h).2 _ (List.mem_map_of_mem ha)

theorem dhBinary_appClosed : Flat.AppClosed Signature.dhSyms (Semantics.Term.DHBinary (FN := FN) (PN := PN)) where
  app f args hf h := .app f args (fun h' => absurd (by subst h'; decide) hf) h
  args f args _ h := by cases h with | app _ _ _ ha => exact ha

/-! ## Every message has a canonical normal form -/

/-- **Every message's value is the value of a canonical normal form** (`flat`). The value is in
    normal form at every node, and a message whose products have two arguments equals its
    canonical normal form modulo the equations. -/
theorem exists_canon_dh (hd : AtomEmbedding fv pv) (hs : DHSig sig) {E : List Equation}
    (hE1 : ∀ r ∈ sig.rules, r ∈ E) (hE2 : ∀ r ∈ dhEquations, r ∈ E) :
    ∀ t : Semantics.Msg FN PN, ∃ m, Flat.Canon ["mult"] m ∧ Irreducible sig.rules m ∧
      DHC (m.flat ["mult"] fv pv) ∧ t.val sig fv pv = m.flat ["mult"] fv pv ∧
      (t.DHBinary → m.DHBinary ∧ EqE E t m) := by
  have hl := hs.rules.lhsNot
  have hacs := dhFlat_mult
  have hS : ∀ c ∈ ["mult"], c ∈ Signature.dhSyms := by decide
  intro t
  induction t using Semantics.Msg.ind with
  | hpub p =>
    exact ⟨.pub p, .pub p, irreducible_atom hl.app (by simp),
      by simp only [Semantics.Term.flat]; exact .leaf _ (hd.pv_app p),
      by simp [Semantics.Term.val, Semantics.Term.flat], fun _ => ⟨.pub p, .refl _⟩⟩
  | hfresh n =>
    exact ⟨.fresh n, .fresh n, irreducible_atom hl.app (by simp),
      by simp only [Semantics.Term.flat]; exact .leaf _ (hd.fv_app n),
      by simp [Semantics.Term.val, Semantics.Term.flat], fun _ => ⟨.fresh n, .refl _⟩⟩
  | happ f args ih =>
    classical
    let g : Semantics.Msg FN PN → Semantics.Msg FN PN := fun a => if h : a ∈ args then Classical.choose (ih a h) else a
    have hg : ∀ a ∈ args, Flat.Canon ["mult"] (g a) ∧ Irreducible sig.rules (g a) ∧
        DHC ((g a).flat ["mult"] fv pv) ∧ a.val sig fv pv = (g a).flat ["mult"] fv pv ∧
        (a.DHBinary → (g a).DHBinary ∧ EqE E a (g a)) := by
      intro a ha
      simp only [g, ha, dite_true]
      exact Classical.choose_spec (ih a ha)
    have hcanon : ∀ m ∈ args.map g, Flat.Canon ["mult"] m := by
      intro m hm; obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hm; exact (hg a ha).1
    have hirr : ∀ m ∈ args.map g, Irreducible sig.rules m := by
      intro m hm; obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hm; exact (hg a ha).2.1
    have hdhc : ∀ m ∈ args.map g, DHC (m.flat ["mult"] fv pv) := by
      intro m hm; obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hm; exact (hg a ha).2.2.1
    have hdhc' : ∀ b ∈ (args.map g).map (Semantics.Term.flat ["mult"] fv pv), DHC b := by
      intro b hb; obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hb; exact hdhc m hm
    have hval : (Semantics.Term.app f args).val sig fv pv =
        app sig f ((args.map g).map (Semantics.Term.flat ["mult"] fv pv)) := by
      simp only [Semantics.Term.val, List.map_map]
      congr 1
      exact List.map_congr_left (fun a ha => (hg a ha).2.2.2.1)
    -- A message whose products have two arguments equals the application to the canonical arguments.
    have hcongr : (Semantics.Term.app f args).DHBinary →
        EqE E (.app f args) (.app f (args.map g)) ∧ ∀ m ∈ args.map g, m.DHBinary := by
      intro hb
      cases hb with
      | app _ _ _ hargs =>
        refine ⟨?_, ?_⟩
        · simpa using EqE.congr_args (E := E) f g [] args (fun a ha => ((hg a ha).2.2.2.2 (hargs a ha)).2)
        · intro m hm
          obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hm
          exact ((hg a ha).2.2.2.2 (hargs a ha)).1
    by_cases hf : f ∈ Signature.dhSyms
    · rw [app_dhSym hs hf] at hval
      by_cases hm : f = "mult"
      · subst hm
        obtain ⟨m, hc, hi, hfl, h2⟩ := canon_mult (fv := fv) (pv := pv) hd hacs hl (args.map g)
          (fun a ha => ⟨hcanon a ha, hirr a ha⟩)
        refine ⟨m, hc, hi, by rw [hfl]; exact DHC_mkMult hdhc', by rw [hval, hfl]; rfl, fun hb => ?_⟩
        obtain ⟨hcg, hbm⟩ := hcongr hb
        cases hb with
        | app _ _ hlen _ =>
          obtain ⟨a, b, rfl⟩ : ∃ a b, args = [a, b] := by
            match args, hlen rfl with
            | [a, b], _ => exact ⟨a, b, rfl⟩
          obtain ⟨hbin, heq⟩ := h2 (g a) (g b) rfl (hbm _ (by simp)) (hbm _ (by simp))
          exact ⟨hbin, hcg.trans (heq E hE2)⟩
      by_cases hi : ∃ x, f = "inv" ∧ args = [x]
      · obtain ⟨x, rfl, rfl⟩ := hi
        obtain ⟨m, hc, hi', hfl, h2⟩ := canon_inv (fv := fv) (pv := pv) hd hacs hl
          (hcanon (g x) (by simp)) (hirr (g x) (by simp))
        refine ⟨m, hc, hi', by rw [hfl]; exact DHC_mkInv (hdhc _ (by simp)), by rw [hval, hfl]; rfl,
          fun hb => ?_⟩
        obtain ⟨hcg, hbm⟩ := hcongr hb
        obtain ⟨hbin, heq⟩ := h2 (hbm _ (by simp))
        exact ⟨hbin, hcg.trans (heq E hE2)⟩
      by_cases he : ∃ x e, f = "exp" ∧ args = [x, e]
      · obtain ⟨x, e, rfl, rfl⟩ := he
        obtain ⟨m, hc, hi', hfl, h2⟩ := canon_exp (fv := fv) (pv := pv) hd hacs hl
          (hcanon (g x) (by simp)) (hirr (g x) (by simp)) (hcanon (g e) (by simp)) (hirr (g e) (by simp))
        refine ⟨m, hc, hi', by rw [hfl]; exact DHC_mkExp (hdhc _ (by simp)) (hdhc _ (by simp)),
          by rw [hval, hfl]; rfl, fun hb => ?_⟩
        obtain ⟨hcg, hbm⟩ := hcongr hb
        obtain ⟨hbin, heq⟩ := h2 (hbm _ (by simp)) (hbm _ (by simp))
        exact ⟨hbin, hcg.trans (heq E hE2)⟩
      · -- Any other application of a symbol of Diffie-Hellman is a node.
        have hi' : ∀ x, ¬ (f = "inv" ∧ (args.map g).map (Semantics.Term.flat ["mult"] fv pv) = [x]) := by
          rintro x ⟨rfl, hx⟩
          have := congrArg List.length hx
          simp only [List.length_map, List.length_cons, List.length_nil] at this
          obtain ⟨y, rfl⟩ := List.length_eq_one_iff.1 this
          exact hi ⟨y, rfl, rfl⟩
        have he' : ∀ x e, ¬ (f = "exp" ∧ (args.map g).map (Semantics.Term.flat ["mult"] fv pv) = [x, e]) := by
          rintro x e ⟨rfl, hx⟩
          have := congrArg List.length hx
          simp only [List.length_map, List.length_cons, List.length_nil] at this
          match args, this with
          | [y, z], _ => exact he ⟨y, z, rfl, rfl⟩
        have hm' : f ∉ ["mult"] := by simpa using hm
        rw [dhApp_other hm hi' he'] at hval
        refine ⟨.app f (args.map g), .app f _ hm' hcanon, Flat.irreducible_sym hl hf hirr, ?_, ?_, fun hb => ?_⟩
        · rw [Flat.flat_app hm']
          exact DHC.node f _ (rootOK_of_fallthrough hm hi' he') hdhc'
        · rw [hval, Flat.flat_app hm']
        · exact ⟨.app f _ (fun h => absurd h hm) (hcongr hb).2, (hcongr hb).1⟩
    · have happ := app_flat_dh hd hs hf hcanon
      have hnf : nf sig.rules (.app f (args.map g)) = rootNf sig.rules f (args.map g) := by
        rw [nf_app]
        congr 1
        conv => rhs; rw [← List.map_id (args.map g)]
        exact List.map_congr_left (fun m hm => nf_self_of_irreducible (hirr m hm))
      refine ⟨nf sig.rules (.app f (args.map g)), ?_, nf_irreducible hs.rules.sc _, ?_, ?_, fun hb => ?_⟩
      · rw [hnf]
        exact Flat.rootNf_pres (Flat.canon_appClosed hS) (Flat.canon_bot (by decide)) hs.rules.free hf hcanon
      · rw [hnf]
        refine Flat.rootNf_pres (P := fun m => DHC (m.flat ["mult"] fv pv)) dhc_appClosed ?_ hs.rules.free hf hdhc
        exact dhc_appClosed.app "⊥" [] (by decide) (by simp)
      · rw [hval, happ, hnf]
      · obtain ⟨hcg, hbm⟩ := hcongr hb
        refine ⟨?_, hcg.trans ((EqE.of_steps (nf_steps sig.rules _)).mono hE1)⟩
        rw [hnf]
        exact Flat.rootNf_pres dhBinary_appClosed (.app _ _ (fun h => absurd h (by decide)) (by simp))
          hs.rules.free hf hbm

/-- The value of every message is in normal form at every node. -/
theorem val_dhc (hd : AtomEmbedding fv pv) (hs : DHSig sig) (t : Semantics.Msg FN PN) : DHC (t.val sig fv pv) := by
  obtain ⟨m, -, -, hm, hv, -⟩ := exists_canon_dh (E := sig.rules ++ dhEquations) hd hs
    (fun _ h => List.mem_append_left _ h) (fun _ h => List.mem_append_right _ h) t
  rw [hv]; exact hm

/-! ## Each equation holds of the values -/

/-- **Each instance of an equation of Diffie-Hellman has equal values on both sides.** -/
theorem val_dhEquations (hd : AtomEmbedding fv pv) (hs : DHSig sig) {r : Equation} (hr : r ∈ dhEquations)
    (θ : Nat → Semantics.Msg FN PN) : (r.lhs.inst θ).val sig fv pv = (r.rhs.inst θ).val sig fv pv := by
  have hdhc := val_dhc (fv := fv) (pv := pv) hd hs
  simp only [dhEquations, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [EquationTerm.inst_var, EquationTerm.inst_app, List.map_cons, List.map_nil, val_mult hs, val_inv hs, val_exp hs, val_one hs,
      val_neutral hs]
  · exact (mkMult_assoc _ _ _).symm
  · exact mkMult_comm _ _
  · exact mkExp_mkExp (hdhc _) (hdhc _) (hdhc _)
  · exact mkExp_one _
  · exact mkMult_one_right (hdhc _)
  · rw [← mkMult_nil]
    exact mkMult_eq_of_fw (fun a => by
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, fw_append, fw_mkInv]
      have : fw ([] : List (Bytes × Int)) a = 0 := rfl
      omega)
  · exact mkExp_neutral _

/-- **Each instance of an equation of the theory has equal values on both sides**: both are
    the value of the normal form (`nf`) of the instance with canonical messages, and these are
    equal by confluence. -/
theorem val_rule_dh (hd : AtomEmbedding fv pv) (hs : DHSig sig) (hc : Confluent FN PN sig.rules)
    {r : Equation} (hr : r ∈ sig.rules) (θ : Nat → Semantics.Msg FN PN) :
    (r.lhs.inst θ).val sig fv pv = (r.rhs.inst θ).val sig fv pv := by
  classical
  have hS : ∀ c ∈ ["mult"], c ∈ Signature.dhSyms := by decide
  have hex := fun n => exists_canon_dh (E := sig.rules ++ dhEquations) (fv := fv) (pv := pv) hd hs
    (fun _ h => List.mem_append_left _ h) (fun _ h => List.mem_append_right _ h) (θ n)
  let m : Nat → Semantics.Msg FN PN := fun n => Classical.choose (hex n)
  have hm : ∀ n, Flat.Canon ["mult"] (m n) ∧ Irreducible sig.rules (m n) ∧
      (θ n).val sig fv pv = (m n).flat ["mult"] fv pv :=
    fun n => let h := Classical.choose_spec (hex n); ⟨h.1, h.2.1, h.2.2.2.1⟩
  have key : ∀ p : EquationTerm, p.avoids Signature.dhSyms = true →
      (p.inst θ).val sig fv pv = (nf sig.rules (p.inst m)).flat ["mult"] fv pv ∧
        Flat.Canon ["mult"] (nf sig.rules (p.inst m)) := by
    intro p
    induction p using EquationTerm.ind with
    | hvar n =>
      intro _
      simp only [EquationTerm.inst_var]
      rw [nf_self_of_irreducible (hm n).2.1]
      exact ⟨(hm n).2.2, (hm n).1⟩
    | happ g ps ih =>
      intro hu
      obtain ⟨hg, hps⟩ := EquationTerm.avoids_app' hu
      have hcan : ∀ a ∈ ps.map (fun p => nf sig.rules (p.inst m)), Flat.Canon ["mult"] a := by
        intro a ha
        obtain ⟨p, hp, rfl⟩ := List.mem_map.1 ha
        exact (ih p hp (EquationTerm.avoidsList_spec hps p hp)).2
      rw [EquationTerm.inst_app, EquationTerm.inst_app, nf_app, List.map_map]
      refine ⟨?_, Flat.rootNf_pres (Flat.canon_appClosed hS) (Flat.canon_bot (by decide)) hs.rules.free hg hcan⟩
      simp only [Semantics.Term.val, List.map_map]
      have hv : ps.map ((fun a => a.val sig fv pv) ∘ fun p => p.inst θ) =
          (ps.map (fun p => nf sig.rules (p.inst m))).map (Semantics.Term.flat ["mult"] fv pv) := by
        rw [List.map_map]
        exact List.map_congr_left (fun p hp => (ih p hp (EquationTerm.avoidsList_spec hps p hp)).1)
      rw [hv, app_flat_dh hd hs hg hcan]
      rfl
  rw [(key r.lhs (hs.rules.free r hr).1).1, (key r.rhs (hs.rules.free r hr).2).1,
    (eqE_iff_nf hs.rules.sc hc).1 (.step (.root hr m))]

/-- The values respect the theory's equations and those of Diffie-Hellman. -/
theorem val_respects_dhSig (hd : AtomEmbedding fv pv) (hs : DHSig sig) (hc : Confluent FN PN sig.rules)
    {t u : Semantics.Msg FN PN} (h : EqE (sig.rules ++ dhEquations) t u) : t.val sig fv pv = u.val sig fv pv := by
  induction h with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | step hstep =>
    induction hstep with
    | arg f pre post _ ih => simp only [Semantics.Term.val, List.map_append, List.map_cons, ih]
    | root hr θ =>
      rcases List.mem_append.1 hr with hr | hr
      · exact val_rule_dh hd hs hc hr θ
      · exact val_dhEquations hd hs hr θ

/-! ## Canonical normal forms are their own values -/

/-- The value of a chain of products is the product of the values of its elements. -/
theorem val_chain (hs : DHSig sig) : ∀ {L : List (Semantics.Msg FN PN)}, L ≠ [] →
    (∀ x ∈ L, DHC (x.val sig fv pv)) →
    (Flat.chain "mult" L).val sig fv pv = mkMult (L.map (Semantics.Term.val sig fv pv))
  | [], h, _ => absurd rfl h
  | [x], _, h => (h x (by simp)).mcanon.symm
  | x :: y :: r, _, h => by
    simp only [Flat.chain]
    rw [val_mult hs]
    simp only [List.map_cons, List.map_nil]
    rw [val_chain hs (L := y :: r) (by simp) (fun z hz => h z (List.mem_cons_of_mem _ hz))]
    exact mkMult_eq_of_fw (fun a => by
      simp only [List.map_cons, List.flatMap_cons, List.flatMap_nil, List.append_nil, fw_append, fw_mkMult])

/-- **A canonical normal form whose `flat` is in normal form at every node is its own value**:
    its value is its `flat`. -/
theorem val_eq_flat (hd : AtomEmbedding fv pv) (hs : DHSig sig) {m : Semantics.Msg FN PN}
    (hc : Flat.Canon ["mult"] m) : Irreducible sig.rules m → DHC (m.flat ["mult"] fv pv) →
      m.val sig fv pv = m.flat ["mult"] fv pv := by
  induction hc with
  | fresh n => intro _ _; simp [Semantics.Term.val, Semantics.Term.flat]
  | pub p => intro _ _; simp [Semantics.Term.val, Semantics.Term.flat]
  | app f args hf ha ih =>
    intro hirr hdhc
    have hf' : f ≠ "mult" := by simpa using hf
    rw [Flat.flat_app hf] at hdhc ⊢
    obtain ⟨hroot, hargs⟩ := DHC_node_iff.1 hdhc
    have hv : (Semantics.Term.app f args).val sig fv pv = app sig f (args.map (Semantics.Term.flat ["mult"] fv pv)) := by
      simp only [Semantics.Term.val]
      congr 1
      exact List.map_congr_left (fun a ha' =>
        ih a ha' (hirr.sub (.arg ha' (.refl _))) (hargs _ (List.mem_map_of_mem ha')))
    rw [hv]
    by_cases hd' : f ∈ Signature.dhSyms
    · rw [app_dhSym hs hd']
      by_cases hi : ∃ x, f = "inv" ∧ args = [x]
      · obtain ⟨x, rfl, rfl⟩ := hi
        show mkInv _ = _
        rw [← mkMult_inv_node]
        exact hroot.1 (.inr (.inl rfl))
      by_cases he : ∃ x e, f = "exp" ∧ args = [x, e]
      · obtain ⟨x, e, rfl, rfl⟩ := he
        obtain ⟨h1, h2, h3⟩ := hroot.2 _ _ rfl rfl
        show mkExp _ _ = _
        exact mkExp_other h3 h1 h2
      · refine dhApp_other hf' ?_ ?_
        · rintro x ⟨rfl, hx⟩
          have := congrArg List.length hx
          simp only [List.length_map, List.length_cons, List.length_nil] at this
          obtain ⟨y, rfl⟩ := List.length_eq_one_iff.1 this
          exact hi ⟨y, rfl, rfl⟩
        · rintro x e ⟨rfl, hx⟩
          have := congrArg List.length hx
          simp only [List.length_map, List.length_cons, List.length_nil] at this
          match args, this with
          | [y, z], _ => exact he ⟨y, z, rfl, rfl⟩
    · rw [app_flat_dh hd hs hd' ha, rootNf_of_irreducible hirr, Flat.flat_app hf]
  | ac c L hc hl h1 h2 ih =>
    intro hirr hdhc
    have hc' : c = "mult" := by simpa using hc
    subst hc'
    rw [Flat.flat_chain hd (by simp) h2 hl] at hdhc ⊢
    obtain ⟨hroot, hargs⟩ := DHC_node_iff.1 hdhc
    have hself := hroot.1 (.inl rfl)
    rw [mkMult_mult_node] at hself
    have hne : L ≠ [] := by
      rintro rfl
      rw [List.map_nil, mkMult_nil] at hself
      exact absurd (node_inj hself).1 (by decide)
    have hel : ∀ x ∈ L, x.val sig fv pv = x.flat ["mult"] fv pv := fun x hx =>
      ih x hx (hirr.sub (Flat.sub_chain hx)) (hargs _ (List.mem_map_of_mem hx))
    rw [val_chain hs hne (fun x hx => by rw [hel x hx]; exact hargs _ (List.mem_map_of_mem hx)),
      List.map_congr_left hel]
    exact hself

/-- **Taking a value apart.** If a node is the value of a message, its arguments are values
    of messages, whose products have two arguments if those of the message have. -/
theorem val_node_args (hd : AtomEmbedding fv pv) (hs : DHSig sig) {f : String} {bs : List Bytes}
    {t : Semantics.Msg FN PN} (h : t.val sig fv pv = node f bs) :
    ∃ ms : List (Semantics.Msg FN PN), bs = ms.map (Semantics.Term.val sig fv pv) ∧
      (t.DHBinary → ∀ m ∈ ms, m.DHBinary) := by
  obtain ⟨m, hc, hi, hdhc, hv, hb⟩ := exists_canon_dh (E := sig.rules ++ dhEquations) (fv := fv) (pv := pv) hd hs
    (fun _ h => List.mem_append_left _ h) (fun _ h => List.mem_append_right _ h) t
  rw [hv] at h
  have h' := congrArg (fun b => b.view? AppF) h
  simp only [node_view] at h'
  cases hc with
  | fresh n => simp [Semantics.Term.flat, hd.fv_app] at h'
  | pub p => simp [Semantics.Term.flat, hd.pv_app] at h'
  | app g args hg ha =>
    rw [Flat.flat_app hg] at hdhc
    simp only [Flat.view_flat_app hg, Option.some.injEq, AppF.mk.injEq] at h'
    obtain ⟨rfl, rfl⟩ := h'
    refine ⟨args, List.map_congr_left (fun a ha' => ?_), fun ht a ha' => (hb ht).1.sub (.arg ha' (.refl _))⟩
    exact (val_eq_flat hd hs (ha a ha') (hi.sub (.arg ha' (.refl _)))
      ((DHC_node_iff.1 hdhc).2 _ (List.mem_map_of_mem ha'))).symm
  | ac c L hc' hl h1 h2 =>
    rw [Flat.flat_chain hd hc' h2 hl] at hdhc
    simp only [Flat.view_flat_chain hd hc' h2 hl, Option.some.injEq, AppF.mk.injEq] at h'
    obtain ⟨rfl, rfl⟩ := h'
    refine ⟨L, List.map_congr_left (fun a ha' => ?_), fun ht a ha' => (hb ht).1.sub (Flat.sub_chain ha')⟩
    exact (val_eq_flat hd hs (h1 a ha') (hi.sub (Flat.sub_chain ha'))
      ((DHC_node_iff.1 hdhc).2 _ (List.mem_map_of_mem ha'))).symm

/-- An application of a symbol that is not one of Diffie-Hellman and not the root of an
    equation is a node. -/
theorem app_node_dh (hs : DHSig sig) {f : String} (hf : f ∉ Signature.dhSyms)
    (hroot : ∀ r ∈ sig.rules, ∀ g ps, r.lhs = .app g ps → g ≠ f) (bs : List Bytes) :
    app sig f bs = node f bs := by
  have hnone : sig.rules.findSome? (fun r => r.rewrite? f bs) = none := by
    rw [List.findSome?_eq_none_iff]
    intro r hr
    unfold Equation.rewrite?
    cases hl : r.lhs using EquationTerm.cases with
    | var n => rfl
    | app g ps => simp [hroot r hr g ps hl]
  unfold app
  simp [hs.ms, hs.bp, hs.xor, hs.ac, hf, hnone]

/-- **Taking an application apart** (compare `inv_app`, `Correspondence/Values.lean`). If an
    application of a symbol that is not one of Diffie-Hellman and not the root of an equation
    is the value of a message, its arguments are values of messages. -/
theorem inv_app_dh (hd : AtomEmbedding fv pv) (hs : DHSig sig) {f : String} (hf : f ∉ Signature.dhSyms)
    (hroot : ∀ r ∈ sig.rules, ∀ g ps, r.lhs = .app g ps → g ≠ f) (bs : List Bytes)
    (t : Semantics.Msg FN PN) (h : app sig f bs = t.val sig fv pv) :
    ∃ ms : List (Semantics.Msg FN PN), bs = ms.map (Semantics.Term.val sig fv pv) ∧
      (t.DHBinary → ∀ m ∈ ms, m.DHBinary) := by
  rw [app_node_dh hs hf hroot] at h
  exact val_node_args hd hs h.symm

/-! ## The theorem -/

/-- **Canonical normal forms.** Every message `t` has a canonical message `m` that is
    irreducible for the theory's equations, whose `flat` is the value of `t` and of `m`, and
    which equals `t` modulo the equations if the products of `t` have two arguments. On
    canonical messages `flat` is injective (`Flat.Canon.flat_inj`). -/
theorem exists_canon_val_dh (hd : AtomEmbedding fv pv) (hs : DHSig sig)
    (hder : sig.derivedFollow = true) (t : Semantics.Msg FN PN) :
    ∃ m, Flat.Canon ["mult"] m ∧ Irreducible sig.rules m ∧ t.val sig fv pv = m.flat ["mult"] fv pv ∧
      m.val sig fv pv = m.flat ["mult"] fv pv ∧ (t.DHBinary → m.DHBinary ∧ EqE sig.equations t m) := by
  obtain ⟨m, hc, hi, hdhc, hv, hb⟩ := exists_canon_dh (E := sig.rules ++ dhEquations) (fv := fv) (pv := pv)
    hd hs (fun _ h => List.mem_append_left _ h) (fun _ h => List.mem_append_right _ h) t
  simp only [hs.eqE_equations hder]
  exact ⟨m, hc, hi, hv, val_eq_flat hd hs hc hi hdhc, hb⟩

/-- The values decide the equations, for a signature as `DHSig` says: messages whose products
    have two arguments and that have the same value are equal modulo the equations. -/
theorem eqE_of_val_eq_dhSig (hd : AtomEmbedding fv pv) (hs : DHSig sig)
    (hder : sig.derivedFollow = true) {t u : Semantics.Msg FN PN} (ht : t.DHBinary) (hu : u.DHBinary) (h : t.val sig fv pv = u.val sig fv pv) :
    EqE sig.equations t u := by
  obtain ⟨mt, hmt, -, hvt, -, hbt⟩ := exists_canon_val_dh (fv := fv) (pv := pv) hd hs hder t
  obtain ⟨mu, hmu, -, hvu, -, hbu⟩ := exists_canon_val_dh (fv := fv) (pv := pv) hd hs hder u
  have he : mt = mu := hmt.flat_inj hd hmu (hvt.symm.trans (h.trans hvu))
  subst he
  exact (hbt ht).2.trans (hbu hu).2.symm

/-- The normaliser decides the equational theory of Diffie-Hellman, for a signature as `DHSig`
    says (`val_eq_iff_eqE_dh` below, with the hypotheses in one structure). -/
theorem val_eq_iff_eqE_dhSig (hd : AtomEmbedding fv pv) (hs : DHSig sig)
    (hder : sig.derivedFollow = true) (hc : Confluent FN PN sig.rules)
    {t u : Semantics.Msg FN PN} (ht : t.DHBinary) (hu : u.DHBinary) :
    t.val sig fv pv = u.val sig fv pv ↔ EqE sig.equations t u :=
  ⟨eqE_of_val_eq_dhSig hd hs hder ht hu,
    fun h => val_respects_dhSig hd hs hc ((hs.eqE_equations hder).1 h)⟩

/-- **The values respect the equations**, for all messages: messages that are equal modulo the
    theory's equations and the equations of the built-in `diffie-hellman` have the same
    value. -/
theorem val_respects_dh (hd : AtomEmbedding fv pv) (hdh : sig.dh = true) (hbp : sig.bp = false)
    (hms : sig.multiset = false) (hxor : sig.xor = false) (hac : sig.ac = [])
    (hnat : sig.nat = false)
    (hder : sig.derivedFollow = true)
    (hsc : sig.subtermConvergent = true) (hfree : sig.dhFree = true) (hc : Confluent FN PN sig.rules)
    {t u : Semantics.Msg FN PN} (h : EqE sig.equations t u) : t.val sig fv pv = u.val sig fv pv := by
  have hs := Signature.dhSig hdh hbp hms hxor hac hnat hsc hfree
  rw [hs.eqE_equations hder] at h
  exact val_respects_dhSig hd hs hc h

/-- **The values decide the equations**, for messages whose products have two arguments:
    messages with the same value are equal modulo the theory's equations and the equations of
    the built-in `diffie-hellman`. (This direction does not need confluence.) -/
theorem eqE_of_val_eq_dh (hd : AtomEmbedding fv pv) (hdh : sig.dh = true) (hbp : sig.bp = false)
    (hms : sig.multiset = false) (hxor : sig.xor = false) (hac : sig.ac = [])
    (hnat : sig.nat = false)
    (hder : sig.derivedFollow = true)
    (hsc : sig.subtermConvergent = true) (hfree : sig.dhFree = true) {t u : Semantics.Msg FN PN}
    (ht : t.DHBinary) (hu : u.DHBinary) (h : t.val sig fv pv = u.val sig fv pv) :
    EqE sig.equations t u :=
  eqE_of_val_eq_dhSig hd (Signature.dhSig hdh hbp hms hxor hac hnat hsc hfree) hder ht hu h

/-- **The normaliser decides the equational theory of Diffie-Hellman.** For subterm-convergent,
    confluent equations that do not mention the symbols of Diffie-Hellman, two messages whose
    products have two arguments have the same value iff they are equal modulo the theory's
    equations and the equations of the built-in `diffie-hellman`. -/
theorem val_eq_iff_eqE_dh (hd : AtomEmbedding fv pv) (hdh : sig.dh = true) (hbp : sig.bp = false)
    (hms : sig.multiset = false) (hxor : sig.xor = false) (hac : sig.ac = [])
    (hnat : sig.nat = false)
    (hder : sig.derivedFollow = true)
    (hsc : sig.subtermConvergent = true) (hfree : sig.dhFree = true) (hc : Confluent FN PN sig.rules)
    {t u : Semantics.Msg FN PN} (ht : t.DHBinary) (hu : u.DHBinary) :
    t.val sig fv pv = u.val sig fv pv ↔ EqE sig.equations t u :=
  ⟨eqE_of_val_eq_dh hd hdh hbp hms hxor hac hnat hder hsc hfree ht hu,
    val_respects_dh hd hdh hbp hms hxor hac hnat hder hsc hfree hc⟩

end ValuesDH

/-! ## Messages built from the signature have products with two arguments -/

/-- Every declared `mult` has two arguments (as the built-in's; decidable, e.g. by `decide`). -/
def Semantics.Signature.multBinary (sig : Signature) : Bool :=
  sig.funs.all fun s => s.name != "mult" || s.arity == 2

theorem Semantics.Signature.multBinary_spec {sig : Signature} (h : sig.multBinary = true) (n : Nat)
    (hs : sig.hasSym "mult" n = true) : n = 2 := by
  simp only [Signature.hasSym, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hs
  obtain ⟨s, hs, hname, harity⟩ := hs
  have := List.all_eq_true.1 h s hs
  simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at this
  rcases this with h1 | h1
  · exact absurd hname h1
  · omega

/-- The products of a message built from a signature whose `mult` has two arguments have two
    arguments. -/
theorem Semantics.Msg.Built.dhBinary {sig : Signature} (h2 : sig.multBinary = true)
    {t : Semantics.Msg FN PN} (h : Semantics.Msg.Built sig t) : t.DHBinary := by
  induction h with
  | fresh n => exact .fresh n
  | pub p => exact .pub p
  | app f args hs _ ih =>
    exact .app f args (fun hf => by subst hf; exact Signature.multBinary_spec h2 _ hs) ih
  | nat t _ hn =>
    -- a number has no product
    induction hn with
    | one => exact .app _ _ (fun hf => absurd hf (by decide)) (by simp)
    | plus _ _ iha ihb =>
      exact .app _ _ (fun _ => rfl) (fun x hx => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl <;> assumption)

/-! ## Ground terms with numbers and strings (`GTerm`) -/

section GTermValues

variable [Bytes.Def] [Bytes.Has AppF]
variable [Bytes.Has Literal.BytesPart.Functor] [Bytes.Has Random.BytesPart.Functor]

/-- **The normaliser decides the equational theory of Diffie-Hellman** (for `GTerm`, the terms
    of the replay and of `normtest`). -/
theorem eval_eq_iff_eqE_dh (hd : AtomsDisjoint) {sig : Signature} (hdh : sig.dh = true)
    (hbp : sig.bp = false) (hms : sig.multiset = false) (hxor : sig.xor = false) (hac : sig.ac = [])
    (hnat : sig.nat = false) (hder : sig.derivedFollow = true)
    (hsc : sig.subtermConvergent = true) (hfree : sig.dhFree = true)
    (hc : Confluent Nat String sig.rules) {t u : GTerm} (ht : t.DHBinary) (hu : u.DHBinary) :
    t.eval sig = u.eval sig ↔ EqE sig.equations t u := by
  rw [GTerm.eval_eq_val, GTerm.eval_eq_val]
  exact val_eq_iff_eqE_dh hd.embedding hdh hbp hms hxor hac hnat hder hsc hfree hc ht hu

end GTermValues

/-! ## Example: the hypotheses on the signature are decided per theory

  For a theory with the built-ins `diffie-hellman`, `symmetric-encryption` and `hashing`, the
  hypotheses on the signature that are new with Diffie-Hellman hold by `decide`.
  (`Signature.subtermConvergent` and the confluence of the equations are the hypotheses of
  `val_eq_iff_eqE` too, see the example at the end of `NormaliseMultiset.lean`.) -/

section Example

/-- The signature of `builtins: diffie-hellman, symmetric-encryption, hashing`. -/
private def exampleSig : Signature :=
  Signature.diffieHellman.merge (Signature.pairing.merge (Signature.symmetricEncryption.merge Signature.hashing))

example : exampleSig.dh = true ∧ exampleSig.bp = false ∧ exampleSig.multiset = false ∧
    exampleSig.xor = false ∧ exampleSig.ac = [] ∧ exampleSig.dhFree = true ∧
    exampleSig.multBinary = true := by
  decide

/-- Both parties of a Diffie-Hellman key exchange compute the same key: the book's equations
    derive `(g^a)^b = (g^b)^a`. -/
example {E : List Equation} (hE : ∀ r ∈ dhEquations, r ∈ E) (g a b : Semantics.Msg FN PN) :
    EqE E ((g ^^ a) ^^ b) ((g ^^ b) ^^ a) :=
  (EqE.dh_exp hE g a b).trans ((EqE.exp2 (.refl g) (EqE.dh_comm hE a b)).trans (EqE.dh_exp hE g b a).symm)

end Example

end Tamarin
