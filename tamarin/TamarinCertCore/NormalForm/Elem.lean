/-
  The applications of an element symbol.

  The attacker takes an element of an application of an element symbol `f` (`elemSyms`: the
  multiset union, and the declared AC symbols with an element destructor). Modulo the axioms of
  `f` that is any part of the application's flattening (`unfoldAC`). This file has what the
  graph construction (`ku_part`, `Cert/NormalForm/Realize.lean`) needs of flattenings: a
  permutation of two concatenations splits (`perm_append_split`), the elements are subterms
  (`unfoldAC_sub`), the nested application of normal forms over the signature is one
  (`irrM_app_ac`, `irrM_foldAC`, `built_foldAC`: no stated equation has an AC symbol at the
  root of its left-hand side), and a canonical message is the canonical representative of the
  nested application of its flattening in any order (`cn_foldAC_perm`).
-/
import TamarinCertCore.NormalForm.Canon

namespace Tamarin.Cert.NormalForm

open Tamarin.Semantics Tamarin.Cert

variable {FN PN : Type}

/-- A permutation of a concatenation, as a concatenation: each part splits in two. -/
theorem perm_append_split {α : Type} : ∀ (l1 l2 a b : List α), (l1 ++ l2).Perm (a ++ b) →
    ∃ a1 a2 b1 b2, a.Perm (a1 ++ a2) ∧ b.Perm (b1 ++ b2) ∧ l1.Perm (a1 ++ b1) ∧ l2.Perm (a2 ++ b2)
  | [], l2, a, b, h => ⟨[], a, [], b, .refl _, .refl _, .refl _, h⟩
  | x :: l1, l2, a, b, h => by
    have hx : x ∈ a ++ b := h.subset (by simp)
    rcases List.mem_append.1 hx with hx | hx
    · obtain ⟨p, q, rfl⟩ := List.append_of_mem hx
      have h' : (l1 ++ l2).Perm ((p ++ q) ++ b) := by
        have h1 : (x :: (l1 ++ l2)).Perm (x :: ((p ++ q) ++ b)) := by
          refine h.trans ?_
          rw [List.append_assoc, List.cons_append, List.append_assoc]
          exact List.perm_middle
        exact h1.cons_inv
      obtain ⟨a1, a2, b1, b2, h1, h2, h3, h4⟩ := perm_append_split l1 l2 (p ++ q) b h'
      exact ⟨x :: a1, a2, b1, b2, List.perm_middle.trans (h1.cons x), h2, h3.cons x, h4⟩
    · obtain ⟨p, q, rfl⟩ := List.append_of_mem hx
      have h' : (l1 ++ l2).Perm (a ++ (p ++ q)) := by
        have h1 : (x :: (l1 ++ l2)).Perm (x :: (a ++ (p ++ q))) := by
          refine h.trans ?_
          rw [← List.append_assoc, ← List.append_assoc]
          exact List.perm_middle
        exact h1.cons_inv
      obtain ⟨a1, a2, b1, b2, h1, h2, h3, h4⟩ := perm_append_split l1 l2 a (p ++ q) h'
      exact ⟨a1, a2, x :: b1, b2, h1, List.perm_middle.trans (h2.cons x),
        (h3.cons x).trans List.perm_middle.symm, h4⟩

/-- The elements of a flattening are subterms. -/
theorem unfoldAC_sub (f : FunctionSymbolName) :
    ∀ (m : Msg FN PN), ∀ x ∈ unfoldAC f m, Tamarin.Sub x m := by
  intro m
  induction m using msg_ind with
  | hpub s => intro x hx; simp only [unfoldAC, List.mem_singleton] at hx; subst hx; exact .refl _
  | hfresh n => intro x hx; simp only [unfoldAC, List.mem_singleton] at hx; subst hx; exact .refl _
  | happ g args ih =>
    intro x hx
    by_cases hc : g = f ∧ args.length = 2
    · obtain ⟨rfl, hl⟩ := hc
      match args, hl, ih with
      | [a, b], _, ih =>
        rw [unfoldAC_bin, List.mem_append] at hx
        rcases hx with hx | hx
        · exact .arg (by simp) (ih a (by simp) x hx)
        · exact .arg (by simp) (ih b (by simp) x hx)
    · simp only [unfoldAC, hc, ite_false, List.mem_singleton] at hx
      subst hx; exact .refl _

/-- A flattening with at least two elements is that of an application to two. -/
theorem unfoldAC_long {f : FunctionSymbolName} {m : Msg FN PN} (h : 2 ≤ (unfoldAC f m).length) :
    ∃ a b, m = .app f [a, b] := by
  apply Classical.byContradiction
  intro hc
  have hn : NotBin f m := fun a b he => hc ⟨a, b, he⟩
  rw [unfoldAC_of_notBin hn] at h
  simp at h

/-- The element symbols are AC symbols. -/
theorem elemSyms_ac {sig : Signature} {f : FunctionSymbolName} (h : f ∈ elemSyms sig) :
    f ∈ (sigSyms sig).ac := by
  simp only [elemSyms, List.mem_append, List.mem_map, List.mem_filter] at h
  simp only [sigSyms, acNames, List.mem_append, List.mem_map]
  rcases h with h | ⟨s, ⟨hs, _⟩, rfl⟩
  · exact .inl (.inl (.inl (.inl h)))
  · exact .inr ⟨s, hs, rfl⟩

/-- A message is the canonical representative of the nested application of its flattening, in
    any order, up to its own canonical representative. -/
theorem cn_foldAC_perm {S : ACSyms} {AC : List Equation} (hax : ACAxioms S AC)
    {f : FunctionSymbolName} (hf : f ∈ S.ac) {m : Msg FN PN} {l : List (Msg FN PN)}
    (hp : l.Perm (unfoldAC f m)) : cn S (foldAC f l) = cn S m :=
  cn_eq_of_eqE hax (.trans (foldAC_perm hax hf hp) (foldAC_unfoldAC hax hf m))

variable [DecidableEq FN] [DecidableEq PN] {sig : Signature}

/-- An application of an AC or commutative symbol to normal forms modulo the axioms is one: no
    stated equation has such a symbol at the root of its left-hand side. -/
theorem irrM_app_ac (hB : GraphSig sig) {f : FunctionSymbolName}
    (hf : f ∈ (sigSyms sig).ac ∨ f ∈ (sigSyms sig).c) {args : List (Msg FN PN)}
    (h : ∀ a ∈ args, IrrM sig a) : IrrM sig (.app f args) := by
  intro m' he u hstep
  obtain ⟨v, hv, e, her, σ, hve⟩ := redex_of_step hstep
  obtain ⟨g, ps, hl, hg1, hg2, -⟩ := hB.roots e her
  have hvs : Tamarin.Sub v m' := by
    rcases hv with rfl | hv
    · exact .refl _
    · exact sub_of_subSynt hv
  rw [hl, EquationTerm.inst_app] at hve
  subst hve
  obtain ⟨vs0, h0, e0⟩ := (free_sub_of_eqE (sigAxioms sig) he g hg1 hg2).1 _ hvs
  rcases sub_app_iff.1 h0 with heq | ⟨a, ha, hsa⟩
  · simp only [Semantics.Term.app.injEq] at heq
    obtain ⟨rfl, -⟩ := heq
    exact (hf.elim hg1 hg2).elim
  · obtain ⟨m'', hem, hsm⟩ := sub_congr hsa e0
    have hroot : Tamarin.Step sig.rewriteRules (e.lhs.inst σ) (e.rhs.inst σ) := .root her σ
    rw [hl, EquationTerm.inst_app] at hroot
    obtain ⟨t', ht'⟩ := hsm.step hroot
    exact h a ha m'' hem t' ht'

omit [DecidableEq FN] [DecidableEq PN] in
/-- The nested application of a symbol whose applications to normal forms modulo the axioms
    are such, to such normal forms, is one. -/
theorem irrM_foldAC_of {f : FunctionSymbolName}
    (happ : ∀ args : List (Msg FN PN), (∀ a ∈ args, IrrM sig a) → IrrM sig (.app f args)) :
    ∀ l : List (Msg FN PN), l ≠ [] → (∀ x ∈ l, IrrM sig x) → IrrM sig (foldAC f l)
  | [], h, _ => absurd rfl h
  | [x], _, hl => hl x (by simp)
  | x :: y :: r, _, hl => by
    rw [foldAC_two]
    refine happ _ ?_
    intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · exact hl _ (by simp)
    · exact irrM_foldAC_of happ (y :: r) (by simp) (fun z hz => hl z (List.mem_cons_of_mem _ hz))

/-- The nested application of an AC symbol to normal forms modulo the axioms is one. -/
theorem irrM_foldAC (hB : GraphSig sig) {f : FunctionSymbolName} (hf : f ∈ (sigSyms sig).ac) :
    ∀ l : List (Msg FN PN), l ≠ [] → (∀ x ∈ l, IrrM sig x) → IrrM sig (foldAC f l) :=
  irrM_foldAC_of (fun _ h => irrM_app_ac hB (.inl hf) h)

omit [DecidableEq FN] [DecidableEq PN] in
/-- The nested application of a binary symbol of the signature to messages over it is one. -/
theorem built_foldAC {f : FunctionSymbolName} (h2 : sig.hasSym f 2 = true) :
    ∀ l : List (Msg FN PN), l ≠ [] → (∀ x ∈ l, x.Built sig) → (foldAC f l).Built sig
  | [], h, _ => absurd rfl h
  | [x], _, hl => hl x (by simp)
  | x :: y :: r, _, hl => by
    rw [foldAC_two]
    refine .app f _ h2 ?_
    intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · exact hl _ (by simp)
    · exact built_foldAC h2 (y :: r) (by simp) (fun z hz => hl z (List.mem_cons_of_mem _ hz))

end Tamarin.Cert.NormalForm
