/-
  The symbols the attacker has by construction only (`ctorOnly`, `Cert/Deduction.lean`).

  A normal dependency graph has no `Coerce` node for an application of a symbol of `ctorOnly`
  (the pairing symbol, and the multiset union if it is public), and the parts of such an
  application have earlier `KU` nodes (`DGraph.NormalMod.kuCtor`). For the union, an AC
  symbol, the parts of `m` are the two halves of every way of writing `m` as a union modulo
  the axioms: every non-empty part of its flattening (`split_flat`, `closed_of_kuCtor`).

  * `ku_union` (the one lemma that realises unions): from `KU` nodes of the elements of a
    list, `KU` nodes of the nested application of every non-empty part of the list, in the
    order of their sizes; each is constructed from an element and a smaller part, so that
    its own parts have `KU` nodes when its node is appended. A part that has a `KU` node
    already is left as it is (unique `KU` conclusions).
  * `ku_constr`: the construction of an application from `KU` nodes of its arguments, with
    the condition of `kuCtor`: through `ku_union` for the union, from the arguments for a
    pair, and with nothing to show for the other symbols.
-/
import TamarinCertCore.NormalForm.Ext

namespace Tamarin.Cert.NormalForm

open Tamarin.Semantics Tamarin.Cert

set_option linter.unusedSectionVars false

/-! ## The parts of a list -/

/-- The sublists of a list: one list for each part of it, up to permutation. -/
def subs {α : Type} : List α → List (List α)
  | [] => [[]]
  | x :: l => subs l ++ (subs l).map (x :: ·)

/-- Every part of a list is a permutation of one of `subs`. -/
theorem subs_perm {α : Type} : ∀ (L E R : List α), (E ++ R).Perm L → ∃ l ∈ subs L, l.Perm E
  | [], E, R, h => by
    have h' := List.append_eq_nil_iff.1 (List.perm_nil.1 h)
    exact ⟨[], by simp [subs], by rw [h'.1]⟩
  | x :: L, E, R, h => by
    have hx : x ∈ E ++ R := h.symm.subset (List.mem_cons_self ..)
    rcases List.mem_append.1 hx with hx | hx
    · obtain ⟨p, q, rfl⟩ := List.append_of_mem hx
      have h' : ((p ++ q) ++ R).Perm L := by
        have h1 : (x :: ((p ++ q) ++ R)).Perm (x :: L) := by
          refine List.Perm.trans ?_ h
          simp only [List.append_assoc, List.cons_append]
          exact List.perm_middle.symm
        exact h1.cons_inv
      obtain ⟨l, hl, hp⟩ := subs_perm L (p ++ q) R h'
      refine ⟨x :: l, ?_, (hp.cons x).trans List.perm_middle.symm⟩
      simp only [subs, List.mem_append, List.mem_map]
      exact .inr ⟨l, hl, rfl⟩
    · obtain ⟨p, q, rfl⟩ := List.append_of_mem hx
      have h' : (E ++ (p ++ q)).Perm L := by
        have h1 : (x :: (E ++ (p ++ q))).Perm (x :: L) := by
          refine List.Perm.trans ?_ h
          rw [← List.append_assoc, ← List.append_assoc]
          exact List.perm_middle.symm
        exact h1.cons_inv
      obtain ⟨l, hl, hp⟩ := subs_perm L E (p ++ q) h'
      refine ⟨l, ?_, hp⟩
      simp only [subs, List.mem_append, List.mem_map]
      exact .inl hl

/-- Every list of `subs` is a part of the list. -/
theorem subs_sub {α : Type} : ∀ (L l : List α), l ∈ subs L → ∃ R, (l ++ R).Perm L
  | [], l, h => by
    simp only [subs, List.mem_singleton] at h
    subst h
    exact ⟨[], .refl _⟩
  | x :: L, l, h => by
    simp only [subs, List.mem_append, List.mem_map] at h
    rcases h with h | ⟨l', h, rfl⟩
    · obtain ⟨R, hR⟩ := subs_sub L l h
      exact ⟨x :: R, List.perm_middle.trans (hR.cons x)⟩
    · obtain ⟨R, hR⟩ := subs_sub L l' h
      exact ⟨R, hR.cons x⟩

variable {FN PN : Type}

/-! ## Applications of a binary symbol modulo the axioms -/

/-- The canonical representative of an application that equals an application of `f` to two
    arguments modulo the axioms is an application of `f` to two arguments. -/
theorem eqE_bin_root {S : ACSyms} {AC : List Equation} (hax : ACAxioms S AC)
    {g f : FunctionSymbolName} {args : List (Msg FN PN)} {x y : Msg FN PN}
    (he : Semantics.EqE AC (cn S (.app g args)) (.app f [x, y])) : g = f ∧ args.length = 2 := by
  have e := cn_eq_of_eqE hax he
  rw [cn_idem hax, cn_app, cn_app] at e
  obtain ⟨as, h1, h1l⟩ := cnApp_root S g (args.map (cn S))
  obtain ⟨bs, h2, h2l⟩ := cnApp_root S f ([x, y].map (cn S))
  rw [h1, h2] at e
  simp only [Semantics.Term.app.injEq] at e
  obtain ⟨rfl, rfl⟩ := e
  exact ⟨rfl, by simpa using h1l.symm.trans h2l⟩

/-- A canonical message that equals an application of `f` to two arguments modulo the axioms
    is one. -/
theorem eqE_canon_bin {S : ACSyms} {AC : List Equation} (hax : ACAxioms S AC)
    {f : FunctionSymbolName} {m x y : Msg FN PN} (hc : cn S m = m)
    (he : Semantics.EqE AC m (.app f [x, y])) : ∃ a b, m = .app f [a, b] := by
  have e := cn_eq_of_eqE hax he
  rw [hc, cn_app] at e
  obtain ⟨bs, h2, h2l⟩ := cnApp_root S f ([x, y].map (cn S))
  rw [h2] at e
  have h2l' : bs.length = 2 := by simpa using h2l
  match bs, h2l', e with
  | [a, b], _, e => exact ⟨a, b, e⟩

/-- **The parts of a canonical application of an AC symbol**: if `m` equals `f(x, y)` modulo
    the axioms, the flattening of `m` splits in two non-empty parts whose nested applications
    are `x` and `y`. -/
theorem split_flat {S : ACSyms} {AC : List Equation} (hax : ACAxioms S AC) {f : FunctionSymbolName}
    (hf : f ∈ S.ac) {m x y : Msg FN PN} (hc : cn S m = m)
    (he : Semantics.EqE AC m (.app f [x, y])) :
    ∃ E' R : List (Msg FN PN), E' ≠ [] ∧ R ≠ [] ∧ (E' ++ R).Perm (unfoldAC f m) ∧
      cn S x = cn S (foldAC f E') ∧ cn S y = cn S (foldAC f R) := by
  have e := cn_eq_of_eqE hax he
  rw [hc, cn_app] at e
  simp only [List.map_cons, List.map_nil] at e
  refine ⟨unfoldAC f (cn S x), unfoldAC f (cn S y), unfoldAC_ne_nil _ _, unfoldAC_ne_nil _ _,
    ?_, ?_, ?_⟩
  · rw [e, unfoldAC_cnApp_ac hf]; exact (pickPerm_perm _).symm
  · rw [cn_foldAC_perm hax hf (.refl _), cn_idem hax]
  · rw [cn_foldAC_perm hax hf (.refl _), cn_idem hax]

/-- Canonicalisation commutes with AC flattening up to permutation. -/
theorem unfoldAC_cn_perm {f : FunctionSymbolName} {S : ACSyms} (hf : f ∈ S.ac) (m : Msg FN PN) :
    (unfoldAC f (cn S m)).Perm ((unfoldAC f m).map (cn S)) := by
  induction m using msg_ind with
  | hpub s => simp [unfoldAC]
  | hfresh n => simp [unfoldAC]
  | happ g args ih =>
    by_cases hc : g = f ∧ args.length = 2
    · obtain ⟨rfl, hl⟩ := hc
      match args, hl, ih with
      | [a, b], _, ih =>
        rw [cn_app]
        simp only [List.map_cons, List.map_nil, unfoldAC_cnApp_ac hf]
        rw [unfoldAC_bin, List.map_append]
        exact (pickPerm_perm _).trans ((ih a (by simp)).append (ih b (by simp)))
    · have hn : NotBin f (.app g args) := by
        intro a b he
        cases he
        exact hc ⟨rfl,rfl⟩
      have hn' : NotBin f (cn S (.app g args)) := by
        intro a b h
        rw [cn_app] at h
        obtain ⟨as, h1, h1l⟩ := cnApp_root S g (args.map (cn S))
        rw [h1] at h
        simp only [Semantics.Term.app.injEq] at h
        exact hc ⟨h.1, by rw [h.2] at h1l; simpa using h1l.symm⟩
      rw [unfoldAC_of_notBin hn', unfoldAC_of_notBin hn]
      exact .refl _

/-- The elements of the flattening of a canonical representative are canonical. -/
theorem cn_unfoldAC {S : ACSyms} {AC : List Equation} (hax : ACAxioms S AC) {f : FunctionSymbolName}
    (hf : f ∈ S.ac) : ∀ (a : Msg FN PN), ∀ z ∈ unfoldAC f (cn S a), cn S z = z := by
  intro a z hz
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp ((unfoldAC_cn_perm hf a).subset hz)
  exact cn_idem hax _

/-- The flattening of the canonical nested application of canonical messages that are not
    applications of the symbol is the list, up to permutation. -/
theorem unfoldAC_cn_foldAC {S : ACSyms} {AC : List Equation} (hax : ACAxioms S AC)
    {f : FunctionSymbolName} (hf : f ∈ S.ac) :
    ∀ l : List (Msg FN PN), l ≠ [] → (∀ z ∈ l, cn S z = z ∧ NotBin f z) →
      (unfoldAC f (cn S (foldAC f l))).Perm l
  | [], h, _ => absurd rfl h
  | [x], _, hl => by
    simp only [foldAC]
    rw [(hl x (by simp)).1, unfoldAC_of_notBin (hl x (by simp)).2]
  | x :: y :: r, _, hl => by
    rw [foldAC_two, cn_app]
    simp only [List.map_cons, List.map_nil]
    rw [unfoldAC_cnApp_ac hf, (hl x (by simp)).1, unfoldAC_of_notBin (hl x (by simp)).2]
    exact (pickPerm_perm _).trans ((unfoldAC_cn_foldAC hax hf (y :: r) (by simp)
      (fun z hz => hl z (List.mem_cons_of_mem _ hz))).cons x)

/-! ## The symbols of `ctorOnly` -/

theorem ctorOnly_cases {sig : Signature} {f : FunctionSymbolName} (h : f ∈ ctorOnly sig) :
    f = "pair" ∨ (f = "union" ∧ sig.multiset = true ∧ canApply sig "union" 2 = true) := by
  simp only [ctorOnly, List.mem_append] at h
  rcases h with h | h
  · split at h
    · simp only [List.mem_singleton] at h; exact .inl h
    · simp at h
  · split at h
    · rename_i hc
      simp only [List.mem_singleton] at h
      simp only [Bool.and_eq_true] at hc
      exact .inr ⟨h, hc.1.1, hc.1.2⟩
    · simp at h

theorem union_ac {sig : Signature} (h : sig.multiset = true) : "union" ∈ (sigSyms sig).ac := by
  simp [sigSyms, acNames, h]

variable [PubConst PN] [DecidableEq FN] [DecidableEq PN] {ND : NDSpec} {X D : List FunctionSymbolName}
  {I : DGraph FN PN → Prop}

/-- **What `kuCtor` says for an AC symbol of `ND.ctorOnly`**: every non-empty part of the
    flattening of a message with a `KU` node has a `KU` node. -/
theorem closed_of_kuCtor {T : Theory} {dg : DGraph FN PN} (hn : dg.NormalCore ND T)
    {f : FunctionSymbolName} (hfc : f ∈ ND.ctorOnly T.sig) (hfac : f ∈ (sigSyms T.sig).ac)
    {m : Msg FN PN} (hk : HasKU dg m) {E' R : List (Msg FN PN)} (hE' : E' ≠ [])
    (hp : (E' ++ R).Perm (unfoldAC f m)) : HasKU dg (cn (sigSyms T.sig) (foldAC f E')) := by
  have hax := sigAxioms T.sig
  obtain ⟨k, hk⟩ := hk
  by_cases hR : R = []
  · subst hR
    rw [List.append_nil] at hp
    rw [cn_foldAC_perm hax hfac hp, cn_of_kuConc hn hk]
    exact ⟨k, hk⟩
  · have he : Semantics.EqE T.sig.acEquations m (.app f [foldAC f E', foldAC f R]) :=
      .symm (.trans (.symm (foldAC_append hax hfac hE' hR))
        (.trans (foldAC_perm hax hfac hp) (foldAC_unfoldAC hax hfac m)))
    obtain ⟨i, _, hi⟩ := (hn.kuCtor k m hk f hfc _ he).2 _ (List.mem_cons_self ..)
    exact ⟨i, hi⟩

/-- … in particular every element of the flattening. -/
theorem ku_elem {T : Theory} {dg : DGraph FN PN} (hn : dg.NormalCore ND T)
    {f : FunctionSymbolName} (hfc : f ∈ ND.ctorOnly T.sig) (hfac : f ∈ (sigSyms T.sig).ac)
    {m : Msg FN PN} (hk : HasKU dg m) : ∀ z ∈ unfoldAC f m, HasKU dg z := by
  intro z hz
  have hax := sigAxioms T.sig
  have hcz : cn (sigSyms T.sig) z = z := by
    obtain ⟨k, hk'⟩ := hk
    refine cn_unfoldAC hax hfac m z ?_
    rw [cn_of_kuConc hn hk']; exact hz
  obtain ⟨p, q, hpq⟩ := List.append_of_mem hz
  have := closed_of_kuCtor hn hfc hfac hk (E' := [z]) (R := p ++ q) (by simp)
    (by rw [hpq]; show (z :: (p ++ q)).Perm (p ++ z :: q); exact List.perm_middle.symm)
  rw [show foldAC f [z] = z from rfl, hcz] at this
  exact this

section

variable {T : Theory} {θ0 : Semantics.GSubst FN PN}

/-- **Realising a union.** For an AC symbol `f` with a construction rule and a list `L` of
    messages with `KU` nodes that are not applications of `f`, whose non-empty parts have
    normal nested applications (`hirrL`): `KU` nodes of the canonical
    nested application of every non-empty part of `L`. They are constructed in the order of
    their sizes, each from one element and a smaller part, so that every part of a new node's
    message has a `KU` node already (the condition `hctor` of `add_constr`, which gives
    `kuCtor`); a part that has a `KU` node is not constructed again. -/
theorem ku_union (hb : StdBase ND X T I) (h0 : θ0.RespectsSorts T.sig) (hE : EqFacts FN PN T.sig) {f : FunctionSymbolName}
    (hfac : f ∈ (sigSyms T.sig).ac) (hpub : canApply T.sig f 2 = true) (L : List (Msg FN PN))
    (hirrL : ∀ E' R : List (Msg FN PN), E' ≠ [] → (E' ++ R).Perm L →
      IrrM T.sig (cn (sigSyms T.sig) (foldAC f E'))) :
    ∀ (dg : DGraph FN PN) (pool : List (Nat × Nat)), AInvX ND T I dg pool →
      (∀ z ∈ L, HasKU dg z ∧ NotBin f z) →
      ∃ dg', GainsX ND T I dg dg' pool pool ∧ ∀ E' R : List (Msg FN PN), E' ≠ [] → (E' ++ R).Perm L →
        HasKU dg' (cn (sigSyms T.sig) (foldAC f E')) := by
  have hax := sigAxioms T.sig
  -- one part of size `k + 1`, given all parts of size at most `k`
  have one : ∀ (k : Nat) (S : List (Msg FN PN)), S.length = k + 1 → (∃ R, (S ++ R).Perm L) →
      ∀ (dg : DGraph FN PN) (pool : List (Nat × Nat)), AInvX ND T I dg pool →
      (∀ z ∈ L, HasKU dg z ∧ NotBin f z) →
      (∀ E' R : List (Msg FN PN), E' ≠ [] → E'.length ≤ k → (E' ++ R).Perm L →
        HasKU dg (cn (sigSyms T.sig) (foldAC f E'))) →
      ∃ dg', GainsX ND T I dg dg' pool pool ∧ HasKU dg' (cn (sigSyms T.sig) (foldAC f S)) := by
    intro k S hlen ⟨R, hp⟩ dg pool hi hel hk
    by_cases hex : HasKU dg (cn (sigSyms T.sig) (foldAC f S))
    · exact ⟨dg, GainsX.refl hi, hex⟩
    have hSL : ∀ z ∈ S, z ∈ L := fun z hz => hp.subset (List.mem_append_left _ hz)
    have hScn : ∀ z ∈ S, cn (sigSyms T.sig) z = z ∧ NotBin f z := fun z hz => by
      obtain ⟨⟨i, hi'⟩, hnb⟩ := hel z (hSL z hz)
      exact ⟨cn_of_kuConc hi.normal hi', hnb⟩
    match S, hlen, hp, hex, hSL, hScn with
    | [], hlen, _, _, _, _ => simp at hlen
    | [z], _, _, hex, hSL, hScn =>
      refine absurd ?_ hex
      rw [show foldAC f [z] = z from rfl, (hScn z (by simp)).1]
      exact (hel z (hSL z (by simp))).1
    | z :: w :: r, hlen, hp, hex, hSL, hScn =>
      have hkz : HasKU dg z := (hel z (hSL z (by simp))).1
      have hrl : (w :: r).length ≤ k := by
        simp only [List.length_cons] at hlen ⊢; omega
      have hkr : HasKU dg (cn (sigSyms T.sig) (foldAC f (w :: r))) :=
        hk (w :: r) (z :: R) (by simp) hrl (List.perm_middle.trans hp)
      have hcomb : cn (sigSyms T.sig) (.app f [z, cn (sigSyms T.sig) (foldAC f (w :: r))]) =
          cn (sigSyms T.sig) (foldAC f (z :: w :: r)) :=
        cn_eq_of_eqE hax (eqE_bin f (.refl z) (.symm (eqE_cn hax _)))
      rw [← hcomb] at hex ⊢
      obtain ⟨dg', hg', hk'⟩ := add_constr hb h0 hE hi (f := f)
        (args := [z, cn (sigSyms T.sig) (foldAC f (w :: r))]) (by simpa using hpub)
        (by
          intro a ha
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl | rfl
          · exact hkz
          · exact hkr)
        (by
          have h1 := hirrL (z :: w :: r) R (by simp) hp
          rw [← hcomb] at h1
          exact h1.congr (.symm (eqE_cn hax _)))
        hex
        (by
          intro f' hf' args' he
          obtain ⟨rfl, hl2⟩ := eqE_cn_root hax he
          match args', hl2, he with
          | [x, y], _, he =>
          refine forall_mem_pair ?_
          rw [hcomb] at he
          obtain ⟨E1, R1, hE1, hR1, hp1, hx, hy⟩ := split_flat hax hfac (cn_idem hax _) he
          have hpS : (E1 ++ R1).Perm (z :: w :: r) :=
            hp1.trans (unfoldAC_cn_foldAC hax hfac _ (by simp) hScn)
          have hl1 := hpS.length_eq
          have h1 := List.length_pos_iff.2 hE1
          have h2 := List.length_pos_iff.2 hR1
          simp only [List.length_append, List.length_cons] at hl1 hlen
          rw [hx, hy]
          refine ⟨hk E1 (R1 ++ R) hE1 (by omega) ?_, hk R1 (E1 ++ R) hR1 (by omega) ?_⟩
          · rw [← List.append_assoc]; exact (hpS.append_right R).trans hp
          · rw [← List.append_assoc]
            exact ((List.perm_append_comm.trans hpS).append_right R).trans hp)
      exact ⟨dg', hg', hk'⟩
  -- all parts of size at most `k`
  have key : ∀ k : Nat, ∀ (dg : DGraph FN PN) (pool : List (Nat × Nat)), AInvX ND T I dg pool →
      (∀ z ∈ L, HasKU dg z ∧ NotBin f z) →
      ∃ dg', GainsX ND T I dg dg' pool pool ∧ ∀ E' R : List (Msg FN PN), E' ≠ [] → E'.length ≤ k →
        (E' ++ R).Perm L → HasKU dg' (cn (sigSyms T.sig) (foldAC f E')) := by
    intro k
    induction k with
    | zero =>
      intro dg pool hi _
      refine ⟨dg, GainsX.refl hi, fun E' R hE' hlen _ => ?_⟩
      exact absurd (List.length_eq_zero_iff.1 (Nat.le_zero.1 hlen)) hE'
    | succ k ih =>
      intro dg pool hi hel
      obtain ⟨dg1, hg1, hk1⟩ := ih dg pool hi hel
      have hel1 : ∀ z ∈ L, HasKU dg1 z ∧ NotBin f z :=
        fun z hz => ⟨hg1.2.hasKU (hel z hz).1, (hel z hz).2⟩
      have all : ∀ C : List (List (Msg FN PN)),
          (∀ S ∈ C, S.length = k + 1 ∧ ∃ R, (S ++ R).Perm L) →
          ∀ (dg : DGraph FN PN) (pool : List (Nat × Nat)), AInvX ND T I dg pool →
          (∀ z ∈ L, HasKU dg z ∧ NotBin f z) →
          (∀ E' R : List (Msg FN PN), E' ≠ [] → E'.length ≤ k → (E' ++ R).Perm L →
            HasKU dg (cn (sigSyms T.sig) (foldAC f E'))) →
          ∃ dg', GainsX ND T I dg dg' pool pool ∧
            ∀ S ∈ C, HasKU dg' (cn (sigSyms T.sig) (foldAC f S)) := by
        intro C
        induction C with
        | nil => intro _ dg pool hi _ _; exact ⟨dg, GainsX.refl hi, by simp⟩
        | cons S C ihC =>
          intro hC dg pool hi hel hk
          obtain ⟨dga, hga, hka⟩ :=
            one k S (hC S (by simp)).1 (hC S (by simp)).2 dg pool hi hel hk
          obtain ⟨dgb, hgb, hkb⟩ := ihC (fun S' hS' => hC S' (List.mem_cons_of_mem _ hS'))
            dga pool hga.1 (fun z hz => ⟨hga.2.hasKU (hel z hz).1, (hel z hz).2⟩)
            (fun E' R h1 h2 h3 => hga.2.hasKU (hk E' R h1 h2 h3))
          refine ⟨dgb, hga.trans hgb, fun S' hS' => ?_⟩
          rcases List.mem_cons.1 hS' with rfl | hS'
          · exact hgb.2.hasKU hka
          · exact hkb S' hS'
      obtain ⟨dg2, hg2, hk2⟩ := all ((subs L).filter (fun S => S.length == k + 1))
        (fun S hS => by
          obtain ⟨h1, h2⟩ := List.mem_filter.1 hS
          exact ⟨by simpa using h2, subs_sub L S h1⟩) dg1 pool hg1.1 hel1 hk1
      refine ⟨dg2, hg1.trans hg2, fun E' R hE' hlen hp => ?_⟩
      by_cases hle : E'.length ≤ k
      · exact hg2.2.hasKU (hk1 E' R hE' hle hp)
      · obtain ⟨l, hlm, hlp⟩ := subs_perm L E' R hp
        have hll : l.length = k + 1 := by rw [hlp.length_eq]; omega
        have := hk2 l (List.mem_filter.2 ⟨hlm, by simpa using hll⟩)
        rwa [cn_eq_of_eqE hax (foldAC_perm hax hfac hlp)] at this
  intro dg pool hi hel
  obtain ⟨dg', hg', hk'⟩ := key L.length dg pool hi hel
  refine ⟨dg', hg', fun E' R hE' hp => hk' E' R hE' ?_ hp⟩
  have := hp.length_eq
  simp only [List.length_append] at this
  omega

/-- `ku_union` for a symbol whose applications to normal forms modulo the axioms are such. -/
theorem ku_union_of_irr (hb : StdBase ND X T I) (h0 : θ0.RespectsSorts T.sig) (hE : EqFacts FN PN T.sig)
    {f : FunctionSymbolName}
    (hirrf : ∀ args : List (Msg FN PN), (∀ a ∈ args, IrrM T.sig a) → IrrM T.sig (.app f args))
    (hfac : f ∈ (sigSyms T.sig).ac) (hpub : canApply T.sig f 2 = true) (L : List (Msg FN PN)) :
    ∀ (dg : DGraph FN PN) (pool : List (Nat × Nat)), AInvX ND T I dg pool →
      (∀ z ∈ L, HasKU dg z ∧ NotBin f z) →
      ∃ dg', GainsX ND T I dg dg' pool pool ∧ ∀ E' R : List (Msg FN PN), E' ≠ [] → (E' ++ R).Perm L →
        HasKU dg' (cn (sigSyms T.sig) (foldAC f E')) := by
  intro dg pool hi hel
  refine ku_union hb h0 hE hfac hpub L (fun E' R hE' hp => ?_) dg pool hi hel
  refine (irrM_foldAC_of hirrf E' hE' (fun x hx => ?_)).cn (sigAxioms T.sig)
  obtain ⟨i, hk⟩ := (hel x (hp.subset (List.mem_append_left _ hx))).1
  exact irr_of_kuConc hi.normal hk

/-- **A construction**: `KU` of the canonical representative of an application of a symbol
    that the attacker applies (`canApply`) to messages with `KU` nodes, with what `kuCtor` asks
    of it; for a symbol of `X`, by `StdExt.constrX`. -/
theorem ku_constr (hx : StdExt ND X D T I) (h0 : θ0.RespectsSorts T.sig) (hE : EqFacts FN PN T.sig) (hpair : pairingOk T.sig = true)
    {dg : DGraph FN PN} {pool : List (Nat × Nat)} (hi : AInvX ND T I dg pool)
    {f : FunctionSymbolName} {args : List (Msg FN PN)} (hpub : canApply T.sig f args.length = true)
    (hargs : ∀ a ∈ args, HasKU dg a) (hirr : IrrM T.sig (.app f args)) :
    ∃ dg', GainsX ND T I dg dg' pool pool ∧ HasKU dg' (cn (sigSyms T.sig) (.app f args)) := by
  have hax := sigAxioms T.sig
  by_cases hk : HasKU dg (cn (sigSyms T.sig) (.app f args))
  · exact ⟨dg, GainsX.refl hi, hk⟩
  by_cases hfX : f ∈ X
  · exact hx.constrX h0 dg pool hi f hfX args hpub hargs hirr
  have hbuilt : (cn (sigSyms T.sig) (.app f args)).Built T.sig :=
    hE.cnBuilt _ (.app f args (hasSym_of_isPublic (isPublic_of_canApply hpub)) (fun a ha => by
      obtain ⟨i, h⟩ := hargs a ha; exact hi.built i a (.inl h)))
  by_cases hc : ¬ (f ∈ ctorOnly T.sig ∧ args.length = 2)
  · exact add_constr hx.toStdBase h0 hE hi hpub hargs hirr hk (fun f' hf' args' he => by
      obtain ⟨rfl, hlen⟩ := eqE_cn_root hax he
      rcases hx.ext.ctor_cases hf' with hf' | hf'
      · exact absurd ⟨hf', by rw [← hlen]; exact ctorOnly_two hf' hbuilt he⟩ hc
      · exact absurd hf' hfX)
  obtain ⟨hfc, hlen⟩ := Classical.not_not.1 hc
  match args, hlen, hpub, hargs, hirr, hk with
  | [c, d], _, hpub, hargs, hirr, hk =>
    have hkc : HasKU dg c := hargs c (by simp)
    have hkd : HasKU dg d := hargs d (by simp)
    have hcc : cn (sigSyms T.sig) c = c := by
      obtain ⟨i, h⟩ := hkc; exact cn_of_kuConc hi.normal h
    have hcd : cn (sigSyms T.sig) d = d := by
      obtain ⟨i, h⟩ := hkd; exact cn_of_kuConc hi.normal h
    rcases ctorOnly_cases hfc with rfl | ⟨rfl, hms, hpu⟩
    · -- a pair: its components are the arguments
      obtain ⟨hp1, hp2⟩ := pair_free hx.avoid hpair
      exact add_constr hx.toStdBase h0 hE hi hpub hargs hirr hk (fun f' hf' args' he => by
        obtain ⟨rfl, hl2⟩ := eqE_cn_root hax he
        match args', hl2, he with
        | [x, y], _, he =>
        refine forall_mem_pair ?_
        have e := cn_eq_of_eqE hax he
        rw [cn_idem hax, cn_app_free hp1 hp2, cn_app_free hp1 hp2] at e
        simp only [List.map_cons, List.map_nil, Semantics.Term.app.injEq, List.cons.injEq,
          and_true, true_and] at e
        rw [← e.1, ← e.2, hcc, hcd]
        exact ⟨hkc, hkd⟩)
    · -- a union: all parts of the two flattenings
      have hfac := union_ac hms
      obtain ⟨dg', hg', hk'⟩ := ku_union_of_irr hx.toStdBase h0 hE
        (hx.elemIrr "union" (by simp [elemSyms, hms])) hfac hpu
        (unfoldAC "union" c ++ unfoldAC "union" d) dg pool hi (by
          intro z hz
          have hfc' := hx.ext.ctor_mem hfc
          rcases List.mem_append.1 hz with hz | hz
          · exact ⟨ku_elem hi.normal hfc' hfac hkc z hz, unfoldAC_notBin _ c z hz⟩
          · exact ⟨ku_elem hi.normal hfc' hfac hkd z hz, unfoldAC_notBin _ d z hz⟩)
      have := hk' (unfoldAC "union" c ++ unfoldAC "union" d) []
        (by intro h; exact unfoldAC_ne_nil "union" c (List.append_eq_nil_iff.1 h).1)
        (by rw [List.append_nil])
      have he : cn (sigSyms T.sig) (foldAC "union" (unfoldAC "union" c ++ unfoldAC "union" d)) =
          cn (sigSyms T.sig) (.app "union" [c, d]) :=
        cn_eq_of_eqE hax (.trans (foldAC_append hax hfac (unfoldAC_ne_nil _ c) (unfoldAC_ne_nil _ d))
          (eqE_bin _ (foldAC_unfoldAC hax hfac c) (foldAC_unfoldAC hax hfac d)))
      rw [he] at this
      exact ⟨dg', hg', this⟩

end

end Tamarin.Cert.NormalForm
