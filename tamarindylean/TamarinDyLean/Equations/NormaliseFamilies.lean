/-
  The normaliser decides the equational theory: families of normalised symbols, composed.

  The normalising constructor `app` (`Semantics/Term.lean`) dispatches on the root symbol. Some
  symbols it normalises itself: the *sum symbols* (`union`, `xor`, the user-defined AC symbols;
  `NormaliseXor.lean`), the symbols of Diffie-Hellman (`NormaliseDH.lean`) and those of bilinear
  pairing (`NormaliseBP.lean`). Every other symbol it rewrites at the root with the theory's own
  equations. The families of normalised symbols do not share symbols. This file states what a
  family must provide, and proves the theorem once for all of them.

  The setting (`NormModel`, `NormRules`). `N` lists the normalised symbols, and `S` the symbols
  whose applications the model keeps flat: the sum symbols and, with Diffie-Hellman, the product
  `mult`, which is flat and sorted as a sum without unit is (`multSym`). The canonical messages
  are those of `NormaliseXor.lean` for `S` (`Canonical S fv pv`, with the embedding `embedS`):
  every application of a symbol of `S` is a chain whose elements are in the model's order. The
  normal forms of the symbols that are not flat (`exp`, `inv`, `pmult`, `em`, …) are not a matter
  of shape. They are conditions on the root of a value, and we keep them as an invariant `I` of
  values (`ValueInv`), which each instance chooses (`DHC` for Diffie-Hellman).

  What a family provides for each of its symbols `f` (`NormalisesOn`): for canonical,
  irreducible arguments `ms` whose values satisfy `I`, a canonical, irreducible message `m`
  whose value satisfies `I` and is the value that `app` computes for `f(ms)`, and which equals
  `f(ms)` modulo the equations if the sums and products of `f(ms)` have two arguments.

  From this we prove, for all families at once:
  * every message has a canonical normal form with the same value (`exists_canonical_norm`, one
    induction over messages), so messages with the same value are equal modulo the equations
    (`eqE_of_val_eq_norm`);
  * each instance of an equation of the theory has equal values on both sides
    (`val_rule_norm`, by confluence), and the values respect all equations if each family's
    equations hold of the values (`val_respects_norm`);
  * a canonical normal form is its own value (`selfValued_norm`), if for each family an
    application whose root satisfies `I` is its own value; hence a value that is an application
    can be taken apart (`val_node_inv_norm`, `val_sum_inv_norm`).

  The file then gives two families in this form: the sum symbols (`sum_normalisesOn`,
  `val_sumEq_norm`, `val_nest_norm`; the proofs are those of `NormaliseXor.lean`, in a setting
  with other normalised symbols) and Diffie-Hellman (`dh_normalisesOn`, `val_dhEquations_norm`,
  `dhApp_of_dhc`, `val_chain_mult`; the lemmas of `NormaliseDH.lean` about products, inverses and
  powers of canonical arguments, for the canonical messages of this file). Bilinear pairing is
  in `NormaliseBP.lean`, and the theorem for a signature with any combination of the built-ins
  in `NormaliseAll.lean`.
-/
import TamarinDyLean.Equations.NormaliseDH

set_option linter.unusedSectionVars false

namespace Tamarin

open Semantics

open DY

variable {FN PN : Type} [DecidableEq FN] [DecidableEq PN]

/-- The product `a*b`, the inverse `inv(a)`, the unit `1` and the power `a^b`, as messages. -/
local notation:70 a:70 " ⋆ " b:71 => Semantics.Term.app "mult" [a, b]
local notation:max a:max "⁻¹" => Semantics.Term.app "inv" [a]
local notation "𝟙" => Semantics.Term.app "one" []
local notation:75 a:76 " ^^ " b:75 => Semantics.Term.app "exp" [a, b]

/-! # Part 1: the setting, and what holds for all families -/

section Setting

variable [Bytes.Def] [Bytes.Has AppF]
variable [Bytes.Has Literal.BytesPart.Functor] [Bytes.Has Random.BytesPart.Functor]
variable {fv : FN → Bytes} {pv : PN → Bytes}
variable {sig : Signature} {S : List ACSym} {N : List String} {R : List Equation}
variable {I : Bytes → Prop} {E : List Equation}

/-- **The setting.** `N` lists the symbols that the normalising constructor `app` normalises
    itself, and `S` the symbols among them whose applications it keeps flat. A symbol outside
    `N` is rewritten at the root with the first equation that matches. No unit of a symbol of
    `S` is in `N`, and neither is `⊥`, which stands for an unbound variable of an equation in
    the model (`instEquationTerm`). -/
structure NormModel (sig : Signature) (S : List ACSym) (N : List String) : Prop where
  syms : SumSyms S
  names : ∀ s ∈ S, s.name ∈ N
  units : ∀ s ∈ S, ∀ e, s.unit = some e → e ∉ N
  bot : "⊥" ∉ N
  other : ∀ f, f ∉ N → ∀ args : List Bytes, app sig f args =
    match sig.rules.findSome? (fun r => r.rewrite? f args) with
    | some b => b
    | none => node f args

/-- The equations of the theorem's hypotheses: root rewriting with them gives normal forms
    (`RootStable`; subterm-convergent equations are an instance), they mention no normalised
    symbol, and no left-hand side is the unit of a symbol of `S`. -/
structure NormRules (S : List ACSym) (N : List String) (R : List Equation) : Prop where
  stable : RootStable R
  free : ∀ r ∈ R, r.lhs.avoids N = true ∧ r.rhs.avoids N = true
  unit : ∀ r ∈ R, ∀ g ps, r.lhs = .app g ps → ∀ s ∈ S, s.unit ≠ some g

theorem NormModel.sumOf_eq_none (hM : NormModel sig S N) {f : String} (hf : f ∉ N) : sumOf S f = none :=
  Tamarin.sumOf_none.2 fun s hs e => hf (e ▸ hM.names s hs)

theorem NormModel.sumNames_sub (hM : NormModel sig S N) : ∀ f ∈ sumNames S, f ∈ N := by
  intro f hf
  obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hf
  exact hM.names s hs

/-- The equations mention no symbol of `S`. -/
theorem NormRules.sumFree (hM : NormModel sig S N) (hR : NormRules S N R) :
    ∀ r ∈ R, r.lhs.avoids (sumNames S) = true ∧ r.rhs.avoids (sumNames S) = true :=
  fun r hr => ⟨EquationTerm.avoids_mono hM.sumNames_sub _ (hR.free r hr).1,
    EquationTerm.avoids_mono hM.sumNames_sub _ (hR.free r hr).2⟩

/-- No left-hand side is an application of a normalised symbol. -/
theorem NormRules.lhsNot (hR : NormRules S N R) : Flat.LhsNot N R := by
  intro r hr
  obtain ⟨g, ps, hl⟩ := hR.stable.lhs r hr
  have := (hR.free r hr).1
  rw [hl] at this
  exact ⟨g, ps, hl, (EquationTerm.avoids_app this).1⟩

/-- **The invariant of values.** `I` holds of the names and fresh values, of an application of
    a symbol outside `N` whose arguments satisfy it, and of the arguments of every application
    that satisfies it. An instance chooses `I` so that it says, for the normalised symbols that
    are not flat, that an application is in normal form at its root. -/
structure ValueInv (N : List String) (I : Bytes → Prop) : Prop where
  atom : ∀ b : Bytes, b.view? AppF = none → I b
  app : ∀ f bs, f ∉ N → (∀ b ∈ bs, I b) → I (Tamarin.node f bs)
  args : ∀ f bs, I (Tamarin.node f bs) → ∀ b ∈ bs, I b

theorem canonical_appClosed_norm (hM : NormModel sig S N) : Flat.AppClosed N (Canonical S fv pv) where
  app f args hf h := .app f args (hM.sumOf_eq_none hf) h
  args _ _ hf h := h.app_args hM.syms rfl (hM.sumOf_eq_none hf)

theorem ValueInv.appClosed (hM : NormModel sig S N) (hI : ValueInv N I) :
    Flat.AppClosed N (fun m : Semantics.Msg FN PN => I (m.embedS S fv pv)) where
  app f args hf h := by
    rw [embedS_app (hM.sumOf_eq_none hf)]
    refine hI.app f _ hf (fun b hb => ?_)
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hb
    exact h a ha
  args f args hf h := by
    rw [embedS_app (hM.sumOf_eq_none hf)] at h
    exact fun a ha => hI.args f _ h _ (List.mem_map_of_mem ha)

theorem sumBinary_appClosed_norm (hM : NormModel sig S N) :
    Flat.AppClosed N (Semantics.Term.SumBinary S (FN := FN) (PN := PN)) where
  app f args hf h := sumBinary_appClosed.app f args (hM.sumOf_eq_none hf) h
  args f args hf h := sumBinary_appClosed.args f args (hM.sumOf_eq_none hf) h

/-- `app` on the values of canonical messages, for a symbol that is not normalised: the value
    of the root normal form. -/
theorem app_embedS_norm (hd : AtomEmbedding fv pv) (hM : NormModel sig S N) (hR : NormRules S N sig.rules)
    {f : String} (hf : f ∉ N) {args : List (Semantics.Msg FN PN)} (hargs : ∀ a ∈ args, Canonical S fv pv a) :
    app sig f (args.map (Semantics.Term.embedS S fv pv)) = (rootNf sig.rules f args).embedS S fv pv := by
  rw [hM.other f hf]
  unfold rootNf
  rw [findSome?_congr_map (fun r hr => rewrite?_embedS hd hM.syms (hR.sumFree hM r hr) f hargs)]
  cases sig.rules.findSome? (fun r => r.grewrite? f args) with
  | some t => rfl
  | none => simp [embedS_app (hM.sumOf_eq_none hf)]

/-- **What a family provides for a symbol `f` that it normalises.** For canonical, irreducible
    arguments whose values satisfy the invariant, there is a canonical, irreducible message
    whose value satisfies the invariant and is the value that `app` computes for the
    application, and which equals the application modulo the equations `E` if the sums and
    products of the application have two arguments. -/
def NormalisesOn (sig : Signature) (S : List ACSym) (fv : FN → Bytes) (pv : PN → Bytes)
    (I : Bytes → Prop) (E : List Equation) (f : String) : Prop :=
  ∀ ms : List (Semantics.Msg FN PN),
    (∀ m ∈ ms, Canonical S fv pv m ∧ Irreducible sig.rules m ∧ I (m.embedS S fv pv)) →
    ∃ m, Canonical S fv pv m ∧ Irreducible sig.rules m ∧ I (m.embedS S fv pv) ∧
      m.embedS S fv pv = app sig f (ms.map (Semantics.Term.embedS S fv pv)) ∧
      ((Semantics.Term.app f ms).SumBinary S → m.SumBinary S ∧ EqE E (.app f ms) m)

/-- The conclusion of the induction over messages: every message has a canonical normal form
    with the same value. -/
def HasCanonical (sig : Signature) (S : List ACSym) (fv : FN → Bytes) (pv : PN → Bytes)
    (I : Bytes → Prop) (E : List Equation) : Prop :=
  ∀ t : Semantics.Msg FN PN, ∃ m, Canonical S fv pv m ∧ Irreducible sig.rules m ∧ I (m.embedS S fv pv) ∧
    t.val sig fv pv = m.embedS S fv pv ∧ (t.SumBinary S → m.SumBinary S ∧ EqE E t m)

/-- **Every message's value is the value of a canonical normal form**, if every normalised
    symbol is normalised on canonical arguments (`NormalisesOn`). The value satisfies the
    invariant, and a message whose sums and products have two arguments equals its canonical
    normal form modulo the equations. -/
theorem exists_canonical_norm (hd : AtomEmbedding fv pv) (hM : NormModel sig S N)
    (hR : NormRules S N sig.rules) (hI : ValueInv N I) (hE : ∀ r ∈ sig.rules, r ∈ E)
    (hfam : ∀ f ∈ N, NormalisesOn sig S fv pv I E f) : HasCanonical sig S fv pv I E := by
  have hS := hM.syms
  have hl := hR.stable.lhs
  intro t
  induction t using Semantics.Msg.ind with
  | hpub p =>
    exact ⟨.pub p, .pub p, irreducible_atom hl (by simp),
      by simp only [Semantics.Term.embedS]; exact hI.atom _ (hd.pv_app p),
      by simp [Semantics.Term.val, Semantics.Term.embedS], fun _ => ⟨.pub p, .refl _⟩⟩
  | hfresh n =>
    exact ⟨.fresh n, .fresh n, irreducible_atom hl (by simp),
      by simp only [Semantics.Term.embedS]; exact hI.atom _ (hd.fv_app n),
      by simp [Semantics.Term.val, Semantics.Term.embedS], fun _ => ⟨.fresh n, .refl _⟩⟩
  | happ f args ih =>
    classical
    let g : Semantics.Msg FN PN → Semantics.Msg FN PN := fun a => if h : a ∈ args then Classical.choose (ih a h) else a
    have hg : ∀ a ∈ args, Canonical S fv pv (g a) ∧ Irreducible sig.rules (g a) ∧
        I ((g a).embedS S fv pv) ∧ a.val sig fv pv = (g a).embedS S fv pv ∧
        (a.SumBinary S → (g a).SumBinary S ∧ EqE E a (g a)) := by
      intro a ha
      simp only [g, ha, dite_true]
      exact Classical.choose_spec (ih a ha)
    have hcanon : ∀ m ∈ args.map g, Canonical S fv pv m := by
      intro m hm; obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hm; exact (hg a ha).1
    have hirr : ∀ m ∈ args.map g, Irreducible sig.rules m := by
      intro m hm; obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hm; exact (hg a ha).2.1
    have hinv : ∀ m ∈ args.map g, I (m.embedS S fv pv) := by
      intro m hm; obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hm; exact (hg a ha).2.2.1
    have hval : (Semantics.Term.app f args).val sig fv pv =
        app sig f ((args.map g).map (Semantics.Term.embedS S fv pv)) := by
      simp only [Semantics.Term.val, List.map_map]
      congr 1
      exact List.map_congr_left (fun a ha => (hg a ha).2.2.2.1)
    -- A message whose sums have two arguments equals the application to the canonical arguments.
    have hcongr : (Semantics.Term.app f args).SumBinary S →
        EqE E (.app f args) (.app f (args.map g)) ∧ (Semantics.Term.app f (args.map g)).SumBinary S := by
      intro hb
      cases hb with
      | app _ _ hlen hargs =>
        refine ⟨?_, .app f _ (fun s hs hn => by simpa using hlen s hs hn) ?_⟩
        · simpa using EqE.congr_args (E := E) f g [] args (fun a ha => ((hg a ha).2.2.2.2 (hargs a ha)).2)
        · intro m hm
          obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hm
          exact ((hg a ha).2.2.2.2 (hargs a ha)).1
    by_cases hf : f ∈ N
    · obtain ⟨m, hc, hi, hIm, hfl, h2⟩ := hfam f hf (args.map g)
        (fun m hm => ⟨hcanon m hm, hirr m hm, hinv m hm⟩)
      refine ⟨m, hc, hi, hIm, by rw [hval, hfl], fun hb => ?_⟩
      obtain ⟨hcg, hb'⟩ := hcongr hb
      obtain ⟨hbm, heq⟩ := h2 hb'
      exact ⟨hbm, hcg.trans heq⟩
    · have happ := app_embedS_norm hd hM hR hf hcanon
      have hnf : nf sig.rules (.app f (args.map g)) = rootNf sig.rules f (args.map g) := by
        rw [nf_app]
        congr 1
        conv => rhs; rw [← List.map_id (args.map g)]
        exact List.map_congr_left (fun m hm => nf_self_of_irreducible (hirr m hm))
      refine ⟨nf sig.rules (.app f (args.map g)), ?_, hR.stable.nf_irreducible _, ?_, ?_, fun hb => ?_⟩
      · rw [hnf]
        exact Flat.rootNf_pres (canonical_appClosed_norm hM) (Canonical.bot hS) hR.free hf hcanon
      · rw [hnf]
        refine Flat.rootNf_pres (P := fun m => I (m.embedS S fv pv)) (hI.appClosed hM) ?_ hR.free hf hinv
        exact (hI.appClosed (fv := fv) (pv := pv) hM).app "⊥" [] hM.bot (by simp)
      · rw [hval, happ, hnf]
      · obtain ⟨hcg, hb'⟩ := hcongr hb
        refine ⟨?_, hcg.trans ((EqE.of_steps (nf_steps sig.rules _)).mono hE)⟩
        rw [hnf]
        exact Flat.rootNf_pres (sumBinary_appClosed_norm hM) (Semantics.Term.SumBinary.bot hS) hR.free hf
          ((sumBinary_appClosed_norm hM).args f _ hf hb')

/-- **The values decide the equations**, for messages whose sums and products have two
    arguments: messages with the same value are equal modulo the equations. -/
theorem eqE_of_val_eq_norm (hd : AtomEmbedding fv pv) (hS : SumSyms S)
    (hex : HasCanonical sig S fv pv I E) {t u : Semantics.Msg FN PN} (ht : t.SumBinary S)
    (hu : u.SumBinary S) (h : t.val sig fv pv = u.val sig fv pv) : EqE E t u := by
  obtain ⟨mt, hmt, -, -, hvt, hbt⟩ := hex t
  obtain ⟨mu, hmu, -, -, hvu, hbu⟩ := hex u
  have he : mt = mu := hmt.embedS_inj hd hS hmu (hvt.symm.trans (h.trans hvu))
  subst he
  exact (hbt ht).2.trans (hbu hu).2.symm

/-- **Each instance of an equation of the theory has equal values on both sides**: both are
    the value of the normal form (`nf`) of the instance with canonical messages, and these are
    equal by confluence. -/
theorem val_rule_norm (hd : AtomEmbedding fv pv) (hM : NormModel sig S N) (hR : NormRules S N sig.rules)
    (hex : HasCanonical sig S fv pv I E) (hc : Confluent FN PN sig.rules) {r : Equation}
    (hr : r ∈ sig.rules) (θ : Nat → Semantics.Msg FN PN) :
    (r.lhs.inst θ).val sig fv pv = (r.rhs.inst θ).val sig fv pv := by
  classical
  let m : Nat → Semantics.Msg FN PN := fun n => Classical.choose (hex (θ n))
  have hm : ∀ n, Canonical S fv pv (m n) ∧ Irreducible sig.rules (m n) ∧
      (θ n).val sig fv pv = (m n).embedS S fv pv :=
    fun n => let h := Classical.choose_spec (hex (θ n)); ⟨h.1, h.2.1, h.2.2.2.1⟩
  have key : ∀ p : EquationTerm, p.avoids N = true →
      (p.inst θ).val sig fv pv = (nf sig.rules (p.inst m)).embedS S fv pv ∧
        Canonical S fv pv (nf sig.rules (p.inst m)) := by
    intro p
    induction p using EquationTerm.ind with
    | hvar n =>
      intro _
      simp only [EquationTerm.inst_var]
      rw [nf_self_of_irreducible (hm n).2.1]
      exact ⟨(hm n).2.2, (hm n).1⟩
    | happ g ps ih =>
      intro hu
      obtain ⟨hg, hps⟩ := EquationTerm.avoids_app hu
      have hcan : ∀ a ∈ ps.map (fun p => nf sig.rules (p.inst m)), Canonical S fv pv a := by
        intro a ha
        obtain ⟨p, hp, rfl⟩ := List.mem_map.1 ha
        exact (ih p hp (hps p hp)).2
      rw [EquationTerm.inst_app, EquationTerm.inst_app, nf_app, List.map_map]
      refine ⟨?_, Flat.rootNf_pres (canonical_appClosed_norm hM) (Canonical.bot hM.syms) hR.free hg hcan⟩
      simp only [Semantics.Term.val, List.map_map]
      have hv : ps.map ((fun a => a.val sig fv pv) ∘ fun p => p.inst θ) =
          (ps.map (fun p => nf sig.rules (p.inst m))).map (Semantics.Term.embedS S fv pv) := by
        rw [List.map_map]
        exact List.map_congr_left (fun p hp => (ih p hp (hps p hp)).1)
      rw [hv, app_embedS_norm hd hM hR hg hcan]
      rfl
  rw [(key r.lhs (hR.free r hr).1).1, (key r.rhs (hR.free r hr).2).1,
    (hR.stable.eqE_iff_nf hc).1 (.step (.root hr m))]

/-- **The values respect the equations** (all messages), if each instance of an equation `F` of
    the families has equal values on both sides. -/
theorem val_respects_norm (hd : AtomEmbedding fv pv) (hM : NormModel sig S N) (hR : NormRules S N sig.rules)
    (hex : HasCanonical sig S fv pv I E) (hc : Confluent FN PN sig.rules) {F : List Equation}
    (hF : ∀ r ∈ F, ∀ θ : Nat → Semantics.Msg FN PN, (r.lhs.inst θ).val sig fv pv = (r.rhs.inst θ).val sig fv pv)
    {t u : Semantics.Msg FN PN} (h : EqE (sig.rules ++ F) t u) : t.val sig fv pv = u.val sig fv pv := by
  induction h with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | step hs =>
    induction hs with
    | arg f pre post _ ih => simp only [Semantics.Term.val, List.map_append, List.map_cons, ih]
    | root hr θ =>
      rcases List.mem_append.1 hr with hr | hr
      · exact val_rule_norm hd hM hR hex hc hr θ
      · exact hF _ hr θ

/-- A canonical normal form whose value satisfies the invariant is its own value. -/
def SelfValued (sig : Signature) (S : List ACSym) (fv : FN → Bytes) (pv : PN → Bytes)
    (I : Bytes → Prop) : Prop :=
  ∀ m : Semantics.Msg FN PN, Canonical S fv pv m → Irreducible sig.rules m → I (m.embedS S fv pv) →
    m.val sig fv pv = m.embedS S fv pv

/-- **A canonical normal form is its own value**, if for each family an application that
    satisfies the invariant is its own value: `hnode` for a normalised symbol that is not flat,
    `hchain` for a chain of a flat symbol whose elements are their own values. -/
theorem selfValued_norm (hd : AtomEmbedding fv pv) (hM : NormModel sig S N)
    (hR : NormRules S N sig.rules) (hI : ValueInv N I)
    (hnode : ∀ f ∈ N, sumOf S f = none → ∀ bs : List Bytes, I (node f bs) → app sig f bs = node f bs)
    (hchain : ∀ s ∈ S, ∀ L : List (Semantics.Msg FN PN), L.length ≠ 1 → (s.unit.isSome = true → L ≠ []) →
      (∀ x ∈ L, x.IsElem s) → (∀ x ∈ L, x.val sig fv pv = x.embedS S fv pv) →
      s.Ordered (L.map (Semantics.Term.embedS S fv pv)) → I ((nest s L).embedS S fv pv) →
      (nest s L).val sig fv pv = (nest s L).embedS S fv pv) :
    SelfValued sig S fv pv I := by
  intro m h
  induction h with
  | fresh n => intro _ _; simp [Semantics.Term.val, Semantics.Term.embedS]
  | pub p => intro _ _; simp [Semantics.Term.val, Semantics.Term.embedS]
  | app f args hf ha ih =>
    intro hirr hi
    rw [embedS_app hf] at hi ⊢
    have hargs : args.map (fun a => a.val sig fv pv) = args.map (Semantics.Term.embedS S fv pv) :=
      List.map_congr_left (fun a ha' => ih a ha' (hirr.sub (.arg ha' (.refl _)))
        (hI.args f _ hi _ (List.mem_map_of_mem ha')))
    simp only [Semantics.Term.val]
    rw [hargs]
    by_cases hN : f ∈ N
    · exact hnode f hN hf _ hi
    · rw [app_embedS_norm hd hM hR hN ha, rootNf_of_irreducible hirr, embedS_app hf]
  | sum s L hs hl hne hc he ho ih =>
    intro hirr hi
    have hi' := hi
    rw [embedS_nest_node hd hM.syms hs he hl hne] at hi'
    refine hchain s hs L hl hne he (fun x hx => ih x hx (hirr.sub ?_)
      (hI.args s.name _ hi' _ (List.mem_map_of_mem hx))) ho hi
    exact sub_of_mem_nestElems (s := s) (by rw [nestElems_nest he]; exact hx)

/-- **Taking an application apart.** If an application `f(bs)` of a symbol that is not flat is
    the value of a message `t`, the arguments `bs` are the values of messages `ms`. These are
    canonical normal forms, and if the sums and products of `t` have two arguments, so have
    theirs, and `t` equals `f(ms)` modulo the equations. -/
theorem val_node_inv_norm (hd : AtomEmbedding fv pv) (hS : SumSyms S) (hI : ValueInv N I)
    (hex : HasCanonical sig S fv pv I E) (hself : SelfValued sig S fv pv I)
    {f : String} (hf : sumOf S f = none) {bs : List Bytes} {t : Semantics.Msg FN PN}
    (h : t.val sig fv pv = node f bs) :
    ∃ ms : List (Semantics.Msg FN PN), bs = ms.map (Semantics.Term.val sig fv pv) ∧
      (∀ m ∈ ms, Canonical S fv pv m ∧ Irreducible sig.rules m) ∧
      (t.SumBinary S → (∀ m ∈ ms, m.SumBinary S) ∧ EqE E t (.app f ms)) := by
  obtain ⟨m, hm, hirr, hi, hv, hb⟩ := hex t
  rw [hv] at h
  cases hm with
  | fresh n =>
    have := congrArg (fun b => b.view? AppF) h
    simp [Semantics.Term.embedS, hd.fv_app, node_view] at this
  | pub p =>
    have := congrArg (fun b => b.view? AppF) h
    simp [Semantics.Term.embedS, hd.pv_app, node_view] at this
  | app g args hg ha =>
    rw [embedS_app hg] at h hi
    obtain ⟨rfl, rfl⟩ := node_inj h
    have hirr' : ∀ a ∈ args, Irreducible sig.rules a := fun a ha' => hirr.sub (.arg ha' (.refl _))
    refine ⟨args, ?_, fun a ha' => ⟨ha a ha', hirr' a ha'⟩, fun ht => ?_⟩
    · exact (List.map_congr_left (fun a ha' =>
        hself a (ha a ha') (hirr' a ha') (hI.args g _ hi _ (List.mem_map_of_mem ha')))).symm
    · exact ⟨fun a ha' => (hb ht).1.sub (.arg ha' (.refl _)), (hb ht).2⟩
  | sum s L hs hl hne _ he _ =>
    rw [embedS_nest_node hd hS hs he hl hne] at h
    obtain ⟨rfl, -⟩ := node_inj h
    rw [hS.sumOf_name hs] at hf
    cases hf

/-- **Taking a sum or a product apart.** If an application `f(bs)` of a flat symbol is the value
    of a message `t`, its elements `bs` are the values of messages `ms`. These are canonical
    normal forms, none is an application of the same symbol or its unit, and if the sums and
    products of `t` have two arguments, so have theirs, and `t` equals the chain of `ms` modulo
    the equations. -/
theorem val_sum_inv_norm (hd : AtomEmbedding fv pv) (hS : SumSyms S) (hI : ValueInv N I)
    (hex : HasCanonical sig S fv pv I E) (hself : SelfValued sig S fv pv I)
    {s : ACSym} (hs : s ∈ S) {bs : List Bytes} {t : Semantics.Msg FN PN}
    (h : t.val sig fv pv = node s.name bs) :
    ∃ ms : List (Semantics.Msg FN PN), bs = ms.map (Semantics.Term.val sig fv pv) ∧
      (∀ m ∈ ms, Canonical S fv pv m ∧ Irreducible sig.rules m ∧ m.IsElem s) ∧
      (t.SumBinary S → (∀ m ∈ ms, m.SumBinary S) ∧ EqE E t (nest s ms)) := by
  obtain ⟨m, hm, hirr, hi, hv, hb⟩ := hex t
  obtain ⟨h1, h2, h3, -⟩ := hm.nestElems_spec hS hs
  have hirr' : ∀ x ∈ nestElems s m, Irreducible sig.rules x := fun x hx => hirr.sub (sub_of_mem_nestElems hx)
  have hargs := hm.acArgs_embedS hd hS hs
  rw [← hv, h, acArgs_sum] at hargs
  rw [← hv, h] at hi
  refine ⟨nestElems s m, ?_, fun x hx => ⟨h1 x hx, hirr' x hx, h2 x hx⟩, fun ht => ?_⟩
  · rw [hargs]
    exact (List.map_congr_left (fun x hx => hself x (h1 x hx) (hirr' x hx)
      (hI.args s.name bs hi _ (by rw [hargs]; exact List.mem_map_of_mem hx)))).symm
  · refine ⟨fun x hx => (hb ht).1.sub (sub_of_mem_nestElems hx), ?_⟩
    rw [h3]
    exact (hb ht).2

end Setting

/-! # Part 2: the family of sum symbols

  A sum symbol `s` of `S` that `app` normalises with `mkAC` is normalised on canonical
  arguments: the elements of the arguments are sorted by their values and, with a unit,
  cancelled in pairs. The proofs are those of `exists_canonical`, `val_sumEq` and `val_nest`
  (`NormaliseXor.lean`), in a setting in which other symbols are normalised too. -/

section Sums

variable [Bytes.Def] [Bytes.Has AppF]
variable [Bytes.Has Literal.BytesPart.Functor] [Bytes.Has Random.BytesPart.Functor]
variable {fv : FN → Bytes} {pv : PN → Bytes}
variable {sig : Signature} {S : List ACSym} {N : List String}
variable {I : Bytes → Prop} {E : List Equation}

/-- The elements of a value that satisfies the invariant satisfy it. -/
theorem inv_acArgs (hI : ValueInv N I) (s : ACSym) {b : Bytes} (hi : I b) : ∀ y ∈ acArgs s b, I y := by
  intro y hy
  unfold acArgs at hy
  cases hv : b.view? AppF with
  | none => simp only [hv, List.mem_singleton] at hy; subst hy; exact hi
  | some x =>
    simp only [hv] at hy
    split at hy
    · rw [eq_node_of_view' hv] at hi
      exact hI.args _ _ hi y hy
    · split at hy
      · simp at hy
      · simp only [List.mem_singleton] at hy; subst hy; exact hi

/-- A sum of values that satisfy the invariant satisfies it, if applications of the sum symbol
    do. -/
theorem inv_ofElems (hM : NormModel sig S N) (hI : ValueInv N I) {s : ACSym} (hs : s ∈ S)
    (hIs : ∀ bs : List Bytes, (∀ b ∈ bs, I b) → I (node s.name bs)) :
    ∀ l : List Bytes, (∀ b ∈ l, I b) → I (s.ofElems l)
  | [], _ => by
    cases hu : s.unit with
    | none => rw [ACSym.ofElems_nil_none hu]; exact hIs [] (by simp)
    | some e => rw [ACSym.ofElems_nil_unit hu]; exact hI.app e [] (hM.units s hs e hu) (by simp)
  | [x], h => by rw [ACSym.ofElems_single]; exact h x (by simp)
  | x :: y :: r, h => by rw [ACSym.ofElems_cons_cons]; exact hIs _ h

/-- A chain of irreducible elements is irreducible: no equation rewrites a sum or a unit. -/
theorem irreducible_nest_norm {R : List Equation} (hM : NormModel sig S N) (hR : NormRules S N R) {s : ACSym} (hs : s ∈ S) :
    ∀ {L : List (Semantics.Msg FN PN)}, (∀ x ∈ L, Irreducible R x) → Irreducible R (nest s L)
  | [], _ => by
    cases hu : s.unit with
    | none =>
      simp only [nest, hu]
      exact Flat.irreducible_sym hR.lhsNot (hM.names s hs) (by simp)
    | some e =>
      simp only [nest, hu]
      refine irreducible_app hR.stable.lhs (fun r hr => ?_) (by simp)
      obtain ⟨g, ps, hl⟩ := hR.stable.lhs r hr
      have hne : g ≠ e := fun e' => hR.unit r hr g ps hl s hs (by rw [hu, e'])
      unfold Equation.grewrite?
      rw [hl]
      simp [hne]
  | [x], h => h x (by simp)
  | x :: y :: r, h => by
    simp only [nest]
    refine Flat.irreducible_sym hR.lhsNot (hM.names s hs) ?_
    intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · exact h a (by simp)
    · exact irreducible_nest_norm hM hR hs (fun z hz => h z (List.mem_cons_of_mem _ hz))

/-- **A sum symbol is normalised on canonical arguments.** -/
theorem sum_normalisesOn (hd : AtomEmbedding fv pv) (hM : NormModel sig S N)
    (hR : NormRules S N sig.rules) (hI : ValueInv N I) {s : ACSym} (hs : s ∈ S)
    (hsum : ∀ args : List Bytes, app sig s.name args = mkAC s args)
    (hIs : ∀ bs : List Bytes, (∀ b ∈ bs, I b) → I (node s.name bs))
    (hE : ∀ r ∈ s.eqs, r ∈ E) : NormalisesOn sig S fv pv I E s.name := by
  have hS := hM.syms
  intro ms hms
  -- the elements of the arguments, sorted by their values, equal ones cancelled
  let k := Semantics.Term.embedS S fv pv
  let F := ms.flatMap (nestElems s)
  have hF : (ms.map k).flatMap (acArgs s) = F.map k := by
    rw [List.flatMap_map, List.map_flatMap]
    exact flatMap_congr' (fun m hm => (hms m hm).1.acArgs_embedS hd hS hs)
  have hFel : ∀ x ∈ F, Canonical S fv pv x ∧ x.IsElem s ∧ I (k x) ∧ ∃ m ∈ ms, Sub x m := by
    intro x hx
    obtain ⟨m, hm, hxm⟩ := List.mem_flatMap.1 hx
    obtain ⟨h1, h2, -, -⟩ := (hms m hm).1.nestElems_spec hS hs
    refine ⟨h1 x hxm, h2 x hxm, ?_, m, hm, sub_of_mem_nestElems hxm⟩
    refine inv_acArgs hI s (hms m hm).2.2 _ ?_
    rw [(hms m hm).1.acArgs_embedS hd hS hs]
    exact List.mem_map_of_mem hxm
  let K := normBy s k F
  have hKel : ∀ x ∈ K, Canonical S fv pv x ∧ x.IsElem s ∧ I (k x) ∧ ∃ m ∈ ms, Sub x m :=
    fun x hx => hFel x (mem_normBy hx)
  have hKmap : K.map k = s.norm (F.map k) := map_normBy s k F
  have hK : (nest s K).embedS S fv pv = s.ofElems (K.map k) :=
    embedS_nest hd hS hs (fun x hx => (hKel x hx).2.1)
  have hvalK : (nest s K).embedS S fv pv = app sig s.name (ms.map k) := by
    rw [hsum, mkAC_eq_ofElems, hF, ← hKmap, hK]
  have hinj : ∀ a ∈ F, ∀ b ∈ F, k a = k b → a = b :=
    fun a ha b hb e => (hFel a ha).1.embedS_inj hd hS (hFel b hb).1 e
  refine ⟨nest s K, ?_, ?_, ?_, hvalK, ?_⟩
  · by_cases hlen : K.length = 1
    · obtain ⟨x, hx⟩ := List.length_eq_one_iff.1 hlen
      have := (hKel x (by simp [hx])).1
      rw [hx]; exact this
    · by_cases hne : s.unit.isSome = true ∧ K = []
      · obtain ⟨e, he⟩ := Option.isSome_iff_exists.1 hne.1
        rw [hne.2]
        simp only [nest, he]
        exact .app e [] (hS.sumOf_unit hs he) (by simp)
      · refine .sum s K hs hlen (fun h1 h2 => hne ⟨h1, h2⟩) (fun x hx => (hKel x hx).1)
          (fun x hx => (hKel x hx).2.1) ?_
        rw [hKmap]
        exact s.norm_ordered _
  · refine irreducible_nest_norm hM hR hs (fun x hx => ?_)
    obtain ⟨-, -, -, m, hm, hsub⟩ := hKel x hx
    exact (hms m hm).2.1.sub hsub
  · rw [hK]
    refine inv_ofElems hM hI hs hIs _ (fun b hb => ?_)
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hb
    exact (hKel x hx).2.2.1
  · intro hb
    cases hb with
    | app _ _ hlen hargs =>
      obtain ⟨a, b, rfl⟩ : ∃ a b, ms = [a, b] := by
        match ms, hlen s hs rfl with
        | [a, b], _ => exact ⟨a, b, rfl⟩
      have hba := hargs a (by simp)
      have hbb := hargs b (by simp)
      have hFab : F = nestElems s a ++ nestElems s b := by simp [F]
      refine ⟨sumBinary_nest hS hs ?_ ?_, ?_⟩
      · intro hu
        refine normBy_ne_nil hu ?_
        rw [hFab]
        have := hba.nestElems_ne_nil hs hu
        simp [this]
      · intro x hx
        obtain ⟨-, -, -, m, hm, hsub⟩ := hKel x hx
        exact (hargs m hm).sub hsub
      · have e1 : EqE E (.app s.name [nest s (nestElems s a), nest s (nestElems s b)]) (nest s K) := by
          refine (EqE.nest_append hE
            (fun hu => ⟨hba.nestElems_ne_nil hs hu, hbb.nestElems_ne_nil hs hu⟩)).trans ?_
          rw [← hFab]
          exact EqE.nest_normBy hE k F hinj
        rw [((hms a (by simp)).1.nestElems_spec hS hs).2.2.1,
          ((hms b (by simp)).1.nestElems_spec hS hs).2.2.1] at e1
        exact e1

/-- The value of a unit is the unit. -/
theorem val_unit_norm (hM : NormModel sig S N) (hR : NormRules S N sig.rules) {s : ACSym} (hs : s ∈ S)
    {e : String} (hu : s.unit = some e) :
    (Semantics.Term.app e [] : Semantics.Msg FN PN).val sig fv pv = node e [] := by
  have hnone : sig.rules.findSome? (fun r => r.rewrite? e ([] : List Bytes)) = none := by
    apply List.findSome?_eq_none_iff.2
    intro r hr
    unfold Equation.rewrite?
    cases hl : r.lhs using EquationTerm.cases with
    | var n => rfl
    | app g ps =>
      have : g ≠ e := fun e' => hR.unit r hr g ps hl s hs (by rw [hu, e'])
      simp [this]
  simp only [Semantics.Term.val, List.map_nil]
  rw [hM.other e (hM.units s hs e hu), hnone]

/-- **Each instance of an equation of a sum symbol has equal values on both sides.** -/
theorem val_sumEq_norm (hd : AtomEmbedding fv pv) (hM : NormModel sig S N) (hR : NormRules S N sig.rules)
    (hex : HasCanonical sig S fv pv I E) {s : ACSym} (hs : s ∈ S)
    (hsum : ∀ args : List Bytes, app sig s.name args = mkAC s args) {r : Equation} (hr : r ∈ s.eqs)
    (θ : Nat → Semantics.Msg FN PN) : (r.lhs.inst θ).val sig fv pv = (r.rhs.inst θ).val sig fv pv := by
  have hnf : ∀ t : Semantics.Msg FN PN, SumNF s (t.val sig fv pv) := by
    intro t
    obtain ⟨m, hm, -, -, hv, -⟩ := hex t
    rw [hv]
    exact hm.sumNF hd hM.syms hs
  have hsum' : ∀ args : List (Semantics.Msg FN PN), (Semantics.Term.app s.name args).val sig fv pv =
      mkAC s (args.map (Semantics.Term.val sig fv pv)) := by
    intro args
    simp only [Semantics.Term.val]
    exact hsum _
  rw [ACSym.eqs_eq] at hr
  rcases List.mem_append.1 hr with hr | hr
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · simp only [EquationTerm.inst_var, EquationTerm.inst_app, List.map_cons, List.map_nil, hsum']
      exact mkAC_assoc (hnf _).flat (hnf _).flat (hnf _).flat
    · simp only [EquationTerm.inst_var, EquationTerm.inst_app, List.map_cons, List.map_nil, hsum']
      exact mkAC_comm s _ _
  · cases hu : s.unit with
    | none => rw [hu] at hr; simp at hr
    | some e =>
      rw [hu] at hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      have hunit := val_unit_norm (FN := FN) (PN := PN) (fv := fv) (pv := pv) hM hR hs hu
      rcases hr with rfl | rfl
      · simp only [EquationTerm.inst_var, EquationTerm.inst_app, List.map_cons, List.map_nil, hsum', hunit]
        exact mkAC_unit hu (hnf _)
      · simp only [EquationTerm.inst_var, EquationTerm.inst_app, List.map_cons, List.map_nil, hsum', hunit]
        exact mkAC_self hu _

/-- The value of a chain of a sum symbol whose elements are their own values, in order, is the
    chain. -/
theorem val_nest_norm (hd : AtomEmbedding fv pv) (hS : SumSyms S) {s : ACSym} (hs : s ∈ S)
    (hsum : ∀ args : List Bytes, app sig s.name args = mkAC s args) :
    ∀ {L : List (Semantics.Msg FN PN)}, (s.unit.isSome = true → L ≠ []) → (∀ x ∈ L, x.IsElem s) →
      (∀ x ∈ L, x.val sig fv pv = x.embedS S fv pv) → s.Ordered (L.map (Semantics.Term.embedS S fv pv)) →
      (nest s L).val sig fv pv = (nest s L).embedS S fv pv
  | [], hne, _, _, _ => by
    cases hu : s.unit with
    | none =>
      simp only [nest, hu]
      rw [embedS_sum hS hs]
      simp only [Semantics.Term.val, List.map_nil, List.flatMap_nil]
      rw [hsum, mkAC_eq_ofElems]
      simp only [List.flatMap_nil]
      rw [ACSym.norm_of_ordered s.ordered_nil, ACSym.ofElems_nil_none hu]
    | some e => exact absurd rfl (hne (by simp [hu]))
  | [x], _, _, hv, _ => by simp only [nest]; exact hv x (by simp)
  | x :: y :: r, _, he, hv, ho => by
    have ih := val_nest_norm hd hS hs hsum (L := y :: r) (fun _ => by simp)
      (fun z hz => he z (List.mem_cons_of_mem _ hz))
      (fun z hz => hv z (List.mem_cons_of_mem _ hz)) (ACSym.Ordered.tail ho)
    rw [embedS_nest hd hS hs he]
    have hval : (nest s (x :: y :: r)).val sig fv pv =
        mkAC s [x.val sig fv pv, (nest s (y :: r)).val sig fv pv] := by
      simp only [nest, Semantics.Term.val, List.map_cons, List.map_nil]
      exact hsum _
    rw [hval, hv x (by simp), ih, mkAC_eq_ofElems]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [acArgs_embedS_of_isElem hd hS hs (he x (by simp)),
      acArgs_embedS_nest hd hS hs (L := y :: r) (fun z hz => he z (List.mem_cons_of_mem _ hz))]
    have e : [x.embedS S fv pv] ++ (y :: r).map (Semantics.Term.embedS S fv pv) =
        (x :: y :: r).map (Semantics.Term.embedS S fv pv) := rfl
    rw [e, ACSym.norm_of_ordered ho]

end Sums

/-! # Part 3: the family of Diffie-Hellman

  The product `mult` is a flat symbol: the model keeps a product flat and sorted, as a sum
  without a unit (`multSym`). So the canonical messages of `NormaliseXor.lean` have the shape
  and the order of the model's products, and the lemmas of `NormaliseDH.lean` about products,
  inverses and powers of canonical arguments hold for them. -/

/-- The product `*` (`mult`) as a flat symbol: the model keeps its applications flat and sorted,
    as those of a sum symbol without a unit. -/
def multSym : ACSym := { name := "mult" }

theorem nest_multSym : ∀ L : List (Semantics.Msg FN PN), nest multSym L = Flat.chain "mult" L
  | [] => rfl
  | [_] => rfl
  | x :: y :: r => by
    show Semantics.Term.app "mult" [x, nest multSym (y :: r)] = Semantics.Term.app "mult" [x, Flat.chain "mult" (y :: r)]
    rw [nest_multSym (y :: r)]

theorem isElem_multSym {m : Semantics.Msg FN PN} : m.IsElem multSym ↔ m.isApp "mult" = false := by
  cases m using Semantics.Msg.cases with
  | fresh n => simp [Semantics.Term.IsElem, Semantics.Term.isSum, Semantics.Term.isUnit, Semantics.Term.isApp]
  | pub p => simp [Semantics.Term.IsElem, Semantics.Term.isSum, Semantics.Term.isUnit, Semantics.Term.isApp]
  | app f args =>
    cases args <;> simp [Semantics.Term.IsElem, Semantics.Term.isSum, Semantics.Term.isUnit, Semantics.Term.isApp, multSym]

/-- The products of a message whose sums and products have two arguments have two arguments. -/
theorem Semantics.Term.SumBinary.dhBinary {S : List ACSym} (hmem : multSym ∈ S) {t : Semantics.Msg FN PN}
    (h : t.SumBinary S) : t.DHBinary := by
  induction h with
  | fresh n => exact .fresh n
  | pub p => exact .pub p
  | app f args hlen _ ih => exact .app f args (fun hf => hlen multSym hmem hf.symm) ih

section DHFamily

variable [Bytes.Def] [Bytes.Has AppF]
variable [Bytes.Has Literal.BytesPart.Functor] [Bytes.Has Random.BytesPart.Functor]
variable {fv : FN → Bytes} {pv : PN → Bytes}
variable {sig : Signature} {S : List ACSym} {N : List String} {R : List Equation}
variable {I : Bytes → Prop} {E : List Equation}

/-- How `app` treats the symbols of Diffie-Hellman, in a setting with the flat symbols `S`: it
    normalises them with `dhApp`, the product is a flat symbol, and the other symbols of
    Diffie-Hellman are not. -/
structure DHModel (sig : Signature) (S : List ACSym) : Prop where
  mult : multSym ∈ S
  dh : ∀ f ∈ Signature.dhSyms, ∀ args : List Bytes, app sig f args = dhApp f args
  free : ∀ f ∈ ["inv", "one", "exp", "DH_neutral"], sumOf S f = none

theorem acArgs_multSym : acArgs multSym = unionArgsN "mult" := by
  funext b
  unfold acArgs unionArgsN
  cases b.view? AppF <;> simp [multSym]

/-- A subterm of a canonical message is canonical. -/
theorem Canonical.sub {m : Semantics.Msg FN PN} (h : Canonical S fv pv m) :
    ∀ {x : Semantics.Msg FN PN}, Sub x m → Canonical S fv pv x := by
  induction h with
  | fresh n => intro x hx; cases hx; exact .fresh n
  | pub p => intro x hx; cases hx; exact .pub p
  | app f args hf ha ih =>
    intro x hx
    cases hx with
    | refl => exact .app f args hf ha
    | arg hmem hsub => exact ih _ hmem hsub
  | sum s L hs hl hne hc he ho ih =>
    have aux : ∀ (L : List (Semantics.Msg FN PN)), L ≠ [] → (∀ z ∈ L, Canonical S fv pv z) →
        (∀ z ∈ L, z.IsElem s) → s.Ordered (L.map (Semantics.Term.embedS S fv pv)) →
        (∀ z ∈ L, ∀ {x : Semantics.Msg FN PN}, Sub x z → Canonical S fv pv x) →
        ∀ {x : Semantics.Msg FN PN}, Sub x (nest s L) → Canonical S fv pv x := by
      intro L
      induction L with
      | nil => intro h; exact absurd rfl h
      | cons y r ihr =>
        intro _ hc he ho ih x hx
        rcases r with _ | ⟨z, r'⟩
        · exact ih y (by simp) hx
        · simp only [nest] at hx
          cases hx with
          | refl => exact .sum s (y :: z :: r') hs (by simp) (fun _ => by simp) hc he ho
          | arg hmem hsub =>
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
            rcases hmem with rfl | rfl
            · exact ih _ (by simp) hsub
            · exact ihr (by simp) (fun w hw => hc w (List.mem_cons_of_mem _ hw))
                (fun w hw => he w (List.mem_cons_of_mem _ hw)) (ACSym.Ordered.tail ho)
                (fun w hw => ih w (List.mem_cons_of_mem _ hw)) hsub
    intro x hx
    by_cases hL : L = []
    · subst hL
      have hc0 : Canonical S fv pv (nest s ([] : List (Semantics.Msg FN PN))) := .sum s [] hs hl hne hc he ho
      obtain ⟨args, hsh, hnil⟩ := nest_shape (s := s) (L := ([] : List (Semantics.Msg FN PN))) hl hne
      rw [hsh] at hx hc0
      cases hx with
      | refl => exact hc0
      | arg hmem _ =>
        have : args = [] := by
          cases hu : s.unit with
          | none => simp [nest, hu] at hsh; exact hsh
          | some e => exact absurd rfl (hne (by simp [hu]))
        rw [this] at hmem
        simp at hmem
    · exact aux L hL hc he ho ih hx

/-- **Taking a value apart.** If the value of a canonical message is an application of a symbol
    that is not flat, the message is an application of that symbol to canonical arguments. -/
theorem Canonical.of_embedS_node (hd : AtomEmbedding fv pv) (hS : SumSyms S) {m : Semantics.Msg FN PN}
    (h : Canonical S fv pv m) {f : String} {bs : List Bytes} (hf : sumOf S f = none)
    (hm : m.embedS S fv pv = node f bs) :
    ∃ args, m = .app f args ∧ bs = args.map (Semantics.Term.embedS S fv pv) ∧ ∀ a ∈ args, Canonical S fv pv a := by
  cases h with
  | fresh n =>
    have := congrArg (fun b => b.view? AppF) hm
    simp [Semantics.Term.embedS, hd.fv_app, node_view] at this
  | pub p =>
    have := congrArg (fun b => b.view? AppF) hm
    simp [Semantics.Term.embedS, hd.pv_app, node_view] at this
  | app g args hg ha =>
    rw [embedS_app hg] at hm
    obtain ⟨rfl, rfl⟩ := node_inj hm
    exact ⟨args, rfl, rfl, ha⟩
  | sum s L hs hl hne _ he _ =>
    rw [embedS_nest_node hd hS hs he hl hne] at hm
    obtain ⟨rfl, -⟩ := node_inj hm
    rw [hS.sumOf_name hs] at hf
    cases hf

/-! ## Products of canonical messages -/

/-- The value of a chain of products is the product of the values of its elements. -/
theorem embedS_chain_mult (hd : AtomEmbedding fv pv) (hS : SumSyms S) (hmem : multSym ∈ S)
    {L : List (Semantics.Msg FN PN)} (hne : L ≠ []) (hnm : ∀ x ∈ L, x.isApp "mult" = false) :
    (Flat.chain "mult" L).embedS S fv pv = prodOf (L.map (Semantics.Term.embedS S fv pv)) := by
  rw [← nest_multSym, embedS_nest hd hS hmem (fun x hx => isElem_multSym.2 (hnm x hx))]
  match L, hne with
  | [], h => exact absurd rfl h
  | [x], _ => exact ACSym.ofElems_single _ _
  | x :: y :: r, _ => exact ACSym.ofElems_cons_cons ..

/-- A chain of products of canonical elements whose values are in order is canonical. -/
theorem canonical_chain_mult (hmem : multSym ∈ S) {L : List (Semantics.Msg FN PN)} (hne : L ≠ [])
    (h1 : ∀ x ∈ L, Canonical S fv pv x) (h2 : ∀ x ∈ L, x.isApp "mult" = false)
    (ho : (L.map (Semantics.Term.embedS S fv pv)).Pairwise (fun a b => ule a b = true)) :
    Canonical S fv pv (Flat.chain "mult" L) := by
  by_cases hlen : L.length = 1
  · obtain ⟨x, rfl⟩ := List.length_eq_one_iff.1 hlen
    exact h1 x (by simp)
  · rw [← nest_multSym]
    refine .sum multSym L hmem hlen (fun h => by simp [multSym] at h) h1
      (fun x hx => isElem_multSym.2 (h2 x hx)) ?_
    simpa [ACSym.Ordered, multSym] using ho

/-- The atoms that `dhOfFactors` prints for a canonical list of factors are in order. -/
theorem expand_sorted {C : List (Bytes × Int)} (hC : DCanon C) (q : (Bytes × Int) → Bool) :
    (expand C q).Pairwise (fun a b => ule a b = true) := by
  have key : ∀ D : List (Bytes × Int), D.Pairwise (fun p q => compare p.1 q.1 = .lt) →
      (D.flatMap fun p => List.replicate p.2.natAbs p.1).Pairwise (fun a b => ule a b = true) := by
    intro D
    induction D with
    | nil => intro _; exact List.Pairwise.nil
    | cons p ps ih =>
      intro h
      obtain ⟨h1, h2⟩ := List.pairwise_cons.1 h
      rw [List.flatMap_cons, List.pairwise_append]
      refine ⟨?_, ih h2, ?_⟩
      · refine List.pairwise_replicate.2 (.inr ?_)
        simp [ule]
      · intro a ha b hb
        rw [List.eq_of_mem_replicate ha]
        obtain ⟨q', hq', hb⟩ := List.mem_flatMap.1 hb
        rw [List.eq_of_mem_replicate hb]
        simp [ule, h1 q' hq']
  exact key _ (hC.filter q).1

/-- **The exponents of the value of a message are those of its atoms** (`fw_flat` of
    `NormaliseDH.lean`, for the embedding of this file). -/
theorem fw_embedS (hd : AtomEmbedding fv pv) (hS : SumSyms S) (hDH : DHModel sig S) :
    ∀ (m : Semantics.Msg FN PN) (β : Bytes),
    fw (dhFactors (m.embedS S fv pv)) β =
      ((m.dhPN.1.map (Semantics.Term.embedS S fv pv)).count β : Int) -
        ((m.dhPN.2.map (Semantics.Term.embedS S fv pv)).count β : Int) := by
  intro m
  induction m using Semantics.Msg.ind with
  | hpub p =>
    intro β
    simp only [Semantics.Term.dhPN, Semantics.Term.embedS, dhFactors_of_none (hd.pv_app p), List.map_cons, List.map_nil,
      fw_cons, List.count_cons, List.count_nil]
    by_cases hx : pv p = β <;> simp [hx, fw]
  | hfresh n =>
    intro β
    simp only [Semantics.Term.dhPN, Semantics.Term.embedS, dhFactors_of_none (hd.fv_app n), List.map_cons, List.map_nil,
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
      have he : (Semantics.Term.app "mult" args).embedS S fv pv =
          node "mult" ((args.map (Semantics.Term.embedS S fv pv)).flatMap (unionArgsN "mult")) := by
        rw [← acArgs_multSym]
        exact embedS_sum hS hDH.mult args
      rw [dhPN_mult, he, dhFactors_mult, flatMap_dhFactors_unionArgsN]
      have key : ∀ l : List (Semantics.Msg FN PN), (∀ a ∈ l, a ∈ args) →
          fw ((l.map (Semantics.Term.embedS S fv pv)).flatMap dhFactors) β =
            (((l.flatMap fun a => a.dhPN.1).map (Semantics.Term.embedS S fv pv)).count β : Int) -
              (((l.flatMap fun a => a.dhPN.2).map (Semantics.Term.embedS S fv pv)).count β : Int) := by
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
      rw [dhPN_inv, embedS_app (hDH.free "inv" (by simp))]
      simp only [List.map_cons, List.map_nil]
      rw [dhFactors_inv1, fw_map_neg, ih y (by simp) β]
      omega
    by_cases h3 : f = "one" ∧ args.length = 0
    · obtain ⟨rfl, hlen⟩ := h3
      obtain rfl := List.length_eq_zero_iff.1 hlen
      rw [dhPN_one, embedS_app (hDH.free "one" (by simp))]
      simp [dhFactors_one, fw]
    · rw [dhPN_atom h1 h2 h3]
      simp only [List.map_cons, List.map_nil]
      apply hatom
      by_cases hi : f = "inv"
      · subst hi
        rw [embedS_app (hDH.free "inv" (by simp))]
        exact dhFactors_inv_junk (by simpa using fun h => h2 ⟨rfl, h⟩)
      by_cases ho : f = "one"
      · subst ho
        rw [embedS_app (hDH.free "one" (by simp))]
        exact dhFactors_one_junk (by simpa using fun h => h3 ⟨rfl, by simp [h]⟩)
      have hnd : ¬ (f = "mult" ∨ f = "inv" ∨ f = "one") := fun h => by
        rcases h with h | h | h
        · exact h1 h
        · exact hi h
        · exact ho h
      cases hf : sumOf S f with
      | none => rw [embedS_app hf]; exact dhFactors_atom_of_not_dh hnd
      | some s' => simp only [Semantics.Term.embedS, hf]; exact dhFactors_atom_of_not_dh hnd

/-- The exponents of the factors of a list of values of messages. -/
theorem fw_flatMap_embedS (hd : AtomEmbedding fv pv) (hS : SumSyms S) (hDH : DHModel sig S)
    (L : List (Semantics.Msg FN PN)) (β : Bytes) :
    fw ((L.map (Semantics.Term.embedS S fv pv)).flatMap dhFactors) β =
      (((L.flatMap fun a => a.dhPN.1).map (Semantics.Term.embedS S fv pv)).count β : Int) -
        (((L.flatMap fun a => a.dhPN.2).map (Semantics.Term.embedS S fv pv)).count β : Int) := by
  induction L with
  | nil => simp [fw]
  | cons a l ih =>
    simp only [List.map_cons, List.flatMap_cons, fw_append, List.map_append, List.count_append]
    rw [fw_embedS hd hS hDH a β, ih]
    push_cast
    omega

/-- **The value of the normal form** of two lists of atoms is what `dhOfFactors` prints for
    their values. -/
theorem embedS_groupMsg (hd : AtomEmbedding fv pv) (hS : SumSyms S) (hDH : DHModel sig S)
    {PS NS : List (Semantics.Msg FN PN)} (hnm : ∀ x ∈ PS ++ NS, x.isApp "mult" = false) :
    (groupMsg (fun a b => ule (a.embedS S fv pv) (b.embedS S fv pv)) PS NS).embedS S fv pv =
      dhPrint (PS.map (Semantics.Term.embedS S fv pv)) (NS.map (Semantics.Term.embedS S fv pv)) := by
  have hone := hDH.free "one" (by simp)
  have hinv := hDH.free "inv" (by simp)
  rcases PS with _ | ⟨x, l⟩ <;> rcases NS with _ | ⟨y, l'⟩
  · show (𝟙 : Semantics.Msg FN PN).embedS S fv pv = node "one" []
    rw [embedS_app hone]; rfl
  · show ((Flat.chain "mult" (y :: l'))⁻¹).embedS S fv pv =
      node "inv" [prodOf ((y :: l').map (Semantics.Term.embedS S fv pv))]
    rw [embedS_app hinv, List.map_cons, List.map_nil,
      embedS_chain_mult hd hS hDH.mult (by simp) (fun z hz => hnm z (by simpa using hz))]
  · show (Flat.chain "mult" (x :: l)).embedS S fv pv = prodOf ((x :: l).map (Semantics.Term.embedS S fv pv))
    exact embedS_chain_mult hd hS hDH.mult (by simp) (fun z hz => hnm z (by simpa using hz))
  · show (Flat.chain "mult" ((x :: l ++ [(Flat.chain "mult" (y :: l'))⁻¹]).mergeSort _)).embedS S fv pv =
      node "mult" (((x :: l).map (Semantics.Term.embedS S fv pv) ++
        [node "inv" [prodOf ((y :: l').map (Semantics.Term.embedS S fv pv))]]).mergeSort ule)
    have hmem : ∀ z ∈ (x :: l ++ [(Flat.chain "mult" (y :: l'))⁻¹]).mergeSort
        (fun a b => ule (a.embedS S fv pv) (b.embedS S fv pv)), z.IsElem multSym := by
      intro z hz
      rw [List.mem_mergeSort, List.mem_append] at hz
      refine isElem_multSym.2 ?_
      rcases hz with hz | hz
      · exact hnm z (List.mem_append_left _ hz)
      · simp only [List.mem_singleton] at hz; subst hz; rfl
    rw [← nest_multSym, embedS_nest_node hd hS hDH.mult hmem (by rw [List.length_mergeSort]; simp)
      (fun h => by simp [multSym] at h)]
    show node "mult" _ = _
    congr 1
    rw [List.map_mergeSort (f := Semantics.Term.embedS S fv pv) (s := ule) (fun _ _ _ _ => rfl)]
    congr 1
    simp only [List.map_append, List.map_cons, List.map_nil, embedS_app hinv]
    rw [embedS_chain_mult hd hS hDH.mult (by simp) (fun z hz => hnm z (List.mem_append_right _ hz))]
    rfl

/-- The normal form of two lists of canonical atoms whose values are in order is canonical. -/
theorem canonical_groupMsg (hDH : DHModel sig S) {PS NS : List (Semantics.Msg FN PN)}
    (hat : ∀ x ∈ PS ++ NS, Canonical S fv pv x ∧ x.isApp "mult" = false)
    (hoP : (PS.map (Semantics.Term.embedS S fv pv)).Pairwise (fun a b => ule a b = true))
    (hoN : (NS.map (Semantics.Term.embedS S fv pv)).Pairwise (fun a b => ule a b = true)) :
    Canonical S fv pv (groupMsg (fun a b => ule (a.embedS S fv pv) (b.embedS S fv pv)) PS NS) := by
  have hone := hDH.free "one" (by simp)
  have hinv := hDH.free "inv" (by simp)
  have hN : NS ≠ [] → Canonical S fv pv (Flat.chain "mult" NS)⁻¹ := fun hne =>
    .app "inv" _ hinv (by
      simpa using canonical_chain_mult hDH.mult hne (fun z hz => (hat z (List.mem_append_right _ hz)).1)
        (fun z hz => (hat z (List.mem_append_right _ hz)).2) hoN)
  rcases PS with _ | ⟨x, l⟩ <;> rcases NS with _ | ⟨y, l'⟩
  · exact .app "one" [] hone (by simp)
  · exact hN (by simp)
  · show Canonical S fv pv (Flat.chain "mult" (x :: l))
    exact canonical_chain_mult hDH.mult (by simp) (fun z hz => (hat z (by simpa using hz)).1)
      (fun z hz => (hat z (by simpa using hz)).2) hoP
  · show Canonical S fv pv (Flat.chain "mult" ((x :: l ++ [(Flat.chain "mult" (y :: l'))⁻¹]).mergeSort _))
    refine canonical_chain_mult hDH.mult (fun e => ?_) (fun z hz => ?_) (fun z hz => ?_) ?_
    · have := (List.mergeSort_perm (x :: l ++ [(Flat.chain "mult" (y :: l'))⁻¹])
        (fun a b => ule (a.embedS S fv pv) (b.embedS S fv pv))).length_eq
      rw [e] at this
      simp at this
    · rw [List.mem_mergeSort, List.mem_append] at hz
      rcases hz with hz | hz
      · exact (hat z (List.mem_append_left _ hz)).1
      · simp only [List.mem_singleton] at hz; subst hz; exact hN (by simp)
    · rw [List.mem_mergeSort, List.mem_append] at hz
      rcases hz with hz | hz
      · exact (hat z (List.mem_append_left _ hz)).2
      · simp only [List.mem_singleton] at hz; subst hz; rfl
    · rw [List.map_mergeSort (f := Semantics.Term.embedS S fv pv) (s := ule) (fun _ _ _ _ => rfl)]
      exact pairwise_xle_mergeSort _

/-- **The quotient of two products of canonical atoms has a canonical normal form**
    (`canon_quot` of `NormaliseDH.lean`, for the canonical messages of this file). -/
theorem canon_quot_c (hd : AtomEmbedding fv pv) (hS : SumSyms S) (hDH : DHModel sig S)
    (hl : Flat.LhsNot Signature.dhSyms R) {Ps Ns : List (Semantics.Msg FN PN)}
    (hPN : ∀ x ∈ Ps ++ Ns, Canonical S fv pv x ∧ Irreducible R x ∧ x.isApp "mult" = false) :
    ∃ m, Canonical S fv pv m ∧ Irreducible R m ∧
      (∀ fs : List (Bytes × Int),
        (∀ β, fw fs β = ((Ps.map (Semantics.Term.embedS S fv pv)).count β : Int) -
          ((Ns.map (Semantics.Term.embedS S fv pv)).count β : Int)) →
        m.embedS S fv pv = dhOfFactors (dhCollect fs)) ∧
      ((∀ x ∈ Ps ++ Ns, x.SumBinary S) → m.SumBinary S) ∧
      (∀ E : List Equation, (∀ r ∈ dhEquations, r ∈ E) → EqE E (quot Ps Ns) m) := by
  let F := Semantics.Term.embedS S fv pv
  let A : List (Bytes × Int) :=
    (Ps.map F).map (fun a => (a, (1 : Int))) ++ (Ns.map F).map (fun a => (a, (-1 : Int)))
  let C := dhCollect A
  have hA : ∀ β, fw A β = ((Ps.map F).count β : Int) - ((Ns.map F).count β : Int) := fw_signed _ _
  have hatoms : ∀ q : (Bytes × Int) → Bool, ∀ y ∈ expand C q, ∃ x, x ∈ Ps ++ Ns ∧ F x = y := by
    intro q y hy
    obtain ⟨p, hp, hy⟩ := List.mem_flatMap.1 hy
    rw [List.eq_of_mem_replicate hy]
    have := mem_dhCollect (List.mem_filter.1 hp).1
    simp only [A, List.map_append, List.map_map, List.mem_append, List.mem_map, Function.comp] at this
    rcases this with ⟨x, hx, he⟩ | ⟨x, hx, he⟩
    · exact ⟨x, List.mem_append_left _ hx, he⟩
    · exact ⟨x, List.mem_append_right _ hx, he⟩
  obtain ⟨PS, hPS, hPSm⟩ := exists_map_of_forall (hatoms (·.2 > 0))
  obtain ⟨NS, hNS, hNSm⟩ := exists_map_of_forall (hatoms (·.2 < 0))
  have hall : ∀ x ∈ (Ps ++ NS) ++ (PS ++ Ns), x ∈ Ps ++ Ns := by
    intro x hx
    simp only [List.mem_append] at hx ⊢
    rcases hx with (hx | hx) | (hx | hx)
    · exact .inl hx
    · simpa using hNSm x hx
    · simpa using hPSm x hx
    · exact .inr hx
  have hperm : (Ps ++ NS).Perm (PS ++ Ns) := by
    apply perm_of_map_perm (f := F)
    · intro x hx y hy e
      exact (hPN x (hall x hx)).1.embedS_inj hd hS (hPN y (hall y hy)).1 e
    · rw [List.map_append, List.map_append, List.perm_iff_count]
      intro β
      have h1 : fw C β = ((expand C (·.2 > 0)).count β : Int) - ((expand C (·.2 < 0)).count β : Int) :=
        fw_split C β
      have h2 : fw C β = fw A β := fw_dhCollect A β
      rw [hA] at h2
      rw [List.count_append, List.count_append, hPS, hNS]
      omega
  have hat : ∀ x ∈ PS ++ NS, x ∈ Ps ++ Ns := by
    intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · exact hPSm x hx
    · exact hNSm x hx
  have hnm : ∀ x ∈ PS ++ NS, x.isApp "mult" = false := fun x hx => (hPN x (hat x hx)).2.2
  have hone := hDH.free "one" (by simp)
  have hinv := hDH.free "inv" (by simp)
  refine ⟨groupMsg (fun a b => ule (F a) (F b)) PS NS, ?_, ?_, ?_, ?_, ?_⟩
  · refine canonical_groupMsg hDH (fun x hx => ⟨(hPN x (hat x hx)).1, hnm x hx⟩) ?_ ?_
    · rw [hPS]; exact expand_sorted (dhCollect_canon _) _
    · rw [hNS]; exact expand_sorted (dhCollect_canon _) _
  · exact groupMsg_ind (Irreducible R) _ (fun x hx => ⟨(hPN x (hat x hx)).2.1, hnm x hx⟩)
      (Flat.irreducible_sym hl (by decide) (by simp))
      (fun L _ h => Flat.irreducible_chain hl (by decide) (fun x hx => (h x hx).1))
      (fun x hx => Flat.irreducible_sym hl (by decide) (by simpa using hx))
  · intro fs hfs
    have hC : dhCollect fs = C :=
      canon_eq (dhCollect_canon _) (dhCollect_canon _) (fun β => by rw [fw_dhCollect, fw_dhCollect, hfs, hA])
    rw [hC, embedS_groupMsg hd hS hDH hnm, hPS, hNS, dhOfFactors_eq_dhPrint]
  · intro hb
    exact groupMsg_ind (Semantics.Term.SumBinary S) _ (fun x hx => ⟨hb x (hat x hx), hnm x hx⟩)
      (.app _ _ (fun s hs hn => absurd hn (sumOf_none.1 hone s hs)) (by simp))
      (fun L hne h => by
        rw [← nest_multSym]
        exact sumBinary_nest hS hDH.mult (fun _ => hne) (fun x hx => (h x hx).1))
      (fun x hx => .app _ _ (fun s hs hn => absurd hn (sumOf_none.1 hinv s hs)) (by simpa using hx))
  · intro E hE
    exact (EqE.quot_perm hE hperm).trans (EqE.quot_groupMsg hE _ PS NS)

/-- **A product of canonical messages** has a canonical message whose value is `mkMult` of their
    values. A product of two messages equals it modulo the equations. -/
theorem canon_mult_c (hd : AtomEmbedding fv pv) (hS : SumSyms S) (hDH : DHModel sig S)
    (hl : Flat.LhsNot Signature.dhSyms R) (L : List (Semantics.Msg FN PN))
    (hL : ∀ a ∈ L, Canonical S fv pv a ∧ Irreducible R a) :
    ∃ m, Canonical S fv pv m ∧ Irreducible R m ∧
      m.embedS S fv pv = mkMult (L.map (Semantics.Term.embedS S fv pv)) ∧
      ∀ a b, L = [a, b] → a.SumBinary S → b.SumBinary S →
        m.SumBinary S ∧ ∀ E : List Equation, (∀ r ∈ dhEquations, r ∈ E) → EqE E (a ⋆ b) m := by
  have hsub : ∀ x ∈ (L.flatMap fun a => a.dhPN.1) ++ (L.flatMap fun a => a.dhPN.2),
      ∃ a ∈ L, Sub x a ∧ x.isApp "mult" = false := by
    intro x hx
    simp only [List.mem_append, List.mem_flatMap] at hx
    rcases hx with ⟨a, ha, h⟩ | ⟨a, ha, h⟩
    · exact ⟨a, ha, dhPN_spec a x (.inl h)⟩
    · exact ⟨a, ha, dhPN_spec a x (.inr h)⟩
  obtain ⟨m, hc, hi, hflat, hbin, heq⟩ := canon_quot_c (fv := fv) (pv := pv) hd hS hDH hl
    (Ps := L.flatMap fun a => a.dhPN.1) (Ns := L.flatMap fun a => a.dhPN.2) (fun x hx => by
      obtain ⟨a, ha, hs, hnm⟩ := hsub x hx
      exact ⟨(hL a ha).1.sub hs, (hL a ha).2.sub hs, hnm⟩)
  refine ⟨m, hc, hi, ?_, ?_⟩
  · unfold mkMult
    exact hflat _ (fw_flatMap_embedS hd hS hDH L)
  · rintro a b rfl ha hb
    refine ⟨hbin (fun x hx => ?_), fun E hE => ?_⟩
    · obtain ⟨c, hc', hs, -⟩ := hsub x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc'
      rcases hc' with rfl | rfl
      · exact ha.sub hs
      · exact hb.sub hs
    · have := heq E hE
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil] at this
      exact ((EqE.mul2 (EqE.dhPN hE (ha.dhBinary hDH.mult)) (EqE.dhPN hE (hb.dhBinary hDH.mult))).trans
        (EqE.quot_mul hE _ _ _ _)).trans this

/-- **The inverse of a canonical message** has a canonical message whose value is `mkInv` of its
    value, and the inverse equals it modulo the equations. -/
theorem canon_inv_c (hd : AtomEmbedding fv pv) (hS : SumSyms S) (hDH : DHModel sig S)
    (hl : Flat.LhsNot Signature.dhSyms R) {a : Semantics.Msg FN PN} (ha : Canonical S fv pv a)
    (ia : Irreducible R a) :
    ∃ m, Canonical S fv pv m ∧ Irreducible R m ∧ m.embedS S fv pv = mkInv (a.embedS S fv pv) ∧
      (a.SumBinary S → m.SumBinary S ∧ ∀ E : List Equation, (∀ r ∈ dhEquations, r ∈ E) → EqE E a⁻¹ m) := by
  have hsub : ∀ x ∈ a.dhPN.2 ++ a.dhPN.1, Sub x a ∧ x.isApp "mult" = false := by
    intro x hx
    rcases List.mem_append.1 hx with h | h
    · exact dhPN_spec a x (.inr h)
    · exact dhPN_spec a x (.inl h)
  obtain ⟨m, hc, hi, hflat, hbin, heq⟩ := canon_quot_c (fv := fv) (pv := pv) hd hS hDH hl
    (Ps := a.dhPN.2) (Ns := a.dhPN.1)
    (fun x hx => ⟨ha.sub (hsub x hx).1, ia.sub (hsub x hx).1, (hsub x hx).2⟩)
  refine ⟨m, hc, hi, ?_, fun hb => ⟨hbin (fun x hx => hb.sub (hsub x hx).1), fun E hE => ?_⟩⟩
  · unfold mkInv
    exact hflat _ (fun β => by rw [fw_map_neg, fw_embedS hd hS hDH a β]; omega)
  · exact ((EqE.inv1 (EqE.dhPN hE (hb.dhBinary hDH.mult))).trans (EqE.quot_inv hE _ _)).trans (heq E hE)

/-! ## Powers of canonical messages -/

theorem Canonical.eq_one_c (hd : AtomEmbedding fv pv) (hS : SumSyms S) (hDH : DHModel sig S)
    {m : Semantics.Msg FN PN} (h : Canonical S fv pv m) (hm : m.embedS S fv pv = node "one" []) : m = 𝟙 := by
  obtain ⟨args, rfl, hbs, -⟩ := h.of_embedS_node hd hS (hDH.free "one" (by simp)) hm
  cases args with
  | nil => rfl
  | cons _ _ => simp at hbs

theorem Canonical.eq_neutral_c (hd : AtomEmbedding fv pv) (hS : SumSyms S) (hDH : DHModel sig S)
    {m : Semantics.Msg FN PN} (h : Canonical S fv pv m) (hm : m.embedS S fv pv = node "DH_neutral" []) :
    m = .app "DH_neutral" [] := by
  obtain ⟨args, rfl, hbs, -⟩ := h.of_embedS_node hd hS (hDH.free "DH_neutral" (by simp)) hm
  cases args with
  | nil => rfl
  | cons _ _ => simp at hbs

theorem Canonical.eq_exp_c (hd : AtomEmbedding fv pv) (hS : SumSyms S) (hDH : DHModel sig S)
    {m : Semantics.Msg FN PN} (h : Canonical S fv pv m) {b e : Bytes}
    (hm : m.embedS S fv pv = node "exp" [b, e]) :
    ∃ mb me, m = mb ^^ me ∧ b = mb.embedS S fv pv ∧ e = me.embedS S fv pv ∧
      Canonical S fv pv mb ∧ Canonical S fv pv me := by
  obtain ⟨args, rfl, hbs, hc⟩ := h.of_embedS_node hd hS (hDH.free "exp" (by simp)) hm
  match args, hbs, hc with
  | [mb, me], hbs, hc =>
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hbs
    exact ⟨mb, me, rfl, hbs.1, hbs.2, hc mb (by simp), hc me (by simp)⟩

/-- **A power of canonical messages** has a canonical message whose value is `mkExp` of their
    values, and the power equals it modulo the equations. -/
theorem canon_exp_c (hd : AtomEmbedding fv pv) (hS : SumSyms S) (hDH : DHModel sig S)
    (hl : Flat.LhsNot Signature.dhSyms R) {a e : Semantics.Msg FN PN} (ha : Canonical S fv pv a)
    (ia : Irreducible R a) (he : Canonical S fv pv e) (ie : Irreducible R e) :
    ∃ m, Canonical S fv pv m ∧ Irreducible R m ∧
      m.embedS S fv pv = mkExp (a.embedS S fv pv) (e.embedS S fv pv) ∧
      (a.SumBinary S → e.SumBinary S →
        m.SumBinary S ∧ ∀ E : List Equation, (∀ r ∈ dhEquations, r ∈ E) → EqE E (a ^^ e) m) := by
  have hfexp := hDH.free "exp" (by simp)
  have hexp : ∀ x y : Semantics.Msg FN PN, Canonical S fv pv x → Irreducible R x → Canonical S fv pv y →
      Irreducible R y → Canonical S fv pv (x ^^ y) ∧ Irreducible R (x ^^ y) ∧
        (x ^^ y).embedS S fv pv = node "exp" [x.embedS S fv pv, y.embedS S fv pv] ∧
        (x.SumBinary S → y.SumBinary S → (x ^^ y).SumBinary S) := by
    intro x y hx ix hy iy
    exact ⟨.app "exp" _ hfexp (by simpa using ⟨hx, hy⟩),
      Flat.irreducible_sym hl (by decide) (by simpa using ⟨ix, iy⟩),
      by rw [embedS_app hfexp]; rfl,
      fun bx bye => .app _ _ (fun s hs hn => absurd hn (sumOf_none.1 hfexp s hs)) (by simpa using ⟨bx, bye⟩)⟩
  by_cases h1 : e.embedS S fv pv = node "one" []
  · have := he.eq_one_c hd hS hDH h1
    subst this
    exact ⟨a, ha, ia, by rw [h1, mkExp_one], fun hb _ => ⟨hb, fun E hE => EqE.dh_exp_one hE a⟩⟩
  by_cases hN : a.embedS S fv pv = node "DH_neutral" []
  · have := ha.eq_neutral_c hd hS hDH hN
    subst this
    exact ⟨_, ha, ia, by rw [hN, mkExp_neutral], fun hb _ => ⟨hb, fun E hE => EqE.dh_neutral hE e⟩⟩
  by_cases hX : ∃ b e0, a.embedS S fv pv = node "exp" [b, e0]
  · obtain ⟨b, e0, hX⟩ := hX
    obtain ⟨mb, me0, rfl, rfl, rfl, hmb, hme0⟩ := ha.eq_exp_c hd hS hDH hX
    have imb : Irreducible R mb := ia.sub (.arg (by simp) (.refl _))
    have ime0 : Irreducible R me0 := ia.sub (.arg (by simp) (.refl _))
    obtain ⟨mE, hcE, hiE, hfE, hE2⟩ := canon_mult_c (fv := fv) (pv := pv) hd hS hDH hl [me0, e]
      (by simpa using ⟨⟨hme0, ime0⟩, he, ie⟩)
    simp only [List.map_cons, List.map_nil] at hfE
    rw [hX, mkExp_exp_node h1, ← hfE]
    have hbin : (mb ^^ me0).SumBinary S → mb.SumBinary S ∧ me0.SumBinary S := fun hb =>
      ⟨hb.sub (.arg (by simp) (.refl _)), hb.sub (.arg (by simp) (.refl _))⟩
    by_cases h2 : mE.embedS S fv pv = node "one" []
    · have := hcE.eq_one_c hd hS hDH h2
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

/-! ## The family -/

/-- The symbols of Diffie-Hellman other than the product are not flat. -/
theorem DHModel.free_of_ne (hDH : DHModel sig S) {f : String} (hf : f ∈ Signature.dhSyms) (hm : f ≠ "mult") :
    sumOf S f = none := by
  refine hDH.free f ?_
  simp only [Signature.dhSyms, List.mem_cons, List.not_mem_nil, or_false] at hf ⊢
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · simp
  · exact absurd rfl hm
  · simp
  · simp
  · simp

/-- **The symbols of Diffie-Hellman are normalised on canonical arguments**, if `dhApp` keeps
    the invariant of values. -/
theorem dh_normalisesOn (hd : AtomEmbedding fv pv) (hM : NormModel sig S N) (hR : NormRules S N sig.rules)
    (hDH : DHModel sig S) (hN : ∀ f ∈ Signature.dhSyms, f ∈ N)
    (hIdh : ∀ f ∈ Signature.dhSyms, ∀ bs : List Bytes, (∀ b ∈ bs, I b) → I (dhApp f bs))
    (hE : ∀ r ∈ dhEquations, r ∈ E) {f : String} (hf : f ∈ Signature.dhSyms) :
    NormalisesOn sig S fv pv I E f := by
  have hS := hM.syms
  have hl : Flat.LhsNot Signature.dhSyms sig.rules := by
    intro r hr
    obtain ⟨g, ps, h, hg⟩ := hR.lhsNot r hr
    exact ⟨g, ps, h, fun hgd => hg (hN g hgd)⟩
  intro ms hms
  have hIms : ∀ b ∈ ms.map (Semantics.Term.embedS S fv pv), I b := by
    intro b hb; obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hb; exact (hms m hm).2.2
  have hIapp := hIdh f hf _ hIms
  rw [hDH.dh f hf]
  by_cases hm : f = "mult"
  · subst hm
    obtain ⟨m, hc, hi, hfl, h2⟩ := canon_mult_c (fv := fv) (pv := pv) hd hS hDH hl ms
      (fun a ha => ⟨(hms a ha).1, (hms a ha).2.1⟩)
    refine ⟨m, hc, hi, by rw [hfl]; exact hIapp, hfl, fun hb => ?_⟩
    cases hb with
    | app _ _ hlen hargs =>
      obtain ⟨a, b, rfl⟩ : ∃ a b, ms = [a, b] := by
        match ms, hlen multSym hDH.mult rfl with
        | [a, b], _ => exact ⟨a, b, rfl⟩
      obtain ⟨hbin, heq⟩ := h2 a b rfl (hargs a (by simp)) (hargs b (by simp))
      exact ⟨hbin, heq E hE⟩
  by_cases hi : ∃ x, f = "inv" ∧ ms = [x]
  · obtain ⟨x, rfl, rfl⟩ := hi
    obtain ⟨m, hc, hi', hfl, h2⟩ := canon_inv_c (fv := fv) (pv := pv) hd hS hDH hl
      (hms x (by simp)).1 (hms x (by simp)).2.1
    refine ⟨m, hc, hi', by rw [hfl]; exact hIapp, hfl, fun hb => ?_⟩
    obtain ⟨hbin, heq⟩ := h2 (hb.sub (.arg (by simp) (.refl _)))
    exact ⟨hbin, heq E hE⟩
  by_cases he : ∃ x e, f = "exp" ∧ ms = [x, e]
  · obtain ⟨x, e, rfl, rfl⟩ := he
    obtain ⟨m, hc, hi', hfl, h2⟩ := canon_exp_c (fv := fv) (pv := pv) hd hS hDH hl
      (hms x (by simp)).1 (hms x (by simp)).2.1 (hms e (by simp)).1 (hms e (by simp)).2.1
    refine ⟨m, hc, hi', by rw [hfl]; exact hIapp, hfl, fun hb => ?_⟩
    obtain ⟨hbin, heq⟩ := h2 (hb.sub (.arg (by simp) (.refl _))) (hb.sub (.arg (by simp) (.refl _)))
    exact ⟨hbin, heq E hE⟩
  · -- Any other application of a symbol of Diffie-Hellman is a node.
    have hi' : ∀ x, ¬ (f = "inv" ∧ ms.map (Semantics.Term.embedS S fv pv) = [x]) := by
      rintro x ⟨rfl, hx⟩
      have := congrArg List.length hx
      simp only [List.length_map, List.length_cons, List.length_nil] at this
      obtain ⟨y, rfl⟩ := List.length_eq_one_iff.1 this
      exact hi ⟨y, rfl, rfl⟩
    have he' : ∀ x e, ¬ (f = "exp" ∧ ms.map (Semantics.Term.embedS S fv pv) = [x, e]) := by
      rintro x e ⟨rfl, hx⟩
      have := congrArg List.length hx
      simp only [List.length_map, List.length_cons, List.length_nil] at this
      match ms, this with
      | [y, z], _ => exact he ⟨y, z, rfl, rfl⟩
    have hfree := hDH.free_of_ne hf hm
    rw [dhApp_other hm hi' he'] at hIapp ⊢
    refine ⟨.app f ms, .app f ms hfree (fun a ha => (hms a ha).1),
      Flat.irreducible_sym hl hf (fun a ha => (hms a ha).2.1), ?_, embedS_app hfree ms,
      fun hb => ⟨hb, .refl _⟩⟩
    rw [embedS_app hfree]
    exact hIapp

/-- **Each instance of an equation of Diffie-Hellman has equal values on both sides**, if every
    value is in normal form at every node. -/
theorem val_dhEquations_norm (hDH : DHModel sig S) (hdhc : ∀ t : Semantics.Msg FN PN, DHC (t.val sig fv pv))
    {r : Equation} (hr : r ∈ dhEquations) (θ : Nat → Semantics.Msg FN PN) :
    (r.lhs.inst θ).val sig fv pv = (r.rhs.inst θ).val sig fv pv := by
  have hmult : ∀ args : List (Semantics.Msg FN PN), (Semantics.Term.app "mult" args).val sig fv pv =
      mkMult (args.map (Semantics.Term.val sig fv pv)) := by
    intro args; simp only [Semantics.Term.val]; rw [hDH.dh _ (by decide)]; rfl
  have hinv : ∀ a : Semantics.Msg FN PN, a⁻¹.val sig fv pv = mkInv (a.val sig fv pv) := by
    intro a; simp only [Semantics.Term.val]; rw [hDH.dh _ (by decide)]; rfl
  have hexp : ∀ a e : Semantics.Msg FN PN, (a ^^ e).val sig fv pv = mkExp (a.val sig fv pv) (e.val sig fv pv) := by
    intro a e; simp only [Semantics.Term.val]; rw [hDH.dh _ (by decide)]; rfl
  have hone : (𝟙 : Semantics.Msg FN PN).val sig fv pv = node "one" [] := by
    simp only [Semantics.Term.val]; rw [hDH.dh _ (by decide)]; rfl
  have hneu : (Semantics.Term.app "DH_neutral" [] : Semantics.Msg FN PN).val sig fv pv = node "DH_neutral" [] := by
    simp only [Semantics.Term.val]; rw [hDH.dh _ (by decide)]; rfl
  simp only [dhEquations, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [EquationTerm.inst_var, EquationTerm.inst_app, List.map_cons, List.map_nil, hmult, hinv, hexp, hone, hneu]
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

/-- An application of a symbol of Diffie-Hellman other than the product that is in normal form
    at its root is its own value. -/
theorem dhApp_of_dhc {f : String} (hm : f ≠ "mult") {bs : List Bytes} (h : DHC (node f bs)) :
    dhApp f bs = node f bs := by
  obtain ⟨hroot, -⟩ := DHC_node_iff.1 h
  by_cases hi : ∃ x, f = "inv" ∧ bs = [x]
  · obtain ⟨x, rfl, rfl⟩ := hi
    show mkInv _ = _
    rw [← mkMult_inv_node]
    exact hroot.1 (.inr (.inl rfl))
  by_cases he : ∃ x e, f = "exp" ∧ bs = [x, e]
  · obtain ⟨x, e, rfl, rfl⟩ := he
    obtain ⟨h1, h2, h3⟩ := hroot.2 _ _ rfl rfl
    show mkExp _ _ = _
    exact mkExp_other h3 h1 h2
  · exact dhApp_other hm (fun x hx => hi ⟨x, hx⟩) (fun x e hx => he ⟨x, e, hx⟩)

/-- The value of a chain of products is the product of the values of its elements. -/
theorem val_chain_c (hDH : DHModel sig S) : ∀ {L : List (Semantics.Msg FN PN)}, L ≠ [] →
    (∀ x ∈ L, DHC (x.val sig fv pv)) →
    (Flat.chain "mult" L).val sig fv pv = mkMult (L.map (Semantics.Term.val sig fv pv))
  | [], h, _ => absurd rfl h
  | [x], _, h => (h x (by simp)).mcanon.symm
  | x :: y :: r, _, h => by
    have hmult : ∀ args : List (Semantics.Msg FN PN), (Semantics.Term.app "mult" args).val sig fv pv =
        mkMult (args.map (Semantics.Term.val sig fv pv)) := by
      intro args; simp only [Semantics.Term.val]; rw [hDH.dh _ (by decide)]; rfl
    simp only [Flat.chain]
    rw [hmult]
    simp only [List.map_cons, List.map_nil]
    rw [val_chain_c hDH (L := y :: r) (by simp) (fun z hz => h z (List.mem_cons_of_mem _ hz))]
    exact mkMult_eq_of_fw (fun a => by
      simp only [List.map_cons, List.flatMap_cons, List.flatMap_nil, List.append_nil, fw_append, fw_mkMult])

/-- **A chain of products in normal form is its own value**, if its elements are. -/
theorem val_chain_mult (hd : AtomEmbedding fv pv) (hS : SumSyms S) (hDH : DHModel sig S)
    {L : List (Semantics.Msg FN PN)} (hl : L.length ≠ 1) (he : ∀ x ∈ L, x.IsElem multSym)
    (hv : ∀ x ∈ L, x.val sig fv pv = x.embedS S fv pv)
    (hi : DHC ((nest multSym L).embedS S fv pv)) :
    (nest multSym L).val sig fv pv = (nest multSym L).embedS S fv pv := by
  rw [embedS_nest_node hd hS hDH.mult he hl (fun h => by simp [multSym] at h)] at hi ⊢
  obtain ⟨hroot, hargs⟩ := DHC_node_iff.1 hi
  have hself : mkMult [node "mult" (L.map (Semantics.Term.embedS S fv pv))] =
      node "mult" (L.map (Semantics.Term.embedS S fv pv)) := hroot.1 (.inl rfl)
  rw [mkMult_mult_node] at hself
  have hne : L ≠ [] := by
    rintro rfl
    rw [List.map_nil, mkMult_nil] at hself
    exact absurd (node_inj hself).1 (by decide)
  rw [nest_multSym, val_chain_c hDH hne (fun x hx => by rw [hv x hx]; exact hargs _ (List.mem_map_of_mem hx)),
    List.map_congr_left hv]
  exact hself

end DHFamily

end Tamarin
