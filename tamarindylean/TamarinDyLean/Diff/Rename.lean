/-
  Values equal up to a renaming of fresh values (diff mode, decision D104).

  Two sides of a bi-system often differ only in *which* fresh value plays a role: in
  `rfid-feldhofer`, the right side uses the second key of each setup where the left uses the
  first. The environment cannot tell such values apart, as long as the renaming is one-to-one
  and every operation of the environment commutes with it. This file proves that, for every
  signature without AC builtins (no multiset, Diffie-Hellman or xor, whose normal forms sort
  their arguments by value).

  * `Renaming π`: `π` is a one-to-one map between fresh values (e.g. a product of swaps,
    `π k₁ k₂ ∧ π k₂ k₁`, or a map from one side's fresh values to the other's).
  * `Ren π a b`: `b` is `a` with the fresh values renamed by `π` (values outside `π`'s domain
    are kept). `Ren.functional`, `Ren.injective`, `Ren.flip` (the inverse renaming), `Ren.symm`
    (for a symmetric `π`).
  * `ren_app`: `app sig f` commutes with `Ren π`; so do root rewriting (`ren_rewritesAtRoot`)
    and the environment's recipes (`ren_eval`); equality tests agree (`ren_test`).
-/
import TamarinDyLean.Diff.Kit
import TamarinDyLean.Equations.Normalise

set_option linter.unusedSectionVars false

namespace Tamarin.Diff

open Tamarin.Semantics

open DY

section Rename

variable [Bytes.Def] [Bytes.Has AppF]
variable [Bytes.Has Literal.BytesPart.Functor] [Bytes.Has Random.BytesPart.Functor]

local notation "nd" => Tamarin.node

/-- A renaming of fresh values: a one-to-one map between fresh values. -/
structure Renaming (π : Bytes → Bytes → Prop) : Prop where
  fresh : ∀ {a b}, π a b → ∃ t s, a = freshValue t s
  fresh' : ∀ {a b}, π a b → ∃ t s, b = freshValue t s
  func : ∀ {a b b'}, π a b → π a b' → b = b'
  inj : ∀ {a a' b}, π a b → π a' b → a = a'

/-- Values equal up to the renaming `π`. -/
inductive Ren (π : Bytes → Bytes → Prop) : Bytes → Bytes → Prop
  | ren {a b : Bytes} : π a b → Ren π a b
  | atom {a : Bytes} : a.view? AppF = none → (∀ b, ¬ π a b) → (∀ c, ¬ π c a) → Ren π a a
  | node {f : String} {args args' : List Bytes} (hl : args.length = args'.length) :
      (∀ i (h : i < args.length) (h' : i < args'.length), Ren π args[i] args'[i]) →
      Ren π (node f args) (node f args')

/-- Lists of values, pointwise. -/
def RenL (π : Bytes → Bytes → Prop) (as bs : List Bytes) : Prop :=
  as.length = bs.length ∧ ∀ i (h : i < as.length) (h' : i < bs.length), Ren π as[i] bs[i]

/-- Options of values. -/
def ORen (π : Bytes → Bytes → Prop) : Option Bytes → Option Bytes → Prop
  | none, none => True
  | some a, some b => Ren π a b
  | _, _ => False

/-- Options of lists of values. -/
def ORenLO (π : Bytes → Bytes → Prop) : Option (List Bytes) → Option (List Bytes) → Prop
  | none, none => True
  | some a, some b => RenL π a b
  | _, _ => False

variable {π : Bytes → Bytes → Prop} (hπ : Renaming π) (hbd : BytesDisjoint)

theorem RenL.nil : RenL π [] [] := ⟨rfl, fun i h => absurd h (Nat.not_lt_zero _)⟩

theorem RenL.cons {a b : Bytes} {as bs : List Bytes} (h : Ren π a b) (hs : RenL π as bs) :
    RenL π (a :: as) (b :: bs) := by
  refine ⟨by simp [hs.1], fun i hi hi' => ?_⟩
  match i with
  | 0 => exact h
  | i + 1 => exact hs.2 i (by simpa using hi) (by simpa using hi')

theorem RenL.cons_left {a : Bytes} {as bs : List Bytes} (h : RenL π (a :: as) bs) :
    ∃ b bs', bs = b :: bs' ∧ Ren π a b ∧ RenL π as bs' := by
  obtain ⟨hl, h⟩ := h
  match bs, hl with
  | b :: bs', hl =>
    refine ⟨b, bs', rfl, h 0 (by simp) (by simp), by simpa using hl, fun i hi hi' => ?_⟩
    exact h (i + 1) (by simpa using hi) (by simpa using hi')

theorem RenL.nil_left {bs : List Bytes} (h : RenL π [] bs) : bs = [] := by
  obtain ⟨hl, -⟩ := h
  cases bs with
  | nil => rfl
  | cons _ _ => simp at hl

include hπ hbd in
theorem Renaming.view {a b : Bytes} (h : π a b) : a.view? AppF = none := by
  obtain ⟨t, s, rfl⟩ := hπ.fresh h
  exact hbd.app_rnd t s

include hπ hbd in
theorem Renaming.view' {a b : Bytes} (h : π a b) : b.view? AppF = none := by
  obtain ⟨t, s, rfl⟩ := hπ.fresh' h
  exact hbd.app_rnd t s

/-- The inverse of a renaming is one. -/
theorem Renaming.flip (hπ : Renaming π) : Renaming (fun a b => π b a) where
  fresh h := hπ.fresh' h
  fresh' h := hπ.fresh h
  func h h' := hπ.inj h h'
  inj h h' := hπ.func h h'

/-- Renaming back, with the inverse renaming. -/
theorem Ren.flip {a b : Bytes} (h : Ren π a b) : Ren (fun a b => π b a) b a := by
  induction h with
  | ren h => exact .ren h
  | atom hv hn hn' => exact .atom hv hn' hn
  | node hl _ ih => exact .node hl.symm fun i h h' => ih i h' h

/-- For a symmetric renaming (swaps). -/
theorem Ren.symm (hs : ∀ {x y}, π x y → π y x) {a b : Bytes} (h : Ren π a b) : Ren π b a := by
  induction h with
  | ren h => exact .ren (hs h)
  | atom hv hn hn' => exact .atom hv hn hn'
  | node hl _ ih => exact .node hl.symm fun i h h' => ih i h' h

include hπ hbd in
/-- Renaming is a function. -/
theorem Ren.functional {a b : Bytes} (h : Ren π a b) : ∀ {b'}, Ren π a b' → b = b' := by
  induction h with
  | ren h =>
    intro b' h'
    cases h' with
    | ren h' => exact hπ.func h h'
    | atom _ hn _ => exact absurd h (hn _)
    | node _ _ => exact absurd (hπ.view hbd h) (by simp [view_node])
  | atom hv hn _ =>
    intro b' h'
    cases h' with
    | ren h' => exact absurd h' (hn _)
    | atom _ _ _ => rfl
    | node _ _ => simp [view_node] at hv
  | @node f args args' hl _ ih =>
    intro b' h'
    generalize e : nd f args = x at h'
    cases h' with
    | ren h' => rw [← e] at h'; have := hπ.view hbd h'; simp [view_node] at this
    | atom hv _ _ => rw [← e] at hv; simp [view_node] at hv
    | @node g as as' hl' hargs =>
      obtain ⟨rfl, rfl⟩ := node_inj e
      congr 1
      apply List.ext_getElem (hl.symm.trans hl')
      intro i h1 h2
      exact ih i (by omega) h1 (hargs i (by omega) h2)

include hπ hbd in
/-- Renaming is one-to-one. -/
theorem Ren.injective {a a' b : Bytes} (h : Ren π a b) (h' : Ren π a' b) : a = a' :=
  h.flip.functional hπ.flip hbd h'.flip

theorem Ren.lit (hπ : Renaming π) (hbd : BytesDisjoint) (l : ByteArray) :
    Ren π (Literal.literalToBytes l) (Literal.literalToBytes l) := by
  refine .atom (hbd.app_lit l) (fun b h => ?_) (fun c h => ?_)
  · obtain ⟨t, s, e⟩ := hπ.fresh h
    have := hbd.rnd_lit l
    rw [e] at this
    simp [freshValue, BytesView.view?_pack] at this
  · obtain ⟨t, s, e⟩ := hπ.fresh' h
    have := hbd.rnd_lit l
    rw [e] at this
    simp [freshValue, BytesView.view?_pack] at this

/-! ### Matching and rewriting commute with renaming -/

/-- Substitutions with the same variables, renamed values. -/
def RenS (π : Bytes → Bytes → Prop) (s s' : Subst) : Prop :=
  s.map (·.1) = s'.map (·.1) ∧ RenL π (s.map (·.2)) (s'.map (·.2))

/-- Options of substitutions. -/
def ORenS (π : Bytes → Bytes → Prop) : Option Subst → Option Subst → Prop
  | none, none => True
  | some a, some b => RenS π a b
  | _, _ => False

theorem RenS.nil : RenS π [] [] := ⟨rfl, RenL.nil⟩

theorem RenS.cons {n : Nat} {b b' : Bytes} {s s' : Subst} (h : Ren π b b') (hs : RenS π s s') :
    RenS π ((n, b) :: s) ((n, b') :: s') :=
  ⟨by simp [hs.1], RenL.cons h hs.2⟩

theorem RenS.lookup : ∀ {s s' : Subst}, RenS π s s' → ∀ n, ORen π (s.lookup n) (s'.lookup n)
  | [], [], _, n => trivial
  | [], _ :: _, h, _ => by obtain ⟨h1, -⟩ := h; simp at h1
  | _ :: _, [], h, _ => by obtain ⟨h1, -⟩ := h; simp at h1
  | (m, b) :: s, (m', b') :: s', h, n => by
    obtain ⟨h1, h2⟩ := h
    simp only [List.map_cons, List.cons.injEq] at h1
    obtain ⟨rfl, h1⟩ := h1
    obtain ⟨_, _, e, hb, hs⟩ := RenL.cons_left h2
    simp only [List.map_cons, List.cons.injEq] at e
    obtain ⟨rfl, e⟩ := e
    simp only [List.lookup]
    by_cases hn : n = m
    · subst hn; simp [ORen, hb]
    · have : (n == m) = false := by simpa using hn
      rw [this]
      exact RenS.lookup ⟨h1, by rw [← e] at hs; exact hs⟩ n

include hπ hbd in
mutual
theorem ren_matchEquationTerm : ∀ (p : EquationTerm) {b b' : Bytes} {s s' : Subst}, Ren π b b' → RenS π s s' →
    ORenS π (matchEquationTerm p b s) (matchEquationTerm p b' s')
  | .var n, b, b', s, s', hb, hs => by
    have hl := hs.lookup n
    simp only [matchEquationTerm]
    cases h1 : s.lookup n <;> cases h2 : s'.lookup n <;> rw [h1, h2] at hl <;> simp only [ORen] at hl
    · exact RenS.cons hb hs
    · rename_i c c'
      by_cases hc : c = b
      · subst hc
        have : c' = b' := hl.functional hπ hbd hb
        subst this
        simp [ORenS, hs]
      · have : c' ≠ b' := fun e => hc (hl.injective hπ hbd (e ▸ hb))
        simp [hc, this, ORenS]
  | .app g ps, b, b', s, s', hb, hs => by
    simp only [matchEquationTerm]
    cases hb with
    | ren h => rw [hπ.view hbd h, hπ.view' hbd h]; trivial
    | atom hv _ _ => rw [hv]; trivial
    | @node f args args' hl hargs =>
      rw [view_node, view_node]
      simp only
      by_cases hf : f = g
      · subst hf; simp only [↓reduceIte]; exact ren_matchEquationTerms ps ⟨hl, hargs⟩ hs
      · simp [hf, ORenS]
theorem ren_matchEquationTerms : ∀ (ps : List EquationTerm) {bs bs' : List Bytes} {s s' : Subst}, RenL π bs bs' → RenS π s s' →
    ORenS π (matchEquationTerms ps bs s) (matchEquationTerms ps bs' s')
  | [], [], bs', s, s', hb, hs => by rw [RenL.nil_left hb]; exact hs
  | [], b :: bs, bs', s, s', hb, hs => by
    obtain ⟨b', bs'', rfl, -, -⟩ := RenL.cons_left hb
    trivial
  | p :: ps, [], bs', s, s', hb, hs => by rw [RenL.nil_left hb]; trivial
  | p :: ps, b :: bs, bs', s, s', hb, hs => by
    obtain ⟨b', bs'', rfl, hb1, hbs⟩ := RenL.cons_left hb
    simp only [matchEquationTerms]
    have h1 := ren_matchEquationTerm p hb1 hs
    cases m1 : matchEquationTerm p b s <;> cases m2 : matchEquationTerm p b' s' <;> rw [m1, m2] at h1 <;>
      simp only [ORenS] at h1
    · trivial
    · exact ren_matchEquationTerms ps hbs h1
end

include hπ hbd in
mutual
theorem ren_instEquationTerm : ∀ (p : EquationTerm) {s s' : Subst}, RenS π s s' → Ren π (instEquationTerm s p) (instEquationTerm s' p)
  | .var n, s, s', hs => by
    have hl := hs.lookup n
    simp only [instEquationTerm]
    cases h1 : s.lookup n <;> cases h2 : s'.lookup n <;> rw [h1, h2] at hl <;> simp only [ORen] at hl
    · exact .node rfl (fun i h => absurd h (Nat.not_lt_zero _))
    · exact hl
  | .app g ps, s, s', hs => by
    simp only [instEquationTerm]
    have h := ren_instEquationTerms ps hs
    exact .node h.1 h.2
theorem ren_instEquationTerms : ∀ (ps : List EquationTerm) {s s' : Subst}, RenS π s s' → RenL π (instEquationTerms s ps) (instEquationTerms s' ps)
  | [], s, s', hs => RenL.nil
  | p :: ps, s, s', hs => RenL.cons (ren_instEquationTerm p hs) (ren_instEquationTerms ps hs)
end

include hπ hbd in
theorem ren_rewrite (r : Equation) (f : String) {args args' : List Bytes} (h : RenL π args args') :
    ORen π (r.rewrite? f args) (r.rewrite? f args') := by
  unfold Equation.rewrite?
  split
  · split
    · rename_i ps _ _
      have hm := ren_matchEquationTerms hπ hbd ps h RenS.nil
      cases m1 : matchEquationTerms ps args [] <;> cases m2 : matchEquationTerms ps args' [] <;> rw [m1, m2] at hm <;>
        simp only [ORenS] at hm
      · trivial
      · exact ren_instEquationTerm hπ hbd _ hm
    · trivial
  · trivial

include hπ hbd in
theorem ren_findSome (rules : List Equation) (f : String) {args args' : List Bytes} (h : RenL π args args') :
    ORen π (rules.findSome? (fun r => r.rewrite? f args)) (rules.findSome? (fun r => r.rewrite? f args')) := by
  induction rules with
  | nil => trivial
  | cons r rs ih =>
    simp only [List.findSome?_cons]
    have hr := ren_rewrite hπ hbd r f h
    cases m1 : r.rewrite? f args <;> cases m2 : r.rewrite? f args' <;> rw [m1, m2] at hr <;>
      simp only [ORen] at hr
    · exact ih
    · exact hr

/-- A signature without AC builtins and without user-defined AC symbols. -/
def NoAC (sig : Signature) : Prop :=
  sig.multiset = false ∧ sig.dh = false ∧ sig.xor = false ∧ sig.ac = []

include hπ hbd in
/-- **`app` commutes with renaming**, in a signature without AC builtins. -/
theorem ren_app {sig : Signature} (hs : NoAC sig) (f : String) {args args' : List Bytes}
    (h : RenL π args args') : Ren π (Tamarin.app sig f args) (Tamarin.app sig f args') := by
  obtain ⟨h1, h2, h3, h4⟩ := hs
  unfold Tamarin.app
  simp only [h1, h2, h3, h4, Signature.acSym?, List.find?_nil, Bool.false_and, Bool.false_eq_true,
    ↓reduceIte]
  have hr := ren_findSome hπ hbd sig.rules f h
  cases m1 : sig.rules.findSome? (fun r => r.rewrite? f args) <;>
    cases m2 : sig.rules.findSome? (fun r => r.rewrite? f args') <;> rw [m1, m2] at hr <;>
    simp only [ORen] at hr
  · exact .node h.1 h.2
  · exact hr

include hπ hbd in
theorem ren_rewritesAtRoot (sig : Signature) (f : String) {args args' : List Bytes}
    (h : RenL π args args') : rewritesAtRoot sig f args = rewritesAtRoot sig f args' := by
  unfold rewritesAtRoot
  have hr := ren_findSome hπ hbd sig.rules f h
  cases m1 : sig.rules.findSome? (fun r => r.rewrite? f args) <;>
    cases m2 : sig.rules.findSome? (fun r => r.rewrite? f args') <;> rw [m1, m2] at hr <;>
    simp_all [ORen]

/-! ### Recipes -/

include hπ hbd in
mutual
/-- **The environment's recipes have renamed values on renamed views.** -/
theorem ren_eval {sig : Signature} (hs : NoAC sig) {fr fr' : List Bytes} (hfr : RenL π fr fr') :
    ∀ ρ : Recipe, ORen π (ρ.eval sig fr) (ρ.eval sig fr')
  | .out n => by
    simp only [Recipe.eval]
    by_cases hn : n < fr.length
    · rw [List.getElem?_eq_getElem hn, List.getElem?_eq_getElem (hfr.1 ▸ hn)]
      exact hfr.2 n hn (hfr.1 ▸ hn)
    · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by rw [← hfr.1]; omega)]
      trivial
  | .lit l => Ren.lit hπ hbd l
  | .app f args => by
    have ih := ren_evalList hs hfr args
    simp only [Recipe.eval]
    split
    · cases m1 : Recipe.evalList sig fr args <;> cases m2 : Recipe.evalList sig fr' args <;>
        rw [m1, m2] at ih <;> simp only [ORenLO] at ih
      · trivial
      · exact ren_app hπ hbd hs f ih
    · trivial
  | .destr f args => by
    have ih := ren_evalList hs hfr args
    obtain ⟨h1, h2, h3, h4⟩ := hs
    simp only [Recipe.eval]
    split
    · cases m1 : Recipe.evalList sig fr args <;> cases m2 : Recipe.evalList sig fr' args <;>
        rw [m1, m2] at ih <;> simp only [ORenLO] at ih
      · trivial
      · simp only [destrApplies_eq sig h2 h3 f _ h4, ren_rewritesAtRoot hπ hbd sig f ih]
        split
        · exact ren_app hπ hbd ⟨h1, h2, h3, h4⟩ f ih
        · trivial
    · trivial
/-- Lists of recipes. -/
theorem ren_evalList {sig : Signature} (hs : NoAC sig) {fr fr' : List Bytes} (hfr : RenL π fr fr') :
    ∀ rs : List Recipe, ORenLO π (Recipe.evalList sig fr rs) (Recipe.evalList sig fr' rs)
  | [] => by simp only [Recipe.evalList, ORenLO]; exact RenL.nil
  | r :: rs => by
    have h1 := ren_eval hs hfr r
    have h2 := ren_evalList hs hfr rs
    simp only [Recipe.evalList]
    cases m1 : r.eval sig fr <;> cases m2 : r.eval sig fr' <;> rw [m1, m2] at h1 <;>
      simp only [ORen] at h1 <;>
      cases m3 : Recipe.evalList sig fr rs <;> cases m4 : Recipe.evalList sig fr' rs <;>
      rw [m3, m4] at h2 <;> simp only [ORenLO] at h2 <;> simp only [ORenLO]
    exact RenL.cons h1 h2
end

include hπ hbd in
/-- **Equality tests agree** on renamed views. -/
theorem ren_test {sig : Signature} (hs : NoAC sig) {fr fr' : List Bytes} (hfr : RenL π fr fr')
    (ρ₁ ρ₂ : Recipe) :
    ((ρ₁.eval sig fr).isSome = true ∧ ρ₁.eval sig fr = ρ₂.eval sig fr) ↔
      ((ρ₁.eval sig fr').isSome = true ∧ ρ₁.eval sig fr' = ρ₂.eval sig fr') := by
  have h1 := ren_eval hπ hbd hs hfr ρ₁
  have h2 := ren_eval hπ hbd hs hfr ρ₂
  cases m1 : ρ₁.eval sig fr <;> cases m2 : ρ₁.eval sig fr' <;> rw [m1, m2] at h1 <;>
    simp only [ORen] at h1 <;>
    cases m3 : ρ₂.eval sig fr <;> cases m4 : ρ₂.eval sig fr' <;> rw [m3, m4] at h2 <;>
    simp only [ORen] at h2 <;> simp
  rename_i a a' b b'
  constructor
  · rintro rfl; exact h1.functional hπ hbd h2
  · rintro rfl; exact h1.injective hπ hbd h2

include hπ hbd in
/-- A test that fails on a view fails on every renaming of it. -/
theorem not_test_of_ren {sig : Signature} (hs : NoAC sig) {fr fr' : List Bytes} (hfr : RenL π fr fr')
    {ρ₁ ρ₂ : Recipe} (h : ¬ ((ρ₁.eval sig fr).isSome = true ∧ ρ₁.eval sig fr = ρ₂.eval sig fr)) :
    (ρ₁.eval sig fr').isSome = true → ρ₁.eval sig fr' ≠ ρ₂.eval sig fr' :=
  fun h1 h2 => h ((ren_test hπ hbd hs hfr ρ₁ ρ₂).2 ⟨h1, h2⟩)

/-- The renaming of one fresh value into another. -/
def ren1 (a b : Bytes) : Bytes → Bytes → Prop := fun x y => x = a ∧ y = b

theorem renaming_ren1 (t s t' s' : Nat) : Renaming (ren1 (freshValue t s) (freshValue t' s')) where
  fresh h := ⟨t, s, h.1⟩
  fresh' h := ⟨t', s', h.2⟩
  func h h' := h.2.trans h'.2.symm
  inj h h' := h.1.trans h'.1.symm

theorem ren_ren1 (a b : Bytes) : Ren (ren1 a b) a b := .ren ⟨rfl, rfl⟩

include hbd in
/-- **A test that fails on the view `[freshValue t s]` fails on every view of one fresh value**
    (in a signature without AC symbols): the environment cannot tell fresh values apart. -/
theorem not_test_fresh {sig : Signature} (hs : NoAC sig) {ρ₁ ρ₂ : Recipe} {t s : Nat}
    (h : ¬ ((ρ₁.eval sig [freshValue t s]).isSome = true ∧
      ρ₁.eval sig [freshValue t s] = ρ₂.eval sig [freshValue t s])) (t' s' : Nat) :
    (ρ₁.eval sig [freshValue t' s']).isSome = true →
      ρ₁.eval sig [freshValue t' s'] ≠ ρ₂.eval sig [freshValue t' s'] :=
  not_test_of_ren (renaming_ren1 t s t' s') hbd hs (RenL.cons (ren_ren1 _ _) RenL.nil) h

/-! ### Occurrences of fresh values, and growing renamings -/

/-- `a` occurs in `v`. -/
inductive Occurs (a : Bytes) : Bytes → Prop
  | here : Occurs a a
  | arg {f : String} {args : List Bytes} {x : Bytes} : x ∈ args → Occurs a x → Occurs a (nd f args)

/-- All fresh values in `v` are from before `L`. -/
def Young (L : Nat) (v : Bytes) : Prop := ∀ t s, Occurs (freshValue t s) v → t < L

theorem Occurs.trans {a b c : Bytes} (h1 : Occurs a b) (h2 : Occurs b c) : Occurs a c := by
  induction h2 with
  | here => exact h1
  | arg hx _ ih => exact .arg hx ih

theorem Young.mono {L L' : Nat} {v : Bytes} (h : Young L v) (hl : L ≤ L') : Young L' v :=
  fun t s ho => Nat.lt_of_lt_of_le (h t s ho) hl

include hbd in
theorem Young.node {L : Nat} {f : String} {args : List Bytes} (h : ∀ x ∈ args, Young L x) :
    Young L (nd f args) := by
  intro t s ho
  generalize e : nd f args = v at ho
  cases ho with
  | here => have := hbd.app_rnd t s; rw [← e, view_node] at this; cases this
  | arg hx ho' => obtain ⟨rfl, rfl⟩ := node_inj e; exact h _ hx t s ho'

/-- **A renaming may grow** by values that do not occur in the related values. -/
theorem Ren.mono {π' : Bytes → Bytes → Prop} {a b : Bytes} (h : Ren π a b)
    (hsub : ∀ {x y}, π x y → π' x y) (hnew : ∀ {x y}, π' x y → Occurs x a → π x y)
    (hnew' : ∀ {x y}, π' x y → Occurs y a → π x y) : Ren π' a b := by
  induction h with
  | ren h => exact .ren (hsub h)
  | atom hv hn hn' => exact .atom hv (fun c hc => hn c (hnew hc .here)) (fun c hc => hn' c (hnew' hc .here))
  | node hl _ ih =>
    exact .node hl fun i h h' => ih i h h' (fun hc ho => hnew hc (.arg (List.getElem_mem h) ho))
      (fun hc ho => hnew' hc (.arg (List.getElem_mem h) ho))

/-! ### Images, freshness and normal forms -/

/-- Every value in the range of a renaming is in its domain (e.g. for products of swaps). -/
def Closed (π : Bytes → Bytes → Prop) : Prop := ∀ {a c}, π c a → ∃ b, π a b

include hπ in
/-- Every value has a renamed image, if the renaming is closed. -/
theorem ren_exists (hcl : Closed π) (a : Bytes) : ∃ b, Ren π a b := by
  refine app_induction (fun a => ∃ b, Ren π a b) ?_ ?_ a
  · intro a hv
    by_cases h : ∃ b, π a b
    · obtain ⟨b, hb⟩ := h; exact ⟨b, .ren hb⟩
    · exact ⟨a, .atom hv (fun b hb => h ⟨b, hb⟩) (fun c hc => h (hcl hc))⟩
  · intro v ih
    have : ∀ (xs : List Bytes), (∀ y ∈ xs, ∃ b, Ren π y b) → ∃ ys, RenL π xs ys := by
      intro xs hxs
      induction xs with
      | nil => exact ⟨[], RenL.nil⟩
      | cons x xs ihx =>
        obtain ⟨y, hy⟩ := hxs x List.mem_cons_self
        obtain ⟨ys, hys⟩ := ihx fun z hz => hxs z (List.mem_cons_of_mem _ hz)
        exact ⟨y :: ys, RenL.cons hy hys⟩
    obtain ⟨ys, hys⟩ := this v.args ih
    exact ⟨nd v.sym ys, .node hys.1 hys.2⟩

include hπ in
theorem ren_existsL (hcl : Closed π) (xs : List Bytes) : ∃ ys, RenL π xs ys := by
  induction xs with
  | nil => exact ⟨[], RenL.nil⟩
  | cons x xs ih =>
    obtain ⟨y, hy⟩ := ren_exists hπ hcl x
    obtain ⟨ys, hys⟩ := ih
    exact ⟨y :: ys, RenL.cons hy hys⟩

include hπ hbd in
/-- Renaming keeps fresh values fresh. -/
theorem Ren.isFresh {a b : Bytes} (h : Ren π a b) (ha : isFresh a = true) : isFresh b = true := by
  cases h with
  | ren h =>
    obtain ⟨t, s, rfl⟩ := hπ.fresh' h
    simp [Tamarin.isFresh, freshValue, BytesView.view?_pack]
  | atom _ _ _ => exact ha
  | node _ _ => simp [Tamarin.isFresh, hbd.rnd_node] at ha

include hπ hbd in
/-- Renaming fixes public names. -/
theorem Ren.eq_of_pub {a b : Bytes} (h : Ren π a b) (ha : isPub a = true) : b = a := by
  cases h with
  | ren h =>
    obtain ⟨t, s, rfl⟩ := hπ.fresh h
    simp [isPub, hbd.lit_rnd] at ha
  | atom _ _ _ => rfl
  | node _ _ => simp [isPub, hbd.lit_node] at ha

include hπ hbd in
/-- **Renaming keeps normal forms normal**, in a signature without AC builtins. -/
theorem Ren.isNormal {sig : Signature} (hs : NoAC sig) (hcl : Closed π) {a : Bytes} (ha : IsNormal sig a) :
    ∀ {b}, Ren π a b → IsNormal sig b := by
  induction ha with
  | pub a hp => intro b h; rw [h.eq_of_pub hπ hbd hp]; exact .pub a hp
  | fresh a hf => intro b h; exact .fresh b (h.isFresh hπ hbd hf)
  | app f args hsym _ ih =>
    intro b h
    obtain ⟨ys, hys⟩ := ren_existsL hπ hcl args
    have e := h.functional hπ hbd (ren_app hπ hbd hs f hys)
    subst e
    refine .app f ys (by rw [← hys.1]; exact hsym) fun y hy => ?_
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hy
    exact ih _ (List.getElem_mem (hys.1 ▸ hi)) (hys.2 i (hys.1 ▸ hi) hi)

/-! ### Young values stay young under the environment's computations -/

theorem young_of_occurs {L : Nat} {v w : Bytes} (hw : Young L w) (h : Occurs v w) : Young L v :=
  fun t s ho => hw t s (ho.trans h)

mutual
/-- Matching binds subterms. -/
theorem matchEquationTerm_sub : ∀ (p : EquationTerm) {b : Bytes} {s s' : Subst}, matchEquationTerm p b s = some s' →
    ∀ v ∈ s'.map (·.2), v ∈ s.map (·.2) ∨ Occurs v b
  | .var n, b, s, s', h => by
    simp only [matchEquationTerm] at h
    cases hl : s.lookup n with
    | some c =>
      rw [hl] at h
      simp only at h
      by_cases hc : c = b
      · rw [if_pos hc] at h; cases h; exact fun v hv => .inl hv
      · rw [if_neg hc] at h; cases h
    | none =>
      rw [hl] at h
      simp only [Option.some.injEq] at h
      subst h
      intro v hv
      simp only [List.map_cons, List.mem_cons] at hv
      rcases hv with rfl | hv
      · exact .inr .here
      · exact .inl hv
  | .app g ps, b, s, s', h => by
    simp only [matchEquationTerm] at h
    cases hv : b.view? AppF with
    | none => rw [hv] at h; cases h
    | some x =>
      rw [hv] at h
      simp only at h
      split at h
      · intro v hv'
        rcases matchEquationTerms_sub ps h v hv' with h1 | ⟨y, hy, ho⟩
        · exact .inl h1
        · rw [eq_node_of_view' hv]; exact .inr (.arg hy ho)
      · cases h
theorem matchEquationTerms_sub : ∀ (ps : List EquationTerm) {bs : List Bytes} {s s' : Subst}, matchEquationTerms ps bs s = some s' →
    ∀ v ∈ s'.map (·.2), v ∈ s.map (·.2) ∨ ∃ y ∈ bs, Occurs v y
  | [], [], s, s', h => by simp only [matchEquationTerms] at h; cases h; exact fun v hv => .inl hv
  | [], _ :: _, _, _, h => by simp [matchEquationTerms] at h
  | _ :: _, [], _, _, h => by simp [matchEquationTerms] at h
  | p :: ps, b :: bs, s, s', h => by
    simp only [matchEquationTerms] at h
    cases h1 : matchEquationTerm p b s with
    | none => rw [h1] at h; cases h
    | some s1 =>
      rw [h1] at h
      simp only [Option.bind_some] at h
      intro v hv
      rcases matchEquationTerms_sub ps h v hv with h2 | ⟨y, hy, ho⟩
      · rcases matchEquationTerm_sub p h1 v h2 with h3 | h3
        · exact .inl h3
        · exact .inr ⟨b, List.mem_cons_self, h3⟩
      · exact .inr ⟨y, List.mem_cons_of_mem _ hy, ho⟩
end

include hbd in
mutual
theorem young_instEquationTerm {L : Nat} : ∀ (p : EquationTerm) {s : Subst}, (∀ v ∈ s.map (·.2), Young L v) →
    Young L (instEquationTerm s p)
  | .var n, s, hs => by
    simp only [instEquationTerm]
    cases hl : s.lookup n with
    | none => exact Young.node hbd (by simp)
    | some v =>
      apply hs
      induction s with
      | nil => simp at hl
      | cons e s ih =>
        obtain ⟨m, w⟩ := e
        simp only [List.lookup] at hl
        by_cases hn : n = m
        · subst hn; simp at hl; subst hl; simp
        · have : (n == m) = false := by simpa using hn
          rw [this] at hl
          exact List.mem_cons_of_mem _ (ih (fun v hv => hs v (List.mem_cons_of_mem _ hv)) hl)
  | .app g ps, s, hs => by
    simp only [instEquationTerm]
    exact Young.node hbd (young_instEquationTerms ps hs)
theorem young_instEquationTerms {L : Nat} : ∀ (ps : List EquationTerm) {s : Subst}, (∀ v ∈ s.map (·.2), Young L v) →
    ∀ x ∈ instEquationTerms s ps, Young L x
  | [], s, hs => by simp [instEquationTerms]
  | p :: ps, s, hs => by
    simp only [instEquationTerms, List.mem_cons]
    rintro x (rfl | hx)
    · exact young_instEquationTerm p hs
    · exact young_instEquationTerms ps hs x hx
end

include hbd in
/-- **`app` keeps values young**, in a signature without AC builtins. -/
theorem young_app {sig : Signature} (hs : NoAC sig) (f : String) {L : Nat} {args : List Bytes}
    (h : ∀ x ∈ args, Young L x) : Young L (Tamarin.app sig f args) := by
  obtain ⟨h1, h2, h3, h4⟩ := hs
  unfold Tamarin.app
  simp only [h1, h2, h3, h4, Signature.acSym?, List.find?_nil, Bool.false_and, Bool.false_eq_true,
    ↓reduceIte]
  have key : ∀ (rules : List Equation) (b : Bytes), rules.findSome? (fun r => r.rewrite? f args) = some b →
      Young L b := by
    intro rules b hb
    induction rules with
    | nil => simp at hb
    | cons r rs ih =>
      simp only [List.findSome?_cons] at hb
      cases hr : r.rewrite? f args with
      | none => rw [hr] at hb; exact ih hb
      | some c =>
        rw [hr] at hb
        cases hb
        unfold Equation.rewrite? at hr
        split at hr
        · split at hr
          · rename_i ps _ _
            obtain ⟨st, hst, rfl⟩ := Option.map_eq_some_iff.1 hr
            refine young_instEquationTerm hbd _ fun v hv => ?_
            rcases matchEquationTerms_sub ps hst v hv with hv | ⟨y, hy, ho⟩
            · simp at hv
            · exact young_of_occurs (h y hy) ho
          · cases hr
        · cases hr
  cases hb : sig.rules.findSome? (fun r => r.rewrite? f args) with
  | none => exact Young.node hbd h
  | some b => exact key _ b hb

include hbd in
theorem young_lit (L : Nat) (l : ByteArray) : Young L (Literal.literalToBytes l) := by
  intro t s ho
  generalize e : (Literal.literalToBytes l : Bytes) = v at ho
  cases ho with
  | here =>
    have := hbd.rnd_lit l
    rw [e] at this
    simp [freshValue, BytesView.view?_pack] at this
  | arg _ _ =>
    have := hbd.app_lit l
    rw [e, view_node] at this
    cases this

include hbd in
mutual
/-- **The environment computes young values from a young view.** -/
theorem young_eval {sig : Signature} (hs : NoAC sig) {L : Nat} {fr : List Bytes} (hfr : ∀ m ∈ fr, Young L m) :
    ∀ (ρ : Recipe) {m : Bytes}, ρ.eval sig fr = some m → Young L m
  | .out n, m, h => by
    simp only [Recipe.eval] at h
    exact hfr m (List.mem_of_getElem? h)
  | .lit l, m, h => by
    simp only [Recipe.eval, Option.some.injEq] at h
    subst h
    exact young_lit hbd L l
  | .app f args, m, h => by
    simp only [Recipe.eval] at h
    split at h
    · cases he : Recipe.evalList sig fr args with
      | none => rw [he] at h; cases h
      | some bs =>
        rw [he] at h
        cases h
        exact young_app hbd hs f (young_evalList hs hfr args he)
    · cases h
  | .destr f args, m, h => by
    simp only [Recipe.eval] at h
    split at h
    · cases he : Recipe.evalList sig fr args with
      | none => rw [he] at h; cases h
      | some bs =>
        rw [he] at h
        simp only at h
        split at h
        · cases h; exact young_app hbd hs f (young_evalList hs hfr args he)
        · cases h
    · cases h
theorem young_evalList {sig : Signature} (hs : NoAC sig) {L : Nat} {fr : List Bytes} (hfr : ∀ m ∈ fr, Young L m) :
    ∀ (rs : List Recipe) {bs : List Bytes}, Recipe.evalList sig fr rs = some bs → ∀ x ∈ bs, Young L x
  | [], bs, h => by simp only [Recipe.evalList, Option.some.injEq] at h; subst h; simp
  | r :: rs, bs, h => by
    simp only [Recipe.evalList] at h
    cases h1 : r.eval sig fr with
    | none => rw [h1] at h; simp at h
    | some b =>
      cases h2 : Recipe.evalList sig fr rs with
      | none => rw [h1, h2] at h; simp at h
      | some bs' =>
        rw [h1, h2] at h
        simp only [Option.some.injEq] at h
        subst h
        intro x hx
        simp only [List.mem_cons] at hx
        rcases hx with rfl | hx
        · exact young_eval hs hfr r h1
        · exact young_evalList hs hfr rs h2 x hx
end

end Rename

end Tamarin.Diff
