/-
  The normaliser decides the equational theory of the builtin `multiset` (design document §15.8).

  Tamarin's builtin `multiset` adds the function symbol `union` (written `a ++ b` or `a + b`),
  associative and commutative, and no other equation (`msetRules` is empty in
  `Term/Builtin/Rules.hs`). Its equational theory is that of the user's equations `R` together
  with the two equations of `unionAC` (data, like the user's equations):

    `union(x0, union(x1, x2)) = union(union(x0, x1), x2)`,   `union(x0, x1) = union(x1, x0)`.

  `app` (`Term.lean`) normalises a union with `mkUnion`: nested unions flattened, the elements
  sorted. This file proves (`val_eq_iff_eqE_ms`, and `eval_eq_iff_eqE_ms` for `GTerm`)

    `t.val sig fv pv = u.val sig fv pv ↔ EqE (sig.rules ++ unionAC) t u`

  for messages `t`, `u` whose unions have two arguments (`Semantics.Term.Binary`; every message built
  from the signature is one, `Semantics.Msg.Built.binary`), with the hypotheses of `val_eq_iff_eqE`
  (`Normalise.lean`: no Diffie-Hellman, exclusive or or user-defined AC symbols; subterm-convergent
  equations, confluent as rewriting on terms) and one more: the user's equations do not mention
  `union` (`Signature.unionFree`, decidable). The confluence hypothesis is the one of
  `val_eq_iff_eqE`, about the user's equations as rewriting on terms, with `union` as any other
  symbol: no confluence modulo AC is assumed.

  The proof.
  1. Canonical messages (`Canon`): every union is a right-nested chain `union(x1, union(x2, …))`
     (`rnest`) of at least two elements that are not unions (or the union without arguments,
     which only a message that is not binary has). `embedF` is the value of a message
     without normalisation, except that unions are flattened (not sorted). On canonical
     messages `embedF` is injective (`Canon.embedF_inj`).
  2. Every message `t` has a canonical, irreducible message `m` with `t.val = m.embedF`; if `t`
     is binary, `m` is binary and `t` equals `m` modulo the equations (`exists_canon`): the
     elements of a union are sorted by their values, the rest is the normaliser `nf` of
     `Normalise.lean` (the equations do not mention `union`, so they match canonical messages
     through `embedF` as they match terms through `embed`). So equal values give equal `m`,
     and equal messages modulo the equations (`→`).
  3. Each instance of an equation has equal values on both sides (`val_respects`): for the AC
     equations because `mkUnion` sorts; for a user equation `l = r` and any substitution `θ`,
     both sides have the value of `nf` applied to the instance with the canonical messages of
     `θ`'s values, and these are equal by confluence (`eqE_iff_nf`).
-/
import TamarinDyLean.ProtocolProofs.Multiset

set_option linter.unusedSectionVars false

namespace Tamarin

open Semantics

open DY

variable {FN PN : Type} [DecidableEq FN] [DecidableEq PN]

/-! ## The equations of the multiset union -/

/-- Associativity and commutativity of the multiset union, as equations (`x0`, `x1`, `x2`):
    `union(x0, union(x1, x2)) = union(union(x0, x1), x2)` and `union(x0, x1) = union(x1, x0)`.
    Tamarin's builtin `multiset` has no other equation. -/
def unionAC : List Equation :=
  [⟨.app "union" [.var 0, .app "union" [.var 1, .var 2]], .app "union" [.app "union" [.var 0, .var 1], .var 2]⟩,
   ⟨.app "union" [.var 0, .var 1], .app "union" [.var 1, .var 0]⟩]

/-- The equations of a signature: its equations, and those of `union` with the builtin
    `multiset`. (Without multisets this is `sig.rules`, the equations of `val_eq_iff_eqE`.) -/
def Semantics.Signature.msEquations (sig : Signature) : List Equation :=
  sig.rules ++ (if sig.multiset then unionAC else [])

/-- No equation mentions the multiset union (decidable, e.g. by `decide`). -/
def Semantics.Signature.unionFree (sig : Signature) : Bool :=
  sig.rules.all fun r => !r.lhs.hasUnion && !r.rhs.hasUnion

theorem Semantics.EquationTerm.hasUnionList_eq_false {ps : List EquationTerm} (h : EquationTerm.hasUnionList ps = false) :
    ∀ p ∈ ps, p.hasUnion = false := by
  induction ps with
  | nil => simp
  | cons q qs ih =>
    simp only [EquationTerm.hasUnionList, Bool.or_eq_false_iff] at h
    intro p hp
    rcases List.mem_cons.1 hp with rfl | hp
    · exact h.1
    · exact ih h.2 p hp

theorem Semantics.EquationTerm.hasUnion_app {g : String} {ps : List EquationTerm} (h : EquationTerm.hasUnion (.app g ps) = false) :
    g ≠ "union" ∧ ∀ p ∈ ps, p.hasUnion = false := by
  simp only [EquationTerm.hasUnion, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at h
  exact ⟨h.1, EquationTerm.hasUnionList_eq_false h.2⟩

theorem Semantics.Signature.unionFree_spec {sig : Signature} (h : sig.unionFree = true) :
    ∀ r ∈ sig.rules, r.lhs.hasUnion = false ∧ r.rhs.hasUnion = false := by
  intro r hr
  have := List.all_eq_true.1 h r hr
  simpa using this

/-! ## Messages: unions with two arguments, canonical unions -/

/-- The message is a union. -/
def Semantics.Term.isUnion : Semantics.Msg FN PN → Bool
  | .app f _ => f == "union"
  | _ => false

/-- Every union has two arguments, as the unions Tamarin writes (`a ++ b`). -/
inductive Semantics.Term.Binary : Semantics.Msg FN PN → Prop
  | fresh (n : FN) : Binary (.fresh n)
  | pub (p : PN) : Binary (.pub p)
  | app (f : String) (args : List (Semantics.Msg FN PN)) : (f = "union" → args.length = 2) →
      (∀ a ∈ args, Binary a) → Binary (.app f args)

/-- The union of a list, nested to the right: `union(x1, union(x2, … xn))`; one element is
    itself, none is the (junk) union without arguments. -/
def rnest : List (Semantics.Msg FN PN) → Semantics.Msg FN PN
  | [] => .app "union" []
  | [x] => x
  | x :: y :: r => .app "union" [x, rnest (y :: r)]

/-- The elements of a right-nested union (`rnest`'s inverse on canonical messages). -/
def rnestElems : Semantics.Msg FN PN → List (Semantics.Msg FN PN)
  | .app f [x, y] => if f = "union" then x :: rnestElems y else [.app f [x, y]]
  | .app f [] => if f = "union" then [] else [.app f []]
  | m => [m]

/-- Canonical messages: every union is a right-nested chain of elements that are not unions,
    of length other than one (`rnest`). -/
inductive Canon : Semantics.Msg FN PN → Prop
  | fresh (n : FN) : Canon (.fresh n)
  | pub (p : PN) : Canon (.pub p)
  | app (f : String) (args : List (Semantics.Msg FN PN)) : f ≠ "union" → (∀ a ∈ args, Canon a) →
      Canon (.app f args)
  | union (L : List (Semantics.Msg FN PN)) : L.length ≠ 1 → (∀ x ∈ L, Canon x) →
      (∀ x ∈ L, x.isUnion = false) → Canon (rnest L)

theorem rnest_cons {x : Semantics.Msg FN PN} {l : List (Semantics.Msg FN PN)} (h : l ≠ []) :
    rnest (x :: l) = .app "union" [x, rnest l] := by
  rcases l with _ | ⟨y, r⟩
  · exact absurd rfl h
  · rfl

theorem rnest_isUnion {L : List (Semantics.Msg FN PN)} (h : L.length ≠ 1) : (rnest L).isUnion = true := by
  rcases L with _ | ⟨x, _ | ⟨y, r⟩⟩
  · rfl
  · simp at h
  · rfl

theorem rnestElems_of_not_union {m : Semantics.Msg FN PN} (h : m.isUnion = false) : rnestElems m = [m] := by
  match m with
  | .fresh _ => rfl
  | .pub _ => rfl
  | .app f [] =>
    simp only [Semantics.Term.isUnion, beq_eq_false_iff_ne] at h
    simp [rnestElems, h]
  | .app f [x, y] =>
    simp only [Semantics.Term.isUnion, beq_eq_false_iff_ne] at h
    simp [rnestElems, h]
  | .app f [x] => simp [rnestElems]
  | .app f (x :: y :: z :: r) => simp [rnestElems]

theorem rnestElems_rnest : ∀ {L : List (Semantics.Msg FN PN)}, (∀ x ∈ L, x.isUnion = false) → rnestElems (rnest L) = L
  | [], _ => by simp [rnest, rnestElems]
  | [x], h => by simp only [rnest]; exact rnestElems_of_not_union (h x (by simp))
  | x :: y :: r, h => by
    simp only [rnest, rnestElems, ite_true]
    rw [rnestElems_rnest (L := y :: r) (fun z hz => h z (List.mem_cons_of_mem _ hz))]

/-- A canonical message is the chain of its elements, which are canonical and not unions. -/
theorem Canon.rnestElems_spec {m : Semantics.Msg FN PN} (h : Canon m) :
    (∀ x ∈ rnestElems m, Canon x) ∧ (∀ x ∈ rnestElems m, x.isUnion = false) ∧ rnest (rnestElems m) = m := by
  cases h with
  | fresh n => exact ⟨fun x hx => by simp [rnestElems] at hx; subst hx; exact .fresh n,
      fun x hx => by simp [rnestElems] at hx; subst hx; rfl, rfl⟩
  | pub p => exact ⟨fun x hx => by simp [rnestElems] at hx; subst hx; exact .pub p,
      fun x hx => by simp [rnestElems] at hx; subst hx; rfl, rfl⟩
  | app f args hf ha =>
    have hu : (Semantics.Term.app f args : Semantics.Msg FN PN).isUnion = false := by simp [Semantics.Term.isUnion, hf]
    rw [rnestElems_of_not_union hu]
    exact ⟨by simp; exact .app f args hf ha, by simp [hu], rfl⟩
  | union L hl h1 h2 =>
    rw [rnestElems_rnest h2]
    exact ⟨h1, h2, rfl⟩

/-- Inversion: the arguments of a canonical application other than a union are canonical. -/
theorem Canon.app_args {m : Semantics.Msg FN PN} (h : Canon m) {f : String} {args : List (Semantics.Msg FN PN)}
    (hm : m = .app f args) (hf : f ≠ "union") : ∀ a ∈ args, Canon a := by
  cases h with
  | fresh => cases hm
  | pub => cases hm
  | app g as hg ha => cases hm; exact ha
  | union L hl h1 h2 =>
    have := rnest_isUnion hl
    rw [hm] at this
    simp [Semantics.Term.isUnion, hf] at this

theorem Canon.bot : Canon (bot : Semantics.Msg FN PN) := .app "⊥" [] (by decide) (by simp)

/-! ## Subterms, irreducibility and binary messages -/

theorem sub_of_mem_rnestElems : ∀ {m x : Semantics.Msg FN PN}, x ∈ rnestElems m → Sub x m
  | .fresh n, x, h => by simp [rnestElems] at h; subst h; exact .refl _
  | .pub p, x, h => by simp [rnestElems] at h; subst h; exact .refl _
  | .app f [], x, h => by
    by_cases hf : f = "union"
    · simp [rnestElems, hf] at h
    · simp [rnestElems, hf] at h; subst h; exact .refl _
  | .app f [a, y], x, h => by
    by_cases hf : f = "union"
    · simp only [rnestElems, hf, ite_true, List.mem_cons] at h
      rcases h with rfl | h
      · exact .arg (by simp) (.refl _)
      · exact .arg (by simp) (sub_of_mem_rnestElems h)
    · simp [rnestElems, hf] at h; subst h; exact .refl _
  | .app f [a], x, h => by simp [rnestElems] at h; subst h; exact .refl _
  | .app f (a :: b :: c :: r), x, h => by simp [rnestElems] at h; subst h; exact .refl _

theorem Semantics.Term.Binary.sub {u t : Semantics.Msg FN PN} (hs : Sub u t) (h : t.Binary) : u.Binary := by
  induction hs with
  | refl => exact h
  | arg ha _ ih =>
    cases h with
    | app _ _ _ hargs => exact ih (hargs _ ha)

theorem Semantics.Term.Binary.rnestElems_ne_nil {m : Semantics.Msg FN PN} (h : m.Binary) : rnestElems m ≠ [] := by
  match m, h with
  | .fresh _, _ => simp [rnestElems]
  | .pub _, _ => simp [rnestElems]
  | .app f [], .app _ _ hl _ =>
    by_cases hf : f = "union"
    · simp at hl; exact absurd (hl hf) (by decide)
    · simp [rnestElems, hf]
  | .app f [x, y], _ => by_cases hf : f = "union" <;> simp [rnestElems, hf]
  | .app f [x], _ => simp [rnestElems]
  | .app f (x :: y :: z :: r), _ => simp [rnestElems]

theorem binary_rnest : ∀ {L : List (Semantics.Msg FN PN)}, L ≠ [] → (∀ x ∈ L, x.Binary) → (rnest L).Binary
  | [], h, _ => absurd rfl h
  | [x], _, h => h x (by simp)
  | x :: y :: r, _, h => by
    simp only [rnest]
    refine .app _ _ (fun _ => rfl) ?_
    intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · exact h a (by simp)
    · exact binary_rnest (by simp) (fun z hz => h z (List.mem_cons_of_mem _ hz))

section Rules

variable {R : List Equation}

/-- The left-hand sides are applications other than the union. -/
def LhsNotUnion (R : List Equation) : Prop := ∀ r ∈ R, ∃ g ps, r.lhs = .app g ps ∧ g ≠ "union"

theorem LhsNotUnion.app (hl : LhsNotUnion R) : ∀ r ∈ R, ∃ g ps, r.lhs = .app g ps := by
  intro r hr
  obtain ⟨g, ps, h, -⟩ := hl r hr
  exact ⟨g, ps, h⟩

/-- No equation rewrites a union at the root. -/
theorem grewrite?_union (hl : LhsNotUnion R) (args : List (Semantics.Msg FN PN)) :
    ∀ r ∈ R, r.grewrite? "union" args = none := by
  intro r hr
  obtain ⟨g, ps, h, hg⟩ := hl r hr
  unfold Equation.grewrite?
  rw [h]
  simp [hg]

theorem irreducible_rnest (hl : LhsNotUnion R) :
    ∀ {L : List (Semantics.Msg FN PN)}, (∀ x ∈ L, Irreducible R x) → Irreducible R (rnest L)
  | [], _ => irreducible_app hl.app (grewrite?_union hl []) (by simp)
  | [x], h => h x (by simp)
  | x :: y :: r, h => by
    simp only [rnest]
    refine irreducible_app hl.app (grewrite?_union hl _) ?_
    intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · exact h a (by simp)
    · exact irreducible_rnest hl (fun z hz => h z (List.mem_cons_of_mem _ hz))

theorem nf_self_of_irreducible {m : Semantics.Msg FN PN} (h : Irreducible R m) : nf R m = m :=
  (nf_steps R m).eq_of_irreducible h

end Rules

/-! ## Properties preserved by matching, instantiation and root rewriting

  A property `P` of messages that holds of an application other than a union iff it holds of
  its arguments (both `Canon` and `Binary` do) is preserved by matching and instantiating
  patterns without unions, and so by root rewriting with equations without unions. -/

/-- A binding found by `lookup` is in the list. -/
theorem lookup_mem_gen {β : Type} {s : List (Nat × β)} {n : Nat} {v : β} (h : s.lookup n = some v) :
    (n, v) ∈ s := by
  induction s with
  | nil => simp [List.lookup] at h
  | cons q s ih =>
    obtain ⟨k, w⟩ := q
    by_cases hk : n = k
    · subst hk; simp [List.lookup] at h; subst h; simp
    · have : (n == k) = false := by simp [hk]
      simp [List.lookup, this] at h
      exact List.mem_cons_of_mem _ (ih h)

section Preserve

variable (P : Semantics.Msg FN PN → Prop)

/-- `P` holds of an application other than a union iff it holds of its arguments, and of `⊥`. -/
structure AppClosed : Prop where
  app : ∀ f args, f ≠ "union" → (∀ a ∈ args, P a) → P (.app f args)
  args : ∀ f args, f ≠ "union" → P (.app f args) → ∀ a ∈ args, P a

variable {P}

mutual
theorem gmatch_pres (hP : AppClosed P) : ∀ (p : EquationTerm) (t : Semantics.Msg FN PN) (s s' : MatchSubst FN PN),
    p.hasUnion = false → gmatch p t s = some s' → P t → (∀ q ∈ s, P q.2) → ∀ q ∈ s', P q.2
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
      have hu' := hu
      simp only [EquationTerm.hasUnion, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hu'
      exact gmatchs_pres hP ps ts s s' hu'.2 h (hP.args _ _ hu'.1 ht) hs
    · cases h
  | .app _ _, .fresh _, _, _, _, h, _, _ => by simp [gmatch] at h
  | .app _ _, .pub _, _, _, _, h, _, _ => by simp [gmatch] at h
theorem gmatchs_pres (hP : AppClosed P) : ∀ (ps : List EquationTerm) (ts : List (Semantics.Msg FN PN)) (s s' : MatchSubst FN PN),
    EquationTerm.hasUnionList ps = false → gmatchs ps ts s = some s' → (∀ t ∈ ts, P t) → (∀ q ∈ s, P q.2) →
      ∀ q ∈ s', P q.2
  | [], [], s, s', _, h, _, hs => by simp only [gmatchs, Option.some.injEq] at h; subst h; exact hs
  | p :: ps, t :: ts, s, s', hu, h, ht, hs => by
    simp only [EquationTerm.hasUnionList, Bool.or_eq_false_iff] at hu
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

theorem inst_pres (hP : AppClosed P) (θ : Nat → Semantics.Msg FN PN) (hθ : ∀ n, P (θ n)) :
    ∀ p : EquationTerm, p.hasUnion = false → P (p.inst θ) := by
  intro p
  induction p using EquationTerm.ind with
  | hvar n => intro _; simp only [EquationTerm.inst_var]; exact hθ n
  | happ g ps ih =>
    intro hu
    obtain ⟨hg, hps⟩ := EquationTerm.hasUnion_app hu
    rw [EquationTerm.inst_app]
    refine hP.app _ _ hg ?_
    intro a ha
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 ha
    exact ih p hp (hps p hp)

theorem rootNf_pres (hP : AppClosed P) (hbot : P bot) {R : List Equation}
    (hR : ∀ r ∈ R, r.lhs.hasUnion = false ∧ r.rhs.hasUnion = false) {f : String}
    {args : List (Semantics.Msg FN PN)} (hf : f ≠ "union") (hargs : ∀ a ∈ args, P a) :
    P (rootNf R f args) := by
  unfold rootNf
  split
  · next t ht =>
    obtain ⟨r, hr, hrw⟩ := List.exists_of_findSome?_eq_some ht
    obtain ⟨g, ps, s, hlr, hs, rfl, -⟩ := Equation.grewrite?_some hrw
    have hlu := (hR r hr).1
    rw [hlr] at hlu
    have hsP : ∀ q ∈ s, P q.2 :=
      gmatchs_pres hP ps args [] s (by simp [EquationTerm.hasUnion] at hlu; exact hlu.2) hs hargs (by simp)
    refine inst_pres hP s.fn ?_ r.rhs (hR r hr).2
    intro n
    unfold MatchSubst.fn
    cases hl : s.lookup n with
    | none => exact hbot
    | some v => exact hsP _ (lookup_mem_gen hl)
  · exact hP.app _ _ hf hargs

end Preserve

theorem canon_appClosed : AppClosed (Canon (FN := FN) (PN := PN)) where
  app _ _ hf h := .app _ _ hf h
  args _ _ hf h := h.app_args rfl hf

theorem binary_appClosed : AppClosed (Semantics.Term.Binary (FN := FN) (PN := PN)) where
  app f args hf h := .app f args (fun h' => absurd h' hf) h
  args f args _ h := by cases h with | app _ _ _ ha => exact ha

theorem Semantics.Term.Binary.bot : (bot : Semantics.Msg FN PN).Binary :=
  .app _ _ (fun h => absurd h (by decide)) (by simp)

/-! ## Equality modulo AC -/

section AC

variable {E : List Equation}


theorem EqE.union2 {a a' b b' : Semantics.Msg FN PN} (ha : EqE E a a') (hb : EqE E b b') :
    EqE E (.app "union" [a, b]) (.app "union" [a', b']) :=
  (EqE.congr_arg "union" [] [b] ha).trans (EqE.congr_arg "union" [a'] [] hb)

variable (hE : ∀ r ∈ unionAC, r ∈ E)
include hE

theorem EqE.assoc (a b c : Semantics.Msg FN PN) :
    EqE E (.app "union" [a, .app "union" [b, c]]) (.app "union" [.app "union" [a, b], c]) := by
  have := Step.root (R := E) (hE _ (by simp [unionAC]) : (unionAC[0]'(by decide)) ∈ E)
    (fun n => match n with | 0 => a | 1 => b | _ => c)
  exact .step (by simpa [unionAC, EquationTerm.inst_var, EquationTerm.inst_app] using this)

theorem EqE.comm (a b : Semantics.Msg FN PN) : EqE E (.app "union" [a, b]) (.app "union" [b, a]) := by
  have := Step.root (R := E) (hE _ (by simp [unionAC]) : (unionAC[1]'(by decide)) ∈ E)
    (fun n => match n with | 0 => a | _ => b)
  exact .step (by simpa [unionAC, EquationTerm.inst_var, EquationTerm.inst_app] using this)

/-- The union of two chains is the chain of their elements. -/
theorem EqE.rnest_append : ∀ {L1 L2 : List (Semantics.Msg FN PN)}, L1 ≠ [] → L2 ≠ [] →
    EqE E (.app "union" [rnest L1, rnest L2]) (rnest (L1 ++ L2))
  | [], _, h, _ => absurd rfl h
  | [x], L2, _, h2 => by simp only [rnest, List.singleton_append, rnest_cons h2]; exact .refl _
  | x :: y :: r, L2, _, h2 => by
    have ih := EqE.rnest_append (L1 := y :: r) (L2 := L2) (by simp) h2
    simp only [List.cons_append] at ih ⊢
    simp only [rnest]
    exact (EqE.assoc hE _ _ _).symm.trans (EqE.union2 (.refl _) ih)

/-- Chains of the same elements are equal. -/
theorem EqE.rnest_perm {L1 L2 : List (Semantics.Msg FN PN)} (h : L1.Perm L2) : EqE E (rnest L1) (rnest L2) := by
  induction h with
  | nil => exact .refl _
  | cons x h ih =>
    rename_i l l'
    rcases l with _ | ⟨y, r⟩
    · rw [List.nil_perm.1 h]; exact .refl _
    · have hl' : l' ≠ [] := fun e => by rw [e] at h; simpa using h.length_eq
      rw [rnest_cons (by simp), rnest_cons hl']
      exact EqE.union2 (.refl _) ih
  | swap x y l =>
    rcases l with _ | ⟨z, r⟩
    · exact EqE.comm hE _ _
    · simp only [rnest]
      exact (EqE.assoc hE _ _ _).trans ((EqE.union2 (EqE.comm hE _ _) (.refl _)).trans
        (EqE.assoc hE _ _ _).symm)
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

end AC

/-! ## Values -/

theorem flatMap_congr' {α β : Type} {f g : α → List β} : ∀ {l : List α}, (∀ a ∈ l, f a = g a) →
    l.flatMap f = l.flatMap g
  | [], _ => rfl
  | a :: l, h => by
    rw [List.flatMap_cons, List.flatMap_cons, h a (by simp),
      flatMap_congr' (fun b hb => h b (List.mem_cons_of_mem _ hb))]

theorem findSome?_congr_map {α β γ : Type} {g : β → γ} {h1 : α → Option γ} {h2 : α → Option β} :
    ∀ {l : List α}, (∀ a ∈ l, h1 a = (h2 a).map g) → l.findSome? h1 = (l.findSome? h2).map g
  | [], _ => rfl
  | a :: l, h => by
    rw [List.findSome?_cons, List.findSome?_cons, h a (by simp)]
    cases h2 a with
    | some b => rfl
    | none => exact findSome?_congr_map (fun b hb => h b (List.mem_cons_of_mem _ hb))

theorem map_inj_of_mem {α β : Type} {f : α → β} {P : α → Prop} :
    ∀ {L L' : List α}, (∀ x ∈ L, ∀ y, P y → f x = f y → x = y) → (∀ y ∈ L', P y) →
      L.map f = L'.map f → L = L'
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, _, h => by simp at h
  | _ :: _, [], _, _, h => by simp at h
  | x :: L, y :: L', hx, hy, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    rw [hx x (by simp) y (hy y (by simp)) h.1,
      map_inj_of_mem (fun z hz => hx z (List.mem_cons_of_mem _ hz)) (fun z hz => hy z (List.mem_cons_of_mem _ hz)) h.2]

section Values

variable [Bytes.Def] [Bytes.Has AppF]
variable [Bytes.Has Literal.BytesPart.Functor] [Bytes.Has Random.BytesPart.Functor]
variable {fv : FN → Bytes} {pv : PN → Bytes}

/-- The value of a message without normalisation, except that unions are flattened (their
    elements are not sorted): on a canonical message, the value it has as a normal form. -/
def Semantics.Term.embedF (fv : FN → Bytes) (pv : PN → Bytes) : Semantics.Msg FN PN → Bytes
  | .fresh n => fv n
  | .pub p => pv p
  | .app f args =>
    if f = "union" then node "union" ((args.map (fun a => a.embedF fv pv)).flatMap unionArgs)
    else node f (args.map (fun a => a.embedF fv pv))

theorem embedF_app {f : String} (hf : f ≠ "union") (args : List (Semantics.Msg FN PN)) :
    (Semantics.Term.app f args).embedF fv pv = node f (args.map (Semantics.Term.embedF fv pv)) := by
  simp [Semantics.Term.embedF, hf]

theorem embedF_union (args : List (Semantics.Msg FN PN)) :
    (Semantics.Term.app "union" args).embedF fv pv =
      node "union" ((args.map (Semantics.Term.embedF fv pv)).flatMap unionArgs) := by
  simp [Semantics.Term.embedF]

theorem unionArgs_embedF_of_not_union (hd : AtomEmbedding fv pv) {m : Semantics.Msg FN PN}
    (h : m.isUnion = false) : unionArgs (m.embedF fv pv) = [m.embedF fv pv] := by
  cases m using Semantics.Msg.cases with
  | fresh n =>
    have := hd.fv_app n
    simp only [Semantics.Term.embedF]
    exact unionArgs_of_none this
  | pub p =>
    have := hd.pv_app p
    simp only [Semantics.Term.embedF]
    exact unionArgs_of_none this
  | app f args =>
    simp only [Semantics.Term.isUnion, beq_eq_false_iff_ne] at h
    rw [embedF_app h]
    exact unionArgs_node h

theorem unionArgs_embedF_rnest (hd : AtomEmbedding fv pv) :
    ∀ {L : List (Semantics.Msg FN PN)}, (∀ x ∈ L, x.isUnion = false) →
      unionArgs ((rnest L).embedF fv pv) = L.map (Semantics.Term.embedF fv pv)
  | [], _ => by simp [rnest, embedF_union, unionArgs_union]
  | [x], h => by simp only [rnest]; rw [unionArgs_embedF_of_not_union hd (h x (by simp))]; rfl
  | x :: y :: r, h => by
    simp only [rnest]
    rw [embedF_union, unionArgs_union]
    simp only [List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [unionArgs_embedF_of_not_union hd (h x (by simp)),
      unionArgs_embedF_rnest hd (L := y :: r) (fun z hz => h z (List.mem_cons_of_mem _ hz))]
    rfl

theorem embedF_rnest (hd : AtomEmbedding fv pv) {L : List (Semantics.Msg FN PN)} (hL : ∀ x ∈ L, x.isUnion = false)
    (hlen : L.length ≠ 1) : (rnest L).embedF fv pv = node "union" (L.map (Semantics.Term.embedF fv pv)) := by
  match L, hL, hlen with
  | [], _, _ => simp [rnest, embedF_union]
  | [x], _, h => simp at h
  | x :: y :: r, hL, _ =>
    have := unionArgs_embedF_rnest hd hL
    simp only [rnest] at this ⊢
    rw [embedF_union, unionArgs_union] at this
    rw [embedF_union, this]

/-- The elements of a canonical message's value are the values of its elements. -/
theorem Canon.unionArgs_embedF (hd : AtomEmbedding fv pv) {m : Semantics.Msg FN PN} (h : Canon m) :
    unionArgs (m.embedF fv pv) = (rnestElems m).map (Semantics.Term.embedF fv pv) := by
  obtain ⟨-, h2, h3⟩ := h.rnestElems_spec
  conv => lhs; rw [← h3]
  exact unionArgs_embedF_rnest hd h2

theorem view_embedF_app {f : String} (hf : f ≠ "union") (args : List (Semantics.Msg FN PN)) :
    ((Semantics.Term.app f args).embedF fv pv).view? AppF = some ⟨f, args.map (Semantics.Term.embedF fv pv)⟩ := by
  rw [embedF_app hf]; exact node_view _ _

theorem view_embedF_rnest (hd : AtomEmbedding fv pv) {L : List (Semantics.Msg FN PN)}
    (hL : ∀ x ∈ L, x.isUnion = false) (hlen : L.length ≠ 1) :
    ((rnest L).embedF fv pv).view? AppF = some ⟨"union", L.map (Semantics.Term.embedF fv pv)⟩ := by
  rw [embedF_rnest hd hL hlen]; exact node_view _ _

/-- **On canonical messages, `embedF` is injective.** -/
theorem Canon.embedF_inj (hd : AtomEmbedding fv pv) {a : Semantics.Msg FN PN} (ha : Canon a) :
    ∀ {b : Semantics.Msg FN PN}, Canon b → a.embedF fv pv = b.embedF fv pv → a = b := by
  induction ha with
  | fresh n =>
    intro b hb h
    cases hb with
    | fresh m => simp only [Semantics.Term.embedF] at h; rw [hd.fv_inj _ _ h]
    | pub p => simp only [Semantics.Term.embedF] at h; exact absurd h (hd.fv_pv n p)
    | app g args hg _ =>
      have := congrArg (fun b => b.view? AppF) h
      simp only [view_embedF_app hg] at this; simp [Semantics.Term.embedF, hd.fv_app] at this
    | union L hl _ hu =>
      have := congrArg (fun b => b.view? AppF) h
      simp only [view_embedF_rnest hd hu hl] at this; simp [Semantics.Term.embedF, hd.fv_app] at this
  | pub p =>
    intro b hb h
    cases hb with
    | fresh m => simp only [Semantics.Term.embedF] at h; exact absurd h.symm (hd.fv_pv m p)
    | pub q => simp only [Semantics.Term.embedF] at h; rw [hd.pv_inj _ _ h]
    | app g args hg _ =>
      have := congrArg (fun b => b.view? AppF) h
      simp only [view_embedF_app hg] at this; simp [Semantics.Term.embedF, hd.pv_app] at this
    | union L hl _ hu =>
      have := congrArg (fun b => b.view? AppF) h
      simp only [view_embedF_rnest hd hu hl] at this; simp [Semantics.Term.embedF, hd.pv_app] at this
  | app f args hf _ ih =>
    intro b hb h
    have h' := congrArg (fun b => b.view? AppF) h
    simp only [view_embedF_app hf] at h'
    cases hb with
    | fresh m => simp [Semantics.Term.embedF, hd.fv_app] at h'
    | pub q => simp [Semantics.Term.embedF, hd.pv_app] at h'
    | app g args' hg hargs' =>
      simp only [view_embedF_app hg, Option.some.injEq, AppF.mk.injEq] at h'
      obtain ⟨rfl, hm⟩ := h'
      rw [map_inj_of_mem (fun x hx y hy e => ih x hx hy e) hargs' hm]
    | union L hl _ hu =>
      simp only [view_embedF_rnest hd hu hl, Option.some.injEq, AppF.mk.injEq] at h'
      exact absurd h'.1 hf
  | union L hl _ hu ih =>
    intro b hb h
    have h' := congrArg (fun b => b.view? AppF) h
    simp only [view_embedF_rnest hd hu hl] at h'
    cases hb with
    | fresh m => simp [Semantics.Term.embedF, hd.fv_app] at h'
    | pub q => simp [Semantics.Term.embedF, hd.pv_app] at h'
    | app g args' hg _ =>
      simp only [view_embedF_app hg, Option.some.injEq, AppF.mk.injEq] at h'
      exact absurd h'.1.symm hg
    | union L' hl' hc' hu' =>
      simp only [view_embedF_rnest hd hu' hl', Option.some.injEq, AppF.mk.injEq] at h'
      rw [map_inj_of_mem (fun x hx y hy e => ih x hx hy e) hc' h'.2]

/-! ### Matching canonical messages through `embedF` -/

/-- A substitution of messages as one of values, through `embedF`. -/
def smapF (fv : FN → Bytes) (pv : PN → Bytes) (s : MatchSubst FN PN) : Subst :=
  s.map (fun p => (p.1, p.2.embedF fv pv))

theorem lookup_smapF (s : MatchSubst FN PN) (n : Nat) :
    (smapF fv pv s).lookup n = (s.lookup n).map (Semantics.Term.embedF fv pv) :=
  lookup_map_snd _ s n

mutual
theorem matchEquationTerm_embedF (hd : AtomEmbedding fv pv) : ∀ (p : EquationTerm) (t : Semantics.Msg FN PN) (s : MatchSubst FN PN),
    p.hasUnion = false → Canon t → (∀ q ∈ s, Canon q.2) →
    matchEquationTerm p (t.embedF fv pv) (smapF fv pv s) = (gmatch p t s).map (smapF fv pv)
  | .var n, t, s, _, ht, hs => by
    simp only [matchEquationTerm, gmatch, lookup_smapF]
    cases hl : s.lookup n with
    | none => simp [smapF]
    | some v =>
      have hv : Canon v := hs _ (lookup_mem_gen hl)
      by_cases h : v = t
      · subst h; simp
      · have : v.embedF fv pv ≠ t.embedF fv pv := fun e => h (hv.embedF_inj hd ht e)
        simp [h, this]
  | .app g ps, t, s, hu, ht, hs => by
    have hu' := hu
    simp only [EquationTerm.hasUnion, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hu'
    cases t using Semantics.Msg.cases with
    | pub p => simp [matchEquationTerm, gmatch, Semantics.Term.embedF, hd.pv_app]
    | fresh n => simp [matchEquationTerm, gmatch, Semantics.Term.embedF, hd.fv_app]
    | app f ts =>
      by_cases hf : f = "union"
      · subst hf
        have h1 : "union" ≠ g := fun e => hu'.1 e.symm
        simp only [matchEquationTerm, gmatch, embedF_union, node_view, h1, hu'.1, ↓reduceIte, Option.map_none]
      · simp only [matchEquationTerm, gmatch, embedF_app hf, node_view]
        by_cases h : g = f
        · subst h
          simp [matchEquationTerms_embedF hd ps ts s hu'.2 (ht.app_args rfl hf) hs]
        · have : f ≠ g := fun e => h e.symm
          simp [h, this]
theorem matchEquationTerms_embedF (hd : AtomEmbedding fv pv) :
    ∀ (ps : List EquationTerm) (ts : List (Semantics.Msg FN PN)) (s : MatchSubst FN PN),
    EquationTerm.hasUnionList ps = false → (∀ t ∈ ts, Canon t) → (∀ q ∈ s, Canon q.2) →
    matchEquationTerms ps (ts.map (Semantics.Term.embedF fv pv)) (smapF fv pv s) = (gmatchs ps ts s).map (smapF fv pv)
  | [], [], s, _, _, _ => by simp [matchEquationTerms, gmatchs]
  | p :: ps, t :: ts, s, hu, ht, hs => by
    simp only [EquationTerm.hasUnionList, Bool.or_eq_false_iff] at hu
    simp only [matchEquationTerms, gmatchs, List.map_cons, matchEquationTerm_embedF hd p t s hu.1 (ht t (by simp)) hs]
    cases h1 : gmatch p t s with
    | none => simp
    | some s1 =>
      have hs1 := gmatch_pres canon_appClosed p t s s1 hu.1 h1 (ht t (by simp)) hs
      simp [matchEquationTerms_embedF hd ps ts s1 hu.2 (fun x hx => ht x (by simp [hx])) hs1]
  | [], _ :: _, _, _, _, _ => by simp [matchEquationTerms, gmatchs]
  | _ :: _, [], _, _, _, _ => by simp [matchEquationTerms, gmatchs]
end

mutual
theorem instEquationTerm_embedF : ∀ (s : MatchSubst FN PN) (p : EquationTerm), p.hasUnion = false →
    instEquationTerm (smapF fv pv s) p = (p.inst s.fn).embedF fv pv
  | s, .var n, _ => by
    simp only [instEquationTerm, EquationTerm.inst_var, lookup_smapF, MatchSubst.fn]
    cases s.lookup n <;> simp [bot, Semantics.Term.embedF]
  | s, .app g ps, hu => by
    have hu' := hu
    simp only [EquationTerm.hasUnion, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hu'
    simp only [instEquationTerm, EquationTerm.inst_app, embedF_app hu'.1, instEquationTerms_embedF s ps hu'.2, List.map_map]
    rfl
theorem instEquationTerms_embedF : ∀ (s : MatchSubst FN PN) (ps : List EquationTerm), EquationTerm.hasUnionList ps = false →
    instEquationTerms (smapF fv pv s) ps = ps.map (fun p => (p.inst s.fn).embedF fv pv)
  | s, [], _ => by simp [instEquationTerms]
  | s, p :: ps, hu => by
    simp only [EquationTerm.hasUnionList, Bool.or_eq_false_iff] at hu
    simp [instEquationTerms, instEquationTerm_embedF s p hu.1, instEquationTerms_embedF s ps hu.2]
end

theorem rewrite?_embedF (hd : AtomEmbedding fv pv) {r : Equation}
    (hr : r.lhs.hasUnion = false ∧ r.rhs.hasUnion = false) (f : String)
    {args : List (Semantics.Msg FN PN)} (hargs : ∀ a ∈ args, Canon a) :
    r.rewrite? f (args.map (Semantics.Term.embedF fv pv)) = (r.grewrite? f args).map (Semantics.Term.embedF fv pv) := by
  unfold Equation.rewrite? Equation.grewrite?
  have hl := hr.1
  cases h : r.lhs using EquationTerm.cases with
  | var n => rfl
  | app g ps =>
    rw [h] at hl
    simp only [EquationTerm.hasUnion, Bool.or_eq_false_iff] at hl
    by_cases hg : g = f
    · have := matchEquationTerms_embedF hd ps args [] hl.2 hargs (by simp)
      simp only [smapF, List.map_nil] at this
      simp only [hg, ↓reduceIte, this]
      cases gmatchs ps args [] with
      | none => rfl
      | some s => exact congrArg some (instEquationTerm_embedF s r.rhs hr.2)
    · simp [hg]

variable {sig : Signature}

/-- `app` on the values of canonical messages, for a symbol other than the union. -/
theorem app_embedF (hd : AtomEmbedding fv pv) (hdh : sig.dh = false) (hxor : sig.xor = false)
    (hac : sig.ac = []) (hnu : ∀ r ∈ sig.rules, r.lhs.hasUnion = false ∧ r.rhs.hasUnion = false)
    {f : String} (hf : f ≠ "union") {args : List (Semantics.Msg FN PN)} (hargs : ∀ a ∈ args, Canon a) :
    app sig f (args.map (Semantics.Term.embedF fv pv)) = (rootNf sig.rules f args).embedF fv pv := by
  unfold app rootNf
  simp only [hf, hdh, hxor, decide_false, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  rw [findSome?_congr_map (fun r hr => rewrite?_embedF hd (hnu r hr) f hargs)]
  cases sig.rules.findSome? (fun r => r.grewrite? f args) with
  | some t => rfl
  | none => simp [hac, embedF_app hf]

theorem val_union (hms : sig.multiset = true) (args : List (Semantics.Msg FN PN)) :
    (Semantics.Term.app "union" args).val sig fv pv = mkUnion (args.map (Semantics.Term.val sig fv pv)) := by
  simp [Semantics.Term.val, app, hms]

/-! ### Every message has a canonical normal form -/

/-- The rule set of the theorem's hypotheses: subterm-convergent equations without unions. -/
structure MSRules (R : List Equation) : Prop where
  sc : ∀ r ∈ R, r.subtermConvergent R = true
  nu : ∀ r ∈ R, r.lhs.hasUnion = false ∧ r.rhs.hasUnion = false

theorem MSRules.lhsNotUnion {R : List Equation} (h : MSRules R) : LhsNotUnion R := by
  intro r hr
  obtain ⟨g, ps, hl⟩ := (Equation.subtermConvergent_spec (h.sc r hr)).1
  have := (h.nu r hr).1
  rw [hl] at this
  exact ⟨g, ps, hl, (EquationTerm.hasUnion_app this).1⟩

theorem unionAC_sub (R : List Equation) : ∀ r ∈ unionAC, r ∈ R ++ unionAC :=
  fun _ h => List.mem_append_right _ h

/-- **Every message's value is the value of a canonical normal form** (`embedF`), and a binary
    message equals that normal form modulo the equations. -/
theorem exists_canon (hd : AtomEmbedding fv pv) (hms : sig.multiset = true) (hdh : sig.dh = false)
    (hxor : sig.xor = false) (hac : sig.ac = []) (hR : MSRules sig.rules) :
    ∀ t : Semantics.Msg FN PN, ∃ m, Canon m ∧ Irreducible sig.rules m ∧ t.val sig fv pv = m.embedF fv pv ∧
      (t.Binary → m.Binary ∧ EqE (sig.rules ++ unionAC) t m) := by
  have hl := hR.lhsNotUnion
  intro t
  induction t using Semantics.Msg.ind with
  | hpub p =>
    exact ⟨.pub p, .pub p, irreducible_atom hl.app (by simp), by simp [Semantics.Term.val, Semantics.Term.embedF],
      fun _ => ⟨.pub p, .refl _⟩⟩
  | hfresh n =>
    exact ⟨.fresh n, .fresh n, irreducible_atom hl.app (by simp), by simp [Semantics.Term.val, Semantics.Term.embedF],
      fun _ => ⟨.fresh n, .refl _⟩⟩
  | happ f args ih =>
    classical
    let g : Semantics.Msg FN PN → Semantics.Msg FN PN := fun a => if h : a ∈ args then Classical.choose (ih a h) else a
    have hg : ∀ a ∈ args, Canon (g a) ∧ Irreducible sig.rules (g a) ∧ a.val sig fv pv = (g a).embedF fv pv ∧
        (a.Binary → (g a).Binary ∧ EqE (sig.rules ++ unionAC) a (g a)) := by
      intro a ha
      simp only [g, ha, dite_true]
      exact Classical.choose_spec (ih a ha)
    have hcanon : ∀ m ∈ args.map g, Canon m := by
      intro m hm; obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hm; exact (hg a ha).1
    have hirr : ∀ m ∈ args.map g, Irreducible sig.rules m := by
      intro m hm; obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hm; exact (hg a ha).2.1
    have hval : (Semantics.Term.app f args).val sig fv pv = app sig f ((args.map g).map (Semantics.Term.embedF fv pv)) := by
      simp only [Semantics.Term.val, List.map_map]
      congr 1
      exact List.map_congr_left (fun a ha => (hg a ha).2.2.1)
    by_cases hf : f = "union"
    · subst hf
      have hmk : app sig "union" ((args.map g).map (Semantics.Term.embedF fv pv)) =
          mkUnion ((args.map g).map (Semantics.Term.embedF fv pv)) := by simp [app, hms]
      -- the elements of the arguments, sorted by their values
      let F := (args.map g).flatMap rnestElems
      have hF : ((args.map g).map (Semantics.Term.embedF fv pv)).flatMap unionArgs = F.map (Semantics.Term.embedF fv pv) := by
        rw [List.flatMap_map, List.map_flatMap]
        exact flatMap_congr' (fun m hm => (hcanon m hm).unionArgs_embedF hd)
      have hFel : ∀ x ∈ F, Canon x ∧ x.isUnion = false ∧ ∃ m ∈ args.map g, Sub x m := by
        intro x hx
        obtain ⟨m, hm, hxm⟩ := List.mem_flatMap.1 hx
        obtain ⟨h1, h2, -⟩ := (hcanon m hm).rnestElems_spec
        exact ⟨h1 x hxm, h2 x hxm, m, hm, sub_of_mem_rnestElems hxm⟩
      let L := F.mergeSort (fun a b => ule (a.embedF fv pv) (b.embedF fv pv))
      have hLperm : L.Perm F := List.mergeSort_perm F _
      have hL : (F.map (Semantics.Term.embedF fv pv)).mergeSort ule = L.map (Semantics.Term.embedF fv pv) :=
        (List.map_mergeSort (f := Semantics.Term.embedF fv pv) (l := F) (s := ule) (fun _ _ _ _ => rfl)).symm
      have hLel : ∀ x ∈ L, Canon x ∧ x.isUnion = false ∧ ∃ m ∈ args.map g, Sub x m :=
        fun x hx => hFel x (hLperm.subset hx)
      have hvalL : mkUnion ((args.map g).map (Semantics.Term.embedF fv pv)) = (rnest L).embedF fv pv := by
        unfold mkUnion
        rw [hF]
        change (match (F.map (Semantics.Term.embedF fv pv)).mergeSort ule with
          | [x] => x | xs => node "union" xs) = _
        rw [hL]
        match L, hLel with
        | [], _ => simp [rnest, embedF_union]
        | [x], _ => rfl
        | x :: y :: r, hLel' =>
          rw [embedF_rnest hd (fun z hz => (hLel' z hz).2.1) (by simp)]
          rfl
      refine ⟨rnest L, ?_, ?_, hval.trans (hmk.trans hvalL), ?_⟩
      · by_cases hlen : L.length = 1
        · obtain ⟨x, hx⟩ := List.length_eq_one_iff.1 hlen
          have := (hLel x (by simp [hx])).1
          rw [hx]; exact this
        · exact .union L hlen (fun x hx => (hLel x hx).1) (fun x hx => (hLel x hx).2.1)
      · refine irreducible_rnest hl (fun x hx => ?_)
        obtain ⟨-, -, m, hm, hs⟩ := hLel x hx
        exact (hirr m hm).sub hs
      · intro hb
        cases hb with
        | app _ _ hlen hargs =>
          have h2 := hlen rfl
          obtain ⟨a, b, hab⟩ : ∃ a b, args = [a, b] := by
            match args, h2 with
            | [a, b], _ => exact ⟨a, b, rfl⟩
          have ha' : a ∈ args := by simp [hab]
          have hb' : b ∈ args := by simp [hab]
          · have ha := (hg a ha').2.2.2 (hargs a ha')
            have hb := (hg b hb').2.2.2 (hargs b hb')
            have hFab : F = rnestElems (g a) ++ rnestElems (g b) := by simp [F, hab]
            refine ⟨binary_rnest ?_ ?_, ?_⟩
            · intro he
              have := congrArg List.length he
              rw [List.length_mergeSort, hFab, List.length_append] at this
              have := ha.1.rnestElems_ne_nil
              simp_all
            · intro x hx
              obtain ⟨-, -, m, hm, hs⟩ := hLel x hx
              simp only [hab, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hm
              rcases hm with rfl | rfl
              · exact ha.1.sub hs
              · exact hb.1.sub hs
            · have hE := unionAC_sub sig.rules
              have e1 : EqE (sig.rules ++ unionAC) (.app "union" [a, b]) (.app "union" [g a, g b]) :=
                EqE.union2 ha.2 hb.2
              rw [← (hg a ha').1.rnestElems_spec.2.2, ← (hg b hb').1.rnestElems_spec.2.2] at e1
              rw [hab]
              refine e1.trans ((EqE.rnest_append hE ha.1.rnestElems_ne_nil hb.1.rnestElems_ne_nil).trans ?_)
              rw [← hFab]
              exact EqE.rnest_perm hE hLperm.symm
    · have happ := app_embedF hd hdh hxor hac hR.nu hf hcanon
      have hnf : nf sig.rules (.app f (args.map g)) = rootNf sig.rules f (args.map g) := by
        rw [nf_app]
        congr 1
        conv => rhs; rw [← List.map_id (args.map g)]
        exact List.map_congr_left (fun m hm => nf_self_of_irreducible (hirr m hm))
      refine ⟨nf sig.rules (.app f (args.map g)), ?_, nf_irreducible hR.sc _, ?_, ?_⟩
      · rw [hnf]; exact rootNf_pres canon_appClosed Canon.bot hR.nu hf hcanon
      · rw [hval, happ, hnf]
      · intro hb
        have hargsb := binary_appClosed.args f args hf hb
        refine ⟨?_, ?_⟩
        · rw [hnf]
          refine rootNf_pres binary_appClosed Semantics.Term.Binary.bot hR.nu hf ?_
          intro m hm
          obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hm
          exact ((hg a ha).2.2.2 (hargsb a ha)).1
        · have h1 := EqE.congr_args (E := sig.rules ++ unionAC) f g [] args
            (fun a ha => ((hg a ha).2.2.2 (hargsb a ha)).2)
          simp only [List.nil_append] at h1
          exact h1.trans ((EqE.of_steps (nf_steps sig.rules _)).mono (fun _ h => List.mem_append_left _ h))

/-! ### Each equation holds of the values -/

/-- The elements of a union value are not unions. -/
def FlatV (b : Bytes) : Prop := ∀ y ∈ unionArgs b, unionArgs y = [y]

/-- The elements of a union of values whose elements are not unions. -/
theorem unionArgs_mkUnion_perm {l : List Bytes} (h : ∀ v ∈ l, FlatV v) :
    (unionArgs (mkUnion l)).Perm (l.flatMap unionArgs) := by
  have hflat : ∀ y ∈ l.flatMap unionArgs, unionArgs y = [y] := by
    intro y hy
    obtain ⟨v, hv, hy⟩ := List.mem_flatMap.1 hy
    exact h v hv y hy
  unfold mkUnion
  have hp := List.mergeSort_perm (l.flatMap unionArgs) (fun a b => compare a b != .gt)
  generalize (l.flatMap unionArgs).mergeSort (fun a b => compare a b != .gt) = sorted at hp ⊢
  match sorted, hp with
  | [x], hp =>
    have hx : x ∈ l.flatMap unionArgs := hp.subset (by simp)
    show (unionArgs x).Perm _
    rw [hflat x hx]
    exact hp
  | [], hp => rw [unionArgs_union]; exact hp
  | x :: y :: r, hp => rw [unionArgs_union]; exact hp

theorem mkUnion_assoc {a b c : Bytes} (ha : FlatV a) (hb : FlatV b) (hc : FlatV c) :
    mkUnion [a, mkUnion [b, c]] = mkUnion [mkUnion [a, b], c] := by
  apply mkUnion_eq_of_flat_perm
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
  have h1 := unionArgs_mkUnion_perm (l := [b, c]) (by simp [hb, hc])
  have h2 := unionArgs_mkUnion_perm (l := [a, b]) (by simp [ha, hb])
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil] at h1 h2
  refine (h1.append_left (unionArgs a)).trans ?_
  rw [← List.append_assoc]
  exact h2.symm.append_right (unionArgs c)

variable {sig : Signature}

/-- The values of messages are flat. -/
theorem val_flat (hd : AtomEmbedding fv pv) (hms : sig.multiset = true) (hdh : sig.dh = false)
    (hxor : sig.xor = false) (hac : sig.ac = []) (hR : MSRules sig.rules) (t : Semantics.Msg FN PN) :
    FlatV (t.val sig fv pv) := by
  obtain ⟨m, hm, -, hv, -⟩ := exists_canon hd hms hdh hxor hac hR t
  rw [hv, FlatV, hm.unionArgs_embedF hd]
  intro y hy
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
  exact unionArgs_embedF_of_not_union hd (hm.rnestElems_spec.2.1 x hx)

/-- **Each instance of a user equation has equal values on both sides**: both are the value of
    the normal form (`nf`) of the instance with canonical messages, and these are equal by
    confluence. -/
theorem val_rule (hd : AtomEmbedding fv pv) (hms : sig.multiset = true) (hdh : sig.dh = false)
    (hxor : sig.xor = false) (hac : sig.ac = []) (hR : MSRules sig.rules)
    (hc : Confluent FN PN sig.rules) {r : Equation} (hr : r ∈ sig.rules) (θ : Nat → Semantics.Msg FN PN) :
    (r.lhs.inst θ).val sig fv pv = (r.rhs.inst θ).val sig fv pv := by
  classical
  have hex := fun n => exists_canon hd hms hdh hxor hac hR (θ n)
  let m : Nat → Semantics.Msg FN PN := fun n => Classical.choose (hex n)
  have hm : ∀ n, Canon (m n) ∧ Irreducible sig.rules (m n) ∧ (θ n).val sig fv pv = (m n).embedF fv pv :=
    fun n => let h := Classical.choose_spec (hex n); ⟨h.1, h.2.1, h.2.2.1⟩
  have key : ∀ p : EquationTerm, p.hasUnion = false →
      (p.inst θ).val sig fv pv = (nf sig.rules (p.inst m)).embedF fv pv ∧ Canon (nf sig.rules (p.inst m)) := by
    intro p
    induction p using EquationTerm.ind with
    | hvar n =>
      intro _
      simp only [EquationTerm.inst_var]
      rw [nf_self_of_irreducible (hm n).2.1]
      exact ⟨(hm n).2.2, (hm n).1⟩
    | happ g ps ih =>
      intro hu
      obtain ⟨hg, hps⟩ := EquationTerm.hasUnion_app hu
      have hcan : ∀ a ∈ ps.map (fun p => nf sig.rules (p.inst m)), Canon a := by
        intro a ha
        obtain ⟨p, hp, rfl⟩ := List.mem_map.1 ha
        exact (ih p hp (hps p hp)).2
      rw [EquationTerm.inst_app, EquationTerm.inst_app, nf_app, List.map_map]
      refine ⟨?_, rootNf_pres canon_appClosed Canon.bot hR.nu hg hcan⟩
      simp only [Semantics.Term.val, List.map_map]
      have hv : ps.map ((fun a => a.val sig fv pv) ∘ fun p => p.inst θ) =
          (ps.map (fun p => nf sig.rules (p.inst m))).map (Semantics.Term.embedF fv pv) := by
        rw [List.map_map]
        exact List.map_congr_left (fun p hp => (ih p hp (hps p hp)).1)
      rw [hv, app_embedF hd hdh hxor hac hR.nu hg hcan]
      rfl
  rw [(key r.lhs (hR.nu r hr).1).1, (key r.rhs (hR.nu r hr).2).1,
    (eqE_iff_nf hR.sc hc).1 (.step (.root hr m))]

/-- **The values respect the equations** (all messages, not only binary ones). -/
theorem val_respects (hd : AtomEmbedding fv pv) (hms : sig.multiset = true) (hdh : sig.dh = false)
    (hxor : sig.xor = false) (hac : sig.ac = []) (hR : MSRules sig.rules)
    (hc : Confluent FN PN sig.rules) {t u : Semantics.Msg FN PN} (h : EqE (sig.rules ++ unionAC) t u) :
    t.val sig fv pv = u.val sig fv pv := by
  induction h with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | step hs =>
    induction hs with
    | arg f pre post _ ih => simp only [Semantics.Term.val, List.map_append, List.map_cons, ih]
    | root hr θ =>
      rcases List.mem_append.1 hr with hr | hr
      · exact val_rule hd hms hdh hxor hac hR hc hr θ
      · have hfl := val_flat hd hms hdh hxor hac hR
        simp only [unionAC, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl
        · simp only [EquationTerm.inst_var, EquationTerm.inst_app, List.map_cons, List.map_nil, val_union hms]
          exact mkUnion_assoc (hfl _) (hfl _) (hfl _)
        · simp only [EquationTerm.inst_var, EquationTerm.inst_app, List.map_cons, List.map_nil, val_union hms]
          exact mkUnion_comm _ _

/-! ### The theorem -/

theorem Semantics.Signature.msRules {sig : Signature} (hsc : sig.subtermConvergent = true)
    (hnu : sig.unionFree = true) : MSRules sig.rules where
  sc := by simpa [Signature.subtermConvergent] using hsc
  nu := Signature.unionFree_spec hnu

/-- **The normaliser decides the equational theory of the multiset union.** For subterm-convergent,
    confluent equations that do not mention `union`, two messages whose unions have two arguments
    have the same value iff they are equal modulo the equations and associativity and
    commutativity of `union`. -/
theorem val_eq_iff_eqE_ms (hd : AtomEmbedding fv pv) (hms : sig.multiset = true) (hdh : sig.dh = false)
    (hxor : sig.xor = false) (hac : sig.ac = []) (hsc : sig.subtermConvergent = true)
    (hnu : sig.unionFree = true) (hc : Confluent FN PN sig.rules) {t u : Semantics.Msg FN PN}
    (ht : t.Binary) (hu : u.Binary) :
    t.val sig fv pv = u.val sig fv pv ↔ EqE (sig.rules ++ unionAC) t u := by
  have hR := Signature.msRules hsc hnu
  constructor
  · intro h
    obtain ⟨mt, hmt, -, hvt, hbt⟩ := exists_canon hd hms hdh hxor hac hR t
    obtain ⟨mu, hmu, -, hvu, hbu⟩ := exists_canon hd hms hdh hxor hac hR u
    have he : mt = mu := hmt.embedF_inj hd hmu (hvt.symm.trans (h.trans hvu))
    subst he
    exact (hbt ht).2.trans (hbu hu).2.symm
  · exact val_respects hd hms hdh hxor hac hR hc

/-- The same with the equations of the signature (`Signature.msEquations`). -/
theorem val_eq_iff_msEquations (hd : AtomEmbedding fv pv) (hms : sig.multiset = true)
    (hdh : sig.dh = false) (hxor : sig.xor = false) (hac : sig.ac = []) (hsc : sig.subtermConvergent = true)
    (hnu : sig.unionFree = true) (hc : Confluent FN PN sig.rules) {t u : Semantics.Msg FN PN}
    (ht : t.Binary) (hu : u.Binary) :
    t.val sig fv pv = u.val sig fv pv ↔ EqE sig.msEquations t u := by
  simp only [Signature.msEquations, hms, ↓reduceIte]
  exact val_eq_iff_eqE_ms hd hms hdh hxor hac hsc hnu hc ht hu

end Values

/-! ## Messages built from the signature are binary -/

/-- Every declared `union` has two arguments (as the builtin's; decidable, e.g. by `decide`). -/
def Semantics.Signature.unionBinary (sig : Signature) : Bool :=
  sig.funs.all fun s => s.name != "union" || s.arity == 2

theorem Semantics.Signature.unionBinary_spec {sig : Signature} (h : sig.unionBinary = true) (n : Nat)
    (hs : sig.hasSym "union" n = true) : n = 2 := by
  simp only [Signature.hasSym, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hs
  obtain ⟨s, hs, hname, harity⟩ := hs
  have := List.all_eq_true.1 h s hs
  simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at this
  rcases this with h1 | h1
  · exact absurd hname h1
  · omega

/-- A message built from a signature whose `union` is binary is binary. -/
theorem Semantics.Msg.Built.binary {sig : Signature} (h2 : sig.unionBinary = true)
    {t : Semantics.Msg FN PN} (h : Semantics.Msg.Built sig t) : t.Binary := by
  induction h with
  | fresh n => exact .fresh n
  | pub p => exact .pub p
  | app f args hs _ ih =>
    exact .app f args (fun hf => by subst hf; exact Signature.unionBinary_spec h2 _ hs) ih
  | nat t _ hn =>
    -- a number has no union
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

/-- **The normaliser decides the equational theory of the multiset union** (for `GTerm`, the terms
    of the replay and of `normtest`). -/
theorem eval_eq_iff_eqE_ms (hd : AtomsDisjoint) {sig : Signature} (hms : sig.multiset = true)
    (hdh : sig.dh = false) (hxor : sig.xor = false) (hac : sig.ac = []) (hsc : sig.subtermConvergent = true)
    (hnu : sig.unionFree = true) (hc : Confluent Nat String sig.rules) {t u : GTerm}
    (ht : t.Binary) (hu : u.Binary) :
    t.eval sig = u.eval sig ↔ EqE (sig.rules ++ unionAC) t u := by
  rw [GTerm.eval_eq_val, GTerm.eval_eq_val]
  exact val_eq_iff_eqE_ms hd.embedding hms hdh hxor hac hsc hnu hc ht hu

end GTermValues

/-! ## Example: the hypotheses on the signature are decided per theory

  For a theory with the builtins `multiset`, `symmetric-encryption` and `hashing`, the new
  hypotheses on the signature hold by `decide`. (`Signature.subtermConvergent` does not reduce
  by `decide`, since `Semantics.Term.vars` is defined by well-founded recursion; it and the confluence of the
  equations are the hypotheses of `val_eq_iff_eqE` too, design document §15.8.) -/

section Example

/-- The signature of `builtins: multiset, symmetric-encryption, hashing`. -/
private def exampleSig : Signature :=
  Signature.multisets.merge (Signature.pairing.merge (Signature.symmetricEncryption.merge Signature.hashing))

example : exampleSig.multiset = true ∧ exampleSig.dh = false ∧ exampleSig.xor = false ∧
    exampleSig.ac = [] ∧ exampleSig.unionFree = true ∧ exampleSig.unionBinary = true := by
  decide

end Example

end Tamarin
