/-
  Monotone positions of injective facts (the positions that Tamarin's
  `simpleInjectiveFactInstances` finds increasing or decreasing, and cases (2) to (5) of
  `simpInjectiveFactEqMon`).

  A position `pos` of an injective fact `F` (`injTag`) is *increasing* if every rule that
  concludes `F(t, …, c, …)` and does not create the instance has a premise `F(t, …, p, …)`
  with `p` a proper subterm of `c` (`properSub`), or with `p` the term `c` if the position is
  not asked to be strict; *decreasing* with `p` and `c` exchanged (`injMono`, checked on the
  rules). A proper subterm grows strictly in size after substitution. Canonicalizing a
  binary AC or commutative application preserves size, even when regrouping makes the
  original subterm disappear from the canonical syntax tree.

  Along the thread of `F(n, …)` (`Cert/Injective.lean`) the message at `pos` then grows:
  for conclusions `F(n, a)` and `F(n, b)` of an earlier and a later node, `a[pos]` and
  `b[pos]` are related (`mono_conc`), and two premises `F(n, …)` are consumed in the order of
  their sources (`mono_prem`). `injMonoStep`, for premises `F(t, …, s, …)` of node `i` and
  `F(t, …, u, …)` of node `j`:
  * `eqNode` (strict position, `s` and `u` equal modulo the axioms): `#i = #j`;
  * `less` (`s` a proper subterm of `u`; for a decreasing position `u` of `s`): `#i < #j`;
  * `greater`: the terms differ and the system rules out growth in this direction,
    so `#j < #i`. This includes negative comparisons with a common counter offset.
  `injNeqStep`, for such premises of nodes that are ordered (either way) at a strictly monotone
  position, adds `¬(s = u)` (case (4)): the messages differ, and as normal forms they differ
  modulo the equations too.

  Not covered, where Tamarin does more: a position is taken as a whole (Tamarin compares the
  leaves of its right-nested pairs). Rule restrictions do not establish monotonicity here.
-/
import TamarinCertCore.Injective
import TamarinCertCore.Counter

namespace Tamarin.Cert

open Tamarin.Semantics

set_option linter.unusedSimpArgs false

variable {FN PN : Type} [PubConst PN] {ND : NDSpec}

mutual
/-- `s` is a proper subterm of the term, as it is written, below irreducible symbols. -/
def properSub (sig : Signature) (s : TheoryTerm) : TheoryTerm → Bool
  | .app f args => !isReducible sig f && properSubList sig s args
  | _ => false
/-- `s` is one of the terms, or a proper subterm of one. -/
def properSubList (sig : Signature) (s : TheoryTerm) : List TheoryTerm → Bool
  | [] => false
  | t :: ts => s == t || properSub sig s t || properSubList sig s ts
end

theorem properSubList_mem {sig : Signature} {s : TheoryTerm} :
    ∀ {l : List TheoryTerm}, properSubList sig s l = true →
      ∃ t ∈ l, s = t ∨ properSub sig s t = true
  | [], h => by simp [properSubList] at h
  | t :: ts, h => by
    simp only [properSubList, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with (h | h) | h
    · exact ⟨t, List.mem_cons_self, .inl h⟩
    · exact ⟨t, List.mem_cons_self, .inr h⟩
    · obtain ⟨t', ht', h'⟩ := properSubList_mem h
      exact ⟨t', List.mem_cons_of_mem _ ht', h'⟩

/-- **The syntactic relation holds of the canonical representatives of the instances.** -/
theorem properSub_inst (sig : Signature) (ρ : Semantics.GSubst FN PN) (s : TheoryTerm) :
    ∀ t : TheoryTerm, properSub sig s t = true →
      Smaller sig (cn (sigSyms sig) (s.inst ρ)) (cn (sigSyms sig) (t.inst ρ)) := by
  intro t ht
  have sub : SubSynt (s.inst ρ) (t.inst ρ) := by
    induction t using Term.ind' with
    | hvar | hconst => contradiction
    | happ f args ih =>
      simp only [properSub, Bool.and_eq_true] at ht
      obtain ⟨x,hx,h⟩ := properSubList_mem ht.2
      have step : SubSynt (x.inst ρ) ((Term.app f args).inst ρ) := by
        rw [Term.inst_app]
        exact .arg (List.mem_map_of_mem hx)
      rcases h with rfl | h
      · exact step
      · exact .trans (ih x hx h) step
  exact ⟨_,_,eqE_cn (sigAxioms sig) _, eqE_cn (sigAxioms sig) _, sub⟩

def deniesGrowth (T : Theory) (Γ : System) (s t : TheoryTerm) : Bool :=
  (normalTerm T Γ s && normalTerm T Γ t && excludesPart T Γ s t) ||
    Counter.proves T Γ .ge s t

theorem deniesGrowth_sound {T : Theory} {Γ : System} {dg : DGraph FN PN} {θ : Valuation FN PN}
    {s t : TheoryTerm} (hM : Model ND T Γ dg θ) (hfr : EqFacts FN PN T.sig)
    (h : deniesGrowth T Γ s t) :
    ¬ Smaller T.sig (cn (sigSyms T.sig) (s.inst θ.msg)) (cn (sigSyms T.sig) (t.inst θ.msg)) := by
  simp only [deniesGrowth, Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with ⟨⟨hs,ht⟩,hex⟩ | h
  · exact fun hg => excludesPart_sound hM hfr hex (hg.subterm hM hfr hs ht)
  exact Counter.proves_sound hM hfr h

def deniesDirection (T : Theory) (Γ : System) (dec : Bool) (s u : TheoryTerm) : Bool :=
  if dec then deniesGrowth T Γ u s else deniesGrowth T Γ s u

/-- A positive comparison of normal forms is also valid for their
canonical representatives on the fact thread. -/
def grows (T : Theory) (Γ : System) (s t : TheoryTerm) : Bool :=
  properSub T.sig s t ||
    (knownSubterm T Γ s t && normalTerm T Γ s && normalTerm T Γ t) ||
    Counter.proves T Γ .lt s t

theorem grows_sound {T : Theory} {Γ : System} {dg : DGraph FN PN} {θ : Valuation FN PN}
    {s t : TheoryTerm} (hM : Model ND T Γ dg θ) (hfr : EqFacts FN PN T.sig)
    (h : grows T Γ s t) :
    Smaller T.sig (cn (sigSyms T.sig) (s.inst θ.msg)) (cn (sigSyms T.sig) (t.inst θ.msg)) := by
  simp only [grows, Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with (h | ⟨⟨hc,hs⟩,ht⟩) | h
  · exact properSub_inst T.sig θ.msg s t h
  · exact Smaller.of_known hM hfr hc hs ht
  exact Counter.proves_sound hM hfr h

/-- The relation of a premise's term `p` and the conclusion's term `c` at a monotone
    position: `p` is a proper subterm of `c` (`dec`: `c` of `p`), or, if the position is not
    strict, the same term. -/
def monoRel (sig : Signature) (strict dec : Bool) : Option TheoryTerm → Option TheoryTerm → Bool
  | some p, some c => (!strict && p == c) || (if dec then properSub sig c p else properSub sig p c)
  | _, _ => false

/-- `s` is a proper subterm of `u`; for a decreasing position, `u` of `s`. -/
def subDir (T : Theory) (Γ : System) (dec : Bool) (s u : TheoryTerm) : Bool :=
  if dec then grows T Γ u s else grows T Γ s u

/-- A name or a nullary application has no strict subterms modulo AC. -/
def leafTerm : TheoryTerm → Bool
  | .pub _ | .app _ [] => true
  | .var x => x.sort == .pub || x.sort == .fresh
  | _ => false

/-- `u` is not below `s` at the position (for a decreasing position `s` not below `u`): it is
    `s`, a proper subterm of `s`, or a leaf (`leafTerm`). -/
def notBelow (sig : Signature) (dec : Bool) (s u : TheoryTerm) : Bool :=
  if dec then s == u || properSub sig s u || leafTerm s
  else u == s || properSub sig u s || leafTerm u

/-- **No message is a proper subterm of a leaf**, under a valuation that respects
    sorts. -/
theorem not_smaller_leaf {sig : Signature} {θ : Semantics.GSubst FN PN} (hθ : θ.RespectsSorts sig)
    {t : TheoryTerm} (ht : leafTerm t = true) (m : Msg FN PN) :
    ¬ Smaller sig m (cn (sigSyms sig) (t.inst θ)) := by
  rintro ⟨x,y,_,hy,hxy⟩
  have he := hy.trans (eqE_cn (sigAxioms sig) _).symm
  have root : ∀ {a b : Msg FN PN}, SubSynt a b → ∃ f as, b = .app f as ∧ as ≠ [] := by
    intro a b h
    induction h with
    | arg mem => exact ⟨_,_,rfl, List.ne_nil_of_mem mem⟩
    | trans _ _ _ ih => exact ih
  obtain ⟨f,as,rfl,hne⟩ := root hxy
  cases t with
  | pub c =>
    rw [Semantics.Term.inst_pub] at he
    cases eqE_pub (sigAxioms sig) he.symm
  | var x =>
    have hx := hθ x
    simp only [leafTerm, Bool.or_eq_true, beq_iff_eq] at ht
    rw [Semantics.Term.inst_var] at he
    rcases ht with ht | ht
    · rw [ht] at hx
      obtain ⟨p, hp⟩ := hx
      rw [hp] at he
      cases eqE_pub (sigAxioms sig) he.symm
    · rw [ht] at hx
      obtain ⟨n, hn⟩ := hx
      rw [hn] at he
      cases eqE_fresh (sigAxioms sig) he.symm
  | fresh n => exact n.elim
  | app f args =>
    cases args with
    | cons => contradiction
    | nil =>
      rw [Term.inst_app, List.map_nil] at he
      obtain ⟨bs,eq,hb⟩ := eqE_app_shape (sigAxioms sig) he
      cases eq; exact hne (List.length_eq_zero_iff.mp hb)

/-- **`notBelow` excludes the relation of the messages at the position** in the order of the
    thread (`s` before `u`), for a valuation that respects sorts. -/
theorem notBelow_not {sig : Signature} {θ : Semantics.GSubst FN PN} (hθ : θ.RespectsSorts sig)
    {dec : Bool} {s u : TheoryTerm} (h : notBelow sig dec s u = true) :
    ¬ (if dec then Smaller sig (cn (sigSyms sig) (u.inst θ)) (cn (sigSyms sig) (s.inst θ))
      else Smaller sig (cn (sigSyms sig) (s.inst θ)) (cn (sigSyms sig) (u.inst θ))) := by
  cases dec with
  | false =>
    simp only [notBelow, Bool.false_eq_true, ite_false, Bool.or_eq_true, beq_iff_eq] at h ⊢
    intro hf
    rcases h with (rfl | h) | h
    · exact hf.irrefl
    · exact (hf.trans (properSub_inst sig θ u s h)).irrefl
    · exact not_smaller_leaf hθ h _ hf
  | true =>
    simp only [notBelow, ite_true, Bool.or_eq_true, beq_iff_eq] at h ⊢
    intro hf
    rcases h with (rfl | h) | h
    · exact hf.irrefl
    · exact (hf.trans (properSub_inst sig θ s u h)).irrefl
    · exact not_smaller_leaf hθ h _ hf

/-- The relation of the messages at a monotone position, of an earlier fact `x` and a later
    one `y` of a thread. -/
def MonoR (sig : Signature) (strict dec : Bool) (x y : Option (Msg FN PN)) : Prop :=
  ∃ a b, x = some a ∧ y = some b ∧
    ((strict = false ∧ a = b) ∨ (dec = false ∧ Smaller sig a b) ∨ (dec = true ∧ Smaller sig b a))

omit [PubConst PN] in
theorem MonoR.trans {sig : Signature} {strict dec : Bool} {x y z : Option (Msg FN PN)}
    (h1 : MonoR sig strict dec x y) (h2 : MonoR sig strict dec y z) : MonoR sig strict dec x z := by
  obtain ⟨a, b, rfl, rfl, h1⟩ := h1
  obtain ⟨b', c, hb, rfl, h2⟩ := h2
  cases hb
  refine ⟨a, c, rfl, rfl, ?_⟩
  rcases h1 with ⟨hs, rfl⟩ | ⟨hd, h1⟩ | ⟨hd, h1⟩
  · exact h2
  · rcases h2 with ⟨hs, rfl⟩ | ⟨_, h2⟩ | ⟨hd', _⟩
    · exact .inr (.inl ⟨hd, h1⟩)
    · exact .inr (.inl ⟨hd, h1.trans h2⟩)
    · rw [hd] at hd'; cases hd'
  · rcases h2 with ⟨hs, rfl⟩ | ⟨hd', _⟩ | ⟨_, h2⟩
    · exact .inr (.inr ⟨hd, h1⟩)
    · rw [hd] at hd'; cases hd'
    · exact .inr (.inr ⟨hd, h2.trans h1⟩)

omit [PubConst PN] in
/-- Under a strict relation the two messages are different. -/
theorem MonoR.ne {sig : Signature} {dec : Bool} {a b : Msg FN PN}
    (h : MonoR sig true dec (some a) (some b)) : a ≠ b := by
  obtain ⟨a', b', ha, hb, h⟩ := h
  cases ha; cases hb
  rintro rfl
  rcases h with ⟨hs, _⟩ | ⟨_, h⟩ | ⟨_, h⟩
  · cases hs
  · exact h.irrefl
  · exact h.irrefl

theorem monoRel_inst (sig : Signature) (ρ : Semantics.GSubst FN PN) {strict dec : Bool}
    {p c : Option TheoryTerm} (h : monoRel sig strict dec p c = true) :
    MonoR sig strict dec (p.map (fun t => cn (sigSyms sig) (t.inst ρ)))
      (c.map (fun t => cn (sigSyms sig) (t.inst ρ))) := by
  unfold monoRel at h
  split at h
  · rename_i p c
    refine ⟨_, _, rfl, rfl, ?_⟩
    simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at h
    rcases h with ⟨hs, rfl⟩ | h
    · exact .inl ⟨hs, rfl⟩
    · cases dec with
      | false => exact .inr (.inl ⟨rfl, properSub_inst sig ρ p c (by simpa using h)⟩)
      | true => exact .inr (.inr ⟨rfl, properSub_inst sig ρ c p (by simpa using h)⟩)
  · cases h

/-- The rule has a premise `F(t, …)` with the first term of the conclusion `c`, whose term
    at `pos` is in the relation `monoRel` with the conclusion's. -/
def copiesMono (sig : Signature) (F : String) (ar pos : Nat) (strict dec : Bool) (r : NRule)
    (c : Semantics.Fact TheoryTerm) : Bool :=
  r.rule.premises.any (fun p =>
    isTag F ar p && p.args[0]? == c.args[0]? && monoRel sig strict dec (p.args[pos]?) (c.args[pos]?))

/-- **The injective fact `F` with `ar` arguments is monotone at position `pos`**: increasing,
    or decreasing (`dec`), strictly or not. `F` is injective (`injTag`), and in every rule
    each conclusion `F(t, …)` has a premise `F(t, …)` with the term at `pos` a proper subterm
    of the conclusion's (decreasing: the conclusion's of the premise's; not strict: or the
    same term), or the rule takes `Fr(t)`. -/
def injMono (T : Theory) (rs : List NRule) (fo : Bool) (F : String) (ar pos : Nat)
    (strict dec : Bool) : Bool :=
  injTag rs fo F ar &&
  rs.all (fun r =>
    (r.rule.conclusions.filter (isTag F ar)).all (fun c =>
      copiesMono T.sig F ar pos strict dec r c || creates r c))

/-- **Where a conclusion `F(a)` of a node comes from**, at a monotone position: the node has
    a premise `F(a')` with the same first message and a related message at `pos`, or it takes
    `Fr` of the first message. -/
theorem mono_origin {T : Theory} {dg : DGraph FN PN} (hdg : dg.IsDGMod ND T) {F : String}
    {ar pos : Nat} {strict dec : Bool} (hi : injMono T (dgRules ND T) (frOnly ND T) F ar pos strict dec = true) {k u : Nat}
    {a : List (Msg FN PN)} (hc : dg.conc (k, u) = some ⟨F, false, a⟩) (hlen : a.length = ar) :
    (∃ v a', dg.prem (k, v) = some ⟨F, false, a'⟩ ∧ a'.length = ar ∧ a'[0]? = a[0]? ∧
      MonoR T.sig strict dec (a'[pos]?) (a[pos]?)) ∨
    (∃ v m, a[0]? = some m ∧ dg.prem (k, v) = some ⟨"Fr", false, [m]⟩) := by
  cases hg : dg.nodes[k]? with
  | none => simp [DGraph.conc, hg] at hc
  | some g =>
    obtain ⟨r, hr, ρ, hρ, hgr⟩ := hdg.inst g (List.mem_of_getElem? hg)
    simp only [injMono, Bool.and_eq_true] at hi
    have hrule := List.all_eq_true.1 hi.2 r hr
    simp only [DGraph.conc, hg, Option.bind_some, hgr, NRule.instC, List.getElem?_map,
      Option.map_eq_some_iff] at hc
    obtain ⟨c, hcu, hce⟩ := hc
    obtain ⟨htag, ha⟩ := isTag_of_instC hce hlen
    have hcr := List.all_eq_true.1 hrule c
      (List.mem_filter.2 ⟨List.mem_of_getElem? hcu, htag⟩)
    rcases Bool.or_eq_true_iff.1 hcr with hcp | hcr
    · left
      simp only [copiesMono, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hcp
      obtain ⟨p, hp, ⟨hptag, h0⟩, hrel⟩ := hcp
      obtain ⟨v, hv⟩ := index_of_mem hp
      obtain ⟨hpe, hpl⟩ := instC_of_isTag (S := sigSyms T.sig) (ρ := ρ) hptag
      refine ⟨v, (p.instC (sigSyms T.sig) ρ).args, ?_, hpl, ?_, ?_⟩
      · rw [← hpe]
        simp [DGraph.prem, hg, hgr, NRule.instC, List.getElem?_map, hv]
      · rw [ha, instC_args_get, instC_args_get, h0]
      · rw [ha, instC_args_get, instC_args_get]
        exact monoRel_inst T.sig ρ hrel
    · right
      unfold creates at hcr
      split at hcr
      · rename_i t ht
        simp only [decide_eq_true_eq] at hcr
        obtain ⟨v, hv⟩ := index_of_mem hcr
        refine ⟨v, cn (sigSyms T.sig) (t.inst ρ), ?_, ?_⟩
        · rw [ha, instC_args_get, ht]; rfl
        · simp [DGraph.prem, hg, hgr, NRule.instC, List.getElem?_map, hv, frFact,
            Semantics.Fact.instC]
      · cases hcr

/-- The conclusion at the source of the edge into a premise is the premise's fact. -/
theorem prem_source_conc {T : Theory} {dg : DGraph FN PN} (hdg : dg.IsDGMod ND T) {k v : Nat}
    {f : SFact FN PN} (hf : dg.prem (k, v) = some f) :
    ∃ k' u, ((k', u), (k, v)) ∈ dg.edges ∧ k' < k ∧ dg.conc (k', u) = some f := by
  obtain ⟨k', u, g, hedge, hlt, hg, r, _, ρ, _, hgr, c, hc, hce⟩ := prem_source hdg hf
  refine ⟨k', u, hedge, hlt, ?_⟩
  rw [← hce]; simp [DGraph.conc, hg, hgr, NRule.instC, List.getElem?_map, hc]

/-- **Along the thread of `F(n, …)` the message at a monotone position grows**: the
    conclusions `F(n, a)` of an earlier node and `F(n, b)` of a later one have related
    messages at `pos`. -/
theorem mono_conc {T : Theory} {dg : DGraph FN PN} (hdg : dg.IsDGMod ND T) {F : String}
    {ar pos : Nat} {strict dec : Bool} (hi : injMono T (dgRules ND T) (frOnly ND T) F ar pos strict dec = true) :
    ∀ (kb ka ua ub : Nat) (a b : List (Msg FN PN)), ka < kb →
      dg.conc (ka, ua) = some ⟨F, false, a⟩ → a.length = ar →
      dg.conc (kb, ub) = some ⟨F, false, b⟩ → b.length = ar → a[0]? = b[0]? →
      MonoR T.sig strict dec (a[pos]?) (b[pos]?) := by
  have htag : injTag (dgRules ND T) (frOnly ND T) F ar = true := by
    simp only [injMono, Bool.and_eq_true] at hi
    exact hi.1
  have hic : injConst (dgRules ND T) (frOnly ND T) F ar 0 = true := htag
  have hfo : frOnly ND T = true := by
    simp only [injConst, Bool.and_eq_true] at hic
    exact hic.1
  intro kb
  induction kb using Nat.strongRecOn with
  | ind kb ih =>
  intro ka ua ub a b hlt hca hla hcb hlb h0
  rcases mono_origin hdg hi hcb hlb with ⟨v, a', hp, hl', h0', hrel⟩ | ⟨v, m, hm, hp⟩
  · obtain ⟨k', u', hedge, hlt', hc'⟩ := prem_source_conc hdg hp
    rcases Nat.lt_trichotomy ka k' with h | h | h
    · exact (ih k' hlt' ka ua u' a a' h hca hla hc' hl' (h0.trans h0'.symm)).trans hrel
    · subst h
      have := conc_tag_unique hdg htag hca hla hc' hl' (h0.trans h0'.symm)
      subst this
      rw [hca] at hc'
      cases hc'
      exact hrel
    · obtain ⟨k'', v'', he'', hle⟩ :=
        inj_thread hdg htag ka k' u' ua a' a h hc' hl' hca hla (h0'.trans h0.symm)
      have := hdg.dg3 _ he'' _ hedge rfl ⟨_, hc', rfl⟩
      simp only [Prod.mk.injEq] at this
      omega
  · obtain ⟨kc, vc, m', hle, hm', hp'⟩ := inj_creator hdg hic ka ua a hca hla
    rw [hm, hm'] at h0
    cases h0
    have := fr_consumer_unique hdg hfo hp' hp
    omega

/-- **Two premises `F(n, …)` are consumed in the order of the thread**: the earlier node's
    message at a monotone position is related to the later one's, and one node has one such
    premise. -/
theorem mono_prem {T : Theory} {dg : DGraph FN PN} (hdg : dg.IsDGMod ND T) {F : String}
    {ar pos : Nat} {strict dec : Bool} (hi : injMono T (dgRules ND T) (frOnly ND T) F ar pos strict dec = true)
    {k1 v1 k2 v2 : Nat} {a1 a2 : List (Msg FN PN)}
    (hp1 : dg.prem (k1, v1) = some ⟨F, false, a1⟩) (hl1 : a1.length = ar)
    (hp2 : dg.prem (k2, v2) = some ⟨F, false, a2⟩) (hl2 : a2.length = ar)
    (h0 : a1[0]? = a2[0]?) :
    (k1 < k2 ∧ MonoR T.sig strict dec (a1[pos]?) (a2[pos]?)) ∨
    (k1 = k2 ∧ a1 = a2) ∨
    (k2 < k1 ∧ MonoR T.sig strict dec (a2[pos]?) (a1[pos]?)) := by
  have htag : injTag (dgRules ND T) (frOnly ND T) F ar = true := by
    simp only [injMono, Bool.and_eq_true] at hi
    exact hi.1
  obtain ⟨s1, u1, he1, hlt1, hc1⟩ := prem_source_conc hdg hp1
  obtain ⟨s2, u2, he2, hlt2, hc2⟩ := prem_source_conc hdg hp2
  rcases Nat.lt_trichotomy s1 s2 with h | h | h
  · left
    refine ⟨?_, mono_conc hdg hi s2 s1 u1 u2 a1 a2 h hc1 hl1 hc2 hl2 h0⟩
    obtain ⟨k', v', he', hle⟩ := inj_thread hdg htag s2 s1 u1 u2 a1 a2 h hc1 hl1 hc2 hl2 h0
    have := hdg.dg3 _ he' _ he1 rfl ⟨_, hc1, rfl⟩
    simp only [Prod.mk.injEq] at this
    omega
  · right; left
    subst h
    have := conc_tag_unique hdg htag hc1 hl1 hc2 hl2 h0
    subst this
    rw [hc1] at hc2
    cases hc2
    have := hdg.dg3 _ he1 _ he2 rfl ⟨_, hc1, rfl⟩
    simp only [Prod.mk.injEq] at this
    exact ⟨this.1, rfl⟩
  · right; right
    refine ⟨?_, mono_conc hdg hi s1 s2 u2 u1 a2 a1 h hc2 hl2 hc1 hl1 h0.symm⟩
    obtain ⟨k', v', he', hle⟩ := inj_thread hdg htag s1 s2 u2 u1 a2 a1 h hc2 hl2 hc1 hl1 h0.symm
    have := hdg.dg3 _ he' _ he2 rfl ⟨_, hc2, rfl⟩
    simp only [Prod.mk.injEq] at this
    omega

/-! ## The step -/

/-- The rule check shared by order and disequality steps. -/
abbrev MonoCheck := String → Nat → Nat → Bool → Bool → Bool

/-- What `injMonoStep` concludes. -/
inductive MonoOut where
  /-- The terms at the position are equal modulo the axioms, the position is strict: the
      two nodes are one. -/
  | eqNode
  /-- The term of the first node is a proper subterm of the second node's (decreasing: the
      second node's of the first's): the first node is before the second. -/
  | less
  /-- The term of the second node is not below the first node's (`notBelow`), and the system
      has `¬(s = u)` (in either orientation): the second node is before the first. -/
  | greater
  deriving Repr, DecidableEq

/-- Premise `pi` of node `i` and premise `pj` of node `j` are linear facts `F(t, …)` with the
    same first term, `F` injective and monotone at position `pos` (`injMono`), with the terms
    `s` and `u` at `pos`.
    * `eqNode`: the position is strict and `s`, `u` are equal modulo the axioms: `#i = #j`.
    * `less`: `s` is a proper subterm of `u` (decreasing: `u` of `s`): `#i < #j`.
    * `greater`: the system excludes both growth and equality, so `#j < #i`. -/
def injMonoStepWith (T : Theory) (mono : MonoCheck) (i : TimepointVar) (pi : Nat) (j : TimepointVar) (pj pos : Nat)
    (strict dec : Bool) (out : MonoOut) (Γ : System) : Option (List System) :=
  match Γ.nodes.find? (·.id == i), Γ.nodes.find? (·.id == j) with
  | some ni, some nj =>
    match ni.premises[pi]?, nj.premises[pj]? with
    | some fi, some fj =>
      match fi.args[pos]?, fj.args[pos]? with
      | some s, some u =>
        if fi.name = fj.name ∧ fi.persistent = false ∧ fj.persistent = false ∧
            fi.args.length = fj.args.length ∧ fi.args[0]? = fj.args[0]? ∧
            mono fi.name fi.args.length pos strict dec = true then
          match out with
          | .eqNode =>
            if strict = true ∧ Term.eqv (sigSyms T.sig) s u = true then
              some [Γ.addFormulas [.ato (.teq i j)]]
            else none
          | .less =>
            if subDir T Γ dec s u = true then
              some [Γ.addLess (i, j)]
            else none
          | .greater =>
            if (notBelow T.sig dec s u = true ∨
                deniesDirection T Γ dec s u = true) ∧
                (gnotAtom (.eq s u) ∈ Γ.formulas ∨ gnotAtom (.eq u s) ∈ Γ.formulas) then
              some [Γ.addLess (j, i)]
            else none
        else none
      | _, _ => none
    | _, _ => none
  | _, _ => none

def injMonoStep (T : Theory) (rs : List NRule) (fo : Bool) :=
  injMonoStepWith T (injMono T rs fo)

theorem injMonoStep_complete {T : Theory} {i j : TimepointVar} {pi pj pos : Nat}
    {strict dec : Bool} {out : MonoOut} {Γ : System} {Γs : List System}
    {rs : List NRule} {fo : Bool} (hrs : rs = dgRules ND T) (hfo : fo = frOnly ND T)
    (hfr : EqFacts FN PN T.sig)
    (h : injMonoStep T rs fo i pi j pj pos strict dec out Γ = some Γs) :
    Complete FN PN ND T Γ Γs := by
  subst hrs hfo
  intro dg θ hM
  unfold injMonoStep injMonoStepWith at h
  split at h
  · rename_i ni nj hni hnj
    have hnim : ni ∈ Γ.nodes := List.mem_of_find?_eq_some hni
    have hnjm : nj ∈ Γ.nodes := List.mem_of_find?_eq_some hnj
    have hiid : ni.id = i := by simpa using List.find?_some hni
    have hjid : nj.id = j := by simpa using List.find?_some hnj
    split at h
    · rename_i fi fj hfi hfj
      split at h
      · rename_i s u hs hu
        split at h
        · rename_i hc
          obtain ⟨hname, hpi, hpj, hlen, h0, hinj⟩ := hc
          obtain ⟨ki, hki, hgi⟩ := hM.holds.nodes ni hnim
          obtain ⟨kj, hkj, hgj⟩ := hM.holds.nodes nj hnjm
          rw [hiid] at hki
          rw [hjid] at hkj
          have hdg := hM.normal.toIsDGMod
          have hprem : ∀ (f : Semantics.Fact TheoryTerm), f.persistent = false →
              f.instC (sigSyms T.sig) θ.msg =
                ⟨f.name, false, (f.instC (sigSyms T.sig) θ.msg).args⟩ := by
            intro f hf
            obtain ⟨n, p, args⟩ := f
            simp only at hf
            subst hf
            rfl
          have hp1 : dg.prem (ki, pi) =
              some ⟨fi.name, false, (fi.instC (sigSyms T.sig) θ.msg).args⟩ := by
            rw [← hprem fi hpi]
            simp [DGraph.prem, hgi, Node.inst, List.getElem?_map, hfi]
          have hp2 : dg.prem (kj, pj) =
              some ⟨fi.name, false, (fj.instC (sigSyms T.sig) θ.msg).args⟩ := by
            rw [hname, ← hprem fj hpj]
            simp [DGraph.prem, hgj, Node.inst, List.getElem?_map, hfj]
          have htri := mono_prem hdg hinj hp1 (by simp [Semantics.Fact.instC]) hp2
            (by simp [Semantics.Fact.instC, hlen]) (by rw [instC_args_get, instC_args_get, h0])
          rw [instC_args_get, instC_args_get, hs, hu] at htri
          simp only [Option.map_some] at htri
          have hargs : (fi.instC (sigSyms T.sig) θ.msg).args = (fj.instC (sigSyms T.sig) θ.msg).args →
              cn (sigSyms T.sig) (s.inst θ.msg) = cn (sigSyms T.sig) (u.inst θ.msg) := by
            intro e
            have := congrArg (fun l => l[pos]?) e
            simp only [instC_args_get, hs, hu, Option.map_some, Option.some.injEq] at this
            exact this
          split at h
          · -- `eqNode`
            split at h
            · rename_i hc
              obtain ⟨hstrict, heqv⟩ := hc
              cases h
              subst hstrict
              have hcn : cn (sigSyms T.sig) (s.inst θ.msg) = cn (sigSyms T.sig) (u.inst θ.msg) :=
                cn_eq_of_eqE (sigAxioms T.sig) (Term.eqv_sound (sigAxioms T.sig) θ.msg heqv)
              have hk : ki = kj := by
                rcases htri with ⟨_, hr⟩ | ⟨hk, _⟩ | ⟨_, hr⟩
                · exact absurd hcn hr.ne
                · exact hk
                · exact absurd hcn.symm hr.ne
              subst hk
              refine ⟨_, List.mem_singleton_self _, θ,
                { hM with holds := System.holds_addFormulas hM.holds ?_ }, rfl⟩
              intro g hg
              simp only [List.mem_singleton] at hg
              subst hg
              simp only [GF.toFormula, GAtom.toFormula, Sat]
              simp only [AtNode] at hki hkj
              rw [hki, hkj]
            · cases h
          · -- `less`
            split at h
            · rename_i hsub
              cases h
              -- the relation of the two terms, as a relation of the messages
              have hfs : MonoR T.sig true dec
                  (some (cn (sigSyms T.sig) (s.inst θ.msg)))
                  (some (cn (sigSyms T.sig) (u.inst θ.msg))) := by
                refine ⟨_, _, rfl, rfl, .inr ?_⟩
                cases dec with
                | false => exact .inl ⟨rfl, grows_sound hM hfr (by simpa [subDir] using hsub)⟩
                | true => exact .inr ⟨rfl, grows_sound hM hfr (by simpa [subDir] using hsub)⟩
              have hlt : ki < kj := by
                rcases htri with ⟨hlt, _⟩ | ⟨_, he⟩ | ⟨_, hr⟩
                · exact hlt
                · exact absurd (hargs he) hfs.ne
                · -- the later node's message would be related to the earlier one's
                  exfalso
                  obtain ⟨a, b, ha, hb, hr⟩ := hr
                  cases ha; cases hb
                  obtain ⟨a', b', ha', hb', hf⟩ := hfs
                  cases ha'; cases hb'
                  rcases hf with ⟨hx, _⟩ | ⟨hd, hf⟩ | ⟨hd, hf⟩
                  · cases hx
                  · rcases hr with ⟨_, e⟩ | ⟨_, hr⟩ | ⟨hd', _⟩
                    · rw [e] at hf; exact hf.irrefl
                    · exact (hf.trans hr).irrefl
                    · rw [hd] at hd'; cases hd'
                  · rcases hr with ⟨_, e⟩ | ⟨hd', _⟩ | ⟨_, hr⟩
                    · rw [e] at hf; exact hf.irrefl
                    · rw [hd] at hd'; cases hd'
                    · exact (hf.trans hr).irrefl
              exact ⟨_, List.mem_singleton_self _, θ,
                { hM with holds := System.holds_addLess hM.holds (atNode_lt hki hkj hlt) }, rfl⟩
            · cases h
          · -- `greater`
            split at h
            · rename_i hc
              obtain ⟨hnb, hm⟩ := hc
              cases h
              -- the formula `¬(s = u)` (or `¬(u = s)`): the messages are different
              have hne : cn (sigSyms T.sig) (s.inst θ.msg) ≠ cn (sigSyms T.sig) (u.inst θ.msg) := by
                intro e
                have hsu : Semantics.EqE T.sig.equations (s.inst θ.msg) (u.inst θ.msg) :=
                  (eqE_cn_sig T.sig _).trans (e ▸ (eqE_cn_sig T.sig _).symm)
                rcases hm with hm | hm
                · have hs := (sat_gnotAtom _ θ _).1 (hM.holds.formulas _ hm)
                  simp only [GAtom.toFormula, Sat] at hs
                  exact hs hsu
                · have hs := (sat_gnotAtom _ θ _).1 (hM.holds.formulas _ hm)
                  simp only [GAtom.toFormula, Sat] at hs
                  exact hs hsu.symm
              have hno : ¬ (if dec then Smaller T.sig (cn (sigSyms T.sig) (u.inst θ.msg)) (cn (sigSyms T.sig) (s.inst θ.msg))
                  else Smaller T.sig (cn (sigSyms T.sig) (s.inst θ.msg)) (cn (sigSyms T.sig) (u.inst θ.msg))) := by
                rcases hnb with h | h
                · exact notBelow_not hM.sorts h
                cases dec <;>
                  simp only [deniesDirection, ite_true, Bool.false_eq_true, ite_false, Bool.or_eq_true] at h ⊢ <;>
                  exact deniesGrowth_sound hM hfr h
              have hlt : kj < ki := by
                rcases htri with ⟨_, hr⟩ | ⟨_, he⟩ | ⟨hlt, _⟩
                · exfalso
                  obtain ⟨a, b, ha, hb, hr⟩ := hr
                  cases ha; cases hb
                  rcases hr with ⟨_, e⟩ | ⟨hd, hr⟩ | ⟨hd, hr⟩
                  · exact hne e
                  · subst hd; exact hno hr
                  · subst hd; exact hno hr
                · exact absurd (hargs he) hne
                · exact hlt
              exact ⟨_, List.mem_singleton_self _, θ,
                { hM with holds := System.holds_addLess hM.holds (atNode_lt hkj hki hlt) }, rfl⟩
            · cases h
        · cases h
      · cases h
    · cases h
  · cases h

/-! ## Different terms at a strictly monotone position -/

/-- Premise `pi` of node `i` and premise `pj` of node `j` are linear facts `F(t, …)` with the
    same first term, `F` injective and strictly monotone at position `pos` (`injMono`,
    increasing or, with `dec`, decreasing), with the terms `s` and `u` at `pos`, and the nodes
    are ordered (`j` after `i` or `i` after `j`, `System.after`): the formula `¬(s = u)`. -/
def injNeqStepWith (mono : MonoCheck) (i : TimepointVar) (pi : Nat)
    (j : TimepointVar) (pj pos : Nat) (dec : Bool) (Γ : System) : Option (List System) :=
  match Γ.nodes.find? (·.id == i), Γ.nodes.find? (·.id == j) with
  | some ni, some nj =>
    match ni.premises[pi]?, nj.premises[pj]? with
    | some fi, some fj =>
      match fi.args[pos]?, fj.args[pos]? with
      | some s, some u =>
        if fi.name = fj.name ∧ fi.persistent = false ∧ fj.persistent = false ∧
            fi.args.length = fj.args.length ∧ fi.args[0]? = fj.args[0]? ∧
            mono fi.name fi.args.length pos true dec = true ∧
            (j ∈ Γ.after i ∨ i ∈ Γ.after j) then
          some [Γ.addFormulas [gnotAtom (.eq s u)]]
        else none
      | _, _ => none
    | _, _ => none
  | _, _ => none

def injNeqStep (T : Theory) (rs : List NRule) (fo : Bool) :=
  injNeqStepWith (injMono T rs fo)

/-- **`injNeq` is complete**: two different nodes consume instances of the thread at
    different places, and a strictly monotone position separates their messages; the messages
    are normal forms, so they differ modulo the equations as well. -/
theorem injNeqStep_complete {T : Theory} (hfr : EqFacts FN PN T.sig) {i j : TimepointVar}
    {pi pj pos : Nat} {dec : Bool} {Γ : System} {Γs : List System}
    {rs : List NRule} {fo : Bool} (hrs : rs = dgRules ND T) (hfo : fo = frOnly ND T)
    (h : injNeqStep T rs fo i pi j pj pos dec Γ = some Γs) :
    Complete FN PN ND T Γ Γs := by
  subst hrs hfo
  intro dg θ hM
  unfold injNeqStep injNeqStepWith at h
  split at h
  · rename_i ni nj hni hnj
    have hnim : ni ∈ Γ.nodes := List.mem_of_find?_eq_some hni
    have hnjm : nj ∈ Γ.nodes := List.mem_of_find?_eq_some hnj
    have hiid : ni.id = i := by simpa using List.find?_some hni
    have hjid : nj.id = j := by simpa using List.find?_some hnj
    split at h
    · rename_i fi fj hfi hfj
      split at h
      · rename_i s u hs hu
        split at h
        · rename_i hc
          obtain ⟨hname, hpi, hpj, hlen, h0, hinj, hord⟩ := hc
          cases h
          obtain ⟨ki, hki, hgi⟩ := hM.holds.nodes ni hnim
          obtain ⟨kj, hkj, hgj⟩ := hM.holds.nodes nj hnjm
          rw [hiid] at hki
          rw [hjid] at hkj
          have hdg := hM.normal.toIsDGMod
          have hprem : ∀ (f : Semantics.Fact TheoryTerm), f.persistent = false →
              f.instC (sigSyms T.sig) θ.msg =
                ⟨f.name, false, (f.instC (sigSyms T.sig) θ.msg).args⟩ := by
            intro f hf
            obtain ⟨n, p, args⟩ := f
            simp only at hf
            subst hf
            rfl
          have hp1 : dg.prem (ki, pi) =
              some ⟨fi.name, false, (fi.instC (sigSyms T.sig) θ.msg).args⟩ := by
            rw [← hprem fi hpi]
            simp [DGraph.prem, hgi, Node.inst, List.getElem?_map, hfi]
          have hp2 : dg.prem (kj, pj) =
              some ⟨fi.name, false, (fj.instC (sigSyms T.sig) θ.msg).args⟩ := by
            rw [hname, ← hprem fj hpj]
            simp [DGraph.prem, hgj, Node.inst, List.getElem?_map, hfj]
          have htri := mono_prem hdg hinj hp1 (by simp [Semantics.Fact.instC]) hp2
            (by simp [Semantics.Fact.instC, hlen]) (by rw [instC_args_get, instC_args_get, h0])
          rw [instC_args_get, instC_args_get, hs, hu] at htri
          simp only [Option.map_some] at htri
          -- the nodes are different
          have hk : ki ≠ kj := by
            intro e
            subst e
            simp only [AtNode] at hki hkj
            rcases hord with ho | ho
            · have := after_sound hM ho
              rw [hki, hkj] at this
              exact Rat.lt_irrefl this
            · have := after_sound hM ho
              rw [hki, hkj] at this
              exact Rat.lt_irrefl this
          -- the messages at the position are different
          have hne : cn (sigSyms T.sig) (s.inst θ.msg) ≠ cn (sigSyms T.sig) (u.inst θ.msg) := by
            rcases htri with ⟨_, hr⟩ | ⟨e, _⟩ | ⟨_, hr⟩
            · exact hr.ne
            · exact absurd e hk
            · exact fun e => hr.ne e.symm
          -- the messages are normal forms over the signature
          have hnorm : ∀ (n : Node) (k : Nat) (f : Semantics.Fact TheoryTerm) (p : Nat)
              (t : TheoryTerm), dg.nodes[k]? = some (n.inst (sigSyms T.sig) θ.msg) →
              n.premises[p]? = some f → f.args[pos]? = some t →
              (cn (sigSyms T.sig) (t.inst θ.msg)).Built T.sig ∧
                IrreducibleMod T.sig.acEquations T.sig.rewriteRules (cn (sigSyms T.sig) (t.inst θ.msg)) := by
            intro n k f p t hg hf ht
            have hgmem : n.inst (sigSyms T.sig) θ.msg ∈ dg.nodes := List.mem_of_getElem? hg
            have hmem : f.instC (sigSyms T.sig) θ.msg ∈ (n.inst (sigSyms T.sig) θ.msg).premises ++
                (n.inst (sigSyms T.sig) θ.msg).actions ++ (n.inst (sigSyms T.sig) θ.msg).conclusions := by
              simp only [Node.inst, List.mem_append, List.mem_map]
              exact .inl (.inl ⟨f, List.mem_of_getElem? hf, rfl⟩)
            have hm : cn (sigSyms T.sig) (t.inst θ.msg) ∈ (f.instC (sigSyms T.sig) θ.msg).args := by
              have := instC_args_get (sigSyms T.sig) θ.msg f pos
              rw [ht, Option.map_some] at this
              exact List.mem_of_getElem? this
            exact ⟨hM.built _ hgmem _ hmem _ hm, hM.normal.n1 _ hgmem _ hmem _ hm⟩
          obtain ⟨hb1, hi1⟩ := hnorm ni ki fi pi s hgi hfi hs
          obtain ⟨hb2, hi2⟩ := hnorm nj kj fj pj u hgj hfj hu
          refine ⟨_, List.mem_singleton_self _, θ,
            { hM with holds := System.holds_addFormulas hM.holds ?_ }, rfl⟩
          intro g hg
          simp only [List.mem_singleton] at hg
          subst hg
          refine (sat_gnotAtom _ θ _).2 ?_
          simp only [GAtom.toFormula, Sat]
          intro hsu
          have hcn : Semantics.EqE T.sig.equations (cn (sigSyms T.sig) (s.inst θ.msg))
              (cn (sigSyms T.sig) (u.inst θ.msg)) :=
            (eqE_cn_sig T.sig _).symm.trans (hsu.trans (eqE_cn_sig T.sig _))
          have hac := hfr.uniqueNF_eqs _ _ hb1 hb2 hi1 hi2 hcn
          have := cn_eq_of_eqE (sigAxioms T.sig) hac
          rw [cn_idem (sigAxioms T.sig), cn_idem (sigAxioms T.sig)] at this
          exact hne this
        · cases h
      · cases h
    · cases h
  · cases h

end Tamarin.Cert
