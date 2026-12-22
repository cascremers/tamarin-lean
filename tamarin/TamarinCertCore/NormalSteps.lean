/-
  The contradictions and orderings of the normal-form conditions (`Contradictions.hs`,
  `exploitUniqueMsgOrder` in `Simplify.hs`).

  * `forbiddenKDStep`: a node with the conclusion `KD(t)`, where no instance of `t` contains
    a fresh name or a private function symbol (Tamarin's `neverContainsFreshPriv`), has no
    model (ForbiddenKD, `DGraph.NormalCore.forbiddenKD`).
  * `kdKuOrderStep`: a node with the conclusion `KD(m)` comes before the action `KU(m)`
    (Tamarin's N6, `DGraph.NormalCore.kdBeforeKu`).
  * `impossibleChainStep` rules out a chain when the last KD fact has
    a root symbol unreachable from the first. `NDSpec.hidden` hides the scalar
    of a power or scaled point, and both arguments of a pairing. A point may
    yield a pairing or power by `d_em`. For every KD premise of every rule
    `destrSub` checks accessible variables and reachable root symbols.
    `chain_roots` propagates this property along the chain.

  Each uses one of the conditions that Tamarin imposes for every theory
  (`DGraph.NormalCore`), so each is complete for every deduction `ND` of the attacker.

  Modulo the axioms of AC and commutative symbols a node carries the canonical
  representatives of its terms. Canonicalization preserves the absence of fresh
  names and private symbols (`noFP_cn`). The step can therefore check the
  symbolic term before its public components are reordered or reassociated.
  `impossibleChainStep` reads root symbols only, and a message and its
  canonical representative have subterms with the same root symbols (`hasRoot_cn`: the
  representative rearranges the arguments of AC and commutative symbols). Without such
  symbols the checks on symbols are vacuous.
-/
import TamarinCertCore.Chains
import TamarinCertCore.AC.Unify

namespace Tamarin.Semantics

/-- `Sub a b`: `a` is a subterm of `b`. -/
inductive Term.Sub {FN PN : Type} : Msg FN PN → Msg FN PN → Prop
  | refl (a : Msg FN PN) : Term.Sub a a
  | arg {a b : Msg FN PN} (f : FunctionSymbolName) {args : List (Msg FN PN)} : b ∈ args → Term.Sub a b →
      Term.Sub a (.app f args)

end Tamarin.Semantics

namespace Tamarin.Cert

open Tamarin.Semantics

set_option linter.unusedSimpArgs false

/-! ## Subterms -/

theorem _root_.Tamarin.Semantics.Term.Sub.trans {FN PN : Type} {a b c : Msg FN PN} (h1 : a.Sub b) (h2 : b.Sub c) :
    a.Sub c := by
  induction h2 with
  | refl => exact h1
  | arg f hb _ ih => exact .arg f hb ih

/-- `Term.isSub s t`: `s` is a syntactic subterm of `t`. -/
def Term.isSub (s : TheoryTerm) : TheoryTerm → Bool
  | t@(.var _) => t == s
  | t@(.pub _) => t == s
  | t@(.app _ args) => t == s || args.attach.any (fun ⟨a, _⟩ => Term.isSub s a)

variable {FN PN : Type} [PubConst PN] {ND : NDSpec}

theorem Term.isSub_inst {ρ : Semantics.GSubst FN PN} {s : TheoryTerm} :
    ∀ t : TheoryTerm, Term.isSub s t = true → (s.inst ρ).Sub (t.inst ρ) := by
  intro t
  induction t using Term.ind' with
  | hvar x =>
    intro h
    simp only [Term.isSub, beq_iff_eq] at h
    subst h; exact .refl _
  | hconst c =>
    intro h
    simp only [Term.isSub, beq_iff_eq] at h
    subst h; exact .refl _
  | happ f args ih =>
    intro h
    simp only [Term.isSub, Bool.or_eq_true, beq_iff_eq, List.any_eq_true] at h
    rcases h with h | ⟨⟨a, ha⟩, _, hs⟩
    · subst h; exact .refl _
    · simp only [Term.inst_var, Term.inst_pub, Term.inst_app]
      exact .arg f (List.mem_map.2 ⟨a, ha, rfl⟩) (ih a ha hs)

/-- `Term.isSubF N s t`: `s` is a subterm of `t` below function symbols that are not in `N`
    (the AC and commutative symbols: below one of them, the canonical representative of an
    instance of `t` need not contain that of the instance of `s`). -/
def Term.isSubF (N : List FunctionSymbolName) (s : TheoryTerm) : TheoryTerm → Bool
  | t@(.var _) => t == s
  | t@(.pub _) => t == s
  | t@(.app f args) => t == s || (!N.contains f && args.attach.any (fun ⟨a, _⟩ => Term.isSubF N s a))

theorem notIn_syms {S : ACSyms} {f : FunctionSymbolName} (h : (S.ac ++ S.c).contains f = false) :
    f ∉ S.ac ∧ f ∉ S.c := by
  have hn : f ∉ S.ac ++ S.c := fun hm => by rw [List.contains_iff_mem.2 hm] at h; cases h
  exact ⟨fun h1 => hn (List.mem_append_left _ h1), fun h2 => hn (List.mem_append_right _ h2)⟩

/-! ## Terms whose instances are their own canonical representatives -/

mutual
/-- No function symbol of `N` (the AC and commutative symbols), and only variables of the
    sorts *pub* and *fresh*: every instance is its own canonical representative
    (`cn_inst_rigid`), so a check on the shape of the term is a check on the node's message. -/
def rigid (N : List FunctionSymbolName) : TheoryTerm → Bool
  | .var x => x.sort == .pub || x.sort == .fresh
  | .pub _ => true
  | .app f args => !N.contains f && rigidList N args
def rigidList (N : List FunctionSymbolName) : List TheoryTerm → Bool
  | [] => true
  | t :: ts => rigid N t && rigidList N ts
end

theorem rigidList_mem {N : List FunctionSymbolName} :
    ∀ {l : List TheoryTerm}, rigidList N l = true → ∀ a ∈ l, rigid N a = true
  | [], _, a, ha => by cases ha
  | b :: l, h, a, ha => by
    simp only [rigidList, Bool.and_eq_true] at h
    rcases List.mem_cons.1 ha with rfl | ha
    · exact h.1
    · exact rigidList_mem h.2 a ha

theorem cn_inst_rigid {S : ACSyms} {sig : Signature} {θ : Semantics.GSubst FN PN}
    (hθ : ∀ x : Var, InDomain sig x.sort (θ x)) :
    ∀ t : TheoryTerm, rigid (S.ac ++ S.c) t = true → cn S (t.inst θ) = t.inst θ := by
  intro t
  induction t using Term.ind' with
  | hvar x =>
    intro h
    simp only [rigid, Bool.or_eq_true, beq_iff_eq] at h
    have hx := hθ x
    simp only [Term.inst_var, Term.inst_pub, Term.inst_app]
    rcases h with h | h
    · rw [h] at hx; obtain ⟨p, hp⟩ := hx; rw [hp, cn_pub]
    · rw [h] at hx; obtain ⟨n, hn⟩ := hx; rw [hn, cn_fresh]
  | hconst c => intro _; simp only [Term.inst_var, Term.inst_pub, Term.inst_app, cn_pub]
  | happ f args ih =>
    intro h
    simp only [rigid, Bool.and_eq_true, Bool.not_eq_true'] at h
    simp only [Term.inst_var, Term.inst_pub, Term.inst_app]
    rw [cn_app_free (notIn_syms h.1).1 (notIn_syms h.1).2, List.map_map]
    congr 1
    exact List.map_congr_left (fun a ha => ih a ha (rigidList_mem h.2 a ha))

/-! ## ForbiddenKD -/

omit [PubConst PN] in
private theorem number_noFP {sig : Signature} (hn : sig.nat)
    {m : Msg FN PN} (h : m.IsNat) : ¬ m.HasFreshPriv sig := by
  induction h with
  | one =>
    intro h
    cases h with
    | priv _ _ _ hp => exact hp ⟨hn,.one⟩
    | arg _ _ _ ha _ => cases ha
  | plus h k ih jh =>
    intro hf
    cases hf with
    | priv _ _ _ hp => exact hp ⟨hn,.plus h k⟩
    | arg _ _ _ ha hf =>
      simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
      rcases ha with rfl | rfl
      · exact ih hf
      · exact jh hf

mutual
/-- Every instance uses only public constants, numbers and public constructors. -/
def neverFP (sig : Signature) : TheoryTerm → Bool
  | .var x => x.sort == .pub || (sig.nat && x.sort == .nat)
  | .pub _ => true
  | .app f args => (sig.nat && numericTerm (.app f args)) ||
      (canApply sig f args.length && neverFPList sig args)
def neverFPList (sig : Signature) : List TheoryTerm → Bool
  | [] => true
  | t :: ts => neverFP sig t && neverFPList sig ts
end

theorem neverFPList_mem {sig : Signature} :
    ∀ {l : List TheoryTerm}, neverFPList sig l = true → ∀ a ∈ l, neverFP sig a = true
  | [], _, a, ha => by cases ha
  | b :: l, h, a, ha => by
    simp only [neverFPList, Bool.and_eq_true] at h
    rcases List.mem_cons.1 ha with rfl | ha
    · exact h.1
    · exact neverFPList_mem h.2 a ha

theorem not_hasFreshPriv {sig : Signature} {θ : Semantics.GSubst FN PN}
    (hθ : ∀ x : Var, InDomain sig x.sort (θ x)) :
    ∀ t : TheoryTerm, neverFP sig t = true → ¬ (t.inst θ).HasFreshPriv sig := by
  intro t
  induction t using Term.ind' with
  | hvar x =>
    intro h hf
    simp only [neverFP, Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at h
    have hx := hθ x
    rw [Term.inst_var] at hf
    rcases h with h | ⟨hn,h⟩
    case inr =>
      rw [h] at hx
      exact number_noFP hn hx hf
    rw [h] at hx
    obtain ⟨p, hp⟩ := hx
    rw [hp] at hf
    cases hf
  | hconst c => intro _ hf; simp only [Term.inst_var, Term.inst_pub, Term.inst_app] at hf; cases hf
  | happ f args ih =>
    intro h hf
    simp only [neverFP,Bool.or_eq_true,Bool.and_eq_true] at h
    rcases h with ⟨hn,h⟩ | h
    · exact number_noFP hn (numericTerm_sound hθ _ h) hf
    simp only [Term.inst_var, Term.inst_pub, Term.inst_app] at hf
    cases hf with
    | priv _ _ hp _ =>
      rw [List.length_map, h.1] at hp
      cases hp
    | arg _ _ a ha hfa =>
      obtain ⟨t, ht, rfl⟩ := List.mem_map.1 ha
      exact ih t ht (neverFPList_mem h.2 t ht) hfa

omit [PubConst PN] in
/-- The elements of a flattening are subterms. -/
theorem unfoldAC_tsub (f : FunctionSymbolName) :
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

section
omit [PubConst PN]

private theorem noFP_app {sig : Signature} {f : FunctionSymbolName} {args : List (Msg FN PN)}
    (hf : canApply sig f args.length = true) (ha : ∀ a ∈ args, ¬ a.HasFreshPriv sig) :
    ¬ Msg.HasFreshPriv sig (.app f args) := by
  intro hp
  cases hp with
  | priv _ _ h _ => exact Bool.noConfusion (hf.symm.trans h)
  | arg _ _ a hm hp => exact ha a hm hp

private theorem noFP_fold {sig : Signature} {f : FunctionSymbolName} (hf : canApply sig f 2 = true) :
    ∀ {l : List (Msg FN PN)}, l ≠ [] → (∀ a ∈ l, ¬ a.HasFreshPriv sig) →
      ¬ (foldAC f l).HasFreshPriv sig
  | [], hn, _ => absurd rfl hn
  | [a], _, ha => ha a (by simp)
  | a :: b :: l, _, ha => by
    rw [foldAC_two]
    apply noFP_app hf
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro x (rfl | rfl)
    · exact ha _ List.mem_cons_self
    · exact noFP_fold hf (by simp) (fun x hx => ha x (List.mem_cons_of_mem _ hx))

private theorem noFP_unfold {sig : Signature} {f : FunctionSymbolName} {a x : Msg FN PN}
    (ha : ¬ a.HasFreshPriv sig) (hx : x ∈ unfoldAC f a) : ¬ x.HasFreshPriv sig := by
  apply mt _ ha
  clear ha
  have hs := unfoldAC_tsub f a x hx
  clear hx
  induction hs with
  | refl => exact id
  | arg hm _ ih => exact fun h => .arg _ _ _ hm (ih h)

end

omit [PubConst PN] in
/-- Canonicalization may permute or reassociate binary applications, but never
    introduces a new symbol or a new arity. -/
theorem noFP_cn {sig : Signature} {S : ACSyms} {AC : List Equation} (ax : ACAxioms S AC) :
    ∀ m : Msg FN PN, ¬ m.HasFreshPriv sig → ¬ (cn S m).HasFreshPriv sig := by
  intro m
  induction m using msg_ind with
  | hpub p => simp
  | hfresh k => simp
  | happ f args ih =>
    intro hm
    by_cases num : sig.nat = true ∧ Msg.IsNat (.app f args)
    · exact number_noFP num.1 ((isNat_of_eqE ax (eqE_cn ax _)).mp num.2)
    have hf : canApply sig f args.length = true := by
      cases h : canApply sig f args.length with
      | false => exact absurd (.priv _ _ h num) hm
      | true => rfl
    have ha : ∀ a ∈ args.map (cn S), ¬ a.HasFreshPriv sig := by
      intro a h
      obtain ⟨b, hb, rfl⟩ := List.mem_map.1 h
      exact ih b hb fun hp => hm (.arg _ _ _ hb hp)
    rw [cn_app]
    have hc : canApply sig f (args.map (cn S)).length = true := by simpa using hf
    generalize args.map (cn S) = l at ha hc ⊢
    unfold cnApp
    split
    · rename_i a b
      split
      · have hp := pickPerm_perm (unfoldAC f a ++ unfoldAC f b)
        apply noFP_fold hc
        · intro h
          rw [h, List.nil_perm] at hp
          exact unfoldAC_ne_nil f a (List.append_eq_nil_iff.mp hp).1
        · intro x hx
          rcases List.mem_append.1 (hp.mem_iff.1 hx) with hx | hx
          · exact noFP_unfold (ha a (by simp)) hx
          · exact noFP_unfold (ha b (by simp)) hx
      · split
        · have hp := pickPerm_perm [a, b]
          exact noFP_app (by rw [hp.length_eq]; exact hc) (fun x hx => ha x (hp.mem_iff.1 hx))
        · exact noFP_app hc ha
    · exact noFP_app hc ha

/-- A node with the conclusion `KD(t)`, where `t` never contains fresh names or private
    function symbols: no case. -/
def forbiddenKDStep (T : Theory) (i : TimepointVar) (t : TheoryTerm) (Γ : System) : Option (List System) :=
  if (∃ n ∈ Γ.nodes, n.id = i ∧ n.conclusions = [kdFact t]) ∧ neverFP T.sig t = true then some []
  else none

theorem forbiddenKDStep_complete {T : Theory} {i : TimepointVar} {t : TheoryTerm} {Γ : System}
    {Γs : List System} (h : forbiddenKDStep T i t Γ = some Γs) : Complete FN PN ND T Γ Γs := by
  intro dg θ hM
  unfold forbiddenKDStep at h
  split at h
  · rename_i hc
    obtain ⟨⟨n, hn, _, hcs⟩, hnfp⟩ := hc
    obtain ⟨k, _, hg⟩ := hM.holds.nodes n hn
    have hkd : dg.kdConc k (cn (sigSyms T.sig) (t.inst θ.msg)) :=
      ⟨_, hg, by simp [Node.inst, hcs, kdFact, Semantics.Fact.instC]⟩
    exact absurd (hM.normal.forbiddenKD k _ hkd) (noFP_cn (sigAxioms T.sig) _ (not_hasFreshPriv hM.sorts t hnfp))
  · cases h

/-! ## `KD` before `KU` (N6) -/

/-- A node with the conclusion `KD(m)` comes before the action `KU(m)`. `ka` is
    `kuActsConcs ND T`, computed once per check. -/
def kdKuOrderStep (T : Theory) (ka : Bool) (i j : TimepointVar) (m : TheoryTerm) (Γ : System) :
    Option (List System) :=
  if (∃ n ∈ Γ.nodes, n.id = i ∧ Facts.eqv (sigSyms T.sig) n.conclusions [kdFact m] = true) ∧
      Γ.hasAtom (sigSyms T.sig) (.action (kuAct m) j) = true ∧ ka = true ∧
      normalTerm T Γ m = true then
    some [Γ.addLess (i, j)]
  else none

theorem kdKuOrderStep_complete {T : Theory} {ka : Bool} {i j : TimepointVar}
    {m : TheoryTerm} {Γ : System} {Γs : List System}
    (hfr : EqFacts FN PN T.sig) (hka : ka = kuActsConcs ND T) (h : kdKuOrderStep T ka i j m Γ = some Γs) :
    Complete FN PN ND T Γ Γs := by
  subst hka
  intro dg θ hM
  unfold kdKuOrderStep at h
  split at h
  · rename_i hc
    obtain ⟨⟨n, hn, hid, hcs⟩, hj, hku, hm⟩ := hc
    cases h
    obtain ⟨k, hk, hg⟩ := hM.holds.nodes n hn
    have hcs' := Facts.eqv_instC (sigAxioms T.sig) θ.msg hcs
    have hkd : dg.kdConc k (cn (sigSyms T.sig) (m.inst θ.msg)) :=
      ⟨_, hg, by
        have hc : (n.inst (sigSyms T.sig) θ.msg).conclusions =
            [kdFact m].map (·.instC (sigSyms T.sig) θ.msg) := by simpa [Node.inst] using hcs'
        rw [hc]; simp [kdFact, Semantics.Fact.instC]⟩
    obtain ⟨l, hl, hkuc⟩ := ku_witness hM hfr hku hm hj
    have hlt := hM.normal.kdBeforeKu _ _ _ hkd hkuc
    rw [hid] at hk
    exact ⟨_, List.mem_singleton_self _, θ,
      { hM with holds := System.holds_addLess hM.holds (atNode_lt hk hl hlt) }, rfl⟩
  · cases h

/-! ## Impossible chains -/

/-- The argument of a `KD` fact. -/
def kdArg : Semantics.Fact TheoryTerm → Option TheoryTerm
  | ⟨"KD", true, [t]⟩ => some t
  | _ => none

theorem kdArg_spec {f : Semantics.Fact TheoryTerm} {t : TheoryTerm} (h : kdArg f = some t) : f = kdFact t := by
  unfold kdArg at h
  split at h
  · cases h; rfl
  · cases h

/-- The root symbols of messages: function symbols, and the sorts of names. -/
inductive RootSym where
  | fn (f : FunctionSymbolName)
  | lit (s : MSort)
  deriving DecidableEq, Repr

def _root_.Tamarin.Semantics.Msg.root {FN PN : Type} : Msg FN PN → RootSym
  | .fresh _ => .lit .fresh
  | .pub _ => .lit .pub
  | .app f _ => .fn f

/-- The argument `i` of the function symbol `f` is hidden by `hid` (a list of symbols and
    argument positions): a chain cannot reach the subterms there (Tamarin's exponent of
    `exp`, `possibleRootSyms`). -/
def isHid (hid : List (FunctionSymbolName × Nat)) (f : FunctionSymbolName) (i : Nat) : Bool :=
  hid.contains (f, i)

/-- AC symbols have no hidden arguments. A commutative symbol may hide
    both arguments together. In particular neither point of an bilinear
    pairing becomes accessible by permuting its arguments. -/
def hidFree (S : ACSyms) (hid : List (FunctionSymbolName × Nat)) : Bool :=
  hid.all (fun p => decide (p.1 ∉ S.ac) &&
    (decide (p.1 ∉ S.c) || (isHid hid p.1 0 && isHid hid p.1 1)))

def HiddenOk (S : ACSyms) (hid : List (FunctionSymbolName × Nat)) : Prop :=
  (∀ g ∈ S.ac, ∀ i, isHid hid g i = false) ∧
  (∀ g ∈ S.c, (∀ i, isHid hid g i = false) ∨ isHid hid g 0 = true ∧ isHid hid g 1 = true)

theorem isHid_of_hidFree {S : ACSyms} {hid : List (FunctionSymbolName × Nat)}
    (h : hidFree S hid = true) : HiddenOk S hid := by
  simp only [hidFree, List.all_eq_true, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  constructor
  · intro g hg i
    cases hc : isHid hid g i with
    | false => rfl
    | true => exact absurd hg (h _ (List.contains_iff_mem.1 hc)).1
  · intro g hg
    by_cases ha : ∀ i, isHid hid g i = false
    · exact .inl ha
    · obtain ⟨i, hi⟩ := Classical.not_forall.1 ha
      have hi' : isHid hid g i = true := by cases he : isHid hid g i <;> simp [he] at hi ⊢
      have hm := List.contains_iff_mem.1 hi'
      exact .inr ((h (g,i) hm).2.resolve_left (fun h => h hg))

mutual
/-- The root symbols and variables at the positions of a term that `hid` does not hide: a
    symbol for each application and public name, a variable for each variable. -/
def accItems (hid : List (FunctionSymbolName × Nat)) : TheoryTerm → List (RootSym ⊕ Var)
  | .var x => [.inr x]
  | .pub _ => [.inl (.lit .pub)]
  | .app f args => .inl (.fn f) :: accItemsList hid f 0 args
def accItemsList (hid : List (FunctionSymbolName × Nat)) (f : FunctionSymbolName) (i : Nat) :
    List TheoryTerm → List (RootSym ⊕ Var)
  | [] => []
  | t :: ts => (if isHid hid f i then [] else accItems hid t) ++ accItemsList hid f (i + 1) ts
end

theorem mem_accItemsList {hid : List (FunctionSymbolName × Nat)} {f : FunctionSymbolName}
    {e : RootSym ⊕ Var} : ∀ {i : Nat} {l : List TheoryTerm}, e ∈ accItemsList hid f i l ↔
      ∃ j a, l[j]? = some a ∧ isHid hid f (i + j) = false ∧ e ∈ accItems hid a
  | i, [] => by simp [accItemsList]
  | i, t :: ts => by
    rw [accItemsList, List.mem_append, mem_accItemsList]
    constructor
    · rintro (h | ⟨j, a, ha, hh, he⟩)
      · cases hi : isHid hid f i with
        | true => simp [hi] at h
        | false => exact ⟨0, t, rfl, by simpa using hi, by simpa [hi] using h⟩
      · exact ⟨j + 1, a, by simpa using ha, by rw [← hh]; congr 1; omega, he⟩
    · rintro ⟨j, a, ha, hh, he⟩
      cases j with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at ha
        subst ha
        simp only [Nat.add_zero] at hh
        exact .inl (by simpa [hh] using he)
      | succ j =>
        exact .inr ⟨j, a, by simpa using ha, by rw [← hh]; congr 1; omega, he⟩

/-- A scaled point may become a pairing or a power by `d_em`.
    The deduction may rely on this enlargement only when every rule
    preserves the enlarged set, checked below. -/
def reachableRoot (hid : List (FunctionSymbolName × Nat)) (s t : RootSym) : Bool :=
  decide (s = t ∨ (isHid hid "pmult" 0 = true ∧ t = .fn "pmult" ∧
    (s = .fn "em" ∨ s = .fn "exp")))

theorem reachableRoot.refl (hid) (s : RootSym) : reachableRoot hid s s = true :=
  decide_eq_true (.inl rfl)

theorem reachableRoot.trans {hid} {s t u : RootSym}
    (hst : reachableRoot hid s t = true) (htu : reachableRoot hid t u = true) :
    reachableRoot hid s u = true := by
  simp only [reachableRoot, decide_eq_true_eq] at *
  rcases hst with rfl | ⟨hs, ht, hs'⟩
  · exact htu
  rcases htu with rfl | ⟨_,hu,_⟩ <;> exact .inr ⟨hs, by assumption, hs'⟩

def reachableItem (hid : List (FunctionSymbolName × Nat)) : RootSym ⊕ Var → RootSym ⊕ Var → Bool
  | .inl s, .inl t => reachableRoot hid s t
  | .inr x, .inr y => decide (x = y)
  | _, _ => false

theorem reachableItem.refl (hid) (e : RootSym ⊕ Var) : reachableItem hid e e = true := by
  cases e with
  | inl s => exact reachableRoot.refl hid s
  | inr x => simp [reachableItem]

/-- User-declared symbols named em or pmult retain their ordinary
    accessible arguments in signatures without the pairing builtin. -/
def NDSpec.hiddenFor (ND : NDSpec) (sig : Signature) :=
  if sig.bp then ND.hidden else ND.hidden.filter (fun (f,_) => !Signature.bpSyms.contains f)

/-- Each rule whose first conclusion is `KD(tc)` concludes, for each of its `KD` premises
    `KD(tp)`, a term whose root symbols and variables at the positions that the deduction's
    `hidden` does not hide are reachable from those of `tp` (`reachableItem`, `accItems`).
    Hidden argument positions must be invariant under the signature's symmetries. With no hidden position, a subterm `tc` of
    `tp` qualifies (`destrSub_of_destrSubTerm`). -/
def destrSub (ND : NDSpec) (T : Theory) : Bool :=
  hidFree (sigSyms T.sig) (ND.hiddenFor T.sig) &&
  (dgRules ND T).all (fun r =>
    match (r.rule.conclusions[0]?).bind kdArg with
    | some tc => r.rule.premises.all (fun q =>
        match kdArg q with
        | some tp => (accItems (ND.hiddenFor T.sig) tc).all (fun e => (accItems (ND.hiddenFor T.sig) tp).any (reachableItem (ND.hiddenFor T.sig) e))
        | none => true)
    | none => true)

/-- Each rule whose first conclusion is `KD(tc)` concludes a subterm of each of its `KD`
    premises `KD(tp)` (as written, below any function symbol): the condition for a deduction
    without hidden positions, a special case of `destrSub`. -/
def destrSubTerm (ND : NDSpec) (T : Theory) : Bool :=
  (dgRules ND T).all (fun r =>
    match (r.rule.conclusions[0]?).bind kdArg with
    | some tc => r.rule.premises.all (fun q =>
        match kdArg q with
        | some tp => Term.isSubF [] tc tp
        | none => true)
    | none => true)

theorem accItems_isSubF {s : TheoryTerm} :
    ∀ t : TheoryTerm, Term.isSubF [] s t = true → ∀ e ∈ accItems [] s, e ∈ accItems [] t := by
  intro t
  induction t using Term.ind' with
  | hvar x =>
    intro h e he
    simp only [Term.isSubF, beq_iff_eq] at h
    subst h; exact he
  | hconst c =>
    intro h e he
    simp only [Term.isSubF, beq_iff_eq] at h
    subst h; exact he
  | happ f args ih =>
    intro h e he
    simp only [Term.isSubF, Bool.or_eq_true, beq_iff_eq, List.any_eq_true, Bool.and_eq_true,
      Bool.not_eq_true'] at h
    rcases h with h | ⟨_, ⟨a, ha⟩, _, hs⟩
    · subst h; exact he
    · obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 ha
      simp only [accItems, List.mem_cons]
      exact .inr (mem_accItemsList.2 ⟨i, a, hi, rfl, ih a ha hs e he⟩)

/-- **The standard condition is a special case**: without hidden positions, a deduction whose
    destruction rules conclude subterms of their premises satisfies `destrSub`. -/
theorem destrSub_of_destrSubTerm {ND : NDSpec} {T : Theory} (hh : ND.hidden = [])
    (h : destrSubTerm ND T = true) : destrSub ND T = true := by
  unfold destrSub
  have hhid : ND.hiddenFor T.sig = [] := by simp [NDSpec.hiddenFor,hh]
  rw [hhid]
  simp only [hidFree, List.all_nil, Bool.true_and]
  refine List.all_eq_true.2 (fun r hr => ?_)
  have hd := List.all_eq_true.1 h r hr
  split
  · rename_i tc htc
    simp only [htc] at hd
    refine List.all_eq_true.2 (fun q hq => ?_)
    have hdq := List.all_eq_true.1 hd q hq
    split
    · rename_i tp htp
      simp only [htp] at hdq
      exact List.all_eq_true.2 (fun e he => List.any_eq_true.2
        ⟨e, accItems_isSubF tp hdq e he, reachableItem.refl _ e⟩)
    · rfl
  · rfl

theorem instC_kd {S : ACSyms} {ρ : Semantics.GSubst FN PN} {f : Semantics.Fact TheoryTerm} {m : Msg FN PN}
    (h : f.instC S ρ = ⟨"KD", true, [m]⟩) : ∃ t, f = kdFact t ∧ cn S (t.inst ρ) = m := by
  obtain ⟨n, p, args⟩ := f
  simp only [Semantics.Fact.instC, Semantics.Fact.mk.injEq] at h
  obtain ⟨rfl, rfl, hargs⟩ := h
  match args, hargs with
  | [t], hargs =>
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hargs
    exact ⟨t, rfl, hargs⟩

/-- `SubH hid a b`: `a` is a subterm of `b` at a position that `hid` does not hide. -/
inductive SubH {FN PN : Type} (hid : List (FunctionSymbolName × Nat)) : Msg FN PN → Msg FN PN → Prop
  | refl (a : Msg FN PN) : SubH hid a a
  | arg {a b : Msg FN PN} (f : FunctionSymbolName) {args : List (Msg FN PN)} {i : Nat} :
      args[i]? = some b → isHid hid f i = false → SubH hid a b → SubH hid a (.app f args)

mutual
/-- The root symbols of all subterms of all instances at the positions that `hid` does not
    hide, if they can be determined (not below a message variable; Tamarin's
    `possibleRootSyms`, which skips the exponent of `exp`). -/
def possRoots (hid : List (FunctionSymbolName × Nat)) : TheoryTerm → Option (List RootSym)
  | .var x => if x.sort = .msg ∨ x.sort = .nat then none else some [.lit x.sort]
  | .pub _ => some [.lit .pub]
  | .app f args => (possRootsList hid f 0 args).map (.fn f :: ·)
def possRootsList (hid : List (FunctionSymbolName × Nat)) (f : FunctionSymbolName) (i : Nat) :
    List TheoryTerm → Option (List RootSym)
  | [] => some []
  | t :: ts =>
    match (if isHid hid f i then some [] else possRoots hid t), possRootsList hid f (i + 1) ts with
    | some a, some b => some (a ++ b)
    | _, _ => none
end

/-- The root symbol of all instances, if it can be determined (Tamarin's `rootSym`). -/
def endRoot : TheoryTerm → Option RootSym
  | .var x => if x.sort = .msg ∨ x.sort = .nat then none else some (.lit x.sort)
  | .pub _ => some (.lit .pub)
  | .app f _ => some (.fn f)

theorem possRootsList_mem {hid : List (FunctionSymbolName × Nat)} {f : FunctionSymbolName} :
    ∀ {i : Nat} {l : List TheoryTerm} {L : List RootSym}, possRootsList hid f i l = some L →
      ∀ j a, l[j]? = some a → isHid hid f (i + j) = false →
        ∃ La, possRoots hid a = some La ∧ ∀ s ∈ La, s ∈ L
  | _, [], _, _, _, _, ha, _ => by simp at ha
  | i, b :: l, L, h, j, a, ha, hh => by
    unfold possRootsList at h
    split at h
    · rename_i x y hx hy
      cases h
      cases j with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at ha
        subst ha
        simp only [Nat.add_zero] at hh
        simp only [hh, Bool.false_eq_true, ↓reduceIte] at hx
        exact ⟨x, hx, fun s hs => List.mem_append_left _ hs⟩
      | succ j =>
        obtain ⟨La, hLa, hsub⟩ := possRootsList_mem hy j a (by simpa using ha)
          (by rw [← hh]; congr 1; omega)
        exact ⟨La, hLa, fun s hs => List.mem_append_right _ (hsub s hs)⟩
    · cases h

theorem sub_atom {FN PN : Type} {m a : Msg FN PN} (h : m.Sub a) (ha : ∀ f args, a ≠ .app f args) :
    m = a := by
  cases h with
  | refl => rfl
  | arg f _ _ => exact absurd rfl (ha f _)

theorem subH_atom {FN PN : Type} {hid : List (FunctionSymbolName × Nat)} {m a : Msg FN PN}
    (h : SubH hid m a) (ha : ∀ f args, a ≠ .app f args) : m = a := by
  cases h with
  | refl => rfl
  | arg f _ _ _ => exact absurd rfl (ha f _)

theorem possRoots_sound {sig : Signature} {hid : List (FunctionSymbolName × Nat)}
    {θ : Semantics.GSubst FN PN} (hθ : ∀ x : Var, InDomain sig x.sort (θ x)) :
    ∀ (t : TheoryTerm) (L : List RootSym), possRoots hid t = some L →
      ∀ m : Msg FN PN, SubH hid m (t.inst θ) → m.root ∈ L := by
  intro t
  induction t using Term.ind' with
  | hvar x =>
    intro L h m hm
    simp only [possRoots] at h
    split at h
    · cases h
    · rename_i hs
      cases h
      simp only [Term.inst_var, Term.inst_pub, Term.inst_app] at hm
      have hx := hθ x
      cases hxs : x.sort with
      | msg => exact absurd (.inl hxs) hs
      | nat => exact absurd (.inr hxs) hs
      | fresh =>
        rw [hxs] at hx
        obtain ⟨n, hn⟩ := hx
        rw [hn] at hm
        rw [subH_atom hm (fun _ _ h => by cases h)]
        simp [Msg.root]
      | pub =>
        rw [hxs] at hx
        obtain ⟨p, hp⟩ := hx
        rw [hp] at hm
        rw [subH_atom hm (fun _ _ h => by cases h)]
        simp [Msg.root]
  | hconst c =>
    intro L h m hm
    simp only [possRoots, Option.some.injEq] at h
    subst h
    simp only [Term.inst_var, Term.inst_pub, Term.inst_app] at hm
    rw [subH_atom hm (fun _ _ h => by cases h)]
    simp [Msg.root]
  | happ f args ih =>
    intro L h m hm
    simp only [possRoots, Option.map_eq_some_iff] at h
    obtain ⟨L', hL', rfl⟩ := h
    simp only [Term.inst_var, Term.inst_pub, Term.inst_app] at hm
    cases hm with
    | refl => simp [Msg.root]
    | arg _ hb hh hsub =>
      rw [List.getElem?_map, Option.map_eq_some_iff] at hb
      obtain ⟨a, ha, rfl⟩ := hb
      obtain ⟨La, hLa, hsubL⟩ := possRootsList_mem hL' _ a ha (by simpa using hh)
      exact List.mem_cons_of_mem _ (hsubL _ (ih a (List.mem_of_getElem? ha) La hLa m hsub))

theorem endRoot_sound {sig : Signature} {θ : Semantics.GSubst FN PN} (hθ : ∀ x : Var, InDomain sig x.sort (θ x)) :
    ∀ (t : TheoryTerm) (s : RootSym), endRoot t = some s → (t.inst θ).root = s
  | .var x, s, h => by
    simp only [endRoot] at h
    split at h
    · cases h
    · rename_i hs
      cases h
      simp only [Term.inst_var, Term.inst_pub, Term.inst_app]
      have hx := hθ x
      cases hxs : x.sort with
      | msg => exact absurd (.inl hxs) hs
      | nat => exact absurd (.inr hxs) hs
      | fresh => rw [hxs] at hx; obtain ⟨n, hn⟩ := hx; rw [hn]; rfl
      | pub => rw [hxs] at hx; obtain ⟨p, hp⟩ := hx; rw [hp]; rfl
  | .pub c, s, h => by
    simp only [endRoot, Option.some.injEq] at h
    subst h; simp [Term.inst_var, Term.inst_pub, Term.inst_app, Msg.root]
  | .app f args, s, h => by
    simp only [endRoot, Option.some.injEq] at h
    subst h; simp [Term.inst_var, Term.inst_pub, Term.inst_app, Msg.root]

omit [PubConst PN] in
/-- The canonical representative has the message's root. -/
theorem cn_root (S : ACSyms) : ∀ m : Msg FN PN, (cn S m).root = m.root
  | .fresh _ => by simp
  | .pub _ => by simp
  | .app f args => by
    obtain ⟨args', h, _⟩ := cnApp_root S f (args.map (cn S))
    rw [cn_app, h]; rfl

/-! ## The root symbols of the subterms of a message -/

/-- `s` is the root symbol of a subterm of `m` at a position that `hid` does not hide. -/
def HasRoot (hid : List (FunctionSymbolName × Nat)) (s : RootSym) (m : Msg FN PN) : Prop :=
  ∃ u : Msg FN PN, SubH hid u m ∧ u.root = s

section Roots

omit [PubConst PN]

variable {hid : List (FunctionSymbolName × Nat)}

theorem hasRoot_app {s : RootSym} {f : FunctionSymbolName} {args : List (Msg FN PN)} :
    HasRoot hid s (.app f args : Msg FN PN) ↔
      s = .fn f ∨ ∃ i a, args[i]? = some a ∧ isHid hid f i = false ∧ HasRoot hid s a := by
  constructor
  · rintro ⟨u, hu, rfl⟩
    cases hu with
    | refl => exact .inl rfl
    | arg _ hb hh hs => exact .inr ⟨_, _, hb, hh, _, hs, rfl⟩
  · rintro (rfl | ⟨i, a, ha, hh, u, hu, rfl⟩)
    · exact ⟨_, .refl _, rfl⟩
    · exact ⟨u, .arg f ha hh hu, rfl⟩

theorem exists_idx_vis {f : FunctionSymbolName} (hf : ∀ i, isHid hid f i = false)
    {P : Msg FN PN → Prop} {l : List (Msg FN PN)} :
    (∃ i a, l[i]? = some a ∧ isHid hid f i = false ∧ P a) ↔ ∃ a ∈ l, P a := by
  constructor
  · rintro ⟨i, a, ha, -, hp⟩
    exact ⟨a, List.mem_of_getElem? ha, hp⟩
  · rintro ⟨a, ha, hp⟩
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 ha
    exact ⟨i, a, hi, hf i, hp⟩

/-- For a symbol without hidden positions, as for `Term.Sub`. -/
theorem hasRoot_app_vis {s : RootSym} {f : FunctionSymbolName} (hf : ∀ i, isHid hid f i = false)
    {args : List (Msg FN PN)} :
    HasRoot hid s (.app f args : Msg FN PN) ↔ s = .fn f ∨ ∃ a ∈ args, HasRoot hid s a := by
  rw [hasRoot_app, exists_idx_vis hf]

theorem hasRoot_single {s : RootSym} {m : Msg FN PN} :
    (∀ x ∈ [m], HasRoot hid s x → HasRoot hid s m) ∧
      ∀ f : FunctionSymbolName, HasRoot hid s m → s = .fn f ∨ ∃ x ∈ [m], HasRoot hid s x :=
  ⟨fun x hx h => by cases List.mem_singleton.1 hx; exact h,
   fun _ h => .inr ⟨m, List.mem_singleton_self m, h⟩⟩

theorem hasRoot_foldAC_elim {s : RootSym} {f : FunctionSymbolName} (hf : ∀ i, isHid hid f i = false) :
    ∀ {l : List (Msg FN PN)}, l ≠ [] → HasRoot hid s (foldAC f l) →
      s = .fn f ∨ ∃ x ∈ l, HasRoot hid s x
  | [], h, _ => absurd rfl h
  | [x], _, h => .inr ⟨x, List.mem_cons_self, h⟩
  | x :: y :: r, _, h => by
    rw [foldAC_two, hasRoot_app_vis hf] at h
    rcases h with h | ⟨a, ha, hs⟩
    · exact .inl h
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl
      · exact .inr ⟨_, List.mem_cons_self, hs⟩
      · rcases hasRoot_foldAC_elim hf (l := y :: r) (by simp) hs with h | ⟨w, hw, hsw⟩
        · exact .inl h
        · exact .inr ⟨w, List.mem_cons_of_mem _ hw, hsw⟩

theorem hasRoot_foldAC_intro {s : RootSym} {f : FunctionSymbolName} (hf : ∀ i, isHid hid f i = false) :
    ∀ {l : List (Msg FN PN)} (x : Msg FN PN), x ∈ l → HasRoot hid s x → HasRoot hid s (foldAC f l)
  | [], _, hx, _ => by cases hx
  | [y], x, hx, h => by cases List.mem_singleton.1 hx; exact h
  | y :: z :: r, x, hx, h => by
    rw [foldAC_two, hasRoot_app_vis hf]
    rcases List.mem_cons.1 hx with rfl | hx
    · exact .inr ⟨_, List.mem_cons_self, h⟩
    · exact .inr ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, hasRoot_foldAC_intro hf x hx h⟩

theorem hasRoot_foldAC_root {f : FunctionSymbolName} :
    ∀ {l : List (Msg FN PN)}, 2 ≤ l.length → HasRoot hid (.fn f) (foldAC f l)
  | [], h => by simp at h
  | [_], h => by simp at h
  | x :: y :: r, _ => ⟨_, .refl _, rfl⟩

theorem hasRoot_unfoldAC {s : RootSym} {f : FunctionSymbolName} (hf : ∀ i, isHid hid f i = false) :
    ∀ m : Msg FN PN,
    (∀ x ∈ unfoldAC f m, HasRoot hid s x → HasRoot hid s m) ∧
      (HasRoot hid s m → s = .fn f ∨ ∃ x ∈ unfoldAC f m, HasRoot hid s x) := by
  intro m
  induction m using msg_ind with
  | hpub p =>
    have hu : unfoldAC f (.pub p : Msg FN PN) = [.pub p] := by simp [unfoldAC]
    rw [hu]; exact ⟨hasRoot_single.1, hasRoot_single.2 f⟩
  | hfresh n =>
    have hu : unfoldAC f (.fresh n : Msg FN PN) = [.fresh n] := by simp [unfoldAC]
    rw [hu]; exact ⟨hasRoot_single.1, hasRoot_single.2 f⟩
  | happ g args ih =>
    by_cases hc : g = f ∧ args.length = 2
    · obtain ⟨hgf, hl⟩ := hc
      subst hgf
      match args, hl, ih with
      | [a, b], _, ih =>
        rw [unfoldAC_bin]
        refine ⟨fun x hx h => (hasRoot_app_vis hf).2 (.inr ?_), fun h => ?_⟩
        · rcases List.mem_append.1 hx with hx | hx
          · exact ⟨a, by simp, (ih a (by simp)).1 x hx h⟩
          · exact ⟨b, by simp, (ih b (by simp)).1 x hx h⟩
        · rcases (hasRoot_app_vis hf).1 h with h | ⟨c, hc, hs⟩
          · exact .inl h
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
            rcases hc with rfl | rfl
            · rcases (ih _ (by simp)).2 hs with h | ⟨x, hx, hsx⟩
              · exact .inl h
              · exact .inr ⟨x, List.mem_append_left _ hx, hsx⟩
            · rcases (ih _ (by simp)).2 hs with h | ⟨x, hx, hsx⟩
              · exact .inl h
              · exact .inr ⟨x, List.mem_append_right _ hx, hsx⟩
    · have hu : unfoldAC f (.app g args : Msg FN PN) = [.app g args] := by simp [unfoldAC, hc]
      rw [hu]; exact ⟨hasRoot_single.1, hasRoot_single.2 f⟩

theorem hasRoot_cnApp {s : RootSym} (S : ACSyms)
    (hS : HiddenOk S hid)
    (f : FunctionSymbolName) (args : List (Msg FN PN)) :
    HasRoot hid s (cnApp S f args) ↔
      s = .fn f ∨ ∃ i a, args[i]? = some a ∧ isHid hid f i = false ∧ HasRoot hid s a := by
  classical
  unfold cnApp
  split
  · rename_i a b
    split
    · rename_i hac
      have hf : ∀ i, isHid hid f i = false := hS.1 f hac
      rw [exists_idx_vis hf]
      have hp := pickPerm_perm (unfoldAC f a ++ unfoldAC f b)
      have ha : 0 < (unfoldAC f a).length := List.length_pos_iff.2 (unfoldAC_ne_nil f a)
      have hb : 0 < (unfoldAC f b).length := List.length_pos_iff.2 (unfoldAC_ne_nil f b)
      generalize pickPerm (unfoldAC f a ++ unfoldAC f b) = q at hp ⊢
      have hlen : 2 ≤ q.length := by rw [hp.length_eq, List.length_append]; omega
      have hne : q ≠ [] := by intro h; rw [h] at hlen; simp at hlen
      constructor
      · intro h
        rcases hasRoot_foldAC_elim hf hne h with h | ⟨x, hx, hsx⟩
        · exact .inl h
        · rcases List.mem_append.1 (hp.mem_iff.1 hx) with hx | hx
          · exact .inr ⟨a, by simp, (hasRoot_unfoldAC hf a).1 x hx hsx⟩
          · exact .inr ⟨b, by simp, (hasRoot_unfoldAC hf b).1 x hx hsx⟩
      · have hroot : ∀ c : Msg FN PN, c ∈ unfoldAC f a ++ unfoldAC f b → HasRoot hid s c →
            HasRoot hid s (foldAC f q) := fun c hc h => hasRoot_foldAC_intro hf c (hp.mem_iff.2 hc) h
        rintro (h | ⟨c, hc, hs⟩)
        · rw [h]; exact hasRoot_foldAC_root hlen
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
          rcases hc with rfl | rfl
          · rcases (hasRoot_unfoldAC hf _).2 hs with h | ⟨x, hx, hsx⟩
            · rw [h]; exact hasRoot_foldAC_root hlen
            · exact hroot x (List.mem_append_left _ hx) hsx
          · rcases (hasRoot_unfoldAC hf _).2 hs with h | ⟨x, hx, hsx⟩
            · rw [h]; exact hasRoot_foldAC_root hlen
            · exact hroot x (List.mem_append_right _ hx) hsx
    · split
      · rename_i hc
        rcases hS.2 f hc with hf | ⟨h0,h1⟩
        · rw [exists_idx_vis hf, hasRoot_app_vis hf]
          exact ⟨fun h => h.imp id (fun ⟨x, hx, hs⟩ => ⟨x, (pickPerm_perm _).mem_iff.1 hx, hs⟩),
            fun h => h.imp id (fun ⟨x, hx, hs⟩ => ⟨x, (pickPerm_perm _).mem_iff.2 hx, hs⟩)⟩
        · have hidden (l : List (Msg FN PN)) (hl : l.length = 2) :
              ¬ ∃ i a, l[i]? = some a ∧ isHid hid f i = false ∧ HasRoot hid s a := by
            rintro ⟨i,x,hx,hi,-⟩
            obtain ⟨hlt,-⟩ := List.getElem?_eq_some_iff.1 hx
            have : i = 0 ∨ i = 1 := by omega
            rcases this with rfl | rfl <;> simp [h0,h1] at hi
          rw [hasRoot_app]
          simp only [hidden _ (pickPerm_perm [a,b]).length_eq, hidden [a,b] rfl]
      · exact hasRoot_app
  · exact hasRoot_app

/-- **A message and its canonical representative have subterms with the same root
    symbols** at the positions that `hid` does not hide, if hidden positions are invariant
    under the signature's symmetries. -/
theorem hasRoot_cn {s : RootSym} (S : ACSyms)
    (hS : HiddenOk S hid) : ∀ m : Msg FN PN,
    HasRoot hid s (cn S m) ↔ HasRoot hid s m := by
  intro m
  induction m using msg_ind with
  | hpub p => simp
  | hfresh k => simp
  | happ f args ih =>
    rw [cn_app, hasRoot_cnApp S hS, hasRoot_app]
    constructor
    · rintro (h | ⟨i, a, ha, hh, hs⟩)
      · exact .inl h
      · rw [List.getElem?_map, Option.map_eq_some_iff] at ha
        obtain ⟨b, hb, rfl⟩ := ha
        exact .inr ⟨i, b, hb, hh, (ih b (List.mem_of_getElem? hb)).1 hs⟩
    · rintro (h | ⟨i, b, hb, hh, hs⟩)
      · exact .inl h
      · exact .inr ⟨i, cn S b, by rw [List.getElem?_map, hb]; rfl, hh,
          (ih b (List.mem_of_getElem? hb)).2 hs⟩

theorem hasRoot_atom {s : RootSym} {m : Msg FN PN} (hm : ∀ f args, m ≠ .app f args) :
    HasRoot hid s m ↔ s = m.root := by
  constructor
  · rintro ⟨u, hu, rfl⟩
    rw [subH_atom hu hm]
  · rintro rfl; exact ⟨m, .refl _, rfl⟩

end Roots

/-- The root symbols of the accessible subterms of an instance of a term: those of the term
    as written (`accItems`), and those of the values of its accessible variables. -/
theorem hasRoot_inst {hid : List (FunctionSymbolName × Nat)} (ρ : Semantics.GSubst FN PN)
    (s : RootSym) : ∀ t : TheoryTerm,
    HasRoot hid s (t.inst ρ) ↔
      Sum.inl s ∈ accItems hid t ∨ ∃ x, Sum.inr x ∈ accItems hid t ∧ HasRoot hid s (ρ x) := by
  intro t
  induction t using Term.ind' with
  | hvar x =>
    simp only [Term.inst_var, accItems, List.mem_singleton, reduceCtorEq, false_or,
      Sum.inr.injEq, exists_eq_left]
  | hconst c =>
    simp only [Term.inst_pub, accItems, List.mem_singleton, Sum.inl.injEq, reduceCtorEq,
      false_and, exists_false, or_false]
    exact hasRoot_atom (fun _ _ h => by cases h)
  | happ f args ih =>
    simp only [Term.inst_app]
    rw [hasRoot_app]
    simp only [accItems, List.mem_cons, Sum.inl.injEq, reduceCtorEq, false_or, mem_accItemsList,
      Nat.zero_add]
    constructor
    · rintro (rfl | ⟨i, b, hb, hh, hs⟩)
      · exact .inl (.inl rfl)
      · rw [List.getElem?_map, Option.map_eq_some_iff] at hb
        obtain ⟨a, ha, rfl⟩ := hb
        rcases (ih a (List.mem_of_getElem? ha)).1 hs with h | ⟨x, hx, hxs⟩
        · exact .inl (.inr ⟨i, a, ha, hh, h⟩)
        · exact .inr ⟨x, ⟨i, a, ha, hh, hx⟩, hxs⟩
    · rintro ((rfl | ⟨i, a, ha, hh, h⟩) | ⟨x, ⟨i, a, ha, hh, hx⟩, hxs⟩)
      · exact .inl rfl
      · exact .inr ⟨i, _, by rw [List.getElem?_map, ha]; rfl, hh,
          (ih a (List.mem_of_getElem? ha)).2 (.inl h)⟩
      · exact .inr ⟨i, _, by rw [List.getElem?_map, ha]; rfl, hh,
          (ih a (List.mem_of_getElem? ha)).2 (.inr ⟨x, hx, hxs⟩)⟩

/-- An instance of a subterm is a subterm of the instance. -/
theorem Term.isSubF_inst {ρ : Semantics.GSubst FN PN} {s : TheoryTerm} :
    ∀ t : TheoryTerm, Term.isSubF [] s t = true → (s.inst ρ).Sub (t.inst ρ) := by
  intro t
  induction t using Term.ind' with
  | hvar x =>
    intro h
    simp only [Term.isSubF, beq_iff_eq] at h
    subst h; exact .refl _
  | hconst c =>
    intro h
    simp only [Term.isSubF, beq_iff_eq] at h
    subst h; exact .refl _
  | happ f args ih =>
    intro h
    simp only [Term.isSubF, Bool.or_eq_true, beq_iff_eq, List.any_eq_true, Bool.and_eq_true,
      Bool.not_eq_true'] at h
    rcases h with h | ⟨_, ⟨a, ha⟩, _, hs⟩
    · subst h; exact .refl _
    · simp only [Term.inst_var, Term.inst_pub, Term.inst_app]
      exact .arg f (List.mem_map.2 ⟨a, ha, rfl⟩) (ih a ha hs)

/-- Every accessible root at the end of a chain is reachable from some
    accessible root at the start. Canonicalization preserves accessibility
    (`hasRoot_cn`) and every adjacent pair of edges obeys `destrSub`. -/
theorem chain_roots {T : Theory} {dg : DGraph FN PN} (hdg : dg.IsDGMod ND T) (hds : destrSub ND T = true)
    {c p : Nat × Nat} (h : dg.Chain c p) :
    ∃ ms me, dg.conc c = some ⟨"KD", true, [ms]⟩ ∧ dg.prem p = some ⟨"KD", true, [me]⟩ ∧
      ∀ s, HasRoot (ND.hiddenFor T.sig) s me → ∃ t, reachableRoot (ND.hiddenFor T.sig) s t = true ∧ HasRoot (ND.hiddenFor T.sig) t ms := by
  unfold destrSub at hds
  rw [Bool.and_eq_true] at hds
  obtain ⟨hfree, hds⟩ := hds
  have hS := isHid_of_hidFree hfree
  induction h with
  | @edge c p m hc he =>
    obtain ⟨_, f, hc1, hp1⟩ := hdg.dg1 _ he
    rw [hc] at hc1
    cases hc1
    exact ⟨m, m, hc, hp1, fun s h => ⟨s, reachableRoot.refl _ _, h⟩⟩
  | @step c p j m hc he _ ih =>
    obtain ⟨ms, me, hcj, hp, hsub⟩ := ih
    obtain ⟨_, f, hc1, hp1⟩ := hdg.dg1 _ he
    rw [hc] at hc1
    cases hc1
    -- node `j` instantiates a rule with first conclusion `KD(tc)` and first premise `KD(tp)`
    simp only [DGraph.conc, Option.bind_eq_some_iff] at hcj
    obtain ⟨g, hg, hg0⟩ := hcj
    simp only [DGraph.prem, Option.bind_eq_some_iff] at hp1
    obtain ⟨g', hg', hgu⟩ := hp1
    rw [hg] at hg'
    cases hg'
    obtain ⟨r, hr, ρ, _, hgr⟩ := hdg.inst _ (List.mem_of_getElem? hg)
    rw [hgr] at hg0 hgu
    simp only [NRule.instC, List.getElem?_map, Option.map_eq_some_iff] at hg0 hgu
    obtain ⟨fc, hfc, hfce⟩ := hg0
    obtain ⟨fq, hfq, hfqe⟩ := hgu
    obtain ⟨tc, rfl, htc⟩ := instC_kd hfce
    obtain ⟨tp, rfl, htp⟩ := instC_kd hfqe
    have hd := List.all_eq_true.1 hds r hr
    simp only [hfc, Option.bind_some, kdArg, kdFact] at hd
    have hq := List.all_eq_true.1 hd _ (List.mem_of_getElem? hfq)
    simp only [kdFact] at hq
    have hincl : ∀ e ∈ accItems (ND.hiddenFor T.sig) tc,
        ∃ d ∈ accItems (ND.hiddenFor T.sig) tp, reachableItem (ND.hiddenFor T.sig) e d = true :=
      fun e he => List.any_eq_true.1 (List.all_eq_true.1 hq e he)
    refine ⟨m, me, hc, hp, fun s hs => ?_⟩
    obtain ⟨t, hst, h1⟩ := hsub s hs
    rw [← htc, hasRoot_cn _ hS, hasRoot_inst] at h1
    rcases h1 with h1 | ⟨x, hx, hxs⟩
    · obtain ⟨_ | u, hu, htu⟩ := hincl _ h1
      · refine ⟨_, reachableRoot.trans hst htu, ?_⟩
        rw [← htp, hasRoot_cn _ hS, hasRoot_inst]
        exact .inl hu
      · cases htu
    · obtain ⟨_ | y, hy, hxy⟩ := hincl _ hx
      · cases hxy
      · have hxy' : x = y := of_decide_eq_true hxy
        subst y
        refine ⟨t, hst, ?_⟩
        rw [← htp, hasRoot_cn _ hS, hasRoot_inst]
        exact .inr ⟨x, hy, hxs⟩

/-- A chain `c ⇝ p` from `KD(ts)` to `KD(te)` where the root symbol of `te` is unreachable
    from those of the subterms of `ts` at the positions that `hid` does not hide: no case. `hid` is
    the deduction's `NDSpec.hidden` and `ds` is `destrSub ND T`, computed once per check. -/
def impossibleChainStep (hid : List (FunctionSymbolName × Nat)) (ds : Bool) (c p : NodePos)
    (Γ : System) : Option (List System) :=
  match Γ.nodes.find? (·.id == c.1), Γ.nodes.find? (·.id == p.1) with
  | some nc, some np =>
    match (nc.conclusions[c.2]?).bind kdArg, (np.premises[p.2]?).bind kdArg with
    | some ts, some te =>
      match possRoots hid ts, endRoot te with
      | some L, some s =>
        if (c, p) ∈ Γ.chains ∧ ds = true ∧ L.any (reachableRoot hid s) = false then some [] else none
      | _, _ => none
    | _, _ => none
  | _, _ => none

theorem impossibleChainStep_complete {T : Theory} {hid : List (FunctionSymbolName × Nat)}
    {ds : Bool} {c p : NodePos} {Γ : System}
    {Γs : List System} (hhid : hid = (ND.hiddenFor T.sig)) (hds : ds = destrSub ND T)
    (h : impossibleChainStep hid ds c p Γ = some Γs) :
    Complete FN PN ND T Γ Γs := by
  subst hds hhid
  intro dg θ hM
  unfold impossibleChainStep at h
  split at h
  · rename_i nc np hnc hnp
    have hncm : nc ∈ Γ.nodes := List.mem_of_find?_eq_some hnc
    have hncid : nc.id = c.1 := by simpa using List.find?_some hnc
    have hnpm : np ∈ Γ.nodes := List.mem_of_find?_eq_some hnp
    have hnpid : np.id = p.1 := by simpa using List.find?_some hnp
    split at h
    · rename_i ts te hts hte
      split at h
      · rename_i L s hL hs
        split at h
        · rename_i hc
          obtain ⟨hcp, hds, hsL⟩ := hc
          have hS : HiddenOk (sigSyms T.sig) (ND.hiddenFor T.sig) := by
            unfold destrSub at hds
            exact isHid_of_hidFree (Bool.and_eq_true _ _ ▸ hds).1
          simp only [Option.bind_eq_some_iff] at hts hte
          obtain ⟨fc, hfc, hfck⟩ := hts
          obtain ⟨fp, hfp, hfpk⟩ := hte
          have hfc' := kdArg_spec hfck
          have hfp' := kdArg_spec hfpk
          subst hfc' hfp'
          obtain ⟨k, l, hk, hl, hch⟩ := hM.holds.chains _ hcp
          obtain ⟨ms, me, hcm, hpm, hsub⟩ := chain_roots hM.normal.toIsDGMod hds hch
          obtain ⟨kc, hkc, hgc⟩ := hM.holds.nodes nc hncm
          obtain ⟨kp, hkp, hgp⟩ := hM.holds.nodes np hnpm
          rw [hncid] at hkc; rw [hnpid] at hkp
          have := atNode_inj hk hkc; subst this
          have := atNode_inj hl hkp; subst this
          have hcm' : dg.conc (k, c.2) = some ((kdFact ts).instC (sigSyms T.sig) θ.msg) := by
            simp [DGraph.conc, hgc, Node.inst, List.getElem?_map, hfc]
          have hpm' : dg.prem (l, p.2) = some ((kdFact te).instC (sigSyms T.sig) θ.msg) := by
            simp [DGraph.prem, hgp, Node.inst, List.getElem?_map, hfp]
          rw [hcm] at hcm'; rw [hpm] at hpm'
          simp only [Option.some.injEq, kdFact, Semantics.Fact.instC, Semantics.Fact.mk.injEq,
            List.map_cons, List.map_nil, List.cons.injEq, and_true, true_and] at hcm' hpm'
          rw [hcm', hpm'] at hsub
          have hr : HasRoot (ND.hiddenFor T.sig) s (cn (sigSyms T.sig) (te.inst θ.msg)) :=
            ⟨_, .refl _, by rw [cn_root, endRoot_sound hM.sorts te s hs]⟩
          obtain ⟨t, hst, ht⟩ := hsub s hr
          obtain ⟨v, hv, hvr⟩ := (hasRoot_cn (sigSyms T.sig) hS _).1 ht
          have := possRoots_sound hM.sorts ts L hL v hv
          rw [hvr] at this
          have : L.any (reachableRoot (ND.hiddenFor T.sig) s) = true := List.any_eq_true.2 ⟨t, this, hst⟩
          rw [this] at hsL
          cases hsL
        · cases h
      · cases h
    · cases h
  · cases h

/-! ## Terms in normal form (N1) -/

/-- A step in a subterm is a step of the term. -/
theorem _root_.Tamarin.Semantics.Term.Sub.step' {FN PN : Type} {R : List Equation} {a b : Msg FN PN}
    (h : a.Sub b) {a' : Msg FN PN} (hs : Step R a a') : ∃ b', Step R b b' := by
  induction h with
  | refl => exact ⟨_, hs⟩
  | arg f hb _ ih =>
    obtain ⟨b', hb'⟩ := ih
    obtain ⟨pre, post, rfl⟩ := List.append_of_mem hb
    exact ⟨_, .arg f pre post hb'⟩

/-- The instance of an equation's pattern as a term. -/
theorem toTerm_inst_gen (ρ : Semantics.GSubst FN PN) : ∀ p : EquationTerm,
    p.toTerm.inst ρ = p.inst (fun n => ρ ⟨s!"x.{n}", .msg⟩) := by
  intro p
  induction p using EquationTerm.ind with
  | hvar n => simp only [EquationTerm.toTerm_var, Term.inst_var, EquationTerm.inst_var]
  | happ f ps ih =>
    simp only [EquationTerm.toTerm_app, Term.inst_app, EquationTerm.inst_app, List.map_map,
      Semantics.Term.app.injEq, true_and]
    exact List.map_congr_left (fun p hp => ih p hp)

/-! ## Subterms modulo the axioms -/

/-- The arguments of the nested applications of `f` at the top of `v` that remain after
    removing those of `t`, each up to `eq`, as one term `f(f(r₁, r₂), …)`: none if an argument
    of `t` is missing or none remains. -/
def acRest (eq : TheoryTerm → TheoryTerm → Bool) (f : FunctionSymbolName) (t v : TheoryTerm) :
    Option TheoryTerm :=
  match (Term.flatN f eqvDepth t).foldlM (fun l a => removeBy eq a l) (Term.flatN f eqvDepth v) with
  | some (r :: rs) => some (rs.foldl (fun b a => .app f [b, a]) r)
  | _ => none

/-- `t`, an application of an AC symbol `f` of `S`, takes part of the arguments of `v` under
    `f`: `v` is equal modulo the axioms of `S` to `f(t, r)`, where `r` collects the others
    (`acRest`). -/
def Term.acExt (S : ACSyms) (t v : TheoryTerm) : Bool :=
  match t with
  | .app f _ => S.ac.contains f &&
      match acRest (Term.eqv S) f t v with
      | some r => Term.eqv S v (.app f [t, r])
      | none => false
  | _ => false

/-- **`t` is a subterm of `v` modulo the axioms of `S`**: a subterm of `v` is equal to `t`
    modulo the axioms (`Term.eqv`), or has `t` among the arguments of an AC symbol
    (`Term.acExt`). Without AC and commutative symbols, `Term.isSub`. -/
def Term.acSub (S : ACSyms) (t : TheoryTerm) : TheoryTerm → Bool
  | v@(.var _) => Term.eqv S t v
  | v@(.pub _) => Term.eqv S t v
  | v@(.app _ args) => Term.eqv S t v || Term.acExt S t v ||
      args.attach.any (fun ⟨a, _⟩ => Term.acSub S t a)

section ACSub

variable {S : ACSyms} {AC R : List Equation}

theorem Term.acExt_sound {t v : TheoryTerm} (h : Term.acExt S t v = true) :
    ∃ f r, Term.eqv S v (.app f [t, r]) = true := by
  unfold Term.acExt at h
  split at h
  · rename_i f _
    simp only [Bool.and_eq_true] at h
    obtain ⟨_, h⟩ := h
    split at h
    · exact ⟨f, _, h⟩
    · cases h
  · cases h

/-- **A subterm modulo the axioms of a message in normal form modulo the axioms is in normal
    form modulo the axioms.** -/
theorem Term.acSub_irr (hax : ACAxioms S AC) (ρ : Semantics.GSubst FN PN) {t : TheoryTerm} :
    ∀ v : TheoryTerm, Term.acSub S t v = true → IrreducibleMod AC R (v.inst ρ) →
      IrreducibleMod AC R (t.inst ρ) := by
  have heqv : ∀ v : TheoryTerm, Term.eqv S t v = true → IrreducibleMod AC R (v.inst ρ) →
      IrreducibleMod AC R (t.inst ρ) := fun v h hv =>
    hv.congr (Semantics.EqE.symm (Term.eqv_sound hax ρ h))
  intro v
  induction v using Term.ind' with
  | hvar x => intro h hv; exact heqv _ (by simpa only [Term.acSub] using h) hv
  | hconst c => intro h hv; exact heqv _ (by simpa only [Term.acSub] using h) hv
  | happ f args ih =>
    intro h hv
    simp only [Term.acSub, Bool.or_eq_true, List.any_eq_true] at h
    rcases h with (h | h) | ⟨⟨a, ha⟩, _, hs⟩
    · exact heqv _ h hv
    · obtain ⟨g, r, he⟩ := Term.acExt_sound h
      have hv' := hv.congr (Term.eqv_sound hax ρ he)
      simp only [Term.inst_app, List.map_cons, List.map_nil] at hv'
      exact hv'.arg (by simp)
    · simp only [Term.inst_app] at hv
      exact ih a ha hs (hv.arg (List.mem_map.2 ⟨a, ha, rfl⟩))

end ACSub

/-- **Non-normal term**: a term of the node `i` has the subterm `t` modulo the axioms
    (`Term.acSub`), equal modulo the axioms to an instance (by `σ`) of the left side of the
    rewriting rule `k`: no normal dependency graph has such a node. -/
def nonNormalStep (T : Theory) (i : TimepointVar) (t : TheoryTerm) (k : Nat) (σ : Subst)
    (Γ : System) : Option (List System) :=
  if (∃ n ∈ Γ.nodes, n.id = i ∧ ∃ f ∈ n.premises ++ n.actions ++ n.conclusions,
        ∃ a ∈ f.args, Term.acSub (sigSyms T.sig) t a = true) ∧
      (∃ r, T.sig.rewriteRules[k]? = some r ∧
        Term.eqv (sigSyms T.sig) t (r.lhs.toTerm.substF σ.app) = true) then some []
  else none

theorem nonNormalStep_complete {T : Theory} {i : TimepointVar} {t : TheoryTerm} {k : Nat}
    {σ : Subst} {Γ : System} {Γs : List System} (h : nonNormalStep T i t k σ Γ = some Γs) :
    Complete FN PN ND T Γ Γs := by
  intro dg θ hM
  unfold nonNormalStep at h
  split at h
  · rename_i hc
    obtain ⟨⟨n, hn, _, f, hf, a, ha, hsub⟩, r, hr, ht⟩ := hc
    obtain ⟨j, _, hg⟩ := hM.holds.nodes n hn
    have hgmem : n.inst (sigSyms T.sig) θ.msg ∈ dg.nodes := List.mem_of_getElem? hg
    have hirr : IrreducibleMod T.sig.acEquations T.sig.rewriteRules
        (cn (sigSyms T.sig) (a.inst θ.msg)) := by
      refine hM.normal.n1 _ hgmem (f.instC (sigSyms T.sig) θ.msg) ?_ _ ?_
      · simp only [Node.inst, ← List.map_append]
        exact List.mem_map_of_mem hf
      · simp only [Semantics.Fact.instC]
        exact List.mem_map_of_mem ha
    have hirr' : IrreducibleMod T.sig.acEquations T.sig.rewriteRules (a.inst θ.msg) :=
      hirr.congr (Semantics.EqE.symm (eqE_cn (sigAxioms T.sig) _))
    have hred := ((Term.acSub_irr (sigAxioms T.sig) θ.msg a hsub hirr').congr
      (Term.eqv_sound (sigAxioms T.sig) θ.msg ht)).irreducible
    rw [Term.inst_comp, toTerm_inst_gen] at hred
    exact absurd (Step.root (List.mem_of_getElem? hr) _) (hred _)
  · cases h

end Tamarin.Cert
