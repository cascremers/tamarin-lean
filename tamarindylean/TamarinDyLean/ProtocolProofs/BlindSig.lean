/-
  Equations that the label theory of `Labels.lean` does not know (design document §14 item 37,
  D200, D201): blind signatures, and equations over generic symbols.

  The blind signatures of `post17`'s Chaum, FOO and Okamoto models and of `csf18-xor`'s Chaum
  have, besides `checksign(S(m, k), pk(k)) = m` (role `recSig`) and `unblind(B(m, r), r) = m`,
  the `[convergent]` equation

      unblind(S(B(m, r), k), r) = S(m, k)

  that no role of `Labels.lean` knows (`KnownEqs` fails). The signature `S` keeps the role
  `recSig` (it has its message's label). The blinding `B` has the role `transp` (as a pair: the meet
  of the labels of `m` and `r`), or, when the blinding factor `r` must stay secret, the role
  `ibe P M Q` with symbols `P`, `M`, `Q` that the theory does not use (D200): `B(m, r)` is then
  public, and its invariant asks that `m` is publishable (`r` is no identity-based key). Either
  way the equation keeps publishability if the protocol's signature predicate is closed under
  unblinding with a publishable factor (`BlindDropAt`): a predicate that holds for `B(m, r)` holds
  for `m`. This is the protocol's obligation, as the closure of the public Diffie-Hellman powers is
  (D69). With the role `ibe`, `unblind(B(m, r), r) = m` is handled here too.

  An equation whose left-hand side has only generic symbols below its root (no builtin's symbol,
  no role, not private), whose right-hand side has only generic symbols, and whose right-hand
  side's variables occur on the left keeps publishability as well (D201): the arguments of a
  generic node are publishable when the node is, and a generic node of publishable arguments is
  publishable. Okamoto's trapdoor commitments are such equations.

  Nothing in `Labels.lean` changes: the theory's signature without these equations
  (`Signature.keep`) must be known to the label theory (`KnownEqs`), and the attacker's
  applications on the full signature are those of the reduced one, unless a dropped equation
  rewrites first (`app_keep`).
-/
import TamarinDyLean.ProtocolProofs.Labels

set_option linter.unusedSectionVars false

namespace Tamarin

open Semantics

open DY

/-! ## Matching and instantiation -/

section Match

variable [Bytes.Def] [Bytes.Has AppF] [Bytes.Has Literal.BytesPart.Functor] [Bytes.Has Random.BytesPart.Functor]

/-- `s'` extends `s`: every bound variable keeps its value. -/
def SubstExt (s s' : Subst) : Prop := ∀ n v, s.lookup n = some v → s'.lookup n = some v

theorem SubstExt.trans {s1 s2 s3 : Subst} (h1 : SubstExt s1 s2) (h2 : SubstExt s2 s3) : SubstExt s1 s3 :=
  fun n v h => h2 n v (h1 n v h)

theorem SubstExt.refl (s : Subst) : SubstExt s s := fun _ _ h => h

mutual
theorem matchEquationTerm_ext : ∀ (p : EquationTerm) {b : Bytes} {s s' : Subst}, matchEquationTerm p b s = some s' → SubstExt s s'
  | .var n, b, s, s', h => by
    rcases matchEquationTerm_var h with ⟨-, rfl⟩ | ⟨hn, rfl⟩
    · exact SubstExt.refl _
    · intro m v hm
      simp only [List.lookup_cons]
      split
      · next he => simp only [beq_iff_eq] at he; subst he; rw [hn] at hm; cases hm
      · exact hm
  | .app g ps, b, s, s', h => by
    obtain ⟨xs, -, hxs⟩ := matchEquationTerm_app h
    exact matchEquationTerms_ext ps hxs
theorem matchEquationTerms_ext : ∀ (ps : List EquationTerm) {xs : List Bytes} {s s' : Subst},
    matchEquationTerms ps xs s = some s' → SubstExt s s'
  | [], [], s, s', h => by rw [matchEquationTerms_nil h]; exact SubstExt.refl _
  | [], _ :: _, _, _, h => by simp [matchEquationTerms] at h
  | _ :: _, [], _, _, h => by simp [matchEquationTerms] at h
  | p :: ps, x :: xs, s, s', h => by
    obtain ⟨s1, h1, h2⟩ := matchEquationTerms_cons h
    exact (matchEquationTerm_ext p h1).trans (matchEquationTerms_ext ps h2)
end

mutual
/-- **Matching is sound**: the matched value is the instance of the pattern, under every extension
    of the substitution that matching built. -/
theorem matchEquationTerm_sound : ∀ (p : EquationTerm) {b : Bytes} {s s' : Subst}, matchEquationTerm p b s = some s' →
    ∀ s'', SubstExt s' s'' → instEquationTerm s'' p = b
  | .var n, b, s, s', h, s'', he => by
    have hl : s'.lookup n = some b := by
      rcases matchEquationTerm_var h with ⟨hn, rfl⟩ | ⟨-, rfl⟩
      · exact hn
      · simp
    simp [instEquationTerm, he n b hl]
  | .app g ps, b, s, s', h, s'', he => by
    obtain ⟨xs, rfl, hxs⟩ := matchEquationTerm_app h
    simp only [instEquationTerm]
    rw [matchEquationTerms_sound ps hxs s'' he]
theorem matchEquationTerms_sound : ∀ (ps : List EquationTerm) {xs : List Bytes} {s s' : Subst},
    matchEquationTerms ps xs s = some s' → ∀ s'', SubstExt s' s'' → instEquationTerms s'' ps = xs
  | [], [], _, _, _, _, _ => rfl
  | [], _ :: _, _, _, h, _, _ => by simp [matchEquationTerms] at h
  | _ :: _, [], _, _, h, _, _ => by simp [matchEquationTerms] at h
  | p :: ps, x :: xs, s, s', h, s'', he => by
    obtain ⟨s1, h1, h2⟩ := matchEquationTerms_cons h
    simp only [instEquationTerms]
    rw [matchEquationTerm_sound p h1 s'' ((matchEquationTerms_ext ps h2).trans he), matchEquationTerms_sound ps h2 s'' he]
end

/-- A rewrite at the root: the arguments are an instance of the left-hand side's arguments, and the
    result the same instance of the right-hand side. -/
theorem rewrite_sound {g : String} {ps : List EquationTerm} {rhs : EquationTerm} {f : String} {args : List Bytes} {b : Bytes}
    (h : Equation.rewrite? ⟨.app g ps, rhs⟩ f args = some b) :
    g = f ∧ ∃ s, args = instEquationTerms s ps ∧ b = instEquationTerm s rhs := by
  simp only [Equation.rewrite?] at h
  split at h
  · next hg =>
    obtain ⟨s, hs, rfl⟩ := Option.map_eq_some_iff.1 h
    exact ⟨hg, s, (matchEquationTerms_sound ps hs s (SubstExt.refl _)).symm, rfl⟩
  · cases h

end Match

/-! ## Blind-signature equations, and the equations this module handles -/

/-- A blind-signature equation `d(S(B(m, r), k), r) = S(m, k)`, with its symbols `(S, B)`. -/
def Semantics.Equation.blindSig? (r : Equation) : Option (String × String) :=
  match r with
  | ⟨.app _ [.app S [.app B [.var 0, .var 1], .var 2], .var 1], .app S' [.var 0, .var 2]⟩ =>
    if S = S' then some (S, B) else none
  | _ => none

theorem Semantics.Equation.blindSig?_eq {r : Equation} {S B : String} (h : r.blindSig? = some (S, B)) :
    ∃ d, r = ⟨.app d [.app S [.app B [.var 0, .var 1], .var 2], .var 1], .app S [.var 0, .var 2]⟩ := by
  unfold Equation.blindSig? at h
  split at h
  · next d S0 B0 S' =>
    split at h
    · next he =>
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      subst he
      exact ⟨d, rfl⟩
    · cases h
  · cases h

/-- An unblinding equation `d(B(m, r), r) = m`, with its blinding `B`. -/
def Semantics.Equation.unblind? (r : Equation) : Option String :=
  match r with
  | ⟨.app _ [.app B [.var 0, .var 1], .var 1], .var 0⟩ => some B
  | _ => none

theorem Semantics.Equation.unblind?_eq {r : Equation} {B : String} (h : r.unblind? = some B) :
    ∃ d, r = ⟨.app d [.app B [.var 0, .var 1], .var 1], .var 0⟩ := by
  unfold Equation.unblind? at h
  split at h
  · next d B0 => simp only [Option.some.injEq] at h; subst h; exact ⟨d, rfl⟩
  · cases h

/-- A message-revealing signature check with the key first, `d(pk(k), c(k, m)) = m`, with its
    signature `c` (StatVerif's `check_getmsg(pk(xsk), sign(xsk, xm)) = xm`). -/
def Semantics.Equation.revSig? (r : Equation) : Option String :=
  match r with
  | ⟨.app _ [.app "pk" [.var 0], .app c [.var 0, .var 1]], .var 1⟩ => some c
  | _ => none

theorem Semantics.Equation.revSig?_eq {r : Equation} {c : String} (h : r.revSig? = some c) :
    ∃ d, r = ⟨.app d [.app "pk" [.var 0], .app c [.var 0, .var 1]], .var 1⟩ := by
  unfold Equation.revSig? at h
  split at h
  · next d c0 => simp only [Option.some.injEq] at h; subst h; exact ⟨d, rfl⟩
  · cases h

/-- The blindings of a signature's blind-signature equations. -/
def Semantics.Signature.blindSyms (sig : Signature) : List String :=
  sig.rules.filterMap fun r => r.blindSig?.map Prod.snd

theorem Semantics.Signature.mem_blindSyms {sig : Signature} {r : Equation} (hr : r ∈ sig.rules) {S B : String}
    (h : r.blindSig? = some (S, B)) : B ∈ sig.blindSyms :=
  List.mem_filterMap.2 ⟨r, hr, by simp [h]⟩

/-- The signature with the equations that satisfy `p` only. -/
def Semantics.Signature.keep (sig : Signature) (p : Equation → Bool) : Signature :=
  { sig with rules := sig.rules.filter p }

theorem findSome?_filter {α β : Type _} (g : α → Option β) (q : α → Bool) :
    ∀ (rs : List α), rs.findSome? g = (rs.filter q).findSome? g ∨
      ∃ r ∈ rs, q r = false ∧ ∃ b, g r = some b ∧ rs.findSome? g = some b
  | [] => .inl rfl
  | r :: rs => by
    cases hg : g r with
    | some b =>
      cases hq : q r with
      | true => left; simp [hg, hq]
      | false => right; exact ⟨r, List.mem_cons_self .., hq, b, hg, by simp [hg]⟩
    | none =>
      have e : (r :: rs).findSome? g = rs.findSome? g := by simp [hg]
      rcases findSome?_filter g q rs with h | ⟨r', hr', hq', b, hg', hb⟩
      · left
        rw [e, h]
        cases hq : q r <;> simp [hq, hg]
      · right; exact ⟨r', List.mem_cons_of_mem _ hr', hq', b, hg', by rw [e, hb]⟩

section App

variable [Bytes.Def] [Bytes.Has AppF] [Bytes.Has Literal.BytesPart.Functor] [Bytes.Has Random.BytesPart.Functor]

/-- **`app` on the full signature**: as on the signature with the equations that satisfy `p`, unless
    an equation that does not rewrites first. -/
theorem app_keep (sig : Signature) (p : Equation → Bool) (f : String) (args : List Bytes) :
    Tamarin.app sig f args = Tamarin.app (sig.keep p) f args ∨
      ∃ r ∈ sig.rules, p r = false ∧ r.rewrite? f args = some (Tamarin.app sig f args) := by
  unfold Tamarin.app
  simp only [Signature.keep]
  by_cases h1 : (sig.multiset && decide (f = "union")) = true
  · simp only [h1, ↓reduceIte]; exact .inl trivial
  by_cases h2 : (sig.dh && Signature.dhSyms.contains f) = true
  · simp only [h1, h2, Bool.false_eq_true, ↓reduceIte]; exact .inl trivial
  by_cases h3 : (sig.dh && sig.bp && Signature.bpSyms.contains f) = true
  · simp only [h1, h2, h3, Bool.false_eq_true, ↓reduceIte]; exact .inl trivial
  by_cases h4 : (sig.xor && decide (f = "xor")) = true
  · simp only [h1, h2, h3, h4, Bool.false_eq_true, ↓reduceIte]; exact .inl trivial
  simp only [h1, h2, h3, h4, Bool.false_eq_true, ↓reduceIte]
  rcases findSome?_filter (fun r => r.rewrite? f args) p sig.rules with h | ⟨r, hr, hq, b, hg, hb⟩
  · left; rw [h]; rfl
  · right; rw [hb]; exact ⟨r, hr, hq, hg⟩

/-- The rewrite of a blind-signature equation. -/
theorem rewrite_blindSig {d S B f : String} {args : List Bytes} {b : Bytes}
    (h : Equation.rewrite? ⟨.app d [.app S [.app B [.var 0, .var 1], .var 2], .var 1], .app S [.var 0, .var 2]⟩
      f args = some b) :
    ∃ m r k, args = [node S [node B [m, r], k], r] ∧ b = node S [m, k] := by
  obtain ⟨-, s, rfl, rfl⟩ := rewrite_sound h
  exact ⟨_, _, _, rfl, rfl⟩

/-- The rewrite of an unblinding equation. -/
theorem rewrite_unblind {d B f : String} {args : List Bytes} {b : Bytes}
    (h : Equation.rewrite? ⟨.app d [.app B [.var 0, .var 1], .var 1], .var 0⟩ f args = some b) :
    ∃ m r, args = [node B [m, r], r] ∧ b = m := by
  obtain ⟨-, s, rfl, rfl⟩ := rewrite_sound h
  exact ⟨_, _, rfl, rfl⟩

/-- The rewrite of a signature check with the key first. -/
theorem rewrite_revSig {d c f : String} {args : List Bytes} {b : Bytes}
    (h : Equation.rewrite? ⟨.app d [.app "pk" [.var 0], .app c [.var 0, .var 1]], .var 1⟩ f args = some b) :
    ∃ k m, args = [node "pk" [k], node c [k, m]] ∧ b = m := by
  obtain ⟨-, s, rfl, rfl⟩ := rewrite_sound h
  exact ⟨_, _, rfl, rfl⟩

end App

section Checks

variable [AppRoles]

/-- A generic symbol: not a builtin's, no role, not private (the meet of its arguments' labels). -/
def symGeneric (f : String) : Bool :=
  !(reserved.contains f) && AppRoles.role f == none && AppRoles.priv f == false

mutual
/-- The variables of a pattern (structural, so that `decide` evaluates it). -/
def equationTermVars : EquationTerm → List Nat
  | .var n => [n]
  | .app _ ps => equationTermsVars ps
def equationTermsVars : List EquationTerm → List Nat
  | [] => []
  | p :: ps => equationTermVars p ++ equationTermsVars ps
end

theorem equationTermsVars_eq : ∀ ps : List EquationTerm, equationTermsVars ps = ps.flatMap equationTermVars
  | [] => rfl
  | p :: ps => by simp [equationTermsVars, equationTermsVars_eq ps]

theorem equationTermVars_app (g : String) (ps : List EquationTerm) : equationTermVars (.app g ps) = ps.flatMap equationTermVars := by
  simp [equationTermVars, equationTermsVars_eq]

theorem equationTermVars_var (n : Nat) : equationTermVars (.var n) = [n] := rfl

mutual
/-- A pattern of generic symbols. -/
def equationTermGeneric : EquationTerm → Bool
  | .var _ => true
  | .app g ps => symGeneric g && equationTermsGeneric ps
def equationTermsGeneric : List EquationTerm → Bool
  | [] => true
  | p :: ps => equationTermGeneric p && equationTermsGeneric ps
end

/-- An equation over generic symbols (D201): below the root of its left-hand side and in its
    right-hand side only generic symbols, and the right-hand side's variables occur on the left. -/
def Semantics.Equation.genericB (r : Equation) : Bool :=
  match r.lhs with
  | .app _ ps => equationTermsGeneric ps && equationTermGeneric r.rhs && (equationTermVars r.rhs).all fun n => (equationTermsVars ps).contains n
  | .var _ => false

mutual
/-- `q` is `p`, or a pattern reached from `p` through arguments of generic symbols. -/
def reachG (q : EquationTerm) : EquationTerm → Bool
  | .var n => EquationTerm.beq (.var n) q
  | .app g ps => EquationTerm.beq (.app g ps) q || (symGeneric g && reachGs q ps)
def reachGs (q : EquationTerm) : List EquationTerm → Bool
  | [] => false
  | p :: ps => reachG q p || reachGs q ps
end

/-- A subterm equation through generic symbols (D201): its right-hand side is reached from an
    argument of its left-hand side through arguments of generic symbols (StatVerif's
    `convertpcs(zsk, pcs(sign(xsk, xc), ypk, pk(zsk))) = sign(xsk, xc)`, with `pcs` generic). -/
def Semantics.Equation.subtermB (r : Equation) : Bool :=
  match r.lhs with
  | .app _ ps => reachGs r.rhs ps
  | .var _ => false

/-- A blinding with the role `ibe P M Q` for generic symbols `P`, `M`, `Q` (D200). -/
def ibeBlindB (B : String) : Bool :=
  !(reserved.contains B) && match AppRoles.role B with
    | some (.ibe P M Q) => symGeneric P && symGeneric M && symGeneric Q
    | _ => false

/-- A blinding with the role `sencR` (D202): symmetric encryption under its factor. -/
def sencBlindB (B : String) : Bool := !(reserved.contains B) && AppRoles.role B == some .sencR

/-- The equations that this module handles: blind signatures (with `S` of role `recSig` and `B` of
    role `transp`, an `ibe` blinding or a `sencR` blinding), unblinding with an `ibe` or `sencR`
    blinding, signature checks with the key first (role `recSigR`), and equations over generic
    symbols. -/
def Semantics.Equation.extraB (r : Equation) : Bool :=
  match r.blindSig? with
  | some (S, B) => AppRoles.role S == some .recSig && !(reserved.contains S) &&
      ((AppRoles.role B == some .transp && !(reserved.contains B)) || ibeBlindB B || sencBlindB B)
  | none =>
    match r.unblind? with
    | some B => ibeBlindB B || sencBlindB B || r.genericB
    | none =>
      match r.revSig? with
      | some c => (AppRoles.role c == some .recSigR && !(reserved.contains c)) || r.genericB
      | none => r.genericB || r.subtermB

/-- The rules this module handles do not stay in the reduced signature. -/
abbrev keepB (r : Equation) : Bool := !r.extraB

end Checks

/-! ## The attacker's applications keep publishability -/

section Attacker

variable [Bytes.Def] [Bytes.Has AppF] [Bytes.Has Literal.BytesPart.Functor] [Bytes.Has Random.BytesPart.Functor]
variable [ExecTrace.Def] [ProofTrace.Def] [AppPreds] [AppRoles]
variable [Bytes.Invariants.Def] [Bytes.Invariants.Has App.invariants] [Bytes.Invariants.Lawful]

theorem symGeneric_eq {f : String} (h : symGeneric f = true) :
    f ∉ reserved ∧ AppRoles.role f = none ∧ AppRoles.priv f = false := by
  simp only [symGeneric, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  exact ⟨fun hm => by simp_all, h2, h3⟩

theorem shape_generic {f : String} (h : symGeneric f = true) (args : List Bytes) : shape f args = .other := by
  obtain ⟨hr, hn, hp⟩ := symGeneric_eq h
  unfold shape
  split <;> simp_all [reserved, destructors, Signature.dhSyms]

theorem generic_not_dest {f : String} (h : symGeneric f = true) : f ∉ destructors := fun hm =>
  (symGeneric_eq h).1 (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hm)))

theorem generic_not_pk {f : String} (h : symGeneric f = true) : f ≠ "pk" := fun he =>
  (symGeneric_eq h).1 (by subst he; simp [reserved])

/-- The arguments of a publishable generic node are publishable. -/
theorem generic_args_pub {tr : ProofTrace} {f : String} {args : List Bytes} (h : symGeneric f = true)
    (hp : (node f args).Publishable tr) : ∀ a ∈ args, a.Publishable tr :=
  node_args_publishable (generic_not_dest h) (shape_generic h args) (generic_not_pk h) hp

/-- A generic node of publishable arguments is publishable. -/
theorem generic_node_pub {tr : ProofTrace} {f : String} {args : List Bytes} (h : symGeneric f = true)
    (ha : ∀ a ∈ args, a.Publishable tr) : (node f args).Publishable tr :=
  node_publishable ha (.inr (symGeneric_eq h).2.2)

/-- An `ibe` blinding of a publishable factor reveals its message: `m` is publishable if `B(m, r)`
    is invariant and `r` is publishable. -/
theorem ibe_msg_pub {tr : ProofTrace} {B : String} (hB : ibeBlindB B = true) {m r : Bytes}
    (hi : (node B [m, r]).Invariant tr) (hr : r.Publishable tr) : m.Publishable tr := by
  simp only [ibeBlindB, Bool.and_eq_true, Bool.not_eq_true'] at hB
  obtain ⟨hBr, hB⟩ := hB
  have hBr' : B ∉ reserved := fun hm => by simp_all
  split at hB
  · next P M Q hrole =>
    simp only [Bool.and_eq_true] at hB
    obtain ⟨⟨hP, hM⟩, hQ⟩ := hB
    rw [node_Invariant, shape_role hrole hBr'] at hi
    have hmi := hi.1 m (by simp)
    have h2 := hi.2
    simp only [roleShape, invExtra] at h2
    cases hk : ibeKey? P M Q r with
    | none => rw [hk] at h2; exact h2
    | some k =>
      rw [hk] at h2
      obtain ⟨a, msk, rfl, rfl⟩ := ibeKey?_some hk
      rcases h2.2 with ⟨hf, -⟩ | hp
      · have hPa := generic_args_pub hP hr
        have ha := hPa a (by simp)
        have hmsk := generic_args_pub hM (hPa (node M [msk]) (by simp)) msk (by simp)
        have hQ' := generic_node_pub hQ (args := [a, msk]) (by
          intro x hx
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl
          · exact ha
          · exact hmsk)
        exact ⟨hmi, Label.canFlow_trans _ _ _ _ hf hQ'.2⟩
      · exact hp
  · cases hB

/-- A `sencR` blinding under a publishable factor reveals its message: `m` is publishable if `B(m, r)`
    is invariant and `r` is publishable. -/
theorem senc_msg_pub {tr : ProofTrace} {B : String} (hB : sencBlindB B = true) {m r : Bytes}
    (hi : (node B [m, r]).Invariant tr) (hr : r.Publishable tr) : m.Publishable tr := by
  simp only [sencBlindB, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hB
  obtain ⟨hBr, hrole⟩ := hB
  have hBr' : B ∉ reserved := fun hm => by simp_all
  rw [node_Invariant, shape_role hrole hBr'] at hi
  have hmi := hi.1 m (by simp)
  have h2 := hi.2
  simp only [roleShape, invExtra] at h2
  rcases h2 with ⟨hf, -⟩ | ⟨hp, -⟩
  · exact ⟨hmi, Label.canFlow_trans _ _ _ _ hf hr.2⟩
  · exact hp

theorem equationTermsGeneric_mem : ∀ {ps : List EquationTerm}, equationTermsGeneric ps = true → ∀ {q : EquationTerm}, q ∈ ps → equationTermGeneric q = true
  | [], _, _, hq => by cases hq
  | p :: ps, h, q, hq => by
    simp only [equationTermsGeneric, Bool.and_eq_true] at h
    rcases List.mem_cons.1 hq with rfl | hq
    · exact h.1
    · exact equationTermsGeneric_mem h.2 hq

theorem instEquationTerm_mem (s : Subst) : ∀ {ps : List EquationTerm} {q : EquationTerm}, q ∈ ps → instEquationTerm s q ∈ instEquationTerms s ps
  | [], _, hq => by cases hq
  | p :: ps, q, hq => by
    rcases List.mem_cons.1 hq with rfl | hq
    · simp [instEquationTerms]
    · simp only [instEquationTerms]; exact List.mem_cons_of_mem _ (instEquationTerm_mem s hq)

/-- Matching a generic pattern against a publishable value binds publishable values. -/
theorem generic_vars_pub {tr : ProofTrace} (s : Subst) :
    ∀ (p : EquationTerm), equationTermGeneric p = true → (instEquationTerm s p).Publishable tr → ∀ n ∈ equationTermVars p, (instEquationTerm s (.var n)).Publishable tr := by
  intro p
  induction p using EquationTerm.ind with
  | hvar n =>
    intro _ h m hm
    simp only [equationTermVars_var, List.mem_singleton] at hm
    subst hm; exact h
  | happ g ps ih =>
    intro hg h n hn
    simp only [equationTermGeneric, Bool.and_eq_true] at hg
    simp only [instEquationTerm] at h
    simp only [equationTermVars_app, List.mem_flatMap] at hn
    obtain ⟨q, hq, hnq⟩ := hn
    have hargs := generic_args_pub hg.1 h
    have hqg := equationTermsGeneric_mem hg.2 hq
    have hqm := instEquationTerm_mem s hq
    exact ih q hq hqg (hargs _ hqm) n hnq

/-- A generic pattern whose variables are bound to publishable values has a publishable instance. -/
theorem generic_inst_pub {tr : ProofTrace} (s : Subst) :
    ∀ (p : EquationTerm), equationTermGeneric p = true → (∀ n ∈ equationTermVars p, (instEquationTerm s (.var n)).Publishable tr) →
      (instEquationTerm s p).Publishable tr := by
  intro p
  induction p using EquationTerm.ind with
  | hvar n => intro _ h; exact h n (by simp [equationTermVars_var])
  | happ g ps ih =>
    intro hg h
    simp only [equationTermGeneric, Bool.and_eq_true] at hg
    simp only [instEquationTerm]
    refine generic_node_pub hg.1 ?_
    have hgs := hg.2
    have hv : ∀ q ∈ ps, ∀ n ∈ equationTermVars q, (instEquationTerm s (.var n)).Publishable tr := by
      intro q hq n hn
      exact h n (by simp only [equationTermVars_app, List.mem_flatMap]; exact ⟨q, hq, hn⟩)
    clear h hg
    induction ps with
    | nil => intro a ha; simp [instEquationTerms] at ha
    | cons p ps ihp =>
      simp only [equationTermsGeneric, Bool.and_eq_true] at hgs
      intro a ha
      simp only [instEquationTerms, List.mem_cons] at ha
      rcases ha with rfl | ha
      · exact ih p (by simp) hgs.1 (hv p (by simp))
      · exact ihp (fun q hq => ih q (List.mem_cons_of_mem _ hq)) hgs.2
          (fun q hq => hv q (List.mem_cons_of_mem _ hq)) a ha

/-- The rewrite of an equation over generic symbols keeps publishability. -/
theorem rewrite_generic_pub {tr : ProofTrace} {r : Equation} (hg : r.genericB = true) {f : String}
    {args : List Bytes} {b : Bytes} (hrw : r.rewrite? f args = some b) (h : ∀ a ∈ args, a.Publishable tr) :
    b.Publishable tr := by
  rcases r with ⟨lhs, rhs⟩
  cases lhs using EquationTerm.cases with
  | var n => simp [Equation.genericB] at hg
  | app d ps =>
    simp only [Equation.genericB, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at hg
    obtain ⟨⟨hps, hrhs⟩, hvars⟩ := hg
    obtain ⟨-, s, rfl, rfl⟩ := rewrite_sound hrw
    refine generic_inst_pub s rhs hrhs (fun n hn => ?_)
    obtain ⟨q, hq, hnq⟩ := List.mem_flatMap.1 (equationTermsVars_eq ps ▸ hvars n hn)
    have hqg := equationTermsGeneric_mem hps hq
    have hqm := instEquationTerm_mem s hq
    exact generic_vars_pub s q hqg (h _ hqm) n hnq

mutual
theorem reachG_pub {tr : ProofTrace} (s : Subst) (q : EquationTerm) :
    ∀ (p : EquationTerm), reachG q p = true → (instEquationTerm s p).Publishable tr → (instEquationTerm s q).Publishable tr
  | .var n, h, hp => by
    simp only [reachG] at h
    rw [← EquationTerm.eq_of_beq h]; exact hp
  | .app g ps, h, hp => by
    simp only [reachG, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with h | ⟨hg, h⟩
    · rw [← EquationTerm.eq_of_beq h]; exact hp
    · simp only [instEquationTerm] at hp
      exact reachGs_pub s q ps h (generic_args_pub hg hp)
theorem reachGs_pub {tr : ProofTrace} (s : Subst) (q : EquationTerm) :
    ∀ (ps : List EquationTerm), reachGs q ps = true → (∀ a ∈ instEquationTerms s ps, a.Publishable tr) → (instEquationTerm s q).Publishable tr
  | [], h, _ => by simp [reachGs] at h
  | p :: ps, h, hp => by
    simp only [reachGs, Bool.or_eq_true] at h
    rcases h with h | h
    · exact reachG_pub s q p h (hp _ (by simp [instEquationTerms]))
    · exact reachGs_pub s q ps h (fun a ha => hp a (by simp only [instEquationTerms]; exact List.mem_cons_of_mem _ ha))
end

/-- The rewrite of a subterm equation through generic symbols keeps publishability. -/
theorem rewrite_subterm_pub {tr : ProofTrace} {r : Equation} (hg : r.subtermB = true) {f : String}
    {args : List Bytes} {b : Bytes} (hrw : r.rewrite? f args = some b) (h : ∀ a ∈ args, a.Publishable tr) :
    b.Publishable tr := by
  rcases r with ⟨lhs, rhs⟩
  cases lhs using EquationTerm.cases with
  | var n => simp [Equation.subtermB] at hg
  | app d ps =>
    simp only [Equation.subtermB] at hg
    obtain ⟨-, s, rfl, rfl⟩ := rewrite_sound hrw
    exact reachGs_pub s rhs ps hg h

/-- **The protocol's obligation for blind signatures** (D200): a signature predicate that holds for a
    blinded message `B(m, r)` holds for `m`, when `r` is publishable. -/
def BlindDropAt (B : String) (tr : ProofTrace) : Prop :=
  ∀ (k : Bytes) (u : Usage) (m r : Bytes), AppPreds.signPredK k u (node B [m, r]) tr → r.Publishable tr →
    AppPreds.signPredK k u m tr

/-- **Applying a function symbol to publishable values gives a publishable value**, for a signature
    whose equations are known (`KnownEqs`) except for those this module handles (`Equation.extraB`),
    given the protocol's closure of its signature predicates under unblinding (`BlindDropAt`). -/
theorem app_publishable_extra {sig : Signature} (hb : KnownEqs (sig.keep keepB))
    {tr : ProofTrace} (hdropB : ∀ B ∈ sig.blindSyms, BlindDropAt B tr) (f : String) (args : List Bytes)
    (h : ∀ a ∈ args, a.Publishable tr)
    (hpriv : f ∈ reserved ∨ AppRoles.priv f = false)
    (hdrop : sig.dh = false ∨ DHDropAt tr) (hpt : AppPreds.ptPub = none ∨ BPDropAt tr) :
    (Tamarin.app sig f args).Publishable tr := by
  rcases app_keep sig keepB f args with he | ⟨r, hr, hq, hrw⟩
  · rw [he]; exact app_publishable hb f args h hpriv hdrop hpt
  · have hx : r.extraB = true := by simpa [keepB] using hq
    unfold Equation.extraB at hx
    cases hsb : r.blindSig? with
    | some SB =>
      obtain ⟨S, B⟩ := SB
      rw [hsb] at hx
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true'] at hx
      obtain ⟨⟨hS, hSr⟩, hB⟩ := hx
      have hSr' : S ∉ reserved := fun hm => by simp_all
      obtain ⟨d, rfl⟩ := Equation.blindSig?_eq hsb
      obtain ⟨m, rr, k, rfl, hres⟩ := rewrite_blindSig hrw
      rw [hres]
      -- `S(B(m, r), k)` is publishable, and so is `r`
      obtain ⟨hi, hl⟩ := h (node S [node B [m, rr], k]) (by simp)
      have hr' := h rr (by simp)
      rw [node_label, labelRule_recSig hS hSr'] at hl
      rw [node_Invariant, shape_role hS hSr'] at hi
      have hBi := hi.1 (node B [m, rr]) (by simp)
      have hki := hi.1 k (by simp)
      -- so `m` is publishable
      have hm : m.Publishable tr := by
        rcases hB with (⟨hBt, hBr⟩ | hB) | hB
        · have hBr' : B ∉ reserved := fun hm => by simp_all
          have hBp : (node B [m, rr]).Publishable tr := ⟨hBi, hl⟩
          have hBs : shape B [m, rr] = .other := by rw [shape_role hBt hBr']; rfl
          have hBd : B ∉ destructors := fun hm =>
            hBr' (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hm)))
          have hBpk : B ≠ "pk" := fun he => hBr' (by subst he; simp [reserved])
          exact node_args_publishable hBd hBs hBpk hBp m (by simp)
        · exact ibe_msg_pub hB hBi hr'
        · exact senc_msg_pub hB hBi hr'
      refine ⟨(node_Invariant S [m, k] tr).2 ⟨?_, ?_⟩, ?_⟩
      · intro a ha
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl
        · exact hm.1
        · exact hki
      · rw [shape_role hS hSr']
        have h2 := hi.2
        simp only [roleShape, invExtra] at h2 ⊢
        rcases h2 with hp | hp
        · exact .inl (hdropB B (Signature.mem_blindSyms hr hsb) k _ m rr hp hr')
        · exact .inr hp
      · rw [node_label, labelRule_recSig hS hSr']; exact hm.2
    | none =>
      rw [hsb] at hx
      simp only at hx
      cases hub : r.unblind? with
      | some B =>
        rw [hub] at hx
        simp only [Bool.or_eq_true] at hx
        rcases hx with (hB | hB) | hg
        · obtain ⟨d, rfl⟩ := Equation.unblind?_eq hub
          obtain ⟨m, rr, rfl, hres⟩ := rewrite_unblind hrw
          rw [hres]
          exact ibe_msg_pub hB (h _ (by simp)).1 (h rr (by simp))
        · obtain ⟨d, rfl⟩ := Equation.unblind?_eq hub
          obtain ⟨m, rr, rfl, hres⟩ := rewrite_unblind hrw
          rw [hres]
          exact senc_msg_pub hB (h _ (by simp)).1 (h rr (by simp))
        · exact rewrite_generic_pub hg hrw h
      | none =>
        rw [hub] at hx
        simp only at hx
        cases hrs : r.revSig? with
        | some c =>
          rw [hrs] at hx
          simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hx
          rcases hx with ⟨hc, hcr⟩ | hg
          · have hcr' : c ∉ reserved := fun hm => by simp_all
            obtain ⟨d, rfl⟩ := Equation.revSig?_eq hrs
            obtain ⟨k, m, rfl, hres⟩ := rewrite_revSig hrw
            rw [hres]
            -- `c(k, m)` has `m`'s label, and `m`'s invariant is among its arguments'
            obtain ⟨hi, hl⟩ := h (node c [k, m]) (by simp)
            rw [node_Invariant] at hi
            refine ⟨hi.1 m (by simp), ?_⟩
            have hd : ¬ (c ∈ destructors ∨ c = "pk") := by
              rintro (hm | rfl)
              · exact hcr' (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hm)))
              · exact hcr' (by simp [reserved])
            rw [node_label] at hl
            unfold labelRule at hl
            simp only [hd, ↓reduceIte, shape_role hc hcr'] at hl
            exact hl
          · exact rewrite_generic_pub hg hrw h
        | none =>
          rw [hrs] at hx
          simp only [Bool.or_eq_true] at hx
          rcases hx with hg | hg
          · exact rewrite_generic_pub hg hrw h
          · exact rewrite_subterm_pub hg hrw h

/-- **The attacker's applications keep publishability**, for a signature with equations that this
    module handles (D200, D201), given the protocol's closure of its signature predicates. -/
theorem App.attackerPublishable_extra [Trace.Invariant.Def] [DHDrop] [BPDrop] {sig : Signature}
    (hb : KnownEqs (sig.keep keepB))
    (hdropB : ∀ tr : ProofTrace, tr.Invariant → ∀ B ∈ sig.blindSyms, BlindDropAt B tr)
    (hac : sig.ac = [] := by rfl) :
    Bytes.publishable_of_attackerKnows.Part (App.attackerKnows sig) :=
  App.attackerPublishable_of_app (fun tr hinv f args hpub hargs =>
    have hpub' : (sig.keep keepB).isPublic f args.length = true := by
      simpa [Signature.isPublic, Signature.keep] using hpub
    app_publishable_extra hb (hdropB tr hinv) f args hargs
      (.inr (hb.priv_of_public hpub')) (.inr (DHDrop.pf tr hinv)) (BPDrop.pf tr hinv)) hac

end Attacker

end Tamarin
