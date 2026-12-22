/-
  A secrecy invariant for the builtins (design document §14, item 20).

  Fix a set `Sec` of secret random values. A value is safe (`Safe Sec`) if it contains no
  secret, except where no equation can extract it:
  * inside `senc(m, k)` or `aenc(m, pk(k))` with a secret key `k`;
  * inside `h(…)`, `pk(…)` and `sign(…)`, from which no equation extracts an argument;
  * as the key of `revealSign(m, k)`, from which `getMessage` extracts only `m`.
  If everything sent is safe, everything the attacker knows is safe (`knows_safe`): its
  derivations keep safety (`Safe.app_sig`). Decrypting a protected `senc(m, k)` or
  `aenc(m, pk(k))` needs `k`, which is not safe; `verify` and `revealVerify` give `true`.
  A secret is not safe, so the attacker never knows it.

  This covers the signatures whose equations are those of the builtins `pairing`,
  `symmetric-encryption`, `asymmetric-encryption`, `signing` and `revealing-signing`
  (`builtinRules`), with any further function symbols without equations. User-defined
  equations need their own case.
-/
import TamarinDyLean.Traces.Knows
import TamarinDyLean.Equations.Normalise

set_option linter.unusedSectionVars false

namespace Tamarin

open Semantics

open DY

/-! ## Matching the builtins' equations -/

section Matching

variable [Bytes.Def] [Bytes.Has AppF]
variable [Bytes.Has Literal.BytesPart.Functor] [Bytes.Has Random.BytesPart.Functor]

/-- A value that reads as an application is the node of its symbol and arguments
    (`eq_node_of_view'`, under the name that the label theory uses). -/
theorem eq_node_of_view {b : Bytes} {x : AppF Bytes} (h : b.view? AppF = some x) : b = node x.sym x.args :=
  eq_node_of_view' h

theorem matchEquationTerm_app {g : String} {ps : List EquationTerm} {b : Bytes} {s s' : Subst}
    (h : matchEquationTerm (.app g ps) b s = some s') : ∃ xs, b = node g xs ∧ matchEquationTerms ps xs s = some s' := by
  simp only [matchEquationTerm] at h
  cases hv : b.view? AppF with
  | none => simp [hv] at h
  | some x =>
    simp only [hv] at h
    split at h
    · next hs => exact ⟨x.args, by rw [eq_node_of_view hv, hs], h⟩
    · simp at h

theorem matchEquationTerm_var {n : Nat} {b : Bytes} {s s' : Subst} (h : matchEquationTerm (.var n) b s = some s') :
    (s.lookup n = some b ∧ s' = s) ∨ (s.lookup n = none ∧ s' = (n, b) :: s) := by
  simp only [matchEquationTerm] at h
  cases hl : s.lookup n with
  | none => simp only [hl, Option.some.injEq] at h; exact .inr ⟨rfl, h.symm⟩
  | some b' =>
    simp only [hl] at h
    split at h
    · next he => simp only [Option.some.injEq] at h; exact .inl ⟨by rw [he], h.symm⟩
    · simp at h

theorem matchEquationTerms_cons {p : EquationTerm} {ps : List EquationTerm} {b : Bytes} {bs : List Bytes} {s s' : Subst}
    (h : matchEquationTerms (p :: ps) (b :: bs) s = some s') : ∃ s1, matchEquationTerm p b s = some s1 ∧ matchEquationTerms ps bs s1 = some s' := by
  simp only [matchEquationTerms] at h
  cases h1 : matchEquationTerm p b s with
  | none => simp [h1] at h
  | some s1 => simp only [h1, Option.bind_some] at h; exact ⟨s1, rfl, h⟩

theorem matchEquationTerms_length : ∀ {ps : List EquationTerm} {bs : List Bytes} {s s' : Subst},
    matchEquationTerms ps bs s = some s' → ps.length = bs.length
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, _, h => by simp [matchEquationTerms] at h
  | _ :: _, [], _, _, h => by simp [matchEquationTerms] at h
  | _ :: _, _ :: _, _, _, h => by
    obtain ⟨s1, -, h2⟩ := matchEquationTerms_cons h
    simp [matchEquationTerms_length h2]

theorem matchEquationTerms_nil {s s' : Subst} (h : matchEquationTerms [] [] s = some s') : s' = s := by
  simp only [matchEquationTerms, Option.some.injEq] at h; exact h.symm

/-- Matching `g(x0, x1)` from the empty substitution. -/
theorem match_two {g : String} {b : Bytes} {s : Subst} (h : matchEquationTerm (.app g [.var 0, .var 1]) b [] = some s) :
    ∃ x y, b = node g [x, y] ∧ s = [(1, y), (0, x)] := by
  obtain ⟨xs, rfl, hxs⟩ := matchEquationTerm_app h
  have hl := matchEquationTerms_length hxs
  match xs, hl, hxs with
  | [x, y], _, hxs =>
    obtain ⟨s1, h1, h2⟩ := matchEquationTerms_cons hxs
    obtain ⟨s2, h3, h4⟩ := matchEquationTerms_cons h2
    obtain rfl := matchEquationTerms_nil h4
    rcases matchEquationTerm_var h1 with ⟨hl1, -⟩ | ⟨-, rfl⟩
    · simp at hl1
    rcases matchEquationTerm_var h3 with ⟨hl3, -⟩ | ⟨-, rfl⟩
    · simp [List.lookup] at hl3
    exact ⟨x, y, rfl, rfl⟩

variable {f : String} {args : List Bytes} {b : Bytes}

/-- `fst(pair(x, y)) = x` and `snd(pair(x, y)) = y`. -/
theorem rewrite_proj {g : String} {i : Nat} (hi : i = 0 ∨ i = 1)
    (h : Equation.rewrite? ⟨.app g [.app "pair" [.var 0, .var 1]], .var i⟩ f args = some b) :
    ∃ x y, args = [node "pair" [x, y]] ∧ (b = x ∨ b = y) := by
  simp only [Equation.rewrite?] at h
  split at h
  · obtain ⟨s, hs, rfl⟩ := Option.map_eq_some_iff.1 h
    have hl := matchEquationTerms_length hs
    match args, hl, hs with
    | [c], _, hs =>
      obtain ⟨s1, h1, h2⟩ := matchEquationTerms_cons hs
      obtain rfl := matchEquationTerms_nil h2
      obtain ⟨x, y, rfl, rfl⟩ := match_two h1
      refine ⟨x, y, rfl, ?_⟩
      rcases hi with rfl | rfl
      · exact .inl (by simp [instEquationTerm, List.lookup])
      · exact .inr (by simp [instEquationTerm, List.lookup])
  · simp at h

/-- `getMessage(revealSign(x, y)) = x`. -/
theorem rewrite_getMessage
    (h : Equation.rewrite? ⟨.app "getMessage" [.app "revealSign" [.var 0, .var 1]], .var 0⟩ f args = some b) :
    ∃ x y, args = [node "revealSign" [x, y]] ∧ b = x := by
  simp only [Equation.rewrite?] at h
  split at h
  · obtain ⟨s, hs, rfl⟩ := Option.map_eq_some_iff.1 h
    have hl := matchEquationTerms_length hs
    match args, hl, hs with
    | [c], _, hs =>
      obtain ⟨s1, h1, h2⟩ := matchEquationTerms_cons hs
      obtain rfl := matchEquationTerms_nil h2
      obtain ⟨x, y, rfl, rfl⟩ := match_two h1
      exact ⟨x, y, rfl, by simp [instEquationTerm, List.lookup]⟩
  · simp at h

/-- `sdec(senc(m, k), k) = m`. -/
theorem rewrite_sdec
    (h : Equation.rewrite? ⟨.app "sdec" [.app "senc" [.var 0, .var 1], .var 1], .var 0⟩ f args = some b) :
    ∃ m k, args = [node "senc" [m, k], k] ∧ b = m := by
  simp only [Equation.rewrite?] at h
  split at h
  · obtain ⟨s, hs, rfl⟩ := Option.map_eq_some_iff.1 h
    have hl := matchEquationTerms_length hs
    match args, hl, hs with
    | [c, key], _, hs =>
      obtain ⟨s1, h1, h2⟩ := matchEquationTerms_cons hs
      obtain ⟨s2, h3, h4⟩ := matchEquationTerms_cons h2
      obtain rfl := matchEquationTerms_nil h4
      obtain ⟨m, k, rfl, rfl⟩ := match_two h1
      rcases matchEquationTerm_var h3 with ⟨hl3, rfl⟩ | ⟨hl3, -⟩
      · simp [List.lookup] at hl3
        subst hl3
        exact ⟨m, k, rfl, by simp [instEquationTerm, List.lookup]⟩
      · simp [List.lookup] at hl3
  · simp at h

/-- `adec(aenc(m, pk(k)), k) = m`. -/
theorem rewrite_adec
    (h : Equation.rewrite? ⟨.app "adec" [.app "aenc" [.var 0, .app "pk" [.var 1]], .var 1], .var 0⟩ f args = some b) :
    ∃ m k, args = [node "aenc" [m, node "pk" [k]], k] ∧ b = m := by
  simp only [Equation.rewrite?] at h
  split at h
  · obtain ⟨s, hs, rfl⟩ := Option.map_eq_some_iff.1 h
    have hl := matchEquationTerms_length hs
    match args, hl, hs with
    | [c, key], _, hs =>
      obtain ⟨s1, h1, h2⟩ := matchEquationTerms_cons hs
      obtain ⟨s2, h3, h4⟩ := matchEquationTerms_cons h2
      obtain rfl := matchEquationTerms_nil h4
      -- `aenc(x0, pk(x1))`
      obtain ⟨xs, rfl, hxs⟩ := matchEquationTerm_app h1
      have hl1 := matchEquationTerms_length hxs
      match xs, hl1, hxs with
      | [m, d], _, hxs =>
        obtain ⟨t1, g1, g2⟩ := matchEquationTerms_cons hxs
        obtain ⟨t2, g3, g4⟩ := matchEquationTerms_cons g2
        obtain rfl := matchEquationTerms_nil g4
        rcases matchEquationTerm_var g1 with ⟨hl4, -⟩ | ⟨-, rfl⟩
        · simp at hl4
        obtain ⟨ys, rfl, hys⟩ := matchEquationTerm_app g3
        have hl2 := matchEquationTerms_length hys
        match ys, hl2, hys with
        | [k], _, hys =>
          obtain ⟨t3, g5, g6⟩ := matchEquationTerms_cons hys
          obtain rfl := matchEquationTerms_nil g6
          rcases matchEquationTerm_var g5 with ⟨hl5, -⟩ | ⟨-, rfl⟩
          · simp [List.lookup] at hl5
          rcases matchEquationTerm_var h3 with ⟨hl3, rfl⟩ | ⟨hl3, -⟩
          · simp [List.lookup] at hl3
            subst hl3
            exact ⟨m, k, rfl, by simp [instEquationTerm, List.lookup]⟩
          · simp [List.lookup] at hl3
  · simp at h

/-- An equation whose right-hand side is the constant `true` gives `true`. -/
theorem rewrite_true {lhs : EquationTerm} (h : Equation.rewrite? ⟨lhs, .app "true" []⟩ f args = some b) :
    b = node "true" [] := by
  simp only [Equation.rewrite?] at h
  split at h
  · split at h
    · obtain ⟨s, -, rfl⟩ := Option.map_eq_some_iff.1 h
      simp [instEquationTerm, instEquationTerms]
    · simp at h
  · simp at h

/-- The equations of the builtins. -/
def builtinRules : List Equation :=
  Signature.pairing.rules ++ Signature.symmetricEncryption.rules ++ Signature.asymmetricEncryption.rules ++
    Signature.signing.rules ++ Signature.revealingSigning.rules

theorem mem_builtinRules {r : Equation} (h : r ∈ builtinRules) :
    r = ⟨.app "fst" [.app "pair" [.var 0, .var 1]], .var 0⟩ ∨
    r = ⟨.app "snd" [.app "pair" [.var 0, .var 1]], .var 1⟩ ∨
    r = ⟨.app "sdec" [.app "senc" [.var 0, .var 1], .var 1], .var 0⟩ ∨
    r = ⟨.app "adec" [.app "aenc" [.var 0, .app "pk" [.var 1]], .var 1], .var 0⟩ ∨
    r = ⟨.app "verify" [.app "sign" [.var 0, .var 1], .var 0, .app "pk" [.var 1]], .app "true" []⟩ ∨
    r = ⟨.app "revealVerify" [.app "revealSign" [.var 0, .var 1], .var 0, .app "pk" [.var 1]], .app "true" []⟩ ∨
    r = ⟨.app "getMessage" [.app "revealSign" [.var 0, .var 1]], .var 0⟩ := by
  have e : builtinRules = [
      ⟨.app "fst" [.app "pair" [.var 0, .var 1]], .var 0⟩,
      ⟨.app "snd" [.app "pair" [.var 0, .var 1]], .var 1⟩,
      ⟨.app "sdec" [.app "senc" [.var 0, .var 1], .var 1], .var 0⟩,
      ⟨.app "adec" [.app "aenc" [.var 0, .app "pk" [.var 1]], .var 1], .var 0⟩,
      ⟨.app "verify" [.app "sign" [.var 0, .var 1], .var 0, .app "pk" [.var 1]], .app "true" []⟩,
      ⟨.app "revealVerify" [.app "revealSign" [.var 0, .var 1], .var 0, .app "pk" [.var 1]], .app "true" []⟩,
      ⟨.app "getMessage" [.app "revealSign" [.var 0, .var 1]], .var 0⟩] := rfl
  rw [e] at h
  simpa using h

/-- The signature's equations are among the builtins' ones above, and it has neither
    Diffie-Hellman nor exclusive or (whose equations `app` applies itself, outside `sig.rules`). A generated
    signature merges builtins and user functions (`Signature.merge`); without user
    equations, the lemmas below show this, e.g.
    `.merge (.merge .pairing .symmetricEncryption) (.of_nil rfl)`. -/
structure BuiltinOnly (sig : Signature) : Prop where
  rules : ∀ r ∈ sig.rules, r ∈ builtinRules
  noDH : sig.dh = false
  noXor : sig.xor = false := by rfl
  /-- No user-defined AC symbols (`Signature.ac`), whose equations `app` applies itself. -/
  noAC : sig.ac = [] := by rfl

namespace BuiltinOnly

theorem merge {s t : Signature} (hs : BuiltinOnly s) (ht : BuiltinOnly t) : BuiltinOnly (s.merge t) where
  rules := by
    intro r hr
    simp only [Signature.merge, List.mem_append] at hr
    exact hr.elim (hs.rules r) (ht.rules r)
  noDH := by simp [Signature.merge, hs.noDH, ht.noDH]
  noXor := by simp [Signature.merge, hs.noXor, ht.noXor]
  noAC := by simp [Signature.merge, hs.noAC, ht.noAC]

theorem of_nil {s : Signature} (h : s.rules = []) (hdh : s.dh = false := by rfl)
    (hxor : s.xor = false := by rfl) (hac : s.ac = [] := by rfl) : BuiltinOnly s where
  rules := by intro r hr; rw [h] at hr; cases hr
  noDH := hdh
  noXor := hxor
  noAC := hac

theorem pairing : BuiltinOnly Signature.pairing where
  rules := by intro r hr; simp only [builtinRules, List.mem_append]; exact .inl (.inl (.inl (.inl hr)))
  noDH := rfl

theorem symmetricEncryption : BuiltinOnly Signature.symmetricEncryption where
  rules := by intro r hr; simp only [builtinRules, List.mem_append]; exact .inl (.inl (.inl (.inr hr)))
  noDH := rfl

theorem asymmetricEncryption : BuiltinOnly Signature.asymmetricEncryption where
  rules := by intro r hr; simp only [builtinRules, List.mem_append]; exact .inl (.inl (.inr hr))
  noDH := rfl

theorem signing : BuiltinOnly Signature.signing where
  rules := by intro r hr; simp only [builtinRules, List.mem_append]; exact .inl (.inr hr)
  noDH := rfl

theorem revealingSigning : BuiltinOnly Signature.revealingSigning where
  rules := by intro r hr; simp only [builtinRules, List.mem_append]; exact .inr hr
  noDH := rfl

theorem hashing : BuiltinOnly Signature.hashing := of_nil rfl

end BuiltinOnly

/-- The heads of the builtins' equations. -/
def destructors : List String := ["fst", "snd", "sdec", "adec", "verify", "revealVerify", "getMessage"]

/-- `f` is not the multiset union, as `app` tests it. For a concrete signature and symbol,
    `rfl` proves the hypothesis, with or without the `multiset` builtin. -/
theorem not_union {sig : Signature} {f : String} (h : (sig.multiset && f == "union") = false) :
    ¬ (sig.multiset && decide (f = "union")) = true := by
  simpa [beq_iff_eq] using h

/-- **A symbol without an equation builds a node**, for the builtins' equations, unless it
    is the multiset union. -/
theorem app_node {sig : Signature} (hrules : BuiltinOnly sig) (hms : (sig.multiset && f == "union") = false)
    (hf : f ∉ destructors) : Tamarin.app sig f args = node f args := by
  unfold Tamarin.app
  simp only [not_union hms, hrules.noDH, hrules.noXor, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  have : sig.rules.findSome? (fun r => r.rewrite? f args) = none := by
    apply List.findSome?_eq_none_iff.2
    intro r hr
    rcases mem_builtinRules (hrules.rules r hr) with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      · simp only [Equation.rewrite?]
        split
        · next he => subst he; simp [destructors] at hf
        · rfl
  rw [this]
  simp [hrules.noAC]

end Matching

/-! ## Safe values -/

section Safe

variable [Bytes.Def] [Bytes.Has AppF]
variable [Bytes.Has Literal.BytesPart.Functor] [Bytes.Has Random.BytesPart.Functor]

/-- Values that are safe for the secret values `Sec`: they contain no secret, except where
    no equation can extract it. `Prot` says which encryptions under a secret key may occur:
    `fun _ => True` allows all of them; a smaller `Prot` makes a stronger invariant, as an
    honest party that decrypts a message the attacker knows then learns that it is built
    from safe values or is one of these encryptions (`Safe.aenc_inv`). -/
inductive Safe (Sec Prot : Bytes → Prop) : Bytes → Prop
  | atom (b : Bytes) : b.view? AppF = none → ¬ Sec b → Safe Sec Prot b
  | app (f : String) (args : List Bytes) : (∀ a ∈ args, Safe Sec Prot a) → Safe Sec Prot (node f args)
  /-- No equation extracts an argument of `h`, `pk` or `sign`. -/
  | hidden (f : String) (args : List Bytes) : f = "h" ∨ f = "pk" ∨ f = "sign" →
      Safe Sec Prot (node f args)
  | senc (m k : Bytes) : Sec k → Prot (node "senc" [m, k]) → Safe Sec Prot (node "senc" [m, k])
  | aenc (m k : Bytes) : Sec k → Prot (node "aenc" [m, node "pk" [k]]) →
      Safe Sec Prot (node "aenc" [m, node "pk" [k]])
  /-- `getMessage` extracts only the message of `revealSign(m, k)`. -/
  | revealSign (m k : Bytes) : Safe Sec Prot m → Safe Sec Prot (node "revealSign" [m, k])

variable {Sec Prot : Bytes → Prop}

theorem node_eq_node {f g : String} {as bs : List Bytes} : node f as = node g bs ↔ f = g ∧ as = bs :=
  ⟨node_inj, fun ⟨h1, h2⟩ => h1 ▸ h2 ▸ rfl⟩

theorem pub_eq_pub {s t : String} : pub s = pub t ↔ s = t := ⟨pub_inj, fun h => h ▸ rfl⟩

/-- A secret is not safe. -/
theorem Safe.not_sec (hSec : ∀ b, Sec b → b.view? AppF = none) {b : Bytes} (h : Safe Sec Prot b) (hb : Sec b) :
    False := by
  have hv := hSec _ hb
  cases h with
  | atom _ _ hn => exact hn hb
  | app f args _ => rw [node_view] at hv; cases hv
  | hidden f args _ => rw [node_view] at hv; cases hv
  | senc m k _ _ => rw [node_view] at hv; cases hv
  | aenc m k _ _ => rw [node_view] at hv; cases hv
  | revealSign m k _ => rw [node_view] at hv; cases hv

/-- How a safe application is safe. -/
theorem Safe.node_inv {b : Bytes} (h : Safe Sec Prot b) {f : String} {args : List Bytes} (hb : b = node f args) :
    (∀ a ∈ args, Safe Sec Prot a) ∨ (f = "h" ∨ f = "pk" ∨ f = "sign") ∨
      (f = "senc" ∧ ∃ m k, args = [m, k] ∧ Sec k ∧ Prot (node "senc" [m, k])) ∨
      (f = "aenc" ∧ ∃ m k, args = [m, node "pk" [k]] ∧ Sec k ∧ Prot (node "aenc" [m, node "pk" [k]])) ∨
      (f = "revealSign" ∧ ∃ m k, args = [m, k] ∧ Safe Sec Prot m) := by
  cases h with
  | atom _ hv _ => rw [hb, node_view] at hv; cases hv
  | app f' args' ha => obtain ⟨rfl, rfl⟩ := node_inj hb; exact .inl ha
  | hidden f' args' hf => obtain ⟨rfl, rfl⟩ := node_inj hb; exact .inr (.inl hf)
  | senc m k hk hp => obtain ⟨rfl, rfl⟩ := node_inj hb; exact .inr (.inr (.inl ⟨rfl, m, k, rfl, hk, hp⟩))
  | aenc m k hk hp =>
    obtain ⟨rfl, rfl⟩ := node_inj hb; exact .inr (.inr (.inr (.inl ⟨rfl, m, k, rfl, hk, hp⟩)))
  | revealSign m k hm => obtain ⟨rfl, rfl⟩ := node_inj hb; exact .inr (.inr (.inr (.inr ⟨rfl, m, k, rfl, hm⟩)))

/-- **Applying a function symbol to safe values gives a safe value**, for the builtins'
    equations. -/
theorem Safe.app_sig (hSec : ∀ b, Sec b → b.view? AppF = none) {sig : Signature}
    (hrules : BuiltinOnly sig) (hms : sig.multiset = false)
    (f : String) (args : List Bytes) (h : ∀ a ∈ args, Safe Sec Prot a) :
    Safe Sec Prot (Tamarin.app sig f args) := by
  unfold Tamarin.app
  simp only [hms, hrules.noDH, hrules.noXor, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  cases hfs : sig.rules.findSome? (fun r => r.rewrite? f args) with
  | none => simp only [Signature.acSym?, hrules.noAC, List.find?_nil]; exact .app f args h
  | some b =>
    simp only
    obtain ⟨r, hr, hrw⟩ := List.exists_of_findSome?_eq_some hfs
    rcases mem_builtinRules (hrules.rules r hr) with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · -- `fst(pair(x, y)) = x`
      obtain ⟨x, y, rfl, hb⟩ := rewrite_proj (.inl rfl) hrw
      rcases (h (node "pair" [x, y]) (by simp)).node_inv rfl with hargs | hf | ⟨hf, -⟩ | ⟨hf, -⟩ | ⟨hf, -⟩
      · rcases hb with rfl | rfl <;> exact hargs _ (by simp)
      all_goals simp at hf
    · -- `snd(pair(x, y)) = y`
      obtain ⟨x, y, rfl, hb⟩ := rewrite_proj (.inr rfl) hrw
      rcases (h (node "pair" [x, y]) (by simp)).node_inv rfl with hargs | hf | ⟨hf, -⟩ | ⟨hf, -⟩ | ⟨hf, -⟩
      · rcases hb with rfl | rfl <;> exact hargs _ (by simp)
      all_goals simp at hf
    · -- `sdec(senc(m, k), k) = m`: a protected encryption needs its secret key
      obtain ⟨m, k, rfl, hb⟩ := rewrite_sdec hrw
      rw [hb]
      rcases (h (node "senc" [m, k]) (by simp)).node_inv rfl with hargs | hf | ⟨-, m', k', he, hk, -⟩ | ⟨hf, -⟩ | ⟨hf, -⟩
      · exact hargs _ (by simp)
      · simp at hf
      · simp only [List.cons.injEq, and_true] at he
        rw [← he.2] at hk
        exact ((h k (by simp)).not_sec hSec hk).elim
      all_goals simp at hf
    · -- `adec(aenc(m, pk(k)), k) = m`: likewise
      obtain ⟨m, k, rfl, hb⟩ := rewrite_adec hrw
      rw [hb]
      rcases (h (node "aenc" [m, node "pk" [k]]) (by simp)).node_inv rfl with
        hargs | hf | ⟨hf, -⟩ | ⟨-, m', k', he, hk, -⟩ | ⟨hf, -⟩
      · exact hargs _ (by simp)
      · simp at hf
      · simp at hf
      · simp only [List.cons.injEq, and_true] at he
        have hk' := (node_inj he.2).2
        simp only [List.cons.injEq, and_true] at hk'
        rw [← hk'] at hk
        exact ((h k (by simp)).not_sec hSec hk).elim
      · simp at hf
    · -- `verify(…) = true`
      rw [rewrite_true hrw]; exact .app _ _ (by simp)
    · -- `revealVerify(…) = true`
      rw [rewrite_true hrw]; exact .app _ _ (by simp)
    · -- `getMessage(revealSign(m, k)) = m`
      obtain ⟨m, k, rfl, hb⟩ := rewrite_getMessage hrw
      rw [hb]
      rcases (h (node "revealSign" [m, k]) (by simp)).node_inv rfl with
        hargs | hf | ⟨hf, -⟩ | ⟨hf, -⟩ | ⟨-, m', k', he, hm⟩
      · exact hargs _ (by simp)
      · simp at hf
      · simp at hf
      · simp at hf
      · simp only [List.cons.injEq, and_true] at he
        rw [he.1]; exact hm

variable {F A : Type}

/-- **The attacker knows only safe values**, if everything sent is safe and the secrets
    are random values. -/
theorem knows_safe (hd : BytesDisjoint) {sig : Signature}
    (hrules : BuiltinOnly sig) (hms : sig.multiset = false)
    (hSec : ∀ b, Sec b → ∃ t s, b = freshValue t s)
    {es : List (Entry F A)} (hsent : ∀ (i : Nat) (m : Bytes), es[i]? = some (.net m) → Safe Sec Prot m) :
    ∀ b, KnowsE sig es b → Safe Sec Prot b := by
  have hSec' : ∀ b, Sec b → b.view? AppF = none := by
    intro b hb; obtain ⟨t, s, rfl⟩ := hSec b hb; exact hd.app_rnd t s
  intro b hk
  induction hk with
  | sent hi => exact hsent _ _ hi
  | lit l =>
    refine .atom _ (hd.app_lit l) (fun hs => ?_)
    obtain ⟨t, s, he⟩ := hSec _ hs
    have := congrArg (fun b => (Literal.bytesToLiteral b : Option ByteArray)) he
    simp [Literal.bytesToLiteral_literalToBytes, hd.lit_rnd] at this
  | app f args _ _ ih => exact Safe.app_sig hSec' hrules hms f args ih
  | elem hm => rw [hms] at hm; cases hm
  | acElem hs => rw [hrules.noAC] at hs; cases hs

/-- A public name is safe. -/
theorem Safe.pub (hb : BytesDisjoint) (hSec : ∀ b, Sec b → ∃ t s, b = freshValue t s) {b : Bytes}
    (h : isPub b = true) : Safe Sec Prot b := by
  refine .atom _ ?_ ?_
  · cases hv : b.view? AppF with
    | none => rfl
    | some x => rw [eq_node_of_view hv] at h; simp [isPub, hb.lit_node] at h
  · intro hs; obtain ⟨t, s, rfl⟩ := hSec _ hs; simp [isPub, hb.lit_rnd] at h

/-- `h(…)`, `pk(…)` and `sign(…)` are safe, for the builtins' equations. -/
theorem Safe.app_hidden {sig : Signature} (hrules : BuiltinOnly sig) (hms : sig.multiset = false)
    {f : String} (hf : f = "h" ∨ f = "pk" ∨ f = "sign") (args : List Bytes) :
    Safe Sec Prot (Tamarin.app sig f args) := by
  rw [app_node hrules (by simp [hms]) (by rcases hf with rfl | rfl | rfl <;> decide)]
  exact .hidden f args hf

/-- A pair, for the builtins' equations. -/
theorem tuple_two {sig : Signature} (hrules : BuiltinOnly sig) (hms : (sig.multiset && "pair" == "union") = false)
    (a b : Bytes) :
    tuple sig [a, b] = node "pair" [a, b] := by
  simp only [tuple]; exact app_node hrules hms (by decide)

/-- A node with two safe arguments is safe. -/
theorem Safe.node2 (f : String) {a b : Bytes} (ha : Safe Sec Prot a) (hb : Safe Sec Prot b) :
    Safe Sec Prot (node f [a, b]) :=
  .app f [a, b] (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro x (rfl | rfl) <;> assumption)

/-- A safe pair has safe components. -/
theorem Safe.pair {a b : Bytes} (h : Safe Sec Prot (node "pair" [a, b])) :
    Safe Sec Prot a ∧ Safe Sec Prot b := by
  rcases h.node_inv rfl with hargs | hf | ⟨hf, -⟩ | ⟨hf, -⟩ | ⟨hf, -⟩
  · exact ⟨hargs _ (by simp), hargs _ (by simp)⟩
  all_goals simp at hf

/-- **A safe `aenc(m, pk(k))` has a safe message, or is a protected encryption.** -/
theorem Safe.aenc_inv {m k : Bytes} (h : Safe Sec Prot (node "aenc" [m, node "pk" [k]])) :
    Safe Sec Prot m ∨ (Sec k ∧ Prot (node "aenc" [m, node "pk" [k]])) := by
  rcases h.node_inv rfl with hargs | hf | ⟨hf, -⟩ | ⟨-, m', k', he, hk, hp⟩ | ⟨hf, -⟩
  · exact .inl (hargs _ (by simp))
  · simp at hf
  · simp at hf
  · simp only [List.cons.injEq, and_true, node_eq_node, true_and] at he
    obtain ⟨rfl, rfl⟩ := he
    exact .inr ⟨hk, hp⟩
  · simp at hf

end Safe

/-! ## Secrets of a reachable trace

  For a lemma `not (Ex #j. K(s) @ #j)`: choose secrets that are fresh values of successful
  steps (`FreshAt`), show that every message sent before `j` is safe (by `net_origin`,
  rule by rule; the attacker's random values are safe by `Safe.rand`), and conclude with
  `not_K_of_safe`. -/

section Trace

variable [Bytes.Def] [Bytes.Has AppF]
variable [Bytes.Has Literal.BytesPart.Functor] [Bytes.Has Random.BytesPart.Functor]
variable {F A : Type} [DecidableEq F]
variable [ExecTrace.Def]
variable [ExecTrace.Has Network.TracePart.Exec] [ExecTrace.Has Random.TracePart.Exec]
variable [ExecTrace.Has (PersistentGlobalState.State.TracePart.Exec (LFact F))]
variable [ExecTrace.Has (ProtocolEvent.TracePart.Exec (RuleInstance A))]
variable [Trace.BaseAttackerKnows.Def] [Bytes.AttackerKnows.Def]
variable {rules : List (Rule F A)} {es : List (Entry F A)} {Sec : Bytes → Prop} {Prot : Bytes → Prop}

/-- A fresh value of a successful step. -/
def FreshAt (rules : List (Rule F A)) (es : List (Entry F A)) (b : Bytes) : Prop :=
  ∃ (pre : List (Entry F A)) (r : Rule F A) (σ : r.Vars) (hs : List Nat) (i : Nat),
    StepAt rules es pre r σ hs ∧ i < r.nFresh ∧ b = freshValue (pre.length + i) 32

theorem StepAt.freshAt {pre : List (Entry F A)} {r : Rule F A} {σ : r.Vars} {hs : List Nat}
    (h : StepAt rules es pre r σ hs) {i : Nat} (hi : i < r.nFresh) :
    FreshAt rules es (freshValue (pre.length + i) 32) :=
  ⟨pre, r, σ, hs, i, h, hi, rfl⟩

theorem FreshAt.exists {b : Bytes} (h : FreshAt rules es b) : ∃ t s, b = freshValue t s := by
  obtain ⟨_, _, _, _, _, _, _, he⟩ := h; exact ⟨_, _, he⟩

/-- **Messages sent are safe, by induction along the trace**: it suffices that each one is
    safe if all earlier ones are (what an honest party received is then safe, `Safe.of_in`). -/
theorem safe_sent (h : ∀ (n : Nat) (m : Bytes), es[n]? = some (.net m) →
      (∀ (n' : Nat) (m' : Bytes), n' < n → es[n']? = some (.net m') → Safe Sec Prot m') →
      Safe Sec Prot m) :
    ∀ (n : Nat) (m : Bytes), es[n]? = some (.net m) → Safe Sec Prot m := by
  intro n
  refine Nat.strongRecOn (motive := fun n => ∀ m, es[n]? = some (.net m) → Safe Sec Prot m) n ?_
  intro n ih m hn
  exact h n m hn (fun n' m' hlt h' => ih n' hlt m' h')

/-- An attacker's random value is safe, if the secrets are fresh values of successful steps. -/
theorem Safe.rand (hb : BytesDisjoint) (hSec : ∀ b, Sec b → FreshAt rules es b) {pre : List (Entry F A)}
    {s : Nat} (h : pre ++ [.rnd s, .net (freshValue pre.length s)] <+: es) :
    Safe Sec Prot (freshValue pre.length s) := by
  refine .atom _ (hb.app_rnd _ _) (fun hs => ?_)
  obtain ⟨pre', r, σ, hs', i, h', hi, he⟩ := hSec _ hs
  exact h'.fresh_ne_rand hi h he.symm

/-- **The attacker does not log `K(s)` for a secret `s`**, if the secrets are fresh values of
    successful steps and everything sent before is safe. -/
theorem not_K_of_safe (hd : TraceDisjoint F A) {sig : Signature} (ha : AttackerExact sig)
    (hb : BytesDisjoint) (hrules : BuiltinOnly sig) (hms : sig.multiset = false)
    (hes : ReachableE rules es) (hSec : ∀ b, Sec b → FreshAt rules es b) {j : Nat}
    (hsent : ∀ (n : Nat) (m : Bytes), n < j → es[n]? = some (.net m) → Safe Sec Prot m)
    {s : Bytes} (hj : ActionAt (build es) j (LAction.K s : LAction A)) : ¬ Sec s := by
  intro hs
  have hSec' : ∀ b, Sec b → ∃ t s, b = freshValue t s := fun b hb' => (hSec b hb').exists
  obtain ⟨pre, hpfx, rfl, hk, -⟩ := k_origin hd hes hj
  have hK := (attackerKnows_buildE hd ha pre _).1 hk
  have hsafe : Safe Sec Prot s := knows_safe hb hrules hms hSec' (es := pre) (fun n m hn => by
    have hnl := (List.getElem?_eq_some_iff.1 hn).1
    refine hsent n m hnl ?_
    rw [getElem?_of_prefix hpfx (by simp; omega), List.getElem?_append_left hnl]; exact hn) _ hK
  exact hsafe.not_sec (fun b hb' => by obtain ⟨t, s, rfl⟩ := hSec' b hb'; exact hb.app_rnd t s) hs

/-- **What an honest party received is safe**, if everything sent before is safe. -/
theorem Safe.of_in (hd : TraceDisjoint F A) {sig : Signature} (ha : AttackerExact sig)
    (hb : BytesDisjoint) (hrules : BuiltinOnly sig) (hms : sig.multiset = false)
    (hes : ReachableE rules es) (hSec : ∀ b, Sec b → FreshAt rules es b) {h : Nat} {x : Bytes}
    (hh : es[h]? = some (.st (.In x)))
    (hsent : ∀ (n : Nat) (m : Bytes), n < h → es[n]? = some (.net m) → Safe Sec Prot m) :
    Safe Sec Prot x := by
  obtain ⟨pre, hpfx, rfl, hk, -⟩ := in_origin hes hh
  have hK := (attackerKnows_buildE hd ha pre _).1 hk
  exact knows_safe hb hrules hms (fun b hb' => (hSec b hb').exists) (es := pre) (fun n m hn => by
    have hnl := (List.getElem?_eq_some_iff.1 hn).1
    refine hsent n m (by omega) ?_
    rw [getElem?_of_prefix hpfx (by simp; omega), List.getElem?_append_left hnl]; exact hn) _ hK

end Trace

end Tamarin
