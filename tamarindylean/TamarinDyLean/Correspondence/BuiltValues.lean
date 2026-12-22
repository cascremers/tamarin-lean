/-
  The values of the messages built from the signature, for the symbols that the normalising
  constructor `app` normalises itself.

  The book's quantifiers and ground instances range over the messages built from the signature
  (`Msg.Built`): every function symbol is declared with its arity. The simulations take values
  apart, and need that the parts are values of such messages again. For a symbol that `app`
  rewrites with the theory's equations this is `nf_built` (`Values.lean`). The algorithmic
  built-ins compute their normal forms on values: for example, with `diffie-hellman` the value of
  `inv(a) * inv(b)` is that of `inv(a * b)`, and the product `a * b` is a subterm of neither
  factor. So we state the property for values.

  A value is *built from the signature* (`BuiltVal`) when each of its applications is that of a
  declared function symbol with its arity, where a sum or a product (a flat symbol, `S`) is
  declared with two arguments and has any positive number of elements. The file proves three
  things.
  * The normal forms keep the property: sums (`builtVal_mkAC`), the products, inverses and
    powers of Diffie-Hellman (`builtVal_dhApp`), and the point multiplications and pairings of
    bilinear pairing (`builtVal_bpApp`). A product is rebuilt from the atoms of its factors, and
    the atoms of a value built from the signature are built from it (`BuiltVal.atoms`).
  * A canonical message whose value is built from the signature is built from the signature
    (`built_of_builtVal`).
  * The value of a canonical message built from the signature is built from it
    (`builtVal_embedS`).
  `Signatures.lean` uses them to show that the canonical form of a message built from the signature is
  built from it.
-/
import TamarinDyLean.Correspondence.Values
import TamarinDyLean.Equations.NormaliseAll

set_option linter.unusedSectionVars false

namespace TamarinDyLean
open Tamarin Tamarin.Semantics

open DY

section BuiltVal

variable [Bytes.Def] [Bytes.Has AppF]
variable [Bytes.Has Literal.BytesPart.Functor] [Bytes.Has Random.BytesPart.Functor]

/-- **A value built from the signature**, for the flat symbols `S`. A public constant or a fresh value is
    one. An application `f(b1, …, bn)` is one if `f` is declared with `n` arguments and the `bi`
    are built from the signature. A sum `b1 + … + bn` of a flat symbol is one if the symbol is
    declared with two arguments, `n` is not zero, and the `bi` are built from the signature:
    the model keeps the sum `(a + b) + c` as one application of `+` to three elements. -/
inductive BuiltVal (sig : Signature) (S : List ACSym) : Bytes → Prop
  | atom (b : Bytes) : b.view? AppF = none → BuiltVal sig S b
  | app (f : String) (bs : List Bytes) : sig.hasSym f bs.length = true →
      (∀ b ∈ bs, BuiltVal sig S b) → BuiltVal sig S (node f bs)
  | sum (s : ACSym) (bs : List Bytes) : s ∈ S → sig.hasSym s.name 2 = true → bs ≠ [] →
      (∀ b ∈ bs, BuiltVal sig S b) → BuiltVal sig S (node s.name bs)

variable {sig : Signature} {S : List ACSym}

/-- The arguments of an application built from the signature are built from it, and the
    application is that of a declared symbol or a sum. -/
theorem builtVal_node {f : String} {bs : List Bytes} (h : BuiltVal sig S (node f bs)) :
    (∀ b ∈ bs, BuiltVal sig S b) ∧
      (sig.hasSym f bs.length = true ∨ ∃ s ∈ S, s.name = f ∧ sig.hasSym f 2 = true ∧ bs ≠ []) := by
  generalize hx : node f bs = x at h
  cases h with
  | atom b hv => rw [← hx, view_node] at hv; cases hv
  | app f' bs' hf ha =>
    obtain ⟨rfl, rfl⟩ := node_inj hx
    exact ⟨ha, .inl hf⟩
  | sum s bs' hs h2 hne ha =>
    obtain ⟨rfl, rfl⟩ := node_inj hx
    exact ⟨ha, .inr ⟨s, hs, rfl, h2, hne⟩⟩

/-! ## Sums -/

/-- The elements of a value built from the signature are built from it. If the sum symbol has
    no unit and is declared with two arguments only, there is at least one. -/
theorem builtVal_acArgs {s : ACSym} (hbin : ∀ n, sig.hasSym s.name n = true → n = 2) {b : Bytes}
    (h : BuiltVal sig S b) :
    (∀ y ∈ acArgs s b, BuiltVal sig S y) ∧ (s.unit = none → acArgs s b ≠ []) := by
  have key : ∀ (f : String) (bs : List Bytes), BuiltVal sig S (node f bs) →
      (∀ y ∈ acArgs s (node f bs), BuiltVal sig S y) ∧ (s.unit = none → acArgs s (node f bs) ≠ []) := by
    intro f bs hb
    obtain ⟨hargs, hsym⟩ := builtVal_node hb
    by_cases hfs : f = s.name
    · subst hfs
      rw [acArgs_sum]
      refine ⟨hargs, fun _ hnil => ?_⟩
      rcases hsym with hsym | ⟨-, -, -, -, hne⟩
      · have := hbin _ hsym
        rw [hnil] at this
        cases this
      · exact hne hnil
    · by_cases hu : s.unit = some f ∧ bs = []
      · obtain ⟨hu, rfl⟩ := hu
        rw [acArgs_unit hu]
        exact ⟨by simp, fun hn => by rw [hn] at hu; cases hu⟩
      · rw [acArgs_node hfs hu]
        exact ⟨by simpa using hb, by simp⟩
  cases h with
  | atom b hv =>
    rw [acArgs_of_none hv]
    exact ⟨by simpa using BuiltVal.atom b hv, by simp⟩
  | app f bs hf ha => exact key f bs (.app f bs hf ha)
  | sum s' bs hs' h2 hne ha => exact key s'.name bs (.sum s' bs hs' h2 hne ha)

/-- **The normal form of a sum is built from the signature**, if its two arguments are. -/
theorem builtVal_mkAC {s : ACSym} (hs : s ∈ S) (hbin : ∀ n, sig.hasSym s.name n = true → n = 2)
    (hu : ∀ e, s.unit = some e → sig.hasSym e 0 = true) {args : List Bytes}
    (hf : sig.hasSym s.name args.length = true) (h : ∀ a ∈ args, BuiltVal sig S a) :
    BuiltVal sig S (mkAC s args) := by
  have hlen : args.length = 2 := hbin _ hf
  have h2 : sig.hasSym s.name 2 = true := hlen ▸ hf
  rw [mkAC_eq_ofElems]
  have hel : ∀ y ∈ s.norm (args.flatMap (acArgs s)), BuiltVal sig S y := by
    intro y hy
    obtain ⟨a, ha, hya⟩ := List.mem_flatMap.1 (ACSym.mem_norm hy)
    exact (builtVal_acArgs hbin (h a ha)).1 y hya
  generalize hK : s.norm (args.flatMap (acArgs s)) = K at hel
  match K, hK, hel with
  | [], hK, _ =>
    cases hu' : s.unit with
    | some e =>
      rw [ACSym.ofElems_nil_unit hu']
      exact .app e [] (hu e hu') (by simp)
    | none =>
      exfalso
      obtain ⟨a, b, rfl⟩ : ∃ a b, args = [a, b] := by
        match args, hlen with
        | [a, b], _ => exact ⟨a, b, rfl⟩
      have hne := (builtVal_acArgs hbin (h a (by simp))).2 hu'
      have hl := congrArg List.length hK
      simp only [ACSym.norm, hu', Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
        List.length_mergeSort, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        List.length_append, List.length_nil] at hl
      have : (acArgs s a).length ≠ 0 := fun e => hne (List.length_eq_zero_iff.1 e)
      omega
  | [x], _, hel =>
    rw [ACSym.ofElems_single]
    exact hel x (by simp)
  | x :: y :: r, _, hel =>
    rw [ACSym.ofElems_cons_cons]
    exact .sum s _ hs h2 (by simp) hel

/-! ## Diffie-Hellman -/

/-- The symbols of Diffie-Hellman that the normal forms use are declared with the arities of
    the built-in, and the product is a flat symbol. -/
structure DHDecl (sig : Signature) (S : List ACSym) : Prop where
  flat : multSym ∈ S
  mult : sig.hasSym "mult" 2 = true
  inv : sig.hasSym "inv" 1 = true
  one : sig.hasSym "one" 0 = true
  exp : sig.hasSym "exp" 2 = true

/-- **The atoms of a value built from the signature are built from it.** The atoms of a
    product are those of its factors, the atoms of an inverse those of its argument, and any
    other value is its own atom. -/
theorem BuiltVal.atoms {a : Bytes} (h : BuiltVal sig S a) : ∀ y ∈ dhAtoms a, BuiltVal sig S y := by
  induction h with
  | atom b hv =>
    intro y hy
    rw [dhAtoms_of_none hv, List.mem_singleton] at hy
    subst hy
    exact .atom _ hv
  | app f bs hf ha ih =>
    intro y hy
    rcases mem_dhAtoms_node hy with rfl | ⟨-, a, haa, hya⟩
    · exact .app f bs hf ha
    · exact ih a haa y hya
  | sum s bs hs h2 hne ha ih =>
    intro y hy
    rcases mem_dhAtoms_node hy with rfl | ⟨-, a, haa, hya⟩
    · exact .sum s bs hs h2 hne ha
    · exact ih a haa y hya

/-- The normal form of an element of the group of exponents is built from the signature, if
    its atoms are: it is `1`, a product of atoms, the inverse of one, or a product of atoms and
    one such inverse. -/
theorem builtVal_dhOfFactors (hD : DHDecl sig S) {cs : List (Bytes × Int)}
    (h : ∀ p ∈ cs, BuiltVal sig S p.1) : BuiltVal sig S (dhOfFactors cs) := by
  have hxs : ∀ q : (Bytes × Int) → Bool, ∀ x ∈ expand cs q, BuiltVal sig S x := by
    intro q x hx
    obtain ⟨p, hp, hx⟩ := List.mem_flatMap.1 hx
    rw [List.eq_of_mem_replicate hx]
    exact h p (List.mem_filter.1 hp).1
  have hprod : ∀ xs : List Bytes, xs ≠ [] → (∀ x ∈ xs, BuiltVal sig S x) → BuiltVal sig S (prodOf xs) := by
    intro xs hne hx
    rcases xs with _ | ⟨x, _ | ⟨y, ys⟩⟩
    · exact absurd rfl hne
    · exact hx x (by simp)
    · exact .sum multSym _ hD.flat hD.mult (by simp) hx
  rw [dhOfFactors_eq]
  have hps := hxs (·.2 > 0)
  have hns := hxs (·.2 < 0)
  revert hps hns
  generalize expand cs (·.2 > 0) = ps
  generalize expand cs (·.2 < 0) = ns
  intro hps hns
  have hinv : ns ≠ [] → BuiltVal sig S (node "inv" [prodOf ns]) := fun hne =>
    .app "inv" [prodOf ns] hD.inv (by simpa using hprod ns hne hns)
  rcases ps with _ | ⟨x, xs⟩ <;> rcases ns with _ | ⟨y, ys⟩
  · exact .app "one" [] hD.one (by simp)
  · exact hinv (by simp)
  · exact hprod _ (by simp) hps
  · refine .sum multSym _ hD.flat hD.mult ?_ ?_
    · intro hnil
      have := congrArg List.length hnil
      simp at this
    · intro a ha
      rw [List.mem_mergeSort] at ha
      rcases List.mem_append.1 ha with ha | ha
      · exact hps a ha
      · simp only [List.mem_singleton] at ha
        subst ha
        exact hinv (by simp)

theorem builtVal_mkMult (hD : DHDecl sig S) {args : List Bytes} (h : ∀ a ∈ args, BuiltVal sig S a) :
    BuiltVal sig S (mkMult args) := by
  unfold mkMult
  exact builtVal_dhOfFactors hD fun p hp => by
    obtain ⟨a, ha, hpa, -⟩ := mem_collect_mult hp
    exact (h a ha).atoms _ hpa

theorem builtVal_mkInv (hD : DHDecl sig S) {x : Bytes} (h : BuiltVal sig S x) : BuiltVal sig S (mkInv x) := by
  unfold mkInv
  exact builtVal_dhOfFactors hD fun p hp => h.atoms _ (mem_collect_inv hp).1

/-- A power `x^e` in normal form: `x`, the base of `x`, or the node of a base and an exponent. -/
theorem builtVal_mkExp (hD : DHDecl sig S) {x e : Bytes} (hx : BuiltVal sig S x) (he : BuiltVal sig S e) :
    BuiltVal sig S (mkExp x e) := by
  have hnode : BuiltVal sig S (node "exp" [x, e]) := .app "exp" [x, e] hD.exp (by
    intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · exact hx
    · exact he)
  unfold mkExp
  split
  · exact hx
  · split
    · rename_i v hv
      have hxv := eq_node_of_view' hv
      split
      · exact hx
      · rename_i b e0 hsym hargs
        rw [hxv, hsym, hargs] at hx
        have hb := (builtVal_node hx).1
        simp only []
        split
        · exact hb b (by simp)
        · refine .app "exp" _ hD.exp ?_
          intro a ha
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl | rfl
          · exact hb _ (by simp)
          · refine builtVal_mkMult hD ?_
            intro c hc
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
            rcases hc with rfl | rfl
            · exact hb _ (by simp)
            · exact he
      · exact hnode
    · exact hnode

/-- **The normal forms of Diffie-Hellman are built from the signature**, if the arguments are
    and the symbol is declared with their number. -/
theorem builtVal_dhApp (hD : DHDecl sig S) {f : String} {bs : List Bytes}
    (hf : sig.hasSym f bs.length = true) (h : ∀ b ∈ bs, BuiltVal sig S b) :
    BuiltVal sig S (dhApp f bs) := by
  unfold dhApp
  split
  · exact builtVal_mkMult hD h
  · exact builtVal_mkInv hD (h _ (by simp))
  · exact builtVal_mkExp hD (h _ (by simp)) (h _ (by simp))
  · exact .app _ _ hf h

/-! ## Bilinear pairing -/

/-- The symbols of bilinear pairing are declared with the arities of the built-in. -/
structure BPDecl (sig : Signature) : Prop where
  pmult : sig.hasSym "pmult" 2 = true
  em : sig.hasSym "em" 2 = true

/-- The scalar and the point of a point multiplication `pmult(s, p)` are built from the
    signature; any other point has the scalar `1`. -/
theorem builtVal_bpSplit (hD : DHDecl sig S) {p : Bytes} (hp : BuiltVal sig S p) :
    BuiltVal sig S (bpSplit p).1 ∧ BuiltVal sig S (bpSplit p).2 := by
  rcases pmult_or_notPMult p with ⟨s, q, rfl⟩ | h
  · rw [bpSplit_node]
    have := (builtVal_node hp).1
    exact ⟨this s (by simp), this q (by simp)⟩
  · rw [bpSplit_of_notPMult h]
    exact ⟨.app "one" [] hD.one (by simp), hp⟩

theorem builtVal_mkPMult (hD : DHDecl sig S) (hB : BPDecl sig) {s p : Bytes} (hs : BuiltVal sig S s)
    (hp : BuiltVal sig S p) : BuiltVal sig S (mkPMult s p) := by
  obtain ⟨ht, hq⟩ := builtVal_bpSplit hD hp
  have hst : BuiltVal sig S (mkMult [s, (bpSplit p).1]) := builtVal_mkMult hD (by
    intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · exact hs
    · exact ht)
  rw [mkPMult_eq]
  split
  · exact hq
  · refine .app "pmult" _ hB.pmult ?_
    intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · exact hst
    · exact hq

theorem builtVal_mkEm (hD : DHDecl sig S) (hB : BPDecl sig) {p q : Bytes} (hp : BuiltVal sig S p)
    (hq : BuiltVal sig S q) : BuiltVal sig S (mkEm p q) := by
  obtain ⟨hs, hp0⟩ := builtVal_bpSplit hD hp
  obtain ⟨ht, hq0⟩ := builtVal_bpSplit hD hq
  have hpair : ∀ a b : Bytes, BuiltVal sig S a → BuiltVal sig S b → BuiltVal sig S (node "em" [a, b]) := by
    intro a b ha hb
    refine .app "em" _ hB.em ?_
    intro c hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact ha
    · exact hb
  rw [mkEm_eq]
  refine builtVal_mkExp hD ?_ (builtVal_mkMult hD ?_)
  · split
    · exact hpair _ _ hp0 hq0
    · exact hpair _ _ hq0 hp0
  · intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · exact hs
    · exact ht

/-- **The normal forms of bilinear pairing are built from the signature**, if the arguments are
    and the symbol is declared with their number. -/
theorem builtVal_bpApp (hD : DHDecl sig S) (hB : BPDecl sig) {f : String} {bs : List Bytes}
    (hf : sig.hasSym f bs.length = true) (h : ∀ b ∈ bs, BuiltVal sig S b) :
    BuiltVal sig S (bpApp f bs) := by
  unfold bpApp
  split
  · exact builtVal_mkPMult hD hB (h _ (by simp)) (h _ (by simp))
  · exact builtVal_mkEm hD hB (h _ (by simp)) (h _ (by simp))
  · exact .app _ _ hf h

end BuiltVal

/-! ## Canonical messages and their values -/

section Canonical

variable {FN PN : Type} [DecidableEq FN] [DecidableEq PN]
variable [Bytes.Def] [Bytes.Has AppF]
variable [Bytes.Has Literal.BytesPart.Functor] [Bytes.Has Random.BytesPart.Functor]
variable {sig : Signature} {S : List ACSym} {fv' : FN → Bytes} {pv' : PN → Bytes}

/-- A chain of messages built from the signature is built from it, if the sum symbol is declared
    with two arguments and its unit as a constant. -/
theorem built_chain {s : ACSym} (h2 : sig.hasSym s.name 2 = true)
    (hu : ∀ e, s.unit = some e → sig.hasSym e 0 = true) :
    ∀ L : List (Msg FN PN), (s.unit = none → L ≠ []) → (∀ x ∈ L, x.Built sig) → (nest s L).Built sig
  | [], h, _ => by
    cases hu' : s.unit with
    | none => exact absurd rfl (h hu')
    | some e => simp only [nest, hu']; exact .app e [] (hu e hu') (by simp)
  | [x], _, h => h x (by simp)
  | x :: y :: r, _, h => by
    simp only [nest]
    refine .app _ _ h2 ?_
    intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · exact h _ (by simp)
    · exact built_chain h2 hu (y :: r) (by simp) (fun z hz => h z (List.mem_cons_of_mem _ hz))

/-- **A canonical message whose value is built from the signature is built from it.** A sum of
    the value is a chain of the message, and the chain is built from the signature because the
    sum symbol is declared with two arguments, and its unit as a constant. -/
theorem built_of_builtVal (hd : AtomEmbedding fv' pv') (hS : SumSyms S)
    (hbin : ∀ s ∈ S, ∀ n, sig.hasSym s.name n = true → n = 2)
    (hu : ∀ s ∈ S, ∀ e, s.unit = some e → sig.hasSym e 0 = true) {m : Msg FN PN}
    (hm : Canonical S fv' pv' m) : BuiltVal sig S (m.embedS S fv' pv') → m.Built sig := by
  induction hm with
  | fresh n => intro _; exact .fresh n
  | pub p => intro _; exact .pub p
  | app f args hf ha ih =>
    intro h
    rw [embedS_app hf] at h
    obtain ⟨hargs, hsym | ⟨s, hs, hn, -, -⟩⟩ := builtVal_node h
    · exact .app f args (by simpa using hsym) fun a ha' => ih a ha' (hargs _ (List.mem_map_of_mem ha'))
    · exact absurd hn (sumOf_none.1 hf s hs)
  | sum s L hs hl hne hc he ho ih =>
    intro h
    rw [embedS_nest_node hd hS hs he hl hne] at h
    obtain ⟨hargs, hsym⟩ := builtVal_node h
    have h2 : sig.hasSym s.name 2 = true ∧ L ≠ [] := by
      rcases hsym with hsym | ⟨-, -, -, h2, hnil⟩
      · have hlen := hbin s hs _ hsym
        rw [List.length_map] at hlen
        refine ⟨by rw [← hlen]; simpa using hsym, fun e => ?_⟩
        rw [e] at hlen
        cases hlen
      · exact ⟨h2, fun e => hnil (by rw [e]; rfl)⟩
    exact built_chain h2.1 (hu s hs) L (fun _ => h2.2)
      fun x hx => ih x hx (hargs _ (List.mem_map_of_mem hx))

/-- **The value of a canonical message built from the signature is built from it**, in a
    theory without natural numbers. -/
theorem builtVal_embedS (hnat : sig.nat = false) (hd : AtomEmbedding fv' pv') (hS : SumSyms S)
    (hbin : ∀ s ∈ S, ∀ n, sig.hasSym s.name n = true → n = 2) {m : Msg FN PN}
    (hm : Canonical S fv' pv' m) : m.Built sig → BuiltVal sig S (m.embedS S fv' pv') := by
  induction hm with
  | fresh n => intro _; simp only [Term.embedS]; exact .atom _ (hd.fv_app n)
  | pub p => intro _; simp only [Term.embedS]; exact .atom _ (hd.pv_app p)
  | app f args hf ha ih =>
    intro hb
    rw [embedS_app hf]
    cases hb with
    | nat _ h _ => rw [hnat] at h; cases h
    | app _ _ hsym hargs =>
      refine .app f _ (by simpa using hsym) fun b hb' => ?_
      obtain ⟨a, ha', rfl⟩ := List.mem_map.1 hb'
      exact ih a ha' (hargs a ha')
  | sum s L hs hl hne hc he ho ih =>
    intro hb
    rw [embedS_nest_node hd hS hs he hl hne]
    have hel : ∀ x ∈ L, x.Built sig := fun x hx =>
      Msg.Built.sub (sub_of_mem_nestElems (s := s) (by rw [nestElems_nest he]; exact hx)) hb
    have hbs : ∀ b ∈ L.map (Term.embedS S fv' pv'), BuiltVal sig S b := by
      intro b hb'
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hb'
      exact ih x hx (hel x hx)
    rcases L with _ | ⟨x, _ | ⟨y, r⟩⟩
    · -- the chain of no element is the unit, or the symbol without arguments
      cases hu : s.unit with
      | some e => exact absurd rfl (hne (by simp [hu]))
      | none =>
        simp only [nest, hu] at hb
        cases hb with
        | nat _ h _ => rw [hnat] at h; cases h
        | app _ _ hsym _ => exact absurd (hbin s hs _ hsym) (by simp)
    · simp at hl
    · simp only [nest] at hb
      cases hb with
      | nat _ h _ => rw [hnat] at h; cases h
      | app _ _ hsym _ => exact .sum s _ hs (by simpa using hsym) (by simp) hbs

end Canonical

end TamarinDyLean
