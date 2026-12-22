/-
  Labels and usages for the generic function-application nodes (design document §16,
  step 1): Bob DyLean's proof methodology for the theories of the generic model.

  DyLean gives every value a label (who may know it), a usage (what a key is for) and an
  invariant, module by module (`Bytes.Invariants.Part`). A value is publishable if its
  invariant holds and its label flows to `Label.pub`; the attacker knows only publishable
  values (`Bytes.publishable_of_attackerKnows`). This file gives the module of the
  generic nodes `f(args)` its part, for the builtins' equations, with the protocol's
  predicates as parameters (`AppPreds`):
  * `<a, b>` and symbols without equations: publishable iff all arguments are (the label
    is the meet of the arguments' labels);
  * `senc(m, k)` and `aenc(m, pk(k))` are public; their invariant asks that `m`'s label
    flows to `k`'s and that the encryption predicate of `k`'s usage holds, or that `m` is
    publishable (for `senc`, also `k`, as the attacker needs the key to encrypt). `pk(k)` is public. An `aenc(m, p)` also asks that the signature predicate of
    `p`'s usage holds or `p` is publishable: true of every `pk(k)`, and what makes an
    encryption under a private key (`aenc(m, ltk)`) a signature;
  * `sign(m, sk)` is public (no builtin equation extracts `m`); its invariant asks that the
    signature predicate of `sk`'s usage holds, or that `sk` is publishable;
    `revealSign(m, sk)` has `m`'s label;
  * `h(x)` has `x`'s label (a key derivation), unless `x`'s usage makes it a commitment:
    then `h(x)` is public, and its invariant asks that `x` is publishable or that the hash
    predicate holds;
  * a destructor node (`fst`, `sdec`, `adec`, … that did not reduce) is public: no builtin
    equation has a destructor below its root, so nothing is extracted from it. Restrictions
    such as an equality check do not constrain the transition system, so honest steps do
    build such nodes;
  * Diffie-Hellman (D56): `exp(b, e)` has `b`'s label met with "all occurrences of the atoms of
    `e` but one"; products, inverses and `one` are generic nodes. A node's rules therefore
    read its arguments and their atoms (`readsOf`);
  * user constructors with a role (D54, D57): `revealSign`'s or `aenc`'s rule by their
    equation, or a declared MAC (public, with the MAC predicate of its key); a private symbol
    without a role has the protocol's label (`privLabel`).
-/
import TamarinDyLean.ProtocolProofs.SumNormal

set_option linter.unusedSectionVars false

namespace Tamarin

open Semantics

open DY

/-! ## Recursion on the arguments of a node -/

theorem sum_le_of_mem : ∀ {l : List Nat} {n : Nat}, n ∈ l → n ≤ l.sum
  | _ :: _, _, .head _ => by simp
  | _ :: _, _, .tail _ h => by simp only [List.sum_cons]; have := sum_le_of_mem h; omega

section Args

variable [Bytes.Def] [Bytes.Has AppF]

theorem AppF.size_le {x : AppF Bytes} {a : Bytes} (h : a ∈ x.args) :
    sizeOf a ≤ ALaCarte.FunctorSizeOf.sizeOf x := by
  rcases x with ⟨f, args⟩
  exact sum_le_of_mem (List.mem_map_of_mem h)

/-- DyLean's recursive call on the arguments of a node, as a plain function. -/
def AppF.onArgs {T : Type} (d : T) (x : AppF Bytes)
    (rec : ∀ y : Bytes, sizeOf y ≤ ALaCarte.FunctorSizeOf.sizeOf x → T) : Bytes → T :=
  fun y => if h : y ∈ x.args then rec y (AppF.size_le h) else d

/-- The values a node's rules read: its arguments, and the Diffie-Hellman atoms of its
    arguments (the label of `exp(b, e)` reads the atoms of `e`; design document §16, D56). -/
def readsOf (args : List Bytes) : List Bytes := args ++ args.flatMap dhAtoms

theorem mem_readsOf_of_mem {args : List Bytes} {a : Bytes} (h : a ∈ args) : a ∈ readsOf args :=
  List.mem_append_left _ h

theorem mem_readsOf_atom {args : List Bytes} {a y : Bytes} (ha : a ∈ args) (hy : y ∈ dhAtoms a) :
    y ∈ readsOf args :=
  List.mem_append_right _ (List.mem_flatMap.2 ⟨a, ha, hy⟩)

theorem AppF.reads_size {x : AppF Bytes} {y : Bytes} (h : y ∈ readsOf x.args) :
    sizeOf y ≤ ALaCarte.FunctorSizeOf.sizeOf x := by
  rcases List.mem_append.1 h with h | h
  · exact AppF.size_le h
  · obtain ⟨a, ha, hy⟩ := List.mem_flatMap.1 h
    exact Nat.le_trans (dhAtoms_size a y hy) (AppF.size_le ha)

/-- DyLean's recursive call on the values a node reads, as a plain function. -/
def AppF.onReads {T : Type} (d : T) (x : AppF Bytes)
    (rec : ∀ y : Bytes, sizeOf y ≤ ALaCarte.FunctorSizeOf.sizeOf x → T) : Bytes → T :=
  fun y => if h : y ∈ readsOf x.args then rec y (AppF.reads_size h) else d

theorem AppF.onReads_mem {T : Type} {d : T} {x : AppF Bytes} {r : Bytes → T} {a : Bytes}
    (h : a ∈ readsOf x.args) : AppF.onReads d x (fun y _ => r y) a = r a := by
  simp [AppF.onReads, h]

end Args

/-! ## The rules -/

section Rules

variable [Bytes.Def] [Bytes.Has AppF] [ExecTrace.Def] [ProofTrace.Def]

/-- The default public powers (design document §16, D69): `g^f` is public for every `f` with at most
    one atom, of exponent `1` or `-1` (as when every half-key `g^x` is sent). -/
def DefaultPub (f : Bytes) : Prop :=
  ∃ z, ∀ a, fw (dhFactors f) a ≠ 0 → a = z ∧ (fw (dhFactors f) a = 1 ∨ fw (dhFactors f) a = -1)

/-- The protocol's predicates (design document §16): what an honest party may encrypt
    under a key of a usage (`senc`, `aenc`), sign with a key of a usage (`sign`,
    `revealSign`), which hash inputs are commitments (by their usage), and when an honest
    party may publish the hash of a commitment. -/
class AppPreds where
  encPred : [Bytes.WellFormed.Def] → [Bytes.usage.Def] → [Bytes.label.Def] →
    Usage → Bytes → ProofTrace → Prop
  /-- `encPred` that also sees the key `k` (of usage `u`): a key derivation has the usage `nothing`,
      so only the key itself can name what it protects (design document §16, D81). By default,
      `encPred` of the usage. -/
  encPredK : [Bytes.WellFormed.Def] → [Bytes.usage.Def] → [Bytes.label.Def] →
    Bytes → Usage → Bytes → ProofTrace → Prop := fun _ u m tr => encPred u m tr
  signPred : [Bytes.WellFormed.Def] → [Bytes.usage.Def] → [Bytes.label.Def] →
    Usage → Bytes → ProofTrace → Prop
  /-- What an honest party may sign with the key `sk`: the signature predicate of `sk`'s usage, seeing
      the key as well (a key computed from a session's values, such as a hash, has no usage of its own;
      design document §17 item 8). By default, `signPred` of the usage. -/
  signPredK : [Bytes.WellFormed.Def] → [Bytes.usage.Def] → [Bytes.label.Def] →
    Bytes → Usage → Bytes → ProofTrace → Prop := fun _ u m tr => signPred u m tr
  commit : Usage → Prop
  hashPred : [Bytes.WellFormed.Def] → [Bytes.usage.Def] → [Bytes.label.Def] →
    Bytes → ProofTrace → Prop
  /-- When an honest party may publish `f(x)` for a one-way user constructor `f` (the role `hash`;
      design document §16, D86): as `hashPred` for the builtin hash, but seeing `f`. By default,
      `hashPred x`. -/
  uhashPred : [Bytes.WellFormed.Def] → [Bytes.usage.Def] → [Bytes.label.Def] →
    String → Bytes → ProofTrace → Prop := fun _ x tr => hashPred x tr
  /-- Which arguments of a one-way user constructor `f` (the role `hash`) are commitments: `f(x)` is
      then public, and its invariant asks `uhashPred f x` of an honest `f(x)` (design document §16,
      D95: a confirmation hash, whose arguments are tuples, as those of the builtin hash that derives
      a key). By default, `commit` of the usage, as for the builtin hash. -/
  ucommit : String → Usage → Prop := fun _ u => commit u
  /-- What an honest party may MAC with the key `k` (a constructor with the role `mac`). -/
  macPred : [Bytes.WellFormed.Def] → [Bytes.usage.Def] → [Bytes.label.Def] →
    Bytes → Bytes → ProofTrace → Prop := fun _ _ _ => False
  /-- What an honest party may encrypt with an authenticated encryption under the key `k`, with a
      nonce and associated data `ad` (a constructor with the role `aead`, `aead3` or `aead4`; design
      document §16, D73, D89). It sees the key, as `macPred` does. -/
  aeadPred : [Bytes.WellFormed.Def] → [Bytes.usage.Def] → [Bytes.label.Def] →
    Bytes → List Bytes → Bytes → ProofTrace → Prop := fun _ _ _ _ => True
  /-- When an honest party may apply a constructor `c` with the role `xenc` to `a` and `b` (design
      document §16, D96), besides the arguments' labels being equivalent. By default, always. -/
  xencPred : [Bytes.WellFormed.Def] → [Bytes.usage.Def] → [Bytes.label.Def] →
    String → Bytes → Bytes → ProofTrace → Prop := fun _ _ _ _ => True
  /-- Encryptions `senc(m, k)` that get the meet of the labels of `m` and `k` instead of the public label
      (design document §16, D96): values that are no ciphertexts the protocol sends, such as the key
      stream block of a counter mode, which the protocol uses as a secret pad. The attacker builds such a
      value only from `m` and `k`. By default, none. -/
  sencMeet : Bytes → Bytes → Bool := fun _ _ => false
  /-- Optional release condition for an encrypted message, indexed by the usage of its key.
      A ciphertext can also be constructed once both inputs are public. -/
  sencRelease : Option (Bytes → Usage → Label) := none
  /-- The label of an application of a private symbol (which the attacker cannot apply). -/
  privLabel : String → List Bytes → Label := fun _ _ => Label.pub
  /-- The protocol's part of the label of a key derivation (a constructor with the role `kdf`). -/
  kdfLabel : String → List Bytes → Label := fun _ _ => Label.secret
  /-- The protocol's part of the label of a hash `h(x)` (e.g. corrupt once a session that derived
      the key `h(x)` revealed it; design document §16, D58). -/
  hashLabel : Bytes → Label := fun _ => Label.secret
  /-- One-time pads (design document §16, D87): the group of a pad, read from its usage (`none`: not a
      pad). By default no usage is a pad's, and the label of an exclusive or is the meet of its
      elements' labels. -/
  padOf : Usage → Option Bytes := fun _ => none
  /-- The label of the pads of a group (D87): a value whose usage names the group is a pad of it only
      if this is its label. -/
  padLabel : Bytes → Label := fun _ => Label.secret
  /-- Destructors whose stuck applications get the meet of their arguments' labels instead of the
      public label (design document §16, D65): the attacker can build such a value only from
      values it knows, although learning it would teach it nothing. -/
  destMeet : String → Bool := fun _ => false
  /-- The label of public keys (design document §16, D88). `none` (the default): every `pk(k)` is
      public. `some L`: `pk(k)` gets the label `L k ⊔ label(k)`, corrupt once `k` is (the attacker
      applies `pk` only to keys it knows) and otherwise when the protocol says (`L k`; e.g. never,
      for a public key that no party sends). -/
  pkLabel : Option (Bytes → Label) := none
  /-- The products `f` whose power `g^f` is public (design document §16, D69): `g^f` itself, or a
      label that is corrupt once the protocol may have sent it. A power `b^e` is then known if
      `e/f` consists of known atoms of `e` for such an `f`. -/
  dhPub : Bytes → Label := fun f => { IsCorrupt := fun _ => DefaultPub f, isCorrupt_mono := fun _ _ _ h => h }
  /-- **Base-aware public powers** (design document §14 item 33, D210): `dhPubB b f`, the products `f`
      whose power `b^f` of the base `b` is public (a label, as `dhPub`). By default `dhPub f`, for every
      base. With bilinear pairing the base matters: `em(hp(A), hp(B))^msk` is known only to who has
      `pmult(msk, hp(A))` or `pmult(msk, hp(B))`, while `em(hp(C), hp(D))^msk` may be public. A protocol
      then gives a pairing base `em(P, Q)` the products of public scalars of `P` and `Q` (`bpPowB`), and
      other bases the public powers of the generator. -/
  dhPubB : Bytes → Bytes → Label := fun _ f => dhPub f
  /-- Points of bilinear pairing (design document §14 item 33, D153): the scalars `f` whose
      multiple `pmult(f, Q)` of the base point `Q` is public, `P Q f` (a label: `pmult(f, Q)` itself,
      or corrupt once the protocol may have sent it). `none` (the default): `pmult` is a generic node,
      with the meet of its arguments' labels (D132). With `some P`, a point `pmult(s, Q)` has `Q`'s
      label and the part of `s` for `P Q` (`Label.ptPart`), as a power `b^e` has `b`'s label and the
      part of `e` (D69). A pairing `em(pmult(s, P), pmult(t, Q)) = em(P, Q)^(s*t)` is a power, so the
      public powers of the base `em(P, Q)` (`dhPubB`, D210) must contain the products of public scalars
      of `P` and `Q` (`BPDropAt`). -/
  ptPub : Option (Bytes → Bytes → Label) := none

/-- What a user-defined constructor is, by the equation that takes it apart (design document
    §16, D54). -/
inductive Role where
  /-- `c(m, sk)` with `d(c(m, sk), pk(sk)) = m`: a signature that reveals its message, as
      `revealSign`. -/
  | recSig
  /-- `c(m, pk(k))` or `c(m, r, pk(k))` with `d(c(…), k) = m`: encryption under a public
      key, as `aenc`. -/
  | penc
  /-- `c(k, m)` without equations, declared a MAC by the proof (`#tamarin_proof_traces roles`):
      public, as the attacker learns nothing from it; its invariant asks the MAC predicate of
      `k`, or a publishable `k` (design document §16, D57). -/
  | mac
  /-- `c(m, k)` without equations, declared a MAC with its key last by the proof (Tamarin's
      `c{m}k`): as `mac`, with the arguments swapped. -/
  | macR
  /-- `c(args)` without equations, declared a key derivation by the proof: the meet of its
      arguments' labels, joined with a label the protocol chooses (`kdfLabel`; corrupt, e.g.,
      once a session that derived this key revealed it; design document §16, D58). -/
  | kdf
  /-- `c(x)` with `d(c(x)) = x`: a transparent constructor (as a one-component tuple), with its
      argument's label (the meet of its arguments' labels) and invariant. -/
  | transp
  /-- `c(x)` without equations, declared a one-way function by the proof (`#tamarin_proof_traces
      roles`): as the builtin hash `h(x)`, with the predicate `uhashPred c x`, which sees `c`
      (design document §16, D86). -/
  | hash
  /-- `c(m, P(A, M(msk)))` with `d(c(m, P(A, M(msk))), Q(A, msk)) = m`: identity-based encryption
      to `A` under the master public key `M(msk)`, decrypted with `A`'s key `Q(A, msk)` (design
      document §16, D75). Public, as `aenc`; its invariant asks the encryption predicate and that
      `m`'s label flows to the label of `Q(A, msk)`, or a publishable `m`. -/
  | ibe (P M Q : String)
  /-- `c(k, n, a, m)` with `d(k, n, c(k, n, a, m)) = m`: authenticated encryption under `k` with a
      nonce `n` and associated data `a` (noise; design document §16, D73). Public, as `senc`; its
      invariant asks that `m`'s label flows to `k`'s and the AEAD predicate of `k`'s usage, `[n, a]`
      and `m`, or a publishable `m` and `k`. -/
  | aead
  /-- `c(k, m, a)` with `d(c(k, m, a), k) = m`: authenticated encryption under `k` with associated
      data `a` (wireguard; D73), as `aead` with the associated data `[a]`. -/
  | aead3
  /-- `c(x, y)` with `d(c(x, y), x) = y` or `d(c(x, y), y) = x` (a simple exclusive or, or a MAC that
      reveals its message to the key's holder; design document §16, D96): public, as `senc`; its
      invariant asks that the labels of `x` and `y` are equivalent and the protocol's predicate
      `xencPred c x y`, or a publishable `x` and `y`. A constructor with both equations has this role. -/
  | xenc
  /-- `c(x, y)` with `d(c(x, y)) = x` or `d(c(x, x)) = x` (a projection; D96): a generic node, with the
      meet of its arguments' labels. -/
  | proj
  /-- `c(k, n, a, m)` with `d(k, n, a, c(k, n, a, m)) = m` and the public projections
      `p1(c(k, n, a, m)) = n` and `p2(c(k, n, a, m)) = a` (or one of them): authenticated encryption
      whose nonce `n` and associated data `a` can be read off the ciphertext (csf19-wrapping's
      `senc/4` with `getIV` and `getTag`; design document §16, D89). Public, as `aead`; its invariant
      asks in addition that `n` and `a` are publishable. -/
  | aead4
  /-- `c(F(x), S(x)) = x`: `c` rebuilds a value from two of its parts (`concat(first(x),
      second(x)) = x`, the NAXOS and UM models; design document §16, D95). `c`, `F` and `S` keep the
      generic shape (the meet of their arguments' labels); `KnownEqs` asks that `F` and `S` are
      public symbols without a role (`Role.Ok`), so `F(x)` is as secret as `x`. -/
  | eta (F S : String)
  /-- `c(m, k)` with `d(c(m, k), k) = m`, declared symmetric encryption by the proof (design document
      §14 item 37, D202): the builtin `senc(m, k)`'s label rule (public; its invariant asks that
      `m`'s label flows to `k`'s and the encryption predicate of `k`, or a publishable `m` and `k`), as
      for a blinding `blind(m, r)` whose factor `r` stays secret. The equation is handled by
      `TamarinDyLean/ProtocolProofs/BlindSig.lean`, not by `KnownEqs`. -/
  | sencR
  /-- `c(sk, m)` with `d(pk(sk), c(sk, m)) = m`: a signature that reveals its message, with the key
      first (StatVerif's `sign(xsk, xm)`, D202): `revealSign(m, sk)`'s label rule. The equation is
      handled by `TamarinDyLean/ProtocolProofs/BlindSig.lean`, not by `KnownEqs`. -/
  | recSigR
  /-- A user-defined exclusive-or symbol whose sums use pad-group parity. -/
  | padSum
  deriving DecidableEq, Repr

/-- The roles of a theory's user-defined constructors. The proof setup takes them from the
    theory's equations (`rolesOf`); `KnownEqs` checks that they fit. -/
class AppRoles where
  role : String → Option Role
  /-- The private symbols of the theory (`privOf sig`). -/
  priv : String → Bool := fun _ => false

/-- The builtins' symbols, whose label rules are fixed: they have no role. -/
def reserved : List String :=
  destructors ++ ["pair", "pk", "senc", "aenc", "sign", "revealSign", "h", "true", "union", "xor", "zero"] ++
    Signature.dhSyms ++ Signature.bpSyms

/-- The key `k` of a public key `pk(k)`. -/
def pkKey? (p : Bytes) : Option Bytes :=
  match p.view? AppF with
  | some ⟨"pk", [k]⟩ => some k
  | _ => none

theorem pkKey?_node (k : Bytes) : pkKey? (node "pk" [k]) = some k := by
  simp [pkKey?, node_view]

/-- The decryption key `Q(A, msk)` of an identity-based public key `P(A, M(msk))` (role `ibe`). -/
def ibeKey? (P M Q : String) (p : Bytes) : Option Bytes :=
  match p.view? AppF with
  | some ⟨P', [a, mp]⟩ =>
    if P' = P then
      match mp.view? AppF with
      | some ⟨M', [msk]⟩ => if M' = M then some (node Q [a, msk]) else none
      | _ => none
    else none
  | _ => none

theorem ibeKey?_node (P M Q : String) (a msk : Bytes) :
    ibeKey? P M Q (node P [a, node M [msk]]) = some (node Q [a, msk]) := by
  simp [ibeKey?, node_view]

/-- The label that is corrupt iff `P`. -/
def Label.ofProp (P : Prop) : Label where
  IsCorrupt _ := P
  isCorrupt_mono := fun _ _ _ h => h

/-- Well-formed: all arguments are. -/
def wfRule (args : List Bytes) (g : Bytes → BytesWellFormedT) : BytesWellFormedT :=
  fun tr => ∀ a ∈ args, g a tr

variable [AppPreds] [AppRoles]

/-- The exponent's part of the label of a power `b^e` (design document §16, D69): corrupt iff for
    some product `f` of atoms of `e` whose power is public (`dhPub`, or `f` without atoms), the
    atoms in which `e` and `f` differ are corrupt; the attacker raises the public `g^f` to the
    known `e/f`. With the default `dhPub`, all occurrences of atoms of `e` but at most one are
    corrupt (D56). -/
def Label.dhPart (g : Bytes → Label) (e : Bytes) : Label where
  IsCorrupt tr := ∃ f, (∀ a, fw (dhFactors f) a ≠ 0 → a ∈ dhAtoms e) ∧
    ((∀ a, fw (dhFactors f) a = 0) ∨ (AppPreds.dhPub f).IsCorrupt tr) ∧
    ∀ a ∈ dhAtoms e, fw (dhFactors e) a ≠ fw (dhFactors f) a → (g a).IsCorrupt tr
  isCorrupt_mono tr1 tr2 hle := fun ⟨f, hs, hp, h⟩ =>
    ⟨f, hs, hp.imp id ((AppPreds.dhPub f).isCorrupt_mono tr1 tr2 hle),
      fun a ha hne => (g a).isCorrupt_mono tr1 tr2 hle (h a ha hne)⟩

/-- The scalar's part of the label of a point `pmult(s, Q)` (D153), for the public scalars `P` of
    `Q`: as `Label.dhPart`, with `P` for the public powers. -/
def Label.ptPart (P : Bytes → Label) (g : Bytes → Label) (e : Bytes) : Label where
  IsCorrupt tr := ∃ f, (∀ a, fw (dhFactors f) a ≠ 0 → a ∈ dhAtoms e) ∧
    ((∀ a, fw (dhFactors f) a = 0) ∨ (P f).IsCorrupt tr) ∧
    ∀ a ∈ dhAtoms e, fw (dhFactors e) a ≠ fw (dhFactors f) a → (g a).IsCorrupt tr
  isCorrupt_mono tr1 tr2 hle := fun ⟨f, hs, hp, h⟩ =>
    ⟨f, hs, hp.imp id ((P f).isCorrupt_mono tr1 tr2 hle),
      fun a ha hne => (g a).isCorrupt_mono tr1 tr2 hle (h a ha hne)⟩

/-- **The exponent's part of a power `b^e`, by the base** (D210): as `Label.dhPart`, with the public
    powers of the base `b` (`AppPreds.dhPubB b`). This is the label rule of `exp(b, e)`; with the
    default `dhPubB` it is `Label.dhPart` (`Label.dhPartB_eq_dhPart`). -/
def Label.dhPartB (b : Bytes) (g : Bytes → Label) (e : Bytes) : Label :=
  Label.ptPart (AppPreds.dhPubB b) g e

/-- The protocol's public powers do not depend on the base (the default of `dhPubB`). -/
def DHBaseUnaware : Prop := ∀ b f, AppPreds.dhPubB b f = AppPreds.dhPub f

/-- With base-unaware public powers, the part of a power by its base is the old part. -/
theorem Label.dhPartB_eq_dhPart (hB : DHBaseUnaware) (b : Bytes) (g : Bytes → Label) (e : Bytes) :
    Label.dhPartB b g e = Label.dhPart g e := by
  unfold Label.dhPartB
  rw [show AppPreds.dhPubB b = AppPreds.dhPub from funext (hB b)]
  rfl

/-- The pairing base `em(p, q)` of two base points, with its arguments sorted (as `mkEm` builds it). -/
def emNode (p q : Bytes) : Bytes :=
  if compare p q != .gt then node "em" [p, q] else node "em" [q, p]

/-- Publishable, given the invariant `g` of the value. -/
def pubWith [Bytes.label.Def] (g : Bytes → BytesInvariantT) (tr : ProofTrace) (m : Bytes) : Prop :=
  g m tr ∧ (Bytes.label m tr).CanFlow Label.pub tr.erase

/-- The encryption of `m` under `k` is honest: `m`'s label flows to `k`'s, and the
    encryption predicate of `k`'s usage holds. -/
def encOk [Bytes.WellFormed.Def] [Bytes.usage.Def] [Bytes.label.Def] (tr : ProofTrace) (m k : Bytes) : Prop :=
  (Bytes.label m tr).CanFlow (Bytes.label k tr) tr.erase ∧ AppPreds.encPredK k (Bytes.usage k tr) m tr

/-- `e` is a pad of the group `grp` (design document §16, D87), given the labels `g`: its usage names the
    group, and its label is the group's. -/
def padIn [Bytes.usage.Def] (tr : ProofTrace) (g : Bytes → Label) (grp e : Bytes) : Prop :=
  AppPreds.padOf (Bytes.usage e tr) = some grp ∧ g e = AppPreds.padLabel grp

open Classical in
/-- The number of pads of the group `grp` among `xs` (D87). -/
noncomputable def padCount [Bytes.usage.Def] (tr : ProofTrace) (g : Bytes → Label) (grp : Bytes) (xs : List Bytes) : Nat :=
  xs.countP (fun e => decide (padIn tr g grp e))

/-- **The label of an exclusive or of the elements `xs`** (D87): the meet of the labels of its elements that
    are not pads, and of the labels of the groups with an odd number of pads in it (pads of a group that
    occur an even number of times cancel, as one-time pads). Without pads, the meet of its elements'
    labels, as for a generic node. -/
def xorLabel [Bytes.usage.Def] (tr : ProofTrace) (xs : List Bytes) (g : Bytes → Label) : Label where
  IsCorrupt trL := (∀ e ∈ xs, (∀ grp, ¬ padIn tr g grp e) → (g e).IsCorrupt trL) ∧
    ∀ grp, padCount tr g grp xs % 2 = 1 → (AppPreds.padLabel grp).IsCorrupt trL
  isCorrupt_mono t1 t2 hle h := ⟨fun e he hp => (g e).isCorrupt_mono _ _ hle (h.1 e he hp),
    fun grp hg => (AppPreds.padLabel grp).isCorrupt_mono _ _ hle (h.2 grp hg)⟩

/-- An odd number of pads of a group: one of them is there. -/
theorem exists_pad_of_odd [Bytes.usage.Def] {tr : ProofTrace} {g : Bytes → Label} {grp : Bytes} {xs : List Bytes}
    (h : padCount tr g grp xs % 2 = 1) : ∃ e ∈ xs, padIn tr g grp e := by
  have hpos : 0 < padCount tr g grp xs := by omega
  unfold padCount at hpos
  obtain ⟨e, he, hp⟩ := List.countP_pos_iff.1 hpos
  exact ⟨e, he, by simpa using hp⟩

/-- The symbols whose invariant says more than that the arguments satisfy theirs. -/
inductive Shape where
  | senc (m k : Bytes)
  | aenc (m p : Bytes)
  | ienc (m p : Bytes) (P M Q : String)
  | aead (k m : Bytes) (ad : List Bytes)
  /-- Authenticated encryption whose associated data `ad` is public (role `aead4`, D89). -/
  | aeadP (k m : Bytes) (ad : List Bytes)
  | sign (m sk : Bytes)
  | revealSign (m sk : Bytes)
  | hash (x : Bytes)
  | uhash (f : String) (x : Bytes)
  | exp (b e : Bytes)
  /-- A point `pmult(s, q)` of bilinear pairing (D153). -/
  | pmult (s q : Bytes)
  | priv (f : String) (args : List Bytes)
  | mac (k m : Bytes)
  | kdf (f : String) (args : List Bytes)
  | xsum (xs : List Bytes)
  | xenc (c : String) (a b : Bytes)
  | other

/-- The shape of a node of a user constructor with a role. -/
def roleShape (f : String) : Option Role → List Bytes → Shape
  | some .kdf, args => .kdf f args
  | some .padSum, args => .xsum args
  | some .recSig, [m, sk] => .revealSign m sk
  | some .penc, [m, p] => .aenc m p
  | some .penc, [m, _, p] => .aenc m p
  | some (.ibe P M Q), [m, p] => .ienc m p P M Q
  | some .aead, [k, n, a, m] => .aead k m [n, a]
  | some .aead3, [k, m, a] => .aead k m [a]
  | some .aead4, [k, n, a, m] => .aeadP k m [n, a]
  | some .mac, [k, m] => .mac k m
  | some .macR, [m, k] => .mac k m
  | some .hash, [x] => .uhash f x
  | some .xenc, [a, b] => .xenc f a b
  | some .sencR, [m, k] => .senc m k
  | some .recSigR, [sk, m] => .revealSign m sk
  | _, _ => .other

def shape (f : String) (args : List Bytes) : Shape :=
  match f, args with
  | "senc", [m, k] => .senc m k
  | "aenc", [m, p] => .aenc m p
  | "sign", [m, sk] => if AppRoles.role "sign" = some .recSig then .revealSign m sk else .sign m sk
  | "revealSign", [m, sk] => .revealSign m sk
  | "h", [x] => .hash x
  | "exp", [b, e] => .exp b e
  | "pmult", [s, q] => .pmult s q
  | "xor", xs => .xsum xs
  | f, args =>
    if f ∈ reserved then .other else
    match AppRoles.role f with
    | some ρ => roleShape f (some ρ) args
    | none => if AppRoles.priv f then .priv f args else .other

/-- The label of a public key `pk(args)` (D88): public, unless the protocol chose a label for
    public keys (`AppPreds.pkLabel`); then that label joined with the key's. -/
def pkRule (args : List Bytes) (g : Bytes → Label) : Label :=
  match AppPreds.pkLabel with
  | none => Label.pub
  | some L =>
    match args with
    | [k] => (L k).join (g k)
    | _ => Label.pub

/-- The label of a point `pmult(s, q)` (D153): the meet of `s`'s and `q`'s labels by default
    (D132); with the protocol's public scalars `P` (`AppPreds.ptPub`), `q`'s label and the part of
    `s` for `P q`. -/
def pmultLabel (s q : Bytes) (g : Bytes → Label) : Label :=
  match AppPreds.ptPub with
  | none => [s, q].foldr (fun a l => (g a).meet l) Label.pub
  | some P => (g q).meet (Label.ptPart (P q) g s)

/-- The protocol can release a ciphertext after an event, as happens when a client forwards
    a ticket. Knowledge of both encryption inputs always suffices to construct the ciphertext. -/
def sencRule (m k : Bytes) (u : Usage) (g : Bytes → Label) : Label :=
  if AppPreds.sencMeet m k then (g m).meet (g k) else
  match AppPreds.sencRelease with
  | none => Label.pub
  | some release => (release m u).join ((g m).meet (g k))

/-- The label of `f(args)`, given the labels `g` of the arguments: public for a destructor (or the
    meet of the arguments' labels, if the protocol asks, D65), for `pk` by `pkRule` (public by
    default, D88), otherwise by the node's shape. -/
def labelRule [Bytes.usage.Def] (tr : ProofTrace) (f : String) (args : List Bytes)
    (g : Bytes → Label) : Label :=
  if f ∈ destructors ∨ f = "pk" then
    (if f ∈ destructors ∧ AppPreds.destMeet f = true then args.foldr (fun a l => (g a).meet l) Label.pub
     else if f = "pk" then pkRule args g else Label.pub) else
  match shape f args with
  | .senc m k => sencRule m k (k.usage tr) g
  | .aenc _ _ => Label.pub
  | .ienc _ _ _ _ _ => Label.pub
  | .aead _ _ _ => Label.pub
  | .aeadP _ _ _ => Label.pub
  | .sign _ _ => Label.pub
  | .revealSign m _ => g m
  | .hash x => ((Label.ofProp (AppPreds.commit (Bytes.usage x tr))).join (g x)).join (AppPreds.hashLabel x)
  | .uhash f x => ((Label.ofProp (AppPreds.ucommit f (Bytes.usage x tr))).join (g x)).join (AppPreds.hashLabel x)
  | .exp b e => (g b).meet (Label.dhPartB b g e)
  | .pmult s q => pmultLabel s q g
  | .priv h xs => AppPreds.privLabel h xs
  | .mac _ _ => Label.pub
  | .kdf h xs => (AppPreds.kdfLabel h xs).join (xs.foldr (fun a l => (g a).meet l) Label.pub)
  | .xsum xs => xorLabel tr xs g
  | .xenc _ _ _ => Label.pub
  | .other => args.foldr (fun a l => (g a).meet l) Label.pub

/-- What the invariant of a node of shape `s` says besides its arguments' invariants. -/
def invExtra [Bytes.WellFormed.Def] [Bytes.usage.Def] [Bytes.label.Def] (tr : ProofTrace)
    (g : Bytes → BytesInvariantT) : Shape → Prop
  | .senc m k => encOk tr m k ∨ (pubWith g tr m ∧ pubWith g tr k)
  | .aenc m p =>
    (match pkKey? p with
     | some k => Bytes.WellFormed k tr ∧ (encOk tr m k ∨ pubWith g tr m)
     | none => pubWith g tr m) ∧
    (AppPreds.signPredK p (Bytes.usage p tr) m tr ∨ pubWith g tr p)
  | .ienc m p P M Q =>
    match ibeKey? P M Q p with
    | some k => Bytes.WellFormed k tr ∧ (encOk tr m k ∨ pubWith g tr m)
    | none => pubWith g tr m
  | .aead k m ad =>
    ((Bytes.label m tr).CanFlow (Bytes.label k tr) tr.erase ∧ AppPreds.aeadPred k ad m tr) ∨
      (pubWith g tr m ∧ pubWith g tr k)
  | .aeadP k m ad =>
    (∀ x ∈ ad, pubWith g tr x) ∧
    (((Bytes.label m tr).CanFlow (Bytes.label k tr) tr.erase ∧ AppPreds.aeadPred k ad m tr) ∨
      (pubWith g tr m ∧ pubWith g tr k))
  | .sign m sk => AppPreds.signPredK sk (Bytes.usage sk tr) m tr ∨ pubWith g tr sk
  | .revealSign m sk => AppPreds.signPredK sk (Bytes.usage sk tr) m tr ∨ pubWith g tr sk
  | .hash x => AppPreds.commit (Bytes.usage x tr) → pubWith g tr x ∨ AppPreds.hashPred x tr
  | .uhash f x => AppPreds.ucommit f (Bytes.usage x tr) → pubWith g tr x ∨ AppPreds.uhashPred f x tr
  | .exp _ _ => True
  | .pmult _ _ => True
  | .priv _ _ => True
  | .mac k m => AppPreds.macPred k m tr ∨ pubWith g tr k
  | .kdf _ _ => True
  | .xsum _ => True
  | .xenc c a b =>
    ((Bytes.label a tr).CanFlow (Bytes.label b tr) tr.erase ∧ (Bytes.label b tr).CanFlow (Bytes.label a tr) tr.erase ∧
      AppPreds.xencPred c a b tr) ∨ (pubWith g tr a ∧ pubWith g tr b)
  | .other => True

/-- The invariant of `f(args)`, given the invariants `g` of the arguments. -/
def invRule [Bytes.WellFormed.Def] [Bytes.usage.Def] [Bytes.label.Def] (tr : ProofTrace)
    (f : String) (args : List Bytes) (g : Bytes → BytesInvariantT) : Prop :=
  (∀ a ∈ readsOf args, g a tr) ∧ invExtra tr g (shape f args)

/-- **The label theory of the generic nodes**, as DyLean's part of `Bytes`. Nodes have no
    usage: keys are random values, whose usage is chosen when they are generated. -/
def App.invariants : Bytes.Invariants.Part AppF where
  WellFormed := fun x rec => wfRule (readsOf x.args) (AppF.onReads (fun _ => False) x (fun y h => rec y h))
  usage := fun _ _ _ => Usage.nothing
  label := fun x rec tr => labelRule tr x.sym x.args (fun y => AppF.onReads (fun _ => Label.pub) x (fun y h => rec y h) y tr)
  Invariant := fun x rec tr => invRule tr x.sym x.args (AppF.onReads (fun _ => False) x (fun y h => rec y h))

end Rules

/-! ## Congruence: the rules only look at the arguments -/

section Congr

variable [Bytes.Def] [Bytes.Has AppF] [ExecTrace.Def] [ProofTrace.Def] [AppPreds] [AppRoles]

/-- The values a shape names. -/
def Shape.args : Shape → List Bytes
  | .senc m k => [m, k]
  | .aenc m p => [m, p]
  | .ienc m p _ _ _ => [m, p]
  | .aead k m ad => k :: m :: ad
  | .aeadP k m ad => k :: m :: ad
  | .sign m sk => [m, sk]
  | .revealSign m sk => [m, sk]
  | .hash x => [x]
  | .uhash _ x => [x]
  | .exp b e => [b, e]
  | .pmult s q => [s, q]
  | .priv _ xs => xs
  | .mac k m => [k, m]
  | .kdf _ xs => xs
  | .xsum xs => xs
  | .xenc _ a b => [a, b]
  | .other => []

omit [ExecTrace.Def] [ProofTrace.Def] [AppPreds] [AppRoles] in
theorem roleShape_args {f : String} {o : Option Role} {args : List Bytes} {s : Shape} (h : roleShape f o args = s) :
    ∀ b ∈ s.args, b ∈ args := by
  unfold roleShape at h
  split at h <;> subst h <;> intro b hb
  all_goals first
    | (simp_all [Shape.args]; done)
    | (simp only [Shape.args, List.mem_cons, List.not_mem_nil, or_false] at hb
       rcases hb with rfl | rfl <;> simp; done)
    | (simp only [Shape.args, List.mem_cons, List.not_mem_nil, or_false] at hb
       rcases hb with rfl | rfl | rfl | rfl <;> simp)

omit [ExecTrace.Def] [ProofTrace.Def] [AppPreds] in
/-- The values a node's shape names are among its arguments. -/
theorem shape_args {f : String} {args : List Bytes} {s : Shape} (h : shape f args = s) :
    ∀ b ∈ s.args, b ∈ args := by
  unfold shape at h
  repeat' split at h
  all_goals first
    | (subst h; intro b hb; simp_all [Shape.args]; done)
    | exact roleShape_args h

omit [ExecTrace.Def] [ProofTrace.Def] [AppPreds] in
theorem shape_senc {f : String} {args : List Bytes} {m k : Bytes} (h : shape f args = .senc m k) :
    m ∈ args ∧ k ∈ args := ⟨shape_args h m (by simp [Shape.args]), shape_args h k (by simp [Shape.args])⟩

omit [ExecTrace.Def] [ProofTrace.Def] [AppPreds] in
theorem shape_aenc {f : String} {args : List Bytes} {m p : Bytes} (h : shape f args = .aenc m p) :
    m ∈ args ∧ p ∈ args := ⟨shape_args h m (by simp [Shape.args]), shape_args h p (by simp [Shape.args])⟩

omit [ExecTrace.Def] [ProofTrace.Def] [AppPreds] in
theorem shape_aead {f : String} {args : List Bytes} {k m : Bytes} {ad : List Bytes}
    (h : shape f args = .aead k m ad) : k ∈ args ∧ m ∈ args ∧ ∀ x ∈ ad, x ∈ args :=
  ⟨shape_args h k (by simp [Shape.args]), shape_args h m (by simp [Shape.args]),
    fun x hx => shape_args h x (by simp [Shape.args, hx])⟩

omit [ExecTrace.Def] [ProofTrace.Def] [AppPreds] in
theorem shape_aeadP {f : String} {args : List Bytes} {k m : Bytes} {ad : List Bytes}
    (h : shape f args = .aeadP k m ad) : k ∈ args ∧ m ∈ args ∧ ∀ x ∈ ad, x ∈ args :=
  ⟨shape_args h k (by simp [Shape.args]), shape_args h m (by simp [Shape.args]),
    fun x hx => shape_args h x (by simp [Shape.args, hx])⟩

omit [ExecTrace.Def] [ProofTrace.Def] [AppPreds] in
theorem shape_ienc {f : String} {args : List Bytes} {m p : Bytes} {P M Q : String}
    (h : shape f args = .ienc m p P M Q) : m ∈ args ∧ p ∈ args :=
  ⟨shape_args h m (by simp [Shape.args]), shape_args h p (by simp [Shape.args])⟩

omit [ExecTrace.Def] [ProofTrace.Def] [AppPreds] in
theorem shape_sign {f : String} {args : List Bytes} {m sk : Bytes} (h : shape f args = .sign m sk) :
    m ∈ args ∧ sk ∈ args := ⟨shape_args h m (by simp [Shape.args]), shape_args h sk (by simp [Shape.args])⟩

omit [ExecTrace.Def] [ProofTrace.Def] [AppPreds] in
theorem shape_revealSign {f : String} {args : List Bytes} {m sk : Bytes}
    (h : shape f args = .revealSign m sk) : m ∈ args ∧ sk ∈ args :=
  ⟨shape_args h m (by simp [Shape.args]), shape_args h sk (by simp [Shape.args])⟩

omit [ExecTrace.Def] [ProofTrace.Def] [AppPreds] in
theorem shape_hash {f : String} {args : List Bytes} {x : Bytes} (h : shape f args = .hash x) :
    x ∈ args := shape_args h x (by simp [Shape.args])

omit [ExecTrace.Def] [ProofTrace.Def] [AppPreds] in
theorem shape_uhash {f : String} {args : List Bytes} {c : String} {x : Bytes} (h : shape f args = .uhash c x) :
    x ∈ args := shape_args h x (by simp [Shape.args])

omit [ExecTrace.Def] [ProofTrace.Def] [AppPreds] in
theorem shape_mac {f : String} {args : List Bytes} {k m : Bytes} (h : shape f args = .mac k m) :
    k ∈ args ∧ m ∈ args := ⟨shape_args h k (by simp [Shape.args]), shape_args h m (by simp [Shape.args])⟩

omit [ExecTrace.Def] [ProofTrace.Def] [AppPreds] in
theorem shape_xenc {f : String} {args : List Bytes} {c : String} {a b : Bytes} (h : shape f args = .xenc c a b) :
    a ∈ args ∧ b ∈ args := ⟨shape_args h a (by simp [Shape.args]), shape_args h b (by simp [Shape.args])⟩

omit [ExecTrace.Def] [ProofTrace.Def] [AppPreds] in
theorem shape_senc_eq (m k : Bytes) : shape "senc" [m, k] = .senc m k := rfl
omit [ExecTrace.Def] [ProofTrace.Def] [AppPreds] in
theorem shape_aenc_eq (m p : Bytes) : shape "aenc" [m, p] = .aenc m p := rfl
omit [ExecTrace.Def] [ProofTrace.Def] [AppPreds] in
theorem shape_sign_eq (m sk : Bytes) (hs : AppRoles.role "sign" ≠ some .recSig) :
    shape "sign" [m, sk] = .sign m sk := by
  simp [shape, hs]

omit [ExecTrace.Def] [ProofTrace.Def] [AppPreds] in
/-- A theory whose equations take a message out of the builtin `sign` (`checksign(sign(m, k), pk(k)) = m`,
    role `recSig`) gives `sign` the label rule of `revealSign` (design document §16, D74). -/
theorem shape_sign_rec (m sk : Bytes) (hs : AppRoles.role "sign" = some .recSig) :
    shape "sign" [m, sk] = .revealSign m sk := by
  simp [shape, hs]
omit [ExecTrace.Def] [ProofTrace.Def] [AppPreds] in
theorem shape_hash_eq (x : Bytes) : shape "h" [x] = .hash x := rfl

omit [ExecTrace.Def] [ProofTrace.Def] [AppPreds] [AppRoles] in
theorem roleShape_ne_priv {f : String} {o : Option Role} {args : List Bytes} {h : String} {xs : List Bytes} :
    roleShape f o args ≠ .priv h xs := by
  unfold roleShape; split <;> intro he <;> cases he

omit [ExecTrace.Def] [ProofTrace.Def] [AppPreds] in
/-- Only a private symbol without a role has the shape `priv`. -/
theorem shape_priv {f : String} {args : List Bytes} {h : String} {xs : List Bytes}
    (hs : shape f args = .priv h xs) : f ∉ reserved ∧ AppRoles.priv f = true := by
  unfold shape at hs
  repeat' split at hs
  all_goals first
    | (cases hs; done)
    | exact absurd hs roleShape_ne_priv
    | (constructor <;> assumption)

omit [ExecTrace.Def] [ProofTrace.Def] [AppPreds] in
theorem shape_exp {f : String} {args : List Bytes} {b e : Bytes} (h : shape f args = .exp b e) :
    b ∈ args ∧ e ∈ args := ⟨shape_args h b (by simp [Shape.args]), shape_args h e (by simp [Shape.args])⟩

omit [ExecTrace.Def] [ProofTrace.Def] [AppPreds] in
theorem shape_exp_eq (b e : Bytes) : shape "exp" [b, e] = .exp b e := rfl

theorem labelRule_senc_full [Bytes.usage.Def] (tr : ProofTrace) (m k : Bytes) (g : Bytes → Label) :
    labelRule tr "senc" [m, k] g = sencRule m k (k.usage tr) g := by
  unfold labelRule
  rw [if_neg (by decide)]
  rfl

/-- Without a release condition, symmetric encryption keeps its public or meet label. -/
theorem labelRule_senc [Bytes.usage.Def] (tr : ProofTrace) (m k : Bytes) (g : Bytes → Label)
    (hr : AppPreds.sencRelease = none := by rfl) :
    labelRule tr "senc" [m, k] g = if AppPreds.sencMeet m k then (g m).meet (g k) else Label.pub := by
  rw [labelRule_senc_full]
  simp [sencRule, hr]

theorem labelRule_exp [Bytes.usage.Def] (tr : ProofTrace) (b e : Bytes) (g : Bytes → Label) :
    labelRule tr "exp" [b, e] g = (g b).meet (Label.dhPartB b g e) := by
  unfold labelRule
  rw [if_neg (by decide)]
  rfl

theorem dhPart_congr {e : Bytes} {g g' : Bytes → Label} (h : ∀ a ∈ dhAtoms e, g a = g' a) :
    Label.dhPart g e = Label.dhPart g' e := by
  apply Label.ext
  intro tr
  simp only [Label.dhPart]
  apply propext
  constructor
  · rintro ⟨f, hs, hp, hx⟩; exact ⟨f, hs, hp, fun a ha hne => h a ha ▸ hx a ha hne⟩
  · rintro ⟨f, hs, hp, hx⟩; exact ⟨f, hs, hp, fun a ha hne => (h a ha).symm ▸ hx a ha hne⟩

theorem ptPart_congr {P : Bytes → Label} {e : Bytes} {g g' : Bytes → Label} (h : ∀ a ∈ dhAtoms e, g a = g' a) :
    Label.ptPart P g e = Label.ptPart P g' e := by
  apply Label.ext
  intro tr
  simp only [Label.ptPart]
  apply propext
  constructor
  · rintro ⟨f, hs, hp, hx⟩; exact ⟨f, hs, hp, fun a ha hne => h a ha ▸ hx a ha hne⟩
  · rintro ⟨f, hs, hp, hx⟩; exact ⟨f, hs, hp, fun a ha hne => (h a ha).symm ▸ hx a ha hne⟩

theorem foldr_meet_congr {args : List Bytes} {g g' : Bytes → Label} (h : ∀ a ∈ args, g a = g' a) :
    args.foldr (fun a l => (g a).meet l) Label.pub = args.foldr (fun a l => (g' a).meet l) Label.pub := by
  induction args with
  | nil => rfl
  | cons a as ih =>
    simp only [List.foldr_cons]
    rw [h a (by simp), ih (fun b hb => h b (List.mem_cons_of_mem _ hb))]

/-- Pads at one trace are pads at another, for the same labels and usages. -/
theorem padIn_congr [Bytes.usage.Def] {tr1 tr2 : ProofTrace} {g g' : Bytes → Label} {grp e : Bytes}
    (h : g e = g' e) (hu : Bytes.usage e tr1 = Bytes.usage e tr2) : padIn tr1 g grp e ↔ padIn tr2 g' grp e := by
  simp only [padIn, h, hu]

/-- `xorLabel` reads only the labels and usages of the elements (D87). -/
theorem xorLabel_congr [Bytes.usage.Def] {tr1 tr2 : ProofTrace} {xs : List Bytes} {g g' : Bytes → Label}
    (h : ∀ a ∈ xs, g a = g' a) (hu : ∀ a ∈ xs, Bytes.usage a tr1 = Bytes.usage a tr2) :
    xorLabel tr1 xs g = xorLabel tr2 xs g' := by
  have hp : ∀ grp, ∀ e ∈ xs, padIn tr1 g grp e ↔ padIn tr2 g' grp e :=
    fun grp e he => padIn_congr (h e he) (hu e he)
  have hc : ∀ grp, padCount tr1 g grp xs = padCount tr2 g' grp xs := by
    intro grp; unfold padCount
    exact List.countP_congr (fun e he => by simp only [decide_eq_true_eq]; exact hp grp e he)
  apply Label.ext
  intro trL
  apply propext
  simp only [xorLabel]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun e he hn => ?_, fun grp hg => h2 grp (by rw [hc grp]; exact hg)⟩
    rw [← h e he]
    exact h1 e he (fun grp hpg => hn grp ((hp grp e he).1 hpg))
  · rintro ⟨h1, h2⟩
    refine ⟨fun e he hn => ?_, fun grp hg => h2 grp (by rw [← hc grp]; exact hg)⟩
    rw [h e he]
    exact h1 e he (fun grp hpg => hn grp ((hp grp e he).2 hpg))

theorem pkRule_congr {args : List Bytes} {g g' : Bytes → Label} (h : ∀ a ∈ args, g a = g' a) :
    pkRule args g = pkRule args g' := by
  unfold pkRule
  split
  · rfl
  · match args, h with
    | [k], h => show (_ : Label).join (g k) = (_ : Label).join (g' k); rw [h k (by simp)]
    | [], _ => rfl
    | _ :: _ :: _, _ => rfl

theorem labelRule_congr [Bytes.usage.Def] {tr1 tr2 : ProofTrace} {f : String} {args : List Bytes}
    {g g' : Bytes → Label} (h : ∀ a ∈ readsOf args, g a = g' a)
    (hu : ∀ a ∈ args, Bytes.usage a tr1 = Bytes.usage a tr2) :
    labelRule tr1 f args g = labelRule tr2 f args g' := by
  have h' : ∀ a ∈ args, g a = g' a := fun a ha => h a (mem_readsOf_of_mem ha)
  unfold labelRule
  split
  · split
    · exact foldr_meet_congr h'
    · split
      · exact pkRule_congr h'
      · rfl
  · cases hs : shape f args with
    | senc m k =>
      obtain ⟨hm, hk⟩ := shape_senc hs
      change sencRule m k (k.usage tr1) g = sencRule m k (k.usage tr2) g'
      simp only [sencRule, h' m hm, h' k hk, hu k hk]
    | aenc => rfl
    | ienc => rfl
    | aead => rfl
    | aeadP => rfl
    | sign => rfl
    | revealSign m sk => exact h' m (shape_revealSign hs).1
    | hash x =>
      have hx := shape_hash hs
      show ((Label.ofProp (AppPreds.commit (Bytes.usage x tr1))).join (g x)).join (AppPreds.hashLabel x) =
        ((Label.ofProp (AppPreds.commit (Bytes.usage x tr2))).join (g' x)).join (AppPreds.hashLabel x)
      rw [hu x hx, h' x hx]
    | uhash c x =>
      have hx := shape_uhash hs
      show ((Label.ofProp (AppPreds.ucommit c (Bytes.usage x tr1))).join (g x)).join (AppPreds.hashLabel x) =
        ((Label.ofProp (AppPreds.ucommit c (Bytes.usage x tr2))).join (g' x)).join (AppPreds.hashLabel x)
      rw [hu x hx, h' x hx]
    | exp b e =>
      obtain ⟨hb, he⟩ := shape_exp hs
      show (g b).meet (Label.dhPartB b g e) = (g' b).meet (Label.dhPartB b g' e)
      rw [h' b hb]
      exact congrArg _ (ptPart_congr (fun a ha => h a (mem_readsOf_atom he ha)))
    | pmult s q =>
      have hsa : s ∈ args := shape_args hs s (by simp [Shape.args])
      have hqa : q ∈ args := shape_args hs q (by simp [Shape.args])
      show pmultLabel s q g = pmultLabel s q g'
      unfold pmultLabel
      split
      · exact foldr_meet_congr fun a ha => h' a (by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl | rfl
          · exact hsa
          · exact hqa)
      · rw [h' q hqa, ptPart_congr (fun a ha => h a (mem_readsOf_atom hsa ha))]
    | priv => rfl
    | mac => rfl
    | kdf h xs =>
      have hx : ∀ a ∈ xs, a ∈ args := fun a ha => shape_args hs a (by simpa [Shape.args] using ha)
      show (AppPreds.kdfLabel h xs).join (xs.foldr (fun a l => (g a).meet l) Label.pub) =
        (AppPreds.kdfLabel h xs).join (xs.foldr (fun a l => (g' a).meet l) Label.pub)
      rw [foldr_meet_congr (fun a ha => h' a (hx a ha))]
    | xsum xs =>
      have hx : ∀ a ∈ xs, a ∈ args := fun a ha => shape_args hs a (by simpa [Shape.args] using ha)
      exact xorLabel_congr (fun a ha => h' a (hx a ha)) (fun a ha => hu a (hx a ha))
    | xenc => rfl
    | other => exact foldr_meet_congr h'

end Congr

/-! ## Stability as the trace grows -/

section Lawful

variable [Bytes.Def] [Bytes.Has AppF] [ExecTrace.Def] [ProofTrace.Def] [AppPreds] [AppRoles]

/-- The protocol's predicates hold on later traces. -/
class AppPredsLater [Bytes.Invariants.Def] where
  encPred_later : [Bytes.WellFormed.mono.Proof] → [Bytes.usage.mono.Proof] → [Bytes.label.mono.Proof] →
    ∀ u m (tr1 tr2 : ProofTrace), Bytes.WellFormed m tr1 → tr1 ≤ tr2 →
      AppPreds.encPred u m tr1 → AppPreds.encPred u m tr2
  signPred_later : [Bytes.WellFormed.mono.Proof] → [Bytes.usage.mono.Proof] → [Bytes.label.mono.Proof] →
    ∀ u m (tr1 tr2 : ProofTrace), Bytes.WellFormed m tr1 → tr1 ≤ tr2 →
      AppPreds.signPred u m tr1 → AppPreds.signPred u m tr2
  hashPred_later : [Bytes.WellFormed.mono.Proof] → [Bytes.usage.mono.Proof] → [Bytes.label.mono.Proof] →
    ∀ x (tr1 tr2 : ProofTrace), Bytes.WellFormed x tr1 → tr1 ≤ tr2 →
      AppPreds.hashPred x tr1 → AppPreds.hashPred x tr2
  macPred_later : [Bytes.WellFormed.mono.Proof] → [Bytes.usage.mono.Proof] → [Bytes.label.mono.Proof] →
    ∀ k m (tr1 tr2 : ProofTrace), Bytes.WellFormed k tr1 → Bytes.WellFormed m tr1 → tr1 ≤ tr2 →
      AppPreds.macPred k m tr1 → AppPreds.macPred k m tr2 := by
    intro _ _ _ _ _ _ _ _ _ _ h; exact h
  aeadPred_later : [Bytes.WellFormed.mono.Proof] → [Bytes.usage.mono.Proof] → [Bytes.label.mono.Proof] →
    ∀ k ad m (tr1 tr2 : ProofTrace), Bytes.WellFormed k tr1 → (∀ x ∈ ad, Bytes.WellFormed x tr1) →
      Bytes.WellFormed m tr1 → tr1 ≤ tr2 → AppPreds.aeadPred k ad m tr1 → AppPreds.aeadPred k ad m tr2 := by
    intro _ _ _ _ _ _ _ _ _ _ _ _ h; exact h
  xencPred_later : [Bytes.WellFormed.mono.Proof] → [Bytes.usage.mono.Proof] → [Bytes.label.mono.Proof] →
    ∀ c a b (tr1 tr2 : ProofTrace), Bytes.WellFormed a tr1 → Bytes.WellFormed b tr1 → tr1 ≤ tr2 →
      AppPreds.xencPred c a b tr1 → AppPreds.xencPred c a b tr2 := by
    intro _ _ _ _ _ _ _ _ _ _ _ h; exact h
  /-- Either `uhashPred` is the default (it is `hashPred`), or it holds on later traces (D86). -/
  uhashPred_later : (∀ f x (tr : ProofTrace), AppPreds.uhashPred f x tr = AppPreds.hashPred x tr) ∨
    ([Bytes.WellFormed.mono.Proof] → [Bytes.usage.mono.Proof] → [Bytes.label.mono.Proof] →
    ∀ f x (tr1 tr2 : ProofTrace), Bytes.WellFormed x tr1 → tr1 ≤ tr2 →
      AppPreds.uhashPred f x tr1 → AppPreds.uhashPred f x tr2) := by
    exact Or.inl fun _ _ _ => rfl
  /-- Either `encPredK` is the default (it is `encPred`), or it holds on later traces. -/
  encPredK_later : (∀ k u m (tr : ProofTrace), AppPreds.encPredK k u m tr = AppPreds.encPred u m tr) ∨
    ([Bytes.WellFormed.mono.Proof] → [Bytes.usage.mono.Proof] → [Bytes.label.mono.Proof] →
    ∀ k u m (tr1 tr2 : ProofTrace), Bytes.WellFormed k tr1 → Bytes.WellFormed m tr1 → tr1 ≤ tr2 →
      AppPreds.encPredK k u m tr1 → AppPreds.encPredK k u m tr2) := by
    exact Or.inl fun _ _ _ _ => rfl
  /-- Either `signPredK` is the default (it is `signPred`), or it holds on later traces. -/
  signPredK_later : (∀ k u m (tr : ProofTrace), AppPreds.signPredK k u m tr = AppPreds.signPred u m tr) ∨
    ([Bytes.WellFormed.mono.Proof] → [Bytes.usage.mono.Proof] → [Bytes.label.mono.Proof] →
    ∀ k u m (tr1 tr2 : ProofTrace), Bytes.WellFormed k tr1 → Bytes.WellFormed m tr1 → tr1 ≤ tr2 →
      AppPreds.signPredK k u m tr1 → AppPreds.signPredK k u m tr2) := by
    exact Or.inl fun _ _ _ _ => rfl

variable [Bytes.Invariants.Def] [AppPredsLater]

theorem App.invariantsLawful : Bytes.Invariants.Part.Lawful App.invariants where
  wellFormed_mono := by
    intro x ih tr1 tr2 hle h a ha
    simp only [App.invariants, wfRule, AppF.onReads_mem ha] at h ⊢
    have := h a ha
    rw [AppF.onReads_mem ha] at this
    exact ih a (AppF.reads_size ha) tr1 tr2 hle this
  usage_mono := by
    intro x ih tr1 tr2 _ _
    rfl
  label_mono := by
    intro _ x ih tr1 tr2 hle hwf
    simp only [App.invariants, wfRule] at hwf ⊢
    have hwf' : ∀ a ∈ readsOf x.args, Bytes.WellFormed a tr1 := fun a ha => by
      have := hwf a ha; rwa [AppF.onReads_mem ha] at this
    apply labelRule_congr
    · intro a ha
      simp only [AppF.onReads, ha, dite_true]
      exact ih a (AppF.reads_size ha) tr1 tr2 hle (hwf' a ha)
    · intro a ha
      exact Bytes.usage.mono a tr1 tr2 hle (hwf' a (mem_readsOf_of_mem ha))
  wellFormed_of_invariant := by
    intro x ih tr h a ha
    simp only [App.invariants, invRule] at h ⊢
    have := h.1 a ha
    rw [AppF.onReads_mem ha] at this ⊢
    exact ih a (AppF.reads_size ha) tr this
  invariant_mono := by
    intro _ _ _ _ x ih tr1 tr2 hle h
    simp only [App.invariants, invRule] at h ⊢
    obtain ⟨hall, hx⟩ := h
    have hinR : ∀ a ∈ readsOf x.args, Bytes.Invariant a tr1 := fun a ha => by
      have := hall a ha; rwa [AppF.onReads_mem ha] at this
    have hin2R : ∀ a ∈ readsOf x.args, Bytes.Invariant a tr2 := fun a ha =>
      ih a (AppF.reads_size ha) tr1 tr2 hle (hinR a ha)
    have hin : ∀ a ∈ x.args, Bytes.Invariant a tr1 := fun a ha => hinR a (mem_readsOf_of_mem ha)
    have hwf : ∀ a ∈ x.args, Bytes.WellFormed a tr1 := fun a ha =>
      Bytes.wellFormed_of_invariant a tr1 (hin a ha)
    have hin2 : ∀ a ∈ x.args, Bytes.Invariant a tr2 := fun a ha => hin2R a (mem_readsOf_of_mem ha)
    have hlab : ∀ a, Bytes.WellFormed a tr1 → Bytes.label a tr2 = Bytes.label a tr1 := fun a h =>
      (Bytes.label.mono a tr1 tr2 hle h).symm
    have husg : ∀ a, Bytes.WellFormed a tr1 → Bytes.usage a tr2 = Bytes.usage a tr1 := fun a h =>
      (Bytes.usage.mono a tr1 tr2 hle h).symm
    have herase := Trace.erase.mono tr1 tr2 hle
    have hpub : ∀ a ∈ x.args,
        pubWith (AppF.onReads (fun _ => False) x (fun y _ => Bytes.Invariant y)) tr1 a →
        pubWith (AppF.onReads (fun _ => False) x (fun y _ => Bytes.Invariant y)) tr2 a := by
      intro a ha ⟨_, hf⟩
      simp only [pubWith, AppF.onReads_mem (mem_readsOf_of_mem ha)]
      exact ⟨hin2 a ha, by rw [hlab a (hwf a ha)]; exact Label.CanFlow.mono _ _ _ _ herase hf⟩
    have henc : ∀ m k, Bytes.WellFormed m tr1 → Bytes.WellFormed k tr1 → encOk tr1 m k → encOk tr2 m k := by
      intro m k hm hk ⟨hf, hp⟩
      refine ⟨?_, ?_⟩
      · rw [hlab m hm, hlab k hk]; exact Label.CanFlow.mono _ _ _ _ herase hf
      · rw [husg k hk]
        rcases (AppPredsLater.encPredK_later : _ ∨ _) with hd | hmono
        · rw [hd] at hp ⊢; exact AppPredsLater.encPred_later _ m tr1 tr2 hm hle hp
        · exact hmono k _ m tr1 tr2 hk hm hle hp
    have hsig : ∀ m sk, Bytes.WellFormed m tr1 → Bytes.WellFormed sk tr1 →
        AppPreds.signPredK sk (Bytes.usage sk tr1) m tr1 → AppPreds.signPredK sk (Bytes.usage sk tr2) m tr2 := by
      intro m sk hm hsk hp
      rw [husg sk hsk]
      rcases (AppPredsLater.signPredK_later : _ ∨ _) with hd | hmono
      · rw [hd] at hp ⊢; exact AppPredsLater.signPred_later _ m tr1 tr2 hm hle hp
      · exact hmono sk _ m tr1 tr2 hsk hm hle hp
    refine ⟨fun a ha => by rw [AppF.onReads_mem ha]; exact hin2R a ha, ?_⟩
    cases hs : shape x.sym x.args with
    | senc m k =>
      rw [hs] at hx; obtain ⟨hm, hk⟩ := shape_senc hs
      simp only [invExtra] at hx ⊢
      exact hx.imp (henc m k (hwf m hm) (hwf k hk)) (fun h => ⟨hpub m hm h.1, hpub k hk h.2⟩)
    | aenc m p =>
      rw [hs] at hx; obtain ⟨hm, hp⟩ := shape_aenc hs
      simp only [invExtra] at hx ⊢
      refine ⟨?_, hx.2.imp (hsig m p (hwf m hm) (hwf p hp)) (hpub p hp)⟩
      have hx1 := hx.1
      cases hk : pkKey? p with
      | some k =>
        rw [hk] at hx1
        exact ⟨Bytes.WellFormed.mono k tr1 tr2 hle hx1.1, hx1.2.imp (henc m k (hwf m hm) hx1.1) (hpub m hm)⟩
      | none => rw [hk] at hx1; exact hpub m hm hx1
    | ienc m p P M Q =>
      rw [hs] at hx; obtain ⟨hm, -⟩ := shape_ienc hs
      simp only [invExtra] at hx ⊢
      cases hk : ibeKey? P M Q p with
      | some k =>
        rw [hk] at hx
        exact ⟨Bytes.WellFormed.mono k tr1 tr2 hle hx.1, hx.2.imp (henc m k (hwf m hm) hx.1) (hpub m hm)⟩
      | none => rw [hk] at hx; exact hpub m hm hx
    | aead k m ad =>
      rw [hs] at hx; obtain ⟨hk, hm, had⟩ := shape_aead hs
      simp only [invExtra] at hx ⊢
      refine hx.imp (fun hok => ⟨?_, ?_⟩) (fun h => ⟨hpub m hm h.1, hpub k hk h.2⟩)
      · rw [hlab m (hwf m hm), hlab k (hwf k hk)]; exact Label.CanFlow.mono _ _ _ _ herase hok.1
      · exact AppPredsLater.aeadPred_later k ad m tr1 tr2 (hwf k hk) (fun x hx => hwf x (had x hx)) (hwf m hm) hle hok.2
    | aeadP k m ad =>
      rw [hs] at hx; obtain ⟨hk, hm, had⟩ := shape_aeadP hs
      simp only [invExtra] at hx ⊢
      refine ⟨fun y hy => hpub y (had y hy) (hx.1 y hy),
        hx.2.imp (fun hok => ⟨?_, ?_⟩) (fun h => ⟨hpub m hm h.1, hpub k hk h.2⟩)⟩
      · rw [hlab m (hwf m hm), hlab k (hwf k hk)]; exact Label.CanFlow.mono _ _ _ _ herase hok.1
      · exact AppPredsLater.aeadPred_later k ad m tr1 tr2 (hwf k hk) (fun x hx => hwf x (had x hx)) (hwf m hm) hle hok.2
    | sign m sk =>
      rw [hs] at hx; obtain ⟨hm, hsk⟩ := shape_sign hs
      simp only [invExtra] at hx ⊢
      exact hx.imp (hsig m sk (hwf m hm) (hwf sk hsk)) (hpub sk hsk)
    | revealSign m sk =>
      rw [hs] at hx; obtain ⟨hm, hsk⟩ := shape_revealSign hs
      simp only [invExtra] at hx ⊢
      exact hx.imp (hsig m sk (hwf m hm) (hwf sk hsk)) (hpub sk hsk)
    | hash y =>
      rw [hs] at hx; have hy := shape_hash hs
      simp only [invExtra] at hx ⊢
      intro hc
      rw [husg y (hwf y hy)] at hc
      exact (hx hc).imp (hpub y hy) (AppPredsLater.hashPred_later y tr1 tr2 (hwf y hy) hle)
    | uhash c y =>
      rw [hs] at hx; have hy := shape_uhash hs
      simp only [invExtra] at hx ⊢
      intro hc
      rw [husg y (hwf y hy)] at hc
      refine (hx hc).imp (hpub y hy) (fun hp => ?_)
      rcases (AppPredsLater.uhashPred_later : _ ∨ _) with hd | hl
      · rw [hd] at hp ⊢; exact AppPredsLater.hashPred_later y tr1 tr2 (hwf y hy) hle hp
      · exact hl c y tr1 tr2 (hwf y hy) hle hp
    | exp => trivial
    | pmult => trivial
    | priv => trivial
    | mac k m =>
      rw [hs] at hx; obtain ⟨hk, hm⟩ := shape_mac hs
      simp only [invExtra] at hx ⊢
      exact hx.imp (AppPredsLater.macPred_later k m tr1 tr2 (hwf k hk) (hwf m hm) hle) (hpub k hk)
    | kdf => trivial
    | xsum => trivial
    | xenc c a b =>
      rw [hs] at hx; obtain ⟨ha, hb⟩ := shape_xenc hs
      simp only [invExtra] at hx ⊢
      refine hx.imp (fun hok => ⟨?_, ?_, ?_⟩) (fun h => ⟨hpub a ha h.1, hpub b hb h.2⟩)
      · rw [hlab a (hwf a ha), hlab b (hwf b hb)]; exact Label.CanFlow.mono _ _ _ _ herase hok.1
      · rw [hlab a (hwf a ha), hlab b (hwf b hb)]; exact Label.CanFlow.mono _ _ _ _ herase hok.2.1
      · exact AppPredsLater.xencPred_later c a b tr1 tr2 (hwf a ha) (hwf b hb) hle hok.2.2
    | other => trivial

end Lawful

/-! ## Nodes -/

section Nodes

variable [Bytes.Def] [Bytes.Has AppF] [Bytes.Has Literal.BytesPart.Functor] [Bytes.Has Random.BytesPart.Functor]
variable [ExecTrace.Def] [ProofTrace.Def] [AppPreds] [AppRoles]
variable [Bytes.Invariants.Def] [Bytes.Invariants.Has App.invariants]

omit [ExecTrace.Def] [ProofTrace.Def] [AppPreds] [AppRoles] [Bytes.Invariants.Def] [Bytes.Invariants.Has App.invariants] in
theorem pkKey?_some {p k : Bytes} (h : pkKey? p = some k) : p = node "pk" [k] := by
  unfold pkKey? at h
  split at h
  · next hv => simp only [Option.some.injEq] at h; subst h; exact eq_node_of_view hv
  · cases h

theorem ibeKey?_some {P M Q : String} {p k : Bytes} (h : ibeKey? P M Q p = some k) :
    ∃ a msk, p = node P [a, node M [msk]] ∧ k = node Q [a, msk] := by
  unfold ibeKey? at h
  split at h
  · rename_i P' a mp hv
    split at h
    · rename_i hP
      split at h
      · rename_i M' msk hv2
        split at h
        · rename_i hM
          subst hP; subst hM
          simp only [Option.some.injEq] at h
          subst h
          exact ⟨a, msk, by rw [eq_node_of_view hv, eq_node_of_view hv2], rfl⟩
        · cases h
      · cases h
    · cases h
  · cases h

theorem node_WellFormed_reads (f : String) (args : List Bytes) (tr : ProofTrace) :
    (node f args).WellFormed tr ↔ ∀ a ∈ readsOf args, a.WellFormed tr := by
  simp only [node, Bytes.wellFormed_pack, App.invariants, wfRule]
  refine forall₂_congr fun a ha => ?_
  rw [AppF.onReads_mem (x := ⟨f, args⟩) ha]

theorem WellFormed_atoms {b : Bytes} {tr : ProofTrace} (h : b.WellFormed tr) :
    ∀ y ∈ dhAtoms b, y.WellFormed tr := by
  intro y hy
  rcases mem_dhAtoms hy with rfl | ⟨f, args, rfl, -, a, ha, hya⟩
  · exact h
  · exact (node_WellFormed_reads f args tr).1 h y (mem_readsOf_atom ha hya)

theorem node_WellFormed (f : String) (args : List Bytes) (tr : ProofTrace) :
    (node f args).WellFormed tr ↔ ∀ a ∈ args, a.WellFormed tr := by
  rw [node_WellFormed_reads]
  constructor
  · intro h a ha; exact h a (mem_readsOf_of_mem ha)
  · intro h a ha
    rcases List.mem_append.1 ha with ha | ha
    · exact h a ha
    · obtain ⟨b, hb, hab⟩ := List.mem_flatMap.1 ha
      exact WellFormed_atoms (h b hb) a hab

theorem node_usage (f : String) (args : List Bytes) (tr : ProofTrace) :
    (node f args).usage tr = Usage.nothing := by
  simp [node, Bytes.usage_pack, App.invariants]

theorem node_label (f : String) (args : List Bytes) (tr : ProofTrace) :
    (node f args).label tr = labelRule tr f args (fun a => a.label tr) := by
  simp only [node, Bytes.label_pack, App.invariants]
  apply labelRule_congr
  · intro a ha; simp [AppF.onReads, ha]
  · intro a _; rfl

theorem invExtra_congr {tr : ProofTrace} {g g' : Bytes → BytesInvariantT} {f : String}
    {args : List Bytes} (h : ∀ a ∈ args, g a tr = g' a tr) :
    invExtra tr g (shape f args) ↔ invExtra tr g' (shape f args) := by
  cases hs : shape f args with
  | senc m k => obtain ⟨hm, hk⟩ := shape_senc hs; simp only [invExtra, pubWith, h m hm, h k hk]
  | aenc m p => obtain ⟨hm, hp⟩ := shape_aenc hs; simp only [invExtra, pubWith, h m hm, h p hp]
  | ienc m p => obtain ⟨hm, -⟩ := shape_ienc hs; simp only [invExtra, pubWith, h m hm]
  | aead k m ad => obtain ⟨hk, hm, -⟩ := shape_aead hs; simp only [invExtra, pubWith, h m hm, h k hk]
  | aeadP k m ad =>
    obtain ⟨hk, hm, had⟩ := shape_aeadP hs
    simp only [invExtra, pubWith, h m hm, h k hk]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨fun x hx => by rw [← h x (had x hx)]; exact h1 x hx, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨fun x hx => by rw [h x (had x hx)]; exact h1 x hx, h2⟩
  | sign m sk => obtain ⟨-, hsk⟩ := shape_sign hs; simp only [invExtra, pubWith, h sk hsk]
  | revealSign m sk => obtain ⟨-, hsk⟩ := shape_revealSign hs; simp only [invExtra, pubWith, h sk hsk]
  | hash x => have hx := shape_hash hs; simp only [invExtra, pubWith, h x hx]
  | uhash c x => have hx := shape_uhash hs; simp only [invExtra, pubWith, h x hx]
  | exp => simp [invExtra]
  | pmult => simp [invExtra]
  | priv => simp [invExtra]
  | mac k m => obtain ⟨hk, -⟩ := shape_mac hs; simp only [invExtra, pubWith, h k hk]
  | kdf => simp [invExtra]
  | xsum => simp [invExtra]
  | xenc c a b => obtain ⟨ha, hb⟩ := shape_xenc hs; simp only [invExtra, pubWith, h a ha, h b hb]
  | other => simp [invExtra]

theorem node_Invariant_reads (f : String) (args : List Bytes) (tr : ProofTrace) :
    (node f args).Invariant tr ↔
      (∀ a ∈ readsOf args, a.Invariant tr) ∧ invExtra tr (fun a => Bytes.Invariant a) (shape f args) := by
  simp only [node, Bytes.invariant_pack, App.invariants, invRule]
  have hm : ∀ a ∈ args, AppF.onReads (fun _ => False) ⟨f, args⟩ (fun y _ => Bytes.Invariant y) a tr =
      Bytes.Invariant a tr := fun a ha => by rw [AppF.onReads_mem (x := ⟨f, args⟩) (mem_readsOf_of_mem ha)]
  rw [invExtra_congr hm]
  exact and_congr_left fun _ => forall₂_congr fun a ha => by rw [AppF.onReads_mem (x := ⟨f, args⟩) ha]

theorem Invariant_atoms {b : Bytes} {tr : ProofTrace} (h : b.Invariant tr) :
    ∀ y ∈ dhAtoms b, y.Invariant tr := by
  intro y hy
  rcases mem_dhAtoms hy with rfl | ⟨f, args, rfl, -, a, ha, hya⟩
  · exact h
  · exact ((node_Invariant_reads f args tr).1 h).1 y (mem_readsOf_atom ha hya)

theorem node_Invariant (f : String) (args : List Bytes) (tr : ProofTrace) :
    (node f args).Invariant tr ↔
      (∀ a ∈ args, a.Invariant tr) ∧ invExtra tr (fun a => Bytes.Invariant a) (shape f args) := by
  rw [node_Invariant_reads]
  refine and_congr_left fun _ => ⟨fun h a ha => h a (mem_readsOf_of_mem ha), fun h a ha => ?_⟩
  rcases List.mem_append.1 ha with ha | ha
  · exact h a ha
  · obtain ⟨b, hb, hab⟩ := List.mem_flatMap.1 ha
    exact Invariant_atoms (h b hb) a hab

end Nodes

/-! ## Checking that a signature has the builtins' equations only -/

mutual
/-- Equality of patterns, as a Boolean. -/
def Semantics.EquationTerm.beq : EquationTerm → EquationTerm → Bool
  | .var n, .var m => n == m
  | .app f as, .app g bs => f == g && EquationTerm.beqs as bs
  | _, _ => false
def Semantics.EquationTerm.beqs : List EquationTerm → List EquationTerm → Bool
  | [], [] => true
  | a :: as, b :: bs => EquationTerm.beq a b && EquationTerm.beqs as bs
  | _, _ => false
end

mutual
theorem Semantics.EquationTerm.eq_of_beq : ∀ {a b : EquationTerm}, EquationTerm.beq a b = true → a = b
  | .var n, .var m, h => by simp only [EquationTerm.beq, beq_iff_eq] at h; rw [h]
  | .app f as, .app g bs, h => by
    simp only [EquationTerm.beq, Bool.and_eq_true, beq_iff_eq] at h
    rw [h.1, EquationTerm.eqs_of_beqs h.2]
  | .var _, .app _ _, h => by simp [EquationTerm.beq] at h
  | .app _ _, .var _, h => by simp [EquationTerm.beq] at h
theorem Semantics.EquationTerm.eqs_of_beqs : ∀ {as bs : List EquationTerm}, EquationTerm.beqs as bs = true → as = bs
  | [], [], _ => rfl
  | a :: as, b :: bs, h => by
    simp only [EquationTerm.beqs, Bool.and_eq_true] at h
    rw [EquationTerm.eq_of_beq h.1, EquationTerm.eqs_of_beqs h.2]
  | [], _ :: _, h => by simp [EquationTerm.beqs] at h
  | _ :: _, [], h => by simp [EquationTerm.beqs] at h
end

/-- An equation of the builtins. -/
def Semantics.Equation.isBuiltin (r : Equation) : Bool :=
  builtinRules.any fun b => EquationTerm.beq r.lhs b.lhs && EquationTerm.beq r.rhs b.rhs

theorem Semantics.Equation.mem_of_isBuiltin {r : Equation} (h : r.isBuiltin = true) : r ∈ builtinRules := by
  obtain ⟨b, hb, he⟩ := List.any_eq_true.1 h
  simp only [Bool.and_eq_true] at he
  have : r = b := by
    cases r; cases b
    simp only [Equation.mk.injEq]
    exact ⟨EquationTerm.eq_of_beq he.1, EquationTerm.eq_of_beq he.2⟩
  rw [this]; exact hb

/-- `BuiltinOnly` by a check, for `decide` on a concrete signature. -/
theorem BuiltinOnly.of_check {sig : Signature} (h : (sig.rules.all Equation.isBuiltin) = true)
    (hdh : sig.dh = false) (hxor : sig.xor = false := by rfl) (hac : sig.ac = [] := by rfl) : BuiltinOnly sig :=
  ⟨fun r hr => Equation.mem_of_isBuiltin (List.all_eq_true.1 h r hr), hdh, hxor, hac⟩

/-! ## User equations that the label theory knows (design document §16, D54)

  A user equation of one of four shapes gives its constructor `c` the label rule of a
  builtin: `d(c(x, y), pk(y)) = x` makes `c` a signature that reveals its message (as
  `revealSign`); `d(c(x, pk(y)), y) = x` and `d(c(x, r, pk(y)), y) = x` make `c` an
  encryption under a public key (as `aenc`); `d(c(x)) = x` makes `c` transparent (as a
  one-component tuple); `d(c(x, P(a, M(k))), Q(a, k)) = x` makes `c` an identity-based encryption
  (D75); `d(k, n, c(k, n, a, x)) = x` and `d(c(k, x, a), k) = x` make `c` an authenticated
  encryption under `k` (as `senc`, D73); `d(c(x, y), x) = y` and `d(c(x, y), y) = x` make `c` a simple
  exclusive or (role `xenc`, D96), and `d(c(x, y)) = x` and `d(c(x, x)) = x` a projection (role `proj`, as a
  generic node, D96); `d(k, n, a, c(k, n, a, x)) = x` with the projections
  `p(c(k, n, a, x)) = n` and `p'(c(k, n, a, x)) = a` make `c` an authenticated encryption whose nonce
  and associated data are public (D89). `d(c(x, y)) = x` and `d(c(x, y), y) = x` also admit the role
  `transp` (as a pair; SAPIC's `get_rep(rep(m, loc)) = m` and `check_rep(rep(m, loc), loc) = m`, D97):
  an equation can admit several roles (`Equation.userRoles`), and a constructor's role must be one that
  all its equations admit (`rolesOf`). Neither `c` nor `d` may be a builtin's symbol. A user test
  `d(…) = true` (`Equation.isTest`, as `isPair(pair(x, y)) = true`) is known too: its result is the
  public constant `true` or a stuck node. -/

/-- The roles that a user equation admits for its constructor `c`, with its destructor `d`: one role,
    or two for `d(c(x, y)) = x` (`proj` or `transp`) and `d(c(x, y), y) = x` (`xenc` or `transp`). -/
def Semantics.Equation.userRoles (r : Equation) : List (String × String × Role) :=
  match r with
  | ⟨.app d [.app c [.var 0, .var 1], .app "pk" [.var 1]], .var 0⟩ => [(c, d, .recSig)]
  | ⟨.app d [.app c [.var 0, .app "pk" [.var 1]], .var 1], .var 0⟩ => [(c, d, .penc)]
  | ⟨.app d [.app c [.var 0, .var 1, .app "pk" [.var 2]], .var 2], .var 0⟩ => [(c, d, .penc)]
  | ⟨.app d [.app c [.var 0]], .var 0⟩ => [(c, d, .transp)]
  | ⟨.app d [.app c [.var 0, .app P [.var 1, .app M [.var 2]]], .app Q [.var 1, .var 2]], .var 0⟩ =>
    [(c, d, .ibe P M Q)]
  | ⟨.app d [.var 0, .var 1, .app c [.var 0, .var 1, .var 2, .var 3]], .var 3⟩ => [(c, d, .aead)]
  | ⟨.app d [.app c [.var 0, .var 1, .var 2], .var 0], .var 1⟩ => [(c, d, .aead3)]
  | ⟨.app d [.app c [.var 0, .var 1], .var 0], .var 1⟩ => [(c, d, .xenc)]
  | ⟨.app d [.app c [.var 0, .var 1], .var 1], .var 0⟩ => [(c, d, .xenc), (c, d, .transp)]
  | ⟨.app d [.app c [.var 0, .var 1]], .var 0⟩ => [(c, d, .proj), (c, d, .transp)]
  | ⟨.app d [.app c [.var 0, .var 0]], .var 0⟩ => [(c, d, .proj)]
  | ⟨.app d [.var 0, .var 1, .var 2, .app c [.var 0, .var 1, .var 2, .var 3]], .var 3⟩ => [(c, d, .aead4)]
  | ⟨.app d [.app c [.var 0, .var 1, .var 2, .var 3]], .var 1⟩ => [(c, d, .aead4)]
  | ⟨.app d [.app c [.var 0, .var 1, .var 2, .var 3]], .var 2⟩ => [(c, d, .aead4)]
  | ⟨.app c [.app F [.var 0], .app S [.var 0]], .var 0⟩ => [(c, c, .eta F S)]
  | _ => []

theorem Semantics.Equation.userRoles_mem {r : Equation} {c d : String} {ρ : Role} (h : (c, d, ρ) ∈ r.userRoles) :
    (ρ = .recSig ∧ r = ⟨.app d [.app c [.var 0, .var 1], .app "pk" [.var 1]], .var 0⟩) ∨
    (ρ = .penc ∧ r = ⟨.app d [.app c [.var 0, .app "pk" [.var 1]], .var 1], .var 0⟩) ∨
    (ρ = .penc ∧ r = ⟨.app d [.app c [.var 0, .var 1, .app "pk" [.var 2]], .var 2], .var 0⟩) ∨
    (ρ = .transp ∧ r = ⟨.app d [.app c [.var 0]], .var 0⟩) ∨
    (∃ P M Q, ρ = .ibe P M Q ∧
      r = ⟨.app d [.app c [.var 0, .app P [.var 1, .app M [.var 2]]], .app Q [.var 1, .var 2]], .var 0⟩) ∨
    (ρ = .aead ∧ r = ⟨.app d [.var 0, .var 1, .app c [.var 0, .var 1, .var 2, .var 3]], .var 3⟩) ∨
    (ρ = .aead3 ∧ r = ⟨.app d [.app c [.var 0, .var 1, .var 2], .var 0], .var 1⟩) ∨
    (ρ = .xenc ∧ r = ⟨.app d [.app c [.var 0, .var 1], .var 0], .var 1⟩) ∨
    (ρ = .xenc ∧ r = ⟨.app d [.app c [.var 0, .var 1], .var 1], .var 0⟩) ∨
    (ρ = .proj ∧ r = ⟨.app d [.app c [.var 0, .var 1]], .var 0⟩) ∨
    (ρ = .proj ∧ r = ⟨.app d [.app c [.var 0, .var 0]], .var 0⟩) ∨
    (ρ = .transp ∧ r = ⟨.app d [.app c [.var 0, .var 1]], .var 0⟩) ∨
    (ρ = .transp ∧ r = ⟨.app d [.app c [.var 0, .var 1], .var 1], .var 0⟩) ∨
    (∃ F S, ρ = .eta F S ∧ d = c ∧ r = ⟨.app c [.app F [.var 0], .app S [.var 0]], .var 0⟩) ∨
    (ρ = .aead4 ∧ r = ⟨.app d [.var 0, .var 1, .var 2, .app c [.var 0, .var 1, .var 2, .var 3]], .var 3⟩) ∨
    (ρ = .aead4 ∧ r = ⟨.app d [.app c [.var 0, .var 1, .var 2, .var 3]], .var 1⟩) ∨
    (ρ = .aead4 ∧ r = ⟨.app d [.app c [.var 0, .var 1, .var 2, .var 3]], .var 2⟩) := by
  unfold Equation.userRoles at h
  split at h <;> simp only [List.mem_cons, List.mem_singleton, Prod.mk.injEq, List.not_mem_nil, or_false] at h <;>
    first
    | (obtain ⟨rfl, rfl, rfl⟩ := h; simp; done)
    | (obtain ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ := h <;> simp)

/-- A user test `d(…) = true` (a destructor that checks a shape, as `isPair(pair(x, y)) = true`),
    with `d` not a builtin's symbol: its result is the public constant `true` or a stuck node. -/
def Semantics.Equation.isTest (r : Equation) : Bool :=
  match r with
  | ⟨.app d _, .app "true" []⟩ => !(reserved.contains d)
  | _ => false

theorem Semantics.Equation.isTest_eq {r : Equation} (h : r.isTest = true) :
    ∃ d ps, r = ⟨.app d ps, .app "true" []⟩ ∧ d ∉ reserved := by
  unfold Equation.isTest at h
  split at h
  · next d ps => exact ⟨d, ps, rfl, by simpa using h⟩
  · cases h

/-- The roles of a signature's user constructors, from its equations. -/
def rolesOf (sig : Signature) (f : String) : Option Role :=
  let eqs := sig.rules.filter fun r => r.userRoles.any fun (c, _, _) => c == f
  (eqs.flatMap fun r => r.userRoles.filterMap fun (c, _, ρ) => if c = f then some ρ else none).find?
    fun ρ => eqs.all fun r => r.userRoles.any fun (c, _, ρ') => c == f && ρ' == ρ

/-- The roles of a theory's constructors from its equations, and further roles that a proof
    declares (`mac`) for symbols without equations (design document §16, D57). -/
def rolesWith (sig : Signature) (extra : List (String × Role)) (f : String) : Option Role :=
  match extra.lookup f with
  | some ρ => some ρ
  | none => rolesOf sig f

/-- The private symbols of a theory. -/
def privOf (sig : Signature) (f : String) : Bool := sig.funs.any fun s => s.name == f && s.priv

/-- The root symbol of an equation's left-hand side. -/
def Semantics.Equation.root? (r : Equation) : Option String :=
  match r.lhs with
  | .app g _ => some g
  | .var _ => none

theorem Semantics.Equation.root?_of_rewrite [Bytes.Def] [Bytes.Has AppF] {r : Equation} {f : String} {args : List Bytes}
    {b : Bytes} (h : r.rewrite? f args = some b) : r.root? = some f := by
  rcases r with ⟨lhs, rhs⟩
  cases lhs using EquationTerm.cases with
  | var n => simp [Equation.rewrite?] at h
  | app g ps =>
    simp only [Equation.rewrite?] at h
    split at h
    · next hg => simp [Equation.root?, hg]
    · cases h

theorem rewrite_root [Bytes.Def] [Bytes.Has AppF] {r : Equation} {g f : String} {ps : List EquationTerm}
    {args : List Bytes} {b : Bytes} (hl : r.lhs = .app g ps) (h : r.rewrite? f args = some b) : g = f := by
  have := Equation.root?_of_rewrite h
  simp only [Equation.root?, hl, Option.some.injEq] at this
  exact this

/-- A user equation's root is not a builtin's symbol, so it does not rewrite one. -/
theorem user_rule_root [Bytes.Def] [Bytes.Has AppF] {r : Equation} {c d f : String} {ρ : Role}
    {args : List Bytes} {b : Bytes} (hu : (c, d, ρ) ∈ r.userRoles) (hrw : r.rewrite? f args = some b)
    (hd : d ∉ reserved) (hf : f ∈ reserved) : False := by
  have hl : ∃ ps, r.lhs = .app d ps := by
    rcases Equation.userRoles_mem hu with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨_, _, _, -, rfl⟩ | ⟨-, rfl⟩ |
      ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨_, _, -, rfl, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> exact ⟨_, rfl⟩
  obtain ⟨ps, hl⟩ := hl
  have := rewrite_root hl hrw
  subst this
  exact hd hf

/-- A user test's root is not a builtin's symbol, so it does not rewrite one. -/
theorem test_rule_root [Bytes.Def] [Bytes.Has AppF] {d f : String} {ps : List EquationTerm} {args : List Bytes} {b : Bytes}
    (hrw : Equation.rewrite? ⟨.app d ps, .app "true" []⟩ f args = some b) (hd : d ∉ reserved) (hf : f ∈ reserved) :
    False := by
  have := rewrite_root rfl hrw
  subst this
  exact hd hf

section Known

variable [AppRoles]

/-- What a role asks of the theory besides its equation: for `eta F S` (D95), that `F` and `S` are
    public symbols without a role and not the builtins', so that they have the generic shape. -/
def Role.Ok : Role → Prop
  | .eta F S => F ∉ reserved ∧ S ∉ reserved ∧ AppRoles.role F = none ∧ AppRoles.role S = none ∧
      AppRoles.priv F = false ∧ AppRoles.priv S = false
  | _ => True

/-- `Role.Ok` as a check. -/
def Role.okB : Role → Bool
  | .eta F S => !(reserved.contains F) && !(reserved.contains S) && AppRoles.role F == none &&
      AppRoles.role S == none && AppRoles.priv F == false && AppRoles.priv S == false
  | _ => true

theorem Role.ok_of_okB {ρ : Role} (h : ρ.okB = true) : ρ.Ok := by
  cases ρ with
  | eta F S =>
    simp only [Role.okB, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at h
    simp only [Role.Ok]
    obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
    exact ⟨fun hm => by simp at h1; exact h1 hm, fun hm => by simp at h2; exact h2 hm, h3, h4, h5, h6⟩
  | _ => trivial

/-- An equation that the label theory knows: a builtin's, or a user equation of a known
    shape whose symbols are not the builtins' and whose constructor has the role the
    equation gives it. -/
def Semantics.Equation.known (r : Equation) : Bool :=
  r.isBuiltin || r.isTest || r.userRoles.any fun (c, d, ρ) =>
    AppRoles.role c == some ρ && (!(reserved.contains c) || (c == "sign" && ρ == .recSig)) &&
      !(reserved.contains d) && ρ.okB

/-- **The theory's equations are known to the label theory**: the builtins' (`BuiltinOnly`)
    and user equations of the shapes above. (Diffie-Hellman is normalised in code, `dhApp`,
    not by equations; design document §16, D56.) -/
structure KnownEqs (sig : Signature) : Prop where
  rules : ∀ r ∈ sig.rules, r ∈ builtinRules ∨ (∃ c d ρ, (c, d, ρ) ∈ r.userRoles ∧
    AppRoles.role c = some ρ ∧ (c ∉ reserved ∨ (c = "sign" ∧ ρ = .recSig)) ∧ d ∉ reserved ∧ ρ.Ok) ∨
    ∃ d ps, r = ⟨.app d ps, .app "true" []⟩ ∧ d ∉ reserved
  /-- The private symbols are the theory's. -/
  privEq : ∀ f, AppRoles.priv f = privOf sig f
  /-- No name is both private and public. -/
  privUnique : (sig.funs.all fun s => !s.priv || sig.funs.all fun t => t.name != s.name || t.priv) = true
  /-- No user-defined AC symbols (`Signature.ac`): the label theory does not cover them yet. -/
  noAC : sig.ac = []

/-- A public symbol is not private. -/
theorem KnownEqs.priv_of_public {sig : Signature} (hk : KnownEqs sig) {f : String} {n : Nat}
    (h : sig.isPublic f n = true) : AppRoles.priv f = false := by
  rw [hk.privEq]
  unfold Signature.isPublic at h
  obtain ⟨t, ht, htf⟩ := List.any_eq_true.1 h
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at htf
  obtain ⟨⟨rfl, -⟩, htp⟩ := htf
  unfold privOf
  apply Bool.eq_false_iff.2
  intro hany
  obtain ⟨s, hs, hsf⟩ := List.any_eq_true.1 hany
  simp only [Bool.and_eq_true, beq_iff_eq] at hsf
  have hu := List.all_eq_true.1 hk.privUnique s hs
  simp only [hsf.2, Bool.not_true, Bool.false_or, List.all_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq] at hu
  rcases hu t ht with h1 | h1
  · exact h1 hsf.1.symm
  · rw [htp] at h1; cases h1

/-- `KnownEqs` by a check, for `decide` on a concrete signature. -/
theorem KnownEqs.of_check {sig : Signature} (h : (sig.rules.all Equation.known) = true)
    (hpe : ∀ f, AppRoles.priv f = privOf sig f)
    (hpu : (sig.funs.all fun s => !s.priv || sig.funs.all fun t => t.name != s.name || t.priv) = true)
    (hac : sig.ac = [] := by rfl) :
    KnownEqs sig := by
  refine ⟨fun r hr => ?_, hpe, hpu, hac⟩
  have hk := List.all_eq_true.1 h r hr
  simp only [Equation.known, Bool.or_eq_true] at hk
  rcases hk with (hb | ht) | hu
  · exact .inl (Equation.mem_of_isBuiltin hb)
  · exact .inr (.inr (Equation.isTest_eq ht))
  · refine .inr (.inl ?_)
    obtain ⟨⟨c, d, ρ⟩, hmem, hu⟩ := List.any_eq_true.1 hu
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, Bool.not_eq_true'] at hu
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h5⟩ := hu
    refine ⟨c, d, ρ, hmem, h1, ?_, ?_, Role.ok_of_okB h5⟩
    · rcases h2 with h2 | ⟨h2, h4⟩
      · exact .inl (fun hm => by simp_all)
      · exact .inr ⟨h2, h4⟩
    · intro hm; simp_all

variable [Bytes.Def] [Bytes.Has AppF] [Bytes.Has Literal.BytesPart.Functor] [Bytes.Has Random.BytesPart.Functor]
variable {f : String} {args : List Bytes} {b : Bytes}

omit [Bytes.Has Literal.BytesPart.Functor] [Bytes.Has Random.BytesPart.Functor] in
/-- A symbol that is not Diffie-Hellman's is not normalised by `dhApp`. -/
theorem dh_off {sig : Signature} {f : String} (h : Signature.dhSyms.contains f = false) :
    (sig.dh && Signature.dhSyms.contains f) = false := by rw [h, Bool.and_false]

omit [Bytes.Has Literal.BytesPart.Functor] [Bytes.Has Random.BytesPart.Functor] in
/-- A symbol that is not one of bilinear pairing's is not normalised by `bpApp`. -/
theorem bp_off {sig : Signature} {f : String} (h : Signature.bpSyms.contains f = false) :
    (sig.dh && sig.bp && Signature.bpSyms.contains f) = false := by rw [h, Bool.and_false]

omit [Bytes.Has Literal.BytesPart.Functor] [Bytes.Has Random.BytesPart.Functor] in
/-- A symbol other than `xor` is not normalised by `mkXor`. -/
theorem xor_off {sig : Signature} {f : String} (h : f ≠ "xor") :
    ¬ (sig.xor && decide (f = "xor")) = true := by simp [h]

/-- **A builtin's constructor builds a node** (`pair`, `pk`, `senc`, `aenc`, `sign`, `h`, …). -/
theorem app_reserved {sig : Signature} (hk : KnownEqs sig)
    (hms : (sig.multiset && f == "union" || sig.dh && Signature.dhSyms.contains f ||
      sig.xor && f == "xor" || sig.dh && sig.bp && Signature.bpSyms.contains f) = false)
    (hf : f ∈ reserved) (hd : f ∉ destructors) : Tamarin.app sig f args = node f args := by
  obtain ⟨⟨⟨hms, hdh⟩, hxor⟩, hbp⟩ := Bool.or_eq_false_iff.1 hms |>.imp_left
    (fun h => Bool.or_eq_false_iff.1 h |>.imp_left Bool.or_eq_false_iff.1)
  have hx : ¬ (sig.xor && decide (f = "xor")) = true := by simpa [beq_iff_eq] using hxor
  unfold Tamarin.app
  simp only [not_union hms, hdh, hbp, hx, Bool.false_eq_true, ↓reduceIte]
  have : sig.rules.findSome? (fun r => r.rewrite? f args) = none := by
    apply List.findSome?_eq_none_iff.2
    intro r hr
    cases hrw : r.rewrite? f args with
    | none => rfl
    | some b =>
      exfalso
      rcases hk.rules r hr with hbr | ⟨c, d, ρ, hu, -, -, hdr, -⟩ | ⟨d', ps', rfl, hdr'⟩
      · rcases mem_builtinRules hbr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          · have := rewrite_root rfl hrw; subst this; simp [destructors] at hd
      · exact user_rule_root hu hrw hdr hf
      · exact test_rule_root hrw hdr' hf
  rw [this]
  simp [hk.noAC]

/-- **A symbol that no equation has at its root builds a node.** -/
theorem app_free {sig : Signature} (hk : KnownEqs sig)
    (hms : (sig.multiset && f == "union" || sig.dh && Signature.dhSyms.contains f ||
      sig.xor && f == "xor" || sig.dh && sig.bp && Signature.bpSyms.contains f) = false)
    (hf : f ∉ sig.rules.filterMap Equation.root?) : Tamarin.app sig f args = node f args := by
  obtain ⟨⟨⟨hms, hdh⟩, hxor⟩, hbp⟩ := Bool.or_eq_false_iff.1 hms |>.imp_left
    (fun h => Bool.or_eq_false_iff.1 h |>.imp_left Bool.or_eq_false_iff.1)
  have hx : ¬ (sig.xor && decide (f = "xor")) = true := by simpa [beq_iff_eq] using hxor
  unfold Tamarin.app
  simp only [not_union hms, hdh, hbp, hx, Bool.false_eq_true, ↓reduceIte]
  have : sig.rules.findSome? (fun r => r.rewrite? f args) = none := by
    apply List.findSome?_eq_none_iff.2
    intro r hr
    cases hrw : r.rewrite? f args with
    | none => rfl
    | some b => exact (hf (List.mem_filterMap.2 ⟨r, hr, Equation.root?_of_rewrite hrw⟩)).elim
  rw [this]
  simp [hk.noAC]

/-- A pair. -/
theorem pair_node {sig : Signature} (hk : KnownEqs sig) (hms : (sig.multiset && "pair" == "union") = false)
    (a b : Bytes) : tuple sig [a, b] = node "pair" [a, b] := by
  simp only [tuple]; exact app_reserved hk (by simp [Signature.dhSyms]) (by decide) (by decide)

/-- `d(c(x, y), pk(y)) = x`. -/
theorem rewrite_recSig {c d : String}
    (h : Equation.rewrite? ⟨.app d [.app c [.var 0, .var 1], .app "pk" [.var 1]], .var 0⟩ f args = some b) :
    ∃ m k, args = [node c [m, k], node "pk" [k]] ∧ b = m := by
  simp only [Equation.rewrite?] at h
  split at h
  · obtain ⟨s, hs, rfl⟩ := Option.map_eq_some_iff.1 h
    have hl := matchEquationTerms_length hs
    match args, hl, hs with
    | [x, p], _, hs =>
      obtain ⟨s1, h1, h2⟩ := matchEquationTerms_cons hs
      obtain ⟨s2, h3, h4⟩ := matchEquationTerms_cons h2
      obtain rfl := matchEquationTerms_nil h4
      obtain ⟨m, k, rfl, rfl⟩ := match_two h1
      obtain ⟨ys, rfl, hys⟩ := matchEquationTerm_app h3
      have hl2 := matchEquationTerms_length hys
      match ys, hl2, hys with
      | [k'], _, hys =>
        obtain ⟨t, g1, g2⟩ := matchEquationTerms_cons hys
        obtain rfl := matchEquationTerms_nil g2
        rcases matchEquationTerm_var g1 with ⟨hl1, rfl⟩ | ⟨hl1, -⟩
        · simp [List.lookup] at hl1
          subst hl1
          exact ⟨_, _, rfl, by simp [instEquationTerm, List.lookup]⟩
        · simp [List.lookup] at hl1
  · simp at h

/-- `d(c(x, pk(y)), y) = x`. -/
theorem rewrite_penc2 {c d : String}
    (h : Equation.rewrite? ⟨.app d [.app c [.var 0, .app "pk" [.var 1]], .var 1], .var 0⟩ f args = some b) :
    ∃ m k, args = [node c [m, node "pk" [k]], k] ∧ b = m := by
  simp only [Equation.rewrite?] at h
  split at h
  · obtain ⟨s, hs, rfl⟩ := Option.map_eq_some_iff.1 h
    have hl := matchEquationTerms_length hs
    match args, hl, hs with
    | [x, key], _, hs =>
      obtain ⟨s1, h1, h2⟩ := matchEquationTerms_cons hs
      obtain ⟨s2, h3, h4⟩ := matchEquationTerms_cons h2
      obtain rfl := matchEquationTerms_nil h4
      obtain ⟨xs, rfl, hxs⟩ := matchEquationTerm_app h1
      have hl1 := matchEquationTerms_length hxs
      match xs, hl1, hxs with
      | [m, p], _, hxs =>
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

/-- `d(c(x, P(a, M(k))), Q(a, k)) = x`. -/
theorem rewrite_ibe {c d P M Q : String}
    (h : Equation.rewrite? ⟨.app d [.app c [.var 0, .app P [.var 1, .app M [.var 2]]], .app Q [.var 1, .var 2]],
      .var 0⟩ f args = some b) :
    ∃ m a k, args = [node c [m, node P [a, node M [k]]], node Q [a, k]] ∧ b = m := by
  simp only [Equation.rewrite?] at h
  split at h
  · obtain ⟨s, hs, rfl⟩ := Option.map_eq_some_iff.1 h
    have hl := matchEquationTerms_length hs
    match args, hl, hs with
    | [x, key], _, hs =>
      obtain ⟨s1, h1, h2⟩ := matchEquationTerms_cons hs
      obtain ⟨s2, h3, h4⟩ := matchEquationTerms_cons h2
      obtain rfl := matchEquationTerms_nil h4
      obtain ⟨xs, rfl, hxs⟩ := matchEquationTerm_app h1
      have hl1 := matchEquationTerms_length hxs
      match xs, hl1, hxs with
      | [m, p], _, hxs =>
        obtain ⟨t1, g1, g2⟩ := matchEquationTerms_cons hxs
        obtain ⟨t2, g3, g4⟩ := matchEquationTerms_cons g2
        obtain rfl := matchEquationTerms_nil g4
        rcases matchEquationTerm_var g1 with ⟨hl4, -⟩ | ⟨-, rfl⟩
        · simp at hl4
        obtain ⟨ys, rfl, hys⟩ := matchEquationTerm_app g3
        have hl2 := matchEquationTerms_length hys
        match ys, hl2, hys with
        | [a, mp], _, hys =>
          obtain ⟨t3, g5, g6⟩ := matchEquationTerms_cons hys
          obtain ⟨t4, g7, g8⟩ := matchEquationTerms_cons g6
          obtain rfl := matchEquationTerms_nil g8
          rcases matchEquationTerm_var g5 with ⟨hl5, -⟩ | ⟨-, rfl⟩
          · simp [List.lookup] at hl5
          obtain ⟨zs, rfl, hzs⟩ := matchEquationTerm_app g7
          have hl3 := matchEquationTerms_length hzs
          match zs, hl3, hzs with
          | [k], _, hzs =>
            obtain ⟨t5, g9, g10⟩ := matchEquationTerms_cons hzs
            obtain rfl := matchEquationTerms_nil g10
            rcases matchEquationTerm_var g9 with ⟨hl6, -⟩ | ⟨-, rfl⟩
            · simp [List.lookup] at hl6
            obtain ⟨ws, rfl, hws⟩ := matchEquationTerm_app h3
            have hl7 := matchEquationTerms_length hws
            match ws, hl7, hws with
            | [a', k'], _, hws =>
              obtain ⟨t6, g11, g12⟩ := matchEquationTerms_cons hws
              obtain ⟨t7, g13, g14⟩ := matchEquationTerms_cons g12
              obtain rfl := matchEquationTerms_nil g14
              rcases matchEquationTerm_var g11 with ⟨hl8, rfl⟩ | ⟨hl8, -⟩
              · rcases matchEquationTerm_var g13 with ⟨hl9, rfl⟩ | ⟨hl9, -⟩
                · simp [List.lookup] at hl8 hl9
                  subst hl8; subst hl9
                  exact ⟨m, a, k, rfl, by simp [instEquationTerm, List.lookup]⟩
                · simp [List.lookup] at hl9
              · simp [List.lookup] at hl8
  · simp at h

/-- `d(k, n, c(k, n, a, x)) = x`. -/
theorem rewrite_aead {c d : String}
    (h : Equation.rewrite? ⟨.app d [.var 0, .var 1, .app c [.var 0, .var 1, .var 2, .var 3]], .var 3⟩ f args = some b) :
    ∃ k n a m, args = [k, n, node c [k, n, a, m]] ∧ b = m := by
  simp only [Equation.rewrite?] at h
  split at h
  · obtain ⟨s, hs, rfl⟩ := Option.map_eq_some_iff.1 h
    have hl := matchEquationTerms_length hs
    match args, hl, hs with
    | [k, n, x], _, hs =>
      obtain ⟨s1, h1, h2⟩ := matchEquationTerms_cons hs
      obtain ⟨s2, h3, h4⟩ := matchEquationTerms_cons h2
      obtain ⟨s3, h5, h6⟩ := matchEquationTerms_cons h4
      obtain rfl := matchEquationTerms_nil h6
      rcases matchEquationTerm_var h1 with ⟨hl1, -⟩ | ⟨-, rfl⟩
      · simp at hl1
      rcases matchEquationTerm_var h3 with ⟨hl3, -⟩ | ⟨-, rfl⟩
      · simp [List.lookup] at hl3
      obtain ⟨xs, rfl, hxs⟩ := matchEquationTerm_app h5
      have hl1 := matchEquationTerms_length hxs
      match xs, hl1, hxs with
      | [k', n', a, m], _, hxs =>
        obtain ⟨t1, g1, g2⟩ := matchEquationTerms_cons hxs
        obtain ⟨t2, g3, g4⟩ := matchEquationTerms_cons g2
        obtain ⟨t3, g5, g6⟩ := matchEquationTerms_cons g4
        obtain ⟨t4, g7, g8⟩ := matchEquationTerms_cons g6
        obtain rfl := matchEquationTerms_nil g8
        rcases matchEquationTerm_var g1 with ⟨hk, rfl⟩ | ⟨hk, -⟩
        rotate_left
        · simp [List.lookup] at hk
        rcases matchEquationTerm_var g3 with ⟨hn, rfl⟩ | ⟨hn, -⟩
        rotate_left
        · simp [List.lookup] at hn
        simp [List.lookup] at hk hn
        subst hk; subst hn
        rcases matchEquationTerm_var g5 with ⟨ha, -⟩ | ⟨-, rfl⟩
        · simp [List.lookup] at ha
        rcases matchEquationTerm_var g7 with ⟨hm, -⟩ | ⟨-, rfl⟩
        · simp [List.lookup] at hm
        exact ⟨_, _, a, m, rfl, by simp [instEquationTerm, List.lookup]⟩
  · simp at h

/-- `d(c(k, x, a), k) = x`. -/
theorem rewrite_aead3 {c d : String}
    (h : Equation.rewrite? ⟨.app d [.app c [.var 0, .var 1, .var 2], .var 0], .var 1⟩ f args = some b) :
    ∃ k m a, args = [node c [k, m, a], k] ∧ b = m := by
  simp only [Equation.rewrite?] at h
  split at h
  · obtain ⟨s, hs, rfl⟩ := Option.map_eq_some_iff.1 h
    have hl := matchEquationTerms_length hs
    match args, hl, hs with
    | [x, key], _, hs =>
      obtain ⟨s1, h1, h2⟩ := matchEquationTerms_cons hs
      obtain ⟨s2, h3, h4⟩ := matchEquationTerms_cons h2
      obtain rfl := matchEquationTerms_nil h4
      obtain ⟨xs, rfl, hxs⟩ := matchEquationTerm_app h1
      have hl1 := matchEquationTerms_length hxs
      match xs, hl1, hxs with
      | [k, m, a], _, hxs =>
        obtain ⟨t1, g1, g2⟩ := matchEquationTerms_cons hxs
        obtain ⟨t2, g3, g4⟩ := matchEquationTerms_cons g2
        obtain ⟨t3, g5, g6⟩ := matchEquationTerms_cons g4
        obtain rfl := matchEquationTerms_nil g6
        rcases matchEquationTerm_var g1 with ⟨hl4, -⟩ | ⟨-, rfl⟩
        · simp at hl4
        rcases matchEquationTerm_var g3 with ⟨hl5, -⟩ | ⟨-, rfl⟩
        · simp [List.lookup] at hl5
        rcases matchEquationTerm_var g5 with ⟨hl6, -⟩ | ⟨-, rfl⟩
        · simp [List.lookup] at hl6
        rcases matchEquationTerm_var h3 with ⟨hl3, rfl⟩ | ⟨hl3, -⟩
        · simp [List.lookup] at hl3
          subst hl3
          exact ⟨k, m, a, rfl, by simp [instEquationTerm, List.lookup]⟩
        · simp [List.lookup] at hl3
  · simp at h

/-- `d(k, n, a, c(k, n, a, x)) = x` (D89). -/
theorem rewrite_aead4 {c d : String}
    (h : Equation.rewrite? ⟨.app d [.var 0, .var 1, .var 2, .app c [.var 0, .var 1, .var 2, .var 3]], .var 3⟩
      f args = some b) :
    ∃ k n a m, args = [k, n, a, node c [k, n, a, m]] ∧ b = m := by
  simp only [Equation.rewrite?] at h
  split at h
  · obtain ⟨s, hs, rfl⟩ := Option.map_eq_some_iff.1 h
    have hl := matchEquationTerms_length hs
    match args, hl, hs with
    | [k, n, a, x], _, hs =>
      obtain ⟨s1, h1, h2⟩ := matchEquationTerms_cons hs
      obtain ⟨s2, h3, h4⟩ := matchEquationTerms_cons h2
      obtain ⟨s3, h5, h6⟩ := matchEquationTerms_cons h4
      obtain ⟨s4, h7, h8⟩ := matchEquationTerms_cons h6
      obtain rfl := matchEquationTerms_nil h8
      rcases matchEquationTerm_var h1 with ⟨hl1, -⟩ | ⟨-, rfl⟩
      · simp at hl1
      rcases matchEquationTerm_var h3 with ⟨hl3, -⟩ | ⟨-, rfl⟩
      · simp [List.lookup] at hl3
      rcases matchEquationTerm_var h5 with ⟨hl5, -⟩ | ⟨-, rfl⟩
      · simp [List.lookup] at hl5
      obtain ⟨xs, rfl, hxs⟩ := matchEquationTerm_app h7
      have hl1 := matchEquationTerms_length hxs
      match xs, hl1, hxs with
      | [k', n', a', m], _, hxs =>
        obtain ⟨t1, g1, g2⟩ := matchEquationTerms_cons hxs
        obtain ⟨t2, g3, g4⟩ := matchEquationTerms_cons g2
        obtain ⟨t3, g5, g6⟩ := matchEquationTerms_cons g4
        obtain ⟨t4, g7, g8⟩ := matchEquationTerms_cons g6
        obtain rfl := matchEquationTerms_nil g8
        rcases matchEquationTerm_var g1 with ⟨hk, rfl⟩ | ⟨hk, -⟩
        rotate_left
        · simp [List.lookup] at hk
        rcases matchEquationTerm_var g3 with ⟨hn, rfl⟩ | ⟨hn, -⟩
        rotate_left
        · simp [List.lookup] at hn
        rcases matchEquationTerm_var g5 with ⟨ha, rfl⟩ | ⟨ha, -⟩
        rotate_left
        · simp [List.lookup] at ha
        simp [List.lookup] at hk hn ha
        subst hk; subst hn; subst ha
        rcases matchEquationTerm_var g7 with ⟨hm, -⟩ | ⟨-, rfl⟩
        · simp [List.lookup] at hm
        exact ⟨_, _, _, m, rfl, by simp [instEquationTerm, List.lookup]⟩
  · simp at h

/-- `p(c(k, n, a, x)) = n` and `p'(c(k, n, a, x)) = a` (D89). -/
theorem rewrite_proj4 {c d : String} {i : Nat}
    (h : Equation.rewrite? ⟨.app d [.app c [.var 0, .var 1, .var 2, .var 3]], .var i⟩ f args = some b)
    (hi : i = 1 ∨ i = 2) :
    ∃ k n a m, args = [node c [k, n, a, m]] ∧ (b = n ∨ b = a) := by
  simp only [Equation.rewrite?] at h
  split at h
  · obtain ⟨s, hs, rfl⟩ := Option.map_eq_some_iff.1 h
    have hl := matchEquationTerms_length hs
    match args, hl, hs with
    | [x], _, hs =>
      obtain ⟨s1, h1, h2⟩ := matchEquationTerms_cons hs
      obtain rfl := matchEquationTerms_nil h2
      obtain ⟨xs, rfl, hxs⟩ := matchEquationTerm_app h1
      have hl1 := matchEquationTerms_length hxs
      match xs, hl1, hxs with
      | [k, n, a, m], _, hxs =>
        obtain ⟨t1, g1, g2⟩ := matchEquationTerms_cons hxs
        obtain ⟨t2, g3, g4⟩ := matchEquationTerms_cons g2
        obtain ⟨t3, g5, g6⟩ := matchEquationTerms_cons g4
        obtain ⟨t4, g7, g8⟩ := matchEquationTerms_cons g6
        obtain rfl := matchEquationTerms_nil g8
        rcases matchEquationTerm_var g1 with ⟨hl4, -⟩ | ⟨-, rfl⟩
        · simp at hl4
        rcases matchEquationTerm_var g3 with ⟨hl5, -⟩ | ⟨-, rfl⟩
        · simp [List.lookup] at hl5
        rcases matchEquationTerm_var g5 with ⟨hl6, -⟩ | ⟨-, rfl⟩
        · simp [List.lookup] at hl6
        rcases matchEquationTerm_var g7 with ⟨hl7, -⟩ | ⟨-, rfl⟩
        · simp [List.lookup] at hl7
        rcases hi with rfl | rfl
        · exact ⟨k, n, a, m, rfl, .inl (by simp [instEquationTerm, List.lookup])⟩
        · exact ⟨k, n, a, m, rfl, .inr (by simp [instEquationTerm, List.lookup])⟩
  · simp at h

/-- `d(c(x)) = x`. -/
theorem rewrite_transp {c d : String}
    (h : Equation.rewrite? ⟨.app d [.app c [.var 0]], .var 0⟩ f args = some b) :
    ∃ m, args = [node c [m]] ∧ b = m := by
  simp only [Equation.rewrite?] at h
  split at h
  · obtain ⟨s, hs, rfl⟩ := Option.map_eq_some_iff.1 h
    have hl := matchEquationTerms_length hs
    match args, hl, hs with
    | [x], _, hs =>
      obtain ⟨s1, h1, h2⟩ := matchEquationTerms_cons hs
      obtain rfl := matchEquationTerms_nil h2
      obtain ⟨xs, rfl, hxs⟩ := matchEquationTerm_app h1
      have hl1 := matchEquationTerms_length hxs
      match xs, hl1, hxs with
      | [m], _, hxs =>
        obtain ⟨t1, g1, g2⟩ := matchEquationTerms_cons hxs
        obtain rfl := matchEquationTerms_nil g2
        rcases matchEquationTerm_var g1 with ⟨hl4, -⟩ | ⟨-, rfl⟩
        · simp at hl4
        exact ⟨m, rfl, by simp [instEquationTerm, List.lookup]⟩
  · simp at h

/-- `d(c(x, y), x) = y` (D96). -/
theorem rewrite_xenc1 {c d : String}
    (h : Equation.rewrite? ⟨.app d [.app c [.var 0, .var 1], .var 0], .var 1⟩ f args = some b) :
    ∃ x y, args = [node c [x, y], x] ∧ b = y := by
  simp only [Equation.rewrite?] at h
  split at h
  · obtain ⟨s, hs, rfl⟩ := Option.map_eq_some_iff.1 h
    have hl := matchEquationTerms_length hs
    match args, hl, hs with
    | [z, key], _, hs =>
      obtain ⟨s1, h1, h2⟩ := matchEquationTerms_cons hs
      obtain ⟨s2, h3, h4⟩ := matchEquationTerms_cons h2
      obtain rfl := matchEquationTerms_nil h4
      obtain ⟨xs, rfl, hxs⟩ := matchEquationTerm_app h1
      have hl1 := matchEquationTerms_length hxs
      match xs, hl1, hxs with
      | [x, y], _, hxs =>
        obtain ⟨t1, g1, g2⟩ := matchEquationTerms_cons hxs
        obtain ⟨t2, g3, g4⟩ := matchEquationTerms_cons g2
        obtain rfl := matchEquationTerms_nil g4
        rcases matchEquationTerm_var g1 with ⟨hl4, -⟩ | ⟨-, rfl⟩
        · simp at hl4
        rcases matchEquationTerm_var g3 with ⟨hl5, -⟩ | ⟨-, rfl⟩
        · simp [List.lookup] at hl5
        rcases matchEquationTerm_var h3 with ⟨hl3, rfl⟩ | ⟨hl3, -⟩
        · simp [List.lookup] at hl3
          subst hl3
          exact ⟨x, y, rfl, by simp [instEquationTerm, List.lookup]⟩
        · simp [List.lookup] at hl3
  · simp at h

/-- `d(c(x, y), y) = x` (D96). -/
theorem rewrite_xenc2 {c d : String}
    (h : Equation.rewrite? ⟨.app d [.app c [.var 0, .var 1], .var 1], .var 0⟩ f args = some b) :
    ∃ x y, args = [node c [x, y], y] ∧ b = x := by
  simp only [Equation.rewrite?] at h
  split at h
  · obtain ⟨s, hs, rfl⟩ := Option.map_eq_some_iff.1 h
    have hl := matchEquationTerms_length hs
    match args, hl, hs with
    | [z, key], _, hs =>
      obtain ⟨s1, h1, h2⟩ := matchEquationTerms_cons hs
      obtain ⟨s2, h3, h4⟩ := matchEquationTerms_cons h2
      obtain rfl := matchEquationTerms_nil h4
      obtain ⟨xs, rfl, hxs⟩ := matchEquationTerm_app h1
      have hl1 := matchEquationTerms_length hxs
      match xs, hl1, hxs with
      | [x, y], _, hxs =>
        obtain ⟨t1, g1, g2⟩ := matchEquationTerms_cons hxs
        obtain ⟨t2, g3, g4⟩ := matchEquationTerms_cons g2
        obtain rfl := matchEquationTerms_nil g4
        rcases matchEquationTerm_var g1 with ⟨hl4, -⟩ | ⟨-, rfl⟩
        · simp at hl4
        rcases matchEquationTerm_var g3 with ⟨hl5, -⟩ | ⟨-, rfl⟩
        · simp [List.lookup] at hl5
        rcases matchEquationTerm_var h3 with ⟨hl3, rfl⟩ | ⟨hl3, -⟩
        · simp [List.lookup] at hl3
          subst hl3
          exact ⟨x, y, rfl, by simp [instEquationTerm, List.lookup]⟩
        · simp [List.lookup] at hl3
  · simp at h

/-- `d(c(x, y)) = x` (D96). -/
theorem rewrite_proj1 {c d : String}
    (h : Equation.rewrite? ⟨.app d [.app c [.var 0, .var 1]], .var 0⟩ f args = some b) :
    ∃ x y, args = [node c [x, y]] ∧ b = x := by
  simp only [Equation.rewrite?] at h
  split at h
  · obtain ⟨s, hs, rfl⟩ := Option.map_eq_some_iff.1 h
    have hl := matchEquationTerms_length hs
    match args, hl, hs with
    | [z], _, hs =>
      obtain ⟨s1, h1, h2⟩ := matchEquationTerms_cons hs
      obtain rfl := matchEquationTerms_nil h2
      obtain ⟨xs, rfl, hxs⟩ := matchEquationTerm_app h1
      have hl1 := matchEquationTerms_length hxs
      match xs, hl1, hxs with
      | [x, y], _, hxs =>
        obtain ⟨t1, g1, g2⟩ := matchEquationTerms_cons hxs
        obtain ⟨t2, g3, g4⟩ := matchEquationTerms_cons g2
        obtain rfl := matchEquationTerms_nil g4
        rcases matchEquationTerm_var g1 with ⟨hl4, -⟩ | ⟨-, rfl⟩
        · simp at hl4
        rcases matchEquationTerm_var g3 with ⟨hl5, -⟩ | ⟨-, rfl⟩
        · simp [List.lookup] at hl5
        exact ⟨x, y, rfl, by simp [instEquationTerm, List.lookup]⟩
  · simp at h

/-- `d(c(x, x)) = x` (D96). -/
theorem rewrite_proj2 {c d : String}
    (h : Equation.rewrite? ⟨.app d [.app c [.var 0, .var 0]], .var 0⟩ f args = some b) :
    ∃ x, args = [node c [x, x]] ∧ b = x := by
  simp only [Equation.rewrite?] at h
  split at h
  · obtain ⟨s, hs, rfl⟩ := Option.map_eq_some_iff.1 h
    have hl := matchEquationTerms_length hs
    match args, hl, hs with
    | [z], _, hs =>
      obtain ⟨s1, h1, h2⟩ := matchEquationTerms_cons hs
      obtain rfl := matchEquationTerms_nil h2
      obtain ⟨xs, rfl, hxs⟩ := matchEquationTerm_app h1
      have hl1 := matchEquationTerms_length hxs
      match xs, hl1, hxs with
      | [x, y], _, hxs =>
        obtain ⟨t1, g1, g2⟩ := matchEquationTerms_cons hxs
        obtain ⟨t2, g3, g4⟩ := matchEquationTerms_cons g2
        obtain rfl := matchEquationTerms_nil g4
        rcases matchEquationTerm_var g1 with ⟨hl4, -⟩ | ⟨-, rfl⟩
        · simp at hl4
        rcases matchEquationTerm_var g3 with ⟨hl5, rfl⟩ | ⟨hl5, -⟩
        · simp [List.lookup] at hl5
          subst hl5
          exact ⟨x, rfl, by simp [instEquationTerm, List.lookup]⟩
        · simp [List.lookup] at hl5
  · simp at h

/-- `d(c(x, y)) = x` (SAPIC's `get_rep`, D97). -/
theorem rewrite_transp2 {c d : String}
    (h : Equation.rewrite? ⟨.app d [.app c [.var 0, .var 1]], .var 0⟩ f args = some b) :
    ∃ m y, args = [node c [m, y]] ∧ b = m := by
  simp only [Equation.rewrite?] at h
  split at h
  · obtain ⟨s, hs, rfl⟩ := Option.map_eq_some_iff.1 h
    have hl := matchEquationTerms_length hs
    match args, hl, hs with
    | [x], _, hs =>
      obtain ⟨s1, h1, h2⟩ := matchEquationTerms_cons hs
      obtain rfl := matchEquationTerms_nil h2
      obtain ⟨xs, rfl, hxs⟩ := matchEquationTerm_app h1
      have hl1 := matchEquationTerms_length hxs
      match xs, hl1, hxs with
      | [m, y], _, hxs =>
        obtain ⟨t1, g1, g2⟩ := matchEquationTerms_cons hxs
        obtain ⟨t2, g3, g4⟩ := matchEquationTerms_cons g2
        obtain rfl := matchEquationTerms_nil g4
        rcases matchEquationTerm_var g1 with ⟨hl4, -⟩ | ⟨-, rfl⟩
        · simp at hl4
        rcases matchEquationTerm_var g3 with ⟨hl5, -⟩ | ⟨-, rfl⟩
        · simp [List.lookup] at hl5
        exact ⟨m, y, rfl, by simp [instEquationTerm, List.lookup]⟩
  · simp at h

/-- `d(c(x, y), y) = x` (SAPIC's `check_rep`, D97). -/
theorem rewrite_transp2k {c d : String}
    (h : Equation.rewrite? ⟨.app d [.app c [.var 0, .var 1], .var 1], .var 0⟩ f args = some b) :
    ∃ m y, args = [node c [m, y], y] ∧ b = m := by
  simp only [Equation.rewrite?] at h
  split at h
  · obtain ⟨s, hs, rfl⟩ := Option.map_eq_some_iff.1 h
    have hl := matchEquationTerms_length hs
    match args, hl, hs with
    | [x, key], _, hs =>
      obtain ⟨s1, h1, h2⟩ := matchEquationTerms_cons hs
      obtain ⟨s2, h3, h4⟩ := matchEquationTerms_cons h2
      obtain rfl := matchEquationTerms_nil h4
      obtain ⟨xs, rfl, hxs⟩ := matchEquationTerm_app h1
      have hl1 := matchEquationTerms_length hxs
      match xs, hl1, hxs with
      | [m, y], _, hxs =>
        obtain ⟨t1, g1, g2⟩ := matchEquationTerms_cons hxs
        obtain ⟨t2, g3, g4⟩ := matchEquationTerms_cons g2
        obtain rfl := matchEquationTerms_nil g4
        rcases matchEquationTerm_var g1 with ⟨hl4, -⟩ | ⟨-, rfl⟩
        · simp at hl4
        rcases matchEquationTerm_var g3 with ⟨hl5, -⟩ | ⟨-, rfl⟩
        · simp [List.lookup] at hl5
        rcases matchEquationTerm_var h3 with ⟨hl3, rfl⟩ | ⟨hl3, -⟩
        · simp [List.lookup] at hl3
          subst hl3
          exact ⟨m, y, rfl, by simp [instEquationTerm, List.lookup]⟩
        · simp [List.lookup] at hl3
  · simp at h

/-- `c(F(x), S(x)) = x` (D95). -/
theorem rewrite_eta {c F S : String}
    (h : Equation.rewrite? ⟨.app c [.app F [.var 0], .app S [.var 0]], .var 0⟩ f args = some b) :
    ∃ m, args = [node F [m], node S [m]] ∧ b = m := by
  simp only [Equation.rewrite?] at h
  split at h
  · obtain ⟨s, hs, rfl⟩ := Option.map_eq_some_iff.1 h
    have hl := matchEquationTerms_length hs
    match args, hl, hs with
    | [x, y], _, hs =>
      obtain ⟨s1, h1, h2⟩ := matchEquationTerms_cons hs
      obtain ⟨s2, h3, h4⟩ := matchEquationTerms_cons h2
      obtain rfl := matchEquationTerms_nil h4
      obtain ⟨xs, rfl, hxs⟩ := matchEquationTerm_app h1
      have hl1 := matchEquationTerms_length hxs
      match xs, hl1, hxs with
      | [m], _, hxs =>
        obtain ⟨t1, g1, g2⟩ := matchEquationTerms_cons hxs
        obtain rfl := matchEquationTerms_nil g2
        rcases matchEquationTerm_var g1 with ⟨hl4, -⟩ | ⟨-, rfl⟩
        · simp at hl4
        obtain ⟨ys, rfl, hys⟩ := matchEquationTerm_app h3
        have hl2 := matchEquationTerms_length hys
        match ys, hl2, hys with
        | [m'], _, hys =>
          obtain ⟨t2, g3, g4⟩ := matchEquationTerms_cons hys
          obtain rfl := matchEquationTerms_nil g4
          rcases matchEquationTerm_var g3 with ⟨hl5, rfl⟩ | ⟨hl5, -⟩
          · simp [List.lookup] at hl5
            subst hl5
            exact ⟨m, rfl, by simp [instEquationTerm, List.lookup]⟩
          · simp [List.lookup] at hl5
  · simp at h

/-- `d(c(x, r, pk(y)), y) = x`. -/
theorem rewrite_penc3 {c d : String}
    (h : Equation.rewrite? ⟨.app d [.app c [.var 0, .var 1, .app "pk" [.var 2]], .var 2], .var 0⟩ f args = some b) :
    ∃ m r k, args = [node c [m, r, node "pk" [k]], k] ∧ b = m := by
  simp only [Equation.rewrite?] at h
  split at h
  · obtain ⟨s, hs, rfl⟩ := Option.map_eq_some_iff.1 h
    have hl := matchEquationTerms_length hs
    match args, hl, hs with
    | [x, key], _, hs =>
      obtain ⟨s1, h1, h2⟩ := matchEquationTerms_cons hs
      obtain ⟨s2, h3, h4⟩ := matchEquationTerms_cons h2
      obtain rfl := matchEquationTerms_nil h4
      obtain ⟨xs, rfl, hxs⟩ := matchEquationTerm_app h1
      have hl1 := matchEquationTerms_length hxs
      match xs, hl1, hxs with
      | [m, r, p], _, hxs =>
        obtain ⟨t1, g1, g2⟩ := matchEquationTerms_cons hxs
        obtain ⟨t2, g3, g4⟩ := matchEquationTerms_cons g2
        obtain ⟨t3, g5, g6⟩ := matchEquationTerms_cons g4
        obtain rfl := matchEquationTerms_nil g6
        rcases matchEquationTerm_var g1 with ⟨hl4, -⟩ | ⟨-, rfl⟩
        · simp at hl4
        rcases matchEquationTerm_var g3 with ⟨hl5, -⟩ | ⟨-, rfl⟩
        · simp [List.lookup] at hl5
        obtain ⟨ys, rfl, hys⟩ := matchEquationTerm_app g5
        have hl2 := matchEquationTerms_length hys
        match ys, hl2, hys with
        | [k], _, hys =>
          obtain ⟨t4, g7, g8⟩ := matchEquationTerms_cons hys
          obtain rfl := matchEquationTerms_nil g8
          rcases matchEquationTerm_var g7 with ⟨hl6, -⟩ | ⟨-, rfl⟩
          · simp [List.lookup] at hl6
          rcases matchEquationTerm_var h3 with ⟨hl3, rfl⟩ | ⟨hl3, -⟩
          · simp [List.lookup] at hl3
            subst hl3
            exact ⟨m, r, k, rfl, by simp [instEquationTerm, List.lookup]⟩
          · simp [List.lookup] at hl3
  · simp at h

variable [ExecTrace.Def] [ProofTrace.Def] [AppPreds]

omit [Bytes.Has Literal.BytesPart.Functor] [Bytes.Has Random.BytesPart.Functor] [ExecTrace.Def]
  [ProofTrace.Def] [AppPreds] in
/-- A user constructor with a role has the shape of its role. -/
theorem shape_role {c : String} {ρ : Role} (hc : AppRoles.role c = some ρ) (hcr : c ∉ reserved)
    (args : List Bytes) : shape c args = roleShape c (some ρ) args := by
  unfold shape
  split <;> simp_all [reserved, destructors, Signature.dhSyms]

omit [Bytes.Has Literal.BytesPart.Functor] [Bytes.Has Random.BytesPart.Functor] in
/-- A transparent constructor has the meet of its arguments' labels. -/
theorem labelRule_transp [Bytes.usage.Def] {c : String} (hc : AppRoles.role c = some .transp)
    (hcr : c ∉ reserved) (tr : ProofTrace) (args : List Bytes) (g : Bytes → Label) :
    labelRule tr c args g = args.foldr (fun a l => (g a).meet l) Label.pub := by
  have hd : ¬ (c ∈ destructors ∨ c = "pk") := by
    rintro (h | rfl)
    · exact hcr (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ h)))
    · exact hcr (by simp [reserved])
  unfold labelRule
  simp only [hd, ↓reduceIte, shape_role hc hcr, roleShape]

omit [Bytes.Has Literal.BytesPart.Functor] [Bytes.Has Random.BytesPart.Functor] in
/-- A public symbol without a role that is not a builtin's has the meet of its arguments' labels
    (the generic shape). -/
theorem labelRule_generic [Bytes.usage.Def] {c : String} (hcr : c ∉ reserved) (hc : AppRoles.role c = none)
    (hp : AppRoles.priv c = false) (tr : ProofTrace) (args : List Bytes) (g : Bytes → Label) :
    labelRule tr c args g = args.foldr (fun a l => (g a).meet l) Label.pub := by
  have hd : ¬ (c ∈ destructors ∨ c = "pk") := by
    rintro (h | rfl)
    · exact hcr (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ h)))
    · exact hcr (by simp [reserved])
  have hs : shape c args = .other := by
    unfold shape
    split <;> simp_all [reserved, destructors, Signature.dhSyms]
  unfold labelRule
  simp only [hd, ↓reduceIte, hs]

omit [Bytes.Has Literal.BytesPart.Functor] [Bytes.Has Random.BytesPart.Functor] in
/-- A signature that reveals its message has the message's label. -/
theorem labelRule_recSig [Bytes.usage.Def] {c : String} (hc : AppRoles.role c = some .recSig)
    (hcr : c ∉ reserved) (tr : ProofTrace) (m k : Bytes) (g : Bytes → Label) :
    labelRule tr c [m, k] g = g m := by
  have hd : ¬ (c ∈ destructors ∨ c = "pk") := by
    rintro (h | rfl)
    · exact hcr (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ h)))
    · exact hcr (by simp [reserved])
  unfold labelRule
  simp only [hd, ↓reduceIte, shape_role hc hcr]
  rfl

omit [Bytes.Has Literal.BytesPart.Functor] [Bytes.Has Random.BytesPart.Functor] in
/-- With the role `recSig` (D74), the builtin `sign(m, k)` has the message's label. -/
theorem labelRule_sign_rec [Bytes.usage.Def] (hc : AppRoles.role "sign" = some .recSig) (tr : ProofTrace)
    (m k : Bytes) (g : Bytes → Label) : labelRule tr "sign" [m, k] g = g m := by
  unfold labelRule
  rw [if_neg (by decide), shape_sign_rec m k hc]

end Known

/-! ## The attacker knows only publishable values -/

section Attacker

variable [Bytes.Def] [Bytes.Has AppF] [Bytes.Has Literal.BytesPart.Functor] [Bytes.Has Random.BytesPart.Functor]
variable [ExecTrace.Def] [ProofTrace.Def] [AppPreds] [AppRoles]
variable [Bytes.Invariants.Def] [Bytes.Invariants.Has App.invariants] [Bytes.Invariants.Lawful]

omit [Bytes.Has Literal.BytesPart.Functor] [Bytes.Has Random.BytesPart.Functor] [Bytes.Invariants.Has App.invariants]
  [Bytes.Invariants.Lawful] in
theorem foldr_meet_canFlow {tr : ExecTrace} {args : List Bytes} {g : Bytes → Label}
    (h : ∀ a ∈ args, (g a).CanFlow Label.pub tr) :
    (args.foldr (fun a l => (g a).meet l) Label.pub).CanFlow Label.pub tr := by
  induction args with
  | nil => exact Label.canFlow_refl _ _
  | cons a as ih =>
    simp only [List.foldr_cons, Label.meet_canFlow]
    exact ⟨h a (by simp), ih fun b hb => h b (List.mem_cons_of_mem _ hb)⟩

omit [Bytes.Has Literal.BytesPart.Functor] [Bytes.Has Random.BytesPart.Functor] [Bytes.Invariants.Has App.invariants]
  [Bytes.Invariants.Lawful] in
theorem join_canFlow_pub {tr : ExecTrace} (l1 : Label) {l2 : Label} (h : l2.CanFlow Label.pub tr) :
    (l1.join l2).CanFlow Label.pub tr := by
  intro trL hle hc
  simp only [Label.isCorrupt_join]
  exact .inr (h trL hle hc)

omit [Bytes.Has Literal.BytesPart.Functor] [Bytes.Has Random.BytesPart.Functor] [Bytes.Invariants.Has App.invariants]
  [Bytes.Invariants.Lawful] in
theorem dhPart_canFlow_all {tr : ExecTrace} {g : Bytes → Label} {e : Bytes}
    (h : ∀ a ∈ dhAtoms e, (g a).CanFlow Label.pub tr) : (Label.dhPart g e).CanFlow Label.pub tr := by
  intro trL hle hc
  refine ⟨node "one" [], fun a ha => by rw [dhFactors_one] at ha; exact absurd rfl ha,
    .inl fun a => by rw [dhFactors_one]; rfl, fun a ha _ => h a ha trL hle hc⟩

omit [Bytes.Has Literal.BytesPart.Functor] [Bytes.Has Random.BytesPart.Functor] [Bytes.Invariants.Has App.invariants]
  [Bytes.Invariants.Lawful] [AppPreds] [AppRoles] in
/-- A scalar of known atoms has a corrupt part (D153), as `dhPart_canFlow_all`. -/
theorem ptPart_canFlow_all {tr : ExecTrace} {P g : Bytes → Label} {e : Bytes}
    (h : ∀ a ∈ dhAtoms e, (g a).CanFlow Label.pub tr) : (Label.ptPart P g e).CanFlow Label.pub tr := by
  intro trL hle hc
  refine ⟨node "one" [], fun a ha => by rw [dhFactors_one] at ha; exact absurd rfl ha,
    .inl fun a => by rw [dhFactors_one]; rfl, fun a ha _ => h a ha trL hle hc⟩

omit [Bytes.Has Literal.BytesPart.Functor] [Bytes.Has Random.BytesPart.Functor] [Bytes.Invariants.Has App.invariants]
  [Bytes.Invariants.Lawful] in
/-- A public key of keys that flow to `pub` flows to `pub` (D88). -/
theorem pkRule_canFlow_pub {tr : ExecTrace} {args : List Bytes} {g : Bytes → Label}
    (h : ∀ a ∈ args, (g a).CanFlow Label.pub tr) : (pkRule args g).CanFlow Label.pub tr := by
  unfold pkRule
  split
  · exact Label.canFlow_refl _ _
  · match args, h with
    | [k], h =>
      intro trL hle hc
      show ((_ : Label).join (g k)).IsCorrupt trL
      simp only [Label.isCorrupt_join]
      exact .inr (h k (by simp) trL hle hc)
    | [], _ => exact Label.canFlow_refl _ _
    | _ :: _ :: _, _ => exact Label.canFlow_refl _ _

omit [Bytes.Has Literal.BytesPart.Functor] [Bytes.Has Random.BytesPart.Functor] [Bytes.Invariants.Has App.invariants]
  [Bytes.Invariants.Lawful] in
theorem labelRule_pub {tr : ProofTrace} {f : String} {args : List Bytes}
    (h : ∀ a ∈ readsOf args, (a.label tr).CanFlow Label.pub tr.erase)
    (hpriv : f ∈ reserved ∨ AppRoles.priv f = false) :
    (labelRule tr f args (·.label tr)).CanFlow Label.pub tr.erase := by
  have h' : ∀ a ∈ args, (a.label tr).CanFlow Label.pub tr.erase := fun a ha => h a (mem_readsOf_of_mem ha)
  unfold labelRule
  split
  · split
    · exact foldr_meet_canFlow h'
    · split
      · exact pkRule_canFlow_pub h'
      · exact Label.canFlow_refl _ _
  · cases hs : shape f args with
    | senc m k =>
      obtain ⟨hm, hk⟩ := shape_senc hs
      have both : ((m.label tr).meet (k.label tr)).CanFlow Label.pub tr.erase := by
        rw [Label.meet_canFlow]; exact ⟨h' m hm, h' k hk⟩
      change (sencRule m k (k.usage tr) (·.label tr)).CanFlow Label.pub tr.erase
      unfold sencRule
      split
      · exact both
      · split
        · exact Label.canFlow_refl _ _
        · exact fun trL le hc => .inr (both trL le hc)
    | aenc => exact Label.canFlow_refl _ _
    | ienc => exact Label.canFlow_refl _ _
    | aead => exact Label.canFlow_refl _ _
    | aeadP => exact Label.canFlow_refl _ _
    | sign => exact Label.canFlow_refl _ _
    | revealSign m sk => exact h' m (shape_revealSign hs).1
    | hash x =>
      intro trL hle hc
      simp only [Label.isCorrupt_join]
      exact .inl (.inr (h' x (shape_hash hs) trL hle hc))
    | uhash c x =>
      intro trL hle hc
      simp only [Label.isCorrupt_join]
      exact .inl (.inr (h' x (shape_uhash hs) trL hle hc))
    | exp b e =>
      obtain ⟨hb, he⟩ := shape_exp hs
      show ((b.label tr).meet (Label.dhPartB b (·.label tr) e)).CanFlow Label.pub tr.erase
      rw [Label.meet_canFlow]
      exact ⟨h' b hb, ptPart_canFlow_all fun a ha => h a (mem_readsOf_atom he ha)⟩
    | pmult s q =>
      have hsa : s ∈ args := shape_args hs s (by simp [Shape.args])
      have hqa : q ∈ args := shape_args hs q (by simp [Shape.args])
      show (pmultLabel s q (·.label tr)).CanFlow Label.pub tr.erase
      unfold pmultLabel
      split
      · exact foldr_meet_canFlow fun a ha => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl | rfl
          · exact h' _ hsa
          · exact h' _ hqa
      · rw [Label.meet_canFlow]
        exact ⟨h' q hqa, ptPart_canFlow_all fun a ha => h a (mem_readsOf_atom hsa ha)⟩
    | priv =>
      obtain ⟨hr, hp⟩ := shape_priv hs
      rcases hpriv with h1 | h1
      · exact absurd h1 hr
      · rw [h1] at hp; cases hp
    | mac => exact Label.canFlow_refl _ _
    | kdf h xs =>
      exact join_canFlow_pub _ (foldr_meet_canFlow fun a ha => h' a (shape_args hs a (by simpa [Shape.args] using ha)))
    | xsum xs =>
      have hx : ∀ a ∈ xs, a ∈ args := fun a ha => shape_args hs a (by simpa [Shape.args] using ha)
      intro trL hle hc
      refine ⟨fun e he _ => h' e (hx e he) trL hle hc, fun grp hg => ?_⟩
      obtain ⟨e, he, hpe⟩ := exists_pad_of_odd hg
      have h2 : e.label tr = AppPreds.padLabel grp := hpe.2
      have := h' e (hx e he) trL hle hc
      rw [h2] at this
      exact this
    | xenc => exact Label.canFlow_refl _ _
    | other => exact foldr_meet_canFlow h'

theorem node_args_publishable {tr : ProofTrace} {f : String} {args : List Bytes}
    (hf : f ∉ destructors) (hs : shape f args = .other) (hns : f ≠ "pk")
    (h : (node f args).Publishable tr) : ∀ a ∈ args, a.Publishable tr := by
  intro a ha
  obtain ⟨hi, hl⟩ := h
  refine ⟨((node_Invariant f args tr).1 hi).1 a ha, ?_⟩
  rw [node_label] at hl
  have : labelRule tr f args (·.label tr) = args.foldr (fun a l => (a.label tr).meet l) Label.pub := by
    unfold labelRule
    simp only [hf, hns, or_self, ↓reduceIte, hs]
  rw [this] at hl
  clear this hi hs
  induction args with
  | nil => cases ha
  | cons b bs ih =>
    simp only [List.foldr_cons, Label.meet_canFlow] at hl
    rcases List.mem_cons.1 ha with rfl | hb
    · exact hl.1
    · exact ih hb hl.2

theorem shape_dh_other {f : String} (hf : f ∈ ["mult", "inv", "one", "DH_neutral"]) (args : List Bytes) :
    shape f args = .other := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl <;> unfold shape <;> split <;> simp_all [reserved, Signature.dhSyms]

/-- **The atoms of a publishable value are publishable** (products and inverses are generic
    nodes, publishable iff their arguments are). -/
theorem atoms_publishable {tr : ProofTrace} :
    ∀ (b : Bytes), b.Publishable tr → ∀ y ∈ dhAtoms b, y.Publishable tr := by
  apply app_induction (fun b => b.Publishable tr → ∀ y ∈ dhAtoms b, y.Publishable tr)
  · intro b hv hb y hy
    rw [dhAtoms_of_none hv, List.mem_singleton] at hy
    subst hy; exact hb
  · intro v ih hb y hy
    have hn : BytesView.pack v = node v.sym v.args := rfl
    rw [hn] at hb hy
    rcases mem_dhAtoms_node hy with h | ⟨hs, a, ha, hya⟩
    · rw [h]; exact hb
    · have hsh : shape v.sym v.args = .other := shape_dh_other (by rcases hs with h | h <;> simp [h]) _
      have hd : v.sym ∉ destructors := by rcases hs with h | h <;> (rw [h]; decide)
      have hp : v.sym ≠ "pk" := by rcases hs with h | h <;> (rw [h]; decide)
      exact ih a ha (node_args_publishable hd hsh hp hb a ha) y hya

/-- A node of publishable arguments is publishable. -/
theorem node_publishable {tr : ProofTrace} {f : String} {args : List Bytes}
    (h : ∀ a ∈ args, a.Publishable tr)
    (hpriv : f ∈ reserved ∨ AppRoles.priv f = false := by
      first | exact Or.inl (by decide) | exact Or.inr rfl | decide) : (node f args).Publishable tr := by
  refine ⟨(node_Invariant f args tr).2 ⟨fun a ha => (h a ha).1, ?_⟩, ?_⟩
  · cases hs : shape f args with
    | senc m k => obtain ⟨hm, hk⟩ := shape_senc hs; exact .inr ⟨h m hm, h k hk⟩
    | aenc m p =>
      obtain ⟨hm, hp⟩ := shape_aenc hs
      simp only [invExtra]
      refine ⟨?_, .inr (h p hp)⟩
      cases hk : pkKey? p with
      | some k =>
        have hpi := (h p hp).1
        rw [pkKey?_some hk, node_Invariant] at hpi
        exact ⟨Bytes.wellFormed_of_invariant k tr (hpi.1 k (by simp)), .inr (h m hm)⟩
      | none => exact h m hm
    | ienc m p P M Q =>
      obtain ⟨hm, hp⟩ := shape_ienc hs
      simp only [invExtra]
      cases hk : ibeKey? P M Q p with
      | some k =>
        obtain ⟨a, msk, rfl, rfl⟩ := ibeKey?_some hk
        have hpi := (h _ hp).1
        rw [node_Invariant] at hpi
        have hmi := hpi.1 (node M [msk]) (by simp)
        rw [node_Invariant] at hmi
        refine ⟨(node_WellFormed _ _ tr).2 ?_, .inr (h m hm)⟩
        intro x hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl
        · exact Bytes.wellFormed_of_invariant _ tr (hpi.1 _ (by simp))
        · exact Bytes.wellFormed_of_invariant _ tr (hmi.1 _ (by simp))
      | none => exact h m hm
    | aead k m ad => obtain ⟨hk, hm, -⟩ := shape_aead hs; exact .inr ⟨h m hm, h k hk⟩
    | aeadP k m ad =>
      obtain ⟨hk, hm, had⟩ := shape_aeadP hs; exact ⟨fun x hx => h x (had x hx), .inr ⟨h m hm, h k hk⟩⟩
    | sign m sk => obtain ⟨-, hsk⟩ := shape_sign hs; exact .inr (h sk hsk)
    | revealSign m sk => obtain ⟨-, hsk⟩ := shape_revealSign hs; exact .inr (h sk hsk)
    | hash x => exact fun _ => .inl (h x (shape_hash hs))
    | uhash c x => exact fun _ => .inl (h x (shape_uhash hs))
    | exp => trivial
    | pmult => trivial
    | priv => trivial
    | mac k m => obtain ⟨hk, -⟩ := shape_mac hs; exact .inr (h k hk)
    | kdf => trivial
    | xsum => trivial
    | xenc c a b => obtain ⟨ha, hb⟩ := shape_xenc hs; exact .inr ⟨h a ha, h b hb⟩
    | other => trivial
  · rw [node_label]
    refine labelRule_pub ?_ hpriv
    intro a ha
    rcases List.mem_append.1 ha with ha | ha
    · exact (h a ha).2
    · obtain ⟨b, hb, hab⟩ := List.mem_flatMap.1 ha
      exact (atoms_publishable b (h b hb) a hab).2

/-! ### Diffie-Hellman: the attacker's products, inverses and powers -/

omit [Bytes.Invariants.Lawful] in
theorem node_Invariant_other {tr : ProofTrace} {f : String} {args : List Bytes}
    (hs : shape f args = .other) (h : ∀ a ∈ args, a.Invariant tr) : (node f args).Invariant tr :=
  (node_Invariant f args tr).2 ⟨h, by rw [hs]; trivial⟩

theorem dhOfFactors_publishable {tr : ProofTrace} {fs : List (Bytes × Int)}
    (h : ∀ p ∈ fs, p.1.Publishable tr) : (dhOfFactors fs).Publishable tr :=
  dhOfFactors_ind (fun b => b.Publishable tr) h (node_publishable (by simp))
    (fun _ hx => node_publishable hx) (fun _ hx => node_publishable (by simpa using hx))

theorem dhOfFactors_Invariant {tr : ProofTrace} {fs : List (Bytes × Int)}
    (h : ∀ p ∈ fs, p.1.Invariant tr) : (dhOfFactors fs).Invariant tr :=
  dhOfFactors_ind (fun b => b.Invariant tr) h (node_Invariant_other (shape_dh_other (by simp) _) (by simp))
    (fun _ hx => node_Invariant_other (shape_dh_other (by simp) _) hx)
    (fun _ hx => node_Invariant_other (shape_dh_other (by simp) _) (by simpa using hx))

theorem mkMult_publishable {tr : ProofTrace} {args : List Bytes} (h : ∀ a ∈ args, a.Publishable tr) :
    (mkMult args).Publishable tr := by
  unfold mkMult
  exact dhOfFactors_publishable fun p hp => by
    obtain ⟨a, ha, hpa, -⟩ := mem_collect_mult hp
    exact atoms_publishable a (h a ha) _ hpa

theorem mkMult_Invariant {tr : ProofTrace} {args : List Bytes} (h : ∀ a ∈ args, a.Invariant tr) :
    (mkMult args).Invariant tr := by
  unfold mkMult
  exact dhOfFactors_Invariant fun p hp => by
    obtain ⟨a, ha, hpa, -⟩ := mem_collect_mult hp
    exact Invariant_atoms (h a ha) _ hpa

theorem mkInv_publishable {tr : ProofTrace} {x : Bytes} (h : x.Publishable tr) : (mkInv x).Publishable tr := by
  unfold mkInv
  exact dhOfFactors_publishable fun p hp => atoms_publishable x h _ (mem_collect_inv hp).1

theorem mkInv_Invariant {tr : ProofTrace} {x : Bytes} (h : x.Invariant tr) : (mkInv x).Invariant tr := by
  unfold mkInv
  exact dhOfFactors_Invariant fun p hp => Invariant_atoms h _ (mem_collect_inv hp).1

/-- The label of a power `b^e`: `b`'s, and the exponent's part by the base (D69, D210). -/
theorem exp_label_pub {tr : ProofTrace} {b e : Bytes} :
    ((node "exp" [b, e]).label tr).CanFlow Label.pub tr.erase ↔
      (b.label tr).CanFlow Label.pub tr.erase ∧
      (Label.dhPartB b (·.label tr) e).CanFlow Label.pub tr.erase := by
  rw [node_label]
  have hd : ¬ ("exp" ∈ destructors ∨ "exp" = "pk") := by decide
  unfold labelRule
  rw [if_neg hd, shape_exp_eq]
  exact Label.meet_canFlow _ _ _ _ ▸ Iff.rfl

theorem exp_Invariant {tr : ProofTrace} {b e : Bytes} :
    (node "exp" [b, e]).Invariant tr ↔ b.Invariant tr ∧ e.Invariant tr := by
  rw [node_Invariant, shape_exp_eq]
  simp [invExtra]

/-- A power keeps the invariant. -/
theorem mkExp_Invariant {tr : ProofTrace} {x e : Bytes} (hx : x.Invariant tr) (he : e.Invariant tr) :
    (mkExp x e).Invariant tr := by
  rcases mkExp_cases x e with h | ⟨b, e0, rfl, h | h⟩ | h
  · rw [h]; exact hx
  · rw [h]; exact (exp_Invariant.1 hx).1
  · rw [h]
    obtain ⟨hbi, he0i⟩ := exp_Invariant.1 hx
    refine exp_Invariant.2 ⟨hbi, mkMult_Invariant ?_⟩
    intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · exact he0i
    · exact he
  · rw [h]; exact exp_Invariant.2 ⟨hx, he⟩

/-- The closure that the label rule of powers needs from the protocol's public powers (design
    document §16, D69): dropping atoms whose labels are corrupt from a product with a public power
    leaves a product with a public power (or none), on the trace itself (whose events carry the
    invariant). The default `dhPub` has it (`dhDropAt_default`); a protocol that declares its own
    proves it with the trace invariant. The public powers are those of each base (`dhPubB`, D210);
    by default the same for every base. -/
def DHDropAt (tr : ProofTrace) : Prop :=
  ∀ (b f f' : Bytes), (AppPreds.dhPubB b f).IsCorrupt tr.erase →
    (∀ a, fw (dhFactors f') a ≠ fw (dhFactors f) a → fw (dhFactors f') a = 0 ∧ (a.label tr).IsCorrupt tr.erase) →
    (∀ a, fw (dhFactors f') a = 0) ∨ (AppPreds.dhPubB b f').IsCorrupt tr.erase

theorem dhDropAt_default (hdef : ∀ f, AppPreds.dhPub f = Label.ofProp (DefaultPub f)) (tr : ProofTrace)
    (hB : DHBaseUnaware := by exact fun _ _ => rfl) : DHDropAt tr := by
  intro b f f' hf hd
  right
  rw [hB, hdef] at hf ⊢
  obtain ⟨z, hz⟩ := hf
  refine ⟨z, fun a ha => ?_⟩
  by_cases he : fw (dhFactors f') a = fw (dhFactors f) a
  · rw [he] at ha ⊢; exact hz a ha
  · exact absurd (hd a he).1 ha

theorem fw_mult2 (x y a : Bytes) : fw (dhFactors (mkMult [x, y])) a = fw (dhFactors x) a + fw (dhFactors y) a := by
  simp only [fw_mkMult, List.flatMap_cons, List.flatMap_nil, List.append_nil, fw_append]

/-- **Raising a public power to a known exponent keeps it public** (D69): from `f` for `e0`, the
    product `f'` that drops the atoms that `e` cancels in `e0*e` serves for `e0*e`. -/
theorem dhPart_mul {tr : ProofTrace} {b e0 e : Bytes} (hdrop : DHDropAt tr)
    (h0 : (Label.dhPartB b (·.label tr) e0).CanFlow Label.pub tr.erase)
    (h1 : ∀ a ∈ dhAtoms e, (a.label tr).CanFlow Label.pub tr.erase) :
    (Label.dhPartB b (·.label tr) (mkMult [e0, e])).CanFlow Label.pub tr.erase := by
  intro trL hle _
  -- the witness on the trace itself, where the closure holds; then later
  have hp0 : Label.pub.IsCorrupt tr.erase := Label.isCorrupt_pub _
  suffices hs : (Label.dhPartB b (·.label tr) (mkMult [e0, e])).IsCorrupt tr.erase from
    (Label.dhPartB b (·.label tr) (mkMult [e0, e])).isCorrupt_mono _ _ hle hs
  obtain ⟨f, hfs, hfp, hfr⟩ := h0 tr.erase (Trace.le_refl _) hp0
  have hk : ∀ a, fw (dhFactors e) a ≠ 0 → (a.label tr).IsCorrupt tr.erase := fun a ha =>
    h1 a (mem_dhAtoms_of_fw ha) tr.erase (Trace.le_refl _) hp0
  -- the atoms of `f` that `e0*e` keeps
  let q : Bytes → Bool := fun a => fw (dhFactors (mkMult [e0, e])) a != 0
  let f' := dhOfFactors ((dhFactors f).filter (fun p => q p.1))
  have hf' : ∀ a, fw (dhFactors f') a = if q a then fw (dhFactors f) a else 0 := fun a => by
    rw [fw_dhOfFactors (fun p hp => dhFactors_atomic f p (List.mem_filter.1 hp).1), fw_filter_fst]
  have hm : ∀ a, fw (dhFactors (mkMult [e0, e])) a = fw (dhFactors e0) a + fw (dhFactors e) a := fw_mult2 e0 e
  -- an atom where `f` and `e0` differ, or that `e` has, is known
  have hknown : ∀ a, (fw (dhFactors e) a ≠ 0 ∨ fw (dhFactors e0) a ≠ fw (dhFactors f) a) →
      (a.label tr).IsCorrupt tr.erase := by
    intro a ha
    rcases ha with ha | ha
    · exact hk a ha
    · by_cases h0 : fw (dhFactors e0) a = 0
      · exact hfr a (hfs a (by rw [h0] at ha; exact Ne.symm ha)) ha
      · exact hfr a (mem_dhAtoms_of_fw h0) ha
  have hpub : (∀ a, fw (dhFactors f') a = 0) ∨ (AppPreds.dhPubB b f').IsCorrupt tr.erase := by
    rcases hfp with hz | hp
    · left; intro a; rw [hf', hz]; split <;> rfl
    · refine hdrop b f f' hp ?_
      intro a hne
      rw [hf'] at hne ⊢
      by_cases hqa : q a = true
      · simp only [hqa, ↓reduceIte] at hne; exact absurd rfl hne
      · simp only [hqa, Bool.false_eq_true, ↓reduceIte] at hne ⊢
        refine ⟨by simp, hknown a ?_⟩
        have hz : fw (dhFactors (mkMult [e0, e])) a = 0 := by simpa [q] using hqa
        rw [hm] at hz
        by_cases he : fw (dhFactors e) a = 0
        · right; rw [he] at hz; omega
        · left; exact he
  refine ⟨f', fun a ha => ?_, hpub, fun a _ hne => ?_⟩
  · rw [hf'] at ha
    by_cases hqa : q a = true
    · exact mem_dhAtoms_of_fw (by simpa [q] using hqa)
    · simp only [hqa, Bool.false_eq_true, ↓reduceIte] at ha; exact absurd rfl ha
  · rw [hf'] at hne
    by_cases hqa : q a = true
    · simp only [hqa, ↓reduceIte] at hne
      rw [hm] at hne
      by_cases he : fw (dhFactors e) a = 0
      · exact hknown a (.inr (by rw [he] at hne; omega))
      · exact hknown a (.inl he)
    · have hz : fw (dhFactors (mkMult [e0, e])) a = 0 := by simpa [q] using hqa
      simp only [hqa, Bool.false_eq_true, ↓reduceIte] at hne
      exact absurd hz hne

/-- **A power of publishable values is publishable**: folding `(b^e0)^e` multiplies the
    exponents, and a public power stays public (D69, given the closure of the protocol's public
    powers). -/
theorem mkExp_publishable {tr : ProofTrace} {x e : Bytes} (hdrop : DHDropAt tr) (hx : x.Publishable tr)
    (he : e.Publishable tr) : (mkExp x e).Publishable tr := by
  rcases mkExp_cases x e with h | ⟨b, e0, rfl, h | h⟩ | h
  · rw [h]; exact hx
  · rw [h]
    obtain ⟨hi, hl⟩ := hx
    exact ⟨(exp_Invariant.1 hi).1, (exp_label_pub.1 hl).1⟩
  · rw [h]
    obtain ⟨hi, hl⟩ := hx
    obtain ⟨hbi, he0i⟩ := exp_Invariant.1 hi
    obtain ⟨hbl, hal⟩ := exp_label_pub.1 hl
    refine ⟨exp_Invariant.2 ⟨hbi, mkMult_Invariant ?_⟩, exp_label_pub.2 ⟨hbl, ?_⟩⟩
    · intro a ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl
      · exact he0i
      · exact he.1
    · exact dhPart_mul hdrop hal fun a ha => (atoms_publishable e he a ha).2
  · rw [h]
    exact ⟨exp_Invariant.2 ⟨hx.1, he.1⟩,
      exp_label_pub.2 ⟨hx.2, ptPart_canFlow_all fun a ha => (atoms_publishable e he a ha).2⟩⟩

/-- A power of a publishable base that is not a power: publishable, without conditions. -/
theorem mkExp_publishable_base {tr : ProofTrace} {x e : Bytes} (hb : ∀ b e0, x ≠ node "exp" [b, e0])
    (hx : x.Publishable tr) (he : e.Publishable tr) : (mkExp x e).Publishable tr := by
  rcases mkExp_cases x e with h | ⟨b, e0, rfl, -⟩ | h
  · rw [h]; exact hx
  · exact absurd rfl (hb b e0)
  · rw [h]
    exact ⟨exp_Invariant.2 ⟨hx.1, he.1⟩,
      exp_label_pub.2 ⟨hx.2, ptPart_canFlow_all fun a ha => (atoms_publishable e he a ha).2⟩⟩

/-- **The Diffie-Hellman constructors keep publishability.** -/
theorem dhApp_publishable {tr : ProofTrace} (hdrop : DHDropAt tr) (f : String) (args : List Bytes)
    (hf : f ∈ Signature.dhSyms) (h : ∀ a ∈ args, a.Publishable tr) : (dhApp f args).Publishable tr := by
  unfold dhApp
  split
  · exact mkMult_publishable h
  · exact mkInv_publishable (h _ (by simp))
  · exact mkExp_publishable hdrop (h _ (by simp)) (h _ (by simp))
  · exact node_publishable h (.inl (by simp only [reserved, List.mem_append]; exact .inl (.inr hf)))

/-! ### Bilinear pairing: points and pairings

  By default (D132), `pmult` and `em` are generic nodes: the label of `pmult(s, P)` and of `em(P, Q)`
  is the meet of the arguments' labels. With the protocol's public scalars (`AppPreds.ptPub`,
  D153), a point `pmult(s, Q)` has `Q`'s label and the part of `s` (`Label.ptPart`), as a power;
  a pairing `em(P, Q)^(s*t)` keeps the label of a power. The attacker theorem holds in both cases
  (`bpApp_publishable`), the second given the closure `BPDropAt` of the public scalars. -/

/-- `em` is a generic node. -/
theorem shape_em (args : List Bytes) : shape "em" args = .other := by
  unfold shape; split <;> simp_all [reserved, Signature.bpSyms]

theorem shape_pmult_eq (s q : Bytes) : shape "pmult" [s, q] = .pmult s q := rfl

omit [Bytes.Has Literal.BytesPart.Functor] [Bytes.Has Random.BytesPart.Functor] [Bytes.Invariants.Has App.invariants]
  [Bytes.Invariants.Lawful] [AppRoles] [Bytes.Invariants.Def] in
theorem pmultLabel_none (hP : AppPreds.ptPub = none) (s q : Bytes) (g : Bytes → Label) :
    pmultLabel s q g = [s, q].foldr (fun a l => (g a).meet l) Label.pub := by
  unfold pmultLabel; rw [hP]

omit [Bytes.Has Literal.BytesPart.Functor] [Bytes.Has Random.BytesPart.Functor] [Bytes.Invariants.Has App.invariants]
  [Bytes.Invariants.Lawful] [AppRoles] [Bytes.Invariants.Def] in
theorem pmultLabel_some {P : Bytes → Bytes → Label} (hP : AppPreds.ptPub = some P) (s q : Bytes)
    (g : Bytes → Label) : pmultLabel s q g = (g q).meet (Label.ptPart (P q) g s) := by
  unfold pmultLabel; rw [hP]

/-- The label of a point `pmult(s, q)`. -/
theorem pmult_label (s q : Bytes) (tr : ProofTrace) :
    (node "pmult" [s, q]).label tr = pmultLabel s q (·.label tr) := by
  rw [node_label]
  unfold labelRule
  rw [if_neg (by decide), shape_pmult_eq]

theorem pmult_Invariant {tr : ProofTrace} {s q : Bytes} :
    (node "pmult" [s, q]).Invariant tr ↔ s.Invariant tr ∧ q.Invariant tr := by
  rw [node_Invariant, shape_pmult_eq]
  simp [invExtra]

/-- The closure that the label rule of points needs (D153) when the protocol declares public
    scalars (`ptPub = some P`), on the trace itself (whose events carry the invariant):
    * dropping atoms whose labels are corrupt from a public scalar of a base point leaves a public
      scalar (or none), as `DHDropAt` for powers: the attacker multiplies a public point by a known
      scalar;
    * the product of two public scalars of base points is a public power of their pairing base: the
      attacker pairs two public points `pmult(f1, P)` and `pmult(f2, Q)` to `em(P, Q)^(f1*f2)`
      (the public powers of the base `em(P, Q)`, `dhPubB`, D210). -/
def BPDropAt (tr : ProofTrace) : Prop :=
  ∀ P, AppPreds.ptPub = some P →
    (∀ (q f f' : Bytes), (P q f).IsCorrupt tr.erase →
      (∀ a, fw (dhFactors f') a ≠ fw (dhFactors f) a → fw (dhFactors f') a = 0 ∧ (a.label tr).IsCorrupt tr.erase) →
      (∀ a, fw (dhFactors f') a = 0) ∨ (P q f').IsCorrupt tr.erase) ∧
    (∀ (p q f1 f2 : Bytes), ((∀ a, fw (dhFactors f1) a = 0) ∨ (P p f1).IsCorrupt tr.erase) →
      ((∀ a, fw (dhFactors f2) a = 0) ∨ (P q f2).IsCorrupt tr.erase) →
      (∀ a, fw (dhFactors (mkMult [f1, f2])) a = 0) ∨
        (AppPreds.dhPubB (node "em" [p, q]) (mkMult [f1, f2])).IsCorrupt tr.erase)

omit [Bytes.Has Literal.BytesPart.Functor] [Bytes.Has Random.BytesPart.Functor] [Bytes.Invariants.Has App.invariants]
  [Bytes.Invariants.Lawful] [AppRoles] [Bytes.Invariants.Def] [ProofTrace.Def] [AppPreds] in
/-- **The part of a product of two scalars** (D153): from the parts of `s` (public scalars `P1`) and
    of `t` (`P2`), the part of `M = s*t` for `Q`, if the products of public scalars are `Q`'s
    (`hcl`) and `Q` is closed under dropping known atoms (`hdrop`). The pairing of two public points
    (`Q` the public powers), and a known multiple of a public point (`t` of known atoms). -/
theorem ptPart_pair {P1 P2 Q g : Bytes → Label} {trE : ExecTrace} {s t M : Bytes}
    (hcl : ∀ f1 f2, ((∀ a, fw (dhFactors f1) a = 0) ∨ (P1 f1).IsCorrupt trE) →
      ((∀ a, fw (dhFactors f2) a = 0) ∨ (P2 f2).IsCorrupt trE) →
      (∀ a, fw (dhFactors (mkMult [f1, f2])) a = 0) ∨ (Q (mkMult [f1, f2])).IsCorrupt trE)
    (hdrop : ∀ f f', (Q f).IsCorrupt trE →
      (∀ a, fw (dhFactors f') a ≠ fw (dhFactors f) a → fw (dhFactors f') a = 0 ∧ (g a).IsCorrupt trE) →
      (∀ a, fw (dhFactors f') a = 0) ∨ (Q f').IsCorrupt trE)
    (hM : ∀ a, fw (dhFactors M) a = fw (dhFactors s) a + fw (dhFactors t) a)
    (hs : (Label.ptPart P1 g s).IsCorrupt trE) (ht : (Label.ptPart P2 g t).IsCorrupt trE) :
    (Label.ptPart Q g M).IsCorrupt trE := by
  obtain ⟨f1, hs1, hp1, hr1⟩ := hs
  obtain ⟨f2, hs2, hp2, hr2⟩ := ht
  have hf12 : ∀ a, fw (dhFactors (mkMult [f1, f2])) a = fw (dhFactors f1) a + fw (dhFactors f2) a := fun a => by
    simp only [fw_mkMult, List.flatMap_cons, List.flatMap_nil, List.append_nil, fw_append]
  -- an atom where `s` and `f1`, or `t` and `f2`, differ is corrupt
  have hk1 : ∀ a, fw (dhFactors s) a ≠ fw (dhFactors f1) a → (g a).IsCorrupt trE := by
    intro a ha
    by_cases h0 : fw (dhFactors s) a = 0
    · exact hr1 a (hs1 a (by rw [h0] at ha; exact Ne.symm ha)) ha
    · exact hr1 a (mem_dhAtoms_of_fw h0) ha
  have hk2 : ∀ a, fw (dhFactors t) a ≠ fw (dhFactors f2) a → (g a).IsCorrupt trE := by
    intro a ha
    by_cases h0 : fw (dhFactors t) a = 0
    · exact hr2 a (hs2 a (by rw [h0] at ha; exact Ne.symm ha)) ha
    · exact hr2 a (mem_dhAtoms_of_fw h0) ha
  have hk : ∀ a, fw (dhFactors M) a ≠ fw (dhFactors (mkMult [f1, f2])) a → (g a).IsCorrupt trE := by
    intro a ha
    rw [hM, hf12] at ha
    by_cases h : fw (dhFactors s) a = fw (dhFactors f1) a
    · exact hk2 a (by omega)
    · exact hk1 a h
  -- the product of `f1` and `f2`, restricted to the atoms of `M`
  let q : Bytes → Bool := fun a => fw (dhFactors M) a != 0
  let f' := dhOfFactors ((dhFactors (mkMult [f1, f2])).filter (fun p => q p.1))
  have hf' : ∀ a, fw (dhFactors f') a = if q a then fw (dhFactors (mkMult [f1, f2])) a else 0 := fun a => by
    rw [fw_dhOfFactors (fun p hp => dhFactors_atomic _ p (List.mem_filter.1 hp).1), fw_filter_fst]
  have hpub : (∀ a, fw (dhFactors f') a = 0) ∨ (Q f').IsCorrupt trE := by
    rcases hcl f1 f2 hp1 hp2 with hz | hp
    · left; intro a; rw [hf', hz]; split <;> rfl
    · refine hdrop _ f' hp ?_
      intro a hne
      rw [hf'] at hne ⊢
      by_cases hqa : q a = true
      · simp only [hqa, ↓reduceIte] at hne; exact absurd rfl hne
      · simp only [hqa, Bool.false_eq_true, ↓reduceIte] at hne ⊢
        refine ⟨by simp, hk a ?_⟩
        have hz : fw (dhFactors M) a = 0 := by simpa [q] using hqa
        rw [hz]; exact hne
  refine ⟨f', fun a ha => ?_, hpub, fun a _ hne => ?_⟩
  · rw [hf'] at ha
    by_cases hqa : q a = true
    · exact mem_dhAtoms_of_fw (by simpa [q] using hqa)
    · simp only [hqa, Bool.false_eq_true, ↓reduceIte] at ha; exact absurd rfl ha
  · rw [hf'] at hne
    by_cases hqa : q a = true
    · simp only [hqa, ↓reduceIte] at hne
      exact hk a hne
    · have hz : fw (dhFactors M) a = 0 := by simpa [q] using hqa
      simp only [hqa, Bool.false_eq_true, ↓reduceIte] at hne
      exact absurd hz hne

omit [Bytes.Has Literal.BytesPart.Functor] [Bytes.Has Random.BytesPart.Functor] [Bytes.Invariants.Has App.invariants]
  [Bytes.Invariants.Lawful] [AppRoles] [Bytes.Invariants.Def] [ProofTrace.Def] [AppPreds] in
/-- **A known multiple of a scalar with a corrupt part** (D153): as `dhPart_mul`, for public
    scalars `P` closed under dropping known atoms. -/
theorem ptPart_mul {P g : Bytes → Label} {trE : ExecTrace} {e0 e M : Bytes}
    (hdrop : ∀ f f', (P f).IsCorrupt trE →
      (∀ a, fw (dhFactors f') a ≠ fw (dhFactors f) a → fw (dhFactors f') a = 0 ∧ (g a).IsCorrupt trE) →
      (∀ a, fw (dhFactors f') a = 0) ∨ (P f').IsCorrupt trE)
    (hM : ∀ a, fw (dhFactors M) a = fw (dhFactors e0) a + fw (dhFactors e) a)
    (h0 : (Label.ptPart P g e0).IsCorrupt trE) (h1 : ∀ a ∈ dhAtoms e, (g a).IsCorrupt trE) :
    (Label.ptPart P g M).IsCorrupt trE := by
  refine ptPart_pair (P2 := fun _ => Label.secret) (fun f1 f2 hp1 hp2 => ?_) hdrop hM h0
    ⟨node "one" [], fun a ha => by rw [dhFactors_one] at ha; exact absurd rfl ha,
      .inl fun a => by rw [dhFactors_one]; rfl, fun a ha _ => h1 a ha⟩
  have hz2 : ∀ a, fw (dhFactors f2) a = 0 := hp2.resolve_right (Label.not_isCorrupt_secret _)
  have hm : ∀ a, fw (dhFactors (mkMult [f1, f2])) a = fw (dhFactors f1) a := fun a => by
    simp only [fw_mkMult, List.flatMap_cons, List.flatMap_nil, List.append_nil, fw_append, hz2]; omega
  rcases hp1 with hz | hp
  · left; intro a; rw [hm, hz]
  · exact hdrop f1 _ hp fun a hne => absurd (hm a) hne

/-- The base point of a publishable point is publishable, and its scalar has the invariant and a
    corrupt part (with public scalars, D153). -/
theorem bpSplit_publishable_some {tr : ProofTrace} {p : Bytes} {P : Bytes → Bytes → Label}
    (hP : AppPreds.ptPub = some P) (h : p.Publishable tr) :
    (bpSplit p).2.Publishable tr ∧ (bpSplit p).1.Invariant tr ∧
      (Label.ptPart (P (bpSplit p).2) (·.label tr) (bpSplit p).1).IsCorrupt tr.erase := by
  have hone : (Label.ptPart (P p) (·.label tr) (node "one" [])).IsCorrupt tr.erase :=
    (ptPart_canFlow_all fun a ha => by rw [dhAtoms, dhFactors_one] at ha; cases ha) _ (Trace.le_refl _)
      (Label.isCorrupt_pub _)
  have honei : (node "one" []).Invariant tr := (node_publishable (f := "one") (args := []) (by simp)).1
  unfold bpSplit
  split
  · next v hv =>
    split
    · next s q hs ha =>
      have hb := eq_node_of_view hv
      rw [hs, ha] at hb
      rw [hb] at h
      obtain ⟨hi, hl⟩ := h
      rw [pmult_label, pmultLabel_some hP, Label.meet_canFlow] at hl
      exact ⟨⟨(pmult_Invariant.1 hi).2, hl.1⟩, (pmult_Invariant.1 hi).1,
        hl.2 _ (Trace.le_refl _) (Label.isCorrupt_pub _)⟩
    · exact ⟨h, honei, hone⟩
  · exact ⟨h, honei, hone⟩

/-- The scalar and the base point of a publishable point are publishable (generic points, D132). -/
theorem bpSplit_publishable {tr : ProofTrace} {p : Bytes} (hP : AppPreds.ptPub = none) (h : p.Publishable tr) :
    (bpSplit p).1.Publishable tr ∧ (bpSplit p).2.Publishable tr := by
  unfold bpSplit
  split
  · next v hv =>
    split
    · next s q hs ha =>
      have hb := eq_node_of_view hv
      rw [hs, ha] at hb
      rw [hb] at h
      obtain ⟨hi, hl⟩ := h
      rw [pmult_label, pmultLabel_none hP] at hl
      simp only [List.foldr_cons, List.foldr_nil, Label.meet_canFlow] at hl
      exact ⟨⟨(pmult_Invariant.1 hi).1, hl.1⟩, ⟨(pmult_Invariant.1 hi).2, hl.2.1⟩⟩
    · exact ⟨node_publishable (by simp), h⟩
  · exact ⟨node_publishable (by simp), h⟩

/-- **A point multiple of publishable values is publishable.** -/
theorem mkPMult_publishable {tr : ProofTrace} {s p : Bytes} (hbp : AppPreds.ptPub = none ∨ BPDropAt tr)
    (hs : s.Publishable tr) (hp : p.Publishable tr) : (mkPMult s p).Publishable tr := by
  unfold mkPMult
  rcases hsp : bpSplit p with ⟨t, q⟩
  simp only
  cases hP : (AppPreds.ptPub : Option (Bytes → Bytes → Label)) with
  | none =>
    obtain ⟨ht, hq⟩ := bpSplit_publishable hP hp
    rw [hsp] at ht hq
    have hst : (mkMult [s, t]).Publishable tr := mkMult_publishable (by
      intro a ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl
      · exact hs
      · exact ht)
    split
    · exact hq
    · refine node_publishable (fun a ha => ?_)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl
      · exact hst
      · exact hq
  | some P =>
    obtain ⟨hq, hti, htp⟩ := bpSplit_publishable_some hP hp
    rw [hsp] at hq hti htp
    have hd := (hbp.resolve_left (by rw [hP]; simp)) P hP
    split
    · exact hq
    · refine ⟨pmult_Invariant.2 ⟨mkMult_Invariant ?_, hq.1⟩, ?_⟩
      · intro a ha
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl
        · exact hs.1
        · exact hti
      · rw [pmult_label, pmultLabel_some hP, Label.meet_canFlow]
        refine ⟨hq.2, fun trL hle _ => Label.isCorrupt_mono _ _ _ hle ?_⟩
        exact ptPart_mul (hd.1 q) (fun a => by simp only [fw_mult2]; omega) htp
          fun a ha => (atoms_publishable s hs a ha).2 _ (Trace.le_refl _) (Label.isCorrupt_pub _)

/-- **A pairing of publishable values is publishable.** -/
theorem mkEm_publishable {tr : ProofTrace} {p q : Bytes} (hdrop : DHDropAt tr)
    (hbp : AppPreds.ptPub = none ∨ BPDropAt tr) (hp : p.Publishable tr) (hq : q.Publishable tr) :
    (mkEm p q).Publishable tr := by
  unfold mkEm
  rcases h1 : bpSplit p with ⟨s, p0⟩
  rcases h2 : bpSplit q with ⟨t, q0⟩
  simp only
  have hbne : ∀ b e0, (if compare p0 q0 != .gt then node "em" [p0, q0] else node "em" [q0, p0]) ≠
      node "exp" [b, e0] := by
    intro b e0 he
    split at he <;> exact absurd (node_inj he).1 (by decide)
  have hbase : p0.Publishable tr → q0.Publishable tr →
      (if compare p0 q0 != .gt then node "em" [p0, q0] else node "em" [q0, p0]).Publishable tr := by
    intro hp0 hq0
    split
    · exact node_publishable (fun a ha => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl
        · exact hp0
        · exact hq0)
    · exact node_publishable (fun a ha => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl
        · exact hq0
        · exact hp0)
  cases hP : (AppPreds.ptPub : Option (Bytes → Bytes → Label)) with
  | none =>
    obtain ⟨hs, hp0⟩ := bpSplit_publishable hP hp
    obtain ⟨ht, hq0⟩ := bpSplit_publishable hP hq
    rw [h1] at hs hp0
    rw [h2] at ht hq0
    apply mkExp_publishable_base hbne (hbase hp0 hq0)
    exact mkMult_publishable (by
      intro a ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl
      · exact hs
      · exact ht)
  | some P =>
    obtain ⟨hp0, hsi, hsp⟩ := bpSplit_publishable_some hP hp
    obtain ⟨hq0, hti, htp⟩ := bpSplit_publishable_some hP hq
    rw [h1] at hp0 hsi hsp
    rw [h2] at hq0 hti htp
    have hd := (hbp.resolve_left (by rw [hP]; simp)) P hP
    have hb := hbase hp0 hq0
    rcases mkExp_cases (if compare p0 q0 != .gt then node "em" [p0, q0] else node "em" [q0, p0])
      (mkMult [s, t]) with h | ⟨b, e0, hb', -⟩ | h
    · rw [h]; exact hb
    · exact absurd hb' (hbne b e0)
    · rw [h]
      refine ⟨exp_Invariant.2 ⟨hb.1, mkMult_Invariant ?_⟩, exp_label_pub.2 ⟨hb.2, ?_⟩⟩
      · intro a ha
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl
        · exact hsi
        · exact hti
      · -- the products of public scalars of `p0` and `q0` are public powers of the pairing base
        have hcl : ∀ f1 f2, ((∀ a, fw (dhFactors f1) a = 0) ∨ (P p0 f1).IsCorrupt tr.erase) →
            ((∀ a, fw (dhFactors f2) a = 0) ∨ (P q0 f2).IsCorrupt tr.erase) →
            (∀ a, fw (dhFactors (mkMult [f1, f2])) a = 0) ∨
              (AppPreds.dhPubB (if compare p0 q0 != .gt then node "em" [p0, q0] else node "em" [q0, p0])
                (mkMult [f1, f2])).IsCorrupt tr.erase := by
          intro f1 f2 hf1 hf2
          split
          · exact hd.2 p0 q0 f1 f2 hf1 hf2
          · have hc : mkMult [f2, f1] = mkMult [f1, f2] := mkMult_eq_of_fw fun a => by
              simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, fw_append]; omega
            rw [← hc]
            exact hd.2 q0 p0 f2 f1 hf2 hf1
        intro trL hle _
        exact Label.isCorrupt_mono _ _ _ hle
          (ptPart_pair hcl (hdrop _) (fw_mult2 s t) hsp htp)

/-- **The constructors of bilinear pairing keep publishability.** -/
theorem bpApp_publishable {tr : ProofTrace} (hdrop : DHDropAt tr) (hbp : AppPreds.ptPub = none ∨ BPDropAt tr)
    (f : String) (args : List Bytes) (hf : f ∈ Signature.bpSyms) (h : ∀ a ∈ args, a.Publishable tr) :
    (bpApp f args).Publishable tr := by
  unfold bpApp
  split
  · exact mkPMult_publishable hbp (h _ (by simp)) (h _ (by simp))
  · exact mkEm_publishable hdrop hbp (h _ (by simp)) (h _ (by simp))
  · exact node_publishable h (.inl (by simp only [reserved, List.mem_append]; exact .inr hf))

/-- "union" is a generic node: its label is the meet of its elements'. -/
theorem shape_union (args : List Bytes) : shape "union" args = .other := by
  unfold shape; split <;> simp_all [reserved]

/-- The elements of a publishable value, read as a multiset union, are publishable. -/
theorem unionArgs_publishable {tr : ProofTrace} {b : Bytes} (h : b.Publishable tr) :
    ∀ a ∈ unionArgs b, a.Publishable tr := by
  intro a ha
  unfold unionArgs at ha
  split at ha
  · next x hx =>
    split at ha
    · next hs =>
      have hb := eq_node_of_view hx
      rw [hs] at hb
      rw [hb] at h
      exact node_args_publishable (by decide) (shape_union _) (by decide) h a ha
    · simp only [List.mem_singleton] at ha; subst ha; exact h
  · simp only [List.mem_singleton] at ha; subst ha; exact h

/-- **A multiset union of publishable values is publishable.** -/
theorem mkUnion_publishable {tr : ProofTrace} {args : List Bytes} (h : ∀ a ∈ args, a.Publishable tr) :
    (mkUnion args).Publishable tr := by
  have hel : ∀ a ∈ (args.flatMap unionArgs).mergeSort (fun a b => compare a b != .gt), a.Publishable tr := by
    intro a ha
    rw [List.mem_mergeSort] at ha
    obtain ⟨b, hb, hab⟩ := List.mem_flatMap.1 ha
    exact unionArgs_publishable (h b hb) a hab
  unfold mkUnion
  split
  · next x hx => exact hel x (by rw [hx]; simp)
  · exact node_publishable hel

/-- **The arguments of a publishable multiset union are publishable** (a union is a generic
    node: its elements are; an argument that is itself a union is the node of its elements). -/
theorem mkUnion_args_publishable {tr : ProofTrace} {args : List Bytes} (h : (mkUnion args).Publishable tr) :
    ∀ a ∈ args, a.Publishable tr := by
  have hel : ∀ x ∈ (args.flatMap unionArgs).mergeSort (fun a b => compare a b != .gt), x.Publishable tr := by
    unfold mkUnion at h
    split at h
    · next y hy => intro x hx; rw [hy] at hx; simp only [List.mem_singleton] at hx; subst hx; exact h
    · exact node_args_publishable (by decide) (shape_union _) (by decide) h
  intro a ha
  have hsub : ∀ x ∈ unionArgs a, x.Publishable tr := fun x hx =>
    hel x ((List.mem_mergeSort).2 (List.mem_flatMap.2 ⟨a, ha, hx⟩))
  unfold unionArgs at hsub
  split at hsub
  · next v hv =>
    split at hsub
    · next hs =>
      have hb := eq_node_of_view hv
      rw [hs] at hb
      rw [hb]
      exact node_publishable hsub
    · exact hsub a (by simp)
  · exact hsub a (by simp)

/-- "xor" has the label of an exclusive or (design document §16, D87). -/
theorem shape_xor (args : List Bytes) : shape "xor" args = .xsum args := by
  simp [shape]

/-- A named exclusive or whose label uses the parity of the pads in each group.
The unit is public and the operator uses the ordinary application label rule. -/
structure PadSumLaws (op z : String) : Prop where
  ordinary : ¬ (op ∈ destructors ∨ op = "pk")
  sumShape : ∀ xs, shape op xs = .xsum xs
  unitPublic : z ∈ reserved ∨ AppRoles.priv z = false

theorem builtinPadSum : PadSumLaws "xor" "zero" :=
  ⟨by decide, shape_xor, .inl (by decide)⟩

theorem PadSumLaws.nodeLabel {op z : String} (spec : PadSumLaws op z) (xs : List Bytes) (tr : ProofTrace) :
    (node op xs).label tr = xorLabel tr xs (·.label tr) := by
  rw [node_label]
  unfold labelRule
  rw [if_neg spec.ordinary, spec.sumShape]

theorem node_label_xor (xs : List Bytes) (tr : ProofTrace) :
    (node "xor" xs).label tr = xorLabel tr xs (·.label tr) :=
  builtinPadSum.nodeLabel xs tr

theorem PadSumLaws.nodeInvariant {op z : String} (spec : PadSumLaws op z) (xs : List Bytes) (tr : ProofTrace) :
    (node op xs).Invariant tr ↔ ∀ a ∈ xs, a.Invariant tr := by
  rw [node_Invariant, spec.sumShape]
  exact ⟨fun h => h.1, fun h => ⟨h, trivial⟩⟩

theorem node_Invariant_xor (xs : List Bytes) (tr : ProofTrace) :
    (node "xor" xs).Invariant tr ↔ ∀ a ∈ xs, a.Invariant tr :=
  builtinPadSum.nodeInvariant xs tr

/-- The elements of a value with the invariant, read as an exclusive or, have it. -/
theorem PadSumLaws.componentInvariant {op z : String} (spec : PadSumLaws op z)
    {tr : ProofTrace} {b : Bytes} (h : b.Invariant tr) :
    ∀ a ∈ xorArgsN op z b, a.Invariant tr := by
  intro a ha
  unfold xorArgsN at ha
  split at ha
  · next x hx =>
    split at ha
    · next hs =>
      have hb := eq_node_of_view hx
      rw [hs] at hb
      rw [hb] at h
      exact (spec.nodeInvariant _ _).1 h a ha
    · split at ha
      · simp at ha
      · simp only [List.mem_singleton] at ha; subst ha; exact h
  · simp only [List.mem_singleton] at ha; subst ha; exact h

theorem xorArgs_Invariant' {tr : ProofTrace} {b : Bytes} (h : b.Invariant tr) : ∀ a ∈ xorArgs b, a.Invariant tr :=
  builtinPadSum.componentInvariant h

/-- **The elements of a publishable value that are not pads**, read as an exclusive or, are
    publishable (D87). -/
theorem PadSumLaws.publicNonpad {op z : String} (spec : PadSumLaws op z)
    {tr : ProofTrace} {b : Bytes} (h : b.Publishable tr) (a : Bytes)
    (ha : a ∈ xorArgsN op z b) (hnp : ∀ grp, ¬ padIn tr (·.label tr) grp a) : a.Publishable tr := by
  unfold xorArgsN at ha
  split at ha
  · next x hx =>
    split at ha
    · next hs =>
      have hb := eq_node_of_view hx
      rw [hs] at hb
      rw [hb] at h
      refine ⟨(spec.nodeInvariant _ _).1 h.1 a ha, fun trL hle hc => ?_⟩
      have := h.2 trL hle hc
      rw [spec.nodeLabel] at this
      exact this.1 a ha hnp
    · split at ha
      · simp at ha
      · simp only [List.mem_singleton] at ha; subst ha; exact h
  · simp only [List.mem_singleton] at ha; subst ha; exact h

theorem xorArgs_publishable_np {tr : ProofTrace} {b : Bytes} (h : b.Publishable tr) (a : Bytes)
    (ha : a ∈ xorArgs b) (hnp : ∀ grp, ¬ padIn tr (·.label tr) grp a) : a.Publishable tr :=
  builtinPadSum.publicNonpad h a ha hnp

/-- The elements of a publishable value, read as an exclusive or, are publishable, when no usage is a
    pad's (the default; D87). -/
theorem xorArgs_publishable {tr : ProofTrace} {b : Bytes} (h : b.Publishable tr) (a : Bytes)
    (ha : a ∈ xorArgs b) (hnp : ∀ u, AppPreds.padOf u = none := by intro _; rfl) : a.Publishable tr :=
  xorArgs_publishable_np h a ha (fun grp hp => by have := hp.1; rw [hnp] at this; cases this)

/-- A publishable value with an odd number of pads of a group among its elements: the group's label is
    corrupt (D87). -/
theorem PadSumLaws.oddCorrupt {op z : String} (spec : PadSumLaws op z)
    {tr : ProofTrace} {b : Bytes} {grp : Bytes} (h : b.Publishable tr)
    (hob : padCount tr (·.label tr) grp (xorArgsN op z b) % 2 = 1) :
    ∀ trL, tr.erase ≤ trL → (AppPreds.padLabel grp).IsCorrupt trL := by
  intro trL hle
  have hc : (b.label tr).IsCorrupt trL := h.2 trL hle (Label.isCorrupt_pub trL)
  unfold xorArgsN at hob
  split at hob
  · next x hx =>
    split at hob
    · next hs =>
      have hb := eq_node_of_view hx
      rw [hs] at hb
      rw [hb, spec.nodeLabel] at hc
      exact hc.2 grp hob
    · split at hob
      · simp [padCount] at hob
      · obtain ⟨e, he, hpe⟩ := exists_pad_of_odd hob
        simp only [List.mem_singleton] at he; subst he
        have h2 : e.label tr = AppPreds.padLabel grp := hpe.2
        rw [h2] at hc; exact hc
  · obtain ⟨e, he, hpe⟩ := exists_pad_of_odd hob
    simp only [List.mem_singleton] at he; subst he
    have h2 : e.label tr = AppPreds.padLabel grp := hpe.2
    rw [h2] at hc; exact hc

theorem pad_odd_corrupt {tr : ProofTrace} {b : Bytes} {grp : Bytes} (h : b.Publishable tr)
    (hob : padCount tr (·.label tr) grp (xorArgs b) % 2 = 1) :
    ∀ trL, tr.erase ≤ trL → (AppPreds.padLabel grp).IsCorrupt trL :=
  builtinPadSum.oddCorrupt h hob

/-- Cancelling equal neighbours keeps the parity of any count (D87). -/
theorem countP_xorCancel (p : Bytes → Bool) : ∀ l : List Bytes, (xorCancel l).countP p % 2 = l.countP p % 2
  | [] => rfl
  | a :: l => by
    have ih := countP_xorCancel p l
    have e : xorCancel (a :: l) = xorStep a (xorCancel l) := rfl
    rw [e]
    generalize xorCancel l = m at ih
    cases m with
    | nil =>
      have e2 : xorStep a [] = [a] := rfl
      rw [e2]
      simp only [List.countP_cons, List.countP_nil] at ih ⊢
      omega
    | cons b rest =>
      simp only [xorStep]
      split
      · next hab =>
        have hab : a = b := by simpa using hab
        subst hab
        simp only [List.countP_cons] at ih ⊢
        by_cases hp : p a = true
        · simp only [hp, ↓reduceIte] at ih ⊢; omega
        · simp only [hp, Bool.false_eq_true, ↓reduceIte] at ih ⊢; omega
      · simp only [List.countP_cons] at ih ⊢
        omega

/-- A sum of numbers is odd only if one of them is. -/
theorem exists_odd_of_sum_odd {α : Type _} (f : α → Nat) : ∀ l : List α, (l.map f).sum % 2 = 1 → ∃ a ∈ l, f a % 2 = 1
  | [], h => by simp at h
  | a :: l, h => by
    simp only [List.map_cons, List.sum_cons] at h
    by_cases ha : f a % 2 = 1
    · exact ⟨a, by simp, ha⟩
    · obtain ⟨b, hb, h'⟩ := exists_odd_of_sum_odd f l (by omega)
      exact ⟨b, List.mem_cons_of_mem _ hb, h'⟩

/-- **An exclusive or is publishable** when the flattened elements of its arguments have the invariant,
    those that are not pads are publishable, and every group with an odd number of pads among them has
    a corrupt label (D87): pairs cancel, so the elements that stay are among them, and each group keeps
    its parity. -/
theorem PadSumLaws.publishableOf {op z : String} (spec : PadSumLaws op z) {tr : ProofTrace} {args : List Bytes}
    (hinv0 : ∀ a ∈ args.flatMap (xorArgsN op z), a.Invariant tr)
    (hnp0 : ∀ a ∈ args.flatMap (xorArgsN op z), (∀ grp, ¬ padIn tr (·.label tr) grp a) → a.Publishable tr)
    (hodd0 : ∀ grp, padCount tr (·.label tr) grp (args.flatMap (xorArgsN op z)) % 2 = 1 →
      ∀ trL, tr.erase ≤ trL → (AppPreds.padLabel grp).IsCorrupt trL) :
    (mkXorN op z args).Publishable tr := by
  have hmem : ∀ a ∈ xorCancel ((args.flatMap (xorArgsN op z)).mergeSort (fun a b => compare a b != .gt)),
      a ∈ args.flatMap (xorArgsN op z) := by
    intro a ha
    have ha := mem_of_mem_xorCancel ha
    rwa [List.mem_mergeSort] at ha
  have hinv : ∀ a ∈ xorCancel ((args.flatMap (xorArgsN op z)).mergeSort (fun a b => compare a b != .gt)),
      a.Invariant tr := fun a ha => hinv0 a (hmem a ha)
  have hnp : ∀ a ∈ xorCancel ((args.flatMap (xorArgsN op z)).mergeSort (fun a b => compare a b != .gt)),
      (∀ grp, ¬ padIn tr (·.label tr) grp a) → a.Publishable tr := fun a ha => hnp0 a (hmem a ha)
  have hodd : ∀ grp, padCount tr (·.label tr) grp
      (xorCancel ((args.flatMap (xorArgsN op z)).mergeSort (fun a b => compare a b != .gt))) % 2 = 1 →
      ∀ trL, tr.erase ≤ trL → (AppPreds.padLabel grp).IsCorrupt trL := by
    intro grp hg
    unfold padCount at hg
    rw [countP_xorCancel, (List.mergeSort_perm _ _).countP_eq] at hg
    exact hodd0 grp hg
  unfold mkXorN
  generalize xorCancel ((args.flatMap (xorArgsN op z)).mergeSort (fun a b => compare a b != .gt)) = l at hinv hnp hodd ⊢
  match l, hinv, hnp, hodd with
  | [], _, _, _ => exact node_publishable (by simp) spec.unitPublic
  | [x], hinv, hnp, hodd =>
    by_cases hx : ∃ grp, padIn tr (·.label tr) grp x
    · obtain ⟨grp, hpx⟩ := hx
      have hc := hodd grp (by simp [padCount, hpx])
      have h2 : x.label tr = AppPreds.padLabel grp := hpx.2
      exact ⟨hinv x (by simp), by rw [h2]; exact fun trL hle _ => hc trL hle⟩
    · exact hnp x (by simp) (fun grp hp => hx ⟨grp, hp⟩)
  | x :: y :: t, hinv, hnp, hodd =>
    refine ⟨(spec.nodeInvariant _ _).2 hinv, fun trL hle _ => ?_⟩
    rw [spec.nodeLabel]
    exact ⟨fun e he hn => (hnp e he hn).2 trL hle (Label.isCorrupt_pub trL), fun grp hg => hodd grp hg trL hle⟩

theorem mkXor_publishable_of {tr : ProofTrace} {args : List Bytes}
    (hinv0 : ∀ a ∈ args.flatMap xorArgs, a.Invariant tr)
    (hnp0 : ∀ a ∈ args.flatMap xorArgs, (∀ grp, ¬ padIn tr (·.label tr) grp a) → a.Publishable tr)
    (hodd0 : ∀ grp, padCount tr (·.label tr) grp (args.flatMap xorArgs) % 2 = 1 →
      ∀ trL, tr.erase ≤ trL → (AppPreds.padLabel grp).IsCorrupt trL) :
    (mkXor args).Publishable tr :=
  builtinPadSum.publishableOf hinv0 hnp0 hodd0

/-- **An exclusive or of publishable values is publishable** (D87): its elements that are not pads are
    elements of the arguments, and a group with an odd number of pads in it has an odd number in one of
    the arguments. -/
theorem PadSumLaws.publishable {op z : String} (spec : PadSumLaws op z)
    {tr : ProofTrace} {args : List Bytes} (h : ∀ a ∈ args, a.Publishable tr) :
    (mkXorN op z args).Publishable tr := by
  refine spec.publishableOf (fun a ha => ?_) (fun a ha hn => ?_) (fun grp hg => ?_)
  · obtain ⟨b, hb, hab⟩ := List.mem_flatMap.1 ha
    exact spec.componentInvariant (h b hb).1 a hab
  · obtain ⟨b, hb, hab⟩ := List.mem_flatMap.1 ha
    exact spec.publicNonpad (h b hb) a hab hn
  · unfold padCount at hg
    rw [List.countP_flatMap] at hg
    obtain ⟨b, hb, hob⟩ := exists_odd_of_sum_odd _ _ hg
    exact spec.oddCorrupt (h b hb) hob

theorem mkXor_publishable {tr : ProofTrace} {args : List Bytes} (h : ∀ a ∈ args, a.Publishable tr) :
    (mkXor args).Publishable tr :=
  builtinPadSum.publishable h

/-- **Applying a function symbol to publishable values gives a publishable value**, for the
    builtins' equations, the multiset union, Diffie-Hellman and exclusive or. -/
theorem app_publishable {sig : Signature} (hb : KnownEqs sig)
    {tr : ProofTrace} (f : String) (args : List Bytes) (h : ∀ a ∈ args, a.Publishable tr)
    (hpriv : f ∈ reserved ∨ AppRoles.priv f = false := by
      first | exact Or.inl (by decide) | exact Or.inr rfl | decide)
    (hdrop : sig.dh = false ∨ DHDropAt tr := by exact Or.inl rfl)
    (hpt : AppPreds.ptPub = none ∨ BPDropAt tr := by exact Or.inl rfl) :
    (Tamarin.app sig f args).Publishable tr := by
  unfold Tamarin.app
  by_cases hu : (sig.multiset && decide (f = "union")) = true
  · simp only [hu, ↓reduceIte]; exact mkUnion_publishable h
  by_cases hd : (sig.dh && Signature.dhSyms.contains f) = true
  · simp only [hu, hd, Bool.false_eq_true, ↓reduceIte]
    have hf : f ∈ Signature.dhSyms := by simp only [Bool.and_eq_true, List.contains_iff_mem] at hd; exact hd.2
    have hdr : DHDropAt tr := hdrop.resolve_left (by simp only [Bool.and_eq_true] at hd; rw [hd.1]; decide)
    exact dhApp_publishable hdr f args hf h
  by_cases hbp : (sig.dh && sig.bp && Signature.bpSyms.contains f) = true
  · simp only [hu, hd, hbp, Bool.false_eq_true, ↓reduceIte]
    have hf : f ∈ Signature.bpSyms := by simp only [Bool.and_eq_true, List.contains_iff_mem] at hbp; exact hbp.2
    have hdr : DHDropAt tr := hdrop.resolve_left (by simp only [Bool.and_eq_true] at hbp; rw [hbp.1.1]; decide)
    exact bpApp_publishable hdr hpt f args hf h
  by_cases hx : (sig.xor && decide (f = "xor")) = true
  · simp only [hu, hd, hbp, hx, Bool.false_eq_true, ↓reduceIte]; exact mkXor_publishable h
  simp only [hu, hd, hbp, hx, Bool.false_eq_true, ↓reduceIte]
  cases hfs : sig.rules.findSome? (fun r => r.rewrite? f args) with
  | none => simp only [Signature.acSym?, hb.noAC, List.find?_nil]; exact node_publishable h hpriv
  | some b =>
    simp only
    obtain ⟨r, hr, hrw⟩ := List.exists_of_findSome?_eq_some hfs
    rcases hb.rules r hr with hbr | ⟨c, d, ρ, hu, hc, hcr, -, hok⟩ | ⟨d', ps', rfl, -⟩
    rotate_right
    · rw [rewrite_true hrw]; exact node_publishable (by simp)
    rotate_left
    · rcases Equation.userRoles_mem hu with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨P, M, Q, rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨F, S, rfl, rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · -- `d(c(m, k), pk(k)) = m`: `c(m, k)` has `m`'s label
        obtain ⟨m, k, rfl, hbm⟩ := rewrite_recSig hrw
        subst hbm
        obtain ⟨hi, hl⟩ := h (node c [b, k]) (by simp)
        rw [node_Invariant] at hi
        rcases hcr with hcr | ⟨rfl, -⟩
        · rw [node_label, labelRule_recSig hc hcr] at hl
          exact ⟨hi.1 _ (by simp), hl⟩
        · rw [node_label, labelRule_sign_rec hc] at hl
          exact ⟨hi.1 _ (by simp), hl⟩
      · -- `d(c(m, pk(k)), k) = m`
        replace hcr := hcr.resolve_right (by rintro ⟨-, h⟩; cases h)
        obtain ⟨m, k, rfl, hbm⟩ := rewrite_penc2 hrw
        subst hbm
        obtain ⟨hi, -⟩ := h (node c [b, node "pk" [k]]) (by simp)
        have hk := h k (by simp)
        rw [node_Invariant, shape_role hc hcr] at hi
        refine ⟨hi.1 _ (by simp), ?_⟩
        have h2 := hi.2
        simp only [roleShape, invExtra, pkKey?_node] at h2
        rcases h2.1.2 with ⟨hf, -⟩ | ⟨-, hp⟩
        · exact Label.canFlow_trans _ _ _ _ hf hk.2
        · exact hp
      · -- `d(c(m, r, pk(k)), k) = m`
        replace hcr := hcr.resolve_right (by rintro ⟨-, h⟩; cases h)
        obtain ⟨m, r, k, rfl, hbm⟩ := rewrite_penc3 hrw
        subst hbm
        obtain ⟨hi, -⟩ := h (node c [b, r, node "pk" [k]]) (by simp)
        have hk := h k (by simp)
        rw [node_Invariant, shape_role hc hcr] at hi
        refine ⟨hi.1 _ (by simp), ?_⟩
        have h2 := hi.2
        simp only [roleShape, invExtra, pkKey?_node] at h2
        rcases h2.1.2 with ⟨hf, -⟩ | ⟨-, hp⟩
        · exact Label.canFlow_trans _ _ _ _ hf hk.2
        · exact hp
      · -- `d(c(m)) = m`: `c(m)` has `m`'s label (met with the public label)
        replace hcr := hcr.resolve_right (by rintro ⟨-, h⟩; cases h)
        obtain ⟨m, rfl, hbm⟩ := rewrite_transp hrw
        subst hbm
        obtain ⟨hi, hl⟩ := h (node c [b]) (by simp)
        rw [node_Invariant] at hi
        refine ⟨hi.1 _ (by simp), ?_⟩
        rw [node_label, labelRule_transp hc hcr] at hl
        intro trL hle hp
        have := hl trL hle hp
        simp only [List.foldr_cons, List.foldr_nil, Label.isCorrupt_meet] at this
        exact this.1
      · -- `d(c(m, P(a, M(k))), Q(a, k)) = m`
        replace hcr := hcr.resolve_right (by rintro ⟨-, h⟩; cases h)
        obtain ⟨m, a, k, rfl, hbm⟩ := rewrite_ibe hrw
        subst hbm
        obtain ⟨hi, -⟩ := h (node c [b, node P [a, node M [k]]]) (by simp)
        have hk := h (node Q [a, k]) (by simp)
        rw [node_Invariant, shape_role hc hcr] at hi
        refine ⟨hi.1 _ (by simp), ?_⟩
        have h2 := hi.2
        simp only [roleShape, invExtra, ibeKey?_node] at h2
        rcases h2.2 with ⟨hf, -⟩ | ⟨-, hp⟩
        · exact Label.canFlow_trans _ _ _ _ hf hk.2
        · exact hp
      · -- `d(k, n, c(k, n, a, m)) = m`: as `sdec(senc(m, k), k) = m`
        replace hcr := hcr.resolve_right (by rintro ⟨-, h⟩; cases h)
        obtain ⟨k, n, a, m, rfl, hbm⟩ := rewrite_aead hrw
        subst hbm
        obtain ⟨hi, -⟩ := h (node c [k, n, a, b]) (by simp)
        have hk := h k (by simp)
        rw [node_Invariant, shape_role hc hcr] at hi
        refine ⟨hi.1 _ (by simp), ?_⟩
        have h2 := hi.2
        simp only [roleShape, invExtra] at h2
        rcases h2 with ⟨hf, -⟩ | ⟨⟨-, hp⟩, -⟩
        · exact Label.canFlow_trans _ _ _ _ hf hk.2
        · exact hp
      · -- `d(c(k, m, a), k) = m`: as `sdec(senc(m, k), k) = m`
        replace hcr := hcr.resolve_right (by rintro ⟨-, h⟩; cases h)
        obtain ⟨k, m, a, rfl, hbm⟩ := rewrite_aead3 hrw
        subst hbm
        obtain ⟨hi, -⟩ := h (node c [k, b, a]) (by simp)
        have hk := h k (by simp)
        rw [node_Invariant, shape_role hc hcr] at hi
        refine ⟨hi.1 _ (by simp), ?_⟩
        have h2 := hi.2
        simp only [roleShape, invExtra] at h2
        rcases h2 with ⟨hf, -⟩ | ⟨⟨-, hp⟩, -⟩
        · exact Label.canFlow_trans _ _ _ _ hf hk.2
        · exact hp
      · -- `d(c(x, y), x) = y` (D96): `y`'s label is equivalent to `x`'s
        replace hcr := hcr.resolve_right (by rintro ⟨-, h⟩; cases h)
        obtain ⟨x, y, rfl, hby⟩ := rewrite_xenc1 hrw
        subst hby
        obtain ⟨hi, -⟩ := h (node c [x, b]) (by simp)
        have hx := h x (by simp)
        rw [node_Invariant, shape_role hc hcr] at hi
        refine ⟨hi.1 _ (by simp), ?_⟩
        have h2 := hi.2
        simp only [roleShape, invExtra] at h2
        rcases h2 with ⟨-, hf, -⟩ | ⟨-, ⟨-, hp⟩⟩
        · exact Label.canFlow_trans _ _ _ _ hf hx.2
        · exact hp
      · -- `d(c(x, y), y) = x` (D96)
        replace hcr := hcr.resolve_right (by rintro ⟨-, h⟩; cases h)
        obtain ⟨x, y, rfl, hbx⟩ := rewrite_xenc2 hrw
        subst hbx
        obtain ⟨hi, -⟩ := h (node c [b, y]) (by simp)
        have hy := h y (by simp)
        rw [node_Invariant, shape_role hc hcr] at hi
        refine ⟨hi.1 _ (by simp), ?_⟩
        have h2 := hi.2
        simp only [roleShape, invExtra] at h2
        rcases h2 with ⟨hf, -, -⟩ | ⟨⟨-, hp⟩, -⟩
        · exact Label.canFlow_trans _ _ _ _ hf hy.2
        · exact hp
      · -- `d(c(x, y)) = x` (D96): `c(x, y)` is a generic node
        replace hcr := hcr.resolve_right (by rintro ⟨-, h⟩; cases h)
        obtain ⟨x, y, rfl, hbx⟩ := rewrite_proj1 hrw
        subst hbx
        have hd : c ∉ destructors := fun h => hcr (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ h)))
        have hpk : c ≠ "pk" := by rintro rfl; exact hcr (by simp [reserved])
        exact node_args_publishable (f := c) (args := [b, y]) hd (by rw [shape_role hc hcr]; rfl) hpk
          (h _ (by simp)) b (by simp)
      · -- `d(c(x, x)) = x` (D96)
        replace hcr := hcr.resolve_right (by rintro ⟨-, h⟩; cases h)
        obtain ⟨x, rfl, hbx⟩ := rewrite_proj2 hrw
        subst hbx
        have hd : c ∉ destructors := fun h => hcr (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ h)))
        have hpk : c ≠ "pk" := by rintro rfl; exact hcr (by simp [reserved])
        exact node_args_publishable (f := c) (args := [b, b]) hd (by rw [shape_role hc hcr]; rfl) hpk
          (h _ (by simp)) b (by simp)
      · -- `d(c(m, y)) = m` (D97): `c(m, y)` has the meet of `m`'s and `y`'s labels
        replace hcr := hcr.resolve_right (by rintro ⟨-, h⟩; cases h)
        obtain ⟨m, y, rfl, hbm⟩ := rewrite_transp2 hrw
        subst hbm
        obtain ⟨hi, hl⟩ := h (node c [b, y]) (by simp)
        rw [node_Invariant] at hi
        refine ⟨hi.1 _ (by simp), ?_⟩
        rw [node_label, labelRule_transp hc hcr] at hl
        intro trL hle hp
        have := hl trL hle hp
        simp only [List.foldr_cons, List.foldr_nil, Label.isCorrupt_meet] at this
        exact this.1
      · -- `d(c(m, y), y) = m` (D97): as `d(c(m, y)) = m`
        replace hcr := hcr.resolve_right (by rintro ⟨-, h⟩; cases h)
        obtain ⟨m, y, rfl, hbm⟩ := rewrite_transp2k hrw
        subst hbm
        obtain ⟨hi, hl⟩ := h (node c [b, y]) (by simp)
        rw [node_Invariant] at hi
        refine ⟨hi.1 _ (by simp), ?_⟩
        rw [node_label, labelRule_transp hc hcr] at hl
        intro trL hle hp
        have := hl trL hle hp
        simp only [List.foldr_cons, List.foldr_nil, Label.isCorrupt_meet] at this
        exact this.1
      · -- `c(F(m), S(m)) = m` (D95): `F` has the generic shape, so `F(m)` has `m`'s label (met with
        -- the public label)
        simp only [Role.Ok] at hok
        obtain ⟨hFr, -, hFrole, -, hFp, -⟩ := hok
        obtain ⟨m, rfl, hbm⟩ := rewrite_eta hrw
        subst hbm
        obtain ⟨hi, hl⟩ := h (node F [b]) (by simp)
        rw [node_Invariant] at hi
        refine ⟨hi.1 _ (by simp), ?_⟩
        rw [node_label, labelRule_generic hFr hFrole hFp] at hl
        intro trL hle hp
        have := hl trL hle hp
        simp only [List.foldr_cons, List.foldr_nil, Label.isCorrupt_meet] at this
        exact this.1
      · -- `d(k, n, a, c(k, n, a, m)) = m`: as `sdec(senc(m, k), k) = m` (D89)
        replace hcr := hcr.resolve_right (by rintro ⟨-, h⟩; cases h)
        obtain ⟨k, n, a, m, rfl, hbm⟩ := rewrite_aead4 hrw
        subst hbm
        obtain ⟨hi, -⟩ := h (node c [k, n, a, b]) (by simp)
        have hk := h k (by simp)
        rw [node_Invariant, shape_role hc hcr] at hi
        refine ⟨hi.1 _ (by simp), ?_⟩
        have h2 := hi.2
        simp only [roleShape, invExtra] at h2
        rcases h2.2 with ⟨hf, -⟩ | ⟨⟨-, hp⟩, -⟩
        · exact Label.canFlow_trans _ _ _ _ hf hk.2
        · exact hp
      all_goals
        -- `p(c(k, n, a, m)) = n` and `p'(c(k, n, a, m)) = a`: public by `c`'s invariant (D89)
        replace hcr := hcr.resolve_right (by rintro ⟨-, h⟩; cases h)
        obtain ⟨k, n, a, m, rfl, hbm⟩ := rewrite_proj4 hrw (by decide)
        obtain ⟨hi, -⟩ := h (node c [k, n, a, m]) (by simp)
        rw [node_Invariant, shape_role hc hcr] at hi
        have h2 := hi.2
        simp only [roleShape, invExtra] at h2
        rcases hbm with rfl | rfl
        · exact h2.1 _ (by simp)
        · exact h2.1 _ (by simp)
    rcases mem_builtinRules hbr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · obtain ⟨x, y, rfl, hb'⟩ := rewrite_proj (.inl rfl) hrw
      have hp := node_args_publishable (f := "pair") (args := [x, y]) (by decide) rfl (by decide)
        (h _ (by simp))
      rcases hb' with rfl | rfl <;> exact hp _ (by simp)
    · obtain ⟨x, y, rfl, hb'⟩ := rewrite_proj (.inr rfl) hrw
      have hp := node_args_publishable (f := "pair") (args := [x, y]) (by decide) rfl (by decide)
        (h _ (by simp))
      rcases hb' with rfl | rfl <;> exact hp _ (by simp)
    · -- `sdec(senc(m, k), k) = m`
      obtain ⟨m, k, rfl, hbm⟩ := rewrite_sdec hrw
      subst hbm
      obtain ⟨hi, -⟩ := h (node "senc" [b, k]) (by simp)
      have hk := h k (by simp)
      rw [node_Invariant, shape_senc_eq] at hi
      refine ⟨hi.1 _ (by simp), ?_⟩
      rcases hi.2 with ⟨hf, -⟩ | ⟨⟨-, hp⟩, -⟩
      · exact Label.canFlow_trans _ _ _ _ hf hk.2
      · exact hp
    · -- `adec(aenc(m, pk(k)), k) = m`
      obtain ⟨m, k, rfl, hbm⟩ := rewrite_adec hrw
      subst hbm
      obtain ⟨hi, -⟩ := h (node "aenc" [b, node "pk" [k]]) (by simp)
      have hk := h k (by simp)
      rw [node_Invariant, shape_aenc_eq] at hi
      refine ⟨hi.1 _ (by simp), ?_⟩
      have h2 := hi.2
      simp only [invExtra, pkKey?_node] at h2
      rcases h2.1.2 with ⟨hf, -⟩ | ⟨-, hp⟩
      · exact Label.canFlow_trans _ _ _ _ hf hk.2
      · exact hp
    · rw [rewrite_true hrw]; exact node_publishable (by simp)
    · rw [rewrite_true hrw]; exact node_publishable (by simp)
    · -- `getMessage(revealSign(m, k)) = m`
      obtain ⟨m, k, rfl, hbm⟩ := rewrite_getMessage hrw
      subst hbm
      obtain ⟨hi, hl⟩ := h (node "revealSign" [b, k]) (by simp)
      rw [node_Invariant] at hi
      rw [node_label] at hl
      exact ⟨hi.1 _ (by simp), hl⟩

/-- The arguments of a publishable `union` application are publishable. -/
theorem union_args_publishable {sig : Signature} (hms : sig.multiset = true) {tr : ProofTrace}
    {args : List Bytes} (h : (Tamarin.app sig "union" args).Publishable tr) : ∀ a ∈ args, a.Publishable tr := by
  unfold Tamarin.app at h
  simp only [hms, Bool.true_and, decide_true, ↓reduceIte] at h
  exact mkUnion_args_publishable h

/-- The protocol's public powers are closed under dropping known atoms, on traces with the
    invariant (design document §16, D69). -/
class DHDrop [Trace.Invariant.Def] : Prop where
  pf : ∀ tr : ProofTrace, tr.Invariant → DHDropAt tr

/-- The protocol's public scalars of points are closed (D153), on traces with the invariant; by
    default (`ptPub = none`, `#tamarin_proof_attacker`), trivially. -/
class BPDrop [Trace.Invariant.Def] : Prop where
  pf : ∀ tr : ProofTrace, tr.Invariant → AppPreds.ptPub = none ∨ BPDropAt tr

/-- **The attacker's applications keep publishability** (DyLean's attacker-knowledge theorem, for
    the generic nodes), for a signature without user multisets, given that applying a public symbol
    to publishable values gives a publishable value (`happ`): applying a public symbol, and taking
    an element of a multiset union (`d_union`). The theorems for the classes of equations
    (`App.attackerPublishable` here, `…_extra` in `BlindSig.lean`, `…_deep` and `…_obl` in
    `DeepEqs.lean`, `…_dest` in `RenamedDest.lean`) differ in `happ` only. -/
theorem App.attackerPublishable_of_app [Trace.Invariant.Def] {sig : Signature}
    (happ : ∀ tr : ProofTrace, tr.Invariant → ∀ (f : String) (args : List Bytes),
      sig.isPublic f args.length = true → (∀ a ∈ args, a.Publishable tr) → (Tamarin.app sig f args).Publishable tr)
    (hac : sig.ac = []) :
    Bytes.publishable_of_attackerKnows.Part (App.attackerKnows sig) where
  pf := by
    intro b tr hinv hp
    rcases hp with ⟨f, args, hpub, rfl, hargs⟩ | ⟨-, m, args, hm, hv, hmem⟩ | ⟨s, hs, -⟩
    · exact happ tr hinv f args (Signature.isPublic_of_canApply hpub) hargs
    · have he := eq_node_of_view hv
      rw [he] at hm
      exact node_args_publishable (f := "union") (args := args) (by decide) (shape_union _) (by decide) hm b hmem
    · rw [hac] at hs; cases hs

/-- **The attacker's applications keep publishability** (DyLean's attacker-knowledge
    theorem, for the generic nodes), for the builtins' equations: applying a public symbol,
    and taking an element of a multiset union (`d_union`). -/
theorem App.attackerPublishable [Trace.Invariant.Def] [DHDrop] [BPDrop] {sig : Signature} (hb : KnownEqs sig) :
    Bytes.publishable_of_attackerKnows.Part (App.attackerKnows sig) :=
  App.attackerPublishable_of_app (fun tr hinv f args hpub hargs =>
    app_publishable hb f args hargs (.inr (hb.priv_of_public hpub)) (.inr (DHDrop.pf tr hinv)) (BPDrop.pf tr hinv))
    hb.noAC

end Attacker

/-! ## Values of the builtins, for protocol proofs -/

section Values

variable [AppRoles]
variable [Bytes.Def] [Bytes.Has AppF] [Bytes.Has Literal.BytesPart.Functor] [Bytes.Has Random.BytesPart.Functor]

theorem rewrite_head {g f : String} {ps : List EquationTerm} {rhs : EquationTerm} {args : List Bytes} {b : Bytes}
    (h : Equation.rewrite? ⟨.app g ps, rhs⟩ f args = some b) : g = f := by
  simp only [Equation.rewrite?] at h
  split at h
  · assumption
  · cases h

/-- `adec(c, k)` decrypts `aenc(m, pk(k))`, or stays a node. -/
theorem app_adec {sig : Signature} (hb : KnownEqs sig) (hms : (sig.multiset && "adec" == "union") = false) (c k : Bytes) :
    (∃ m, c = node "aenc" [m, node "pk" [k]] ∧ app sig "adec" [c, k] = m) ∨
      app sig "adec" [c, k] = node "adec" [c, k] := by
  unfold Tamarin.app
  simp only [not_union hms, dh_off (sig := sig) (f := "adec") (by decide), xor_off (sig := sig) (f := "adec") (by decide), bp_off (sig := sig) (f := "adec") (by decide), Bool.false_eq_true, ↓reduceIte]
  cases hfs : sig.rules.findSome? (fun r => r.rewrite? "adec" [c, k]) with
  | none => exact .inr (by simp [hb.noAC])
  | some b =>
    left
    obtain ⟨r, hr, hrw⟩ := List.exists_of_findSome?_eq_some hfs
    rcases hb.rules r hr with hbr | ⟨c', d', ρ, hu, -, -, hdr, -⟩ | ⟨d'', ps', rfl, hdr'⟩
    rotate_left
    · exact (user_rule_root hu hrw hdr (by decide)).elim
    · exact (test_rule_root hrw hdr' (by decide)).elim
    rcases mem_builtinRules hbr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first
      | (have := rewrite_head hrw; simp at this; done)
      | (obtain ⟨m, k', he, hbm⟩ := rewrite_adec hrw
         simp only [List.cons.injEq, and_true] at he
         obtain ⟨rfl, rfl⟩ := he
         exact ⟨m, rfl, hbm⟩)

/-- `snd(d)` projects a pair, or stays a node. -/
theorem app_snd {sig : Signature} (hb : KnownEqs sig) (hms : (sig.multiset && "snd" == "union") = false) (d : Bytes) :
    (∃ x y, d = node "pair" [x, y] ∧ (app sig "snd" [d] = x ∨ app sig "snd" [d] = y)) ∨
      app sig "snd" [d] = node "snd" [d] := by
  unfold Tamarin.app
  simp only [not_union hms, dh_off (sig := sig) (f := "snd") (by decide), xor_off (sig := sig) (f := "snd") (by decide), bp_off (sig := sig) (f := "snd") (by decide), Bool.false_eq_true, ↓reduceIte]
  cases hfs : sig.rules.findSome? (fun r => r.rewrite? "snd" [d]) with
  | none => exact .inr (by simp [hb.noAC])
  | some b =>
    left
    obtain ⟨r, hr, hrw⟩ := List.exists_of_findSome?_eq_some hfs
    rcases hb.rules r hr with hbr | ⟨c', d', ρ, hu, -, -, hdr, -⟩ | ⟨d'', ps', rfl, hdr'⟩
    rotate_left
    · exact (user_rule_root hu hrw hdr (by decide)).elim
    · exact (test_rule_root hrw hdr' (by decide)).elim
    rcases mem_builtinRules hbr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first
      | (have := rewrite_head hrw; simp at this; done)
      | (obtain ⟨x, y, he, hb'⟩ := rewrite_proj (.inr rfl) hrw
         simp only [List.cons.injEq, and_true] at he
         exact ⟨x, y, he, hb'⟩)

/-- A projection rewriting a pair gives the component it names. -/
theorem rewrite_proj_pair {g f : String} {i : Nat} {x y b : Bytes}
    (h : Equation.rewrite? ⟨.app g [.app "pair" [.var 0, .var 1]], .var i⟩ f [node "pair" [x, y]] = some b) :
    (i = 0 → b = x) ∧ (i = 1 → b = y) := by
  simp only [Equation.rewrite?] at h
  split at h
  · obtain ⟨s, hs, rfl⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨s1, h1, h2⟩ := matchEquationTerms_cons hs
    obtain rfl := matchEquationTerms_nil h2
    obtain ⟨x', y', he, rfl⟩ := match_two h1
    obtain ⟨-, he⟩ := node_inj he
    simp only [List.cons.injEq, and_true] at he
    obtain ⟨rfl, rfl⟩ := he
    exact ⟨fun hi => by subst hi; simp [instEquationTerm, List.lookup], fun hi => by subst hi; simp [instEquationTerm, List.lookup]⟩
  · simp at h

/-- `fst(<x, y>)` is `x`, or stays a node (a signature without pairs' equations). -/
theorem app_fst_pair {sig : Signature} (hb : KnownEqs sig) (hms : (sig.multiset && "fst" == "union") = false)
    (x y : Bytes) :
    app sig "fst" [node "pair" [x, y]] = x ∨ app sig "fst" [node "pair" [x, y]] = node "fst" [node "pair" [x, y]] := by
  unfold Tamarin.app
  simp only [not_union hms, dh_off (sig := sig) (f := "fst") (by decide), xor_off (sig := sig) (f := "fst") (by decide), bp_off (sig := sig) (f := "fst") (by decide), Bool.false_eq_true, ↓reduceIte]
  cases hfs : sig.rules.findSome? (fun r => r.rewrite? "fst" [node "pair" [x, y]]) with
  | none => exact .inr (by simp [hb.noAC])
  | some b =>
    left
    obtain ⟨r, hr, hrw⟩ := List.exists_of_findSome?_eq_some hfs
    rcases hb.rules r hr with hbr | ⟨c', d', ρ, hu, -, -, hdr, -⟩ | ⟨d'', ps', rfl, hdr'⟩
    rotate_left
    · exact (user_rule_root hu hrw hdr (by decide)).elim
    · exact (test_rule_root hrw hdr' (by decide)).elim
    rcases mem_builtinRules hbr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first
      | (have := rewrite_head hrw; simp at this; done)
      | exact (rewrite_proj_pair hrw).1 rfl

/-- `snd(<x, y>)` is `y`, or stays a node (a signature without pairs' equations). -/
theorem app_snd_pair {sig : Signature} (hb : KnownEqs sig) (hms : (sig.multiset && "snd" == "union") = false)
    (x y : Bytes) :
    app sig "snd" [node "pair" [x, y]] = y ∨ app sig "snd" [node "pair" [x, y]] = node "snd" [node "pair" [x, y]] := by
  unfold Tamarin.app
  simp only [not_union hms, dh_off (sig := sig) (f := "snd") (by decide), xor_off (sig := sig) (f := "snd") (by decide), bp_off (sig := sig) (f := "snd") (by decide), Bool.false_eq_true, ↓reduceIte]
  cases hfs : sig.rules.findSome? (fun r => r.rewrite? "snd" [node "pair" [x, y]]) with
  | none => exact .inr (by simp [hb.noAC])
  | some b =>
    left
    obtain ⟨r, hr, hrw⟩ := List.exists_of_findSome?_eq_some hfs
    rcases hb.rules r hr with hbr | ⟨c', d', ρ, hu, -, -, hdr, -⟩ | ⟨d'', ps', rfl, hdr'⟩
    rotate_left
    · exact (user_rule_root hu hrw hdr (by decide)).elim
    · exact (test_rule_root hrw hdr' (by decide)).elim
    rcases mem_builtinRules hbr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first
      | (have := rewrite_head hrw; simp at this; done)
      | exact (rewrite_proj_pair hrw).2 rfl

/-- `verify(sign(m, k), m, pk(k)) = true`: the arguments of a rewriting `verify`. -/
theorem rewrite_verify {f : String} {args : List Bytes} {b : Bytes}
    (h : Equation.rewrite? ⟨.app "verify" [.app "sign" [.var 0, .var 1], .var 0, .app "pk" [.var 1]],
      .app "true" []⟩ f args = some b) :
    ∃ m k, args = [node "sign" [m, k], m, node "pk" [k]] := by
  simp only [Equation.rewrite?] at h
  split at h
  · obtain ⟨s, hs, -⟩ := Option.map_eq_some_iff.1 h
    have hl := matchEquationTerms_length hs
    match args, hl, hs with
    | [sg, msg, p], _, hs =>
      obtain ⟨s1, h1, h2⟩ := matchEquationTerms_cons hs
      obtain ⟨s2, h3, h4⟩ := matchEquationTerms_cons h2
      obtain ⟨s3, h5, h6⟩ := matchEquationTerms_cons h4
      obtain rfl := matchEquationTerms_nil h6
      obtain ⟨m, k, rfl, rfl⟩ := match_two h1
      rcases matchEquationTerm_var h3 with ⟨hl3, rfl⟩ | ⟨hl3, -⟩
      · simp [List.lookup] at hl3
        subst hl3
        obtain ⟨ys, rfl, hys⟩ := matchEquationTerm_app h5
        have hl2 := matchEquationTerms_length hys
        match ys, hl2, hys with
        | [k'], _, hys =>
          obtain ⟨t3, g5, g6⟩ := matchEquationTerms_cons hys
          obtain rfl := matchEquationTerms_nil g6
          rcases matchEquationTerm_var g5 with ⟨hl5, -⟩ | ⟨hl5, -⟩
          · simp [List.lookup] at hl5; subst hl5; exact ⟨m, k, rfl⟩
          · simp [List.lookup] at hl5
      · simp [List.lookup] at hl3
  · simp at h

/-- `verify(s, m, p)` gives `true` for `s = sign(m, k)` and `p = pk(k)`, or stays a node. -/
theorem app_verify {sig : Signature} (hb : KnownEqs sig) (hms : (sig.multiset && "verify" == "union") = false) (s m p : Bytes) :
    (∃ k, s = node "sign" [m, k] ∧ p = node "pk" [k] ∧ app sig "verify" [s, m, p] = node "true" []) ∨
      app sig "verify" [s, m, p] = node "verify" [s, m, p] := by
  unfold Tamarin.app
  simp only [not_union hms, dh_off (sig := sig) (f := "verify") (by decide), xor_off (sig := sig) (f := "verify") (by decide), bp_off (sig := sig) (f := "verify") (by decide), Bool.false_eq_true, ↓reduceIte]
  cases hfs : sig.rules.findSome? (fun r => r.rewrite? "verify" [s, m, p]) with
  | none => exact .inr (by simp [hb.noAC])
  | some b =>
    left
    obtain ⟨r, hr, hrw⟩ := List.exists_of_findSome?_eq_some hfs
    rcases hb.rules r hr with hbr | ⟨c', d', ρ, hu, -, -, hdr, -⟩ | ⟨d'', ps', rfl, hdr'⟩
    rotate_left
    · exact (user_rule_root hu hrw hdr (by decide)).elim
    · exact (test_rule_root hrw hdr' (by decide)).elim
    rcases mem_builtinRules hbr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first
      | (have := rewrite_head hrw; simp at this; done)
      | (obtain ⟨m', k, he⟩ := rewrite_verify hrw
         simp only [List.cons.injEq, and_true] at he
         obtain ⟨hs, hm, hp⟩ := he
         subst hm
         exact ⟨k, hs, hp, rewrite_true hrw⟩)

/-- The signing equation is in the builtin `signing`. -/
theorem verifyRule_mem_signing :
    (⟨.app "verify" [.app "sign" [.var 0, .var 1], .var 0, .app "pk" [.var 1]], .app "true" []⟩ : Equation) ∈
      Signature.signing.rules := List.mem_singleton.2 rfl

/-- `verify(sign(m, k), m, pk(k)) = true` in a signature with the signing equation. -/
theorem app_verify_sign {sig : Signature} (hb : KnownEqs sig) (hms : (sig.multiset && "verify" == "union") = false)
    (hr : (⟨.app "verify" [.app "sign" [.var 0, .var 1], .var 0, .app "pk" [.var 1]], .app "true" []⟩ : Equation) ∈
      sig.rules)
    (m k : Bytes) : app sig "verify" [node "sign" [m, k], m, node "pk" [k]] = node "true" [] := by
  unfold Tamarin.app
  simp only [not_union hms, dh_off (sig := sig) (f := "verify") (by decide), xor_off (sig := sig) (f := "verify") (by decide), bp_off (sig := sig) (f := "verify") (by decide), Bool.false_eq_true, ↓reduceIte]
  cases hfs : sig.rules.findSome? (fun r => r.rewrite? "verify" [node "sign" [m, k], m, node "pk" [k]]) with
  | none =>
    exfalso
    have := List.findSome?_eq_none_iff.1 hfs _ hr
    simp [Equation.rewrite?, matchEquationTerms, matchEquationTerm, view_node, List.lookup] at this
  | some b =>
    obtain ⟨r, hr', hrw⟩ := List.exists_of_findSome?_eq_some hfs
    rcases hb.rules r hr' with hbr | ⟨c', d', ρ, hu, -, -, hdr, -⟩ | ⟨d'', ps', rfl, hdr'⟩
    rotate_left
    · exact (user_rule_root hu hrw hdr (by decide)).elim
    · exact (test_rule_root hrw hdr' (by decide)).elim
    rcases mem_builtinRules hbr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first
      | (have := rewrite_head hrw; simp at this; done)
      | exact rewrite_true hrw
variable [ExecTrace.Def] [ProofTrace.Def] [AppPreds]
variable [Bytes.Invariants.Def] [Bytes.Invariants.Has App.invariants]
variable [Bytes.Invariants.Has Literal.BytesPart.invariants]

/-- A public key is publishable (if public keys are public, the default; D88). -/
theorem pk_publishable {l : Bytes} {tr : ProofTrace} (h : l.Invariant tr)
    (hpk : AppPreds.pkLabel = none := by rfl) : (node "pk" [l]).Publishable tr := by
  refine ⟨(node_Invariant "pk" [l] tr).2 ⟨by simpa using h, trivial⟩, ?_⟩
  rw [node_label]
  unfold labelRule
  simp only [show "pk" ∉ destructors from by decide, false_and, false_or, ↓reduceIte, pkRule, hpk]
  exact Label.canFlow_refl _ _

/-- The label of a public key whose label the protocol chose (D88): the chosen label joined with
    the key's. -/
theorem node_label_pk {L : Bytes → Label} (hpk : AppPreds.pkLabel = some L) (k : Bytes) (tr : ProofTrace) :
    (node "pk" [k]).label tr = (L k).join (k.label tr) := by
  rw [node_label]
  unfold labelRule
  simp only [show "pk" ∉ destructors from by decide, false_and, false_or, ↓reduceIte, pkRule, hpk]

/-- A publishable public key whose label the protocol chose (D88): its chosen label or its key is
    corrupt. -/
theorem pk_corrupt {L : Bytes → Label} (hpk : AppPreds.pkLabel = some L) {k : Bytes} {tr : ProofTrace}
    (h : (node "pk" [k]).Publishable tr) : (L k).IsCorrupt tr.erase ∨ (k.label tr).IsCorrupt tr.erase := by
  have := h.2 tr.erase (Trace.le_refl _) (Label.isCorrupt_pub _)
  rwa [node_label_pk hpk, Label.isCorrupt_join] at this

/-- **A signature is publishable** if the signature predicate of the key's usage holds, or
    the key is publishable. -/
theorem sign_publishable {tr : ProofTrace} {m sk : Bytes} (hm : m.Invariant tr) (hk : sk.Invariant tr)
    (hp : AppPreds.signPredK sk (sk.usage tr) m tr ∨ sk.Publishable tr)
    (hs : AppRoles.role "sign" ≠ some .recSig := by decide) : (node "sign" [m, sk]).Publishable tr :=
  ⟨(node_Invariant _ _ _).2 ⟨by simp [hm, hk], by rw [shape_sign_eq m sk hs]; exact hp⟩,
    by rw [node_label]; unfold labelRule; rw [if_neg (by decide), shape_sign_eq m sk hs]; exact Label.canFlow_refl _ _⟩

/-- **An encryption under a public key is publishable** if it is honest (`encOk`) or its
    message is publishable, and the signature predicate of the public key holds or the public key
    is publishable (D88). -/
theorem aenc_publishable_sig {tr : ProofTrace} {m k : Bytes} (hm : m.Invariant tr) (hk : k.Invariant tr)
    (hwf : k.WellFormed tr) (h : encOk tr m k ∨ m.Publishable tr)
    (hs : AppPreds.signPredK (node "pk" [k]) ((node "pk" [k]).usage tr) m tr ∨ (node "pk" [k]).Publishable tr) :
    (node "aenc" [m, node "pk" [k]]).Publishable tr := by
  have hpk : (node "pk" [k]).Invariant tr := (node_Invariant _ _ _).2 ⟨by simpa using hk, trivial⟩
  refine ⟨(node_Invariant _ _ _).2 ⟨by simp [hm, hpk], ?_⟩, by rw [node_label]; exact Label.canFlow_refl _ _⟩
  rw [shape_aenc_eq]
  simp only [invExtra, pkKey?_node]
  exact ⟨⟨hwf, h⟩, hs⟩

/-- **An encryption under a public key is publishable** if it is honest (`encOk`) or its
    message is publishable (with public keys public, the default; otherwise `aenc_publishable_sig`
    also asks the signature predicate of the public key or a publishable public key, D88). -/
theorem aenc_publishable {tr : ProofTrace} {m k : Bytes} (hm : m.Invariant tr) (hk : k.Invariant tr)
    (hwf : k.WellFormed tr) (h : encOk tr m k ∨ m.Publishable tr) (hpkl : AppPreds.pkLabel = none := by rfl) :
    (node "aenc" [m, node "pk" [k]]).Publishable tr :=
  aenc_publishable_sig hm hk hwf h (.inr (pk_publishable hk hpkl))

/-- **An encryption of a publishable message under any key is publishable** if the
    signature predicate of the key's usage holds or the key is publishable (an encryption
    under a private key, used as a signature). -/
theorem aenc_sig_publishable [Bytes.Invariants.Lawful] {tr : ProofTrace} {m p : Bytes} (hm : m.Publishable tr) (hp : p.Invariant tr)
    (h : AppPreds.signPredK p (p.usage tr) m tr ∨ p.Publishable tr) : (node "aenc" [m, p]).Publishable tr := by
  refine ⟨(node_Invariant _ _ _).2 ⟨by simp [hm.1, hp], ?_⟩, by rw [node_label]; exact Label.canFlow_refl _ _⟩
  rw [shape_aenc_eq]
  refine ⟨?_, h⟩
  cases hk : pkKey? p with
  | some k =>
    have hpi := hp
    rw [pkKey?_some hk, node_Invariant] at hpi
    exact ⟨Bytes.wellFormed_of_invariant k tr (hpi.1 k (by simp)), .inr hm⟩
  | none => exact hm

/-- **A publishable encryption under a public key** is honest, or its message is publishable;
    its message satisfies its invariant. -/
theorem aenc_inv {tr : ProofTrace} {m k : Bytes} (h : (node "aenc" [m, node "pk" [k]]).Publishable tr) :
    m.Invariant tr ∧ (encOk tr m k ∨ m.Publishable tr) := by
  have hi := h.1
  rw [node_Invariant, shape_aenc_eq] at hi
  simp only [invExtra, pkKey?_node] at hi
  exact ⟨hi.1 m (by simp), hi.2.1.2⟩

/-- A publishable value's label flows to every label. -/
theorem publishable_canFlow {tr : ProofTrace} {a : Bytes} (h : a.Publishable tr) (L : Label) :
    (a.label tr).CanFlow L tr.erase :=
  Label.canFlow_trans _ _ _ _ h.2 (Label.pub_canFlow L _)

/-- **A publishable encryption** was made under the signature predicate of its key's usage,
    or with a publishable key. -/
theorem aenc_sig_inv {tr : ProofTrace} {m p : Bytes} (h : (node "aenc" [m, p]).Publishable tr) :
    AppPreds.signPredK p (p.usage tr) m tr ∨ p.Publishable tr := by
  have hi := h.1
  rw [node_Invariant, shape_aenc_eq] at hi
  exact hi.2.2

/-- **A symmetric encryption is publishable** if it is honest (`encOk`), or its message and
    key are publishable. -/
theorem senc_publishable {tr : ProofTrace} {m k : Bytes} (hm : m.Invariant tr) (hk : k.Invariant tr)
    (h : encOk tr m k ∨ (m.Publishable tr ∧ k.Publishable tr))
    (hs : AppPreds.sencMeet m k = false := by rfl) (hr : AppPreds.sencRelease = none := by rfl) :
    (node "senc" [m, k]).Publishable tr :=
  ⟨(node_Invariant _ _ _).2 ⟨by simp [hm, hk], by rw [shape_senc_eq]; exact h⟩, by
    rw [node_label, labelRule_senc _ _ _ _ hr, hs]; exact Label.canFlow_refl _ _⟩

/-- **A publishable symmetric encryption** is honest, or its message and key are
    publishable. -/
theorem senc_inv {tr : ProofTrace} {m k : Bytes} (h : (node "senc" [m, k]).Publishable tr) :
    m.Invariant tr ∧ (encOk tr m k ∨ (m.Publishable tr ∧ k.Publishable tr)) := by
  have hi := h.1
  rw [node_Invariant, shape_senc_eq] at hi
  exact ⟨hi.1 m (by simp), hi.2⟩

/-- **A publishable signature** was made under the signature predicate, or with a
    publishable key. -/
theorem sign_inv {tr : ProofTrace} {m sk : Bytes} (h : (node "sign" [m, sk]).Publishable tr)
    (hs : AppRoles.role "sign" ≠ some .recSig := by decide) :
    AppPreds.signPredK sk (sk.usage tr) m tr ∨ sk.Publishable tr := by
  have hi := h.1
  rw [node_Invariant, shape_sign_eq m sk hs] at hi
  exact hi.2

/-- The shape of a symbol that is not a builtin's: by its role, or private, or generic. -/
theorem shape_of_not_reserved {f : String} (hr : f ∉ reserved) (args : List Bytes) :
    shape f args = (match AppRoles.role f with
      | some ρ => roleShape f (some ρ) args
      | none => if AppRoles.priv f then .priv f args else .other) := by
  unfold shape
  split <;> simp_all [reserved, destructors, Signature.dhSyms]

/-- A private symbol without a role has the protocol's label. -/
theorem node_label_priv {f : String} {args : List Bytes} (hr : f ∉ reserved) (hrole : AppRoles.role f = none)
    (hp : AppRoles.priv f = true) (tr : ProofTrace) : (node f args).label tr = AppPreds.privLabel f args := by
  rw [node_label]
  have hd : ¬ (f ∈ destructors ∨ f = "pk") := by
    rintro (h | rfl)
    · exact hr (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ h)))
    · exact hr (by simp [reserved])
  unfold labelRule
  rw [if_neg hd, shape_of_not_reserved hr, hrole]
  simp only [hp, ↓reduceIte]

theorem node_Invariant_priv {f : String} {args : List Bytes} (hr : f ∉ reserved) (hrole : AppRoles.role f = none)
    (hp : AppRoles.priv f = true) {tr : ProofTrace} (h : ∀ a ∈ args, a.Invariant tr) : (node f args).Invariant tr := by
  refine (node_Invariant f args tr).2 ⟨h, ?_⟩
  rw [shape_of_not_reserved hr, hrole]
  simp only [hp, ↓reduceIte]
  trivial

/-- A MAC is public; its invariant asks the MAC predicate of its key, or a publishable key. -/
theorem mac_publishable {c : String} (hc : AppRoles.role c = some .mac) (hcr : c ∉ reserved)
    {tr : ProofTrace} {k m : Bytes} (hk : k.Invariant tr) (hm : m.Invariant tr)
    (hp : AppPreds.macPred k m tr ∨ k.Publishable tr) : (node c [k, m]).Publishable tr := by
  have hd : ¬ (c ∈ destructors ∨ c = "pk") := by
    rintro (h | rfl)
    · exact hcr (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ h)))
    · exact hcr (by simp [reserved])
  refine ⟨(node_Invariant _ _ _).2 ⟨by simp [hk, hm], by rw [shape_role hc hcr]; exact hp⟩, ?_⟩
  rw [node_label]
  unfold labelRule
  rw [if_neg hd, shape_role hc hcr]
  exact Label.canFlow_refl _ _

/-- A received MAC: the MAC predicate of its key, or a publishable key. -/
theorem mac_inv {c : String} (hc : AppRoles.role c = some .mac) (hcr : c ∉ reserved)
    {tr : ProofTrace} {k m : Bytes} (h : (node c [k, m]).Publishable tr) :
    AppPreds.macPred k m tr ∨ k.Publishable tr := by
  have hi := h.1
  rw [node_Invariant, shape_role hc hcr] at hi
  exact hi.2

/-- A one-way user constructor (the role `hash`, design document §16, D86) of a value with the
    invariant is publishable when `x` is a commitment and `uhashPred c x` holds (as
    `hash_publishable`). -/
theorem uhash_publishable {c : String} (hc : AppRoles.role c = some .hash) (hcr : c ∉ reserved)
    {tr : ProofTrace} {x : Bytes} (hx : x.Invariant tr) (hco : AppPreds.ucommit c (x.usage tr))
    (hp : AppPreds.uhashPred c x tr) : (node c [x]).Publishable tr := by
  have hd : ¬ (c ∈ destructors ∨ c = "pk") := by
    rintro (h | rfl)
    · exact hcr (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ h)))
    · exact hcr (by simp [reserved])
  refine ⟨(node_Invariant _ _ _).2 ⟨by simpa using hx, by rw [shape_role hc hcr]; exact fun _ => .inr hp⟩, ?_⟩
  rw [node_label]
  unfold labelRule
  rw [if_neg hd, shape_role hc hcr]
  intro trL _ _
  exact .inl (.inl hco)

/-- A received application of a one-way user constructor (D86): its argument is publishable, or
    `uhashPred c x` holds (for a commitment). -/
theorem uhash_inv {c : String} (hc : AppRoles.role c = some .hash) (hcr : c ∉ reserved)
    {tr : ProofTrace} {x : Bytes} (h : (node c [x]).Publishable tr) :
    AppPreds.ucommit c (x.usage tr) → x.Publishable tr ∨ AppPreds.uhashPred c x tr := by
  have hi := h.1
  rw [node_Invariant, shape_role hc hcr] at hi
  exact hi.2

theorem foldr_meet_corrupt {g : Bytes → Label} {trL : ExecTrace} :
    ∀ {args : List Bytes}, (args.foldr (fun a l => (g a).meet l) Label.pub).IsCorrupt trL →
      ∀ a ∈ args, (g a).IsCorrupt trL
  | [], _, _, ha => by cases ha
  | b :: bs, h, a, ha => by
    simp only [List.foldr_cons, Label.isCorrupt_meet] at h
    rcases List.mem_cons.1 ha with rfl | ha
    · exact h.1
    · exact foldr_meet_corrupt h.2 a ha

/-- The label of a key derivation: the protocol's part, joined with the meet of its arguments. -/
theorem node_label_kdf {c : String} (hc : AppRoles.role c = some .kdf) (hcr : c ∉ reserved)
    (args : List Bytes) (tr : ProofTrace) :
    (node c args).label tr = (AppPreds.kdfLabel c args).join (args.foldr (fun a l => (a.label tr).meet l) Label.pub) := by
  have hd : ¬ (c ∈ destructors ∨ c = "pk") := by
    rintro (h | rfl)
    · exact hcr (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ h)))
    · exact hcr (by simp [reserved])
  rw [node_label]
  unfold labelRule
  rw [if_neg hd, shape_role hc hcr]
  rfl

theorem node_Invariant_kdf {c : String} (hc : AppRoles.role c = some .kdf) (hcr : c ∉ reserved)
    (args : List Bytes) (tr : ProofTrace) : (node c args).Invariant tr ↔ ∀ a ∈ args, a.Invariant tr := by
  rw [node_Invariant, shape_role hc hcr]
  exact ⟨fun h => h.1, fun h => ⟨h, trivial⟩⟩

/-- A key derivation is corrupt only if the protocol's part or all its arguments are. -/
theorem kdf_corrupt {c : String} (hc : AppRoles.role c = some .kdf) (hcr : c ∉ reserved)
    {args : List Bytes} {tr : ProofTrace} {trL : ExecTrace} (h : ((node c args).label tr).IsCorrupt trL) :
    (AppPreds.kdfLabel c args).IsCorrupt trL ∨ ∀ a ∈ args, (a.label tr).IsCorrupt trL := by
  rw [node_label_kdf hc hcr] at h
  simp only [Label.isCorrupt_join] at h
  exact h.imp id (foldr_meet_corrupt (g := (·.label tr)))

/-- **A signature that reveals its message** (a user constructor `c` with the role
    `recSig`, design document §16, D54) is publishable if its message is, and the signature
    predicate of the key's usage holds or the key is publishable. -/
theorem recSig_publishable {c : String} (hc : AppRoles.role c = some .recSig) (hcr : c ∉ reserved)
    {tr : ProofTrace} {m sk : Bytes} (hm : m.Publishable tr) (hk : sk.Invariant tr)
    (hp : AppPreds.signPredK sk (sk.usage tr) m tr ∨ sk.Publishable tr) : (node c [m, sk]).Publishable tr :=
  ⟨(node_Invariant _ _ _).2 ⟨by simp [hm.1, hk], by rw [shape_role hc hcr]; exact hp⟩,
    by rw [node_label, labelRule_recSig hc hcr]; exact hm.2⟩

/-- What a publishable signature that reveals its message gives: the message is publishable,
    and the signature predicate of the key's usage holds or the key is publishable. -/
theorem recSig_inv {c : String} (hc : AppRoles.role c = some .recSig) (hcr : c ∉ reserved)
    {tr : ProofTrace} {m sk : Bytes} (h : (node c [m, sk]).Publishable tr) :
    m.Publishable tr ∧ (AppPreds.signPredK sk (sk.usage tr) m tr ∨ sk.Publishable tr) := by
  obtain ⟨hi, hl⟩ := h
  rw [node_Invariant, shape_role hc hcr] at hi
  rw [node_label, labelRule_recSig hc hcr] at hl
  exact ⟨⟨hi.1 m (by simp), hl⟩, hi.2⟩

/-- A value that is a public name is publishable. -/
theorem isPub_publishable {b : Bytes} (h : isPub b = true) (tr : ProofTrace) : b.Publishable tr := by
  simp only [isPub, Option.isSome_iff_exists] at h
  obtain ⟨l, hl⟩ := h
  have := Literal.literalToBytes_bytesToLiteral b
  rw [hl] at this
  simp only at this
  rw [this]
  exact ⟨Literal.literalToBytes.invariant _ tr, by rw [Literal.literalToBytes.label]; exact Label.canFlow_refl _ _⟩

/-! ### Tuples

  Tamarin's `<x, y, …>` is a right-nested pair. The lemmas hold whenever `pair` builds a node
  (`…_of_free`: no equation of the theory has `pair` at its root, e.g. by
  `TamarinDyLean.app_of_freeSym sig (by decide)`); with `KnownEqs sig` it does (`pair_free_of_known`), which
  gives the lemmas without the suffix. -/

omit [AppRoles] [ExecTrace.Def] [ProofTrace.Def] [AppPreds] [Bytes.Invariants.Def] [Bytes.Invariants.Has App.invariants]
  [Bytes.Invariants.Has Literal.BytesPart.invariants] in
/-- Tuples, when `pair` builds a node (e.g. `TamarinDyLean.app_of_freeSym sig (by decide)`), without
    `KnownEqs` (which excludes user AC symbols). -/
theorem tuple_cons_of_free {sig : Signature} (hp : ∀ args, Tamarin.app sig "pair" args = node "pair" args)
    (x y : Bytes) (rest : List Bytes) : tuple sig (x :: y :: rest) = node "pair" [x, tuple sig (y :: rest)] := by
  simp only [tuple]; exact hp _

omit [AppRoles] [ExecTrace.Def] [ProofTrace.Def] [AppPreds] [Bytes.Invariants.Def] [Bytes.Invariants.Has App.invariants]
  [Bytes.Invariants.Has Literal.BytesPart.invariants] in
/-- Tuples of the same length are equal iff their components are (`tuple_inj` without `KnownEqs`). -/
theorem tuple_inj_of_free {sig : Signature} (hp : ∀ args, Tamarin.app sig "pair" args = node "pair" args) :
    ∀ {xs ys : List Bytes}, xs.length = ys.length → tuple sig xs = tuple sig ys → xs = ys
  | [], [], _, _ => rfl
  | [x], [y], _, h => by simpa [tuple] using h
  | x :: x' :: xs, y :: y' :: ys, hl, h => by
    rw [tuple_cons_of_free hp, tuple_cons_of_free hp] at h
    obtain ⟨-, he⟩ := node_inj h
    simp only [List.cons.injEq, and_true] at he
    rw [he.1, tuple_inj_of_free hp (by simpa using hl) he.2]
  | [], _ :: _, hl, _ => by simp at hl
  | _ :: _, [], hl, _ => by simp at hl
  | [_], _ :: _ :: _, hl, _ => by simp at hl
  | _ :: _ :: _, [_], hl, _ => by simp at hl

omit [Bytes.Invariants.Has Literal.BytesPart.invariants] in
/-- A tuple of publishable values is publishable, when `pair` builds a node (`tuple_publishable`
    without `KnownEqs`). -/
theorem tuple_publishable_of_free [Bytes.Invariants.Lawful] {sig : Signature} (hp : ∀ args, Tamarin.app sig "pair" args = node "pair" args)
    {tr : ProofTrace} : ∀ {xs : List Bytes}, xs ≠ [] → (∀ a ∈ xs, a.Publishable tr) → (tuple sig xs).Publishable tr
  | [], hne, _ => absurd rfl hne
  | [x], _, h => by simpa [tuple] using h x (by simp)
  | x :: y :: rest, _, h => by
    rw [tuple_cons_of_free hp]
    refine node_publishable ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨h x (by simp), tuple_publishable_of_free hp (by simp) (fun a ha => h a (List.mem_cons_of_mem _ ha))⟩

omit [Bytes.Invariants.Has Literal.BytesPart.invariants] in
/-- The components of a publishable tuple are publishable, when `pair` builds a node
    (`tuple_args_publishable` without `KnownEqs`). -/
theorem tuple_args_publishable_of_free [Bytes.Invariants.Lawful] {sig : Signature}
    (hp : ∀ args, Tamarin.app sig "pair" args = node "pair" args) {tr : ProofTrace} :
    ∀ {xs : List Bytes}, (tuple sig xs).Publishable tr → xs ≠ [] → ∀ a ∈ xs, a.Publishable tr
  | [], _, hne, _, _ => absurd rfl hne
  | [x], h, _, a, ha => by simp only [List.mem_singleton] at ha; subst ha; simpa [tuple] using h
  | x :: y :: rest, h, _, a, ha => by
    rw [tuple_cons_of_free hp] at h
    have hq := node_args_publishable (f := "pair") (by decide) rfl (by decide) h
    rcases List.mem_cons.1 ha with rfl | ha
    · exact hq _ (by simp)
    · exact tuple_args_publishable_of_free hp (hq _ (by simp)) (by simp) a ha

omit [ExecTrace.Def] [ProofTrace.Def] [AppPreds] [Bytes.Invariants.Def] [Bytes.Invariants.Has App.invariants]
  [Bytes.Invariants.Has Literal.BytesPart.invariants] in
/-- With `KnownEqs`, `pair` builds a node: only the builtins' equations rewrite the builtins' symbols. -/
theorem pair_free_of_known {sig : Signature} (hb : KnownEqs sig) (hms : (sig.multiset && "pair" == "union") = false)
    (args : List Bytes) : Tamarin.app sig "pair" args = node "pair" args :=
  app_reserved hb (by simp [Signature.dhSyms]) (by decide) (by decide)

omit [ExecTrace.Def] [ProofTrace.Def] [AppPreds] [Bytes.Invariants.Def] [Bytes.Invariants.Has App.invariants]
  [Bytes.Invariants.Has Literal.BytesPart.invariants] in
theorem tuple_cons {sig : Signature} (hb : KnownEqs sig) (hms : (sig.multiset && "pair" == "union") = false) (x y : Bytes)
    (rest : List Bytes) : tuple sig (x :: y :: rest) = node "pair" [x, tuple sig (y :: rest)] :=
  tuple_cons_of_free (pair_free_of_known hb hms) x y rest

omit [ExecTrace.Def] [ProofTrace.Def] [AppPreds] [Bytes.Invariants.Def] [Bytes.Invariants.Has App.invariants]
  [Bytes.Invariants.Has Literal.BytesPart.invariants] in
/-- Tuples of the same length are equal iff their components are. -/
theorem tuple_inj {sig : Signature} (hb : KnownEqs sig) (hms : (sig.multiset && "pair" == "union") = false) :
    ∀ {xs ys : List Bytes}, xs.length = ys.length → tuple sig xs = tuple sig ys → xs = ys :=
  tuple_inj_of_free (pair_free_of_known hb hms)

/-- A tuple of publishable values is publishable. -/
theorem tuple_publishable [Bytes.Invariants.Lawful] {sig : Signature} (hb : KnownEqs sig)
    (hms : (sig.multiset && "pair" == "union") = false) {tr : ProofTrace} : ∀ {xs : List Bytes}, xs ≠ [] → (∀ a ∈ xs, a.Publishable tr) →
      (tuple sig xs).Publishable tr :=
  tuple_publishable_of_free (pair_free_of_known hb hms)

/-- The components of a publishable tuple are publishable. -/
theorem tuple_args_publishable [Bytes.Invariants.Lawful] {sig : Signature} (hb : KnownEqs sig)
    (hms : (sig.multiset && "pair" == "union") = false) {tr : ProofTrace} : ∀ {xs : List Bytes}, (tuple sig xs).Publishable tr → xs ≠ [] →
      ∀ a ∈ xs, a.Publishable tr :=
  tuple_args_publishable_of_free (pair_free_of_known hb hms)

/-- A public name is publishable. -/
theorem pub_publishable (s : String) (tr : ProofTrace) : (pub s).Publishable tr :=
  ⟨Literal.literalToBytes.invariant _ tr, by rw [pub, Literal.literalToBytes.label]; exact Label.canFlow_refl _ _⟩

omit [Bytes.Invariants.Has Literal.BytesPart.invariants] [Bytes.Invariants.Has App.invariants]
  [Bytes.Invariants.Def] in
theorem labelRule_pair [Bytes.usage.Def] (tr : ProofTrace) (a b : Bytes) (g : Bytes → Label) :
    labelRule tr "pair" [a, b] g = (g a).meet ((g b).meet Label.pub) := rfl

omit [Bytes.Invariants.Has Literal.BytesPart.invariants] in
/-- **A corrupt tuple has corrupt components.** -/
theorem tuple_corrupt {sig : Signature} (hb : KnownEqs sig) (hms : (sig.multiset && "pair" == "union") = false)
    {tr : ProofTrace} {trL : ExecTrace} : ∀ {xs : List Bytes},
      ((tuple sig xs).label tr).IsCorrupt trL → ∀ a ∈ xs, (a.label tr).IsCorrupt trL
  | [], _, _, ha => by cases ha
  | [x], h, a, ha => by simp only [List.mem_singleton] at ha; subst ha; simpa [tuple] using h
  | x :: y :: rest, h, a, ha => by
    rw [tuple_cons hb hms, node_label, labelRule_pair] at h
    simp only [Label.isCorrupt_meet, Label.isCorrupt_pub, and_true] at h
    rcases List.mem_cons.1 ha with rfl | ha
    · exact h.1
    · exact tuple_corrupt hb hms (xs := y :: rest) h.2 a ha

omit [Bytes.Invariants.Has Literal.BytesPart.invariants] in
/-- **A tuple's label flows to `L`** if each component's does. -/
theorem tuple_canFlow {sig : Signature} (hb : KnownEqs sig) (hms : (sig.multiset && "pair" == "union") = false)
    {tr : ProofTrace} {L : Label} : ∀ {xs : List Bytes}, xs ≠ [] →
      (∀ a ∈ xs, (a.label tr).CanFlow L tr.erase) → ((tuple sig xs).label tr).CanFlow L tr.erase
  | [], hne, _ => absurd rfl hne
  | [x], _, h => by simpa [tuple] using h x (by simp)
  | x :: y :: rest, _, h => by
    rw [tuple_cons hb hms, node_label, labelRule_pair]
    have h1 := h x (by simp)
    have h2 := tuple_canFlow hb hms (xs := y :: rest) (by simp) (fun a ha => h a (List.mem_cons_of_mem _ ha))
    intro trL hle hc
    simp only [Label.isCorrupt_meet, Label.isCorrupt_pub, and_true]
    exact ⟨h1 trL hle hc, h2 trL hle hc⟩

/-- A tuple of values that satisfy their invariants satisfies its invariant. -/
theorem tuple_Invariant {sig : Signature} (hb : KnownEqs sig) (hms : (sig.multiset && "pair" == "union") = false)
    {tr : ProofTrace} : ∀ {xs : List Bytes}, xs ≠ [] → (∀ a ∈ xs, a.Invariant tr) →
      (tuple sig xs).Invariant tr
  | [], hne, _ => absurd rfl hne
  | [x], _, h => by simpa [tuple] using h x (by simp)
  | x :: y :: rest, _, h => by
    rw [tuple_cons hb hms]
    refine (node_Invariant _ _ _).2 ⟨?_, trivial⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨h x (by simp), tuple_Invariant hb hms (by simp) (fun a ha => h a (List.mem_cons_of_mem _ ha))⟩

/-- The components of a tuple satisfy their invariants if the tuple does. -/
theorem tuple_args_Invariant {sig : Signature} (hb : KnownEqs sig) (hms : (sig.multiset && "pair" == "union") = false)
    {tr : ProofTrace} : ∀ {xs : List Bytes}, (tuple sig xs).Invariant tr → ∀ a ∈ xs, a.Invariant tr
  | [], _, _, ha => by cases ha
  | [x], h, a, ha => by simp only [List.mem_singleton] at ha; subst ha; simpa [tuple] using h
  | x :: y :: rest, h, a, ha => by
    rw [tuple_cons hb hms, node_Invariant] at h
    rcases List.mem_cons.1 ha with rfl | ha
    · exact h.1 _ (by simp)
    · exact tuple_args_Invariant hb hms (h.1 _ (by simp)) a ha

/-- A destructor node that did not reduce is publishable if its arguments satisfy their
    invariants: no builtin equation extracts from it. -/
theorem destructor_publishable {tr : ProofTrace} {f : String} {args : List Bytes}
    (hf : f ∈ destructors) (hs : shape f args = .other) (h : ∀ a ∈ args, a.Invariant tr)
    (hdm : AppPreds.destMeet f = false := by rfl) :
    (node f args).Publishable tr := by
  refine ⟨(node_Invariant f args tr).2 ⟨h, by rw [hs]; trivial⟩, ?_⟩
  have hnp : f ≠ "pk" := by rintro rfl; exact absurd hf (by decide)
  rw [node_label]
  unfold labelRule
  simp only [hf, true_or, ↓reduceIte, hdm, Bool.false_eq_true, and_false, hnp]
  exact Label.canFlow_refl _ _

/-- The label of a stuck destructor that the protocol gives the meet of its arguments' labels
    (D65). -/
theorem node_label_destMeet {f : String} {args : List Bytes} (hf : f ∈ destructors)
    (hdm : AppPreds.destMeet f = true) (tr : ProofTrace) :
    (node f args).label tr = args.foldr (fun a l => (a.label tr).meet l) Label.pub := by
  rw [node_label]
  unfold labelRule
  simp only [hf, true_or, ↓reduceIte, hdm, and_self]

/-- The invariant of a stuck destructor: its arguments' invariants (`node_Invariant_other`, under
    the name that says what proofs use it for). -/
theorem destructor_Invariant {tr : ProofTrace} {f : String} {args : List Bytes}
    (hs : shape f args = .other) (h : ∀ a ∈ args, a.Invariant tr) : (node f args).Invariant tr :=
  node_Invariant_other hs h

/-- **The hash of a commitment** is publishable when the hash predicate holds. -/
theorem hash_publishable {tr : ProofTrace} {x : Bytes} (hx : x.Invariant tr)
    (hc : AppPreds.commit (x.usage tr)) (hp : AppPreds.hashPred x tr) : (node "h" [x]).Publishable tr := by
  refine ⟨(node_Invariant "h" [x] tr).2 ⟨by simpa using hx, ?_⟩, ?_⟩
  · rw [shape_hash_eq]; exact fun _ => .inr hp
  · rw [node_label]
    intro trL _ _
    simp only [labelRule]
    exact .inl (.inl hc)

end Values

end Tamarin
