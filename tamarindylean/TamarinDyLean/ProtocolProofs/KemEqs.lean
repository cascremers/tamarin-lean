/-
  Key encapsulation and transparent private constructors (design document §14 item 31, D219, D220):
  the `KEMTLS` models of `examples/sapic/export/KEMTLS`.

  Their signature declares a key-encapsulation mechanism and a private certificate:

      kemdec(kemenc(m, kempk(sk)), sk) = m        getcert(cert(m)) = m      (cert private)

  `KnownEqs` rejects the first (`Equation.userRoles` admits public-key encryption only under the builtin
  `pk`: the label rule of `aenc` reads the decryption key off `pk(k)`), and gives `cert` the role `transp`,
  whose label is its argument's, so that a publishable `cert(m)` says nothing about `m`.

  **D219, the KEM.** An equation `d(c(x, K(y)), y) = x` (`Equation.kemKey?`, with `K` its public-key
  symbol) is handled when its encapsulation `c` has the role `mac`, declared by the proof: `c(x, K(k))`
  is public, and its invariant asks the MAC predicate of `(x, K(k))` (`AppPreds.macPred`, which sees
  the public key) or a publishable `x`. The protocol shows that the MAC predicate of an encapsulation
  lets `x`'s label flow to `k`'s (`KemFlow K`): then who knows `c(x, K(k))` and `k` knows `x`, which is
  the attacker's decapsulation (`rewrite_kem_pub`). `K` is a public key: the proof gives it a public
  label (e.g. the role `kdf` with the public label, as the default `pk(k)` has).

  **D220, the private transparent constructor.** An equation `d(c(x)) = x` (`Equation.privT?`) with
  `c` private and without a role: `c(x)` has the protocol's label `privLabel c [x]` (the attacker
  cannot apply `c`). The protocol shows that a corrupt `privLabel c [x]` makes `x` publishable
  (`PrivTFlow c`; for KEMTLS's certificates: `cert(m)` is corrupt iff `m = kempk(k)` for a server's key
  `k`, and `kempk(k)` is public), so the attacker's `getcert` keeps publishability
  (`rewrite_privT_pub`). The label of `cert(m)` then tells the client that `m` is a server's key.

  As `RenamedDest.lean` (D208) and `DeepEqs.lean` (D212, D213), nothing in `Labels.lean` changes: the
  two kinds of equations are dropped (`keepKem`), and the protocol's obligation of
  `App.attackerPublishable_obl` (D213) is discharged by `kem_obl` from `KemFlow` and `PrivTFlow`.
  `#tamarin_proof_invariant_kem` is the proof setup command for such a theory.
-/
import TamarinDyLean.ProtocolProofs.DeepEqs
import TamarinDyLean.ProtocolProofs.ProofSetup

set_option linter.unusedSectionVars false

namespace Tamarin

open Semantics

open DY

/-! ## The equations this module handles -/

section Checks

variable [AppRoles]

/-- **A KEM decapsulation** `d(c(x, K(y)), y) = x` (D219), with its public-key symbol `K`: the
    encapsulation `c` has the role `mac`, and none of `d`, `c`, `K` is a builtin's symbol. -/
def Semantics.Equation.kemKey? (r : Equation) : Option String :=
  match r with
  | ⟨.app d [.app c [.var 0, .app K [.var 1]], .var 1], .var 0⟩ =>
    if !(reserved.contains d) && !(reserved.contains c) && !(reserved.contains K) &&
        AppRoles.role c == some .mac then some K else none
  | _ => none

/-- **A private transparent constructor** `d(c(x)) = x` (D220), with its constructor `c`: `c` is
    private and has no role (its label is the protocol's `privLabel c [x]`), and neither `c` nor `d`
    is a builtin's symbol. -/
def Semantics.Equation.privT? (r : Equation) : Option String :=
  match r with
  | ⟨.app d [.app c [.var 0]], .var 0⟩ =>
    if !(reserved.contains d) && !(reserved.contains c) && AppRoles.role c == none && AppRoles.priv c
    then some c else none
  | _ => none

/-- The equations that stay in the reduced signature: all but the KEM decapsulations (D219) and the
    private transparent constructors (D220). -/
abbrev keepKem (r : Equation) : Bool := r.kemKey?.isNone && r.privT?.isNone

theorem Semantics.Equation.kemKey?_eq {r : Equation} {K : String} (h : r.kemKey? = some K) :
    ∃ d c, r = ⟨.app d [.app c [.var 0, .app K [.var 1]], .var 1], .var 0⟩ ∧ c ∉ reserved ∧
      AppRoles.role c = some .mac := by
  unfold Equation.kemKey? at h
  split at h
  · next d c K' =>
    split at h
    · next hc =>
      simp only [Option.some.injEq] at h
      subst h
      simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hc
      exact ⟨d, c, rfl, fun hm => by simp_all, hc.2⟩
    · cases h
  · cases h

theorem Semantics.Equation.privT?_eq {r : Equation} {c : String} (h : r.privT? = some c) :
    ∃ d, r = ⟨.app d [.app c [.var 0]], .var 0⟩ ∧ c ∉ reserved ∧ AppRoles.role c = none ∧
      AppRoles.priv c = true := by
  unfold Equation.privT? at h
  split at h
  · next d c' =>
    split at h
    · next hc =>
      simp only [Option.some.injEq] at h
      subst h
      simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hc
      exact ⟨d, rfl, fun hm => by simp_all, hc.1.2, hc.2⟩
    · cases h
  · cases h

end Checks

/-! ## The dropped equations keep publishability -/

section Attacker

variable [Bytes.Def] [Bytes.Has AppF] [Bytes.Has Literal.BytesPart.Functor] [Bytes.Has Random.BytesPart.Functor]
variable [ExecTrace.Def] [ProofTrace.Def] [AppPreds] [AppRoles]
variable [Bytes.Invariants.Def] [Bytes.Invariants.Has App.invariants] [Bytes.Invariants.Lawful]

/-- **The MAC predicate of an encapsulation** (D219): for an encapsulation `c(x, K(k))` under the
    public-key symbol `K`, the MAC predicate of `(x, K(k))` lets `x`'s label flow to `k`'s (who has
    the decapsulation key may learn `x`). -/
def KemFlow (K : String) : Prop :=
  ∀ (tr : ProofTrace) (x k : Bytes), AppPreds.macPred x (node K [k]) tr →
    (x.label tr).CanFlow (k.label tr) tr.erase

/-- **The label of a private transparent constructor** (D220): a corrupt `privLabel c [x]` makes
    `x` publishable, given its invariant. -/
def PrivTFlow (c : String) : Prop :=
  ∀ (tr : ProofTrace) (x : Bytes), x.Invariant tr → (AppPreds.privLabel c [x]).CanFlow Label.pub tr.erase →
    x.Publishable tr

/-- **Decapsulation**: the plaintext `x` of a publishable encapsulation `c(x, K(k))` with a
    publishable `k` is publishable (D219). -/
theorem kem_dec_pub {c K : String} (hc : AppRoles.role c = some .mac) (hcr : c ∉ reserved)
    (hflow : KemFlow K) {tr : ProofTrace} {x k : Bytes} (he : (node c [x, node K [k]]).Publishable tr)
    (hk : k.Publishable tr) : x.Publishable tr := by
  have hi := (node_Invariant _ _ _).1 he.1
  rw [shape_role hc hcr] at hi
  rcases hi.2 with hm | hx
  · exact ⟨hi.1 x (by simp), Label.canFlow_trans _ _ _ _ (hflow tr x k hm) hk.2⟩
  · exact hx

/-- **The rewrite of a KEM decapsulation keeps publishability** (D219). -/
theorem rewrite_kem_pub {r : Equation} {K : String} (hr : r.kemKey? = some K) (hflow : KemFlow K)
    {tr : ProofTrace} {f : String} {args : List Bytes} {b : Bytes} (hrw : r.rewrite? f args = some b)
    (h : ∀ a ∈ args, a.Publishable tr) : b.Publishable tr := by
  obtain ⟨d, c, rfl, hcr, hc⟩ := Equation.kemKey?_eq hr
  obtain ⟨-, s, rfl, rfl⟩ := rewrite_sound hrw
  simp only [instEquationTerms, instEquationTerm] at h ⊢
  generalize (s.lookup 0).getD (node "⊥" []) = x at h ⊢
  generalize (s.lookup 1).getD (node "⊥" []) = k at h ⊢
  exact kem_dec_pub hc hcr hflow (h (node c [x, node K [k]]) (by simp)) (h k (by simp))

/-- **The rewrite of a private transparent constructor keeps publishability** (D220). -/
theorem rewrite_privT_pub {r : Equation} {c : String} (hr : r.privT? = some c) (hflow : PrivTFlow c)
    {tr : ProofTrace} {f : String} {args : List Bytes} {b : Bytes} (hrw : r.rewrite? f args = some b)
    (h : ∀ a ∈ args, a.Publishable tr) : b.Publishable tr := by
  obtain ⟨d, rfl, hcr, hrole, hpriv⟩ := Equation.privT?_eq hr
  obtain ⟨-, s, rfl, rfl⟩ := rewrite_sound hrw
  simp only [instEquationTerms, instEquationTerm] at h ⊢
  generalize (s.lookup 0).getD (node "⊥" []) = x at h ⊢
  have hp := h (node c [x]) (by simp)
  refine hflow tr x (((node_Invariant _ _ _).1 hp.1).1 x (by simp)) ?_
  have hl : (node c [x]).label tr = AppPreds.privLabel c [x] := by
    rw [node_label]
    have hd : ¬ (c ∈ destructors ∨ c = "pk") := by
      rintro (h | rfl)
      · exact hcr (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ h)))
      · exact hcr (by simp [reserved])
    have hs : shape c [x] = .priv c [x] := by
      unfold shape
      split <;> simp_all [reserved, destructors, Signature.dhSyms]
    unfold labelRule
    simp only [hd, ↓reduceIte, hs]
  rw [← hl]
  exact hp.2

/-- **The obligation of `App.attackerPublishable_obl` for `keepKem`** (D213): the KEM decapsulations
    and the private transparent constructors keep publishability, given `KemFlow` and `PrivTFlow`. -/
theorem kem_obl {sig : Signature} (hK : ∀ r ∈ sig.rules, ∀ K, r.kemKey? = some K → KemFlow K)
    (hC : ∀ r ∈ sig.rules, ∀ c, r.privT? = some c → PrivTFlow c) (tr : ProofTrace) :
    ∀ r ∈ sig.rules, keepKem r = false → ∀ (f : String) (args : List Bytes) (b : Bytes),
      r.rewrite? f args = some b → (∀ a ∈ args, a.Publishable tr) → b.Publishable tr := by
  intro r hr hk f args b hrw h
  cases hkk : r.kemKey? with
  | some K => exact rewrite_kem_pub hkk (hK r hr K hkk) hrw h
  | none =>
    cases hpc : r.privT? with
    | some c => exact rewrite_privT_pub hpc (hC r hr c hpc) hrw h
    | none => simp [keepKem, hkk, hpc] at hk

/-- **The attacker's applications keep publishability**, for a signature with KEM decapsulations
    (D219) and private transparent constructors (D220), besides the equations of `DeepEqs.lean`,
    `BlindSig.lean` and `KnownEqs`. -/
theorem App.attackerPublishable_kem [Trace.Invariant.Def] [DHDrop] [BPDrop] {sig : Signature}
    (hb : KnownEqs (((sig.keep keepKem).keep keepDeep).keep keepB))
    (hdropB : ∀ tr : ProofTrace, tr.Invariant → ∀ B ∈ ((sig.keep keepKem).keep keepDeep).blindSyms, BlindDropAt B tr)
    (hK : ∀ r ∈ sig.rules, ∀ K, r.kemKey? = some K → KemFlow K)
    (hC : ∀ r ∈ sig.rules, ∀ c, r.privT? = some c → PrivTFlow c)
    (hac : sig.ac = [] := by rfl) :
    Bytes.publishable_of_attackerKnows.Part (App.attackerKnows sig) :=
  App.attackerPublishable_obl keepKem hb hdropB (fun tr _ => kem_obl hK hC tr) hac

end Attacker

/-! ## The proof setup -/

open Lean Elab Command

set_option hygiene false in
/-- `#tamarin_proof_invariant` for a theory with KEM decapsulations (D219) and private transparent
    constructors (D220): the trace invariant, `sig_knownK` (the reduced signature is known to the
    label theory) by `decide`, the default public Diffie-Hellman powers (D69) and points (D132), and the
    attacker-knowledge theorem `App.attackerPublishable_kem`, from the theorems `kem_flow` and
    `privT_flow` that the proof states before. -/
elab "#tamarin_proof_invariant_kem" : command => do
  proofInvariant
    (← `(command|
      /-- Without the KEM decapsulations and the private transparent constructors (and the equations
          of `DeepEqs.lean` and `BlindSig.lean`), the theory's equations are known to the label theory. -/
      theorem sig_knownK : Tamarin.KnownEqs (((sig.keep Tamarin.keepKem).keep Tamarin.keepDeep).keep Tamarin.keepB) :=
        Tamarin.KnownEqs.of_check (by decide) (fun _ => rfl) (by decide)))
    (← `(Tamarin.App.attackerPublishable_kem sig_knownK
        (fun _ _ B hB => by
          have h0 : ((sig.keep Tamarin.keepKem).keep Tamarin.keepDeep).blindSyms = [] := by decide
          rw [h0] at hB; cases hB)
        kem_flow privT_flow))

end Tamarin
