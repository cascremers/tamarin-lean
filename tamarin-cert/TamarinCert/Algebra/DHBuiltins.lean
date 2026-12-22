/-
  Reuse kernel proofs of the canonical presentation checks for common built-in
  Diffie-Hellman signatures. The driver must still prove the exact signature
  and budget of the input by definitional equality. If either differs, run the
  original kernel check. No equations, checker definitions or hypotheses change.
-/
import TamarinCert.Algebra.Query

set_option autoImplicit false

namespace Tamarin.Cert.Algebra.DHBuiltins

open Tamarin.Semantics Tamarin.Semantics.Signature

-- The DSL merges the built-ins in declaration order and appends the user's
-- declarations, including the empty signature when there are none.
def dh : Signature := merge (merge pairing diffieHellman) {}
def hashDH : Signature := merge (merge (merge pairing hashing) diffieHellman) {}
def dhHash : Signature := merge (merge (merge pairing diffieHellman) hashing) {}

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem checkDH : sigChecks dh 100 = true := by decide +kernel
theorem checkHashDH : sigChecks hashDH 100 = true := by decide +kernel
theorem checkDHHash : sigChecks dhHash 100 = true := by decide +kernel

/-- Compare the inputs before attempting to reduce the Boolean check. -/
theorem useCheck {s t : Signature} {n : Nat} (h : sigChecks s 100 = true)
    (hn : n = 100) (he : t = s) : sigChecks t n = true := by
  rw [hn, he, h]

scoped macro "certify_dh_signature" : tactic =>
  `(tactic| first
    | (refine useCheck checkDH ?_ ?_ <;> rfl)
    | (refine useCheck checkHashDH ?_ ?_ <;> rfl)
    | (refine useCheck checkDHHash ?_ ?_ <;> rfl)
    | decide +kernel)

end Tamarin.Cert.Algebra.DHBuiltins
