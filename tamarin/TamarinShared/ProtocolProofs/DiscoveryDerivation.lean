import TamarinShared.ProtocolProofs.DiscoveryLayout

namespace Tamarin.Semantics.DiscoveryMask
open Exposure

private def sum (a b : Layout) : Option Layout :=
  if a = .zero then some b else if b = .zero then some a else if a = b then some .zero else none

private def union (a b : Layout) : Option Layout :=
  if a = .zero then some b else if b = .zero ∨ a = b then some a else none

private def masked (a b : Layout) : Layout :=
  if a.bits [] && b.bits [true] then .full else .zero

private theorem sum_bits {a b s : Layout} (found : sum a b = some s) :
    (fun p => Bool.xor (a.bits p) (b.bits p)) = s.bits := by
  unfold sum at found
  split at found <;> rename_i h
  · subst a; cases found
    funext p; exact Bool.false_xor ..
  · split at found <;> rename_i h'
    · subst b; cases found
      funext p; exact Bool.xor_false ..
    · split at found <;> rename_i h''
      · subst b; cases found
        funext p; exact Bool.xor_self ..
      · contradiction

private theorem union_bits {a b s : Layout} (found : union a b = some s) :
    (fun p => (a.bits p) || (b.bits p)) = s.bits := by
  unfold union at found
  split at found <;> rename_i h
  · subst a; cases found
    funext p; exact Bool.false_or ..
  · split at found <;> rename_i h'
    · cases found
      rcases h' with rfl | rfl
      · funext p; exact Bool.or_false ..
      · funext p; exact Bool.or_self ..
    · contradiction

private theorem masked_bits (a b : Layout) : kdf a.bits b.bits = (masked a b).bits := by
  unfold masked
  cases h : a.bits [] && b.bits [true] <;> simp only [Bool.false_eq_true,ite_false,ite_true]
  all_goals funext p; exact h

def Expression.infer (known : Var → Option Layout) : Expression → Option Layout
  | .zero => some .zero
  | .var v => known v
  | .pair a b => return Layout.make (← a.infer known) (← b.infer known)
  | .project b a => return (← a.infer known).child b
  | .join a b => do union (← a.infer known) (← b.infer known)
  | .xor a b => do sum (← a.infer known) (← b.infer known)
  | .mask a b => return masked (← a.infer known) (← b.infer known)

theorem Expression.infer_sound (env : Var → Bits) (known : Var → Option Layout)
    (correct : ∀ v s, known v = some s → env v = s.bits)
    (e : Expression) {s} (found : e.infer known = some s) : e.eval env = s.bits := by
  induction e generalizing s with
  | zero => cases found; rfl
  | var v => exact correct _ _ found
  | project b a ha =>
    cases va : a.infer known <;> simp [infer,va] at found
    subst s
    exact (congrArg (fun x : Bits => fun p => x (b :: p)) (ha va)).trans (Layout.child_bits ..).symm
  | pair a b ha hb | join a b ha hb | xor a b ha hb | mask a b ha hb =>
    cases va : a.infer known <;> cases vb : b.infer known <;> simp [infer,va,vb] at found
    all_goals rw [eval,ha va,hb vb]
    all_goals first
      | exact sum_bits found
      | exact union_bits found
      | (subst s; exact (Layout.make_bits ..).symm)
      | (subst s; exact masked_bits ..)

end Tamarin.Semantics.DiscoveryMask
