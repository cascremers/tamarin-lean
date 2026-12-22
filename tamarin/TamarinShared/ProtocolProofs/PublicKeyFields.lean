import TamarinShared.ProtocolProofs.SignatureOccurrence

namespace Tamarin.Semantics.SignatureOccurrence
open Exposure
variable {E : List Equation}

private inductive Unary where
  | key | hash

private def Unary.symbol : Unary → String
  | .key => "pk"
  | .hash => "h"

/-- Selecting a key or hash by its operand class preserves the source equations.
Pair projections and the algebraic message operations transport the observation. -/
private noncomputable def observe (u : Unary) (key : Q E) : EquationModel FV PV (Q E × Bits) := by
  classical
  exact {
    fresh := fun n => (Msg.cls E (.fresh n),clear)
    pub := fun s => (Msg.cls E (.pub s),clear)
    app := fun f xs => (MsgE.applySym f (xs.map Prod.fst),
      if f.text = u.symbol then
        match xs with
        | [k] => fun _ => decide (k.1 = key)
        | _ => clear
      else (operation f).run (xs.map Prod.snd)) }

private theorem observed_class (u : Unary) (key : Q E) (x : Msg FV PV) :
    ((observe u key).eval x).1 = Msg.cls E x := by
  induction x using Msg.ind with
  | hfresh => rfl
  | hpub => rfl
  | happ f xs ih =>
    rw [Msg.cls_app]
    change MsgE.applySym f (((observe u key).evalList xs).map Prod.fst) = _
    rw [EquationModel.evalList_eq_map,List.map_map]
    exact congrArg (MsgE.applySym f) (List.map_congr_left ih)

private theorem observe_respects (u : Unary) (key : Q E) (allowed : ∀ e ∈ E, e ∈ Exposure.equations) :
    (observe u key).Respects E := by
  intro e he σ
  apply Prod.ext
  · rw [observed_class,observed_class]
    exact Msg.cls_eq_iff.mpr (.inst he σ)
  · have mem := allowed e he
    simp only [Exposure.equations, Signature.pairing, Signature.symmetricEncryption,
      Signature.asymmetricEncryption, Signature.signing, Signature.revealingSigning, acEqs,
      dhRewriteRules, dhIdentities, dhCompletionRules, xorRewriteRules, List.mem_append, List.mem_cons, List.not_mem_nil,
      or_false, or_assoc] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals cases u
    all_goals first
      | rfl
      | funext p; change Bool.xor (Bool.xor _ _) _ = _; exact Exposure.bitCancelRight ..
      | funext p; change Bool.xor _ (Bool.xor _ _) = _; exact Exposure.bitCancelLeft ..
      | funext p; change Bool.xor (Bool.xor _ _) (Bool.xor _ _) = Bool.xor _ _; exact Exposure.bitCancelMiddle ..
      | funext p; exact (Bool.or_assoc ..).symm
      | funext p; exact Bool.or_comm ..
      | funext p; exact (Bool.xor_assoc ..).symm
      | funext p; exact Bool.xor_comm ..
      | funext p; exact Bool.xor_false ..
      | funext p; exact Bool.xor_self ..

private theorem unary_injective (u : Unary) (allowed : ∀ e ∈ E, e ∈ Exposure.equations) {a b : Msg FV PV}
    (eq : Msg.cls E (.app u.symbol [a]) = Msg.cls E (.app u.symbol [b])) :
    Msg.cls E a = Msg.cls E b := by
  classical
  let k := b.cls E
  have bit := congrFun (congrArg Prod.snd ((observe u k).sound (observe_respects u k allowed) (Msg.cls_eq_iff.mp eq))) []
  cases u <;> change decide (((observe _ k).eval a).1 = k) = decide (((observe _ k).eval b).1 = k) at bit
  all_goals simpa only [observed_class,k,decide_eq_true_eq,decide_true] using bit

theorem publicKey_injective (allowed : ∀ e ∈ E, e ∈ Exposure.equations) {a b : Msg FV PV}
    (eq : Msg.cls E (.app "pk" [a]) = Msg.cls E (.app "pk" [b])) :
    Msg.cls E a = Msg.cls E b := unary_injective .key allowed eq

theorem hash_injective (allowed : ∀ e ∈ E, e ∈ Exposure.equations) {a b : Msg FV PV}
    (eq : Msg.cls E (.app "h" [a]) = Msg.cls E (.app "h" [b])) :
    Msg.cls E a = Msg.cls E b := unary_injective .hash allowed eq

theorem hash_ne_pair (allowed : ∀ e ∈ E, e ∈ Exposure.equations) (a b c : Msg FV PV) :
    Msg.cls E (.app "h" [a]) ≠ Msg.cls E (.app "pair" [b,c]) := by
  classical
  intro eq
  let k := a.cls E
  have bit := congrFun (congrArg Prod.snd ((observe .hash k).sound (observe_respects .hash k allowed) (Msg.cls_eq_iff.mp eq))) []
  change decide (((observe .hash k).eval a).1 = k) = false at bit
  simp only [observed_class,k,decide_true] at bit
  contradiction

end Tamarin.Semantics.SignatureOccurrence
