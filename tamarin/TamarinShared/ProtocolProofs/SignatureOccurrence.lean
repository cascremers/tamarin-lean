import TamarinShared.ProtocolProofs.ExposureTerms
import TamarinShared.ProtocolProofs.QuotientApplication

namespace Tamarin.Semantics.SignatureOccurrence
open Exposure
abbrev Q (E : List Equation) := MsgE FV PV E
abbrev Marker (E : List Equation) := Q E → Q E → Bool

/-- Opaque request envelopes require a protocol rule to extract their contents.
Ordinary pairing, response fields, and algebraic operations transport marks. -/
def flowOperation (f : FunctionSymbolName) : Op :=
  if f.text = "https_request" then .opaque else operation f

/-- JWT verification observes the root. The data and format projections
retain the marks in their corresponding fields. -/
def tokenRoot (b : Bool) : Bits
  | [] => b
  | _ :: _ => false

def tokenBits {E} (mark : Marker E) : List (Q E × Bits) → Bits
  | [m,k,fmt] => fun p => Bool.xor (tokenRoot (mark m.1 k.1) p) (branch m.2 fmt.2 p)
  | _ => clear

/-- Pair projections carry marks. Signing starts a mark when its message and
key classes match the requested pair, even when those classes use DH or AC. -/
noncomputable def model {E} (matchesPair : Marker E) : EquationModel FV PV (Q E × Bits) where
  fresh n := (Msg.cls E (.fresh n), clear)
  pub s := (Msg.cls E (.pub s), clear)
  app f xs := (MsgE.applySym f (xs.map Prod.fst),
    if f.text = "sign" then
      match xs with
      | [m,k] => fun _ => matchesPair m.1 k.1
      | _ => clear
    else if f.text = "jwt" then tokenBits matchesPair xs
    else (flowOperation f).run (xs.map Prod.snd))

theorem payload {E} (matchesPair : Marker E) (x : Msg FV PV) :
    ((model matchesPair).eval x).1 = Msg.cls E x := by
  induction x using Msg.ind with
  | hfresh => rfl
  | hpub => rfl
  | happ f xs ih =>
    rw [Msg.cls_app]
    change MsgE.applySym f (((model matchesPair).evalList xs).map Prod.fst) = _
    rw [EquationModel.evalList_eq_map,List.map_map]
    exact congrArg (MsgE.applySym f) (List.map_congr_left ih)

theorem respects_standard {E} (matchesPair : Marker E) {e} (he : e ∈ E)
    (mem : e ∈ Exposure.equations) (σ : Nat → Msg FV PV) :
    (model matchesPair).eval (e.lhs.inst σ) = (model matchesPair).eval (e.rhs.inst σ) := by
  apply Prod.ext
  · rw [payload,payload]
    exact Msg.cls_eq_iff.mpr (.inst he σ)
  · simp only [Exposure.equations, Signature.pairing, Signature.symmetricEncryption,
      Signature.asymmetricEncryption, Signature.signing, Signature.revealingSigning, acEqs,
      dhRewriteRules, dhIdentities, dhCompletionRules, xorRewriteRules, List.mem_append, List.mem_cons, List.not_mem_nil,
      or_false, or_assoc] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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

theorem respects {E} (matchesPair : Marker E) (allowed : ∀ e ∈ E, e ∈ Exposure.equations) :
    (model matchesPair).Respects E := fun e he => respects_standard matchesPair he (allowed e he)

end Tamarin.Semantics.SignatureOccurrence
