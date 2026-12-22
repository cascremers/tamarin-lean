import TamarinShared.ProtocolProofs.EquationModel
import TamarinShared.ProtocolProofs.GroundReduction

namespace Tamarin.Semantics.GroundExecution

/-- Normal-form algebra for signatures whose only reductions are pair projections
and signature verification. Additional free constructors are interpreted literally. -/
def signingApp (f : FunctionSymbolName) (xs : List Message) : Message :=
  match f.text, xs with
  | "verify", [.app s [m, k], m', .app p [k']] =>
    if s.text = "sign" ∧ p.text = "pk" ∧ m = m' ∧ k = k' then .app "true" [] else .app f xs
  | _, _ => RootReducer.project f.text xs

def signingAlgebra : EquationModel FV PV Message := ⟨.fresh, .pub, signingApp⟩

structure SigningEquations (E : List Equation) : Prop where
  fstEq : Signature.pairing.rules[0] ∈ E
  sndEq : Signature.pairing.rules[1] ∈ E
  verifyEq : Signature.signing.rules[0] ∈ E

theorem signingApp_sound {E} (eqs : SigningEquations E) (f : FunctionSymbolName) (xs : List Message) :
    Msg.cls E (signingApp f xs) = Msg.cls E (.app f xs : Message) := by
  unfold signingApp
  split
  · rename_i s m k m' p k' hf
    split
    · rename_i h
      obtain ⟨hs, hp, rfl, rfl⟩ := h
      change s = "sign" at hs
      change p = "pk" at hp
      change f = "verify" at hf
      subst s p f
      exact Msg.cls_eq_iff.mpr (EqE.inst eqs.verifyEq (fun i => if i = 0 then m else k)).symm
    · rfl
  · exact (RootReducer.pairing eqs.fstEq eqs.sndEq).sound _ _

theorem signingAlgebra_class {E} (eqs : SigningEquations E) :
    ∀ x : Message, Msg.cls E (signingAlgebra.eval x) = Msg.cls E x := by
  intro x
  induction x using Msg.ind with
  | hfresh k => rfl
  | hpub p => rfl
  | happ f xs ih =>
    rw [EquationModel.eval, EquationModel.evalList_eq_map]
    change Msg.cls E (signingApp f _) = _
    rw [signingApp_sound eqs, Msg.cls_app, Msg.cls_app f xs, List.map_map]
    exact congrArg (MsgE.applySym f) (List.map_congr_left ih)

theorem signingAlgebra_respects {E : List Equation}
    (onlyEquations : ∀ e ∈ E, e ∈ Signature.pairing.rules ++ Signature.signing.rules) :
    signingAlgebra.Respects E := by
  intro e he θ
  have membership := onlyEquations e he
  change e ∈ [Signature.pairing.rules[0], Signature.pairing.rules[1], Signature.signing.rules[0]] at membership
  simp only [List.mem_cons, List.not_mem_nil, or_false] at membership
  rcases membership with rfl | rfl | rfl
  · rfl
  · rfl
  · change (if _ then _ else _) = _
    simp
    rfl

/-- A successful check in the signing algebra identifies both the signature
payload and the verification key. -/
theorem signingApp_verified (s m key : Message)
    (h : signingApp "verify" [s, m, key] = .app "true" []) :
    ∃ k, s = .app "sign" [m, k] ∧ key = .app "pk" [k] := by
  unfold signingApp at h
  split at h
  · split at h
    · rename_i good
      obtain ⟨hs, hp, rfl, rfl⟩ := good
      rename_i shape
      simp only [List.cons.injEq, and_true] at shape
      obtain ⟨rfl, rfl, rfl⟩ := shape
      exact ⟨_, congrArg (fun f : FunctionSymbolName => Term.app f _) hs,
        congrArg (fun f : FunctionSymbolName => Term.app f _) hp⟩
    · exact (by decide : ("verify" : FunctionSymbolName) ≠ "true") (Term.app.inj h).1 |>.elim
  · change (.app "verify" _ : Message) = .app "true" [] at h
    exact (by decide : ("verify" : FunctionSymbolName) ≠ "true") (Term.app.inj h).1 |>.elim

end Tamarin.Semantics.GroundExecution
