import TamarinShared.ProtocolProofs.ConstructorAlgebra

namespace Tamarin.Semantics.GroundExecution

/-- Pair projections and symmetric decryption in the ground term algebra. -/
def symmetricApp (f : FunctionSymbolName) (xs : List Message) : Message :=
  match f.text, xs with
  | "sdec", [.app enc [plain, key], key'] =>
    if enc.text = "senc" ∧ key = key' then plain else .app f xs
  | _, _ => RootReducer.project f.text xs

def symmetricAlgebra : EquationModel FV PV Message := ⟨.fresh, .pub, symmetricApp⟩

theorem symmetricAlgebra_respects {E : List Equation}
    (subset : ∀ e ∈ E, e ∈ Signature.pairing.rules ++ Signature.symmetricEncryption.rules) :
    symmetricAlgebra.Respects E := by
  intro e he θ
  have member := subset e he
  change e ∈ [Signature.pairing.rules[0], Signature.pairing.rules[1],
    Signature.symmetricEncryption.rules[0]] at member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl
  · rfl
  · rfl
  · change (if _ then _ else _) = _
    simp
    rfl

end Tamarin.Semantics.GroundExecution
