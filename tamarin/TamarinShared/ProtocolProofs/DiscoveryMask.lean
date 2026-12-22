import TamarinShared.ProtocolProofs.ExposureAlgebra
import TamarinShared.ProtocolProofs.AllocationConclusion

namespace Tamarin.Semantics.DiscoveryMask
open Exposure

/-- View the discovery mask in the XOR algebra. The KDF for a two-field
nonce/service-code input retains a bit shared by the key and service code.
The MIC's longer input has a pair at that position, with a clear root. -/
def kdf (key input : Bits) : Bits := fun _ => key [] && input [true]
def marked : Bits := fun _ => true

noncomputable def model {E : List Equation} (ex : Execution FV PV E) (registration : String) :
    EquationModel FV PV Bits := by
  classical
  exact {
    fresh := fun n _ => decide (ex.AllocatedWith registration (Msg.cls E (.fresh n)))
    pub := fun _ => clear
    app := fun f xs => match f.text, xs with
      | "KDF", [k,v] => kdf k v
      | _, _ => (operation f).run xs }

theorem respects {E : List Equation} (ex : Execution FV PV E) (registration : String)
    (allowed : ∀ e ∈ E, e ∈ Exposure.equations) :
    (model ex registration).Respects E := by
  intro e he σ
  have mem := allowed e he
  simp only [Exposure.equations,List.mem_append,Signature.pairing,Signature.symmetricEncryption,
    Signature.asymmetricEncryption,Signature.signing,Signature.revealingSigning,acEqs,
    dhRewriteRules,dhIdentities,dhCompletionRules,xorRewriteRules,List.mem_cons,List.not_mem_nil,or_false,or_assoc] at mem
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

theorem freshField {T : Theory} {ex : Execution FV PV T.sig.equations}
    (valid : ex.Valid T.sig T.protocolAndDeductionRules) {i r σ} (fire : Execution.Fired T ex i r σ)
    (clean : T.protocolAndDeductionRules.all (fun r => r.conclusions.all (·.name != "Fr")) = true)
    (registration : String) (ok : (model ex registration).Respects T.sig.equations)
    (v : Var) (prem : ⟨"Fr",false,[.var v]⟩ ∈ r.premises) :
    (model ex registration).eval (σ v) =
      if r.conclusions.any (·.name == registration) then marked else clear := by
  classical
  obtain ⟨n,value⟩ := fire.freshClass valid clean v prem
  have actual := List.mem_map_of_mem (f := Fact.inst T.sig.equations σ) prem
  have has : ⟨"Fr",false,[Msg.cls T.sig.equations (.fresh n)]⟩ ∈ (r.inst T.sig.equations σ).premises := by
    simpa only [Rule.inst,Fact.inst,List.map_cons,List.map_nil,Term.inst_var,value] using actual
  have iff := fire.allocatedWith_iff valid clean has registration
  rw [show (model ex registration).eval (σ v) = _ from congrArg ((model ex registration).onClass ok) value]
  split <;> rename_i test
  · have yes : ex.AllocatedWith registration (Msg.cls _ (.fresh n)) := iff.mpr (by simpa using test)
    funext p
    exact decide_eq_true yes
  · have no : ¬ex.AllocatedWith registration (Msg.cls _ (.fresh n)) := fun h =>
      test (by simpa using iff.mp h)
    funext p
    exact decide_eq_false no

end Tamarin.Semantics.DiscoveryMask
