import TamarinDyLean.ProtocolProofs.ACLabels
import TamarinDyLean.ProtocolProofs.ACXorNormal

namespace Tamarin
open Semantics DY

variable [Bytes.Def] [Bytes.Has AppF] [Bytes.Has Literal.BytesPart.Functor] [Bytes.Has Random.BytesPart.Functor]
variable [ExecTrace.Def] [ProofTrace.Def] [AppPreds] [AppRoles]
variable [Bytes.Invariants.Def] [Bytes.Invariants.Has App.invariants] [Bytes.Invariants.Lawful]

/-- Attacker deduction preserves the pad labels for a user-defined exclusive or.
The symbol has a unit, cancellation, and no element destructor. -/
theorem App.attackerPublishablePadSum [Trace.Invariant.Def] [DHDrop] [BPDrop]
    {sig : Signature} {s : ACSym} {z : String} (base : KnownEqs sig.noAC)
    (spec : PadSumLaws s.name z) (hu : s.unit = some z) (noElem : s.elem = none)
    (hms : sig.multiset = false) (hdh : sig.dh = false) (hx : sig.xor = false)
    (hac : sig.ac = [s]) (root : (sig.rules.filterMap Equation.root?).contains s.name = false) :
    Bytes.publishable_of_attackerKnows.Part (App.attackerKnows sig) where
  pf := by
    intro b tr hinv h
    rcases h with ⟨f,args,allowed,rfl,inputs⟩ | ⟨on,_⟩ | ⟨t,mem,elem,_⟩
    · by_cases eq : s.name = f
      · subst f
        rw [app_acXorN hms hdh hx hac hu root]
        exact spec.publishable inputs
      · have absent : sig.acSym? f = none := by simp [Signature.acSym?,hac,eq]
        rw [app_noAC absent]
        exact app_publishable base f args inputs
          (.inr (base.priv_of_public (Signature.isPublic_of_canApply (sig := sig.noAC) allowed)))
          (.inr (DHDrop.pf tr hinv)) (BPDrop.pf tr hinv)
    · simp [hms] at on
    · rw [hac,List.mem_singleton] at mem
      subst t
      simp [noElem] at elem

end Tamarin
