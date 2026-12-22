import TamarinShared.ProtocolProofs.VerifiedSignature

namespace Tamarin.Semantics.SignatureOccurrence

variable {E : List Equation}

theorem exactPublicKeyFields {m k : Q E} {σ : GSubst FV PV} {a b : TheoryTerm}
    (hit : value (byPublicKey (exactPair m k)) σ (.signature a b) ≠ Exposure.clear) :
    (a.inst σ).cls E = m ∧ Msg.cls E (.app "pk" [b.inst σ]) = k := by
  classical
  by_cases eq : (a.inst σ).cls E = m ∧ MsgE.applySym "pk" [(b.inst σ).cls E] = k
  · exact ⟨eq.1,(Msg.cls_app ..).trans eq.2⟩
  · exact (hit (by funext p; simp [value,byPublicKey,exactPair,eq,Exposure.clear])).elim

/-- A signature variable received in a premise and successfully verified has
an earlier introduction whose signed payload and public key match the check. -/
theorem verifiedOrigin {T : Theory} {tr : Trace FV PV T.sig.equations} {time r σ}
    (fire : FiringAt T tr time r σ) (allowed : ∀ e ∈ T.sig.equations, e ∈ Exposure.equations)
    (p : Fact TheoryTerm) (hp : p ∈ r.premises) (arg : TheoryTerm) (ha : arg ∈ p.args)
    (sig : Var) (visible : .variable sig ∈ (encode arg).fields) (message key : Msg FV PV)
    (checked : Msg.cls T.sig.equations (.app "verify" [σ sig,message,key]) = Msg.cls _ (.app "true" [])) :
    ∃ ep ∈ obligations (T.protocolAndDeductionRules ++ [freshRule]), ∃ τ u,
      u < time ∧ FiringAt T tr u ep.1 τ ∧
      value (byPublicKey (exactPair (message.cls T.sig.equations) (key.cls T.sig.equations))) τ ep.2 ≠ Exposure.clear := by
  classical
  let guard := exactPair (message.cls T.sig.equations) (key.cls T.sig.equations)
  let mark := byPublicKey guard
  have ok := respects mark allowed
  have hit := marked_of_verified guard allowed (σ sig) message key checked (by simp [guard,exactPair])
  apply earlier mark ok fire p hp
  intro clean
  have missing := visible_clear ok σ ha visible clean
  exact Bool.noConfusion ((congrFun missing []).symm.trans hit)

end Tamarin.Semantics.SignatureOccurrence
