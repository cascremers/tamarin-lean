import TamarinShared.ProtocolProofs.SignedPayload

namespace Tamarin.Semantics.SignatureOccurrence
open Exposure
variable {E : List Equation}

/-- Select signatures using the public verification key and the signed payload. -/
noncomputable def byPublicKey (guard : Marker E) : Marker E :=
  fun m k => guard m (MsgE.applySym "pk" [k])

/-- The extra observation tracks whether a verification can equal true. For
selected public keys and payloads, a successful verification requires a marked
signature. Pair projections retain this observation through the source equations. -/
noncomputable def verification (guard : Marker E) : EquationModel FV PV ((Q E × Bits) × Bits) where
  fresh n := ((Msg.cls E (.fresh n),clear),clear)
  pub s := ((Msg.cls E (.pub s),clear),clear)
  app f xs := ((model (byPublicKey guard)).app f (xs.map Prod.fst),
    match f.text,xs with
    | "revealVerify", _ => fun _ => true
    | "true", [] => fun _ => true
    | "verify", [s,m,k] | "jwt_verify", [s,m,k] => fun _ => !(guard m.1.1 k.1.1) || s.1.2 []
    | _,_ => (operation f).run (xs.map Prod.snd))

theorem verification_fst (guard : Marker E) (x : Msg FV PV) :
    ((verification guard).eval x).1 = (model (byPublicKey guard)).eval x := by
  induction x using Msg.ind with
  | hfresh => rfl
  | hpub => rfl
  | happ f xs ih =>
    change (model (byPublicKey guard)).app f (((verification guard).evalList xs).map Prod.fst) = _
    rw [EquationModel.eval,EquationModel.evalList_eq_map,EquationModel.evalList_eq_map,List.map_map]
    exact congrArg ((model (byPublicKey guard)).app f) (List.map_congr_left ih)

theorem verification_respects_standard (guard : Marker E) {e} (he : e ∈ E)
    (mem : e ∈ Exposure.equations) (σ : Nat → Msg FV PV) :
    (verification guard).eval (e.lhs.inst σ) = (verification guard).eval (e.rhs.inst σ) := by
  apply Prod.ext
  · rw [verification_fst,verification_fst]
    exact respects_standard _ he mem σ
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
      | funext p; exact Bool.not_or_self ..

theorem verification_respects (guard : Marker E) (allowed : ∀ e ∈ E, e ∈ Exposure.equations) :
    (verification guard).Respects E := fun e he => verification_respects_standard guard he (allowed e he)

theorem marked_of_verified (guard : Marker E) (allowed : ∀ e ∈ E, e ∈ Exposure.equations)
    (s m k : Msg FV PV) (checked : Msg.cls E (.app "verify" [s,m,k]) = Msg.cls E (.app "true" []))
    (selected : guard (m.cls E) (k.cls E) = true) : ((model (byPublicKey guard)).eval s).2 [] = true := by
  have eq := congrFun (congrArg Prod.snd ((verification guard).sound
    (verification_respects guard allowed) (Msg.cls_eq_iff.mp checked))) []
  change (!(guard ((verification guard).eval m).1.1 ((verification guard).eval k).1.1) ||
    ((verification guard).eval s).1.2 []) = true at eq
  simpa only [verification_fst,payload,selected,Bool.not_true,Bool.false_or] using eq

/-- A successful check of an explicit signature identifies its signed message
and public key as classes in the complete source equational theory. -/
theorem signed_fields (allowed : ∀ e ∈ E, e ∈ Exposure.equations) (m k expected publicKey : Msg FV PV)
    (checked : Msg.cls E (.app "verify" [.app "sign" [m,k],expected,publicKey]) = Msg.cls E (.app "true" [])) :
    m.cls E = expected.cls E ∧ Msg.cls E (.app "pk" [k]) = publicKey.cls E := by
  classical
  let guard := exactPair (expected.cls E) (publicKey.cls E)
  have matched := marked_of_verified guard allowed _ expected publicKey checked (by simp [guard,exactPair])
  change guard ((model (byPublicKey guard)).eval m).1
    (MsgE.applySym "pk" [((model (byPublicKey guard)).eval k).1]) = true at matched
  simp only [payload] at matched
  rw [← show Msg.cls E (.app "pk" [k]) = MsgE.applySym "pk" [k.cls E] from Msg.cls_app ..] at matched
  simpa only [guard,exactPair,decide_eq_true_eq] using matched

end Tamarin.Semantics.SignatureOccurrence
