import TamarinShared.ProtocolProofs.EquationModel
import Tamarin.DSL.Values
import Tamarin.Semantics.BuiltinEquationalTheories

namespace Tamarin.Semantics.Exposure

/-- At each sequence of pair projections, record one bit of information about
a selected fresh name. The all-false function represents an unexposed value. -/
abbrev Bits := List Bool → Bool
def clear : Bits := fun _ => false
def branch (a b : Bits) : Bits
  | [] => false
  | false :: path => a path
  | true :: path => b path

inductive Op where
  | opaque | pair | left | right | first | second | third | firstSecond | rightSecond | firstThird | xor | join
  deriving DecidableEq, Inhabited

def operation (f : FunctionSymbolName) : Op :=
  match f.text with
  | "pair" => .pair
  | "jwt" | "https_request" => .firstThird
  | "aead_dec" | "aead_enc" | "https_response" => .second
  | "get_jwt_data" | "fst" => .left
  | "jwt_fmt" | "snd" => .right
  | "exp" | "inv" | "senc" | "sdec" | "aenc" | "adec" | "revealSign" | "getMessage" => .first
  | "union" => .join
  -- The two TLS ticket-age cancellation equations also preserve bitwise XOR.
  -- Every use of the interpretation still proves Respects for its own equations.
  | "mult" | "xor" | "mask" | "unmask" => .xor
  | _ => .opaque

def Op.run (op : Op) (xs : List Bits) : Bits :=
  match op, xs with
  | .pair, [a,b] => branch a b
  | .left, [a] => fun p => a (false :: p)
  | .right, [a] => fun p => a (true :: p)
  | .first, a :: _ => a
  | .second, _ :: b :: _ => b
  | .third, _ :: _ :: c :: _ => c
  | .firstSecond, a :: b :: _ => branch a b
  | .rightSecond, _ :: b :: _ => fun p => b (true :: p)
  | .firstThird, a :: _ :: c :: _ => branch a c
  | .join, [a,b] => fun p => a p || b p
  | .xor, [a,b] => fun p => Bool.xor (a p) (b p)
  | _, _ => clear

def model (tag : Nat) : EquationModel FV PV Bits where
  fresh x := fun _ => decide (x = tag)
  pub _ := clear
  app f xs := (operation f).run xs

/-- Each application of this interpretation supplies a membership check for
the actual source theory's equations. -/
def equations : List Equation :=
  Signature.pairing.rules ++ Signature.symmetricEncryption.rules ++
  Signature.asymmetricEncryption.rules ++ Signature.signing.rules ++ Signature.revealingSigning.rules ++
  acEqs "union" ++ acEqs "mult" ++ dhRewriteRules ++ acEqs "xor" ++ xorRewriteRules ++ acEqs "%+"

theorem bitCancelRight : ∀ a b : Bool, ((a ^^ b) ^^ b) = a := by decide
theorem bitCancelLeft : ∀ a b : Bool, (a ^^ (a ^^ b)) = b := by decide
theorem bitCancelMiddle : ∀ a b c : Bool, ((a ^^ b) ^^ (b ^^ c)) = (a ^^ c) := by decide

theorem natCancelRight (a b : Nat) : (a ^^^ b) ^^^ b = a := by rw [Nat.xor_assoc,Nat.xor_self,Nat.xor_zero]
theorem natCancelLeft (a b : Nat) : a ^^^ (a ^^^ b) = b := by rw [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]
theorem natCancelMiddle (a b c : Nat) : (a ^^^ b) ^^^ (b ^^^ c) = (a ^^^ c) := by rw [Nat.xor_assoc,natCancelLeft]

theorem respects {E : List Equation} (allowed : ∀ e ∈ E, e ∈ equations) (tag : Nat) :
    (model tag).Respects E := by
  intro e he σ
  have mem := allowed e he
  simp only [equations,List.mem_append,Signature.pairing,Signature.symmetricEncryption,
    Signature.asymmetricEncryption,Signature.signing,Signature.revealingSigning,acEqs,
    dhRewriteRules,dhIdentities,dhCompletionRules,xorRewriteRules,List.mem_cons,List.not_mem_nil,or_false,or_assoc] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | rfl
    | funext p; change Bool.xor (Bool.xor _ _) _ = _; exact Exposure.bitCancelRight ..
    | funext p; change Bool.xor _ (Bool.xor _ _) = _; exact Exposure.bitCancelLeft ..
    | funext p; change Bool.xor (Bool.xor _ _) (Bool.xor _ _) = Bool.xor _ _; exact Exposure.bitCancelMiddle ..
    | funext p
      change (_ || (_ || _)) = ((_ || _) || _)
      exact (Bool.or_assoc ..).symm
    | funext p
      change (_ || _) = (_ || _)
      exact Bool.or_comm ..
    | funext p
      change xor _ (xor _ _) = xor (xor _ _) _
      exact (Bool.xor_assoc ..).symm
    | funext p
      change xor _ _ = xor _ _
      exact Bool.xor_comm ..
    | funext p
      change xor _ false = _
      exact Bool.xor_false ..
    | funext p
      change xor _ _ = false
      exact Bool.xor_self ..

theorem branch_clear : branch clear clear = clear := by
  funext p
  cases p with
  | nil => rfl
  | cons b p => cases b <;> rfl

theorem branch_fields {a b : Bits} (safe : branch a b = clear) : a = clear ∧ b = clear :=
  ⟨funext (fun p => congrFun safe (false :: p)),funext (fun p => congrFun safe (true :: p))⟩

theorem join_fields {a b : Bits} (safe : (fun p => a p || b p) = clear) : a = clear ∧ b = clear := by
  have bits (p : List Bool) : a p = false ∧ b p = false := Bool.or_eq_false_iff.mp (congrFun safe p)
  exact ⟨funext (fun p => (bits p).1),funext (fun p => (bits p).2)⟩

end Tamarin.Semantics.Exposure
