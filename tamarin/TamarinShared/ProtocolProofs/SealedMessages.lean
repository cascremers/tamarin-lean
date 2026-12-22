import TamarinShared.ProtocolProofs.EquationModel
import Tamarin.DSL.Values
import Tamarin.Semantics.BuiltinEquationalTheories

namespace Tamarin.Semantics.SealedMessages

/-- An abstract message can retain the plaintext of a protected ciphertext
without exposing that plaintext through a public operation. -/
inductive View where
  | ordinary | secret | key | lock
  | literal (s : PV)
  | pair (left right : View)
  | sealed (body : View)
  deriving Inhabited

def View.Public : View → Prop
  | .secret | .key => False
  | .pair a b => a.Public ∧ b.Public
  | _ => True

def pk : View → View
  | .key => .lock
  | _ => .ordinary

def encrypt (x : View) : View → View
  | .lock => .sealed x
  | _ => x

def decrypt (x : View) : View → View
  | .key => match x with | .sealed m => m | _ => .ordinary
  | _ => x

def left : View → View
  | .pair a _ => a
  | _ => .ordinary

def right : View → View
  | .pair _ b => b
  | _ => .ordinary

def operation (f : FunctionSymbolName) (xs : List View) : View :=
  match f.text, xs with
  | "pair", [a,b] => .pair a b
  | "fst", [a] => left a
  | "snd", [a] => right a
  | "pk", [k] => pk k
  | "aenc", [a,k] => encrypt a k
  | "adec", [a,k] => decrypt a k
  | _, _ => .ordinary

def model (fresh : FV → View) : EquationModel FV PV View :=
  ⟨fresh, .literal, operation⟩

theorem decrypt_encrypt (a k : View) : decrypt (encrypt a (pk k)) k = a := by cases k <;> rfl

theorem public_pk (k : View) : (pk k).Public := by cases k <;> trivial
theorem public_encrypt {a : View} (k : View) (h : a.Public) : (encrypt a k).Public := by
  cases k <;> first | exact h | trivial
theorem public_decrypt {a k : View} (h : a.Public) (hk : k.Public) : (decrypt a k).Public := by
  cases k <;> first | exact h | contradiction
theorem public_left {a : View} (h : a.Public) : (left a).Public := by
  cases a <;> first | exact h.1 | trivial
theorem public_right {a : View} (h : a.Public) : (right a).Public := by
  cases a <;> first | exact h.2 | trivial

def equations := Signature.pairing.rules ++ Signature.asymmetricEncryption.rules ++ Signature.signing.rules

theorem respects {E : List Equation} (allowed : ∀ e ∈ E, e ∈ equations) (fresh : FV → View) :
    (model fresh).Respects E := by
  intro e he σ
  have law := allowed e he
  simp only [equations,Signature.pairing,Signature.asymmetricEncryption,Signature.signing,
    List.mem_append,List.mem_cons,List.not_mem_nil,or_false,or_assoc] at law
  rcases law with rfl | rfl | rfl | rfl
  all_goals first | rfl | apply decrypt_encrypt

end Tamarin.Semantics.SealedMessages
