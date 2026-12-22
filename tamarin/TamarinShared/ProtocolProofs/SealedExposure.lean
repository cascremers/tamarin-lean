import TamarinShared.ProtocolProofs.ConstructorFields

namespace Tamarin.Semantics.SealedExposure
open Exposure
abbrev Q (E : List Equation) := MsgE FV PV E
abbrev M := Msg FV PV

inductive Cipher | symmetric | asymmetric deriving DecidableEq
def Cipher.seal : Cipher → String | .symmetric => "senc" | .asymmetric => "aenc"
def Cipher.openName : Cipher → String | .symmetric => "sdec" | .asymmetric => "adec"
noncomputable def Cipher.recipient {E} (c : Cipher) (k : Q E) : Q E := match c with
  | .symmetric => k | .asymmetric => MsgE.applySym "pk" [k]

/-- Paths below a sealed ciphertext are available only after the matching decryption. -/
inductive Step | field (right : Bool) | sealed
abbrev Stream := List Step → Bool
def blank : Stream := fun _ => false
def visible (s : Stream) : Bits := fun p => s (p.map Step.field)
def close (s : Stream) : Stream | .sealed :: p => s p | _ => false
def unlock (s : Stream) : Stream := fun p => s (.sealed :: p)

def run (op : Op) (xs : List Stream) : Stream := match op,xs with
  | .pair,[a,b] => fun | .field false :: p => a p | .field true :: p => b p | _ => false
  | .left,[a] => fun p => a (.field false :: p)
  | .right,[a] => fun p => a (.field true :: p)
  | .first,a::_ => a
  | .xor,[a,b] => fun p => Bool.xor (a p) (b p)
  | .join,[a,b] => fun p => a p || b p
  | _,_ => blank

/-- Only operations needed by pairing, encryption, union and XOR are transparent. -/
def base (f : FunctionSymbolName) : Op := match f.text with
  | "pair" => .pair | "fst" => .left | "snd" => .right
  | "senc" | "sdec" | "aenc" | "adec" => .first
  | "xor" => .xor | "union" => .join | _ => .opaque

noncomputable def marked {E} (c : Cipher) (lock : Q E → Bool) (f : FunctionSymbolName) (xs : List (Q E × Stream)) : Stream :=
  match xs with
  | [a,k] => if f.text = c.seal then (if lock k.1 then close a.2 else a.2)
    else if f.text = c.openName then (if lock (c.recipient k.1) then unlock a.2 else a.2)
    else run (base f) [a.2,k.2]
  | _ => run (base f) (xs.map Prod.snd)

noncomputable def model {E} (c : Cipher) (lock : Q E → Bool) (fresh : FV → Bool) :
    EquationModel FV PV (Q E × Stream) where
  fresh n := (Msg.cls E (.fresh n),fun _ => fresh n)
  pub p := (Msg.cls E (.pub p),blank)
  app f xs := (MsgE.applySym f (xs.map Prod.fst),marked c lock f xs)

theorem message {E} (c : Cipher) (lock : Q E → Bool) (fresh : FV → Bool) (x : M) :
    ((model c lock fresh).eval x).1 = Msg.cls E x := by
  induction x using Msg.ind with
  | hfresh => rfl
  | hpub => rfl
  | happ f xs ih =>
    rw [Msg.cls_app]
    change MsgE.applySym f (((model c lock fresh).evalList xs).map Prod.fst) = _
    rw [EquationModel.evalList_eq_map,List.map_map]
    exact congrArg (MsgE.applySym f) (List.map_congr_left ih)

private theorem roundTrip (b : Bool) (a : Stream) : (if b then unlock (if b then close a else a) else (if b then close a else a)) = a := by
  cases b <;> rfl

def equations := Signature.pairing.rules ++ Signature.symmetricEncryption.rules ++ Signature.asymmetricEncryption.rules ++
  acEqs "union" ++ acEqs "xor" ++ xorRewriteRules

theorem respects {E} (allowed : ∀ e ∈ E, e ∈ equations) (c : Cipher) (lock : Q E → Bool) (fresh : FV → Bool) :
    (model c lock fresh).Respects E := by
  intro e he σ
  apply Prod.ext
  · rw [message,message]
    exact Msg.cls_eq_iff.mpr (.inst he σ)
  · have mem := allowed e he
    simp only [equations,List.mem_append,Signature.pairing,Signature.symmetricEncryption,
      Signature.asymmetricEncryption,acEqs,xorRewriteRules,List.mem_cons,List.not_mem_nil,or_false,or_assoc] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> cases c
    all_goals first
      | rfl
      | exact roundTrip _ _
      | funext p; exact (Bool.xor_assoc ..).symm
      | funext p; exact Bool.xor_comm ..
      | funext p; exact Bool.xor_false ..
      | funext p; exact Bool.xor_self ..
      | funext p; exact (Bool.or_assoc ..).symm
      | funext p; exact Bool.or_comm ..

theorem visible_close (a : Stream) : visible (close a) = clear := by
  funext p
  cases p <;> rfl

end Tamarin.Semantics.SealedExposure
