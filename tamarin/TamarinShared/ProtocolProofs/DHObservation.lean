import TamarinShared.ProtocolProofs.ExposureAlgebra

namespace Tamarin.Semantics.DHObservation

/-- At each pair projection, retain an exponent weight modulo three and
observations of the base after zero, one, or two further exponent weights. -/
abbrev Sample := Fin 3 × (Fin 3 → Bool)
abbrev View := List Bool → Sample
def zero : View := fun _ => (0,fun _ => false)
def publicName : View := fun _ => (0,fun d => decide (d = 2))
def atom (selected : Bool) : View := fun _ => (if selected then 1 else 0,fun _ => false)
def pair (x y : View) : View
  | [] => zero []
  | false :: p => x p
  | true :: p => y p
def mul (x y : View) : View := fun p => ((x p).1 + (y p).1,fun d => xor ((x p).2 d) ((y p).2 d))
def inv (x : View) : View := fun p => (-(x p).1,(x p).2)
def power (x y : View) : View := fun p => ((x p).1,fun d => (x p).2 (d + (y []).1))
def marked (x : View) := (x []).2 0
def combine (x y : View) : View := fun _ => (0,fun _ => marked x || marked y)

def operation (f : FunctionSymbolName) (xs : List View) : View :=
  match f.text,xs with
  | "pair",[a,b] => pair a b
  | "fst",[a] => fun p => a (false :: p)
  | "snd",[a] => fun p => a (true :: p)
  | "exp",[a,b] => power a b
  | "mult",[a,b] => mul a b
  | "inv",[a] => inv a
  | "hmac",[a,b] => combine a b
  | "aead_enc",[_,_,m,_] | "aead_decr",[_,_,m] => m
  | _,_ => zero

def model (selected : FV → Bool) : EquationModel FV PV View :=
  ⟨fun n => atom (selected n),fun _ => publicName,operation⟩

private theorem wAssoc : ∀ a b c : Fin 3, (a+b)+c = a+(b+c) := by decide
private theorem wComm : ∀ a b : Fin 3, a+b = b+a := by decide
private theorem wZero : ∀ a : Fin 3, a+0 = a := by decide
private theorem wInv : ∀ a : Fin 3, a+(-a) = 0 := by decide

theorem mulAssoc (x y z : View) : mul x (mul y z) = mul (mul x y) z := by
  funext p
  exact Prod.ext (wAssoc ..).symm (funext fun d => (Bool.xor_assoc ..).symm)

theorem mulComm (x y : View) : mul x y = mul y x := by
  funext p
  exact Prod.ext (wComm ..) (funext fun d => Bool.xor_comm ..)

theorem mulZero (x : View) : mul x zero = x := by
  funext p
  exact Prod.ext (wZero _) (funext fun d => Bool.xor_false _)

theorem mulInv (x : View) : mul x (inv x) = zero := by
  funext p
  exact Prod.ext (wInv _) (funext fun d => Bool.xor_self _)

theorem invInv (x : View) : inv (inv x) = x := by
  funext p
  exact Prod.ext ((show ∀ a : Fin 3, -(-a) = a from by decide) (x p).1) (rfl)

theorem invZero : inv zero = zero := by
  funext p
  exact Prod.ext (show -(0 : Fin 3) = 0 from by decide) (rfl)

theorem mulInvInv (x y : View) : mul (inv x) (inv y) = inv (mul x y) := by
  funext p
  exact Prod.ext ((show ∀ a b : Fin 3, (-a) + (-b) = -(a+b) from by decide) (x p).1 (y p).1) (rfl)

theorem invMulCancel (x y : View) : mul (inv (mul x y)) y = inv x := by
  funext p
  exact Prod.ext ((show ∀ a b : Fin 3, -(a+b) + b = -a from by decide) (x p).1 (y p).1) (funext fun d => Exposure.bitCancelRight ..)

theorem invMulInv (x y : View) : inv (mul (inv x) y) = mul x (inv y) := by
  funext p
  exact Prod.ext ((show ∀ a b : Fin 3, -((-a)+b) = a+(-b) from by decide) (x p).1 (y p).1) (rfl)

theorem mulCancel (x y : View) : mul x (mul (inv x) y) = y := by
  funext p
  exact Prod.ext ((show ∀ a b : Fin 3, a+((-a)+b) = b from by decide) (x p).1 (y p).1) (funext fun d => Exposure.bitCancelLeft ..)

theorem mulInvAssoc (x y z : View) : mul (inv x) (mul (inv y) z) = mul (inv (mul x y)) z := by
  funext p
  exact Prod.ext ((show ∀ a b c : Fin 3, (-a)+((-b)+c) = -(a+b)+c from by decide) (x p).1 (y p).1 (z p).1) (funext fun d => (Bool.xor_assoc ..).symm)

theorem mulCancelMiddle (x y z : View) : mul (inv (mul x y)) (mul y z) = mul (inv x) z := by
  funext p
  exact Prod.ext ((show ∀ a b c : Fin 3, -(a+b)+(b+c) = (-a)+c from by decide) (x p).1 (y p).1 (z p).1) (funext fun d => Exposure.bitCancelMiddle ..)

theorem powerPower (x a b : View) : power (power x a) b = power x (mul a b) := by
  funext p
  apply Prod.ext
  · rfl
  funext d
  change (x p).2 ((d + (b []).1) + (a []).1) = (x p).2 (d + ((a []).1 + (b []).1))
  rw [wAssoc,wComm (b []).1 (a []).1]

theorem powerZero (x : View) : power x zero = x := by
  funext p
  exact Prod.ext rfl (funext fun d => congrArg (x p).2 (wZero d))

def Public (x : View) : Prop := ∀ p, (x p).1 = 0 ∧ (x p).2 0 = false

theorem zeroPublic : Public zero := fun _ => ⟨rfl,rfl⟩
theorem namePublic : Public publicName := fun _ => ⟨rfl,rfl⟩
theorem atomPublic : Public (atom false) := fun _ => ⟨rfl,rfl⟩
theorem sharePublic (b : Bool) : Public (power publicName (atom b)) := by
  cases b <;> intro p <;> exact ⟨rfl,rfl⟩
theorem pairPublic {x y : View} (hx : Public x) (hy : Public y) : Public (pair x y) := by
  rintro (_ | ⟨b,p⟩)
  · exact zeroPublic []
  · cases b <;> first | exact hx p | exact hy p

theorem publicOperation (f : FunctionSymbolName) (xs : List View) (all : ∀ x ∈ xs, Public x) :
    Public (operation f xs) := by
  unfold operation
  split
  · exact pairPublic (all _ (by simp)) (all _ (by simp))
  · exact fun p => all _ (by simp) (false :: p)
  · exact fun p => all _ (by simp) (true :: p)
  · rename_i a b _
    intro p
    have right := (all b (by simp) []).1
    exact ⟨(all a (by simp) p).1,by change (a p).2 (0 + (b []).1) = false; rw [right]; exact (all a (by simp) p).2⟩
  · rename_i a b _
    intro p
    obtain ⟨w,h⟩ := all a (by simp) p
    obtain ⟨w',h'⟩ := all b (by simp) p
    simp [mul,w,w',h,h']
  · rename_i a _
    intro p
    obtain ⟨w,h⟩ := all a (by simp) p
    simp [inv,w,h]; decide
  · rename_i a b _
    intro p
    have h := (all a (by simp) []).2
    have h' := (all b (by simp) []).2
    simp [combine,marked,h,h']
  · exact all _ (by simp)
  · exact all _ (by simp)
  · exact zeroPublic

end Tamarin.Semantics.DHObservation
