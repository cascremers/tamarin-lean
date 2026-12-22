import Tamarin.Proofs.Algebra
import Tamarin.Proofs.Knowledge

/-! # Theories whose only equations are those of pairing

Every theory has pairing, with the equations `fst(<x, y>) = x` and `snd(<x, y>) = y`. For a
theory with no other equations (no `equations:`, and only built-ins without equations, such as
`hashing`), this file gives the algebra of normal forms (`pairI`: `fst` and `snd` project a
pair, every other application is free) and proves that it satisfies the equations
(`satisfies_pairI`). By the soundness of equality modulo E (`EqE.eval_eq`), a property of the
normal form is a property of the message modulo E.

The property that secrecy proofs use is which fresh values the normal form mentions
(`MsgE.Mentions`): the messages all of whose fresh values satisfy a given condition are closed
under the adversary's deductions (`deductionClosed_mentions`).

**What this does not cover.** A theory with any further equation (`senc`/`sdec`, signatures,
asymmetric encryption) does not satisfy `pairI`, so nothing here applies to it. The general
piece is the same construction for a subterm-convergent theory: the algebra of its normal forms
(each equation rewrites to a subterm of its left-hand side or to a constant), with `Mentions`
shown closed under the destructor rules. `Algebra.lean` (`Term.evalIn`, `Satisfies`,
`EqE.eval_eq`) is already general; `pairI`, `Msg.pairNF` and `MsgE.Mentions` are the pairing
instance of it and would become instances of that construction.
-/

namespace Tamarin.Semantics

variable {FreshValue PublicConstant : Type}

/-- The equations of pairing, `Signature.pairing.rules`. -/
def pairingEquations : List Equation :=
  [⟨.app "fst" [.app "pair" [.var 0, .var 1]], .var 0⟩, ⟨.app "snd" [.app "pair" [.var 0, .var 1]], .var 1⟩]

theorem pairing_rules : Signature.pairing.rules = pairingEquations := rfl

/-- The algebra of normal forms modulo the equations of pairing: `fst` and `snd` applied to a
pair give its components, and every other application is the term itself. -/
def pairI (f : FunctionSymbolName) (args : List (Msg FreshValue PublicConstant)) : Msg FreshValue PublicConstant :=
  match args with
  | [.app g [a, b]] =>
    if g.text = "pair" then
      if f.text = "fst" then a else if f.text = "snd" then b else .app f args
    else .app f args
  | _ => .app f args

/-- The algebra of normal forms satisfies the equations of pairing. -/
theorem satisfies_pairI : Satisfies (pairI (FreshValue := FreshValue) (PublicConstant := PublicConstant)) pairingEquations := by
  intro e he ρ
  simp only [pairingEquations, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl <;>
    simp [Term.evalIn, Term.evalList, pairI, FunctionSymbolName.text, FunctionSymbolName.mk]

/-- The normal form of a message modulo the equations of pairing. -/
def Msg.pairNF (m : Msg FreshValue PublicConstant) : Msg FreshValue PublicConstant :=
  m.eval pairI .fresh .pub

/-- The term mentions the fresh value `n`. -/
def Msg.mentions (n : FreshValue) (m : Msg FreshValue PublicConstant) : Prop :=
  m.eval (fun _ args => ∃ a ∈ args, a) (fun k => k = n) (fun _ => False)

theorem Msg.mentions_app {n : FreshValue} {f : FunctionSymbolName} {args : List (Msg FreshValue PublicConstant)} :
    Msg.mentions n (.app f args) ↔ ∃ a ∈ args, Msg.mentions n a := by
  rw [Msg.mentions, Msg.eval, Term.eval_app]
  constructor
  · rintro ⟨p, hp, h⟩
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hp
    exact ⟨a, ha, h⟩
  · rintro ⟨a, ha, h⟩
    exact ⟨_, List.mem_map.mpr ⟨a, ha, rfl⟩, h⟩

/-- A fresh value that an interpreted application mentions is mentioned by an argument. -/
theorem Msg.mentions_pairI {n : FreshValue} {f : FunctionSymbolName} {args : List (Msg FreshValue PublicConstant)}
    (h : Msg.mentions n (pairI f args)) : ∃ a ∈ args, Msg.mentions n a := by
  unfold pairI at h
  split at h
  · rename_i g a b
    have ha : Msg.mentions n a → ∃ x ∈ [Term.app g [a, b]], Msg.mentions n x :=
      fun h => ⟨_, List.mem_singleton.mpr rfl, Msg.mentions_app.mpr ⟨a, by simp, h⟩⟩
    have hb : Msg.mentions n b → ∃ x ∈ [Term.app g [a, b]], Msg.mentions n x :=
      fun h => ⟨_, List.mem_singleton.mpr rfl, Msg.mentions_app.mpr ⟨b, by simp, h⟩⟩
    split at h
    · split at h
      · exact ha h
      · split at h
        · exact hb h
        · exact Msg.mentions_app.mp h
    · exact Msg.mentions_app.mp h
  · exact Msg.mentions_app.mp h

variable {E : List Equation}

/-- The normal form of the message modulo E mentions the fresh value `n`, for equations E that
the algebra of normal forms satisfies. -/
def MsgE.Mentions (hI : Satisfies (pairI (FreshValue := FreshValue) (PublicConstant := PublicConstant)) E)
    (n : FreshValue) (c : MsgE FreshValue PublicConstant E) : Prop :=
  Msg.mentions n (MsgE.eval pairI hI .fresh .pub c)

theorem MsgE.mentions_cls (hI : Satisfies (pairI (FreshValue := FreshValue) (PublicConstant := PublicConstant)) E)
    (n : FreshValue) (m : Msg FreshValue PublicConstant) :
    MsgE.Mentions hI n (Msg.cls E m) ↔ Msg.mentions n m.pairNF := Iff.rfl

/-- A fresh value mentions itself only. -/
@[simp] theorem MsgE.mentions_fresh (hI : Satisfies (pairI (FreshValue := FreshValue) (PublicConstant := PublicConstant)) E)
    (n k : FreshValue) : MsgE.Mentions hI n (Msg.cls E (.fresh k)) ↔ k = n := Iff.rfl

/-- A public constant mentions no fresh value. -/
@[simp] theorem MsgE.mentions_pub (hI : Satisfies (pairI (FreshValue := FreshValue) (PublicConstant := PublicConstant)) E)
    (n : FreshValue) (p : PublicConstant) : ¬ MsgE.Mentions hI n (Msg.cls E (.pub p)) := id

/-- A fresh value that an application mentions is mentioned by an argument. -/
theorem MsgE.mentions_app (hI : Satisfies (pairI (FreshValue := FreshValue) (PublicConstant := PublicConstant)) E)
    {n : FreshValue} {f : FunctionSymbolName} {args : List (Msg FreshValue PublicConstant)}
    (h : MsgE.Mentions hI n (Msg.cls E (.app f args))) : ∃ a ∈ args, MsgE.Mentions hI n (Msg.cls E a) := by
  simp only [MsgE.mentions_cls, Msg.pairNF, Msg.eval, Term.eval_app] at h
  obtain ⟨a, ha, h⟩ := Msg.mentions_pairI h
  obtain ⟨a', ha', rfl⟩ := List.mem_map.mp ha
  exact ⟨a', ha', h⟩

variable [PubConst PublicConstant]

/-- **Fresh values under deduction.** In a theory whose equations the algebra of normal forms
satisfies and that has neither destructors, multisets, AC symbols nor numbers, the messages
whose fresh values all satisfy `Q` are closed under the adversary's deductions: a deduction
makes no fresh value appear. -/
theorem deductionClosed_mentions {sig : Signature}
    (hI : Satisfies (pairI (FreshValue := FreshValue) (PublicConstant := PublicConstant)) sig.equations)
    (hd : sig.destructors = []) (hm : sig.multiset = false) (hac : sig.ac = []) (hnat : sig.nat = false)
    (Q : FreshValue → Prop) :
    DeductionClosed sig (fun c : MsgE FreshValue PublicConstant sig.equations => ∀ n, MsgE.Mentions hI n c → Q n) where
  pub p n h := (MsgE.mentions_pub hI n p h).elim
  nat h := by simp [hnat] at h
  app f _ _ _ args _ h n hn := by
    obtain ⟨a, ha, hn⟩ := MsgE.mentions_app hI hn
    exact h a ha n hn
  dest e _ f ps _ h := by simp [hd] at h
  elem f h := by simp [hm, hac] at h

end Tamarin.Semantics
