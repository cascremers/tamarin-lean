/-
  A guard may contain a destructor term with a variable argument. Unifying such
  a term as if it were a constructor would lose instances. Instead, prove the
  guard equality by explicit uses of the theory's equations under congruence.
  The original constraints stay in the system.
-/
import TamarinCertCore.NormalSteps

namespace Tamarin.Cert
open Tamarin.Semantics
set_option autoImplicit false

/-- An application context from its hole outwards. -/
abbrev EqFrame := FunctionSymbolName × List TheoryTerm × List TheoryTerm

def underFrames (u : TheoryTerm) : List EqFrame → TheoryTerm
  | [] => u
  | (f, before, after) :: cs => underFrames (.app f (before ++ u :: after)) cs

theorem underFrames_sound {FN PN : Type} [PubConst PN] {sig : Signature}
    (θ : Semantics.GSubst FN PN) (cs : List EqFrame) {a b : TheoryTerm}
    (h : Semantics.EqE sig.equations (a.inst θ) (b.inst θ)) :
    Semantics.EqE sig.equations ((underFrames a cs).inst θ) ((underFrames b cs).inst θ) := by
  induction cs generalizing a b with
  | nil => exact h
  | cons fr cs ih =>
    obtain ⟨f,pre,post⟩ := fr
    simp only [underFrames]
    apply ih
    simp only [Term.inst_app, List.map_append, List.map_cons]
    exact .cong _ _ _ h

/-- Positions and instances of actual equations from the signature. -/
abbrev EqUse := Nat × Subst × List EqFrame

def equationChain (sig : Signature) (v : TheoryTerm) : List EqUse → TheoryTerm → Bool
  | [], u => u == v
  | (k, σ, fs) :: rest, u =>
    match sig.equations[k]? with
    | none => false
    | some e => u == underFrames (e.lhs.toTerm.substF σ.app) fs &&
        equationChain sig v rest (underFrames (e.rhs.toTerm.substF σ.app) fs)

theorem equationChain_sound {FN PN : Type} [PubConst PN] {sig : Signature}
    (θ : Semantics.GSubst FN PN) (v : TheoryTerm) (uses : List EqUse) (u : TheoryTerm)
    (h : equationChain sig v uses u = true) :
    Semantics.EqE sig.equations (u.inst θ) (v.inst θ) := by
  induction uses generalizing u with
  | nil =>
    simp only [equationChain, beq_iff_eq] at h
    subst u
    exact .refl _
  | cons item rest ih =>
    obtain ⟨k, σ, fs⟩ := item
    rw [equationChain] at h
    split at h
    · contradiction
    · rename_i e he
      simp only [Bool.and_eq_true] at h
      obtain ⟨hl,hr⟩ := h
      rw [eq_of_beq hl]
      refine .trans (underFrames_sound (sig := sig) θ fs ?_) (ih _ hr)
      rw [Term.inst_comp, Term.inst_comp, toTerm_inst_gen, toTerm_inst_gen]
      exact .inst (List.mem_of_getElem? he) _

def guardEqStep (T : Theory) (l r : TheoryTerm) (uses : List EqUse) (Γ : System) : Option (List System) :=
  if equationChain T.sig l uses r then some [Γ.addFormulas [.ato (.eq l r)]] else none

theorem guardEqStep_complete {FN PN : Type} [PubConst PN] {ND : NDSpec} {T : Theory}
    {l r : TheoryTerm} {uses : List EqUse} {Γ : System} {Γs : List System}
    (h : guardEqStep T l r uses Γ = some Γs) : Complete FN PN ND T Γ Γs := by
  intro dg θ hM
  unfold guardEqStep at h
  split at h
  · rename_i hc
    cases h
    refine ⟨_, List.mem_singleton_self _, θ, {hM with holds := System.holds_addFormulas hM.holds ?_}, rfl⟩
    intro g hg
    cases List.mem_singleton.1 hg
    simp only [GF.toFormula, GAtom.toFormula, Sat]
    exact .symm (equationChain_sound θ.msg l uses r hc)
  · contradiction

end Tamarin.Cert
