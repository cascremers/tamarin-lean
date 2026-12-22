import TamarinShared.ProtocolProofs.SealedTerms
import TamarinShared.ProtocolProofs.PacketFields
import TamarinShared.ProtocolProofs.PremiseBefore

namespace Tamarin.Semantics.SealedExposure
open Exposure ConstructorOccurrence
variable {T : Theory} {ex : Execution FV PV T.sig.equations}

def publicSort : Atom → Bool | .variable v => v.sort == .pub || v.sort == .nat | _ => false
def inputs (c : Cipher) (P : PacketPolicy) (r : Rule) :=
  (r.premises.flatMap P.terms).flatMap fun t => (syntaxOf c t).recoverable
def available (c : Cipher) (P : PacketPolicy) (extra : Rule → Atom → Bool) (r : Rule) (a : Atom) :=
  publicSort a || (inputs c P r).contains a || extra r a

def boxAllowed (c : Cipher) (usable : Atom → Bool) (r : Rule) : Atom → Bool
  | .box f [a,k] => ((syntaxOf c a).needs.all usable) &&
      (f.text == c.seal || (f.text == c.openName && (r.premises.contains ⟨"K",false,[k]⟩ || r.premises.contains ⟨"K",true,[k]⟩)))
  | _ => false

def check (c : Cipher) (P : PacketPolicy) (extra : Rule → Atom → Bool) (r : Rule) :=
  let usable := available c P extra r
  r.conclusions.all fun p => P.compatible r p && (P.terms p).all fun t =>
    (syntaxOf c t).needs.all (fun a => usable a || boxAllowed c usable r a)

private theorem known (C : Observer T.sig.equations) (P : PacketPolicy) (laws : PacketLaws T.sig.equations) {extra}
    {i r σ} (fire : Execution.Fired T ex i r σ) (pre : ∀ p ∈ r.premises, P.Safe C.view (p.inst _ σ))
    (extraGood : ∀ a, extra r a = true → C.value σ a = clear) (a : Atom) (ok : available C.cipher P extra r a = true) :
    C.value σ a = clear := by
  simp only [available,Bool.or_eq_true,List.contains_iff_mem] at ok
  rcases ok with (sort | input) | allowed
  · cases a with
    | box => contradiction
    | «variable» v =>
      simp only [publicSort,Bool.or_eq_true,beq_iff_eq] at sort
      have dom := fire.sorted v
      change C.term (σ v) = clear
      rcases sort with h | h <;> rw [h] at dom
      · obtain ⟨_,eq⟩ := dom
        rw [eq]; rfl
      · generalize eq : σ v = x at dom ⊢
        cases C with
        | mk cipher lock fresh laws => cases cipher <;> cases dom <;> rfl
  · obtain ⟨t,ht,field⟩ := List.mem_flatMap.mp input
    obtain ⟨p,hp,mem⟩ := List.mem_flatMap.mp ht
    exact (syntaxOf C.cipher t).clear_recoverable _ ((sound C σ t).trans (P.input laws (pre p hp) t mem)) a field
  · exact extraGood a allowed

private theorem fromBox (C : Observer T.sig.equations) {r : Rule} {σ : GSubst FV PV}
    (usable : Atom → Bool) (good : ∀ a, usable a = true → C.value σ a = clear)
    (key : ∀ (k : TheoryTerm) (persistent : Bool), ⟨"K",persistent,[k]⟩ ∈ r.premises → C.lock (C.cipher.recipient (Msg.cls T.sig.equations (k.inst σ))) = false)
    (a : Atom) (ok : boxAllowed C.cipher usable r a = true) : C.value σ a = clear := by
  unfold boxAllowed at ok
  split at ok
  next f body k =>
    rcases Bool.and_eq_true_iff.mp ok with ⟨checked,kind⟩
    have bodySafe : C.term (body.inst σ) = clear :=
      (sound C σ body).symm.trans ((syntaxOf C.cipher body).clear_of_needs _ (fun v hv => good v (List.all_eq_true.mp checked v hv)))
    simp only [Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,List.contains_iff_mem] at kind
    change C.term (.app f [body.inst σ,k.inst σ]) = clear
    rcases kind with h | ⟨h,mem⟩
    · have eq : f = (C.cipher.seal : FunctionSymbolName) := by cases f; exact congrArg FunctionSymbolName.mk h
      rw [eq]; exact sealClear C _ _ bodySafe
    · have eq : f = (C.cipher.openName : FunctionSymbolName) := by cases f; exact congrArg FunctionSymbolName.mk h
      rw [eq]
      rcases mem with mem | mem
      · exact openClear C _ _ (key k false mem) bodySafe
      · exact openClear C _ _ (key k true mem) bodySafe
  next => contradiction

theorem premise (valid : ex.Valid T.sig T.protocolAndDeductionRules) (C : Observer T.sig.equations)
    (P : PacketPolicy) (pack : PacketLaws T.sig.equations) (extra : Rule → Atom → Bool)
    (checked : ∀ {i r σ}, Execution.Fired T ex i r σ → r ∈ T.protocolAndDeductionRules ++ [freshRule] → check C.cipher P extra r = true)
    (extraGood : ∀ {i r σ}, Execution.Fired T ex i r σ → r ∈ T.protocolAndDeductionRules ++ [freshRule] → ∀ a, extra r a = true → C.value σ a = clear)
    (key : ∀ {i r σ}, Execution.Fired T ex i r σ → ∀ (k : TheoryTerm) (persistent : Bool), ⟨"K",persistent,[k]⟩ ∈ r.premises →
      C.lock (C.cipher.recipient (Msg.cls T.sig.equations (k.inst σ))) = false)
    {i r σ} (fire : Execution.Fired T ex i r σ) (p : Fact TheoryTerm) (mem : p ∈ r.premises) : P.Safe C.view (p.inst _ σ) := by
  apply fire.premiseBefore valid (cutoff := i) (P.Safe C.view) _ (Nat.le_refl i) p mem
  intro j s τ _ made hr pre q hq
  have both := Bool.and_eq_true_iff.mp (List.all_eq_true.mp (checked made hr) q hq)
  apply P.output pack pre both.1
  intro t ht
  change C.term (t.inst τ) = clear
  rw [← sound]
  apply Expr.clear_of_needs
  intro a ha
  have permitted := List.all_eq_true.mp (List.all_eq_true.mp both.2 t ht) a ha
  have good := known C P pack made pre (extraGood made hr)
  simp only [Bool.or_eq_true] at permitted
  rcases permitted with basic | box
  · exact good a basic
  · exact fromBox C _ good (key made) a box

end Tamarin.Semantics.SealedExposure
